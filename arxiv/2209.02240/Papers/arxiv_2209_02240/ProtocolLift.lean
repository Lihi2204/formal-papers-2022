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
public import Papers.arxiv_2209_02240.MultipartiteQMC

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.NoCloning
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2209_02240.BuresChiSq
import Papers.arxiv_2209_02240.KeylOW16
import Papers.arxiv_2209_02240.KeylTomography
import Papers.arxiv_2209_02240.PetzContinuity
import Papers.arxiv_2209_02240.Prelims

/-!
# Protocol Lifting Combinators and Product Quantum Markov Chains

This module provides reusable operational POVM combinators (`tensorSplitPOVM`, `padPOVM`,
`marginalLiftPOVM`, `parallelPOVM`, `pullbackProdMaxMixedPOVM`), high-probability wrappers for
Lemmas 2.2 (`HHJ`) and 2.3 (`OW16`), fidelity monotonicity under `normalizeSubState`, trace-norm
data processing for partial traces, and product quantum Markov chain embeddings
`ρ_{AB} ⊗ (I_C / d_C)` and `(I_A / d_A) ⊗ ρ_{BC}` shared by Theorems 1, 2, 3, and 4.
-/

namespace Papers.arxiv_2209_02240

open Matrix ComplexOrder Cslib.Quantum
open scoped MatrixOrder BigOperators Kronecker ComplexConjugate

public section

/-! ### Fidelity monotonicity under sub-state normalization and partial-trace DPI -/

section BasicLemmas

/-- Adding the maximally-mixed remainder in `normalizeSubState` can only increase fidelity:
for PSD `A, B` with `Tr(B).re ≤ 1`, `F(A, B) ≤ F(A, normalizeSubState B)`. -/
theorem rootFidelity_le_normalizeSubState {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (hBtr : B.trace.re ≤ 1) :
    rootFidelity A B ≤ rootFidelity A (normalizeSubState B) := by
  obtain ⟨U, hU, hmax, _⟩ := Matrix.traceNorm_eq_max_re_trace (CFC.sqrt A * CFC.sqrt B)
  have hUUh : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hsAh : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hsBh : (CFC.sqrt B)ᴴ = CFC.sqrt B :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  let X : Matrix ι ι ℂ := CFC.sqrt A * U
  let Y : Matrix ι ι ℂ := CFC.sqrt B
  have hXX : X * Xᴴ = A := by
    calc (CFC.sqrt A * U) * (CFC.sqrt A * U)ᴴ
        = CFC.sqrt A * (U * Uᴴ) * (CFC.sqrt A)ᴴ := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = CFC.sqrt A * CFC.sqrt A := by rw [hUUh, Matrix.mul_one, hsAh]
      _ = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hYY : Y * Yᴴ = B := by
    rw [show Y = CFC.sqrt B from rfl, hsBh, CFC.sqrt_mul_sqrt_self B hB.nonneg]
  have hfid : (Xᴴ * Y).trace.re = rootFidelity A B := by
    have hmul : Xᴴ * Y = Uᴴ * (CFC.sqrt A * CFC.sqrt B) := by
      simp only [X, Y, conjTranspose_mul, hsAh, Matrix.mul_assoc]
    rw [hmul, hmax]
    rfl
  have h := re_trace_le_rootFidelity_normalizeSubState (X := X) (Y := Y) (by rwa [hYY])
  rwa [hXX, hYY, hfid] at h

/-- Data processing for trace norm under `partialTraceRight`. -/
theorem traceNorm_partialTraceRight_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (X : Matrix (ι × κ) (ι × κ) ℂ) :
    (partialTraceRight X).traceNorm ≤ X.traceNorm := by
  simpa only [QuantumChannel.partialTraceRightChannel_apply] using
    traceNorm_apply_le (QuantumChannel.partialTraceRightChannel ι κ) X

/-- Data processing for trace norm under `partialTraceLeft`. -/
theorem traceNorm_partialTraceLeft_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (X : Matrix (ι × κ) (ι × κ) ℂ) :
    (partialTraceLeft X).traceNorm ≤ X.traceNorm := by
  let e := Equiv.prodComm ι κ
  let U : Matrix (κ × ι) (ι × κ) ℂ := Matrix.of fun p q => if e.symm p = q then 1 else 0
  have hU : Uᴴ * U = 1 := by
    ext q₁ q₂
    simp only [Matrix.mul_apply, conjTranspose_apply, U, of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e q₁)]
    · simp
    · intro p _ hp
      have hne : e.symm p ≠ q₁ := fun h => hp (by rw [← h, Equiv.apply_symm_apply])
      simp [hne]
    · simp
  have hconj : U * X * Uᴴ = Matrix.reindex e e X := by
    ext p q
    simp only [Matrix.mul_apply, conjTranspose_apply, U, of_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    rw [Finset.sum_eq_single (e.symm q)]
    · rw [Finset.sum_eq_single (e.symm p)]
      · simp
      · intro r _ hr; simp [Ne.symm hr]
      · simp
    · intro r _ hr; simp [Ne.symm hr]
    · simp
  have hpt : partialTraceLeft X = partialTraceRight (Matrix.reindex e e X) := by
    ext b₁ b₂
    simp only [partialTraceLeft_apply, partialTraceRight_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, e, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk]
  rw [hpt]
  calc (partialTraceRight (Matrix.reindex e e X)).traceNorm
      ≤ (Matrix.reindex e e X).traceNorm := traceNorm_partialTraceRight_le _
    _ = (U * X * Uᴴ).traceNorm := by rw [hconj]
    _ = X.traceNorm := Matrix.traceNorm_isometry_conj hU X

/-- Reindexing equivalence preserves `traceNorm`. -/
theorem traceNorm_reindex {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (X : Matrix α α ℂ) : (Matrix.reindex e e X).traceNorm = X.traceNorm := by
  let U : Matrix β α ℂ := Matrix.of fun p q => if e.symm p = q then 1 else 0
  have hU : Uᴴ * U = 1 := by
    ext q₁ q₂
    simp only [Matrix.mul_apply, conjTranspose_apply, U, of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e q₁)]
    · simp
    · intro p _ hp
      have hne : e.symm p ≠ q₁ := fun h => hp (by rw [← h, Equiv.apply_symm_apply])
      simp [hne]
    · simp
  have hconj : U * X * Uᴴ = Matrix.reindex e e X := by
    ext p q
    simp only [Matrix.mul_apply, conjTranspose_apply, U, of_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    rw [Finset.sum_eq_single (e.symm q)]
    · rw [Finset.sum_eq_single (e.symm p)]
      · simp
      · intro r _ hr; simp [Ne.symm hr]
      · simp
    · intro r _ hr; simp [Ne.symm hr]
    · simp
  rw [← hconj, Matrix.traceNorm_isometry_conj hU X]

/-- Reindexing equivalence preserves `rootFidelity` on PSD matrices. -/
theorem rootFidelity_reindex {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) {A B : Matrix α α ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    rootFidelity (Matrix.reindex e e A) (Matrix.reindex e e B) = rootFidelity A B := by
  let U : Matrix β α ℂ := Matrix.of fun p q => if e.symm p = q then 1 else 0
  have hU : Uᴴ * U = 1 := by
    ext q₁ q₂
    simp only [Matrix.mul_apply, conjTranspose_apply, U, of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e q₁)]
    · simp
    · intro p _ hp
      have hne : e.symm p ≠ q₁ := fun h => hp (by rw [← h, Equiv.apply_symm_apply])
      simp [hne]
    · simp
  have hconj : ∀ X : Matrix α α ℂ, U * X * Uᴴ = Matrix.reindex e e X := fun X => by
    ext p q
    simp only [Matrix.mul_apply, conjTranspose_apply, U, of_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    rw [Finset.sum_eq_single (e.symm q)]
    · rw [Finset.sum_eq_single (e.symm p)]
      · simp
      · intro r _ hr; simp [Ne.symm hr]
      · simp
    · intro r _ hr; simp [Ne.symm hr]
    · simp
  rw [← hconj A, ← hconj B]
  exact rootFidelity_conj_isometry hU hA hB

/-- Reindexing equivalence preserves `IsDensityMatrix`. -/
theorem isDensityMatrix_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) {ρ : Matrix α α ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (Matrix.reindex e e ρ) := by
  refine ⟨hρ.posSemidef.submatrix e.symm, ?_⟩
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [e.symm.sum_comp (fun x => ρ x x)]
  exact hρ.trace_eq_one

end BasicLemmas

/-! ### High-probability wrappers for Lemmas 2.2 (`HHJ`) and 2.3 (`OW16`) -/

section HighProbWrappers

/-- High-probability `HHJ` tomography wrapper for arbitrary failure probability `η ∈ (0, 1]`:
uses `100 * max(1, ⌈log(1/η)/2⌉) * d² * log(d/δ) / δ` copies. In particular, for `η = 1/6`
(`log 6 / 2 < 1`), only `100 * d² * log(d/δ) / δ` copies are needed. -/
theorem hhj_high_prob {d n : ℕ} (hd : 1 ≤ d) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hn : 100 * ((max 1 (Nat.ceil (Real.log (1 / η) / 2)) : ℕ) : ℝ) *
      (d : ℝ) ^ 2 * Real.log ((d : ℝ) / δ) / δ ≤ (n : ℝ)) :
    ∃ P : TomographyProtocol (Fin d) n,
      ∀ {ρ : Matrix (Fin d) (Fin d) ℂ}, IsDensityMatrix ρ →
        1 - η ≤ P.successProb ρ (fun σ => 1 - δ ≤ rootFidelity σ ρ) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  by_cases hdeg : d = 1 ∨ 1 ≤ δ
  · refine ⟨{
      Outcome := Unit
      fintypeOutcome := inferInstance
      povm := {
        effect := fun _ => (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
        posSemidef := fun _ => Matrix.PosSemidef.one
        sum_effect := by simp }
      estimate := fun _ => maximallyMixed (Fin d)
      estimate_isDensity := fun _ => isDensityMatrix_maximallyMixed (Fin d) }, ?_⟩
    intro ρ hρ
    have hgood : 1 - δ ≤ rootFidelity (maximallyMixed (Fin d)) ρ := by
      rcases hdeg with rfl | hδ1
      · have heq : maximallyMixed (Fin 1) = ρ := by
          ext i j; fin_cases i; fin_cases j
          have h1 := (isDensityMatrix_maximallyMixed (Fin 1)).trace_eq_one
          have h2 := hρ.trace_eq_one
          simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one] at h1 h2
          exact h1.trans h2.symm
        rw [heq, rootFidelity_self hρ]; linarith
      · exact (by linarith : 1 - δ ≤ 0).trans (rootFidelity_nonneg _ _)
    classical
    rw [TomographyProtocol.successProb_eq]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hgood, ↓reduceIte]
    change 1 - η ≤ ((1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) * tensorPowerState n ρ).trace.re
    rw [Matrix.one_mul, (isDensityMatrix_tensorPowerState n hρ).trace_eq_one, Complex.one_re]
    linarith
  · push Not at hdeg
    rcases hdeg with ⟨hd1, hδ1⟩
    set k : ℕ := max 1 (Nat.ceil (Real.log (1 / η) / 2))
    have hk1 : 1 ≤ k := le_max_left _ _
    obtain ⟨P, hP⟩ := lemma_2_2_hhj_upper n d k hd hk1 hδ hn
    refine ⟨P, fun {ρ} hρ => ?_⟩
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
    have hlog_ge : (1 / 2 : ℝ) ≤ Real.log ((d : ℝ) / δ) := by
      have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        have hlt : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hdd : (2 : ℝ) ≤ (d : ℝ) / δ := by rw [le_div_iff₀ hδ]; nlinarith
      have h := Real.log_le_log (Real.exp_pos _) (hexp.trans hdd)
      rwa [Real.log_exp] at h
    have hkd2 : Real.log (1 / η) ≤ (k : ℝ) * (d : ℝ) ^ 2 * Real.log ((d : ℝ) / δ) := by
      have hk_ge : Real.log (1 / η) / 2 ≤ (k : ℝ) := by
        have h1 : Real.log (1 / η) / 2 ≤ (Nat.ceil (Real.log (1 / η) / 2) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (Real.log (1 / η) / 2) : ℝ) ≤ (k : ℝ) :=
          Nat.cast_le.mpr (le_max_right _ _)
        linarith
      have h2_le : (2 : ℝ) ≤ (d : ℝ) ^ 2 * Real.log ((d : ℝ) / δ) := by nlinarith
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    have hexp_le : Real.exp (-(k : ℝ) * (d : ℝ) ^ 2 * Real.log ((d : ℝ) / δ)) ≤ η := by
      have h1 : Real.exp (-(k : ℝ) * (d : ℝ) ^ 2 * Real.log ((d : ℝ) / δ)) ≤
          Real.exp (-Real.log (1 / η)) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-Real.log (1 / η)) = η := by
        rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
      linarith
    exact le_trans (by linarith) (hP hρ)

/-- Specialization of `hhj_high_prob` to `η = 1 / 6`, where `max 1 ⌈log 6 / 2⌉ = 1`. -/
theorem hhj_prob_five_sixths {d n : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    (hn : 100 * (d : ℝ) ^ 2 * Real.log ((d : ℝ) / δ) / δ ≤ (n : ℝ)) :
    ∃ P : TomographyProtocol (Fin d) n,
      ∀ {ρ : Matrix (Fin d) (Fin d) ℂ}, IsDensityMatrix ρ →
        (5 : ℝ) / 6 ≤ P.successProb ρ (fun σ => 1 - δ ≤ rootFidelity σ ρ) := by
  have hk_eq : max 1 (Nat.ceil (Real.log (1 / ((1 : ℝ) / 6)) / 2)) = 1 := by
    have hlog_le : Real.log (1 / ((1 : ℝ) / 6)) / 2 ≤ 1 := by
      have hexp2 : (6 : ℝ) < Real.exp 2 := by
        have h1 : (2.5 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith
      have hlog6 : Real.log 6 < 2 := by
        have h := Real.log_lt_log (by norm_num) hexp2
        rwa [Real.log_exp] at h
      have hrew : (1 : ℝ) / ((1 : ℝ) / 6) = 6 := by norm_num
      rw [hrew]; linarith
    have hceil : Nat.ceil (Real.log (1 / ((1 : ℝ) / 6)) / 2) ≤ 1 :=
      Nat.ceil_le.mpr (by exact_mod_cast hlog_le)
    omega
  have hn' : 100 * ((max 1 (Nat.ceil (Real.log (1 / ((1 : ℝ) / 6)) / 2)) : ℕ) : ℝ) *
      (d : ℝ) ^ 2 * Real.log ((d : ℝ) / δ) / δ ≤ (n : ℝ) := by
    rw [hk_eq]; simpa using hn
  obtain ⟨P, hP⟩ := hhj_high_prob hd hδ (by norm_num : (0 : ℝ) < 1 / 6) hn'
  exact ⟨P, fun hρ => by linarith [hP hρ]⟩

/-- High-probability `OW16` tomography wrapper for arbitrary failure probability `η ∈ (0, 1]`:
uses `8 * d² / (η * ε²)` copies to guarantee `Pr[‖ρ̂ - ρ‖₁ < ε] ≥ 1 - η`. -/
theorem ow16_high_prob {d n : ℕ} (hd : 1 ≤ d) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (hη1 : η ≤ 1)
    (hn : 8 * (d : ℝ) ^ 2 / (η * ε ^ 2) ≤ (n : ℝ)) :
    ∃ P : TomographyProtocol (Fin d) n,
      ∀ {ρ : Matrix (Fin d) (Fin d) ℂ}, IsDensityMatrix ρ →
        1 - η ≤ P.successProb ρ (fun σ => (σ - ρ).traceNorm < ε) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  by_cases hnd : d ^ 2 ≤ n
  · obtain ⟨P, hP⟩ := ow16_upper_markov n d hd hnd
    refine ⟨P, fun {ρ} hρ => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := by nlinarith
      exact_mod_cast this
    have hle : 8 * (d : ℝ) ^ 2 / ((n : ℝ) * ε ^ 2) ≤ η := by
      rw [div_le_iff₀ (by positivity)] at hn ⊢
      nlinarith
    linarith [hP hρ hε]
  · refine ⟨{
      Outcome := Unit
      fintypeOutcome := inferInstance
      povm := {
        effect := fun _ => (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
        posSemidef := fun _ => Matrix.PosSemidef.one
        sum_effect := by simp }
      estimate := fun _ => maximallyMixed (Fin d)
      estimate_isDensity := fun _ => isDensityMatrix_maximallyMixed (Fin d) }, ?_⟩
    intro ρ hρ
    have hε_gt2 : 2 < ε := by
      have hn_lt : (n : ℝ) < (d : ℝ) ^ 2 := by
        exact_mod_cast Nat.lt_of_not_ge hnd
      rw [div_le_iff₀ (by positivity)] at hn
      have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
      have hε2 : 4 < ε ^ 2 := by
        have h1 : (n : ℝ) * (η * ε ^ 2) ≤ (d : ℝ) ^ 2 * ε ^ 2 := by
          calc (n : ℝ) * (η * ε ^ 2)
              ≤ (d : ℝ) ^ 2 * (η * ε ^ 2) := mul_le_mul_of_nonneg_right hn_lt.le (by positivity)
            _ ≤ (d : ℝ) ^ 2 * (1 * ε ^ 2) := by gcongr
            _ = (d : ℝ) ^ 2 * ε ^ 2 := by ring
        nlinarith
      nlinarith
    have htn_le2 : (maximallyMixed (Fin d) - ρ).traceNorm ≤ 2 := by
      have htri : (maximallyMixed (Fin d) - ρ).traceNorm ≤
          (maximallyMixed (Fin d)).traceNorm + ρ.traceNorm := by
        rw [sub_eq_add_neg]
        exact (Matrix.traceNorm_add_le _ _).trans_eq (by rw [Matrix.traceNorm_neg])
      have h1 : (maximallyMixed (Fin d)).traceNorm = 1 := by
        have hmm := isDensityMatrix_maximallyMixed (Fin d)
        unfold Matrix.traceNorm
        rw [hmm.posSemidef.isHermitian.eq, CFC.sqrt_mul_self _ hmm.posSemidef.nonneg,
          hmm.trace_eq_one, Complex.one_re]
      have h2 : ρ.traceNorm = 1 := by
        unfold Matrix.traceNorm
        rw [hρ.posSemidef.isHermitian.eq, CFC.sqrt_mul_self _ hρ.posSemidef.nonneg,
          hρ.trace_eq_one, Complex.one_re]
      linarith
    have hlt : (maximallyMixed (Fin d) - ρ).traceNorm < ε := lt_of_le_of_lt htn_le2 hε_gt2
    classical
    rw [TomographyProtocol.successProb_eq]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hlt, ↓reduceIte]
    change 1 - η ≤ ((1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) * tensorPowerState n ρ).trace.re
    rw [Matrix.one_mul, (isDensityMatrix_tensorPowerState n hρ).trace_eq_one, Complex.one_re]
    linarith

end HighProbWrappers

/-! ### Operational POVM combinators (split, pad, marginal lift, parallel, pullback) -/

section POVMCombinators

private def splitCopiesEquiv (γ : Type*) (n₁ n₂ : ℕ) :
    (Fin (n₁ + n₂) → γ) ≃ (Fin n₁ → γ) × (Fin n₂ → γ) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl γ)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

private theorem reindex_tensorPowerState_add {γ : Type*} (n₁ n₂ : ℕ) (ρ : Matrix γ γ ℂ) :
    Matrix.reindex (splitCopiesEquiv γ n₁ n₂) (splitCopiesEquiv γ n₁ n₂)
      (tensorPowerState (n₁ + n₂) ρ) =
    tensorPowerState n₁ ρ ⊗ₖ tensorPowerState n₂ ρ := by
  ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, tensorPowerState_apply,
    kroneckerMap_apply]
  have h1 := (finSumFinEquiv (m := n₁) (n := n₂)).prod_comp
    (fun k : Fin (n₁ + n₂) =>
      ρ ((splitCopiesEquiv γ n₁ n₂).symm (u₁, u₂) k)
        ((splitCopiesEquiv γ n₁ n₂).symm (v₁, v₂) k))
  rw [← h1, Fintype.prod_sum_type]
  congr 1 <;> refine Finset.prod_congr rfl fun k _ => by simp [splitCopiesEquiv]

private theorem kronecker_sum_right {ι α β : Type*} (s : Finset ι)
    (A : Matrix α α ℂ) (B : ι → Matrix β β ℂ) :
    A ⊗ₖ (∑ i ∈ s, B i) = ∑ i ∈ s, A ⊗ₖ B i := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

private theorem sum_kronecker_left {ι α β : Type*} (s : Finset ι)
    (A : ι → Matrix α α ℂ) (B : Matrix β β ℂ) :
    (∑ i ∈ s, A i) ⊗ₖ B = ∑ i ∈ s, A i ⊗ₖ B := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

/-- Reindex a POVM on `Fin n → α` along an equivalence `e : γ ≃ α`. -/
noncomputable def reindexCopiesPOVM {O α γ : Type*} [Fintype O] [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] {n : ℕ} (e : γ ≃ α) (M : POVM O (Fin n → α)) :
    POVM O (Fin n → γ) :=
  let eN : (Fin n → γ) ≃ (Fin n → α) := Equiv.arrowCongr (Equiv.refl (Fin n)) e
  { effect := fun a => Matrix.reindex eN.symm eN.symm (M.effect a)
    posSemidef := fun a => (M.posSemidef a).submatrix eN
    sum_effect := by
      ext f g
      simp only [Matrix.sum_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.one_apply]
      have h := congrFun (congrFun M.sum_effect (eN f)) (eN g)
      simp only [Matrix.sum_apply, Matrix.one_apply] at h
      rw [h]; simp only [eN.injective.eq_iff] }

theorem densityProb_reindexCopiesPOVM {O α γ : Type*} [Fintype O] [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] {n : ℕ} (e : γ ≃ α) (M : POVM O (Fin n → α))
    (ρ : Matrix γ γ ℂ) (a : O) :
    (reindexCopiesPOVM e M).densityProb (tensorPowerState n ρ) a =
      M.densityProb (tensorPowerState n (Matrix.reindex e e ρ)) a := by
  let eN : (Fin n → γ) ≃ (Fin n → α) := Equiv.arrowCongr (Equiv.refl (Fin n)) e
  change (Matrix.reindex eN.symm eN.symm (M.effect a) * tensorPowerState n ρ).trace.re =
    (M.effect a * tensorPowerState n (Matrix.reindex e e ρ)).trace.re
  congr 1
  have hre : Matrix.reindex eN eN (tensorPowerState n ρ) =
      tensorPowerState n (Matrix.reindex e e ρ) := by
    ext u v
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, tensorPowerState_apply]
    refine Finset.prod_congr rfl fun k _ => by simp [eN]
  rw [← hre]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_symm]
  rw [← eN.sum_comp]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← eN.sum_comp]
  refine Finset.sum_congr rfl fun g _ => by simp

/-- Tensor-product combination of two POVMs `M₁` on `n₁` copies and `M₂` on `n₂` copies into a
joint POVM on `n₁ + n₂` copies with outcome type `O₁ × O₂`. -/
noncomputable def tensorSplitPOVM {O₁ O₂ γ : Type*} [Fintype O₁] [Fintype O₂]
    [Fintype γ] [DecidableEq γ] {n₁ n₂ : ℕ}
    (M₁ : POVM O₁ (Fin n₁ → γ)) (M₂ : POVM O₂ (Fin n₂ → γ)) :
    POVM (O₁ × O₂) (Fin (n₁ + n₂) → γ) :=
  let e := splitCopiesEquiv γ n₁ n₂
  { effect := fun p => Matrix.reindex e.symm e.symm (M₁.effect p.1 ⊗ₖ M₂.effect p.2)
    posSemidef := fun p => ((M₁.posSemidef p.1).kronecker (M₂.posSemidef p.2)).submatrix e
    sum_effect := by
      have hsum : ∑ p : O₁ × O₂, M₁.effect p.1 ⊗ₖ M₂.effect p.2 =
          (1 : Matrix ((Fin n₁ → γ) × (Fin n₂ → γ)) ((Fin n₁ → γ) × (Fin n₂ → γ)) ℂ) := by
        rw [Fintype.sum_prod_type]
        calc ∑ a : O₁, ∑ b : O₂, M₁.effect a ⊗ₖ M₂.effect b
            = ∑ a : O₁, M₁.effect a ⊗ₖ (∑ b : O₂, M₂.effect b) :=
              Finset.sum_congr rfl fun a _ => (kronecker_sum_right _ _ _).symm
          _ = (∑ a : O₁, M₁.effect a) ⊗ₖ (1 : Matrix (Fin n₂ → γ) (Fin n₂ → γ) ℂ) := by
              rw [M₂.sum_effect, ← sum_kronecker_left]
          _ = 1 := by rw [M₁.sum_effect, Matrix.one_kronecker_one]
      ext f g
      simp only [Matrix.sum_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.one_apply]
      have h := congrFun (congrFun hsum (e f)) (e g)
      simp only [Matrix.sum_apply, Matrix.one_apply] at h
      rw [h]; simp only [e.injective.eq_iff] }

theorem densityProb_tensorSplitPOVM {O₁ O₂ γ : Type*} [Fintype O₁] [Fintype O₂]
    [Fintype γ] [DecidableEq γ] {n₁ n₂ : ℕ}
    (M₁ : POVM O₁ (Fin n₁ → γ)) (M₂ : POVM O₂ (Fin n₂ → γ))
    {ρ : Matrix γ γ ℂ} (hρ : IsDensityMatrix ρ) (p : O₁ × O₂) :
    (tensorSplitPOVM M₁ M₂).densityProb (tensorPowerState (n₁ + n₂) ρ) p =
      M₁.densityProb (tensorPowerState n₁ ρ) p.1 * M₂.densityProb (tensorPowerState n₂ ρ) p.2 := by
  let e := splitCopiesEquiv γ n₁ n₂
  have htr : ((tensorSplitPOVM M₁ M₂).effect p * tensorPowerState (n₁ + n₂) ρ).trace =
      (M₁.effect p.1 * tensorPowerState n₁ ρ).trace *
        (M₂.effect p.2 * tensorPowerState n₂ ρ).trace := by
    have hre : (Matrix.reindex e.symm e.symm (M₁.effect p.1 ⊗ₖ M₂.effect p.2) *
          tensorPowerState (n₁ + n₂) ρ).trace =
        ((M₁.effect p.1 ⊗ₖ M₂.effect p.2) *
          Matrix.reindex e e (tensorPowerState (n₁ + n₂) ρ)).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_symm]
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun y _ => by simp
    change (Matrix.reindex e.symm e.symm (M₁.effect p.1 ⊗ₖ M₂.effect p.2) *
        tensorPowerState (n₁ + n₂) ρ).trace = _
    rw [hre, reindex_tensorPowerState_add, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
  have him1 : (M₁.effect p.1 * tensorPowerState n₁ ρ).trace.im = 0 :=
    (Complex.nonneg_iff.mp (Matrix.PosSemidef.trace_mul_nonneg (M₁.posSemidef p.1)
      (isDensityMatrix_tensorPowerState n₁ hρ).posSemidef)).2.symm
  have him2 : (M₂.effect p.2 * tensorPowerState n₂ ρ).trace.im = 0 :=
    (Complex.nonneg_iff.mp (Matrix.PosSemidef.trace_mul_nonneg (M₂.posSemidef p.2)
      (isDensityMatrix_tensorPowerState n₂ hρ).posSemidef)).2.symm
  change ((tensorSplitPOVM M₁ M₂).effect p * tensorPowerState (n₁ + n₂) ρ).trace.re = _
  rw [htr, Complex.mul_re, him1, him2, mul_zero, sub_zero]
  rfl

/-- Pad an `m`-copy POVM to `n ≥ m` copies by ignoring the remaining `n - m` copies. -/
noncomputable def padPOVM {O γ : Type*} [Fintype O] [Fintype γ] [DecidableEq γ] {m n : ℕ}
    (M : POVM O (Fin m → γ)) (hmn : m ≤ n) : POVM O (Fin n → γ) :=
  let M1 : POVM Unit (Fin (n - m) → γ) :=
    { effect := fun _ => 1
      posSemidef := fun _ => Matrix.PosSemidef.one
      sum_effect := by simp }
  let M' := tensorSplitPOVM M M1
  let e : (Fin n → γ) ≃ (Fin (m + (n - m)) → γ) :=
    Equiv.arrowCongr (finCongr (Nat.add_sub_of_le hmn).symm) (Equiv.refl γ)
  { effect := fun a => Matrix.reindex e.symm e.symm (M'.effect (a, ()))
    posSemidef := fun a => (M'.posSemidef (a, ())).submatrix e
    sum_effect := by
      have hsum : ∑ a : O, M'.effect (a, ()) = 1 := by
        have h := M'.sum_effect
        rw [Fintype.sum_prod_type] at h
        simpa [Finset.univ_unique] using h
      ext f g
      simp only [Matrix.sum_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.one_apply]
      have h := congrFun (congrFun hsum (e f)) (e g)
      simp only [Matrix.sum_apply, Matrix.one_apply] at h
      rw [h]; simp only [e.injective.eq_iff] }

theorem densityProb_padPOVM {O γ : Type*} [Fintype O] [Fintype γ] [DecidableEq γ] {m n : ℕ}
    (M : POVM O (Fin m → γ)) (hmn : m ≤ n) {ρ : Matrix γ γ ℂ} (hρ : IsDensityMatrix ρ) (a : O) :
    (padPOVM M hmn).densityProb (tensorPowerState n ρ) a =
      M.densityProb (tensorPowerState m ρ) a := by
  let M1 : POVM Unit (Fin (n - m) → γ) :=
    { effect := fun _ => 1
      posSemidef := fun _ => Matrix.PosSemidef.one
      sum_effect := by simp }
  let M' := tensorSplitPOVM M M1
  let e : (Fin n → γ) ≃ (Fin (m + (n - m)) → γ) :=
    Equiv.arrowCongr (finCongr (Nat.add_sub_of_le hmn).symm) (Equiv.refl γ)
  have hre : Matrix.reindex e e (tensorPowerState n ρ) = tensorPowerState (m + (n - m)) ρ := by
    ext x y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, tensorPowerState_apply]
    have heq := (finCongr (Nat.add_sub_of_le hmn).symm).prod_comp
      (fun i : Fin (m + (n - m)) => ρ (x i) (y i))
    rw [← heq]
    refine Finset.prod_congr rfl fun i _ => by simp [e]
  have htr : ((padPOVM M hmn).effect a * tensorPowerState n ρ).trace =
      (M'.effect (a, ()) * tensorPowerState (m + (n - m)) ρ).trace := by
    rw [← hre]
    change (Matrix.reindex e.symm e.symm (M'.effect (a, ())) * tensorPowerState n ρ).trace = _
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun y _ => by simp
  change ((padPOVM M hmn).effect a * tensorPowerState n ρ).trace.re = _
  rw [htr]
  change M'.densityProb (tensorPowerState (m + (n - m)) ρ) (a, ()) = _
  rw [densityProb_tensorSplitPOVM M M1 hρ (a, ())]
  have h1 : M1.densityProb (tensorPowerState (n - m) ρ) () = 1 := by
    change ((1 : Matrix (Fin (n - m) → γ) (Fin (n - m) → γ) ℂ) *
      tensorPowerState (n - m) ρ).trace.re = 1
    rw [Matrix.one_mul, (isDensityMatrix_tensorPowerState (n - m) hρ).trace_eq_one, Complex.one_re]
  rw [h1, mul_one]

/-- Lift a POVM acting on `n` copies of `α` to `n` copies of `γ` (via `e : γ ≃ α × β`) by tensoring
every effect with `I_β^{⊗ n}` on the traced-out ancilla `β`. -/
noncomputable def marginalLiftPOVM {O α β γ : Type*} [Fintype O] [Fintype α] [DecidableEq α]
    [DecidableEq β] [Fintype γ] [DecidableEq γ] {n : ℕ}
    (e : γ ≃ α × β) (M : POVM O (Fin n → α)) : POVM O (Fin n → γ) :=
  let eN : (Fin n → γ) ≃ (Fin n → α) × (Fin n → β) :=
    { toFun := fun f => (fun k => (e (f k)).1, fun k => (e (f k)).2)
      invFun := fun p k => e.symm (p.1 k, p.2 k)
      left_inv := fun f => by funext k; simp
      right_inv := fun p => by ext k <;> simp }
  { effect := fun a =>
      Matrix.reindex eN.symm eN.symm
        (M.effect a ⊗ₖ (1 : Matrix (Fin n → β) (Fin n → β) ℂ))
    posSemidef := fun a => ((M.posSemidef a).kronecker Matrix.PosSemidef.one).submatrix eN
    sum_effect := by
      have hsum : ∑ a : O, M.effect a ⊗ₖ (1 : Matrix (Fin n → β) (Fin n → β) ℂ) = 1 := by
        rw [← sum_kronecker_left, M.sum_effect, Matrix.one_kronecker_one]
      ext f g
      simp only [Matrix.sum_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.one_apply]
      have h := congrFun (congrFun hsum (eN f)) (eN g)
      simp only [Matrix.sum_apply, Matrix.one_apply] at h
      rw [h]; simp only [eN.injective.eq_iff] }

theorem densityProb_marginalLiftPOVM {O α β γ : Type*} [Fintype O] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] {n : ℕ}
    (e : γ ≃ α × β) (M : POVM O (Fin n → α)) (ρ : Matrix γ γ ℂ) (a : O) :
    (marginalLiftPOVM e M).densityProb (tensorPowerState n ρ) a =
      M.densityProb (tensorPowerState n (partialTraceRight (Matrix.reindex e e ρ))) a := by
  let eN : (Fin n → γ) ≃ (Fin n → α) × (Fin n → β) :=
    { toFun := fun f => (fun k => (e (f k)).1, fun k => (e (f k)).2)
      invFun := fun p k => e.symm (p.1 k, p.2 k)
      left_inv := fun f => by funext k; simp
      right_inv := fun p => by ext k <;> simp }
  change (Matrix.reindex eN.symm eN.symm
      (M.effect a ⊗ₖ (1 : Matrix (Fin n → β) (Fin n → β) ℂ)) * tensorPowerState n ρ).trace.re =
    (M.effect a * tensorPowerState n (partialTraceRight (Matrix.reindex e e ρ))).trace.re
  congr 1
  have hre : (Matrix.reindex eN.symm eN.symm
        (M.effect a ⊗ₖ (1 : Matrix (Fin n → β) (Fin n → β) ℂ)) * tensorPowerState n ρ).trace =
      ((M.effect a ⊗ₖ (1 : Matrix (Fin n → β) (Fin n → β) ℂ)) *
        Matrix.reindex eN eN (tensorPowerState n ρ)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm]
    rw [← eN.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← eN.sum_comp]
    refine Finset.sum_congr rfl fun y _ => by simp
  rw [hre]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    tensorPowerState_apply, partialTraceRight_apply]
  calc ∑ u : Fin n → α, ∑ v : Fin n → β, ∑ u' : Fin n → α, ∑ v' : Fin n → β,
          M.effect a u u' * (if v = v' then 1 else 0) *
            ∏ k : Fin n, ρ (eN.symm (u', v') k) (eN.symm (u, v) k)
      = ∑ u : Fin n → α, ∑ v : Fin n → β, ∑ u' : Fin n → α,
          M.effect a u u' * ∏ k : Fin n, ρ (e.symm (u' k, v k)) (e.symm (u k, v k)) := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
          Finset.sum_congr rfl fun u' _ => ?_
        rw [Finset.sum_eq_single v]
        · simp [eN]
        · intro v' _ hv'; simp [Ne.symm hv']
        · simp
    _ = ∑ u : Fin n → α, ∑ u' : Fin n → α, M.effect a u u' *
          ∑ v : Fin n → β, ∏ k : Fin n, ρ (e.symm (u' k, v k)) (e.symm (u k, v k)) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u' _ => (Finset.mul_sum ..).symm
    _ = ∑ u : Fin n → α, ∑ u' : Fin n → α, M.effect a u u' *
          ∏ k : Fin n, ∑ b : β, ρ (e.symm (u' k, b)) (e.symm (u k, b)) := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
        congr 1
        exact (Fintype.prod_sum fun (k : Fin n) (b : β) =>
          ρ (e.symm (u' k, b)) (e.symm (u k, b))).symm

/-- Finite dependent tensor product of a family of matrices `A r : Matrix (τ r) (τ r) ℂ`. -/
noncomputable def piTensorMat {R : Type*} [Fintype R] {τ : R → Type*}
    (A : (r : R) → Matrix (τ r) (τ r) ℂ) : Matrix ((r : R) → τ r) ((r : R) → τ r) ℂ :=
  Matrix.of fun u v => ∏ r : R, A r (u r) (v r)

/-- Finite dependent tensor product of PSD matrices is PSD. -/
theorem posSemidef_piTensorMat {R : Type*} [Fintype R] {τ : R → Type*}
    [∀ r, Finite (τ r)]
    {A : (r : R) → Matrix (τ r) (τ r) ℂ} (hA : ∀ r, (A r).PosSemidef) :
    (piTensorMat A).PosSemidef := by
  classical
  have : ∀ r, Fintype (τ r) := fun r => Fintype.ofFinite (τ r)
  let B : Matrix ((r : R) → τ r) ((r : R) → τ r) ℂ :=
    Matrix.of fun u v => ∏ r : R, CFC.sqrt (A r) (u r) (v r)
  have hfac : piTensorMat A = Bᴴ * B := by
    ext u v
    simp only [piTensorMat, Matrix.mul_apply, conjTranspose_apply, B, of_apply, star_prod]
    have hprod : ∀ w : (r : R) → τ r,
        (∏ r : R, star (CFC.sqrt (A r) (w r) (u r))) * (∏ r : R, CFC.sqrt (A r) (w r) (v r)) =
          ∏ r : R, (CFC.sqrt (A r))ᴴ (u r) (w r) * CFC.sqrt (A r) (w r) (v r) := fun w => by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ => by simp [conjTranspose_apply]
    simp_rw [hprod]
    rw [← Fintype.prod_sum fun (r : R) (x : τ r) =>
      (CFC.sqrt (A r))ᴴ (u r) x * CFC.sqrt (A r) x (v r)]
    refine Finset.prod_congr rfl fun r _ => ?_
    have hs : (CFC.sqrt (A r))ᴴ * CFC.sqrt (A r) = A r := by
      have hh : (CFC.sqrt (A r))ᴴ = CFC.sqrt (A r) :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (A r))).isHermitian.eq
      rw [hh, CFC.sqrt_mul_sqrt_self (A r) (hA r).nonneg]
    have hpt := congrFun (congrFun hs (u r)) (v r)
    simpa only [Matrix.mul_apply] using hpt.symm
  rw [hfac]
  exact Matrix.posSemidef_conjTranspose_mul_self B

/-- Coordinate marginal of `ρ` on subsystem `α r₀` under a decomposition
`e : γ ≃ ((r : R) → α r) × β`. -/
noncomputable def coordMarginal {R : Type*} [Fintype R] [DecidableEq R]
    {α : R → Type*} [∀ r, Fintype (α r)] {β γ : Type*} [Fintype β]
    (e : γ ≃ ((r : R) → α r) × β) (r₀ : R) [DecidableEq (α r₀)] (ρ : Matrix γ γ ℂ) :
    Matrix (α r₀) (α r₀) ℂ :=
  Matrix.of fun x y =>
    ∑ p : ((r : R) → α r) × β,
      if p.1 r₀ = x then ρ (e.symm p) (e.symm (Function.update p.1 r₀ y, p.2)) else 0

/-- Entrywise formula for `coordMarginal`. -/
theorem coordMarginal_apply {R : Type*} [Fintype R] [DecidableEq R]
    {α : R → Type*} [∀ r, Fintype (α r)] {β γ : Type*} [Fintype β]
    (e : γ ≃ ((r : R) → α r) × β) (r₀ : R) [DecidableEq (α r₀)] (ρ : Matrix γ γ ℂ)
    (x y : α r₀) :
    coordMarginal e r₀ ρ x y =
      ∑ p : ((r : R) → α r) × β,
        if p.1 r₀ = x then ρ (e.symm p) (e.symm (Function.update p.1 r₀ y, p.2)) else 0 := by
  simp only [coordMarginal, of_apply]

/-- Parallel product POVM executing independent `n`-copy POVMs `M r` simultaneously on pairwise
disjoint subsystems `α r` (with unused ancilla `β`) under `e : γ ≃ ((r : R) → α r) × β`. -/
noncomputable def parallelPOVM {R : Type*} [Fintype R] [DecidableEq R]
    {α : R → Type*} [∀ r, Fintype (α r)] [∀ r, DecidableEq (α r)]
    {β γ : Type*} [DecidableEq β] [Fintype γ] [DecidableEq γ]
    {O : R → Type*} [∀ r, Fintype (O r)] {n : ℕ}
    (e : γ ≃ ((r : R) → α r) × β)
    (M : (r : R) → POVM (O r) (Fin n → α r)) :
    POVM ((r : R) → O r) (Fin n → γ) :=
  let eN : (Fin n → γ) ≃ ((r : R) → (Fin n → α r)) × (Fin n → β) :=
    { toFun := fun f => (fun r k => (e (f k)).1 r, fun k => (e (f k)).2)
      invFun := fun p k => e.symm (fun r => p.1 r k, p.2 k)
      left_inv := fun f => by funext k; simp
      right_inv := fun p => by
        ext
        · simp
        · simp }
  { effect := fun a =>
      Matrix.reindex eN.symm eN.symm
        (piTensorMat (fun r => (M r).effect (a r)) ⊗ₖ (1 : Matrix (Fin n → β) (Fin n → β) ℂ))
    posSemidef := fun a =>
      ((posSemidef_piTensorMat fun r => (M r).posSemidef (a r)).kronecker
        Matrix.PosSemidef.one).submatrix eN
    sum_effect := by
      have hsum_pi : ∑ a : (r : R) → O r, piTensorMat (fun r => (M r).effect (a r)) = 1 := by
        ext u v
        simp only [Matrix.sum_apply, piTensorMat, of_apply, Matrix.one_apply]
        rw [← Fintype.prod_sum fun (r : R) (x : O r) => (M r).effect x (u r) (v r)]
        have h1 : ∀ r : R, ∑ x : O r, (M r).effect x (u r) (v r) =
            if u r = v r then (1 : ℂ) else 0 := fun r => by
          have h := congrFun (congrFun (M r).sum_effect (u r)) (v r)
          simpa only [Matrix.sum_apply, Matrix.one_apply] using h
        simp_rw [h1]
        by_cases huv : u = v
        · subst huv; simp
        · simp only [huv, ↓reduceIte]
          obtain ⟨r, hr⟩ : ∃ r : R, u r ≠ v r := by
            by_contra hall; push Not at hall; exact huv (funext hall)
          exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
      have hsum : ∑ a : (r : R) → O r,
          piTensorMat (fun r => (M r).effect (a r)) ⊗ₖ
            (1 : Matrix (Fin n → β) (Fin n → β) ℂ) = 1 := by
        rw [← sum_kronecker_left, hsum_pi, Matrix.one_kronecker_one]
      ext f g
      simp only [Matrix.sum_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.one_apply]
      have h := congrFun (congrFun hsum (eN f)) (eN g)
      simp only [Matrix.sum_apply, Matrix.one_apply] at h
      rw [h]; simp only [eN.injective.eq_iff] }

/-- Exact marginal outcome probability of a single coordinate `r₀` in `parallelPOVM`. -/
theorem sum_densityProb_parallelPOVM_coord {R : Type*} [Fintype R] [DecidableEq R]
    {α : R → Type*} [∀ r, Fintype (α r)] [∀ r, DecidableEq (α r)]
    {β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    {O : R → Type*} [∀ r, Fintype (O r)] [∀ r, DecidableEq (O r)] {n : ℕ}
    (e : γ ≃ ((r : R) → α r) × β)
    (M : (r : R) → POVM (O r) (Fin n → α r))
    (ρ : Matrix γ γ ℂ) (r₀ : R) (x₀ : O r₀) :
    (∑ a : (r : R) → O r,
      if a r₀ = x₀ then (parallelPOVM e M).densityProb (tensorPowerState n ρ) a else 0) =
      (M r₀).densityProb (tensorPowerState n (coordMarginal e r₀ ρ)) x₀ := by
  let eN : (Fin n → γ) ≃ ((r : R) → (Fin n → α r)) × (Fin n → β) :=
    { toFun := fun f => (fun r k => (e (f k)).1 r, fun k => (e (f k)).2)
      invFun := fun p k => e.symm (fun r => p.1 r k, p.2 k)
      left_inv := fun f => by funext k; simp
      right_inv := fun p => by ext <;> simp }
  -- Collapse sum of effects over all a with a r₀ = x₀
  let E_r0 : Matrix (((r : R) → (Fin n → α r)) × (Fin n → β))
      (((r : R) → (Fin n → α r)) × (Fin n → β)) ℂ :=
    Matrix.of fun p q =>
      (if p.2 = q.2 ∧ ∀ r : R, r ≠ r₀ → p.1 r = q.1 r then
        (M r₀).effect x₀ (p.1 r₀) (q.1 r₀) else 0)
  have hsum_eff : (∑ a : (r : R) → O r,
      if a r₀ = x₀ then
        piTensorMat (fun r => (M r).effect (a r)) ⊗ₖ (1 : Matrix (Fin n → β) (Fin n → β) ℂ)
      else 0) = E_r0 := by
    ext ⟨u, v⟩ ⟨u', v'⟩
    simp only [Matrix.sum_apply, Matrix.ite_apply, Matrix.zero_apply, kroneckerMap_apply,
      Matrix.one_apply, piTensorMat, of_apply, E_r0]
    by_cases hv : v = v'
    · subst hv
      simp only [↓reduceIte, mul_one, true_and]
      have hterm : ∀ a : (r : R) → O r,
          (if a r₀ = x₀ then ∏ r : R, (M r).effect (a r) (u r) (u' r) else 0) =
            ∏ r : R, if h : r = r₀ then
              (if a r = h ▸ x₀ then (M r).effect (a r) (u r) (u' r) else 0)
            else (M r).effect (a r) (u r) (u' r) := fun a => by
        by_cases ha : a r₀ = x₀
        · simp only [ha, ↓reduceIte]
          refine Finset.prod_congr rfl fun r _ => ?_
          by_cases hr : r = r₀
          · subst hr; simp [ha]
          · simp [hr]
        · simp only [ha, ↓reduceIte]
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [ha])
      simp_rw [hterm]
      rw [← Fintype.prod_sum fun (r : R) (y : O r) =>
        if h : r = r₀ then (if y = h ▸ x₀ then (M r).effect y (u r) (u' r) else 0)
        else (M r).effect y (u r) (u' r)]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
      have h0 : (∑ y : O r₀, if y = x₀ then (M r₀).effect y (u r₀) (u' r₀) else 0) =
          (M r₀).effect x₀ (u r₀) (u' r₀) := by
        rw [Finset.sum_eq_single x₀]
        · simp
        · intro y _ hy; simp [hy]
        · simp
      have hrest : (∏ r ∈ Finset.univ.erase r₀,
            ∑ y : O r, if h : r = r₀ then
              (if y = h ▸ x₀ then (M r).effect y (u r) (u' r) else 0)
            else (M r).effect y (u r) (u' r)) =
          if ∀ r : R, r ≠ r₀ → u r = u' r then (1 : ℂ) else 0 := by
        have hfac : ∀ r ∈ Finset.univ.erase r₀,
            (∑ y : O r, if h : r = r₀ then
              (if y = h ▸ x₀ then (M r).effect y (u r) (u' r) else 0)
            else (M r).effect y (u r) (u' r)) = if u r = u' r then (1 : ℂ) else 0 := fun r hr => by
          have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
          simp only [hne, ↓reduceDIte]
          have h := congrFun (congrFun (M r).sum_effect (u r)) (u' r)
          simpa only [Matrix.sum_apply, Matrix.one_apply] using h
        rw [Finset.prod_congr rfl hfac]
        by_cases hall : ∀ r : R, r ≠ r₀ → u r = u' r
        · rw [ite_eq_left hall]
          exact Finset.prod_eq_one fun r hr => by simp [hall r (Finset.mem_erase.mp hr).1]
        · rw [ite_eq_right hall]
          push Not at hall
          rcases hall with ⟨r, hr, hne⟩
          exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩) (by simp [hne])
      simp only [↓reduceDIte]
      rw [h0, hrest]
      split_ifs <;> simp
    · simp [hv]
  -- Now take Re Tr against tensorPowerState n ρ
  have htr_lhs : (∑ a : (r : R) → O r,
      if a r₀ = x₀ then (parallelPOVM e M).densityProb (tensorPowerState n ρ) a else 0) =
      (E_r0 * Matrix.reindex eN eN (tensorPowerState n ρ)).trace.re := by
    have h1 : (∑ a : (r : R) → O r,
        if a r₀ = x₀ then (parallelPOVM e M).densityProb (tensorPowerState n ρ) a else 0) =
        ((∑ a : (r : R) → O r,
          if a r₀ = x₀ then (parallelPOVM e M).effect a else 0) *
          tensorPowerState n ρ).trace.re := by
      rw [Matrix.sum_mul, trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp [POVM.densityProb]
    rw [h1]
    congr 1
    have h2 : (∑ a : (r : R) → O r, if a r₀ = x₀ then (parallelPOVM e M).effect a else 0) =
        Matrix.reindex eN.symm eN.symm E_r0 := by
      rw [← hsum_eff]
      ext f g
      simp only [Matrix.sum_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.ite_apply, Matrix.zero_apply]
      rfl
    rw [h2]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm]
    rw [← eN.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← eN.sum_comp]
    refine Finset.sum_congr rfl fun y _ => by simp
  rw [htr_lhs]
  change (E_r0 * Matrix.reindex eN eN (tensorPowerState n ρ)).trace.re =
    ((M r₀).effect x₀ * tensorPowerState n (coordMarginal e r₀ ρ)).trace.re
  congr 1
  -- Split ((r : R) → α r) into α r₀ × ((r : {r // r ≠ r₀}) → α r)
  let RestR := {r : R // r ≠ r₀}
  let eSplit : ((r : R) → α r) ≃ α r₀ × ((r : RestR) → α r.1) :=
    { toFun := fun f => (f r₀, fun r => f r.1)
      invFun := fun p r => if h : r = r₀ then h ▸ p.1 else p.2 ⟨r, h⟩
      left_inv := fun f => by
        funext r
        by_cases h : r = r₀
        · subst h; simp
        · simp [h]
      right_inv := fun p => by
        ext
        · simp
        · rename_i r; simp only [r.2, ↓reduceDIte]; rfl }
  let eAll : (((r : R) → (Fin n → α r)) × (Fin n → β)) ≃
      (Fin n → α r₀) × (Fin n → ((r : RestR) → α r.1) × β) :=
    { toFun := fun p => (p.1 r₀, fun k => (fun r => p.1 r.1 k, p.2 k))
      invFun := fun q =>
        (fun r k => if h : r = r₀ then h ▸ q.1 k else (q.2 k).1 ⟨r, h⟩, fun k => (q.2 k).2)
      left_inv := fun p => by
        ext r k
        · by_cases h : r = r₀
          · subst h; simp
          · simp [h]
        · simp
      right_inv := fun q => by
        ext
        · simp
        · rename_i k r; simp only [r.2, ↓reduceDIte]; rfl
        · simp }
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [← eAll.symm.sum_comp]
  simp_rw [← eAll.symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  have hinner : ∀ (u0 u0' : Fin n → α r₀) (w : Fin n → ((r : RestR) → α r.1) × β),
      (∑ w' : Fin n → ((r : RestR) → α r.1) × β,
        E_r0 (eAll.symm (u0, w)) (eAll.symm (u0', w')) *
          Matrix.reindex eN eN (tensorPowerState n ρ) (eAll.symm (u0', w')) (eAll.symm (u0, w))) =
      (M r₀).effect x₀ u0 u0' *
        ∏ k : Fin n, ρ (e.symm (eSplit.symm (u0' k, (w k).1), (w k).2))
          (e.symm (eSplit.symm (u0 k, (w k).1), (w k).2)) := fun u0 u0' w => by
    rw [Finset.sum_eq_single w]
    · have hcond : (eAll.symm (u0, w)).2 = (eAll.symm (u0', w)).2 ∧
          ∀ r : R, r ≠ r₀ → (eAll.symm (u0, w)).1 r = (eAll.symm (u0', w)).1 r := by
        refine ⟨rfl, fun r hr => ?_⟩
        funext k; simp [eAll, hr]
      have hu0 : (eAll.symm (u0, w)).1 r₀ = u0 := by funext k; simp [eAll]
      have hu0' : (eAll.symm (u0', w)).1 r₀ = u0' := by funext k; simp [eAll]
      simp only [E_r0, of_apply]
      rw [ite_eq_left hcond]
      simp only [hu0, hu0', Matrix.reindex_apply, Matrix.submatrix_apply, tensorPowerState_apply]
      congr 1
    · intro w' _ hw'
      have hnot : ¬ ((eAll.symm (u0, w)).2 = (eAll.symm (u0', w')).2 ∧
          ∀ r : R, r ≠ r₀ → (eAll.symm (u0, w)).1 r = (eAll.symm (u0', w')).1 r) := by
        intro ⟨h2, h1⟩
        apply hw'
        funext k
        ext
        · rename_i r
          have hr := congrFun (h1 r.1 r.2) k
          simpa [eAll, r.2] using hr.symm
        · exact (congrFun h2 k).symm
      simp [E_r0, hnot]
    · simp
  simp_rw [hinner]
  refine Finset.sum_congr rfl fun u0 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u0' _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [← Fintype.prod_sum fun (k : Fin n) (z : ((r : RestR) → α r.1) × β) =>
    ρ (e.symm (eSplit.symm (u0' k, z.1), z.2)) (e.symm (eSplit.symm (u0 k, z.1), z.2))]
  simp only [tensorPowerState_apply, coordMarginal, of_apply]
  refine Finset.prod_congr rfl fun k _ => ?_
  let ePair : (((r : R) → α r) × β) ≃ α r₀ × (((r : RestR) → α r.1) × β) :=
    { toFun := fun p => (p.1 r₀, (fun r => p.1 r.1, p.2))
      invFun := fun q => (eSplit.symm (q.1, q.2.1), q.2.2)
      left_inv := fun p => by
        ext
        · rename_i r
          by_cases h : r = r₀
          · subst h; simp [eSplit]
          · simp [eSplit, h]
        · rfl
      right_inv := fun q => by
        ext
        · simp [eSplit]
        · rename_i r; simp only [eSplit, Equiv.coe_fn_symm_mk, r.2, ↓reduceDIte]; rfl
        · rfl }
  symm
  rw [← ePair.symm.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (u0' k)]
  · refine Finset.sum_congr rfl fun z _ => ?_
    have h0 : (ePair.symm (u0' k, z)).1 r₀ = u0' k := by simp [ePair, eSplit]
    have hupd : Function.update (ePair.symm (u0' k, z)).1 r₀ (u0 k) =
        eSplit.symm (u0 k, z.1) := by
      funext r
      by_cases h : r = r₀
      · subst h; simp [ePair, eSplit]
      · simp [Function.update, ePair, eSplit, h]
    simp only [h0, ↓reduceIte, hupd, ePair]; rfl
  · intro x _ hx
    exact Finset.sum_eq_zero fun z _ => by
      have h0 : (ePair.symm (x, z)).1 r₀ = x := by simp [ePair, eSplit]
      simp [h0, hx]
  · simp

/-- Union bound for `parallelPOVM`: if each coordinate `r` succeeds on `Good r` with probability
`≥ 1 - η r`, then all coordinates succeed simultaneously with probability `≥ 1 - ∑ r, η r`. -/
theorem parallelPOVM_union_bound {R : Type*} [Fintype R] [DecidableEq R]
    {α : R → Type*} [∀ r, Fintype (α r)] [∀ r, DecidableEq (α r)]
    {β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    {O : R → Type*} [∀ r, Fintype (O r)] {n : ℕ}
    (e : γ ≃ ((r : R) → α r) × β)
    (M : (r : R) → POVM (O r) (Fin n → α r))
    {ρ : Matrix γ γ ℂ} (hρ : IsDensityMatrix ρ)
    (Good : (r : R) → O r → Prop) [∀ r, DecidablePred (Good r)]
    (η : R → ℝ)
    (hsucc : ∀ r : R, 1 - η r ≤
      ∑ x : O r, if Good r x then
        (M r).densityProb (tensorPowerState n (coordMarginal e r ρ)) x else 0) :
    1 - ∑ r : R, η r ≤
      ∑ a : (r : R) → O r,
        if ∀ r, Good r (a r) then
          (parallelPOVM e M).densityProb (tensorPowerState n ρ) a
        else 0 := by
  classical
  have hsum_all : ∑ a : (r : R) → O r,
      (parallelPOVM e M).densityProb (tensorPowerState n ρ) a = 1 := by
    rw [POVM.sum_densityProb, (isDensityMatrix_tensorPowerState n hρ).trace_eq_one, Complex.one_re]
  have hpt : ∀ a : (r : R) → O r,
      (parallelPOVM e M).densityProb (tensorPowerState n ρ) a ≤
        (if ∀ r, Good r (a r) then (parallelPOVM e M).densityProb (tensorPowerState n ρ) a else 0) +
        ∑ r : R, if ¬ Good r (a r) then
          (parallelPOVM e M).densityProb (tensorPowerState n ρ) a else 0 := fun a => by
    have hp_nn : 0 ≤ (parallelPOVM e M).densityProb (tensorPowerState n ρ) a :=
      POVM.densityProb_nonneg _ (isDensityMatrix_tensorPowerState n hρ).posSemidef a
    by_cases hall : ∀ r, Good r (a r)
    · rw [ite_eq_left hall]
      have hnn : 0 ≤ ∑ r : R, if ¬ Good r (a r) then
          (parallelPOVM e M).densityProb (tensorPowerState n ρ) a else 0 :=
        Finset.sum_nonneg fun r _ => by split_ifs <;> linarith
      linarith
    · rw [ite_eq_right hall, zero_add]
      push Not at hall
      rcases hall with ⟨r₀, hr₀⟩
      have hle := Finset.single_le_sum (f := fun r : R =>
          if ¬ Good r (a r) then (parallelPOVM e M).densityProb (tensorPowerState n ρ) a else 0)
        (fun r _ => by split_ifs <;> linarith) (Finset.mem_univ r₀)
      simpa only [hr₀, not_false_eq_true, ↓reduceIte] using hle
  have hsum_ineq := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hpt a
  rw [hsum_all, Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    at hsum_ineq
  have hbad : ∀ r : R,
      (∑ a : (r : R) → O r,
        if ¬ Good r (a r) then (parallelPOVM e M).densityProb (tensorPowerState n ρ) a else 0) ≤
        η r := fun r => by
    have hsplit : (∑ a : (r : R) → O r,
        if ¬ Good r (a r) then (parallelPOVM e M).densityProb (tensorPowerState n ρ) a else 0) =
        ∑ x : O r, if ¬ Good r x then
          (M r).densityProb (tensorPowerState n (coordMarginal e r ρ)) x else 0 := by
      have h1 : ∀ a : (r : R) → O r,
          (if ¬ Good r (a r) then (parallelPOVM e M).densityProb (tensorPowerState n ρ) a else 0) =
          ∑ x : O r, if ¬ Good r x then
            (if a r = x then (parallelPOVM e M).densityProb (tensorPowerState n ρ) a else 0)
          else 0 := fun a => by
        rw [Finset.sum_eq_single (a r)]
        · simp
        · intro x _ hx
          by_cases h1 : ¬ Good r x
          · simp [h1, Ne.symm hx]
          · simp [h1]
        · simp
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : ¬ Good r x
      · simp_rw [ite_eq_left hx]
        exact sum_densityProb_parallelPOVM_coord e M ρ r x
      · simp_rw [ite_eq_right hx]
        exact Finset.sum_const_zero
    rw [hsplit]
    have htot : (∑ x : O r, (M r).densityProb (tensorPowerState n (coordMarginal e r ρ)) x) =
      1 := by
      have htr_m : (coordMarginal e r ρ).trace = 1 := by
        simp only [Matrix.trace, Matrix.diag_apply, coordMarginal, of_apply]
        have h1 : ∑ x : α r, ∑ p : ((s : R) → α s) × β,
            (if p.1 r = x then ρ (e.symm p) (e.symm (Function.update p.1 r x, p.2)) else 0) =
            ∑ p : ((s : R) → α s) × β, ρ (e.symm p) (e.symm p) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_eq_single (p.1 r)]
          · simp
          · intro x _ hx; simp [Ne.symm hx]
          · simp
        rw [h1, e.symm.sum_comp (fun y => ρ y y)]
        exact hρ.trace_eq_one
      rw [POVM.sum_densityProb, trace_tensorPowerState, htr_m, one_pow, Complex.one_re]
    have hcomp : (∑ x : O r, if Good r x then
          (M r).densityProb (tensorPowerState n (coordMarginal e r ρ)) x else 0) +
        (∑ x : O r, if ¬ Good r x then
          (M r).densityProb (tensorPowerState n (coordMarginal e r ρ)) x else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← htot]
      refine Finset.sum_congr rfl fun x _ => by by_cases h : Good r x <;> simp [h]
    linarith [hsucc r]
  have hsum_bad : (∑ r : R, ∑ a : (r : R) → O r,
      if ¬ Good r (a r) then (parallelPOVM e M).densityProb (tensorPowerState n ρ) a else 0) ≤
      ∑ r : R, η r := Finset.sum_le_sum fun r _ => hbad r
  linarith

/-- Pullback of a POVM `M` on `n` copies of `γ` along the product-ancilla preparation channel
`ρ_α ↦ reindex e.symm e.symm (ρ_α ⊗ₖ (I_β / d_β))` (`e : γ ≃ α × β`). -/
noncomputable def pullbackProdMaxMixedPOVM {O α β γ : Type*} [Fintype O] [Fintype α] [DecidableEq α]
    [Fintype β] [Nonempty β] [Fintype γ] [DecidableEq γ] {n : ℕ}
    (e : γ ≃ α × β) (M : POVM O (Fin n → γ)) : POVM O (Fin n → α) :=
  { effect := fun a =>
      (((Fintype.card β : ℂ)⁻¹) ^ n) •
        ∑ v : Fin n → β, Matrix.of fun f g : Fin n → α =>
          M.effect a (fun k => e.symm (f k, v k)) (fun k => e.symm (g k, v k))
    posSemidef := fun a => by
      have hcard_pos : (0 : ℝ) < (Fintype.card β : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have heq : (((Fintype.card β : ℂ)⁻¹) ^ n) •
            ∑ v : Fin n → β, Matrix.of (fun f g : Fin n → α =>
              M.effect a (fun k => e.symm (f k, v k)) (fun k => e.symm (g k, v k))) =
          ((((Fintype.card β : ℝ)⁻¹) ^ n) : ℝ) •
            ∑ v : Fin n → β, Matrix.of (fun f g : Fin n → α =>
              M.effect a (fun k => e.symm (f k, v k)) (fun k => e.symm (g k, v k))) := by
        ext f g; simp [Complex.real_smul]
      rw [heq]
      refine Matrix.PosSemidef.smul ?_ (by positivity)
      refine Finset.sum_induction _ (fun X : Matrix (Fin n → α) (Fin n → α) ℂ => X.PosSemidef)
        (fun _ _ h1 h2 => h1.add h2) Matrix.PosSemidef.zero fun v _ => ?_
      exact (M.posSemidef a).submatrix (fun (f : Fin n → α) (k : Fin n) => e.symm (f k, v k))
    sum_effect := by
      ext f g
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, of_apply, Matrix.one_apply]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hinner : ∀ v : Fin n → β,
          ∑ a : O, M.effect a (fun k => e.symm (f k, v k)) (fun k => e.symm (g k, v k)) =
            if f = g then (1 : ℂ) else 0 := fun v => by
        have h := congrFun (congrFun M.sum_effect
          (fun k => e.symm (f k, v k))) (fun k => e.symm (g k, v k))
        simp only [Matrix.sum_apply, Matrix.one_apply] at h
        rw [h]
        have hiff : (fun k => e.symm (f k, v k)) = (fun k => e.symm (g k, v k)) ↔ f = g := by
          constructor
          · intro hfg; funext k
            have hk := congrFun hfg k
            exact (Prod.mk.inj (e.symm.injective hk)).1
          · intro hfg; subst hfg; rfl
        simp only [hiff]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul]
      have hne : (Fintype.card β : ℂ) ^ n ≠ 0 :=
        pow_ne_zero n (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      rw [inv_pow]
      by_cases hfg : f = g
      · subst hfg; simp [hne]
      · simp [hfg] }

theorem densityProb_pullbackProdMaxMixedPOVM {O α β γ : Type*} [Fintype O]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Nonempty β]
    [Fintype γ] [DecidableEq γ] {n : ℕ}
    (e : γ ≃ α × β) (M : POVM O (Fin n → γ)) (ρ : Matrix α α ℂ) (a : O) :
    (pullbackProdMaxMixedPOVM e M).densityProb (tensorPowerState n ρ) a =
      M.densityProb (tensorPowerState n
        (Matrix.reindex e.symm e.symm
          (ρ ⊗ₖ (((Fintype.card β : ℂ)⁻¹) • (1 : Matrix β β ℂ))))) a := by
  let eN : (Fin n → γ) ≃ (Fin n → α) × (Fin n → β) :=
    { toFun := fun f => (fun k => (e (f k)).1, fun k => (e (f k)).2)
      invFun := fun p k => e.symm (p.1 k, p.2 k)
      left_inv := fun f => by funext k; simp
      right_inv := fun p => by ext k <;> simp }
  change ((pullbackProdMaxMixedPOVM e M).effect a * tensorPowerState n ρ).trace.re =
    (M.effect a * tensorPowerState n
      (Matrix.reindex e.symm e.symm
        (ρ ⊗ₖ (((Fintype.card β : ℂ)⁻¹) • (1 : Matrix β β ℂ))))).trace.re
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  symm
  rw [← eN.symm.sum_comp]
  simp_rw [← eN.symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  have hinner : ∀ (f g : Fin n → α) (v : Fin n → β),
      ∑ v' : Fin n → β,
        M.effect a (eN.symm (f, v)) (eN.symm (g, v')) *
          tensorPowerState n
            (Matrix.reindex e.symm e.symm (ρ ⊗ₖ (((Fintype.card β : ℂ)⁻¹) • (1 : Matrix β β ℂ))))
            (eN.symm (g, v')) (eN.symm (f, v)) =
      M.effect a (fun k => e.symm (f k, v k)) (fun k => e.symm (g k, v k)) *
        ((((Fintype.card β : ℂ)⁻¹) ^ n) * tensorPowerState n ρ g f) := fun f g v => by
    rw [Finset.sum_eq_single v]
    · simp only [tensorPowerState_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm, kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        eN, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply, ↓reduceIte, mul_one]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    · intro v' _ hv'
      obtain ⟨k, hk⟩ : ∃ k : Fin n, v' k ≠ v k := by
        by_contra hall; push Not at hall; exact hv' (funext hall)
      have h0 : ∏ j : Fin n,
          (Matrix.reindex e.symm e.symm (ρ ⊗ₖ (((Fintype.card β : ℂ)⁻¹) • (1 : Matrix β β ℂ))))
            (e.symm (g j, v' j)) (e.symm (f j, v j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (by
          simp [Matrix.reindex_apply, kroneckerMap_apply, hk])
      simp only [tensorPowerState_apply, eN, Equiv.coe_fn_symm_mk]
      rw [h0, mul_zero]
    · simp
  simp_rw [hinner]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [pullbackProdMaxMixedPOVM, Matrix.smul_apply, Matrix.sum_apply, of_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => by ring

end POVMCombinators

/-! ### Product quantum Markov chains `ρ_{AB} ⊗ (I_C / d_C)` and `(I_A / d_A) ⊗ ρ_{BC}` -/

section ProductQMC

/-- Embed a bipartite state `ρAB` on `A × B` as `ρAB ⊗ (I_C / d_C)` on `A × (B × C)`. -/
noncomputable def embedABProdMaxMixed {A B C : Type*} [Fintype C] [DecidableEq C]
    (ρAB : Matrix (A × B) (A × B) ℂ) : Matrix (A × B × C) (A × B × C) ℂ :=
  ((Fintype.card C : ℂ)⁻¹) • liftAB (C := C) ρAB

/-- Embed a bipartite state `ρBC` on `B × C` as `(I_A / d_A) ⊗ ρBC` on `A × (B × C)`. -/
noncomputable def embedBCProdMaxMixed {A B C : Type*} [Fintype A] [DecidableEq A]
    (ρBC : Matrix (B × C) (B × C) ℂ) : Matrix (A × B × C) (A × B × C) ℂ :=
  ((Fintype.card A : ℂ)⁻¹) • liftBC (A := A) ρBC

theorem embedABProdMaxMixed_eq_reindex {A B C : Type*} [Fintype C] [DecidableEq C]
    (ρAB : Matrix (A × B) (A × B) ℂ) :
    embedABProdMaxMixed (C := C) ρAB =
      Matrix.reindex (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C)
        (ρAB ⊗ₖ (((Fintype.card C : ℂ)⁻¹) • (1 : Matrix C C ℂ))) := by
  ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
  simp only [embedABProdMaxMixed, liftAB_apply, Matrix.smul_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, kroneckerMap_apply, Matrix.one_apply,
    smul_eq_mul]
  ring

theorem embedBCProdMaxMixed_eq_reindex {A B C : Type*} [Fintype A] [DecidableEq A]
    (ρBC : Matrix (B × C) (B × C) ℂ) :
    embedBCProdMaxMixed (A := A) ρBC =
      Matrix.reindex (Equiv.prodComm (B × C) A) (Equiv.prodComm (B × C) A)
        (ρBC ⊗ₖ (((Fintype.card A : ℂ)⁻¹) • (1 : Matrix A A ℂ))) := by
  ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
  simp only [embedBCProdMaxMixed, liftBC_apply, Matrix.smul_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk,
    kroneckerMap_apply, Matrix.one_apply, smul_eq_mul]
  ring

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
variable [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- Helper: `(1_A ⊗ supportProj (Tr_A ρAB)) * ρAB = ρAB` for any PSD `ρAB`. -/
private theorem one_kronecker_supportProj_mul_eq {ρAB : Matrix (A × B) (A × B) ℂ}
    (hρAB : ρAB.PosSemidef) :
    ((1 : Matrix A A ℂ) ⊗ₖ supportProj (partialTraceLeft ρAB)) * ρAB = ρAB := by
  set ρB := partialTraceLeft ρAB
  have hρB : ρB.PosSemidef := posSemidef_partialTraceLeft hρAB
  set Q : Matrix B B ℂ := 1 - supportProj ρB
  have hQh : Qᴴ = Q := by
    simp only [Q, conjTranspose_sub, conjTranspose_one, (posSemidef_supportProj ρB).isHermitian.eq]
  have hQ2 : Q * Q = Q := by
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      supportProj_mul_supportProj hρB.isHermitian]
    abel
  have hQρB : Q * ρB = 0 := by
    simp only [Q, Matrix.sub_mul, Matrix.one_mul, supportProj_mul_self_eq hρB, sub_self]
  set P : Matrix (A × B) (A × B) ℂ := (1 : Matrix A A ℂ) ⊗ₖ Q
  have hPh : Pᴴ = P := by simp only [P, conjTranspose_kronecker, conjTranspose_one, hQh]
  have hP2 : P * P = P := by simp only [P, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hQ2]
  have hhs0 : hilbertSchmidtNorm (P * CFC.sqrt ρAB) ^ 2 = 0 := by
    have hsAh : (CFC.sqrt ρAB)ᴴ = CFC.sqrt ρAB :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρAB)).isHermitian.eq
    rw [hilbertSchmidtNorm_sq, conjTranspose_mul, hPh, hsAh]
    have htr : (CFC.sqrt ρAB * P * (P * CFC.sqrt ρAB)).trace = (P * ρAB).trace := by
      calc (CFC.sqrt ρAB * P * (P * CFC.sqrt ρAB)).trace
          = (CFC.sqrt ρAB * (P * P) * CFC.sqrt ρAB).trace := by simp only [Matrix.mul_assoc]
        _ = (CFC.sqrt ρAB * P * CFC.sqrt ρAB).trace := by rw [hP2]
        _ = (P * CFC.sqrt ρAB * CFC.sqrt ρAB).trace :=
            (Matrix.trace_mul_cycle P (CFC.sqrt ρAB) (CFC.sqrt ρAB)).symm
        _ = (P * (CFC.sqrt ρAB * CFC.sqrt ρAB)).trace := by rw [Matrix.mul_assoc]
        _ = (P * ρAB).trace := by rw [CFC.sqrt_mul_sqrt_self ρAB hρAB.nonneg]
    rw [htr]
    have htr0 : (P * ρAB).trace = (Q * ρB).trace := by
      simp only [P, ρB, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        kroneckerMap_apply, Matrix.one_apply, partialTraceLeft_apply]
      calc ∑ a : A, ∑ b : B, ∑ a' : A, ∑ b' : B,
              (if a = a' then 1 else 0) * Q b b' * ρAB (a', b') (a, b)
          = ∑ a : A, ∑ b : B, ∑ b' : B, Q b b' * ρAB (a, b') (a, b) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_eq_single a]
            · simp
            · intro a' _ ha'; exact Finset.sum_eq_zero fun b' _ => by simp [Ne.symm ha']
            · simp
        _ = ∑ b : B, ∑ b' : B, Q b b' * ∑ a : A, ρAB (a, b') (a, b) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b' _ => (Finset.mul_sum ..).symm
    rw [htr0, hQρB, trace_zero, Complex.zero_re]
  have hPsqrt : P * CFC.sqrt ρAB = 0 := by
    have h0 : hilbertSchmidtNorm (P * CFC.sqrt ρAB) = 0 := by
      nlinarith [hilbertSchmidtNorm_nonneg (P * CFC.sqrt ρAB)]
    exact (hilbertSchmidtNorm_eq_zero_iff _).mp h0
  have hPρ : P * ρAB = 0 := by
    calc P * ρAB = P * (CFC.sqrt ρAB * CFC.sqrt ρAB) := by
            rw [CFC.sqrt_mul_sqrt_self ρAB hρAB.nonneg]
      _ = (P * CFC.sqrt ρAB) * CFC.sqrt ρAB := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hPsqrt, Matrix.zero_mul]
  have hsplit : P = 1 - (1 : Matrix A A ℂ) ⊗ₖ supportProj ρB := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [P, Q, Matrix.sub_apply, kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
  rw [hsplit, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hPρ
  exact hPρ.symm

/-- `embedABProdMaxMixed ρAB = ρAB ⊗ (I_C / d_C)` is a quantum Markov chain for every density
matrix `ρAB`. -/
theorem isQuantumMarkovChain_embedABProdMaxMixed [Nonempty C]
    {ρAB : Matrix (A × B) (A × B) ℂ} (hρAB : IsDensityMatrix ρAB) :
    IsQuantumMarkovChain (embedABProdMaxMixed (C := C) ρAB) := by
  have hc_pos : (0 : ℝ) < (Fintype.card C : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc_ne : (Fintype.card C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdens : IsDensityMatrix (embedABProdMaxMixed (C := C) ρAB) := by
    rw [embedABProdMaxMixed_eq_reindex]
    refine isDensityMatrix_reindex (Equiv.prodAssoc A B C) ⟨?_, ?_⟩
    · have h1 : (((Fintype.card C : ℂ)⁻¹) • (1 : Matrix C C ℂ)).PosSemidef := by
        have heq : (((Fintype.card C : ℂ)⁻¹) • (1 : Matrix C C ℂ)) =
            ((Fintype.card C : ℝ)⁻¹ : ℝ) • (1 : Matrix C C ℂ) := by
          ext i j; simp [Complex.real_smul]
        rw [heq]; exact Matrix.PosSemidef.one.smul (inv_nonneg.mpr hc_pos.le)
      exact hρAB.posSemidef.kronecker h1
    · rw [Matrix.trace_kronecker, hρAB.trace_eq_one, one_mul, trace_smul, trace_one, smul_eq_mul,
        inv_mul_cancel₀ hc_ne]
  have hptC : partialTraceC (embedABProdMaxMixed (C := C) ρAB) = ρAB := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [partialTraceC_eq, partialTraceRight_apply, embedABProdMaxMixed, liftAB_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Equiv.prodAssoc_apply,
      Matrix.smul_apply, smul_eq_mul, ↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp [hc_ne]
  have hptA : partialTraceA (embedABProdMaxMixed (C := C) ρAB) =
      partialTraceLeft ρAB ⊗ₖ (((Fintype.card C : ℂ)⁻¹) • (1 : Matrix C C ℂ)) := by
    ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
    simp only [partialTraceA_eq, partialTraceLeft_apply, embedABProdMaxMixed, liftAB_apply,
      Matrix.smul_apply, kroneckerMap_apply, Matrix.one_apply, smul_eq_mul, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  have hmargB : marginalB (embedABProdMaxMixed (C := C) ρAB) = partialTraceLeft ρAB := by
    rw [marginalB_eq_partialTraceLeft_partialTraceC, hptC]
  set ρB := partialTraceLeft ρAB
  have hρB : ρB.PosSemidef := posSemidef_partialTraceLeft hρAB.posSemidef
  have hsqrtBC : CFC.sqrt (partialTraceA (embedABProdMaxMixed (C := C) ρAB)) =
      CFC.sqrt ρB ⊗ₖ ((Real.sqrt (Fintype.card C : ℝ)⁻¹ : ℂ) • (1 : Matrix C C ℂ)) := by
    rw [hptA]
    have hpsd_rhs :
        (CFC.sqrt ρB ⊗ₖ
          ((Real.sqrt (Fintype.card C : ℝ)⁻¹ : ℂ) • (1 : Matrix C C ℂ))).PosSemidef := by
      have hsC : ((Real.sqrt (Fintype.card C : ℝ)⁻¹ : ℂ) • (1 : Matrix C C ℂ)).PosSemidef := by
        have heq : ((Real.sqrt (Fintype.card C : ℝ)⁻¹ : ℂ) • (1 : Matrix C C ℂ)) =
            (Real.sqrt (Fintype.card C : ℝ)⁻¹ : ℝ) • (1 : Matrix C C ℂ) := by
          ext i j; simp [Complex.real_smul]
        rw [heq]; exact Matrix.PosSemidef.one.smul (Real.sqrt_nonneg _)
      exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρB)).kronecker hsC
    have hpsd_lhs :
        (ρB ⊗ₖ (((Fintype.card C : ℂ)⁻¹) • (1 : Matrix C C ℂ))).PosSemidef := by
      have h1 : (((Fintype.card C : ℂ)⁻¹) • (1 : Matrix C C ℂ)).PosSemidef := by
        have heq : (((Fintype.card C : ℂ)⁻¹) • (1 : Matrix C C ℂ)) =
            ((Fintype.card C : ℝ)⁻¹ : ℝ) • (1 : Matrix C C ℂ) := by
          ext i j; simp [Complex.real_smul]
        rw [heq]; exact Matrix.PosSemidef.one.smul (inv_nonneg.mpr hc_pos.le)
      exact hρB.kronecker h1
    refine (CFC.sqrt_eq_iff _ _ hpsd_lhs.nonneg hpsd_rhs.nonneg).mpr ?_
    rw [← Matrix.mul_kronecker_mul, CFC.sqrt_mul_sqrt_self ρB hρB.nonneg,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (inv_nonneg.mpr hc_pos.le)]
    push_cast; rfl
  refine ⟨hdens, ?_⟩
  rw [petzRecoveryState_eq, petzTripartiteState_eq, hptC, hmargB, hsqrtBC]
  have hliftBC_smul : ∀ (c : ℂ) (Y : Matrix (B × C) (B × C) ℂ),
      liftBC (A := A) (c • Y) = c • liftBC (A := A) Y := fun c Y => by
    ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩; simp [liftBC_apply]
  have hL : liftBC (A := A) (CFC.sqrt ρB ⊗ₖ
        ((Real.sqrt (Fintype.card C : ℝ)⁻¹ : ℂ) • (1 : Matrix C C ℂ))) *
      liftB (A := A) (C := C) (matrixInvSqrt ρB) =
      (Real.sqrt (Fintype.card C : ℝ)⁻¹ : ℂ) • liftB (A := A) (C := C) (supportProj ρB) := by
    have h1 : CFC.sqrt ρB ⊗ₖ ((Real.sqrt (Fintype.card C : ℝ)⁻¹ : ℂ) • (1 : Matrix C C ℂ)) =
        (Real.sqrt (Fintype.card C : ℝ)⁻¹ : ℂ) • (CFC.sqrt ρB ⊗ₖ (1 : Matrix C C ℂ)) := by
      ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩; simp [kroneckerMap_apply]; ring
    rw [h1, hliftBC_smul, Matrix.smul_mul, ← liftB_eq_liftBC (A := A) (C := C) (CFC.sqrt ρB),
      ← liftB_mul, sqrt_mul_matrixInvSqrt hρB]
  have hR : liftB (A := A) (C := C) (matrixInvSqrt ρB) *
      liftBC (A := A) (CFC.sqrt ρB ⊗ₖ
        ((Real.sqrt (Fintype.card C : ℝ)⁻¹ : ℂ) • (1 : Matrix C C ℂ))) =
      (Real.sqrt (Fintype.card C : ℝ)⁻¹ : ℂ) • liftB (A := A) (C := C) (supportProj ρB) := by
    have h1 : CFC.sqrt ρB ⊗ₖ ((Real.sqrt (Fintype.card C : ℝ)⁻¹ : ℂ) • (1 : Matrix C C ℂ)) =
        (Real.sqrt (Fintype.card C : ℝ)⁻¹ : ℂ) • (CFC.sqrt ρB ⊗ₖ (1 : Matrix C C ℂ)) := by
      ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩; simp [kroneckerMap_apply]; ring
    rw [h1, hliftBC_smul, Matrix.mul_smul, ← liftB_eq_liftBC (A := A) (C := C) (CFC.sqrt ρB),
      ← liftB_mul, matrixInvSqrt_mul_sqrt hρB]
  have hsupp_l : liftB (A := A) (C := C) (supportProj ρB) * liftAB (C := C) ρAB =
      liftAB (C := C) ρAB := by
    rw [liftB_eq_liftAB (A := A) (C := C) (supportProj ρB), ← liftAB_mul,
      one_kronecker_supportProj_mul_eq hρAB.posSemidef]
  have hsupp_r : liftAB (C := C) ρAB * liftB (A := A) (C := C) (supportProj ρB) =
      liftAB (C := C) ρAB := by
    have h1 := congrArg Matrix.conjTranspose hsupp_l
    rw [conjTranspose_mul, liftB_conjTranspose, liftAB_conjTranspose,
      (posSemidef_supportProj ρB).isHermitian.eq, hρAB.posSemidef.isHermitian.eq] at h1
    exact h1
  calc embedABProdMaxMixed (C := C) ρAB
      = ((Fintype.card C : ℂ)⁻¹) • liftAB (C := C) ρAB := rfl
    _ = ((Real.sqrt (Fintype.card C : ℝ)⁻¹ : ℂ) * (Real.sqrt (Fintype.card C : ℝ)⁻¹ : ℂ)) •
          liftAB (C := C) ρAB := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (inv_nonneg.mpr hc_pos.le)]; push_cast; rfl
    _ = ((Real.sqrt (Fintype.card C : ℝ)⁻¹ : ℂ) • liftB (A := A) (C := C) (supportProj ρB)) *
          liftAB (C := C) ρAB *
          ((Real.sqrt (Fintype.card C : ℝ)⁻¹ : ℂ) • liftB (A := A) (C := C) (supportProj ρB)) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsupp_l, hsupp_r]
    _ = (liftBC (A := A) (CFC.sqrt ρB ⊗ₖ
          ((Real.sqrt (Fintype.card C : ℝ)⁻¹ : ℂ) • (1 : Matrix C C ℂ))) *
          liftB (A := A) (C := C) (matrixInvSqrt ρB)) *
        liftAB (C := C) ρAB *
        (liftB (A := A) (C := C) (matrixInvSqrt ρB) *
          liftBC (A := A) (CFC.sqrt ρB ⊗ₖ
            ((Real.sqrt (Fintype.card C : ℝ)⁻¹ : ℂ) • (1 : Matrix C C ℂ)))) := by
        rw [hL, hR]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- `embedBCProdMaxMixed ρBC = (I_A / d_A) ⊗ ρBC` is a quantum Markov chain for every density
matrix `ρBC`. -/
theorem isQuantumMarkovChain_embedBCProdMaxMixed [Nonempty A]
    {ρBC : Matrix (B × C) (B × C) ℂ} (hρBC : IsDensityMatrix ρBC) :
    IsQuantumMarkovChain (embedBCProdMaxMixed (A := A) ρBC) := by
  have ha_pos : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have ha_ne : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdens : IsDensityMatrix (embedBCProdMaxMixed (A := A) ρBC) := by
    rw [embedBCProdMaxMixed_eq_reindex]
    refine isDensityMatrix_reindex (Equiv.prodComm (B × C) A) ⟨?_, ?_⟩
    · have h1 : (((Fintype.card A : ℂ)⁻¹) • (1 : Matrix A A ℂ)).PosSemidef := by
        have heq : (((Fintype.card A : ℂ)⁻¹) • (1 : Matrix A A ℂ)) =
            ((Fintype.card A : ℝ)⁻¹ : ℝ) • (1 : Matrix A A ℂ) := by
          ext i j; simp [Complex.real_smul]
        rw [heq]; exact Matrix.PosSemidef.one.smul (inv_nonneg.mpr ha_pos.le)
      exact hρBC.posSemidef.kronecker h1
    · rw [Matrix.trace_kronecker, hρBC.trace_eq_one, one_mul, trace_smul, trace_one, smul_eq_mul,
        inv_mul_cancel₀ ha_ne]
  have hptA : partialTraceA (embedBCProdMaxMixed (A := A) ρBC) = ρBC := by
    ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
    simp only [partialTraceA_eq, partialTraceLeft_apply, embedBCProdMaxMixed, liftBC_apply,
      Matrix.smul_apply, smul_eq_mul, ↓reduceIte, one_mul, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp [ha_ne]
  have hptC : partialTraceC (embedBCProdMaxMixed (A := A) ρBC) =
      (((Fintype.card A : ℂ)⁻¹) • (1 : Matrix A A ℂ)) ⊗ₖ partialTraceRight ρBC := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [partialTraceC_eq, partialTraceRight_apply, embedBCProdMaxMixed, liftBC_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Equiv.prodAssoc_apply,
      Matrix.smul_apply, kroneckerMap_apply, Matrix.one_apply, smul_eq_mul, ← Finset.mul_sum]
    ring
  have hmargB : marginalB (embedBCProdMaxMixed (A := A) ρBC) = partialTraceRight ρBC := by
    rw [marginalB_eq, hptA]
  set ρB := partialTraceRight ρBC
  have hρB : ρB.PosSemidef := posSemidef_partialTraceRight hρBC.posSemidef
  have hmid : liftB (A := A) (C := C) (matrixInvSqrt ρB) *
      liftAB (C := C) ((((Fintype.card A : ℂ)⁻¹) • (1 : Matrix A A ℂ)) ⊗ₖ ρB) *
      liftB (A := A) (C := C) (matrixInvSqrt ρB) =
      ((Fintype.card A : ℂ)⁻¹) • liftB (A := A) (C := C) (supportProj ρB) := by
    have h1 : liftAB (C := C) ((((Fintype.card A : ℂ)⁻¹) • (1 : Matrix A A ℂ)) ⊗ₖ ρB) =
        ((Fintype.card A : ℂ)⁻¹) • liftB (A := A) (C := C) ρB := by
      ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
      simp [liftAB_apply, liftB_apply, kroneckerMap_apply, Matrix.one_apply]
    rw [h1, Matrix.mul_smul, Matrix.smul_mul, ← liftB_mul, ← liftB_mul,
      matrixInvSqrt_mul_self_mul_matrixInvSqrt hρB]
  refine ⟨hdens, ?_⟩
  rw [petzRecoveryState_eq, petzTripartiteState_eq, hptA, hptC, hmargB]
  calc embedBCProdMaxMixed (A := A) ρBC
      = ((Fintype.card A : ℂ)⁻¹) • liftBC (A := A) ρBC := rfl
    _ = ((Fintype.card A : ℂ)⁻¹) •
          liftBC (A := A) (CFC.sqrt ρBC * (supportProj ρB ⊗ₖ (1 : Matrix C C ℂ)) *
            CFC.sqrt ρBC) := by
        rw [sqrt_mul_supportProj_kronecker_one hρBC.posSemidef rfl,
          CFC.sqrt_mul_sqrt_self ρBC hρBC.posSemidef.nonneg]
    _ = liftBC (A := A) (CFC.sqrt ρBC) *
          (((Fintype.card A : ℂ)⁻¹) • liftB (A := A) (C := C) (supportProj ρB)) *
          liftBC (A := A) (CFC.sqrt ρBC) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, liftB_eq_liftBC (A := A) (C := C) (supportProj ρB),
          ← liftBC_mul, ← liftBC_mul]
    _ = _ := by
        rw [← hmid]; simp only [Matrix.mul_assoc]

end ProductQMC

end

end Papers.arxiv_2209_02240
