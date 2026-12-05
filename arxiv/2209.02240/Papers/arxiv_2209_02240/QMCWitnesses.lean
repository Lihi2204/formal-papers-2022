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
import Papers.arxiv_2209_02240.Prelims
import Papers.arxiv_2209_02240.ProtocolLift
import Papers.arxiv_2209_02240.QMCSymmetry

/-!
# Left/Right Petz Separation Witness and Joint Non-Vacuity Witnesses

This module provides:

* `theorem_3_left_right_petz_separation`: an explicit one-parameter pure-state family on
  `Fin 2 × Fin 2 × Fin 2` proving a quadratic separation (`‖ρ - petzRecoveryStateLeft ρ‖₁ ≤ 2 s²`
  vs `‖ρ - petzRecoveryState ρ‖₁ ≥ s / 16`) between the left and right Petz recovery distances on
  non-Markov states (`## Formalization Notes`, Theorem 3, `main.tex` L1242–1245).
* `qmc_nontrivial_witness`: unconditional non-degenerate witness of two distinct tripartite
  quantum Markov chains on `Fin 2 × Fin 2 × Fin 2`.
* `non_qmc_nontrivial_witness`: unconditional non-degenerate witness of a non-Markov tripartite
  density matrix on `Fin 2 × Fin 2 × Fin 2`.
* `multipartite_qmc_nontrivial_witness`: unconditional non-degenerate witness of a nontrivial
  `4`-partite quantum Markov chain on `Fin 4 → Fin 2` (for Theorem 4 and Remark 4.2).
-/

namespace Papers.arxiv_2209_02240

open Matrix ComplexOrder Cslib.Quantum
open scoped MatrixOrder BigOperators Kronecker ComplexConjugate

public section

private theorem posSemidef_vecMulVec_star {ι : Type*} (v : ι → ℂ) :
    (Matrix.vecMulVec v (star v)).PosSemidef := by
  let C : Matrix ι Unit ℂ := Matrix.of fun i _ => v i
  have h1 : Matrix.vecMulVec v (star v) = C * Cᴴ := by
    ext i j; simp [C, Matrix.vecMulVec, Matrix.mul_apply, conjTranspose_apply]
  rw [h1]
  simpa only [conjTranspose_conjTranspose] using posSemidef_conjTranspose_mul_self Cᴴ

private theorem vecMulVec_mul_vecMulVec {ι : Type*} [Fintype ι] (u v w z : ι → ℂ) :
    Matrix.vecMulVec u (star v) * Matrix.vecMulVec w (star z) =
      (star v ⬝ᵥ w) • Matrix.vecMulVec u (star z) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

private theorem vecMulVec_conjTranspose {ι : Type*} (u v : ι → ℂ) :
    (Matrix.vecMulVec u (star v))ᴴ = Matrix.vecMulVec v (star u) := by
  ext i j
  simp [Matrix.vecMulVec_apply, conjTranspose_apply, mul_comm]

private theorem trace_vecMulVec_star {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    (Matrix.vecMulVec u (star v)).trace = star v ⬝ᵥ u := by
  simp [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct, mul_comm]

/-! ### Left/Right Petz Separation Witness (`## Formalization Notes`, Theorem 3) -/

section SeparationWitness

private def sepVec (s sq : ℝ) : Fin 2 × Fin 2 × Fin 2 → ℂ := fun x =>
  if x = (0, 0, 0) then (sq : ℂ)
  else if x = (0, 1, 1) then (sq : ℂ)
  else if x = (1, 0, 0) then (s : ℂ)
  else 0

private def sepState (s sq : ℝ) :
    Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ :=
  Matrix.vecMulVec (sepVec s sq) (star (sepVec s sq))

private theorem isDensityMatrix_sepState {s sq : ℝ}
    (hsq2 : sq ^ 2 = (1 - s ^ 2) / 2) :
    IsDensityMatrix (sepState s sq) := by
  refine ⟨posSemidef_vecMulVec_star (sepVec s sq), ?_⟩
  simp only [sepState, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, sepVec]
  simp only [↓reduceIte, Prod.mk.injEq, zero_ne_one, one_ne_zero, and_false, and_true,
    star_zero, mul_zero, add_zero, zero_add, Complex.star_def, Complex.conj_ofReal]
  have h1 : (sq : ℂ) * (sq : ℂ) + (sq : ℂ) * (sq : ℂ) + (s : ℂ) * (s : ℂ) =
      ((sq ^ 2 + sq ^ 2 + s ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, hsq2]
  norm_cast; ring

private theorem matrixInvSqrt_marginalB_sepState {s p q sp sq : ℝ}
    (hp_pos : 0 < p) (hq_pos : 0 < q) (hp_eq : p = (1 + s ^ 2) / 2)
    (hq_eq : q = (1 - s ^ 2) / 2) (hsp_pos : 0 < sp) (hsq_pos : 0 < sq)
    (hsp2 : sp ^ 2 = p) (hsq2 : sq ^ 2 = q) :
    matrixInvSqrt (marginalB (sepState s sq)) =
      Matrix.diagonal fun b : Fin 2 =>
        if b = 0 then ((sp⁻¹ : ℝ) : ℂ) else ((sq⁻¹ : ℝ) : ℂ) := by
  have hsp_mul : sp * sp = p := by nlinarith
  have hsq_mul : sq * sq = q := by nlinarith
  have hρ_d := isDensityMatrix_sepState (hsq2.trans hq_eq)
  have hρB : marginalB (sepState s sq) =
      Matrix.diagonal fun b : Fin 2 => if b = 0 then (p : ℂ) else (q : ℂ) := by
    ext b₁ b₂
    fin_cases b₁ <;> fin_cases b₂
    · simp only [marginalB_eq, partialTraceA_eq, partialTraceLeft_apply, partialTraceRight_apply,
        sepState, Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
        Fin.sum_univ_two, sepVec, Fin.zero_eta, Fin.isValue, Matrix.diagonal_apply_eq,
        ↓reduceIte, Prod.mk.injEq, zero_ne_one, one_ne_zero, and_false, and_true, map_zero,
        mul_zero, add_zero]
      have h1 : (sq : ℂ) * (sq : ℂ) + (s : ℂ) * (s : ℂ) = ((sq ^ 2 + s ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [h1, hsq2]; norm_cast; linarith
    · simp [marginalB_eq, partialTraceA_eq, partialTraceLeft_apply, partialTraceRight_apply,
        sepState, Matrix.vecMulVec_apply, Fin.sum_univ_two, sepVec]
    · simp [marginalB_eq, partialTraceA_eq, partialTraceLeft_apply, partialTraceRight_apply,
        sepState, Matrix.vecMulVec_apply, Fin.sum_univ_two, sepVec]
    · simp only [marginalB_eq, partialTraceA_eq, partialTraceLeft_apply, partialTraceRight_apply,
        sepState, Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
        Fin.sum_univ_two, sepVec, Fin.mk_one, Fin.isValue, Matrix.diagonal_apply_eq,
        one_ne_zero, zero_ne_one, ↓reduceIte, Prod.mk.injEq, and_false, and_true, map_zero,
        mul_zero, add_zero, zero_add]
      have h1 : (sq : ℂ) * (sq : ℂ) = ((sq ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h1, hsq2]
  let Dinv : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal fun b : Fin 2 => if b = 0 then ((sp⁻¹ : ℝ) : ℂ) else ((sq⁻¹ : ℝ) : ℂ)
  let Dsq : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal fun b : Fin 2 => if b = 0 then (sp : ℂ) else (sq : ℂ)
  have hDsq_psd : Dsq.PosSemidef := Matrix.PosSemidef.diagonal fun b => by
    fin_cases b
    · simp only [Fin.zero_eta, ↓reduceIte]; exact Complex.nonneg_iff.mpr ⟨hsp_pos.le, rfl⟩
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte]
      exact Complex.nonneg_iff.mpr ⟨hsq_pos.le, rfl⟩
  have hDsq2 : Dsq * Dsq = marginalB (sepState s sq) := by
    rw [hρB, Matrix.diagonal_mul_diagonal]
    congr 1; funext b; fin_cases b
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]; exact_mod_cast hsp_mul
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]; exact_mod_cast hsq_mul
  have hsqrtB : CFC.sqrt (marginalB (sepState s sq)) = Dsq :=
    (CFC.sqrt_eq_iff (marginalB (sepState s sq)) Dsq
      (isDensityMatrix_marginalB hρ_d).posSemidef.nonneg hDsq_psd.nonneg).mpr hDsq2
  have hB_pd : (marginalB (sepState s sq)).PosDef := by
    rw [hρB]
    refine Matrix.PosDef.diagonal fun b => ?_
    fin_cases b
    · simp only [Fin.zero_eta, ↓reduceIte]; exact Complex.pos_iff.mpr ⟨hp_pos, rfl⟩
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte]; exact Complex.pos_iff.mpr ⟨hq_pos, rfl⟩
  have hprod : Dsq * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
        ↓reduceIte]
      norm_cast; exact mul_inv_cancel₀ hsp_pos.ne'
    · simp
    · simp
    · simp only [Fin.mk_one, Fin.isValue, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
        one_ne_zero, ↓reduceIte]
      norm_cast; exact mul_inv_cancel₀ hsq_pos.ne'
  calc matrixInvSqrt (marginalB (sepState s sq))
      = matrixInvSqrt (marginalB (sepState s sq)) * 1 := (Matrix.mul_one _).symm
    _ = matrixInvSqrt (marginalB (sepState s sq)) *
          (CFC.sqrt (marginalB (sepState s sq)) * Dinv) := by rw [hsqrtB, hprod]
    _ = (matrixInvSqrt (marginalB (sepState s sq)) *
          CFC.sqrt (marginalB (sepState s sq))) * Dinv := by rw [Matrix.mul_assoc]
    _ = Dinv := by
        rw [matrixInvSqrt_mul_sqrt hB_pd.posSemidef, supportProj_eq_one_of_posDef hB_pd,
          Matrix.one_mul]

private theorem sepState_left_petz_le {s p q sp sq : ℝ}
    (hp_pos : 0 < p) (hq_pos : 0 < q) (hp_eq : p = (1 + s ^ 2) / 2)
    (hq_eq : q = (1 - s ^ 2) / 2) (hsp_pos : 0 < sp) (hsq_pos : 0 < sq)
    (hsp2 : sp ^ 2 = p) (hsq2 : sq ^ 2 = q) :
    (sepState s sq - petzRecoveryStateLeft (sepState s sq)).traceNorm ≤ 2 * s ^ 2 := by
  have hp_sub_q : p - q = s ^ 2 := by linarith
  have hsp_mul : sp * sp = p := by nlinarith
  have hsq_mul : sq * sq = q := by nlinarith
  have hρ_d := isDensityMatrix_sepState (hsq2.trans hq_eq)
  have hinvB := matrixInvSqrt_marginalB_sepState hp_pos hq_pos hp_eq hq_eq hsp_pos hsq_pos hsp2 hsq2
  have hsp_ne : (sp : ℂ) ≠ 0 := by exact_mod_cast hsp_pos.ne'
  have hsq_ne : (sq : ℂ) ≠ 0 := by exact_mod_cast hsq_pos.ne'
  have hq_add_s : (sq : ℂ) * (sq : ℂ) + (s : ℂ) * (s : ℂ) = (sp : ℂ) * (sp : ℂ) := by
    have h1 : sq * sq + s * s = sp * sp := by nlinarith
    exact_mod_cast h1
  let u₀ : Fin 2 × Fin 2 → ℂ := fun ab =>
    if ab = (0, 0) then ((sq / sp : ℝ) : ℂ) else if ab = (1, 0) then ((s / sp : ℝ) : ℂ) else 0
  let u₁ : Fin 2 × Fin 2 → ℂ := fun ab => if ab = (0, 1) then 1 else 0
  have hu00 : star u₀ ⬝ᵥ u₀ = 1 := by
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, u₀, Pi.star_apply,
      Complex.conj_ofReal]
    field_simp [hsp_ne]
    linear_combination hq_add_s
  have hu11 : star u₁ ⬝ᵥ u₁ = 1 := by simp [dotProduct, u₁]
  have hu01 : star u₀ ⬝ᵥ u₁ = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rcases x with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [u₀, u₁]
  have hu10 : star u₁ ⬝ᵥ u₀ = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rcases x with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [u₀, u₁]
  let SAB : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    (sp : ℂ) • Matrix.vecMulVec u₀ (star u₀) + (sq : ℂ) • Matrix.vecMulVec u₁ (star u₁)
  have hSAB_psd : SAB.PosSemidef := by
    have hsm : SAB = sp • Matrix.vecMulVec u₀ (star u₀) + sq • Matrix.vecMulVec u₁ (star u₁) := by
      ext i j; simp [SAB, Complex.real_smul]
    rw [hsm]
    exact ((posSemidef_vecMulVec_star u₀).smul hsp_pos.le).add
      ((posSemidef_vecMulVec_star u₁).smul hsq_pos.le)
  have hSAB2 : SAB * SAB = partialTraceC (sepState s sq) := by
    have hSAB_sq : SAB * SAB = ((sp : ℂ) * (sp : ℂ)) • Matrix.vecMulVec u₀ (star u₀) +
        ((sq : ℂ) * (sq : ℂ)) • Matrix.vecMulVec u₁ (star u₁) := by
      simp only [SAB, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        vecMulVec_mul_vecMulVec, hu00, hu11, hu01, hu10, one_smul, zero_smul, smul_zero,
        add_zero, zero_add, smul_smul]
    rw [hSAB_sq]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp [partialTraceC_apply, sepState, Matrix.vecMulVec_apply, Pi.star_apply,
        Complex.conj_ofReal, u₀, u₁, sepVec] <;>
      field_simp [hsp_ne]
  have hsqrtAB : CFC.sqrt (partialTraceC (sepState s sq)) = SAB :=
    (CFC.sqrt_eq_iff (partialTraceC (sepState s sq)) SAB
      (isDensityMatrix_partialTraceC hρ_d).posSemidef.nonneg hSAB_psd.nonneg).mpr hSAB2
  let e₀ : Fin 2 × Fin 2 × Fin 2 → ℂ := fun x =>
    if x = (0, 0, 0) then ((sq / sp : ℝ) : ℂ) else if x = (1, 0, 0) then ((s / sp : ℝ) : ℂ) else 0
  let e₁ : Fin 2 × Fin 2 × Fin 2 → ℂ := fun x => if x = (0, 1, 1) then 1 else 0
  set ΔL : ℝ := s ^ 2 * sq / sp
  have hΔL_nn : 0 ≤ ΔL := by positivity
  have hΔL_le : ΔL ≤ s ^ 2 := by
    dsimp only [ΔL]
    rw [div_le_iff₀ hsp_pos]
    have hsq_le_sp : sq ≤ sp := by nlinarith [sq_nonneg s]
    nlinarith [sq_nonneg s]
  have he00 : star e₀ ⬝ᵥ e₀ = 1 := by
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, e₀, Pi.star_apply,
      Complex.conj_ofReal]
    field_simp [hsp_ne]
    linear_combination hq_add_s
  have he11 : star e₁ ⬝ᵥ e₁ = 1 := by simp [dotProduct, e₁]
  have he01 : star e₀ ⬝ᵥ e₁ = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rcases x with ⟨a, b, c⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [e₀, e₁]
  have he10 : star e₁ ⬝ᵥ e₀ = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rcases x with ⟨a, b, c⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [e₀, e₁]
  let Lmat : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ :=
    Matrix.of fun x y =>
      if x.2.2 = y.2.2 then
        if x.2.1 = 0 ∧ y.2.1 = 0 then u₀ (x.1, 0) * star (u₀ (y.1, 0))
        else if x.2.1 = 1 ∧ y.2.1 = 1 then u₁ (x.1, 1) * star (u₁ (y.1, 1))
        else 0
      else 0
  have hL_eq : liftAB (C := Fin 2) SAB * liftB (A := Fin 2) (C := Fin 2)
        (matrixInvSqrt (marginalB (sepState s sq))) = Lmat := by
    rw [hinvB]
    ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
    by_cases hc : c₁ = c₂
    · subst hc
      fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
        simp [Lmat, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, liftAB_apply,
          liftB_apply, SAB, Matrix.vecMulVec_apply, Pi.star_apply,
          Complex.conj_ofReal, u₀, u₁] <;>
        field_simp [hsp_ne, hsq_ne]
    · simp [Lmat, Matrix.mul_apply, Fintype.sum_prod_type, liftAB_apply, liftB_apply, hc]
  have hL_ct : (liftB (A := Fin 2) (C := Fin 2) (matrixInvSqrt (marginalB (sepState s sq))) *
        liftAB (C := Fin 2) SAB) = Lmatᴴ := by
    rw [← hL_eq, conjTranspose_mul, liftB_conjTranspose, liftAB_conjTranspose,
      (isHermitian_matrixInvSqrt _).eq, hSAB_psd.isHermitian.eq]
  have hρBC_eq : partialTraceA (sepState s sq) = Matrix.of fun bc₁ bc₂ : Fin 2 × Fin 2 =>
      if bc₁ = (0, 0) ∧ bc₂ = (0, 0) then (p : ℂ)
      else if (bc₁ = (0, 0) ∧ bc₂ = (1, 1)) ∨ (bc₁ = (1, 1) ∧ bc₂ = (0, 0)) ∨
        (bc₁ = (1, 1) ∧ bc₂ = (1, 1)) then (q : ℂ)
      else 0 := by
    have hp_c : (q : ℂ) + (s : ℂ) * (s : ℂ) = (p : ℂ) := by
      have h : q + s * s = p := by nlinarith
      exact_mod_cast h
    have hq_c : (sq : ℂ) * (sq : ℂ) = (q : ℂ) := by exact_mod_cast hsq_mul
    ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
    fin_cases b₁ <;> fin_cases c₁ <;> fin_cases b₂ <;> fin_cases c₂ <;>
      simp [partialTraceA_eq, partialTraceLeft_apply, sepState, Matrix.vecMulVec_apply,
        Pi.star_apply,
        Complex.conj_ofReal, Fin.sum_univ_two, sepVec, hq_c, hp_c]
  have hL_mid : Lmat * liftBC (A := Fin 2) (partialTraceA (sepState s sq)) =
      Matrix.of fun x y : Fin 2 × Fin 2 × Fin 2 =>
        Lmat x (y.1, x.2.1, x.2.2) *
          partialTraceA (sepState s sq) (x.2.1, x.2.2) (y.2.1, y.2.2) := by
    ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, liftBC_apply, of_apply,
      mul_ite, mul_zero, ite_mul, zero_mul]
    rw [Finset.sum_eq_single a₂]
    · simp only [↓reduceIte, one_mul]
      rw [Finset.sum_eq_single b₁]
      · rw [Finset.sum_eq_single c₁]
        · intro c _ hc; simp [Lmat, Ne.symm hc]
        · simp
      · intro b _ hb
        refine Finset.sum_eq_zero fun c _ => ?_
        have hb' : b₁ ≠ b := Ne.symm hb
        have hL0 : Lmat (a₁, b₁, c₁) (a₂, b, c) = 0 := by
          dsimp only [Lmat, of_apply]
          split_ifs with h1 h2 h3
          · exact (hb' (h2.1.trans h2.2.symm)).elim
          · exact (hb' (h3.1.trans h3.2.symm)).elim
          · rfl
          · rfl
        rw [hL0, zero_mul]
      · simp
    · intro a _ ha; simp [ha]
    · simp
  have hpetzL_eq : petzRecoveryStateLeft (sepState s sq) =
      (p : ℂ) • Matrix.vecMulVec e₀ (star e₀) +
      (q : ℂ) • Matrix.vecMulVec e₁ (star e₁) +
      (((q * sq / sp : ℝ) : ℂ)) •
        (Matrix.vecMulVec e₀ (star e₁) + Matrix.vecMulVec e₁ (star e₀)) := by
    have hreassoc : petzRecoveryStateLeft (sepState s sq) =
        (Lmat * liftBC (A := Fin 2) (partialTraceA (sepState s sq))) * Lmatᴴ := by
      rw [petzRecoveryStateLeft_eq, hsqrtAB, ← hL_ct, ← hL_eq]
      simp only [Matrix.mul_assoc]
    rw [hreassoc, hL_mid]
    have hstep : ∀ x y : Fin 2 × Fin 2 × Fin 2,
        ((Matrix.of fun x y : Fin 2 × Fin 2 × Fin 2 =>
            Lmat x (y.1, x.2.1, x.2.2) *
              partialTraceA (sepState s sq) (x.2.1, x.2.2) (y.2.1, y.2.2)) *
          Lmatᴴ) x y =
        (∑ a : Fin 2, Lmat x (a, x.2.1, x.2.2) * star (Lmat y (a, y.2.1, y.2.2))) *
          partialTraceA (sepState s sq) (x.2.1, x.2.2) (y.2.1, y.2.2) :=
      fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ => by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, of_apply, conjTranspose_apply,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single b₂]
      · rw [Finset.sum_eq_single c₂]
        · ring
        · intro c _ hc; simp [Lmat, Ne.symm hc]
        · simp
      · intro b _ hb
        refine Finset.sum_eq_zero fun c _ => ?_
        have hb' : b₂ ≠ b := Ne.symm hb
        have hL0 : Lmat (a₂, b₂, c₂) (a, b, c) = 0 := by
          dsimp only [Lmat, of_apply]
          split_ifs with h1 h2 h3
          · exact (hb' (h2.1.trans h2.2.symm)).elim
          · exact (hb' (h3.1.trans h3.2.symm)).elim
          · rfl
          · rfl
        rw [hL0, star_zero, mul_zero]
      · simp
    ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
    rw [hstep, hρBC_eq]
    have hsum_00 : ∀ x₁ x₂ : Fin 2,
        ∑ a : Fin 2, (u₀ (x₁, 0) * star (u₀ (a, 0))) * star (u₀ (x₂, 0) * star (u₀ (a, 0))) =
          u₀ (x₁, 0) * star (u₀ (x₂, 0)) := fun x₁ x₂ => by
      have h1 : ∀ a : Fin 2,
          (u₀ (x₁, 0) * star (u₀ (a, 0))) * star (u₀ (x₂, 0) * star (u₀ (a, 0))) =
            u₀ (x₁, 0) * star (u₀ (x₂, 0)) * (star (u₀ (a, 0)) * u₀ (a, 0)) := fun a => by
        simp only [star_mul', star_star]; ring
      simp_rw [h1, ← Finset.mul_sum]
      have hnorm : ∑ a : Fin 2, star (u₀ (a, 0)) * u₀ (a, 0) = 1 := by
        simpa [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, u₀] using hu00
      rw [hnorm, mul_one]
    have hsum_01 : ∀ x₁ x₂ : Fin 2,
        ∑ a : Fin 2, (u₀ (x₁, 0) * star (u₀ (a, 0))) * star (u₁ (x₂, 1) * star (u₁ (a, 1))) =
          u₀ (x₁, 0) * star (u₁ (x₂, 1)) * ((sq / sp : ℝ) : ℂ) := fun x₁ x₂ => by
      fin_cases x₁ <;> fin_cases x₂ <;> simp [u₀, u₁, Complex.conj_ofReal]
    have hsum_10 : ∀ x₁ x₂ : Fin 2,
        ∑ a : Fin 2, (u₁ (x₁, 1) * star (u₁ (a, 1))) * star (u₀ (x₂, 0) * star (u₀ (a, 0))) =
          u₁ (x₁, 1) * star (u₀ (x₂, 0)) * ((sq / sp : ℝ) : ℂ) := fun x₁ x₂ => by
      fin_cases x₁ <;> fin_cases x₂ <;> simp [u₀, u₁, Complex.conj_ofReal]
    have hsum_11 : ∀ x₁ x₂ : Fin 2,
        ∑ a : Fin 2, (u₁ (x₁, 1) * star (u₁ (a, 1))) * star (u₁ (x₂, 1) * star (u₁ (a, 1))) =
          u₁ (x₁, 1) * star (u₁ (x₂, 1)) := fun x₁ x₂ => by
      fin_cases x₁ <;> fin_cases x₂ <;> simp [u₁]
    by_cases h1 : (b₁, c₁) = (0, 0) ∧ (b₂, c₂) = (0, 0)
    · rcases h1 with ⟨h1a, h1b⟩
      rw [Prod.mk.injEq] at h1a h1b; rcases h1a with ⟨rfl, rfl⟩; rcases h1b with ⟨rfl, rfl⟩
      simp only [Lmat, of_apply, ↓reduceIte, and_self, hsum_00, Matrix.add_apply,
        Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      fin_cases a₁ <;> fin_cases a₂ <;>
        simp [u₀, e₀, e₁, Pi.star_apply, Complex.conj_ofReal] <;> ring
    · by_cases h2 : (b₁, c₁) = (0, 0) ∧ (b₂, c₂) = (1, 1)
      · rcases h2 with ⟨h2a, h2b⟩
        rw [Prod.mk.injEq] at h2a h2b; rcases h2a with ⟨rfl, rfl⟩; rcases h2b with ⟨rfl, rfl⟩
        simp only [Lmat, of_apply, ↓reduceIte, and_self, zero_ne_one, one_ne_zero, and_false,
          hsum_01, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
          Prod.mk.injEq, false_or, true_or]
        fin_cases a₁ <;> fin_cases a₂ <;>
          simp [u₀, u₁, e₀, e₁, Pi.star_apply] <;> ring
      · by_cases h3 : (b₁, c₁) = (1, 1) ∧ (b₂, c₂) = (0, 0)
        · rcases h3 with ⟨h3a, h3b⟩
          rw [Prod.mk.injEq] at h3a h3b; rcases h3a with ⟨rfl, rfl⟩; rcases h3b with ⟨rfl, rfl⟩
          simp only [Lmat, of_apply, ↓reduceIte, and_self, zero_ne_one, one_ne_zero, and_false,
            hsum_10, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
            Prod.mk.injEq, or_false, false_or]
          fin_cases a₁ <;> fin_cases a₂ <;>
            simp [u₀, u₁, e₀, e₁, Pi.star_apply, Complex.conj_ofReal] <;> ring
        · by_cases h4 : (b₁, c₁) = (1, 1) ∧ (b₂, c₂) = (1, 1)
          · rcases h4 with ⟨h4a, h4b⟩
            rw [Prod.mk.injEq] at h4a h4b; rcases h4a with ⟨rfl, rfl⟩; rcases h4b with ⟨rfl, rfl⟩
            simp only [Lmat, of_apply, ↓reduceIte, and_self, one_ne_zero, and_false,
              hsum_11, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
              Prod.mk.injEq, false_or]
            fin_cases a₁ <;> fin_cases a₂ <;>
              simp [u₁, e₀, e₁, Pi.star_apply]
          · have hzero : ¬ ((b₁, c₁) = (0, 0) ∧ (b₂, c₂) = (1, 1) ∨
                (b₁, c₁) = (1, 1) ∧ (b₂, c₂) = (0, 0) ∨
                (b₁, c₁) = (1, 1) ∧ (b₂, c₂) = (1, 1)) := by
              rintro (h | h | h)
              · exact h2 h
              · exact h3 h
              · exact h4 h
            simp only [of_apply, h1, hzero, ↓reduceIte, mul_zero, Matrix.add_apply,
              Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Pi.star_apply]
            have he_zero : (b₁, c₁) ≠ (0, 0) ∧ (b₁, c₁) ≠ (1, 1) ∨
                (b₂, c₂) ≠ (0, 0) ∧ (b₂, c₂) ≠ (1, 1) := by
              by_cases ha : (b₁, c₁) = (0, 0) ∨ (b₁, c₁) = (1, 1)
              · right
                refine ⟨fun hb => ?_, fun hb => ?_⟩
                · rcases ha with ha | ha
                  · exact h1 ⟨ha, hb⟩
                  · exact h3 ⟨ha, hb⟩
                · rcases ha with ha | ha
                  · exact h2 ⟨ha, hb⟩
                  · exact h4 ⟨ha, hb⟩
              · left; push Not at ha; exact ha
            rcases he_zero with ⟨hb10, hb11⟩ | ⟨hb20, hb21⟩
            · have h0 : e₀ (a₁, b₁, c₁) = 0 := by
                simp only [e₀, Prod.mk.injEq]
                split_ifs with ha hb
                · exact (hb10 (Prod.ext ha.2.1 ha.2.2)).elim
                · exact (hb10 (Prod.ext hb.2.1 hb.2.2)).elim
                · rfl
              have h1' : e₁ (a₁, b₁, c₁) = 0 := by
                simp only [e₁, Prod.mk.injEq]
                split_ifs with ha
                · exact (hb11 (Prod.ext ha.2.1 ha.2.2)).elim
                · rfl
              simp [h0, h1']
            · have h0 : e₀ (a₂, b₂, c₂) = 0 := by
                simp only [e₀, Prod.mk.injEq]
                split_ifs with ha hb
                · exact (hb20 (Prod.ext ha.2.1 ha.2.2)).elim
                · exact (hb20 (Prod.ext hb.2.1 hb.2.2)).elim
                · rfl
              have h1' : e₁ (a₂, b₂, c₂) = 0 := by
                simp only [e₁, Prod.mk.injEq]
                split_ifs with ha
                · exact (hb21 (Prod.ext ha.2.1 ha.2.2)).elim
                · rfl
              simp [h0, h1']
  have hρ_expand : sepState s sq =
      (p : ℂ) • Matrix.vecMulVec e₀ (star e₀) +
      (q : ℂ) • Matrix.vecMulVec e₁ (star e₁) +
      ((sp * sq : ℝ) : ℂ) •
        (Matrix.vecMulVec e₀ (star e₁) + Matrix.vecMulVec e₁ (star e₀)) := by
    have hψ : sepVec s sq = (sp : ℂ) • e₀ + (sq : ℂ) • e₁ := by
      funext ⟨a, b, c⟩
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        simp [sepVec, e₀, e₁] <;> field_simp [hsp_ne]
    have hp_c : (sp : ℂ) * (sp : ℂ) = (p : ℂ) := by exact_mod_cast hsp_mul
    have hq_c : (sq : ℂ) * (sq : ℂ) = (q : ℂ) := by exact_mod_cast hsq_mul
    ext x y
    simp only [sepState, hψ, Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply, Pi.star_apply,
      smul_eq_mul, star_add, star_mul', Complex.star_def, Complex.conj_ofReal,
      Matrix.add_apply, Matrix.smul_apply]
    push_cast
    rw [← hp_c, ← hq_c]
    ring
  have hdiff_eq : sepState s sq - petzRecoveryStateLeft (sepState s sq) =
      (ΔL : ℂ) • (Matrix.vecMulVec e₀ (star e₁) + Matrix.vecMulVec e₁ (star e₀)) := by
    rw [hpetzL_eq, hρ_expand]
    have hcoeff : ((sp * sq : ℝ) : ℂ) - ((q * sq / sp : ℝ) : ℂ) = (ΔL : ℂ) := by
      norm_cast
      dsimp only [ΔL]
      field_simp [hsp_pos.ne']
      nlinarith [hsp2, hp_sub_q]
    rw [← hcoeff]
    ext x y
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  set P01 : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ :=
    Matrix.vecMulVec e₀ (star e₀) + Matrix.vecMulVec e₁ (star e₁)
  have hP01_psd : P01.PosSemidef :=
    (posSemidef_vecMulVec_star e₀).add (posSemidef_vecMulVec_star e₁)
  have hsq_abs : ((ΔL : ℂ) • P01) * ((ΔL : ℂ) • P01) =
      (sepState s sq - petzRecoveryStateLeft (sepState s sq))ᴴ *
        (sepState s sq - petzRecoveryStateLeft (sepState s sq)) := by
    rw [hdiff_eq]
    have hct : ((ΔL : ℂ) • (Matrix.vecMulVec e₀ (star e₁) + Matrix.vecMulVec e₁ (star e₀)))ᴴ =
        (ΔL : ℂ) • (Matrix.vecMulVec e₀ (star e₁) + Matrix.vecMulVec e₁ (star e₀)) := by
      rw [conjTranspose_smul, conjTranspose_add, vecMulVec_conjTranspose, vecMulVec_conjTranspose,
        add_comm, Complex.star_def, Complex.conj_ofReal]
    rw [hct]
    simp only [P01, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      vecMulVec_mul_vecMulVec, he00, he11, he01, he10, one_smul, zero_smul, add_zero, zero_add]
    congr 1
    exact add_comm _ _
  have hΔP_psd : ((ΔL : ℂ) • P01).PosSemidef := by
    have heq : (ΔL : ℂ) • P01 = ΔL • P01 := by ext i j; simp [Complex.real_smul]
    rw [heq]; exact hP01_psd.smul hΔL_nn
  have hsqrt_diff : CFC.sqrt ((sepState s sq - petzRecoveryStateLeft (sepState s sq))ᴴ *
        (sepState s sq - petzRecoveryStateLeft (sepState s sq))) = (ΔL : ℂ) • P01 :=
    (CFC.sqrt_eq_iff _ _ (posSemidef_conjTranspose_mul_self _).nonneg hΔP_psd.nonneg).mpr hsq_abs
  have htrP : P01.trace = 2 := by
    simp only [P01, trace_add, trace_vecMulVec_star, he00, he11]
    norm_num
  unfold Matrix.traceNorm
  rw [hsqrt_diff, trace_smul, htrP, smul_eq_mul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
    Complex.im_ofNat, mul_zero, sub_zero]
  linarith

private theorem sepState_right_petz_ge {s p q sp sq : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1 / 2)
    (hp_pos : 0 < p) (hq_pos : 0 < q) (hp_eq : p = (1 + s ^ 2) / 2)
    (hq_eq : q = (1 - s ^ 2) / 2) (hsp_pos : 0 < sp) (hsq_pos : 0 < sq)
    (hsp2 : sp ^ 2 = p) (hsq2 : sq ^ 2 = q) :
    s / 16 ≤ (sepState s sq - petzRecoveryState (sepState s sq)).traceNorm := by
  have hq_ge : (3 / 8 : ℝ) ≤ q := by nlinarith
  have hpq : p + q = 1 := by linarith
  have hp_sub_q : p - q = s ^ 2 := by linarith
  have hsq_mul : sq * sq = q := by nlinarith
  have hρ_d := isDensityMatrix_sepState (hsq2.trans hq_eq)
  have hinvB := matrixInvSqrt_marginalB_sepState hp_pos hq_pos hp_eq hq_eq hsp_pos hsq_pos hsp2 hsq2
  set d : ℝ := s * sq
  set t : ℝ := Real.sqrt (1 + 2 * d)
  have hd_pos : 0 < d := mul_pos hs0 hsq_pos
  have hd_sq : d ^ 2 = s ^ 2 * q := by dsimp only [d]; rw [mul_pow, hsq2]
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have ht_sq : t ^ 2 = 1 + 2 * d := Real.sq_sqrt (by linarith)
  let SBC : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.of fun bc₁ bc₂ =>
    if bc₁ = (0, 0) ∧ bc₂ = (0, 0) then (((p + d) / t : ℝ) : ℂ)
    else if (bc₁ = (0, 0) ∧ bc₂ = (1, 1)) ∨ (bc₁ = (1, 1) ∧ bc₂ = (0, 0)) then ((q / t : ℝ) : ℂ)
    else if bc₁ = (1, 1) ∧ bc₂ = (1, 1) then (((q + d) / t : ℝ) : ℂ)
    else 0
  have hSBC_psd : SBC.PosSemidef := by
    have hHerm : SBC.IsHermitian := by
      ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
      fin_cases b₁ <;> fin_cases c₁ <;> fin_cases b₂ <;> fin_cases c₂ <;>
        simp [SBC, conjTranspose_apply]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x => ?_
    have hpd_pos : 0 < p + d := by linarith
    have hdet_nn : 0 ≤ (p + d) * (q + d) - q ^ 2 := by
      have : (p + d) * (q + d) - q ^ 2 = 2 * d ^ 2 + d := by nlinarith [hpq, hp_sub_q, hd_sq]
      nlinarith
    have hre_form : star x ⬝ᵥ (SBC *ᵥ x) =
        (((t⁻¹ * (Complex.normSq ((Real.sqrt (p + d) : ℂ) * x (0, 0) +
            ((q / Real.sqrt (p + d) : ℝ) : ℂ) * x (1, 1)) +
          (((p + d) * (q + d) - q ^ 2) / (p + d)) * Complex.normSq (x (1, 1))) : ℝ) : ℂ)) := by
      have hnsq : ∀ z : ℂ, ((Complex.normSq z : ℝ) : ℂ) = z * star z := fun z => by
        rw [Complex.star_def, Complex.mul_conj]
      simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_add, hnsq]
      simp only [dotProduct, Matrix.mulVec, SBC, of_apply, Pi.star_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, ↓reduceIte, Prod.mk.injEq, zero_ne_one, one_ne_zero, and_false,
        and_true, or_false, false_or, zero_mul, add_zero, zero_add,
        star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
      have hsqpd_ne : (Real.sqrt (p + d) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr hpd_pos).ne'
      have ht_ne : (t : ℂ) ≠ 0 := by exact_mod_cast ht_pos.ne'
      have hp_eq' : (p : ℂ) = (Real.sqrt (p + d) : ℂ) ^ 2 - (d : ℂ) := by
        have h1 : (Real.sqrt (p + d) : ℂ) ^ 2 = (p : ℂ) + (d : ℂ) := by
          norm_cast; exact Real.sq_sqrt hpd_pos.le
        linear_combination -h1
      push_cast
      rw [hp_eq']
      field_simp [hsqpd_ne, ht_ne]
      ring
    rw [hre_form]
    exact Complex.nonneg_iff.mpr ⟨mul_nonneg (inv_nonneg.mpr ht_pos.le)
      (add_nonneg (Complex.normSq_nonneg _)
        (mul_nonneg (div_nonneg hdet_nn hpd_pos.le) (Complex.normSq_nonneg _))), rfl⟩
  have hSBC2 : SBC * SBC = partialTraceA (sepState s sq) := by
    have ht_ne : (t : ℂ) ≠ 0 := by exact_mod_cast ht_pos.ne'
    have htd : (t : ℂ) ^ 2 = 1 + 2 * (d : ℂ) := by exact_mod_cast ht_sq
    have hdsq_c : (d : ℂ) ^ 2 = (s : ℂ) ^ 2 * (q : ℂ) := by exact_mod_cast hd_sq
    have hpq_c : (p : ℂ) + (q : ℂ) = 1 := by exact_mod_cast hpq
    have hsub_c : (p : ℂ) - (q : ℂ) = (s : ℂ) ^ 2 := by exact_mod_cast hp_sub_q
    have hsq_c : (sq : ℂ) ^ 2 = (q : ℂ) := by exact_mod_cast hsq2
    ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
    fin_cases b₁ <;> fin_cases c₁ <;> fin_cases b₂ <;> fin_cases c₂ <;>
      simp [SBC, partialTraceA_eq, partialTraceLeft_apply, sepState, Matrix.mul_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, Complex.conj_ofReal, Fintype.sum_prod_type,
        Fin.sum_univ_two, sepVec]
    · field_simp [ht_ne]
      rw [htd, hsq_c]
      linear_combination hdsq_c + (p : ℂ) * hpq_c + (1 + 2 * (d : ℂ) - (q : ℂ)) * hsub_c
    · field_simp [ht_ne]
      rw [htd, hsq_c]
      linear_combination (q : ℂ) * hpq_c
    · field_simp [ht_ne]
      rw [htd, hsq_c]
      linear_combination (q : ℂ) * hpq_c
    · field_simp [ht_ne]
      rw [htd, hsq_c]
      linear_combination hdsq_c - (q : ℂ) * hsub_c + (q : ℂ) * hpq_c
  have hsqrtBC : CFC.sqrt (partialTraceA (sepState s sq)) = SBC :=
    (CFC.sqrt_eq_iff (partialTraceA (sepState s sq)) SBC
      (isDensityMatrix_partialTraceA hρ_d).posSemidef.nonneg hSBC_psd.nonneg).mpr hSBC2
  have hentry : (petzRecoveryState (sepState s sq)) (0, 0, 0) (1, 1, 1) =
      (((p + d) * q * (s * sq) / (p * t ^ 2) : ℝ) : ℂ) := by
    have hsp_ne : (sp : ℂ) ≠ 0 := by exact_mod_cast hsp_pos.ne'
    have ht_ne : (t : ℂ) ≠ 0 := by exact_mod_cast ht_pos.ne'
    have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
    have hsp_c : (sp : ℂ) ^ 2 = (p : ℂ) := by exact_mod_cast hsp2
    rw [petzRecoveryState_eq, petzTripartiteState_eq, hsqrtBC, hinvB]
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, liftBC_apply,
      liftB_apply, liftAB_apply, partialTraceC_apply, sepState, Matrix.vecMulVec_apply,
      Pi.star_apply, Complex.conj_ofReal, SBC, sepVec]
    field_simp [hsp_ne, ht_ne, hp_ne]
    rw [hsp_c]
  have hρ0 : sepState s sq (0, 0, 0) (1, 1, 1) = 0 := by
    simp [sepState, Matrix.vecMulVec_apply, sepVec]
  have hval_ge : s / 16 ≤ (p + d) * q * (s * sq) / (p * t ^ 2) := by
    have hsq_ge : (1 / 2 : ℝ) ≤ sq := by nlinarith only [hsq2, hq_ge, hsq_pos]
    have hsq_le : sq ≤ 1 := by nlinarith only [hsq2, hq_eq, sq_nonneg s, hsq_pos]
    have ht2_le : t ^ 2 ≤ 2 := by
      rw [ht_sq]; dsimp only [d]; nlinarith only [hs0, hs1, hsq_le]
    have hnum : (3 / 16 : ℝ) * s * p ≤ (p + d) * q * (s * sq) := by
      have h1 : p ≤ p + d := by linarith only [hd_pos]
      have h2 : (3 / 16 : ℝ) * s ≤ q * (s * sq) := by
        have h3 : (3 / 8 : ℝ) * (s * (1 / 2)) ≤ q * (s * sq) :=
          mul_le_mul hq_ge (mul_le_mul_of_nonneg_left hsq_ge hs0.le) (by positivity) hq_pos.le
        linarith only [h3]
      calc (3 / 16 : ℝ) * s * p = p * ((3 / 16 : ℝ) * s) := by ring
        _ ≤ (p + d) * (q * (s * sq)) :=
          mul_le_mul h1 h2 (by positivity) (by linarith only [hp_pos, hd_pos])
        _ = (p + d) * q * (s * sq) := by ring
    rw [le_div_iff₀ (mul_pos hp_pos (sq_pos_of_pos ht_pos))]
    have hpt2 : p * t ^ 2 ≤ 2 * p := by nlinarith only [hp_pos, ht2_le]
    have hsp_pos' : 0 ≤ s * p := mul_nonneg hs0.le hp_pos.le
    calc s / 16 * (p * t ^ 2) ≤ s / 16 * (2 * p) :=
          mul_le_mul_of_nonneg_left hpt2 (by positivity)
      _ ≤ (3 / 16 : ℝ) * s * p := by linarith only [hsp_pos']
      _ ≤ (p + d) * q * (s * sq) := hnum
  have hhs_ge : s / 16 ≤
    hilbertSchmidtNorm (sepState s sq - petzRecoveryState (sepState s sq)) := by
    have hsq_le :
        (s / 16) ^ 2 ≤
          hilbertSchmidtNorm (sepState s sq - petzRecoveryState (sepState s sq)) ^ 2 := by
      rw [hilbertSchmidtNorm_sq_eq_sum]
      have hmem1 : (0, 0, 0) ∈ (Finset.univ : Finset (Fin 2 × Fin 2 × Fin 2)) := Finset.mem_univ _
      have hmem2 : (1, 1, 1) ∈ (Finset.univ : Finset (Fin 2 × Fin 2 × Fin 2)) := Finset.mem_univ _
      have h1 := Finset.single_le_sum
        (f := fun j => ‖(sepState s sq - petzRecoveryState (sepState s sq)) (0, 0, 0) j‖ ^ 2)
        (fun _ _ => sq_nonneg _) hmem2
      have h2 := Finset.single_le_sum
        (f := fun i => ∑ j, ‖(sepState s sq - petzRecoveryState (sepState s sq)) i j‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hmem1
      have hnorm : ‖(sepState s sq - petzRecoveryState (sepState s sq)) (0, 0, 0) (1, 1, 1)‖ =
          (p + d) * q * (s * sq) / (p * t ^ 2) := by
        rw [Matrix.sub_apply, hρ0, zero_sub, hentry, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      have hsq' :
          (s / 16) ^ 2 ≤
            ‖(sepState s sq - petzRecoveryState (sepState s sq)) (0, 0, 0) (1, 1, 1)‖ ^ 2 := by
        rw [hnorm]; exact pow_le_pow_left₀ (by positivity) hval_ge 2
      exact hsq'.trans (h1.trans h2)
    have hnn := hilbertSchmidtNorm_nonneg (sepState s sq - petzRecoveryState (sepState s sq))
    nlinarith only [hsq_le, hnn, hs0]
  exact hhs_ge.trans (hilbertSchmidtNorm_le_traceNorm _)

/-- **Left/Right Petz Distance Separation Witness** (`main.tex` L1242–1245):
for every `0 < s ≤ 1 / 2`, the pure tripartite state on `Fin 2 × Fin 2 × Fin 2` given by
`|ψ(s)⟩ = √((1 - s²)/2)|0,0,0⟩ + √((1 - s²)/2)|0,1,1⟩ + s|1,0,0⟩` satisfies
`‖ρ - petzRecoveryStateLeft ρ‖₁ ≤ 2 s²` while `‖ρ - petzRecoveryState ρ‖₁ ≥ s / 16`. -/
theorem theorem_3_left_right_petz_separation {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 2) :
    ∃ ρ : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ,
      IsDensityMatrix ρ ∧
      (ρ - petzRecoveryStateLeft ρ).traceNorm ≤ 2 * s ^ 2 ∧
      s / 16 ≤ (ρ - petzRecoveryState ρ).traceNorm := by
  set p : ℝ := (1 + s ^ 2) / 2
  set q : ℝ := (1 - s ^ 2) / 2
  have hp_pos : 0 < p := by dsimp only [p]; nlinarith
  have hq_pos : 0 < q := by dsimp only [q]; nlinarith
  exact ⟨sepState s (Real.sqrt q),
    isDensityMatrix_sepState (Real.sq_sqrt hq_pos.le),
    sepState_left_petz_le hp_pos hq_pos rfl rfl (Real.sqrt_pos.mpr hp_pos)
      (Real.sqrt_pos.mpr hq_pos) (Real.sq_sqrt hp_pos.le) (Real.sq_sqrt hq_pos.le),
    sepState_right_petz_ge hs0 hs1 hp_pos hq_pos rfl rfl (Real.sqrt_pos.mpr hp_pos)
      (Real.sqrt_pos.mpr hq_pos) (Real.sq_sqrt hp_pos.le) (Real.sq_sqrt hq_pos.le)⟩

end SeparationWitness

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

section NonVacuityWitnesses

/-- Unconditional non-degenerate witness of two distinct tripartite quantum Markov chains on
`Fin 2 × Fin 2 × Fin 2`. -/
theorem qmc_nontrivial_witness :
    ∃ ρ σ : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ,
      IsQuantumMarkovChain ρ ∧ IsQuantumMarkovChain σ ∧ 0 < traceDistance ρ σ := by
  let ρAB : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    ((4 : ℂ)⁻¹) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
  let σAB : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab = (0, 0) then (1 : ℂ) else 0
  have hρAB : IsDensityMatrix ρAB := by
    refine ⟨?_, ?_⟩
    · have heq : ρAB = ((4 : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
        ext i j; simp [ρAB, Complex.real_smul]
      rw [heq]; exact Matrix.PosSemidef.one.smul (by norm_num)
    · simp [ρAB, trace_smul, trace_one]
  have hσAB : IsDensityMatrix σAB := by
    refine ⟨Matrix.PosSemidef.diagonal fun ab => by
      rcases ab with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp, ?_⟩
    simp [σAB, Matrix.trace, Matrix.diag_apply]
  refine ⟨embedABProdMaxMixed (C := Fin 2) ρAB, embedABProdMaxMixed (C := Fin 2) σAB,
    isQuantumMarkovChain_embedABProdMaxMixed hρAB,
    isQuantumMarkovChain_embedABProdMaxMixed hσAB, ?_⟩
  have hne : embedABProdMaxMixed (C := Fin 2) ρAB ≠ embedABProdMaxMixed (C := Fin 2) σAB := by
    intro heq
    have h0 := congrFun (congrFun heq (0, 0, 0)) (0, 0, 0)
    simp only [embedABProdMaxMixed_eq_reindex, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.prodAssoc_symm_apply, kroneckerMap_apply, ρAB, σAB, Matrix.smul_apply,
      Matrix.one_apply, Matrix.diagonal_apply, ↓reduceIte, smul_eq_mul, mul_one,
      Fintype.card_fin] at h0
    norm_num at h0
  have hhs : 0 < hilbertSchmidtNorm
      (embedABProdMaxMixed (C := Fin 2) ρAB - embedABProdMaxMixed (C := Fin 2) σAB) := by
    have hne0 : embedABProdMaxMixed (C := Fin 2) ρAB -
        embedABProdMaxMixed (C := Fin 2) σAB ≠ 0 := sub_ne_zero.mpr hne
    exact lt_of_le_of_ne (hilbertSchmidtNorm_nonneg _)
      (Ne.symm (mt (hilbertSchmidtNorm_eq_zero_iff _).mp hne0))
  have htn := hhs.trans_le (hilbertSchmidtNorm_le_traceNorm _)
  unfold traceDistance
  linarith

/-- Unconditional non-degenerate witness of a non-Markov tripartite density matrix on
`Fin 2 × Fin 2 × Fin 2`. -/
theorem non_qmc_nontrivial_witness :
    ∃ ρ : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ,
      IsDensityMatrix ρ ∧ 0 < (ρ - petzRecoveryState ρ).traceNorm := by
  obtain ⟨ρ, hρ, _, hge⟩ := theorem_3_left_right_petz_separation (s := 1 / 2) (by norm_num) le_rfl
  exact ⟨ρ, hρ, by linarith⟩

/-- Unconditional non-degenerate witness of a nontrivial `4`-partite quantum Markov chain on
`Fin 4 → Fin 2` (for Theorem 4 and Remark 4.2): the maximally mixed state `I₁₆ / 16` satisfies
`IsMultipartiteQMC` on `Fin 4 → Fin 2`. -/
theorem multipartite_qmc_nontrivial_witness :
    ∃ ρ : Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ,
      IsMultipartiteQMC (m := 2) (ι := fun _ => Fin 2) ρ := by
  let ρ : Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ :=
    ((16 : ℂ)⁻¹) • (1 : Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ)
  have hρ_d : IsDensityMatrix ρ := by
    refine ⟨?_, ?_⟩
    · have heq : ρ = ((16 : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ) := by
        ext f g; simp [ρ, Complex.real_smul]
      rw [heq]; exact Matrix.PosSemidef.one.smul (by norm_num)
    · simp only [ρ, trace_smul, trace_one, smul_eq_mul, Fintype.card_fun, Fintype.card_fin]
      norm_num
  have hpair : ∀ i : Fin 3,
      multipartitePairMarginal (m := 2) (ι := fun _ => Fin 2) ρ i =
        ((4 : ℂ)⁻¹) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    intro i
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [multipartitePairMarginal_apply, ρ, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Prod.mk.injEq]
    by_cases h1 : a₁ = a₂ ∧ b₁ = b₂
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, mul_one]
      have hterm : ∀ f : Fin 4 → Fin 2,
          (if f i.castSucc = a₁ ∧ f i.succ = b₁ then
            (16 : ℂ)⁻¹ *
              if f = Function.update (Function.update f i.castSucc a₁) i.succ b₁ then 1 else 0
          else 0) = if f i.castSucc = a₁ ∧ f i.succ = b₁ then (16 : ℂ)⁻¹ else 0 := fun f => by
        split_ifs with h h2
        · simp
        · exfalso; apply h2; funext j
          by_cases hj2 : j = i.succ
          · subst hj2; simp [h.2]
          · rw [Function.update_of_ne hj2]
            by_cases hj1 : j = i.castSucc
            · subst hj1; simp [h.1]
            · rw [Function.update_of_ne hj1]
        · rfl
      simp_rw [hterm]
      have hcnt : (Finset.univ.filter fun f : Fin 4 → Fin 2 =>
          f i.castSucc = a₁ ∧ f i.succ = b₁).card = 4 := by
        fin_cases i <;> fin_cases a₁ <;> fin_cases b₁ <;> decide
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hcnt, nsmul_eq_mul]
      norm_num
    · have hfalse : ¬ (a₁ = a₂ ∧ b₁ = b₂) := h1
      simp only [hfalse, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun f _ => ?_
      split_ifs with h h2
      · exfalso; apply hfalse
        have hne_idx : i.castSucc ≠ i.succ := by
          intro heq; have := congrArg Fin.val heq; simp at this
        have h2a := congrFun h2 i.castSucc
        have h2b := congrFun h2 i.succ
        rw [Function.update_of_ne hne_idx, Function.update_self] at h2a
        rw [Function.update_self] at h2b
        exact ⟨h.1.symm.trans h2a, h.2.symm.trans h2b⟩
      · simp
      · rfl
  have hsite : ∀ i : Fin 4,
      multipartiteSiteMarginal (m := 2) (ι := fun _ => Fin 2) ρ i =
        ((2 : ℂ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro i
    ext a₁ a₂
    simp only [multipartiteSiteMarginal_apply, ρ, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    by_cases h1 : a₁ = a₂
    · subst h1
      simp only [↓reduceIte, mul_one]
      have hterm : ∀ f : Fin 4 → Fin 2,
          (if f i = a₁ then
            (16 : ℂ)⁻¹ * if f = Function.update f i a₁ then 1 else 0
          else 0) = if f i = a₁ then (16 : ℂ)⁻¹ else 0 := fun f => by
        split_ifs with h h2
        · simp
        · exfalso; apply h2; funext j
          by_cases hj : j = i
          · subst hj; simp [h]
          · rw [Function.update_of_ne hj]
        · rfl
      simp_rw [hterm]
      have hcnt : (Finset.univ.filter fun f : Fin 4 → Fin 2 => f i = a₁).card = 8 := by
        fin_cases i <;> fin_cases a₁ <;> decide
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hcnt, nsmul_eq_mul]
      norm_num
    · simp only [h1, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun f _ => ?_
      split_ifs with h h2
      · exfalso; apply h1
        have h2a := congrFun h2 i
        rw [Function.update_self] at h2a
        exact h.symm.trans h2a
      · simp
      · rfl
  -- Helper: petzTripartiteState on scaled identity matrices
  have hpetz_id : ∀ {A : Type} [Fintype A] [DecidableEq A] (c : ℂ),
      petzTripartiteState (A := A) (B := Fin 2) (C := Fin 2)
        (c • (1 : Matrix (A × Fin 2) (A × Fin 2) ℂ))
        (((4 : ℂ)⁻¹) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
        (((2 : ℂ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (c / 2) • (1 : Matrix (A × Fin 2 × Fin 2) (A × Fin 2 × Fin 2) ℂ) := by
    intro A _ _ c
    have hsq4 : CFC.sqrt (((4 : ℂ)⁻¹) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) =
        ((2 : ℂ)⁻¹) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
      have h4psd : (((4 : ℂ)⁻¹) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)).PosSemidef := by
        have heq : (((4 : ℂ)⁻¹) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) =
            ((4 : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
          ext i j; simp [Complex.real_smul]
        rw [heq]; exact Matrix.PosSemidef.one.smul (by norm_num)
      have h2psd : (((2 : ℂ)⁻¹) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)).PosSemidef := by
        have heq : (((2 : ℂ)⁻¹) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) =
            ((2 : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
          ext i j; simp [Complex.real_smul]
        rw [heq]; exact Matrix.PosSemidef.one.smul (by norm_num)
      refine (CFC.sqrt_eq_iff _ _ h4psd.nonneg h2psd.nonneg).mpr ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
    have hinv2 : matrixInvSqrt (((2 : ℂ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        ((Real.sqrt 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have h1 := matrixInvSqrt_smul_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
        (Matrix.PosSemidef.one (n := Fin 2) (R := ℂ))
      have hinv1 : matrixInvSqrt (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
        rw [← Matrix.mul_one (matrixInvSqrt (1 : Matrix (Fin 2) (Fin 2) ℂ)),
          matrixInvSqrt_mul_self Matrix.PosSemidef.one, CFC.sqrt_one]
      rw [hinv1, Real.sqrt_inv] at h1
      simpa only [Complex.ofReal_inv, Complex.ofReal_ofNat, inv_inv] using h1
    have hlift_BC : ∀ z : ℂ,
        liftBC (A := A) (z • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) = z • 1 := fun z => by
      ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
      by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> by_cases hc : c₁ = c₂ <;>
        simp [liftBC_apply, ha, hb, hc]
    have hlift_B : ∀ z : ℂ,
        liftB (A := A) (C := Fin 2) (z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = z • 1 := fun z => by
      ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
      by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> by_cases hc : c₁ = c₂ <;>
        simp [liftB_apply, ha, hb, hc]
    have hlift_AB : ∀ z : ℂ,
        liftAB (C := Fin 2) (z • (1 : Matrix (A × Fin 2) (A × Fin 2) ℂ)) = z • 1 := fun z => by
      ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
      by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> by_cases hc : c₁ = c₂ <;>
        simp [liftAB_apply, ha, hb, hc]
    rw [petzTripartiteState_eq, hsq4, hinv2, hlift_BC, hlift_B, hlift_AB]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    congr 1
    have h2s : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      norm_cast; exact Real.mul_self_sqrt (by norm_num)
    calc (2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ) * (c * ((Real.sqrt 2 : ℂ) * (2 : ℂ)⁻¹)))
        = (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) * c := by ring
      _ = (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * 2 * c := by rw [h2s]
      _ = c / 2 := by ring
  have hre_smul : ∀ {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β) (c : ℂ),
      Matrix.reindex e e (c • (1 : Matrix α α ℂ)) = c • (1 : Matrix β β ℂ) := by
    intro α β _ _ e c; ext x y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, e.symm.injective.eq_iff]
  refine ⟨ρ, ⟨hρ_d, ?_⟩⟩
  have hstep0 : multipartitePetzStep (m := 2) (ι := fun _ => Fin 2)
      (multipartitePairMarginal ρ) (multipartiteSiteMarginal ρ) ⟨0, by norm_num⟩ =
      ((4 : ℂ)⁻¹) • 1 := by
    simp only [multipartitePetzStep_zero, hpair]
    exact hre_smul _ _
  have hstep1 : multipartitePetzStep (m := 2) (ι := fun _ => Fin 2)
      (multipartitePairMarginal ρ) (multipartiteSiteMarginal ρ) ⟨1, by norm_num⟩ =
      ((8 : ℂ)⁻¹) • 1 := by
    simp only [multipartitePetzStep_succ, hstep0, hpair, hsite, hre_smul, hpetz_id]
    rw [show ((4 : ℂ)⁻¹ / 2) = (8 : ℂ)⁻¹ by norm_num]
  have hstep2 : multipartitePetzStep (m := 2) (ι := fun _ => Fin 2)
      (multipartitePairMarginal ρ) (multipartiteSiteMarginal ρ) ⟨2, by norm_num⟩ =
      ((16 : ℂ)⁻¹) • 1 := by
    simp only [multipartitePetzStep_succ, hstep1, hpair, hsite, hre_smul, hpetz_id]
    rw [show ((8 : ℂ)⁻¹ / 2) = (16 : ℂ)⁻¹ by norm_num]
  simp only [multipartitePetzReconstruction_eq, hstep2, hre_smul, ρ]

end NonVacuityWitnesses

end

end Papers.arxiv_2209_02240
