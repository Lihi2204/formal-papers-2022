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

public import Papers.arxiv_2209_02240.TomographyLowerBounds

import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Bures Triangle Inequality, Gibbs Diagonal Bound, and Dicke Entropy Bound

This module supplies the auxiliary fidelity and symmetric-subspace entropy estimates used in the
general rank-`≤ r` infidelity lower bound (`TomographyLowerBoundsRank.lean`):

* `Papers.arxiv_2209_02240.one_sub_rootFidelity_le_two_mul_add`: Bures quadratic triangle
  inequality `1 - F(ρ, τ) ≤ 2(1 - F(ρ, σ)) + 2(1 - F(σ, τ))`.
* `Papers.arxiv_2209_02240.log_two_mul_vonNeumannEntropy_le_neg_sum_diag_log`: Gibbs diagonal
  upper bound `log 2 · S(ρ) ≤ -∑_i ρ_{ii} log ρ_{ii}`.
* `Papers.arxiv_2209_02240.symmetric_pure_mixture_entropy_le`: Dicke symmetric-subspace entropy
  bound for `k`-fold tensor powers of pure states close to a reference state.
* `Papers.arxiv_2209_02240.rootFidelity_sq_le_rank_mul_trace_mul`: Cauchy–Schwarz rank bound
  `F(ρ, σ)² ≤ rank(ρ) · Tr(ρ σ)`.
-/

namespace Papers.arxiv_2209_02240

open Matrix ComplexOrder Cslib.Quantum Cslib.Probability.PMF
open scoped MatrixOrder BigOperators Kronecker ComplexConjugate

public section

/-! ### Bures distance triangle inequality -/

section BuresTriangle

/-- Trace norm equals the sum of singular values (proved directly via SVD). -/
private theorem traceNorm_eq_sum_singularValues_local {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    A.traceNorm = ∑ i : Fin d, (Matrix.toEuclideanLin A).singularValues i := by
  obtain ⟨U, V, hSVD⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary A
  set σ := fun i : Fin d => (Matrix.toEuclideanLin A).singularValues i
  set D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i : Fin d => (σ i : ℂ)
  set Um := (U : Matrix (Fin d) (Fin d) ℂ)
  set Vm := (V : Matrix (Fin d) (Fin d) ℂ)
  have hUu' : Umᴴ * Um = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hVu : Vm * Vmᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp V.2
  have hD_psd : D.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; exact_mod_cast LinearMap.singularValues_nonneg _ _
  have hD_h : Dᴴ = D := hD_psd.isHermitian.eq
  have hsq : CFC.sqrt (Aᴴ * A) = Vmᴴ * D * Vm := by
    have hR_psd : (Vmᴴ * D * Vm).PosSemidef := by
      simpa [conjTranspose_conjTranspose] using hD_psd.mul_mul_conjTranspose_same Vmᴴ
    refine (CFC.sqrt_eq_iff _ _ (posSemidef_conjTranspose_mul_self A).nonneg hR_psd.nonneg).mpr ?_
    calc (Vmᴴ * D * Vm) * (Vmᴴ * D * Vm)
        = Vmᴴ * (D * (Vm * Vmᴴ) * D) * Vm := by simp only [Matrix.mul_assoc]
      _ = Vmᴴ * (D * D) * Vm := by rw [hVu, Matrix.mul_one]
      _ = Vmᴴ * (Dᴴ * (Umᴴ * Um) * D) * Vm := by rw [hUu', Matrix.mul_one, hD_h]
      _ = (Um * D * Vm)ᴴ * (Um * D * Vm) := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Aᴴ * A := congrArg (fun M => Mᴴ * M) hSVD.symm
  rw [Matrix.traceNorm, hsq, Matrix.trace_mul_cycle, hVu, Matrix.one_mul]
  simp [D, σ, Matrix.trace, Matrix.diag_apply, Complex.re_sum]

/-- For any matrix `A` on `Fin d`, `A.trace.re ≤ A.traceNorm` (proved via SVD). -/
theorem re_trace_le_traceNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    A.trace.re ≤ A.traceNorm := by
  obtain ⟨U, V, hSVD⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary A
  set σ := fun i : Fin d => (Matrix.toEuclideanLin A).singularValues i
  have htr : A.trace = ∑ i : Fin d, ((V : Matrix (Fin d) (Fin d) ℂ) *
      (U : Matrix (Fin d) (Fin d) ℂ)) i i * (σ i : ℂ) := by
    conv_lhs => rw [hSVD]
    rw [Matrix.trace_mul_cycle]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  rw [htr, Complex.re_sum, traceNorm_eq_sum_singularValues_local]
  refine Finset.sum_le_sum fun i _ => ?_
  have hre : (((V : Matrix (Fin d) (Fin d) ℂ) * (U : Matrix (Fin d) (Fin d) ℂ)) i i *
      (σ i : ℂ)).re =
      (((V : Matrix (Fin d) (Fin d) ℂ) * (U : Matrix (Fin d) (Fin d) ℂ)) i i).re * σ i := by
    simp [Complex.mul_re]
  rw [hre]
  have hσ_nn : 0 ≤ σ i := LinearMap.singularValues_nonneg _ _
  have hVU_le : (((V : Matrix (Fin d) (Fin d) ℂ) * (U : Matrix (Fin d) (Fin d) ℂ)) i i).re ≤ 1 := by
    set W : Matrix (Fin d) (Fin d) ℂ :=
      (V : Matrix (Fin d) (Fin d) ℂ) * (U : Matrix (Fin d) (Fin d) ℂ)
    have hunit : Wᴴ * W = 1 := by
      have h := Matrix.mem_unitaryGroup_iff'.mp (V * U).2
      simpa [W, Submonoid.coe_mul, Matrix.star_eq_conjTranspose] using h
    have hii := congrArg Complex.re (congrFun (congrFun hunit i) i)
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq, Complex.re_sum,
      Complex.one_re] at hii
    have hterm_le : ‖W i i‖ ^ 2 ≤ 1 := by
      rw [← hii]
      have hterm : ∀ j : Fin d, (star (W j i) * W j i).re = ‖W j i‖ ^ 2 := fun j => by
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      simp_rw [hterm]
      exact Finset.single_le_sum (f := fun j : Fin d => ‖W j i‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have hnorm_le : ‖W i i‖ ≤ 1 := by nlinarith [norm_nonneg (W i i)]
    exact (Complex.re_le_norm _).trans hnorm_le
  nlinarith

/-- Right unitary invariance of the trace norm: `(A * U).traceNorm = A.traceNorm`. -/
theorem traceNorm_mul_unitary_right {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (A * (U : Matrix (Fin d) (Fin d) ℂ)).traceNorm = A.traceNorm := by
  set Um := (U : Matrix (Fin d) (Fin d) ℂ)
  have hUu : Um * Umᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  have hUu' : Umᴴ * Um = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hsq : CFC.sqrt ((A * Um)ᴴ * (A * Um)) = Umᴴ * CFC.sqrt (Aᴴ * A) * Um := by
    have hpsd_L : ((A * Um)ᴴ * (A * Um)).PosSemidef := posSemidef_conjTranspose_mul_self _
    have hpsd_R : (Umᴴ * CFC.sqrt (Aᴴ * A) * Um).PosSemidef := by
      have h1 := (Matrix.nonneg_iff_posSemidef.mp
        (CFC.sqrt_nonneg (Aᴴ * A))).mul_mul_conjTranspose_same Umᴴ
      simpa [conjTranspose_conjTranspose] using h1
    refine (CFC.sqrt_eq_iff _ _ hpsd_L.nonneg hpsd_R.nonneg).mpr ?_
    calc (Umᴴ * CFC.sqrt (Aᴴ * A) * Um) * (Umᴴ * CFC.sqrt (Aᴴ * A) * Um)
        = Umᴴ * (CFC.sqrt (Aᴴ * A) * (Um * Umᴴ) * CFC.sqrt (Aᴴ * A)) * Um := by
          simp only [Matrix.mul_assoc]
      _ = Umᴴ * (CFC.sqrt (Aᴴ * A) * CFC.sqrt (Aᴴ * A)) * Um := by rw [hUu, Matrix.mul_one]
      _ = Umᴴ * (Aᴴ * A) * Um := by
          rw [CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self A).nonneg]
      _ = (A * Um)ᴴ * (A * Um) := by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [Matrix.traceNorm, Matrix.traceNorm, hsq, Matrix.trace_mul_cycle, hUu, Matrix.one_mul]

/-- For any density matrices `A, B` on `Fin d`, there exists a unitary `U ∈ U(d)` such that
`‖√A - √B * Uᴴ‖₂² = 2 * (1 - rootFidelity A B)`. -/
private theorem exists_unitary_hilbertSchmidtNorm_sqrt_sub_eq {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : IsDensityMatrix A) (hB : IsDensityMatrix B) :
    ∃ U : Matrix.unitaryGroup (Fin d) ℂ,
      hilbertSchmidtNorm (CFC.sqrt A - CFC.sqrt B * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) ^ 2 =
        2 * (1 - rootFidelity A B) := by
  have hAs : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hBs : (CFC.sqrt B)ᴴ = CFC.sqrt B :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  set σ := fun i : Fin d => (Matrix.toEuclideanLin (CFC.sqrt A * CFC.sqrt B)).singularValues i
  obtain ⟨U₁, V₁, hSVD⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary (CFC.sqrt A * CFC.sqrt B)
  let U : Matrix.unitaryGroup (Fin d) ℂ := U₁ * V₁
  refine ⟨U, ?_⟩
  set Um := (U : Matrix (Fin d) (Fin d) ℂ)
  have hUu' : Umᴴ * Um = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have htr_U : (CFC.sqrt A * (CFC.sqrt B * Umᴴ)).trace.re = rootFidelity A B := by
    have hUmh : Umᴴ = (V₁ : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U₁ : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
      simp [Um, U, Submonoid.coe_mul, conjTranspose_mul]
    have hV1 : (V₁ : Matrix (Fin d) (Fin d) ℂ) * (V₁ : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp V₁.2
    have hU1 : (U₁ : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U₁ : Matrix (Fin d) (Fin d) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp U₁.2
    have htr_diag : (CFC.sqrt A * (CFC.sqrt B * Umᴴ)).trace =
        (Matrix.diagonal fun i : Fin d => (σ i : ℂ)).trace := by
      rw [← Matrix.mul_assoc, hUmh]
      conv_lhs => rw [hSVD]
      calc ((U₁ : Matrix (Fin d) (Fin d) ℂ) * Matrix.diagonal (fun i : Fin d => (σ i : ℂ)) *
              (V₁ : Matrix (Fin d) (Fin d) ℂ) *
              ((V₁ : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U₁ : Matrix (Fin d) (Fin d) ℂ)ᴴ)).trace
          = ((U₁ : Matrix (Fin d) (Fin d) ℂ) * Matrix.diagonal (fun i : Fin d => (σ i : ℂ)) *
              ((V₁ : Matrix (Fin d) (Fin d) ℂ) * (V₁ : Matrix (Fin d) (Fin d) ℂ)ᴴ) *
              (U₁ : Matrix (Fin d) (Fin d) ℂ)ᴴ).trace := by simp only [Matrix.mul_assoc]
        _ = ((U₁ : Matrix (Fin d) (Fin d) ℂ) * Matrix.diagonal (fun i : Fin d => (σ i : ℂ)) *
              (U₁ : Matrix (Fin d) (Fin d) ℂ)ᴴ).trace := by rw [hV1, Matrix.mul_one]
        _ = ((U₁ : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U₁ : Matrix (Fin d) (Fin d) ℂ) *
              Matrix.diagonal (fun i : Fin d => (σ i : ℂ))).trace := by rw [Matrix.trace_mul_cycle]
        _ = _ := by rw [hU1, Matrix.one_mul]
    rw [htr_diag]
    have hfid_sv : rootFidelity A B = ∑ i : Fin d, σ i := by
      rw [rootFidelity, traceNorm_eq_sum_singularValues_local]
    rw [hfid_sv]
    simp [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  rw [hilbertSchmidtNorm_sq, conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
    hAs, hBs, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub]
  have h1 : (CFC.sqrt A * CFC.sqrt A).trace = 1 := by
    rw [CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg, hA.trace_eq_one]
  have h2 : (Um * CFC.sqrt B * (CFC.sqrt B * Umᴴ)).trace = 1 := by
    calc (Um * CFC.sqrt B * (CFC.sqrt B * Umᴴ)).trace
        = (Um * (CFC.sqrt B * CFC.sqrt B) * Umᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Um * B * Umᴴ).trace := by rw [CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]
      _ = (Umᴴ * Um * B).trace := by rw [Matrix.trace_mul_cycle]
      _ = 1 := by rw [hUu', Matrix.one_mul, hB.trace_eq_one]
  have h4 : (Um * CFC.sqrt B * CFC.sqrt A).trace.re = rootFidelity A B := by
    have hc : (Um * CFC.sqrt B * CFC.sqrt A)ᴴ = CFC.sqrt A * (CFC.sqrt B * Umᴴ) := by
      rw [conjTranspose_mul, conjTranspose_mul, hAs, hBs]
    rw [← hc, trace_conjTranspose, Complex.star_def, Complex.conj_re] at htr_U
    exact htr_U
  simp only [Complex.sub_re, h1, h2, Complex.one_re, htr_U, h4]
  ring

/-- For density matrices `A, B` and unitary `U`,
`2 * (1 - rootFidelity A B) ≤ ‖√A - √B Uᴴ‖₂²`. -/
private theorem two_mul_one_sub_rootFidelity_le_hilbertSchmidtNorm_sq {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : IsDensityMatrix A) (hB : IsDensityMatrix B)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    2 * (1 - rootFidelity A B) ≤
      hilbertSchmidtNorm (CFC.sqrt A - CFC.sqrt B * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) ^ 2 := by
  have hAs : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hBs : (CFC.sqrt B)ᴴ = CFC.sqrt B :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  set Um := (U : Matrix (Fin d) (Fin d) ℂ)
  have hUu' : Umᴴ * Um = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  rw [hilbertSchmidtNorm_sq, conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
    hAs, hBs, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub]
  have h1 : (CFC.sqrt A * CFC.sqrt A).trace = 1 := by
    rw [CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg, hA.trace_eq_one]
  have h2 : (Um * CFC.sqrt B * (CFC.sqrt B * Umᴴ)).trace = 1 := by
    calc (Um * CFC.sqrt B * (CFC.sqrt B * Umᴴ)).trace
        = (Um * (CFC.sqrt B * CFC.sqrt B) * Umᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Um * B * Umᴴ).trace := by rw [CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]
      _ = (Umᴴ * Um * B).trace := by rw [Matrix.trace_mul_cycle]
      _ = 1 := by rw [hUu', Matrix.one_mul, hB.trace_eq_one]
  have hre_eq : (Um * CFC.sqrt B * CFC.sqrt A).trace.re =
      (CFC.sqrt A * (CFC.sqrt B * Umᴴ)).trace.re := by
    have hc : (Um * CFC.sqrt B * CFC.sqrt A)ᴴ = CFC.sqrt A * (CFC.sqrt B * Umᴴ) := by
      rw [conjTranspose_mul, conjTranspose_mul, hAs, hBs]
    rw [← hc, trace_conjTranspose, Complex.star_def, Complex.conj_re]
  have hre_le : (CFC.sqrt A * (CFC.sqrt B * Umᴴ)).trace.re ≤ rootFidelity A B := by
    rw [rootFidelity]
    have htr_le : (CFC.sqrt A * (CFC.sqrt B * Umᴴ)).trace.re ≤
        traceNorm (CFC.sqrt A * CFC.sqrt B * Umᴴ) := by
      rw [← Matrix.mul_assoc]
      exact re_trace_le_traceNorm _
    have hunit : traceNorm (CFC.sqrt A * CFC.sqrt B * Umᴴ) =
        traceNorm (CFC.sqrt A * CFC.sqrt B) := by
      have hUinv : ((U⁻¹ : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) = Umᴴ :=
        rfl
      rw [← hUinv]
      exact traceNorm_mul_unitary_right (CFC.sqrt A * CFC.sqrt B) U⁻¹
    exact htr_le.trans_eq hunit
  simp only [Complex.sub_re, h1, h2, Complex.one_re, hre_eq]
  linarith

/-- **Exact Bures metric triangle inequality**: for any density matrices `ρ, σ, τ` on `Fin d`,
`√(1 - rootFidelity ρ τ) ≤ √(1 - rootFidelity ρ σ) + √(1 - rootFidelity σ τ)`. -/
theorem sqrt_one_sub_rootFidelity_triangle {d : ℕ}
    {ρ σ τ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (hτ : IsDensityMatrix τ) :
    Real.sqrt (1 - rootFidelity ρ τ) ≤
      Real.sqrt (1 - rootFidelity ρ σ) + Real.sqrt (1 - rootFidelity σ τ) := by
  obtain ⟨U₁, hU₁⟩ := exists_unitary_hilbertSchmidtNorm_sqrt_sub_eq hρ hσ
  obtain ⟨U₂, hU₂⟩ := exists_unitary_hilbertSchmidtNorm_sqrt_sub_eq hσ hτ
  have htri : hilbertSchmidtNorm (CFC.sqrt ρ - CFC.sqrt τ *
        ((U₁ * U₂ : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)ᴴ) ≤
      hilbertSchmidtNorm (CFC.sqrt ρ - CFC.sqrt σ * (U₁ : Matrix (Fin d) (Fin d) ℂ)ᴴ) +
      hilbertSchmidtNorm (CFC.sqrt σ - CFC.sqrt τ * (U₂ : Matrix (Fin d) (Fin d) ℂ)ᴴ) := by
    have hsplit : CFC.sqrt ρ - CFC.sqrt τ *
          ((U₁ * U₂ : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)ᴴ =
        (CFC.sqrt ρ - CFC.sqrt σ * (U₁ : Matrix (Fin d) (Fin d) ℂ)ᴴ) +
        (CFC.sqrt σ - CFC.sqrt τ * (U₂ : Matrix (Fin d) (Fin d) ℂ)ᴴ) *
          (U₁ : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
      simp only [Submonoid.coe_mul, conjTranspose_mul, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    rw [hsplit]
    have hadd := hilbertSchmidtNorm_add_le
      (CFC.sqrt ρ - CFC.sqrt σ * (U₁ : Matrix (Fin d) (Fin d) ℂ)ᴴ)
      ((CFC.sqrt σ - CFC.sqrt τ * (U₂ : Matrix (Fin d) (Fin d) ℂ)ᴴ) *
        (U₁ : Matrix (Fin d) (Fin d) ℂ)ᴴ)
    have hright : hilbertSchmidtNorm ((CFC.sqrt σ - CFC.sqrt τ *
          (U₂ : Matrix (Fin d) (Fin d) ℂ)ᴴ) * (U₁ : Matrix (Fin d) (Fin d) ℂ)ᴴ) =
        hilbertSchmidtNorm (CFC.sqrt σ - CFC.sqrt τ * (U₂ : Matrix (Fin d) (Fin d) ℂ)ᴴ) := by
      have hsq : hilbertSchmidtNorm ((CFC.sqrt σ - CFC.sqrt τ *
            (U₂ : Matrix (Fin d) (Fin d) ℂ)ᴴ) * (U₁ : Matrix (Fin d) (Fin d) ℂ)ᴴ) ^ 2 =
          hilbertSchmidtNorm (CFC.sqrt σ - CFC.sqrt τ * (U₂ : Matrix (Fin d) (Fin d) ℂ)ᴴ) ^ 2 := by
        set X := CFC.sqrt σ - CFC.sqrt τ * (U₂ : Matrix (Fin d) (Fin d) ℂ)ᴴ
        set Um := (U₁ : Matrix (Fin d) (Fin d) ℂ)
        rw [hilbertSchmidtNorm_sq, hilbertSchmidtNorm_sq]
        congr 1
        calc ((X * Umᴴ)ᴴ * (X * Umᴴ)).trace
            = (Um * (Xᴴ * X) * Umᴴ).trace := by
              rw [conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
          _ = (Umᴴ * Um * (Xᴴ * X)).trace := by rw [Matrix.trace_mul_cycle]
          _ = (Xᴴ * X).trace := by
              have hUu' : Umᴴ * Um = 1 := Matrix.mem_unitaryGroup_iff'.mp U₁.2
              rw [hUu', Matrix.one_mul]
      nlinarith [hilbertSchmidtNorm_nonneg ((CFC.sqrt σ - CFC.sqrt τ *
        (U₂ : Matrix (Fin d) (Fin d) ℂ)ᴴ) * (U₁ : Matrix (Fin d) (Fin d) ℂ)ᴴ),
        hilbertSchmidtNorm_nonneg (CFC.sqrt σ - CFC.sqrt τ * (U₂ : Matrix (Fin d) (Fin d) ℂ)ᴴ)]
    linarith
  have hlow := two_mul_one_sub_rootFidelity_le_hilbertSchmidtNorm_sq hρ hτ (U₁ * U₂)
  have h1 : Real.sqrt (2 * (1 - rootFidelity ρ τ)) ≤
      Real.sqrt (2 * (1 - rootFidelity ρ σ)) + Real.sqrt (2 * (1 - rootFidelity σ τ)) := by
    have ha : hilbertSchmidtNorm (CFC.sqrt ρ - CFC.sqrt σ * (U₁ : Matrix (Fin d) (Fin d) ℂ)ᴴ) =
        Real.sqrt (2 * (1 - rootFidelity ρ σ)) := by
      rw [← hU₁, Real.sqrt_sq (hilbertSchmidtNorm_nonneg _)]
    have hb : hilbertSchmidtNorm (CFC.sqrt σ - CFC.sqrt τ * (U₂ : Matrix (Fin d) (Fin d) ℂ)ᴴ) =
        Real.sqrt (2 * (1 - rootFidelity σ τ)) := by
      rw [← hU₂, Real.sqrt_sq (hilbertSchmidtNorm_nonneg _)]
    have hc : Real.sqrt (2 * (1 - rootFidelity ρ τ)) ≤
        hilbertSchmidtNorm (CFC.sqrt ρ - CFC.sqrt τ *
          ((U₁ * U₂ : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)ᴴ) := by
      rw [← Real.sqrt_sq (hilbertSchmidtNorm_nonneg _)]
      exact Real.sqrt_le_sqrt hlow
    linarith
  have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_add] at h1
  exact le_of_mul_le_mul_left h1 h2pos

/-- **Bures triangle inequality**: for any density matrices `ρ, σ, τ` on `Fin d`,
`1 - rootFidelity ρ τ ≤ 2 * (1 - rootFidelity ρ σ) + 2 * (1 - rootFidelity σ τ)`. -/
theorem one_sub_rootFidelity_le_two_mul_add {d : ℕ}
    {ρ σ τ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (hτ : IsDensityMatrix τ) :
    1 - rootFidelity ρ τ ≤ 2 * (1 - rootFidelity ρ σ) + 2 * (1 - rootFidelity σ τ) := by
  have htri := sqrt_one_sub_rootFidelity_triangle hρ hσ hτ
  have hnn1 : 0 ≤ 1 - rootFidelity ρ σ := by linarith [rootFidelity_le_one hρ hσ]
  have hnn2 : 0 ≤ 1 - rootFidelity σ τ := by linarith [rootFidelity_le_one hσ hτ]
  have hnn3 : 0 ≤ 1 - rootFidelity ρ τ := by linarith [rootFidelity_le_one hρ hτ]
  have hsq : 1 - rootFidelity ρ τ ≤
      (Real.sqrt (1 - rootFidelity ρ σ) + Real.sqrt (1 - rootFidelity σ τ)) ^ 2 := by
    rw [← Real.sq_sqrt hnn3]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2
  have hcs : (Real.sqrt (1 - rootFidelity ρ σ) + Real.sqrt (1 - rootFidelity σ τ)) ^ 2 ≤
      2 * (1 - rootFidelity ρ σ) + 2 * (1 - rootFidelity σ τ) := by
    have ha := Real.sq_sqrt hnn1
    have hb := Real.sq_sqrt hnn2
    nlinarith [sq_nonneg (Real.sqrt (1 - rootFidelity ρ σ) - Real.sqrt (1 - rootFidelity σ τ))]
  exact hsq.trans hcs

end BuresTriangle

/-! ### Gibbs diagonal entropy bound and Dicke symmetric-subspace entropy bound -/

section DickeEntropy

/-- **Gibbs diagonal entropy bound**: for any density matrix `τ` on `α` and any strictly positive
probability distribution `q : α → ℝ` (`∑ q = 1`),
`Real.log 2 * vonNeumannEntropy τ ≤ ∑ c, (τ c c).re * (- Real.log (q c))`. -/
theorem log_two_mul_vonNeumannEntropy_le_neg_sum_diag_log {α : Type*} [Fintype α] [DecidableEq α]
    {τ : Matrix α α ℂ} (hτ : IsDensityMatrix τ) {q : α → ℝ}
    (hq_pos : ∀ c, 0 < q c) (hq_sum : ∑ c : α, q c = 1) :
    Real.log 2 * vonNeumannEntropy τ ≤ ∑ c : α, (τ c c).re * (- Real.log (q c)) := by
  have hH := hτ.posSemidef.isHermitian
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [vonNeumannEntropy_eq_sum_eigenvalues hH, mul_div_cancel₀ _ hlog2.ne']
  set U := (hH.eigenvectorUnitary : Matrix α α ℂ)
  have hUu : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hUu' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hrow1 : ∀ c : α, ∑ i : α, ‖U c i‖ ^ 2 = 1 := by
    intro c
    have hcc := congrArg Complex.re (congrFun (congrFun hUu c) c)
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq, Complex.re_sum,
      Complex.one_re] at hcc
    rw [← hcc]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmul : (U c i * star (U c i)).re = ‖U c i‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact hmul.symm
  have hcol1 : ∀ i : α, ∑ c : α, ‖U c i‖ ^ 2 = 1 := by
    intro i
    have hii := congrArg Complex.re (congrFun (congrFun hUu' i) i)
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq, Complex.re_sum,
      Complex.one_re] at hii
    rw [← hii]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hmul : (star (U c i) * U c i).re = ‖U c i‖ ^ 2 := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact hmul.symm
  have hspec : τ = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def] using hH.spectral_theorem
  have hdiag : ∀ c : α, (τ c c).re = ∑ i : α, hH.eigenvalues i * ‖U c i‖ ^ 2 := by
    intro c
    conv_lhs => rw [hspec]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : U c i * (hH.eigenvalues i : ℂ) * star (U c i) =
        (hH.eigenvalues i : ℂ) * (U c i * star (U c i)) := by ring
    rw [h1, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have hsum_eig : ∑ i : α, hH.eigenvalues i = 1 := by
    have htr : τ.trace = ∑ i : α, (hH.eigenvalues i : ℂ) := by
      conv_lhs => rw [hspec]
      rw [Matrix.trace_mul_cycle, hUu', Matrix.one_mul]
      simp [Matrix.trace, Matrix.diag_apply]
    have h := congrArg Complex.re htr
    simpa [hτ.trace_eq_one] using h.symm
  -- Show ∑_i Real.negMulLog (λ_i) + ∑_c (τ c c).re * log (q c) ≤ 0
  suffices h : (∑ i : α, Real.negMulLog (hH.eigenvalues i)) +
      (∑ c : α, (τ c c).re * Real.log (q c)) ≤ 0 by
    have hneg : ∑ c : α, (τ c c).re * (-Real.log (q c)) =
        -(∑ c : α, (τ c c).re * Real.log (q c)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    linarith
  have hterm_le : ∀ i c : α,
      ‖U c i‖ ^ 2 * Real.negMulLog (hH.eigenvalues i) +
        (hH.eigenvalues i * ‖U c i‖ ^ 2) * Real.log (q c) ≤
      ‖U c i‖ ^ 2 * (q c - hH.eigenvalues i) := by
    intro i c
    by_cases hi : hH.eigenvalues i = 0
    · simp only [hi, Real.negMulLog_zero, mul_zero, zero_mul, add_zero, sub_zero]
      exact mul_nonneg (sq_nonneg _) (hq_pos c).le
    · have hpos : 0 < hH.eigenvalues i :=
        lt_of_le_of_ne (hτ.posSemidef.eigenvalues_nonneg i) (Ne.symm hi)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hq_pos c) hpos)
      rw [Real.log_div (hq_pos c).ne' hpos.ne'] at hlog
      have h1 : hH.eigenvalues i * (Real.log (q c) - Real.log (hH.eigenvalues i)) ≤
          q c - hH.eigenvalues i := by
        have hm := mul_le_mul_of_nonneg_left hlog hpos.le
        have hrhs : hH.eigenvalues i * (q c / hH.eigenvalues i - 1) = q c - hH.eigenvalues i := by
          field_simp [hpos.ne']
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖U c i‖)
      simp only [Real.negMulLog]
      linarith
  have hsum_pair :
      (∑ i : α, Real.negMulLog (hH.eigenvalues i)) + (∑ c : α, (τ c c).re * Real.log (q c)) =
      ∑ i : α, ∑ c : α,
        (‖U c i‖ ^ 2 * Real.negMulLog (hH.eigenvalues i) +
          (hH.eigenvalues i * ‖U c i‖ ^ 2) * Real.log (q c)) := by
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, hcol1 i, one_mul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hdiag c, Finset.sum_mul]
  rw [hsum_pair]
  calc ∑ i : α, ∑ c : α,
          (‖U c i‖ ^ 2 * Real.negMulLog (hH.eigenvalues i) +
            (hH.eigenvalues i * ‖U c i‖ ^ 2) * Real.log (q c))
      ≤ ∑ i : α, ∑ c : α, ‖U c i‖ ^ 2 * (q c - hH.eigenvalues i) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun c _ => hterm_le i c
    _ = (∑ c : α, (∑ i : α, ‖U c i‖ ^ 2) * q c) -
        (∑ i : α, (∑ c : α, ‖U c i‖ ^ 2) * hH.eigenvalues i) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => by rw [Finset.sum_mul]
    _ = 0 := by
        simp_rw [hrow1, hcol1, one_mul, hq_sum, hsum_eig, sub_self]

/-- **Weak composition count bound**: the number of tuples `c : Fin m → ℕ` with `∑ b, c b = ℓ`
is at most `(m + ℓ).choose ℓ` (for `m ≥ 1`). -/
private theorem card_weakComp_le_choose {m ℓ : ℕ} (hm : 1 ≤ m) :
    (Finset.univ.filter fun c : Fin m → Fin (ℓ + 1) => ∑ b : Fin m, (c b).1 = ℓ).card ≤
      (m + ℓ).choose ℓ := by
  -- Inject c into subsets of Fin (m + ℓ) of cardinality m - 1 (stars-and-bars):
  -- bar positions: b_i = i + ∑_{j ≤ i} c_j for i : Fin (m - 1)
  have hchoose_sym : (m + ℓ).choose ℓ = (m + ℓ).choose m := by
    have := Nat.choose_symm (show ℓ ≤ m + ℓ by omega)
    simpa [Nat.add_sub_cancel] using this.symm
  -- Even simpler: inject into subsets of Fin (m + ℓ) of size m via
  -- S(c) := {i + ∑_{j < i} c_j | i : Fin m} ⊆ Fin (m + ℓ)!
  -- Check: for i₁ < i₂, i₁ + ∑_{j < i₁} c_j < i₂ + ∑_{j < i₂} c_j (strictly increasing!),
  -- and max element is (m - 1) + ∑_{j < m - 1} c_j ≤ m - 1 + ℓ < m + ℓ!
  -- And S(c) uniquely determines c_j for j < m - 1 (differences minus 1) and c_{m-1} = ℓ -
  -- ∑_{j<m-1} c_j!
  rw [hchoose_sym]
  let target := (Finset.univ : Finset (Fin (m + ℓ))).powersetCard m
  have htarget_card : target.card = (m + ℓ).choose m := by
    simp [target, Finset.card_powersetCard, Fintype.card_fin]
  rw [← htarget_card]
  let pos : (Fin m → Fin (ℓ + 1)) → Fin m → ℕ := fun c i =>
    i.1 + ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < i.1), (c j).1
  have hpos_strict : ∀ c i₁ i₂, i₁ < i₂ → pos c i₁ < pos c i₂ := by
    intro c i₁ i₂ hlt
    have hsub : (Finset.univ.filter fun j : Fin m => j.1 < i₁.1) ⊆
        (Finset.univ.filter fun j : Fin m => j.1 < i₂.1) := fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
    have hle := Finset.sum_le_sum_of_subset hsub (f := fun j : Fin m => (c j).1)
    have h1 : i₁.1 < i₂.1 := hlt
    dsimp [pos]; omega
  have hpos_lt : ∀ c, (∑ b : Fin m, (c b).1 = ℓ) → ∀ i : Fin m, pos c i < m + ℓ := by
    intro c hc i
    have hle : ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < i.1), (c j).1 ≤ ℓ :=
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hc.le
    have hi : i.1 < m := i.2
    dsimp [pos]; omega
  let toSet : {c : Fin m → Fin (ℓ + 1) // ∑ b : Fin m, (c b).1 = ℓ} → Finset (Fin (m + ℓ)) :=
    fun c => Finset.univ.image fun i : Fin m => ⟨pos c.1 i, hpos_lt c.1 c.2 i⟩
  have hmem_target : ∀ c, toSet c ∈ target := by
    intro c
    simp only [target, Finset.mem_powersetCard, Finset.subset_univ, true_and, toSet]
    rw [Finset.card_image_of_injective _ (fun i₁ i₂ h => by
      have hv := congrArg Fin.val h
      rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
      · exact absurd hv (ne_of_lt (hpos_strict c.1 i₁ i₂ hlt))
      · exact heq
      · exact absurd hv (ne_of_gt (hpos_strict c.1 i₂ i₁ hgt))),
      Finset.card_univ, Fintype.card_fin]
  have hinj : Function.Injective toSet := by
    intro c₁ c₂ hset
    -- Two strictly monotone functions Fin m → Fin (m + ℓ) with equal image are equal!
    have hpos_eq : ∀ i : Fin m, pos c₁.1 i = pos c₂.1 i := by
      intro i
      -- Both are the i-th smallest element of toSet c₁ = toSet c₂!
      have hcount : ∀ (c : {c : Fin m → Fin (ℓ + 1) // ∑ b : Fin m, (c b).1 = ℓ}) (j : Fin m),
          ((toSet c).filter fun x => x.1 < pos c.1 j).card = j.1 := by
        intro c j
        have hbij : (Finset.univ.filter fun k : Fin m => k.1 < j.1).card =
            ((toSet c).filter fun x => x.1 < pos c.1 j).card := by
          refine Finset.card_bij (fun k _ => ⟨pos c.1 k, hpos_lt c.1 c.2 k⟩) ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩,
                hpos_strict c.1 k j (Fin.lt_def.mpr hk)⟩
          · intro k₁ _ k₂ _ heq
            have hv := congrArg Fin.val heq
            rcases lt_trichotomy k₁ k₂ with hlt | heq' | hgt
            · exact absurd hv (ne_of_lt (hpos_strict c.1 k₁ k₂ hlt))
            · exact heq'
            · exact absurd hv (ne_of_gt (hpos_strict c.1 k₂ k₁ hgt))
          · intro x hx
            rcases Finset.mem_image.mp (Finset.mem_filter.mp hx).1 with ⟨k, _, rfl⟩
            have hxlt : pos c.1 k < pos c.1 j := (Finset.mem_filter.mp hx).2
            refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩, rfl⟩
            by_contra hge; push Not at hge
            rcases eq_or_lt_of_le hge with heq | hgt
            · have : k = j := Fin.ext heq.symm
              rw [this] at hxlt; exact lt_irrefl _ hxlt
            · exact lt_asymm hxlt (hpos_strict c.1 j k (Fin.lt_def.mpr hgt))
        rw [← hbij]
        have hrange : (Finset.univ.filter fun k : Fin m => k.1 < j.1).card = j.1 := by
          have : (Finset.univ.filter fun k : Fin m => k.1 < j.1).card =
            (Finset.range j.1).card := by
            refine Finset.card_bij (fun k _ => k.1)
              (fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
              (fun _ _ _ _ h => Fin.ext h) (fun a ha => ⟨⟨a, lt_trans (Finset.mem_range.mp ha) j.2⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)
          rw [this, Finset.card_range]
        exact hrange
      have h1 := hcount c₁ i
      have h2 := hcount c₂ i
      rw [hset] at h1
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt_card : ((toSet c₂).filter fun x => x.1 < pos c₁.1 i).card <
            ((toSet c₂).filter fun x => x.1 < pos c₂.1 i).card := by
          refine Finset.card_lt_card ⟨fun x hx => Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hx).1, lt_trans (Finset.mem_filter.mp hx).2 hlt⟩, ?_⟩
          intro hsub
          have hmem : (⟨pos c₁.1 i, hpos_lt c₁.1 c₁.2 i⟩ : Fin (m + ℓ)) ∈ toSet c₂ := by
            rw [← hset]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
          have hmem2 := hsub (Finset.mem_filter.mpr ⟨hmem, hlt⟩)
          exact lt_irrefl _ (Finset.mem_filter.mp hmem2).2
        omega
      · have hlt_card : ((toSet c₂).filter fun x => x.1 < pos c₂.1 i).card <
            ((toSet c₂).filter fun x => x.1 < pos c₁.1 i).card := by
          refine Finset.card_lt_card ⟨fun x hx => Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hx).1, lt_trans (Finset.mem_filter.mp hx).2 hgt⟩, ?_⟩
          intro hsub
          have hmem : (⟨pos c₂.1 i, hpos_lt c₂.1 c₂.2 i⟩ : Fin (m + ℓ)) ∈ toSet c₂ :=
            Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
          have hmem2 := hsub (Finset.mem_filter.mpr ⟨hmem, hgt⟩)
          exact lt_irrefl _ (Finset.mem_filter.mp hmem2).2
        omega
    apply Subtype.ext
    funext b
    apply Fin.ext
    by_cases hlast : b.1 + 1 < m
    · let b' : Fin m := ⟨b.1 + 1, hlast⟩
      have hdiff : ∀ c : Fin m → Fin (ℓ + 1), pos c b' - pos c b = 1 + (c b).1 := by
        intro c
        have hfilt : (Finset.univ.filter fun j : Fin m => j.1 < b'.1) =
            insert b (Finset.univ.filter fun j : Fin m => j.1 < b.1) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, b']
          constructor
          · intro hj
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with heq | hlt
            · left; exact Fin.ext heq
            · right; exact hlt
          · rintro (rfl | hlt) <;> omega
        have hnot : b ∉ Finset.univ.filter (fun j : Fin m => j.1 < b.1) := by simp
        dsimp [pos]
        rw [hfilt, Finset.sum_insert hnot]
        dsimp [b']; omega
      have h1 := hdiff c₁.1
      have h2 := hdiff c₂.1
      rw [hpos_eq b', hpos_eq b] at h1
      omega
    · have hb_last : b.1 = m - 1 := by omega
      have hrest : ∀ c : {c : Fin m → Fin (ℓ + 1) // ∑ j : Fin m, (c j).1 = ℓ},
          (c.1 b).1 = ℓ - ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < b.1), (c.1 j).1 := by
        intro c
        have hunion : Finset.univ = insert b (Finset.univ.filter fun j : Fin m => j.1 < b.1) := by
          ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
            true_iff]
          have hj : j.1 < m := j.2
          rcases eq_or_lt_of_le (show j.1 ≤ b.1 by omega) with heq | hlt
          · left; exact Fin.ext heq
          · right; exact hlt
        have hnot : b ∉ Finset.univ.filter (fun j : Fin m => j.1 < b.1) := by simp
        have hsum : (c.1 b).1 + ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < b.1), (c.1 j).1 =
            ℓ := by
          have h1 : ∑ j ∈ insert b (Finset.univ.filter fun j : Fin m => j.1 < b.1), (c.1 j).1 =
              ℓ := (Finset.sum_congr hunion.symm fun _ _ => rfl).trans c.2
          rwa [Finset.sum_insert hnot] at h1
        omega
      have h1 := hrest c₁
      have h2 := hrest c₂
      have hpe := hpos_eq b
      dsimp [pos] at hpe
      omega
  have hcard_sub : (Finset.univ.filter fun c : Fin m →
    Fin (ℓ + 1) => ∑ b : Fin m, (c b).1 = ℓ).card =
      Fintype.card {c : Fin m → Fin (ℓ + 1) // ∑ b : Fin m, (c b).1 = ℓ} :=
    (Fintype.card_subtype _).symm
  rw [hcard_sub]
  have hle := Finset.card_le_card_of_injOn (s := (Finset.univ :
      Finset {c : Fin m → Fin (ℓ + 1) // ∑ b : Fin m, (c b).1 = ℓ})) (t := target)
    toSet (fun c _ => hmem_target c) (fun _ _ _ _ h => hinj h)
  simpa only [Finset.card_univ] using hle

/-- **Symmetric-subspace entropy bound for a mixture of `k`-copy pure states**:
for any finite ensemble `{ψ_a}` of unit vectors in `ℂ^{m + 1}` (`m ≥ 1`) with `|ψ_a 0|² = 1 - α²`
(`0 < α < 1`) and `∑_{b ≥ 1} |ψ_a b|² = α²`, the average `k`-copy state
`ω = ∑_a w_a • (pureState (ψ_a))^{⊗ k}` satisfies, for every `t > 0`,
`Real.log 2 * vonNeumannEntropy ω ≤ 1 + k * α² + (m + k * α²) * t + (k * α²) * Real.log (1 / t)`. -/
theorem symmetric_pure_mixture_entropy_le {m k M : ℕ} (hm : 1 ≤ m) {α : ℝ}
    (hα_pos : 0 < α) (hα_lt : α < 1)
    (w : Fin M → ℝ) (hw_nn : ∀ a, 0 ≤ w a) (hw_sum : ∑ a : Fin M, w a = 1)
    (ψ : Fin M → EuclideanSpace ℂ (Fin (m + 1)))
    (hψ_zero : ∀ a, ‖ψ a 0‖ ^ 2 = 1 - α ^ 2)
    (hψ_tail : ∀ a, ∑ b : Fin m, ‖ψ a b.succ‖ ^ 2 = α ^ 2) :
    ∀ t : ℝ, 0 < t →
      Real.log 2 * vonNeumannEntropy
          (∑ a : Fin M, w a • tensorPowerState k (pureState (ψ a))) ≤
        1 + (k : ℝ) * α ^ 2 + ((m : ℝ) + (k : ℝ) * α ^ 2) * t +
          ((k : ℝ) * α ^ 2) * Real.log (1 / t) := by
  classical
  intro t ht_pos
  have hα2_pos : 0 < α ^ 2 := sq_pos_of_pos hα_pos
  have h1m_pos : 0 < 1 - α ^ 2 := by nlinarith
  -- Histogram type H := {c : Fin (m + 1) → Fin (k + 1) // ∑ x, (c x).1 = k}
  let H := {c : Fin (m + 1) → Fin (k + 1) // ∑ x : Fin (m + 1), (c x).1 = k}
  let histOf : (Fin k → Fin (m + 1)) → H := fun f =>
    ⟨fun x => ⟨(Finset.univ.filter fun i : Fin k => f i = x).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩, by
      have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin k)))
        (t := (Finset.univ : Finset (Fin (m + 1)))) (f := f) (fun _ _ => Finset.mem_univ _)
      simpa using h.symm⟩
  let fibCard : H → ℕ :=
    fun c => (Finset.univ.filter fun f : Fin k → Fin (m + 1) => histOf f = c).card
  have hfib_pos : ∀ c : H, 0 < fibCard c := by
    intro c
    -- Construct an explicit function f : Fin k → Fin (m + 1) with histogram c
    have hex : ∃ f : Fin k → Fin (m + 1), histOf f = c := by
      -- Map each i : Fin k to the unique x with ∑_{y < x} c y ≤ i < ∑_{y ≤ x} c y
      let pref : Fin (m + 1) → ℕ := fun x =>
        ∑ y ∈ Finset.univ.filter (fun y : Fin (m + 1) => y.1 < x.1), (c.1 y).1
      let g : Fin k → Fin (m + 1) := fun i =>
        Finset.max' (Finset.univ.filter fun x : Fin (m + 1) => pref x ≤ i.1)
          ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simp [pref]⟩⟩
      refine ⟨g, Subtype.ext (funext fun x => Fin.ext ?_)⟩
      have hiff : ∀ i : Fin k, g i = x ↔ pref x ≤ i.1 ∧ i.1 < pref x + (c.1 x).1 := by
        intro i
        have hmono : ∀ y z : Fin (m + 1), y ≤ z → pref y ≤ pref z := fun y z hyz =>
          Finset.sum_le_sum_of_subset fun u hu => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            exact lt_of_lt_of_le hu hyz
        have hsucc : ∀ y : Fin (m + 1), (hy : y.1 + 1 < m + 1) →
            pref ⟨y.1 + 1, hy⟩ = pref y + (c.1 y).1 := by
          intro y hy
          have hf : (Finset.univ.filter fun u : Fin (m + 1) => u.1 < y.1 + 1) =
              insert y (Finset.univ.filter fun u : Fin (m + 1) => u.1 < y.1) := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · intro hu
              rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hu) with h | h
              · left; exact Fin.ext h
              · right; exact h
            · rintro (rfl | h) <;> omega
          dsimp [pref]; rw [hf, Finset.sum_insert (by simp)]; ring
        constructor
        · intro hgx
          have hmem : x ∈ Finset.univ.filter (fun y : Fin (m + 1) => pref y ≤ i.1) := by
            rw [← hgx]; exact Finset.max'_mem _ _
          refine ⟨(Finset.mem_filter.mp hmem).2, ?_⟩
          by_cases hlt : x.1 + 1 < m + 1
          · by_contra hge; push Not at hge
            rw [← hsucc x hlt] at hge
            have hle_max : (⟨x.1 + 1, hlt⟩ : Fin (m + 1)) ≤ g i :=
              Finset.le_max' (Finset.univ.filter fun y : Fin (m + 1) => pref y ≤ i.1)
                ⟨x.1 + 1, hlt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
            rw [hgx] at hle_max
            have : x.1 + 1 ≤ x.1 := hle_max
            omega
          · have hxlast : x.1 = m := by omega
            have htot : pref x + (c.1 x).1 = k := by
              have huniv : Finset.univ =
                  insert x (Finset.univ.filter fun u : Fin (m + 1) => u.1 < x.1) := by
                ext u; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter,
                  true_and, true_iff]
                rcases eq_or_lt_of_le (show u.1 ≤ x.1 by omega) with h | h
                · left; exact Fin.ext h
                · right; exact h
              have hsum : (c.1 x).1 +
                  ∑ u ∈ Finset.univ.filter (fun u : Fin (m + 1) => u.1 < x.1), (c.1 u).1 = k := by
                have h1 : ∑ u ∈ insert x (Finset.univ.filter fun u : Fin (m + 1) => u.1 < x.1),
                    (c.1 u).1 = k := (Finset.sum_congr huniv.symm fun _ _ => rfl).trans c.2
                rwa [Finset.sum_insert (by simp)] at h1
              dsimp [pref]; omega
            rw [htot]; exact i.2
        · rintro ⟨hle, hlt⟩
          have hle_g : x ≤ g i :=
            Finset.le_max' (Finset.univ.filter fun y : Fin (m + 1) => pref y ≤ i.1) x
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
          have hg_le : g i ≤ x := by
            by_contra hgt; push Not at hgt
            have hmem : g i ∈ Finset.univ.filter (fun y : Fin (m + 1) => pref y ≤ i.1) :=
              Finset.max'_mem _ _
            have hg_pref : pref (g i) ≤ i.1 := (Finset.mem_filter.mp hmem).2
            have hlt1 : x.1 + 1 < m + 1 := by have := (g i).2; omega
            have hle1 : (⟨x.1 + 1, hlt1⟩ : Fin (m + 1)) ≤ g i := by
              change x.1 + 1 ≤ (g i).1; exact hgt
            have hstep := (hsucc x hlt1).symm.le.trans ((hmono _ _ hle1).trans hg_pref)
            omega
          exact le_antisymm hg_le hle_g
      have hcard_eq : (Finset.univ.filter fun i : Fin k => g i = x).card =
          (Finset.Ico (pref x) (pref x + (c.1 x).1)).card := by
        have hle_k : pref x + (c.1 x).1 ≤ k := by
          have hsub : insert x (Finset.univ.filter fun u : Fin (m +
            1) => u.1 < x.1) ⊆ Finset.univ :=
            Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset (f := fun u : Fin (m + 1) => (c.1 u).1) hsub
          rw [Finset.sum_insert (by simp), c.2] at hle
          dsimp [pref]; omega
        refine Finset.card_bij (fun i _ => i.1)
          (fun i hi => Finset.mem_Ico.mpr ((hiff i).mp (Finset.mem_filter.mp hi).2))
          (fun _ _ _ _ h => Fin.ext h)
          (fun a ha => ⟨⟨a, lt_of_lt_of_le (Finset.mem_Ico.mp ha).2 hle_k⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff _).mpr (Finset.mem_Ico.mp ha)⟩, rfl⟩)
      change (Finset.univ.filter fun i : Fin k => g i = x).card = (c.1 x).1
      rw [hcard_eq, Nat.card_Ico, Nat.add_sub_cancel_left]
    rcases hex with ⟨f, hf⟩
    exact Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf⟩⟩
  -- Dicke isometry V : Matrix (Fin k → Fin (m + 1)) H ℂ
  let V : Matrix (Fin k → Fin (m + 1)) H ℂ :=
    Matrix.of fun f c => if histOf f = c then ((Real.sqrt (fibCard c : ℝ) : ℂ)⁻¹) else 0
  have hV_iso : Vᴴ * V = 1 := by
    ext c₁ c₂
    simp only [Matrix.mul_apply, conjTranspose_apply, V, of_apply, Matrix.one_apply]
    by_cases h : c₁ = c₂
    · subst h
      have hpos : (0 : ℝ) < (fibCard c₁ : ℝ) := Nat.cast_pos.mpr (hfib_pos c₁)
      have hterm : ∀ f : Fin k → Fin (m + 1),
          star (if histOf f = c₁ then (Real.sqrt (fibCard c₁ : ℝ) : ℂ)⁻¹ else 0) *
            (if histOf f = c₁ then (Real.sqrt (fibCard c₁ : ℝ) : ℂ)⁻¹ else 0) =
          if histOf f = c₁ then ((fibCard c₁ : ℂ)⁻¹) else 0 := by
        intro f
        split_ifs
        · simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv]
          congr 1; exact_mod_cast Real.mul_self_sqrt hpos.le
        · simp
      simp_rw [hterm]
      simp only [↓reduceIte]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℂ).mpr (hfib_pos c₁).ne')
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun f _ => ?_
      by_cases h1 : histOf f = c₁
      · simp [h1, h]
      · simp [h1]
  -- Each (pureState (ψ a))^{⊗ k} = V * pureState (φ a) * Vᴴ
  let φ : Fin M → EuclideanSpace ℂ H := fun a =>
    WithLp.toLp 2 fun c =>
      (Real.sqrt (fibCard c : ℝ) : ℂ) * ∏ x : Fin (m + 1), (ψ a x) ^ (c.1 x).1
  have hprod_hist : ∀ (a : Fin M) (f : Fin k → Fin (m + 1)),
      ∏ i : Fin k, ψ a (f i) = ∏ x : Fin (m + 1), (ψ a x) ^ ((histOf f).1 x).1 := by
    intro a f
    rw [← Finset.prod_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin (m + 1)))) (g := f)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2], Finset.prod_const]
  have hfactor : ∀ a : Fin M,
      tensorPowerState k (pureState (ψ a)) = V * pureState (φ a) * Vᴴ := by
    intro a
    ext f g
    simp only [tensorPowerState_apply, pureState_apply, Matrix.mul_apply, conjTranspose_apply,
      V, of_apply]
    have hsum_R : ∑ c₂ : H,
        (∑ c₁ : H, (if histOf f = c₁ then (Real.sqrt (fibCard c₁ : ℝ) : ℂ)⁻¹ else 0) *
          (φ a c₁ * star (φ a c₂))) *
          star (if histOf g = c₂ then (Real.sqrt (fibCard c₂ : ℝ) : ℂ)⁻¹ else 0) =
        ((Real.sqrt (fibCard (histOf f) : ℝ) : ℂ)⁻¹ * φ a (histOf f)) *
        star ((Real.sqrt (fibCard (histOf g) : ℝ) : ℂ)⁻¹ * φ a (histOf g)) := by
      rw [Finset.sum_eq_single (histOf g)]
      · rw [Finset.sum_eq_single (histOf f)]
        · simp [star_mul']; ring
        · intro c₁ _ hc₁; simp [Ne.symm hc₁]
        · simp
      · intro c₂ _ hc₂; simp [Ne.symm hc₂]
      · simp
    rw [hsum_R]
    have hsimp : ∀ h0 : Fin k → Fin (m + 1),
        (Real.sqrt (fibCard (histOf h0) : ℝ) : ℂ)⁻¹ * φ a (histOf h0) =
          ∏ i : Fin k, ψ a (h0 i) := by
      intro h0
      have hne : (Real.sqrt (fibCard (histOf h0) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hfib_pos (histOf h0)))).ne'
      simp only [φ]
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul, hprod_hist]
    rw [hsimp f, hsimp g, star_prod, ← Finset.prod_mul_distrib]
  -- Define τ := ∑ a, w a • pureState (φ a) on H
  let τ : Matrix H H ℂ := ∑ a : Fin M, w a • pureState (φ a)
  have hω_eq : ∑ a : Fin M, w a • tensorPowerState k (pureState (ψ a)) = V * τ * Vᴴ := by
    simp only [τ, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hfactor a]
  have hψ_norm : ∀ a : Fin M, ‖ψ a‖ = 1 := by
    intro a
    have hsq : ‖ψ a‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, hψ_zero a, hψ_tail a]
      ring
    nlinarith [norm_nonneg (ψ a)]
  have hτ_dens : IsDensityMatrix τ := by
    have hφ_norm : ∀ a : Fin M, ‖φ a‖ = 1 := by
      intro a
      have htr := congrArg Matrix.trace (hfactor a)
      rw [Matrix.trace_mul_cycle, hV_iso, Matrix.one_mul] at htr
      have h1 : (tensorPowerState k (pureState (ψ a))).trace = 1 :=
        (isDensityMatrix_tensorPowerState k (isDensityMatrix_pureState (hψ_norm a))).trace_eq_one
      rw [h1] at htr
      have h2 : (pureState (φ a)).trace = ((‖φ a‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag_apply, pureState_apply, EuclideanSpace.norm_sq_eq,
          Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
      rw [h2] at htr
      have hsq : ‖φ a‖ ^ 2 = 1 := by exact_mod_cast htr.symm
      nlinarith [norm_nonneg (φ a)]
    refine ⟨posSemidef_sum _ fun a _ =>
      (isDensityMatrix_pureState (hφ_norm a)).posSemidef.smul (hw_nn a), ?_⟩
    simp only [τ, trace_sum, trace_smul]
    have h1 : ∀ a : Fin M, w a • (pureState (φ a)).trace = (w a : ℂ) := fun a => by
      rw [(isDensityMatrix_pureState (hφ_norm a)).trace_eq_one, Complex.real_smul, mul_one]
    simp_rw [h1, ← Complex.ofReal_sum, hw_sum, Complex.ofReal_one]
  rw [hω_eq, vonNeumannEntropy_conj_isometry hV_iso hτ_dens.posSemidef.isHermitian]
  -- Partition H by ℓ = k - (c.1 0).1 ∈ {0, ..., k}, and compute bucket sizes and weights
  let exc : H → Fin (k + 1) := fun c => ⟨k - (c.1 0).1, by omega⟩
  let bucket : Fin (k + 1) → Finset H := fun ℓ => Finset.univ.filter fun c : H => exc c = ℓ
  have hbucket_pos : ∀ ℓ : Fin (k + 1), 0 < (bucket ℓ).card := by
    intro ℓ
    let c0 : Fin (m + 1) → Fin (k + 1) := fun x =>
      if x = 0 then ⟨k - ℓ.1, by omega⟩
      else if x = ⟨1, by omega⟩ then ℓ
      else 0
    have hc0_sum : ∑ x : Fin (m + 1), (c0 x).1 = k := by
      rw [Fin.sum_univ_succ]
      have hrest : ∑ b : Fin m, (c0 b.succ).1 = ℓ.1 := by
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin m)]
        · simp [c0]
        · intro b _ hb
          have hne : b.succ ≠ ⟨1, by omega⟩ := fun h => hb (Fin.ext (by
            have := congrArg Fin.val h; simp at this; omega))
          simp [c0, Fin.succ_ne_zero, hne]
        · simp
      rw [hrest]; simp [c0]; omega
    exact Finset.card_pos.mpr ⟨⟨c0, hc0_sum⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Fin.ext (by simp [exc, c0]; omega)⟩⟩
  have hbucket_card_le : ∀ ℓ : Fin (k + 1), (bucket ℓ).card ≤ (m + ℓ.1).choose ℓ.1 := by
    intro ℓ
    let tailSet := Finset.univ.filter fun u : Fin m → Fin (ℓ.1 + 1) => ∑ b : Fin m, (u b).1 = ℓ.1
    have htail_sum : ∀ c ∈ bucket ℓ, ∑ b : Fin m, (c.1 b.succ).1 = ℓ.1 := by
      intro c hc
      have hsum := c.2
      rw [Fin.sum_univ_succ] at hsum
      have he : k - (c.1 0).1 = ℓ.1 := congrArg Fin.val (Finset.mem_filter.mp hc).2
      have hc0 : (c.1 0).1 ≤ k := Nat.lt_succ_iff.mp (c.1 0).2
      omega
    have htail_le : ∀ c ∈ bucket ℓ, ∀ b : Fin m, (c.1 b.succ).1 ≤ ℓ.1 := by
      intro c hc b
      have hts := htail_sum c hc
      have hle := Finset.single_le_sum (f := fun b' : Fin m => (c.1 b'.succ).1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
      omega
    have hle_tail : (bucket ℓ).card ≤ tailSet.card := by
      refine Finset.card_le_card_of_injOn
        (fun (c : H) (b : Fin m) => (⟨min (c.1 b.succ).1 ℓ.1, by omega⟩ : Fin (ℓ.1 + 1))) ?_ ?_
      · intro c hc
        simp only [tailSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        have hmin : ∀ b : Fin m, min (c.1 b.succ).1 ℓ.1 = (c.1 b.succ).1 := fun b =>
          Nat.min_eq_left (htail_le c hc b)
        simp_rw [hmin]
        exact htail_sum c hc
      · intro c₁ hc₁ c₂ hc₂ heq
        apply Subtype.ext; funext x
        refine Fin.cases ?_ (fun b => ?_) x
        · apply Fin.ext
          have h1 : k - (c₁.1 0).1 = ℓ.1 := congrArg Fin.val (Finset.mem_filter.mp hc₁).2
          have h2 : k - (c₂.1 0).1 = ℓ.1 := congrArg Fin.val (Finset.mem_filter.mp hc₂).2
          have hb1 := Nat.lt_succ_iff.mp (c₁.1 0).2
          have hb2 := Nat.lt_succ_iff.mp (c₂.1 0).2
          omega
        · apply Fin.ext
          have hv := congrArg Fin.val (congrFun heq b)
          dsimp at hv
          rw [Nat.min_eq_left (htail_le c₁ hc₁ b), Nat.min_eq_left (htail_le c₂ hc₂ b)] at hv
          exact hv
    exact hle_tail.trans (card_weakComp_le_choose hm)
  -- Binomial distribution p_ℓ = C(k, ℓ) (1 - α²)^{k - ℓ} (α²)^ℓ
  let pBin : Fin (k + 1) → ℝ := fun ℓ =>
    (k.choose ℓ.1 : ℝ) * (1 - α ^ 2) ^ (k - ℓ.1) * (α ^ 2) ^ ℓ.1
  have hpBin_pos : ∀ ℓ : Fin (k + 1), 0 < pBin ℓ := fun ℓ =>
    mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp ℓ.2)))
      (pow_pos h1m_pos _)) (pow_pos hα2_pos _)
  have hpBin_sum : ∑ ℓ : Fin (k + 1), pBin ℓ = 1 := by
    have hadd := add_pow (α ^ 2) (1 - α ^ 2) k
    rw [show α ^ 2 + (1 - α ^ 2) = 1 by ring, one_pow, Finset.sum_range] at hadd
    conv_rhs => rw [hadd]
    refine Finset.sum_congr rfl fun ℓ _ => by simp only [pBin]; ring
  have hpBin_mean : ∑ ℓ : Fin (k + 1), (ℓ.1 : ℝ) * pBin ℓ = (k : ℝ) * α ^ 2 := by
    cases k with
    | zero => simp [pBin]
    | succ k' =>
      have hadd := add_pow (α ^ 2) (1 - α ^ 2) k'
      rw [show α ^ 2 + (1 - α ^ 2) = 1 by ring, one_pow, Finset.sum_range] at hadd
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_add]
      have hterm : ∀ j : Fin (k' + 1),
          ((j.succ.1 : ℝ) * pBin j.succ) =
            ((k' + 1 : ℝ) * α ^ 2) *
              ((k'.choose j.1 : ℝ) * (α ^ 2) ^ j.1 * (1 - α ^ 2) ^ (k' - j.1)) := by
        intro j
        simp only [pBin, Fin.val_succ, Nat.succ_sub_succ_eq_sub, Nat.cast_add, Nat.cast_one]
        rw [pow_succ (α ^ 2) j.1]
        have hch_nat : (k' + 1).choose (j.1 + 1) * (j.1 + 1) = (k' + 1) * k'.choose j.1 := by
          have hle : j.1 ≤ k' := Nat.lt_succ_iff.mp j.2
          have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hle)
          have h2 := Nat.choose_mul_factorial_mul_factorial hle
          rw [Nat.succ_sub_succ_eq_sub, Nat.factorial_succ j.1, Nat.factorial_succ k'] at h1
          have hpos : 0 < j.1.factorial * (k' - j.1).factorial :=
            Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
          apply Nat.eq_of_mul_eq_mul_right hpos
          calc (k' + 1).choose (j.1 + 1) * (j.1 + 1) * (j.1.factorial * (k' - j.1).factorial)
              = (k' + 1).choose (j.1 + 1) * ((j.1 + 1) * j.1.factorial) *
                  (k' - j.1).factorial := by ring
            _ = (k' + 1) * k'.factorial := h1
            _ = (k' + 1) * (k'.choose j.1 * j.1.factorial * (k' - j.1).factorial) := by rw [← h2]
            _ = (k' + 1) * k'.choose j.1 * (j.1.factorial * (k' - j.1).factorial) := by ring
        have hch : ((k' + 1).choose (j.1 + 1) : ℝ) * ((j.1 : ℝ) + 1) =
            ((k' : ℝ) + 1) * (k'.choose j.1 : ℝ) := by exact_mod_cast hch_nat
        calc ((j.1 : ℝ) + 1) * (((k' + 1).choose (j.1 + 1) : ℝ) * (1 - α ^ 2) ^ (k' - j.1) *
              ((α ^ 2) ^ j.1 * α ^ 2))
            = (((k' + 1).choose (j.1 + 1) : ℝ) * ((j.1 : ℝ) + 1)) *
                ((α ^ 2) ^ j.1 * (1 - α ^ 2) ^ (k' - j.1) * α ^ 2) := by ring
          _ = (((k' : ℝ) + 1) * (k'.choose j.1 : ℝ)) *
                ((α ^ 2) ^ j.1 * (1 - α ^ 2) ^ (k' - j.1) * α ^ 2) := by rw [hch]
          _ = _ := by ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hsum1 : ∑ j : Fin (k' + 1),
          (k'.choose j.1 : ℝ) * (α ^ 2) ^ j.1 * (1 - α ^ 2) ^ (k' - j.1) = 1 := by
        conv_rhs => rw [hadd]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsum1, mul_one]; push_cast; ring
  -- Total diagonal weight of τ in bucket ℓ equals pBin ℓ!
  have hdiag_bucket : ∀ ℓ : Fin (k + 1), ∑ c ∈ bucket ℓ, (τ c c).re = pBin ℓ := by
    intro ℓ
    have hdiag_a : ∀ a : Fin M, ∑ c ∈ bucket ℓ, (pureState (φ a) c c).re = pBin ℓ := by
      intro a
      have hterm : ∀ c : H, (pureState (φ a) c c).re =
          (fibCard c : ℝ) * ∏ x : Fin (m + 1), (‖ψ a x‖ ^ 2) ^ (c.1 x).1 := by
        intro c
        simp only [pureState_apply, φ]
        have hmul : ((Real.sqrt (fibCard c : ℝ) : ℂ) * ∏ x, ψ a x ^ (c.1 x).1) *
            star ((Real.sqrt (fibCard c : ℝ) : ℂ) * ∏ x, ψ a x ^ (c.1 x).1) =
            ((fibCard c : ℝ) : ℂ) * ∏ x : Fin (m + 1), (((‖ψ a x‖ ^ 2 : ℝ) : ℂ) ^ (c.1 x).1) := by
          rw [star_mul', star_prod, Complex.star_def, Complex.conj_ofReal]
          have h1 : (Real.sqrt (fibCard c : ℝ) : ℂ) * (Real.sqrt (fibCard c : ℝ) : ℂ) =
              ((fibCard c : ℝ) : ℂ) := by exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg _)
          calc ((Real.sqrt (fibCard c : ℝ) : ℂ) * ∏ x, ψ a x ^ (c.1 x).1) *
                ((Real.sqrt (fibCard c : ℝ) : ℂ) * ∏ x, starRingEnd ℂ (ψ a x ^ (c.1 x).1))
              = ((Real.sqrt (fibCard c : ℝ) : ℂ) * (Real.sqrt (fibCard c : ℝ) : ℂ)) *
                  ((∏ x, ψ a x ^ (c.1 x).1) * (∏ x, starRingEnd ℂ (ψ a x ^ (c.1 x).1))) := by ring
            _ = ((fibCard c : ℝ) : ℂ) * ∏ x,
              (ψ a x ^ (c.1 x).1 * starRingEnd ℂ (ψ a x ^ (c.1 x).1)) := by
                  rw [h1, ← Finset.prod_mul_distrib]
            _ = _ := by
                  congr 1; refine Finset.prod_congr rfl fun x _ => ?_
                  rw [map_pow, ← mul_pow, Complex.mul_conj', ← Complex.ofReal_pow]
        rw [hmul]
        have hprod_ofReal : ∏ x : Fin (m + 1), (((‖ψ a x‖ ^ 2 : ℝ) : ℂ) ^ (c.1 x).1) =
            ((∏ x : Fin (m + 1), (‖ψ a x‖ ^ 2) ^ (c.1 x).1 : ℝ) : ℂ) := by
          rw [Complex.ofReal_prod]
          refine Finset.prod_congr rfl fun x _ => (Complex.ofReal_pow _ _).symm
        rw [hprod_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hsum_f : ∑ c ∈ bucket ℓ, (pureState (φ a) c c).re =
          ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin (m + 1) =>
            (Finset.univ.filter fun i : Fin k => f i ≠ 0).card = ℓ.1),
            ∏ i : Fin k, ‖ψ a (f i)‖ ^ 2 := by
        have hfib_sum : ∀ c : H,
            (fibCard c : ℝ) * ∏ x : Fin (m + 1), (‖ψ a x‖ ^ 2) ^ (c.1 x).1 =
            ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin (m + 1) => histOf f = c),
              ∏ i : Fin k, ‖ψ a (f i)‖ ^ 2 := by
          intro c
          have hconst : ∀ f ∈ Finset.univ.filter (fun f : Fin k → Fin (m + 1) => histOf f = c),
              ∏ i : Fin k, ‖ψ a (f i)‖ ^ 2 = ∏ x : Fin (m + 1), (‖ψ a x‖ ^ 2) ^ (c.1 x).1 := by
            intro f hf
            rw [← Finset.prod_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin (m + 1))))
              (g := f) (fun _ _ => Finset.mem_univ _)]
            refine Finset.prod_congr rfl fun x _ => ?_
            rw [Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2],
              Finset.prod_const]
            have hce := congrArg (fun h : H => (h.1 x).1) (Finset.mem_filter.mp hf).2
            rw [← hce]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        simp_rw [hterm, hfib_sum]
        rw [← Finset.sum_biUnion]
        · congr 1
          ext f
          simp only [Finset.mem_biUnion, bucket, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨c, hc, rfl⟩
            have h0 : (Finset.univ.filter fun i : Fin k => f i = 0).card +
                (Finset.univ.filter fun i : Fin k => f i ≠ 0).card = k := by
              simpa using Finset.card_filter_add_card_filter_not (s :=
                (Finset.univ : Finset (Fin k)))
                (p := fun i => f i = 0)
            have he := congrArg Fin.val hc
            dsimp [exc, histOf] at he
            omega
          · intro hcard
            refine ⟨histOf f, ?_, rfl⟩
            apply Fin.ext
            have h0 : (Finset.univ.filter fun i : Fin k => f i = 0).card +
                (Finset.univ.filter fun i : Fin k => f i ≠ 0).card = k := by
              simpa using Finset.card_filter_add_card_filter_not (s :=
                (Finset.univ : Finset (Fin k)))
                (p := fun i => f i = 0)
            dsimp [exc, histOf]; omega
        · intro c₁ _ c₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro f h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hsum_f]
      -- Group f by S = {i | f i ≠ 0} ∈ powersetCard ℓ.1 univ
      have hbi : (Finset.univ.filter fun f : Fin k → Fin (m + 1) =>
            (Finset.univ.filter fun i : Fin k => f i ≠ 0).card = ℓ.1) =
          Finset.biUnion ((Finset.univ : Finset (Fin k)).powersetCard ℓ.1) (fun S =>
            Finset.univ.filter fun f : Fin k → Fin (m + 1) =>
              (Finset.univ.filter fun i : Fin k => f i ≠ 0) = S) := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_powersetCard, Finset.subset_univ]
        constructor
        · intro h; exact ⟨_, h, rfl⟩
        · rintro ⟨S, hS, rfl⟩; exact hS
      rw [hbi, Finset.sum_biUnion]
      · have hS_val : ∀ S ∈ ((Finset.univ : Finset (Fin k)).powersetCard ℓ.1),
            ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin (m + 1) =>
              (Finset.univ.filter fun i : Fin k => f i ≠ 0) = S),
              ∏ i : Fin k, ‖ψ a (f i)‖ ^ 2 =
            (1 - α ^ 2) ^ (k - ℓ.1) * (α ^ 2) ^ ℓ.1 := by
          intro S hS
          have hScard : S.card = ℓ.1 := (Finset.mem_powersetCard.mp hS).2
          have hfilt_eq : ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin (m + 1) =>
                (Finset.univ.filter fun i : Fin k => f i ≠ 0) = S),
                ∏ i : Fin k, ‖ψ a (f i)‖ ^ 2 =
              ∑ f : Fin k → Fin (m + 1),
                ∏ i : Fin k, if i ∈ S then (if f i ≠ 0 then ‖ψ a (f i)‖ ^ 2 else 0)
                  else (if f i = 0 then ‖ψ a 0‖ ^ 2 else 0) := by
            rw [← Finset.sum_subset (Finset.subset_univ _)]
            · refine Finset.sum_congr rfl fun f hf => ?_
              have hSf : (Finset.univ.filter fun i : Fin k => f i ≠ 0) = S :=
                (Finset.mem_filter.mp hf).2
              refine Finset.prod_congr rfl fun i _ => ?_
              by_cases hi : i ∈ S
              · have hne : f i ≠ 0 := by rw [← hSf] at hi; exact (Finset.mem_filter.mp hi).2
                simp [hi, hne]
              · have heq : f i = 0 := by
                  by_contra hne; apply hi; rw [← hSf]
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
                simp [hi, heq]
            · intro f _ hf
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
              have hex : ∃ i : Fin k, (i ∈ S ∧ f i = 0) ∨ (i ∉ S ∧ f i ≠ 0) := by
                by_contra hall; push Not at hall
                apply hf; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · intro hne; by_contra hi; exact hne ((hall i).2 hi)
                · intro hi; exact (hall i).1 hi
              rcases hex with ⟨i, ⟨hi, h0⟩ | ⟨hi, hne⟩⟩
              · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, h0])
              · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hne])
          rw [hfilt_eq, ← Fintype.prod_sum (fun i x =>
            if i ∈ S then (if x ≠ 0 then ‖ψ a x‖ ^ 2 else 0)
            else (if x = 0 then ‖ψ a 0‖ ^ 2 else 0))]
          have hfac_i : ∀ i : Fin k,
              ∑ x : Fin (m + 1), (if i ∈ S then (if x ≠ 0 then ‖ψ a x‖ ^ 2 else 0)
                else (if x = 0 then ‖ψ a 0‖ ^ 2 else 0)) =
              if i ∈ S then α ^ 2 else 1 - α ^ 2 := by
            intro i
            by_cases hi : i ∈ S
            · simp only [hi, ↓reduceIte, Fin.sum_univ_succ, ne_eq, not_true_eq_false,
                Fin.succ_ne_zero, not_false_eq_true, zero_add, hψ_tail a]
            · simp only [hi, ↓reduceIte, Fin.sum_univ_succ, Fin.succ_ne_zero, Finset.sum_const_zero,
                add_zero, hψ_zero a]
          simp_rw [hfac_i, Finset.prod_ite, Finset.prod_const]
          have hcompl : (Finset.univ.filter fun i : Fin k => i ∉ S).card = k - ℓ.1 := by
            have h1 := Finset.card_filter_add_card_filter_not (s :=
              (Finset.univ : Finset (Fin k)))
              (p := fun i => i ∈ S)
            have h2 : (Finset.univ.filter fun i : Fin k => i ∈ S).card = ℓ.1 := by
              simpa [Finset.filter_mem_eq_inter] using hScard
            simp only [Finset.card_univ, Fintype.card_fin] at h1
            omega
          have hmem_card : (Finset.univ.filter fun i : Fin k => i ∈ S).card = ℓ.1 := by
            simpa [Finset.filter_mem_eq_inter] using hScard
          rw [hmem_card, hcompl, mul_comm]
        rw [Finset.sum_congr rfl hS_val, Finset.sum_const, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp only [pBin]; ring
      · intro S₁ _ S₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro f h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hsum_τ : ∑ c ∈ bucket ℓ, (τ c c).re =
        ∑ a : Fin M, w a * ∑ c ∈ bucket ℓ, (pureState (φ a) c c).re := by
      have hτ_cc : ∀ c : H, (τ c c).re = ∑ a : Fin M, w a * (pureState (φ a) c c).re := by
        intro c
        simp only [τ, Matrix.sum_apply, Matrix.smul_apply, Complex.re_sum, Complex.real_smul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      simp_rw [hτ_cc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
    rw [hsum_τ]
    simp_rw [hdiag_a, ← Finset.sum_mul, hw_sum, one_mul]
  -- Apply Gibbs diagonal entropy bound with q c := pBin (exc c) / (bucket (exc c)).card
  let q : H → ℝ := fun c => pBin (exc c) / ((bucket (exc c)).card : ℝ)
  have hq_pos : ∀ c : H, 0 < q c := fun c =>
    div_pos (hpBin_pos (exc c)) (Nat.cast_pos.mpr (hbucket_pos (exc c)))
  have hq_sum : ∑ c : H, q c = 1 := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin (k + 1)))) (g := exc)
      (fun _ _ => Finset.mem_univ _)]
    have hb : ∀ ℓ : Fin (k + 1),
        ∑ c ∈ Finset.univ.filter (fun c : H => exc c = ℓ), q c = pBin ℓ := by
      intro ℓ
      have hconst : ∀ c ∈ Finset.univ.filter (fun c : H => exc c = ℓ),
          q c = pBin ℓ / ((bucket ℓ).card : ℝ) := fun c hc => by
        simp only [q, (Finset.mem_filter.mp hc).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (hbucket_pos ℓ).ne')
    rw [Finset.sum_congr rfl fun ℓ _ => hb ℓ, hpBin_sum]
  have hgibbs := log_two_mul_vonNeumannEntropy_le_neg_sum_diag_log hτ_dens hq_pos hq_sum
  have hrhs_split : ∑ c : H, (τ c c).re * (-Real.log (q c)) =
      (∑ ℓ : Fin (k + 1), pBin ℓ * (-Real.log (pBin ℓ))) +
      (∑ ℓ : Fin (k + 1), pBin ℓ * Real.log ((bucket ℓ).card : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin (k + 1)))) (g := exc)
      (fun _ _ => Finset.mem_univ _), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have hconst : ∀ c ∈ bucket ℓ, -Real.log (q c) =
        -Real.log (pBin ℓ) + Real.log ((bucket ℓ).card : ℝ) := fun c hc => by
      simp only [q, (Finset.mem_filter.mp hc).2]
      rw [Real.log_div (hpBin_pos ℓ).ne' (Nat.cast_ne_zero.mpr (hbucket_pos ℓ).ne')]
      ring
    have heq : ∑ c ∈ Finset.univ.filter (fun c : H => exc c = ℓ), (τ c c).re * (-Real.log (q c)) =
        (∑ c ∈ bucket ℓ, (τ c c).re) * (-Real.log (pBin ℓ) + Real.log ((bucket ℓ).card : ℝ)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun c hc => by rw [hconst c hc]
    rw [heq, hdiag_bucket ℓ]; ring
  -- Term 1: Shannon entropy of pBin ≤ 1 + k * α² (via KL against geometric with mean μ = k * α²)
  set μ : ℝ := (k : ℝ) * α ^ 2
  have hμ_nn : 0 ≤ μ := by positivity
  have hterm1 : ∑ ℓ : Fin (k + 1), pBin ℓ * (-Real.log (pBin ℓ)) ≤ 1 + μ := by
    -- Compare against geometric g ℓ = (1 / (μ + 1)) * (μ / (μ + 1))^ℓ (sums to ≤ 1)
    by_cases hμ0 : μ = 0
    · have hk0 : k = 0 := by
        rcases mul_eq_zero.mp hμ0 with h | h
        · exact_mod_cast h
        · exact absurd h hα2_pos.ne'
      have h0 : ∑ ℓ : Fin (k + 1), pBin ℓ * (-Real.log (pBin ℓ)) = 0 := by
        refine Finset.sum_eq_zero fun ℓ _ => ?_
        have hℓ0 : ℓ.1 = 0 := by omega
        have hp1 : pBin ℓ = 1 := by simp [pBin, hk0, hℓ0]
        rw [hp1, Real.log_one, neg_zero, mul_zero]
      linarith
    · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_nn (Ne.symm hμ0)
      let g : Fin (k + 1) → ℝ := fun ℓ => (1 / (μ + 1)) * (μ / (μ + 1)) ^ ℓ.1
      have hg_pos : ∀ ℓ, 0 < g ℓ := fun ℓ => by positivity
      have hg_sum : ∑ ℓ : Fin (k + 1), g ℓ ≤ 1 := by
        have hgeom : ∑ ℓ : Fin (k + 1), (μ / (μ + 1)) ^ ℓ.1 ≤ μ + 1 := by
          have hne : μ / (μ + 1) ≠ 1 := by
            intro h; have := (div_eq_one_iff_eq (by positivity)).mp h; linarith
          rw [Fin.sum_univ_eq_sum_range (fun i => (μ / (μ + 1)) ^ i), geom_sum_eq hne]
          have hsub : μ / (μ + 1) - 1 = -(1 / (μ + 1)) := by
            field_simp [show μ + 1 ≠ 0 by positivity]; ring
          rw [hsub]
          have hnn : 0 ≤ (μ / (μ + 1)) ^ (k + 1) := by positivity
          have hpos : 0 < μ + 1 := by positivity
          rw [div_neg, neg_le_iff_add_nonneg]
          have h1 : ((μ / (μ + 1)) ^ (k + 1) - 1) / (1 / (μ + 1)) =
              ((μ / (μ + 1)) ^ (k + 1) - 1) * (μ + 1) := by field_simp [hpos.ne']
          rw [h1]
          nlinarith
        calc ∑ ℓ : Fin (k + 1), g ℓ
            = (1 / (μ + 1)) * ∑ ℓ : Fin (k + 1), (μ / (μ + 1)) ^ ℓ.1 := (Finset.mul_sum ..).symm
          _ ≤ (1 / (μ + 1)) * (μ + 1) := mul_le_mul_of_nonneg_left hgeom (by positivity)
          _ = 1 := by field_simp [show μ + 1 ≠ 0 by positivity]
      have hkl : ∑ ℓ : Fin (k + 1), pBin ℓ * Real.log (g ℓ / pBin ℓ) ≤ 0 := by
        calc ∑ ℓ : Fin (k + 1), pBin ℓ * Real.log (g ℓ / pBin ℓ)
            ≤ ∑ ℓ : Fin (k + 1), pBin ℓ * (g ℓ / pBin ℓ - 1) :=
              Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
                (Real.log_le_sub_one_of_pos (div_pos (hg_pos ℓ) (hpBin_pos ℓ))) (hpBin_pos ℓ).le
          _ = (∑ ℓ : Fin (k + 1), g ℓ) - ∑ ℓ : Fin (k + 1), pBin ℓ := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun ℓ _ => ?_
              rw [mul_sub, mul_div_cancel₀ _ (hpBin_pos ℓ).ne', mul_one]
          _ ≤ 1 - 1 := by linarith [hg_sum, hpBin_sum]
          _ = 0 := by ring
      have hlog_g : ∑ ℓ : Fin (k + 1), pBin ℓ * (-Real.log (g ℓ)) =
          Real.log (μ + 1) + μ * Real.log (1 + 1 / μ) := by
        have hterm : ∀ ℓ : Fin (k + 1),
            pBin ℓ * (-Real.log (g ℓ)) =
              pBin ℓ * Real.log (μ + 1) + ((ℓ.1 : ℝ) * pBin ℓ) * Real.log (1 + 1 / μ) := by
          intro ℓ
          have h1 : -Real.log (g ℓ) = Real.log (μ + 1) + (ℓ.1 : ℝ) * Real.log (1 + 1 / μ) := by
            simp only [g]
            rw [Real.log_mul (by positivity) (by positivity),
              Real.log_div one_ne_zero (by positivity),
              Real.log_one, zero_sub, Real.log_pow, Real.log_div hμ_pos.ne' (by positivity)]
            have hinv : 1 + 1 / μ = (μ + 1) / μ := by rw [add_div, div_self hμ_pos.ne']
            rw [hinv, Real.log_div (by positivity) hμ_pos.ne']
            ring
          rw [h1]; ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hpBin_sum, one_mul, hpBin_mean]
      have hsplit : ∑ ℓ : Fin (k + 1), pBin ℓ * (-Real.log (pBin ℓ)) ≤
          ∑ ℓ : Fin (k + 1), pBin ℓ * (-Real.log (g ℓ)) := by
        have heq : ∑ ℓ : Fin (k + 1), pBin ℓ * Real.log (g ℓ / pBin ℓ) =
            (∑ ℓ : Fin (k + 1), pBin ℓ * (-Real.log (pBin ℓ))) -
            (∑ ℓ : Fin (k + 1), pBin ℓ * (-Real.log (g ℓ))) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [Real.log_div (hg_pos ℓ).ne' (hpBin_pos ℓ).ne']; ring
        linarith
      have hlog1 : Real.log (μ + 1) ≤ μ := by
        have := Real.log_le_sub_one_of_pos (show 0 < μ + 1 by positivity); linarith
      have hlog2_b : μ * Real.log (1 + 1 / μ) ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / μ by positivity)
        have hm := mul_le_mul_of_nonneg_left this hμ_pos.le
        have hrhs : μ * (1 + 1 / μ - 1) = 1 := by
          rw [add_sub_cancel_left, mul_one_div_cancel hμ_pos.ne']
        linarith
      linarith
  -- Term 2: ∑ pBin ℓ * log |bucket ℓ| ≤ (m + μ) * t + μ * log (1 / t)
  have hterm2 : ∑ ℓ : Fin (k + 1), pBin ℓ * Real.log ((bucket ℓ).card : ℝ) ≤
      ((m : ℝ) + μ) * t + μ * Real.log (1 / t) := by
    have hlog_card : ∀ ℓ : Fin (k + 1),
        Real.log ((bucket ℓ).card : ℝ) ≤
          ((m : ℝ) + (ℓ.1 : ℝ)) * t + (ℓ.1 : ℝ) * Real.log (1 / t) := by
      intro ℓ
      have hch_bound : ((bucket ℓ).card : ℝ) * t ^ ℓ.1 ≤ (1 + t) ^ (m + ℓ.1) := by
        have hch : ((bucket ℓ).card : ℝ) ≤ ((m + ℓ.1).choose ℓ.1 : ℝ) := by
          exact_mod_cast hbucket_card_le ℓ
        have hbin : ((m + ℓ.1).choose ℓ.1 : ℝ) * t ^ ℓ.1 ≤ (1 + t) ^ (m + ℓ.1) := by
          rw [add_comm (1 : ℝ) t, add_pow]
          have hmem : ℓ.1 ∈ Finset.range (m + ℓ.1 + 1) := Finset.mem_range.mpr (by omega)
          have hle := Finset.single_le_sum (f :=
            fun j => t ^ j * 1 ^ (m + ℓ.1 - j) * ((m + ℓ.1).choose j : ℝ))
            (fun j _ => by positivity) hmem
          simpa [one_pow, mul_one, mul_comm] using hle
        exact (mul_le_mul_of_nonneg_right hch (by positivity)).trans hbin
      have hpos_b : (0 : ℝ) < ((bucket ℓ).card : ℝ) := Nat.cast_pos.mpr (hbucket_pos ℓ)
      have hlog := Real.log_le_log (mul_pos hpos_b (pow_pos ht_pos _)) hch_bound
      rw [Real.log_mul hpos_b.ne' (pow_pos ht_pos _).ne', Real.log_pow, Real.log_pow] at hlog
      have h1t : Real.log (1 + t) ≤ t := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + t by positivity); linarith
      have hinv : Real.log (1 / t) = -Real.log t := by
        rw [Real.log_div one_ne_zero ht_pos.ne', Real.log_one, zero_sub]
      rw [hinv]
      have hcast : ((m + ℓ.1 : ℕ) : ℝ) = (m : ℝ) + (ℓ.1 : ℝ) := by push_cast; rfl
      rw [hcast] at hlog
      have hmul := mul_le_mul_of_nonneg_left h1t (by positivity : (0 : ℝ) ≤ (m : ℝ) + (ℓ.1 : ℝ))
      linarith
    calc ∑ ℓ : Fin (k + 1), pBin ℓ * Real.log ((bucket ℓ).card : ℝ)
        ≤ ∑ ℓ : Fin (k + 1), pBin ℓ * (((m : ℝ) + (ℓ.1 : ℝ)) * t + (ℓ.1 : ℝ) * Real.log (1 / t)) :=
          Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (hlog_card ℓ) (hpBin_pos ℓ).le
      _ = ((m : ℝ) * ∑ ℓ : Fin (k + 1), pBin ℓ) * t +
          (∑ ℓ : Fin (k + 1), (ℓ.1 : ℝ) * pBin ℓ) * (t + Real.log (1 / t)) := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ℓ _ => by ring
      _ = ((m : ℝ) + μ) * t + μ * Real.log (1 / t) := by
          rw [hpBin_sum, mul_one, hpBin_mean]; ring
  linarith

end DickeEntropy

/-! ### General rank-`≤ r` infidelity lower bound (`lemma_2_2_hhj_lower_infidelity`) -/

/-! ### Cauchy–Schwarz rank bound on fidelity -/


/-- Helper: Cauchy–Schwarz on `rootFidelity`: if `Matrix.rank ρ ≤ r`, then
`rootFidelity ρ σ ^ 2 ≤ r * (ρ * σ).trace.re`. -/
theorem rootFidelity_sq_le_rank_mul_trace_mul {d r : ℕ}
    {ρ σ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hr : Matrix.rank ρ ≤ r) :
    rootFidelity ρ σ ^ 2 ≤ (r : ℝ) * (ρ * σ).trace.re := by
  set M := CFC.sqrt ρ * σ * CFC.sqrt ρ
  have hM_psd : M.PosSemidef := by
    have hρs : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
    have heq : M = CFC.sqrt ρ * σ * (CFC.sqrt ρ)ᴴ := by rw [hρs]
    rw [heq]
    exact hσ.posSemidef.mul_mul_conjTranspose_same (CFC.sqrt ρ)
  have hM_rank : Matrix.rank M ≤ r := by
    -- range M ≤ range (CFC.sqrt ρ) = range ρ (since √ρ √ρ = ρ → ker √ρ = ker ρ)
    have h1 : LinearMap.range M.mulVecLin ≤ LinearMap.range (CFC.sqrt ρ).mulVecLin := by
      rintro _ ⟨v, rfl⟩
      exact ⟨(σ * CFC.sqrt ρ) *ᵥ v, by simp [M, Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩
    have hker : LinearMap.ker (CFC.sqrt ρ).mulVecLin = LinearMap.ker ρ.mulVecLin := by
      ext v
      simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      constructor
      · intro hv
        rw [← CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg, ← Matrix.mulVec_mulVec, hv,
          Matrix.mulVec_zero]
      · intro hv
        have hsq : (CFC.sqrt ρ *ᵥ v) ⬝ᵥ star (CFC.sqrt ρ *ᵥ v) = 0 := by
          have hρs : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
            (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
          have h1 : star v ⬝ᵥ (ρ *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
          rw [← CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg, ← Matrix.mulVec_mulVec] at h1
          have h2 : star (CFC.sqrt ρ *ᵥ v) ⬝ᵥ (CFC.sqrt ρ *ᵥ v) = 0 := by
            have heq : star (CFC.sqrt ρ *ᵥ v) ⬝ᵥ (CFC.sqrt ρ *ᵥ v) =
                star v ⬝ᵥ (((CFC.sqrt ρ)ᴴ * CFC.sqrt ρ) *ᵥ v) := by
              rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
            rw [heq, hρs, CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg, hv, dotProduct_zero]
          simpa [dotProduct_comm] using h2
        ext i
        have hre := congrArg Complex.re hsq
        simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at hre
        have hnn : ∀ j ∈ Finset.univ, (0 : ℝ) ≤
          ((CFC.sqrt ρ *ᵥ v) j * star ((CFC.sqrt ρ *ᵥ v) j)).re :=
          fun j _ => by
            rw [Complex.star_def, Complex.mul_conj']
            exact_mod_cast sq_nonneg ‖(CFC.sqrt ρ *ᵥ v) j‖
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hre i (Finset.mem_univ i)
        rw [Complex.star_def, Complex.mul_conj'] at h0
        have hn0 : ‖(CFC.sqrt ρ *ᵥ v) i‖ ^ 2 = 0 := by exact_mod_cast h0
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn0)
    have hrank_sqrt : Matrix.rank (CFC.sqrt ρ) = Matrix.rank ρ := by
      have h1 := LinearMap.finrank_range_add_finrank_ker (CFC.sqrt ρ).mulVecLin
      have h2 := LinearMap.finrank_range_add_finrank_ker ρ.mulVecLin
      rw [hker] at h1
      change Module.finrank ℂ (LinearMap.range (CFC.sqrt ρ).mulVecLin) =
        Module.finrank ℂ (LinearMap.range ρ.mulVecLin)
      omega
    calc Matrix.rank M = Module.finrank ℂ (LinearMap.range M.mulVecLin) := rfl
      _ ≤ Module.finrank ℂ (LinearMap.range (CFC.sqrt ρ).mulVecLin) := Submodule.finrank_mono h1
      _ = Matrix.rank ρ := hrank_sqrt
      _ ≤ r := hr
  -- Number of nonzero eigenvalues of M is ≤ Matrix.rank M ≤ r
  have hH := hM_psd.isHermitian
  let S := Finset.univ.filter fun i : Fin d => hH.eigenvalues i ≠ 0
  have hS_card : S.card ≤ r := by
    -- Eigenvectors for i ∈ S are linearly independent and lie in range M.mulVecLin
    have hle_rank : S.card ≤ Matrix.rank M := by
      have hli : LinearIndependent ℂ (fun i : S =>
          (WithLp.ofLp (hH.eigenvectorBasis i.1) : Fin d → ℂ)) := by
        have horth := hH.eigenvectorBasis.orthonormal.linearIndependent
        exact (horth.comp (fun i : S => i.1) Subtype.val_injective).map'
          (WithLp.linearEquiv 2 ℂ (Fin d → ℂ)).toLinearMap
          (LinearEquiv.ker _)
      have hsub : Submodule.span ℂ (Set.range fun i : S =>
            (WithLp.ofLp (hH.eigenvectorBasis i.1) : Fin d → ℂ)) ≤
          LinearMap.range M.mulVecLin := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        have hne : (hH.eigenvalues i.1 : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Finset.mem_filter.mp i.2).2
        refine ⟨(hH.eigenvalues i.1 : ℂ)⁻¹ • (WithLp.ofLp (hH.eigenvectorBasis i.1) : Fin d →
          ℂ), ?_⟩
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul]
        have heig : M *ᵥ (WithLp.ofLp (hH.eigenvectorBasis i.1) : Fin d → ℂ) =
            (hH.eigenvalues i.1 : ℂ) • (WithLp.ofLp (hH.eigenvectorBasis i.1) : Fin d → ℂ) := by
          simpa [Complex.real_smul] using hH.mulVec_eigenvectorBasis i.1
        rw [heig, smul_smul, inv_mul_cancel₀ hne, one_smul]
      have hfin := Submodule.finrank_mono hsub
      rw [finrank_span_eq_card hli, Fintype.card_coe] at hfin
      exact hfin
    exact hle_rank.trans hM_rank
  -- rootFidelity ρ σ = ∑_{i ∈ S} √(λ_i), (ρ * σ).trace.re = M.trace.re = ∑_{i ∈ S} λ_i
  have hspecM : M = (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
      (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
    simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hH.spectral_theorem
  set UM := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hUMu' : UMᴴ * UM = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hfid_eq : rootFidelity ρ σ = ∑ i ∈ S, Real.sqrt (hH.eigenvalues i) := by
    have hsqrtM : CFC.sqrt M = UM * Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i) : ℂ)) *
        UMᴴ := by
      have hD_psd : (Matrix.diagonal fun i : Fin d =>
          (Real.sqrt (hH.eigenvalues i) : ℂ)).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]; intro i; exact_mod_cast Real.sqrt_nonneg _
      have hR_psd := hD_psd.mul_mul_conjTranspose_same UM
      refine (CFC.sqrt_eq_iff _ _ hM_psd.nonneg hR_psd.nonneg).mpr ?_
      calc UM * Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i) : ℂ)) * UMᴴ *
            (UM * Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i) : ℂ)) * UMᴴ)
          = UM * (Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i) : ℂ)) * (UMᴴ * UM) *
              Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i) : ℂ))) * UMᴴ := by
            simp only [Matrix.mul_assoc]
        _ = UM * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * UMᴴ := by
            rw [hUMu', Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            have hdiag_eq : (fun i : Fin d => (Real.sqrt (hH.eigenvalues i) : ℂ) *
                (Real.sqrt (hH.eigenvalues i) : ℂ)) = fun i => (hH.eigenvalues i : ℂ) := by
              funext i
              exact_mod_cast Real.mul_self_sqrt (hM_psd.eigenvalues_nonneg i)
            rw [hdiag_eq]
        _ = M := hspecM.symm
    have hrf : rootFidelity ρ σ = (CFC.sqrt M).trace.re := by
      rw [rootFidelity_comm, rootFidelity, Matrix.traceNorm]
      have hprod : (CFC.sqrt σ * CFC.sqrt ρ)ᴴ * (CFC.sqrt σ * CFC.sqrt ρ) = M := by
        have hρs : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
          (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
        have hσs : (CFC.sqrt σ)ᴴ = CFC.sqrt σ :=
          (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq
        rw [conjTranspose_mul, hρs, hσs, Matrix.mul_assoc,
          ← Matrix.mul_assoc (CFC.sqrt σ) (CFC.sqrt σ),
          CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg, ← Matrix.mul_assoc]
      rw [hprod]
    rw [hrf, hsqrtM, Matrix.trace_mul_cycle, hUMu', Matrix.one_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq, Complex.re_sum,
      Complex.ofReal_re]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    rw [hi, Real.sqrt_zero]
  have htr_eq : (ρ * σ).trace.re = ∑ i ∈ S, hH.eigenvalues i := by
    have htrM : M.trace = (ρ * σ).trace := by
      simp only [M]
      rw [Matrix.trace_mul_cycle, CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg]
    have htrM_eig : M.trace = ∑ i : Fin d, (hH.eigenvalues i : ℂ) := by
      conv_lhs => rw [hspecM]
      rw [Matrix.trace_mul_cycle, hUMu', Matrix.one_mul]
      simp [Matrix.trace, Matrix.diag_apply]
    rw [← htrM, htrM_eig, Complex.re_sum]
    simp only [Complex.ofReal_re]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    exact hi
  rw [hfid_eq, htr_eq]
  have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun i => Real.sqrt (hH.eigenvalues i))
  have hsq : ∑ i ∈ S, Real.sqrt (hH.eigenvalues i) ^ 2 = ∑ i ∈ S, hH.eigenvalues i :=
    Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hM_psd.eigenvalues_nonneg i)
  rw [hsq] at hcs
  have hsum_nn : 0 ≤ ∑ i ∈ S, hH.eigenvalues i :=
    Finset.sum_nonneg fun i _ => hM_psd.eigenvalues_nonneg i
  exact hcs.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS_card) hsum_nn)

end

end Papers.arxiv_2209_02240
