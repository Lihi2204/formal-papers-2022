/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Colonius, Alexandre Santana, Juliana
   Setti, "Controllability of periodic linear systems, the Poincare sphere, and quasi-affine
   systems", arXiv:2212.05308, https://arxiv.org/abs/2212.05308, DOI:
   https://doi.org/10.1007/s00498-023-00369-y. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05308.DiscreteLyapunov
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
# Matrix Conjugation Covariance and Modulus-Splitting Witnesses

Specializes modulus subspaces to real square matrices via `Matrix.toEuclideanLin` and provides
concrete matrix witnesses:

1. Conjugation covariance under `P * A * P⁻¹`.
2. Non-diagonalizable contraction witness `jordanHalfMatrix` (`‖A‖ > 1` with `E⁻ = ⊤`).
3. Four-dimensional mixed hyperbolic-plus-rotation witness `mixedBlockMatrix` exhibiting
   simultaneously nontrivial `E⁻`, non-real unit-circle `E⁰`, nontrivial `E⁺`, and sharpness of
   the two-sided Lyapunov exponent characterization.

## Main declarations

- `Papers.arxiv_2212_05308.modulusSubspace_toEuclideanLin_conj`,
  `Papers.arxiv_2212_05308.stableSubspace_toEuclideanLin_conj`,
  `Papers.arxiv_2212_05308.centerSubspace_toEuclideanLin_conj`,
  `Papers.arxiv_2212_05308.unstableSubspace_toEuclideanLin_conj`
- `Papers.arxiv_2212_05308.jordanHalfMatrix`,
  `Papers.arxiv_2212_05308.jordanHalfMatrix_det`,
  `Papers.arxiv_2212_05308.stableSubspace_jordanHalfMatrix`,
  `Papers.arxiv_2212_05308.norm_one_lt_toEuclideanCLM_jordanHalfMatrix`
- `Papers.arxiv_2212_05308.mixedBlockMatrix`,
  `Papers.arxiv_2212_05308.mixedBlockMatrix_det`, `Papers.arxiv_2212_05308.mixedUnitVec`,
  `Papers.arxiv_2212_05308.mixedUnitVec_def`,
  `Papers.arxiv_2212_05308.mixedUnitVec_0_mem_stableSubspace`,
  `Papers.arxiv_2212_05308.mixedUnitVec_1_2_mem_centerSubspace`,
  `Papers.arxiv_2212_05308.mixedUnitVec_3_mem_unstableSubspace`,
  `Papers.arxiv_2212_05308.mixedBlockMatrix_nontrivial_spaces`,
  `Papers.arxiv_2212_05308.mixedBlockMatrix_twoSided_lyapunov_sharpness`

## Source correspondence

- `main.tex` (`arXiv:2212.05308v1`):
  - Section 3 (`lines 548–596`, , `\eqref{bundle1}`):
    `modulusSubspace_toEuclideanLin_conj`.
- Complementary sharpness & non-vacuity witnesses: `stableSubspace_jordanHalfMatrix`,
  `mixedBlockMatrix_nontrivial_spaces`, `mixedBlockMatrix_twoSided_lyapunov_sharpness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05308

open Filter Matrix Module Module.End Polynomial ContinuousLinearMap ContinuousLinearEquiv
open scoped Topology TensorProduct

/-! ### Matrix similarity covariance -/

section MatrixConj

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Conjugating a real square matrix `A` by an invertible matrix `P` transforms `modulusSubspace`
by `P.toEuclideanLin`. -/
theorem modulusSubspace_toEuclideanLin_conj (A P : Matrix n n ℝ) (hP : P.det ≠ 0) (S : ℝ → Prop) :
    modulusSubspace (P * A * P⁻¹).toEuclideanLin S =
      (modulusSubspace A.toEuclideanLin S).map P.toEuclideanLin := by
  let e : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n := P.toEuclideanCLE hP
  have he_lin : (e.toLinearEquiv : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) =
      P.toEuclideanLin := by
    apply LinearMap.ext; intro x
    exact toEuclideanCLE_apply P hP x
  have hconj : e.toLinearEquiv.conj A.toEuclideanLin = (P * A * P⁻¹).toEuclideanLin := by
    apply LinearMap.ext
    intro x
    change e (A.toEuclideanLin (e.symm x)) = (P * A * P⁻¹).toEuclideanLin x
    rw [toEuclideanCLE_apply, toEuclideanCLE_symm_apply]
    simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  rw [← hconj, modulusSubspace_conj, he_lin]

/-- Conjugation covariance of `stableSubspace` under invertible matrix similarity. -/
theorem stableSubspace_toEuclideanLin_conj (A P : Matrix n n ℝ) (hP : P.det ≠ 0) :
    stableSubspace (P * A * P⁻¹).toEuclideanLin =
      (stableSubspace A.toEuclideanLin).map P.toEuclideanLin := by
  rw [stableSubspace_def, stableSubspace_def]
  exact modulusSubspace_toEuclideanLin_conj A P hP _

/-- Conjugation covariance of `centerSubspace` under invertible matrix similarity. -/
theorem centerSubspace_toEuclideanLin_conj (A P : Matrix n n ℝ) (hP : P.det ≠ 0) :
    centerSubspace (P * A * P⁻¹).toEuclideanLin =
      (centerSubspace A.toEuclideanLin).map P.toEuclideanLin := by
  rw [centerSubspace_def, centerSubspace_def]
  exact modulusSubspace_toEuclideanLin_conj A P hP _

/-- Conjugation covariance of `unstableSubspace` under invertible matrix similarity. -/
theorem unstableSubspace_toEuclideanLin_conj (A P : Matrix n n ℝ) (hP : P.det ≠ 0) :
    unstableSubspace (P * A * P⁻¹).toEuclideanLin =
      (unstableSubspace A.toEuclideanLin).map P.toEuclideanLin := by
  rw [unstableSubspace_def, unstableSubspace_def]
  exact modulusSubspace_toEuclideanLin_conj A P hP _

end MatrixConj

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- A non-diagonalizable `2 × 2` Jordan block with eigenvalue `1 / 2`. -/
noncomputable def jordanHalfMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 / 2 else 1) else (if j = 0 then 0 else 1 / 2)

/-- The determinant of `jordanHalfMatrix` equals `1 / 4`. -/
theorem jordanHalfMatrix_det : jordanHalfMatrix.det = 1 / 4 := by
  rw [det_fin_two]
  simp only [jordanHalfMatrix, Matrix.of_apply]
  norm_num

/-- `jordanHalfMatrix` has full stable subspace `⊤` despite having `‖A‖ > 1` (due to the
nilpotent off-diagonal Jordan entry `1`). -/
theorem stableSubspace_jordanHalfMatrix :
    stableSubspace jordanHalfMatrix.toEuclideanLin = ⊤ := by
  let f := jordanHalfMatrix.toEuclideanLin
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single 0 1)
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single 1 1)
  have hf0 : (f - (1 / 2 : ℝ) • (1 : End ℝ (EuclideanSpace ℝ (Fin 2)))) e₀ = 0 := by
    ext i; fin_cases i <;>
      norm_num [f, e₀, toEuclideanLin, toLpLin_apply, mulVec_single_one, jordanHalfMatrix,
        Pi.single_apply, Function.swap]
  have hf1 : (f - (1 / 2 : ℝ) • (1 : End ℝ (EuclideanSpace ℝ (Fin 2)))) e₁ = e₀ := by
    ext i; fin_cases i <;>
      norm_num [f, e₀, e₁, toEuclideanLin, toLpLin_apply, mulVec_single_one, jordanHalfMatrix,
        Pi.single_apply, Function.swap]
  have hnil : aeval f ((X - C (1 / 2 : ℝ)) ^ 2) = 0 := by
    apply LinearMap.ext
    intro x
    have hx : x = x 0 • e₀ + x 1 • e₁ := by
      ext i; fin_cases i <;> simp [e₀, e₁]
    rw [map_pow, _root_.map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, hx]
    simp only [pow_two, mul_apply_eq_comp, _root_.map_add, _root_.map_smul, _root_.map_zero,
      hf0, hf1, smul_zero, zero_add, LinearMap.zero_apply]
  have hroots : ∀ z : ℂ, aeval z ((X - C (1 / 2 : ℝ)) ^ 2) = 0 → ‖z‖ < 1 := by
    intro z hz
    rw [map_pow, _root_.map_sub, aeval_X, aeval_C, pow_eq_zero_iff (by norm_num), sub_eq_zero] at hz
    rw [hz]; norm_num
  rw [stableSubspace_def, modulusSubspace_eq_ker_aeval f hnil isCoprime_one_right (mul_one _)
    hroots (fun z hz ↦ by simp at hz), hnil, LinearMap.ker_zero]

/-- `jordanHalfMatrix` induces a continuous linear map of operator norm strictly greater than `1`.
-/
theorem norm_one_lt_toEuclideanCLM_jordanHalfMatrix :
    (1 : ℝ) < ‖toEuclideanCLM (𝕜 := ℝ) jordanHalfMatrix‖ := by
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single 1 1)
  have he₁ : ‖e₁‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]
    simp [e₁, Fin.sum_univ_two]
  have hval : 1 < ‖toEuclideanCLM (𝕜 := ℝ) jordanHalfMatrix e₁‖ := by
    rw [toEuclideanCLM_apply, PiLp.norm_eq_of_L2]
    have h0 : (jordanHalfMatrix.toEuclideanLin e₁) 0 = 1 := by
      norm_num [toLpLin_apply, mulVec_single_one, jordanHalfMatrix, e₁, Function.swap]
    have h1 : (jordanHalfMatrix.toEuclideanLin e₁) 1 = 1 / 2 := by
      norm_num [toLpLin_apply, mulVec_single_one, jordanHalfMatrix, e₁, Function.swap]
    rw [Fin.sum_univ_two, h0, h1, ← Real.sqrt_one]
    refine Real.sqrt_lt_sqrt zero_le_one ?_
    norm_num
  calc (1 : ℝ) < ‖toEuclideanCLM (𝕜 := ℝ) jordanHalfMatrix e₁‖ := hval
    _ ≤ ‖toEuclideanCLM (𝕜 := ℝ) jordanHalfMatrix‖ * ‖e₁‖ := le_opNorm _ _
    _ = ‖toEuclideanCLM (𝕜 := ℝ) jordanHalfMatrix‖ := by rw [he₁, mul_one]

/-- A `4 × 4` block-diagonal matrix with blocks `[1 / 2]`, `[[0, -1], [1, 0]]`, and `[2]`,
simultaneously exhibiting nontrivial `E⁻`, non-real unit-circle `E⁰`, and nontrivial `E⁺`. -/
noncomputable def mixedBlockMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 / 2
    else if i = 1 ∧ j = 2 then -1
    else if i = 2 ∧ j = 1 then 1
    else if i = 3 ∧ j = 3 then 2
    else 0

/-- The determinant of `mixedBlockMatrix` equals `1`. -/
theorem mixedBlockMatrix_det : mixedBlockMatrix.det = 1 := by
  norm_num [det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, det_fin_two, mixedBlockMatrix]

/-- Standard basis vector `k : Fin 4` in `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def mixedUnitVec (k : Fin 4) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (Pi.single k 1)

theorem mixedUnitVec_def (k : Fin 4) :
    mixedUnitVec k = WithLp.toLp 2 (Pi.single k 1) := by rfl

private lemma mixedBlockMatrix_apply_0 :
    mixedBlockMatrix.toEuclideanLin (mixedUnitVec 0) = (1 / 2 : ℝ) • mixedUnitVec 0 := by
  ext i
  fin_cases i <;>
    norm_num [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_four, mixedBlockMatrix,
      mixedUnitVec_def, Function.swap]

private lemma mixedBlockMatrix_apply_1 :
    mixedBlockMatrix.toEuclideanLin (mixedUnitVec 1) = mixedUnitVec 2 := by
  ext i
  fin_cases i <;>
    norm_num [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_four, mixedBlockMatrix,
      mixedUnitVec_def, Function.swap]

private lemma mixedBlockMatrix_apply_2 :
    mixedBlockMatrix.toEuclideanLin (mixedUnitVec 2) = -mixedUnitVec 1 := by
  ext i
  fin_cases i <;>
    norm_num [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_four, mixedBlockMatrix,
      mixedUnitVec_def, Function.swap]

private lemma mixedBlockMatrix_apply_3 :
    mixedBlockMatrix.toEuclideanLin (mixedUnitVec 3) = (2 : ℝ) • mixedUnitVec 3 := by
  ext i
  fin_cases i <;>
    norm_num [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_four, mixedBlockMatrix,
      mixedUnitVec_def, Function.swap]

/-- The zeroth basis vector lies in the stable subspace of `mixedBlockMatrix`. -/
theorem mixedUnitVec_0_mem_stableSubspace :
    mixedUnitVec 0 ∈ stableSubspace mixedBlockMatrix.toEuclideanLin := by
  rw [stableSubspace_def]
  have heig : mixedUnitVec 0 ∈ genEigenspace mixedBlockMatrix.toEuclideanLin (1 / 2 : ℝ) ⊤ := by
    rw [mem_genEigenspace]; refine ⟨1, le_top, ?_⟩; simp [mixedBlockMatrix_apply_0]
  rw [← realGenEigenspace_ofReal] at heig
  exact modulusSubspace_mono _ (P := (· = 1 / 2)) (fun _ h ↦ by rw [h]; norm_num)
    (realGenEigenspace_le_modulusSubspace _ (P := (· = 1 / 2))
      (show ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 by norm_num) ⊤ heig)

/-- The first and second basis vectors lie in the center subspace of `mixedBlockMatrix`. -/
theorem mixedUnitVec_1_2_mem_centerSubspace :
    mixedUnitVec 1 ∈ centerSubspace mixedBlockMatrix.toEuclideanLin ∧
    mixedUnitVec 2 ∈ centerSubspace mixedBlockMatrix.toEuclideanLin := by
  let z : ℂ ⊗[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (1 : ℂ) ⊗ₜ[ℝ] mixedUnitVec 1 - Complex.I ⊗ₜ[ℝ] mixedUnitVec 2
  have hz_eig : z ∈ genEigenspace (mixedBlockMatrix.toEuclideanLin.baseChange ℂ) Complex.I ⊤ := by
    rw [mem_genEigenspace]
    refine ⟨1, le_top, ?_⟩
    rw [pow_one, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
    simp only [z, _root_.map_sub, smul_sub, LinearMap.baseChange_tmul, mixedBlockMatrix_apply_1,
      mixedBlockMatrix_apply_2, TensorProduct.tmul_neg]
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one,
      Complex.I_mul_I, TensorProduct.neg_tmul]
    abel
  have h1 : mixedUnitVec 1 ∈ realGenEigenspace mixedBlockMatrix.toEuclideanLin Complex.I ⊤ := by
    simpa [z] using realPart_mem_realGenEigenspace hz_eig
  have h2 : mixedUnitVec 2 ∈ realGenEigenspace mixedBlockMatrix.toEuclideanLin Complex.I ⊤ := by
    have hi := imaginaryPart_mem_realGenEigenspace hz_eig
    have heq : TauCeti.imaginaryPart (EuclideanSpace ℝ (Fin 4)) z = -mixedUnitVec 2 := by
      simp [z]
    rw [heq] at hi
    simpa using Submodule.neg_mem _ hi
  rw [centerSubspace_def]
  exact ⟨realGenEigenspace_le_modulusSubspace _ (by simp) ⊤ h1,
    realGenEigenspace_le_modulusSubspace _ (by simp) ⊤ h2⟩

/-- The third basis vector lies in the unstable subspace of `mixedBlockMatrix`. -/
theorem mixedUnitVec_3_mem_unstableSubspace :
    mixedUnitVec 3 ∈ unstableSubspace mixedBlockMatrix.toEuclideanLin := by
  rw [unstableSubspace_def]
  have heig : mixedUnitVec 3 ∈ genEigenspace mixedBlockMatrix.toEuclideanLin (2 : ℝ) ⊤ := by
    rw [mem_genEigenspace]; refine ⟨1, le_top, ?_⟩; simp [mixedBlockMatrix_apply_3]
  rw [← realGenEigenspace_ofReal] at heig
  exact modulusSubspace_mono _ (P := (· = 2)) (fun _ h ↦ by rw [h]; norm_num)
    (realGenEigenspace_le_modulusSubspace _ (P := (· = 2))
      (show ‖((2 : ℝ) : ℂ)‖ = 2 by norm_num) ⊤ heig)

/-- All three modulus subspaces `E⁻`, `E⁰`, `E⁺` of `mixedBlockMatrix` are nontrivial. -/
theorem mixedBlockMatrix_nontrivial_spaces :
    stableSubspace mixedBlockMatrix.toEuclideanLin ≠ ⊥ ∧
    centerSubspace mixedBlockMatrix.toEuclideanLin ≠ ⊥ ∧
    unstableSubspace mixedBlockMatrix.toEuclideanLin ≠ ⊥ := by
  have hne (k : Fin 4) : mixedUnitVec k ≠ 0 := by
    intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v k) h0
    simp [mixedUnitVec_def] at this
  exact ⟨(Submodule.ne_bot_iff _).mpr ⟨_, mixedUnitVec_0_mem_stableSubspace, hne 0⟩,
    (Submodule.ne_bot_iff _).mpr ⟨_, mixedUnitVec_1_2_mem_centerSubspace.1, hne 1⟩,
    (Submodule.ne_bot_iff _).mpr ⟨_, mixedUnitVec_3_mem_unstableSubspace, hne 3⟩⟩

private lemma zpow_smul_of_apply_eq_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : V ≃L[ℝ] V) {v : V} {c : ℝ} (hc : c ≠ 0) (hv : e v = c • v) (k : ℤ) :
    (e ^ k) v = (c ^ k) • v := by
  have hinv : e.symm v = c⁻¹ • v := by
    rw [ContinuousLinearEquiv.symm_apply_eq, _root_.map_smul, hv, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  induction k using Int.induction_on with
  | zero => rw [zpow_zero, zpow_zero, one_smul]; rfl
  | succ k ih =>
    rw [zpow_add e (k : ℤ) 1, zpow_one]
    change (e ^ (k : ℤ)) (e v) = c ^ ((k : ℤ) + 1) • v
    rw [hv, _root_.map_smul, ih, smul_smul, zpow_add_one₀ hc]
    ring_nf
  | pred k ih =>
    rw [sub_eq_add_neg, zpow_add e (-(k : ℤ)) (-1), _root_.zpow_neg_one]
    change (e ^ (-(k : ℤ))) (e.symm v) = c ^ (-(k : ℤ) - 1) • v
    rw [hinv, _root_.map_smul, ih, smul_smul, zpow_sub_one₀ hc]
    ring_nf

/-- Two-sided Lyapunov sharpness on `mixedBlockMatrix`: the mixed vector `v₀ + v₃` has forward
Lyapunov exponent `log 2` and backward Lyapunov exponent `log (1 / 2)`, so the forward limit alone
does not place `v₀ + v₃` in `E_2`. -/
theorem mixedBlockMatrix_twoSided_lyapunov_sharpness :
    let e := mixedBlockMatrix.toEuclideanCLE (by rw [mixedBlockMatrix_det]; norm_num)
    let x := mixedUnitVec 0 + mixedUnitVec 3
    Tendsto (fun k : ℤ ↦ Real.log ‖(e ^ k) x‖ / (k : ℝ)) atTop (𝓝 (Real.log 2)) ∧
    Tendsto (fun k : ℤ ↦ Real.log ‖(e ^ k) x‖ / (k : ℝ)) atBot (𝓝 (Real.log (1 / 2))) ∧
    x ∉ modulusSubspace (e : End ℝ (EuclideanSpace ℝ (Fin 4))) (· = 2) := by
  intro e x
  have he_lin : (e : End ℝ (EuclideanSpace ℝ (Fin 4))) = mixedBlockMatrix.toEuclideanLin := by
    apply LinearMap.ext; intro y
    exact toEuclideanCLE_apply mixedBlockMatrix _ y
  have hx0 : mixedUnitVec 0 ≠ 0 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) h
    simp [mixedUnitVec_def] at this
  have hx0_mem :
      mixedUnitVec 0 ∈ modulusSubspace (e : End ℝ (EuclideanSpace ℝ (Fin 4))) (· = 1 / 2) := by
    have heig : mixedUnitVec 0 ∈ genEigenspace mixedBlockMatrix.toEuclideanLin (1 / 2 : ℝ) ⊤ := by
      rw [mem_genEigenspace]; refine ⟨1, le_top, ?_⟩; simp [mixedBlockMatrix_apply_0]
    rw [← realGenEigenspace_ofReal] at heig
    have hmem := realGenEigenspace_le_modulusSubspace _ (P := (· = 1 / 2))
      (show ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 by norm_num) ⊤ heig
    rwa [he_lin]
  have hx3_mem :
      mixedUnitVec 3 ∈ modulusSubspace (e : End ℝ (EuclideanSpace ℝ (Fin 4))) (· = 2) := by
    have heig : mixedUnitVec 3 ∈ genEigenspace mixedBlockMatrix.toEuclideanLin (2 : ℝ) ⊤ := by
      rw [mem_genEigenspace]; refine ⟨1, le_top, ?_⟩; simp [mixedBlockMatrix_apply_3]
    rw [← realGenEigenspace_ofReal] at heig
    have hmem := realGenEigenspace_le_modulusSubspace _ (P := (· = 2))
      (show ‖((2 : ℝ) : ℂ)‖ = 2 by norm_num) ⊤ heig
    rwa [he_lin]
  have hpow0 (k : ℤ) : (e ^ k) (mixedUnitVec 0) = ((1 / 2 : ℝ) ^ k) • mixedUnitVec 0 :=
    zpow_smul_of_apply_eq_smul e (by norm_num)
      (by simpa [e, toEuclideanCLE_apply] using mixedBlockMatrix_apply_0) k
  have hpow3 (k : ℤ) : (e ^ k) (mixedUnitVec 3) = ((2 : ℝ) ^ k) • mixedUnitVec 3 :=
    zpow_smul_of_apply_eq_smul e (by norm_num)
      (by simpa [e, toEuclideanCLE_apply] using mixedBlockMatrix_apply_3) k
  have hnorm_x (k : ℤ) :
      ‖(e ^ k) x‖ = Real.sqrt (((1 / 2 : ℝ) ^ k) ^ 2 + ((2 : ℝ) ^ k) ^ 2) := by
    rw [show (e ^ k) x = (e ^ k) (mixedUnitVec 0) + (e ^ k) (mixedUnitVec 3) from
        _root_.map_add (e ^ k) _ _,
      hpow0, hpow3, PiLp.norm_eq_of_L2]
    simp [Fin.sum_univ_four, mixedUnitVec_def]
  have hnot : x ∉ modulusSubspace (e : End ℝ (EuclideanSpace ℝ (Fin 4))) (· = 2) := by
    intro hmem
    have hdisj : Disjoint (modulusSubspace (e : End ℝ (EuclideanSpace ℝ (Fin 4))) (· = 1 / 2))
        (modulusSubspace (e : End ℝ (EuclideanSpace ℝ (Fin 4))) (· = 2)) :=
      disjoint_modulusSubspace _ fun _ ⟨h1, h2⟩ ↦ by linarith
    have h0_2 :
        mixedUnitVec 0 ∈ modulusSubspace (e : End ℝ (EuclideanSpace ℝ (Fin 4))) (· = 2) := by
      rw [show mixedUnitVec 0 = x - mixedUnitVec 3 by simp [x]]
      exact Submodule.sub_mem _ hmem hx3_mem
    have hbot : mixedUnitVec 0 = 0 := by
      rw [← Submodule.mem_bot (R := ℝ), ← hdisj.eq_bot]; exact ⟨hx0_mem, h0_2⟩
    exact hx0 hbot
  have htoNat : Tendsto Int.toNat atTop atTop :=
    tendsto_atTop_atTop.mpr fun n ↦ ⟨(n : ℤ), fun k hk ↦ by omega⟩
  refine ⟨?_, ?_, hnot⟩
  · have htop_eq : ∀ᶠ k : ℤ in atTop,
        Real.log ‖(e ^ k) x‖ / (k : ℝ) =
          Real.log 2 + Real.log (Real.sqrt (((1 / 4 : ℝ) ^ k) ^ 2 + 1)) / (k : ℝ) := by
      filter_upwards [eventually_ge_atTop (1 : ℤ)] with k hk
      have hk0 : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      rw [hnorm_x k]
      have hsq : Real.sqrt (((1 / 2 : ℝ) ^ k) ^ 2 + ((2 : ℝ) ^ k) ^ 2) =
          (2 : ℝ) ^ k * Real.sqrt (((1 / 4 : ℝ) ^ k) ^ 2 + 1) := by
        calc Real.sqrt (((1 / 2 : ℝ) ^ k) ^ 2 + ((2 : ℝ) ^ k) ^ 2)
            = Real.sqrt (((2 : ℝ) ^ k) ^ 2 * (((1 / 4 : ℝ) ^ k) ^ 2 + 1)) := by
              congr 1; rw [mul_add, mul_one, ← mul_pow, ← mul_zpow]; norm_num
          _ = (2 : ℝ) ^ k * Real.sqrt (((1 / 4 : ℝ) ^ k) ^ 2 + 1) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h2k.le]
      rw [hsq, Real.log_mul h2k.ne' (Real.sqrt_ne_zero'.mpr (by positivity)),
        Real.log_zpow, add_div, mul_div_cancel_left₀ _ hk0]
    have hrem : Tendsto (fun k : ℤ ↦ Real.log (Real.sqrt (((1 / 4 : ℝ) ^ k) ^ 2 + 1)) / (k : ℝ))
        atTop (𝓝 0) := by
      have hz : Tendsto (fun k : ℤ ↦ (1 / 4 : ℝ) ^ k) atTop (𝓝 0) := by
        refine ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ))
          (by norm_num) (by norm_num)).comp htoNat).congr' ?_
        filter_upwards [eventually_ge_atTop (0 : ℤ)] with k hk
        rw [Function.comp_apply, ← zpow_natCast, Int.toNat_of_nonneg hk]
      have hnum : Tendsto (fun k : ℤ ↦ Real.log (Real.sqrt (((1 / 4 : ℝ) ^ k) ^ 2 + 1)))
          atTop (𝓝 (Real.log (Real.sqrt (0 ^ 2 + 1)))) :=
        (Real.continuousAt_log (by norm_num)).tendsto.comp
          (Real.continuous_sqrt.continuousAt.tendsto.comp ((hz.pow 2).add_const 1))
      simpa using hnum.div_atTop tendsto_intCast_atTop_atTop
    exact ((tendsto_const_nhds.add hrem).congr' (htop_eq.mono fun _ h ↦ h.symm)).trans (by simp)
  · have hbot_eq : ∀ᶠ k : ℤ in atBot,
        Real.log ‖(e ^ k) x‖ / (k : ℝ) =
          Real.log (1 / 2) + Real.log (Real.sqrt (1 + ((4 : ℝ) ^ k) ^ 2)) / (k : ℝ) := by
      filter_upwards [eventually_le_atBot (-1 : ℤ)] with k hk
      have hk0 : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      have hhalfk : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
      rw [hnorm_x k]
      have hsq : Real.sqrt (((1 / 2 : ℝ) ^ k) ^ 2 + ((2 : ℝ) ^ k) ^ 2) =
          (1 / 2 : ℝ) ^ k * Real.sqrt (1 + ((4 : ℝ) ^ k) ^ 2) := by
        calc Real.sqrt (((1 / 2 : ℝ) ^ k) ^ 2 + ((2 : ℝ) ^ k) ^ 2)
            = Real.sqrt (((1 / 2 : ℝ) ^ k) ^ 2 * (1 + ((4 : ℝ) ^ k) ^ 2)) := by
              congr 1; rw [mul_add, mul_one, ← mul_pow, ← mul_zpow]; norm_num
          _ = (1 / 2 : ℝ) ^ k * Real.sqrt (1 + ((4 : ℝ) ^ k) ^ 2) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hhalfk.le]
      rw [hsq, Real.log_mul hhalfk.ne' (Real.sqrt_ne_zero'.mpr (by positivity)),
        Real.log_zpow, add_div, mul_div_cancel_left₀ _ hk0]
    have hrem : Tendsto (fun k : ℤ ↦ Real.log (Real.sqrt (1 + ((4 : ℝ) ^ k) ^ 2)) / (k : ℝ))
        atBot (𝓝 0) := by
      have hz : Tendsto (fun k : ℤ ↦ (4 : ℝ) ^ k) atBot (𝓝 0) := by
        refine ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ))
          (by norm_num) (by norm_num)).comp (htoNat.comp tendsto_neg_atBot_atTop)).congr' ?_
        filter_upwards [eventually_le_atBot (0 : ℤ)] with k hk
        have hkn : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
        dsimp only [Function.comp_apply]
        rw [← zpow_natCast, hkn, show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num,
          _root_.inv_zpow, _root_.zpow_neg, inv_inv]
      have hnum : Tendsto (fun k : ℤ ↦ Real.log (Real.sqrt (1 + ((4 : ℝ) ^ k) ^ 2)))
          atBot (𝓝 (Real.log (Real.sqrt (1 + 0 ^ 2)))) :=
        (Real.continuousAt_log (by norm_num)).tendsto.comp
          (Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.add (hz.pow 2)))
      have hcast_bot : Tendsto (fun k : ℤ ↦ (k : ℝ)) atBot atBot :=
        tendsto_intCast_atBot_iff.mpr tendsto_id
      simpa using hnum.div_atBot hcast_bot
    exact ((tendsto_const_nhds.add hrem).congr' (hbot_eq.mono fun _ h ↦ h.symm)).trans (by simp)

end Witnesses

end Papers.arxiv_2212_05308
