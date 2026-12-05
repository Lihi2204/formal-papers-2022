module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsuo Kuniba, Grégoire Misguich, Vincent
   Pasquier, "Current correlations, Drude weights and large deviations in a box-ball system",
   arXiv:2201.13126, https://arxiv.org/abs/2201.13126, DOI:
   https://doi.org/10.1088/1751-8121/ac6d8c. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2201_13126.FluxJacobian

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Covariance, Cross-Correlation, and Drude Matrices

Formalizes Section 2.6.3 of Kuniba--Misguich--Pasquier
(`arXiv:2201.13126`): static covariance $C$, cross-correlation $B^{(l)}$, Drude $D^{(l)}$,
and generalized correlation $C^{(l,m)}$ matrices; two-sided inverses for $G = (1 + M\hat{y})^{-1}$;
the flux Jacobian factorization (`AMM`); hydrodynamic identities (`ABCD`); and dressing
factorizations (`Cus`, `Bus`, `Dus`).

## Main declarations

- `BoxBallSystem.rhoDiag1T`, `BoxBallSystem.yDiag1T`, `BoxBallSystem.gFactorDiag1T`,
  `BoxBallSystem.kernelMMat`, `BoxBallSystem.oneAddMMulY`, `BoxBallSystem.oneAddYMulM`,
  `BoxBallSystem.dressingG1T`: diagonal matrices, kernel $M$, resolvent $G = (1 + M\hat{y})^{-1}$,
  and two-sided inverse identities.
- `BoxBallSystem.fluxJacobianMat1T_eq_gm_velDiag_inv`,
  `BoxBallSystem.fluxJacobianMat1T_eq_kernelM_dressingG1T_velDiag_inv`: matrix form (`AMM`).
- `BoxBallSystem.covMat1T`, `BoxBallSystem.crossMatB1T`, `BoxBallSystem.drudeMat1T`,
  `BoxBallSystem.genCorrMat1T`: correlation matrices (`Cij`, `Bij`, `Dij`) and symmetries.
- `BoxBallSystem.weightedVelCov`, `BoxBallSystem.infMatMul_fluxJacobianMat1T_weightedVelCov`,
  `BoxBallSystem.fluxJacobianMat1T_mul_covMat1T_eq_mul_transpose`,
  `BoxBallSystem.crossMatB1T_eq_fluxJacobianMat1T_mul_covMat1T`,
  `BoxBallSystem.drudeMat1T_eq_sq_fluxJacobianMat1T_mul_covMat1T`,
  `BoxBallSystem.drudeMat1T_eq_fluxJacobianMat1T_mul_covMat1T_mul_transpose`,
  `BoxBallSystem.genCorrMat1T_eq_fluxJacobianMat1T_mul_covMat1T_mul_transpose`: weighted covariance
  $\tilde{C}$ and identities (`ABCD`).
- `BoxBallSystem.covMat1T_eq_cus`, `BoxBallSystem.crossMatB1T_eq_bus`,
  `BoxBallSystem.drudeMat1T_eq_dus`, `BoxBallSystem.genCorrMat1T_eq_dressing`: dressing
  factorizations (`Cus`, `Bus`, `Dus`).

## Source correspondence

From `bbs_current_fluctuations.tex` (`arXiv:2201.13126`):
- Sec. 2.6.3 (, --, lines 1034--1120).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_13126

namespace BoxBallSystem

open Filter Finset
open scoped Topology

private lemma tsum_eq_sum_range {f : ℕ → ℝ} {N : ℕ} (hf : ∀ k, N ≤ k → f k = 0) :
    ∑' k : ℕ, f k = ∑ k ∈ Finset.range N, f k :=
  tsum_eq_sum fun k hk ↦ hf k (by simpa [Finset.mem_range] using hk)

private lemma infMatMul_infDiag_left (d : ℕ → ℝ) (P : ℕ → ℕ → ℝ) (i j : ℕ) :
    infMatMul (infDiag d) P i j = d i * P i j := by
  rw [infMatMul_def, tsum_eq_single i fun k hki ↦ by simp [infDiag_def, Ne.symm hki]]
  simp [infDiag_def]

private lemma infMatMul_infDiag_congr_left (P Q : ℕ → ℕ → ℝ) (d : ℕ → ℝ)
    (h : ∀ i j, P i j = infDiag d i j) (i j : ℕ) : infMatMul P Q i j = d i * Q i j := by
  rw [infMatMul_def, (tsum_congr fun k ↦ by rw [h i k] :
    (∑' k : ℕ, P i k * Q k j) = ∑' k : ℕ, infDiag d i k * Q k j), ← infMatMul_def,
    infMatMul_infDiag_left]

private lemma infMatMul_transpose (P Q : ℕ → ℕ → ℝ) (i j : ℕ) :
    infMatMul (infMatTranspose Q) (infMatTranspose P) i j = infMatMul P Q j i := by
  rw [infMatMul_def, infMatMul_def]
  exact tsum_congr fun k ↦ by rw [infMatTranspose_def, infMatTranspose_def, mul_comm]

private lemma infDiag_comm (d : ℕ → ℝ) (i j : ℕ) : infDiag d i j = infDiag d j i := by
  rw [infDiag_def, infDiag_def]; by_cases hij : i = j <;> simp [hij, Ne.symm]

private lemma vel1T_nonneg {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (m k : ℕ) : 0 ≤ vel1T m z k := by
  cases m with
  | zero => simp
  | succ m => cases k with
    | zero => simp
    | succ k => exact (vel1T_pos (Nat.succ_pos m) hz0 hz1 (Nat.succ_pos k)).le

private lemma vel1T_le_self {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (m k : ℕ) :
    vel1T m z k ≤ vel1T m z m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [vel1T_def, vel1T_def, min_self]
    have hden : 0 < 1 - z ^ (m + 1 + 1) :=
      sub_pos.2 (pow_lt_one₀ hz0 hz1 (Nat.succ_ne_zero (m + 1)))
    exact mul_le_mul_of_nonneg_left
      ((velInf1T_strictMono hz0 hz1).monotone (min_le_right k (m + 1)))
      (div_nonneg (by positivity) hden.le)

private lemma summable_corrSpeciesWeight {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Summable fun p : ℕ ↦ corrSpeciesWeight z (p + 1) :=
  (hasSum_corrSpeciesWeight_tail le_rfl hz0 hz1).summable.congr fun p ↦ by rw [Nat.add_comm 1 p]

private lemma summable_weighted_vel_prod (w : ℕ → ℝ) (hw : Summable w) {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) (k j : ℕ) :
    Summable fun p : ℕ ↦ w p * vel1T k z (p + 1) * vel1T j z (p + 1) := by
  refine .of_norm_bounded (hw.abs.mul_right (vel1T k z k * vel1T j z j)) fun p ↦ ?_
  have hvk0 := vel1T_nonneg hz0 hz1 k (p + 1); have hvj0 := vel1T_nonneg hz0 hz1 j (p + 1)
  have hvk := vel1T_le_self hz0 hz1 k (p + 1); have hvj := vel1T_le_self hz0 hz1 j (p + 1)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hvk0, abs_of_nonneg hvj0, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hvk hvj hvj0 (hvk0.trans hvk)) (abs_nonneg (w p))

private lemma fluxJacobianMat1T_eq_zero_of_le (l : ℕ) (z : ℝ) {i k : ℕ}
    (hk : max (i + 1) l ≤ k) : fluxJacobianMat1T l z i k = 0 := by
  rw [fluxJacobianMat1T_def, fluxJacobian1T_def]
  exact fluxJacobianEOS_eq_zero_of_gt_max l (sigma1T z) (by omega)

/-! ### 1. Diagonal Matrices, Kernel Matrix `M`, and Dressing Resolvent `G` -/

/-- Diagonal soliton-density matrix $\hat{\rho} = \mathrm{diag}(\rho_1, \rho_2, \ldots)$. -/
noncomputable def rhoDiag1T (z : ℝ) (i j : ℕ) : ℝ := infDiag (fun k ↦ rho1T z (k + 1)) i j
/-- Definitional equality for `BoxBallSystem.rhoDiag1T`. -/
lemma rhoDiag1T_def (z : ℝ) (i j : ℕ) :
    rhoDiag1T z i j = infDiag (fun k ↦ rho1T z (k + 1)) i j := by rfl

/-- Diagonal fugacity-ratio matrix $\hat{y} = \mathrm{diag}(y_1, y_2, \ldots)$. -/
noncomputable def yDiag1T (z : ℝ) (i j : ℕ) : ℝ := infDiag (fun k ↦ y1T z (k + 1)) i j
/-- Definitional equality for `BoxBallSystem.yDiag1T`. -/
lemma yDiag1T_def (z : ℝ) (i j : ℕ) :
    yDiag1T z i j = infDiag (fun k ↦ y1T z (k + 1)) i j := by rfl

/-- Diagonal thermal factor matrix $\hat{g} = \mathrm{diag}(1 + y_1, 1 + y_2, \ldots)$. -/
noncomputable def gFactorDiag1T (z : ℝ) (i j : ℕ) : ℝ :=
  infDiag (fun k ↦ 1 + y1T z (k + 1)) i j
/-- Definitional equality for `BoxBallSystem.gFactorDiag1T`. -/
lemma gFactorDiag1T_def (z : ℝ) (i j : ℕ) :
    gFactorDiag1T z i j = infDiag (fun k ↦ 1 + y1T z (k + 1)) i j := by rfl

/-- Identity $\hat{g} = 1 + \hat{y}$ (line 1074). -/
theorem gFactorDiag1T_eq_one_add_yDiag1T (z : ℝ) (i j : ℕ) :
    gFactorDiag1T z i j = infDiag (fun _ ↦ 1) i j + yDiag1T z i j := by
  rw [gFactorDiag1T_def, yDiag1T_def, infDiag_def, infDiag_def, infDiag_def]; split_ifs <;> ring

/-- 0-based collision shift kernel matrix $M_{i,j} = M_{i+1,j+1} = 2\min(i+1, j+1)$. -/
noncomputable def kernelMMat (i j : ℕ) : ℝ := kernelM (i + 1) (j + 1)
/-- Definitional equality for `BoxBallSystem.kernelMMat`. -/
lemma kernelMMat_def (i j : ℕ) : kernelMMat i j = kernelM (i + 1) (j + 1) := by rfl
/-- Symmetry $M_{i,j} = M_{j,i}$ of `kernelMMat`. -/
theorem kernelMMat_comm (i j : ℕ) : kernelMMat i j = kernelMMat j i := kernelM_comm _ _

/-- Infinite matrix $(1 + M\hat{y})_{i,j} = \delta_{i,j} + M_{i+1,j+1} y_{j+1}(z)$. -/
noncomputable def oneAddMMulY (z : ℝ) (i j : ℕ) : ℝ :=
  infDiag (fun _ ↦ 1) i j + kernelMMat i j * y1T z (j + 1)
/-- Definitional equality for `BoxBallSystem.oneAddMMulY`. -/
lemma oneAddMMulY_def (z : ℝ) (i j : ℕ) :
    oneAddMMulY z i j = infDiag (fun _ ↦ 1) i j + kernelMMat i j * y1T z (j + 1) := by rfl

/-- Infinite matrix $(1 + \hat{y}M)_{i,j} = \delta_{i,j} + y_{i+1}(z) M_{i+1,j+1}$. -/
noncomputable def oneAddYMulM (z : ℝ) (i j : ℕ) : ℝ :=
  infDiag (fun _ ↦ 1) i j + y1T z (i + 1) * kernelMMat i j
/-- Definitional equality for `BoxBallSystem.oneAddYMulM`. -/
lemma oneAddYMulM_def (z : ℝ) (i j : ℕ) :
    oneAddYMulM z i j = infDiag (fun _ ↦ 1) i j + y1T z (i + 1) * kernelMMat i j := by rfl

/-- Transpose relation $1 + \hat{y}M = (1 + M\hat{y})^t$. -/
theorem oneAddYMulM_eq_transpose (z : ℝ) (i j : ℕ) :
    oneAddYMulM z i j = infMatTranspose (oneAddMMulY z) i j := by
  rw [oneAddYMulM_def, infMatTranspose_def, oneAddMMulY_def, infDiag_comm (fun _ ↦ 1) i j,
    kernelMMat_comm i j, mul_comm]

/-- 1T dressing resolvent matrix $G = (1 + M\hat{y})^{-1}$ for $0 \le z < 1$. -/
noncomputable def dressingG1T {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (i j : ℕ) : ℝ :=
  dressingMatrixEntry (fun k ↦ y1T z (k + 1)) (fun k ↦ y1T_nonneg hz0 hz1 (k + 1))
    (summable_sq_mul_y1T hz0 hz1) i j
/-- Definitional equality for `BoxBallSystem.dressingG1T`. -/
lemma dressingG1T_def {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (i j : ℕ) :
    dressingG1T hz0 hz1 i j = dressingMatrixEntry (fun k ↦ y1T z (k + 1))
      (fun k ↦ y1T_nonneg hz0 hz1 (k + 1)) (summable_sq_mul_y1T hz0 hz1) i j := by rfl

/-- Right-inverse relation $G (1 + M\hat{y}) = \mathrm{Id}$ for $0 \le z < 1$. -/
theorem infMatMul_dressingG1T_oneAddMMulY {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (i j : ℕ) :
    infMatMul (dressingG1T hz0 hz1) (oneAddMMulY z) i j = infDiag (fun _ ↦ 1) i j := by
  have h1 : HasSum (fun k ↦ dressingG1T hz0 hz1 i k * infDiag (fun _ ↦ 1) k j)
      (dressingG1T hz0 hz1 i j) := (hasSum_ite_eq j (dressingG1T hz0 hz1 i j)).congr_fun
    fun k ↦ by rw [infDiag_def]; by_cases hkj : k = j <;> simp [hkj]
  have hgm := (hasSum_dressingMatrixEntry_mul (fun k ↦ y1T z (k + 1))
    (fun k ↦ y1T_nonneg hz0 hz1 (k + 1)) (summable_sq_mul_y1T hz0 hz1)
    (fun k ↦ kernelM (k + 1) (j + 1)) (linearly_bounded_kernelM j) i).mul_right
    (y1T z (j + 1))
  rw [← dressingGM_eq_dressingOp _ _ _ i j (linearly_bounded_kernelM j)] at hgm
  have h2 : HasSum (fun k ↦ dressingG1T hz0 hz1 i k * (kernelMMat k j * y1T z (j + 1)))
      (dressingGM1T hz0 hz1 i j * y1T z (j + 1)) := by
    rw [dressingGM1T_def]
    exact hgm.congr_fun fun _ ↦ by rw [dressingG1T_def, kernelMMat_def, mul_assoc]
  have h12 : HasSum (fun k ↦ dressingG1T hz0 hz1 i k * oneAddMMulY z k j)
      (dressingG1T hz0 hz1 i j + dressingGM1T hz0 hz1 i j * y1T z (j + 1)) := by
    simpa only [oneAddMMulY_def, mul_add] using h1.add h2
  rw [infMatMul_def, h12.tsum_eq, dressingG1T_def, dressingGM1T_def,
    dressingMatrixEntry_add_dressingGM_mul, infDiag_def]

/-- Left-inverse relation $(1 + M\hat{y}) G = \mathrm{Id}$ for $0 \le z < 1$. -/
theorem infMatMul_oneAddMMulY_dressingG1T {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (i j : ℕ) :
    infMatMul (oneAddMMulY z) (dressingG1T hz0 hz1) i j = infDiag (fun _ ↦ 1) i j := by
  let y0 := fun k ↦ y1T z (k + 1)
  have hy0 : ∀ k, 0 ≤ y0 k := fun k ↦ y1T_nonneg hz0 hz1 (k + 1)
  have hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y0 k := summable_sq_mul_y1T hz0 hz1
  let ej : ℕ → ℝ := fun k ↦ if k = j then 1 else 0
  have hej : ∃ C, ∀ k, |ej k| ≤ C * (k + 1) :=
    ⟨1, fun k ↦ by dsimp only [ej]; split_ifs <;> simp; linarith⟩
  have hu : ∀ k, dressingG1T hz0 hz1 k j = dressingOp y0 hy0 hy_sum ej hej k :=
    fun k ↦ by rw [dressingG1T_def, dressingMatrixEntry_def]
  have h1 : HasSum (fun k ↦ infDiag (fun _ ↦ 1) i k * dressingG1T hz0 hz1 k j)
      (dressingG1T hz0 hz1 i j) := (hasSum_ite_eq i (dressingG1T hz0 hz1 i j)).congr_fun
    fun k ↦ by rw [infDiag_def]; by_cases hik : i = k <;> simp [hik, eq_comm]
  have hs2 : Summable fun k ↦ kernelMMat i k * y1T z (k + 1) * dressingG1T hz0 hz1 k j := by
    simp_rw [kernelMMat_def, hu]
    exact summable_kernelM_mul_linearly_bounded y0 hy0 hy_sum
      (dressingOp y0 hy0 hy_sum ej hej) (dressingOp_linearly_bounded y0 hy0 hy_sum ej hej) i
  have h12 : HasSum (fun k ↦ oneAddMMulY z i k * dressingG1T hz0 hz1 k j)
      (dressingG1T hz0 hz1 i j +
        ∑' k, kernelMMat i k * y1T z (k + 1) * dressingG1T hz0 hz1 k j) := by
    simpa only [oneAddMMulY_def, add_mul] using h1.add hs2.hasSum
  rw [infMatMul_def, h12.tsum_eq]; simp_rw [kernelMMat_def, hu]
  rw [dressingOp_add_kernelM_tsum y0 hy0 hy_sum ej hej i, infDiag_def]

private lemma oneAddYMulM_eq_transpose_fun (z : ℝ) :
    oneAddYMulM z = infMatTranspose (oneAddMMulY z) :=
  funext fun i ↦ funext fun j ↦ oneAddYMulM_eq_transpose z i j

/-- Right-inverse transpose relation $(1 + \hat{y}M) G^t = \mathrm{Id}$ for $0 \le z < 1$. -/
theorem infMatMul_oneAddYMulM_transpose_dressingG1T {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (i j : ℕ) :
    infMatMul (oneAddYMulM z) (infMatTranspose (dressingG1T hz0 hz1)) i j =
      infDiag (fun _ ↦ 1) i j := by
  rw [oneAddYMulM_eq_transpose_fun, infMatMul_transpose,
    infMatMul_dressingG1T_oneAddMMulY hz0 hz1 j i, infDiag_comm]

/-- Left-inverse transpose relation $G^t (1 + \hat{y}M) = \mathrm{Id}$ for $0 \le z < 1$. -/
theorem infMatMul_transpose_dressingG1T_oneAddYMulM {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (i j : ℕ) :
    infMatMul (infMatTranspose (dressingG1T hz0 hz1)) (oneAddYMulM z) i j =
      infDiag (fun _ ↦ 1) i j := by
  rw [oneAddYMulM_eq_transpose_fun, infMatMul_transpose,
    infMatMul_oneAddMMulY_dressingG1T hz0 hz1 j i, infDiag_comm]

/-- Matrix identity $GM = M G^t$ (line 1082) for $0 \le z < 1$. -/
theorem dressingGM1T_eq_kernelMMat_mul_transpose_dressingG1T {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (i j : ℕ) :
    dressingGM1T hz0 hz1 i j =
      infMatMul kernelMMat (infMatTranspose (dressingG1T hz0 hz1)) i j := by
  rw [dressingGM1T_def, dressingGM_eq_kernelM_mul_transpose, infMatMul_def, infMatMul_def]
  exact tsum_congr fun _ ↦ by
    rw [kernelMMat_def, infMatTranspose_def, infMatTranspose_def, dressingG1T_def]

/-- Matrix identity $GM = G \cdot M$ for $0 \le z < 1$. -/
theorem dressingGM1T_eq_dressingG1T_mul_kernelMMat {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (i j : ℕ) :
    dressingGM1T hz0 hz1 i j = infMatMul (dressingG1T hz0 hz1) kernelMMat i j := by
  rw [dressingGM1T_def, dressingGM_def, infMatMul_def]
  exact tsum_congr fun _ ↦ by rw [dressingG1T_def, kernelMMat_def]

private lemma kernelMInv_eq_zero_of_ge {k j : ℕ} (hk : j + 2 ≤ k) : kernelMInv k j = 0 := by
  rw [kernelMInv_def]; simp [show k ≠ j by omega, show k + 1 ≠ j by omega, show j + 1 ≠ k by omega]

private lemma sum_range_kernelMMat_kernelMInv (r j : ℕ) :
    ∑ k ∈ Finset.range (j + 2), kernelMMat r k * kernelMInv k j = infDiag (fun _ ↦ 1) r j := by
  have hk := infMatMul_kernelM_kernelMInv r j
  rw [infMatMul_def, tsum_eq_sum_range fun k h ↦ by
    rw [kernelMInv_eq_zero_of_ge h, mul_zero]] at hk
  simpa only [kernelMMat_def] using hk

/-- Identity $(1 + \hat{y}M) M^{-1} = M^{-1} + \hat{y}$ (line 1067). -/
theorem infMatMul_oneAddYMulM_kernelMInv (z : ℝ) (i j : ℕ) :
    infMatMul (oneAddYMulM z) kernelMInv i j = kernelMInv i j + yDiag1T z i j := by
  rw [infMatMul_def, tsum_eq_sum_range fun k hk ↦ by rw [kernelMInv_eq_zero_of_ge hk, mul_zero]]
  have hsplit : ∑ k ∈ Finset.range (j + 2), oneAddYMulM z i k * kernelMInv k j =
      (∑ k ∈ Finset.range (j + 2), infDiag (fun _ ↦ 1) i k * kernelMInv k j) +
        y1T z (i + 1) * ∑ k ∈ Finset.range (j + 2), kernelMMat i k * kernelMInv k j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [oneAddYMulM_def]; ring
  have h1 : ∑ k ∈ Finset.range (j + 2), infDiag (fun _ ↦ 1) i k * kernelMInv k j =
      kernelMInv i j := by
    rw [← tsum_eq_sum_range fun k hk ↦ by rw [kernelMInv_eq_zero_of_ge hk, mul_zero],
      tsum_eq_single i fun k hki ↦ by simp [infDiag_def, Ne.symm hki]]; simp [infDiag_def]
  rw [hsplit, h1, sum_range_kernelMMat_kernelMInv, yDiag1T_def, infDiag_def, infDiag_def]
  split_ifs <;> ring

private lemma oneAddYMulM_kernelMInv_eq_zero_of_ge (z : ℝ) {k j : ℕ} (hk : j + 2 ≤ k) :
    infMatMul (oneAddYMulM z) kernelMInv k j = 0 := by
  rw [infMatMul_oneAddYMulM_kernelMInv, kernelMInv_eq_zero_of_ge hk, yDiag1T_def, infDiag_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), add_zero]

/-- Right-inverse relation $(GM)\bigl((1 + \hat{y}M) M^{-1}\bigr) = \mathrm{Id}$ (`AMM`). -/
theorem infMatMul_dressingGM1T_oneAddYMulM_kernelMInv {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (i j : ℕ) :
    infMatMul (dressingGM1T hz0 hz1) (infMatMul (oneAddYMulM z) kernelMInv) i j =
      infDiag (fun _ ↦ 1) i j := by
  rw [infMatMul_def, tsum_eq_sum_range fun k hk ↦ by
    rw [oneAddYMulM_kernelMInv_eq_zero_of_ge z hk, mul_zero]]
  have hsplit : ∑ k ∈ Finset.range (j + 2),
      dressingGM1T hz0 hz1 i k * infMatMul (oneAddYMulM z) kernelMInv k j =
      (∑ k ∈ Finset.range (j + 2), dressingGM1T hz0 hz1 i k * kernelMInv k j) +
        ∑ k ∈ Finset.range (j + 2), dressingGM1T hz0 hz1 i k * yDiag1T z k j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [infMatMul_oneAddYMulM_kernelMInv, mul_add]
  have hy : ∑ k ∈ Finset.range (j + 2), dressingGM1T hz0 hz1 i k * yDiag1T z k j =
      dressingGM1T hz0 hz1 i j * y1T z (j + 1) := by
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [yDiag1T_def, infDiag_def, hkj])
      (fun hnj ↦ absurd (Finset.mem_range.2 (by omega)) hnj)]; simp [yDiag1T_def, infDiag_def]
  have hs_row : ∀ k : ℕ,
      Summable fun r ↦ dressingG1T hz0 hz1 i r * kernelMMat r k * kernelMInv k j :=
    fun k ↦ ((hasSum_dressingMatrixEntry_mul (fun r ↦ y1T z (r + 1))
      (fun r ↦ y1T_nonneg hz0 hz1 (r + 1)) (summable_sq_mul_y1T hz0 hz1)
      (fun r ↦ kernelM (r + 1) (k + 1)) (linearly_bounded_kernelM k) i).summable.mul_right
      (kernelMInv k j)).congr fun _ ↦ by rw [dressingG1T_def, kernelMMat_def]
  have hm : ∑ k ∈ Finset.range (j + 2), dressingGM1T hz0 hz1 i k * kernelMInv k j =
      dressingG1T hz0 hz1 i j := by
    rw [show ∑ k ∈ Finset.range (j + 2), dressingGM1T hz0 hz1 i k * kernelMInv k j =
        ∑ k ∈ Finset.range (j + 2), ∑' r,
          dressingG1T hz0 hz1 i r * kernelMMat r k * kernelMInv k j
        from Finset.sum_congr rfl fun _ _ ↦ by
          rw [dressingGM1T_eq_dressingG1T_mul_kernelMMat, infMatMul_def, ← tsum_mul_right],
      ← Summable.tsum_finsetSum fun k _ ↦ hs_row k]
    have hinner : (∑' r, ∑ k ∈ Finset.range (j + 2),
        dressingG1T hz0 hz1 i r * kernelMMat r k * kernelMInv k j) =
        ∑' r, dressingG1T hz0 hz1 i r * infDiag (fun _ ↦ 1) r j := tsum_congr fun r ↦ by
      rw [show (∑ k ∈ Finset.range (j + 2),
          dressingG1T hz0 hz1 i r * kernelMMat r k * kernelMInv k j) =
          dressingG1T hz0 hz1 i r * ∑ k ∈ Finset.range (j + 2), kernelMMat r k * kernelMInv k j
          from by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        sum_range_kernelMMat_kernelMInv]
    rw [hinner, tsum_eq_single j fun _ hrj ↦ by simp [infDiag_def, hrj]]; simp [infDiag_def]
  rw [hsplit, hm, hy, dressingG1T_def, dressingGM1T_def, dressingMatrixEntry_add_dressingGM_mul,
    infDiag_def]

/-- Left-inverse relation $\bigl((1 + \hat{y}M) M^{-1}\bigr) (GM) = \mathrm{Id}$ (`AMM`). -/
theorem infMatMul_oneAddYMulM_kernelMInv_dressingGM1T {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (i j : ℕ) :
    infMatMul (infMatMul (oneAddYMulM z) kernelMInv) (dressingGM1T hz0 hz1) i j =
      infDiag (fun _ ↦ 1) i j := by
  have hcongr : infMatMul (infMatMul (oneAddYMulM z) kernelMInv) (dressingGM1T hz0 hz1) i j =
      infMatMul (dressingGM1T hz0 hz1) (infMatMul (oneAddYMulM z) kernelMInv) j i := by
    rw [infMatMul_def, infMatMul_def]; refine tsum_congr fun k ↦ ?_
    rw [infMatMul_oneAddYMulM_kernelMInv, infMatMul_oneAddYMulM_kernelMInv, kernelMInv_comm i k,
      yDiag1T_def, yDiag1T_def, infDiag_comm _ i k, dressingGM1T_def, dressingGM_comm,
      ← dressingGM1T_def hz0 hz1, mul_comm]
  rw [hcongr, infMatMul_dressingGM1T_oneAddYMulM_kernelMInv hz0 hz1 j i, infDiag_comm]

/-! ### 2. Matrix Form of the Flux Jacobian -/

private lemma dressingGM1T_eq_left_fun {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    dressingGM1T hz0 hz1 = infMatMul kernelMMat (infMatTranspose (dressingG1T hz0 hz1)) :=
  funext fun i ↦ funext fun j ↦ dressingGM1T_eq_kernelMMat_mul_transpose_dressingG1T hz0 hz1 i j

private lemma dressingGM1T_eq_right_fun {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    dressingGM1T hz0 hz1 = infMatMul (dressingG1T hz0 hz1) kernelMMat :=
  funext fun i ↦ funext fun j ↦ dressingGM1T_eq_dressingG1T_mul_kernelMMat hz0 hz1 i j

private lemma infMatMul_left_dressingGM1T_fun {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (R : ℕ → ℕ → ℝ) :
    infMatMul (dressingGM1T hz0 hz1) R =
      infMatMul (infMatMul kernelMMat (infMatTranspose (dressingG1T hz0 hz1))) R := by
  rw [dressingGM1T_eq_left_fun hz0 hz1]

/-- Matrix factorization $A^{(l)} = (GM) V^{(l)}_d (1 + \hat{y}M) M^{-1}$ (`AMM`, line 1067). -/
theorem fluxJacobianMat1T_eq_gm_velDiag_inv (l : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (i j : ℕ) :
    fluxJacobianMat1T l z i j =
      infMatMul (infMatMul (dressingGM1T hz0 hz1) (velDiag1T l z))
        (infMatMul (oneAddYMulM z) kernelMInv) i j := by
  let N := max (i + 1) l; symm
  rw [infMatMul_def, tsum_eq_sum_range fun k hk ↦ by
    rw [oneAddYMulM_kernelMInv_eq_zero_of_ge z hk, mul_zero]]
  have hsim : ∑ k ∈ Finset.range (j + 2),
      infMatMul (dressingGM1T hz0 hz1) (velDiag1T l z) i k *
        infMatMul (oneAddYMulM z) kernelMInv k j =
      ∑ k ∈ Finset.range (j + 2),
        (∑ r ∈ Finset.range N, fluxJacobianMat1T l z i r * dressingGM1T hz0 hz1 r k) *
          infMatMul (oneAddYMulM z) kernelMInv k j :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [← fluxJacobianMat1T_similarity_gm l hz0 hz1 i k, infMatMul_def,
        tsum_eq_sum_range fun r hr ↦ by rw [fluxJacobianMat1T_eq_zero_of_le l z hr, zero_mul]]
  rw [hsim]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  have hinner : ∑ r ∈ Finset.range N, ∑ k ∈ Finset.range (j + 2),
      fluxJacobianMat1T l z i r * dressingGM1T hz0 hz1 r k *
        infMatMul (oneAddYMulM z) kernelMInv k j =
      ∑ r ∈ Finset.range N, fluxJacobianMat1T l z i r * infDiag (fun _ ↦ 1) r j := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hk := infMatMul_dressingGM1T_oneAddYMulM_kernelMInv hz0 hz1 r j
    rw [infMatMul_def, tsum_eq_sum_range fun k hge ↦ by
      rw [oneAddYMulM_kernelMInv_eq_zero_of_ge z hge, mul_zero]] at hk
    rw [show (∑ k ∈ Finset.range (j + 2), fluxJacobianMat1T l z i r * dressingGM1T hz0 hz1 r k *
        infMatMul (oneAddYMulM z) kernelMInv k j) = fluxJacobianMat1T l z i r *
        ∑ k ∈ Finset.range (j + 2), dressingGM1T hz0 hz1 r k *
          infMatMul (oneAddYMulM z) kernelMInv k j from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring, hk]
  rw [hinner, ← tsum_eq_sum_range fun r hr ↦ by
      rw [fluxJacobianMat1T_eq_zero_of_le l z hr, zero_mul],
    tsum_eq_single j fun _ hrj ↦ by simp [infDiag_def, hrj]]; simp [infDiag_def]

/-- Verbatim matrix form $A^{(l)} = M (1 + \hat{y}M)^{-1} V^{(l)}_d (1 + \hat{y}M) M^{-1}$
(`AMM`, line 1067). -/
theorem fluxJacobianMat1T_eq_kernelM_dressingG1T_velDiag_inv (l : ℕ) {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) (i j : ℕ) :
    fluxJacobianMat1T l z i j =
      infMatMul (infMatMul (infMatMul kernelMMat (infMatTranspose (dressingG1T hz0 hz1)))
        (velDiag1T l z)) (infMatMul (oneAddYMulM z) kernelMInv) i j := by
  rw [fluxJacobianMat1T_eq_gm_velDiag_inv l hz0 hz1 i j, dressingGM1T_eq_left_fun hz0 hz1]

/-! ### 3. Covariance, Cross-Correlation, Drude, and Generalized Correlation Matrices -/

/-- Static covariance matrix $C_{i,j}(z) = C^{1,1}_{i+1,j+1}(z)$ (`Cij`, line 1043). -/
noncomputable def covMat1T (z : ℝ) (i j : ℕ) : ℝ := genCorrTBA 1 1 (i + 1) (j + 1) z
/-- Definitional equality for `BoxBallSystem.covMat1T`. -/
lemma covMat1T_def (z : ℝ) (i j : ℕ) : covMat1T z i j = genCorrTBA 1 1 (i + 1) (j + 1) z := by rfl

/-- Cross-correlation matrix $B^{(l)}_{i,j}(z) = C^{1,l}_{i+1,j+1}(z)$ (`Bij`, line 1046). -/
noncomputable def crossMatB1T (l : ℕ) (z : ℝ) (i j : ℕ) : ℝ := genCorrTBA 1 l (i + 1) (j + 1) z
/-- Definitional equality for `BoxBallSystem.crossMatB1T`. -/
lemma crossMatB1T_def (l : ℕ) (z : ℝ) (i j : ℕ) :
    crossMatB1T l z i j = genCorrTBA 1 l (i + 1) (j + 1) z := by rfl

/-- Drude matrix $D^{(l)}_{i,j}(z) = C^{l,l}_{i+1,j+1}(z)$ (`Dij`, line 1048). -/
noncomputable def drudeMat1T (l : ℕ) (z : ℝ) (i j : ℕ) : ℝ := genCorrTBA l l (i + 1) (j + 1) z
/-- Definitional equality for `BoxBallSystem.drudeMat1T`. -/
lemma drudeMat1T_def (l : ℕ) (z : ℝ) (i j : ℕ) :
    drudeMat1T l z i j = genCorrTBA l l (i + 1) (j + 1) z := by rfl

/-- Generalized correlation matrix $C^{(l,m)}_{i,j}(z) = C^{l,m}_{i+1,j+1}(z)$ (line 1116). -/
noncomputable def genCorrMat1T (l m : ℕ) (z : ℝ) (i j : ℕ) : ℝ :=
  genCorrTBA l m (i + 1) (j + 1) z
/-- Definitional equality for `BoxBallSystem.genCorrMat1T`. -/
lemma genCorrMat1T_def (l m : ℕ) (z : ℝ) (i j : ℕ) :
    genCorrMat1T l m z i j = genCorrTBA l m (i + 1) (j + 1) z := by rfl

/-- Explicit TBA series (`Cij`, line 1043) for $C_{i+1,j+1}(z)$ when $0 \le z < 1$. -/
theorem covMat1T_eq_tsum {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (i j : ℕ) :
    covMat1T z i j = ∑' p : ℕ, rho1T z (p + 1) * sigma1T z (p + 1) *
      (rho1T z (p + 1) + sigma1T z (p + 1)) * vel1T (i + 1) z (p + 1) *
      vel1T (j + 1) z (p + 1) := by
  rw [covMat1T_def, genCorrTBA_def]; refine tsum_congr fun p ↦ ?_
  rw [corrSpeciesWeight_def, vel1T_one hz1.ne (by linarith) (Nat.succ_pos p)]; ring

/-- Explicit TBA series (`Bij`, line 1046) for $B^{(l)}_{i+1,j+1}(z)$ when $0 \le z < 1$. -/
theorem crossMatB1T_eq_tsum (l : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (i j : ℕ) :
    crossMatB1T l z i j = ∑' p : ℕ, rho1T z (p + 1) * sigma1T z (p + 1) *
      (rho1T z (p + 1) + sigma1T z (p + 1)) * vel1T l z (p + 1) *
      vel1T (i + 1) z (p + 1) * vel1T (j + 1) z (p + 1) := by
  rw [crossMatB1T_def, genCorrTBA_def]; refine tsum_congr fun p ↦ ?_
  rw [corrSpeciesWeight_def, vel1T_one hz1.ne (by linarith) (Nat.succ_pos p)]; ring

/-- Explicit TBA series (`Dij`, line 1048) for $D^{(l)}_{i+1,j+1}(z)$. -/
theorem drudeMat1T_eq_tsum (l : ℕ) (z : ℝ) (i j : ℕ) :
    drudeMat1T l z i j = ∑' p : ℕ, rho1T z (p + 1) * sigma1T z (p + 1) *
      (rho1T z (p + 1) + sigma1T z (p + 1)) * vel1T l z (p + 1) ^ 2 *
      vel1T (i + 1) z (p + 1) * vel1T (j + 1) z (p + 1) := by
  rw [drudeMat1T_def, genCorrTBA_def]; exact tsum_congr fun _ ↦ by rw [corrSpeciesWeight_def]; ring

/-- Symmetry $C_{i,j} = C_{j,i}$ of `covMat1T`. -/
theorem covMat1T_comm (z : ℝ) (i j : ℕ) : covMat1T z i j = covMat1T z j i := by
  rw [covMat1T_def, covMat1T_def, genCorrTBA_def, genCorrTBA_def]; exact tsum_congr fun _ ↦ by ring

/-- Symmetry $B^{(l)}_{i,j} = B^{(l)}_{j,i}$ of `crossMatB1T`. -/
theorem crossMatB1T_comm (l : ℕ) (z : ℝ) (i j : ℕ) : crossMatB1T l z i j = crossMatB1T l z j i := by
  rw [crossMatB1T_def, crossMatB1T_def, genCorrTBA_def, genCorrTBA_def]
  exact tsum_congr fun _ ↦ by ring

/-- Symmetry $D^{(l)}_{i,j} = D^{(l)}_{j,i}$ of `drudeMat1T`. -/
theorem drudeMat1T_comm (l : ℕ) (z : ℝ) (i j : ℕ) : drudeMat1T l z i j = drudeMat1T l z j i := by
  rw [drudeMat1T_def, drudeMat1T_def, genCorrTBA_def, genCorrTBA_def]
  exact tsum_congr fun _ ↦ by ring

/-- Matrix symmetry $C^{(l,m)}_{i,j} = C^{(l,m)}_{j,i}$. -/
theorem genCorrMat1T_transpose (l m : ℕ) (z : ℝ) (i j : ℕ) :
    genCorrMat1T l m z i j = genCorrMat1T l m z j i := by
  rw [genCorrMat1T_def, genCorrMat1T_def, genCorrTBA_def, genCorrTBA_def]
  exact tsum_congr fun _ ↦ by ring

/-- Capacity symmetry $C^{(l,m)} = C^{(m,l)}$ (line 1116). -/
theorem genCorrMat1T_comm (l m : ℕ) (z : ℝ) (i j : ℕ) :
    genCorrMat1T l m z i j = genCorrMat1T m l z i j := by
  rw [genCorrMat1T_def, genCorrMat1T_def, genCorrTBA_def, genCorrTBA_def]
  exact tsum_congr fun _ ↦ by ring

/-- Specialization $C = C^{(1,1)}$ (line 1118). -/
theorem covMat1T_eq_genCorrMat1T (z : ℝ) (i j : ℕ) : covMat1T z i j = genCorrMat1T 1 1 z i j := by
  rw [covMat1T_def, genCorrMat1T_def]
/-- Specialization $B^{(l)} = C^{(1,l)}$ (line 1118). -/
theorem crossMatB1T_eq_genCorrMat1T_right (l : ℕ) (z : ℝ) (i j : ℕ) :
    crossMatB1T l z i j = genCorrMat1T 1 l z i j := by rw [crossMatB1T_def, genCorrMat1T_def]
/-- Specialization $B^{(l)} = C^{(l,1)}$ (line 1118). -/
theorem crossMatB1T_eq_genCorrMat1T_left (l : ℕ) (z : ℝ) (i j : ℕ) :
    crossMatB1T l z i j = genCorrMat1T l 1 z i j :=
  (crossMatB1T_eq_genCorrMat1T_right l z i j).trans (genCorrMat1T_comm 1 l z i j)
/-- Specialization $D^{(l)} = C^{(l,l)}$ (line 1119). -/
theorem drudeMat1T_eq_genCorrMat1T (l : ℕ) (z : ℝ) (i j : ℕ) :
    drudeMat1T l z i j = genCorrMat1T l l z i j := by rw [drudeMat1T_def, genCorrMat1T_def]

/-! ### 4. Weighted Velocity Covariance and Hydrodynamic Matrix Identities -/

/-- Weighted velocity covariance $\tilde{C}_{i,j} = \sum_{p=1}^\infty w_p v^{(i+1)}_p v^{(j+1)}_p$
(line 1062). -/
noncomputable def weightedVelCov (w : ℕ → ℝ) (z : ℝ) (i j : ℕ) : ℝ :=
  ∑' p : ℕ, w p * vel1T (i + 1) z (p + 1) * vel1T (j + 1) z (p + 1)
/-- Definitional equality for `BoxBallSystem.weightedVelCov`. -/
lemma weightedVelCov_def (w : ℕ → ℝ) (z : ℝ) (i j : ℕ) :
    weightedVelCov w z i j =
      ∑' p : ℕ, w p * vel1T (i + 1) z (p + 1) * vel1T (j + 1) z (p + 1) := by rfl

/-- Symmetry $\tilde{C}_{i,j} = \tilde{C}_{j,i}$ of `weightedVelCov`. -/
theorem weightedVelCov_comm (w : ℕ → ℝ) (z : ℝ) (i j : ℕ) :
    weightedVelCov w z i j = weightedVelCov w z j i := by
  rw [weightedVelCov_def, weightedVelCov_def]; exact tsum_congr fun _ ↦ by ring

/-- Left multiplication $(A^{(l)} \tilde{C})_{i,j} =
\sum_{p=1}^\infty w_p v^{(l)}_p v^{(i+1)}_p v^{(j+1)}_p$ (lines 1061--1063). -/
theorem infMatMul_fluxJacobianMat1T_weightedVelCov (l : ℕ) (w : ℕ → ℝ) (hw : Summable w)
    {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (i j : ℕ) :
    infMatMul (fluxJacobianMat1T l z) (weightedVelCov w z) i j =
      ∑' p : ℕ, w p * vel1T l z (p + 1) * vel1T (i + 1) z (p + 1) * vel1T (j + 1) z (p + 1) := by
  let N := max (i + 1) l
  rw [infMatMul_def, tsum_eq_sum_range fun k hk ↦ by
    rw [fluxJacobianMat1T_eq_zero_of_le l z hk, zero_mul]]
  have hcongr : ∑ k ∈ Finset.range N, fluxJacobianMat1T l z i k * weightedVelCov w z k j =
      ∑ k ∈ Finset.range N, ∑' p : ℕ,
        fluxJacobianMat1T l z i k * (w p * vel1T (k + 1) z (p + 1) * vel1T (j + 1) z (p + 1)) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [weightedVelCov_def, ← tsum_mul_left]
  rw [hcongr, ← Summable.tsum_finsetSum fun k _ ↦
    (summable_weighted_vel_prod w hw hz0 hz1 (k + 1) (j + 1)).mul_left (fluxJacobianMat1T l z i k)]
  refine tsum_congr fun p ↦ ?_
  have hfv := fluxJacobian1T_mul_vel1T l (i + 1) (p + 1) hz0 hz1
  rw [tsum_eq_sum_range fun k hk ↦ by
    rw [← fluxJacobianMat1T_def, fluxJacobianMat1T_eq_zero_of_le l z hk, zero_mul]] at hfv
  simp_rw [← fluxJacobianMat1T_def] at hfv
  rw [show (∑ k ∈ Finset.range N,
      fluxJacobianMat1T l z i k * (w p * vel1T (k + 1) z (p + 1) * vel1T (j + 1) z (p + 1))) =
      w p * (∑ k ∈ Finset.range N, fluxJacobianMat1T l z i k * vel1T (k + 1) z (p + 1)) *
        vel1T (j + 1) z (p + 1) from by
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hfv]; ring

/-- Matrix identity $A^{(l)} \tilde{C} = \tilde{C} (A^{(l)})^t$ (lines 1061--1063). -/
theorem infMatMul_fluxJacobianMat1T_weightedVelCov_eq_mul_transpose (l : ℕ) (w : ℕ → ℝ)
    (hw : Summable w) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (i j : ℕ) :
    infMatMul (fluxJacobianMat1T l z) (weightedVelCov w z) i j =
      infMatMul (weightedVelCov w z) (infMatTranspose (fluxJacobianMat1T l z)) i j := by
  have hswap : infMatMul (weightedVelCov w z) (infMatTranspose (fluxJacobianMat1T l z)) i j =
      infMatMul (fluxJacobianMat1T l z) (weightedVelCov w z) j i := by
    rw [infMatMul_def, infMatMul_def]
    exact tsum_congr fun _ ↦ by rw [infMatTranspose_def, weightedVelCov_comm, mul_comm]
  rw [hswap, infMatMul_fluxJacobianMat1T_weightedVelCov l w hw hz0 hz1 i j,
    infMatMul_fluxJacobianMat1T_weightedVelCov l w hw hz0 hz1 j i]
  exact tsum_congr fun _ ↦ by ring

private lemma covMat1T_eq_weightedVelCov_fun {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    covMat1T z = weightedVelCov (fun p ↦ corrSpeciesWeight z (p + 1)) z :=
  funext fun _ ↦ funext fun _ ↦ by
    rw [covMat1T_def, genCorrTBA_def, weightedVelCov_def]
    exact tsum_congr fun p ↦ by rw [vel1T_one hz1.ne (by linarith) (Nat.succ_pos p)]; ring

private lemma crossMatB1T_eq_weightedVelCov_fun (l : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    crossMatB1T l z =
      weightedVelCov (fun p ↦ corrSpeciesWeight z (p + 1) * vel1T l z (p + 1)) z :=
  funext fun _ ↦ funext fun _ ↦ by
    rw [crossMatB1T_def, genCorrTBA_def, weightedVelCov_def]
    exact tsum_congr fun p ↦ by rw [vel1T_one hz1.ne (by linarith) (Nat.succ_pos p)]; ring

private lemma summable_corrSpeciesWeight_mul_vel1T (l : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Summable fun p : ℕ ↦ corrSpeciesWeight z (p + 1) * vel1T l z (p + 1) :=
  .of_norm_bounded ((summable_corrSpeciesWeight hz0 hz1).mul_right (vel1T l z l)) fun p ↦ by
    have hw0 := corrSpeciesWeight_nonneg hz0 hz1 (p + 1)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0, abs_of_nonneg (vel1T_nonneg hz0 hz1 l _)]
    exact mul_le_mul_of_nonneg_left (vel1T_le_self hz0 hz1 l (p + 1)) hw0

/-- Hydrodynamic covariance symmetry $A^{(l)} C = C (A^{(l)})^t$ (`ABCD`, line 1057). -/
theorem fluxJacobianMat1T_mul_covMat1T_eq_mul_transpose (l : ℕ) {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) (i j : ℕ) :
    infMatMul (fluxJacobianMat1T l z) (covMat1T z) i j =
      infMatMul (covMat1T z) (infMatTranspose (fluxJacobianMat1T l z)) i j := by
  rw [covMat1T_eq_weightedVelCov_fun hz0 hz1]
  exact infMatMul_fluxJacobianMat1T_weightedVelCov_eq_mul_transpose l _
    (summable_corrSpeciesWeight hz0 hz1) hz0 hz1 i j

/-- Matrix identity $B^{(l)} = A^{(l)} C$ (`ABCD`, line 1057) for $0 \le z < 1$. -/
theorem crossMatB1T_eq_fluxJacobianMat1T_mul_covMat1T (l : ℕ) {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) (i j : ℕ) :
    crossMatB1T l z i j = infMatMul (fluxJacobianMat1T l z) (covMat1T z) i j := by
  rw [covMat1T_eq_weightedVelCov_fun hz0 hz1,
    infMatMul_fluxJacobianMat1T_weightedVelCov l _ (summable_corrSpeciesWeight hz0 hz1) hz0 hz1 i j,
    crossMatB1T_def, genCorrTBA_def]
  exact tsum_congr fun p ↦ by rw [vel1T_one hz1.ne (by linarith) (Nat.succ_pos p)]; ring

/-- Matrix identity $C^{(l,m)} = A^{(l)} C (A^{(m)})^t$ (line 1116) for $0 \le z < 1$. -/
theorem genCorrMat1T_eq_fluxJacobianMat1T_mul_covMat1T_mul_transpose (l m : ℕ) {z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z < 1) (i j : ℕ) :
    genCorrMat1T l m z i j =
      infMatMul (infMatMul (fluxJacobianMat1T l z) (covMat1T z))
        (infMatTranspose (fluxJacobianMat1T m z)) i j := by
  have hB : infMatMul (fluxJacobianMat1T l z) (covMat1T z) = crossMatB1T l z :=
    funext fun a ↦ funext fun b ↦ (crossMatB1T_eq_fluxJacobianMat1T_mul_covMat1T l hz0 hz1 a b).symm
  rw [hB, crossMatB1T_eq_weightedVelCov_fun l hz0 hz1,
    ← infMatMul_fluxJacobianMat1T_weightedVelCov_eq_mul_transpose m _
      (summable_corrSpeciesWeight_mul_vel1T l hz0 hz1) hz0 hz1 i j,
    infMatMul_fluxJacobianMat1T_weightedVelCov m _
      (summable_corrSpeciesWeight_mul_vel1T l hz0 hz1) hz0 hz1 i j,
    genCorrMat1T_def, genCorrTBA_def]
  exact tsum_congr fun _ ↦ by ring

/-- Matrix identity $D^{(l)} = (A^{(l)})^2 C$ (`ABCD`, line 1057) for $0 \le z < 1$. -/
theorem drudeMat1T_eq_sq_fluxJacobianMat1T_mul_covMat1T (l : ℕ) {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) (i j : ℕ) :
    drudeMat1T l z i j =
      infMatMul (infMatMul (fluxJacobianMat1T l z) (fluxJacobianMat1T l z)) (covMat1T z) i j := by
  let N := max (i + 1) l
  have hrow_sub : ∀ r ∈ Finset.range N, ∀ k, N ≤ k → fluxJacobianMat1T l z r k = 0 :=
    fun r hr k hk ↦ by
      have hrN : r < max (i + 1) l := Finset.mem_range.1 hr
      exact fluxJacobianMat1T_eq_zero_of_le l z (by omega)
  have hprod0 : ∀ k, N ≤ k →
      infMatMul (fluxJacobianMat1T l z) (fluxJacobianMat1T l z) i k = 0 := fun k hk ↦ by
    rw [infMatMul_def, tsum_eq_sum_range fun r hr ↦ by
      rw [fluxJacobianMat1T_eq_zero_of_le l z hr, zero_mul]]
    exact Finset.sum_eq_zero fun r hr ↦ by rw [hrow_sub r hr k hk, mul_zero]
  have hassoc : infMatMul (infMatMul (fluxJacobianMat1T l z) (fluxJacobianMat1T l z))
      (covMat1T z) i j =
      infMatMul (fluxJacobianMat1T l z) (infMatMul (fluxJacobianMat1T l z) (covMat1T z)) i j := by
    rw [infMatMul_def, tsum_eq_sum_range fun k hk ↦ by rw [hprod0 k hk, zero_mul]]
    have hexp : ∑ k ∈ Finset.range N,
        infMatMul (fluxJacobianMat1T l z) (fluxJacobianMat1T l z) i k * covMat1T z k j =
        ∑ k ∈ Finset.range N, ∑ r ∈ Finset.range N,
          fluxJacobianMat1T l z i r * (fluxJacobianMat1T l z r k * covMat1T z k j) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [infMatMul_def, tsum_eq_sum_range fun r hr ↦ by
          rw [fluxJacobianMat1T_eq_zero_of_le l z hr, zero_mul], Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    rw [hexp, Finset.sum_comm]; symm
    rw [infMatMul_def, tsum_eq_sum_range fun r hr ↦ by
      rw [fluxJacobianMat1T_eq_zero_of_le l z hr, zero_mul]]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [← Finset.mul_sum]; congr 1
    rw [infMatMul_def, tsum_eq_sum_range fun k hk ↦ by rw [hrow_sub r hr k hk, zero_mul]]
  have hB : infMatMul (fluxJacobianMat1T l z) (covMat1T z) = crossMatB1T l z :=
    funext fun a ↦ funext fun b ↦ (crossMatB1T_eq_fluxJacobianMat1T_mul_covMat1T l hz0 hz1 a b).symm
  rw [hassoc, hB, crossMatB1T_eq_weightedVelCov_fun l hz0 hz1,
    infMatMul_fluxJacobianMat1T_weightedVelCov l _
      (summable_corrSpeciesWeight_mul_vel1T l hz0 hz1) hz0 hz1 i j, drudeMat1T_def, genCorrTBA_def]
  exact tsum_congr fun _ ↦ by ring

/-- Matrix identity $D^{(l)} = A^{(l)} C (A^{(l)})^t$ (`ABCD`, line 1058) for $0 \le z < 1$. -/
theorem drudeMat1T_eq_fluxJacobianMat1T_mul_covMat1T_mul_transpose (l : ℕ) {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) (i j : ℕ) :
    drudeMat1T l z i j =
      infMatMul (infMatMul (fluxJacobianMat1T l z) (covMat1T z))
        (infMatTranspose (fluxJacobianMat1T l z)) i j :=
  genCorrMat1T_eq_fluxJacobianMat1T_mul_covMat1T_mul_transpose l l hz0 hz1 i j

/-! ### 5. Dressing Factorizations `Cus`, `Bus`, and `Dus` -/

private lemma infMatMul_velDiag1T_left (l : ℕ) (z : ℝ) (Q : ℕ → ℕ → ℝ) (i j : ℕ) :
    infMatMul (velDiag1T l z) Q i j = vel1T l z (i + 1) * Q i j :=
  infMatMul_infDiag_congr_left _ Q _ (fun a b ↦ velDiag1T_def l z a b) i j

private lemma infMatMul_rhoDiag1T_left (z : ℝ) (Q : ℕ → ℕ → ℝ) (i j : ℕ) :
    infMatMul (rhoDiag1T z) Q i j = rho1T z (i + 1) * Q i j :=
  infMatMul_infDiag_congr_left _ Q _ (fun a b ↦ rhoDiag1T_def z a b) i j

private lemma infMatMul_gFactorDiag1T_left (z : ℝ) (Q : ℕ → ℕ → ℝ) (i j : ℕ) :
    infMatMul (gFactorDiag1T z) Q i j = (1 + y1T z (i + 1)) * Q i j :=
  infMatMul_infDiag_congr_left _ Q _ (fun a b ↦ gFactorDiag1T_def z a b) i j

private lemma infMatMul_velDiag1T_mul_left (l m : ℕ) (z : ℝ) (Q : ℕ → ℕ → ℝ) (i j : ℕ) :
    infMatMul (infMatMul (velDiag1T l z) (velDiag1T m z)) Q i j =
      vel1T l z (i + 1) * vel1T m z (i + 1) * Q i j :=
  infMatMul_infDiag_congr_left _ Q (fun k ↦ vel1T l z (k + 1) * vel1T m z (k + 1))
    (fun a b ↦ by
      rw [infMatMul_velDiag1T_left, velDiag1T_def, infDiag_def, infDiag_def]
      split_ifs <;> simp) i j

/-- Covariance sum in $\rho_p(1 + y_p)(\sigma_p v^{(i)}_p)(\sigma_p v^{(j)}_p)$ form (line 1078). -/
theorem covMat1T_eq_tsum_sigma_vel {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (i j : ℕ) :
    covMat1T z i j = ∑' p : ℕ, rho1T z (p + 1) * (1 + y1T z (p + 1)) *
      (sigma1T z (p + 1) * vel1T (i + 1) z (p + 1)) *
      (sigma1T z (p + 1) * vel1T (j + 1) z (p + 1)) := by
  rw [covMat1T_eq_tsum hz0 hz1 i j]; refine tsum_congr fun p ↦ ?_
  have hs := (sigma1T_pos hz0 hz1 (p + 1)).ne'; rw [y1T_def]; field_simp; ring

/-- Covariance sum $C_{i,j} = \frac{1}{4}\sum_p (GM)_{p,i}\rho_p(1+y_p)(GM)_{p,j}$ (line 1079). -/
theorem covMat1T_eq_tsum_dressingGM1T {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (i j : ℕ) :
    covMat1T z i j = (1 / 4 : ℝ) * ∑' p : ℕ,
      dressingGM1T hz0 hz1 p i * (rho1T z (p + 1) * (1 + y1T z (p + 1))) *
        dressingGM1T hz0 hz1 p j := by
  rw [covMat1T_eq_tsum_sigma_vel hz0 hz1 i j, ← tsum_mul_left]
  exact tsum_congr fun p ↦ by rw [dressingGM1T_eq hz0 hz1 p i, dressingGM1T_eq hz0 hz1 p j]; ring

/-- Dressing factorization
$C^{(l,m)} = \frac{1}{4} (GM) V^{(l)}_d V^{(m)}_d \hat{\rho} \hat{g} (GM)$. -/
theorem genCorrMat1T_eq_gm_dressing (l m : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (i j : ℕ) :
    genCorrMat1T l m z i j = (1 / 4 : ℝ) * infMatMul (dressingGM1T hz0 hz1)
      (infMatMul (infMatMul (velDiag1T l z) (velDiag1T m z))
        (infMatMul (rhoDiag1T z) (infMatMul (gFactorDiag1T z) (dressingGM1T hz0 hz1)))) i j := by
  rw [genCorrMat1T_def, genCorrTBA_def, infMatMul_def, ← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  rw [infMatMul_velDiag1T_mul_left, infMatMul_rhoDiag1T_left, infMatMul_gFactorDiag1T_left,
    dressingGM1T_def, dressingGM_comm, ← dressingGM1T_def hz0 hz1, dressingGM1T_eq hz0 hz1 p i,
    dressingGM1T_eq hz0 hz1 p j, corrSpeciesWeight_def, y1T_def]
  have hs := (sigma1T_pos hz0 hz1 (p + 1)).ne'; field_simp; ring

/-- Dressing factorization $C = \frac{1}{4} (GM) \hat{\rho} \hat{g} (GM)$ (line 1082). -/
theorem covMat1T_eq_gm_dressing {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (i j : ℕ) :
    covMat1T z i j = (1 / 4 : ℝ) * infMatMul (dressingGM1T hz0 hz1)
      (infMatMul (rhoDiag1T z) (infMatMul (gFactorDiag1T z) (dressingGM1T hz0 hz1))) i j := by
  rw [covMat1T_eq_tsum_dressingGM1T hz0 hz1 i j]; congr 1; rw [infMatMul_def]
  exact tsum_congr fun _ ↦ by
    rw [infMatMul_rhoDiag1T_left, infMatMul_gFactorDiag1T_left, dressingGM1T_def, dressingGM_comm,
      ← dressingGM1T_def hz0 hz1]; ring

/-- Dressing factorization $B^{(l)} = \frac{1}{4} (GM) V^{(l)}_d \hat{\rho} \hat{g} (GM)$. -/
theorem crossMatB1T_eq_gm_dressing (l : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (i j : ℕ) :
    crossMatB1T l z i j = (1 / 4 : ℝ) * infMatMul (dressingGM1T hz0 hz1)
      (infMatMul (velDiag1T l z)
        (infMatMul (rhoDiag1T z) (infMatMul (gFactorDiag1T z) (dressingGM1T hz0 hz1)))) i j := by
  rw [crossMatB1T_eq_genCorrMat1T_right, genCorrMat1T_eq_gm_dressing 1 l hz0 hz1 i j]
  congr 1; rw [infMatMul_def, infMatMul_def]
  exact tsum_congr fun p ↦ by
    rw [infMatMul_velDiag1T_mul_left, infMatMul_velDiag1T_left,
      vel1T_one hz1.ne (by linarith) (Nat.succ_pos p), one_mul]

/-- Dressing factorization $D^{(l)} = \frac{1}{4} (GM) (V^{(l)}_d)^2 \hat{\rho} \hat{g} (GM)$. -/
theorem drudeMat1T_eq_gm_dressing (l : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (i j : ℕ) :
    drudeMat1T l z i j = (1 / 4 : ℝ) * infMatMul (dressingGM1T hz0 hz1)
      (infMatMul (infMatMul (velDiag1T l z) (velDiag1T l z))
        (infMatMul (rhoDiag1T z) (infMatMul (gFactorDiag1T z) (dressingGM1T hz0 hz1)))) i j :=
  genCorrMat1T_eq_gm_dressing l l hz0 hz1 i j

/-- Dressing factorization $C = \frac{1}{4} M G^t \hat{\rho} \hat{g} G M$ (`Cus`, line 1085). -/
theorem covMat1T_eq_cus {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (i j : ℕ) :
    covMat1T z i j = (1 / 4 : ℝ) *
      infMatMul (infMatMul kernelMMat (infMatTranspose (dressingG1T hz0 hz1)))
        (infMatMul (rhoDiag1T z)
          (infMatMul (gFactorDiag1T z) (infMatMul (dressingG1T hz0 hz1) kernelMMat))) i j := by
  rw [covMat1T_eq_gm_dressing hz0 hz1 i j, infMatMul_left_dressingGM1T_fun hz0 hz1,
    dressingGM1T_eq_right_fun hz0 hz1]

/-- Dressing factorization $B^{(l)} = \frac{1}{4} M G^t V^{(l)}_d \hat{\rho} \hat{g} G M$
(`Bus`, line 1088). -/
theorem crossMatB1T_eq_bus (l : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (i j : ℕ) :
    crossMatB1T l z i j = (1 / 4 : ℝ) *
      infMatMul (infMatMul kernelMMat (infMatTranspose (dressingG1T hz0 hz1)))
        (infMatMul (velDiag1T l z)
          (infMatMul (rhoDiag1T z)
            (infMatMul (gFactorDiag1T z) (infMatMul (dressingG1T hz0 hz1) kernelMMat)))) i j := by
  rw [crossMatB1T_eq_gm_dressing l hz0 hz1 i j, infMatMul_left_dressingGM1T_fun hz0 hz1,
    dressingGM1T_eq_right_fun hz0 hz1]

/-- Dressing factorization $D^{(l)} = \frac{1}{4} M G^t (V^{(l)}_d)^2 \hat{\rho} \hat{g} G M$
(`Dus`, line 1091). -/
theorem drudeMat1T_eq_dus (l : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (i j : ℕ) :
    drudeMat1T l z i j = (1 / 4 : ℝ) *
      infMatMul (infMatMul kernelMMat (infMatTranspose (dressingG1T hz0 hz1)))
        (infMatMul (infMatMul (velDiag1T l z) (velDiag1T l z))
          (infMatMul (rhoDiag1T z)
            (infMatMul (gFactorDiag1T z) (infMatMul (dressingG1T hz0 hz1) kernelMMat)))) i j := by
  rw [drudeMat1T_eq_gm_dressing l hz0 hz1 i j, infMatMul_left_dressingGM1T_fun hz0 hz1,
    dressingGM1T_eq_right_fun hz0 hz1]

/-- Dressing factorization
$C^{(l,m)} = \frac{1}{4} M G^t V^{(l)}_d V^{(m)}_d \hat{\rho} \hat{g} G M$ (lines 1085--1116). -/
theorem genCorrMat1T_eq_dressing (l m : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (i j : ℕ) :
    genCorrMat1T l m z i j = (1 / 4 : ℝ) *
      infMatMul (infMatMul kernelMMat (infMatTranspose (dressingG1T hz0 hz1)))
        (infMatMul (infMatMul (velDiag1T l z) (velDiag1T m z))
          (infMatMul (rhoDiag1T z)
            (infMatMul (gFactorDiag1T z) (infMatMul (dressingG1T hz0 hz1) kernelMMat)))) i j := by
  rw [genCorrMat1T_eq_gm_dressing l m hz0 hz1 i j, infMatMul_left_dressingGM1T_fun hz0 hz1,
    dressingGM1T_eq_right_fun hz0 hz1]

end BoxBallSystem

end Papers.arxiv_2201_13126
