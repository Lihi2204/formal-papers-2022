module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongping Li, Xiuying Zhang, Hongjiong Tian,
   "A low-rank algorithm for solving Lyapunov operator $\varphi$-functions within the
   matrix-valued exponential integrators", arXiv:2212.02408, https://arxiv.org/abs/2212.02408.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02408.BackwardErrorBounds
public import PaperLib.Probability.Queueing.HypoexponentialRate
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import PaperLib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.WellFounded

/-!
# Parameter Selection and Norm Power Bounds for Lyapunov Operators

This module formalizes the second half of Section 2.2 of `arXiv:2212.02408`:

1. **Spectral-radius bound and Rota–Strang adapted operator norm (`\label{2.20}`)**:
   the spectral radius bound $\rho(\mathcal{L}_A) \le 2\rho(A)$ (`gelfandRadius_lyapunovCLM_le`)
   and the explicit consistent adapted norm $\|\cdot\|_\epsilon$ (`adaptedVecNorm`,
   `adaptedOpNorm`) satisfying $\|\mathcal{L}_A^k\|_\epsilon^{1/k} \le 2\rho(A) + \epsilon$
   (`adaptedOpNorm_lyapunovCLM_pow_rpow_inv_le`).
2. **Al-Mohy–Higham norm power bound (`\label{2.23}`)**:
   the Frobenius-coin representation $k = a p + b (p + 1)$ for $k \ge p(p - 1)$
   (`exists_nat_mul_add_mul_succ_of_mul_pred_le`) and the bound
   $\|L^k\|^{1/k} \le \max(\|L^p\|^{1/p}, \|L^{p+1}\|^{1/(p+1)})$
   (`norm_pow_rpow_inv_le_max_two`).
3. **Lyapunov power norm bounds (`\label{2.28}` and `\label{2.29}`)**:
   submultiplicativity $\|B X C^T\|_F \le \|B\|_F \|X\|_F \|C\|_F$ (`frobenius_mul_three_le`),
   the Frobenius operator norm bound `opNorm_lyapunovCLM_pow_rpow_inv_le`, and the induced
   $\ell^1$ operator norm bound `l1OpNorm_lyapunovKroneckerMatrix_pow_rpow_inv_le` for the
   Kronecker-sum matrix representation `lyapunovKroneckerMatrix A = A ⊕ A`.
4. **Table 1 (`\label{tab2.1}`) and Algorithm 2 (`\label{alg2.2}`, `select_m_s`)**:
   the threshold lookup table `table1Theta` for $\mathrm{Tol} = 2^{-53}$, the bounding
   sequences `alg2Dp` and `alg2Alpha`, the scaling parameter `alg2Scaling` (`\label{2.26}`),
   and the cost-minimizing parameter selection procedure `selectMS` (`\label{2.27}`,
   `\label{alg2.2}`) satisfying condition `\label{2.18}` (`selectMS_bound_holds`).

## Source correspondence

- `arXiv:2212.02408v2`, Section 2.2 (`\label{sec:2.2}`): Table 1 (`\label{tab2.1}`),
  Equations `\label{2.20}`, `\label{2.23}`, `\label{2.28}`, `\label{2.29}`, `\label{2.26}`,
  `\label{2.27}`, and `select_m_s` (`\label{alg2.2}`).
-/

public section

namespace Papers.arxiv_2212_02408

open scoped Matrix Kronecker

section SpectralRadiusAndAdaptedNorm

private lemma gelfandRadius_linfty_eq_realSpectralRadius {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    let _ : NormedRing (Matrix n n ℝ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.linftyOpNormedAlgebra
    gelfandRadius A = A.realSpectralRadius := by
  let _ : NormedRing (Matrix n n ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.linftyOpNormedAlgebra
  exact tendsto_nhds_unique (tendsto_gelfandRadius A)
    ((Matrix.tendsto_linftyOpNorm_pow_one_div_realSpectralRadius A).congr fun k ↦ by
      rw [one_div]; rfl)

private lemma norm_matrixEuclideanEquiv_le_card_mul_linftyOpNorm {n : Type*} [Fintype n]
    (M : Matrix n n ℝ) :
    ‖matrixEuclideanEquiv n M‖ ≤ (Fintype.card n : ℝ) * M.linftyOpNorm := by
  have hsq : ‖matrixEuclideanEquiv n M‖ ^ 2 ≤ ((Fintype.card n : ℝ) * M.linftyOpNorm) ^ 2 := by
    rw [matrixEuclideanEquiv_apply, PiLp.norm_sq_eq_of_L2]
    calc
      ∑ ij : n × n, ‖M.vec ij‖ ^ 2 ≤ ∑ _ij : n × n, M.linftyOpNorm ^ 2 := by
        refine Finset.sum_le_sum fun ij _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
        have habs : |M.vec ij| ≤ M.linftyOpNorm := by
          have h1 : |M ij.2 ij.1| ≤ @Norm.norm _ Matrix.linftyOpNormedAddCommGroup.toNorm M := by
            simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_linfty_opNorm M ij.2 ij.1
          exact h1
        exact sq_le_sq.mpr (by rwa [abs_of_nonneg M.linftyOpNorm_nonneg])
      _ = ((Fintype.card n : ℝ) * M.linftyOpNorm) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]; ring
  nlinarith [norm_nonneg (matrixEuclideanEquiv n M),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card n)) M.linftyOpNorm_nonneg]

/-- The Euclidean-Frobenius norm of `matrixEuclideanEquiv n M` equals Mathlib's matrix
Frobenius norm. -/
theorem norm_matrixEuclideanEquiv_eq_frobenius {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    ‖matrixEuclideanEquiv n M‖ =
      @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm M := by
  let _ : SeminormedAddCommGroup (Matrix n n ℝ) := Matrix.frobeniusSeminormedAddCommGroup
  rw [matrixEuclideanEquiv_apply, PiLp.norm_eq_of_L2, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  congr 1; simp_rw [Real.rpow_two, Matrix.vec, Fintype.sum_prod_type]; exact Finset.sum_comm

/-- Submultiplicativity of the Frobenius norm for the triple product $B X C^T$. -/
theorem frobenius_mul_three_le {n : Type*} [Fintype n] (B X C : Matrix n n ℝ) :
    ‖matrixEuclideanEquiv n (B * X * Cᵀ)‖ ≤
      ‖matrixEuclideanEquiv n B‖ * ‖matrixEuclideanEquiv n X‖ * ‖matrixEuclideanEquiv n C‖ := by
  let _ : SeminormedAddCommGroup (Matrix n n ℝ) := Matrix.frobeniusSeminormedAddCommGroup
  simp_rw [norm_matrixEuclideanEquiv_eq_frobenius]
  calc
    ‖B * X * Cᵀ‖ ≤ ‖B * X‖ * ‖Cᵀ‖ := Matrix.frobenius_norm_mul (B * X) Cᵀ
    _ ≤ (‖B‖ * ‖X‖) * ‖Cᵀ‖ :=
      mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul B X) (norm_nonneg _)
    _ = ‖B‖ * ‖X‖ * ‖C‖ := by rw [Matrix.frobenius_norm_transpose]

/-- Spectral radius bound $\rho(\mathcal{L}_A) \le 2\rho(A)$ for the Lyapunov operator. -/
theorem gelfandRadius_lyapunovCLM_le {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    gelfandRadius (lyapunovCLM A) ≤ 2 * Matrix.realSpectralRadius A := by
  classical
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set r : ℝ := A.realSpectralRadius + δ / 2
  have hr_gt : A.realSpectralRadius < r := by dsimp [r]; linarith
  have hr_pos : 0 < r := lt_of_le_of_lt A.realSpectralRadius_nonneg hr_gt
  let _ : NormedRing (Matrix n n ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.linftyOpNormedAlgebra
  have hrad : gelfandRadius A < r := by rw [gelfandRadius_linfty_eq_realSpectralRadius]; exact hr_gt
  obtain ⟨C, hC_pos, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt A hrad
  have hC' (j : ℕ) : (A ^ j).linftyOpNorm ≤ C * r ^ j := hC j
  set K : ℝ := ((Fintype.card n : ℝ) * C) ^ 2
  have hpow_le : ∀ p : ℕ, ‖lyapunovCLM A ^ p‖ ≤ K * (2 * r) ^ p := fun p ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    set X : Matrix n n ℝ := (matrixEuclideanEquiv n).symm x
    have hXx : matrixEuclideanEquiv n X = x := (matrixEuclideanEquiv n).apply_symm_apply x
    rw [← hXx, lyapunovCLM_pow_apply_equiv]
    calc
      ‖matrixEuclideanEquiv n
          (∑ j ∈ Finset.range (p + 1), (p.choose j : ℝ) • (A ^ j * X * (A ^ (p - j))ᵀ))‖
        = ‖∑ j ∈ Finset.range (p + 1),
            (p.choose j : ℝ) • matrixEuclideanEquiv n (A ^ j * X * (A ^ (p - j))ᵀ)‖ := by
          simp only [map_sum, map_smul]
      _ ≤ ∑ j ∈ Finset.range (p + 1),
            (p.choose j : ℝ) * ‖matrixEuclideanEquiv n (A ^ j * X * (A ^ (p - j))ᵀ)‖ := by
          refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      _ ≤ ∑ j ∈ Finset.range (p + 1),
            (p.choose j : ℝ) *
              (((Fintype.card n : ℝ) * (C * r ^ j)) * ‖matrixEuclideanEquiv n X‖ *
                ((Fintype.card n : ℝ) * (C * r ^ (p - j)))) := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have h1 := (norm_matrixEuclideanEquiv_le_card_mul_linftyOpNorm (A ^ j)).trans
            (mul_le_mul_of_nonneg_left (hC' j) (Nat.cast_nonneg _))
          have h2 := (norm_matrixEuclideanEquiv_le_card_mul_linftyOpNorm (A ^ (p - j))).trans
            (mul_le_mul_of_nonneg_left (hC' (p - j)) (Nat.cast_nonneg _))
          exact (frobenius_mul_three_le _ _ _).trans
            (mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h2
              (norm_nonneg _) (by positivity))
      _ = K * (2 * r) ^ p * ‖matrixEuclideanEquiv n X‖ := by
          have hsum :
              (∑ j ∈ Finset.range (p + 1),
                (p.choose j : ℝ) *
                  (((Fintype.card n : ℝ) * (C * r ^ j)) * ‖matrixEuclideanEquiv n X‖ *
                    ((Fintype.card n : ℝ) * (C * r ^ (p - j))))) =
                K * (∑ j ∈ Finset.range (p + 1), r ^ j * r ^ (p - j) * (p.choose j : ℝ)) *
                  ‖matrixEuclideanEquiv n X‖ := by
            dsimp [K]; rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hsum, ← add_pow r r p, two_mul]
  have hgelf := gelfandRadius_le_of_bound (C := K) (by positivity) hpow_le
  have h2r : 2 * r = 2 * A.realSpectralRadius + δ := by dsimp [r]; ring
  linarith

private lemma exists_pow_norm_le_of_gelfandRadius_lt {n : Type*} [Fintype n]
    (T : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ‖T ^ K‖ ≤ (gelfandRadius T + ε / 2) ^ K := by
  set r : ℝ := gelfandRadius T + ε / 2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_gelfandRadius T).eventually_le_const
      (by change gelfandRadius T < gelfandRadius T + ε / 2; linarith))
  refine ⟨max N 1, le_max_right N 1, ?_⟩
  have hK_pos : (0 : ℝ) < ((max N 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (le_max_right N 1)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _)
    (hN (max N 1) (le_max_left N 1)) hK_pos.le
  rwa [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ hK_pos.ne', Real.rpow_one,
    Real.rpow_natCast] at hpow

/-- Truncation order $K \ge 1$ for the Rota–Strang adapted norm. -/
noncomputable def adaptedOrder {n : Type*} [Fintype n]
    (T : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) (ε : ℝ) : ℕ :=
  if h : 0 < ε then Classical.choose (exists_pow_norm_le_of_gelfandRadius_lt T h) else 1

theorem one_le_adaptedOrder {n : Type*} [Fintype n]
    (T : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) (ε : ℝ) :
    1 ≤ adaptedOrder T ε := by
  rw [adaptedOrder.eq_def]; split_ifs with h
  · exact (Classical.choose_spec (exists_pow_norm_le_of_gelfandRadius_lt T h)).1
  · exact le_rfl

theorem norm_pow_adaptedOrder_le {n : Type*} [Fintype n]
    (T : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) {ε : ℝ} (hε : 0 < ε) :
    ‖T ^ adaptedOrder T ε‖ ≤ (gelfandRadius T + ε / 2) ^ adaptedOrder T ε := by
  rw [adaptedOrder.eq_def]; split_ifs
  exact (Classical.choose_spec (exists_pow_norm_le_of_gelfandRadius_lt T hε)).2

/-- Rota–Strang adapted vector norm
$\|x\|_\epsilon = \sum_{k=0}^{K-1} (\rho(T) + \epsilon/2)^{-k} \|T^k x\|$. -/
noncomputable def adaptedVecNorm {n : Type*} [Fintype n]
    (T : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) (ε : ℝ)
    (x : EuclideanSpace ℝ (n × n)) : ℝ :=
  ∑ k ∈ Finset.range (adaptedOrder T ε),
    ((gelfandRadius T + ε / 2) ^ (-(k : ℤ))) * ‖(T ^ k) x‖

theorem adaptedVecNorm_def {n : Type*} [Fintype n]
    (T : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) (ε : ℝ)
    (x : EuclideanSpace ℝ (n × n)) :
    adaptedVecNorm T ε x =
      ∑ k ∈ Finset.range (adaptedOrder T ε),
        ((gelfandRadius T + ε / 2) ^ (-(k : ℤ))) * ‖(T ^ k) x‖ := by
  rw [adaptedVecNorm.eq_def]

theorem adaptedVecNorm_nonneg {n : Type*} [Fintype n]
    (T : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (n × n)) : 0 ≤ adaptedVecNorm T ε x := by
  rw [adaptedVecNorm_def]
  have hr : 0 ≤ gelfandRadius T + ε / 2 := by linarith [gelfandRadius_nonneg T]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (zpow_nonneg hr _) (norm_nonneg _)

theorem norm_le_adaptedVecNorm {n : Type*} [Fintype n]
    (T : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (n × n)) : ‖x‖ ≤ adaptedVecNorm T ε x := by
  rw [adaptedVecNorm_def]
  have hr : 0 ≤ gelfandRadius T + ε / 2 := by linarith [gelfandRadius_nonneg T]
  have h0 : 0 ∈ Finset.range (adaptedOrder T ε) :=
    Finset.mem_range.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_adaptedOrder T ε))
  simpa using Finset.single_le_sum
    (f := fun k : ℕ ↦ ((gelfandRadius T + ε / 2) ^ (-(k : ℤ))) * ‖(T ^ k) x‖)
    (fun k _ ↦ mul_nonneg (zpow_nonneg hr _) (norm_nonneg _)) h0

theorem adaptedVecNorm_eq_zero_iff {n : Type*} [Fintype n]
    (T : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (n × n)) : adaptedVecNorm T ε x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ norm_le_zero_iff.mp ((norm_le_adaptedVecNorm T hε x).trans_eq h), fun h ↦ ?_⟩
  subst h; rw [adaptedVecNorm_def]; simp

theorem adaptedVecNorm_pos_iff {n : Type*} [Fintype n]
    (T : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (n × n)) : 0 < adaptedVecNorm T ε x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_eq, eq_comm, adaptedVecNorm_eq_zero_iff T hε]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨adaptedVecNorm_nonneg T hε x, h⟩⟩

theorem adaptedVecNorm_apply_le {n : Type*} [Fintype n]
    (T : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (n × n)) :
    adaptedVecNorm T ε (T x) ≤ (gelfandRadius T + ε / 2) * adaptedVecNorm T ε x := by
  set r : ℝ := gelfandRadius T + ε / 2
  set K : ℕ := adaptedOrder T ε
  have hr_pos : 0 < r := by dsimp [r]; linarith [gelfandRadius_nonneg T]
  have hK_eq : K = (K - 1) + 1 := (Nat.sub_add_cancel (one_le_adaptedOrder T ε)).symm
  rw [adaptedVecNorm_def, adaptedVecNorm_def]
  have hterm (k : ℕ) :
      r ^ (-(k : ℤ)) * ‖(T ^ k) (T x)‖ =
        r * (r ^ (-((k + 1 : ℕ) : ℤ)) * ‖(T ^ (k + 1)) x‖) := by
    have hpowT : (T ^ k) (T x) = (T ^ (k + 1)) x := by rw [pow_succ, mul_apply_eq_comp]
    have hz : r * r ^ (-((k + 1 : ℕ) : ℤ)) = r ^ (-(k : ℤ)) := by
      have h1 : r = r ^ (1 : ℤ) := (zpow_one r).symm
      calc
        r * r ^ (-((k + 1 : ℕ) : ℤ))
          = r ^ (1 : ℤ) * r ^ (-((k + 1 : ℕ) : ℤ)) := by nth_rw 1 [h1]
        _ = r ^ ((1 : ℤ) + (-((k + 1 : ℕ) : ℤ))) := (zpow_add₀ hr_pos.ne' _ _).symm
        _ = r ^ (-(k : ℤ)) := by congr 1; push_cast; ring
    rw [hpowT, ← mul_assoc, hz]
  have hsum_eq :
      (∑ k ∈ Finset.range K, r ^ (-(k : ℤ)) * ‖(T ^ k) (T x)‖) =
        ∑ k ∈ Finset.range K, r * (r ^ (-((k + 1 : ℕ) : ℤ)) * ‖(T ^ (k + 1)) x‖) :=
    Finset.sum_congr rfl fun k _ ↦ hterm k
  rw [hsum_eq, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hr_pos.le
  conv_lhs => rw [hK_eq, Finset.sum_range_succ]
  have hlast : r ^ (-(((K - 1) + 1 : ℕ) : ℤ)) * ‖(T ^ ((K - 1) + 1)) x‖ ≤ ‖x‖ := by
    rw [← hK_eq]
    calc
      r ^ (-(K : ℤ)) * ‖(T ^ K) x‖ ≤ (r ^ (-(K : ℤ)) * r ^ (K : ℤ)) * ‖x‖ := by
        rw [zpow_natCast, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (((T ^ K).le_opNorm x).trans
            (mul_le_mul_of_nonneg_right (norm_pow_adaptedOrder_le T hε) (norm_nonneg x)))
          (zpow_nonneg hr_pos.le _)
      _ = ‖x‖ := by rw [← zpow_add₀ hr_pos.ne', neg_add_cancel, zpow_zero, one_mul]
  have hshift :
      (∑ k ∈ Finset.range (K - 1), r ^ (-((k + 1 : ℕ) : ℤ)) * ‖(T ^ (k + 1)) x‖) + ‖x‖ =
        ∑ k ∈ Finset.range K, r ^ (-(k : ℤ)) * ‖(T ^ k) x‖ := by
    have h0 : r ^ (-((0 : ℕ) : ℤ)) * ‖(T ^ 0) x‖ = ‖x‖ := by
      simp only [Nat.cast_zero, neg_zero, zpow_zero, pow_zero, one_mul]; rfl
    rw [hK_eq, Finset.sum_range_succ', h0, Nat.add_sub_cancel_right]
  linarith

/-- Induced Rota–Strang operator norm $\|S\|_\epsilon$ associated with `adaptedVecNorm T ε`. -/
noncomputable def adaptedOpNorm {n : Type*} [Fintype n]
    (T : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) (ε : ℝ)
    (S : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) : ℝ :=
  sSup {y : ℝ | ∃ x : EuclideanSpace ℝ (n × n), x ≠ 0 ∧
    y = adaptedVecNorm T ε (S x) / adaptedVecNorm T ε x}

theorem adaptedOpNorm_def {n : Type*} [Fintype n]
    (T : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) (ε : ℝ)
    (S : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) :
    adaptedOpNorm T ε S =
      sSup {y : ℝ | ∃ x : EuclideanSpace ℝ (n × n), x ≠ 0 ∧
        y = adaptedVecNorm T ε (S x) / adaptedVecNorm T ε x} := by
  rw [adaptedOpNorm.eq_def]

private lemma bddAbove_adaptedOpNorm_set {n : Type*} [Fintype n]
    (T : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) {ε : ℝ} (hε : 0 < ε)
    (S : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) :
    BddAbove {y : ℝ | ∃ x : EuclideanSpace ℝ (n × n), x ≠ 0 ∧
      y = adaptedVecNorm T ε (S x) / adaptedVecNorm T ε x} := by
  set r : ℝ := gelfandRadius T + ε / 2
  have hr : 0 ≤ r := by dsimp [r]; linarith [gelfandRadius_nonneg T]
  set C : ℝ := ∑ k ∈ Finset.range (adaptedOrder T ε), r ^ (-(k : ℤ)) * ‖T ^ k‖
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun k _ ↦ mul_nonneg (zpow_nonneg hr _) (norm_nonneg _)
  refine ⟨C * ‖S‖, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  rw [div_le_iff₀ ((adaptedVecNorm_pos_iff T hε x).mpr hx)]
  have hnum : adaptedVecNorm T ε (S x) ≤ C * ‖S x‖ := by
    rw [adaptedVecNorm_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    calc
      r ^ (-(k : ℤ)) * ‖(T ^ k) (S x)‖ ≤ r ^ (-(k : ℤ)) * (‖T ^ k‖ * ‖S x‖) :=
        mul_le_mul_of_nonneg_left ((T ^ k).le_opNorm (S x)) (zpow_nonneg hr _)
      _ = r ^ (-(k : ℤ)) * ‖T ^ k‖ * ‖S x‖ := by ring
  calc
    adaptedVecNorm T ε (S x) ≤ C * ‖S x‖ := hnum
    _ ≤ (C * ‖S‖) * adaptedVecNorm T ε x := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((S.le_opNorm x).trans
          (mul_le_mul_of_nonneg_left (norm_le_adaptedVecNorm T hε x) (norm_nonneg S))) hC0

private lemma exists_ne_zero_euclideanSpace {n : Type*} [Nonempty n] :
    ∃ x : EuclideanSpace ℝ (n × n), x ≠ 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  refine ⟨WithLp.toLp 2 (fun _ : n × n ↦ (1 : ℝ)), fun h ↦ ?_⟩
  have h0 := congr_fun (congr_arg WithLp.ofLp h) (i₀, i₀); simp at h0

theorem adaptedOpNorm_nonneg {n : Type*} [Fintype n]
    (T : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) {ε : ℝ} (hε : 0 < ε)
    (S : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) :
    0 ≤ adaptedOpNorm T ε S := by
  rw [adaptedOpNorm_def]; refine Real.sSup_nonneg ?_; rintro y ⟨x, _, rfl⟩
  exact div_nonneg (adaptedVecNorm_nonneg T hε _) (adaptedVecNorm_nonneg T hε _)

theorem adaptedVecNorm_map_le {n : Type*} [Fintype n]
    (T : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) {ε : ℝ} (hε : 0 < ε)
    (S : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n))
    (x : EuclideanSpace ℝ (n × n)) :
    adaptedVecNorm T ε (S x) ≤ adaptedOpNorm T ε S * adaptedVecNorm T ε x := by
  by_cases hx : x = 0
  · subst hx; rw [map_zero, (adaptedVecNorm_eq_zero_iff T hε 0).mpr rfl, mul_zero]
  · rw [← div_le_iff₀ ((adaptedVecNorm_pos_iff T hε x).mpr hx), adaptedOpNorm_def]
    exact le_csSup (bddAbove_adaptedOpNorm_set T hε S) ⟨x, hx, rfl⟩

theorem adaptedOpNorm_le_of_bound {n : Type*} [Fintype n] [Nonempty n]
    (T : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) {ε : ℝ} (hε : 0 < ε)
    (S : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) {M : ℝ}
    (h : ∀ x : EuclideanSpace ℝ (n × n), adaptedVecNorm T ε (S x) ≤ M * adaptedVecNorm T ε x) :
    adaptedOpNorm T ε S ≤ M := by
  obtain ⟨x₀, hx₀⟩ := exists_ne_zero_euclideanSpace (n := n)
  rw [adaptedOpNorm_def]; refine csSup_le ⟨_, ⟨x₀, hx₀, rfl⟩⟩ ?_; rintro y ⟨x, hx, rfl⟩
  exact (div_le_iff₀ ((adaptedVecNorm_pos_iff T hε x).mpr hx)).mpr (h x)

/-- Consistency (submultiplicativity) of the Rota–Strang operator norm:
$\|S_1 S_2\|_\epsilon \le \|S_1\|_\epsilon \|S_2\|_\epsilon$. -/
theorem adaptedOpNorm_mul_le {n : Type*} [Fintype n] [Nonempty n]
    (T : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) {ε : ℝ} (hε : 0 < ε)
    (S₁ S₂ : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) :
    adaptedOpNorm T ε (S₁ * S₂) ≤ adaptedOpNorm T ε S₁ * adaptedOpNorm T ε S₂ := by
  refine adaptedOpNorm_le_of_bound T hε (S₁ * S₂) fun x ↦ ?_
  rw [mul_apply_eq_comp, mul_assoc]
  exact (adaptedVecNorm_map_le T hε S₁ _).trans
    (mul_le_mul_of_nonneg_left (adaptedVecNorm_map_le T hε S₂ x) (adaptedOpNorm_nonneg T hε S₁))

theorem adaptedOpNorm_one {n : Type*} [Fintype n] [Nonempty n]
    (T : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) {ε : ℝ} (hε : 0 < ε) :
    adaptedOpNorm T ε 1 = 1 := by
  refine le_antisymm (adaptedOpNorm_le_of_bound T hε 1 fun x ↦ by simp) ?_
  obtain ⟨x₀, hx₀⟩ := exists_ne_zero_euclideanSpace (n := n)
  have hpos : 0 < adaptedVecNorm T ε x₀ := (adaptedVecNorm_pos_iff T hε x₀).mpr hx₀
  have h1 : adaptedVecNorm T ε ((1 : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) x₀) /
      adaptedVecNorm T ε x₀ = 1 := by simp [div_self hpos.ne']
  rw [← h1, adaptedOpNorm_def]; exact le_csSup (bddAbove_adaptedOpNorm_set T hε 1) ⟨x₀, hx₀, rfl⟩

theorem adaptedOpNorm_pow_le {n : Type*} [Fintype n] [Nonempty n]
    (T : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) {ε : ℝ} (hε : 0 < ε)
    (S : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) (k : ℕ) :
    adaptedOpNorm T ε (S ^ k) ≤ adaptedOpNorm T ε S ^ k := by
  induction k with
  | zero => simp [adaptedOpNorm_one T hε]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (adaptedOpNorm_mul_le T hε (S ^ k) S).trans
      (mul_le_mul_of_nonneg_right ih (adaptedOpNorm_nonneg T hε S))

theorem adaptedOpNorm_self_le {n : Type*} [Fintype n] [Nonempty n]
    (T : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) {ε : ℝ} (hε : 0 < ε) :
    adaptedOpNorm T ε T ≤ gelfandRadius T + ε / 2 :=
  adaptedOpNorm_le_of_bound T hε T (adaptedVecNorm_apply_le T hε)

theorem adaptedOpNorm_lyapunovCLM_le {n : Type*} [Fintype n] [Nonempty n]
    (A : Matrix n n ℝ) {ε : ℝ} (hε : 0 < ε) :
    adaptedOpNorm (lyapunovCLM A) ε (lyapunovCLM A) ≤ 2 * Matrix.realSpectralRadius A + ε := by
  linarith [adaptedOpNorm_self_le (lyapunovCLM A) hε, gelfandRadius_lyapunovCLM_le A]

/-- Rota–Strang norm power bound $\|\mathcal{L}_A^k\|_\epsilon^{1/k} \le 2\rho(A) + \epsilon$
for all $k \ge 1$. -/
theorem adaptedOpNorm_lyapunovCLM_pow_rpow_inv_le {n : Type*} [Fintype n] [Nonempty n]
    (A : Matrix n n ℝ) {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k) :
    adaptedOpNorm (lyapunovCLM A) ε (lyapunovCLM A ^ k) ^ ((k : ℝ)⁻¹) ≤
      2 * Matrix.realSpectralRadius A + ε := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hrhs : 0 ≤ 2 * Matrix.realSpectralRadius A + ε := by linarith [A.realSpectralRadius_nonneg]
  have hpow : adaptedOpNorm (lyapunovCLM A) ε (lyapunovCLM A ^ k) ≤
      (2 * Matrix.realSpectralRadius A + ε) ^ k :=
    (adaptedOpNorm_pow_le (lyapunovCLM A) hε (lyapunovCLM A) k).trans
      (pow_le_pow_left₀ (adaptedOpNorm_nonneg _ hε _) (adaptedOpNorm_lyapunovCLM_le A hε) k)
  have hrpow := Real.rpow_le_rpow (adaptedOpNorm_nonneg _ hε _) hpow (inv_nonneg.mpr hk_pos.le)
  rwa [Real.pow_rpow_inv_natCast hrhs (by omega : k ≠ 0)] at hrpow

end SpectralRadiusAndAdaptedNorm

section AlMohyHighamPowerBound

/-- Every integer $k \ge p(p - 1)$ with $p \ge 2$ decomposes as $k = a p + b (p + 1)$ with
$a + b \ge 1$. -/
theorem exists_nat_mul_add_mul_succ_of_mul_pred_le {p k : ℕ} (hp : 2 ≤ p)
    (hk : p * (p - 1) ≤ k) : ∃ a b : ℕ, 1 ≤ a + b ∧ k = a * p + b * (p + 1) := by
  have hp_pos : 0 < p := by omega
  have hdiv : p - 1 ≤ k / p := (Nat.le_div_iff_mul_le hp_pos).mpr (by rwa [Nat.mul_comm])
  have hmod : k % p < p := Nat.mod_lt k hp_pos
  have hdm : p * (k / p) + k % p = k := Nat.div_add_mod k p
  have hle : k % p ≤ k / p := by omega
  refine ⟨k / p - k % p, k % p, by omega, ?_⟩
  symm
  calc
    (k / p - k % p) * p + k % p * (p + 1)
      = (k / p - k % p + k % p) * p + k % p := by ring
    _ = p * (k / p) + k % p := by rw [Nat.sub_add_cancel hle]; ring
    _ = k := hdm

/-- Al-Mohy–Higham norm power bound: in any normed ring, for $p \ge 2$ and $k \ge p(p - 1)$,
$\|L^k\|^{1/k} \le \max(\|L^p\|^{1/p}, \|L^{p+1}\|^{1/(p+1)})$. -/
theorem norm_pow_rpow_inv_le_max_two {𝔸 : Type*} [NormedRing 𝔸] (L : 𝔸) {p k : ℕ}
    (hp : 2 ≤ p) (hk : p * (p - 1) ≤ k) :
    ‖L ^ k‖ ^ ((k : ℝ)⁻¹) ≤
      max (‖L ^ p‖ ^ ((p : ℝ)⁻¹)) (‖L ^ (p + 1)‖ ^ (((p + 1 : ℕ) : ℝ)⁻¹)) := by
  set M : ℝ := max (‖L ^ p‖ ^ ((p : ℝ)⁻¹)) (‖L ^ (p + 1)‖ ^ (((p + 1 : ℕ) : ℝ)⁻¹))
  have hM0 : 0 ≤ M := le_max_of_le_left (Real.rpow_nonneg (norm_nonneg (L ^ p)) _)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp1_pos : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLp : ‖L ^ p‖ ≤ M ^ p := by
    have h : (‖L ^ p‖ ^ ((p : ℝ)⁻¹)) ^ (p : ℝ) ≤ M ^ (p : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg (L ^ p)) _) (le_max_left _ _) hp_pos.le
    rwa [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ hp_pos.ne', Real.rpow_one,
      Real.rpow_natCast] at h
  have hLp1 : ‖L ^ (p + 1)‖ ≤ M ^ (p + 1) := by
    have h : (‖L ^ (p + 1)‖ ^ (((p + 1 : ℕ) : ℝ)⁻¹)) ^ ((p + 1 : ℕ) : ℝ) ≤
        M ^ ((p + 1 : ℕ) : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg (L ^ (p + 1))) _)
        (le_max_right _ _) hp1_pos.le
    rwa [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ hp1_pos.ne', Real.rpow_one,
      Real.rpow_natCast] at h
  obtain ⟨a, b, hab, hkab⟩ := exists_nat_mul_add_mul_succ_of_mul_pred_le hp hk
  have hk_ne : k ≠ 0 := by nlinarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk_ne)
  have hpow_k : ‖L ^ k‖ ≤ M ^ k := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have hb : 1 ≤ b := by omega
      have hk_eq : k = (p + 1) * b := by linarith
      rw [hk_eq, pow_mul L (p + 1) b, pow_mul M (p + 1) b]
      exact (norm_pow_le' _ hb).trans (pow_le_pow_left₀ (norm_nonneg _) hLp1 b)
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · have hk_eq : k = p * a := by linarith
        rw [hk_eq, pow_mul L p a, pow_mul M p a]
        exact (norm_pow_le' _ ha).trans (pow_le_pow_left₀ (norm_nonneg _) hLp a)
      · have hk_eq : k = p * a + (p + 1) * b := by linarith
        rw [hk_eq, pow_add L, pow_mul L p a, pow_mul L (p + 1) b,
          pow_add M, pow_mul M p a, pow_mul M (p + 1) b]
        exact (norm_mul_le _ _).trans (mul_le_mul
          ((norm_pow_le' _ ha).trans (pow_le_pow_left₀ (norm_nonneg _) hLp a))
          ((norm_pow_le' _ hb).trans (pow_le_pow_left₀ (norm_nonneg _) hLp1 b))
          (norm_nonneg _) (by positivity))
  have hrpow := Real.rpow_le_rpow (norm_nonneg _) hpow_k (inv_nonneg.mpr hk_pos.le)
  rwa [Real.pow_rpow_inv_natCast hM0 hk_ne] at hrpow

/-- Al-Mohy–Higham norm power bound specialized to the induced matrix $\ell^1$ operator norm. -/
theorem l1OpNorm_pow_rpow_inv_le_max_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) {p k : ℕ} (hp : 2 ≤ p) (hk : p * (p - 1) ≤ k) :
    ((M ^ k).l1OpNorm) ^ ((k : ℝ)⁻¹) ≤
      max (((M ^ p).l1OpNorm) ^ ((p : ℝ)⁻¹))
        (((M ^ (p + 1)).l1OpNorm) ^ (((p + 1 : ℕ) : ℝ)⁻¹)) := by
  let _ : NormedRing (Matrix ι ι ℝ) := Matrix.linftyOpNormedRing
  have h := norm_pow_rpow_inv_le_max_two Mᵀ hp hk
  simp only [Matrix.l1OpNorm_def, Matrix.transpose_pow]; exact h

end AlMohyHighamPowerBound

section LyapunovPowerNormBounds

private lemma two_mul_sup_rpow_nonneg {g : ℕ → ℝ} (hg : ∀ j, 0 ≤ g j) (p : ℕ) :
    0 ≤ 2 * Finset.sup' (Finset.range (p + 1)) Finset.nonempty_range_add_one
      (fun j ↦ g j ^ ((p : ℝ)⁻¹) * g (p - j) ^ ((p : ℝ)⁻¹)) := by
  have h0 : 0 ≤ g 0 ^ ((p : ℝ)⁻¹) * g (p - 0) ^ ((p : ℝ)⁻¹) :=
    mul_nonneg (Real.rpow_nonneg (hg 0) _) (Real.rpow_nonneg (hg (p - 0)) _)
  exact mul_nonneg (by norm_num)
    (h0.trans (Finset.le_sup' (fun j ↦ g j ^ ((p : ℝ)⁻¹) * g (p - j) ^ ((p : ℝ)⁻¹))
      (Finset.mem_range.mpr (Nat.zero_lt_succ p))))

private lemma sum_choose_mul_le_two_mul_sup_pow {g : ℕ → ℝ} (hg : ∀ j, 0 ≤ g j)
    {p : ℕ} (hp : 1 ≤ p) :
    ∑ j ∈ Finset.range (p + 1), (p.choose j : ℝ) * (g j * g (p - j)) ≤
      (2 * Finset.sup' (Finset.range (p + 1)) Finset.nonempty_range_add_one
        (fun j ↦ g j ^ ((p : ℝ)⁻¹) * g (p - j) ^ ((p : ℝ)⁻¹))) ^ p := by
  let f : ℕ → ℝ := fun j ↦ g j ^ ((p : ℝ)⁻¹) * g (p - j) ^ ((p : ℝ)⁻¹)
  set M : ℝ := Finset.sup' (Finset.range (p + 1)) Finset.nonempty_range_add_one f
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hf_nn (j : ℕ) : 0 ≤ f j :=
    mul_nonneg (Real.rpow_nonneg (hg j) _) (Real.rpow_nonneg (hg (p - j)) _)
  have hterm_le (j : ℕ) (hj : j ∈ Finset.range (p + 1)) : g j * g (p - j) ≤ M ^ p := by
    have hr : (f j) ^ (p : ℝ) ≤ M ^ (p : ℝ) :=
      Real.rpow_le_rpow (hf_nn j) (Finset.le_sup' f hj) hp_pos.le
    dsimp [f] at hr
    rw [Real.mul_rpow (Real.rpow_nonneg (hg j) _) (Real.rpow_nonneg (hg (p - j)) _),
      ← Real.rpow_mul (hg j), ← Real.rpow_mul (hg (p - j)),
      inv_mul_cancel₀ hp_pos.ne', Real.rpow_one, Real.rpow_one, Real.rpow_natCast] at hr
    exact hr
  calc
    ∑ j ∈ Finset.range (p + 1), (p.choose j : ℝ) * (g j * g (p - j))
      ≤ ∑ j ∈ Finset.range (p + 1), (p.choose j : ℝ) * M ^ p :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hterm_le j hj) (Nat.cast_nonneg _)
    _ = (2 * M) ^ p := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose p, Nat.cast_pow,
          Nat.cast_ofNat, mul_pow]

/-- Euclidean-Frobenius operator norm bound for $\mathcal{L}_A^p$: for all $p \ge 1$,
$\|\mathcal{L}_A^p\|^{1/p} \le 2 \max_{0 \le j \le p} \|A^j\|_F^{1/p} \|A^{p-j}\|_F^{1/p}$. -/
theorem opNorm_lyapunovCLM_pow_rpow_inv_le {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {p : ℕ} (hp : 1 ≤ p) :
    ‖lyapunovCLM A ^ p‖ ^ ((p : ℝ)⁻¹) ≤
      2 * Finset.sup' (Finset.range (p + 1)) Finset.nonempty_range_add_one
        (fun j ↦
          ‖matrixEuclideanEquiv n (A ^ j)‖ ^ ((p : ℝ)⁻¹) *
            ‖matrixEuclideanEquiv n (A ^ (p - j))‖ ^ ((p : ℝ)⁻¹)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hrhs_nn := two_mul_sup_rpow_nonneg (fun j ↦ norm_nonneg (matrixEuclideanEquiv n (A ^ j))) p
  have hpow_le : ‖lyapunovCLM A ^ p‖ ≤
      (2 * Finset.sup' (Finset.range (p + 1)) Finset.nonempty_range_add_one
        (fun j ↦
          ‖matrixEuclideanEquiv n (A ^ j)‖ ^ ((p : ℝ)⁻¹) *
            ‖matrixEuclideanEquiv n (A ^ (p - j))‖ ^ ((p : ℝ)⁻¹))) ^ p := by
    refine ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg hrhs_nn p) fun x ↦ ?_
    set X : Matrix n n ℝ := (matrixEuclideanEquiv n).symm x
    have hXx : matrixEuclideanEquiv n X = x := (matrixEuclideanEquiv n).apply_symm_apply x
    rw [← hXx, lyapunovCLM_pow_apply_equiv]
    calc
      ‖matrixEuclideanEquiv n
          (∑ j ∈ Finset.range (p + 1), (p.choose j : ℝ) • (A ^ j * X * (A ^ (p - j))ᵀ))‖
        = ‖∑ j ∈ Finset.range (p + 1),
            (p.choose j : ℝ) • matrixEuclideanEquiv n (A ^ j * X * (A ^ (p - j))ᵀ)‖ := by
          simp only [map_sum, map_smul]
      _ ≤ ∑ j ∈ Finset.range (p + 1),
            (p.choose j : ℝ) * ‖matrixEuclideanEquiv n (A ^ j * X * (A ^ (p - j))ᵀ)‖ := by
          refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      _ ≤ (∑ j ∈ Finset.range (p + 1),
            (p.choose j : ℝ) *
              (‖matrixEuclideanEquiv n (A ^ j)‖ * ‖matrixEuclideanEquiv n (A ^ (p - j))‖)) *
            ‖matrixEuclideanEquiv n X‖ := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have h3 := mul_le_mul_of_nonneg_left (frobenius_mul_three_le (A ^ j) X (A ^ (p - j)))
            (Nat.cast_nonneg (α := ℝ) (p.choose j))
          linarith [show (p.choose j : ℝ) *
              (‖matrixEuclideanEquiv n (A ^ j)‖ * ‖matrixEuclideanEquiv n X‖ *
                ‖matrixEuclideanEquiv n (A ^ (p - j))‖) =
              (p.choose j : ℝ) *
                (‖matrixEuclideanEquiv n (A ^ j)‖ * ‖matrixEuclideanEquiv n (A ^ (p - j))‖) *
                ‖matrixEuclideanEquiv n X‖ by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (sum_choose_mul_le_two_mul_sup_pow
            (fun j ↦ norm_nonneg (matrixEuclideanEquiv n (A ^ j))) hp) (norm_nonneg _)
  have hrpow := Real.rpow_le_rpow (norm_nonneg _) hpow_le (inv_nonneg.mpr hp_pos.le)
  rwa [Real.pow_rpow_inv_natCast hrhs_nn (by omega : p ≠ 0)] at hrpow

/-- Kronecker-sum matrix representation $A \oplus A = A \otimes I + I \otimes A$ of the Lyapunov
operator $\mathcal{L}_A$. -/
def lyapunovKroneckerMatrix {n R : Type*} [CommSemiring R] [DecidableEq n]
    (A : Matrix n n R) : Matrix (n × n) (n × n) R :=
  Matrix.kroneckerSum A A

theorem lyapunovKroneckerMatrix_def {n R : Type*} [CommSemiring R] [DecidableEq n]
    (A : Matrix n n R) : lyapunovKroneckerMatrix A = Matrix.kroneckerSum A A := by
  rw [lyapunovKroneckerMatrix.eq_def]

theorem vec_lyapunovLinearMap {n R : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (A X : Matrix n n R) :
    (lyapunovLinearMap A X).vec = lyapunovKroneckerMatrix A *ᵥ X.vec :=
  Matrix.vec_add_mul_transpose_eq_kroneckerSum_mulVec A A X

theorem vec_lyapunovLinearMap_pow {n R : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (A X : Matrix n n R) (p : ℕ) :
    ((lyapunovLinearMap A ^ p) X).vec = (lyapunovKroneckerMatrix A ^ p) *ᵥ X.vec := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ', mul_apply_eq_comp, vec_lyapunovLinearMap, ih, pow_succ', Matrix.mulVec_mulVec]

private lemma kronecker_one_pow {n R : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    (A : Matrix n n R) (j : ℕ) :
    (A ⊗ₖ (1 : Matrix n n R)) ^ j = (A ^ j) ⊗ₖ (1 : Matrix n n R) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, Matrix.mul_one, pow_succ]

private lemma one_kronecker_pow {n R : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    (B : Matrix n n R) (j : ℕ) :
    ((1 : Matrix n n R) ⊗ₖ B) ^ j = (1 : Matrix n n R) ⊗ₖ (B ^ j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, Matrix.mul_one, pow_succ]

theorem lyapunovKroneckerMatrix_pow {n R : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    (A : Matrix n n R) (p : ℕ) :
    lyapunovKroneckerMatrix A ^ p =
      ∑ j ∈ Finset.range (p + 1), (p.choose j : R) • ((A ^ j) ⊗ₖ (A ^ (p - j))) := by
  have hcomm := Matrix.commute_kronecker_one_one_kronecker A A
  rw [lyapunovKroneckerMatrix_def, Matrix.kroneckerSum_def, hcomm.add_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [kronecker_one_pow, one_kronecker_pow, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, ← Nat.cast_comm (p.choose j), ← nsmul_eq_mul, Nat.cast_smul_eq_nsmul]

/-- Submultiplicativity of the induced $\ell^1$ operator norm under Kronecker product:
$\|B \otimes C\|_1 \le \|B\|_1 \|C\|_1$. -/
theorem kronecker_l1OpNorm_le {n : Type*} [Fintype n] (B C : Matrix n n ℝ) :
    (B ⊗ₖ C).l1OpNorm ≤ B.l1OpNorm * C.l1OpNorm := by
  rw [Matrix.l1OpNorm_eq_sup_sum, Matrix.l1OpNorm_eq_sup_sum, Matrix.l1OpNorm_eq_sup_sum]
  norm_cast; refine Finset.sup_le fun j _ ↦ ?_
  have hcol : (∑ i : n × n, ‖(B ⊗ₖ C) i j‖₊) =
      (∑ i₁ : n, ‖B i₁ j.1‖₊) * (∑ i₂ : n, ‖C i₂ j.2‖₊) := by
    rw [Fintype.sum_prod_type]; simp_rw [Matrix.kroneckerMap_apply, nnNorm_mul, Finset.sum_mul_sum]
  rw [hcol]
  exact mul_le_mul' (Finset.le_sup (f := fun c : n ↦ ∑ i : n, ‖B i c‖₊) (Finset.mem_univ j.1))
    (Finset.le_sup (f := fun c : n ↦ ∑ i : n, ‖C i c‖₊) (Finset.mem_univ j.2))

/-- Induced $\ell^1$ operator norm bound for $\mathcal{L}_A^p$ via its Kronecker representation:
$\|(A \oplus A)^p\|_1^{1/p} \le 2 \max_{0 \le j \le p} \|A^j\|_1^{1/p} \|A^{p-j}\|_1^{1/p}$. -/
theorem l1OpNorm_lyapunovKroneckerMatrix_pow_rpow_inv_le {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {p : ℕ} (hp : 1 ≤ p) :
    ((lyapunovKroneckerMatrix A ^ p).l1OpNorm) ^ ((p : ℝ)⁻¹) ≤
      2 * Finset.sup' (Finset.range (p + 1)) Finset.nonempty_range_add_one
        (fun j ↦
          ((A ^ j).l1OpNorm) ^ ((p : ℝ)⁻¹) *
            ((A ^ (p - j)).l1OpNorm) ^ ((p : ℝ)⁻¹)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hpow_le : (lyapunovKroneckerMatrix A ^ p).l1OpNorm ≤
      (2 * Finset.sup' (Finset.range (p + 1)) Finset.nonempty_range_add_one
        (fun j ↦
          ((A ^ j).l1OpNorm) ^ ((p : ℝ)⁻¹) *
            ((A ^ (p - j)).l1OpNorm) ^ ((p : ℝ)⁻¹))) ^ p := by
    let _ : SeminormedAddCommGroup (Matrix (n × n) (n × n) ℝ) :=
      Matrix.linftyOpSeminormedAddCommGroup
    let _ : NormSMulClass ℝ (Matrix (n × n) (n × n) ℝ) := Matrix.linftyOpNormSMulClass
    rw [lyapunovKroneckerMatrix_pow, Matrix.l1OpNorm_def, Matrix.transpose_sum]
    calc
      ‖∑ j ∈ Finset.range (p + 1), ((p.choose j : ℝ) • ((A ^ j) ⊗ₖ (A ^ (p - j))))ᵀ‖
        ≤ ∑ j ∈ Finset.range (p + 1),
            (p.choose j : ℝ) * ((A ^ j).l1OpNorm * (A ^ (p - j)).l1OpNorm) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [Matrix.transpose_smul, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_left (kronecker_l1OpNorm_le _ _) (Nat.cast_nonneg _)
      _ ≤ _ := sum_choose_mul_le_two_mul_sup_pow (fun j ↦ (A ^ j).l1OpNorm_nonneg) hp
  have hrpow := Real.rpow_le_rpow (Matrix.l1OpNorm_nonneg _) hpow_le (inv_nonneg.mpr hp_pos.le)
  rwa [Real.pow_rpow_inv_natCast
    (two_mul_sup_rpow_nonneg (fun j ↦ (A ^ j).l1OpNorm_nonneg) p) (by omega : p ≠ 0)] at hrpow

end LyapunovPowerNormBounds

section Table1AndAlgorithm2

/-- Maximal threshold values $\theta_{m+l}$ from Table 1 for tolerance $\mathrm{Tol} = 2^{-53}$
indexed by $k = m + l \in \{5, 10, 15, 20, 25, 30, 35, 40, 45, 50, 55\}$. -/
def table1Theta (k : ℕ) : ℝ :=
  match k with
  | 5 => 2.40e-3 | 10 => 1.44e-1 | 15 => 6.41e-1 | 20 => 1.44e0 | 25 => 2.43e0
  | 30 => 3.54e0 | 35 => 4.73e0 | 40 => 5.97e0 | 45 => 7.25e0 | 50 => 8.55e0
  | 55 => 9.87e0 | _ => 0

/-- The grid of $m + l$ values tabulated in Table 1. -/
def table1Grid : Finset ℕ := {5, 10, 15, 20, 25, 30, 35, 40, 45, 50, 55}

theorem table1Theta_pos_of_mem_grid {k : ℕ} (hk : k ∈ table1Grid) : 0 < table1Theta k := by
  fin_cases hk <;> simp [table1Theta] <;> norm_num

/-- Bounding quantity $d_p = 2 \max_{0 \le j \le p} \|A^j\|_F^{1/p} \|A^{p-j}\|_F^{1/p}$
for the Euclidean-Frobenius norm. -/
noncomputable def alg2Dp {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (p : ℕ) : ℝ :=
  2 * Finset.sup' (Finset.range (p + 1)) Finset.nonempty_range_add_one
    (fun j ↦
      ‖matrixEuclideanEquiv n (A ^ j)‖ ^ ((p : ℝ)⁻¹) *
        ‖matrixEuclideanEquiv n (A ^ (p - j))‖ ^ ((p : ℝ)⁻¹))

theorem alg2Dp_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (p : ℕ) :
    alg2Dp A p =
      2 * Finset.sup' (Finset.range (p + 1)) Finset.nonempty_range_add_one
        (fun j ↦
          ‖matrixEuclideanEquiv n (A ^ j)‖ ^ ((p : ℝ)⁻¹) *
            ‖matrixEuclideanEquiv n (A ^ (p - j))‖ ^ ((p : ℝ)⁻¹)) := by
  rw [alg2Dp.eq_def]

theorem alg2Dp_nonneg {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (p : ℕ) :
    0 ≤ alg2Dp A p := by
  rw [alg2Dp_def]
  exact two_mul_sup_rpow_nonneg (fun j ↦ norm_nonneg (matrixEuclideanEquiv n (A ^ j))) p

/-- Combined norm power bound $\alpha_p = \max(d_p, d_{p+1})$ in Algorithm 2. -/
noncomputable def alg2Alpha {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (p : ℕ) : ℝ :=
  max (alg2Dp A p) (alg2Dp A (p + 1))

theorem alg2Alpha_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (p : ℕ) :
    alg2Alpha A p = max (alg2Dp A p) (alg2Dp A (p + 1)) := by
  rw [alg2Alpha.eq_def]

theorem alg2Alpha_nonneg {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (p : ℕ) :
    0 ≤ alg2Alpha A p :=
  le_max_of_le_left (alg2Dp_nonneg A p)

theorem opNorm_lyapunovCLM_pow_rpow_inv_le_alg2Alpha {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {p k : ℕ} (hp : 2 ≤ p) (hk : p * (p - 1) ≤ k) :
    ‖lyapunovCLM A ^ k‖ ^ ((k : ℝ)⁻¹) ≤ alg2Alpha A p := by
  calc
    ‖lyapunovCLM A ^ k‖ ^ ((k : ℝ)⁻¹)
      ≤ max (‖lyapunovCLM A ^ p‖ ^ ((p : ℝ)⁻¹))
          (‖lyapunovCLM A ^ (p + 1)‖ ^ (((p + 1 : ℕ) : ℝ)⁻¹)) :=
        norm_pow_rpow_inv_le_max_two (lyapunovCLM A) hp hk
    _ ≤ max (alg2Dp A p) (alg2Dp A (p + 1)) :=
      max_le_max (opNorm_lyapunovCLM_pow_rpow_inv_le A (by omega))
        (opNorm_lyapunovCLM_pow_rpow_inv_le A (by omega))
    _ = alg2Alpha A p := (alg2Alpha_def A p).symm

/-- Bounding quantity $d_p^{(1)} = 2 \max_{0 \le j \le p} \|A^j\|_1^{1/p} \|A^{p-j}\|_1^{1/p}$
for the induced $\ell^1$ operator norm in Algorithm 2. -/
noncomputable def alg2DpL1 {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (p : ℕ) : ℝ :=
  2 * Finset.sup' (Finset.range (p + 1)) Finset.nonempty_range_add_one
    (fun j ↦ ((A ^ j).l1OpNorm) ^ ((p : ℝ)⁻¹) * ((A ^ (p - j)).l1OpNorm) ^ ((p : ℝ)⁻¹))

/-- Combined $\ell^1$ norm power bound $\alpha_p^{(1)} = \max(d_p^{(1)}, d_{p+1}^{(1)})$
in Algorithm 2. -/
noncomputable def alg2AlphaL1 {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (p : ℕ) : ℝ :=
  max (alg2DpL1 A p) (alg2DpL1 A (p + 1))

theorem l1OpNorm_lyapunovKroneckerMatrix_pow_rpow_inv_le_alg2AlphaL1
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {p k : ℕ} (hp : 2 ≤ p) (hk : p * (p - 1) ≤ k) :
    ((lyapunovKroneckerMatrix A ^ k).l1OpNorm) ^ ((k : ℝ)⁻¹) ≤ alg2AlphaL1 A p := by
  calc
    ((lyapunovKroneckerMatrix A ^ k).l1OpNorm) ^ ((k : ℝ)⁻¹)
      ≤ max (((lyapunovKroneckerMatrix A ^ p).l1OpNorm) ^ ((p : ℝ)⁻¹))
          (((lyapunovKroneckerMatrix A ^ (p + 1)).l1OpNorm) ^ (((p + 1 : ℕ) : ℝ)⁻¹)) :=
        l1OpNorm_pow_rpow_inv_le_max_two (lyapunovKroneckerMatrix A) hp hk
    _ ≤ max (alg2DpL1 A p) (alg2DpL1 A (p + 1)) :=
      max_le_max (l1OpNorm_lyapunovKroneckerMatrix_pow_rpow_inv_le A (by omega))
        (l1OpNorm_lyapunovKroneckerMatrix_pow_rpow_inv_le A (by omega))
    _ = alg2AlphaL1 A p := by rw [alg2AlphaL1.eq_def]

/-- Scaling parameter $s = \max\{1, \lceil \alpha_p / \theta_{m+l} \rceil\}$. -/
noncomputable def alg2Scaling (θ α : ℝ) : ℕ := max 1 ⌈α / θ⌉₊

theorem alg2Scaling_def (θ α : ℝ) : alg2Scaling θ α = max 1 ⌈α / θ⌉₊ := by rw [alg2Scaling.eq_def]

theorem one_le_alg2Scaling (θ α : ℝ) : 1 ≤ alg2Scaling θ α := by
  rw [alg2Scaling_def]; exact le_max_left 1 _

theorem alg2Alpha_le_alg2Scaling_mul {θ α : ℝ} (hθ : 0 < θ) :
    α ≤ (alg2Scaling θ α : ℝ) * θ := by
  refine (div_le_iff₀ hθ).mp ((Nat.le_ceil (α / θ)).trans ?_)
  rw [alg2Scaling_def]; exact_mod_cast le_max_right 1 ⌈α / θ⌉₊

/-- Feasible parameter pairs $(m, p)$ satisfying $2 \le p \le p_{\max}$ and
$p(p - 1) \le m + l \le m_{\max}$. -/
def alg2FeasiblePairs (l mMax pMax : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (mMax + 1)) ×ˢ (Finset.Icc 2 pMax)).filter fun mp ↦
    mp.2 * (mp.2 - 1) ≤ mp.1 + l ∧ mp.1 + l ≤ mMax

theorem mem_alg2FeasiblePairs_iff {l mMax pMax : ℕ} {mp : ℕ × ℕ} :
    mp ∈ alg2FeasiblePairs l mMax pMax ↔
      2 ≤ mp.2 ∧ mp.2 ≤ pMax ∧ mp.2 * (mp.2 - 1) ≤ mp.1 + l ∧ mp.1 + l ≤ mMax := by
  rcases mp with ⟨m, p⟩
  rw [alg2FeasiblePairs.eq_def, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_Icc, Nat.lt_succ_iff]
  refine ⟨fun ⟨⟨_, hp2, hpp⟩, h1, h2⟩ ↦ ⟨hp2, hpp, h1, h2⟩,
    fun ⟨hp2, hpp, h1, h2⟩ ↦ ⟨⟨by omega, hp2, hpp⟩, h1, h2⟩⟩

theorem nonempty_alg2FeasiblePairs_default {l : ℕ} (hl : l ≤ 55) :
    (alg2FeasiblePairs l 55 7).Nonempty := by
  refine ⟨(55 - l, 2), ?_⟩; rw [mem_alg2FeasiblePairs_iff]; dsimp only
  refine ⟨le_rfl, by omega, ?_, by omega⟩; change 2 * 1 ≤ 55 - l + l; omega

/-- Operation-count cost $(m + l) \cdot s$ minimized in Algorithm 2. -/
noncomputable def alg2Cost {n : Type*} [Fintype n] [DecidableEq n]
    (θ : ℕ → ℝ) (l : ℕ) (A : Matrix n n ℝ) (mp : ℕ × ℕ) : ℕ :=
  (mp.1 + l) * alg2Scaling (θ (mp.1 + l)) (alg2Alpha A mp.2)

/-- Parameter selection procedure `select_m_s` (Algorithm 2): returns $(m_*, p_*, s)$ minimizing
$(m + l) \cdot s$ over `alg2FeasiblePairs l mMax pMax` with
$s = \max\{1, \lceil \alpha_{p_*} / \theta_{m_* + l} \rceil\}$. -/
noncomputable def selectMS {n : Type*} [Fintype n] [DecidableEq n]
    (θ : ℕ → ℝ) (l mMax pMax : ℕ) (A : Matrix n n ℝ) : ℕ × ℕ × ℕ :=
  if h : (alg2FeasiblePairs l mMax pMax).Nonempty then
    let mp := Function.argminOn (alg2Cost θ l A) (alg2FeasiblePairs l mMax pMax : Set (ℕ × ℕ)) h
    (mp.1, mp.2, alg2Scaling (θ (mp.1 + l)) (alg2Alpha A mp.2))
  else (0, 2, 1)

/-- Optimality and feasibility of `selectMS` whenever the feasible set is nonempty. -/
theorem selectMS_mem {n : Type*} [Fintype n] [DecidableEq n]
    (θ : ℕ → ℝ) (l mMax pMax : ℕ) (A : Matrix n n ℝ)
    (h : (alg2FeasiblePairs l mMax pMax).Nonempty) :
    let res := selectMS θ l mMax pMax A
    (res.1, res.2.1) ∈ alg2FeasiblePairs l mMax pMax ∧
      res.2.2 = alg2Scaling (θ (res.1 + l)) (alg2Alpha A res.2.1) ∧
      ∀ mp ∈ alg2FeasiblePairs l mMax pMax,
        (res.1 + l) * res.2.2 ≤
          (mp.1 + l) * alg2Scaling (θ (mp.1 + l)) (alg2Alpha A mp.2) := by
  dsimp only [selectMS]; rw [dite_eq_left h]
  exact ⟨Function.argminOn_mem _ _ h, rfl,
    fun mp hmp ↦ Function.argminOn_le (alg2Cost θ l A) _ hmp⟩

/-- Positivity $1 \le s$ of the scaling parameter returned by `selectMS`. -/
theorem selectMS_s_pos {n : Type*} [Fintype n] [DecidableEq n]
    (θ : ℕ → ℝ) (l mMax pMax : ℕ) (A : Matrix n n ℝ) :
    1 ≤ (selectMS θ l mMax pMax A).2.2 := by
  dsimp only [selectMS]; split_ifs with h
  · exact one_le_alg2Scaling _ _
  · exact le_rfl

/-- Verification of the scaling threshold condition
$s^{-1}\|\mathcal{L}_A^k\|^{1/k} \le \theta$ for all $k \ge m_* + l$ when
$(m_*, p_*, s) = \mathrm{selectMS}$ and $\theta = \theta_{m_* + l} > 0$. -/
theorem selectMS_bound_holds {n : Type*} [Fintype n] [DecidableEq n]
    (θ : ℕ → ℝ) (l mMax pMax : ℕ) (A : Matrix n n ℝ)
    (h : (alg2FeasiblePairs l mMax pMax).Nonempty)
    (hθ : 0 < θ ((selectMS θ l mMax pMax A).1 + l)) :
    let res := selectMS θ l mMax pMax A
    ∀ k : ℕ, res.1 + l ≤ k →
      (res.2.2 : ℝ)⁻¹ * ‖lyapunovCLM A ^ k‖ ^ ((k : ℝ)⁻¹) ≤ θ (res.1 + l) := by
  intro res k hk
  obtain ⟨hmem, hs_eq, _⟩ := selectMS_mem θ l mMax pMax A h
  obtain ⟨hp2, _, hp_pred, _⟩ := mem_alg2FeasiblePairs_iff.mp hmem
  have hs_pos : (0 : ℝ) < (res.2.2 : ℝ) := Nat.cast_pos.mpr (selectMS_s_pos θ l mMax pMax A)
  have hnorm := opNorm_lyapunovCLM_pow_rpow_inv_le_alg2Alpha A hp2 (hp_pred.trans hk)
  have halpha : alg2Alpha A res.2.1 ≤ (res.2.2 : ℝ) * θ (res.1 + l) := by
    rw [hs_eq]; exact alg2Alpha_le_alg2Scaling_mul hθ
  calc
    (res.2.2 : ℝ)⁻¹ * ‖lyapunovCLM A ^ k‖ ^ ((k : ℝ)⁻¹)
      ≤ (res.2.2 : ℝ)⁻¹ * ((res.2.2 : ℝ) * θ (res.1 + l)) :=
        mul_le_mul_of_nonneg_left (hnorm.trans halpha) (inv_nonneg.mpr hs_pos.le)
    _ = θ (res.1 + l) := by rw [← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul]

/-- End-to-end quasi-backward error guarantee for the parameters $(m_*, p_*, s)$ produced by
`selectMS` when $\theta(k) = \theta_k(\mathrm{Tol}) > 0$. -/
theorem selectMS_rel_quasiBackwardError_le {n : Type*} [Fintype n] [DecidableEq n]
    (l mMax pMax : ℕ) {tol : ℝ} (htol : 0 ≤ tol)
    (A : Matrix n n ℝ) (hA : lyapunovCLM A ≠ 0)
    (h : (alg2FeasiblePairs l mMax pMax).Nonempty)
    (hθ : 0 <
      thetaThreshold l (selectMS (fun k ↦ thetaThreshold l (k - l) tol) l mMax pMax A).1 tol)
    (hray : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let res := selectMS (fun k ↦ thetaThreshold l (k - l) tol) l mMax pMax A
      ‖NormedSpace.exp (-(t • (((res.2.2 : ℝ)⁻¹) • lyapunovCLM A))) *
        taylorExp l res.1 (t • (((res.2.2 : ℝ)⁻¹) • lyapunovCLM A)) - 1‖ < 1) :
    let res := selectMS (fun k ↦ thetaThreshold l (k - l) tol) l mMax pMax A
    ‖(res.2.2 : ℝ) •
        backwardErrorH l res.1 (((res.2.2 : ℝ)⁻¹) • lyapunovCLM A)‖ /
      ‖lyapunovCLM A‖ ≤
        backwardErrorMajorant l res.1 (thetaThreshold l res.1 tol) ∧
      backwardErrorMajorant l res.1 (thetaThreshold l res.1 tol) ≤ tol := by
  let θ : ℕ → ℝ := fun k ↦ thetaThreshold l (k - l) tol
  let res := selectMS θ l mMax pMax A
  obtain ⟨hmem, _, _⟩ := selectMS_mem θ l mMax pMax A h
  obtain ⟨hp2, _, hp_pred, _⟩ := mem_alg2FeasiblePairs_iff.mp hmem
  set mStar : ℕ := res.1
  set pStar : ℕ := res.2.1
  have h2le : 2 ≤ pStar * (pStar - 1) := by
    rcases pStar with _ | _ | p'
    · omega
    · omega
    · simp only [Nat.add_sub_cancel]; nlinarith
  have hml : 1 ≤ mStar + l := by have : 2 ≤ mStar + l := h2le.trans hp_pred; omega
  have hs_pos : (0 : ℝ) < (res.2.2 : ℝ) := Nat.cast_pos.mpr (selectMS_s_pos θ l mMax pMax A)
  have hθ_eq : θ (mStar + l) = thetaThreshold l mStar tol := by dsimp [θ]; congr 1; omega
  have h218 : ∀ k : ℕ, mStar + l ≤ k →
      (res.2.2 : ℝ)⁻¹ * ‖lyapunovCLM A ^ k‖ ^ ((1 : ℝ) / (k : ℝ)) ≤
        thetaThreshold l mStar tol := by
    intro k hk
    have hb : (res.2.2 : ℝ)⁻¹ * ‖lyapunovCLM A ^ k‖ ^ ((k : ℝ)⁻¹) ≤ θ (mStar + l) :=
      selectMS_bound_holds θ l mMax pMax A h (by rwa [hθ_eq]) k hk
    rw [one_div]; rwa [hθ_eq] at hb
  exact rel_quasiBackwardError_le l mStar hml hs_pos htol hA hray h218

end Table1AndAlgorithm2

end Papers.arxiv_2212_02408
