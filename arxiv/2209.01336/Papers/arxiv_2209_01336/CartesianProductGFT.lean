module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Cheng, Yang Chen, Jeon Yu Lee, Qiyu
   Sun, "Graph Fourier transforms on directed product graphs", arXiv:2209.01336 (v1),
   https://arxiv.org/abs/2209.01336. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01336.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Joint GFT $\mathcal{F}_\square$ on Directed Cartesian Product Graphs

Formalizes Section 2 and Appendix A of
Cheng, Chen, Lee, and Sun (`arXiv:2209.01336v1`), including the rank-one SVD expansion,
inversion and Parseval identities for $\mathcal{F}_\square$, the low-frequency representation
$\mathbf{x}_{M,\square}$, and Theorem .

## Main declarations

* `MatrixSVD.IsOrthoSVD.eq_sum_vecMulVec`, `MatrixSVD.IsOrthoSVD.l2Norm_mulVec_sq`,
  `MatrixSVD.IsOrthoSVD.l2Norm_transpose_mulVec_sq`: rank-one SVD expansion and
  Parseval spectral formulas for $\mathbf{L}\mathbf{x}$ and $\mathbf{L}^T\mathbf{x}$.
* `svdInvGFT_svdGFT`, `invGftBox_gftBox`, `l2Norm_svdGFT_sq`, `l2Norm_svdGFT`,
  `l2Norm_svdGFT_finAppend`, `l2Norm_gftBox_sq`, `l2Norm_gftBox`, `l2Norm_gftBox_finAppend`: exact
  inversion and Parseval identities for $\mathcal{F}_\square$.
* `lowFreqBox_eq_sum_vecMulVec`, `lowFreqBox_vecLinearEquiv`, `lowFreqBox_vec`, `lowFreqBox_full`:
  rank-one projector and matrix-reshape formulas for $\mathbf{x}_{M,\square}$.
* `l2Norm_sub_lowFreqBox_le_mul`, `l2Norm_sub_lowFreqBox_le`,
  `l2Norm_sub_lowFreqBox_le_kronecker_mul`, `l2Norm_sub_lowFreqBox_le_kronecker`,
  `l2Norm_sub_lowFreqBox_le_digraph_mul`, `l2Norm_sub_lowFreqBox_le_digraph`: bandlimiting
  approximation bounds (Theorem , Appendix
  ).

## Source correspondence

Formalizes Section 2 (, eqs. , ,
), eq. , and Theorem
 (Appendix ) of `arXiv:2209.01336v1`.

## Formalization notes

See `README.md` for formalization notes.
-/

public section

namespace Papers.arxiv_2209_01336

open scoped Kronecker Matrix

/-! ### 1. Rank-One SVD Expansion and Orthogonal Column Action -/

section RankOneAndOrthogonal

private lemma sum_vecMulVec_self_mulVec_eq {W ι : Type*} [Fintype W] [Fintype ι]
    [DecidableEq W] {Q : Matrix W ι ℝ} (hQ : Q * Qᵀ = 1) (x : W → ℝ) :
    (∑ k : ι, Matrix.vecMulVec (fun w ↦ Q w k) (fun w ↦ Q w k)) *ᵥ x = x := by
  ext w
  rw [Matrix.sum_mulVec, Finset.sum_apply]
  simp_rw [vecMulVec_mulVec_eq, Pi.smul_apply, smul_eq_mul, dotProduct]
  calc
    ∑ k : ι, (∑ u : W, Q u k * x u) * Q w k
        = ∑ k : ι, ∑ u : W, (Q w k * Q u k) * x u := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          ring
    _ = ∑ u : W, (∑ k : ι, Q w k * Q u k) * x u := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_mul]
    _ = ∑ u : W, (Q * Qᵀ) w u * x u := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp [Matrix.mul_apply, Matrix.transpose_apply]
    _ = ∑ u : W, (1 : Matrix W W ℝ) w u * x u := by rw [hQ]
    _ = x w := by simp [Matrix.one_apply]

/-- Rank-one decomposition `L = ∑ k, D.s k • (u_k v_kᵀ)` of a matrix `L` from an orthogonal
SVD `D`. -/
theorem MatrixSVD.IsOrthoSVD.eq_sum_vecMulVec {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] {D : MatrixSVD V ι} {L : Matrix V V ℝ} (hD : D.IsOrthoSVD L) :
    L = ∑ k : ι, D.s k • Matrix.vecMulVec (fun i ↦ D.U i k) (fun j ↦ D.V j k) := by
  rw [MatrixSVD.isOrthoSVD_def] at hD
  rcases hD with ⟨_, _, _, _, _, rfl⟩
  ext i j
  rw [MatrixSVD.eval_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  ring

/-- Orthonormal left-singular-vector reconstruction `(∑ k, (u_k ⬝ᵥ x) • u_k) = x`. -/
theorem MatrixSVD.IsOrthoSVD.sum_dotProduct_smul_U {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] {D : MatrixSVD V ι} {L : Matrix V V ℝ} (hD : D.IsOrthoSVD L)
    (x : V → ℝ) :
    ∑ k : ι, ((fun w ↦ D.U w k) ⬝ᵥ x) • (fun w ↦ D.U w k) = x := by
  rw [MatrixSVD.isOrthoSVD_def] at hD
  have hsum := sum_vecMulVec_self_mulVec_eq hD.2.1 x
  rw [Matrix.sum_mulVec] at hsum
  simpa only [vecMulVec_mulVec_eq] using hsum

/-- Orthonormal right-singular-vector reconstruction `(∑ k, (v_k ⬝ᵥ x) • v_k) = x`. -/
theorem MatrixSVD.IsOrthoSVD.sum_dotProduct_smul_V {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] {D : MatrixSVD V ι} {L : Matrix V V ℝ} (hD : D.IsOrthoSVD L)
    (x : V → ℝ) :
    ∑ k : ι, ((fun w ↦ D.V w k) ⬝ᵥ x) • (fun w ↦ D.V w k) = x := by
  rw [MatrixSVD.isOrthoSVD_def] at hD
  have hsum := sum_vecMulVec_self_mulVec_eq hD.2.2.2.1 x
  rw [Matrix.sum_mulVec] at hsum
  simpa only [vecMulVec_mulVec_eq] using hsum

/-- Spectral norm-squared formula `‖L *ᵥ x‖₂² = ∑ k, σ_k² (v_k ⬝ᵥ x)²` (Appendix
, eq. ). -/
theorem MatrixSVD.IsOrthoSVD.l2Norm_mulVec_sq {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] {D : MatrixSVD V ι} {L : Matrix V V ℝ} (hD : D.IsOrthoSVD L)
    (x : V → ℝ) :
    l2Norm (L *ᵥ x) ^ 2 = ∑ k : ι, D.s k ^ 2 * ((fun j ↦ D.V j k) ⬝ᵥ x) ^ 2 := by
  rw [MatrixSVD.isOrthoSVD_def] at hD
  rcases hD with ⟨hUtU, _, _, _, _, hL⟩
  rw [hL, MatrixSVD.eval_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    l2Norm_mulVec_of_transpose_mul hUtU, l2Norm_sq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.mulVec_diagonal, mul_pow]
  have hdot : (D.Vᵀ *ᵥ x) k = (fun j ↦ D.V j k) ⬝ᵥ x := by
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [hdot]

/-- Transpose spectral norm-squared formula `‖Lᵀ *ᵥ x‖₂² = ∑ k, σ_k² (u_k ⬝ᵥ x)²` (Appendix
, eq. ). -/
theorem MatrixSVD.IsOrthoSVD.l2Norm_transpose_mulVec_sq {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] {D : MatrixSVD V ι} {L : Matrix V V ℝ} (hD : D.IsOrthoSVD L)
    (x : V → ℝ) :
    l2Norm (Lᵀ *ᵥ x) ^ 2 = ∑ k : ι, D.s k ^ 2 * ((fun i ↦ D.U i k) ⬝ᵥ x) ^ 2 := by
  rw [MatrixSVD.isOrthoSVD_def] at hD
  rcases hD with ⟨hUtU, hUUt, hVtV, hVVt, hs_nn, hL⟩
  have hT : (⟨D.V, D.s, D.U⟩ : MatrixSVD V ι).IsOrthoSVD Lᵀ := by
    rw [MatrixSVD.isOrthoSVD_def]
    refine ⟨hVtV, hVVt, hUtU, hUUt, hs_nn, ?_⟩
    rw [hL, MatrixSVD.eval_def, MatrixSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  exact hT.l2Norm_mulVec_sq x

end RankOneAndOrthogonal

/-! ### 2. Exact Inversion and Parseval Identities for $\mathcal{F}_\square$ -/

section InversionAndParseval

/-- Exact left-inversion `svdInvGFT U V (svdGFT U V x) = x` whenever `U * Uᵀ = 1` and
`V * Vᵀ = 1`. -/
theorem svdInvGFT_svdGFT {W ι : Type*} [Fintype W] [DecidableEq W] [Fintype ι]
    {U V : Matrix W ι ℝ} (hU : U * Uᵀ = 1) (hV : V * Vᵀ = 1) (x : W → ℝ) :
    svdInvGFT U V (svdGFT U V x) = x := by
  rw [svdInvGFT_def, svdGFT_def]
  have hz₁ :
      (1 / 2 : ℝ) • ((U + V)ᵀ *ᵥ x) + (1 / 2 : ℝ) • ((U - V)ᵀ *ᵥ x) = Uᵀ *ᵥ x := by
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.add_apply, Matrix.sub_apply]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    ring
  have hz₂ :
      (1 / 2 : ℝ) • ((U + V)ᵀ *ᵥ x) - (1 / 2 : ℝ) • ((U - V)ᵀ *ᵥ x) = Vᵀ *ᵥ x := by
    ext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.add_apply, Matrix.sub_apply]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    ring
  rw [hz₁, hz₂, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hU, hV, Matrix.one_mulVec,
    ← two_smul ℝ x, smul_smul]
  norm_num

/-- Exact inversion `invGftBox D (gftBox D x) = x` for $\mathcal{F}_\square$. -/
theorem invGftBox_gftBox {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    [DecidableEq V₂] [Fintype ι] [DecidableEq ι] {D : MatrixSVD (V₁ × V₂) ι}
    {L : Matrix (V₁ × V₂) (V₁ × V₂) ℝ} (hD : D.IsOrthoSVD L) (x : V₁ × V₂ → ℝ) :
    invGftBox D (gftBox D x) = x := by
  rw [MatrixSVD.isOrthoSVD_def] at hD
  rw [invGftBox_def, gftBox_def]
  exact svdInvGFT_svdGFT hD.2.1 hD.2.2.2.1 x

/-- Parseval's identity in squared $\ell_2$-norm form for `svdGFT` whenever `U * Uᵀ = 1` and
`V * Vᵀ = 1`. -/
theorem l2Norm_svdGFT_sq {W ι : Type*} [Fintype W] [DecidableEq W] [Fintype ι]
    {U V : Matrix W ι ℝ} (hU : U * Uᵀ = 1) (hV : V * Vᵀ = 1) (x : W → ℝ) :
    l2Norm (svdGFT U V x).1 ^ 2 + l2Norm (svdGFT U V x).2 ^ 2 = l2Norm x ^ 2 := by
  have h1 : (svdGFT U V x).1 = (1 / 2 : ℝ) • (Uᵀ *ᵥ x + Vᵀ *ᵥ x) := by
    ext k
    simp only [svdGFT_fst_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct, Matrix.transpose_apply]
    rw [← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    ring
  have h2 : (svdGFT U V x).2 = (1 / 2 : ℝ) • (Uᵀ *ᵥ x - Vᵀ *ᵥ x) := by
    ext k
    simp only [svdGFT_snd_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct, Matrix.transpose_apply]
    rw [← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    ring
  rw [h1, h2, l2Norm_smul, l2Norm_smul]
  have hpar := l2Norm_add_sq_add_sub_sq (Uᵀ *ᵥ x) (Vᵀ *ᵥ x)
  rw [l2Norm_transpose_mulVec_of_mul_transpose hU x,
    l2Norm_transpose_mulVec_of_mul_transpose hV x] at hpar
  norm_num [mul_pow]
  linarith

/-- Parseval's identity `‖svdGFT U V x‖₂ = ‖x‖₂` whenever `U * Uᵀ = 1` and `V * Vᵀ = 1`. -/
theorem l2Norm_svdGFT {W ι : Type*} [Fintype W] [DecidableEq W] [Fintype ι]
    {U V : Matrix W ι ℝ} (hU : U * Uᵀ = 1) (hV : V * Vᵀ = 1) (x : W → ℝ) :
    l2Norm (Sum.elim (svdGFT U V x).1 (svdGFT U V x).2) = l2Norm x := by
  rw [l2Norm_sumElim, l2Norm_svdGFT_sq hU hV x, Real.sqrt_sq (l2Norm_nonneg x)]

/-- Stacked `Fin (N + N) → ℝ` Parseval identity for `svdGFT` whenever `U * Uᵀ = 1` and
`V * Vᵀ = 1`. -/
theorem l2Norm_svdGFT_finAppend {W : Type*} {N : ℕ} [Fintype W] [DecidableEq W]
    {U V : Matrix W (Fin N) ℝ} (hU : U * Uᵀ = 1) (hV : V * Vᵀ = 1) (x : W → ℝ) :
    l2Norm (Fin.append (svdGFT U V x).1 (svdGFT U V x).2) = l2Norm x := by
  rw [l2Norm_finAppend, l2Norm_svdGFT_sq hU hV x, Real.sqrt_sq (l2Norm_nonneg x)]

/-- Parseval's identity in squared $\ell_2$-norm form for $\mathcal{F}_\square$. -/
theorem l2Norm_gftBox_sq {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    [DecidableEq V₂] [Fintype ι] [DecidableEq ι] {D : MatrixSVD (V₁ × V₂) ι}
    {L : Matrix (V₁ × V₂) (V₁ × V₂) ℝ} (hD : D.IsOrthoSVD L) (x : V₁ × V₂ → ℝ) :
    l2Norm (gftBox D x).1 ^ 2 + l2Norm (gftBox D x).2 ^ 2 = l2Norm x ^ 2 := by
  rw [MatrixSVD.isOrthoSVD_def] at hD
  rw [gftBox_def]
  exact l2Norm_svdGFT_sq hD.2.1 hD.2.2.2.1 x

/-- Parseval's identity `‖gftBox D x‖₂ = ‖x‖₂` for $\mathcal{F}_\square$. -/
theorem l2Norm_gftBox {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    [DecidableEq V₂] [Fintype ι] [DecidableEq ι] {D : MatrixSVD (V₁ × V₂) ι}
    {L : Matrix (V₁ × V₂) (V₁ × V₂) ℝ} (hD : D.IsOrthoSVD L) (x : V₁ × V₂ → ℝ) :
    l2Norm (Sum.elim (gftBox D x).1 (gftBox D x).2) = l2Norm x := by
  rw [MatrixSVD.isOrthoSVD_def] at hD
  rw [gftBox_def]
  exact l2Norm_svdGFT hD.2.1 hD.2.2.2.1 x

/-- Stacked `Fin (N + N) → ℝ` Parseval identity for $\mathcal{F}_\square$. -/
theorem l2Norm_gftBox_finAppend {V₁ V₂ : Type*} {N : ℕ} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {D : MatrixSVD (V₁ × V₂) (Fin N)}
    {L : Matrix (V₁ × V₂) (V₁ × V₂) ℝ} (hD : D.IsOrthoSVD L) (x : V₁ × V₂ → ℝ) :
    l2Norm (Fin.append (gftBox D x).1 (gftBox D x).2) = l2Norm x := by
  rw [MatrixSVD.isOrthoSVD_def] at hD
  rw [gftBox_def]
  exact l2Norm_svdGFT_finAppend hD.2.1 hD.2.2.2.1 x

end InversionAndParseval

/-! ### 3. Low-Frequency Approximation Bound (Theorem 2.2 / Appendix A) -/

section BandlimitingTheorem22

/-- Rank-one projector representation of the low-frequency component $\mathbf{x}_{M,\square}$. -/
theorem lowFreqBox_eq_sum_vecMulVec {W : Type*} {N : ℕ} [Fintype W] (D : MatrixSVD W (Fin N))
    (M : ℕ) (x : W → ℝ) :
    lowFreqBox D M x =
      (1 / 2 : ℝ) • ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.1 < M),
        (Matrix.vecMulVec (fun w ↦ D.U w k) (fun w ↦ D.U w k) +
          Matrix.vecMulVec (fun w ↦ D.V w k) (fun w ↦ D.V w k)) *ᵥ x := by
  rw [lowFreqBox_def]
  dsimp only
  refine congrArg ((1 / 2 : ℝ) • ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  have hzU : (svdGFT D.U D.V x).1 k + (svdGFT D.U D.V x).2 k = (fun w ↦ D.U w k) ⬝ᵥ x := by
    simp only [svdGFT_fst_apply, svdGFT_snd_apply, dotProduct]
    rw [← mul_add, ← Finset.sum_add_distrib]
    have hsum : ∑ w : W, ((D.U w k + D.V w k) * x w + (D.U w k - D.V w k) * x w) =
        2 * ∑ w : W, D.U w k * x w := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      ring
    rw [hsum]
    ring
  have hzV : (svdGFT D.U D.V x).1 k - (svdGFT D.U D.V x).2 k = (fun w ↦ D.V w k) ⬝ᵥ x := by
    simp only [svdGFT_fst_apply, svdGFT_snd_apply, dotProduct]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hsum : ∑ w : W, ((D.U w k + D.V w k) * x w - (D.U w k - D.V w k) * x w) =
        2 * ∑ w : W, D.V w k * x w := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      ring
    rw [hsum]
    ring
  rw [hzU, hzV, Matrix.add_mulVec, vecMulVec_mulVec_eq, vecMulVec_mulVec_eq]

/-- Matrix-reshape form of the low-frequency representation $\mathbf{x}_{M,\square}$. -/
theorem lowFreqBox_vecLinearEquiv {V₁ V₂ : Type*} {N : ℕ} [Fintype V₁] [Fintype V₂]
    (D : MatrixSVD (V₁ × V₂) (Fin N)) (M : ℕ) (X : Matrix V₂ V₁ ℝ) :
    (Matrix.vecLinearEquiv ℝ V₂ V₁).symm (lowFreqBox D M X.vec) =
      (Matrix.vecLinearEquiv ℝ V₂ V₁).symm
        ((1 / 2 : ℝ) • ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.1 < M),
          (Matrix.vecMulVec (fun uv ↦ D.U uv k) (fun uv ↦ D.U uv k) +
            Matrix.vecMulVec (fun uv ↦ D.V uv k) (fun uv ↦ D.V uv k)) *ᵥ X.vec) := by
  rw [lowFreqBox_eq_sum_vecMulVec]

/-- Vectorized matrix-reshape form of the low-frequency representation $\mathbf{x}_{M,\square}$. -/
theorem lowFreqBox_vec {V₁ V₂ : Type*} {N : ℕ} [Fintype V₁] [Fintype V₂]
    (D : MatrixSVD (V₁ × V₂) (Fin N)) (M : ℕ) (X : Matrix V₂ V₁ ℝ) :
    lowFreqBox D M X.vec =
      ((Matrix.vecLinearEquiv ℝ V₂ V₁).symm
        ((1 / 2 : ℝ) • ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.1 < M),
          (Matrix.vecMulVec (fun uv ↦ D.U uv k) (fun uv ↦ D.U uv k) +
            Matrix.vecMulVec (fun uv ↦ D.V uv k) (fun uv ↦ D.V uv k)) *ᵥ X.vec)).vec := by
  rw [lowFreqBox_eq_sum_vecMulVec, ← Matrix.coe_vecLinearEquiv]
  exact ((Matrix.vecLinearEquiv ℝ V₂ V₁).apply_symm_apply _).symm

/-- Full-bandwidth projection equals the identity: `lowFreqBox D N x = x` for any orthogonal SVD
`D`. -/
theorem lowFreqBox_full {W : Type*} {N : ℕ} [Fintype W] [DecidableEq W]
    {D : MatrixSVD W (Fin N)} {L : Matrix W W ℝ} (hD : D.IsOrthoSVD L) (x : W → ℝ) :
    lowFreqBox D N x = x := by
  rw [lowFreqBox_eq_sum_vecMulVec]
  have hfilt : Finset.univ.filter (fun k : Fin N ↦ k.1 < N) = Finset.univ := by
    ext k
    simp
  rw [hfilt]
  simp_rw [Matrix.add_mulVec, vecMulVec_mulVec_eq]
  rw [Finset.sum_add_distrib, hD.sum_dotProduct_smul_U x, hD.sum_dotProduct_smul_V x,
    ← two_smul ℝ x, smul_smul]
  norm_num

private lemma sub_lowFreqBox_eq_highFreq_sum {W : Type*} {N : ℕ} [Fintype W] [DecidableEq W]
    {D : MatrixSVD W (Fin N)} {L : Matrix W W ℝ} (hD : D.IsOrthoSVD L) (M : ℕ) (x : W → ℝ) :
    x - lowFreqBox D M x =
      (1 / 2 : ℝ) •
        ((∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ M ≤ k.1),
            ((fun w ↦ D.U w k) ⬝ᵥ x) • (fun w ↦ D.U w k)) +
          ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ M ≤ k.1),
            ((fun w ↦ D.V w k) ⬝ᵥ x) • (fun w ↦ D.V w k)) := by
  have hxU := hD.sum_dotProduct_smul_U x
  have hxV := hD.sum_dotProduct_smul_V x
  have hx : x = (1 / 2 : ℝ) •
      (∑ k : Fin N, (((fun w ↦ D.U w k) ⬝ᵥ x) • (fun w ↦ D.U w k) +
        ((fun w ↦ D.V w k) ⬝ᵥ x) • (fun w ↦ D.V w k))) := by
    rw [Finset.sum_add_distrib, hxU, hxV, ← two_smul ℝ x, smul_smul]
    norm_num
  have hlow : lowFreqBox D M x = (1 / 2 : ℝ) •
      (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.1 < M),
        (((fun w ↦ D.U w k) ⬝ᵥ x) • (fun w ↦ D.U w k) +
          ((fun w ↦ D.V w k) ⬝ᵥ x) • (fun w ↦ D.V w k))) := by
    rw [lowFreqBox_eq_sum_vecMulVec]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.add_mulVec, vecMulVec_mulVec_eq, vecMulVec_mulVec_eq]
  rw [hlow]
  conv_lhs => arg 1; rw [hx]
  rw [← smul_sub]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
    (fun k ↦ k.1 < M) (fun k ↦
      ((fun w ↦ D.U w k) ⬝ᵥ x) • (fun w ↦ D.U w k) +
        ((fun w ↦ D.V w k) ⬝ᵥ x) • (fun w ↦ D.V w k))
  have hnot : (Finset.univ.filter (fun k : Fin N ↦ ¬ k.1 < M)) =
      Finset.univ.filter (fun k : Fin N ↦ M ≤ k.1) := by
    ext k; simp [not_lt]
  rw [hnot] at hsplit
  rw [← hsplit, add_sub_cancel_left, Finset.sum_add_distrib]

/-- Unconditional multiplicative form of Theorem  (first
inequality): `2 * σ_{M-1} * ‖x - x_{M,□}‖₂ ≤ ‖L *ᵥ x‖₂ + ‖Lᵀ *ᵥ x‖₂` for all `1 ≤ M ≤ N`. -/
theorem l2Norm_sub_lowFreqBox_le_mul {W : Type*} {N : ℕ} [Fintype W] [DecidableEq W]
    {L : Matrix W W ℝ} {D : MatrixSVD W (Fin N)} (hD : D.IsAscSVD L) {M : ℕ} (hM₁ : 1 ≤ M)
    (hMN : M ≤ N) (x : W → ℝ) :
    2 * D.s ⟨M - 1, by omega⟩ * l2Norm (x - lowFreqBox D M x) ≤
      l2Norm (L *ᵥ x) + l2Norm (Lᵀ *ᵥ x) := by
  have hOrtho : D.IsOrthoSVD L := (MatrixSVD.isAscSVD_def D L).mp hD |>.1
  have hMono : Monotone D.s := (MatrixSVD.isAscSVD_def D L).mp hD |>.2
  have hOrtho' := hOrtho
  rw [MatrixSVD.isOrthoSVD_def] at hOrtho'
  rcases hOrtho' with ⟨hUtU, _, hVtV, _, hs_nn, _⟩
  let S : Finset (Fin N) := Finset.univ.filter (fun k : Fin N ↦ M ≤ k.1)
  let k₀ : Fin N := ⟨M - 1, by omega⟩
  let yU : W → ℝ := ∑ k ∈ S, ((fun w ↦ D.U w k) ⬝ᵥ x) • (fun w ↦ D.U w k)
  let yV : W → ℝ := ∑ k ∈ S, ((fun w ↦ D.V w k) ⬝ᵥ x) • (fun w ↦ D.V w k)
  have hdiff : l2Norm (x - lowFreqBox D M x) ≤ (1 / 2 : ℝ) * (l2Norm yU + l2Norm yV) := by
    rw [sub_lowFreqBox_eq_highFreq_sum hOrtho M x, l2Norm_smul]
    have habs : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rw [habs]
    exact mul_le_mul_of_nonneg_left (l2Norm_add_le yU yV) (by norm_num)
  have hboundU : D.s k₀ * l2Norm yU ≤ l2Norm (Lᵀ *ᵥ x) := by
    have hsq : (D.s k₀ * l2Norm yU) ^ 2 ≤ l2Norm (Lᵀ *ᵥ x) ^ 2 := by
      rw [mul_pow, l2Norm_sum_col_smul_sq hUtU S, hOrtho.l2Norm_transpose_mulVec_sq x,
        Finset.mul_sum]
      calc
        ∑ k ∈ S, D.s k₀ ^ 2 * ((fun w ↦ D.U w k) ⬝ᵥ x) ^ 2
            ≤ ∑ k ∈ S, D.s k ^ 2 * ((fun w ↦ D.U w k) ⬝ᵥ x) ^ 2 := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hkM : M ≤ k.1 := (Finset.mem_filter.mp hk).2
              have hle : k₀ ≤ k := Fin.mk_le_mk.mpr (by omega)
              have hsle : D.s k₀ ^ 2 ≤ D.s k ^ 2 :=
                pow_le_pow_left₀ (hs_nn k₀) (hMono hle) 2
              exact mul_le_mul_of_nonneg_right hsle (sq_nonneg _)
        _ ≤ ∑ k : Fin N, D.s k ^ 2 * ((fun w ↦ D.U w k) ⬝ᵥ x) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun k ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    exact (abs_le_of_sq_le_sq' hsq (l2Norm_nonneg _)).2
  have hboundV : D.s k₀ * l2Norm yV ≤ l2Norm (L *ᵥ x) := by
    have hsq : (D.s k₀ * l2Norm yV) ^ 2 ≤ l2Norm (L *ᵥ x) ^ 2 := by
      rw [mul_pow, l2Norm_sum_col_smul_sq hVtV S, hOrtho.l2Norm_mulVec_sq x, Finset.mul_sum]
      calc
        ∑ k ∈ S, D.s k₀ ^ 2 * ((fun w ↦ D.V w k) ⬝ᵥ x) ^ 2
            ≤ ∑ k ∈ S, D.s k ^ 2 * ((fun w ↦ D.V w k) ⬝ᵥ x) ^ 2 := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hkM : M ≤ k.1 := (Finset.mem_filter.mp hk).2
              have hle : k₀ ≤ k := Fin.mk_le_mk.mpr (by omega)
              have hsle : D.s k₀ ^ 2 ≤ D.s k ^ 2 :=
                pow_le_pow_left₀ (hs_nn k₀) (hMono hle) 2
              exact mul_le_mul_of_nonneg_right hsle (sq_nonneg _)
        _ ≤ ∑ k : Fin N, D.s k ^ 2 * ((fun w ↦ D.V w k) ⬝ᵥ x) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun k ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    exact (abs_le_of_sq_le_sq' hsq (l2Norm_nonneg _)).2
  have hs0 : 0 ≤ D.s k₀ := hs_nn k₀
  nlinarith

/-- Theorem  (first inequality): under `0 < σ_{M-1}`,
`‖x - x_{M,□}‖₂ ≤ (1 / (2 * σ_{M-1})) * (‖L *ᵥ x‖₂ + ‖Lᵀ *ᵥ x‖₂)`. -/
theorem l2Norm_sub_lowFreqBox_le {W : Type*} {N : ℕ} [Fintype W] [DecidableEq W]
    {L : Matrix W W ℝ} {D : MatrixSVD W (Fin N)} (hD : D.IsAscSVD L) {M : ℕ} (hM₁ : 1 ≤ M)
    (hMN : M ≤ N) (hσ : 0 < D.s ⟨M - 1, by omega⟩) (x : W → ℝ) :
    l2Norm (x - lowFreqBox D M x) ≤
      (1 / (2 * D.s ⟨M - 1, by omega⟩)) * (l2Norm (L *ᵥ x) + l2Norm (Lᵀ *ᵥ x)) := by
  have hmul := l2Norm_sub_lowFreqBox_le_mul hD hM₁ hMN x
  rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

/-- Unconditional multiplicative form of Theorem  for a Kronecker-sum
Laplacian `L₁ ⊗ₖ 1 + 1 ⊗ₖ L₂`, including both inequalities of the theorem. -/
theorem l2Norm_sub_lowFreqBox_le_kronecker_mul {V₁ V₂ : Type*} {N : ℕ} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {L₁ : Matrix V₁ V₁ ℝ} {L₂ : Matrix V₂ V₂ ℝ}
    {D : MatrixSVD (V₁ × V₂) (Fin N)} (hD : D.IsAscSVD (Matrix.kroneckerSum L₁ L₂))
    {M : ℕ} (hM₁ : 1 ≤ M) (hMN : M ≤ N) (x : V₁ × V₂ → ℝ) :
    2 * D.s ⟨M - 1, by omega⟩ * l2Norm (x - lowFreqBox D M x) ≤
        l2Norm (Matrix.kroneckerSum L₁ L₂ *ᵥ x) +
          l2Norm ((Matrix.kroneckerSum L₁ L₂)ᵀ *ᵥ x) ∧
      l2Norm (Matrix.kroneckerSum L₁ L₂ *ᵥ x) +
          l2Norm ((Matrix.kroneckerSum L₁ L₂)ᵀ *ᵥ x) ≤
        l2Norm ((L₁ ⊗ₖ (1 : Matrix V₂ V₂ ℝ)) *ᵥ x) +
          l2Norm ((L₁ᵀ ⊗ₖ (1 : Matrix V₂ V₂ ℝ)) *ᵥ x) +
          l2Norm (((1 : Matrix V₁ V₁ ℝ) ⊗ₖ L₂) *ᵥ x) +
          l2Norm (((1 : Matrix V₁ V₁ ℝ) ⊗ₖ L₂ᵀ) *ᵥ x) := by
  refine ⟨l2Norm_sub_lowFreqBox_le_mul hD hM₁ hMN x, ?_⟩
  have hsum : Matrix.kroneckerSum L₁ L₂ *ᵥ x =
      (L₁ ⊗ₖ (1 : Matrix V₂ V₂ ℝ)) *ᵥ x + ((1 : Matrix V₁ V₁ ℝ) ⊗ₖ L₂) *ᵥ x := by
    rw [Matrix.kroneckerSum_def, Matrix.add_mulVec]
  have hsumT : (Matrix.kroneckerSum L₁ L₂)ᵀ *ᵥ x =
      (L₁ᵀ ⊗ₖ (1 : Matrix V₂ V₂ ℝ)) *ᵥ x + ((1 : Matrix V₁ V₁ ℝ) ⊗ₖ L₂ᵀ) *ᵥ x := by
    rw [Matrix.transpose_kroneckerSum, Matrix.kroneckerSum_def, Matrix.add_mulVec]
  have h1 : l2Norm (Matrix.kroneckerSum L₁ L₂ *ᵥ x) ≤
      l2Norm ((L₁ ⊗ₖ (1 : Matrix V₂ V₂ ℝ)) *ᵥ x) +
        l2Norm (((1 : Matrix V₁ V₁ ℝ) ⊗ₖ L₂) *ᵥ x) := by
    rw [hsum]
    exact l2Norm_add_le _ _
  have h2 : l2Norm ((Matrix.kroneckerSum L₁ L₂)ᵀ *ᵥ x) ≤
      l2Norm ((L₁ᵀ ⊗ₖ (1 : Matrix V₂ V₂ ℝ)) *ᵥ x) +
        l2Norm (((1 : Matrix V₁ V₁ ℝ) ⊗ₖ L₂ᵀ) *ᵥ x) := by
    rw [hsumT]
    exact l2Norm_add_le _ _
  linarith

/-- Theorem  (both chained inequalities) for a Kronecker-sum
Laplacian `L₁ ⊗ₖ 1 + 1 ⊗ₖ L₂` under `0 < σ_{M-1}`. -/
theorem l2Norm_sub_lowFreqBox_le_kronecker {V₁ V₂ : Type*} {N : ℕ} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {L₁ : Matrix V₁ V₁ ℝ} {L₂ : Matrix V₂ V₂ ℝ}
    {D : MatrixSVD (V₁ × V₂) (Fin N)} (hD : D.IsAscSVD (Matrix.kroneckerSum L₁ L₂))
    {M : ℕ} (hM₁ : 1 ≤ M) (hMN : M ≤ N) (hσ : 0 < D.s ⟨M - 1, by omega⟩) (x : V₁ × V₂ → ℝ) :
    l2Norm (x - lowFreqBox D M x) ≤
        (1 / (2 * D.s ⟨M - 1, by omega⟩)) *
          (l2Norm (Matrix.kroneckerSum L₁ L₂ *ᵥ x) +
            l2Norm ((Matrix.kroneckerSum L₁ L₂)ᵀ *ᵥ x)) ∧
      (1 / (2 * D.s ⟨M - 1, by omega⟩)) *
          (l2Norm (Matrix.kroneckerSum L₁ L₂ *ᵥ x) +
            l2Norm ((Matrix.kroneckerSum L₁ L₂)ᵀ *ᵥ x)) ≤
        (1 / (2 * D.s ⟨M - 1, by omega⟩)) *
          (l2Norm ((L₁ ⊗ₖ (1 : Matrix V₂ V₂ ℝ)) *ᵥ x) +
            l2Norm ((L₁ᵀ ⊗ₖ (1 : Matrix V₂ V₂ ℝ)) *ᵥ x) +
            l2Norm (((1 : Matrix V₁ V₁ ℝ) ⊗ₖ L₂) *ᵥ x) +
            l2Norm (((1 : Matrix V₁ V₁ ℝ) ⊗ₖ L₂ᵀ) *ᵥ x)) := by
  have hchain := l2Norm_sub_lowFreqBox_le_kronecker_mul hD hM₁ hMN x
  refine ⟨l2Norm_sub_lowFreqBox_le hD hM₁ hMN hσ x, ?_⟩
  exact mul_le_mul_of_nonneg_left hchain.2 (by positivity)

/-- Unconditional multiplicative specialization of Theorem  to the
directed Cartesian box product `D₁.boxProd D₂` with in-degree Laplacians `digraphInLaplacian`. -/
theorem l2Norm_sub_lowFreqBox_le_digraph_mul {V₁ V₂ : Type*} {N : ℕ} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    {D : MatrixSVD (V₁ × V₂) (Fin N)}
    (hD : D.IsAscSVD (digraphInLaplacian (D₁.boxProd D₂)))
    {M : ℕ} (hM₁ : 1 ≤ M) (hMN : M ≤ N) (x : V₁ × V₂ → ℝ) :
    let L₁ := digraphInLaplacian D₁
    let L₂ := digraphInLaplacian D₂
    let Lbox := digraphInLaplacian (D₁.boxProd D₂)
    2 * D.s ⟨M - 1, by omega⟩ * l2Norm (x - lowFreqBox D M x) ≤
        l2Norm (Lbox *ᵥ x) + l2Norm (Lboxᵀ *ᵥ x) ∧
      l2Norm (Lbox *ᵥ x) + l2Norm (Lboxᵀ *ᵥ x) ≤
        l2Norm ((L₁ ⊗ₖ (1 : Matrix V₂ V₂ ℝ)) *ᵥ x) +
          l2Norm ((L₁ᵀ ⊗ₖ (1 : Matrix V₂ V₂ ℝ)) *ᵥ x) +
          l2Norm (((1 : Matrix V₁ V₁ ℝ) ⊗ₖ L₂) *ᵥ x) +
          l2Norm (((1 : Matrix V₁ V₁ ℝ) ⊗ₖ L₂ᵀ) *ᵥ x) := by
  have hD' : D.IsAscSVD (Matrix.kroneckerSum (digraphInLaplacian D₁) (digraphInLaplacian D₂)) := by
    rwa [← digraphInLaplacian_boxProd]
  simpa only [digraphInLaplacian_boxProd] using
    l2Norm_sub_lowFreqBox_le_kronecker_mul hD' hM₁ hMN x

/-- Specialization of Theorem  to the directed Cartesian box product
`D₁.boxProd D₂` with in-degree Laplacians `digraphInLaplacian`, under `0 < σ_{M-1}`. -/
theorem l2Norm_sub_lowFreqBox_le_digraph {V₁ V₂ : Type*} {N : ℕ} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    {D : MatrixSVD (V₁ × V₂) (Fin N)}
    (hD : D.IsAscSVD (digraphInLaplacian (D₁.boxProd D₂)))
    {M : ℕ} (hM₁ : 1 ≤ M) (hMN : M ≤ N) (hσ : 0 < D.s ⟨M - 1, by omega⟩) (x : V₁ × V₂ → ℝ) :
    let L₁ := digraphInLaplacian D₁
    let L₂ := digraphInLaplacian D₂
    let Lbox := digraphInLaplacian (D₁.boxProd D₂)
    l2Norm (x - lowFreqBox D M x) ≤
        (1 / (2 * D.s ⟨M - 1, by omega⟩)) * (l2Norm (Lbox *ᵥ x) + l2Norm (Lboxᵀ *ᵥ x)) ∧
      (1 / (2 * D.s ⟨M - 1, by omega⟩)) * (l2Norm (Lbox *ᵥ x) + l2Norm (Lboxᵀ *ᵥ x)) ≤
        (1 / (2 * D.s ⟨M - 1, by omega⟩)) *
          (l2Norm ((L₁ ⊗ₖ (1 : Matrix V₂ V₂ ℝ)) *ᵥ x) +
            l2Norm ((L₁ᵀ ⊗ₖ (1 : Matrix V₂ V₂ ℝ)) *ᵥ x) +
            l2Norm (((1 : Matrix V₁ V₁ ℝ) ⊗ₖ L₂) *ᵥ x) +
            l2Norm (((1 : Matrix V₁ V₁ ℝ) ⊗ₖ L₂ᵀ) *ᵥ x)) := by
  have hD' : D.IsAscSVD (Matrix.kroneckerSum (digraphInLaplacian D₁) (digraphInLaplacian D₂)) := by
    rwa [← digraphInLaplacian_boxProd]
  simpa only [digraphInLaplacian_boxProd] using
    l2Norm_sub_lowFreqBox_le_kronecker hD' hM₁ hMN hσ x

end BandlimitingTheorem22

end Papers.arxiv_2209_01336
