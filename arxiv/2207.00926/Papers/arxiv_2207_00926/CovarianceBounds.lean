module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Mei, Tao Yu, Yuan Jiang, "Asymptotic
   Uncertainty of False Discovery Proportion", arXiv:2207.00926,
   https://arxiv.org/abs/2207.00926. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00926.Setup
public import Papers.arxiv_2207_00926.Moments
public import Papers.arxiv_2207_00926.CovarianceSigns
public import Papers.arxiv_2207_00926.BivariateExpansions
public import Papers.arxiv_2207_00926.CumulantMoments

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# PSD Cross-Block Frobenius Bounds and Pairwise Covariance Bounds (`arXiv:2207.00926v1`)

This module establishes the matrix-analytic and second-moment bounds used in Lemma 5
(`\label{lem-7}` of `Supp.tex:580-802`):

1. **PSD sign-conjugation Frobenius bound** (`sum_H0_H1_sq_le`, `sum_offDiag_H0_H1_sq_le`):
   for any `Sigma.PosSemidef`, positivity of $\mathrm{tr}(S \Sigma S \Sigma)$ with diagonal sign
   matrix $S = \pm 1$ on $\mathcal{H}_0 / \mathcal{H}_1$ yields
   $2 \sum_{i \in \mathcal{H}_0, j \in \mathcal{H}_1} \sigma_{ij}^2 \le
   \sum_{i,j \in \mathcal{H}_0} \sigma_{ij}^2 + \sum_{i,j \in \mathcal{H}_1} \sigma_{ij}^2$.
   Combined with `(Cond-2)` and $p_0 \ge c_0 p$, this controls all off-diagonal $\sigma_{ij}^2$
   on $\mathcal{H}_1 \times \mathcal{H}_1$ and all of $[p] \times [p]$ by
   $O(\sum_{i \ne j \in \mathcal{H}_0} \sigma_{ij}^2 + p_0)$.
2. **Pairwise covariance and null-count variance bounds**: `abs_covTest_general_le`,
   `abs_covTest_H0_le`, and `variance_VCount_le`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology Matrix Finset

namespace Papers.arxiv_2207_00926

/-! ### Positive Semidefinite Cross-Block Frobenius Bounds -/

section FrobeniusCrossBound

/-- Splitting a double sum over `Fin p` into `H0 μ` and `H1 μ` blocks. -/
theorem sum_univ_split_H0_H1 {p : ℕ} (μ : EuclideanSpace ℝ (Fin p)) (f : Fin p → Fin p → ℝ) :
    (∑ i : Fin p, ∑ j : Fin p, f i j) =
      (∑ i ∈ H0 μ, ∑ j ∈ H0 μ, f i j) + (∑ i ∈ H0 μ, ∑ j ∈ H1 μ, f i j) +
        (∑ i ∈ H1 μ, ∑ j ∈ H0 μ, f i j) + (∑ i ∈ H1 μ, ∑ j ∈ H1 μ, f i j) := by
  have hinner : ∀ i : Fin p,
      (∑ j : Fin p, f i j) = (∑ j ∈ H0 μ, f i j) + (∑ j ∈ H1 μ, f i j) := fun i => by
    rw [← Finset.sum_union (disjoint_H0_H1 μ), H0_union_H1]
  have houter : ∀ g : Fin p → ℝ,
      (∑ i : Fin p, g i) = (∑ i ∈ H0 μ, g i) + (∑ i ∈ H1 μ, g i) := fun g => by
    rw [← Finset.sum_union (disjoint_H0_H1 μ), H0_union_H1]
  simp_rw [hinner]
  rw [houter, Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

/-- PSD sign-conjugation Frobenius bound: for any positive semidefinite matrix `Sigma`,
`2 * ∑_{H0 × H1} Sigma i j ^ 2 ≤ ∑_{H0 × H0} Sigma i j ^ 2 + ∑_{H1 × H1} Sigma i j ^ 2`. -/
theorem sum_H0_H1_sq_le {p : ℕ} (μ : EuclideanSpace ℝ (Fin p))
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hSigma : Sigma.PosSemidef) :
    2 * (∑ i ∈ H0 μ, ∑ j ∈ H1 μ, Sigma i j ^ 2) ≤
      (∑ i ∈ H0 μ, ∑ j ∈ H0 μ, Sigma i j ^ 2) +
        (∑ i ∈ H1 μ, ∑ j ∈ H1 μ, Sigma i j ^ 2) := by
  classical
  let s : Fin p → ℝ := fun k => if k ∈ H0 μ then 1 else -1
  let S : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal s
  let U : Matrix (Fin p) (Fin p) ℝ := hSigma.isHermitian.eigenvectorUnitary
  let lam : Fin p → ℝ := hSigma.isHermitian.eigenvalues
  let D : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal lam
  have hspec : Sigma = U * D * star U := by
    simpa [U, D, lam, Unitary.conjStarAlgAut_apply] using hSigma.isHermitian.spectral_theorem
  let B : Matrix (Fin p) (Fin p) ℝ := star U * S * U
  have hS_herm : S.IsHermitian := Matrix.isHermitian_diagonal_iff.mpr fun _ => star_trivial _
  have hU_star : star U = Uᴴ := Matrix.star_eq_conjTranspose U
  have hB_herm : B.IsHermitian := by
    change (star U * S * U)ᴴ = star U * S * U
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hS_herm.eq, hU_star,
      Matrix.conjTranspose_conjTranspose, mul_assoc]
  have htr_nonneg : 0 ≤ (S * Sigma * S * Sigma).trace := by
    have hcyc : (S * Sigma * S * Sigma).trace = (B * D * B * D).trace := by
      rw [hspec]
      calc (S * (U * D * star U) * S * (U * D * star U)).trace
          = ((S * U * D * star U * S * U * D) * star U).trace := by simp only [mul_assoc]
        _ = (star U * (S * U * D * star U * S * U * D)).trace := Matrix.trace_mul_comm _ _
        _ = (B * D * B * D).trace := by simp only [B, mul_assoc]
    have htr_form : ((B * D) * (B * D)).trace =
        ∑ i : Fin p, ∑ j : Fin p, (B * D) i j * (B * D) j i := by
      simp only [Matrix.trace, Matrix.diag]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_apply]
    rw [hcyc, show B * D * B * D = (B * D) * (B * D) by simp only [mul_assoc], htr_form]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    have hBD1 : (B * D) i j = B i j * lam j := by simp [D]
    have hBD2 : (B * D) j i = B j i * lam i := by simp [D]
    have hsymm : B j i = B i j := by simpa using hB_herm.apply i j
    have hli : 0 ≤ lam i := hSigma.eigenvalues_nonneg i
    have hlj : 0 ≤ lam j := hSigma.eigenvalues_nonneg j
    rw [hBD1, hBD2, hsymm]
    calc (B i j * lam j) * (B i j * lam i) = B i j ^ 2 * (lam i * lam j) := by ring
      _ ≥ 0 := mul_nonneg (sq_nonneg _) (mul_nonneg hli hlj)
  have hsymm_Sig : ∀ i j : Fin p, Sigma j i = Sigma i j := fun i j => by
    simpa using hSigma.isHermitian.apply i j
  have htr_eq : (S * Sigma * S * Sigma).trace =
      (∑ i ∈ H0 μ, ∑ j ∈ H0 μ, Sigma i j ^ 2) +
        (∑ i ∈ H1 μ, ∑ j ∈ H1 μ, Sigma i j ^ 2) -
        2 * (∑ i ∈ H0 μ, ∑ j ∈ H1 μ, Sigma i j ^ 2) := by
    have hmul : (S * Sigma * S * Sigma).trace =
        ∑ i : Fin p, ∑ j : Fin p, s i * s j * Sigma i j ^ 2 := by
      have htr_form : (S * Sigma * S * Sigma).trace =
          ∑ i : Fin p, ∑ j : Fin p, (S * Sigma * S) i j * Sigma j i := by
        simp only [Matrix.trace, Matrix.diag]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mul_apply]
      rw [htr_form]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hSSS : (S * Sigma * S) i j = s i * Sigma i j * s j := by
        simp [S]
      rw [hSSS, hsymm_Sig i j]
      ring
    rw [hmul, sum_univ_split_H0_H1 μ]
    have hs0 : ∀ k ∈ H0 μ, s k = 1 := fun k hk =>
      ite_eq_left_of_eq_true (1 : ℝ) (-1 : ℝ) (eq_true hk)
    have hs1 : ∀ k ∈ H1 μ, s k = -1 := fun k hk =>
      ite_eq_right_of_eq_false (1 : ℝ) (-1 : ℝ)
        (eq_false (Finset.disjoint_right.mp (disjoint_H0_H1 μ) hk))
    have h00 : (∑ i ∈ H0 μ, ∑ j ∈ H0 μ, s i * s j * Sigma i j ^ 2) =
        ∑ i ∈ H0 μ, ∑ j ∈ H0 μ, Sigma i j ^ 2 :=
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
        rw [hs0 i hi, hs0 j hj]; ring
    have h01 : (∑ i ∈ H0 μ, ∑ j ∈ H1 μ, s i * s j * Sigma i j ^ 2) =
        -(∑ i ∈ H0 μ, ∑ j ∈ H1 μ, Sigma i j ^ 2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hs0 i hi, hs1 j hj]; ring
    have h10 : (∑ i ∈ H1 μ, ∑ j ∈ H0 μ, s i * s j * Sigma i j ^ 2) =
        -(∑ i ∈ H0 μ, ∑ j ∈ H1 μ, Sigma i j ^ 2) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hs1 i hi, hs0 j hj, hsymm_Sig i j]; ring
    have h11 : (∑ i ∈ H1 μ, ∑ j ∈ H1 μ, s i * s j * Sigma i j ^ 2) =
        ∑ i ∈ H1 μ, ∑ j ∈ H1 μ, Sigma i j ^ 2 :=
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
        rw [hs1 i hi, hs1 j hj]; ring
    rw [h00, h01, h10, h11]
    ring
  linarith

private lemma sum_block_eq_diag_add_offDiag {p : ℕ} (S : Finset (Fin p))
    (Sigma : Matrix (Fin p) (Fin p) ℝ) (hdiag : ∀ k, Sigma k k = 1) :
    (∑ i ∈ S, ∑ j ∈ S, Sigma i j ^ 2) =
      (#S : ℝ) + ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then Sigma i j ^ 2 else 0 := by
  have hpt : ∀ i ∈ S, (∑ j ∈ S, Sigma i j ^ 2) =
      1 + ∑ j ∈ S, if i ≠ j then Sigma i j ^ 2 else 0 := fun i hi => by
    have hsplit : ∑ j ∈ S, Sigma i j ^ 2 =
        ∑ j ∈ S, ((if j = i then (1 : ℝ) else 0) + if i ≠ j then Sigma i j ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp [hdiag]
      · simp [hij, Ne.symm hij]
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [hi]
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Off-diagonal version of `sum_H0_H1_sq_le` when `Sigma` has unit diagonal. -/
theorem sum_offDiag_H0_H1_sq_le {p : ℕ} (μ : EuclideanSpace ℝ (Fin p))
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hSigma : Sigma.PosSemidef)
    (hdiag : ∀ k, Sigma k k = 1) :
    2 * (∑ i ∈ H0 μ, ∑ j ∈ H1 μ, Sigma i j ^ 2) ≤
      (∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then Sigma i j ^ 2 else 0) +
        (∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then Sigma i j ^ 2 else 0) + (p : ℝ) := by
  have h := sum_H0_H1_sq_le μ hSigma
  rw [sum_block_eq_diag_add_offDiag (H0 μ) Sigma hdiag,
    sum_block_eq_diag_add_offDiag (H1 μ) Sigma hdiag, ← p0_def, ← p1_def] at h
  have hp : (p0 μ : ℝ) + (p1 μ : ℝ) = (p : ℝ) := by exact_mod_cast p0_add_p1 μ
  linarith

/-- Splitting the total off-diagonal Frobenius norm `∑_{i ≠ j} Sigma i j ^ 2` across
`H0 × H0`, `H0 × H1`, `H1 × H0`, and `H1 × H1`. -/
theorem sum_offDiag_all_eq_split {p : ℕ} (μ : EuclideanSpace ℝ (Fin p))
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hSigma : Sigma.PosSemidef) :
    (∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma i j ^ 2 else 0) =
      (∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then Sigma i j ^ 2 else 0) +
        2 * (∑ i ∈ H0 μ, ∑ j ∈ H1 μ, Sigma i j ^ 2) +
        (∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then Sigma i j ^ 2 else 0) := by
  rw [sum_univ_split_H0_H1 μ (fun i j => if i ≠ j then Sigma i j ^ 2 else 0)]
  have h01 : (∑ i ∈ H0 μ, ∑ j ∈ H1 μ, if i ≠ j then Sigma i j ^ 2 else 0) =
      ∑ i ∈ H0 μ, ∑ j ∈ H1 μ, Sigma i j ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hne : i ≠ j := fun he => (Finset.disjoint_left.mp (disjoint_H0_H1 μ) hi) (he ▸ hj)
    simp [hne]
  have h10 : (∑ i ∈ H1 μ, ∑ j ∈ H0 μ, if i ≠ j then Sigma i j ^ 2 else 0) =
      ∑ i ∈ H0 μ, ∑ j ∈ H1 μ, Sigma i j ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ j := fun he => (Finset.disjoint_left.mp (disjoint_H0_H1 μ) hj) (he.symm ▸ hi)
    have hsymm : Sigma j i = Sigma i j := by simpa using hSigma.isHermitian.apply i j
    simp [hne, hsymm]
  rw [h01, h10]
  ring

/-- Bounding `∑_{i ≠ j ∈ H1} Sigma i j ^ 2` by `O(∑_{i ≠ j ∈ H0} Sigma i j ^ 2 + p0)` under
`(Cond-2)` and `c0 * p ≤ p0`. -/
theorem sum_offDiag_H1_sq_le_of_cond2 {p : ℕ} (μ : EuclideanSpace ℝ (Fin p))
    (Sigma : Matrix (Fin p) (Fin p) ℝ) {C c0 : ℝ} (hC : 0 < C) (hc0 : 0 < c0)
    (hp0 : c0 * (p : ℝ) ≤ (p0 μ : ℝ))
    (hcond2 : C * (∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then Sigma i j ^ 2 else 0) ≤
      (∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then Sigma i j ^ 2 else 0) + (p : ℝ)) :
    (∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then Sigma i j ^ 2 else 0) ≤
      (1 / C + 1 / (C * c0)) *
        ((∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then Sigma i j ^ 2 else 0) + (p0 μ : ℝ)) := by
  set S0 := ∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then Sigma i j ^ 2 else 0
  set S1 := ∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then Sigma i j ^ 2 else 0
  have hS0_nn : 0 ≤ S0 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs <;> positivity
  have hp_le : (p : ℝ) ≤ (1 / c0) * (p0 μ : ℝ) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hc0]
    linarith
  have h1 : C * S1 ≤ S0 + (1 / c0) * (p0 μ : ℝ) := hcond2.trans (by linarith)
  have h2 : S1 ≤ (S0 + (1 / c0) * (p0 μ : ℝ)) / C := (le_div_iff₀ hC).mpr (by linarith)
  have h3 : (S0 + (1 / c0) * (p0 μ : ℝ)) / C ≤ (1 / C + 1 / (C * c0)) * (S0 + (p0 μ : ℝ)) := by
    have hp0_nn : (0 : ℝ) ≤ p0 μ := Nat.cast_nonneg _
    have hc1 : (1 / C) ≤ 1 / C + 1 / (C * c0) := le_add_of_nonneg_right (by positivity)
    have hc2 : 1 / (C * c0) ≤ 1 / C + 1 / (C * c0) := le_add_of_nonneg_left (by positivity)
    have hsplit : (S0 + (1 / c0) * (p0 μ : ℝ)) / C =
        (1 / C) * S0 + (1 / (C * c0)) * (p0 μ : ℝ) := by
      field_simp [hC.ne', hc0.ne']
    rw [hsplit, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hc1 hS0_nn)
      (mul_le_mul_of_nonneg_right hc2 hp0_nn)
  exact h2.trans h3

/-- Bounding ALL off-diagonal squared correlations `∑_{i ≠ j} Sigma i j ^ 2` by
`O(∑_{i ≠ j ∈ H0} Sigma i j ^ 2 + p0)` under `Sigma.PosSemidef`, `(Cond-2)`, and `c0 * p ≤ p0`. -/
theorem sum_offDiag_all_sq_le_of_cond2 {p : ℕ} (μ : EuclideanSpace ℝ (Fin p))
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1)
    {C c0 : ℝ} (hC : 0 < C) (hc0 : 0 < c0) (hp0 : c0 * (p : ℝ) ≤ (p0 μ : ℝ))
    (hcond2 : C * (∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then Sigma i j ^ 2 else 0) ≤
      (∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then Sigma i j ^ 2 else 0) + (p : ℝ)) :
    (∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma i j ^ 2 else 0) ≤
      (2 + 2 / C + (1 + 2 / C) / c0) *
        ((∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then Sigma i j ^ 2 else 0) + (p0 μ : ℝ)) := by
  set S0 := ∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then Sigma i j ^ 2 else 0
  set S1 := ∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then Sigma i j ^ 2 else 0
  have hS0_nn : 0 ≤ S0 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs <;> positivity
  have hp0_nn : (0 : ℝ) ≤ p0 μ := Nat.cast_nonneg _
  have hsplit := sum_offDiag_all_eq_split μ hSigma
  have hcross := sum_offDiag_H0_H1_sq_le μ hSigma hdiag
  have hp_le : (p : ℝ) ≤ (1 / c0) * (p0 μ : ℝ) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hc0]
    linarith
  have hS1_le : S1 ≤ (S0 + (1 / c0) * (p0 μ : ℝ)) / C := by
    rw [le_div_iff₀ hC]
    linarith
  have htot : (∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma i j ^ 2 else 0) ≤
      2 * S0 + 2 * S1 + (p : ℝ) := by linarith
  have h1 : 2 * S0 + 2 * S1 + (p : ℝ) ≤
      (2 + 2 / C) * S0 + ((1 + 2 / C) / c0) * (p0 μ : ℝ) := by
    have heq : (2 + 2 / C) * S0 + ((1 + 2 / C) / c0) * (p0 μ : ℝ) =
        2 * S0 + 2 * ((S0 + (1 / c0) * (p0 μ : ℝ)) / C) + (1 / c0) * (p0 μ : ℝ) := by
      field_simp [hC.ne', hc0.ne']
      ring
    rw [heq]
    linarith
  have h2 : (2 + 2 / C) * S0 + ((1 + 2 / C) / c0) * (p0 μ : ℝ) ≤
      (2 + 2 / C + (1 + 2 / C) / c0) * (S0 + (p0 μ : ℝ)) := by
    have hc1 : 2 + 2 / C ≤ 2 + 2 / C + (1 + 2 / C) / c0 := le_add_of_nonneg_right (by positivity)
    have hc2 : (1 + 2 / C) / c0 ≤ 2 + 2 / C + (1 + 2 / C) / c0 :=
      le_add_of_nonneg_left (by positivity)
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hc1 hS0_nn)
      (mul_le_mul_of_nonneg_right hc2 hp0_nn)
  exact htot.trans (h1.trans h2)

end FrobeniusCrossBound

/-! ### Pairwise Covariance and False-Discovery Variance Bounds -/

section PairwiseCovarianceBounds

/-- Pointwise bound on `|covTest t μ Sigma i j|` for arbitrary `i, j`. -/
theorem abs_covTest_general_le {p : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    {μ : EuclideanSpace ℝ (Fin p)} {Sigma : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1) (i j : Fin p) :
    |covTest t μ Sigma i j| ≤
      dCoef1Bound ^ 2 * (if i ∈ H1 μ ∧ j ∈ H1 μ then |Sigma i j| else 0) +
        ((1 / 2 : ℝ) * dCoef2Bound ^ 2 + (1 / 6 : ℝ) * dCoef3Bound ^ 2 +
          bivariateExpandConst) * Sigma i j ^ 2 := by
  have hrem := lem4_general ht (μ := μ) hSigma hdiag i j
  have hs_le : |Sigma i j| ≤ 1 := abs_sigma_le_one hSigma hdiag i j
  have hs3 : |Sigma i j ^ 3| ≤ Sigma i j ^ 2 := by
    rw [abs_pow]
    calc |Sigma i j| ^ 3 = |Sigma i j| ^ 2 * |Sigma i j| := by ring
      _ ≤ |Sigma i j| ^ 2 * 1 := mul_le_mul_of_nonneg_left hs_le (sq_nonneg _)
      _ = Sigma i j ^ 2 := by rw [mul_one, sq_abs]
  have hs4 : Sigma i j ^ 4 ≤ Sigma i j ^ 2 := by
    have hsq : Sigma i j ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (Sigma i j)]
    nlinarith [sq_nonneg (Sigma i j)]
  have happrox : |bivariateCovApprox (μ i) (μ j) t (Sigma i j)| ≤
      dCoef1Bound ^ 2 * (if i ∈ H1 μ ∧ j ∈ H1 μ then |Sigma i j| else 0) +
        ((1 / 2 : ℝ) * dCoef2Bound ^ 2 + (1 / 6 : ℝ) * dCoef3Bound ^ 2) * Sigma i j ^ 2 := by
    rw [bivariateCovApprox_def]
    set t1 := (Ccoef t (μ i) 1 - Ccoef (2 - t) (μ i) 1) *
      (Ccoef t (μ j) 1 - Ccoef (2 - t) (μ j) 1) * Sigma i j
    set t2 := (1 / 2 : ℝ) * (Ccoef t (μ i) 2 - Ccoef (2 - t) (μ i) 2) *
      (Ccoef t (μ j) 2 - Ccoef (2 - t) (μ j) 2) * Sigma i j ^ 2
    set t3 := (1 / 6 : ℝ) * (Ccoef t (μ i) 3 - Ccoef (2 - t) (μ i) 3) *
      (Ccoef t (μ j) 3 - Ccoef (2 - t) (μ j) 3) * Sigma i j ^ 3
    have ht1 : |t1| ≤ dCoef1Bound ^ 2 * (if i ∈ H1 μ ∧ j ∈ H1 μ then |Sigma i j| else 0) := by
      dsimp only [t1]
      change |dCoef1 t (μ i) * dCoef1 t (μ j) * Sigma i j| ≤ _
      by_cases hi : i ∈ H1 μ <;> by_cases hj : j ∈ H1 μ
      · simp only [hi, hj, and_self, ↓reduceIte, abs_mul]
        have h1 := abs_dCoef1_le t (μ i)
        have h2 := abs_dCoef1_le t (μ j)
        have hb := dCoef1Bound_nonneg
        have hs := abs_nonneg (Sigma i j)
        calc |dCoef1 t (μ i)| * |dCoef1 t (μ j)| * |Sigma i j|
            ≤ dCoef1Bound * dCoef1Bound * |Sigma i j| := by gcongr
          _ = dCoef1Bound ^ 2 * |Sigma i j| := by ring
      · have hj0 : μ j = 0 := not_not.mp fun hne => hj ((mem_H1_iff μ j).mpr hne)
        simp [hj0, dCoef1_zero ht, hi, hj]
      · have hi0 : μ i = 0 := not_not.mp fun hne => hi ((mem_H1_iff μ i).mpr hne)
        simp [hi0, dCoef1_zero ht, hi, hj]
      · have hi0 : μ i = 0 := not_not.mp fun hne => hi ((mem_H1_iff μ i).mpr hne)
        simp [hi0, dCoef1_zero ht, hi, hj]
    have ht2 : |t2| ≤ (1 / 2 : ℝ) * dCoef2Bound ^ 2 * Sigma i j ^ 2 := by
      dsimp only [t2]
      change |(1 / 2 : ℝ) * dCoef2 t (μ i) * dCoef2 t (μ j) * Sigma i j ^ 2| ≤ _
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_nonneg (sq_nonneg (Sigma i j))]
      have h1 := abs_dCoef2_le t (μ i)
      have h2 := abs_dCoef2_le t (μ j)
      have hb := dCoef2Bound_nonneg
      have hsq := sq_nonneg (Sigma i j)
      calc (1 / 2 : ℝ) * |dCoef2 t (μ i)| * |dCoef2 t (μ j)| * Sigma i j ^ 2
          ≤ (1 / 2 : ℝ) * dCoef2Bound * dCoef2Bound * Sigma i j ^ 2 := by gcongr
        _ = (1 / 2 : ℝ) * dCoef2Bound ^ 2 * Sigma i j ^ 2 := by ring
    have ht3 : |t3| ≤ (1 / 6 : ℝ) * dCoef3Bound ^ 2 * Sigma i j ^ 2 := by
      dsimp only [t3]
      change |(1 / 6 : ℝ) * dCoef3 t (μ i) * dCoef3 t (μ j) * Sigma i j ^ 3| ≤ _
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
      have h1 := abs_dCoef3_le t (μ i)
      have h2 := abs_dCoef3_le t (μ j)
      have hb := dCoef3Bound_nonneg
      calc (1 / 6 : ℝ) * |dCoef3 t (μ i)| * |dCoef3 t (μ j)| * |Sigma i j ^ 3|
          ≤ (1 / 6 : ℝ) * dCoef3Bound * dCoef3Bound * Sigma i j ^ 2 := by gcongr
        _ = (1 / 6 : ℝ) * dCoef3Bound ^ 2 * Sigma i j ^ 2 := by ring
    have htri1 := abs_add_le (t1 + t2) t3
    have htri2 := abs_add_le t1 t2
    linarith
  have htri : |covTest t μ Sigma i j| ≤
      |covTest t μ Sigma i j - bivariateCovApprox (μ i) (μ j) t (Sigma i j)| +
        |bivariateCovApprox (μ i) (μ j) t (Sigma i j)| := by
    calc |covTest t μ Sigma i j|
        = |(covTest t μ Sigma i j - bivariateCovApprox (μ i) (μ j) t (Sigma i j)) +
            bivariateCovApprox (μ i) (μ j) t (Sigma i j)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have hB : 0 ≤ bivariateExpandConst := bivariateExpandConst_pos.le
  linarith [mul_le_mul_of_nonneg_left hs4 hB]

/-- Upper bound on `|covTest t μ Sigma i j|` when both `i, j ∈ H0 μ` and `i ≠ j`. -/
theorem abs_covTest_H0_le {p : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    {μ : EuclideanSpace ℝ (Fin p)} {Sigma : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1)
    {i j : Fin p} (hi : i ∈ H0 μ) (hj : j ∈ H0 μ) (hij : i ≠ j) :
    |covTest t μ Sigma i j| ≤
      (2 * phiPdf (zQuantile t) ^ 2 * zQuantile t ^ 2 + bivariateExpandConst) * Sigma i j ^ 2 := by
  have h := abs_le.mp (lem4_P3 ht hSigma hdiag hi hj hij)
  have hs4 : Sigma i j ^ 4 ≤ Sigma i j ^ 2 := by
    have hs := abs_sigma_le_one hSigma hdiag i j
    have hsq : Sigma i j ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (Sigma i j)]
    nlinarith [sq_nonneg (Sigma i j)]
  have hB : 0 ≤ bivariateExpandConst := bivariateExpandConst_pos.le
  have h1 : bivariateExpandConst * Sigma i j ^ 4 ≤ bivariateExpandConst * Sigma i j ^ 2 :=
    mul_le_mul_of_nonneg_left hs4 hB
  rw [abs_le]
  have hnn : 0 ≤ 2 * phiPdf (zQuantile t) ^ 2 * zQuantile t ^ 2 * Sigma i j ^ 2 := by positivity
  constructor <;> linarith

/-- Upper bound on `Var[VCount t μ (Z ·); P]` in terms of `p0 μ` and `∑_{i≠j ∈ H0} Sigma i j ^ 2`.
-/
theorem variance_VCount_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    Var[fun ω => VCount t μ (Z ω); P] ≤
      (1 + 2 * phiPdf (zQuantile t) ^ 2 * zQuantile t ^ 2 + bivariateExpandConst) *
        ((∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then Sigma i j ^ 2 else 0) + (p0 μ : ℝ)) := by
  have _instP : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hmem_ind : ∀ j : Fin p, MemLp (fun ω => testInd t (Z ω) j) 2 P :=
    fun j => memLp_testInd hZ.aemeasurable t j 2
  have hVfun : (fun ω => VCount t μ (Z ω)) = ∑ j ∈ H0 μ, fun ω => testInd t (Z ω) j := by
    ext ω; simp [VCount_def]
  rw [hVfun, variance_sum' (fun j _ => hmem_ind j)]
  have hcov_eq : ∀ i j : Fin p,
      cov[fun ω => testInd t (Z ω) i, fun ω => testInd t (Z ω) j; P] = covTest t μ Sigma i j :=
    fun i j => cov_testInd_eq_hasLaw Sigma hZ t i j
  simp_rw [hcov_eq]
  have hsplit : (∑ i ∈ H0 μ, ∑ j ∈ H0 μ, covTest t μ Sigma i j) =
      (∑ i ∈ H0 μ, covTest t μ Sigma i i) +
        (∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then covTest t μ Sigma i j else 0) := by
    have hpt : ∀ i ∈ H0 μ, (∑ j ∈ H0 μ, covTest t μ Sigma i j) =
        covTest t μ Sigma i i + ∑ j ∈ H0 μ, if i ≠ j then covTest t μ Sigma i j else 0 := by
      intro i hi
      have hpt2 : ∀ j ∈ H0 μ, covTest t μ Sigma i j =
          (if j = i then covTest t μ Sigma i i else 0) +
            if i ≠ j then covTest t μ Sigma i j else 0 := fun j _ => by
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      rw [Finset.sum_congr rfl hpt2, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp [hi]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
  rw [hsplit]
  have hdiag_le : ∑ i ∈ H0 μ, covTest t μ Sigma i i ≤ (p0 μ : ℝ) := by
    have hpt : ∀ i ∈ H0 μ, covTest t μ Sigma i i = t * (1 - t) := fun i hi => by
      rw [covTest_def, ← cov_testInd_eq_hasLaw Sigma hZ t i i,
        covariance_self (hmem_ind i).aemeasurable,
        variance_testInd_eq hZ hSigma hdiag ht i, (mem_H0_iff μ i).mp hi, xiFun_zero ht]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, ← p0_def]
    have ht1 : t * (1 - t) ≤ 1 := by nlinarith [ht.1, ht.2]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) ht1
  set C0 := 2 * phiPdf (zQuantile t) ^ 2 * zQuantile t ^ 2 + bivariateExpandConst
  set S0 := ∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then Sigma i j ^ 2 else 0
  have hoff_le : (∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then covTest t μ Sigma i j else 0) ≤
      C0 * S0 := by
    dsimp only [S0]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    by_cases hij : i = j
    · subst hij; simp
    · split_ifs with h
      · exact (le_abs_self _).trans (abs_covTest_H0_le ht hSigma hdiag hi hj hij)
      · exact absurd hij h
  have hS0_nn : 0 ≤ S0 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs <;> positivity
  have hp0_nn : (0 : ℝ) ≤ p0 μ := Nat.cast_nonneg _
  have hC0_nn : 0 ≤ C0 := add_nonneg (by positivity) bivariateExpandConst_pos.le
  have h1 : (p0 μ : ℝ) + C0 * S0 ≤ (1 + C0) * (S0 + (p0 μ : ℝ)) := by
    rw [mul_add, add_comm ((1 + C0) * S0)]
    exact add_le_add (le_mul_of_one_le_left hp0_nn (by linarith))
      (mul_le_mul_of_nonneg_right (by linarith) hS0_nn)
  have hC_eq : 1 + C0 = 1 + 2 * phiPdf (zQuantile t) ^ 2 * zQuantile t ^ 2 +
      bivariateExpandConst := by
    dsimp only [C0]; ring
  linarith [hdiag_le, hoff_le, h1, hC_eq]

end PairwiseCovarianceBounds

end Papers.arxiv_2207_00926

end
