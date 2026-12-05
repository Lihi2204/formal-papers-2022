module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Can Yaras, Peng Wang, Zhihui Zhu, Laura
   Balzano, Qing Qu, "Neural Collapse with Normalized Features: A Geometric Analysis over the
   Riemannian Manifold", arXiv:2209.09211 (v2), https://arxiv.org/abs/2209.09211. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09211.Defs
public import Papers.arxiv_2209_09211.GlobalOptimality
public import Papers.arxiv_2209_09211.RiemannianGradient
public import Papers.arxiv_2209_09211.SimplexETF
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation

import Papers.arxiv_2209_09211.CrossEntropyCalculus
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.StrictCombination
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# First-Order Optimality and Critical-Point Identities (`arXiv:2209.09211v2`)

This module proves the radial-multiplier (`α`, `β`) identities at Riemannian critical points of
`ceManifoldObjective d K n τ`, trace conservation `∑ k, α_k = ∑ i, β_i`, the spectral-norm
criterion for global optimality among critical points, and uniform classifier collapse when
`β_i = 0`, under standard Lean axioms (`Sections_revised_main/appendix.tex`).

## Main declarations

- `Papers.arxiv_2209_09211.alphaVec_eq_inner_frameCol`, `betaVec_eq_inner_frameCol`,
  `criticalPoints_eq_alphaVec_smul_frameCol`, `criticalPoints_eq_betaVec_smul_frameCol`,
  `abs_alphaVec_eq_norm_frameCol`, `abs_betaVec_eq_norm_frameCol`,
  `sum_sq_alphaVec_eq_frobenius_sq`, `sum_sq_betaVec_eq_frobenius_sq`: multiplier identities.
- `Papers.arxiv_2209_09211.sum_alphaVec_eq_trace`, `sum_betaVec_eq_trace`,
  `sum_alphaVec_eq_sum_betaVec`: trace conservation `∑ k, α_k = ∑ idx, β_idx`.
- `Papers.arxiv_2209_09211.isMinOn_of_criticalPoints_alphaVec_betaVec_le`,
  `alphaVec_betaVec_le_of_satisfiesNeuralCollapse`,
  `isMinOn_ceManifoldObjective_univ_iff_alpha_beta`: spectral-norm global optimality iff.
- `Papers.arxiv_2209_09211.sum_col_logitGradMatrix_eq_zero`,
  `exists_frameCol_eq_of_betaVec_eq_zero`: column-sum zero and classifier collapse when `β_i = 0`.

## Source correspondence

- `appendix.tex`, lines 309–347 (`\label{lem:alpha beta}`): `alphaVec_eq_inner_frameCol`,
  `betaVec_eq_inner_frameCol`, `criticalPoints_eq_alphaVec_smul_frameCol`,
  `criticalPoints_eq_betaVec_smul_frameCol`, `abs_alphaVec_eq_norm_frameCol`,
  `abs_betaVec_eq_norm_frameCol`, `sum_sq_alphaVec_eq_frobenius_sq`,
  `sum_sq_betaVec_eq_frobenius_sq`.
- `appendix.tex`, lines 358–413 (`\label{lem:global-saddle}`):
  `isMinOn_of_criticalPoints_alphaVec_betaVec_le`,
  `alphaVec_betaVec_le_of_satisfiesNeuralCollapse`,
  `isMinOn_ceManifoldObjective_univ_iff_alpha_beta`.
- `appendix.tex`, lines 418–428 (`\label{lem:alphabetasum}`): `sum_alphaVec_eq_trace`,
  `sum_betaVec_eq_trace`, `sum_alphaVec_eq_sum_betaVec`.
- `appendix.tex`, lines 430–455 (`\label{lem:beta zero}`): `sum_col_logitGradMatrix_eq_zero`,
  `exists_frameCol_eq_of_betaVec_eq_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_09211

open scoped BigOperators InnerProductSpace Matrix

private theorem inner_frameCol_real {d m n : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin d) (Fin n) ℝ) (j : Fin m) (k : Fin n) :
    ⟪Matrix.frameCol A j, Matrix.frameCol B k⟫_ℝ = (Aᵀ * B) j k := by
  simp [PiLp.inner_apply, Matrix.frameCol_apply, Matrix.mul_apply, mul_comm]

open scoped Matrix.Norms.Frobenius in
private theorem frobenius_norm_sq_eq_sum_frameCol {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) :
    ‖A‖ ^ 2 = ∑ j : Fin m, ‖Matrix.frameCol A j‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [EuclideanSpace.norm_sq_eq]; simp [Matrix.frameCol_apply, sq]

open scoped Matrix.Norms.Frobenius in
private theorem frobenius_norm_sq_of_isOblique {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    (hA : Matrix.IsOblique A) : ‖A‖ ^ 2 = (m : ℝ) := by
  rw [frobenius_norm_sq_eq_sum_frameCol]; simp [Matrix.isOblique_iff.mp hA]

/-! ### Critical-Point Identities for `α` and `β` (`\ref{lem:alpha beta}`) -/

/-- Radial multiplier `α_k` expressed as the column inner product `⟨w_k, (H Gᵀ)_k⟩`. -/
theorem alphaVec_eq_inner_frameCol {d K n : ℕ} (τ : ℝ)
    (W : Matrix (Fin d) (Fin K) ℝ) (H : Matrix (Fin d) (Fin (K * n)) ℝ) (k : Fin K) :
    alphaVec τ W H k = ⟪Matrix.frameCol W k,
      Matrix.frameCol (H * (logitGradMatrix K n (τ • (Wᵀ * H)))ᵀ) k⟫_ℝ := by
  rw [alphaVec_def, Matrix.diag_apply, Matrix.mul_assoc, inner_frameCol_real]

/-- Radial multiplier `β_i` expressed as the column inner product `⟨h_i, (W G)_i⟩`. -/
theorem betaVec_eq_inner_frameCol {d K n : ℕ} (τ : ℝ)
    (W : Matrix (Fin d) (Fin K) ℝ) (H : Matrix (Fin d) (Fin (K * n)) ℝ) (idx : Fin (K * n)) :
    betaVec τ W H idx = ⟪Matrix.frameCol H idx,
      Matrix.frameCol (W * logitGradMatrix K n (τ • (Wᵀ * H))) idx⟫_ℝ := by
  rw [betaVec_def, Matrix.diag_apply, Matrix.mul_assoc, inner_frameCol_real]

/-- At any critical point `p` with `τ ≠ 0`, `(H Gᵀ)_k = α_k w_k` and `H Gᵀ = W diag(α)`. -/
theorem criticalPoints_eq_alphaVec_smul_frameCol {d K n : ℕ} {τ : ℝ} {p : UFMManifold d K n}
    (hp : p ∈ TauCeti.criticalPoints (ufmModel d K n) (ceManifoldObjective d K n τ))
    (hτ : τ ≠ 0) :
    (∀ k : Fin K, Matrix.frameCol (pointMatrix p.2 *
        (logitGradMatrix K n (τ • ((pointMatrix p.1)ᵀ * pointMatrix p.2)))ᵀ) k =
      alphaVec τ (pointMatrix p.1) (pointMatrix p.2) k • Matrix.frameCol (pointMatrix p.1) k) ∧
      pointMatrix p.2 * (logitGradMatrix K n (τ • ((pointMatrix p.1)ᵀ * pointMatrix p.2)))ᵀ =
        pointMatrix p.1 * Matrix.diagonal (alphaVec τ (pointMatrix p.1) (pointMatrix p.2)) := by
  have hW0 := (mem_criticalPoints_ceManifoldObjective_iff_matrices.mp hp).1
  rw [ufmTangentW_mgradient_ceManifoldObjective, Matrix.ddiag_def, ← alphaVec_def] at hW0
  have hmat := sub_eq_zero.mp ((smul_eq_zero.mp hW0).resolve_left hτ)
  exact ⟨fun k ↦ by
    rw [hmat]; ext r; simp [Matrix.frameCol_apply, Matrix.mul_diagonal, mul_comm], hmat⟩

/-- At any critical point `p` with `τ ≠ 0`, `(W G)_i = β_i h_i` and `W G = H diag(β)`. -/
theorem criticalPoints_eq_betaVec_smul_frameCol {d K n : ℕ} {τ : ℝ} {p : UFMManifold d K n}
    (hp : p ∈ TauCeti.criticalPoints (ufmModel d K n) (ceManifoldObjective d K n τ))
    (hτ : τ ≠ 0) :
    (∀ idx : Fin (K * n), Matrix.frameCol (pointMatrix p.1 *
        logitGradMatrix K n (τ • ((pointMatrix p.1)ᵀ * pointMatrix p.2))) idx =
      betaVec τ (pointMatrix p.1) (pointMatrix p.2) idx • Matrix.frameCol (pointMatrix p.2) idx) ∧
      pointMatrix p.1 * logitGradMatrix K n (τ • ((pointMatrix p.1)ᵀ * pointMatrix p.2)) =
        pointMatrix p.2 * Matrix.diagonal (betaVec τ (pointMatrix p.1) (pointMatrix p.2)) := by
  have hH0 := (mem_criticalPoints_ceManifoldObjective_iff_matrices.mp hp).2
  rw [ufmTangentH_mgradient_ceManifoldObjective, Matrix.ddiag_def, ← betaVec_def] at hH0
  have hmat := sub_eq_zero.mp ((smul_eq_zero.mp hH0).resolve_left hτ)
  exact ⟨fun idx ↦ by
    rw [hmat]; ext r; simp [Matrix.frameCol_apply, Matrix.mul_diagonal, mul_comm], hmat⟩

/-- At any critical point `p` with `τ ≠ 0`, `|α_k| = ‖(H Gᵀ)_k‖`. -/
theorem abs_alphaVec_eq_norm_frameCol {d K n : ℕ} {τ : ℝ} {p : UFMManifold d K n}
    (hp : p ∈ TauCeti.criticalPoints (ufmModel d K n) (ceManifoldObjective d K n τ))
    (hτ : τ ≠ 0) (k : Fin K) :
    |alphaVec τ (pointMatrix p.1) (pointMatrix p.2) k| = ‖Matrix.frameCol (pointMatrix p.2 *
      (logitGradMatrix K n (τ • ((pointMatrix p.1)ᵀ * pointMatrix p.2)))ᵀ) k‖ := by
  rw [(criticalPoints_eq_alphaVec_smul_frameCol hp hτ).1 k, norm_smul, Real.norm_eq_abs,
    norm_frameCol_pointMatrix p.1 k, mul_one]

/-- At any critical point `p` with `τ ≠ 0`, `|β_i| = ‖(W G)_i‖`. -/
theorem abs_betaVec_eq_norm_frameCol {d K n : ℕ} {τ : ℝ} {p : UFMManifold d K n}
    (hp : p ∈ TauCeti.criticalPoints (ufmModel d K n) (ceManifoldObjective d K n τ))
    (hτ : τ ≠ 0) (idx : Fin (K * n)) :
    |betaVec τ (pointMatrix p.1) (pointMatrix p.2) idx| = ‖Matrix.frameCol (pointMatrix p.1 *
      logitGradMatrix K n (τ • ((pointMatrix p.1)ᵀ * pointMatrix p.2))) idx‖ := by
  rw [(criticalPoints_eq_betaVec_smul_frameCol hp hτ).1 idx, norm_smul, Real.norm_eq_abs,
    norm_frameCol_pointMatrix p.2 idx, mul_one]

open scoped Matrix.Norms.Frobenius in
/-- Sum-of-squares identity `∑ k, α_k^2 = ‖H Gᵀ‖_F^2` at any critical point `p` with `τ ≠ 0`. -/
theorem sum_sq_alphaVec_eq_frobenius_sq {d K n : ℕ} {τ : ℝ} {p : UFMManifold d K n}
    (hp : p ∈ TauCeti.criticalPoints (ufmModel d K n) (ceManifoldObjective d K n τ))
    (hτ : τ ≠ 0) :
    ∑ k : Fin K, alphaVec τ (pointMatrix p.1) (pointMatrix p.2) k ^ 2 = ‖pointMatrix p.2 *
      (logitGradMatrix K n (τ • ((pointMatrix p.1)ᵀ * pointMatrix p.2)))ᵀ‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_frameCol]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← sq_abs, abs_alphaVec_eq_norm_frameCol hp hτ k]

open scoped Matrix.Norms.Frobenius in
/-- Sum-of-squares identity `∑ idx, β_idx^2 = ‖W G‖_F^2` at any critical point `p` with `τ ≠ 0`.
-/
theorem sum_sq_betaVec_eq_frobenius_sq {d K n : ℕ} {τ : ℝ} {p : UFMManifold d K n}
    (hp : p ∈ TauCeti.criticalPoints (ufmModel d K n) (ceManifoldObjective d K n τ))
    (hτ : τ ≠ 0) :
    ∑ idx : Fin (K * n), betaVec τ (pointMatrix p.1) (pointMatrix p.2) idx ^ 2 =
      ‖pointMatrix p.1 *
        logitGradMatrix K n (τ • ((pointMatrix p.1)ᵀ * pointMatrix p.2))‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_frameCol]
  exact Finset.sum_congr rfl fun idx _ ↦ by rw [← sq_abs, abs_betaVec_eq_norm_frameCol hp hτ idx]

/-! ### Trace Conservation (`\ref{lem:alphabetasum}`) -/

/-- Sum of `alphaVec` equals `trace(Wᵀ H Gᵀ)`. -/
theorem sum_alphaVec_eq_trace {d K n : ℕ} (τ : ℝ)
    (W : Matrix (Fin d) (Fin K) ℝ) (H : Matrix (Fin d) (Fin (K * n)) ℝ) :
    ∑ k : Fin K, alphaVec τ W H k = (Wᵀ * H * (logitGradMatrix K n (τ • (Wᵀ * H)))ᵀ).trace := by
  rw [alphaVec_def]; rfl

/-- Sum of `betaVec` equals `trace(Hᵀ W G)`. -/
theorem sum_betaVec_eq_trace {d K n : ℕ} (τ : ℝ)
    (W : Matrix (Fin d) (Fin K) ℝ) (H : Matrix (Fin d) (Fin (K * n)) ℝ) :
    ∑ idx : Fin (K * n), betaVec τ W H idx =
      (Hᵀ * W * logitGradMatrix K n (τ • (Wᵀ * H))).trace := by
  rw [betaVec_def]; rfl

/-- Trace conservation identity `∑ k, α_k = ∑ idx, β_idx`. -/
theorem sum_alphaVec_eq_sum_betaVec {d K n : ℕ} (τ : ℝ)
    (W : Matrix (Fin d) (Fin K) ℝ) (H : Matrix (Fin d) (Fin (K * n)) ℝ) :
    ∑ k : Fin K, alphaVec τ W H k = ∑ idx : Fin (K * n), betaVec τ W H idx := by
  rw [sum_alphaVec_eq_trace, sum_betaVec_eq_trace, ← Matrix.trace_transpose (_ * _ * _),
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.trace_mul_comm]

/-! ### Global Optimality Criterion via `α` and `β` (`\ref{lem:global-saddle}`) -/

private theorem eq_neg_of_sum_sq_le_and_le {ι : Type*} [Fintype ι] {f : ι → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hle : ∀ i : ι, f i ≤ -c)
    (hsum : ∑ i : ι, f i ^ 2 ≤ (Fintype.card ι : ℝ) * c ^ 2) (i : ι) : f i = -c := by
  have hterm : ∀ j : ι, c ^ 2 ≤ f j ^ 2 := fun j ↦
    (pow_le_pow_left₀ hc (by linarith [hle j]) 2).trans_eq (neg_sq (f j))
  have hdiff0 : ∑ j : ι, (f j ^ 2 - c ^ 2) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (hterm j))
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith
  have hsq : f i ^ 2 = c ^ 2 := sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    sub_nonneg.mpr (hterm j)).mp hdiff0 i (Finset.mem_univ i))
  have habs : |f i| = c := by rw [← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_sq hc]
  rw [abs_of_nonpos (le_trans (hle i) (neg_nonpos.mpr hc))] at habs; linarith

/-- Sufficient spectral-norm condition for global optimality among critical points of
`ceManifoldObjective d K n τ`. -/
theorem isMinOn_of_criticalPoints_alphaVec_betaVec_le {d K n : ℕ} {τ : ℝ}
    (hK : 2 ≤ K) (hn : 1 ≤ n) (hτ : 0 < τ) {p : UFMManifold d K n}
    (hp : p ∈ TauCeti.criticalPoints (ufmModel d K n) (ceManifoldObjective d K n τ))
    (halpha : ∀ k : Fin K, alphaVec τ (pointMatrix p.1) (pointMatrix p.2) k ≤
      -Real.sqrt n *
        Matrix.spectralNorm (logitGradMatrix K n (τ • ((pointMatrix p.1)ᵀ * pointMatrix p.2))))
    (hbeta : ∀ idx : Fin (K * n), betaVec τ (pointMatrix p.1) (pointMatrix p.2) idx ≤
      -Matrix.spectralNorm (logitGradMatrix K n (τ • ((pointMatrix p.1)ᵀ * pointMatrix p.2))) /
        Real.sqrt n) :
    IsMinOn (ceManifoldObjective d K n τ) Set.univ p := by
  open scoped Matrix.Norms.Frobenius in
  let W := pointMatrix p.1; let H := pointMatrix p.2
  let M := τ • (Wᵀ * H); let G := logitGradMatrix K n M; let lam := Matrix.spectralNorm G
  have hlam_nn : 0 ≤ lam := Matrix.spectralNorm_nonneg G
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt_n_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqrt_n_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have halpha_sum_sq : ∑ k : Fin K, alphaVec τ W H k ^ 2 ≤
      (Fintype.card (Fin K) : ℝ) * (Real.sqrt n * lam) ^ 2 := by
    rw [sum_sq_alphaVec_eq_frobenius_sq hp hτ.ne', Fintype.card_fin]
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      ((Matrix.frobenius_norm_mul_le_mul_spectralNorm H Gᵀ).trans_eq
        (by rw [Matrix.spectralNorm_transpose])) 2
    rw [mul_pow, frobenius_norm_sq_of_isOblique (pointMatrix_isOblique p.2), Nat.cast_mul] at hsq
    rw [mul_pow, hsqrt_n_sq]; linarith
  have hbeta_sum_sq : ∑ idx : Fin (K * n), betaVec τ W H idx ^ 2 ≤
      (Fintype.card (Fin (K * n)) : ℝ) * (lam / Real.sqrt n) ^ 2 := by
    rw [sum_sq_betaVec_eq_frobenius_sq hp hτ.ne', Fintype.card_fin]
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (Matrix.frobenius_norm_mul_le_mul_spectralNorm W G) 2
    rw [mul_pow, frobenius_norm_sq_of_isOblique (pointMatrix_isOblique p.1)] at hsq
    rw [Nat.cast_mul, div_pow, hsqrt_n_sq]; exact hsq.trans_eq (by field_simp [hn_pos.ne']; rfl)
  have halpha_eq : ∀ k : Fin K, alphaVec τ W H k = -(Real.sqrt n * lam) := fun k ↦
    eq_neg_of_sum_sq_le_and_le (mul_nonneg hsqrt_n_pos.le hlam_nn)
      (fun k' ↦ (halpha k').trans_eq (neg_mul _ _)) halpha_sum_sq k
  have hbeta_eq : ∀ idx : Fin (K * n), betaVec τ W H idx = -(lam / Real.sqrt n) := fun idx ↦
    eq_neg_of_sum_sq_le_and_le (div_nonneg hlam_nn hsqrt_n_pos.le)
      (fun j ↦ (hbeta j).trans_eq (neg_div _ _)) hbeta_sum_sq idx
  have htr_p : (Gᵀ * (Wᵀ * H)).trace = -(K : ℝ) * Real.sqrt n * lam := by
    have htr1 : (Gᵀ * (Wᵀ * H)).trace = ∑ k : Fin K, alphaVec τ W H k := by
      rw [sum_alphaVec_eq_trace, Matrix.trace_mul_comm]
    have hs1 : ∑ k : Fin K, alphaVec τ W H k = -(K : ℝ) * Real.sqrt n * lam := by
      simp_rw [halpha_eq]; simp; ring
    have hs2 : ∑ idx : Fin (K * n), betaVec τ W H idx = -(K : ℝ) * Real.sqrt n * lam := by
      rw [Finset.sum_congr rfl fun idx _ ↦ hbeta_eq idx, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      field_simp [hsqrt_n_pos.ne']; rw [hsqrt_n_sq]; ring
    linarith [htr1, sum_alphaVec_eq_sum_betaVec τ W H, hs1, hs2]
  rw [isMinOn_univ_iff]; intro q
  let W' := pointMatrix q.1; let H' := pointMatrix q.2
  have htr_q_abs : |(Gᵀ * (W'ᵀ * H')).trace| ≤ (K : ℝ) * Real.sqrt n * lam := by
    have hW' : ‖W'‖ = Real.sqrt K := by
      rw [← frobenius_norm_sq_of_isOblique (pointMatrix_isOblique q.1),
        Real.sqrt_sq (norm_nonneg _)]
    have hH' : ‖H'‖ = Real.sqrt ((K : ℝ) * n) := by
      rw [← Nat.cast_mul, ← frobenius_norm_sq_of_isOblique (pointMatrix_isOblique q.2),
        Real.sqrt_sq (norm_nonneg _)]
    rw [show (Gᵀ * (W'ᵀ * H')).trace = ⟪W' * G, H'⟫_ℝ by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.mul_assoc]]
    calc |⟪W' * G, H'⟫_ℝ| ≤ ‖W' * G‖ * ‖H'‖ := abs_real_inner_le_norm (W' * G) H'
      _ ≤ (‖W'‖ * lam) * ‖H'‖ := mul_le_mul_of_nonneg_right
          (Matrix.frobenius_norm_mul_le_mul_spectralNorm W' G) (norm_nonneg _)
      _ = Real.sqrt K ^ 2 * Real.sqrt n * lam := by
          rw [hW', hH', Real.sqrt_mul hK_pos.le]; ring
      _ = (K : ℝ) * Real.sqrt n * lam := by rw [Real.sq_sqrt hK_pos.le]
  have hτ_tr_nn : 0 ≤ (Gᵀ * (τ • (W'ᵀ * H') - M)).trace := by
    dsimp [M]; rw [← smul_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    refine mul_nonneg hτ.le ?_
    rw [Matrix.mul_sub, Matrix.trace_sub]; linarith [(abs_le.mp htr_q_abs).1, htr_p]
  have hconv := logitObjective_sub_ge_trace_logitGradMatrix K n M (τ • (W'ᵀ * H'))
  rw [ceManifoldObjective_def, ceManifoldObjective_def, ceAmbientObjective_def,
    ceAmbientObjective_def]; linarith

private theorem logitGradMatrix_of_satisfiesNeuralCollapse {d K n : ℕ} (hK : 2 ≤ K) (hn : 1 ≤ n)
    (τ : ℝ) {W : Matrix (Fin d) (Fin K) ℝ} {H : Matrix (Fin d) (Fin (K * n)) ℝ}
    (hNC : SatisfiesNeuralCollapse W H) :
    let pOff : ℝ := Real.exp (-τ / ((K : ℝ) - 1)) /
      (Real.exp τ + ((K : ℝ) - 1) * Real.exp (-τ / ((K : ℝ) - 1)))
    ∀ (ℓ : Fin K) (idx : Fin (K * n)), logitGradMatrix K n (τ • (Wᵀ * H)) ℓ idx =
      -(pOff / (n : ℝ)) * ((if ℓ = sampleClass idx then 1 else 0) - (K : ℝ)⁻¹) := by
  intro pOff ℓ idx
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK_ne : (K : ℝ) ≠ 0 := by linarith
  have hK1_ne : (K : ℝ) - 1 ≠ 0 := by linarith
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  obtain ⟨rfl, hETF⟩ := (satisfiesNeuralCollapse_iff_replicateColumns_and_etf hn).mp hNC
  have hGram := (formsSphereSimplexETF_iff.mp hETF).1
  set k := sampleClass idx; set z := Matrix.frameCol (τ • (Wᵀ * replicateColumns n W)) idx
  set e : ℝ := Real.exp (-τ / ((K : ℝ) - 1)); set D : ℝ := Real.exp τ + ((K : ℝ) - 1) * e
  have hD_pos : 0 < D := add_pos (Real.exp_pos _) (mul_pos (by linarith) (Real.exp_pos _))
  have hz_eq : z = Matrix.frameCol (τ • simplexETFGram K) k := by
    ext j; simp only [z, Matrix.frameCol_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply, replicateColumns_apply]
    rw [show ∑ r : Fin d, W r j * W r k = (Wᵀ * W) j k by simp [Matrix.mul_apply], hGram]
  have hzk : z k = τ := by
    simp [hz_eq, Matrix.frameCol_apply, Matrix.smul_apply, smul_eq_mul,
      simplexETFGram_apply_self hK]
  have hz_ne : ∀ j : Fin K, j ≠ k → z j = -τ / ((K : ℝ) - 1) := fun j hjk ↦ by
    simp only [hz_eq, Matrix.frameCol_apply, Matrix.smul_apply, smul_eq_mul,
      simplexETFGram_apply_of_ne hjk]; field_simp [hK1_ne]
  have hsum_exp : ∑ j : Fin K, Real.exp (z j) = D := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hzk,
      Finset.sum_congr rfl fun j hj ↦ by rw [hz_ne j (Finset.ne_of_mem_erase hj)],
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
  rw [logitGradMatrix_apply, Nat.cast_mul]
  change ((K : ℝ) * (n : ℝ))⁻¹ * (Finset.univ.softmax z ℓ - if ℓ = k then 1 else 0) = _
  rw [Finset.softmax_apply, hsum_exp]
  change ((K : ℝ) * (n : ℝ))⁻¹ * (Real.exp (z ℓ) / D - if ℓ = k then 1 else 0) =
    -((e / D) / (n : ℝ)) * ((if ℓ = k then 1 else 0) - (K : ℝ)⁻¹)
  by_cases hℓk : ℓ = k
  · subst hℓk; rw [hzk]; simp only [↓reduceIte]; field_simp [hK_ne, hn_ne, hD_pos.ne']
    dsimp only [D]; ring
  · rw [hz_ne ℓ hℓk]; simp only [hℓk, ↓reduceIte, sub_zero]
    field_simp [hK_ne, hn_ne, hD_pos.ne']; dsimp only [e]; ring_nf

/-- Necessary spectral-norm condition satisfied by any Neural Collapse configuration. -/
theorem alphaVec_betaVec_le_of_satisfiesNeuralCollapse {d K n : ℕ} {τ : ℝ}
    (hK : 2 ≤ K) (hn : 1 ≤ n)
    {W : Matrix (Fin d) (Fin K) ℝ} {H : Matrix (Fin d) (Fin (K * n)) ℝ}
    (hNC : SatisfiesNeuralCollapse W H) :
    (∀ k : Fin K, alphaVec τ W H k ≤
      -Real.sqrt n * Matrix.spectralNorm (logitGradMatrix K n (τ • (Wᵀ * H)))) ∧
      (∀ idx : Fin (K * n), betaVec τ W H idx ≤
        -Matrix.spectralNorm (logitGradMatrix K n (τ • (Wᵀ * H))) / Real.sqrt n) := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK_pos : (0 : ℝ) < K := by linarith
  have hK1_ne : (K : ℝ) - 1 ≠ 0 := by linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt_n_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hG := logitGradMatrix_of_satisfiesNeuralCollapse hK hn τ hNC
  dsimp only at hG
  obtain ⟨rfl, hETF⟩ := (satisfiesNeuralCollapse_iff_replicateColumns_and_etf hn).mp hNC
  have hGram := (formsSphereSimplexETF_iff.mp hETF).1
  set D : ℝ := Real.exp τ + ((K : ℝ) - 1) * Real.exp (-τ / ((K : ℝ) - 1))
  set pOff : ℝ := Real.exp (-τ / ((K : ℝ) - 1)) / D
  have hpOff_pos : 0 < pOff :=
    div_pos (Real.exp_pos _) (add_pos (Real.exp_pos _) (mul_pos (by linarith) (Real.exp_pos _)))
  set G := logitGradMatrix K n (τ • (Wᵀ * replicateColumns n W))
  have hgram_proj : ∀ k : Fin K,
      ∑ k' : Fin K, simplexETFGram K k k' * ((if k = k' then 1 else 0) - (K : ℝ)⁻¹) = 1 := by
    intro k; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hdiag : simplexETFGram K k k * ((if k = k then (1 : ℝ) else 0) - (K : ℝ)⁻¹) =
        1 - (K : ℝ)⁻¹ := by simp [simplexETFGram_apply_self hK]
    have hoff : ∑ k' ∈ Finset.univ.erase k,
        simplexETFGram K k k' * ((if k = k' then 1 else 0) - (K : ℝ)⁻¹) = (K : ℝ)⁻¹ := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ ((K : ℝ) - 1)⁻¹ * (K : ℝ)⁻¹)
          fun k' hk' ↦ by simp [(Finset.ne_of_mem_erase hk').symm],
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one, ← mul_assoc,
        mul_inv_cancel₀ hK1_ne, one_mul]
    rw [hdiag, hoff]; ring
  have halpha_eq : ∀ k : Fin K, alphaVec τ W (replicateColumns n W) k = -pOff := fun k ↦ by
    have hWH : ∀ idx : Fin (K * n),
        (Wᵀ * replicateColumns n W) k idx = simplexETFGram K k (sampleClass idx) := fun idx ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, replicateColumns_apply]
      rw [show ∑ r : Fin d, W r k * W r (sampleClass idx) = (Wᵀ * W) k (sampleClass idx) by
        simp [Matrix.mul_apply], hGram]
    have hsum : alphaVec τ W (replicateColumns n W) k =
        ∑ idx : Fin (K * n), (Wᵀ * replicateColumns n W) k idx * G k idx := by
      rw [alphaVec_def, Matrix.diag_apply, Matrix.mul_apply]; rfl
    have hblock : ∀ k' : Fin K, ∑ i : Fin n, (Wᵀ * replicateColumns n W) k (sampleIdx K n k' i) *
        G k (sampleIdx K n k' i) =
        -pOff * (simplexETFGram K k k' * ((if k = k' then 1 else 0) - (K : ℝ)⁻¹)) := fun k' ↦ by
      rw [Finset.sum_congr rfl (g := fun _ ↦ -(pOff / (n : ℝ)) *
            (simplexETFGram K k k' * ((if k = k' then 1 else 0) - (K : ℝ)⁻¹))) fun i _ ↦ by
          rw [hWH, show G k (sampleIdx K n k' i) = _ from hG k _, sampleClass_sampleIdx]; ring,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    rw [hsum, sum_fin_mul_eq_sum_classes]
    simp_rw [hblock, ← Finset.mul_sum, hgram_proj k, mul_one]
  have hbeta_eq : ∀ idx : Fin (K * n), betaVec τ W (replicateColumns n W) idx = -pOff / n := by
    intro idx
    have hsum : betaVec τ W (replicateColumns n W) idx =
        ∑ ℓ : Fin K, ((replicateColumns n W)ᵀ * W) idx ℓ * G ℓ idx := by
      rw [betaVec_def, Matrix.diag_apply, Matrix.mul_apply]
    have hterm : ∀ ℓ : Fin K, ((replicateColumns n W)ᵀ * W) idx ℓ * G ℓ idx = -(pOff / (n : ℝ)) *
        (simplexETFGram K (sampleClass idx) ℓ *
          ((if sampleClass idx = ℓ then 1 else 0) - (K : ℝ)⁻¹)) := fun ℓ ↦ by
      rw [show ((replicateColumns n W)ᵀ * W) idx ℓ = simplexETFGram K (sampleClass idx) ℓ by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, replicateColumns_apply]
        rw [show ∑ r : Fin d, W r (sampleClass idx) * W r ℓ = (Wᵀ * W) (sampleClass idx) ℓ by
          simp [Matrix.mul_apply], hGram], show G ℓ idx = _ from hG ℓ idx]
      by_cases h : ℓ = sampleClass idx <;> simp [h, eq_comm] <;> ring
    rw [hsum]; simp_rw [hterm, ← Finset.mul_sum, hgram_proj (sampleClass idx)]; ring
  have hspec_le : Matrix.spectralNorm G ≤ pOff / Real.sqrt n := by
    apply (Matrix.spectralNorm_le_iff (div_nonneg hpOff_pos.le hsqrt_n_pos.le)).mpr; intro x
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (div_nonneg hpOff_pos.le hsqrt_n_pos.le)
      (norm_nonneg _))).mp
    let s : Fin K → ℝ := fun k ↦ ∑ i : Fin n, x.ofLp (sampleIdx K n k i)
    let sMean : ℝ := (K : ℝ)⁻¹ * ∑ k : Fin K, s k
    have hcoord : ∀ ℓ : Fin K,
        (G.toEuclideanLin x).ofLp ℓ = -(pOff / (n : ℝ)) * (s ℓ - sMean) := fun ℓ ↦ by
      change (G *ᵥ x.ofLp) ℓ = _
      rw [Matrix.mulVec, dotProduct, sum_fin_mul_eq_sum_classes]
      have hinner : ∀ k : Fin K, ∑ i : Fin n,
          G ℓ (sampleIdx K n k i) * x.ofLp (sampleIdx K n k i) =
          -(pOff / (n : ℝ)) * (((if ℓ = k then 1 else 0) - (K : ℝ)⁻¹) * s k) := fun k ↦ by
        rw [Finset.sum_congr rfl (g := fun i ↦ (-(pOff / (n : ℝ)) *
              ((if ℓ = k then 1 else 0) - (K : ℝ)⁻¹)) * x.ofLp (sampleIdx K n k i)) fun i _ ↦ by
            rw [show G ℓ (sampleIdx K n k i) = _ from hG ℓ _, sampleClass_sampleIdx],
          ← Finset.mul_sum]; dsimp [s]; ring
      simp_rw [hinner, ← Finset.mul_sum]; congr 1
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]; rfl
    have hnorm_G_sq :
        ‖G.toEuclideanLin x‖ ^ 2 = (pOff / (n : ℝ)) ^ 2 * ∑ ℓ : Fin K, (s ℓ - sMean) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs, hcoord, mul_pow, neg_sq, ← Finset.mul_sum]
    have hdev_le : ∑ ℓ : Fin K, (s ℓ - sMean) ^ 2 ≤ ∑ ℓ : Fin K, s ℓ ^ 2 := by
      have hid : ∑ ℓ : Fin K, (s ℓ - sMean) ^ 2 = ∑ ℓ : Fin K, s ℓ ^ 2 - (K : ℝ) * sMean ^ 2 := by
        simp_rw [fun ℓ ↦ show (s ℓ - sMean) ^ 2 = s ℓ ^ 2 - 2 * sMean * s ℓ + sMean ^ 2 by ring,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, show ∑ ℓ : Fin K, s ℓ =
            (K : ℝ) * sMean by dsimp [sMean]; rw [mul_inv_cancel_left₀ hK_pos.ne']]; ring
      linarith [mul_nonneg hK_pos.le (sq_nonneg sMean)]
    have hblock_sq : ∑ ℓ : Fin K, s ℓ ^ 2 ≤ (n : ℝ) * ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, sum_fin_mul_eq_sum_classes, Finset.mul_sum]
      refine Finset.sum_le_sum fun ℓ _ ↦ ?_
      simpa [Real.norm_eq_abs, sq_abs] using sq_sum_le_card_mul_sum_sq
        (s := (Finset.univ : Finset (Fin n))) (f := fun i ↦ x.ofLp (sampleIdx K n ℓ i))
    refine (hnorm_G_sq.symm ▸ mul_le_mul_of_nonneg_left (hdev_le.trans hblock_sq)
      (sq_nonneg _)).trans_eq ?_
    rw [mul_pow, div_pow]; conv_rhs => rw [div_pow, Real.sq_sqrt hn_pos.le]
    field_simp [hn_pos.ne']
  refine ⟨fun k ↦ ?_, fun idx ↦ ?_⟩
  · rw [halpha_eq k]
    linarith [mul_div_cancel₀ pOff hsqrt_n_pos.ne' ▸
      mul_le_mul_of_nonneg_left hspec_le hsqrt_n_pos.le]
  · have hdiv := div_le_div_of_nonneg_right hspec_le hsqrt_n_pos.le
    rw [div_div, Real.mul_self_sqrt hn_pos.le] at hdiv; rw [hbeta_eq idx, neg_div, neg_div]
    linarith

/-- Global optimality characterization for critical points `p` of `ceManifoldObjective d K n τ`
via spectral-norm upper bounds on `alphaVec` and `betaVec`. -/
theorem isMinOn_ceManifoldObjective_univ_iff_alpha_beta {d K n : ℕ} {τ : ℝ}
    (hK : 2 ≤ K) (hn : 1 ≤ n) (hd : K ≤ d) (hτ : 0 < τ) {p : UFMManifold d K n}
    (hp : p ∈ TauCeti.criticalPoints (ufmModel d K n) (ceManifoldObjective d K n τ)) :
    IsMinOn (ceManifoldObjective d K n τ) Set.univ p ↔
      (∀ k : Fin K, alphaVec τ (pointMatrix p.1) (pointMatrix p.2) k ≤
        -Real.sqrt n * Matrix.spectralNorm
          (logitGradMatrix K n (τ • ((pointMatrix p.1)ᵀ * pointMatrix p.2)))) ∧
      (∀ idx : Fin (K * n), betaVec τ (pointMatrix p.1) (pointMatrix p.2) idx ≤
        -Matrix.spectralNorm (logitGradMatrix K n (τ • ((pointMatrix p.1)ᵀ * pointMatrix p.2))) /
          Real.sqrt n) :=
  ⟨fun hmin ↦ alphaVec_betaVec_le_of_satisfiesNeuralCollapse hK hn
      ((isMinOn_ceManifoldObjective_univ_iff hK hn hd hτ p).mp hmin),
    fun ⟨halpha, hbeta⟩ ↦ isMinOn_of_criticalPoints_alphaVec_betaVec_le hK hn hτ hp halpha hbeta⟩

/-! ### Vanishing Multiplier `β_i = 0` (`\ref{lem:beta zero}`) -/

/-- Every column of `logitGradMatrix K n M` sums to zero when `1 ≤ K`. -/
theorem sum_col_logitGradMatrix_eq_zero {K n : ℕ} (hK : 1 ≤ K)
    (M : Matrix (Fin K) (Fin (K * n)) ℝ) (idx : Fin (K * n)) :
    ∑ ℓ : Fin K, logitGradMatrix K n M ℓ idx = 0 := by
  have hs : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  simp only [logitGradMatrix_apply, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_softmax hs (Matrix.frameCol M idx)]; simp

/-- If `2 ≤ K`, `τ ≠ 0`, `p ∈ criticalPoints`, and `β_i = 0` for some sample `i`, then all
classifier vectors `w_k` coincide with a single unit vector `w` and all `β_j = 0`. -/
theorem exists_frameCol_eq_of_betaVec_eq_zero {d K n : ℕ} {τ : ℝ} {p : UFMManifold d K n}
    (hK : 2 ≤ K) (hτ : τ ≠ 0)
    (hp : p ∈ TauCeti.criticalPoints (ufmModel d K n) (ceManifoldObjective d K n τ))
    (hbeta : ∃ idx : Fin (K * n), betaVec τ (pointMatrix p.1) (pointMatrix p.2) idx = 0) :
    ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ = 1 ∧
      (∀ k : Fin K, Matrix.frameCol (pointMatrix p.1) k = w) ∧
        ∀ j : Fin (K * n), betaVec τ (pointMatrix p.1) (pointMatrix p.2) j = 0 := by
  obtain ⟨idx, hidx0⟩ := hbeta
  have hK1 : 1 ≤ K := le_trans (by decide : 1 ≤ 2) hK
  have hKN_pos : (0 : ℝ) < ((K * n : ℕ) : ℝ) := by exact_mod_cast (Fin.pos idx)
  set W := pointMatrix p.1; set H := pointMatrix p.2
  set G := logitGradMatrix K n (τ • (Wᵀ * H)); set k := sampleClass idx
  set pSoft := Finset.univ.softmax (Matrix.frameCol (τ • (Wᵀ * H)) idx)
  have hs : (Finset.univ : Finset (Fin K)).Nonempty := ⟨k, Finset.mem_univ k⟩
  have hlin : ∑ ℓ : Fin K, G ℓ idx • Matrix.frameCol W ℓ = 0 := by
    rw [← show Matrix.frameCol (W * G) idx = 0 from by
      rw [(criticalPoints_eq_betaVec_smul_frameCol hp hτ).1 idx, hidx0, zero_smul]]
    ext r; simp [Matrix.frameCol_apply, Matrix.mul_apply, mul_comm]
  have hcomb : (pSoft k - 1) • Matrix.frameCol W k +
      ∑ ℓ ∈ Finset.univ.erase k, pSoft ℓ • Matrix.frameCol W ℓ = 0 := by
    have hscaled : ∑ ℓ : Fin K, ((K * n : ℕ) : ℝ) • (G ℓ idx • Matrix.frameCol W ℓ) = 0 := by
      rw [← Finset.smul_sum, hlin, smul_zero]
    simp_rw [show ∀ ℓ : Fin K, ((K * n : ℕ) : ℝ) • (G ℓ idx • Matrix.frameCol W ℓ) =
        (pSoft ℓ - if ℓ = k then 1 else 0) • Matrix.frameCol W ℓ from fun ℓ ↦ by
      dsimp only [G, pSoft, k]; rw [smul_smul, logitGradMatrix_apply,
        mul_inv_cancel_left₀ hKN_pos.ne']] at hscaled
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Finset.sum_congr rfl
        (g := fun ℓ ↦ pSoft ℓ • Matrix.frameCol W ℓ) fun ℓ hℓ ↦ by
      simp [Finset.ne_of_mem_erase hℓ]] at hscaled
    simp only [↓reduceIte] at hscaled; exact hscaled
  obtain ⟨ℓ₀, hℓ₀⟩ : (Finset.univ.erase k : Finset (Fin K)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
      Fintype.card_fin]; omega
  have hpSoft_pos : ∀ ℓ : Fin K, 0 < pSoft ℓ := fun ℓ ↦ Finset.softmax_pos hs _ ℓ
  have hdenom_eq : 1 - pSoft k = ∑ ℓ ∈ Finset.univ.erase k, pSoft ℓ := by
    linarith [Finset.sum_softmax hs (Matrix.frameCol (τ • (Wᵀ * H)) idx),
      Finset.add_sum_erase Finset.univ pSoft (Finset.mem_univ k)]
  have hdenom_pos : 0 < 1 - pSoft k :=
    hdenom_eq ▸ Finset.sum_pos (fun ℓ _ ↦ hpSoft_pos ℓ) ⟨ℓ₀, hℓ₀⟩
  let wt : Fin K → ℝ := fun ℓ ↦ pSoft ℓ / (1 - pSoft k)
  have hwt_sum : ∑ ℓ ∈ Finset.univ.erase k, wt ℓ = 1 := by
    simp only [wt, ← Finset.sum_div, ← hdenom_eq, div_self hdenom_pos.ne']
  have hwk_eq : Matrix.frameCol W k = ∑ ℓ ∈ Finset.univ.erase k, wt ℓ • Matrix.frameCol W ℓ := by
    have h1 : (1 - pSoft k) • Matrix.frameCol W k =
        ∑ ℓ ∈ Finset.univ.erase k, pSoft ℓ • Matrix.frameCol W ℓ := by
      rw [← neg_sub, neg_smul]; exact (eq_neg_of_add_eq_zero_right hcomb).symm
    rw [← eq_inv_smul_iff₀ hdenom_pos.ne'] at h1; rw [h1, Finset.smul_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [smul_smul, inv_mul_eq_div]
  have hconst_erase : ∀ ℓ ∈ Finset.univ.erase k, Matrix.frameCol W ℓ = Matrix.frameCol W ℓ₀ := by
    by_contra hnot; push Not at hnot; obtain ⟨ℓ, hℓ, hne⟩ := hnot
    have hlt : ‖Matrix.frameCol W k‖ < 1 := by
      rw [hwk_eq]; exact norm_sum_lt_of_strictConvexSpace
        (fun j _ ↦ div_nonneg (hpSoft_pos j).le hdenom_pos.le) hwt_sum hℓ hℓ₀ hne
        (div_pos (hpSoft_pos ℓ) hdenom_pos).ne' (div_pos (hpSoft_pos ℓ₀) hdenom_pos).ne'
        (fun j _ ↦ le_of_eq (norm_frameCol_pointMatrix p.1 j))
    linarith [norm_frameCol_pointMatrix p.1 k]
  have hW_all : ∀ ℓ : Fin K, Matrix.frameCol W ℓ = Matrix.frameCol W ℓ₀ := fun ℓ ↦ by
    by_cases hℓk : ℓ = k
    · rw [hℓk, hwk_eq, Finset.sum_congr rfl fun j hj ↦ by rw [hconst_erase j hj],
        ← Finset.sum_smul, hwt_sum, one_smul]
    · exact hconst_erase ℓ (Finset.mem_erase.mpr ⟨hℓk, Finset.mem_univ ℓ⟩)
  refine ⟨Matrix.frameCol W ℓ₀, norm_frameCol_pointMatrix p.1 ℓ₀, hW_all, fun j ↦ ?_⟩
  rw [betaVec_eq_inner_frameCol, show Matrix.frameCol (W * G) j = 0 from by
    ext r; simp only [Matrix.frameCol_apply, Matrix.mul_apply, PiLp.zero_apply]
    simp_rw [show ∀ ℓ : Fin K, W r ℓ = Matrix.frameCol W ℓ₀ r from
      fun ℓ ↦ congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v r) (hW_all ℓ), ← Finset.mul_sum]
    dsimp only [G]; rw [sum_col_logitGradMatrix_eq_zero hK1 _ j, mul_zero], inner_zero_right]

end Papers.arxiv_2209_09211

end
