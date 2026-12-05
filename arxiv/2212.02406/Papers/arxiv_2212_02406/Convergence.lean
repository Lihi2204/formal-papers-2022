module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Engsig, Qingjie Yang,
   "Generalization of Higher Order Methods for Fast Iterative Matrix Inversion Suitable for GPU
   Acceleration", arXiv:2212.02406 (v1), https://arxiv.org/abs/2212.02406. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2212_02406.AlgebraicIdentities
public import Papers.arxiv_2212_02406.TracePreconditioning

import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Nested Neumann Matrix Inversion: Convergence and Condition-Number Bounds

This module proves the spectral-norm convergence theorems, order-`(L + 1)` asymptotic rate,
condition-number iteration thresholds, and concrete non-vacuity witnesses for Nested Neumann
matrix inversion and linear system resolution from *Generalization of Higher Order Methods for
Fast Iterative Matrix Inversion Suitable for GPU Acceleration* (`arXiv:2212.02406v1`). All
declarations live inside `namespace Papers.arxiv_2212_02406` under standard Lean axioms.

## Main declarations

- `isUnit_of_l2_opNorm_one_sub_mul_lt_one`, `isUnit_of_l2_opNorm_one_sub_lt_one`,
  `inv_sub_neumannSeries`, `l2_opNorm_neumannSeries_sub_inv_le`, `tendsto_neumannSeries_inv`:
  invertibility and geometric convergence of the truncated Neumann series.
- `l2_opNorm_one_sub_neumannSeries_mul_lt_one`, `l2_opNorm_one_sub_nestedNeumann_mul_lt_one`,
  `inv_sub_nestedNeumann`, `l2_opNorm_nestedNeumann_sub_inv_le`, `tendsto_nestedNeumann_inv_nests`,
  `tendsto_nestedNeumann_inv_depth`, `tendsto_nestedNeumann_inv_of_matrix_precond_nests`,
  `tendsto_nestedNeumann_inv_of_matrix_precond_depth`, `tendsto_nestedNeumann_inv_of_posDef_trace`,
  `tendsto_alg1DenseNN_inv_of_posDef_nests`, `tendsto_alg1DenseNN_inv_of_posDef_depth`,
  `tendsto_alg2SparseFactorizedNS_of_posDef`: contraction and convergence of Nested Neumann and
  Algorithms 1 and 2.
- `l2_opNorm_nnLinearSystemApprox_sub_le`, `tendsto_nnLinearSystemApprox_nests`,
  `tendsto_nnLinearSystemApprox_depth`: error bound and convergence for normal-equation linear
  systems `A * X = B`.
- `tendsto_newtonIter_inv`, `tendsto_chebyshevIter_inv`,
  `tendsto_chebyshevNeumannSeries_inv_outer`, `tendsto_chebyshevNeumannSeries_inv_inner`,
  `tendsto_newtonNeumannSeries_inv_outer`, `tendsto_newtonNeumannSeries_inv_inner`: convergence of
  Newton, Chebyshev, Chebyshev–Neumann, and Newton–Neumann iterations.
- `nestedNeumann_sub_inv_eq`, `nestedNeumann_succ_sub_inv_eq`,
  `l2_opNorm_nestedNeumann_succ_sub_inv_le`, `exists_rate_tendsto_nestedNeumann_of_isHermitian`:
  order-`(L + 1)` error recurrence and exact asymptotic rate limit for Hermitian matrices.
- `nnRequiredNests`, `nnRequiredNests_one`, `nnRequiredNests_rpow_eq`,
  `inv_l2_opNorm_inv_sq_le_eigenvalues_conjTranspose_mul_self`,
  `re_trace_conjTranspose_mul_self_le`,
  `l2_opNorm_one_sub_trace_inv_conjTranspose_mul_self_le`,
  `l2_opNorm_nnLinearSystemApprox_sub_lt_of_cond`,
  `l2_opNorm_nnLinearSystemApprox_sub_lt_of_logb`: condition-number contraction and nest bounds.
- `twoByTwoPosDef_alg1DenseNN_tendsto`, `twoByTwoShear_nnLinearSystemApprox_tendsto`: concrete
  `2 × 2` convergence witnesses.

## Source correspondence

- `nestedNeumann.tex` (`arXiv:2212.02406v1`):
  - : `isUnit_of_l2_opNorm_one_sub_mul_lt_one`,
    `isUnit_of_l2_opNorm_one_sub_lt_one`, `inv_sub_neumannSeries`,
    `l2_opNorm_neumannSeries_sub_inv_le`, `tendsto_neumannSeries_inv`.
  - Theorem, Proposition 1, Proof 2:
    `l2_opNorm_one_sub_neumannSeries_mul_lt_one`, `l2_opNorm_one_sub_nestedNeumann_mul_lt_one`,
    `inv_sub_nestedNeumann`, `l2_opNorm_nestedNeumann_sub_inv_le`,
    `tendsto_nestedNeumann_inv_nests`, `tendsto_nestedNeumann_inv_depth`,
    `tendsto_nestedNeumann_inv_of_matrix_precond_nests`,
    `tendsto_nestedNeumann_inv_of_matrix_precond_depth`,
    `tendsto_nestedNeumann_inv_of_posDef_trace`, `tendsto_alg1DenseNN_inv_of_posDef_nests`,
    `tendsto_alg1DenseNN_inv_of_posDef_depth`, `tendsto_alg2SparseFactorizedNS_of_posDef`.
  - Corollary 3: `l2_opNorm_nnLinearSystemApprox_sub_le`,
    `tendsto_nnLinearSystemApprox_nests`, `tendsto_nnLinearSystemApprox_depth`.
  - Corollary 4:
    `tendsto_newtonIter_inv`, `tendsto_chebyshevIter_inv`,
    `tendsto_chebyshevNeumannSeries_inv_outer`, `tendsto_chebyshevNeumannSeries_inv_inner`,
    `tendsto_newtonNeumannSeries_inv_outer`, `tendsto_newtonNeumannSeries_inv_inner`.
  - Proof 5: `nestedNeumann_sub_inv_eq`,
    `nestedNeumann_succ_sub_inv_eq`, `l2_opNorm_nestedNeumann_succ_sub_inv_le`,
    `exists_rate_tendsto_nestedNeumann_of_isHermitian`.
  - Corollary 5: `nnRequiredNests`,
    `nnRequiredNests_def`, `nnRequiredNests_one`, `nnRequiredNests_rpow_eq`,
    `inv_l2_opNorm_inv_sq_le_eigenvalues_conjTranspose_mul_self`,
    `re_trace_conjTranspose_mul_self_le`,
    `l2_opNorm_one_sub_trace_inv_conjTranspose_mul_self_le`,
    `l2_opNorm_nnLinearSystemApprox_sub_lt_of_cond`,
    `l2_opNorm_nnLinearSystemApprox_sub_lt_of_logb`.
-/

public section

namespace Papers.arxiv_2212_02406

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder InnerProductSpace
open Filter Topology Matrix

section PrivateHelpers

private lemma l2_opNorm_pow_le {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    (M : Matrix n n 𝕜) {m : ℕ} (hm : 0 < m) :
    ‖M ^ m‖ ≤ ‖M‖ ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  clear hm
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

private lemma tendsto_finset_sum_nhds {α ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset α) (g : α → ι → M) {F : Filter ι} (l : α → M)
    (hg : ∀ a ∈ s, Tendsto (g a) F (𝓝 (l a))) :
    Tendsto (fun x ↦ ∑ a ∈ s, g a x) F (𝓝 (∑ a ∈ s, l a)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact tendsto_const_nhds
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hg a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private lemma tendsto_matrix_mul_const {n k 𝕜 ι : Type*} [Fintype n] [RCLike 𝕜]
    {f : ι → Matrix n n 𝕜} {F : Filter ι} {L : Matrix n n 𝕜} (C : Matrix n k 𝕜)
    (hf : Tendsto f F (𝓝 L)) :
    Tendsto (fun x ↦ f x * C) F (𝓝 (L * C)) := by
  change Tendsto (fun x r c ↦ (f x * C) r c) F (𝓝 fun r c ↦ (L * C) r c)
  rw [tendsto_pi_nhds]
  intro r
  rw [tendsto_pi_nhds]
  intro c
  simp only [Matrix.mul_apply]
  exact tendsto_finset_sum_nhds Finset.univ (fun l x ↦ f x r l * C l c) (fun l ↦ L r l * C l c)
    fun l _ ↦ (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hf r) l).mul_const (C l c)

private lemma tendsto_mul_pow_sub_one_left (c : ℕ) (hc : 1 ≤ c) :
    Tendsto (fun T : ℕ ↦ (T + 1) * c - 1) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun T hT ↦ ?_⟩
  have hmul : b + 1 ≤ (T + 1) * c := by nlinarith
  omega

private lemma tendsto_mul_pow_sub_one_right (c d : ℕ) (hc : 1 ≤ c) (hd : 2 ≤ d) :
    Tendsto (fun i : ℕ ↦ c * d ^ (i + 1) - 1) atTop atTop := by
  have hpow : Tendsto (fun i : ℕ ↦ d ^ (i + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by omega)).comp (tendsto_add_atTop_nat 1)
  refine tendsto_atTop_atTop.mpr fun b ↦ ?_
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hpow (b + 1)
  refine ⟨N, fun i hi ↦ ?_⟩
  have hi' := hN i hi
  have hmul : b + 1 ≤ c * d ^ (i + 1) := by nlinarith
  omega

private lemma pi_norm_eq_sup'_of_nonneg {n : Type*} [Fintype n] [Nonempty n] (f : n → ℝ)
    (hf : ∀ j, 0 ≤ f j) :
    ‖f‖ = Finset.univ.sup' Finset.univ_nonempty f := by
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg ?_).2 fun j ↦ ?_
    · obtain ⟨j₀⟩ := ‹Nonempty n›
      exact (hf j₀).trans (Finset.le_sup' f (Finset.mem_univ j₀))
    · rw [Real.norm_of_nonneg (hf j)]
      exact Finset.le_sup' f (Finset.mem_univ j)
  · refine Finset.sup'_le Finset.univ_nonempty f fun j _ ↦ ?_
    simpa [Real.norm_of_nonneg (hf j)] using norm_le_pi_norm f j

end PrivateHelpers

/-! ### Invertibility and truncated Neumann series convergence -/

section NeumannConvergence

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- If `‖1 - φ * W‖ < 1` in the `ℓ₂` operator norm, then `φ * W`, `φ`, and `W` are invertible. -/
theorem isUnit_of_l2_opNorm_one_sub_mul_lt_one {W φ : Matrix n n 𝕜}
    (h : ‖(1 : Matrix n n 𝕜) - φ * W‖ < 1) :
    IsUnit (φ * W) ∧ IsUnit φ ∧ IsUnit W := by
  have hφW : IsUnit (φ * W) := by
    simpa [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one h
  have hdet : IsUnit (φ.det * W.det) := by
    rw [← det_mul]
    exact (φ * W).isUnit_iff_isUnit_det.mp hφW
  rcases IsUnit.mul_iff.mp hdet with ⟨hφ, hW⟩
  exact ⟨hφW, φ.isUnit_iff_isUnit_det.mpr hφ, W.isUnit_iff_isUnit_det.mpr hW⟩

/-- If `‖1 - W‖ < 1` in the `ℓ₂` operator norm, then `W` is invertible. -/
theorem isUnit_of_l2_opNorm_one_sub_lt_one {W : Matrix n n 𝕜}
    (h : ‖(1 : Matrix n n 𝕜) - W‖ < 1) : IsUnit W :=
  (isUnit_of_l2_opNorm_one_sub_mul_lt_one (φ := 1) (by simpa using h)).2.2

/-- Exact residual formula for the `L`-th order truncated Neumann series when `W` is invertible:
`W⁻¹ - neumannSeries W φ L = (1 - φ * W) ^ (L + 1) * W⁻¹`. -/
theorem inv_sub_neumannSeries {W : Matrix n n 𝕜} (hW : IsUnit W) (φ : Matrix n n 𝕜) (L : ℕ) :
    W⁻¹ - neumannSeries W φ L = (1 - φ * W) ^ (L + 1) * W⁻¹ := by
  have hdet : IsUnit W.det := W.isUnit_iff_isUnit_det.mp hW
  have hres := congrArg (· * W⁻¹) (one_sub_neumannSeries_mul W φ L)
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv W hdet,
    Matrix.mul_one] at hres
  exact hres

/-- Operator-norm error bound for the `L`-th order truncated Neumann series:
`‖neumannSeries W φ L - W⁻¹‖ ≤ ‖1 - φ * W‖ ^ (L + 1) * ‖W⁻¹‖`. -/
theorem l2_opNorm_neumannSeries_sub_inv_le {W : Matrix n n 𝕜} (hW : IsUnit W)
    (φ : Matrix n n 𝕜) (L : ℕ) :
    ‖neumannSeries W φ L - W⁻¹‖ ≤ ‖(1 : Matrix n n 𝕜) - φ * W‖ ^ (L + 1) * ‖W⁻¹‖ := by
  rw [← norm_neg, neg_sub, inv_sub_neumannSeries hW]
  exact (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (l2_opNorm_pow_le _ (Nat.succ_pos L)) (norm_nonneg _))

/-- If `‖1 - φ * W‖ < 1`, then the truncated Neumann series `neumannSeries W φ L` converges to
`W⁻¹` as `L → ∞`. -/
theorem tendsto_neumannSeries_inv {W φ : Matrix n n 𝕜}
    (h : ‖(1 : Matrix n n 𝕜) - φ * W‖ < 1) :
    Tendsto (neumannSeries W φ) atTop (𝓝 W⁻¹) := by
  have hW : IsUnit W := (isUnit_of_l2_opNorm_one_sub_mul_lt_one h).2.2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun L ↦ norm_nonneg _) (l2_opNorm_neumannSeries_sub_inv_le hW φ) ?_
  have hpow : Tendsto (fun L : ℕ ↦ ‖(1 : Matrix n n 𝕜) - φ * W‖ ^ (L + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h).comp (tendsto_add_atTop_nat 1)
  simpa using hpow.mul_const ‖W⁻¹‖

end NeumannConvergence

/-! ### Nested Neumann contraction and convergence -/

section NestedNeumannConvergence

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- The strict contraction condition `‖1 - φ * W‖ < 1` is preserved by a single `L`-th order
truncated Neumann update. -/
theorem l2_opNorm_one_sub_neumannSeries_mul_lt_one {W φ : Matrix n n 𝕜}
    (h : ‖(1 : Matrix n n 𝕜) - φ * W‖ < 1) (L : ℕ) :
    ‖(1 : Matrix n n 𝕜) - neumannSeries W φ L * W‖ < 1 := by
  rw [one_sub_neumannSeries_mul]
  exact (l2_opNorm_pow_le _ (Nat.succ_pos L)).trans_lt
    (pow_lt_one₀ (norm_nonneg _) h (Nat.succ_ne_zero L))

/-- If `‖1 - φ₀ * W‖ < 1`, then `‖1 - nestedNeumann W φ₀ L i * W‖ < 1` for all `L, i : ℕ`. -/
theorem l2_opNorm_one_sub_nestedNeumann_mul_lt_one {W φ₀ : Matrix n n 𝕜}
    (h : ‖(1 : Matrix n n 𝕜) - φ₀ * W‖ < 1) (L i : ℕ) :
    ‖(1 : Matrix n n 𝕜) - nestedNeumann W φ₀ L i * W‖ < 1 := by
  rw [one_sub_nestedNeumann_mul]
  exact (l2_opNorm_pow_le _ (Nat.one_le_pow i (L + 1) (Nat.succ_pos L))).trans_lt
    (pow_lt_one₀ (norm_nonneg _) h (pow_ne_zero i (Nat.succ_ne_zero L)))

/-- Exact residual formula for Nested Neumann after `i` nests of depth `L`:
`W⁻¹ - nestedNeumann W φ₀ L i = (1 - φ₀ * W) ^ ((L + 1) ^ i) * W⁻¹`. -/
theorem inv_sub_nestedNeumann {W : Matrix n n 𝕜} (hW : IsUnit W)
    (φ₀ : Matrix n n 𝕜) (L i : ℕ) :
    W⁻¹ - nestedNeumann W φ₀ L i = (1 - φ₀ * W) ^ ((L + 1) ^ i) * W⁻¹ := by
  rw [nestedNeumann_eq_neumannSeries, inv_sub_neumannSeries hW,
    Nat.sub_add_cancel (Nat.one_le_pow i (L + 1) (Nat.succ_pos L))]

/-- Operator-norm error bound for Nested Neumann after `i` nests of depth `L`:
`‖nestedNeumann W φ₀ L i - W⁻¹‖ ≤ ‖1 - φ₀ * W‖ ^ ((L + 1) ^ i) * ‖W⁻¹‖`. -/
theorem l2_opNorm_nestedNeumann_sub_inv_le {W : Matrix n n 𝕜} (hW : IsUnit W)
    (φ₀ : Matrix n n 𝕜) (L i : ℕ) :
    ‖nestedNeumann W φ₀ L i - W⁻¹‖ ≤ ‖(1 : Matrix n n 𝕜) - φ₀ * W‖ ^ ((L + 1) ^ i) * ‖W⁻¹‖ := by
  rw [← norm_neg, neg_sub, inv_sub_nestedNeumann hW]
  exact (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right
      (l2_opNorm_pow_le _ (Nat.one_le_pow i (L + 1) (Nat.succ_pos L))) (norm_nonneg _))

/-- Convergence of Nested Neumann as the nest index `i → ∞` for any positive inception depth
`1 ≤ L` under `‖1 - φ₀ * W‖ < 1`. -/
theorem tendsto_nestedNeumann_inv_nests {W φ₀ : Matrix n n 𝕜}
    (h : ‖(1 : Matrix n n 𝕜) - φ₀ * W‖ < 1) {L : ℕ} (hL : 1 ≤ L) :
    Tendsto (fun i ↦ nestedNeumann W φ₀ L i) atTop (𝓝 W⁻¹) := by
  have hW : IsUnit W := (isUnit_of_l2_opNorm_one_sub_mul_lt_one h).2.2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun i ↦ norm_nonneg _) (l2_opNorm_nestedNeumann_sub_inv_le hW φ₀ L) ?_
  have hexp : Tendsto (fun i : ℕ ↦ (L + 1) ^ i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by omega)
  have hpow : Tendsto (fun i : ℕ ↦ ‖(1 : Matrix n n 𝕜) - φ₀ * W‖ ^ ((L + 1) ^ i)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h).comp hexp
  simpa using hpow.mul_const ‖W⁻¹‖

/-- Convergence of Nested Neumann as the inception depth `L → ∞` for any positive nest index
`1 ≤ i` under `‖1 - φ₀ * W‖ < 1`. -/
theorem tendsto_nestedNeumann_inv_depth {W φ₀ : Matrix n n 𝕜}
    (h : ‖(1 : Matrix n n 𝕜) - φ₀ * W‖ < 1) {i : ℕ} (hi : 1 ≤ i) :
    Tendsto (fun L ↦ nestedNeumann W φ₀ L i) atTop (𝓝 W⁻¹) := by
  have hW : IsUnit W := (isUnit_of_l2_opNorm_one_sub_mul_lt_one h).2.2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun L ↦ norm_nonneg _)
    (fun L ↦ l2_opNorm_nestedNeumann_sub_inv_le hW φ₀ L i) ?_
  have hexp : Tendsto (fun L : ℕ ↦ (L + 1) ^ i) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun L hL ↦
      le_trans (by omega) (Nat.le_self_pow (by omega) (L + 1))⟩
  have hpow : Tendsto (fun L : ℕ ↦ ‖(1 : Matrix n n 𝕜) - φ₀ * W‖ ^ ((L + 1) ^ i)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h).comp hexp
  simpa using hpow.mul_const ‖W⁻¹‖

/-- Right-multiplication identity `(Θ * W)⁻¹ * Θ = W⁻¹` whenever `Θ * W` is invertible. -/
theorem mul_inv_of_isUnit_mul {Θ W : Matrix n n 𝕜} (hΘW : IsUnit (Θ * W)) :
    (Θ * W)⁻¹ * Θ = W⁻¹ := by
  have hdet : IsUnit (Θ.det * W.det) := by
    rw [← det_mul]
    exact (Θ * W).isUnit_iff_isUnit_det.mp hΘW
  have hdetΘ : IsUnit Θ.det := (IsUnit.mul_iff.mp hdet).1
  rw [Matrix.mul_inv_rev Θ W, Matrix.mul_assoc, nonsing_inv_mul Θ hdetΘ, Matrix.mul_one]

/-- Preconditioned Nested Neumann convergence as `i → ∞` (`1 ≤ L`) when `‖1 - φ₀ * (Θ * W)‖ < 1`. -/
theorem tendsto_nestedNeumann_inv_of_matrix_precond_nests {W Θ φ₀ : Matrix n n 𝕜}
    (h : ‖(1 : Matrix n n 𝕜) - φ₀ * (Θ * W)‖ < 1) {L : ℕ} (hL : 1 ≤ L) :
    Tendsto (fun i ↦ nestedNeumann (Θ * W) φ₀ L i * Θ) atTop (𝓝 W⁻¹) := by
  have hΘW : IsUnit (Θ * W) := (isUnit_of_l2_opNorm_one_sub_mul_lt_one h).2.2
  rw [← mul_inv_of_isUnit_mul hΘW]
  exact (tendsto_nestedNeumann_inv_nests h hL).mul_const Θ

/-- Preconditioned Nested Neumann convergence as `L → ∞` (`1 ≤ i`) when `‖1 - φ₀ * (Θ * W)‖ < 1`. -/
theorem tendsto_nestedNeumann_inv_of_matrix_precond_depth {W Θ φ₀ : Matrix n n 𝕜}
    (h : ‖(1 : Matrix n n 𝕜) - φ₀ * (Θ * W)‖ < 1) {i : ℕ} (hi : 1 ≤ i) :
    Tendsto (fun L ↦ nestedNeumann (Θ * W) φ₀ L i * Θ) atTop (𝓝 W⁻¹) := by
  have hΘW : IsUnit (Θ * W) := (isUnit_of_l2_opNorm_one_sub_mul_lt_one h).2.2
  rw [← mul_inv_of_isUnit_mul hΘW]
  exact (tendsto_nestedNeumann_inv_depth h hi).mul_const Θ

/-- Every positive definite matrix is invertible. -/
theorem isUnit_of_posDef {W : Matrix n n 𝕜} (hW : W.PosDef) : IsUnit W :=
  mulVec_injective_iff_isUnit.mp (hW.posSemidef.posDef_iff_mulVec_injective.mp hW)

private lemma posDef_trace_inv_contr [Nonempty n] {W : Matrix n n 𝕜} (hW : W.PosDef) :
    ‖(1 : Matrix n n 𝕜) - 1 * ((W.trace⁻¹ • (1 : Matrix n n 𝕜)) * W)‖ < 1 := by
  rw [Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul]
  exact l2_opNorm_one_sub_trace_inv_smul_lt_one hW

/-- Trace-preconditioned Nested Neumann converges to `W⁻¹` as `i → ∞` (`1 ≤ L`) for every
positive definite matrix `W` on a nonempty index type. -/
theorem tendsto_nestedNeumann_inv_of_posDef_trace [Nonempty n] {W : Matrix n n 𝕜}
    (hW : W.PosDef) {L : ℕ} (hL : 1 ≤ L) :
    Tendsto (fun i ↦ nestedNeumann (W.trace⁻¹ • W) 1 L i * (W.trace⁻¹ • 1)) atTop (𝓝 W⁻¹) := by
  simpa [Matrix.smul_mul] using
    tendsto_nestedNeumann_inv_of_matrix_precond_nests (posDef_trace_inv_contr hW) hL

/-- Convergence of Algorithm 1 (`alg1DenseNN`) to `W⁻¹` as `i → ∞` (`1 ≤ L`) for every positive
definite matrix `W` on a nonempty index type. -/
theorem tendsto_alg1DenseNN_inv_of_posDef_nests [Nonempty n] {W : Matrix n n 𝕜}
    (hW : W.PosDef) {L : ℕ} (hL : 1 ≤ L) :
    Tendsto (fun i ↦ alg1DenseNN W L i) atTop (𝓝 W⁻¹) := by
  simp_rw [alg1DenseNN_eq_nestedNeumann]
  exact tendsto_nestedNeumann_inv_of_posDef_trace hW hL

/-- Convergence of Algorithm 1 (`alg1DenseNN`) to `W⁻¹` as `L → ∞` (`1 ≤ i`) for every positive
definite matrix `W` on a nonempty index type. -/
theorem tendsto_alg1DenseNN_inv_of_posDef_depth [Nonempty n] {W : Matrix n n 𝕜}
    (hW : W.PosDef) {i : ℕ} (hi : 1 ≤ i) :
    Tendsto (fun L ↦ alg1DenseNN W L i) atTop (𝓝 W⁻¹) := by
  simp_rw [alg1DenseNN_eq_nestedNeumann]
  simpa [Matrix.smul_mul] using
    tendsto_nestedNeumann_inv_of_matrix_precond_depth (posDef_trace_inv_contr hW) hi

/-- Convergence of Algorithm 2 (`alg2SparseFactorizedNS W B s`) to `W⁻¹ * B` as `s → ∞` for every
positive definite matrix `W` on a nonempty index type. -/
theorem tendsto_alg2SparseFactorizedNS_of_posDef [Nonempty n] {W : Matrix n n 𝕜}
    (hW : W.PosDef) {k : Type*} (B : Matrix n k 𝕜) :
    Tendsto (fun s ↦ alg2SparseFactorizedNS W B s) atTop (𝓝 (W⁻¹ * B)) := by
  have hnorm : ‖(1 : Matrix n n 𝕜) - 1 * (W.trace⁻¹ • W)‖ < 1 := by
    rw [Matrix.one_mul]
    exact l2_opNorm_one_sub_trace_inv_smul_lt_one hW
  have hΘW : IsUnit ((W.trace⁻¹ • (1 : Matrix n n 𝕜)) * W) := by
    rw [Matrix.smul_mul, Matrix.one_mul]
    exact (isUnit_of_l2_opNorm_one_sub_mul_lt_one hnorm).2.2
  have hinv : (W.trace⁻¹ • W)⁻¹ * ((W.trace⁻¹ • (1 : Matrix n n 𝕜)) * B) = W⁻¹ * B := by
    have hpre : (W.trace⁻¹ • W)⁻¹ * (W.trace⁻¹ • (1 : Matrix n n 𝕜)) = W⁻¹ := by
      simpa [Matrix.smul_mul] using mul_inv_of_isUnit_mul hΘW
    rw [← Matrix.mul_assoc, hpre]
  have hseq : Tendsto (fun s : ℕ ↦ 2 ^ s - 1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hns : Tendsto (fun s ↦ neumannSeries (W.trace⁻¹ • W) 1 (2 ^ s - 1)) atTop
      (𝓝 (W.trace⁻¹ • W)⁻¹) := (tendsto_neumannSeries_inv hnorm).comp hseq
  have hfun : (fun s ↦ alg2SparseFactorizedNS W B s) =
      fun s ↦ neumannSeries (W.trace⁻¹ • W) 1 (2 ^ s - 1) *
        ((W.trace⁻¹ • (1 : Matrix n n 𝕜)) * B) := by
    ext s
    rw [alg2SparseFactorizedNS_eq_neumannSeries_mul, Matrix.smul_mul, Matrix.one_mul]
  rw [hfun]
  exact hinv ▸ tendsto_matrix_mul_const _ hns

end NestedNeumannConvergence

/-! ### Normal-equation linear system convergence (Corollary 3) -/

section LinearSystemConvergence

variable {n k 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- Quantitative error bound for the normal-equation Nested Neumann linear solver
`nnLinearSystemApprox A B L i` approximating `A⁻¹ * B`. -/
theorem l2_opNorm_nnLinearSystemApprox_sub_le [Nonempty n] [Fintype k] [DecidableEq k]
    {A : Matrix n n 𝕜} (hA : IsUnit A) (B : Matrix n k 𝕜) (L i : ℕ) :
    ‖nnLinearSystemApprox A B L i - A⁻¹ * B‖ ≤
      ‖(1 : Matrix n n 𝕜) - (Aᴴ * A).trace⁻¹ • (Aᴴ * A)‖ ^ ((L + 1) ^ (i + 1)) *
        ‖A⁻¹ * B‖ := by
  let W : Matrix n n 𝕜 := Aᴴ * A
  let θ : 𝕜 := W.trace⁻¹
  have hnorm : ‖(1 : Matrix n n 𝕜) - 1 * (θ • W)‖ < 1 := by
    rw [Matrix.one_mul]
    exact l2_opNorm_one_sub_trace_inv_conjTranspose_mul_self_lt_one hA
  have hθW : IsUnit (θ • W) := (isUnit_of_l2_opNorm_one_sub_mul_lt_one hnorm).2.2
  have hinv : (θ • W)⁻¹ * (θ • (1 : Matrix n n 𝕜)) = W⁻¹ := by
    have h1 : (θ • (1 : Matrix n n 𝕜)) * W = θ • W := by rw [Matrix.smul_mul, Matrix.one_mul]
    rw [← h1]
    exact mul_inv_of_isUnit_mul (h1 ▸ hθW)
  have hsol : (θ • W)⁻¹ * (θ • (Aᴴ * B)) = A⁻¹ * B := by
    calc
      (θ • W)⁻¹ * (θ • (Aᴴ * B)) = (θ • W)⁻¹ * ((θ • (1 : Matrix n n 𝕜)) * (Aᴴ * B)) := by
        rw [Matrix.smul_mul, Matrix.one_mul]
      _ = ((θ • W)⁻¹ * (θ • (1 : Matrix n n 𝕜))) * (Aᴴ * B) := by rw [Matrix.mul_assoc]
      _ = (W⁻¹ * Aᴴ) * B := by rw [hinv, Matrix.mul_assoc]
      _ = A⁻¹ * B := by rw [inv_conjTranspose_mul_self_mul_conjTranspose hA]
  have hdiff : A⁻¹ * B - nnLinearSystemApprox A B L i =
      (1 - 1 * (θ • W)) ^ ((L + 1) ^ (i + 1)) * (A⁻¹ * B) := by
    rw [nnLinearSystemApprox_def, ← hsol, ← Matrix.sub_mul, inv_sub_nestedNeumann hθW,
      Matrix.mul_assoc, hsol]
  rw [← norm_neg, neg_sub, hdiff, Matrix.one_mul]
  exact (l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right
      (l2_opNorm_pow_le _ (Nat.one_le_pow (i + 1) (L + 1) (Nat.succ_pos L))) (norm_nonneg _))

private lemma tendsto_normal_precond_inv [Nonempty n] {A : Matrix n n 𝕜} (hA : IsUnit A) :
    ((Aᴴ * A).trace⁻¹ • (Aᴴ * A))⁻¹ * ((Aᴴ * A).trace⁻¹ • (1 : Matrix n n 𝕜)) =
      (Aᴴ * A)⁻¹ := by
  have hnorm : ‖(1 : Matrix n n 𝕜) - 1 * ((Aᴴ * A).trace⁻¹ • (Aᴴ * A))‖ < 1 := by
    rw [Matrix.one_mul]
    exact l2_opNorm_one_sub_trace_inv_conjTranspose_mul_self_lt_one hA
  have hθW : IsUnit (((Aᴴ * A).trace⁻¹ • (1 : Matrix n n 𝕜)) * (Aᴴ * A)) := by
    rw [Matrix.smul_mul, Matrix.one_mul]
    exact (isUnit_of_l2_opNorm_one_sub_mul_lt_one hnorm).2.2
  simpa [Matrix.smul_mul] using mul_inv_of_isUnit_mul hθW

/-- Convergence of `nnLinearSystemApprox A B L i` to `A⁻¹ * B` as `i → ∞` for any positive
inception depth `1 ≤ L` and nonsingular `A`. -/
theorem tendsto_nnLinearSystemApprox_nests [Nonempty n] {A : Matrix n n 𝕜}
    (hA : IsUnit A) (B : Matrix n k 𝕜) {L : ℕ} (hL : 1 ≤ L) :
    Tendsto (fun i ↦ nnLinearSystemApprox A B L i) atTop (𝓝 (A⁻¹ * B)) := by
  have hnorm : ‖(1 : Matrix n n 𝕜) - 1 * ((Aᴴ * A).trace⁻¹ • (Aᴴ * A))‖ < 1 := by
    rw [Matrix.one_mul]
    exact l2_opNorm_one_sub_trace_inv_conjTranspose_mul_self_lt_one hA
  have hnest := (tendsto_nestedNeumann_inv_nests hnorm hL).comp (tendsto_add_atTop_nat 1)
  have hsol : ((Aᴴ * A).trace⁻¹ • (Aᴴ * A))⁻¹ *
      (((Aᴴ * A).trace⁻¹ • (1 : Matrix n n 𝕜)) * (Aᴴ * B)) = A⁻¹ * B := by
    rw [← Matrix.mul_assoc, tendsto_normal_precond_inv hA, ← Matrix.mul_assoc,
      inv_conjTranspose_mul_self_mul_conjTranspose hA]
  have hfun : (fun i ↦ nnLinearSystemApprox A B L i) =
      fun i ↦ nestedNeumann ((Aᴴ * A).trace⁻¹ • (Aᴴ * A)) 1 L (i + 1) *
        (((Aᴴ * A).trace⁻¹ • (1 : Matrix n n 𝕜)) * (Aᴴ * B)) := by
    ext i
    rw [nnLinearSystemApprox_def, Matrix.smul_mul, Matrix.one_mul]
  rw [hfun]
  exact hsol ▸ tendsto_matrix_mul_const _ hnest

/-- Convergence of `nnLinearSystemApprox A B L i` to `A⁻¹ * B` as `L → ∞` for every nest index
`i : ℕ` and nonsingular `A`. -/
theorem tendsto_nnLinearSystemApprox_depth [Nonempty n] {A : Matrix n n 𝕜}
    (hA : IsUnit A) (B : Matrix n k 𝕜) (i : ℕ) :
    Tendsto (fun L ↦ nnLinearSystemApprox A B L i) atTop (𝓝 (A⁻¹ * B)) := by
  have hnorm : ‖(1 : Matrix n n 𝕜) - 1 * ((Aᴴ * A).trace⁻¹ • (Aᴴ * A))‖ < 1 := by
    rw [Matrix.one_mul]
    exact l2_opNorm_one_sub_trace_inv_conjTranspose_mul_self_lt_one hA
  have hnest := tendsto_nestedNeumann_inv_depth hnorm (Nat.succ_pos i)
  have hsol : ((Aᴴ * A).trace⁻¹ • (Aᴴ * A))⁻¹ *
      (((Aᴴ * A).trace⁻¹ • (1 : Matrix n n 𝕜)) * (Aᴴ * B)) = A⁻¹ * B := by
    rw [← Matrix.mul_assoc, tendsto_normal_precond_inv hA, ← Matrix.mul_assoc,
      inv_conjTranspose_mul_self_mul_conjTranspose hA]
  have hfun : (fun L ↦ nnLinearSystemApprox A B L i) =
      fun L ↦ nestedNeumann ((Aᴴ * A).trace⁻¹ • (Aᴴ * A)) 1 L (i + 1) *
        (((Aᴴ * A).trace⁻¹ • (1 : Matrix n n 𝕜)) * (Aᴴ * B)) := by
    ext L
    rw [nnLinearSystemApprox_def, Matrix.smul_mul, Matrix.one_mul]
  rw [hfun]
  exact hsol ▸ tendsto_matrix_mul_const _ hnest

end LinearSystemConvergence

/-! ### Newton, Chebyshev, CNS, and NNS convergence (Corollary 4) -/

section NewtonChebyshevConvergence

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- Convergence of Newton matrix iteration `newtonIter W Z₀ i` to `W⁻¹` under `‖1 - Z₀ * W‖ < 1`. -/
theorem tendsto_newtonIter_inv {W Z₀ : Matrix n n 𝕜}
    (h : ‖(1 : Matrix n n 𝕜) - Z₀ * W‖ < 1) :
    Tendsto (newtonIter W Z₀) atTop (𝓝 W⁻¹) := by
  have heq : (newtonIter W Z₀ : ℕ → Matrix n n 𝕜) = fun i ↦ nestedNeumann W Z₀ 1 i :=
    funext fun i ↦ (nestedNeumann_one_eq_newtonIter W Z₀ i).symm
  rw [heq]
  exact tendsto_nestedNeumann_inv_nests h le_rfl

/-- Convergence of third-order Chebyshev iteration `chebyshevIter W Z₀ i` to `W⁻¹` under
`‖1 - Z₀ * W‖ < 1`. -/
theorem tendsto_chebyshevIter_inv {W Z₀ : Matrix n n 𝕜}
    (h : ‖(1 : Matrix n n 𝕜) - Z₀ * W‖ < 1) :
    Tendsto (chebyshevIter W Z₀) atTop (𝓝 W⁻¹) := by
  have heq : (chebyshevIter W Z₀ : ℕ → Matrix n n 𝕜) = fun i ↦ nestedNeumann W Z₀ 2 i :=
    funext fun i ↦ (nestedNeumann_two_eq_chebyshevIter W Z₀ i).symm
  rw [heq]
  exact tendsto_nestedNeumann_inv_nests h (by decide)

/-- Convergence of Chebyshev–Neumann Series (`chebyshevNeumannSeries W φ₀ i T`) to `W⁻¹` as the
outer Neumann order `T → ∞` for any fixed inner Chebyshev count `i`. -/
theorem tendsto_chebyshevNeumannSeries_inv_outer {W φ₀ : Matrix n n 𝕜}
    (h : ‖(1 : Matrix n n 𝕜) - φ₀ * W‖ < 1) (i : ℕ) :
    Tendsto (fun T ↦ chebyshevNeumannSeries W φ₀ i T) atTop (𝓝 W⁻¹) := by
  simp_rw [chebyshevNeumannSeries_eq_neumannSeries]
  exact (tendsto_neumannSeries_inv h).comp
    (tendsto_mul_pow_sub_one_left (3 ^ (i + 1)) (Nat.one_le_pow (i + 1) 3 (by decide)))

/-- Convergence of Chebyshev–Neumann Series (`chebyshevNeumannSeries W φ₀ i T`) to `W⁻¹` as the
inner Chebyshev iteration count `i → ∞` for any fixed outer Neumann order `T`. -/
theorem tendsto_chebyshevNeumannSeries_inv_inner {W φ₀ : Matrix n n 𝕜}
    (h : ‖(1 : Matrix n n 𝕜) - φ₀ * W‖ < 1) (T : ℕ) :
    Tendsto (fun i ↦ chebyshevNeumannSeries W φ₀ i T) atTop (𝓝 W⁻¹) := by
  simp_rw [chebyshevNeumannSeries_eq_neumannSeries]
  exact (tendsto_neumannSeries_inv h).comp
    (tendsto_mul_pow_sub_one_right (T + 1) 3 (Nat.succ_pos T) (by decide))

/-- Convergence of Newton–Neumann Series (`newtonNeumannSeries W φ₀ i T`) to `W⁻¹` as the outer
Neumann order `T → ∞` for any fixed inner Newton count `i`. -/
theorem tendsto_newtonNeumannSeries_inv_outer {W φ₀ : Matrix n n 𝕜}
    (h : ‖(1 : Matrix n n 𝕜) - φ₀ * W‖ < 1) (i : ℕ) :
    Tendsto (fun T ↦ newtonNeumannSeries W φ₀ i T) atTop (𝓝 W⁻¹) := by
  simp_rw [newtonNeumannSeries_eq_neumannSeries]
  exact (tendsto_neumannSeries_inv h).comp
    (tendsto_mul_pow_sub_one_left (2 ^ (i + 1)) (Nat.one_le_pow (i + 1) 2 (by decide)))

/-- Convergence of Newton–Neumann Series (`newtonNeumannSeries W φ₀ i T`) to `W⁻¹` as the inner
Newton iteration count `i → ∞` for any fixed outer Neumann order `T`. -/
theorem tendsto_newtonNeumannSeries_inv_inner {W φ₀ : Matrix n n 𝕜}
    (h : ‖(1 : Matrix n n 𝕜) - φ₀ * W‖ < 1) (T : ℕ) :
    Tendsto (fun i ↦ newtonNeumannSeries W φ₀ i T) atTop (𝓝 W⁻¹) := by
  simp_rw [newtonNeumannSeries_eq_neumannSeries]
  exact (tendsto_neumannSeries_inv h).comp
    (tendsto_mul_pow_sub_one_right (T + 1) 2 (Nat.succ_pos T) (by decide))

end NewtonChebyshevConvergence

/-! ### Order-`(L + 1)` error recurrence and exact asymptotic rate (Proof 5) -/

section ConvergenceRate

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- Signed error formula for Nested Neumann:
`nestedNeumann W φ₀ L i - W⁻¹ = -((1 - φ₀ * W) ^ ((L + 1) ^ i) * W⁻¹)`. -/
theorem nestedNeumann_sub_inv_eq {W : Matrix n n 𝕜} (hW : IsUnit W)
    (φ₀ : Matrix n n 𝕜) (L i : ℕ) :
    nestedNeumann W φ₀ L i - W⁻¹ = -((1 - φ₀ * W) ^ ((L + 1) ^ i) * W⁻¹) := by
  rw [← neg_sub, inv_sub_nestedNeumann hW]

/-- Exact algebraic order-`(L + 1)` error recurrence for Nested Neumann:
`nestedNeumann W φ₀ L (i + 1) - W⁻¹ = (-1) ^ L *`
`(((nestedNeumann W φ₀ L i - W⁻¹) * W) ^ (L + 1) * W⁻¹)`. -/
theorem nestedNeumann_succ_sub_inv_eq {W : Matrix n n 𝕜} (hW : IsUnit W)
    (φ₀ : Matrix n n 𝕜) (L i : ℕ) :
    nestedNeumann W φ₀ L (i + 1) - W⁻¹ =
      (-1 : Matrix n n 𝕜) ^ L * (((nestedNeumann W φ₀ L i - W⁻¹) * W) ^ (L + 1) * W⁻¹) := by
  have hdet : IsUnit W.det := W.isUnit_iff_isUnit_det.mp hW
  have herr_mul : (nestedNeumann W φ₀ L i - W⁻¹) * W = -((1 - φ₀ * W) ^ ((L + 1) ^ i)) := by
    rw [nestedNeumann_sub_inv_eq hW, Matrix.neg_mul, Matrix.mul_assoc,
      nonsing_inv_mul W hdet, Matrix.mul_one]
  have hpow : (-((1 - φ₀ * W) ^ ((L + 1) ^ i))) ^ (L + 1) =
      (-1 : Matrix n n 𝕜) ^ (L + 1) * (1 - φ₀ * W) ^ ((L + 1) ^ (i + 1)) := by
    rw [neg_eq_neg_one_mul, (Commute.neg_one_left _).mul_pow, ← pow_mul, ← pow_succ]
  have hsign : (-1 : Matrix n n 𝕜) ^ L * (-1 : Matrix n n 𝕜) ^ (L + 1) = -1 := by
    rw [← pow_add, show L + (L + 1) = 2 * L + 1 by omega, pow_succ, pow_mul, neg_one_sq,
      one_pow, one_mul]
  rw [herr_mul, hpow, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hsign, neg_one_mul,
    nestedNeumann_sub_inv_eq hW, Matrix.neg_mul]

private lemma norm_neg_one_pow_mul (L : ℕ) (M : Matrix n n 𝕜) :
    ‖(-1 : Matrix n n 𝕜) ^ L * M‖ = ‖M‖ := by
  induction L with
  | zero => simp
  | succ L ih => rw [pow_succ', neg_one_mul, Matrix.neg_mul, norm_neg, ih]

/-- Norm-level order-`(L + 1)` error bound for Nested Neumann:
`‖nestedNeumann W φ₀ L (i + 1) - W⁻¹‖ ≤
  ‖W‖ ^ (L + 1) * ‖W⁻¹‖ * ‖nestedNeumann W φ₀ L i - W⁻¹‖ ^ (L + 1)`. -/
theorem l2_opNorm_nestedNeumann_succ_sub_inv_le {W : Matrix n n 𝕜} (hW : IsUnit W)
    (φ₀ : Matrix n n 𝕜) (L i : ℕ) :
    ‖nestedNeumann W φ₀ L (i + 1) - W⁻¹‖ ≤
      ‖W‖ ^ (L + 1) * ‖W⁻¹‖ * ‖nestedNeumann W φ₀ L i - W⁻¹‖ ^ (L + 1) := by
  rw [nestedNeumann_succ_sub_inv_eq hW, norm_neg_one_pow_mul]
  calc
    ‖((nestedNeumann W φ₀ L i - W⁻¹) * W) ^ (L + 1) * W⁻¹‖
      ≤ ‖((nestedNeumann W φ₀ L i - W⁻¹) * W) ^ (L + 1)‖ * ‖W⁻¹‖ := norm_mul_le _ _
    _ ≤ ‖(nestedNeumann W φ₀ L i - W⁻¹) * W‖ ^ (L + 1) * ‖W⁻¹‖ :=
        mul_le_mul_of_nonneg_right (l2_opNorm_pow_le _ (Nat.succ_pos L)) (norm_nonneg _)
    _ ≤ (‖nestedNeumann W φ₀ L i - W⁻¹‖ * ‖W‖) ^ (L + 1) * ‖W⁻¹‖ :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le _ _) (L + 1)) (norm_nonneg _)
    _ = ‖W‖ ^ (L + 1) * ‖W⁻¹‖ * ‖nestedNeumann W φ₀ L i - W⁻¹‖ ^ (L + 1) := by
        rw [mul_pow]; ring

private lemma isHermitian_eigenvalues_pos_of_norm_one_sub_lt_one {W : Matrix n n 𝕜}
    (hW : W.IsHermitian) (hnorm : ‖(1 : Matrix n n 𝕜) - W‖ < 1) (j : n) :
    0 < hW.eigenvalues j := by
  have hpi : ‖fun k : n ↦ 1 - hW.eigenvalues k‖ < 1 := by
    have h1 := l2_opNorm_one_sub_smul_eq hW 1
    simp only [RCLike.ofReal_one, one_smul, one_mul] at h1
    exact h1.symm.trans_lt hnorm
  rw [pi_norm_lt_iff zero_lt_one] at hpi
  have hj := abs_lt.mp (by simpa [Real.norm_eq_abs] using hpi j)
  linarith

private lemma isHermitian_l2_opNorm_nestedNeumann_sub_inv {W : Matrix n n 𝕜}
    (hW : W.IsHermitian) (hnorm : ‖(1 : Matrix n n 𝕜) - W‖ < 1) (L i : ℕ) :
    ‖nestedNeumann W 1 L i - W⁻¹‖ =
      ‖fun j : n ↦ |1 - hW.eigenvalues j| ^ ((L + 1) ^ i) * (hW.eigenvalues j)⁻¹‖ := by
  have hunit : IsUnit W := isUnit_of_l2_opNorm_one_sub_lt_one hnorm
  have heig_pos := isHermitian_eigenvalues_pos_of_norm_one_sub_lt_one hW hnorm
  let e := Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) hW.eigenvectorUnitary
  have hWinv : W⁻¹ = e (diagonal fun j : n ↦ (((hW.eigenvalues j)⁻¹ : ℝ) : 𝕜)) := by
    refine Matrix.inv_eq_right_inv ?_
    have hspec := hW.spectral_theorem
    conv_lhs => arg 1; rw [hspec]
    rw [← map_mul, diagonal_mul_diagonal]
    have hdiag1 : diagonal (fun j : n ↦
        (RCLike.ofReal ∘ hW.eigenvalues) j * (((hW.eigenvalues j)⁻¹ : ℝ) : 𝕜)) = 1 := by
      ext j k
      by_cases hjk : j = k
      · subst hjk
        simp only [diagonal_apply_eq, one_apply_eq, Function.comp_apply]
        exact_mod_cast mul_inv_cancel₀ (ne_of_gt (heig_pos j))
      · simp [diagonal_apply_ne _ hjk, one_apply_ne hjk]
    rw [hdiag1, map_one]
  have h1sub : (1 : Matrix n n 𝕜) - W =
      e (diagonal fun j : n ↦ ((1 - hW.eigenvalues j : ℝ) : 𝕜)) := by
    dsimp only [e]
    simpa [RCLike.ofReal_sub, RCLike.ofReal_one] using
      hW.one_sub_smul_eq_conjStarAlgAut_diagonal 1
  have hprod : ((1 : Matrix n n 𝕜) - W) ^ ((L + 1) ^ i) * W⁻¹ =
      e (diagonal fun j : n ↦
        (((1 - hW.eigenvalues j) ^ ((L + 1) ^ i) * (hW.eigenvalues j)⁻¹ : ℝ) : 𝕜)) := by
    rw [h1sub, hWinv, ← map_pow, diagonal_pow, ← map_mul, diagonal_mul_diagonal]
    congr 2
    ext j
    push_cast
    rfl
  rw [nestedNeumann_sub_inv_eq hunit, Matrix.one_mul, norm_neg, hprod]
  change ‖Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) hW.eigenvectorUnitary _‖ = _
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  simp only [Pi.norm_def]
  congr 2
  funext j
  apply NNReal.eq
  simp only [coe_nnNorm, RCLike.norm_ofReal, Real.norm_eq_abs, abs_mul, abs_pow, abs_abs,
    abs_of_pos (inv_pos.mpr (heig_pos j))]

/-- Exact asymptotic convergence rate of order `L + 1` (`1 ≤ L`) for a Hermitian matrix `W ≠ 1`
satisfying `‖1 - W‖ < 1`: the ratio `‖nestedNeumann W 1 L (i + 1) - W⁻¹‖ /
‖nestedNeumann W 1 L i - W⁻¹‖ ^ (L + 1)` converges to a strictly positive limit `μ > 0`. -/
theorem exists_rate_tendsto_nestedNeumann_of_isHermitian [Nonempty n] {W : Matrix n n 𝕜}
    (hW : W.IsHermitian) (hnorm : ‖(1 : Matrix n n 𝕜) - W‖ < 1) (hne : W ≠ 1)
    {L : ℕ} (hL : 1 ≤ L) :
    ∃ μ > 0, Tendsto
      (fun i ↦ ‖nestedNeumann W 1 L (i + 1) - W⁻¹‖ /
        ‖nestedNeumann W 1 L i - W⁻¹‖ ^ (L + 1))
      atTop (𝓝 μ) := by
  let r : n → ℝ := fun j ↦ |1 - hW.eigenvalues j|
  let c : n → ℝ := fun j ↦ (hW.eigenvalues j)⁻¹
  have heig_pos := isHermitian_eigenvalues_pos_of_norm_one_sub_lt_one hW hnorm
  have hc_pos : ∀ j : n, 0 < c j := fun j ↦ inv_pos.mpr (heig_pos j)
  have hex_r_pos : ∃ j₀ : n, 0 < r j₀ := by
    by_contra! hall
    apply hne
    have hdiag1 : diagonal (RCLike.ofReal ∘ hW.eigenvalues) = (1 : Matrix n n 𝕜) := by
      ext j k
      by_cases hjk : j = k
      · subst hjk
        have hr0 : |1 - hW.eigenvalues j| = 0 := le_antisymm (hall j) (abs_nonneg _)
        simp [show hW.eigenvalues j = 1 by linarith [abs_eq_zero.mp hr0]]
      · simp [diagonal_apply_ne _ hjk, one_apply_ne hjk]
    conv_lhs => rw [hW.spectral_theorem, hdiag1, map_one]
  let ρ : ℝ := Finset.univ.sup' Finset.univ_nonempty r
  have hρ_pos : 0 < ρ := by
    obtain ⟨j₀, hj₀⟩ := hex_r_pos
    exact hj₀.trans_le (Finset.le_sup' r (Finset.mem_univ j₀))
  let Smax : Finset n := Finset.univ.filter fun j ↦ r j = ρ
  have hSmax_ne : Smax.Nonempty := by
    obtain ⟨j₁, _, hj₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty r
    exact ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hj₁.symm⟩⟩
  let Cmax : ℝ := Smax.sup' hSmax_ne c
  have hCmax_pos : 0 < Cmax := by
    obtain ⟨j₁, hj₁⟩ := hSmax_ne
    exact (hc_pos j₁).trans_le (Finset.le_sup' c hj₁)
  have hev_m : ∀ᶠ m : ℕ in atTop,
      Finset.univ.sup' Finset.univ_nonempty (fun j : n ↦ r j ^ m * c j) = ρ ^ m * Cmax := by
    have hev_j : ∀ j ∈ Finset.univ, ∀ᶠ m : ℕ in atTop, r j ^ m * c j ≤ ρ ^ m * Cmax := by
      intro j _
      by_cases hjS : j ∈ Smax
      · exact Filter.Eventually.of_forall fun m ↦ by
          rw [(Finset.mem_filter.mp hjS).2]
          exact mul_le_mul_of_nonneg_left (Finset.le_sup' c hjS) (pow_nonneg hρ_pos.le m)
      · have hrj_lt : r j < ρ := lt_of_le_of_ne (Finset.le_sup' r (Finset.mem_univ j))
          fun heq ↦ hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)
        have htend : Tendsto (fun m : ℕ ↦ (r j / ρ) ^ m * c j) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
            (div_nonneg (abs_nonneg _) hρ_pos.le) ((div_lt_one hρ_pos).mpr hrj_lt)).mul_const
            (c j)
        filter_upwards [htend.eventually_le_const hCmax_pos] with m hm
        rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hρ_pos m)] at hm
        linarith
    filter_upwards [(eventually_all_finset Finset.univ).mpr hev_j] with m hm
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun j hj ↦ hm j hj) ?_
    obtain ⟨jstar, hjstar_mem, hjstar_eq⟩ := Finset.exists_mem_eq_sup' hSmax_ne c
    have hr_jstar : r jstar = ρ := (Finset.mem_filter.mp hjstar_mem).2
    calc
      ρ ^ m * Cmax = r jstar ^ m * c jstar := by rw [hr_jstar, ← hjstar_eq]
      _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun j : n ↦ r j ^ m * c j) :=
          Finset.le_sup' (fun j : n ↦ r j ^ m * c j) (Finset.mem_univ jstar)
  have hexp : Tendsto (fun i : ℕ ↦ (L + 1) ^ i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by omega)
  have hev_i : ∀ᶠ i : ℕ in atTop,
      ‖nestedNeumann W 1 L i - W⁻¹‖ = ρ ^ ((L + 1) ^ i) * Cmax := by
    filter_upwards [hexp.eventually hev_m] with i hi
    rw [isHermitian_l2_opNorm_nestedNeumann_sub_inv hW hnorm L i,
      pi_norm_eq_sup'_of_nonneg _ fun j ↦
        mul_nonneg (pow_nonneg (abs_nonneg _) _) (hc_pos j).le]
    exact hi
  have hev_succ : ∀ᶠ i : ℕ in atTop,
      ‖nestedNeumann W 1 L (i + 1) - W⁻¹‖ = ρ ^ ((L + 1) ^ (i + 1)) * Cmax :=
    (tendsto_add_atTop_nat 1).eventually hev_i
  refine ⟨Cmax / Cmax ^ (L + 1), div_pos hCmax_pos (pow_pos hCmax_pos (L + 1)), ?_⟩
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [hev_i, hev_succ] with i hi hisucc
  rw [hisucc, hi, mul_pow, ← pow_mul, ← pow_succ]
  have hρ_pow_ne : ρ ^ ((L + 1) ^ (i + 1)) ≠ 0 := ne_of_gt (pow_pos hρ_pos _)
  field_simp [hρ_pow_ne]

end ConvergenceRate

/-! ### Corollary 5 and condition-number iteration thresholds -/

section ConditionNumberBounds

variable {n k 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] [RCLike 𝕜]

/-- Generalized required nest count `i(L) = log_{L+1}(2 κ^{2 / log₂ e}) - 1` formalizing
 (`nestedNeumann.tex:203`), which underestimates the required
condition-number exponent as proved in `ErrataCounterexamples.lean`
(`cor5_nnRequiredNests_insufficient`). -/
noncomputable def nnRequiredNests (L κ : ℝ) : ℝ :=
  Real.logb (L + 1) (2 * κ ^ (2 / Real.logb 2 (Real.exp 1))) - 1

/-- Definitional expansion of `nnRequiredNests`. -/
theorem nnRequiredNests_def (L κ : ℝ) :
    nnRequiredNests L κ = Real.logb (L + 1) (2 * κ ^ (2 / Real.logb 2 (Real.exp 1))) - 1 := by
  rfl

/-- Specialization of `nnRequiredNests` at `L = 1` reduces to Pan–Schreiber's `2 log κ`. -/
theorem nnRequiredNests_one {κ : ℝ} (hκ : 0 < κ) :
    nnRequiredNests 1 κ = 2 * Real.log κ := by
  have hexp_eq : 2 / Real.logb 2 (Real.exp 1) = 2 * Real.log 2 := by
    rw [Real.logb, Real.log_exp, one_div, div_inv_eq_mul]
  have hpow : κ ^ (2 * Real.log 2) = (2 : ℝ) ^ (2 * Real.log κ) := by
    rw [Real.rpow_def_of_pos hκ, Real.rpow_def_of_pos zero_lt_two]
    ring_nf
  have harg : (2 : ℝ) * (2 : ℝ) ^ (2 * Real.log κ) = (2 : ℝ) ^ (1 + 2 * Real.log κ) := by
    rw [Real.rpow_add zero_lt_two, Real.rpow_one]
  rw [nnRequiredNests_def, show (1 : ℝ) + 1 = 2 by norm_num, hexp_eq, hpow, harg,
    Real.logb_rpow zero_lt_two (by norm_num)]
  ring

/-- Exponential identity `(L + 1) ^ (nnRequiredNests L κ + 1) = 2 * κ ^ (2 / log₂ e)`. -/
theorem nnRequiredNests_rpow_eq {L κ : ℝ} (hL : 0 < L) (hκ : 0 < κ) :
    (L + 1) ^ (nnRequiredNests L κ + 1) = 2 * κ ^ (2 / Real.logb 2 (Real.exp 1)) := by
  rw [nnRequiredNests_def, sub_add_cancel]
  exact Real.rpow_logb (by linarith) (by linarith) (by positivity)

/-- Every eigenvalue of `Aᴴ * A` for a nonsingular matrix `A` is bounded below by `‖A⁻¹‖⁻¹ ^ 2`. -/
theorem inv_l2_opNorm_inv_sq_le_eigenvalues_conjTranspose_mul_self [Nonempty n]
    {A : Matrix n n 𝕜} (hA : IsUnit A) (i : n) :
    ‖A⁻¹‖⁻¹ ^ 2 ≤ (posDef_conjTranspose_mul_self_of_isUnit hA).isHermitian.eigenvalues i := by
  let hW := posDef_conjTranspose_mul_self_of_isUnit hA
  let u : EuclideanSpace 𝕜 n := hW.isHermitian.eigenvectorBasis i
  have hu_norm : ‖u‖ = 1 := hW.isHermitian.eigenvectorBasis.orthonormal.1 i
  have hAu : ‖A.toEuclideanLin u‖ ^ 2 = hW.isHermitian.eigenvalues i := by
    have hWu := hW.isHermitian.toEuclideanLin_eigenvectorBasis i
    have hinner1 : ⟪u, (Aᴴ * A).toEuclideanLin u⟫_𝕜 =
        ((hW.isHermitian.eigenvalues i : ℝ) : 𝕜) := by
      rw [hWu, inner_smul_right, inner_self_eq_norm_sq_to_K, hu_norm]
      simp
    have hinner2 : ⟪u, (Aᴴ * A).toEuclideanLin u⟫_𝕜 = ((‖A.toEuclideanLin u‖ ^ 2 : ℝ) : 𝕜) := by
      have hcomp : (Aᴴ * A).toEuclideanLin u =
          (LinearMap.adjoint A.toEuclideanLin) (A.toEuclideanLin u) := by
        rw [← toEuclideanLin_conjTranspose_eq_adjoint]
        apply WithLp.ofLp_injective 2
        simp [toEuclideanLin, toLpLin_apply, mulVec_mulVec]
      rw [hcomp, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      norm_cast
    exact RCLike.ofReal_injective (hinner2.symm.trans hinner1)
  have h1le : 1 ≤ A.l2CondNumber := one_le_l2CondNumber hA
  rw [l2CondNumber_def] at h1le
  have hAinv_pos : 0 < ‖A⁻¹‖ := by
    by_contra! hle
    rw [le_antisymm hle (norm_nonneg A⁻¹), mul_zero] at h1le
    linarith
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hinv_u : A⁻¹.toEuclideanLin (A.toEuclideanLin u) = u := by
    apply WithLp.ofLp_injective 2
    simp [toEuclideanLin, toLpLin_apply, mulVec_mulVec, nonsing_inv_mul A hdet]
  have hbound : 1 ≤ ‖A.toEuclideanLin u‖ * ‖A⁻¹‖ := by
    calc
      1 = ‖u‖ := hu_norm.symm
      _ = ‖A⁻¹.toEuclideanLin (A.toEuclideanLin u)‖ := by rw [hinv_u]
      _ ≤ ‖A⁻¹‖ * ‖A.toEuclideanLin u‖ := l2_opNorm_mulVec A⁻¹ (A.toEuclideanLin u)
      _ = ‖A.toEuclideanLin u‖ * ‖A⁻¹‖ := mul_comm _ _
  rw [← hAu]
  exact pow_le_pow_left₀ (inv_nonneg.mpr hAinv_pos.le)
    ((inv_le_iff_one_le_mul₀ hAinv_pos).mpr hbound) 2

/-- The trace of `Aᴴ * A` is bounded above by `(Fintype.card n : ℝ) * ‖A‖ ^ 2`. -/
theorem re_trace_conjTranspose_mul_self_le (A : Matrix n n 𝕜) :
    RCLike.re (Aᴴ * A).trace ≤ (Fintype.card n : ℝ) * ‖A‖ ^ 2 := by
  let hW := isHermitian_conjTranspose_mul_self A
  have hpsd := posSemidef_conjTranspose_mul_self A
  have htr : RCLike.re (Aᴴ * A).trace = ∑ i : n, hW.eigenvalues i := by
    rw [isHermitian_trace_eq_sum_eigenvalues hW, RCLike.ofReal_re]
  rw [htr]
  calc
    ∑ i : n, hW.eigenvalues i ≤ ∑ _i : n, ‖A‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have heig_le : hW.eigenvalues i ≤ ‖Aᴴ * A‖ := by
        rw [hW.l2_opNorm_eq_norm_eigenvalues]
        simpa [Real.norm_of_nonneg (hpsd.eigenvalues_nonneg i)] using
          norm_le_pi_norm hW.eigenvalues i
      exact heig_le.trans ((norm_mul_le Aᴴ A).trans (by rw [l2_opNorm_conjTranspose, sq]))
    _ = (Fintype.card n : ℝ) * ‖A‖ ^ 2 := by
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Quantitative contraction factor of the trace-normalized normal matrix in terms of dimension
and `A.l2CondNumber`:
`‖1 - (Aᴴ * A).trace⁻¹ • (Aᴴ * A)‖ ≤ 1 - 1 / ((Fintype.card n : ℝ) * A.l2CondNumber ^ 2)`. -/
theorem l2_opNorm_one_sub_trace_inv_conjTranspose_mul_self_le [Nonempty n]
    {A : Matrix n n 𝕜} (hA : IsUnit A) :
    ‖(1 : Matrix n n 𝕜) - (Aᴴ * A).trace⁻¹ • (Aᴴ * A)‖ ≤
      1 - 1 / ((Fintype.card n : ℝ) * A.l2CondNumber ^ 2) := by
  let hW := posDef_conjTranspose_mul_self_of_isUnit hA
  have h1 := l2_opNorm_one_sub_trace_inv_smul_le_one_sub_min hW
    (inv_l2_opNorm_inv_sq_le_eigenvalues_conjTranspose_mul_self hA)
  have h1le : 1 ≤ A.l2CondNumber := one_le_l2CondNumber hA
  rw [l2CondNumber_def] at h1le
  have hA_pos : 0 < ‖A‖ := by
    by_contra! hle
    rw [le_antisymm hle (norm_nonneg A), zero_mul] at h1le
    linarith
  have hAinv_pos : 0 < ‖A⁻¹‖ := by
    by_contra! hle
    rw [le_antisymm hle (norm_nonneg A⁻¹), mul_zero] at h1le
    linarith
  have hcard_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hstep1 : 1 / ((Fintype.card n : ℝ) * A.l2CondNumber ^ 2) =
      ‖A⁻¹‖⁻¹ ^ 2 / ((Fintype.card n : ℝ) * ‖A‖ ^ 2) := by
    rw [l2CondNumber_def]
    field_simp [ne_of_gt hcard_pos, ne_of_gt hA_pos, ne_of_gt hAinv_pos]
  have hdiv_le : 1 / ((Fintype.card n : ℝ) * A.l2CondNumber ^ 2) ≤
      ‖A⁻¹‖⁻¹ ^ 2 / RCLike.re (Aᴴ * A).trace := by
    rw [hstep1]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (posDef_trace_pos hW).1
      (re_trace_conjTranspose_mul_self_le A)
  exact h1.trans (sub_le_sub_left hdiv_le 1)

/-- Explicit condition-number nest threshold ensuring
`‖nnLinearSystemApprox A B L i - A⁻¹ * B‖ < ε`. -/
theorem l2_opNorm_nnLinearSystemApprox_sub_lt_of_cond [Nonempty n]
    {A : Matrix n n 𝕜} (hA : IsUnit A) (B : Matrix n k 𝕜) {L i : ℕ}
    {ε : ℝ} (hε : 0 < ε)
    (hi : ((Fintype.card n : ℝ) * A.l2CondNumber ^ 2) * Real.log (‖A⁻¹ * B‖ / ε) <
      ((L + 1 : ℝ)) ^ (i + 1)) :
    ‖nnLinearSystemApprox A B L i - A⁻¹ * B‖ < ε := by
  let q : ℝ := 1 - 1 / ((Fintype.card n : ℝ) * A.l2CondNumber ^ 2)
  have hcard_ge : (1 : ℝ) ≤ Fintype.card n := Nat.one_le_cast.mpr Fintype.card_pos
  have hκ_ge : 1 ≤ A.l2CondNumber := one_le_l2CondNumber hA
  have hdenom_ge : 1 ≤ (Fintype.card n : ℝ) * A.l2CondNumber ^ 2 := by nlinarith
  have hdenom_pos : 0 < (Fintype.card n : ℝ) * A.l2CondNumber ^ 2 := by linarith
  have hq_nonneg : 0 ≤ q := by
    dsimp [q]
    rw [sub_nonneg, div_le_one hdenom_pos]
    exact hdenom_ge
  have hq_lt : q < 1 := by
    dsimp [q]
    linarith [div_pos zero_lt_one hdenom_pos]
  have herr_le : ‖nnLinearSystemApprox A B L i - A⁻¹ * B‖ ≤
      q ^ ((L + 1) ^ (i + 1)) * ‖A⁻¹ * B‖ :=
    (l2_opNorm_nnLinearSystemApprox_sub_le hA B L i).trans
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _)
          (l2_opNorm_one_sub_trace_inv_conjTranspose_mul_self_le hA) _)
        (norm_nonneg _))
  rcases eq_or_lt_of_le (norm_nonneg (A⁻¹ * B)) with hsol0 | hsol_pos
  · exact (herr_le.trans_eq (by rw [← hsol0, mul_zero])).trans_lt hε
  rcases le_or_gt ‖A⁻¹ * B‖ ε with hsol_le | _
  · have hq_pow_lt : q ^ ((L + 1) ^ (i + 1)) < 1 :=
      pow_lt_one₀ hq_nonneg hq_lt (pow_ne_zero (i + 1) (Nat.succ_ne_zero L))
    exact herr_le.trans_lt ((mul_lt_mul_of_pos_right hq_pow_lt hsol_pos).trans_le (by linarith))
  rcases eq_or_lt_of_le hq_nonneg with hq0 | hq_pos
  · rw [← hq0, zero_pow (pow_ne_zero (i + 1) (Nat.succ_ne_zero L)), zero_mul] at herr_le
    exact herr_le.trans_lt hε
  · have hlog_le : Real.log q ≤ -(1 / ((Fintype.card n : ℝ) * A.l2CondNumber ^ 2)) := by
      have h1 := Real.log_le_sub_one_of_pos hq_pos
      dsimp [q] at h1
      linarith
    have hexp_pos : (0 : ℝ) < ((L + 1 : ℝ)) ^ (i + 1) := by positivity
    have hlog_mul : ((L + 1 : ℝ)) ^ (i + 1) * Real.log q < Real.log (ε / ‖A⁻¹ * B‖) := by
      have hdiv_lt : Real.log (‖A⁻¹ * B‖ / ε) <
          ((L + 1 : ℝ)) ^ (i + 1) / ((Fintype.card n : ℝ) * A.l2CondNumber ^ 2) := by
        rw [lt_div_iff₀ hdenom_pos, mul_comm]
        exact hi
      rw [← inv_div (‖A⁻¹ * B‖) ε, Real.log_inv]
      calc
        ((L + 1 : ℝ)) ^ (i + 1) * Real.log q
          ≤ ((L + 1 : ℝ)) ^ (i + 1) * (-(1 / ((Fintype.card n : ℝ) * A.l2CondNumber ^ 2))) :=
            mul_le_mul_of_nonneg_left hlog_le hexp_pos.le
        _ = -(((L + 1 : ℝ)) ^ (i + 1) / ((Fintype.card n : ℝ) * A.l2CondNumber ^ 2)) := by ring
        _ < -Real.log (‖A⁻¹ * B‖ / ε) := neg_lt_neg hdiv_lt
    have hpow_lt : q ^ ((L + 1) ^ (i + 1)) < ε / ‖A⁻¹ * B‖ := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq_pos, Nat.cast_pow, Nat.cast_add,
        Nat.cast_one, mul_comm]
      exact (Real.exp_lt_exp.mpr hlog_mul).trans_eq (Real.exp_log (div_pos hε hsol_pos))
    exact herr_le.trans_lt
      ((mul_lt_mul_of_pos_right hpow_lt hsol_pos).trans_eq (div_mul_cancel₀ ε (ne_of_gt hsol_pos)))

/-- Logarithmic form of the repaired condition-number nest threshold: for tolerance
`0 < ε < ‖A⁻¹ * B‖` and inception depth `1 ≤ L`, if
`Real.logb (L + 1) ((Fintype.card n : ℝ) * A.l2CondNumber ^ 2 *`
`Real.log (‖A⁻¹ * B‖ / ε)) - 1 < i`, then `‖nnLinearSystemApprox A B L i - A⁻¹ * B‖ < ε`. -/
theorem l2_opNorm_nnLinearSystemApprox_sub_lt_of_logb [Nonempty n]
    {A : Matrix n n 𝕜} (hA : IsUnit A) (B : Matrix n k 𝕜) {L i : ℕ} (hL : 1 ≤ L)
    {ε : ℝ} (hε : 0 < ε) (hεB : ε < ‖A⁻¹ * B‖)
    (hi : Real.logb (L + 1) ((Fintype.card n : ℝ) * A.l2CondNumber ^ 2 *
      Real.log (‖A⁻¹ * B‖ / ε)) - 1 < (i : ℝ)) :
    ‖nnLinearSystemApprox A B L i - A⁻¹ * B‖ < ε := by
  have hcard_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hκ_pos : 0 < A.l2CondNumber := lt_of_lt_of_le zero_lt_one (one_le_l2CondNumber hA)
  have hdiv_gt : 1 < ‖A⁻¹ * B‖ / ε := (one_lt_div hε).mpr hεB
  have hlog_pos : 0 < Real.log (‖A⁻¹ * B‖ / ε) := Real.log_pos hdiv_gt
  have harg_pos :
      0 < (Fintype.card n : ℝ) * A.l2CondNumber ^ 2 * Real.log (‖A⁻¹ * B‖ / ε) := by
    positivity
  have hbase_gt : (1 : ℝ) < (L : ℝ) + 1 := by
    have hL_ge : (1 : ℝ) ≤ L := Nat.one_le_cast.mpr hL
    linarith
  have hbase_pos : (0 : ℝ) < (L : ℝ) + 1 := by linarith
  have hlogb_lt : Real.logb ((L : ℝ) + 1)
      ((Fintype.card n : ℝ) * A.l2CondNumber ^ 2 * Real.log (‖A⁻¹ * B‖ / ε)) < (i : ℝ) + 1 := by
    linarith
  have hrpow_lt := Real.rpow_lt_rpow_of_exponent_lt hbase_gt hlogb_lt
  rw [Real.rpow_logb hbase_pos hbase_gt.ne' harg_pos] at hrpow_lt
  have hrhs : ((L : ℝ) + 1) ^ ((i : ℝ) + 1) = ((L + 1 : ℝ)) ^ (i + 1) := by
    rw [show (i : ℝ) + 1 = ((i + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
  rw [hrhs] at hrpow_lt
  exact l2_opNorm_nnLinearSystemApprox_sub_lt_of_cond hA B hε hrpow_lt

end ConditionNumberBounds

/-! ### Non-vacuity convergence witnesses -/

section NonVacuityWitnesses

/-- Concrete `2 × 2` positive definite witness `W₀ = !![3, 1; 1, 3]` demonstrating that
Algorithm 1 (`alg1DenseNN W₀ 2 i`) converges to `W₀⁻¹`. -/
theorem twoByTwoPosDef_alg1DenseNN_tendsto :
    let W₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 1], ![1, 3]]
    W₀.PosDef ∧ Tendsto (fun i ↦ alg1DenseNN W₀ 2 i) atTop (𝓝 W₀⁻¹) := by
  dsimp only
  set W₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 1], ![1, 3]]
  have hW₀_herm : W₀.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W₀]
  have hW₀_posDef : W₀.PosDef := by
    refine posDef_iff_dotProduct_mulVec.mpr ⟨hW₀_herm, fun x hx ↦ ?_⟩
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, W₀, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h0
      apply hx
      ext i
      fin_cases i <;> simp [h0.1, h0.2]
    have hsq : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      rcases hx_ne with h0 | h1
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
    nlinarith [sq_nonneg (x 0 + x 1)]
  exact ⟨hW₀_posDef, tendsto_alg1DenseNN_inv_of_posDef_nests hW₀_posDef (by decide)⟩

/-- Concrete `2 × 2` non-normal nonsingular shear witness `A₀ = !![1, 1; 0, 1]` demonstrating that
`nnLinearSystemApprox A₀ B 2 i` converges to `A₀⁻¹ * B` for every right-hand side `B`. -/
theorem twoByTwoShear_nnLinearSystemApprox_tendsto :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    IsUnit A₀ ∧ ∀ {k : Type*} (B : Matrix (Fin 2) k ℝ),
      Tendsto (fun i ↦ nnLinearSystemApprox A₀ B 2 i) atTop (𝓝 (A₀⁻¹ * B)) := by
  dsimp only
  set A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  have hA₀ : IsUnit A₀ :=
    A₀.isUnit_iff_isUnit_det.mpr (by simp [A₀, Matrix.det_fin_two])
  exact ⟨hA₀, fun B ↦ tendsto_nnLinearSystemApprox_nests hA₀ B (by decide)⟩

end NonVacuityWitnesses

end Papers.arxiv_2212_02406
