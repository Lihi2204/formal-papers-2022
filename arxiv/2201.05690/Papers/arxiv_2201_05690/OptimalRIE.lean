module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Florent Benaych-Georges, "A short proof of Ledoit-Péché's RIE formula for covariance matrices",
arXiv:2201.05690 (submitted 2022-01-14), https://arxiv.org/abs/2201.05690.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Matrix.Resolvent.Basic

/-!
# Optimal Rotationally Invariant Estimator and Resolvent Ratio Representation

This module formalizes the derivation of the optimal rotationally invariant estimator (RIE) in the
Frobenius norm, together with the empirical resolvent, Stieltjes transform `G(z)`, weighted trace
resolvent `L(z)`, the Radon–Nikodym / Stieltjes ratio representation of the cleaned eigenvalues, and
the algebraic imaginary-part identity behind the asymptotic RIE formula.

## Main declarations (in `Papers.arxiv_2201_05690`)

* **Frobenius norm and orthogonal invariance**:
  * `frobenius_norm_sq_eq_trace_mul_transpose`
  * `frobenius_norm_eq_sqrt_trace_mul_transpose`
  * `frobenius_norm_conj_orthogonal`
* **Eigenbasis estimators and optimal RIE**:
  * `eigenbasisEstimator`, `eigenbasisEstimator_def`,
    `eigenbasisEstimator_zero`, `eigenbasisEstimator_single`,
    `eigenbasisEstimator_apply`, `isHermitian_eigenbasisEstimator`,
    `eigenbasisEstimator_mulVec`
  * `optimalRIE`, `optimalRIE_def`, `optimalRIE_eq_sum`,
    `isHermitian_optimalRIE`
  * `frobenius_norm_eigenbasisEstimator_sub_sq`, `optimalRIE_minimizes_frobenius`,
    `optimalRIE_eq_iff_frobenius_norm_eq`,
    `optimalRIE_eigenvectorBasis_minimizes_frobenius`
* **Empirical resolvent, Stieltjes transforms, and Radon–Nikodym ratio**:
  * `empResolvent`, `empResolvent_def`, `empResolvent_eq_neg_inv_sub`,
    `isUnit_sub_emp_of_im_ne_zero`, `empResolvent_transpose`,
    `norm_empResolvent_le`, `mul_sub_empResolvent`, `sub_mul_empResolvent`,
    `smul_empResolvent_sub_one`
  * `empStieltjesG`, `empStieltjesG_def`, `empWeightedL`,
    `empWeightedL_def`, `empStieltjesG_eq_sum`, `empWeightedL_eq_sum`,
    `im_empStieltjesG_eq_sum`, `im_empWeightedL_eq_sum`
  * `tendsto_intervalIntegral_im_empWeightedL_div_empStieltjesG`,
    `tendsto_intervalIntegral_im_empWeightedL_div_empStieltjesG_of_simple`,
    `neg_im_inv_one_sub_add_mul_div_im`
* **Concrete `Fin 2` non-vacuity witnesses**:
  * `optimalRIE_fin_two_witness`, `optimalRIE_nondiag_fin_two_witness`,
    `empResolvent_fin_two_witness`, `tendsto_intervalIntegral_fin_two_witness`,
    `tendsto_intervalIntegral_degenerate_fin_two_witness`,
    `neg_im_inv_one_sub_add_mul_div_im_witness`

## Source correspondence

Formalizes Section 1 (`lines 540–575`) of Florent Benaych-Georges, *A short proof of
Ledoit-Péché's RIE formula for covariance matrices*, `arXiv:2201.05690v1` (`main.tex`):
*  (`line 548`): `frobenius_norm_eq_sqrt_trace_mul_transpose`.
*  and  (`lines 545–553`):
  `eigenbasisEstimator`, `optimalRIE`,
  `frobenius_norm_eigenbasisEstimator_sub_sq`, `optimalRIE_minimizes_frobenius`,
  `optimalRIE_eq_iff_frobenius_norm_eq`,
  `optimalRIE_eigenvectorBasis_minimizes_frobenius`.
*  (`lines 558–560`): `empResolvent`, `empStieltjesG`,
  `empWeightedL`, `tendsto_intervalIntegral_im_empWeightedL_div_empStieltjesG`,
  `tendsto_intervalIntegral_im_empWeightedL_div_empStieltjesG_of_simple`.
* Remark 1 (`lines 566–574`): `neg_im_inv_one_sub_add_mul_div_im`.

## Formalization Notes

* In `arXiv:2201.05690v1` (line 559, ), the Stieltjes ratio formula
  `lamHat k = lim_{eta -> 0} (int Im L) / (int Im G)` assumes only that `[lam k - eps, lam k + eps]`
  contains no other eigenvalue of `E`. When `lam k` has multiplicity `>= 2`, the limit equals the
  eigenspace average `(#{j | lam j = lam k})⁻¹ * sum_{j : lam j = lam k} u_j^T S u_j`
  (`tendsto_intervalIntegral_im_empWeightedL_div_empStieltjesG`), matching `lamHat k`
  when `lam k` is simple
  (`tendsto_intervalIntegral_im_empWeightedL_div_empStieltjesG_of_simple`) but differing in
  general (`tendsto_intervalIntegral_degenerate_fin_two_witness`, and the sample-covariance
  witness in `Papers/arxiv_2201_05690/ErrataWitnesses.lean`). Details are recorded in
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2201_05690

open Matrix
open scoped InnerProductSpace

section Frobenius

open scoped Matrix.Norms.Frobenius

/-- The squared Frobenius norm of a real square matrix `M` equals `\mathrm{Tr}(M M^T)`. -/
theorem frobenius_norm_sq_eq_trace_mul_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖M‖ ^ 2 = (M * Mᵀ).trace := by
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial, trace_mul_comm]

/-- The Frobenius norm of a real square matrix `M` equals `\sqrt{\mathrm{Tr}(M M^T)}`. -/
theorem frobenius_norm_eq_sqrt_trace_mul_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖M‖ = Real.sqrt (M * Mᵀ).trace := by
  rw [← frobenius_norm_sq_eq_trace_mul_transpose, Real.sqrt_sq (norm_nonneg M)]

/-- Conjugation by a real orthogonal matrix preserves the Frobenius norm. -/
theorem frobenius_norm_conj_orthogonal {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖Uᵀ * M * U‖ = ‖M‖ := by
  have hUU : U * Uᵀ = 1 := (mem_orthogonalGroup_iff (Fin n) ℝ).mp hU
  rw [frobenius_norm_eq_sqrt_trace_mul_transpose, frobenius_norm_eq_sqrt_trace_mul_transpose]
  have hmul : (Uᵀ * M * U) * (Uᵀ * M * U)ᵀ = Uᵀ * (M * Mᵀ) * U := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc U Uᵀ, hUU,
      one_mul]
  rw [hmul, trace_mul_cycle, hUU, one_mul]

end Frobenius

section OptimalRIE

private lemma dotProduct_eq_ite_of_orthonormal {n : ℕ} {u : Fin n → Fin n → ℝ}
    (hu : Orthonormal ℝ (fun k ↦ WithLp.toLp 2 (u k))) (j k : Fin n) :
    u j ⬝ᵥ u k = if j = k then 1 else 0 := by
  have hinner := orthonormal_iff_ite.mp hu j k
  simpa [PiLp.inner_apply, RCLike.inner_apply', conj_trivial, dotProduct, mul_comm] using hinner

/-- An estimator sharing an eigenframe `u` with eigenvalues `d`, defined as
`\sum_k d_k u_k u_k^T`. -/
noncomputable def eigenbasisEstimator {n : ℕ} (u : Fin n → Fin n → ℝ) (d : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ k : Fin n, d k • Matrix.vecMulVec (u k) (u k)

/-- Definitional unfolding lemma for `eigenbasisEstimator`. -/
theorem eigenbasisEstimator_def {n : ℕ} (u : Fin n → Fin n → ℝ) (d : Fin n → ℝ) :
    eigenbasisEstimator u d = ∑ k : Fin n, d k • Matrix.vecMulVec (u k) (u k) :=
  (rfl)

@[simp]
theorem eigenbasisEstimator_zero {n : ℕ} (u : Fin n → Fin n → ℝ) :
    eigenbasisEstimator u 0 = 0 := by
  simp [eigenbasisEstimator_def]

@[simp]
theorem eigenbasisEstimator_single {n : ℕ} (u : Fin n → Fin n → ℝ) (k : Fin n) (a : ℝ) :
    eigenbasisEstimator u (Pi.single k a) = a • Matrix.vecMulVec (u k) (u k) := by
  rw [eigenbasisEstimator_def, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    simp [Pi.single_eq_of_ne hjk]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

/-- Entrywise evaluation of `eigenbasisEstimator`. -/
@[simp, grind =]
theorem eigenbasisEstimator_apply {n : ℕ} (u : Fin n → Fin n → ℝ) (d : Fin n → ℝ)
    (i j : Fin n) :
    eigenbasisEstimator u d i j = ∑ k : Fin n, d k * (u k i * u k j) := by
  rw [eigenbasisEstimator_def, Matrix.sum_apply]
  simp [vecMulVec_apply]

private lemma eigenbasisEstimator_sub {n : ℕ} (u : Fin n → Fin n → ℝ) (d₁ d₂ : Fin n → ℝ) :
    eigenbasisEstimator u d₁ - eigenbasisEstimator u d₂ = eigenbasisEstimator u (d₁ - d₂) := by
  simp [eigenbasisEstimator_def, sub_smul, Finset.sum_sub_distrib]

/-- Any eigenbasis estimator `\sum_k d_k u_k u_k^T` is real symmetric (Hermitian). -/
theorem isHermitian_eigenbasisEstimator {n : ℕ} (u : Fin n → Fin n → ℝ) (d : Fin n → ℝ) :
    (eigenbasisEstimator u d).IsHermitian := by
  ext i j
  simp [conjTranspose_apply, eigenbasisEstimator_apply, mul_comm]

/-- On an orthonormal frame `u`, `eigenbasisEstimator u d` has `u k` as an eigenvector with
eigenvalue `d k`. -/
theorem eigenbasisEstimator_mulVec {n : ℕ} {u : Fin n → Fin n → ℝ}
    (hu : Orthonormal ℝ (fun k ↦ WithLp.toLp 2 (u k))) (d : Fin n → ℝ) (k : Fin n) :
    eigenbasisEstimator u d *ᵥ u k = d k • u k := by
  rw [eigenbasisEstimator_def, sum_mulVec]
  simp_rw [smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_eq_ite_of_orthonormal hu]
  simp

/-- The optimal rotationally invariant estimator associated with eigenframe `u` and target
matrix `S`, replacing eigenvalues by `u_k^T S u_k`. -/
noncomputable def optimalRIE {n : ℕ} (u : Fin n → Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  eigenbasisEstimator u (fun k ↦ u k ⬝ᵥ S *ᵥ u k)

/-- Definitional unfolding lemma for `optimalRIE`. -/
theorem optimalRIE_def {n : ℕ} (u : Fin n → Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    optimalRIE u S = eigenbasisEstimator u (fun k ↦ u k ⬝ᵥ S *ᵥ u k) :=
  (rfl)

/-- Expansion of `optimalRIE` as a sum of rank-one projections weighted by `u_k^T S u_k`. -/
theorem optimalRIE_eq_sum {n : ℕ} (u : Fin n → Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    optimalRIE u S = ∑ k : Fin n, (u k ⬝ᵥ S *ᵥ u k) • Matrix.vecMulVec (u k) (u k) :=
  (rfl)

/-- `optimalRIE u S` is real symmetric (Hermitian) for any real matrix `S`. -/
theorem isHermitian_optimalRIE {n : ℕ} (u : Fin n → Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    (optimalRIE u S).IsHermitian :=
  isHermitian_eigenbasisEstimator u (fun k ↦ u k ⬝ᵥ S *ᵥ u k)

section FrobeniusMinimization

open scoped Matrix.Norms.Frobenius

private lemma frobenius_real_inner_vecMulVec {n : ℕ} (v : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    ⟪Matrix.vecMulVec v v, M⟫_ℝ = v ⬝ᵥ M *ᵥ v := by
  rw [frobenius_real_inner_eq_sum_mul]
  simp only [vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma frobenius_real_inner_eigenbasisEstimator {n : ℕ} (u : Fin n → Fin n → ℝ)
    (c : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    ⟪eigenbasisEstimator u c, M⟫_ℝ = ∑ k : Fin n, c k * (u k ⬝ᵥ M *ᵥ u k) := by
  rw [eigenbasisEstimator_def, sum_inner]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [frobenius_inner_smul_left, conj_trivial, frobenius_real_inner_vecMulVec]

/-- Pythagorean decomposition of the squared Frobenius estimation error for any eigenbasis
estimator around the optimal RIE. -/
theorem frobenius_norm_eigenbasisEstimator_sub_sq {n : ℕ} {u : Fin n → Fin n → ℝ}
    (hu : Orthonormal ℝ (fun k ↦ WithLp.toLp 2 (u k)))
    (S : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    ‖eigenbasisEstimator u d - S‖ ^ 2 =
      ‖optimalRIE u S - S‖ ^ 2 + ∑ k : Fin n, (d k - u k ⬝ᵥ S *ᵥ u k) ^ 2 := by
  let c : Fin n → ℝ := fun k ↦ d k - u k ⬝ᵥ S *ᵥ u k
  have hsub_eq : eigenbasisEstimator u d - optimalRIE u S = eigenbasisEstimator u c := by
    rw [optimalRIE_def, eigenbasisEstimator_sub]
    rfl
  have hsplit : eigenbasisEstimator u d - S =
      eigenbasisEstimator u c + (optimalRIE u S - S) := by
    rw [← hsub_eq]
    abel
  have horth : ⟪eigenbasisEstimator u c, optimalRIE u S - S⟫_ℝ = 0 := by
    rw [frobenius_real_inner_eigenbasisEstimator]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hmul : (optimalRIE u S - S) *ᵥ u k = (u k ⬝ᵥ S *ᵥ u k) • u k - S *ᵥ u k := by
      rw [sub_mulVec, optimalRIE_def, eigenbasisEstimator_mulVec hu]
    have hdot : u k ⬝ᵥ (optimalRIE u S - S) *ᵥ u k = 0 := by
      rw [hmul, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        dotProduct_eq_ite_of_orthonormal hu]
      simp
    rw [hdot, mul_zero]
  have hnorm_c : ‖eigenbasisEstimator u c‖ ^ 2 = ∑ k : Fin n, c k ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eigenbasisEstimator]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [eigenbasisEstimator_mulVec hu, dotProduct_smul, smul_eq_mul,
      dotProduct_eq_ite_of_orthonormal hu]
    simp [sq]
  rw [hsplit, norm_add_sq_real, horth, hnorm_c]
  ring

/-- `optimalRIE u S` minimizes the Frobenius distance `‖· - S‖` over all estimators with
the same eigenframe `u`. -/
theorem optimalRIE_minimizes_frobenius {n : ℕ} {u : Fin n → Fin n → ℝ}
    (hu : Orthonormal ℝ (fun k ↦ WithLp.toLp 2 (u k)))
    (S : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    ‖optimalRIE u S - S‖ ≤ ‖eigenbasisEstimator u d - S‖ := by
  have hsq : ‖optimalRIE u S - S‖ ^ 2 ≤ ‖eigenbasisEstimator u d - S‖ ^ 2 := by
    rw [frobenius_norm_eigenbasisEstimator_sub_sq hu S d]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  nlinarith [norm_nonneg (optimalRIE u S - S), norm_nonneg (eigenbasisEstimator u d - S)]

/-- Equality in Frobenius distance to `S` holds iff all eigenvalues match `u_k^T S u_k`. -/
theorem optimalRIE_eq_iff_frobenius_norm_eq {n : ℕ} {u : Fin n → Fin n → ℝ}
    (hu : Orthonormal ℝ (fun k ↦ WithLp.toLp 2 (u k)))
    (S : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    ‖eigenbasisEstimator u d - S‖ = ‖optimalRIE u S - S‖ ↔
      ∀ k, d k = u k ⬝ᵥ S *ᵥ u k := by
  have hsq_iff : ‖eigenbasisEstimator u d - S‖ = ‖optimalRIE u S - S‖ ↔
      ‖eigenbasisEstimator u d - S‖ ^ 2 = ‖optimalRIE u S - S‖ ^ 2 :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).symm
  rw [hsq_iff, frobenius_norm_eigenbasisEstimator_sub_sq hu S d, add_eq_left,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, sq_eq_zero_iff, sub_eq_zero, forall_true_left]

/-- Specialization of `optimalRIE_minimizes_frobenius` to the eigenvector basis of a real
symmetric matrix `E`. -/
theorem optimalRIE_eigenvectorBasis_minimizes_frobenius {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : E.IsHermitian) (S : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    ‖optimalRIE (fun k ↦ ⇑(hE.eigenvectorBasis k)) S - S‖ ≤
      ‖eigenbasisEstimator (fun k ↦ ⇑(hE.eigenvectorBasis k)) d - S‖ :=
  optimalRIE_minimizes_frobenius (by simp [hE.eigenvectorBasis.orthonormal]) S d

end FrobeniusMinimization

end OptimalRIE

section Resolvent

private lemma matrix_inv_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : (-A)⁻¹ = -A⁻¹ := by
  by_cases hA : IsUnit A.det
  · refine inv_eq_right_inv ?_
    rw [neg_mul_neg, mul_nonsing_inv A hA]
  · have hneg : ¬ IsUnit (-A).det := by
      rw [det_neg]
      intro hdet
      exact hA (by simpa using (isUnit_one.neg.pow n).mul hdet)
    rw [nonsing_inv_apply_not_isUnit _ hneg, nonsing_inv_apply_not_isUnit _ hA, neg_zero]

private lemma isHermitian_map_ofReal {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : E.IsHermitian) : (E.map Complex.ofReal).IsHermitian := by
  ext i j
  have hij : E j i = E i j := by
    simpa [conjTranspose_apply] using congrFun (congrFun hE.eq i) j
  simp [conjTranspose_apply, hij]

/-- The empirical resolvent `(z I_n - E)⁻¹` of a real square matrix `E` at `z : ℂ`. -/
noncomputable def empResolvent {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (z • (1 : Matrix (Fin n) (Fin n) ℂ) - E.map Complex.ofReal)⁻¹

/-- Definitional unfolding lemma for `empResolvent`. -/
theorem empResolvent_def {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) :
    empResolvent E z = (z • (1 : Matrix (Fin n) (Fin n) ℂ) - E.map Complex.ofReal)⁻¹ :=
  (rfl)

/-- Sign conversion between `(z I - E)⁻¹` and `-(E - z I)⁻¹`. -/
theorem empResolvent_eq_neg_inv_sub {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) :
    empResolvent E z = -(E.map Complex.ofReal - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ := by
  rw [empResolvent_def, ← neg_sub (E.map Complex.ofReal) (z • (1 : Matrix (Fin n) (Fin n) ℂ)),
    matrix_inv_neg]

/-- For a real symmetric matrix `E` and `z` with nonzero imaginary part, `z I_n - E` is a unit. -/
theorem isUnit_sub_emp_of_im_ne_zero {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : E.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - E.map Complex.ofReal) := by
  have hu := (isHermitian_map_ofReal hE).isUnit_sub_smul_one_of_im_ne_zero (z := z) hz
  simpa [neg_sub] using hu.neg

/-- The empirical resolvent of a real symmetric matrix is symmetric (equals its transpose). -/
theorem empResolvent_transpose {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.IsHermitian)
    (z : ℂ) :
    (empResolvent E z)ᵀ = empResolvent E z := by
  have hET : Eᵀ = E := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hE.eq
  rw [empResolvent_def, transpose_nonsing_inv, transpose_sub, transpose_smul, transpose_one,
    ← transpose_map, hET]

section L2Norm

open scoped Matrix.Norms.L2Operator

/-- Euclidean operator norm bound `‖(z I_n - E)⁻¹‖ ≤ |Im z|⁻¹` for real symmetric `E` and
non-real `z`. -/
theorem norm_empResolvent_le {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) :
    ‖empResolvent E z‖ ≤ |z.im|⁻¹ := by
  rw [empResolvent_eq_neg_inv_sub, norm_neg]
  exact (isHermitian_map_ofReal hE).l2_opNorm_inv_sub_smul_one_le (z := z) hz

end L2Norm

/-- Right-multiplication of `empResolvent E z` by `z I_n - E` equals `1` when `Im z ≠ 0`. -/
theorem mul_sub_empResolvent {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) :
    empResolvent E z * (z • (1 : Matrix (Fin n) (Fin n) ℂ) - E.map Complex.ofReal) = 1 :=
  nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (isUnit_sub_emp_of_im_ne_zero hE hz))

/-- Left-multiplication of `empResolvent E z` by `z I_n - E` equals `1` when `Im z ≠ 0`. -/
theorem sub_mul_empResolvent {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) :
    (z • (1 : Matrix (Fin n) (Fin n) ℂ) - E.map Complex.ofReal) * empResolvent E z = 1 :=
  mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (isUnit_sub_emp_of_im_ne_zero hE hz))

/-- Resolvent identity `z G(z) - I_n = G(z) E` for real symmetric `E` and `Im z ≠ 0`. -/
theorem smul_empResolvent_sub_one {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) :
    z • empResolvent E z - 1 = empResolvent E z * E.map Complex.ofReal := by
  have hmul := mul_sub_empResolvent hE hz
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, sub_eq_iff_eq_add] at hmul
  rw [hmul]
  abel

/-- The empirical Stieltjes transform `G(z) = T⁻¹ \mathrm{Tr}((z I_n - E)⁻¹)`. -/
noncomputable def empStieltjesG {n : ℕ} (T : ℕ) (E : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) : ℂ :=
  ((T : ℂ)⁻¹) * (empResolvent E z).trace

/-- Definitional unfolding lemma for `empStieltjesG`. -/
theorem empStieltjesG_def {n : ℕ} (T : ℕ) (E : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) :
    empStieltjesG T E z = ((T : ℂ)⁻¹) * (empResolvent E z).trace :=
  (rfl)

/-- The weighted resolvent trace `L(z) = T⁻¹ \mathrm{Tr}((z I_n - E)⁻¹ S)`. -/
noncomputable def empWeightedL {n : ℕ} (T : ℕ) (E S : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) : ℂ :=
  ((T : ℂ)⁻¹) * (empResolvent E z * S.map Complex.ofReal).trace

/-- Definitional unfolding lemma for `empWeightedL`. -/
theorem empWeightedL_def {n : ℕ} (T : ℕ) (E S : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) :
    empWeightedL T E S z = ((T : ℂ)⁻¹) * (empResolvent E z * S.map Complex.ofReal).trace :=
  (rfl)

private lemma empResolvent_eq_sum_of_eigenbasis {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ}
    {u : Fin n → Fin n → ℝ} (hu : Orthonormal ℝ (fun k ↦ WithLp.toLp 2 (u k)))
    {lam : Fin n → ℝ} (heig : ∀ k, E *ᵥ u k = lam k • u k) {z : ℂ} (hz : z.im ≠ 0) :
    empResolvent E z =
      ∑ k : Fin n, (z - (lam k : ℂ))⁻¹ • (Matrix.vecMulVec (u k) (u k)).map Complex.ofReal := by
  let U : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ u j i
  have hUtU : Uᵀ * U = 1 := by
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [U, dotProduct, mul_comm] using dotProduct_eq_ite_of_orthonormal hu j k
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hUtU
  have hEU : E * U = U * diagonal lam := by
    ext i j
    have hij := congrFun (heig j) i
    simpa [U, Matrix.mul_apply, mulVec, dotProduct, diagonal_apply, mul_comm] using hij
  have hE_eq : E = U * diagonal lam * Uᵀ := by
    calc E = E * (U * Uᵀ) := by rw [hUUt, Matrix.mul_one]
      _ = (E * U) * Uᵀ := by rw [Matrix.mul_assoc]
      _ = U * diagonal lam * Uᵀ := by rw [hEU]
  let UC : Matrix (Fin n) (Fin n) ℂ := U.map Complex.ofReal
  have hUC_mul : UC * UCᵀ = 1 := by
    ext i j
    have h := congrArg Complex.ofReal (congrFun (congrFun hUUt i) j)
    by_cases hij : i = j
    · subst hij
      simpa [UC, Matrix.mul_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum] using h
    · simpa [UC, Matrix.mul_apply, hij, ← Complex.ofReal_mul, ← Complex.ofReal_sum] using h
  have hUC_mul' : UCᵀ * UC = 1 := by
    ext i j
    have h := congrArg Complex.ofReal (congrFun (congrFun hUtU i) j)
    by_cases hij : i = j
    · subst hij
      simpa [UC, Matrix.mul_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum] using h
    · simpa [UC, Matrix.mul_apply, hij, ← Complex.ofReal_mul, ← Complex.ofReal_sum] using h
  have hEC : E.map Complex.ofReal = UC * diagonal (fun k ↦ (lam k : ℂ)) * UCᵀ := by
    conv_lhs => rw [hE_eq]
    ext i j
    simp [UC, Matrix.mul_apply, diagonal_apply]
  have hsub : z • (1 : Matrix (Fin n) (Fin n) ℂ) - E.map Complex.ofReal =
      UC * diagonal (fun k ↦ z - (lam k : ℂ)) * UCᵀ := by
    rw [hEC]
    have h1 : z • (1 : Matrix (Fin n) (Fin n) ℂ) =
        UC * diagonal (fun _ : Fin n ↦ z) * UCᵀ := by
      rw [← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUC_mul]
    rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub, ← diagonal_sub]
  have hne : ∀ k : Fin n, z - (lam k : ℂ) ≠ 0 := by
    intro k h0
    apply hz
    have := congrArg Complex.im h0
    simpa using this
  have hinv_diag : (UC * diagonal (fun k ↦ z - (lam k : ℂ)) * UCᵀ) *
      (UC * diagonal (fun k ↦ (z - (lam k : ℂ))⁻¹) * UCᵀ) = 1 := by
    calc (UC * diagonal (fun k ↦ z - (lam k : ℂ)) * UCᵀ) *
          (UC * diagonal (fun k ↦ (z - (lam k : ℂ))⁻¹) * UCᵀ)
        = UC * (diagonal (fun k ↦ z - (lam k : ℂ)) * (UCᵀ * UC) *
            diagonal (fun k ↦ (z - (lam k : ℂ))⁻¹)) * UCᵀ := by
          simp only [Matrix.mul_assoc]
      _ = UC * (diagonal (fun k ↦ z - (lam k : ℂ)) * diagonal (fun k ↦ (z - (lam k : ℂ))⁻¹)) *
            UCᵀ := by
          rw [hUC_mul', Matrix.mul_one]
      _ = UC * 1 * UCᵀ := by
          rw [diagonal_mul_diagonal]
          have h1 : diagonal (fun k ↦ (z - (lam k : ℂ)) * (z - (lam k : ℂ))⁻¹) = 1 := by
            ext i j
            by_cases hij : i = j
            · subst hij; simp [mul_inv_cancel₀ (hne i)]
            · simp [hij]
          rw [h1]
      _ = 1 := by rw [Matrix.mul_one, hUC_mul]
  have hres_eq : empResolvent E z = UC * diagonal (fun k ↦ (z - (lam k : ℂ))⁻¹) * UCᵀ := by
    rw [empResolvent_def, hsub]
    exact inv_eq_right_inv hinv_diag
  rw [hres_eq]
  ext i j
  rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.sum_apply]
  simp only [diagonal_mul, transpose_apply, map_apply, UC, U, of_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp [vecMulVec]
  push_cast
  ring

/-- Spectral decomposition of `empStieltjesG` in any orthonormal eigenbasis of `E`. -/
theorem empStieltjesG_eq_sum {n : ℕ} (T : ℕ) {E : Matrix (Fin n) (Fin n) ℝ}
    {u : Fin n → Fin n → ℝ} (hu : Orthonormal ℝ (fun k ↦ WithLp.toLp 2 (u k)))
    {lam : Fin n → ℝ} (heig : ∀ k, E *ᵥ u k = lam k • u k) {z : ℂ} (hz : z.im ≠ 0) :
    empStieltjesG T E z = ((T : ℂ)⁻¹) * ∑ k : Fin n, (z - (lam k : ℂ))⁻¹ := by
  rw [empStieltjesG_def, empResolvent_eq_sum_of_eigenbasis hu heig hz, trace_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [trace_smul, smul_eq_mul]
  have htr : ((Matrix.vecMulVec (u k) (u k)).map Complex.ofReal).trace = 1 := by
    have hdot := dotProduct_eq_ite_of_orthonormal hu k k
    simp only [ite_true, dotProduct] at hdot
    simp only [trace, diag_apply, map_apply, vecMulVec_apply, ← Complex.ofReal_sum]
    exact_mod_cast hdot
  rw [htr, mul_one]

/-- Spectral decomposition of `empWeightedL` in any orthonormal eigenbasis of `E`. -/
theorem empWeightedL_eq_sum {n : ℕ} (T : ℕ) {E : Matrix (Fin n) (Fin n) ℝ}
    (S : Matrix (Fin n) (Fin n) ℝ)
    {u : Fin n → Fin n → ℝ} (hu : Orthonormal ℝ (fun k ↦ WithLp.toLp 2 (u k)))
    {lam : Fin n → ℝ} (heig : ∀ k, E *ᵥ u k = lam k • u k) {z : ℂ} (hz : z.im ≠ 0) :
    empWeightedL T E S z =
      ((T : ℂ)⁻¹) *
        ∑ k : Fin n, ((u k ⬝ᵥ S *ᵥ u k : ℝ) : ℂ) * (z - (lam k : ℂ))⁻¹ := by
  rw [empWeightedL_def, empResolvent_eq_sum_of_eigenbasis hu heig hz, Finset.sum_mul, trace_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_mul_assoc, trace_smul, smul_eq_mul, mul_comm (z - (lam k : ℂ))⁻¹]
  congr 1
  simp only [trace, diag_apply, Matrix.mul_apply, map_apply, vecMulVec_apply,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  congr 1
  rw [Finset.sum_comm]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma im_inv_ofReal_add_mul_I (r η : ℝ) :
    (((r : ℂ) + (η : ℂ) * Complex.I)⁻¹).im = -(η / (r ^ 2 + η ^ 2)) := by
  rw [Complex.inv_im]
  have hre : ((r : ℂ) + (η : ℂ) * Complex.I).re = r := by simp
  have him : ((r : ℂ) + (η : ℂ) * Complex.I).im = η := by simp
  have hns : Complex.normSq ((r : ℂ) + (η : ℂ) * Complex.I) = r ^ 2 + η ^ 2 := by
    rw [Complex.normSq_apply, hre, him, sq, sq]
  rw [him, hns, neg_div]

/-- Imaginary part of `empStieltjesG` at `x + η i` in an orthonormal eigenbasis. -/
theorem im_empStieltjesG_eq_sum {n : ℕ} (T : ℕ) {E : Matrix (Fin n) (Fin n) ℝ}
    {u : Fin n → Fin n → ℝ} (hu : Orthonormal ℝ (fun k ↦ WithLp.toLp 2 (u k)))
    {lam : Fin n → ℝ} (heig : ∀ k, E *ᵥ u k = lam k • u k) (x : ℝ) {η : ℝ} (hη : η ≠ 0) :
    (empStieltjesG T E ((x : ℂ) + (η : ℂ) * Complex.I)).im =
      -((T : ℝ)⁻¹) * ∑ k : Fin n, η / ((x - lam k) ^ 2 + η ^ 2) := by
  have hz : ((x : ℂ) + (η : ℂ) * Complex.I).im ≠ 0 := by simpa using hη
  rw [empStieltjesG_eq_sum T hu heig hz]
  have hT : ((T : ℂ)⁻¹) = (((T : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hT, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.im_sum]
  simp_rw [show ∀ k : Fin n, (x : ℂ) + (η : ℂ) * Complex.I - (lam k : ℂ) =
      ((x - lam k : ℝ) : ℂ) + (η : ℂ) * Complex.I by intro k; push_cast; ring,
    im_inv_ofReal_add_mul_I, Finset.sum_neg_distrib, mul_neg, neg_mul]

/-- Imaginary part of `empWeightedL` at `x + η i` in an orthonormal eigenbasis. -/
theorem im_empWeightedL_eq_sum {n : ℕ} (T : ℕ) {E : Matrix (Fin n) (Fin n) ℝ}
    (S : Matrix (Fin n) (Fin n) ℝ)
    {u : Fin n → Fin n → ℝ} (hu : Orthonormal ℝ (fun k ↦ WithLp.toLp 2 (u k)))
    {lam : Fin n → ℝ} (heig : ∀ k, E *ᵥ u k = lam k • u k) (x : ℝ) {η : ℝ} (hη : η ≠ 0) :
    (empWeightedL T E S ((x : ℂ) + (η : ℂ) * Complex.I)).im =
      -((T : ℝ)⁻¹) * ∑ k : Fin n, (u k ⬝ᵥ S *ᵥ u k) * (η / ((x - lam k) ^ 2 + η ^ 2)) := by
  have hz : ((x : ℂ) + (η : ℂ) * Complex.I).im ≠ 0 := by simpa using hη
  rw [empWeightedL_eq_sum T S hu heig hz]
  have hT : ((T : ℂ)⁻¹) = (((T : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hT, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.im_sum]
  simp_rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    show ∀ k : Fin n, (x : ℂ) + (η : ℂ) * Complex.I - (lam k : ℂ) =
      ((x - lam k : ℝ) : ℂ) + (η : ℂ) * Complex.I by intro k; push_cast; ring,
    im_inv_ofReal_add_mul_I, mul_neg, Finset.sum_neg_distrib, mul_neg, neg_mul]

private lemma intervalIntegral_lorentzian (a b c η : ℝ) :
    (∫ x in a..b, η / ((x - c) ^ 2 + η ^ 2)) =
      Real.arctan ((b - c) / η) - Real.arctan ((a - c) / η) := by
  have hsub : (∫ x in a..b, η / ((x - c) ^ 2 + η ^ 2)) =
      ∫ y in (a - c)..(b - c), η / (η ^ 2 + y ^ 2) := by
    rw [← intervalIntegral.integral_comp_sub_right (fun y ↦ η / (η ^ 2 + y ^ 2)) c]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring
  rw [hsub, _root_.integral_div_sq_add_sq]

private lemma tendsto_arctan_div_nhdsGT {c : ℝ} (hc : c ≠ 0) :
    Filter.Tendsto (fun η : ℝ ↦ Real.arctan (c / η)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (if 0 < c then 1 * (Real.pi / 2) else -(1 * (Real.pi / 2)))) := by
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · simp only [hc_neg.not_gt, ite_false, one_mul]
    have hdiv : Filter.Tendsto (fun η : ℝ ↦ c / η) (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
      simpa [div_eq_mul_inv] using
        Filter.Tendsto.const_mul_atTop_of_neg hc_neg tendsto_inv_nhdsGT_zero
    exact (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hdiv
  · simp only [hc_pos, ite_true, one_mul]
    have hdiv : Filter.Tendsto (fun η : ℝ ↦ c / η) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
      simpa [div_eq_mul_inv] using
        Filter.Tendsto.const_mul_atTop hc_pos tendsto_inv_nhdsGT_zero
    exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv

private lemma tendsto_arctan_div_nhdsLT {c : ℝ} (hc : c ≠ 0) :
    Filter.Tendsto (fun η : ℝ ↦ Real.arctan (c / η)) (nhdsWithin 0 (Set.Iio 0))
      (nhds (if 0 < c then (-1) * (Real.pi / 2) else -((-1) * (Real.pi / 2)))) := by
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · simp only [hc_neg.not_gt, ite_false, neg_mul, one_mul, neg_neg]
    have hdiv : Filter.Tendsto (fun η : ℝ ↦ c / η) (nhdsWithin 0 (Set.Iio 0)) Filter.atTop := by
      simpa [div_eq_mul_inv] using
        Filter.Tendsto.const_mul_atBot_of_neg hc_neg tendsto_inv_nhdsLT_zero
    exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv
  · simp only [hc_pos, ite_true, neg_mul, one_mul]
    have hdiv : Filter.Tendsto (fun η : ℝ ↦ c / η) (nhdsWithin 0 (Set.Iio 0)) Filter.atBot := by
      simpa [div_eq_mul_inv] using
        Filter.Tendsto.const_mul_atBot hc_pos tendsto_inv_nhdsLT_zero
    exact (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hdiv

private lemma tendsto_lorentzian_integral_aux {a b lam s : ℝ} {L : Filter ℝ}
    (hab : a < b) (hmem : lam ∉ Set.Icc a b ∨ lam ∈ Set.Ioo a b)
    (harctan : ∀ {c : ℝ}, c ≠ 0 →
      Filter.Tendsto (fun η : ℝ ↦ Real.arctan (c / η)) L
        (nhds (if 0 < c then s * (Real.pi / 2) else -(s * (Real.pi / 2))))) :
    Filter.Tendsto (fun η : ℝ ↦ ∫ x in a..b, η / ((x - lam) ^ 2 + η ^ 2)) L
      (nhds (if lam ∈ Set.Ioo a b then s * Real.pi else 0)) := by
  simp_rw [intervalIntegral_lorentzian]
  rcases hmem with hnot | hin
  · have hnot_oo : lam ∉ Set.Ioo a b := fun h ↦ hnot (Set.Ioo_subset_Icc_self h)
    simp only [hnot_oo, ite_false]
    have hcases : b < lam ∨ lam < a := by
      by_contra hcon
      push Not at hcon
      exact hnot ⟨hcon.2, hcon.1⟩
    rcases hcases with hlt | hgt
    · have h1 := harctan (sub_ne_zero.mpr hlt.ne)
      have h2 := harctan (sub_ne_zero.mpr (hab.trans hlt).ne)
      simp only [sub_pos.not.mpr (not_lt.mpr hlt.le),
        sub_pos.not.mpr (not_lt.mpr (hab.trans hlt).le), ite_false] at h1 h2
      simpa using h1.sub h2
    · have h1 := harctan (sub_ne_zero.mpr (hgt.trans hab).ne')
      have h2 := harctan (sub_ne_zero.mpr hgt.ne')
      simp only [sub_pos.mpr (hgt.trans hab), sub_pos.mpr hgt, ite_true] at h1 h2
      simpa using h1.sub h2
  · simp only [hin, ite_true]
    have h1 := harctan (sub_ne_zero.mpr hin.2.ne')
    have h2 := harctan (sub_ne_zero.mpr hin.1.ne)
    simp only [sub_pos.mpr hin.2, ite_true] at h1
    simp only [sub_pos.not.mpr (not_lt.mpr hin.1.le), ite_false] at h2
    have hs : s * (Real.pi / 2) - -(s * (Real.pi / 2)) = s * Real.pi := by ring
    simpa [hs] using h1.sub h2

private lemma intervalIntegrable_lorentzian (a b c η : ℝ) (hη : η ≠ 0) :
    IntervalIntegrable (fun x : ℝ ↦ η / ((x - c) ^ 2 + η ^ 2)) MeasureTheory.volume a b := by
  refine Continuous.intervalIntegrable ?_ a b
  refine continuous_const.div (by fun_prop) fun x ↦ ?_
  positivity

/-- Radon–Nikodym / Stieltjes ratio representation for the empirical eigenvalue projections: on an
isolating interval around `lam k`, the ratio of integrated imaginary parts of `L(x + i η)` and
`G(x + i η)` converges as `η → 0` (`η ≠ 0`) to the average of `u_j^T S u_j` over all indices `j`
with `lam j = lam k`. -/
theorem tendsto_intervalIntegral_im_empWeightedL_div_empStieltjesG {n T : ℕ} (hT : 0 < T)
    {E : Matrix (Fin n) (Fin n) ℝ} (S : Matrix (Fin n) (Fin n) ℝ)
    {u : Fin n → Fin n → ℝ} (hu : Orthonormal ℝ (fun k ↦ WithLp.toLp 2 (u k)))
    {lam : Fin n → ℝ} (heig : ∀ j, E *ᵥ u j = lam j • u j)
    (k : Fin n) {ε : ℝ} (hε : 0 < ε)
    (hiso : ∀ j, lam j ∈ Set.Icc (lam k - ε) (lam k + ε) → lam j = lam k) :
    Filter.Tendsto
      (fun η : ℝ ↦
        (∫ x in (lam k - ε)..(lam k + ε),
          (empWeightedL T E S ((x : ℂ) + (η : ℂ) * Complex.I)).im) /
        (∫ x in (lam k - ε)..(lam k + ε),
          (empStieltjesG T E ((x : ℂ) + (η : ℂ) * Complex.I)).im))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (((Finset.univ.filter fun j ↦ lam j = lam k).card : ℝ)⁻¹ *
        ∑ j ∈ Finset.univ.filter (fun j ↦ lam j = lam k), u j ⬝ᵥ S *ᵥ u j)) := by
  let a := lam k - ε
  let b := lam k + ε
  let F : Finset (Fin n) := Finset.univ.filter fun j ↦ lam j = lam k
  let w : Fin n → ℝ := fun j ↦ u j ⬝ᵥ S *ᵥ u j
  let I : Fin n → ℝ → ℝ := fun j η ↦ ∫ x in a..b, η / ((x - lam j) ^ 2 + η ^ 2)
  have hab : a < b := by dsimp [a, b]; linarith
  have hF_card_pos : 0 < F.card :=
    Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩⟩
  have hF_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF_card_pos
  have hT_ne : -((T : ℝ)⁻¹) ≠ 0 := by
    simp [Nat.cast_ne_zero.mpr hT.ne']
  have hcongr : ∀ {η : ℝ}, η ≠ 0 →
      (∫ x in a..b, (empWeightedL T E S ((x : ℂ) + (η : ℂ) * Complex.I)).im) /
        (∫ x in a..b, (empStieltjesG T E ((x : ℂ) + (η : ℂ) * Complex.I)).im) =
      (∑ j : Fin n, w j * I j η) / (∑ j : Fin n, I j η) := by
    intro η hη
    have hG_int : (∫ x in a..b, (empStieltjesG T E ((x : ℂ) + (η : ℂ) * Complex.I)).im) =
        -((T : ℝ)⁻¹) * ∑ j : Fin n, I j η := by
      have hfn : (fun x : ℝ ↦ (empStieltjesG T E ((x : ℂ) + (η : ℂ) * Complex.I)).im) =
          fun x : ℝ ↦ -((T : ℝ)⁻¹) * ∑ j : Fin n, η / ((x - lam j) ^ 2 + η ^ 2) := by
        ext x
        exact im_empStieltjesG_eq_sum T hu heig x hη
      rw [hfn, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
      intro j _
      exact intervalIntegrable_lorentzian a b (lam j) η hη
    have hL_int : (∫ x in a..b, (empWeightedL T E S ((x : ℂ) + (η : ℂ) * Complex.I)).im) =
        -((T : ℝ)⁻¹) * ∑ j : Fin n, w j * I j η := by
      have hfn : (fun x : ℝ ↦ (empWeightedL T E S ((x : ℂ) + (η : ℂ) * Complex.I)).im) =
          fun x : ℝ ↦ -((T : ℝ)⁻¹) * ∑ j : Fin n, w j * (η / ((x - lam j) ^ 2 + η ^ 2)) := by
        ext x
        exact im_empWeightedL_eq_sum T S hu heig x hη
      rw [hfn, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
      · congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [intervalIntegral.integral_const_mul]
      · intro j _
        exact (intervalIntegrable_lorentzian a b (lam j) η hη).const_mul (w j)
    rw [hL_int, hG_int, mul_div_mul_left _ _ hT_ne]
  have hmem : ∀ j : Fin n, lam j ∉ Set.Icc a b ∨ lam j ∈ Set.Ioo a b := by
    intro j
    by_cases hj : lam j ∈ Set.Icc a b
    · right
      have heq := hiso j hj
      dsimp [a, b]
      rw [heq]
      exact ⟨by linarith, by linarith⟩
    · exact Or.inl hj
  have hI_iff : ∀ j : Fin n, lam j ∈ Set.Ioo a b ↔ j ∈ F := by
    intro j
    refine ⟨fun hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hiso j (Set.Ioo_subset_Icc_self hj)⟩,
      fun hj ↦ ?_⟩
    have heq : lam j = lam k := (Finset.mem_filter.mp hj).2
    dsimp [a, b]
    rw [heq]
    exact ⟨by linarith, by linarith⟩
  have hratio : ∀ {L : Filter ℝ} {s : ℝ}, s ≠ 0 →
      (∀ j : Fin n, Filter.Tendsto (I j) L (nhds (if j ∈ F then s * Real.pi else 0))) →
      Filter.Tendsto
        (fun η : ℝ ↦ (∑ j : Fin n, w j * I j η) / (∑ j : Fin n, I j η)) L
        (nhds ((F.card : ℝ)⁻¹ * ∑ j ∈ F, w j)) := by
    intro L s hs hI
    have hnum : Filter.Tendsto (fun η : ℝ ↦ ∑ j : Fin n, w j * I j η) L
        (nhds (∑ j : Fin n, w j * (if j ∈ F then s * Real.pi else 0))) :=
      tendsto_finsetSum _ fun j _ ↦ Filter.Tendsto.const_mul (w j) (hI j)
    have hden : Filter.Tendsto (fun η : ℝ ↦ ∑ j : Fin n, I j η) L
        (nhds (∑ j : Fin n, (if j ∈ F then s * Real.pi else 0))) :=
      tendsto_finsetSum _ fun j _ ↦ hI j
    have hnum_eq : (∑ j : Fin n, w j * (if j ∈ F then s * Real.pi else 0)) =
        (s * Real.pi) * ∑ j ∈ F, w j := by
      simp [mul_ite, Finset.sum_ite_mem, Finset.mul_sum, mul_comm]
    have hden_eq : (∑ j : Fin n, (if j ∈ F then s * Real.pi else 0)) =
        (s * Real.pi) * (F.card : ℝ) := by
      simp [Finset.sum_ite_mem, nsmul_eq_mul, mul_comm]
    have hs_pi : s * Real.pi ≠ 0 := mul_ne_zero hs Real.pi_ne_zero
    have hden_ne : (∑ j : Fin n, (if j ∈ F then s * Real.pi else 0)) ≠ 0 := by
      rw [hden_eq]
      exact mul_ne_zero hs_pi hF_pos.ne'
    convert hnum.div hden hden_ne using 1
    rw [hnum_eq, hden_eq, mul_div_mul_left _ _ hs_pi, div_eq_inv_mul]
  have hGT : Filter.Tendsto
      (fun η : ℝ ↦ (∑ j : Fin n, w j * I j η) / (∑ j : Fin n, I j η))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((F.card : ℝ)⁻¹ * ∑ j ∈ F, w j)) :=
    hratio one_ne_zero fun j ↦ by
      simpa [hI_iff j] using
        tendsto_lorentzian_integral_aux hab (hmem j) tendsto_arctan_div_nhdsGT
  have hLT : Filter.Tendsto
      (fun η : ℝ ↦ (∑ j : Fin n, w j * I j η) / (∑ j : Fin n, I j η))
      (nhdsWithin 0 (Set.Iio 0))
      (nhds ((F.card : ℝ)⁻¹ * ∑ j ∈ F, w j)) :=
    hratio (neg_ne_zero.mpr one_ne_zero) fun j ↦ by
      simpa [hI_iff j] using
        tendsto_lorentzian_integral_aux hab (hmem j) tendsto_arctan_div_nhdsLT
  have hcompl : ({0}ᶜ : Set ℝ) = Set.Iio 0 ∪ Set.Ioi 0 := by
    ext η
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
      ne_iff_lt_or_gt]
  have hsup : Filter.Tendsto
      (fun η : ℝ ↦ (∑ j : Fin n, w j * I j η) / (∑ j : Fin n, I j η))
      (nhdsWithin 0 {0}ᶜ)
      (nhds ((F.card : ℝ)⁻¹ * ∑ j ∈ F, w j)) := by
    rw [hcompl, nhdsWithin_union]
    exact hLT.sup hGT
  refine hsup.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (hcongr hη).symm

/-- When `lam k` is a simple eigenvalue, the Radon–Nikodym / Stieltjes ratio converges as
`η → 0` (`η ≠ 0`) to `u k ⬝ᵥ S *ᵥ u k`. -/
theorem tendsto_intervalIntegral_im_empWeightedL_div_empStieltjesG_of_simple {n T : ℕ} (hT : 0 < T)
    {E : Matrix (Fin n) (Fin n) ℝ} (S : Matrix (Fin n) (Fin n) ℝ)
    {u : Fin n → Fin n → ℝ} (hu : Orthonormal ℝ (fun k ↦ WithLp.toLp 2 (u k)))
    {lam : Fin n → ℝ} (heig : ∀ j, E *ᵥ u j = lam j • u j)
    (k : Fin n) {ε : ℝ} (hε : 0 < ε)
    (hiso : ∀ j, lam j ∈ Set.Icc (lam k - ε) (lam k + ε) → lam j = lam k)
    (hsimple : ∀ j, lam j = lam k → j = k) :
    Filter.Tendsto
      (fun η : ℝ ↦
        (∫ x in (lam k - ε)..(lam k + ε),
          (empWeightedL T E S ((x : ℂ) + (η : ℂ) * Complex.I)).im) /
        (∫ x in (lam k - ε)..(lam k + ε),
          (empStieltjesG T E ((x : ℂ) + (η : ℂ) * Complex.I)).im))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (u k ⬝ᵥ S *ᵥ u k)) := by
  have hfilter : (Finset.univ.filter fun j ↦ lam j = lam k) = {k} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨hsimple j, fun h ↦ h ▸ rfl⟩
  simpa [hfilter] using
    tendsto_intervalIntegral_im_empWeightedL_div_empStieltjesG hT S hu heig k hε hiso

/-- Algebraic imaginary-part identity behind the asymptotic RIE formula:
`\Im(-(1 - q + z G)⁻¹) / \Im(G) = ‖1 - q + z G‖⁻² \Im(z G) / \Im(G)`. -/
theorem neg_im_inv_one_sub_add_mul_div_im (q : ℝ) (z G : ℂ)
    (hden : 1 - (q : ℂ) + z * G ≠ 0) (hG : G.im ≠ 0) :
    (-(1 - (q : ℂ) + z * G)⁻¹).im / G.im =
      (‖1 - (q : ℂ) + z * G‖ ^ 2)⁻¹ * ((z * G).im / G.im) := by
  set w : ℂ := 1 - (q : ℂ) + z * G
  have hsq_ne : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hden)
  have hns : Complex.normSq w = ‖w‖ ^ 2 := Complex.normSq_eq_norm_sq w
  have him : w.im = (z * G).im := by simp [w]
  have hinv_im : (-w⁻¹).im = (‖w‖ ^ 2)⁻¹ * (z * G).im := by
    rw [Complex.neg_im, Complex.inv_im, hns, him, neg_div, neg_neg, div_eq_inv_mul, mul_comm]
  refine mul_left_cancel₀ hsq_ne ?_
  refine mul_right_cancel₀ hG ?_
  calc ‖w‖ ^ 2 * ((-w⁻¹).im / G.im) * G.im
      = ‖w‖ ^ 2 * ((-w⁻¹).im / G.im * G.im) := by rw [mul_assoc]
    _ = ‖w‖ ^ 2 * (-w⁻¹).im := by rw [div_mul_cancel₀ _ hG]
    _ = (z * G).im := by rw [hinv_im, mul_inv_cancel_left₀ hsq_ne]
    _ = ‖w‖ ^ 2 * ((‖w‖ ^ 2)⁻¹ * ((z * G).im / G.im)) * G.im := by
        rw [mul_assoc, mul_assoc, div_mul_cancel₀ _ hG, mul_inv_cancel_left₀ hsq_ne]

end Resolvent

section NonVacuity

open scoped Matrix.Norms.Frobenius

private lemma orthonormal_stdBasis_fin_two :
    Orthonormal ℝ
      (fun k : Fin 2 ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if k = i then (1 : ℝ) else 0)) := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [PiLp.inner_apply, RCLike.inner_apply', conj_trivial, Fin.sum_univ_two] <;>
    norm_num

/-- Concrete `Fin 2` witness checking non-vacuity of the optimal RIE Frobenius minimization
with `S = diag(2, 1)` and `d = (4, 5)` on the standard basis. -/
theorem optimalRIE_fin_two_witness :
    let u : Fin 2 → Fin 2 → ℝ := fun k i ↦ if k = i then 1 else 0
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun i ↦ if i = 0 then 2 else 1)
    let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 4 else 5
    Orthonormal ℝ (fun k ↦ WithLp.toLp 2 (u k)) ∧
      ‖optimalRIE u S - S‖ = 0 ∧
      ‖eigenbasisEstimator u d - S‖ ^ 2 = 20 := by
  intro u S d
  have hu : Orthonormal ℝ (fun k ↦ WithLp.toLp 2 (u k)) := orthonormal_stdBasis_fin_two
  have hdot : ∀ k : Fin 2, u k ⬝ᵥ S *ᵥ u k = if k = 0 then 2 else 1 := by
    intro k
    fin_cases k <;> simp [u, S, dotProduct, mulVec]
  have hopt : optimalRIE u S = S := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [optimalRIE_eq_sum, hdot, u, S, vecMulVec_apply, Fin.sum_univ_two]
  refine ⟨hu, by simp [hopt], ?_⟩
  rw [frobenius_norm_eigenbasisEstimator_sub_sq hu S d, hopt, sub_self, norm_zero,
    zero_pow two_ne_zero, zero_add, Fin.sum_univ_two]
  simp only [hdot]
  norm_num [d]

/-- Concrete `Fin 2` witness checking non-vacuity of `empStieltjesG` and
`empWeightedL` for `E = diag(3, 1)`, `S = diag(2, 1)`, `T = 2`, `z = i`. -/
theorem empResolvent_fin_two_witness :
    let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun i ↦ if i = 0 then 3 else 1)
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun i ↦ if i = 0 then 2 else 1)
    empStieltjesG 2 E Complex.I = (2 : ℂ)⁻¹ * ((Complex.I - 3)⁻¹ + (Complex.I - 1)⁻¹) ∧
      empWeightedL 2 E S Complex.I =
        (2 : ℂ)⁻¹ * (2 * (Complex.I - 3)⁻¹ + 1 * (Complex.I - 1)⁻¹) := by
  intro E S
  let u : Fin 2 → Fin 2 → ℝ := fun k i ↦ if k = i then 1 else 0
  let lam : Fin 2 → ℝ := fun k ↦ if k = 0 then 3 else 1
  have hu : Orthonormal ℝ (fun k ↦ WithLp.toLp 2 (u k)) := orthonormal_stdBasis_fin_two
  have heig : ∀ k : Fin 2, E *ᵥ u k = lam k • u k := by
    intro k
    ext i
    fin_cases k <;> fin_cases i <;> simp [E, u, lam, mulVec, dotProduct]
  have hG := empStieltjesG_eq_sum 2 hu heig (z := Complex.I) (by simp)
  have hL := empWeightedL_eq_sum 2 S hu heig (z := Complex.I) (by simp)
  have hdot0 : u 0 ⬝ᵥ S *ᵥ u 0 = 2 := by simp [u, S, dotProduct, mulVec]
  have hdot1 : u 1 ⬝ᵥ S *ᵥ u 1 = 1 := by simp [u, S, dotProduct, mulVec]
  refine ⟨?_, ?_⟩
  · simpa [Fin.sum_univ_two, lam] using hG
  · rw [Fin.sum_univ_two] at hL
    simpa [lam, hdot0, hdot1] using hL

/-- Concrete `Fin 2` witness checking non-vacuity of
`tendsto_intervalIntegral_im_empWeightedL_div_empStieltjesG_of_simple` for
`E = diag(3, 1)`, `S = diag(2, 1)`, `T = 2`, `k = 0`, `ε = 1`. -/
theorem tendsto_intervalIntegral_fin_two_witness :
    let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun i ↦ if i = 0 then 3 else 1)
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun i ↦ if i = 0 then 2 else 1)
    Filter.Tendsto
      (fun η : ℝ ↦
        (∫ x in (2 : ℝ)..(4 : ℝ),
          (empWeightedL 2 E S ((x : ℂ) + (η : ℂ) * Complex.I)).im) /
        (∫ x in (2 : ℝ)..(4 : ℝ),
          (empStieltjesG 2 E ((x : ℂ) + (η : ℂ) * Complex.I)).im))
      (nhdsWithin 0 {0}ᶜ)
      (nhds 2) := by
  intro E S
  let u : Fin 2 → Fin 2 → ℝ := fun k i ↦ if k = i then 1 else 0
  let lam : Fin 2 → ℝ := fun k ↦ if k = 0 then 3 else 1
  have hu : Orthonormal ℝ (fun k ↦ WithLp.toLp 2 (u k)) := orthonormal_stdBasis_fin_two
  have heig : ∀ k : Fin 2, E *ᵥ u k = lam k • u k := by
    intro k
    ext i
    fin_cases k <;> fin_cases i <;> simp [E, u, lam, mulVec, dotProduct]
  have hiso : ∀ j : Fin 2, lam j ∈ Set.Icc (lam 0 - 1) (lam 0 + 1) → lam j = lam 0 := by
    intro j hj
    fin_cases j
    · rfl
    · simp only [lam] at hj
      norm_num at hj
  have hsimple : ∀ j : Fin 2, lam j = lam 0 → j = 0 := by
    intro j hj
    fin_cases j
    · rfl
    · simp [lam] at hj
  have hdot0 : u 0 ⬝ᵥ S *ᵥ u 0 = 2 := by simp [u, S, dotProduct, mulVec]
  have hlim := tendsto_intervalIntegral_im_empWeightedL_div_empStieltjesG_of_simple
    (n := 2) (T := 2) (by decide) S hu heig 0 zero_lt_one hiso hsimple
  norm_num [lam, hdot0] at hlim
  exact hlim

/-- Concrete `Fin 2` witness with non-diagonal `S`, showing strictly positive residual
`‖optimalRIE u S - S‖ ^ 2 = 2` and strict improvement for `d = (4, 5)`. -/
theorem optimalRIE_nondiag_fin_two_witness :
    let u : Fin 2 → Fin 2 → ℝ := fun k i ↦ if k = i then 1 else 0
    let S : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of (fun i j ↦ if i = j then (if i = 0 then 2 else 1) else 1)
    let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 4 else 5
    ‖optimalRIE u S - S‖ ^ 2 = 2 ∧
      ‖eigenbasisEstimator u d - S‖ ^ 2 = 22 ∧
      ‖optimalRIE u S - S‖ < ‖eigenbasisEstimator u d - S‖ := by
  intro u S d
  have hu : Orthonormal ℝ (fun k ↦ WithLp.toLp 2 (u k)) := orthonormal_stdBasis_fin_two
  have hdot : ∀ k : Fin 2, u k ⬝ᵥ S *ᵥ u k = if k = 0 then 2 else 1 := by
    intro k
    fin_cases k <;> simp [u, S, dotProduct, mulVec]
  have hopt_sq : ‖optimalRIE u S - S‖ ^ 2 = 2 := by
    rw [frobenius_norm_sq_eq_trace_mul_transpose]
    have hent : ∀ i j : Fin 2,
        (optimalRIE u S - S) i j = if i = j then 0 else -1 := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [optimalRIE_def, hdot, u, S]
    simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, Fin.sum_univ_two, hent]
    norm_num
  have hd_sq : ‖eigenbasisEstimator u d - S‖ ^ 2 = 22 := by
    rw [frobenius_norm_eigenbasisEstimator_sub_sq hu S d, hopt_sq, Fin.sum_univ_two]
    simp only [hdot]
    norm_num [d]
  refine ⟨hopt_sq, hd_sq, ?_⟩
  nlinarith [norm_nonneg (optimalRIE u S - S), norm_nonneg (eigenbasisEstimator u d - S)]

/-- Concrete `Fin 2` witness checking non-vacuity of
`tendsto_intervalIntegral_im_empWeightedL_div_empStieltjesG` in a repeated-eigenvalue
case `E = diag(3, 3)` with `S = diag(2, 1)`, where the limit averages to `3 / 2`. -/
theorem tendsto_intervalIntegral_degenerate_fin_two_witness :
    let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun _ ↦ 3)
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun i ↦ if i = 0 then 2 else 1)
    Filter.Tendsto
      (fun η : ℝ ↦
        (∫ x in (2 : ℝ)..(4 : ℝ),
          (empWeightedL 2 E S ((x : ℂ) + (η : ℂ) * Complex.I)).im) /
        (∫ x in (2 : ℝ)..(4 : ℝ),
          (empStieltjesG 2 E ((x : ℂ) + (η : ℂ) * Complex.I)).im))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (3 / 2 : ℝ)) := by
  intro E S
  let u : Fin 2 → Fin 2 → ℝ := fun k i ↦ if k = i then 1 else 0
  let lam : Fin 2 → ℝ := fun _ ↦ 3
  have hu : Orthonormal ℝ (fun k ↦ WithLp.toLp 2 (u k)) := orthonormal_stdBasis_fin_two
  have heig : ∀ k : Fin 2, E *ᵥ u k = lam k • u k := by
    intro k
    ext i
    fin_cases k <;> fin_cases i <;> simp [E, u, lam, mulVec, dotProduct]
  have hiso : ∀ j : Fin 2, lam j ∈ Set.Icc (lam 0 - 1) (lam 0 + 1) → lam j = lam 0 := by
    intro j _
    rfl
  have hdot0 : u 0 ⬝ᵥ S *ᵥ u 0 = 2 := by simp [u, S, dotProduct, mulVec]
  have hdot1 : u 1 ⬝ᵥ S *ᵥ u 1 = 1 := by simp [u, S, dotProduct, mulVec]
  have hlim := tendsto_intervalIntegral_im_empWeightedL_div_empStieltjesG
    (n := 2) (T := 2) (by decide) S hu heig 0 zero_lt_one hiso
  have hfilter : (Finset.univ.filter fun j : Fin 2 ↦ lam j = lam 0) = Finset.univ := by
    ext j; simp [lam]
  rw [hfilter, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two, hdot0, hdot1] at hlim
  norm_num [lam] at hlim
  exact hlim

/-- Concrete non-vacuity witness for `neg_im_inv_one_sub_add_mul_div_im`. -/
theorem neg_im_inv_one_sub_add_mul_div_im_witness :
    (-(1 - (1 : ℂ) + Complex.I * Complex.I)⁻¹).im / Complex.I.im =
      (‖1 - (1 : ℂ) + Complex.I * Complex.I‖ ^ 2)⁻¹ * ((Complex.I * Complex.I).im / Complex.I.im) :=
  neg_im_inv_one_sub_add_mul_div_im 1 Complex.I Complex.I (by simp) (by simp)

end NonVacuity

end Papers.arxiv_2201_05690

end
