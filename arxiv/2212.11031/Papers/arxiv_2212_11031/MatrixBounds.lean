module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Nieman, Botond Szabo, Harry van
   Zanten, "Uncertainty quantification for sparse spectral variational approximations in
   Gaussian process regression", arXiv:2212.11031, https://arxiv.org/abs/2212.11031. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2212_11031.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# Matrix Inequalities, Gershgorin, Vivarelli, and Hoeffding Bounds

This module formalizes the finite-dimensional matrix inequalities and empirical Gram matrix
concentration bounds used in the proofs of Theorem `t:contraction`, Theorem `t:radius`, and
Lemma `l:loss` in Nieman, Szabo, and van Zanten (`arXiv:2212.11031`):

- **Gershgorin circle theorem** (Lemma `l:circle`) in both row and column forms, together with
  L2 operator-norm and quadratic-form bounds for real symmetric matrices.
- **Loewner order and trace inequalities**: operator antitonicity of matrix inversion on
  positive definite matrices, the diagonal inverse lower bound $(A_{jj})^{-1} \le (A^{-1})_{jj}$,
  the Vivarelli lower bound on $\mathrm{tr}(C_m)$ (eq. (12) of Vivarelli 1999), unconditional
  upper bounds on $\mathrm{tr}(C_m)$, and the trace inequality
  $|\mathrm{tr}(M Z)| \le \|M\| \mathrm{tr}(Z)$ for positive semidefinite $Z$.
- **Perturbation identity and deterministic trace bound** on the good empirical Gram event
  $\Omega_m^c$ (eq. `e:trbd`).
- **Hoeffding concentration** for the empirical Gram error matrix entries and union bounds for
  the bad events $\Omega_{j,m}$ (eq. `e:Omega`) and $\Omega_m$.
- **Expected posterior trace bound** (eq. `e:learningcurve`):
  $\mathrm{E}_0[\mathrm{tr}(C_m)] \lesssim n^{-1} \sum_{j < m} \nu_j$.

## Main declarations

- `Papers.arxiv_2212_11031.gershgorin_circle`, `gershgorin_circle_col`,
  `symm_opNorm_le_rowSum`, `abs_dotProduct_mulVec_le_opNorm`,
  `symm_abs_dotProduct_mulVec_le_rowSum`
- `Papers.arxiv_2212_11031.inv_le_inv_of_posDef`, `posDef_inv_diag_ge_inv`,
  `trace_varCovMatrix_le_sum_lam`, `trace_varCovMatrix_le_scaled_sum_nu`,
  `trace_varCovMatrix_ge_vivarelli_sum`, `trace_varCovMatrix_ge_vivarelli`,
  `abs_trace_mul_posSemidef_le_of_quad`, `abs_trace_mul_posSemidef_le`
- `Papers.arxiv_2212_11031.gramErr`, `gramBadEventRow`, `gramBadEvent`,
  `varCovMatrix_sub_diag_eq`, `trace_varCovMatrix_le_of_not_mem_gramBadEvent`
- `Papers.arxiv_2212_11031.integral_phi_mul_phi`, `hoeffding_gramErr_entry`,
  `designMeasure_gramBadEventRow_le`, `designMeasure_gramBadEvent_le`
- `Papers.arxiv_2212_11031.measurable_varCovMatrix`, `integrable_trace_varCovMatrix`,
  `integral_trace_varCovMatrix_le`

## Source correspondence

- Lemma `l:circle`, eqs. `e:learningcurve`, `e:trbd`, `e:Omega`, and the Vivarelli bound in the
  proof of Theorem `t:radius` in `variationalUQ.tex` (`arXiv:2212.11031`).
-/

public section

namespace Papers.arxiv_2212_11031

open MeasureTheory ProbabilityTheory Matrix InnerProductSpace Filter
open scoped InnerProductSpace BigOperators ENNReal NNReal MatrixOrder Matrix.Norms.L2Operator
  Topology

section GershgorinAndOpNorm

/-- **Gershgorin circle theorem** (row form, Lemma `l:circle`): every real eigenvalue `μ` of a
real square matrix `A` lies within $\sum_{k \ne j} |A_{jk}|$ of some diagonal entry $A_{jj}$. -/
theorem gershgorin_circle {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) :
    ∃ j : Fin m, |μ - A j j| ≤ ∑ k ∈ Finset.univ.erase j, |A j k| := by
  obtain ⟨j, hj⟩ := eigenvalue_mem_ball hμ
  exact ⟨j, by simpa [Metric.mem_closedBall, Real.dist_eq, Real.norm_eq_abs] using hj⟩

/-- **Gershgorin circle theorem** (column form, Lemma `l:circle`): every real eigenvalue `μ` of
a real square matrix `A` lies within $\sum_{i \ne j} |A_{ij}|$ of some diagonal entry $A_{jj}$. -/
theorem gershgorin_circle_col {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) :
    ∃ j : Fin m, |μ - A j j| ≤ ∑ i ∈ Finset.univ.erase j, |A i j| := by
  have heig : ∀ B : Matrix (Fin m) (Fin m) ℝ,
      Module.End.eigenspace (Matrix.toLin' B) μ =
        LinearMap.ker (Matrix.toLin' (B - μ • (1 : Matrix (Fin m) (Fin m) ℝ))) := fun B ↦ by
    ext v
    simp [LinearMap.mem_ker, Matrix.toLin'_apply, sub_eq_zero]
  have hker : LinearMap.ker (Matrix.toLin' (A - μ • (1 : Matrix (Fin m) (Fin m) ℝ))) ≠ ⊥ := by
    rw [← heig A]; exact hμ
  have hdet : (A - μ • (1 : Matrix (Fin m) (Fin m) ℝ)).det = 0 := by
    rw [← LinearMap.det_toLin']
    exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hker
  have hdetT : (Aᵀ - μ • (1 : Matrix (Fin m) (Fin m) ℝ)).det = 0 := by
    have hT : Aᵀ - μ • (1 : Matrix (Fin m) (Fin m) ℝ) =
        (A - μ • (1 : Matrix (Fin m) (Fin m) ℝ))ᵀ := by
      simp [Matrix.transpose_sub, Matrix.transpose_smul]
    rw [hT, Matrix.det_transpose, hdet]
  have hμT : Module.End.HasEigenvalue (Matrix.toLin' Aᵀ) μ := by
    change Module.End.eigenspace (Matrix.toLin' Aᵀ) μ ≠ ⊥
    rw [heig Aᵀ]
    exact LinearMap.det_eq_zero_iff_ker_ne_bot.mp (by rwa [LinearMap.det_toLin'])
  obtain ⟨j, hj⟩ := gershgorin_circle Aᵀ hμT
  exact ⟨j, by simpa [Matrix.transpose_apply] using hj⟩

private lemma hasEigenvalue_toLin'_of_isHermitian {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (i : Fin m) :
    Module.End.HasEigenvalue (Matrix.toLin' A) (hA.eigenvalues i) := by
  let v : Fin m → ℝ := (hA.eigenvectorBasis i).ofLp
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h1 : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.norm_eq_one i
    rw [(WithLp.ofLp_eq_zero 2).mp hv0, norm_zero] at h1
    norm_num at h1
  have hmem : v ∈ Module.End.eigenspace (Matrix.toLin' A) (hA.eigenvalues i) := by
    rw [Module.End.mem_eigenspace_iff]
    simpa [Matrix.toLin'_apply, v] using hA.mulVec_eigenvectorBasis i
  exact Module.End.hasEigenvalue_of_hasEigenvector ⟨hmem, hv_ne⟩

/-- The L2 operator norm of a real symmetric matrix is bounded by its maximum absolute row sum,
as a consequence of Gershgorin's circle theorem. -/
theorem symm_opNorm_le_rowSum {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian)
    {M : ℝ} (hM : 0 ≤ M) (hrow : ∀ j : Fin m, ∑ k : Fin m, |A j k| ≤ M) :
    ‖A‖ ≤ M := by
  rw [hA.l2_opNorm_eq_norm_eigenvalues, pi_norm_le_iff_of_nonneg hM]
  intro i
  rw [Real.norm_eq_abs]
  obtain ⟨j, hj⟩ := gershgorin_circle A (hasEigenvalue_toLin'_of_isHermitian hA i)
  calc |hA.eigenvalues i|
      = |(hA.eigenvalues i - A j j) + A j j| := by ring_nf
    _ ≤ |hA.eigenvalues i - A j j| + |A j j| := abs_add_le _ _
    _ ≤ (∑ k ∈ Finset.univ.erase j, |A j k|) + |A j j| := by gcongr
    _ = ∑ k : Fin m, |A j k| := Finset.sum_erase_add _ (fun k ↦ |A j k|) (Finset.mem_univ j)
    _ ≤ M := hrow j

/-- Quadratic form bound via the L2 operator norm: $|v^\top A v| \le \|A\| \, v^\top v$. -/
theorem abs_dotProduct_mulVec_le_opNorm {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) :
    |v ⬝ᵥ (A *ᵥ v)| ≤ ‖A‖ * (v ⬝ᵥ v) := by
  let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 v
  have hinner : v ⬝ᵥ (A *ᵥ v) = ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫_ℝ := by
    simpa [x] using (Matrix.inner_toEuclideanCLM A x x).symm
  have hnorm_sq : ‖x‖ * ‖x‖ = v ⬝ᵥ v := by
    rw [← sq, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [x, dotProduct]
  rw [hinner]
  calc |⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫_ℝ|
      ≤ ‖x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖x‖) := by
        gcongr; exact (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm x
    _ = ‖A‖ * (‖x‖ * ‖x‖) := by rw [Matrix.l2_opNorm_toEuclideanCLM]; ring
    _ = ‖A‖ * (v ⬝ᵥ v) := by rw [hnorm_sq]

/-- Quadratic form bound for a real symmetric matrix by its maximum absolute row sum. -/
theorem symm_abs_dotProduct_mulVec_le_rowSum {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) {M : ℝ} (hM : 0 ≤ M)
    (hrow : ∀ j : Fin m, ∑ k : Fin m, |A j k| ≤ M) (v : Fin m → ℝ) :
    |v ⬝ᵥ (A *ᵥ v)| ≤ M * (v ⬝ᵥ v) :=
  (abs_dotProduct_mulVec_le_opNorm A v).trans
    (mul_le_mul_of_nonneg_right (symm_opNorm_le_rowSum hA hM hrow)
      (by simpa using dotProduct_self_star_nonneg v))

end GershgorinAndOpNorm

section LoewnerAndTrace

private lemma diag_mul_mul_diag_apply {m : ℕ} (d : Fin m → ℝ) (B : Matrix (Fin m) (Fin m) ℝ)
    (j k : Fin m) :
    (Matrix.diagonal d * B * Matrix.diagonal d) j k = d j * B j k * d k := by
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

private lemma one_add_scaled_diag_eq {m : ℕ} {lam : ℕ → ℝ} (hlam : ∀ j, 0 ≤ lam j) (σ c : ℝ) :
    let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun j : Fin m ↦ Real.sqrt (lam j.1)
    1 + σ⁻¹ ^ 2 • (D * (c • (1 : Matrix (Fin m) (Fin m) ℝ)) * D) =
      Matrix.diagonal fun j : Fin m ↦ 1 + σ⁻¹ ^ 2 * c * lam j.1 := by
  intro D
  ext j k
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, diag_mul_mul_diag_apply]
  by_cases hjk : j = k
  · subst hjk
    simp only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one,
      Matrix.diagonal_apply_eq]
    have hsq : Real.sqrt (lam j.1) * c * Real.sqrt (lam j.1) = c * lam j.1 := by
      calc Real.sqrt (lam j.1) * c * Real.sqrt (lam j.1)
          = c * (Real.sqrt (lam j.1) * Real.sqrt (lam j.1)) := by ring
        _ = c * lam j.1 := by rw [Real.mul_self_sqrt (hlam j.1)]
    rw [hsq]; ring
  · simp [hjk]

private lemma inv_diagonal_of_pos {m : ℕ} {d : Fin m → ℝ} (hd : ∀ j, 0 < d j) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal fun j ↦ (d j)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext j
  exact mul_inv_cancel₀ (hd j).ne'

/-- Antitonicity of matrix inversion on positive definite real matrices in the Loewner order:
if $0 < A \le B$, then $B^{-1} \le A^{-1}$. -/
theorem inv_le_inv_of_posDef {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) :
    B⁻¹ ≤ A⁻¹ := by
  have hAAinv : A * A⁻¹ = 1 := A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have hAinvA : A⁻¹ * A = 1 := A.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have h1 : (fromBlocks A 1 1 A⁻¹).PosSemidef := by
    have hfac : fromBlocks A 1 1 A⁻¹ = fromRows A 1 * A⁻¹ * (fromRows A 1)ᴴ := by
      rw [fromRows_mul, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul_fromCols]
      simp [(isHermitian_iff_isSymm.mp hA.isHermitian).eq, hAAinv, hAinvA]
    rw [hfac]
    exact hA.inv.posSemidef.mul_mul_conjTranspose_same _
  have h2 : (fromBlocks (B - A) 0 0 (0 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef := by
    have hfac : fromBlocks (B - A) 0 0 (0 : Matrix (Fin m) (Fin m) ℝ) =
        fromRows 1 0 * (B - A) * (fromRows 1 (0 : Matrix (Fin m) (Fin m) ℝ))ᴴ := by
      rw [fromRows_mul, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul_fromCols]
      simp
    rw [hfac]
    exact (Matrix.le_iff.mp hAB).mul_mul_conjTranspose_same _
  have hM : (fromBlocks B 1 (1 : Matrix (Fin m) (Fin m) ℝ)ᴴ A⁻¹).PosSemidef := by
    have hsum : fromBlocks B 1 (1 : Matrix (Fin m) (Fin m) ℝ)ᴴ A⁻¹ =
        fromBlocks A 1 1 A⁻¹ + fromBlocks (B - A) 0 0 0 := by
      ext (i | i) (j | j) <;> simp
    rw [hsum]; exact h1.add h2
  have hB_inv_mul : B⁻¹ * B * B⁻¹ = B⁻¹ := by
    rw [B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hB.det_pos.ne'), Matrix.one_mul]
  simpa [Matrix.le_iff] using hM.schur_complement₁₁ hB.inv.isHermitian hB_inv_mul

/-- Monotonicity of matrix trace with respect to the Loewner order. -/
theorem trace_le_trace_of_le {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ} (hAB : A ≤ B) :
    A.trace ≤ B.trace := by
  have hnn : 0 ≤ (B - A).trace := (Matrix.le_iff.mp hAB).trace_nonneg
  rw [Matrix.trace_sub] at hnn; linarith

/-- If a positive semidefinite real matrix satisfies $A \le c I$ with $0 \le c$, then its L2
operator norm satisfies $\|A\| \le c$. -/
theorem opNorm_le_of_posSemidef_le_smul_one {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) (hle : A ≤ c • (1 : Matrix (Fin m) (Fin m) ℝ)) :
    ‖A‖ ≤ c := by
  rw [hA.isHermitian.l2_opNorm_eq_norm_eigenvalues, pi_norm_le_iff_of_nonneg hc]
  intro i
  rw [Real.norm_of_nonneg (hA.eigenvalues_nonneg i)]
  let v : Fin m → ℝ := (hA.isHermitian.eigenvectorBasis i).ofLp
  have hv_norm : v ⬝ᵥ v = 1 := by
    have h1 : ‖hA.isHermitian.eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [hA.isHermitian.eigenvectorBasis.norm_eq_one i, one_pow]
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct] at h1
    simpa [v, dotProduct] using h1
  have hquad : 0 ≤ v ⬝ᵥ ((c • (1 : Matrix (Fin m) (Fin m) ℝ) - A) *ᵥ v) := by
    simpa using (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    hA.isHermitian.mulVec_eigenvectorBasis i, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    hv_norm, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hquad
  linarith

/-- Diagonal inverse lower bound (Cauchy--Schwarz / Vivarelli lemma): for any real positive
definite matrix $A$, $(A_{jj})^{-1} \le (A^{-1})_{jj}$. -/
theorem posDef_inv_diag_ge_inv {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) (j : Fin m) :
    (A j j)⁻¹ ≤ A⁻¹ j j := by
  let e : Fin m → ℝ := Pi.single j 1
  have hAjj_pos : 0 < A j j := hA.diag_pos
  let c : ℝ := (A j j)⁻¹
  let v : Fin m → ℝ := A⁻¹ *ᵥ e - c • e
  have hAAinv : A * A⁻¹ = 1 := A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have hAinvA : A⁻¹ * A = 1 := A.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have hAinv_sym : A⁻¹ᵀ = A⁻¹ := (isHermitian_iff_isSymm.mp hA.inv.isHermitian).eq
  have hAv : A *ᵥ v = e - c • (A *ᵥ e) := by
    simp only [v, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hAAinv,
      Matrix.one_mulVec]
  have hnn : 0 ≤ v ⬝ᵥ (A *ᵥ v) := by simpa using hA.posSemidef.dotProduct_mulVec_nonneg v
  have ht1 : (A⁻¹ *ᵥ e) ⬝ᵥ e = A⁻¹ j j := by simp [e, Matrix.mulVec_single]
  have ht2 : (A⁻¹ *ᵥ e) ⬝ᵥ (A *ᵥ e) = 1 := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAinv_sym,
      Matrix.mulVec_mulVec, hAinvA, Matrix.one_mulVec]
    simp [e]
  have ht3 : e ⬝ᵥ e = 1 := by simp [e]
  have ht4 : e ⬝ᵥ (A *ᵥ e) = A j j := by simp [e, Matrix.mulVec_single]
  have hexp : v ⬝ᵥ (A *ᵥ v) = A⁻¹ j j - c := by
    rw [hAv]
    simp only [v, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, ht1, ht2, ht3, ht4]
    have hcA : c * A j j = 1 := inv_mul_cancel₀ hAjj_pos.ne'
    nlinarith
  linarith

/-- Unconditional trace upper bound $\mathrm{tr}(C_m) \le \sum_{j < m} \lambda_j$. -/
theorem trace_varCovMatrix_le_sum_lam {X : Type*} {lam : ℕ → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    (σ : ℝ) (φ : ℕ → X → ℝ) {n : ℕ} (m : ℕ) (x : Fin n → X) :
    (varCovMatrix lam σ φ m x).trace ≤ ∑ j ∈ Finset.range m, lam j := by
  let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun j : Fin m ↦ Real.sqrt (lam j.1)
  let Φ := designMatrix φ m x
  let A : Matrix (Fin m) (Fin m) ℝ := 1 + σ⁻¹ ^ 2 • (D * (Φᵀ * Φ) * D)
  have hD : Dᴴ = D := Matrix.diagonal_conjTranspose _
  have hA : A.PosDef := posDef_one_add_scaled_gram lam σ φ m x
  have h1leA : (1 : Matrix (Fin m) (Fin m) ℝ) ≤ A := by
    rw [Matrix.le_iff]
    have hDGD : (D * (Φᵀ * Φ) * D).PosSemidef := by
      have hmul := (Matrix.posSemidef_conjTranspose_mul_self Φ).mul_mul_conjTranspose_same D
      rwa [hD] at hmul
    simpa [A] using hDGD.smul (sq_nonneg σ⁻¹)
  have hAinv_le : A⁻¹ ≤ 1 := by
    simpa [inv_one] using inv_le_inv_of_posDef Matrix.PosDef.one hA h1leA
  have hCle : varCovMatrix lam σ φ m x ≤ D * D := by
    rw [varCovMatrix_def, Matrix.le_iff]
    have hsub : D * D - D * A⁻¹ * D = D * (1 - A⁻¹) * Dᴴ := by
      rw [hD, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    rw [hsub]
    exact (Matrix.le_iff.mp hAinv_le).mul_mul_conjTranspose_same D
  have hDD : D * D = Matrix.diagonal fun j : Fin m ↦ lam j.1 := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext j; exact Real.mul_self_sqrt (hlam j.1)
  calc (varCovMatrix lam σ φ m x).trace
      ≤ (D * D).trace := trace_le_trace_of_le hCle
    _ = ∑ j : Fin m, lam j.1 := by rw [hDD, Matrix.trace_diagonal]
    _ = ∑ j ∈ Finset.range m, lam j := Fin.sum_univ_eq_sum_range lam m

/-- Unconditional trace upper bound scaled by the shrinkage weights $\nu_j$, valid for
$n$-dependent antitone eigenvalue sequences:
$\mathrm{tr}(C_m) \le (\sigma^2 + n \lambda_0) \cdot n^{-1} \sum_{j < m} \nu_j$. -/
theorem trace_varCovMatrix_le_scaled_sum_nu {X : Type*} {lam : ℕ → ℝ}
    (hlam_anti : Antitone lam) (hlam_nn : ∀ j, 0 ≤ lam j) {σ : ℝ} (hσ : 0 < σ)
    (φ : ℕ → X → ℝ) {n : ℕ} (hn : 0 < n) (m : ℕ) (x : Fin n → X) :
    (varCovMatrix lam σ φ m x).trace ≤
      (σ ^ 2 + (n : ℝ) * lam 0) * ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range m, nuWeight lam σ n j) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine (trace_varCovMatrix_le_sum_lam hlam_nn σ φ m x).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hdenom_pos : 0 < σ ^ 2 + (n : ℝ) * lam j :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hσ) (mul_nonneg hn_pos.le (hlam_nn j))
  have hden_le : σ ^ 2 + (n : ℝ) * lam j ≤ σ ^ 2 + (n : ℝ) * lam 0 := by
    nlinarith [hlam_anti (Nat.zero_le j)]
  have hnu_eq : lam j = (σ ^ 2 + (n : ℝ) * lam j) * ((n : ℝ)⁻¹ * nuWeight lam σ n j) := by
    rw [nuWeight_def, ← mul_div_assoc, inv_mul_cancel_left₀ hn_pos.ne',
      mul_div_cancel₀ _ hdenom_pos.ne']
  rw [hnu_eq]
  exact mul_le_mul_of_nonneg_right hden_le
    (mul_nonneg (inv_nonneg.mpr hn_pos.le) (nuWeight_nonneg hlam_nn σ n j))

/-- First Vivarelli lower bound (eq. (12) of Vivarelli 1999, proof of Theorem `t:radius`):
$\sum_{j < m} \frac{\sigma^2 \lambda_j}{\sigma^2 + \lambda_j \sum_{i=1}^n \varphi_j(x_i)^2}
\le \mathrm{tr}(C_m)$. -/
theorem trace_varCovMatrix_ge_vivarelli_sum {X : Type*} {lam : ℕ → ℝ}
    (hlam : ∀ j, 0 ≤ lam j) {σ : ℝ} (hσ : 0 < σ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) :
    ∑ j : Fin m, (σ ^ 2 * lam j.1) / (σ ^ 2 + lam j.1 * ∑ i : Fin n, (φ j.1 (x i)) ^ 2) ≤
      (varCovMatrix lam σ φ m x).trace := by
  let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun j : Fin m ↦ Real.sqrt (lam j.1)
  let Φ := designMatrix φ m x
  let A : Matrix (Fin m) (Fin m) ℝ := 1 + σ⁻¹ ^ 2 • (D * (Φᵀ * Φ) * D)
  have hA : A.PosDef := posDef_one_add_scaled_gram lam σ φ m x
  rw [varCovMatrix_def, Matrix.trace]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hdiag : (D * A⁻¹ * D) j j = lam j.1 * A⁻¹ j j := by
    rw [diag_mul_mul_diag_apply]
    calc Real.sqrt (lam j.1) * A⁻¹ j j * Real.sqrt (lam j.1)
        = (Real.sqrt (lam j.1) * Real.sqrt (lam j.1)) * A⁻¹ j j := by ring
      _ = lam j.1 * A⁻¹ j j := by rw [Real.mul_self_sqrt (hlam j.1)]
  have hAjj : A j j = 1 + σ⁻¹ ^ 2 * (lam j.1 * ∑ i : Fin n, (φ j.1 (x i)) ^ 2) := by
    dsimp only [A]
    rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
      diag_mul_mul_diag_apply]
    have hGjj : (Φᵀ * Φ) j j = ∑ i : Fin n, (φ j.1 (x i)) ^ 2 := by
      simp only [Φ, Matrix.mul_apply, Matrix.transpose_apply, designMatrix_apply, sq]
    rw [hGjj]
    congr 2
    calc Real.sqrt (lam j.1) * (∑ i : Fin n, (φ j.1 (x i)) ^ 2) * Real.sqrt (lam j.1)
        = (Real.sqrt (lam j.1) * Real.sqrt (lam j.1)) * ∑ i : Fin n, (φ j.1 (x i)) ^ 2 := by ring
      _ = lam j.1 * ∑ i : Fin n, (φ j.1 (x i)) ^ 2 := by rw [Real.mul_self_sqrt (hlam j.1)]
  have hdenom_pos : 0 < σ ^ 2 + lam j.1 * ∑ i : Fin n, (φ j.1 (x i)) ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hσ)
      (mul_nonneg (hlam j.1) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hlhs_eq : (σ ^ 2 * lam j.1) / (σ ^ 2 + lam j.1 * ∑ i : Fin n, (φ j.1 (x i)) ^ 2) =
      lam j.1 * (A j j)⁻¹ := by
    rw [hAjj]
    have hAjj_pos : 0 < 1 + σ⁻¹ ^ 2 * (lam j.1 * ∑ i : Fin n, (φ j.1 (x i)) ^ 2) := by
      have : 0 ≤ σ⁻¹ ^ 2 * (lam j.1 * ∑ i : Fin n, (φ j.1 (x i)) ^ 2) :=
        mul_nonneg (sq_nonneg _)
          (mul_nonneg (hlam j.1) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      linarith
    field_simp [hσ.ne', hdenom_pos.ne', hAjj_pos.ne']
  rw [Matrix.diag_apply, hdiag, hlhs_eq]
  exact mul_le_mul_of_nonneg_left (posDef_inv_diag_ge_inv hA j) (hlam j.1)

/-- **Vivarelli trace lower bound** (proof of Theorem `t:radius`): under the uniform eigenfunction
bound $|\varphi_j(x)| \le C_\varphi$,
$\frac{\sigma^2}{\max(1, C_\varphi^2)} \cdot \frac{1}{n} \sum_{j < m} \nu_j
\le \mathrm{tr}(C_m)$. -/
theorem trace_varCovMatrix_ge_vivarelli {X : Type*} {lam : ℕ → ℝ}
    (hlam : ∀ j, 0 ≤ lam j) {σ : ℝ} (hσ : 0 < σ) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ) {n : ℕ} (hn : 0 < n) (m : ℕ) (x : Fin n → X) :
    (σ ^ 2 / max 1 (Cφ ^ 2)) * ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range m, nuWeight lam σ n j) ≤
      (varCovMatrix lam σ φ m x).trace := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM_ge : 1 ≤ max 1 (Cφ ^ 2) := le_max_left 1 (Cφ ^ 2)
  have hM_pos : 0 < max 1 (Cφ ^ 2) := lt_of_lt_of_le zero_lt_one hM_ge
  refine le_trans ?_ (trace_varCovMatrix_ge_vivarelli_sum hlam hσ φ m x)
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ nuWeight lam σ n j) m, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hphi_sum : ∑ i : Fin n, (φ j.1 (x i)) ^ 2 ≤ (n : ℝ) * max 1 (Cφ ^ 2) := by
    calc ∑ i : Fin n, (φ j.1 (x i)) ^ 2
        ≤ ∑ _ : Fin n, max 1 (Cφ ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hbi : |φ j.1 (x i)| ≤ Cφ := hφ_bdd j.1 (x i)
          have hsq : (φ j.1 (x i)) ^ 2 ≤ Cφ ^ 2 := by
            rw [← sq_abs, sq, sq]
            exact mul_le_mul hbi hbi (abs_nonneg _) (le_trans (abs_nonneg _) hbi)
          exact hsq.trans (le_max_right 1 (Cφ ^ 2))
      _ = (n : ℝ) * max 1 (Cφ ^ 2) := by simp
  have hden_pos : 0 < σ ^ 2 + lam j.1 * ∑ i : Fin n, (φ j.1 (x i)) ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hσ)
      (mul_nonneg (hlam j.1) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hnu_den_pos : 0 < σ ^ 2 + (n : ℝ) * lam j.1 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hσ) (mul_nonneg hn_pos.le (hlam j.1))
  have hden_le : σ ^ 2 + lam j.1 * ∑ i : Fin n, (φ j.1 (x i)) ^ 2 ≤
      max 1 (Cφ ^ 2) * (σ ^ 2 + (n : ℝ) * lam j.1) := by
    have h1 : σ ^ 2 ≤ max 1 (Cφ ^ 2) * σ ^ 2 := le_mul_of_one_le_left (sq_nonneg σ) hM_ge
    have h2 : lam j.1 * ∑ i : Fin n, (φ j.1 (x i)) ^ 2 ≤
        lam j.1 * ((n : ℝ) * max 1 (Cφ ^ 2)) :=
      mul_le_mul_of_nonneg_left hphi_sum (hlam j.1)
    linarith
  have hlhs_eq : (σ ^ 2 / max 1 (Cφ ^ 2)) * ((n : ℝ)⁻¹ * nuWeight lam σ n j.1) =
      (σ ^ 2 * lam j.1) / (max 1 (Cφ ^ 2) * (σ ^ 2 + (n : ℝ) * lam j.1)) := by
    rw [nuWeight_def]; field_simp [hn_pos.ne', hM_pos.ne', hnu_den_pos.ne']
  rw [hlhs_eq]
  exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg σ) (hlam j.1)) hden_pos hden_le

/-- Trace bound for the product of a matrix with bounded quadratic form and a positive
semidefinite matrix: if $|v^\top M v| \le L \, v^\top v$ for all $v$ and $Z \ge 0$, then
$|\mathrm{tr}(M Z)| \le L \mathrm{tr}(Z)$. -/
theorem abs_trace_mul_posSemidef_le_of_quad {m : ℕ} {M Z : Matrix (Fin m) (Fin m) ℝ}
    (hZ : Z.PosSemidef) {L : ℝ}
    (hM : ∀ v : Fin m → ℝ, |v ⬝ᵥ (M *ᵥ v)| ≤ L * (v ⬝ᵥ v)) :
    |(M * Z).trace| ≤ L * Z.trace := by
  let U : Matrix (Fin m) (Fin m) ℝ := hZ.isHermitian.eigenvectorUnitary
  let d : Fin m → ℝ := hZ.isHermitian.eigenvalues
  have hU_mul : star U * U = 1 := Unitary.star_mul_self_of_mem hZ.isHermitian.eigenvectorUnitary.2
  have hZ_spec : Z = U * Matrix.diagonal d * star U := by
    simpa [U, d, Unitary.conjStarAlgAut_apply] using hZ.isHermitian.spectral_theorem
  have htr_MZ : (M * Z).trace = ∑ i : Fin m, (star U * M * U) i i * d i := by
    calc (M * Z).trace
        = ((M * U * Matrix.diagonal d) * star U).trace := by
            rw [hZ_spec]; simp only [Matrix.mul_assoc]
      _ = (star U * (M * U * Matrix.diagonal d)).trace := Matrix.trace_mul_comm _ _
      _ = ((star U * M * U) * Matrix.diagonal d).trace := by simp only [Matrix.mul_assoc]
      _ = ∑ i : Fin m, (star U * M * U) i i * d i := by simp [Matrix.trace, Matrix.mul_diagonal]
  have htr_Z : Z.trace = ∑ i : Fin m, d i := by
    calc Z.trace
        = (star U * (U * Matrix.diagonal d)).trace := by rw [hZ_spec, Matrix.trace_mul_comm]
      _ = ∑ i : Fin m, d i := by
            rw [← Matrix.mul_assoc, hU_mul, Matrix.one_mul, Matrix.trace_diagonal]
  have hdiag_le : ∀ i : Fin m, |(star U * M * U) i i| ≤ L := fun i ↦ by
    let v : Fin m → ℝ := U.col i
    have hv_norm : v ⬝ᵥ v = 1 := by
      have h1 : (star U * U) i i = 1 := by rw [hU_mul]; simp
      simpa [v, Matrix.mul_apply, Matrix.star_apply, Matrix.col_apply, dotProduct] using h1
    have hquad : (star U * M * U) i i = v ⬝ᵥ (M *ᵥ v) := by
      simp only [v, Matrix.mul_apply, Matrix.star_apply, Matrix.col_apply, Matrix.mulVec,
        dotProduct, star_trivial, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    rw [hquad]; simpa [hv_norm] using hM v
  rw [htr_MZ, htr_Z, Finset.mul_sum]
  calc |∑ i : Fin m, (star U * M * U) i i * d i|
      ≤ ∑ i : Fin m, |(star U * M * U) i i * d i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin m, |(star U * M * U) i i| * d i := Finset.sum_congr rfl fun i _ ↦ by
        rw [abs_mul, abs_of_nonneg (hZ.eigenvalues_nonneg i)]
    _ ≤ ∑ i : Fin m, L * d i :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (hdiag_le i) (hZ.eigenvalues_nonneg i)

/-- Trace bound via the L2 operator norm: for any square matrix $M$ and positive semidefinite $Z$,
$|\mathrm{tr}(M Z)| \le \|M\| \mathrm{tr}(Z)$. -/
theorem abs_trace_mul_posSemidef_le {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    {Z : Matrix (Fin m) (Fin m) ℝ} (hZ : Z.PosSemidef) :
    |(M * Z).trace| ≤ ‖M‖ * Z.trace :=
  abs_trace_mul_posSemidef_le_of_quad hZ (abs_dotProduct_mulVec_le_opNorm M)

/-- Submultiplicative trace bound: for square matrices $A, B$ and positive semidefinite $Z$,
$|\mathrm{tr}(A B Z)| \le \|A\| \|B\| \mathrm{tr}(Z)$. -/
theorem abs_trace_mul_mul_posSemidef_le {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    {Z : Matrix (Fin m) (Fin m) ℝ} (hZ : Z.PosSemidef) :
    |(A * B * Z).trace| ≤ ‖A‖ * ‖B‖ * Z.trace :=
  (abs_trace_mul_posSemidef_le (A * B) hZ).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul A B) hZ.trace_nonneg)

end LoewnerAndTrace

section PerturbationAndGoodEvent

private lemma sqrt_mul_n_log_eq {n : ℕ} (hn : 0 < n) (C : ℝ) :
    Real.sqrt (C * (n : ℝ) * Real.log n) = (n : ℝ) * Real.sqrt (C * Real.log n / n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  symm
  calc (n : ℝ) * Real.sqrt (C * Real.log n / n)
      = Real.sqrt ((n : ℝ) ^ 2) * Real.sqrt (C * Real.log n / n) := by rw [Real.sqrt_sq hn_pos.le]
    _ = Real.sqrt ((n : ℝ) ^ 2 * (C * Real.log n / n)) := (Real.sqrt_mul (sq_nonneg _) _).symm
    _ = Real.sqrt (C * (n : ℝ) * Real.log n) := by congr 1; field_simp [hn_pos.ne']

/-- Empirical Gram error matrix
$\bigl(\frac{1}{n} \sum_{i=1}^n \varphi_j(x_i)\varphi_k(x_i) - \delta_{jk}\bigr)_{0 \le j, k < m}$
appearing in eq. `e:Omega` and the definition of $\Omega_m$. -/
noncomputable def gramErr {X : Type*} (φ : ℕ → X → ℝ) {n : ℕ} (m : ℕ) (x : Fin n → X) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j k ↦
    (n : ℝ)⁻¹ * (∑ i : Fin n, φ j.1 (x i) * φ k.1 (x i)) - if j = k then 1 else 0

/-- Entrywise formula for `gramErr`. -/
@[simp]
lemma gramErr_apply {X : Type*} (φ : ℕ → X → ℝ) {n : ℕ} (m : ℕ) (x : Fin n → X)
    (j k : Fin m) :
    gramErr φ m x j k =
      (n : ℝ)⁻¹ * (∑ i : Fin n, φ j.1 (x i) * φ k.1 (x i)) - if j = k then 1 else 0 := by rfl

/-- Row-wise bad event $\Omega_{j,m}$ (eq. `e:Omega`) where some entry in row `j` of the
empirical Gram error exceeds $\sqrt{C \log n / n}$. -/
def gramBadEventRow {X : Type*} (φ : ℕ → X → ℝ) (m n : ℕ) (C : ℝ) (j : Fin m) :
    Set (Fin n → X) :=
  {x | ∃ k : Fin m, C * Real.log n / n < (gramErr φ m x j k) ^ 2}

/-- Definitional unfolding lemma for `gramBadEventRow`. -/
lemma gramBadEventRow_def {X : Type*} (φ : ℕ → X → ℝ) (m n : ℕ) (C : ℝ) (j : Fin m) :
    gramBadEventRow φ m n C j =
      {x | ∃ k : Fin m, C * Real.log n / n < (gramErr φ m x j k) ^ 2} := by rfl

/-- Global bad event $\Omega_m = \bigcup_{j < m} \Omega_{j,m}$ where some entry of the empirical
Gram error exceeds $\sqrt{C \log n / n}$. -/
def gramBadEvent {X : Type*} (φ : ℕ → X → ℝ) (m n : ℕ) (C : ℝ) : Set (Fin n → X) :=
  {x | ∃ j k : Fin m, C * Real.log n / n < (gramErr φ m x j k) ^ 2}

/-- Definitional unfolding lemma for `gramBadEvent`. -/
lemma gramBadEvent_def {X : Type*} (φ : ℕ → X → ℝ) (m n : ℕ) (C : ℝ) :
    gramBadEvent φ m n C =
      {x | ∃ j k : Fin m, C * Real.log n / n < (gramErr φ m x j k) ^ 2} := by rfl

/-- The row bad event $\Omega_{j,m}$ is measurable whenever every $\varphi_l$ is measurable. -/
theorem measurableSet_gramBadEventRow {X : Type*} [MeasurableSpace X] {φ : ℕ → X → ℝ}
    (hφ_meas : ∀ j, Measurable (φ j)) (m n : ℕ) (C : ℝ) (j : Fin m) :
    MeasurableSet (gramBadEventRow φ m n C j) := by
  have heq : gramBadEventRow φ m n C j =
      ⋃ k : Fin m, {x : Fin n → X | C * Real.log n / n < (gramErr φ m x j k) ^ 2} := by
    ext x; simp [gramBadEventRow_def]
  rw [heq]
  refine MeasurableSet.iUnion fun k ↦ measurableSet_lt measurable_const ?_
  have hsum : Measurable (fun x : Fin n → X ↦ ∑ i : Fin n, φ j.1 (x i) * φ k.1 (x i)) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      ((hφ_meas j.1).comp (measurable_pi_apply i)).mul
        ((hφ_meas k.1).comp (measurable_pi_apply i))
  exact ((hsum.const_mul (n : ℝ)⁻¹).sub_const _).pow_const 2

/-- The global bad event $\Omega_m$ is measurable whenever every $\varphi_l$ is measurable. -/
theorem measurableSet_gramBadEvent {X : Type*} [MeasurableSpace X] {φ : ℕ → X → ℝ}
    (hφ_meas : ∀ j, Measurable (φ j)) (m n : ℕ) (C : ℝ) :
    MeasurableSet (gramBadEvent φ m n C) := by
  have heq : gramBadEvent φ m n C = ⋃ j : Fin m, gramBadEventRow φ m n C j := by
    ext x; simp [gramBadEvent_def, gramBadEventRow_def]
  rw [heq]
  exact MeasurableSet.iUnion fun j ↦ measurableSet_gramBadEventRow hφ_meas m n C j

/-- Perturbation identity (lines 595--600 of `variationalUQ.tex`), valid for all nonnegative
$\lambda_j \ge 0$: letting $B_0 = \mathrm{diag}((\sigma^2 / n) \nu_j)$,
$C_m - B_0 = C_m (\sigma^{-2} (n I - \Phi^\top \Phi)) B_0$. -/
theorem varCovMatrix_sub_diag_eq {X : Type*} {lam : ℕ → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    {σ : ℝ} (hσ : 0 < σ) (φ : ℕ → X → ℝ) {n : ℕ} (hn : 0 < n) (m : ℕ) (x : Fin n → X) :
    let B₀ : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.diagonal fun j : Fin m ↦ (σ ^ 2 / (n : ℝ)) * nuWeight lam σ n j.1
    let Φ := designMatrix φ m x
    varCovMatrix lam σ φ m x - B₀ =
      varCovMatrix lam σ φ m x * (σ⁻¹ ^ 2 • ((n : ℝ) • 1 - Φᵀ * Φ)) * B₀ := by
  intro B₀ Φ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun j : Fin m ↦ Real.sqrt (lam j.1)
  let A₁ : Matrix (Fin m) (Fin m) ℝ := 1 + σ⁻¹ ^ 2 • (D * (Φᵀ * Φ) * D)
  let A₂ : Matrix (Fin m) (Fin m) ℝ := 1 + σ⁻¹ ^ 2 • (D * ((n : ℝ) • 1) * D)
  have hA₁ : A₁.PosDef := posDef_one_add_scaled_gram lam σ φ m x
  have hA₂_diag : A₂ = Matrix.diagonal fun j : Fin m ↦ 1 + σ⁻¹ ^ 2 * (n : ℝ) * lam j.1 :=
    one_add_scaled_diag_eq hlam σ (n : ℝ)
  have hA₂_pos : ∀ j : Fin m, 0 < 1 + σ⁻¹ ^ 2 * (n : ℝ) * lam j.1 := fun j ↦ by
    have : 0 ≤ σ⁻¹ ^ 2 * (n : ℝ) * lam j.1 :=
      mul_nonneg (mul_nonneg (sq_nonneg _) hn_pos.le) (hlam j.1)
    linarith
  have hA₂_inv : A₂⁻¹ = Matrix.diagonal fun j : Fin m ↦ (1 + σ⁻¹ ^ 2 * (n : ℝ) * lam j.1)⁻¹ := by
    rw [hA₂_diag]; exact inv_diagonal_of_pos hA₂_pos
  have hB₀_eq : B₀ = D * A₂⁻¹ * D := by
    rw [hA₂_inv]
    simp only [B₀, D, Matrix.diagonal_mul_diagonal]
    congr 1; ext j
    have hden_pos : 0 < σ ^ 2 + (n : ℝ) * lam j.1 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos hσ) (mul_nonneg hn_pos.le (hlam j.1))
    rw [nuWeight_def]
    calc (σ ^ 2 / (n : ℝ)) * ((n : ℝ) * lam j.1 / (σ ^ 2 + (n : ℝ) * lam j.1))
        = lam j.1 * (1 + σ⁻¹ ^ 2 * (n : ℝ) * lam j.1)⁻¹ := by
            field_simp [hn_pos.ne', hσ.ne', hden_pos.ne', (hA₂_pos j).ne']
      _ = (Real.sqrt (lam j.1) * Real.sqrt (lam j.1)) *
            (1 + σ⁻¹ ^ 2 * (n : ℝ) * lam j.1)⁻¹ := by rw [Real.mul_self_sqrt (hlam j.1)]
      _ = Real.sqrt (lam j.1) * (1 + σ⁻¹ ^ 2 * (n : ℝ) * lam j.1)⁻¹ * Real.sqrt (lam j.1) := by
            ring
  have hA₁_unit : IsUnit A₁.det := isUnit_iff_ne_zero.mpr hA₁.det_pos.ne'
  have hA₂_mul : A₂ * A₂⁻¹ = 1 := by
    rw [hA₂_inv, hA₂_diag, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext j; exact mul_inv_cancel₀ (hA₂_pos j).ne'
  have hres : A₁⁻¹ - A₂⁻¹ = A₁⁻¹ * (A₂ - A₁) * A₂⁻¹ := by
    symm
    calc A₁⁻¹ * (A₂ - A₁) * A₂⁻¹
        = A₁⁻¹ * (A₂ * A₂⁻¹) - (A₁⁻¹ * A₁) * A₂⁻¹ := by
            rw [Matrix.mul_sub, Matrix.sub_mul]; simp only [Matrix.mul_assoc]
      _ = A₁⁻¹ - A₂⁻¹ := by
            rw [hA₂_mul, Matrix.mul_one, Matrix.nonsing_inv_mul A₁ hA₁_unit, Matrix.one_mul]
  have hdiff : A₂ - A₁ = D * (σ⁻¹ ^ 2 • ((n : ℝ) • 1 - Φᵀ * Φ)) * D := by
    simp only [A₁, A₂, add_sub_add_left_eq_sub, ← smul_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul]
  calc varCovMatrix lam σ φ m x - B₀
      = D * (A₁⁻¹ - A₂⁻¹) * D := by rw [varCovMatrix_def, hB₀_eq, Matrix.mul_sub, Matrix.sub_mul]
    _ = (D * A₁⁻¹ * D) * (σ⁻¹ ^ 2 • ((n : ℝ) • 1 - Φᵀ * Φ)) * (D * A₂⁻¹ * D) := by
          rw [hres, hdiff]; simp only [Matrix.mul_assoc]
    _ = varCovMatrix lam σ φ m x * (σ⁻¹ ^ 2 • ((n : ℝ) • 1 - Φᵀ * Φ)) * B₀ := by
          rw [← varCovMatrix_def, ← hB₀_eq]

/-- On the good event $\Omega_m^c$, Gershgorin's circle theorem yields
$\|n I - \Phi^\top \Phi\| \le m \sqrt{C n \log n}$. -/
theorem opNorm_n_sub_gram_le_of_not_mem_gramBadEvent {X : Type*} (φ : ℕ → X → ℝ)
    {n : ℕ} (hn : 0 < n) (m : ℕ) {C : ℝ} {x : Fin n → X}
    (hx : x ∉ gramBadEvent φ m n C) :
    ‖(n : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) -
      (designMatrix φ m x)ᵀ * designMatrix φ m x‖ ≤
      (m : ℝ) * Real.sqrt (C * (n : ℝ) * Real.log n) := by
  set Φ := designMatrix φ m x
  set Δ : Matrix (Fin m) (Fin m) ℝ := (n : ℝ) • 1 - Φᵀ * Φ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hΔ_herm : Δ.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext j k
    simp [Δ, Matrix.transpose_apply, Matrix.one_apply, Matrix.mul_apply, mul_comm, eq_comm]
  have hΔ_entry : ∀ j k : Fin m, |Δ j k| ≤ Real.sqrt (C * (n : ℝ) * Real.log n) := fun j k ↦ by
    have hsq : (gramErr φ m x j k) ^ 2 ≤ C * Real.log (n : ℝ) / (n : ℝ) := by
      by_contra hlt; exact hx ⟨j, k, not_le.mp hlt⟩
    have hΔjk : Δ j k = -(n : ℝ) * gramErr φ m x j k := by
      simp only [Δ, Φ, gramErr_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply, designMatrix_apply]
      split_ifs <;> field_simp [hn_pos.ne'] <;> ring
    have habs : |gramErr φ m x j k| ≤ Real.sqrt (C * Real.log (n : ℝ) / (n : ℝ)) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
    rw [hΔjk, abs_mul, abs_neg, abs_of_pos hn_pos, sqrt_mul_n_log_eq hn C]
    exact mul_le_mul_of_nonneg_left habs hn_pos.le
  refine symm_opNorm_le_rowSum hΔ_herm (mul_nonneg (Nat.cast_nonneg m) (Real.sqrt_nonneg _))
    fun j ↦ ?_
  calc ∑ k : Fin m, |Δ j k|
      ≤ ∑ _ : Fin m, Real.sqrt (C * (n : ℝ) * Real.log (n : ℝ)) :=
        Finset.sum_le_sum fun k _ ↦ hΔ_entry j k
    _ = (m : ℝ) * Real.sqrt (C * (n : ℝ) * Real.log (n : ℝ)) := by simp

/-- On the good event $\Omega_m^c$, whenever $m \sqrt{C \log n / n} \le 1 / 2$, the Gram matrix
satisfies $\frac{n}{2} I \le \Phi^\top \Phi$ in the Loewner order. -/
theorem half_n_smul_one_le_gram_of_not_mem_gramBadEvent {X : Type*} (φ : ℕ → X → ℝ)
    {n : ℕ} (hn : 0 < n) (m : ℕ) {C : ℝ} {x : Fin n → X}
    (hx : x ∉ gramBadEvent φ m n C)
    (hm_small : (m : ℝ) * Real.sqrt (C * Real.log n / n) ≤ 1 / 2) :
    ((n : ℝ) / 2) • (1 : Matrix (Fin m) (Fin m) ℝ) ≤
      (designMatrix φ m x)ᵀ * designMatrix φ m x := by
  set Φ := designMatrix φ m x
  set Δ : Matrix (Fin m) (Fin m) ℝ := (n : ℝ) • 1 - Φᵀ * Φ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnorm : ‖Δ‖ ≤ (n : ℝ) / 2 := by
    have h1 := opNorm_n_sub_gram_le_of_not_mem_gramBadEvent φ hn m hx
    rw [sqrt_mul_n_log_eq hn C] at h1
    nlinarith
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    ext j k
    simp [Matrix.transpose_apply, Matrix.one_apply, Matrix.mul_apply, mul_comm, eq_comm]
  · have hv : 0 ≤ v ⬝ᵥ v := by simpa using dotProduct_self_star_nonneg v
    have hquad := (le_abs_self (v ⬝ᵥ (Δ *ᵥ v))).trans (abs_dotProduct_mulVec_le_opNorm Δ v)
    have hΔv : v ⬝ᵥ (Δ *ᵥ v) = (n : ℝ) * (v ⬝ᵥ v) - v ⬝ᵥ ((Φᵀ * Φ) *ᵥ v) := by
      simp [Δ, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
    have hlhs : star v ⬝ᵥ ((Φᵀ * Φ - ((n : ℝ) / 2) • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ v) =
        v ⬝ᵥ ((Φᵀ * Φ) *ᵥ v) - ((n : ℝ) / 2) * (v ⬝ᵥ v) := by
      simp [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
    rw [hlhs]; nlinarith

/-- On the good event $\Omega_m^c$, whenever $m \sqrt{C \log n / n} \le 1 / 2$,
$C_m \le \frac{2 \sigma^2}{n} I$ in the Loewner order (for all $\lambda_j \ge 0$). -/
theorem varCovMatrix_le_of_not_mem_gramBadEvent {X : Type*} {lam : ℕ → ℝ}
    (hlam : ∀ j, 0 ≤ lam j) {σ : ℝ} (hσ : 0 < σ) (φ : ℕ → X → ℝ)
    {n : ℕ} (hn : 0 < n) (m : ℕ) {C : ℝ} {x : Fin n → X}
    (hx : x ∉ gramBadEvent φ m n C)
    (hm_small : (m : ℝ) * Real.sqrt (C * Real.log n / n) ≤ 1 / 2) :
    varCovMatrix lam σ φ m x ≤ (2 * σ ^ 2 / (n : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun j : Fin m ↦ Real.sqrt (lam j.1)
  let Φ := designMatrix φ m x
  let A₁ : Matrix (Fin m) (Fin m) ℝ := 1 + σ⁻¹ ^ 2 • (D * (Φᵀ * Φ) * D)
  let A₂ : Matrix (Fin m) (Fin m) ℝ := 1 + σ⁻¹ ^ 2 • (D * (((n : ℝ) / 2) • 1) * D)
  have hD : Dᴴ = D := Matrix.diagonal_conjTranspose _
  have hG_ge := half_n_smul_one_le_gram_of_not_mem_gramBadEvent φ hn m hx hm_small
  have hA₂_le_A₁ : A₂ ≤ A₁ := by
    rw [Matrix.le_iff]
    have hsub : A₁ - A₂ = σ⁻¹ ^ 2 • (D * (Φᵀ * Φ - ((n : ℝ) / 2) • 1) * Dᴴ) := by
      rw [hD]; simp only [A₁, A₂, add_sub_add_left_eq_sub, ← smul_sub, Matrix.mul_sub,
        Matrix.sub_mul]
    rw [hsub]
    exact ((Matrix.le_iff.mp hG_ge).mul_mul_conjTranspose_same D).smul (sq_nonneg _)
  have hA₂_diag : A₂ = Matrix.diagonal fun j : Fin m ↦
      1 + σ⁻¹ ^ 2 * ((n : ℝ) / 2) * lam j.1 :=
    one_add_scaled_diag_eq hlam σ ((n : ℝ) / 2)
  have hA₂_pos : ∀ j : Fin m, 0 < 1 + σ⁻¹ ^ 2 * ((n : ℝ) / 2) * lam j.1 := fun j ↦ by
    have : 0 ≤ σ⁻¹ ^ 2 * ((n : ℝ) / 2) * lam j.1 :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (hlam j.1)
    linarith
  have hA₂_inv : A₂⁻¹ = Matrix.diagonal fun j : Fin m ↦
      (1 + σ⁻¹ ^ 2 * ((n : ℝ) / 2) * lam j.1)⁻¹ := by
    rw [hA₂_diag]; exact inv_diagonal_of_pos hA₂_pos
  have hA₁inv_le : A₁⁻¹ ≤ A₂⁻¹ :=
    inv_le_inv_of_posDef (hA₂_diag ▸ Matrix.PosDef.diagonal hA₂_pos)
      (posDef_one_add_scaled_gram lam σ φ m x) hA₂_le_A₁
  have hC_le_D : varCovMatrix lam σ φ m x ≤ D * A₂⁻¹ * D := by
    rw [varCovMatrix_def, Matrix.le_iff]
    have hsub : D * A₂⁻¹ * D - D * A₁⁻¹ * D = D * (A₂⁻¹ - A₁⁻¹) * Dᴴ := by
      rw [hD, Matrix.mul_sub, Matrix.sub_mul]
    rw [hsub]
    exact (Matrix.le_iff.mp hA₁inv_le).mul_mul_conjTranspose_same D
  refine hC_le_D.trans ?_
  rw [hA₂_inv, Matrix.le_iff]
  have hdiag : (2 * σ ^ 2 / (n : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ) -
      D * Matrix.diagonal (fun j : Fin m ↦ (1 + σ⁻¹ ^ 2 * ((n : ℝ) / 2) * lam j.1)⁻¹) * D =
      Matrix.diagonal fun j : Fin m ↦
        2 * σ ^ 2 / (n : ℝ) - lam j.1 * (1 + σ⁻¹ ^ 2 * ((n : ℝ) / 2) * lam j.1)⁻¹ := by
    ext j k
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, diag_mul_mul_diag_apply]
    by_cases hjk : j = k
    · subst hjk
      simp only [Matrix.one_apply_eq, mul_one, Matrix.diagonal_apply_eq]
      congr 1
      calc Real.sqrt (lam j.1) * (1 + σ⁻¹ ^ 2 * ((n : ℝ) / 2) * lam j.1)⁻¹ *
              Real.sqrt (lam j.1)
          = (Real.sqrt (lam j.1) * Real.sqrt (lam j.1)) *
              (1 + σ⁻¹ ^ 2 * ((n : ℝ) / 2) * lam j.1)⁻¹ := by ring
        _ = lam j.1 * (1 + σ⁻¹ ^ 2 * ((n : ℝ) / 2) * lam j.1)⁻¹ := by
              rw [Real.mul_self_sqrt (hlam j.1)]
    · simp [hjk]
  rw [hdiag]
  refine Matrix.PosSemidef.diagonal fun j ↦ ?_
  change 0 ≤ 2 * σ ^ 2 / (n : ℝ) - lam j.1 * (1 + σ⁻¹ ^ 2 * ((n : ℝ) / 2) * lam j.1)⁻¹
  have hpos := hA₂_pos j
  rw [sub_nonneg, ← div_eq_mul_inv, div_le_div_iff₀ hpos hn_pos]
  have hident : 2 * σ ^ 2 * (1 + σ⁻¹ ^ 2 * ((n : ℝ) / 2) * lam j.1) =
      2 * σ ^ 2 + lam j.1 * (n : ℝ) := by
    field_simp [hσ.ne']
  linarith [sq_nonneg σ]

/-- On the good event $\Omega_m^c$, whenever $m \sqrt{C \log n / n} \le 1 / 2$,
$\|C_m\| \le \frac{2 \sigma^2}{n}$. -/
theorem opNorm_varCovMatrix_le_of_not_mem_gramBadEvent {X : Type*} {lam : ℕ → ℝ}
    (hlam : ∀ j, 0 ≤ lam j) {σ : ℝ} (hσ : 0 < σ) (φ : ℕ → X → ℝ)
    {n : ℕ} (hn : 0 < n) (m : ℕ) {C : ℝ} {x : Fin n → X}
    (hx : x ∉ gramBadEvent φ m n C)
    (hm_small : (m : ℝ) * Real.sqrt (C * Real.log n / n) ≤ 1 / 2) :
    ‖varCovMatrix lam σ φ m x‖ ≤ 2 * σ ^ 2 / (n : ℝ) :=
  opNorm_le_of_posSemidef_le_smul_one (posSemidef_varCovMatrix lam σ φ m x) (by positivity)
    (varCovMatrix_le_of_not_mem_gramBadEvent hlam hσ φ hn m hx hm_small)

/-- **Deterministic trace bound on $\Omega_m^c$** (eq. `e:trbd`): whenever
$x \notin \Omega_m$ and $m \sqrt{C \log n / n} \le 1 / 2$,
$\mathrm{tr}(C_m) \le 2 (\sigma^2 / n) \sum_{j < m} \nu_j$. -/
theorem trace_varCovMatrix_le_of_not_mem_gramBadEvent {X : Type*} {lam : ℕ → ℝ}
    (hlam : ∀ j, 0 ≤ lam j) {σ : ℝ} (hσ : 0 < σ) (φ : ℕ → X → ℝ)
    {n : ℕ} (hn : 0 < n) (m : ℕ) {C : ℝ} {x : Fin n → X}
    (hx : x ∉ gramBadEvent φ m n C)
    (hm_small : (m : ℝ) * Real.sqrt (C * Real.log n / n) ≤ 1 / 2) :
    (varCovMatrix lam σ φ m x).trace ≤
      2 * (σ ^ 2 / (n : ℝ)) * ∑ j ∈ Finset.range m, nuWeight lam σ n j := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let B₀ : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.diagonal fun j : Fin m ↦ (σ ^ 2 / (n : ℝ)) * nuWeight lam σ n j.1
  let Δ : Matrix (Fin m) (Fin m) ℝ := (n : ℝ) • 1 - (designMatrix φ m x)ᵀ * designMatrix φ m x
  have hB₀_psd : B₀.PosSemidef := Matrix.PosSemidef.diagonal fun j ↦
    mul_nonneg (div_nonneg (sq_nonneg σ) hn_pos.le) (nuWeight_nonneg hlam σ n j.1)
  have hB₀_tr : B₀.trace = (σ ^ 2 / (n : ℝ)) * ∑ j ∈ Finset.range m, nuWeight lam σ n j := by
    rw [Matrix.trace_diagonal, ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun j ↦ nuWeight lam σ n j) m]
  have hnorm_C := opNorm_varCovMatrix_le_of_not_mem_gramBadEvent hlam hσ φ hn m hx hm_small
  have hnorm_Δ : ‖Δ‖ ≤ (n : ℝ) / 2 := by
    have h1 := opNorm_n_sub_gram_le_of_not_mem_gramBadEvent φ hn m hx
    rw [sqrt_mul_n_log_eq hn C] at h1
    nlinarith
  have htr_diff : |(varCovMatrix lam σ φ m x).trace - B₀.trace| ≤ B₀.trace := by
    rw [← Matrix.trace_sub, varCovMatrix_sub_diag_eq hlam hσ φ hn m x]
    calc |(varCovMatrix lam σ φ m x * (σ⁻¹ ^ 2 • Δ) * B₀).trace|
        ≤ ‖varCovMatrix lam σ φ m x‖ * ‖σ⁻¹ ^ 2 • Δ‖ * B₀.trace :=
          abs_trace_mul_mul_posSemidef_le _ _ hB₀_psd
      _ = ‖varCovMatrix lam σ φ m x‖ * (σ⁻¹ ^ 2 * ‖Δ‖) * B₀.trace := by
          rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      _ ≤ (2 * σ ^ 2 / (n : ℝ)) * (σ⁻¹ ^ 2 * ((n : ℝ) / 2)) * B₀.trace := by
          refine mul_le_mul_of_nonneg_right ?_ hB₀_psd.trace_nonneg
          refine mul_le_mul hnorm_C (mul_le_mul_of_nonneg_left hnorm_Δ (sq_nonneg _))
            (mul_nonneg (sq_nonneg _) (norm_nonneg _)) (by positivity)
      _ = B₀.trace := by
          have h1 : (2 * σ ^ 2 / (n : ℝ)) * (σ⁻¹ ^ 2 * ((n : ℝ) / 2)) = 1 := by
            field_simp [hσ.ne', hn_pos.ne']
          rw [h1, one_mul]
  have hle : (varCovMatrix lam σ φ m x).trace ≤ 2 * B₀.trace := by
    linarith [(le_abs_self ((varCovMatrix lam σ φ m x).trace - B₀.trace)).trans htr_diff]
  rw [hB₀_tr] at hle; linarith

end PerturbationAndGoodEvent

section HoeffdingConcentration

/-- Orthonormality of the pointwise eigenfunction representatives `φ` in $L^2(\mathcal{X}, \mu)$:
$\int \varphi_j(t)\varphi_k(t)\, d\mu(t) = \delta_{jk}$. -/
theorem integral_phi_mul_phi {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ}
    (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (j k : ℕ) :
    ∫ t, φ j t * φ k t ∂μ = if j = k then 1 else 0 := by
  have hcongr : (fun t ↦ φ j t * φ k t) =ᵐ[μ] fun t ↦ (b j : X → ℝ) t * (b k : X → ℝ) t := by
    filter_upwards [hφ_ae j, hφ_ae k] with t hj hk; rw [hj, hk]
  rw [integral_congr_ae hcongr]
  have hinner : ⟪b j, b k⟫_ℝ = ∫ t, (b j : X → ℝ) t * (b k : X → ℝ) t ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [mul_comm])
  rw [← hinner, orthonormal_iff_ite.mp b.orthonormal j k]

/-- **Hoeffding concentration bound** for a single entry of the empirical Gram error matrix:
$\mathrm{P}_0(|[\mathrm{gramErr}]_{jk}| \ge t) \le 2 \exp(-n t^2 / (2 C_\varphi^4))$. -/
theorem hoeffding_gramErr_entry {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hCφ : 0 < Cφ) (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {m n : ℕ} (hn : 0 < n) (j k : Fin m) {t : ℝ} (ht : 0 ≤ t) :
    (designMeasure μ n).real {x | t ≤ |gramErr φ m x j k|} ≤
      2 * Real.exp (-(n : ℝ) * t ^ 2 / (2 * Cφ ^ 4)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let g : X → ℝ := fun u ↦ φ j.1 u * φ k.1 u
  have hg_meas : Measurable g := (hφ_meas j.1).mul (hφ_meas k.1)
  have hg_bdd : ∀ u : X, g u ∈ Set.Icc (-(Cφ ^ 2)) (Cφ ^ 2) := fun u ↦ by
    refine abs_le.mp ?_
    rw [abs_mul, sq]
    exact mul_le_mul (hφ_bdd j.1 u) (hφ_bdd k.1 u) (abs_nonneg _) hCφ.le
  have hg_int : ∫ u, g u ∂μ = if j = k then 1 else 0 := by
    simpa [g, Fin.ext_iff] using integral_phi_mul_phi b hφ_ae j.1 k.1
  let c : ℝ≥0 := (‖Cφ ^ 2 - -(Cφ ^ 2)‖₊ / 2) ^ 2
  have hc_val : (c : ℝ) = Cφ ^ 4 := by
    have hnn : 0 ≤ Cφ ^ 2 - -(Cφ ^ 2) := by rw [sub_neg_eq_add]; positivity
    simp only [c, NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, NNReal.coe_ofNat,
      Real.norm_of_nonneg hnn]
    ring
  have hsubG_single : HasSubgaussianMGF (fun u ↦ g u - ∫ u', g u' ∂μ) c μ :=
    hasSubgaussianMGF_of_mem_Icc hg_meas.aemeasurable (ae_of_all _ hg_bdd)
  let Z : Fin n → (Fin n → X) → ℝ := fun i x ↦ g (x i) - ∫ u', g u' ∂μ
  have hZ_sum : ∀ x : Fin n → X, ∑ i : Fin n, Z i x = (n : ℝ) * gramErr φ m x j k := fun x ↦ by
    simp only [Z, g, hg_int, gramErr_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hZ_subG : ∀ i : Fin n, HasSubgaussianMGF (Z i) c (designMeasure μ n) := fun i ↦ by
    have hmp : (designMeasure μ n).map (fun x : Fin n → X ↦ x i) = μ := by
      rw [designMeasure_def]; exact (measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq
    have hcomp : Z i = (fun u ↦ g u - ∫ u', g u' ∂μ) ∘ (fun x : Fin n → X ↦ x i) := rfl
    rw [hcomp]
    refine HasSubgaussianMGF.of_map (measurable_pi_apply i).aemeasurable ?_
    rwa [hmp]
  have hZ_indep : iIndepFun Z (designMeasure μ n) := by
    rw [designMeasure_def]
    exact iIndepFun_pi (μ := fun _ : Fin n ↦ μ) (X := fun _ u ↦ g u - ∫ u', g u' ∂μ)
      fun _ ↦ (hg_meas.sub_const _).aemeasurable
  have hZ_neg_indep : iIndepFun (fun i x ↦ -(Z i x)) (designMeasure μ n) := by
    rw [designMeasure_def]
    exact iIndepFun_pi (μ := fun _ : Fin n ↦ μ) (X := fun _ u ↦ -(g u - ∫ u', g u' ∂μ))
      fun _ ↦ ((hg_meas.sub_const _).neg).aemeasurable
  have hexp_eq : -((n : ℝ) * t) ^ 2 / (2 * (∑ _ : Fin n, c : ℝ≥0)) =
      -(n : ℝ) * t ^ 2 / (2 * Cφ ^ 4) := by
    have hsum_c : ((∑ _ : Fin n, c : ℝ≥0) : ℝ) = (n : ℝ) * Cφ ^ 4 := by simp [hc_val]
    rw [hsum_c]; field_simp [hn_pos.ne', hCφ.ne']
  have hpos_tail : (designMeasure μ n).real {x | (n : ℝ) * t ≤ ∑ i : Fin n, Z i x} ≤
      Real.exp (-(n : ℝ) * t ^ 2 / (2 * Cφ ^ 4)) := by
    rw [← hexp_eq]
    exact HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZ_indep
      (fun i _ ↦ hZ_subG i) (mul_nonneg hn_pos.le ht)
  have hneg_tail : (designMeasure μ n).real {x | (n : ℝ) * t ≤ ∑ i : Fin n, -(Z i x)} ≤
      Real.exp (-(n : ℝ) * t ^ 2 / (2 * Cφ ^ 4)) := by
    rw [← hexp_eq]
    exact HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZ_neg_indep
      (fun i _ ↦ (hZ_subG i).neg) (mul_nonneg hn_pos.le ht)
  have hset : {x : Fin n → X | t ≤ |gramErr φ m x j k|} =
      {x | (n : ℝ) * t ≤ ∑ i : Fin n, Z i x} ∪
        {x | (n : ℝ) * t ≤ ∑ i : Fin n, -(Z i x)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.sum_neg_distrib, hZ_sum]
    constructor
    · intro hle
      have hmul : (n : ℝ) * t ≤ |(n : ℝ) * gramErr φ m x j k| := by
        rw [abs_mul, abs_of_pos hn_pos]; exact mul_le_mul_of_nonneg_left hle hn_pos.le
      exact le_abs.mp hmul
    · intro hor
      have hmul : (n : ℝ) * t ≤ |(n : ℝ) * gramErr φ m x j k| := le_abs.mpr hor
      rw [abs_mul, abs_of_pos hn_pos] at hmul
      exact le_of_mul_le_mul_left hmul hn_pos
  rw [hset]
  calc (designMeasure μ n).real
        ({x | (n : ℝ) * t ≤ ∑ i : Fin n, Z i x} ∪
          {x | (n : ℝ) * t ≤ ∑ i : Fin n, -(Z i x)})
      ≤ (designMeasure μ n).real {x | (n : ℝ) * t ≤ ∑ i : Fin n, Z i x} +
          (designMeasure μ n).real {x | (n : ℝ) * t ≤ ∑ i : Fin n, -(Z i x)} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-(n : ℝ) * t ^ 2 / (2 * Cφ ^ 4)) +
          Real.exp (-(n : ℝ) * t ^ 2 / (2 * Cφ ^ 4)) := add_le_add hpos_tail hneg_tail
    _ = 2 * Real.exp (-(n : ℝ) * t ^ 2 / (2 * Cφ ^ 4)) := by ring

/-- Union-bound probability estimate for the row bad event $\Omega_{j,m}$ (eq. `e:Omega`):
$\mathrm{P}_0(\Omega_{j,m}) \le 2 m n^{-C / (2 C_\varphi^4)}$. -/
theorem designMeasure_gramBadEventRow_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hCφ : 0 < Cφ) (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    (m : ℕ) {n : ℕ} (hn : 1 ≤ n) {C : ℝ} (hC : 0 ≤ C) (j : Fin m) :
    (designMeasure μ n).real (gramBadEventRow φ m n C j) ≤
      2 * (m : ℝ) * (n : ℝ) ^ (-(C / (2 * Cφ ^ 4))) := by
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  let t : ℝ := Real.sqrt (C * Real.log (n : ℝ) / (n : ℝ))
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have ht_sq : t ^ 2 = C * Real.log (n : ℝ) / (n : ℝ) :=
    Real.sq_sqrt (div_nonneg (mul_nonneg hC hlog_nn) hn_rpos.le)
  have hsub : gramBadEventRow φ m n C j ⊆
      ⋃ k ∈ (Finset.univ : Finset (Fin m)), {x | t ≤ |gramErr φ m x j k|} := by
    intro x ⟨k, hk⟩
    refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_univ k, ?_⟩
    change t ≤ |gramErr φ m x j k|
    have hsq : t ^ 2 < |gramErr φ m x j k| ^ 2 := by rw [ht_sq, sq_abs]; exact hk
    nlinarith [abs_nonneg (gramErr φ m x j k)]
  have hexp : Real.exp (-(n : ℝ) * t ^ 2 / (2 * Cφ ^ 4)) =
      (n : ℝ) ^ (-(C / (2 * Cφ ^ 4))) := by
    rw [ht_sq, Real.rpow_def_of_pos hn_rpos]
    congr 1; field_simp [hn_rpos.ne', hCφ.ne']
  calc (designMeasure μ n).real (gramBadEventRow φ m n C j)
      ≤ (designMeasure μ n).real
          (⋃ k ∈ (Finset.univ : Finset (Fin m)), {x | t ≤ |gramErr φ m x j k|}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin m)),
          (designMeasure μ n).real {x | t ≤ |gramErr φ m x j k|} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin m)),
          (2 * Real.exp (-(n : ℝ) * t ^ 2 / (2 * Cφ ^ 4))) :=
        Finset.sum_le_sum fun k _ ↦
          hoeffding_gramErr_entry b hCφ hφ_meas hφ_ae hφ_bdd hn_pos j k ht_nn
    _ = 2 * (m : ℝ) * (n : ℝ) ^ (-(C / (2 * Cφ ^ 4))) := by
        rw [hexp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Union-bound probability estimate for the global bad event $\Omega_m$:
$\mathrm{P}_0(\Omega_m) \le 2 m^2 n^{-C / (2 C_\varphi^4)}$. -/
theorem designMeasure_gramBadEvent_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hCφ : 0 < Cφ) (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    (m : ℕ) {n : ℕ} (hn : 1 ≤ n) {C : ℝ} (hC : 0 ≤ C) :
    (designMeasure μ n).real (gramBadEvent φ m n C) ≤
      2 * (m : ℝ) ^ 2 * (n : ℝ) ^ (-(C / (2 * Cφ ^ 4))) := by
  have heq : gramBadEvent φ m n C =
      ⋃ j ∈ (Finset.univ : Finset (Fin m)), gramBadEventRow φ m n C j := by
    ext x; simp [gramBadEvent_def, gramBadEventRow_def]
  rw [heq]
  calc (designMeasure μ n).real
        (⋃ j ∈ (Finset.univ : Finset (Fin m)), gramBadEventRow φ m n C j)
      ≤ ∑ j ∈ (Finset.univ : Finset (Fin m)),
          (designMeasure μ n).real (gramBadEventRow φ m n C j) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin m)),
          (2 * (m : ℝ) * (n : ℝ) ^ (-(C / (2 * Cφ ^ 4)))) :=
        Finset.sum_le_sum fun j _ ↦
          designMeasure_gramBadEventRow_le b hCφ hφ_meas hφ_ae hφ_bdd m hn hC j
    _ = 2 * (m : ℝ) ^ 2 * (n : ℝ) ^ (-(C / (2 * Cφ ^ 4))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end HoeffdingConcentration

section ExpectedTraceBound

private lemma measurable_matrix_det {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {f : Ω → Matrix (Fin m) (Fin m) ℝ} (hf : ∀ i j, Measurable fun ω ↦ f ω i j) :
    Measurable fun ω ↦ (f ω).det := by
  have heq : (fun ω ↦ (f ω).det) =
      fun ω ↦ ∑ σ : Equiv.Perm (Fin m),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin m, f ω (σ i) i := by
    ext ω; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun σ _ ↦
    (Finset.measurable_prod Finset.univ fun i _ ↦ hf (σ i) i).const_mul _

private lemma measurable_matrix_inv {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {f : Ω → Matrix (Fin m) (Fin m) ℝ} (hf : ∀ i j, Measurable fun ω ↦ f ω i j) :
    ∀ i j, Measurable fun ω ↦ (f ω)⁻¹ i j := fun i j ↦ by
  have hadj : Measurable fun ω ↦ (f ω).adjugate i j := by
    have heq : (fun ω ↦ (f ω).adjugate i j) =
        fun ω ↦ ((f ω).updateRow j (Pi.single i 1)).det := by
      ext ω; exact Matrix.adjugate_apply (f ω) i j
    rw [heq]
    refine measurable_matrix_det fun r c ↦ ?_
    by_cases hr : r = j
    · subst hr; simp [Matrix.updateRow_self]
    · simpa [Matrix.updateRow_ne hr] using hf r c
  have heq : (fun ω ↦ (f ω)⁻¹ i j) = fun ω ↦ ((f ω).det)⁻¹ * (f ω).adjugate i j := by
    ext ω; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [heq]
  exact (measurable_matrix_det hf).inv.mul hadj

/-- The variational posterior covariance matrix $x \mapsto C_m(x)$ is measurable whenever every
eigenfunction representative $\varphi_j$ is measurable. -/
theorem measurable_varCovMatrix {X : Type*} [MeasurableSpace X]
    (lam : ℕ → ℝ) (σ : ℝ) {φ : ℕ → X → ℝ} (hφ_meas : ∀ j, Measurable (φ j))
    (n m : ℕ) :
    Measurable (fun x : Fin n → X ↦ varCovMatrix lam σ φ m x) := by
  let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun j : Fin m ↦ Real.sqrt (lam j.1)
  let A : (Fin n → X) → Matrix (Fin m) (Fin m) ℝ := fun x ↦
    1 + σ⁻¹ ^ 2 • (D * ((designMatrix φ m x)ᵀ * designMatrix φ m x) * D)
  have hA_meas : ∀ j k : Fin m, Measurable fun x : Fin n → X ↦ A x j k := fun j k ↦ by
    have hgram : Measurable fun x : Fin n → X ↦
        ((designMatrix φ m x)ᵀ * designMatrix φ m x) j k := by
      have heq : (fun x : Fin n → X ↦ ((designMatrix φ m x)ᵀ * designMatrix φ m x) j k) =
          fun x ↦ ∑ i : Fin n, φ j.1 (x i) * φ k.1 (x i) := by
        ext x; simp [Matrix.mul_apply, Matrix.transpose_apply, designMatrix_apply]
      rw [heq]
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        ((hφ_meas j.1).comp (measurable_pi_apply i)).mul
          ((hφ_meas k.1).comp (measurable_pi_apply i))
    have heq : (fun x : Fin n → X ↦ A x j k) = fun x ↦
        (1 : Matrix (Fin m) (Fin m) ℝ) j k +
          σ⁻¹ ^ 2 * (Real.sqrt (lam j.1) *
            ((designMatrix φ m x)ᵀ * designMatrix φ m x) j k * Real.sqrt (lam k.1)) := by
      ext x
      dsimp only [A]
      rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, diag_mul_mul_diag_apply]
    rw [heq]
    exact (((hgram.const_mul _).mul_const _).const_mul _).const_add _
  have hAinv_meas := measurable_matrix_inv hA_meas
  refine measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun k ↦ ?_
  have heq : (fun x : Fin n → X ↦ varCovMatrix lam σ φ m x j k) =
      fun x ↦ Real.sqrt (lam j.1) * (A x)⁻¹ j k * Real.sqrt (lam k.1) := by
    ext x; rw [varCovMatrix_def, diag_mul_mul_diag_apply]
  rw [heq]
  exact ((hAinv_meas j k).const_mul _).mul_const _

/-- The posterior covariance trace $x \mapsto \mathrm{tr}(C_m(x))$ is integrable under the
design measure $\mu^{\otimes n}$. -/
theorem integrable_trace_varCovMatrix {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {lam : ℕ → ℝ} (hlam : ∀ j, 0 ≤ lam j) (σ : ℝ)
    {φ : ℕ → X → ℝ} (hφ_meas : ∀ j, Measurable (φ j)) (n m : ℕ) :
    Integrable (fun x : Fin n → X ↦ (varCovMatrix lam σ φ m x).trace) (designMeasure μ n) := by
  have hmeas : Measurable fun x : Fin n → X ↦ (varCovMatrix lam σ φ m x).trace :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_pi_apply j).comp
        ((measurable_pi_apply j).comp (measurable_varCovMatrix lam σ hφ_meas n m))
  refine Integrable.of_bound hmeas.aestronglyMeasurable (∑ j ∈ Finset.range m, lam j)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (posSemidef_varCovMatrix lam σ φ m x).trace_nonneg]
  exact trace_varCovMatrix_le_sum_lam hlam σ φ m x

/-- **Expected posterior trace bound** (eq. `e:learningcurve`, proof of Theorem `t:contraction`):
under $m_n^2 \log n / n \to 0$ and uniformly bounded antitone eigenvalues $\lambda_{n,j} \ge 0$,
$\mathrm{E}_0[\mathrm{tr}(C_{m_n})] \lesssim n^{-1} \sum_{j < m_n} \nu_{n,j}$. -/
theorem integral_trace_varCovMatrix_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hCφ : 0 < Cφ) (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {m : ℕ → ℕ} {lam : ℕ → ℕ → ℝ} (hlam_anti : ∀ n, Antitone (lam n))
    (hlam_nn : ∀ n j, 0 ≤ lam n j) (hlam_bdd : ∃ L, ∀ n, lam n 0 ≤ L)
    {σ : ℝ} (hσ : 0 < σ)
    (hm_tendsto : Filter.Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ 2 * Real.log n / n)
      Filter.atTop (𝓝 0)) :
    ∃ K > 0, ∀ᶠ n in Filter.atTop,
      ∫ x, (varCovMatrix (lam n) σ φ (m n) x).trace ∂(designMeasure μ n) ≤
        K * ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range (m n), nuWeight (lam n) σ n j) := by
  obtain ⟨L₀, hL₀⟩ := hlam_bdd
  let L : ℝ := max L₀ 0
  have hL_nn : 0 ≤ L := le_max_right L₀ 0
  have hL_ge : ∀ n, lam n 0 ≤ L := fun n ↦ (hL₀ n).trans (le_max_left L₀ 0)
  let C : ℝ := 4 * Cφ ^ 4
  have hC_pos : 0 < C := by positivity
  refine ⟨4 * σ ^ 2 + 2 * L, by positivity, ?_⟩
  have hev_small : ∀ᶠ n : ℕ in atTop,
      C * ((m n : ℝ) ^ 2 * Real.log n / n) ≤ 1 / 4 := by
    have hlim : Tendsto (fun n : ℕ ↦ C * ((m n : ℝ) ^ 2 * Real.log n / n)) atTop (𝓝 0) := by
      simpa using hm_tendsto.const_mul C
    exact (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun _ h ↦ h.le
  have hev_one : ∀ᶠ n : ℕ in atTop, (m n : ℝ) ^ 2 * Real.log n / n ≤ 1 :=
    (hm_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ h ↦ h.le
  filter_upwards [hev_small, hev_one, eventually_ge_atTop 3] with n hsmall hone hge3
  have hn_ge1 : 1 ≤ n := by omega
  have hn_pos : 0 < n := by omega
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_ge1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge1
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge3
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := by linarith
  let Ω : Set (Fin n → X) := gramBadEvent φ (m n) n C
  let S : ℝ := (n : ℝ)⁻¹ * ∑ j ∈ Finset.range (m n), nuWeight (lam n) σ n j
  have hS_nn : 0 ≤ S := mul_nonneg (inv_nonneg.mpr hn_rpos.le)
    (Finset.sum_nonneg fun j _ ↦ nuWeight_nonneg (hlam_nn n) σ n j)
  have hΩ_meas : MeasurableSet Ω := measurableSet_gramBadEvent hφ_meas (m n) n C
  have hint := integrable_trace_varCovMatrix (μ := μ) (hlam_nn n) σ hφ_meas n (m n)
  rw [← integral_add_compl hΩ_meas hint]
  have hm_small : (m n : ℝ) * Real.sqrt (C * Real.log (n : ℝ) / (n : ℝ)) ≤ 1 / 2 := by
    have hsq : ((m n : ℝ) * Real.sqrt (C * Real.log (n : ℝ) / (n : ℝ))) ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg hC_pos.le hlog_nn) hn_rpos.le)]
      have heq : (m n : ℝ) ^ 2 * (C * Real.log (n : ℝ) / (n : ℝ)) =
          C * ((m n : ℝ) ^ 2 * Real.log (n : ℝ) / (n : ℝ)) := by ring
      rw [heq]; linarith
    have hlhs_nn : 0 ≤ (m n : ℝ) * Real.sqrt (C * Real.log (n : ℝ) / (n : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  have hgood : ∫ x in Ωᶜ, (varCovMatrix (lam n) σ φ (m n) x).trace ∂(designMeasure μ n) ≤
      2 * σ ^ 2 * S := by
    have hmono : ∫ x in Ωᶜ, (varCovMatrix (lam n) σ φ (m n) x).trace ∂(designMeasure μ n) ≤
        ∫ _ in Ωᶜ, (2 * σ ^ 2 * S) ∂(designMeasure μ n) := by
      refine setIntegral_mono_on hint.integrableOn (integrableOn_const (hs := measure_ne_top _ _))
        hΩ_meas.compl fun x hx ↦ ?_
      have hbd := trace_varCovMatrix_le_of_not_mem_gramBadEvent (hlam_nn n) hσ φ hn_pos (m n)
        hx hm_small
      have hrhs : 2 * (σ ^ 2 / (n : ℝ)) * ∑ j ∈ Finset.range (m n), nuWeight (lam n) σ n j =
          2 * σ ^ 2 * S := by simp only [S]; ring
      rwa [hrhs] at hbd
    have hprob : (designMeasure μ n).real Ωᶜ ≤ 1 := by simp
    calc ∫ x in Ωᶜ, (varCovMatrix (lam n) σ φ (m n) x).trace ∂(designMeasure μ n)
        ≤ (designMeasure μ n).real Ωᶜ * (2 * σ ^ 2 * S) := by
          simpa [setIntegral_const, smul_eq_mul] using hmono
      _ ≤ 1 * (2 * σ ^ 2 * S) := mul_le_mul_of_nonneg_right hprob (by positivity)
      _ = 2 * σ ^ 2 * S := one_mul _
  have hbad : ∫ x in Ω, (varCovMatrix (lam n) σ φ (m n) x).trace ∂(designMeasure μ n) ≤
      2 * (σ ^ 2 + L) * S := by
    have hmono : ∫ x in Ω, (varCovMatrix (lam n) σ φ (m n) x).trace ∂(designMeasure μ n) ≤
        ∫ _ in Ω, ((σ ^ 2 + (n : ℝ) * L) * S) ∂(designMeasure μ n) := by
      refine setIntegral_mono_on hint.integrableOn (integrableOn_const (hs := measure_ne_top _ _))
        hΩ_meas fun x _ ↦ ?_
      have h1 := trace_varCovMatrix_le_scaled_sum_nu (hlam_anti n) (hlam_nn n) hσ φ hn_pos (m n) x
      have h2 : σ ^ 2 + (n : ℝ) * lam n 0 ≤ σ ^ 2 + (n : ℝ) * L := by nlinarith [hL_ge n]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hS_nn)
    have hPΩ : (designMeasure μ n).real Ω ≤ 2 * (m n : ℝ) ^ 2 * ((n : ℝ) ^ 2)⁻¹ := by
      have h1 := designMeasure_gramBadEvent_le b hCφ hφ_meas hφ_ae hφ_bdd (m n) hn_ge1 hC_pos.le
      have hexp : -(C / (2 * Cφ ^ 4)) = -2 := by simp [C]; field_simp [hCφ.ne']; ring
      have hrpow : (n : ℝ) ^ (-(C / (2 * Cφ ^ 4))) = ((n : ℝ) ^ 2)⁻¹ := by
        rw [hexp, Real.rpow_neg hn_rpos.le, Real.rpow_two]
      rwa [hrpow] at h1
    have hm_sq_le : (m n : ℝ) ^ 2 ≤ (n : ℝ) :=
      (le_mul_of_one_le_right (sq_nonneg _) hlog_ge1).trans ((div_le_one hn_rpos).mp hone)
    have hfac_le : (designMeasure μ n).real Ω * (σ ^ 2 + (n : ℝ) * L) ≤ 2 * (σ ^ 2 + L) := by
      have hlin : σ ^ 2 + (n : ℝ) * L ≤ (n : ℝ) * (σ ^ 2 + L) := by nlinarith [sq_nonneg σ]
      calc (designMeasure μ n).real Ω * (σ ^ 2 + (n : ℝ) * L)
          ≤ (2 * (m n : ℝ) ^ 2 * ((n : ℝ) ^ 2)⁻¹) * ((n : ℝ) * (σ ^ 2 + L)) :=
            mul_le_mul hPΩ hlin (by positivity) (by positivity)
        _ ≤ (2 * (n : ℝ) * ((n : ℝ) ^ 2)⁻¹) * ((n : ℝ) * (σ ^ 2 + L)) := by gcongr
        _ = 2 * (σ ^ 2 + L) := by field_simp [hn_rpos.ne']
    calc ∫ x in Ω, (varCovMatrix (lam n) σ φ (m n) x).trace ∂(designMeasure μ n)
        ≤ ((designMeasure μ n).real Ω * (σ ^ 2 + (n : ℝ) * L)) * S := by
          simpa [setIntegral_const, smul_eq_mul, mul_assoc] using hmono
      _ ≤ (2 * (σ ^ 2 + L)) * S := mul_le_mul_of_nonneg_right hfac_le hS_nn
  linarith

end ExpectedTraceBound

end Papers.arxiv_2212_11031
