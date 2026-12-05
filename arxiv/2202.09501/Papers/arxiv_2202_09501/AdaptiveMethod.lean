module
/- Source paper attribution (adapted work):
   Adapted from Bian Li, Yi-An Ma, J. Nathan Kutz, Xiu Yang (https://arxiv.org/abs/2202.09501);
   copyright (c) 2022 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   README.md. -/
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Papers.arxiv_2202_09501.CollocationGenerator

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Spectral Koopman Solutions, Conjugate-Pair Reality, and Adaptive Stepping

Formalization of the eigendecomposition solution formula, adaptive checkpoint stepping
(`Algorithm 1`), and real-valuedness theorems of the Adaptive Spectral Koopman (ASK) method
(`method.tex` §§3.2–3.6, `append.tex` Appendix B):
1. **Modal solution & matrix exponential equivalence**: truncated Koopman expansion
   `∑ j, c_j v_j(i₀) exp(λ_j t)` for scalar and vector observables (`askEval`, `askSingleEval`,
   `askVecEval`), initial-value recovery at `t = 0`, exact identification
   `askSingleEval V lam gΞ i₀ t = (NormedSpace.exp (t • K) *ᵥ gΞ) i₀` for any invertible
   eigenvector factorization `K_ℂ * V = V * diagonal lam`, and eigenbasis independence.
2. **Lemma 3.1**: for every real matrix `K : Matrix ι ι ℝ`,
   eigenpairs satisfy `K_ℂ *ᵥ v = λ • v → K_ℂ *ᵥ (star v) = (star λ) • (star v)`,
   characteristic polynomial roots and matrix spectrum points are closed under complex
   conjugation, and every spectral value pairs nonzero conjugated eigenvectors.
3. **Theorem 3.2**: proved both via the paper's conjugate-pair
   factorization (inverse-matrix row conjugation `V⁻¹ (σ j) i = star (V⁻¹ j i)`, mode
   conjugation `c (σ j) = star (c j)`, and the real cosine–sine formula
   `2 P e^{Ct} cos(Dt) - 2 Q e^{Ct} sin(Dt)`) and unconditionally for arbitrary diagonalizable
   real matrices via matrix exponential commutation.
4. **Adaptive checkpoint algorithm & `1D`/`2D`/`3D` local solvers**: canonical `1D`, `2D`, and
   `3D` local collocation solvers (`askStepEval1D`, `askStepEval2D`, `askStepEval3D`), exact
   equivalence with `askSingleEval`/`askVecEval`, Algorithm 1 state transition `askStep`/`askRun`,
   the `γ = 1` domain-update theorem, and concrete non-vacuity and sharpness witnesses (exact
   linear ODE, non-diagonalizable nilpotent `f = 1` counterexample, dynamic `3 × 3` adaptive loop
   with `decompCount > 1`, `4 × 4` conjugate-spectrum rotation matrix, and exact 2D planar
   rotation flow).

## Main declarations

* `Papers.arxiv_2202_09501.askEval`, `Papers.arxiv_2202_09501.askModeCoeff`,
  `Papers.arxiv_2202_09501.askSingleEval`,
  `Papers.arxiv_2202_09501.askModeMatrix`,
  `Papers.arxiv_2202_09501.askVecEval`: spectral modal formulas for scalar and vector
  observables.
* `Papers.arxiv_2202_09501.askSingleEval_eq_exp_mulVec`,
  `Papers.arxiv_2202_09501.askVecEval_eq_exp_mulVec`,
  `Papers.arxiv_2202_09501.askSingleEval_basis_independent`: matrix-exponential
  equivalence and eigenbasis independence.
* `Papers.arxiv_2202_09501.conj_eigenvector_of_real_matrix`,
  `Papers.arxiv_2202_09501.mem_spectrum_star_iff_mem_spectrum`,
  `Papers.arxiv_2202_09501.exists_conj_eigenpair_of_mem_spectrum`: Lemma 3.1 on complex
  conjugate eigenpairs of real matrices.
* `Papers.arxiv_2202_09501.conjugate_pair_mode_sum_eq_real`,
  `Papers.arxiv_2202_09501.askSingleEval_im_eq_zero_of_conjPair`,
  `Papers.arxiv_2202_09501.askSingleEval_im_eq_zero`,
  `Papers.arxiv_2202_09501.askVecEval_im_eq_zero`: Theorem 3.2 (conjugate-pair proof
  and unconditional diagonalizable realness).
* `Papers.arxiv_2202_09501.askStepEval1D`,
  `Papers.arxiv_2202_09501.askStepEval2D`,
  `Papers.arxiv_2202_09501.askStepEval3D`,
  `Papers.arxiv_2202_09501.askInitState`,
  `Papers.arxiv_2202_09501.askStep`, `Papers.arxiv_2202_09501.askRunSteps`,
  `Papers.arxiv_2202_09501.askRun`,
  `Papers.arxiv_2202_09501.gamma_one_acceptable_iff`: localized collocation solvers and
  Algorithm 1 adaptive stepping.

## Source correspondence

* `method.tex`:
  - Section 3.2: `askModeCoeff`, `askModeMatrix`, `askSingleEval_eq_exp_mulVec`.
  - Section 3.3: `askEval`, `askSingleEval`, `askVecEval`, `askStepEval1D`, `askStepEval2D`,
    `askStepEval3D`.
  - Section 3.4 & Section 3.6, Algorithm 1: `askInitState`, `askStep`, `askRunSteps`,
    `askRun`, `gamma_one_acceptable_iff`, `askStep_decompCount_succ_of_gamma_one`.
  - Section 3.5, Lemma 3.1: `conj_eigenvector_of_real_matrix`,
    `isRoot_charpoly_star_of_real`, `mem_spectrum_star_iff_mem_spectrum`,
    `exists_conj_eigenpair_of_mem_spectrum`.
  - Section 3.5, Theorem 3.2: `conjugate_pair_mode_sum_eq_real`,
    `inv_row_conj_of_conjCols`, `askModeCoeff_conj_pair`,
    `askSingleEval_im_eq_zero_of_conjPair`, `askSingleEval_im_eq_zero`,
    `askVecEval_im_eq_zero`.
* `append.tex` (Appendix B):
  `askAppB_cosineSq_singleEval_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2202_09501

open NumericalAnalysis.DiscontinuousGalerkin
open scoped ComplexConjugate Matrix

/-! ### 1. Modal Solution Formulas, Initial Conditions, and Matrix Exponential Equivalence -/

section ModalSolution

/-- Finite scalar Koopman modal sum `∑ j : ι, c j * V i₀ j * Complex.exp (lam j * t)` evaluated at
grid index `i₀` and time `t`. -/
noncomputable def askEval {ι : Type*} [Fintype ι] (V : Matrix ι ι ℂ) (lam : ι → ℂ)
    (c : ι → ℂ) (i₀ : ι) (t : ℝ) : ℂ :=
  ∑ j : ι, c j * V i₀ j * Complex.exp (lam j * (t : ℂ))

/-- Definitional expansion of `askEval`. -/
theorem askEval_def {ι : Type*} [Fintype ι] (V : Matrix ι ι ℂ) (lam : ι → ℂ)
    (c : ι → ℂ) (i₀ : ι) (t : ℝ) :
    askEval V lam c i₀ t = ∑ j : ι, c j * V i₀ j * Complex.exp (lam j * (t : ℂ)) := rfl

/-- At `t = 0`, `askEval` reduces to `(V *ᵥ c) i₀`. -/
@[simp, grind =]
theorem askEval_zero {ι : Type*} [Fintype ι] (V : Matrix ι ι ℂ) (lam : ι → ℂ)
    (c : ι → ℂ) (i₀ : ι) :
    askEval V lam c i₀ 0 = (V *ᵥ c) i₀ := by
  simp only [askEval_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Scalar Koopman modal coefficient vector `V⁻¹ *ᵥ (Complex.ofReal ∘ gΞ)` associated with
eigenvector matrix `V` and real nodal values `gΞ : ι → ℝ`. -/
noncomputable def askModeCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℂ) (gΞ : ι → ℝ) : ι → ℂ :=
  V⁻¹ *ᵥ (Complex.ofReal ∘ gΞ)

/-- Definitional expansion of `askModeCoeff`. -/
theorem askModeCoeff_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℂ) (gΞ : ι → ℝ) :
    askModeCoeff V gΞ = V⁻¹ *ᵥ (Complex.ofReal ∘ gΞ) := rfl

/-- When `V` is invertible (`IsUnit V.det`), `V *ᵥ askModeCoeff V gΞ` recovers the real
collocation values `Complex.ofReal ∘ gΞ`. -/
theorem mulVec_askModeCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℂ} (hV : IsUnit V.det) (gΞ : ι → ℝ) :
    V *ᵥ askModeCoeff V gΞ = Complex.ofReal ∘ gΞ := by
  rw [askModeCoeff_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V hV, Matrix.one_mulVec]

/-- Single-domain ASK evaluation at node `i₀` and time `t` from eigenvector matrix `V`,
eigenvalues `lam`, and observable collocation values `gΞ`. -/
noncomputable def askSingleEval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℂ) (lam : ι → ℂ) (gΞ : ι → ℝ) (i₀ : ι) (t : ℝ) : ℂ :=
  askEval V lam (askModeCoeff V gΞ) i₀ t

/-- Definitional expansion of `askSingleEval`. -/
theorem askSingleEval_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℂ) (lam : ι → ℂ) (gΞ : ι → ℝ) (i₀ : ι) (t : ℝ) :
    askSingleEval V lam gΞ i₀ t = askEval V lam (askModeCoeff V gΞ) i₀ t := rfl

/-- At `t = 0`, for invertible `V`, `askSingleEval` reproduces the collocation value `gΞ i₀`. -/
theorem askSingleEval_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℂ} (hV : IsUnit V.det) (lam : ι → ℂ) (gΞ : ι → ℝ) (i₀ : ι) :
    askSingleEval V lam gΞ i₀ 0 = (gΞ i₀ : ℂ) := by
  rw [askSingleEval_def, askEval_zero, mulVec_askModeCoeff hV, Function.comp_apply]

/-- Vector-valued Koopman modal coefficient matrix `V⁻¹ * GΞ.map Complex.ofReal` associated with
eigenvector matrix `V` and real nodal matrix `GΞ : Matrix ι (Fin d) ℝ`. -/
noncomputable def askModeMatrix {ι : Type*} {d : ℕ} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℂ) (GΞ : Matrix ι (Fin d) ℝ) : Matrix ι (Fin d) ℂ :=
  V⁻¹ * GΞ.map Complex.ofReal

/-- Definitional expansion of `askModeMatrix`. -/
theorem askModeMatrix_def {ι : Type*} {d : ℕ} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℂ) (GΞ : Matrix ι (Fin d) ℝ) :
    askModeMatrix V GΞ = V⁻¹ * GΞ.map Complex.ofReal := rfl

/-- Columns of `askModeMatrix` agree with `askModeCoeff`. -/
theorem askModeMatrix_col {ι : Type*} {d : ℕ} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℂ) (GΞ : Matrix ι (Fin d) ℝ) (j : ι) (l : Fin d) :
    askModeMatrix V GΞ j l = askModeCoeff V (fun i ↦ GΞ i l) j := by
  simp only [askModeMatrix_def, askModeCoeff_def, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.map_apply, Function.comp_apply]

/-- When `V` is invertible, `V * askModeMatrix V GΞ = GΞ.map Complex.ofReal`. -/
theorem mul_askModeMatrix {ι : Type*} {d : ℕ} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℂ} (hV : IsUnit V.det) (GΞ : Matrix ι (Fin d) ℝ) :
    V * askModeMatrix V GΞ = GΞ.map Complex.ofReal := by
  rw [askModeMatrix_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv V hV, Matrix.one_mul]

/-- Vector-valued spectral Koopman modal evaluation
`l ↦ ∑ j : ι, askModeMatrix V GΞ j l * V i₀ j * Complex.exp (lam j * t)` at index `i₀` and time
`t`. -/
noncomputable def askVecEval {ι : Type*} {d : ℕ} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℂ) (lam : ι → ℂ) (GΞ : Matrix ι (Fin d) ℝ) (i₀ : ι) (t : ℝ) : Fin d → ℂ :=
  fun l ↦ ∑ j : ι, askModeMatrix V GΞ j l * V i₀ j * Complex.exp (lam j * (t : ℂ))

/-- Definitional expansion of `askVecEval`. -/
theorem askVecEval_def {ι : Type*} {d : ℕ} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℂ) (lam : ι → ℂ) (GΞ : Matrix ι (Fin d) ℝ) (i₀ : ι) (t : ℝ) :
    askVecEval V lam GΞ i₀ t =
      fun l ↦ ∑ j : ι, askModeMatrix V GΞ j l * V i₀ j * Complex.exp (lam j * (t : ℂ)) := rfl

/-- Coordinatewise reduction of `askVecEval` to `askSingleEval`. -/
@[simp, grind =]
theorem askVecEval_apply {ι : Type*} {d : ℕ} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℂ) (lam : ι → ℂ) (GΞ : Matrix ι (Fin d) ℝ) (i₀ : ι) (t : ℝ) (l : Fin d) :
    askVecEval V lam GΞ i₀ t l = askSingleEval V lam (fun i ↦ GΞ i l) i₀ t := by
  simp only [askVecEval_def, askSingleEval_def, askEval_def, askModeMatrix_col]

/-- At `t = 0`, for invertible `V`, `askVecEval` reproduces the collocation row `GΞ i₀`. -/
theorem askVecEval_zero {ι : Type*} {d : ℕ} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℂ} (hV : IsUnit V.det) (lam : ι → ℂ) (GΞ : Matrix ι (Fin d) ℝ) (i₀ : ι)
    (l : Fin d) :
    askVecEval V lam GΞ i₀ 0 l = (GΞ i₀ l : ℂ) := by
  rw [askVecEval_apply, askSingleEval_zero hV]

private theorem norm_matrix_pow_entry_le {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [NormedRing R] (A : Matrix ι ι R) (n : ℕ) (i j : ι) :
    ‖(A ^ n) i j‖ ≤ ‖(1 : R)‖ * (∑ a : ι, ∑ b : ι, ‖A a b‖) ^ n := by
  let C : ℝ := ∑ a : ι, ∑ b : ι, ‖A a b‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  induction n generalizing i j with
  | zero =>
    rw [pow_zero, pow_zero, mul_one]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, norm_nonneg]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    calc
      ‖∑ k : ι, A i k * (A ^ n) k j‖
          ≤ ∑ k : ι, ‖A i k * (A ^ n) k j‖ := norm_sum_le _ _
      _ ≤ ∑ k : ι, ‖A i k‖ * ‖(A ^ n) k j‖ := Finset.sum_le_sum fun k _ ↦ norm_mul_le _ _
      _ ≤ ∑ k : ι, ‖A i k‖ * (‖(1 : R)‖ * C ^ n) :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (ih k j) (norm_nonneg _)
      _ = (∑ k : ι, ‖A i k‖) * (‖(1 : R)‖ * C ^ n) := by rw [← Finset.sum_mul]
      _ ≤ C * (‖(1 : R)‖ * C ^ n) := mul_le_mul_of_nonneg_right (Finset.single_le_sum
            (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ norm_nonneg _) (Finset.mem_univ i))
            (mul_nonneg (norm_nonneg _) (pow_nonneg hC n))
      _ = ‖(1 : R)‖ * C ^ (n + 1) := by rw [pow_succ']; ring

private theorem summable_matrix_exp_series {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [NormedRing R] [NormedAlgebra ℚ R] [CompleteSpace R] (A : Matrix ι ι R) :
    Summable (fun n : ℕ ↦ ((n.factorial : ℚ)⁻¹ : ℚ) • A ^ n) := by
  let C : ℝ := ∑ a : ι, ∑ b : ι, ‖A a b‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hreal : Summable (fun n : ℕ ↦ ‖(1 : R)‖ * ‖((n.factorial : ℚ)⁻¹ : ℚ) • C ^ n‖) :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℚ) C).mul_left ‖(1 : R)‖
  let toMat : (ι → ι → R) →+ Matrix ι ι R :=
    { toFun := Matrix.of, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hpi : Summable (fun n : ℕ ↦ fun i j ↦ (((n.factorial : ℚ)⁻¹ : ℚ) • A ^ n) i j) := by
    refine Pi.summable.mpr fun i ↦ Pi.summable.mpr fun j ↦ ?_
    refine Summable.of_norm_bounded hreal fun n ↦ ?_
    rw [Matrix.smul_apply]
    calc
      ‖((n.factorial : ℚ)⁻¹ : ℚ) • (A ^ n) i j‖
          ≤ ‖((n.factorial : ℚ)⁻¹ : ℚ)‖ * ‖(A ^ n) i j‖ := norm_smul_le _ _
      _ ≤ ‖((n.factorial : ℚ)⁻¹ : ℚ)‖ * (‖(1 : R)‖ * C ^ n) :=
            mul_le_mul_of_nonneg_left (norm_matrix_pow_entry_le A n i j) (norm_nonneg _)
      _ = ‖(1 : R)‖ * ‖((n.factorial : ℚ)⁻¹ : ℚ) • C ^ n‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hC n)]
            ring
  exact hpi.map toMat (continuous_matrixOf.mpr continuous_id)

private theorem hasSum_matrix_exp_series {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [NormedRing R] [NormedAlgebra ℚ R] [CompleteSpace R] (A : Matrix ι ι R) :
    HasSum (fun n : ℕ ↦ ((n.factorial : ℚ)⁻¹ : ℚ) • A ^ n) (NormedSpace.exp A) := by
  rw [NormedSpace.exp_eq_tsum_rat]
  exact (summable_matrix_exp_series A).hasSum

private theorem map_matrix_exp_ringHom {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R S : Type*} [NormedRing R] [NormedAlgebra ℚ R] [CompleteSpace R]
    [NormedRing S] [NormedAlgebra ℚ S] [CompleteSpace S]
    (f : R →+* S) (hf : Continuous f) (A : Matrix ι ι R) :
    (NormedSpace.exp A).map f = NormedSpace.exp (A.map f) := by
  have hsumA := hasSum_matrix_exp_series A
  have hmap : HasSum (fun n : ℕ ↦ f.mapMatrix (((n.factorial : ℚ)⁻¹ : ℚ) • A ^ n))
      ((NormedSpace.exp A).map f) :=
    hsumA.map f.mapMatrix (Continuous.matrix_map continuous_id hf)
  have hterm : ∀ n : ℕ,
      f.mapMatrix (((n.factorial : ℚ)⁻¹ : ℚ) • A ^ n) =
        ((n.factorial : ℚ)⁻¹ : ℚ) • (A.map f) ^ n := by
    intro n
    ext i j
    change f ((((n.factorial : ℚ)⁻¹ : ℚ) • A ^ n) i j) =
      (((n.factorial : ℚ)⁻¹ : ℚ) • (A.map f) ^ n) i j
    rw [Matrix.smul_apply, Matrix.smul_apply, Algebra.smul_def, Algebra.smul_def, map_mul]
    have hq : f (algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) =
        algebraMap ℚ S ((n.factorial : ℚ)⁻¹) :=
      RingHom.congr_fun (RingHom.ext_rat (f.comp (algebraMap ℚ R)) (algebraMap ℚ S)) _
    have hp : f ((A ^ n) i j) = ((A.map f) ^ n) i j := by
      change f.mapMatrix (A ^ n) i j = ((f.mapMatrix A) ^ n) i j
      rw [map_pow]
    rw [hq, hp]
  exact HasSum.unique (by simpa only [hterm] using hmap) (hasSum_matrix_exp_series (A.map f))

/-- Lifting the real matrix exponential `NormedSpace.exp (t • K)` to `ℂ` equals
`NormedSpace.exp ((t : ℂ) • K.map Complex.ofReal)`. -/
theorem map_ofReal_exp {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ℝ) (K : Matrix ι ι ℝ) :
    (NormedSpace.exp (t • K)).map Complex.ofReal =
      NormedSpace.exp ((t : ℂ) • K.map Complex.ofReal) := by
  have hmap := map_matrix_exp_ringHom Complex.ofRealHom Complex.continuous_ofReal (t • K)
  have hsmul : (t • K).map Complex.ofReal = (t : ℂ) • K.map Complex.ofReal := by
    ext i j
    simp [Complex.ofReal_mul]
  change (NormedSpace.exp (t • K)).map Complex.ofRealHom =
    NormedSpace.exp ((t : ℂ) • K.map Complex.ofReal)
  rw [hmap]
  exact congrArg NormedSpace.exp hsmul

/-- **Matrix exponential equivalence**: for every real matrix `K` and any invertible complex
eigenvector factorization `K.map Complex.ofReal * V = V * Matrix.diagonal lam`, the modal sum
`askSingleEval V lam gΞ i₀ t` equals the matrix-exponential action
`((NormedSpace.exp (t • K)) *ᵥ gΞ) i₀`. -/
theorem askSingleEval_eq_exp_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) {V : Matrix ι ι ℂ} {lam : ι → ℂ}
    (hdiag : K.map Complex.ofReal * V = V * Matrix.diagonal lam)
    (hV : IsUnit V.det) (gΞ : ι → ℝ) (i₀ : ι) (t : ℝ) :
    askSingleEval V lam gΞ i₀ t = (((NormedSpace.exp (t • K)) *ᵥ gΞ) i₀ : ℂ) := by
  have hV_unit : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).mpr hV
  have hK_conj : K.map Complex.ofReal = V * Matrix.diagonal lam * V⁻¹ := by
    rw [← hdiag, Matrix.mul_assoc, Matrix.mul_nonsing_inv V hV, Matrix.mul_one]
  have hdiag_smul : (t : ℂ) • Matrix.diagonal lam =
      Matrix.diagonal (fun j ↦ lam j * (t : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_comm]
    · simp [hij]
  have hscaled : (t : ℂ) • K.map Complex.ofReal =
      V * Matrix.diagonal (fun j ↦ lam j * (t : ℂ)) * V⁻¹ := by
    rw [hK_conj, ← smul_mul_assoc, ← mul_smul_comm, hdiag_smul]
  have hexp : NormedSpace.exp ((t : ℂ) • K.map Complex.ofReal) =
      V * Matrix.diagonal (fun j ↦ Complex.exp (lam j * (t : ℂ))) * V⁻¹ := by
    rw [hscaled, Matrix.exp_conj V _ hV_unit, Matrix.exp_diagonal, Pi.exp_def]
    simp only [← Complex.exp_eq_exp_ℂ]
  have hmul : (V *ᵥ (Matrix.diagonal (fun j ↦ Complex.exp (lam j * (t : ℂ))) *ᵥ
        (V⁻¹ *ᵥ (Complex.ofReal ∘ gΞ)))) i₀ =
      ((V * Matrix.diagonal (fun j ↦ Complex.exp (lam j * (t : ℂ))) * V⁻¹) *ᵥ
        (Complex.ofReal ∘ gΞ)) i₀ := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hdiag_v : Matrix.diagonal (fun j ↦ Complex.exp (lam j * (t : ℂ))) *ᵥ
        (V⁻¹ *ᵥ (Complex.ofReal ∘ gΞ)) =
      fun j ↦ Complex.exp (lam j * (t : ℂ)) * askModeCoeff V gΞ j := by
    ext j
    rw [Matrix.mulVec_diagonal, ← askModeCoeff_def]
  calc
    askSingleEval V lam gΞ i₀ t
        = ∑ j : ι, V i₀ j * (Complex.exp (lam j * (t : ℂ)) * askModeCoeff V gΞ j) := by
          simp only [askSingleEval_def, askEval_def]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
    _ = (V *ᵥ (Matrix.diagonal (fun j ↦ Complex.exp (lam j * (t : ℂ))) *ᵥ
          (V⁻¹ *ᵥ (Complex.ofReal ∘ gΞ)))) i₀ := by
          rw [hdiag_v]
          rfl
    _ = ((V * Matrix.diagonal (fun j ↦ Complex.exp (lam j * (t : ℂ))) * V⁻¹) *ᵥ
          (Complex.ofReal ∘ gΞ)) i₀ := hmul
    _ = (NormedSpace.exp ((t : ℂ) • K.map Complex.ofReal) *ᵥ (Complex.ofReal ∘ gΞ)) i₀ := by
          rw [← hexp]
    _ = (((NormedSpace.exp (t • K)).map Complex.ofReal) *ᵥ (Complex.ofReal ∘ gΞ)) i₀ := by
          rw [← map_ofReal_exp]
    _ = (((NormedSpace.exp (t • K)) *ᵥ gΞ) i₀ : ℂ) := by
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply,
            Complex.ofReal_sum, Complex.ofReal_mul]

/-- Vector-valued matrix exponential equivalence for `askVecEval`. -/
theorem askVecEval_eq_exp_mulVec {ι : Type*} {d : ℕ} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) {V : Matrix ι ι ℂ} {lam : ι → ℂ}
    (hdiag : K.map Complex.ofReal * V = V * Matrix.diagonal lam)
    (hV : IsUnit V.det) (GΞ : Matrix ι (Fin d) ℝ) (i₀ : ι) (t : ℝ) (l : Fin d) :
    askVecEval V lam GΞ i₀ t l = (((NormedSpace.exp (t • K)) *ᵥ fun i ↦ GΞ i l) i₀ : ℂ) := by
  rw [askVecEval_apply, askSingleEval_eq_exp_mulVec K hdiag hV _ i₀ t]

/-- **Eigenbasis independence**: any two invertible eigendecompositions `(V₁, lam₁)` and
`(V₂, lam₂)` of the same real matrix `K` yield identical `askSingleEval` values for all
collocation observables `gΞ`, nodes `i₀`, and times `t`. -/
theorem askSingleEval_basis_independent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) {V₁ V₂ : Matrix ι ι ℂ} {lam₁ lam₂ : ι → ℂ}
    (hdiag₁ : K.map Complex.ofReal * V₁ = V₁ * Matrix.diagonal lam₁) (hV₁ : IsUnit V₁.det)
    (hdiag₂ : K.map Complex.ofReal * V₂ = V₂ * Matrix.diagonal lam₂) (hV₂ : IsUnit V₂.det)
    (gΞ : ι → ℝ) (i₀ : ι) (t : ℝ) :
    askSingleEval V₁ lam₁ gΞ i₀ t = askSingleEval V₂ lam₂ gΞ i₀ t := by
  rw [askSingleEval_eq_exp_mulVec K hdiag₁ hV₁, askSingleEval_eq_exp_mulVec K hdiag₂ hV₂]

end ModalSolution

/-! ### 2. Complex Conjugate Eigenpairs of Real Matrices -/

section ConjugatePairs

/-- **Eigenvector conjugation for real matrices**: if `K : Matrix ι ι ℝ` satisfies
`K.map Complex.ofReal *ᵥ v = lam • v`, then
`K.map Complex.ofReal *ᵥ (star v) = (star lam) • (star v)`. -/
theorem conj_eigenvector_of_real_matrix {ι : Type*} [Fintype ι] (K : Matrix ι ι ℝ)
    {v : ι → ℂ} {lam : ℂ} (hv : K.map Complex.ofReal *ᵥ v = lam • v) :
    K.map Complex.ofReal *ᵥ (star v) = (star lam) • (star v) := by
  ext i
  have hi := congrArg star (congrFun hv i)
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, star_sum, star_mul,
    Matrix.map_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal] at hi ⊢
  rw [mul_comm ((starRingEnd ℂ) lam), ← hi]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Characteristic polynomial roots of a real matrix are closed under complex conjugation. -/
theorem isRoot_charpoly_star_of_real {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ)
    {lam : ℂ} :
    (K.map Complex.ofReal).charpoly.IsRoot (star lam) ↔
      (K.map Complex.ofReal).charpoly.IsRoot lam := by
  have hmap : (K.map Complex.ofReal).charpoly = K.charpoly.map Complex.ofRealHom :=
    Matrix.charpoly_map K Complex.ofRealHom
  have heval : ∀ z : ℂ,
      (K.charpoly.map Complex.ofRealHom).eval (star z) =
        star ((K.charpoly.map Complex.ofRealHom).eval z) := by
    intro z
    rw [Polynomial.eval_map, Polynomial.eval_map]
    change Polynomial.eval₂ Complex.ofRealHom (starRingEnd ℂ z) K.charpoly =
      starRingEnd ℂ (Polynomial.eval₂ Complex.ofRealHom z K.charpoly)
    rw [Polynomial.hom_eval₂]
    congr 1
    ext r
    simp [Complex.conj_ofReal]
  constructor
  · intro h
    have h0 := h.eq_zero
    rw [hmap, heval] at h0
    rw [Polynomial.IsRoot, hmap]
    exact star_eq_zero.mp h0
  · intro h
    have h0 := h.eq_zero
    rw [hmap] at h0
    rw [Polynomial.IsRoot, hmap, heval, h0, star_zero]

/-- **Spectral conjugation symmetry**: the complex spectrum of a real matrix `K` is closed under
complex conjugation. -/
theorem mem_spectrum_star_iff_mem_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (lam : ℂ) :
    star lam ∈ spectrum ℂ (K.map Complex.ofReal) ↔ lam ∈ spectrum ℂ (K.map Complex.ofReal) := by
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, isRoot_charpoly_star_of_real]

/-- Spectral values of a matrix over `ℂ` coincide with eigenvalues admitting nonzero
eigenvectors. -/
theorem mem_spectrum_iff_exists_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (lam : ℂ) :
    lam ∈ spectrum ℂ A ↔ ∃ v : ι → ℂ, v ≠ 0 ∧ A *ᵥ v = lam • v := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  have hvec : (Matrix.scalar ι lam - A) *ᵥ v = lam • v - A *ᵥ v := by
    ext i
    simp [Matrix.sub_mulVec, Matrix.scalar_apply]
  rw [hvec, sub_eq_zero, eq_comm]

/-- **Conjugate eigenpair existence for real matrices**: every spectral value
`lam ∈ spectrum ℂ (K.map Complex.ofReal)` has conjugate
`star lam ∈ spectrum ℂ (K.map Complex.ofReal)` and admits nonzero complex-conjugate eigenvectors
`v` and `star v`. -/
theorem exists_conj_eigenpair_of_mem_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) {lam : ℂ} (hlam : lam ∈ spectrum ℂ (K.map Complex.ofReal)) :
    star lam ∈ spectrum ℂ (K.map Complex.ofReal) ∧
      ∃ v : ι → ℂ, v ≠ 0 ∧ star v ≠ 0 ∧
        K.map Complex.ofReal *ᵥ v = lam • v ∧
        K.map Complex.ofReal *ᵥ (star v) = (star lam) • (star v) := by
  obtain ⟨v, hv0, hv⟩ := (mem_spectrum_iff_exists_eigenvector (K.map Complex.ofReal) lam).mp hlam
  exact ⟨(mem_spectrum_star_iff_mem_spectrum K lam).mpr hlam, v, hv0,
    star_ne_zero.mpr hv0, hv, conj_eigenvector_of_real_matrix K hv⟩

end ConjugatePairs

/-! ### 3. Real-Valued Spectral Koopman Solutions -/

section RealSolutions

/-- **Conjugate-pair real cosine–sine identity**: for `ν = A + B i`, `lam = C + D i`,
`c = E + F i`, `P = A * E - B * F`, and `Q = A * F + B * E`, the sum of conjugated modal terms
`c * ν * exp(lam * t) + star c * star ν * exp(star lam * t)` equals the real quantity
`2 * P * exp(C * t) * cos(D * t) - 2 * Q * exp(C * t) * sin(D * t)`. -/
theorem conjugate_pair_mode_sum_eq_real (A B C D E F t : ℝ) :
    let ν : ℂ := (A : ℂ) + (B : ℂ) * Complex.I
    let lam : ℂ := (C : ℂ) + (D : ℂ) * Complex.I
    let c : ℂ := (E : ℂ) + (F : ℂ) * Complex.I
    let P : ℝ := A * E - B * F
    let Q : ℝ := A * F + B * E
    c * ν * Complex.exp (lam * (t : ℂ)) +
        star c * star ν * Complex.exp (star lam * (t : ℂ)) =
      ((2 * P * Real.exp (C * t) * Real.cos (D * t) -
        2 * Q * Real.exp (C * t) * Real.sin (D * t) : ℝ) : ℂ) := by
  intro ν lam c P Q
  have h1 : lam * (t : ℂ) = ((C * t : ℝ) : ℂ) + ((D * t : ℝ) : ℂ) * Complex.I := by
    simp only [lam, Complex.ofReal_mul]
    ring
  have h2 : star lam * (t : ℂ) = ((C * t : ℝ) : ℂ) - ((D * t : ℝ) : ℂ) * Complex.I := by
    simp only [lam, star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [h1, h2, Complex.exp_add, Complex.exp_sub]
  simp only [Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp]
  have hinv : ((Real.cos (D * t) : ℂ) + (Real.sin (D * t) : ℂ) * Complex.I)⁻¹ =
      (Real.cos (D * t) : ℂ) - (Real.sin (D * t) : ℂ) * Complex.I := by
    refine inv_eq_of_mul_eq_one_right ?_
    have htrig : ((Real.cos (D * t) : ℂ) ^ 2 + (Real.sin (D * t) : ℂ) ^ 2) = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (D * t)
    calc
      ((Real.cos (D * t) : ℂ) + (Real.sin (D * t) : ℂ) * Complex.I) *
          ((Real.cos (D * t) : ℂ) - (Real.sin (D * t) : ℂ) * Complex.I)
          = (Real.cos (D * t) : ℂ) ^ 2 - (Real.sin (D * t) : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = (Real.cos (D * t) : ℂ) ^ 2 + (Real.sin (D * t) : ℂ) ^ 2 := by
            rw [Complex.I_sq]; ring
      _ = 1 := htrig
  rw [div_eq_mul_inv, hinv]
  simp only [ν, c, star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  apply Complex.ext <;> · simp [P, Q]; ring

/-- **Inverse-matrix row conjugation**: if an invertible complex matrix `V` (`IsUnit V.det`) has
columns paired under complex conjugation along a permutation `σ : ι ≃ ι`
(`∀ i j, V i (σ j) = star (V i j)`), then its inverse rows satisfy
`V⁻¹ (σ j) i = star (V⁻¹ j i)`. -/
theorem inv_row_conj_of_conjCols {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℂ} (hV : IsUnit V.det) (σ : ι ≃ ι)
    (hconj : ∀ i j : ι, V i (σ j) = star (V i j)) (j i : ι) :
    V⁻¹ (σ j) i = star (V⁻¹ j i) := by
  have hσ2 : ∀ k : ι, σ (σ k) = k := by
    intro k
    have hmul : V *ᵥ (Pi.single (σ (σ k)) (1 : ℂ) : ι → ℂ) =
        V *ᵥ (Pi.single k (1 : ℂ) : ι → ℂ) := by
      ext r
      simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
        hconj r (σ k), hconj r k, star_star]
    have heq : (Pi.single (σ (σ k)) (1 : ℂ) : ι → ℂ) = Pi.single k (1 : ℂ) := by
      have h' := congrArg (V⁻¹ *ᵥ ·) hmul
      simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul V hV, Matrix.one_mulVec] using h'
    have hval := congrFun heq k
    simp only [Pi.single_eq_same] at hval
    by_contra hne
    rw [Pi.single_eq_of_ne (Ne.symm hne)] at hval
    exact zero_ne_one hval
  let W : Matrix ι ι ℂ := Matrix.of fun a b ↦ star (V⁻¹ (σ a) b)
  have hWV : W * V = 1 := by
    ext a b
    have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul V hV) (σ a)) (σ b)
    have h2 : ∑ r : ι, V⁻¹ (σ a) r * V r (σ b) = (1 : Matrix ι ι ℂ) (σ a) (σ b) := by
      simpa only [Matrix.mul_apply] using h1
    have hsum : (W a ⬝ᵥ fun r ↦ V r b) = star (∑ r : ι, V⁻¹ (σ a) r * V r (σ b)) := by
      simp only [dotProduct, W, Matrix.of_apply, star_sum, star_mul, hconj _ b, star_star,
        mul_comm]
    change (W a ⬝ᵥ fun r ↦ V r b) = (1 : Matrix ι ι ℂ) a b
    rw [hsum, h2]
    by_cases hab : a = b
    · subst hab; simp
    · have hσab : σ a ≠ σ b := fun h ↦ hab (σ.injective h)
      simp [hab, hσab]
  have hW_eq : W = V⁻¹ := by
    rw [← Matrix.mul_one W, ← Matrix.mul_nonsing_inv V hV, ← Matrix.mul_assoc, hWV, Matrix.one_mul]
  have he := congrFun (congrFun hW_eq (σ j)) i
  dsimp only [W, Matrix.of_apply] at he
  rw [hσ2 j] at he
  exact he.symm

/-- **Conjugate symmetry of modal coefficients**: for an invertible matrix `V` whose columns are
paired by complex conjugation along `σ : ι ≃ ι` and any real nodal vector `gΞ : ι → ℝ`,
`askModeCoeff V gΞ (σ j) = star (askModeCoeff V gΞ j)`. -/
theorem askModeCoeff_conj_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℂ} (hV : IsUnit V.det) (σ : ι ≃ ι)
    (hconj : ∀ i j : ι, V i (σ j) = star (V i j)) (gΞ : ι → ℝ) (j : ι) :
    askModeCoeff V gΞ (σ j) = star (askModeCoeff V gΞ j) := by
  simp only [askModeCoeff_def, Matrix.mulVec, dotProduct, Function.comp_apply, star_sum,
    star_mul, Complex.star_def, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inv_row_conj_of_conjCols hV σ hconj j i, RCLike.star_def, mul_comm]

/-- **Real-valuedness under conjugate-paired eigenbases**: when `V` is invertible (`IsUnit V.det`)
and its eigenvalues `lam` and columns are paired by complex conjugation along a permutation
`σ : ι ≃ ι`, the scalar modal evaluation `askSingleEval V lam gΞ i₀ t` has zero imaginary part. -/
theorem askSingleEval_im_eq_zero_of_conjPair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℂ} (hV : IsUnit V.det) (lam : ι → ℂ) (σ : ι ≃ ι)
    (hlam : ∀ j : ι, lam (σ j) = star (lam j))
    (hconj : ∀ i j : ι, V i (σ j) = star (V i j)) (gΞ : ι → ℝ) (i₀ : ι) (t : ℝ) :
    (askSingleEval V lam gΞ i₀ t).im = 0 := by
  have hstar_term : ∀ j : ι,
      star (askModeCoeff V gΞ j * V i₀ j * Complex.exp (lam j * (t : ℂ))) =
        askModeCoeff V gΞ (σ j) * V i₀ (σ j) * Complex.exp (lam (σ j) * (t : ℂ)) := by
    intro j
    rw [star_mul, star_mul, askModeCoeff_conj_pair hV σ hconj gΞ j, hconj i₀ j]
    have hexp : star (Complex.exp (lam j * (t : ℂ))) =
        Complex.exp (lam (σ j) * (t : ℂ)) := by
      change starRingEnd ℂ (Complex.exp (lam j * (t : ℂ))) = Complex.exp (lam (σ j) * (t : ℂ))
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, hlam j, RCLike.star_def]
    rw [hexp]
    ring
  have hself : star (askSingleEval V lam gΞ i₀ t) = askSingleEval V lam gΞ i₀ t := by
    simp only [askSingleEval_def, askEval_def, star_sum]
    rw [Finset.sum_congr rfl fun j _ ↦ hstar_term j]
    exact Equiv.sum_comp σ fun j ↦ askModeCoeff V gΞ j * V i₀ j * Complex.exp (lam j * (t : ℂ))
  exact Complex.conj_eq_iff_im.mp hself

/-- **Real-valuedness of diagonalizable real-generator modal evaluations**: for every real matrix
`K : Matrix ι ι ℝ`, invertible complex eigenvector matrix `V` (`IsUnit V.det`) satisfying
`K.map Complex.ofReal * V = V * Matrix.diagonal lam`, and real nodal vector `gΞ : ι → ℝ`, the
modal evaluation `askSingleEval V lam gΞ i₀ t` has zero imaginary part regardless of eigenspace
basis ordering. -/
theorem askSingleEval_im_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) {V : Matrix ι ι ℂ} {lam : ι → ℂ}
    (hdiag : K.map Complex.ofReal * V = V * Matrix.diagonal lam)
    (hV : IsUnit V.det) (gΞ : ι → ℝ) (i₀ : ι) (t : ℝ) :
    (askSingleEval V lam gΞ i₀ t).im = 0 := by
  rw [askSingleEval_eq_exp_mulVec K hdiag hV gΞ i₀ t, Complex.ofReal_im]

/-- **Real-valuedness of vector-valued modal evaluations**: for every real matrix `K`, invertible
eigenvector matrix `V` with `K.map Complex.ofReal * V = V * Matrix.diagonal lam`, and real nodal
matrix `GΞ : Matrix ι (Fin d) ℝ`, every component of `askVecEval V lam GΞ i₀ t` has zero imaginary
part. -/
theorem askVecEval_im_eq_zero {ι : Type*} {d : ℕ} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) {V : Matrix ι ι ℂ} {lam : ι → ℂ}
    (hdiag : K.map Complex.ofReal * V = V * Matrix.diagonal lam)
    (hV : IsUnit V.det) (GΞ : Matrix ι (Fin d) ℝ) (i₀ : ι) (t : ℝ) (l : Fin d) :
    (askVecEval V lam GΞ i₀ t l).im = 0 := by
  rw [askVecEval_apply, askSingleEval_im_eq_zero K hdiag hV _ i₀ t]

end RealSolutions

/-! ### 4. Localized 1D, 2D, and 3D Solvers and Adaptive Checkpoint Loop -/

section AdaptiveAlgorithm

/-- Ordered 1D collocation nodes `collocNode kind (x₀ - r) (x₀ + r) (2 * m)` for a local
neighborhood `[x₀ - r, x₀ + r]` of even degree `N = 2 * m`. -/
noncomputable def askGrid1D (kind : CollocKind) (x₀ r : ℝ) (m : ℕ) : Fin (2 * m + 1) → ℝ :=
  collocNode kind (x₀ - r) (x₀ + r) (2 * m)

/-- Definitional expansion of `askGrid1D`. -/
theorem askGrid1D_def (kind : CollocKind) (x₀ r : ℝ) (m : ℕ) :
    askGrid1D kind x₀ r m = collocNode kind (x₀ - r) (x₀ + r) (2 * m) := rfl

/-- Local 1D discretized Koopman generator on `[x₀ - r, x₀ + r]`. -/
noncomputable def askLocalGen1D (kind : CollocKind) (f : ℝ → ℝ) (x₀ r : ℝ) (m : ℕ) :
    Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ :=
  koopmanMat1D f (askGrid1D kind x₀ r m)

/-- Definitional expansion of `askLocalGen1D`. -/
theorem askLocalGen1D_def (kind : CollocKind) (f : ℝ → ℝ) (x₀ r : ℝ) (m : ℕ) :
    askLocalGen1D kind f x₀ r m = koopmanMat1D f (askGrid1D kind x₀ r m) := rfl

/-- Local 1D single-domain ASK prediction `(exp(dt • K) *ᵥ g(Ξ))_{mid}` evaluated via matrix
exponential at the center collocation node `midIdx1D m`. -/
noncomputable def askStepEval1D (kind : CollocKind) (f : ℝ → ℝ) (g : ℝ → ℝ) (x₀ r : ℝ)
    (m : ℕ) (dt : ℝ) : ℝ :=
  (NormedSpace.exp (dt • askLocalGen1D kind f x₀ r m) *ᵥ
    fun j ↦ g (askGrid1D kind x₀ r m j)) (midIdx1D m)

/-- Definitional expansion of `askStepEval1D`. -/
theorem askStepEval1D_def (kind : CollocKind) (f : ℝ → ℝ) (g : ℝ → ℝ) (x₀ r : ℝ)
    (m : ℕ) (dt : ℝ) :
    askStepEval1D kind f g x₀ r m dt =
      (NormedSpace.exp (dt • askLocalGen1D kind f x₀ r m) *ᵥ
        fun j ↦ g (askGrid1D kind x₀ r m j)) (midIdx1D m) := rfl

/-- At `dt = 0` (`1 ≤ m`), `askStepEval1D` returns the exact center observable value `g x₀`. -/
@[simp]
theorem askStepEval1D_zero (kind : CollocKind) (f : ℝ → ℝ) (g : ℝ → ℝ) (x₀ r : ℝ) {m : ℕ}
    (hm : 1 ≤ m) :
    askStepEval1D kind f g x₀ r m 0 = g x₀ := by
  simp only [askStepEval1D, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec, askGrid1D_def,
    eval_collocNode_midIdx1D kind g x₀ r hm]

/-- Equivalence between `askStepEval1D` and the real part of `askSingleEval` for any invertible
eigendecomposition of `askLocalGen1D`. -/
theorem askStepEval1D_eq_askSingleEval_re (kind : CollocKind) (f g : ℝ → ℝ) (x₀ r : ℝ) (m : ℕ)
    {V : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℂ} {lam : Fin (2 * m + 1) → ℂ}
    (hdiag : (askLocalGen1D kind f x₀ r m).map Complex.ofReal * V = V * Matrix.diagonal lam)
    (hV : IsUnit V.det) (dt : ℝ) :
    askStepEval1D kind f g x₀ r m dt =
      (askSingleEval V lam (fun j ↦ g (askGrid1D kind x₀ r m j)) (midIdx1D m) dt).re := by
  rw [askSingleEval_eq_exp_mulVec (askLocalGen1D kind f x₀ r m) hdiag hV _ (midIdx1D m) dt,
    Complex.ofReal_re]
  rfl

/-- Local 2D state-coordinate collocation matrix on `[x₀ 0 - r 0, x₀ 0 + r 0] ×
[x₀ 1 - r 1, x₀ 1 + r 1]` indexed in column-major order `p = (j, i)`. -/
noncomputable def askGridVec2D (kind : CollocKind) (x₀ r : Fin 2 → ℝ) (m : ℕ) :
    Matrix (Fin (2 * m + 1) × Fin (2 * m + 1)) (Fin 2) ℝ :=
  Matrix.of fun p l ↦
    if l = 0 then collocNode kind (x₀ 0 - r 0) (x₀ 0 + r 0) (2 * m) p.2
    else collocNode kind (x₀ 1 - r 1) (x₀ 1 + r 1) (2 * m) p.1

/-- Center row evaluation of `askGridVec2D` (`1 ≤ m`) recovers `x₀ l`. -/
@[simp]
theorem askGridVec2D_midIdx (kind : CollocKind) (x₀ r : Fin 2 → ℝ) {m : ℕ} (hm : 1 ≤ m)
    (l : Fin 2) :
    askGridVec2D kind x₀ r m (midIdx2D m) l = x₀ l := by
  fin_cases l <;> simp [askGridVec2D, midIdx2D_def, midIdx1D_def, collocNode_mid kind _ _ hm]

/-- Local 2D discretized Koopman generator centered at `x₀` with radii `r`. -/
noncomputable def askLocalGen2D (kind : CollocKind) (f : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (x₀ r : Fin 2 → ℝ) (m : ℕ) :
    Matrix (Fin (2 * m + 1) × Fin (2 * m + 1)) (Fin (2 * m + 1) × Fin (2 * m + 1)) ℝ :=
  koopmanGen2D f
    (collocNode kind (x₀ 0 - r 0) (x₀ 0 + r 0) (2 * m))
    (collocNode kind (x₀ 1 - r 1) (x₀ 1 + r 1) (2 * m))

/-- Local 2D single-domain ASK prediction for `g(x) = x` evaluated at `midIdx2D m`. -/
noncomputable def askStepEval2D (kind : CollocKind) (f : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (x₀ r : Fin 2 → ℝ) (m : ℕ) (dt : ℝ) : Fin 2 → ℝ :=
  fun l ↦
    (NormedSpace.exp (dt • askLocalGen2D kind f x₀ r m) *ᵥ
      fun p ↦ askGridVec2D kind x₀ r m p l) (midIdx2D m)

/-- Definitional expansion of `askStepEval2D`. -/
theorem askStepEval2D_def (kind : CollocKind) (f : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (x₀ r : Fin 2 → ℝ) (m : ℕ) (dt : ℝ) :
    askStepEval2D kind f x₀ r m dt = fun l ↦
      (NormedSpace.exp (dt • askLocalGen2D kind f x₀ r m) *ᵥ
        fun p ↦ askGridVec2D kind x₀ r m p l) (midIdx2D m) := rfl

/-- At `dt = 0` (`1 ≤ m`), `askStepEval2D` returns `x₀`. -/
@[simp]
theorem askStepEval2D_zero (kind : CollocKind) (f : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (x₀ r : Fin 2 → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    askStepEval2D kind f x₀ r m 0 = x₀ := by
  ext l
  simp only [askStepEval2D, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec,
    askGridVec2D_midIdx kind x₀ r hm l]

/-- Equivalence between `askStepEval2D` and `askVecEval` under any invertible eigendecomposition
of `askLocalGen2D`. -/
theorem askStepEval2D_eq_askVecEval_re (kind : CollocKind) (f : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (x₀ r : Fin 2 → ℝ) (m : ℕ)
    {V : Matrix (Fin (2 * m + 1) × Fin (2 * m + 1))
      (Fin (2 * m + 1) × Fin (2 * m + 1)) ℂ}
    {lam : (Fin (2 * m + 1) × Fin (2 * m + 1)) → ℂ}
    (hdiag : (askLocalGen2D kind f x₀ r m).map Complex.ofReal * V = V * Matrix.diagonal lam)
    (hV : IsUnit V.det) (dt : ℝ) (l : Fin 2) :
    askStepEval2D kind f x₀ r m dt l =
      (askVecEval V lam (askGridVec2D kind x₀ r m) (midIdx2D m) dt l).re := by
  rw [askVecEval_eq_exp_mulVec (askLocalGen2D kind f x₀ r m) hdiag hV _ (midIdx2D m) dt l,
    Complex.ofReal_re]
  rfl

/-- Local 3D state-coordinate collocation matrix `g(Ξ) = Ξ` in slice-by-slice flattening
`p = (k, (j, i))`. -/
noncomputable def askGridVec3D (kind : CollocKind) (x₀ r : Fin 3 → ℝ) (m : ℕ) :
    Matrix (Fin (2 * m + 1) × (Fin (2 * m + 1) × Fin (2 * m + 1))) (Fin 3) ℝ :=
  Matrix.of fun p l ↦
    if l = 0 then collocNode kind (x₀ 0 - r 0) (x₀ 0 + r 0) (2 * m) p.2.2
    else if l = 1 then collocNode kind (x₀ 1 - r 1) (x₀ 1 + r 1) (2 * m) p.2.1
    else collocNode kind (x₀ 2 - r 2) (x₀ 2 + r 2) (2 * m) p.1

/-- Center row evaluation of `askGridVec3D` (`1 ≤ m`) recovers `x₀ l`. -/
@[simp]
theorem askGridVec3D_midIdx (kind : CollocKind) (x₀ r : Fin 3 → ℝ) {m : ℕ} (hm : 1 ≤ m)
    (l : Fin 3) :
    askGridVec3D kind x₀ r m (midIdx3D m) l = x₀ l := by
  fin_cases l <;> simp [askGridVec3D, midIdx3D_def, midIdx1D_def, collocNode_mid kind _ _ hm]

/-- Local 3D discretized Koopman generator centered at `x₀` with radii `r`. -/
noncomputable def askLocalGen3D (kind : CollocKind) (f : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x₀ r : Fin 3 → ℝ) (m : ℕ) :
    Matrix (Fin (2 * m + 1) × (Fin (2 * m + 1) × Fin (2 * m + 1)))
      (Fin (2 * m + 1) × (Fin (2 * m + 1) × Fin (2 * m + 1))) ℝ :=
  koopmanGen3D f
    (collocNode kind (x₀ 0 - r 0) (x₀ 0 + r 0) (2 * m))
    (collocNode kind (x₀ 1 - r 1) (x₀ 1 + r 1) (2 * m))
    (collocNode kind (x₀ 2 - r 2) (x₀ 2 + r 2) (2 * m))

/-- Local 3D single-domain ASK prediction for `g(x) = x` evaluated at `midIdx3D m`. -/
noncomputable def askStepEval3D (kind : CollocKind) (f : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x₀ r : Fin 3 → ℝ) (m : ℕ) (dt : ℝ) : Fin 3 → ℝ :=
  fun l ↦
    (NormedSpace.exp (dt • askLocalGen3D kind f x₀ r m) *ᵥ
      fun p ↦ askGridVec3D kind x₀ r m p l) (midIdx3D m)

/-- Definitional expansion of `askStepEval3D`. -/
theorem askStepEval3D_def (kind : CollocKind) (f : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x₀ r : Fin 3 → ℝ) (m : ℕ) (dt : ℝ) :
    askStepEval3D kind f x₀ r m dt = fun l ↦
      (NormedSpace.exp (dt • askLocalGen3D kind f x₀ r m) *ᵥ
        fun p ↦ askGridVec3D kind x₀ r m p l) (midIdx3D m) := rfl

/-- At `dt = 0` (`1 ≤ m`), `askStepEval3D` returns `x₀`. -/
@[simp]
theorem askStepEval3D_zero (kind : CollocKind) (f : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x₀ r : Fin 3 → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    askStepEval3D kind f x₀ r m 0 = x₀ := by
  ext l
  simp only [askStepEval3D, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec,
    askGridVec3D_midIdx kind x₀ r hm l]

/-- Equivalence between `askStepEval3D` and `askVecEval` under any invertible eigendecomposition
of `askLocalGen3D`. -/
theorem askStepEval3D_eq_askVecEval_re (kind : CollocKind) (f : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x₀ r : Fin 3 → ℝ) (m : ℕ)
    {V : Matrix (Fin (2 * m + 1) × (Fin (2 * m + 1) × Fin (2 * m + 1)))
      (Fin (2 * m + 1) × (Fin (2 * m + 1) × Fin (2 * m + 1))) ℂ}
    {lam : (Fin (2 * m + 1) × (Fin (2 * m + 1) × Fin (2 * m + 1))) → ℂ}
    (hdiag : (askLocalGen3D kind f x₀ r m).map Complex.ofReal * V = V * Matrix.diagonal lam)
    (hV : IsUnit V.det) (dt : ℝ) (l : Fin 3) :
    askStepEval3D kind f x₀ r m dt l =
      (askVecEval V lam (askGridVec3D kind x₀ r m) (midIdx3D m) dt l).re := by
  rw [askVecEval_eq_exp_mulVec (askLocalGen3D kind f x₀ r m) hdiag hV _ (midIdx3D m) dt l,
    Complex.ofReal_re]
  rfl

/-- Initial adaptive solver state at `baseTime = 0`, box center `x₀`, initial state `x₀`, and
initial spectral decomposition count `decompCount = 1`. -/
def askInitState {d : ℕ} (x₀ : Fin d → ℝ) : AskState d :=
  ⟨0, x₀, x₀, 1⟩

/-- Definitional expansion of `askInitState`. -/
theorem askInitState_def {d : ℕ} (x₀ : Fin d → ℝ) :
    askInitState x₀ = ⟨0, x₀, x₀, 1⟩ := rfl

/-- Single adaptive checkpoint step at time `τk`: evaluates `xk := localEval s.center
(τk - s.baseTime)`; if `xk` lies in `inAcceptableRegion xk (s.lower r) (s.upper r) r γ`, retains
`baseTime`, `center`, and `decompCount` while updating `state := xk`, and otherwise recenters the
domain at `xk` with `baseTime := τk` and `decompCount := s.decompCount + 1`. -/
noncomputable def askStep {d : ℕ} (localEval : (Fin d → ℝ) → ℝ → (Fin d → ℝ))
    (r : Fin d → ℝ) (γ : ℝ) (τk : ℝ) (s : AskState d) : AskState d :=
  let _ := Classical.propDecidable
  let xk := localEval s.center (τk - s.baseTime)
  if inAcceptableRegion xk (s.lower r) (s.upper r) r γ then
    ⟨s.baseTime, s.center, xk, s.decompCount⟩
  else
    ⟨τk, xk, xk, s.decompCount + 1⟩

/-- Checkpoint update formula when the predicted state stays inside the acceptable region. -/
theorem askStep_eq_keep {d : ℕ} (localEval : (Fin d → ℝ) → ℝ → (Fin d → ℝ))
    (r : Fin d → ℝ) (γ τk : ℝ) (s : AskState d)
    (hkeep : inAcceptableRegion (localEval s.center (τk - s.baseTime))
      (s.lower r) (s.upper r) r γ) :
    askStep localEval r γ τk s =
      ⟨s.baseTime, s.center, localEval s.center (τk - s.baseTime), s.decompCount⟩ := by
  dsimp only [askStep]; split_ifs; rfl

/-- Checkpoint update formula when the predicted state leaves the acceptable region. -/
theorem askStep_eq_update {d : ℕ} (localEval : (Fin d → ℝ) → ℝ → (Fin d → ℝ))
    (r : Fin d → ℝ) (γ τk : ℝ) (s : AskState d)
    (hupd : ¬ inAcceptableRegion (localEval s.center (τk - s.baseTime))
      (s.lower r) (s.upper r) r γ) :
    let xk := localEval s.center (τk - s.baseTime)
    askStep localEval r γ τk s = ⟨τk, xk, xk, s.decompCount + 1⟩ := by
  dsimp only [askStep]; split_ifs; rfl

/-- Multi-checkpoint adaptive loop running `askStep` over checkpoints `τ 1, ..., τ n`. -/
noncomputable def askRunSteps {d : ℕ} (localEval : (Fin d → ℝ) → ℝ → (Fin d → ℝ))
    (r : Fin d → ℝ) (γ : ℝ) (τ : ℕ → ℝ) : ℕ → (Fin d → ℝ) → AskState d
  | 0, x₀ => askInitState x₀
  | k + 1, x₀ => askStep localEval r γ (τ (k + 1)) (askRunSteps localEval r γ τ k x₀)

/-- Base case of `askRunSteps` at zero checkpoints. -/
theorem askRunSteps_zero {d : ℕ} (localEval : (Fin d → ℝ) → ℝ → (Fin d → ℝ))
    (r : Fin d → ℝ) (γ : ℝ) (τ : ℕ → ℝ) (x₀ : Fin d → ℝ) :
    askRunSteps localEval r γ τ 0 x₀ = askInitState x₀ := rfl

/-- Recursive step of `askRunSteps`. -/
theorem askRunSteps_succ {d : ℕ} (localEval : (Fin d → ℝ) → ℝ → (Fin d → ℝ))
    (r : Fin d → ℝ) (γ : ℝ) (τ : ℕ → ℝ) (k : ℕ) (x₀ : Fin d → ℝ) :
    askRunSteps localEval r γ τ (k + 1) x₀ =
      askStep localEval r γ (τ (k + 1)) (askRunSteps localEval r γ τ k x₀) := rfl

/-- Terminal state prediction at time `T` after `n` adaptive checkpoints: evaluates `localEval` on
the final active center `s.center` over elapsed time `T - s.baseTime`. -/
noncomputable def askRun {d : ℕ} (localEval : (Fin d → ℝ) → ℝ → (Fin d → ℝ))
    (r : Fin d → ℝ) (γ : ℝ) (τ : ℕ → ℝ) (n : ℕ) (x₀ : Fin d → ℝ) (T : ℝ) : Fin d → ℝ :=
  let s := askRunSteps localEval r γ τ n x₀
  localEval s.center (T - s.baseTime)

/-- Definitional expansion of `askRun`. -/
theorem askRun_def {d : ℕ} (localEval : (Fin d → ℝ) → ℝ → (Fin d → ℝ))
    (r : Fin d → ℝ) (γ : ℝ) (τ : ℕ → ℝ) (n : ℕ) (x₀ : Fin d → ℝ) (T : ℝ) :
    askRun localEval r γ τ n x₀ T =
      localEval (askRunSteps localEval r γ τ n x₀).center
        (T - (askRunSteps localEval r γ τ n x₀).baseTime) := rfl

/-- Specialized 1D adaptive trajectory for a scalar ODE `x' = f(x)`. -/
noncomputable def askRun1D (kind : CollocKind) (f : ℝ → ℝ) (r γ : ℝ)
    (m : ℕ) (τ : ℕ → ℝ) (n : ℕ) (x₀ T : ℝ) : ℝ :=
  askRun (fun (c : Fin 1 → ℝ) dt _ ↦ askStepEval1D kind f id (c 0) r m dt)
    (fun _ ↦ r) γ τ n (fun _ ↦ x₀) T 0

/-- Definitional expansion of `askRun1D`. -/
theorem askRun1D_def (kind : CollocKind) (f : ℝ → ℝ) (r γ : ℝ)
    (m : ℕ) (τ : ℕ → ℝ) (n : ℕ) (x₀ T : ℝ) :
    askRun1D kind f r γ m τ n x₀ T =
      askRun (fun (c : Fin 1 → ℝ) dt _ ↦ askStepEval1D kind f id (c 0) r m dt)
        (fun _ ↦ r) γ τ n (fun _ ↦ x₀) T 0 := rfl

/-- Specialized 2D adaptive trajectory for `x' = f(x)`. -/
noncomputable def askRun2D (kind : CollocKind) (f : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (r : Fin 2 → ℝ) (γ : ℝ) (m : ℕ) (τ : ℕ → ℝ) (n : ℕ) (x₀ : Fin 2 → ℝ)
    (T : ℝ) : Fin 2 → ℝ :=
  askRun (fun c dt ↦ askStepEval2D kind f c r m dt) r γ τ n x₀ T

/-- Definitional expansion of `askRun2D`. -/
theorem askRun2D_def (kind : CollocKind) (f : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (r : Fin 2 → ℝ) (γ : ℝ) (m : ℕ) (τ : ℕ → ℝ) (n : ℕ) (x₀ : Fin 2 → ℝ) (T : ℝ) :
    askRun2D kind f r γ m τ n x₀ T =
      askRun (fun c dt ↦ askStepEval2D kind f c r m dt) r γ τ n x₀ T := rfl

/-- Specialized 3D adaptive trajectory for `x' = f(x)`. -/
noncomputable def askRun3D (kind : CollocKind) (f : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (r : Fin 3 → ℝ) (γ : ℝ) (m : ℕ) (τ : ℕ → ℝ) (n : ℕ) (x₀ : Fin 3 → ℝ)
    (T : ℝ) : Fin 3 → ℝ :=
  askRun (fun c dt ↦ askStepEval3D kind f c r m dt) r γ τ n x₀ T

/-- Definitional expansion of `askRun3D`. -/
theorem askRun3D_def (kind : CollocKind) (f : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (r : Fin 3 → ℝ) (γ : ℝ) (m : ℕ) (τ : ℕ → ℝ) (n : ℕ) (x₀ : Fin 3 → ℝ) (T : ℝ) :
    askRun3D kind f r γ m τ n x₀ T =
      askRun (fun c dt ↦ askStepEval3D kind f c r m dt) r γ τ n x₀ T := rfl

/-- Unit-threshold acceptability characterization: at `γ = 1`, `x` satisfies
`inAcceptableRegion x (s.lower r) (s.upper r) r 1` if and only if `x = s.center`. -/
theorem gamma_one_acceptable_iff {d : ℕ} (s : AskState d) (r x : Fin d → ℝ) :
    inAcceptableRegion x (s.lower r) (s.upper r) r 1 ↔ x = s.center := by
  simp only [inAcceptableRegion_iff, AskState.lower_apply, AskState.upper_apply, one_mul,
    sub_add_cancel, add_sub_cancel_right, ← le_antisymm_iff, funext_iff, eq_comm]

/-- Under `γ = 1`, every checkpoint step whose evaluated state moves away from `s.center`
performs an exact domain update to `τk` and increments `decompCount`. -/
theorem askStep_eq_update_of_gamma_one {d : ℕ}
    (localEval : (Fin d → ℝ) → ℝ → (Fin d → ℝ)) (r : Fin d → ℝ) (τk : ℝ) (s : AskState d)
    (hmove : localEval s.center (τk - s.baseTime) ≠ s.center) :
    let xk := localEval s.center (τk - s.baseTime)
    askStep localEval r 1 τk s = ⟨τk, xk, xk, s.decompCount + 1⟩ :=
  askStep_eq_update localEval r 1 τk s ((gamma_one_acceptable_iff s r _).not.mpr hmove)

/-- At unit threshold `γ = 1`, any checkpoint step whose predicted state differs from `s.center`
increments `decompCount`, updates `baseTime` to `τk`, and recenters the box at the new state. -/
theorem askStep_decompCount_succ_of_gamma_one {d : ℕ}
    (localEval : (Fin d → ℝ) → ℝ → (Fin d → ℝ)) (r : Fin d → ℝ) (τk : ℝ) (s : AskState d)
    (hmove : localEval s.center (τk - s.baseTime) ≠ s.center) :
    (askStep localEval r 1 τk s).decompCount = s.decompCount + 1 ∧
      (askStep localEval r 1 τk s).baseTime = τk ∧
      (askStep localEval r 1 τk s).center = localEval s.center (τk - s.baseTime) := by
  rw [askStep_eq_update_of_gamma_one localEval r τk s hmove]
  exact ⟨rfl, rfl, rfl⟩

/-- Monotonic bounds on total eigendecompositions performed across `n` checkpoints:
`1 ≤ decompCount ≤ n + 1`. -/
theorem askRunSteps_decompCount_bounds {d : ℕ}
    (localEval : (Fin d → ℝ) → ℝ → (Fin d → ℝ)) (r : Fin d → ℝ) (γ : ℝ)
    (τ : ℕ → ℝ) (n : ℕ) (x₀ : Fin d → ℝ) :
    1 ≤ (askRunSteps localEval r γ τ n x₀).decompCount ∧
      (askRunSteps localEval r γ τ n x₀).decompCount ≤ n + 1 := by
  induction n with
  | zero => simp [askRunSteps_zero, askInitState]
  | succ k ih =>
    dsimp only [askRunSteps, askStep]
    split_ifs <;> dsimp only <;> omega

/-- Congruence of `askRun` across equivalent local solvers (e.g. any invertible eigendecomposition
solver versus the matrix-exponential evaluator). -/
theorem askRun_congr {d : ℕ} {localEval₁ localEval₂ : (Fin d → ℝ) → ℝ → (Fin d → ℝ)}
    (heq : ∀ c dt, localEval₁ c dt = localEval₂ c dt) (r : Fin d → ℝ) (γ : ℝ)
    (τ : ℕ → ℝ) (n : ℕ) (x₀ : Fin d → ℝ) (T : ℝ) :
    askRun localEval₁ r γ τ n x₀ T = askRun localEval₂ r γ τ n x₀ T := by
  have hfun : localEval₁ = localEval₂ := funext fun c ↦ funext fun dt ↦ heq c dt
  subst hfun
  rfl

/-- Five-node Chebyshev–Lobatto single-domain identity for `dx/dt = cos²(x)` on
`[π / 4 - 0.1, π / 4 + 0.1]` (`m = 2`) at `T = 5`: for any invertible eigendecomposition
`(V, lam)` of the `5 × 5` local Koopman generator, `(askSingleEval V lam grid (midIdx1D 2) 5).re`
equals `askStepEval1D .chebyshevLobatto (fun x ↦ (Real.cos x) ^ 2) id (Real.pi / 4) 0.1 2 5`. -/
theorem askAppB_cosineSq_singleEval_eq
    {V : Matrix (Fin 5) (Fin 5) ℂ} {lam : Fin 5 → ℂ}
    (hdiag : (askLocalGen1D .chebyshevLobatto (fun x ↦ (Real.cos x) ^ 2)
      (Real.pi / 4) 0.1 2).map Complex.ofReal * V = V * Matrix.diagonal lam)
    (hV : IsUnit V.det) :
    (askSingleEval V lam (askGrid1D .chebyshevLobatto (Real.pi / 4) 0.1 2)
      (midIdx1D 2) 5).re =
      askStepEval1D .chebyshevLobatto (fun x ↦ (Real.cos x) ^ 2) id (Real.pi / 4) 0.1 2 5 :=
  (askStepEval1D_eq_askSingleEval_re .chebyshevLobatto (fun x ↦ (Real.cos x) ^ 2) id
    (Real.pi / 4) 0.1 2 hdiag hV 5).symm

end AdaptiveAlgorithm

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private theorem injective_collocGrid_of_ne_zero (kind : CollocKind) (x₀ : ℝ) {r : ℝ}
    (hr : r ≠ 0) (N : ℕ) :
    Function.Injective (collocNode kind (x₀ - r) (x₀ + r) N) := by
  have hne : x₀ - r ≠ x₀ + r := fun h ↦ hr (by linarith)
  rcases lt_or_gt_of_ne hne with hLU | hLU
  · exact injective_collocNode kind hLU N
  · intro a b hab
    rw [collocNode_scale kind (x₀ - r) (x₀ + r) N a,
      collocNode_scale kind (x₀ - r) (x₀ + r) N b] at hab
    have hd : ((x₀ + r) - (x₀ - r)) / 2 ≠ 0 := fun hz ↦ hr (by linarith)
    have href : collocNode kind (-1) 1 N a = collocNode kind (-1) 1 N b := by
      have h2 := mul_left_cancel₀ hd (add_right_cancel hab)
      linarith
    exact injective_collocNode kind (by norm_num : (-1 : ℝ) < 1) N href

private theorem injective_askGrid1D (kind : CollocKind) (x₀ : ℝ) {r : ℝ} (hr : r ≠ 0)
    (m : ℕ) : Function.Injective (askGrid1D kind x₀ r m) :=
  injective_collocGrid_of_ne_zero kind x₀ hr (2 * m)

private theorem rat_smul_mulVec {ι R : Type*} [Fintype ι] [NormedRing R] [NormedAlgebra ℚ R]
    (q : ℚ) (M : Matrix ι ι R) (v : ι → R) : (q • M) *ᵥ v = q • (M *ᵥ v) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply, Algebra.smul_def,
    mul_assoc, ← Finset.mul_sum]

private theorem exp_mulVec_of_eigenvector {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [NormedCommRing R] [NormedAlgebra ℚ R] [CompleteSpace R]
    (K : Matrix ι ι R) {v : ι → R} {μ : R} (hv : K *ᵥ v = μ • v) (t : R) :
    NormedSpace.exp (t • K) *ᵥ v = NormedSpace.exp (μ * t) • v := by
  have hpow : ∀ k : ℕ, (t • K) ^ k *ᵥ v = (μ * t) ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, hv, smul_smul,
        Matrix.mulVec_smul, ih, smul_smul, pow_succ]
      congr 1
      ring
  let L : Matrix ι ι R →+ (ι → R) :=
    { toFun := fun M ↦ M *ᵥ v
      map_zero' := Matrix.zero_mulVec v
      map_add' := fun M N ↦ Matrix.add_mulVec M N v }
  have hL_cont : Continuous (fun M : Matrix ι ι R ↦ M *ᵥ v) :=
    continuous_id.matrix_mulVec continuous_const
  have hL := (hasSum_matrix_exp_series (t • K)).map L hL_cont
  have hterm : ∀ n : ℕ, L (((n.factorial : ℚ)⁻¹ : ℚ) • (t • K) ^ n) =
      (((n.factorial : ℚ)⁻¹ : ℚ) • (μ * t) ^ n) • v := by
    intro n
    change (((n.factorial : ℚ)⁻¹ : ℚ) • (t • K) ^ n) *ᵥ v = _
    rw [rat_smul_mulVec, hpow n]
    ext i
    rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      Algebra.smul_def, Algebra.smul_def, mul_assoc]
  have hscalar : HasSum (fun n : ℕ ↦ (((n.factorial : ℚ)⁻¹ : ℚ) • (μ * t) ^ n) • v)
      (NormedSpace.exp (μ * t) • v) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (μ * t)).smul_const v
  have hL' : HasSum (fun n : ℕ ↦ L (((n.factorial : ℚ)⁻¹ : ℚ) • (t • K) ^ n))
      (L (NormedSpace.exp (t • K))) := hL
  exact hL'.unique (hscalar.congr_fun hterm)

/-- **1D linear ODE collocation exactness**: for `f(x) = μ * x` and `1 ≤ m`, `r ≠ 0`, ASK on
any `(2 * m + 1)`-point Gauss–Lobatto grid recovers the exact flow `x₀ * Real.exp (μ * dt)`
without spatial error. -/
theorem askStepEval1D_linear_exact (kind : CollocKind) (μ x₀ : ℝ) {r : ℝ} (hr : r ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) (dt : ℝ) :
    askStepEval1D kind (fun x ↦ μ * x) id x₀ r m dt = x₀ * Real.exp (μ * dt) := by
  have hξ := injective_askGrid1D kind x₀ hr m
  have hKξ : askLocalGen1D kind (fun x ↦ μ * x) x₀ r m *ᵥ askGrid1D kind x₀ r m =
      μ • askGrid1D kind x₀ r m := by
    ext i
    have hp := koopmanMat1D_mulVec_eval_poly (fun x ↦ μ * x) hξ (Polynomial.X)
      (by simp only [Polynomial.natDegree_X]; omega) i
    simpa only [askLocalGen1D_def, Polynomial.eval_X, Polynomial.derivative_X,
      Polynomial.eval_one, mul_one, Pi.smul_apply, smul_eq_mul] using hp
  have hexp := exp_mulVec_of_eigenvector (askLocalGen1D kind (fun x ↦ μ * x) x₀ r m) hKξ dt
  have hval := congrFun hexp (midIdx1D m)
  rw [← Real.exp_eq_exp_ℝ] at hval
  change (NormedSpace.exp (dt • askLocalGen1D kind (fun x ↦ μ * x) x₀ r m) *ᵥ
      askGrid1D kind x₀ r m) (midIdx1D m) = _
  rw [hval, Pi.smul_apply, smul_eq_mul, askGrid1D_def, midIdx1D_def,
    collocNode_mid kind x₀ r hm, mul_comm]

/-- **Non-diagonalizable nilpotent Koopman generator on constant flow**: for `f(x) = 1` on
`[x₀ - r, x₀ + r]` (`r ≠ 0`, `1 ≤ m`), the local discretized generator has complex spectrum `{0}`,
admits no invertible complex eigenvector factorization `K_ℂ * V = V * Matrix.diagonal lam`
(showing `IsUnit V.det` is non-vacuous in `askSingleEval_eq_exp_mulVec`), while `askStepEval1D`
still reproduces the exact translation `x₀ + dt`. -/
theorem askLocalGen1D_const_non_diag_and_exact (kind : CollocKind) (x₀ : ℝ) {r : ℝ}
    (hr : r ≠ 0) {m : ℕ} (hm : 1 ≤ m) (dt : ℝ) :
    (∀ lam ∈ spectrum ℂ ((askLocalGen1D kind (fun _ ↦ 1) x₀ r m).map Complex.ofReal), lam = 0) ∧
      (¬ ∃ (V : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℂ) (lam : Fin (2 * m + 1) → ℂ),
        IsUnit V.det ∧
          (askLocalGen1D kind (fun _ ↦ 1) x₀ r m).map Complex.ofReal * V =
            V * Matrix.diagonal lam) ∧
      askStepEval1D kind (fun _ ↦ 1) id x₀ r m dt = x₀ + dt := by
  have hξ := injective_askGrid1D kind x₀ hr m
  let K := askLocalGen1D kind (fun _ ↦ 1) x₀ r m
  have hK_eq : K = diffMatrix1D (askGrid1D kind x₀ r m) := by
    ext i j
    simp [K, askLocalGen1D_def, koopmanMat1D_apply]
  have hnilp : K ^ (2 * m + 1) = 0 := by
    rw [hK_eq]
    exact diffMatrix1D_pow_eq_zero hξ
  have heig0 : ∀ {lam : ℂ} {v : Fin (2 * m + 1) → ℂ}, v ≠ 0 →
      K.map Complex.ofReal *ᵥ v = lam • v → lam = 0 := by
    intro lam v hv0 hv
    have hpow : ∀ k : ℕ, (K.map Complex.ofReal) ^ k *ᵥ v = lam ^ k • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, ih, smul_smul,
          pow_succ, mul_comm lam]
    have hk0 : (K.map Complex.ofReal) ^ (2 * m + 1) = 0 := by
      change (Complex.ofRealHom.mapMatrix K) ^ (2 * m + 1) = 0
      rw [← map_pow, hnilp, map_zero]
    have hpow0 := hpow (2 * m + 1)
    rw [hk0, Matrix.zero_mulVec] at hpow0
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
    have hi0 := congrFun hpow0 i
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hi0 ⊢
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hi0.symm).resolve_right hi)
  have hKξ : K *ᵥ askGrid1D kind x₀ r m = fun _ ↦ 1 := by
    ext i
    have hp := koopmanMat1D_mulVec_eval_poly (fun _ ↦ 1) hξ Polynomial.X
      (by simp only [Polynomial.natDegree_X]; omega) i
    simpa only [K, askLocalGen1D_def, Polynomial.eval_X, Polynomial.derivative_X,
      Polynomial.eval_one, mul_one] using hp
  refine ⟨?_, ?_, ?_⟩
  · intro lam hlam
    obtain ⟨v, hv0, hv⟩ :=
      (mem_spectrum_iff_exists_eigenvector (K.map Complex.ofReal) lam).mp hlam
    exact heig0 hv0 hv
  · rintro ⟨V, lam, hV, hdiag⟩
    have hlam0 : lam = 0 := by
      ext j
      let vj : Fin (2 * m + 1) → ℂ := fun i ↦ V i j
      have hvj0 : vj ≠ 0 := fun hzero ↦
        hV.ne_zero (Matrix.det_eq_zero_of_column_eq_zero j (fun i ↦ congrFun hzero i))
      have hvj : K.map Complex.ofReal *ᵥ vj = lam j • vj := by
        ext i
        have h := congrFun (congrFun hdiag i) j
        simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, vj,
          Finset.sum_ite_eq', smul_eq_mul, mul_comm] using h
      exact heig0 hvj0 hvj
    have hKV0 : K.map Complex.ofReal * V = 0 := by
      have hdiag0 : Matrix.diagonal lam = 0 := by rw [hlam0]; simp
      rw [hdiag, hdiag0, Matrix.mul_zero]
    have hK0 : K.map Complex.ofReal = 0 := by
      rw [← Matrix.mul_one (K.map Complex.ofReal), ← Matrix.mul_nonsing_inv V hV,
        ← Matrix.mul_assoc, hKV0, Matrix.zero_mul]
    have hK0' : K = 0 := by
      ext i j; exact Complex.ofReal_eq_zero.mp (congrFun (congrFun hK0 i) j)
    have h1 : (K *ᵥ askGrid1D kind x₀ r m) 0 = 0 := by simp [hK0']
    rw [hKξ] at h1
    norm_num at h1
  · have hK1 : K *ᵥ (fun _ ↦ 1) = 0 := by
      ext i
      rw [hK_eq]
      simp only [Matrix.mulVec, dotProduct, mul_one, sum_diffMatrix1D_row hξ i]
      rfl
    have h1 : (dt • K) *ᵥ askGrid1D kind x₀ r m = fun _ ↦ dt := by
      rw [Matrix.smul_mulVec, hKξ]; ext i; simp [mul_one]
    have h2 : (dt • K) ^ 2 *ᵥ askGrid1D kind x₀ r m = 0 := by
      have hKdt : K *ᵥ (fun _ ↦ dt) = 0 := by
        have hfun : (fun _ : Fin (2 * m + 1) ↦ dt) = dt • (fun _ ↦ 1) := by ext _; simp
        rw [hfun, Matrix.mulVec_smul, hK1, smul_zero]
      rw [pow_two, ← Matrix.mulVec_mulVec, h1, Matrix.smul_mulVec, hKdt, smul_zero]
    have hpow2 : ∀ k ≥ 2, (dt • K) ^ k *ᵥ askGrid1D kind x₀ r m = 0 := by
      intro k hk
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      rw [pow_add, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_zero]
    let L : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ →+ (Fin (2 * m + 1) → ℝ) :=
      { toFun := fun M ↦ M *ᵥ askGrid1D kind x₀ r m
        map_zero' := Matrix.zero_mulVec _
        map_add' := fun M N ↦ Matrix.add_mulVec M N _ }
    have hL_cont : Continuous
        (fun M : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ ↦ M *ᵥ askGrid1D kind x₀ r m) :=
      continuous_id.matrix_mulVec continuous_const
    have hL := (hasSum_matrix_exp_series (dt • K)).map L hL_cont
    have htail : ∀ n ∉ ({0, 1} : Finset ℕ),
        L (((n.factorial : ℚ)⁻¹ : ℚ) • (dt • K) ^ n) = 0 := by
      intro n hn
      have hn2 : 2 ≤ n := by simp at hn; omega
      change (((n.factorial : ℚ)⁻¹ : ℚ) • (dt • K) ^ n) *ᵥ askGrid1D kind x₀ r m = 0
      rw [rat_smul_mulVec, hpow2 n hn2, smul_zero]
    have hexp_vec : NormedSpace.exp (dt • K) *ᵥ askGrid1D kind x₀ r m =
        askGrid1D kind x₀ r m + fun _ ↦ dt := by
      change L (NormedSpace.exp (dt • K)) = _
      rw [← hL.tsum_eq]
      dsimp only [Function.comp_apply]
      rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ)) htail, Finset.sum_pair (by decide)]
      simp only [L, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Nat.factorial_zero, Nat.cast_one,
        inv_one, pow_zero, one_smul, Matrix.one_mulVec, Nat.factorial_one, pow_one,
        Matrix.smul_mulVec, hKξ]
      ext i; simp
    have hmid := congrFun hexp_vec (midIdx1D m)
    simpa only [askStepEval1D, id_eq, ← askGrid1D_def, Pi.add_apply, askGrid1D_def,
      midIdx1D_def, collocNode_mid kind x₀ r hm] using hmid

/-- **Dynamic `3 × 3` adaptive witness (`d = 1, m = 1`, `N = 2`)**: for `x' = -x`, Chebyshev nodes
on `[c - 1, c + 1]` admit an explicit invertible Vandermonde eigenvector matrix `V` with
eigenvalues `0, -1, -2`, `askStepEval1D` equals `(askSingleEval V lam ...).re = c * exp(-dt)`,
and running `askRun1D` with `γ = 1`, checkpoints `τ k = k` (`n = 2`), `x₀ = 1` triggers domain
updates at both checkpoints (`decompCount = 3 > 1`) and returns `exp(-3)`. -/
theorem askRun1D_neg_id_adaptive_witness :
    (∀ c : ℝ,
      let ξ := askGrid1D .chebyshevLobatto c 1 1
      let V : Matrix (Fin 3) (Fin 3) ℂ := (Matrix.vandermonde ξ).map Complex.ofReal
      let lam : Fin 3 → ℂ := fun j ↦ -((j.val : ℝ) : ℂ)
      IsUnit V.det ∧
        (askLocalGen1D .chebyshevLobatto (fun x ↦ -x) c 1 1).map Complex.ofReal * V =
          V * Matrix.diagonal lam ∧
        ∀ dt : ℝ, (askSingleEval V lam ξ (midIdx1D 1) dt).re = c * Real.exp (-dt)) ∧
      (let s := askRunSteps (fun (c : Fin 1 → ℝ) dt _ ↦
            askStepEval1D .chebyshevLobatto (fun x ↦ -x) id (c 0) 1 1 dt)
          (fun _ ↦ 1) 1 (fun k ↦ (k : ℝ)) 2 (fun _ ↦ 1);
        1 < s.decompCount ∧ s.decompCount = 3 ∧
          askRun1D .chebyshevLobatto (fun x ↦ -x) 1 1 1 (fun k ↦ (k : ℝ)) 2 1 3 =
            Real.exp (-3)) := by
  refine ⟨fun c ↦ ?_, ?_⟩
  · dsimp only
    have hξ := injective_askGrid1D .chebyshevLobatto c one_ne_zero 1
    let ξ := askGrid1D .chebyshevLobatto c 1 1
    let V : Matrix (Fin 3) (Fin 3) ℂ := (Matrix.vandermonde ξ).map Complex.ofReal
    let lam : Fin 3 → ℂ := fun j ↦ -((j.val : ℝ) : ℂ)
    have hdet : IsUnit V.det := by
      have hdet_map : V.det = ((Matrix.vandermonde ξ).det : ℂ) :=
        (RingHom.map_det Complex.ofRealHom (Matrix.vandermonde ξ)).symm
      rw [hdet_map, isUnit_iff_ne_zero, Complex.ofReal_ne_zero]
      exact Matrix.det_vandermonde_ne_zero_iff.mpr hξ
    have hdiag : (askLocalGen1D .chebyshevLobatto (fun x ↦ -x) c 1 1).map Complex.ofReal * V =
        V * Matrix.diagonal lam := by
      ext i j
      have hp := koopmanMat1D_mulVec_eval_poly (fun x ↦ -x) hξ (Polynomial.X ^ j.val)
        (by rw [Polynomial.natDegree_X_pow]; omega) i
      have hp_eval : ∑ r : Fin 3,
          askLocalGen1D .chebyshevLobatto (fun x ↦ -x) c 1 1 i r * ξ r ^ j.val =
            (-ξ i) * ((j.val : ℝ) * ξ i ^ (j.val - 1)) := by
        simpa only [askLocalGen1D_def, Matrix.mulVec, dotProduct, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.derivative_X_pow, Polynomial.eval_mul,
          Polynomial.eval_natCast, Polynomial.eval_C] using hp
      have hp_eq : ∑ r : Fin 3,
          askLocalGen1D .chebyshevLobatto (fun x ↦ -x) c 1 1 i r * ξ r ^ j.val =
            -(j.val : ℝ) * ξ i ^ j.val := by
        rw [hp_eval]
        cases h : j.val with
        | zero => simp
        | succ k => simp only [Nat.add_sub_cancel]; ring
      have hpC := congrArg Complex.ofReal hp_eq
      rw [Matrix.mul_diagonal]
      simp only [Matrix.mul_apply, Matrix.map_apply, V, Matrix.vandermonde_apply, lam,
        Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_natCast,
        Complex.ofReal_pow, neg_mul] at hpC ⊢
      rw [hpC]
      ring
    refine ⟨hdet, hdiag, fun dt ↦ ?_⟩
    change (askSingleEval V lam (fun j ↦ id (ξ j)) (midIdx1D 1) dt).re = _
    rw [← askStepEval1D_eq_askSingleEval_re .chebyshevLobatto (fun x ↦ -x) id c 1 1 hdiag hdet dt]
    have hf : (fun x : ℝ ↦ -x) = fun x ↦ (-1 : ℝ) * x := by ext x; ring
    rw [hf, askStepEval1D_linear_exact .chebyshevLobatto (-1) c one_ne_zero le_rfl dt]
    simp [Real.exp_neg]
  · dsimp only
    let evalNeg : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) :=
      fun c dt _ ↦ askStepEval1D .chebyshevLobatto (fun x ↦ -x) id (c 0) 1 1 dt
    have heval : ∀ c dt : ℝ,
        askStepEval1D .chebyshevLobatto (fun x ↦ -x) id c 1 1 dt = c * Real.exp (-dt) := by
      intro c dt
      have hf : (fun x : ℝ ↦ -x) = fun x ↦ (-1 : ℝ) * x := by ext x; ring
      rw [hf, askStepEval1D_linear_exact .chebyshevLobatto (-1) c one_ne_zero le_rfl dt]
      ring_nf
    have hstep1 : askStep evalNeg (fun _ ↦ 1) 1 (1 : ℝ) (askInitState fun _ ↦ 1) =
        ⟨1, fun _ ↦ Real.exp (-1), fun _ ↦ Real.exp (-1), 2⟩ := by
      have hne : evalNeg (fun _ ↦ 1) (1 - 0) ≠ fun _ ↦ 1 := by
        intro h; have h0 := congrFun h 0; simp only [evalNeg, heval, sub_zero, one_mul] at h0
        have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
        linarith
      rw [askStep_eq_update_of_gamma_one evalNeg (fun _ ↦ 1) 1 (askInitState fun _ ↦ 1) hne]
      have hx : evalNeg (askInitState (d := 1) fun _ ↦ 1).center
          (1 - (askInitState (d := 1) fun _ ↦ 1).baseTime) = fun _ ↦ Real.exp (-1) := by
        ext _; simp [evalNeg, heval, askInitState]
      rw [hx]; rfl
    have hstep2 : askStep evalNeg (fun _ ↦ 1) 1 (2 : ℝ)
        (⟨1, fun _ ↦ Real.exp (-1), fun _ ↦ Real.exp (-1), 2⟩ : AskState 1) =
        ⟨2, fun _ ↦ Real.exp (-2), fun _ ↦ Real.exp (-2), 3⟩ := by
      have hne : evalNeg (fun _ ↦ Real.exp (-1)) (2 - 1) ≠ fun _ ↦ Real.exp (-1) := by
        intro h; have h0 := congrFun h 0; simp only [evalNeg, heval] at h0
        have hlt : Real.exp (-1) * Real.exp (-(2 - 1)) < Real.exp (-1) := by
          rw [← Real.exp_add]; exact Real.exp_lt_exp.mpr (by norm_num)
        linarith
      rw [askStep_eq_update_of_gamma_one evalNeg (fun _ ↦ 1) 2
        (⟨1, fun _ ↦ Real.exp (-1), fun _ ↦ Real.exp (-1), 2⟩ : AskState 1) hne]
      dsimp only
      have hx : evalNeg (fun _ ↦ Real.exp (-1)) (2 - 1) = fun _ ↦ Real.exp (-2) := by
        ext _; simp only [evalNeg, heval, ← Real.exp_add]; congr 1; norm_num
      rw [hx]
    have hrun2 : askRunSteps evalNeg (fun _ ↦ 1) 1 (fun k ↦ (k : ℝ)) 2 (fun _ ↦ 1) =
        ⟨2, fun _ ↦ Real.exp (-2), fun _ ↦ Real.exp (-2), 3⟩ := by
      rw [askRunSteps, askRunSteps, askRunSteps]; norm_num only; rw [hstep1, hstep2]
    refine ⟨by rw [hrun2]; norm_num, by rw [hrun2], ?_⟩
    rw [askRun1D_def, askRun_def]
    change evalNeg (askRunSteps evalNeg (fun _ ↦ 1) 1 (fun k ↦ (k : ℝ)) 2 (fun _ ↦ 1)).center
        (3 - (askRunSteps evalNeg (fun _ ↦ 1) 1 (fun k ↦ (k : ℝ)) 2 (fun _ ↦ 1)).baseTime) 0 =
      Real.exp (-3)
    rw [hrun2]
    simp only [evalNeg, heval, ← Real.exp_add]
    congr 1; norm_num

/-- **Explicit `4 × 4` conjugate-pair eigenbasis for 2D planar rotation**: for
`f(x₁, x₂) = (-x₂, x₁)` on the `N = 1` Chebyshev–Lobatto grid `[-1, 1]²`, `koopmanGen2D` admits an
invertible `4 × 4` eigenvector matrix `V` with eigenvalues `(0, i, -i, 0)` paired under
`σ = Equiv.swap (0, 1) (1, 0)`, yielding strictly real `askVecEval` trajectories on a non-real
spectrum. -/
theorem koopmanGen2D_rot_conj_eigenpairs :
    let ξ := collocNode .chebyshevLobatto (-1) 1 1
    let K₂ := koopmanGen2D (fun x : Fin 2 → ℝ ↦ ![-x 1, x 0]) ξ ξ
    let V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.of fun p b ↦
        if b = (0, 0) then 1
        else if b = (0, 1) then (ξ p.2 : ℂ) + Complex.I * (ξ p.1 : ℂ)
        else if b = (1, 0) then (ξ p.2 : ℂ) - Complex.I * (ξ p.1 : ℂ)
        else ((ξ p.2 * ξ p.1 : ℝ) : ℂ)
    let lam : (Fin 2 × Fin 2) → ℂ := fun b ↦
      if b = (0, 1) then Complex.I else if b = (1, 0) then -Complex.I else 0
    let σ : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2) := Equiv.swap (0, 1) (1, 0)
    IsUnit V.det ∧
      K₂.map Complex.ofReal * V = V * Matrix.diagonal lam ∧
      (∀ b, lam (σ b) = star (lam b)) ∧
      (∀ p b, V p (σ b) = star (V p b)) ∧
      ∀ (GΞ : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ) p₀ (t : ℝ) l,
        (askVecEval V lam GΞ p₀ t l).im = 0 := by
  dsimp only
  let ξ := collocNode .chebyshevLobatto (-1) 1 1
  let K₂ := koopmanGen2D (fun x : Fin 2 → ℝ ↦ ![-x 1, x 0]) ξ ξ
  let V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun p b ↦
      if b = (0, 0) then 1
      else if b = (0, 1) then (ξ p.2 : ℂ) + Complex.I * (ξ p.1 : ℂ)
      else if b = (1, 0) then (ξ p.2 : ℂ) - Complex.I * (ξ p.1 : ℂ)
      else ((ξ p.2 * ξ p.1 : ℝ) : ℂ)
  let lam : (Fin 2 × Fin 2) → ℂ := fun b ↦
    if b = (0, 1) then Complex.I else if b = (1, 0) then -Complex.I else 0
  let σ : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2) := Equiv.swap (0, 1) (1, 0)
  have hξ0 : ξ 0 = -1 := collocNode_zero .chebyshevLobatto (-1) 1 1
  have hξ1 : ξ 1 = 1 := collocNode_last .chebyshevLobatto (-1) 1 (le_rfl)
  have hξ_inj : Function.Injective ξ := injective_collocNode .chebyshevLobatto (by norm_num) 1
  let W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun a p ↦
      if a = (0, 0) then (1 / 4 : ℂ)
      else if a = (0, 1) then ((ξ p.2 : ℂ) - Complex.I * (ξ p.1 : ℂ)) / 8
      else if a = (1, 0) then ((ξ p.2 : ℂ) + Complex.I * (ξ p.1 : ℂ)) / 8
      else ((ξ p.2 * ξ p.1 : ℝ) : ℂ) / 4
  have hWV : W * V = 1 := by
    ext a b
    rcases a, b with ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      · apply Complex.ext <;>
          simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, W, V, hξ0, hξ1] <;>
          norm_num
  have hV_unit : IsUnit V.det := by
    have hdet : W.det * V.det = 1 := by
      rw [← Matrix.det_mul, hWV, Matrix.det_one]
    exact isUnit_iff_exists_inv'.mpr ⟨W.det, hdet⟩
  have hK1 : K₂ *ᵥ (fun _ ↦ 1) = 0 := by
    ext ⟨j, i⟩
    have hp := koopmanGen2D_mulVec_eval_poly (fun x : Fin 2 → ℝ ↦ ![-x 1, x 0])
      hξ_inj hξ_inj 1 1 (by simp) (by simp) i j
    simpa [K₂, Matrix.vec, Matrix.mulVec, dotProduct] using hp
  have hKx : K₂ *ᵥ (fun p ↦ ξ p.2) = fun p ↦ -ξ p.1 := by
    ext ⟨j, i⟩
    have hp := koopmanGen2D_mulVec_eval_poly (fun x : Fin 2 → ℝ ↦ ![-x 1, x 0])
      hξ_inj hξ_inj Polynomial.X 1 (by simp) (by simp) i j
    simpa [K₂, Matrix.vec, Matrix.mulVec, dotProduct] using hp
  have hKy : K₂ *ᵥ (fun p ↦ ξ p.1) = fun p ↦ ξ p.2 := by
    ext ⟨j, i⟩
    have hp := koopmanGen2D_mulVec_eval_poly (fun x : Fin 2 → ℝ ↦ ![-x 1, x 0])
      hξ_inj hξ_inj 1 Polynomial.X (by simp) (by simp) i j
    simpa [K₂, Matrix.vec, Matrix.mulVec, dotProduct] using hp
  have hKxy : K₂ *ᵥ (fun p ↦ ξ p.2 * ξ p.1) = 0 := by
    ext ⟨j, i⟩
    have hp := koopmanGen2D_mulVec_eval_poly (fun x : Fin 2 → ℝ ↦ ![-x 1, x 0])
      hξ_inj hξ_inj Polynomial.X Polynomial.X (by simp) (by simp) i j
    have hsq : -(ξ j * ξ j) + ξ i * ξ i = 0 := by
      fin_cases i <;> fin_cases j <;> simp [hξ0, hξ1]
    simpa [K₂, Matrix.vec, Matrix.mulVec, dotProduct, Polynomial.derivative_X,
      Polynomial.eval_X, Polynomial.eval_one, mul_one, hsq] using hp
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> decide
  have hdiag : K₂.map Complex.ofReal * V = V * Matrix.diagonal lam := by
    ext p ⟨b₁, b₂⟩
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Matrix.map_apply]
    rcases hfin2 b₁ with rfl | rfl <;> rcases hfin2 b₂ with rfl | rfl
    · have hp := congrArg Complex.ofReal (congrFun hK1 p)
      have hv00 : V p (0, 0) = 1 := rfl; have hl00 : lam (0, 0) = 0 := rfl
      rw [hv00, hl00, mul_zero]
      simpa [V, Matrix.mulVec, dotProduct] using hp
    · have hx := congrArg Complex.ofReal (congrFun hKx p)
      have hy := congrArg Complex.ofReal (congrFun hKy p)
      simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul,
        Complex.ofReal_neg] at hx hy ⊢
      calc
        ∑ r : Fin 2 × Fin 2, (K₂ p r : ℂ) * V r (0, 1)
            = ∑ r : Fin 2 × Fin 2, (K₂ p r : ℂ) * ((ξ r.2 : ℂ) + Complex.I * (ξ r.1 : ℂ)) := by
                refine Finset.sum_congr rfl fun r _ ↦ rfl
        _ = (∑ r : Fin 2 × Fin 2, (K₂ p r : ℂ) * (ξ r.2 : ℂ)) +
              Complex.I * ∑ r : Fin 2 × Fin 2, (K₂ p r : ℂ) * (ξ r.1 : ℂ) := by
                simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1
                exact Finset.sum_congr rfl fun r _ ↦ by ring
        _ = -(ξ p.1 : ℂ) + Complex.I * (ξ p.2 : ℂ) := by rw [hx, hy]
        _ = V p (0, 1) * lam (0, 1) := by
              have hv01 : V p (0, 1) = (ξ p.2 : ℂ) + Complex.I * (ξ p.1 : ℂ) := rfl
              have hl01 : lam (0, 1) = Complex.I := rfl; rw [hv01, hl01]
              apply Complex.ext <;> simp
    · have hx := congrArg Complex.ofReal (congrFun hKx p)
      have hy := congrArg Complex.ofReal (congrFun hKy p)
      simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul,
        Complex.ofReal_neg] at hx hy ⊢
      calc
        ∑ r : Fin 2 × Fin 2, (K₂ p r : ℂ) * V r (1, 0)
            = ∑ r : Fin 2 × Fin 2, (K₂ p r : ℂ) * ((ξ r.2 : ℂ) - Complex.I * (ξ r.1 : ℂ)) := by
                refine Finset.sum_congr rfl fun r _ ↦ rfl
        _ = (∑ r : Fin 2 × Fin 2, (K₂ p r : ℂ) * (ξ r.2 : ℂ)) -
              Complex.I * ∑ r : Fin 2 × Fin 2, (K₂ p r : ℂ) * (ξ r.1 : ℂ) := by
                simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; congr 1
                exact Finset.sum_congr rfl fun r _ ↦ by ring
        _ = -(ξ p.1 : ℂ) - Complex.I * (ξ p.2 : ℂ) := by rw [hx, hy]
        _ = V p (1, 0) * lam (1, 0) := by
              have hv10 : V p (1, 0) = (ξ p.2 : ℂ) - Complex.I * (ξ p.1 : ℂ) := rfl
              have hl10 : lam (1, 0) = -Complex.I := rfl; rw [hv10, hl10]
              apply Complex.ext <;> simp
    · have hp := congrArg Complex.ofReal (congrFun hKxy p)
      have hl11 : lam (1, 1) = 0 := rfl; rw [hl11, mul_zero]
      simpa [V, Matrix.mulVec, dotProduct] using hp
  have hσ00 : σ (0, 0) = (0, 0) := by decide
  have hσ01 : σ (0, 1) = (1, 0) := by decide
  have hσ10 : σ (1, 0) = (0, 1) := by decide
  have hσ11 : σ (1, 1) = (1, 1) := by decide
  refine ⟨hV_unit, hdiag, ?_, ?_, fun GΞ p₀ t l ↦ askVecEval_im_eq_zero K₂ hdiag hV_unit GΞ p₀ t l⟩
  · intro ⟨b₁, b₂⟩
    rcases hfin2 b₁ with rfl | rfl <;> rcases hfin2 b₂ with rfl | rfl <;>
      (first | rw [hσ00] | rw [hσ01] | rw [hσ10] | rw [hσ11]) <;> apply Complex.ext <;> simp
  · intro p ⟨b₁, b₂⟩
    rcases hfin2 b₁ with rfl | rfl <;> rcases hfin2 b₂ with rfl | rfl <;>
      (first | rw [hσ00] | rw [hσ01] | rw [hσ10] | rw [hσ11]) <;> apply Complex.ext <;> simp

/-- **2D planar rotation exactness (`f(x₁, x₂) = (-x₂, x₁)`)**: for any `1 ≤ m` and `r 0, r 1 ≠ 0`,
`askStepEval2D` reproduces the exact harmonic rotation flow
`![x₀ 0 * cos dt - x₀ 1 * sin dt, x₀ 0 * sin dt + x₀ 1 * cos dt]`. -/
theorem askStepEval2D_rot_exact (kind : CollocKind) (x₀ r : Fin 2 → ℝ)
    (hr0 : r 0 ≠ 0) (hr1 : r 1 ≠ 0) {m : ℕ} (hm : 1 ≤ m) (dt : ℝ) :
    askStepEval2D kind (fun x ↦ ![-x 1, x 0]) x₀ r m dt =
      ![x₀ 0 * Real.cos dt - x₀ 1 * Real.sin dt, x₀ 0 * Real.sin dt + x₀ 1 * Real.cos dt] := by
  let ξ := collocNode kind (x₀ 0 - r 0) (x₀ 0 + r 0) (2 * m)
  let η := collocNode kind (x₀ 1 - r 1) (x₀ 1 + r 1) (2 * m)
  have hξ := injective_collocGrid_of_ne_zero kind (x₀ 0) hr0 (2 * m)
  have hη := injective_collocGrid_of_ne_zero kind (x₀ 1) hr1 (2 * m)
  let K₂ := askLocalGen2D kind (fun x : Fin 2 → ℝ ↦ ![-x 1, x 0]) x₀ r m
  let u₁ : (Fin (2 * m + 1) × Fin (2 * m + 1)) → ℝ := fun p ↦ ξ p.2
  let u₂ : (Fin (2 * m + 1) × Fin (2 * m + 1)) → ℝ := fun p ↦ η p.1
  have hKu₁ : K₂ *ᵥ u₁ = -u₂ := by
    ext ⟨j, i⟩
    have hp := koopmanGen2D_mulVec_eval_poly (fun x : Fin 2 → ℝ ↦ ![-x 1, x 0])
      hξ hη Polynomial.X 1 (by simp only [Polynomial.natDegree_X]; omega)
      (by simp only [Polynomial.natDegree_one]; omega) i j
    simpa [K₂, askLocalGen2D, ξ, η, u₁, u₂, Matrix.vec, Matrix.mulVec, dotProduct] using hp
  have hKu₂ : K₂ *ᵥ u₂ = u₁ := by
    ext ⟨j, i⟩
    have hp := koopmanGen2D_mulVec_eval_poly (fun x : Fin 2 → ℝ ↦ ![-x 1, x 0])
      hξ hη 1 Polynomial.X (by simp only [Polynomial.natDegree_one]; omega)
      (by simp only [Polynomial.natDegree_X]; omega) i j
    simpa [K₂, askLocalGen2D, ξ, η, u₁, u₂, Matrix.vec, Matrix.mulVec, dotProduct] using hp
  let w : (Fin (2 * m + 1) × Fin (2 * m + 1)) → ℂ := fun p ↦ (u₁ p : ℂ) + Complex.I * (u₂ p : ℂ)
  have hKw : K₂.map Complex.ofReal *ᵥ w = Complex.I • w := by
    ext p
    have hx := congrArg Complex.ofReal (congrFun hKu₁ p)
    have hy := congrArg Complex.ofReal (congrFun hKu₂ p)
    simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Pi.neg_apply,
      Complex.ofReal_neg] at hx hy ⊢
    calc
      ∑ r : Fin (2 * m + 1) × Fin (2 * m + 1), (K₂ p r : ℂ) * w r
          = (∑ r, (K₂ p r : ℂ) * (u₁ r : ℂ)) + Complex.I * ∑ r, (K₂ p r : ℂ) * (u₂ r : ℂ) := by
              simp only [w, mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1
              exact Finset.sum_congr rfl fun r _ ↦ by ring
      _ = -(u₂ p : ℂ) + Complex.I * (u₁ p : ℂ) := by rw [hx, hy]
      _ = Complex.I * w p := by
            simp only [w]; rw [mul_add, ← mul_assoc, Complex.I_mul_I]; ring
  have hexp := exp_mulVec_of_eigenvector (K₂.map Complex.ofReal) hKw (dt : ℂ)
  have hmid := congrFun hexp (midIdx2D m)
  rw [← map_ofReal_exp dt K₂, ← Complex.exp_eq_exp_ℂ] at hmid
  have hlhs : ((NormedSpace.exp (dt • K₂)).map Complex.ofReal *ᵥ w) (midIdx2D m) =
      (((NormedSpace.exp (dt • K₂) *ᵥ u₁) (midIdx2D m) : ℂ) +
        Complex.I * ((NormedSpace.exp (dt • K₂) *ᵥ u₂) (midIdx2D m) : ℂ)) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, w, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul]
    congr 1; exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hrhs : (Complex.exp (Complex.I * (dt : ℂ)) • w) (midIdx2D m) =
      ((x₀ 0 * Real.cos dt - x₀ 1 * Real.sin dt : ℝ) : ℂ) +
        Complex.I * ((x₀ 0 * Real.sin dt + x₀ 1 * Real.cos dt : ℝ) : ℂ) := by
    have hu1_mid : u₁ (midIdx2D m) = x₀ 0 := by
      simp [u₁, ξ, midIdx2D_def, midIdx1D_def, collocNode_mid kind _ _ hm]
    have hu2_mid : u₂ (midIdx2D m) = x₀ 1 := by
      simp [u₂, η, midIdx2D_def, midIdx1D_def, collocNode_mid kind _ _ hm]
    rw [Pi.smul_apply, smul_eq_mul, mul_comm Complex.I (dt : ℂ), Complex.exp_ofReal_mul_I]
    simp only [w, hu1_mid, hu2_mid]
    apply Complex.ext <;> simp <;> ring
  rw [hlhs, hrhs] at hmid
  have hre := congrArg Complex.re hmid; have him := congrArg Complex.im hmid
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, Complex.ofReal_im, sub_zero, add_zero, Complex.add_im, Complex.mul_im, one_mul,
    zero_add] at hre him
  ext l
  fin_cases l
  · simpa [askStepEval2D, K₂, askGridVec2D, u₁, ξ] using hre
  · simpa [askStepEval2D, K₂, askGridVec2D, u₂, η] using him

end Witnesses

end Papers.arxiv_2202_09501
