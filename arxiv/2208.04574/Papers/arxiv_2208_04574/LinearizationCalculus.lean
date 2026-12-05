module

/- Source paper provenance: adapted from Ionel-Dumitrel Ghiba, Mircea Birsan, and Patrizio Neff,
"A linear isotropic Cosserat shell model including terms up to O(h^5). Existence and uniqueness",
arXiv:2208.04574 (https://arxiv.org/abs/2208.04574), dedicated to the public domain under
CC0 1.0 (http://creativecommons.org/publicdomain/zero/1.0/). -/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2208_04574.ShellGeometry

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Lie-Algebra Exponential Calculus, Nonlinear Koiter Measures, and Exact Linearizations

Exact linearization of the Cosserat shell strain and curvature measures, nonlinear Koiter membrane
and bending tensors with frame-indifference, `NormedSpace.exp` calculus on `SO(3)`, and Gauss /
Weingarten derivative identities
(`linear-models.tex`, Sections 2.4, 3.1, and Appendix A).

## Main declarations

- **Exponential & Frobenius calculus**: `exp_anti_mem_specialOrthogonalGroup`,
  `exp_smul_anti_mem_specialOrthogonalGroup`, `hasDerivAt_exp_smul_anti_zero`,
  `hasDerivAt_transpose_exp_smul_anti_zero`, `hasDerivAt_matrix_frobenius_iff_entrywise`.
- **Nonlinear Koiter measures (Section 2.4)**: `nonlinKoiterMetricChange`,
  `nonlinKoiterMetricChange_eq_sub_firstFundForm`, `nonlinKoiterMetricChange_isSymm`,
  `nonlinKoiterMetricChange_rigidMotion`, `nonlinKoiterBendingStrain`,
  `nonlinKoiterBendingStrain_eq_sub_secondFundFormMat`, `nonlinKoiterBendingStrain_isSymm`,
  `nonlinKoiterBendingStrain_rigidMotion`.
- **Section 3.1 exact linearizations**: `hasDerivAt_gradSurfaceMat_add_smul_zero`,
  `hasDerivAt_relDefGrad_zero`, `hasDerivAt_nonlinStrain_zero`, `hasDerivAt_nonlinCurv_zero`,
  `hasDerivAt_nonlinMetricChange_zero`, `hasDerivAt_nonlinTransverseShear_zero`,
  `hasDerivAt_nonlinBendingStrain_zero`, `hasDerivAt_nonlinKoiterMetricChange_zero`.
- **Covariant components & Gauss/Weingarten identities**: `covariantComponents`,
  `covariantComponents_basis_recon`, `contraVec_eq_sum_invFirstFundForm`,
  `christoffelSecond_eq_dotProduct_contraVec`,
  `christoffelSecond_eq_neg_dotProduct_fderiv_contraVec`,
  `gradN0_eq_neg_gradSurfaceMat_mul_weingartenMap`, `fderiv_unitNormal_eq_sum_weingartenMap`,
  `fderiv_unitNormal_eq_sum_secondFundFormMat`,
  `fderiv_contraVec_eq_sum_christoffel_add_weingartenMap`.

## Source correspondence

- `linear-models.tex` (`arXiv:2208.04574v1`, CC0 1.0):
  Section 2.4 (lines 518–522), Section 3.1 (lines 534–763, `\eqref{equ1}`–`\eqref{equ12,5}`),
  and Appendix A Gauss/Weingarten identities (lines 1564–1585).

## Formalization Notes

- `\eqref{equ3}` (line 739) writes `u` for `v`, and line 746 has a stray `]`.
- Line 1580 writes `-\sum_{\beta=1,2} b_\beta^\gamma a_\gamma` with mismatched indices instead of
  `-\sum_{\gamma=1,2} b_\alpha^\gamma a_\gamma`.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_04574

open Matrix
open scoped ContDiff Matrix InnerProductSpace Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Operator-Norm Exponential Helpers (Bridged via Real Entries) -/

section OpExponentialHelpers

open scoped Matrix.Norms.Operator

private def opEntryCLM {m n : ℕ} (i : Fin m) (j : Fin n) : Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      rw [one_mul]
      exact Matrix.norm_apply_le_linfty_opNorm M i j

private def opAntiCLM : ℝ³ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun q ↦ anti (WithLp.ofLp q)
      map_add' := fun p q ↦ by simp [map_add]
      map_smul' := fun c q ↦ by simp [map_smul] }
    2
    fun q ↦ by
      change ‖anti (WithLp.ofLp q)‖ ≤ 2 * ‖q‖
      rw [Matrix.linfty_opNorm_def]
      have hq : ∀ i : Fin 3, ‖WithLp.ofLp q i‖₊ ≤ ‖q‖₊ := fun i ↦ PiLp.nnNorm_apply_le q i
      have hrow : ∀ i : Fin 3, ∑ j : Fin 3, ‖anti (WithLp.ofLp q) i j‖₊ ≤ 2 * ‖q‖₊ := by
        intro i
        fin_cases i <;>
          simp only [Fin.sum_univ_three, anti_apply, nnNorm_zero, nnNorm_neg, zero_add, add_zero]
        · exact (add_le_add (hq 2) (hq 1)).trans_eq (two_mul _).symm
        · exact (add_le_add (hq 2) (hq 0)).trans_eq (two_mul _).symm
        · exact (add_le_add (hq 1) (hq 0)).trans_eq (two_mul _).symm
      have hsup : (Finset.univ.sup fun i : Fin 3 ↦
          ∑ j : Fin 3, ‖anti (WithLp.ofLp q) i j‖₊) ≤ 2 * ‖q‖₊ :=
        Finset.sup_le fun i _ ↦ hrow i
      exact_mod_cast hsup

private lemma op_hasDerivAt_exp_smul_entry (M : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • M) i j) (M i j) 0 := by
  have hmat : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • M)) M 0 := by
    refine (hasDerivAt_exp_smul_const M (0 : ℝ)).congr_deriv ?_
    rw [zero_smul, NormedSpace.exp_zero, one_mul]
  exact (hasDerivAt_matrix_iff_entrywise.mp hmat) i j

private def opExpFDerivCLM (ϑ : ℝ² → ℝ³) (x : ℝ²) (t : ℝ) (i j : Fin 3) : ℝ² →L[ℝ] ℝ :=
  (opEntryCLM i j).comp
    ((fderiv ℝ (NormedSpace.exp : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
      (t • anti (WithLp.ofLp (ϑ x)))).comp
      (t • (opAntiCLM.comp (fderiv ℝ ϑ x))))

private def opExpFDerivDir (ϑ : ℝ² → ℝ³) (x : ℝ²) (t : ℝ) (α : Fin 2) (i j : Fin 3) : ℝ :=
  ((fderiv ℝ (NormedSpace.exp : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (t • anti (WithLp.ofLp (ϑ x)))).comp
    (opAntiCLM.comp (fderiv ℝ ϑ x))) (EuclideanSpace.single α 1) i j

private lemma opExpFDerivCLM_apply_single (ϑ : ℝ² → ℝ³) (x : ℝ²) (t : ℝ) (α : Fin 2)
    (i j : Fin 3) :
    opExpFDerivCLM ϑ x t i j (EuclideanSpace.single α 1) = t * opExpFDerivDir ϑ x t α i j := by
  dsimp only [opExpFDerivCLM, opExpFDerivDir, opEntryCLM]
  change (fderiv ℝ (NormedSpace.exp : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
      (t • anti (WithLp.ofLp (ϑ x)))
      ((t • (opAntiCLM.comp (fderiv ℝ ϑ x))) (EuclideanSpace.single α 1))) i j =
    t * (fderiv ℝ (NormedSpace.exp : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
      (t • anti (WithLp.ofLp (ϑ x)))
      ((opAntiCLM.comp (fderiv ℝ ϑ x)) (EuclideanSpace.single α 1))) i j
  rw [FunLike.coe_smul, Pi.smul_apply, map_smul, Matrix.smul_apply, smul_eq_mul]

private lemma opExpFDerivDir_zero (ϑ : ℝ² → ℝ³) (x : ℝ²) (α : Fin 2) (i j : Fin 3) :
    opExpFDerivDir ϑ x 0 α i j =
      anti (WithLp.ofLp (fderiv ℝ ϑ x (EuclideanSpace.single α 1))) i j := by
  have hf0 : fderiv ℝ (NormedSpace.exp : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) 0 =
      1 := (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Matrix (Fin 3) (Fin 3) ℝ)).fderiv
  dsimp only [opExpFDerivDir]
  rw [zero_smul, hf0]
  rfl

private lemma continuousAt_opExpFDerivDir (ϑ : ℝ² → ℝ³) (x : ℝ²) (α : Fin 2) (i j : Fin 3) :
    ContinuousAt (fun t : ℝ ↦ opExpFDerivDir ϑ x t α i j) 0 := by
  have hcont_fderiv : Continuous (fderiv ℝ
      (NormedSpace.exp : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)) :=
    (NormedSpace.contDiff_exp ℝ (k := 1)).continuous_fderiv one_ne_zero
  have hs : ContinuousAt (fun t : ℝ ↦ t • anti (WithLp.ofLp (ϑ x))) 0 :=
    (continuous_id.smul continuous_const).continuousAt
  have hcomp := (hcont_fderiv.continuousAt.comp hs).clm_apply
    (continuousAt_const : ContinuousAt
      (fun _ : ℝ ↦ (opAntiCLM.comp (fderiv ℝ ϑ x)) (EuclideanSpace.single α 1)) 0)
  exact (opEntryCLM i j).continuous.continuousAt.comp hcomp

private lemma op_hasFDerivAt_exp_smul_anti_entry {ϑ : ℝ² → ℝ³} {x : ℝ²}
    (hϑ : DifferentiableAt ℝ ϑ x) (t : ℝ) (i j : Fin 3) :
    HasFDerivAt (fun q ↦ NormedSpace.exp (t • anti (WithLp.ofLp (ϑ q))) i j)
      (opExpFDerivCLM ϑ x t i j) x := by
  let A : ℝ² → Matrix (Fin 3) (Fin 3) ℝ := fun q ↦ anti (WithLp.ofLp (ϑ q))
  let dA : ℝ² →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ := opAntiCLM.comp (fderiv ℝ ϑ x)
  have hexp_diff : HasFDerivAt
      (NormedSpace.exp : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
      (fderiv ℝ NormedSpace.exp (t • A x)) (t • A x) :=
    ((NormedSpace.exp_analytic (𝕂 := ℝ) (t • A x)).differentiableAt).hasFDerivAt
  have hA_diff : HasFDerivAt A dA x := opAntiCLM.hasFDerivAt.comp x hϑ.hasFDerivAt
  have htA : HasFDerivAt (fun q ↦ t • A q) (t • dA) x := hA_diff.const_smul t
  exact (opEntryCLM i j).hasFDerivAt.comp x (hexp_diff.comp x htA)

end OpExponentialHelpers

/-! ### 2. Frobenius Exponential Calculus and `SO(3)` -/

section ExponentialCalculus

open scoped Matrix.Norms.Frobenius

private def frobEntryCLM {m n : ℕ} (i : Fin m) (j : Fin n) : Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      rw [one_mul]
      exact Matrix.norm_apply_le_frobenius_norm M i j

private def frobOfCLM {m n : ℕ} : (Fin m → Fin n → ℝ) →L[ℝ] Matrix (Fin m) (Fin n) ℝ :=
  LinearMap.mkContinuous
    { toFun := Matrix.of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (m * n : ℕ)
    fun f ↦ by
      change ‖Matrix.of f‖ ≤ ((m * n : ℕ) : ℝ) * ‖f‖
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hle : ∀ i : Fin m, ∀ j : Fin n, ‖f i j‖ ^ (2 : ℝ) ≤ ‖f‖ ^ 2 := fun i j ↦ by
        have hij : ‖f i j‖ ≤ ‖f‖ := (norm_le_pi_norm (f i) j).trans (norm_le_pi_norm f i)
        simpa only [Real.rpow_two] using pow_le_pow_left₀ (norm_nonneg _) hij 2
      calc ∑ i : Fin m, ∑ j : Fin n, ‖Matrix.of f i j‖ ^ (2 : ℝ)
          ≤ ∑ _i : Fin m, ∑ _j : Fin n, ‖f‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hle i j
        _ = ((m * n : ℕ) : ℝ) * ‖f‖ ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
        _ ≤ (((m * n : ℕ) : ℝ) * ‖f‖) ^ 2 := by
            rw [mul_pow]
            have h1 : ((m * n : ℕ) : ℝ) ≤ ((m * n : ℕ) : ℝ) ^ 2 := by
              have hk : (m * n : ℕ) ≤ (m * n) ^ 2 := Nat.le_self_pow (by norm_num) (m * n)
              exact_mod_cast hk
            exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

/-- A matrix-valued curve is differentiable at `s` with derivative `A'` under the Frobenius norm
if and only if every entry curve `t ↦ A t i j` has derivative `A' i j` at `s`. -/
theorem hasDerivAt_matrix_frobenius_iff_entrywise {m n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin n) ℝ} {A' : Matrix (Fin m) (Fin n) ℝ} {s : ℝ} :
    HasDerivAt A A' s ↔ ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) s := by
  refine ⟨fun hA i j ↦ (frobEntryCLM i j).hasFDerivAt.comp_hasDerivAt s hA, fun h_entry ↦ ?_⟩
  have hpi : HasDerivAt (fun t i j ↦ A t i j) (fun i j ↦ A' i j) s :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ h_entry i j
  exact frobOfCLM.hasFDerivAt.comp_hasDerivAt s hpi

private lemma hasFDerivAt_matrix_frob_of_entrywise {m n : ℕ}
    {A : ℝ² → Matrix (Fin m) (Fin n) ℝ} {L : Fin m → Fin n → (ℝ² →L[ℝ] ℝ)} {x : ℝ²}
    (h_entry : ∀ i j, HasFDerivAt (fun q ↦ A q i j) (L i j) x) :
    HasFDerivAt A (frobOfCLM.comp (ContinuousLinearMap.pi fun i ↦
      ContinuousLinearMap.pi fun j ↦ L i j)) x :=
  frobOfCLM.hasFDerivAt.comp x
    (hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦ h_entry i j)

private def matMulBL (l m n : ℕ) :
    Matrix (Fin l) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin n) ℝ →L[ℝ] Matrix (Fin l) (Fin n) ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun A ↦
        { toFun := fun B ↦ A * B
          map_add' := fun B₁ B₂ ↦ Matrix.mul_add A B₁ B₂
          map_smul' := fun c B ↦ Matrix.mul_smul A c B }
      map_add' := fun A₁ A₂ ↦ by ext B i j; simp [Matrix.add_mul]
      map_smul' := fun c A ↦ by ext B i j; simp [Matrix.smul_mul] }
    1
    fun A B ↦ by
      change ‖A * B‖ ≤ 1 * ‖A‖ * ‖B‖
      rw [one_mul]
      exact Matrix.frobenius_norm_mul A B

private def matMulRightCLM (l m n : ℕ) (B : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin l) (Fin m) ℝ →L[ℝ] Matrix (Fin l) (Fin n) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A * B
      map_add' := fun A₁ A₂ ↦ Matrix.add_mul A₁ A₂ B
      map_smul' := fun c A ↦ Matrix.smul_mul c A B }
    ‖B‖
    fun A ↦ by
      change ‖A * B‖ ≤ ‖B‖ * ‖A‖
      rw [mul_comm]
      exact Matrix.frobenius_norm_mul A B

private def transposeCLM (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin m) ℝ :=
  LinearMap.mkContinuous
    { toFun := Matrix.transpose
      map_add' := fun A B ↦ Matrix.transpose_add A B
      map_smul' := fun c A ↦ Matrix.transpose_smul c A }
    1
    fun A ↦ by
      change ‖Aᵀ‖ ≤ 1 * ‖A‖
      rw [one_mul, Matrix.frobenius_norm_transpose]

private def appendZeroCLM : Matrix (Fin 3) (Fin 2) ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.mkContinuous
    { toFun := appendZero
      map_add' := appendZero_add
      map_smul' := appendZero_smul }
    1
    fun M ↦ by
      change ‖appendZero M‖ ≤ 1 * ‖M‖
      rw [one_mul, frobenius_norm_appendZero]

private def axlCLM : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.mkContinuous axl 1 fun A ↦ by
    change ‖axl A‖ ≤ 1 * ‖A‖
    rw [one_mul]
    have hle : ∀ i : Fin 3, ‖axl A i‖ ≤ ‖A‖ := fun i ↦ by
      fin_cases i <;>
        simpa [axl_apply, norm_neg] using
          (Matrix.norm_apply_le_frobenius_norm A _ _ : ‖A _ _‖ ≤ ‖A‖)
    exact pi_norm_le_iff_of_nonneg (norm_nonneg A) |>.mpr hle

private def vecMulMatBL (m n : ℕ) :
    (Fin m → ℝ) →L[ℝ] Matrix (Fin m) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) :=
  LinearMap.mkContinuous₂
    { toFun := fun v ↦
        { toFun := fun M ↦ v ᵥ* M
          map_add' := fun M₁ M₂ ↦ by
            ext j; simp [Matrix.vecMul, dotProduct, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c M ↦ by
            ext j; simp [Matrix.vecMul, dotProduct, mul_left_comm, Finset.mul_sum] }
      map_add' := fun v₁ v₂ ↦ by ext M j; simp [Matrix.add_vecMul]
      map_smul' := fun c v ↦ by ext M j; simp [Matrix.smul_vecMul] }
    (m : ℕ)
    fun v M ↦ by
      change ‖v ᵥ* M‖ ≤ (m : ℝ) * ‖v‖ * ‖M‖
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      calc ‖(v ᵥ* M) j‖
          = |∑ i : Fin m, v i * M i j| := rfl
        _ ≤ ∑ i : Fin m, |v i| * |M i j| := by
            simpa only [abs_mul] using
              Finset.abs_sum_le_sum_abs (fun i : Fin m ↦ v i * M i j) Finset.univ
        _ ≤ ∑ _i : Fin m, ‖v‖ * ‖M‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact mul_le_mul (norm_le_pi_norm v i)
              (Matrix.norm_apply_le_frobenius_norm M i j) (abs_nonneg _) (norm_nonneg v)
        _ = (m : ℝ) * ‖v‖ * ‖M‖ := by simp [mul_assoc]

private def crossBL : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ³ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)
          map_add' := fun v w ↦ by ext k; fin_cases k <;> simp [cross_apply] <;> ring
          map_smul' := fun c v ↦ by ext k; fin_cases k <;> simp [cross_apply] }
      map_add' := fun u₁ u₂ ↦ by ext v k; fin_cases k <;> simp [cross_apply]
      map_smul' := fun c u ↦ by ext v k; fin_cases k <;> simp [cross_apply] }
    1
    fun u v ↦ by
      have hsq : ‖WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          cross_dot_cross]
        have hu : WithLp.ofLp u ⬝ᵥ WithLp.ofLp u = ‖u‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        have hv : WithLp.ofLp v ⬝ᵥ WithLp.ofLp v = ‖v‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        have hvu : WithLp.ofLp v ⬝ᵥ WithLp.ofLp u = WithLp.ofLp u ⬝ᵥ WithLp.ofLp v :=
          dotProduct_comm _ _
        rw [hu, hv, hvu]
        nlinarith [sq_nonneg (WithLp.ofLp u ⬝ᵥ WithLp.ofLp v)]
      have hle : ‖WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)‖ ≤ ‖u‖ * ‖v‖ := by
        nlinarith [norm_nonneg (WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)),
          mul_nonneg (norm_nonneg u) (norm_nonneg v)]
      change ‖WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)‖ ≤ 1 * ‖u‖ * ‖v‖
      rwa [one_mul]

private lemma hasDerivAt_zero_mul_continuousAt_real {f : ℝ → ℝ} (hf : ContinuousAt f 0) :
    HasDerivAt (fun t : ℝ ↦ t * f t) (f 0) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hsub : (fun t : ℝ ↦ (0 + t) * f (0 + t) - 0 * f 0 - t • f 0) =
      fun t ↦ t * (f t - f 0) := by
    funext t; simp only [zero_add, zero_mul, sub_zero, smul_eq_mul, mul_sub]
  rw [hsub]
  have hlim : Filter.Tendsto (fun t : ℝ ↦ |f t - f 0|) (𝓝 0) (𝓝 0) := by
    simpa only [sub_self, abs_zero] using (hf.tendsto.sub_const (f 0)).abs
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.tendsto_nhds.mp hlim c hc] with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm c |t|]
  exact mul_le_mul_of_nonneg_left ht.le (abs_nonneg t)

private lemma hasDerivAt_zero_smul_continuousAt {F : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hF : ContinuousAt F 0) :
    HasDerivAt (fun t : ℝ ↦ t • F t) (F 0) 0 := by
  refine hasDerivAt_matrix_frobenius_iff_entrywise.mpr fun i j ↦ ?_
  exact hasDerivAt_zero_mul_continuousAt_real ((frobEntryCLM i j).continuous.continuousAt.comp hF)

/-- For every `q : Fin 3 → ℝ`, `NormedSpace.exp (anti q)` lies in `SO(3)`. -/
theorem exp_anti_mem_specialOrthogonalGroup (q : Fin 3 → ℝ) :
    NormedSpace.exp (anti q) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hT : (NormedSpace.exp (anti q))ᵀ = NormedSpace.exp (-anti q) := by
    rw [← Matrix.exp_transpose, anti_isSkew]
  have h1 : NormedSpace.exp (anti q) * (NormedSpace.exp (anti q))ᵀ = 1 := by
    rw [hT, ← Matrix.exp_add_of_commute _ _ (Commute.refl (anti q)).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  have hdet : (NormedSpace.exp (anti q)).det = 1 := by
    rw [Matrix.det_exp, trace_anti, NormedSpace.exp_zero]
  exact ⟨(Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr h1, hdet⟩

/-- For every `t : ℝ` and `q : Fin 3 → ℝ`, `NormedSpace.exp (t • anti q)` lies in `SO(3)`. -/
theorem exp_smul_anti_mem_specialOrthogonalGroup (t : ℝ) (q : Fin 3 → ℝ) :
    NormedSpace.exp (t • anti q) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  simpa only [← map_smul] using exp_anti_mem_specialOrthogonalGroup (t • q)

/-- At `t = 0`, `t ↦ NormedSpace.exp (t • anti q)` has derivative `anti q`. -/
theorem hasDerivAt_exp_smul_anti_zero (q : Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • anti q)) (anti q) 0 :=
  hasDerivAt_matrix_frobenius_iff_entrywise.mpr (op_hasDerivAt_exp_smul_entry (anti q))

/-- At `t = 0`, `t ↦ (NormedSpace.exp (t • anti q))ᵀ` has derivative `-anti q`. -/
theorem hasDerivAt_transpose_exp_smul_anti_zero (q : Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ ↦ (NormedSpace.exp (t • anti q))ᵀ) (-anti q) 0 := by
  have hd := (transposeCLM 3 3).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_anti_zero q)
  refine hd.congr_deriv ?_
  change (anti q)ᵀ = -anti q
  exact anti_isSkew q

end ExponentialCalculus

/-! ### 3. Nonlinear Koiter Measures (Section 2.4) -/

section NonlinearKoiterMeasures

open scoped Matrix.Norms.Frobenius

/-- Nonlinear Koiter change-of-metric tensor `\mathcal{G}_{\mathrm{Koiter}}`. -/
def nonlinKoiterMetricChange (y₀ m : ℝ² → ℝ³) (x : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • ((gradSurfaceMat m x)ᵀ * gradSurfaceMat m x - ParametricSurface.firstFundForm y₀ x)

theorem nonlinKoiterMetricChange_def (y₀ m : ℝ² → ℝ³) (x : ℝ²) :
    nonlinKoiterMetricChange y₀ m x = (1 / 2 : ℝ) •
      ((gradSurfaceMat m x)ᵀ * gradSurfaceMat m x - ParametricSurface.firstFundForm y₀ x) := by rfl

@[simp, grind =]
theorem nonlinKoiterMetricChange_apply (y₀ m : ℝ² → ℝ³) (x : ℝ²) (α β : Fin 2) :
    nonlinKoiterMetricChange y₀ m x α β = (1 / 2 : ℝ) *
      (((gradSurfaceMat m x)ᵀ * gradSurfaceMat m x) α β -
        ParametricSurface.firstFundForm y₀ x α β) := by rfl

/-- `nonlinKoiterMetricChange y₀ m x = (1 / 2) • (I_m(x) - I_{y₀}(x))`. -/
theorem nonlinKoiterMetricChange_eq_sub_firstFundForm (y₀ m : ℝ² → ℝ³) (x : ℝ²) :
    nonlinKoiterMetricChange y₀ m x =
      (1 / 2 : ℝ) • (ParametricSurface.firstFundForm m x -
        ParametricSurface.firstFundForm y₀ x) := by
  rw [nonlinKoiterMetricChange_def, transpose_gradSurfaceMat_mul_gradSurfaceMat]

/-- The nonlinear Koiter change-of-metric tensor is always symmetric. -/
theorem nonlinKoiterMetricChange_isSymm (y₀ m : ℝ² → ℝ³) (x : ℝ²) :
    (nonlinKoiterMetricChange y₀ m x).IsSymm := by
  rw [nonlinKoiterMetricChange_eq_sub_firstFundForm]
  exact ((ParametricSurface.firstFundForm_isSymm m x).sub
    (ParametricSurface.firstFundForm_isSymm y₀ x)).smul _

/-- At `m = y₀`, the nonlinear Koiter change-of-metric tensor vanishes. -/
@[simp, grind =]
theorem nonlinKoiterMetricChange_self (y₀ : ℝ² → ℝ³) (x : ℝ²) :
    nonlinKoiterMetricChange y₀ y₀ x = 0 := by
  rw [nonlinKoiterMetricChange_eq_sub_firstFundForm, sub_self, smul_zero]

private def orthIsometry {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) : ℝ³ ≃ₗᵢ[ℝ] ℝ³ where
  toFun u := WithLp.toLp 2 (Q *ᵥ WithLp.ofLp u)
  invFun u := WithLp.toLp 2 (Qᵀ *ᵥ WithLp.ofLp u)
  left_inv u := by
    have h : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hQ
    ext i; simp [Matrix.mulVec_mulVec, h]
  right_inv u := by
    have h : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hQ
    ext i; simp [Matrix.mulVec_mulVec, h]
  map_add' u v := by
    ext i
    change (Q *ᵥ (WithLp.ofLp u + WithLp.ofLp v)) i =
      (Q *ᵥ WithLp.ofLp u) i + (Q *ᵥ WithLp.ofLp v) i
    rw [Matrix.mulVec_add, Pi.add_apply]
  map_smul' c u := by ext i; simp [Matrix.mulVec_smul]
  norm_map' u := by
    have h : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hQ
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    simp only [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change (Q *ᵥ WithLp.ofLp u) ⬝ᵥ (Q *ᵥ WithLp.ofLp u) = WithLp.ofLp u ⬝ᵥ WithLp.ofLp u
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

private lemma orthIsometry_preserves_cross {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u v : ℝ³) :
    WithLp.toLp 2 (WithLp.ofLp (orthIsometry hQ.1 u) ⨯₃ WithLp.ofLp (orthIsometry hQ.1 v)) =
      orthIsometry hQ.1 (WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)) := by
  have hQ_orth : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hQ.1
  have hQ_orth2 : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hQ.1
  have hQ_det : Q.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hQ).2
  ext i
  change ((Q *ᵥ WithLp.ofLp u) ⨯₃ (Q *ᵥ WithLp.ofLp v)) i =
    (Q *ᵥ (WithLp.ofLp u ⨯₃ WithLp.ofLp v)) i
  have hdet_eq : ∀ w : Fin 3 → ℝ,
      (Q *ᵥ w) ⬝ᵥ ((Q *ᵥ WithLp.ofLp u) ⨯₃ (Q *ᵥ WithLp.ofLp v)) =
        (Q *ᵥ w) ⬝ᵥ (Q *ᵥ (WithLp.ofLp u ⨯₃ WithLp.ofLp v)) := by
    intro w
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      appendCol (Matrix.of fun r c ↦ if c = 0 then WithLp.ofLp u r else WithLp.ofLp v r) w
    have hM_det : M.det = w ⬝ᵥ (WithLp.ofLp u ⨯₃ WithLp.ofLp v) := by
      rw [Matrix.det_fin_three, vec3_dotProduct, cross_apply]
      simp only [M, appendCol_apply, Matrix.of_apply]
      norm_num; ring
    have hQM : Q * M =
        appendCol (Matrix.of fun r c ↦
          if c = 0 then (Q *ᵥ WithLp.ofLp u) r else (Q *ᵥ WithLp.ofLp v) r) (Q *ᵥ w) := by
      ext r c; fin_cases c <;> simp [M, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hQM_det : (Q * M).det =
        (Q *ᵥ w) ⬝ᵥ ((Q *ᵥ WithLp.ofLp u) ⨯₃ (Q *ᵥ WithLp.ofLp v)) := by
      rw [hQM, Matrix.det_fin_three, vec3_dotProduct, cross_apply]
      simp only [appendCol_apply, Matrix.of_apply]
      norm_num; ring
    rw [← hQM_det, Matrix.det_mul, hQ_det, one_mul, hM_det]
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ_orth,
      Matrix.one_mulVec]
  have hbasis := hdet_eq (Qᵀ *ᵥ Pi.single i 1)
  rw [Matrix.mulVec_mulVec, hQ_orth2, Matrix.one_mulVec] at hbasis
  simpa only [single_dotProduct, one_mul] using hbasis

private lemma gradSurfaceMat_rigidMotion (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (c : ℝ³) (m : ℝ² → ℝ³) (x : ℝ²) :
    gradSurfaceMat (fun q ↦ WithLp.toLp 2 (Q *ᵥ WithLp.ofLp (m q)) + c) x =
      Q * gradSurfaceMat m x := by
  have hfun : (fun q ↦ WithLp.toLp 2 (Q *ᵥ WithLp.ofLp (m q)) + c) =
      fun q ↦ (orthIsometry hQ ∘ m) q + c := rfl
  ext i α
  rw [hfun, gradSurfaceMat_apply, ParametricSurface.paramTangent_add_const,
    ParametricSurface.paramTangent_comp_isometry]
  simp [orthIsometry, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Frame-indifference of `nonlinKoiterMetricChange` under rigid motions `m ↦ Q m + c`
with `Q ∈ O(3)`. -/
theorem nonlinKoiterMetricChange_rigidMotion {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (c : ℝ³) (y₀ m : ℝ² → ℝ³) (x : ℝ²) :
    nonlinKoiterMetricChange y₀ (fun q ↦ WithLp.toLp 2 (Q *ᵥ WithLp.ofLp (m q)) + c) x =
      nonlinKoiterMetricChange y₀ m x := by
  have hfun : (fun q ↦ WithLp.toLp 2 (Q *ᵥ WithLp.ofLp (m q)) + c) =
      fun q ↦ (orthIsometry hQ ∘ m) q + c := rfl
  rw [nonlinKoiterMetricChange_eq_sub_firstFundForm, hfun,
    ParametricSurface.firstFundForm_add_const,
    ParametricSurface.firstFundForm_comp_isometry (orthIsometry hQ) m x,
    ← nonlinKoiterMetricChange_eq_sub_firstFundForm]

/-- Nonlinear Koiter bending strain tensor `\mathcal{R}_{\mathrm{Koiter}}`. -/
def nonlinKoiterBendingStrain (y₀ m : ℝ² → ℝ³) (x : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  -(gradSurfaceMat m x)ᵀ * gradN0 m x - ParametricSurface.secondFundFormMat y₀ x

theorem nonlinKoiterBendingStrain_def (y₀ m : ℝ² → ℝ³) (x : ℝ²) :
    nonlinKoiterBendingStrain y₀ m x =
      -(gradSurfaceMat m x)ᵀ * gradN0 m x - ParametricSurface.secondFundFormMat y₀ x := by rfl

@[simp, grind =]
theorem nonlinKoiterBendingStrain_apply (y₀ m : ℝ² → ℝ³) (x : ℝ²) (α β : Fin 2) :
    nonlinKoiterBendingStrain y₀ m x α β =
      (-(gradSurfaceMat m x)ᵀ * gradN0 m x) α β -
        ParametricSurface.secondFundFormMat y₀ x α β := by rfl

/-- At a `C²` regular point of `m`, `nonlinKoiterBendingStrain y₀ m x = II_m(x) - II_{y₀}(x)`. -/
theorem nonlinKoiterBendingStrain_eq_sub_secondFundFormMat {y₀ m : ℝ² → ℝ³} {x : ℝ²}
    (hm : ContDiffAt ℝ 2 m x) (hnc : ParametricSurface.normalCross m x ≠ 0) :
    nonlinKoiterBendingStrain y₀ m x =
      ParametricSurface.secondFundFormMat m x - ParametricSurface.secondFundFormMat y₀ x := by
  rw [nonlinKoiterBendingStrain_def, Matrix.neg_mul,
    transpose_gradSurfaceMat_mul_gradN0 hm hnc]

/-- At a `C²` regular point of `y₀` and `m`, `nonlinKoiterBendingStrain y₀ m x` is symmetric. -/
theorem nonlinKoiterBendingStrain_isSymm {y₀ m : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : ContDiffAt ℝ 2 y₀ x) (hm : ContDiffAt ℝ 2 m x)
    (hnc : ParametricSurface.normalCross m x ≠ 0) :
    (nonlinKoiterBendingStrain y₀ m x).IsSymm := by
  rw [nonlinKoiterBendingStrain_eq_sub_secondFundFormMat hm hnc]
  exact (ParametricSurface.secondFundFormMat_isSymm hm).sub
    (ParametricSurface.secondFundFormMat_isSymm hy0)

/-- At a `C²` regular point of `y₀`, `nonlinKoiterBendingStrain y₀ y₀ x = 0`. -/
theorem nonlinKoiterBendingStrain_self {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : ContDiffAt ℝ 2 y₀ x) (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    nonlinKoiterBendingStrain y₀ y₀ x = 0 := by
  rw [nonlinKoiterBendingStrain_eq_sub_secondFundFormMat hy0 hnc, sub_self]

/-- Frame-indifference of `nonlinKoiterBendingStrain` under proper rigid motions `m ↦ Q m + c`
with `Q ∈ SO(3)`. -/
theorem nonlinKoiterBendingStrain_rigidMotion {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (c : ℝ³) (y₀ m : ℝ² → ℝ³) (x : ℝ²) :
    nonlinKoiterBendingStrain y₀ (fun q ↦ WithLp.toLp 2 (Q *ᵥ WithLp.ofLp (m q)) + c) x =
      nonlinKoiterBendingStrain y₀ m x := by
  let m' : ℝ² → ℝ³ := fun q ↦ WithLp.toLp 2 (Q *ᵥ WithLp.ofLp (m q)) + c
  have hQ_mem : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp hQ).1
  have hQ_orth : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hQ_mem
  have hm' : gradSurfaceMat m' x = Q * gradSurfaceMat m x :=
    gradSurfaceMat_rigidMotion Q hQ_mem c m x
  have hn' : ParametricSurface.unitNormal m' =
      orthIsometry hQ_mem ∘ ParametricSurface.unitNormal m := by
    funext q
    change ParametricSurface.unitNormal (fun r ↦ (orthIsometry hQ_mem ∘ m) r + c) q = _
    rw [ParametricSurface.unitNormal_add_const,
      ParametricSurface.unitNormal_comp_isometry (orthIsometry hQ_mem)
        (orthIsometry_preserves_cross hQ) m q]
    rfl
  have hgradN : gradN0 m' x = Q * gradN0 m x := by
    rw [gradN0_eq_gradSurfaceMat_unitNormal, gradN0_eq_gradSurfaceMat_unitNormal, hn']
    have hfun : (orthIsometry hQ_mem ∘ ParametricSurface.unitNormal m) =
        fun q ↦ WithLp.toLp 2 (Q *ᵥ WithLp.ofLp (ParametricSurface.unitNormal m q)) + 0 := by
      funext q; simp [orthIsometry]
    rw [hfun]
    exact gradSurfaceMat_rigidMotion Q hQ_mem 0 (ParametricSurface.unitNormal m) x
  rw [nonlinKoiterBendingStrain_def, nonlinKoiterBendingStrain_def, Matrix.neg_mul,
    Matrix.neg_mul, hm', hgradN, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Qᵀ Q (gradN0 m x), hQ_orth, Matrix.one_mul]

end NonlinearKoiterMeasures

/-! ### 4. Section 3.1 Exact Linearization at `t = 0` -/

section Section3Linearization

open scoped Matrix.Norms.Frobenius

private lemma gradSurfaceMat_add_smul {y₀ v : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : DifferentiableAt ℝ y₀ x) (hv : DifferentiableAt ℝ v x) (t : ℝ) :
    gradSurfaceMat (fun q ↦ y₀ q + t • v q) x =
      gradSurfaceMat y₀ x + t • gradSurfaceMat v x := by
  ext i α
  have hfd : fderiv ℝ (fun q ↦ y₀ q + t • v q) x = fderiv ℝ y₀ x + t • fderiv ℝ v x :=
    (hy0.hasFDerivAt.add (hv.hasFDerivAt.const_smul t)).fderiv
  simp [gradSurfaceMat_apply, ParametricSurface.paramTangent_def, hfd]

/-- At `t = 0`, `t ↦ gradSurfaceMat (y₀ + t • v) x` has derivative `gradSurfaceMat v x`. -/
theorem hasDerivAt_gradSurfaceMat_add_smul_zero {y₀ v : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : DifferentiableAt ℝ y₀ x) (hv : DifferentiableAt ℝ v x) :
    HasDerivAt (fun t : ℝ ↦ gradSurfaceMat (fun q ↦ y₀ q + t • v q) x)
      (gradSurfaceMat v x) 0 := by
  have hfun : (fun t : ℝ ↦ gradSurfaceMat (fun q ↦ y₀ q + t • v q) x) =
      fun t ↦ gradSurfaceMat y₀ x + t • gradSurfaceMat v x :=
    funext (gradSurfaceMat_add_smul hy0 hv)
  rw [hfun]
  have hd := ((hasDerivAt_id (0 : ℝ)).smul_const (gradSurfaceMat v x)).const_add
    (gradSurfaceMat y₀ x)
  exact hd.congr_deriv (one_smul ℝ (gradSurfaceMat v x))

/-- Exact linearization of the relative deformation gradient (`\eqref{equ1}`): at `t = 0`,
`t ↦ Q̄_tᵀ ∇m_t - ∇y₀` has derivative `∇v - anti ϑ ∇y₀`. -/
theorem hasDerivAt_relDefGrad_zero {y₀ v ϑ : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : DifferentiableAt ℝ y₀ x) (hv : DifferentiableAt ℝ v x) :
    HasDerivAt (fun t : ℝ ↦
        (NormedSpace.exp (t • anti (WithLp.ofLp (ϑ x))))ᵀ *
          gradSurfaceMat (fun q ↦ y₀ q + t • v q) x - gradSurfaceMat y₀ x)
      (gradSurfaceMat v x - anti (WithLp.ofLp (ϑ x)) * gradSurfaceMat y₀ x) 0 := by
  have hQ := hasDerivAt_transpose_exp_smul_anti_zero (WithLp.ofLp (ϑ x))
  have hm := hasDerivAt_gradSurfaceMat_add_smul_zero hy0 hv
  have hmul := (matMulBL 3 3 2).hasDerivAt_of_bilinear (fun _ ↦ hQ) (fun _ ↦ hm)
  have hsub := hmul.sub_const (gradSurfaceMat y₀ x)
  refine hsub.congr_deriv ?_
  simp only [matMulBL, LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk, zero_smul,
    add_zero, NormedSpace.exp_zero, Matrix.transpose_one, Matrix.one_mul, Matrix.neg_mul]
  change gradSurfaceMat v x + -(anti (WithLp.ofLp (ϑ x)) * gradSurfaceMat y₀ x) = _
  rw [sub_eq_add_neg]

/-- Exact linearization of the nonlinear shell strain tensor (`\eqref{equ2}`, `\eqref{ec10}`). -/
theorem hasDerivAt_nonlinStrain_zero {y₀ v ϑ : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : DifferentiableAt ℝ y₀ x) (hv : DifferentiableAt ℝ v x) :
    HasDerivAt (fun t : ℝ ↦
        nonlinStrain y₀ (fun q ↦ y₀ q + t • v q)
          (fun q ↦ NormedSpace.exp (t • anti (WithLp.ofLp (ϑ q)))) x)
      (linStrainMat (gradSurfaceMat y₀ x) (gradTheta0 y₀ x)⁻¹
        (gradSurfaceMat v x) (WithLp.ofLp (ϑ x))) 0 := by
  have hfn : (fun t : ℝ ↦ nonlinStrain y₀ (fun q ↦ y₀ q + t • v q)
        (fun q ↦ NormedSpace.exp (t • anti (WithLp.ofLp (ϑ q)))) x) =
      fun t ↦ (appendZero ((NormedSpace.exp (t • anti (WithLp.ofLp (ϑ x))))ᵀ *
          gradSurfaceMat (fun q ↦ y₀ q + t • v q) x - gradSurfaceMat y₀ x) +
        gradTheta0 y₀ x) * (gradTheta0 y₀ x)⁻¹ - 1 := by
    funext t
    have horth : (NormedSpace.exp (t • anti (WithLp.ofLp (ϑ x))))ᵀ *
        NormedSpace.exp (t • anti (WithLp.ofLp (ϑ x))) = 1 :=
      (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp
        ((Matrix.mem_specialOrthogonalGroup_iff.mp
          (exp_smul_anti_mem_specialOrthogonalGroup t (WithLp.ofLp (ϑ x)))).1)
    have hcol : (NormedSpace.exp (t • anti (WithLp.ofLp (ϑ x))))ᵀ *
          appendCol (gradSurfaceMat (fun q ↦ y₀ q + t • v q) x)
            (NormedSpace.exp (t • anti (WithLp.ofLp (ϑ x))) *ᵥ unitNormalVec y₀ x) =
        appendZero ((NormedSpace.exp (t • anti (WithLp.ofLp (ϑ x))))ᵀ *
            gradSurfaceMat (fun q ↦ y₀ q + t • v q) x - gradSurfaceMat y₀ x) +
          gradTheta0 y₀ x := by
      rw [mul_appendCol, Matrix.mulVec_mulVec, horth, Matrix.one_mulVec, gradTheta0_def]
      ext i j; fin_cases j <;> simp [appendCol_apply, appendZero_apply]
    rw [nonlinStrain_def, hcol]
  rw [hfn]
  have h1 := (appendZeroCLM.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_relDefGrad_zero (ϑ := ϑ) hy0 hv)).add_const (gradTheta0 y₀ x)
  have h2 := (matMulRightCLM 3 3 3 (gradTheta0 y₀ x)⁻¹).hasFDerivAt.comp_hasDerivAt 0 h1
  have hd := h2.sub_const 1
  refine hd.congr_deriv ?_
  rw [linStrainMat_def]; rfl

/-- Exact linearization of the nonlinear shell bending-curvature tensor (`\eqref{equ7}`). -/
theorem hasDerivAt_nonlinCurv_zero {y₀ ϑ : ℝ² → ℝ³} {x : ℝ²}
    (hϑ : DifferentiableAt ℝ ϑ x) :
    HasDerivAt (fun t : ℝ ↦
        nonlinCurv y₀ (fun q ↦ NormedSpace.exp (t • anti (WithLp.ofLp (ϑ q)))) x)
      (linCurvMat (gradTheta0 y₀ x)⁻¹ (gradSurfaceMat ϑ x)) 0 := by
  let Q : ℝ → ℝ² → Matrix (Fin 3) (Fin 3) ℝ :=
    fun t q ↦ NormedSpace.exp (t • anti (WithLp.ofLp (ϑ q)))
  have hcol : ∀ α : Fin 2, HasDerivAt (fun t : ℝ ↦
      (Q t x)ᵀ * fderiv ℝ (Q t) x (EuclideanSpace.single α 1))
      (anti (WithLp.ofLp (fderiv ℝ ϑ x (EuclideanSpace.single α 1)))) 0 := by
    intro α
    let F : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦
      (Q t x)ᵀ * Matrix.of (opExpFDerivDir ϑ x t α)
    have hF_cont : ContinuousAt F 0 := by
      have hQt : ContinuousAt (fun t ↦ (Q t x)ᵀ) 0 :=
        (hasDerivAt_transpose_exp_smul_anti_zero (WithLp.ofLp (ϑ x))).continuousAt
      have hM : ContinuousAt (fun t ↦ Matrix.of (opExpFDerivDir ϑ x t α)) 0 :=
        frobOfCLM.continuous.continuousAt.comp
          (continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
            continuousAt_opExpFDerivDir ϑ x α i j)
      exact (matMulBL 3 3 3).continuous₂.continuousAt.comp (hQt.prodMk hM)
    have hF0 : F 0 = anti (WithLp.ofLp (fderiv ℝ ϑ x (EuclideanSpace.single α 1))) := by
      have hM0 : Matrix.of (opExpFDerivDir ϑ x 0 α) =
          anti (WithLp.ofLp (fderiv ℝ ϑ x (EuclideanSpace.single α 1))) := by
        ext i j; exact opExpFDerivDir_zero ϑ x α i j
      simp [F, Q, zero_smul, NormedSpace.exp_zero, Matrix.transpose_one, hM0]
    have h_eq : (fun t : ℝ ↦ (Q t x)ᵀ * fderiv ℝ (Q t) x (EuclideanSpace.single α 1)) =
        fun t ↦ t • F t := by
      funext t
      have hfd : fderiv ℝ (Q t) x = frobOfCLM.comp (ContinuousLinearMap.pi fun i ↦
          ContinuousLinearMap.pi fun j ↦ opExpFDerivCLM ϑ x t i j) :=
        (hasFDerivAt_matrix_frob_of_entrywise fun i j ↦
          op_hasFDerivAt_exp_smul_anti_entry hϑ t i j).fderiv
      have hdir : fderiv ℝ (Q t) x (EuclideanSpace.single α 1) =
          t • Matrix.of (opExpFDerivDir ϑ x t α) := by
        rw [hfd]; ext i j
        change opExpFDerivCLM ϑ x t i j (EuclideanSpace.single α 1) = _
        rw [opExpFDerivCLM_apply_single]; rfl
      rw [hdir, Matrix.mul_smul]
    rw [h_eq, ← hF0]
    exact hasDerivAt_zero_smul_continuousAt hF_cont
  have haxl : ∀ α : Fin 2, HasDerivAt (fun t : ℝ ↦
      axl ((Q t x)ᵀ * fderiv ℝ (Q t) x (EuclideanSpace.single α 1)))
      (WithLp.ofLp (ParametricSurface.paramTangent ϑ x α)) 0 := fun α ↦ by
    have hd := axlCLM.hasFDerivAt.comp_hasDerivAt 0 (hcol α)
    refine hd.congr_deriv ?_
    change axl (anti (WithLp.ofLp (fderiv ℝ ϑ x (EuclideanSpace.single α 1)))) = _
    rw [axl_anti, ParametricSurface.paramTangent_def]
  have hmat : HasDerivAt (fun t : ℝ ↦ Matrix.of fun i α ↦
        axl ((Q t x)ᵀ * fderiv ℝ (Q t) x (EuclideanSpace.single α 1)) i)
      (gradSurfaceMat ϑ x) 0 := by
    refine hasDerivAt_matrix_frobenius_iff_entrywise.mpr fun i α ↦ ?_
    have hpi := hasDerivAt_pi.mp (haxl α) i
    exact hpi.congr_deriv (gradSurfaceMat_apply ϑ x i α).symm
  have hfn : (fun t : ℝ ↦ nonlinCurv y₀ (Q t) x) =
      fun t ↦ appendZero (Matrix.of fun i α ↦
          axl ((Q t x)ᵀ * fderiv ℝ (Q t) x (EuclideanSpace.single α 1)) i) *
        (gradTheta0 y₀ x)⁻¹ :=
    funext fun t ↦ nonlinCurv_def y₀ (Q t) x
  rw [hfn]
  have hd := (matMulRightCLM 3 3 3 (gradTheta0 y₀ x)⁻¹).hasFDerivAt.comp_hasDerivAt 0
    (appendZeroCLM.hasFDerivAt.comp_hasDerivAt 0 hmat)
  refine hd.congr_deriv ?_
  rw [linCurvMat_def]; rfl

/-- Exact linearization of the nonlinear change of metric tensor (`\eqref{ec12}`, `\eqref{equ3}`).
-/
theorem hasDerivAt_nonlinMetricChange_zero {y₀ v ϑ : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : DifferentiableAt ℝ y₀ x) (hv : DifferentiableAt ℝ v x) :
    HasDerivAt (fun t : ℝ ↦
        nonlinMetricChange y₀ (fun q ↦ y₀ q + t • v q)
          (fun q ↦ NormedSpace.exp (t • anti (WithLp.ofLp (ϑ q)))) x)
      (linMetricChange (gradSurfaceMat y₀ x) (gradSurfaceMat v x) (WithLp.ofLp (ϑ x))) 0 := by
  have hfn : (fun t : ℝ ↦ nonlinMetricChange y₀ (fun q ↦ y₀ q + t • v q)
        (fun q ↦ NormedSpace.exp (t • anti (WithLp.ofLp (ϑ q)))) x) =
      fun t ↦ (gradSurfaceMat y₀ x)ᵀ *
          ((NormedSpace.exp (t • anti (WithLp.ofLp (ϑ x))))ᵀ *
            gradSurfaceMat (fun q ↦ y₀ q + t • v q) x - gradSurfaceMat y₀ x) +
        ((gradSurfaceMat y₀ x)ᵀ * gradSurfaceMat y₀ x - ParametricSurface.firstFundForm y₀ x) := by
    funext t
    rw [nonlinMetricChange_def, Matrix.transpose_mul, Matrix.mul_assoc]
    simp only [Matrix.mul_sub]
    abel
  rw [hfn]
  have hd := ((matMulBL 2 3 2 (gradSurfaceMat y₀ x)ᵀ).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_relDefGrad_zero (ϑ := ϑ) hy0 hv)).add_const
      ((gradSurfaceMat y₀ x)ᵀ * gradSurfaceMat y₀ x - ParametricSurface.firstFundForm y₀ x)
  refine hd.congr_deriv ?_
  rw [linMetricChange_def]; rfl

private lemma mulVec_vecMul_eq_vecMul_transpose_mul {m n : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) (M : Matrix (Fin m) (Fin n) ℝ) :
    (Q *ᵥ v) ᵥ* M = v ᵥ* (Qᵀ * M) := by
  ext j
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Exact linearization of the nonlinear transverse shear vector (`\eqref{ec13}`). -/
theorem hasDerivAt_nonlinTransverseShear_zero {y₀ v ϑ : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : DifferentiableAt ℝ y₀ x) (hv : DifferentiableAt ℝ v x) :
    HasDerivAt (fun t : ℝ ↦
        nonlinTransverseShear y₀ (fun q ↦ y₀ q + t • v q)
          (fun q ↦ NormedSpace.exp (t • anti (WithLp.ofLp (ϑ q)))) x)
      (linTransverseShear (gradSurfaceMat y₀ x) (unitNormalVec y₀ x)
        (gradSurfaceMat v x) (WithLp.ofLp (ϑ x))) 0 := by
  have hfn : (fun t : ℝ ↦ nonlinTransverseShear y₀ (fun q ↦ y₀ q + t • v q)
        (fun q ↦ NormedSpace.exp (t • anti (WithLp.ofLp (ϑ q)))) x) =
      fun t ↦ unitNormalVec y₀ x ᵥ*
        ((NormedSpace.exp (t • anti (WithLp.ofLp (ϑ x))))ᵀ *
          gradSurfaceMat (fun q ↦ y₀ q + t • v q) x - gradSurfaceMat y₀ x) +
        unitNormalVec y₀ x ᵥ* gradSurfaceMat y₀ x := by
    funext t
    rw [nonlinTransverseShear_def, mulVec_vecMul_eq_vecMul_transpose_mul, Matrix.vecMul_sub]
    abel
  rw [hfn]
  have hd := ((vecMulMatBL 3 2 (unitNormalVec y₀ x)).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_relDefGrad_zero (ϑ := ϑ) hy0 hv)).add_const
      (unitNormalVec y₀ x ᵥ* gradSurfaceMat y₀ x)
  refine hd.congr_deriv ?_
  rw [linTransverseShear_def]; rfl

/-- Exact linearization of the nonlinear bending strain tensor (`\eqref{ec15}`). -/
theorem hasDerivAt_nonlinBendingStrain_zero {y₀ ϑ : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : ContDiffAt ℝ 2 y₀ x) (hnc : ParametricSurface.normalCross y₀ x ≠ 0)
    (hϑ : DifferentiableAt ℝ ϑ x) :
    HasDerivAt (fun t : ℝ ↦
        nonlinBendingStrain y₀ (fun q ↦ NormedSpace.exp (t • anti (WithLp.ofLp (ϑ q)))) x)
      (linBendingStrain (gradSurfaceMat y₀ x) (unitNormalVec y₀ x) (gradSurfaceMat ϑ x)) 0 := by
  let Q : ℝ → ℝ² → Matrix (Fin 3) (Fin 3) ℝ :=
    fun t q ↦ NormedSpace.exp (t • anti (WithLp.ofLp (ϑ q)))
  have hQ_diff : ∀ t : ℝ, DifferentiableAt ℝ (Q t) x := fun t ↦
    (hasFDerivAt_matrix_frob_of_entrywise fun i j ↦
      op_hasFDerivAt_exp_smul_anti_entry hϑ t i j).differentiableAt
  have hblock : ∀ t : ℝ, liftFlat (nonlinBendingStrain y₀ (Q t) x) =
      -((gradTheta0 y₀ x)ᵀ * (tensorC y₀ x * nonlinCurv y₀ (Q t) x) * gradTheta0 y₀ x) := by
    intro t
    have hso : ∀ᶠ q in 𝓝 x, Q t q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      Filter.Eventually.of_forall fun q ↦
        exp_smul_anti_mem_specialOrthogonalGroup t (WithLp.ofLp (ϑ q))
    have hC := tensorC_mul_nonlinCurv_eq_block hy0 hnc (hQ_diff t) hso
    have hinv_inv : (gradTheta0 y₀ x)ᵀ * ((gradTheta0 y₀ x)⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ (isUnit_det_gradTheta0 hnc),
        Matrix.transpose_one]
    have hinv_r : (gradTheta0 y₀ x)⁻¹ * gradTheta0 y₀ x = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_det_gradTheta0 hnc)
    calc liftFlat (nonlinBendingStrain y₀ (Q t) x)
        = (gradTheta0 y₀ x)ᵀ *
            ((gradTheta0 y₀ x)⁻¹ᵀ * liftFlat (nonlinBendingStrain y₀ (Q t) x) *
              (gradTheta0 y₀ x)⁻¹) *
            gradTheta0 y₀ x := by
          simp only [← Matrix.mul_assoc]; rw [hinv_inv, Matrix.one_mul]
          simp only [Matrix.mul_assoc]; rw [hinv_r, Matrix.mul_one]
      _ = -((gradTheta0 y₀ x)ᵀ * (tensorC y₀ x * nonlinCurv y₀ (Q t) x) * gradTheta0 y₀ x) := by
          rw [← neg_inj, neg_neg, hC, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have hderiv_lift : HasDerivAt (fun t : ℝ ↦ liftFlat (nonlinBendingStrain y₀ (Q t) x))
      (liftFlat (linBendingStrain (gradSurfaceMat y₀ x)
        (unitNormalVec y₀ x) (gradSurfaceMat ϑ x))) 0 := by
    have hfn : (fun t : ℝ ↦ liftFlat (nonlinBendingStrain y₀ (Q t) x)) =
        fun t ↦ -((gradTheta0 y₀ x)ᵀ * (tensorC y₀ x * nonlinCurv y₀ (Q t) x) *
          gradTheta0 y₀ x) := funext hblock
    rw [hfn]
    have h1 := (matMulBL 3 3 3 (tensorC y₀ x)).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_nonlinCurv_zero (y₀ := y₀) hϑ)
    have h2 := (matMulBL 3 3 3 (gradTheta0 y₀ x)ᵀ).hasFDerivAt.comp_hasDerivAt 0 h1
    have h3 := (matMulRightCLM 3 3 3 (gradTheta0 y₀ x)).hasFDerivAt.comp_hasDerivAt 0 h2
    have hd := h3.neg
    refine hd.congr_deriv ?_
    change -((gradTheta0 y₀ x)ᵀ *
        (tensorC y₀ x * linCurvMat (gradTheta0 y₀ x)⁻¹ (gradSurfaceMat ϑ x)) *
        gradTheta0 y₀ x) = _
    have hbot : unitNormalVec y₀ x ᵥ*
        vecCrossMat (unitNormalVec y₀ x) (gradSurfaceMat ϑ x) = 0 := by
      ext j; simp only [Matrix.vecMul, vecCrossMat_apply]
      exact dot_self_cross (unitNormalVec y₀ x) _
    rw [tensorC_mul_linCurvMat hnc, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
      Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_det_gradTheta0 hnc), Matrix.mul_one,
      vecCrossMat_appendZero, mul_appendZero, gradTheta0_def, transpose_appendCol_mul, hbot,
      ← linBendingStrain_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [appendZero_apply, blockMat_apply]
  refine hasDerivAt_matrix_frobenius_iff_entrywise.mpr fun i j ↦ ?_
  have hij := (hasDerivAt_matrix_frobenius_iff_entrywise.mp hderiv_lift) i.castSucc j.castSucc
  simpa only [liftFlat_castSucc_castSucc] using hij

/-- Exact linearization of the nonlinear Koiter change-of-metric tensor (`\eqref{equ11}`). -/
theorem hasDerivAt_nonlinKoiterMetricChange_zero {y₀ v : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : DifferentiableAt ℝ y₀ x) (hv : DifferentiableAt ℝ v x) :
    HasDerivAt (fun t : ℝ ↦ nonlinKoiterMetricChange y₀ (fun q ↦ y₀ q + t • v q) x)
      (linKoiterMetricChange (gradSurfaceMat y₀ x) (gradSurfaceMat v x)) 0 := by
  have hm := hasDerivAt_gradSurfaceMat_add_smul_zero hy0 hv
  have hmT : HasDerivAt (fun t : ℝ ↦ (gradSurfaceMat (fun q ↦ y₀ q + t • v q) x)ᵀ)
      (gradSurfaceMat v x)ᵀ 0 :=
    (transposeCLM 3 2).hasFDerivAt.comp_hasDerivAt 0 hm
  have hmul := (matMulBL 2 3 2).hasDerivAt_of_bilinear (fun _ ↦ hmT) (fun _ ↦ hm)
  have hd := ((hmul.sub_const (ParametricSurface.firstFundForm y₀ x)).const_smul (1 / 2 : ℝ))
  refine hd.congr_deriv ?_
  simp only [matMulBL, LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk, zero_smul,
    add_zero, linKoiterMetricChange_def, Matrix.infinitesimalStrain_def, Matrix.transpose_mul,
    Matrix.transpose_transpose]

end Section3Linearization

/-! ### 5. Covariant Components, Gauss and Weingarten Derivative Identities -/

section GaussWeingartenIdentities

open scoped Matrix.Norms.Frobenius

/-- Covariant components `(v_α, v_3)` of a displacement field `v` with respect to the reference
surface `y₀` at `x`: `v_α = ⟨v(x), a_α(x)⟩` and `v_3 = ⟨v(x), n₀(x)⟩`. -/
def covariantComponents (y₀ v : ℝ² → ℝ³) (x : ℝ²) : (Fin 2 → ℝ) × ℝ :=
  (fun α ↦ inner ℝ (v x) (ParametricSurface.paramTangent y₀ x α),
   inner ℝ (v x) (ParametricSurface.unitNormal y₀ x))

theorem covariantComponents_def (y₀ v : ℝ² → ℝ³) (x : ℝ²) :
    covariantComponents y₀ v x =
      (fun α ↦ inner ℝ (v x) (ParametricSurface.paramTangent y₀ x α),
       inner ℝ (v x) (ParametricSurface.unitNormal y₀ x)) := by rfl

@[simp, grind =]
theorem covariantComponents_fst_apply (y₀ v : ℝ² → ℝ³) (x : ℝ²) (α : Fin 2) :
    (covariantComponents y₀ v x).1 α =
      inner ℝ (v x) (ParametricSurface.paramTangent y₀ x α) := by rfl

@[simp, grind =]
theorem covariantComponents_snd (y₀ v : ℝ² → ℝ³) (x : ℝ²) :
    (covariantComponents y₀ v x).2 =
      inner ℝ (v x) (ParametricSurface.unitNormal y₀ x) := by rfl

/-- Reconstruction `v(x) = ∑_α v_α a^α + v_3 n₀` at a regular point (`normalCross y₀ x ≠ 0`). -/
theorem covariantComponents_basis_recon {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (v : ℝ² → ℝ³) :
    v x = (∑ α : Fin 2, (covariantComponents y₀ v x).1 α •
        WithLp.toLp 2 (contraVec y₀ x α.castSucc)) +
      (covariantComponents y₀ v x).2 • ParametricSurface.unitNormal y₀ x := by
  have hG := isUnit_det_gradTheta0 hnc
  have hvec : (gradTheta0 y₀ x)ᵀ *ᵥ WithLp.ofLp (v x) =
      ![(covariantComponents y₀ v x).1 0, (covariantComponents y₀ v x).1 1,
        (covariantComponents y₀ v x).2] := by
    ext j; fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, gradTheta0_apply, appendCol_apply, gradSurfaceMat_apply,
        unitNormalVec_apply, EuclideanSpace.inner_eq_star_dotProduct, mul_comm]
  have hrec : WithLp.ofLp (v x) =
      ((gradTheta0 y₀ x)ᵀ)⁻¹ *ᵥ
        ![(covariantComponents y₀ v x).1 0, (covariantComponents y₀ v x).1 1,
          (covariantComponents y₀ v x).2] := by
    rw [← hvec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_transpose _ hG), Matrix.one_mulVec]
  ext i
  have hi := congrFun hrec i
  rw [← Matrix.transpose_nonsing_inv, Matrix.mulVec_transpose] at hi
  rw [hi]
  have hc2 : (gradTheta0 y₀ x)⁻¹ 2 i = WithLp.ofLp (ParametricSurface.unitNormal y₀ x) i := by
    rw [← contraVec_apply, contraVec_two_eq_unitNormal hnc, unitNormalVec_apply]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.vecMul, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, contraVec_apply, hc2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.castSucc_zero,
    Fin.castSucc_one]

private lemma differentiableAt_paramTangent_pt {f : ℝ² → ℝ³} {x : ℝ²}
    (hf : ContDiffAt ℝ 2 f x) (α : Fin 2) :
    DifferentiableAt ℝ (fun q ↦ ParametricSurface.paramTangent f q α) x := by
  have hfn : (fun q ↦ ParametricSurface.paramTangent f q α) =
      fun q ↦ fderiv ℝ f q (EuclideanSpace.single α 1) :=
    funext fun q ↦ ParametricSurface.paramTangent_def f q α
  rw [hfn]
  exact ((hf.fderiv_right (m := 1) le_rfl).differentiableAt (by norm_num)).clm_apply
    (differentiableAt_const _)

/-- `a^γ = ∑_δ I^{γδ} a_δ` at a regular point (`normalCross y₀ x ≠ 0`). -/
theorem contraVec_eq_sum_invFirstFundForm {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (γ : Fin 2) :
    contraVec y₀ x γ.castSucc =
      ∑ δ : Fin 2, ParametricSurface.invFirstFundForm y₀ x γ δ •
        WithLp.ofLp (ParametricSurface.paramTangent y₀ x δ) := by
  have hG := isUnit_det_gradTheta0 hnc
  have hinv : (gradTheta0 y₀ x)⁻¹ =
      liftHat (ParametricSurface.invFirstFundForm y₀ x) * (gradTheta0 y₀ x)ᵀ := by
    calc (gradTheta0 y₀ x)⁻¹
        = liftHat (ParametricSurface.invFirstFundForm y₀ x) *
            liftHat (ParametricSurface.firstFundForm y₀ x) * (gradTheta0 y₀ x)⁻¹ := by
          rw [liftHat_mul_liftHat, ParametricSurface.invFirstFundForm_mul_firstFundForm hnc,
            liftHat_one, Matrix.one_mul]
      _ = liftHat (ParametricSurface.invFirstFundForm y₀ x) * (gradTheta0 y₀ x)ᵀ := by
          rw [← transpose_gradTheta0_mul_gradTheta0 hnc, Matrix.mul_assoc, Matrix.mul_assoc,
            Matrix.mul_nonsing_inv _ hG, Matrix.mul_one]
  ext i
  rw [contraVec_apply, hinv, Matrix.mul_apply, Fin.sum_univ_three]
  simp [liftHat_apply, gradTheta0_apply, appendCol_apply, gradSurfaceMat_apply,
    Fin.sum_univ_two, γ.isLt]

/-- `Γ^γ_{αβ} = ⟨a^γ, ∂_{x_α} a_β⟩` at a regular point (`normalCross y₀ x ≠ 0`). -/
theorem christoffelSecond_eq_dotProduct_contraVec {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (γ α β : Fin 2) :
    ParametricSurface.christoffelSecond y₀ x γ α β =
      contraVec y₀ x γ.castSucc ⬝ᵥ WithLp.ofLp (ParametricSurface.paramSecondDeriv y₀ x α β) := by
  rw [ParametricSurface.christoffelSecond_def, contraVec_eq_sum_invFirstFundForm hnc γ,
    sum_dotProduct]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  rw [smul_dotProduct, smul_eq_mul, ParametricSurface.christoffelFirst_def,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma differentiableAt_normalCross {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : ContDiffAt ℝ 2 y₀ x) :
    DifferentiableAt ℝ (ParametricSurface.normalCross y₀) x := by
  have hfn : ParametricSurface.normalCross y₀ =
      fun q ↦ crossBL (ParametricSurface.paramTangent y₀ q 0)
        (ParametricSurface.paramTangent y₀ q 1) :=
    funext fun q ↦ (ParametricSurface.normalCross_def y₀ q).symm
  rw [hfn]
  exact (crossBL.differentiableAt.comp x (differentiableAt_paramTangent_pt hy0 0)).clm_apply
    (differentiableAt_paramTangent_pt hy0 1)

private lemma differentiableAt_invFirstFundForm_entry {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : ContDiffAt ℝ 2 y₀ x) (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (i j : Fin 2) :
    DifferentiableAt ℝ (fun q ↦ ParametricSurface.invFirstFundForm y₀ q i j) x := by
  have hI : ∀ a b : Fin 2,
      DifferentiableAt ℝ (fun q ↦ ParametricSurface.firstFundForm y₀ q a b) x :=
    fun a b ↦ (differentiableAt_paramTangent_pt hy0 a).inner ℝ
      (differentiableAt_paramTangent_pt hy0 b)
  have hdet : DifferentiableAt ℝ (fun q ↦ (ParametricSurface.firstFundForm y₀ q).det) x := by
    have hfn : (fun q ↦ (ParametricSurface.firstFundForm y₀ q).det) =
        fun q ↦ ParametricSurface.firstFundForm y₀ q 0 0 *
            ParametricSurface.firstFundForm y₀ q 1 1 -
          ParametricSurface.firstFundForm y₀ q 0 1 *
            ParametricSurface.firstFundForm y₀ q 1 0 :=
      funext fun q ↦ Matrix.det_fin_two _
    rw [hfn]
    exact ((hI 0 0).mul (hI 1 1)).sub ((hI 0 1).mul (hI 1 0))
  have hadj : DifferentiableAt ℝ
      (fun q ↦ (ParametricSurface.firstFundForm y₀ q).adjugate i j) x := by
    fin_cases i <;> fin_cases j <;> simp only [Matrix.adjugate_fin_two, Matrix.of_apply]
    · exact hI 1 1
    · exact (hI 0 1).neg
    · exact (hI 1 0).neg
    · exact hI 0 0
  have hfun : (fun q ↦ ParametricSurface.invFirstFundForm y₀ q i j) =
      fun q ↦ (ParametricSurface.firstFundForm y₀ q).det⁻¹ *
        (ParametricSurface.firstFundForm y₀ q).adjugate i j := by
    funext q
    rw [ParametricSurface.invFirstFundForm_def, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
      Ring.inverse_eq_inv]
  rw [hfun]
  exact (hdet.fun_inv ((ParametricSurface.firstFundForm_det_pos_iff y₀ x).mpr hnc).ne').mul hadj

private lemma differentiableAt_contraVec {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : ContDiffAt ℝ 2 y₀ x) (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (γ : Fin 2) :
    DifferentiableAt ℝ (fun q ↦ contraVec y₀ q γ.castSucc) x := by
  have hev_nc : ∀ᶠ q in 𝓝 x, ParametricSurface.normalCross y₀ q ≠ 0 :=
    (differentiableAt_normalCross hy0).continuousAt.eventually_ne hnc
  have hev_eq : (fun q ↦ contraVec y₀ q γ.castSucc) =ᶠ[𝓝 x]
      fun q ↦ ∑ δ : Fin 2, ParametricSurface.invFirstFundForm y₀ q γ δ •
        WithLp.ofLp (ParametricSurface.paramTangent y₀ q δ) :=
    hev_nc.mono fun q hq ↦ contraVec_eq_sum_invFirstFundForm hq γ
  have ht : ∀ δ : Fin 2, DifferentiableAt ℝ
      (fun q ↦ WithLp.ofLp (ParametricSurface.paramTangent y₀ q δ)) x := fun δ ↦
    (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap.differentiableAt.comp x
      (differentiableAt_paramTangent_pt hy0 δ)
  have hsum : DifferentiableAt ℝ (fun q ↦ ∑ δ : Fin 2,
      ParametricSurface.invFirstFundForm y₀ q γ δ •
        WithLp.ofLp (ParametricSurface.paramTangent y₀ q δ)) x :=
    DifferentiableAt.fun_sum fun δ _ ↦
      (differentiableAt_invFirstFundForm_entry hy0 hnc γ δ).smul (ht δ)
  exact hsum.congr_of_eventuallyEq hev_eq

/-- `Γ^γ_{αβ} = -⟨∂_{x_α} a^γ, a_β⟩` at a `C²` regular point. -/
theorem christoffelSecond_eq_neg_dotProduct_fderiv_contraVec {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : ContDiffAt ℝ 2 y₀ x) (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (γ α β : Fin 2) :
    ParametricSurface.christoffelSecond y₀ x γ α β =
      -(fderiv ℝ (fun q ↦ contraVec y₀ q γ.castSucc) x (EuclideanSpace.single α 1) ⬝ᵥ
        WithLp.ofLp (ParametricSurface.paramTangent y₀ x β)) := by
  have hev_nc : ∀ᶠ q in 𝓝 x, ParametricSurface.normalCross y₀ q ≠ 0 :=
    (differentiableAt_normalCross hy0).continuousAt.eventually_ne hnc
  have hev_dot : (fun q ↦ inner ℝ (WithLp.toLp 2 (contraVec y₀ q γ.castSucc))
      (ParametricSurface.paramTangent y₀ q β)) =ᶠ[𝓝 x]
      fun _ ↦ if γ = β then (1 : ℝ) else 0 :=
    hev_nc.mono fun q hq ↦ by
      dsimp only
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp, dotProduct_comm]
      exact contraVec_dot_tangent hq γ β
  have hc_diff : DifferentiableAt ℝ (fun q ↦ WithLp.toLp 2 (contraVec y₀ q γ.castSucc)) x :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.differentiableAt.comp x
      (differentiableAt_contraVec hy0 hnc γ)
  have ht_diff := differentiableAt_paramTangent_pt hy0 β
  have hfd := ((hasFDerivAt_const (if γ = β then (1 : ℝ) else 0) x).congr_of_eventuallyEq
    hev_dot).unique (hc_diff.hasFDerivAt.inner ℝ ht_diff.hasFDerivAt)
  have hval := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L (EuclideanSpace.single α 1)) hfd
  simp only [zero_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply] at hval
  have hc_fderiv : fderiv ℝ (fun q ↦ WithLp.toLp 2 (contraVec y₀ q γ.castSucc)) x
      (EuclideanSpace.single α 1) =
      WithLp.toLp 2
        (fderiv ℝ (fun q ↦ contraVec y₀ q γ.castSucc) x (EuclideanSpace.single α 1)) := by
    have hcomp := ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x
      (differentiableAt_contraVec hy0 hnc γ).hasFDerivAt).fderiv
    simpa [Function.comp_def] using
      congrArg (fun L : ℝ² →L[ℝ] ℝ³ ↦ L (EuclideanSpace.single α 1)) hcomp
  rw [hc_fderiv, ← ParametricSurface.paramSecondDeriv_def] at hval
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hval
  rw [dotProduct_comm,
    dotProduct_comm (WithLp.ofLp (ParametricSurface.paramTangent y₀ x β))] at hval
  rw [christoffelSecond_eq_dotProduct_contraVec hnc γ α β]
  linarith

/-- Weingarten identity `∇n₀ = -∇y₀ L_{y₀}` at a `C²` regular point. -/
theorem gradN0_eq_neg_gradSurfaceMat_mul_weingartenMap {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : ContDiffAt ℝ 2 y₀ x) (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    gradN0 y₀ x = -(gradSurfaceMat y₀ x * weingartenMap y₀ x) := by
  have hG := isUnit_det_gradTheta0 hnc
  have hB := tensorB_eq_gradTheta0_mul_liftFlat_mul_inv hy0 hnc
  rw [tensorB_def] at hB
  have hmul := congrArg (fun M ↦ -(M * gradTheta0 y₀ x)) hB
  simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hG, Matrix.mul_one] at hmul
  rw [gradTheta0_def, appendCol_mul_liftFlat, ← appendZero_neg] at hmul
  have hext := congrArg extractCols hmul
  simpa only [extractCols_appendZero] using hext

/-- Weingarten derivative formula `∂_{x_α} n₀ = -∑_γ b_α^γ a_γ` (`b_α^γ = weingartenMap y₀ x γ α`)
at a `C²` regular point. -/
theorem fderiv_unitNormal_eq_sum_weingartenMap {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : ContDiffAt ℝ 2 y₀ x) (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (α : Fin 2) :
    fderiv ℝ (ParametricSurface.unitNormal y₀) x (EuclideanSpace.single α 1) =
      -∑ γ : Fin 2, weingartenMap y₀ x γ α • ParametricSurface.paramTangent y₀ x γ := by
  ext i
  have hN : fderiv ℝ (ParametricSurface.unitNormal y₀) x (EuclideanSpace.single α 1) =
      WithLp.toLp 2 (fun r ↦ gradN0 y₀ x r α) := by
    rw [gradN0_eq_gradSurfaceMat_unitNormal]
    ext r; simp [gradSurfaceMat_apply, ParametricSurface.paramTangent_def]
  rw [hN, gradN0_eq_neg_gradSurfaceMat_mul_weingartenMap hy0 hnc]
  simp [Matrix.mul_apply, gradSurfaceMat_apply, mul_comm]

/-- Weingarten derivative formula `∂_{x_α} n₀ = -∑_β b_{αβ} a^β` at a `C²` regular point. -/
theorem fderiv_unitNormal_eq_sum_secondFundFormMat {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : ContDiffAt ℝ 2 y₀ x) (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (α : Fin 2) :
    fderiv ℝ (ParametricSurface.unitNormal y₀) x (EuclideanSpace.single α 1) =
      -∑ β : Fin 2, ParametricSurface.secondFundFormMat y₀ x α β •
        WithLp.toLp 2 (contraVec y₀ x β.castSucc) := by
  rw [fderiv_unitNormal_eq_sum_weingartenMap hy0 hnc α]
  congr 1; apply WithLp.ofLp_injective; ext i
  rw [WithLp.ofLp_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_apply]
  have hW : ∀ γ : Fin 2, weingartenMap y₀ x γ α =
      ∑ β : Fin 2, ParametricSurface.invFirstFundForm y₀ x γ β *
        ParametricSurface.secondFundFormMat y₀ x β α := fun γ ↦ by
    rw [weingartenMap_def, Matrix.mul_apply]; rfl
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    contraVec_eq_sum_invFirstFundForm hnc, Finset.sum_apply]
  simp_rw [hW, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [(ParametricSurface.invFirstFundForm_isSymm y₀ x).apply β γ,
    (ParametricSurface.secondFundFormMat_isSymm hy0).apply α β]
  ring

/-- Gauss formula for contravariant basis vectors:
`∂_{x_β} a^α = -∑_γ Γ^α_{γβ} a^γ + b^α_β n₀` at a `C²` regular point. -/
theorem fderiv_contraVec_eq_sum_christoffel_add_weingartenMap {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : ContDiffAt ℝ 2 y₀ x) (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (α β : Fin 2) :
    fderiv ℝ (fun q ↦ contraVec y₀ q α.castSucc) x (EuclideanSpace.single β 1) =
      -(∑ γ : Fin 2, ParametricSurface.christoffelSecond y₀ x α γ β • contraVec y₀ x γ.castSucc) +
        weingartenMap y₀ x α β • unitNormalVec y₀ x := by
  let w : ℝ³ := WithLp.toLp 2
    (fderiv ℝ (fun q ↦ contraVec y₀ q α.castSucc) x (EuclideanSpace.single β 1))
  have hrecon := covariantComponents_basis_recon hnc (fun _ ↦ w)
  have hw_tan : ∀ γ : Fin 2, (covariantComponents y₀ (fun _ ↦ w) x).1 γ =
      -ParametricSurface.christoffelSecond y₀ x α γ β := fun γ ↦ by
    rw [covariantComponents_fst_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm, ParametricSurface.christoffelSecond_comm hy0 α γ β,
      christoffelSecond_eq_neg_dotProduct_fderiv_contraVec hy0 hnc α β γ]
    simp [w]
  have hw_norm : (covariantComponents y₀ (fun _ ↦ w) x).2 = weingartenMap y₀ x α β := by
    have hev_nc : ∀ᶠ q in 𝓝 x, ParametricSurface.normalCross y₀ q ≠ 0 :=
      (differentiableAt_normalCross hy0).continuousAt.eventually_ne hnc
    have hev_zero : (fun q ↦ inner ℝ (WithLp.toLp 2 (contraVec y₀ q α.castSucc))
        (ParametricSurface.unitNormal y₀ q)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      hev_nc.mono fun q hq ↦ by
        dsimp only
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp,
          dotProduct_comm]
        have hc2 : (gradTheta0 y₀ q)ᵀ 2 = unitNormalVec y₀ q := by
          ext i; simp [Matrix.transpose_apply, gradTheta0_apply, appendCol_apply]
        have hdot := contraVec_dot_col hq α.castSucc 2
        rw [hc2] at hdot
        simpa [unitNormalVec_def, Fin.ext_iff, Nat.ne_of_lt α.isLt] using hdot
    have hc_diff : DifferentiableAt ℝ (fun q ↦ WithLp.toLp 2 (contraVec y₀ q α.castSucc)) x :=
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.differentiableAt.comp x
        (differentiableAt_contraVec hy0 hnc α)
    have hn_diff := differentiableAt_unitNormal hy0 hnc
    have hfd := ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev_zero).unique
      (hc_diff.hasFDerivAt.inner ℝ hn_diff.hasFDerivAt)
    have hval := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L (EuclideanSpace.single β 1)) hfd
    simp only [zero_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, fderivInnerCLM_apply] at hval
    have hc_fderiv : fderiv ℝ (fun q ↦ WithLp.toLp 2 (contraVec y₀ q α.castSucc)) x
        (EuclideanSpace.single β 1) = w := by
      have hcomp := ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x
        (differentiableAt_contraVec hy0 hnc α).hasFDerivAt).fderiv
      simpa [Function.comp_def, w] using
        congrArg (fun L : ℝ² →L[ℝ] ℝ³ ↦ L (EuclideanSpace.single β 1)) hcomp
    rw [hc_fderiv, fderiv_unitNormal_eq_sum_weingartenMap hy0 hnc β, inner_neg_right,
      inner_sum] at hval
    have hdot_t : ∀ γ : Fin 2, inner ℝ (WithLp.toLp 2 (contraVec y₀ x α.castSucc))
        (weingartenMap y₀ x γ β • ParametricSurface.paramTangent y₀ x γ) =
        weingartenMap y₀ x γ β * (if α = γ then 1 else 0) := fun γ ↦ by
      rw [real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        WithLp.ofLp_toLp, dotProduct_comm, contraVec_dot_tangent hnc α γ]
    simp only [hdot_t, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte] at hval
    rw [covariantComponents_snd]
    linarith
  have hi := congrArg WithLp.ofLp hrecon
  ext i
  have hii := congrFun hi i
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.add_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, hw_tan, hw_norm] at hii
  have hw_i : WithLp.ofLp w i =
      fderiv ℝ (fun q ↦ contraVec y₀ q α.castSucc) x (EuclideanSpace.single β 1) i := rfl
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    unitNormalVec_apply]
  rw [← hw_i, hii]
  simp [Finset.sum_neg_distrib]

end GaussWeingartenIdentities

end Papers.arxiv_2208_04574

end
