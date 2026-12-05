module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Morandin, Jonas Nicodemus,
   Benjamin Unger, "Port-Hamiltonian Dynamic Mode Decomposition", arXiv:2204.13474v2,
   https://arxiv.org/abs/2204.13474. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SkewProcrustes
public import Papers.arxiv_2204_13474.PortHamiltonianSystem
public import Papers.arxiv_2204_13474.DiscretePortHamiltonian

/-!
# Dynamic Mode Decomposition and the Port-Hamiltonian DMD Optimization Problem

Formalizes Sections 2.1 and 3.1 of Riccardo Morandin, Jonas Nicodemus, and Benjamin Unger,
*Port-Hamiltonian dynamic mode decomposition* (`arXiv:2204.13474v2`): stacked DMD/OI snapshot
matrices, Euclidean $\ell_2$ sum-of-squares to Frobenius norm equivalence, Moore–Penrose
minimum-norm optimality and full-row-rank uniqueness, repaired skinny-SVD pseudoinverse with `Fin 2`
counterexample, finite-difference convergence, reduced OI projections, midpoint pHDMD matrices,
discrete-pH consistency, congruence invariance, continuous-time realization extraction, convexity
and unconditional solvability for arbitrary-rank `T`, lossless and input-free specializations,
joint-`H` zero infimum and attainment analysis, and `[Nontrivial]` `Fin 2` witnesses.

## Main declarations

- **Section 2.1**: `dmdStateInputMat`, `dmdTargetOutputMat`, `fromBlocks_mul_dmdStateInputMat`,
  `dmdTargetOutputMat_eq_fromBlocks_mul_iff`, `dmd_sum_euclidean_norm_sq_eq_frobenius_norm_sq`,
  `dmd_forall_sum_euclidean_le_iff_frobenius_le`, `dmdMinNormSol`,
  `frobenius_norm_sub_dmdMinNormSol_mul_sq_add`, `frobenius_norm_sub_dmdMinNormSol_mul_le`,
  `forall_frobenius_norm_sub_mul_le_iff_dmdMinNormSol`, `frobenius_norm_dmdMinNormSol_le_of_isMin`,
  `eq_dmdMinNormSol_iff_norm_eq_of_isMin`, `dmdMinNormSol_unique_iff_rank_eq_add_card`,
  `pinv_skinny_svd_eq`, `not_pinv_skinny_svd_untransposed_fin_two`, `finiteDiffState`,
  `hasDerivAt_iff_tendsto_finiteDiffState`, `tendsto_finiteDiffState_of_hasDerivAt`,
  `dmdStateInputMat_reduced`, `dmdTargetOutputMat_reduced`, `isOrthonormalCols_svd_podBasis`.
- **Section 3.1**: `midpointStateDiffMat`, `midpointStateAvgMat`, `midpointInputAvgMat`,
  `midpointOutputAvgMat`, `phDMDTargetMat`, `phDMDRegressorMat`, `IsPHDMDFeasible`, `IsPHDMDMin`,
  `phDMD_residual_eq_zero_of_satisfiesDiscretePH`, `isPHDMDMin_of_satisfiesDiscretePH`,
  `IsPHDMDFeasible.congruence`, `IsPHDMDFeasible.congruence_fromBlocks`,
  `fromBlocks_toBlocks_of_isPHDMDFeasible`, `isCoEnergyPHStructure_of_isPHDMDFeasible`,
  `convex_isPHDMDFeasible`, `convexOn_phDMDObj`, `exists_isPHDMDMin`,
  `isSkewProcrustesMin_iff_phDMD_zero_dissipation`, `IsPHDMDMin.isSkewProcrustesMin_of_zero`,
  `IsDissHamiltonianDMDMin`, `isPHDMDMin_fromBlocks_iff_isDissHamiltonianDMDMin`,
  `exists_isDissHamiltonianDMDMin`, `jointHamiltonianDMD_eps_witness`,
  `isGLB_jointHamiltonianDMD_zero`, `jointHamiltonianDMD_isMin_iff`,
  `attained_jointHamiltonianDMD_iff`, `not_attained_jointHamiltonianDMD_of_pos_smul`,
  `not_attained_jointHamiltonianDMD_of_zero_state`,
  `attained_jointHamiltonianDMD_zero_deriv_fin_two`,
  `attained_jointHamiltonianDMD_nonzero_data_fin_two`,
  `isPHDMDFeasible_witness_fin_two`, `not_isPHDMDFeasible_witness_fin_two`,
  `isPHDMDMin_witness_fin_two`, `not_isPHDMDMin_witness_fin_two`,
  `isDissHamiltonianDMDMin_witness_fin_two`, `not_isDissHamiltonianDMDMin_witness_fin_two`.

## Source correspondence

- `MorNU22.tex`:
  - `\label{subsec:DMD}`,
    `\label{eqn:derivativeApproximation}` (lines 192–240):
    `Papers.arxiv_2204_13474.dmdStateInputMat` through
    `Papers.arxiv_2204_13474.isOrthonormalCols_svd_podBasis`.
  - `\label{subsec:pHDMD:problem}`, congruence and joint-`H` remarks (lines 379–431):
    `Papers.arxiv_2204_13474.midpointStateDiffMat` through
    `Papers.arxiv_2204_13474.attained_jointHamiltonianDMD_nonzero_data_fin_two`.

## Formalization notes

1. **`MorNU22.tex` line 226**: writes $Z_0^\dagger = W \Sigma^{-1} V$ (missing transpose on
   $V^\top$) for skinny SVD $Z_0 = V \Sigma W^\top$; refuted on `Fin 2` by
   `Papers.arxiv_2204_13474.not_pinv_skinny_svd_untransposed_fin_two` and repaired in
   `Papers.arxiv_2204_13474.pinv_skinny_svd_eq`.
2. **`MorNU22.tex` lines 423–431 (Remark 3.3)**: divides by $\|\dot{\hat{X}}\|_F$ and claims
   unqualified non-solvability when optimizing jointly over $\widehat{H} \succ 0$. At
   $\dot{\hat{X}} = 0$, `(1, 0, 0)` attains `0`
   (`Papers.arxiv_2204_13474.attained_jointHamiltonianDMD_zero_deriv_fin_two`), and even for
   full-rank nonzero data $\dot{\hat{X}} = -I_2$ and $\hat{X} = I_2$ (with no division by zero in
   $\varepsilon / (2 \|\dot{\hat{X}}\|_F)$), `(H, J, R) = (1, 0, 1)` attains global minimum `0`
   (`Papers.arxiv_2204_13474.attained_jointHamiltonianDMD_nonzero_data_fin_two`). In general,
   solvability holds if and only if exact dissipative Hamiltonian data exist
   (`Papers.arxiv_2204_13474.attained_jointHamiltonianDMD_iff`), whereas growing or zero-state
   data do not attain the zero infimum
   (`Papers.arxiv_2204_13474.not_attained_jointHamiltonianDMD_of_pos_smul`,
   `Papers.arxiv_2204_13474.not_attained_jointHamiltonianDMD_of_zero_state`).
-/

public section

namespace Papers.arxiv_2204_13474

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.Frobenius

section PrivateHelpers
private lemma frobenius_norm_sq_real {a b : Type*} [Fintype a] [Fintype b] (M : Matrix a b ℝ) :
    ‖M‖ ^ 2 = ∑ i : a, ∑ j : b, M i j ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
private lemma frobenius_norm_sq_fromBlocks {a₁ a₂ b₁ b₂ : Type*} [Fintype a₁] [Fintype a₂]
    [Fintype b₁] [Fintype b₂] (A₁₁ : Matrix a₁ b₁ ℝ) (A₁₂ : Matrix a₁ b₂ ℝ)
    (A₂₁ : Matrix a₂ b₁ ℝ) (A₂₂ : Matrix a₂ b₂ ℝ) :
    ‖fromBlocks A₁₁ A₁₂ A₂₁ A₂₂‖ ^ 2 = ‖A₁₁‖ ^ 2 + ‖A₁₂‖ ^ 2 + ‖A₂₁‖ ^ 2 + ‖A₂₂‖ ^ 2 := by
  simp only [frobenius_norm_sq_real, Fintype.sum_sum_type, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Finset.sum_add_distrib]; ac_rfl
private lemma frobenius_norm_conj_orthogonal_both {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {U : Matrix a a ℝ} {V : Matrix b b ℝ}
    (hU : U ∈ orthogonalGroup a ℝ) (hV : V ∈ orthogonalGroup b ℝ) (M : Matrix a b ℝ) :
    ‖U * M * Vᵀ‖ = ‖M‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have htr (X : Matrix a b ℝ) : ‖X‖ ^ 2 = (Xᵀ * X).trace := by
    rw [frobenius_norm_sq_real, Matrix.trace, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.mul_apply, sq]
  have h1 : (U * M * Vᵀ)ᵀ * (U * M * Vᵀ) = V * (Mᵀ * (Uᵀ * U) * M) * Vᵀ := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [htr (U * M * Vᵀ), h1, (mem_orthogonalGroup_iff' _ _).mp hU, Matrix.mul_one,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc Vᵀ V, (mem_orthogonalGroup_iff' _ _).mp hV,
    Matrix.one_mul, ← htr M]
private lemma isSymm_of_posSemidef {q : Type*} {R : Matrix q q ℝ} (hR : R.PosSemidef) :
    R.IsSymm := by
  simpa only [Matrix.IsSymm, Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    using hR.isHermitian
end PrivateHelpers

/-! ### 1. Dynamic Mode Decomposition and Operator Inference (Section 2.1) -/

section DMDSnapshots
variable {n m p k : Type*}

/-- Stacked state-input snapshot matrix `fromRows X₀ U₀`. -/
def dmdStateInputMat (X₀ : Matrix n k ℝ) (U₀ : Matrix m k ℝ) : Matrix (n ⊕ m) k ℝ := fromRows X₀ U₀
theorem dmdStateInputMat_def (X₀ : Matrix n k ℝ) (U₀ : Matrix m k ℝ) :
    dmdStateInputMat X₀ U₀ = fromRows X₀ U₀ := by rfl
@[simp, grind =] theorem dmdStateInputMat_apply_inl (X₀ : Matrix n k ℝ) (U₀ : Matrix m k ℝ)
    (j : n) (i : k) : dmdStateInputMat X₀ U₀ (Sum.inl j) i = X₀ j i := by rfl
@[simp, grind =] theorem dmdStateInputMat_apply_inr (X₀ : Matrix n k ℝ) (U₀ : Matrix m k ℝ)
    (j : m) (i : k) : dmdStateInputMat X₀ U₀ (Sum.inr j) i = U₀ j i := by rfl
/-- Stacked target-output snapshot matrix `fromRows dX₀ Y₀`. -/
def dmdTargetOutputMat (dX₀ : Matrix n k ℝ) (Y₀ : Matrix p k ℝ) : Matrix (n ⊕ p) k ℝ :=
  fromRows dX₀ Y₀
theorem dmdTargetOutputMat_def (dX₀ : Matrix n k ℝ) (Y₀ : Matrix p k ℝ) :
    dmdTargetOutputMat dX₀ Y₀ = fromRows dX₀ Y₀ := by rfl
@[simp, grind =] theorem dmdTargetOutputMat_apply_inl (dX₀ : Matrix n k ℝ) (Y₀ : Matrix p k ℝ)
    (j : n) (i : k) : dmdTargetOutputMat dX₀ Y₀ (Sum.inl j) i = dX₀ j i := by rfl
@[simp, grind =] theorem dmdTargetOutputMat_apply_inr (dX₀ : Matrix n k ℝ) (Y₀ : Matrix p k ℝ)
    (j : p) (i : k) : dmdTargetOutputMat dX₀ Y₀ (Sum.inr j) i = Y₀ j i := by rfl
/-- Partitioned system matrix multiplication on `dmdStateInputMat X₀ U₀`. -/
@[simp] theorem fromBlocks_mul_dmdStateInputMat [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (X₀ : Matrix n k ℝ) (U₀ : Matrix m k ℝ) : fromBlocks A B C D * dmdStateInputMat X₀ U₀ =
      dmdTargetOutputMat (A * X₀ + B * U₀) (C * X₀ + D * U₀) := by
  ext (j | j) i <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]
/-- Equivalence between `Z₁ = fromBlocks A B C D * Z₀` and snapshot-wise `SatisfiesLTISystem`. -/
theorem dmdTargetOutputMat_eq_fromBlocks_mul_iff [Fintype n] [Fintype m]
    {X₀ dX₀ : Matrix n k ℝ} {U₀ : Matrix m k ℝ} {Y₀ : Matrix p k ℝ}
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ} :
    dmdTargetOutputMat dX₀ Y₀ = fromBlocks A B C D * dmdStateInputMat X₀ U₀ ↔
      ∀ i : k, SatisfiesLTISystem A B C D
        (fun j ↦ X₀ j i) (fun j ↦ dX₀ j i) (fun j ↦ U₀ j i) (fun j ↦ Y₀ j i) := by
  rw [fromBlocks_mul_dmdStateInputMat]; simp_rw [satisfiesLTISystem_iff]
  refine ⟨fun h i ↦ ⟨funext fun j ↦ ?_, funext fun j ↦ ?_⟩, fun h ↦ Matrix.ext fun r i ↦ ?_⟩
  · simpa [Matrix.mul_apply, mulVec, dotProduct] using congrFun (congrFun h (Sum.inl j)) i
  · simpa [Matrix.mul_apply, mulVec, dotProduct] using congrFun (congrFun h (Sum.inr j)) i
  · rcases r with j | j
    · simpa [Matrix.mul_apply, mulVec, dotProduct] using congrFun (h i).1 j
    · simpa [Matrix.mul_apply, mulVec, dotProduct] using congrFun (h i).2 j

section SnapshotNorms
variable [Fintype n] [Fintype m] [Fintype p] [Fintype k]

/-- **Exact Euclidean sum-of-squares to Frobenius norm identity** for DMD and Operator Inference. -/
theorem dmd_sum_euclidean_norm_sq_eq_frobenius_norm_sq
    (X₀ : Matrix n k ℝ) (U₀ : Matrix m k ℝ) (dX₀ : Matrix n k ℝ) (Y₀ : Matrix p k ℝ)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ) :
    ∑ i : k, (‖WithLp.toLp 2 (fun j ↦ dX₀ j i - (A *ᵥ fun j ↦ X₀ j i) j -
          (B *ᵥ fun j ↦ U₀ j i) j)‖ ^ 2 +
        ‖WithLp.toLp 2 (fun j ↦ Y₀ j i - (C *ᵥ fun j ↦ X₀ j i) j -
          (D *ᵥ fun j ↦ U₀ j i) j)‖ ^ 2) =
      ‖dmdTargetOutputMat dX₀ Y₀ - fromBlocks A B C D * dmdStateInputMat X₀ U₀‖ ^ 2 := by
  rw [fromBlocks_mul_dmdStateInputMat, frobenius_norm_sq_real, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_sum_type, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
  · simp only [Real.norm_eq_abs, sq_abs, Matrix.sub_apply, dmdTargetOutputMat_apply_inl,
      Matrix.add_apply, Matrix.mul_apply, mulVec, dotProduct]; ring
  · simp only [Real.norm_eq_abs, sq_abs, Matrix.sub_apply, dmdTargetOutputMat_apply_inr,
      Matrix.add_apply, Matrix.mul_apply, mulVec, dotProduct]; ring

/-- **Equivalence of partitioned Euclidean DMD minimization and matrix Frobenius minimization**. -/
theorem dmd_forall_sum_euclidean_le_iff_frobenius_le
    (X₀ : Matrix n k ℝ) (U₀ : Matrix m k ℝ) (dX₀ : Matrix n k ℝ) (Y₀ : Matrix p k ℝ)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ) :
    (∀ (A' : Matrix n n ℝ) (B' : Matrix n m ℝ) (C' : Matrix p n ℝ) (D' : Matrix p m ℝ),
      ∑ i : k, (‖WithLp.toLp 2 (fun j ↦ dX₀ j i - (A *ᵥ fun j ↦ X₀ j i) j -
            (B *ᵥ fun j ↦ U₀ j i) j)‖ ^ 2 +
          ‖WithLp.toLp 2 (fun j ↦ Y₀ j i - (C *ᵥ fun j ↦ X₀ j i) j -
            (D *ᵥ fun j ↦ U₀ j i) j)‖ ^ 2) ≤
      ∑ i : k, (‖WithLp.toLp 2 (fun j ↦ dX₀ j i - (A' *ᵥ fun j ↦ X₀ j i) j -
            (B' *ᵥ fun j ↦ U₀ j i) j)‖ ^ 2 +
          ‖WithLp.toLp 2 (fun j ↦ Y₀ j i - (C' *ᵥ fun j ↦ X₀ j i) j -
            (D' *ᵥ fun j ↦ U₀ j i) j)‖ ^ 2)) ↔
      ∀ M : Matrix (n ⊕ p) (n ⊕ m) ℝ,
        ‖dmdTargetOutputMat dX₀ Y₀ - fromBlocks A B C D * dmdStateInputMat X₀ U₀‖ ≤
          ‖dmdTargetOutputMat dX₀ Y₀ - M * dmdStateInputMat X₀ U₀‖ := by
  simp_rw [dmd_sum_euclidean_norm_sq_eq_frobenius_norm_sq,
    sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  exact ⟨fun h M ↦ by
      simpa only [fromBlocks_toBlocks] using h M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂,
    fun h A' B' C' D' ↦ h (fromBlocks A' B' C' D')⟩

end SnapshotNorms
end DMDSnapshots

section DMDMinNormAndSVD

/-- **Minimum-norm Moore–Penrose DMD solution** `Z₁ * Z₀.pinv`. -/
noncomputable def dmdMinNormSol {q s r₀ : Type*} [Fintype s] [Fintype r₀]
    (Z₁ : Matrix q r₀ ℝ) (Z₀ : Matrix s r₀ ℝ) : Matrix q s ℝ := Z₁ * Z₀.pinv
theorem dmdMinNormSol_def {q s r₀ : Type*} [Fintype s] [Fintype r₀]
    (Z₁ : Matrix q r₀ ℝ) (Z₀ : Matrix s r₀ ℝ) : dmdMinNormSol Z₁ Z₀ = Z₁ * Z₀.pinv := by rfl

section LeastSquaresOptimality
variable {q s r₀ : Type*} [Fintype q] [Fintype s] [Fintype r₀]

/-- Orthogonal Pythagorean decomposition around `dmdMinNormSol Z₁ Z₀`. -/
theorem frobenius_norm_sub_dmdMinNormSol_mul_sq_add (Z₁ : Matrix q r₀ ℝ) (Z₀ : Matrix s r₀ ℝ)
    (M : Matrix q s ℝ) : ‖Z₁ - M * Z₀‖ ^ 2 =
      ‖Z₁ - dmdMinNormSol Z₁ Z₀ * Z₀‖ ^ 2 + ‖(dmdMinNormSol Z₁ Z₀ - M) * Z₀‖ ^ 2 := by
  rw [dmdMinNormSol_def]; exact Matrix.frobenius_norm_sub_mul_sq_eq_add_pinv Z₁ Z₀ M
/-- **Global least-squares optimality of `dmdMinNormSol Z₁ Z₀`**. -/
theorem frobenius_norm_sub_dmdMinNormSol_mul_le (Z₁ : Matrix q r₀ ℝ) (Z₀ : Matrix s r₀ ℝ)
    (M : Matrix q s ℝ) : ‖Z₁ - dmdMinNormSol Z₁ Z₀ * Z₀‖ ≤ ‖Z₁ - M * Z₀‖ := by
  rw [dmdMinNormSol_def]; exact Matrix.frobenius_norm_sub_pinv_mul_le Z₁ Z₀ M
/-- **Characterization of DMD least-squares minimizers**. -/
theorem forall_frobenius_norm_sub_mul_le_iff_dmdMinNormSol {Z₁ : Matrix q r₀ ℝ}
    {Z₀ : Matrix s r₀ ℝ} {M : Matrix q s ℝ} :
    (∀ B : Matrix q s ℝ, ‖Z₁ - M * Z₀‖ ≤ ‖Z₁ - B * Z₀‖) ↔ M * Z₀ = dmdMinNormSol Z₁ Z₀ * Z₀ := by
  rw [dmdMinNormSol_def]; exact Matrix.forall_frobenius_norm_sub_mul_le_iff
/-- **Minimum-Frobenius-norm optimality of `dmdMinNormSol Z₁ Z₀`**. -/
theorem frobenius_norm_dmdMinNormSol_le_of_isMin {Z₁ : Matrix q r₀ ℝ} {Z₀ : Matrix s r₀ ℝ}
    {M : Matrix q s ℝ} (hM : ∀ B : Matrix q s ℝ, ‖Z₁ - M * Z₀‖ ≤ ‖Z₁ - B * Z₀‖) :
    ‖dmdMinNormSol Z₁ Z₀‖ ≤ ‖M‖ := by
  have hmul := forall_frobenius_norm_sub_mul_le_iff_dmdMinNormSol.mp hM
  rw [dmdMinNormSol_def] at hmul ⊢; exact Matrix.frobenius_norm_mul_pinv_le_of_mul_eq hmul
/-- **Uniqueness of the minimum-Frobenius-norm DMD solution** among least-squares minimizers. -/
theorem eq_dmdMinNormSol_iff_norm_eq_of_isMin {Z₁ : Matrix q r₀ ℝ} {Z₀ : Matrix s r₀ ℝ}
    {M : Matrix q s ℝ} (hM : ∀ B : Matrix q s ℝ, ‖Z₁ - M * Z₀‖ ≤ ‖Z₁ - B * Z₀‖) :
    ‖M‖ = ‖dmdMinNormSol Z₁ Z₀‖ ↔ M = dmdMinNormSol Z₁ Z₀ := by
  have hmul := forall_frobenius_norm_sub_mul_le_iff_dmdMinNormSol.mp hM
  rw [dmdMinNormSol_def] at hmul ⊢; exact Matrix.frobenius_norm_eq_mul_pinv_iff_of_mul_eq hmul

end LeastSquaresOptimality

/-- **Sharp rank criterion for DMD least-squares uniqueness** under `[Nonempty (n ⊕ p)]`. -/
theorem dmdMinNormSol_unique_iff_rank_eq_add_card
    {n m p k : Type*} [Fintype n] [Fintype m] [Fintype p] [Fintype k] [Nonempty (n ⊕ p)]
    (Z₁ : Matrix (n ⊕ p) k ℝ) (X₀ : Matrix n k ℝ) (U₀ : Matrix m k ℝ) :
    (∀ M : Matrix (n ⊕ p) (n ⊕ m) ℝ, ‖Z₁ - M * dmdStateInputMat X₀ U₀‖ =
        ‖Z₁ - dmdMinNormSol Z₁ (dmdStateInputMat X₀ U₀) * dmdStateInputMat X₀ U₀‖ →
        M = dmdMinNormSol Z₁ (dmdStateInputMat X₀ U₀)) ↔
      (dmdStateInputMat X₀ U₀).rank = Fintype.card n + Fintype.card m := by
  rw [dmdMinNormSol_def, Matrix.forall_frobenius_norm_sub_mul_eq_imp_eq_iff_rank_eq_card,
    Fintype.card_sum]

/-- **Skinny-SVD Moore–Penrose pseudoinverse formula** (repaired transpose on `Vᵀ`). -/
theorem pinv_skinny_svd_eq {a b r : Type*} [Fintype a] [Fintype b] [Fintype r] [DecidableEq r]
    {V : Matrix a r ℝ} {S : Matrix r r ℝ} {W : Matrix b r ℝ}
    (hV : V.IsOrthonormalCols) (hS : IsUnit S) (hW : W.IsOrthonormalCols) :
    (V * S * Wᵀ).pinv = W * S⁻¹ * Vᵀ := by
  have hVtV := Matrix.isOrthonormalCols_iff.mp hV
  have hWtW := Matrix.isOrthonormalCols_iff.mp hW
  have hdet := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hAG : (V * S * Wᵀ) * (W * S⁻¹ * Vᵀ) = V * Vᵀ :=
    calc (V * S * Wᵀ) * (W * S⁻¹ * Vᵀ)
        = V * (S * (Wᵀ * W) * S⁻¹) * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = V * Vᵀ := by rw [hWtW, Matrix.mul_one, Matrix.mul_nonsing_inv S hdet, Matrix.mul_one]
  have hGA : (W * S⁻¹ * Vᵀ) * (V * S * Wᵀ) = W * Wᵀ :=
    calc (W * S⁻¹ * Vᵀ) * (V * S * Wᵀ)
        = W * (S⁻¹ * (Vᵀ * V) * S) * Wᵀ := by simp only [Matrix.mul_assoc]
      _ = W * Wᵀ := by rw [hVtV, Matrix.mul_one, Matrix.nonsing_inv_mul S hdet, Matrix.mul_one]
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hAG]; calc V * Vᵀ * (V * S * Wᵀ) = V * (Vᵀ * V) * S * Wᵀ := by simp only [Matrix.mul_assoc]
      _ = V * S * Wᵀ := by rw [hVtV, Matrix.mul_one]
  · rw [hGA]; calc W * Wᵀ * (W * S⁻¹ * Vᵀ)
        = W * (Wᵀ * W) * S⁻¹ * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = W * S⁻¹ * Vᵀ := by rw [hWtW, Matrix.mul_one]
  · rw [hAG, Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul,
      transpose_transpose]
  · rw [hGA, Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul,
      transpose_transpose]

/-- **Counterexample to the untransposed skinny-SVD pseudoinverse formula** on `Fin 2`. -/
theorem not_pinv_skinny_svd_untransposed_fin_two :
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1; let W : Matrix (Fin 2) (Fin 2) ℝ := 1
    V.IsOrthonormalCols ∧ IsUnit S ∧ W.IsOrthonormalCols ∧ (V * S * Wᵀ).pinv ≠ W * S⁻¹ * V := by
  intro V S W
  have hV : V.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hV, isUnit_one, Matrix.isOrthonormalCols_one, fun heq ↦ ?_⟩
  rw [pinv_skinny_svd_eq hV isUnit_one Matrix.isOrthonormalCols_one] at heq
  have h01 := congrFun (congrFun heq 0) 1; simp [V, S, W] at h01; norm_num at h01

end DMDMinNormAndSVD

section FiniteDiffAndReducedOI

/-- Forward finite-difference state derivative approximation `(1 / δ) • (x₁ - x₀)`. -/
noncomputable def finiteDiffState {n : Type*} (δ : ℝ) (x₀ x₁ : n → ℝ) : n → ℝ := (1 / δ) • (x₁ - x₀)
theorem finiteDiffState_def {n : Type*} (δ : ℝ) (x₀ x₁ : n → ℝ) :
    finiteDiffState δ x₀ x₁ = (1 / δ) • (x₁ - x₀) := by rfl
@[simp, grind =] theorem finiteDiffState_apply {n : Type*} (δ : ℝ) (x₀ x₁ : n → ℝ) (j : n) :
    finiteDiffState δ x₀ x₁ j = (1 / δ) * (x₁ j - x₀ j) := by rfl

/-- Exact equivalence between `HasDerivAt x x' t` and punctured convergence of `finiteDiffState`. -/
theorem hasDerivAt_iff_tendsto_finiteDiffState {n : Type*} [Finite n]
    {x : ℝ → n → ℝ} {x' : n → ℝ} {t : ℝ} :
    HasDerivAt x x' t ↔ Filter.Tendsto (fun δ ↦ finiteDiffState δ (x t) (x (t + δ)))
      (nhdsWithin 0 {0}ᶜ) (nhds x') := by
  let _ := Fintype.ofFinite n
  simpa only [finiteDiffState_def, one_div] using
    (hasDerivAt_iff_tendsto_slope_zero (f := x) (f' := x') (x := t))
/-- **Convergence of the finite-difference state approximation** along `nhdsWithin 0 {0}ᶜ`. -/
theorem tendsto_finiteDiffState_of_hasDerivAt {n : Type*} [Finite n]
    {x : ℝ → n → ℝ} {x' : n → ℝ} {t : ℝ} (hx : HasDerivAt x x' t) :
    Filter.Tendsto (fun δ ↦ finiteDiffState δ (x t) (x (t + δ))) (nhdsWithin 0 {0}ᶜ) (nhds x') :=
  hasDerivAt_iff_tendsto_finiteDiffState.mp hx
/-- Basis projection commutes with `finiteDiffState`. -/
theorem mulVec_transpose_finiteDiffState {n r : Type*} [Fintype n]
    (Φ : Matrix n r ℝ) (δ : ℝ) (x₀ x₁ : n → ℝ) :
    Φᵀ *ᵥ finiteDiffState δ x₀ x₁ = finiteDiffState δ (Φᵀ *ᵥ x₀) (Φᵀ *ᵥ x₁) := by
  rw [finiteDiffState_def, finiteDiffState_def, mulVec_smul, mulVec_sub]
/-- Reduced OI state-input matrix identity `Φᵀ * X₀` via `fromBlocks Φᵀ 0 0 1`. -/
theorem dmdStateInputMat_reduced {n r m k : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (Φ : Matrix n r ℝ) (X₀ : Matrix n k ℝ) (U₀ : Matrix m k ℝ) :
    dmdStateInputMat (Φᵀ * X₀) U₀ = fromBlocks Φᵀ 0 0 1 * dmdStateInputMat X₀ U₀ := by
  ext (j | j) i <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
/-- Reduced OI target-output matrix identity `Φᵀ * dX₀` via `fromBlocks Φᵀ 0 0 1`. -/
theorem dmdTargetOutputMat_reduced {n r p k : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (Φ : Matrix n r ℝ) (dX₀ : Matrix n k ℝ) (Y₀ : Matrix p k ℝ) :
    dmdTargetOutputMat (Φᵀ * dX₀) Y₀ = fromBlocks Φᵀ 0 0 1 * dmdTargetOutputMat dX₀ Y₀ := by
  ext (j | j) i <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
/-- If `Φ : Matrix n r ℝ` has orthonormal columns, `Φᵀ * (Φ * X_red) = X_red`. -/
theorem transpose_mul_reduced_snapshots_of_isOrthonormalCols {n r k : Type*}
    [Fintype n] [Fintype r] [DecidableEq r] {Φ : Matrix n r ℝ} (hΦ : Φ.IsOrthonormalCols)
    (X_red : Matrix r k ℝ) : Φᵀ * (Φ * X_red) = X_red := by
  rw [← Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hΦ, Matrix.one_mul]
/-- Active left singular vectors `colBlockLeft eRow V` of any `IsBlockSVD` have orthonormal columns.
-/
theorem isOrthonormalCols_svd_podBasis {n k r n₂ k₂ : Type*}
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] [DecidableEq r]
    {eRow : r ⊕ n₂ ≃ n} {eCol : r ⊕ k₂ ≃ k} {X₀ : Matrix n k ℝ} {V : Matrix n n ℝ} {d : r → ℝ}
    {W : Matrix k k ℝ} (hSVD : Matrix.IsBlockSVD eRow eCol X₀ V d W) :
    (Matrix.colBlockLeft eRow V).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext i j
  have hij := congrFun (congrFun hSVD.transpose_mul_left (eRow (Sum.inl i))) (eRow (Sum.inl j))
  simpa only [Matrix.mul_apply, transpose_apply, Matrix.colBlockLeft_apply, Matrix.one_apply,
    eRow.injective.eq_iff, Sum.inl.injEq] using hij

end FiniteDiffAndReducedOI

/-! ### 2. The Port-Hamiltonian DMD Optimization Problem (Section 3.1) -/

section PHDMDSnapshotMatrices
variable {n r m k : Type*}

/-- Midpoint state difference matrix with column `j` equal to `(1 / δt) • (x (j + 1) - x j)`. -/
noncomputable def midpointStateDiffMat (δt : ℝ) (M : ℕ) (x : ℕ → n → ℝ) : Matrix n (Fin M) ℝ :=
  Matrix.of fun l (j : Fin M) ↦ (1 / δt) * (x (j + 1) l - x j l)
theorem midpointStateDiffMat_def (δt : ℝ) (M : ℕ) (x : ℕ → n → ℝ) : midpointStateDiffMat δt M x =
    Matrix.of fun l (j : Fin M) ↦ (1 / δt) * (x (j + 1) l - x j l) := by rfl
@[simp, grind =] theorem midpointStateDiffMat_apply (δt : ℝ) (M : ℕ) (x : ℕ → n → ℝ) (l : n)
    (j : Fin M) : midpointStateDiffMat δt M x l j = (1 / δt) * (x (j + 1) l - x j l) := by rfl
@[simp] theorem col_midpointStateDiffMat (δt : ℝ) (M : ℕ) (x : ℕ → n → ℝ) (j : Fin M) :
    (midpointStateDiffMat δt M x).col j = (1 / δt) • (x (j + 1) - x j) := by ext l; rfl
/-- Midpoint state average matrix with column `j` equal to `(1 / 2) • (x (j + 1) + x j)`. -/
noncomputable def midpointStateAvgMat (M : ℕ) (x : ℕ → n → ℝ) : Matrix n (Fin M) ℝ :=
  Matrix.of fun l (j : Fin M) ↦ (1 / 2 : ℝ) * (x (j + 1) l + x j l)
theorem midpointStateAvgMat_def (M : ℕ) (x : ℕ → n → ℝ) : midpointStateAvgMat M x =
    Matrix.of fun l (j : Fin M) ↦ (1 / 2 : ℝ) * (x (j + 1) l + x j l) := by rfl
@[simp, grind =] theorem midpointStateAvgMat_apply (M : ℕ) (x : ℕ → n → ℝ) (l : n) (j : Fin M) :
    midpointStateAvgMat M x l j = (1 / 2 : ℝ) * (x (j + 1) l + x j l) := by rfl
@[simp] theorem col_midpointStateAvgMat (M : ℕ) (x : ℕ → n → ℝ) (j : Fin M) :
    (midpointStateAvgMat M x).col j = (1 / 2 : ℝ) • (x (j + 1) + x j) := by ext l; rfl
/-- Midpoint input average matrix with column `j` equal to `(1 / 2) • (u (j + 1) + u j)`. -/
noncomputable def midpointInputAvgMat (M : ℕ) (u : ℕ → m → ℝ) : Matrix m (Fin M) ℝ :=
  Matrix.of fun l (j : Fin M) ↦ (1 / 2 : ℝ) * (u (j + 1) l + u j l)
theorem midpointInputAvgMat_def (M : ℕ) (u : ℕ → m → ℝ) : midpointInputAvgMat M u =
    Matrix.of fun l (j : Fin M) ↦ (1 / 2 : ℝ) * (u (j + 1) l + u j l) := by rfl
@[simp, grind =] theorem midpointInputAvgMat_apply (M : ℕ) (u : ℕ → m → ℝ) (l : m) (j : Fin M) :
    midpointInputAvgMat M u l j = (1 / 2 : ℝ) * (u (j + 1) l + u j l) := by rfl
@[simp] theorem col_midpointInputAvgMat (M : ℕ) (u : ℕ → m → ℝ) (j : Fin M) :
    (midpointInputAvgMat M u).col j = (1 / 2 : ℝ) • (u (j + 1) + u j) := by ext l; rfl
/-- Midpoint output average matrix with column `j` equal to `(1 / 2) • (y (j + 1) + y j)`. -/
noncomputable def midpointOutputAvgMat (M : ℕ) (y : ℕ → m → ℝ) : Matrix m (Fin M) ℝ :=
  Matrix.of fun l (j : Fin M) ↦ (1 / 2 : ℝ) * (y (j + 1) l + y j l)
theorem midpointOutputAvgMat_def (M : ℕ) (y : ℕ → m → ℝ) : midpointOutputAvgMat M y =
    Matrix.of fun l (j : Fin M) ↦ (1 / 2 : ℝ) * (y (j + 1) l + y j l) := by rfl
@[simp, grind =] theorem midpointOutputAvgMat_apply (M : ℕ) (y : ℕ → m → ℝ) (l : m) (j : Fin M) :
    midpointOutputAvgMat M y l j = (1 / 2 : ℝ) * (y (j + 1) l + y j l) := by rfl
@[simp] theorem col_midpointOutputAvgMat (M : ℕ) (y : ℕ → m → ℝ) (j : Fin M) :
    (midpointOutputAvgMat M y).col j = (1 / 2 : ℝ) • (y (j + 1) + y j) := by ext l; rfl

section ReducedTarget
variable [Fintype n] [Fintype r] (H : Matrix n n ℝ) (Φ : Matrix n r ℝ)
  (W_dot : Matrix n k ℝ) (Y_hat : Matrix m k ℝ)
/-- Reduced pHDMD target matrix `fromRows (Φᵀ * H * Φ * Φᵀ * W_dot) (-Y_hat)`. -/
def phDMDTargetMat : Matrix (r ⊕ m) k ℝ := Matrix.fromRows (Φᵀ * H * Φ * Φᵀ * W_dot) (-Y_hat)
theorem phDMDTargetMat_def :
    phDMDTargetMat H Φ W_dot Y_hat = Matrix.fromRows (Φᵀ * H * Φ * Φᵀ * W_dot) (-Y_hat) := by rfl
@[simp, grind =] theorem phDMDTargetMat_apply_inl (j : r) (i : k) :
    phDMDTargetMat H Φ W_dot Y_hat (Sum.inl j) i = (Φᵀ * H * Φ * Φᵀ * W_dot) j i := by rfl
@[simp, grind =] theorem phDMDTargetMat_apply_inr (j : m) (i : k) :
    phDMDTargetMat H Φ W_dot Y_hat (Sum.inr j) i = -Y_hat j i := by rfl
end ReducedTarget
/-- Full-order specialization of `phDMDTargetMat` at `Φ = 1`. -/
@[simp] theorem phDMDTargetMat_one [Fintype n] [DecidableEq n] (H : Matrix n n ℝ)
    (W_dot : Matrix n k ℝ) (Y_hat : Matrix m k ℝ) :
    phDMDTargetMat H (1 : Matrix n n ℝ) W_dot Y_hat = Matrix.fromRows (H * W_dot) (-Y_hat) := by
  rw [phDMDTargetMat_def, transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]

section ReducedReg
variable [Fintype n] (Φ : Matrix n r ℝ) (X_hat : Matrix n k ℝ) (U_hat : Matrix m k ℝ)
/-- Reduced pHDMD regressor matrix `fromRows (Φᵀ * X_hat) U_hat`. -/
def phDMDRegressorMat : Matrix (r ⊕ m) k ℝ := Matrix.fromRows (Φᵀ * X_hat) U_hat
theorem phDMDRegressorMat_def :
    phDMDRegressorMat Φ X_hat U_hat = Matrix.fromRows (Φᵀ * X_hat) U_hat := by rfl
@[simp, grind =] theorem phDMDRegressorMat_apply_inl (j : r) (i : k) :
    phDMDRegressorMat Φ X_hat U_hat (Sum.inl j) i = (Φᵀ * X_hat) j i := by rfl
@[simp, grind =] theorem phDMDRegressorMat_apply_inr (j : m) (i : k) :
    phDMDRegressorMat Φ X_hat U_hat (Sum.inr j) i = U_hat j i := by rfl
end ReducedReg
/-- Full-order specialization of `phDMDRegressorMat` at `Φ = 1`. -/
@[simp] theorem phDMDRegressorMat_one [Fintype n] [DecidableEq n] (X_hat : Matrix n k ℝ)
    (U_hat : Matrix m k ℝ) :
    phDMDRegressorMat (1 : Matrix n n ℝ) X_hat U_hat = Matrix.fromRows X_hat U_hat := by
  rw [phDMDRegressorMat_def, transpose_one, Matrix.one_mul]

end PHDMDSnapshotMatrices

section PHDMDFeasibilityAndConsistency

section FeasDefs
variable {q : Type*}
/-- **Port-Hamiltonian DMD structural feasibility predicate**: `Jᵀ = -J ∧ R.PosSemidef`. -/
def IsPHDMDFeasible (J R : Matrix q q ℝ) : Prop := Jᵀ = -J ∧ R.PosSemidef
theorem isPHDMDFeasible_def (J R : Matrix q q ℝ) :
    IsPHDMDFeasible J R ↔ Jᵀ = -J ∧ R.PosSemidef := Iff.rfl
@[simp, grind =] theorem isPHDMDFeasible_iff {J R : Matrix q q ℝ} :
    IsPHDMDFeasible J R ↔ Jᵀ = -J ∧ R.PosSemidef := Iff.rfl
/-- Skew-symmetry `Jᵀ = -J` extracted from `IsPHDMDFeasible`. -/
theorem IsPHDMDFeasible.skewSymm_J {J R : Matrix q q ℝ} (h : IsPHDMDFeasible J R) : Jᵀ = -J := h.1
/-- Positive semidefiniteness `R.PosSemidef` extracted from `IsPHDMDFeasible`. -/
theorem IsPHDMDFeasible.posSemidef_R {J R : Matrix q q ℝ} (h : IsPHDMDFeasible J R) :
    R.PosSemidef := h.2
/-- Symmetry `R.IsSymm` extracted from `IsPHDMDFeasible`. -/
theorem IsPHDMDFeasible.isSymm_R {J R : Matrix q q ℝ} (h : IsPHDMDFeasible J R) :
    R.IsSymm := isSymm_of_posSemidef h.2
/-- The zero pair `(0, 0)` satisfies `IsPHDMDFeasible`. -/
theorem isPHDMDFeasible_zero : IsPHDMDFeasible (0 : Matrix q q ℝ) 0 :=
  ⟨by simp, Matrix.PosSemidef.zero⟩
/-- At zero dissipation `R = 0`, `IsPHDMDFeasible J 0` reduces to skew-symmetry `Jᵀ = -J`. -/
theorem isPHDMDFeasible_zero_right {J : Matrix q q ℝ} : IsPHDMDFeasible J 0 ↔ Jᵀ = -J := by
  simp [isPHDMDFeasible_iff, Matrix.PosSemidef.zero]
end FeasDefs

section MinDefs
variable {q k : Type*} [Fintype q] [Fintype k]
/-- **Port-Hamiltonian DMD global minimizer predicate**. -/
def IsPHDMDMin (Z T : Matrix q k ℝ) (J R : Matrix q q ℝ) : Prop := IsPHDMDFeasible J R ∧
    ∀ J' R' : Matrix q q ℝ, IsPHDMDFeasible J' R' → ‖Z - (J - R) * T‖ ≤ ‖Z - (J' - R') * T‖
theorem isPHDMDMin_def (Z T : Matrix q k ℝ) (J R : Matrix q q ℝ) :
    IsPHDMDMin Z T J R ↔ IsPHDMDFeasible J R ∧
      ∀ J' R' : Matrix q q ℝ, IsPHDMDFeasible J' R' →
        ‖Z - (J - R) * T‖ ≤ ‖Z - (J' - R') * T‖ := Iff.rfl
@[simp, grind =] theorem isPHDMDMin_iff {Z T : Matrix q k ℝ} {J R : Matrix q q ℝ} :
    IsPHDMDMin Z T J R ↔ IsPHDMDFeasible J R ∧
      ∀ J' R' : Matrix q q ℝ, IsPHDMDFeasible J' R' →
        ‖Z - (J - R) * T‖ ≤ ‖Z - (J' - R') * T‖ := Iff.rfl
/-- Structural feasibility extracted from `IsPHDMDMin`. -/
theorem IsPHDMDMin.feasible {Z T : Matrix q k ℝ} {J R : Matrix q q ℝ} (h : IsPHDMDMin Z T J R) :
    IsPHDMDFeasible J R := h.1
/-- Residual optimality inequality extracted from `IsPHDMDMin`. -/
theorem IsPHDMDMin.norm_sub_mul_le {Z T : Matrix q k ℝ} {J R : Matrix q q ℝ}
    (h : IsPHDMDMin Z T J R) {J' R' : Matrix q q ℝ} (h' : IsPHDMDFeasible J' R') :
    ‖Z - (J - R) * T‖ ≤ ‖Z - (J' - R') * T‖ := h.2 J' R' h'
/-- Any feasible pair `(J, R)` achieving `Z - (J - R) * T = 0` solves `IsPHDMDMin Z T J R`. -/
theorem isPHDMDMin_of_sub_mul_eq_zero {Z T : Matrix q k ℝ} {J R : Matrix q q ℝ}
    (hFeas : IsPHDMDFeasible J R) (hZero : Z - (J - R) * T = 0) : IsPHDMDMin Z T J R :=
  ⟨hFeas, fun _ _ _ ↦ by rw [hZero, norm_zero]; exact norm_nonneg _⟩
end MinDefs

section DiscreteConsistency
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
  {H J₀ R₀ : Matrix n n ℝ} {G P : Matrix n m ℝ} {S N : Matrix m m ℝ}
  {δt : ℝ} {x : ℕ → n → ℝ} {u y : ℕ → m → ℝ}

/-- **Exact consistency of full-order pHDMD with discrete-time port-Hamiltonian trajectories**. -/
theorem phDMD_residual_eq_zero_of_satisfiesDiscretePH
    (htraj : SatisfiesDiscretePH H J₀ R₀ G P S N δt x u y) (M : ℕ) :
    phDMDTargetMat H (1 : Matrix n n ℝ) (midpointStateDiffMat δt M x) (midpointOutputAvgMat M y) -
      (fromBlocks J₀ G (-Gᵀ) N - fromBlocks R₀ P Pᵀ S) *
        phDMDRegressorMat (1 : Matrix n n ℝ) (midpointStateAvgMat M x) (midpointInputAvgMat M u) =
      0 := by
  rw [sub_eq_zero]; ext s j
  have hs := congrFun ((satisfiesDiscretePHStep_iff_block_eq H J₀ R₀ G P S N δt
    (x j) (x (j + 1)) (u j) (u (j + 1)) (y j) (y (j + 1))).mp
    (satisfiesDiscretePH_iff.mp htraj j)) s
  have hreg : (fun a : n ⊕ m ↦ phDMDRegressorMat (1 : Matrix n n ℝ)
        (midpointStateAvgMat M x) (midpointInputAvgMat M u) a j) =
      Sum.elim ((1 / 2 : ℝ) • (x (j + 1) + x j)) ((1 / 2 : ℝ) • (u (j + 1) + u j)) := by
    ext (i | i) <;> simp <;> ring
  have htarg : phDMDTargetMat H (1 : Matrix n n ℝ)
        (midpointStateDiffMat δt M x) (midpointOutputAvgMat M y) s j =
      Sum.elim (H *ᵥ ((1 / δt) • (x (j + 1) - x j))) (-((1 / 2 : ℝ) • (y (j + 1) + y j))) s := by
    rcases s with i | i
    · simp [Matrix.mul_apply, mulVec, dotProduct]
    · simp; ring
  rw [htarg, hs, ← hreg]; simp only [Matrix.mul_apply, mulVec, dotProduct]

/-- Under `IsCoEnergyPHStructure` and `SatisfiesDiscretePH`, the co-energy block matrices
`(fromBlocks J₀ G (-Gᵀ) N, fromBlocks R₀ P Pᵀ S)` solve `IsPHDMDMin`. -/
theorem isPHDMDMin_of_satisfiesDiscretePH (hPH : IsCoEnergyPHStructure H J₀ R₀ G P S N)
    (htraj : SatisfiesDiscretePH H J₀ R₀ G P S N δt x u y) (M : ℕ) :
    IsPHDMDMin
      (phDMDTargetMat H (1 : Matrix n n ℝ) (midpointStateDiffMat δt M x) (midpointOutputAvgMat M y))
      (phDMDRegressorMat (1 : Matrix n n ℝ) (midpointStateAvgMat M x) (midpointInputAvgMat M u))
      (fromBlocks J₀ G (-Gᵀ) N) (fromBlocks R₀ P Pᵀ S) := by
  have hdef := (isCoEnergyPHStructure_def H J₀ R₀ G P S N).mp hPH
  exact isPHDMDMin_of_sub_mul_eq_zero ⟨hdef.2.1, hdef.2.2⟩
    (phDMD_residual_eq_zero_of_satisfiesDiscretePH htraj M)

end DiscreteConsistency

/-- **Congruence invariance of `IsPHDMDFeasible`** along any rectangular `P : Matrix q q' ℝ`. -/
theorem IsPHDMDFeasible.congruence {q q' : Type*} [Fintype q] [Finite q']
    {J R : Matrix q q ℝ} (h : IsPHDMDFeasible J R) (P : Matrix q q' ℝ) :
    IsPHDMDFeasible (Pᵀ * J * P) (Pᵀ * R * P) :=
  ⟨Dynamics.congruence_skewSymm h.1 P, Dynamics.congruence_posSemidef h.2 P⟩
/-- Block congruence invariance of `IsPHDMDFeasible` along `fromBlocks Φ 0 0 1`. -/
theorem IsPHDMDFeasible.congruence_fromBlocks {n r m : Type*}
    [Fintype n] [Finite r] [Fintype m] [DecidableEq m]
    {J R : Matrix (n ⊕ m) (n ⊕ m) ℝ} (h : IsPHDMDFeasible J R) (Φ : Matrix n r ℝ) :
    IsPHDMDFeasible ((fromBlocks Φ 0 0 (1 : Matrix m m ℝ))ᵀ * J * fromBlocks Φ 0 0 1)
      ((fromBlocks Φ 0 0 (1 : Matrix m m ℝ))ᵀ * R * fromBlocks Φ 0 0 1) :=
  h.congruence (fromBlocks Φ 0 0 1)

/-- Canonical co-energy block decomposition of any `(J, R)` satisfying `IsPHDMDFeasible`. -/
theorem fromBlocks_toBlocks_of_isPHDMDFeasible {r m : Type*}
    {J R : Matrix (r ⊕ m) (r ⊕ m) ℝ} (h : IsPHDMDFeasible J R) :
    J = fromBlocks J.toBlocks₁₁ J.toBlocks₁₂ (-(J.toBlocks₁₂)ᵀ) J.toBlocks₂₂ ∧
      R = fromBlocks R.toBlocks₁₁ R.toBlocks₁₂ (R.toBlocks₁₂)ᵀ R.toBlocks₂₂ := by
  have hJ21 : J.toBlocks₂₁ = -(J.toBlocks₁₂)ᵀ := Matrix.ext fun i j ↦ by
    change J (Sum.inr i) (Sum.inl j) = -J (Sum.inl j) (Sum.inr i)
    simpa only [transpose_apply, Matrix.neg_apply] using
      congrFun (congrFun h.skewSymm_J (Sum.inl j)) (Sum.inr i)
  have hR21 : R.toBlocks₂₁ = (R.toBlocks₁₂)ᵀ := Matrix.ext fun i j ↦ by
    change R (Sum.inr i) (Sum.inl j) = R (Sum.inl j) (Sum.inr i)
    simpa only [transpose_apply] using congrFun (congrFun h.isSymm_R.eq (Sum.inl j)) (Sum.inr i)
  exact ⟨by conv_lhs => rw [← fromBlocks_toBlocks J, hJ21],
    by conv_lhs => rw [← fromBlocks_toBlocks R, hR21]⟩
/-- **Direct extraction of a continuous-time reduced port-Hamiltonian realization** from any
feasible `(J, R)` on `r ⊕ m`, `H.PosDef`, and injective `Φ.mulVec`. -/
theorem isCoEnergyPHStructure_of_isPHDMDFeasible {n r m : Type*} [Fintype n] [Fintype r]
    {H : Matrix n n ℝ} {Φ : Matrix n r ℝ} {J R : Matrix (r ⊕ m) (r ⊕ m) ℝ}
    (hFeas : IsPHDMDFeasible J R) (hH : H.PosDef) (hΦ : Function.Injective Φ.mulVec) :
    IsCoEnergyPHStructure (Φᵀ * H * Φ)
      J.toBlocks₁₁ R.toBlocks₁₁ J.toBlocks₁₂ R.toBlocks₁₂ R.toBlocks₂₂ J.toBlocks₂₂ := by
  rw [isCoEnergyPHStructure_iff]; obtain ⟨_, hReq⟩ := fromBlocks_toBlocks_of_isPHDMDFeasible hFeas
  exact ⟨Dynamics.congruence_posDef hH hΦ,
    Matrix.ext fun i j ↦ congrFun (congrFun hFeas.skewSymm_J (Sum.inl i)) (Sum.inl j),
    Matrix.ext fun i j ↦ congrFun (congrFun hFeas.skewSymm_J (Sum.inr i)) (Sum.inr j),
    hReq ▸ hFeas.posSemidef_R⟩
end PHDMDFeasibilityAndConsistency

/-! ### 3. Convexity and Unconditional Solvability of pHDMD -/

section PHDMDConvexityAndExistence
/-- The pHDMD feasible set `{(J, R) | IsPHDMDFeasible J R}` is convex over `ℝ`. -/
theorem convex_isPHDMDFeasible (q : Type*) :
    Convex ℝ {p : Matrix q q ℝ × Matrix q q ℝ | IsPHDMDFeasible p.1 p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb _; rw [Set.mem_ofPred_eq, isPHDMDFeasible_iff] at hp₁ hp₂ ⊢
  refine ⟨?_, (hp₁.2.smul ha).add (hp₂.2.smul hb)⟩
  simp only [Prod.fst_add, Prod.smul_fst, transpose_add, transpose_smul, hp₁.1, hp₂.1,
    smul_neg, neg_add]
/-- The pHDMD Frobenius residual `(J, R) ↦ ‖Z - (J - R) * T‖` is convex on the feasible set. -/
theorem convexOn_phDMDObj {q k : Type*} [Fintype q] [Fintype k] (Z T : Matrix q k ℝ) :
    ConvexOn ℝ {p : Matrix q q ℝ × Matrix q q ℝ | IsPHDMDFeasible p.1 p.2}
      (fun p ↦ ‖Z - (p.1 - p.2) * T‖) := by
  refine ⟨convex_isPHDMDFeasible q, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  have haff : Z - ((a • p₁ + b • p₂).1 - (a • p₁ + b • p₂).2) * T =
      a • (Z - (p₁.1 - p₁.2) * T) + b • (Z - (p₂.1 - p₂.2) * T) := by
    conv_lhs => rw [show Z = a • Z + b • Z by rw [← add_smul, hab, one_smul]]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Matrix.sub_mul,
      Matrix.add_mul, Matrix.smul_mul, smul_sub]; abel
  calc ‖Z - ((a • p₁ + b • p₂).1 - (a • p₁ + b • p₂).2) * T‖
      = ‖a • (Z - (p₁.1 - p₁.2) * T) + b • (Z - (p₂.1 - p₂.2) * T)‖ := congrArg norm haff
    _ ≤ ‖a • (Z - (p₁.1 - p₁.2) * T)‖ + ‖b • (Z - (p₂.1 - p₂.2) * T)‖ := norm_add_le _ _
    _ = a * ‖Z - (p₁.1 - p₁.2) * T‖ + b * ‖Z - (p₂.1 - p₂.2) * T‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

private lemma exists_active_block_min {r : Type*} [Fintype r] [DecidableEq r]
    (Z₁₁ : Matrix r r ℝ) {d : r → ℝ} (hd : ∀ i, 0 < d i) :
    ∃ J₁₁ R₁₁ : Matrix r r ℝ, IsPHDMDFeasible J₁₁ R₁₁ ∧
      ∀ J' R' : Matrix r r ℝ, IsPHDMDFeasible J' R' →
        ‖Z₁₁ - (J₁₁ - R₁₁) * diagonal d‖ ≤ ‖Z₁₁ - (J' - R') * diagonal d‖ := by
  let S : Set (Matrix r r ℝ × Matrix r r ℝ) := {p | IsPHDMDFeasible p.1 p.2}
  have hS_closed : IsClosed S := by
    have heq : S = {p | p.1ᵀ = -p.1} ∩ ({p | p.2ᵀ = p.2} ∩
        ⋂ x : r → ℝ, {p | 0 ≤ Dynamics.dotProductCLM x (p.2 *ᵥ x)}) := by
      ext ⟨J, R⟩; simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        isPHDMDFeasible_iff, Dynamics.dotProductCLM_apply]
      refine and_congr_right fun _ ↦ ⟨fun hR ↦ ⟨(isSymm_of_posSemidef hR).eq, fun x ↦ ?_⟩,
        fun ⟨hRsym, hquad⟩ ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
          (by rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial])
          (fun x ↦ by simpa only [star_trivial] using hquad x)⟩
      simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg x
    rw [heq]; exact (isClosed_eq continuous_fst.matrix_transpose continuous_fst.neg).inter
      ((isClosed_eq continuous_snd.matrix_transpose continuous_snd).inter
        (isClosed_iInter fun x ↦ isClosed_le continuous_const
          ((Dynamics.dotProductCLM x).continuous.comp
            (continuous_snd.matrix_mulVec continuous_const))))
  let g : Matrix r r ℝ × Matrix r r ℝ → ℝ := fun p ↦ ‖Z₁₁ - (p.1 - p.2) * diagonal d‖
  let B : ℝ := 2 * ‖Z₁₁‖ * ‖diagonal d⁻¹‖
  let K : Set (Matrix r r ℝ × Matrix r r ℝ) := S ∩ Metric.closedBall 0 B
  have h0_mem : (0 : Matrix r r ℝ × Matrix r r ℝ) ∈ K :=
    ⟨isPHDMDFeasible_zero, Metric.mem_closedBall_self (by positivity)⟩
  have hg_cont : Continuous g := Continuous.norm
    (continuous_const.sub ((continuous_fst.sub continuous_snd).matrix_mul continuous_const))
  have hK_comp : IsCompact K := (isCompact_closedBall 0 B).inter_left hS_closed
  obtain ⟨⟨J₀, R₀⟩, hp₀_mem, hp₀_min⟩ := hK_comp.exists_isMinOn ⟨0, h0_mem⟩ hg_cont.continuousOn
  have hp₀_all : ∀ p ∈ K, g (J₀, R₀) ≤ g p := isMinOn_iff.mp hp₀_min
  have hp₀_zero : g (J₀, R₀) ≤ ‖Z₁₁‖ := by simpa [g] using hp₀_all 0 h0_mem
  have hdd' : diagonal d * diagonal d⁻¹ = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hd i).ne'
  refine ⟨J₀, R₀, hp₀_mem.1, fun J' R' hFeas' ↦ ?_⟩
  by_cases hle : g (J', R') ≤ ‖Z₁₁‖
  · refine hp₀_all (J', R') ⟨hFeas', ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    have hmul_le : ‖(J' - R') * diagonal d‖ ≤ 2 * ‖Z₁₁‖ := by
      have htri := norm_sub_le Z₁₁ (Z₁₁ - (J' - R') * diagonal d); rw [sub_sub_cancel] at htri
      linarith
    have hJR_le : ‖J' - R'‖ ≤ B :=
      calc ‖J' - R'‖ = ‖((J' - R') * diagonal d) * diagonal d⁻¹‖ := by
            rw [Matrix.mul_assoc, hdd', Matrix.mul_one]
        _ ≤ ‖(J' - R') * diagonal d‖ * ‖diagonal d⁻¹‖ := frobenius_norm_mul _ _
        _ ≤ 2 * ‖Z₁₁‖ * ‖diagonal d⁻¹‖ := mul_le_mul_of_nonneg_right hmul_le (norm_nonneg _)
    have hsym : (J' - R').symPart = -R' := by
      rw [symPart_sub, (symPart_eq_zero_iff J').mpr hFeas'.skewSymm_J,
        (symPart_eq_self_iff R').mpr hFeas'.isSymm_R, zero_sub]
    have hskew : (J' - R').skewPart = J' := by
      rw [skewPart_sub, (skewPart_eq_self_iff J').mpr hFeas'.skewSymm_J,
        (skewPart_eq_zero_iff R').mpr hFeas'.isSymm_R, sub_zero]
    have hpyth : ‖J' - R'‖ ^ 2 = ‖R'‖ ^ 2 + ‖J'‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_symPart_add_skewPart (J' - R'), hsym, hskew, norm_neg]
    exact ⟨(le_of_sq_le_sq (by linarith [sq_nonneg ‖R'‖]) (norm_nonneg _)).trans hJR_le,
      (le_of_sq_le_sq (by linarith [sq_nonneg ‖J'‖]) (norm_nonneg _)).trans hJR_le⟩
  · exact hp₀_zero.trans (le_of_not_ge hle)

private lemma residual_norm_sq_blocks_general {q k r q₂ k₂ : Type*}
    [Fintype q] [DecidableEq q] [Fintype k] [DecidableEq k] [Fintype r] [DecidableEq r]
    [Fintype q₂] [Fintype k₂] {eRow : r ⊕ q₂ ≃ q} {eCol : r ⊕ k₂ ≃ k}
    {T : Matrix q k ℝ} {V : Matrix q q ℝ} {d : r → ℝ} {W : Matrix k k ℝ}
    (hSVD : Matrix.IsBlockSVD eRow eCol T V d W) (Z : Matrix q k ℝ) (M : Matrix q q ℝ) :
    ‖Z - M * T‖ ^ 2 =
      ‖Matrix.blockX eCol eRow W V Z - Matrix.blockX eRow eRow V V M * diagonal d‖ ^ 2 +
      ‖Matrix.blockY eCol eRow W V Z‖ ^ 2 +
      ‖Matrix.blockZ eCol eRow W V Z - Matrix.blockZ eRow eRow V V M * diagonal d‖ ^ 2 +
      ‖Matrix.blockW eCol eRow W V Z‖ ^ 2 := by
  set B₁₁ := Matrix.blockX eRow eRow V V M; set B₁₂ := Matrix.blockY eRow eRow V V M
  set B₂₁ := Matrix.blockZ eRow eRow V V M; set B₂₂ := Matrix.blockW eRow eRow V V M
  have hZ : Z = Matrix.blockReconstruct eCol eRow W V (Matrix.blockX eCol eRow W V Z)
      (Matrix.blockY eCol eRow W V Z) (Matrix.blockZ eCol eRow W V Z)
      (Matrix.blockW eCol eRow W V Z) :=
    (Matrix.blockReconstruct_blocks hSVD.mem_orthogonalGroup_right
      hSVD.mem_orthogonalGroup_left Z).symm
  have hM : M = Matrix.blockReconstruct eRow eRow V V B₁₁ B₁₂ B₂₁ B₂₂ :=
    (Matrix.blockReconstruct_blocks hSVD.mem_orthogonalGroup_left
      hSVD.mem_orthogonalGroup_left M).symm
  have hr (A : Matrix (r ⊕ q₂) (r ⊕ q₂) ℝ) (B : Matrix (r ⊕ q₂) (r ⊕ k₂) ℝ) :
      reindex eRow eRow A * reindex eRow eCol B = reindex eRow eCol (A * B) := by
    ext i j; simp only [Matrix.mul_apply, reindex_apply, submatrix_apply, ← eRow.sum_comp]; simp
  have hMT : M * T =
      V * reindex eRow eCol (fromBlocks (B₁₁ * diagonal d) 0 (B₂₁ * diagonal d) 0) * Wᵀ := by
    conv_lhs => rw [hM, hSVD.eq_mul]
    rw [Matrix.blockReconstruct_def]
    calc V * reindex eRow eRow (fromBlocks B₁₁ B₁₂ B₂₁ B₂₂) * Vᵀ *
          (V * reindex eRow eCol (fromBlocks (diagonal d) 0 0 0) * Wᵀ)
        = V * (reindex eRow eRow (fromBlocks B₁₁ B₁₂ B₂₁ B₂₂) * (Vᵀ * V) *
          reindex eRow eCol (fromBlocks (diagonal d) 0 0 0)) * Wᵀ := by simp only [Matrix.mul_assoc]
      _ = V * reindex eRow eCol (fromBlocks (B₁₁ * diagonal d) 0 (B₂₁ * diagonal d) 0) * Wᵀ := by
          rw [hSVD.transpose_mul_left, Matrix.mul_one, hr]; simp [fromBlocks_multiply]
  have hdiff : Z - M * T = V * reindex eRow eCol (fromBlocks
      (Matrix.blockX eCol eRow W V Z - B₁₁ * diagonal d) (Matrix.blockY eCol eRow W V Z)
      (Matrix.blockZ eCol eRow W V Z - B₂₁ * diagonal d) (Matrix.blockW eCol eRow W V Z)) * Wᵀ := by
    conv_lhs => rw [hZ, hMT]
    rw [Matrix.blockReconstruct_def, ← Matrix.sub_mul, ← Matrix.mul_sub]; congr 2
    ext a b; rcases ha : eRow.symm a with i | i <;> rcases hb : eCol.symm b with j | j <;>
      simp [ha, hb]
  have hre_sq (X : Matrix (r ⊕ q₂) (r ⊕ k₂) ℝ) : ‖reindex eRow eCol X‖ ^ 2 = ‖X‖ ^ 2 := by
    rw [frobenius_norm_sq_real, frobenius_norm_sq_real, ← eRow.sum_comp]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← eCol.sum_comp]; simp
  rw [hdiff, frobenius_norm_conj_orthogonal_both hSVD.mem_orthogonalGroup_left
    hSVD.mem_orthogonalGroup_right, hre_sq, frobenius_norm_sq_fromBlocks]

/-- **Unconditional solvability of the port-Hamiltonian DMD problem**: for all finite index types
`q, k` and all data matrices `Z, T : Matrix q k ℝ` (including rank-deficient `T`), there exists a
global minimizer `(J, R)` satisfying `IsPHDMDMin Z T J R`. -/
theorem exists_isPHDMDMin {q k : Type*} [Fintype q] [Fintype k]
    (Z T : Matrix q k ℝ) : ∃ J R : Matrix q q ℝ, IsPHDMDMin Z T J R := by
  classical
  obtain ⟨eRow, eCol, V, d, W, hSVD⟩ := Matrix.exists_isBlockSVD T
  have hV : V ∈ orthogonalGroup q ℝ := hSVD.mem_orthogonalGroup_left
  let Z₁₁ := Matrix.blockX eCol eRow W V Z; let Z₂₁ := Matrix.blockZ eCol eRow W V Z
  obtain ⟨J₁₁, R₁₁, hFeas₁₁, hMin₁₁⟩ := exists_active_block_min Z₁₁ hSVD.pos
  let Z₀_blk : Matrix (Fin (Fintype.card q - T.rank)) (Fin (Fintype.card q - T.rank)) ℝ := 0
  let J₀ := Matrix.blockReconstruct eRow eRow V V J₁₁ (-(diagonal d⁻¹ * Z₂₁ᵀ))
    (Z₂₁ * diagonal d⁻¹) Z₀_blk
  let R₀ := Matrix.blockReconstruct eRow eRow V V R₁₁ 0 0 Z₀_blk
  have hJ₀_skew : J₀ᵀ = -J₀ := by
    simp only [J₀, Z₀_blk, Matrix.blockReconstruct_eq_sum, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, transpose_add, transpose_mul, transpose_transpose, hFeas₁₁.skewSymm_J,
      transpose_neg, diagonal_transpose, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]; abel
  have hR₀_psd : R₀.PosSemidef := by
    have hR₀_sum : R₀ = ((Matrix.colBlockLeft eRow V)ᵀ)ᵀ * R₁₁ * (Matrix.colBlockLeft eRow V)ᵀ := by
      simp only [R₀, Z₀_blk, Matrix.blockReconstruct_eq_sum, Matrix.mul_zero, Matrix.zero_mul,
        add_zero, transpose_transpose]
    rw [hR₀_sum]
    exact Dynamics.congruence_posSemidef hFeas₁₁.posSemidef_R (Matrix.colBlockLeft eRow V)ᵀ
  refine ⟨J₀, R₀, ⟨hJ₀_skew, hR₀_psd⟩, fun J' R' hFeas' ↦ le_of_sq_le_sq ?_ (norm_nonneg _)⟩
  rw [residual_norm_sq_blocks_general hSVD Z (J₀ - R₀),
    residual_norm_sq_blocks_general hSVD Z (J' - R')]
  have hX_sub (A B : Matrix q q ℝ) : Matrix.blockX eRow eRow V V (A - B) =
      Matrix.blockX eRow eRow V V A - Matrix.blockX eRow eRow V V B :=
    Matrix.ext fun i j ↦ by simp [Matrix.blockX_apply, Matrix.mul_sub, Matrix.sub_mul]
  have hZ_sub (A B : Matrix q q ℝ) : Matrix.blockZ eRow eRow V V (A - B) =
      Matrix.blockZ eRow eRow V V A - Matrix.blockZ eRow eRow V V B :=
    Matrix.ext fun i j ↦ by simp [Matrix.blockZ_apply, Matrix.mul_sub, Matrix.sub_mul]
  have hdd : diagonal d⁻¹ * diagonal d = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact inv_mul_cancel₀ (hSVD.pos i).ne'
  have hZ₀_cancel : Z₂₁ - Matrix.blockZ eRow eRow V V (J₀ - R₀) * diagonal d = 0 := by
    rw [hZ_sub, Matrix.blockZ_blockReconstruct hV hV, Matrix.blockZ_blockReconstruct hV hV,
      sub_zero, Matrix.mul_assoc, hdd, Matrix.mul_one, sub_self]
  have hFeas₁₁' : IsPHDMDFeasible
      (Matrix.blockX eRow eRow V V J') (Matrix.blockX eRow eRow V V R') :=
    ⟨by rw [← Matrix.blockX_transpose, hFeas'.skewSymm_J]; ext i j; simp [Matrix.blockX_apply],
      (Dynamics.congruence_posSemidef hFeas'.posSemidef_R V).submatrix (eRow ∘ Sum.inl)⟩
  have hle₁₁ := pow_le_pow_left₀ (norm_nonneg _) (hMin₁₁ _ _ hFeas₁₁') 2
  rw [hX_sub, Matrix.blockX_blockReconstruct hV hV, Matrix.blockX_blockReconstruct hV hV,
    hZ₀_cancel, norm_zero, zero_pow two_ne_zero, add_zero, hX_sub J' R']
  linarith [sq_nonneg ‖Z₂₁ - Matrix.blockZ eRow eRow V V (J' - R') * diagonal d‖]
end PHDMDConvexityAndExistence

/-! ### 4. Special Cases (Lossless & Dissipative Hamiltonian) and Joint-`H` Non-Solvability -/

section SpecialCases
variable {q k : Type*} [Fintype q] [Fintype k]
/-- **Lossless (`R = 0`) equivalence with skew-symmetric Procrustes**. -/
theorem isSkewProcrustesMin_iff_phDMD_zero_dissipation (Z T : Matrix q k ℝ) (J : Matrix q q ℝ) :
    Matrix.IsSkewProcrustesMin T Z J ↔ IsPHDMDFeasible J 0 ∧
      ∀ J' : Matrix q q ℝ, IsPHDMDFeasible J' 0 → ‖Z - (J - 0) * T‖ ≤ ‖Z - (J' - 0) * T‖ := by
  rw [Matrix.isSkewProcrustesMin_iff]; simp only [isPHDMDFeasible_zero_right, sub_zero]
/-- Whenever `(J, 0)` solves `IsPHDMDMin Z T J 0`, `J` solves `Matrix.IsSkewProcrustesMin T Z J`. -/
theorem IsPHDMDMin.isSkewProcrustesMin_of_zero {Z T : Matrix q k ℝ} {J : Matrix q q ℝ}
    (h : IsPHDMDMin Z T J 0) : Matrix.IsSkewProcrustesMin T Z J :=
  (isSkewProcrustesMin_iff_phDMD_zero_dissipation Z T J).mpr
    ⟨h.feasible, fun _ hJ' ↦ h.norm_sub_mul_le hJ'⟩
/-- **Dissipative Hamiltonian DMD minimizer predicate** (input-free `m = 0` specialization). -/
def IsDissHamiltonianDMDMin (H : Matrix q q ℝ) (W_dot X_hat : Matrix q k ℝ)
    (J R : Matrix q q ℝ) : Prop := IsPHDMDFeasible J R ∧
    ∀ J' R' : Matrix q q ℝ, IsPHDMDFeasible J' R' →
      ‖H * W_dot - (J - R) * X_hat‖ ≤ ‖H * W_dot - (J' - R') * X_hat‖
theorem isDissHamiltonianDMDMin_def (H : Matrix q q ℝ) (W_dot X_hat : Matrix q k ℝ)
    (J R : Matrix q q ℝ) : IsDissHamiltonianDMDMin H W_dot X_hat J R ↔ IsPHDMDFeasible J R ∧
      ∀ J' R' : Matrix q q ℝ, IsPHDMDFeasible J' R' →
        ‖H * W_dot - (J - R) * X_hat‖ ≤ ‖H * W_dot - (J' - R') * X_hat‖ := Iff.rfl
@[simp, grind =] theorem isDissHamiltonianDMDMin_iff {H : Matrix q q ℝ}
    {W_dot X_hat : Matrix q k ℝ} {J R : Matrix q q ℝ} :
    IsDissHamiltonianDMDMin H W_dot X_hat J R ↔ IsPHDMDFeasible J R ∧
      ∀ J' R' : Matrix q q ℝ, IsPHDMDFeasible J' R' →
        ‖H * W_dot - (J - R) * X_hat‖ ≤ ‖H * W_dot - (J' - R') * X_hat‖ := Iff.rfl
/-- `IsDissHamiltonianDMDMin H W_dot X_hat J R` coincides with `IsPHDMDMin (H * W_dot) X_hat J R`.
-/
theorem isDissHamiltonianDMDMin_iff_isPHDMDMin (H : Matrix q q ℝ) (W_dot X_hat : Matrix q k ℝ)
    (J R : Matrix q q ℝ) :
    IsDissHamiltonianDMDMin H W_dot X_hat J R ↔ IsPHDMDMin (H * W_dot) X_hat J R := Iff.rfl
/-- **Exact reduction of full-order pHDMD to dissipative Hamiltonian DMD when `IsEmpty m`**. -/
theorem isPHDMDMin_fromBlocks_iff_isDissHamiltonianDMDMin {m : Type*} [DecidableEq q]
    [Fintype m] [IsEmpty m] (H : Matrix q q ℝ) (W_dot X_hat : Matrix q k ℝ)
    (Y_hat U_hat : Matrix m k ℝ) (J R : Matrix q q ℝ) :
    IsPHDMDMin (phDMDTargetMat H (1 : Matrix q q ℝ) W_dot Y_hat)
        (phDMDRegressorMat (1 : Matrix q q ℝ) X_hat U_hat)
        (fromBlocks J 0 0 0) (fromBlocks R 0 0 0) ↔
      IsDissHamiltonianDMDMin H W_dot X_hat J R := by
  let e : q ≃ q ⊕ m := (Equiv.sumEmpty q m).symm
  have hM_eq (M : Matrix (q ⊕ m) (q ⊕ m) ℝ) : M = fromBlocks M.toBlocks₁₁ 0 0 0 :=
    Matrix.ext fun r s ↦ by
      rcases r with i | i <;> [skip; exact IsEmpty.elim ‹IsEmpty m› i]
      rcases s with j | j <;> [rfl; exact IsEmpty.elim ‹IsEmpty m› j]
  have hfeas_blk (A B : Matrix q q ℝ) :
      IsPHDMDFeasible (fromBlocks A 0 0 (0 : Matrix m m ℝ))
        (fromBlocks B 0 0 (0 : Matrix m m ℝ)) ↔ IsPHDMDFeasible A B := by
    rw [isPHDMDFeasible_iff, isPHDMDFeasible_iff, ← posSemidef_submatrix_equiv e]
    refine and_congr ⟨fun h ↦ Matrix.ext fun i j ↦ congrFun (congrFun h (Sum.inl i)) (Sum.inl j),
      fun h ↦ ?_⟩ (by rw [show (fromBlocks B 0 0 0).submatrix e e = B from rfl])
    rw [fromBlocks_transpose, fromBlocks_neg, h]; simp
  have hnorm_eq (M : Matrix (q ⊕ m) (q ⊕ m) ℝ) :
      ‖phDMDTargetMat H (1 : Matrix q q ℝ) W_dot Y_hat -
          M * phDMDRegressorMat (1 : Matrix q q ℝ) X_hat U_hat‖ =
        ‖H * W_dot - M.toBlocks₁₁ * X_hat‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [frobenius_norm_sq_real, frobenius_norm_sq_real, Fintype.sum_sum_type,
      Finset.univ_eq_empty (α := m), Finset.sum_empty, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1; simp only [Matrix.sub_apply, phDMDTargetMat_one, fromRows_apply_inl, Matrix.mul_apply,
      Fintype.sum_sum_type, Finset.univ_eq_empty (α := m), Finset.sum_empty, add_zero,
      phDMDRegressorMat_one]; rfl
  have hsub₁₁ (A B : Matrix (q ⊕ m) (q ⊕ m) ℝ) : (A - B).toBlocks₁₁ = A.toBlocks₁₁ - B.toBlocks₁₁ :=
    rfl
  rw [isPHDMDMin_iff, isDissHamiltonianDMDMin_iff, hfeas_blk]
  refine and_congr_right fun _ ↦ ⟨fun h J' R' hJR' ↦ ?_, fun h J' R' hJR' ↦ ?_⟩
  · simpa only [hnorm_eq, hsub₁₁, toBlocks_fromBlocks₁₁] using
      h (fromBlocks J' 0 0 0) (fromBlocks R' 0 0 0) ((hfeas_blk J' R').mpr hJR')
  · have hJR₁₁ := (hfeas_blk J'.toBlocks₁₁ R'.toBlocks₁₁).mp (by rwa [← hM_eq J', ← hM_eq R'])
    simpa only [hnorm_eq, hsub₁₁, toBlocks_fromBlocks₁₁] using h J'.toBlocks₁₁ R'.toBlocks₁₁ hJR₁₁
/-- **Unconditional solvability of dissipative Hamiltonian DMD**. -/
theorem exists_isDissHamiltonianDMDMin (H : Matrix q q ℝ) (W_dot X_hat : Matrix q k ℝ) :
    ∃ J R : Matrix q q ℝ, IsDissHamiltonianDMDMin H W_dot X_hat J R :=
  exists_isPHDMDMin (H * W_dot) X_hat
end SpecialCases

section JointHamiltonianDMD
variable {q k : Type*} [Fintype q] [Fintype k]
/-- **Explicit $\varepsilon / 2$ witness for joint Hamiltonian DMD**. -/
theorem jointHamiltonianDMD_eps_witness [DecidableEq q]
    {W_dot : Matrix q k ℝ} (hW : W_dot ≠ 0) (X_hat : Matrix q k ℝ) {ε : ℝ} (hε : 0 < ε) :
    let H : Matrix q q ℝ := (ε / (2 * ‖W_dot‖)) • 1
    let J : Matrix q q ℝ := 0; let R : Matrix q q ℝ := 0
    H.PosDef ∧ IsPHDMDFeasible J R ∧
      ‖H * W_dot - (J - R) * X_hat‖ = ε / 2 ∧ ‖H * W_dot - (J - R) * X_hat‖ < ε := by
  intro H J R; have hWpos : 0 < ‖W_dot‖ := norm_pos_iff.mpr hW
  have hc : 0 < ε / (2 * ‖W_dot‖) := div_pos hε (mul_pos two_pos hWpos)
  have hnorm : ‖H * W_dot - (J - R) * X_hat‖ = ε / 2 := by
    simp only [H, J, R, sub_self, Matrix.zero_mul, sub_zero, Matrix.smul_mul, Matrix.one_mul,
      norm_smul, Real.norm_of_nonneg hc.le]; field_simp [hWpos.ne']
  exact ⟨Matrix.PosDef.one.smul hc, isPHDMDFeasible_zero, hnorm, by rw [hnorm]; linarith⟩
/-- **Universal zero greatest lower bound of joint Hamiltonian DMD**. -/
theorem isGLB_jointHamiltonianDMD_zero (W_dot X_hat : Matrix q k ℝ) :
    IsGLB ((fun p : Matrix q q ℝ × Matrix q q ℝ × Matrix q q ℝ ↦
        ‖p.1 * W_dot - (p.2.1 - p.2.2) * X_hat‖) ''
      {p | p.1.PosDef ∧ IsPHDMDFeasible p.2.1 p.2.2}) 0 := by
  classical
  refine ⟨fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _, fun b hb ↦ ?_⟩
  by_contra! hb_pos; by_cases hW : W_dot = 0
  · have hle := hb ⟨(1, 0, 0), ⟨Matrix.PosDef.one, isPHDMDFeasible_zero⟩, rfl⟩
    simp only [hW, Matrix.mul_zero, sub_self, Matrix.zero_mul, norm_zero] at hle; linarith
  · obtain ⟨hH, hJR, _, hlt⟩ := jointHamiltonianDMD_eps_witness hW X_hat hb_pos
    linarith [hb ⟨((b / (2 * ‖W_dot‖)) • 1, 0, 0), ⟨hH, hJR⟩, rfl⟩]
/-- Pointwise optimality characterization for joint Hamiltonian DMD. -/
theorem jointHamiltonianDMD_isMin_iff {W_dot X_hat : Matrix q k ℝ} {H J R : Matrix q q ℝ} :
    (∀ H' J' R' : Matrix q q ℝ, H'.PosDef → IsPHDMDFeasible J' R' →
        ‖H * W_dot - (J - R) * X_hat‖ ≤ ‖H' * W_dot - (J' - R') * X_hat‖) ↔
      H * W_dot = (J - R) * X_hat := by
  refine ⟨fun hmin ↦ ?_, fun heq _ _ _ _ _ ↦ by
    rw [sub_eq_zero.mpr heq, norm_zero]; exact norm_nonneg _⟩
  have hlb : ‖H * W_dot - (J - R) * X_hat‖ ∈
      lowerBounds ((fun p : Matrix q q ℝ × Matrix q q ℝ × Matrix q q ℝ ↦
        ‖p.1 * W_dot - (p.2.1 - p.2.2) * X_hat‖) ''
        {p | p.1.PosDef ∧ IsPHDMDFeasible p.2.1 p.2.2}) := by
    rintro _ ⟨⟨H', J', R'⟩, ⟨hH', hJR'⟩, rfl⟩; exact hmin H' J' R' hH' hJR'
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm ((isGLB_jointHamiltonianDMD_zero W_dot X_hat).2 hlb) (norm_nonneg _)))
/-- **Sharp attainment characterization for joint Hamiltonian DMD**. -/
theorem attained_jointHamiltonianDMD_iff (W_dot X_hat : Matrix q k ℝ) :
    (∃ H J R : Matrix q q ℝ, H.PosDef ∧ IsPHDMDFeasible J R ∧
        ∀ H' J' R' : Matrix q q ℝ, H'.PosDef → IsPHDMDFeasible J' R' →
          ‖H * W_dot - (J - R) * X_hat‖ ≤ ‖H' * W_dot - (J' - R') * X_hat‖) ↔
      ∃ H J R : Matrix q q ℝ, H.PosDef ∧ IsPHDMDFeasible J R ∧ H * W_dot = (J - R) * X_hat := by
  simp_rw [jointHamiltonianDMD_isMin_iff]

/-- **Non-attainment of joint Hamiltonian DMD under positive state-derivative proportionality**. -/
theorem not_attained_jointHamiltonianDMD_of_pos_smul
    {W_dot X_hat : Matrix q k ℝ} {c : ℝ} (hc : 0 < c) (hX : X_hat ≠ 0) (hWX : W_dot = c • X_hat) :
    ¬ ∃ H J R : Matrix q q ℝ, H.PosDef ∧ IsPHDMDFeasible J R ∧
      ∀ H' J' R' : Matrix q q ℝ, H'.PosDef → IsPHDMDFeasible J' R' →
        ‖H * W_dot - (J - R) * X_hat‖ ≤ ‖H' * W_dot - (J' - R') * X_hat‖ := by
  rw [attained_jointHamiltonianDMD_iff]; rintro ⟨H, J, R, hH, hJR, heq⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j : k, X_hat.col j ≠ 0 := by
    by_contra! hall; exact hX (Matrix.ext fun i j ↦ congrFun (hall j) i)
  set v : q → ℝ := X_hat.col j₀
  have hv_eq : c • (H *ᵥ v) = J *ᵥ v - R *ᵥ v := funext fun i ↦ by
    have hi := congrFun (congrFun heq i) j₀
    simp only [hWX, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply] at hi
    simp only [v, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, mulVec, dotProduct, Matrix.col_apply]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact (Finset.sum_congr rfl fun _ _ ↦ by ring).trans
      (hi.trans (Finset.sum_congr rfl fun _ _ ↦ by ring))
  have hJ0 : v ⬝ᵥ (J *ᵥ v) = 0 := by
    have h1 : v ⬝ᵥ (J *ᵥ v) = -(v ⬝ᵥ (J *ᵥ v)) := by
      calc v ⬝ᵥ (J *ᵥ v) = (Jᵀ *ᵥ v) ⬝ᵥ v := by rw [dotProduct_mulVec, ← mulVec_transpose]
        _ = -(v ⬝ᵥ (J *ᵥ v)) := by rw [hJR.skewSymm_J, neg_mulVec, neg_dotProduct, dotProduct_comm]
    linarith
  have hHpos := mul_pos hc (by simpa only [star_trivial] using hH.dotProduct_mulVec_pos hj₀)
  have hRnn : 0 ≤ v ⬝ᵥ (R *ᵥ v) := by
    simpa only [star_trivial] using hJR.posSemidef_R.dotProduct_mulVec_nonneg v
  have hdot := congrArg (v ⬝ᵥ ·) hv_eq
  rw [dotProduct_smul, smul_eq_mul, dotProduct_sub, hJ0, zero_sub] at hdot; linarith

/-- **Non-attainment of joint Hamiltonian DMD at zero midpoint state and nonzero derivative**. -/
theorem not_attained_jointHamiltonianDMD_of_zero_state
    {W_dot X_hat : Matrix q k ℝ} (hX : X_hat = 0) (hW : W_dot ≠ 0) :
    ¬ ∃ H J R : Matrix q q ℝ, H.PosDef ∧ IsPHDMDFeasible J R ∧
      ∀ H' J' R' : Matrix q q ℝ, H'.PosDef → IsPHDMDFeasible J' R' →
        ‖H * W_dot - (J - R) * X_hat‖ ≤ ‖H' * W_dot - (J' - R') * X_hat‖ := by
  rw [attained_jointHamiltonianDMD_iff]; rintro ⟨H, _, _, hH, _, heq⟩
  rw [hX, Matrix.mul_zero] at heq
  obtain ⟨j₀, hj₀⟩ : ∃ j : k, W_dot.col j ≠ 0 := by
    by_contra! hall; exact hW (Matrix.ext fun i j ↦ congrFun (hall j) i)
  have hw0 : H *ᵥ W_dot.col j₀ = 0 := funext fun i ↦ by
    simpa only [Matrix.mul_apply, Matrix.zero_apply, Pi.zero_apply, mulVec, dotProduct,
      Matrix.col_apply] using congrFun (congrFun heq i) j₀
  have hpos : 0 < W_dot.col j₀ ⬝ᵥ (H *ᵥ W_dot.col j₀) := by
    simpa only [star_trivial] using hH.dotProduct_mulVec_pos hj₀
  rw [hw0, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos

end JointHamiltonianDMD

/-- **Steady-state `Fin 2` attainment counterexample to unqualified joint-Hamiltonian
non-solvability** (`W_dot = 0`, `X_hat = 1`). -/
theorem attained_jointHamiltonianDMD_zero_deriv_fin_two :
    let W_dot : Matrix (Fin 2) (Fin 2) ℝ := 0; let X_hat : Matrix (Fin 2) (Fin 2) ℝ := 1
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1; let J : Matrix (Fin 2) (Fin 2) ℝ := 0
    let R : Matrix (Fin 2) (Fin 2) ℝ := 0
    X_hat ≠ 0 ∧ H.PosDef ∧ IsPHDMDFeasible J R ∧ ‖H * W_dot - (J - R) * X_hat‖ = 0 ∧
      ∀ H' J' R' : Matrix (Fin 2) (Fin 2) ℝ, H'.PosDef → IsPHDMDFeasible J' R' →
        ‖H * W_dot - (J - R) * X_hat‖ ≤ ‖H' * W_dot - (J' - R') * X_hat‖ := by
  intro W_dot X_hat H J R
  have hnorm0 : ‖H * W_dot - (J - R) * X_hat‖ = 0 := by simp [W_dot, X_hat, H, J, R]
  exact ⟨fun h0 ↦ by have h00 := congrFun (congrFun h0 0) 0; simp [X_hat] at h00,
    Matrix.PosDef.one, isPHDMDFeasible_zero, hnorm0,
    fun _ _ _ _ _ ↦ by rw [hnorm0]; exact norm_nonneg _⟩

/-- **Full-rank nonzero-data `Fin 2` attainment counterexample to unqualified joint-Hamiltonian
non-solvability** (`W_dot = -1`, `X_hat = 1`, `W_dot.rank = 2`, `X_hat.rank = 2`,
attained at `H = 1`, `J = 0`, `R = 1`). -/
theorem attained_jointHamiltonianDMD_nonzero_data_fin_two :
    let W_dot : Matrix (Fin 2) (Fin 2) ℝ := -1; let X_hat : Matrix (Fin 2) (Fin 2) ℝ := 1
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1; let J : Matrix (Fin 2) (Fin 2) ℝ := 0
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    W_dot ≠ 0 ∧ X_hat ≠ 0 ∧ W_dot.rank = 2 ∧ X_hat.rank = 2 ∧
      H.PosDef ∧ IsPHDMDFeasible J R ∧ ‖H * W_dot - (J - R) * X_hat‖ = 0 ∧
      ∀ H' J' R' : Matrix (Fin 2) (Fin 2) ℝ, H'.PosDef → IsPHDMDFeasible J' R' →
        ‖H * W_dot - (J - R) * X_hat‖ ≤ ‖H' * W_dot - (J' - R') * X_hat‖ := by
  intro W_dot X_hat H J R
  have hXne : X_hat ≠ 0 := fun h0 ↦ by have h00 := congrFun (congrFun h0 0) 0; simp [X_hat] at h00
  have hWne : W_dot ≠ 0 := fun h0 ↦ by have h00 := congrFun (congrFun h0 0) 0; simp [W_dot] at h00
  have hXrk : X_hat.rank = 2 := by simp [X_hat]
  have hWrk : W_dot.rank = 2 := by
    refine le_antisymm (by simpa using Matrix.rank_le_card_height W_dot) ?_
    have hmul : X_hat = W_dot * W_dot := by dsimp only [X_hat, W_dot]; simp
    calc 2 = X_hat.rank := hXrk.symm
      _ = (W_dot * W_dot).rank := congrArg Matrix.rank hmul
      _ ≤ W_dot.rank := Matrix.rank_mul_le_left W_dot W_dot
  have hnorm0 : ‖H * W_dot - (J - R) * X_hat‖ = 0 := by
    have hmat : H * W_dot - (J - R) * X_hat = 0 := by
      dsimp only [W_dot, X_hat, H, J, R]
      simp only [Matrix.one_mul, zero_sub, Matrix.mul_one, sub_self]
    rw [hmat, norm_zero]
  exact ⟨hWne, hXne, hWrk, hXrk, Matrix.PosDef.one, ⟨by simp [J], Matrix.PosDef.one.posSemidef⟩,
    hnorm0, fun _ _ _ _ _ ↦ by rw [hnorm0]; exact norm_nonneg _⟩

/-! ### 5. `[Nontrivial]` `Fin 2` Witnesses -/

section Witnesses

private lemma skew_fin_two_aux :
    (Matrix.of ![![(0 : ℝ), 1], ![-1, 0]])ᵀ = -Matrix.of ![![(0 : ℝ), 1], ![-1, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma diag_two_three_inv_mul (M : Matrix (Fin 2) (Fin 2) ℝ) :
    diagonal ![(2 : ℝ), 3] * (diagonal ![(1 / 2 : ℝ), 1 / 3] * M) = M := by
  have hd : diagonal ![(2 : ℝ), 3] * diagonal ![(1 / 2 : ℝ), 1 / 3] = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; fin_cases i <;> norm_num
  rw [← Matrix.mul_assoc, hd, Matrix.one_mul]

/-- Positive `[Nontrivial]` `Fin 2` witness for `IsPHDMDFeasible` with `J ≠ 0` and `R ≠ 0`. -/
theorem isPHDMDFeasible_witness_fin_two :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1; J ≠ 0 ∧ R ≠ 0 ∧ IsPHDMDFeasible J R :=
  ⟨fun h ↦ by have h01 := congrFun (congrFun h 0) 1; simp at h01,
    fun h ↦ by have h00 := congrFun (congrFun h 0) 0; simp at h00,
    skew_fin_two_aux, Matrix.PosDef.one.posSemidef⟩
/-- Negative `[Nontrivial]` `Fin 2` witnesses refuting `IsPHDMDFeasible`. -/
theorem not_isPHDMDFeasible_witness_fin_two :
    ¬ IsPHDMDFeasible (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ∧
      ¬ IsPHDMDFeasible (0 : Matrix (Fin 2) (Fin 2) ℝ) (diagonal ![1, -1]) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h00 := congrFun (congrFun h.skewSymm_J 0) 0; simp at h00; norm_num at h00
  · have hnn : 0 ≤ (diagonal ![(1 : ℝ), -1] : Matrix (Fin 2) (Fin 2) ℝ) 1 1 :=
      h.posSemidef_R.diag_nonneg
    simp at hnn; linarith
/-- Positive `[Nontrivial]` `Fin 2` witness for `IsPHDMDMin` with both `J ≠ 0` and `R ≠ 0`. -/
theorem isPHDMDMin_witness_fin_two :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1; IsPHDMDMin (J - R) 1 J R :=
  isPHDMDMin_of_sub_mul_eq_zero ⟨skew_fin_two_aux, Matrix.PosDef.one.posSemidef⟩ (by simp)
/-- Negative `[Nontrivial]` `Fin 2` witness refuting `IsPHDMDMin` at `(0, 0)`. -/
theorem not_isPHDMDMin_witness_fin_two :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    IsPHDMDFeasible (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 ∧ ¬ IsPHDMDMin (J - R) 1 0 0 := by
  intro J R; refine ⟨isPHDMDFeasible_zero, fun h0 ↦ ?_⟩
  have hle := h0.norm_sub_mul_le (J' := J) (R' := R)
    ⟨skew_fin_two_aux, Matrix.PosDef.one.posSemidef⟩
  simp only [sub_self, sub_zero, Matrix.mul_one, norm_zero] at hle
  have hJR0 : J - R = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg (J - R)))
  have h00 := congrFun (congrFun hJR0 0) 0; simp [J, R] at h00
/-- Positive `[Nontrivial]` `Fin 2` witness for `IsDissHamiltonianDMDMin` with `H = diag(2, 3)`. -/
theorem isDissHamiltonianDMDMin_witness_fin_two :
    let H : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 3]
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let W_dot : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 / 2, 1 / 3] * (J - R)
    H.PosDef ∧ IsDissHamiltonianDMDMin H W_dot 1 J R := by
  intro H J R W_dot; refine ⟨Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num,
    (isDissHamiltonianDMDMin_iff_isPHDMDMin H W_dot 1 J R).mpr ?_⟩
  rw [diag_two_three_inv_mul]; exact isPHDMDMin_witness_fin_two
/-- Negative `[Nontrivial]` `Fin 2` witness refuting `IsDissHamiltonianDMDMin` at `(0, 0)`. -/
theorem not_isDissHamiltonianDMDMin_witness_fin_two :
    let H : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 3]
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let W_dot : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 / 2, 1 / 3] * (J - R)
    IsPHDMDFeasible (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 ∧ ¬ IsDissHamiltonianDMDMin H W_dot 1 0 0 := by
  intro H J R W_dot; refine ⟨isPHDMDFeasible_zero, fun h0 ↦ ?_⟩
  rw [isDissHamiltonianDMDMin_iff_isPHDMDMin, diag_two_three_inv_mul] at h0
  exact not_isPHDMDMin_witness_fin_two.2 h0

end Witnesses

end Papers.arxiv_2204_13474
