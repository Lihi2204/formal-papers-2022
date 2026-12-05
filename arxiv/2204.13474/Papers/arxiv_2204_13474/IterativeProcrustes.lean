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
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Alternating Procrustes Splitting and Fast Gradient Iteration for Port-Hamiltonian DMD

Formalizes Section 3.2 (`\label{subsec:pHDMD:twoProcrustes}`, and lines 516–518) of Morandin,
Nicodemus, and Unger, *Port-Hamiltonian dynamic mode decomposition* (`arXiv:2204.13474v2`):
skew-symmetric Procrustes reduction and canonical minimum-norm solver; positive-semidefinite
Procrustes convexity, full-rank attainment/uniqueness, and rank-deficient Gillis–Sharma
non-attainment; smooth half-squared gradient calculus, spectral Lipschitz constant
$L = \sigma_1(\mathcal{T})^2$, and reciprocal condition-number ratio $q = \sigma_r^2 / L$; Nesterov
fast-gradient momentum weights, proximal-gradient descent, Algorithm 1 structure preservation,
safety-reinitialized monotonic descent, source discrepancy counterexamples, and `Fin 2` witnesses.

## Main declarations
- `skewProcrustesTarget`, `frobenius_norm_sub_skew_sub_eq_skewProcrustesTarget`,
  `isSkewProcrustesMin_skewProcrustesTarget_iff`, `skewSymmetricProcrustes_solution_and_uniqueness`,
  `existsUnique_minNorm_isSkewProcrustesMin`, `minNormSkewProcrustes`,
  `minNormSkewProcrustes_eq_skewProcrustesSol_zero`, `literalSkewProcrustesFormula`,
  `not_isSkewProcrustesMin_literal_eq_3_4_fin_two`, `not_unique_iff_rank_eq_card_fin_two`.
- `psdProcrustesTarget`, `frobenius_norm_sub_skew_sub_eq_psdProcrustesTarget`,
  `IsPosSemidefProcrustesMin`, `convex_setOf_posSemidef`, `isClosed_setOf_posSemidef`,
  `convexOn_frobenius_norm_sub_mul_posSemidef`, `exists_isPosSemidefProcrustesMin_of_rank_eq_card`,
  `existsUnique_isPosSemidefProcrustesMin_of_rank_eq_card`,
  `not_exists_isPosSemidefProcrustesMin_fin_two_rank_one`.
- `psdProcrustesHalfSq`, `psdProcrustesGrad`, `psdProcrustesHalfSq_eq_taylor`,
  `frobenius_norm_mul_sq_le_frobenius_sq`, `opNorm_toEuclideanLin_eq_singularValues_zero`,
  `frobenius_norm_mul_sq_le_opNorm_sq`, `frobenius_norm_mul_sq_le_singularValues_zero_sq`,
  `alg1LipschitzConst`, `frobenius_norm_mul_sq_le_alg1LipschitzConst`, `alg1CondRatio`,
  `psdProjGradStep`, `alg1_line504_literal_grad_counterexample_fin_two`.
- `fgmAlphaNext`, `fgmBeta`, `fgmAlphaSeq`, `fgmAlphaNext_sq`, `fgmAlphaSeq_mem_Ioc`,
  `fgmAlphaSeq_mem_Ioo`, `fgmBeta_fgmAlphaSeq_nonneg`, `psdProcrustesHalfSq_psdProjGradStep_add_le`,
  `psdProcrustesHalfSq_psdProjGradStep_self_add_le`, `phDMDFGMStep`, `phDMDFGMIter`,
  `phDMDFGMIter_skew_posSemidef_isSymm`, `phDMDFGMStep_safety_reinit_sq_add_le`,
  `phDMDFGMStep_safety_reinit_norm_le`, `isPosSemidefProcrustesMin_witness_fin_two`,
  `not_isPosSemidefProcrustesMin_witness_fin_two`, `phDMDFGMIter_witness_fin_two`.

## Source correspondence
- `MorNU22.tex`:
  `\label{eq:skewSymProcrustes}` (`skewProcrustesTarget`,
  `isSkewProcrustesMin_skewProcrustesTarget_iff`), `\label{thm:skewSymmetricProcrustes}` &
  `\label{eq:skewSymProcrustesSol}` (`skewSymmetricProcrustes_solution_and_uniqueness`,
  `minNormSkewProcrustes`), `\label{eq:spsdProcrustes}`
  (`psdProcrustesTarget`, `IsPosSemidefProcrustesMin`,
  `exists_isPosSemidefProcrustesMin_of_rank_eq_card`,
  `not_exists_isPosSemidefProcrustesMin_fin_two_rank_one`), `\label{alg:pHDMDIteration}` & Remark
  (`alg1LipschitzConst`, `alg1CondRatio`, `psdProcrustesHalfSq`, `psdProcrustesGrad`,
  `psdProjGradStep`, `fgmAlphaNext`, `fgmBeta`, `fgmAlphaSeq`, `phDMDFGMStep`, `phDMDFGMIter`,
  `phDMDFGMStep_safety_reinit_norm_le`).

## Formalization notes
- **`MorNU22.tex` (`\label{eq:skewSymProcrustesSol}`, lines 456–474)**: conjugates by
  $V^\top [\cdots] V$ using blocks of $V \mathcal{Z}_1 W^\top$ instead of $V [\cdots] V^\top$ using
  blocks of $V^\top \mathcal{Z}_1 W$; refuted in
  `Papers.arxiv_2204_13474.not_isSkewProcrustesMin_literal_eq_3_4_fin_two`.
- **`MorNU22.tex` (`\label{thm:skewSymmetricProcrustes}`, line 475)**: states uniqueness iff
  $\mathrm{rank}(T) = \tilde{n}$ instead of `Fintype.card n ≤ T.rank + 1`; refuted in
  `Papers.arxiv_2204_13474.not_unique_iff_rank_eq_card_fin_two`.
- **`MorNU22.tex` (`\label{alg:pHDMDIteration}` line 4, line 504)**: writes
  $Q \mathcal{T} \mathcal{T}^\top - \mathcal{Z}_2 \mathcal{T}$ instead of
  $Q \mathcal{T} \mathcal{T}^\top - \mathcal{Z}_2 \mathcal{T}^\top$; refuted in
  `Papers.arxiv_2204_13474.alg1_line504_literal_grad_counterexample_fin_two`.
-/

public section

namespace Papers.arxiv_2204_13474

open Matrix
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

section PrivateHelpers
private lemma frobenius_norm_sq_real {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
private lemma frobenius_inner_real_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial]
private lemma frobenius_inner_comm_real {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : ⟪A, B⟫_ℝ = ⟪B, A⟫_ℝ := by
  simp_rw [frobenius_real_inner_eq_sum_mul, mul_comm]
private lemma frobenius_inner_smul_left_real {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A B : Matrix m n ℝ) : ⟪c • A, B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  simpa only [RCLike.conj_to_real] using Matrix.frobenius_inner_smul_left c A B
private lemma frobenius_inner_smul_right_real {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A B : Matrix m n ℝ) : ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  rw [frobenius_inner_comm_real, frobenius_inner_smul_left_real, frobenius_inner_comm_real]
private lemma frobenius_inner_mul_right {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m k ℝ) (B : Matrix m n ℝ) (T : Matrix n k ℝ) :
    ⟪A, B * T⟫_ℝ = ⟪A * Tᵀ, B⟫_ℝ := by
  rw [frobenius_inner_real_eq_trace, frobenius_inner_real_eq_trace, transpose_mul,
    transpose_transpose, ← Matrix.mul_assoc, trace_mul_cycle, Matrix.mul_assoc]
private lemma frobenius_inner_skew_symm_eq_zero {n : Type*} [Fintype n]
    {K S : Matrix n n ℝ} (hK : Kᵀ = -K) (hS : S.IsSymm) : ⟪K, S⟫_ℝ = 0 := by
  have h1 : ⟪K, S⟫_ℝ = -⟪K, S⟫_ℝ := by
    calc ⟪K, S⟫_ℝ = (Kᵀ * S).trace := frobenius_inner_real_eq_trace K S
      _ = -(K * S)ᵀ.trace := by rw [hK, Matrix.neg_mul, trace_neg, trace_transpose]
      _ = (K * S).trace := by
          rw [transpose_mul, hS.eq, hK, Matrix.mul_neg, trace_neg, neg_neg, trace_mul_comm]
      _ = -⟪K, S⟫_ℝ := by
          rw [← neg_neg (K * S).trace, ← trace_neg, ← Matrix.neg_mul, ← hK,
            ← frobenius_inner_real_eq_trace]
  linarith
private lemma continuous_matrix_apply {m n α : Type*} [TopologicalSpace α] (i : m) (j : n) :
    Continuous (fun R : Matrix m n α ↦ R i j) :=
  (continuous_apply j).comp (continuous_apply i : Continuous fun R : Matrix m n α ↦ R i)
private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
end PrivateHelpers
/-! ### 1. Skew-Symmetric Procrustes Reduction, Repaired Solution, and Errata 1–2 -/
section SkewProcrustesReduction
variable {n k : Type*} [Fintype n]
/-- Shifted target $\mathcal{Z}_1 = \mathcal{Z} + R \mathcal{T}$ for the skew-symmetric Procrustes
subproblem at fixed $R$. -/
def skewProcrustesTarget (Z : Matrix n k ℝ) (R : Matrix n n ℝ) (T : Matrix n k ℝ) :
    Matrix n k ℝ := Z + R * T
theorem skewProcrustesTarget_def (Z : Matrix n k ℝ) (R : Matrix n n ℝ) (T : Matrix n k ℝ) :
    skewProcrustesTarget Z R T = Z + R * T := by rfl
@[simp, grind =] theorem skewProcrustesTarget_apply (Z : Matrix n k ℝ) (R : Matrix n n ℝ)
    (T : Matrix n k ℝ) (i : n) (j : k) :
    skewProcrustesTarget Z R T i j = Z i j + (R * T) i j := by rfl
/-- Exact algebraic residual identity $Z - (J - R) T = \mathcal{Z}_1 - J T$. -/
theorem sub_skew_sub_mul_eq_skewProcrustesTarget_sub
    (Z : Matrix n k ℝ) (J R : Matrix n n ℝ) (T : Matrix n k ℝ) :
    Z - (J - R) * T = skewProcrustesTarget Z R T - J * T := by
  rw [skewProcrustesTarget_def, Matrix.sub_mul]; abel
/-- Frobenius norm reduction $\|Z - (J - R) T\|_F = \|\mathcal{Z}_1 - J T\|_F$ at fixed $R$. -/
theorem frobenius_norm_sub_skew_sub_eq_skewProcrustesTarget [Fintype k]
    (Z : Matrix n k ℝ) (J R : Matrix n n ℝ) (T : Matrix n k ℝ) :
    ‖Z - (J - R) * T‖ = ‖skewProcrustesTarget Z R T - J * T‖ := by
  rw [sub_skew_sub_mul_eq_skewProcrustesTarget_sub]
/-- Minimizing $J' \mapsto \|Z - (J' - R) T\|_F$ over skew-symmetric $J'$ at fixed $R$ is equivalent
to `Matrix.IsSkewProcrustesMin T (skewProcrustesTarget Z R T) J`. -/
theorem isSkewProcrustesMin_skewProcrustesTarget_iff [Fintype k]
    {Z T : Matrix n k ℝ} {R J : Matrix n n ℝ} :
    Matrix.IsSkewProcrustesMin T (skewProcrustesTarget Z R T) J ↔
      Jᵀ = -J ∧ ∀ J' : Matrix n n ℝ, J'ᵀ = -J' → ‖Z - (J - R) * T‖ ≤ ‖Z - (J' - R) * T‖ := by
  rw [Matrix.isSkewProcrustesMin_iff]; simp_rw [frobenius_norm_sub_skew_sub_eq_skewProcrustesTarget]
/-- **Repaired skew-symmetric Procrustes SVD characterization and sharp uniqueness criterion**:
under `IsBlockSVD eRow eCol T V d W`, $T.\mathrm{rank} = |r|$, a minimizer always exists,
`Matrix.skewProcrustesSol eRow eCol V d W Z₁ J₄` solves `IsSkewProcrustesMin T Z₁` for every
skew-symmetric $J_4$, every minimizer has this form, and uniqueness holds iff
$|n| \le \mathrm{rank}(T) + 1$. -/
theorem skewSymmetricProcrustes_solution_and_uniqueness
    {r n₂ k₂ : Type*} [DecidableEq n] [Fintype k] [DecidableEq k] [Fintype r] [DecidableEq r]
    {eRow : r ⊕ n₂ ≃ n} {eCol : r ⊕ k₂ ≃ k}
    {T : Matrix n k ℝ} {V : Matrix n n ℝ} {d : r → ℝ} {W : Matrix k k ℝ}
    (hSVD : Matrix.IsBlockSVD eRow eCol T V d W) (Z₁ : Matrix n k ℝ) :
    T.rank = Fintype.card r ∧ (∃ J : Matrix n n ℝ, Matrix.IsSkewProcrustesMin T Z₁ J) ∧
      (∀ J₄ : Matrix n₂ n₂ ℝ, J₄ᵀ = -J₄ →
        Matrix.IsSkewProcrustesMin T Z₁ (Matrix.skewProcrustesSol eRow eCol V d W Z₁ J₄)) ∧
      (∀ J : Matrix n n ℝ, Matrix.IsSkewProcrustesMin T Z₁ J ↔
        ∃ J₄ : Matrix n₂ n₂ ℝ, J₄ᵀ = -J₄ ∧ J = Matrix.skewProcrustesSol eRow eCol V d W Z₁ J₄) ∧
      ((∃! J : Matrix n n ℝ, Matrix.IsSkewProcrustesMin T Z₁ J) ↔ Fintype.card n ≤ T.rank + 1) :=
  ⟨hSVD.rank_eq, Matrix.exists_isSkewProcrustesMin T Z₁,
    fun _ hJ₄ ↦ hSVD.isSkewProcrustesMin_skewProcrustesSol Z₁ hJ₄,
    hSVD.isSkewProcrustesMin_iff Z₁, Matrix.existsUnique_isSkewProcrustesMin_iff T Z₁⟩
/-- Every pair $(T, Z_1)$ admits a unique minimum-Frobenius-norm skew-symmetric Procrustes
minimizer. -/
theorem existsUnique_minNorm_isSkewProcrustesMin [Fintype k] (T Z₁ : Matrix n k ℝ) :
    ∃! J₀ : Matrix n n ℝ, Matrix.IsSkewProcrustesMin T Z₁ J₀ ∧
      ∀ J : Matrix n n ℝ, Matrix.IsSkewProcrustesMin T Z₁ J → ‖J₀‖ ≤ ‖J‖ := by
  classical
  obtain ⟨eRow, eCol, V, d, W, hSVD⟩ := Matrix.exists_isBlockSVD T
  refine ⟨Matrix.skewProcrustesSol eRow eCol V d W Z₁ 0,
    ⟨hSVD.isSkewProcrustesMin_skewProcrustesSol Z₁ (by simp),
      fun J hJ ↦ hSVD.frobenius_norm_skewProcrustesSol_zero_le hJ⟩, fun J ⟨hJmin, hJle⟩ ↦ ?_⟩
  have hnorm_eq : ‖J‖ = ‖Matrix.skewProcrustesSol eRow eCol V d W Z₁ 0‖ :=
    le_antisymm (hJle _ (hSVD.isSkewProcrustesMin_skewProcrustesSol Z₁ (by simp)))
      (hSVD.frobenius_norm_skewProcrustesSol_zero_le hJmin)
  exact (hSVD.frobenius_norm_eq_skewProcrustesSol_zero_iff hJmin).mp hnorm_eq
/-- Canonical SVD-independent minimum-Frobenius-norm skew-symmetric Procrustes solver. -/
noncomputable def minNormSkewProcrustes [Fintype k] (T Z₁ : Matrix n k ℝ) : Matrix n n ℝ :=
  (existsUnique_minNorm_isSkewProcrustesMin T Z₁).choose
theorem minNormSkewProcrustes_def [Fintype k] (T Z₁ : Matrix n k ℝ) :
    minNormSkewProcrustes T Z₁ = (existsUnique_minNorm_isSkewProcrustesMin T Z₁).choose := by rfl
/-- Joint optimality and minimum-norm specification of `minNormSkewProcrustes`. -/
theorem minNormSkewProcrustes_spec [Fintype k] (T Z₁ : Matrix n k ℝ) :
    Matrix.IsSkewProcrustesMin T Z₁ (minNormSkewProcrustes T Z₁) ∧
      ∀ J : Matrix n n ℝ, Matrix.IsSkewProcrustesMin T Z₁ J → ‖minNormSkewProcrustes T Z₁‖ ≤ ‖J‖ :=
  (existsUnique_minNorm_isSkewProcrustesMin T Z₁).choose_spec.1
/-- `minNormSkewProcrustes T Z₁` solves `Matrix.IsSkewProcrustesMin T Z₁`. -/
theorem isSkewProcrustesMin_minNormSkewProcrustes [Fintype k] (T Z₁ : Matrix n k ℝ) :
    Matrix.IsSkewProcrustesMin T Z₁ (minNormSkewProcrustes T Z₁) :=
  (minNormSkewProcrustes_spec T Z₁).1
@[simp] theorem transpose_minNormSkewProcrustes [Fintype k] (T Z₁ : Matrix n k ℝ) :
    (minNormSkewProcrustes T Z₁)ᵀ = -minNormSkewProcrustes T Z₁ :=
  (isSkewProcrustesMin_minNormSkewProcrustes T Z₁).transpose_eq_neg
/-- `minNormSkewProcrustes T Z₁` has minimal Frobenius norm among all skew-symmetric Procrustes
minimizers. -/
theorem norm_minNormSkewProcrustes_le [Fintype k] {T Z₁ : Matrix n k ℝ} {J : Matrix n n ℝ}
    (hJ : Matrix.IsSkewProcrustesMin T Z₁ J) : ‖minNormSkewProcrustes T Z₁‖ ≤ ‖J‖ :=
  (minNormSkewProcrustes_spec T Z₁).2 J hJ
/-- Uniqueness characterization of `minNormSkewProcrustes T Z₁`. -/
theorem eq_minNormSkewProcrustes_iff [Fintype k] {T Z₁ : Matrix n k ℝ} {J : Matrix n n ℝ} :
    J = minNormSkewProcrustes T Z₁ ↔ Matrix.IsSkewProcrustesMin T Z₁ J ∧
      ∀ J' : Matrix n n ℝ, Matrix.IsSkewProcrustesMin T Z₁ J' → ‖J‖ ≤ ‖J'‖ :=
  ⟨fun h ↦ h ▸ minNormSkewProcrustes_spec T Z₁,
    fun h ↦ (existsUnique_minNorm_isSkewProcrustesMin T Z₁).choose_spec.2 J h⟩
/-- For any rank-partitioned SVD `(eRow, eCol, V, d, W)` of `T`, `minNormSkewProcrustes T Z₁`
coincides with `Matrix.skewProcrustesSol eRow eCol V d W Z₁ 0`. -/
theorem minNormSkewProcrustes_eq_skewProcrustesSol_zero
    {r n₂ k₂ : Type*} [DecidableEq n] [Fintype k] [DecidableEq k] [Fintype r] [DecidableEq r]
    {eRow : r ⊕ n₂ ≃ n} {eCol : r ⊕ k₂ ≃ k}
    {T : Matrix n k ℝ} {V : Matrix n n ℝ} {d : r → ℝ} {W : Matrix k k ℝ}
    (hSVD : Matrix.IsBlockSVD eRow eCol T V d W) (Z₁ : Matrix n k ℝ) :
    minNormSkewProcrustes T Z₁ = Matrix.skewProcrustesSol eRow eCol V d W Z₁ 0 :=
  (eq_minNormSkewProcrustes_iff.mpr ⟨hSVD.isSkewProcrustesMin_skewProcrustesSol Z₁ (by simp),
    fun _ hJ ↦ hSVD.frobenius_norm_skewProcrustesSol_zero_le hJ⟩).symm
/-- Whenever `Fintype.card n ≤ T.rank + 1`, every skew-symmetric Procrustes minimizer equals
`minNormSkewProcrustes T Z₁`. -/
theorem eq_minNormSkewProcrustes_of_card_le_rank_succ [Fintype k] {T Z₁ : Matrix n k ℝ}
    (hcard : Fintype.card n ≤ T.rank + 1) {J : Matrix n n ℝ}
    (hJ : Matrix.IsSkewProcrustesMin T Z₁ J) : J = minNormSkewProcrustes T Z₁ := by
  obtain ⟨J₀, _, huniq⟩ := (Matrix.existsUnique_isSkewProcrustesMin_iff T Z₁).mpr hcard
  exact (huniq J hJ).trans (huniq _ (isSkewProcrustesMin_minNormSkewProcrustes T Z₁)).symm
/-- Literal transcription of the unedited skew-symmetric Procrustes display formula, conjugating
by $V^\top (\cdots) V$ with blocks of $V Z_1 W^\top$ rather than $V (\cdots) V^\top$ with blocks of
$V^\top Z_1 W$. -/
noncomputable def literalSkewProcrustesFormula {r n₂ k₂ : Type*} [Fintype k]
    [Fintype r] [DecidableEq r] (eRow : r ⊕ n₂ ≃ n) (eCol : r ⊕ k₂ ≃ k)
    (V : Matrix n n ℝ) (d : r → ℝ) (W : Matrix k k ℝ) (Z₁ : Matrix n k ℝ)
    (J₄ : Matrix n₂ n₂ ℝ) : Matrix n n ℝ :=
  let Ztilde := (V * Z₁ * Wᵀ).submatrix eRow eCol
  Vᵀ * reindex eRow eRow (fromBlocks
    (Matrix.skewProcrustesMultiplier d ⊙ ((2 : ℝ) • (Ztilde.toBlocks₁₁ * diagonal d).skewPart))
    (-(diagonal d⁻¹ * Ztilde.toBlocks₂₁ᵀ)) (Ztilde.toBlocks₂₁ * diagonal d⁻¹) J₄) * V
theorem literalSkewProcrustesFormula_def {r n₂ k₂ : Type*} [Fintype k]
    [Fintype r] [DecidableEq r] (eRow : r ⊕ n₂ ≃ n) (eCol : r ⊕ k₂ ≃ k)
    (V : Matrix n n ℝ) (d : r → ℝ) (W : Matrix k k ℝ) (Z₁ : Matrix n k ℝ)
    (J₄ : Matrix n₂ n₂ ℝ) :
    literalSkewProcrustesFormula eRow eCol V d W Z₁ J₄ =
      Vᵀ * reindex eRow eRow (fromBlocks (Matrix.skewProcrustesMultiplier d ⊙
          ((2 : ℝ) • (((V * Z₁ * Wᵀ).submatrix eRow eCol).toBlocks₁₁ * diagonal d).skewPart))
        (-(diagonal d⁻¹ * ((V * Z₁ * Wᵀ).submatrix eRow eCol).toBlocks₂₁ᵀ))
        (((V * Z₁ * Wᵀ).submatrix eRow eCol).toBlocks₂₁ * diagonal d⁻¹) J₄) * V := by rfl
end SkewProcrustesReduction

section SkewProcrustesErrata
/-- **Counterexample to the inverted-transpose skew-symmetric Procrustes formula**: on `Fin 2` with
full-rank SVD $V = I_2$, $d = (1, 2)$,
$W = \frac{1}{5}\begin{bmatrix} 3 & -4 \\ 4 & 3 \end{bmatrix} \in O(2)$, $T = V\,\mathrm{diag}(d)\,
W^\top$, skew-symmetric $J_{\mathrm{true}} = \begin{bmatrix} 0 & -1 \\ 1 & 0 \end{bmatrix}$, and
$Z_1 = J_{\mathrm{true}} T$, `Matrix.IsBlockSVD` and `T.rank = 2` hold and `Jtrue` achieves zero
residual, yet `literalSkewProcrustesFormula` fails `Matrix.IsSkewProcrustesMin T Z₁`. -/
theorem not_isSkewProcrustesMin_literal_eq_3_4_fin_two :
    let e : Fin 2 ⊕ Empty ≃ Fin 2 := Equiv.sumEmpty (Fin 2) Empty
    let V : Matrix (Fin 2) (Fin 2) ℝ := 1; let d : Fin 2 → ℝ := ![1, 2]
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 5, -4 / 5], ![4 / 5, 3 / 5]]
    let T : Matrix (Fin 2) (Fin 2) ℝ := V * reindex e e (fromBlocks (diagonal d) 0 0 0) * Wᵀ
    let Jtrue : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]
    let Z₁ : Matrix (Fin 2) (Fin 2) ℝ := Jtrue * T
    Matrix.IsBlockSVD e e T V d W ∧ T.rank = 2 ∧ Matrix.IsSkewProcrustesMin T Z₁ Jtrue ∧
      ‖Z₁ - Jtrue * T‖ = 0 ∧ Matrix.skewProcrustesSol e e V d W Z₁ 0 = Jtrue ∧
      ¬ Matrix.IsSkewProcrustesMin T Z₁ (literalSkewProcrustesFormula e e V d W Z₁ 0) := by
  intro e V d W T Jtrue Z₁
  have hW : W ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [W, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  have hd : ∀ i : Fin 2, 0 < d i := fun i ↦ by fin_cases i <;> simp [d]
  have hSVD : Matrix.IsBlockSVD e e T V d W :=
    Matrix.isBlockSVD_iff.mpr ⟨Submonoid.one_mem _, hW, hd, rfl⟩
  have hrank : T.rank = 2 := by simpa using hSVD.rank_eq
  have hJtrue_skew : Jtrueᵀ = -Jtrue := by ext i j; fin_cases i <;> fin_cases j <;> simp [Jtrue]
  have hres0 : ‖Z₁ - Jtrue * T‖ = 0 := by simp [Z₁]
  have hJtrue_min : Matrix.IsSkewProcrustesMin T Z₁ Jtrue :=
    Matrix.isSkewProcrustesMin_iff.mpr ⟨hJtrue_skew, fun J' _ ↦ by rw [hres0]; exact norm_nonneg _⟩
  have hrep_min : Matrix.IsSkewProcrustesMin T Z₁ (Matrix.skewProcrustesSol e e V d W Z₁ 0) :=
    hSVD.isSkewProcrustesMin_skewProcrustesSol Z₁ (by simp)
  have hrep_eq : Matrix.skewProcrustesSol e e V d W Z₁ 0 = Jtrue := by
    have hcard : Fintype.card (Fin 2) ≤ T.rank + 1 := by rw [hrank, Fintype.card_fin]; omega
    obtain ⟨J₀, _, huniq⟩ := (Matrix.existsUnique_isSkewProcrustesMin_iff T Z₁).mpr hcard
    exact (huniq _ hrep_min).trans (huniq _ hJtrue_min).symm
  have hnot_lit : ¬ Matrix.IsSkewProcrustesMin T Z₁
      (literalSkewProcrustesFormula e e V d W Z₁ 0) := by
    intro hmin
    have hzero : Z₁ - literalSkewProcrustesFormula e e V d W Z₁ 0 * T = 0 :=
      norm_eq_zero.mp (le_antisymm (hres0 ▸ hmin.norm_sub_mul_le hJtrue_skew) (norm_nonneg _))
    have h00 := congrFun (congrFun hzero 0) 0
    have he0 : e.symm 0 = Sum.inl 0 := rfl
    have he1 : e.symm 1 = Sum.inl 1 := rfl
    simp only [Z₁, T, V, W, d, Jtrue, literalSkewProcrustesFormula_def, Matrix.sub_apply,
      Matrix.zero_apply, Matrix.one_mul, Matrix.mul_one, transpose_one, Matrix.mul_apply,
      Fin.sum_univ_two, reindex_apply, submatrix_apply, he0, he1, fromBlocks_apply₁₁,
      diagonal_apply, Matrix.of_apply, hadamard_apply, Matrix.skewProcrustesMultiplier_apply,
      Matrix.smul_apply, smul_eq_mul, skewPart_apply, toBlocks₁₁] at h00
    norm_num [e] at h00
  exact ⟨hSVD, hrank, hJtrue_min, hres0, hrep_eq, hnot_lit⟩
/-- **Counterexample to the full-rank uniqueness criterion for skew-symmetric Procrustes**: on
`Fin 2`, $T = \mathrm{diag}(1, 0)$ and $Z_1 = E_{1, 0}$ admit a unique skew-symmetric Procrustes
minimizer even though $\mathrm{rank}(T) = 1 \ne 2$, refuting
`(∃! J, Matrix.IsSkewProcrustesMin T Z₁ J) ↔ T.rank = Fintype.card (Fin 2)`. -/
theorem not_unique_iff_rank_eq_card_fin_two :
    let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let Z₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0]]
    (∃! J : Matrix (Fin 2) (Fin 2) ℝ, Matrix.IsSkewProcrustesMin T Z₁ J) ∧
      T.rank ≠ Fintype.card (Fin 2) ∧
      ¬ ((∃! J : Matrix (Fin 2) (Fin 2) ℝ, Matrix.IsSkewProcrustesMin T Z₁ J) ↔
        T.rank = Fintype.card (Fin 2)) := by
  intro T Z₁; have hw := Matrix.isSkewProcrustesMin_fin_two_rank_one_witness
  have hT : T = Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hZ : Z₁ = Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then 1 else 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hT, hZ]
  have hne : (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0).rank ≠
      Fintype.card (Fin 2) := by rw [hw.1, Fintype.card_fin]; decide
  exact ⟨hw.2.1, hne, fun hiff ↦ hne (hiff.mp hw.2.1)⟩
end SkewProcrustesErrata
/-! ### 2. Positive-Semidefinite Procrustes Subproblem, Convexity, Coercivity, and Non-Attainment -/
section PosSemidefCone
/-- The cone `{R : Matrix n n ℝ | R.PosSemidef}` is convex over `ℝ`. -/
theorem convex_setOf_posSemidef {n : Type*} : Convex ℝ {R : Matrix n n ℝ | R.PosSemidef} :=
  fun _ hR₁ _ hR₂ _ _ ha hb _ ↦ (hR₁.smul ha).add (hR₂.smul hb)
/-- The cone `{R : Matrix n n ℝ | R.PosSemidef}` is topologically closed in `Matrix n n ℝ`. -/
theorem isClosed_setOf_posSemidef {n : Type*} [Finite n] :
    IsClosed {R : Matrix n n ℝ | R.PosSemidef} := by
  let _ := Fintype.ofFinite n
  have heq : {R : Matrix n n ℝ | R.PosSemidef} =
      (⋂ i : n, ⋂ j : n, {R : Matrix n n ℝ | R j i = R i j}) ∩
        ⋂ x : n → ℝ, {R : Matrix n n ℝ | 0 ≤ x ⬝ᵥ (R *ᵥ x)} := by
    ext R; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      posSemidef_iff_dotProduct_mulVec, IsHermitian, conjTranspose_eq_transpose_of_trivial,
      star_trivial, ← Matrix.ext_iff, transpose_apply]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_eq (continuous_matrix_apply j i) (continuous_matrix_apply i j)) ?_
  refine isClosed_iInter fun x ↦ isClosed_le continuous_const ?_
  simp only [dotProduct, mulVec]
  exact continuous_sum_finset _ fun i _ ↦ continuous_const.mul <|
    continuous_sum_finset _ fun j _ ↦ (continuous_matrix_apply i j).mul continuous_const
end PosSemidefCone

section PosSemidefProcrustes
variable {n k : Type*} [Fintype n]
/-- Shifted target $\mathcal{Z}_2 = J \mathcal{T} - \mathcal{Z}$ for the positive-semidefinite
Procrustes subproblem at fixed $J$. -/
def psdProcrustesTarget (Z : Matrix n k ℝ) (J : Matrix n n ℝ) (T : Matrix n k ℝ) :
    Matrix n k ℝ := J * T - Z
theorem psdProcrustesTarget_def (Z : Matrix n k ℝ) (J : Matrix n n ℝ) (T : Matrix n k ℝ) :
    psdProcrustesTarget Z J T = J * T - Z := by rfl
@[simp, grind =] theorem psdProcrustesTarget_apply (Z : Matrix n k ℝ) (J : Matrix n n ℝ)
    (T : Matrix n k ℝ) (i : n) (j : k) :
    psdProcrustesTarget Z J T i j = (J * T) i j - Z i j := by rfl
/-- Exact algebraic residual negation $Z - (J - R) T = -(\mathcal{Z}_2 - R T)$. -/
theorem sub_skew_sub_mul_eq_neg_psdProcrustesTarget_sub
    (Z : Matrix n k ℝ) (J R : Matrix n n ℝ) (T : Matrix n k ℝ) :
    Z - (J - R) * T = -(psdProcrustesTarget Z J T - R * T) := by
  rw [psdProcrustesTarget_def, Matrix.sub_mul]; abel
/-- Frobenius norm reduction $\|Z - (J - R) T\|_F = \|\mathcal{Z}_2 - R T\|_F$ at fixed $J$. -/
theorem frobenius_norm_sub_skew_sub_eq_psdProcrustesTarget [Fintype k]
    (Z : Matrix n k ℝ) (J R : Matrix n n ℝ) (T : Matrix n k ℝ) :
    ‖Z - (J - R) * T‖ = ‖psdProcrustesTarget Z J T - R * T‖ := by
  rw [sub_skew_sub_mul_eq_neg_psdProcrustesTarget_sub, norm_neg]
/-- Global minimizer predicate for $\min_{R' \succeq 0} \|Z_2 - R' T\|_F$. -/
def IsPosSemidefProcrustesMin [Fintype k] (T Z₂ : Matrix n k ℝ) (R : Matrix n n ℝ) : Prop :=
  R.PosSemidef ∧ ∀ R' : Matrix n n ℝ, R'.PosSemidef → ‖Z₂ - R * T‖ ≤ ‖Z₂ - R' * T‖
theorem isPosSemidefProcrustesMin_def [Fintype k] (T Z₂ : Matrix n k ℝ) (R : Matrix n n ℝ) :
    IsPosSemidefProcrustesMin T Z₂ R ↔
      R.PosSemidef ∧ ∀ R' : Matrix n n ℝ, R'.PosSemidef → ‖Z₂ - R * T‖ ≤ ‖Z₂ - R' * T‖ := Iff.rfl
@[simp, grind =] theorem isPosSemidefProcrustesMin_iff [Fintype k] {T Z₂ : Matrix n k ℝ}
    {R : Matrix n n ℝ} : IsPosSemidefProcrustesMin T Z₂ R ↔
      R.PosSemidef ∧ ∀ R' : Matrix n n ℝ, R'.PosSemidef → ‖Z₂ - R * T‖ ≤ ‖Z₂ - R' * T‖ := Iff.rfl
/-- Positive semidefiniteness extracted from `IsPosSemidefProcrustesMin`. -/
theorem IsPosSemidefProcrustesMin.posSemidef [Fintype k] {T Z₂ : Matrix n k ℝ} {R : Matrix n n ℝ}
    (h : IsPosSemidefProcrustesMin T Z₂ R) : R.PosSemidef := h.1
/-- Residual optimality inequality extracted from `IsPosSemidefProcrustesMin`. -/
theorem IsPosSemidefProcrustesMin.norm_sub_mul_le [Fintype k] {T Z₂ : Matrix n k ℝ}
    {R : Matrix n n ℝ} (h : IsPosSemidefProcrustesMin T Z₂ R) {R' : Matrix n n ℝ}
    (hR' : R'.PosSemidef) : ‖Z₂ - R * T‖ ≤ ‖Z₂ - R' * T‖ := h.2 R' hR'
/-- Minimizing $R' \mapsto \|Z - (J - R') T\|_F$ over $R' \succeq 0$ at fixed $J$ is equivalent to
`IsPosSemidefProcrustesMin T (psdProcrustesTarget Z J T) R`. -/
theorem isPosSemidefProcrustesMin_psdProcrustesTarget_iff [Fintype k]
    {Z T : Matrix n k ℝ} {J R : Matrix n n ℝ} :
    IsPosSemidefProcrustesMin T (psdProcrustesTarget Z J T) R ↔
      R.PosSemidef ∧
        ∀ R' : Matrix n n ℝ, R'.PosSemidef → ‖Z - (J - R) * T‖ ≤ ‖Z - (J - R') * T‖ := by
  rw [isPosSemidefProcrustesMin_iff]; simp_rw [frobenius_norm_sub_skew_sub_eq_psdProcrustesTarget]
/-- The Frobenius Procrustes residual $R \mapsto \|Z_2 - R T\|_F$ is convex on `Matrix n n ℝ`. -/
theorem convexOn_frobenius_norm_sub_mul_univ [Fintype k] (T Z₂ : Matrix n k ℝ) :
    ConvexOn ℝ Set.univ (fun R : Matrix n n ℝ ↦ ‖Z₂ - R * T‖) := by
  refine ⟨convex_univ, fun R₁ _ R₂ _ a b ha hb hab ↦ ?_⟩
  have hsplit : Z₂ - (a • R₁ + b • R₂) * T = a • (Z₂ - R₁ * T) + b • (Z₂ - R₂ * T) := by
    calc Z₂ - (a • R₁ + b • R₂) * T
        = (a + b) • Z₂ - (a • (R₁ * T) + b • (R₂ * T)) := by
          rw [hab, one_smul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
      _ = a • (Z₂ - R₁ * T) + b • (Z₂ - R₂ * T) := by rw [add_smul, smul_sub, smul_sub]; abel
  calc ‖Z₂ - (a • R₁ + b • R₂) * T‖
      = ‖a • (Z₂ - R₁ * T) + b • (Z₂ - R₂ * T)‖ := by rw [hsplit]
    _ ≤ ‖a • (Z₂ - R₁ * T)‖ + ‖b • (Z₂ - R₂ * T)‖ := norm_add_le _ _
    _ = a * ‖Z₂ - R₁ * T‖ + b * ‖Z₂ - R₂ * T‖ := by
        rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb]
/-- The Frobenius Procrustes residual $R \mapsto \|Z_2 - R T\|_F$ is convex on
`{R : Matrix n n ℝ | R.PosSemidef}`. -/
theorem convexOn_frobenius_norm_sub_mul_posSemidef [Fintype k] (T Z₂ : Matrix n k ℝ) :
    ConvexOn ℝ {R : Matrix n n ℝ | R.PosSemidef} (fun R : Matrix n n ℝ ↦ ‖Z₂ - R * T‖) :=
  (convexOn_frobenius_norm_sub_mul_univ T Z₂).subset (Set.subset_univ _) convex_setOf_posSemidef

/-- **Full-row-rank coercive attainment for the PSD Procrustes subproblem**: whenever
`T.rank = Fintype.card n`, a global PSD Procrustes minimizer exists for every `Z₂`. -/
theorem exists_isPosSemidefProcrustesMin_of_rank_eq_card [Fintype k] {T : Matrix n k ℝ}
    (hT : T.rank = Fintype.card n) (Z₂ : Matrix n k ℝ) :
    ∃ R : Matrix n n ℝ, IsPosSemidefProcrustesMin T Z₂ R := by
  classical
  let r₀ : ℝ := 2 * ‖Z₂‖ * ‖T.pinv‖
  have hr₀ : 0 ≤ r₀ := by positivity
  let B : Set (Matrix n n ℝ) := Set.pi Set.univ fun _ : n ↦ Set.pi Set.univ fun _ : n ↦
    Set.Icc (-r₀) r₀
  let K : Set (Matrix n n ℝ) := {R | R.PosSemidef} ∩ B
  have hK_comp : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_left
      isClosed_setOf_posSemidef
  have h0_mem : (0 : Matrix n n ℝ) ∈ K :=
    ⟨PosSemidef.zero, fun _ _ _ _ ↦ ⟨by simp [hr₀], by simp [hr₀]⟩⟩
  have hcont : Continuous (fun R : Matrix n n ℝ ↦ ‖Z₂ - R * T‖) :=
    continuous_norm.comp <| continuous_const.sub <| continuous_matrix fun i _ ↦
      continuous_sum_finset _ fun l _ ↦ (continuous_matrix_apply i l).mul continuous_const
  obtain ⟨R₀, ⟨hR₀_psd, _⟩, hR₀_min⟩ := hK_comp.exists_isMinOn ⟨0, h0_mem⟩ hcont.continuousOn
  refine ⟨R₀, hR₀_psd, fun R' hR' ↦ ?_⟩
  have hR₀_le_Z₂ : ‖Z₂ - R₀ * T‖ ≤ ‖Z₂‖ := by simpa using hR₀_min h0_mem
  by_cases hle : ‖Z₂ - R' * T‖ ≤ ‖Z₂‖
  · refine hR₀_min ⟨hR', fun i _ j _ ↦ ?_⟩
    have hRT_le : ‖R' * T‖ ≤ 2 * ‖Z₂‖ := by
      have htri : ‖R' * T‖ ≤ ‖Z₂‖ + ‖Z₂ - R' * T‖ :=
        (congrArg norm (by abel : R' * T = Z₂ - (Z₂ - R' * T))).trans_le (norm_sub_le _ _)
      linarith
    have hR'_eq : R' = (R' * T) * T.pinv := by
      rw [Matrix.mul_assoc, Matrix.mul_pinv_eq_one_of_rank_eq_card hT, Matrix.mul_one]
    have hR'_norm : ‖R'‖ ≤ r₀ :=
      (congrArg norm hR'_eq).trans_le <| (frobenius_norm_mul _ _).trans <|
        mul_le_mul_of_nonneg_right hRT_le (norm_nonneg _)
    exact abs_le.mp (by
      simpa only [Real.norm_eq_abs] using (norm_apply_le_frobenius_norm R' i j).trans hR'_norm)
  · push Not at hle; exact hR₀_le_Z₂.trans hle.le

/-- **Full-row-rank existence and uniqueness for the PSD Procrustes subproblem**: whenever
`T.rank = Fintype.card n`, the PSD Procrustes minimizer exists and is unique for every `Z₂`. -/
theorem existsUnique_isPosSemidefProcrustesMin_of_rank_eq_card [Fintype k] {T : Matrix n k ℝ}
    (hT : T.rank = Fintype.card n) (Z₂ : Matrix n k ℝ) :
    ∃! R : Matrix n n ℝ, IsPosSemidefProcrustesMin T Z₂ R := by
  classical
  obtain ⟨R₀, hR₀⟩ := exists_isPosSemidefProcrustesMin_of_rank_eq_card hT Z₂
  refine ⟨R₀, hR₀, fun R hR ↦ ?_⟩
  let M : Matrix n n ℝ := (1 / 2 : ℝ) • R + (1 / 2 : ℝ) • R₀
  have hM_psd : M.PosSemidef :=
    convex_setOf_posSemidef hR.posSemidef hR₀.posSemidef (by norm_num) (by norm_num) (by norm_num)
  let U : Matrix n k ℝ := Z₂ - R * T
  let V : Matrix n k ℝ := Z₂ - R₀ * T
  have hnorm_eq : ‖U‖ ^ 2 = ‖V‖ ^ 2 := by
    rw [le_antisymm (hR.norm_sub_mul_le hR₀.posSemidef) (hR₀.norm_sub_mul_le hR.posSemidef)]
  have hM_le : ‖V‖ ^ 2 ≤ ‖Z₂ - M * T‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hR₀.norm_sub_mul_le hM_psd) 2
  have hmid : Z₂ - M * T = (1 / 2 : ℝ) • (U + V) := by
    simp only [M, U, V, Matrix.add_mul, Matrix.smul_mul]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hdiff : U - V = -(R - R₀) * T := by simp only [U, V, Matrix.sub_mul, Matrix.neg_mul]; abel
  have hpara : ‖U + V‖ ^ 2 + ‖U - V‖ ^ 2 = 2 * ‖U‖ ^ 2 + 2 * ‖V‖ ^ 2 := by
    linarith [norm_add_sq_real U V, norm_sub_sq_real U V]
  have hmid_sq : ‖Z₂ - M * T‖ ^ 2 = (1 / 4 : ℝ) * ‖U + V‖ ^ 2 := by
    rw [hmid, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring
  have hUV0 : ‖U - V‖ ^ 2 = 0 :=
    le_antisymm (by linarith [hnorm_eq, hM_le, hmid_sq, hpara]) (sq_nonneg _)
  have hRT_eq : (R - R₀) * T = 0 := by
    have h1 : -(R - R₀) * T = 0 := hdiff ▸ norm_eq_zero.mp (sq_eq_zero_iff.mp hUV0)
    simpa only [Matrix.neg_mul, neg_eq_zero] using h1
  refine sub_eq_zero.mp ?_
  rw [← Matrix.mul_one (R - R₀), ← Matrix.mul_pinv_eq_one_of_rank_eq_card hT, ← Matrix.mul_assoc,
    hRT_eq, Matrix.zero_mul]

end PosSemidefProcrustes

section GillisSharmaNonAttainment

/-- **Gillis–Sharma rank-deficient PSD Procrustes non-attainment theorem**: on `Fin 2` at
$T = \mathrm{diag}(1, 0)$ and $Z_2 = E_{1, 0}$, the Frobenius residual over `{R | R.PosSemidef}`
has infimum `0` (`IsGLB ... 0`, via $R_\varepsilon = \begin{bmatrix} \varepsilon & 1 \\ 1 &
\varepsilon^{-1} \end{bmatrix}$), yet no PSD matrix attains the infimum. -/
theorem not_exists_isPosSemidefProcrustesMin_fin_two_rank_one :
    let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let Z₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0]]
    T.rank = 1 ∧
      IsGLB ((fun R : Matrix (Fin 2) (Fin 2) ℝ ↦ ‖Z₂ - R * T‖) ''
        {R : Matrix (Fin 2) (Fin 2) ℝ | R.PosSemidef}) 0 ∧
      ¬ ∃ R : Matrix (Fin 2) (Fin 2) ℝ, IsPosSemidefProcrustesMin T Z₂ R := by
  intro T Z₂
  have hT_eq : T = Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hrank : T.rank = 1 := hT_eq ▸ Matrix.isSkewProcrustesMin_fin_two_rank_one_witness.1
  have hfam : ∀ ε : ℝ, 0 < ε →
      ∃ R : Matrix (Fin 2) (Fin 2) ℝ, R.PosSemidef ∧ ‖Z₂ - R * T‖ = ε := fun ε hε ↦ by
    let Rε : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![ε, 1], ![1, 1 / ε]]
    refine ⟨Rε, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_, ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Rε]
    · simp only [star_trivial, Rε, dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hid : x 0 * (ε * x 0 + 1 * x 1) + x 1 * (1 * x 0 + 1 / ε * x 1) =
          (ε * x 0 + x 1) ^ 2 / ε := by field_simp [hε.ne']
      rw [hid]; exact div_nonneg (sq_nonneg _) hε.le
    · refine (sq_eq_sq₀ (norm_nonneg _) hε.le).mp ?_
      rw [frobenius_norm_sq_real]
      simp only [Z₂, Rε, T, Fin.sum_univ_two, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hglb : IsGLB ((fun R : Matrix (Fin 2) (Fin 2) ℝ ↦ ‖Z₂ - R * T‖) ''
      {R : Matrix (Fin 2) (Fin 2) ℝ | R.PosSemidef}) 0 := by
    refine ⟨by rintro _ ⟨R, _, rfl⟩; exact norm_nonneg _, fun b hb ↦ ?_⟩
    by_contra! hb_pos
    obtain ⟨Rε, hRε_psd, hRε_norm⟩ := hfam (b / 2) (by linarith)
    linarith [hb ⟨Rε, hRε_psd, rfl⟩]
  refine ⟨hrank, hglb, fun ⟨R, hR_psd, hR_min⟩ ↦ ?_⟩
  have hnorm0 : ‖Z₂ - R * T‖ = 0 :=
    le_antisymm (hglb.2 fun _ ⟨R', hR', hval⟩ ↦ hval ▸ hR_min R' hR') (norm_nonneg _)
  have hRT : R * T = Z₂ := (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
  have hR00 : R 0 0 = 0 := by
    simpa [T, Z₂, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hRT 0) 0
  have hR10 : R 1 0 = 1 := by
    simpa [T, Z₂, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hRT 1) 0
  have hR01 : R 0 1 = 1 := by
    simpa [transpose_apply, hR10] using congrFun (congrFun hR_psd.isHermitian.isSymm.eq 1) 0
  let x : Fin 2 → ℝ := ![-(R 1 1 + 1), 2]
  have hnn : 0 ≤ x ⬝ᵥ (R *ᵥ x) := by
    simpa only [star_trivial] using hR_psd.dotProduct_mulVec_nonneg x
  simp only [x, dotProduct, mulVec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    hR00, hR01, hR10] at hnn
  linarith

end GillisSharmaNonAttainment
/-! ### 3. Smooth Gradient Calculus, Spectral Lipschitz Bound, and Erratum 3 -/
section SmoothGradientAndErratum3
variable {n k : Type*} [Fintype n] [Fintype k]
/-- Smooth half-squared Frobenius objective $\frac{1}{2} \|Z_2 - Q T\|_F^2$. -/
noncomputable def psdProcrustesHalfSq (T Z₂ : Matrix n k ℝ) (Q : Matrix n n ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖Z₂ - Q * T‖ ^ 2
theorem psdProcrustesHalfSq_def (T Z₂ : Matrix n k ℝ) (Q : Matrix n n ℝ) :
    psdProcrustesHalfSq T Z₂ Q = (1 / 2 : ℝ) * ‖Z₂ - Q * T‖ ^ 2 := by rfl
@[simp] theorem psdProcrustesHalfSq_mul_self (T : Matrix n k ℝ) (Q : Matrix n n ℝ) :
    psdProcrustesHalfSq T (Q * T) Q = 0 := by simp [psdProcrustesHalfSq_def]
/-- Nonnegativity $0 \le \frac{1}{2}\|Z_2 - Q T\|_F^2$ of `psdProcrustesHalfSq`. -/
theorem psdProcrustesHalfSq_nonneg (T Z₂ : Matrix n k ℝ) (Q : Matrix n n ℝ) :
    0 ≤ psdProcrustesHalfSq T Z₂ Q := by rw [psdProcrustesHalfSq_def]; positivity
/-- Minimizing $\|Z_2 - R T\|_F$ over $R \succeq 0$ is equivalent to minimizing
`psdProcrustesHalfSq T Z₂`. -/
theorem isPosSemidefProcrustesMin_iff_psdProcrustesHalfSq_le
    {T Z₂ : Matrix n k ℝ} {R : Matrix n n ℝ} :
    IsPosSemidefProcrustesMin T Z₂ R ↔ R.PosSemidef ∧ ∀ R' : Matrix n n ℝ, R'.PosSemidef →
      psdProcrustesHalfSq T Z₂ R ≤ psdProcrustesHalfSq T Z₂ R' := by
  rw [isPosSemidefProcrustesMin_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun R' ↦ imp_congr_right fun _ ↦ ?_
  simp only [psdProcrustesHalfSq_def]
  exact ⟨fun h ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) (by norm_num),
    fun h ↦ le_of_sq_le_sq (by linarith) (norm_nonneg _)⟩
/-- Euclidean (Frobenius) gradient $Q T T^\top - Z_2 T^\top$ of `psdProcrustesHalfSq T Z₂`. -/
def psdProcrustesGrad (T Z₂ : Matrix n k ℝ) (Q : Matrix n n ℝ) : Matrix n n ℝ :=
  Q * T * Tᵀ - Z₂ * Tᵀ
theorem psdProcrustesGrad_def (T Z₂ : Matrix n k ℝ) (Q : Matrix n n ℝ) :
    psdProcrustesGrad T Z₂ Q = Q * T * Tᵀ - Z₂ * Tᵀ := by rfl
@[simp, grind =] theorem psdProcrustesGrad_apply (T Z₂ : Matrix n k ℝ) (Q : Matrix n n ℝ)
    (i j : n) : psdProcrustesGrad T Z₂ Q i j = (Q * T * Tᵀ) i j - (Z₂ * Tᵀ) i j := by rfl
@[simp] theorem psdProcrustesGrad_zero (T Z₂ : Matrix n k ℝ) :
    psdProcrustesGrad T Z₂ 0 = -(Z₂ * Tᵀ) := by simp [psdProcrustesGrad_def]
/-- Factored residual form `psdProcrustesGrad T Z₂ Q = -(Z₂ - Q * T) * Tᵀ`. -/
theorem psdProcrustesGrad_eq_neg_sub_mul_transpose (T Z₂ : Matrix n k ℝ) (Q : Matrix n n ℝ) :
    psdProcrustesGrad T Z₂ Q = -(Z₂ - Q * T) * Tᵀ := by
  rw [psdProcrustesGrad_def, Matrix.neg_mul, Matrix.sub_mul, neg_sub]
/-- **Exact second-order Taylor identity** for `psdProcrustesHalfSq T Z₂`. -/
theorem psdProcrustesHalfSq_eq_taylor (T Z₂ : Matrix n k ℝ) (Q R : Matrix n n ℝ) :
    psdProcrustesHalfSq T Z₂ R = psdProcrustesHalfSq T Z₂ Q +
      ⟪psdProcrustesGrad T Z₂ Q, R - Q⟫_ℝ + (1 / 2 : ℝ) * ‖(R - Q) * T‖ ^ 2 := by
  have hsplit : Z₂ - R * T = (Z₂ - Q * T) - (R - Q) * T := by rw [Matrix.sub_mul]; abel
  have hinner : ⟪Z₂ - Q * T, (R - Q) * T⟫_ℝ = -⟪psdProcrustesGrad T Z₂ Q, R - Q⟫_ℝ := by
    rw [frobenius_inner_mul_right, psdProcrustesGrad_eq_neg_sub_mul_transpose, Matrix.neg_mul,
      inner_neg_left, neg_neg]
  rw [psdProcrustesHalfSq_def, psdProcrustesHalfSq_def, hsplit, norm_sub_sq_real, hinner]; ring
/-- Convexity of `psdProcrustesHalfSq T Z₂` on `{R : Matrix n n ℝ | R.PosSemidef}`. -/
theorem convexOn_psdProcrustesHalfSq (T Z₂ : Matrix n k ℝ) :
    ConvexOn ℝ {R : Matrix n n ℝ | R.PosSemidef} (psdProcrustesHalfSq T Z₂) := by
  refine ⟨convex_setOf_posSemidef, fun R₁ _ R₂ _ a b ha hb hab ↦ ?_⟩
  let M : Matrix n n ℝ := a • R₁ + b • R₂
  have hlin : a • (R₁ - M) + b • (R₂ - M) = 0 := by
    ext i j; simp only [M, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply]; linear_combination -hab * (a * R₁ i j + b * R₂ i j)
  have hcomb : a * ⟪psdProcrustesGrad T Z₂ M, R₁ - M⟫_ℝ +
      b * ⟪psdProcrustesGrad T Z₂ M, R₂ - M⟫_ℝ = 0 := by
    rw [← frobenius_inner_smul_right_real, ← frobenius_inner_smul_right_real, ← inner_add_right,
      congrArg (⟪psdProcrustesGrad T Z₂ M, ·⟫_ℝ) hlin, inner_zero_right]
  have ha1 : a * (psdProcrustesHalfSq T Z₂ M + ⟪psdProcrustesGrad T Z₂ M, R₁ - M⟫_ℝ) ≤
      a * psdProcrustesHalfSq T Z₂ R₁ := by
    rw [psdProcrustesHalfSq_eq_taylor T Z₂ M R₁]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) ha
  have hb2 : b * (psdProcrustesHalfSq T Z₂ M + ⟪psdProcrustesGrad T Z₂ M, R₂ - M⟫_ℝ) ≤
      b * psdProcrustesHalfSq T Z₂ R₂ := by
    rw [psdProcrustesHalfSq_eq_taylor T Z₂ M R₂]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hb
  have hsum : (a + b) * psdProcrustesHalfSq T Z₂ M = psdProcrustesHalfSq T Z₂ M := by
    rw [hab, one_mul]
  simp only [smul_eq_mul]; change psdProcrustesHalfSq T Z₂ M ≤ _; linarith
/-- **Frobenius smoothness upper bound**: $\|D T\|_F^2 \le \|T\|_F^2 \|D\|_F^2$. -/
theorem frobenius_norm_mul_sq_le_frobenius_sq {m : Type*} [Fintype m]
    (D : Matrix m n ℝ) (T : Matrix n k ℝ) : ‖D * T‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖D‖ ^ 2 := by
  have hle := pow_le_pow_left₀ (norm_nonneg _) (frobenius_norm_mul D T) 2
  linarith [mul_pow ‖D‖ ‖T‖]
/-- Identification of the Euclidean operator norm of `Matrix.toEuclideanLin T` with its leading
singular value $\sigma_1(T) = (\mathrm{toEuclideanLin}\ T).\mathrm{singularValues}\ 0$. -/
theorem opNorm_toEuclideanLin_eq_singularValues_zero [DecidableEq k] (T : Matrix n k ℝ) :
    ‖(Matrix.toEuclideanLin T).toContinuousLinearMap‖ =
      (Matrix.toEuclideanLin T).singularValues 0 :=
  LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero (Matrix.toEuclideanLin T)
/-- **Spectral smoothness upper bound (operator-norm form)**:
$\|D T\|_F^2 \le \|(\mathrm{toEuclideanLin}\ T).\mathrm{toContinuousLinearMap}\|^2 \|D\|_F^2$. -/
theorem frobenius_norm_mul_sq_le_opNorm_sq {m : Type*} [Fintype m] [DecidableEq k]
    (D : Matrix m n ℝ) (T : Matrix n k ℝ) :
    ‖D * T‖ ^ 2 ≤ ‖(Matrix.toEuclideanLin T).toContinuousLinearMap‖ ^ 2 * ‖D‖ ^ 2 := by
  classical
  set A := (Matrix.toEuclideanLin T).toContinuousLinearMap
  set B := (Matrix.toEuclideanLin Tᵀ).toContinuousLinearMap
  have hB_adj : B = ContinuousLinearMap.adjoint A := by
    apply ContinuousLinearMap.coe_injective
    change Matrix.toEuclideanLin Tᵀ = LinearMap.adjoint (Matrix.toEuclideanLin T)
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
  have hnorm_eq : ‖B‖ = ‖A‖ := by rw [hB_adj, LinearIsometryEquiv.norm_map]
  have hrow : ∀ i : m, ∑ l : k, (D * T) i l ^ 2 ≤ ‖A‖ ^ 2 * ∑ j : n, D i j ^ 2 := fun i ↦ by
    let v : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j : n ↦ D i j)
    have hBv : ∀ l : k, B v l = (D * T) i l := fun l ↦ by
      change (Tᵀ *ᵥ v) l = (D * T) i l
      simp only [mulVec, dotProduct, transpose_apply, Matrix.mul_apply, v]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hlhs : ∑ l : k, (D * T) i l ^ 2 = ‖B v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [hBv l, Real.norm_eq_abs, sq_abs]
    have hrhs : ∑ j : n, D i j ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [v, Real.norm_eq_abs, sq_abs]
    rw [hlhs, hrhs, ← hnorm_eq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm v) 2
  rw [frobenius_norm_sq_real, frobenius_norm_sq_real, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ hrow i
/-- **Spectral smoothness upper bound ($\sigma_1(T)^2$ form)**:
$\|D T\|_F^2 \le \sigma_1(T)^2 \|D\|_F^2$. -/
theorem frobenius_norm_mul_sq_le_singularValues_zero_sq {m : Type*} [Fintype m] [DecidableEq k]
    (D : Matrix m n ℝ) (T : Matrix n k ℝ) :
    ‖D * T‖ ^ 2 ≤ ((Matrix.toEuclideanLin T).singularValues 0) ^ 2 * ‖D‖ ^ 2 := by
  rw [← opNorm_toEuclideanLin_eq_singularValues_zero]; exact frobenius_norm_mul_sq_le_opNorm_sq D T
/-- Algorithm 1 line 1 Lipschitz constant $L = \sigma_1(\mathcal{T})^2$. -/
noncomputable def alg1LipschitzConst [DecidableEq k] (T : Matrix n k ℝ) : ℝ :=
  ((Matrix.toEuclideanLin T).singularValues 0) ^ 2
theorem alg1LipschitzConst_def [DecidableEq k] (T : Matrix n k ℝ) :
    alg1LipschitzConst T = ((Matrix.toEuclideanLin T).singularValues 0) ^ 2 := by rfl
/-- Nonnegativity `0 ≤ alg1LipschitzConst T`. -/
theorem alg1LipschitzConst_nonneg [DecidableEq k] (T : Matrix n k ℝ) :
    0 ≤ alg1LipschitzConst T := sq_nonneg _
@[simp] theorem alg1LipschitzConst_zero [DecidableEq k] :
    alg1LipschitzConst (0 : Matrix n k ℝ) = 0 := by
  simp [alg1LipschitzConst_def, LinearMap.singularValues_zero]
/-- `0 < alg1LipschitzConst T` if and only if `T ≠ 0`. -/
theorem alg1LipschitzConst_pos_iff_ne_zero [DecidableEq k] (T : Matrix n k ℝ) :
    0 < alg1LipschitzConst T ↔ T ≠ 0 := by
  constructor
  · intro hpos hT
    subst hT
    simp at hpos
  · intro hT
    rw [alg1LipschitzConst_def]
    refine sq_pos_of_pos ((LinearMap.singularValues_pos_iff_ne_zero _ 0).mpr fun h0 ↦ hT ?_)
    apply Matrix.toEuclideanLin.injective
    rw [map_zero, ← LinearMap.singularValues_eq_zero_iff]
    ext i
    exact le_antisymm
      ((LinearMap.singularValues_antitone _ (Nat.zero_le i)).trans_eq h0)
      (LinearMap.singularValues_nonneg _ i)
/-- Strict positivity `0 < alg1LipschitzConst T` whenever `T ≠ 0`. -/
theorem alg1LipschitzConst_pos_of_ne_zero [DecidableEq k] {T : Matrix n k ℝ} (hT : T ≠ 0) :
    0 < alg1LipschitzConst T :=
  (alg1LipschitzConst_pos_iff_ne_zero T).mpr hT
/-- **Spectral smoothness upper bound ($L = \sigma_1(\mathcal{T})^2$ form)**:
$\|D T\|_F^2 \le L \|D\|_F^2$. -/
theorem frobenius_norm_mul_sq_le_alg1LipschitzConst {m : Type*} [Fintype m] [DecidableEq k]
    (D : Matrix m n ℝ) (T : Matrix n k ℝ) :
    ‖D * T‖ ^ 2 ≤ alg1LipschitzConst T * ‖D‖ ^ 2 :=
  frobenius_norm_mul_sq_le_singularValues_zero_sq D T
/-- Algorithm 1 line 1 reciprocal condition-number ratio $q = \sigma_r^2 / L$, indexed by
`idx : ℕ` (where `idx = T.rank - 1` corresponds to $\sigma_r$ for $r = \mathrm{rank}(\mathcal{T})$).
-/
noncomputable def alg1CondRatio [DecidableEq k] (T : Matrix n k ℝ) (idx : ℕ) : ℝ :=
  ((Matrix.toEuclideanLin T).singularValues idx) ^ 2 / alg1LipschitzConst T
theorem alg1CondRatio_def [DecidableEq k] (T : Matrix n k ℝ) (idx : ℕ) :
    alg1CondRatio T idx =
      ((Matrix.toEuclideanLin T).singularValues idx) ^ 2 / alg1LipschitzConst T := by rfl
/-- Nonnegativity `0 ≤ alg1CondRatio T idx`. -/
theorem alg1CondRatio_nonneg [DecidableEq k] (T : Matrix n k ℝ) (idx : ℕ) :
    0 ≤ alg1CondRatio T idx :=
  div_nonneg (sq_nonneg _) (alg1LipschitzConst_nonneg T)
/-- Upper bound `alg1CondRatio T idx ≤ 1` from singular-value antitonicity
$\sigma_{\mathrm{idx}}(\mathcal{T}) \le \sigma_1(\mathcal{T})$. -/
theorem alg1CondRatio_le_one [DecidableEq k] (T : Matrix n k ℝ) (idx : ℕ) :
    alg1CondRatio T idx ≤ 1 := by
  rw [alg1CondRatio_def]
  rcases eq_or_lt_of_le (alg1LipschitzConst_nonneg T) with hL0 | hLpos
  · rw [← hL0, div_zero]
    exact zero_le_one
  · refine (div_le_one hLpos).mpr ?_
    rw [alg1LipschitzConst_def]
    exact pow_le_pow_left₀ (LinearMap.singularValues_nonneg _ idx)
      (LinearMap.singularValues_antitone _ (Nat.zero_le idx)) 2
/-- Unit-interval membership `alg1CondRatio T idx ∈ Set.Icc 0 1`. -/
theorem alg1CondRatio_mem_Icc [DecidableEq k] (T : Matrix n k ℝ) (idx : ℕ) :
    alg1CondRatio T idx ∈ Set.Icc 0 1 :=
  ⟨alg1CondRatio_nonneg T idx, alg1CondRatio_le_one T idx⟩
/-- Projected gradient operator $\mathcal{P}_\succeq(Q - L^{-1}(Q T T^\top - Z_2 T^\top))$ onto the
positive-semidefinite cone. -/
noncomputable def psdProjGradStep [DecidableEq n]
    (T Z₂ : Matrix n k ℝ) (L : ℝ) (Q : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.posSemidefProj (Q - (1 / L) • psdProcrustesGrad T Z₂ Q)
theorem psdProjGradStep_def [DecidableEq n]
    (T Z₂ : Matrix n k ℝ) (L : ℝ) (Q : Matrix n n ℝ) :
    psdProjGradStep T Z₂ L Q =
      Matrix.posSemidefProj (Q - (1 / L) • psdProcrustesGrad T Z₂ Q) := by rfl
@[simp] theorem posSemidef_psdProjGradStep [DecidableEq n]
    (T Z₂ : Matrix n k ℝ) (L : ℝ) (Q : Matrix n n ℝ) :
    (psdProjGradStep T Z₂ L Q).PosSemidef := Matrix.posSemidef_posSemidefProj _
/-- Symmetry of the projected PSD gradient iterate `psdProjGradStep T Z₂ L Q`. -/
theorem isSymm_psdProjGradStep [DecidableEq n]
    (T Z₂ : Matrix n k ℝ) (L : ℝ) (Q : Matrix n n ℝ) :
    (psdProjGradStep T Z₂ L Q).IsSymm := Matrix.isSymm_posSemidefProj _
@[simp] theorem transpose_psdProjGradStep [DecidableEq n]
    (T Z₂ : Matrix n k ℝ) (L : ℝ) (Q : Matrix n n ℝ) :
    (psdProjGradStep T Z₂ L Q)ᵀ = psdProjGradStep T Z₂ L Q := Matrix.transpose_posSemidefProj _
/-- **Counterexample to the untransposed gradient formula in the PSD Procrustes step**: on `Fin 2`
at $T = Z_2 = E_{0, 1}$, $Q = 0$, and $L = 1$, the literal untransposed expression
$Q T T^\top - Z_2 T$ vanishes identically and leaves the projected step stuck at $0$ with positive
residual $1$, whereas `psdProcrustesGrad T Z₂ 0` is $-E_{0, 0}$, producing
`psdProjGradStep T Z₂ 1 0 = E_{0, 0}` and exact zero residual. -/
theorem alg1_line504_literal_grad_counterexample_fin_two :
    let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
    let Z₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 0
    let E₀₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let gradLit : Matrix (Fin 2) (Fin 2) ℝ := Q * T * Tᵀ - Z₂ * T
    (∀ D : Matrix (Fin 2) (Fin 2) ℝ, ‖D * T‖ ^ 2 ≤ (1 : ℝ) * ‖D‖ ^ 2) ∧ gradLit = 0 ∧
      Matrix.posSemidefProj (Q - (1 / (1 : ℝ)) • gradLit) = 0 ∧
      ‖Z₂ - Matrix.posSemidefProj (Q - (1 / (1 : ℝ)) • gradLit) * T‖ = 1 ∧
      psdProcrustesGrad T Z₂ Q = -E₀₀ ∧ psdProjGradStep T Z₂ 1 Q = E₀₀ ∧
      ‖Z₂ - psdProjGradStep T Z₂ 1 Q * T‖ = 0 := by
  intro T Z₂ Q E₀₀ gradLit
  have hT_norm : ‖T‖ ^ 2 = 1 := by rw [frobenius_norm_sq_real]; simp [T, Fin.sum_univ_two]
  have hsmooth : ∀ D : Matrix (Fin 2) (Fin 2) ℝ, ‖D * T‖ ^ 2 ≤ (1 : ℝ) * ‖D‖ ^ 2 := fun D ↦ by
    simpa only [hT_norm] using frobenius_norm_mul_sq_le_frobenius_sq D T
  have hgrad_lit : gradLit = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gradLit, Q, T, Z₂]
  have hproj_lit : Matrix.posSemidefProj (Q - (1 / (1 : ℝ)) • gradLit) = 0 := by simp [Q, hgrad_lit]
  have hres_lit : ‖Z₂ - Matrix.posSemidefProj (Q - (1 / (1 : ℝ)) • gradLit) * T‖ = 1 := by
    rw [hproj_lit, Matrix.zero_mul, sub_zero]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa [Z₂, T] using hT_norm)
  have hgrad_rep : psdProcrustesGrad T Z₂ Q = -E₀₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, T, Z₂, E₀₀, Matrix.mul_apply]
  have hE₀₀_diag : E₀₀ = diagonal ![1, 0] := by ext i j; fin_cases i <;> fin_cases j <;> simp [E₀₀]
  have hproj_rep : psdProjGradStep T Z₂ 1 Q = E₀₀ := by
    rw [psdProjGradStep_def, hgrad_rep, one_div_one, one_smul]; dsimp only [Q]
    rw [zero_sub, neg_neg, hE₀₀_diag, Matrix.posSemidefProj_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hres_rep : ‖Z₂ - psdProjGradStep T Z₂ 1 Q * T‖ = 0 := by
    rw [hproj_rep]
    have hmul : E₀₀ * T = Z₂ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E₀₀, T, Z₂, Matrix.mul_apply]
    rw [hmul, sub_self, norm_zero]
  exact ⟨hsmooth, hgrad_lit, hproj_lit, hres_lit, hgrad_rep, hproj_rep, hres_rep⟩
end SmoothGradientAndErratum3
/-! ### 4. Nesterov Fast-Gradient Momentum Recurrence, Proximal Descent, and Algorithm 1 -/
section NesterovFGMWeights
/-- Nesterov fast-gradient parameter update
`(1 / 2) * (q - α ^ 2 + √((q - α ^ 2) ^ 2 + 4 * α ^ 2))`. -/
noncomputable def fgmAlphaNext (q α : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (q - α ^ 2 + √((q - α ^ 2) ^ 2 + 4 * α ^ 2))
theorem fgmAlphaNext_def (q α : ℝ) :
    fgmAlphaNext q α = (1 / 2 : ℝ) * (q - α ^ 2 + √((q - α ^ 2) ^ 2 + 4 * α ^ 2)) := by rfl
/-- Nesterov fast-gradient extrapolation weight `α * (1 - α) / (α ^ 2 + fgmAlphaNext q α)`. -/
noncomputable def fgmBeta (q α : ℝ) : ℝ := α * (1 - α) / (α ^ 2 + fgmAlphaNext q α)
theorem fgmBeta_def (q α : ℝ) :
    fgmBeta q α = α * (1 - α) / (α ^ 2 + fgmAlphaNext q α) := by rfl
/-- Recursive Nesterov fast-gradient momentum parameter sequence initialized at `α₀`. -/
noncomputable def fgmAlphaSeq (q α₀ : ℝ) : ℕ → ℝ
  | 0 => α₀
  | m + 1 => fgmAlphaNext q (fgmAlphaSeq q α₀ m)
@[simp, grind =] theorem fgmAlphaSeq_zero (q α₀ : ℝ) : fgmAlphaSeq q α₀ 0 = α₀ := by rfl
@[simp, grind =] theorem fgmAlphaSeq_succ (q α₀ : ℝ) (m : ℕ) :
    fgmAlphaSeq q α₀ (m + 1) = fgmAlphaNext q (fgmAlphaSeq q α₀ m) := by rfl
/-- Nonnegativity `0 ≤ fgmAlphaNext q α` for all real `q` and `α`. -/
theorem fgmAlphaNext_nonneg (q α : ℝ) : 0 ≤ fgmAlphaNext q α := by
  have habs : |q - α ^ 2| ≤ √((q - α ^ 2) ^ 2 + 4 * α ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg α])
  rw [fgmAlphaNext_def]; linarith [neg_le_abs (q - α ^ 2)]
/-- Strict positivity `0 < fgmAlphaNext q α` whenever `0 < α`. -/
theorem fgmAlphaNext_pos (q : ℝ) {α : ℝ} (hα : 0 < α) : 0 < fgmAlphaNext q α := by
  have habs : |q - α ^ 2| < √((q - α ^ 2) ^ 2 + 4 * α ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_of_pos hα])
  rw [fgmAlphaNext_def]; linarith [neg_le_abs (q - α ^ 2)]
/-- Strict positivity `0 < α ^ 2 + fgmAlphaNext q α` whenever `0 < α`. -/
theorem add_sq_fgmAlphaNext_pos (q : ℝ) {α : ℝ} (hα : 0 < α) :
    0 < α ^ 2 + fgmAlphaNext q α := add_pos (sq_pos_of_pos hα) (fgmAlphaNext_pos q hα)
/-- **Exact Nesterov quadratic relation**:
`(fgmAlphaNext q α) ^ 2 = (1 - fgmAlphaNext q α) * α ^ 2 + q * fgmAlphaNext q α`. -/
theorem fgmAlphaNext_sq (q α : ℝ) :
    (fgmAlphaNext q α) ^ 2 = (1 - fgmAlphaNext q α) * α ^ 2 + q * fgmAlphaNext q α := by
  have hr : √((q - α ^ 2) ^ 2 + 4 * α ^ 2) ^ 2 = (q - α ^ 2) ^ 2 + 4 * α ^ 2 :=
    Real.sq_sqrt (by positivity)
  rw [fgmAlphaNext_def]; linear_combination (1 / 4 : ℝ) * hr
/-- Factored complement identity
`(1 - fgmAlphaNext q α) * (fgmAlphaNext q α + α ^ 2) = fgmAlphaNext q α * (1 - q)`. -/
theorem one_sub_fgmAlphaNext_mul_eq (q α : ℝ) :
    (1 - fgmAlphaNext q α) * (fgmAlphaNext q α + α ^ 2) = fgmAlphaNext q α * (1 - q) := by
  linear_combination -(fgmAlphaNext_sq q α)
/-- Upper bound `fgmAlphaNext q α ≤ 1` whenever `q ≤ 1` and `0 < α`. -/
theorem fgmAlphaNext_le_one {q α : ℝ} (hq : q ≤ 1) (hα : 0 < α) : fgmAlphaNext q α ≤ 1 := by
  have hpos : 0 < fgmAlphaNext q α + α ^ 2 := by linarith [add_sq_fgmAlphaNext_pos q hα]
  have hprod : 0 ≤ (1 - fgmAlphaNext q α) * (fgmAlphaNext q α + α ^ 2) := by
    rw [one_sub_fgmAlphaNext_mul_eq]
    exact mul_nonneg (fgmAlphaNext_pos q hα).le (sub_nonneg.mpr hq)
  linarith [nonneg_of_mul_nonneg_left hprod hpos]
/-- Strict upper bound `fgmAlphaNext q α < 1` whenever `q < 1` and `0 < α`. -/
theorem fgmAlphaNext_lt_one {q α : ℝ} (hq : q < 1) (hα : 0 < α) : fgmAlphaNext q α < 1 := by
  have hpos : 0 < fgmAlphaNext q α + α ^ 2 := by linarith [add_sq_fgmAlphaNext_pos q hα]
  have hprod : 0 < (1 - fgmAlphaNext q α) * (fgmAlphaNext q α + α ^ 2) := by
    rw [one_sub_fgmAlphaNext_mul_eq]
    exact mul_pos (fgmAlphaNext_pos q hα) (sub_pos.mpr hq)
  linarith [pos_of_mul_pos_left hprod hpos.le]
/-- If `q ∈ [0, 1]` and `α₀ ∈ (0, 1)`, then `fgmAlphaSeq q α₀ m ∈ (0, 1]` for every `m : ℕ`. -/
theorem fgmAlphaSeq_mem_Ioc {q α₀ : ℝ} (hq : q ∈ Set.Icc 0 1) (hα₀ : α₀ ∈ Set.Ioo 0 1) :
    ∀ m : ℕ, fgmAlphaSeq q α₀ m ∈ Set.Ioc 0 1
  | 0 => ⟨hα₀.1, hα₀.2.le⟩
  | m + 1 =>
    let ihm := fgmAlphaSeq_mem_Ioc hq hα₀ m
    ⟨fgmAlphaNext_pos q ihm.1, fgmAlphaNext_le_one hq.2 ihm.1⟩
/-- If `q ∈ [0, 1)` and `α₀ ∈ (0, 1)`, then `fgmAlphaSeq q α₀ m ∈ (0, 1)` for every `m : ℕ`. -/
theorem fgmAlphaSeq_mem_Ioo {q α₀ : ℝ} (hq : q ∈ Set.Ico 0 1) (hα₀ : α₀ ∈ Set.Ioo 0 1) :
    ∀ m : ℕ, fgmAlphaSeq q α₀ m ∈ Set.Ioo 0 1
  | 0 => hα₀
  | m + 1 =>
    let ihm := fgmAlphaSeq_mem_Ioo hq hα₀ m
    ⟨fgmAlphaNext_pos q ihm.1, fgmAlphaNext_lt_one hq.2 ihm.1⟩
/-- Nonnegativity `0 ≤ fgmBeta q α` whenever `α ∈ (0, 1]`. -/
theorem fgmBeta_nonneg_of_mem_Ioc (q : ℝ) {α : ℝ} (hα : α ∈ Set.Ioc 0 1) : 0 ≤ fgmBeta q α := by
  rw [fgmBeta_def]
  exact div_nonneg (mul_nonneg hα.1.le (sub_nonneg.mpr hα.2)) (add_sq_fgmAlphaNext_pos q hα.1).le
/-- Strict positivity `0 < fgmBeta q α` whenever `α ∈ (0, 1)`. -/
theorem fgmBeta_pos_of_mem_Ioo (q : ℝ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) : 0 < fgmBeta q α := by
  rw [fgmBeta_def]
  exact div_pos (mul_pos hα.1 (sub_pos.mpr hα.2)) (add_sq_fgmAlphaNext_pos q hα.1)
/-- For `q ∈ [0, 1]` and `α₀ ∈ (0, 1)`, `fgmBeta q (fgmAlphaSeq q α₀ m)` is nonnegative. -/
theorem fgmBeta_fgmAlphaSeq_nonneg {q α₀ : ℝ} (hq : q ∈ Set.Icc 0 1) (hα₀ : α₀ ∈ Set.Ioo 0 1)
    (m : ℕ) : 0 ≤ fgmBeta q (fgmAlphaSeq q α₀ m) :=
  fgmBeta_nonneg_of_mem_Ioc q (fgmAlphaSeq_mem_Ioc hq hα₀ m)
/-- For `q ∈ [0, 1)` and `α₀ ∈ (0, 1)`, `fgmBeta q (fgmAlphaSeq q α₀ m)` is strictly positive. -/
theorem fgmBeta_fgmAlphaSeq_pos {q α₀ : ℝ} (hq : q ∈ Set.Ico 0 1) (hα₀ : α₀ ∈ Set.Ioo 0 1)
    (m : ℕ) : 0 < fgmBeta q (fgmAlphaSeq q α₀ m) :=
  fgmBeta_pos_of_mem_Ioo q (fgmAlphaSeq_mem_Ioo hq hα₀ m)
end NesterovFGMWeights

section ProximalDescentAndAlgorithm1
variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]

/-- **Fundamental proximal-gradient inequality on the positive-semidefinite cone**:
for `0 < L` satisfying `∀ D : Matrix n n ℝ, ‖D * T‖ ^ 2 ≤ L * ‖D‖ ^ 2`, any `Q`, and any feasible
`R` (`R.PosSemidef`), letting `R₁ := psdProjGradStep T Z₂ L Q`,
`psdProcrustesHalfSq T Z₂ R₁ + (L / 2) * ‖R - R₁‖ ^ 2 ≤
psdProcrustesHalfSq T Z₂ R + (L / 2) * ‖R - Q‖ ^ 2`. -/
theorem psdProcrustesHalfSq_psdProjGradStep_add_le
    {T Z₂ : Matrix n k ℝ} {L : ℝ} (hL : 0 < L)
    (hsmooth : ∀ D : Matrix n n ℝ, ‖D * T‖ ^ 2 ≤ L * ‖D‖ ^ 2)
    (Q : Matrix n n ℝ) {R : Matrix n n ℝ} (hR : R.PosSemidef) :
    let R₁ := psdProjGradStep T Z₂ L Q
    psdProcrustesHalfSq T Z₂ R₁ + (L / 2) * ‖R - R₁‖ ^ 2 ≤
      psdProcrustesHalfSq T Z₂ R + (L / 2) * ‖R - Q‖ ^ 2 := by
  intro R₁
  set Y : Matrix n n ℝ := Q - (1 / L) • psdProcrustesGrad T Z₂ Q
  have hR₁_eq : R₁ = (Matrix.isHermitian_symPart Y).posSemidefPart := by
    rw [show R₁ = psdProjGradStep T Z₂ L Q from rfl, psdProjGradStep_def, Matrix.posSemidefProj_def]
  have hvar_sym : ⟪Y.symPart - R₁, R - R₁⟫_ℝ ≤ 0 := by
    rw [hR₁_eq]
    simpa only [RCLike.re_to_real] using
      (Matrix.isHermitian_symPart Y).re_frobenius_inner_sub_posSemidefPart_nonpos hR
  have hdiff_symm : (R - R₁).IsSymm := hR.isHermitian.isSymm.sub (isSymm_psdProjGradStep T Z₂ L Q)
  have hvar : ⟪Y - R₁, R - R₁⟫_ℝ ≤ 0 := by
    have hY_decomp : Y - R₁ = (Y.symPart - R₁) + Y.skewPart := by
      nth_rw 1 [← symPart_add_skewPart Y]; abel
    rw [hY_decomp, inner_add_left,
      frobenius_inner_skew_symm_eq_zero (transpose_skewPart Y) hdiff_symm, add_zero]
    exact hvar_sym
  have hgrad_le : ⟪psdProcrustesGrad T Z₂ Q, R₁ - Q⟫_ℝ ≤
      ⟪psdProcrustesGrad T Z₂ Q, R - Q⟫_ℝ - L * ⟪Q - R₁, R - R₁⟫_ℝ := by
    have hY_expand : ⟪Y - R₁, R - R₁⟫_ℝ =
        ⟪Q - R₁, R - R₁⟫_ℝ - (1 / L) * ⟪psdProcrustesGrad T Z₂ Q, R - R₁⟫_ℝ := by
      have hY_sub : Y - R₁ = (Q - R₁) - (1 / L) • psdProcrustesGrad T Z₂ Q := by
        simp only [Y]; abel
      rw [hY_sub, inner_sub_left, frobenius_inner_smul_left_real]
    have hmulL : L * ⟪Q - R₁, R - R₁⟫_ℝ - ⟪psdProcrustesGrad T Z₂ Q, R - R₁⟫_ℝ ≤ 0 := by
      have h1 := mul_nonpos_of_nonneg_of_nonpos hL.le hvar
      rwa [hY_expand, mul_sub, ← mul_assoc, mul_one_div_cancel hL.ne', one_mul] at h1
    have hsplit_inner : ⟪psdProcrustesGrad T Z₂ Q, R - R₁⟫_ℝ =
        ⟪psdProcrustesGrad T Z₂ Q, R - Q⟫_ℝ - ⟪psdProcrustesGrad T Z₂ Q, R₁ - Q⟫_ℝ := by
      rw [← inner_sub_right]; congr 1; abel
    linarith
  have hthree : -L * ⟪Q - R₁, R - R₁⟫_ℝ =
      (L / 2) * ‖R - Q‖ ^ 2 - (L / 2) * ‖R - R₁‖ ^ 2 - (L / 2) * ‖R₁ - Q‖ ^ 2 := by
    have hRQ : R - Q = (R - R₁) - (Q - R₁) := by abel
    have hsq : ‖R - Q‖ ^ 2 = ‖R - R₁‖ ^ 2 - 2 * ⟪Q - R₁, R - R₁⟫_ℝ + ‖R₁ - Q‖ ^ 2 := by
      rw [hRQ, norm_sub_sq_real, norm_sub_rev Q R₁, frobenius_inner_comm_real (R - R₁) (Q - R₁)]
    linear_combination -(L / 2) * hsq
  have htaylor_R₁ := psdProcrustesHalfSq_eq_taylor T Z₂ Q R₁
  have htaylor_R := psdProcrustesHalfSq_eq_taylor T Z₂ Q R
  have hsm_R₁ : (1 / 2 : ℝ) * ‖(R₁ - Q) * T‖ ^ 2 ≤ (L / 2) * ‖R₁ - Q‖ ^ 2 := by
    linarith [hsmooth (R₁ - Q)]
  have hnn_R : 0 ≤ (1 / 2 : ℝ) * ‖(R - Q) * T‖ ^ 2 := by positivity
  linarith
/-- **Projected-gradient sufficient decrease** at `Q = R` for feasible `R` (`R.PosSemidef`). -/
theorem psdProcrustesHalfSq_psdProjGradStep_self_add_le
    {T Z₂ : Matrix n k ℝ} {L : ℝ} (hL : 0 < L)
    (hsmooth : ∀ D : Matrix n n ℝ, ‖D * T‖ ^ 2 ≤ L * ‖D‖ ^ 2)
    {R : Matrix n n ℝ} (hR : R.PosSemidef) :
    psdProcrustesHalfSq T Z₂ (psdProjGradStep T Z₂ L R) +
        (L / 2) * ‖psdProjGradStep T Z₂ L R - R‖ ^ 2 ≤ psdProcrustesHalfSq T Z₂ R := by
  have hprox := psdProcrustesHalfSq_psdProjGradStep_add_le (Z₂ := Z₂) hL hsmooth R hR
  dsimp only at hprox
  rwa [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero,
    norm_sub_rev R (psdProjGradStep T Z₂ L R)] at hprox
/-- Single iteration of the semi-analytical fast gradient method for port-Hamiltonian DMD, mapping
an unbundled state `(J, R, Q, α)` to `(J₁, R₁, Q₁, α₁)`. -/
noncomputable def phDMDFGMStep (Z T : Matrix n k ℝ) (L q : ℝ)
    (state : Matrix n n ℝ × Matrix n n ℝ × Matrix n n ℝ × ℝ) :
    Matrix n n ℝ × Matrix n n ℝ × Matrix n n ℝ × ℝ :=
  let J₁ := minNormSkewProcrustes T (skewProcrustesTarget Z state.2.1 T)
  let R₁ := psdProjGradStep T (psdProcrustesTarget Z J₁ T) L state.2.2.1
  (J₁, R₁, R₁ + fgmBeta q state.2.2.2 • (R₁ - state.2.1), fgmAlphaNext q state.2.2.2)
theorem phDMDFGMStep_def (Z T : Matrix n k ℝ) (L q : ℝ)
    (state : Matrix n n ℝ × Matrix n n ℝ × Matrix n n ℝ × ℝ) :
    phDMDFGMStep Z T L q state =
      let J₁ := minNormSkewProcrustes T (skewProcrustesTarget Z state.2.1 T)
      let R₁ := psdProjGradStep T (psdProcrustesTarget Z J₁ T) L state.2.2.1
      (J₁, R₁, R₁ + fgmBeta q state.2.2.2 • (R₁ - state.2.1), fgmAlphaNext q state.2.2.2) := by rfl
/-- Full iterate sequence of the semi-analytical fast gradient method initialized at `init`. -/
noncomputable def phDMDFGMIter (Z T : Matrix n k ℝ) (L q : ℝ)
    (init : Matrix n n ℝ × Matrix n n ℝ × Matrix n n ℝ × ℝ) :
    ℕ → Matrix n n ℝ × Matrix n n ℝ × Matrix n n ℝ × ℝ
  | 0 => init
  | m + 1 => phDMDFGMStep Z T L q (phDMDFGMIter Z T L q init m)
@[simp, grind =] theorem phDMDFGMIter_zero (Z T : Matrix n k ℝ) (L q : ℝ)
    (init : Matrix n n ℝ × Matrix n n ℝ × Matrix n n ℝ × ℝ) :
    phDMDFGMIter Z T L q init 0 = init := by rfl
@[simp, grind =] theorem phDMDFGMIter_succ (Z T : Matrix n k ℝ) (L q : ℝ)
    (init : Matrix n n ℝ × Matrix n n ℝ × Matrix n n ℝ × ℝ) (m : ℕ) :
    phDMDFGMIter Z T L q init (m + 1) =
      phDMDFGMStep Z T L q (phDMDFGMIter Z T L q init m) := by rfl
/-- The scalar momentum coordinate of `phDMDFGMIter` equals `fgmAlphaSeq q init.2.2.2`. -/
@[simp] theorem phDMDFGMIter_alpha_eq_fgmAlphaSeq (Z T : Matrix n k ℝ) (L q : ℝ)
    (init : Matrix n n ℝ × Matrix n n ℝ × Matrix n n ℝ × ℝ) :
    ∀ m : ℕ, (phDMDFGMIter Z T L q init m).2.2.2 = fgmAlphaSeq q init.2.2.2 m
  | 0 => rfl
  | m + 1 => by
    rw [phDMDFGMIter_succ, phDMDFGMStep_def, fgmAlphaSeq_succ,
      ← phDMDFGMIter_alpha_eq_fgmAlphaSeq Z T L q init m]
/-- **One-step port-Hamiltonian structure preservation of `phDMDFGMStep`**. -/
theorem phDMDFGMStep_skew_posSemidef_isSymm (Z T : Matrix n k ℝ) (L q : ℝ)
    {state : Matrix n n ℝ × Matrix n n ℝ × Matrix n n ℝ × ℝ} (hR : state.2.1.PosSemidef) :
    let s₁ := phDMDFGMStep Z T L q state
    s₁.1ᵀ = -s₁.1 ∧ s₁.2.1.PosSemidef ∧ s₁.2.2.1.IsSymm := by
  intro s₁; rw [show s₁ = phDMDFGMStep Z T L q state from rfl, phDMDFGMStep_def]
  refine ⟨transpose_minNormSkewProcrustes T _, posSemidef_psdProjGradStep T _ L _, ?_⟩
  have hR₁_symm := isSymm_psdProjGradStep T
    (psdProcrustesTarget Z (minNormSkewProcrustes T (skewProcrustesTarget Z state.2.1 T)) T)
    L state.2.2.1
  exact hR₁_symm.add ((hR₁_symm.sub hR.isHermitian.isSymm).smul _)
/-- **Multi-step port-Hamiltonian structure preservation of `phDMDFGMIter`**: when initialized with
`init.2.1.PosSemidef`, every iterate `m ≥ 1` has skew-symmetric `J^{(m)}`, positive-semidefinite
`R^{(m)}`, and symmetric momentum matrix `Q^{(m)}`. -/
theorem phDMDFGMIter_skew_posSemidef_isSymm (Z T : Matrix n k ℝ) (L q : ℝ)
    {init : Matrix n n ℝ × Matrix n n ℝ × Matrix n n ℝ × ℝ}
    (hR₀ : init.2.1.PosSemidef) {m : ℕ} (hm : 1 ≤ m) :
    let s := phDMDFGMIter Z T L q init m
    s.1ᵀ = -s.1 ∧ s.2.1.PosSemidef ∧ s.2.2.1.IsSymm := by
  rcases m with _ | m'
  · omega
  · clear hm; induction m' with
    | zero =>
      simpa only [phDMDFGMIter_succ, phDMDFGMIter_zero] using
        phDMDFGMStep_skew_posSemidef_isSymm Z T L q hR₀
    | succ d ih =>
      simpa only [phDMDFGMIter_succ] using phDMDFGMStep_skew_posSemidef_isSymm Z T L q ih.2.1
/-- **Quantitative descent of a safety-reinitialized step (`Q = R`)**:
`‖Z - (J₁ - R₁) * T‖ ^ 2 + L * ‖R₁ - R‖ ^ 2 ≤ ‖Z - (J - R) * T‖ ^ 2`. -/
theorem phDMDFGMStep_safety_reinit_sq_add_le
    (Z T : Matrix n k ℝ) {L : ℝ} (q : ℝ) (hL : 0 < L)
    (hsmooth : ∀ D : Matrix n n ℝ, ‖D * T‖ ^ 2 ≤ L * ‖D‖ ^ 2)
    {J R : Matrix n n ℝ} (hJ : Jᵀ = -J) (hR : R.PosSemidef) (α : ℝ) :
    let s₁ := phDMDFGMStep Z T L q (J, R, R, α)
    ‖Z - (s₁.1 - s₁.2.1) * T‖ ^ 2 + L * ‖s₁.2.1 - R‖ ^ 2 ≤ ‖Z - (J - R) * T‖ ^ 2 := by
  intro s₁
  set J₁ := minNormSkewProcrustes T (skewProcrustesTarget Z R T)
  set Z₂ := psdProcrustesTarget Z J₁ T; set R₁ := psdProjGradStep T Z₂ L R
  have hs₁ : s₁.1 = J₁ ∧ s₁.2.1 = R₁ := by
    rw [show s₁ = phDMDFGMStep Z T L q (J, R, R, α) from rfl, phDMDFGMStep_def]; exact ⟨rfl, rfl⟩
  rw [hs₁.1, hs₁.2]
  have hskew_step : ‖Z - (J₁ - R) * T‖ ≤ ‖Z - (J - R) * T‖ := by
    rw [frobenius_norm_sub_skew_sub_eq_skewProcrustesTarget Z J₁ R T,
      frobenius_norm_sub_skew_sub_eq_skewProcrustesTarget Z J R T]
    exact (isSkewProcrustesMin_minNormSkewProcrustes T (skewProcrustesTarget Z R T)).norm_sub_mul_le
      hJ
  have hskew_sq : ‖Z - (J₁ - R) * T‖ ^ 2 ≤ ‖Z - (J - R) * T‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hskew_step 2
  have hpsd_step := psdProcrustesHalfSq_psdProjGradStep_self_add_le (Z₂ := Z₂) hL hsmooth hR
  rw [show psdProjGradStep T Z₂ L R = R₁ from rfl, psdProcrustesHalfSq_def, psdProcrustesHalfSq_def,
    ← frobenius_norm_sub_skew_sub_eq_psdProcrustesTarget Z J₁ R₁ T,
    ← frobenius_norm_sub_skew_sub_eq_psdProcrustesTarget Z J₁ R T] at hpsd_step
  linarith
/-- **Monotonic residual decrease of a safety-reinitialized step (`Q = R`)**:
`‖Z - (J₁ - R₁) * T‖ ≤ ‖Z - (J - R) * T‖`. -/
theorem phDMDFGMStep_safety_reinit_norm_le
    (Z T : Matrix n k ℝ) {L : ℝ} (q : ℝ) (hL : 0 < L)
    (hsmooth : ∀ D : Matrix n n ℝ, ‖D * T‖ ^ 2 ≤ L * ‖D‖ ^ 2)
    {J R : Matrix n n ℝ} (hJ : Jᵀ = -J) (hR : R.PosSemidef) (α : ℝ) :
    let s₁ := phDMDFGMStep Z T L q (J, R, R, α)
    ‖Z - (s₁.1 - s₁.2.1) * T‖ ≤ ‖Z - (J - R) * T‖ := by
  intro s₁; have hsq := phDMDFGMStep_safety_reinit_sq_add_le Z T q hL hsmooth hJ hR α
  have hnn : 0 ≤ L * ‖s₁.2.1 - R‖ ^ 2 := mul_nonneg hL.le (sq_nonneg _)
  exact le_of_sq_le_sq (by linarith) (norm_nonneg _)
end ProximalDescentAndAlgorithm1
/-! ### 5. Nontrivial `Fin 2` Witnesses -/
section Witnesses
/-- Positive `[Nontrivial]` `Fin 2` witness for `IsPosSemidefProcrustesMin`: at $T = I_2$ and
$Z_2 = \mathrm{diag}(2, -1)$, $R = \mathrm{diag}(2, 0)$ solves `IsPosSemidefProcrustesMin T Z₂ R`
with positive optimal residual $1$. -/
theorem isPosSemidefProcrustesMin_witness_fin_two :
    ∃ (T Z₂ R : Matrix (Fin 2) (Fin 2) ℝ),
      IsPosSemidefProcrustesMin T Z₂ R ∧ ‖Z₂ - R * T‖ = 1 := by
  let d : Fin 2 → ℝ := ![2, -1]; let Z₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal d
  have hZ₂ : Z₂.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
  refine ⟨1, Z₂, hZ₂.posSemidefPart, ⟨hZ₂.posSemidef_posSemidefPart, fun R' hR' ↦ ?_⟩, ?_⟩
  · simpa only [Matrix.mul_one] using hZ₂.frobenius_norm_sub_posSemidefPart_le hR'
  · rw [Matrix.mul_one, hZ₂.posSemidefPart_diagonal d, diagonal_sub]
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [frobenius_norm_sq_real]; simp [d, Fin.sum_univ_two]
/-- Negative `[Nontrivial]` `Fin 2` witness for `IsPosSemidefProcrustesMin`: even among
positive-semidefinite matrices ($R = 0 \succeq 0$), `IsPosSemidefProcrustesMin 1 1 0` fails. -/
theorem not_isPosSemidefProcrustesMin_witness_fin_two :
    ∃ (T Z₂ R : Matrix (Fin 2) (Fin 2) ℝ),
      R.PosSemidef ∧ ¬ IsPosSemidefProcrustesMin T Z₂ R := by
  refine ⟨1, 1, 0, PosSemidef.zero, fun h ↦ ?_⟩
  have hle := h.norm_sub_mul_le PosSemidef.one
  rw [Matrix.zero_mul, sub_zero, Matrix.mul_one, sub_self, norm_zero] at hle
  have h10 : (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  have h00 := congrFun (congrFun h10 0) 0; simp at h00
/-- Concrete nontrivial `Fin 2` witness instantiating Algorithm 1 parameters
`L = alg1LipschitzConst T = 4` and `q = alg1CondRatio T 1 = 1 / 4` on $T = \mathrm{diag}(1, 2)$
and $Z = \begin{bmatrix} -1 & 2 \\ 2 & -1/2 \end{bmatrix}$ from $(J_0, R_0, R_0, 1 / 2)$:
verifies `0 < L`, `q ∈ Set.Icc 0 1`, spectral smoothness `∀ D, ‖D * T‖ ^ 2 ≤ L * ‖D‖ ^ 2`,
structure preservation `(s_m.1)ᵀ = -s_m.1 ∧ s_m.2.1.PosSemidef ∧ s_m.2.2.1.IsSymm` for all
`m ≥ 1`, positive momentum weights `0 < fgmBeta q s_m.2.2.2` for all `m : ℕ`, strict step-1
safety descent and residual norm non-increase, and nontrivial step-1 updates `s₁.1 ≠ 0` and
`s₁.2.1 ≠ 0`. -/
theorem phDMDFGMIter_witness_fin_two :
    let T : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
    let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 2], ![2, -(1 / 2)]]
    let L : ℝ := alg1LipschitzConst T
    let q : ℝ := alg1CondRatio T 1
    let init : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ ×
        Matrix (Fin 2) (Fin 2) ℝ × ℝ := (0, 0, 0, 1 / 2)
    L = 4 ∧ q = 1 / 4 ∧ 0 < L ∧ q ∈ Set.Icc 0 1 ∧
      (∀ D : Matrix (Fin 2) (Fin 2) ℝ, ‖D * T‖ ^ 2 ≤ L * ‖D‖ ^ 2) ∧
      (∀ m : ℕ, 1 ≤ m →
        let s := phDMDFGMIter Z T L q init m
        s.1ᵀ = -s.1 ∧ s.2.1.PosSemidef ∧ s.2.2.1.IsSymm) ∧
      (∀ m : ℕ, 0 < fgmBeta q (phDMDFGMIter Z T L q init m).2.2.2) ∧
      let s₁ := phDMDFGMIter Z T L q init 1
      ‖Z - (s₁.1 - s₁.2.1) * T‖ ^ 2 + L * ‖s₁.2.1 - init.2.1‖ ^ 2 ≤
        ‖Z - (init.1 - init.2.1) * T‖ ^ 2 ∧
      ‖Z - (s₁.1 - s₁.2.1) * T‖ ≤ ‖Z - (init.1 - init.2.1) * T‖ ∧
      s₁.1 ≠ 0 ∧ s₁.2.1 ≠ 0 := by
  intro T Z L q init
  let d : Fin 2 → ℝ := ![1, 2]
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let π : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  have hlin : Matrix.toEuclideanLin T = Matrix.toLin e.toBasis e.toBasis (diagonal d) :=
    e.toBasis.ext fun i ↦ by
      rw [Matrix.toLin_self]
      ext j
      fin_cases i <;> fin_cases j <;> simp [T, d, e, EuclideanSpace.basisFun_apply]
  have hπ : Antitone fun k : Fin 2 ↦ ‖d (π k)‖ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [d, π] at hij ⊢
  have hσ0 : (Matrix.toEuclideanLin T).singularValues 0 = 2 := by
    rw [hlin]
    simpa [d, π] using Matrix.singularValues_toLin_diagonal e d π hπ 0
  have hσ1 : (Matrix.toEuclideanLin T).singularValues 1 = 1 := by
    rw [hlin]
    simpa [d, π] using Matrix.singularValues_toLin_diagonal e d π hπ 1
  have hL_eq : L = 4 := by
    rw [show L = alg1LipschitzConst T from rfl, alg1LipschitzConst_def, hσ0]
    norm_num
  have hq_eq : q = 1 / 4 := by
    rw [show q = alg1CondRatio T 1 from rfl, alg1CondRatio_def, hσ1,
      show alg1LipschitzConst T = L from rfl, hL_eq]
    norm_num
  have hL_pos : 0 < L := by linarith
  have hq_mem : q ∈ Set.Icc 0 1 := ⟨by linarith, by linarith⟩
  have hsmooth : ∀ D : Matrix (Fin 2) (Fin 2) ℝ, ‖D * T‖ ^ 2 ≤ L * ‖D‖ ^ 2 := fun D ↦
    frobenius_norm_mul_sq_le_alg1LipschitzConst D T
  have hR₀ : init.2.1.PosSemidef := PosSemidef.zero
  have hJ₀ : init.1ᵀ = -init.1 := by simp [init]
  have hstruct : ∀ m : ℕ, 1 ≤ m →
      let s := phDMDFGMIter Z T L q init m
      s.1ᵀ = -s.1 ∧ s.2.1.PosSemidef ∧ s.2.2.1.IsSymm := fun m hm ↦
    phDMDFGMIter_skew_posSemidef_isSymm Z T L q hR₀ hm
  have hbeta : ∀ m : ℕ, 0 < fgmBeta q (phDMDFGMIter Z T L q init m).2.2.2 := fun m ↦ by
    rw [phDMDFGMIter_alpha_eq_fgmAlphaSeq]
    exact fgmBeta_fgmAlphaSeq_pos ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ m
  let s₁ := phDMDFGMIter Z T L q init 1
  have hs₁_step : s₁ = phDMDFGMStep Z T L q (init.1, init.2.1, init.2.1, init.2.2.2) := rfl
  have hdesc_sq :=
    hs₁_step ▸ phDMDFGMStep_safety_reinit_sq_add_le Z T q hL_pos hsmooth hJ₀ hR₀ init.2.2.2
  have hdesc_norm :=
    hs₁_step ▸ phDMDFGMStep_safety_reinit_norm_le Z T q hL_pos hsmooth hJ₀ hR₀ init.2.2.2
  have hs₁J_ne : s₁.1 ≠ 0 := by
    let eId : Fin 2 ⊕ Empty ≃ Fin 2 := Equiv.sumEmpty (Fin 2) Empty
    have hSVD : Matrix.IsBlockSVD eId eId T 1 d 1 :=
      Matrix.isBlockSVD_iff.mpr ⟨Submonoid.one_mem _, Submonoid.one_mem _,
        fun i ↦ by fin_cases i <;> simp [d],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [T, d, eId]⟩
    have hs₁J_eq : s₁.1 = Matrix.skewProcrustesSol eId eId 1 d 1 Z 0 := by
      have hZ₁ : skewProcrustesTarget Z init.2.1 T = Z := by simp [init, skewProcrustesTarget_def]
      calc s₁.1 = minNormSkewProcrustes T (skewProcrustesTarget Z init.2.1 T) := rfl
        _ = minNormSkewProcrustes T Z := by rw [hZ₁]
        _ = Matrix.skewProcrustesSol eId eId 1 d 1 Z 0 :=
          minNormSkewProcrustes_eq_skewProcrustesSol_zero hSVD Z
    intro h0
    have h01 := congrFun (congrFun (hs₁J_eq.symm.trans h0) 0) 1
    have he0 : eId.symm 0 = Sum.inl 0 := rfl
    have he1 : eId.symm 1 = Sum.inl 1 := rfl
    simp only [Matrix.skewProcrustesSol_def, Z, d, Matrix.one_mul, transpose_one, reindex_apply,
      submatrix_apply, he0, he1, eId, fromBlocks_apply₁₁, hadamard_apply,
      Matrix.skewProcrustesMultiplier_apply, Matrix.smul_apply, smul_eq_mul, skewPart_apply,
      Matrix.mul_apply, diagonal_apply, Fin.sum_univ_two, Matrix.zero_apply] at h01
    norm_num at h01
  have hs₁R_ne : s₁.2.1 ≠ 0 := by
    intro h0
    let Z₂ := psdProcrustesTarget Z s₁.1 T
    let Y : Matrix (Fin 2) (Fin 2) ℝ := init.2.2.1 - (1 / L) • psdProcrustesGrad T Z₂ init.2.2.1
    have hs₁R_eq : s₁.2.1 = (Matrix.isHermitian_symPart Y).posSemidefPart := by
      rw [show s₁.2.1 = psdProjGradStep T Z₂ L init.2.2.1 from rfl, psdProjGradStep_def,
        Matrix.posSemidefProj_def]
    have hvar :=
      (Matrix.isHermitian_symPart Y).re_frobenius_inner_sub_posSemidefPart_nonpos
        (PosSemidef.one (n := Fin 2) (R := ℝ))
    rw [← hs₁R_eq, h0, sub_zero, sub_zero, RCLike.re_to_real, frobenius_inner_real_eq_trace,
      Matrix.mul_one] at hvar
    have hskew : s₁.1ᵀ = -s₁.1 := (hstruct 1 le_rfl).1
    have hJ00 : s₁.1 0 0 = 0 := by
      have h := congrFun (congrFun hskew 0) 0
      simp only [transpose_apply, Matrix.neg_apply] at h
      linarith
    have hJ11 : s₁.1 1 1 = 0 := by
      have h := congrFun (congrFun hskew 1) 1
      simp only [transpose_apply, Matrix.neg_apply] at h
      linarith
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, symPart_apply, Y, init, Z₂,
      psdProcrustesTarget_def, psdProcrustesGrad_def, hL_eq, T, Z, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, transpose_apply, diagonal_apply,
      Matrix.of_apply, hJ00, hJ11] at hvar
    norm_num at hvar
  exact ⟨hL_eq, hq_eq, hL_pos, hq_mem, hsmooth, hstruct, hbeta, hdesc_sq, hdesc_norm,
    hs₁J_ne, hs₁R_ne⟩
end Witnesses

end Papers.arxiv_2204_13474
