module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Agterberg, Jeremias Sulam,
   "Entrywise Recovery Guarantees for Sparse PCA via Sparsistent Algorithms",
   arXiv:2202.04061v1 (v1), https://arxiv.org/abs/2202.04061. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04061.PreliminaryBounds

/-!
# Four-Block Covariance Error Decomposition and High-Probability Bounds on $K_1$--$K_4$

Block decomposition $(\hat\Sigma_{JJ} - \Sigma_{JJ})\tilde U_J = K_1 + K_2 + K_3 + K_4$ along the
support partition $J \sqcup J^c$ and finite-sample high-probability $(2 \to \infty)$ concentration
bounds for $K_1$ (Lemma 7, ), $K_2$ (Lemma 8, ), and $K_3, K_4$
(Lemma 9, ) for Joshua Agterberg and Jeremias Sulam, *Entrywise Recovery
Guarantees for Sparse PCA via Sparsistent Algorithms* (`arXiv:2202.04061v1`), formalized in Lean
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_04061.blockTermK1`--`Papers.arxiv_2202_04061.blockTermK4`: the four
  support/complement covariance-perturbation block matrices $K_1, K_2, K_3, K_4 \in
  \mathbb{R}^{J \times k}$.
* `Papers.arxiv_2202_04061.noiseSampleGram_sub_one_submatrix_compl_left`,
  `Papers.arxiv_2202_04061.noiseSampleGram_sub_one_submatrix_compl_right`,
  `Papers.arxiv_2202_04061.blockTermK2_eq_uncentered`,
  `Papers.arxiv_2202_04061.blockTermK3_eq_uncentered`: off-diagonal block identities
  $(n^{-1} Y^\top Y - I_p)_{J^c J} = n^{-1} Y_{J^c}^\top Y_J$ and
  $(n^{-1} Y^\top Y - I_p)_{J J^c} = n^{-1} Y_J^\top Y_{J^c}$.
* `Papers.arxiv_2202_04061.submatrix_sampleCov_sub_mul_tildeUJ_eq_sum_blocks`,
  `Papers.arxiv_2202_04061.sigmaSqrtOffDiag_transpose_mul_eq`: four-block decomposition of
  $(\hat\Sigma - \Sigma)_{JJ}\tilde U_J$ and orthogonal-complement factorization of
  $(\Sigma^{1/2})_{J J^c}^\top V$.
* `Papers.arxiv_2202_04061.blockBoundConstK1`--`Papers.arxiv_2202_04061.blockBoundConstK3`,
  `Papers.arxiv_2202_04061.lem_K1`--`Papers.arxiv_2202_04061.lem_K3`: polynomial prefactors in
  $K$ and high-probability $(2 \to \infty)$ bounds on $K_1, K_2, K_3, K_4$ at rate
  $\mathcal{E}_5 \lambda_k(\Sigma)$ with failure probability at most $4 p^{-4}$.

## Source correspondence

* `main.tex`, equation `\eqref{blocks}` (lines 850--909), Lemma 7
  (, lines 912--919, 1832--1903), Lemma 8 (, lines 921--929,
  1962--2026), and Lemma 9 (, lines 934--944, 2125--2213).

## Formalization Notes

* None in this module.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder NNReal

namespace Papers.arxiv_2202_04061

/-! ### 1. Block-Term Definitions and Four-Block Decomposition of $J_1$ -/

section BlockDefinitions

variable {Ω : Type*}

/-- Principal-block centered noise Gram identity
$(n^{-1} Y(\omega)^\top Y(\omega) - I_p)_{I, I} = (n^{-1} Y(\omega)^\top Y(\omega))_{I, I} - I_I$
for any coordinate subset $I \subseteq \mathrm{Fin}\,p$. -/
theorem noiseSampleGram_sub_one_submatrix_diag {n p : ℕ}
    (Y : Fin n → Fin p → Ω → ℝ) (I : Finset (Fin p)) (ω : Ω) :
    (noiseSampleGram Y ω - 1).submatrix (Subtype.val : I → Fin p) (Subtype.val : I → Fin p) =
      (noiseSampleGram Y ω).submatrix (Subtype.val : I → Fin p) (Subtype.val : I → Fin p) - 1 := by
  ext i₁ i₂; by_cases h : i₁ = i₂
  · subst h; simp
  · simp [h, Matrix.one_apply_ne (fun heq : i₁.1 = i₂.1 ↦ h (Subtype.ext heq))]

/-- Off-diagonal $(J^c, J)$-block identity $(n^{-1} Y(\omega)^\top Y(\omega) - I_p)_{J^c, J} =
(n^{-1} Y(\omega)^\top Y(\omega))_{J^c, J}$. -/
theorem noiseSampleGram_sub_one_submatrix_compl_left {n p : ℕ}
    (Y : Fin n → Fin p → Ω → ℝ) (J : Finset (Fin p)) (ω : Ω) :
    (noiseSampleGram Y ω - 1).submatrix
        (Subtype.val : (Jᶜ : Finset (Fin p)) → Fin p) (Subtype.val : J → Fin p) =
      (noiseSampleGram Y ω).submatrix
        (Subtype.val : (Jᶜ : Finset (Fin p)) → Fin p) (Subtype.val : J → Fin p) := by
  ext c i; simp [Matrix.one_apply_ne (fun h : c.1 = i.1 ↦ Finset.mem_compl.mp c.2 (h ▸ i.2))]

/-- Off-diagonal $(J, J^c)$-block identity $(n^{-1} Y(\omega)^\top Y(\omega) - I_p)_{J, J^c} =
(n^{-1} Y(\omega)^\top Y(\omega))_{J, J^c}$. -/
theorem noiseSampleGram_sub_one_submatrix_compl_right {n p : ℕ}
    (Y : Fin n → Fin p → Ω → ℝ) (J : Finset (Fin p)) (ω : Ω) :
    (noiseSampleGram Y ω - 1).submatrix
        (Subtype.val : J → Fin p) (Subtype.val : (Jᶜ : Finset (Fin p)) → Fin p) =
      (noiseSampleGram Y ω).submatrix
        (Subtype.val : J → Fin p) (Subtype.val : (Jᶜ : Finset (Fin p)) → Fin p) := by
  ext i c; simp [Matrix.one_apply_ne (fun h : i.1 = c.1 ↦ Finset.mem_compl.mp c.2 (h ▸ i.2))]

/-- First block term $K_1(\omega) = (\Sigma^{1/2})_{JJ} (n^{-1} Y_J(\omega)^\top Y_J(\omega) - I_J)
(\Sigma^{1/2})_{JJ} \tilde U_J(\omega) \in \mathbb{R}^{J \times k}$. -/
noncomputable def blockTermK1 {n p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (Y : Fin n → Fin p → Ω → ℝ) (J : Finset (Fin p)) (k : ℕ) (ω : Ω) : Matrix J (Fin k) ℝ :=
  (CFC.sqrt S).submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p) *
    (noiseSampleGram Y ω - 1).submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p) *
    (CFC.sqrt S).submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p) * tildeUJ S Y J k ω

/-- Definitional expansion of `blockTermK1`. -/
theorem blockTermK1_def {n p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (Y : Fin n → Fin p → Ω → ℝ) (J : Finset (Fin p)) (k : ℕ) (ω : Ω) :
    blockTermK1 S Y J k ω =
      (CFC.sqrt S).submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p) *
        (noiseSampleGram Y ω - 1).submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p) *
        (CFC.sqrt S).submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p) *
        tildeUJ S Y J k ω := by rfl

/-- Second block term $K_2(\omega) = (\Sigma^{1/2})_{J J^c}
(n^{-1} Y_{J^c}(\omega)^\top Y_J(\omega)) (\Sigma^{1/2})_{JJ} \tilde U_J(\omega) \in
\mathbb{R}^{J \times k}$. -/
noncomputable def blockTermK2 {n p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (Y : Fin n → Fin p → Ω → ℝ) (J : Finset (Fin p)) (k : ℕ) (ω : Ω) : Matrix J (Fin k) ℝ :=
  sigmaSqrtOffDiag S J *
    (noiseSampleGram Y ω - 1).submatrix Subtype.val (Subtype.val : J → Fin p) *
    (CFC.sqrt S).submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p) * tildeUJ S Y J k ω

/-- Definitional expansion of `blockTermK2`. -/
theorem blockTermK2_def {n p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (Y : Fin n → Fin p → Ω → ℝ) (J : Finset (Fin p)) (k : ℕ) (ω : Ω) :
    blockTermK2 S Y J k ω =
      sigmaSqrtOffDiag S J *
        (noiseSampleGram Y ω - 1).submatrix Subtype.val (Subtype.val : J → Fin p) *
        (CFC.sqrt S).submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p) *
        tildeUJ S Y J k ω := by rfl

/-- `blockTermK2` written directly with the uncentered off-diagonal block
$(n^{-1} Y(\omega)^\top Y(\omega))_{J^c, J}$. -/
theorem blockTermK2_eq_uncentered {n p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (Y : Fin n → Fin p → Ω → ℝ) (J : Finset (Fin p)) (k : ℕ) (ω : Ω) :
    blockTermK2 S Y J k ω =
      sigmaSqrtOffDiag S J *
        (noiseSampleGram Y ω).submatrix Subtype.val (Subtype.val : J → Fin p) *
        (CFC.sqrt S).submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p) *
        tildeUJ S Y J k ω := by
  rw [blockTermK2_def, noiseSampleGram_sub_one_submatrix_compl_left]

/-- Third block term $K_3(\omega) = (\Sigma^{1/2})_{JJ} (n^{-1} Y_J(\omega)^\top Y_{J^c}(\omega))
(\Sigma^{1/2})_{J J^c}^\top \tilde U_J(\omega) \in \mathbb{R}^{J \times k}$. -/
noncomputable def blockTermK3 {n p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (Y : Fin n → Fin p → Ω → ℝ) (J : Finset (Fin p)) (k : ℕ) (ω : Ω) : Matrix J (Fin k) ℝ :=
  (CFC.sqrt S).submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p) *
    (noiseSampleGram Y ω - 1).submatrix (Subtype.val : J → Fin p) Subtype.val *
    (sigmaSqrtOffDiag S J)ᵀ * tildeUJ S Y J k ω

/-- Definitional expansion of `blockTermK3`. -/
theorem blockTermK3_def {n p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (Y : Fin n → Fin p → Ω → ℝ) (J : Finset (Fin p)) (k : ℕ) (ω : Ω) :
    blockTermK3 S Y J k ω =
      (CFC.sqrt S).submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p) *
        (noiseSampleGram Y ω - 1).submatrix (Subtype.val : J → Fin p) Subtype.val *
        (sigmaSqrtOffDiag S J)ᵀ * tildeUJ S Y J k ω := by rfl

/-- `blockTermK3` written directly with the uncentered off-diagonal block
$(n^{-1} Y(\omega)^\top Y(\omega))_{J, J^c}$. -/
theorem blockTermK3_eq_uncentered {n p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (Y : Fin n → Fin p → Ω → ℝ) (J : Finset (Fin p)) (k : ℕ) (ω : Ω) :
    blockTermK3 S Y J k ω =
      (CFC.sqrt S).submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p) *
        (noiseSampleGram Y ω).submatrix (Subtype.val : J → Fin p) Subtype.val *
        (sigmaSqrtOffDiag S J)ᵀ * tildeUJ S Y J k ω := by
  rw [blockTermK3_def, noiseSampleGram_sub_one_submatrix_compl_right]

/-- Fourth block term $K_4(\omega) = (\Sigma^{1/2})_{J J^c}
(n^{-1} Y_{J^c}(\omega)^\top Y_{J^c}(\omega) - I_{J^c}) (\Sigma^{1/2})_{J J^c}^\top
\tilde U_J(\omega) \in \mathbb{R}^{J \times k}$. -/
noncomputable def blockTermK4 {n p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (Y : Fin n → Fin p → Ω → ℝ) (J : Finset (Fin p)) (k : ℕ) (ω : Ω) : Matrix J (Fin k) ℝ :=
  sigmaSqrtOffDiag S J * (noiseSampleGram Y ω - 1).submatrix Subtype.val Subtype.val *
    (sigmaSqrtOffDiag S J)ᵀ * tildeUJ S Y J k ω

/-- Definitional expansion of `blockTermK4`. -/
theorem blockTermK4_def {n p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (Y : Fin n → Fin p → Ω → ℝ) (J : Finset (Fin p)) (k : ℕ) (ω : Ω) :
    blockTermK4 S Y J k ω =
      sigmaSqrtOffDiag S J * (noiseSampleGram Y ω - 1).submatrix Subtype.val Subtype.val *
        (sigmaSqrtOffDiag S J)ᵀ * tildeUJ S Y J k ω := by rfl

/-- Exact four-block decomposition of $J_1(\omega) = (\hat\Sigma(\omega) - \Sigma)_{JJ}
\tilde U_J(\omega)$ into $K_1(\omega) + K_2(\omega) + K_3(\omega) + K_4(\omega)$ for any
positive-semidefinite covariance matrix $\Sigma$. -/
theorem submatrix_sampleCov_sub_mul_tildeUJ_eq_sum_blocks {n p : ℕ}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (Y : Fin n → Fin p → Ω → ℝ)
    (J : Finset (Fin p)) (k : ℕ) (ω : Ω) :
    (sampleCov S Y ω - S).submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p) *
        tildeUJ S Y J k ω =
      blockTermK1 S Y J k ω + blockTermK2 S Y J k ω +
        blockTermK3 S Y J k ω + blockTermK4 S Y J k ω := by
  rw [sampleCov_sub_eq_sqrt_mul_noiseSampleGram_sub_one hS Y ω,
    sqrt_mul_mul_sqrt_submatrix_blocks S (noiseSampleGram Y ω - 1) J]
  simp only [blockTermK1_def, blockTermK2_def, blockTermK3_def, blockTermK4_def, Matrix.add_mul]

/-- Orthogonal-complement factorization $(\Sigma^{1/2})_{J J^c}^\top V =
((\Sigma^{1/2})_{J J^c}^\top U_\perp) (U_\perp^\top V)$ whenever $U$ is a $J$-sparse leading
eigenframe and $U_J U_J^\top + U_\perp U_\perp^\top = I_J$. -/
theorem sigmaSqrtOffDiag_transpose_mul_eq {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    {J : Finset (Fin p)} {k : ℕ} {U : Matrix (Fin p) (Fin k) ℝ}
    (hU : IsSparseLeadingEigenframe S J k U) {r m : Type*} [Fintype r]
    {Uperp : Matrix J r ℝ}
    (hsum : restrictRows J U * (restrictRows J U)ᵀ + Uperp * Uperpᵀ = 1) (V : Matrix J m ℝ) :
    (sigmaSqrtOffDiag S J)ᵀ * V = ((sigmaSqrtOffDiag S J)ᵀ * Uperp) * (Uperpᵀ * V) := by
  classical
  have htr : (sigmaSqrtOffDiag S J)ᵀ = (sigmaSqrtOffDiag S J)ᵀ * Uperp * Uperpᵀ := by
    calc (sigmaSqrtOffDiag S J)ᵀ
        = (Uperp * Uperpᵀ * sigmaSqrtOffDiag S J)ᵀ :=
          congrArg Matrix.transpose (prop_sigma_props_leftSingularSubspace hU hsum).1.symm
      _ = (sigmaSqrtOffDiag S J)ᵀ * Uperp * Uperpᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  nth_rw 1 [htr]; simp only [Matrix.mul_assoc]

/-- Exact algebraic relation $\mathcal{E}_5 \lambda_k(\Sigma) =
\frac{\lambda_1(\Sigma)^2}{\lambda_k(\Sigma) - \lambda_{k+1}(\Sigma)} \frac{|J| \log p}{n} +
\lambda_1(\Sigma) \sqrt{\frac{k \log p}{n}}$ whenever $\lambda_k(\Sigma) \ne 0$. -/
theorem errTerm5_mul_eigenval_eq {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (J : Finset (Fin p)) (n k : ℕ) (hlam : eigenval S (k - 1) ≠ 0) :
    errTerm5 S J n k * eigenval S (k - 1) =
      eigenval S 0 ^ 2 / (eigenval S (k - 1) - eigenval S k) *
          ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) +
        eigenval S 0 * Real.sqrt ((k : ℝ) * Real.log (p : ℝ) / (n : ℝ)) := by
  rw [errTerm5_def, reducedCondNum_def, add_mul]
  congr 1
  · rw [show (eigenval S 0 / eigenval S (k - 1) * eigenval S 0 /
        (eigenval S (k - 1) - eigenval S k)) * ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) *
        eigenval S (k - 1) = ((eigenval S 0 / eigenval S (k - 1) * eigenval S (k - 1)) *
        eigenval S 0) / (eigenval S (k - 1) - eigenval S k) *
        ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) by ring, div_mul_cancel₀ _ hlam, sq]
  · rw [show eigenval S 0 / eigenval S (k - 1) *
        Real.sqrt ((k : ℝ) * Real.log (p : ℝ) / (n : ℝ)) * eigenval S (k - 1) =
      (eigenval S 0 / eigenval S (k - 1) * eigenval S (k - 1)) *
        Real.sqrt ((k : ℝ) * Real.log (p : ℝ) / (n : ℝ)) by ring, div_mul_cancel₀ _ hlam]

end BlockDefinitions

/-! ### 2. Constant Prefactors and Coordinate-Block Concentration Helpers -/

section BlockConcentrationHelpers

/-- Explicit polynomial prefactor
$72\,\mathrm{bilinConcConst}\,K^2 C_K + 3\,\mathrm{bilinConcConst}\,K^2$ in $K$ for $K_1$. -/
def blockBoundConstK1 (K : ℝ) : ℝ :=
  72 * bilinConcConst * K ^ 2 * specConcConst K + 3 * bilinConcConst * K ^ 2

/-- Definitional expansion of `blockBoundConstK1`. -/
theorem blockBoundConstK1_def (K : ℝ) :
    blockBoundConstK1 K =
      72 * bilinConcConst * K ^ 2 * specConcConst K + 3 * bilinConcConst * K ^ 2 := by rfl

/-- Nonnegativity of `blockBoundConstK1 K` for every real $K$. -/
theorem blockBoundConstK1_nonneg (K : ℝ) : 0 ≤ blockBoundConstK1 K := by
  rw [blockBoundConstK1_def, bilinConcConst_def, specConcConst_def]; positivity

/-- Strict positivity of `blockBoundConstK1 K` whenever $0 < K$. -/
theorem blockBoundConstK1_pos {K : ℝ} (hK : 0 < K) : 0 < blockBoundConstK1 K := by
  rw [blockBoundConstK1_def, bilinConcConst_def]; have := specConcConst_pos hK; positivity

/-- Explicit polynomial prefactor
$72\,\mathrm{bilinConcConst}\,K^2 C_K + 3\,\mathrm{bilinConcConst}\,K^2$ in $K$ for $K_2$. -/
def blockBoundConstK2 (K : ℝ) : ℝ :=
  72 * bilinConcConst * K ^ 2 * specConcConst K + 3 * bilinConcConst * K ^ 2

/-- Definitional expansion of `blockBoundConstK2`. -/
theorem blockBoundConstK2_def (K : ℝ) :
    blockBoundConstK2 K =
      72 * bilinConcConst * K ^ 2 * specConcConst K + 3 * bilinConcConst * K ^ 2 := by rfl

/-- Nonnegativity of `blockBoundConstK2 K` for every real $K$. -/
theorem blockBoundConstK2_nonneg (K : ℝ) : 0 ≤ blockBoundConstK2 K := by
  rw [blockBoundConstK2_def, bilinConcConst_def, specConcConst_def]; positivity

/-- Strict positivity of `blockBoundConstK2 K` whenever $0 < K$. -/
theorem blockBoundConstK2_pos {K : ℝ} (hK : 0 < K) : 0 < blockBoundConstK2 K := by
  rw [blockBoundConstK2_def, bilinConcConst_def]; have := specConcConst_pos hK; positivity

/-- Explicit polynomial prefactor $72\,\mathrm{bilinConcConst}\,K^2 C_K$ in $K$ for $K_3, K_4$. -/
def blockBoundConstK3 (K : ℝ) : ℝ := 72 * bilinConcConst * K ^ 2 * specConcConst K

/-- Definitional expansion of `blockBoundConstK3`. -/
theorem blockBoundConstK3_def (K : ℝ) :
    blockBoundConstK3 K = 72 * bilinConcConst * K ^ 2 * specConcConst K := by rfl

/-- Nonnegativity of `blockBoundConstK3 K` for every real $K$. -/
theorem blockBoundConstK3_nonneg (K : ℝ) : 0 ≤ blockBoundConstK3 K := by
  rw [blockBoundConstK3_def, bilinConcConst_def, specConcConst_def]; positivity

/-- Strict positivity of `blockBoundConstK3 K` whenever $0 < K$. -/
theorem blockBoundConstK3_pos {K : ℝ} (hK : 0 < K) : 0 < blockBoundConstK3 K := by
  rw [blockBoundConstK3_def, bilinConcConst_def]; have := specConcConst_pos hK; positivity

private def coordProj {p : ℕ} (I : Finset (Fin p)) : Matrix I (Fin p) ℝ :=
  Matrix.of fun i u ↦ if i.1 = u then 1 else 0

private lemma coordProj_transpose_isOrthonormalCols {p : ℕ} (I : Finset (Fin p)) :
    (coordProj I)ᵀ.IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext i₁ i₂
  simp only [coordProj, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i₁.1 (fun u _ hu ↦ by simp [Ne.symm hu])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  by_cases h : i₁ = i₂
  · subst h; simp
  · simp [h, Ne.symm (fun heq : i₁.1 = i₂.1 ↦ h (Subtype.ext heq))]

private lemma submatrix_eq_coordProj_mul_transpose {p : ℕ} (I₁ I₂ : Finset (Fin p))
    (M : Matrix (Fin p) (Fin p) ℝ) :
    M.submatrix (Subtype.val : I₁ → Fin p) (Subtype.val : I₂ → Fin p) =
      coordProj I₁ * M * (coordProj I₂)ᵀ := by
  ext i₁ i₂
  simp only [coordProj, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply]
  rw [Finset.sum_eq_single i₂.1 (fun v _ hv ↦ by simp [Ne.symm hv])
      (fun h ↦ absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single i₁.1 (fun u _ hu ↦ by simp [Ne.symm hu])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

private lemma cfc_sqrt_submatrix_spectralNorm_le {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (J : Finset (Fin p)) :
    Matrix.spectralNorm
        ((CFC.sqrt S).submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p)) ≤
      Real.sqrt (eigenval S 0) := by
  let R := CFC.sqrt S
  have hR_tr : Rᵀ = R := by
    simpa only [R, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
  have hR_norm : Matrix.spectralNorm R = Real.sqrt (eigenval S 0) := by
    have hsq : Matrix.spectralNorm R ^ 2 = eigenval S 0 := by
      rw [← Matrix.spectralNorm_transpose_mul_self R, hR_tr,
        CFC.sqrt_mul_sqrt_self S hS.nonneg, eigenval_zero_eq_spectralNorm_of_posSemidef hS]
    rw [← hsq, Real.sqrt_sq (Matrix.spectralNorm_nonneg R)]
  have hPJ : (coordProj J)ᵀ.IsOrthonormalCols := coordProj_transpose_isOrthonormalCols J
  have hPJ_le : Matrix.spectralNorm (coordProj J) ≤ 1 := by
    simpa only [Matrix.spectralNorm_transpose] using hPJ.spectralNorm_le_one
  have h1 : Matrix.spectralNorm (coordProj J * R) ≤ Real.sqrt (eigenval S 0) :=
    (Matrix.spectralNorm_mul_le _ _).trans
      ((mul_le_mul_of_nonneg_right hPJ_le (Matrix.spectralNorm_nonneg R)).trans_eq
        (by rw [one_mul, hR_norm]))
  rw [submatrix_eq_coordProj_mul_transpose J J R]
  exact (Matrix.spectralNorm_mul_le _ _).trans
    ((mul_le_mul h1 hPJ.spectralNorm_le_one (Matrix.spectralNorm_nonneg _)
      (Real.sqrt_nonneg _)).trans_eq (mul_one _))

private lemma two_mul_card_mul_exp_neg_seven_log_le {p : ℕ} (hp : 2 ≤ p) {a b : ℕ}
    (ha : a ≤ p) (hb : b ≤ p) :
    2 * (a : ℝ) * (b : ℝ) * Real.exp (-(7 * Real.log (p : ℝ))) ≤ ((p : ℝ) ^ 4)⁻¹ := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast lt_of_lt_of_le zero_lt_two hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have ha_le : (a : ℝ) ≤ p := by exact_mod_cast ha
  have hb_le : (b : ℝ) ≤ p := by exact_mod_cast hb
  have hexp : Real.exp (-(7 * Real.log (p : ℝ))) = ((p : ℝ) ^ 7)⁻¹ := by
    rw [Real.exp_neg, show (7 : ℝ) * Real.log (p : ℝ) = ((7 : ℕ) : ℝ) * Real.log (p : ℝ) by
      norm_num, Real.exp_nat_mul, Real.exp_log hp_pos]
  have hprod : 2 * (a : ℝ) * (b : ℝ) ≤ (p : ℝ) ^ 3 :=
    (mul_le_mul (mul_le_mul hp2 ha_le (Nat.cast_nonneg a) hp_pos.le) hb_le
      (Nat.cast_nonneg b) (mul_nonneg hp_pos.le hp_pos.le)).trans_eq (by ring)
  rw [hexp]
  exact (mul_le_mul_of_nonneg_right hprod (by positivity)).trans_eq (by field_simp [hp_pos.ne'])

private lemma submatrix_bilin_maxRowEuclideanNorm_concentration {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n p : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p)
    (hlogn : 4 * Real.log (p : ℝ) ≤ (n : ℝ)) {K : ℝ} {Y : Fin n → Fin p → Ω → ℝ}
    (hY : IsSubgaussianNoiseMatrix P K Y) {I₁ I₂ : Finset (Fin p)}
    {r₁ r₂ : Type*} [Fintype r₁] [Fintype r₂] [DecidableEq r₂]
    (hr₁ : Fintype.card r₁ ≤ p) (hr₂ : Fintype.card r₂ ≤ p)
    (P_mat : Matrix r₁ I₁ ℝ) (Q_mat : Matrix I₂ r₂ ℝ) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hP_norm : Matrix.spectralNorm P_mat ≤ α) (hQ_norm : Matrix.spectralNorm Q_mat ≤ β) :
    ∃ bad : Set Ω, MeasurableSet bad ∧ P.real bad ≤ ((p : ℝ) ^ 4)⁻¹ ∧
      ∀ ω ∉ bad,
        (P_mat * (noiseSampleGram Y ω - 1).submatrix Subtype.val Subtype.val *
            Q_mat).maxRowEuclideanNorm ≤
          3 * bilinConcConst * K ^ 2 * α * β *
            Real.sqrt ((Fintype.card r₂ : ℝ) * Real.log (p : ℝ) / (n : ℝ)) := by
  let A : Matrix r₁ (Fin p) ℝ := P_mat * coordProj I₁
  let B : Matrix (Fin p) r₂ ℝ := (coordProj I₂)ᵀ * Q_mat
  let L : ℝ := 7 * Real.log (p : ℝ)
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := by linarith [half_le_log_of_two_le hp]
  have hI₁_orth : (coordProj I₁)ᵀ.IsOrthonormalCols := coordProj_transpose_isOrthonormalCols I₁
  have hI₂_orth : (coordProj I₂)ᵀ.IsOrthonormalCols := coordProj_transpose_isOrthonormalCols I₂
  have hA_spec : Matrix.spectralNorm A ≤ α := by
    have hI₁_le : Matrix.spectralNorm (coordProj I₁) ≤ 1 := by
      simpa only [Matrix.spectralNorm_transpose] using hI₁_orth.spectralNorm_le_one
    exact (Matrix.spectralNorm_mul_le _ _).trans
      ((mul_le_mul hP_norm hI₁_le (Matrix.spectralNorm_nonneg _) hα).trans_eq (mul_one α))
  have hB_spec : Matrix.spectralNorm B ≤ β :=
    (Matrix.spectralNorm_mul_le _ _).trans
      ((mul_le_mul hI₂_orth.spectralNorm_le_one hQ_norm
        (Matrix.spectralNorm_nonneg _) zero_le_one).trans_eq (one_mul β))
  have hA_rows : ∀ i : r₁, ∑ u : Fin p, (A i u) ^ 2 ≤ α ^ 2 := fun i ↦ by
    rw [← A.rowL2Norm_sq i]
    exact pow_le_pow_left₀ (A.rowL2Norm_nonneg i)
      ((A.rowL2Norm_le_maxRowEuclideanNorm i).trans
        ((maxRowEuclideanNorm_le_spectralNorm A).trans hA_spec)) 2
  have hB_cols : ∀ j : r₂, ∑ v : Fin p, (B v j) ^ 2 ≤ β ^ 2 := fun j ↦ by
    rw [show (∑ v : Fin p, (B v j) ^ 2) = (Bᵀ.rowL2Norm j) ^ 2 from (Bᵀ.rowL2Norm_sq j).symm]
    have hBt_spec : Matrix.spectralNorm Bᵀ ≤ β := by rwa [Matrix.spectralNorm_transpose]
    exact pow_le_pow_left₀ (Bᵀ.rowL2Norm_nonneg j)
      ((Bᵀ.rowL2Norm_le_maxRowEuclideanNorm j).trans
        ((maxRowEuclideanNorm_le_spectralNorm Bᵀ).trans hBt_spec)) 2
  have hL_nn : 0 ≤ L := mul_nonneg (by norm_num) hlogp_nn
  have hLn_le : L ≤ 4 * (n : ℝ) := by change 7 * Real.log (p : ℝ) ≤ 4 * (n : ℝ); linarith
  have hconc := bilin_noiseSampleGram_concentration hn hY A B hα hβ hA_rows hB_cols hL_nn hLn_le
  let bad : Set Ω := {ω | ∃ i j,
    bilinConcConst * K ^ 2 * α * β * Real.sqrt (L / (n : ℝ)) <
      |(A * (noiseSampleGram Y ω - 1) * B : Matrix r₁ r₂ ℝ) i j|}
  refine ⟨bad, hconc.1, hconc.2.trans (two_mul_card_mul_exp_neg_seven_log_le hp hr₁ hr₂),
    fun ω hω ↦ ?_⟩
  have hmat_eq : P_mat * (noiseSampleGram Y ω - 1).submatrix Subtype.val Subtype.val * Q_mat =
      A * (noiseSampleGram Y ω - 1) * B := by
    rw [submatrix_eq_coordProj_mul_transpose I₁ I₂ (noiseSampleGram Y ω - 1)]
    simp only [A, B, Matrix.mul_assoc]
  rw [hmat_eq]
  have hsqrt7_le : Real.sqrt (L / (n : ℝ)) ≤ 3 * Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) := by
    calc Real.sqrt (L / (n : ℝ))
        ≤ Real.sqrt (9 * (Real.log (p : ℝ) / (n : ℝ))) := Real.sqrt_le_sqrt (by
          change 7 * Real.log (p : ℝ) / (n : ℝ) ≤ 9 * (Real.log (p : ℝ) / (n : ℝ))
          rw [mul_div_assoc']; gcongr; norm_num)
      _ = 3 * Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) := by
          rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  have hthr_nn : 0 ≤ 3 * bilinConcConst * K ^ 2 * α * β *
      Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) := by rw [bilinConcConst_def]; positivity
  have hmax_le : maxEntryNorm (A * (noiseSampleGram Y ω - 1) * B) ≤
      3 * bilinConcConst * K ^ 2 * α * β * Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) :=
    (maxEntryNorm_le_iff _ hthr_nn).mpr fun i j ↦ by
      have hnot : ¬ bilinConcConst * K ^ 2 * α * β * Real.sqrt (L / (n : ℝ)) <
          |(A * (noiseSampleGram Y ω - 1) * B : Matrix r₁ r₂ ℝ) i j| := fun h ↦ hω ⟨i, j, h⟩
      exact (not_lt.mp hnot).trans <|
        (mul_le_mul_of_nonneg_left hsqrt7_le (by rw [bilinConcConst_def]; positivity)).trans_eq
          (by ring)
  calc (A * (noiseSampleGram Y ω - 1) * B).maxRowEuclideanNorm
      ≤ Real.sqrt (Fintype.card r₂) * maxEntryNorm (A * (noiseSampleGram Y ω - 1) * B) :=
        maxRowEuclideanNorm_le_sqrt_card_mul_maxEntryNorm _
    _ ≤ Real.sqrt (Fintype.card r₂) *
          (3 * bilinConcConst * K ^ 2 * α * β * Real.sqrt (Real.log (p : ℝ) / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hmax_le (Real.sqrt_nonneg _)
    _ = 3 * bilinConcConst * K ^ 2 * α * β *
          Real.sqrt ((Fintype.card r₂ : ℝ) * Real.log (p : ℝ) / (n : ℝ)) := by
        rw [← mul_div_assoc', Real.sqrt_mul (Nat.cast_nonneg _)]; ring

private lemma maxRowEuclideanNorm_add_le {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    (A + B).maxRowEuclideanNorm ≤ A.maxRowEuclideanNorm + B.maxRowEuclideanNorm :=
  ((A + B).maxRowEuclideanNorm_le_iff_rowL2Norm
    (add_nonneg A.maxRowEuclideanNorm_nonneg B.maxRowEuclideanNorm_nonneg)).mpr fun i ↦
    (Matrix.rowL2Norm_add_le A B i).trans
      (add_le_add (A.rowL2Norm_le_maxRowEuclideanNorm i) (B.rowL2Norm_le_maxRowEuclideanNorm i))

private lemma spectralNorm_compl_transpose_mul_tildeUJ_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n p k : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} {J : Finset (Fin p)}
    {U : Matrix (Fin p) (Fin k) ℝ} {Y : Fin n → Fin p → Ω → ℝ} {K ε : ℝ}
    (hdim : AssumptionDimensions n p k J.card)
    (hrand : AssumptionRandomness P K S J k U Y)
    (heig : AssumptionEigenvalues S k (spectralConcRadius K S J n) ε)
    {r : Type*} [Fintype r] [DecidableEq r] {Uperp : Matrix J r ℝ}
    (hUp_orth : Uperp.IsOrthonormalCols)
    (hsum : restrictRows J U * (restrictRows J U)ᵀ + Uperp * Uperpᵀ = 1)
    {ω : Ω} (hω : ω ∉ spectralBadEvent K S Y J) :
    Matrix.spectralNorm (Uperpᵀ * tildeUJ S Y J k ω) ≤
      24 * specConcConst K * eigenval S 0 / (eigenval S (k - 1) - eigenval S k) *
        Real.sqrt ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) := by
  have hks : k ≤ Fintype.card J := by rw [Fintype.card_coe]; exact hdim.2.2.2.1
  have hhatJJ_herm : ((sampleCov S Y ω).submatrix
      (Subtype.val : J → Fin p) (Subtype.val : J → Fin p)).IsHermitian :=
    (sampleCov_isHermitian S Y ω).submatrix Subtype.val
  have hUtilde_orth : (tildeUJ S Y J k ω).IsOrthonormalCols := by
    rw [tildeUJ_def]; exact (isLeadingEigenframe_leadingEigenframe hhatJJ_herm hks).2.1
  have hUJ_orth : (restrictRows J U).IsOrthonormalCols := restrictRows_isOrthonormalCols hrand.1
  rw [← sinThetaNorm_eq_spectralNorm_compl_transpose_mul hUp_orth hsum,
    ← spectralNorm_proj_sub_eq_sinThetaNorm hUtilde_orth hUJ_orth, Matrix.spectralNorm_sub_rev]
  exact (lem_dk_sqrt_mul hdim hrand heig).2.2 ω hω

private lemma mul_compl_product_bound {J : Type*} [Fintype J] {n p k s : ℕ}
    {S : Matrix (Fin p) (Fin p) ℝ} {K : ℝ} {r : Type*} [Fintype r]
    (M_mat : Matrix J r ℝ) (W_mat : Matrix r (Fin k) ℝ)
    (hn : 1 ≤ n) (hp : 2 ≤ p) (hrs : Fintype.card r ≤ s)
    (hM : M_mat.maxRowEuclideanNorm ≤
      3 * bilinConcConst * K ^ 2 * Real.sqrt (eigenval S 0) * Real.sqrt (eigenval S 0) *
        Real.sqrt ((Fintype.card r : ℝ) * Real.log (p : ℝ) / (n : ℝ)))
    (hW : Matrix.spectralNorm W_mat ≤
      24 * specConcConst K * eigenval S 0 / (eigenval S (k - 1) - eigenval S k) *
        Real.sqrt ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ)))
    (hS0_nn : 0 ≤ eigenval S 0) :
    (M_mat * W_mat).maxRowEuclideanNorm ≤
      72 * bilinConcConst * K ^ 2 * specConcConst K *
        (eigenval S 0 ^ 2 / (eigenval S (k - 1) - eigenval S k) *
          ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ))) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := by linarith [half_le_log_of_two_le hp]
  have hslog_nn : 0 ≤ (s : ℝ) * Real.log (p : ℝ) / (n : ℝ) := by positivity
  have hsub_le : (Fintype.card r : ℝ) * Real.log (p : ℝ) / (n : ℝ) ≤
      (s : ℝ) * Real.log (p : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hrs) hlogp_nn) hn_pos.le
  have hM' : M_mat.maxRowEuclideanNorm ≤
      3 * bilinConcConst * K ^ 2 * eigenval S 0 *
        Real.sqrt ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ)) := by
    have hαα : Real.sqrt (eigenval S 0) * Real.sqrt (eigenval S 0) = eigenval S 0 := by
      rw [← sq, Real.sq_sqrt hS0_nn]
    refine hM.trans ?_; rw [mul_assoc (3 * bilinConcConst * K ^ 2), hαα]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsub_le)
      (by rw [bilinConcConst_def]; positivity)
  refine (maxRowEuclideanNorm_mul_le _ _).trans <|
    (mul_le_mul hM' hW (Matrix.spectralNorm_nonneg _)
      (by rw [bilinConcConst_def]; positivity)).trans_eq ?_
  calc (3 * bilinConcConst * K ^ 2 * eigenval S 0 *
          Real.sqrt ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ))) *
        (24 * specConcConst K * eigenval S 0 / (eigenval S (k - 1) - eigenval S k) *
          Real.sqrt ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ)))
      = 72 * bilinConcConst * K ^ 2 * specConcConst K *
          (eigenval S 0 ^ 2 / (eigenval S (k - 1) - eigenval S k) *
            (Real.sqrt ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ)) ^ 2)) := by ring
    _ = 72 * bilinConcConst * K ^ 2 * specConcConst K *
          (eigenval S 0 ^ 2 / (eigenval S (k - 1) - eigenval S k) *
            ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ))) := by rw [Real.sq_sqrt hslog_nn]

private lemma block_split_two_term_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n p k : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} {J : Finset (Fin p)}
    {U : Matrix (Fin p) (Fin k) ℝ} {Y : Fin n → Fin p → Ω → ℝ} {K ε : ℝ}
    (hdim : AssumptionDimensions n p k J.card)
    (hrand : AssumptionRandomness P K S J k U Y)
    (heig : AssumptionEigenvalues S k (spectralConcRadius K S J n) ε)
    {I₁ : Finset (Fin p)} (P_mat : Matrix J I₁ ℝ)
    (hP_norm : Matrix.spectralNorm P_mat ≤ Real.sqrt (eigenval S 0)) :
    ∃ bad : Set Ω, MeasurableSet bad ∧ P.real bad ≤ 4 * ((p : ℝ) ^ 4)⁻¹ ∧
      ∀ ω ∉ bad,
        let S_sqrt_JJ : Matrix J J ℝ := (CFC.sqrt S).submatrix Subtype.val Subtype.val
        let D_blk : Matrix I₁ J ℝ := (noiseSampleGram Y ω - 1).submatrix Subtype.val Subtype.val
        (P_mat * D_blk * S_sqrt_JJ * tildeUJ S Y J k ω).maxRowEuclideanNorm ≤
          (72 * bilinConcConst * K ^ 2 * specConcConst K + 3 * bilinConcConst * K ^ 2) *
            (eigenval S 0 ^ 2 / (eigenval S (k - 1) - eigenval S k) *
                ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) +
              eigenval S 0 * Real.sqrt ((k : ℝ) * Real.log (p : ℝ) / (n : ℝ))) ∧
        (P_mat * D_blk * S_sqrt_JJ * tildeUJ S Y J k ω).maxRowEuclideanNorm ≤
          (72 * bilinConcConst * K ^ 2 * specConcConst K + 3 * bilinConcConst * K ^ 2) *
            errTerm5 S J n k * eigenval S (k - 1) := by
  have : IsProbabilityMeasure P := hrand.2.isProbabilityMeasure
  have ⟨hn, hp, hk1, hks, hJn, hlogn⟩ := hdim
  obtain ⟨Uperp, _, hUp_orth, _, hsum, _, _, _⟩ := exists_submatrix_compl_spectral_decomp hrand.1
  let U_J := restrictRows J U
  let S_sqrt_JJ : Matrix J J ℝ := (CFC.sqrt S).submatrix Subtype.val Subtype.val
  have hS0_nn : 0 ≤ eigenval S 0 := eigenval_nonneg_of_posSemidef hrand.1.1 0
  have hα_nn : 0 ≤ Real.sqrt (eigenval S 0) := Real.sqrt_nonneg _
  have hS_sqrt_norm : Matrix.spectralNorm S_sqrt_JJ ≤ Real.sqrt (eigenval S 0) :=
    cfc_sqrt_submatrix_spectralNorm_le hrand.1.1 J
  have hUJ_orth : U_J.IsOrthonormalCols := restrictRows_isOrthonormalCols hrand.1
  have hQU_norm : Matrix.spectralNorm (S_sqrt_JJ * U_J) ≤ Real.sqrt (eigenval S 0) :=
    (Matrix.spectralNorm_mul_le _ _).trans
      ((mul_le_mul hS_sqrt_norm hUJ_orth.spectralNorm_le_one
        (Matrix.spectralNorm_nonneg _) hα_nn).trans_eq (mul_one _))
  have hQUp_norm : Matrix.spectralNorm (S_sqrt_JJ * Uperp) ≤ Real.sqrt (eigenval S 0) :=
    (Matrix.spectralNorm_mul_le _ _).trans
      ((mul_le_mul hS_sqrt_norm hUp_orth.spectralNorm_le_one
        (Matrix.spectralNorm_nonneg _) hα_nn).trans_eq (mul_one _))
  have hJp : J.card ≤ p := J.card_le_univ.trans_eq (Fintype.card_fin p)
  have hJ_le_p : Fintype.card J ≤ p := by rw [Fintype.card_coe]; exact hJp
  have hk_le_p : Fintype.card (Fin k) ≤ p := by rw [Fintype.card_fin]; exact hks.trans hJp
  have hsk_le_p : Fintype.card (Fin (J.card - k)) ≤ p := by
    rw [Fintype.card_fin]; exact (Nat.sub_le _ _).trans hJp
  obtain ⟨badU, hmU, hpU, hbdU⟩ := submatrix_bilin_maxRowEuclideanNorm_concentration
    hn hp hlogn hrand.2 hJ_le_p hk_le_p P_mat (S_sqrt_JJ * U_J) hα_nn hα_nn hP_norm hQU_norm
  obtain ⟨badUp, hmUp, hpUp, hbdUp⟩ := submatrix_bilin_maxRowEuclideanNorm_concentration
    hn hp hlogn hrand.2 hJ_le_p hsk_le_p P_mat (S_sqrt_JJ * Uperp) hα_nn hα_nn hP_norm hQUp_norm
  have hspec := lem_spectral_bound hn hp hrand.2 hrand.1.1 hJn hlogn
  refine ⟨spectralBadEvent K S Y J ∪ badU ∪ badUp, (hspec.1.union hmU).union hmUp, ?_,
    fun ω hω ↦ ?_⟩
  · have hu1 := measureReal_union_le (μ := P) (spectralBadEvent K S Y J ∪ badU) badUp
    have hu2 := measureReal_union_le (μ := P) (spectralBadEvent K S Y J) badU
    linarith [hspec.2]
  · intro S_sqrt_JJ' D_blk
    have hω_spec : ω ∉ spectralBadEvent K S Y J := fun h ↦ hω (Or.inl (Or.inl h))
    have hω_U : ω ∉ badU := fun h ↦ hω (Or.inl (Or.inr h))
    have hω_Up : ω ∉ badUp := fun h ↦ hω (Or.inr h)
    have hdet := eigengaps_deterministic hk1 hrand.1 (sampleCov_isHermitian S Y ω)
      (notMem_spectralBadEvent_iff.mp hω_spec) heig.1 heig.2.1 heig.2.2
    have hgap_pos : 0 < eigenval S (k - 1) - eigenval S k := hdet.1
    have hlamk_pos : 0 < eigenval S (k - 1) := hdet.2.2.1
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := by linarith [half_le_log_of_two_le hp]
    have hdecomp : P_mat * D_blk * S_sqrt_JJ' * tildeUJ S Y J k ω =
        (P_mat * D_blk * (S_sqrt_JJ * U_J)) * (U_Jᵀ * tildeUJ S Y J k ω) +
          (P_mat * D_blk * (S_sqrt_JJ * Uperp)) * (Uperpᵀ * tildeUJ S Y J k ω) := by
      calc P_mat * D_blk * S_sqrt_JJ' * tildeUJ S Y J k ω
          = P_mat * D_blk * S_sqrt_JJ * ((U_J * U_Jᵀ + Uperp * Uperpᵀ) * tildeUJ S Y J k ω) := by
            dsimp only [S_sqrt_JJ', S_sqrt_JJ, U_J]; rw [hsum, Matrix.one_mul, Matrix.mul_assoc]
        _ = (P_mat * D_blk * (S_sqrt_JJ * U_J)) * (U_Jᵀ * tildeUJ S Y J k ω) +
              (P_mat * D_blk * (S_sqrt_JJ * Uperp)) * (Uperpᵀ * tildeUJ S Y J k ω) := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    have hhatJJ_herm : ((sampleCov S Y ω).submatrix
        (Subtype.val : J → Fin p) (Subtype.val : J → Fin p)).IsHermitian :=
      (sampleCov_isHermitian S Y ω).submatrix Subtype.val
    have hUtilde_orth : (tildeUJ S Y J k ω).IsOrthonormalCols := by
      rw [tildeUJ_def]
      exact (isLeadingEigenframe_leadingEigenframe hhatJJ_herm
        (by rw [Fintype.card_coe]; exact hks)).2.1
    have hUJT_norm : Matrix.spectralNorm (U_Jᵀ * tildeUJ S Y J k ω) ≤ 1 :=
      (Matrix.spectralNorm_mul_le _ _).trans
        ((mul_le_mul (by simpa [Matrix.spectralNorm_transpose] using hUJ_orth.spectralNorm_le_one)
          hUtilde_orth.spectralNorm_le_one (Matrix.spectralNorm_nonneg _) zero_le_one).trans_eq
          (mul_one 1))
    have hterm1 : ((P_mat * D_blk * (S_sqrt_JJ * U_J)) *
          (U_Jᵀ * tildeUJ S Y J k ω)).maxRowEuclideanNorm ≤
        3 * bilinConcConst * K ^ 2 *
          (eigenval S 0 * Real.sqrt ((k : ℝ) * Real.log (p : ℝ) / (n : ℝ))) := by
      have h1 := hbdU ω hω_U
      have hαα : Real.sqrt (eigenval S 0) * Real.sqrt (eigenval S 0) = eigenval S 0 := by
        rw [← sq, Real.sq_sqrt hS0_nn]
      rw [Fintype.card_fin, mul_assoc (3 * bilinConcConst * K ^ 2), hαα] at h1
      exact (maxRowEuclideanNorm_mul_le _ _).trans
        ((mul_le_mul h1 hUJT_norm (Matrix.spectralNorm_nonneg _)
          (by rw [bilinConcConst_def]; positivity)).trans_eq (by ring))
    have hterm2 := mul_compl_product_bound
      (P_mat * D_blk * (S_sqrt_JJ * Uperp)) (Uperpᵀ * tildeUJ S Y J k ω)
      hn hp (by rw [Fintype.card_fin]; exact Nat.sub_le J.card k) (hbdUp ω hω_Up)
      (spectralNorm_compl_transpose_mul_tildeUJ_le hdim hrand heig hUp_orth hsum hω_spec) hS0_nn
    have hraw : (P_mat * D_blk * S_sqrt_JJ' * tildeUJ S Y J k ω).maxRowEuclideanNorm ≤
        (72 * bilinConcConst * K ^ 2 * specConcConst K + 3 * bilinConcConst * K ^ 2) *
          (eigenval S 0 ^ 2 / (eigenval S (k - 1) - eigenval S k) *
              ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) +
            eigenval S 0 * Real.sqrt ((k : ℝ) * Real.log (p : ℝ) / (n : ℝ))) := by
      have ha_nn : 0 ≤ eigenval S 0 ^ 2 / (eigenval S (k - 1) - eigenval S k) *
          ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) := by positivity
      have hb_nn : 0 ≤ eigenval S 0 * Real.sqrt ((k : ℝ) * Real.log (p : ℝ) / (n : ℝ)) := by
        positivity
      have hc1_nn : 0 ≤ 72 * bilinConcConst * K ^ 2 * specConcConst K := by
        rw [bilinConcConst_def, specConcConst_def]; positivity
      have hc2_nn : 0 ≤ 3 * bilinConcConst * K ^ 2 := by rw [bilinConcConst_def]; positivity
      rw [hdecomp]
      exact (maxRowEuclideanNorm_add_le _ _).trans
        ((add_le_add hterm1 hterm2).trans (by nlinarith))
    exact ⟨hraw, by rwa [mul_assoc, errTerm5_mul_eigenval_eq J n k hlamk_pos.ne']⟩

end BlockConcentrationHelpers

/-! ### 3. High-Probability $(2 \to \infty)$ Bounds on $K_1$, $K_2$, $K_3$, and $K_4$ -/

section MainBlockBounds

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Finite-sample high-probability $(2 \to \infty)$ bound on the $(J, J)$ covariance block term
$K_1(\omega)$: under the finite-sample dimension, sub-Gaussian noise, and eigenvalue-gap
conditions, there exists a measurable failure event of probability at most $4 p^{-4}$ outside
which $\|K_1(\omega)\|_{2 \to \infty}$ is bounded by
`blockBoundConstK1 K * errTerm5 S J n k * eigenval S (k - 1)`. -/
theorem lem_K1 {P : Measure Ω} {n p k : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    {J : Finset (Fin p)} {U : Matrix (Fin p) (Fin k) ℝ} {Y : Fin n → Fin p → Ω → ℝ} {K ε : ℝ}
    (hdim : AssumptionDimensions n p k J.card)
    (hrand : AssumptionRandomness P K S J k U Y)
    (heig : AssumptionEigenvalues S k (spectralConcRadius K S J n) ε) :
    ∃ bad : Set Ω, MeasurableSet bad ∧ P.real bad ≤ 4 * ((p : ℝ) ^ 4)⁻¹ ∧
      ∀ ω ∉ bad,
        (blockTermK1 S Y J k ω).maxRowEuclideanNorm ≤
          blockBoundConstK1 K *
            (eigenval S 0 ^ 2 / (eigenval S (k - 1) - eigenval S k) *
                ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) +
              eigenval S 0 * Real.sqrt ((k : ℝ) * Real.log (p : ℝ) / (n : ℝ))) ∧
        (blockTermK1 S Y J k ω).maxRowEuclideanNorm ≤
          blockBoundConstK1 K * errTerm5 S J n k * eigenval S (k - 1) := by
  obtain ⟨bad, hmeas, hprob, hbd⟩ := block_split_two_term_bound hdim hrand heig
    ((CFC.sqrt S).submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p))
    (cfc_sqrt_submatrix_spectralNorm_le hrand.1.1 J)
  refine ⟨bad, hmeas, hprob, fun ω hω ↦ ?_⟩
  rw [blockTermK1_def, blockBoundConstK1_def]; exact hbd ω hω

/-- Finite-sample high-probability $(2 \to \infty)$ bound on the $(J^c, J)$ covariance block term
$K_2(\omega)$: under the finite-sample dimension, sub-Gaussian noise, and eigenvalue-gap
conditions, there exists a measurable failure event of probability at most $4 p^{-4}$ outside
which $\|K_2(\omega)\|_{2 \to \infty}$ is bounded by
`blockBoundConstK2 K * errTerm5 S J n k * eigenval S (k - 1)`. -/
theorem lem_K2 {P : Measure Ω} {n p k : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    {J : Finset (Fin p)} {U : Matrix (Fin p) (Fin k) ℝ} {Y : Fin n → Fin p → Ω → ℝ} {K ε : ℝ}
    (hdim : AssumptionDimensions n p k J.card)
    (hrand : AssumptionRandomness P K S J k U Y)
    (heig : AssumptionEigenvalues S k (spectralConcRadius K S J n) ε) :
    ∃ bad : Set Ω, MeasurableSet bad ∧ P.real bad ≤ 4 * ((p : ℝ) ^ 4)⁻¹ ∧
      ∀ ω ∉ bad,
        (blockTermK2 S Y J k ω).maxRowEuclideanNorm ≤
          blockBoundConstK2 K *
            (eigenval S 0 ^ 2 / (eigenval S (k - 1) - eigenval S k) *
                ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) +
              eigenval S 0 * Real.sqrt ((k : ℝ) * Real.log (p : ℝ) / (n : ℝ))) ∧
        (blockTermK2 S Y J k ω).maxRowEuclideanNorm ≤
          blockBoundConstK2 K * errTerm5 S J n k * eigenval S (k - 1) := by
  obtain ⟨bad, hmeas, hprob, hbd⟩ := block_split_two_term_bound hdim hrand heig
    (sigmaSqrtOffDiag S J) (sigmaSqrtOffDiag_spectralNorm_le hrand.1.1 J)
  refine ⟨bad, hmeas, hprob, fun ω hω ↦ ?_⟩
  rw [blockTermK2_def, blockBoundConstK2_def]; exact hbd ω hω

/-- Joint finite-sample high-probability $(2 \to \infty)$ bounds on the off-support covariance
block terms $K_3(\omega)$ and $K_4(\omega)$: under the finite-sample dimension, sub-Gaussian
noise, and eigenvalue-gap conditions, there exists a measurable failure event of probability at
most $4 p^{-4}$ outside which both $\|K_3(\omega)\|_{2 \to \infty}$ and
$\|K_4(\omega)\|_{2 \to \infty}$ are bounded by
`blockBoundConstK3 K * (eigenval S 0 ^ 2 / (eigenval S (k - 1) - eigenval S k) * (|J| * log p / n))`
and hence by `blockBoundConstK3 K * errTerm5 S J n k * eigenval S (k - 1)`. -/
theorem lem_K3 {P : Measure Ω} {n p k : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    {J : Finset (Fin p)} {U : Matrix (Fin p) (Fin k) ℝ} {Y : Fin n → Fin p → Ω → ℝ} {K ε : ℝ}
    (hdim : AssumptionDimensions n p k J.card)
    (hrand : AssumptionRandomness P K S J k U Y)
    (heig : AssumptionEigenvalues S k (spectralConcRadius K S J n) ε) :
    ∃ bad : Set Ω, MeasurableSet bad ∧ P.real bad ≤ 4 * ((p : ℝ) ^ 4)⁻¹ ∧
      ∀ ω ∉ bad,
        (blockTermK3 S Y J k ω).maxRowEuclideanNorm ≤
          blockBoundConstK3 K *
            (eigenval S 0 ^ 2 / (eigenval S (k - 1) - eigenval S k) *
              ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ))) ∧
        (blockTermK4 S Y J k ω).maxRowEuclideanNorm ≤
          blockBoundConstK3 K *
            (eigenval S 0 ^ 2 / (eigenval S (k - 1) - eigenval S k) *
              ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ))) ∧
        (blockTermK3 S Y J k ω).maxRowEuclideanNorm ≤
          blockBoundConstK3 K * errTerm5 S J n k * eigenval S (k - 1) ∧
        (blockTermK4 S Y J k ω).maxRowEuclideanNorm ≤
          blockBoundConstK3 K * errTerm5 S J n k * eigenval S (k - 1) := by
  have : IsProbabilityMeasure P := hrand.2.isProbabilityMeasure
  have ⟨hn, hp, hk1, hks, hJn, hlogn⟩ := hdim
  obtain ⟨Uperp, _, hUp_orth, _, hsum, _, _, _⟩ := exists_submatrix_compl_spectral_decomp hrand.1
  let S_sqrt_JJ : Matrix J J ℝ := (CFC.sqrt S).submatrix Subtype.val Subtype.val
  let S_sqrt_JJc := sigmaSqrtOffDiag S J
  let Q_perp : Matrix (Jᶜ : Finset (Fin p)) (Fin (J.card - k)) ℝ := S_sqrt_JJcᵀ * Uperp
  have hS0_nn : 0 ≤ eigenval S 0 := eigenval_nonneg_of_posSemidef hrand.1.1 0
  have hα_nn : 0 ≤ Real.sqrt (eigenval S 0) := Real.sqrt_nonneg _
  have hS_sqrt_norm : Matrix.spectralNorm S_sqrt_JJ ≤ Real.sqrt (eigenval S 0) :=
    cfc_sqrt_submatrix_spectralNorm_le hrand.1.1 J
  have hOff_norm := sigmaSqrtOffDiag_spectralNorm_le hrand.1.1 J
  have hQ_norm : Matrix.spectralNorm Q_perp ≤ Real.sqrt (eigenval S 0) := by
    have hOffT : Matrix.spectralNorm S_sqrt_JJcᵀ ≤ Real.sqrt (eigenval S 0) := by
      rwa [Matrix.spectralNorm_transpose]
    exact (Matrix.spectralNorm_mul_le _ _).trans
      ((mul_le_mul hOffT hUp_orth.spectralNorm_le_one
        (Matrix.spectralNorm_nonneg _) hα_nn).trans_eq (mul_one _))
  have hJp : J.card ≤ p := J.card_le_univ.trans_eq (Fintype.card_fin p)
  have hJ_le_p : Fintype.card J ≤ p := by rw [Fintype.card_coe]; exact hJp
  have hsk_le_p : Fintype.card (Fin (J.card - k)) ≤ p := by
    rw [Fintype.card_fin]; exact (Nat.sub_le _ _).trans hJp
  obtain ⟨bad3, hm3, hp3, hbd3⟩ := submatrix_bilin_maxRowEuclideanNorm_concentration
    hn hp hlogn hrand.2 hJ_le_p hsk_le_p S_sqrt_JJ Q_perp hα_nn hα_nn hS_sqrt_norm hQ_norm
  obtain ⟨bad4, hm4, hp4, hbd4⟩ := submatrix_bilin_maxRowEuclideanNorm_concentration
    hn hp hlogn hrand.2 hJ_le_p hsk_le_p S_sqrt_JJc Q_perp hα_nn hα_nn hOff_norm hQ_norm
  have hspec := lem_spectral_bound hn hp hrand.2 hrand.1.1 hJn hlogn
  refine ⟨spectralBadEvent K S Y J ∪ bad3 ∪ bad4, (hspec.1.union hm3).union hm4, ?_, fun ω hω ↦ ?_⟩
  · have hu1 := measureReal_union_le (μ := P) (spectralBadEvent K S Y J ∪ bad3) bad4
    have hu2 := measureReal_union_le (μ := P) (spectralBadEvent K S Y J) bad3
    linarith [hspec.2]
  · have hω_spec : ω ∉ spectralBadEvent K S Y J := fun h ↦ hω (Or.inl (Or.inl h))
    have hdet := eigengaps_deterministic hk1 hrand.1 (sampleCov_isHermitian S Y ω)
      (notMem_spectralBadEvent_iff.mp hω_spec) heig.1 heig.2.1 heig.2.2
    have hlamk_pos : 0 < eigenval S (k - 1) := hdet.2.2.1
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := by linarith [half_le_log_of_two_le hp]
    have hUp_sin := spectralNorm_compl_transpose_mul_tildeUJ_le hdim hrand heig hUp_orth hsum
      hω_spec
    have hfactor := sigmaSqrtOffDiag_transpose_mul_eq hrand.1 hsum (tildeUJ S Y J k ω)
    have hrs : Fintype.card (Fin (J.card - k)) ≤ J.card := by
      rw [Fintype.card_fin]; exact Nat.sub_le J.card k
    have hK3_raw : (blockTermK3 S Y J k ω).maxRowEuclideanNorm ≤ blockBoundConstK3 K *
        (eigenval S 0 ^ 2 / (eigenval S (k - 1) - eigenval S k) *
          ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ))) := by
      have hrw3 : blockTermK3 S Y J k ω =
          (S_sqrt_JJ * (noiseSampleGram Y ω - 1).submatrix
              (Subtype.val : J → Fin p) (Subtype.val : (Jᶜ : Finset (Fin p)) → Fin p) * Q_perp) *
            (Uperpᵀ * tildeUJ S Y J k ω) := by
        rw [blockTermK3_def, Matrix.mul_assoc _ (sigmaSqrtOffDiag S J)ᵀ, hfactor]
        simp only [S_sqrt_JJ, Q_perp, S_sqrt_JJc, Matrix.mul_assoc]
      rw [hrw3, blockBoundConstK3_def]
      exact mul_compl_product_bound _ _ hn hp hrs (hbd3 ω fun h ↦ hω (Or.inl (Or.inr h)))
        hUp_sin hS0_nn
    have hK4_raw : (blockTermK4 S Y J k ω).maxRowEuclideanNorm ≤ blockBoundConstK3 K *
        (eigenval S 0 ^ 2 / (eigenval S (k - 1) - eigenval S k) *
          ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ))) := by
      have hrw4 : blockTermK4 S Y J k ω =
          (S_sqrt_JJc * (noiseSampleGram Y ω - 1).submatrix
              (Subtype.val : (Jᶜ : Finset (Fin p)) → Fin p)
              (Subtype.val : (Jᶜ : Finset (Fin p)) → Fin p) * Q_perp) *
            (Uperpᵀ * tildeUJ S Y J k ω) := by
        rw [blockTermK4_def, Matrix.mul_assoc _ (sigmaSqrtOffDiag S J)ᵀ, hfactor]
        simp only [Q_perp, S_sqrt_JJc, Matrix.mul_assoc]
      rw [hrw4, blockBoundConstK3_def]
      exact mul_compl_product_bound _ _ hn hp hrs (hbd4 ω fun h ↦ hω (Or.inr h)) hUp_sin hS0_nn
    have hraw_le_err5 : blockBoundConstK3 K *
          (eigenval S 0 ^ 2 / (eigenval S (k - 1) - eigenval S k) *
            ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ))) ≤
        blockBoundConstK3 K * errTerm5 S J n k * eigenval S (k - 1) := by
      rw [mul_assoc, errTerm5_mul_eigenval_eq J n k hlamk_pos.ne']
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
        (blockBoundConstK3_nonneg K)
    exact ⟨hK3_raw, hK4_raw, hK3_raw.trans hraw_le_err5, hK4_raw.trans hraw_le_err5⟩

end MainBlockBounds

end Papers.arxiv_2202_04061

end
