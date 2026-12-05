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
# First-Order Residual Expansion and High-Probability Bounds on $T_1$ and $T_2$

Deterministic subspace-perturbation expansion $\tilde U_J - U_J W_* = T_3 + T_4 + T_1 - T_2$,
$(2 \to \infty)$-norm splitting bound for $T_4$ in terms of $J_1 = (\hat\Sigma_{JJ} -
\Sigma_{JJ})\tilde U_J$ and $J_2 = \Sigma_{JJ}^\perp \tilde U_J$, and finite-sample
high-probability $(2 \to \infty)$ bounds on the first-order commutator residual $T_1$ (Lemma 3,
) and Procrustes quadratic alignment residual $T_2$ (Lemma 4, )
for Joshua Agterberg and Jeremias Sulam, *Entrywise Recovery Guarantees for Sparse PCA via
Sparsistent Algorithms* (`arXiv:2202.04061v1`), formalized in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_04061.tildeU_sub_mul_procrustes_eq`: exact deterministic identity
  $\tilde U_J - U_J W_* = T_3 + T_4 + T_1 - T_2$.
* `Papers.arxiv_2202_04061.maxRowEuclideanNorm_T4_le`: deterministic $(2 \to \infty)$ triangle
  and spectral-inverse bound on $T_4$.
* `Papers.arxiv_2202_04061.resBoundConstT1`: explicit polynomial prefactor in the sub-Gaussian
  parameter $K$ for the high-probability bound on $T_1$.
* `Papers.arxiv_2202_04061.lem_T1`: high-probability $(2 \to \infty)$ bound on $T_1$ at rate
  `resBoundConstT1 K * errTerm1 S J n k U` with failure probability at most $3 p^{-4}$.
* `Papers.arxiv_2202_04061.lem_T2`: high-probability $(2 \to \infty)$ bound on $T_2$ outside
  `spectralBadEvent K S Y J` at rate `384 * specConcConst K ^ 2 * errTerm2 S J n k U` with
  failure probability at most $2 p^{-4}$.

## Source correspondence

* `main.tex`, equation `\eqref{init}` and $T_3, T_4$ expansion
  (lines 700--773), equations `\eqref{m2}`--`\eqref{twoterms}` (lines 795--814), Lemma 3
  (, lines 720--728 and 1238--1344), and Lemma 4 (,
  lines 732--739 and 1346--1367).

## Formalization Notes

* None in this module.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder NNReal

namespace Papers.arxiv_2202_04061

/-! ### 1. Deterministic Expansion $\tilde U_J - U_J W_* = T_3 + T_4 + T_1 - T_2$ -/

section DeterministicExpansion

/-- Exact algebraic decomposition of the aligned eigenframe error $\tilde U_J - U_J W_*$ into
$T_3 + T_4 + T_1 - T_2$ whenever $\Sigma_{JJ}$ is symmetric, $U_J$ has orthonormal columns,
$U_J$ and $\tilde U_J$ satisfy the block eigenvector equations with symmetric $\Lambda$ and
invertible $\tilde\Lambda$. -/
theorem tildeU_sub_mul_procrustes_eq {J : Type*} [Fintype J] {k : ℕ}
    {S_JJ hatS_JJ : Matrix J J ℝ} (hSJJ : S_JJ.IsHermitian)
    {U_J Utilde_J : Matrix J (Fin k) ℝ} (hUJ : U_J.IsOrthonormalCols)
    {Lam tildeLam : Matrix (Fin k) (Fin k) ℝ} (hLamT : Lamᵀ = Lam)
    (heig_S : S_JJ * U_J = U_J * Lam)
    (heig_hat : hatS_JJ * Utilde_J = Utilde_J * tildeLam)
    (htildeLam : IsUnit tildeLam.det) :
    let Wstar := procrustesAligner U_J Utilde_J
    let T₁ := U_J * (Lam * U_Jᵀ * Utilde_J - U_Jᵀ * Utilde_J * tildeLam) * tildeLam⁻¹
    let T₂ := U_J * (Wstar - U_Jᵀ * Utilde_J)
    let T₃ := U_J * U_Jᵀ * S_JJ * (Utilde_J - U_J * U_Jᵀ * Utilde_J) * tildeLam⁻¹
    let T₄ := (hatS_JJ - U_J * U_Jᵀ * S_JJ) * Utilde_J * tildeLam⁻¹
    Utilde_J - U_J * Wstar = T₃ + T₄ + T₁ - T₂ := by
  classical
  intro Wstar T₁ T₂ T₃ T₄
  have hSJJ_T : S_JJᵀ = S_JJ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hSJJ.eq
  have heig_ST : U_Jᵀ * S_JJ = Lam * U_Jᵀ := by
    simpa only [Matrix.transpose_mul, hSJJ_T, hLamT] using congrArg Matrix.transpose heig_S
  have hUJ_orth : U_Jᵀ * U_J = 1 := Matrix.isOrthonormalCols_iff.mp hUJ
  have hinv : tildeLam * tildeLam⁻¹ = 1 := Matrix.mul_nonsing_inv tildeLam htildeLam
  have hT₃₄ : T₃ + T₄ = (Utilde_J * tildeLam - U_J * Lam * U_Jᵀ * Utilde_J) * tildeLam⁻¹ := by
    dsimp only [T₃, T₄]
    rw [← Matrix.add_mul]
    congr 1
    calc U_J * U_Jᵀ * S_JJ * (Utilde_J - U_J * U_Jᵀ * Utilde_J) +
          (hatS_JJ - U_J * U_Jᵀ * S_JJ) * Utilde_J
        = U_J * U_Jᵀ * S_JJ * Utilde_J - U_J * U_Jᵀ * S_JJ * (U_J * U_Jᵀ * Utilde_J) +
            hatS_JJ * Utilde_J - U_J * U_Jᵀ * S_JJ * Utilde_J := by
          simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
      _ = hatS_JJ * Utilde_J - U_J * U_Jᵀ * S_JJ * (U_J * U_Jᵀ * Utilde_J) := by abel
      _ = Utilde_J * tildeLam - U_J * (U_Jᵀ * S_JJ) * (U_J * U_Jᵀ * Utilde_J) := by
          rw [heig_hat]; simp only [Matrix.mul_assoc]
      _ = Utilde_J * tildeLam - U_J * Lam * (U_Jᵀ * U_J) * U_Jᵀ * Utilde_J := by
          rw [heig_ST]; simp only [Matrix.mul_assoc]
      _ = Utilde_J * tildeLam - U_J * Lam * U_Jᵀ * Utilde_J := by
          rw [hUJ_orth, Matrix.mul_one]
  calc Utilde_J - U_J * Wstar
      = (Utilde_J - U_J * U_Jᵀ * Utilde_J) - U_J * (Wstar - U_Jᵀ * Utilde_J) := by
          simp only [Matrix.mul_sub, Matrix.mul_assoc]; abel
    _ = (Utilde_J - U_J * U_Jᵀ * Utilde_J) * (tildeLam * tildeLam⁻¹) - T₂ := by
          dsimp only [T₂]; rw [hinv, Matrix.mul_one]
    _ = ((Utilde_J - U_J * U_Jᵀ * Utilde_J) * tildeLam) * tildeLam⁻¹ - T₂ := by
          rw [← Matrix.mul_assoc]
    _ = (Utilde_J * tildeLam - U_J * Lam * U_Jᵀ * Utilde_J) * tildeLam⁻¹ +
          U_J * (Lam * U_Jᵀ * Utilde_J - U_Jᵀ * Utilde_J * tildeLam) * tildeLam⁻¹ - T₂ := by
          rw [← Matrix.add_mul]
          congr 2
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    _ = T₃ + T₄ + T₁ - T₂ := by rw [← hT₃₄]

/-- Deterministic $(2 \to \infty)$ bound on $T_4 = (\hat\Sigma_{JJ} - U_J U_J^\top \Sigma_{JJ})
\tilde U_J \tilde\Lambda^{-1}$ in terms of $(\hat\Sigma_{JJ} - \Sigma_{JJ})\tilde U_J$ and
$\Sigma_{JJ}^\perp \tilde U_J$ whenever $\Sigma_{JJ} = U_J \Lambda U_J^\top + \Sigma_{JJ}^\perp$,
$U_J$ has orthonormal columns, $U_J^\top \Sigma_{JJ}^\perp = 0$, $0 < c$, and
$\|\tilde\Lambda^{-1}\| \le c^{-1}$. -/
theorem maxRowEuclideanNorm_T4_le {J : Type*} [Fintype J] {k : ℕ}
    {S_JJ hatS_JJ S_perp : Matrix J J ℝ} {U_J Utilde_J : Matrix J (Fin k) ℝ}
    {Lam tildeLam : Matrix (Fin k) (Fin k) ℝ}
    (hSJJ : S_JJ = U_J * Lam * U_Jᵀ + S_perp) (hUJ : U_J.IsOrthonormalCols)
    (hUJ_Sp : U_Jᵀ * S_perp = 0) {c : ℝ} (hc : 0 < c)
    (htildeLam : Matrix.spectralNorm tildeLam⁻¹ ≤ c⁻¹) :
    ((hatS_JJ - U_J * U_Jᵀ * S_JJ) * Utilde_J * tildeLam⁻¹).maxRowEuclideanNorm ≤
      c⁻¹ * (((hatS_JJ - S_JJ) * Utilde_J).maxRowEuclideanNorm +
        (S_perp * Utilde_J).maxRowEuclideanNorm) := by
  classical
  have hUJS_eq : U_J * U_Jᵀ * S_JJ = U_J * Lam * U_Jᵀ := by
    calc U_J * U_Jᵀ * S_JJ
        = U_J * U_Jᵀ * (U_J * Lam * U_Jᵀ) + U_J * (U_Jᵀ * S_perp) := by
            rw [hSJJ, Matrix.mul_add, Matrix.mul_assoc U_J U_Jᵀ S_perp]
      _ = U_J * (U_Jᵀ * U_J) * (Lam * U_Jᵀ) := by
            rw [hUJ_Sp, Matrix.mul_zero, add_zero]; simp only [Matrix.mul_assoc]
      _ = U_J * Lam * U_Jᵀ := by
            rw [Matrix.isOrthonormalCols_iff.mp hUJ, Matrix.mul_one, Matrix.mul_assoc]
  have hsplit : (hatS_JJ - U_J * U_Jᵀ * S_JJ) * Utilde_J =
      (hatS_JJ - S_JJ) * Utilde_J + S_perp * Utilde_J := by
    rw [hUJS_eq, show hatS_JJ - U_J * Lam * U_Jᵀ = (hatS_JJ - S_JJ) + S_perp by rw [hSJJ]; abel,
      Matrix.add_mul]
  have hsum_nn : 0 ≤ ((hatS_JJ - S_JJ) * Utilde_J).maxRowEuclideanNorm +
      (S_perp * Utilde_J).maxRowEuclideanNorm :=
    add_nonneg (Matrix.maxRowEuclideanNorm_nonneg _) (Matrix.maxRowEuclideanNorm_nonneg _)
  have htri : ((hatS_JJ - U_J * U_Jᵀ * S_JJ) * Utilde_J).maxRowEuclideanNorm ≤
      ((hatS_JJ - S_JJ) * Utilde_J).maxRowEuclideanNorm +
        (S_perp * Utilde_J).maxRowEuclideanNorm := by
    rw [hsplit]
    exact ((Matrix.maxRowEuclideanNorm_le_iff_rowL2Norm _ hsum_nn).mpr fun i ↦
      (Matrix.rowL2Norm_add_le _ _ i).trans
        (add_le_add (Matrix.rowL2Norm_le_maxRowEuclideanNorm _ i)
          (Matrix.rowL2Norm_le_maxRowEuclideanNorm _ i)))
  calc ((hatS_JJ - U_J * U_Jᵀ * S_JJ) * Utilde_J * tildeLam⁻¹).maxRowEuclideanNorm
      ≤ ((hatS_JJ - U_J * U_Jᵀ * S_JJ) * Utilde_J).maxRowEuclideanNorm *
          Matrix.spectralNorm tildeLam⁻¹ := maxRowEuclideanNorm_mul_le _ _
    _ ≤ ((hatS_JJ - U_J * U_Jᵀ * S_JJ) * Utilde_J).maxRowEuclideanNorm * c⁻¹ :=
        mul_le_mul_of_nonneg_left htildeLam (Matrix.maxRowEuclideanNorm_nonneg _)
    _ ≤ (((hatS_JJ - S_JJ) * Utilde_J).maxRowEuclideanNorm +
          (S_perp * Utilde_J).maxRowEuclideanNorm) * c⁻¹ :=
        mul_le_mul_of_nonneg_right htri (inv_nonneg.mpr hc.le)
    _ = c⁻¹ * (((hatS_JJ - S_JJ) * Utilde_J).maxRowEuclideanNorm +
          (S_perp * Utilde_J).maxRowEuclideanNorm) := mul_comm _ _

end DeterministicExpansion

/-! ### 2. High-Probability $(2 \to \infty)$ Bounds on $T_1$ and $T_2$ -/

section ResidualBoundsT1AndT2

/-- Explicit polynomial prefactor $192 C_K^2 + 12\,\mathrm{bilinConcConst}\,K^2$ in the
sub-Gaussian norm parameter $K$ for the high-probability $(2 \to \infty)$ bound on $T_1$. -/
def resBoundConstT1 (K : ℝ) : ℝ :=
  192 * specConcConst K ^ 2 + 12 * bilinConcConst * K ^ 2

/-- Definitional expansion of `resBoundConstT1`. -/
theorem resBoundConstT1_def (K : ℝ) :
    resBoundConstT1 K = 192 * specConcConst K ^ 2 + 12 * bilinConcConst * K ^ 2 := by rfl

/-- Nonnegativity of `resBoundConstT1 K` for every real $K$. -/
theorem resBoundConstT1_nonneg (K : ℝ) : 0 ≤ resBoundConstT1 K := by
  rw [resBoundConstT1_def, bilinConcConst_def]
  positivity

/-- Strict positivity of `resBoundConstT1 K` whenever $0 < K$. -/
theorem resBoundConstT1_pos {K : ℝ} (hK : 0 < K) : 0 < resBoundConstT1 K := by
  rw [resBoundConstT1_def, bilinConcConst_def]
  have hspec := specConcConst_pos hK
  positivity

private lemma row_l2_sq_sum_sqrt_mul_eigenframe {p : ℕ}
    {S : Matrix (Fin p) (Fin p) ℝ} {J : Finset (Fin p)} {k : ℕ} {U : Matrix (Fin p) (Fin k) ℝ}
    (hU : IsSparseLeadingEigenframe S J k U) (j : Fin k) :
    ∑ u : Fin p, (((CFC.sqrt S * U)ᵀ : Matrix (Fin k) (Fin p) ℝ) j u) ^ 2 =
      eigenval S j.val := by
  let M : Matrix (Fin p) (Fin k) ℝ := CFC.sqrt S * U
  have htr_M : Mᵀ * M = topEigenDiag S k := by
    have hsqrt_tr : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
    calc Mᵀ * M = Uᵀ * (CFC.sqrt S * CFC.sqrt S) * U := by
          dsimp only [M]; simp only [Matrix.transpose_mul, hsqrt_tr, Matrix.mul_assoc]
      _ = Uᵀ * (S * U) := by rw [CFC.sqrt_mul_sqrt_self S hU.1.nonneg, Matrix.mul_assoc]
      _ = (Uᵀ * U) * topEigenDiag S k := by rw [hU.2.1.2.2, ← Matrix.mul_assoc]
      _ = topEigenDiag S k := by
          rw [Matrix.isOrthonormalCols_iff.mp hU.2.1.2.1, Matrix.one_mul]
  have hdiag := congrFun (congrFun htr_M j) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, topEigenDiag_def,
    Matrix.diagonal_apply_eq] at hdiag
  simpa only [M, Matrix.transpose_apply, sq] using hdiag

private lemma restrictRows_transpose_mul_submatrix_mul {p k : ℕ} {J : Finset (Fin p)}
    {U : Matrix (Fin p) (Fin k) ℝ} (hU_zero : ∀ i ∉ J, ∀ j, U i j = 0)
    (M : Matrix (Fin p) (Fin p) ℝ) :
    (restrictRows J U)ᵀ * M.submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p) *
        restrictRows J U =
      Uᵀ * M * U := by
  ext r₁ r₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, restrictRows_apply]
  have hr₁ : ∀ x : Fin p,
      (∑ i : J, U i.1 r₁ * M i.1 x) = ∑ i : Fin p, U i r₁ * M i x := fun x ↦ by
    rw [Finset.sum_coe_sort J (fun i ↦ U i r₁ * M i x)]
    exact Finset.sum_subset (Finset.subset_univ J) fun i _ hi ↦ by rw [hU_zero i hi r₁, zero_mul]
  simp_rw [hr₁]
  rw [Finset.sum_coe_sort J (fun i₂ ↦ (∑ i₁ : Fin p, U i₁ r₁ * M i₁ i₂) * U i₂ r₂)]
  exact Finset.sum_subset (Finset.subset_univ J) fun i₂ _ hi₂ ↦ by
    rw [hU_zero i₂ hi₂ r₂, mul_zero]

private lemma spectralNorm_one_sub_mul_le_proj_sub {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ}
    {U Utilde : Matrix m (Fin k) ℝ} (hU : U.IsOrthonormalCols)
    (hUtilde : Utilde.IsOrthonormalCols) :
    Matrix.spectralNorm ((1 - U * Uᵀ) * Utilde) ≤
      Matrix.spectralNorm (U * Uᵀ - Utilde * Utildeᵀ) := by
  have h1 := (lem_sintheta hUtilde hU).2.1
  rw [sinThetaNorm_def, Matrix.spectralNorm_sub_rev] at h1
  exact h1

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
  have hprod : 2 * (a : ℝ) * (b : ℝ) ≤ (p : ℝ) ^ 3 := by
    calc 2 * (a : ℝ) * (b : ℝ)
        ≤ (p : ℝ) * (p : ℝ) * (p : ℝ) :=
          mul_le_mul (mul_le_mul hp2 ha_le (Nat.cast_nonneg a) hp_pos.le) hb_le
            (Nat.cast_nonneg b) (mul_nonneg hp_pos.le hp_pos.le)
      _ = (p : ℝ) ^ 3 := by ring
  rw [hexp]
  calc 2 * (a : ℝ) * (b : ℝ) * ((p : ℝ) ^ 7)⁻¹
      ≤ (p : ℝ) ^ 3 * ((p : ℝ) ^ 7)⁻¹ :=
        mul_le_mul_of_nonneg_right hprod (by positivity)
    _ = ((p : ℝ) ^ 4)⁻¹ := by field_simp [hp_pos.ne']

private lemma lem_T1_deterministic {n p k : ℕ} {J : Finset (Fin p)}
    {S hatS : Matrix (Fin p) (Fin p) ℝ} {U : Matrix (Fin p) (Fin k) ℝ}
    {Ymat : Matrix (Fin p) (Fin p) ℝ} {K ε : ℝ}
    (hn : 1 ≤ n) (hp : 2 ≤ p) (hk1 : 1 ≤ k) (hks : k ≤ J.card)
    (hU : IsSparseLeadingEigenframe S J k U) (hhat_herm : hatS.IsHermitian)
    (hhat_eq : hatS - S = CFC.sqrt S * Ymat * CFC.sqrt S)
    (heig : AssumptionEigenvalues S k (spectralConcRadius K S J n) ε)
    (hconc : Matrix.spectralNorm
        ((hatS - S).submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p)) ≤
      spectralConcRadius K S J n)
    (hdk_ω : Matrix.spectralNorm
        (restrictRows J U * (restrictRows J U)ᵀ -
          leadingEigenframe (hatS.submatrix (Subtype.val : J → Fin p) Subtype.val) k *
            (leadingEigenframe (hatS.submatrix (Subtype.val : J → Fin p) Subtype.val) k)ᵀ) ≤
      8 * spectralConcRadius K S J n / (eigenval S (k - 1) - eigenval S k))
    (hbilin : ∀ i j : Fin k,
      |(((CFC.sqrt S * U)ᵀ * Ymat * (CFC.sqrt S * U) : Matrix (Fin k) (Fin k) ℝ) i j)| ≤
        bilinConcConst * K ^ 2 * eigenval S 0 * Real.sqrt (7 * Real.log (p : ℝ) / (n : ℝ))) :
    let U_J := restrictRows J U
    let hatS_JJ := hatS.submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p)
    let Utilde := leadingEigenframe hatS_JJ k
    let Lam := topEigenDiag S k
    let tildeLam := topEigenDiag hatS_JJ k
    (U_J * (Lam * U_Jᵀ * Utilde - U_Jᵀ * Utilde * tildeLam) * tildeLam⁻¹).maxRowEuclideanNorm ≤
      resBoundConstT1 K * errTerm1 S J n k U := by
  intro U_J hatS_JJ Utilde Lam tildeLam
  let S_JJ := S.submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hS0_nn : 0 ≤ eigenval S 0 := eigenval_nonneg_of_posSemidef hU.1 0
  have hK_nn : 0 ≤ specConcConst K := by rw [specConcConst_def]; positivity
  have hhatJJ_herm : hatS_JJ.IsHermitian := hhat_herm.submatrix Subtype.val
  have hdet := eigengaps_deterministic hk1 hU hhat_herm hconc heig.1 heig.2.1 heig.2.2
  have hgap_pos : 0 < eigenval S (k - 1) - eigenval S k := hdet.1
  have hlamk_pos : 0 < eigenval S (k - 1) := hdet.2.2.1
  have hUJ_orth := restrictRows_isOrthonormalCols hU
  have htilde_frame := isLeadingEigenframe_leadingEigenframe hhatJJ_herm (k := k)
    (by rw [Fintype.card_coe]; exact hks)
  have hUtilde_orth : Utilde.IsOrthonormalCols := htilde_frame.2.1
  have hlam_lb : ∀ j : Fin k, eigenval S (k - 1) / 4 ≤ eigenval hatS_JJ j.val :=
    fun j ↦ (hdet.2.2.2.2.2.1).trans
      (eigenval_le_eigenval_of_lt hatS_JJ (Nat.le_sub_one_of_lt j.2)
        (by rw [Fintype.card_coe]; exact Nat.lt_of_lt_of_le (Nat.sub_lt hk1 zero_lt_one) hks))
  have htilde_inv_norm : Matrix.spectralNorm tildeLam⁻¹ ≤ (eigenval S (k - 1) / 4)⁻¹ :=
    (topEigenDiag_inv_props (by positivity : 0 < eigenval S (k - 1) / 4) hlam_lb).2.1
  have hSJJ_T : S_JJᵀ = S_JJ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hU.1.isHermitian.submatrix Subtype.val).eq
  have hLam_T : Lamᵀ = Lam := by dsimp only [Lam]; rw [topEigenDiag_def, Matrix.diagonal_transpose]
  have hUJT_eig : U_Jᵀ * S_JJ = Lam * U_Jᵀ := by
    have htr := congrArg Matrix.transpose (submatrix_mul_restrictRows_eq hU)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hSJJ_T, hLam_T] at htr
    exact htr
  have hdiff_id : Lam * U_Jᵀ * Utilde - U_Jᵀ * Utilde * tildeLam =
      U_Jᵀ * (S_JJ - hatS_JJ) * Utilde := by
    have htilde_eig : hatS_JJ * Utilde = Utilde * tildeLam := htilde_frame.2.2
    calc Lam * U_Jᵀ * Utilde - U_Jᵀ * Utilde * tildeLam
        = (U_Jᵀ * S_JJ) * Utilde - U_Jᵀ * (hatS_JJ * Utilde) := by
            rw [hUJT_eig, htilde_eig, Matrix.mul_assoc U_Jᵀ Utilde tildeLam]
      _ = U_Jᵀ * (S_JJ - hatS_JJ) * Utilde := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hproj_sub : U_Jᵀ * (S_JJ - hatS_JJ) * Utilde =
      U_Jᵀ * (S_JJ - hatS_JJ) * U_J * (U_Jᵀ * Utilde) +
        U_Jᵀ * (S_JJ - hatS_JJ) * ((1 - U_J * U_Jᵀ) * Utilde) := by
    calc U_Jᵀ * (S_JJ - hatS_JJ) * Utilde
        = U_Jᵀ * (S_JJ - hatS_JJ) * (U_J * U_Jᵀ * Utilde + (1 - U_J * U_Jᵀ) * Utilde) := by
            rw [← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]
      _ = U_Jᵀ * (S_JJ - hatS_JJ) * U_J * (U_Jᵀ * Utilde) +
            U_Jᵀ * (S_JJ - hatS_JJ) * ((1 - U_J * U_Jᵀ) * Utilde) := by
            rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
  have hsin_le : Matrix.spectralNorm ((1 - U_J * U_Jᵀ) * Utilde) ≤
      8 * spectralConcRadius K S J n / (eigenval S (k - 1) - eigenval S k) :=
    (spectralNorm_one_sub_mul_le_proj_sub hUJ_orth hUtilde_orth).trans hdk_ω
  have hE_norm : Matrix.spectralNorm (S_JJ - hatS_JJ) ≤ spectralConcRadius K S J n := by
    rw [Matrix.spectralNorm_sub_rev]
    have hsub : hatS_JJ - S_JJ = (hatS - S).submatrix Subtype.val Subtype.val := by
      ext i j; simp [hatS_JJ, S_JJ]
    rwa [hsub]
  have hterm2_spec :
      Matrix.spectralNorm (U_Jᵀ * (S_JJ - hatS_JJ) * ((1 - U_J * U_Jᵀ) * Utilde)) ≤
        48 * specConcConst K ^ 2 * eigenval S 0 ^ 2 / (eigenval S (k - 1) - eigenval S k) *
          ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) := by
    have hsubm : Matrix.spectralNorm (U_Jᵀ * (S_JJ - hatS_JJ) * ((1 - U_J * U_Jᵀ) * Utilde)) ≤
        Matrix.spectralNorm (S_JJ - hatS_JJ) * Matrix.spectralNorm ((1 - U_J * U_Jᵀ) * Utilde) := by
      have hUJT_le : Matrix.spectralNorm U_Jᵀ ≤ 1 := by
        simpa [Matrix.spectralNorm_transpose] using hUJ_orth.spectralNorm_le_one
      have h1 : Matrix.spectralNorm (U_Jᵀ * (S_JJ - hatS_JJ)) ≤
          Matrix.spectralNorm (S_JJ - hatS_JJ) :=
        (Matrix.spectralNorm_mul_le _ _).trans <|
          (mul_le_mul_of_nonneg_right hUJT_le (Matrix.spectralNorm_nonneg _)).trans_eq (one_mul _)
      exact (Matrix.spectralNorm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right h1 (Matrix.spectralNorm_nonneg _))
    have hsq6 := sq_sqrt_div_add_sqrt_log_div_le (hk1.trans hks) hp hn
    have hrad_nn : 0 ≤ spectralConcRadius K S J n :=
      (Matrix.spectralNorm_nonneg _).trans hconc
    calc Matrix.spectralNorm (U_Jᵀ * (S_JJ - hatS_JJ) * ((1 - U_J * U_Jᵀ) * Utilde))
        ≤ Matrix.spectralNorm (S_JJ - hatS_JJ) *
            Matrix.spectralNorm ((1 - U_J * U_Jᵀ) * Utilde) := hsubm
      _ ≤ spectralConcRadius K S J n *
            (8 * spectralConcRadius K S J n / (eigenval S (k - 1) - eigenval S k)) :=
          mul_le_mul hE_norm hsin_le (Matrix.spectralNorm_nonneg _) (by positivity)
      _ = (8 * specConcConst K ^ 2 * eigenval S 0 ^ 2 / (eigenval S (k - 1) - eigenval S k)) *
            (Real.sqrt ((J.card : ℝ) / (n : ℝ)) +
              Real.sqrt (Real.log (p : ℝ) / (n : ℝ))) ^ 2 := by
          rw [spectralConcRadius_def]; ring
      _ ≤ (8 * specConcConst K ^ 2 * eigenval S 0 ^ 2 / (eigenval S (k - 1) - eigenval S k)) *
            (6 * ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hsq6 (by positivity)
      _ = 48 * specConcConst K ^ 2 * eigenval S 0 ^ 2 / (eigenval S (k - 1) - eigenval S k) *
            ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) := by ring
  have hmat_id : U_Jᵀ * (S_JJ - hatS_JJ) * U_J =
      -((CFC.sqrt S * U)ᵀ * Ymat * (CFC.sqrt S * U)) := by
    have hhat_sub : S_JJ - hatS_JJ =
        (-(CFC.sqrt S * Ymat * CFC.sqrt S)).submatrix (Subtype.val : J → Fin p)
          (Subtype.val : J → Fin p) := by
      have hsub : S - hatS = -(CFC.sqrt S * Ymat * CFC.sqrt S) := by
        rw [← neg_sub hatS S, hhat_eq]
      rw [← hsub]; rfl
    have hsqrt_tr : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
    rw [hhat_sub, restrictRows_transpose_mul_submatrix_mul hU.2.2, Matrix.mul_neg, Matrix.neg_mul]
    congr 1; rw [Matrix.transpose_mul, hsqrt_tr]; simp only [Matrix.mul_assoc]
  have hterm1_spec :
      Matrix.spectralNorm (U_Jᵀ * (S_JJ - hatS_JJ) * U_J * (U_Jᵀ * Utilde)) ≤
        3 * bilinConcConst * K ^ 2 * (k : ℝ) * eigenval S 0 *
          Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) := by
    have hnorm_U : Matrix.spectralNorm (U_Jᵀ * Utilde) ≤ 1 :=
      (Matrix.spectralNorm_mul_le _ _).trans <|
        (mul_le_mul (by simpa [Matrix.spectralNorm_transpose] using hUJ_orth.spectralNorm_le_one)
          hUtilde_orth.spectralNorm_le_one (Matrix.spectralNorm_nonneg _) zero_le_one).trans_eq
          (mul_one 1)
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := by linarith [half_le_log_of_two_le hp]
    have hsqrt7_le : Real.sqrt (7 * Real.log (p : ℝ) / (n : ℝ)) ≤
        3 * Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) := by
      calc Real.sqrt (7 * Real.log (p : ℝ) / (n : ℝ))
          ≤ Real.sqrt (9 * (Real.log (p : ℝ) / (n : ℝ))) :=
            Real.sqrt_le_sqrt (by rw [mul_div_assoc']; gcongr; norm_num)
        _ = 3 * Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) := by
            rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
    have hbilin_nn : 0 ≤ 3 * bilinConcConst * K ^ 2 * eigenval S 0 *
        Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) := by
      rw [bilinConcConst_def]; positivity
    have hmax : maxEntryNorm (U_Jᵀ * (S_JJ - hatS_JJ) * U_J) ≤
        3 * bilinConcConst * K ^ 2 * eigenval S 0 *
          Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) :=
      (maxEntryNorm_le_iff _ hbilin_nn).mpr fun i j ↦ by
        rw [hmat_id, Matrix.neg_apply, abs_neg]
        refine (hbilin i j).trans ?_
        calc bilinConcConst * K ^ 2 * eigenval S 0 * Real.sqrt (7 * Real.log (p : ℝ) / (n : ℝ))
            ≤ bilinConcConst * K ^ 2 * eigenval S 0 *
                (3 * Real.sqrt (Real.log (p : ℝ) / (n : ℝ))) :=
              mul_le_mul_of_nonneg_left hsqrt7_le (by rw [bilinConcConst_def]; positivity)
          _ = 3 * bilinConcConst * K ^ 2 * eigenval S 0 *
                Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) := by ring
    have hnorm_mid : Matrix.spectralNorm (U_Jᵀ * (S_JJ - hatS_JJ) * U_J) ≤
        3 * bilinConcConst * K ^ 2 * (k : ℝ) * eigenval S 0 *
          Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) := by
      refine (spectralNorm_le_frobeniusNorm _).trans <|
        (frobeniusNorm_le_card_mul_maxEntryNorm _).trans ?_
      rw [Fintype.card_fin]
      exact (mul_le_mul_of_nonneg_left hmax hk_pos.le).trans_eq (by ring)
    exact (Matrix.spectralNorm_mul_le _ _).trans <|
      (mul_le_mul_of_nonneg_left hnorm_U (Matrix.spectralNorm_nonneg _)).trans
        ((mul_one _).trans_le hnorm_mid)
  have htot_spec :
      Matrix.spectralNorm (Lam * U_Jᵀ * Utilde - U_Jᵀ * Utilde * tildeLam) ≤
        48 * specConcConst K ^ 2 * eigenval S 0 ^ 2 / (eigenval S (k - 1) - eigenval S k) *
          ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) +
        3 * bilinConcConst * K ^ 2 * (k : ℝ) * eigenval S 0 *
          Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) := by
    rw [hdiff_id, hproj_sub]
    exact (Matrix.spectralNorm_add_le _ _).trans
      ((add_le_add hterm1_spec hterm2_spec).trans_eq (add_comm _ _))
  have hprod_le : (U_J * (Lam * U_Jᵀ * Utilde - U_Jᵀ * Utilde * tildeLam) *
        tildeLam⁻¹).maxRowEuclideanNorm ≤
      U.maxRowEuclideanNorm *
        (Matrix.spectralNorm (Lam * U_Jᵀ * Utilde - U_Jᵀ * Utilde * tildeLam) *
          (eigenval S (k - 1) / 4)⁻¹) := by
    calc (U_J * (Lam * U_Jᵀ * Utilde - U_Jᵀ * Utilde * tildeLam) *
            tildeLam⁻¹).maxRowEuclideanNorm
        ≤ (U_J * (Lam * U_Jᵀ * Utilde - U_Jᵀ * Utilde * tildeLam)).maxRowEuclideanNorm *
            Matrix.spectralNorm tildeLam⁻¹ := maxRowEuclideanNorm_mul_le _ _
      _ ≤ (U_J.maxRowEuclideanNorm *
            Matrix.spectralNorm (Lam * U_Jᵀ * Utilde - U_Jᵀ * Utilde * tildeLam)) *
            (eigenval S (k - 1) / 4)⁻¹ :=
          mul_le_mul (maxRowEuclideanNorm_mul_le _ _) htilde_inv_norm
            (Matrix.spectralNorm_nonneg _)
            (mul_nonneg U_J.maxRowEuclideanNorm_nonneg (Matrix.spectralNorm_nonneg _))
      _ = U.maxRowEuclideanNorm *
            (Matrix.spectralNorm (Lam * U_Jᵀ * Utilde - U_Jᵀ * Utilde * tildeLam) *
              (eigenval S (k - 1) / 4)⁻¹) := by
          rw [restrictRows_maxRowEuclideanNorm_eq hU, mul_assoc]
  refine hprod_le.trans <| (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right htot_spec (by positivity)) U.maxRowEuclideanNorm_nonneg).trans ?_
  rw [resBoundConstT1_def, errTerm1_def, reducedCondNum_def]
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := by linarith [half_le_log_of_two_le hp]
  have ha_nn : 0 ≤ (eigenval S 0 / eigenval S (k - 1) * eigenval S 0 /
      (eigenval S (k - 1) - eigenval S k)) *
      ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) * U.maxRowEuclideanNorm := by
    have := U.maxRowEuclideanNorm_nonneg; positivity
  have hb_nn : 0 ≤ eigenval S 0 / eigenval S (k - 1) * (k : ℝ) *
      Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) * U.maxRowEuclideanNorm := by
    have := U.maxRowEuclideanNorm_nonneg; positivity
  have heq1 : U.maxRowEuclideanNorm *
      (48 * specConcConst K ^ 2 * eigenval S 0 ^ 2 / (eigenval S (k - 1) - eigenval S k) *
        ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) * (eigenval S (k - 1) / 4)⁻¹) =
      192 * specConcConst K ^ 2 *
        ((eigenval S 0 / eigenval S (k - 1) * eigenval S 0 /
          (eigenval S (k - 1) - eigenval S k)) *
          ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) * U.maxRowEuclideanNorm) := by
    field_simp [hlamk_pos.ne', hgap_pos.ne']; ring
  have heq2 : U.maxRowEuclideanNorm *
      (3 * bilinConcConst * K ^ 2 * (k : ℝ) * eigenval S 0 *
        Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) * (eigenval S (k - 1) / 4)⁻¹) =
      12 * bilinConcConst * K ^ 2 *
        (eigenval S 0 / eigenval S (k - 1) * (k : ℝ) *
          Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) * U.maxRowEuclideanNorm) := by
    field_simp [hlamk_pos.ne']; ring
  have hK_bilin_nn : 0 ≤ 12 * bilinConcConst * K ^ 2 := by
    rw [bilinConcConst_def]; positivity
  have hK_spec_nn : 0 ≤ 192 * specConcConst K ^ 2 := by positivity
  calc U.maxRowEuclideanNorm *
        ((48 * specConcConst K ^ 2 * eigenval S 0 ^ 2 / (eigenval S (k - 1) - eigenval S k) *
          ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) +
          3 * bilinConcConst * K ^ 2 * (k : ℝ) * eigenval S 0 *
            Real.sqrt (Real.log (p : ℝ) / (n : ℝ))) *
          (eigenval S (k - 1) / 4)⁻¹)
      = U.maxRowEuclideanNorm *
          (48 * specConcConst K ^ 2 * eigenval S 0 ^ 2 / (eigenval S (k - 1) - eigenval S k) *
            ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) * (eigenval S (k - 1) / 4)⁻¹) +
        U.maxRowEuclideanNorm *
          (3 * bilinConcConst * K ^ 2 * (k : ℝ) * eigenval S 0 *
            Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) * (eigenval S (k - 1) / 4)⁻¹) := by ring
    _ = 192 * specConcConst K ^ 2 *
          ((eigenval S 0 / eigenval S (k - 1) * eigenval S 0 /
            (eigenval S (k - 1) - eigenval S k)) *
            ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) * U.maxRowEuclideanNorm) +
        12 * bilinConcConst * K ^ 2 *
          (eigenval S 0 / eigenval S (k - 1) * (k : ℝ) *
            Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) * U.maxRowEuclideanNorm) := by rw [heq1, heq2]
    _ ≤ (192 * specConcConst K ^ 2 + 12 * bilinConcConst * K ^ 2) *
          ((eigenval S 0 / eigenval S (k - 1) * eigenval S 0 /
            (eigenval S (k - 1) - eigenval S k)) *
            ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) * U.maxRowEuclideanNorm +
            eigenval S 0 / eigenval S (k - 1) * (k : ℝ) *
            Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) * U.maxRowEuclideanNorm) := by nlinarith

/-- Finite-sample high-probability $(2 \to \infty)$ bound on the first-order commutator residual
$T_1 = U_J (\Lambda U_J^\top \tilde U_J - U_J^\top \tilde U_J \tilde\Lambda)\tilde\Lambda^{-1}$:
under the finite-sample dimension, sub-Gaussian noise, and eigenvalue-gap conditions, there exists
a measurable failure event of probability at most $3 p^{-4}$ outside which
$\|T_1\|_{2 \to \infty} \le \mathrm{resBoundConstT1}(K)\,\mathcal{E}_1$. -/
theorem lem_T1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n p k : ℕ}
    {S : Matrix (Fin p) (Fin p) ℝ} {J : Finset (Fin p)} {U : Matrix (Fin p) (Fin k) ℝ}
    {Y : Fin n → Fin p → Ω → ℝ} {K ε : ℝ}
    (hdim : AssumptionDimensions n p k J.card)
    (hrand : AssumptionRandomness P K S J k U Y)
    (heig : AssumptionEigenvalues S k (spectralConcRadius K S J n) ε) :
    ∃ bad : Set Ω, MeasurableSet bad ∧ P.real bad ≤ 3 * ((p : ℝ) ^ 4)⁻¹ ∧
      ∀ ω ∉ bad,
        let U_J := restrictRows J U
        let hatS_JJ := (sampleCov S Y ω).submatrix
          (Subtype.val : J → Fin p) (Subtype.val : J → Fin p)
        let Lam := topEigenDiag S k
        let tildeLam := topEigenDiag hatS_JJ k
        (U_J * (Lam * U_Jᵀ * tildeUJ S Y J k ω - U_Jᵀ * tildeUJ S Y J k ω * tildeLam) *
            tildeLam⁻¹).maxRowEuclideanNorm ≤
          resBoundConstT1 K * errTerm1 S J n k U := by
  have : IsProbabilityMeasure P := hrand.2.isProbabilityMeasure
  have ⟨hn, hp, hk1, hks, hJn, hlogn⟩ := hdim
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := by linarith [half_le_log_of_two_le hp]
  let A_mat : Matrix (Fin k) (Fin p) ℝ := (CFC.sqrt S * U)ᵀ
  let α : ℝ := Real.sqrt (eigenval S 0)
  let L : ℝ := 7 * Real.log (p : ℝ)
  have hL_nn : 0 ≤ L := by dsimp only [L]; positivity
  have hLn_le : L ≤ 4 * (n : ℝ) := by dsimp only [L]; linarith
  have hS0_nn : 0 ≤ eigenval S 0 := eigenval_nonneg_of_posSemidef hrand.1.1 0
  have hA_rows : ∀ i : Fin k, ∑ u : Fin p, (A_mat i u) ^ 2 ≤ α ^ 2 := fun i ↦ by
    rw [row_l2_sq_sum_sqrt_mul_eigenframe hrand.1 i, show α ^ 2 = eigenval S 0 from
      Real.sq_sqrt hS0_nn]
    exact eigenval_antitone hrand.1.1 (Nat.zero_le i.val)
  have hAt_cols : ∀ j : Fin k, ∑ v : Fin p, (A_matᵀ v j) ^ 2 ≤ α ^ 2 := fun j ↦ by
    simpa [Matrix.transpose_apply] using hA_rows j
  have hdk := lem_dk hdim hrand heig
  have hbilin_ev := bilin_noiseSampleGram_concentration hn hrand.2 A_mat A_matᵀ
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hA_rows hAt_cols hL_nn hLn_le
  let bad₂ : Set Ω := {ω | ∃ i j : Fin k,
    bilinConcConst * K ^ 2 * α * α * Real.sqrt (L / (n : ℝ)) <
      |(A_mat * (noiseSampleGram Y ω - 1) * A_matᵀ : Matrix (Fin k) (Fin k) ℝ) i j|}
  refine ⟨spectralBadEvent K S Y J ∪ bad₂, hdk.1.union hbilin_ev.1, ?_, fun ω hω ↦ ?_⟩
  · have hunion := measureReal_union_le (μ := P) (spectralBadEvent K S Y J) bad₂
    have hk_le_p : k ≤ p := hks.trans (J.card_le_univ.trans_eq (Fintype.card_fin p))
    have h2 : P.real bad₂ ≤ ((p : ℝ) ^ 4)⁻¹ :=
      hbilin_ev.2.trans (by
        rw [Fintype.card_fin]; exact two_mul_card_mul_exp_neg_seven_log_le hp hk_le_p hk_le_p)
    linarith [hdk.2.1]
  · intro U_J hatS_JJ Lam tildeLam
    have hω1 : ω ∉ spectralBadEvent K S Y J := fun h ↦ hω (Or.inl h)
    have hω2 : ω ∉ bad₂ := fun h ↦ hω (Or.inr h)
    have hconc := notMem_spectralBadEvent_iff.mp hω1
    have hdk_ω := hdk.2.2 ω hω1
    rw [tildeUJ_def] at hdk_ω ⊢
    have hbilin : ∀ i j : Fin k,
        |(((CFC.sqrt S * U)ᵀ * (noiseSampleGram Y ω - 1) * (CFC.sqrt S * U) :
          Matrix (Fin k) (Fin k) ℝ) i j)| ≤
          bilinConcConst * K ^ 2 * eigenval S 0 * Real.sqrt (7 * Real.log (p : ℝ) / (n : ℝ)) :=
      fun i j ↦ by
        have hnot : ¬ bilinConcConst * K ^ 2 * α * α * Real.sqrt (L / (n : ℝ)) <
            |(A_mat * (noiseSampleGram Y ω - 1) * A_matᵀ : Matrix (Fin k) (Fin k) ℝ) i j| :=
          fun h ↦ hω2 ⟨i, j, h⟩
        have hαα : α * α = eigenval S 0 := by rw [← sq, Real.sq_sqrt hS0_nn]
        simpa only [A_mat, L, Matrix.transpose_transpose, mul_assoc (bilinConcConst * K ^ 2) α α,
          hαα] using not_lt.mp hnot
    exact lem_T1_deterministic hn hp hk1 hks hrand.1 (sampleCov_isHermitian S Y ω)
      (sampleCov_sub_eq_sqrt_mul_noiseSampleGram_sub_one hrand.1.1 Y ω) heig hconc hdk_ω hbilin

/-- Finite-sample high-probability $(2 \to \infty)$ bound on the quadratic Procrustes alignment
residual $T_2 = U_J (W_* - U_J^\top \tilde U_J)$: under the finite-sample dimension, sub-Gaussian
noise, and eigenvalue-gap conditions, `spectralBadEvent K S Y J` is measurable with probability at
most $2 p^{-4}$, and for every $\omega \notin \mathrm{spectralBadEvent}\,K\,\Sigma\,Y\,J$,
$\|T_2\|_{2 \to \infty} \le 384 C_K^2 \mathcal{E}_2$. -/
theorem lem_T2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n p k : ℕ}
    {S : Matrix (Fin p) (Fin p) ℝ} {J : Finset (Fin p)} {U : Matrix (Fin p) (Fin k) ℝ}
    {Y : Fin n → Fin p → Ω → ℝ} {K ε : ℝ}
    (hdim : AssumptionDimensions n p k J.card)
    (hrand : AssumptionRandomness P K S J k U Y)
    (heig : AssumptionEigenvalues S k (spectralConcRadius K S J n) ε) :
    MeasurableSet (spectralBadEvent K S Y J) ∧
      P.real (spectralBadEvent K S Y J) ≤ 2 * ((p : ℝ) ^ 4)⁻¹ ∧
      ∀ ω ∉ spectralBadEvent K S Y J,
        let U_J := restrictRows J U
        (U_J * (procrustesAligner U_J (tildeUJ S Y J k ω) -
            U_Jᵀ * tildeUJ S Y J k ω)).maxRowEuclideanNorm ≤
          384 * specConcConst K ^ 2 * errTerm2 S J n k U := by
  have ⟨hn, hp, hk1, hks, _, _⟩ := hdim
  have hdk := lem_dk hdim hrand heig
  refine ⟨hdk.1, hdk.2.1, fun ω hω ↦ ?_⟩
  intro U_J
  have hhat_herm := sampleCov_isHermitian S Y ω
  have hhatJJ_herm : ((sampleCov S Y ω).submatrix (Subtype.val : J → Fin p)
      (Subtype.val : J → Fin p)).IsHermitian := hhat_herm.submatrix Subtype.val
  have hUtilde_orth : (tildeUJ S Y J k ω).IsOrthonormalCols := by
    rw [tildeUJ_def]
    exact (isLeadingEigenframe_leadingEigenframe hhatJJ_herm
      (k := k) (by rw [Fintype.card_coe]; exact hks)).2.1
  have hUJ_orth : U_J.IsOrthonormalCols := restrictRows_isOrthonormalCols hrand.1
  have hproc := spectralNorm_procrustesAligner_sub_le hUJ_orth hUtilde_orth
  have hdk_ω := hdk.2.2 ω hω
  have hsq6 := sq_sqrt_div_add_sqrt_log_div_le (hk1.trans hks) hp hn
  have hdk_sq : Matrix.spectralNorm (U_J * U_Jᵀ - tildeUJ S Y J k ω * (tildeUJ S Y J k ω)ᵀ) ^ 2 ≤
      384 * specConcConst K ^ 2 *
        (eigenval S 0 ^ 2 / (eigenval S (k - 1) - eigenval S k) ^ 2 *
          ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ))) := by
    calc Matrix.spectralNorm (U_J * U_Jᵀ - tildeUJ S Y J k ω * (tildeUJ S Y J k ω)ᵀ) ^ 2
        ≤ (8 * spectralConcRadius K S J n / (eigenval S (k - 1) - eigenval S k)) ^ 2 :=
          pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hdk_ω 2
      _ = 64 * specConcConst K ^ 2 *
            (eigenval S 0 ^ 2 / (eigenval S (k - 1) - eigenval S k) ^ 2) *
            (Real.sqrt ((J.card : ℝ) / (n : ℝ)) +
              Real.sqrt (Real.log (p : ℝ) / (n : ℝ))) ^ 2 := by
          rw [spectralConcRadius_def, div_pow]; ring
      _ ≤ 64 * specConcConst K ^ 2 *
            (eigenval S 0 ^ 2 / (eigenval S (k - 1) - eigenval S k) ^ 2) *
            (6 * ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hsq6 (by positivity)
      _ = 384 * specConcConst K ^ 2 *
            (eigenval S 0 ^ 2 / (eigenval S (k - 1) - eigenval S k) ^ 2 *
              ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ))) := by ring
  calc (U_J * (procrustesAligner U_J (tildeUJ S Y J k ω) -
          U_Jᵀ * tildeUJ S Y J k ω)).maxRowEuclideanNorm
      ≤ U_J.maxRowEuclideanNorm *
          Matrix.spectralNorm (procrustesAligner U_J (tildeUJ S Y J k ω) -
            U_Jᵀ * tildeUJ S Y J k ω) :=
        maxRowEuclideanNorm_mul_le _ _
    _ ≤ U.maxRowEuclideanNorm *
          Matrix.spectralNorm (U_J * U_Jᵀ - tildeUJ S Y J k ω * (tildeUJ S Y J k ω)ᵀ) ^ 2 := by
        dsimp only [U_J]
        rw [restrictRows_maxRowEuclideanNorm_eq hrand.1]
        exact mul_le_mul_of_nonneg_left hproc U.maxRowEuclideanNorm_nonneg
    _ ≤ U.maxRowEuclideanNorm * (384 * specConcConst K ^ 2 *
          (eigenval S 0 ^ 2 / (eigenval S (k - 1) - eigenval S k) ^ 2 *
            ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left hdk_sq U.maxRowEuclideanNorm_nonneg
    _ = 384 * specConcConst K ^ 2 * errTerm2 S J n k U := by rw [errTerm2_def]; ring

end ResidualBoundsT1AndT2

end Papers.arxiv_2202_04061

end
