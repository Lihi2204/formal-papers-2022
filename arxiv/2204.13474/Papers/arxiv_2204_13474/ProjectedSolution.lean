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
# Weighted pHDMD Projected Solution, Problem Comparison, and Toy Counterexample

Formalizes Sections 3.3, 3.4, and 4.0 of Riccardo Morandin, Jonas Nicodemus, and Benjamin Unger,
*Port-Hamiltonian dynamic mode decomposition* (`arXiv:2204.13474v2`):
1. Weighted pHDMD problem (`Papers.arxiv_2204_13474.IsWeightedPHDMDMin`),
   `(T * Tᵀ)`-weighted Frobenius bridges, and exact diagonal and midpoint discrete power-balance
   identities.
2. Gillis–Sharma `(Skew, PosSemidef)` bridges, blocks `Papers.arxiv_2204_13474.projPHDMDZ1` /
   `Papers.arxiv_2204_13474.projPHDMDZ2`, minimizers `Papers.arxiv_2204_13474.projPHDMDSkewSol`
   / `Papers.arxiv_2204_13474.projPHDMDPSDSol`, `Matrix.IsBlockSVD` bridge, residual splitting,
   minimizer characterization, spectral and diagonal optimal-value formulas, Remark 3.8 vanishing
   corollaries, Pythagorean minimum-norm uniqueness, and universal
   `Papers.arxiv_2204_13474.existsUnique_minNorm_isWeightedPHDMDMin`.
3. Academic $2 \times 2$ toy example (`Papers.arxiv_2204_13474.toyZ`,
   `Papers.arxiv_2204_13474.toyT`, `Papers.arxiv_2204_13474.toyJStar`,
   `Papers.arxiv_2204_13474.toyRStar`, `Papers.arxiv_2204_13474.toyXi`), eigendecomposition,
   unique optimality, and norm `2`.
4. Full-row-rank pseudoinverse bound and `Fin 2` counterexample, four-block unweighted residual
   identity, `(2, 1)`-modified skew matrix `Papers.arxiv_2204_13474.projPHDMDSkewMod`, repaired
   iterate residual `√(41 / 20) < √(5 / 2)` refuting `√(200 / 105)`, relative residuals,
   continuous-time LTI transfer function and $\mathcal{H}_2$ / $\mathcal{H}_\infty$ error norms,
   and `Fin 2` witnesses.

## Main declarations

- `IsWeightedPHDMDMin`, `weightedPHDMD_residual_weightedFrobNorm`,
  `weightedPHDMD_diag_power_balance`, `weightedPHDMD_diag_midpoint_power_balance`,
  `skewAndSpsdFit_minimizer_iff`, `skewAndSpsdFit_optimal_norm_sq`, `projPHDMDZ1`, `projPHDMDZ2`,
  `projPHDMDSkewSol`, `projPHDMDPSDSol`, `transpose_projPHDMDSkewSol`,
  `posSemidef_projPHDMDPSDSol`, `projPHDMD_isBlockSVD_skinny_bridge`,
  `projPHDMD_residual_norm_sq_split`, `projPHDMD_isWeightedPHDMDMin_iff`,
  `isWeightedPHDMDMin_projPHDMDSol`, `projPHDMD_optimal_norm_sq_posSemidefProj`,
  `projPHDMD_optimal_norm_sq_eigenvalues₀`, `projPHDMD_diagonal_optimal_norm_sq_eigenvalues₀`,
  `projPHDMD_optimal_norm_sq_of_isEmpty_compl`,
  `projPHDMD_optimal_norm_sq_of_neg_symPart_posSemidef`,
  `projPHDMD_skew_pythagorean_and_minNorm`, `projPHDMD_psd_pythagorean_and_minNorm`,
  `projPHDMD_diagonal_minimizer_and_minNorm`, `existsUnique_minNorm_isWeightedPHDMDMin`.
- `toyZ`, `toyT`, `toyJStar`, `toyRStar`, `toyXi`, `toyZ1_eq`, `toyZ1_symPart_eq`,
  `toyZ1_skewPart_eq`, `toyXi_mem_orthogonalGroup`, `toyZ1_symPart_eigendecomp`,
  `projPHDMDSkewSol_toy_eq`, `projPHDMDPSDSol_toy_eq`, `isWeightedPHDMDMin_toy_iff`,
  `toy_weighted_residual_eq`, `toy_weighted_optimal_norm_eq`.
- `frobenius_norm_sub_le_pinv_mul_weighted`, `projPHDMD_pinv_norm_pos_of_rank_eq_card`,
  `exists_pos_frobenius_norm_sub_le_weighted`, `not_exists_correlation_bound_of_rank_lt_fin_two`,
  `projPHDMD_unweighted_norm_sq_blocks`, `projPHDMDSkewMod`, `transpose_projPHDMDSkewMod`,
  `isWeightedPHDMDMin_projPHDMDSkewMod`, `projPHDMDSkewMod_unweighted_norm_sq_improvement`,
  `toyJIter1`, `toy_unweighted_norm_star_eq`, `toy_isSkewProcrustesMin_iter1`,
  `toy_unweighted_norm_iter1_eq`, `toy_unweighted_norm_iter1_lt_star`,
  `toy_unweighted_norm_iter1_ne_erratum`, `phDMDRelStepChange`, `phDMDRelCost`,
  `phDMDWeightedRelCost`, `phDMDRelStepChange_eq_zero_iff`, `phDMDRelCost_eq_zero_iff`,
  `phDMDWeightedRelCost_eq_zero_iff`, `phDMDRelCost_le_iff`, `phDMDWeightedRelCost_le_iff`,
  `phDMDRelCost_le_pinv_mul_weightedRelCost`, `ltiTransferFunc`, `transferFuncH2Norm`,
  `transferFuncH2Norm_nonneg`, `transferFuncH2Norm_zero`, `transferFuncHInfNorm`,
  `transferFuncHInfNorm_nonneg`, `transferFuncHInfNorm_zero`,
  `frobenius_norm_le_transferFuncHInfNorm`, `isWeightedPHDMDMin_witness_fin_two`,
  `not_isWeightedPHDMDMin_witness_fin_two`.

## Source correspondence

- `MorNU22.tex`: `\label{subsec:pHDMD:modifiedProblem}`, `\label{eq:projOptimization}` (522–553);
  `\label{lem:skewAndSpsdFit}`, `\label{eqn:skewAndSpsdFit}` (635–643);
  `\label{thm:projectedApproach}`,
  Remark 3.8 (554–580, 645–718); `\label{ex:toyExample:projected}`,
  `\label{eqn:exToy:minimizers}` (583–632); `\label{subsec:relationPhDMDvsProjected}`,
  `\label{sec:numerics}` (720–820).

## Formalization notes

- **`MorNU22.tex`, Example 3.12 (`\label{ex:toyExample:projected:counterexample}`, line 798)**:
  writes $\sqrt{200/105}$; the residual has exact norm $\sqrt{41/20} < \sqrt{5/2}$
  (`toy_unweighted_norm_iter1_eq`, `toy_unweighted_norm_iter1_lt_star`,
  `toy_unweighted_norm_iter1_ne_erratum`).
- **`MorNU22.tex`, Section 3.3 (lines 525 & 555)**: line 525 writes $\mathcal{T}^\top\mathcal{T}$
  where $\|E\|_{\mathcal{T}\mathcal{T}^\top} = \|\mathcal{T}^\top E\|_{\mathrm{F}}$ uses
  $\Omega = \mathcal{T}\mathcal{T}^\top$; line 555 omits explicit symmetry of
  $\Sigma_1 = \mathrm{diag}(\sigma_1, \dots, \sigma_r)$ (`S₁.IsSymm`).
-/

public section

namespace Papers.arxiv_2204_13474

open Matrix MeasureTheory
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

section PrivateHelpers

private lemma frobenius_norm_sq_real {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
private lemma frobenius_norm_sq_trace_real {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial]
private lemma frobenius_norm_sq_trace_mul_transpose_real {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (A * Aᵀ).trace := by
  rw [frobenius_norm_sq_trace_real, trace_mul_comm]
private lemma dotProduct_mulVec_skew_zero {k : Type*} [Fintype k] {J : Matrix k k ℝ}
    (hJ : Jᵀ = -J) (v : k → ℝ) : v ⬝ᵥ (J *ᵥ v) = 0 := by
  have h1 : v ⬝ᵥ (J *ᵥ v) = -(v ⬝ᵥ (J *ᵥ v)) := by
    calc v ⬝ᵥ (J *ᵥ v) = (Jᵀ *ᵥ v) ⬝ᵥ v := by rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = -(v ⬝ᵥ (J *ᵥ v)) := by rw [hJ, neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith
private lemma transpose_inv_of_isSymm {r : Type*} [Fintype r] [DecidableEq r]
    {S₁ : Matrix r r ℝ} (hS : S₁.IsSymm) : (S₁⁻¹)ᵀ = S₁⁻¹ := by rw [transpose_nonsing_inv, hS.eq]
private lemma isUnit_diagonal_of_ne_zero {r : Type*} [Fintype r] [DecidableEq r]
    {d : r → ℝ} (hd : ∀ i, d i ≠ 0) : IsUnit (diagonal d) := by
  rw [isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i
private lemma isUnit_diagonal_of_pos {r : Type*} [Fintype r] [DecidableEq r]
    {d : r → ℝ} (hd : ∀ i, 0 < d i) : IsUnit (diagonal d) :=
  isUnit_diagonal_of_ne_zero fun i ↦ (hd i).ne'
private lemma inv_diagonal_of_pos {r : Type*} [Fintype r] [DecidableEq r]
    {d : r → ℝ} (hd : ∀ i, 0 < d i) : (diagonal d)⁻¹ = diagonal d⁻¹ := by
  have hdet : IsUnit (diagonal d).det := (isUnit_iff_isUnit_det _).mp (isUnit_diagonal_of_pos hd)
  have hmul : diagonal d * diagonal d⁻¹ = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hd i).ne'
  calc (diagonal d)⁻¹ = ((diagonal d)⁻¹ * diagonal d) * diagonal d⁻¹ := by
        rw [Matrix.mul_assoc, hmul, Matrix.mul_one]
    _ = diagonal d⁻¹ := by rw [nonsing_inv_mul _ hdet, Matrix.one_mul]
private lemma transpose_reindex_fromBlocks_real {a₁ a₂ b₁ b₂ a b : Type*}
    (e₁ : a₁ ⊕ a₂ ≃ a) (e₂ : b₁ ⊕ b₂ ≃ b) (A₁₁ : Matrix a₁ b₁ ℝ) (A₁₂ : Matrix a₁ b₂ ℝ)
    (A₂₁ : Matrix a₂ b₁ ℝ) (A₂₂ : Matrix a₂ b₂ ℝ) :
    (reindex e₁ e₂ (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂))ᵀ =
      reindex e₂ e₁ (fromBlocks A₁₁ᵀ A₂₁ᵀ A₁₂ᵀ A₂₂ᵀ) := by
  ext i j; rcases hi : e₂.symm i with i₁ | i₂ <;> rcases hj : e₁.symm j with j₁ | j₂ <;>
    simp [hi, hj]

end PrivateHelpers

/-! ### 1. Weighted pHDMD Problem and Power-Balance Diagonal Identity -/

section WeightedPHDMDProblem
section WeightedDefs
variable {q k : Type*} [Fintype q] [Fintype k]
/-- **Weighted port-Hamiltonian Dynamic Mode Decomposition minimizer predicate**. -/
def IsWeightedPHDMDMin (Z T : Matrix q k ℝ) (J R : Matrix q q ℝ) : Prop :=
  Jᵀ = -J ∧ R.PosSemidef ∧ ∀ J' R' : Matrix q q ℝ, J'ᵀ = -J' → R'.PosSemidef →
    ‖Tᵀ * (Z - (J - R) * T)‖ ≤ ‖Tᵀ * (Z - (J' - R') * T)‖
theorem isWeightedPHDMDMin_def (Z T : Matrix q k ℝ) (J R : Matrix q q ℝ) :
    IsWeightedPHDMDMin Z T J R ↔ Jᵀ = -J ∧ R.PosSemidef ∧
      ∀ J' R' : Matrix q q ℝ, J'ᵀ = -J' → R'.PosSemidef →
        ‖Tᵀ * (Z - (J - R) * T)‖ ≤ ‖Tᵀ * (Z - (J' - R') * T)‖ := Iff.rfl
@[simp, grind =] theorem isWeightedPHDMDMin_iff {Z T : Matrix q k ℝ} {J R : Matrix q q ℝ} :
    IsWeightedPHDMDMin Z T J R ↔ Jᵀ = -J ∧ R.PosSemidef ∧
      ∀ J' R' : Matrix q q ℝ, J'ᵀ = -J' → R'.PosSemidef →
        ‖Tᵀ * (Z - (J - R) * T)‖ ≤ ‖Tᵀ * (Z - (J' - R') * T)‖ := Iff.rfl
private lemma isWeightedPHDMDMin_iff_sub {Z T : Matrix q k ℝ} {J R : Matrix q q ℝ} :
    IsWeightedPHDMDMin Z T J R ↔ Jᵀ = -J ∧ R.PosSemidef ∧
      ∀ J' R' : Matrix q q ℝ, J'ᵀ = -J' → R'.PosSemidef →
        ‖Tᵀ * Z - Tᵀ * (J - R) * T‖ ≤ ‖Tᵀ * Z - Tᵀ * (J' - R') * T‖ := by
  simp only [isWeightedPHDMDMin_iff, Matrix.mul_sub, ← Matrix.mul_assoc]
/-- Exact bridge from the weighted pHDMD residual norm to `WeightedStiefel.weightedFrobNorm`. -/
theorem weightedPHDMD_residual_weightedFrobNorm (Z T : Matrix q k ℝ) (J R : Matrix q q ℝ) :
    WeightedStiefel.weightedFrobNorm (T * Tᵀ) (Z - (J - R) * T) = ‖Tᵀ * (Z - (J - R) * T)‖ :=
  weightedFrobNorm_mul_transpose_self T (Z - (J - R) * T)
/-- Equivalence of `IsWeightedPHDMDMin` with `WeightedStiefel.weightedFrobNorm (T * Tᵀ)`. -/
theorem isWeightedPHDMDMin_iff_weightedFrobNorm {Z T : Matrix q k ℝ} {J R : Matrix q q ℝ} :
    IsWeightedPHDMDMin Z T J R ↔ Jᵀ = -J ∧ R.PosSemidef ∧
      ∀ J' R' : Matrix q q ℝ, J'ᵀ = -J' → R'.PosSemidef →
        WeightedStiefel.weightedFrobNorm (T * Tᵀ) (Z - (J - R) * T) ≤
          WeightedStiefel.weightedFrobNorm (T * Tᵀ) (Z - (J' - R') * T) := by
  simp only [isWeightedPHDMDMin_iff, weightedFrobNorm_mul_transpose_self]
end WeightedDefs
/-- **Power-balance diagonal identity for the weighted pHDMD residual matrix**. -/
theorem weightedPHDMD_diag_power_balance {n m k : Type*} [Fintype n] [Fintype m]
    (X_dot X_hat : Matrix n k ℝ) (U_hat Y_hat : Matrix m k ℝ) (H : Matrix n n ℝ)
    {J : Matrix (n ⊕ m) (n ⊕ m) ℝ} (R : Matrix (n ⊕ m) (n ⊕ m) ℝ) (hJ : Jᵀ = -J) (i : k) :
    let Z := Matrix.fromRows (H * X_dot) (-Y_hat); let T := Matrix.fromRows X_hat U_hat
    (Tᵀ * (Z - (J - R) * T)) i i = (fun a ↦ X_hat a i) ⬝ᵥ (H *ᵥ fun a ↦ X_dot a i) -
      (fun b ↦ U_hat b i) ⬝ᵥ (fun b ↦ Y_hat b i) + (fun c ↦ T c i) ⬝ᵥ (R *ᵥ fun c ↦ T c i) := by
  intro Z T; set t : n ⊕ m → ℝ := fun c ↦ T c i; set z : n ⊕ m → ℝ := fun c ↦ Z c i
  have hcol_mul (M : Matrix (n ⊕ m) (n ⊕ m) ℝ) : (fun c ↦ (M * T) c i) = M *ᵥ t := rfl
  have hentry : (Tᵀ * (Z - (J - R) * T)) i i = t ⬝ᵥ z - t ⬝ᵥ (J *ᵥ t) + t ⬝ᵥ (R *ᵥ t) := by
    have hraw : (Tᵀ * (Z - (J - R) * T)) i i = t ⬝ᵥ (z - (J - R) *ᵥ t) := by
      simp only [Matrix.mul_apply, transpose_apply, Matrix.sub_apply, dotProduct, Pi.sub_apply,
        t, z, ← hcol_mul (J - R)]
    rw [hraw, sub_mulVec, dotProduct_sub, dotProduct_sub]; ring
  have htz : t ⬝ᵥ z = (fun a ↦ X_hat a i) ⬝ᵥ (H *ᵥ fun a ↦ X_dot a i) -
      (fun b ↦ U_hat b i) ⬝ᵥ (fun b ↦ Y_hat b i) := by
    simp only [t, z, T, Z, dotProduct, Fintype.sum_sum_type, fromRows_apply_inl, fromRows_apply_inr,
      Matrix.mul_apply, Matrix.neg_apply, mulVec, mul_neg, Finset.sum_neg_distrib]; rfl
  rw [hentry, dotProduct_mulVec_skew_zero hJ t, sub_zero, htz]
/-- **Midpoint discrete power-balance specialization of the weighted pHDMD diagonal**. -/
theorem weightedPHDMD_diag_midpoint_power_balance {n m k : Type*} [Fintype n] [Fintype m]
    {X_dot X_hat : Matrix n k ℝ} {U_hat Y_hat : Matrix m k ℝ} {H : Matrix n n ℝ} (hH : H.IsSymm)
    {J : Matrix (n ⊕ m) (n ⊕ m) ℝ} (R : Matrix (n ⊕ m) (n ⊕ m) ℝ) (hJ : Jᵀ = -J)
    (δt : ℝ) (x₀ x₁ : n → ℝ) (u₀ u₁ y₀ y₁ : m → ℝ) (i : k)
    (hX_dot : (fun a ↦ X_dot a i) = (1 / δt) • (x₁ - x₀))
    (hX_hat : (fun a ↦ X_hat a i) = (1 / 2 : ℝ) • (x₁ + x₀))
    (hU_hat : (fun b ↦ U_hat b i) = (1 / 2 : ℝ) • (u₁ + u₀))
    (hY_hat : (fun b ↦ Y_hat b i) = (1 / 2 : ℝ) • (y₁ + y₀)) :
    let Z := Matrix.fromRows (H * X_dot) (-Y_hat); let T := Matrix.fromRows X_hat U_hat
    let z_mid := Sum.elim ((1 / 2 : ℝ) • (x₁ + x₀)) ((1 / 2 : ℝ) • (u₁ + u₀))
    (Tᵀ * (Z - (J - R) * T)) i i = (1 / δt) * (quadHamiltonian H x₁ - quadHamiltonian H x₀) -
      ((1 / 2 : ℝ) • (y₁ + y₀)) ⬝ᵥ ((1 / 2 : ℝ) • (u₁ + u₀)) + z_mid ⬝ᵥ (R *ᵥ z_mid) := by
  intro Z T z_mid
  have hcolT : (fun c ↦ T c i) = z_mid := by
    ext (a | b); exacts [congrFun hX_hat a, congrFun hU_hat b]
  rw [weightedPHDMD_diag_power_balance X_dot X_hat U_hat Y_hat H R hJ i, hX_hat, hX_dot, hU_hat,
    hY_hat, hcolT, ← midpoint_quadHamiltonian_diff_eq hH δt x₀ x₁,
    dotProduct_comm ((1 / 2 : ℝ) • (u₁ + u₀)) ((1 / 2 : ℝ) • (y₁ + y₀))]
end WeightedPHDMDProblem

/-! ### 2. Gillis–Sharma Splitting Bridge and Skinny-SVD Projected Solution -/

section ProjectedApproach
/-- **Gillis–Sharma `(Skew, PosSemidef)` Frobenius fit characterization**. -/
theorem skewAndSpsdFit_minimizer_iff {r : Type*} [Fintype r] [DecidableEq r]
    (Z J R : Matrix r r ℝ) :
    (Jᵀ = -J ∧ R.PosSemidef ∧ ∀ J' R' : Matrix r r ℝ, J'ᵀ = -J' → R'.PosSemidef →
      ‖Z - (J - R)‖ ≤ ‖Z - (J' - R')‖) ↔ J = Z.skewPart ∧ R = (-Z).posSemidefProj :=
  ⟨fun ⟨hJ, hR, hmin⟩ ↦
    (Matrix.forall_frobenius_norm_sub_skew_sub_posSemidef_le_iff Z hJ hR).mp hmin,
    by rintro ⟨rfl, rfl⟩; exact ⟨Matrix.transpose_skewPart Z, Matrix.posSemidef_posSemidefProj (-Z),
      fun _ _ hJ' hR' ↦ Matrix.frobenius_norm_sub_skewPart_sub_posSemidefProj_neg_le Z hJ' hR'⟩⟩
/-- **Optimal residual norm for `(Skew, PosSemidef)` matrix approximation**. -/
theorem skewAndSpsdFit_optimal_norm_sq {r : Type*} [Fintype r] [DecidableEq r]
    (Z : Matrix r r ℝ) : ‖Z - (Z.skewPart - (-Z).posSemidefProj)‖ ^ 2 = ‖Z.posSemidefProj‖ ^ 2 ∧
      ‖Z - (Z.skewPart - (-Z).posSemidefProj)‖ ^ 2 = ∑ i : Fin (Fintype.card r),
        (max ((Matrix.isHermitian_symPart Z).eigenvalues₀ i) 0) ^ 2 :=
  ⟨by rw [Matrix.sub_skewPart_sub_posSemidefProj_neg],
    Matrix.frobenius_norm_sq_sub_skewPart_sub_posSemidefProj_neg Z⟩
/-- Active projected data matrix $\widetilde{\mathcal{Z}}_1 = \Sigma_1 V_1^\top Z W_1$. -/
def projPHDMDZ1 {q r k : Type*} [Fintype q] [Fintype r] [Fintype k]
    (V₁ : Matrix q r ℝ) (S₁ : Matrix r r ℝ) (W₁ : Matrix k r ℝ) (Z : Matrix q k ℝ) :
    Matrix r r ℝ := S₁ * V₁ᵀ * Z * W₁
theorem projPHDMDZ1_def {q r k : Type*} [Fintype q] [Fintype r] [Fintype k]
    (V₁ : Matrix q r ℝ) (S₁ : Matrix r r ℝ) (W₁ : Matrix k r ℝ) (Z : Matrix q k ℝ) :
    projPHDMDZ1 V₁ S₁ W₁ Z = S₁ * V₁ᵀ * Z * W₁ := by rfl
/-- Complementary projected data matrix $\widetilde{\mathcal{Z}}_2 = \Sigma_1 V_1^\top Z W_2$. -/
def projPHDMDZ2 {q r k m₂ : Type*} [Fintype q] [Fintype r] [Fintype k]
    (V₁ : Matrix q r ℝ) (S₁ : Matrix r r ℝ) (W₂ : Matrix k m₂ ℝ) (Z : Matrix q k ℝ) :
    Matrix r m₂ ℝ := S₁ * V₁ᵀ * Z * W₂
theorem projPHDMDZ2_def {q r k m₂ : Type*} [Fintype q] [Fintype r] [Fintype k]
    (V₁ : Matrix q r ℝ) (S₁ : Matrix r r ℝ) (W₂ : Matrix k m₂ ℝ) (Z : Matrix q k ℝ) :
    projPHDMDZ2 V₁ S₁ W₂ Z = S₁ * V₁ᵀ * Z * W₂ := by rfl

section SkinnyCore
variable {q r k : Type*} [Fintype q] [Fintype r] [DecidableEq r] [Fintype k]
/-- Closed-form minimum-norm skew-symmetric solution $\widetilde{\mathcal{J}}^\star$. -/
noncomputable def projPHDMDSkewSol (V₁ : Matrix q r ℝ) (S₁ : Matrix r r ℝ) (W₁ : Matrix k r ℝ)
    (Z : Matrix q k ℝ) : Matrix q q ℝ :=
  V₁ * S₁⁻¹ * (projPHDMDZ1 V₁ S₁ W₁ Z).skewPart * S₁⁻¹ * V₁ᵀ
theorem projPHDMDSkewSol_def (V₁ : Matrix q r ℝ) (S₁ : Matrix r r ℝ) (W₁ : Matrix k r ℝ)
    (Z : Matrix q k ℝ) : projPHDMDSkewSol V₁ S₁ W₁ Z =
      V₁ * S₁⁻¹ * (projPHDMDZ1 V₁ S₁ W₁ Z).skewPart * S₁⁻¹ * V₁ᵀ := by rfl
/-- Closed-form minimum-norm positive-semidefinite solution $\widetilde{\mathcal{R}}^\star$. -/
noncomputable def projPHDMDPSDSol (V₁ : Matrix q r ℝ) (S₁ : Matrix r r ℝ) (W₁ : Matrix k r ℝ)
    (Z : Matrix q k ℝ) : Matrix q q ℝ :=
  V₁ * S₁⁻¹ * (-projPHDMDZ1 V₁ S₁ W₁ Z).posSemidefProj * S₁⁻¹ * V₁ᵀ
theorem projPHDMDPSDSol_def (V₁ : Matrix q r ℝ) (S₁ : Matrix r r ℝ) (W₁ : Matrix k r ℝ)
    (Z : Matrix q k ℝ) : projPHDMDPSDSol V₁ S₁ W₁ Z =
      V₁ * S₁⁻¹ * (-projPHDMDZ1 V₁ S₁ W₁ Z).posSemidefProj * S₁⁻¹ * V₁ᵀ := by rfl
/-- Skew-symmetry feasibility `(projPHDMDSkewSol V₁ S₁ W₁ Z)ᵀ = -projPHDMDSkewSol V₁ S₁ W₁ Z`. -/
theorem transpose_projPHDMDSkewSol (V₁ : Matrix q r ℝ) {S₁ : Matrix r r ℝ} (hS : S₁.IsSymm)
    (W₁ : Matrix k r ℝ) (Z : Matrix q k ℝ) :
    (projPHDMDSkewSol V₁ S₁ W₁ Z)ᵀ = -projPHDMDSkewSol V₁ S₁ W₁ Z := by
  rw [projPHDMDSkewSol_def]; simp only [transpose_mul, transpose_transpose,
    transpose_inv_of_isSymm hS, Matrix.transpose_skewPart, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_assoc]
/-- Positive-semidefinite feasibility `(projPHDMDPSDSol V₁ S₁ W₁ Z).PosSemidef`. -/
theorem posSemidef_projPHDMDPSDSol (V₁ : Matrix q r ℝ) {S₁ : Matrix r r ℝ} (hS : S₁.IsSymm)
    (W₁ : Matrix k r ℝ) (Z : Matrix q k ℝ) : (projPHDMDPSDSol V₁ S₁ W₁ Z).PosSemidef := by
  have hcongr : projPHDMDPSDSol V₁ S₁ W₁ Z =
      (V₁ * S₁⁻¹) * (-projPHDMDZ1 V₁ S₁ W₁ Z).posSemidefProj * (V₁ * S₁⁻¹)ᴴ := by
    rw [projPHDMDPSDSol_def, conjTranspose_eq_transpose_of_trivial, transpose_mul,
      transpose_inv_of_isSymm hS, Matrix.mul_assoc]
  rw [hcongr]; exact (Matrix.posSemidef_posSemidefProj _).mul_mul_conjTranspose_same (V₁ * S₁⁻¹)
section SkinnyVars
variable {V₁ : Matrix q r ℝ} {S₁ : Matrix r r ℝ} {W₁ : Matrix k r ℝ} {T : Matrix q k ℝ}

private lemma sandwich_orthonormal_inv (hV₁ : V₁.IsOrthonormalCols) (hS_unit : IsUnit S₁)
    (M : Matrix r r ℝ) : S₁ * V₁ᵀ * (V₁ * S₁⁻¹ * M * S₁⁻¹ * V₁ᵀ) * V₁ * S₁ = M := by
  have hV₁_eq := Matrix.isOrthonormalCols_iff.mp hV₁
  have hdet := (isUnit_iff_isUnit_det S₁).mp hS_unit
  calc S₁ * V₁ᵀ * (V₁ * S₁⁻¹ * M * S₁⁻¹ * V₁ᵀ) * V₁ * S₁
      = (S₁ * (V₁ᵀ * V₁) * S₁⁻¹) * M * (S₁⁻¹ * (V₁ᵀ * V₁) * S₁) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [hV₁_eq, Matrix.mul_one, Matrix.mul_one, mul_nonsing_inv S₁ hdet,
          nonsing_inv_mul S₁ hdet, Matrix.one_mul, Matrix.mul_one]
private lemma residual_norm_sq_trace_split [DecidableEq k] (hS : S₁.IsSymm)
    (hW₁ : W₁.IsOrthonormalCols) (hT : T = V₁ * S₁ * W₁ᵀ) (Z : Matrix q k ℝ)
    (J R : Matrix q q ℝ) : ‖Tᵀ * Z - Tᵀ * (J - R) * T‖ ^ 2 =
      ‖projPHDMDZ1 V₁ S₁ W₁ Z - S₁ * V₁ᵀ * (J - R) * V₁ * S₁‖ ^ 2 +
        ((S₁ * V₁ᵀ * Z) * (1 - W₁ * W₁ᵀ) * (S₁ * V₁ᵀ * Z)ᵀ).trace := by
  have hW₁_eq : W₁ᵀ * W₁ = 1 := Matrix.isOrthonormalCols_iff.mp hW₁
  set P : Matrix r k ℝ := S₁ * V₁ᵀ * Z; set C : Matrix r r ℝ := S₁ * V₁ᵀ * (J - R) * V₁ * S₁
  set M : Matrix r k ℝ := P - C * W₁ᵀ; set Q : Matrix k k ℝ := 1 - W₁ * W₁ᵀ
  have hE : Tᵀ * Z - Tᵀ * (J - R) * T = W₁ * M := by
    rw [show M = P - C * W₁ᵀ from rfl, Matrix.mul_sub W₁ P (C * W₁ᵀ), hT]
    simp only [P, C, transpose_mul, transpose_transpose, hS.eq, Matrix.mul_assoc]
  have hnorm_WM : ‖W₁ * M‖ ^ 2 = ‖M‖ ^ 2 := by
    have h1 : (W₁ * M)ᵀ * (W₁ * M) = Mᵀ * (W₁ᵀ * W₁) * M := by
      simp only [transpose_mul, Matrix.mul_assoc]
    rw [frobenius_norm_sq_trace_real, frobenius_norm_sq_trace_real, h1, hW₁_eq, Matrix.mul_one]
  have hkillL : W₁ᵀ * Q = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hW₁_eq, Matrix.one_mul, sub_self]
  have hkillR : Q * W₁ = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hW₁_eq, Matrix.mul_one, sub_self]
  have hMW₁ : M * W₁ = projPHDMDZ1 V₁ S₁ W₁ Z - C := by
    simp only [M, P, projPHDMDZ1_def, Matrix.sub_mul, Matrix.mul_assoc, hW₁_eq, Matrix.mul_one]
  have hMQM : M * Q * Mᵀ = P * Q * Pᵀ := by
    have hMQ : M * Q = P * Q := by simp [M, Matrix.sub_mul, Matrix.mul_assoc, hkillL]
    have hr : P * Q * (W₁ * Cᵀ) = P * (Q * W₁) * Cᵀ := by simp only [Matrix.mul_assoc]
    rw [hMQ]; simp only [M, transpose_sub, transpose_mul, transpose_transpose, Matrix.mul_sub,
      hr, hkillR, Matrix.mul_zero, Matrix.zero_mul, sub_zero]
  have hMM : M * Mᵀ = (M * W₁) * (M * W₁)ᵀ + P * Q * Pᵀ := by
    calc M * Mᵀ = M * (W₁ * W₁ᵀ + Q) * Mᵀ := by simp [Q]
      _ = (M * W₁) * (M * W₁)ᵀ + P * Q * Pᵀ := by
            rw [Matrix.mul_add, Matrix.add_mul, hMQM]; simp only [transpose_mul, Matrix.mul_assoc]
  rw [hE, hnorm_WM, ← hMW₁, frobenius_norm_sq_trace_mul_transpose_real M,
    frobenius_norm_sq_trace_mul_transpose_real (M * W₁), hMM, trace_add]

/-- **Complete characterization of all weighted pHDMD minimizers**. -/
theorem projPHDMD_isWeightedPHDMDMin_iff (hV₁ : V₁.IsOrthonormalCols) (hS_symm : S₁.IsSymm)
    (hS_unit : IsUnit S₁) (hW₁ : W₁.IsOrthonormalCols) (hT : T = V₁ * S₁ * W₁ᵀ)
    (Z : Matrix q k ℝ) (J R : Matrix q q ℝ) :
    IsWeightedPHDMDMin Z T J R ↔ Jᵀ = -J ∧ R.PosSemidef ∧
      V₁ᵀ * J * V₁ = S₁⁻¹ * (projPHDMDZ1 V₁ S₁ W₁ Z).skewPart * S₁⁻¹ ∧
      V₁ᵀ * R * V₁ = S₁⁻¹ * (-projPHDMDZ1 V₁ S₁ W₁ Z).posSemidefProj * S₁⁻¹ := by
  classical
  have hdet := (isUnit_iff_isUnit_det S₁).mp hS_unit; set Z₁ := projPHDMDZ1 V₁ S₁ W₁ Z
  have hJR_sub (A B : Matrix q q ℝ) : S₁ * V₁ᵀ * (A - B) * V₁ * S₁ =
      S₁ * (V₁ᵀ * A * V₁) * S₁ - S₁ * (V₁ᵀ * B * V₁) * S₁ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hstar_blk : S₁ * V₁ᵀ * (projPHDMDSkewSol V₁ S₁ W₁ Z - projPHDMDPSDSol V₁ S₁ W₁ Z) * V₁ *
      S₁ = Z₁.skewPart - (-Z₁).posSemidefProj := by
    rw [projPHDMDSkewSol_def, projPHDMDPSDSol_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
      sandwich_orthonormal_inv hV₁ hS_unit, sandwich_orthonormal_inv hV₁ hS_unit]
  have hconj_inv (A B : Matrix r r ℝ) : S₁ * A * S₁ = B ↔ A = S₁⁻¹ * B * S₁⁻¹ :=
    ⟨fun h ↦ by
      calc A = (S₁⁻¹ * S₁) * A * (S₁ * S₁⁻¹) := by
              rw [nonsing_inv_mul S₁ hdet, mul_nonsing_inv S₁ hdet, Matrix.one_mul, Matrix.mul_one]
        _ = S₁⁻¹ * B * S₁⁻¹ := by rw [← h]; simp only [Matrix.mul_assoc],
     fun h ↦ by
      rw [h]
      calc S₁ * (S₁⁻¹ * B * S₁⁻¹) * S₁ = (S₁ * S₁⁻¹) * B * (S₁⁻¹ * S₁) := by
            simp only [Matrix.mul_assoc]
        _ = B := by rw [mul_nonsing_inv S₁ hdet, nonsing_inv_mul S₁ hdet, Matrix.one_mul,
              Matrix.mul_one]⟩
  have hskew_psd {J' R' : Matrix q q ℝ} (hJ' : J'ᵀ = -J') (hR' : R'.PosSemidef) :
      (S₁ * (V₁ᵀ * J' * V₁) * S₁)ᵀ = -(S₁ * (V₁ᵀ * J' * V₁) * S₁) ∧
        (S₁ * (V₁ᵀ * R' * V₁) * S₁).PosSemidef := by
    refine ⟨by simp [transpose_mul, hS_symm.eq, hJ', Matrix.mul_assoc], ?_⟩
    have heq : S₁ * (V₁ᵀ * R' * V₁) * S₁ = (V₁ * S₁)ᴴ * R' * (V₁ * S₁) := by
      simp only [conjTranspose_eq_transpose_of_trivial, transpose_mul, hS_symm.eq, Matrix.mul_assoc]
    rw [heq]; exact hR'.conjTranspose_mul_mul_same (V₁ * S₁)
  refine ⟨fun hmin ↦ ⟨hmin.1, hmin.2.1, ?_⟩, fun ⟨hJ, hR, hJ_blk, hR_blk⟩ ↦ ?_⟩
  · obtain ⟨hJt_skew, hRt_psd⟩ := hskew_psd hmin.1 hmin.2.1
    have hle := pow_le_pow_left₀ (norm_nonneg _) ((isWeightedPHDMDMin_iff_sub.mp hmin).2.2
      (projPHDMDSkewSol V₁ S₁ W₁ Z) (projPHDMDPSDSol V₁ S₁ W₁ Z)
      (transpose_projPHDMDSkewSol V₁ hS_symm W₁ Z) (posSemidef_projPHDMDPSDSol V₁ hS_symm W₁ Z)) 2
    rw [residual_norm_sq_trace_split hS_symm hW₁ hT Z J R,
      residual_norm_sq_trace_split hS_symm hW₁ hT Z, hstar_blk, hJR_sub J R,
      Matrix.sub_skewPart_sub_posSemidefProj_neg] at hle
    have hge := pow_le_pow_left₀ (norm_nonneg _)
      (by simpa only [Matrix.sub_skewPart_sub_posSemidefProj_neg] using
        Matrix.frobenius_norm_sub_skewPart_sub_posSemidefProj_neg_le Z₁ hJt_skew hRt_psd) 2
    obtain ⟨hJt_eq, hRt_eq⟩ := (Matrix.frobenius_norm_sub_skew_sub_posSemidef_eq_iff Z₁
      hJt_skew hRt_psd).mp ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith))
    exact ⟨(hconj_inv _ _).mp hJt_eq, (hconj_inv _ _).mp hRt_eq⟩
  · rw [isWeightedPHDMDMin_iff_sub]
    refine ⟨hJ, hR, fun J' R' hJ' hR' ↦ le_of_sq_le_sq ?_ (norm_nonneg _)⟩
    obtain ⟨hJt'_skew, hRt'_psd⟩ := hskew_psd hJ' hR'
    rw [residual_norm_sq_trace_split hS_symm hW₁ hT Z J R,
      residual_norm_sq_trace_split hS_symm hW₁ hT Z J' R', hJR_sub J R, hJR_sub J' R',
      (hconj_inv _ _).mpr hJ_blk, (hconj_inv _ _).mpr hR_blk]
    linarith [pow_le_pow_left₀ (norm_nonneg _)
      (Matrix.frobenius_norm_sub_skewPart_sub_posSemidefProj_neg_le Z₁ hJt'_skew hRt'_psd) 2]
/-- **Global weighted pHDMD optimality of the closed-form projected pair**. -/
theorem isWeightedPHDMDMin_projPHDMDSol (hV₁ : V₁.IsOrthonormalCols) (hS_symm : S₁.IsSymm)
    (hS_unit : IsUnit S₁) (hW₁ : W₁.IsOrthonormalCols) (hT : T = V₁ * S₁ * W₁ᵀ)
    (Z : Matrix q k ℝ) :
    IsWeightedPHDMDMin Z T (projPHDMDSkewSol V₁ S₁ W₁ Z) (projPHDMDPSDSol V₁ S₁ W₁ Z) := by
  have hV₁_eq : V₁ᵀ * V₁ = 1 := Matrix.isOrthonormalCols_iff.mp hV₁
  have hmid (M : Matrix r r ℝ) : V₁ᵀ * (V₁ * S₁⁻¹ * M * S₁⁻¹ * V₁ᵀ) * V₁ = S₁⁻¹ * M * S₁⁻¹ := by
    calc V₁ᵀ * (V₁ * S₁⁻¹ * M * S₁⁻¹ * V₁ᵀ) * V₁
        = (V₁ᵀ * V₁) * (S₁⁻¹ * M * S₁⁻¹) * (V₁ᵀ * V₁) := by simp only [Matrix.mul_assoc]
      _ = S₁⁻¹ * M * S₁⁻¹ := by rw [hV₁_eq, Matrix.one_mul, Matrix.mul_one]
  exact (projPHDMD_isWeightedPHDMDMin_iff hV₁ hS_symm hS_unit hW₁ hT Z _ _).mpr
    ⟨transpose_projPHDMDSkewSol V₁ hS_symm W₁ Z, posSemidef_projPHDMDPSDSol V₁ hS_symm W₁ Z,
      by rw [projPHDMDSkewSol_def]; exact hmid _, by rw [projPHDMDPSDSol_def]; exact hmid _⟩
private lemma proj_sandwich_pythagorean (hV₁ : V₁.IsOrthonormalCols)
    {A A₀ : Matrix q q ℝ} (hA₀ : (V₁ * V₁ᵀ) * A * (V₁ * V₁ᵀ) = A₀) :
    ‖A‖ ^ 2 = ‖A₀‖ ^ 2 + ‖A - A₀‖ ^ 2 ∧ (‖A₀‖ ≤ ‖A‖ ∧ (‖A‖ = ‖A₀‖ ↔ A = A₀)) := by
  set P := V₁ * V₁ᵀ; have hV₁_eq := Matrix.isOrthonormalCols_iff.mp hV₁
  have hPT : Pᵀ = P := by simp [P, transpose_mul]
  have hPP : P * P = P := by
    calc (V₁ * V₁ᵀ) * (V₁ * V₁ᵀ) = V₁ * (V₁ᵀ * V₁) * V₁ᵀ := by simp only [Matrix.mul_assoc]
      _ = P := by rw [hV₁_eq, Matrix.mul_one]
  have horth : ⟪P * A * P, A - P * A * P⟫_ℝ = 0 := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial]
    have hmul : (P * A * P)ᵀ * (A - P * A * P) = P * Aᵀ * P * A - (P * Aᵀ * P * A) * P := by
      simp only [transpose_mul, hPT, Matrix.mul_sub, Matrix.mul_assoc]
      have hmid : P * (Aᵀ * (P * (P * (A * P)))) = P * (Aᵀ * ((P * P) * (A * P))) := by
        simp only [Matrix.mul_assoc]
      rw [hmid, hPP]
    have htr : ((P * Aᵀ * P * A) * P).trace = (P * Aᵀ * P * A).trace := by
      rw [trace_mul_comm _ P]; congr 1
      calc P * (P * Aᵀ * P * A) = (P * P) * Aᵀ * P * A := by simp only [Matrix.mul_assoc]
        _ = P * Aᵀ * P * A := by rw [hPP]
    rw [hmul, trace_sub, htr, sub_self]
  have hpyth : ‖A‖ ^ 2 = ‖A₀‖ ^ 2 + ‖A - A₀‖ ^ 2 := by
    rw [← hA₀]; conv_lhs => rw [show A = P * A * P + (A - P * A * P) by abel]
    rw [norm_add_sq_real, horth]; ring
  refine ⟨hpyth, le_of_sq_le_sq (by linarith [sq_nonneg ‖A - A₀‖]) (norm_nonneg _),
    ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩⟩
  rw [heq] at hpyth; exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith) (sq_nonneg _))))
/-- **Pythagorean Frobenius-norm identity and unique minimum-norm optimality for `J`**. -/
theorem projPHDMD_skew_pythagorean_and_minNorm (hV₁ : V₁.IsOrthonormalCols) (hS_symm : S₁.IsSymm)
    (hS_unit : IsUnit S₁) (hW₁ : W₁.IsOrthonormalCols) (hT : T = V₁ * S₁ * W₁ᵀ)
    {Z : Matrix q k ℝ} {J R : Matrix q q ℝ} (hmin : IsWeightedPHDMDMin Z T J R) :
    ‖J‖ ^ 2 = ‖projPHDMDSkewSol V₁ S₁ W₁ Z‖ ^ 2 + ‖J - projPHDMDSkewSol V₁ S₁ W₁ Z‖ ^ 2 ∧
      (‖projPHDMDSkewSol V₁ S₁ W₁ Z‖ ≤ ‖J‖ ∧
        (‖J‖ = ‖projPHDMDSkewSol V₁ S₁ W₁ Z‖ ↔ J = projPHDMDSkewSol V₁ S₁ W₁ Z)) := by
  have hJ_blk := ((projPHDMD_isWeightedPHDMDMin_iff hV₁ hS_symm hS_unit hW₁ hT Z J R).mp hmin).2.2.1
  refine proj_sandwich_pythagorean hV₁ ?_
  calc (V₁ * V₁ᵀ) * J * (V₁ * V₁ᵀ) = V₁ * (V₁ᵀ * J * V₁) * V₁ᵀ := by simp only [Matrix.mul_assoc]
    _ = projPHDMDSkewSol V₁ S₁ W₁ Z := by rw [hJ_blk, projPHDMDSkewSol_def]; simp [Matrix.mul_assoc]
/-- **Pythagorean Frobenius-norm identity and unique minimum-norm optimality for `R`**. -/
theorem projPHDMD_psd_pythagorean_and_minNorm (hV₁ : V₁.IsOrthonormalCols) (hS_symm : S₁.IsSymm)
    (hS_unit : IsUnit S₁) (hW₁ : W₁.IsOrthonormalCols) (hT : T = V₁ * S₁ * W₁ᵀ)
    {Z : Matrix q k ℝ} {J R : Matrix q q ℝ} (hmin : IsWeightedPHDMDMin Z T J R) :
    ‖R‖ ^ 2 = ‖projPHDMDPSDSol V₁ S₁ W₁ Z‖ ^ 2 + ‖R - projPHDMDPSDSol V₁ S₁ W₁ Z‖ ^ 2 ∧
      (‖projPHDMDPSDSol V₁ S₁ W₁ Z‖ ≤ ‖R‖ ∧
        (‖R‖ = ‖projPHDMDPSDSol V₁ S₁ W₁ Z‖ ↔ R = projPHDMDPSDSol V₁ S₁ W₁ Z)) := by
  have hR_blk := ((projPHDMD_isWeightedPHDMDMin_iff hV₁ hS_symm hS_unit hW₁ hT Z J R).mp hmin).2.2.2
  refine proj_sandwich_pythagorean hV₁ ?_
  calc (V₁ * V₁ᵀ) * R * (V₁ * V₁ᵀ) = V₁ * (V₁ᵀ * R * V₁) * V₁ᵀ := by simp only [Matrix.mul_assoc]
    _ = projPHDMDPSDSol V₁ S₁ W₁ Z := by rw [hR_blk, projPHDMDPSDSol_def]; simp [Matrix.mul_assoc]
end SkinnyVars
/-- **Diagonal singular-value skinny-SVD specialization** (`S₁ = diagonal d`, `∀ i, 0 < d i`). -/
theorem projPHDMD_diagonal_minimizer_and_minNorm
    {V₁ : Matrix q r ℝ} {d : r → ℝ} {W₁ : Matrix k r ℝ} {T : Matrix q k ℝ}
    (hV₁ : V₁.IsOrthonormalCols) (hd : ∀ i, 0 < d i)
    (hW₁ : W₁.IsOrthonormalCols) (hT : T = V₁ * diagonal d * W₁ᵀ) (Z : Matrix q k ℝ) :
    IsWeightedPHDMDMin Z T
        (projPHDMDSkewSol V₁ (diagonal d) W₁ Z) (projPHDMDPSDSol V₁ (diagonal d) W₁ Z) ∧
      ∀ J R : Matrix q q ℝ, IsWeightedPHDMDMin Z T J R →
        (‖projPHDMDSkewSol V₁ (diagonal d) W₁ Z‖ ≤ ‖J‖ ∧
          (‖J‖ = ‖projPHDMDSkewSol V₁ (diagonal d) W₁ Z‖ ↔
            J = projPHDMDSkewSol V₁ (diagonal d) W₁ Z)) ∧
        (‖projPHDMDPSDSol V₁ (diagonal d) W₁ Z‖ ≤ ‖R‖ ∧
          (‖R‖ = ‖projPHDMDPSDSol V₁ (diagonal d) W₁ Z‖ ↔
            R = projPHDMDPSDSol V₁ (diagonal d) W₁ Z)) :=
  ⟨isWeightedPHDMDMin_projPHDMDSol hV₁ (isSymm_diagonal d) (isUnit_diagonal_of_pos hd) hW₁ hT Z,
    fun _ _ hmin ↦
      ⟨(projPHDMD_skew_pythagorean_and_minNorm hV₁ (isSymm_diagonal d) (isUnit_diagonal_of_pos hd)
          hW₁ hT hmin).2,
        (projPHDMD_psd_pythagorean_and_minNorm hV₁ (isSymm_diagonal d) (isUnit_diagonal_of_pos hd)
          hW₁ hT hmin).2⟩⟩
end SkinnyCore
private lemma isOrthonormalCols_submatrix {m n p : Type*} [Fintype m] [DecidableEq n]
    [DecidableEq p] {Q : Matrix m n ℝ} (hQ : Qᵀ * Q = 1) {f : p → n} (hf : Function.Injective f) :
    (Q.submatrix id f).IsOrthonormalCols :=
  Matrix.isOrthonormalCols_iff.mpr <| Matrix.ext fun i j ↦ by
    simpa [Matrix.mul_apply, Matrix.one_apply, hf.eq_iff] using congrFun (congrFun hQ (f i)) (f j)
/-- **Bridge from `Matrix.IsBlockSVD` to skinny-SVD and orthogonal-completion hypotheses**. -/
theorem projPHDMD_isBlockSVD_skinny_bridge
    {q k r n₂ m₂ : Type*} [Fintype q] [DecidableEq q] [Fintype k] [DecidableEq k]
    [Fintype r] [DecidableEq r] [Fintype m₂] [DecidableEq m₂] {eRow : r ⊕ n₂ ≃ q}
    {eCol : r ⊕ m₂ ≃ k} {T : Matrix q k ℝ} {V : Matrix q q ℝ} {d : r → ℝ} {W : Matrix k k ℝ}
    (hSVD : Matrix.IsBlockSVD eRow eCol T V d W) (Z : Matrix q k ℝ) :
    let V₁ := Matrix.colBlockLeft eRow V; let S₁ := Matrix.diagonal d
    let W₁ := Matrix.colBlockLeft eCol W; let W₂ := Matrix.colBlockRight eCol W
    V₁.IsOrthonormalCols ∧ S₁.IsSymm ∧ IsUnit S₁ ∧ T = V₁ * S₁ * W₁ᵀ ∧
      W₁.IsOrthonormalCols ∧ W₂.IsOrthonormalCols ∧ W₁ᵀ * W₂ = 0 ∧ W₁ * W₁ᵀ + W₂ * W₂ᵀ = 1 ∧
      projPHDMDZ1 V₁ S₁ W₁ Z = diagonal d * Matrix.blockX eCol eRow W V Z ∧
      projPHDMDZ2 V₁ S₁ W₂ Z = diagonal d * Matrix.blockY eCol eRow W V Z := by
  intro V₁ S₁ W₁ W₂
  let _ : Fintype n₂ := Fintype.ofInjective (eRow ∘ Sum.inr) (eRow.injective.comp Sum.inr_injective)
  have hW₁₂ : W₁ᵀ * W₂ = 0 := Matrix.ext fun i j ↦ by
    have hne : eCol (Sum.inl i) ≠ eCol (Sum.inr j) := fun heq ↦ Sum.inl_ne_inr (eCol.injective heq)
    simpa [W₁, W₂, Matrix.mul_apply, Matrix.one_apply, hne] using
      congrFun (congrFun hSVD.transpose_mul_right (eCol (Sum.inl i))) (eCol (Sum.inr j))
  have hW_sum : W₁ * W₁ᵀ + W₂ * W₂ᵀ = 1 := Matrix.ext fun a b ↦ by
    have hw := congrFun (congrFun hSVD.mul_transpose_right a) b
    simp only [W₁, W₂, Matrix.add_apply, Matrix.mul_apply, transpose_apply,
      Matrix.colBlockLeft_apply, Matrix.colBlockRight_apply]
    rw [← hw, Matrix.mul_apply, ← eCol.sum_comp, Fintype.sum_sum_type]; rfl
  have hT_eq : T = V₁ * S₁ * W₁ᵀ := by
    rw [hSVD.eq_mul, ← Matrix.blockReconstruct_def, Matrix.blockReconstruct_eq_sum]
    simp [V₁, S₁, W₁]
  have hZ₁ : projPHDMDZ1 V₁ S₁ W₁ Z = diagonal d * Matrix.blockX eCol eRow W V Z := by
    have hbx : V₁ᵀ * Z * W₁ = Matrix.blockX eCol eRow W V Z := by
      ext i j; simp [V₁, W₁, Matrix.blockX_apply, Matrix.mul_apply]
    rw [projPHDMDZ1_def, Matrix.mul_assoc S₁, ← hbx, Matrix.mul_assoc]
  have hZ₂ : projPHDMDZ2 V₁ S₁ W₂ Z = diagonal d * Matrix.blockY eCol eRow W V Z := by
    have hby : V₁ᵀ * Z * W₂ = Matrix.blockY eCol eRow W V Z := by
      ext i j; simp [V₁, W₂, Matrix.blockY_apply, Matrix.mul_apply]
    rw [projPHDMDZ2_def, Matrix.mul_assoc S₁, ← hby, Matrix.mul_assoc]
  exact ⟨isOrthonormalCols_submatrix hSVD.transpose_mul_left
      (eRow.injective.comp Sum.inl_injective), isSymm_diagonal d, isUnit_diagonal_of_pos hSVD.pos,
    hT_eq, isOrthonormalCols_submatrix hSVD.transpose_mul_right
      (eCol.injective.comp Sum.inl_injective), isOrthonormalCols_submatrix hSVD.transpose_mul_right
      (eCol.injective.comp Sum.inr_injective), hW₁₂, hW_sum, hZ₁, hZ₂⟩
section SkinnyWithComplement
variable {q r k m₂ : Type*} [Fintype q] [Fintype r] [DecidableEq r] [Fintype k] [DecidableEq k]
  [Fintype m₂] {V₁ : Matrix q r ℝ} {S₁ : Matrix r r ℝ} {W₁ : Matrix k r ℝ}
  {W₂ : Matrix k m₂ ℝ} {T : Matrix q k ℝ}
/-- **Exact squared-residual splitting for the weighted pHDMD objective**. -/
theorem projPHDMD_residual_norm_sq_split (hS : S₁.IsSymm) (hW₁ : W₁.IsOrthonormalCols)
    (hW_compl : W₁ * W₁ᵀ + W₂ * W₂ᵀ = 1) (hT : T = V₁ * S₁ * W₁ᵀ)
    (Z : Matrix q k ℝ) (J R : Matrix q q ℝ) : ‖Tᵀ * Z - Tᵀ * (J - R) * T‖ ^ 2 =
      ‖projPHDMDZ1 V₁ S₁ W₁ Z - S₁ * V₁ᵀ * (J - R) * V₁ * S₁‖ ^ 2 +
        ‖projPHDMDZ2 V₁ S₁ W₂ Z‖ ^ 2 := by
  rw [residual_norm_sq_trace_split hS hW₁ hT Z J R]; congr 1
  rw [(eq_sub_iff_add_eq'.mpr hW_compl).symm, frobenius_norm_sq_trace_mul_transpose_real,
    projPHDMDZ2_def]; simp only [transpose_mul, Matrix.mul_assoc]
/-- **Exact optimal value formula (projection-norm form)** for the weighted pHDMD problem. -/
theorem projPHDMD_optimal_norm_sq_posSemidefProj (hV₁ : V₁.IsOrthonormalCols)
    (hS_symm : S₁.IsSymm) (hS_unit : IsUnit S₁) (hW₁ : W₁.IsOrthonormalCols)
    (hW_compl : W₁ * W₁ᵀ + W₂ * W₂ᵀ = 1) (hT : T = V₁ * S₁ * W₁ᵀ) (Z : Matrix q k ℝ) :
    ‖Tᵀ * Z - Tᵀ * (projPHDMDSkewSol V₁ S₁ W₁ Z - projPHDMDPSDSol V₁ S₁ W₁ Z) * T‖ ^ 2 =
      ‖projPHDMDZ2 V₁ S₁ W₂ Z‖ ^ 2 + ‖(projPHDMDZ1 V₁ S₁ W₁ Z).posSemidefProj‖ ^ 2 := by
  rw [projPHDMD_residual_norm_sq_split hS_symm hW₁ hW_compl hT Z _ _,
    projPHDMDSkewSol_def, projPHDMDPSDSol_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
    sandwich_orthonormal_inv hV₁ hS_unit, sandwich_orthonormal_inv hV₁ hS_unit,
    Matrix.sub_skewPart_sub_posSemidefProj_neg, add_comm]
/-- **Exact optimal value formula (ordered-eigenvalue form)** for the weighted pHDMD problem. -/
theorem projPHDMD_optimal_norm_sq_eigenvalues₀ (hV₁ : V₁.IsOrthonormalCols)
    (hS_symm : S₁.IsSymm) (hS_unit : IsUnit S₁) (hW₁ : W₁.IsOrthonormalCols)
    (hW_compl : W₁ * W₁ᵀ + W₂ * W₂ᵀ = 1) (hT : T = V₁ * S₁ * W₁ᵀ) (Z : Matrix q k ℝ) :
    ‖Tᵀ * Z - Tᵀ * (projPHDMDSkewSol V₁ S₁ W₁ Z - projPHDMDPSDSol V₁ S₁ W₁ Z) * T‖ ^ 2 =
      ‖projPHDMDZ2 V₁ S₁ W₂ Z‖ ^ 2 + ∑ i : Fin (Fintype.card r),
        (max ((Matrix.isHermitian_symPart (projPHDMDZ1 V₁ S₁ W₁ Z)).eigenvalues₀ i) 0) ^ 2 := by
  rw [projPHDMD_optimal_norm_sq_posSemidefProj hV₁ hS_symm hS_unit hW₁ hW_compl hT Z,
    Matrix.frobenius_norm_sq_posSemidefProj_eq_sum_eigenvalues₀]
/-- **Diagonal singular-value optimal value formula (ordered-eigenvalue form)**
(`S₁ = diagonal d`, `∀ i, d i ≠ 0`). -/
theorem projPHDMD_diagonal_optimal_norm_sq_eigenvalues₀
    {V₁ : Matrix q r ℝ} {d : r → ℝ} {W₁ : Matrix k r ℝ} {W₂ : Matrix k m₂ ℝ} {T : Matrix q k ℝ}
    (hV₁ : V₁.IsOrthonormalCols) (hd : ∀ i, d i ≠ 0) (hW₁ : W₁.IsOrthonormalCols)
    (hW_compl : W₁ * W₁ᵀ + W₂ * W₂ᵀ = 1) (hT : T = V₁ * diagonal d * W₁ᵀ) (Z : Matrix q k ℝ) :
    ‖Tᵀ * Z - Tᵀ * (projPHDMDSkewSol V₁ (diagonal d) W₁ Z -
        projPHDMDPSDSol V₁ (diagonal d) W₁ Z) * T‖ ^ 2 =
      ‖projPHDMDZ2 V₁ (diagonal d) W₂ Z‖ ^ 2 + ∑ i : Fin (Fintype.card r),
        (max ((Matrix.isHermitian_symPart
          (projPHDMDZ1 V₁ (diagonal d) W₁ Z)).eigenvalues₀ i) 0) ^ 2 :=
  projPHDMD_optimal_norm_sq_eigenvalues₀ hV₁ (isSymm_diagonal d)
    (isUnit_diagonal_of_ne_zero hd) hW₁ hW_compl hT Z
/-- **Remark 3.8 (no-excess-snapshots case)**: when `m₂` is empty, `projPHDMDZ2 V₁ S₁ W₂ Z = 0`,
so the optimal squared residual reduces to `‖(projPHDMDZ1 V₁ S₁ W₁ Z).posSemidefProj‖ ^ 2`. -/
theorem projPHDMD_optimal_norm_sq_of_isEmpty_compl [IsEmpty m₂]
    (hV₁ : V₁.IsOrthonormalCols) (hS_symm : S₁.IsSymm) (hS_unit : IsUnit S₁)
    (hW₁ : W₁.IsOrthonormalCols) (hW_compl : W₁ * W₁ᵀ + W₂ * W₂ᵀ = 1)
    (hT : T = V₁ * S₁ * W₁ᵀ) (Z : Matrix q k ℝ) :
    ‖Tᵀ * Z - Tᵀ * (projPHDMDSkewSol V₁ S₁ W₁ Z - projPHDMDPSDSol V₁ S₁ W₁ Z) * T‖ ^ 2 =
      ‖(projPHDMDZ1 V₁ S₁ W₁ Z).posSemidefProj‖ ^ 2 := by
  rw [projPHDMD_optimal_norm_sq_posSemidefProj hV₁ hS_symm hS_unit hW₁ hW_compl hT Z,
    Subsingleton.elim (projPHDMDZ2 V₁ S₁ W₂ Z) 0, norm_zero, zero_pow two_ne_zero, zero_add]
/-- **Remark 3.8 (passive symmetric-part case)**: when `-(projPHDMDZ1 V₁ S₁ W₁ Z).symPart` is
positive semidefinite, `(projPHDMDZ1 V₁ S₁ W₁ Z).posSemidefProj = 0` and the optimal squared
residual reduces to `‖projPHDMDZ2 V₁ S₁ W₂ Z‖ ^ 2`. -/
theorem projPHDMD_optimal_norm_sq_of_neg_symPart_posSemidef
    (hV₁ : V₁.IsOrthonormalCols) (hS_symm : S₁.IsSymm) (hS_unit : IsUnit S₁)
    (hW₁ : W₁.IsOrthonormalCols) (hW_compl : W₁ * W₁ᵀ + W₂ * W₂ᵀ = 1)
    (hT : T = V₁ * S₁ * W₁ᵀ) (Z : Matrix q k ℝ)
    (hneg : (-(projPHDMDZ1 V₁ S₁ W₁ Z).symPart).PosSemidef) :
    ‖Tᵀ * Z - Tᵀ * (projPHDMDSkewSol V₁ S₁ W₁ Z - projPHDMDPSDSol V₁ S₁ W₁ Z) * T‖ ^ 2 =
      ‖projPHDMDZ2 V₁ S₁ W₂ Z‖ ^ 2 := by
  set Z₁ := projPHDMDZ1 V₁ S₁ W₁ Z
  have hneg_proj : (-Z₁).posSemidefProj = -Z₁.symPart := by
    rw [← Matrix.posSemidefProj_symPart (-Z₁), Matrix.symPart_neg Z₁]
    exact (Matrix.posSemidefProj_eq_self_iff (-Z₁.symPart)).mpr hneg
  have hpos_proj : Z₁.posSemidefProj = 0 := by
    have hsym := Matrix.symPart_eq_posSemidefProj_sub_posSemidefProj_neg Z₁
    rw [hneg_proj, sub_neg_eq_add] at hsym
    calc Z₁.posSemidefProj = (Z₁.posSemidefProj + Z₁.symPart) - Z₁.symPart := by abel
      _ = Z₁.symPart - Z₁.symPart := by rw [← hsym]
      _ = 0 := sub_self _
  rw [projPHDMD_optimal_norm_sq_posSemidefProj hV₁ hS_symm hS_unit hW₁ hW_compl hT Z,
    hpos_proj, norm_zero, zero_pow two_ne_zero, add_zero]
end SkinnyWithComplement
/-- **Universal basis-free existence and uniqueness of minimum-norm weighted pHDMD minimizers**. -/
theorem existsUnique_minNorm_isWeightedPHDMDMin {q k : Type*} [Fintype q] [Fintype k]
    (Z T : Matrix q k ℝ) : ∃! p : Matrix q q ℝ × Matrix q q ℝ, IsWeightedPHDMDMin Z T p.1 p.2 ∧
      ∀ J R : Matrix q q ℝ, IsWeightedPHDMDMin Z T J R → ‖p.1‖ ≤ ‖J‖ ∧ ‖p.2‖ ≤ ‖R‖ := by
  classical
  obtain ⟨eRow, eCol, V, d, W, hSVD⟩ := Matrix.exists_isBlockSVD T
  obtain ⟨hV₁, hS_symm, hS_unit, hT, hW₁, _, _, _, _, _⟩ :=
    projPHDMD_isBlockSVD_skinny_bridge hSVD Z
  let Js := projPHDMDSkewSol (Matrix.colBlockLeft eRow V) (Matrix.diagonal d)
    (Matrix.colBlockLeft eCol W) Z
  let Rs := projPHDMDPSDSol (Matrix.colBlockLeft eRow V) (Matrix.diagonal d)
    (Matrix.colBlockLeft eCol W) Z
  have hopt := isWeightedPHDMDMin_projPHDMDSol hV₁ hS_symm hS_unit hW₁ hT Z
  refine ⟨(Js, Rs), ⟨hopt, fun J R hmin ↦
    ⟨(projPHDMD_skew_pythagorean_and_minNorm hV₁ hS_symm hS_unit hW₁ hT hmin).2.1,
      (projPHDMD_psd_pythagorean_and_minNorm hV₁ hS_symm hS_unit hW₁ hT hmin).2.1⟩⟩, ?_⟩
  rintro ⟨J, R⟩ ⟨hmin, hle⟩; obtain ⟨hleJ_rev, hleR_rev⟩ := hle Js Rs hopt
  obtain ⟨_, hleJ, heqJ⟩ := projPHDMD_skew_pythagorean_and_minNorm hV₁ hS_symm hS_unit hW₁ hT hmin
  obtain ⟨_, hleR, heqR⟩ := projPHDMD_psd_pythagorean_and_minNorm hV₁ hS_symm hS_unit hW₁ hT hmin
  exact Prod.ext (heqJ.mp (le_antisymm hleJ_rev hleJ)) (heqR.mp (le_antisymm hleR_rev hleR))
end ProjectedApproach

/-! ### 3. Academic $2 \times 2$ Toy Example -/

section ToyExample
/-- Academic $2 \times 2$ data matrix $\mathcal{Z}$. -/
noncomputable def toyZ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 2], ![2, -1 / 2]]
theorem toyZ_def : toyZ = Matrix.of ![![-1, 2], ![2, -1 / 2]] := by rfl
/-- Academic $2 \times 2$ snapshot matrix $\mathcal{T} = \mathrm{diag}(1, 2)$. -/
def toyT : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
theorem toyT_def : toyT = Matrix.diagonal ![1, 2] := by rfl
/-- Closed-form weighted pHDMD skew-symmetric minimizer $\widetilde{\mathcal{J}}^\star$. -/
noncomputable def toyJStar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1 / 2], ![1 / 2, 0]]
theorem toyJStar_def : toyJStar = Matrix.of ![![0, -1 / 2], ![1 / 2, 0]] := by rfl
/-- Closed-form weighted pHDMD positive-semidefinite minimizer $\widetilde{\mathcal{R}}^\star$. -/
noncomputable def toyRStar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -1], ![-1, 1 / 2]]
theorem toyRStar_def : toyRStar = Matrix.of ![![2, -1], ![-1, 1 / 2]] := by rfl
/-- Orthogonal eigenvector matrix $\Xi$ diagonalizing `(projPHDMDZ1 1 toyT 1 toyZ).symPart`. -/
noncomputable def toyXi : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![√2 / 2, √2 / 2], ![√2 / 2, -√2 / 2]]
theorem toyXi_def : toyXi = Matrix.of ![![√2 / 2, √2 / 2], ![√2 / 2, -√2 / 2]] := by rfl
/-- Explicit projected matrix $\widetilde{\mathcal{Z}}_1$ for `(toyZ, toyT)`. -/
theorem toyZ1_eq :
    projPHDMDZ1 (1 : Matrix (Fin 2) (Fin 2) ℝ) toyT 1 toyZ = Matrix.of ![![-1, 2], ![4, -1]] := by
  rw [projPHDMDZ1_def, toyT_def, toyZ_def, transpose_one, Matrix.mul_one, Matrix.mul_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
/-- Symmetric part $\mathrm{sym}(\widetilde{\mathcal{Z}}_1)$ on `(toyZ, toyT)`. -/
theorem toyZ1_symPart_eq : (projPHDMDZ1 (1 : Matrix (Fin 2) (Fin 2) ℝ) toyT 1 toyZ).symPart =
    Matrix.of ![![-1, 3], ![3, -1]] := by
  rw [toyZ1_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
/-- Skew-symmetric part $\mathrm{skew}(\widetilde{\mathcal{Z}}_1)$ on `(toyZ, toyT)`. -/
theorem toyZ1_skewPart_eq : (projPHDMDZ1 (1 : Matrix (Fin 2) (Fin 2) ℝ) toyT 1 toyZ).skewPart =
    Matrix.of ![![0, -1], ![1, 0]] := by
  rw [toyZ1_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
/-- `Papers.arxiv_2204_13474.toyXi` belongs to `Matrix.orthogonalGroup (Fin 2) ℝ`. -/
theorem toyXi_mem_orthogonalGroup : toyXi ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [mem_orthogonalGroup_iff]; have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [toyXi_def, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, transpose_apply,
      of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, ↓reduceIte,
      Fin.zero_eta, Fin.mk_one, one_ne_zero, zero_ne_one] <;> nlinarith [hsq]
/-- Ordered orthogonal eigendecomposition $\mathrm{sym}(\widetilde{\mathcal{Z}}_1) =
\Xi\,\mathrm{diag}(2, -4)\,\Xi^\top$. -/
theorem toyZ1_symPart_eigendecomp : (projPHDMDZ1 (1 : Matrix (Fin 2) (Fin 2) ℝ) toyT 1 toyZ).symPart
    = toyXi * Matrix.diagonal ![2, -4] * toyXiᵀ := by
  rw [toyZ1_symPart_eq, toyXi_def]; have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, transpose_apply, diagonal_apply,
      of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
      one_ne_zero, zero_ne_one] <;> nlinarith [hsq]
private lemma toyT_inv_eq : toyT⁻¹ = Matrix.diagonal ![1, 1 / 2] := by
  rw [toyT_def, inv_diagonal_of_pos (fun i ↦ by fin_cases i <;> norm_num)]
  ext i j; fin_cases i <;> fin_cases j <;> simp
/-- Closed-form skew-symmetric projected solution evaluates to `toyJStar` on `(toyZ, toyT)`. -/
theorem projPHDMDSkewSol_toy_eq :
    projPHDMDSkewSol (1 : Matrix (Fin 2) (Fin 2) ℝ) toyT 1 toyZ = toyJStar := by
  rw [projPHDMDSkewSol_def, toyZ1_skewPart_eq, toyT_inv_eq, toyJStar_def, transpose_one,
    Matrix.one_mul, Matrix.mul_one]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, diagonal_apply, of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
      one_ne_zero, zero_ne_one] <;> norm_num
/-- Closed-form positive-semidefinite projected solution evaluates to `toyRStar`. -/
theorem projPHDMDPSDSol_toy_eq :
    projPHDMDPSDSol (1 : Matrix (Fin 2) (Fin 2) ℝ) toyT 1 toyZ = toyRStar := by
  rw [projPHDMDPSDSol_def, toyT_inv_eq, toyRStar_def, transpose_one, Matrix.one_mul, Matrix.mul_one]
  set Z₁ := projPHDMDZ1 (1 : Matrix (Fin 2) (Fin 2) ℝ) toyT 1 toyZ
  have hneg_sym : (-Z₁).symPart = toyXi * Matrix.diagonal ![-2, 4] * toyXiᵀ := by
    rw [Matrix.symPart_neg, toyZ1_symPart_eigendecomp]
    have hdiag_neg : -(Matrix.diagonal ![2, -4] : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal ![-2, 4] := by ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [← hdiag_neg, Matrix.mul_neg, Matrix.neg_mul]
  have hpsd_proj : (-Z₁).posSemidefProj = toyXi * Matrix.diagonal ![0, 4] * toyXiᵀ := by
    rw [← Matrix.posSemidefProj_symPart (-Z₁), hneg_sym,
      Matrix.posSemidefProj_conj_orthogonal toyXi_mem_orthogonalGroup,
      Matrix.posSemidefProj_diagonal]
    congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num); rw [hpsd_proj, toyXi_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, transpose_apply, diagonal_apply,
      of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
      one_ne_zero, zero_ne_one] <;> nlinarith [hsq]
/-- **Unique weighted pHDMD optimality on `(toyZ, toyT)`**. -/
theorem isWeightedPHDMDMin_toy_iff (J R : Matrix (Fin 2) (Fin 2) ℝ) :
    IsWeightedPHDMDMin toyZ toyT J R ↔ J = toyJStar ∧ R = toyRStar := by
  have hT_pos : ∀ i : Fin 2, 0 < (![1, 2] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hT_symm : toyT.IsSymm := toyT_def ▸ isSymm_diagonal ![1, 2]
  have hT_unit : IsUnit toyT := toyT_def ▸ isUnit_diagonal_of_pos hT_pos
  have hT_fac : toyT = (1 : Matrix (Fin 2) (Fin 2) ℝ) * toyT * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
    simp
  rw [projPHDMD_isWeightedPHDMDMin_iff Matrix.isOrthonormalCols_one hT_symm hT_unit
    Matrix.isOrthonormalCols_one hT_fac toyZ J R]
  have hJ_sol : toyT⁻¹ * (projPHDMDZ1 1 toyT 1 toyZ).skewPart * toyT⁻¹ = toyJStar := by
    simpa [projPHDMDSkewSol_def] using projPHDMDSkewSol_toy_eq
  have hR_sol : toyT⁻¹ * (-projPHDMDZ1 1 toyT 1 toyZ).posSemidefProj * toyT⁻¹ = toyRStar := by
    simpa [projPHDMDPSDSol_def] using projPHDMDPSDSol_toy_eq
  simp only [transpose_one, Matrix.one_mul, Matrix.mul_one, hJ_sol, hR_sol]
  refine ⟨fun ⟨_, _, hJ, hR⟩ ↦ ⟨hJ, hR⟩, ?_⟩; rintro ⟨rfl, rfl⟩
  exact ⟨by simpa only [projPHDMDSkewSol_toy_eq] using transpose_projPHDMDSkewSol 1 hT_symm 1 toyZ,
    by simpa only [projPHDMDPSDSol_toy_eq] using posSemidef_projPHDMDPSDSol 1 hT_symm 1 toyZ,
    rfl, rfl⟩
/-- Explicit weighted residual matrix `toyTᵀ * toyZ - toyTᵀ * (toyJStar - toyRStar) * toyT`. -/
theorem toy_weighted_residual_eq :
    toyTᵀ * toyZ - toyTᵀ * (toyJStar - toyRStar) * toyT = Matrix.of ![![1, 1], ![1, 1]] := by
  rw [toyT_def, toyZ_def, toyJStar_def, toyRStar_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
/-- Optimal weighted Frobenius residual norm `= 2` on `(toyZ, toyT)`. -/
theorem toy_weighted_optimal_norm_eq :
    ‖toyTᵀ * toyZ - toyTᵀ * (toyJStar - toyRStar) * toyT‖ = 2 := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [toy_weighted_residual_eq, frobenius_norm_sq_real]
  simp only [Fin.sum_univ_two, Fin.isValue, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num
end ToyExample

/-! ### 4. Optimization Problem Relation, `(2, 1)`-Block Modification, Counterexample & Erratum,
Relative Residuals, and Witnesses -/

section ProblemRelationAndNumerics
/-- **Full-row-rank pseudoinverse bound between unweighted and weighted pHDMD residuals**. -/
theorem frobenius_norm_sub_le_pinv_mul_weighted {q k : Type*} [Fintype q] [Fintype k]
    (Z : Matrix q k ℝ) {T : Matrix q k ℝ} (hT : T.rank = Fintype.card q) (J R : Matrix q q ℝ) :
    ‖Z - (J - R) * T‖ ≤ ‖T.pinv‖ * ‖Tᵀ * Z - Tᵀ * (J - R) * T‖ := by
  simpa only [Matrix.mul_sub, ← Matrix.mul_assoc] using
    Matrix.frobenius_norm_le_pinv_mul_transpose_mul_of_rank_eq_card hT (Z - (J - R) * T)
/-- Strict positivity `0 < ‖T.pinv‖` when `T` has full row rank on `[Nonempty q]`. -/
theorem projPHDMD_pinv_norm_pos_of_rank_eq_card {q k : Type*} [Fintype q] [Nonempty q] [Fintype k]
    {T : Matrix q k ℝ} (hT : T.rank = Fintype.card q) : 0 < ‖T.pinv‖ := by
  classical
  refine norm_pos_iff.mpr fun h0 ↦ ?_; have hone := Matrix.mul_pinv_eq_one_of_rank_eq_card hT
  rw [h0, Matrix.mul_zero] at hone; obtain ⟨i₀⟩ := ‹Nonempty q›
  have hi₀ := congrFun (congrFun hone i₀) i₀; simp at hi₀
/-- **Unconditional positive correlation bound** when `T.rank = Fintype.card q`. -/
theorem exists_pos_frobenius_norm_sub_le_weighted {q k : Type*} [Fintype q] [Fintype k]
    (Z : Matrix q k ℝ) {T : Matrix q k ℝ} (hT : T.rank = Fintype.card q) :
    ∃ c > 0, ∀ J R : Matrix q q ℝ, ‖Z - (J - R) * T‖ ≤ c * ‖Tᵀ * Z - Tᵀ * (J - R) * T‖ := by
  rcases isEmpty_or_nonempty q with hq | hq
  · exact ⟨1, one_pos, fun J R ↦ by
      rw [Subsingleton.elim (Z - (J - R) * T) 0, norm_zero]; positivity⟩
  · exact ⟨‖T.pinv‖, projPHDMD_pinv_norm_pos_of_rank_eq_card hT,
      frobenius_norm_sub_le_pinv_mul_weighted Z hT⟩
/-- **Rank-deficient `Fin 2` sharpness counterexample** at `T = Matrix.diagonal ![1, 0]`. -/
theorem not_exists_correlation_bound_of_rank_lt_fin_two :
    let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0]]
    T.rank = 1 ∧ ¬ ∃ c : ℝ, ∀ J R : Matrix (Fin 2) (Fin 2) ℝ, Jᵀ = -J → R.PosSemidef →
      ‖Z - (J - R) * T‖ ≤ c * ‖Tᵀ * Z - Tᵀ * (J - R) * T‖ := by
  intro T Z; let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv
  have he0 : e.symm 0 = Sum.inl 0 := rfl; have he1 : e.symm 1 = Sum.inr 0 := rfl
  have hSVD : Matrix.IsBlockSVD e e T 1 (fun _ : Fin 1 ↦ 1) 1 := by
    rw [Matrix.isBlockSVD_iff]
    refine ⟨Submonoid.one_mem _, Submonoid.one_mem _, fun _ ↦ one_pos, ?_⟩
    rw [Matrix.one_mul, transpose_one, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [T, e, he0, he1]
  refine ⟨by simpa using hSVD.rank_eq, ?_⟩; rintro ⟨c, hc⟩
  have h0 := hc 0 0 (by simp) Matrix.PosSemidef.zero
  have hTZ : Tᵀ * Z - Tᵀ * ((0 : Matrix (Fin 2) (Fin 2) ℝ) - 0) * T = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [T, Z, Matrix.mul_apply, Fin.sum_univ_two]
  have hZ_norm : ‖Z - ((0 : Matrix (Fin 2) (Fin 2) ℝ) - 0) * T‖ ^ 2 = 1 := by
    simp only [sub_zero, Matrix.zero_mul, Z, frobenius_norm_sq_real, Fin.sum_univ_two, Fin.isValue,
      of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  rw [hTZ, norm_zero, mul_zero] at h0
  rw [le_antisymm h0 (norm_nonneg _)] at hZ_norm; norm_num at hZ_norm

/-- **Rank-deficient `(2, 1)`-modified skew-symmetric matrix** (`J₂₁ = Z₂₁ * diagonal d⁻¹`). -/
noncomputable def projPHDMDSkewMod {q k r n₂ m₂ : Type*} [Fintype q] [Fintype k]
    [Fintype r] [DecidableEq r] (eRow : r ⊕ n₂ ≃ q) (eCol : r ⊕ m₂ ≃ k)
    (V : Matrix q q ℝ) (d : r → ℝ) (W : Matrix k k ℝ) (Z : Matrix q k ℝ) : Matrix q q ℝ :=
  V * reindex eRow eRow (fromBlocks
    ((diagonal d)⁻¹ * (diagonal d * Matrix.blockX eCol eRow W V Z).skewPart * (diagonal d)⁻¹)
    (-(Matrix.blockZ eCol eRow W V Z * diagonal d⁻¹)ᵀ)
    (Matrix.blockZ eCol eRow W V Z * diagonal d⁻¹) 0) * Vᵀ
theorem projPHDMDSkewMod_def {q k r n₂ m₂ : Type*} [Fintype q] [Fintype k]
    [Fintype r] [DecidableEq r] (eRow : r ⊕ n₂ ≃ q) (eCol : r ⊕ m₂ ≃ k)
    (V : Matrix q q ℝ) (d : r → ℝ) (W : Matrix k k ℝ) (Z : Matrix q k ℝ) :
    projPHDMDSkewMod eRow eCol V d W Z = V * reindex eRow eRow (fromBlocks
      ((diagonal d)⁻¹ * (diagonal d * Matrix.blockX eCol eRow W V Z).skewPart * (diagonal d)⁻¹)
      (-(Matrix.blockZ eCol eRow W V Z * diagonal d⁻¹)ᵀ)
      (Matrix.blockZ eCol eRow W V Z * diagonal d⁻¹) 0) * Vᵀ := by rfl
/-- `Papers.arxiv_2204_13474.projPHDMDSkewMod` is skew-symmetric (`J_modᵀ = -J_mod`). -/
theorem transpose_projPHDMDSkewMod {q k r n₂ m₂ : Type*} [Fintype q] [Fintype k]
    [Fintype r] [DecidableEq r] (eRow : r ⊕ n₂ ≃ q) (eCol : r ⊕ m₂ ≃ k)
    (V : Matrix q q ℝ) (d : r → ℝ) (W : Matrix k k ℝ) (Z : Matrix q k ℝ) :
    (projPHDMDSkewMod eRow eCol V d W Z)ᵀ = -projPHDMDSkewMod eRow eCol V d W Z := by
  rw [projPHDMDSkewMod_def, transpose_mul, transpose_mul, transpose_transpose,
    transpose_reindex_fromBlocks_real]
  set J₁₁ := (diagonal d)⁻¹ * (diagonal d * Matrix.blockX eCol eRow W V Z).skewPart * (diagonal d)⁻¹
  set J₂₁ := Matrix.blockZ eCol eRow W V Z * diagonal d⁻¹
  have hJ₁₁ : J₁₁ᵀ = -J₁₁ := by
    have hinvT : ((diagonal d)⁻¹)ᵀ = (diagonal d)⁻¹ := transpose_inv_of_isSymm (isSymm_diagonal d)
    simp only [J₁₁, transpose_mul, hinvT, Matrix.transpose_skewPart, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_assoc]
  have hneg : fromBlocks J₁₁ᵀ J₂₁ᵀ (-J₂₁ᵀ)ᵀ (0 : Matrix n₂ n₂ ℝ)ᵀ =
      -fromBlocks J₁₁ (-J₂₁ᵀ) J₂₁ 0 := by
    rw [hJ₁₁, transpose_neg, transpose_transpose, transpose_zero]; ext (a | a) (b | b) <;> simp
  have hre : reindex eRow eRow (-fromBlocks J₁₁ (-J₂₁ᵀ) J₂₁ 0) =
      -reindex eRow eRow (fromBlocks J₁₁ (-J₂₁ᵀ) J₂₁ 0) := by ext i j; simp
  rw [hneg, hre, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
section BlockSVDModification
variable {q k r n₂ m₂ : Type*} [Fintype q] [DecidableEq q] [Fintype k] [DecidableEq k]
  [Fintype r] [DecidableEq r] {eRow : r ⊕ n₂ ≃ q} {eCol : r ⊕ m₂ ≃ k}
  {T : Matrix q k ℝ} {V : Matrix q q ℝ} {d : r → ℝ} {W : Matrix k k ℝ}
private lemma frobenius_norm_sq_blocks_orthogonal [Fintype n₂] [Fintype m₂]
    (eRow : r ⊕ n₂ ≃ q) (eCol : r ⊕ m₂ ≃ k)
    (hV : V ∈ orthogonalGroup q ℝ) (hW : W ∈ orthogonalGroup k ℝ) (M : Matrix q k ℝ) :
    ‖M‖ ^ 2 = ‖Matrix.blockX eCol eRow W V M‖ ^ 2 + ‖Matrix.blockY eCol eRow W V M‖ ^ 2 +
      ‖Matrix.blockZ eCol eRow W V M‖ ^ 2 + ‖Matrix.blockW eCol eRow W V M‖ ^ 2 := by
  have hnorm : ‖M‖ ^ 2 = ‖Vᵀ * M * W‖ ^ 2 := by
    rw [frobenius_norm_sq_trace_real, frobenius_norm_sq_trace_real]
    have h1 : (Vᵀ * M * W)ᵀ * (Vᵀ * M * W) = Wᵀ * (Mᵀ * (V * Vᵀ) * M * W) := by
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    have h2 : Mᵀ * M * W * Wᵀ = Mᵀ * M * (W * Wᵀ) := by simp only [Matrix.mul_assoc]
    rw [h1, (mem_orthogonalGroup_iff _ _).mp hV, Matrix.mul_one, trace_mul_comm Wᵀ, h2,
      (mem_orthogonalGroup_iff _ _).mp hW, Matrix.mul_one]
  rw [hnorm, frobenius_norm_sq_real (Vᵀ * M * W), ← eRow.sum_comp]
  have hinner : ∑ a : r ⊕ n₂, ∑ j : k, (Vᵀ * M * W) (eRow a) j ^ 2 =
      ∑ a : r ⊕ n₂, ∑ b : r ⊕ m₂, (Vᵀ * M * W) (eRow a) (eCol b) ^ 2 :=
    Finset.sum_congr rfl fun a _ ↦ by rw [← eCol.sum_comp]
  rw [hinner]; simp only [frobenius_norm_sq_real, Fintype.sum_sum_type, Matrix.blockX_apply,
    Matrix.blockY_apply, Matrix.blockZ_apply, Matrix.blockW_apply, Finset.sum_add_distrib]; ac_rfl
/-- **Four-block unweighted Frobenius residual identity under `Matrix.IsBlockSVD`**. -/
theorem projPHDMD_unweighted_norm_sq_blocks [Fintype n₂] [Fintype m₂]
    (hSVD : Matrix.IsBlockSVD eRow eCol T V d W) (Z : Matrix q k ℝ) (J R : Matrix q q ℝ) :
    ‖Z - (J - R) * T‖ ^ 2 = ‖Matrix.blockX eCol eRow W V Z -
        (Matrix.blockX eRow eRow V V J - Matrix.blockX eRow eRow V V R) * diagonal d‖ ^ 2 +
      ‖Matrix.blockY eCol eRow W V Z‖ ^ 2 + ‖Matrix.blockZ eCol eRow W V Z -
        (Matrix.blockZ eRow eRow V V J - Matrix.blockZ eRow eRow V V R) * diagonal d‖ ^ 2 +
      ‖Matrix.blockW eCol eRow W V Z‖ ^ 2 := by
  rw [frobenius_norm_sq_blocks_orthogonal eRow eCol hSVD.mem_orthogonalGroup_left
    hSVD.mem_orthogonalGroup_right]
  set S := reindex eRow eCol (fromBlocks (diagonal d) 0 0 0); set N := Vᵀ * (J - R) * V
  have hprod : Vᵀ * (Z - (J - R) * T) * W = Vᵀ * Z * W - N * S := by
    rw [Matrix.mul_sub, Matrix.sub_mul]; congr 1
    calc Vᵀ * ((J - R) * T) * W = N * S * (Wᵀ * W) := by
          rw [hSVD.eq_mul]; simp only [N, S, Matrix.mul_assoc]
      _ = N * S := by rw [hSVD.transpose_mul_right, Matrix.mul_one]
  have hentry (a : r ⊕ n₂) (b : r ⊕ m₂) : (N * S) (eRow a) (eCol b) =
      ∑ c : r ⊕ n₂, N (eRow a) (eRow c) * fromBlocks (diagonal d) 0 0 0 c b := by
    rw [Matrix.mul_apply, ← eRow.sum_comp]; exact Finset.sum_congr rfl fun c _ ↦ by simp [S]
  have hbX : Matrix.blockX eCol eRow W V (Z - (J - R) * T) = Matrix.blockX eCol eRow W V Z -
      (Matrix.blockX eRow eRow V V J - Matrix.blockX eRow eRow V V R) * diagonal d := by
    ext i j; rw [Matrix.blockX_apply, hprod, Matrix.sub_apply, hentry]
    simp only [Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₁, Matrix.zero_apply,
      mul_zero, Finset.sum_const_zero, add_zero, Matrix.mul_apply, Matrix.blockX_apply, N,
      Matrix.mul_sub, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hbY : Matrix.blockY eCol eRow W V (Z - (J - R) * T) = Matrix.blockY eCol eRow W V Z := by
    ext i j; rw [Matrix.blockY_apply, hprod, Matrix.sub_apply, hentry]; simp [Matrix.blockY_apply]
  have hbZ : Matrix.blockZ eCol eRow W V (Z - (J - R) * T) = Matrix.blockZ eCol eRow W V Z -
      (Matrix.blockZ eRow eRow V V J - Matrix.blockZ eRow eRow V V R) * diagonal d := by
    ext i j; rw [Matrix.blockZ_apply, hprod, Matrix.sub_apply, hentry]
    simp only [Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₁, Matrix.zero_apply,
      mul_zero, Finset.sum_const_zero, add_zero, Matrix.mul_apply, Matrix.blockZ_apply, N,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hbW : Matrix.blockW eCol eRow W V (Z - (J - R) * T) = Matrix.blockW eCol eRow W V Z := by
    ext i j; rw [Matrix.blockW_apply, hprod, Matrix.sub_apply, hentry]; simp [Matrix.blockW_apply]
  rw [hbX, hbY, hbZ, hbW]
/-- **Preservation of weighted pHDMD optimality under `(2, 1)`-block modification**. -/
theorem isWeightedPHDMDMin_projPHDMDSkewMod
    (hSVD : Matrix.IsBlockSVD eRow eCol T V d W) (Z : Matrix q k ℝ) :
    let V₁ := Matrix.colBlockLeft eRow V; let W₁ := Matrix.colBlockLeft eCol W
    IsWeightedPHDMDMin Z T (projPHDMDSkewMod eRow eCol V d W Z)
      (projPHDMDPSDSol V₁ (diagonal d) W₁ Z) := by
  classical
  intro V₁ W₁
  let _ : Fintype m₂ := Fintype.ofInjective (eCol ∘ Sum.inr) (eCol.injective.comp Sum.inr_injective)
  obtain ⟨hV₁, hS_symm, hS_unit, hT, hW₁, _, _, _, hZ₁, _⟩ :=
    projPHDMD_isBlockSVD_skinny_bridge hSVD Z
  rw [projPHDMD_isWeightedPHDMDMin_iff hV₁ hS_symm hS_unit hW₁ hT Z]
  have hV := hSVD.mem_orthogonalGroup_left; have hV₁_eq := Matrix.isOrthonormalCols_iff.mp hV₁
  have hJ_blk : V₁ᵀ * projPHDMDSkewMod eRow eCol V d W Z * V₁ =
      (diagonal d)⁻¹ * (projPHDMDZ1 V₁ (diagonal d) W₁ Z).skewPart * (diagonal d)⁻¹ := by
    have hbx : V₁ᵀ * projPHDMDSkewMod eRow eCol V d W Z * V₁ =
        Matrix.blockX eRow eRow V V (projPHDMDSkewMod eRow eCol V d W Z) := by
      ext i j; simp [V₁, Matrix.blockX_apply, Matrix.mul_apply]
    rw [hbx, projPHDMDSkewMod_def, ← Matrix.blockReconstruct_def,
      Matrix.blockX_blockReconstruct hV hV, hZ₁]
  set R₁₁ := (diagonal d)⁻¹ * (-projPHDMDZ1 V₁ (diagonal d) W₁ Z).posSemidefProj * (diagonal d)⁻¹
  have hR_blk : V₁ᵀ * projPHDMDPSDSol V₁ (diagonal d) W₁ Z * V₁ = R₁₁ := by
    calc V₁ᵀ * projPHDMDPSDSol V₁ (diagonal d) W₁ Z * V₁
        = (V₁ᵀ * V₁) * R₁₁ * (V₁ᵀ * V₁) := by
            rw [projPHDMDPSDSol_def]; simp only [R₁₁, Matrix.mul_assoc]
      _ = R₁₁ := by rw [hV₁_eq, Matrix.one_mul, Matrix.mul_one]
  exact ⟨transpose_projPHDMDSkewMod eRow eCol V d W Z,
    posSemidef_projPHDMDPSDSol V₁ hS_symm W₁ Z, hJ_blk, hR_blk⟩
/-- **Exact unweighted Frobenius residual improvement by `‖Z₂₁‖ ^ 2`** via `projPHDMDSkewMod`. -/
theorem projPHDMDSkewMod_unweighted_norm_sq_improvement [Fintype n₂]
    (hSVD : Matrix.IsBlockSVD eRow eCol T V d W) (Z : Matrix q k ℝ) :
    let V₁ := Matrix.colBlockLeft eRow V; let W₁ := Matrix.colBlockLeft eCol W
    let Js := projPHDMDSkewSol V₁ (diagonal d) W₁ Z; let Rs := projPHDMDPSDSol V₁ (diagonal d) W₁ Z
    ‖Z - (Js - Rs) * T‖ ^ 2 = ‖Z - (projPHDMDSkewMod eRow eCol V d W Z - Rs) * T‖ ^ 2 +
      ‖Matrix.blockZ eCol eRow W V Z‖ ^ 2 := by
  classical
  intro V₁ W₁ Js Rs
  let _ : Fintype m₂ := Fintype.ofInjective (eCol ∘ Sum.inr) (eCol.injective.comp Sum.inr_injective)
  have hV := hSVD.mem_orthogonalGroup_left
  obtain ⟨_, _, _, _, _, _, _, _, hZ₁, _⟩ := projPHDMD_isBlockSVD_skinny_bridge hSVD Z
  set J₁₁ := (diagonal d)⁻¹ * (projPHDMDZ1 V₁ (diagonal d) W₁ Z).skewPart * (diagonal d)⁻¹
  set R₁₁ := (diagonal d)⁻¹ * (-projPHDMDZ1 V₁ (diagonal d) W₁ Z).posSemidefProj * (diagonal d)⁻¹
  have hJs_rec : Js = Matrix.blockReconstruct eRow eRow V V J₁₁ 0 0 0 := by
    rw [Matrix.blockReconstruct_eq_sum]; simp [Js, projPHDMDSkewSol_def, J₁₁, V₁, Matrix.mul_assoc]
  have hRs_rec : Rs = Matrix.blockReconstruct eRow eRow V V R₁₁ 0 0 0 := by
    rw [Matrix.blockReconstruct_eq_sum]; simp [Rs, projPHDMDPSDSol_def, R₁₁, V₁, Matrix.mul_assoc]
  have hJmod_rec : projPHDMDSkewMod eRow eCol V d W Z = Matrix.blockReconstruct eRow eRow V V J₁₁
      (-(Matrix.blockZ eCol eRow W V Z * diagonal d⁻¹)ᵀ)
      (Matrix.blockZ eCol eRow W V Z * diagonal d⁻¹) 0 := by
    rw [projPHDMDSkewMod_def, ← Matrix.blockReconstruct_def, ← hZ₁]
  have hdd : diagonal d⁻¹ * diagonal d = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
    exact inv_mul_cancel₀ (hSVD.pos i).ne'
  rw [projPHDMD_unweighted_norm_sq_blocks hSVD Z Js Rs,
    projPHDMD_unweighted_norm_sq_blocks hSVD Z (projPHDMDSkewMod eRow eCol V d W Z) Rs,
    hJs_rec, hRs_rec, hJmod_rec]; simp only [Matrix.blockX_blockReconstruct hV hV,
    Matrix.blockZ_blockReconstruct hV hV, sub_zero, Matrix.zero_mul, Matrix.mul_assoc, hdd,
    Matrix.mul_one, sub_self, norm_zero, zero_pow two_ne_zero, add_zero]; ring
end BlockSVDModification
/-- First-iterate skew-symmetric Procrustes matrix $\widetilde{\mathcal{J}}^{(1)}$. -/
noncomputable def toyJIter1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1 / 5], ![1 / 5, 0]]
theorem toyJIter1_def : toyJIter1 = Matrix.of ![![0, -1 / 5], ![1 / 5, 0]] := by rfl
/-- Exact unweighted pHDMD residual norm `‖toyZ - (toyJStar - toyRStar) * toyT‖ = √(5 / 2)`. -/
theorem toy_unweighted_norm_star_eq : ‖toyZ - (toyJStar - toyRStar) * toyT‖ = √(5 / 2) := by
  have hmat : toyZ - (toyJStar - toyRStar) * toyT = Matrix.of ![![1, 1], ![1 / 2, 1 / 2]] := by
    rw [toyZ_def, toyJStar_def, toyRStar_def, toyT_def]; ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, diagonal_apply,
        of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
        one_ne_zero, zero_ne_one] <;> norm_num
  have hsq : ‖toyZ - (toyJStar - toyRStar) * toyT‖ ^ 2 = 5 / 2 := by
    rw [hmat, frobenius_norm_sq_real]
    simp only [Fin.sum_univ_two, Fin.isValue, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma toy_skew_procrustes_norm_sq_eq {J : Matrix (Fin 2) (Fin 2) ℝ} (hJ : Jᵀ = -J) :
    ‖(toyZ + toyRStar * toyT) - J * toyT‖ ^ 2 = 5 * (J 1 0 - 1 / 5) ^ 2 + 41 / 20 := by
  have h00 : J 0 0 = 0 := by
    have h := congrFun (congrFun hJ 0) 0
    simp only [transpose_apply, Matrix.neg_apply] at h; linarith
  have h11 : J 1 1 = 0 := by
    have h := congrFun (congrFun hJ 1) 1
    simp only [transpose_apply, Matrix.neg_apply] at h; linarith
  have h01 : J 0 1 = -J 1 0 := by
    simpa only [transpose_apply, Matrix.neg_apply] using congrFun (congrFun hJ 1) 0
  rw [frobenius_norm_sq_real, toyZ_def, toyRStar_def, toyT_def]
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
    diagonal_apply, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, one_ne_zero,
    zero_ne_one, h00, h11, h01]; ring
private lemma skewSymm_toyJIter1 : toyJIter1ᵀ = -toyJIter1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toyJIter1_def] <;> norm_num
/-- `Papers.arxiv_2204_13474.toyJIter1` solves `Matrix.IsSkewProcrustesMin toyT
(toyZ + toyRStar * toyT)`. -/
theorem toy_isSkewProcrustesMin_iter1 :
    Matrix.IsSkewProcrustesMin toyT (toyZ + toyRStar * toyT) toyJIter1 := by
  rw [Matrix.isSkewProcrustesMin_iff]
  refine ⟨skewSymm_toyJIter1, fun J' hJ' ↦ le_of_sq_le_sq ?_ (norm_nonneg _)⟩
  rw [toy_skew_procrustes_norm_sq_eq skewSymm_toyJIter1, toy_skew_procrustes_norm_sq_eq hJ']
  have h10 : toyJIter1 1 0 = 1 / 5 := by simp [toyJIter1_def]
  rw [h10]; linarith [sq_nonneg (J' 1 0 - 1 / 5)]

/-- **Exact repaired unweighted pHDMD residual norm at `(toyJIter1, toyRStar)`**: `√(41 / 20)`. -/
theorem toy_unweighted_norm_iter1_eq : ‖toyZ - (toyJIter1 - toyRStar) * toyT‖ = √(41 / 20) := by
  have hsub : toyZ - (toyJIter1 - toyRStar) * toyT =
      (toyZ + toyRStar * toyT) - toyJIter1 * toyT := by rw [Matrix.sub_mul]; abel
  have hsq : ‖toyZ - (toyJIter1 - toyRStar) * toyT‖ ^ 2 = 41 / 20 := by
    rw [hsub, toy_skew_procrustes_norm_sq_eq skewSymm_toyJIter1]
    have h10 : toyJIter1 1 0 = 1 / 5 := by simp [toyJIter1_def]
    rw [h10]; norm_num
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- Strict unweighted improvement `√(41 / 20) < √(5 / 2)`. -/
theorem toy_unweighted_norm_iter1_lt_star :
    ‖toyZ - (toyJIter1 - toyRStar) * toyT‖ < ‖toyZ - (toyJStar - toyRStar) * toyT‖ := by
  rw [toy_unweighted_norm_iter1_eq, toy_unweighted_norm_star_eq]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- **Erratum refutation**: `‖toyZ - (toyJIter1 - toyRStar) * toyT‖ ≠ √(200 / 105)`. -/
theorem toy_unweighted_norm_iter1_ne_erratum :
    ‖toyZ - (toyJIter1 - toyRStar) * toyT‖ ≠ √(200 / 105) := by
  rw [toy_unweighted_norm_iter1_eq]; intro heq; have hsq := congrArg (· ^ 2) heq
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

section RelativeResiduals
variable {q k : Type*} [Fintype q] [Fintype k]

/-- Relative iterate step-change stopping functional. -/
noncomputable def phDMDRelStepChange (J_prev J_curr R_prev R_curr : Matrix q q ℝ) : ℝ :=
  ‖J_curr - J_prev‖ / ‖J_curr‖ + ‖R_curr - R_prev‖ / ‖R_curr‖
theorem phDMDRelStepChange_def (J_prev J_curr R_prev R_curr : Matrix q q ℝ) :
    phDMDRelStepChange J_prev J_curr R_prev R_curr =
      ‖J_curr - J_prev‖ / ‖J_curr‖ + ‖R_curr - R_prev‖ / ‖R_curr‖ := by rfl
/-- Relative unweighted pHDMD cost functional $f(J, R)$. -/
noncomputable def phDMDRelCost (Z T : Matrix q k ℝ) (J R : Matrix q q ℝ) : ℝ :=
  ‖Z - (J - R) * T‖ / ‖Z‖
theorem phDMDRelCost_def (Z T : Matrix q k ℝ) (J R : Matrix q q ℝ) :
    phDMDRelCost Z T J R = ‖Z - (J - R) * T‖ / ‖Z‖ := by rfl
/-- Relative weighted pHDMD cost functional $f_T(J, R)$. -/
noncomputable def phDMDWeightedRelCost (Z T : Matrix q k ℝ) (J R : Matrix q q ℝ) : ℝ :=
  ‖Tᵀ * Z - Tᵀ * (J - R) * T‖ / ‖Tᵀ * Z‖
theorem phDMDWeightedRelCost_def (Z T : Matrix q k ℝ) (J R : Matrix q q ℝ) :
    phDMDWeightedRelCost Z T J R = ‖Tᵀ * Z - Tᵀ * (J - R) * T‖ / ‖Tᵀ * Z‖ := by rfl

/-- Guarded zero characterization of `Papers.arxiv_2204_13474.phDMDRelStepChange`. -/
theorem phDMDRelStepChange_eq_zero_iff {J_prev J_curr R_prev R_curr : Matrix q q ℝ}
    (hJ : J_curr ≠ 0) (hR : R_curr ≠ 0) :
    phDMDRelStepChange J_prev J_curr R_prev R_curr = 0 ↔ J_curr = J_prev ∧ R_curr = R_prev := by
  rw [phDMDRelStepChange_def, add_eq_zero_iff_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))
    (div_nonneg (norm_nonneg _) (norm_nonneg _)), div_eq_zero_iff, div_eq_zero_iff]
  simp only [norm_eq_zero, hJ, hR, or_false, sub_eq_zero]
/-- Guarded zero characterization of `Papers.arxiv_2204_13474.phDMDRelCost` when `Z ≠ 0`. -/
theorem phDMDRelCost_eq_zero_iff {Z T : Matrix q k ℝ} (hZ : Z ≠ 0) (J R : Matrix q q ℝ) :
    phDMDRelCost Z T J R = 0 ↔ (J - R) * T = Z := by
  rw [phDMDRelCost_def, div_eq_zero_iff, norm_eq_zero, norm_eq_zero]
  simp only [hZ, or_false, sub_eq_zero, eq_comm]
/-- Guarded zero characterization of `Papers.arxiv_2204_13474.phDMDWeightedRelCost` when
`Tᵀ * Z ≠ 0`. -/
theorem phDMDWeightedRelCost_eq_zero_iff {Z T : Matrix q k ℝ} (hTZ : Tᵀ * Z ≠ 0)
    (J R : Matrix q q ℝ) : phDMDWeightedRelCost Z T J R = 0 ↔ Tᵀ * (J - R) * T = Tᵀ * Z := by
  rw [phDMDWeightedRelCost_def, div_eq_zero_iff, norm_eq_zero, norm_eq_zero]
  simp only [hTZ, or_false, sub_eq_zero, eq_comm]
/-- Guarded order-preserving equivalence for `Papers.arxiv_2204_13474.phDMDRelCost` when
`Z ≠ 0`. -/
theorem phDMDRelCost_le_iff {Z : Matrix q k ℝ} (hZ : Z ≠ 0) (T : Matrix q k ℝ)
    (J R J' R' : Matrix q q ℝ) : phDMDRelCost Z T J R ≤ phDMDRelCost Z T J' R' ↔
      ‖Z - (J - R) * T‖ ≤ ‖Z - (J' - R') * T‖ := by
  rw [phDMDRelCost_def, phDMDRelCost_def, div_le_div_iff_of_pos_right (norm_pos_iff.mpr hZ)]
/-- Guarded order-preserving equivalence for `Papers.arxiv_2204_13474.phDMDWeightedRelCost`
when `Tᵀ * Z ≠ 0`. -/
theorem phDMDWeightedRelCost_le_iff {Z T : Matrix q k ℝ} (hTZ : Tᵀ * Z ≠ 0)
    (J R J' R' : Matrix q q ℝ) : phDMDWeightedRelCost Z T J R ≤ phDMDWeightedRelCost Z T J' R' ↔
      ‖Tᵀ * Z - Tᵀ * (J - R) * T‖ ≤ ‖Tᵀ * Z - Tᵀ * (J' - R') * T‖ := by
  rw [phDMDWeightedRelCost_def, phDMDWeightedRelCost_def,
    div_le_div_iff_of_pos_right (norm_pos_iff.mpr hTZ)]
/-- **Full-row-rank bound between relative unweighted and weighted pHDMD costs**. -/
theorem phDMDRelCost_le_pinv_mul_weightedRelCost {Z T : Matrix q k ℝ}
    (hT : T.rank = Fintype.card q) (hZ : Z ≠ 0) (hTZ : Tᵀ * Z ≠ 0) (J R : Matrix q q ℝ) :
    phDMDRelCost Z T J R ≤ (‖T.pinv‖ * ‖Tᵀ * Z‖ / ‖Z‖) * phDMDWeightedRelCost Z T J R := by
  have hrhs : (‖T.pinv‖ * ‖Tᵀ * Z‖ / ‖Z‖) * phDMDWeightedRelCost Z T J R =
      (‖T.pinv‖ * ‖Tᵀ * Z - Tᵀ * (J - R) * T‖) / ‖Z‖ := by
    rw [phDMDWeightedRelCost_def]; field_simp [norm_ne_zero_iff.mpr hTZ]
  rw [phDMDRelCost_def, hrhs, div_le_div_iff_of_pos_right (norm_pos_iff.mpr hZ)]
  exact frobenius_norm_sub_le_pinv_mul_weighted Z hT J R
end RelativeResiduals

section TransferFunctionNorms

/-- Continuous-time LTI transfer function $\mathcal{G}(s) = C (s I - A)^{-1} B + D$. -/
noncomputable def ltiTransferFunc {n m p : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (s : ℂ) : Matrix p m ℂ :=
  C.map Complex.ofReal * (s • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹ *
    B.map Complex.ofReal + D.map Complex.ofReal

theorem ltiTransferFunc_def {n m p : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ) (s : ℂ) :
    ltiTransferFunc A B C D s =
      C.map Complex.ofReal * (s • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹ *
        B.map Complex.ofReal + D.map Complex.ofReal := by rfl

/-- $\mathcal{H}_2$ system norm
$\|\mathcal{G}\|_{\mathcal{H}_2} = \left(\frac{1}{2\pi}\int_{-\infty}^{\infty}
\|\mathcal{G}(\mathrm{i}\omega)\|_{\mathrm{F}}^2\,\mathrm{d}\omega\right)^{1/2}$. -/
noncomputable def transferFuncH2Norm {m p : Type*} [Fintype m] [Fintype p]
    (G : ℂ → Matrix p m ℂ) : ℝ :=
  Real.sqrt ((1 / (2 * Real.pi)) * ∫ ω : ℝ, ‖G (Complex.I * (ω : ℂ))‖ ^ 2)

theorem transferFuncH2Norm_def {m p : Type*} [Fintype m] [Fintype p]
    (G : ℂ → Matrix p m ℂ) :
    transferFuncH2Norm G =
      Real.sqrt ((1 / (2 * Real.pi)) * ∫ ω : ℝ, ‖G (Complex.I * (ω : ℂ))‖ ^ 2) := by rfl

/-- Nonnegativity $0 \le \|\mathcal{G}\|_{\mathcal{H}_2}$ of the $\mathcal{H}_2$ norm. -/
theorem transferFuncH2Norm_nonneg {m p : Type*} [Fintype m] [Fintype p]
    (G : ℂ → Matrix p m ℂ) : 0 ≤ transferFuncH2Norm G :=
  Real.sqrt_nonneg _

/-- Zero transfer function has vanishing $\mathcal{H}_2$ norm. -/
@[simp] theorem transferFuncH2Norm_zero {m p : Type*} [Fintype m] [Fintype p] :
    transferFuncH2Norm (fun _ : ℂ ↦ (0 : Matrix p m ℂ)) = 0 := by
  simp [transferFuncH2Norm_def]

/-- $\mathcal{H}_\infty$ system norm
$\|\mathcal{G}\|_{\mathcal{H}_\infty} = \sup_{\omega \in \mathbb{R}}
\|\mathcal{G}(\mathrm{i}\omega)\|_{\mathrm{F}}$. -/
noncomputable def transferFuncHInfNorm {m p : Type*} [Fintype m] [Fintype p]
    (G : ℂ → Matrix p m ℂ) : ℝ :=
  ⨆ ω : ℝ, ‖G (Complex.I * (ω : ℂ))‖

theorem transferFuncHInfNorm_def {m p : Type*} [Fintype m] [Fintype p]
    (G : ℂ → Matrix p m ℂ) :
    transferFuncHInfNorm G = ⨆ ω : ℝ, ‖G (Complex.I * (ω : ℂ))‖ := by rfl

/-- Nonnegativity $0 \le \|\mathcal{G}\|_{\mathcal{H}_\infty}$ of the $\mathcal{H}_\infty$ norm. -/
theorem transferFuncHInfNorm_nonneg {m p : Type*} [Fintype m] [Fintype p]
    (G : ℂ → Matrix p m ℂ) : 0 ≤ transferFuncHInfNorm G :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _

/-- Zero transfer function has vanishing $\mathcal{H}_\infty$ norm. -/
@[simp] theorem transferFuncHInfNorm_zero {m p : Type*} [Fintype m] [Fintype p] :
    transferFuncHInfNorm (fun _ : ℂ ↦ (0 : Matrix p m ℂ)) = 0 := by
  simp [transferFuncHInfNorm_def]

/-- Pointwise frequency-response Frobenius norm bound
$\|\mathcal{G}(\mathrm{i}\omega)\|_{\mathrm{F}} \le \|\mathcal{G}\|_{\mathcal{H}_\infty}$
under upper boundedness on the imaginary axis. -/
theorem frobenius_norm_le_transferFuncHInfNorm {m p : Type*} [Fintype m] [Fintype p]
    {G : ℂ → Matrix p m ℂ} (hG : BddAbove (Set.range fun ω : ℝ ↦ ‖G (Complex.I * (ω : ℂ))‖))
    (ω : ℝ) : ‖G (Complex.I * (ω : ℂ))‖ ≤ transferFuncHInfNorm G :=
  le_ciSup hG ω

end TransferFunctionNorms

/-- Positive `[Nontrivial]` `Fin 2` witness for `Papers.arxiv_2204_13474.IsWeightedPHDMDMin`. -/
theorem isWeightedPHDMDMin_witness_fin_two :
    toyJStar ≠ 0 ∧ toyRStar ≠ 0 ∧ IsWeightedPHDMDMin toyZ toyT toyJStar toyRStar := by
  refine ⟨fun hJ ↦ ?_, fun hR ↦ ?_, (isWeightedPHDMDMin_toy_iff toyJStar toyRStar).mpr ⟨rfl, rfl⟩⟩
  · have h10 := congrFun (congrFun hJ 1) 0; simp [toyJStar_def] at h10
  · have h00 := congrFun (congrFun hR 0) 0; simp [toyRStar_def] at h00
/-- Negative `[Nontrivial]` `Fin 2` witness refuting `Papers.arxiv_2204_13474.IsWeightedPHDMDMin`.
-/
theorem not_isWeightedPHDMDMin_witness_fin_two :
    (0 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = -(0 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (0 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧ ¬ IsWeightedPHDMDMin toyZ toyT 0 0 ∧
      ¬ IsWeightedPHDMDMin (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 0 := by
  refine ⟨by simp, Matrix.PosSemidef.zero, fun hmin ↦ ?_, fun hmin ↦ ?_⟩
  · have h00 := congrFun (congrFun ((isWeightedPHDMDMin_toy_iff 0 0).mp hmin).2 0) 0
    simp [toyRStar_def] at h00
  · have h00 := congrFun (congrFun hmin.1 0) 0; simp at h00; norm_num at h00
end ProblemRelationAndNumerics
end Papers.arxiv_2204_13474
