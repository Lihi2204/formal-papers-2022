module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perfect Y. Gidisu, Michiel E. Hochstenbach,
   "A Restricted SVD Type CUR Decomposition for Matrix Triplets", arXiv:2204.02113 (v5),
   https://arxiv.org/abs/2204.02113, DOI: https://doi.org/10.1137/22m1500666. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_02113.DeimConnections

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Counterexamples for CUR Spectral Norm and RSVD-CUR Error Bounds (`arXiv:2204.02113v5`)

Explicit, machine-checked counterexamples witnessing the three statement discrepancies in
*A Restricted SVD Type CUR Decomposition for Matrix Triplets* (`arXiv:2204.02113v5`,
`RSVD_CUR.tex`), under standard Lean axioms:

1. `errata_L144_cur_spectral_not_minimal` (`RSVD_CUR.tex` L144): Stewart's middle matrix
   `M_* = (Cᵀ C)⁻¹ Cᵀ A Rᵀ (R Rᵀ)⁻¹ = C⁺ A R⁺` minimizes the Frobenius norm `‖A - C M R‖_F`,
   not the spectral norm `Matrix.spectralNorm (A - C * M * R)`.
2. `errata_L420_B_first_bound_false` (`RSVD_CUR.tex` L420, Theorem 1): the claimed first
   upper bound `η_{p_B} * ‖T_{Z₂₂}‖ + η_s * ‖\widehat{T}_Z‖` for `‖B - C_B M_B R_B‖` swaps
   `‖T_{Z₂₂}‖` and `‖\widehat{T}_Z‖` and fails even on a full-rank RSVD satisfying every
   hypothesis.
3. `errata_L421_G_first_bound_false` (`RSVD_CUR.tex` L421, Theorem 1): the claimed first
   upper bound `γ_{k+1} * (η_p * ‖\widehat{T}_W‖ + η_{s_G} * ‖T_{W₂₂}‖)` for
   `‖G - C_G M_G R_G‖` swaps `‖\widehat{T}_W‖` and `‖T_{W₂₂}‖` and fails even on a full-rank
   RSVD satisfying every hypothesis.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2204_02113

/-! ### Private Matrix and Spectral-Norm Helpers -/

private lemma isUnit_of_det_ne_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (h : M.det ≠ 0) : IsUnit M :=
  (Matrix.isUnit_iff_isUnit_det M).mpr (Ne.isUnit h)

private lemma rank_eq_two_of_isUnit {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsUnit M) :
    M.rank = 2 :=
  ((Matrix.rank_eq_card_iff_mulVec_injective M).mpr
    (Matrix.mulVec_injective_iff_isUnit.mpr hM)).trans (Fintype.card_fin 2)

private lemma rank_eq_one_of_fin_one_col {m : ℕ} {C : Matrix (Fin m) (Fin 1) ℝ} (hC : C ≠ 0) :
    C.rank = 1 := by
  obtain ⟨i, hi⟩ : ∃ i : Fin m, C i 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hC (by ext r j; fin_cases j; exact h r)
  refine ((Matrix.rank_eq_card_iff_mulVec_injective C).mpr fun x y hxy ↦ ?_).trans
    (Fintype.card_fin 1)
  have hxy_i := congrFun hxy i
  simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton] at hxy_i
  ext j
  fin_cases j
  exact mul_left_cancel₀ hi hxy_i

private lemma rank_eq_one_of_fin_one_row {n : ℕ} {R : Matrix (Fin 1) (Fin n) ℝ} (hR : R ≠ 0) :
    R.rank = 1 := by
  rw [← Matrix.rank_transpose]
  exact rank_eq_one_of_fin_one_col fun h ↦ hR (by simpa using congrArg Matrix.transpose h)

private lemma abs_apply_le_spectralNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : |M i j| ≤ Matrix.spectralNorm M := by
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
  have he : ‖e‖ = 1 := by simp [e]
  have hcoord : (M.toEuclideanLin e).ofLp i = M i j := by
    simp [e, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have h1 : |M i j| ≤ ‖M.toEuclideanLin e‖ := by
    rw [← hcoord, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (M.toEuclideanLin e) i
  have h2 := Matrix.norm_toEuclideanLin_le_spectralNorm M e
  rw [he, mul_one] at h2
  exact h1.trans h2

private lemma spectralNorm_fin_one (M : Matrix (Fin 1) (Fin 1) ℝ) :
    Matrix.spectralNorm M = |M 0 0| := by
  refine le_antisymm ?_ (abs_apply_le_spectralNorm M 0 0)
  refine (Matrix.spectralNorm_le_iff (abs_nonneg (M 0 0))).mpr fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg x))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
    sq_abs, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
    dotProduct, mul_pow]
  rfl

private lemma spectralNorm_fin2_one_le {M : Matrix (Fin 2) (Fin 1) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hsq : M 0 0 ^ 2 + M 1 0 ^ 2 ≤ c ^ 2) : Matrix.spectralNorm M ≤ c := by
  refine (Matrix.spectralNorm_le_iff hc).mpr fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg x))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Real.norm_eq_abs, sq_abs, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    Matrix.mulVec, dotProduct]
  nlinarith [sq_nonneg (x.ofLp 0)]

private lemma finSplitEquiv_inr_zero {hm : 1 ≤ 2} :
    finSplitEquiv hm (Sum.inr 0) = 1 := by
  ext
  rw [finSplitEquiv_inr]
  rfl

private lemma math_deimIndices_fin2_one_eq_zero (M : Matrix (Fin 2) (Fin 1) ℝ)
    (hM : |M 1 0| < |M 0 0|) : Matrix.deimIndices M = fun _ ↦ 0 := by
  funext j
  obtain rfl : j = Fin.last 0 := Subsingleton.elim _ _
  rw [Matrix.deimIndices_def, Matrix.deimIndicesPrefix_succ, Matrix.deimGreedyStep_def,
    Fin.snoc_last]
  rw [show (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 from rfl]
  set r := Matrix.deimResidual (Matrix.deimPrefixMatrix M 0 (Nat.zero_le 1))
    (Matrix.deimIndicesPrefix M 0 (Nat.zero_le 1)) (fun i : Fin 2 ↦ M i 0)
  have hr : r = fun i : Fin 2 ↦ M i 0 := by
    ext i
    simp [r, Matrix.deimResidual_def]
  have hle := Matrix.le_abs_deimArgmax r 0
  rw [hr] at hle ⊢
  by_contra hne
  have h1 : Matrix.deimArgmax (fun i : Fin 2 ↦ M i 0) = 1 := by
    apply Fin.ext
    have hlt := (Matrix.deimArgmax (fun i : Fin 2 ↦ M i 0)).isLt
    have hne' : (Matrix.deimArgmax (fun i : Fin 2 ↦ M i 0)).val ≠ 0 :=
      fun h0 ↦ hne (Fin.ext h0)
    omega
  rw [h1] at hle
  linarith

/-! ### 1. Counterexample to Spectral-Norm Minimality of Stewart's Middle Matrix -/

/-- The least-squares CUR middle matrix `M_* = (Cᵀ C)⁻¹ Cᵀ A Rᵀ (R Rᵀ)⁻¹ = C⁺ A R⁺` does not in
general minimize the spectral norm `Matrix.spectralNorm (A - C * M * R)`: for
`A = [[1, 1], [1, -1]]`, `p = ![0]`, `s = ![0]`, we have `C.rank = 1`, `R.rank = 1`,
`curMiddlePinv A C R = curMiddleLS A C R = [[1 / 2]]`, while `M = [[1 / 4]]` (of rank `1`) achieves
`Matrix.spectralNorm (A - C * M * R) ≤ 3 / 2 < Matrix.spectralNorm (A - C * M_* * R)`. -/
theorem errata_L144_cur_spectral_not_minimal :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then 1 else -1
    let p : Fin 1 → Fin 2 := fun _ ↦ 0
    let s : Fin 1 → Fin 2 := fun _ ↦ 0
    let C : Matrix (Fin 2) (Fin 1) ℝ := A * Matrix.deimSelectionMatrix p
    let R : Matrix (Fin 1) (Fin 2) ℝ := (Matrix.deimSelectionMatrix s)ᵀ * A
    let M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 4 : ℝ)
    C.rank = 1 ∧ R.rank = 1 ∧ M.rank = 1 ∧
      curMiddlePinv A C R = curMiddleLS A C R ∧
      curMiddleLS A C R = Matrix.of (fun _ _ ↦ (1 / 2 : ℝ)) ∧
      Matrix.spectralNorm (A - C * M * R) ≤ 3 / 2 ∧
      3 / 2 < Matrix.spectralNorm (A - C * curMiddlePinv A C R * R) ∧
      Matrix.spectralNorm (A - C * M * R) <
        Matrix.spectralNorm (A - C * curMiddlePinv A C R * R) := by
  intro A p s C R M
  have hC_eq : C = Matrix.of fun _ _ ↦ (1 : ℝ) := by
    ext i j; fin_cases i; all_goals (fin_cases j; simp [C, A, p, Matrix.mul_apply])
  have hR_eq : R = Matrix.of fun _ _ ↦ (1 : ℝ) := by
    ext i j; fin_cases i; fin_cases j <;> simp [R, A, s, Matrix.transpose_deimSelectionMatrix_mul]
  have hC_ne : C ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [hC_eq] at h00
  have hR_ne : R ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [hR_eq] at h00
  have hM_ne : M ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    norm_num [M] at h00
  have hC_rank : C.rank = 1 := rank_eq_one_of_fin_one_col hC_ne
  have hR_rank : R.rank = 1 := rank_eq_one_of_fin_one_row hR_ne
  have hM_rank : M.rank = 1 := rank_eq_one_of_fin_one_col hM_ne
  have hpinv_eq : curMiddlePinv A C R = curMiddleLS A C R :=
    curMiddlePinv_eq_curMiddleLS A hC_rank hR_rank
  have hCC_eq : Cᵀ * C = Matrix.of fun _ _ ↦ (2 : ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [hC_eq, Matrix.mul_apply]
  have hRR_eq : R * Rᵀ = Matrix.of fun _ _ ↦ (2 : ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [hR_eq, Matrix.mul_apply]
  have hinv2 : (Matrix.of (fun _ _ ↦ (2 : ℝ)) : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ =
      Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have hLS_eq : curMiddleLS A C R = Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := by
    rw [curMiddleLS_def, hCC_eq, hRR_eq, hinv2]
    ext i j; fin_cases i; fin_cases j
    simp [hC_eq, hR_eq, A, Matrix.mul_apply]
    norm_num
  have hspec_M : Matrix.spectralNorm (A - C * M * R) ≤ 3 / 2 := by
    refine (Matrix.spectralNorm_le_iff (by norm_num)).mpr fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Matrix.sub_apply,
      Matrix.mul_apply, hC_eq, hR_eq, M, A]
    norm_num
    nlinarith [sq_nonneg (3 * x.ofLp 0 + x.ofLp 1)]
  have hspec_LS : 3 / 2 < Matrix.spectralNorm (A - C * curMiddlePinv A C R * R) := by
    rw [hpinv_eq, hLS_eq]
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have he₁ : ‖e₁‖ = 1 := by simp [e₁]
    have hnorm := Matrix.norm_toEuclideanLin_le_spectralNorm
      (A - C * Matrix.of (fun _ _ ↦ (1 / 2 : ℝ)) * R) e₁
    rw [he₁, mul_one] at hnorm
    have hsq_e : ‖(A - C * Matrix.of (fun _ _ ↦ (1 / 2 : ℝ)) * R).toEuclideanLin e₁‖ ^ 2 =
        5 / 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Matrix.sub_apply,
        Matrix.mul_apply, hC_eq, hR_eq, A, e₁]
      norm_num
    have hsq_le : (5 / 2 : ℝ) ≤
        Matrix.spectralNorm (A - C * Matrix.of (fun _ _ ↦ (1 / 2 : ℝ)) * R) ^ 2 := by
      rw [← hsq_e]
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    by_contra hle
    push Not at hle
    have hsq2 : Matrix.spectralNorm (A - C * Matrix.of (fun _ _ ↦ (1 / 2 : ℝ)) * R) ^ 2 ≤
        (3 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hle 2
    linarith
  exact ⟨hC_rank, hR_rank, hM_rank, hpinv_eq, hLS_eq, hspec_M, hspec_LS, hspec_M.trans_lt hspec_LS⟩

/-! ### 2. Counterexample to the First `B` Error Bound -/

theorem errata_L420_B_first_bound_false :
    let hm : 1 ≤ 2 := by omega
    let hn : 1 ≤ 2 := by omega
    let hl : 1 ≤ 2 := by omega
    let hd : 1 ≤ 2 := by omega
    let U : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 4 / 5 else 3 / 5)
        else (if j = 0 then -3 / 5 else 4 / 5)
    let V : Matrix (Fin 2) (Fin 2) ℝ := 1
    let QZ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let TZ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else -4 / 9)
        else (if j = 0 then 0 else 1 / 100)
    let QW : Matrix (Fin 2) (Fin 2) ℝ := 1
    let TW : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Z : Matrix (Fin 2) (Fin 2) ℝ := QZ * TZ
    let W : Matrix (Fin 2) (Fin 2) ℝ := QW * TW
    let DA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 1 / 3]
    let DB : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3 / 10, 9 / 10]
    let DG : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 1 / 3]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Z * DA * Wᵀ
    let B : Matrix (Fin 2) (Fin 2) ℝ := Z * DB * Uᵀ
    let G : Matrix (Fin 2) (Fin 2) ℝ := V * DG * Wᵀ
    let R : RestrictedSVD 2 2 2 2 := ⟨U, V, Z, W, DA, DB, DG⟩
    let sel : RsvdCurSelectors 2 2 2 2 1 :=
      ⟨Matrix.deimIndices (leftCols hm R.Z),
        Matrix.deimIndices (leftCols hd R.V),
        Matrix.deimIndices (leftCols hn R.W),
        Matrix.deimIndices (leftCols hl R.U)⟩
    let res := rsvdCurOf A B G sel
    let QZk := leftCols hm QZ
    let QWk := leftCols hn QW
    let Uk := leftCols hl R.U
    let Vk := leftCols hd R.V
    let TZ22 := subBlock22 hm hm TZ
    let ThatZ := rightCols hm TZ
    let ηpB := Matrix.spectralNorm ((Ukᵀ * sel.PB)⁻¹)
    let ηs := Matrix.spectralNorm ((sel.Sᵀ * QZk)⁻¹)
    A.rank = 2 ∧ B.rank = 2 ∧ G.rank = 2 ∧ R.IsRestrictedSVD A B G ∧
      TZ.IsUpperTriangular ∧ TW.IsUpperTriangular ∧
      QZ ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧ QW ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      (0 < DA 1 1 ∧ DA 1 1 ≤ DA 0 0 ∧ DA 0 0 < 1) ∧
      (0 < DB 0 0 ∧ DB 0 0 ≤ DB 1 1 ∧ DB 1 1 < 1) ∧
      (0 < DG 1 1 ∧ DG 1 1 ≤ DG 0 0 ∧ DG 0 0 < 1) ∧
      sel.s = (fun _ ↦ 0) ∧ sel.pB = (fun _ ↦ 0) ∧
      sel.p = (fun _ ↦ 0) ∧ sel.sG = (fun _ ↦ 0) ∧
      res.CB.rank = 1 ∧ res.RB.rank = 1 ∧
      IsUnit (QWkᵀ * sel.P) ∧ IsUnit (Ukᵀ * sel.PB) ∧
      IsUnit (sel.SGᵀ * Vk) ∧ IsUnit (sel.Sᵀ * QZk) ∧
      ηpB * Matrix.spectralNorm TZ22 + ηs * Matrix.spectralNorm ThatZ <
        Matrix.spectralNorm (B - res.Bk) := by
  intro hm hn hl hd U V QZ TZ QW TW Z W DA DB DG A B G R sel res
    QZk QWk Uk Vk TZ22 ThatZ ηpB ηs
  have hU_orth : U ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply] <;> norm_num
  have hV_orth : V ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; simp [V]
  have hQZ_orth : QZ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; simp [QZ]
  have hQW_orth : QW ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; simp [QW]
  have hTZ_tri : TZ.IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [TZ]
  have hTW_tri : TW.IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [TW]
  have hZ_unit : IsUnit Z := by
    apply isUnit_of_det_ne_zero
    simp [Z, QZ, TZ, Matrix.det_fin_two]
  have hW_unit : IsUnit W := by
    simp [W, QW, TW]
  have hDA_qd : IsQuasiDiagonal DA := (isQuasiDiagonal_def _).mpr fun i j hij ↦ by
    simp [DA, Fin.val_ne_iff.mp hij]
  have hDB_qd : IsQuasiDiagonal DB := (isQuasiDiagonal_def _).mpr fun i j hij ↦ by
    simp [DB, Fin.val_ne_iff.mp hij]
  have hDG_qd : IsQuasiDiagonal DG := (isQuasiDiagonal_def _).mpr fun i j hij ↦ by
    simp [DG, Fin.val_ne_iff.mp hij]
  have hR_valid : R.IsRestrictedSVD A B G :=
    (R.isRestrictedSVD_def A B G).mpr
      ⟨hU_orth, hV_orth, hZ_unit, hW_unit, hDA_qd, hDB_qd, hDG_qd, rfl, rfl, rfl⟩
  have hU_unit : IsUnit U := isUnit_of_mem_orthogonalGroup hU_orth
  have hV_unit : IsUnit V := isUnit_of_mem_orthogonalGroup hV_orth
  have hDA_unit : IsUnit DA := by
    apply isUnit_of_det_ne_zero; simp [DA, Matrix.det_diagonal]
  have hDB_unit : IsUnit DB := by
    apply isUnit_of_det_ne_zero; simp [DB, Matrix.det_diagonal]
  have hDG_unit : IsUnit DG := by
    apply isUnit_of_det_ne_zero; simp [DG, Matrix.det_diagonal]
  have hUt_unit : IsUnit Uᵀ := isUnit_of_det_ne_zero (by
    rw [Matrix.det_transpose]; exact ((Matrix.isUnit_iff_isUnit_det _).mp hU_unit).ne_zero)
  have hWt_unit : IsUnit Wᵀ := isUnit_of_det_ne_zero (by
    rw [Matrix.det_transpose]; exact ((Matrix.isUnit_iff_isUnit_det _).mp hW_unit).ne_zero)
  have hA_rank : A.rank = 2 := rank_eq_two_of_isUnit ((hZ_unit.mul hDA_unit).mul hWt_unit)
  have hB_rank : B.rank = 2 := rank_eq_two_of_isUnit ((hZ_unit.mul hDB_unit).mul hUt_unit)
  have hG_rank : G.rank = 2 := rank_eq_two_of_isUnit ((hV_unit.mul hDG_unit).mul hWt_unit)
  have hs_eq : sel.s = fun _ ↦ 0 := math_deimIndices_fin2_one_eq_zero (leftCols hm R.Z) (by
    simp [R, Z, QZ, TZ, leftCols_apply])
  have hsG_eq : sel.sG = fun _ ↦ 0 := math_deimIndices_fin2_one_eq_zero (leftCols hd R.V) (by
    simp [R, V, leftCols_apply, Matrix.one_apply])
  have hp_eq : sel.p = fun _ ↦ 0 := math_deimIndices_fin2_one_eq_zero (leftCols hn R.W) (by
    simp [R, W, QW, TW, leftCols_apply, Matrix.one_apply])
  have hpB_eq : sel.pB = fun _ ↦ 0 := math_deimIndices_fin2_one_eq_zero (leftCols hl R.U) (by
    simp [R, U, leftCols_apply]; norm_num)
  have hB00 : B 0 0 = 0 := by
    simp [B, Z, QZ, TZ, DB, U, Matrix.mul_apply]; norm_num
  have hB01 : B 0 1 = -1 / 2 := by
    simp [B, Z, QZ, TZ, DB, U, Matrix.mul_apply]; norm_num
  have hB10 : B 1 0 = 27 / 5000 := by
    simp [B, Z, QZ, TZ, DB, U, Matrix.mul_apply]; norm_num
  have hCB_eq : res.CB = Matrix.of fun i _ ↦ B i 0 := by
    ext i j
    fin_cases j
    simp [res, rsvdCurOf_def, RsvdCurSelectors.PB_def, hpB_eq, Matrix.mul_apply]
  have hRB_eq : res.RB = Matrix.of fun _ j ↦ B 0 j := by
    ext i j
    fin_cases i
    simp [res, rsvdCurOf_def, RsvdCurSelectors.S_def, hs_eq,
      Matrix.transpose_deimSelectionMatrix_mul]
  have hCB_rank : res.CB.rank = 1 := by
    refine rank_eq_one_of_fin_one_col fun h0 ↦ ?_
    have h1 := congrFun (congrFun h0 1) 0
    simp [hCB_eq, hB10] at h1
  have hRB_rank : res.RB.rank = 1 := by
    refine rank_eq_one_of_fin_one_row fun h0 ↦ ?_
    have h1 := congrFun (congrFun h0 0) 1
    simp [hRB_eq, hB01] at h1
  have hQWkP : QWkᵀ * sel.P = 1 := by
    ext i j
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp [QWk, QW, RsvdCurSelectors.P_def, hp_eq, Matrix.mul_apply]
    rfl
  have hSQZk : sel.Sᵀ * QZk = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [QZk, QZ, RsvdCurSelectors.S_def, hs_eq, Matrix.transpose_deimSelectionMatrix_mul,
      Matrix.one_apply]
  have hSGVk : sel.SGᵀ * Vk = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [Vk, R, V, RsvdCurSelectors.SG_def, hsG_eq, Matrix.transpose_deimSelectionMatrix_mul,
      Matrix.one_apply]
  have hUkPB : Ukᵀ * sel.PB = Matrix.of fun _ _ ↦ (4 / 5 : ℝ) := by
    ext i j; fin_cases i; fin_cases j
    simp [Uk, R, U, RsvdCurSelectors.PB_def, hpB_eq, Matrix.mul_apply, Function.swap]
  have hUkPB_unit : IsUnit (Ukᵀ * sel.PB) := by
    apply isUnit_of_det_ne_zero
    simp [hUkPB]
  have hηpB : ηpB = 5 / 4 := by
    have hinv : (Ukᵀ * sel.PB)⁻¹ = Matrix.of fun _ _ ↦ (5 / 4 : ℝ) := by
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i; fin_cases j
      simp [hUkPB, Matrix.mul_apply]
    simp only [ηpB, hinv, spectralNorm_fin_one, Matrix.of_apply]
    norm_num
  have hηs : ηs = 1 := by
    simp only [ηs, hSQZk, inv_one, spectralNorm_fin_one, Matrix.one_apply_eq]
    norm_num
  have hTZ22 : Matrix.spectralNorm TZ22 = 1 / 100 := by
    have h22 : TZ22 = Matrix.of fun _ _ ↦ (1 / 100 : ℝ) := by
      ext i j; fin_cases i; fin_cases j
      dsimp [TZ22]
      rw [subBlock22_apply, finSplitEquiv_inr_zero]
      simp [TZ]
    rw [h22, spectralNorm_fin_one]
    norm_num
  have hThatZ : Matrix.spectralNorm ThatZ ≤ 9 / 20 := by
    refine spectralNorm_fin2_one_le (by norm_num) ?_
    dsimp [ThatZ]
    rw [rightCols_apply, rightCols_apply, finSplitEquiv_inr_zero]
    simp [TZ]
    norm_num
  have hBk01 : res.Bk 0 1 = 0 := by
    have hc : (B * sel.PB) 0 0 = 0 := by
      simp [RsvdCurSelectors.PB_def, hpB_eq, Matrix.mul_apply, hB00]
    have hBk : res.Bk =
        (B * sel.PB) * curMiddlePinv B (B * sel.PB) (sel.Sᵀ * B) * (sel.Sᵀ * B) := by
      simp [res, rsvdCurOf_def]
    rw [hBk, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      hc, zero_mul, zero_mul]
  have hlow : (1 / 2 : ℝ) ≤ Matrix.spectralNorm (B - res.Bk) := by
    have h01 : |(B - res.Bk) 0 1| = 1 / 2 := by
      simp [hB01, hBk01]; norm_num
    rw [← h01]
    exact abs_apply_le_spectralNorm (B - res.Bk) 0 1
  have hdiagA : 0 < DA 1 1 ∧ DA 1 1 ≤ DA 0 0 ∧ DA 0 0 < 1 := by
    simp [DA]; norm_num
  have hdiagB : 0 < DB 0 0 ∧ DB 0 0 ≤ DB 1 1 ∧ DB 1 1 < 1 := by
    simp [DB]; norm_num
  have hdiagG : 0 < DG 1 1 ∧ DG 1 1 ≤ DG 0 0 ∧ DG 0 0 < 1 := by
    simp [DG]; norm_num
  refine ⟨hA_rank, hB_rank, hG_rank, hR_valid, hTZ_tri, hTW_tri, hQZ_orth, hQW_orth,
    hdiagA, hdiagB, hdiagG, hs_eq, hpB_eq, hp_eq, hsG_eq, hCB_rank, hRB_rank,
    hQWkP ▸ isUnit_one, hUkPB_unit, hSGVk ▸ isUnit_one, hSQZk ▸ isUnit_one, ?_⟩
  nlinarith

/-! ### 3. Counterexample to the First `G` Error Bound -/

theorem errata_L421_G_first_bound_false :
    let hm : 1 ≤ 2 := by omega
    let hn : 1 ≤ 2 := by omega
    let hl : 1 ≤ 2 := by omega
    let hd : 1 ≤ 2 := by omega
    let V : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 4 / 5 else 3 / 5)
        else (if j = 0 then -3 / 5 else 4 / 5)
    let U : Matrix (Fin 2) (Fin 2) ℝ := 1
    let QZ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let TZ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let QW : Matrix (Fin 2) (Fin 2) ℝ := 1
    let TW : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else -2)
        else (if j = 0 then 0 else 1 / 100)
    let Z : Matrix (Fin 2) (Fin 2) ℝ := QZ * TZ
    let W : Matrix (Fin 2) (Fin 2) ℝ := QW * TW
    let DA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 1 / 3]
    let DB : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3 / 10, 9 / 10]
    let DG : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 1 / 3]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Z * DA * Wᵀ
    let B : Matrix (Fin 2) (Fin 2) ℝ := Z * DB * Uᵀ
    let G : Matrix (Fin 2) (Fin 2) ℝ := V * DG * Wᵀ
    let R : RestrictedSVD 2 2 2 2 := ⟨U, V, Z, W, DA, DB, DG⟩
    let sel : RsvdCurSelectors 2 2 2 2 1 :=
      ⟨Matrix.deimIndices (leftCols hm R.Z),
        Matrix.deimIndices (leftCols hd R.V),
        Matrix.deimIndices (leftCols hn R.W),
        Matrix.deimIndices (leftCols hl R.U)⟩
    let res := rsvdCurOf A B G sel
    let QZk := leftCols hm QZ
    let QWk := leftCols hn QW
    let Uk := leftCols hl R.U
    let Vk := leftCols hd R.V
    let TW22 := subBlock22 hn hn TW
    let ThatW := rightCols hn TW
    let ηp := Matrix.spectralNorm ((QWkᵀ * sel.P)⁻¹)
    let ηsG := Matrix.spectralNorm ((sel.SGᵀ * Vk)⁻¹)
    A.rank = 2 ∧ B.rank = 2 ∧ G.rank = 2 ∧ R.IsRestrictedSVD A B G ∧
      TZ.IsUpperTriangular ∧ TW.IsUpperTriangular ∧
      QZ ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧ QW ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      (0 < DA 1 1 ∧ DA 1 1 ≤ DA 0 0 ∧ DA 0 0 < 1) ∧
      (0 < DB 0 0 ∧ DB 0 0 ≤ DB 1 1 ∧ DB 1 1 < 1) ∧
      (0 < DG 1 1 ∧ DG 1 1 ≤ DG 0 0 ∧ DG 0 0 < 1) ∧
      sel.s = (fun _ ↦ 0) ∧ sel.pB = (fun _ ↦ 0) ∧
      sel.p = (fun _ ↦ 0) ∧ sel.sG = (fun _ ↦ 0) ∧
      res.CG.rank = 1 ∧ res.RG.rank = 1 ∧
      IsUnit (QWkᵀ * sel.P) ∧ IsUnit (Ukᵀ * sel.PB) ∧
      IsUnit (sel.SGᵀ * Vk) ∧ IsUnit (sel.Sᵀ * QZk) ∧
      R.DG 1 1 * (ηp * Matrix.spectralNorm ThatW + ηsG * Matrix.spectralNorm TW22) <
        Matrix.spectralNorm (G - res.Gk) := by
  intro hm hn hl hd V U QZ TZ QW TW Z W DA DB DG A B G R sel res
    QZk QWk Uk Vk TW22 ThatW ηp ηsG
  have hV_orth : V ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply] <;> norm_num
  have hU_orth : U ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; simp [U]
  have hQZ_orth : QZ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; simp [QZ]
  have hQW_orth : QW ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; simp [QW]
  have hTZ_tri : TZ.IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [TZ]
  have hTW_tri : TW.IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [TW]
  have hZ_unit : IsUnit Z := by simp [Z, QZ, TZ]
  have hW_unit : IsUnit W := by
    apply isUnit_of_det_ne_zero
    simp [W, QW, TW, Matrix.det_fin_two]
  have hDA_qd : IsQuasiDiagonal DA := (isQuasiDiagonal_def _).mpr fun i j hij ↦ by
    simp [DA, Fin.val_ne_iff.mp hij]
  have hDB_qd : IsQuasiDiagonal DB := (isQuasiDiagonal_def _).mpr fun i j hij ↦ by
    simp [DB, Fin.val_ne_iff.mp hij]
  have hDG_qd : IsQuasiDiagonal DG := (isQuasiDiagonal_def _).mpr fun i j hij ↦ by
    simp [DG, Fin.val_ne_iff.mp hij]
  have hR_valid : R.IsRestrictedSVD A B G :=
    (R.isRestrictedSVD_def A B G).mpr
      ⟨hU_orth, hV_orth, hZ_unit, hW_unit, hDA_qd, hDB_qd, hDG_qd, rfl, rfl, rfl⟩
  have hU_unit : IsUnit U := isUnit_of_mem_orthogonalGroup hU_orth
  have hV_unit : IsUnit V := isUnit_of_mem_orthogonalGroup hV_orth
  have hDA_unit : IsUnit DA := by
    apply isUnit_of_det_ne_zero; simp [DA, Matrix.det_diagonal]
  have hDB_unit : IsUnit DB := by
    apply isUnit_of_det_ne_zero; simp [DB, Matrix.det_diagonal]
  have hDG_unit : IsUnit DG := by
    apply isUnit_of_det_ne_zero; simp [DG, Matrix.det_diagonal]
  have hUt_unit : IsUnit Uᵀ := isUnit_of_det_ne_zero (by
    rw [Matrix.det_transpose]; exact ((Matrix.isUnit_iff_isUnit_det _).mp hU_unit).ne_zero)
  have hWt_unit : IsUnit Wᵀ := isUnit_of_det_ne_zero (by
    rw [Matrix.det_transpose]; exact ((Matrix.isUnit_iff_isUnit_det _).mp hW_unit).ne_zero)
  have hA_rank : A.rank = 2 := rank_eq_two_of_isUnit ((hZ_unit.mul hDA_unit).mul hWt_unit)
  have hB_rank : B.rank = 2 := rank_eq_two_of_isUnit ((hZ_unit.mul hDB_unit).mul hUt_unit)
  have hG_rank : G.rank = 2 := rank_eq_two_of_isUnit ((hV_unit.mul hDG_unit).mul hWt_unit)
  have hs_eq : sel.s = fun _ ↦ 0 := math_deimIndices_fin2_one_eq_zero (leftCols hm R.Z) (by
    simp [R, Z, QZ, TZ, leftCols_apply, Matrix.one_apply])
  have hsG_eq : sel.sG = fun _ ↦ 0 := math_deimIndices_fin2_one_eq_zero (leftCols hd R.V) (by
    simp [R, V, leftCols_apply]; norm_num)
  have hp_eq : sel.p = fun _ ↦ 0 := math_deimIndices_fin2_one_eq_zero (leftCols hn R.W) (by
    simp [R, W, QW, TW, leftCols_apply])
  have hpB_eq : sel.pB = fun _ ↦ 0 := math_deimIndices_fin2_one_eq_zero (leftCols hl R.U) (by
    simp [R, U, leftCols_apply, Matrix.one_apply])
  have hG00 : G 0 0 = 0 := by
    simp [G, V, DG, W, QW, TW, Matrix.mul_apply]; norm_num
  have hG01 : G 0 1 = 1 / 500 := by
    simp [G, V, DG, W, QW, TW, Matrix.mul_apply]; norm_num
  have hG10 : G 1 0 = -5 / 6 := by
    simp [G, V, DG, W, QW, TW, Matrix.mul_apply]; norm_num
  have hCG_eq : res.CG = Matrix.of fun i _ ↦ G i 0 := by
    ext i j
    fin_cases j
    simp [res, rsvdCurOf_def, RsvdCurSelectors.P_def, hp_eq, Matrix.mul_apply]
  have hRG_eq : res.RG = Matrix.of fun _ j ↦ G 0 j := by
    ext i j
    fin_cases i
    simp [res, rsvdCurOf_def, RsvdCurSelectors.SG_def, hsG_eq,
      Matrix.transpose_deimSelectionMatrix_mul]
  have hCG_rank : res.CG.rank = 1 := by
    refine rank_eq_one_of_fin_one_col fun h0 ↦ ?_
    have h1 := congrFun (congrFun h0 1) 0
    simp [hCG_eq, hG10] at h1
  have hRG_rank : res.RG.rank = 1 := by
    refine rank_eq_one_of_fin_one_row fun h0 ↦ ?_
    have h1 := congrFun (congrFun h0 0) 1
    simp [hRG_eq, hG01] at h1
  have hQWkP : QWkᵀ * sel.P = 1 := by
    ext i j
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp [QWk, QW, RsvdCurSelectors.P_def, hp_eq, Matrix.mul_apply]
    rfl
  have hSQZk : sel.Sᵀ * QZk = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [QZk, QZ, RsvdCurSelectors.S_def, hs_eq, Matrix.transpose_deimSelectionMatrix_mul,
      Matrix.one_apply]
  have hUkPB : Ukᵀ * sel.PB = 1 := by
    ext i j
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp [Uk, R, U, RsvdCurSelectors.PB_def, hpB_eq, Matrix.mul_apply]
    rfl
  have hSGVk : sel.SGᵀ * Vk = Matrix.of fun _ _ ↦ (4 / 5 : ℝ) := by
    ext i j; fin_cases i; fin_cases j
    simp [Vk, R, V, RsvdCurSelectors.SG_def, hsG_eq, Matrix.transpose_deimSelectionMatrix_mul]
  have hSGVk_unit : IsUnit (sel.SGᵀ * Vk) := by
    apply isUnit_of_det_ne_zero
    simp [hSGVk]
  have hηp : ηp = 1 := by
    simp only [ηp, hQWkP, inv_one, spectralNorm_fin_one, Matrix.one_apply_eq]
    norm_num
  have hηsG : ηsG = 5 / 4 := by
    have hinv : (sel.SGᵀ * Vk)⁻¹ = Matrix.of fun _ _ ↦ (5 / 4 : ℝ) := by
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i; fin_cases j
      simp [hSGVk, Matrix.mul_apply]
    simp only [ηsG, hinv, spectralNorm_fin_one, Matrix.of_apply]
    norm_num
  have hTW22 : Matrix.spectralNorm TW22 = 1 / 100 := by
    have h22 : TW22 = Matrix.of fun _ _ ↦ (1 / 100 : ℝ) := by
      ext i j; fin_cases i; fin_cases j
      dsimp [TW22]
      rw [subBlock22_apply, finSplitEquiv_inr_zero]
      simp [TW]
    rw [h22, spectralNorm_fin_one]
    norm_num
  have hThatW : Matrix.spectralNorm ThatW ≤ 21 / 10 := by
    refine spectralNorm_fin2_one_le (by norm_num) ?_
    dsimp [ThatW]
    rw [rightCols_apply, rightCols_apply, finSplitEquiv_inr_zero]
    simp [TW]
    norm_num
  have hGk10 : res.Gk 1 0 = 0 := by
    have hr : (sel.SGᵀ * G) 0 0 = 0 := by
      simp [RsvdCurSelectors.SG_def, hsG_eq, Matrix.transpose_deimSelectionMatrix_mul, hG00]
    have hGk : res.Gk =
        (G * sel.P) * curMiddlePinv G (G * sel.P) (sel.SGᵀ * G) * (sel.SGᵀ * G) := by
      simp [res, rsvdCurOf_def]
    rw [hGk, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      hr, mul_zero]
  have hlow : (5 / 6 : ℝ) ≤ Matrix.spectralNorm (G - res.Gk) := by
    have h10 : |(G - res.Gk) 1 0| = 5 / 6 := by
      simp [hG10, hGk10]; norm_num
    rw [← h10]
    exact abs_apply_le_spectralNorm (G - res.Gk) 1 0
  have hDG11 : R.DG 1 1 = 1 / 3 := by simp [R, DG]
  have hdiagA : 0 < DA 1 1 ∧ DA 1 1 ≤ DA 0 0 ∧ DA 0 0 < 1 := by
    simp [DA]; norm_num
  have hdiagB : 0 < DB 0 0 ∧ DB 0 0 ≤ DB 1 1 ∧ DB 1 1 < 1 := by
    simp [DB]; norm_num
  have hdiagG : 0 < DG 1 1 ∧ DG 1 1 ≤ DG 0 0 ∧ DG 0 0 < 1 := by
    simp [DG]; norm_num
  refine ⟨hA_rank, hB_rank, hG_rank, hR_valid, hTZ_tri, hTW_tri, hQZ_orth, hQW_orth,
    hdiagA, hdiagB, hdiagG, hs_eq, hpB_eq, hp_eq, hsG_eq, hCG_rank, hRG_rank,
    hQWkP ▸ isUnit_one, hUkPB ▸ isUnit_one, hSGVk_unit, hSQZk ▸ isUnit_one, ?_⟩
  rw [hDG11]
  nlinarith

end Papers.arxiv_2204_02113
