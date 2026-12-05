module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiliang Wu, Hehui Wang, "New error bounds
   for the extended vertical LCP", arXiv:2202.13036, https://arxiv.org/abs/2202.13036. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_13036.RowWProperty

import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# New Error Bounds for the Extended Vertical Linear Complementarity Problem

Formalization of Theorems 3.1–3.4, Remark 3.2, and the lower global error bound from Section 3 of
Wu and Wang (`arXiv:2202.13036`):

1. **Compactness attainment & general upper/lower error bounds (Theorem 3.1, Remark 3.2)**:
   - Continuity and boundedness of `convexErrorConst A` and `convexLowerConst A` over the compact
     row simplex `RowSimplex κ ι` (`bddAbove_convexErrorConst`, `le_convexErrorConst`,
     `bddAbove_convexLowerConst`, `le_convexLowerConst`).
   - **Theorem 3.1** (`\label{eq:35}`): under `HasRowWProperty A`, for every solution `xStar` of
     `EVLCP(A, q)` and every `x : ι → ℝ`,
     `‖x - xStar‖ ≤ convexErrorConst A * ‖evlcpResidual A q x‖`
     (`norm_sub_le_convexErrorConst_mul_residual`).
   - **Remark 3.2**: specialization of `convexErrorConst` to `κ = Fin 2`
     (`convexErrorConst_finTwo_eq`) and `A 0 = 1` (`convexErrorConst_finTwo_one_eq`, recovering
     Chen–Xiang 2006 Eq. (1.3)).
   - **Lower global error bound** (lines 745–751):
     `‖evlcpResidual A q x‖ ≤ convexLowerConst A * ‖x - xStar‖`
     (`norm_residual_le_convexLowerConst_mul_sub`) and its quotient form
     (`div_convexLowerConst_le_norm_sub`).
2. **Positive-diagonal spectral-radius bound (Theorem 3.2, Eqs. (3.6)–(3.7))**:
   - When `∀ j i, 0 < A j i i` and `(supScaledOffDiag A).perronRoot < 1`, `HasRowWProperty A`
     holds and `convexErrorConst A` is bounded by
     `(((1 - supScaledOffDiag A)⁻¹ * diagonal fun i ↦ sup'_j (A j i i)⁻¹)).linftyOpNorm`
     (`hasRowWProperty_and_convexErrorConst_le_of_perronRoot_lt_one`).
3. **Strictly diagonally dominant same-sign bound (Theorem 3.3, Eq. (3.8))**:
   - When every `A j` is strictly row diagonally dominant and `0 < A j₀ i i * A j i i` for all
     `i, j`, `HasRowWProperty A` holds and
     `convexErrorConst A ≤ (min_i min_j ((⟨A_j⟩ *ᵥ 1)_i))⁻¹`
     (`hasRowWProperty_and_convexErrorConst_le_of_isStrictlyRowDiagDominant`).
4. **Xiu–Zhang-type bound & Theorem 3.4 sharp form (Eq. (3.10))**:
   - Strict positivity of `evlcpXiAlpha A₀ Atail d` under `HasRowWProperty`
     (`evlcpXiAlpha_pos_of_hasRowWProperty`).
   - **Theorem 3.4** (`\label{eq:310}`): existence of a tail simplex weight `d ∈ RowSimplex κ' ι`
     satisfying `‖x - xStar‖ ≤ (‖A₀ + ∑ D_j A_j‖_∞ / α{A₀, …, A_k}) * ‖r(x)‖`
     (`exists_rowSimplex_norm_sub_le_xiuZhangRatio_mul_residual`), yielding the global supremum
     bound `norm_sub_le_sup_xiuZhangRatio_mul_residual`, together with a `Fin 1`, `3`-block
     counterexample (`theorem_3_4_min_counterexample`) showing the paper's `min_{D₁,…,D_k}`
     expression in Eq. (3.10) can underestimate `‖x - xStar‖`.

## Main declarations

- `Papers.arxiv_2202_13036.bddAbove_convexErrorConst`,
  `Papers.arxiv_2202_13036.le_convexErrorConst`,
  `Papers.arxiv_2202_13036.bddAbove_convexLowerConst`,
  `Papers.arxiv_2202_13036.le_convexLowerConst`: compactness bounds for `convexErrorConst` and
  `convexLowerConst`.
- `Papers.arxiv_2202_13036.norm_sub_le_convexErrorConst_mul_residual`: Theorem 3.1
  (`\label{eq:35}`).
- `Papers.arxiv_2202_13036.convexErrorConst_finTwo_eq`,
  `Papers.arxiv_2202_13036.convexErrorConst_finTwo_one_eq`: Remark 3.2.
- `Papers.arxiv_2202_13036.norm_residual_le_convexLowerConst_mul_sub`,
  `Papers.arxiv_2202_13036.div_convexLowerConst_le_norm_sub`: lower global error bound.
- `Papers.arxiv_2202_13036.hasRowWProperty_and_convexErrorConst_le_of_perronRoot_lt_one`:
  Theorem 3.2 (`\label{eq:36}`, `\label{eq:37}`).
- `Papers.arxiv_2202_13036.hasRowWProperty_and_convexErrorConst_le_of_isStrictlyRowDiagDominant`:
  Theorem 3.3 (`\label{eq:38}`).
- `Papers.arxiv_2202_13036.evlcpXiAlpha_pos_of_hasRowWProperty`,
  `Papers.arxiv_2202_13036.bddAbove_xiuZhangRatio`,
  `Papers.arxiv_2202_13036.exists_rowSimplex_norm_sub_le_xiuZhangRatio_mul_residual`,
  `Papers.arxiv_2202_13036.norm_sub_le_sup_xiuZhangRatio_mul_residual`,
  `Papers.arxiv_2202_13036.theorem_3_4_min_counterexample`: Theorem 3.4 (`\label{eq:310}`) and
  counterexample to its `min_{D₁,…,D_k}` formulation.

## Source correspondence

- `main.tex`, Section 3: Theorem 3.1 (`\label{eq:35}`, lines
  721–728), Remark 3.2 (lines 730–743), lower global error bound (lines 745–751), Theorem 3.2
  (`\label{eq:36}`, `\label{eq:37}`, lines 860–907), Theorem 3.3 (`\label{eq:38}`, lines
  913–1000), and Theorem 3.4 (`\label{eq:310}`, lines 1092–1155).
-/

public section

open Matrix
open scoped NNReal Topology

namespace Papers.arxiv_2202_13036

/-! ### 1. Continuity, compactness bounds, Theorem 3.1, Remark 3.2, and lower error bound -/

section Theorem31

private lemma continuous_linftyOpNorm {ι : Type*} [Fintype ι] :
    Continuous fun M : Matrix ι ι ℝ ↦ M.linftyOpNorm := by
  classical
  have hsup : ∀ s : Finset ι,
      Continuous fun M : Matrix ι ι ℝ ↦ ((s.sup fun i : ι ↦ ∑ j : ι, ‖M i j‖₊ : ℝ≥0) : ℝ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sup_empty]
      exact continuous_const
    | insert a s ha ih =>
      have heq : (fun M : Matrix ι ι ℝ ↦
          (((insert a s).sup fun i : ι ↦ ∑ j : ι, ‖M i j‖₊ : ℝ≥0) : ℝ)) =
          fun M : Matrix ι ι ℝ ↦
            max (((∑ j : ι, ‖M a j‖₊ : ℝ≥0) : ℝ))
              (((s.sup fun i : ι ↦ ∑ j : ι, ‖M i j‖₊ : ℝ≥0) : ℝ)) := by
        ext M
        rw [Finset.sup_insert]
        exact NNReal.coe_max _ _
      rw [heq]
      refine Continuous.max ?_ ih
      simp only [NNReal.coe_sum, coe_nnNorm]
      fun_prop
  simpa only [Matrix.linftyOpNorm_def] using hsup Finset.univ

private lemma continuous_adjugate {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Continuous fun M : Matrix ι ι ℝ ↦ M.adjugate := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [Matrix.adjugate_apply]
  refine Continuous.matrix_det ?_
  refine continuous_matrix fun r c ↦ ?_
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact continuous_const
  · fun_prop

private lemma continuousOn_inv_diagConvexComb {κ ι : Type*} [Fintype κ] [Nonempty κ]
    [Fintype ι] [DecidableEq ι] {A : κ → Matrix ι ι ℝ} (hW : HasRowWProperty A) :
    ContinuousOn (fun d : κ → ι → ℝ ↦ (diagConvexComb A d)⁻¹) (RowSimplex κ ι) := by
  have hdet_ne : ∀ d ∈ RowSimplex κ ι, (diagConvexComb A d).det ≠ 0 := fun d hd ↦
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      ((hasRowWProperty_iff_forall_rowSimplex_isUnit A).mp hW d hd))
  have heq : Set.EqOn (fun d : κ → ι → ℝ ↦ (diagConvexComb A d)⁻¹)
      (fun d : κ → ι → ℝ ↦ ((diagConvexComb A d).det)⁻¹ • (diagConvexComb A d).adjugate)
      (RowSimplex κ ι) := by
    intro d hd
    have hmul : diagConvexComb A d *
        (((diagConvexComb A d).det)⁻¹ • (diagConvexComb A d).adjugate) = 1 := by
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ (hdet_ne d hd),
        one_smul]
    exact Matrix.inv_eq_right_inv hmul
  refine ContinuousOn.congr ?_ heq
  have hcont_comb : Continuous (diagConvexComb A) := continuous_diagConvexComb A
  have hcont_det : Continuous fun d : κ → ι → ℝ ↦ (diagConvexComb A d).det :=
    hcont_comb.matrix_det
  have hcont_adj : Continuous fun d : κ → ι → ℝ ↦ (diagConvexComb A d).adjugate :=
    continuous_adjugate.comp hcont_comb
  exact (hcont_det.continuousOn.inv₀ hdet_ne).smul hcont_adj.continuousOn

/-- Under `HasRowWProperty A`, the set of inverse norms `{‖(∑_j diag(d_j) A_j)⁻¹‖_∞ | d ∈
RowSimplex κ ι}` is bounded above. -/
theorem bddAbove_convexErrorConst {κ ι : Type*} [Fintype κ] [Nonempty κ] [Fintype ι]
    [DecidableEq ι] {A : κ → Matrix ι ι ℝ} (hW : HasRowWProperty A) :
    BddAbove ((fun d ↦ (diagConvexComb A d)⁻¹.linftyOpNorm) '' RowSimplex κ ι) := by
  have hcont : ContinuousOn (fun d : κ → ι → ℝ ↦ (diagConvexComb A d)⁻¹.linftyOpNorm)
      (RowSimplex κ ι) :=
    continuous_linftyOpNorm.comp_continuousOn (continuousOn_inv_diagConvexComb hW)
  exact (isCompact_rowSimplex.image_of_continuousOn hcont).bddAbove

/-- Under `HasRowWProperty A`, `(diagConvexComb A d)⁻¹.linftyOpNorm ≤ convexErrorConst A` for every
`d ∈ RowSimplex κ ι`. -/
theorem le_convexErrorConst {κ ι : Type*} [Fintype κ] [Nonempty κ] [Fintype ι] [DecidableEq ι]
    {A : κ → Matrix ι ι ℝ} (hW : HasRowWProperty A) {d : κ → ι → ℝ} (hd : d ∈ RowSimplex κ ι) :
    (diagConvexComb A d)⁻¹.linftyOpNorm ≤ convexErrorConst A :=
  le_csSup (bddAbove_convexErrorConst hW) ⟨d, hd, rfl⟩

/-- The set of forward norms `{‖∑_j diag(d_j) A_j‖_∞ | d ∈ RowSimplex κ ι}` is bounded above. -/
theorem bddAbove_convexLowerConst {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (A : κ → Matrix ι ι ℝ) :
    BddAbove ((fun d ↦ (diagConvexComb A d).linftyOpNorm) '' RowSimplex κ ι) := by
  have hcont : Continuous fun d : κ → ι → ℝ ↦ (diagConvexComb A d).linftyOpNorm :=
    continuous_linftyOpNorm.comp (continuous_diagConvexComb A)
  exact (isCompact_rowSimplex.image hcont).bddAbove

/-- For every `d ∈ RowSimplex κ ι`, `(diagConvexComb A d).linftyOpNorm ≤ convexLowerConst A`. -/
theorem le_convexLowerConst {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (A : κ → Matrix ι ι ℝ) {d : κ → ι → ℝ} (hd : d ∈ RowSimplex κ ι) :
    (diagConvexComb A d).linftyOpNorm ≤ convexLowerConst A :=
  le_csSup (bddAbove_convexLowerConst A) ⟨d, hd, rfl⟩

/-- **Theorem 3.1** (`\label{eq:35}`): if `A` has the row `W`-property and `xStar` is a solution
of `EVLCP(A, q)`, then for every `x : ι → ℝ`,
`‖x - xStar‖ ≤ convexErrorConst A * ‖evlcpResidual A q x‖`. -/
theorem norm_sub_le_convexErrorConst_mul_residual {κ ι : Type*} [Fintype κ] [Nonempty κ]
    [Fintype ι] [DecidableEq ι] {A : κ → Matrix ι ι ℝ} (hW : HasRowWProperty A)
    {q : κ → ι → ℝ} {xStar : ι → ℝ} (hxStar : IsEVLCPSolution A q xStar) (x : ι → ℝ) :
    ‖x - xStar‖ ≤ convexErrorConst A * ‖evlcpResidual A q x‖ := by
  obtain ⟨d, hd, hlin⟩ := evlcpResidual_sub_eq_diagConvexComb A q x xStar
  rw [hxStar, sub_zero] at hlin
  have hunit : IsUnit (diagConvexComb A d) :=
    (hasRowWProperty_iff_forall_rowSimplex_isUnit A).mp hW d hd
  have hdet : IsUnit (diagConvexComb A d).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hx_eq : x - xStar = (diagConvexComb A d)⁻¹ *ᵥ evlcpResidual A q x := by
    rw [hlin, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  rw [hx_eq]
  calc
    ‖(diagConvexComb A d)⁻¹ *ᵥ evlcpResidual A q x‖
        ≤ (diagConvexComb A d)⁻¹.linftyOpNorm * ‖evlcpResidual A q x‖ :=
          norm_mulVec_le_linftyOpNorm _ _
    _ ≤ convexErrorConst A * ‖evlcpResidual A q x‖ :=
          mul_le_mul_of_nonneg_right (le_convexErrorConst hW hd) (norm_nonneg _)

/-- **Remark 3.2** (first part): when `κ = Fin 2` (`k = 1`), `convexErrorConst A` coincides with
the Zhang–Chen–Xiu (2009) two-block bound `sSup_{d ∈ [0, 1]^ι} ‖((1 - D) A₀ + D A₁)⁻¹‖_∞`. -/
theorem convexErrorConst_finTwo_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Fin 2 → Matrix ι ι ℝ) :
    convexErrorConst A =
      sSup ((fun d : ι → ℝ ↦ (((1 - diagonal d) * A 0 + diagonal d * A 1)⁻¹).linftyOpNorm) ''
        Set.Icc (0 : ι → ℝ) 1) := by
  rw [convexErrorConst_def]
  congr 1
  ext r
  simp only [Set.mem_image]
  constructor
  · rintro ⟨d, hd, rfl⟩
    have hd1 : ∀ i : ι, d 1 i ∈ Set.Icc (0 : ℝ) 1 := mem_Icc_of_mem_rowSimplex hd 1
    have hd0 : ∀ i : ι, d 0 i = 1 - d 1 i := fun i ↦ by
      have hs := hd.2 i
      rw [Fin.sum_univ_two] at hs
      linarith
    have hcomb : diagConvexComb A d = (1 - diagonal (d 1)) * A 0 + diagonal (d 1) * A 1 := by
      ext i l
      simp only [diagConvexComb_apply, Fin.sum_univ_two, hd0, Matrix.add_apply, Matrix.sub_apply,
        Matrix.mul_apply, Matrix.one_apply, Matrix.diagonal_apply]
      have hsum_i : ∀ (c : ℝ) (f : ι → ℝ),
          (∑ m : ι, (if i = m then c else 0) * f m) = c * f i := by
        intro c f
        rw [Finset.sum_eq_single i]
        · simp
        · intro m _ hmi; simp [Ne.symm hmi]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hsub_i : ∀ (c : ℝ) (f : ι → ℝ),
          (∑ m : ι, ((if i = m then (1 : ℝ) else 0) - (if i = m then c else 0)) * f m) =
            (1 - c) * f i := by
        intro c f
        rw [Finset.sum_eq_single i]
        · simp
        · intro m _ hmi; simp [Ne.symm hmi]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsub_i, hsum_i]
    exact ⟨d 1, ⟨fun i ↦ (hd1 i).1, fun i ↦ (hd1 i).2⟩,
      congrArg (fun M ↦ M⁻¹.linftyOpNorm) hcomb.symm⟩
  · rintro ⟨d, hd, rfl⟩
    let d' : Fin 2 → ι → ℝ := ![fun i ↦ 1 - d i, d]
    have hd' : d' ∈ RowSimplex (Fin 2) ι := by
      refine ⟨fun j i ↦ ?_, fun i ↦ ?_⟩
      · fin_cases j
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, d', sub_nonneg]
          exact hd.2 i
        · exact hd.1 i
      · simp [d', Fin.sum_univ_two]
    have hcomb : diagConvexComb A d' = (1 - diagonal d) * A 0 + diagonal d * A 1 := by
      ext i l
      simp only [diagConvexComb_apply, Fin.sum_univ_two, d', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.one_apply, Matrix.diagonal_apply]
      have hsum_i : ∀ (c : ℝ) (f : ι → ℝ),
          (∑ m : ι, (if i = m then c else 0) * f m) = c * f i := by
        intro c f
        rw [Finset.sum_eq_single i]
        · simp
        · intro m _ hmi; simp [Ne.symm hmi]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hsub_i : ∀ (c : ℝ) (f : ι → ℝ),
          (∑ m : ι, ((if i = m then (1 : ℝ) else 0) - (if i = m then c else 0)) * f m) =
            (1 - c) * f i := by
        intro c f
        rw [Finset.sum_eq_single i]
        · simp
        · intro m _ hmi; simp [Ne.symm hmi]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsub_i, hsum_i]
    exact ⟨d', hd', congrArg (fun M ↦ M⁻¹.linftyOpNorm) hcomb⟩

/-- **Remark 3.2** (second part): when `κ = Fin 2` and `A 0 = 1`, `convexErrorConst A` reduces to
the Chen–Xiang (2006) error-bound constant `sSup_{d ∈ [0, 1]^ι} ‖(1 - D + D A₁)⁻¹‖_∞` in Eq. (1.3).
-/
theorem convexErrorConst_finTwo_one_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Fin 2 → Matrix ι ι ℝ) (hA0 : A 0 = 1) :
    convexErrorConst A =
      sSup ((fun d : ι → ℝ ↦ ((1 - diagonal d + diagonal d * A 1)⁻¹).linftyOpNorm) ''
        Set.Icc (0 : ι → ℝ) 1) := by
  rw [convexErrorConst_finTwo_eq A, hA0]
  simp only [Matrix.mul_one]

/-- **Lower global error bound** (Section 3, lines 745–751, product form): for any solution
`xStar` of `EVLCP(A, q)` and any `x : ι → ℝ`,
`‖evlcpResidual A q x‖ ≤ convexLowerConst A * ‖x - xStar‖`. -/
theorem norm_residual_le_convexLowerConst_mul_sub {κ ι : Type*} [Fintype κ] [Nonempty κ]
    [Fintype ι] [DecidableEq ι] (A : κ → Matrix ι ι ℝ) {q : κ → ι → ℝ} {xStar : ι → ℝ}
    (hxStar : IsEVLCPSolution A q xStar) (x : ι → ℝ) :
    ‖evlcpResidual A q x‖ ≤ convexLowerConst A * ‖x - xStar‖ := by
  obtain ⟨d, hd, hlin⟩ := evlcpResidual_sub_eq_diagConvexComb A q x xStar
  rw [hxStar, sub_zero] at hlin
  rw [hlin]
  calc
    ‖diagConvexComb A d *ᵥ (x - xStar)‖
        ≤ (diagConvexComb A d).linftyOpNorm * ‖x - xStar‖ := norm_mulVec_le_linftyOpNorm _ _
    _ ≤ convexLowerConst A * ‖x - xStar‖ :=
          mul_le_mul_of_nonneg_right (le_convexLowerConst A hd) (norm_nonneg _)

/-- **Lower global error bound** (Section 3, lines 745–751, quotient form): when
`0 < convexLowerConst A`, `‖evlcpResidual A q x‖ / convexLowerConst A ≤ ‖x - xStar‖`. -/
theorem div_convexLowerConst_le_norm_sub {κ ι : Type*} [Fintype κ] [Nonempty κ]
    [Fintype ι] [DecidableEq ι] {A : κ → Matrix ι ι ℝ} (hpos : 0 < convexLowerConst A)
    {q : κ → ι → ℝ} {xStar : ι → ℝ} (hxStar : IsEVLCPSolution A q xStar) (x : ι → ℝ) :
    ‖evlcpResidual A q x‖ / convexLowerConst A ≤ ‖x - xStar‖ :=
  (div_le_iff₀ hpos).mpr (by
    rw [mul_comm]
    exact norm_residual_le_convexLowerConst_mul_sub A hxStar x)

end Theorem31

/-! ### 2. Positive-diagonal spectral-radius bound (Theorem 3.2) -/

section Theorem32

private lemma supScaledOffDiag_isEntrywiseNonneg {κ ι : Type*} [Fintype κ] [Nonempty κ]
    [DecidableEq ι] {A : κ → Matrix ι ι ℝ} (hdiag : ∀ (j : κ) (i : ι), 0 < A j i i) :
    (supScaledOffDiag A).IsEntrywiseNonneg := by
  intro i l
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  have h0 : 0 ≤ (A j₀ i i)⁻¹ * |offDiagNegPart (A j₀) i l| :=
    mul_nonneg (inv_nonneg.mpr (hdiag j₀ i).le) (abs_nonneg _)
  exact h0.trans (Finset.le_sup' (f := fun j : κ ↦ (A j i i)⁻¹ * |offDiagNegPart (A j) i l|)
    (Finset.mem_univ j₀))

private lemma linftyOpNorm_entrywiseAbs {ι : Type*} [Fintype ι] (B : Matrix ι ι ℝ) :
    B.entrywiseAbs.linftyOpNorm = B.linftyOpNorm := by
  rw [Matrix.linftyOpNorm_def, Matrix.linftyOpNorm_def]
  congr 1
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.entrywiseAbs_apply]

/-- **Theorem 3.2** (`\label{eq:36}`, `\label{eq:37}`): if every diagonal entry `A j i i` is
strictly positive and `perronRoot (supScaledOffDiag A) < 1`, then `A` has the row `W`-property and
`convexErrorConst A ≤`
`(((1 - supScaledOffDiag A)⁻¹ * diagonal fun i ↦ max_j (A j i i)⁻¹)).linftyOpNorm`. -/
theorem hasRowWProperty_and_convexErrorConst_le_of_perronRoot_lt_one {κ ι : Type*}
    [Fintype κ] [Nonempty κ] [Fintype ι] [DecidableEq ι] {A : κ → Matrix ι ι ℝ}
    (hdiag : ∀ (j : κ) (i : ι), 0 < A j i i)
    (hρ : (supScaledOffDiag A).perronRoot < 1) :
    HasRowWProperty A ∧
      convexErrorConst A ≤
        (((1 - supScaledOffDiag A)⁻¹ *
          diagonal fun i : ι ↦
            Finset.univ.sup' Finset.univ_nonempty fun j : κ ↦ (A j i i)⁻¹)).linftyOpNorm := by
  let M : Matrix ι ι ℝ := supScaledOffDiag A
  let dinvMax : ι → ℝ := fun i ↦ Finset.univ.sup' Finset.univ_nonempty fun j : κ ↦ (A j i i)⁻¹
  let DinvMax : Matrix ι ι ℝ := diagonal dinvMax
  have hM_nn : M.IsEntrywiseNonneg := supScaledOffDiag_isEntrywiseNonneg hdiag
  have h1M_unit : IsUnit ((1 : Matrix ι ι ℝ) - M) := isUnit_one_sub_of_perronRoot_lt_one hρ
  have h1M_inv_nn : ((1 : Matrix ι ι ℝ) - M)⁻¹.IsEntrywiseNonneg :=
    inv_one_sub_nonneg_of_perronRoot_lt_one hM_nn hρ
  have h1M_Z : ((1 : Matrix ι ι ℝ) - M).IsZMatrix := by
    rw [Matrix.isZMatrix_iff]
    intro i l hil
    simp only [Matrix.sub_apply, Matrix.one_apply_ne hil, zero_sub, neg_nonpos]
    exact hM_nn i l
  have h1M_M : ((1 : Matrix ι ι ℝ) - M).IsNonsingularMMatrix :=
    Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isUnit_and_inv_nonneg.mpr
      ⟨h1M_Z, h1M_unit, h1M_inv_nn⟩
  have hDinvMax_nn : DinvMax.IsEntrywiseNonneg := by
    intro i l
    by_cases hil : i = l
    · subst hil
      obtain ⟨j₀⟩ := ‹Nonempty κ›
      simp only [DinvMax, Matrix.diagonal_apply_eq, dinvMax]
      exact (inv_nonneg.mpr (hdiag j₀ i).le).trans
        (Finset.le_sup' (f := fun j : κ ↦ (A j i i)⁻¹) (Finset.mem_univ j₀))
    · simp [DinvMax, hil]
  have hstep : ∀ d ∈ RowSimplex κ ι,
      IsUnit (diagConvexComb A d) ∧
        (diagConvexComb A d)⁻¹.linftyOpNorm ≤ (((1 - M)⁻¹ * DinvMax)).linftyOpNorm := by
    intro d hd
    let v : ι → ℝ := fun i ↦ ∑ j : κ, d j i * A j i i
    have hv_pos : ∀ i : ι, 0 < v i := by
      intro i
      have hsum_pos : 0 < ∑ j : κ, d j i := by rw [hd.2 i]; exact zero_lt_one
      obtain ⟨j₀, _, hdj₀⟩ :=
        (Finset.sum_pos_iff_of_nonneg (fun j _ ↦ hd.1 j i)).mp hsum_pos
      exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hd.1 j i) (hdiag j i).le)
        ⟨j₀, Finset.mem_univ j₀, mul_pos hdj₀ (hdiag j₀ i)⟩
    have hvinv_le : ∀ i : ι, (v i)⁻¹ ≤ dinvMax i := by
      intro i
      simpa only [one_div] using
        inv_sum_mul_le_sup_inv (a := fun j : κ ↦ A j i i) (t := fun j : κ ↦ d j i)
          (fun j ↦ hdiag j i) (fun j ↦ hd.1 j i) (hd.2 i)
    let V : Matrix ι ι ℝ := diagonal v
    let U : Matrix ι ι ℝ := ∑ j : κ, diagonal (d j) * offDiagNegPart (A j)
    have hV_unit : IsUnit V := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
      exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hv_pos i).ne').isUnit
    have hV_inv : V⁻¹ = diagonal fun i ↦ (v i)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      ext i l
      by_cases hil : i = l
      · subst hil; simp [V, mul_inv_cancel₀ (hv_pos i).ne']
      · simp [V, hil]
    have hVU_split : diagConvexComb A d = V - U := by
      rw [diagConvexComb_def]
      have hterm : ∀ j : κ, diagonal (d j) * A j =
          diagonal (d j) * diagPart (A j) - diagonal (d j) * offDiagNegPart (A j) := fun j ↦
        (congrArg (diagonal (d j) * ·) (diagPart_sub_offDiagNegPart (A j)).symm).trans
          (Matrix.mul_sub _ _ _)
      rw [Finset.sum_congr rfl (fun j _ ↦ hterm j), Finset.sum_sub_distrib]
      congr 1
      ext i l
      by_cases hil : i = l
      · subst hil
        simp [V, v, Matrix.sum_apply, Matrix.diagonal_mul, diagPart_apply_self]
      · simp [V, Matrix.sum_apply, Matrix.diagonal_mul, hil]
    have hVU_bound : ∀ i l : ι, |(V⁻¹ * U) i l| ≤ M i l := by
      intro i l
      have hentry : (V⁻¹ * U) i l = (v i)⁻¹ * ∑ j : κ, d j i * offDiagNegPart (A j) i l := by
        rw [hV_inv]
        simp [U, Matrix.diagonal_mul, Matrix.sum_apply]
      rw [hentry, abs_mul, abs_of_pos (inv_pos.mpr (hv_pos i)), inv_mul_eq_div]
      calc
        |∑ j : κ, d j i * offDiagNegPart (A j) i l| / v i
            ≤ (∑ j : κ, |d j i * offDiagNegPart (A j) i l|) / v i :=
              div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (hv_pos i).le
        _ = (∑ j : κ, d j i * |offDiagNegPart (A j) i l|) / (∑ j : κ, d j i * A j i i) := by
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (hd.1 j i)]
        _ ≤ Finset.univ.sup' Finset.univ_nonempty
              (fun j : κ ↦ |offDiagNegPart (A j) i l| / A j i i) := by
              simpa only [abs_abs] using
                sum_mul_div_sum_mul_le_sup (a := fun j : κ ↦ A j i i)
                  (b := fun j : κ ↦ |offDiagNegPart (A j) i l|) (t := fun j : κ ↦ d j i)
                  (fun j ↦ hdiag j i) (fun j ↦ hd.1 j i) (hd.2 i)
        _ = M i l := by
              simp only [M, supScaledOffDiag_apply, div_eq_inv_mul]
    let K : Matrix ι ι ℝ := (1 : Matrix ι ι ℝ) - V⁻¹ * U
    have hle_cmp : ∀ i l : ι, ((1 : Matrix ι ι ℝ) - M) i l ≤ K.comparisonMatrix i l := by
      intro i l
      by_cases hil : i = l
      · subst hil
        have hKii : K i i = 1 := by
          have h0 : (V⁻¹ * U) i i = 0 := by
            have hb := hVU_bound i i
            have hM0 : M i i = 0 := by simp [M, supScaledOffDiag_apply]
            rw [hM0] at hb
            exact abs_nonpos_iff.mp hb
          simp [K, h0]
        simp [Matrix.comparisonMatrix_apply_self, hKii, M, supScaledOffDiag_apply]
      · simp only [K, Matrix.sub_apply, Matrix.one_apply_ne hil, zero_sub,
          Matrix.comparisonMatrix_apply_ne _ hil, Real.norm_eq_abs, abs_neg]
        exact neg_le_neg (hVU_bound i l)
    have hK_H : K.IsHMatrix :=
      h1M_M.of_isZMatrix_of_le (Matrix.comparisonMatrix_isZMatrix K) hle_cmp
    have hK_unit : IsUnit K := hK_H.isUnit
    have hV_mul_K : diagConvexComb A d = V * K := by
      have hdetV : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det _).mp hV_unit
      rw [hVU_split, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv V hdetV, Matrix.one_mul]
    have hcomb_unit : IsUnit (diagConvexComb A d) := by
      rw [hV_mul_K]
      exact hV_unit.mul hK_unit
    refine ⟨hcomb_unit, ?_⟩
    have hcomb_inv : (diagConvexComb A d)⁻¹ = K⁻¹ * V⁻¹ := by
      have hdetV : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det _).mp hV_unit
      have hdetK : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det _).mp hK_unit
      refine Matrix.inv_eq_right_inv ?_
      rw [hV_mul_K]
      calc
        V * K * (K⁻¹ * V⁻¹) = V * (K * K⁻¹) * V⁻¹ := by simp only [Matrix.mul_assoc]
        _ = V * V⁻¹ := by rw [Matrix.mul_nonsing_inv K hdetK, Matrix.mul_one]
        _ = 1 := Matrix.mul_nonsing_inv V hdetV
    have hKinv_le : ∀ i l : ι, K⁻¹.entrywiseAbs i l ≤ ((1 - M)⁻¹) i l := by
      intro i l
      have h1 := hK_H.entrywiseAbs_inv_le i l
      have h2 := (Matrix.inv_le_inv_of_isNonsingularMMatrix_of_isZMatrix_of_le h1M_M
        (Matrix.comparisonMatrix_isZMatrix K) hle_cmp).2 i l
      exact h1.trans h2
    have hVinv_le_mat : ∀ i l : ι, V⁻¹ i l ≤ DinvMax i l := by
      intro i l
      by_cases hil : i = l
      · subst hil
        simpa [hV_inv, DinvMax] using hvinv_le i
      · simp [hV_inv, DinvMax, hil]
    have hVinv_nn : V⁻¹.IsEntrywiseNonneg := by
      intro i l
      by_cases hil : i = l
      · subst hil
        simp [hV_inv, inv_nonneg.mpr (hv_pos i).le]
      · simp [hV_inv, hil]
    have hentry_le : ∀ i l : ι,
        (diagConvexComb A d)⁻¹.entrywiseAbs i l ≤ ((1 - M)⁻¹ * DinvMax) i l := by
      intro i l
      rw [hcomb_inv, Matrix.entrywiseAbs_apply, Real.norm_eq_abs, Matrix.mul_apply,
        Matrix.mul_apply]
      calc
        |∑ m : ι, K⁻¹ i m * V⁻¹ m l|
            ≤ ∑ m : ι, |K⁻¹ i m * V⁻¹ m l| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ m : ι, K⁻¹.entrywiseAbs i m * V⁻¹ m l := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (hVinv_nn m l), Matrix.entrywiseAbs_apply,
                Real.norm_eq_abs]
        _ ≤ ∑ m : ι, ((1 - M)⁻¹) i m * DinvMax m l := by
              refine Finset.sum_le_sum fun m _ ↦ ?_
              exact mul_le_mul (hKinv_le i m) (hVinv_le_mat m l) (hVinv_nn m l) (h1M_inv_nn i m)
    rw [← linftyOpNorm_entrywiseAbs]
    exact Matrix.linftyOpNorm_le_of_entrywise_le
      (diagConvexComb A d)⁻¹.entrywiseAbs_isEntrywiseNonneg hentry_le
  have hW : HasRowWProperty A :=
    (hasRowWProperty_iff_forall_rowSimplex_isUnit A).mpr fun d hd ↦ (hstep d hd).1
  refine ⟨hW, ?_⟩
  rw [convexErrorConst_def]
  refine csSup_le (nonempty_rowSimplex.image _) ?_
  rintro r ⟨d, hd, rfl⟩
  exact (hstep d hd).2

end Theorem32

/-! ### 3. Strictly row diagonally dominant bound (Theorem 3.3) -/

section Theorem33

/-- **Theorem 3.3** (`\label{eq:38}`): if every matrix `A j` is strictly row diagonally dominant
and all diagonal entries in each row have the same strict sign (`0 < A j₀ i i * A j i i`), then `A`
has the row `W`-property and `convexErrorConst A ≤ δ⁻¹` where
`δ = min_i min_j (⟨A_j⟩ *ᵥ 1)_i`. -/
theorem hasRowWProperty_and_convexErrorConst_le_of_isStrictlyRowDiagDominant {κ ι : Type*}
    [Fintype κ] [Nonempty κ] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : κ → Matrix ι ι ℝ} (hdom : ∀ j : κ, (A j).IsStrictlyRowDiagDominant)
    (hsign : ∀ (j₀ j : κ) (i : ι), 0 < A j₀ i i * A j i i) :
    HasRowWProperty A ∧
      convexErrorConst A ≤
        (Finset.univ.inf' Finset.univ_nonempty fun i : ι ↦
          Finset.univ.inf' Finset.univ_nonempty fun j : κ ↦
            ((A j).comparisonMatrix *ᵥ fun _ : ι ↦ (1 : ℝ)) i)⁻¹ := by
  let rowMargin : ι → κ → ℝ := fun i j ↦ ((A j).comparisonMatrix *ᵥ fun _ : ι ↦ (1 : ℝ)) i
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i : ι ↦
    Finset.univ.inf' Finset.univ_nonempty fun j : κ ↦ rowMargin i j
  have hmargin_pos : ∀ (i : ι) (j : κ), 0 < rowMargin i j := fun i j ↦
    (Matrix.isStrictlyRowDiagDominant_iff_comparisonMatrix_mulVec_pos).mp (hdom j) i
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro i _
    rw [Finset.lt_inf'_iff]
    intro j _
    exact hmargin_pos i j
  have hstep : ∀ d ∈ RowSimplex κ ι,
      IsUnit (diagConvexComb A d) ∧ (diagConvexComb A d)⁻¹.linftyOpNorm ≤ δ⁻¹ := by
    intro d hd
    have hrow_ge : ∀ i : ι, δ ≤ (diagConvexComb A d).rowDomMargin i := by
      intro i
      obtain ⟨j₀⟩ := ‹Nonempty κ›
      have habs_diag : |(diagConvexComb A d) i i| = ∑ j : κ, d j i * |A j i i| := by
        rw [diagConvexComb_apply]
        rcases lt_trichotomy (A j₀ i i) 0 with hneg0 | hzero0 | hpos0
        · have hall_neg : ∀ j : κ, A j i i < 0 := fun j ↦
            neg_of_mul_pos_right (hsign j₀ j i) hneg0.le
          have hsum_nonpos : ∑ j : κ, d j i * A j i i ≤ 0 :=
            Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hd.1 j i) (hall_neg j).le
          rw [abs_of_nonpos hsum_nonpos, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_of_neg (hall_neg j), mul_neg]
        · have h0 := hsign j₀ j₀ i
          rw [hzero0, zero_mul] at h0
          exact absurd h0 (lt_irrefl 0)
        · have hall_pos : ∀ j : κ, 0 < A j i i := fun j ↦
            pos_of_mul_pos_right (hsign j₀ j i) hpos0.le
          have hsum_nonneg : 0 ≤ ∑ j : κ, d j i * A j i i :=
            Finset.sum_nonneg fun j _ ↦ mul_nonneg (hd.1 j i) (hall_pos j).le
          rw [abs_of_nonneg hsum_nonneg]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_of_pos (hall_pos j)]
      have hoff_le : (diagConvexComb A d).offDiagRowSum i ≤
          ∑ j : κ, d j i * (A j).offDiagRowSum i := by
        rw [Matrix.offDiagRowSum_def]
        calc
          ∑ l ∈ Finset.univ.erase i, ‖(diagConvexComb A d) i l‖
              ≤ ∑ l ∈ Finset.univ.erase i, ∑ j : κ, d j i * ‖A j i l‖ := by
                refine Finset.sum_le_sum fun l _ ↦ ?_
                rw [diagConvexComb_apply, Real.norm_eq_abs]
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
                rw [abs_mul, abs_of_nonneg (hd.1 j i), Real.norm_eq_abs]
          _ = ∑ j : κ, ∑ l ∈ Finset.univ.erase i, d j i * ‖A j i l‖ := Finset.sum_comm
          _ = ∑ j : κ, d j i * (A j).offDiagRowSum i := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Matrix.offDiagRowSum_def, Finset.mul_sum]
      calc
        δ ≤ Finset.univ.inf' Finset.univ_nonempty (fun j : κ ↦ rowMargin i j) :=
              Finset.inf'_le _ (Finset.mem_univ i)
        _ = (∑ j : κ, d j i) *
              Finset.univ.inf' Finset.univ_nonempty (fun j : κ ↦ rowMargin i j) := by
              rw [hd.2 i, one_mul]
        _ = ∑ j : κ, d j i * Finset.univ.inf' Finset.univ_nonempty (fun l : κ ↦ rowMargin i l) :=
              Finset.sum_mul _ _ _
        _ ≤ ∑ j : κ, d j i * rowMargin i j := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ j)) (hd.1 j i)
        _ = ∑ j : κ, d j i * (|A j i i| - (A j).offDiagRowSum i) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [show rowMargin i j = (A j).rowDomMargin i from
                Matrix.comparisonMatrix_mulVec_one (A j) i,
                Matrix.rowDomMargin_def, Real.norm_eq_abs]
        _ = (∑ j : κ, d j i * |A j i i|) - ∑ j : κ, d j i * (A j).offDiagRowSum i := by
              simp_rw [mul_sub, Finset.sum_sub_distrib]
        _ ≤ |(diagConvexComb A d) i i| - (diagConvexComb A d).offDiagRowSum i := by
              linarith
        _ = (diagConvexComb A d).rowDomMargin i := by
              rw [Matrix.rowDomMargin_def, Real.norm_eq_abs]
    refine ⟨Matrix.isUnit_of_pos_le_rowDomMargin hδ_pos hrow_ge, ?_⟩
    rw [Matrix.linftyOpNorm_def]
    have hsup_le : (Finset.univ.sup fun i : ι ↦ ∑ j : ι, ‖(diagConvexComb A d)⁻¹ i j‖₊) ≤
        Real.toNNReal δ⁻¹ := by
      refine Finset.sup_le fun i _ ↦ ?_
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (inv_nonneg.mpr hδ_pos.le), NNReal.coe_sum]
      let y : ι → ℝ := fun j ↦ if 0 ≤ (diagConvexComb A d)⁻¹ i j then 1 else -1
      have hy_norm : ‖y‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro j
        dsimp only [y]
        split_ifs <;> norm_num
      have hrow_eq : ∑ j : ι, (‖(diagConvexComb A d)⁻¹ i j‖₊ : ℝ) =
          ((diagConvexComb A d)⁻¹ *ᵥ y) i := by
        simp only [Matrix.mulVec, dotProduct, coe_nnNorm, Real.norm_eq_abs, y]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hnn
        · rw [abs_of_nonneg hnn, mul_one]
        · push Not at hnn
          rw [abs_of_neg hnn, mul_neg_one]
      rw [hrow_eq]
      calc
        ((diagConvexComb A d)⁻¹ *ᵥ y) i ≤ |((diagConvexComb A d)⁻¹ *ᵥ y) i| := le_abs_self _
        _ ≤ ‖(diagConvexComb A d)⁻¹ *ᵥ y‖ := by
              simpa only [Real.norm_eq_abs] using
                norm_le_pi_norm ((diagConvexComb A d)⁻¹ *ᵥ y) i
        _ ≤ δ⁻¹ * ‖y‖ := Matrix.norm_inv_mulVec_le_of_pos_le_rowDomMargin hδ_pos hrow_ge y
        _ ≤ δ⁻¹ * 1 := mul_le_mul_of_nonneg_left hy_norm (inv_nonneg.mpr hδ_pos.le)
        _ = δ⁻¹ := mul_one _
    exact (NNReal.coe_le_coe.mpr hsup_le).trans_eq
      (Real.coe_toNNReal _ (inv_nonneg.mpr hδ_pos.le))
  have hW : HasRowWProperty A :=
    (hasRowWProperty_iff_forall_rowSimplex_isUnit A).mpr fun d hd ↦ (hstep d hd).1
  refine ⟨hW, ?_⟩
  rw [convexErrorConst_def]
  refine csSup_le (nonempty_rowSimplex.image _) ?_
  rintro r ⟨d, hd, rfl⟩
  exact (hstep d hd).2

end Theorem33

/-! ### 4. Xiu–Zhang-type bound (Theorem 3.4) and `min` counterexample -/

section Theorem34

private lemma continuous_xiuZhangObj {ι : Type*} [Fintype ι] [Nonempty ι]
    (B₀ B₁ : Matrix ι ι ℝ) :
    Continuous fun z : ι → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ (B₀ *ᵥ z) i * (B₁ *ᵥ z) i := by
  have hsup : ∀ (s : Finset ι) (hs : s.Nonempty),
      Continuous fun z : ι → ℝ ↦ s.sup' hs fun i : ι ↦ (B₀ *ᵥ z) i * (B₁ *ᵥ z) i := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a =>
      simp only [Finset.sup'_singleton]
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
    | cons a s ha hs ih =>
      simp only [Finset.sup'_cons (H := hs) (hb := ha)]
      refine Continuous.max ?_ ih
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
  exact hsup Finset.univ Finset.univ_nonempty

private lemma xiuZhangAlpha_pos_of_hasRowWProperty_finTwo {ι : Type*} [Fintype ι] [Nonempty ι]
    {B₀ B₁ : Matrix ι ι ℝ} (hW : HasRowWProperty ![B₀, B₁]) :
    0 < xiuZhangAlpha B₀ B₁ := by
  let f : (ι → ℝ) → ℝ := fun z ↦
    Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ (B₀ *ᵥ z) i * (B₁ *ᵥ z) i
  have hsphere_ne : (Metric.sphere (0 : ι → ℝ) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  have hsphere_cpt : IsCompact (Metric.sphere (0 : ι → ℝ) 1) := isCompact_sphere 0 1
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hsphere_cpt.exists_isMinOn hsphere_ne
    (continuous_xiuZhangObj B₀ B₁).continuousOn
  have halpha_eq : xiuZhangAlpha B₀ B₁ = f z₀ := by
    rw [xiuZhangAlpha_def]
    refine le_antisymm (csInf_le (hsphere_cpt.image (continuous_xiuZhangObj B₀ B₁)).bddBelow
      ⟨z₀, hz₀_mem, rfl⟩) ?_
    refine le_csInf (hsphere_ne.image f) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hz₀_min hz
  rw [halpha_eq]
  have hz₀_ne : z₀ ≠ 0 := by
    intro h0
    rw [Metric.mem_sphere, h0, dist_self] at hz₀_mem
    exact zero_ne_one hz₀_mem
  have hnot_all : ¬ ∀ i : ι,
      (Finset.univ.inf' Finset.univ_nonempty fun j : Fin 2 ↦ (![B₀, B₁] j *ᵥ z₀) i) ≤ 0 ∧
        0 ≤ (Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦ (![B₀, B₁] j *ᵥ z₀) i) :=
    fun hall ↦ hz₀_ne (hW z₀ hall)
  push Not at hnot_all
  obtain ⟨i, hi⟩ := hnot_all
  have hprod_pos : 0 < (B₀ *ᵥ z₀) i * (B₁ *ᵥ z₀) i := by
    by_cases hle :
        (Finset.univ.inf' Finset.univ_nonempty fun j : Fin 2 ↦ (![B₀, B₁] j *ᵥ z₀) i) ≤ 0
    · have hgt := hi hle
      rw [Finset.sup'_lt_iff] at hgt
      have h0 : (B₀ *ᵥ z₀) i < 0 := by simpa using hgt 0 (Finset.mem_univ 0)
      have h1 : (B₁ *ᵥ z₀) i < 0 := by simpa using hgt 1 (Finset.mem_univ 1)
      exact mul_pos_of_neg_of_neg h0 h1
    · push Not at hle
      rw [Finset.lt_inf'_iff] at hle
      have h0 : 0 < (B₀ *ᵥ z₀) i := by simpa using hle 0 (Finset.mem_univ 0)
      have h1 : 0 < (B₁ *ᵥ z₀) i := by simpa using hle 1 (Finset.mem_univ 1)
      exact mul_pos h0 h1
  exact hprod_pos.trans_le (Finset.le_sup' (f := fun l : ι ↦ (B₀ *ᵥ z₀) l * (B₁ *ᵥ z₀) l)
    (Finset.mem_univ i))

/-- Under `HasRowWProperty (Option.elim · A₀ Atail)` and `Nonempty ι`, `evlcpXiAlpha A₀ Atail d` is
strictly positive for every `d ∈ RowSimplex κ' ι`. -/
theorem evlcpXiAlpha_pos_of_hasRowWProperty {κ' ι : Type*} [Fintype κ'] [Nonempty κ']
    [Fintype ι] [Nonempty ι] [DecidableEq ι] {A₀ : Matrix ι ι ℝ} {Atail : κ' → Matrix ι ι ℝ}
    (hW : HasRowWProperty (Option.elim · A₀ Atail)) {d : κ' → ι → ℝ} (hd : d ∈ RowSimplex κ' ι) :
    0 < evlcpXiAlpha A₀ Atail d := by
  rw [evlcpXiAlpha_def]
  exact xiuZhangAlpha_pos_of_hasRowWProperty_finTwo
    ((hasRowWProperty_option_iff_forall_tail A₀ Atail).mp hW d hd)

private lemma le_xiuZhangAlpha_mul_norm_sq {ι : Type*} [Fintype ι] [Nonempty ι]
    (B₀ B₁ : Matrix ι ι ℝ) (w : ι → ℝ) :
    xiuZhangAlpha B₀ B₁ * ‖w‖ ^ 2 ≤
      Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ (B₀ *ᵥ w) i * (B₁ *ᵥ w) i := by
  by_cases hw : w = 0
  · subst hw
    simp [Finset.sup'_const]
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let z : ι → ℝ := (‖w‖)⁻¹ • w
    have hz_mem : z ∈ Metric.sphere (0 : ι → ℝ) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
    have hsphere_cpt : IsCompact (Metric.sphere (0 : ι → ℝ) 1) := isCompact_sphere 0 1
    have halpha_le : xiuZhangAlpha B₀ B₁ ≤
        Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ (B₀ *ᵥ z) i * (B₁ *ᵥ z) i :=
      csInf_le (hsphere_cpt.image (continuous_xiuZhangObj B₀ B₁)).bddBelow ⟨z, hz_mem, rfl⟩
    have hscale : (Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ (B₀ *ᵥ w) i * (B₁ *ᵥ w) i) =
        ‖w‖ ^ 2 * Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ (B₀ *ᵥ z) i * (B₁ *ᵥ z) i := by
      have hterm : ∀ i : ι, (B₀ *ᵥ w) i * (B₁ *ᵥ w) i =
          ‖w‖ ^ 2 * ((B₀ *ᵥ z) i * (B₁ *ᵥ z) i) := fun i ↦ by
        simp only [z, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        have hmul : ‖w‖ * (‖w‖)⁻¹ = 1 := mul_inv_cancel₀ hw_pos.ne'
        calc
          (B₀ *ᵥ w) i * (B₁ *ᵥ w) i
              = (‖w‖ * (‖w‖)⁻¹) * (‖w‖ * (‖w‖)⁻¹) * ((B₀ *ᵥ w) i * (B₁ *ᵥ w) i) := by
                rw [hmul, one_mul, one_mul]
          _ = ‖w‖ ^ 2 * ((‖w‖⁻¹ * (B₀ *ᵥ w) i) * (‖w‖⁻¹ * (B₁ *ᵥ w) i)) := by ring
      simp_rw [hterm]
      have hsq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos hw_pos
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]
        intro i _
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (f := fun l : ι ↦ (B₀ *ᵥ z) l * (B₁ *ᵥ z) l) (Finset.mem_univ i))
          hsq_pos.le
      · rw [← le_div_iff₀' hsq_pos, Finset.sup'_le_iff]
        intro i _
        rw [le_div_iff₀' hsq_pos]
        exact Finset.le_sup' (f := fun l : ι ↦ ‖w‖ ^ 2 * ((B₀ *ᵥ z) l * (B₁ *ᵥ z) l))
          (Finset.mem_univ i)
    rw [hscale, mul_comm]
    exact mul_le_mul_of_nonneg_left halpha_le (sq_nonneg ‖w‖)

/-- **Theorem 3.4** (`\label{eq:310}`, pointwise witness form): under
`HasRowWProperty (Option.elim · A₀ Atail)`, for any solution `xStar` of `EVLCP` and any `x : ι → ℝ`,
there exists `d ∈ RowSimplex κ' ι` such that
`‖x - xStar‖ ≤ (‖A₀ + diagConvexComb Atail d‖_∞ / evlcpXiAlpha A₀ Atail d) * ‖evlcpResidual A q x‖`.
-/
theorem exists_rowSimplex_norm_sub_le_xiuZhangRatio_mul_residual {κ' ι : Type*}
    [Fintype κ'] [Nonempty κ'] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A₀ : Matrix ι ι ℝ} {Atail : κ' → Matrix ι ι ℝ}
    (hW : HasRowWProperty (Option.elim · A₀ Atail))
    {q₀ : ι → ℝ} {qtail : κ' → ι → ℝ} {xStar : ι → ℝ}
    (hxStar : IsEVLCPSolution (Option.elim · A₀ Atail) (Option.elim · q₀ qtail) xStar)
    (x : ι → ℝ) :
    ∃ d ∈ RowSimplex κ' ι,
      ‖x - xStar‖ ≤
        ((A₀ + diagConvexComb Atail d).linftyOpNorm / evlcpXiAlpha A₀ Atail d) *
          ‖evlcpResidual (Option.elim · A₀ Atail) (Option.elim · q₀ qtail) x‖ := by
  let A : Option κ' → Matrix ι ι ℝ := fun o ↦ Option.elim o A₀ Atail
  let q : Option κ' → ι → ℝ := fun o ↦ Option.elim o q₀ qtail
  obtain ⟨d, hd, htail_lin⟩ := evlcpResidual_sub_eq_diagConvexComb Atail qtail x xStar
  refine ⟨d, hd, ?_⟩
  have hα_pos : 0 < evlcpXiAlpha A₀ Atail d := evlcpXiAlpha_pos_of_hasRowWProperty hW hd
  by_cases hx_eq : x = xStar
  · subst hx_eq
    simp only [sub_self, norm_zero]
    exact mul_nonneg (div_nonneg (Matrix.linftyOpNorm_nonneg _) hα_pos.le) (norm_nonneg _)
  · have hw_pos : 0 < ‖x - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx_eq)
    let B₁ : Matrix ι ι ℝ := diagConvexComb Atail d
    let r : ι → ℝ := evlcpResidual A q x
    let rtail : ι → ℝ := evlcpResidual Atail qtail x
    let rtailStar : ι → ℝ := evlcpResidual Atail qtail xStar
    have hinf_opt : ∀ f : Option κ' → ℝ,
        (Finset.univ.inf' Finset.univ_nonempty f) =
          min (f none) (Finset.univ.inf' Finset.univ_nonempty fun j : κ' ↦ f (some j)) := by
      intro f
      refine le_antisymm ?_ ?_
      · refine le_min (Finset.inf'_le f (Finset.mem_univ none)) ?_
        rw [Finset.le_inf'_iff]
        intro j _
        exact Finset.inf'_le f (Finset.mem_univ (some j))
      · rw [Finset.le_inf'_iff]
        intro o _
        cases o with
        | none => exact min_le_left _ _
        | some j => exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))
    have hr_eq : ∀ i : ι, r i = min ((A₀ *ᵥ x + q₀) i) (rtail i) := by
      intro i
      simp only [r, rtail, evlcpResidual_apply, A, q]
      exact hinf_opt _
    have hrStar_i : ∀ i : ι, min ((A₀ *ᵥ xStar + q₀) i) (rtailStar i) = 0 := by
      intro i
      have h0 : evlcpResidual A q xStar i = 0 := congrFun hxStar i
      simp only [rtailStar, evlcpResidual_apply, A, q] at h0 ⊢
      rw [hinf_opt] at h0
      exact h0
    have hcomp_i : ∀ i : ι,
        ((A₀ *ᵥ (x - xStar)) i - r i) * ((B₁ *ᵥ (x - xStar)) i - r i) ≤ 0 := by
      intro i
      let sx : ℝ := (A₀ *ᵥ x + q₀) i - r i
      let tx : ℝ := rtail i - r i
      let sxStar : ℝ := (A₀ *ᵥ xStar + q₀) i
      let txStar : ℝ := rtailStar i
      have hsx : 0 ≤ sx := by
        dsimp only [sx]; rw [hr_eq i]; exact sub_nonneg.mpr (min_le_left _ _)
      have htx : 0 ≤ tx := by
        dsimp only [tx]; rw [hr_eq i]; exact sub_nonneg.mpr (min_le_right _ _)
      have hstx : sx * tx = 0 := by
        dsimp only [sx, tx]; rw [hr_eq i]
        rcases le_total ((A₀ *ᵥ x + q₀) i) (rtail i) with hle | hge
        · rw [min_eq_left hle]; ring
        · rw [min_eq_right hge]; ring
      have hsxStar : 0 ≤ sxStar := by
        have h0 := hrStar_i i
        exact (le_of_eq h0.symm).trans (min_le_left _ _)
      have htxStar : 0 ≤ txStar := by
        have h0 := hrStar_i i
        exact (le_of_eq h0.symm).trans (min_le_right _ _)
      have hstxStar : sxStar * txStar = 0 := by
        have h0 := hrStar_i i
        rcases le_total sxStar txStar with hle | hge
        · rw [min_eq_left hle] at h0; rw [h0, zero_mul]
        · rw [min_eq_right hge] at h0; rw [h0, mul_zero]
      have hs_diff : sx - sxStar = (A₀ *ᵥ (x - xStar)) i - r i := by
        dsimp only [sx, sxStar]
        rw [Matrix.mulVec_sub]
        simp only [Pi.sub_apply, Pi.add_apply]
        ring
      have ht_diff : tx - txStar = (B₁ *ᵥ (x - xStar)) i - r i := by
        have hlin_i : rtail i - rtailStar i = (B₁ *ᵥ (x - xStar)) i := congrFun htail_lin i
        dsimp only [tx, txStar]
        linarith
      rw [← hs_diff, ← ht_diff]
      have hid : (sx - sxStar) * (tx - txStar) =
          sx * tx - sx * txStar - sxStar * tx + sxStar * txStar := by ring
      rw [hid, hstx, hstxStar]
      nlinarith [mul_nonneg hsx htxStar, mul_nonneg hsxStar htx]
    have hquad_i : ∀ i : ι,
        (A₀ *ᵥ (x - xStar)) i * (B₁ *ᵥ (x - xStar)) i ≤
          (A₀ + B₁).linftyOpNorm * ‖r‖ * ‖x - xStar‖ := by
      intro i
      have h1 := hcomp_i i
      have h2 : (A₀ *ᵥ (x - xStar)) i * (B₁ *ᵥ (x - xStar)) i ≤
          r i * ((A₀ + B₁) *ᵥ (x - xStar)) i := by
        rw [Matrix.add_mulVec, Pi.add_apply]
        nlinarith [sq_nonneg (r i)]
      have hr_le : |r i| ≤ ‖r‖ := norm_le_pi_norm r i
      have hsum_le : |((A₀ + B₁) *ᵥ (x - xStar)) i| ≤
          (A₀ + B₁).linftyOpNorm * ‖x - xStar‖ :=
        (norm_le_pi_norm ((A₀ + B₁) *ᵥ (x - xStar)) i).trans
          (norm_mulVec_le_linftyOpNorm (A₀ + B₁) (x - xStar))
      have hprod_abs : r i * ((A₀ + B₁) *ᵥ (x - xStar)) i ≤
          ‖r‖ * ((A₀ + B₁).linftyOpNorm * ‖x - xStar‖) :=
        (le_abs_self _).trans (by
          rw [abs_mul]
          exact mul_le_mul hr_le hsum_le (abs_nonneg _) (norm_nonneg _))
      linarith
    have hsup_le : (Finset.univ.sup' Finset.univ_nonempty
        fun i : ι ↦ (A₀ *ᵥ (x - xStar)) i * (B₁ *ᵥ (x - xStar)) i) ≤
        (A₀ + B₁).linftyOpNorm * ‖r‖ * ‖x - xStar‖ := by
      rw [Finset.sup'_le_iff]
      intro i _
      exact hquad_i i
    have hlow := (le_xiuZhangAlpha_mul_norm_sq A₀ B₁ (x - xStar)).trans hsup_le
    rw [← evlcpXiAlpha_def] at hlow
    have hcancel : evlcpXiAlpha A₀ Atail d * ‖x - xStar‖ ≤ (A₀ + B₁).linftyOpNorm * ‖r‖ := by
      nlinarith [sq (‖x - xStar‖)]
    rw [div_mul_eq_mul_div, le_div_iff₀ hα_pos, mul_comm]
    exact hcancel

private lemma continuous_xiuZhangAlpha {ι : Type*} [Fintype ι] [Nonempty ι]
    (B₀ : Matrix ι ι ℝ) :
    Continuous fun B₁ : Matrix ι ι ℝ ↦ xiuZhangAlpha B₀ B₁ := by
  have hlip : ∀ B₁ B₂ : Matrix ι ι ℝ,
      |xiuZhangAlpha B₀ B₁ - xiuZhangAlpha B₀ B₂| ≤
        B₀.linftyOpNorm * (B₁ - B₂).linftyOpNorm := by
    have hone_side : ∀ B₁ B₂ : Matrix ι ι ℝ,
        xiuZhangAlpha B₀ B₁ - xiuZhangAlpha B₀ B₂ ≤
          B₀.linftyOpNorm * (B₁ - B₂).linftyOpNorm := by
      intro B₁ B₂
      have hsphere_ne : (Metric.sphere (0 : ι → ℝ) 1).Nonempty :=
        NormedSpace.sphere_nonempty.mpr zero_le_one
      have hsphere_cpt : IsCompact (Metric.sphere (0 : ι → ℝ) 1) := isCompact_sphere 0 1
      rw [sub_le_iff_le_add', ← sub_le_iff_le_add, xiuZhangAlpha_def (B₁ := B₂)]
      refine le_csInf (hsphere_ne.image fun z : ι → ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ (B₀ *ᵥ z) i * (B₂ *ᵥ z) i) ?_
      rintro _ ⟨z, hz, rfl⟩
      have hznorm : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      have halpha_le : xiuZhangAlpha B₀ B₁ ≤
          Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ (B₀ *ᵥ z) i * (B₁ *ᵥ z) i :=
        csInf_le (hsphere_cpt.image (continuous_xiuZhangObj B₀ B₁)).bddBelow ⟨z, hz, rfl⟩
      have hsup_le : (Finset.univ.sup' Finset.univ_nonempty
          fun i : ι ↦ (B₀ *ᵥ z) i * (B₁ *ᵥ z) i) ≤
          (Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ (B₀ *ᵥ z) i * (B₂ *ᵥ z) i) +
            B₀.linftyOpNorm * (B₁ - B₂).linftyOpNorm := by
        rw [Finset.sup'_le_iff]
        intro i _
        have hdiff : (B₀ *ᵥ z) i * (B₁ *ᵥ z) i - (B₀ *ᵥ z) i * (B₂ *ᵥ z) i ≤
            B₀.linftyOpNorm * (B₁ - B₂).linftyOpNorm := by
          have hid : (B₀ *ᵥ z) i * (B₁ *ᵥ z) i - (B₀ *ᵥ z) i * (B₂ *ᵥ z) i =
              (B₀ *ᵥ z) i * (((B₁ - B₂) *ᵥ z) i) := by
            rw [Matrix.sub_mulVec, Pi.sub_apply]
            ring
          rw [hid]
          have h0 : |(B₀ *ᵥ z) i| ≤ B₀.linftyOpNorm := by
            simpa [hznorm] using (norm_le_pi_norm (B₀ *ᵥ z) i).trans
              (norm_mulVec_le_linftyOpNorm B₀ z)
          have h12 : |((B₁ - B₂) *ᵥ z) i| ≤ (B₁ - B₂).linftyOpNorm := by
            simpa [hznorm] using (norm_le_pi_norm ((B₁ - B₂) *ᵥ z) i).trans
              (norm_mulVec_le_linftyOpNorm (B₁ - B₂) z)
          exact (le_abs_self _).trans (by
            rw [abs_mul]
            exact mul_le_mul h0 h12 (abs_nonneg _) (Matrix.linftyOpNorm_nonneg _))
        linarith [Finset.le_sup' (f := fun l : ι ↦ (B₀ *ᵥ z) l * (B₂ *ᵥ z) l)
          (Finset.mem_univ i)]
      linarith
    intro B₁ B₂
    rw [abs_sub_le_iff]
    refine ⟨hone_side B₁ B₂, ?_⟩
    have hneg : (B₂ - B₁).linftyOpNorm = (B₁ - B₂).linftyOpNorm := by
      simp only [Matrix.linftyOpNorm_def, Matrix.sub_apply]
      congr 1
      refine Finset.sup_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← neg_sub, nnNorm_neg]
    simpa [hneg] using hone_side B₂ B₁
  rw [continuous_iff_continuousAt]
  intro B₂
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have htend : Filter.Tendsto (fun B₁ : Matrix ι ι ℝ ↦ B₀.linftyOpNorm * (B₁ - B₂).linftyOpNorm)
      (nhds B₂) (nhds 0) := by
    have h0 : B₀.linftyOpNorm * (B₂ - B₂).linftyOpNorm = 0 := by
      simp [Matrix.linftyOpNorm_def]
    rw [← h0]
    exact (continuous_const.mul (continuous_linftyOpNorm.comp
      (continuous_id.sub continuous_const))).tendsto B₂
  filter_upwards [htend.eventually (gt_mem_nhds hε)] with B₁ hlt
  rw [Real.dist_eq]
  exact (hlip B₁ B₂).trans_lt hlt

/-- Under `HasRowWProperty (Option.elim · A₀ Atail)` and `Nonempty ι`, the set of Xiu–Zhang error
ratios `{‖A₀ + ∑ D_j A_j‖_∞ / evlcpXiAlpha A₀ Atail d | d ∈ RowSimplex κ' ι}` is bounded above. -/
theorem bddAbove_xiuZhangRatio {κ' ι : Type*} [Fintype κ'] [Nonempty κ'] [Fintype ι]
    [Nonempty ι] [DecidableEq ι] {A₀ : Matrix ι ι ℝ} {Atail : κ' → Matrix ι ι ℝ}
    (hW : HasRowWProperty (Option.elim · A₀ Atail)) :
    BddAbove ((fun d : κ' → ι → ℝ ↦
      (A₀ + diagConvexComb Atail d).linftyOpNorm / evlcpXiAlpha A₀ Atail d) ''
      RowSimplex κ' ι) := by
  have hnum : Continuous fun d : κ' → ι → ℝ ↦ (A₀ + diagConvexComb Atail d).linftyOpNorm :=
    continuous_linftyOpNorm.comp (continuous_const.add (continuous_diagConvexComb Atail))
  have hden : Continuous fun d : κ' → ι → ℝ ↦ evlcpXiAlpha A₀ Atail d :=
    (continuous_xiuZhangAlpha A₀).comp (continuous_diagConvexComb Atail)
  have hquot : ContinuousOn (fun d : κ' → ι → ℝ ↦
      (A₀ + diagConvexComb Atail d).linftyOpNorm / evlcpXiAlpha A₀ Atail d)
      (RowSimplex κ' ι) :=
    hnum.continuousOn.div hden.continuousOn fun d hd ↦
      (evlcpXiAlpha_pos_of_hasRowWProperty hW hd).ne'
  exact (isCompact_rowSimplex.image_of_continuousOn hquot).bddAbove

/-- **Theorem 3.4** (`\label{eq:310}`, global supremum form): under
`HasRowWProperty (Option.elim · A₀ Atail)`,
`‖x - xStar‖ ≤ sSup_{d ∈ RowSimplex κ' ι} (‖A₀ + ∑ D_j A_j‖_∞ / evlcpXiAlpha A₀ Atail d) * ‖r(x)‖`.
-/
theorem norm_sub_le_sup_xiuZhangRatio_mul_residual {κ' ι : Type*}
    [Fintype κ'] [Nonempty κ'] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A₀ : Matrix ι ι ℝ} {Atail : κ' → Matrix ι ι ℝ}
    (hW : HasRowWProperty (Option.elim · A₀ Atail))
    {q₀ : ι → ℝ} {qtail : κ' → ι → ℝ} {xStar : ι → ℝ}
    (hxStar : IsEVLCPSolution (Option.elim · A₀ Atail) (Option.elim · q₀ qtail) xStar)
    (x : ι → ℝ) :
    ‖x - xStar‖ ≤
      sSup ((fun d : κ' → ι → ℝ ↦
        (A₀ + diagConvexComb Atail d).linftyOpNorm / evlcpXiAlpha A₀ Atail d) ''
        RowSimplex κ' ι) *
        ‖evlcpResidual (Option.elim · A₀ Atail) (Option.elim · q₀ qtail) x‖ := by
  obtain ⟨d, hd, hle⟩ :=
    exists_rowSimplex_norm_sub_le_xiuZhangRatio_mul_residual hW hxStar x
  exact hle.trans
    (mul_le_mul_of_nonneg_right (le_csSup (bddAbove_xiuZhangRatio hW) ⟨d, hd, rfl⟩)
      (norm_nonneg _))

/-- Counterexample to the `min_{D₁, …, D_k}` (`sInf`) formulation of Eq. (3.10) in Theorem 3.4:
on `ι = Fin 1`, `κ' = Fin 2` with `A₀ = !![100]`, `A₁ = !![1]`, `A₂ = !![100]`, `q = 0`,
`xStar = 0`, and `x = ![1]`, the block family has the row `W`-property and
`‖x - xStar‖ = ‖r(x)‖ = 1`, yet the `sInf` ratio over `RowSimplex` is at most `1 / 50 < 1`. -/
theorem theorem_3_4_min_counterexample :
    ∃ (A₀ : Matrix (Fin 1) (Fin 1) ℝ) (Atail : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ)
      (q₀ : Fin 1 → ℝ) (qtail : Fin 2 → Fin 1 → ℝ) (xStar x : Fin 1 → ℝ),
      HasRowWProperty (Option.elim · A₀ Atail) ∧
      IsEVLCPSolution (Option.elim · A₀ Atail) (Option.elim · q₀ qtail) xStar ∧
      sInf ((fun d : Fin 2 → Fin 1 → ℝ ↦
        (A₀ + diagConvexComb Atail d).linftyOpNorm / evlcpXiAlpha A₀ Atail d) ''
        RowSimplex (Fin 2) (Fin 1)) *
        ‖evlcpResidual (Option.elim · A₀ Atail) (Option.elim · q₀ qtail) x‖ <
        ‖x - xStar‖ := by
  let A₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![100]]
  let Atail : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := ![Matrix.of ![![1]], Matrix.of ![![100]]]
  let q₀ : Fin 1 → ℝ := ![0]
  let qtail : Fin 2 → Fin 1 → ℝ := ![![0], ![0]]
  let xStar : Fin 1 → ℝ := ![0]
  let x : Fin 1 → ℝ := ![1]
  have hinf_opt : ∀ g : Option (Fin 2) → ℝ,
      (Finset.univ.inf' Finset.univ_nonempty g) =
        min (g none) (min (g (some 0)) (g (some 1))) := by
    intro g
    refine le_antisymm ?_ ?_
    · exact le_min (Finset.inf'_le g (Finset.mem_univ none))
        (le_min (Finset.inf'_le g (Finset.mem_univ (some 0)))
          (Finset.inf'_le g (Finset.mem_univ (some 1))))
    · rw [Finset.le_inf'_iff]
      intro o _
      cases o with
      | none => exact min_le_left _ _
      | some j =>
        fin_cases j
        · exact (min_le_right _ _).trans (min_le_left _ _)
        · exact (min_le_right _ _).trans (min_le_right _ _)
  have hW : HasRowWProperty (Option.elim · A₀ Atail) := by
    rw [hasRowWProperty_iff]
    intro v hv
    ext i
    fin_cases i
    obtain ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩⟩ := hv 0
    have hpos_entry : ∀ o : Option (Fin 2), 0 < Option.elim o A₀ Atail 0 0 := by
      intro o
      cases o with
      | none => norm_num [A₀]
      | some j => fin_cases j <;> norm_num [Atail]
    have hmul1 : Option.elim j₁ A₀ Atail 0 0 * v 0 ≤ 0 := by
      simpa [Matrix.mulVec, dotProduct] using hj₁
    have hmul2 : 0 ≤ Option.elim j₂ A₀ Atail 0 0 * v 0 := by
      simpa [Matrix.mulVec, dotProduct] using hj₂
    have hv_le : v 0 ≤ 0 := nonpos_of_mul_nonpos_right hmul1 (hpos_entry j₁)
    have hv_ge : 0 ≤ v 0 := nonneg_of_mul_nonneg_right hmul2 (hpos_entry j₂)
    exact le_antisymm hv_le hv_ge
  have hxStar : IsEVLCPSolution (Option.elim · A₀ Atail) (Option.elim · q₀ qtail) xStar := by
    rw [isEVLCPSolution_iff]
    intro i
    fin_cases i
    rw [evlcpResidual_apply, hinf_opt]
    norm_num [A₀, Atail, q₀, qtail, xStar, Matrix.mulVec, dotProduct]
  have hr_norm : ‖evlcpResidual (Option.elim · A₀ Atail) (Option.elim · q₀ qtail) x‖ = 1 := by
    have hval : evlcpResidual (Option.elim · A₀ Atail) (Option.elim · q₀ qtail) x 0 = 1 := by
      rw [evlcpResidual_apply, hinf_opt]
      norm_num [A₀, Atail, q₀, qtail, x, Matrix.mulVec, dotProduct]
    rw [Pi.norm_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sup_singleton, coe_nnNorm,
      Real.norm_eq_abs, hval, abs_one]
  have hx_norm : ‖x - xStar‖ = 1 := by
    rw [Pi.norm_def]
    simp [Finset.univ_unique, x, xStar]
  let d₀ : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ 0, fun _ ↦ 1]
  have hd₀ : d₀ ∈ RowSimplex (Fin 2) (Fin 1) := by
    refine ⟨fun j i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases j <;> simp [d₀]
    · simp [d₀, Fin.sum_univ_two]
  have hnorm_d₀ : (A₀ + diagConvexComb Atail d₀).linftyOpNorm = 200 := by
    rw [Matrix.linftyOpNorm_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sup_singleton, Finset.sum_singleton,
      coe_nnNorm, Real.norm_eq_abs, Matrix.add_apply, diagConvexComb_apply, Fin.sum_univ_two]
    norm_num [A₀, Atail, d₀]
  have halpha_d₀ : evlcpXiAlpha A₀ Atail d₀ = 10000 := by
    rw [evlcpXiAlpha_def, xiuZhangAlpha_def]
    have himg : ((fun z : Fin 1 → ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty fun i : Fin 1 ↦
          (A₀ *ᵥ z) i * (diagConvexComb Atail d₀ *ᵥ z) i) '' Metric.sphere (0 : Fin 1 → ℝ) 1) =
        {10000} := by
      ext y
      simp only [Set.mem_image, Metric.mem_sphere, dist_zero_right, Set.mem_singleton_iff]
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [Pi.norm_def] at hz
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sup_singleton, coe_nnNorm,
          Real.norm_eq_abs] at hz
        have hzsq : z 0 ^ 2 = 1 := by
          rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hz with h1 | h2 <;> nlinarith
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sup'_singleton,
          Matrix.mulVec, dotProduct, Finset.sum_singleton, diagConvexComb_apply, Fin.sum_univ_two]
        have hcalc : (A₀ 0 0 * z 0) * ((d₀ 0 0 * Atail 0 0 0 + d₀ 1 0 * Atail 1 0 0) * z 0) =
            10000 * z 0 ^ 2 := by
          norm_num [A₀, Atail, d₀]
          ring
        rw [hcalc, hzsq, mul_one]
      · rintro rfl
        refine ⟨![1], ?_, ?_⟩
        · rw [Pi.norm_def]
          simp [Finset.univ_unique]
        · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sup'_singleton,
            Matrix.mulVec, dotProduct, Finset.sum_singleton, diagConvexComb_apply, Fin.sum_univ_two]
          norm_num [A₀, Atail, d₀]
    rw [himg, csInf_singleton]
  have hbdd_below : BddBelow ((fun d : Fin 2 → Fin 1 → ℝ ↦
      (A₀ + diagConvexComb Atail d).linftyOpNorm / evlcpXiAlpha A₀ Atail d) ''
      RowSimplex (Fin 2) (Fin 1)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    exact div_nonneg (Matrix.linftyOpNorm_nonneg _) (evlcpXiAlpha_pos_of_hasRowWProperty hW hd).le
  have hinf_le : sInf ((fun d : Fin 2 → Fin 1 → ℝ ↦
      (A₀ + diagConvexComb Atail d).linftyOpNorm / evlcpXiAlpha A₀ Atail d) ''
      RowSimplex (Fin 2) (Fin 1)) ≤ 1 / 50 := by
    have hle := csInf_le hbdd_below ⟨d₀, hd₀, rfl⟩
    dsimp only at hle
    rw [hnorm_d₀, halpha_d₀] at hle
    linarith
  refine ⟨A₀, Atail, q₀, qtail, xStar, x, hW, hxStar, ?_⟩
  rw [hr_norm, hx_norm, mul_one]
  linarith

end Theorem34

end Papers.arxiv_2202_13036
