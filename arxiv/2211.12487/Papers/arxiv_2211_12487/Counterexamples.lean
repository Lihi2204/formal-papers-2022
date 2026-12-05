module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doruk Aksoy, David J. Gorsich, Shravan
   Veerapaneni, Alex A. Gorodetsky, "An Incremental Tensor Train Decomposition Algorithm",
   arXiv:2211.12487, https://arxiv.org/abs/2211.12487, DOI: https://doi.org/10.1137/22m1537734.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12487.TTIceStar

/-!
# Concrete `2 × 2 × 2` Counterexamples for Source Discrepancies (`README.md#formalization-notes`)

Compiling counterexamples on genuine non-degenerate `AccumTT 2 (fun _ ↦ 2)` and `BatchTensor`
carriers satisfying every standing assumption of `arXiv:2211.12487` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_12487.errata_svdfirst_equality_counterexample`: exhibits a nonzero `2 × 2`
  mode-1 residual `R₁` of unit Frobenius norm and tolerance `eps = 1 / 2 > 0` for which no discrete
  rank-`r` truncated SVD attains exact equality `‖R₁ - R₁.truncatedSVD r‖_F = eps` (showing why
  `\eqref{eq:svdfirst}` holds as `≤ eps` rather than `= eps`).
* `Papers.arxiv_2211_12487.errata_skip_first_mode_not_guaranteed_counterexample`: exhibits a
  rank-1 accumulation `A : AccumTT 2 (fun _ ↦ 2)` and nonzero `2`-observation batch `Y` satisfying
  `batchRelError A Y ≤ epsDes` (`4 / 5 ≤ 4 / 5`) for which `ttIceUpdate` with uniform mode
  tolerances `epsDes * ‖Y‖_F / √2` strictly exceeds the mode-1 residual threshold (`4 / √2 < 4`)
  and strictly increases the first TT-rank (`A.rank 1 < A'.rank 1`), clarifying Section 3.3
  lines 591–592 for `d ≥ 2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.12487`) and
`README.md#formalization-notes`:
* Section 3.1 (`\eqref{eq:svdfirst}`, line 325)
* Section 3.3 (skip-update remark on lines 591–592; repaired in `Heuristics.lean` via
  `ttIce_skip_update_of_batchRelError_le` and `ttIceUpdate_rank_eq_of_batchRelError_le_div_sqrt`)
-/

public section

namespace Papers.arxiv_2211_12487

open scoped Matrix Matrix.Norms.Frobenius
open Matrix TensorTrain

section ErrataCounterexamples

private def cIdx22 (a b : Fin 2) : SpatialIdx (fun _ : Fin 2 ↦ 2) :=
  fun q ↦ if q.1 = 0 then a else b

@[simp]
private lemma cIdx22_zero (a b : Fin 2) : cIdx22 a b 0 = a := rfl

@[simp]
private lemma cIdx22_one (a b : Fin 2) : cIdx22 a b 1 = b := rfl

private lemma sum_spatialIdx_two_two (f : SpatialIdx (fun _ : Fin 2 ↦ 2) → ℝ) :
    ∑ i : SpatialIdx (fun _ : Fin 2 ↦ 2), f i =
      f (cIdx22 0 0) + f (cIdx22 0 1) + f (cIdx22 1 0) + f (cIdx22 1 1) := by
  let e : SpatialIdx (fun _ : Fin 2 ↦ 2) ≃ Fin 2 × Fin 2 :=
    { toFun := fun i ↦ (i 0, i 1)
      invFun := fun p ↦ cIdx22 p.1 p.2
      left_inv := fun i ↦ funext fun q ↦ by fin_cases q <;> rfl
      right_inv := fun _ ↦ Prod.ext rfl rfl }
  rw [Fintype.sum_equiv e f
    (fun p : Fin 2 × Fin 2 ↦ f (e.symm p)) (fun i ↦ congrArg f (e.symm_apply_apply i).symm),
    Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  change (f (cIdx22 0 0) + f (cIdx22 0 1)) + (f (cIdx22 1 0) + f (cIdx22 1 1)) = _
  ring

private lemma sum_ttSuffixIdx_two_one (f : TTSuffixIdx (fun _ : Fin 2 ↦ 2) 1 → ℝ) :
    ∑ J : TTSuffixIdx (fun _ : Fin 2 ↦ 2) 1, f J =
      f (fun _ ↦ 0) + f (fun _ ↦ 1) := by
  let e : TTSuffixIdx (fun _ : Fin 2 ↦ 2) 1 ≃ Fin 2 :=
    { toFun := fun J ↦ J 0
      invFun := fun v _ ↦ v
      left_inv := fun J ↦ funext fun q ↦ by
        have hq : q = 0 := Fin.ext (by have := q.isLt; omega)
        rw [hq]
      right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv e f (fun v ↦ f (fun _ ↦ v)) (fun J ↦ by
    congr 1; funext q
    have hq : q = 0 := Fin.ext (by have := q.isLt; omega)
    rw [hq]; rfl)]
  exact Fin.sum_univ_two _

/-- Counterexample on a non-degenerate `2 × 2` mode-1 residual matrix showing that for a positive
tolerance `eps = 1 / 2`, no discrete rank-`r` truncated SVD of the mode-1 residual `R₁` attains
exact equality `‖R₁ - R₁.truncatedSVD r‖_F = eps` (only the inequality `≤ eps` holds). -/
theorem errata_svdfirst_equality_counterexample :
    ∃ (n : Fin 2 → ℕ) (A : AccumTT 2 n) (Y : BatchTensor n 2) (eps : ℝ),
      n = (fun _ ↦ 2) ∧
      A.numObs = 1 ∧
      Y ≠ 0 ∧
      0 < eps ∧
      let R₁ := orthResidual (A.coreU 0)
        (reshapeStep 0 (by omega) (ttIcePassBase A Y (fun _ ↦ eps)).projMat)
      R₁ ≠ 0 ∧
      ∀ r : ℕ, ‖R₁ - R₁.truncatedSVD r‖ ≠ eps := by
  let n : Fin 2 → ℕ := fun _ ↦ 2
  let u0 : Matrix (Fin 1 × Fin 2) (Fin 1) ℝ :=
    Matrix.of fun ⟨_, i⟩ _ ↦ if i.1 = 0 then 1 else 0
  have hu0 : u0.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b; fin_cases a; fin_cases b
    simp [u0, Matrix.mul_apply, Fintype.sum_prod_type]
  let A : AccumTT 2 n :=
    { numObs := 1
      rank := fun _ ↦ 1
      rank_zero := rfl
      coreU := fun _ ↦ u0
      coreU_orth := fun _ ↦ hu0
      lastCore := Matrix.of fun _ _ ↦ 1 }
  let Y : BatchTensor n 2 := fun i j ↦
    if (i 0).1 = 1 ∧ (i 1).1 = 0 ∧ j.1 = 0 then 1 else 0
  have hY : Y ≠ 0 := by
    intro h
    have hv := congrFun (congrFun h (cIdx22 1 0)) 0
    norm_num [Y] at hv
  let eps : ℝ := 1 / 2
  let M₁ : Matrix (Fin (A.rank (0 : Fin 2).castSucc) × Fin (n 0)) (BatchSuffixIdx n 2 1) ℝ :=
    reshapeStep 0 (by omega) (ttIcePassBase A Y (fun _ ↦ eps)).projMat
  let R₁ := orthResidual (A.coreU 0) M₁
  have hres : ∀ (y : Fin 2) (J : TTSuffixIdx n 1) (col : Fin 2),
      M₁ (0, y) (J, col) =
        if y.1 = 1 ∧ (J 0).1 = 0 ∧ col.1 = 0 then 1 else 0 := by
    intro y J col
    have hev : M₁ (0, y) (J, col) =
        Y (ttSuffixZeroEquiv n ((ttSuffixStepEquiv n 0 (by omega)).symm (y, J))) col :=
      (reshapeStep_apply 0 (by omega) (ttIcePassBase A Y (fun _ ↦ eps)).projMat 0 y J col).trans
        (ttIcePassBase_projMat_apply A Y (fun _ ↦ eps) 0
          ((ttSuffixStepEquiv n 0 (by omega)).symm (y, J)) col)
    rw [hev]
    dsimp only [Y]
    have h0 :
        (ttSuffixZeroEquiv n ((ttSuffixStepEquiv n 0 (by omega)).symm (y, J)) 0).1 = y.1 :=
      (ttSuffixZeroEquiv_val n _ 0).trans
        (ttSuffixStepEquiv_symm_val_zero n 0 (by omega) y J (by omega))
    have h1 :
        (ttSuffixZeroEquiv n ((ttSuffixStepEquiv n 0 (by omega)).symm (y, J)) 1).1 = (J 0).1 :=
      (ttSuffixZeroEquiv_val n _ 1).trans
        (ttSuffixStepEquiv_symm_val_succ n 0 (by omega) y J 0)
    rw [h0, h1]
  have hR₁_entry : ∀ (a : Fin 1) (x : Fin 2) (J : TTSuffixIdx n 1) (col : Fin 2),
      R₁ (a, x) (J, col) = if x.1 = 1 ∧ (J 0).1 = 0 ∧ col.1 = 0 then 1 else 0 := by
    intro a x J col
    fin_cases a
    have hstep : ∀ (M : Matrix (Fin 1 × Fin 2) (BatchSuffixIdx n 2 1) ℝ),
        (∀ y : Fin 2, M (0, y) (J, col) = if y.1 = 1 ∧ (J 0).1 = 0 ∧ col.1 = 0 then 1 else 0) →
        orthResidual (A.coreU 0) M (0, x) (J, col) =
          if x.1 = 1 ∧ (J 0).1 = 0 ∧ col.1 = 0 then 1 else 0 := by
      intro M hM
      rw [orthResidual_def, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_assoc,
        Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_one, Fin.sum_univ_two, hM 0, hM 1, hM x]
      have hu0_0 : A.coreU 0 (0, 0) 0 = 1 := rfl
      have hu0_1 : A.coreU 0 (0, 1) 0 = 0 := rfl
      rw [Matrix.transpose_apply, Matrix.transpose_apply, hu0_0, hu0_1]
      fin_cases x
      · change (if (0 : ℕ) = 1 ∧ (J 0).1 = 0 ∧ col.1 = 0 then (1 : ℝ) else 0) -
          1 * (1 * (if (0 : ℕ) = 1 ∧ (J 0).1 = 0 ∧ col.1 = 0 then 1 else 0) +
            0 * (if (1 : ℕ) = 1 ∧ (J 0).1 = 0 ∧ col.1 = 0 then 1 else 0)) =
          if (0 : ℕ) = 1 ∧ (J 0).1 = 0 ∧ col.1 = 0 then 1 else 0
        norm_num
      · change (if (1 : ℕ) = 1 ∧ (J 0).1 = 0 ∧ col.1 = 0 then (1 : ℝ) else 0) -
          0 * (1 * (if (0 : ℕ) = 1 ∧ (J 0).1 = 0 ∧ col.1 = 0 then 1 else 0) +
            0 * (if (1 : ℕ) = 1 ∧ (J 0).1 = 0 ∧ col.1 = 0 then 1 else 0)) =
          if (1 : ℕ) = 1 ∧ (J 0).1 = 0 ∧ col.1 = 0 then 1 else 0
        ring
    exact hstep M₁ (fun y ↦ hres y J col)
  have hR₁_norm_sq : ‖R₁‖ ^ 2 = 1 := by
    rw [frobenius_norm_sq_eq_sum_sq, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]
    have hrow : ∀ x : Fin 2,
        ∑ p : BatchSuffixIdx n 2 1, (R₁ (0, x) p) ^ 2 = if x.1 = 1 then 1 else 0 := by
      intro x
      rw [Fintype.sum_prod_type]
      simp_rw [Fin.sum_univ_two, hR₁_entry]
      rw [sum_ttSuffixIdx_two_one]
      fin_cases x <;> norm_num
    rw [hrow 0, hrow 1]
    norm_num
  have hR₁_ne : R₁ ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow two_ne_zero] at hR₁_norm_sq
    norm_num at hR₁_norm_sq
  let colVec : Matrix (Fin 1 × Fin 2) (Fin 1) ℝ :=
    Matrix.of fun ⟨_, x⟩ _ ↦ if x.1 = 1 then 1 else 0
  let rowVec : Matrix (Fin 1) (BatchSuffixIdx n 2 1) ℝ :=
    Matrix.of fun _ ⟨J, col⟩ ↦ if (J 0).1 = 0 ∧ col.1 = 0 then 1 else 0
  have hR₁_factor : R₁ = colVec * rowVec := by
    ext ⟨a, x⟩ ⟨J, col⟩
    fin_cases a
    rw [hR₁_entry, Matrix.mul_apply, Fin.sum_univ_one]
    simp only [colVec, rowVec, Matrix.of_apply]
    split_ifs <;> simp_all
  have hR₁_rank_le : R₁.rank ≤ 1 := by
    rw [hR₁_factor]
    exact le_trans (Matrix.rank_mul_le_left colVec rowVec)
      (by simpa using Matrix.rank_le_card_width colVec)
  refine ⟨n, A, Y, eps, rfl, rfl, hY, by norm_num [eps], hR₁_ne, fun r ↦ ?_⟩
  have h01 : ‖R₁ - R₁.truncatedSVD r‖ ^ 2 = 0 ∨ ‖R₁ - R₁.truncatedSVD r‖ ^ 2 = 1 := by
    by_cases hr : r = 0
    · subst hr
      right
      rw [Matrix.truncatedSVD_zero, sub_zero, hR₁_norm_sq]
    · left
      have hr1 : R₁.rank ≤ r := le_trans hR₁_rank_le (Nat.one_le_iff_ne_zero.mpr hr)
      have hey := R₁.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le (B := R₁) hr1
      rw [sub_self, norm_zero, zero_pow two_ne_zero] at hey
      have htsvd := R₁.frobenius_norm_sub_truncatedSVD_sq r
      exact le_antisymm (htsvd.le.trans hey) (sq_nonneg _)
  intro heq
  rw [heq] at h01
  norm_num [eps] at h01

/-- Counterexample on a non-degenerate `2 × 2 × 2` accumulation `A : AccumTT 2 (fun _ ↦ 2)` and
`2`-observation batch `Y` showing that `batchRelError A Y ≤ epsDes` does not prevent `ttIceUpdate`
with `uniformTolerance Y epsDes` from expanding the first TT-core (`A.rank 1 < A'.rank 1`). -/
theorem errata_skip_first_mode_not_guaranteed_counterexample :
    ∃ (n : Fin 2 → ℕ) (A : AccumTT 2 n) (Y : BatchTensor n 2) (epsDes : ℝ) (hepsDes : 0 < epsDes),
      n = (fun _ ↦ 2) ∧
      A.numObs = 1 ∧
      Y ≠ 0 ∧
      batchRelError A Y ≤ epsDes ∧
      uniformTolerance Y epsDes 0 <
        ‖orthResidual (A.coreU 0)
          (reshapeStep 0 (by omega) (ttIcePassBase A Y (uniformTolerance Y epsDes)).projMat)‖ ∧
      A.rank 1 <
        (ttIceUpdate A Y (uniformTolerance Y epsDes)
          (uniformTolerance_nonneg Y hepsDes.le)).rank 1 := by
  let n : Fin 2 → ℕ := fun _ ↦ 2
  let u0 : Matrix (Fin 1 × Fin 2) (Fin 1) ℝ :=
    Matrix.of fun ⟨_, i⟩ _ ↦ if i.1 = 0 then 1 else 0
  have hu0 : u0.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b; fin_cases a; fin_cases b
    simp [u0, Matrix.mul_apply, Fintype.sum_prod_type]
  let A : AccumTT 2 n :=
    { numObs := 1
      rank := fun _ ↦ 1
      rank_zero := rfl
      coreU := fun _ ↦ u0
      coreU_orth := fun _ ↦ hu0
      lastCore := Matrix.of fun _ _ ↦ 1 }
  let Y : BatchTensor n 2 := fun i j ↦
    if (i 0).1 = 0 ∧ (i 1).1 = 0 ∧ j.1 = 0 then 3
    else if (i 0).1 = 1 ∧ (i 1).1 = 0 ∧ j.1 = 1 then 4
    else 0
  have hY : Y ≠ 0 := by
    intro h
    have hv := congrFun (congrFun h (cIdx22 0 0)) 0
    norm_num [Y] at hv
  have hYnorm : batchFrobNorm Y = 5 := by
    refine (sq_eq_sq₀ (batchFrobNorm_nonneg Y) (by norm_num)).mp ?_
    rw [batchFrobNorm_sq, sum_spatialIdx_two_two]
    norm_num [Y, Fin.sum_univ_two]
  have hbasis : ∀ i : SpatialIdx n, A.fullSpatialBasis i 0 =
      if (i 0).1 = 0 ∧ (i 1).1 = 0 then 1 else 0 := by
    intro i
    rw [AccumTT.fullSpatialBasis_apply, AccumTT.spatialPrefixVec_succ, Fin.sum_univ_one,
      AccumTT.spatialPrefixVec_succ, Fin.sum_univ_one, AccumTT.spatialPrefixVec_zero]
    change 1 * u0 (0, i 0) 0 * u0 (0, i 1) 0 = _
    dsimp [u0]
    split_ifs <;> simp_all
  have hlat : ∀ j : Fin 2, A.projectLatent Y 0 j = if j.1 = 0 then 3 else 0 := by
    intro j
    rw [AccumTT.projectLatent_apply, sum_spatialIdx_two_two]
    fin_cases j <;> (simp only [hbasis, Y, cIdx22_zero, cIdx22_one]; norm_num)
  have happrox : ∀ (i : SpatialIdx n) (j : Fin 2),
      A.projectApprox Y i j =
        if (i 0).1 = 0 ∧ (i 1).1 = 0 ∧ j.1 = 0 then 3 else 0 := by
    intro i j
    rw [AccumTT.projectApprox_apply, Fin.sum_univ_one, hbasis, hlat]
    fin_cases j <;> split_ifs <;> simp_all
  have hproj_err : batchFrobNorm (Y - A.projectApprox Y) = 4 := by
    refine (sq_eq_sq₀ (batchFrobNorm_nonneg _) (by norm_num)).mp ?_
    rw [batchFrobNorm_sq, sum_spatialIdx_two_two]
    simp only [Fin.sum_univ_two, Pi.sub_apply, happrox]
    norm_num [Y]
  let epsDes : ℝ := 4 / 5
  have hepsDes : 0 < epsDes := by norm_num [epsDes]
  let tolVec := uniformTolerance Y epsDes
  let M₁ : Matrix (Fin (A.rank (0 : Fin 2).castSucc) × Fin (n 0)) (BatchSuffixIdx n 2 1) ℝ :=
    reshapeStep 0 (by omega) (ttIcePassBase A Y tolVec).projMat
  have hres_eval : ∀ (y : Fin 2) (J : TTSuffixIdx n 1) (col : Fin 2),
      M₁ (0, y) (J, col) =
        if y.1 = 0 ∧ (J 0).1 = 0 ∧ col.1 = 0 then 3
        else if y.1 = 1 ∧ (J 0).1 = 0 ∧ col.1 = 1 then 4
        else 0 := by
    intro y J col
    have hev : M₁ (0, y) (J, col) =
        Y (ttSuffixZeroEquiv n ((ttSuffixStepEquiv n 0 (by omega)).symm (y, J))) col :=
      (reshapeStep_apply 0 (by omega) (ttIcePassBase A Y tolVec).projMat 0 y J col).trans
        (ttIcePassBase_projMat_apply A Y tolVec 0
          ((ttSuffixStepEquiv n 0 (by omega)).symm (y, J)) col)
    rw [hev]
    dsimp only [Y]
    have h0 :
        (ttSuffixZeroEquiv n ((ttSuffixStepEquiv n 0 (by omega)).symm (y, J)) 0).1 = y.1 :=
      (ttSuffixZeroEquiv_val n _ 0).trans
        (ttSuffixStepEquiv_symm_val_zero n 0 (by omega) y J (by omega))
    have h1 :
        (ttSuffixZeroEquiv n ((ttSuffixStepEquiv n 0 (by omega)).symm (y, J)) 1).1 = (J 0).1 :=
      (ttSuffixZeroEquiv_val n _ 1).trans
        (ttSuffixStepEquiv_symm_val_succ n 0 (by omega) y J 0)
    rw [h0, h1]
  have hR1 : ‖orthResidual (A.coreU 0) M₁‖ = 4 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [frobenius_norm_sq_eq_sum_sq, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]
    have hmat : ∀ (x : Fin 2) (J : TTSuffixIdx n 1) (col : Fin 2),
        orthResidual (A.coreU 0) M₁ (0, x) (J, col) =
          if x.1 = 1 ∧ (J 0).1 = 0 ∧ col.1 = 1 then 4 else 0 := by
      intro x J col
      have hstep : ∀ (M : Matrix (Fin 1 × Fin 2) (BatchSuffixIdx n 2 1) ℝ),
          (∀ y : Fin 2, M (0, y) (J, col) =
            if y.1 = 0 ∧ (J 0).1 = 0 ∧ col.1 = 0 then 3
            else if y.1 = 1 ∧ (J 0).1 = 0 ∧ col.1 = 1 then 4
            else 0) →
          orthResidual (A.coreU 0) M (0, x) (J, col) =
            if x.1 = 1 ∧ (J 0).1 = 0 ∧ col.1 = 1 then 4 else 0 := by
        intro M hM
        rw [orthResidual_def, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_assoc,
          Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply, Fintype.sum_prod_type,
          Fin.sum_univ_one, Fin.sum_univ_two, hM 0, hM 1, hM x]
        have hu0_0 : A.coreU 0 (0, 0) 0 = 1 := rfl
        have hu0_1 : A.coreU 0 (0, 1) 0 = 0 := rfl
        rw [Matrix.transpose_apply, Matrix.transpose_apply, hu0_0, hu0_1]
        fin_cases x <;> fin_cases col
        · change (if (0 : ℕ) = 0 ∧ (J 0).1 = 0 ∧ (0 : ℕ) = 0 then (3 : ℝ)
              else if (0 : ℕ) = 1 ∧ (J 0).1 = 0 ∧ (0 : ℕ) = 1 then 4 else 0) -
            1 * (1 * (if (0 : ℕ) = 0 ∧ (J 0).1 = 0 ∧ (0 : ℕ) = 0 then 3
                else if (0 : ℕ) = 1 ∧ (J 0).1 = 0 ∧ (0 : ℕ) = 1 then 4 else 0) +
              0 * (if (1 : ℕ) = 0 ∧ (J 0).1 = 0 ∧ (0 : ℕ) = 0 then 3
                else if (1 : ℕ) = 1 ∧ (J 0).1 = 0 ∧ (0 : ℕ) = 1 then 4 else 0)) =
            if (0 : ℕ) = 1 ∧ (J 0).1 = 0 ∧ (0 : ℕ) = 1 then 4 else 0
          by_cases hJ : (J 0).1 = 0 <;> simp [hJ]
        · change (if (0 : ℕ) = 0 ∧ (J 0).1 = 0 ∧ (1 : ℕ) = 0 then (3 : ℝ)
              else if (0 : ℕ) = 1 ∧ (J 0).1 = 0 ∧ (1 : ℕ) = 1 then 4 else 0) -
            1 * (1 * (if (0 : ℕ) = 0 ∧ (J 0).1 = 0 ∧ (1 : ℕ) = 0 then 3
                else if (0 : ℕ) = 1 ∧ (J 0).1 = 0 ∧ (1 : ℕ) = 1 then 4 else 0) +
              0 * (if (1 : ℕ) = 0 ∧ (J 0).1 = 0 ∧ (1 : ℕ) = 0 then 3
                else if (1 : ℕ) = 1 ∧ (J 0).1 = 0 ∧ (1 : ℕ) = 1 then 4 else 0)) =
            if (0 : ℕ) = 1 ∧ (J 0).1 = 0 ∧ (1 : ℕ) = 1 then 4 else 0
          norm_num
        · change (if (1 : ℕ) = 0 ∧ (J 0).1 = 0 ∧ (0 : ℕ) = 0 then (3 : ℝ)
              else if (1 : ℕ) = 1 ∧ (J 0).1 = 0 ∧ (0 : ℕ) = 1 then 4 else 0) -
            0 * (1 * (if (0 : ℕ) = 0 ∧ (J 0).1 = 0 ∧ (0 : ℕ) = 0 then 3
                else if (0 : ℕ) = 1 ∧ (J 0).1 = 0 ∧ (0 : ℕ) = 1 then 4 else 0) +
              0 * (if (1 : ℕ) = 0 ∧ (J 0).1 = 0 ∧ (0 : ℕ) = 0 then 3
                else if (1 : ℕ) = 1 ∧ (J 0).1 = 0 ∧ (0 : ℕ) = 1 then 4 else 0)) =
            if (1 : ℕ) = 1 ∧ (J 0).1 = 0 ∧ (0 : ℕ) = 1 then 4 else 0
          norm_num
        · change (if (1 : ℕ) = 0 ∧ (J 0).1 = 0 ∧ (1 : ℕ) = 0 then (3 : ℝ)
              else if (1 : ℕ) = 1 ∧ (J 0).1 = 0 ∧ (1 : ℕ) = 1 then 4 else 0) -
            0 * (1 * (if (0 : ℕ) = 0 ∧ (J 0).1 = 0 ∧ (1 : ℕ) = 0 then 3
                else if (0 : ℕ) = 1 ∧ (J 0).1 = 0 ∧ (1 : ℕ) = 1 then 4 else 0) +
              0 * (if (1 : ℕ) = 0 ∧ (J 0).1 = 0 ∧ (1 : ℕ) = 0 then 3
                else if (1 : ℕ) = 1 ∧ (J 0).1 = 0 ∧ (1 : ℕ) = 1 then 4 else 0)) =
            if (1 : ℕ) = 1 ∧ (J 0).1 = 0 ∧ (1 : ℕ) = 1 then 4 else 0
          by_cases hJ : (J 0).1 = 0 <;> simp [hJ]
      exact hstep M₁ (fun y ↦ hres_eval y J col)
    have hterm : ∀ x : Fin 2,
        ∑ p : BatchSuffixIdx n 2 1,
          (orthResidual (A.coreU 0) M₁ (0, x) p) ^ 2 =
          if x.1 = 1 then 16 else 0 := by
      intro x
      rw [Fintype.sum_prod_type]
      simp_rw [Fin.sum_univ_two, hmat]
      rw [sum_ttSuffixIdx_two_one]
      fin_cases x <;> norm_num
    rw [hterm 0, hterm 1]
    norm_num
  have hlt_R1 :
      tolVec 0 <
        ‖orthResidual (A.coreU 0)
          (reshapeStep 0 (by omega) (ttIcePassBase A Y tolVec).projMat)‖ := by
    rw [hR1]
    dsimp [tolVec]
    rw [uniformTolerance_apply, hYnorm]
    norm_num [epsDes]
    have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt2_pos : 0 < Real.sqrt 2 := by linarith
    rw [div_lt_iff₀ hsqrt2_pos]
    linarith
  have hrank_lt :
      A.rank 1 < (ttIceUpdate A Y tolVec (uniformTolerance_nonneg Y hepsDes.le)).rank 1 := by
    have h1_eq : (1 : Fin 3) = (Fin.last 1).castSucc := Fin.ext rfl
    have hstep0 : ∀ (st : TtIceSweep A Y tolVec 0 (by omega)),
        st = ttIcePassBase A Y tolVec →
        0 < (residualSVD
          (orthResidual (padCoreRows (rAdd := st.addRank (Fin.last 0)) (A.coreU ⟨0, by omega⟩))
            (reshapeStep 0 (by omega) st.projMat))
          (uniformTolerance_nonneg Y hepsDes.le ⟨0, by omega⟩)).rank := by
      rintro _ rfl
      refine ResidualSVD.rank_pos_of_lt_norm _ ?_
      have hpad0 :
          padCoreRows (rAdd := (ttIcePassBase A Y tolVec).addRank (Fin.last 0))
            (A.coreU ⟨0, by omega⟩) = A.coreU 0 := by
        ext ⟨γ, x⟩ β
        exact padCoreRows_apply_lt (A.coreU 0) γ.isLt x β
      rw [hpad0]
      exact hlt_R1
    have hadd_pos :
        0 < (ttIcePass A Y tolVec (uniformTolerance_nonneg Y hepsDes.le) 2 le_rfl).addRank 1 := by
      rw [h1_eq, ttIcePass_succ, ttIcePassStep_addRank_castSucc, ttIcePass_succ,
        ttIcePassStep_addRank_last]
      exact hstep0 _ (ttIcePass_zero _ _ _ _ _)
    change A.rank 1 <
      A.rank 1 + (ttIcePass A Y tolVec (uniformTolerance_nonneg Y hepsDes.le) 2 le_rfl).addRank 1
    omega
  refine ⟨n, A, Y, epsDes, hepsDes, rfl, rfl, hY, ?_, hlt_R1, hrank_lt⟩
  rw [batchRelError_def, hproj_err, hYnorm]

end ErrataCounterexamples

end Papers.arxiv_2211_12487
