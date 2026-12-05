module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gernot Michael Engel, Sergei Sergeev,
   "Bounding the row sum arithmetic mean by Perron roots of row-permuted matrices",
   arXiv:2209.01991 (v1), https://arxiv.org/abs/2209.01991, DOI:
   https://doi.org/10.1016/j.laa.2023.05.014. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2209_01991.RowSumMean

/-!
# Equality Rigidity for Arithmetic Mean Bounds on Strictly Positive Matrices

Complete characterization of when the arithmetic mean of the row sums of a strictly positive matrix
`A` equals the maximum or minimum Perron root over its row-permuted set
`Papers.arxiv_2209_01991.rowPermutedSet`, together with concrete `Fin 2` witnesses separating the
two rigidity branches and strict inequalities.

## Main declarations

* `Papers.arxiv_2209_01991.mean_eq_sSup_rowPermutedSet_iff`,
  `Papers.arxiv_2209_01991.mean_eq_sInf_rowPermutedSet_iff`,
  `Papers.arxiv_2209_01991.mean_eq_sSup_rowPermutedSet_tfae`,
  `Papers.arxiv_2209_01991.mean_eq_sSup_rowPermutedSet_iff_eq_sInf`.
* Concrete `Fin 2` witnesses:
  `Papers.arxiv_2209_01991.sInf_lt_mean_and_mean_lt_sSup_fin_two`,
  `Papers.arxiv_2209_01991.isPerronEigenvector_ones_and_not_exists_diagonal_fin_two`,
  `Papers.arxiv_2209_01991.exists_diagonal_and_not_isPerronEigenvector_ones_fin_two`.

## Source correspondence

Corresponds to `arXiv:2209.01991v1` (`main.tex`), Section 3 (lines 770–814):
* Theorem 3.2 (lines 771–779):
  `Papers.arxiv_2209_01991.mean_eq_sSup_rowPermutedSet_iff`,
  `Papers.arxiv_2209_01991.mean_eq_sInf_rowPermutedSet_iff`,
  `Papers.arxiv_2209_01991.mean_eq_sSup_rowPermutedSet_tfae`,
  `Papers.arxiv_2209_01991.mean_eq_sSup_rowPermutedSet_iff_eq_sInf`.
-/

public section

namespace Papers.arxiv_2209_01991

open Matrix
open scoped Matrix

/-! ### 1. Equality rigidity for strictly positive matrices -/

section EqualityRigidity

private theorem isIrreducible_of_pos {ι : Type*} [Finite ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 < A i j) : A.IsIrreducible := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  exact (isIrreducible_iff_forall_hasAccess fun i j ↦ (hA i j).le).mpr
    fun i j ↦ hasAccess_of_pos (hA i j)

section Decidable
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private theorem flat_or_diagonal_of_mem_rowPermutedSet_chebyshev {A C : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 < A i j) (hCmem : C ∈ rowPermutedSet A) {y : ι → ℝ}
    (hrow_eq : ∀ i, (∑ j, C i j) / (Fintype.card ι : ℝ) = perronRoot C * y i)
    (halt : (∀ i, y i = 1 / (Fintype.card ι : ℝ)) ∨ (∀ i, ∃ c : ℝ, ∀ j, c = C i j)) :
    IsPerronEigenvector A (fun _ ↦ 1) ∨
      ∃ d : ι → ℝ, (∀ i, 0 ≤ d i) ∧ IsUnit (Matrix.diagonal d) ∧
        ∀ i j, (Matrix.diagonal d * A) i j = 1 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rcases halt with hy_unif | hC_const
  · refine Or.inl ?_
    have hAirr : A.IsIrreducible := isIrreducible_of_pos hA
    have hones_nn : (0 : ι → ℝ) ≤ fun _ ↦ 1 := fun _ ↦ zero_le_one
    have hones_ne : (fun _ : ι ↦ (1 : ℝ)) ≠ 0 := fun h ↦
      one_ne_zero (congrFun h (Classical.arbitrary ι))
    have hA_ones : A *ᵥ (fun _ ↦ 1) = perronRoot C • (fun _ ↦ 1) := by
      ext i
      have hi := hrow_eq i
      rw [sum_row_eq_of_mem_rowPermutedSet hCmem i, hy_unif i, mul_one_div,
        div_left_inj₀ hn] at hi
      simpa [mulVec, dotProduct] using hi
    exact (isPerronEigenvector_of_isIrreducible_mulVec_eq_smul
      hAirr hones_nn hones_ne hA_ones).2
  · refine Or.inr ?_
    have hAC : A ∈ rowPermutedSet C := symm_mem_rowPermutedSet hCmem
    have hA_row (i j : ι) : A i j = A i i := by
      obtain ⟨φ, hφ⟩ := mem_rowPermutedSet_iff.mp hAC i
      obtain ⟨c, hc⟩ := hC_const i
      rw [hφ j, hφ i, ← hc (φ j), ← hc (φ i)]
    let d : ι → ℝ := fun i ↦ (A i i)⁻¹
    have hd_nn (i : ι) : 0 ≤ d i := inv_nonneg.mpr (hA i i).le
    have hmul_lr : (fun i ↦ d i * A i i) = fun _ ↦ 1 :=
      funext fun i ↦ inv_mul_cancel₀ (hA i i).ne'
    have hmul_rl : (fun i ↦ A i i * d i) = fun _ ↦ 1 :=
      funext fun i ↦ mul_inv_cancel₀ (hA i i).ne'
    have hd_unit : IsUnit (Matrix.diagonal d) :=
      ⟨⟨Matrix.diagonal d, Matrix.diagonal (fun i ↦ A i i),
        by rw [Matrix.diagonal_mul_diagonal, hmul_lr, Matrix.diagonal_one],
        by rw [Matrix.diagonal_mul_diagonal, hmul_rl, Matrix.diagonal_one]⟩, rfl⟩
    refine ⟨d, hd_nn, hd_unit, fun i j ↦ ?_⟩
    rw [Matrix.diagonal_mul, hA_row i j]
    exact inv_mul_cancel₀ (hA i i).ne'

private theorem mean_eq_sSup_and_sInf_of_flat_or_diagonal {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 < A i j)
    (h : IsPerronEigenvector A (fun _ ↦ 1) ∨
      ∃ d : ι → ℝ, (∀ i, 0 ≤ d i) ∧ IsUnit (Matrix.diagonal d) ∧
        ∀ i j, (Matrix.diagonal d * A) i j = 1) :
    (1 / (Fintype.card ι : ℝ)) * ∑ i, ∑ j, A i j = sSup (perronRoot '' rowPermutedSet A) ∧
      (1 / (Fintype.card ι : ℝ)) * ∑ i, ∑ j, A i j = sInf (perronRoot '' rowPermutedSet A) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rcases h with hones | ⟨d, _, _, hdA⟩
  · have hrowA (i : ι) : ∑ j, A i j = perronRoot A := by
      simpa [mulVec, dotProduct] using congrFun hones.mulVec_eq i
    have hmean : (1 / (Fintype.card ι : ℝ)) * ∑ i, ∑ j, A i j = perronRoot A := by
      simp_rw [hrowA]
      simp [hn]
    have hall (B : Matrix ι ι ℝ) (hB : B ∈ rowPermutedSet A) : perronRoot B = perronRoot A := by
      have hBirr : B.IsIrreducible := isIrreducible_of_pos (pos_of_mem_rowPermutedSet hA hB)
      have hones_nn : (0 : ι → ℝ) ≤ fun _ ↦ 1 := fun _ ↦ zero_le_one
      have hones_ne : (fun _ : ι ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦
        one_ne_zero (congrFun h0 (Classical.arbitrary ι))
      have hB_ones : B *ᵥ (fun _ ↦ 1) = perronRoot A • (fun _ ↦ 1) := by
        ext i
        simp only [mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul]
        rw [sum_row_eq_of_mem_rowPermutedSet hB i, hrowA i]
      exact (isPerronEigenvector_of_isIrreducible_mulVec_eq_smul
        hBirr hones_nn hones_ne hB_ones).1.symm
    have hsSup : perronRoot A = sSup (perronRoot '' rowPermutedSet A) :=
      (perronRoot_eq_sSup_rowPermutedSet_iff (self_mem_rowPermutedSet A)).mpr
        fun C hC ↦ (hall C hC).le
    have hsInf : perronRoot A = sInf (perronRoot '' rowPermutedSet A) :=
      (perronRoot_eq_sInf_rowPermutedSet_iff (self_mem_rowPermutedSet A)).mpr
        fun C hC ↦ (hall C hC).ge
    exact ⟨hmean.trans hsSup, hmean.trans hsInf⟩
  · have hA_row (i j k : ι) : A i j = A i k := by
      have hj : d i * A i j = 1 := by simpa only [Matrix.diagonal_mul] using hdA i j
      have hk : d i * A i k = 1 := by simpa only [Matrix.diagonal_mul] using hdA i k
      have hdi : d i ≠ 0 := left_ne_zero_of_mul_eq_one hj
      exact mul_left_cancel₀ hdi (hj.trans hk.symm)
    have hall_eq (B : Matrix ι ι ℝ) (hB : B ∈ rowPermutedSet A) : B = A := by
      ext i j
      obtain ⟨φ, hφ⟩ := mem_rowPermutedSet_iff.mp hB i
      rw [hφ j, hA_row i (φ j) j]
    have hsSup : perronRoot A = sSup (perronRoot '' rowPermutedSet A) :=
      (perronRoot_eq_sSup_rowPermutedSet_iff (self_mem_rowPermutedSet A)).mpr
        fun C hC ↦ (hall_eq C hC) ▸ le_rfl
    have hsInf : perronRoot A = sInf (perronRoot '' rowPermutedSet A) :=
      (perronRoot_eq_sInf_rowPermutedSet_iff (self_mem_rowPermutedSet A)).mpr
        fun C hC ↦ (hall_eq C hC) ▸ le_rfl
    obtain ⟨hmin_le, hle_max⟩ :=
      sInf_perronRoot_rowPermutedSet_le_mean_and_le_sSup fun i j ↦ (hA i j).le
    have hmean : (1 / (Fintype.card ι : ℝ)) * ∑ i, ∑ j, A i j = perronRoot A :=
      le_antisymm (hle_max.trans_eq hsSup.symm) (hsInf.trans_le hmin_le)
    exact ⟨hmean.trans hsSup, hmean.trans hsInf⟩

/-- For a strictly positive square matrix `A` on a nonempty finite index type, the arithmetic mean
`(1 / card ι) * ∑ i, ∑ j, A i j` equals `sSup (perronRoot '' rowPermutedSet A)` if and only if
either `fun _ ↦ 1` is a Perron eigenvector of `A` or `Matrix.diagonal d * A` is the all-ones matrix
for some nonnegative invertible diagonal matrix `Matrix.diagonal d`. -/
theorem mean_eq_sSup_rowPermutedSet_iff {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 < A i j) :
    (1 / (Fintype.card ι : ℝ)) * ∑ i, ∑ j, A i j = sSup (perronRoot '' rowPermutedSet A) ↔
      IsPerronEigenvector A (fun _ ↦ 1) ∨
        ∃ d : ι → ℝ, (∀ i, 0 ≤ d i) ∧ IsUnit (Matrix.diagonal d) ∧
          ∀ i j, (Matrix.diagonal d * A) i j = 1 := by
  refine ⟨fun hmax_eq ↦ ?_, fun h2 ↦ (mean_eq_sSup_and_sInf_of_flat_or_diagonal hA h2).1⟩
  obtain ⟨C, hCmem, hCmax⟩ := exists_mem_rowPermutedSet_perronRoot_eq_sSup A
  have hCpos : ∀ i j, 0 < C i j := pos_of_mem_rowPermutedSet hA hCmem
  have hCirr : C.IsIrreducible := isIrreducible_of_pos hCpos
  obtain ⟨y, hy, hy1⟩ := exists_isPerronEigenvector_sum_eq_one fun i j ↦ (hCpos i j).le
  have hCmax' : perronRoot C = sSup (perronRoot '' rowPermutedSet C) := by
    rwa [rowPermutedSet_eq_of_mem hCmem]
  have hmono : ∀ i j k, y k < y j → C i k ≤ C i j :=
    fun _ _ _ hlt ↦ le_of_isIrreducible_perronRoot_eq_sSup_rowPermutedSet hCirr hCmax' hy hlt
  have hcheb := fun i ↦ hy.rowSum_div_card_le hy1 hmono i
  have hsum_zero :
      ∑ i : ι, ((∑ j, C i j * y j) - (∑ j, C i j) / (Fintype.card ι : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ i : ι, ∑ j, C i j * y j = perronRoot C := by
      simp_rw [(hcheb _).2, ← Finset.mul_sum, hy1, mul_one]
    have h2 : ∑ i : ι, (∑ j, C i j) / (Fintype.card ι : ℝ) = perronRoot C := by
      simp_rw [sum_row_eq_of_mem_rowPermutedSet hCmem]
      rw [← Finset.sum_div, ← one_div_mul_eq_div, hmax_eq, hCmax]
    linarith
  have heq_all (i : ι) :
      (∑ j, C i j) / (Fintype.card ι : ℝ) = ∑ j, C i j * y j ∧
        ∑ j, C i j * y j = perronRoot C * y i := by
    have h0 : (∑ j, C i j * y j) - (∑ j, C i j) / (Fintype.card ι : ℝ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sub_nonneg.mpr (hcheb k).1).mp
        hsum_zero i (Finset.mem_univ i)
    exact ⟨by linarith, (hcheb i).2⟩
  exact flat_or_diagonal_of_mem_rowPermutedSet_chebyshev hA hCmem
    (fun i ↦ (heq_all i).1.trans (heq_all i).2)
    ((hy.forall_rowSum_div_card_eq_iff hy1 (Or.inl hmono)).mp heq_all)

/-- For a strictly positive square matrix `A` on a nonempty finite index type, the arithmetic mean
`(1 / card ι) * ∑ i, ∑ j, A i j` equals `sInf (perronRoot '' rowPermutedSet A)` if and only if
either `fun _ ↦ 1` is a Perron eigenvector of `A` or `Matrix.diagonal d * A` is the all-ones matrix
for some nonnegative invertible diagonal matrix `Matrix.diagonal d`. -/
theorem mean_eq_sInf_rowPermutedSet_iff {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 < A i j) :
    (1 / (Fintype.card ι : ℝ)) * ∑ i, ∑ j, A i j = sInf (perronRoot '' rowPermutedSet A) ↔
      IsPerronEigenvector A (fun _ ↦ 1) ∨
        ∃ d : ι → ℝ, (∀ i, 0 ≤ d i) ∧ IsUnit (Matrix.diagonal d) ∧
          ∀ i j, (Matrix.diagonal d * A) i j = 1 := by
  refine ⟨fun hmin_eq ↦ ?_, fun h2 ↦ (mean_eq_sSup_and_sInf_of_flat_or_diagonal hA h2).2⟩
  obtain ⟨C, hCmem, hCmin⟩ := exists_mem_rowPermutedSet_perronRoot_eq_sInf A
  have hCpos : ∀ i j, 0 < C i j := pos_of_mem_rowPermutedSet hA hCmem
  have hCirr : C.IsIrreducible := isIrreducible_of_pos hCpos
  obtain ⟨y, hy, hy1⟩ := exists_isPerronEigenvector_sum_eq_one fun i j ↦ (hCpos i j).le
  have hCmin' : perronRoot C = sInf (perronRoot '' rowPermutedSet C) := by
    rwa [rowPermutedSet_eq_of_mem hCmem]
  have hanti : ∀ i j k, y k < y j → C i j ≤ C i k :=
    fun _ _ _ hlt ↦ ge_of_isIrreducible_perronRoot_eq_sInf_rowPermutedSet hCirr hCmin' hy hlt
  have hcheb := fun i ↦ hy.le_rowSum_div_card hy1 hanti i
  have hsum_zero :
      ∑ i : ι, ((∑ j, C i j) / (Fintype.card ι : ℝ) - ∑ j, C i j * y j) = 0 := by
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ i : ι, ∑ j, C i j * y j = perronRoot C := by
      simp_rw [(hcheb _).2, ← Finset.mul_sum, hy1, mul_one]
    have h2 : ∑ i : ι, (∑ j, C i j) / (Fintype.card ι : ℝ) = perronRoot C := by
      simp_rw [sum_row_eq_of_mem_rowPermutedSet hCmem]
      rw [← Finset.sum_div, ← one_div_mul_eq_div, hmin_eq, hCmin]
    linarith
  have heq_all (i : ι) :
      (∑ j, C i j) / (Fintype.card ι : ℝ) = ∑ j, C i j * y j ∧
        ∑ j, C i j * y j = perronRoot C * y i := by
    have h0 : (∑ j, C i j) / (Fintype.card ι : ℝ) - ∑ j, C i j * y j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sub_nonneg.mpr (hcheb k).1).mp
        hsum_zero i (Finset.mem_univ i)
    exact ⟨by linarith, (hcheb i).2⟩
  exact flat_or_diagonal_of_mem_rowPermutedSet_chebyshev hA hCmem
    (fun i ↦ (heq_all i).1.trans (heq_all i).2)
    ((hy.forall_rowSum_div_card_eq_iff hy1 (Or.inr hanti)).mp heq_all)

/-- For a strictly positive square matrix `A` on a nonempty finite index type, the following are
equivalent:
1. `(1 / card ι) * ∑ i, ∑ j, A i j = sSup (perronRoot '' rowPermutedSet A)`;
2. either the all-ones vector `fun _ ↦ 1` is a Perron eigenvector of `A`, or there exists a
   nonnegative invertible diagonal matrix `Matrix.diagonal d` such that `Matrix.diagonal d * A` is
   the all-ones matrix;
3. `(1 / card ι) * ∑ i, ∑ j, A i j = sInf (perronRoot '' rowPermutedSet A)`. -/
theorem mean_eq_sSup_rowPermutedSet_tfae {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 < A i j) :
    List.TFAE
      [(1 / (Fintype.card ι : ℝ)) * ∑ i, ∑ j, A i j = sSup (perronRoot '' rowPermutedSet A),
       IsPerronEigenvector A (fun _ ↦ 1) ∨
         ∃ d : ι → ℝ, (∀ i, 0 ≤ d i) ∧ IsUnit (Matrix.diagonal d) ∧
           ∀ i j, (Matrix.diagonal d * A) i j = 1,
       (1 / (Fintype.card ι : ℝ)) * ∑ i, ∑ j, A i j = sInf (perronRoot '' rowPermutedSet A)] := by
  refine List.tfae_of_forall
    (b := IsPerronEigenvector A (fun _ ↦ 1) ∨
      ∃ d : ι → ℝ, (∀ i, 0 ≤ d i) ∧ IsUnit (Matrix.diagonal d) ∧
        ∀ i j, (Matrix.diagonal d * A) i j = 1) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl)
  · exact mean_eq_sSup_rowPermutedSet_iff hA
  · exact Iff.rfl
  · exact mean_eq_sInf_rowPermutedSet_iff hA

end Decidable

/-- For a strictly positive square matrix `A` on a nonempty finite index type, equality of the
arithmetic mean `(1 / card ι) * ∑ i, ∑ j, A i j` with the maximum Perron root over
`rowPermutedSet A` is equivalent to its equality with the minimum Perron root over
`rowPermutedSet A`. -/
theorem mean_eq_sSup_rowPermutedSet_iff_eq_sInf {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 < A i j) :
    (1 / (Fintype.card ι : ℝ)) * ∑ i, ∑ j, A i j = sSup (perronRoot '' rowPermutedSet A) ↔
      (1 / (Fintype.card ι : ℝ)) * ∑ i, ∑ j, A i j = sInf (perronRoot '' rowPermutedSet A) := by
  classical
  exact (mean_eq_sSup_rowPermutedSet_iff hA).trans (mean_eq_sInf_rowPermutedSet_iff hA).symm

end EqualityRigidity

/-! ### 2. Concrete `Fin 2` strict-inequality and rigidity-branch witnesses -/

section Witnesses

/-- Strictly positive `2 × 2` benchmark witness `[[1, 2], [1, 3]]` for which both inequalities in
the arithmetic-mean Perron-root sandwich are strict. -/
theorem sInf_lt_mean_and_mean_lt_sSup_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 2], ![1, 3]]
    (∀ i j, 0 < A i j) ∧
      sInf (perronRoot '' rowPermutedSet A) <
          (1 / (Fintype.card (Fin 2) : ℝ)) * ∑ i, ∑ j, A i j ∧
        (1 / (Fintype.card (Fin 2) : ℝ)) * ∑ i, ∑ j, A i j <
          sSup (perronRoot '' rowPermutedSet A) := by
  intro A
  have hApos : ∀ i j, 0 < A i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  have hmean : (1 / (Fintype.card (Fin 2) : ℝ)) * ∑ i, ∑ j, A i j = 7 / 2 := by
    norm_num [A, Fin.sum_univ_two]
  refine ⟨hApos, ?_, ?_⟩
  · let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![3, 1]]
    have hBmem : B ∈ rowPermutedSet A := by
      rw [mem_rowPermutedSet_iff]
      intro i
      refine ⟨Equiv.swap 0 1, fun j ↦ ?_⟩
      fin_cases i <;> fin_cases j <;> norm_num [A, B]
    have hBpos : ∀ i j, 0 < B i j := pos_of_mem_rowPermutedSet hApos hBmem
    have hBirr : B.IsIrreducible := isIrreducible_of_pos hBpos
    let w : Fin 2 → ℝ := ![4, 5]
    have hw_nn : 0 ≤ w := by intro i; fin_cases i <;> norm_num [w]
    have hw_ne : w ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [w] at this
    have hBw_le : B *ᵥ w ≤ (7 / 2 : ℝ) • w := by
      intro i; fin_cases i <;> norm_num [B, w, mulVec, dotProduct, Fin.sum_univ_two]
    have hBw_lt : ∃ i, ∑ j, B i j * w j < (7 / 2 : ℝ) * w i :=
      ⟨0, by norm_num [B, w, Fin.sum_univ_two]⟩
    have hlt : perronRoot B < 7 / 2 :=
      perronRoot_lt_of_isIrreducible_of_mulVec_le_smul_of_exists_lt hBirr
        hw_nn hw_ne hBw_le hBw_lt
    rw [hmean]
    exact (sInf_rowPermutedSet_le_perronRoot hBmem).trans_lt hlt
  · have hAirr : A.IsIrreducible := isIrreducible_of_pos hApos
    let v : Fin 2 → ℝ := ![3, 4]
    have hv_nn : 0 ≤ v := by intro i; fin_cases i <;> norm_num [v]
    have hv_ne : v ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [v] at this
    have hAv_ge : (7 / 2 : ℝ) • v ≤ A *ᵥ v := by
      intro i; fin_cases i <;> norm_num [A, v, mulVec, dotProduct, Fin.sum_univ_two]
    have hAv_gt : ∃ i, (7 / 2 : ℝ) * v i < ∑ j, A i j * v j :=
      ⟨0, by norm_num [A, v, Fin.sum_univ_two]⟩
    have hgt : (7 / 2 : ℝ) < perronRoot A :=
      lt_perronRoot_of_isIrreducible_of_smul_le_mulVec_of_exists_lt hAirr
        hv_nn hv_ne hAv_ge hAv_gt
    rw [hmean]
    exact hgt.trans_le (perronRoot_le_sSup_rowPermutedSet (self_mem_rowPermutedSet A))

/-- Strictly positive `2 × 2` witness `[[1, 2], [2, 1]]` satisfying the constant-row-sum branch of
equality rigidity (`IsPerronEigenvector A (fun _ ↦ 1)`) while refuting the diagonal-scaling-to-ones
branch. -/
theorem isPerronEigenvector_ones_and_not_exists_diagonal_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 2], ![2, 1]]
    (∀ i j, 0 < A i j) ∧
      IsPerronEigenvector A (fun _ ↦ 1) ∧
      (¬ ∃ d : Fin 2 → ℝ, (∀ i, 0 ≤ d i) ∧ IsUnit (Matrix.diagonal d) ∧
        ∀ i j, (Matrix.diagonal d * A) i j = 1) ∧
      (1 / (Fintype.card (Fin 2) : ℝ)) * ∑ i, ∑ j, A i j =
        sSup (perronRoot '' rowPermutedSet A) := by
  intro A
  have hApos : ∀ i j, 0 < A i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  have hAirr : A.IsIrreducible := isIrreducible_of_pos hApos
  have hones : IsPerronEigenvector A (fun _ ↦ 1) := by
    refine (isPerronEigenvector_of_isIrreducible_mulVec_eq_smul hAirr (r := 3)
      (fun _ ↦ zero_le_one)
      (fun h ↦ one_ne_zero (congrFun h 0)) ?_).2
    ext i
    fin_cases i <;> norm_num [A, mulVec, dotProduct, Fin.sum_univ_two]
  have hno_diag : ¬ ∃ d : Fin 2 → ℝ, (∀ i, 0 ≤ d i) ∧ IsUnit (Matrix.diagonal d) ∧
      ∀ i j, (Matrix.diagonal d * A) i j = 1 := by
    rintro ⟨d, _, _, hdA⟩
    have h00 : d 0 * 1 = 1 := by simpa [A, Matrix.diagonal_mul] using hdA 0 0
    have h01 : d 0 * 2 = 1 := by simpa [A, Matrix.diagonal_mul] using hdA 0 1
    linarith
  exact ⟨hApos, hones, hno_diag, (mean_eq_sSup_rowPermutedSet_iff hApos).mpr (Or.inl hones)⟩

/-- Strictly positive `2 × 2` witness `[[1, 1], [2, 2]]` satisfying the diagonal-scaling-to-ones
branch of equality rigidity while refuting `IsPerronEigenvector A (fun _ ↦ 1)`. -/
theorem exists_diagonal_and_not_isPerronEigenvector_ones_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![2, 2]]
    (∀ i j, 0 < A i j) ∧
      (∃ d : Fin 2 → ℝ, (∀ i, 0 ≤ d i) ∧ IsUnit (Matrix.diagonal d) ∧
        ∀ i j, (Matrix.diagonal d * A) i j = 1) ∧
      ¬ IsPerronEigenvector A (fun _ ↦ 1) ∧
      (1 / (Fintype.card (Fin 2) : ℝ)) * ∑ i, ∑ j, A i j =
        sSup (perronRoot '' rowPermutedSet A) := by
  intro A
  have hApos : ∀ i j, 0 < A i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  have hdiag : ∃ d : Fin 2 → ℝ, (∀ i, 0 ≤ d i) ∧ IsUnit (Matrix.diagonal d) ∧
      ∀ i j, (Matrix.diagonal d * A) i j = 1 := by
    let d : Fin 2 → ℝ := ![1, 1 / 2]
    have hd_nn : ∀ i, 0 ≤ d i := by intro i; fin_cases i <;> norm_num [d]
    have hmul_lr : (fun i ↦ d i * (![(1 : ℝ), 2] i)) = fun _ ↦ 1 := by
      ext i; fin_cases i <;> norm_num [d]
    have hmul_rl : (fun i ↦ (![(1 : ℝ), 2] i) * d i) = fun _ ↦ 1 := by
      ext i; fin_cases i <;> norm_num [d]
    have hd_unit : IsUnit (Matrix.diagonal d) :=
      ⟨⟨Matrix.diagonal d, Matrix.diagonal ![1, 2],
        by rw [Matrix.diagonal_mul_diagonal, hmul_lr, Matrix.diagonal_one],
        by rw [Matrix.diagonal_mul_diagonal, hmul_rl, Matrix.diagonal_one]⟩, rfl⟩
    refine ⟨d, hd_nn, hd_unit, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> norm_num [A, d, Matrix.diagonal_mul]
  have hno_ones : ¬ IsPerronEigenvector A (fun _ ↦ 1) := by
    intro hones
    have h0 : (2 : ℝ) = perronRoot A := by
      have h := congrFun hones.mulVec_eq 0
      simp only [A, mulVec, dotProduct, Fin.sum_univ_two, of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] at h
      linarith
    have h1 : (4 : ℝ) = perronRoot A := by
      have h := congrFun hones.mulVec_eq 1
      simp only [A, mulVec, dotProduct, Fin.sum_univ_two, of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] at h
      linarith
    linarith
  exact ⟨hApos, hdiag, hno_ones, (mean_eq_sSup_rowPermutedSet_iff hApos).mpr (Or.inr hdiag)⟩

end Witnesses

end Papers.arxiv_2209_01991
