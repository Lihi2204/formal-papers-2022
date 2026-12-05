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

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2209_01991.RowPermuted

import Mathlib.Algebra.Order.Rearrangement

/-!
# Extremal Perron-Root Criteria, Permutation Invariance, and Row-Sorting Operators

Sufficient row-ordering conditions for an entrywise nonnegative real matrix to attain the maximum or
minimum Perron root over its row-permuted set `Papers.arxiv_2209_01991.rowPermutedSet`, necessary
and sufficient characterizations for irreducible matrices, invariance of the Perron root and of the
extremal Perron roots over `Papers.arxiv_2209_01991.rowPermutedSet` under permutation-matrix
multiplication, the full indecomposability predicate
`Papers.arxiv_2209_01991.IsFullyIndecomposable`, and the ascending and descending row-sorting
operators `Papers.arxiv_2209_01991.rowSortAsc` and `Papers.arxiv_2209_01991.rowSortDesc`.

## Main declarations

* `Papers.arxiv_2209_01991.IsPerronEigenvector.perronRoot_eq_sSup_rowPermutedSet_of_lt_imp_le`,
  `Papers.arxiv_2209_01991.IsPerronEigenvector.perronRoot_eq_sInf_rowPermutedSet_of_lt_imp_ge`.
* `Papers.arxiv_2209_01991.perronRoot_eq_sSup_rowPermutedSet_iff_lt_imp_le`,
  `Papers.arxiv_2209_01991.perronRoot_eq_sInf_rowPermutedSet_iff_lt_imp_ge`,
  `Papers.arxiv_2209_01991.exists_reducible_perronRoot_eq_sSup_and_not_lt_imp_le_fin_two`,
  `Papers.arxiv_2209_01991.isIrreducible_perronRoot_eq_sSup_and_sInf_lt_fin_two`.
* `Papers.arxiv_2209_01991.isPermutationMatrix_one`,
  `Papers.arxiv_2209_01991.isPermutationMatrix_mul`,
  `Papers.arxiv_2209_01991.isPermutationMatrix_transpose`,
  `Papers.arxiv_2209_01991.isPermutationMatrix_nonneg`,
  `Papers.arxiv_2209_01991.isPermutationMatrix_transpose_mul_self`,
  `Papers.arxiv_2209_01991.isPermutationMatrix_mul_transpose_self`,
  `Papers.arxiv_2209_01991.isPermutationMatrix_mulVec_ne_zero`,
  `Papers.arxiv_2209_01991.perronRoot_mul_eq_of_isPermutationMatrix`,
  `Papers.arxiv_2209_01991.image_perronRoot_rowPermutedSet_mul_eq`,
  `Papers.arxiv_2209_01991.sSup_perronRoot_rowPermutedSet_mul_eq`,
  `Papers.arxiv_2209_01991.sInf_perronRoot_rowPermutedSet_mul_eq`,
  `Papers.arxiv_2209_01991.sSup_and_sInf_perronRoot_rowPermutedSet_mul_eq`.
* `Papers.arxiv_2209_01991.IsFullyIndecomposable`,
  `Papers.arxiv_2209_01991.isFullyIndecomposable_iff`,
  `Papers.arxiv_2209_01991.IsFullyIndecomposable.isIrreducible`,
  `Papers.arxiv_2209_01991.IsFullyIndecomposable.nonneg`,
  `Papers.arxiv_2209_01991.IsFullyIndecomposable.mul_left`,
  `Papers.arxiv_2209_01991.IsFullyIndecomposable.mul_right`,
  `Papers.arxiv_2209_01991.IsFullyIndecomposable.transpose`,
  `Papers.arxiv_2209_01991.isFullyIndecomposable_of_pos`,
  `Papers.arxiv_2209_01991.exists_isIrreducible_and_not_isFullyIndecomposable_fin_two`.
* `Papers.arxiv_2209_01991.rowSortAsc`, `Papers.arxiv_2209_01991.rowSortDesc`,
  `Papers.arxiv_2209_01991.rowSortAsc_mem_rowPermutedSet`,
  `Papers.arxiv_2209_01991.rowSortDesc_mem_rowPermutedSet`,
  `Papers.arxiv_2209_01991.rowPermutedSet_rowSortAsc`,
  `Papers.arxiv_2209_01991.rowPermutedSet_rowSortDesc`,
  `Papers.arxiv_2209_01991.monotone_rowSortAsc`,
  `Papers.arxiv_2209_01991.antitone_rowSortDesc`,
  `Papers.arxiv_2209_01991.nonneg_rowSortAsc`,
  `Papers.arxiv_2209_01991.nonneg_rowSortDesc`,
  `Papers.arxiv_2209_01991.pos_rowSortAsc`, `Papers.arxiv_2209_01991.pos_rowSortDesc`,
  `Papers.arxiv_2209_01991.rowSortAsc_eq_of_mem_rowPermutedSet`,
  `Papers.arxiv_2209_01991.rowSortDesc_eq_of_mem_rowPermutedSet`.

## Source correspondence

Corresponds to `arXiv:2209.01991v1` (`main.tex`), Section 3
(`\label{s:main}`, lines 874–913) and Section 4 (lines 947–1045):
* Theorem 3.3 (`\label{sufficient}`, lines 875–886, eqs. `\label{sufmax}` and `\label{sufmin}`):
  `Papers.arxiv_2209_01991.IsPerronEigenvector.perronRoot_eq_sSup_rowPermutedSet_of_lt_imp_le`,
  `Papers.arxiv_2209_01991.IsPerronEigenvector.perronRoot_eq_sInf_rowPermutedSet_of_lt_imp_ge`.
* Theorem 3.4 (`\label{equivalence}`, lines 898–912, eqs. `\label{max}` and `\label{min}`):
  `Papers.arxiv_2209_01991.perronRoot_eq_sSup_rowPermutedSet_iff_lt_imp_le`,
  `Papers.arxiv_2209_01991.perronRoot_eq_sInf_rowPermutedSet_iff_lt_imp_ge`,
  `Papers.arxiv_2209_01991.exists_reducible_perronRoot_eq_sSup_and_not_lt_imp_le_fin_two`,
  `Papers.arxiv_2209_01991.isIrreducible_perronRoot_eq_sSup_and_sInf_lt_fin_two`.
* Lemma 4.1 (`\label{PAAP}`, lines 954–966):
  `Papers.arxiv_2209_01991.perronRoot_mul_eq_of_isPermutationMatrix`.
* Lemma 4.2 (`\label{permutation}`, lines 968–982):
  `Papers.arxiv_2209_01991.image_perronRoot_rowPermutedSet_mul_eq`,
  `Papers.arxiv_2209_01991.sSup_perronRoot_rowPermutedSet_mul_eq`,
  `Papers.arxiv_2209_01991.sInf_perronRoot_rowPermutedSet_mul_eq`,
  `Papers.arxiv_2209_01991.sSup_and_sInf_perronRoot_rowPermutedSet_mul_eq`.
* Definition 4.3 (lines 984–986): `Papers.arxiv_2209_01991.IsFullyIndecomposable`,
  `Papers.arxiv_2209_01991.isFullyIndecomposable_def`,
  `Papers.arxiv_2209_01991.isFullyIndecomposable_iff`,
  `Papers.arxiv_2209_01991.IsFullyIndecomposable.isIrreducible`,
  `Papers.arxiv_2209_01991.IsFullyIndecomposable.nonneg`,
  `Papers.arxiv_2209_01991.IsFullyIndecomposable.mul_left`,
  `Papers.arxiv_2209_01991.IsFullyIndecomposable.mul_right`,
  `Papers.arxiv_2209_01991.IsFullyIndecomposable.transpose`,
  `Papers.arxiv_2209_01991.isFullyIndecomposable_of_pos`,
  `Papers.arxiv_2209_01991.exists_isIrreducible_and_not_isFullyIndecomposable_fin_two`.
* Algorithm 1 (`\label{a:max}`, Step 1, line 1005) and Algorithm 2 (`\label{a:min}`, Step 1,
  line 1028): `Papers.arxiv_2209_01991.rowSortAsc`, `Papers.arxiv_2209_01991.rowSortDesc`,
  `Papers.arxiv_2209_01991.rowSortAsc_mem_rowPermutedSet`,
  `Papers.arxiv_2209_01991.rowSortDesc_mem_rowPermutedSet`,
  `Papers.arxiv_2209_01991.rowPermutedSet_rowSortAsc`,
  `Papers.arxiv_2209_01991.rowPermutedSet_rowSortDesc`,
  `Papers.arxiv_2209_01991.monotone_rowSortAsc`,
  `Papers.arxiv_2209_01991.antitone_rowSortDesc`,
  `Papers.arxiv_2209_01991.nonneg_rowSortAsc`,
  `Papers.arxiv_2209_01991.nonneg_rowSortDesc`,
  `Papers.arxiv_2209_01991.pos_rowSortAsc`, `Papers.arxiv_2209_01991.pos_rowSortDesc`,
  `Papers.arxiv_2209_01991.rowSortAsc_eq_of_mem_rowPermutedSet`,
  `Papers.arxiv_2209_01991.rowSortDesc_eq_of_mem_rowPermutedSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_01991

open Matrix
open scoped Matrix

/-! ### 1. Sufficient row-ordering conditions for extremal Perron roots -/

section SufficientCriteria

variable {ι : Type*} [Fintype ι]

/-- If `A` is an entrywise nonnegative real matrix with Perron eigenvector `x` and every row of `A`
is weakly similarly ordered to `x` (`x k < x j → A i k ≤ A i j`), then `A` attains the maximum
Perron root over `rowPermutedSet A`. -/
theorem IsPerronEigenvector.perronRoot_eq_sSup_rowPermutedSet_of_lt_imp_le
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {x : ι → ℝ} (hx : IsPerronEigenvector A x)
    (hmono : ∀ i j k, x k < x j → A i k ≤ A i j) :
    perronRoot A = sSup (perronRoot '' rowPermutedSet A) := by
  classical
  have : Nonempty ι := hx.nonempty
  refine (perronRoot_eq_sSup_rowPermutedSet_iff (self_mem_rowPermutedSet A)).mpr fun B hB ↦ ?_
  by_cases hρB : 0 < perronRoot B
  · have hBnn : ∀ i j, 0 ≤ B i j := nonneg_of_mem_rowPermutedSet hA hB
    have hle_Bx : B *ᵥ x ≤ perronRoot A • x := fun i ↦ by
      obtain ⟨φ, hφ⟩ := mem_rowPermutedSet_iff.mp hB i
      have hmv : Monovary (A i) x := fun k j hlt ↦ hmono i j k hlt
      calc (B *ᵥ x) i = ∑ l, A i (φ l) * x l := by simp [mulVec, dotProduct, hφ]
        _ ≤ ∑ l, A i l * x l := hmv.sum_comp_perm_mul_le_sum_mul
        _ = (perronRoot A • x) i := by
          simpa [mulVec, dotProduct] using congrFun hx.mulVec_eq i
    obtain ⟨jmax, _, hjmax⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
    have hxjmax : 0 < x jmax := by
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx.ne_zero
      exact ((hx.nonneg j₀).lt_of_ne' hj₀).trans_le (hjmax j₀ (Finset.mem_univ j₀))
    have hA_zero {i : ι} (hxi : x i = 0) (k : ι) : A i k = 0 := by
      have hAx0 : ∑ l, A i l * x l = 0 := by
        have hi := congrFun hx.mulVec_eq i
        simpa [mulVec, dotProduct, hxi] using hi
      have hterm (l : ι) : A i l * x l = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ mul_nonneg (hA i m) (hx.nonneg m)).mp
          hAx0 l (Finset.mem_univ l)
      have hAjmax : A i jmax = 0 :=
        (mul_eq_zero.mp (hterm jmax)).resolve_right hxjmax.ne'
      rcases (hjmax k (Finset.mem_univ k)).lt_or_eq with hlt | heq
      · exact le_antisymm ((hmono i jmax k hlt).trans_eq hAjmax) (hA i k)
      · exact (mul_eq_zero.mp (hterm k)).resolve_right (heq.symm ▸ hxjmax.ne')
    obtain ⟨w, hw⟩ := exists_isPerronEigenvector_of_nonneg hBnn
    have hw_zero {i : ι} (hxi : x i = 0) : w i = 0 := by
      obtain ⟨φ, hφ⟩ := mem_rowPermutedSet_iff.mp hB i
      have hBw0 : (B *ᵥ w) i = 0 := by
        simp [mulVec, dotProduct, hφ, hA_zero hxi]
      have hi := congrFun hw.mulVec_eq i
      rw [hBw0, Pi.smul_apply, smul_eq_mul, eq_comm, mul_eq_zero] at hi
      exact hi.resolve_left hρB.ne'
    let S : Finset ι := Finset.univ.filter fun i ↦ 0 < x i
    obtain ⟨i₁, hi₁_ne⟩ := Function.ne_iff.mp hw.ne_zero
    have hxi₁ : 0 < x i₁ :=
      (hx.nonneg i₁).lt_of_ne' fun h0 ↦ hi₁_ne (hw_zero h0)
    have hS_ne : S.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hxi₁⟩⟩
    obtain ⟨i₀, hi₀S, hi₀_max⟩ := Finset.exists_max_image S (fun i ↦ w i / x i) hS_ne
    have hxi₀ : 0 < x i₀ := (Finset.mem_filter.mp hi₀S).2
    let M : ℝ := w i₀ / x i₀
    have hM_pos : 0 < M :=
      (div_pos ((hw.nonneg i₁).lt_of_ne' hi₁_ne) hxi₁).trans_le
        (hi₀_max i₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hxi₁⟩))
    have hwi₀ : 0 < w i₀ := by
      have h := mul_pos hM_pos hxi₀
      rwa [div_mul_cancel₀ _ hxi₀.ne'] at h
    have hw_bound (k : ι) : w k ≤ M * x k := by
      by_cases hxk : 0 < x k
      · exact (div_le_iff₀ hxk).mp
          (hi₀_max k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hxk⟩))
      · have hxk0 : x k = 0 := le_antisymm (not_lt.mp hxk) (hx.nonneg k)
        simp [hxk0, hw_zero hxk0]
    have hineq : perronRoot B * w i₀ ≤ perronRoot A * w i₀ := calc
      perronRoot B * w i₀ = (B *ᵥ w) i₀ := by
        simpa [Pi.smul_apply, smul_eq_mul] using (congrFun hw.mulVec_eq i₀).symm
      _ = ∑ k, B i₀ k * w k := rfl
      _ ≤ ∑ k, B i₀ k * (M * x k) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hw_bound k) (hBnn i₀ k)
      _ = M * (B *ᵥ x) i₀ := by
        simp only [mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ M * (perronRoot A * x i₀) :=
        mul_le_mul_of_nonneg_left (hle_Bx i₀) hM_pos.le
      _ = perronRoot A * (M * x i₀) := by ring
      _ = perronRoot A * w i₀ := by rw [div_mul_cancel₀ _ hxi₀.ne']
    exact le_of_mul_le_mul_right hineq hwi₀
  · exact (not_lt.mp hρB).trans (perronRoot_nonneg A)

/-- If `A` is an entrywise nonnegative real matrix with Perron eigenvector `x` and every row of `A`
is weakly oppositely ordered to `x` (`x k < x j → A i j ≤ A i k`), then `A` attains the minimum
Perron root over `rowPermutedSet A`. -/
theorem IsPerronEigenvector.perronRoot_eq_sInf_rowPermutedSet_of_lt_imp_ge
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {x : ι → ℝ} (hx : IsPerronEigenvector A x)
    (hanti : ∀ i j k, x k < x j → A i j ≤ A i k) :
    perronRoot A = sInf (perronRoot '' rowPermutedSet A) := by
  refine (perronRoot_eq_sInf_rowPermutedSet_iff (self_mem_rowPermutedSet A)).mpr fun B hB ↦ ?_
  have hBnn : ∀ i j, 0 ≤ B i j := nonneg_of_mem_rowPermutedSet hA hB
  refine le_perronRoot_of_smul_le_mulVec hBnn hx.nonneg hx.ne_zero fun i ↦ ?_
  obtain ⟨φ, hφ⟩ := mem_rowPermutedSet_iff.mp hB i
  have hav : Antivary (A i) x := fun k j hlt ↦ hanti i j k hlt
  calc (perronRoot A • x) i = ∑ l, A i l * x l := by
        simpa [mulVec, dotProduct] using (congrFun hx.mulVec_eq i).symm
    _ ≤ ∑ l, A i (φ l) * x l := hav.sum_mul_le_sum_comp_perm_mul
    _ = (B *ᵥ x) i := by simp [mulVec, dotProduct, hφ]

end SufficientCriteria

/-! ### 2. Necessary and sufficient criteria for irreducible matrices and `Fin 2` witnesses -/

section IrreducibleEquivalence

variable {ι : Type*} [Fintype ι]

/-- An irreducible real matrix `A` with Perron eigenvector `x` attains the maximum Perron root over
`rowPermutedSet A` if and only if `x k < x j` implies `A i k ≤ A i j` in every row `i`. -/
theorem perronRoot_eq_sSup_rowPermutedSet_iff_lt_imp_le
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) {x : ι → ℝ} (hx : IsPerronEigenvector A x) :
    perronRoot A = sSup (perronRoot '' rowPermutedSet A) ↔
      ∀ i j k, x k < x j → A i k ≤ A i j :=
  ⟨fun hmax _ _ _ hlt ↦
    le_of_isIrreducible_perronRoot_eq_sSup_rowPermutedSet hA hmax hx hlt,
    hx.perronRoot_eq_sSup_rowPermutedSet_of_lt_imp_le hA.nonneg⟩

/-- An irreducible real matrix `A` with Perron eigenvector `x` attains the minimum Perron root over
`rowPermutedSet A` if and only if `x k < x j` implies `A i j ≤ A i k` in every row `i`. -/
theorem perronRoot_eq_sInf_rowPermutedSet_iff_lt_imp_ge
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) {x : ι → ℝ} (hx : IsPerronEigenvector A x) :
    perronRoot A = sInf (perronRoot '' rowPermutedSet A) ↔
      ∀ i j k, x k < x j → A i j ≤ A i k :=
  ⟨fun hmin _ _ _ hlt ↦
    ge_of_isIrreducible_perronRoot_eq_sInf_rowPermutedSet hA hmin hx hlt,
    hx.perronRoot_eq_sInf_rowPermutedSet_of_lt_imp_ge hA.nonneg⟩

/-- Reducible `2 × 2` sharpness witness (`A = [[2, 0], [0, 1]]`, `x = ![1, 0]`) showing that
irreducibility cannot be omitted from the necessity direction of the maximal Perron-root row
ordering equivalence. -/
theorem exists_reducible_perronRoot_eq_sSup_and_not_lt_imp_le_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ),
      (∀ i j, 0 ≤ A i j) ∧ ¬ A.IsIrreducible ∧ IsPerronEigenvector A x ∧
        perronRoot A = sSup (perronRoot '' rowPermutedSet A) ∧
        ¬ ∀ i j k, x k < x j → A i k ≤ A i j := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 0], ![0, 1]]
  let x : Fin 2 → ℝ := ![1, 0]
  have hAnn : ∀ i j, 0 ≤ A i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  have hx_nn : 0 ≤ x := by intro i; fin_cases i <;> norm_num [x]
  have hx_ne : x ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [x] at this
  have hAx : A *ᵥ x = (2 : ℝ) • x := by
    ext i; fin_cases i <;> norm_num [A, x, mulVec, dotProduct, Fin.sum_univ_two]
  have hρA : perronRoot A = 2 := by
    refine le_antisymm (perronRoot_le_of_rowSum_le hAnn fun i ↦ ?_)
      (le_perronRoot_of_smul_le_mulVec hAnn hx_nn hx_ne hAx.symm.le)
    fin_cases i <;> norm_num [A, Fin.sum_univ_two]
  have hx_perron : IsPerronEigenvector A x :=
    isPerronEigenvector_iff.mpr ⟨hx_nn, hx_ne, hρA ▸ hAx⟩
  have hnot_irr : ¬ A.IsIrreducible := fun hirr ↦ by
    have hpos := pos_of_isIrreducible_of_isPerronEigenvector hirr hx_perron 1
    norm_num [x] at hpos
  have hsSup : perronRoot A = sSup (perronRoot '' rowPermutedSet A) := by
    refine (perronRoot_eq_sSup_rowPermutedSet_iff (self_mem_rowPermutedSet A)).mpr fun B hB ↦ ?_
    rw [hρA]
    refine perronRoot_le_of_rowSum_le (nonneg_of_mem_rowPermutedSet hAnn hB) fun i ↦ ?_
    rw [sum_row_eq_of_mem_rowPermutedSet hB i]
    fin_cases i <;> norm_num [A, Fin.sum_univ_two]
  have hnot_mono : ¬ ∀ i j k, x k < x j → A i k ≤ A i j := by
    intro h
    have h1 := h 1 0 1 (by norm_num [x])
    norm_num [A] at h1
  exact ⟨A, x, hAnn, hnot_irr, hx_perron, hsSup, hnot_mono⟩

/-- Concrete `2 × 2` irreducible witness `[[2, 4], [6, 7]]` with non-constant Perron eigenvector
`![1, 2]` satisfying the maximal Perron-root row ordering criterion while strictly exceeding the
minimum Perron root over `rowPermutedSet`. -/
theorem isIrreducible_perronRoot_eq_sSup_and_sInf_lt_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 4], ![6, 7]]
    let x : Fin 2 → ℝ := ![1, 2]
    A.IsIrreducible ∧ IsPerronEigenvector A x ∧ x 0 < x 1 ∧
      (∀ i j k, x k < x j → A i k ≤ A i j) ∧
      perronRoot A = sSup (perronRoot '' rowPermutedSet A) ∧
      sInf (perronRoot '' rowPermutedSet A) < perronRoot A := by
  intro A x
  have hApos : ∀ i j, 0 < A i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  have hAirr : A.IsIrreducible :=
    (isIrreducible_iff_forall_hasAccess fun i j ↦ (hApos i j).le).mpr
      fun i j ↦ hasAccess_of_pos (hApos i j)
  have hx_nn : 0 ≤ x := by intro i; fin_cases i <;> norm_num [x]
  have hx_ne : x ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [x] at this
  have hAx : A *ᵥ x = (10 : ℝ) • x := by
    ext i; fin_cases i <;> norm_num [A, x, mulVec, dotProduct, Fin.sum_univ_two]
  have hx_perron : IsPerronEigenvector A x :=
    (isPerronEigenvector_of_isIrreducible_mulVec_eq_smul hAirr hx_nn hx_ne hAx).2
  have hmono : ∀ i j k, x k < x j → A i k ≤ A i j := by
    intro i j k hlt
    fin_cases j <;> fin_cases k <;> norm_num [x] at hlt
    fin_cases i <;> norm_num [A]
  have hsSup : perronRoot A = sSup (perronRoot '' rowPermutedSet A) :=
    (perronRoot_eq_sSup_rowPermutedSet_iff_lt_imp_le hAirr hx_perron).mpr hmono
  have hsInf_lt : sInf (perronRoot '' rowPermutedSet A) < perronRoot A := by
    refine (sInf_rowPermutedSet_le_perronRoot (self_mem_rowPermutedSet A)).lt_of_ne fun heq ↦ ?_
    have hanti :=
      (perronRoot_eq_sInf_rowPermutedSet_iff_lt_imp_ge hAirr hx_perron).mp heq.symm
    have h0 := hanti 0 1 0 (by norm_num [x])
    norm_num [A] at h0
  exact ⟨hAirr, hx_perron, by norm_num [x], hmono, hsSup, hsInf_lt⟩

end IrreducibleEquivalence

/-! ### 3. Permutation-matrix closure and Perron-root invariance -/

section PermutationInvariance

section Closure

variable {ι R : Type*} [DecidableEq ι]

/-- The identity matrix is a permutation matrix. -/
theorem isPermutationMatrix_one [Zero R] [One R] :
    (1 : Matrix ι ι R).IsPermutationMatrix :=
  (isPermutationMatrix_def 1).mpr ⟨1, permMatrix_one.symm⟩

/-- The transpose of a permutation matrix is a permutation matrix. -/
theorem isPermutationMatrix_transpose [Zero R] [One R] {P : Matrix ι ι R}
    (hP : P.IsPermutationMatrix) : Pᵀ.IsPermutationMatrix := by
  rw [isPermutationMatrix_def] at hP ⊢
  obtain ⟨σ, rfl⟩ := hP
  exact ⟨σ⁻¹, transpose_permMatrix σ⟩

/-- Every entry of a permutation matrix over a preorder with `0 ≤ 1` is nonnegative. -/
theorem isPermutationMatrix_nonneg [Zero R] [One R] [Preorder R] [ZeroLEOneClass R]
    {P : Matrix ι ι R} (hP : P.IsPermutationMatrix) (i j : ι) : 0 ≤ P i j := by
  rw [isPermutationMatrix_def] at hP
  obtain ⟨σ, rfl⟩ := hP
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq]
  split_ifs <;> simp

variable [Fintype ι]

/-- The product of two permutation matrices is a permutation matrix. -/
theorem isPermutationMatrix_mul [NonAssocSemiring R] {P Q : Matrix ι ι R}
    (hP : P.IsPermutationMatrix) (hQ : Q.IsPermutationMatrix) :
    (P * Q).IsPermutationMatrix := by
  rw [isPermutationMatrix_def] at hP hQ ⊢
  obtain ⟨σ, rfl⟩ := hP
  obtain ⟨τ, rfl⟩ := hQ
  exact ⟨τ * σ, (permMatrix_mul τ σ).symm⟩

/-- A permutation matrix satisfies `Pᵀ * P = 1`. -/
theorem isPermutationMatrix_transpose_mul_self [NonAssocSemiring R] {P : Matrix ι ι R}
    (hP : P.IsPermutationMatrix) : Pᵀ * P = 1 := by
  rw [isPermutationMatrix_def] at hP
  obtain ⟨σ, rfl⟩ := hP
  rw [transpose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]

/-- A permutation matrix satisfies `P * Pᵀ = 1`. -/
theorem isPermutationMatrix_mul_transpose_self [NonAssocSemiring R] {P : Matrix ι ι R}
    (hP : P.IsPermutationMatrix) : P * Pᵀ = 1 := by
  rw [isPermutationMatrix_def] at hP
  obtain ⟨σ, rfl⟩ := hP
  rw [transpose_permMatrix, ← permMatrix_mul, inv_mul_cancel, permMatrix_one]

/-- Multiplying a nonzero vector by a permutation matrix produces a nonzero vector. -/
theorem isPermutationMatrix_mulVec_ne_zero [Semiring R] {P : Matrix ι ι R}
    (hP : P.IsPermutationMatrix) {x : ι → R} (hx : x ≠ 0) : P *ᵥ x ≠ 0 := by
  intro h0
  apply hx
  calc x = (1 : Matrix ι ι R) *ᵥ x := (one_mulVec x).symm
    _ = (Pᵀ * P) *ᵥ x := by rw [isPermutationMatrix_transpose_mul_self hP]
    _ = Pᵀ *ᵥ (P *ᵥ x) := (mulVec_mulVec x Pᵀ P).symm
    _ = 0 := by rw [h0, mulVec_zero]

private theorem permMatrix_mul_apply [Semiring R] (σ : Equiv.Perm ι) (M : Matrix ι ι R)
    (i j : ι) : (σ.permMatrix R * M) i j = M (σ i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  · intro k _ hk
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hk.symm]
  · intro hi
    exact absurd (Finset.mem_univ _) hi

private theorem mul_permMatrix_apply [Semiring R] (M : Matrix ι ι R) (σ : Equiv.Perm ι)
    (i j : ι) : (M * σ.permMatrix R) i j = M i (σ⁻¹ j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ⁻¹ j)]
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  · intro k _ hk
    have hne : σ k ≠ j := fun h ↦ hk (by simp [← h])
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hne]
  · intro hj
    exact absurd (Finset.mem_univ _) hj

end Closure

section PerronRootInvariance

variable {ι : Type*} [Fintype ι]

private theorem mul_apply_nonneg {M N : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (hN : ∀ i j, 0 ≤ N i j) (i j : ι) : 0 ≤ (M * N) i j :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hM i k) (hN k j)

variable [DecidableEq ι]

private theorem perronRoot_mul_le_of_isPermutationMatrix [Nonempty ι] {A P : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hP : P.IsPermutationMatrix) :
    perronRoot (P * A) ≤ perronRoot (A * P) := by
  have hPA_nn : ∀ i j, 0 ≤ (P * A) i j := mul_apply_nonneg (isPermutationMatrix_nonneg hP) hA
  have hAP_nn : ∀ i j, 0 ≤ (A * P) i j := mul_apply_nonneg hA (isPermutationMatrix_nonneg hP)
  obtain ⟨x, hx⟩ := exists_isPerronEigenvector_of_nonneg hPA_nn
  let y : ι → ℝ := Pᵀ *ᵥ x
  have hy_nn : 0 ≤ y := fun i ↦
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (isPermutationMatrix_nonneg (isPermutationMatrix_transpose hP) i j) (hx.nonneg j)
  have hy_ne : y ≠ 0 :=
    isPermutationMatrix_mulVec_ne_zero (isPermutationMatrix_transpose hP) hx.ne_zero
  have hAPy : (A * P) *ᵥ y = perronRoot (P * A) • y := calc
    (A * P) *ᵥ (Pᵀ *ᵥ x) = (A * (P * Pᵀ)) *ᵥ x := by
      rw [mulVec_mulVec, Matrix.mul_assoc]
    _ = A *ᵥ x := by rw [isPermutationMatrix_mul_transpose_self hP, Matrix.mul_one]
    _ = ((Pᵀ * P) * A) *ᵥ x := by rw [isPermutationMatrix_transpose_mul_self hP, Matrix.one_mul]
    _ = Pᵀ *ᵥ ((P * A) *ᵥ x) := by rw [Matrix.mul_assoc, ← mulVec_mulVec]
    _ = perronRoot (P * A) • (Pᵀ *ᵥ x) := by rw [hx.mulVec_eq, mulVec_smul]
  exact le_perronRoot_of_smul_le_mulVec hAP_nn hy_nn hy_ne hAPy.symm.le

/-- For any entrywise nonnegative real matrix `A` and permutation matrix `P`, `P * A` and `A * P`
have the same Perron root. -/
theorem perronRoot_mul_eq_of_isPermutationMatrix {A P : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hP : P.IsPermutationMatrix) :
    perronRoot (P * A) = perronRoot (A * P) := by
  obtain hEmpty | hNe := isEmpty_or_nonempty ι
  · congr 1
    exact Matrix.ext fun i ↦ isEmptyElim i
  · refine le_antisymm (perronRoot_mul_le_of_isPermutationMatrix hA hP) ?_
    have hPAP_nn : ∀ i j, 0 ≤ (P * A * P) i j :=
      mul_apply_nonneg (mul_apply_nonneg (isPermutationMatrix_nonneg hP) hA)
        (isPermutationMatrix_nonneg hP)
    have h1 : Pᵀ * (P * A * P) = A * P := by
      rw [← Matrix.mul_assoc Pᵀ (P * A) P, ← Matrix.mul_assoc Pᵀ P A,
        isPermutationMatrix_transpose_mul_self hP, Matrix.one_mul]
    have h2 : (P * A * P) * Pᵀ = P * A := by
      rw [Matrix.mul_assoc (P * A) P Pᵀ, isPermutationMatrix_mul_transpose_self hP,
        Matrix.mul_one]
    simpa [h1, h2] using
      perronRoot_mul_le_of_isPermutationMatrix hPAP_nn (isPermutationMatrix_transpose hP)

private theorem image_perronRoot_rowPermutedSet_mul_subset {A P : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hP : P.IsPermutationMatrix) :
    perronRoot '' rowPermutedSet (P * A) ⊆ perronRoot '' rowPermutedSet A := by
  rintro _ ⟨B, hB, rfl⟩
  obtain ⟨σ, rfl⟩ := (isPermutationMatrix_def P).mp hP
  let C : Matrix ι ι ℝ := (σ.permMatrix ℝ)ᵀ * B
  have hC : C ∈ rowPermutedSet A := mem_rowPermutedSet_iff.mpr fun k ↦ by
    obtain ⟨φ, hφ⟩ := mem_rowPermutedSet_iff.mp hB (σ⁻¹ k)
    refine ⟨φ, fun j ↦ ?_⟩
    change ((σ.permMatrix ℝ)ᵀ * B) k j = A k (φ j)
    rw [transpose_permMatrix, permMatrix_mul_apply, hφ j, permMatrix_mul_apply]
    simp
  have hPC : σ.permMatrix ℝ * C = B := by
    change σ.permMatrix ℝ * ((σ.permMatrix ℝ)ᵀ * B) = B
    rw [← Matrix.mul_assoc, isPermutationMatrix_mul_transpose_self hP, Matrix.one_mul]
  have hC_nn : ∀ i j, 0 ≤ C i j := nonneg_of_mem_rowPermutedSet hA hC
  refine ⟨C * σ.permMatrix ℝ, mul_mem_rowPermutedSet_of_isPermutationMatrix hC hP, ?_⟩
  rw [← hPC, ← perronRoot_mul_eq_of_isPermutationMatrix hC_nn hP]

/-- Left-multiplying an entrywise nonnegative real matrix `A` by a permutation matrix `P` preserves
the set of Perron roots over `rowPermutedSet`. -/
theorem image_perronRoot_rowPermutedSet_mul_eq {A P : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hP : P.IsPermutationMatrix) :
    perronRoot '' rowPermutedSet (P * A) = perronRoot '' rowPermutedSet A := by
  refine Set.Subset.antisymm (image_perronRoot_rowPermutedSet_mul_subset hA hP) ?_
  have hPA_nn : ∀ i j, 0 ≤ (P * A) i j := mul_apply_nonneg (isPermutationMatrix_nonneg hP) hA
  have hsub := image_perronRoot_rowPermutedSet_mul_subset hPA_nn (isPermutationMatrix_transpose hP)
  rwa [← Matrix.mul_assoc, isPermutationMatrix_transpose_mul_self hP, Matrix.one_mul] at hsub

/-- Left-multiplying an entrywise nonnegative real matrix `A` by a permutation matrix `P` preserves
the maximum Perron root over `rowPermutedSet`. -/
theorem sSup_perronRoot_rowPermutedSet_mul_eq {A P : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hP : P.IsPermutationMatrix) :
    sSup (perronRoot '' rowPermutedSet (P * A)) = sSup (perronRoot '' rowPermutedSet A) :=
  congrArg sSup (image_perronRoot_rowPermutedSet_mul_eq hA hP)

/-- Left-multiplying an entrywise nonnegative real matrix `A` by a permutation matrix `P` preserves
the minimum Perron root over `rowPermutedSet`. -/
theorem sInf_perronRoot_rowPermutedSet_mul_eq {A P : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hP : P.IsPermutationMatrix) :
    sInf (perronRoot '' rowPermutedSet (P * A)) = sInf (perronRoot '' rowPermutedSet A) :=
  congrArg sInf (image_perronRoot_rowPermutedSet_mul_eq hA hP)

/-- Left-multiplying an entrywise nonnegative real matrix `A` by a permutation matrix `P` preserves
both the maximum and minimum Perron roots over `rowPermutedSet`. -/
theorem sSup_and_sInf_perronRoot_rowPermutedSet_mul_eq {A P : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hP : P.IsPermutationMatrix) :
    sSup (perronRoot '' rowPermutedSet (P * A)) = sSup (perronRoot '' rowPermutedSet A) ∧
      sInf (perronRoot '' rowPermutedSet (P * A)) = sInf (perronRoot '' rowPermutedSet A) :=
  ⟨sSup_perronRoot_rowPermutedSet_mul_eq hA hP, sInf_perronRoot_rowPermutedSet_mul_eq hA hP⟩

end PerronRootInvariance

end PermutationInvariance

/-! ### 4. Fully indecomposable matrices and row-sorting operators -/

section FullyIndecomposable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A square real matrix `A` is fully indecomposable if `P * A * Q` is irreducible for all
permutation matrices `P` and `Q`. -/
def IsFullyIndecomposable (A : Matrix ι ι ℝ) : Prop :=
  ∀ P Q : Matrix ι ι ℝ, P.IsPermutationMatrix → Q.IsPermutationMatrix → (P * A * Q).IsIrreducible

theorem isFullyIndecomposable_def (A : Matrix ι ι ℝ) :
    IsFullyIndecomposable A ↔
      ∀ P Q : Matrix ι ι ℝ, P.IsPermutationMatrix → Q.IsPermutationMatrix →
        (P * A * Q).IsIrreducible := by
  unfold IsFullyIndecomposable; rfl

@[simp, grind =]
theorem isFullyIndecomposable_iff {A : Matrix ι ι ℝ} :
    IsFullyIndecomposable A ↔
      ∀ P Q : Matrix ι ι ℝ, P.IsPermutationMatrix → Q.IsPermutationMatrix →
        (P * A * Q).IsIrreducible := by
  unfold IsFullyIndecomposable; rfl

/-- Every fully indecomposable matrix is irreducible. -/
theorem IsFullyIndecomposable.isIrreducible {A : Matrix ι ι ℝ} (hA : IsFullyIndecomposable A) :
    A.IsIrreducible := by
  simpa using (isFullyIndecomposable_iff.mp hA) 1 1 isPermutationMatrix_one isPermutationMatrix_one

/-- Every fully indecomposable matrix is entrywise nonnegative. -/
theorem IsFullyIndecomposable.nonneg {A : Matrix ι ι ℝ} (hA : IsFullyIndecomposable A)
    (i j : ι) : 0 ≤ A i j :=
  hA.isIrreducible.nonneg i j

/-- Left-multiplying a fully indecomposable matrix by a permutation matrix preserves full
indecomposability. -/
theorem IsFullyIndecomposable.mul_left {A P : Matrix ι ι ℝ} (hA : IsFullyIndecomposable A)
    (hP : P.IsPermutationMatrix) : IsFullyIndecomposable (P * A) :=
  isFullyIndecomposable_iff.mpr fun P' Q' hP' hQ' ↦ by
    rw [← Matrix.mul_assoc P' P A]
    exact (isFullyIndecomposable_iff.mp hA) (P' * P) Q' (isPermutationMatrix_mul hP' hP) hQ'

/-- Right-multiplying a fully indecomposable matrix by a permutation matrix preserves full
indecomposability. -/
theorem IsFullyIndecomposable.mul_right {A Q : Matrix ι ι ℝ} (hA : IsFullyIndecomposable A)
    (hQ : Q.IsPermutationMatrix) : IsFullyIndecomposable (A * Q) :=
  isFullyIndecomposable_iff.mpr fun P' Q' hP' hQ' ↦ by
    have hEq : P' * (A * Q) * Q' = P' * A * (Q * Q') := by simp [Matrix.mul_assoc]
    rw [hEq]
    exact (isFullyIndecomposable_iff.mp hA) P' (Q * Q') hP' (isPermutationMatrix_mul hQ hQ')

/-- Transposing a fully indecomposable matrix preserves full indecomposability. -/
theorem IsFullyIndecomposable.transpose {A : Matrix ι ι ℝ} (hA : IsFullyIndecomposable A) :
    IsFullyIndecomposable Aᵀ :=
  isFullyIndecomposable_iff.mpr fun P Q hP hQ ↦ by
    have hirr := ((isFullyIndecomposable_iff.mp hA) Qᵀ Pᵀ
      (isPermutationMatrix_transpose hQ) (isPermutationMatrix_transpose hP)).transpose
    simpa [Matrix.transpose_mul, Matrix.mul_assoc] using hirr

/-- Every strictly positive square real matrix is fully indecomposable. -/
theorem isFullyIndecomposable_of_pos {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 < A i j) :
    IsFullyIndecomposable A :=
  isFullyIndecomposable_iff.mpr fun P Q hP hQ ↦ by
    obtain ⟨σ, rfl⟩ := (isPermutationMatrix_def P).mp hP
    obtain ⟨τ, rfl⟩ := (isPermutationMatrix_def Q).mp hQ
    have hpos : ∀ i j, 0 < (σ.permMatrix ℝ * A * τ.permMatrix ℝ) i j := fun i j ↦ by
      rw [mul_permMatrix_apply, permMatrix_mul_apply]
      exact hA (σ i) (τ⁻¹ j)
    exact (isIrreducible_iff_forall_hasAccess fun i j ↦ (hpos i j).le).mpr
      fun i j ↦ hasAccess_of_pos (hpos i j)

/-- Concrete `2 × 2` witness (`A = [[0, 1], [1, 0]]`) that is irreducible yet not fully
indecomposable. -/
theorem exists_isIrreducible_and_not_isFullyIndecomposable_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsIrreducible ∧ ¬ IsFullyIndecomposable A := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := (Equiv.swap (0 : Fin 2) 1).permMatrix ℝ
  have hAperm : A.IsPermutationMatrix := (isPermutationMatrix_def A).mpr ⟨Equiv.swap 0 1, rfl⟩
  have hAirr : A.IsIrreducible := by
    refine (isIrreducible_iff_forall_hasAccess (isPermutationMatrix_nonneg hAperm)).mpr fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      refine ⟨2, by omega, ?_⟩
      have hsq : A ^ 2 = 1 := calc
        A ^ 2 = A * A := sq A
        _ = Aᵀ * A := by congr 1; simp [A]
        _ = 1 := isPermutationMatrix_transpose_mul_self hAperm
      rw [hsq]
      simp
    · refine ⟨1, le_rfl, ?_⟩
      rw [pow_one]
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · norm_num [A, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
      · norm_num [A, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
      · exact absurd rfl hij
  have hnot_fi : ¬ IsFullyIndecomposable A := fun hfi ↦ by
    have h1_irr : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsIrreducible := by
      have h := (isFullyIndecomposable_iff.mp hfi) Aᵀ 1
        (isPermutationMatrix_transpose hAperm) isPermutationMatrix_one
      rwa [isPermutationMatrix_transpose_mul_self hAperm, Matrix.mul_one] at h
    obtain ⟨m, _, hm⟩ := h1_irr.hasAccess 0 1
    simp at hm
  exact ⟨A, hAirr, hnot_fi⟩

end FullyIndecomposable

section RowSorting

variable {n : ℕ}

/-- The matrix obtained from `A : Matrix (Fin n) (Fin n) ℝ` by sorting the entries of each row in
ascending (nondecreasing) order. -/
noncomputable def rowSortAsc (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ A i (Tuple.sort (A i) j)

theorem rowSortAsc_def (A : Matrix (Fin n) (Fin n) ℝ) :
    rowSortAsc A = Matrix.of fun i j ↦ A i (Tuple.sort (A i) j) := by
  unfold rowSortAsc; rfl

@[simp, grind =]
theorem rowSortAsc_apply (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    rowSortAsc A i j = A i (Tuple.sort (A i) j) := by
  unfold rowSortAsc; rfl

/-- The matrix obtained from `A : Matrix (Fin n) (Fin n) ℝ` by sorting the entries of each row in
descending (nonincreasing) order. -/
noncomputable def rowSortDesc (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ A i (Tuple.sort (A i) (Fin.rev j))

theorem rowSortDesc_def (A : Matrix (Fin n) (Fin n) ℝ) :
    rowSortDesc A = Matrix.of fun i j ↦ A i (Tuple.sort (A i) (Fin.rev j)) := by
  unfold rowSortDesc; rfl

@[simp, grind =]
theorem rowSortDesc_apply (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    rowSortDesc A i j = A i (Tuple.sort (A i) (Fin.rev j)) := by
  unfold rowSortDesc; rfl

/-- Sorting every row of `A` in ascending order produces a matrix in `rowPermutedSet A`. -/
theorem rowSortAsc_mem_rowPermutedSet (A : Matrix (Fin n) (Fin n) ℝ) :
    rowSortAsc A ∈ rowPermutedSet A :=
  mem_rowPermutedSet_iff.mpr fun i ↦ ⟨Tuple.sort (A i), fun _ ↦ rfl⟩

/-- Sorting every row of `A` in descending order produces a matrix in `rowPermutedSet A`. -/
theorem rowSortDesc_mem_rowPermutedSet (A : Matrix (Fin n) (Fin n) ℝ) :
    rowSortDesc A ∈ rowPermutedSet A :=
  mem_rowPermutedSet_iff.mpr fun i ↦ ⟨Fin.revPerm.trans (Tuple.sort (A i)), fun j ↦ by simp⟩

/-- Sorting the rows of `A` in ascending order preserves `rowPermutedSet`. -/
@[simp]
theorem rowPermutedSet_rowSortAsc (A : Matrix (Fin n) (Fin n) ℝ) :
    rowPermutedSet (rowSortAsc A) = rowPermutedSet A :=
  rowPermutedSet_eq_of_mem (rowSortAsc_mem_rowPermutedSet A)

/-- Sorting the rows of `A` in descending order preserves `rowPermutedSet`. -/
@[simp]
theorem rowPermutedSet_rowSortDesc (A : Matrix (Fin n) (Fin n) ℝ) :
    rowPermutedSet (rowSortDesc A) = rowPermutedSet A :=
  rowPermutedSet_eq_of_mem (rowSortDesc_mem_rowPermutedSet A)

/-- Every row of `rowSortAsc A` is monotone. -/
theorem monotone_rowSortAsc (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    Monotone (rowSortAsc A i) := by
  rw [rowSortAsc_def]
  exact Tuple.monotone_sort (A i)

/-- Every row of `rowSortDesc A` is antitone. -/
theorem antitone_rowSortDesc (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    Antitone (rowSortDesc A i) := by
  rw [rowSortDesc_def]
  exact (Tuple.monotone_sort (A i)).comp_antitone Fin.rev_anti

/-- Sorting the rows of an entrywise nonnegative matrix in ascending order preserves entrywise
nonnegativity. -/
theorem nonneg_rowSortAsc {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (i j : Fin n) : 0 ≤ rowSortAsc A i j :=
  nonneg_of_mem_rowPermutedSet hA (rowSortAsc_mem_rowPermutedSet A) i j

/-- Sorting the rows of an entrywise nonnegative matrix in descending order preserves entrywise
nonnegativity. -/
theorem nonneg_rowSortDesc {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (i j : Fin n) : 0 ≤ rowSortDesc A i j :=
  nonneg_of_mem_rowPermutedSet hA (rowSortDesc_mem_rowPermutedSet A) i j

/-- Sorting the rows of a strictly positive matrix in ascending order preserves strict entrywise
positivity. -/
theorem pos_rowSortAsc {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 < A i j)
    (i j : Fin n) : 0 < rowSortAsc A i j :=
  pos_of_mem_rowPermutedSet hA (rowSortAsc_mem_rowPermutedSet A) i j

/-- Sorting the rows of a strictly positive matrix in descending order preserves strict entrywise
positivity. -/
theorem pos_rowSortDesc {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 < A i j)
    (i j : Fin n) : 0 < rowSortDesc A i j :=
  pos_of_mem_rowPermutedSet hA (rowSortDesc_mem_rowPermutedSet A) i j

/-- Two matrices in the same `rowPermutedSet` have identical ascending row-sorted forms. -/
theorem rowSortAsc_eq_of_mem_rowPermutedSet {A B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B ∈ rowPermutedSet A) : rowSortAsc B = rowSortAsc A := by
  ext i j
  obtain ⟨φ, hφ⟩ := mem_rowPermutedSet_iff.mp hB i
  have hrow : B i = A i ∘ φ := funext hφ
  simp only [rowSortAsc_apply]
  change (B i ∘ Tuple.sort (B i)) j = (A i ∘ Tuple.sort (A i)) j
  rw [hrow, Tuple.comp_perm_comp_sort_eq_comp_sort]

/-- Two matrices in the same `rowPermutedSet` have identical descending row-sorted forms. -/
theorem rowSortDesc_eq_of_mem_rowPermutedSet {A B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B ∈ rowPermutedSet A) : rowSortDesc B = rowSortDesc A := by
  ext i j
  simp only [rowSortDesc_apply]
  have h := congrFun (congrFun (rowSortAsc_eq_of_mem_rowPermutedSet hB) i) (Fin.rev j)
  simpa only [rowSortAsc_apply] using h

end RowSorting

end Papers.arxiv_2209_01991
