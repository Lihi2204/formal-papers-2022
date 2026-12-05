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
public import Papers.arxiv_2209_01991.RowPermuted

import Mathlib.Analysis.Convex.StdSimplex

/-!
# Chebyshev Row-Sum Inequalities and Arithmetic Mean Bounds for Perron Roots

Chebyshev-type row-sum inequalities for normalized Perron eigenvectors and the arithmetic-mean
sandwich inequality bounding the arithmetic mean of the row sums of an entrywise nonnegative matrix
between the minimum and maximum Perron roots over its row-permuted set
`Papers.arxiv_2209_01991.rowPermutedSet` (equality rigidity for strictly positive matrices is
formalized in `Papers/arxiv_2209_01991/EqualityRigidity.lean`).

## Main declarations

* `Papers.arxiv_2209_01991.IsPerronEigenvector.rowSum_div_card_le`,
  `Papers.arxiv_2209_01991.IsPerronEigenvector.le_rowSum_div_card`,
  `Papers.arxiv_2209_01991.IsPerronEigenvector.forall_rowSum_div_card_eq_iff`.
* `Papers.arxiv_2209_01991.sInf_perronRoot_rowPermutedSet_le_mean_and_le_sSup`,
  `Papers.arxiv_2209_01991.sInf_perronRoot_rowPermutedSet_le_mean`,
  `Papers.arxiv_2209_01991.mean_le_sSup_perronRoot_rowPermutedSet`.

## Source correspondence

Corresponds to `arXiv:2209.01991v1` (`main.tex`), Section 2
(`\label{s:lemmas}`, lines 637–733) and Section 3 (`\label{s:main}`, lines 734–768):
* Lemma 2.2 (`\label{Tchebychef}`, lines 638–655):
  `Papers.arxiv_2209_01991.IsPerronEigenvector.rowSum_div_card_le`,
  `Papers.arxiv_2209_01991.IsPerronEigenvector.le_rowSum_div_card`,
  `Papers.arxiv_2209_01991.IsPerronEigenvector.forall_rowSum_div_card_eq_iff`.
* Theorem 3.1 (`\label{main}`, lines 739–746, eq. `\label{e:main}`):
  `Papers.arxiv_2209_01991.sInf_perronRoot_rowPermutedSet_le_mean_and_le_sSup`,
  `Papers.arxiv_2209_01991.sInf_perronRoot_rowPermutedSet_le_mean`,
  `Papers.arxiv_2209_01991.mean_le_sSup_perronRoot_rowPermutedSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_01991

open Matrix Convexity Filter
open scoped Matrix Topology

/-! ### 1. Chebyshev row-sum inequalities for normalized Perron eigenvectors -/

section Chebyshev

private theorem mul_sub_nonneg_of_lt_imp_le {ι : Type*} {a x : ι → ℝ}
    (hmono : ∀ j k, x k < x j → a k ≤ a j) (j k : ι) :
    0 ≤ (a j - a k) * (x j - x k) := by
  rcases lt_trichotomy (x k) (x j) with hlt | heq | hgt
  · exact mul_nonneg (sub_nonneg.mpr (hmono j k hlt)) (sub_nonneg.mpr hlt.le)
  · simp [heq]
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (hmono k j hgt)) (sub_nonpos.mpr hgt.le)

private theorem mul_sub_nonpos_of_lt_imp_ge {ι : Type*} {a x : ι → ℝ}
    (hanti : ∀ j k, x k < x j → a j ≤ a k) (j k : ι) :
    (a j - a k) * (x j - x k) ≤ 0 := by
  rcases lt_trichotomy (x k) (x j) with hlt | heq | hgt
  · exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hanti j k hlt)) (sub_nonneg.mpr hlt.le)
  · simp [heq]
  · exact mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (hanti k j hgt)) (sub_nonpos.mpr hgt.le)

variable {ι : Type*} [Fintype ι]

private theorem chebyshev_double_sum (a x : ι → ℝ) :
    ∑ j : ι, ∑ k : ι, (a j - a k) * (x j - x k) =
      2 * (Fintype.card ι : ℝ) * (∑ j, a j * x j) - 2 * (∑ j, a j) * (∑ k, x k) := by
  have hexp (j k : ι) :
      (a j - a k) * (x j - x k) = a j * x j + a k * x k - a j * x k - a k * x j := by ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ j : ι, ∑ _k : ι, a j * x j = (Fintype.card ι : ℝ) * ∑ j, a j * x j := by
    simp [Finset.mul_sum]
  have h2 : ∑ _j : ι, ∑ k : ι, a k * x k = (Fintype.card ι : ℝ) * ∑ k, a k * x k := by
    simp
  have h3 : ∑ j : ι, ∑ k : ι, a j * x k = (∑ j, a j) * ∑ k, x k := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have h4 : ∑ j : ι, ∑ k : ι, a k * x j = (∑ k, a k) * ∑ j, x j := by
    simp_rw [← Finset.sum_mul]
    rw [← Finset.mul_sum]
  rw [h1, h2, h3, h4]
  ring

/-- If `x` is a unit-sum Perron eigenvector of `A` and every row of `A` is weakly similarly
ordered to `x` (`x k < x j → A i k ≤ A i j`), then in each row `i` the arithmetic mean of row `i`
is at most `∑ j, A i j * x j = perronRoot A * x i`. -/
theorem IsPerronEigenvector.rowSum_div_card_le {A : Matrix ι ι ℝ} {x : ι → ℝ}
    (hx : IsPerronEigenvector A x) (hx1 : ∑ i, x i = 1)
    (hmono : ∀ i j k, x k < x j → A i k ≤ A i j) (i : ι) :
    (∑ j, A i j) / (Fintype.card ι : ℝ) ≤ ∑ j, A i j * x j ∧
      ∑ j, A i j * x j = perronRoot A * x i := by
  have : Nonempty ι := hx.nonempty
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hAx : ∑ j, A i j * x j = perronRoot A * x i := by
    simpa only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun hx.mulVec_eq i
  refine ⟨(div_le_iff₀ hn).mpr ?_, hAx⟩
  have hnn : 0 ≤ ∑ j : ι, ∑ k : ι, (A i j - A i k) * (x j - x k) :=
    Finset.sum_nonneg fun j _ ↦
      Finset.sum_nonneg fun k _ ↦ mul_sub_nonneg_of_lt_imp_le (hmono i) j k
  rw [chebyshev_double_sum, hx1] at hnn
  linarith

/-- If `x` is a unit-sum Perron eigenvector of `A` and every row of `A` is weakly oppositely
ordered to `x` (`x k < x j → A i j ≤ A i k`), then in each row `i` the weighted sum
`∑ j, A i j * x j = perronRoot A * x i` is at most the arithmetic mean of row `i`. -/
theorem IsPerronEigenvector.le_rowSum_div_card {A : Matrix ι ι ℝ} {x : ι → ℝ}
    (hx : IsPerronEigenvector A x) (hx1 : ∑ i, x i = 1)
    (hanti : ∀ i j k, x k < x j → A i j ≤ A i k) (i : ι) :
    ∑ j, A i j * x j ≤ (∑ j, A i j) / (Fintype.card ι : ℝ) ∧
      ∑ j, A i j * x j = perronRoot A * x i := by
  have : Nonempty ι := hx.nonempty
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hAx : ∑ j, A i j * x j = perronRoot A * x i := by
    simpa only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun hx.mulVec_eq i
  refine ⟨(le_div_iff₀ hn).mpr ?_, hAx⟩
  have hnp : ∑ j : ι, ∑ k : ι, (A i j - A i k) * (x j - x k) ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦
      Finset.sum_nonpos fun k _ ↦ mul_sub_nonpos_of_lt_imp_ge (hanti i) j k
  rw [chebyshev_double_sum, hx1] at hnp
  linarith

/-- Under either uniform similar ordering or uniform opposite ordering of the rows of `A` relative
to a unit-sum Perron eigenvector `x`, equality `(∑ j, A i j) / card ι = ∑ j, A i j * x j =
perronRoot A * x i` holds in every row `i` if and only if either `x` is the uniform vector
`1 / card ι` or every row of `A` is constant. -/
theorem IsPerronEigenvector.forall_rowSum_div_card_eq_iff {A : Matrix ι ι ℝ} {x : ι → ℝ}
    (hx : IsPerronEigenvector A x) (hx1 : ∑ i, x i = 1)
    (hord : (∀ i j k, x k < x j → A i k ≤ A i j) ∨
      (∀ i j k, x k < x j → A i j ≤ A i k)) :
    (∀ i, (∑ j, A i j) / (Fintype.card ι : ℝ) = ∑ j, A i j * x j ∧
        ∑ j, A i j * x j = perronRoot A * x i) ↔
      (∀ i, x i = 1 / (Fintype.card ι : ℝ)) ∨ (∀ i, ∃ c : ℝ, ∀ j, c = A i j) := by
  have hne : Nonempty ι := hx.nonempty
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hAx (i : ι) : ∑ j, A i j * x j = perronRoot A * x i := by
    simpa only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun hx.mulVec_eq i
  constructor
  · intro heq
    have hdbl (i : ι) : ∑ j : ι, ∑ k : ι, (A i j - A i k) * (x j - x k) = 0 := by
      have hi : ∑ j, A i j = (Fintype.card ι : ℝ) * ∑ j, A i j * x j := by
        have := (heq i).1
        rw [div_eq_iff hn.ne'] at this
        linarith
      rw [chebyshev_double_sum, hx1]
      linarith
    have hterm (i j k : ι) : (A i j - A i k) * (x j - x k) = 0 := by
      rcases hord with hmono | hanti
      · have h1 : ∀ l : ι, 0 ≤ ∑ m : ι, (A i l - A i m) * (x l - x m) := fun l ↦
          Finset.sum_nonneg fun m _ ↦ mul_sub_nonneg_of_lt_imp_le (hmono i) l m
        have hj0 : ∑ m : ι, (A i j - A i m) * (x j - x m) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ h1 l).mp (hdbl i) j (Finset.mem_univ j)
        exact (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
          mul_sub_nonneg_of_lt_imp_le (hmono i) j m).mp hj0 k (Finset.mem_univ k)
      · have hneg : ∑ l : ι, ∑ m : ι, -((A i l - A i m) * (x l - x m)) = 0 := by
          simp_rw [Finset.sum_neg_distrib, hdbl i, neg_zero]
        have h1 : ∀ l : ι, 0 ≤ ∑ m : ι, -((A i l - A i m) * (x l - x m)) := fun l ↦
          Finset.sum_nonneg fun m _ ↦ neg_nonneg.mpr (mul_sub_nonpos_of_lt_imp_ge (hanti i) l m)
        have hj0 : ∑ m : ι, -((A i j - A i m) * (x j - x m)) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ h1 l).mp hneg j (Finset.mem_univ j)
        have hk0 : -((A i j - A i k) * (x j - x k)) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
            neg_nonneg.mpr (mul_sub_nonpos_of_lt_imp_ge (hanti i) j m)).mp hj0 k
            (Finset.mem_univ k)
        exact neg_eq_zero.mp hk0
    by_cases hxunif : ∀ i, x i = 1 / (Fintype.card ι : ℝ)
    · exact Or.inl hxunif
    · refine Or.inr ?_
      have hex_ne : ∃ j₀ k₀ : ι, x j₀ ≠ x k₀ := by
        by_contra hconst
        push Not at hconst
        obtain ⟨i₀⟩ := hne
        have hsum : (Fintype.card ι : ℝ) * x i₀ = 1 := by
          calc (Fintype.card ι : ℝ) * x i₀
              = ∑ _j : ι, x i₀ := by simp
            _ = ∑ j : ι, x j := Finset.sum_congr rfl fun j _ ↦ hconst i₀ j
            _ = 1 := hx1
        apply hxunif
        intro i
        rw [hconst i i₀, eq_div_iff hn.ne']
        linarith
      obtain ⟨j₀, k₀, hjk⟩ := hex_ne
      intro i
      have hjk_eq : A i j₀ = A i k₀ :=
        sub_eq_zero.mp ((mul_eq_zero.mp (hterm i j₀ k₀)).resolve_right (sub_ne_zero.mpr hjk))
      refine ⟨A i j₀, fun j ↦ ?_⟩
      by_cases hjj₀ : x j = x j₀
      · have hjk₀ : x j ≠ x k₀ := fun h ↦ hjk (hjj₀.symm.trans h)
        have hj_eq : A i j = A i k₀ :=
          sub_eq_zero.mp ((mul_eq_zero.mp (hterm i j k₀)).resolve_right (sub_ne_zero.mpr hjk₀))
        exact hjk_eq.trans hj_eq.symm
      · have hj_eq : A i j = A i j₀ :=
          sub_eq_zero.mp ((mul_eq_zero.mp (hterm i j j₀)).resolve_right (sub_ne_zero.mpr hjj₀))
        exact hj_eq.symm
  · rintro (hxunif | hrowconst) i
    · refine ⟨?_, hAx i⟩
      simp_rw [hxunif, ← Finset.sum_mul, mul_one_div]
    · obtain ⟨c, hc⟩ := hrowconst i
      refine ⟨?_, hAx i⟩
      have hsumA : (∑ j : ι, A i j) / (Fintype.card ι : ℝ) = c := by
        simp_rw [← hc]
        simp [hn.ne']
      have hsumAx : ∑ j : ι, A i j * x j = c := by
        simp_rw [← hc, ← Finset.mul_sum, hx1, mul_one]
      exact hsumA.trans hsumAx.symm

end Chebyshev

/-! ### 2. Arithmetic-mean bounds for Perron roots over `rowPermutedSet` -/

section RowSumMeanBounds

private theorem isIrreducible_of_pos {ι : Type*} [Finite ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 < A i j) : A.IsIrreducible := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  exact (isIrreducible_iff_forall_hasAccess fun i j ↦ (hA i j).le).mpr
    fun i j ↦ hasAccess_of_pos (hA i j)

private theorem exists_mem_rowPermutedSet_of_mem_shift {ι : Type*} {A B : Matrix ι ι ℝ} {ε : ℝ}
    (hB : B ∈ rowPermutedSet (A + Matrix.of fun _ _ ↦ ε)) :
    ∃ C ∈ rowPermutedSet A, B = C + Matrix.of fun _ _ ↦ ε := by
  rw [mem_rowPermutedSet_iff] at hB
  choose φ hφ using hB
  refine ⟨Matrix.of fun i j ↦ A i (φ i j), ?_, ?_⟩
  · exact mem_rowPermutedSet_iff.mpr fun i ↦ ⟨φ i, fun _ ↦ rfl⟩
  · ext i j
    simpa using hφ i j

variable {ι : Type*} [Fintype ι]

private theorem perronRoot_mono {A B : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hAB : ∀ i j, A i j ≤ B i j) : perronRoot A ≤ perronRoot B := by
  by_cases hne : Nonempty ι
  · obtain ⟨x, hx⟩ := exists_isPerronEigenvector_of_nonneg hA
    have hB : ∀ i j, 0 ≤ B i j := fun i j ↦ (hA i j).trans (hAB i j)
    refine le_perronRoot_of_smul_le_mulVec hB hx.nonneg hx.ne_zero fun i ↦ ?_
    rw [← hx.mulVec_eq]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hAB i j) (hx.nonneg j)
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    obtain rfl : A = B := Matrix.ext fun i ↦ isEmptyElim i
    exact le_rfl

private theorem sInf_le_mean_and_le_sSup_of_pos [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 < A i j) :
    sInf (perronRoot '' rowPermutedSet A) ≤
        (1 / (Fintype.card ι : ℝ)) * ∑ i, ∑ j, A i j ∧
      (1 / (Fintype.card ι : ℝ)) * ∑ i, ∑ j, A i j ≤
        sSup (perronRoot '' rowPermutedSet A) := by
  constructor
  · obtain ⟨C, hCmem, hCmin⟩ := exists_mem_rowPermutedSet_perronRoot_eq_sInf A
    have hCpos : ∀ i j, 0 < C i j := pos_of_mem_rowPermutedSet hA hCmem
    have hCirr : C.IsIrreducible := isIrreducible_of_pos hCpos
    obtain ⟨x, hx, hx1⟩ := exists_isPerronEigenvector_sum_eq_one fun i j ↦ (hCpos i j).le
    have hCmin' : perronRoot C = sInf (perronRoot '' rowPermutedSet C) := by
      rwa [rowPermutedSet_eq_of_mem hCmem]
    have hanti : ∀ i j k, x k < x j → C i j ≤ C i k :=
      fun _ _ _ hlt ↦ ge_of_isIrreducible_perronRoot_eq_sInf_rowPermutedSet hCirr hCmin' hx hlt
    have hrow (i : ι) : perronRoot C * x i ≤ (∑ j, A i j) / (Fintype.card ι : ℝ) := by
      obtain ⟨hle, heq⟩ := hx.le_rowSum_div_card hx1 hanti i
      rw [← sum_row_eq_of_mem_rowPermutedSet hCmem i, ← heq]
      exact hle
    calc sInf (perronRoot '' rowPermutedSet A)
        = perronRoot C := hCmin.symm
      _ = perronRoot C * ∑ i, x i := by rw [hx1, mul_one]
      _ = ∑ i, perronRoot C * x i := Finset.mul_sum _ _ _
      _ ≤ ∑ i, (∑ j, A i j) / (Fintype.card ι : ℝ) := Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (1 / (Fintype.card ι : ℝ)) * ∑ i, ∑ j, A i j := by
          rw [← Finset.sum_div, one_div_mul_eq_div]
  · obtain ⟨C, hCmem, hCmax⟩ := exists_mem_rowPermutedSet_perronRoot_eq_sSup A
    have hCpos : ∀ i j, 0 < C i j := pos_of_mem_rowPermutedSet hA hCmem
    have hCirr : C.IsIrreducible := isIrreducible_of_pos hCpos
    obtain ⟨x, hx, hx1⟩ := exists_isPerronEigenvector_sum_eq_one fun i j ↦ (hCpos i j).le
    have hCmax' : perronRoot C = sSup (perronRoot '' rowPermutedSet C) := by
      rwa [rowPermutedSet_eq_of_mem hCmem]
    have hmono : ∀ i j k, x k < x j → C i k ≤ C i j :=
      fun _ _ _ hlt ↦ le_of_isIrreducible_perronRoot_eq_sSup_rowPermutedSet hCirr hCmax' hx hlt
    have hrow (i : ι) : (∑ j, A i j) / (Fintype.card ι : ℝ) ≤ perronRoot C * x i := by
      obtain ⟨hle, heq⟩ := hx.rowSum_div_card_le hx1 hmono i
      rw [← sum_row_eq_of_mem_rowPermutedSet hCmem i, ← heq]
      exact hle
    calc (1 / (Fintype.card ι : ℝ)) * ∑ i, ∑ j, A i j
        = ∑ i, (∑ j, A i j) / (Fintype.card ι : ℝ) := by
          rw [one_div_mul_eq_div, Finset.sum_div]
      _ ≤ ∑ i, perronRoot C * x i := Finset.sum_le_sum fun i _ ↦ hrow i
      _ = perronRoot C * ∑ i, x i := (Finset.mul_sum _ _ _).symm
      _ = perronRoot C := by rw [hx1, mul_one]
      _ = sSup (perronRoot '' rowPermutedSet A) := hCmax

private theorem mean_add_const [Nonempty ι] (A : Matrix ι ι ℝ) (ε : ℝ) :
    (1 / (Fintype.card ι : ℝ)) * ∑ i, ∑ j, (A + Matrix.of fun _ _ ↦ ε : Matrix ι ι ℝ) i j =
      (1 / (Fintype.card ι : ℝ)) * (∑ i, ∑ j, A i j) + (Fintype.card ι : ℝ) * ε := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change (1 / (Fintype.card ι : ℝ)) * ∑ i, ∑ j, (A i j + ε) = _
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add]
  congr 1
  field_simp [hn]

private theorem le_perronRoot_of_tendsto_shift [Nonempty ι] {C : Matrix ι ι ℝ}
    (hC : ∀ i j, 0 ≤ C i j) {δ : ℕ → ℝ} (hδ : ∀ k, 0 ≤ δ k)
    (hδ0 : Tendsto δ atTop (𝓝 0)) {μ : ℝ}
    (hμ : ∀ k, μ ≤ perronRoot (C + Matrix.of fun _ _ ↦ δ k)) :
    μ ≤ perronRoot C := by
  let B : ℕ → Matrix ι ι ℝ := fun k ↦ C + Matrix.of fun _ _ ↦ δ k
  have hBnn (k : ℕ) (i j : ι) : 0 ≤ B k i j := add_nonneg (hC i j) (hδ k)
  choose w hw hw1 using fun k ↦ exists_isPerronEigenvector_sum_eq_one (hBnn k)
  have heq (k : ℕ) : C *ᵥ w k + (fun _ ↦ δ k) = perronRoot (B k) • w k := by
    have hmul := (hw k).mulVec_eq
    rw [← hmul]
    simp only [B, add_mulVec]
    congr 1
    ext i
    simp [mulVec, dotProduct, ← Finset.mul_sum, hw1 k]
  have hr (k : ℕ) : perronRoot (B k) = ∑ i, (C *ᵥ w k) i + (Fintype.card ι : ℝ) * δ k := by
    have h := congrArg (fun u : ι → ℝ ↦ ∑ i, u i) (heq k)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hw1 k, mul_one] at h
    exact h.symm
  let S : Set (ι → ℝ) := Set.range fun s : StdSimplex ℝ ι ↦ ⇑s.weights
  have hmem (x : ι → ℝ) : x ∈ S ↔ 0 ≤ x ∧ ∑ i, x i = 1 := by
    simp [S, StdSimplex.range_toFun_comp_weights, Pi.le_def]
  have hS : IsCompact S :=
    isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous
  obtain ⟨v, hvS, τ, hτ, hv⟩ :=
    hS.tendsto_subseq fun k ↦ (hmem (w k)).mpr ⟨(hw k).nonneg, hw1 k⟩
  obtain ⟨hv0, hv1⟩ := (hmem v).mp hvS
  have hv_ne : v ≠ 0 := by
    rintro rfl
    simp at hv1
  have hδτ : Tendsto (δ ∘ τ) atTop (𝓝 0) := hδ0.comp hτ.tendsto_atTop
  have hcont : Continuous fun u : ι → ℝ ↦ C *ᵥ u := continuous_const.matrix_mulVec continuous_id
  have hCw : Tendsto (fun k ↦ C *ᵥ w (τ k)) atTop (𝓝 (C *ᵥ v)) := (hcont.tendsto v).comp hv
  let R : ℝ := ∑ i, (C *ᵥ v) i
  have hrτ : Tendsto (fun k ↦ perronRoot (B (τ k))) atTop (𝓝 R) := by
    have hsum : Continuous fun u : ι → ℝ ↦ ∑ i, (C *ᵥ u) i :=
      continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp hcont
    have h := ((hsum.tendsto v).comp hv).add (hδτ.const_mul (Fintype.card ι : ℝ))
    rw [mul_zero, add_zero] at h
    exact h.congr fun k ↦ (hr (τ k)).symm
  have hCv : C *ᵥ v = R • v := by
    have hL : Tendsto (fun k ↦ C *ᵥ w (τ k) + fun _ ↦ δ (τ k)) atTop
        (𝓝 (C *ᵥ v + fun _ ↦ 0)) := hCw.add (tendsto_pi_nhds.mpr fun _ ↦ hδτ)
    have hR : Tendsto (fun k ↦ perronRoot (B (τ k)) • w (τ k)) atTop (𝓝 (R • v)) := hrτ.smul hv
    rw [funext fun k ↦ heq (τ k)] at hL
    have h := tendsto_nhds_unique hL hR
    rwa [← Pi.zero_def, add_zero] at h
  have hμR : μ ≤ R := ge_of_tendsto' hrτ fun k ↦ hμ (τ k)
  exact hμR.trans (le_perronRoot_of_smul_le_mulVec hC hv0 hv_ne hCv.symm.le)

/-- For any entrywise nonnegative real matrix `A` on a nonempty finite index type, the arithmetic
mean `(1 / card ι) * ∑ i, ∑ j, A i j` lies between the minimum and maximum Perron roots over
`rowPermutedSet A`. -/
theorem sInf_perronRoot_rowPermutedSet_le_mean_and_le_sSup [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    sInf (perronRoot '' rowPermutedSet A) ≤
        (1 / (Fintype.card ι : ℝ)) * ∑ i, ∑ j, A i j ∧
      (1 / (Fintype.card ι : ℝ)) * ∑ i, ∑ j, A i j ≤
        sSup (perronRoot '' rowPermutedSet A) := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let ε : ℝ := δ / (Fintype.card ι : ℝ)
    have hε : 0 < ε := div_pos hδ hn
    let Aε : Matrix ι ι ℝ := A + Matrix.of fun _ _ ↦ ε
    have hAε : ∀ i j, 0 < Aε i j := fun i j ↦ add_pos_of_nonneg_of_pos (hA i j) hε
    obtain ⟨B, hBmem, hBmin⟩ := exists_mem_rowPermutedSet_perronRoot_eq_sInf Aε
    obtain ⟨C, hCmem, rfl⟩ := exists_mem_rowPermutedSet_of_mem_shift hBmem
    have hCnn : ∀ i j, 0 ≤ C i j := nonneg_of_mem_rowPermutedSet hA hCmem
    have hCB : perronRoot C ≤ perronRoot (C + Matrix.of fun _ _ ↦ ε) :=
      perronRoot_mono hCnn fun i j ↦ le_add_of_nonneg_right hε.le
    calc sInf (perronRoot '' rowPermutedSet A)
        ≤ perronRoot C := sInf_rowPermutedSet_le_perronRoot hCmem
      _ ≤ perronRoot (C + Matrix.of fun _ _ ↦ ε) := hCB
      _ = sInf (perronRoot '' rowPermutedSet Aε) := hBmin
      _ ≤ (1 / (Fintype.card ι : ℝ)) * ∑ i, ∑ j, Aε i j :=
          (sInf_le_mean_and_le_sSup_of_pos hAε).1
      _ = (1 / (Fintype.card ι : ℝ)) * (∑ i, ∑ j, A i j) + (Fintype.card ι : ℝ) * ε :=
          mean_add_const A ε
      _ = (1 / (Fintype.card ι : ℝ)) * (∑ i, ∑ j, A i j) + δ := by
          simp [ε, mul_div_cancel₀ _ hn.ne']
  · classical
    let μ : ℝ := (1 / (Fintype.card ι : ℝ)) * ∑ i, ∑ j, A i j
    let ε : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
    have hε (m : ℕ) : 0 < ε m := by positivity
    have hex (m : ℕ) : ∃ C ∈ rowPermutedSet A,
        μ ≤ perronRoot (C + Matrix.of fun _ _ ↦ ε m) := by
      let Aε : Matrix ι ι ℝ := A + Matrix.of fun _ _ ↦ ε m
      have hAε : ∀ i j, 0 < Aε i j := fun i j ↦ add_pos_of_nonneg_of_pos (hA i j) (hε m)
      obtain ⟨B, hBmem, hBmax⟩ := exists_mem_rowPermutedSet_perronRoot_eq_sSup Aε
      obtain ⟨C, hCmem, rfl⟩ := exists_mem_rowPermutedSet_of_mem_shift hBmem
      refine ⟨C, hCmem, ?_⟩
      have hpos_ub := (sInf_le_mean_and_le_sSup_of_pos hAε).2
      rw [← hBmax, mean_add_const A (ε m)] at hpos_ub
      have hnn : 0 ≤ (Fintype.card ι : ℝ) * ε m := by positivity
      linarith
    by_contra hnot
    have hev (C : rowPermutedSet A) :
        ∃ N : ℕ, ∀ m ≥ N, ¬ (μ ≤ perronRoot (C.1 + Matrix.of fun _ _ ↦ ε m)) := by
      by_contra hinf
      push Not at hinf
      choose next hnext_ge hnext_le using hinf
      let φ : ℕ → ℕ := fun k ↦ Nat.recOn k (next 0) fun _ prev ↦ next (prev + 1)
      have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
        Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (hnext_ge (φ k + 1))
      have hφ_le (k : ℕ) : μ ≤ perronRoot (C.1 + Matrix.of fun _ _ ↦ ε (φ k)) := by
        cases k with
        | zero => exact hnext_le 0
        | succ k => exact hnext_le (φ k + 1)
      have hεφ0 : Tendsto (ε ∘ φ) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
      have hμC : μ ≤ perronRoot C.1 :=
        le_perronRoot_of_tendsto_shift (nonneg_of_mem_rowPermutedSet hA C.2)
          (fun k ↦ (hε (φ k)).le) hεφ0 hφ_le
      exact hnot (hμC.trans (perronRoot_le_sSup_rowPermutedSet C.2))
    have : Finite (rowPermutedSet A) := rowPermutedSet_finite A
    let _ : Fintype (rowPermutedSet A) := Fintype.ofFinite (rowPermutedSet A)
    choose N hN using hev
    let M : ℕ := Finset.univ.sup N
    obtain ⟨C, hCmem, hCM⟩ := hex M
    exact hN ⟨C, hCmem⟩ M (Finset.le_sup (Finset.mem_univ (⟨C, hCmem⟩ : rowPermutedSet A))) hCM

/-- The minimum Perron root over `rowPermutedSet A` is at most `(1 / card ι) * ∑ i, ∑ j, A i j`
for any entrywise nonnegative real matrix `A` on a nonempty finite index type. -/
theorem sInf_perronRoot_rowPermutedSet_le_mean [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    sInf (perronRoot '' rowPermutedSet A) ≤
      (1 / (Fintype.card ι : ℝ)) * ∑ i, ∑ j, A i j :=
  (sInf_perronRoot_rowPermutedSet_le_mean_and_le_sSup hA).1

/-- The arithmetic mean `(1 / card ι) * ∑ i, ∑ j, A i j` is at most the maximum Perron root over
`rowPermutedSet A` for any entrywise nonnegative real matrix `A` on a nonempty finite index type. -/
theorem mean_le_sSup_perronRoot_rowPermutedSet [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    (1 / (Fintype.card ι : ℝ)) * ∑ i, ∑ j, A i j ≤
      sSup (perronRoot '' rowPermutedSet A) :=
  (sInf_perronRoot_rowPermutedSet_le_mean_and_le_sSup hA).2

end RowSumMeanBounds

end Papers.arxiv_2209_01991
