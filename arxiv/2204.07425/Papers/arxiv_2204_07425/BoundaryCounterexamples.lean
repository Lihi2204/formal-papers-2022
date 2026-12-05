module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koyo Hayashi, Hiroshi Hirai, Keiya Sakabe,
   "Finding Hall Blockers by Matrix Scaling", arXiv:2204.07425 (v2),
   https://arxiv.org/abs/2204.07425, DOI: https://doi.org/10.1287/moor.2022.0198. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07425.Defs
public import Papers.arxiv_2204_07425.KLReversed
public import Papers.arxiv_2204_07425.GeometricScaling
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Boundary Counterexamples on Canonical Carriers

Compiling genuine-carrier counterexamples witnessing every mathematical discrepancy recorded for
Koyo Hayashi, Hiroshi Hirai, and Keiya Sakabe, *"Finding Hall Blockers by Matrix Scaling"*,
`matrixscaling_rev.tex` (`arXiv:2204.07425v2`). All declarations
are proved under standard Lean axioms.

## Main declarations

- `boundary_cor_certificate_oneByOne`: Section 2.1, Corollary 2.6 (,
  `matrixscaling_rev.tex:580-588`) omits the `m ≥ 2` (`2 ≤ supportCard A`) hypothesis from
  Lemma 2.5 (`matrixscaling_rev.tex:530`), failing on the `1 × 1` matrix `A = [[1]]` with
  `r = c = x = y = (1)`, where `A` is exactly scalable yet `capacity A r c x y ≤ matrixPosMin A`
  and the strict geometric-mean inequality fails.
- `boundary_lem_alternating_col_rev_witness`: Section 2.2, Lemma 2.7(2) (,
  `matrixscaling_rev.tex:649-655`) fails on `M ∈ supportCone A` with a zero column sum;
  `colMargScale c M` leaves `colMarginSlice A c`, satisfies
  `extRelEntropy (colMargScale c M) M = ↑(-Real.log 2) ≠ ⊤ = D(c ‖ Mᵀ 1)`, and fails to
  minimize `extRelEntropy · M` over `colMarginSlice A c`.
- `boundary_thm_bregman_sinkhorn_exact_witness`: Section 2.2, Bregman–Sinkhorn–Knopp theorem
  (`matrixscaling_rev.tex:714-717`) yields an approximate limit in
  `rowMarginSlice A r ∩ colMarginSlice A c`, which fails to be an exact positive diagonal scaling
  of `A` in general.
-/

public section

namespace Papers.arxiv_2204_07425

open Matrix

/-! ### Discrepancy 1: Corollary 2.6 `1 × 1` / `m ≥ 2` boundary -/

/-- Discrepancy 1 (Corollary 2.6, , `matrixscaling_rev.tex:580-588`):
on `Fin 1 × Fin 1` with `A = [[1]]` and `r = c = x = y = (1)`, all standing positivity
assumptions and `∑ i, r i = ∑ j, c j` hold, `supportCard A = 1`, `A` is both approximately and
exactly `(r, c)`-scalable, yet `capacity A r c x y ≤ matrixPosMin A` (`1 ≤ 1`) holds while
`x 0 * y 0 < (∏ i, x i ^ (r i / R)) * ∏ j, y j ^ (c j / C)` fails (`¬ 1 < 1`). -/
theorem boundary_cor_certificate_oneByOne :
    let A : Matrix (Fin 1) (Fin 1) ℝ := of fun _ _ ↦ 1
    let r : Fin 1 → ℝ := fun _ ↦ 1
    let c : Fin 1 → ℝ := fun _ ↦ 1
    let x : Fin 1 → ℝ := fun _ ↦ 1
    let y : Fin 1 → ℝ := fun _ ↦ 1
    (∀ i j, 0 ≤ A i j) ∧ (∀ i, 0 < ∑ j, A i j) ∧ (∀ j, 0 < ∑ i, A i j) ∧
      (∀ i, 0 < r i) ∧ (∀ j, 0 < c j) ∧ ∑ i, r i = ∑ j, c j ∧
      (∀ i, 0 < x i) ∧ (∀ j, 0 < y j) ∧ supportCard A = 1 ∧
      ApproxScalable A r c ∧ ExactScalable A r c ∧
      capacity A r c x y ≤ matrixPosMin A ∧
      ¬ (x 0 * y 0 <
        (∏ i, (x i) ^ (r i / ∑ i', r i')) * ∏ j, (y j) ^ (c j / ∑ j', c j')) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := of fun _ _ ↦ 1
  let r : Fin 1 → ℝ := fun _ ↦ 1
  let c : Fin 1 → ℝ := fun _ ↦ 1
  let x : Fin 1 → ℝ := fun _ ↦ 1
  let y : Fin 1 → ℝ := fun _ ↦ 1
  have hA : ∀ i j, 0 ≤ A i j := fun _ _ ↦ zero_le_one
  have hA_row : ∀ i, 0 < ∑ j, A i j := fun _ ↦ by simp [A]
  have hA_col : ∀ j, 0 < ∑ i, A i j := fun _ ↦ by simp [A]
  have hr : ∀ i, 0 < r i := fun _ ↦ zero_lt_one
  have hc : ∀ j, 0 < c j := fun _ ↦ zero_lt_one
  have hRC : ∑ i, r i = ∑ j, c j := by simp [r, c]
  have hx : ∀ i, 0 < x i := fun _ ↦ zero_lt_one
  have hy : ∀ j, 0 < y j := fun _ ↦ zero_lt_one
  have hsupp : supportCard A = 1 := by
    have huniv : posSupport A = Finset.univ := by
      ext ⟨i, j⟩
      simp [A]
    rw [supportCard_def, huniv, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hA_mem : A ∈ rowMarginSlice A r ∩ colMarginSlice A c := by
    refine mem_rowMarginSlice_inter_colMarginSlice_iff.2 ⟨mem_supportCone_iff.2 ⟨hA, fun _ _ h ↦ h⟩,
      (hasMarginals_def A r c).2 ⟨fun _ ↦ by simp [A, r], fun _ ↦ by simp [A, c]⟩⟩
  have happrox : ApproxScalable A r c := (approxScalable_iff_nonempty_inter hA).2 ⟨A, hA_mem⟩
  have hexact : ExactScalable A r c := by
    refine (exactScalable_iff_exists_scaleMatrix A r c).2 ⟨x, y, hx, hy,
      (hasMarginals_def _ _ _).2 ⟨fun _ ↦ by simp [A, r, x, y], fun _ ↦ by simp [A, c, x, y]⟩⟩
  have hmin : matrixPosMin A = 1 := by
    obtain ⟨i, j, _, heq⟩ := exists_eq_matrixPosMin (A := A) ⟨0, 0, by simp [A]⟩
    rw [← heq]
    rfl
  have hcap : capacity A r c x y ≤ matrixPosMin A := by
    rw [hmin]
    simp [A, r, c, x, y]
  have hnot_lt :
      ¬ (x 0 * y 0 <
        (∏ i, (x i) ^ (r i / ∑ i', r i')) * ∏ j, (y j) ^ (c j / ∑ j', c j')) := by
    simp [r, c, x, y]
  exact ⟨hA, hA_row, hA_col, hr, hc, hRC, hx, hy, hsupp, happrox, hexact, hcap, hnot_lt⟩

/-! ### Discrepancy 2: Lemma 2.7(2) zero-column-sum boundary -/

/-- Discrepancy 2 (Lemma 2.7(2), , `matrixscaling_rev.tex:649-655`):
on `Fin 2 × Fin 2` with all-ones `A > 0` and `c = (1, 1)`, the matrix `M` with first column
`(1, 1)` and second column `(0, 0)` belongs to `supportCone A` and satisfies all standing
positivity assumptions, yet `colMargScale c M` does not lie in `colMarginSlice A c`,
`extRelEntropy (colMargScale c M) M = ↑(-Real.log 2) ≠ ⊤ = klDivWithTop c (fun j ↦ ∑ i, M i j)`,
and `extRelEntropy (colMargScale c M) M` does not attain the minimum of `extRelEntropy · M`
over `colMarginSlice A c`. -/
theorem boundary_lem_alternating_col_rev_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := of fun _ _ ↦ 1
    let c : Fin 2 → ℝ := fun _ ↦ 1
    let M : Matrix (Fin 2) (Fin 2) ℝ := of fun _ j ↦ if j = 0 then 1 else 0
    (∀ i j, 0 ≤ A i j) ∧ (∀ i, 0 < ∑ j, A i j) ∧ (∀ j, 0 < ∑ i, A i j) ∧ (∀ j, 0 < c j) ∧
      M ∈ supportCone A ∧ colMargScale c M ∉ colMarginSlice A c ∧
      extRelEntropy (colMargScale c M) M = ↑(-Real.log 2) ∧
      InformationTheory.klDivWithTop c (fun j ↦ ∑ i, M i j) = ⊤ ∧
      extRelEntropy (colMargScale c M) M ≠ InformationTheory.klDivWithTop c (fun j ↦ ∑ i, M i j) ∧
      ¬ IsLeast ((fun N ↦ extRelEntropy N M) '' colMarginSlice A c)
        (extRelEntropy (colMargScale c M) M) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := of fun _ _ ↦ 1
  let c : Fin 2 → ℝ := fun _ ↦ 1
  let M : Matrix (Fin 2) (Fin 2) ℝ := of fun _ j ↦ if j = 0 then 1 else 0
  have hA : ∀ i j, 0 ≤ A i j := fun _ _ ↦ zero_le_one
  have hA_row : ∀ i, 0 < ∑ j, A i j := fun _ ↦ by simp [A]
  have hA_col : ∀ j, 0 < ∑ i, A i j := fun _ ↦ by simp [A]
  have hc : ∀ j, 0 < c j := fun _ ↦ zero_lt_one
  have hM : M ∈ supportCone A := by
    refine mem_supportCone_iff.2 ⟨fun _ j ↦ ?_, fun _ _ h ↦ ?_⟩
    · simp only [M, of_apply]; split_ifs <;> norm_num
    · simp only [A, of_apply] at h; norm_num at h
  have hnot_mem : colMargScale c M ∉ colMarginSlice A c := fun hmem ↦ by
    have hcol1 := (mem_colMarginSlice_iff.1 hmem).2 1
    simp [M, c] at hcol1
  have hext : extRelEntropy (colMargScale c M) M = ↑(-Real.log 2) := by
    have hsupp : ∀ i j : Fin 2, M i j = 0 → colMargScale c M i j = 0 := fun i j hz ↦ by
      rw [colMargScale_apply, hz, mul_zero, ite_self]
    rw [extRelEntropy_eq_relEntropy hsupp, WithTop.coe_inj, relEntropy_def]
    simp only [M, c, Fin.sum_univ_two, Fin.isValue, colMargScale_apply, of_apply, ↓reduceIte,
      Fin.one_eq_zero_iff]
    norm_num; rw [one_div, Real.log_inv]; ring
  have htop : InformationTheory.klDivWithTop c (fun j ↦ ∑ i, M i j) = ⊤ :=
    (InformationTheory.klDivWithTop_eq_top_iff _ _).2 ⟨1, one_ne_zero, by simp [M]⟩
  have hne : extRelEntropy (colMargScale c M) M ≠
      InformationTheory.klDivWithTop c (fun j ↦ ∑ i, M i j) := by
    rw [hext, htop]
    exact WithTop.coe_ne_top
  have hnot_least :
      ¬ IsLeast ((fun N ↦ extRelEntropy N M) '' colMarginSlice A c)
        (extRelEntropy (colMargScale c M) M) := by
    intro hleast
    have hpos := (alternating_col_min_rev_iff hA hA_col hc hM).1 hleast 1
    simp [M] at hpos
  exact ⟨hA, hA_row, hA_col, hc, hM, hnot_mem, hext, htop, hne, hnot_least⟩

/-! ### Discrepancy 3: Bregman–Sinkhorn–Knopp approximate vs. exact scaling -/

/-- Discrepancy 3 (Bregman–Sinkhorn–Knopp theorem, `matrixscaling_rev.tex:714-717`,
`arXiv:2204.07425v2`): the upper triangular matrix `A = [[1, 1], [0, 1]]` with `r = c = (1, 1)`
satisfies all standing positivity assumptions and is `ApproxScalable A r c`, yet
`(sinkhornLimit A r c).1` (which belongs to `rowMarginSlice A r ∩ colMarginSlice A c` and
coincides with `(sinkhornLimit A r c).2`) admits no exact positive diagonal scaling
`u i * A i j * v j`. -/
theorem boundary_thm_bregman_sinkhorn_exact_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := of fun i j ↦ if i ≤ j then 1 else 0
    let r : Fin 2 → ℝ := fun _ ↦ 1
    let c : Fin 2 → ℝ := fun _ ↦ 1
    (∀ i j, 0 ≤ A i j) ∧ (∀ i, 0 < ∑ j, A i j) ∧ (∀ j, 0 < ∑ i, A i j) ∧
      (∀ i, 0 < r i) ∧ (∀ j, 0 < c j) ∧ ApproxScalable A r c ∧
      (sinkhornLimit A r c).1 = (sinkhornLimit A r c).2 ∧
      (sinkhornLimit A r c).1 ∈ rowMarginSlice A r ∩ colMarginSlice A c ∧
      ¬ ∃ (u v : Fin 2 → ℝ), (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
        IsDiagonalScaling (sinkhornLimit A r c).1 A u v := by
  obtain ⟨hA, hA_row, hA_col, hr, hc, happrox, hnot_exact⟩ :=
    approxScalable_not_exact_sinkhornLimit_fin_two
  obtain ⟨heq, hmem, _⟩ := bregman_sinkhorn_knopp_approx hA hA_row hA_col hr hc happrox
  exact ⟨hA, hA_row, hA_col, hr, hc, happrox, heq, hmem, hnot_exact⟩

end Papers.arxiv_2204_07425
