module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena V. Konstantinova, Artem Kravchuk,
   "Spectrum of the Transposition graph", arXiv:2204.03153, https://arxiv.org/abs/2204.03153,
   DOI: https://doi.org/10.1016/j.laa.2022.08.033. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03153.HookSpectrum

import PaperLib.Combinatorics.Young.HookSum

/-!
# The Third and Fourth Largest Eigenvalues of the Transposition Graph

This module formalizes Section 4 (*"The third and the fourth largest eigenvalues"*,
, `main.tex:264-377`) of Konstantinova and Kravchuk, *"Spectrum of the
Transposition graph"* (`arXiv:2204.03153v1`), under standard Lean axioms:

1. **Two-part partitions `(n - k, k)` and `(n - 2, 2)` (`twoPartPartition`,
   `twoSecondRowPartition`)**: sorted parts `[n - k, k]`, closed-form eigenvalues, step inequality
   (`main.tex:290-291`), Equations  (`main.tex:279-282`) and
    (`main.tex:284-287`), and hook-length Specht dimension `n * (n - 3) / 2`
   (`main.tex:309-313`).
2. **Theorem 4 (, `main.tex:268-314`)**: complete top-three partition ordering
   (`main.tex:303-305`), `distinctEigenvalues_two_transpositionGraph`,
   `eigenvalueMultiplicity_third_transpositionGraph`, and
   `third_largest_eigenvalue_transpositionGraph` for `4 ≤ n`.
3. **Theorem 5 (, `main.tex:323-377`)**: Equations
   (`main.tex:327-330`),  (`main.tex:350-355`),
   (`main.tex:366-370`),  (`main.tex:331-334`), and
   (`main.tex:335-338`), together with `distinctEigenvalues_three_transpositionGraph`,
   `eigenvalueMultiplicity_fourth_transpositionGraph`, and
   `fourth_largest_eigenvalue_transpositionGraph` for `6 < n`.
4. **Sharpness and concrete checks**: collision of `(3, 3)` and `(4, 1, 1)` at `n = 6`
   (`sharpness_fourth_eigenvalue_six`) and explicit top-four spectrum on `transpositionGraph 7`
   (`transpositionGraph_top_four_spectrum_seven`).

## Main declarations

- `twoPartPartition`, `twoSecondRowPartition`, `partitionEigenvalue_twoSecondRowPartition`,
  `partitionEigenvalue_twoPartPartition_succ_lt`,
  `partitionEigenvalue_twoPartPartition_lt_twoSecondRowPartition`,
  `partitionEigenvalue_lt_twoSecondRowPartition_of_three_le_card_parts`,
  `finrank_spechtModule_twoSecondRowPartition`.
- `distinctEigenvalues_two_transpositionGraph`, `eigenvalueMultiplicity_third_transpositionGraph`,
  `third_largest_eigenvalue_transpositionGraph`.
- `partitionEigenvalue_lt_hookPartition_three_of_four_le_card_parts`,
  `partitionEigenvalue_of_card_parts_eq_three`, `two_mul_add_lt_mul_add_mul_of_three_parts`,
  `partitionEigenvalue_lt_fourth_of_card_parts_eq_three`,
  `partitionEigenvalue_lt_fourth_of_card_parts_eq_two`,
  `distinctEigenvalues_three_transpositionGraph`,
  `eigenvalueMultiplicity_fourth_transpositionGraph`,
  `fourth_largest_eigenvalue_transpositionGraph`, `sharpness_fourth_eigenvalue_six`,
  `transpositionGraph_top_four_spectrum_seven`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2204.03153v1`):
- Theorem 4, ,  (`main.tex:268-314`):
  `partitionEigenvalue_twoPartPartition_lt_twoSecondRowPartition`,
  `partitionEigenvalue_lt_twoSecondRowPartition_of_three_le_card_parts`,
  `finrank_spechtModule_twoSecondRowPartition`, `distinctEigenvalues_two_transpositionGraph`,
  `eigenvalueMultiplicity_third_transpositionGraph`,
  `third_largest_eigenvalue_transpositionGraph`.
- Theorem 5, , , ,
  ,  (`main.tex:323-377`):
  `partitionEigenvalue_lt_hookPartition_three_of_four_le_card_parts`,
  `partitionEigenvalue_of_card_parts_eq_three`, `two_mul_add_lt_mul_add_mul_of_three_parts`,
  `partitionEigenvalue_lt_fourth_of_card_parts_eq_three`,
  `partitionEigenvalue_lt_fourth_of_card_parts_eq_two`,
  `distinctEigenvalues_three_transpositionGraph`,
  `eigenvalueMultiplicity_fourth_transpositionGraph`,
  `fourth_largest_eigenvalue_transpositionGraph`.

## Formalization Notes

None in theorem statements; in the prose derivation of
 (`main.tex:297`), substituting $n_k = n/3$ into the decreasing quadratic
bound  reverses direction for $n \ge 12$, whereas  itself
holds unconditionally for all $n \ge 4$ via hook dominance by $(n - 2, 1, 1)$.
-/

public section

namespace Papers.arxiv_2204_03153

open Module SimpleGraph

/-! ### 1. Two-Part Partitions `(n - k, k)` and `(n - 2, 2)` -/

/-- `![n - k, k]` is weakly decreasing when `2 * k ≤ n`. -/
theorem antitone_twoPartRowLens {n k : ℕ} (hkn : 2 * k ≤ n) :
    Antitone (![n - k, k] : Fin 2 → ℕ) := by
  intro i j hij; fin_cases i <;> fin_cases j
  · exact le_rfl
  · simp; omega
  · simp at hij
  · exact le_rfl

/-- The entries of `![n - k, k]` sum to `n` when `2 * k ≤ n`. -/
theorem sum_twoPartRowLens {n k : ℕ} (hkn : 2 * k ≤ n) :
    ∑ i : Fin 2, (![n - k, k] : Fin 2 → ℕ) i = n := by
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; omega

private lemma pos_twoPartRowLens {n k : ℕ} (hk1 : 1 ≤ k) (hkn : 2 * k ≤ n) (i : Fin 2) :
    0 < (![n - k, k] : Fin 2 → ℕ) i := by
  fin_cases i <;> (simp; omega)

/-- The two-part partition `(n - k, k) ⊢ n` for `1 ≤ k` and `2 * k ≤ n`. -/
def twoPartPartition (n k : ℕ) (hk1 : 1 ≤ k) (hkn : 2 * k ≤ n) : n.Partition where
  parts := {n - k, k}
  parts_pos {m} hm := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> omega
  parts_sum := by
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]; omega

/-- Parts multiset `{n - k, k}` of `twoPartPartition n k hk1 hkn`. -/
theorem parts_twoPartPartition (n k : ℕ) (hk1 : 1 ≤ k) (hkn : 2 * k ≤ n) :
    (twoPartPartition n k hk1 hkn).parts = {n - k, k} := by rfl

/-- Agreement of `twoPartPartition n k hk1 hkn` with `mkPartitionOfRowLens ![n - k, k]`. -/
theorem twoPartPartition_eq_mkPartitionOfRowLens (n k : ℕ) (hk1 : 1 ≤ k) (hkn : 2 * k ≤ n) :
    twoPartPartition n k hk1 hkn =
      mkPartitionOfRowLens ![n - k, k] (antitone_twoPartRowLens hkn)
        (sum_twoPartRowLens hkn) := by
  have hsort := sort_parts_mkPartitionOfRowLens_of_pos (![n - k, k]) (antitone_twoPartRowLens hkn)
    (sum_twoPartRowLens hkn) (pos_twoPartRowLens hk1 hkn)
  have hcoe := congrArg (fun l : List ℕ ↦ (l : Multiset ℕ)) hsort
  rw [Multiset.sort_eq] at hcoe
  ext1; rw [parts_twoPartPartition, hcoe]; simp [List.ofFn_succ]; rfl

/-- `twoPartPartition n k hk1 hkn` has `2` parts. -/
@[simp]
theorem card_parts_twoPartPartition (n k : ℕ) (hk1 : 1 ≤ k) (hkn : 2 * k ≤ n) :
    (twoPartPartition n k hk1 hkn).parts.card = 2 := by
  rw [parts_twoPartPartition]; rfl

/-- Decreasingly sorted parts `[n - k, k]` of `twoPartPartition n k hk1 hkn`. -/
theorem sort_parts_twoPartPartition (n k : ℕ) (hk1 : 1 ≤ k) (hkn : 2 * k ≤ n) :
    (twoPartPartition n k hk1 hkn).parts.sort (· ≥ ·) = [n - k, k] := by
  rw [twoPartPartition_eq_mkPartitionOfRowLens,
    sort_parts_mkPartitionOfRowLens_of_pos _ _ _ (pos_twoPartRowLens hk1 hkn)]
  simp [List.ofFn_succ]

/-- Young diagram of `twoPartPartition n k hk1 hkn` as `YoungDiagram.ofRowLensFin ![n - k, k]`. -/
theorem ofPartition_twoPartPartition (n k : ℕ) (hk1 : 1 ≤ k) (hkn : 2 * k ≤ n) :
    YoungDiagram.ofPartition (twoPartPartition n k hk1 hkn) =
      YoungDiagram.ofRowLensFin ![n - k, k] (antitone_twoPartRowLens hkn) := by
  rw [twoPartPartition_eq_mkPartitionOfRowLens, ofPartition_mkPartitionOfRowLens]

/-- First row length `n - k` of `twoPartPartition n k hk1 hkn`. -/
theorem rowLen_twoPartPartition_zero (n k : ℕ) (hk1 : 1 ≤ k) (hkn : 2 * k ≤ n) :
    (YoungDiagram.ofPartition (twoPartPartition n k hk1 hkn)).rowLen 0 = n - k := by
  rw [twoPartPartition_eq_mkPartitionOfRowLens,
    rowLen_mkPartitionOfRowLens_lt _ _ _ (by decide : 0 < 2)]; simp

/-- Second row length `k` of `twoPartPartition n k hk1 hkn`. -/
theorem rowLen_twoPartPartition_one (n k : ℕ) (hk1 : 1 ≤ k) (hkn : 2 * k ≤ n) :
    (YoungDiagram.ofPartition (twoPartPartition n k hk1 hkn)).rowLen 1 = k := by
  rw [twoPartPartition_eq_mkPartitionOfRowLens,
    rowLen_mkPartitionOfRowLens_lt _ _ _ (by decide : 1 < 2)]; simp

/-- At `k = 1`, `twoPartPartition n 1` coincides with `hookPartition n 2`. -/
theorem twoPartPartition_one_eq_hookPartition_two {n : ℕ} (hn : 2 ≤ n) :
    twoPartPartition n 1 (by decide) (by omega) = hookPartition n 2 (by decide) hn := by
  apply Nat.Partition.sort_parts_injective; dsimp only
  rw [sort_parts_twoPartPartition, sort_parts_hookPartition]; simp; omega

/-- Closed-form eigenvalue of `twoPartPartition n k hk1 hkn`. -/
@[simp]
theorem partitionEigenvalue_twoPartPartition (n k : ℕ) (hk1 : 1 ≤ k) (hkn : 2 * k ≤ n) :
    partitionEigenvalue (twoPartPartition n k hk1 hkn) =
      ((n : ℝ) - k) * ((n : ℝ) - k - 1) / 2 + k * (k - 3) / 2 := by
  rw [twoPartPartition_eq_mkPartitionOfRowLens, partitionEigenvalue_mkPartitionOfRowLens,
    Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Fin.val_zero, CharP.cast_eq_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.val_one, Nat.cast_one]
  rw [Nat.cast_sub (by omega : k ≤ n)]; ring

private lemma eq_twoPartPartition_of_card_parts_eq_two {n : ℕ} {μ : n.Partition}
    (hcard : μ.parts.card = 2) :
    ∃ (k : ℕ) (hk1 : 1 ≤ k) (hkn : 2 * k ≤ n),
      (YoungDiagram.ofPartition μ).rowLen 0 = n - k ∧
        (YoungDiagram.ofPartition μ).rowLen 1 = k ∧ μ = twoPartPartition n k hk1 hkn := by
  set D := YoungDiagram.ofPartition μ
  have hcol0 : D.colLen 0 = 2 := by rw [YoungDiagram.colLen_zero_ofPartition, hcard]
  have hk1 : 1 ≤ D.rowLen 1 :=
    YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
  have hsum : D.rowLen 0 + D.rowLen 1 = n := by
    have hc := YoungDiagram.card_eq_sum_range_rowLen D hcol0.le
    rw [YoungDiagram.card_ofPartition, Finset.sum_range_succ, Finset.sum_range_one] at hc
    exact hc.symm
  have hanti : D.rowLen 1 ≤ D.rowLen 0 := D.rowLen_anti 0 1 (by decide)
  have hkn : 2 * D.rowLen 1 ≤ n := by omega
  have hr0 : D.rowLen 0 = n - D.rowLen 1 := by omega
  refine ⟨D.rowLen 1, hk1, hkn, hr0, rfl, Nat.Partition.sort_parts_injective ?_⟩
  dsimp only; rw [sort_parts_twoPartPartition]
  refine List.ext_getElem (by rw [Multiset.length_sort, hcard]; rfl) fun i hi1 hi2 ↦ ?_
  have hi2' : i < 2 := hi2
  have hget := YoungDiagram.rowLen_ofPartition μ i
  rw [List.getD_eq_getElem _ _ hi1] at hget; interval_cases i <;> simp [← hget, D, hr0]

/-- The partition `(n - 2, 2) ⊢ n` for `4 ≤ n`. -/
def twoSecondRowPartition (n : ℕ) (hn : 4 ≤ n) : n.Partition :=
  twoPartPartition n 2 (by omega) (by omega)

/-- Definitional expansion of `twoSecondRowPartition`. -/
theorem twoSecondRowPartition_def (n : ℕ) (hn : 4 ≤ n) :
    twoSecondRowPartition n hn = twoPartPartition n 2 (by omega) (by omega) := by rfl

/-- `twoSecondRowPartition n hn` has `2` parts. -/
@[simp]
theorem card_parts_twoSecondRowPartition (n : ℕ) (hn : 4 ≤ n) :
    (twoSecondRowPartition n hn).parts.card = 2 := by
  rw [twoSecondRowPartition_def, card_parts_twoPartPartition]

/-- Decreasingly sorted parts `[n - 2, 2]` of `twoSecondRowPartition n hn`. -/
theorem sort_parts_twoSecondRowPartition (n : ℕ) (hn : 4 ≤ n) :
    (twoSecondRowPartition n hn).parts.sort (· ≥ ·) = [n - 2, 2] := by
  rw [twoSecondRowPartition_def, sort_parts_twoPartPartition]

/-- Closed-form eigenvalue `((n : ℝ) - 1) * ((n : ℝ) - 4) / 2` of `twoSecondRowPartition n hn`. -/
@[simp]
theorem partitionEigenvalue_twoSecondRowPartition (n : ℕ) (hn : 4 ≤ n) :
    partitionEigenvalue (twoSecondRowPartition n hn) = ((n : ℝ) - 1) * ((n : ℝ) - 4) / 2 := by
  rw [twoSecondRowPartition_def, partitionEigenvalue_twoPartPartition]; push_cast; ring

/-- Step inequality for two-part partitions when `1 ≤ k` and `2 * (k + 1) ≤ n`. -/
theorem partitionEigenvalue_twoPartPartition_succ_lt {n k : ℕ} (hk1 : 1 ≤ k)
    (hkn : 2 * (k + 1) ≤ n) :
    partitionEigenvalue (twoPartPartition n (k + 1) (by omega) hkn) <
      partitionEigenvalue (twoPartPartition n k hk1 (by omega)) := by
  rw [partitionEigenvalue_twoPartPartition, partitionEigenvalue_twoPartPartition]; push_cast
  have hlt : (2 : ℝ) * (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hkn
  nlinarith

/-- Strict decrease of two-part eigenvalues for `4 ≤ n`, `2 < k`, and `2 * k ≤ n`. -/
theorem partitionEigenvalue_twoPartPartition_lt_twoSecondRowPartition {n k : ℕ} (hn : 4 ≤ n)
    (hk2 : 2 < k) (hkn : 2 * k ≤ n) :
    partitionEigenvalue (twoPartPartition n k (by omega) hkn) <
      partitionEigenvalue (twoSecondRowPartition n hn) := by
  rw [partitionEigenvalue_twoPartPartition, partitionEigenvalue_twoSecondRowPartition]
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hknR : (2 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  nlinarith

/-- Every partition `μ : n.Partition` (`4 ≤ n`) with `3 ≤ μ.parts.card` has eigenvalue strictly
less than `partitionEigenvalue (twoSecondRowPartition n hn)`. -/
theorem partitionEigenvalue_lt_twoSecondRowPartition_of_three_le_card_parts {n : ℕ} (hn : 4 ≤ n)
    {μ : n.Partition} (hcard : 3 ≤ μ.parts.card) :
    partitionEigenvalue μ < partitionEigenvalue (twoSecondRowPartition n hn) := by
  have hle := partitionEigenvalue_le_of_le_card_parts μ (by decide : 1 ≤ 3) hcard
  rw [partitionEigenvalue_twoSecondRowPartition]; linarith

/-! ### 2. Hook Lengths and Specht Dimension of `(n - 2, 2)` -/

private lemma colLen_twoSecondRowPartition_zero {n : ℕ} (hn : 4 ≤ n) :
    (YoungDiagram.ofPartition (twoSecondRowPartition n hn)).colLen 0 = 2 := by
  rw [YoungDiagram.colLen_zero_ofPartition, card_parts_twoSecondRowPartition]

private lemma colLen_twoSecondRowPartition_one {n : ℕ} (hn : 4 ≤ n) :
    (YoungDiagram.ofPartition (twoSecondRowPartition n hn)).colLen 1 = 2 := by
  rw [twoSecondRowPartition_def, ofPartition_twoPartPartition, YoungDiagram.colLen_ofRowLensFin]
  rw [Finset.filter_eq_self.mpr (fun i _ ↦ by fin_cases i <;> first | (simp; omega) | simp),
    Finset.card_fin]

private lemma colLen_twoSecondRowPartition_of_ge_two {n : ℕ} (hn : 4 ≤ n) {j : ℕ}
    (hj2 : 2 ≤ j) (hjlt : j < n - 2) :
    (YoungDiagram.ofPartition (twoSecondRowPartition n hn)).colLen j = 1 := by
  rw [twoSecondRowPartition_def, ofPartition_twoPartPartition, YoungDiagram.colLen_ofRowLensFin]
  have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ j < (![n - 2, 2] : Fin 2 → ℕ) i) = {0} := by
    ext i; fin_cases i
    · simp [hjlt]
    · simp; omega
  rw [hfilt, Finset.card_singleton]

/-- Hook length `2` at cell `(1, 0)` of `twoSecondRowPartition n hn`. -/
theorem hookLength_twoSecondRowPartition_one_zero (n : ℕ) (hn : 4 ≤ n) :
    (YoungDiagram.ofPartition (twoSecondRowPartition n hn)).hookLength (1, 0) = 2 := by
  rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    colLen_twoSecondRowPartition_zero, twoSecondRowPartition_def, rowLen_twoPartPartition_one]
  rfl

/-- Hook length `1` at cell `(1, 1)` of `twoSecondRowPartition n hn`. -/
theorem hookLength_twoSecondRowPartition_one_one (n : ℕ) (hn : 4 ≤ n) :
    (YoungDiagram.ofPartition (twoSecondRowPartition n hn)).hookLength (1, 1) = 1 := by
  rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    colLen_twoSecondRowPartition_one, twoSecondRowPartition_def, rowLen_twoPartPartition_one]
  rfl

/-- Hook length `n - 1` at cell `(0, 0)` of `twoSecondRowPartition n hn`. -/
theorem hookLength_twoSecondRowPartition_zero_zero (n : ℕ) (hn : 4 ≤ n) :
    (YoungDiagram.ofPartition (twoSecondRowPartition n hn)).hookLength (0, 0) = n - 1 := by
  rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    colLen_twoSecondRowPartition_zero, twoSecondRowPartition_def, rowLen_twoPartPartition_zero]
  omega

/-- Hook length `n - 2` at cell `(0, 1)` of `twoSecondRowPartition n hn`. -/
theorem hookLength_twoSecondRowPartition_zero_one (n : ℕ) (hn : 4 ≤ n) :
    (YoungDiagram.ofPartition (twoSecondRowPartition n hn)).hookLength (0, 1) = n - 2 := by
  rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    colLen_twoSecondRowPartition_one, twoSecondRowPartition_def, rowLen_twoPartPartition_zero]
  omega

/-- Hook length `n - 2 - j` at cell `(0, j)` (`2 ≤ j < n - 2`) of `twoSecondRowPartition n hn`. -/
theorem hookLength_twoSecondRowPartition_zero_of_ge_two (n : ℕ) (hn : 4 ≤ n) {j : ℕ}
    (hj2 : 2 ≤ j) (hjlt : j < n - 2) :
    (YoungDiagram.ofPartition (twoSecondRowPartition n hn)).hookLength (0, j) = n - 2 - j := by
  rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    colLen_twoSecondRowPartition_of_ge_two hn hj2 hjlt, twoSecondRowPartition_def,
    rowLen_twoPartPartition_zero]; omega

private lemma prod_range_sub_eq_factorial' (m : ℕ) :
    ∏ j ∈ Finset.range m, (m - j) = m.factorial := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ', Nat.sub_zero, Nat.factorial_succ]
    have hcongr : ∏ j ∈ Finset.range r, (r + 1 - (j + 1)) = ∏ j ∈ Finset.range r, (r - j) :=
      Finset.prod_congr rfl fun _ _ ↦ by omega
    rw [hcongr, ih, Nat.mul_comm]

/-- Product `2 * (n - 1) * (n - 2) * (n - 4)!` of all hook lengths in `twoSecondRowPartition`. -/
theorem prod_hookLength_twoSecondRowPartition (n : ℕ) (hn : 4 ≤ n) :
    ∏ c ∈ (YoungDiagram.ofPartition (twoSecondRowPartition n hn)).cells,
      (YoungDiagram.ofPartition (twoSecondRowPartition n hn)).hookLength c =
      2 * (n - 1) * (n - 2) * (n - 4).factorial := by
  set D := YoungDiagram.ofPartition (twoSecondRowPartition n hn)
  have hcol0 : D.colLen 0 = 2 := colLen_twoSecondRowPartition_zero hn
  have hrow0 : D.rowLen 0 = (n - 4) + 2 := by
    dsimp [D]; rw [twoSecondRowPartition_def, rowLen_twoPartPartition_zero]; omega
  have hrow1 : D.rowLen 1 = 2 := by
    dsimp [D]; rw [twoSecondRowPartition_def, rowLen_twoPartPartition_one]
  rw [YoungDiagram.prod_cells_eq_prod_range D hcol0.le, Finset.prod_range_succ,
    Finset.prod_range_one, hrow0, hrow1, Finset.prod_range_succ', Finset.prod_range_succ',
    Finset.prod_range_succ, Finset.prod_range_one]
  have htail : ∏ k ∈ Finset.range (n - 4), D.hookLength (0, k + 1 + 1) = (n - 4).factorial := by
    rw [← prod_range_sub_eq_factorial' (n - 4)]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hklt : k < n - 4 := Finset.mem_range.mp hk
    rw [hookLength_twoSecondRowPartition_zero_of_ge_two n hn (by omega) (by omega)]; omega
  rw [htail, hookLength_twoSecondRowPartition_zero_zero,
    hookLength_twoSecondRowPartition_zero_one, hookLength_twoSecondRowPartition_one_zero,
    hookLength_twoSecondRowPartition_one_one]; ring

private lemma mul_sub_three_div_two_mul_two (n : ℕ) : (n * (n - 3) / 2) * 2 = n * (n - 3) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [show 2 * m * (2 * m - 3) = (m * (2 * m - 3)) * 2 by ring,
      Nat.mul_div_cancel _ (by decide)]
  · rcases m with _ | r
    · simp
    · rw [show 2 * (r + 1) + 1 - 3 = 2 * r by omega,
        show (2 * (r + 1) + 1) * (2 * r) = ((2 * (r + 1) + 1) * r) * 2 by ring,
        Nat.mul_div_cancel _ (by decide)]

/-- Specht module dimension `n * (n - 3) / 2` of `twoSecondRowPartition n hn` (`4 ≤ n`). -/
theorem finrank_spechtModule_twoSecondRowPartition (n : ℕ) (hn : 4 ≤ n) :
    Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) (twoSecondRowPartition n hn)) =
      n * (n - 3) / 2 := by
  have hmul := TauCeti.finrank_spechtModule_mul_prod_hookLength (twoSecondRowPartition n hn)
  rw [prod_hookLength_twoSecondRowPartition] at hmul
  have hpos : 0 < 2 * (n - 1) * (n - 2) * (n - 4).factorial :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega))
      (Nat.factorial_pos _)
  have hrhs :
      (n * (n - 3) / 2) * (2 * (n - 1) * (n - 2) * (n - 4).factorial) = n.factorial := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hdiv := mul_sub_three_div_two_mul_two (4 + m)
    rw [show 4 + m - 3 = m + 1 by omega, show 4 + m = m + 4 by omega] at hdiv
    rw [show 4 + m - 4 = m by omega, show 4 + m - 3 = m + 1 by omega,
      show 4 + m - 2 = m + 2 by omega, show 4 + m - 1 = m + 3 by omega,
      show 4 + m = m + 4 by omega]
    calc ((m + 4) * (m + 1) / 2) * (2 * (m + 3) * (m + 2) * m.factorial)
        = (((m + 4) * (m + 1) / 2) * 2) * (m + 3) * (m + 2) * m.factorial := by ring
      _ = (m + 4) * ((m + 3) * ((m + 2) * ((m + 1) * m.factorial))) := by rw [hdiv]; ring
      _ = (m + 4).factorial := by simp [Nat.factorial_succ]
  exact Nat.mul_right_cancel hpos (hmul.trans hrhs.symm)

/-! ### 3. Third Largest Eigenvalue of $T_n$ -/

private lemma two_le_card_parts_of_ne_indiscrete' {n : ℕ} {μ : n.Partition}
    (hμ : μ ≠ Nat.Partition.indiscrete n) : 2 ≤ μ.parts.card := by
  by_contra hlt
  refine hμ (rowLen_zero_ofPartition_eq_iff_indiscrete.mp ?_)
  have hcol : (YoungDiagram.ofPartition μ).colLen 0 ≤ 1 := by
    rw [YoungDiagram.colLen_zero_ofPartition]; omega
  rw [← YoungDiagram.card_eq_rowLen_of_colLen_le_one hcol, YoungDiagram.card_ofPartition]

/-- Top-three partition ordering (`4 ≤ n`): every partition `μ ⊢ n` distinct from `(n)`,
`(n - 1, 1)`, and `(n - 2, 2)` satisfies `partitionEigenvalue μ < ((n - 1) * (n - 4)) / 2`. -/
theorem partitionEigenvalue_lt_third_of_ne {n : ℕ} (hn : 4 ≤ n) {μ : n.Partition}
    (h1 : μ ≠ Nat.Partition.indiscrete n)
    (h2 : μ ≠ hookPartition n 2 (by decide) (by omega))
    (h3 : μ ≠ twoSecondRowPartition n hn) :
    partitionEigenvalue μ < ((n : ℝ) - 1) * ((n : ℝ) - 4) / 2 := by
  have hge2 : 2 ≤ μ.parts.card := two_le_card_parts_of_ne_indiscrete' h1
  rcases le_or_gt 3 μ.parts.card with hge3 | hlt3
  · rw [← partitionEigenvalue_twoSecondRowPartition n hn]
    exact partitionEigenvalue_lt_twoSecondRowPartition_of_three_le_card_parts hn hge3
  · obtain ⟨k, hk1, hkn, _, _, rfl⟩ :=
      eq_twoPartPartition_of_card_parts_eq_two (μ := μ) (by omega)
    have hk1' : k ≠ 1 := fun h ↦ by
      subst h; exact h2 (twoPartPartition_one_eq_hookPartition_two (by omega))
    have hk2' : k ≠ 2 := fun h ↦ by subst h; exact h3 (twoSecondRowPartition_def n hn).symm
    rw [← partitionEigenvalue_twoSecondRowPartition n hn]
    exact partitionEigenvalue_twoPartPartition_lt_twoSecondRowPartition hn (by omega) hkn

/-- For `4 ≤ n`, `twoSecondRowPartition n hn` is the unique partition with eigenvalue
`((n : ℝ) - 1) * ((n : ℝ) - 4) / 2`. -/
theorem partitionEigenvalue_eq_third_iff {n : ℕ} (hn : 4 ≤ n) {μ : n.Partition} :
    partitionEigenvalue μ = ((n : ℝ) - 1) * ((n : ℝ) - 4) / 2 ↔
      μ = twoSecondRowPartition n hn := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ partitionEigenvalue_twoSecondRowPartition n hn⟩
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  by_contra hne3
  by_cases h1 : μ = Nat.Partition.indiscrete n
  · subst h1; rw [partitionEigenvalue_indiscrete] at heq; nlinarith
  · by_cases h2 : μ = hookPartition n 2 (by decide) (by omega)
    · subst h2; rw [partitionEigenvalue_hookPartition] at heq; push_cast at heq; nlinarith
    · exact (partitionEigenvalue_lt_third_of_ne hn h1 h2 hne3).ne heq

/-- For `4 ≤ n`, the only partitions with eigenvalue strictly greater than
`((n : ℝ) - 1) * ((n : ℝ) - 4) / 2` are `indiscrete n` and `hookPartition n 2`. -/
theorem third_lt_partitionEigenvalue_iff {n : ℕ} (hn : 4 ≤ n) {μ : n.Partition} :
    ((n : ℝ) - 1) * ((n : ℝ) - 4) / 2 < partitionEigenvalue μ ↔
      μ = Nat.Partition.indiscrete n ∨ μ = hookPartition n 2 (by decide) (by omega) := by
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine ⟨fun hgt ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnot; push Not at hnot
    by_cases h3 : μ = twoSecondRowPartition n hn
    · subst h3; rw [partitionEigenvalue_twoSecondRowPartition] at hgt; linarith
    · exact (partitionEigenvalue_lt_third_of_ne hn hnot.1 hnot.2 h3).not_gt hgt
  · rcases h with rfl | rfl
    · rw [partitionEigenvalue_indiscrete]; nlinarith
    · rw [partitionEigenvalue_hookPartition]; push_cast; nlinarith

/-- For `4 ≤ n`, the third largest (`2`-nd distinct) eigenvalue of `transpositionGraph n` is
`((n : ℝ) - 1) * ((n : ℝ) - 4) / 2`. -/
theorem distinctEigenvalues_two_transpositionGraph {n : ℕ} (hn : 4 ≤ n) :
    (transpositionGraph n).distinctEigenvalues[2]? =
      some (((n : ℝ) - 1) * ((n : ℝ) - 4) / 2) := by
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [distinctEigenvalues_getElem?_eq_some_iff]
  refine ⟨partitionEigenvalue_twoSecondRowPartition n hn ▸
    partitionEigenvalue_mem_spectrumMultiset (twoSecondRowPartition n hn), ?_⟩
  have hfilt : (transpositionGraph n).spectrumMultiset.toFinset.filter
      (· > ((n : ℝ) - 1) * ((n : ℝ) - 4) / 2) =
      {(n : ℝ) * ((n : ℝ) - 1) / 2, (n : ℝ) * ((n : ℝ) - 3) / 2} := by
    ext θ; simp only [Finset.mem_filter, Multiset.mem_toFinset, gt_iff_lt, Finset.mem_insert,
      Finset.mem_singleton, mem_spectrumMultiset_transpositionGraph_iff]
    refine ⟨fun ⟨⟨μ, hμ⟩, hgt⟩ ↦ ?_, ?_⟩
    · subst hμ; rcases (third_lt_partitionEigenvalue_iff hn).mp hgt with rfl | rfl
      · exact Or.inl (partitionEigenvalue_indiscrete n)
      · exact Or.inr (by rw [partitionEigenvalue_hookPartition]; ring)
    · rintro (rfl | rfl)
      · exact ⟨⟨Nat.Partition.indiscrete n, partitionEigenvalue_indiscrete n⟩, by nlinarith⟩
      · exact ⟨⟨hookPartition n 2 (by decide) (by omega),
          by rw [partitionEigenvalue_hookPartition]; ring⟩, by nlinarith⟩
  rw [hfilt]; exact Finset.card_pair (by nlinarith)

/-- For `4 ≤ n`, the third largest eigenvalue `((n : ℝ) - 1) * ((n : ℝ) - 4) / 2` of
`transpositionGraph n` has multiplicity `(n * (n - 3) / 2) ^ 2`. -/
theorem eigenvalueMultiplicity_third_transpositionGraph {n : ℕ} (hn : 4 ≤ n) :
    (transpositionGraph n).eigenvalueMultiplicity (((n : ℝ) - 1) * ((n : ℝ) - 4) / 2) =
      (n * (n - 3) / 2) ^ 2 := by
  rw [eigenvalueMultiplicity_transpositionGraph_of_unique (twoSecondRowPartition n hn)
    (partitionEigenvalue_twoSecondRowPartition n hn)
    (fun _ h ↦ (partitionEigenvalue_eq_third_iff hn).mp h),
    finrank_spechtModule_twoSecondRowPartition]

/-- Exact value and multiplicity of the third largest eigenvalue of `transpositionGraph n`
for `4 ≤ n`. -/
theorem third_largest_eigenvalue_transpositionGraph {n : ℕ} (hn : 4 ≤ n) :
    (transpositionGraph n).distinctEigenvalues[2]? = some (((n : ℝ) - 1) * ((n : ℝ) - 4) / 2) ∧
      (transpositionGraph n).eigenvalueMultiplicity (((n : ℝ) - 1) * ((n : ℝ) - 4) / 2) =
        (n * (n - 3) / 2) ^ 2 :=
  ⟨distinctEigenvalues_two_transpositionGraph hn,
    eigenvalueMultiplicity_third_transpositionGraph hn⟩

/-! ### 4. Three-Part and Four-Part Inequalities & Fourth Largest Eigenvalue of $T_n$ -/

/-- Closed-form eigenvalue `(n : ℝ) * ((n : ℝ) - 5) / 2` of `hookPartition n 3` (`3 ≤ n`). -/
theorem partitionEigenvalue_hookPartition_three {n : ℕ} (hn : 3 ≤ n) :
    partitionEigenvalue (hookPartition n 3 (by decide) hn) = (n : ℝ) * ((n : ℝ) - 5) / 2 := by
  rw [partitionEigenvalue_hookPartition]; ring

/-- Specht module dimension `(n - 1) * (n - 2) / 2` of `hookPartition n 3` (`3 ≤ n`). -/
theorem finrank_spechtModule_hookPartition_three {n : ℕ} (hn : 3 ≤ n) :
    Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) (hookPartition n 3 (by decide) hn)) =
      (n - 1) * (n - 2) / 2 := by
  rw [finrank_spechtModule_hookPartition_eq_choose, Nat.choose_two_right, Nat.sub_sub]

/-- Every partition `μ : n.Partition` (`4 ≤ n`, hence in particular for `6 < n`) with
`4 ≤ μ.parts.card` has `partitionEigenvalue μ < partitionEigenvalue (hookPartition n 3 ...)`. -/
theorem partitionEigenvalue_lt_hookPartition_three_of_four_le_card_parts {n : ℕ} (hn : 4 ≤ n)
    {μ : n.Partition} (hcard : 4 ≤ μ.parts.card) :
    partitionEigenvalue μ < partitionEigenvalue (hookPartition n 3 (by decide) (by omega)) := by
  have hle := partitionEigenvalue_le_of_le_card_parts μ (by decide : 1 ≤ 4) hcard
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [partitionEigenvalue_hookPartition_three]; linarith

/-- Explicit three-part eigenvalue formula in terms of row lengths `n₁, n₂, n₃`. -/
theorem partitionEigenvalue_of_card_parts_eq_three {n : ℕ} {μ : n.Partition}
    (hcard : μ.parts.card = 3) :
    let n₁ : ℝ := ((YoungDiagram.ofPartition μ).rowLen 0 : ℝ)
    let n₂ : ℝ := ((YoungDiagram.ofPartition μ).rowLen 1 : ℝ)
    let n₃ : ℝ := ((YoungDiagram.ofPartition μ).rowLen 2 : ℝ)
    partitionEigenvalue μ = n₁ * (n₁ - 1) / 2 + n₂ * (n₂ - 3) / 2 + n₃ * (n₃ - 5) / 2 := by
  dsimp only
  rw [partitionEigenvalue_eq_sum_range μ hcard.le, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]; push_cast; ring

/-- Strict elementary inequality for decreasing positive triples `(n₁, n₂, n₃) ≠ (n - 2, 1, 1)`
summing to `n`: `2 * n₁ + n₂ < n₁ * n₂ + n₃ * (n₁ + n₂)`. -/
theorem two_mul_add_lt_mul_add_mul_of_three_parts {n n₁ n₂ n₃ : ℕ}
    (h12 : n₂ ≤ n₁) (h23 : n₃ ≤ n₂) (h3 : 1 ≤ n₃) (hsum : n₁ + n₂ + n₃ = n)
    (hne : (n₁, n₂, n₃) ≠ (n - 2, 1, 1)) :
    2 * n₁ + n₂ < n₁ * n₂ + n₃ * (n₁ + n₂) := by
  rcases eq_or_lt_of_le h3 with rfl | h3gt
  · have hn2_ne1 : n₂ ≠ 1 := fun h ↦ hne (by subst h; congr 1; omega)
    have hn2_ge2 : 2 ≤ n₂ := by omega
    nlinarith
  · have hn3_ge2 : 2 ≤ n₃ := by omega
    nlinarith

/-- Every three-part partition `μ : n.Partition` (`3 ≤ n`) distinct from `hookPartition n 3`
satisfies `partitionEigenvalue μ < (n : ℝ) * ((n : ℝ) - 5) / 2`. -/
theorem partitionEigenvalue_lt_fourth_of_card_parts_eq_three {n : ℕ} (hn : 3 ≤ n)
    {μ : n.Partition} (hcard : μ.parts.card = 3)
    (hμ : μ ≠ hookPartition n 3 (by decide) hn) :
    partitionEigenvalue μ < (n : ℝ) * ((n : ℝ) - 5) / 2 := by
  set D := YoungDiagram.ofPartition μ
  have hcol0 : D.colLen 0 = 3 := by rw [YoungDiagram.colLen_zero_ofPartition, hcard]
  have h3 : 1 ≤ D.rowLen 2 :=
    YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
  have hsum : D.rowLen 0 + D.rowLen 1 + D.rowLen 2 = n := by
    have hc := YoungDiagram.card_eq_sum_range_rowLen D hcol0.le
    rw [YoungDiagram.card_ofPartition, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at hc; exact hc.symm
  have hne : (D.rowLen 0, D.rowLen 1, D.rowLen 2) ≠ (n - 2, 1, 1) := by
    intro heq
    rcases Prod.mk.inj heq with ⟨hr0, hrest⟩
    rcases Prod.mk.inj hrest with ⟨hr1, hr2⟩
    refine hμ (Nat.Partition.sort_parts_injective ?_)
    dsimp only; rw [sort_parts_hookPartition]
    refine List.ext_getElem (by rw [Multiset.length_sort, hcard]; simp) fun i hi1 hi2 ↦ ?_
    have hi2' : i < 3 := by simpa using hi2
    have hget := YoungDiagram.rowLen_ofPartition μ i
    rw [List.getD_eq_getElem _ _ hi1] at hget
    interval_cases i <;> simp [← hget, D, hr0, hr1, hr2]; omega
  have hineqR : (2 : ℝ) * (D.rowLen 0 : ℝ) + (D.rowLen 1 : ℝ) <
      (D.rowLen 0 : ℝ) * (D.rowLen 1 : ℝ) +
        (D.rowLen 2 : ℝ) * ((D.rowLen 0 : ℝ) + (D.rowLen 1 : ℝ)) := by
    exact_mod_cast two_mul_add_lt_mul_add_mul_of_three_parts
      (D.rowLen_anti 0 1 (by decide)) (D.rowLen_anti 1 2 (by decide)) h3 hsum hne
  have hsumR : (n : ℝ) = (D.rowLen 0 : ℝ) + (D.rowLen 1 : ℝ) + (D.rowLen 2 : ℝ) := by
    exact_mod_cast hsum.symm
  have heval := partitionEigenvalue_of_card_parts_eq_three hcard
  dsimp only at heval; rw [heval, hsumR]; linarith

private lemma two_mul_add_lt_mul_of_two_parts {n n₁ n₂ : ℕ} (hn : 6 < n) (h12 : n₂ ≤ n₁)
    (h2 : 3 ≤ n₂) (hsum : n₁ + n₂ = n) : 2 * n₁ + n₂ < n₁ * n₂ := by
  rcases eq_or_lt_of_le h2 with rfl | h2gt
  · omega
  · have hn2_ge4 : 4 ≤ n₂ := by omega
    nlinarith

/-- Every two-part partition `μ : n.Partition` (`6 < n`) with first row at most `n - 3` satisfies
`partitionEigenvalue μ < (n : ℝ) * ((n : ℝ) - 5) / 2`. -/
theorem partitionEigenvalue_lt_fourth_of_card_parts_eq_two {n : ℕ} (hn : 6 < n)
    {μ : n.Partition} (hcard : μ.parts.card = 2)
    (hrow : (YoungDiagram.ofPartition μ).rowLen 0 ≤ n - 3) :
    partitionEigenvalue μ < (n : ℝ) * ((n : ℝ) - 5) / 2 := by
  obtain ⟨n₂, _, _, hr0, _, rfl⟩ := eq_twoPartPartition_of_card_parts_eq_two hcard
  set n₁ := n - n₂
  have hsum : n₁ + n₂ = n := by omega
  have hineqR : (2 : ℝ) * (n₁ : ℝ) + (n₂ : ℝ) < (n₁ : ℝ) * (n₂ : ℝ) := by
    exact_mod_cast two_mul_add_lt_mul_of_two_parts hn (by omega) (by omega) hsum
  have hsumR : (n : ℝ) = (n₁ : ℝ) + (n₂ : ℝ) := by exact_mod_cast hsum.symm
  rw [partitionEigenvalue_twoPartPartition, show (n : ℝ) - (n₂ : ℝ) = (n₁ : ℝ) by linarith,
    hsumR]; linarith

/-- Top-four partition ordering (`6 < n`): every partition `μ ⊢ n` distinct from `(n)`,
`(n - 1, 1)`, `(n - 2, 2)`, and `(n - 2, 1, 1)` satisfies
`partitionEigenvalue μ < (n : ℝ) * ((n : ℝ) - 5) / 2`. -/
theorem partitionEigenvalue_lt_fourth_of_ne {n : ℕ} (hn : 6 < n) {μ : n.Partition}
    (h1 : μ ≠ Nat.Partition.indiscrete n)
    (h2 : μ ≠ hookPartition n 2 (by decide) (by omega))
    (h3 : μ ≠ twoSecondRowPartition n (by omega))
    (h4 : μ ≠ hookPartition n 3 (by decide) (by omega)) :
    partitionEigenvalue μ < (n : ℝ) * ((n : ℝ) - 5) / 2 := by
  have hge2 : 2 ≤ μ.parts.card := two_le_card_parts_of_ne_indiscrete' h1
  rcases le_or_gt 4 μ.parts.card with hge4 | hlt4
  · rw [← partitionEigenvalue_hookPartition_three (n := n) (by omega)]
    exact partitionEigenvalue_lt_hookPartition_three_of_four_le_card_parts (by omega) hge4
  · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt4) with hcard3 | hlt3
    · exact partitionEigenvalue_lt_fourth_of_card_parts_eq_three (by omega) hcard3 h4
    · have hcard2 : μ.parts.card = 2 := by omega
      obtain ⟨k, _, _, hr0, _, heq⟩ := eq_twoPartPartition_of_card_parts_eq_two hcard2
      have hk1' : k ≠ 1 := fun h ↦ by
        subst h; exact h2 (heq.trans (twoPartPartition_one_eq_hookPartition_two (by omega)))
      have hk2' : k ≠ 2 := fun h ↦ by
        subst h; exact h3 (heq.trans (twoSecondRowPartition_def n (by omega)).symm)
      exact partitionEigenvalue_lt_fourth_of_card_parts_eq_two hn hcard2 (by omega)

/-- For `6 < n`, `hookPartition n 3` is the unique partition with eigenvalue
`(n : ℝ) * ((n : ℝ) - 5) / 2`. -/
theorem partitionEigenvalue_eq_fourth_iff {n : ℕ} (hn : 6 < n) {μ : n.Partition} :
    partitionEigenvalue μ = (n : ℝ) * ((n : ℝ) - 5) / 2 ↔
      μ = hookPartition n 3 (by decide) (by omega) := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ partitionEigenvalue_hookPartition_three (n := n) (by omega)⟩
  have hnR : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  by_contra hne4
  by_cases h1 : μ = Nat.Partition.indiscrete n
  · subst h1; rw [partitionEigenvalue_indiscrete] at heq; nlinarith
  · by_cases h2 : μ = hookPartition n 2 (by decide) (by omega)
    · subst h2; rw [partitionEigenvalue_hookPartition] at heq; push_cast at heq; nlinarith
    · by_cases h3 : μ = twoSecondRowPartition n (by omega)
      · subst h3; rw [partitionEigenvalue_twoSecondRowPartition] at heq; linarith
      · exact (partitionEigenvalue_lt_fourth_of_ne hn h1 h2 h3 hne4).ne heq

/-- For `6 < n`, the only partitions with eigenvalue strictly greater than
`(n : ℝ) * ((n : ℝ) - 5) / 2` are `indiscrete n`, `hookPartition n 2`, and
`twoSecondRowPartition n`. -/
theorem fourth_lt_partitionEigenvalue_iff {n : ℕ} (hn : 6 < n) {μ : n.Partition} :
    (n : ℝ) * ((n : ℝ) - 5) / 2 < partitionEigenvalue μ ↔
      μ = Nat.Partition.indiscrete n ∨
        μ = hookPartition n 2 (by decide) (by omega) ∨
        μ = twoSecondRowPartition n (by omega) := by
  have hnR : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine ⟨fun hgt ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnot; push Not at hnot; rcases hnot with ⟨h1, h2, h3⟩
    by_cases h4 : μ = hookPartition n 3 (by decide) (by omega)
    · subst h4; rw [partitionEigenvalue_hookPartition_three] at hgt; linarith
    · exact (partitionEigenvalue_lt_fourth_of_ne hn h1 h2 h3 h4).not_gt hgt
  · rcases h with rfl | rfl | rfl
    · rw [partitionEigenvalue_indiscrete]; nlinarith
    · rw [partitionEigenvalue_hookPartition]; push_cast; nlinarith
    · rw [partitionEigenvalue_twoSecondRowPartition]; linarith

/-- For `6 < n`, the fourth largest (`3`-rd distinct) eigenvalue of `transpositionGraph n` is
`(n : ℝ) * ((n : ℝ) - 5) / 2`. -/
theorem distinctEigenvalues_three_transpositionGraph {n : ℕ} (hn : 6 < n) :
    (transpositionGraph n).distinctEigenvalues[3]? = some ((n : ℝ) * ((n : ℝ) - 5) / 2) := by
  have hnR : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [distinctEigenvalues_getElem?_eq_some_iff]
  refine ⟨(partitionEigenvalue_hookPartition_three (n := n) (by omega)) ▸
    partitionEigenvalue_mem_spectrumMultiset (hookPartition n 3 (by decide) (by omega)), ?_⟩
  have hfilt : (transpositionGraph n).spectrumMultiset.toFinset.filter
      (· > (n : ℝ) * ((n : ℝ) - 5) / 2) =
      {(n : ℝ) * ((n : ℝ) - 1) / 2, (n : ℝ) * ((n : ℝ) - 3) / 2,
        ((n : ℝ) - 1) * ((n : ℝ) - 4) / 2} := by
    ext θ; simp only [Finset.mem_filter, Multiset.mem_toFinset, gt_iff_lt, Finset.mem_insert,
      Finset.mem_singleton, mem_spectrumMultiset_transpositionGraph_iff]
    refine ⟨fun ⟨⟨μ, hμ⟩, hgt⟩ ↦ ?_, ?_⟩
    · subst hμ; rcases (fourth_lt_partitionEigenvalue_iff hn).mp hgt with rfl | rfl | rfl
      · exact Or.inl (partitionEigenvalue_indiscrete n)
      · exact Or.inr (Or.inl (by rw [partitionEigenvalue_hookPartition]; ring))
      · exact Or.inr (Or.inr (partitionEigenvalue_twoSecondRowPartition n (by omega)))
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨Nat.Partition.indiscrete n, partitionEigenvalue_indiscrete n⟩, by nlinarith⟩
      · exact ⟨⟨hookPartition n 2 (by decide) (by omega),
          by rw [partitionEigenvalue_hookPartition]; ring⟩, by nlinarith⟩
      · exact ⟨⟨twoSecondRowPartition n (by omega),
          partitionEigenvalue_twoSecondRowPartition n (by omega)⟩, by linarith⟩
  rw [hfilt, Finset.card_insert_of_notMem, Finset.card_pair (by nlinarith)]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  push Not; exact ⟨by nlinarith, by nlinarith⟩

/-- For `6 < n`, the fourth largest eigenvalue `(n : ℝ) * ((n : ℝ) - 5) / 2` of
`transpositionGraph n` has multiplicity `((n - 1) * (n - 2) / 2) ^ 2`. -/
theorem eigenvalueMultiplicity_fourth_transpositionGraph {n : ℕ} (hn : 6 < n) :
    (transpositionGraph n).eigenvalueMultiplicity ((n : ℝ) * ((n : ℝ) - 5) / 2) =
      ((n - 1) * (n - 2) / 2) ^ 2 := by
  rw [eigenvalueMultiplicity_transpositionGraph_of_unique
    (hookPartition n 3 (by decide) (by omega))
    (partitionEigenvalue_hookPartition_three (n := n) (by omega))
    (fun _ h ↦ (partitionEigenvalue_eq_fourth_iff hn).mp h),
    finrank_spechtModule_hookPartition_three]

/-- Exact value and multiplicity of the fourth largest eigenvalue of `transpositionGraph n`
for `6 < n`. -/
theorem fourth_largest_eigenvalue_transpositionGraph {n : ℕ} (hn : 6 < n) :
    (transpositionGraph n).distinctEigenvalues[3]? = some ((n : ℝ) * ((n : ℝ) - 5) / 2) ∧
      (transpositionGraph n).eigenvalueMultiplicity ((n : ℝ) * ((n : ℝ) - 5) / 2) =
        ((n - 1) * (n - 2) / 2) ^ 2 :=
  ⟨distinctEigenvalues_three_transpositionGraph hn,
    eigenvalueMultiplicity_fourth_transpositionGraph hn⟩

/-! ### 5. Sharpness at $n = 6$ and Concrete Witness at $n = 7$ -/

/-- Sharpness of `6 < n`: at `n = 6`, the distinct partitions `(3, 3)` (`twoPartPartition 6 3`)
and `(4, 1, 1)` (`hookPartition 6 3`) both have eigenvalue `3`, so the multiplicity of `3` in
`transpositionGraph 6` strictly exceeds `((6 - 1) * (6 - 2) / 2) ^ 2 = 100`. -/
theorem sharpness_fourth_eigenvalue_six :
    partitionEigenvalue (twoPartPartition 6 3 (by decide) (by decide)) = 3 ∧
      partitionEigenvalue (hookPartition 6 3 (by decide) (by decide)) = 3 ∧
      twoPartPartition 6 3 (by decide) (by decide) ≠
        hookPartition 6 3 (by decide) (by decide) ∧
      ((6 - 1) * (6 - 2) / 2) ^ 2 <
        (transpositionGraph 6).eigenvalueMultiplicity ((6 : ℝ) * ((6 : ℝ) - 5) / 2) := by
  let μ₂ := twoPartPartition 6 3 (by decide) (by decide)
  let μ₃ := hookPartition 6 3 (by decide) (by decide)
  have he₂ : partitionEigenvalue μ₂ = 3 := by
    dsimp [μ₂]; rw [partitionEigenvalue_twoPartPartition]; norm_num
  have he₃ : partitionEigenvalue μ₃ = 3 := by
    dsimp [μ₃]; rw [partitionEigenvalue_hookPartition_three]; norm_num
  have hne : μ₂ ≠ μ₃ := fun h ↦ by
    have hc := congrArg (fun ν : Nat.Partition 6 ↦ ν.parts.card) h; simp [μ₂, μ₃] at hc
  refine ⟨he₂, he₃, hne, ?_⟩
  rw [show (6 : ℝ) * ((6 : ℝ) - 5) / 2 = 3 by norm_num, eigenvalueMultiplicity_transpositionGraph]
  have hpos₂ : 0 < Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ₂) := by
    by_contra h0; have hmul := TauCeti.finrank_spechtModule_mul_prod_hookLength μ₂
    rw [Nat.eq_zero_of_not_pos h0, zero_mul] at hmul; exact (Nat.factorial_pos 6).ne hmul
  have hfin₃ : Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ₃) = 10 := by
    dsimp [μ₃]; rw [finrank_spechtModule_hookPartition_three]
  have hsub : ({μ₂, μ₃} : Finset (Nat.Partition 6)) ⊆
      Finset.univ.filter (fun ν : Nat.Partition 6 ↦ partitionEigenvalue ν = 3) := by
    intro ν hν; simp only [Finset.mem_insert, Finset.mem_singleton] at hν
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hν with rfl | rfl <;> assumption
  have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun ν : Nat.Partition 6 ↦ Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) ν) ^ 2)
    hsub fun _ _ _ ↦ Nat.zero_le _
  rw [Finset.sum_pair hne, hfin₃] at hsum_le
  have hsq₂ := Nat.one_le_pow 2 _ hpos₂; omega

/-- Concrete intended-domain witness on `transpositionGraph 7` (`5040` vertices): its four largest
distinct eigenvalues are `21`, `14`, `9`, and `7` with exact multiplicities `1`, `36`, `196`, and
`225`. -/
theorem transpositionGraph_top_four_spectrum_seven :
    (transpositionGraph 7).distinctEigenvalues[0]? = some 21 ∧
      (transpositionGraph 7).eigenvalueMultiplicity 21 = 1 ∧
      (transpositionGraph 7).distinctEigenvalues[1]? = some 14 ∧
      (transpositionGraph 7).eigenvalueMultiplicity 14 = 36 ∧
      (transpositionGraph 7).distinctEigenvalues[2]? = some 9 ∧
      (transpositionGraph 7).eigenvalueMultiplicity 9 = 196 ∧
      (transpositionGraph 7).distinctEigenvalues[3]? = some 7 ∧
      (transpositionGraph 7).eigenvalueMultiplicity 7 = 225 := by
  have h0 := distinctEigenvalues_zero_transpositionGraph 7
  have hm0 := eigenvalueMultiplicity_first_transpositionGraph 7
  have h1 := distinctEigenvalues_one_transpositionGraph (by decide : 2 ≤ 7)
  have hm1 := eigenvalueMultiplicity_second_transpositionGraph (by decide : 2 ≤ 7)
  have h2 := distinctEigenvalues_two_transpositionGraph (by decide : 4 ≤ 7)
  have hm2 := eigenvalueMultiplicity_third_transpositionGraph (by decide : 4 ≤ 7)
  have h3 := distinctEigenvalues_three_transpositionGraph (by decide : 6 < 7)
  have hm3 := eigenvalueMultiplicity_fourth_transpositionGraph (by decide : 6 < 7)
  norm_num at h0 hm0 h1 hm1 h2 hm2 h3 hm3
  exact ⟨h0, hm0, h1, hm1, h2, hm2, h3, hm3⟩

end Papers.arxiv_2204_03153
