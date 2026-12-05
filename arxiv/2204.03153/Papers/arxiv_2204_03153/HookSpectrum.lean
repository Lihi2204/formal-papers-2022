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

public import Papers.arxiv_2204_03153.PartitionBounds

import PaperLib.Combinatorics.Young.HookSum
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes

/-!
# Hook Partitions, Dominance Bounds, and Kalpakis–Yesha Spectrum Bounds

This module formalizes hook partitions $(n - k + 1, 1 \times (k - 1)) \vdash n$, dominance and
first-row upper bounds on partition eigenvalues, and Theorem 1 of Konstantinova and Kravchuk,
*"Spectrum of the Transposition graph"* (`arXiv:2204.03153v1`):

1. **Hook partitions (`hookPartition`)**: construction of $(n - k + 1, 1 \times (k - 1)) \vdash n$
   for $1 \le k \le n$, identification of $k = 1, 2$ with `Nat.Partition.indiscrete` and
   `TauCeti.Nat.Partition.singletonSecondRow`, eigenvalue $\frac{n(n - 2k + 1)}{2}$, and Specht
   dimension $\binom{n-1}{k-1} = \frac{n!}{n (n - k)! (k - 1)!}$.
2. **Hook dominance & first-row bounds**: dominance of `hookPartition n r` over partitions with
   $\ge r$ parts, the sharp bound $2 \lambda_\mu \le n(n - 3) - 4$ when $\mathrm{rowLen}(0) \le
   n - 2$, and uniqueness of $(n)$ and $(n - 1, 1)$ for the top two eigenvalues of $T_n$.
3. **Kalpakis–Yesha Spectrum Theorem**: integrality of $T_n$, top two distinct
   eigenvalues $\frac{n(n-1)}{2}$ (multiplicity $1$) and $\frac{n(n-3)}{2}$ (multiplicity
   $(n - 1)^2$), and hook eigenvalues $\frac{n(n - 2k + 1)}{2}$ ($3 \le k \le n$).

## Main declarations

- `hookPartition`, `card_parts_hookPartition`, `sort_parts_hookPartition`,
  `hookPartition_one_eq_indiscrete`, `hookPartition_two_eq_singletonSecondRow`,
  `partitionEigenvalueInt_hookPartition`, `partitionEigenvalue_hookPartition`,
  `finrank_spechtModule_hookPartition_eq_choose`,
  `finrank_spechtModule_hookPartition_eq_div_factorial`.
- `dominates_hookPartition_of_le_card_parts`, `partitionEigenvalue_le_of_le_card_parts`,
  `partitionEigenvalue_eq_top_iff`, `two_mul_partitionEigenvalueInt_le_of_rowLen_zero_le`,
  `partitionEigenvalue_lt_second_of_rowLen_zero_le`, `partitionEigenvalue_lt_second_of_ne`,
  `partitionEigenvalue_eq_second_iff`, `second_lt_partitionEigenvalue_iff`.
- `distinctEigenvalues_zero_transpositionGraph`,
  `eigenvalueMultiplicity_first_transpositionGraph`,
  `distinctEigenvalues_one_transpositionGraph`,
  `eigenvalueMultiplicity_second_transpositionGraph`,
  `hook_eigenvalue_mem_and_multiplicity_ge`, `kalpakis_yesha_transposition_spectrum`,
  `erratum_kalpakis_yesha_unbound_index_counterexample`,
  `kalpakis_yesha_transposition_spectrum_four`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2204.03153v1`):
-  (`main.tex:92-93`): `distinctEigenvalues_zero_transpositionGraph`,
  `eigenvalueMultiplicity_first_transpositionGraph`, `distinctEigenvalues_one_transpositionGraph`,
  `eigenvalueMultiplicity_second_transpositionGraph`, `hook_eigenvalue_mem_and_multiplicity_ge`,
  `kalpakis_yesha_transposition_spectrum`.

## Formalization Notes

In `main.tex:92` (, `arXiv:2204.03153v1`), the hook multiplicity lower bound is
printed with an unbound index $i$ as $\frac{n!}{n(n-k)!(k-i)!}$ instead of
$\frac{n!}{n(n-k)!(k-1)!}$; `erratum_kalpakis_yesha_unbound_index_counterexample` refutes $i = 2$
on $T_3$ at $k = 3$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2204_03153

open Module SimpleGraph

/-! ### 1. Hook Partitions $(n - k + 1, 1 \times (k - 1)) \vdash n$ -/

/-- Row-length sequence on `Fin k` for $(n - k + 1, 1 \times (k - 1))$. -/
def hookRowLens (n k : ℕ) (i : Fin k) : ℕ :=
  if (i : ℕ) = 0 then n - k + 1 else 1

/-- Definitional expansion of `hookRowLens`. -/
theorem hookRowLens_def (n k : ℕ) :
    hookRowLens n k = fun i : Fin k ↦ if (i : ℕ) = 0 then n - k + 1 else 1 := by rfl

/-- Evaluation of `hookRowLens` at `i : Fin k`. -/
@[simp, grind =]
theorem hookRowLens_apply (n k : ℕ) (i : Fin k) :
    hookRowLens n k i = if (i : ℕ) = 0 then n - k + 1 else 1 := by rfl

/-- `hookRowLens n k` is weakly decreasing on `Fin k`. -/
theorem antitone_hookRowLens (n k : ℕ) : Antitone (hookRowLens n k) := by
  intro i j hij; simp only [hookRowLens_apply]
  by_cases hj : (j : ℕ) = 0
  · simp [Nat.eq_zero_of_le_zero ((Fin.le_def.mp hij).trans hj.le), hj]
  · split_ifs <;> omega

/-- For `1 ≤ k ≤ n`, the entries of `hookRowLens n k` sum to `n`. -/
theorem sum_hookRowLens {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∑ i : Fin k, hookRowLens n k i = n := by
  rcases k with _ | m
  · omega
  · rw [Fin.sum_univ_succ]
    simp only [hookRowLens_apply, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega

private lemma hookRowLens_pos (n k : ℕ) (i : Fin k) : 0 < hookRowLens n k i := by
  simp only [hookRowLens_apply]; split_ifs <;> omega

/-- The **hook partition** $(n - k + 1, 1 \times (k - 1)) \vdash n$ for $1 \le k \le n$. -/
def hookPartition (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) : n.Partition :=
  mkPartitionOfRowLens (hookRowLens n k) (antitone_hookRowLens n k) (sum_hookRowLens hk1 hkn)

/-- Definitional expansion of `hookPartition`. -/
theorem hookPartition_def (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    hookPartition n k hk1 hkn =
      mkPartitionOfRowLens (hookRowLens n k) (antitone_hookRowLens n k)
        (sum_hookRowLens hk1 hkn) := by rfl

/-- Young diagram of `hookPartition n k hk1 hkn` as `YoungDiagram.ofRowLensFin`. -/
theorem ofPartition_hookPartition (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    YoungDiagram.ofPartition (hookPartition n k hk1 hkn) =
      YoungDiagram.ofRowLensFin (hookRowLens n k) (antitone_hookRowLens n k) := by
  rw [hookPartition_def, ofPartition_mkPartitionOfRowLens]

/-- First row length (`i = 0`) of `hookPartition n k hk1 hkn`. -/
theorem rowLen_hookPartition_zero (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (YoungDiagram.ofPartition (hookPartition n k hk1 hkn)).rowLen 0 = n - k + 1 := by
  rw [hookPartition_def, rowLen_mkPartitionOfRowLens_lt _ _ _ hk1]; simp

/-- Row length of `hookPartition n k hk1 hkn` at `0 < i < k` equals `1`. -/
theorem rowLen_hookPartition_of_lt {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {i : ℕ}
    (hi0 : 0 < i) (hik : i < k) :
    (YoungDiagram.ofPartition (hookPartition n k hk1 hkn)).rowLen i = 1 := by
  rw [hookPartition_def, rowLen_mkPartitionOfRowLens_lt _ _ _ hik]; simp [hi0.ne']

/-- Row length of `hookPartition n k hk1 hkn` vanishes for `k ≤ i`. -/
theorem rowLen_hookPartition_of_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {i : ℕ} (hik : k ≤ i) :
    (YoungDiagram.ofPartition (hookPartition n k hk1 hkn)).rowLen i = 0 := by
  rw [hookPartition_def, rowLen_mkPartitionOfRowLens_ge _ _ _ hik]

/-- `hookPartition n k hk1 hkn` has `k` parts. -/
@[simp]
theorem card_parts_hookPartition (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (hookPartition n k hk1 hkn).parts.card = k :=
  hookPartition_def n k hk1 hkn ▸
    card_parts_mkPartitionOfRowLens_of_pos _ _ _ (hookRowLens_pos n k)

/-- Decreasingly sorted parts list `(n - k + 1) :: List.replicate (k - 1) 1` of `hookPartition`.
-/
theorem sort_parts_hookPartition (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (hookPartition n k hk1 hkn).parts.sort (· ≥ ·) =
      (n - k + 1) :: List.replicate (k - 1) 1 := by
  rw [hookPartition_def, sort_parts_mkPartitionOfRowLens_of_pos _ _ _ (hookRowLens_pos n k)]
  rcases k with _ | m
  · omega
  · rw [List.ofFn_succ]
    simp only [hookRowLens_apply, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero]
    exact congrArg _ (List.ext_getElem (by simp) fun _ _ _ ↦ by simp)

private lemma sum_range_rowLen_ofPartition_le {n : ℕ} (μ : n.Partition) (m : ℕ) :
    ∑ i ∈ Finset.range m, (YoungDiagram.ofPartition μ).rowLen i ≤ n := by
  rw [YoungDiagram.sum_range_rowLen_eq_card_filter_fst]
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
    (YoungDiagram.card_ofPartition μ)

private lemma rowLen_ofPartition_le_card {n : ℕ} (μ : n.Partition) (i : ℕ) :
    (YoungDiagram.ofPartition μ).rowLen i ≤ n := by
  have hle := sum_range_rowLen_ofPartition_le μ (i + 1)
  rw [Finset.sum_range_succ] at hle; omega

/-- A partition `μ : n.Partition` has first row `n` iff `μ = Nat.Partition.indiscrete n`. -/
theorem rowLen_zero_ofPartition_eq_iff_indiscrete {n : ℕ} {μ : n.Partition} :
    (YoungDiagram.ofPartition μ).rowLen 0 = n ↔ μ = Nat.Partition.indiscrete n := by
  have hind0 : (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)).rowLen 0 = n := by
    rw [← YoungDiagram.card_eq_rowLen_of_colLen_le_one
      (YoungDiagram.colLen_ofPartition_indiscrete_le_one n), YoungDiagram.card_ofPartition]
  refine ⟨fun h0 ↦ Nat.Partition.Dominates.antisymm ?_ (Nat.Partition.indiscrete_dominates μ),
    fun h ↦ h ▸ hind0⟩
  rw [← YoungDiagram.dominates_ofPartition_iff, YoungDiagram.dominates_iff]
  rintro (_ | m)
  · simp
  · have hge : n ≤ ∑ i ∈ Finset.range (m + 1), (YoungDiagram.ofPartition μ).rowLen i := by
      rw [Finset.sum_range_succ', h0]; omega
    exact (sum_range_rowLen_ofPartition_le (Nat.Partition.indiscrete n) (m + 1)).trans hge

/-- At `k = 1`, `hookPartition n 1` coincides with `Nat.Partition.indiscrete n`. -/
theorem hookPartition_one_eq_indiscrete (n : ℕ) (hn : 1 ≤ n) (hk1 : 1 ≤ 1 := le_rfl) :
    hookPartition n 1 hk1 hn = Nat.Partition.indiscrete n :=
  rowLen_zero_ofPartition_eq_iff_indiscrete.mp (by rw [rowLen_hookPartition_zero]; omega)

/-- At `k = 2` on `m + 2`, `hookPartition (m + 2) 2 = TauCeti.Nat.Partition.singletonSecondRow m`.
-/
theorem hookPartition_two_eq_singletonSecondRow (m : ℕ) (hk1 : 1 ≤ 2 := by decide)
    (hkn : 2 ≤ m + 2 := Nat.le_add_left 2 m) :
    hookPartition (m + 2) 2 hk1 hkn = TauCeti.Nat.Partition.singletonSecondRow m := by
  apply Nat.Partition.sort_parts_injective; dsimp only
  rw [sort_parts_hookPartition, TauCeti.Nat.Partition.sort_parts_singletonSecondRow]; simp

private lemma sum_fin_neg_two_mul_succ (m : ℕ) :
    ∑ j : Fin m, (-2 * ((j : ℤ) + 1)) = -(m : ℤ) * ((m : ℤ) + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ -2 * ((j : ℤ) + 1)) m]
  induction m with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Twice the integer eigenvalue of `hookPartition n k hk1 hkn` equals `n * (n - 2 * k + 1)`. -/
theorem two_mul_partitionEigenvalueInt_hookPartition (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    2 * partitionEigenvalueInt (hookPartition n k hk1 hkn) =
      (n : ℤ) * ((n : ℤ) - 2 * (k : ℤ) + 1) := by
  rw [hookPartition_def, two_mul_partitionEigenvalueInt_mkPartitionOfRowLens]
  rcases k with _ | m
  · omega
  · rw [Fin.sum_univ_succ]
    have h0 : hookRowLens n (m + 1) 0 = n - m := by
      simp only [hookRowLens_apply, Fin.val_zero, ↓reduceIte]; omega
    have htail : ∑ i : Fin m, (hookRowLens n (m + 1) i.succ : ℤ) *
          ((hookRowLens n (m + 1) i.succ : ℤ) - 1 - 2 * ((i.succ : ℕ) : ℤ)) =
        ∑ i : Fin m, (-2 * ((i : ℤ) + 1)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [hookRowLens_apply, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]; push_cast; ring
    rw [h0, Fin.val_zero, htail, sum_fin_neg_two_mul_succ, Int.ofNat_sub (by omega : m ≤ n)]
    push_cast; ring

/-- Closed-form integer eigenvalue of `hookPartition n k hk1 hkn`. -/
theorem partitionEigenvalueInt_hookPartition (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    partitionEigenvalueInt (hookPartition n k hk1 hkn) =
      (n : ℤ) * ((n : ℤ) - 2 * (k : ℤ) + 1) / 2 := by
  rw [← two_mul_partitionEigenvalueInt_hookPartition n k hk1 hkn]
  exact (Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)).symm

/-- Closed-form real eigenvalue $\frac{n(n - 2k + 1)}{2}$ of `hookPartition n k hk1 hkn`. -/
@[simp]
theorem partitionEigenvalue_hookPartition (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    partitionEigenvalue (hookPartition n k hk1 hkn) =
      (n : ℝ) * ((n : ℝ) - 2 * (k : ℝ) + 1) / 2 := by
  have h2 := congrArg (Int.cast (R := ℝ))
    (two_mul_partitionEigenvalueInt_hookPartition n k hk1 hkn)
  push_cast at h2; rw [coe_partitionEigenvalueInt] at h2; linarith

private lemma prod_range_sub_eq_factorial (m : ℕ) :
    ∏ j ∈ Finset.range m, (m - j) = m.factorial := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ', Nat.sub_zero, Nat.factorial_succ]
    have hcongr : ∏ j ∈ Finset.range r, (r + 1 - (j + 1)) = ∏ j ∈ Finset.range r, (r - j) :=
      Finset.prod_congr rfl fun _ _ ↦ by omega
    rw [hcongr, ih, Nat.mul_comm]

private lemma colLen_hookPartition_zero {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (YoungDiagram.ofPartition (hookPartition n k hk1 hkn)).colLen 0 = k := by
  rw [YoungDiagram.colLen_zero_ofPartition, card_parts_hookPartition]

private lemma colLen_hookPartition_succ {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {j : ℕ}
    (hj : j < n - k) :
    (YoungDiagram.ofPartition (hookPartition n k hk1 hkn)).colLen (j + 1) = 1 := by
  rw [ofPartition_hookPartition, YoungDiagram.colLen_ofRowLensFin]
  have hfilt : Finset.univ.filter (fun i : Fin k ↦ j + 1 < hookRowLens n k i) = {⟨0, hk1⟩} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      hookRowLens_apply, Fin.ext_iff]
    by_cases hi : (i : ℕ) = 0
    · simp [hi, hj]
    · simp [hi]
  rw [hfilt, Finset.card_singleton]

/-- Product of all hook lengths in `hookPartition n k hk1 hkn`: $n (n - k)! (k - 1)!$. -/
theorem prod_hookLength_hookPartition (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∏ c ∈ (YoungDiagram.ofPartition (hookPartition n k hk1 hkn)).cells,
      (YoungDiagram.ofPartition (hookPartition n k hk1 hkn)).hookLength c =
      n * (n - k).factorial * (k - 1).factorial := by
  rcases k with _ | m
  · omega
  · set D := YoungDiagram.ofPartition (hookPartition n (m + 1) hk1 hkn)
    have hcol0 : D.colLen 0 = m + 1 := colLen_hookPartition_zero hk1 hkn
    have hrow0 : D.rowLen 0 = (n - (m + 1)) + 1 := rowLen_hookPartition_zero n (m + 1) hk1 hkn
    rw [YoungDiagram.prod_cells_eq_prod_range D hcol0.le, Finset.prod_range_succ']
    have hprod_row0 :
        ∏ j ∈ Finset.range (D.rowLen 0), D.hookLength (0, j) = n * (n - (m + 1)).factorial := by
      rw [hrow0, Finset.prod_range_succ']
      have h00 : D.hookLength (0, 0) = n := by
        rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def]
        simp only [hrow0, hcol0]; omega
      have h0j : ∏ j ∈ Finset.range (n - (m + 1)), D.hookLength (0, j + 1) =
          ∏ j ∈ Finset.range (n - (m + 1)), (n - (m + 1) - j) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj' : j < n - (m + 1) := Finset.mem_range.mp hj
        have hc1 : D.colLen (j + 1) = 1 := colLen_hookPartition_succ hk1 hkn hj'
        rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def]
        simp only [hrow0, hc1]; omega
      rw [h00, h0j, prod_range_sub_eq_factorial, Nat.mul_comm]
    have hprod_legs :
        ∏ i ∈ Finset.range m, ∏ j ∈ Finset.range (D.rowLen (i + 1)), D.hookLength (i + 1, j) =
          m.factorial := by
      have hcongr :
          ∏ i ∈ Finset.range m, ∏ j ∈ Finset.range (D.rowLen (i + 1)), D.hookLength (i + 1, j) =
            ∏ i ∈ Finset.range m, (m - i) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hi' : i < m := Finset.mem_range.mp hi
        have hri : D.rowLen (i + 1) = 1 :=
          rowLen_hookPartition_of_lt hk1 hkn (Nat.succ_pos i) (Nat.succ_lt_succ hi')
        rw [hri, Finset.prod_range_one, YoungDiagram.hookLength_def, YoungDiagram.armLength_def,
          YoungDiagram.legLength_def]
        simp only [hri, hcol0]; omega
      rw [hcongr, prod_range_sub_eq_factorial]
    rw [hprod_row0, hprod_legs, Nat.add_sub_cancel, Nat.mul_comm (m.factorial)]

/-- Binomial dimension formula $\dim_{\mathbb{Q}} S^{(n-k+1, 1^{k-1})} = \binom{n - 1}{k - 1}$. -/
theorem finrank_spechtModule_hookPartition_eq_choose (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) (hookPartition n k hk1 hkn)) =
      (n - 1).choose (k - 1) := by
  have hmul := TauCeti.finrank_spechtModule_mul_prod_hookLength (hookPartition n k hk1 hkn)
  rw [prod_hookLength_hookPartition] at hmul
  have hpos : 0 < n * (n - k).factorial * (k - 1).factorial :=
    Nat.mul_pos (Nat.mul_pos (by omega) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  have hchoose := Nat.choose_mul_factorial_mul_factorial (show k - 1 ≤ n - 1 by omega)
  rw [show n - 1 - (k - 1) = n - k by omega] at hchoose
  have hrhs :
      (n - 1).choose (k - 1) * (n * (n - k).factorial * (k - 1).factorial) = n.factorial := by
    calc (n - 1).choose (k - 1) * (n * (n - k).factorial * (k - 1).factorial)
        = n * ((n - 1).choose (k - 1) * (k - 1).factorial * (n - k).factorial) := by ring
      _ = n * (n - 1).factorial := by rw [hchoose]
      _ = n.factorial := Nat.mul_factorial_pred (by omega)
  exact Nat.mul_right_cancel hpos (hmul.trans hrhs.symm)

/-- Factorial-quotient dimension formula for $S^{(n-k+1, 1^{k-1})}$. -/
theorem finrank_spechtModule_hookPartition_eq_div_factorial (n k : ℕ) (hk1 : 1 ≤ k)
    (hkn : k ≤ n) :
    Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) (hookPartition n k hk1 hkn)) =
      n.factorial / (n * (n - k).factorial * (k - 1).factorial) := by
  have hmul := TauCeti.finrank_spechtModule_mul_prod_hookLength (hookPartition n k hk1 hkn)
  rw [prod_hookLength_hookPartition] at hmul; rw [← hmul]
  exact (Nat.mul_div_cancel _
    (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.factorial_pos _)) (Nat.factorial_pos _))).symm

/-! ### 2. Hook Dominance and Sharp First-Row Eigenvalue Bounds -/

/-- Every partition `μ : n.Partition` with `1 ≤ r ≤ μ.parts.card` is dominated by
`hookPartition n r`. -/
theorem dominates_hookPartition_of_le_card_parts {n : ℕ} (μ : n.Partition) {r : ℕ}
    (hr1 : 1 ≤ r) (hr : r ≤ μ.parts.card) (hrn : r ≤ n := hr.trans μ.card_parts_le) :
    (hookPartition n r hr1 hrn).Dominates μ := by
  rw [← YoungDiagram.dominates_ofPartition_iff, YoungDiagram.dominates_iff]
  set D := YoungDiagram.ofPartition μ
  set H := YoungDiagram.ofPartition (hookPartition n r hr1 hrn)
  rintro (_ | q)
  · simp
  · rcases le_or_gt r (q + 1) with hrm | hmr
    · have hc : H.colLen 0 ≤ q + 1 := (colLen_hookPartition_zero hr1 hrn).le.trans hrm
      have hH : ∑ i ∈ Finset.range (q + 1), H.rowLen i = n := by
        rw [← YoungDiagram.card_eq_sum_range_rowLen H hc, YoungDiagram.card_ofPartition]
      exact (sum_range_rowLen_ofPartition_le μ (q + 1)).trans_eq hH.symm
    · have hH : ∑ i ∈ Finset.range (q + 1), H.rowLen i = n - r + 1 + q := by
        rw [Finset.sum_range_succ', rowLen_hookPartition_zero]
        have hones : ∑ i ∈ Finset.range q, H.rowLen (i + 1) = ∑ _i ∈ Finset.range q, 1 :=
          Finset.sum_congr rfl fun i hi ↦ rowLen_hookPartition_of_lt hr1 hrn (Nat.succ_pos i)
            (by have := Finset.mem_range.mp hi; omega)
        rw [hones, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]; omega
      have hsum_r : (∑ i ∈ Finset.range (q + 1), D.rowLen i) +
          (∑ i ∈ Finset.Ico (q + 1) r, D.rowLen i) ≤ n := by
        rw [Finset.sum_range_add_sum_Ico D.rowLen hmr.le]
        exact sum_range_rowLen_ofPartition_le μ r
      have htail : r - (q + 1) ≤ ∑ i ∈ Finset.Ico (q + 1) r, D.rowLen i := by
        simpa [Nat.card_Ico] using (Finset.sum_le_sum fun i hi ↦
          YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by
            rw [YoungDiagram.colLen_zero_ofPartition]
            exact (Finset.mem_Ico.mp hi).2.trans_le hr)) :
          ∑ _i ∈ Finset.Ico (q + 1) r, 1 ≤ ∑ i ∈ Finset.Ico (q + 1) r, D.rowLen i)
      rw [hH]; omega

/-- Any partition `μ : n.Partition` with `1 ≤ r ≤ μ.parts.card` satisfies
`partitionEigenvalue μ ≤ n * (n - 2 * r + 1) / 2`. -/
theorem partitionEigenvalue_le_of_le_card_parts {n : ℕ} (μ : n.Partition) {r : ℕ}
    (hr1 : 1 ≤ r) (hr : r ≤ μ.parts.card) :
    partitionEigenvalue μ ≤ (n : ℝ) * ((n : ℝ) - 2 * (r : ℝ) + 1) / 2 := by
  have hrn : r ≤ n := hr.trans μ.card_parts_le
  exact (partitionEigenvalue_le_of_dominates
    (dominates_hookPartition_of_le_card_parts μ hr1 hr hrn)).trans_eq
    (partitionEigenvalue_hookPartition n r hr1 hrn)

/-- The single-row partition `Nat.Partition.indiscrete n` has eigenvalue `n * (n - 1) / 2`. -/
@[simp]
theorem partitionEigenvalue_indiscrete (n : ℕ) :
    partitionEigenvalue (Nat.Partition.indiscrete n) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have h2 := two_mul_partitionEigenvalueInt_eq_sum_range (Nat.Partition.indiscrete 0)
      (Nat.Partition.card_parts_le _)
    simp only [Finset.range_zero, Finset.sum_empty] at h2
    simp [partitionEigenvalue_def, show partitionEigenvalueInt (Nat.Partition.indiscrete 0) = 0
      by omega]
  · rw [← hookPartition_one_eq_indiscrete n (Nat.pos_of_ne_zero hn0),
      partitionEigenvalue_hookPartition]; ring

private lemma two_le_card_parts_of_ne_indiscrete {n : ℕ} {μ : n.Partition}
    (hμ : μ ≠ Nat.Partition.indiscrete n) : 2 ≤ μ.parts.card := by
  by_contra hlt
  refine hμ (rowLen_zero_ofPartition_eq_iff_indiscrete.mp ?_)
  have hcol : (YoungDiagram.ofPartition μ).colLen 0 ≤ 1 := by
    rw [YoungDiagram.colLen_zero_ofPartition]; omega
  rw [← YoungDiagram.card_eq_rowLen_of_colLen_le_one hcol, YoungDiagram.card_ofPartition]

/-- Every partition `μ ≠ Nat.Partition.indiscrete n` satisfies
`partitionEigenvalue μ ≤ n * (n - 3) / 2`. -/
theorem partitionEigenvalue_le_of_ne_indiscrete {n : ℕ} {μ : n.Partition}
    (hμ : μ ≠ Nat.Partition.indiscrete n) :
    partitionEigenvalue μ ≤ (n : ℝ) * ((n : ℝ) - 3) / 2 := by
  linarith [partitionEigenvalue_le_of_le_card_parts μ (by decide : 1 ≤ 2)
    (two_le_card_parts_of_ne_indiscrete hμ)]

/-- `partitionEigenvalue μ = n * (n - 1) / 2` iff `μ = Nat.Partition.indiscrete n`. -/
theorem partitionEigenvalue_eq_top_iff {n : ℕ} {μ : n.Partition} :
    partitionEigenvalue μ = (n : ℝ) * ((n : ℝ) - 1) / 2 ↔ μ = Nat.Partition.indiscrete n := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ partitionEigenvalue_indiscrete n⟩
  by_contra hne
  have hn2 : 2 ≤ n := (two_le_card_parts_of_ne_indiscrete hne).trans μ.card_parts_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  linarith [partitionEigenvalue_le_of_ne_indiscrete hne]

/-- Every partition `μ ≠ Nat.Partition.indiscrete n` satisfies
`partitionEigenvalue μ < n * (n - 1) / 2`. -/
theorem partitionEigenvalue_lt_top_of_ne_indiscrete {n : ℕ} {μ : n.Partition}
    (hμ : μ ≠ Nat.Partition.indiscrete n) :
    partitionEigenvalue μ < (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rw [← partitionEigenvalue_indiscrete]
  refine (partitionEigenvalue_le_of_dominates (Nat.Partition.indiscrete_dominates μ)).lt_of_ne ?_
  rw [partitionEigenvalue_indiscrete]; exact mt partitionEigenvalue_eq_top_iff.mp hμ

/-- Sharp integer first-row bound: for `2 ≤ n`, if `(ofPartition μ).rowLen 0 ≤ n - 2`, then
`2 * partitionEigenvalueInt μ ≤ n * (n - 3) - 4`. -/
theorem two_mul_partitionEigenvalueInt_le_of_rowLen_zero_le {n : ℕ} (hn : 2 ≤ n)
    {μ : n.Partition} (hrow : (YoungDiagram.ofPartition μ).rowLen 0 ≤ n - 2) :
    2 * partitionEigenvalueInt μ ≤ (n : ℤ) * ((n : ℤ) - 3) - 4 := by
  have hne_ind : μ ≠ Nat.Partition.indiscrete n :=
    mt rowLen_zero_ofPartition_eq_iff_indiscrete.mpr (by omega)
  have hcard_ge2 : 2 ≤ μ.parts.card := two_le_card_parts_of_ne_indiscrete hne_ind
  have hr0_pos : 1 ≤ (YoungDiagram.ofPartition μ).rowLen 0 :=
    YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr
      (by rw [YoungDiagram.colLen_zero_ofPartition]; omega))
  have hn3 : 3 ≤ n := by omega
  rcases le_or_gt 3 μ.parts.card with hcard3 | hcard_lt3
  · have hdom := dominates_hookPartition_of_le_card_parts μ (by decide : 1 ≤ 3) hcard3 hn3
    have hle_dom : 2 * partitionEigenvalueInt μ ≤
        2 * partitionEigenvalueInt (hookPartition n 3 (by decide) hn3) := by
      have h := YoungDiagram.contentSum_ofPartition_le_of_dominates hdom
      rw [← partitionEigenvalueInt_def, ← partitionEigenvalueInt_def] at h; omega
    rw [two_mul_partitionEigenvalueInt_hookPartition] at hle_dom; norm_num at hle_dom
    have hnZ : (3 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn3
    nlinarith
  · have hcard2 : μ.parts.card = 2 := le_antisymm (Nat.le_of_lt_succ hcard_lt3) hcard_ge2
    set D := YoungDiagram.ofPartition μ
    have hsum2 : D.rowLen 0 + D.rowLen 1 = n := by
      have hc := YoungDiagram.card_eq_sum_range_rowLen D
        ((YoungDiagram.colLen_zero_ofPartition μ).trans hcard2).le
      rw [YoungDiagram.card_ofPartition, Finset.sum_range_succ, Finset.sum_range_one] at hc
      exact hc.symm
    have h2 := two_mul_partitionEigenvalueInt_eq_sum_range μ hcard2.le
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h2; push_cast at h2
    have hab : (n : ℤ) = (D.rowLen 0 : ℤ) + (D.rowLen 1 : ℤ) := by exact_mod_cast hsum2.symm
    have hb2 : (2 : ℤ) ≤ (D.rowLen 1 : ℤ) := by exact_mod_cast (show 2 ≤ D.rowLen 1 by omega)
    have hba : (D.rowLen 1 : ℤ) ≤ (D.rowLen 0 : ℤ) := by
      exact_mod_cast D.rowLen_anti 0 1 (by decide)
    rw [h2, hab]; nlinarith

/-- For `2 ≤ n`, if `(ofPartition μ).rowLen 0 ≤ n - 2`, then
`partitionEigenvalue μ < n * (n - 3) / 2`. -/
theorem partitionEigenvalue_lt_second_of_rowLen_zero_le {n : ℕ} (hn : 2 ≤ n) {μ : n.Partition}
    (hrow : (YoungDiagram.ofPartition μ).rowLen 0 ≤ n - 2) :
    partitionEigenvalue μ < (n : ℝ) * ((n : ℝ) - 3) / 2 := by
  have hR : ((2 * partitionEigenvalueInt μ : ℤ) : ℝ) ≤
      (((n : ℤ) * ((n : ℤ) - 3) - 4 : ℤ) : ℝ) := by
    exact_mod_cast two_mul_partitionEigenvalueInt_le_of_rowLen_zero_le hn hrow
  push_cast at hR; rw [coe_partitionEigenvalueInt] at hR; linarith

/-- For `2 ≤ n`, `(ofPartition μ).rowLen 0 = n - 1` iff `μ = hookPartition n 2`. -/
theorem rowLen_zero_ofPartition_eq_sub_one_iff_hookPartition_two {n : ℕ} (hn : 2 ≤ n)
    {μ : n.Partition} :
    (YoungDiagram.ofPartition μ).rowLen 0 = n - 1 ↔
      μ = hookPartition n 2 (by decide) hn := by
  have hH0 : (YoungDiagram.ofPartition (hookPartition n 2 (by decide) hn)).rowLen 0 = n - 1 := by
    rw [rowLen_hookPartition_zero]; omega
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ hH0⟩
  have hcard2 : 2 ≤ μ.parts.card := two_le_card_parts_of_ne_indiscrete
    (mt rowLen_zero_ofPartition_eq_iff_indiscrete.mpr (by omega))
  refine Nat.Partition.Dominates.antisymm ?_
    (dominates_hookPartition_of_le_card_parts μ (by decide) hcard2 hn)
  rw [← YoungDiagram.dominates_ofPartition_iff, YoungDiagram.dominates_iff]
  rintro (_ | _ | m)
  · simp
  · rw [Finset.sum_range_one, Finset.sum_range_one, h0, hH0]
  · have hr1 : 1 ≤ (YoungDiagram.ofPartition μ).rowLen 1 :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr
        (by rw [YoungDiagram.colLen_zero_ofPartition]; omega))
    have hge : n ≤ ∑ i ∈ Finset.range (m + 2), (YoungDiagram.ofPartition μ).rowLen i := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ', zero_add, h0]; omega
    exact (sum_range_rowLen_ofPartition_le (hookPartition n 2 (by decide) hn) (m + 2)).trans hge

/-- For `2 ≤ n`, every partition distinct from `indiscrete n` and `hookPartition n 2` has
eigenvalue strictly less than `n * (n - 3) / 2`. -/
theorem partitionEigenvalue_lt_second_of_ne {n : ℕ} (hn : 2 ≤ n) {μ : n.Partition}
    (h1 : μ ≠ Nat.Partition.indiscrete n) (h2 : μ ≠ hookPartition n 2 (by decide) hn) :
    partitionEigenvalue μ < (n : ℝ) * ((n : ℝ) - 3) / 2 := by
  have hle_n := rowLen_ofPartition_le_card μ 0
  have hne_n := mt rowLen_zero_ofPartition_eq_iff_indiscrete.mp h1
  have hne_sub := mt (rowLen_zero_ofPartition_eq_sub_one_iff_hookPartition_two hn).mp h2
  exact partitionEigenvalue_lt_second_of_rowLen_zero_le hn (by omega)

private lemma partitionEigenvalue_hookPartition_two {n : ℕ} (hn : 2 ≤ n) :
    partitionEigenvalue (hookPartition n 2 (by decide) hn) =
      (n : ℝ) * ((n : ℝ) - 3) / 2 := by
  rw [partitionEigenvalue_hookPartition]; ring

/-- For `2 ≤ n`, `hookPartition n 2` is the unique partition with eigenvalue `n * (n - 3) / 2`. -/
theorem partitionEigenvalue_eq_second_iff {n : ℕ} (hn : 2 ≤ n) {μ : n.Partition} :
    partitionEigenvalue μ = (n : ℝ) * ((n : ℝ) - 3) / 2 ↔
      μ = hookPartition n 2 (by decide) hn := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ partitionEigenvalue_hookPartition_two hn⟩
  by_contra hne2
  by_cases h1 : μ = Nat.Partition.indiscrete n
  · subst h1; rw [partitionEigenvalue_indiscrete] at heq
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    linarith
  · exact (partitionEigenvalue_lt_second_of_ne hn h1 hne2).ne heq

/-- For `2 ≤ n`, the only partition with eigenvalue `> n * (n - 3) / 2` is `indiscrete n`. -/
theorem second_lt_partitionEigenvalue_iff {n : ℕ} (hn : 2 ≤ n) {μ : n.Partition} :
    (n : ℝ) * ((n : ℝ) - 3) / 2 < partitionEigenvalue μ ↔ μ = Nat.Partition.indiscrete n := by
  refine ⟨fun hgt ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne; exact (partitionEigenvalue_le_of_ne_indiscrete hne).not_gt hgt
  · subst h; rw [partitionEigenvalue_indiscrete]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    linarith

/-! ### 3. Kalpakis–Yesha Transposition Graph Spectrum Theorem -/

/-- The largest (`0`-th distinct) eigenvalue of `transpositionGraph n` is `n * (n - 1) / 2`. -/
theorem distinctEigenvalues_zero_transpositionGraph (n : ℕ) :
    (transpositionGraph n).distinctEigenvalues[0]? = some ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
  rw [distinctEigenvalues_getElem?_eq_some_iff]
  refine ⟨?_, Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun θ hθ ↦ ?_)⟩
  · rw [← partitionEigenvalue_indiscrete]
    exact partitionEigenvalue_mem_spectrumMultiset (Nat.Partition.indiscrete n)
  · rw [Multiset.mem_toFinset, mem_spectrumMultiset_transpositionGraph_iff] at hθ
    obtain ⟨μ, rfl⟩ := hθ
    rw [gt_iff_lt, not_lt, ← partitionEigenvalue_indiscrete]
    exact partitionEigenvalue_le_of_dominates (Nat.Partition.indiscrete_dominates μ)

/-- The largest eigenvalue `n * (n - 1) / 2` of `transpositionGraph n` has multiplicity `1`. -/
theorem eigenvalueMultiplicity_first_transpositionGraph (n : ℕ) :
    (transpositionGraph n).eigenvalueMultiplicity ((n : ℝ) * ((n : ℝ) - 1) / 2) = 1 := by
  rw [eigenvalueMultiplicity_transpositionGraph_of_unique (Nat.Partition.indiscrete n)
    (partitionEigenvalue_indiscrete n) (fun _ h ↦ partitionEigenvalue_eq_top_iff.mp h),
    TauCeti.finrank_spechtModule_indiscrete, one_pow]

/-- For `2 ≤ n`, the second largest (`1`-st distinct) eigenvalue of `transpositionGraph n` is
`n * (n - 3) / 2`. -/
theorem distinctEigenvalues_one_transpositionGraph {n : ℕ} (hn : 2 ≤ n) :
    (transpositionGraph n).distinctEigenvalues[1]? = some ((n : ℝ) * ((n : ℝ) - 3) / 2) := by
  rw [distinctEigenvalues_getElem?_eq_some_iff]
  refine ⟨partitionEigenvalue_hookPartition_two hn ▸
    partitionEigenvalue_mem_spectrumMultiset (hookPartition n 2 (by decide) hn), ?_⟩
  have hfilt :
      (transpositionGraph n).spectrumMultiset.toFinset.filter
          (· > (n : ℝ) * ((n : ℝ) - 3) / 2) = {(n : ℝ) * ((n : ℝ) - 1) / 2} := by
    ext θ
    simp only [Finset.mem_filter, Multiset.mem_toFinset, gt_iff_lt, Finset.mem_singleton,
      mem_spectrumMultiset_transpositionGraph_iff]
    refine ⟨fun ⟨⟨μ, hμ⟩, hgt⟩ ↦ ?_, ?_⟩
    · subst hμ; rw [(second_lt_partitionEigenvalue_iff hn).mp hgt, partitionEigenvalue_indiscrete]
    · rintro rfl
      refine ⟨⟨Nat.Partition.indiscrete n, partitionEigenvalue_indiscrete n⟩, ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      linarith
  rw [hfilt, Finset.card_singleton]

/-- For `2 ≤ n`, the second largest eigenvalue `n * (n - 3) / 2` of `transpositionGraph n` has
multiplicity `(n - 1) ^ 2`. -/
theorem eigenvalueMultiplicity_second_transpositionGraph {n : ℕ} (hn : 2 ≤ n) :
    (transpositionGraph n).eigenvalueMultiplicity ((n : ℝ) * ((n : ℝ) - 3) / 2) =
      (n - 1) ^ 2 := by
  rw [eigenvalueMultiplicity_transpositionGraph_of_unique (hookPartition n 2 (by decide) hn)
    (partitionEigenvalue_hookPartition_two hn)
    (fun _ h ↦ (partitionEigenvalue_eq_second_iff hn).mp h),
    finrank_spechtModule_hookPartition_eq_choose]
  simp [Nat.choose_one_right]

/-- For `3 ≤ k ≤ n`, `n * (n - 2 * k + 1) / 2` lies in `Spec(T_n)` with multiplicity at least
`(n! / (n * (n - k)! * (k - 1)!)) ^ 2` and hence at least `n! / (n * (n - k)! * (k - 1)!)`. -/
theorem hook_eigenvalue_mem_and_multiplicity_ge {n k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n) :
    ((n : ℝ) * ((n : ℝ) - 2 * (k : ℝ) + 1) / 2) ∈ (transpositionGraph n).spectrumMultiset ∧
      (n.factorial / (n * (n - k).factorial * (k - 1).factorial)) ^ 2 ≤
        (transpositionGraph n).eigenvalueMultiplicity
          ((n : ℝ) * ((n : ℝ) - 2 * (k : ℝ) + 1) / 2) ∧
      n.factorial / (n * (n - k).factorial * (k - 1).factorial) ≤
        (transpositionGraph n).eigenvalueMultiplicity
          ((n : ℝ) * ((n : ℝ) - 2 * (k : ℝ) + 1) / 2) := by
  have hk1 : 1 ≤ k := by omega
  let μ := hookPartition n k hk1 hkn
  have heval := partitionEigenvalue_hookPartition n k hk1 hkn
  have hsq :
      (n.factorial / (n * (n - k).factorial * (k - 1).factorial)) ^ 2 ≤
        (transpositionGraph n).eigenvalueMultiplicity
          ((n : ℝ) * ((n : ℝ) - 2 * (k : ℝ) + 1) / 2) := by
    rw [← heval, ← finrank_spechtModule_hookPartition_eq_div_factorial n k hk1 hkn]
    exact le_eigenvalueMultiplicity_transpositionGraph μ
  exact ⟨heval ▸ partitionEigenvalue_mem_spectrumMultiset μ, hsq,
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hsq⟩

/-- **Kalpakis–Yesha Transposition Graph Spectrum Theorem**: for `2 ≤ n`, $T_n$ is integral, its
largest distinct eigenvalue is $\frac{n(n-1)}{2}$ with multiplicity $1$, its second largest
distinct eigenvalue is $\frac{n(n-3)}{2}$ with multiplicity $(n - 1)^2$, and for every
$3 \le k \le n$, $\frac{n(n - 2k + 1)}{2}$ is an eigenvalue of $T_n$ with multiplicity at least
$\left(\frac{n!}{n(n-k)!(k-1)!}\right)^2$ and at least $\frac{n!}{n(n-k)!(k-1)!}$. -/
theorem kalpakis_yesha_transposition_spectrum {n : ℕ} (hn : 2 ≤ n) :
    (transpositionGraph n).IsIntegral ∧
      (transpositionGraph n).distinctEigenvalues[0]? = some ((n : ℝ) * ((n : ℝ) - 1) / 2) ∧
      (transpositionGraph n).eigenvalueMultiplicity ((n : ℝ) * ((n : ℝ) - 1) / 2) = 1 ∧
      (transpositionGraph n).distinctEigenvalues[1]? = some ((n : ℝ) * ((n : ℝ) - 3) / 2) ∧
      (transpositionGraph n).eigenvalueMultiplicity ((n : ℝ) * ((n : ℝ) - 3) / 2) = (n - 1) ^ 2 ∧
      ∀ k : ℕ, 3 ≤ k → k ≤ n →
        ((n : ℝ) * ((n : ℝ) - 2 * (k : ℝ) + 1) / 2) ∈ (transpositionGraph n).spectrumMultiset ∧
          (n.factorial / (n * (n - k).factorial * (k - 1).factorial)) ^ 2 ≤
            (transpositionGraph n).eigenvalueMultiplicity
              ((n : ℝ) * ((n : ℝ) - 2 * (k : ℝ) + 1) / 2) ∧
          n.factorial / (n * (n - k).factorial * (k - 1).factorial) ≤
            (transpositionGraph n).eigenvalueMultiplicity
              ((n : ℝ) * ((n : ℝ) - 2 * (k : ℝ) + 1) / 2) :=
  ⟨isIntegral_transpositionGraph n, distinctEigenvalues_zero_transpositionGraph n,
    eigenvalueMultiplicity_first_transpositionGraph n,
    distinctEigenvalues_one_transpositionGraph hn,
    eigenvalueMultiplicity_second_transpositionGraph hn,
    fun _ hk3 hkn ↦ hook_eigenvalue_mem_and_multiplicity_ge hk3 hkn⟩

/-! ### 4. Erratum Counterexample and Concrete Non-Degenerate Witness -/

/-- Counterexample refuting `(k - i)!` at `i = 2` on `transpositionGraph 3` (`k = 3`): the
multiplicity of `-3` in `T_3` is `1`, whereas `3! / (3 * (3 - 3)! * (3 - 2)!) = 2`. -/
theorem erratum_kalpakis_yesha_unbound_index_counterexample :
    (transpositionGraph 3).eigenvalueMultiplicity
        ((3 : ℝ) * ((3 : ℝ) - 2 * (3 : ℝ) + 1) / 2) = 1 ∧
      Nat.factorial 3 / (3 * Nat.factorial (3 - 3) * Nat.factorial (3 - 2)) = 2 ∧
      ¬ (Nat.factorial 3 / (3 * Nat.factorial (3 - 3) * Nat.factorial (3 - 2)) ≤
          (transpositionGraph 3).eigenvalueMultiplicity
            ((3 : ℝ) * ((3 : ℝ) - 2 * (3 : ℝ) + 1) / 2)) := by
  have hm3 := eigenvalueMultiplicity_first_transpositionGraph 3; norm_num at hm3
  have heval_neg : (3 : ℝ) * ((3 : ℝ) - 2 * (3 : ℝ) + 1) / 2 = -3 := by norm_num
  have hmul : (transpositionGraph 3).eigenvalueMultiplicity
      ((3 : ℝ) * ((3 : ℝ) - 2 * (3 : ℝ) + 1) / 2) = 1 := by
    rw [heval_neg, eigenvalueMultiplicity_transpositionGraph_neg, hm3]
  have hdiv : Nat.factorial 3 / (3 * Nat.factorial (3 - 3) * Nat.factorial (3 - 2)) = 2 := by
    decide
  exact ⟨hmul, hdiv, by omega⟩

/-- Concrete intended-domain witness on `transpositionGraph 4` (`24` vertices): top two distinct
eigenvalues `6` (multiplicity `1`) and `2` (multiplicity `9`), and `k = 3` hook eigenvalue `-2`
with multiplicity `9`. -/
theorem kalpakis_yesha_transposition_spectrum_four :
    (transpositionGraph 4).distinctEigenvalues[0]? = some 6 ∧
      (transpositionGraph 4).eigenvalueMultiplicity 6 = 1 ∧
      (transpositionGraph 4).distinctEigenvalues[1]? = some 2 ∧
      (transpositionGraph 4).eigenvalueMultiplicity 2 = 9 ∧
      (-2 : ℝ) ∈ (transpositionGraph 4).spectrumMultiset ∧
      (transpositionGraph 4).eigenvalueMultiplicity (-2) = 9 := by
  have h0 := distinctEigenvalues_zero_transpositionGraph 4
  have hm0 := eigenvalueMultiplicity_first_transpositionGraph 4
  have h1 := distinctEigenvalues_one_transpositionGraph (by decide : 2 ≤ 4)
  have hm1 := eigenvalueMultiplicity_second_transpositionGraph (by decide : 2 ≤ 4)
  have hk3 :=
    (hook_eigenvalue_mem_and_multiplicity_ge (n := 4) (k := 3) (by decide) (by decide)).1
  norm_num at h0 hm0 h1 hm1 hk3
  refine ⟨h0, hm0, h1, hm1, hk3, ?_⟩
  rw [eigenvalueMultiplicity_transpositionGraph_neg, hm1]

end Papers.arxiv_2204_03153
