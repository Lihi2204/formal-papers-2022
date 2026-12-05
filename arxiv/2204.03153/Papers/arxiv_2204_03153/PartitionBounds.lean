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

public import PaperLib.Combinatorics.Young.RowLens
public import Papers.arxiv_2204_03153.Defs
public import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength

import PaperLib.Combinatorics.Young.HookSum

/-!
# Partition Eigenvalue Bounds, Hook-Length Formula, and Row-Length Constructors

This module establishes the partition-eigenvalue inequalities, hook-length degree formulas, and
antitone row-length partition constructors from Section 2.1 of Konstantinova and Kravchuk,
*"Spectrum of the Transposition graph"* (`arXiv:2204.03153v1`), under standard Lean axioms:

1. **Dominance monotonicity & last-part quadratic upper bounds**:
   monotonicity of `partitionEigenvalue` with respect to dominance, the sharp last-part bound
   $\lambda_\mu \le \frac{(n - n_k)(n - n_k - 1)}{2} + \frac{n_k(n_k - 2k + 1)}{2}$, and equation

   $\lambda_\mu \le \frac{(n - n_k)(n - n_k + 1)}{2} + \frac{n_k(n_k - 2k + 1)}{2}$.
2. **Frame–Robinson–Thrall hook-length formula**: row-by-row hook-length
   quotient formulas for $\dim_{\mathbb{Q}} S^\mu$ and $\chi_\mu(I_n)$.
3. **Row-length partition constructor (`mkPartitionOfRowLens`)**: builds partitions of $n$ directly
   from antitone sequences `f : Fin k → ℕ` summing to $n$, exposing their Young diagrams, row
   lengths, sorted parts lists, and `partitionEigenvalue` sums without unfolding definitions.

## Main declarations

- **Bounds**: `partitionEigenvalue_le_of_dominates`, `partitionEigenvalue_le_last_part_sub_one`,
  `partitionEigenvalue_le_last_part_bound`.
- **Hook-length formula**: `finrank_spechtModule_eq_hook_formula`,
  `character_one_spechtModuleℂ_eq_hook_formula`.
- **Row-length partition constructor**: `mkPartitionOfRowLens`, `ofPartition_mkPartitionOfRowLens`,
  `rowLen_mkPartitionOfRowLens_lt`, `rowLen_mkPartitionOfRowLens_ge`,
  `card_parts_mkPartitionOfRowLens_le`, `card_parts_mkPartitionOfRowLens_of_pos`,
  `sort_parts_mkPartitionOfRowLens_of_pos`,
  `two_mul_partitionEigenvalueInt_mkPartitionOfRowLens`, `partitionEigenvalue_mkPartitionOfRowLens`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2204.03153v1`):
-  (`main.tex:134-136`): `partitionEigenvalue_le_last_part_bound`,
  `partitionEigenvalue_le_last_part_sub_one`, `partitionEigenvalue_le_of_dominates`.
-  (`main.tex:140-143`): `finrank_spechtModule_eq_hook_formula`,
  `character_one_spechtModuleℂ_eq_hook_formula`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_03153

open Module

/-! ### 1. Dominance Monotonicity, Last-Part Bound, and Hook-Length Formula -/

/-- Dominance monotonicity of partition eigenvalues: if `ν` dominates `μ`, then
`partitionEigenvalue μ ≤ partitionEigenvalue ν`. -/
theorem partitionEigenvalue_le_of_dominates {n : ℕ} {μ ν : n.Partition}
    (hdom : ν.Dominates μ) :
    partitionEigenvalue μ ≤ partitionEigenvalue ν := by
  rw [partitionEigenvalue_eq_coe_contentSum, partitionEigenvalue_eq_coe_contentSum]
  exact_mod_cast YoungDiagram.contentSum_ofPartition_le_of_dominates hdom

private lemma sum_sq_le_sq_sum (f : ℕ → ℕ) (m : ℕ) :
    ∑ i ∈ Finset.range m, f i ^ 2 ≤ (∑ i ∈ Finset.range m, f i) ^ 2 := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hmul : 0 ≤ 2 * (∑ i ∈ Finset.range r, f i) * f r := Nat.zero_le _
    nlinarith

/-- Sharp last-part upper bound on `partitionEigenvalue μ`: for any partition
$\mu = (n_1, \dots, n_k) \vdash n$ with $k \ge 1$ parts (`k = μ.parts.card`) and
$n_k = \mathrm{rowLen}(k - 1)$,
$\lambda_\mu \le \frac{(n - n_k)(n - n_k - 1)}{2} + \frac{n_k(n_k - 2k + 1)}{2}$. -/
theorem partitionEigenvalue_le_last_part_sub_one {n : ℕ} (μ : n.Partition) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : μ.parts.card = k) :
    let nk : ℝ := ((YoungDiagram.ofPartition μ).rowLen (k - 1) : ℝ)
    partitionEigenvalue μ ≤
      ((n : ℝ) - nk) * ((n : ℝ) - nk - 1) / 2 + nk * (nk - 2 * (k : ℝ) + 1) / 2 := by
  dsimp only
  set D := YoungDiagram.ofPartition μ
  have hsum_all : ∑ i ∈ Finset.range k, D.rowLen i = n := by
    have hc := YoungDiagram.sum_range_rowLen_eq_card_filter_fst D k
    have hsub : D.cells.filter (fun c ↦ c.1 < k) = D.cells := by
      refine Finset.filter_eq_self.mpr fun c hc_mem ↦ ?_
      have hlt := YoungDiagram.lt_colLen_zero_of_mem hc_mem
      rwa [YoungDiagram.colLen_zero_ofPartition, hk] at hlt
    rw [hc, hsub]
    exact YoungDiagram.card_ofPartition μ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hm_sub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  rw [hm_sub]
  rw [Finset.sum_range_succ] at hsum_all
  set S : ℕ := ∑ i ∈ Finset.range m, D.rowLen i
  have hSn : S + D.rowLen m = n := hsum_all
  have h2 := two_mul_partitionEigenvalueInt_eq_sum_range μ (le_of_eq hk)
  rw [Finset.sum_range_succ] at h2
  have hterm_le :
      ∑ i ∈ Finset.range m, (D.rowLen i : ℤ) * ((D.rowLen i : ℤ) - 1 - 2 * (i : ℤ)) ≤
        (S : ℤ) * ((S : ℤ) - 1) := by
    have h1 :
        ∑ i ∈ Finset.range m, (D.rowLen i : ℤ) * ((D.rowLen i : ℤ) - 1 - 2 * (i : ℤ)) ≤
          ∑ i ∈ Finset.range m, (D.rowLen i : ℤ) * ((D.rowLen i : ℤ) - 1) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      omega
    have h2sq : ∑ i ∈ Finset.range m, D.rowLen i ^ 2 ≤ S ^ 2 := sum_sq_le_sq_sum D.rowLen m
    have h2sqZ : ∑ i ∈ Finset.range m, (D.rowLen i : ℤ) ^ 2 ≤ (S : ℤ) ^ 2 := by
      exact_mod_cast h2sq
    have hlin :
        ∑ i ∈ Finset.range m, (D.rowLen i : ℤ) * ((D.rowLen i : ℤ) - 1) =
          (∑ i ∈ Finset.range m, (D.rowLen i : ℤ) ^ 2) - (S : ℤ) := by
      have hS_cast : (S : ℤ) = ∑ i ∈ Finset.range m, (D.rowLen i : ℤ) := by
        dsimp [S]; push_cast; rfl
      rw [hS_cast, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    linarith
  have hZ :
      2 * partitionEigenvalueInt μ ≤
        ((n : ℤ) - (D.rowLen m : ℤ)) * ((n : ℤ) - (D.rowLen m : ℤ) - 1) +
          (D.rowLen m : ℤ) * ((D.rowLen m : ℤ) - 2 * ((m + 1 : ℕ) : ℤ) + 1) := by
    have hS_eq : (S : ℤ) = (n : ℤ) - (D.rowLen m : ℤ) := by omega
    rw [h2, ← hS_eq]
    have hlast :
        (D.rowLen m : ℤ) * ((D.rowLen m : ℤ) - 1 - 2 * (m : ℤ)) =
          (D.rowLen m : ℤ) * ((D.rowLen m : ℤ) - 2 * ((m + 1 : ℕ) : ℤ) + 1) := by
      push_cast; ring
    linarith
  have hR_le : ((2 * partitionEigenvalueInt μ : ℤ) : ℝ) ≤
      (((n : ℤ) - (D.rowLen m : ℤ)) * ((n : ℤ) - (D.rowLen m : ℤ) - 1) +
        (D.rowLen m : ℤ) * ((D.rowLen m : ℤ) - 2 * ((m + 1 : ℕ) : ℤ) + 1) : ℤ) := by
    exact_mod_cast hZ
  push_cast at hR_le ⊢
  rw [coe_partitionEigenvalueInt] at hR_le
  linarith

/-- **Last-part quadratic upper bound**: for any partition $\mu = (n_1, \dots, n_k) \vdash n$
with $k \ge 1$ parts (`k = μ.parts.card`) and $n_k = \mathrm{rowLen}(k - 1)$,
$\lambda_\mu \le \frac{(n - n_k)(n - n_k + 1)}{2} + \frac{n_k(n_k - 2k + 1)}{2}$. -/
theorem partitionEigenvalue_le_last_part_bound {n : ℕ} (μ : n.Partition) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : μ.parts.card = k) :
    let nk : ℝ := ((YoungDiagram.ofPartition μ).rowLen (k - 1) : ℝ)
    partitionEigenvalue μ ≤
      ((n : ℝ) - nk) * ((n : ℝ) - nk + 1) / 2 + nk * (nk - 2 * (k : ℝ) + 1) / 2 := by
  dsimp only
  have hsharp := partitionEigenvalue_le_last_part_sub_one μ hk1 hk
  dsimp only at hsharp
  have hle_n : (YoungDiagram.ofPartition μ).rowLen (k - 1) ≤ n := by
    have hc := YoungDiagram.sum_range_rowLen_eq_card_filter_fst
      (YoungDiagram.ofPartition μ) k
    have hsub : ((YoungDiagram.ofPartition μ).cells.filter fun c ↦ c.1 < k).card ≤
        (YoungDiagram.ofPartition μ).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [YoungDiagram.card_ofPartition, ← hc] at hsub
    exact (Finset.single_le_sum (f := fun i ↦ (YoungDiagram.ofPartition μ).rowLen i)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))).trans hsub
  have hnn : (0 : ℝ) ≤ (n : ℝ) - ((YoungDiagram.ofPartition μ).rowLen (k - 1) : ℝ) := by
    have : ((YoungDiagram.ofPartition μ).rowLen (k - 1) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hle_n
    linarith
  nlinarith

/-- **Frame–Robinson–Thrall hook-length formula** (natural-number form): the dimension of the
Specht module $S^\mu$ equals $n!$ divided by the row-by-row product of hook lengths
$\prod_{t=0}^{k-1} \prod_{j=0}^{n_{t+1}-1} h_{t,j}$. -/
theorem finrank_spechtModule_eq_hook_formula {n : ℕ} (μ : n.Partition) :
    Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ) =
      n.factorial /
        ∏ t ∈ Finset.range μ.parts.card,
          ∏ j ∈ Finset.range ((YoungDiagram.ofPartition μ).rowLen t),
            (YoungDiagram.ofPartition μ).hookLength (t, j) := by
  rw [TauCeti.finrank_spechtModule_eq_factorial_div_prod_hookLength,
    YoungDiagram.prod_cells_eq_prod_range (YoungDiagram.ofPartition μ)
      (le_of_eq (YoungDiagram.colLen_zero_ofPartition μ))]

/-- **Frame–Robinson–Thrall hook-length formula for $\chi_\mu(I_n)$** (complex character form):
$\chi_\mu(1) = \frac{n!}{\prod_{t=0}^{k-1} \prod_{j=0}^{n_{t+1}-1} h_{t,j}}$. -/
theorem character_one_spechtModuleℂ_eq_hook_formula {n : ℕ} (μ : n.Partition) :
    (TauCeti.spechtModuleℂ μ).character 1 =
      (n.factorial : ℂ) /
        ∏ t ∈ Finset.range μ.parts.card,
          ∏ j ∈ Finset.range ((YoungDiagram.ofPartition μ).rowLen t),
            ((YoungDiagram.ofPartition μ).hookLength (t, j) : ℂ) := by
  rw [TauCeti.character_spechtModuleℂ_intCast, TauCeti.spechtChar_one, Int.cast_natCast]
  have hrat := congrArg (algebraMap ℚ ℂ)
    (TauCeti.cast_finrank_spechtModule_eq_factorial_div_prod_hookLength μ)
  simp only [eq_ratCast, Rat.cast_natCast, Rat.cast_div, Rat.cast_prod] at hrat
  rw [hrat, YoungDiagram.prod_cells_eq_prod_range (YoungDiagram.ofPartition μ)
    (le_of_eq (YoungDiagram.colLen_zero_ofPartition μ))]

/-! ### 2. Row-Length Partition Constructor API -/

/-- Constructs a partition of `n` from an antitone sequence `f : Fin k → ℕ` of row lengths summing
to `n`. -/
def mkPartitionOfRowLens {n k : ℕ} (f : Fin k → ℕ) (hf : Antitone f) (hsum : ∑ i, f i = n) :
    n.Partition :=
  (YoungDiagram.ofRowLensFin f hf).toPartition (by rw [YoungDiagram.card_ofRowLensFin, hsum])

/-- Definitional expansion of `mkPartitionOfRowLens`. -/
theorem mkPartitionOfRowLens_def {n k : ℕ} (f : Fin k → ℕ) (hf : Antitone f)
    (hsum : ∑ i, f i = n) :
    mkPartitionOfRowLens f hf hsum =
      (YoungDiagram.ofRowLensFin f hf).toPartition
        (by rw [YoungDiagram.card_ofRowLensFin, hsum]) := by rfl

/-- The Young diagram of `mkPartitionOfRowLens f hf hsum` is `YoungDiagram.ofRowLensFin f hf`. -/
@[simp]
theorem ofPartition_mkPartitionOfRowLens {n k : ℕ} (f : Fin k → ℕ) (hf : Antitone f)
    (hsum : ∑ i, f i = n) :
    YoungDiagram.ofPartition (mkPartitionOfRowLens f hf hsum) =
      YoungDiagram.ofRowLensFin f hf := by
  rw [mkPartitionOfRowLens_def]
  exact YoungDiagram.ofPartition_toPartition _

/-- Row length at `i < k` of `mkPartitionOfRowLens f hf hsum`. -/
theorem rowLen_mkPartitionOfRowLens_lt {n k : ℕ} (f : Fin k → ℕ) (hf : Antitone f)
    (hsum : ∑ i, f i = n) {i : ℕ} (hi : i < k) :
    (YoungDiagram.ofPartition (mkPartitionOfRowLens f hf hsum)).rowLen i = f ⟨i, hi⟩ := by
  rw [ofPartition_mkPartitionOfRowLens]
  exact YoungDiagram.rowLen_ofRowLensFin f hf ⟨i, hi⟩

/-- Row length at `k ≤ i` of `mkPartitionOfRowLens f hf hsum` vanishes. -/
theorem rowLen_mkPartitionOfRowLens_ge {n k : ℕ} (f : Fin k → ℕ) (hf : Antitone f)
    (hsum : ∑ i, f i = n) {i : ℕ} (hi : k ≤ i) :
    (YoungDiagram.ofPartition (mkPartitionOfRowLens f hf hsum)).rowLen i = 0 := by
  rw [ofPartition_mkPartitionOfRowLens]
  exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le f hf hi

/-- Number of parts of `mkPartitionOfRowLens f hf hsum` is at most `k`. -/
theorem card_parts_mkPartitionOfRowLens_le {n k : ℕ} (f : Fin k → ℕ) (hf : Antitone f)
    (hsum : ∑ i, f i = n) :
    (mkPartitionOfRowLens f hf hsum).parts.card ≤ k := by
  rw [← YoungDiagram.colLen_zero_ofPartition, ofPartition_mkPartitionOfRowLens]
  exact YoungDiagram.colLen_zero_ofRowLensFin_le f hf

/-- When every entry of `f : Fin k → ℕ` is positive, `mkPartitionOfRowLens f hf hsum` has exactly
`k` parts. -/
theorem card_parts_mkPartitionOfRowLens_of_pos {n k : ℕ} (f : Fin k → ℕ) (hf : Antitone f)
    (hsum : ∑ i, f i = n) (hpos : ∀ i : Fin k, 0 < f i) :
    (mkPartitionOfRowLens f hf hsum).parts.card = k := by
  rw [← YoungDiagram.colLen_zero_ofPartition, ofPartition_mkPartitionOfRowLens,
    YoungDiagram.colLen_ofRowLensFin]
  have hfilt : Finset.univ.filter (fun i : Fin k ↦ 0 < f i) = Finset.univ :=
    Finset.filter_eq_self.mpr fun i _ ↦ hpos i
  rw [hfilt, Finset.card_fin]

/-- When every entry of `f : Fin k → ℕ` is positive, the decreasingly sorted parts list of
`mkPartitionOfRowLens f hf hsum` is `List.ofFn f`. -/
theorem sort_parts_mkPartitionOfRowLens_of_pos {n k : ℕ} (f : Fin k → ℕ) (hf : Antitone f)
    (hsum : ∑ i, f i = n) (hpos : ∀ i : Fin k, 0 < f i) :
    (mkPartitionOfRowLens f hf hsum).parts.sort (· ≥ ·) = List.ofFn f := by
  have hlen :
      ((mkPartitionOfRowLens f hf hsum).parts.sort (· ≥ ·)).length = (List.ofFn f).length := by
    rw [Multiset.length_sort, card_parts_mkPartitionOfRowLens_of_pos f hf hsum hpos,
      List.length_ofFn]
  refine List.ext_getElem hlen fun i hi1 hi2 ↦ ?_
  have hik : i < k := by simpa [List.length_ofFn] using hi2
  have hget := YoungDiagram.rowLen_ofPartition (mkPartitionOfRowLens f hf hsum) i
  rw [rowLen_mkPartitionOfRowLens_lt f hf hsum hik, List.getD_eq_getElem _ _ hi1] at hget
  rw [← hget, List.getElem_ofFn]

/-- Closed-form integer eigenvalue of `mkPartitionOfRowLens f hf hsum`:
`2 * partitionEigenvalueInt = ∑ i : Fin k, f i * (f i - 1 - 2 * i)`. -/
theorem two_mul_partitionEigenvalueInt_mkPartitionOfRowLens {n k : ℕ} (f : Fin k → ℕ)
    (hf : Antitone f) (hsum : ∑ i, f i = n) :
    2 * partitionEigenvalueInt (mkPartitionOfRowLens f hf hsum) =
      ∑ i : Fin k, (f i : ℤ) * ((f i : ℤ) - 1 - 2 * (i : ℤ)) := by
  rw [two_mul_partitionEigenvalueInt_eq_sum_range _
    (card_parts_mkPartitionOfRowLens_le f hf hsum), ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rowLen_mkPartitionOfRowLens_lt f hf hsum i.isLt]

/-- Closed-form real eigenvalue of `mkPartitionOfRowLens f hf hsum`:
`partitionEigenvalue = ∑ i : Fin k, f i * (f i - 2 * (i + 1) + 1) / 2`. -/
theorem partitionEigenvalue_mkPartitionOfRowLens {n k : ℕ} (f : Fin k → ℕ)
    (hf : Antitone f) (hsum : ∑ i, f i = n) :
    partitionEigenvalue (mkPartitionOfRowLens f hf hsum) =
      ∑ i : Fin k, ((f i : ℝ) * ((f i : ℝ) - 2 * ((i : ℝ) + 1) + 1)) / 2 := by
  rw [partitionEigenvalue_eq_sum_range _ (card_parts_mkPartitionOfRowLens_le f hf hsum),
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rowLen_mkPartitionOfRowLens_lt f hf hsum i.isLt]

end Papers.arxiv_2204_03153
