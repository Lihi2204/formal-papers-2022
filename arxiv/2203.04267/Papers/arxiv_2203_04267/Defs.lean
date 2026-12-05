module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Konan, "A Bijective Proof of a
   Generalization of the Non-Negative Crank-Odd Mex Identity", arXiv:2203.04267,
   https://arxiv.org/abs/2203.04267, DOI: https://doi.org/10.37236/11472. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.PartitionCrank.GeneratingSeries
public import PaperLib.Combinatorics.Young.NearBalanced

/-!
# Partition Statistics, Critical Indices, and Shifted-Staircase Mex Decompositions

This module formalizes the foundational partition definitions, Garvan's crank generating
function, Konan's critical index, the Frobenius-sequence Durfee decomposition, and the
shifted-staircase minimal-excludant decompositions for Isaac Konan, *A Bijective Proof of a
Generalization of the Non-Negative Crank-Odd Mex Identity* (`arXiv:2203.04267`), proved
entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical
`YoungDiagram` and `Nat.Partition` carriers.

## Main declarations

- `hasPartDiagram`, `hasPart`: part-containment predicates with fictitious part `0`.
- `crank_bounds`, `garvan_crank_genFun_paper`, `garvan_crank_genFun_prod_paper`: crank bounds
  and Garvan's crank generating function in `TauCeti.qPochhammerInf` and product forms.
- `IsOddMexPart`, `isOddMexPart_parity_iff`, `isOddMexPart_odd_iff`, `not_isOddMexFrom_iff`,
  `not_isOddMexPart_iff`: shifted minimal-excludant parity predicate `ℳ_j`.
- `partAtDiagram`, `partAt`: extended part sequences `ℕ → WithTop ℕ` (`0 ↦ ⊤`, `k + 1 ↦ rowLen k`).
- `konanCritIdx`, `AvoidsFrobPart`, `not_avoidsFrobPart_iff_partAt`: Konan's critical index
  `d_j^λ` and Frobenius arm-avoidance predicate `ℱ_j`.
- `ofFrobeniusSeq`, `equivFrobeniusSeq`, `partitionEquivFrobeniusSeq`, `remDurfeeFormula`,
  `rem_durfee_increasing_counterexample`: Frobenius-sequence Durfee decomposition and
  counterexample to the increasing-sequence typo in the Durfee remark.
- `card_shiftedStaircase_eq`, `card_shiftedStaircase_succ`, `mexFrom_decomp_equiv`,
  `oddMexDiagramEquiv`, `evenMexDiagramEquiv`: shifted-staircase `Δ_{j,k}` weight formulas and
  bijective `j`-mex decompositions preserving weight, length, and small parts `r ≤ j`.
- `sectionOne_witnesses`: concrete evaluation on `(5, 3, 2, 2) ⊢ 12`.

## Source correspondence

Source file: `main.tex` (lines 101–222):
- Line 117 &  (lines 120–125): `crank_bounds`, `garvan_crank_genFun_paper`,
  `garvan_crank_genFun_prod_paper`.
- Lines 144 & 161 (`𝒫_j`, `\overline{𝒫}_j`, `λ_0 = ∞`, `λ_{ℓ(λ)+1} = 0`): `hasPartDiagram`,
  `hasPart`, `partAtDiagram`, `partAt`.
-  (lines 154–159): `IsOddMexPart`, `isOddMexPart_parity_iff`,
  `isOddMexPart_odd_iff`, `sectionOne_witnesses`.
-  &  (lines 169–181): `konanCritIdx`, `konanCritIdx_eq_max`,
  `konanCritIdx_bounds`, `konanCritIdx_sub_succ_eq_zero_or_one`, `antitone_konanCritIdx`,
  `monotone_konanCritIdx_add`, `AvoidsFrobPart`, `avoidsFrobPart_iff_strict`,
  `not_avoidsFrobPart_iff`, `not_avoidsFrobPart_iff_partAt`, `avoidsFrobPart_iff_not_mem_sub`.
-  (lines 183–194): `ofFrobeniusSeq`, `equivFrobeniusSeq`,
  `colLen_zero_ofFrobeniusSeq`, `rowLen_ofFrobeniusSeq_lt`, `rowLen_ofFrobeniusSeq_ge`,
  `card_ofFrobeniusSeq`, `partitionEquivFrobeniusSeq`,
  `avoidsFrobPart_iff_not_mem_range_frobArm`, `remDurfeeFormula`,
  `rem_durfee_increasing_counterexample`.
- Lines 221–222, 248, 598 (`Δ_{j,k}` and `j`-mex decompositions): `card_shiftedStaircase_eq`,
  `card_shiftedStaircase_succ`, `mexFrom_decomp_equiv`, `oddMexDiagramEquiv`,
  `evenMexDiagramEquiv`.

## Formalization Notes

In  (`main.tex`, line 184), the inverse Durfee reconstruction states that
`(t, μ, ν)` consists of *increasing* sequences `μ` and `ν` of `t` non-negative integers; since
`μ_i = λ_i - i` and `ν_i = λ'_i - i` for a non-increasing partition `λ`, both `μ` and `ν` must
be *strictly decreasing* (`StrictAnti`). Evaluating `remDurfeeFormula` on `t = 2`, `μ = ![0, 1]`,
`ν = ![0, 1]` gives `1 < 3`, which is not antitone (`rem_durfee_increasing_counterexample`).
-/

public section

namespace Papers.arxiv_2203_04267

open YoungDiagram Nat.Partition
open scoped BigOperators Finset

/-! ### Part Containment with Fictitious Part `0` -/

/-- Part-containment predicate on `YoungDiagram` treating `0` as a fictitious part. -/
def hasPartDiagram (μ : YoungDiagram) (j : ℕ) : Prop := j = 0 ∨ 0 < μ.rowMult j

/-- Definitional unfolding of `hasPartDiagram`. -/
theorem hasPartDiagram_def (μ : YoungDiagram) (j : ℕ) :
    hasPartDiagram μ j ↔ j = 0 ∨ 0 < μ.rowMult j := by rfl

/-- Characterization of `hasPartDiagram`. -/
@[simp, grind =]
theorem hasPartDiagram_iff {μ : YoungDiagram} {j : ℕ} :
    hasPartDiagram μ j ↔ j = 0 ∨ 0 < μ.rowMult j := by rfl

/-- Decidability of `hasPartDiagram`. -/
instance instDecidablePredHasPartDiagram (μ : YoungDiagram) :
    DecidablePred (hasPartDiagram μ) :=
  fun j ↦ decidable_of_iff (j = 0 ∨ 0 < μ.rowMult j) hasPartDiagram_iff.symm

/-- Every Young diagram contains `0` as a fictitious part. -/
theorem hasPartDiagram_zero (μ : YoungDiagram) : hasPartDiagram μ 0 :=
  hasPartDiagram_iff.mpr (Or.inl rfl)

/-- For `j + 1`, `hasPartDiagram μ (j + 1)` holds iff `0 < μ.rowMult (j + 1)`. -/
theorem hasPartDiagram_succ (μ : YoungDiagram) (j : ℕ) :
    hasPartDiagram μ (j + 1) ↔ 0 < μ.rowMult (j + 1) := by simp

/-- For `j + 1`, `¬ hasPartDiagram μ (j + 1)` holds iff `μ.rowMult (j + 1) = 0`. -/
theorem not_hasPartDiagram_succ (μ : YoungDiagram) (j : ℕ) :
    ¬ hasPartDiagram μ (j + 1) ↔ μ.rowMult (j + 1) = 0 := by simp

/-- For `0 < j`, `hasPartDiagram μ j` holds iff `0 < μ.rowMult j`. -/
theorem hasPartDiagram_of_pos {μ : YoungDiagram} {j : ℕ} (hj : 0 < j) :
    hasPartDiagram μ j ↔ 0 < μ.rowMult j := by rw [hasPartDiagram_iff]; omega

/-- For `0 < j`, `¬ hasPartDiagram μ j` holds iff `μ.rowMult j = 0`. -/
theorem not_hasPartDiagram_of_pos {μ : YoungDiagram} {j : ℕ} (hj : 0 < j) :
    ¬ hasPartDiagram μ j ↔ μ.rowMult j = 0 := by rw [hasPartDiagram_iff]; omega

/-- The empty Young diagram contains only `0` as a fictitious part. -/
theorem hasPartDiagram_bot (j : ℕ) : hasPartDiagram ⊥ j ↔ j = 0 := by simp

/-- Part containment in `joinParts μ ν` is the disjunction of part containment in `μ` and `ν`. -/
theorem hasPartDiagram_joinParts (μ ν : YoungDiagram) (j : ℕ) :
    hasPartDiagram (joinParts μ ν) j ↔ hasPartDiagram μ j ∨ hasPartDiagram ν j := by
  simp only [hasPartDiagram_iff, rowMult_joinParts]; omega

/-- Part containment in `sdiffParts μ ν` holds iff `j = 0` or `ν.rowMult j < μ.rowMult j`. -/
theorem hasPartDiagram_sdiffParts (μ ν : YoungDiagram) (j : ℕ) :
    hasPartDiagram (sdiffParts μ ν) j ↔ j = 0 ∨ ν.rowMult j < μ.rowMult j := by
  simp only [hasPartDiagram_iff, rowMult_sdiffParts]; omega

/-- Part-containment predicate on `n.Partition` treating `0` as a fictitious part. -/
def hasPart {n : ℕ} (p : n.Partition) (j : ℕ) : Prop := j = 0 ∨ j ∈ p.parts

/-- Definitional unfolding of `hasPart`. -/
theorem hasPart_def {n : ℕ} (p : n.Partition) (j : ℕ) :
    hasPart p j ↔ j = 0 ∨ j ∈ p.parts := by rfl

/-- Characterization of `hasPart`. -/
@[simp, grind =]
theorem hasPart_iff {n : ℕ} {p : n.Partition} {j : ℕ} :
    hasPart p j ↔ j = 0 ∨ j ∈ p.parts := by rfl

/-- Decidability of `hasPart`. -/
instance instDecidablePredHasPart {n : ℕ} (p : n.Partition) : DecidablePred (hasPart p) :=
  fun j ↦ decidable_of_iff (j = 0 ∨ j ∈ p.parts) hasPart_iff.symm

/-- Every partition contains `0` as a fictitious part. -/
theorem hasPart_zero {n : ℕ} (p : n.Partition) : hasPart p 0 := hasPart_iff.mpr (Or.inl rfl)

/-- For `j + 1`, `hasPart p (j + 1)` holds iff `j + 1 ∈ p.parts`. -/
theorem hasPart_succ {n : ℕ} (p : n.Partition) (j : ℕ) :
    hasPart p (j + 1) ↔ j + 1 ∈ p.parts := by simp

/-- For `j + 1`, `¬ hasPart p (j + 1)` holds iff `j + 1 ∉ p.parts`. -/
theorem not_hasPart_succ {n : ℕ} (p : n.Partition) (j : ℕ) :
    ¬ hasPart p (j + 1) ↔ j + 1 ∉ p.parts := by simp

/-- For `0 < j`, `hasPart p j` holds iff `j ∈ p.parts`. -/
theorem hasPart_of_pos {n : ℕ} {p : n.Partition} {j : ℕ} (hj : 0 < j) :
    hasPart p j ↔ j ∈ p.parts := by
  rw [hasPart_iff]; exact ⟨fun h ↦ h.resolve_left hj.ne', Or.inr⟩

/-- For `0 < j`, `¬ hasPart p j` holds iff `j ∉ p.parts`. -/
theorem not_hasPart_of_pos {n : ℕ} {p : n.Partition} {j : ℕ} (hj : 0 < j) :
    ¬ hasPart p j ↔ j ∉ p.parts := by rw [hasPart_of_pos hj]

/-- Every partition of `0` contains only `0` as a fictitious part. -/
theorem hasPart_of_zero (p : Nat.Partition 0) (j : ℕ) : hasPart p j ↔ j = 0 := by simp

/-- `hasPartDiagram` on `YoungDiagram.ofPartition p` agrees with `hasPart p`. -/
theorem hasPartDiagram_ofPartition {n : ℕ} (p : n.Partition) (j : ℕ) :
    hasPartDiagram (YoungDiagram.ofPartition p) j ↔ hasPart p j := by
  rw [hasPartDiagram_iff, hasPart_iff, YoungDiagram.rowMult_ofPartition, Multiset.count_pos]

/-- `hasPart` on `μ.toPartition h` agrees with `hasPartDiagram μ`. -/
theorem hasPart_toPartition {n : ℕ} (μ : YoungDiagram) (h : μ.card = n) (j : ℕ) :
    hasPart (μ.toPartition h) j ↔ hasPartDiagram μ j := by
  rw [← hasPartDiagram_ofPartition, YoungDiagram.ofPartition_toPartition]

/-! ### Crank Bounds and Garvan's Generating Function -/

/-- Two-sided crank bound `-(n : ℤ) ≤ p.crank ∧ p.crank ≤ n` for every partition `p` of `n`. -/
theorem crank_bounds {n : ℕ} (p : n.Partition) : -(n : ℤ) ≤ p.crank ∧ p.crank ≤ n :=
  ⟨p.neg_le_crank, p.crank_le⟩

/-- **Garvan's crank generating function** in $q$-Pochhammer form for `‖q‖ < 1`, `x ≠ 0`,
`‖q * x‖ < 1`, and `‖q * x⁻¹‖ < 1`. -/
theorem garvan_crank_genFun_paper {q x : ℂ} (hq : ‖q‖ < 1) (hx : x ≠ 0)
    (hqx : ‖q * x‖ < 1) (hqxinv : ‖q * x⁻¹‖ < 1) :
    (x - 1) * q + ∑' n : ℕ, (∑ p : n.Partition, x ^ p.crank) * q ^ n =
        ∑' n : ℕ, (∑ m ∈ Finset.Icc (-(n : ℤ)) n, (crankCount m n : ℂ) * x ^ m) * q ^ n ∧
      ∑' n : ℕ, (∑ m ∈ Finset.Icc (-(n : ℤ)) n, (crankCount m n : ℂ) * x ^ m) * q ^ n =
        TauCeti.qPochhammerInf q q /
          (TauCeti.qPochhammerInf (q * x) q * TauCeti.qPochhammerInf (q * x⁻¹) q) := by
  have h1 := garvan_crank_genFun hq hx hqx hqxinv
  have h2 := crankCount_genFun hq hx hqx hqxinv
  exact ⟨h1.trans h2.symm, h2⟩

/-- **Garvan's crank generating function** in explicit infinite-product form for `‖q‖ < 1`,
`x ≠ 0`, `‖q * x‖ < 1`, and `‖q * x⁻¹‖ < 1`. -/
theorem garvan_crank_genFun_prod_paper {q x : ℂ} (hq : ‖q‖ < 1) (hx : x ≠ 0)
    (hqx : ‖q * x‖ < 1) (hqxinv : ‖q * x⁻¹‖ < 1) :
    (x - 1) * q + ∑' n : ℕ, (∑ p : n.Partition, x ^ p.crank) * q ^ n =
        ∑' n : ℕ, (∑ m ∈ Finset.Icc (-(n : ℤ)) n, (crankCount m n : ℂ) * x ^ m) * q ^ n ∧
      ∑' n : ℕ, (∑ m ∈ Finset.Icc (-(n : ℤ)) n, (crankCount m n : ℂ) * x ^ m) * q ^ n =
        (∏' k : ℕ, (1 - q ^ (k + 1))) /
          ((∏' k : ℕ, (1 - q * x * q ^ k)) * ∏' k : ℕ, (1 - q * x⁻¹ * q ^ k)) := by
  have h1 := garvan_crank_genFun hq hx hqx hqxinv
  have h2 := crankCount_genFun hq hx hqx hqxinv
  have h3 := garvan_crank_genFun_prod hq hx hqx hqxinv
  exact ⟨h1.trans h2.symm, h2.trans (h1.symm.trans h3)⟩

/-! ### Shifted Minimal Excludant Parity Predicate `IsOddMexPart` -/

/-- Parity characterization of `YoungDiagram.IsOddMexFrom`. -/
theorem isOddMexFrom_parity_iff (μ : YoungDiagram) (j : ℕ) :
    μ.IsOddMexFrom j ↔ μ.mexFrom j % 2 ≠ j % 2 := by
  rw [YoungDiagram.isOddMexFrom_iff]
  have hlt := YoungDiagram.lt_mexFrom j μ
  exact ⟨fun ⟨k, hk⟩ ↦ by omega, fun hne ↦ ⟨(μ.mexFrom j - j - 1) / 2, by omega⟩⟩

/-- Complementary characterization: `¬ μ.IsOddMexFrom j` iff `μ.mexFrom j = j + 2 * k + 2`. -/
theorem not_isOddMexFrom_iff {μ : YoungDiagram} {j : ℕ} :
    ¬ μ.IsOddMexFrom j ↔ ∃ k : ℕ, μ.mexFrom j = j + 2 * k + 2 := by
  rw [isOddMexFrom_parity_iff, not_ne_iff]
  have hlt := YoungDiagram.lt_mexFrom j μ
  exact ⟨fun heq ↦ ⟨(μ.mexFrom j - j - 2) / 2, by omega⟩, fun ⟨k, hk⟩ ↦ by omega⟩

/-- Shifted odd-mex predicate `ℳ_j` on `n.Partition`. -/
def IsOddMexPart {n : ℕ} (p : n.Partition) (j : ℕ) : Prop :=
  (YoungDiagram.ofPartition p).IsOddMexFrom j

/-- Definitional unfolding of `IsOddMexPart`. -/
theorem isOddMexPart_def {n : ℕ} (p : n.Partition) (j : ℕ) :
    IsOddMexPart p j ↔ (YoungDiagram.ofPartition p).IsOddMexFrom j := by rfl

/-- Characterization of `IsOddMexPart` via `p.mexFrom j = j + 2 * k + 1`. -/
@[simp, grind =]
theorem isOddMexPart_iff {n : ℕ} {p : n.Partition} {j : ℕ} :
    IsOddMexPart p j ↔ ∃ k : ℕ, p.mexFrom j = j + 2 * k + 1 := by
  rw [isOddMexPart_def, YoungDiagram.isOddMexFrom_iff, Nat.Partition.mexFrom_def]

/-- `YoungDiagram.IsOddMexFrom` on `YoungDiagram.ofPartition p` agrees with `IsOddMexPart p`. -/
theorem isOddMexPart_ofPartition {n : ℕ} (p : n.Partition) (j : ℕ) :
    (YoungDiagram.ofPartition p).IsOddMexFrom j ↔ IsOddMexPart p j := by rfl

/-- `IsOddMexPart` on `μ.toPartition h` agrees with `μ.IsOddMexFrom`. -/
theorem isOddMexPart_toPartition {n : ℕ} (μ : YoungDiagram) (h : μ.card = n) (j : ℕ) :
    IsOddMexPart (μ.toPartition h) j ↔ μ.IsOddMexFrom j := by
  rw [isOddMexPart_def, YoungDiagram.ofPartition_toPartition]

/-- Parity characterization: `IsOddMexPart p j` iff `p.mexFrom j % 2 ≠ j % 2`. -/
theorem isOddMexPart_parity_iff {n : ℕ} (p : n.Partition) (j : ℕ) :
    IsOddMexPart p j ↔ p.mexFrom j % 2 ≠ j % 2 := by
  rw [isOddMexPart_def, isOddMexFrom_parity_iff, Nat.Partition.mexFrom_def]

/-- Oddness characterization: `IsOddMexPart p j` iff `Odd (p.mexFrom j - j)`. -/
theorem isOddMexPart_odd_iff {n : ℕ} (p : n.Partition) (j : ℕ) :
    IsOddMexPart p j ↔ Odd (p.mexFrom j - j) := by
  rw [isOddMexPart_def, YoungDiagram.isOddMexFrom_def, Nat.Partition.mexFrom_def]

/-- Complementary characterization: `¬ IsOddMexPart p j` iff `p.mexFrom j = j + 2 * k + 2`. -/
theorem not_isOddMexPart_iff {n : ℕ} {p : n.Partition} {j : ℕ} :
    ¬ IsOddMexPart p j ↔ ∃ k : ℕ, p.mexFrom j = j + 2 * k + 2 := by
  rw [isOddMexPart_def, not_isOddMexFrom_iff, Nat.Partition.mexFrom_def]

/-- Decidability of `IsOddMexPart`. -/
noncomputable instance instDecidablePredIsOddMexPart {n : ℕ} (p : n.Partition) :
    DecidablePred (IsOddMexPart p) :=
  fun j ↦ decidable_of_iff (p.mexFrom j % 2 ≠ j % 2) (isOddMexPart_parity_iff p j).symm

/-! ### Extended Part Sequences `partAtDiagram` and `partAt` -/

/-- Extended part sequence `ℕ → WithTop ℕ` on `YoungDiagram` (`0 ↦ ⊤`, `k + 1 ↦ rowLen k`). -/
def partAtDiagram (μ : YoungDiagram) (i : ℕ) : WithTop ℕ :=
  match i with
  | 0 => ⊤
  | k + 1 => (μ.rowLen k : WithTop ℕ)

/-- Definitional unfolding of `partAtDiagram`. -/
theorem partAtDiagram_def (μ : YoungDiagram) (i : ℕ) :
    partAtDiagram μ i = match i with | 0 => ⊤ | k + 1 => (μ.rowLen k : WithTop ℕ) := by rfl

/-- Evaluation of `partAtDiagram` at `0`. -/
@[simp, grind =]
theorem partAtDiagram_zero (μ : YoungDiagram) : partAtDiagram μ 0 = ⊤ := by rfl

/-- Evaluation of `partAtDiagram` at `i + 1`. -/
@[simp, grind =]
theorem partAtDiagram_succ (μ : YoungDiagram) (i : ℕ) :
    partAtDiagram μ (i + 1) = (μ.rowLen i : WithTop ℕ) := by rfl

/-- The extended part sequence `partAtDiagram μ` is antitone. -/
theorem antitone_partAtDiagram (μ : YoungDiagram) : Antitone (partAtDiagram μ) := by
  refine antitone_nat_of_succ_le fun i ↦ ?_
  cases i with
  | zero => simp
  | succ k =>
    rw [partAtDiagram_succ, partAtDiagram_succ]
    exact_mod_cast μ.rowLen_anti k (k + 1) (Nat.le_succ k)

/-- For `i ≤ μ.colLen 0`, `0 < partAtDiagram μ i`. -/
theorem partAtDiagram_pos_of_le_colLen_zero {μ : YoungDiagram} {i : ℕ} (hi : i ≤ μ.colLen 0) :
    0 < partAtDiagram μ i := by
  cases i with
  | zero => rw [partAtDiagram_zero]; exact WithTop.coe_lt_top 0
  | succ k =>
    rw [partAtDiagram_succ, ← Nat.cast_zero]
    exact Nat.cast_lt.mpr (by
      rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]; omega)

/-- For `μ.colLen 0 < i`, `partAtDiagram μ i = 0`. -/
theorem partAtDiagram_eq_zero_of_colLen_zero_lt {μ : YoungDiagram} {i : ℕ}
    (hi : μ.colLen 0 < i) : partAtDiagram μ i = 0 := by
  cases i with
  | zero => omega
  | succ k =>
    rw [partAtDiagram_succ]
    exact congrArg Nat.cast (YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega))

/-- Extended part sequence `ℕ → WithTop ℕ` associated to `p : n.Partition`. -/
def partAt {n : ℕ} (p : n.Partition) (i : ℕ) : WithTop ℕ :=
  partAtDiagram (YoungDiagram.ofPartition p) i

/-- Definitional unfolding of `partAt`. -/
theorem partAt_def {n : ℕ} (p : n.Partition) (i : ℕ) :
    partAt p i = partAtDiagram (YoungDiagram.ofPartition p) i := by rfl

/-- Evaluation of `partAt` at `0`. -/
@[simp, grind =]
theorem partAt_zero {n : ℕ} (p : n.Partition) : partAt p 0 = ⊤ := by rfl

/-- Evaluation of `partAt` at `i + 1`. -/
@[simp, grind =]
theorem partAt_succ {n : ℕ} (p : n.Partition) (i : ℕ) :
    partAt p (i + 1) = ((YoungDiagram.ofPartition p).rowLen i : WithTop ℕ) := by rfl

/-- `partAt` on `μ.toPartition h` agrees with `partAtDiagram μ`. -/
theorem partAt_toPartition {n : ℕ} (μ : YoungDiagram) (h : μ.card = n) (i : ℕ) :
    partAt (μ.toPartition h) i = partAtDiagram μ i := by
  rw [partAt_def, YoungDiagram.ofPartition_toPartition]

/-- The extended part sequence `partAt p` is antitone. -/
theorem antitone_partAt {n : ℕ} (p : n.Partition) : Antitone (partAt p) :=
  fun _ _ h ↦ by rw [partAt_def, partAt_def]; exact antitone_partAtDiagram _ h

/-- For `i ≤ p.parts.card`, `0 < partAt p i`. -/
theorem partAt_pos_of_le_card_parts {n i : ℕ} (p : n.Partition) (hi : i ≤ p.parts.card) :
    0 < partAt p i := by
  rw [partAt_def]
  exact partAtDiagram_pos_of_le_colLen_zero (by rw [YoungDiagram.colLen_zero_ofPartition]; exact hi)

/-- For `p.parts.card < i`, `partAt p i = 0`. -/
theorem partAt_eq_zero_of_card_parts_lt {n i : ℕ} (p : n.Partition) (hi : p.parts.card < i) :
    partAt p i = 0 := by
  rw [partAt_def]
  exact partAtDiagram_eq_zero_of_colLen_zero_lt
    (by rw [YoungDiagram.colLen_zero_ofPartition]; exact hi)

/-! ### Konan's Critical Index and Frobenius-Top Avoidance -/

/-- Upper bound `μ.frobeniusCritIdx j ≤ μ.colLen 0` on `YoungDiagram`. -/
theorem frobeniusCritIdx_le_colLen_zero (μ : YoungDiagram) (j : ℕ) :
    μ.frobeniusCritIdx j ≤ μ.colLen 0 := by
  rcases Nat.eq_zero_or_pos (μ.frobeniusCritIdx j) with h0 | hpos
  · omega
  · have hmem : (μ.frobeniusCritIdx j - 1, μ.frobeniusCritIdx j - 1 + j) ∈ μ :=
      YoungDiagram.lt_frobeniusCritIdx_iff.mp (Nat.sub_lt hpos Nat.one_pos)
    have hlt := YoungDiagram.lt_colLen_zero_of_mem hmem; omega

/-- Characterizing row-length bounds for `μ.frobeniusCritIdx j` on `YoungDiagram`. -/
theorem frobeniusCritIdx_bounds (μ : YoungDiagram) (j : ℕ) :
    (0 < μ.frobeniusCritIdx j →
      μ.frobeniusCritIdx j + j ≤ μ.rowLen (μ.frobeniusCritIdx j - 1)) ∧
      μ.rowLen (μ.frobeniusCritIdx j) < μ.frobeniusCritIdx j + 1 + j := by
  constructor
  · intro hpos
    have hrow := YoungDiagram.lt_frobeniusCritIdx_iff_le_rowLen.mp
      (Nat.sub_lt hpos Nat.one_pos : μ.frobeniusCritIdx j - 1 < μ.frobeniusCritIdx j)
    rwa [Nat.sub_add_cancel hpos] at hrow
  · by_contra! hle
    exact lt_irrefl (μ.frobeniusCritIdx j)
      (YoungDiagram.lt_frobeniusCritIdx_iff_le_rowLen.mpr (by omega))

/-- Strict-inequality characterization of `YoungDiagram.AvoidsFrobeniusTop`. -/
theorem avoidsFrobeniusTop_iff_strict (μ : YoungDiagram) (j : ℕ) :
    μ.AvoidsFrobeniusTop j ↔
      (0 < μ.frobeniusCritIdx j →
        μ.frobeniusCritIdx j + j < μ.rowLen (μ.frobeniusCritIdx j - 1)) := by
  rw [YoungDiagram.avoidsFrobeniusTop_iff, YoungDiagram.mem_frobeniusTop_iff_frobeniusCritIdx]
  have hle := (frobeniusCritIdx_bounds μ j).1
  refine ⟨fun hnot hpos ↦ ?_, fun hlt ⟨hpos, heq⟩ ↦ by have := hlt hpos; omega⟩
  have hne : μ.rowLen (μ.frobeniusCritIdx j - 1) ≠ μ.frobeniusCritIdx j + j :=
    fun heq ↦ hnot ⟨hpos, heq⟩
  have hle' := hle hpos; omega

/-- Negated characterization of `YoungDiagram.AvoidsFrobeniusTop` via `frobeniusCritIdx`. -/
theorem not_avoidsFrobeniusTop_iff (μ : YoungDiagram) (j : ℕ) :
    ¬ μ.AvoidsFrobeniusTop j ↔
      0 < μ.frobeniusCritIdx j ∧
        μ.rowLen (μ.frobeniusCritIdx j - 1) = μ.frobeniusCritIdx j + j := by
  rw [YoungDiagram.avoidsFrobeniusTop_iff, not_not,
    YoungDiagram.mem_frobeniusTop_iff_frobeniusCritIdx]

/-- Konan's critical index `d_j(p)` on `n.Partition`. -/
def konanCritIdx {n : ℕ} (p : n.Partition) (j : ℕ) : ℕ :=
  (YoungDiagram.ofPartition p).frobeniusCritIdx j

/-- Definitional unfolding of `konanCritIdx`. -/
theorem konanCritIdx_def {n : ℕ} (p : n.Partition) (j : ℕ) :
    konanCritIdx p j = (YoungDiagram.ofPartition p).frobeniusCritIdx j := by rfl

/-- `YoungDiagram.frobeniusCritIdx` on `YoungDiagram.ofPartition p` agrees with `konanCritIdx`. -/
theorem frobeniusCritIdx_ofPartition {n : ℕ} (p : n.Partition) (j : ℕ) :
    (YoungDiagram.ofPartition p).frobeniusCritIdx j = konanCritIdx p j := by rfl

/-- `konanCritIdx` on `μ.toPartition h` agrees with `μ.frobeniusCritIdx`. -/
@[simp]
theorem konanCritIdx_toPartition {n : ℕ} (μ : YoungDiagram) (h : μ.card = n) (j : ℕ) :
    konanCritIdx (μ.toPartition h) j = μ.frobeniusCritIdx j := by
  rw [konanCritIdx_def, YoungDiagram.ofPartition_toPartition]

/-- Upper bound `konanCritIdx p j ≤ p.parts.card`. -/
theorem konanCritIdx_le_card_parts {n : ℕ} (p : n.Partition) (j : ℕ) :
    konanCritIdx p j ≤ p.parts.card := by
  rw [konanCritIdx_def, ← YoungDiagram.colLen_zero_ofPartition]
  exact frobeniusCritIdx_le_colLen_zero (YoungDiagram.ofPartition p) j

/-- Finite-maximum characterization of `konanCritIdx` via `partAt`. -/
theorem konanCritIdx_eq_max {n : ℕ} (p : n.Partition) (j : ℕ) :
    konanCritIdx p j =
      ((Finset.Iic p.parts.card).filter fun i ↦
        ((i + j : ℕ) : WithTop ℕ) ≤ partAt p i).max'
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le _), by simp⟩⟩ := by
  have hset :
      ((Finset.Iic p.parts.card).filter fun i ↦ ((i + j : ℕ) : WithTop ℕ) ≤ partAt p i) =
        Finset.Iic (konanCritIdx p j) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_Iic]
    cases i with
    | zero => simp [partAt_zero]
    | succ k =>
      simp only [partAt_succ, Nat.cast_le]
      constructor
      · rintro ⟨_, hle⟩
        have hlt : k < (YoungDiagram.ofPartition p).frobeniusCritIdx j :=
          YoungDiagram.lt_frobeniusCritIdx_iff_le_rowLen.mpr (by omega)
        rw [← konanCritIdx_def p j] at hlt; omega
      · intro hle
        refine ⟨hle.trans (konanCritIdx_le_card_parts p j), ?_⟩
        have hlt : k < (YoungDiagram.ofPartition p).frobeniusCritIdx j := by
          rw [← konanCritIdx_def p j]; omega
        have hrow := YoungDiagram.lt_frobeniusCritIdx_iff_le_rowLen.mp hlt; omega
  have hne : (Finset.Iic (konanCritIdx p j)).Nonempty := ⟨0, Finset.mem_Iic.mpr (Nat.zero_le _)⟩
  have hmax : (Finset.Iic (konanCritIdx p j)).max' hne = konanCritIdx p j :=
    le_antisymm (Finset.max'_le _ _ _ fun _ hx ↦ Finset.mem_Iic.mp hx)
      (Finset.le_max' _ _ (Finset.mem_Iic.mpr le_rfl))
  symm; simpa only [hset] using hmax

/-- Characterizing row-length bounds for `konanCritIdx p j`. -/
theorem konanCritIdx_bounds {n : ℕ} (p : n.Partition) (j : ℕ) :
    (0 < konanCritIdx p j →
      konanCritIdx p j + j ≤
        (YoungDiagram.ofPartition p).rowLen (konanCritIdx p j - 1)) ∧
      (YoungDiagram.ofPartition p).rowLen (konanCritIdx p j) < konanCritIdx p j + 1 + j := by
  rw [konanCritIdx_def]; exact frobeniusCritIdx_bounds (YoungDiagram.ofPartition p) j

/-- Unit-step difference property: `konanCritIdx p j - konanCritIdx p (j + 1) ∈ {0, 1}`. -/
theorem konanCritIdx_sub_succ_eq_zero_or_one {n : ℕ} (p : n.Partition) (j : ℕ) :
    konanCritIdx p j - konanCritIdx p (j + 1) = 0 ∨
      konanCritIdx p j - konanCritIdx p (j + 1) = 1 := by
  rw [konanCritIdx_def, konanCritIdx_def]
  rcases (YoungDiagram.ofPartition p).frobeniusCritIdx_eq_or_eq_succ j with h | h <;> simp [h]

/-- The critical-index sequence `j ↦ konanCritIdx p j` is antitone. -/
theorem antitone_konanCritIdx {n : ℕ} (p : n.Partition) : Antitone (konanCritIdx p) :=
  fun _ _ h ↦ by
    rw [konanCritIdx_def, konanCritIdx_def]
    exact (YoungDiagram.ofPartition p).frobeniusCritIdx_anti h

/-- The shifted critical-index sequence `j ↦ konanCritIdx p j + j` is monotone. -/
theorem monotone_konanCritIdx_add {n : ℕ} (p : n.Partition) :
    Monotone (fun j ↦ konanCritIdx p j + j) :=
  fun _ _ h ↦ by
    dsimp only; rw [konanCritIdx_def, konanCritIdx_def]
    exact (YoungDiagram.ofPartition p).monotone_frobeniusCritIdx_add h

/-- Top-row Frobenius avoidance predicate `ℱ_j` on `n.Partition`. -/
def AvoidsFrobPart {n : ℕ} (p : n.Partition) (j : ℕ) : Prop :=
  (YoungDiagram.ofPartition p).AvoidsFrobeniusTop j

/-- Definitional unfolding of `AvoidsFrobPart`. -/
theorem avoidsFrobPart_def {n : ℕ} (p : n.Partition) (j : ℕ) :
    AvoidsFrobPart p j ↔ (YoungDiagram.ofPartition p).AvoidsFrobeniusTop j := by rfl

/-- Characterization of `AvoidsFrobPart` via `frobeniusTop`. -/
@[simp, grind =]
theorem avoidsFrobPart_iff {n : ℕ} {p : n.Partition} {j : ℕ} :
    AvoidsFrobPart p j ↔ j ∉ (YoungDiagram.ofPartition p).frobeniusTop := by
  rw [avoidsFrobPart_def, YoungDiagram.avoidsFrobeniusTop_iff]

/-- Decidability of `AvoidsFrobPart`. -/
instance instDecidablePredAvoidsFrobPart {n : ℕ} (p : n.Partition) :
    DecidablePred (AvoidsFrobPart p) :=
  fun j ↦ decidable_of_iff (j ∉ (YoungDiagram.ofPartition p).frobeniusTop)
    avoidsFrobPart_iff.symm

/-- `YoungDiagram.AvoidsFrobeniusTop` on `YoungDiagram.ofPartition p` agrees with
`AvoidsFrobPart p`. -/
theorem avoidsFrobPart_ofPartition {n : ℕ} (p : n.Partition) (j : ℕ) :
    (YoungDiagram.ofPartition p).AvoidsFrobeniusTop j ↔ AvoidsFrobPart p j := by rfl

/-- `AvoidsFrobPart` on `μ.toPartition h` agrees with `μ.AvoidsFrobeniusTop`. -/
theorem avoidsFrobPart_toPartition {n : ℕ} (μ : YoungDiagram) (h : μ.card = n) (j : ℕ) :
    AvoidsFrobPart (μ.toPartition h) j ↔ μ.AvoidsFrobeniusTop j := by
  rw [avoidsFrobPart_def, YoungDiagram.ofPartition_toPartition]

/-- Strict-inequality characterization of `AvoidsFrobPart`. -/
theorem avoidsFrobPart_iff_strict {n : ℕ} (p : n.Partition) (j : ℕ) :
    AvoidsFrobPart p j ↔
      (0 < konanCritIdx p j →
        konanCritIdx p j + j < (YoungDiagram.ofPartition p).rowLen (konanCritIdx p j - 1)) := by
  rw [avoidsFrobPart_def, konanCritIdx_def]
  exact avoidsFrobeniusTop_iff_strict (YoungDiagram.ofPartition p) j

/-- Negated characterization of `AvoidsFrobPart` via `konanCritIdx`. -/
theorem not_avoidsFrobPart_iff {n : ℕ} (p : n.Partition) (j : ℕ) :
    ¬ AvoidsFrobPart p j ↔
      0 < konanCritIdx p j ∧
        (YoungDiagram.ofPartition p).rowLen (konanCritIdx p j - 1) = konanCritIdx p j + j := by
  rw [avoidsFrobPart_def, konanCritIdx_def]
  exact not_avoidsFrobeniusTop_iff (YoungDiagram.ofPartition p) j

/-- Uniform extended-sequence characterization of `¬ AvoidsFrobPart p j` via `partAt`. -/
theorem not_avoidsFrobPart_iff_partAt {n : ℕ} (p : n.Partition) (j : ℕ) :
    ¬ AvoidsFrobPart p j ↔
      partAt p (konanCritIdx p j) = ((konanCritIdx p j + j : ℕ) : WithTop ℕ) := by
  rw [not_avoidsFrobPart_iff]
  cases h : konanCritIdx p j with
  | zero => simp
  | succ k => rw [partAt_succ, Nat.cast_inj]; simp

/-- Difference-set characterization of `AvoidsFrobPart` over `ℤ`. -/
theorem avoidsFrobPart_iff_not_mem_sub {n : ℕ} (p : n.Partition) (j : ℕ) :
    AvoidsFrobPart p j ↔
      (j : ℤ) ∉ (Finset.Icc 1 p.parts.card).image fun i ↦
        ((YoungDiagram.ofPartition p).rowLen (i - 1) : ℤ) - i := by
  rw [avoidsFrobPart_iff, Finset.mem_image, not_exists]
  constructor
  · intro hnot i ⟨hi, heq⟩
    rw [Finset.mem_Icc] at hi
    have hlt_dur : i - 1 < (YoungDiagram.ofPartition p).durfee := by
      rw [YoungDiagram.lt_durfee_iff, YoungDiagram.mem_iff_lt_rowLen]; omega
    have harm : (YoungDiagram.ofPartition p).frobeniusArm (i - 1) = j := by
      rw [YoungDiagram.frobeniusArm_eq_rowLen_sub]; omega
    exact hnot (YoungDiagram.mem_frobeniusTop_iff.mpr ⟨i - 1, hlt_dur, harm⟩)
  · intro hforall hmem
    obtain ⟨k, hk, harm⟩ := YoungDiagram.mem_frobeniusTop_iff.mp hmem
    have hk_col : k < p.parts.card := by
      rw [← YoungDiagram.colLen_zero_ofPartition]
      exact YoungDiagram.lt_colLen_zero_of_mem (YoungDiagram.lt_durfee_iff.mp hk)
    have hrow : k + 1 ≤ (YoungDiagram.ofPartition p).rowLen k :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.lt_durfee_iff.mp hk)
    have hsub :
        ((YoungDiagram.ofPartition p).rowLen ((k + 1) - 1) : ℤ) - (k + 1 : ℕ) = (j : ℤ) := by
      rw [YoungDiagram.frobeniusArm_eq_rowLen_sub] at harm; rw [Nat.add_sub_cancel]; omega
    exact hforall (k + 1) ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hsub⟩

/-! ### Frobenius-Sequence Durfee Decomposition and Reconstruction Discrepancy -/

/-- Reconstructs a `YoungDiagram` from Durfee size `t` and strictly decreasing sequences
`μ, ν : Fin t → ℕ`. -/
def ofFrobeniusSeq {t : ℕ} (μ ν : Fin t → ℕ) (hμ : StrictAnti μ) (hν : StrictAnti ν) :
    YoungDiagram :=
  YoungDiagram.ofFrobenius μ ν hμ hν

/-- Definitional unfolding of `ofFrobeniusSeq`. -/
theorem ofFrobeniusSeq_def {t : ℕ} (μ ν : Fin t → ℕ) (hμ : StrictAnti μ) (hν : StrictAnti ν) :
    ofFrobeniusSeq μ ν hμ hν = YoungDiagram.ofFrobenius μ ν hμ hν := by rfl

/-- Canonical equivalence between `YoungDiagram` and Frobenius-sequence triples `(t, μ, ν)`. -/
def equivFrobeniusSeq :
    YoungDiagram ≃
      Σ t : ℕ, {p : (Fin t → ℕ) × (Fin t → ℕ) // StrictAnti p.1 ∧ StrictAnti p.2} where
  toFun μ :=
    ⟨μ.durfeeLen, ⟨(μ.frobArm, μ.frobLeg), μ.strictAnti_frobArm, μ.strictAnti_frobLeg⟩⟩
  invFun x := ofFrobeniusSeq x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2
  left_inv := YoungDiagram.ofFrobenius_frobArm_frobLeg
  right_inv := fun ⟨t, ⟨⟨μ, ν⟩, hμ, hν⟩⟩ ↦ by
    have haux : ∀ (d : ℕ) (arm leg : Fin d → ℕ) (harm_anti : StrictAnti arm)
        (hleg_anti : StrictAnti leg) (hd : d = t)
        (harm : ∀ i : Fin d, arm i = μ (i.cast hd))
        (hleg : ∀ j : Fin d, leg j = ν (j.cast hd)),
        (⟨d, ⟨(arm, leg), harm_anti, hleg_anti⟩⟩ :
          Σ k : ℕ, {p : (Fin k → ℕ) × (Fin k → ℕ) // StrictAnti p.1 ∧ StrictAnti p.2}) =
        ⟨t, ⟨(μ, ν), hμ, hν⟩⟩ := fun d arm leg harm_anti hleg_anti hd harm hleg ↦ by
      subst hd
      exact congrArg (Sigma.mk d) (Subtype.ext (Prod.ext
        (funext fun i ↦ by simpa using harm i) (funext fun j ↦ by simpa using hleg j)))
    exact haux (ofFrobenius μ ν hμ hν).durfeeLen (ofFrobenius μ ν hμ hν).frobArm
      (ofFrobenius μ ν hμ hν).frobLeg (ofFrobenius μ ν hμ hν).strictAnti_frobArm
      (ofFrobenius μ ν hμ hν).strictAnti_frobLeg (durfeeLen_ofFrobenius μ ν hμ hν)
      (frobArm_ofFrobenius μ ν hμ hν) (frobLeg_ofFrobenius μ ν hμ hν)

/-- `equivFrobeniusSeq` agrees with `YoungDiagram.equivFrobenius`. -/
theorem equivFrobeniusSeq_eq_equivFrobenius :
    equivFrobeniusSeq = YoungDiagram.equivFrobenius := by
  refine Equiv.ext fun μ ↦ YoungDiagram.equivFrobenius.symm.injective ?_
  rw [YoungDiagram.equivFrobenius.symm_apply_apply, YoungDiagram.equivFrobenius_symm_apply]
  exact YoungDiagram.ofFrobenius_frobArm_frobLeg μ

/-- Forward evaluation of `equivFrobeniusSeq`. -/
theorem equivFrobeniusSeq_apply (μ : YoungDiagram) :
    equivFrobeniusSeq μ =
      ⟨μ.durfeeLen, ⟨(μ.frobArm, μ.frobLeg), μ.strictAnti_frobArm, μ.strictAnti_frobLeg⟩⟩ := by
  rfl

/-- First component of `equivFrobeniusSeq μ` is `μ.durfeeLen`. -/
@[simp]
theorem equivFrobeniusSeq_fst (μ : YoungDiagram) : (equivFrobeniusSeq μ).1 = μ.durfeeLen := by
  rfl

/-- Inverse evaluation of `equivFrobeniusSeq`. -/
@[simp]
theorem equivFrobeniusSeq_symm_apply
    (x : Σ t : ℕ, {p : (Fin t → ℕ) × (Fin t → ℕ) // StrictAnti p.1 ∧ StrictAnti p.2}) :
    equivFrobeniusSeq.symm x = ofFrobeniusSeq x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 := by rfl

/-- Number of rows `colLen 0` of `ofFrobeniusSeq μ ν hμ hν`. -/
theorem colLen_zero_ofFrobeniusSeq {t : ℕ} (μ ν : Fin t → ℕ) (hμ : StrictAnti μ)
    (hν : StrictAnti ν) :
    (ofFrobeniusSeq μ ν hμ hν).colLen 0 = if ht : 0 < t then ν ⟨0, ht⟩ + 1 else 0 := by
  rw [ofFrobeniusSeq_def]
  split_ifs with ht
  · simpa using colLen_ofFrobenius_of_lt μ ν hμ hν ⟨0, ht⟩
  · have hbot : ofFrobenius μ ν hμ hν = ⊥ :=
      durfeeLen_eq_zero_iff.mp (by rw [durfeeLen_ofFrobenius]; omega)
    rw [hbot, colLen_bot]

/-- Row length of `ofFrobeniusSeq μ ν hμ hν` at `i < t` equals `μ ⟨i, hi⟩ + (i + 1)`. -/
theorem rowLen_ofFrobeniusSeq_lt {t : ℕ} (μ ν : Fin t → ℕ) (hμ : StrictAnti μ)
    (hν : StrictAnti ν) {i : ℕ} (hi : i < t) :
    (ofFrobeniusSeq μ ν hμ hν).rowLen i = μ ⟨i, hi⟩ + (i + 1) := by
  rw [ofFrobeniusSeq_def]; simpa [Nat.add_assoc] using rowLen_ofFrobenius_of_lt μ ν hμ hν ⟨i, hi⟩

/-- Row length of `ofFrobeniusSeq μ ν hμ hν` at `t ≤ i` equals `#{u : Fin t | i < ν u + u + 1}`. -/
theorem rowLen_ofFrobeniusSeq_ge {t : ℕ} (μ ν : Fin t → ℕ) (hμ : StrictAnti μ)
    (hν : StrictAnti ν) {i : ℕ} (hi : t ≤ i) :
    (ofFrobeniusSeq μ ν hμ hν).rowLen i = #{u : Fin t | i < ν u + u.val + 1} := by
  rw [ofFrobeniusSeq_def, ← Finset.card_range ((ofFrobenius μ ν hμ hν).rowLen i)]
  refine (Finset.card_bij (fun u _ ↦ u.val) (fun u hu ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun j hj ↦ ?_)).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp only [Finset.mem_range, ← mem_iff_lt_rowLen, mem_ofFrobenius_iff]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by have := u.isLt; omega)]
    exact ⟨u.isLt, by simpa using hu⟩
  · simp only [Finset.mem_range, ← mem_iff_lt_rowLen, mem_ofFrobenius_iff] at hj
    split_ifs at hj with hij
    · obtain ⟨hi_lt, _⟩ := hj; omega
    · obtain ⟨hj_lt, hnu⟩ := hj
      exact ⟨⟨j, hj_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnu⟩, rfl⟩

/-- Cell-count formula `(ofFrobeniusSeq μ ν hμ hν).card = t + ∑ u : Fin t, (μ u + ν u)`. -/
theorem card_ofFrobeniusSeq {t : ℕ} (μ ν : Fin t → ℕ) (hμ : StrictAnti μ) (hν : StrictAnti ν) :
    (ofFrobeniusSeq μ ν hμ hν).card = t + ∑ u : Fin t, (μ u + ν u) := by
  rw [ofFrobeniusSeq_def, card_eq_durfeeLen_add_sum_frobArm_add_frobLeg]
  set D := ofFrobenius μ ν hμ hν
  have hd : D.durfeeLen = t := durfeeLen_ofFrobenius μ ν hμ hν
  have hsum : ∑ i : Fin D.durfeeLen, (D.frobArm i + D.frobLeg i) = ∑ u : Fin t, (μ u + ν u) := by
    refine Fintype.sum_equiv (Fin.castOrderIso hd).toEquiv _ _ fun i ↦ ?_
    dsimp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply]
    rw [frobArm_ofFrobenius μ ν hμ hν i, frobLeg_ofFrobenius μ ν hμ hν i]; rfl
  rw [hsum, hd]

/-- Canonical equivalence between `n.Partition` and Frobenius-sequence triples of weight `n`. -/
def partitionEquivFrobeniusSeq (n : ℕ) :
    n.Partition ≃
      {x : Σ t : ℕ, {p : (Fin t → ℕ) × (Fin t → ℕ) // StrictAnti p.1 ∧ StrictAnti p.2} //
        x.1 + ∑ u : Fin x.1, (x.2.1.1 u + x.2.1.2 u) = n} where
  toFun p :=
    ⟨equivFrobeniusSeq (YoungDiagram.ofPartition p), by
      rw [equivFrobeniusSeq_apply]
      have hcard := (YoungDiagram.ofPartition p).card_eq_durfeeLen_add_sum_frobArm_add_frobLeg
      rw [YoungDiagram.card_ofPartition] at hcard; exact hcard.symm⟩
  invFun x :=
    (equivFrobeniusSeq.symm x.1).toPartition (by
      rw [equivFrobeniusSeq_symm_apply, card_ofFrobeniusSeq]; exact x.2)
  left_inv p := by
    apply YoungDiagram.ofPartition_injective; dsimp only
    rw [YoungDiagram.ofPartition_toPartition,
      equivFrobeniusSeq.symm_apply_apply (YoungDiagram.ofPartition p)]
  right_inv x := by
    ext1; dsimp only
    rw [YoungDiagram.ofPartition_toPartition, equivFrobeniusSeq.apply_symm_apply x.1]

/-- Underlying Frobenius-sequence triple of `partitionEquivFrobeniusSeq n p`. -/
@[simp]
theorem partitionEquivFrobeniusSeq_apply_coe (n : ℕ) (p : n.Partition) :
    (partitionEquivFrobeniusSeq n p :
        Σ t : ℕ, {p : (Fin t → ℕ) × (Fin t → ℕ) // StrictAnti p.1 ∧ StrictAnti p.2}) =
      equivFrobeniusSeq (YoungDiagram.ofPartition p) := by rfl

/-- Young diagram of `(partitionEquivFrobeniusSeq n).symm x`. -/
@[simp]
theorem ofPartition_partitionEquivFrobeniusSeq_symm_apply (n : ℕ)
    (x : {x : Σ t : ℕ, {p : (Fin t → ℕ) × (Fin t → ℕ) // StrictAnti p.1 ∧ StrictAnti p.2} //
      x.1 + ∑ u : Fin x.1, (x.2.1.1 u + x.2.1.2 u) = n}) :
    YoungDiagram.ofPartition ((partitionEquivFrobeniusSeq n).symm x) =
      ofFrobeniusSeq x.1.2.1.1 x.1.2.1.2 x.1.2.2.1 x.1.2.2.2 := by
  have hcard : (equivFrobeniusSeq.symm x.1).card = n := by
    rw [equivFrobeniusSeq_symm_apply, card_ofFrobeniusSeq]; exact x.2
  change YoungDiagram.ofPartition ((equivFrobeniusSeq.symm x.1).toPartition hcard) = _
  rw [YoungDiagram.ofPartition_toPartition, equivFrobeniusSeq_symm_apply]

/-- `μ.AvoidsFrobeniusTop j` holds iff `j ∉ Set.range μ.frobArm`. -/
theorem avoidsFrobeniusTop_iff_not_mem_range_frobArm (μ : YoungDiagram) (j : ℕ) :
    μ.AvoidsFrobeniusTop j ↔ j ∉ Set.range μ.frobArm := by
  rw [YoungDiagram.avoidsFrobeniusTop_iff, YoungDiagram.mem_frobeniusTop_iff, Set.mem_range,
    not_exists, not_exists]
  constructor
  · intro h i
    have hi_dur : i.val < μ.durfee :=
      YoungDiagram.lt_durfee_iff.mpr (YoungDiagram.diag_mem_iff_lt_durfeeLen.mpr i.isLt)
    have heq : μ.frobArm i = μ.frobeniusArm i.val := by
      rw [YoungDiagram.frobArm_apply, YoungDiagram.frobeniusArm_eq_rowLen_sub]; omega
    rw [heq]; exact fun h' ↦ h i.val ⟨hi_dur, h'⟩
  · intro h i ⟨hi, harm⟩
    have hi_len : i < μ.durfeeLen :=
      YoungDiagram.diag_mem_iff_lt_durfeeLen.mp (YoungDiagram.lt_durfee_iff.mp hi)
    have heq : μ.frobeniusArm i = μ.frobArm ⟨i, hi_len⟩ := by
      rw [YoungDiagram.frobArm_apply, YoungDiagram.frobeniusArm_eq_rowLen_sub]; dsimp only; omega
    rw [heq] at harm; exact h ⟨i, hi_len⟩ harm

/-- `AvoidsFrobPart p j` holds iff `j ∉ Set.range (YoungDiagram.ofPartition p).frobArm`. -/
theorem avoidsFrobPart_iff_not_mem_range_frobArm {n : ℕ} (p : n.Partition) (j : ℕ) :
    AvoidsFrobPart p j ↔ j ∉ Set.range (YoungDiagram.ofPartition p).frobArm := by
  rw [avoidsFrobPart_def]
  exact avoidsFrobeniusTop_iff_not_mem_range_frobArm (YoungDiagram.ofPartition p) j

/-- Literal 0-indexed piecewise Durfee reconstruction formula. -/
def remDurfeeFormula {t : ℕ} (μ ν : Fin t → ℕ) (i : ℕ) : ℕ :=
  if hi : i < t then μ ⟨i, hi⟩ + (i + 1)
  else if ht : 0 < t then
    if i < ν ⟨0, ht⟩ + 1 then #{u : Fin t | i < ν u + u.val + 1} else 0
  else 0

/-- Definitional unfolding of `remDurfeeFormula`. -/
theorem remDurfeeFormula_def {t : ℕ} (μ ν : Fin t → ℕ) (i : ℕ) :
    remDurfeeFormula μ ν i =
      if hi : i < t then μ ⟨i, hi⟩ + (i + 1)
      else if ht : 0 < t then
        if i < ν ⟨0, ht⟩ + 1 then #{u : Fin t | i < ν u + u.val + 1} else 0
      else 0 := by rfl

/-- Counterexample showing that strictly increasing `μ = ![0, 1]`, `ν = ![0, 1]` on `t = 2`
yield `remDurfeeFormula μ ν 0 = 1 < 3 = remDurfeeFormula μ ν 1` (`¬ Antitone`). -/
theorem rem_durfee_increasing_counterexample :
    let μ : Fin 2 → ℕ := ![0, 1]
    let ν : Fin 2 → ℕ := ![0, 1]
    StrictMono μ ∧ StrictMono ν ∧ remDurfeeFormula μ ν 0 = 1 ∧
      remDurfeeFormula μ ν 1 = 3 ∧
      remDurfeeFormula μ ν 0 < remDurfeeFormula μ ν 1 ∧
      ¬ Antitone (remDurfeeFormula μ ν) := by
  let μ : Fin 2 → ℕ := ![0, 1]
  let ν : Fin 2 → ℕ := ![0, 1]
  have hmono : StrictMono μ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [μ] at hij ⊢
  have h0 : remDurfeeFormula μ ν 0 = 1 := by decide
  have h1 : remDurfeeFormula μ ν 1 = 3 := by decide
  refine ⟨hmono, hmono, h0, h1, ?_, fun hanti ↦ ?_⟩
  · dsimp only [μ, ν] at h0 h1 ⊢; omega
  · have hle := hanti (Nat.zero_le 1); dsimp only [μ, ν] at h0 h1 hle; omega

/-! ### Shifted Staircase `Δ_{j,k}` and `j`-Mex Decompositions -/

private theorem sigma_diagram_ext {P : ℕ → YoungDiagram → Prop}
    {x y : Σ k : ℕ, {γ : YoungDiagram // P k γ}} (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) :
    x = y := by
  rcases x with ⟨k1, γ1, hγ1⟩; rcases y with ⟨k2, γ2, hγ2⟩
  dsimp only at h1 h2; subst h1; subst h2; rfl

/-- Triangular-number weight formula `(shiftedStaircase j k).card = k * (k + 1) / 2 + j * k`. -/
theorem card_shiftedStaircase_eq (j k : ℕ) :
    (shiftedStaircase j k).card = k * (k + 1) / 2 + j * k := by
  rw [card_shiftedStaircase, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm k j,
    mul_comm (k + 1) k, add_comm]

/-- Step relation `(shiftedStaircase j (k + 1)).card = (shiftedStaircase j k).card + j + k + 1`. -/
theorem card_shiftedStaircase_succ (j k : ℕ) :
    (shiftedStaircase j (k + 1)).card = (shiftedStaircase j k).card + j + k + 1 := by
  rw [shiftedStaircase_add j k 1, card_joinParts, card_shiftedStaircase_eq (j + k) 1]; ring

/-- Removing `shiftedStaircase j k` preserves row multiplicities at all `r ≤ j`. -/
theorem rowMult_sdiffParts_shiftedStaircase_of_le (μ : YoungDiagram) (j k : ℕ) {r : ℕ}
    (hr : r ≤ j) : (sdiffParts μ (shiftedStaircase j k)).rowMult r = μ.rowMult r := by
  rw [rowMult_sdiffParts, rowMult_shiftedStaircase,
    ite_eq_right_iff.mpr fun h ↦ by omega, Nat.sub_zero]

/-- Joining `shiftedStaircase j k` preserves row multiplicities at all `r ≤ j`. -/
theorem rowMult_joinParts_shiftedStaircase_of_le (γ : YoungDiagram) (j k : ℕ) {r : ℕ}
    (hr : r ≤ j) : (joinParts (shiftedStaircase j k) γ).rowMult r = γ.rowMult r := by
  rw [rowMult_joinParts, rowMult_shiftedStaircase,
    ite_eq_right_iff.mpr fun h ↦ by omega, zero_add]

/-- Bijective decomposition of `{μ // μ.mexFrom j = j + k + 1}` via `shiftedStaircase j k`. -/
def mexFrom_decomp_equiv (j k : ℕ) :
    {μ : YoungDiagram // μ.mexFrom j = j + k + 1} ≃
      {γ : YoungDiagram // ¬ hasPartDiagram γ (j + k + 1)} where
  toFun μ :=
    ⟨sdiffParts μ.1 (shiftedStaircase j k), by
      rw [not_hasPartDiagram_succ, rowMult_sdiffParts]
      have h0 := rowMult_mexFrom j μ.1
      rw [μ.2] at h0; omega⟩
  invFun γ :=
    ⟨joinParts (shiftedStaircase j k) γ.1, by
      rw [mexFrom_joinParts_shiftedStaircase, YoungDiagram.mexFrom_eq_iff]
      have h0 : γ.1.rowMult (j + k + 1) = 0 := (not_hasPartDiagram_succ γ.1 (j + k)).mp γ.2
      exact ⟨by omega, h0, fun _ _ _ ↦ by omega⟩⟩
  left_inv μ := by
    apply Subtype.ext; dsimp only
    refine joinParts_sdiffParts fun r ↦ ?_
    rw [rowMult_shiftedStaircase]
    split_ifs with hr
    · exact pos_rowMult_of_lt_mexFrom hr.1 (by rw [μ.2]; omega)
    · exact Nat.zero_le _
  right_inv γ := by
    apply Subtype.ext; dsimp only
    exact sdiffParts_joinParts γ.1 (shiftedStaircase j k)

/-- Underlying Young diagram of `mexFrom_decomp_equiv j k μ`. -/
@[simp]
theorem mexFrom_decomp_equiv_apply_coe (j k : ℕ)
    (μ : {μ : YoungDiagram // μ.mexFrom j = j + k + 1}) :
    (mexFrom_decomp_equiv j k μ : YoungDiagram) = sdiffParts μ.1 (shiftedStaircase j k) := by rfl

/-- Underlying Young diagram of `(mexFrom_decomp_equiv j k).symm γ`. -/
@[simp]
theorem mexFrom_decomp_equiv_symm_apply_coe (j k : ℕ)
    (γ : {γ : YoungDiagram // ¬ hasPartDiagram γ (j + k + 1)}) :
    ((mexFrom_decomp_equiv j k).symm γ : YoungDiagram) =
      joinParts (shiftedStaircase j k) γ.1 := by rfl

/-- Weight decomposition under `mexFrom_decomp_equiv`. -/
theorem card_mexFrom_decomp_equiv (j k : ℕ)
    (μ : {μ : YoungDiagram // μ.mexFrom j = j + k + 1}) :
    μ.1.card = (shiftedStaircase j k).card + (mexFrom_decomp_equiv j k μ).1.card := by
  have heq := congrArg Subtype.val ((mexFrom_decomp_equiv j k).symm_apply_apply μ)
  rw [mexFrom_decomp_equiv_symm_apply_coe] at heq; rw [← heq, card_joinParts]

/-- Length decomposition under `mexFrom_decomp_equiv`. -/
theorem colLen_zero_mexFrom_decomp_equiv (j k : ℕ)
    (μ : {μ : YoungDiagram // μ.mexFrom j = j + k + 1}) :
    μ.1.colLen 0 = k + (mexFrom_decomp_equiv j k μ).1.colLen 0 := by
  have heq := congrArg Subtype.val ((mexFrom_decomp_equiv j k).symm_apply_apply μ)
  rw [mexFrom_decomp_equiv_symm_apply_coe] at heq
  rw [← heq, colLen_joinParts, colLen_zero_shiftedStaircase]

/-- Small-part multiplicity preservation (`r ≤ j`) under `mexFrom_decomp_equiv`. -/
theorem rowMult_mexFrom_decomp_equiv_of_le (j k : ℕ)
    (μ : {μ : YoungDiagram // μ.mexFrom j = j + k + 1}) {r : ℕ} (hr : r ≤ j) :
    (mexFrom_decomp_equiv j k μ).1.rowMult r = μ.1.rowMult r := by
  rw [mexFrom_decomp_equiv_apply_coe]
  exact rowMult_sdiffParts_shiftedStaircase_of_le μ.1 j k hr

/-- Part-containment preservation (`r ≤ j`) under `mexFrom_decomp_equiv`. -/
theorem hasPartDiagram_mexFrom_decomp_equiv_iff (j k : ℕ)
    (μ : {μ : YoungDiagram // μ.mexFrom j = j + k + 1}) {r : ℕ} (hr : r ≤ j) :
    hasPartDiagram (mexFrom_decomp_equiv j k μ).1 r ↔ hasPartDiagram μ.1 r := by
  rw [hasPartDiagram_iff, hasPartDiagram_iff, rowMult_mexFrom_decomp_equiv_of_le j k μ hr]

/-- Bijective decomposition of `ℳ_j` (`μ.IsOddMexFrom j`) into pairs `(k, γ)` representing
`(Δ_{j, 2k}, γ)` with `γ ∈ 𝒫_{j + 2k + 1}`. -/
noncomputable def oddMexDiagramEquiv (j : ℕ) :
    {μ : YoungDiagram // μ.IsOddMexFrom j} ≃
      Σ k : ℕ, {γ : YoungDiagram // ¬ hasPartDiagram γ (j + 2 * k + 1)} where
  toFun μ :=
    let k := (μ.1.mexFrom j - j - 1) / 2
    have hk : μ.1.mexFrom j = j + 2 * k + 1 := by
      obtain ⟨t, ht⟩ := YoungDiagram.isOddMexFrom_iff.mp μ.2; omega
    ⟨k, mexFrom_decomp_equiv j (2 * k) ⟨μ.1, hk⟩⟩
  invFun x :=
    let μ := (mexFrom_decomp_equiv j (2 * x.1)).symm x.2
    ⟨μ.1, YoungDiagram.isOddMexFrom_iff.mpr ⟨x.1, μ.2⟩⟩
  left_inv μ := by
    apply Subtype.ext; dsimp only
    set k := (μ.1.mexFrom j - j - 1) / 2
    have hk : μ.1.mexFrom j = j + 2 * k + 1 := by
      obtain ⟨t, ht⟩ := YoungDiagram.isOddMexFrom_iff.mp μ.2; omega
    exact congrArg Subtype.val ((mexFrom_decomp_equiv j (2 * k)).symm_apply_apply ⟨μ.1, hk⟩)
  right_inv := fun ⟨k, γ⟩ ↦ by
    set μ := (mexFrom_decomp_equiv j (2 * k)).symm γ
    have hk_eq : (μ.1.mexFrom j - j - 1) / 2 = k := by have := μ.2; omega
    refine sigma_diagram_ext hk_eq ?_
    dsimp only; rw [mexFrom_decomp_equiv_apply_coe]; dsimp only
    rw [hk_eq, mexFrom_decomp_equiv_symm_apply_coe, sdiffParts_joinParts]

/-- First component of `oddMexDiagramEquiv j μ` equals `(μ.1.mexFrom j - j - 1) / 2`. -/
@[simp]
theorem oddMexDiagramEquiv_fst (j : ℕ) (μ : {μ : YoungDiagram // μ.IsOddMexFrom j}) :
    (oddMexDiagramEquiv j μ).1 = (μ.1.mexFrom j - j - 1) / 2 := by rfl

/-- Exact `mexFrom` formula in terms of `(oddMexDiagramEquiv j μ).1`. -/
theorem mexFrom_eq_oddMexDiagramEquiv_fst (j : ℕ) (μ : {μ : YoungDiagram // μ.IsOddMexFrom j}) :
    μ.1.mexFrom j = j + 2 * (oddMexDiagramEquiv j μ).1 + 1 := by
  rw [oddMexDiagramEquiv_fst]
  obtain ⟨t, ht⟩ := YoungDiagram.isOddMexFrom_iff.mp μ.2; omega

/-- Second component of `oddMexDiagramEquiv j μ` equals
`sdiffParts μ.1 (shiftedStaircase j (2 * (oddMexDiagramEquiv j μ).1))`. -/
@[simp]
theorem oddMexDiagramEquiv_snd_coe (j : ℕ) (μ : {μ : YoungDiagram // μ.IsOddMexFrom j}) :
    ((oddMexDiagramEquiv j μ).2 : YoungDiagram) =
      sdiffParts μ.1 (shiftedStaircase j (2 * (oddMexDiagramEquiv j μ).1)) := by rfl

/-- Underlying Young diagram of `(oddMexDiagramEquiv j).symm x`. -/
@[simp]
theorem oddMexDiagramEquiv_symm_apply_coe (j : ℕ)
    (x : Σ k : ℕ, {γ : YoungDiagram // ¬ hasPartDiagram γ (j + 2 * k + 1)}) :
    ((oddMexDiagramEquiv j).symm x : YoungDiagram) =
      joinParts (shiftedStaircase j (2 * x.1)) x.2.1 := by rfl

/-- Weight decomposition under `oddMexDiagramEquiv`. -/
theorem card_oddMexDiagramEquiv (j : ℕ) (μ : {μ : YoungDiagram // μ.IsOddMexFrom j}) :
    μ.1.card =
      (shiftedStaircase j (2 * (oddMexDiagramEquiv j μ).1)).card +
        (oddMexDiagramEquiv j μ).2.1.card := by
  have heq := congrArg Subtype.val ((oddMexDiagramEquiv j).symm_apply_apply μ)
  rw [oddMexDiagramEquiv_symm_apply_coe] at heq; rw [← heq, card_joinParts]

/-- Weight formula for `(oddMexDiagramEquiv j).symm x`. -/
theorem card_oddMexDiagramEquiv_symm (j : ℕ)
    (x : Σ k : ℕ, {γ : YoungDiagram // ¬ hasPartDiagram γ (j + 2 * k + 1)}) :
    ((oddMexDiagramEquiv j).symm x).1.card =
      (shiftedStaircase j (2 * x.1)).card + x.2.1.card := by
  rw [oddMexDiagramEquiv_symm_apply_coe, card_joinParts]

/-- Length decomposition under `oddMexDiagramEquiv`. -/
theorem colLen_zero_oddMexDiagramEquiv (j : ℕ) (μ : {μ : YoungDiagram // μ.IsOddMexFrom j}) :
    μ.1.colLen 0 =
      2 * (oddMexDiagramEquiv j μ).1 + (oddMexDiagramEquiv j μ).2.1.colLen 0 := by
  have heq := congrArg Subtype.val ((oddMexDiagramEquiv j).symm_apply_apply μ)
  rw [oddMexDiagramEquiv_symm_apply_coe] at heq
  rw [← heq, colLen_joinParts, colLen_zero_shiftedStaircase]

/-- Length formula for `(oddMexDiagramEquiv j).symm x`. -/
theorem colLen_zero_oddMexDiagramEquiv_symm (j : ℕ)
    (x : Σ k : ℕ, {γ : YoungDiagram // ¬ hasPartDiagram γ (j + 2 * k + 1)}) :
    ((oddMexDiagramEquiv j).symm x).1.colLen 0 = 2 * x.1 + x.2.1.colLen 0 := by
  rw [oddMexDiagramEquiv_symm_apply_coe, colLen_joinParts, colLen_zero_shiftedStaircase]

/-- Small-part multiplicity preservation (`r ≤ j`) under `oddMexDiagramEquiv`. -/
theorem rowMult_oddMexDiagramEquiv_of_le (j : ℕ) (μ : {μ : YoungDiagram // μ.IsOddMexFrom j})
    {r : ℕ} (hr : r ≤ j) :
    (oddMexDiagramEquiv j μ).2.1.rowMult r = μ.1.rowMult r := by
  rw [oddMexDiagramEquiv_snd_coe]
  exact rowMult_sdiffParts_shiftedStaircase_of_le μ.1 j (2 * (oddMexDiagramEquiv j μ).1) hr

/-- Small-part multiplicity preservation (`r ≤ j`) under `(oddMexDiagramEquiv j).symm`. -/
theorem rowMult_oddMexDiagramEquiv_symm_of_le (j : ℕ)
    (x : Σ k : ℕ, {γ : YoungDiagram // ¬ hasPartDiagram γ (j + 2 * k + 1)})
    {r : ℕ} (hr : r ≤ j) :
    ((oddMexDiagramEquiv j).symm x).1.rowMult r = x.2.1.rowMult r := by
  rw [oddMexDiagramEquiv_symm_apply_coe]
  exact rowMult_joinParts_shiftedStaircase_of_le x.2.1 j (2 * x.1) hr

/-- Part-`j` containment preservation under `oddMexDiagramEquiv`. -/
theorem hasPartDiagram_oddMexDiagramEquiv_iff (j : ℕ)
    (μ : {μ : YoungDiagram // μ.IsOddMexFrom j}) :
    hasPartDiagram (oddMexDiagramEquiv j μ).2.1 j ↔ hasPartDiagram μ.1 j := by
  rw [hasPartDiagram_iff, hasPartDiagram_iff, rowMult_oddMexDiagramEquiv_of_le j μ le_rfl]

/-- Part-`j` containment preservation under `(oddMexDiagramEquiv j).symm`. -/
theorem hasPartDiagram_oddMexDiagramEquiv_symm_iff (j : ℕ)
    (x : Σ k : ℕ, {γ : YoungDiagram // ¬ hasPartDiagram γ (j + 2 * k + 1)}) :
    hasPartDiagram ((oddMexDiagramEquiv j).symm x).1 j ↔ hasPartDiagram x.2.1 j := by
  rw [hasPartDiagram_iff, hasPartDiagram_iff, rowMult_oddMexDiagramEquiv_symm_of_le j x le_rfl]

/-- Bijective decomposition of `ℳ̄_j` (`¬ μ.IsOddMexFrom j`) into pairs `(k, γ)` representing
`(Δ_{j, 2k + 1}, γ)` with `γ ∈ 𝒫_{j + 2k + 2}`. -/
noncomputable def evenMexDiagramEquiv (j : ℕ) :
    {μ : YoungDiagram // ¬ μ.IsOddMexFrom j} ≃
      Σ k : ℕ, {γ : YoungDiagram // ¬ hasPartDiagram γ (j + 2 * k + 2)} where
  toFun μ :=
    let k := (μ.1.mexFrom j - j - 2) / 2
    have hk : μ.1.mexFrom j = j + (2 * k + 1) + 1 := by
      obtain ⟨t, ht⟩ := not_isOddMexFrom_iff.mp μ.2; omega
    have hγ := mexFrom_decomp_equiv j (2 * k + 1) ⟨μ.1, hk⟩
    ⟨k, ⟨hγ.1, by simpa only [Nat.add_assoc] using hγ.2⟩⟩
  invFun x :=
    let γ' : {γ : YoungDiagram // ¬ hasPartDiagram γ (j + (2 * x.1 + 1) + 1)} :=
      ⟨x.2.1, by simpa only [Nat.add_assoc] using x.2.2⟩
    let μ := (mexFrom_decomp_equiv j (2 * x.1 + 1)).symm γ'
    ⟨μ.1, not_isOddMexFrom_iff.mpr ⟨x.1, by have := μ.2; omega⟩⟩
  left_inv μ := by
    apply Subtype.ext; dsimp only
    set k := (μ.1.mexFrom j - j - 2) / 2
    have hk : μ.1.mexFrom j = j + (2 * k + 1) + 1 := by
      obtain ⟨t, ht⟩ := not_isOddMexFrom_iff.mp μ.2; omega
    exact congrArg Subtype.val
      ((mexFrom_decomp_equiv j (2 * k + 1)).symm_apply_apply ⟨μ.1, hk⟩)
  right_inv := fun ⟨k, γ⟩ ↦ by
    let γ' : {γ : YoungDiagram // ¬ hasPartDiagram γ (j + (2 * k + 1) + 1)} :=
      ⟨γ.1, by simpa only [Nat.add_assoc] using γ.2⟩
    set μ := (mexFrom_decomp_equiv j (2 * k + 1)).symm γ'
    have hk_eq : (μ.1.mexFrom j - j - 2) / 2 = k := by have := μ.2; omega
    refine sigma_diagram_ext hk_eq ?_
    dsimp only; rw [mexFrom_decomp_equiv_apply_coe]; dsimp only
    rw [hk_eq, mexFrom_decomp_equiv_symm_apply_coe, sdiffParts_joinParts]

/-- First component of `evenMexDiagramEquiv j μ` equals `(μ.1.mexFrom j - j - 2) / 2`. -/
@[simp]
theorem evenMexDiagramEquiv_fst (j : ℕ) (μ : {μ : YoungDiagram // ¬ μ.IsOddMexFrom j}) :
    (evenMexDiagramEquiv j μ).1 = (μ.1.mexFrom j - j - 2) / 2 := by rfl

/-- Exact `mexFrom` formula in terms of `(evenMexDiagramEquiv j μ).1`. -/
theorem mexFrom_eq_evenMexDiagramEquiv_fst (j : ℕ)
    (μ : {μ : YoungDiagram // ¬ μ.IsOddMexFrom j}) :
    μ.1.mexFrom j = j + 2 * (evenMexDiagramEquiv j μ).1 + 2 := by
  rw [evenMexDiagramEquiv_fst]
  obtain ⟨t, ht⟩ := not_isOddMexFrom_iff.mp μ.2; omega

/-- Second component of `evenMexDiagramEquiv j μ` equals
`sdiffParts μ.1 (shiftedStaircase j (2 * (evenMexDiagramEquiv j μ).1 + 1))`. -/
@[simp]
theorem evenMexDiagramEquiv_snd_coe (j : ℕ) (μ : {μ : YoungDiagram // ¬ μ.IsOddMexFrom j}) :
    ((evenMexDiagramEquiv j μ).2 : YoungDiagram) =
      sdiffParts μ.1 (shiftedStaircase j (2 * (evenMexDiagramEquiv j μ).1 + 1)) := by rfl

/-- Underlying Young diagram of `(evenMexDiagramEquiv j).symm x`. -/
@[simp]
theorem evenMexDiagramEquiv_symm_apply_coe (j : ℕ)
    (x : Σ k : ℕ, {γ : YoungDiagram // ¬ hasPartDiagram γ (j + 2 * k + 2)}) :
    ((evenMexDiagramEquiv j).symm x : YoungDiagram) =
      joinParts (shiftedStaircase j (2 * x.1 + 1)) x.2.1 := by rfl

/-- Weight decomposition under `evenMexDiagramEquiv`. -/
theorem card_evenMexDiagramEquiv (j : ℕ) (μ : {μ : YoungDiagram // ¬ μ.IsOddMexFrom j}) :
    μ.1.card =
      (shiftedStaircase j (2 * (evenMexDiagramEquiv j μ).1 + 1)).card +
        (evenMexDiagramEquiv j μ).2.1.card := by
  have heq := congrArg Subtype.val ((evenMexDiagramEquiv j).symm_apply_apply μ)
  rw [evenMexDiagramEquiv_symm_apply_coe] at heq; rw [← heq, card_joinParts]

/-- Weight formula for `(evenMexDiagramEquiv j).symm x`. -/
theorem card_evenMexDiagramEquiv_symm (j : ℕ)
    (x : Σ k : ℕ, {γ : YoungDiagram // ¬ hasPartDiagram γ (j + 2 * k + 2)}) :
    ((evenMexDiagramEquiv j).symm x).1.card =
      (shiftedStaircase j (2 * x.1 + 1)).card + x.2.1.card := by
  rw [evenMexDiagramEquiv_symm_apply_coe, card_joinParts]

/-- Length decomposition under `evenMexDiagramEquiv`. -/
theorem colLen_zero_evenMexDiagramEquiv (j : ℕ)
    (μ : {μ : YoungDiagram // ¬ μ.IsOddMexFrom j}) :
    μ.1.colLen 0 =
      (2 * (evenMexDiagramEquiv j μ).1 + 1) + (evenMexDiagramEquiv j μ).2.1.colLen 0 := by
  have heq := congrArg Subtype.val ((evenMexDiagramEquiv j).symm_apply_apply μ)
  rw [evenMexDiagramEquiv_symm_apply_coe] at heq
  rw [← heq, colLen_joinParts, colLen_zero_shiftedStaircase]

/-- Length formula for `(evenMexDiagramEquiv j).symm x`. -/
theorem colLen_zero_evenMexDiagramEquiv_symm (j : ℕ)
    (x : Σ k : ℕ, {γ : YoungDiagram // ¬ hasPartDiagram γ (j + 2 * k + 2)}) :
    ((evenMexDiagramEquiv j).symm x).1.colLen 0 = (2 * x.1 + 1) + x.2.1.colLen 0 := by
  rw [evenMexDiagramEquiv_symm_apply_coe, colLen_joinParts, colLen_zero_shiftedStaircase]

/-- Small-part multiplicity preservation (`r ≤ j`) under `evenMexDiagramEquiv`. -/
theorem rowMult_evenMexDiagramEquiv_of_le (j : ℕ)
    (μ : {μ : YoungDiagram // ¬ μ.IsOddMexFrom j}) {r : ℕ} (hr : r ≤ j) :
    (evenMexDiagramEquiv j μ).2.1.rowMult r = μ.1.rowMult r := by
  rw [evenMexDiagramEquiv_snd_coe]
  exact rowMult_sdiffParts_shiftedStaircase_of_le μ.1 j (2 * (evenMexDiagramEquiv j μ).1 + 1) hr

/-- Small-part multiplicity preservation (`r ≤ j`) under `(evenMexDiagramEquiv j).symm`. -/
theorem rowMult_evenMexDiagramEquiv_symm_of_le (j : ℕ)
    (x : Σ k : ℕ, {γ : YoungDiagram // ¬ hasPartDiagram γ (j + 2 * k + 2)})
    {r : ℕ} (hr : r ≤ j) :
    ((evenMexDiagramEquiv j).symm x).1.rowMult r = x.2.1.rowMult r := by
  rw [evenMexDiagramEquiv_symm_apply_coe]
  exact rowMult_joinParts_shiftedStaircase_of_le x.2.1 j (2 * x.1 + 1) hr

/-- Part-`j` containment preservation under `evenMexDiagramEquiv`. -/
theorem hasPartDiagram_evenMexDiagramEquiv_iff (j : ℕ)
    (μ : {μ : YoungDiagram // ¬ μ.IsOddMexFrom j}) :
    hasPartDiagram (evenMexDiagramEquiv j μ).2.1 j ↔ hasPartDiagram μ.1 j := by
  rw [hasPartDiagram_iff, hasPartDiagram_iff, rowMult_evenMexDiagramEquiv_of_le j μ le_rfl]

/-- Part-`j` containment preservation under `(evenMexDiagramEquiv j).symm`. -/
theorem hasPartDiagram_evenMexDiagramEquiv_symm_iff (j : ℕ)
    (x : Σ k : ℕ, {γ : YoungDiagram // ¬ hasPartDiagram γ (j + 2 * k + 2)}) :
    hasPartDiagram ((evenMexDiagramEquiv j).symm x).1 j ↔ hasPartDiagram x.2.1 j := by
  rw [hasPartDiagram_iff, hasPartDiagram_iff, rowMult_evenMexDiagramEquiv_symm_of_le j x le_rfl]

/-! ### Concrete Sanity Witness on `(5, 3, 2, 2) ⊢ 12` -/

/-- Concrete verification of shifted minimal excludants, parity membership, critical indices,
and Frobenius-top avoidance on `(5, 3, 2, 2) ⊢ 12`. -/
theorem sectionOne_witnesses :
    let p : Nat.Partition 12 := Nat.Partition.ofSums 12 {5, 3, 2, 2} rfl
    p.mex = 1 ∧ p.mexFrom 0 = 1 ∧ p.mexFrom 1 = 4 ∧ p.mexFrom 2 = 4 ∧
      p.mexFrom 3 = 4 ∧ p.mexFrom 4 = 6 ∧ (∀ j ≥ 5, p.mexFrom j = j + 1) ∧
      IsOddMexPart p 0 ∧ IsOddMexPart p 1 ∧ ¬ IsOddMexPart p 2 ∧
      IsOddMexPart p 3 ∧ ¬ IsOddMexPart p 4 ∧ (∀ j ≥ 5, IsOddMexPart p j) ∧
      konanCritIdx p 0 = 2 ∧ konanCritIdx p 1 = 2 ∧ konanCritIdx p 2 = 1 ∧
      konanCritIdx p 3 = 1 ∧ konanCritIdx p 4 = 1 ∧ (∀ j ≥ 5, konanCritIdx p j = 0) ∧
      AvoidsFrobPart p 0 ∧ ¬ AvoidsFrobPart p 1 ∧
      AvoidsFrobPart p 2 ∧ AvoidsFrobPart p 3 ∧ ¬ AvoidsFrobPart p 4 := by
  let p : Nat.Partition 12 := Nat.Partition.ofSums 12 {5, 3, 2, 2} rfl
  have hp_parts : p.parts = {5, 3, 2, 2} := by simp [p, Multiset.filter_eq_self]
  have hp_sort : p.parts.sort (· ≥ ·) = [5, 3, 2, 2] := by
    rw [hp_parts]; change (([5, 3, 2, 2] : List ℕ) : Multiset ℕ).sort (· ≥ ·) = [5, 3, 2, 2]
    rw [Multiset.coe_sort]; exact List.mergeSort_eq_self _ (by decide)
  have hrow0 : (YoungDiagram.ofPartition p).rowLen 0 = 5 := by
    rw [YoungDiagram.rowLen_ofPartition, hp_sort]; rfl
  have hrow1 : (YoungDiagram.ofPartition p).rowLen 1 = 3 := by
    rw [YoungDiagram.rowLen_ofPartition, hp_sort]; rfl
  have hrow2 : (YoungDiagram.ofPartition p).rowLen 2 = 2 := by
    rw [YoungDiagram.rowLen_ofPartition, hp_sort]; rfl
  have hcnt : ∀ k, p.parts.count k = ({5, 3, 2, 2} : Multiset ℕ).count k := fun k ↦ by
    rw [hp_parts]
  have hm0 : p.mexFrom 0 = 1 :=
    Nat.Partition.mexFrom_eq_iff.mpr ⟨by omega, by rw [hcnt]; decide, fun _ _ _ ↦ by omega⟩
  have hm1 : p.mexFrom 1 = 4 :=
    Nat.Partition.mexFrom_eq_iff.mpr ⟨by omega, by rw [hcnt]; decide, fun t ht1 ht2 ↦ by
      rcases (by omega : t = 2 ∨ t = 3) with rfl | rfl <;> rw [hcnt] <;> decide⟩
  have hm2 : p.mexFrom 2 = 4 :=
    Nat.Partition.mexFrom_eq_iff.mpr ⟨by omega, by rw [hcnt]; decide, fun t ht1 ht2 ↦ by
      rw [show t = 3 by omega, hcnt]; decide⟩
  have hm3 : p.mexFrom 3 = 4 :=
    Nat.Partition.mexFrom_eq_iff.mpr ⟨by omega, by rw [hcnt]; decide, fun _ _ _ ↦ by omega⟩
  have hm4 : p.mexFrom 4 = 6 :=
    Nat.Partition.mexFrom_eq_iff.mpr ⟨by omega, by rw [hcnt]; decide, fun t ht1 ht2 ↦ by
      rw [show t = 5 by omega, hcnt]; decide⟩
  have hmj : ∀ j ≥ 5, p.mexFrom j = j + 1 := fun j hj ↦
    Nat.Partition.mexFrom_eq_iff.mpr ⟨by omega, Multiset.count_eq_zero.mpr (by
      rw [hp_parts]; simp; omega), fun _ _ _ ↦ by omega⟩
  have hcrit : ∀ j c : ℕ, c + 1 + j ≤ (YoungDiagram.ofPartition p).rowLen c →
      (YoungDiagram.ofPartition p).rowLen (c + 1) < c + 2 + j → konanCritIdx p j = c + 1 :=
    fun j c hge hlt ↦ by
      have h1 : c < (YoungDiagram.ofPartition p).frobeniusCritIdx j :=
        YoungDiagram.lt_frobeniusCritIdx_iff_le_rowLen.mpr hge
      have h2 : ¬ c + 1 < (YoungDiagram.ofPartition p).frobeniusCritIdx j := fun h ↦ by
        have := YoungDiagram.lt_frobeniusCritIdx_iff_le_rowLen.mp h; omega
      rw [konanCritIdx_def]; omega
  have hc0 : konanCritIdx p 0 = 2 :=
    hcrit 0 1 (by omega) (by rw [show 1 + 1 = 2 by rfl, hrow2]; decide)
  have hc1 : konanCritIdx p 1 = 2 :=
    hcrit 1 1 (by omega) (by rw [show 1 + 1 = 2 by rfl, hrow2]; decide)
  have hc2 : konanCritIdx p 2 = 1 :=
    hcrit 2 0 (by omega) (by rw [show 0 + 1 = 1 by rfl, hrow1]; decide)
  have hc3 : konanCritIdx p 3 = 1 :=
    hcrit 3 0 (by omega) (by rw [show 0 + 1 = 1 by rfl, hrow1]; decide)
  have hc4 : konanCritIdx p 4 = 1 :=
    hcrit 4 0 (by omega) (by rw [show 0 + 1 = 1 by rfl, hrow1]; decide)
  have hcj : ∀ j ≥ 5, konanCritIdx p j = 0 := fun j hj ↦ by
    have hnot : ¬ 0 < (YoungDiagram.ofPartition p).frobeniusCritIdx j := fun h ↦ by
      have := YoungDiagram.lt_frobeniusCritIdx_iff_le_rowLen.mp h; omega
    rw [konanCritIdx_def]; omega
  refine ⟨by rw [Nat.Partition.mex_def, hm0], hm0, hm1, hm2, hm3, hm4, hmj,
    by rw [isOddMexPart_parity_iff, hm0]; decide,
    by rw [isOddMexPart_parity_iff, hm1]; decide,
    by rw [isOddMexPart_parity_iff, hm2]; decide,
    by rw [isOddMexPart_parity_iff, hm3]; decide,
    by rw [isOddMexPart_parity_iff, hm4]; decide,
    fun j hj ↦ by rw [isOddMexPart_iff, hmj j hj]; exact ⟨0, by omega⟩,
    hc0, hc1, hc2, hc3, hc4, hcj,
    by rw [avoidsFrobPart_iff_strict, hc0]; intro _; rw [show 2 - 1 = 1 by rfl, hrow1]; decide,
    by rw [not_avoidsFrobPart_iff, hc1]; exact ⟨by omega, by rw [show 2 - 1 = 1 by rfl, hrow1]⟩,
    by rw [avoidsFrobPart_iff_strict, hc2]; intro _; rw [show 1 - 1 = 0 by rfl, hrow0]; decide,
    by rw [avoidsFrobPart_iff_strict, hc3]; intro _; rw [show 1 - 1 = 0 by rfl, hrow0]; decide,
    by rw [not_avoidsFrobPart_iff, hc4]; exact ⟨by omega, by rw [show 1 - 1 = 0 by rfl, hrow0]⟩⟩

end Papers.arxiv_2203_04267
