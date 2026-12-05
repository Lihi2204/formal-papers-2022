module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Biesner, Thore Gerlach, Christian
   Bauckhage, Bernd Kliem, Rafet Sifa, "Solving Subset Sum Problems using Quantum Inspired
   Optimization Algorithms with Applications in Auditing and Financial Data Analysis",
   arXiv:2211.02653 (v1), https://arxiv.org/abs/2211.02653. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Qubo.HollowCanonical
public import Mathlib.Combinatorics.Additive.SubsetSum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2211_02653.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Subset-Sum Financial Sum Structures, QUBO Reduction, and Bipolar Ising Formulation

Formalization under standard Lean axioms of the mathematical foundations in Sections I-A and II of
David Biesner, Thore Gerlach, Christian Bauckhage, Bernd Kliem, and Rafet Sifa, *"Solving Subset
Sum Problems using Quantum Inspired Optimization Algorithms with Applications in Auditing and
Financial Data Analysis"* (`arXiv:2211.02653v1`, `paper_doceng.tex`),
built on `PaperLib.Optimization.Qubo.HollowCanonical` and `Papers.arxiv_2211_02653.Defs`.
-/

public section

open scoped Matrix
open PaperLib Optimization.Qubo

namespace Papers.arxiv_2211_02653

/-! ### Subset-sum formulations and binary indicator bijection -/

section SubsetSumFormulations

/-- Bridge connecting Mathlib's `Finset.subsetSum` to `IsSetSubsetSumSol`. -/
theorem mem_subsetSum_iff_exists_isSetSubsetSumSol (X : Finset ℤ) (T : ℤ) :
    T ∈ X.subsetSum ↔ ∃ Y, IsSetSubsetSumSol X T Y := by
  simp only [Finset.mem_subsetSum_iff, isSetSubsetSumSol_iff]

/-- The candidate subset search space `X.powerset` has cardinality `2 ^ X.card`, bounding the
number of set-based subset-sum solutions above by `2 ^ X.card`. -/
theorem card_setSubsetSumSolutions_le (X : Finset ℤ) (T : ℤ) :
    (setSubsetSumSolutions X T).card ≤ 2 ^ X.card ∧ X.powerset.card = 2 ^ X.card :=
  ⟨(Finset.card_filter_le _ _).trans_eq (Finset.card_powerset X), Finset.card_powerset X⟩

/-- Every binary subset-sum solution is a binary vector. -/
theorem IsBinarySubsetSumSol.isBinaryVec {ι : Type*} [Fintype ι] {x : ι → ℝ} {T : ℝ} {z : ι → ℝ}
    (h : IsBinarySubsetSumSol x T z) : UnitCommitment.IsBinaryVec z := h.1

/-- Every binary subset-sum solution has inner product `T` with `x`. -/
theorem IsBinarySubsetSumSol.dotProduct_eq {ι : Type*} [Fintype ι] {x : ι → ℝ} {T : ℝ} {z : ι → ℝ}
    (h : IsBinarySubsetSumSol x T z) : x ⬝ᵥ z = T := h.2

/-- For every finite index set `S`, `indicatorVec S` is a binary vector. -/
theorem isBinaryVec_indicatorVec {ι : Type*} (S : Finset ι) :
    UnitCommitment.IsBinaryVec (indicatorVec S) :=
  (UnitCommitment.isBinaryVec_iff _).mpr fun i ↦ by
    simp only [indicatorVec_apply]
    split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

/-- Taking the `1`-support of `indicatorVec S` recovers `S`. -/
@[simp] theorem binarySupport_indicatorVec {ι : Type*} [Fintype ι] (S : Finset ι) :
    binarySupport (indicatorVec S) = S := by
  ext i
  simp only [mem_binarySupport_iff, indicatorVec_apply]
  split_ifs with hi <;> simp [hi]

/-- Every binary vector `z` equals the indicator vector of its `1`-support. -/
theorem indicatorVec_binarySupport {ι : Type*} [Fintype ι] {z : ι → ℝ}
    (hz : UnitCommitment.IsBinaryVec z) :
    indicatorVec (binarySupport z) = z := by
  ext i
  simp only [indicatorVec_apply, mem_binarySupport_iff]
  rcases (UnitCommitment.isBinaryVec_iff z).mp hz i with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Explicit equivalence between finite subsets `Finset ι` and binary vectors `{0, 1}^ι`. -/
@[expose] noncomputable def finsetBinaryVecEquiv {ι : Type*} [Fintype ι] :
    Finset ι ≃ {z : ι → ℝ // UnitCommitment.IsBinaryVec z} where
  toFun S := ⟨indicatorVec S, isBinaryVec_indicatorVec S⟩
  invFun z := binarySupport z.1
  left_inv := binarySupport_indicatorVec
  right_inv z := Subtype.ext (indicatorVec_binarySupport z.2)

@[simp, grind =] theorem finsetBinaryVecEquiv_apply_coe {ι : Type*} [Fintype ι] (S : Finset ι) :
    (finsetBinaryVecEquiv S : ι → ℝ) = indicatorVec S := rfl

@[simp, grind =] theorem finsetBinaryVecEquiv_symm_apply {ι : Type*} [Fintype ι]
    (z : {z : ι → ℝ // UnitCommitment.IsBinaryVec z}) :
    finsetBinaryVecEquiv.symm z = binarySupport z.1 := rfl

/-- There are `2 ^ Fintype.card ι` binary vectors in `ℝ^ι`. -/
theorem natCard_binaryVec {ι : Type*} [Fintype ι] :
    Nat.card {z : ι → ℝ // UnitCommitment.IsBinaryVec z} = 2 ^ Fintype.card ι := by
  classical
  rw [Nat.card_congr finsetBinaryVecEquiv.symm, Nat.card_eq_fintype_card, Fintype.card_finset]

/-- Set cardinality of `{z : Fin n → ℝ | UnitCommitment.IsBinaryVec z}` equals `2 ^ n`. -/
theorem ncard_isBinaryVec_fin (n : ℕ) :
    {z : Fin n → ℝ | UnitCommitment.IsBinaryVec z}.ncard = 2 ^ n := by
  rw [← Nat.card_coe_set_eq]
  exact (natCard_binaryVec (ι := Fin n)).trans (by simp)

/-- The inner product of `x` with `indicatorVec S` equals `∑ i ∈ S, x i`. -/
theorem dotProduct_indicatorVec {ι : Type*} [Fintype ι] (x : ι → ℝ) (S : Finset ι) :
    x ⬝ᵥ indicatorVec S = ∑ i ∈ S, x i := by
  classical
  simp only [dotProduct, indicatorVec_apply, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp

/-- For any binary vector `z`, `x ⬝ᵥ z` equals the sum of `x` over `binarySupport z`. -/
theorem dotProduct_eq_sum_binarySupport {ι : Type*} [Fintype ι] (x : ι → ℝ) {z : ι → ℝ}
    (hz : UnitCommitment.IsBinaryVec z) :
    x ⬝ᵥ z = ∑ i ∈ binarySupport z, x i := by
  conv_lhs => rw [← indicatorVec_binarySupport hz]
  exact dotProduct_indicatorVec x (binarySupport z)

/-- `indicatorVec S` solves binary subset sum iff `S` solves indexed subset sum. -/
theorem isBinarySubsetSumSol_indicatorVec_iff {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ)
    (S : Finset ι) :
    IsBinarySubsetSumSol x T (indicatorVec S) ↔ IsSubsetSumIdxSol x T S := by
  rw [isBinarySubsetSumSol_iff, isSubsetSumIdxSol_iff, dotProduct_indicatorVec]
  exact and_iff_right (isBinaryVec_indicatorVec S)

/-- For a binary vector `z`, `binarySupport z` solves indexed subset sum iff `z` solves binary
subset sum. -/
theorem isSubsetSumIdxSol_binarySupport_iff {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ)
    {z : ι → ℝ} (hz : UnitCommitment.IsBinaryVec z) :
    IsSubsetSumIdxSol x T (binarySupport z) ↔ IsBinarySubsetSumSol x T z := by
  rw [← isBinarySubsetSumSol_indicatorVec_iff, indicatorVec_binarySupport hz]

/-- When `x : ι → ℤ` is injective, mapping `S` into `Finset.univ.map ⟨x, hx⟩` solves set-based
subset sum iff `indicatorVec S` solves the real binary subset-sum problem. -/
theorem isSetSubsetSumSol_map_iff {ι : Type*} [Fintype ι] {x : ι → ℤ} (hx : Function.Injective x)
    (T : ℤ) (S : Finset ι) :
    IsSetSubsetSumSol (Finset.univ.map ⟨x, hx⟩) T (S.map ⟨x, hx⟩) ↔
      IsBinarySubsetSumSol (fun i ↦ (x i : ℝ)) (T : ℝ) (indicatorVec S) := by
  rw [isSetSubsetSumSol_iff, isBinarySubsetSumSol_indicatorVec_iff, isSubsetSumIdxSol_iff]
  have hsub : S.map ⟨x, hx⟩ ⊆ Finset.univ.map ⟨x, hx⟩ :=
    Finset.map_subset_map.mpr (Finset.subset_univ S)
  rw [and_iff_right hsub, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  exact_mod_cast Iff.rfl

/-- For injective `x : ι → ℤ`, `Y` solves `IsSetSubsetSumSol` on the image of `x` iff `Y` is the
image of `binarySupport z` for a binary subset-sum solution `z`. -/
theorem isSetSubsetSumSol_iff_exists_isBinarySubsetSumSol {ι : Type*} [Fintype ι] {x : ι → ℤ}
    (hx : Function.Injective x) (T : ℤ) (Y : Finset ℤ) :
    IsSetSubsetSumSol (Finset.univ.map ⟨x, hx⟩) T Y ↔
      ∃ z : ι → ℝ, IsBinarySubsetSumSol (fun i ↦ (x i : ℝ)) (T : ℝ) z ∧
        Y = (binarySupport z).map ⟨x, hx⟩ := by
  classical
  constructor
  · intro hY
    let S : Finset ι := Finset.univ.filter fun i ↦ x i ∈ Y
    have hmap : S.map ⟨x, hx⟩ = Y := by
      ext y
      simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      refine ⟨fun ⟨i, hi, hxy⟩ ↦ hxy ▸ hi, fun hy ↦ ?_⟩
      rcases Finset.mem_map.mp (hY.1 hy) with ⟨i, _, rfl⟩
      exact ⟨i, hy, rfl⟩
    refine ⟨indicatorVec S, ?_, by rw [binarySupport_indicatorVec, hmap]⟩
    rwa [← isSetSubsetSumSol_map_iff hx T S, hmap]
  · rintro ⟨z, hz, rfl⟩
    rw [isSetSubsetSumSol_map_iff hx T (binarySupport z), indicatorVec_binarySupport hz.1]
    exact hz

end SubsetSumFormulations

/-! ### Financial table sum structures and auditing consistency -/

section FinancialSumStructure

/-- Every rule constructed via `sumRuleOfOtherIdx` excludes its target row. -/
theorem isProperSumRule_sumRuleOfOtherIdx {n : ℕ} (k : Fin (n + 1)) (S : Finset (Fin n)) :
    IsProperSumRule (sumRuleOfOtherIdx k S) := by
  rw [isProperSumRule_iff, sumRuleOfOtherIdx_addends, sumRuleOfOtherIdx_target]
  intro hmem
  rcases Finset.mem_map.mp hmem with ⟨j, _, hj⟩
  exact Fin.succAbove_ne k j hj

/-- Compliance with `sumRuleOfOtherIdx k S` is equivalent to `S` solving the `n`-entry subset-sum
problem `colOtherEntries col k` with target `col k`. -/
theorem compliesWithRule_sumRuleOfOtherIdx_iff {n : ℕ} (col : Fin (n + 1) → ℤ)
    (k : Fin (n + 1)) (S : Finset (Fin n)) :
    CompliesWithRule col (sumRuleOfOtherIdx k S) ↔
      IsSubsetSumIdxSol (colOtherEntries col k) (col k) S := by
  rw [compliesWithRule_iff, isSubsetSumIdxSol_iff, sumRuleOfOtherIdx_addends,
    sumRuleOfOtherIdx_target, Finset.sum_map]
  rfl

/-- Exact correspondence between proper sum rules on `n + 1` rows with target `k` complying with
`col` and index subsets `S : Finset (Fin n)` solving `colOtherEntries col k` for target `col k`. -/
theorem compliesWithRule_iff_exists_colOtherEntries {n : ℕ} (col : Fin (n + 1) → ℤ)
    {r : SumRule (n + 1)} (hr : IsProperSumRule r) :
    CompliesWithRule col r ↔
      ∃ S : Finset (Fin n), r = sumRuleOfOtherIdx r.target S ∧
        IsSubsetSumIdxSol (colOtherEntries col r.target) (col r.target) S := by
  constructor
  · intro hc
    let S : Finset (Fin n) := Finset.univ.filter fun j ↦ r.target.succAbove j ∈ r.addends
    have hEq : r = sumRuleOfOtherIdx r.target S := by
      ext i
      · simp only [S, sumRuleOfOtherIdx_addends, Finset.mem_map, Finset.mem_filter,
          Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding, Fin.succAboveOrderEmb_apply]
        refine ⟨fun hi ↦ ?_, fun ⟨j, hj, hji⟩ ↦ hji ▸ hj⟩
        have hne : i ≠ r.target := fun h ↦ hr (h ▸ hi)
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
        exact ⟨j, hi, rfl⟩
      · rfl
    refine ⟨S, hEq, ?_⟩
    rw [← compliesWithRule_sumRuleOfOtherIdx_iff, ← hEq]
    exact hc
  · rintro ⟨S, hEq, hsol⟩
    rw [hEq, compliesWithRule_sumRuleOfOtherIdx_iff]
    exact hsol

/-- Every column complies with its extracted sum structure `extractedSumStructure col`. -/
theorem compliesWithSumStructure_extractedSumStructure {n : ℕ} (col : Fin (n + 1) → ℤ) :
    CompliesWithSumStructure col (extractedSumStructure col) := by
  classical
  rw [compliesWithSumStructure_iff]
  intro r hr
  simp only [extractedSumStructure_def, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image,
    Finset.mem_filter, true_and] at hr
  rcases hr with ⟨k, S, hS, rfl⟩
  exact (compliesWithRule_sumRuleOfOtherIdx_iff col k S).mpr hS

/-- A proper sum rule `r` belongs to `extractedSumStructure col` iff `col` complies with `r`. -/
theorem mem_extractedSumStructure_iff {n : ℕ} (col : Fin (n + 1) → ℤ)
    {r : SumRule (n + 1)} (hr : IsProperSumRule r) :
    r ∈ extractedSumStructure col ↔ CompliesWithRule col r := by
  classical
  constructor
  · exact fun hmem ↦ compliesWithSumStructure_extractedSumStructure col r hmem
  · intro hc
    obtain ⟨S, hEq, hsol⟩ := (compliesWithRule_iff_exists_colOtherEntries col hr).mp hc
    rw [hEq]
    simp only [extractedSumStructure_def, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image,
      Finset.mem_filter, true_and]
    exact ⟨r.target, S, hsol, rfl⟩

/-- Failure of a column to comply with a sum structure is equivalent to the existence of a specific
violated rule in the structure. -/
theorem not_compliesWithSumStructure_iff {m : ℕ} (col : Fin m → ℤ) (rules : Finset (SumRule m)) :
    ¬ CompliesWithSumStructure col rules ↔ ∃ r ∈ rules, ¬ CompliesWithRule col r := by
  rw [compliesWithSumStructure_iff]
  push Not
  rfl

/-- Cross-column consistency check: if column `col₁` complies with `rules` and column `col₂` does
not, there is a witness rule in `rules` satisfied by `col₁` and violated by `col₂`. -/
theorem exists_discrepant_rule_of_complies_of_not_complies {m : ℕ}
    {col₁ col₂ : Fin m → ℤ} {rules : Finset (SumRule m)}
    (h₁ : CompliesWithSumStructure col₁ rules) (h₂ : ¬ CompliesWithSumStructure col₂ rules) :
    ∃ r ∈ rules, CompliesWithRule col₁ r ∧ ¬ CompliesWithRule col₂ r := by
  obtain ⟨r, hr, hnot₂⟩ := (not_compliesWithSumStructure_iff col₂ rules).mp h₂
  exact ⟨r, hr, h₁ r hr, hnot₂⟩

/-- Multi-column table rule compliance reduces to single-column compliance under flattening
`finProdFinEquiv : Fin r × Fin c ≃ Fin (r * c)`. -/
theorem compliesWithTableRule_iff_flatten {r c : ℕ}
    (tbl : Fin r → Fin c → ℤ) (rule : TableSumRule r c) :
    CompliesWithTableRule tbl rule ↔
      CompliesWithRule
        (fun idx : Fin (r * c) ↦
          tbl (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)
        ⟨rule.addends.map finProdFinEquiv.toEmbedding, finProdFinEquiv rule.target⟩ := by
  rw [compliesWithTableRule_iff, compliesWithRule_iff, Finset.sum_map]
  simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply]

end FinancialSumStructure

/-! ### Subset sum as squared-error and rank-one QUBO minimization -/

section SubsetSumQubo

/-- `subsetSumSqErr` is nonnegative everywhere on `ℝ^ι`. -/
theorem subsetSumSqErr_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ) (z : ι → ℝ) :
    0 ≤ subsetSumSqErr x T z :=
  sq_nonneg _

/-- `subsetSumSqErr x T z` vanishes if and only if `x ⬝ᵥ z = T`. -/
theorem subsetSumSqErr_eq_zero_iff {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ) (z : ι → ℝ) :
    subsetSumSqErr x T z = 0 ↔ x ⬝ᵥ z = T := by
  rw [subsetSumSqErr_def, sq_eq_zero_iff, sub_eq_zero]

/-- `z` solves binary subset sum if and only if `z` is binary and has zero squared error. -/
theorem isBinarySubsetSumSol_iff_sqErr_eq_zero {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ)
    (z : ι → ℝ) :
    IsBinarySubsetSumSol x T z ↔ UnitCommitment.IsBinaryVec z ∧ subsetSumSqErr x T z = 0 := by
  rw [isBinarySubsetSumSol_iff, subsetSumSqErr_eq_zero_iff]

/-- Every finite-dimensional subset-sum instance admits a global minimizer of `subsetSumSqErr x T`
over `{0, 1}^ι`. -/
theorem exists_min_subsetSumSqErr {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ) :
    ∃ z, UnitCommitment.IsBinaryVec z ∧
      ∀ z', UnitCommitment.IsBinaryVec z' → subsetSumSqErr x T z ≤ subsetSumSqErr x T z' := by
  have hfin : {z : ι → ℝ | UnitCommitment.IsBinaryVec z}.Finite :=
    UnitCommitment.finite_isBinaryVec
  have hne : hfin.toFinset.Nonempty :=
    hfin.toFinset_nonempty.mpr ⟨0, UnitCommitment.isBinaryVec_zero⟩
  obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image hfin.toFinset (subsetSumSqErr x T) hne
  exact ⟨z, hfin.mem_toFinset.mp hz, fun z' hz' ↦ hmin z' (hfin.mem_toFinset.mpr hz')⟩

/-- When a binary subset-sum solution exists, global binary minimizers of `subsetSumSqErr x T`
coincide with exact binary subset-sum solutions. -/
theorem min_subsetSumSqErr_iff_isBinarySubsetSumSol {ι : Type*} [Fintype ι] {x : ι → ℝ} {T : ℝ}
    (hfeas : ∃ z₀, IsBinarySubsetSumSol x T z₀) (z : ι → ℝ) :
    (UnitCommitment.IsBinaryVec z ∧
        ∀ z', UnitCommitment.IsBinaryVec z' → subsetSumSqErr x T z ≤ subsetSumSqErr x T z') ↔
      IsBinarySubsetSumSol x T z := by
  rw [isBinarySubsetSumSol_iff_sqErr_eq_zero]
  refine and_congr_right fun _ ↦ ⟨fun hmin ↦ ?_, fun hz0 z' _ ↦ hz0 ▸ subsetSumSqErr_nonneg x T z'⟩
  obtain ⟨z₀, hz₀bin, hz₀zero⟩ := by
    simpa only [isBinarySubsetSumSol_iff_sqErr_eq_zero] using hfeas
  exact le_antisymm ((hmin z₀ hz₀bin).trans_eq hz₀zero) (subsetSumSqErr_nonneg x T z)

/-- Set-based squared-error equivalence: when a subset of `X` sums to `T`, global minimizers of
`(T - ∑ y ∈ Y, y)^2` over `Y ⊆ X` coincide with exact set-based subset-sum solutions. -/
theorem min_setSubsetSumSqErr_iff_isSetSubsetSumSol {X : Finset ℤ} {T : ℤ}
    (hfeas : ∃ Y₀, IsSetSubsetSumSol X T Y₀) (Y : Finset ℤ) :
    (Y ⊆ X ∧ ∀ Y', Y' ⊆ X → (T - ∑ y ∈ Y, y) ^ 2 ≤ (T - ∑ y ∈ Y', y) ^ 2) ↔
      IsSetSubsetSumSol X T Y := by
  rw [isSetSubsetSumSol_iff]
  refine and_congr_right fun _ ↦ ⟨fun hmin ↦ ?_, fun hY Y' _ ↦ ?_⟩
  · obtain ⟨Y₀, hY₀sub, hY₀sum⟩ := hfeas
    have hle : (T - ∑ y ∈ Y, y) ^ 2 ≤ 0 := by
      simpa [hY₀sum] using hmin Y₀ hY₀sub
    have hzero : (T - ∑ y ∈ Y, y) ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
    linarith [sq_eq_zero_iff.mp hzero]
  · rw [hY, sub_self]
    simpa using sq_nonneg (T - ∑ y ∈ Y', y)

/-- When a binary subset-sum instance is infeasible, every binary vector has strictly positive
squared error. -/
theorem subsetSumSqErr_pos_of_infeasible {ι : Type*} [Fintype ι] {x : ι → ℝ} {T : ℝ}
    (hinf : ¬ ∃ z₀, IsBinarySubsetSumSol x T z₀) {z : ι → ℝ}
    (hz : UnitCommitment.IsBinaryVec z) :
    0 < subsetSumSqErr x T z := by
  refine lt_of_le_of_ne (subsetSumSqErr_nonneg x T z) fun hzero ↦ hinf ⟨z, ?_⟩
  exact (isBinarySubsetSumSol_iff_sqErr_eq_zero x T z).mpr ⟨hz, hzero.symm⟩

/-- The outer-product QUBO matrix `subsetSumQuboMat x` is symmetric. -/
theorem isSymm_subsetSumQuboMat {ι : Type*} (x : ι → ℝ) :
    (subsetSumQuboMat x).IsSymm := by
  ext i j
  simp [mul_comm]

/-- The outer-product QUBO matrix `subsetSumQuboMat x` is positive semidefinite. -/
theorem posSemidef_subsetSumQuboMat {ι : Type*} (x : ι → ℝ) :
    (subsetSumQuboMat x).PosSemidef := by
  refine ⟨?_, fun y ↦ ?_⟩
  · ext i j; simp [mul_comm]
  · have hsq : (y.sum fun i yi ↦ yi * x i) ^ 2 =
        y.sum fun i yi ↦ y.sum fun j yj ↦ star yi * subsetSumQuboMat x i j * yj := by
      simp only [Finsupp.sum, sq, Finset.sum_mul_sum, star_trivial, subsetSumQuboMat_apply]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [← hsq]
    exact sq_nonneg _

/-- Quadratic form identity `z ⬝ᵥ subsetSumQuboMat x *ᵥ z = (x ⬝ᵥ z)^2`. -/
theorem dotProduct_subsetSumQuboMat_mulVec {ι : Type*} [Fintype ι] (x z : ι → ℝ) :
    z ⬝ᵥ subsetSumQuboMat x *ᵥ z = (x ⬝ᵥ z) ^ 2 := by
  have hlhs : z ⬝ᵥ subsetSumQuboMat x *ᵥ z = ∑ i, ∑ j, (x i * z i) * (x j * z j) := by
    simp only [dotProduct, Matrix.mulVec, subsetSumQuboMat_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hrhs : (x ⬝ᵥ z) ^ 2 = ∑ i, ∑ j, (x i * z i) * (x j * z j) := by
    simp only [dotProduct, sq, Finset.sum_mul_sum]
  rw [hlhs, hrhs]

/-- Bridge from `subsetSumQuboEnergy` to `Optimization.Qubo.quboObj`. -/
theorem subsetSumQuboEnergy_eq_quboObj {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ) (z : ι → ℝ) :
    subsetSumQuboEnergy x T z =
      quboObj (subsetSumQuboMat x) (-subsetSumQuboVec x T) 0 z := by
  simp [sub_eq_add_neg]

/-- Exact algebraic decomposition `(x ⬝ᵥ z - T)^2 = subsetSumQuboEnergy x T z + T^2`. -/
theorem subsetSumSqErr_eq_quboEnergy_add_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ)
    (z : ι → ℝ) :
    subsetSumSqErr x T z = subsetSumQuboEnergy x T z + T ^ 2 := by
  have hlin : subsetSumQuboVec x T ⬝ᵥ z = 2 * T * (x ⬝ᵥ z) := by
    simp only [dotProduct, subsetSumQuboVec_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [subsetSumSqErr_def, subsetSumQuboEnergy_def, dotProduct_subsetSumQuboMat_mulVec, hlin]
  ring

/-- `subsetSumQuboEnergy x T z` is bounded below by `-T^2` for all `z : ι → ℝ`. -/
theorem neg_sq_le_subsetSumQuboEnergy {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ) (z : ι → ℝ) :
    -T ^ 2 ≤ subsetSumQuboEnergy x T z := by
  linarith [subsetSumSqErr_nonneg x T z, subsetSumSqErr_eq_quboEnergy_add_sq x T z]

/-- `subsetSumQuboEnergy x T z` attains its universal lower bound `-T^2` iff `x ⬝ᵥ z = T`. -/
theorem subsetSumQuboEnergy_eq_neg_sq_iff {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ)
    (z : ι → ℝ) :
    subsetSumQuboEnergy x T z = -T ^ 2 ↔ x ⬝ᵥ z = T := by
  rw [← subsetSumSqErr_eq_zero_iff, subsetSumSqErr_eq_quboEnergy_add_sq]
  constructor <;> intro h <;> linarith

/-- Global QUBO minimizers of `(subsetSumQuboMat x, -subsetSumQuboVec x T, 0)` coincide
unconditionally with global binary minimizers of `subsetSumSqErr x T`. -/
theorem isQUBOMinSol_subsetSum_iff_min_sqErr {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ)
    (z : ι → ℝ) :
    IsQUBOMinSol (subsetSumQuboMat x) (-subsetSumQuboVec x T) 0 z ↔
      UnitCommitment.IsBinaryVec z ∧
        ∀ z', UnitCommitment.IsBinaryVec z' → subsetSumSqErr x T z ≤ subsetSumSqErr x T z' := by
  rw [isQUBOMinSol_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun z' ↦ imp_congr_right fun _ ↦ ?_
  rw [← subsetSumQuboEnergy_eq_quboObj, ← subsetSumQuboEnergy_eq_quboObj,
    subsetSumSqErr_eq_quboEnergy_add_sq x T z, subsetSumSqErr_eq_quboEnergy_add_sq x T z']
  constructor <;> intro h <;> linarith

/-- Ground-state QUBO optimality for subset sum under feasibility. -/
theorem isQUBOMinSol_subsetSum_iff_isBinarySubsetSumSol {ι : Type*} [Fintype ι] {x : ι → ℝ}
    {T : ℝ} (hfeas : ∃ z₀, IsBinarySubsetSumSol x T z₀) (z : ι → ℝ) :
    IsQUBOMinSol (subsetSumQuboMat x) (-subsetSumQuboVec x T) 0 z ↔
      IsBinarySubsetSumSol x T z := by
  rw [isQUBOMinSol_subsetSum_iff_min_sqErr, min_subsetSumSqErr_iff_isBinarySubsetSumSol hfeas]

/-- Ground-state optimality for the hollowed symmetric subset-sum QUBO under feasibility. -/
theorem isQUBOMinSol_hollowSubsetSum_iff_isBinarySubsetSumSol {ι : Type*} [Fintype ι] {x : ι → ℝ}
    {T : ℝ} (hfeas : ∃ z₀, IsBinarySubsetSumSol x T z₀) (z : ι → ℝ) :
    IsQUBOMinSol (hollowSymmMat (subsetSumQuboMat x))
        (-hollowLinVec (subsetSumQuboMat x) (subsetSumQuboVec x T)) 0 z ↔
      IsBinarySubsetSumSol x T z := by
  have hlin : hollowLinVec (-subsetSumQuboMat x) (-subsetSumQuboVec x T) =
      -hollowLinVec (subsetSumQuboMat x) (subsetSumQuboVec x T) := by
    ext i
    simp only [hollowLinVec_apply, Pi.neg_apply, Matrix.neg_apply]
    ring
  rw [← hlin, ← isQUBOMinSol_hollowSymmMat_iff,
    isQUBOMinSol_subsetSum_iff_isBinarySubsetSumSol hfeas]

end SubsetSumQubo

/-! ### Bipolar Ising reduction for subset sum -/

section BipolarIsing

/-- Closed-form expression `subsetSumIsingVec x T = ((1 / 2) * (∑ i, x i) - T) • x`. -/
theorem subsetSumIsingVec_eq {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ) :
    subsetSumIsingVec x T = ((1 / 2 : ℝ) * (∑ i, x i) - T) • x := by
  ext i
  simp only [subsetSumIsingVec_apply, Matrix.mulVec, dotProduct, subsetSumQuboMat_apply,
    Pi.one_apply, mul_one, ← Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  ring

/-- Exact squared-error decomposition in bipolar spin coordinates. -/
theorem subsetSumSqErr_bipolarToBinary_eq_isingObj {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ)
    (s : ι → ℝ) :
    subsetSumSqErr x T (bipolarToBinary s) =
      isingObj (subsetSumIsingMat x) (subsetSumIsingVec x T) s +
        ((1 / 2 : ℝ) * (∑ i, x i) - T) ^ 2 := by
  have h1 : (1 : ι → ℝ) ⬝ᵥ subsetSumQuboMat x *ᵥ 1 = (∑ i, x i) ^ 2 := by
    rw [dotProduct_subsetSumQuboMat_mulVec, dotProduct_one]
  have h2 : subsetSumQuboVec x T ⬝ᵥ 1 = 2 * T * ∑ i, x i := by
    simp only [dotProduct, subsetSumQuboVec_apply, Pi.one_apply, mul_one, ← Finset.mul_sum]
  have hq : subsetSumQuboEnergy x T (bipolarToBinary s) =
      quboObj (subsetSumQuboMat x) (-subsetSumQuboVec x T) 0 (bipolarToBinary s) :=
    subsetSumQuboEnergy_eq_quboObj x T (bipolarToBinary s)
  rw [subsetSumSqErr_eq_quboEnergy_add_sq, hq,
    qubo_bipolarToBinary_eq_isingObj_add_const (isSymm_subsetSumQuboMat x)
      (subsetSumQuboVec x T) 0 s,
    ← subsetSumIsingMat_def, ← subsetSumIsingVec_def, h1, h2]
  ring

/-- Under feasibility, global minimizers of the subset-sum Ising objective over `{-1, 1}^ι`
coincide with bipolar spins whose binary image solves subset sum. -/
theorem isIsingMinSol_subsetSum_iff_isBinarySubsetSumSol {ι : Type*} [Fintype ι] {x : ι → ℝ}
    {T : ℝ} (hfeas : ∃ z₀, IsBinarySubsetSumSol x T z₀) (s : ι → ℝ) :
    IsIsingMinSol (subsetSumIsingMat x) (subsetSumIsingVec x T) s ↔
      IsBinarySubsetSumSol x T (bipolarToBinary s) := by
  rw [subsetSumIsingMat_def, subsetSumIsingVec_def,
    isIsingMinSol_quboToIsing_iff (isSymm_subsetSumQuboMat x),
    isQUBOMinSol_subsetSum_iff_isBinarySubsetSumSol hfeas]

end BipolarIsing

/-! ### Intended-domain benchmarks and infeasible sharpness witnesses -/

section BenchmarksAndWitnesses

/-- Infeasible `Fin 2` subset-sum witness (`x = ![2, 4]`, `T = 5`). -/
theorem infeasible_subsetSumSqErr_fin_two_witness :
    (¬ ∃ z₀ : Fin 2 → ℝ, IsBinarySubsetSumSol ![(2 : ℝ), 4] 5 z₀) ∧
      IsQUBOMinSol (subsetSumQuboMat ![(2 : ℝ), 4])
        (-subsetSumQuboVec ![(2 : ℝ), 4] 5) 0 ![0, 1] ∧
      subsetSumSqErr ![(2 : ℝ), 4] 5 ![0, 1] = 1 ∧
      ¬ IsBinarySubsetSumSol ![(2 : ℝ), 4] 5 ![0, 1] := by
  have hbin01 : UnitCommitment.IsBinaryVec ![(0 : ℝ), 1] :=
    (UnitCommitment.isBinaryVec_iff _).mpr fun i ↦ by
      fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hsq01 : subsetSumSqErr ![(2 : ℝ), 4] 5 ![0, 1] = 1 := by
    rw [subsetSumSqErr_def]
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hge1 : ∀ z : Fin 2 → ℝ, UnitCommitment.IsBinaryVec z →
      1 ≤ subsetSumSqErr ![(2 : ℝ), 4] 5 z := by
    intro z hz
    have hz0 := (UnitCommitment.isBinaryVec_iff z).mp hz 0
    have hz1 := (UnitCommitment.isBinaryVec_iff z).mp hz 1
    simp only [subsetSumSqErr_apply, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rcases hz0 with h0 | h0 <;> rcases hz1 with h1 | h1 <;> rw [h0, h1] <;> norm_num
  have hinf : ¬ ∃ z₀ : Fin 2 → ℝ, IsBinarySubsetSumSol ![(2 : ℝ), 4] 5 z₀ := by
    rintro ⟨z₀, hz₀⟩
    have hzero : subsetSumSqErr ![(2 : ℝ), 4] 5 z₀ = 0 :=
      ((isBinarySubsetSumSol_iff_sqErr_eq_zero _ _ _).mp hz₀).2
    linarith [hge1 z₀ hz₀.1]
  refine ⟨hinf, ?_, hsq01, fun hsol ↦ hinf ⟨![0, 1], hsol⟩⟩
  rw [isQUBOMinSol_subsetSum_iff_min_sqErr]
  exact ⟨hbin01, fun z' hz' ↦ by linarith [hge1 z' hz']⟩

/-- Set-based infeasible subset-sum witness on `X = {2, 4}` and `T = 5`. -/
theorem infeasible_setSubsetSumSqErr_witness :
    (¬ ∃ Y₀ : Finset ℤ, IsSetSubsetSumSol ({2, 4} : Finset ℤ) 5 Y₀) ∧
      (({4} : Finset ℤ) ⊆ ({2, 4} : Finset ℤ) ∧
        ∀ Y', Y' ⊆ ({2, 4} : Finset ℤ) →
          (5 - ∑ y ∈ ({4} : Finset ℤ), y) ^ 2 ≤ (5 - ∑ y ∈ Y', y) ^ 2) ∧
      ¬ IsSetSubsetSumSol ({2, 4} : Finset ℤ) 5 ({4} : Finset ℤ) := by
  have hge1 : ∀ Y' : Finset ℤ, Y' ⊆ ({2, 4} : Finset ℤ) → 1 ≤ (5 - ∑ y ∈ Y', y) ^ 2 := by
    intro Y' hY'
    have hdvd : (2 : ℤ) ∣ ∑ y ∈ Y', y := by
      refine Finset.dvd_sum fun y hy ↦ ?_
      have hyX := hY' hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hyX
      rcases hyX with rfl | rfl <;> decide
    have hne : ∑ y ∈ Y', y ≠ 5 := by
      rintro hsum
      rw [hsum] at hdvd
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt <;>
      · have hstep : ∑ y ∈ Y', y ≤ 4 ∨ 6 ≤ ∑ y ∈ Y', y := by omega
        rcases hstep with hle | hge <;>
          · rw [sq]
            have : 1 ≤ 5 - ∑ y ∈ Y', y ∨ 5 - ∑ y ∈ Y', y ≤ -1 := by omega
            rcases this with hp | hn
            · exact le_trans (by norm_num) (mul_self_le_mul_self (by omega) hp)
            · have hn' : 1 ≤ -(5 - ∑ y ∈ Y', y) := by omega
              have hsq : 1 ≤ -(5 - ∑ y ∈ Y', y) * -(5 - ∑ y ∈ Y', y) :=
                le_trans (by norm_num) (mul_self_le_mul_self (by omega) hn')
              linarith
  refine ⟨?_, ⟨by decide, fun Y' hY' ↦ ?_⟩, by decide⟩
  · rintro ⟨Y₀, hY₀sub, hY₀sum⟩
    have h1 := hge1 Y₀ hY₀sub
    rw [hY₀sum] at h1
    norm_num at h1
  · simpa using hge1 Y' hY'

/-- Mixed-sign `Fin 4` financial subset-sum benchmark (`x = ![120, -45, 80, 35]`, `T = 110`). -/
theorem financial_subsetSum_fin_four_witness :
    let x : Fin 4 → ℝ := ![120, -45, 80, 35]
    let z : Fin 4 → ℝ := ![1, 1, 0, 1]
    let s : Fin 4 → ℝ := ![1, 1, -1, 1]
    IsBinarySubsetSumSol x 110 z ∧
      IsQUBOMinSol (subsetSumQuboMat x) (-subsetSumQuboVec x 110) 0 z ∧
      IsIsingMinSol (subsetSumIsingMat x) (subsetSumIsingVec x 110) s ∧
      bipolarSupport s = ({0, 1, 3} : Finset (Fin 4)) := by
  dsimp only
  have hz_bin : UnitCommitment.IsBinaryVec ![(1 : ℝ), 1, 0, 1] :=
    (UnitCommitment.isBinaryVec_iff _).mpr fun i ↦ by
      fin_cases i <;> [exact Or.inr rfl; exact Or.inr rfl; exact Or.inl rfl; exact Or.inr rfl]
  have hz_sol : IsBinarySubsetSumSol ![(120 : ℝ), -45, 80, 35] 110 ![1, 1, 0, 1] := by
    refine ⟨hz_bin, ?_⟩
    simp only [dotProduct, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hfeas : ∃ z₀, IsBinarySubsetSumSol ![(120 : ℝ), -45, 80, 35] 110 z₀ := ⟨_, hz_sol⟩
  have hbip : bipolarToBinary ![(1 : ℝ), 1, -1, 1] = ![(1 : ℝ), 1, 0, 1] := by
    ext i; fin_cases i <;> norm_num [bipolarToBinary_apply]
  refine ⟨hz_sol,
    (isQUBOMinSol_subsetSum_iff_isBinarySubsetSumSol hfeas _).mpr hz_sol,
    (isIsingMinSol_subsetSum_iff_isBinarySubsetSumSol hfeas _).mpr (hbip.symm ▸ hz_sol), ?_⟩
  ext i
  fin_cases i <;> norm_num [mem_bipolarSupport_iff]

/-- Five-row financial table benchmark demonstrating sum-structure compliance and discrepancy. -/
theorem financial_sumStructure_fin_five_witness :
    let col₁ : Fin 5 → ℤ := ![40, 60, 100, -25, 35]
    let col₂ : Fin 5 → ℤ := ![40, 60, 95, -25, 35]
    let r₁ : SumRule 5 := ⟨{0, 1}, 2⟩
    let r₂ : SumRule 5 := ⟨{1, 3}, 4⟩
    let rules : Finset (SumRule 5) := {r₁, r₂}
    CompliesWithSumStructure col₁ rules ∧
      ¬ CompliesWithSumStructure col₂ rules ∧
      (∃ r ∈ rules, CompliesWithRule col₁ r ∧ ¬ CompliesWithRule col₂ r) ∧
      (∀ r ∈ rules, ∃ S : Finset (Fin 4),
        r = sumRuleOfOtherIdx r.target S ∧
          IsSubsetSumIdxSol (colOtherEntries col₁ r.target) (col₁ r.target) S) := by
  dsimp only
  have hc₁ : CompliesWithRule (![40, 60, 100, -25, 35] : Fin 5 → ℤ) ⟨{0, 1}, 2⟩ := by decide
  have hc₂ : CompliesWithRule (![40, 60, 100, -25, 35] : Fin 5 → ℤ) ⟨{1, 3}, 4⟩ := by decide
  have hr₁ : IsProperSumRule (⟨{0, 1}, 2⟩ : SumRule 5) := by decide
  have hr₂ : IsProperSumRule (⟨{1, 3}, 4⟩ : SumRule 5) := by decide
  have hcomp₁ : CompliesWithSumStructure (![40, 60, 100, -25, 35] : Fin 5 → ℤ)
      {⟨{0, 1}, 2⟩, ⟨{1, 3}, 4⟩} := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact hc₁
    · rw [Finset.mem_singleton.mp hr']
      exact hc₂
  have hnot₂ : ¬ CompliesWithSumStructure (![40, 60, 95, -25, 35] : Fin 5 → ℤ)
      {⟨{0, 1}, 2⟩, ⟨{1, 3}, 4⟩} := by
    rw [not_compliesWithSumStructure_iff]
    exact ⟨⟨{0, 1}, 2⟩, by simp, by decide⟩
  refine ⟨hcomp₁, hnot₂, exists_discrepant_rule_of_complies_of_not_complies hcomp₁ hnot₂,
    fun r hr ↦ ?_⟩
  rcases Finset.mem_insert.mp hr with rfl | hr'
  · exact (compliesWithRule_iff_exists_colOtherEntries _ hr₁).mp hc₁
  · rw [Finset.mem_singleton.mp hr']
    exact (compliesWithRule_iff_exists_colOtherEntries _ hr₂).mp hc₂

/-- Multi-column table sum rule witness (`2 × 3` table). -/
theorem multiColumn_table_sumRule_witness :
    let tbl : Fin 2 → Fin 3 → ℤ := fun i j ↦
      if i = 0 ∧ j = 0 then 30
      else if i = 0 ∧ j = 1 then 45
      else if i = 1 ∧ j = 0 then 25
      else if i = 0 ∧ j = 2 then 100
      else 0
    let rule : TableSumRule 2 3 := ⟨{(0, 0), (0, 1), (1, 0)}, (0, 2)⟩
    CompliesWithTableRule tbl rule ∧
      CompliesWithRule
        (fun idx : Fin (2 * 3) ↦
          tbl (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)
        ⟨rule.addends.map finProdFinEquiv.toEmbedding, finProdFinEquiv rule.target⟩ := by
  dsimp only
  have htbl : CompliesWithTableRule
      (fun (i : Fin 2) (j : Fin 3) ↦
        if i = 0 ∧ j = 0 then (30 : ℤ)
        else if i = 0 ∧ j = 1 then 45
        else if i = 1 ∧ j = 0 then 25
        else if i = 0 ∧ j = 2 then 100
        else 0)
      ⟨{(0, 0), (0, 1), (1, 0)}, (0, 2)⟩ := by decide
  exact ⟨htbl, (compliesWithTableRule_iff_flatten _ _).mp htbl⟩

end BenchmarksAndWitnesses

end Papers.arxiv_2211_02653
