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

public import Papers.arxiv_2211_02653.HopfieldSubsetSum

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Quantum Annealing Multiplicity, Minor-Embedding Bounds, and Audit Benchmarks

Formalizes under standard Lean axioms the combinatorial multiplicity, QUBO global-optima counting,
hierarchical sum-structure multiplicity, bounded-degree complete-minor logical-qubit capacity
bounds, and multi-optima financial audit benchmark from Sections 3.1, 4, and 5 of David Biesner,
Thore Gerlach, Christian Bauckhage, Bernd Kliem, and Rafet Sifa, *"Solving Subset Sum Problems
using Quantum Inspired Optimization Algorithms with Applications in Auditing and Financial Data
Analysis"* (`arXiv:2211.02653v1`, `paper_doceng.tex`).

## Main declarations

- **Bounded-magnitude subset-sum multiplicity**:
  `exists_distinct_subsets_eq_sum_of_two_pow_gt`,
  `exists_distinct_subsets_eq_sum_of_two_pow_gt_Icc`.
- **Quantum-annealing QUBO optima counting and hierarchical sum structures**:
  `mem_quboOptimalSubsets_iff_isSubsetSumIdxSol`, `quboOptimaCount_eq_card_solutions`,
  `two_le_quboOptimaCount_of_decomposable_entry`.
- **Hardware minor-embedding logical-qubit capacity bounds**:
  `quboCompleteMinor_qubit_bound`, `dwaveAdvantage_minor_qubit_bound`.
- **Multi-optima financial audit benchmark**:
  `quantumAnnealing_multiOptima_audit_benchmark`.
-/

public section

namespace Papers.arxiv_2211_02653

open NeuralNetwork Optimization.Qubo

private lemma subsetSum_mem_Icc {n : ℕ} {x : Fin n → ℤ} {X_min X_max : ℤ}
    (hx : ∀ i : Fin n, X_min ≤ x i ∧ x i ≤ X_max) (S : Finset (Fin n)) :
    min 0 ((n : ℤ) * X_min) ≤ ∑ i ∈ S, x i ∧ ∑ i ∈ S, x i ≤ max 0 ((n : ℤ) * X_max) := by
  have hcard : (S.card : ℤ) ≤ (n : ℤ) := by
    exact_mod_cast S.card_le_univ.trans_eq (Fintype.card_fin n)
  have hcard0 : (0 : ℤ) ≤ (S.card : ℤ) := Nat.cast_nonneg S.card
  have hlo_sum : (S.card : ℤ) * X_min ≤ ∑ i ∈ S, x i :=
    (by simp : (S.card : ℤ) * X_min = ∑ _i ∈ S, X_min).trans_le
      (Finset.sum_le_sum fun i _ ↦ (hx i).1)
  have hhi_sum : ∑ i ∈ S, x i ≤ (S.card : ℤ) * X_max :=
    (Finset.sum_le_sum fun i _ ↦ (hx i).2).trans_eq (by simp)
  refine ⟨?_, ?_⟩
  · by_cases hmin : X_min ≤ 0
    · exact (min_le_right 0 _).trans ((mul_le_mul_of_nonpos_right hcard hmin).trans hlo_sum)
    · exact (min_le_left 0 _).trans ((mul_nonneg hcard0 (by omega)).trans hlo_sum)
  · by_cases hmax : 0 ≤ X_max
    · exact hhi_sum.trans ((mul_le_mul_of_nonneg_right hcard hmax).trans (le_max_right 0 _))
    · exact hhi_sum.trans ((mul_nonpos_of_nonneg_of_nonpos hcard0 (by omega)).trans
        (le_max_left 0 _))

/-- **Subset-Sum Multiplicity Pigeonhole Theorem**: when `x : Fin n → ℤ` has entries bounded in
`[X_min, X_max]` and `2 ^ n` strictly exceeds the number of integers
`(max 0 ((n : ℤ) * X_max) - min 0 ((n : ℤ) * X_min) + 1).toNat` in the achievable subset-sum span,
there exist two distinct index subsets `S₁ ≠ S₂` with the exact same subset sum. -/
theorem exists_distinct_subsets_eq_sum_of_two_pow_gt {n : ℕ} {x : Fin n → ℤ} {X_min X_max : ℤ}
    (hx : ∀ i : Fin n, X_min ≤ x i ∧ x i ≤ X_max)
    (hgt : (max 0 ((n : ℤ) * X_max) - min 0 ((n : ℤ) * X_min) + 1).toNat < 2 ^ n) :
    ∃ S₁ S₂ : Finset (Fin n), S₁ ≠ S₂ ∧ ∑ i ∈ S₁, x i = ∑ i ∈ S₂, x i := by
  let lo : ℤ := min 0 ((n : ℤ) * X_min)
  let hi : ℤ := max 0 ((n : ℤ) * X_max)
  let M : ℕ := (hi - lo + 1).toNat
  let f : Finset (Fin n) → Fin M := fun S ↦
    ⟨((∑ i ∈ S, x i) - lo).toNat, by
      obtain ⟨hlo, _⟩ := subsetSum_mem_Icc hx S; dsimp [M, lo, hi]; omega⟩
  have hcard : Fintype.card (Fin M) < Fintype.card (Finset (Fin n)) := by
    simpa [M, lo, hi] using hgt
  obtain ⟨S₁, S₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hval := congrArg Fin.val hfeq
  obtain ⟨hlo₁, _⟩ := subsetSum_mem_Icc hx S₁
  obtain ⟨hlo₂, _⟩ := subsetSum_mem_Icc hx S₂
  exact ⟨S₁, S₂, hne, by dsimp [f, lo] at hval; omega⟩

/-- **Mixed-Sign Interval Multiplicity Theorem** (Section 3.1, eq. (14)): when `X_min ≤ 0 ≤ X_max`
and `2 ^ n` strictly exceeds the exact integer cardinality `((n : ℤ) * (X_max - X_min) + 1).toNat`
of `[n * X_min, n * X_max]`, two distinct subsets have equal sum. -/
theorem exists_distinct_subsets_eq_sum_of_two_pow_gt_Icc {n : ℕ} {x : Fin n → ℤ}
    {X_min X_max : ℤ} (hmin : X_min ≤ 0) (hmax : 0 ≤ X_max)
    (hx : ∀ i : Fin n, X_min ≤ x i ∧ x i ≤ X_max)
    (hgt : ((n : ℤ) * (X_max - X_min) + 1).toNat < 2 ^ n) :
    ∃ S₁ S₂ : Finset (Fin n), S₁ ≠ S₂ ∧ ∑ i ∈ S₁, x i = ∑ i ∈ S₂, x i := by
  have hlo : min 0 ((n : ℤ) * X_min) = (n : ℤ) * X_min :=
    min_eq_right (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hmin)
  have hhi : max 0 ((n : ℤ) * X_max) = (n : ℤ) * X_max :=
    max_eq_right (mul_nonneg (Nat.cast_nonneg n) hmax)
  have hsub : max 0 ((n : ℤ) * X_max) - min 0 ((n : ℤ) * X_min) + 1 =
      (n : ℤ) * (X_max - X_min) + 1 := by
    rw [hlo, hhi]; ring
  exact exists_distinct_subsets_eq_sum_of_two_pow_gt hx (by simpa [hsub] using hgt)

/-- When `col` complies with a proper sum rule `r`, the QUBO global optima at target row `r.target`
coincide with exact subset-sum solutions (`IsSubsetSumIdxSol (colOtherEntries col r.target)
(col r.target)`). -/
theorem mem_quboOptimalSubsets_iff_isSubsetSumIdxSol {n : ℕ} {col : Fin (n + 1) → ℤ}
    {r : SumRule (n + 1)} (hr : IsProperSumRule r) (hc : CompliesWithRule col r)
    (S : Finset (Fin n)) :
    S ∈ quboOptimalSubsets col r.target ↔
      IsSubsetSumIdxSol (colOtherEntries col r.target) (col r.target) S := by
  let xZ := colOtherEntries col r.target
  let xR : Fin n → ℝ := fun j ↦ (xZ j : ℝ)
  obtain ⟨S₀, _, hS₀⟩ := (compliesWithRule_iff_exists_colOtherEntries col hr).mp hc
  have hS₀R : IsSubsetSumIdxSol xR (col r.target : ℝ) S₀ := by
    rw [isSubsetSumIdxSol_iff]
    have hZ : ∑ j ∈ S₀, xZ j = col r.target := (isSubsetSumIdxSol_iff _ _ _).mp hS₀
    change ∑ j ∈ S₀, (xZ j : ℝ) = (col r.target : ℝ)
    rw [← Int.cast_sum, hZ]
  have hfeas : ∃ z₀, IsBinarySubsetSumSol xR (col r.target : ℝ) z₀ :=
    ⟨indicatorVec S₀, (isBinarySubsetSumSol_indicatorVec_iff xR _ S₀).mpr hS₀R⟩
  rw [mem_quboOptimalSubsets_iff, isQUBOMinSol_subsetSum_iff_isBinarySubsetSumSol hfeas,
    isBinarySubsetSumSol_indicatorVec_iff, isSubsetSumIdxSol_iff, isSubsetSumIdxSol_iff,
    ← Int.cast_sum]
  exact Int.cast_inj

/-- **Quantum-Annealing Global-Optima Count Theorem**: whenever a column `col` complies with a
proper sum rule `r`, `quboOptimaCount col r.target` equals the exact number of valid subset-sum
solutions over the non-target entries and is at least `1`. -/
theorem quboOptimaCount_eq_card_solutions {n : ℕ} {col : Fin (n + 1) → ℤ}
    {r : SumRule (n + 1)} (hr : IsProperSumRule r) (hc : CompliesWithRule col r) :
    quboOptimaCount col r.target =
      (Finset.univ.filter fun S : Finset (Fin n) ↦
        ∑ i ∈ S, colOtherEntries col r.target i = col r.target).card ∧
      1 ≤ quboOptimaCount col r.target := by
  have heq : quboOptimalSubsets col r.target =
      Finset.univ.filter fun S : Finset (Fin n) ↦
        ∑ i ∈ S, colOtherEntries col r.target i = col r.target := by
    ext S
    rw [Finset.mem_filter, mem_quboOptimalSubsets_iff_isSubsetSumIdxSol hr hc S,
      isSubsetSumIdxSol_iff]
    exact (and_iff_right (Finset.mem_univ S)).symm
  obtain ⟨S₀, _, hS₀⟩ := (compliesWithRule_iff_exists_colOtherEntries col hr).mp hc
  exact ⟨by rw [quboOptimaCount_def, heq],
    Finset.card_pos.mpr ⟨S₀, (mem_quboOptimalSubsets_iff_isSubsetSumIdxSol hr hc S₀).mpr hS₀⟩⟩

/-- **Hierarchical Sum-Structure Multiplicity Theorem** (Section 4): if `col` complies with a
proper sum rule `r`, `S` is a subset-sum solution for target row `r.target` containing an entry `i`
that is itself the sum of a subset `T` of other entries disjoint from `S` (hence `i ∉ T`), then
substituting `T` for `i` produces a distinct QUBO global optimum `S' = (S.erase i) ∪ T`, so
`2 ≤ quboOptimaCount col r.target`. -/
theorem two_le_quboOptimaCount_of_decomposable_entry {n : ℕ} {col : Fin (n + 1) → ℤ}
    {r : SumRule (n + 1)} (hr : IsProperSumRule r) (hc : CompliesWithRule col r)
    {S T : Finset (Fin n)} {i : Fin n} (hiS : i ∈ S)
    (hS : IsSubsetSumIdxSol (colOtherEntries col r.target) (col r.target) S)
    (hdecomp : colOtherEntries col r.target i = ∑ j ∈ T, colOtherEntries col r.target j)
    (hdisj : Disjoint S T) :
    let S' := (S.erase i) ∪ T
    S' ≠ S ∧
      S ∈ quboOptimalSubsets col r.target ∧
      S' ∈ quboOptimalSubsets col r.target ∧
      2 ≤ quboOptimaCount col r.target := by
  let xZ := colOtherEntries col r.target
  let S' := (S.erase i) ∪ T
  have hS_sum : ∑ j ∈ S, xZ j = col r.target := (isSubsetSumIdxSol_iff xZ (col r.target) S).mp hS
  have hSplit : ∑ j ∈ S.erase i, xZ j + xZ i = ∑ j ∈ S, xZ j :=
    Finset.sum_erase_add S xZ hiS
  have hdisj_erase : Disjoint (S.erase i) T := hdisj.mono_left (Finset.erase_subset i S)
  have hS'_sum : ∑ j ∈ S', xZ j = col r.target := by
    rw [Finset.sum_union hdisj_erase, ← hdecomp, hSplit, hS_sum]
  have hS' : IsSubsetSumIdxSol xZ (col r.target) S' :=
    (isSubsetSumIdxSol_iff xZ (col r.target) S').mpr hS'_sum
  have hne_sets : S' ≠ S := by
    intro heq
    have hi_not_T : i ∉ T := Finset.disjoint_left.mp hdisj hiS
    have hi_in_S' : i ∈ S' := heq.symm ▸ hiS
    rcases Finset.mem_union.mp hi_in_S' with hi_erase | hi_T
    · exact Finset.notMem_erase i S hi_erase
    · exact hi_not_T hi_T
  have hmemS : S ∈ quboOptimalSubsets col r.target :=
    (mem_quboOptimalSubsets_iff_isSubsetSumIdxSol hr hc S).mpr hS
  have hmemS' : S' ∈ quboOptimalSubsets col r.target :=
    (mem_quboOptimalSubsets_iff_isSubsetSumIdxSol hr hc S').mpr hS'
  have hsub : ({S', S} : Finset (Finset (Fin n))) ⊆ quboOptimalSubsets col r.target := by
    intro U hU
    simp only [Finset.mem_insert, Finset.mem_singleton] at hU
    rcases hU with rfl | rfl
    · exact hmemS'
    · exact hmemS
  have hcard2 : 2 ≤ quboOptimaCount col r.target := by
    rw [quboOptimaCount_def, ← Finset.card_pair hne_sets]
    exact Finset.card_le_card hsub
  exact ⟨hne_sets, hmemS, hmemS', hcard2⟩

/-- **Bounded-Degree Complete-Minor Logical-Qubit Capacity Bound** (Section 4): if a physical
quantum-annealer coupling graph `G` on `V` has maximum degree `Δ` and minor-embeds `n` logical
QUBO variables via pairwise-disjoint connected chains `C : Fin n → Finset V` with pairwise physical
couplers, then `n * (n - 1) ≤ Δ * Fintype.card V`. -/
theorem quboCompleteMinor_qubit_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ n : ℕ)
    (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (C : Fin n → Finset V) (hdisj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hadj : ∀ i j : Fin n, i ≠ j → ∃ u ∈ C i, ∃ v ∈ C j, G.Adj u v) :
    n * (n - 1) ≤ Δ * Fintype.card V :=
  card_completeMinor_le G Δ n hdeg C hdisj hadj

/-- **D-Wave Advantage Complete-Minor Logical-Qubit Bound** (Section 4): on a Pegasus-degree
(`Δ = 15`) coupler graph with `|V| = 5436` physical qubits (or Chimera `Δ = 6`, `|V| = 2000`
physical qubits), any complete-minor embedding of `n` logical QUBO variables satisfies
`n * (n - 1) ≤ 15 * 5436` (and for Chimera `Δ = 6, |V| = 2000`, `n ≤ 110`; for Pegasus
`Δ = 15, |V| = 5436`, `n ≤ 286`). -/
theorem dwaveAdvantage_minor_qubit_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ)
    (hcardV : Fintype.card V = 5436) (hdeg : ∀ v : V, G.degree v ≤ 15)
    (C : Fin n → Finset V) (hdisj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hadj : ∀ i j : Fin n, i ≠ j → ∃ u ∈ C i, ∃ v ∈ C j, G.Adj u v) :
    n * (n - 1) ≤ 81540 ∧ n ≤ 286 := by
  have hmul : n * (n - 1) ≤ 81540 := by
    simpa [hcardV] using quboCompleteMinor_qubit_bound G 15 n hdeg C hdisj hadj
  have hn : n ≤ 286 := by
    by_contra hlt
    push Not at hlt
    have h1 : 287 ≤ n := hlt
    have h2 : 286 ≤ n - 1 := by omega
    have hmul' : 287 * 286 ≤ n * (n - 1) := Nat.mul_le_mul h1 h2
    omega
  exact ⟨hmul, hn⟩

/-- **Multi-Optima Quantum-Annealing, Batch Hopfield Recovery & Cross-Column Audit Benchmark**: in
the 5-row financial column `col = ![120, 80, 150, 50, 200]` with intended proper sum rule
`rTrue = ⟨{0, 1}, 4⟩` (`120 + 80 = 200`, while `{2, 3}` independently sums `150 + 50 = 200`):
1. `IsProperSumRule rTrue`, `CompliesWithRule col rTrue`, and
   `CompliesWithSumStructure col {rTrue}`,
2. Both `{0, 1}` and `{2, 3}` are distinct QUBO global optima at row `4`, with exact optima count
   `quboOptimaCount col 4 = 2`, and their bipolar images `![1, 1, -1, -1]` and `![-1, -1, 1, 1]`
   are both global minima of `subsetSumHopfieldNet`,
3. Starting from the non-solution initial batch `[[![1, 1, 1, -1]]]` (sum `350 ≠ 200`),
   `hopfieldBatchSolve` descends to `some {0, 1}` and recovers an exact subset-sum solution, and
4. A second column `colErr = ![120, 80, 150, 50, 190]` with a `190 ≠ 200` reporting discrepancy
   violates `CompliesWithSumStructure` and yields an explicit discrepant-rule witness. -/
theorem quantumAnnealing_multiOptima_audit_benchmark :
    let col : Fin 5 → ℤ := ![120, 80, 150, 50, 200]
    let colErr : Fin 5 → ℤ := ![120, 80, 150, 50, 190]
    let rTrue : SumRule 5 := ⟨{0, 1}, 4⟩
    let rules : Finset (SumRule 5) := {rTrue}
    let xZ : Fin 4 → ℤ := colOtherEntries col 4
    let xR : Fin 4 → ℝ := fun j ↦ (xZ j : ℝ)
    let sInit : Fin 4 → ℝ := ![1, 1, 1, -1]
    IsProperSumRule rTrue ∧
      CompliesWithRule col rTrue ∧
      CompliesWithSumStructure col rules ∧
      quboOptimalSubsets col 4 = ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))) ∧
      quboOptimaCount col 4 = 2 ∧
      (subsetSumHopfieldNet xR 200).IsGlobalMin ![1, 1, -1, -1] ∧
      (subsetSumHopfieldNet xR 200).IsGlobalMin ![-1, -1, 1, 1] ∧
      hopfieldBatchSolve xZ (col 4) [[sInit]] = some {0, 1} ∧
      IsSubsetSumIdxSol xZ (col 4) {0, 1} ∧
      ¬ CompliesWithSumStructure colErr rules ∧
      (∃ r ∈ rules, CompliesWithRule col r ∧ ¬ CompliesWithRule colErr r) := by
  dsimp only
  let col : Fin 5 → ℤ := ![120, 80, 150, 50, 200]
  let colErr : Fin 5 → ℤ := ![120, 80, 150, 50, 190]
  let rTrue : SumRule 5 := ⟨{0, 1}, 4⟩
  let rules : Finset (SumRule 5) := {rTrue}
  let xZ : Fin 4 → ℤ := colOtherEntries col 4
  let xR : Fin 4 → ℝ := fun j ↦ (xZ j : ℝ)
  let net := subsetSumHopfieldNet xR 200
  let sInit : Fin 4 → ℝ := ![1, 1, 1, -1]
  let sOpt1 : Fin 4 → ℝ := ![1, 1, -1, -1]
  have hrTrue : IsProperSumRule rTrue := by rw [isProperSumRule_iff]; decide
  have hcTrue : CompliesWithRule col rTrue := by rw [compliesWithRule_iff]; decide
  have hcomp : CompliesWithSumStructure col rules := by
    rw [compliesWithSumStructure_iff]; intro r hr; rw [Finset.mem_singleton.mp hr]; exact hcTrue
  have hopt_set : quboOptimalSubsets col 4 = ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))) := by
    ext S; rw [show (4 : Fin 5) = rTrue.target from rfl,
      mem_quboOptimalSubsets_iff_isSubsetSumIdxSol hrTrue hcTrue S, isSubsetSumIdxSol_iff]
    simp only [colOtherEntries_apply]; revert S; decide
  have hcnt : quboOptimaCount col 4 = 2 := by rw [quboOptimaCount_def, hopt_set]; decide
  have hxR : xR = ![(120 : ℝ), 80, 150, 50] := by
    ext j; fin_cases j <;> rfl
  have hs1_spin : Optimization.Qubo.IsIsingSpinVec sOpt1 := fun j ↦ by fin_cases j <;> simp [sOpt1]
  have hs1 : IsBinarySubsetSumSol xR 200 (bipolarToBinary sOpt1) := by
    rw [hxR, isBinarySubsetSumSol_iff]
    refine ⟨(isBinaryVec_bipolarToBinary_iff _).mpr hs1_spin, ?_⟩
    simp only [sOpt1, dotProduct, Fin.sum_univ_four, bipolarToBinary_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num
  have hs2 : IsBinarySubsetSumSol xR 200 (bipolarToBinary ![-1, -1, 1, 1]) := by
    rw [hxR, isBinarySubsetSumSol_iff]
    refine ⟨(isBinaryVec_bipolarToBinary_iff _).mpr fun j ↦ by fin_cases j <;> simp, ?_⟩
    simp only [dotProduct, Fin.sum_univ_four, bipolarToBinary_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num
  have hW : net.IsWellFormed := isWellFormed_subsetSumHopfieldNet xR 200
  have hsInit : Optimization.Qubo.IsIsingSpinVec sInit := fun j ↦ by fin_cases j <;> simp [sInit]
  have hlf : ∀ j : Fin 4, net.localField sInit j = ![-10800, -8800, -11250, -8750] j := fun j ↦ by
    change (subsetSumHopfieldNet xR 200).localField sInit j = _
    rw [localField_subsetSumHopfieldNet, hxR]
    fin_cases j <;> simp only [sInit, dotProduct, Fin.sum_univ_four, bipolarToBinary_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
  have hupd2 : net.updateNeuron sInit 2 = sOpt1 := by
    ext j; rw [HopfieldNet.updateNeuron_apply_eq_ite, hlf 2]
    fin_cases j <;> simp [sInit, sOpt1, bipolarSign_apply]
  have hne2 : net.updateNeuron sInit 2 ≠ sInit := fun h ↦ by
    have h2 := congrFun (hupd2.symm.trans h) 2; norm_num [sOpt1, sInit] at h2
  have hdrop : ∀ j : Fin 4, net.neuronEnergyDrop sInit j = ![-21600, -17600, -22500, 0] j := by
    intro j; rw [net.neuronEnergyDrop_eq hW, hlf j]
    fin_cases j <;> simp [sInit, bipolarSign_apply] <;> norm_num
  have hstep1 : net.steepestStep sInit = sOpt1 := by
    obtain ⟨i, hstep, _, hmin⟩ := net.steepestStep_of_exists_ne ⟨2, hne2⟩
    have hi2 := hmin 2 hne2; rw [hdrop i, hdrop 2] at hi2
    have hieq : i = 2 := by fin_cases i <;> simp at hi2 ⊢ <;> linarith
    rw [hstep, hieq, hupd2]
  have hfix : net.steepestStep sOpt1 = sOpt1 := by
    refine net.steepestStep_of_forall_eq fun j ↦ (net.updateNeuron_eq_self_iff sOpt1 j).mpr ?_
    change bipolarSign ((subsetSumHopfieldNet xR 200).localField sOpt1 j) = sOpt1 j
    rw [localField_subsetSumHopfieldNet, hxR]
    fin_cases j <;> simp only [sOpt1, dotProduct, Fin.sum_univ_four, bipolarToBinary_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, bipolarSign_apply] <;> norm_num
  have hconv : net.steepestConvergeFrom sInit = sOpt1 := by
    rw [HopfieldNet.steepestConvergeFrom_def, show 2 ^ Fintype.card (Fin 4) = 15 + 1 by decide,
      Function.iterate_succ_apply, hstep1]
    exact Function.iterate_fixed hfix 15
  have hcol4 : (col 4 : ℝ) = 200 := by norm_num [col]
  have he_opt1 : net.energy sOpt1 = hollowSubsetSumGroundEnergy xR 200 :=
    (subsetSumHopfieldNet_energy_eq_ground_iff xR 200 hs1_spin).mpr hs1
  have hsupp : bipolarSupport sOpt1 = ({0, 1} : Finset (Fin 4)) := by
    ext j; fin_cases j <;> simp [sOpt1, mem_bipolarSupport_iff] <;> norm_num
  have hite : @ite (Option (Finset (Fin 4)))
      (net.energy (net.steepestConvergeFrom sInit) = hollowSubsetSumGroundEnergy xR 200)
      (Classical.propDecidable _) (some (bipolarSupport (net.steepestConvergeFrom sInit))) none =
    some {0, 1} := by
    rw [hconv, @ite_eq_left_of_eq_true _ _ (Classical.propDecidable _) _ _ (eq_true he_opt1), hsupp]
  have hbatch : hopfieldBatchSolve xZ (col 4) [[sInit]] = some {0, 1} := by
    dsimp only [net, xR] at hite
    simp only [hopfieldBatchSolve_def, List.findSome?_cons, hcol4, hite]
  have hidxSol : IsSubsetSumIdxSol xZ (col 4) {0, 1} :=
    (hopfieldBatchSolve_sound (fun b hb s hs ↦ by
      rw [List.mem_singleton.mp hb] at hs; rw [List.mem_singleton.mp hs]; exact hsInit) hbatch).1
  have hnotErr : ¬ CompliesWithSumStructure colErr rules :=
    (not_compliesWithSumStructure_iff _ _).mpr
      ⟨rTrue, by simp [rules], by rw [compliesWithRule_iff]; decide⟩
  exact ⟨hrTrue, hcTrue, hcomp, hopt_set, hcnt,
    (isGlobalMin_subsetSumHopfieldNet_iff ⟨_, hs1⟩ _).mpr hs1,
    (isGlobalMin_subsetSumHopfieldNet_iff ⟨_, hs1⟩ _).mpr hs2,
    hbatch, hidxSol, hnotErr,
    exists_discrepant_rule_of_complies_of_not_complies hcomp hnotErr⟩

end Papers.arxiv_2211_02653
