module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ugnė Čižikovienė and Viktor Skorniakov,
   "On the Optimal Pairwise Group Testing Algorithm", arXiv:2207.10331,
   https://arxiv.org/abs/2207.10331, DOI: https://doi.org/10.1214/24-BJPS603. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Probability.GroupTesting.Optimality
public import TauCeti.Probability.Independence.DisjointBlocks

import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Pairwise Testing Algorithm Cost Process, Recurrence, and Yao--Hwang Optimality

This module initializes the formalization of Ugnė Čižikovienė and Viktor Skorniakov,
*On the Optimal Pairwise Group Testing Algorithm* (`arXiv:2207.10331v1`), on canonical shared
carriers (`QueryComplexity.DTree`, `ProbabilityTheory.groupOracle`,
`ProbabilityTheory.IsNestedAlgorithm`, `ProbabilityTheory.IsPTA`, `TauCeti.Probability.blockSigma`,
`ProbabilityTheory.iIndepFun`, `ProbabilityTheory.HasLaw`):

1. Canonical descending-order Pairwise Testing Algorithm tree
   `Papers.arxiv_2207_10331.ptaPairTreeAt` and `Papers.arxiv_2207_10331.ptaPairTree` on
   `Finset.Icc 1 n`, matching the index order of the paper's recurrence while proving
   `ProbabilityTheory.IsPTA (Finset.Icc 1 n) (ptaPairTree n)` and
   `ProbabilityTheory.ResolvesOn (ptaPairTree n) (Finset.Icc 1 n)`.
2. Random test-count variables `Papers.arxiv_2207_10331.ptaNatCost` and
   `Papers.arxiv_2207_10331.ptaCost`, deterministic bounds (`0 ≤ ptaCost ≤ 2 * n`), unconditional
   `blockSigma`-measurability (without ambient `[Measurable (X i)]` hypotheses), exponential
   integrability, and exact deterministic and almost-everywhere recurrences (`ptaCost_two_*`,
   `ptaCost_three_*`, `ptaCost_succ_succ_*`).
3. Measure-theoretic BTA optimality on `[(2 - √2) / 2, (3 - √5) / 2]`, strict uniqueness on
   `((2 - √2) / 2, (3 - √5) / 2)`, complete endpoint characterizations, and the formal disproof
   `Papers.arxiv_2207_10331.theorem1_closed_interval_uniqueness_false` showing uniqueness fails
   at both closed endpoints.

## Main declarations

- `Papers.arxiv_2207_10331.ptaPairTreeAt`, `Papers.arxiv_2207_10331.ptaPairTree`,
  `Papers.arxiv_2207_10331.ptaPairTree_isPTA`,
  `Papers.arxiv_2207_10331.ptaPairTree_isNestedAlgorithm`,
  `Papers.arxiv_2207_10331.ptaPairTree_resolvesOn`
- `Papers.arxiv_2207_10331.ptaNatCost`, `Papers.arxiv_2207_10331.ptaCost`,
  `Papers.arxiv_2207_10331.ptaNatCost_le_two_mul`,
  `Papers.arxiv_2207_10331.measurable_ptaNatCost_blockSigma`,
  `Papers.arxiv_2207_10331.aemeasurable_ptaNatCost`,
  `Papers.arxiv_2207_10331.aemeasurable_ptaCost`,
  `Papers.arxiv_2207_10331.integrable_ptaCost`,
  `Papers.arxiv_2207_10331.memLp_two_ptaCost`,
  `Papers.arxiv_2207_10331.integrable_exp_mul_ptaCost`
- `Papers.arxiv_2207_10331.ptaCost_two_of_mem_zero_one`,
  `Papers.arxiv_2207_10331.ptaCost_three_of_mem_zero_one`,
  `Papers.arxiv_2207_10331.ptaCost_succ_succ_of_mem_zero_one`,
  `Papers.arxiv_2207_10331.ptaCost_two_ae`, `Papers.arxiv_2207_10331.ptaCost_three_ae`,
  `Papers.arxiv_2207_10331.ptaCost_succ_succ_ae`
- `Papers.arxiv_2207_10331.integral_ptaCost_eq_ptaExpectedCost`,
  `Papers.arxiv_2207_10331.integral_ptaCost_le_of_isNestedAlgorithm`,
  `Papers.arxiv_2207_10331.isPTA_of_integral_cost_eq_ptaCost`,
  `Papers.arxiv_2207_10331.ptaPairTree_optimal_iff_mem_Icc`,
  `Papers.arxiv_2207_10331.ptaPairTree_unique_optimal_iff_mem_Ioo`,
  `Papers.arxiv_2207_10331.tripleIcc123`,
  `Papers.arxiv_2207_10331.theorem1_closed_interval_uniqueness_false`,
  `Papers.arxiv_2207_10331.iIndepFun_Icc_of_Ici`

## Source correspondence (`main.tex`)

- Section 2 (`\label{s:res_and_apps}`, lines 193--198):
  `Papers.arxiv_2207_10331.ptaPairTreeAt`, `Papers.arxiv_2207_10331.ptaPairTree`,
  `Papers.arxiv_2207_10331.ptaPairTree_isPTA`,
  `Papers.arxiv_2207_10331.ptaPairTree_isNestedAlgorithm`,
  `Papers.arxiv_2207_10331.ptaPairTree_resolvesOn`.
- Theorem 1 (lines 200--202): `Papers.arxiv_2207_10331.ptaPairTree_optimal_iff_mem_Icc`,
  `Papers.arxiv_2207_10331.ptaPairTree_unique_optimal_iff_mem_Ioo`,
  `Papers.arxiv_2207_10331.theorem1_closed_interval_uniqueness_false`.
- Equation `\eqref{e:Tn_reccurence}` and Proposition `\ref{p:Tn_explicated}` base cases
  (lines 204, 221, 288--295, 454): `Papers.arxiv_2207_10331.ptaNatCost`,
  `Papers.arxiv_2207_10331.ptaCost`,
  `Papers.arxiv_2207_10331.ptaCost_two_of_mem_zero_one`,
  `Papers.arxiv_2207_10331.ptaCost_three_of_mem_zero_one`,
  `Papers.arxiv_2207_10331.ptaCost_succ_succ_of_mem_zero_one`,
  `Papers.arxiv_2207_10331.ptaCost_two_ae`, `Papers.arxiv_2207_10331.ptaCost_three_ae`,
  `Papers.arxiv_2207_10331.ptaCost_succ_succ_ae`.

## Formalization Notes

- **Erratum 1 (Theorem 1, `main.tex:200--202`)**: The source claims PTA is the *unique* optimal
  nested algorithm for all `n` iff `(2 - √2) / 2 ≤ p ≤ (3 - √5) / 2`. This fails at both closed
  endpoints (`tripleIcc123` ties PTA on `{1, 2, 3}` at `p = (2 - √2) / 2` and
  `indivTree (Finset.Icc 1 2)` ties PTA on `{1, 2}` at `p = (3 - √5) / 2`). Optimal cost holds
  on the closed interval `Icc` (`ptaPairTree_optimal_iff_mem_Icc`) and unique optimality holds on
  the open interval `Ioo` (`ptaPairTree_unique_optimal_iff_mem_Ioo`);
  `theorem1_closed_interval_uniqueness_false` formally refutes closed-interval uniqueness.
-/

@[expose] public section

namespace Papers.arxiv_2207_10331

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory unitInterval

/-! ### Canonical Descending Pairwise Testing Decision Tree on `{1, ..., n}` -/

section CanonicalTree

/-- Descending Pairwise Testing Algorithm decision tree starting with confirmed defectives `D`
and untested binomial set `Finset.Icc 1 n`, testing `{n + 1, n + 2}` and breaking ties on `n + 2`
first so that the test count satisfies the descending paper recurrence. -/
def ptaPairTreeAt (D : Finset ℕ) : ℕ → QueryComplexity.DTree (Finset ℕ) Bool (Finset ℕ)
  | 0 => .leaf D
  | 1 => .node {1} fun ans ↦ if ans then .leaf (D ∪ {1}) else .leaf D
  | n + 2 =>
      .node {n + 1, n + 2} fun ans ↦
        if ans then
          .node {n + 2} fun ansTop ↦
            if ansTop then ptaPairTreeAt (insert (n + 2) D) (n + 1)
            else ptaPairTreeAt (insert (n + 1) D) n
        else ptaPairTreeAt D n

/-- Canonical descending Pairwise Testing Algorithm decision tree on `Finset.Icc 1 n`. -/
def ptaPairTree (n : ℕ) : QueryComplexity.DTree (Finset ℕ) Bool (Finset ℕ) :=
  ptaPairTreeAt ∅ n

lemma ptaPairTree_def (n : ℕ) : ptaPairTree n = ptaPairTreeAt ∅ n := rfl

@[simp, grind =] lemma ptaPairTreeAt_zero (D : Finset ℕ) :
    ptaPairTreeAt D 0 = .leaf D := rfl

@[simp, grind =] lemma ptaPairTreeAt_one (D : Finset ℕ) :
    ptaPairTreeAt D 1 = .node {1} fun ans ↦ if ans then .leaf (D ∪ {1}) else .leaf D := rfl

@[simp, grind =] lemma ptaPairTreeAt_succ_succ (D : Finset ℕ) (n : ℕ) :
    ptaPairTreeAt D (n + 2) =
      .node {n + 1, n + 2} fun ans ↦
        if ans then
          .node {n + 2} fun ansTop ↦
            if ansTop then ptaPairTreeAt (insert (n + 2) D) (n + 1)
            else ptaPairTreeAt (insert (n + 1) D) n
        else ptaPairTreeAt D n := rfl

private lemma Icc_one_sdiff_pair (n : ℕ) :
    Finset.Icc 1 (n + 2) \ {n + 1, n + 2} = Finset.Icc 1 n := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  omega

private lemma Icc_one_union_next (n : ℕ) :
    Finset.Icc 1 n ∪ {n + 1} = Finset.Icc 1 (n + 1) := by
  ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega

/-- Whenever `D` is disjoint from `Finset.Icc 1 n`, `ptaPairTreeAt D n` satisfies the Yao--Hwang
PTA state specification `IsPTAAt D (Finset.Icc 1 n)`. -/
theorem ptaPairTreeAt_isPTAAt :
    ∀ (n : ℕ) (D : Finset ℕ), Disjoint D (Finset.Icc 1 n) →
      IsPTAAt D (Finset.Icc 1 n) (ptaPairTreeAt D n)
  | 0, D, _ => by rw [show Finset.Icc 1 0 = ∅ from by decide, ptaPairTreeAt_zero]; exact .leaf D
  | 1, D, hD => by
      rw [show Finset.Icc 1 1 = ({1} : Finset ℕ) from by decide, ptaPairTreeAt_one]
      exact .singleton (by simpa using hD) (Finset.card_singleton 1)
  | n + 2, D, hD => by
      have ih_n := ptaPairTreeAt_isPTAAt n D
        (hD.mono_right (Finset.Icc_subset_Icc_right (by omega)))
      have hD_top : Disjoint (insert (n + 2) D) (Finset.Icc 1 (n + 1)) := by
        rw [Finset.disjoint_insert_left]
        refine ⟨fun hmem ↦ ?_, hD.mono_right (Finset.Icc_subset_Icc_right (by omega))⟩
        rw [Finset.mem_Icc] at hmem; omega
      have hD_bot : Disjoint (insert (n + 1) D) (Finset.Icc 1 n) := by
        rw [Finset.disjoint_insert_left]
        refine ⟨fun hmem ↦ ?_, hD.mono_right (Finset.Icc_subset_Icc_right (by omega))⟩
        rw [Finset.mem_Icc] at hmem; omega
      have ih_tt := ptaPairTreeAt_isPTAAt (n + 1) (insert (n + 2) D) hD_top
      have ih_tf := ptaPairTreeAt_isPTAAt n (insert (n + 1) D) hD_bot
      rw [ptaPairTreeAt_succ_succ]
      refine .pair hD (n + 1) (n + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega) _ ?_ (n + 2) (n + 1) _
        (Finset.pair_comm (n + 2) (n + 1)) (by omega) rfl ?_ ?_
      · rw [Icc_one_sdiff_pair]; exact ih_n
      · rw [Finset.union_singleton, Icc_one_sdiff_pair, Icc_one_union_next]; exact ih_tt
      · rw [Finset.union_singleton, Icc_one_sdiff_pair]; exact ih_tf
termination_by n => n

/-- The canonical descending PTA tree `ptaPairTree n` satisfies `IsPTA (Finset.Icc 1 n)`. -/
theorem ptaPairTree_isPTA (n : ℕ) : IsPTA (Finset.Icc 1 n) (ptaPairTree n) :=
  ptaPairTreeAt_isPTAAt n ∅ (Finset.disjoint_empty_left _)

/-- The canonical descending PTA tree `ptaPairTree n` is a nested group testing algorithm on
`Finset.Icc 1 n`. -/
theorem ptaPairTree_isNestedAlgorithm (n : ℕ) :
    IsNestedAlgorithm (Finset.Icc 1 n) (ptaPairTree n) :=
  (ptaPairTree_isPTA n).isNestedAlgorithm

/-- The canonical descending PTA tree `ptaPairTree n` resolves `Finset.Icc 1 n`. -/
theorem ptaPairTree_resolvesOn (n : ℕ) : ResolvesOn (ptaPairTree n) (Finset.Icc 1 n) :=
  (ptaPairTree_isPTA n).resolvesOn

/-- The query cost of `ptaPairTreeAt D n` does not depend on the confirmed-defective accumulator
`D`. -/
lemma ptaPairTreeAt_cost_eq (D : Finset ℕ) (n : ℕ) (y : Finset ℕ → Bool) :
    (ptaPairTreeAt D n).cost y = (ptaPairTree n).cost y := by
  induction n using Nat.strongRecOn generalizing D with
  | ind k ih =>
      rcases k with _ | _ | m
      · simp [ptaPairTree_def]
      · simp only [ptaPairTree_def]
        cases hy1 : y {1} <;> simp [ptaPairTreeAt_one, hy1]
      · rw [ptaPairTree_def]
        simp_rw [ptaPairTreeAt_succ_succ, QueryComplexity.DTree.cost_node]
        cases hy12 : y {m + 1, m + 2}
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ih m (by omega) D, ih m (by omega) ∅]
        · simp only [↓reduceIte, QueryComplexity.DTree.cost_node]
          cases hy2 : y {m + 2}
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [ih m (by omega) (insert (m + 1) D), ih m (by omega) (insert (m + 1) ∅)]
          · simp only [↓reduceIte]
            rw [ih (m + 1) (by omega) (insert (m + 2) D),
              ih (m + 1) (by omega) (insert (m + 2) ∅)]

end CanonicalTree

/-! ### Cost Process `T_n`, Deterministic Recurrence, and Measurability -/

section CostProcess

variable {Ω : Type*}

/-- Natural-number-valued test count `T_n` performed by the descending Pairwise Testing Algorithm
on items `{1, ..., n}` with status indicators `X : ℕ → Ω → ℝ`. -/
noncomputable def ptaNatCost (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℕ :=
  (ptaPairTree n).cost (groupOracle fun i ↦ decide (X i ω = 1))

/-- Real-valued test count `T_n` performed by the descending Pairwise Testing Algorithm on items
`{1, ..., n}` with status indicators `X : ℕ → Ω → ℝ`. -/
noncomputable def ptaCost (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (ptaNatCost X n ω : ℝ)

lemma ptaNatCost_def (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ptaNatCost X n ω = (ptaPairTree n).cost (groupOracle fun i ↦ decide (X i ω = 1)) := rfl

lemma ptaCost_def (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ptaCost X n ω = (ptaNatCost X n ω : ℝ) := rfl

@[simp, grind =] lemma ptaNatCost_zero (X : ℕ → Ω → ℝ) (ω : Ω) : ptaNatCost X 0 ω = 0 := by
  simp [ptaNatCost_def, ptaPairTree_def]

@[simp, grind =] lemma ptaNatCost_one (X : ℕ → Ω → ℝ) (ω : Ω) : ptaNatCost X 1 ω = 1 := by
  simp only [ptaNatCost_def, ptaPairTree_def, ptaPairTreeAt_one, QueryComplexity.DTree.cost_node]
  cases groupOracle (fun i ↦ decide (X i ω = 1)) {1} <;> simp

@[simp, grind =] lemma ptaCost_zero (X : ℕ → Ω → ℝ) (ω : Ω) : ptaCost X 0 ω = 0 := by
  simp [ptaCost_def]

@[simp, grind =] lemma ptaCost_one (X : ℕ → Ω → ℝ) (ω : Ω) : ptaCost X 1 ω = 1 := by
  simp [ptaCost_def]

/-- Structural conditional recurrence for `ptaNatCost X (n + 2) ω` holding for all `X` and `ω`. -/
lemma ptaNatCost_succ_succ_ite (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ptaNatCost X (n + 2) ω =
      if decide (X (n + 2) ω = 1) then 2 + ptaNatCost X (n + 1) ω
      else if decide (X (n + 1) ω = 1) then 2 + ptaNatCost X n ω
      else 1 + ptaNatCost X n ω := by
  rw [ptaNatCost_def, ptaPairTree_def, ptaPairTreeAt_succ_succ, QueryComplexity.DTree.cost_node]
  have hor12 :
      groupOracle (fun i ↦ decide (X i ω = 1)) {n + 1, n + 2} =
        (decide (X (n + 1) ω = 1) || decide (X (n + 2) ω = 1)) := by
    rw [show ({n + 1, n + 2} : Finset ℕ) = {n + 1} ∪ {n + 2} from by ext; simp,
      groupOracle_union, groupOracle_singleton, groupOracle_singleton]
  rw [hor12]
  by_cases h2 : decide (X (n + 2) ω = 1) = true
  · simp only [h2, Bool.or_true, ↓reduceIte, QueryComplexity.DTree.cost_node,
      groupOracle_singleton, ptaPairTreeAt_cost_eq, ← ptaNatCost_def]
    ring
  · have h2f : decide (X (n + 2) ω = 1) = false := Bool.eq_false_iff.mpr h2
    by_cases h1 : decide (X (n + 1) ω = 1) = true
    · simp only [h1, h2f, Bool.true_or, ↓reduceIte, QueryComplexity.DTree.cost_node,
        groupOracle_singleton, Bool.false_eq_true, ptaPairTreeAt_cost_eq, ← ptaNatCost_def]
      ring
    · have h1f : decide (X (n + 1) ω = 1) = false := Bool.eq_false_iff.mpr h1
      simp only [h1f, h2f, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        ptaPairTreeAt_cost_eq, ← ptaNatCost_def]

/-- Global deterministic linear upper bound: PTA performs at most `2 * n` tests on `n` items. -/
theorem ptaNatCost_le_two_mul (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ptaNatCost X n ω ≤ 2 * n := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
      rcases k with _ | _ | m
      · simp
      · simp
      · rw [ptaNatCost_succ_succ_ite]
        have hm := ih m (by omega)
        have hm1 := ih (m + 1) (by omega)
        split_ifs <;> omega

/-- Global deterministic nonnegativity `0 ≤ ptaCost X n ω`. -/
lemma ptaCost_nonneg (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : 0 ≤ ptaCost X n ω :=
  Nat.cast_nonneg _

/-- Global deterministic linear upper bound `ptaCost X n ω ≤ 2 * n`. -/
theorem ptaCost_le_two_mul (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ptaCost X n ω ≤ 2 * (n : ℝ) := by
  have hle : (ptaNatCost X n ω : ℝ) ≤ ((2 * n : ℕ) : ℝ) :=
    Nat.cast_le.mpr (ptaNatCost_le_two_mul X n ω)
  simpa [ptaCost_def] using hle

/-- Agreement with restricted-domain `groupOracle` on `Finset.Icc 1 n`. -/
lemma ptaNatCost_eq_cost_restrict (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ptaNatCost X n ω =
      (ptaPairTree n).cost (groupOracle fun i ↦
        if i ∈ Finset.Icc 1 n then decide (X i ω = 1) else false) := by
  rw [ptaNatCost_def]
  exact (ptaPairTree_resolvesOn n).queriesSubset.cost_eq_of_eqOn fun x hx ↦ by simp [hx]

/-- Two status families agreeing on `{1, ..., n}` produce the same `ptaNatCost X n ω`. -/
lemma ptaNatCost_eq_of_eqOn (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (h : ∀ i ∈ Finset.Icc 1 n, X i ω = Y i ω) :
    ptaNatCost X n ω = ptaNatCost Y n ω := by
  rw [ptaNatCost_eq_cost_restrict, ptaNatCost_eq_cost_restrict]
  congr 1; apply congrArg groupOracle; funext i
  by_cases hi : i ∈ Finset.Icc 1 n
  · simp [hi, h i hi]
  · simp [hi]

/-- Explicit two-step recurrence for `ptaCost X (n + 2) ω` whenever `X (n + 1) ω` and
`X (n + 2) ω` lie in `{0, 1}`. -/
theorem ptaCost_succ_succ_of_mem_zero_one (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (h1 : X (n + 1) ω = 0 ∨ X (n + 1) ω = 1) (h2 : X (n + 2) ω = 0 ∨ X (n + 2) ω = 1) :
    ptaCost X (n + 2) ω =
      (1 - X (n + 2) ω) * (1 + X (n + 1) ω) + 2 * X (n + 2) ω +
        ptaCost X (n + 1) ω * X (n + 2) ω + ptaCost X n ω * (1 - X (n + 2) ω) := by
  rw [ptaCost_def, ptaNatCost_succ_succ_ite]
  rcases h2 with h20 | h21 <;> rcases h1 with h10 | h11
  · simp [h10, h20, ptaCost_def]
  · simp [h11, h20, ptaCost_def]; ring
  · simp [h10, h21, ptaCost_def]
  · simp [h11, h21, ptaCost_def]

/-- Explicit two-item cost formula `ptaCost X 2 ω = 3 * X 2 ω + (1 - X 2 ω) * (1 + X 1 ω)`
whenever `X 1 ω, X 2 ω ∈ {0, 1}`. -/
theorem ptaCost_two_of_mem_zero_one (X : ℕ → Ω → ℝ) (ω : Ω)
    (h1 : X 1 ω = 0 ∨ X 1 ω = 1) (h2 : X 2 ω = 0 ∨ X 2 ω = 1) :
    ptaCost X 2 ω = 3 * X 2 ω + (1 - X 2 ω) * (1 + X 1 ω) := by
  rw [ptaCost_succ_succ_of_mem_zero_one X 0 ω h1 h2, ptaCost_zero, ptaCost_one]; ring

/-- Explicit three-item cost formula
`ptaCost X 3 ω = 2 + (1 - X 3 ω) * X 2 ω + X 3 ω * ptaCost X 2 ω` for binary indicators. -/
theorem ptaCost_three_of_mem_zero_one (X : ℕ → Ω → ℝ) (ω : Ω)
    (h2 : X 2 ω = 0 ∨ X 2 ω = 1) (h3 : X 3 ω = 0 ∨ X 3 ω = 1) :
    ptaCost X 3 ω = 2 + (1 - X 3 ω) * X 2 ω + X 3 ω * ptaCost X 2 ω := by
  rw [ptaCost_succ_succ_of_mem_zero_one X 1 ω h2 h3, ptaCost_one]
  rcases h3 with h30 | h31
  · simp [h30]; ring
  · simp [h31]

private lemma measurable_decide_eq_one_blockSigma {X : ℕ → Ω → ℝ} {S : Set ℕ} {i : ℕ}
    (hi : i ∈ S) :
    Measurable[blockSigma X S] (fun ω ↦ decide (X i ω = 1)) := by
  classical
  have hdec : Measurable (fun x : ℝ ↦ decide (x = 1)) := fun s _ ↦ by
    have hpre : (fun x : ℝ ↦ decide (x = 1)) ⁻¹' s =
        (if true ∈ s then {1} else ∅) ∪ (if false ∈ s then ({1}ᶜ : Set ℝ) else ∅) := by
      ext x; by_cases hx : x = 1 <;> simp [hx]
    rw [hpre]
    exact MeasurableSet.union
      (by split_ifs <;> [exact measurableSet_singleton 1; exact MeasurableSet.empty])
      (by split_ifs <;> [exact (measurableSet_singleton 1).compl; exact MeasurableSet.empty])
  exact hdec.comp (measurable_blockSigma_of_mem hi)

/-- Unconditional block-measurability: `ptaNatCost X n` is measurable with respect to
`TauCeti.Probability.blockSigma X ↑(Finset.Icc 1 n)`, requiring no ambient `[Measurable (X i)]`. -/
theorem measurable_ptaNatCost_blockSigma (X : ℕ → Ω → ℝ) (n : ℕ) :
    Measurable[blockSigma X ↑(Finset.Icc 1 n)] (ptaNatCost X n) := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
      rcases k with _ | _ | m
      · rw [show ptaNatCost X 0 = fun _ ↦ 0 from funext (ptaNatCost_zero X)]
        exact measurable_const
      · rw [show ptaNatCost X 1 = fun _ ↦ 1 from funext (ptaNatCost_one X)]
        exact measurable_const
      · have hsub0 : (↑(Finset.Icc 1 m) : Set ℕ) ⊆ ↑(Finset.Icc 1 (m + 2)) :=
          Finset.coe_subset.mpr (Finset.Icc_subset_Icc_right (by omega))
        have hsub1 : (↑(Finset.Icc 1 (m + 1)) : Set ℕ) ⊆ ↑(Finset.Icc 1 (m + 2)) :=
          Finset.coe_subset.mpr (Finset.Icc_subset_Icc_right (by omega))
        have hm0 : Measurable[blockSigma X ↑(Finset.Icc 1 (m + 2))] (ptaNatCost X m) :=
          (ih m (by omega)).mono (blockSigma_mono hsub0) le_rfl
        have hm1 : Measurable[blockSigma X ↑(Finset.Icc 1 (m + 2))] (ptaNatCost X (m + 1)) :=
          (ih (m + 1) (by omega)).mono (blockSigma_mono hsub1) le_rfl
        have hd1 : Measurable[blockSigma X ↑(Finset.Icc 1 (m + 2))]
            (fun ω ↦ decide (X (m + 1) ω = 1)) :=
          measurable_decide_eq_one_blockSigma
            (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        have hd2 : Measurable[blockSigma X ↑(Finset.Icc 1 (m + 2))]
            (fun ω ↦ decide (X (m + 2) ω = 1)) :=
          measurable_decide_eq_one_blockSigma
            (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        rw [show ptaNatCost X (m + 2) =
            fun ω ↦ if decide (X (m + 2) ω = 1) then 2 + ptaNatCost X (m + 1) ω
              else if decide (X (m + 1) ω = 1) then 2 + ptaNatCost X m ω
              else 1 + ptaNatCost X m ω from funext (ptaNatCost_succ_succ_ite X m)]
        exact (measurable_const.add hm1).ite (hd2 (measurableSet_singleton true))
          ((measurable_const.add hm0).ite (hd1 (measurableSet_singleton true))
            (measurable_const.add hm0))

/-- Unconditional block-measurability of real-valued `ptaCost X n`. -/
theorem measurable_ptaCost_blockSigma (X : ℕ → Ω → ℝ) (n : ℕ) :
    Measurable[blockSigma X ↑(Finset.Icc 1 n)] (ptaCost X n) :=
  (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
    (measurable_ptaNatCost_blockSigma X n)

/-- If every `X i` (`i ∈ Finset.Icc 1 n`) is measurable, then `ptaNatCost X n` is measurable. -/
theorem measurable_ptaNatCost [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {n : ℕ}
    (hX : ∀ i ∈ Finset.Icc 1 n, Measurable (X i)) :
    Measurable (ptaNatCost X n) :=
  (measurable_ptaNatCost_blockSigma X n).mono
    (blockSigma_le ↑(Finset.Icc 1 n) fun i hi ↦ hX i (Finset.mem_coe.mp hi)) le_rfl

/-- If every `X i` (`i ∈ Finset.Icc 1 n`) is measurable, then `ptaCost X n` is measurable. -/
theorem measurable_ptaCost [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {n : ℕ}
    (hX : ∀ i ∈ Finset.Icc 1 n, Measurable (X i)) :
    Measurable (ptaCost X n) :=
  (measurable_ptaCost_blockSigma X n).mono
    (blockSigma_le ↑(Finset.Icc 1 n) fun i hi ↦ hX i (Finset.mem_coe.mp hi)) le_rfl

section BernoulliProcess

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- Any random variable with law `Ber((1 : ℝ), 0, q)` takes values in `{0, 1}` almost surely. -/
lemma ae_zero_or_one_of_hasLaw_bernoulli {Z : Ω → ℝ} {q : unitInterval}
    (hZ : HasLaw Z Ber((1 : ℝ), 0, q) P) :
    ∀ᵐ ω ∂P, Z ω = 0 ∨ Z ω = 1 := by
  let Y : Ω → ℝ := hZ.aemeasurable.mk Z
  have hZY : Z =ᵐ[P] Y := hZ.aemeasurable.ae_eq_mk
  have hY_meas : Measurable Y := hZ.aemeasurable.measurable_mk
  have hS : MeasurableSet (({0, 1} : Set ℝ)ᶜ) :=
    ((measurableSet_singleton (0 : ℝ)).union (measurableSet_singleton (1 : ℝ))).compl
  have hY_null : P {ω | ¬ (Y ω = 0 ∨ Y ω = 1)} = 0 := by
    rw [show {ω | ¬ (Y ω = 0 ∨ Y ω = 1)} = Y ⁻¹' ({0, 1} : Set ℝ)ᶜ by ext; simp [not_or],
      ← Measure.map_apply hY_meas hS, ← Measure.map_congr hZY, hZ.map_eq,
      bernoulliMeasure_apply q hS]
    simp
  filter_upwards [hZY, ae_iff.mpr hY_null] with ω hω hYω
  simpa [hω] using hYω

lemma aemeasurable_ptaNatCost {X : ℕ → Ω → ℝ} {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hX_law : ∀ i ∈ Finset.Icc 1 n, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P) :
    AEMeasurable (ptaNatCost X n) P := by
  classical
  let Y : ℕ → Ω → ℝ := fun i ↦
    if hi : i ∈ Finset.Icc 1 n then (hX_law i hi).aemeasurable.mk (X i) else fun _ ↦ 0
  have hY_meas : ∀ i ∈ Finset.Icc 1 n, Measurable (Y i) := fun i hi ↦ by
    dsimp only [Y]; simp only [hi, ↓reduceDIte]; exact (hX_law i hi).aemeasurable.measurable_mk
  have hXY : ∀ᵐ ω ∂P, ∀ i ∈ Finset.Icc 1 n, X i ω = Y i ω := by
    rw [Finset.eventually_all]
    intro i hi
    filter_upwards [(hX_law i hi).aemeasurable.ae_eq_mk] with ω hω
    dsimp only [Y]; simp only [hi, ↓reduceDIte, hω]
  refine ⟨ptaNatCost Y n, measurable_ptaNatCost hY_meas, ?_⟩
  filter_upwards [hXY] with ω hω
  exact ptaNatCost_eq_of_eqOn X Y n ω hω

lemma aemeasurable_ptaCost {X : ℕ → Ω → ℝ} {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hX_law : ∀ i ∈ Finset.Icc 1 n, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P) :
    AEMeasurable (ptaCost X n) P :=
  (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp_aemeasurable
    (aemeasurable_ptaNatCost hp0 hp1 hX_law)

lemma integrable_ptaCost [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {n : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hX_law : ∀ i ∈ Finset.Icc 1 n, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P) :
    Integrable (ptaCost X n) P :=
  Integrable.of_bound (aemeasurable_ptaCost hp0 hp1 hX_law).aestronglyMeasurable (2 * (n : ℝ))
    (ae_of_all P fun ω ↦ by
      rw [Real.norm_of_nonneg (ptaCost_nonneg X n ω)]
      exact ptaCost_le_two_mul X n ω)

lemma memLp_two_ptaCost [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {n : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hX_law : ∀ i ∈ Finset.Icc 1 n, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P) :
    MemLp (ptaCost X n) 2 P :=
  MemLp.of_bound (aemeasurable_ptaCost hp0 hp1 hX_law).aestronglyMeasurable (2 * (n : ℝ))
    (ae_of_all P fun ω ↦ by
      rw [Real.norm_of_nonneg (ptaCost_nonneg X n ω)]
      exact ptaCost_le_two_mul X n ω)

/-- Global exponential integrability of `t * ptaCost X n` for every `t : ℝ`, following from the
uniform bound `0 ≤ ptaCost X n ≤ 2 * n`. -/
theorem integrable_exp_mul_ptaCost [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {n : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hX_law : ∀ i ∈ Finset.Icc 1 n, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * ptaCost X n ω)) P :=
  Integrable.of_bound
    (Real.measurable_exp.comp_aemeasurable
      ((aemeasurable_ptaCost hp0 hp1 hX_law).const_mul t)).aestronglyMeasurable
    (Real.exp (2 * |t| * (n : ℝ)))
    (ae_of_all P fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      calc t * ptaCost X n ω ≤ |t| * ptaCost X n ω :=
            mul_le_mul_of_nonneg_right (le_abs_self t) (ptaCost_nonneg X n ω)
        _ ≤ |t| * (2 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (ptaCost_le_two_mul X n ω) (abs_nonneg t)
        _ = 2 * |t| * (n : ℝ) := by ring)

/-- Almost-everywhere `T_2` identity under Bernoulli item laws. -/
lemma ptaCost_two_ae {X : ℕ → Ω → ℝ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hX1 : HasLaw (X 1) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P)
    (hX2 : HasLaw (X 2) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P) :
    ∀ᵐ ω ∂P, ptaCost X 2 ω = 3 * X 2 ω + (1 - X 2 ω) * (1 + X 1 ω) := by
  filter_upwards [ae_zero_or_one_of_hasLaw_bernoulli hX1,
    ae_zero_or_one_of_hasLaw_bernoulli hX2] with ω h1 h2
  exact ptaCost_two_of_mem_zero_one X ω h1 h2

/-- Almost-everywhere `T_3` identity under Bernoulli item laws. -/
lemma ptaCost_three_ae {X : ℕ → Ω → ℝ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hX2 : HasLaw (X 2) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P)
    (hX3 : HasLaw (X 3) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P) :
    ∀ᵐ ω ∂P, ptaCost X 3 ω = 2 + (1 - X 3 ω) * X 2 ω + X 3 ω * ptaCost X 2 ω := by
  filter_upwards [ae_zero_or_one_of_hasLaw_bernoulli hX2,
    ae_zero_or_one_of_hasLaw_bernoulli hX3] with ω h2 h3
  exact ptaCost_three_of_mem_zero_one X ω h2 h3

/-- Almost-everywhere two-step recurrence for `ptaCost X (n + 2)` under Bernoulli item laws. -/
theorem ptaCost_succ_succ_ae {X : ℕ → Ω → ℝ} {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hX1 : HasLaw (X (n + 1)) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P)
    (hX2 : HasLaw (X (n + 2)) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P) :
    ∀ᵐ ω ∂P, ptaCost X (n + 2) ω =
      (1 - X (n + 2) ω) * (1 + X (n + 1) ω) + 2 * X (n + 2) ω +
        ptaCost X (n + 1) ω * X (n + 2) ω + ptaCost X n ω * (1 - X (n + 2) ω) := by
  filter_upwards [ae_zero_or_one_of_hasLaw_bernoulli hX1,
    ae_zero_or_one_of_hasLaw_bernoulli hX2] with ω h1 h2
  exact ptaCost_succ_succ_of_mem_zero_one X n ω h1 h2

end BernoulliProcess

end CostProcess

/-! ### BTA Expected Cost, Yao--Hwang Optimality & Uniqueness, and Erratum 1 Disproof -/

section YaoHwangTheorem1

/-- Measure-theoretic BTA expected cost of `ptaPairTree n` equals `ptaExpectedCost p n`. -/
theorem integral_ptaCost_eq_ptaExpectedCost {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {X : ℕ → Ω → ℝ}
    (hX_indep : iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ X i.1) P)
    (hX_law : ∀ i ∈ Finset.Icc 1 n, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P) :
    ∫ ω, ptaCost X n ω ∂P = ptaExpectedCost p n := by
  have hint_eq :
      ∫ ω, ptaCost X n ω ∂P =
        ∫ ω, ((ptaPairTree n).cost (groupOracle fun x ↦
          if hx : x ∈ Finset.Icc 1 n then decide (X x ω = 1) else false) : ℝ) ∂P := by
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    rw [ptaCost_def, ptaNatCost_eq_cost_restrict]; rfl
  rw [hint_eq, integral_cost_of_isPTA hp0 hp1 hX_indep (fun i ↦ hX_law i.1 i.2)
    (ptaPairTree_isPTA n), Nat.card_Icc]
  simp

/-- Measure-theoretic BTA optimality on `[(2 - √2)/2, (3 - √5)/2]`: for every nested algorithm
`T` on `Finset.Icc 1 n`, the expected cost of `ptaPairTree n` is at most that of `T`. -/
theorem integral_ptaCost_le_of_isNestedAlgorithm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {X : ℕ → Ω → ℝ}
    (hX_indep : iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ X i.1) P)
    (hX_law : ∀ i ∈ Finset.Icc 1 n, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P)
    {T : QueryComplexity.DTree (Finset ℕ) Bool (Finset ℕ)}
    (hT : IsNestedAlgorithm (Finset.Icc 1 n) T)
    (hpL : (2 - Real.sqrt 2) / 2 ≤ p) (hpR : p ≤ (3 - Real.sqrt 5) / 2) :
    ∫ ω, ptaCost X n ω ∂P ≤
      ∫ ω, (T.cost (groupOracle fun x ↦
        if x ∈ Finset.Icc 1 n then decide (X x ω = 1) else false) : ℝ) ∂P := by
  have hT_eq :
      ∫ ω, (T.cost (groupOracle fun x ↦
        if x ∈ Finset.Icc 1 n then decide (X x ω = 1) else false) : ℝ) ∂P =
        binomExpectedCost (Finset.Icc 1 n) p T := by
    rw [show (fun ω ↦ (T.cost (groupOracle fun x ↦
          if x ∈ Finset.Icc 1 n then decide (X x ω = 1) else false) : ℝ)) =
        (fun ω ↦ (T.cost (groupOracle fun x ↦
          if hx : x ∈ Finset.Icc 1 n then decide ((fun i : ↥(Finset.Icc 1 n) ↦ X i.1)
            ⟨x, hx⟩ ω = 1) else false) : ℝ)) from rfl]
    exact integral_cost_eq_binomExpectedCost hp0 hp1 hX_indep (fun i ↦ hX_law i.1 i.2) T
  rw [integral_ptaCost_eq_ptaExpectedCost hp0 hp1 hX_indep hX_law, hT_eq]
  simpa [Nat.card_Icc] using ptaExpectedCost_le_binomExpectedCost_of_isNestedAlgorithm hT hpL hpR

/-- Measure-theoretic BTA strict uniqueness on `((2 - √2)/2, (3 - √5)/2)`: any nested algorithm
`T` on `Finset.Icc 1 n` achieving the same Bochner-expected cost as `ptaPairTree n` satisfies
`IsPTA (Finset.Icc 1 n) T`. -/
theorem isPTA_of_integral_cost_eq_ptaCost {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {X : ℕ → Ω → ℝ}
    (hX_indep : iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ X i.1) P)
    (hX_law : ∀ i ∈ Finset.Icc 1 n, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P)
    {T : QueryComplexity.DTree (Finset ℕ) Bool (Finset ℕ)}
    (hT : IsNestedAlgorithm (Finset.Icc 1 n) T)
    (hpL : (2 - Real.sqrt 2) / 2 < p) (hpR : p < (3 - Real.sqrt 5) / 2)
    (heq : ∫ ω, (T.cost (groupOracle fun x ↦
        if x ∈ Finset.Icc 1 n then decide (X x ω = 1) else false) : ℝ) ∂P =
      ∫ ω, ptaCost X n ω ∂P) :
    IsPTA (Finset.Icc 1 n) T := by
  have hT_eq :
      ∫ ω, (T.cost (groupOracle fun x ↦
        if x ∈ Finset.Icc 1 n then decide (X x ω = 1) else false) : ℝ) ∂P =
        binomExpectedCost (Finset.Icc 1 n) p T := by
    rw [show (fun ω ↦ (T.cost (groupOracle fun x ↦
          if x ∈ Finset.Icc 1 n then decide (X x ω = 1) else false) : ℝ)) =
        (fun ω ↦ (T.cost (groupOracle fun x ↦
          if hx : x ∈ Finset.Icc 1 n then decide ((fun i : ↥(Finset.Icc 1 n) ↦ X i.1)
            ⟨x, hx⟩ ω = 1) else false) : ℝ)) from rfl]
    exact integral_cost_eq_binomExpectedCost hp0 hp1 hX_indep (fun i ↦ hX_law i.1 i.2) T
  rw [integral_ptaCost_eq_ptaExpectedCost hp0 hp1 hX_indep hX_law, hT_eq] at heq
  exact isPTA_of_binomExpectedCost_eq hT hpL hpR (by simpa [Nat.card_Icc] using heq)

/-- Nested non-PTA tree on `{1, 2, 3}` testing `{1, 2, 3}` first, tying PTA expected cost at the
left endpoint `p = (2 - √2) / 2`. -/
def tripleIcc123 : QueryComplexity.DTree (Finset ℕ) Bool (Finset ℕ) :=
  .node {1, 2, 3} fun ans123 ↦
    if ans123 then
      .node {1} fun ans1 ↦
        if ans1 then
          .node {2, 3} fun ans23 ↦
            if ans23 then
              .node {2} fun ans2 ↦
                if ans2 then .node {3} fun ans3 ↦ if ans3 then .leaf {1, 2, 3} else .leaf {1, 2}
                else .leaf {1, 3}
            else .leaf {1}
        else
          .node {2} fun ans2 ↦
            if ans2 then .node {3} fun ans3 ↦ if ans3 then .leaf {2, 3} else .leaf {2}
            else .leaf {3}
    else .leaf ∅

lemma tripleIcc123_def :
    tripleIcc123 =
      QueryComplexity.DTree.node ({1, 2, 3} : Finset ℕ) fun ans123 ↦
        if ans123 then
          .node {1} fun ans1 ↦
            if ans1 then
              .node {2, 3} fun ans23 ↦
                if ans23 then
                  .node {2} fun ans2 ↦
                    if ans2 then .node {3} fun ans3 ↦
                      if ans3 then .leaf {1, 2, 3} else .leaf {1, 2}
                    else .leaf {1, 3}
                else .leaf {1}
            else
              .node {2} fun ans2 ↦
                if ans2 then .node {3} fun ans3 ↦ if ans3 then .leaf {2, 3} else .leaf {2}
                else .leaf {3}
        else .leaf ∅ := rfl

private lemma isNestedState_tripleIcc23 (D : Finset ℕ) (hD : Disjoint D {2, 3}) :
    IsNestedState D ∅ {2, 3} (.node {2} fun ans2 ↦
      if ans2 then .node {3} fun ans3 ↦ if ans3 then .leaf (D ∪ {2, 3}) else .leaf (D ∪ {2})
      else .leaf (D ∪ {3})) := by
  rw [isNestedState_node_nonempty _ _ _ _ (by decide)]
  refine ⟨by simp, hD, by simp, by decide, by decide, by decide, ?_, ?_⟩
  · have hc2 : ({2} : Finset ℕ).card = 1 := by decide
    have hsd : ({2, 3} : Finset ℕ) \ {2} = {3} := by decide
    simp only [hc2, ↓reduceIte, hsd, Finset.empty_union]
    rw [isNestedState_node_empty]
    refine ⟨Finset.disjoint_union_left.mpr ⟨hD.mono_right (by decide), by decide⟩, by decide,
      Finset.Subset.rfl, by simp, ?_⟩
    have hc3 : ({3} : Finset ℕ).card = 1 := by decide
    simp [hc3]
  · have hsd : ({2, 3} : Finset ℕ) \ {2} = {3} := by decide
    have hc3 : ({3} : Finset ℕ).card = 1 := by decide
    simp [hsd, hc3]

/-- `tripleIcc123` is a nested group testing algorithm on `Finset.Icc 1 3`. -/
theorem tripleIcc123_isNestedAlgorithm : IsNestedAlgorithm (Finset.Icc 1 3) tripleIcc123 := by
  rw [isNestedAlgorithm_iff, tripleIcc123_def, isNestedState_node_empty]
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  have hsd0 : ({1, 2, 3} : Finset ℕ) \ {1, 2, 3} = ∅ := by decide
  have hc3 : ({1, 2, 3} : Finset ℕ).card = 3 := by decide
  have hsd1 : ({1, 2, 3} : Finset ℕ) \ {1} = {2, 3} := by decide
  have hc2 : ({2, 3} : Finset ℕ).card = 2 := by decide
  rw [hIcc]
  refine ⟨by simp, by decide, by decide, by simp, ?_⟩
  simp only [hc3, OfNat.ofNat_ne_one, ↓reduceIte, hsd0]
  rw [isNestedState_node_nonempty _ _ _ _ (by decide)]
  refine ⟨by simp, by simp, by simp, by decide, by decide, by decide, ?_, ?_⟩
  · simp only [Finset.card_singleton, ↓reduceIte, hsd1, Finset.empty_union]
    rw [isNestedState_node_empty]
    refine ⟨by decide, by decide, Finset.Subset.rfl, by simp, ?_⟩
    simp only [hc2, OfNat.ofNat_ne_one, ↓reduceIte, Finset.sdiff_self]
    simpa [show ({1} ∪ {2, 3} : Finset ℕ) = {1, 2, 3} by decide,
      show ({1} ∪ {2} : Finset ℕ) = {1, 2} by decide,
      show ({1} ∪ {3} : Finset ℕ) = {1, 3} by decide] using
      isNestedState_tripleIcc23 {1} (by decide)
  · simp only [hsd1, hc2, OfNat.ofNat_ne_one, ↓reduceIte]
    simpa using isNestedState_tripleIcc23 ∅ (by simp)

/-- `tripleIcc123` is not a PTA tree on `Finset.Icc 1 3` since its root queries 3 items. -/
theorem tripleIcc123_not_isPTA : ¬ IsPTA (Finset.Icc 1 3) tripleIcc123 := by
  intro hpta
  rw [isPTA_def, isPTAAt_two_le_iff ∅ (by rw [show Finset.Icc 1 3 = {1, 2, 3} by decide]; decide)]
    at hpta
  obtain ⟨_, a, b, _, _, _, hab, heq, _⟩ := hpta
  rw [tripleIcc123_def] at heq
  injection heq with hpool _
  have hcard := congrArg Finset.card hpool
  rw [show ({1, 2, 3} : Finset ℕ).card = 3 by decide, Finset.card_pair hab] at hcard
  omega

private lemma tripleIcc123_cost (b0 b1 b2 : Bool) :
    tripleIcc123.cost (groupOracle fun x ↦
        if x = 1 then b0 else if x = 2 then b1 else if x = 3 then b2 else false) =
      if !b0 && !b1 && !b2 then 1
      else if !b0 && !b1 && b2 then 3
      else if !b0 && b1 then 4
      else if !b1 && !b2 then 3
      else if !b1 && b2 then 4
      else 5 := by
  cases b0 <;> cases b1 <;> cases b2 <;>
    simp [tripleIcc123_def, QueryComplexity.DTree.cost_node, QueryComplexity.DTree.cost_leaf,
      groupOracle_def]

lemma binomExpectedCost_tripleIcc123 (p : ℝ) :
    binomExpectedCost (Finset.Icc 1 3) p tripleIcc123 =
      5 - 2 * (1 - p) - (1 - p) ^ 2 - (1 - p) ^ 3 := by
  rw [binomExpectedCost_def]
  let U : Finset ℕ := Finset.Icc 1 3
  let eqv : (U → Bool) ≃ Bool × Bool × Bool :=
    ⟨fun w ↦ (w ⟨1, by decide⟩, w ⟨2, by decide⟩, w ⟨3, by decide⟩),
      fun b i ↦ if i.1 = 1 then b.1 else if i.1 = 2 then b.2.1 else b.2.2,
      fun w ↦ funext fun ⟨j, hj⟩ ↦ by
        rcases (show j = 1 ∨ j = 2 ∨ j = 3 by rw [Finset.mem_Icc] at hj; omega) with
          rfl | rfl | rfl <;> rfl,
      fun ⟨_, _, _⟩ ↦ rfl⟩
  let eqvFin : Fin 3 ≃ U :=
    ⟨fun i ↦ match i with
        | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨3, by decide⟩,
      fun j ↦ ⟨j.1 - 1, by have h := Finset.mem_Icc.mp j.2; omega⟩,
      fun i ↦ by fin_cases i <;> rfl,
      fun ⟨j, hj⟩ ↦ Subtype.ext (by
        rcases (show j = 1 ∨ j = 2 ∨ j = 3 by rw [Finset.mem_Icc] at hj; omega) with
          rfl | rfl | rfl <;> rfl)⟩
  have hwt : ∀ w : U → Bool,
      binomCostWeight U p w =
        (if (eqv w).1 then p else 1 - p) * (if (eqv w).2.1 then p else 1 - p) *
          (if (eqv w).2.2 then p else 1 - p) := fun w ↦ by
    rw [binomCostWeight_def, ← Fintype.prod_equiv eqvFin
      (fun i : Fin 3 ↦ if w (eqvFin i) then p else 1 - p) _ (fun _ ↦ rfl), Fin.prod_univ_three]
    simp [eqv, eqvFin, mul_assoc]
  have heqv := Fintype.sum_equiv eqv
    (fun w : U → Bool ↦ binomCostWeight U p w *
      (tripleIcc123.cost (groupOracle fun x ↦ if hx : x ∈ U then w ⟨x, hx⟩ else false) : ℝ))
    (fun b : Bool × Bool × Bool ↦
      (if b.1 then p else 1 - p) * (if b.2.1 then p else 1 - p) * (if b.2.2 then p else 1 - p) *
        (tripleIcc123.cost (groupOracle fun x ↦
          if x = 1 then b.1 else if x = 2 then b.2.1 else if x = 3 then b.2.2 else false) : ℝ))
    fun w ↦ by
      rw [hwt w]; congr 1; apply congrArg Nat.cast; apply congrArg tripleIcc123.cost
      apply congrArg groupOracle; funext x
      rcases eq_or_ne x 1 with rfl | hx1
      · simp [U, eqv]
      · rcases eq_or_ne x 2 with rfl | hx2
        · simp [U, eqv]
        · rcases eq_or_ne x 3 with rfl | hx3
          · simp [U, eqv]
          · have hnot : x ∉ U := by simp [U, Finset.mem_Icc]; omega
            simp [hnot, hx1, hx2, hx3]
  rw [heqv]
  simp_rw [tripleIcc123_cost, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num; ring

/-- Restriction of a `Set.Ici 1`-indexed independent family to `Finset.Icc 1 n`. -/
lemma iIndepFun_Icc_of_Ici {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {X : ℕ → Ω → E}
    (hX_indep : iIndepFun (fun i : ↥(Set.Ici (1 : ℕ)) ↦ X i.1) P) (n : ℕ) :
    iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ X i.1) P := by
  let f : ↥(Finset.Icc 1 n) → ↥(Set.Ici (1 : ℕ)) := fun i ↦ ⟨i.1, (Finset.mem_Icc.mp i.2).1⟩
  have hf : Function.Injective f := fun i j h ↦
    Subtype.ext (by simpa [f] using congrArg Subtype.val h)
  exact hX_indep.precomp hf

/-- Complete characterization of PTA closed-interval expected-cost optimality directly on
`ptaPairTree` and the canonical Bernoulli product spaces `Finset.Icc 1 n`. -/
theorem ptaPairTree_optimal_iff_mem_Icc {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ (n : ℕ) (T : QueryComplexity.DTree (Finset ℕ) Bool (Finset ℕ)),
        IsNestedAlgorithm (Finset.Icc 1 n) T →
          ∫ ω : ↥(Finset.Icc 1 n) → ℝ, ptaCost (fun i ω ↦
              if hi : i ∈ Finset.Icc 1 n then ω ⟨i, hi⟩ else 0) n ω
              ∂(Measure.pi fun _ ↦ Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩)) ≤
            ∫ ω : ↥(Finset.Icc 1 n) → ℝ, (T.cost (groupOracle fun x ↦
              if hx : x ∈ Finset.Icc 1 n then decide (ω ⟨x, hx⟩ = 1) else false) : ℝ)
              ∂(Measure.pi fun _ ↦ Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩))) ↔
      (2 - Real.sqrt 2) / 2 ≤ p ∧ p ≤ (3 - Real.sqrt 5) / 2 := by
  have hbridge : ∀ (n : ℕ) (T : QueryComplexity.DTree (Finset ℕ) Bool (Finset ℕ)),
      ∫ ω : ↥(Finset.Icc 1 n) → ℝ, (T.cost (groupOracle fun x ↦
          if hx : x ∈ Finset.Icc 1 n then decide (ω ⟨x, hx⟩ = 1) else false) : ℝ)
          ∂(Measure.pi fun _ ↦ Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩)) =
        binomExpectedCost (Finset.Icc 1 n) p T := fun n T ↦
    integral_cost_eq_binomExpectedCost hp0.le hp1.le
      (iIndepFun_coord_bernoulliPi (Finset.Icc 1 n) hp0.le hp1.le)
      (hasLaw_coord_bernoulliPi (Finset.Icc 1 n) hp0.le hp1.le) T
  have hpta_eq : ∀ n : ℕ,
      ∫ ω : ↥(Finset.Icc 1 n) → ℝ, ptaCost (fun i ω ↦
          if hi : i ∈ Finset.Icc 1 n then ω ⟨i, hi⟩ else 0) n ω
          ∂(Measure.pi fun _ ↦ Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩)) =
        ptaExpectedCost p n := fun n ↦ by
    have heq :
        (fun ω : ↥(Finset.Icc 1 n) → ℝ ↦ ptaCost (fun i ω ↦
            if hi : i ∈ Finset.Icc 1 n then ω ⟨i, hi⟩ else 0) n ω) =
          fun ω ↦ ((ptaPairTree n).cost (groupOracle fun x ↦
            if hx : x ∈ Finset.Icc 1 n then decide (ω ⟨x, hx⟩ = 1) else false) : ℝ) := by
      funext ω; rw [ptaCost_def, ptaNatCost_eq_cost_restrict]
      congr 1; congr 1; apply congrArg groupOracle; funext x
      by_cases hx : x ∈ Finset.Icc 1 n <;> simp [hx]
    rw [heq, hbridge, binomExpectedCost_of_isPTA (ptaPairTree_isPTA n) p, Nat.card_Icc]; simp
  simp_rw [hpta_eq, hbridge]
  constructor
  · intro hopt
    set q := 1 - p
    have hq0 : 0 < q := by linarith
    have h2 := hopt 2 (indivTree (Finset.Icc 1 2)) (indivTree_isNestedAlgorithm _)
    rw [binomExpectedCost_indivTree, Nat.card_Icc, ptaExpectedCost_two] at h2
    norm_num at h2
    have h3 := hopt 3 tripleIcc123 tripleIcc123_isNestedAlgorithm
    rw [binomExpectedCost_tripleIcc123, ptaExpectedCost_three] at h3
    have hq2_ge : 0 ≤ q ^ 2 + q - 1 := by dsimp [q]; linarith
    have hquad : 5 ≤ (2 * q + 1) ^ 2 := by
      linarith [show (2 * q + 1) ^ 2 - 5 = 4 * (q ^ 2 + q - 1) by ring]
    have hsq5 : Real.sqrt 5 ≤ 2 * q + 1 := Real.sqrt_le_iff.mpr ⟨by linarith, hquad⟩
    have hq2 : 0 ≤ q * (1 - 2 * q ^ 2) := by dsimp [q]; linarith
    have h12q2 : (2 * q) ^ 2 ≤ 2 := by
      have : 0 ≤ 1 - 2 * q ^ 2 := nonneg_of_mul_nonneg_right hq2 hq0
      linarith
    have hsq2 : 2 * q ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le h12q2
    exact ⟨by dsimp [q] at hsq2; linarith, by dsimp [q] at hsq5; linarith⟩
  · rintro ⟨hpL, hpR⟩ n T hT
    simpa [Nat.card_Icc] using ptaExpectedCost_le_binomExpectedCost_of_isNestedAlgorithm hT hpL hpR

/-- Complete characterization of PTA strict open-interval unique optimality directly on
`ptaPairTree` and the canonical Bernoulli product spaces `Finset.Icc 1 n`. -/
theorem ptaPairTree_unique_optimal_iff_mem_Ioo {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ (n : ℕ) (T : QueryComplexity.DTree (Finset ℕ) Bool (Finset ℕ)),
        IsNestedAlgorithm (Finset.Icc 1 n) T →
          (∫ ω : ↥(Finset.Icc 1 n) → ℝ, ptaCost (fun i ω ↦
              if hi : i ∈ Finset.Icc 1 n then ω ⟨i, hi⟩ else 0) n ω
              ∂(Measure.pi fun _ ↦ Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩)) ≤
            ∫ ω : ↥(Finset.Icc 1 n) → ℝ, (T.cost (groupOracle fun x ↦
              if hx : x ∈ Finset.Icc 1 n then decide (ω ⟨x, hx⟩ = 1) else false) : ℝ)
              ∂(Measure.pi fun _ ↦ Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩))) ∧
          (∫ ω : ↥(Finset.Icc 1 n) → ℝ, (T.cost (groupOracle fun x ↦
              if hx : x ∈ Finset.Icc 1 n then decide (ω ⟨x, hx⟩ = 1) else false) : ℝ)
              ∂(Measure.pi fun _ ↦ Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩)) =
            ∫ ω : ↥(Finset.Icc 1 n) → ℝ, ptaCost (fun i ω ↦
              if hi : i ∈ Finset.Icc 1 n then ω ⟨i, hi⟩ else 0) n ω
              ∂(Measure.pi fun _ ↦ Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩)) →
            IsPTA (Finset.Icc 1 n) T)) ↔
      (2 - Real.sqrt 2) / 2 < p ∧ p < (3 - Real.sqrt 5) / 2 := by
  have hbridge : ∀ (n : ℕ) (T : QueryComplexity.DTree (Finset ℕ) Bool (Finset ℕ)),
      ∫ ω : ↥(Finset.Icc 1 n) → ℝ, (T.cost (groupOracle fun x ↦
          if hx : x ∈ Finset.Icc 1 n then decide (ω ⟨x, hx⟩ = 1) else false) : ℝ)
          ∂(Measure.pi fun _ ↦ Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩)) =
        binomExpectedCost (Finset.Icc 1 n) p T := fun n T ↦
    integral_cost_eq_binomExpectedCost hp0.le hp1.le
      (iIndepFun_coord_bernoulliPi (Finset.Icc 1 n) hp0.le hp1.le)
      (hasLaw_coord_bernoulliPi (Finset.Icc 1 n) hp0.le hp1.le) T
  have hpta_eq : ∀ n : ℕ,
      ∫ ω : ↥(Finset.Icc 1 n) → ℝ, ptaCost (fun i ω ↦
          if hi : i ∈ Finset.Icc 1 n then ω ⟨i, hi⟩ else 0) n ω
          ∂(Measure.pi fun _ ↦ Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩)) =
        ptaExpectedCost p n := fun n ↦ by
    have heq :
        (fun ω : ↥(Finset.Icc 1 n) → ℝ ↦ ptaCost (fun i ω ↦
            if hi : i ∈ Finset.Icc 1 n then ω ⟨i, hi⟩ else 0) n ω) =
          fun ω ↦ ((ptaPairTree n).cost (groupOracle fun x ↦
            if hx : x ∈ Finset.Icc 1 n then decide (ω ⟨x, hx⟩ = 1) else false) : ℝ) := by
      funext ω; rw [ptaCost_def, ptaNatCost_eq_cost_restrict]
      congr 1; congr 1; apply congrArg groupOracle; funext x
      by_cases hx : x ∈ Finset.Icc 1 n <;> simp [hx]
    rw [heq, hbridge, binomExpectedCost_of_isPTA (ptaPairTree_isPTA n) p, Nat.card_Icc]; simp
  simp_rw [hpta_eq, hbridge]
  constructor
  · intro huniq
    have hopt : ∀ (n : ℕ) (T : QueryComplexity.DTree (Finset ℕ) Bool (Finset ℕ)),
        IsNestedAlgorithm (Finset.Icc 1 n) T →
          ∫ ω : ↥(Finset.Icc 1 n) → ℝ, ptaCost (fun i ω ↦
              if hi : i ∈ Finset.Icc 1 n then ω ⟨i, hi⟩ else 0) n ω
              ∂(Measure.pi fun _ ↦ Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩)) ≤
            ∫ ω : ↥(Finset.Icc 1 n) → ℝ, (T.cost (groupOracle fun x ↦
              if hx : x ∈ Finset.Icc 1 n then decide (ω ⟨x, hx⟩ = 1) else false) : ℝ)
              ∂(Measure.pi fun _ ↦ Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩)) := fun n T hT ↦ by
      rw [hpta_eq, hbridge]; exact (huniq n T hT).1
    obtain ⟨hpL, hpR⟩ := (ptaPairTree_optimal_iff_mem_Icc hp0 hp1).mp hopt
    refine ⟨lt_of_le_of_ne hpL fun heq ↦ ?_, lt_of_le_of_ne hpR fun heq ↦ ?_⟩
    · have hcost : binomExpectedCost (Finset.Icc 1 3) p tripleIcc123 = ptaExpectedCost p 3 := by
        rw [← heq, binomExpectedCost_tripleIcc123, ptaExpectedCost_three]
        have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hcb : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hsq]
        ring_nf; rw [hsq, hcb]; ring
      exact tripleIcc123_not_isPTA ((huniq 3 tripleIcc123 tripleIcc123_isNestedAlgorithm).2 hcost)
    · have hcost :
          binomExpectedCost (Finset.Icc 1 2) p (indivTree (Finset.Icc 1 2)) =
            ptaExpectedCost p 2 := by
        rw [heq, binomExpectedCost_indivTree, Nat.card_Icc, ptaExpectedCost_two]
        have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
        ring_nf; rw [hsq]; norm_num
      have hnpta : ¬ IsPTA (Finset.Icc 1 2) (indivTree (Finset.Icc 1 2)) := by
        intro hpta
        rw [isPTA_def, isPTAAt_two_le_iff ∅
          (by rw [show Finset.Icc 1 2 = {1, 2} by decide]; decide)] at hpta
        obtain ⟨_, a, b, _, _, _, hab, heq_t, _⟩ := hpta
        rw [indivTree_def, indivTreeAt_nonempty ∅ (by decide)] at heq_t
        injection heq_t with hpool _
        have hcard := congrArg Finset.card hpool
        rw [Finset.card_singleton, Finset.card_pair hab] at hcard; omega
      exact hnpta ((huniq 2 (indivTree (Finset.Icc 1 2)) (indivTree_isNestedAlgorithm _)).2 hcost)
  · rintro ⟨hpL, hpR⟩ n T hT
    refine ⟨by simpa [Nat.card_Icc] using
        ptaExpectedCost_le_binomExpectedCost_of_isNestedAlgorithm hT hpL.le hpR.le,
      fun heq ↦ isPTA_of_binomExpectedCost_eq hT hpL hpR (by simpa [Nat.card_Icc] using heq)⟩

/-- **Closed-interval uniqueness disproof**: the claim that PTA is the *unique* optimal nested
algorithm for all `n` iff `p ∈ [(2 - √2) / 2, (3 - √5) / 2]` is false, because uniqueness fails at
both closed endpoints `p = (2 - √2) / 2` (witnessed by `tripleFin3` on `Fin 3`) and
`p = (3 - √5) / 2` (witnessed by `indivTree` on `Fin 2`). -/
theorem theorem1_closed_interval_uniqueness_false :
    ¬ (∀ p : ℝ, 0 < p → p < 1 →
        ((∀ (n : ℕ) (T : QueryComplexity.DTree (Finset (Fin n)) Bool (Finset (Fin n))),
            IsNestedAlgorithm Finset.univ T →
              ptaExpectedCost p n ≤ binomExpectedCost Finset.univ p T ∧
                (binomExpectedCost Finset.univ p T = ptaExpectedCost p n →
                  IsPTA Finset.univ T)) ↔
          (2 - Real.sqrt 2) / 2 ≤ p ∧ p ≤ (3 - Real.sqrt 5) / 2)) := by
  intro h
  have hsq2 : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
    constructor
    · rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    · rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hp0 : 0 < (2 - Real.sqrt 2) / 2 := by linarith
  have hp1 : (2 - Real.sqrt 2) / 2 < 1 := by linarith
  have hmem : (2 - Real.sqrt 2) / 2 ≤ (2 - Real.sqrt 2) / 2 ∧
      (2 - Real.sqrt 2) / 2 ≤ (3 - Real.sqrt 5) / 2 := by
    refine ⟨le_rfl, ?_⟩
    have hlt : Real.sqrt 5 < Real.sqrt 2 + 1 := by
      have hpos : 0 < Real.sqrt 2 + 1 := by linarith
      rw [Real.sqrt_lt' hpos]
      nlinarith [Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)]
    linarith
  have huniq := (h _ hp0 hp1).mpr hmem
  obtain ⟨hnest, hnpta, hcost⟩ := tripleFin3_eq_pta_at_left_endpoint
  exact hnpta ((huniq 3 tripleFin3 hnest).2 hcost)

end YaoHwangTheorem1

end Papers.arxiv_2207_10331
