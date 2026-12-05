module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naifeng Liu, "Two 6-approximation
   Algorithms for the Stochastic Score Classification Problem", arXiv:2212.02370,
   https://arxiv.org/abs/2212.02370. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02370.KOfN

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Verification Strategy `V_j` and Optimality Lemmas (Lemmas 1–4)

Formalization of Algorithm 1 (`strategyV`), Lemma 1 (`lemma:2-approx-verification`),
Lemma 2 (`lemma:0-cost`), Lemma 3 (`lemma:testing-0-cost`), and Lemma 4 (`lemma:vi-optimal`)
from Naifeng Liu, "Two 6-approximation Algorithms for the Stochastic Score Classification Problem"
(`arXiv:2212.02370`, Section 3.1).

The two-phase verification construction `strategyVForList` and its optimality under zeroed
phase-1 costs are established for an arbitrary duplicate-free phase-1 list `lA` of length
`α_j + β_j`, which simultaneously proves Lemma 4 for `V_j` (Algorithm 1) and the phase-2
optimality bound for `V'` needed in Theorem 2 (`TwoWayRR.lean`).

## Main definitions

- `zeroedCost`: modified cost vector `c'` setting `c'_i = 0` on a subset `A` and `c'_i = c_i`
  outside `A`.
- `cheapestPrefixList`, `cheapestPrefixSet`, `phaseOneList`, `phaseOneSet`: the first `k`
  (or `α_j + β_j`) variables in `P_c`.
- `strategyVForList`, `strategyV`: Algorithm 1 (verifying strategy `V_j` for block `j`).

## Main results

- `optVerifyCost_zeroedCost_le` (Lemma 2, `lemma:0-cost`): `E_j'(OPT_j') ≤ E_j(OPT_j)`.
- `exists_optVerifyStrategy_testsAllFirst` (Lemma 3, `lemma:testing-0-cost`): existence of an
  optimal verification strategy for `c'` that tests all `0`-cost variables first.
- `isOptimalVerifyStrategy_strategyVForList_zeroedCost` &
  `isOptimalVerifyStrategy_strategyV_zeroedCost` (Lemma 4, `lemma:vi-optimal`): `V_j` is optimal
  for the modified problem with cost vector `c'`.
- `verifyCost_strategyV_le_two_mul_opt` (Lemma 1, `lemma:2-approx-verification`):
  `E_j(V_j) ≤ 2 * E_j(OPT_j)`.
-/

public section

namespace Papers.arxiv_2212_02370

open Cslib Cslib.BitString Cslib.DecisionTree

section ZeroedCostsAndCheapest

variable {n B : ℕ} (inst : SSClassInstance n B)

/-- Modified cost vector `c'` setting costs to `0` on `A` and retaining `c_i` outside `A`
(`arXiv:2212.02370`, Section 3.1). -/
def zeroedCost (A : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ A then 0 else inst.cost i

/-- `zeroedCost` vanishes on elements of `A`. -/
theorem zeroedCost_of_mem {A : Finset (Fin n)} {i : Fin n} (hi : i ∈ A) :
    zeroedCost inst A i = 0 := by simp [zeroedCost, hi]

/-- `zeroedCost` equals `inst.cost i` outside `A`. -/
theorem zeroedCost_of_notMem {A : Finset (Fin n)} {i : Fin n} (hi : i ∉ A) :
    zeroedCost inst A i = inst.cost i := by simp [zeroedCost, hi]

/-- `zeroedCost` is nonnegative everywhere. -/
theorem zeroedCost_nonneg (A : Finset (Fin n)) (i : Fin n) : 0 ≤ zeroedCost inst A i := by
  by_cases hi : i ∈ A
  · rw [zeroedCost_of_mem inst hi]
  · rw [zeroedCost_of_notMem inst hi]; exact inst.cost_nonneg i

/-- `zeroedCost` is pointwise at most the original cost vector `c`. -/
theorem zeroedCost_le_cost (A : Finset (Fin n)) (i : Fin n) :
    zeroedCost inst A i ≤ inst.cost i := by
  by_cases hi : i ∈ A
  · rw [zeroedCost_of_mem inst hi]; exact inst.cost_nonneg i
  · rw [zeroedCost_of_notMem inst hi]

/-- The first `k` variables in `P_c`. -/
noncomputable def cheapestPrefixList (k : ℕ) : List (Fin n) :=
  (permPc inst).take k

/-- The set of the first `k` variables in `P_c`. -/
noncomputable def cheapestPrefixSet (k : ℕ) : Finset (Fin n) :=
  (cheapestPrefixList inst k).toFinset

/-- `cheapestPrefixSet inst 0 = ∅`. -/
theorem cheapestPrefixSet_zero : cheapestPrefixSet inst 0 = ∅ := by
  simp [cheapestPrefixSet, cheapestPrefixList]

/-- Membership in `cheapestPrefixSet inst k` is equivalent to membership in
`(permPc inst).take k`. -/
theorem mem_cheapestPrefixSet_iff (k : ℕ) (i : Fin n) :
    i ∈ cheapestPrefixSet inst k ↔ i ∈ (permPc inst).take k := by
  simp [cheapestPrefixSet, cheapestPrefixList]

/-- `cheapestPrefixList` has no duplicates. -/
theorem cheapestPrefixList_nodup (k : ℕ) : (cheapestPrefixList inst k).Nodup :=
  (permPc_nodup inst).take

/-- `cheapestPrefixList inst k` has length `k` whenever `k ≤ n`. -/
theorem cheapestPrefixList_length {k : ℕ} (hk : k ≤ n) :
    (cheapestPrefixList inst k).length = k := by
  unfold cheapestPrefixList
  rw [List.length_take, permPc_length, Nat.min_eq_left hk]

/-- `cheapestPrefixSet inst k` has cardinality `k` whenever `k ≤ n`. -/
theorem card_cheapestPrefixSet {k : ℕ} (hk : k ≤ n) :
    (cheapestPrefixSet inst k).card = k := by
  unfold cheapestPrefixSet
  rw [List.toFinset_card_of_nodup (cheapestPrefixList_nodup inst k),
    cheapestPrefixList_length inst hk]

/-- Recurrence for the cost sum of `cheapestPrefixSet inst (k + 1)`. -/
theorem sum_cheapestPrefixSet_succ {k : ℕ} (hk : k < n) :
    ∑ i ∈ cheapestPrefixSet inst (k + 1), inst.cost i =
      (∑ i ∈ cheapestPrefixSet inst k, inst.cost i) +
        inst.cost ((permPc inst)[k]'(by rw [permPc_length]; exact hk)) := by
  have hkp : k < (permPc inst).length := by rw [permPc_length]; exact hk
  unfold cheapestPrefixSet
  rw [List.sum_toFinset _ (cheapestPrefixList_nodup inst (k + 1)),
    List.sum_toFinset _ (cheapestPrefixList_nodup inst k)]
  unfold cheapestPrefixList
  rw [List.take_succ_eq_append_getElem hkp, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton]

/-- Every element in the first `k` of `P_c` has cost at most every element outside the first `k`. -/
theorem cost_le_of_mem_cheapestPrefixSet {k : ℕ} {i j : Fin n}
    (hi : i ∈ cheapestPrefixSet inst k) (hj : j ∉ cheapestPrefixSet inst k) :
    inst.cost i ≤ inst.cost j := by
  rw [mem_cheapestPrefixSet_iff] at hi hj
  have hsplit : (permPc inst).take k ++ (permPc inst).drop k = permPc inst :=
    List.take_append_drop k (permPc inst)
  have hj_drop : j ∈ (permPc inst).drop k := by
    have hj_mem : j ∈ permPc inst := mem_permPc inst j
    rw [← hsplit, List.mem_append] at hj_mem
    exact hj_mem.resolve_left hj
  have hpw := pairwise_permPc inst
  rw [← hsplit, List.pairwise_append] at hpw
  exact hpw.2.2 i hi j hj_drop

/-- The first `k` variables in `P_c` minimize the sum of testing costs among all subsets of
cardinality at least `k`. -/
theorem sum_cheapestPrefixSet_le {k : ℕ} (hk : k ≤ n) {S : Finset (Fin n)} (hS : k ≤ S.card) :
    ∑ i ∈ cheapestPrefixSet inst k, inst.cost i ≤ ∑ i ∈ S, inst.cost i := by
  set A := cheapestPrefixSet inst k
  have hAcard : A.card = k := card_cheapestPrefixSet inst hk
  have hcard_diff : (A \ S).card ≤ (S \ A).card := by
    have h1 : (A \ S).card + (A ∩ S).card = A.card := Finset.card_sdiff_add_card_inter A S
    have h2 : (S \ A).card + (S ∩ A).card = S.card := Finset.card_sdiff_add_card_inter S A
    rw [Finset.inter_comm] at h2
    omega
  have hsum_A : ∑ i ∈ A, inst.cost i =
      ∑ i ∈ A \ S, inst.cost i + ∑ i ∈ A ∩ S, inst.cost i := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A S), Finset.sdiff_union_inter]
  have hsum_S : ∑ i ∈ S, inst.cost i =
      ∑ i ∈ S \ A, inst.cost i + ∑ i ∈ S ∩ A, inst.cost i := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S A), Finset.sdiff_union_inter]
  rw [hsum_A, hsum_S, Finset.inter_comm S A]
  suffices hdiff : ∑ i ∈ A \ S, inst.cost i ≤ ∑ i ∈ S \ A, inst.cost i by linarith
  by_cases hne : (A \ S).Nonempty
  · obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image (A \ S) inst.cost hne
    have h1 : ∑ i ∈ A \ S, inst.cost i ≤ (A \ S).card • inst.cost m :=
      Finset.sum_le_card_nsmul (A \ S) inst.cost (inst.cost m) hm_max
    have h2 : (S \ A).card • inst.cost m ≤ ∑ i ∈ S \ A, inst.cost i := by
      refine Finset.card_nsmul_le_sum (S \ A) inst.cost (inst.cost m) fun j hj ↦ ?_
      exact cost_le_of_mem_cheapestPrefixSet inst (Finset.mem_sdiff.mp hm_mem).1
        (Finset.mem_sdiff.mp hj).2
    have h3 : ((A \ S).card : ℝ) * inst.cost m ≤ ((S \ A).card : ℝ) * inst.cost m :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_diff) (inst.cost_nonneg m)
    simp only [nsmul_eq_mul] at h1 h2
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact Finset.sum_nonneg fun i _ ↦ inst.cost_nonneg i

/-- Phase-1 variable list `π` of Algorithm 1: the first `α_j + β_j` variables of `P_c`. -/
noncomputable def phaseOneList (j : Fin B) : List (Fin n) :=
  cheapestPrefixList inst (inst.alphaLo j + inst.beta j)

/-- Phase-1 variable set `A` of Algorithm 1: the first `α_j + β_j` variables of `P_c`. -/
noncomputable def phaseOneSet (j : Fin B) : Finset (Fin n) :=
  cheapestPrefixSet inst (inst.alphaLo j + inst.beta j)

/-- `phaseOneList inst j` is the prefix of length `α_j + β_j` of `permPc inst`. -/
theorem phaseOneList_eq_take (j : Fin B) :
    phaseOneList inst j = (permPc inst).take (inst.alphaLo j + inst.beta j) := by rfl

/-- `phaseOneSet inst j` is `cheapestPrefixSet inst (α_j + β_j)`. -/
theorem phaseOneSet_eq_cheapestPrefixSet (j : Fin B) :
    phaseOneSet inst j = cheapestPrefixSet inst (inst.alphaLo j + inst.beta j) := by rfl

/-- `phaseOneList inst j` has no duplicates. -/
theorem phaseOneList_nodup (j : Fin B) : (phaseOneList inst j).Nodup :=
  cheapestPrefixList_nodup inst _

/-- `phaseOneList inst j` has length `α_j + β_j`. -/
theorem phaseOneList_length (j : Fin B) :
    (phaseOneList inst j).length = inst.alphaLo j + inst.beta j :=
  cheapestPrefixList_length inst (inst.alphaLo_add_beta_le j)

/-- `phaseOneSet inst j` has cardinality `α_j + β_j`. -/
theorem card_phaseOneSet (j : Fin B) :
    (phaseOneSet inst j).card = inst.alphaLo j + inst.beta j :=
  card_cheapestPrefixSet inst (inst.alphaLo_add_beta_le j)

/-- Lower bound on any verifying strategy's cost on block `j`: since every verification of
`a ∈ M_j` queries at least `α_j + β_j` variables, `Pr[M_j] * ∑_{i ∈ π} c_i ≤ E_j(OPT_j)`. -/
theorem blockProb_mul_sum_phaseOneSet_le_opt (j : Fin B) :
    (∑ a ∈ inst.blockSet j, inst.realizationProb a) *
      (∑ i ∈ phaseOneSet inst j, inst.cost i) ≤ optVerifyCost inst inst.cost j := by
  obtain ⟨tOpt, htOpt, hEq⟩ := exists_optVerifyStrategy inst inst.cost_nonneg j
  have htOpt_valid :=
    ((isOptimalVerifyStrategy_iff inst inst.cost_nonneg j tOpt).mp htOpt).1
  rw [← hEq, verifyCost_eq_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (inst.realizationProb_nonneg a)
  calc ∑ i ∈ phaseOneSet inst j, inst.cost i
      ≤ ∑ i ∈ tOpt.queries a, inst.cost i :=
        sum_cheapestPrefixSet_le inst (inst.alphaLo_add_beta_le j) (htOpt_valid.card_queries_ge ha)
    _ ≤ treeCost inst.cost tOpt a :=
        sum_queries_le_treeCost inst.cost_nonneg tOpt a

/-- **Lemma 2** (`lemma:0-cost`, `arXiv:2212.02370`, generalized to any subset `A`):
setting costs on `A` to `0` cannot increase the optimal verification cost for block `j`. -/
theorem optVerifyCost_zeroedCost_le_of_set (A : Finset (Fin n)) (j : Fin B) :
    optVerifyCost inst (zeroedCost inst A) j ≤ optVerifyCost inst inst.cost j := by
  obtain ⟨tOpt, htOpt, hEq⟩ := exists_optVerifyStrategy inst inst.cost_nonneg j
  have htOpt_valid :=
    ((isOptimalVerifyStrategy_iff inst inst.cost_nonneg j tOpt).mp htOpt).1
  calc optVerifyCost inst (zeroedCost inst A) j
      ≤ verifyCost inst (zeroedCost inst A) j tOpt :=
        optVerifyCost_le inst (zeroedCost_nonneg inst A) j htOpt_valid
    _ ≤ verifyCost inst inst.cost j tOpt :=
        verifyCost_mono inst (zeroedCost_le_cost inst A) j tOpt
    _ = optVerifyCost inst inst.cost j := hEq

/-- **Lemma 2** (`lemma:0-cost`, `arXiv:2212.02370`): `E_j'(OPT_j') ≤ E_j(OPT_j)`. -/
theorem optVerifyCost_zeroedCost_le (j : Fin B) :
    optVerifyCost inst (zeroedCost inst (phaseOneSet inst j)) j ≤
      optVerifyCost inst inst.cost j :=
  optVerifyCost_zeroedCost_le_of_set inst (phaseOneSet inst j) j

end ZeroedCostsAndCheapest

section LemmaTestingZeroCost

variable {n B : ℕ} (inst : SSClassInstance n B)

/-- `treeCost` of a grafted decision tree equals the sum of costs along the grafted list plus the
continuation cost. -/
theorem treeCost_graft {β : Type*} (c : Fin n → ℝ) (l : List (Fin n))
    (k : BitString n → DecisionTree (Fin n) β) (a₀ a : BitString n) :
    treeCost c (DecisionTree.graft l k a₀) a =
      (l.map c).sum + treeCost c (k fun i ↦ if i ∈ l then a i else a₀ i) a := by
  induction l generalizing a₀ with
  | nil => simp [DecisionTree.graft]
  | cons i rest ih =>
    rw [DecisionTree.graft_cons, treeCost_node, List.map_cons, List.sum_cons]
    cases hai : a i
    · simp only [Bool.cond_false]
      rw [ih (Function.update a₀ i false)]
      have hfn : (fun j ↦ if j ∈ rest then a j else Function.update a₀ i false j) =
          (fun j ↦ if j ∈ i :: rest then a j else a₀ j) := by
        funext j
        by_cases hj : j ∈ rest
        · simp [hj]
        · by_cases hji : j = i
          · subst hji; simp [hj, hai]
          · simp [hj, hji]
      rw [hfn]
      ring
    · simp only [Bool.cond_true]
      rw [ih (Function.update a₀ i true)]
      have hfn : (fun j ↦ if j ∈ rest then a j else Function.update a₀ i true j) =
          (fun j ↦ if j ∈ i :: rest then a j else a₀ j) := by
        funext j
        by_cases hj : j ∈ rest
        · simp [hj]
        · by_cases hji : j = i
          · subst hji; simp [hj, hai]
          · simp [hj, hji]
      rw [hfn]
      ring

/-- Move all variables in `l` to the top of strategy `t`, pruning `t` according to their observed
outcomes. -/
def forceTestFirst {β : Type*} (l : List (Fin n)) (t : DecisionTree (Fin n) β) :
    DecisionTree (Fin n) β :=
  DecisionTree.graft l (fun b ↦ t.prune (PartialAssignment.empty.assign l.toFinset b))
    (fun _ ↦ false)

private theorem agrees_assign_restrict (l : List (Fin n)) (a : BitString n) :
    (PartialAssignment.empty.assign l.toFinset
      (fun j ↦ if j ∈ l then a j else false)).Agrees a := by
  intro i b hi
  by_cases him : i ∈ l.toFinset
  · rw [PartialAssignment.assign_of_mem him] at hi
    have him' : i ∈ l := List.mem_toFinset.mp him
    simp only [him', ↓reduceIte, Option.some.injEq] at hi
    exact hi
  · rw [PartialAssignment.assign_of_notMem him, PartialAssignment.empty_apply] at hi
    cases hi

/-- Moving variables in `l` to the top preserves evaluation on every realization. -/
theorem eval_forceTestFirst {β : Type*} (l : List (Fin n)) (t : DecisionTree (Fin n) β)
    (a : BitString n) :
    (forceTestFirst l t).eval a = t.eval a := by
  unfold forceTestFirst
  rw [DecisionTree.eval_graft]
  exact DecisionTree.eval_prune_of_agrees t _ (agrees_assign_restrict l a)

/-- Moving `0`-cost variables in `l` to the top does not increase `treeCost`. -/
theorem treeCost_forceTestFirst_zeroedCost_le {β : Type*} (l : List (Fin n))
    (t : DecisionTree (Fin n) β) (a : BitString n) :
    treeCost (zeroedCost inst l.toFinset) (forceTestFirst l t) a ≤
      treeCost (zeroedCost inst l.toFinset) t a := by
  unfold forceTestFirst
  rw [treeCost_graft]
  have hzero : (l.map (zeroedCost inst l.toFinset)).sum = 0 := by
    refine List.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact zeroedCost_of_mem inst (List.mem_toFinset.mpr hi)
  rw [hzero, zero_add]
  exact treeCost_prune_le_of_agrees (zeroedCost_nonneg inst l.toFinset) t _
    (agrees_assign_restrict l a)

/-- **Lemma 3** (`lemma:testing-0-cost`, `arXiv:2212.02370`, generalized to any subset `A`):
there exists an optimal verification strategy for `zeroedCost inst A` which first tests all
variables in `A`. -/
theorem exists_optVerifyStrategy_testsAllFirst_of_set (A : Finset (Fin n)) (j : Fin B) :
    ∃ t : DecisionTree (Fin n) Bool,
      IsOptimalVerifyStrategy inst (zeroedCost inst A) j t ∧ TestsAllFirst A t := by
  obtain ⟨tOpt, htOpt, hOptEq⟩ := exists_optVerifyStrategy inst (zeroedCost_nonneg inst A) j
  have htOpt_valid :=
    ((isOptimalVerifyStrategy_iff inst (zeroedCost_nonneg inst A) j tOpt).mp htOpt).1
  let l := A.toList
  have hl_nodup : l.Nodup := Finset.nodup_toList A
  have hl_finset : l.toFinset = A := by ext x; simp [l]
  let t' := forceTestFirst l tOpt
  have ht'_valid : IsVerifyingStrategy inst j t' := by
    rw [isVerifyingStrategy_iff_eval]
    intro a
    rw [eval_forceTestFirst]
    exact (isVerifyingStrategy_iff_eval inst j tOpt).mp htOpt_valid a
  have ht'_le : verifyCost inst (zeroedCost inst A) j t' ≤
      verifyCost inst (zeroedCost inst A) j tOpt := by
    rw [verifyCost_eq_sum, verifyCost_eq_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (inst.realizationProb_nonneg a)
    simpa [hl_finset] using treeCost_forceTestFirst_zeroedCost_le inst l tOpt a
  refine ⟨t', (isOptimalVerifyStrategy_iff inst (zeroedCost_nonneg inst A) j t').mpr
    ⟨ht'_valid, le_antisymm (hOptEq ▸ ht'_le)
      (optVerifyCost_le inst (zeroedCost_nonneg inst A) j ht'_valid)⟩, ?_⟩
  simpa [t', forceTestFirst, hl_finset] using testsAllFirst_graft l hl_nodup _ _

/-- **Lemma 3** (`lemma:testing-0-cost`, `arXiv:2212.02370`): there exists an optimal verification
strategy for the modified problem `c'` which first tests all `x_i` where `c'_i = 0`. -/
theorem exists_optVerifyStrategy_testsAllFirst (j : Fin B) :
    ∃ t : DecisionTree (Fin n) Bool,
      IsOptimalVerifyStrategy inst (zeroedCost inst (phaseOneSet inst j)) j t ∧
        TestsAllFirst (phaseOneSet inst j) t :=
  exists_optVerifyStrategy_testsAllFirst_of_set inst (phaseOneSet inst j) j

end LemmaTestingZeroCost

section StrategyVAndLemmas

variable {n B : ℕ} (inst : SSClassInstance n B)

/-- Generalized two-phase verifying strategy for block `j` using an arbitrary duplicate-free
phase-1 list `lA` of length `α_j + β_j`:
- Phase 1 tests all variables in `lA`.
- Phase 2 tests remaining variables in `P₀ \ lA` if at least `α_j` ones were found, or in
  `P₁ \ lA` if at least `β_j` zeros were found.

Instantiating `lA = phaseOneList inst j` yields Algorithm 1 (`strategyV`); instantiating
`lA = rr2PrefixList inst (α_j + β_j)` yields strategy `V'` in Theorem 2. -/
noncomputable def strategyVForList (j : Fin B) (lA : List (Fin n)) : DecisionTree (Fin n) Bool :=
  DecisionTree.graft lA
    (fun b ↦
      let ones := countOnes lA b
      let zeros := countZeros lA b
      if inst.alphaLo j ≤ ones ∧ inst.beta j ≤ zeros then
        .leaf true
      else if inst.alphaLo j ≤ ones then
        seqKZerosTree ((permP0 inst).filter (· ∉ lA)) (inst.beta j - zeros)
      else
        seqKOnesTree ((permP1 inst).filter (· ∉ lA)) (inst.alphaLo j - ones))
    (fun _ ↦ false)

/-- **Algorithm 1** (`alg:V`, `arXiv:2212.02370`): verifying strategy `V_j` for block `j`. -/
noncomputable def strategyV (j : Fin B) : DecisionTree (Fin n) Bool :=
  strategyVForList inst j (phaseOneList inst j)

private theorem countOnes_restrict_list (lA : List (Fin n)) (a : BitString n) :
    countOnes lA (fun i ↦ if i ∈ lA then a i else false) = countOnes lA a :=
  countOnes_congr_mem fun _ hi ↦ by simp [hi]

private theorem countZeros_restrict_list (lA : List (Fin n)) (a : BitString n) :
    countZeros lA (fun i ↦ if i ∈ lA then a i else false) = countZeros lA a :=
  countZeros_congr_mem fun _ hi ↦ by simp [hi]

/-- Splitting `countOnes` between a duplicate-free list `lA` and `P.filter (· ∉ lA)`. -/
theorem countOnes_add_filter_notMem {lA P : List (Fin n)} (hlA : lA.Nodup)
    (hP : P.Perm (List.finRange n)) (a : BitString n) :
    countOnes lA a + countOnes (P.filter (· ∉ lA)) a = weight a := by
  have hP_nd : P.Nodup := hP.nodup_iff.mpr (List.nodup_finRange n)
  rw [countOnes_eq_card_filter_toFinset hlA,
    countOnes_eq_card_filter_toFinset (hP_nd.filter _)]
  have hdisj : Disjoint (lA.toFinset.filter fun i ↦ a i = true)
      ((P.filter (· ∉ lA)).toFinset.filter fun i ↦ a i = true) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      at hi1 hi2
    exact hi2.1.2 hi1.1
  rw [← Finset.card_union_of_disjoint hdisj, ← countOnes_finRange a,
    countOnes_eq_card_filter_toFinset (List.nodup_finRange n)]
  congr 1
  ext i
  have hiP : i ∈ P := hP.mem_iff.mpr (List.mem_finRange i)
  simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset, List.mem_filter,
    decide_eq_true_eq, List.mem_finRange, true_and, hiP]
  by_cases hi : i ∈ lA <;> simp [hi]

/-- Splitting `countZeros` between a duplicate-free list `lA` and `P.filter (· ∉ lA)`. -/
theorem countZeros_add_filter_notMem {lA P : List (Fin n)} (hlA : lA.Nodup)
    (hP : P.Perm (List.finRange n)) (a : BitString n) :
    countZeros lA a + countZeros (P.filter (· ∉ lA)) a = SSClassInstance.zeroWeight a := by
  have hP_nd : P.Nodup := hP.nodup_iff.mpr (List.nodup_finRange n)
  rw [countZeros_eq_card_filter_toFinset hlA,
    countZeros_eq_card_filter_toFinset (hP_nd.filter _),
    SSClassInstance.zeroWeight_eq_card_filter]
  have hdisj : Disjoint (lA.toFinset.filter fun i ↦ a i = false)
      ((P.filter (· ∉ lA)).toFinset.filter fun i ↦ a i = false) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      at hi1 hi2
    exact hi2.1.2 hi1.1
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext i
  have hiP : i ∈ P := hP.mem_iff.mpr (List.mem_finRange i)
  simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset, List.mem_filter,
    decide_eq_true_eq, Finset.mem_univ, true_and, hiP]
  by_cases hi : i ∈ lA <;> simp [hi]

/-- `strategyVForList inst j lA` is a valid verification strategy for block `j` whenever `lA` is
duplicate-free of length `α_j + β_j`. -/
theorem isVerifyingStrategy_strategyVForList (j : Fin B) {lA : List (Fin n)}
    (hlA_nd : lA.Nodup) (hlA_len : lA.length = inst.alphaLo j + inst.beta j) :
    IsVerifyingStrategy inst j (strategyVForList inst j lA) := by
  rw [isVerifyingStrategy_iff_eval]
  intro a
  unfold strategyVForList
  rw [DecisionTree.eval_graft, countOnes_restrict_list, countZeros_restrict_list]
  have hsum_len : countOnes lA a + countZeros lA a = inst.alphaLo j + inst.beta j := by
    rw [countOnes_add_countZeros, hlA_len]
  have h1_split := countOnes_add_filter_notMem hlA_nd (permP1_perm inst) a
  have h0_split := countZeros_add_filter_notMem hlA_nd (permP0_perm inst) a
  by_cases hboth : inst.alphaLo j ≤ countOnes lA a ∧ inst.beta j ≤ countZeros lA a
  · simp only [hboth, ↓reduceIte]
    have ha_j : inst.scoreClass a = j :=
      (inst.scoreClass_eq_iff a j).mpr ⟨by omega, by omega⟩
    simp [ha_j]
  · simp only [hboth, ↓reduceIte]
    by_cases h1 : inst.alphaLo j ≤ countOnes lA a
    · simp only [h1, ↓reduceIte, eval_seqKZerosTree]
      simp only [decide_eq_decide, inst.scoreClass_eq_iff]
      omega
    · simp only [h1, ↓reduceIte, eval_seqKOnesTree]
      simp only [decide_eq_decide, inst.scoreClass_eq_iff]
      omega

/-- Algorithm 1 (`strategyV inst j`) is a valid verification strategy for block `j`. -/
theorem isVerifyingStrategy_strategyV (j : Fin B) :
    IsVerifyingStrategy inst j (strategyV inst j) :=
  isVerifyingStrategy_strategyVForList inst j (phaseOneList_nodup inst j)
    (phaseOneList_length inst j)

/-- Cost of `strategyV inst j` equals that of `strategyVForList inst j (phaseOneList inst j)`. -/
theorem treeCost_strategyV (c : Fin n → ℝ) (j : Fin B) (a : BitString n) :
    treeCost c (strategyV inst j) a =
      treeCost c (strategyVForList inst j (phaseOneList inst j)) a := by rfl

/-- Exact cost decomposition of `strategyVForList inst j lA` on any realization `a`. -/
theorem treeCost_strategyVForList (c : Fin n → ℝ) (j : Fin B) (lA : List (Fin n))
    (a : BitString n) :
    treeCost c (strategyVForList inst j lA) a =
      (lA.map c).sum +
        if inst.alphaLo j ≤ countOnes lA a ∧ inst.beta j ≤ countZeros lA a then 0
        else if inst.alphaLo j ≤ countOnes lA a then
          treeCost c (seqKZerosTree ((permP0 inst).filter (· ∉ lA))
            (inst.beta j - countZeros lA a)) a
        else
          treeCost c (seqKOnesTree ((permP1 inst).filter (· ∉ lA))
            (inst.alphaLo j - countOnes lA a)) a := by
  unfold strategyVForList
  rw [treeCost_graft, countOnes_restrict_list, countZeros_restrict_list]
  by_cases h1 : inst.alphaLo j ≤ countOnes lA a
  · by_cases h2 : inst.beta j ≤ countZeros lA a <;> simp [h1, h2, treeCost_leaf]
  · simp [h1]

private def afterPrefix {β : Type*} (A : Finset (Fin n)) (t : DecisionTree (Fin n) β)
    (bA : BitString n) : DecisionTree (Fin n) β :=
  if _ : A = ∅ then t
  else
    match t with
    | .leaf b => .leaf b
    | .node i t₀ t₁ =>
        if _ : i ∈ A then
          cond (bA i) (afterPrefix (A.erase i) t₁ bA) (afterPrefix (A.erase i) t₀ bA)
        else t
termination_by A.card
decreasing_by
  all_goals exact Finset.card_erase_lt_of_mem (by assumption)

private theorem eval_afterPrefix {β : Type*} (A : Finset (Fin n)) (t : DecisionTree (Fin n) β)
    (ht : TestsAllFirst A t) {bA a : BitString n} (hag : ∀ i ∈ A, a i = bA i) :
    (afterPrefix A t bA).eval a = t.eval a := by
  induction hcard : A.card generalizing A t with
  | zero =>
    have hA : A = ∅ := Finset.card_eq_zero.mp hcard
    subst hA
    unfold afterPrefix
    simp
  | succ m ih =>
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    cases t with
    | leaf b => exact absurd ht (not_testsAllFirst_leaf hne b)
    | node i t₀ t₁ =>
      rw [testsAllFirst_node_iff hne] at ht
      obtain ⟨hiA, ht₀, ht₁⟩ := ht
      conv_lhs => unfold afterPrefix
      simp only [hne.ne_empty, ↓reduceDIte, hiA, DecisionTree.eval_node, hag i hiA]
      have hcard' : (A.erase i).card = m := by
        have := Finset.card_erase_of_mem hiA
        omega
      cases hb : bA i
      · simp only [Bool.cond_false]
        exact ih (A.erase i) t₀ ht₀ (fun j hj ↦ hag j (Finset.mem_of_mem_erase hj)) hcard'
      · simp only [Bool.cond_true]
        exact ih (A.erase i) t₁ ht₁ (fun j hj ↦ hag j (Finset.mem_of_mem_erase hj)) hcard'

private theorem treeCost_afterPrefix_of_zero {β : Type*} (c : Fin n → ℝ) (A : Finset (Fin n))
    (hcA : ∀ i ∈ A, c i = 0) (t : DecisionTree (Fin n) β) (ht : TestsAllFirst A t)
    {bA a : BitString n} (hag : ∀ i ∈ A, a i = bA i) :
    treeCost c (afterPrefix A t bA) a = treeCost c t a := by
  induction hcard : A.card generalizing A t with
  | zero =>
    have hA : A = ∅ := Finset.card_eq_zero.mp hcard
    subst hA
    unfold afterPrefix
    simp
  | succ m ih =>
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    cases t with
    | leaf b => exact absurd ht (not_testsAllFirst_leaf hne b)
    | node i t₀ t₁ =>
      rw [testsAllFirst_node_iff hne] at ht
      obtain ⟨hiA, ht₀, ht₁⟩ := ht
      conv_lhs => unfold afterPrefix
      simp only [hne.ne_empty, ↓reduceDIte, hiA, treeCost_node, hag i hiA, hcA i hiA, zero_add]
      have hcard' : (A.erase i).card = m := by
        have := Finset.card_erase_of_mem hiA
        omega
      have hcA' : ∀ j ∈ A.erase i, c j = 0 := fun j hj ↦ hcA j (Finset.mem_of_mem_erase hj)
      cases hb : bA i
      · simp only [Bool.cond_false]
        exact ih (A.erase i) hcA' t₀ ht₀ (fun j hj ↦ hag j (Finset.mem_of_mem_erase hj)) hcard'
      · simp only [Bool.cond_true]
        exact ih (A.erase i) hcA' t₁ ht₁ (fun j hj ↦ hag j (Finset.mem_of_mem_erase hj)) hcard'

private theorem treeCost_eq_zeroedCost_of_queries_subset {β : Type*} (A : Finset (Fin n))
    (t : DecisionTree (Fin n) β) (a : BitString n) (hq : t.queries a ⊆ Aᶜ) :
    treeCost (zeroedCost inst A) t a = treeCost inst.cost t a := by
  induction t with
  | leaf _ => simp [treeCost_leaf]
  | node i t₀ t₁ ih₀ ih₁ =>
    rw [DecisionTree.queries_node] at hq
    have hi : i ∉ A := Finset.mem_compl.mp (hq (Finset.mem_insert_self i _))
    simp only [treeCost_node, zeroedCost_of_notMem inst hi]
    cases hai : a i
    · simp only [Bool.cond_false]
      congr 1
      refine ih₀ fun x hx ↦ hq (Finset.mem_insert_of_mem ?_)
      simpa [hai] using hx
    · simp only [Bool.cond_true]
      congr 1
      refine ih₁ fun x hx ↦ hq (Finset.mem_insert_of_mem ?_)
      simpa [hai] using hx

/-- **Lemma 4** (`lemma:vi-optimal`, `arXiv:2212.02370`, generalized to any phase-1 list `lA` of
length `α_j + β_j`): `strategyVForList inst j lA` is an optimal verification strategy for block
`j` under the modified cost vector `zeroedCost inst lA.toFinset`. -/
theorem isOptimalVerifyStrategy_strategyVForList_zeroedCost (j : Fin B) {lA : List (Fin n)}
    (hlA_nd : lA.Nodup) (hlA_len : lA.length = inst.alphaLo j + inst.beta j) :
    IsOptimalVerifyStrategy inst (zeroedCost inst lA.toFinset) j
      (strategyVForList inst j lA) := by
  set A := lA.toFinset
  have hAcard : A.card = inst.alphaLo j + inst.beta j := by
    rw [List.toFinset_card_of_nodup hlA_nd, hlA_len]
  have hV_valid : IsVerifyingStrategy inst j (strategyVForList inst j lA) :=
    isVerifyingStrategy_strategyVForList inst j hlA_nd hlA_len
  obtain ⟨tOpt, htOpt, hFirst⟩ := exists_optVerifyStrategy_testsAllFirst_of_set inst A j
  have htOpt_iff := (isOptimalVerifyStrategy_iff inst (zeroedCost_nonneg inst A) j tOpt).mp htOpt
  suffices hle : verifyCost inst (zeroedCost inst A) j (strategyVForList inst j lA) ≤
      verifyCost inst (zeroedCost inst A) j tOpt by
    exact (isOptimalVerifyStrategy_iff inst (zeroedCost_nonneg inst A) j _).mpr
      ⟨hV_valid, le_antisymm (htOpt_iff.2 ▸ hle)
        (optVerifyCost_le inst (zeroedCost_nonneg inst A) j hV_valid)⟩
  have hblock : inst.blockSet j = Finset.univ.filter fun a ↦ inst.scoreClass a = j := by
    ext a
    simp [inst.mem_blockSet_iff]
  rw [verifyCost_eq_sum, verifyCost_eq_sum, hblock,
    Finset.sum_filter, sum_bitString_split A, Finset.sum_filter, sum_bitString_split A]
  refine Finset.sum_le_sum fun bA _ ↦ ?_
  have hwA_sum : weightOn A bA + zeroWeightOn A bA = inst.alphaLo j + inst.beta j := by
    rw [weightOn_add_zeroWeightOn, hAcard]
  let ρ := PartialAssignment.empty.assign A bA
  let sub := (afterPrefix A tOpt bA).prune ρ
  have hρ_free : ρ.free = Aᶜ := by
    simp [ρ, PartialAssignment.free_assign, PartialAssignment.free_empty,
      Finset.compl_eq_univ_sdiff]
  have hsub_q : ∀ x, sub.queries x ⊆ Aᶜ := fun x ↦
    hρ_free ▸ queries_prune_subset_free _ ρ x
  have hsub_eval : ∀ bR, sub.eval bR = tOpt.eval (A.piecewise bA bR) := by
    intro bR
    have hagA : ∀ i ∈ A, A.piecewise bA bR i = bA i :=
      fun i hi ↦ Finset.piecewise_eq_of_mem _ _ _ hi
    have hagρ : ρ.Agrees (A.piecewise bA bR) := by
      intro i b hi
      dsimp only [ρ] at hi
      by_cases hiA : i ∈ A
      · rw [PartialAssignment.assign_of_mem hiA] at hi
        rw [hagA i hiA]
        exact Option.some.inj hi
      · rw [PartialAssignment.assign_of_notMem hiA, PartialAssignment.empty_apply] at hi
        cases hi
    have heq_sub : sub.eval bR = sub.eval (A.piecewise bA bR) := by
      refine (DecisionTree.eval_eq_of_forall_mem_queries sub fun i hi ↦ ?_).symm
      exact Finset.piecewise_eq_of_notMem _ _ _ (Finset.mem_compl.mp (hsub_q bR hi))
    rw [heq_sub, DecisionTree.eval_prune_of_agrees _ ρ hagρ,
      eval_afterPrefix A tOpt hFirst hagA]
  have hsub_cost_le : ∀ bR, treeCost inst.cost sub bR ≤
      treeCost (zeroedCost inst A) tOpt (A.piecewise bA bR) := by
    intro bR
    have hagA : ∀ i ∈ A, A.piecewise bA bR i = bA i :=
      fun i hi ↦ Finset.piecewise_eq_of_mem _ _ _ hi
    have hagρ : ρ.Agrees (A.piecewise bA bR) := by
      intro i b hi
      dsimp only [ρ] at hi
      by_cases hiA : i ∈ A
      · rw [PartialAssignment.assign_of_mem hiA] at hi
        rw [hagA i hiA]
        exact Option.some.inj hi
      · rw [PartialAssignment.assign_of_notMem hiA, PartialAssignment.empty_apply] at hi
        cases hi
    have heq_c : treeCost inst.cost sub bR = treeCost inst.cost sub (A.piecewise bA bR) := by
      refine (treeCost_eq_of_eq_on_queries inst.cost sub fun i hi ↦ ?_).symm
      exact Finset.piecewise_eq_of_notMem _ _ _ (Finset.mem_compl.mp (hsub_q bR hi))
    calc treeCost inst.cost sub bR
        = treeCost inst.cost sub (A.piecewise bA bR) := heq_c
      _ = treeCost (zeroedCost inst A) sub (A.piecewise bA bR) :=
          (treeCost_eq_zeroedCost_of_queries_subset inst A sub _ (hsub_q _)).symm
      _ ≤ treeCost (zeroedCost inst A) (afterPrefix A tOpt bA) (A.piecewise bA bR) :=
          treeCost_prune_le_of_agrees (zeroedCost_nonneg inst A) _ ρ hagρ
      _ = treeCost (zeroedCost inst A) tOpt (A.piecewise bA bR) :=
          treeCost_afterPrefix_of_zero (zeroedCost inst A) A (fun i hi ↦ zeroedCost_of_mem inst hi)
            tOpt hFirst hagA
  have hlA_zero : (lA.map (zeroedCost inst A)).sum = 0 := by
    refine List.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact zeroedCost_of_mem inst (List.mem_toFinset.mpr hi)
  have hcnt1 : ∀ bR, countOnes lA (A.piecewise bA bR) = weightOn A bA :=
    countOnes_piecewise_eq_weightOn hlA_nd bA
  have hcnt0 : ∀ bR, countZeros lA (A.piecewise bA bR) = zeroWeightOn A bA :=
    countZeros_piecewise_eq_zeroWeightOn hlA_nd bA
  by_cases hboth : inst.alphaLo j ≤ weightOn A bA ∧ inst.beta j ≤ zeroWeightOn A bA
  · refine Finset.sum_le_sum fun bR _ ↦ ?_
    split_ifs
    · rw [treeCost_strategyVForList, hlA_zero, zero_add, hcnt1, hcnt0]
      simp only [hboth.1, hboth.2, and_self, ↓reduceIte, zero_mul]
      exact mul_nonneg (treeCost_nonneg (zeroedCost_nonneg inst A) tOpt _)
        (inst.realizationProb_nonneg _)
    · exact le_rfl
  · by_cases h1 : inst.alphaLo j ≤ weightOn A bA
    · have h2 : ¬inst.beta j ≤ zeroWeightOn A bA := fun h2 ↦ hboth ⟨h1, h2⟩
      let k0 := inst.beta j - zeroWeightOn A bA
      let π0 := (permP0 inst).filter (· ∉ lA)
      have hπ0_nd : π0.Nodup := (permP0_nodup inst).filter _
      have hπ0_eq : π0.toFinset = Aᶜ := by
        ext i; simp [π0, A, mem_permP0]
      have hπ0_pw : π0.Pairwise (fun x y ↦
          inst.cost x * (1 - inst.prob y) ≤ inst.cost y * (1 - inst.prob x)) :=
        ((pairwise_permP0 inst).filter _).imp fun h ↦ (relP0_iff_mul inst _ _).mp h
      have hsub_ver : VerifiesKZerosOn Aᶜ k0 sub := by
        refine verifiesKZerosOn_of_queries_eval hsub_q fun bR _ ↦ ?_
        rw [hsub_eval bR,
          (isVerifyingStrategy_iff_eval inst j tOpt).mp htOpt_iff.1 (A.piecewise bA bR)]
        simp only [decide_eq_decide, inst.scoreClass_eq_iff, weight_piecewise, zeroWeight_piecewise]
        omega
      have hk0_opt := kOfNZerosCost_seqKZerosTree_le inst.cost_nonneg inst.prob_nonneg
        inst.prob_le_one hπ0_nd hπ0_eq hπ0_pw k0 sub hsub_ver
      have hLHS : ∑ bR ∈ assignsOn Aᶜ,
          (if inst.scoreClass (A.piecewise bA bR) = j then
            treeCost (zeroedCost inst A) (strategyVForList inst j lA) (A.piecewise bA bR) *
              inst.realizationProb (A.piecewise bA bR)
          else 0) =
          probOn inst.prob A bA * kOfNZerosCost inst.cost inst.prob Aᶜ k0 (seqKZerosTree π0 k0)
            := by
        rw [kOfNZerosCost_eq_sum, Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun bR _ ↦ ?_
        have hcond : (inst.scoreClass (A.piecewise bA bR) = j) ↔ k0 ≤ zeroWeightOn Aᶜ bR := by
          rw [inst.scoreClass_eq_iff, weight_piecewise, zeroWeight_piecewise]
          omega
        simp only [hcond]
        split_ifs
        · rw [treeCost_strategyVForList, hlA_zero, zero_add, hcnt1, hcnt0,
            realizationProb_piecewise]
          simp only [h1, h2, and_false, ↓reduceIte]
          have hq_seq : (seqKZerosTree π0 k0).queries (A.piecewise bA bR) ⊆ Aᶜ :=
            hπ0_eq ▸ queries_seqKZerosTree_subset π0 k0 _
          rw [treeCost_eq_zeroedCost_of_queries_subset inst A _ _ hq_seq]
          have heq_bR : treeCost inst.cost (seqKZerosTree π0 k0) (A.piecewise bA bR) =
              treeCost inst.cost (seqKZerosTree π0 k0) bR := by
            refine treeCost_eq_of_eq_on_queries inst.cost _ fun i hi ↦ ?_
            exact Finset.piecewise_eq_of_notMem _ _ _
              (Finset.mem_compl.mp (hπ0_eq ▸ queries_seqKZerosTree_subset π0 k0 bR hi))
          rw [heq_bR]
          ring
        · ring
      have hRHS : probOn inst.prob A bA * kOfNZerosCost inst.cost inst.prob Aᶜ k0 sub ≤
          ∑ bR ∈ assignsOn Aᶜ,
            if inst.scoreClass (A.piecewise bA bR) = j then
              treeCost (zeroedCost inst A) tOpt (A.piecewise bA bR) *
                inst.realizationProb (A.piecewise bA bR)
            else 0 := by
        rw [kOfNZerosCost_eq_sum, Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_le_sum fun bR _ ↦ ?_
        have hcond : (inst.scoreClass (A.piecewise bA bR) = j) ↔ k0 ≤ zeroWeightOn Aᶜ bR := by
          rw [inst.scoreClass_eq_iff, weight_piecewise, zeroWeight_piecewise]
          omega
        simp only [hcond]
        split_ifs
        · rw [realizationProb_piecewise]
          have hpA := probOn_nonneg inst.prob_nonneg inst.prob_le_one A bA
          have hpR := probOn_nonneg inst.prob_nonneg inst.prob_le_one Aᶜ bR
          have hmul := mul_le_mul_of_nonneg_right (hsub_cost_le bR) (mul_nonneg hpA hpR)
          calc probOn inst.prob A bA * (treeCost inst.cost sub bR * probOn inst.prob Aᶜ bR)
              = treeCost inst.cost sub bR * (probOn inst.prob A bA * probOn inst.prob Aᶜ bR) := by
                ring
            _ ≤ treeCost (zeroedCost inst A) tOpt (A.piecewise bA bR) *
                  (probOn inst.prob A bA * probOn inst.prob Aᶜ bR) := hmul
        · simp
      calc ∑ bR ∈ assignsOn Aᶜ,
            (if inst.scoreClass (A.piecewise bA bR) = j then
              treeCost (zeroedCost inst A) (strategyVForList inst j lA) (A.piecewise bA bR) *
                inst.realizationProb (A.piecewise bA bR)
            else 0)
          = probOn inst.prob A bA * kOfNZerosCost inst.cost inst.prob Aᶜ k0 (seqKZerosTree π0 k0) :=
            hLHS
        _ ≤ probOn inst.prob A bA * kOfNZerosCost inst.cost inst.prob Aᶜ k0 sub :=
            mul_le_mul_of_nonneg_left hk0_opt (probOn_nonneg inst.prob_nonneg inst.prob_le_one A bA)
        _ ≤ _ := hRHS
    · let k1 := inst.alphaLo j - weightOn A bA
      let π1 := (permP1 inst).filter (· ∉ lA)
      have hπ1_nd : π1.Nodup := (permP1_nodup inst).filter _
      have hπ1_eq : π1.toFinset = Aᶜ := by
        ext i; simp [π1, A, mem_permP1]
      have hπ1_pw : π1.Pairwise (fun x y ↦
          inst.cost x * inst.prob y ≤ inst.cost y * inst.prob x) :=
        ((pairwise_permP1 inst).filter _).imp fun h ↦ (relP1_iff_mul inst _ _).mp h
      have hsub_ver : VerifiesKOnesOn Aᶜ k1 sub := by
        refine verifiesKOnesOn_of_queries_eval hsub_q fun bR _ ↦ ?_
        rw [hsub_eval bR,
          (isVerifyingStrategy_iff_eval inst j tOpt).mp htOpt_iff.1 (A.piecewise bA bR)]
        simp only [decide_eq_decide, inst.scoreClass_eq_iff, weight_piecewise, zeroWeight_piecewise]
        omega
      have hk1_opt := kOfNCost_seqKOnesTree_le inst.cost_nonneg inst.prob_nonneg inst.prob_le_one
        Aᶜ.card Aᶜ rfl π1 hπ1_nd hπ1_eq hπ1_pw k1 sub hsub_ver
      have hLHS : ∑ bR ∈ assignsOn Aᶜ,
          (if inst.scoreClass (A.piecewise bA bR) = j then
            treeCost (zeroedCost inst A) (strategyVForList inst j lA) (A.piecewise bA bR) *
              inst.realizationProb (A.piecewise bA bR)
          else 0) =
          probOn inst.prob A bA * kOfNCost inst.cost inst.prob Aᶜ k1 (seqKOnesTree π1 k1) := by
        rw [kOfNCost_eq_sum, Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun bR _ ↦ ?_
        have hcond : (inst.scoreClass (A.piecewise bA bR) = j) ↔ k1 ≤ weightOn Aᶜ bR := by
          rw [inst.scoreClass_eq_iff, weight_piecewise, zeroWeight_piecewise]
          omega
        simp only [hcond]
        split_ifs
        · rw [treeCost_strategyVForList, hlA_zero, zero_add, hcnt1, hcnt0,
            realizationProb_piecewise]
          simp only [h1, false_and, ↓reduceIte]
          have hq_seq : (seqKOnesTree π1 k1).queries (A.piecewise bA bR) ⊆ Aᶜ :=
            hπ1_eq ▸ queries_seqKOnesTree_subset π1 k1 _
          rw [treeCost_eq_zeroedCost_of_queries_subset inst A _ _ hq_seq]
          have heq_bR : treeCost inst.cost (seqKOnesTree π1 k1) (A.piecewise bA bR) =
              treeCost inst.cost (seqKOnesTree π1 k1) bR := by
            refine treeCost_eq_of_eq_on_queries inst.cost _ fun i hi ↦ ?_
            exact Finset.piecewise_eq_of_notMem _ _ _
              (Finset.mem_compl.mp (hπ1_eq ▸ queries_seqKOnesTree_subset π1 k1 bR hi))
          rw [heq_bR]
          ring
        · ring
      have hRHS : probOn inst.prob A bA * kOfNCost inst.cost inst.prob Aᶜ k1 sub ≤
          ∑ bR ∈ assignsOn Aᶜ,
            if inst.scoreClass (A.piecewise bA bR) = j then
              treeCost (zeroedCost inst A) tOpt (A.piecewise bA bR) *
                inst.realizationProb (A.piecewise bA bR)
            else 0 := by
        rw [kOfNCost_eq_sum, Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_le_sum fun bR _ ↦ ?_
        have hcond : (inst.scoreClass (A.piecewise bA bR) = j) ↔ k1 ≤ weightOn Aᶜ bR := by
          rw [inst.scoreClass_eq_iff, weight_piecewise, zeroWeight_piecewise]
          omega
        simp only [hcond]
        split_ifs
        · rw [realizationProb_piecewise]
          have hpA := probOn_nonneg inst.prob_nonneg inst.prob_le_one A bA
          have hpR := probOn_nonneg inst.prob_nonneg inst.prob_le_one Aᶜ bR
          have hmul := mul_le_mul_of_nonneg_right (hsub_cost_le bR) (mul_nonneg hpA hpR)
          calc probOn inst.prob A bA * (treeCost inst.cost sub bR * probOn inst.prob Aᶜ bR)
              = treeCost inst.cost sub bR * (probOn inst.prob A bA * probOn inst.prob Aᶜ bR) := by
                ring
            _ ≤ treeCost (zeroedCost inst A) tOpt (A.piecewise bA bR) *
                  (probOn inst.prob A bA * probOn inst.prob Aᶜ bR) := hmul
        · simp
      calc ∑ bR ∈ assignsOn Aᶜ,
            (if inst.scoreClass (A.piecewise bA bR) = j then
              treeCost (zeroedCost inst A) (strategyVForList inst j lA) (A.piecewise bA bR) *
                inst.realizationProb (A.piecewise bA bR)
            else 0)
          = probOn inst.prob A bA * kOfNCost inst.cost inst.prob Aᶜ k1 (seqKOnesTree π1 k1) :=
            hLHS
        _ ≤ probOn inst.prob A bA * kOfNCost inst.cost inst.prob Aᶜ k1 sub :=
            mul_le_mul_of_nonneg_left hk1_opt (probOn_nonneg inst.prob_nonneg inst.prob_le_one A bA)
        _ ≤ _ := hRHS

/-- **Lemma 4** (`lemma:vi-optimal`, `arXiv:2212.02370`): `V_j` is an optimal verification strategy
for the modified problem with cost vector `c'`. -/
theorem isOptimalVerifyStrategy_strategyV_zeroedCost (j : Fin B) :
    IsOptimalVerifyStrategy inst (zeroedCost inst (phaseOneSet inst j)) j (strategyV inst j) :=
  isOptimalVerifyStrategy_strategyVForList_zeroedCost inst j (phaseOneList_nodup inst j)
    (phaseOneList_length inst j)

/-- Phase-1 / Phase-2 verification cost identity for `strategyVForList`:
`E_j(V) = E_j'(V) + Pr[M_j] * ∑_{i ∈ lA} c_i`. -/
theorem verifyCost_strategyVForList_eq_zeroed_add (j : Fin B) {lA : List (Fin n)}
    (hlA_nd : lA.Nodup) :
    verifyCost inst inst.cost j (strategyVForList inst j lA) =
      verifyCost inst (zeroedCost inst lA.toFinset) j (strategyVForList inst j lA) +
        (∑ a ∈ inst.blockSet j, inst.realizationProb a) * (∑ i ∈ lA.toFinset, inst.cost i) := by
  rw [verifyCost_eq_sum, verifyCost_eq_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hsum_lA : (lA.map inst.cost).sum = ∑ i ∈ lA.toFinset, inst.cost i := by
    rw [List.sum_toFinset _ hlA_nd]
  have hzero_lA : (lA.map (zeroedCost inst lA.toFinset)).sum = 0 := by
    refine List.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact zeroedCost_of_mem inst (List.mem_toFinset.mpr hi)
  have hcost_eq : treeCost inst.cost (strategyVForList inst j lA) a =
      treeCost (zeroedCost inst lA.toFinset) (strategyVForList inst j lA) a +
        ∑ i ∈ lA.toFinset, inst.cost i := by
    rw [treeCost_strategyVForList, treeCost_strategyVForList, hsum_lA, hzero_lA, zero_add]
    split_ifs
    · ring
    · have hq : (seqKZerosTree ((permP0 inst).filter (· ∉ lA))
          (inst.beta j - countZeros lA a)).queries a ⊆ lA.toFinsetᶜ := by
        refine Finset.Subset.trans (queries_seqKZerosTree_subset _ _ _) ?_
        intro i hi
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hi
        exact Finset.mem_compl.mpr (by simpa using hi.2)
      rw [treeCost_eq_zeroedCost_of_queries_subset inst lA.toFinset _ a hq]
      ring
    · have hq : (seqKOnesTree ((permP1 inst).filter (· ∉ lA))
          (inst.alphaLo j - countOnes lA a)).queries a ⊆ lA.toFinsetᶜ := by
        refine Finset.Subset.trans (queries_seqKOnesTree_subset _ _ _) ?_
        intro i hi
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hi
        exact Finset.mem_compl.mpr (by simpa using hi.2)
      rw [treeCost_eq_zeroedCost_of_queries_subset inst lA.toFinset _ a hq]
      ring
  rw [hcost_eq]
  ring

/-- Phase-2 expected cost of `strategyVForList` (i.e., cost under `zeroedCost inst lA.toFinset`)
is at most `E_j(OPT_j)` for any duplicate-free phase-1 list `lA` of length `α_j + β_j`. -/
theorem verifyCost_strategyVForList_zeroedCost_le_opt (j : Fin B) {lA : List (Fin n)}
    (hlA_nd : lA.Nodup) (hlA_len : lA.length = inst.alphaLo j + inst.beta j) :
    verifyCost inst (zeroedCost inst lA.toFinset) j (strategyVForList inst j lA) ≤
      optVerifyCost inst inst.cost j := by
  have hopt := isOptimalVerifyStrategy_strategyVForList_zeroedCost inst j hlA_nd hlA_len
  have heq := (isOptimalVerifyStrategy_iff inst (zeroedCost_nonneg inst lA.toFinset) j _).mp hopt
  rw [heq.2]
  exact optVerifyCost_zeroedCost_le_of_set inst lA.toFinset j

/-- **Lemma 1** (`lemma:2-approx-verification`, `arXiv:2212.02370`):
Strategy `V_j` is a 2-approximation verification strategy for verifying block `j`, i.e.
`E_j(V_j) ≤ 2 * E_j(OPT_j)`. -/
theorem verifyCost_strategyV_le_two_mul_opt (j : Fin B) :
    verifyCost inst inst.cost j (strategyV inst j) ≤ 2 * optVerifyCost inst inst.cost j := by
  have hdecomp := verifyCost_strategyVForList_eq_zeroed_add inst j (phaseOneList_nodup inst j)
  have hphase2 := verifyCost_strategyVForList_zeroedCost_le_opt inst j
    (phaseOneList_nodup inst j) (phaseOneList_length inst j)
  have hphase1 := blockProb_mul_sum_phaseOneSet_le_opt inst j
  have hset : (phaseOneList inst j).toFinset = phaseOneSet inst j := rfl
  rw [hset] at hdecomp hphase2
  change verifyCost inst inst.cost j (strategyVForList inst j (phaseOneList inst j)) ≤ _
  rw [hdecomp]
  linarith

end StrategyVAndLemmas

end Papers.arxiv_2212_02370
