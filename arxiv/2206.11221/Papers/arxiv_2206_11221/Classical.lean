module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongzhen Xu, Shihao Zhang, Lvzhou Li,
   "Quantum algorithm for learning secret strings and its experimental demonstration",
   arXiv:2206.11221, https://arxiv.org/abs/2206.11221, DOI:
   https://doi.org/10.1016/j.physa.2022.128372. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11221.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log

import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Classical Deterministic Algorithm and Query Complexity Bounds (Section 2.2)

This module formalizes Section 2.2 of Xu, Zhang, and Li (`arXiv:2206.11221`), including:

* Algorithm 1: an optimal classical deterministic algorithm learning any `n`-bit
  secret string in exactly `n` queries, formalized both iteratively (`classicalAlgo`) and as an
  explicit binary decision tree (`classicalLearnTree`).
* Knuth's minimum external path length (EPL) bound for binary decision trees (lines 160–161,
  citing Knuth, *TAOCP* Vol. 3, pp. 192–193), together with Kraft's inequality for decision trees.
* Theorem 1: classical deterministic algorithms achieve and require `n`
  queries in both the worst case and the average case.

## Main definitions

* `Papers.arxiv_2206_11221.classicalAlgo`: iterative implementation of Algorithm 1.
* `Papers.arxiv_2206_11221.classicalLearnTree`: binary decision tree of Algorithm 1.

## Main results

* `Papers.arxiv_2206_11221.classicalLearnTree_learns`: correctness of Algorithm 1.
* `Papers.arxiv_2206_11221.externalPathLength_ge_knuth`: Knuth's exact minimum EPL bound
  `N (log_2 N + 1 + γ - 2^γ)`.
* `Papers.arxiv_2206_11221.theorem1_upper`: Theorem 1(1), optimal `n`-query algorithm.
* `Papers.arxiv_2206_11221.theorem1_lower_worst`: Theorem 1(2), worst-case lower bound `≥ n`.
* `Papers.arxiv_2206_11221.theorem1_lower_avg`: Theorem 1(2), average-case lower bound `≥ n`.
* `Papers.arxiv_2206_11221.theorem1`: full statement of Theorem 1.
-/

public section

namespace Papers.arxiv_2206_11221

open Cslib Finset

/-! ### Algorithm 1: Optimal classical deterministic algorithm -/

/-- Iterative implementation of Algorithm 1: initialize `x ← 0^n`, then for
`q = 0, ..., n - 1` query `oracle (x, q)` and flip bit `q` if the answer is `false` (`0`). -/
def classicalAlgo {n : ℕ} (oracle : BitString n × Fin n → Bool) : BitString n :=
  Fin.foldl n
    (fun x q ↦ if oracle (x, q) = false then Function.update x q (!(x q)) else x)
    (fun _ ↦ false)

/-- Recursive auxiliary builder for the binary decision tree corresponding to Algorithm 1,
starting from step index `k` with current candidate string `x`. -/
def classicalLearnTreeAux {n : ℕ} (k : ℕ) (x : BitString n) :
    DecisionTree (BitString n × Fin n) (BitString n) :=
  if hlt : k < n then
    let q : Fin n := ⟨k, hlt⟩
    DecisionTree.node (x, q)
      (classicalLearnTreeAux (k + 1) (Function.update x q (!(x q))))
      (classicalLearnTreeAux (k + 1) x)
  else
    DecisionTree.leaf x
termination_by n - k

/-- The binary decision tree representing Algorithm 1 for `n`-bit strings. -/
def classicalLearnTree (n : ℕ) : DecisionTree (BitString n × Fin n) (BitString n) :=
  classicalLearnTreeAux 0 (fun _ ↦ false)

private theorem eval_classicalLearnTreeAux_step {n : ℕ}
    (oracle : BitString n × Fin n → Bool) (m k : ℕ) (hmk : k + m = n) (x : BitString n) :
    (classicalLearnTreeAux k x).eval oracle =
      Fin.foldl m
        (fun acc i ↦
          let q : Fin n := ⟨k + i.val, by omega⟩
          if oracle (acc, q) = false then Function.update acc q (!(acc q)) else acc)
        x := by
  induction m generalizing k x with
  | zero =>
    have hnot : ¬ k < n := by omega
    rw [classicalLearnTreeAux, dite_eq_right hnot, DecisionTree.eval_leaf, Fin.foldl_zero]
  | succ m ih =>
    have hlt : k < n := by omega
    rw [classicalLearnTreeAux, dite_eq_left hlt, DecisionTree.eval_node, Fin.foldl_succ]
    have hmk' : (k + 1) + m = n := by omega
    cases hq : oracle (x, ⟨k, hlt⟩)
    · simp only [Bool.cond_false]
      rw [ih (k + 1) hmk' (Function.update x ⟨k, hlt⟩ (!(x ⟨k, hlt⟩)))]
      congr 1
      · funext acc i
        have hidx : (⟨k + 1 + i.val, by omega⟩ : Fin n) = ⟨k + (i.succ).val, by omega⟩ := by
          ext; simp; omega
        simp [hidx]
      · simp [hq]
    · simp only [Bool.cond_true]
      rw [ih (k + 1) hmk' x]
      congr 1
      · funext acc i
        have hidx : (⟨k + 1 + i.val, by omega⟩ : Fin n) = ⟨k + (i.succ).val, by omega⟩ := by
          ext; simp; omega
        simp [hidx]
      · simp [hq]

/-- Evaluating `classicalLearnTree n` on any oracle coincides with the iterative `classicalAlgo`. -/
theorem eval_classicalLearnTree_eq_classicalAlgo {n : ℕ}
    (oracle : BitString n × Fin n → Bool) :
    (classicalLearnTree n).eval oracle = classicalAlgo oracle := by
  unfold classicalLearnTree classicalAlgo
  rw [eval_classicalLearnTreeAux_step oracle n 0 (Nat.zero_add n)]
  congr 1
  funext acc i
  simp

private theorem eval_classicalLearnTreeAux_correct {n : ℕ} (s : BitString n)
    (m k : ℕ) (hmk : k + m = n) (x : BitString n)
    (hpre : ∀ j : Fin n, j.val < k → x j = s j) :
    (classicalLearnTreeAux k x).eval (lcpOracle s) = s := by
  induction m generalizing k x with
  | zero =>
    have hnot : ¬ k < n := by omega
    rw [classicalLearnTreeAux, dite_eq_right hnot, DecisionTree.eval_leaf]
    funext j
    exact hpre j (by omega)
  | succ m ih =>
    have hlt : k < n := by omega
    let q : Fin n := ⟨k, hlt⟩
    rw [classicalLearnTreeAux, dite_eq_left hlt, DecisionTree.eval_node]
    have hmk' : (k + 1) + m = n := by omega
    cases hq : lcpOracle s (x, q)
    · simp only [Bool.cond_false]
      have hle : lcp s x ≤ k := (lcpOracle_eq_false_iff s x q).mp hq
      have hne : x q ≠ s q := by
        intro heq
        have hgt : k < lcp s x := by
          rw [lt_lcp_iff]
          refine ⟨hlt, fun j hj ↦ ?_⟩
          rcases lt_or_eq_of_le hj with hjl | hje
          · exact hpre j hjl
          · have : j = q := Fin.ext hje
            rw [this, heq]
        omega
      refine ih (k + 1) hmk' (Function.update x q (!(x q))) (fun j hj ↦ ?_)
      by_cases hjq : j = q
      · subst hjq
        simp only [Function.update_self]
        cases hx : x q <;> cases hs : s q <;> simp_all
      · rw [Function.update_of_ne hjq]
        exact hpre j (by have : j.val ≠ k := fun h ↦ hjq (Fin.ext h); omega)
    · simp only [Bool.cond_true]
      have hagree : ∀ j : Fin n, j.val ≤ k → x j = s j :=
        (lcpOracle_eq_true_iff_forall s x q).mp hq
      refine ih (k + 1) hmk' x (fun j hj ↦ hagree j (by omega))

/-- Algorithm 1 (`classicalLearnTree n`) learns every `n`-bit secret string `s`. -/
theorem classicalLearnTree_learns (n : ℕ) : LearnsSecret (classicalLearnTree n) :=
  learnsSecret_iff.mpr fun s ↦
    eval_classicalLearnTreeAux_correct s n 0 (Nat.zero_add n) (fun _ ↦ false)
      (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))

/-- Iterative Algorithm 1 (`classicalAlgo`) recovers every `n`-bit secret string `s`. -/
theorem classicalAlgo_correct {n : ℕ} (s : BitString n) :
    classicalAlgo (lcpOracle s) = s := by
  rw [← eval_classicalLearnTree_eq_classicalAlgo]
  exact (classicalLearnTree_learns n).eval_eq s

private theorem depth_classicalLearnTreeAux {n : ℕ} (m k : ℕ) (hmk : k + m = n)
    (x : BitString n) :
    (classicalLearnTreeAux k x).depth = m := by
  induction m generalizing k x with
  | zero =>
    have hnot : ¬ k < n := by omega
    rw [classicalLearnTreeAux, dite_eq_right hnot, DecisionTree.depth_leaf]
  | succ m ih =>
    have hlt : k < n := by omega
    rw [classicalLearnTreeAux, dite_eq_left hlt, DecisionTree.depth_node]
    have hmk' : (k + 1) + m = n := by omega
    rw [ih (k + 1) hmk' _, ih (k + 1) hmk' _, max_self]

/-- The decision tree of Algorithm 1 has exact depth `n`. -/
@[simp] theorem depth_classicalLearnTree (n : ℕ) : (classicalLearnTree n).depth = n :=
  depth_classicalLearnTreeAux n 0 (Nat.zero_add n) _

private theorem cost_classicalLearnTreeAux {n : ℕ} (m k : ℕ) (hmk : k + m = n)
    (x : BitString n) (oracle : BitString n × Fin n → Bool) :
    (classicalLearnTreeAux k x).cost oracle = m := by
  induction m generalizing k x with
  | zero =>
    have hnot : ¬ k < n := by omega
    rw [classicalLearnTreeAux, dite_eq_right hnot, DecisionTree.cost_leaf]
  | succ m ih =>
    have hlt : k < n := by omega
    rw [classicalLearnTreeAux, dite_eq_left hlt, DecisionTree.cost_node]
    have hmk' : (k + 1) + m = n := by omega
    cases oracle (x, ⟨k, hlt⟩)
    · simp only [Bool.cond_false]
      rw [ih (k + 1) hmk' _]
    · simp only [Bool.cond_true]
      rw [ih (k + 1) hmk' _]

/-- On every oracle (and in particular every secret `s`), Algorithm 1 makes exactly `n` queries. -/
@[simp] theorem cost_classicalLearnTree (n : ℕ) (oracle : BitString n × Fin n → Bool) :
    (classicalLearnTree n).cost oracle = n :=
  cost_classicalLearnTreeAux n 0 (Nat.zero_add n) _ oracle

private theorem leafCount_classicalLearnTreeAux {n : ℕ} (m k : ℕ) (hmk : k + m = n)
    (x : BitString n) :
    (classicalLearnTreeAux k x).leafCount = 2 ^ m := by
  induction m generalizing k x with
  | zero =>
    have hnot : ¬ k < n := by omega
    rw [classicalLearnTreeAux, dite_eq_right hnot]
    rfl
  | succ m ih =>
    have hlt : k < n := by omega
    rw [classicalLearnTreeAux, dite_eq_left hlt]
    have hmk' : (k + 1) + m = n := by omega
    change (classicalLearnTreeAux (k + 1) _).leafCount +
        (classicalLearnTreeAux (k + 1) _).leafCount = 2 ^ (m + 1)
    rw [ih (k + 1) hmk' _, ih (k + 1) hmk' _]
    ring

/-- The decision tree of Algorithm 1 has `2^n` leaves. -/
@[simp] theorem leafCount_classicalLearnTree (n : ℕ) :
    (classicalLearnTree n).leafCount = 2 ^ n :=
  leafCount_classicalLearnTreeAux n 0 (Nat.zero_add n) _

/-- The average-case query complexity of Algorithm 1 is exactly `n`. -/
@[simp] theorem avgQueries_classicalLearnTree (n : ℕ) :
    avgQueries (classicalLearnTree n) = (n : ℝ) :=
  avgQueries_eq_of_const fun s ↦ cost_classicalLearnTree n (lcpOracle s)

/-! ### External path length, Kraft's inequality, and Knuth's bound -/

/-- Exact integer minimum external path length (EPL) bound for any binary decision tree `t` and
any integer `q : ℕ`: `t.leafCount * (q + 1) ≤ externalPathLength t + 2 ^ q`. -/
theorem leafCount_mul_le_externalPathLength_add_pow {ι β : Type*}
    (t : DecisionTree ι β) (q : ℕ) :
    t.leafCount * (q + 1) ≤ externalPathLength t + 2 ^ q := by
  induction t generalizing q with
  | leaf b =>
    rw [externalPathLength_leaf]
    have hleaf : (DecisionTree.leaf b : DecisionTree ι β).leafCount = 1 := rfl
    rw [hleaf]
    have hlt : q < 2 ^ q := Nat.lt_two_pow_self
    omega
  | node i t₀ t₁ ih₀ ih₁ =>
    rw [externalPathLength_node]
    have hleaf : (DecisionTree.node i t₀ t₁).leafCount = t₀.leafCount + t₁.leafCount := rfl
    rw [hleaf]
    cases q with
    | zero => omega
    | succ r =>
      have h0 := ih₀ r
      have h1 := ih₁ r
      have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
      linarith

/-- **Knuth's External Path Length (EPL) Theorem** (`arXiv:2206.11221`, lines 160–161;
Knuth, *TAOCP* Vol. 3, pp. 192–193): for any binary decision tree `t` with `N = t.leafCount`
leaves and `γ = ⌈log_2 N⌉ - log_2 N`, we have `0 ≤ γ < 1`,
`EPL(t) ≥ N (log_2 N + 1 + γ - 2^γ)`, and average leaf depth `≥ log_2 N + 1 + γ - 2^γ`. -/
theorem externalPathLength_ge_knuth {ι β : Type*} (t : DecisionTree ι β) :
    let N : ℝ := (t.leafCount : ℝ)
    let γ : ℝ := (Nat.clog 2 t.leafCount : ℝ) - Real.logb 2 N
    (0 ≤ γ ∧ γ < 1) ∧
    N * (Real.logb 2 N + 1 + γ - (2 : ℝ) ^ γ) ≤ (externalPathLength t : ℝ) ∧
    Real.logb 2 N + 1 + γ - (2 : ℝ) ^ γ ≤ avgLeafDepth t := by
  intro N γ
  have hNpos_nat : 0 < t.leafCount := t.leafCount_pos
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos_nat
  set q : ℕ := Nat.clog 2 t.leafCount
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h2gt1 : (1 : ℝ) < 2 := by norm_num
  have hle_pow : t.leafCount ≤ 2 ^ q := Nat.le_pow_clog (by norm_num) t.leafCount
  have hle_powR : N ≤ (2 : ℝ) ^ q := by
    have h : (t.leafCount : ℝ) ≤ ((2 ^ q : ℕ) : ℝ) := Nat.cast_le.mpr hle_pow
    simpa only [N, Nat.cast_pow, Nat.cast_ofNat] using h
  have hlog_le : Real.logb 2 N ≤ (q : ℝ) := by
    rw [Real.logb_le_iff_le_rpow h2gt1 hNpos, Real.rpow_natCast]
    exact hle_powR
  have hγ_nonneg : 0 ≤ γ := sub_nonneg.mpr hlog_le
  have hγ_lt_one : γ < 1 := by
    by_cases hq0 : q = 0
    · have hN1 : t.leafCount = 1 := by
        have : t.leafCount ≤ 2 ^ 0 := hq0 ▸ hle_pow
        omega
      have hN1R : N = 1 := by simp [N, hN1]
      have hγ0 : γ = 0 := by simp [γ, q, hq0, hN1R]
      linarith
    · have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
      have hgt1 : 1 < t.leafCount := by
        by_contra hle1
        have hN1 : t.leafCount = 1 := by omega
        have : q = 0 := by simp [q, hN1]
        exact hq0 this
      have hlt_pow : 2 ^ (q - 1) < t.leafCount :=
        Nat.pow_pred_clog_lt_self (b := 2) hgt1
      have hlt_powR : (2 : ℝ) ^ (q - 1) < N := by
        have h : ((2 ^ (q - 1) : ℕ) : ℝ) < (t.leafCount : ℝ) := Nat.cast_lt.mpr hlt_pow
        simpa only [N, Nat.cast_pow, Nat.cast_ofNat] using h
      have hq1_lt : ((q - 1 : ℕ) : ℝ) < Real.logb 2 N := by
        rw [Real.lt_logb_iff_rpow_lt h2gt1 hNpos, Real.rpow_natCast]
        exact hlt_powR
      have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.cast_sub hqpos, Nat.cast_one]
      have : (q : ℝ) - 1 < Real.logb 2 N := hcast ▸ hq1_lt
      linarith
  have h2rpow : (2 : ℝ) ^ γ = (2 : ℝ) ^ q / N := by
    have hsplit : γ = (q : ℝ) - Real.logb 2 N := rfl
    rw [hsplit, Real.rpow_sub h2pos, Real.rpow_natCast, Real.rpow_logb h2pos (by norm_num) hNpos]
  have hknuth_eq :
      N * (Real.logb 2 N + 1 + γ - (2 : ℝ) ^ γ) = N * ((q : ℝ) + 1) - (2 : ℝ) ^ q := by
    rw [h2rpow]
    have hsum : Real.logb 2 N + 1 + γ = (q : ℝ) + 1 := by
      dsimp only [γ]
      ring
    rw [hsum]
    field_simp [hNpos.ne']
  have hEPL_nat := leafCount_mul_le_externalPathLength_add_pow t q
  have hEPL_real : N * ((q : ℝ) + 1) ≤ (externalPathLength t : ℝ) + (2 : ℝ) ^ q := by
    have h : ((t.leafCount * (q + 1) : ℕ) : ℝ) ≤ ((externalPathLength t + 2 ^ q : ℕ) : ℝ) :=
      Nat.cast_le.mpr hEPL_nat
    simpa only [N, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using h
  have hEPL_bound : N * (Real.logb 2 N + 1 + γ - (2 : ℝ) ^ γ) ≤ (externalPathLength t : ℝ) := by
    rw [hknuth_eq]
    linarith
  refine ⟨⟨hγ_nonneg, hγ_lt_one⟩, hEPL_bound, ?_⟩
  rw [le_avgLeafDepth_iff]
  rw [mul_comm]
  exact hEPL_bound

/-- Kraft's inequality for any binary decision tree `t` on a finite set `S` of inputs whose
evaluations `t.eval (g a)` are pairwise distinct. -/
theorem kraft_sum_le_one_of_injOn {α ι β : Type*}
    (t : DecisionTree ι β) (S : Finset α) (g : α → ι → Bool)
    (hinj : Set.InjOn (fun a ↦ t.eval (g a)) (S : Set α)) :
    ∑ a ∈ S, ((2 : ℝ) ^ (t.cost (g a)))⁻¹ ≤ 1 := by
  classical
  induction t generalizing S with
  | leaf b =>
    have hcard : S.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha c hc ↦ ?_
      exact hinj ha hc (by simp [DecisionTree.eval_leaf])
    simp only [DecisionTree.cost_leaf, pow_zero, inv_one, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hcard
  | node i t₀ t₁ ih₀ ih₁ =>
    let S₀ := S.filter (fun a ↦ g a i = false)
    let S₁ := S.filter (fun a ↦ g a i = true)
    have hdisj : Disjoint S₀ S₁ := by
      rw [Finset.disjoint_filter]
      intro a _ h0 h1
      simp [h0] at h1
    have hunion : S = S₀ ∪ S₁ := by
      ext a
      simp only [S₀, S₁, mem_union, mem_filter]
      cases g a i <;> simp
    have hinj₀ : Set.InjOn (fun a ↦ t₀.eval (g a)) (S₀ : Set α) := by
      intro a ha c hc heq
      have ha' := mem_filter.mp ha
      have hc' := mem_filter.mp hc
      apply hinj ha'.1 hc'.1
      simp only [DecisionTree.eval_node, ha'.2, hc'.2, Bool.cond_false]
      exact heq
    have hinj₁ : Set.InjOn (fun a ↦ t₁.eval (g a)) (S₁ : Set α) := by
      intro a ha c hc heq
      have ha' := mem_filter.mp ha
      have hc' := mem_filter.mp hc
      apply hinj ha'.1 hc'.1
      simp only [DecisionTree.eval_node, ha'.2, hc'.2, Bool.cond_true]
      exact heq
    rw [hunion, Finset.sum_union hdisj]
    have hsum₀ : ∑ a ∈ S₀, ((2 : ℝ) ^ ((DecisionTree.node i t₀ t₁).cost (g a)))⁻¹ =
        (2 : ℝ)⁻¹ * ∑ a ∈ S₀, ((2 : ℝ) ^ (t₀.cost (g a)))⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hfa : g a i = false := (mem_filter.mp ha).2
      rw [DecisionTree.cost_node, hfa, Bool.cond_false, pow_succ', mul_inv]
    have hsum₁ : ∑ a ∈ S₁, ((2 : ℝ) ^ ((DecisionTree.node i t₀ t₁).cost (g a)))⁻¹ =
        (2 : ℝ)⁻¹ * ∑ a ∈ S₁, ((2 : ℝ) ^ (t₁.cost (g a)))⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hta : g a i = true := (mem_filter.mp ha).2
      rw [DecisionTree.cost_node, hta, Bool.cond_true, pow_succ', mul_inv]
    rw [hsum₀, hsum₁]
    have h0 := ih₀ S₀ hinj₀
    have h1 := ih₁ S₁ hinj₁
    linarith

private theorem nat_add_two_pow_inv_ge (d q : ℕ) :
    (q : ℝ) + 1 ≤ (d : ℝ) + (2 : ℝ) ^ q * ((2 : ℝ) ^ d)⁻¹ := by
  by_cases h : q ≤ d
  · rcases eq_or_lt_of_le h with rfl | hlt
    · have hne : (2 : ℝ) ^ q ≠ 0 := by positivity
      rw [mul_inv_cancel₀ hne]
    · have h1 : (q : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hlt
      have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ q * ((2 : ℝ) ^ d)⁻¹ := by positivity
      linarith
  · push Not at h
    set m : ℕ := q - d
    have hq : q = d + m := by omega
    have hm : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
    have hpow : (2 : ℝ) ^ q * ((2 : ℝ) ^ d)⁻¹ = (2 : ℝ) ^ m := by
      rw [hq, pow_add]
      have hne : (2 : ℝ) ^ d ≠ 0 := by positivity
      field_simp [hne]
    rw [hpow]
    have hmr : (m : ℝ) + 1 ≤ (2 : ℝ) ^ m := by exact_mod_cast hm
    have hqr : (q : ℝ) = (d : ℝ) + (m : ℝ) := by exact_mod_cast hq
    linarith

/-- Sum of query counts over any finite set `S` of inputs distinguished by `t`: for every `q : ℕ`,
`S.card * (q + 1) ≤ (∑ a ∈ S, t.cost (g a)) + 2 ^ q`. -/
theorem sum_cost_ge_of_injOn {α ι β : Type*}
    (t : DecisionTree ι β) (S : Finset α) (g : α → ι → Bool)
    (hinj : Set.InjOn (fun a ↦ t.eval (g a)) (S : Set α)) (q : ℕ) :
    S.card * (q + 1) ≤ (∑ a ∈ S, t.cost (g a)) + 2 ^ q := by
  have hkraft := kraft_sum_le_one_of_injOn t S g hinj
  have hsum :
      ∑ a ∈ S, ((q : ℝ) + 1) ≤
        ∑ a ∈ S, ((t.cost (g a) : ℝ) + (2 : ℝ) ^ q * ((2 : ℝ) ^ (t.cost (g a)))⁻¹) :=
    Finset.sum_le_sum fun a _ ↦ nat_add_two_pow_inv_ge (t.cost (g a)) q
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have h2nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ q := by positivity
  have hmul : (2 : ℝ) ^ q * ∑ a ∈ S, ((2 : ℝ) ^ (t.cost (g a)))⁻¹ ≤ (2 : ℝ) ^ q := by
    nlinarith
  have hreal :
      ((S.card * (q + 1) : ℕ) : ℝ) ≤ (((∑ a ∈ S, t.cost (g a)) + 2 ^ q : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hreal

/-! ### Theorem 1: Classical upper and lower bounds -/

/-- Sum of query counts over all `2^n` secret strings is at least `n * 2^n` for any classical
deterministic learner. -/
theorem sum_cost_ge_of_learns {n : ℕ}
    {t : DecisionTree (BitString n × Fin n) (BitString n)} (ht : LearnsSecret t) :
    n * 2 ^ n ≤ ∑ s : BitString n, t.cost (lcpOracle s) := by
  have hinj : Set.InjOn (fun s : BitString n ↦ t.eval (lcpOracle s))
      (Finset.univ : Finset (BitString n)) := by
    intro s₁ _ s₂ _ heq
    dsimp only at heq
    rwa [ht.eval_eq s₁, ht.eval_eq s₂] at heq
  have h := sum_cost_ge_of_injOn t Finset.univ lcpOracle hinj n
  simp only [Finset.card_univ, BitString.card] at h
  have hexpand : 2 ^ n * (n + 1) = n * 2 ^ n + 2 ^ n := by ring
  linarith

/-- **Theorem 1(1)**: there exists a classical deterministic algorithm
learning every `n`-bit secret string `s` using exactly `n` queries (both worst-case and
average-case). -/
theorem theorem1_upper (n : ℕ) :
    ∃ t : DecisionTree (BitString n × Fin n) (BitString n),
      LearnsSecret t ∧ t.depth = n ∧ (∀ s : BitString n, t.cost (lcpOracle s) = n) ∧
        avgQueries t = (n : ℝ) :=
  ⟨classicalLearnTree n, classicalLearnTree_learns n, depth_classicalLearnTree n,
    fun s ↦ cost_classicalLearnTree n (lcpOracle s), avgQueries_classicalLearnTree n⟩

/-- **Theorem 1(2) — worst case (tree height)**: any classical deterministic
algorithm learning all `n`-bit secret strings has decision-tree depth at least `n`. -/
theorem theorem1_lower_worst {n : ℕ}
    {t : DecisionTree (BitString n × Fin n) (BitString n)} (ht : LearnsSecret t) :
    n ≤ t.depth := by
  have hle : (2 ^ n : ℕ) ≤ 2 ^ t.depth := by
    have hcard : (Finset.univ.image (fun s : BitString n ↦ t.eval (lcpOracle s))).card ≤
        t.leafCount := by
      have hsub : Finset.univ.image (fun s : BitString n ↦ t.eval (lcpOracle s)) =
          (Finset.univ.image lcpOracle).image t.eval := by
        rw [Finset.image_image]
        rfl
      rw [hsub]
      exact t.card_image_eval_le_leafCount (Finset.univ.image lcpOracle)
    have himg : (Finset.univ.image (fun s : BitString n ↦ t.eval (lcpOracle s))).card = 2 ^ n := by
      have hfn : (fun s : BitString n ↦ t.eval (lcpOracle s)) = id := funext ht.eval_eq
      rw [hfn, Finset.image_id, Finset.card_univ, BitString.card]
    rw [himg] at hcard
    exact hcard.trans t.leafCount_le_two_pow_depth
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hle

/-- **Theorem 1(2) — worst case (per-input query count)**: there exists a secret string `s` on
which any classical deterministic learner makes at least `n` queries. -/
theorem theorem1_lower_worst_cost {n : ℕ}
    {t : DecisionTree (BitString n × Fin n) (BitString n)} (ht : LearnsSecret t) :
    ∃ s : BitString n, n ≤ t.cost (lcpOracle s) := by
  by_contra h
  push Not at h
  have hsum : ∑ s : BitString n, t.cost (lcpOracle s) < ∑ _s : BitString n, n := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ ↦ h s
  simp only [Finset.sum_const, Finset.card_univ, BitString.card, smul_eq_mul] at hsum
  have hge := sum_cost_ge_of_learns ht
  linarith

/-- **Theorem 1(2) — average case**: any classical deterministic algorithm
learning all `n`-bit secret strings requires average-case query complexity at least `n`. -/
theorem theorem1_lower_avg {n : ℕ}
    {t : DecisionTree (BitString n × Fin n) (BitString n)} (ht : LearnsSecret t) :
    (n : ℝ) ≤ avgQueries t := by
  rw [le_avgQueries_iff]
  have hnat := sum_cost_ge_of_learns ht
  exact_mod_cast hnat

/-- **Theorem 1** (`arXiv:2206.11221`): (1) there exists a classical
deterministic algorithm learning any `n`-bit secret string in `n` queries; (2) every classical
deterministic learner requires at least `n` queries in both the worst case and the average case. -/
theorem theorem1 (n : ℕ) :
    (∃ t : DecisionTree (BitString n × Fin n) (BitString n),
      LearnsSecret t ∧ t.depth = n ∧ (∀ s : BitString n, t.cost (lcpOracle s) = n) ∧
        avgQueries t = (n : ℝ)) ∧
    (∀ t : DecisionTree (BitString n × Fin n) (BitString n),
      LearnsSecret t → n ≤ t.depth ∧ (∃ s : BitString n, n ≤ t.cost (lcpOracle s)) ∧
        (n : ℝ) ≤ avgQueries t) :=
  ⟨theorem1_upper n, fun _ ht ↦
    ⟨theorem1_lower_worst ht, theorem1_lower_worst_cost ht, theorem1_lower_avg ht⟩⟩

/-- Concrete non-vacuity witness for Theorem 1 on the non-degenerate `n = 3` instance
illustrated in Figure 1 of `arXiv:2206.11221`. -/
theorem theorem1_nonvacuous_n3 :
    let t := classicalLearnTree 3
    let s : BitString 3 := ![true, false, true]
    LearnsSecret t ∧ t.depth = 3 ∧ t.eval (lcpOracle s) = s ∧ t.cost (lcpOracle s) = 3 ∧
      avgQueries t = 3 := by
  refine ⟨classicalLearnTree_learns 3, depth_classicalLearnTree 3,
    (classicalLearnTree_learns 3).eval_eq ![true, false, true],
    cost_classicalLearnTree 3 (lcpOracle ![true, false, true]), ?_⟩
  simp

end Papers.arxiv_2206_11221
