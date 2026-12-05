module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jishnu Roychoudhury, Jatin Yadav,
   "Efficient Algorithms for Sorting in Trees", arXiv:2205.15912,
   https://arxiv.org/abs/2205.15912. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15912.DeterministicAlgorithm
public import Papers.arxiv_2205_15912.OptimizedAlgorithm

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 7: Lower Bounds (`Ω(dn + n log n)` Sorting & `Ω(n²)` Recognition) and Witnesses

This module formalizes Section 7 (L557–L591) of *Efficient Algorithms for Sorting in Trees*
(`arXiv:2205.15912`), unconditionally under standard Lean axioms, together with concrete
non-degenerate joint non-vacuity witnesses:

- **Fooling-set and Kraft-inequality query lower bounds**: `compQueriedPairs`,
  `eval_eq_of_agree_compQueriedPairs`, `kraft_compQuery`, and
  `sum_countQueries_ge_log_div_log_three` for deterministic `FreeM (CompQuery α) β` programs and
  Las Vegas `LasVegasQueryAlg` distributions.
- **Caterpillar tree `caterpillarOrder n d` and perturbations** (L566–L586): closed-form tree
  poset on `Fin n` of maximum degree `≤ d`, sibling-leaf perturbations, and non-tree leaf-pair
  perturbations (`leafPerturbOrder`).
- **Theorem 3 / `lb1` (Section 7, L560–L573)**: `theorem_tree_sorting_lower_bound` (Las Vegas
  randomized `Ω(dn + n log n)` lower bound with explicit constant `1 / 54` for all `n ≥ 2` and
  `1 ≤ d ≤ n - 1`) and `theorem_tree_sorting_lower_bound_det` (deterministic specialization).
- **Theorem 4 (Section 7, L577–L588)**: `theorem_tree_recognition_lower_bound` (Las Vegas
  randomized `Ω(n²)` lower bound `(n / 2).choose 2 ≥ n² / 32` for tree recognition for all
  `n ≥ 4`) and `theorem_tree_recognition_lower_bound_det` (deterministic specialization).
- **Non-degenerate witnesses**: concrete finite trees on `Fin 7` (`d = 2`) and `Fin 10` (`d = 3`)
  witnessing joint satisfiability of the hypotheses of Theorems 1–4.
-/

public section

namespace Papers.arxiv_2205_15912

open scoped ENNReal BigOperators
open Cslib

/-! ## 1. Query-Transcript Fooling and Ternary Kraft Inequality -/

section QueryLowerBoundTools

/-- Exact list of pairs `(a, b)` queried during the execution of a deterministic comparison-query
program `p` against oracle `O`. -/
def compQueriedPairs {α β : Type} (O : α → α → CompResult) :
    FreeM (CompQuery α) β → List (α × α)
  | .pure _ => []
  | .liftBind (.cmp a b) k => (a, b) :: compQueriedPairs O (k (O a b))

private theorem eval_liftBind_cmp {α β : Type} (O : α → α → CompResult) (a b : α)
    (k : CompResult → FreeM (CompQuery α) β) :
    (FreeM.liftBind (CompQuery.cmp a b) k).eval (CompQuery.oracleOf O) =
      (k (O a b)).eval (CompQuery.oracleOf O) := by
  rw [FreeM.liftBind_eq, FreeM.bind_eq_bind, FreeM.eval_liftBind]
  rfl

private theorem countQueries_liftBind_cmp {α β : Type} (O : α → α → CompResult) (a b : α)
    (k : CompResult → FreeM (CompQuery α) β) :
    (FreeM.liftBind (CompQuery.cmp a b) k).countQueries (CompQuery.oracleOf O) =
      1 + (k (O a b)).countQueries (CompQuery.oracleOf O) := by
  rw [FreeM.liftBind_eq, FreeM.bind_eq_bind, FreeM.countQueries_liftBind]
  rfl

theorem length_compQueriedPairs {α β : Type} (O : α → α → CompResult) :
    ∀ p : FreeM (CompQuery α) β,
      (compQueriedPairs O p).length = p.countQueries (CompQuery.oracleOf O)
  | .pure _ => rfl
  | .liftBind (.cmp a b) k => by
    rw [compQueriedPairs, List.length_cons, countQueries_liftBind_cmp,
      length_compQueriedPairs O (k (O a b))]
    omega

/-- Fooling lemma: if two comparison oracles `O₁` and `O₂` agree on every pair queried by `p`
under `O₁`, then `p` produces the exact same output under `O₁` and `O₂`. -/
theorem eval_eq_of_agree_compQueriedPairs {α β : Type} {O₁ O₂ : α → α → CompResult} :
    ∀ p : FreeM (CompQuery α) β,
      (∀ e ∈ compQueriedPairs O₁ p, O₁ e.1 e.2 = O₂ e.1 e.2) →
      p.eval (CompQuery.oracleOf O₁) = p.eval (CompQuery.oracleOf O₂)
  | .pure _, _ => rfl
  | .liftBind (.cmp a b) k, hagree => by
    have hab : O₁ a b = O₂ a b := hagree (a, b) (List.mem_cons_self ..)
    rw [eval_liftBind_cmp, eval_liftBind_cmp, ← hab]
    exact eval_eq_of_agree_compQueriedPairs (k (O₁ a b)) fun e he ↦
      hagree e (List.mem_cons_of_mem (a, b) he)

/-- Single-pair fooling corollary: if `O₁` and `O₂` agree on every pair except `{x, y}` and `p`
distinguishes `O₁` from `O₂`, then `p` must explicitly query `(x, y)` or `(y, x)` under `O₁`. -/
theorem mem_compQueriedPairs_of_diff_single_pair {α β : Type} {O₁ O₂ : α → α → CompResult}
    {p : FreeM (CompQuery α) β} {x y : α}
    (hdiff : ∀ a b, (a = x ∧ b = y) ∨ (a = y ∧ b = x) ∨ O₁ a b = O₂ a b)
    (hne : p.eval (CompQuery.oracleOf O₁) ≠ p.eval (CompQuery.oracleOf O₂)) :
    (x, y) ∈ compQueriedPairs O₁ p ∨ (y, x) ∈ compQueriedPairs O₁ p := by
  by_contra hnot
  push Not at hnot
  apply hne
  refine eval_eq_of_agree_compQueriedPairs p fun e he ↦ ?_
  rcases hdiff e.1 e.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | hEq
  · exact absurd (by rwa [← h1, ← h2] : (x, y) ∈ compQueriedPairs O₁ p) hnot.1
  · exact absurd (by rwa [← h1, ← h2] : (y, x) ∈ compQueriedPairs O₁ p) hnot.2
  · exact hEq

/-- Fooling-set counting bound on `Fin n`: if a set `S` of strictly increasing pairs `(x, y)`
(`x.1 < y.1`) must each be queried (in either orientation) by `p` under `O`, then
`S.card ≤ p.countQueries (CompQuery.oracleOf O)`. -/
theorem card_pairs_le_countQueries {n : ℕ} {β : Type} (O : Fin n → Fin n → CompResult)
    (p : FreeM (CompQuery (Fin n)) β) (S : Finset (Fin n × Fin n))
    (hord : ∀ e ∈ S, e.1.1 < e.2.1)
    (hreq : ∀ e ∈ S, (e.1, e.2) ∈ compQueriedPairs O p ∨ (e.2, e.1) ∈ compQueriedPairs O p) :
    S.card ≤ p.countQueries (CompQuery.oracleOf O) := by
  let canon : Fin n × Fin n → Fin n × Fin n := fun e ↦ if e.1.1 ≤ e.2.1 then e else (e.2, e.1)
  have hsub : S ⊆ ((compQueriedPairs O p).map canon).toFinset := by
    intro e he
    rw [List.mem_toFinset, List.mem_map]
    have hlt := hord e he
    rcases hreq e he with h1 | h2
    · refine ⟨(e.1, e.2), h1, ?_⟩
      dsimp only [canon]
      rw [ite_eq_left hlt.le]
    · refine ⟨(e.2, e.1), h2, ?_⟩
      dsimp only [canon]
      rw [ite_eq_right (by omega)]
  calc S.card ≤ ((compQueriedPairs O p).map canon).toFinset.card := Finset.card_le_card hsub
    _ ≤ ((compQueriedPairs O p).map canon).length := List.toFinset_card_le _
    _ = (compQueriedPairs O p).length := List.length_map _
    _ = p.countQueries (CompQuery.oracleOf O) := length_compQueriedPairs O p

private theorem kraft_compQuery_aux {α β : Type} :
    ∀ (p : FreeM (CompQuery α) β) {ι : Type*} [Fintype ι] (O : ι → α → α → CompResult),
      (Function.Injective fun i : ι ↦ p.eval (CompQuery.oracleOf (O i))) →
      ∑ i : ι, (3 : ℝ) ^ (-(p.countQueries (CompQuery.oracleOf (O i)) : ℤ)) ≤ 1
  | .pure x, ι, _, O, hinj => by
    classical
    by_cases hne : Nonempty ι
    · obtain ⟨i₀⟩ := hne
      have huniq : ∀ i : ι, i = i₀ := fun i ↦ hinj (by simp)
      have hcard : Fintype.card ι = 1 := by
        rw [Fintype.card_eq_one_iff]
        exact ⟨i₀, huniq⟩
      simp [hcard]
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      simp
  | .liftBind (.cmp a b) k, ι, _, O, hinj => by
    classical
    let Sgt : Finset ι := Finset.univ.filter fun i ↦ O i a b = .gt
    let Slt : Finset ι := Finset.univ.filter fun i ↦ O i a b = .lt
    let Sin : Finset ι := Finset.univ.filter fun i ↦ O i a b = .incomp
    have hfiber : ∀ (r : CompResult),
        (∑ i ∈ Finset.univ.filter (fun i : ι ↦ O i a b = r),
          (3 : ℝ) ^ (-((FreeM.liftBind (CompQuery.cmp a b) k).countQueries
            (CompQuery.oracleOf (O i)) : ℤ))) ≤ 1 / 3 := by
      intro r
      let Sr := Finset.univ.filter (fun i : ι ↦ O i a b = r)
      have hinj_r : Function.Injective fun x : Sr ↦ (k r).eval (CompQuery.oracleOf (O x.1)) := by
        intro x₁ x₂ hEq
        have hr1 : O x₁.1 a b = r := (Finset.mem_filter.mp x₁.2).2
        have hr2 : O x₂.1 a b = r := (Finset.mem_filter.mp x₂.2).2
        apply Subtype.ext
        apply hinj
        dsimp only
        rw [eval_liftBind_cmp, eval_liftBind_cmp, hr1, hr2]
        exact hEq
      have hih := kraft_compQuery_aux (k r) (fun x : Sr ↦ O x.1) hinj_r
      have hsum_eq : (∑ i ∈ Sr,
          (3 : ℝ) ^ (-((FreeM.liftBind (CompQuery.cmp a b) k).countQueries
            (CompQuery.oracleOf (O i)) : ℤ))) =
          (1 / 3 : ℝ) * ∑ x : Sr,
            (3 : ℝ) ^ (-((k r).countQueries (CompQuery.oracleOf (O x.1)) : ℤ)) := by
        rw [Finset.mul_sum, ← Finset.sum_attach Sr]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hxr : O x.1 a b = r := (Finset.mem_filter.mp x.2).2
        rw [countQueries_liftBind_cmp, hxr]
        have hneg : -((1 + (k r).countQueries (CompQuery.oracleOf (O x.1)) : ℕ) : ℤ) =
            -1 + -(((k r).countQueries (CompQuery.oracleOf (O x.1)) : ℕ) : ℤ) := by omega
        rw [hneg, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
        norm_num
      rw [hsum_eq]
      linarith
    have hpart : (Finset.univ : Finset ι) = Sgt ∪ (Slt ∪ Sin) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff,
        Sgt, Slt, Sin]
      cases O i a b <;> simp
    have hd1 : Disjoint Sgt (Slt ∪ Sin) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have h1 : O i a b = .gt := (Finset.mem_filter.mp hi1).2
      rcases Finset.mem_union.mp hi2 with h2 | h3
      · exact CompResult.noConfusion (h1.symm.trans (Finset.mem_filter.mp h2).2)
      · exact CompResult.noConfusion (h1.symm.trans (Finset.mem_filter.mp h3).2)
    have hd2 : Disjoint Slt Sin := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      exact CompResult.noConfusion
        ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2)
    rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2]
    have hgt := hfiber .gt
    have hlt := hfiber .lt
    have hin := hfiber .incomp
    linarith

/-- **Ternary Kraft inequality** for any deterministic `FreeM (CompQuery α) β` program that
separates a finite family of oracles `{O i | i : ι}`: `∑ i, 3 ^ (-countQueries O_i p) ≤ 1`. -/
theorem kraft_compQuery {α β : Type} {ι : Type*} [Fintype ι]
    (O : ι → α → α → CompResult) (p : FreeM (CompQuery α) β)
    (hinj : Function.Injective fun i : ι ↦ p.eval (CompQuery.oracleOf (O i))) :
    ∑ i : ι, (3 : ℝ) ^ (-(p.countQueries (CompQuery.oracleOf (O i)) : ℤ)) ≤ 1 :=
  kraft_compQuery_aux p O hinj

/-- Information-theoretic average-case query lower bound from `kraft_compQuery`:
if `p` separates `|ι| ≥ 1` comparison oracles, then the sum of its query counts over `ι` is at
least `|ι| * (Real.log |ι| / Real.log 3)`. -/
theorem sum_countQueries_ge_log_div_log_three {α β : Type} {ι : Type*} [Fintype ι] [Nonempty ι]
    (O : ι → α → α → CompResult) (p : FreeM (CompQuery α) β)
    (hinj : Function.Injective fun i : ι ↦ p.eval (CompQuery.oracleOf (O i))) :
    (Fintype.card ι : ℝ) * (Real.log (Fintype.card ι : ℝ) / Real.log 3) ≤
      ∑ i : ι, (p.countQueries (CompQuery.oracleOf (O i)) : ℝ) := by
  have hkraft := kraft_compQuery O p hinj
  set N : ℝ := (Fintype.card ι : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  set S : ℝ := ∑ i : ι, (p.countQueries (CompQuery.oracleOf (O i)) : ℝ)
  set μ : ℝ := S / N
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hpt : ∀ i : ι,
      Real.log 3 * (μ - (p.countQueries (CompQuery.oracleOf (O i)) : ℝ)) + 1 ≤
        Real.exp (Real.log 3 * μ) *
          (3 : ℝ) ^ (-(p.countQueries (CompQuery.oracleOf (O i)) : ℤ)) := by
    intro i
    have h1 := Real.add_one_le_exp
      (Real.log 3 * (μ - (p.countQueries (CompQuery.oracleOf (O i)) : ℝ)))
    refine h1.trans (le_of_eq ?_)
    have hsub : Real.log 3 * (μ - (p.countQueries (CompQuery.oracleOf (O i)) : ℝ)) =
        Real.log 3 * μ + Real.log 3 * (-(p.countQueries (CompQuery.oracleOf (O i)) : ℝ)) := by
      ring
    rw [hsub, Real.exp_add]
    congr 1
    have hpow : (3 : ℝ) ^ (-(p.countQueries (CompQuery.oracleOf (O i)) : ℤ)) =
        (3 : ℝ) ^ (-(p.countQueries (CompQuery.oracleOf (O i)) : ℝ)) := by
      rw [← Real.rpow_intCast]; simp
    rw [hpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
  have hLHS : (∑ i : ι,
      (Real.log 3 * (μ - (p.countQueries (CompQuery.oracleOf (O i)) : ℝ)) + 1)) = N := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hNμ : N * μ = S := mul_div_cancel₀ S hNpos.ne'
    change Real.log 3 * (N * μ - S) + N = N
    rw [hNμ, sub_self, mul_zero, zero_add]
  have hRHS : (∑ i : ι, Real.exp (Real.log 3 * μ) *
        (3 : ℝ) ^ (-(p.countQueries (CompQuery.oracleOf (O i)) : ℤ))) ≤
      Real.exp (Real.log 3 * μ) := by
    rw [← Finset.mul_sum]
    calc Real.exp (Real.log 3 * μ) *
          (∑ i : ι, (3 : ℝ) ^ (-(p.countQueries (CompQuery.oracleOf (O i)) : ℤ)))
        ≤ Real.exp (Real.log 3 * μ) * 1 :=
          mul_le_mul_of_nonneg_left hkraft (Real.exp_pos _).le
      _ = Real.exp (Real.log 3 * μ) := mul_one _
  have hN_le_exp : N ≤ Real.exp (Real.log 3 * μ) := by linarith
  have hlogN : Real.log N ≤ Real.log 3 * μ := by
    calc Real.log N ≤ Real.log (Real.exp (Real.log 3 * μ)) := Real.log_le_log hNpos hN_le_exp
      _ = Real.log 3 * μ := Real.log_exp _
  have hdiv : Real.log N / Real.log 3 ≤ μ := (div_le_iff₀ hlog3_pos).mpr (by linarith)
  have hmul : N * (Real.log N / Real.log 3) ≤ N * μ := mul_le_mul_of_nonneg_left hdiv hNpos.le
  rwa [mul_div_cancel₀ S hNpos.ne'] at hmul

/-- Elementary factorial lower bound: `(n!)^2 ≥ n^n` for all `n ≥ 1`, hence
`Real.log (n!) ≥ (1 / 2) * n * Real.log n`. -/
theorem half_mul_log_le_log_factorial {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) ≤ Real.log (Nat.factorial n : ℝ) := by
  have hprod_all : ∀ m : ℕ, ∏ k ∈ Finset.range m, (k + 1) = Nat.factorial m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
      ring
  have hsq : n ^ n ≤ (Nat.factorial n) ^ 2 := by
    have hprod := hprod_all n
    have href : ∏ k ∈ Finset.range n, (n - k) = Nat.factorial n := by
      have h1 := Finset.prod_range_reflect (fun k ↦ k + 1) n
      rw [hprod] at h1
      rw [← h1]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      omega
    have hmul : (Nat.factorial n) ^ 2 = ∏ k ∈ Finset.range n, ((k + 1) * (n - k)) := by
      calc (Nat.factorial n) ^ 2
          = Nat.factorial n * Nat.factorial n := sq _
        _ = (∏ k ∈ Finset.range n, (k + 1)) * (∏ k ∈ Finset.range n, (n - k)) :=
            congrArg₂ (· * ·) hprod.symm href.symm
        _ = ∏ k ∈ Finset.range n, ((k + 1) * (n - k)) := Finset.prod_mul_distrib.symm
    rw [hmul]
    calc n ^ n = ∏ _k ∈ Finset.range n, n := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ k ∈ Finset.range n, ((k + 1) * (n - k)) := by
          refine Finset.prod_le_prod fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          have h1 : (k + 1) * (n - k) = n + k * (n - 1 - k) := by
            zify [show k ≤ n by omega, show 1 ≤ n by omega, show k ≤ n - 1 by omega]
            ring
          omega
  have hsqR : ((n : ℝ) ^ n) ≤ (Nat.factorial n : ℝ) ^ 2 := by exact_mod_cast hsq
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog := Real.log_le_log (pow_pos hnpos n) hsqR
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

end QueryLowerBoundTools

/-! ## 2. Caterpillar Trees, Perturbations, and Permutations (Section 7, L566–L588) -/

section HardInstances

/-- Closed-form partial order relation of the Section 7 caterpillar tree (L566) on `Fin n` with
branching parameter `d ≥ 1`: vertex `0` is the root; spine nodes are multiples of `d`
(`0 > d > 2d > ...`); each non-multiple `q * d + r` (`1 ≤ r < d`) is a leaf under `q * d`. -/
@[expose] def caterpillarLE (d : ℕ) {n : ℕ} (a b : Fin n) : Prop :=
  a = b ∨ (b.1 % d = 0 ∧ b.1 < a.1)

/-- Partial order structure of the Section 7 caterpillar tree on `Fin n` (L566). -/
@[instance_reducible] def caterpillarOrder (n d : ℕ) : PartialOrder (Fin n) where
  le := caterpillarLE d
  lt a b := caterpillarLE d a b ∧ ¬ caterpillarLE d b a
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | ⟨hb0, hba⟩
    · exact hbc
    · rcases hbc with rfl | ⟨hc0, hcb⟩
      · exact Or.inr ⟨hb0, hba⟩
      · exact Or.inr ⟨hc0, lt_trans hcb hba⟩
  le_antisymm a b hab hba := by
    rcases hab with rfl | ⟨_, h1⟩
    · rfl
    · rcases hba with rfl | ⟨_, h2⟩
      · rfl
      · exact absurd (lt_trans h1 h2) (lt_irrefl _)

theorem caterpillarOrder_lt_iff {n d : ℕ} (a b : Fin n) :
    (caterpillarOrder n d).lt a b ↔ b.1 % d = 0 ∧ b.1 < a.1 := by
  change (a = b ∨ b.1 % d = 0 ∧ b.1 < a.1) ∧ ¬(b = a ∨ a.1 % d = 0 ∧ a.1 < b.1) ↔ _
  constructor
  · rintro ⟨rfl | h, hnot⟩
    · exact absurd (Or.inl rfl) hnot
    · exact h
  · intro ⟨hb0, hba⟩
    refine ⟨Or.inr ⟨hb0, hba⟩, ?_⟩
    rintro (rfl | ⟨_, hab⟩)
    · exact lt_irrefl _ hba
    · exact lt_asymm hba hab

theorem caterpillarOrder_isTreePoset (n d : ℕ) :
    @IsTreePoset (Fin n) (caterpillarOrder n d) := by
  let _ : PartialOrder (Fin n) := caterpillarOrder n d
  rw [isTreePoset_iff_ancestors_comparable]
  intro x a b hxa hxb
  obtain ⟨ha0, _⟩ := (caterpillarOrder_lt_iff x a).mp hxa
  obtain ⟨hb0, _⟩ := (caterpillarOrder_lt_iff x b).mp hxb
  rcases lt_trichotomy a.1 b.1 with h | h | h
  · exact Or.inr (Or.inr ⟨ha0, h⟩)
  · exact Or.inl (Or.inl (Fin.ext h))
  · exact Or.inl (Or.inr ⟨hb0, h⟩)

theorem caterpillarOrder_singleRooted {n d : ℕ} (hn : 1 ≤ n) :
    @SingleRooted (Fin n) (caterpillarOrder n d) Finset.univ := by
  let _ : PartialOrder (Fin n) := caterpillarOrder n d
  rw [singleRooted_iff_exists_top]
  refine ⟨⟨0, by omega⟩, Finset.mem_univ _, fun x _ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos x.1 with hx0 | hxpos
  · exact Or.inl (Fin.ext hx0)
  · exact Or.inr ⟨Nat.zero_mod d, hxpos⟩

theorem caterpillarOrder_maxTreeDeg_le {n d : ℕ} (hd : 1 ≤ d) :
    @maxTreeDeg (Fin n) (caterpillarOrder n d) Finset.univ ≤ d := by
  let _ : PartialOrder (Fin n) := caterpillarOrder n d
  rw [maxTreeDeg_le_iff]
  constructor
  · rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · have hemp : maximalElements (Finset.univ : Finset (Fin 0)) = ∅ := by
        ext x; exact Fin.elim0 x
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le d
    · rw [(caterpillarOrder_singleRooted hnpos).card_maximalElements]
      exact hd
  · intro u _
    by_cases hu0 : u.1 % d = 0
    · have hsub : children (Finset.univ : Finset (Fin n)) u ⊆
          (Finset.range d).attach.image (fun k ↦
            if h : u.1 + k.1 + 1 < n then ⟨u.1 + k.1 + 1, h⟩ else u) := by
        intro v hv
        have hch := mem_children_iff.mp hv
        obtain ⟨_, huv⟩ := (caterpillarOrder_lt_iff v u).mp hch.2.2.1
        have hgap : v.1 ≤ u.1 + d := by
          by_contra hgt
          push Not at hgt
          let mid : Fin n := ⟨u.1 + d, by omega⟩
          have hmid0 : mid.1 % d = 0 := by simp [mid, hu0]
          have hvm := (caterpillarOrder_lt_iff v mid).mpr ⟨hmid0, by dsimp [mid]; omega⟩
          have hmu := (caterpillarOrder_lt_iff mid u).mpr ⟨hu0, by dsimp [mid]; omega⟩
          exact hch.2.2.2 mid (Finset.mem_univ _) ⟨hvm, hmu⟩
        rw [Finset.mem_image]
        refine ⟨⟨v.1 - u.1 - 1, Finset.mem_range.mpr (by omega)⟩, Finset.mem_attach _ _, ?_⟩
        have hlt : u.1 + (v.1 - u.1 - 1) + 1 < n := by omega
        rw [dite_eq_left hlt]
        exact Fin.ext (by dsimp only; omega)
      calc (children (Finset.univ : Finset (Fin n)) u).card
          ≤ ((Finset.range d).attach.image _).card := Finset.card_le_card hsub
        _ ≤ (Finset.range d).attach.card := Finset.card_image_le
        _ = d := by rw [Finset.card_attach, Finset.card_range]
    · have hemp : children (Finset.univ : Finset (Fin n)) u = ∅ := by
        ext v
        simp only [mem_children_iff, Finset.notMem_empty, iff_false]
        intro hch
        exact hu0 ((caterpillarOrder_lt_iff v u).mp hch.2.2.1).1
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le d

/-- Perturbed relation adding `y < x` to `caterpillarOrder n d` (used both for sibling-leaf
perturbations in Theorem 3 and non-tree leaf-pair perturbations in Theorem 4). -/
@[expose] def leafPerturbLE (d : ℕ) {n : ℕ} (x y a b : Fin n) : Prop :=
  caterpillarLE d a b ∨ (a = y ∧ b = x)

/-- Partial order structure obtained by adding a single order relation `y < x` between two leaves
`x, y` of `caterpillarOrder n d` with `x.1 < y.1` and `x.1 % d ≠ 0`, `y.1 % d ≠ 0`. -/
@[instance_reducible] def leafPerturbOrder {n d : ℕ} (x y : Fin n) (hx : x.1 % d ≠ 0)
    (hy : y.1 % d ≠ 0) (hxy : x.1 < y.1) : PartialOrder (Fin n) where
  le := leafPerturbLE d x y
  lt a b := leafPerturbLE d x y a b ∧ ¬ leafPerturbLE d x y b a
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl _ := Or.inl (Or.inl rfl)
  le_trans a b c hab hbc := by
    rcases hab with (rfl | ⟨hb0, hba⟩) | ⟨rfl, rfl⟩
    · exact hbc
    · rcases hbc with (rfl | ⟨hc0, hcb⟩) | ⟨rfl, rfl⟩
      · exact Or.inl (Or.inr ⟨hb0, hba⟩)
      · exact Or.inl (Or.inr ⟨hc0, lt_trans hcb hba⟩)
      · exact absurd hb0 hy
    · rcases hbc with (rfl | ⟨hc0, hcb⟩) | ⟨hEq, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl (Or.inr ⟨hc0, lt_trans hcb hxy⟩)
      · exact absurd (congrArg Fin.val hEq) (by omega)
  le_antisymm a b hab hba := by
    rcases hab with (rfl | ⟨hb0, hba'⟩) | ⟨rfl, rfl⟩
    · rfl
    · rcases hba with (rfl | ⟨_, hab'⟩) | ⟨rfl, rfl⟩
      · rfl
      · exact absurd (lt_trans hba' hab') (lt_irrefl _)
      · exact absurd hb0 hy
    · rcases hba with (hEq | ⟨hy0, _⟩) | ⟨hEq, _⟩
      · exact hEq.symm
      · exact absurd hy0 hy
      · exact hEq.symm

theorem leafPerturbOrder_lt_iff {n d : ℕ} {x y : Fin n} (hx : x.1 % d ≠ 0) (hy : y.1 % d ≠ 0)
    (hxy : x.1 < y.1) (a b : Fin n) :
    (leafPerturbOrder x y hx hy hxy).lt a b ↔ (b.1 % d = 0 ∧ b.1 < a.1) ∨ (a = y ∧ b = x) := by
  change ((a = b ∨ b.1 % d = 0 ∧ b.1 < a.1) ∨ a = y ∧ b = x) ∧
    ¬((b = a ∨ a.1 % d = 0 ∧ a.1 < b.1) ∨ b = y ∧ a = x) ↔ _
  constructor
  · rintro ⟨(rfl | h) | h, hnot⟩
    · exact absurd (Or.inl (Or.inl rfl)) hnot
    · exact Or.inl h
    · exact Or.inr h
  · rintro (⟨hb0, hba⟩ | ⟨rfl, rfl⟩)
    · refine ⟨Or.inl (Or.inr ⟨hb0, hba⟩), ?_⟩
      rintro ((rfl | ⟨_, hab⟩) | ⟨rfl, rfl⟩)
      · exact lt_irrefl _ hba
      · exact lt_asymm hba hab
      · exact hy hb0
    · refine ⟨Or.inr ⟨rfl, rfl⟩, ?_⟩
      rintro ((hEq | ⟨hy0, _⟩) | ⟨hEq, _⟩)
      · exact absurd (congrArg Fin.val hEq) (by omega)
      · exact hy hy0
      · exact absurd (congrArg Fin.val hEq) (by omega)

/-- `leafPerturbOrder` agrees with `caterpillarOrder` on every pair except `{x, y}`, and strictly
differs at `(x, y)` (returning `.gt` instead of `.incomp`). -/
theorem leafPerturbOrder_oracle_diff {n d : ℕ} {x y : Fin n} (hx : x.1 % d ≠ 0) (hy : y.1 % d ≠ 0)
    (hxy : x.1 < y.1)
    (inst1 : @DecidableLT (Fin n) (caterpillarOrder n d).toLT)
    (inst2 : @DecidableLT (Fin n) (leafPerturbOrder x y hx hy hxy).toLT) :
    (∀ a b, (a = x ∧ b = y) ∨ (a = y ∧ b = x) ∨
      @compOracleFn (Fin n) (caterpillarOrder n d) inst1 a b =
      @compOracleFn (Fin n) (leafPerturbOrder x y hx hy hxy) inst2 a b) ∧
    @compOracleFn (Fin n) (caterpillarOrder n d) inst1 x y ≠
      @compOracleFn (Fin n) (leafPerturbOrder x y hx hy hxy) inst2 x y := by
  constructor
  · intro a b
    by_cases h1 : a = x ∧ b = y
    · exact Or.inl h1
    · by_cases h2 : a = y ∧ b = x
      · exact Or.inr (Or.inl h2)
      · right; right
        have hlt_ba : (caterpillarOrder n d).lt b a ↔ (leafPerturbOrder x y hx hy hxy).lt b a := by
          rw [caterpillarOrder_lt_iff, leafPerturbOrder_lt_iff]
          constructor
          · exact Or.inl
          · rintro (h | ⟨hb, ha⟩)
            · exact h
            · exact absurd ⟨ha, hb⟩ h1
        have hlt_ab : (caterpillarOrder n d).lt a b ↔ (leafPerturbOrder x y hx hy hxy).lt a b := by
          rw [caterpillarOrder_lt_iff, leafPerturbOrder_lt_iff]
          constructor
          · exact Or.inl
          · rintro (h | ⟨ha, hb⟩)
            · exact h
            · exact absurd ⟨ha, hb⟩ h2
        exact compOracleFn_eq_of_lt_iff (caterpillarOrder n d) (leafPerturbOrder x y hx hy hxy)
          inst1 inst2 a b hlt_ba hlt_ab
  · have h1 : @compOracleFn (Fin n) (caterpillarOrder n d) inst1 x y = .incomp := by
      rw [@compOracleFn_incomp_iff (Fin n) (caterpillarOrder n d) inst1]
      constructor
      · intro hlt; exact hx ((caterpillarOrder_lt_iff y x).mp hlt).1
      · intro hlt; exact hy ((caterpillarOrder_lt_iff x y).mp hlt).1
    have h2 : @compOracleFn (Fin n) (leafPerturbOrder x y hx hy hxy) inst2 x y = .gt := by
      rw [@compOracleFn_gt_iff (Fin n) (leafPerturbOrder x y hx hy hxy) inst2]
      exact (leafPerturbOrder_lt_iff hx hy hxy y x).mpr (Or.inr ⟨rfl, rfl⟩)
    rw [h1, h2]
    exact CompResult.noConfusion

/-- When `x` and `y` are sibling leaves in the same caterpillar block (`x.1 / d = y.1 / d`,
`x.1 < y.1`, `x.1 % d ≠ 0`, `y.1 % d ≠ 0`), `leafPerturbOrder` is STILL a single-rooted tree poset
with `maxTreeDeg ≤ d` (Theorem 3, L568). -/
theorem siblingPerturb_valid_tree {n d : ℕ} (hd : 1 ≤ d) {x y : Fin n}
    (hx : x.1 % d ≠ 0) (hy : y.1 % d ≠ 0) (hxy : x.1 < y.1) (hsib : x.1 / d = y.1 / d) :
    @IsTreePoset (Fin n) (leafPerturbOrder x y hx hy hxy) ∧
    @SingleRooted (Fin n) (leafPerturbOrder x y hx hy hxy) Finset.univ ∧
    @maxTreeDeg (Fin n) (leafPerturbOrder x y hx hy hxy) Finset.univ ≤ d := by
  let _ : PartialOrder (Fin n) := leafPerturbOrder x y hx hy hxy
  have hTree : IsTreePoset (Fin n) := by
    rw [isTreePoset_iff_ancestors_comparable]
    intro z a b hza hzb
    rw [leafPerturbOrder_lt_iff] at hza hzb
    rcases hza with ⟨ha0, haz⟩ | ⟨hzy, hax⟩
    · rcases hzb with ⟨hb0, hbz⟩ | ⟨hzy, hbx⟩
      · rcases lt_trichotomy a.1 b.1 with h | h | h
        · exact Or.inr (Or.inl (Or.inr ⟨ha0, h⟩))
        · exact Or.inl (Or.inl (Or.inl (Fin.ext h)))
        · exact Or.inl (Or.inl (Or.inr ⟨hb0, h⟩))
      · rw [hzy] at haz
        rw [hbx]
        have ha_lt_x : a.1 < x.1 := by
          have h1 : d * (a.1 / d) = a.1 := by have := Nat.div_add_mod a.1 d; omega
          have h2 : d * (x.1 / d) < x.1 := by have := Nat.div_add_mod x.1 d; omega
          have h3 : a.1 / d ≤ y.1 / d := Nat.div_le_div_right haz.le
          have h4 : a.1 / d ≤ x.1 / d := hsib.symm ▸ h3
          have h5 : d * (a.1 / d) ≤ d * (x.1 / d) := Nat.mul_le_mul_left d h4
          omega
        exact Or.inr (Or.inl (Or.inr ⟨ha0, ha_lt_x⟩))
    · rw [hzy] at hzb
      rw [hax]
      rcases hzb with ⟨hb0, hbz⟩ | ⟨_, hbx⟩
      · have hb_lt_x : b.1 < x.1 := by
          have h1 : d * (b.1 / d) = b.1 := by have := Nat.div_add_mod b.1 d; omega
          have h2 : d * (x.1 / d) < x.1 := by have := Nat.div_add_mod x.1 d; omega
          have h3 : b.1 / d ≤ y.1 / d := Nat.div_le_div_right hbz.le
          have h4 : b.1 / d ≤ x.1 / d := hsib.symm ▸ h3
          have h5 : d * (b.1 / d) ≤ d * (x.1 / d) := Nat.mul_le_mul_left d h4
          omega
        exact Or.inl (Or.inl (Or.inr ⟨hb0, hb_lt_x⟩))
      · rw [hbx]
        exact Or.inl (Or.inl (Or.inl rfl))
  have hSR : SingleRooted (Finset.univ : Finset (Fin n)) := by
    rw [singleRooted_iff_exists_top]
    refine ⟨⟨0, lt_of_le_of_lt (Nat.zero_le _) x.2⟩, Finset.mem_univ _, fun u _ ↦ ?_⟩
    rcases Nat.eq_zero_or_pos u.1 with hu0 | hupos
    · exact Or.inl (Or.inl (Fin.ext hu0))
    · exact Or.inl (Or.inr ⟨Nat.zero_mod d, hupos⟩)
  have hDeg : maxTreeDeg (Finset.univ : Finset (Fin n)) ≤ d := by
    rw [maxTreeDeg_le_iff]
    refine ⟨by rw [hSR.card_maximalElements]; exact hd, fun u _ ↦ ?_⟩
    by_cases hux : u = x
    · subst u
      have hsub : children (Finset.univ : Finset (Fin n)) x ⊆ {y} := by
        intro v hv
        have hlt := (mem_children_iff.mp hv).2.2.1
        rcases (leafPerturbOrder_lt_iff hx hy hxy v x).mp hlt with ⟨hx0, _⟩ | ⟨hvy, _⟩
        · exact absurd hx0 hx
        · exact Finset.mem_singleton.mpr hvy
      calc (children (Finset.univ : Finset (Fin n)) x).card ≤ ({y} : Finset (Fin n)).card :=
            Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton y
        _ ≤ d := hd
    · by_cases hu0 : u.1 % d = 0
      · have hsub : children (Finset.univ : Finset (Fin n)) u ⊆
            (Finset.range d).attach.image (fun k ↦
              if h : u.1 + k.1 + 1 < n then ⟨u.1 + k.1 + 1, h⟩ else u) := by
          intro v hv
          have hch := mem_children_iff.mp hv
          rcases (leafPerturbOrder_lt_iff hx hy hxy v u).mp hch.2.2.1 with ⟨_, huv⟩ | ⟨_, hEq⟩
          · have hgap : v.1 ≤ u.1 + d := by
              by_contra hgt
              push Not at hgt
              let mid : Fin n := ⟨u.1 + d, by omega⟩
              have hmid0 : mid.1 % d = 0 := by simp [mid, hu0]
              have hvm := (leafPerturbOrder_lt_iff hx hy hxy v mid).mpr
                (Or.inl ⟨hmid0, by dsimp [mid]; omega⟩)
              have hmu := (leafPerturbOrder_lt_iff hx hy hxy mid u).mpr
                (Or.inl ⟨hu0, by dsimp [mid]; omega⟩)
              exact hch.2.2.2 mid (Finset.mem_univ _) ⟨hvm, hmu⟩
            rw [Finset.mem_image]
            refine ⟨⟨v.1 - u.1 - 1, Finset.mem_range.mpr (by omega)⟩, Finset.mem_attach _ _, ?_⟩
            have hlt : u.1 + (v.1 - u.1 - 1) + 1 < n := by omega
            rw [dite_eq_left hlt]
            exact Fin.ext (by dsimp only; omega)
          · exact absurd hEq hux
        calc (children (Finset.univ : Finset (Fin n)) u).card
            ≤ ((Finset.range d).attach.image _).card := Finset.card_le_card hsub
          _ ≤ (Finset.range d).attach.card := Finset.card_image_le
          _ = d := by rw [Finset.card_attach, Finset.card_range]
      · have hemp : children (Finset.univ : Finset (Fin n)) u = ∅ := by
          ext v
          simp only [mem_children_iff, Finset.notMem_empty, iff_false]
          intro hch
          rcases (leafPerturbOrder_lt_iff hx hy hxy v u).mp hch.2.2.1 with ⟨h0, _⟩ | ⟨_, hEq⟩
          · exact hu0 h0
          · exact hux hEq
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le d
  exact ⟨hTree, hSR, hDeg⟩

/-- When `d = 2` and `x, y : Fin n` are distinct odd leaves (`x.1 % 2 = 1`, `y.1 % 2 = 1`,
`x.1 < y.1`), `leafPerturbOrder` is NOT a tree poset (`y` has incomparable ancestors `y - 1` and
`x`, Theorem 4, L585). -/
theorem recogPerturb_not_tree {n : ℕ} {x y : Fin n}
    (hx : x.1 % 2 ≠ 0) (hy : y.1 % 2 ≠ 0) (hxy : x.1 < y.1) :
    ¬ @IsTreePoset (Fin n) (leafPerturbOrder x y hx hy hxy) := by
  let _ : PartialOrder (Fin n) := leafPerturbOrder x y hx hy hxy
  intro hTree
  have hy1 : 1 ≤ y.1 := by omega
  let p : Fin n := ⟨y.1 - 1, by omega⟩
  have hp0 : p.1 % 2 = 0 := by dsimp [p]; omega
  have hyp :=
    (leafPerturbOrder_lt_iff hx hy hxy y p).mpr (Or.inl ⟨hp0, by dsimp [p]; omega⟩)
  have hyx := (leafPerturbOrder_lt_iff hx hy hxy y x).mpr (Or.inr ⟨rfl, rfl⟩)
  have hcomp := hTree.ancestors_comparable hyp hyx
  clear hyp hyx
  rcases hcomp with ((hEq | ⟨hx0, _⟩) | ⟨hpy, _⟩) | ((hEq | ⟨_, hpx⟩) | ⟨hxy', _⟩)
  · exact absurd (congrArg Fin.val hEq ▸ hp0) hx
  · exact hx hx0
  · exact absurd (congrArg Fin.val hpy) (by dsimp [p]; omega)
  · exact absurd (congrArg Fin.val hEq.symm ▸ hp0) hx
  · have : x.1 + 2 ≤ y.1 := by omega
    dsimp [p] at hpx
    omega
  · exact absurd (congrArg Fin.val hxy') (by omega)

/-- Linear order on `Fin n` induced by a permutation `σ : Equiv.Perm (Fin n)` (`a ≤ b ↔ σ a ≤ σ b`).
Every `permOrder σ` is a single-rooted tree poset of maximum degree `≤ 1` (Section 7, L570). -/
@[instance_reducible] def permOrder {n : ℕ} (σ : Equiv.Perm (Fin n)) : PartialOrder (Fin n) where
  le a b := (σ a).1 ≤ (σ b).1
  lt a b := (σ a).1 ≤ (σ b).1 ∧ ¬ (σ b).1 ≤ (σ a).1
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := σ.injective (Fin.ext (le_antisymm h1 h2))

theorem permOrder_lt_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (a b : Fin n) :
    (permOrder σ).lt a b ↔ (σ a).1 < (σ b).1 := by
  change (σ a).1 ≤ (σ b).1 ∧ ¬ (σ b).1 ≤ (σ a).1 ↔ (σ a).1 < (σ b).1
  omega

theorem permOrder_valid_tree {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (σ : Equiv.Perm (Fin n)) :
    @IsTreePoset (Fin n) (permOrder σ) ∧
    @SingleRooted (Fin n) (permOrder σ) Finset.univ ∧
    @maxTreeDeg (Fin n) (permOrder σ) Finset.univ ≤ d := by
  let _ : PartialOrder (Fin n) := permOrder σ
  have hTree : IsTreePoset (Fin n) := by
    rw [isTreePoset_iff_ancestors_comparable]
    intro _ a b _ _
    exact le_total (σ a).1 (σ b).1
  have hSR : SingleRooted (Finset.univ : Finset (Fin n)) := by
    rw [singleRooted_iff_exists_top]
    refine ⟨σ.symm ⟨n - 1, by omega⟩, Finset.mem_univ _, fun x _ ↦ ?_⟩
    change (σ x).1 ≤ (σ (σ.symm ⟨n - 1, by omega⟩)).1
    simp only [Equiv.apply_symm_apply]
    omega
  have hDeg : maxTreeDeg (Finset.univ : Finset (Fin n)) ≤ d := by
    rw [maxTreeDeg_le_iff]
    refine ⟨by rw [hSR.card_maximalElements]; exact hd, fun u _ ↦ ?_⟩
    by_cases hu0 : (σ u).1 = 0
    · have hemp : children (Finset.univ : Finset (Fin n)) u = ∅ := by
        ext v
        simp only [mem_children_iff, Finset.notMem_empty, iff_false]
        intro hch
        have hlt := (permOrder_lt_iff σ v u).mp hch.2.2.1
        omega
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le d
    · have hsub : children (Finset.univ : Finset (Fin n)) u ⊆
          {σ.symm ⟨(σ u).1 - 1, by omega⟩} := by
        intro v hv
        have hch := mem_children_iff.mp hv
        have hlt := (permOrder_lt_iff σ v u).mp hch.2.2.1
        rw [Finset.mem_singleton]
        by_contra hne
        have hne_val : (σ v).1 ≠ (σ u).1 - 1 := by
          intro hEq
          apply hne
          apply σ.injective
          rw [Equiv.apply_symm_apply]
          exact Fin.ext hEq
        let mid : Fin n := σ.symm ⟨(σ u).1 - 1, by omega⟩
        have hvm := (permOrder_lt_iff σ v mid).mpr (by simp [mid]; omega)
        have hmu := (permOrder_lt_iff σ mid u).mpr (by simp [mid]; omega)
        exact hch.2.2.2 mid (Finset.mem_univ _) ⟨hvm, hmu⟩
      calc (children (Finset.univ : Finset (Fin n)) u).card
          ≤ ({σ.symm ⟨(σ u).1 - 1, by omega⟩} : Finset (Fin n)).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
        _ ≤ d := hd
  exact ⟨hTree, hSR, hDeg⟩

theorem permOrder_oracle_injective {n : ℕ} :
    Function.Injective fun σ : Equiv.Perm (Fin n) ↦
      @compOracleFn (Fin n) (permOrder σ) (fun a b ↦
        decidable_of_iff ((σ a).1 < (σ b).1) (permOrder_lt_iff σ a b).symm) := by
  intro σ₁ σ₂ hEq
  let inst : ∀ σ : Equiv.Perm (Fin n), @DecidableLT (Fin n) (permOrder σ).toLT :=
    fun σ a b ↦ decidable_of_iff ((σ a).1 < (σ b).1) (permOrder_lt_iff σ a b).symm
  have hlt_iff : ∀ a b : Fin n, (σ₁ a).1 < (σ₁ b).1 ↔ (σ₂ a).1 < (σ₂ b).1 := by
    intro a b
    have h := congrFun (congrFun hEq b) a
    dsimp only at h
    have h1 : @compOracleFn (Fin n) (permOrder σ₁) (inst σ₁) b a = .gt ↔
        (σ₁ a).1 < (σ₁ b).1 := by
      rw [@compOracleFn_gt_iff (Fin n) (permOrder σ₁) (inst σ₁), permOrder_lt_iff]
    have h2 : @compOracleFn (Fin n) (permOrder σ₂) (inst σ₂) b a = .gt ↔
        (σ₂ a).1 < (σ₂ b).1 := by
      rw [@compOracleFn_gt_iff (Fin n) (permOrder σ₂) (inst σ₂), permOrder_lt_iff]
    rw [← h1, h, h2]
  ext a
  have hcard : ∀ σ : Equiv.Perm (Fin n),
      (Finset.univ.filter fun b : Fin n ↦ (σ b).1 < (σ a).1).card = (σ a).1 := by
    intro σ
    conv_rhs => rw [← Finset.card_range (σ a).1]
    refine Finset.card_bij (fun b _ ↦ (σ b).1) ?_ ?_ ?_
    · intro b hb; exact Finset.mem_range.mpr (Finset.mem_filter.mp hb).2
    · intro b₁ _ b₂ _ heq; exact σ.injective (Fin.ext heq)
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨σ.symm ⟨k, lt_trans hk (σ a).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hk⟩, by simp⟩
  rw [← hcard σ₁, ← hcard σ₂]
  congr 1
  ext b
  simp [hlt_iff]

end HardInstances

/-! ## 3. Theorem 3 (`Ω(dn + n log n)` Tree Sorting) and Theorem 4 (`Ω(n²)` Recognition) -/

section MainLowerBounds

/-- Exact count of sibling-leaf unordered pairs `(x, y)` (`x.1 < y.1`) in `caterpillarOrder n d`. -/
private theorem card_siblingLeafPairs_ge (n d : ℕ) (hd : 3 ≤ d) :
    ((n - 1) / d) * ((d - 1).choose 2) ≤
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun e ↦
        e.1.1 % d ≠ 0 ∧ e.2.1 % d ≠ 0 ∧ e.1.1 < e.2.1 ∧ e.1.1 / d = e.2.1 / d).card := by
  let S := (Finset.univ : Finset (Fin n × Fin n)).filter fun e ↦
    e.1.1 % d ≠ 0 ∧ e.2.1 % d ≠ 0 ∧ e.1.1 < e.2.1 ∧ e.1.1 / d = e.2.1 / d
  let T := (Finset.range ((n - 1) / d)) ×ˢ
    ((Finset.range (d - 1)).offDiag.filter fun p ↦ p.1 < p.2)
  have hTcard : T.card = ((n - 1) / d) * ((d - 1).choose 2) := by
    dsimp only [T]
    rw [Finset.card_product, Finset.card_range]
    congr 1
    have h2 : 2 * ((Finset.range (d - 1)).offDiag.filter fun p ↦ p.1 < p.2).card =
        (d - 1) * (d - 2) := by
      have hlt_eq_gt : ((Finset.range (d - 1)).offDiag.filter fun p ↦ p.1 < p.2).card =
          ((Finset.range (d - 1)).offDiag.filter fun p ↦ p.2 < p.1).card := by
        refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_range] at hp ⊢
          exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
        · intro p₁ _ p₂ _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.2 h.1
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_range] at hp ⊢
          exact ⟨(p.2, p.1), ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩, rfl⟩
      have hdisj : Disjoint ((Finset.range (d - 1)).offDiag.filter fun p ↦ p.1 < p.2)
          ((Finset.range (d - 1)).offDiag.filter fun p ↦ p.2 < p.1) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact lt_asymm (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
      have hunion : ((Finset.range (d - 1)).offDiag.filter fun p ↦ p.1 < p.2) ∪
          ((Finset.range (d - 1)).offDiag.filter fun p ↦ p.2 < p.1) =
          (Finset.range (d - 1)).offDiag := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          rcases lt_or_gt_of_ne h.2.2 with hlt | hgt
          · exact Or.inl ⟨h, hlt⟩
          · exact Or.inr ⟨h, hgt⟩
      have hoff : (Finset.range (d - 1)).offDiag.card = (d - 1) * (d - 2) := by
        rw [Finset.offDiag_card, Finset.card_range]
        conv_rhs => rw [show d - 2 = (d - 1) - 1 by omega, Nat.mul_sub_left_distrib, mul_one]
      conv_rhs => rw [← hoff, ← hunion, Finset.card_union_of_disjoint hdisj, ← hlt_eq_gt]
      omega
    rw [Nat.choose_two_right]
    have : (d - 1) - 1 = d - 2 := by omega
    rw [this]
    omega
  rw [← hTcard]
  by_cases hn0 : n = 0
  · subst hn0; simp [T]
  refine Finset.card_le_card_of_injOn
    (fun t : ℕ × (ℕ × ℕ) ↦
      if h : t.1 * d + t.2.1 + 1 < n ∧ t.1 * d + t.2.2 + 1 < n then
        (⟨t.1 * d + t.2.1 + 1, h.1⟩, ⟨t.1 * d + t.2.2 + 1, h.2⟩)
      else (⟨0, by omega⟩, ⟨0, by omega⟩)) ?_ ?_
  · intro t ht
    rw [Finset.mem_coe] at ht ⊢
    simp only [T, Finset.mem_product, Finset.mem_range, Finset.mem_filter,
      Finset.mem_offDiag] at ht
    rcases ht with ⟨hq, ⟨hr1, hr2, _⟩, hrlt⟩
    have hqd : (t.1 + 1) * d ≤ n - 1 := by
      calc (t.1 + 1) * d ≤ ((n - 1) / d) * d := Nat.mul_le_mul_right d (by omega)
        _ ≤ n - 1 := Nat.div_mul_le_self (n - 1) d
    have hlt1 : t.1 * d + t.2.1 + 1 < n := by
      have : t.1 * d + d = (t.1 + 1) * d := by ring
      omega
    have hlt2 : t.1 * d + t.2.2 + 1 < n := by
      have : t.1 * d + d = (t.1 + 1) * d := by ring
      omega
    dsimp only
    rw [dite_eq_left ⟨hlt1, hlt2⟩]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hm1 : (t.1 * d + (t.2.1 + 1)) % d = t.2.1 + 1 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hm2 : (t.1 * d + (t.2.2 + 1)) % d = t.2.2 + 1 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hd1 : (t.1 * d + (t.2.1 + 1)) / d = t.1 := by
      rw [mul_comm t.1 d, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    have hd2 : (t.1 * d + (t.2.2 + 1)) / d = t.1 := by
      rw [mul_comm t.1 d, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    have ha1 : t.1 * d + t.2.1 + 1 = t.1 * d + (t.2.1 + 1) := by omega
    have ha2 : t.1 * d + t.2.2 + 1 = t.1 * d + (t.2.2 + 1) := by omega
    rw [ha1, ha2, hm1, hm2, hd1, hd2]
    exact ⟨by omega, by omega, by omega, rfl⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_coe] at ht₁ ht₂
    simp only [T, Finset.mem_product, Finset.mem_range, Finset.mem_filter,
      Finset.mem_offDiag] at ht₁ ht₂
    have h1a : t₁.1 * d + t₁.2.1 + 1 < n := by
      have hqd : (t₁.1 + 1) * d ≤ n - 1 :=
        (Nat.mul_le_mul_right d (by omega)).trans (Nat.div_mul_le_self (n - 1) d)
      have : t₁.1 * d + d = (t₁.1 + 1) * d := by ring
      omega
    have h1b : t₁.1 * d + t₁.2.2 + 1 < n := by
      have hqd : (t₁.1 + 1) * d ≤ n - 1 :=
        (Nat.mul_le_mul_right d (by omega)).trans (Nat.div_mul_le_self (n - 1) d)
      have : t₁.1 * d + d = (t₁.1 + 1) * d := by ring
      omega
    have h2a : t₂.1 * d + t₂.2.1 + 1 < n := by
      have hqd : (t₂.1 + 1) * d ≤ n - 1 :=
        (Nat.mul_le_mul_right d (by omega)).trans (Nat.div_mul_le_self (n - 1) d)
      have : t₂.1 * d + d = (t₂.1 + 1) * d := by ring
      omega
    have h2b : t₂.1 * d + t₂.2.2 + 1 < n := by
      have hqd : (t₂.1 + 1) * d ≤ n - 1 :=
        (Nat.mul_le_mul_right d (by omega)).trans (Nat.div_mul_le_self (n - 1) d)
      have : t₂.1 * d + d = (t₂.1 + 1) * d := by ring
      omega
    dsimp only at heq
    rw [dite_eq_left ⟨h1a, h1b⟩, dite_eq_left ⟨h2a, h2b⟩] at heq
    simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
    have hq1 : (t₁.1 * d + (t₁.2.1 + 1)) / d = t₁.1 := by
      rw [mul_comm t₁.1 d, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    have hq2 : (t₂.1 * d + (t₂.2.1 + 1)) / d = t₂.1 := by
      rw [mul_comm t₂.1 d, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    have hqEq : t₁.1 = t₂.1 := by
      have hEq1 : t₁.1 * d + (t₁.2.1 + 1) = t₂.1 * d + (t₂.2.1 + 1) := by omega
      rw [← hq1, hEq1, hq2]
    rcases t₁ with ⟨q₁, r₁₁, r₁₂⟩
    rcases t₂ with ⟨q₂, r₂₁, r₂₂⟩
    dsimp only at hqEq heq
    subst hqEq
    have hr1 : r₁₁ = r₂₁ := by omega
    have hr2 : r₁₂ = r₂₂ := by omega
    subst hr1; subst hr2; rfl

/-- Exact count of pairs `(x, y)` of distinct odd vertices in `Fin n` with `x.1 < y.1`. -/
private theorem card_oddLeafPairs_ge (n : ℕ) (hn : 4 ≤ n) :
    (n / 2).choose 2 ≤
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun e ↦
        e.1.1 % 2 ≠ 0 ∧ e.2.1 % 2 ≠ 0 ∧ e.1.1 < e.2.1).card := by
  let S := (Finset.univ : Finset (Fin n × Fin n)).filter fun e ↦
    e.1.1 % 2 ≠ 0 ∧ e.2.1 % 2 ≠ 0 ∧ e.1.1 < e.2.1
  let T := (Finset.range (n / 2)).offDiag.filter fun p ↦ p.1 < p.2
  have hTcard : T.card = (n / 2).choose 2 := by
    have hlt_eq_gt : ((Finset.range (n / 2)).offDiag.filter fun p ↦ p.1 < p.2).card =
        ((Finset.range (n / 2)).offDiag.filter fun p ↦ p.2 < p.1).card := by
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_range] at hp ⊢
        exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
      · intro p₁ _ p₂ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_range] at hp ⊢
        exact ⟨(p.2, p.1), ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩, rfl⟩
    have hdisj : Disjoint ((Finset.range (n / 2)).offDiag.filter fun p ↦ p.1 < p.2)
        ((Finset.range (n / 2)).offDiag.filter fun p ↦ p.2 < p.1) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact lt_asymm (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
    have hunion : ((Finset.range (n / 2)).offDiag.filter fun p ↦ p.1 < p.2) ∪
        ((Finset.range (n / 2)).offDiag.filter fun p ↦ p.2 < p.1) =
        (Finset.range (n / 2)).offDiag := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases lt_or_gt_of_ne h.2.2 with hlt | hgt
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, hgt⟩
    have hoff : (Finset.range (n / 2)).offDiag.card = (n / 2) * (n / 2 - 1) := by
      rw [Finset.offDiag_card, Finset.card_range]
      cases hm : n / 2 with
      | zero => omega
      | succ m => simp only [Nat.add_sub_cancel]; ring_nf; omega
    have h2 : 2 * T.card = (n / 2) * (n / 2 - 1) := by
      dsimp only [T]
      conv_rhs => rw [← hoff, ← hunion, Finset.card_union_of_disjoint hdisj, ← hlt_eq_gt]
      omega
    rw [Nat.choose_two_right]
    omega
  rw [← hTcard]
  refine Finset.card_le_card_of_injOn
    (fun p : ℕ × ℕ ↦
      if h : 2 * p.1 + 1 < n ∧ 2 * p.2 + 1 < n then
        (⟨2 * p.1 + 1, h.1⟩, ⟨2 * p.2 + 1, h.2⟩)
      else (⟨0, by omega⟩, ⟨0, by omega⟩)) ?_ ?_
  · intro p hp
    rw [Finset.mem_coe] at hp ⊢
    simp only [T, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_range] at hp
    have h1 : 2 * p.1 + 1 < n := by omega
    have h2 : 2 * p.2 + 1 < n := by omega
    dsimp only
    rw [dite_eq_left ⟨h1, h2⟩]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe] at hp₁ hp₂
    simp only [T, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_range] at hp₁ hp₂
    have h1a : 2 * p₁.1 + 1 < n := by omega
    have h1b : 2 * p₁.2 + 1 < n := by omega
    have h2a : 2 * p₂.1 + 1 < n := by omega
    have h2b : 2 * p₂.2 + 1 < n := by omega
    dsimp only at heq
    rw [dite_eq_left ⟨h1a, h1b⟩, dite_eq_left ⟨h2a, h2b⟩] at heq
    simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
    exact Prod.ext (by omega) (by omega)

/-- **Theorem 3 / `lb1` (Section 7, L560–L573)**: For every `n ≥ 2`, `1 ≤ d ≤ n - 1`, and every
Las Vegas randomized comparison-query algorithm `alg` that sorts all single-rooted trees on `Fin n`
of maximum degree `≤ d`, there exists a single-rooted tree poset on `Fin n` with `maxTreeDeg ≤ d`
on which `alg` requires at least `(1 / 54) * (d * n + n * log n)` (`Ω(dn + n log n)`) expected
comparison queries. -/
theorem theorem_tree_sorting_lower_bound {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hdn : d ≤ n - 1)
    (alg : LasVegasQueryAlg (Fin n) (CompDataStructure (Fin n)))
    (hValid : ∀ (P : PartialOrder (Fin n)) (instLT : @DecidableLT (Fin n) P.toLT),
      @IsTreePoset (Fin n) P →
      @SingleRooted (Fin n) P Finset.univ →
      @maxTreeDeg (Fin n) P Finset.univ ≤ d →
      ∀ p ∈ alg.support,
        @CompDataStructure.ValidOn (Fin n) P instLT
          (p.eval (CompQuery.oracleOf (@compOracleFn (Fin n) P instLT))) Finset.univ) :
    ∃ (P : PartialOrder (Fin n)) (instLT : @DecidableLT (Fin n) P.toLT),
      @IsTreePoset (Fin n) P ∧
      @SingleRooted (Fin n) P Finset.univ ∧
      @maxTreeDeg (Fin n) P Finset.univ ≤ d ∧
      ENNReal.ofReal ((1 / 54 : ℝ) * ((d : ℝ) * n + n * Real.log n)) ≤
        alg.expectedQueries (@compOracleFn (Fin n) P instLT) := by
  -- Part A: Information-theoretic lower bound on `permOrder σ`: `expectedQueries ≥ (1/4) n log n`
  have hPermBound : ∃ σ : Equiv.Perm (Fin n),
      ENNReal.ofReal ((1 / 4 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) ≤
        alg.expectedQueries (@compOracleFn (Fin n) (permOrder σ) (fun a b ↦
          decidable_of_iff ((σ a).1 < (σ b).1) (permOrder_lt_iff σ a b).symm)) := by
    let instPerm : ∀ σ : Equiv.Perm (Fin n), @DecidableLT (Fin n) (permOrder σ).toLT :=
      fun σ a b ↦ decidable_of_iff ((σ a).1 < (σ b).1) (permOrder_lt_iff σ a b).symm
    let O : Equiv.Perm (Fin n) → Fin n → Fin n → CompResult := fun σ ↦
      @compOracleFn (Fin n) (permOrder σ) (instPerm σ)
    have hper_p : ∀ p ∈ alg.support,
        ENNReal.ofReal ((Nat.factorial n : ℝ) * ((1 / 4 : ℝ) * (n : ℝ) * Real.log (n : ℝ))) ≤
          ∑ σ : Equiv.Perm (Fin n), (p.countQueries (CompQuery.oracleOf (O σ)) : ℝ≥0∞) := by
      intro p hp
      have hinj : Function.Injective fun σ : Equiv.Perm (Fin n) ↦
          p.eval (CompQuery.oracleOf (O σ)) := by
        intro σ₁ σ₂ hEq
        have hv1 := hValid (permOrder σ₁) (instPerm σ₁) (permOrder_valid_tree (by omega) hd1 σ₁).1
          (permOrder_valid_tree (by omega) hd1 σ₁).2.1
          (permOrder_valid_tree (by omega) hd1 σ₁).2.2 p hp
        have hv2 := hValid (permOrder σ₂) (instPerm σ₂) (permOrder_valid_tree (by omega) hd1 σ₂).1
          (permOrder_valid_tree (by omega) hd1 σ₂).2.1
          (permOrder_valid_tree (by omega) hd1 σ₂).2.2 p hp
        apply permOrder_oracle_injective
        funext a b
        have h1 := hv1 a (Finset.mem_univ _) b (Finset.mem_univ _)
        have h2 := hv2 a (Finset.mem_univ _) b (Finset.mem_univ _)
        exact h1.symm.trans ((congrArg (fun ds ↦ ds.query a b) hEq).trans h2)
      have havg := sum_countQueries_ge_log_div_log_three O p hinj
      rw [Fintype.card_perm, Fintype.card_fin] at havg
      have hlog3_le : Real.log 3 ≤ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have hfac := half_mul_log_le_log_factorial (show 1 ≤ n by omega)
      have hlogn_nn : 0 ≤ Real.log (n : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
      have hnlog_nn : 0 ≤ (n : ℝ) * Real.log (n : ℝ) := mul_nonneg (Nat.cast_nonneg n) hlogn_nn
      have hratio : (1 / 4 : ℝ) * (n : ℝ) * Real.log (n : ℝ) ≤
          Real.log (Nat.factorial n : ℝ) / Real.log 3 := by
        rw [le_div_iff₀ hlog3_pos]
        nlinarith
      have hreal : (Nat.factorial n : ℝ) * ((1 / 4 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) ≤
          ∑ σ : Equiv.Perm (Fin n), (p.countQueries (CompQuery.oracleOf (O σ)) : ℝ) :=
        (mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)).trans havg
      calc ENNReal.ofReal ((Nat.factorial n : ℝ) * ((1 / 4 : ℝ) * (n : ℝ) * Real.log (n : ℝ)))
          ≤ ENNReal.ofReal
              (∑ σ : Equiv.Perm (Fin n), (p.countQueries (CompQuery.oracleOf (O σ)) : ℝ)) :=
            ENNReal.ofReal_le_ofReal hreal
        _ = ∑ σ : Equiv.Perm (Fin n), (p.countQueries (CompQuery.oracleOf (O σ)) : ℝ≥0∞) := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Nat.cast_nonneg _)]
            refine Finset.sum_congr rfl fun σ _ ↦ ENNReal.ofReal_natCast _
    have hsum_all :
        ENNReal.ofReal ((Nat.factorial n : ℝ) * ((1 / 4 : ℝ) * (n : ℝ) * Real.log (n : ℝ))) ≤
          ∑ σ : Equiv.Perm (Fin n), alg.expectedQueries (O σ) := by
      have hcomm : (∑ σ : Equiv.Perm (Fin n), alg.expectedQueries (O σ)) =
          ∑' p : FreeM (CompQuery (Fin n)) (CompDataStructure (Fin n)),
            alg p * ∑ σ : Equiv.Perm (Fin n),
              (p.countQueries (CompQuery.oracleOf (O σ)) : ℝ≥0∞) :=
        LasVegasQueryAlg.sum_expectedQueries Finset.univ O alg
      rw [hcomm]
      calc ENNReal.ofReal ((Nat.factorial n : ℝ) * ((1 / 4 : ℝ) * (n : ℝ) * Real.log (n : ℝ)))
          = ∑' p : FreeM (CompQuery (Fin n)) (CompDataStructure (Fin n)),
              alg p * ENNReal.ofReal
                ((Nat.factorial n : ℝ) * ((1 / 4 : ℝ) * (n : ℝ) * Real.log (n : ℝ))) := by
            rw [ENNReal.tsum_mul_right, alg.tsum_coe, one_mul]
        _ ≤ _ := tsum_le_tsum fun p ↦ by
            by_cases hp : alg p = 0
            · simp [hp]
            · exact mul_le_mul_right (hper_p p ((PMF.mem_support_iff _ _).mpr hp)) _
    by_contra hnone
    push Not at hnone
    set B : ℝ := (1 / 4 : ℝ) * (n : ℝ) * Real.log (n : ℝ)
    have hBnn : 0 ≤ B := by
      have hlogn_nn : 0 ≤ Real.log (n : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
      positivity
    have hfin : ∀ σ : Equiv.Perm (Fin n), alg.expectedQueries (O σ) ≠ ⊤ := fun σ ↦
      ne_top_of_lt ((hnone σ).trans_le (le_of_lt (ENNReal.ofReal_lt_top)))
    have hlt_real : ∀ σ : Equiv.Perm (Fin n), (alg.expectedQueries (O σ)).toReal < B := by
      intro σ
      have h := (ENNReal.toReal_lt_toReal (hfin σ) ENNReal.ofReal_ne_top).mpr (hnone σ)
      rwa [ENNReal.toReal_ofReal hBnn] at h
    have hsum_lt_real : (∑ σ : Equiv.Perm (Fin n), (alg.expectedQueries (O σ)).toReal) <
        (Nat.factorial n : ℝ) * B := by
      calc (∑ σ : Equiv.Perm (Fin n), (alg.expectedQueries (O σ)).toReal)
          < ∑ _σ : Equiv.Perm (Fin n), B :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun σ _ ↦ hlt_real σ
        _ = (Nat.factorial n : ℝ) * B := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul]
    have hsum_ge_real : (Nat.factorial n : ℝ) * B ≤
        ∑ σ : Equiv.Perm (Fin n), (alg.expectedQueries (O σ)).toReal := by
      have hsum_fin : (∑ σ : Equiv.Perm (Fin n), alg.expectedQueries (O σ)) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun σ _ ↦ hfin σ
      have h := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hsum_fin).mpr hsum_all
      rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hBnn),
        ENNReal.toReal_sum (fun σ _ ↦ hfin σ)] at h
      exact h
    linarith
  -- Part B: Case split on `d ≤ 2` vs `d ≥ 3`
  by_cases hd3 : d < 3
  · obtain ⟨σ, hσ⟩ := hPermBound
    refine ⟨permOrder σ,
      fun a b ↦ decidable_of_iff ((σ a).1 < (σ b).1) (permOrder_lt_iff σ a b).symm,
      (permOrder_valid_tree (by omega) hd1 σ).1, (permOrder_valid_tree (by omega) hd1 σ).2.1,
      (permOrder_valid_tree (by omega) hd1 σ).2.2, ?_⟩
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hσ
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
      have h2le : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact half_le_log_two.trans (Real.log_le_log (by norm_num) h2le)
    have hd_le2 : (d : ℝ) ≤ 2 := by exact_mod_cast (show d ≤ 2 by omega)
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  · push Not at hd3
    by_cases hcomp : (d : ℝ) * (n : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ)
    · obtain ⟨σ, hσ⟩ := hPermBound
      refine ⟨permOrder σ,
        fun a b ↦ decidable_of_iff ((σ a).1 < (σ b).1) (permOrder_lt_iff σ a b).symm,
        (permOrder_valid_tree (by omega) hd1 σ).1, (permOrder_valid_tree (by omega) hd1 σ).2.1,
        (permOrder_valid_tree (by omega) hd1 σ).2.2, ?_⟩
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) hσ
      have hlogn_nn : 0 ≤ Real.log (n : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    · let instCat : @DecidableLT (Fin n) (caterpillarOrder n d).toLT := fun a b ↦
        decidable_of_iff (b.1 % d = 0 ∧ b.1 < a.1) (caterpillarOrder_lt_iff a b).symm
      let Ocat := @compOracleFn (Fin n) (caterpillarOrder n d) instCat
      refine ⟨caterpillarOrder n d, instCat, caterpillarOrder_isTreePoset n d,
        caterpillarOrder_singleRooted (by omega), caterpillarOrder_maxTreeDeg_le hd1, ?_⟩
      let S := (Finset.univ : Finset (Fin n × Fin n)).filter fun e ↦
        e.1.1 % d ≠ 0 ∧ e.2.1 % d ≠ 0 ∧ e.1.1 < e.2.1 ∧ e.1.1 / d = e.2.1 / d
      have hScard : ((n - 1) / d) * ((d - 1).choose 2) ≤ S.card := card_siblingLeafPairs_ge n d hd3
      have hper_p : ∀ p ∈ alg.support, S.card ≤ p.countQueries (CompQuery.oracleOf Ocat) := by
        intro p hp
        refine card_pairs_le_countQueries _ p S (fun e he ↦ (Finset.mem_filter.mp he).2.2.2.1)
          fun e he ↦ ?_
        obtain ⟨hx, hy, hxy, hsib⟩ := (Finset.mem_filter.mp he).2
        let P' := leafPerturbOrder e.1 e.2 hx hy hxy
        let instP' : @DecidableLT (Fin n) P'.toLT := fun a b ↦
          decidable_of_iff ((b.1 % d = 0 ∧ b.1 < a.1) ∨ (a = e.2 ∧ b = e.1))
            (leafPerturbOrder_lt_iff hx hy hxy a b).symm
        obtain ⟨hTree', hSR', hDeg'⟩ := siblingPerturb_valid_tree hd1 hx hy hxy hsib
        have hv1 := hValid (caterpillarOrder n d) instCat (caterpillarOrder_isTreePoset n d)
          (caterpillarOrder_singleRooted (by omega)) (caterpillarOrder_maxTreeDeg_le hd1) p hp
        have hv2 := hValid P' instP' hTree' hSR' hDeg' p hp
        have hdiff_res := leafPerturbOrder_oracle_diff hx hy hxy instCat instP'
        have hne_out : p.eval (CompQuery.oracleOf Ocat) ≠
            p.eval (CompQuery.oracleOf (@compOracleFn (Fin n) P' instP')) := by
          intro hEq
          have h1 := hv1 e.1 (Finset.mem_univ _) e.2 (Finset.mem_univ _)
          have h2 := hv2 e.1 (Finset.mem_univ _) e.2 (Finset.mem_univ _)
          exact hdiff_res.2 (h1.symm.trans ((congrArg (fun ds ↦ ds.query e.1 e.2) hEq).trans h2))
        exact mem_compQueriedPairs_of_diff_single_pair hdiff_res.1 hne_out
      have hET_ge : (S.card : ℝ≥0∞) ≤ alg.expectedQueries Ocat :=
        LasVegasQueryAlg.le_expectedQueries_of_forall Ocat alg (S.card : ℝ≥0∞)
          fun p hp ↦ Nat.cast_le.mpr (hper_p p hp)
      refine le_trans ?_ hET_ge
      rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      have hq_pos : 1 ≤ (n - 1) / d := Nat.div_pos hdn (by omega)
      have hn_le : n ≤ 3 * ((n - 1) / d) * d := by
        have h1 : n - 1 < ((n - 1) / d + 1) * d := by
          have := Nat.lt_div_mul_add (a := n - 1) (b := d) (by omega)
          have hmul : ((n - 1) / d + 1) * d = ((n - 1) / d) * d + d := by ring
          omega
        have h2 : ((n - 1) / d + 1) * d ≤ 2 * ((n - 1) / d) * d := by
          have : (n - 1) / d + 1 ≤ 2 * ((n - 1) / d) := by omega
          exact Nat.mul_le_mul_right d this
        have h3 : 3 ≤ ((n - 1) / d) * d := by
          calc 3 ≤ 1 * d := by omega
            _ ≤ ((n - 1) / d) * d := Nat.mul_le_mul_right d hq_pos
        have hlin : 3 * ((n - 1) / d) * d = 2 * ((n - 1) / d) * d + ((n - 1) / d) * d := by ring
        omega
      have hch_ge : d * d ≤ 9 * ((d - 1).choose 2) := by
        have h2ch : 2 * ((d - 1).choose 2) = (d - 1) * (d - 2) := by
          rw [Nat.choose_two_right]
          have : (d - 1) - 1 = d - 2 := by omega
          rw [this]
          have heven : Even ((d - 1) * (d - 2)) := by
            rcases Nat.even_or_odd (d - 1) with ⟨k, hk⟩ | ⟨k, hk⟩
            · exact ⟨k * (d - 2), by rw [hk]; ring⟩
            · exact ⟨(d - 1) * k, by
                have : d - 2 = 2 * k := by omega
                rw [this]; ring⟩
          rcases heven with ⟨m, hm⟩
          omega
        have hquad : 2 * (d * d) ≤ 9 * ((d - 1) * (d - 2)) := by
          zify [show 1 ≤ d by omega, show 2 ≤ d by omega]
          nlinarith
        omega
      have h27 : d * n ≤ 27 * (((n - 1) / d) * ((d - 1).choose 2)) := by
        calc d * n ≤ d * (3 * ((n - 1) / d) * d) := Nat.mul_le_mul_left d hn_le
          _ = 3 * ((n - 1) / d) * (d * d) := by ring
          _ ≤ 3 * ((n - 1) / d) * (9 * ((d - 1).choose 2)) := Nat.mul_le_mul_left _ hch_ge
          _ = 27 * (((n - 1) / d) * ((d - 1).choose 2)) := by ring
      have h27R : (d : ℝ) * (n : ℝ) ≤ 27 * (S.card : ℝ) := by
        have : d * n ≤ 27 * S.card := h27.trans (Nat.mul_le_mul_left 27 hScard)
        exact_mod_cast this
      linarith

/-- Deterministic specialization of **Theorem 3 (Section 7, L560–L573)**. -/
theorem theorem_tree_sorting_lower_bound_det {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hdn : d ≤ n - 1)
    (p : FreeM (CompQuery (Fin n)) (CompDataStructure (Fin n)))
    (hValid : ∀ (P : PartialOrder (Fin n)) (instLT : @DecidableLT (Fin n) P.toLT),
      @IsTreePoset (Fin n) P →
      @SingleRooted (Fin n) P Finset.univ →
      @maxTreeDeg (Fin n) P Finset.univ ≤ d →
      @CompDataStructure.ValidOn (Fin n) P instLT
        (p.eval (CompQuery.oracleOf (@compOracleFn (Fin n) P instLT))) Finset.univ) :
    ∃ (P : PartialOrder (Fin n)) (instLT : @DecidableLT (Fin n) P.toLT),
      @IsTreePoset (Fin n) P ∧
      @SingleRooted (Fin n) P Finset.univ ∧
      @maxTreeDeg (Fin n) P Finset.univ ≤ d ∧
      (1 / 54 : ℝ) * ((d : ℝ) * n + n * Real.log n) ≤
        (p.countQueries (CompQuery.oracleOf (@compOracleFn (Fin n) P instLT)) : ℝ) := by
  obtain ⟨P, instLT, hTree, hSR, hDeg, hBound⟩ :=
    theorem_tree_sorting_lower_bound hn hd1 hdn (PMF.pure p)
      (fun P' instLT' hT' hSR' hD' q hq ↦ by
        rw [PMF.mem_support_pure_iff] at hq
        subst hq
        exact hValid P' instLT' hT' hSR' hD')
  refine ⟨P, instLT, hTree, hSR, hDeg, ?_⟩
  have hET : LasVegasQueryAlg.expectedQueries (@compOracleFn (Fin n) P instLT) (PMF.pure p) =
      ENNReal.ofReal
        (p.countQueries (CompQuery.oracleOf (@compOracleFn (Fin n) P instLT)) : ℝ) := by
    rw [LasVegasQueryAlg.expectedQueries_pure, ENNReal.ofReal_natCast]
  rw [hET] at hBound
  exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).mp hBound

/-- **Theorem 4 (Section 7, L577–L588)**: For every `n ≥ 4` and every Las Vegas randomized
comparison-query algorithm `alg` that decides whether an unknown poset on `Fin n` is a tree poset
(`IsTreePoset`), there exists a tree poset on `Fin n` (specifically `caterpillarOrder n 2`) on
which `alg` requires at least `(n / 2).choose 2 ≥ n² / 32` (`Ω(n²)`) expected comparison queries. -/
theorem theorem_tree_recognition_lower_bound {n : ℕ} (hn : 4 ≤ n)
    (alg : LasVegasQueryAlg (Fin n) Bool)
    (hValid : ∀ (P : PartialOrder (Fin n)) (instLT : @DecidableLT (Fin n) P.toLT)
      (p : FreeM (CompQuery (Fin n)) Bool), p ∈ alg.support →
      (p.eval (CompQuery.oracleOf (@compOracleFn (Fin n) P instLT)) = true ↔
        @IsTreePoset (Fin n) P)) :
    ∃ (P : PartialOrder (Fin n)) (instLT : @DecidableLT (Fin n) P.toLT),
      @IsTreePoset (Fin n) P ∧
      (((n / 2).choose 2 : ℕ) : ℝ≥0∞) ≤
        alg.expectedQueries (@compOracleFn (Fin n) P instLT) ∧
      ENNReal.ofReal ((1 / 32 : ℝ) * (n : ℝ) ^ 2) ≤
        alg.expectedQueries (@compOracleFn (Fin n) P instLT) := by
  let instCat : @DecidableLT (Fin n) (caterpillarOrder n 2).toLT := fun a b ↦
    decidable_of_iff (b.1 % 2 = 0 ∧ b.1 < a.1) (caterpillarOrder_lt_iff a b).symm
  let Ocat := @compOracleFn (Fin n) (caterpillarOrder n 2) instCat
  let S := (Finset.univ : Finset (Fin n × Fin n)).filter fun e ↦
    e.1.1 % 2 ≠ 0 ∧ e.2.1 % 2 ≠ 0 ∧ e.1.1 < e.2.1
  have hScard : (n / 2).choose 2 ≤ S.card := card_oddLeafPairs_ge n hn
  have hper_p : ∀ p ∈ alg.support, S.card ≤ p.countQueries (CompQuery.oracleOf Ocat) := by
    intro p hp
    refine card_pairs_le_countQueries _ p S (fun e he ↦ (Finset.mem_filter.mp he).2.2.2)
      fun e he ↦ ?_
    obtain ⟨hx, hy, hxy⟩ := (Finset.mem_filter.mp he).2
    let P' := leafPerturbOrder (d := 2) e.1 e.2 hx hy hxy
    let instP' : @DecidableLT (Fin n) P'.toLT := fun a b ↦
      decidable_of_iff ((b.1 % 2 = 0 ∧ b.1 < a.1) ∨ (a = e.2 ∧ b = e.1))
        (leafPerturbOrder_lt_iff hx hy hxy a b).symm
    have hv1 := (hValid (caterpillarOrder n 2) instCat p hp).mpr
      (caterpillarOrder_isTreePoset n 2)
    have hv2 : p.eval (CompQuery.oracleOf (@compOracleFn (Fin n) P' instP')) = false := by
      cases h : p.eval (CompQuery.oracleOf (@compOracleFn (Fin n) P' instP'))
      · rfl
      · exact absurd ((hValid P' instP' p hp).mp h) (recogPerturb_not_tree hx hy hxy)
    have hdiff_res := leafPerturbOrder_oracle_diff hx hy hxy instCat instP'
    have hne_out : p.eval (CompQuery.oracleOf Ocat) ≠
        p.eval (CompQuery.oracleOf (@compOracleFn (Fin n) P' instP')) := by
      rw [hv1, hv2]; exact Bool.noConfusion
    exact mem_compQueriedPairs_of_diff_single_pair hdiff_res.1 hne_out
  have hET : (((n / 2).choose 2 : ℕ) : ℝ≥0∞) ≤ alg.expectedQueries Ocat :=
    LasVegasQueryAlg.le_expectedQueries_of_forall Ocat alg (((n / 2).choose 2 : ℕ) : ℝ≥0∞)
      fun p hp ↦ Nat.cast_le.mpr (hScard.trans (hper_p p hp))
  refine ⟨caterpillarOrder n 2, instCat, caterpillarOrder_isTreePoset n 2, hET, hET.trans' ?_⟩
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  have h32 : n * n ≤ 32 * ((n / 2).choose 2) := by
    set k := n / 2
    have hk2 : 2 ≤ k := by omega
    have hnle : n ≤ 2 * k + 1 := by omega
    have h2ch : 2 * (k.choose 2) = k * (k - 1) := by
      rw [Nat.choose_two_right]
      have heven : Even (k * (k - 1)) := by
        rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact ⟨m * (k - 1), by rw [hm]; ring⟩
        · refine ⟨k * m, ?_⟩
          have hk1 : k - 1 = 2 * m := by omega
          rw [hk1]
          ring
      rcases heven with ⟨m, hm⟩
      omega
    have hquad : (2 * k + 1) * (2 * k + 1) ≤ 16 * (k * (k - 1)) := by
      zify [show 1 ≤ k by omega]
      nlinarith
    have hnsq : n * n ≤ (2 * k + 1) * (2 * k + 1) := Nat.mul_le_mul hnle hnle
    omega
  have h32R : (n : ℝ) ^ 2 ≤ 32 * (((n / 2).choose 2 : ℕ) : ℝ) := by
    rw [sq]; exact_mod_cast h32
  linarith

/-- Deterministic specialization of **Theorem 4 (Section 7, L577–L588)**. -/
theorem theorem_tree_recognition_lower_bound_det {n : ℕ} (hn : 4 ≤ n)
    (p : FreeM (CompQuery (Fin n)) Bool)
    (hValid : ∀ (P : PartialOrder (Fin n)) (instLT : @DecidableLT (Fin n) P.toLT),
      p.eval (CompQuery.oracleOf (@compOracleFn (Fin n) P instLT)) = true ↔
        @IsTreePoset (Fin n) P) :
    ∃ (P : PartialOrder (Fin n)) (instLT : @DecidableLT (Fin n) P.toLT),
      @IsTreePoset (Fin n) P ∧
      (n / 2).choose 2 ≤ p.countQueries (CompQuery.oracleOf (@compOracleFn (Fin n) P instLT)) := by
  obtain ⟨P, instLT, hTree, hBound, _⟩ :=
    theorem_tree_recognition_lower_bound hn (PMF.pure p)
      (fun P' instLT' q hq ↦ by
        rw [PMF.mem_support_pure_iff] at hq
        subst hq
        exact hValid P' instLT')
  refine ⟨P, instLT, hTree, ?_⟩
  have hET : LasVegasQueryAlg.expectedQueries (@compOracleFn (Fin n) P instLT) (PMF.pure p) =
      (p.countQueries (CompQuery.oracleOf (@compOracleFn (Fin n) P instLT)) : ℝ≥0∞) :=
    LasVegasQueryAlg.expectedQueries_pure _ p
  rw [hET] at hBound
  exact Nat.cast_le.mp hBound

end MainLowerBounds

/-! ## 4. Non-Degenerate Concrete Joint Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Concrete non-degenerate joint witness on `caterpillarOrder 10 3` (a 10-node, degree-3
single-rooted tree with 9 edges): confirms that the hypotheses of Theorems 1 and 2 are jointly
inhabited and directly instantiates both upper-bound theorems on a nontrivial finite tree. -/
theorem witness_theorems_1_and_2_nontrivial :
    let P : PartialOrder (Fin 10) := caterpillarOrder 10 3
    let instLT : @DecidableLT (Fin 10) P.toLT := fun a b ↦
      decidable_of_iff (b.1 % 3 = 0 ∧ b.1 < a.1) (caterpillarOrder_lt_iff a b).symm
    @IsTreePoset (Fin 10) P ∧
    @SingleRooted (Fin 10) P Finset.univ ∧
    @maxTreeDeg (Fin 10) P Finset.univ ≤ 3 ∧
    (@treeEdges (Fin 10) P Finset.univ).card = 9 ∧
    evalDist (@compOracleFn (Fin 10) P instLT) (randSortTreeProg (List.finRange 10)) none = 0 ∧
    @CompDataStructure.ValidOn (Fin 10) P instLT
      ((detSortTreeProg (List.finRange 10)).eval
        (TimedCompQuery.oracleOf (@compOracleFn (Fin 10) P instLT))) Finset.univ := by
  let P : PartialOrder (Fin 10) := caterpillarOrder 10 3
  let instLT : @DecidableLT (Fin 10) P.toLT := fun a b ↦
    decidable_of_iff (b.1 % 3 = 0 ∧ b.1 < a.1) (caterpillarOrder_lt_iff a b).symm
  have hTree : @IsTreePoset (Fin 10) P := caterpillarOrder_isTreePoset 10 3
  have hSR : @SingleRooted (Fin 10) P Finset.univ :=
    caterpillarOrder_singleRooted (by norm_num)
  have hDeg : @maxTreeDeg (Fin 10) P Finset.univ ≤ 3 :=
    caterpillarOrder_maxTreeDeg_le (by norm_num)
  have hEdges : (@treeEdges (Fin 10) P Finset.univ).card = 9 := by
    rw [@IsTreePoset.card_treeEdges_eq_sub_one (Fin 10) P hTree _ hSR, Finset.card_univ,
      Fintype.card_fin]
  have hnd : (List.finRange 10).Nodup := List.nodup_finRange 10
  have hxs : (List.finRange 10).toFinset = (Finset.univ : Finset (Fin 10)) := by
    ext x; simp
  have hThm1 := @theorem_randomized_tree_sorting (Fin 10) P _ instLT hTree _ hSR _ hnd hxs
  have hThm2 := @theorem_deterministic_tree_sorting (Fin 10) P _ instLT hTree _ hSR _ hnd hxs
  exact ⟨hTree, hSR, hDeg, hEdges, hThm1.1, hThm2.1⟩

/-- Concrete witness for Section 7's non-tree perturbation (`n = 7, d = 2`): `caterpillarOrder 7 2`
is a single-rooted tree poset of degree `≤ 2`, whereas perturbing the leaf pair `(1, 5)` yields a
valid poset that is provably NOT a tree poset. -/
theorem witness_tree_vs_nontree_n7 :
    @IsTreePoset (Fin 7) (caterpillarOrder 7 2) ∧
    @SingleRooted (Fin 7) (caterpillarOrder 7 2) Finset.univ ∧
    @maxTreeDeg (Fin 7) (caterpillarOrder 7 2) Finset.univ ≤ 2 ∧
    ¬ @IsTreePoset (Fin 7) (leafPerturbOrder (n := 7) (d := 2) ⟨1, by omega⟩ ⟨5, by omega⟩
      (by norm_num) (by norm_num) (by norm_num)) :=
  ⟨caterpillarOrder_isTreePoset 7 2,
    caterpillarOrder_singleRooted (by norm_num),
    caterpillarOrder_maxTreeDeg_le (by norm_num),
    recogPerturb_not_tree (by norm_num) (by norm_num) (by norm_num)⟩

end ConcreteWitnesses

end Papers.arxiv_2205_15912
