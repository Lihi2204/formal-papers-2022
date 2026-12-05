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

public import Papers.arxiv_2212_02370.ThreeWayRR

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The 2-Way Modified Round-Robin Algorithm (`RR2`, Lemmas 6–7, Corollary 1, Theorem 2)

Formalization of Algorithm 3 (`strategyRR2`), Lemma 6 (`lemma:6`), Lemma 7 (`lemma:7`),
Corollary 1 (`4times`), and Theorem 2 (`thm:2`) from Naifeng Liu, "Two 6-approximation Algorithms
for the Stochastic Score Classification Problem" (`arXiv:2212.02370`, Section 3.2), together with
a concrete non-degenerate intended-domain instance witness.

## Main definitions

- `RR2State`, `rr2Step`, `rr2State`, `rr2Order`, `strategyRR2`: Algorithm 3 (`alg:RR2`), the
  2-way modified round-robin evaluation strategy over `(P₀, P₁)`.
- `GreedyState`, `greedyStep`, `greedyState`, `greedyPrefixList`, `greedyPrefixSet`: the greedy
  `k`-variable set `Π'` selected by repeatedly adding the cheaper head of `(P₀, P₁)`.
- `rr2PrefixList`, `rr2PrefixSet`: the first `k` variables `Π''` output by `RR2`.

## Main results

- `sum_cost_greedyPrefix_le_two_mul_cheapestPrefix` (Lemma 6, `lemma:6`):
  `∑_{i ∈ Π'} c_i ≤ 2 * ∑_{i ∈ Π} c_i`.
- `rr2State_cost0_le_greedyPrefix`, `rr2State_cost1_le_greedyPrefix`, and
  `sum_cost_rr2Prefix_le_two_mul_greedyPrefix` (Lemma 7, `lemma:7`):
  each queue of `Π''` costs at most `∑_{i ∈ Π'} c_i`, hence `∑_{i ∈ Π''} c_i ≤ 2 * ∑_{i ∈ Π'} c_i`.
- `sum_cost_rr2Prefix_le_four_mul_cheapestPrefix` (Corollary 1, `4times`):
  `∑_{i ∈ Π''} c_i ≤ 4 * ∑_{i ∈ Π} c_i`.
- `verifyCost_strategyRR2_le_six_mul_opt` & `evalCost_strategyRR2_le_six_mul_opt`
  (Theorem 2, `thm:2`): `RR2` is a non-adaptive 6-approximation verification and evaluation
  strategy (`E(RR2) ≤ 6 * E(OPT)`).
- `nondegenerateWitness`: concrete non-degenerate `SSClassInstance 4 3` witness verifying joint
  non-vacuity of the framework and main theorems.
-/

public section

namespace Papers.arxiv_2212_02370

open Cslib Cslib.BitString Cslib.DecisionTree

section TwoWayRRAlgorithm

variable {n B : ℕ} (inst : SSClassInstance n B)

/-- Execution state of the 2-way modified round-robin algorithm `RR2` (Algorithm 3):
`seq` is the ordered list of tested variables, partitioned into `s0` (from `P₀`) and `s1`
(from `P₁`). -/
@[ext]
structure RR2State (n : ℕ) where
  /-- Ordered list of tested variables. -/
  seq : List (Fin n)
  /-- Variables selected from `P₀`. -/
  s0 : Finset (Fin n)
  /-- Variables selected from `P₁`. -/
  s1 : Finset (Fin n)

/-- Accumulated cost `K₀` on sequence `P₀`. -/
def RR2State.cost0 (s : RR2State n) : ℝ := ∑ i ∈ s.s0, inst.cost i

/-- Accumulated cost `K₁` on sequence `P₁`. -/
def RR2State.cost1 (s : RR2State n) : ℝ := ∑ i ∈ s.s1, inst.cost i

/-- One step of the 2-way modified round-robin algorithm `RR2` (Algorithm 3, lines 245–255). -/
noncomputable def rr2Step (s : RR2State n) : RR2State n := by
  classical
  exact
    if h : s.seq.length < n then
      let x0 := nextUntested (permP0 inst) s.seq (exists_untested_of_length_lt (permP0_perm inst) h)
      let x1 := nextUntested (permP1 inst) s.seq (exists_untested_of_length_lt (permP1_perm inst) h)
      if s.cost0 inst + inst.cost x0 ≤ s.cost1 inst + inst.cost x1 then
        ⟨s.seq ++ [x0], insert x0 s.s0, s.s1⟩
      else
        ⟨s.seq ++ [x1], s.s0, insert x1 s.s1⟩
    else s

/-- State of Algorithm 3 after `t` iterations. -/
noncomputable def rr2State : ℕ → RR2State n
  | 0 => ⟨[], ∅, ∅⟩
  | t + 1 => rr2Step inst (rr2State t)

/-- The complete permutation of variables produced by the 2-way modified round-robin algorithm
`RR2` (`arXiv:2212.02370`, Algorithm 3). -/
noncomputable def rr2Order : List (Fin n) :=
  (rr2State inst n).seq

/-- **Algorithm 3** (`alg:RR2`, `arXiv:2212.02370`): the 2-way modified round-robin evaluation
strategy `RR2`. -/
noncomputable def strategyRR2 : DecisionTree (Fin n) (Fin B) :=
  nonAdaptiveEvalTree inst (rr2Order inst)

/-- The first `k` variables `Π''` output by `RR2` (ignoring the stopping condition). -/
noncomputable def rr2PrefixList (k : ℕ) : List (Fin n) :=
  (rr2Order inst).take k

/-- The set `Π''` of the first `k` variables output by `RR2`. -/
noncomputable def rr2PrefixSet (k : ℕ) : Finset (Fin n) :=
  (rr2PrefixList inst k).toFinset

/-- Structural and round-robin balance invariants maintained by `rr2State inst t` for `t ≤ n`. -/
structure RR2Inv (t : ℕ) (s : RR2State n) : Prop where
  /-- Exactly `t` variables have been selected. -/
  len : s.seq.length = t
  /-- No variable is selected twice. -/
  nodup : s.seq.Nodup
  /-- `s0` and `s1` are disjoint. -/
  disj01 : Disjoint s.s0 s.s1
  /-- `s0` and `s1` partition `s.seq.toFinset`. -/
  union_eq : s.s0 ∪ s.s1 = s.seq.toFinset
  /-- Every variable in `s0` precedes every untested variable in `P₀`. -/
  ord0 : ∀ z ∈ s.s0, ∀ y, y ∉ s.seq → (permP0 inst).idxOf z < (permP0 inst).idxOf y
  /-- Every variable in `s1` precedes every untested variable in `P₁`. -/
  ord1 : ∀ z ∈ s.s1, ∀ y, y ∉ s.seq → (permP1 inst).idxOf z < (permP1 inst).idxOf y
  /-- 2-way round-robin balance invariant: `K₁ ≤ K₀ + c(x₀)` and `K₀ ≤ K₁ + c(x₁)`. -/
  bal : ∀ h : s.seq.length < n,
    let x0 := nextUntested (permP0 inst) s.seq (exists_untested_of_length_lt (permP0_perm inst) h)
    let x1 := nextUntested (permP1 inst) s.seq (exists_untested_of_length_lt (permP1_perm inst) h)
    s.cost1 inst ≤ s.cost0 inst + inst.cost x0 ∧
      s.cost0 inst ≤ s.cost1 inst + inst.cost x1

/-- Every step of `rr2State` preserves all structural and balance invariants. -/
theorem rr2State_inv : ∀ t ≤ n, RR2Inv inst t (rr2State inst t) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨rfl, List.nodup_nil, Finset.disjoint_empty_left _, by simp [rr2State],
      fun _ h ↦ absurd h (Finset.notMem_empty _),
      fun _ h ↦ absurd h (Finset.notMem_empty _), ?_⟩
    intro h
    dsimp only [RR2State.cost0, RR2State.cost1, rr2State]
    simp only [Finset.sum_empty, zero_add]
    exact ⟨inst.cost_nonneg _, inst.cost_nonneg _⟩
  | succ t ih =>
    intro htn
    have ht_lt : t < n := Nat.lt_of_succ_le htn
    have hinv := ih (Nat.le_of_succ_le htn)
    set s := rr2State inst t
    have hslen : s.seq.length < n := by rw [hinv.len]; exact ht_lt
    have h0 := exists_untested_of_length_lt (permP0_perm inst) hslen
    have h1 := exists_untested_of_length_lt (permP1_perm inst) hslen
    set x0 := nextUntested (permP0 inst) s.seq h0
    set x1 := nextUntested (permP1 inst) s.seq h1
    have hx0_nt : x0 ∉ s.seq := nextUntested_notMem _ _ h0
    have hx1_nt : x1 ∉ s.seq := nextUntested_notMem _ _ h1
    have hnot_s0 : ∀ x, x ∉ s.seq → x ∉ s.s0 := fun x hx hm ↦
      hx (List.mem_toFinset.mp (hinv.union_eq ▸ Finset.mem_union_left _ hm))
    have hnot_s1 : ∀ x, x ∉ s.seq → x ∉ s.s1 := fun x hx hm ↦
      hx (List.mem_toFinset.mp (hinv.union_eq ▸ Finset.mem_union_right _ hm))
    have hbal := hinv.bal hslen
    have hsame : ∀ (picked : Fin n) (P : List (Fin n)) (ha : ∃ x ∈ P, x ∉ s.seq)
        (hb : ∃ x ∈ P, x ∉ s.seq ++ [picked]),
        picked ≠ nextUntested P s.seq ha →
        nextUntested P (s.seq ++ [picked]) hb = nextUntested P s.seq ha := by
      intro picked P ha hb hne
      have hnt_old : ∀ y, y ∉ s.seq ++ [picked] → y ∉ s.seq := fun y hy hm ↦
        hy (List.mem_append_left [picked] hm)
      have h1le : P.idxOf (nextUntested P (s.seq ++ [picked]) hb) ≤
          P.idxOf (nextUntested P s.seq ha) := by
        refine idxOf_nextUntested_le hb (nextUntested_mem _ _ ha) ?_
        intro hmem
        rw [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hmem | heq
        · exact nextUntested_notMem _ _ ha hmem
        · exact hne heq.symm
      have h2le : P.idxOf (nextUntested P s.seq ha) ≤
          P.idxOf (nextUntested P (s.seq ++ [picked]) hb) :=
        idxOf_nextUntested_le ha (nextUntested_mem _ _ hb)
          (hnt_old _ (nextUntested_notMem _ _ hb))
      have heq_idx := le_antisymm h1le h2le
      have hlt1 := List.idxOf_lt_length_iff.mpr (nextUntested_mem _ _ hb)
      have hlt2 := List.idxOf_lt_length_iff.mpr (nextUntested_mem _ _ ha)
      rw [← List.getElem_idxOf hlt1, ← List.getElem_idxOf hlt2]
      congr 1
    change RR2Inv inst (t + 1) (rr2Step inst s)
    unfold rr2Step
    simp only [hslen, ↓reduceDIte]
    split_ifs with hpick0
    · -- Pick `x0` from `P₀`
      change RR2Inv inst (t + 1) ⟨s.seq ++ [x0], insert x0 s.s0, s.s1⟩
      have hcost0' : (⟨s.seq ++ [x0], insert x0 s.s0, s.s1⟩ : RR2State n).cost0 inst =
          s.cost0 inst + inst.cost x0 := by
        unfold RR2State.cost0
        rw [Finset.sum_insert (hnot_s0 x0 hx0_nt), add_comm]
      have hcost1' : (⟨s.seq ++ [x0], insert x0 s.s0, s.s1⟩ : RR2State n).cost1 inst =
          s.cost1 inst := rfl
      refine ⟨by simp [hinv.len],
        List.nodup_append.mpr ⟨hinv.nodup, List.nodup_singleton _, fun a ha b hb ↦ by
          rw [List.mem_singleton.mp hb]; exact fun h ↦ hx0_nt (h ▸ ha)⟩,
        Finset.disjoint_insert_left.mpr ⟨hnot_s1 x0 hx0_nt, hinv.disj01⟩,
        by
          rw [Finset.insert_union, hinv.union_eq, List.toFinset_append,
            List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.union_singleton],
        ?_, ?_, ?_⟩
      · intro z hz y hy
        have hys : y ∉ s.seq := fun hm ↦ hy (List.mem_append_left [x0] hm)
        have hyx0 : y ≠ x0 := fun hm ↦ hy (List.mem_append_right s.seq (by simp [hm]))
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact lt_of_le_of_ne (idxOf_nextUntested_le h0 (mem_permP0 inst y) hys) (fun heq ↦ by
            have hlt1 : (permP0 inst).idxOf x0 < (permP0 inst).length :=
              List.idxOf_lt_length_iff.mpr (nextUntested_mem _ _ h0)
            have hlt2 := List.idxOf_lt_length_iff.mpr (mem_permP0 inst y)
            have : x0 = y := by rw [← List.getElem_idxOf hlt1, ← List.getElem_idxOf hlt2]; congr 1
            exact hyx0 this.symm)
        · exact hinv.ord0 z hz' y hys
      · intro z hz y hy
        exact hinv.ord1 z hz y fun hm ↦ hy (List.mem_append_left [x0] hm)
      · intro h'
        dsimp only
        rw [hcost0', hcost1']
        have h1' := exists_untested_of_length_lt (permP1_perm inst) h'
        have h1_ge : inst.cost x1 ≤ inst.cost (nextUntested (permP1 inst) (s.seq ++ [x0]) h1') := by
          by_cases hx01 : x0 = x1
          · have hnt' : nextUntested (permP1 inst) (s.seq ++ [x0]) h1' ∉ s.seq := fun hm ↦
              nextUntested_notMem _ _ h1' (List.mem_append_left [x0] hm)
            have := cost_le_of_head_P0_and_P1 inst h0 h1 hx01 hnt'
            rw [← hx01]
            exact this
          · rw [hsame x0 (permP1 inst) h1 h1' hx01]
        have hx0'_nn := inst.cost_nonneg (nextUntested (permP0 inst) (s.seq ++ [x0])
          (exists_untested_of_length_lt (permP0_perm inst) h'))
        exact ⟨by linarith [hbal.1], by linarith [hpick0]⟩
    · -- Pick `x1` from `P₁`
      push Not at hpick0
      change RR2Inv inst (t + 1) ⟨s.seq ++ [x1], s.s0, insert x1 s.s1⟩
      have hcost0' : (⟨s.seq ++ [x1], s.s0, insert x1 s.s1⟩ : RR2State n).cost0 inst =
          s.cost0 inst := rfl
      have hcost1' : (⟨s.seq ++ [x1], s.s0, insert x1 s.s1⟩ : RR2State n).cost1 inst =
          s.cost1 inst + inst.cost x1 := by
        unfold RR2State.cost1
        rw [Finset.sum_insert (hnot_s1 x1 hx1_nt), add_comm]
      refine ⟨by simp [hinv.len],
        List.nodup_append.mpr ⟨hinv.nodup, List.nodup_singleton _, fun a ha b hb ↦ by
          rw [List.mem_singleton.mp hb]; exact fun h ↦ hx1_nt (h ▸ ha)⟩,
        Finset.disjoint_insert_right.mpr ⟨hnot_s0 x1 hx1_nt, hinv.disj01⟩,
        by
          rw [Finset.union_insert, hinv.union_eq, List.toFinset_append,
            List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.union_singleton],
        ?_, ?_, ?_⟩
      · intro z hz y hy
        exact hinv.ord0 z hz y fun hm ↦ hy (List.mem_append_left [x1] hm)
      · intro z hz y hy
        have hys : y ∉ s.seq := fun hm ↦ hy (List.mem_append_left [x1] hm)
        have hyx1 : y ≠ x1 := fun hm ↦ hy (List.mem_append_right s.seq (by simp [hm]))
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact lt_of_le_of_ne (idxOf_nextUntested_le h1 (mem_permP1 inst y) hys) (fun heq ↦ by
            have hlt1 : (permP1 inst).idxOf x1 < (permP1 inst).length :=
              List.idxOf_lt_length_iff.mpr (nextUntested_mem _ _ h1)
            have hlt2 := List.idxOf_lt_length_iff.mpr (mem_permP1 inst y)
            have : x1 = y := by rw [← List.getElem_idxOf hlt1, ← List.getElem_idxOf hlt2]; congr 1
            exact hyx1 this.symm)
        · exact hinv.ord1 z hz' y hys
      · intro h'
        dsimp only
        rw [hcost0', hcost1']
        have h0' := exists_untested_of_length_lt (permP0_perm inst) h'
        have h0_ge : inst.cost x0 ≤ inst.cost (nextUntested (permP0 inst) (s.seq ++ [x1]) h0') := by
          by_cases hx10 : x1 = x0
          · have hnt' : nextUntested (permP0 inst) (s.seq ++ [x1]) h0' ∉ s.seq := fun hm ↦
              nextUntested_notMem _ _ h0' (List.mem_append_left [x1] hm)
            exact cost_le_of_head_P0_and_P1 inst h0 h1 hx10.symm hnt'
          · rw [hsame x1 (permP0 inst) h0 h0' hx10]
        have hx1'_nn := inst.cost_nonneg (nextUntested (permP1 inst) (s.seq ++ [x1])
          (exists_untested_of_length_lt (permP1_perm inst) h'))
        exact ⟨by linarith [hpick0], by linarith [hbal.2]⟩

/-- `(rr2State inst t).seq` is a prefix of `(rr2State inst m).seq` for `t ≤ m ≤ n`, and the queue
sets `s0`, `s1` are monotone in `t`. -/
theorem rr2State_mono {t m : ℕ} (htm : t ≤ m) (hmn : m ≤ n) :
    ((rr2State inst m).seq).take t = (rr2State inst t).seq ∧
      (rr2State inst t).s0 ⊆ (rr2State inst m).s0 ∧
      (rr2State inst t).s1 ⊆ (rr2State inst m).s1 := by
  induction m with
  | zero =>
    have ht0 : t = 0 := Nat.eq_zero_of_le_zero htm
    subst ht0
    exact ⟨rfl, Finset.Subset.refl _, Finset.Subset.refl _⟩
  | succ m ih =>
    rcases eq_or_lt_of_le htm with rfl | hlt
    · have hlen := (rr2State_inv inst (m + 1) hmn).len
      exact ⟨List.take_of_length_le (le_of_eq hlen), Finset.Subset.refl _, Finset.Subset.refl _⟩
    · have htm' : t ≤ m := Nat.le_of_lt_succ hlt
      have ⟨hp, hs0, hs1⟩ := ih htm' (Nat.le_of_succ_le hmn)
      have hinv := rr2State_inv inst m (Nat.le_of_succ_le hmn)
      have hslen : (rr2State inst m).seq.length < n := by rw [hinv.len]; omega
      have hstep : (∃ x, (rr2State inst (m + 1)).seq = (rr2State inst m).seq ++ [x]) ∧
          (rr2State inst m).s0 ⊆ (rr2State inst (m + 1)).s0 ∧
          (rr2State inst m).s1 ⊆ (rr2State inst (m + 1)).s1 := by
        change (∃ x, (rr2Step inst (rr2State inst m)).seq = _) ∧
          (rr2State inst m).s0 ⊆ (rr2Step inst (rr2State inst m)).s0 ∧
          (rr2State inst m).s1 ⊆ (rr2Step inst (rr2State inst m)).s1
        unfold rr2Step
        simp only [hslen, ↓reduceDIte]
        split_ifs
        · exact ⟨⟨_, rfl⟩, Finset.subset_insert _ _, Finset.Subset.refl _⟩
        · exact ⟨⟨_, rfl⟩, Finset.Subset.refl _, Finset.subset_insert _ _⟩
      obtain ⟨⟨x, hx⟩, h0m, h1m⟩ := hstep
      refine ⟨?_, Finset.Subset.trans hs0 h0m, Finset.Subset.trans hs1 h1m⟩
      rw [hx, List.take_append_of_le_length (by rw [hinv.len]; exact htm'), hp]

/-- The `t`-element prefix of `rr2Order` equals `(rr2State inst t).seq` for `t ≤ n`. -/
theorem rr2Order_take (t : ℕ) (ht : t ≤ n) :
    (rr2Order inst).take t = (rr2State inst t).seq :=
  (rr2State_mono inst ht le_rfl).1

/-- `rr2Order inst` is a permutation of `List.finRange n`. -/
theorem rr2Order_perm : (rr2Order inst).Perm (List.finRange n) := by
  have hinv := rr2State_inv inst n le_rfl
  refine (List.perm_ext_iff_of_nodup hinv.nodup (List.nodup_finRange n)).mpr ?_
  have hcard : (rr2Order inst).toFinset.card = (Finset.univ : Finset (Fin n)).card := by
    unfold rr2Order
    rw [List.toFinset_card_of_nodup hinv.nodup, hinv.len, Finset.card_univ, Fintype.card_fin]
  have heq : (rr2Order inst).toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hcard)
  intro x
  simp only [List.mem_finRange, iff_true]
  exact List.mem_toFinset.mp (heq ▸ Finset.mem_univ x)

/-- `rr2PrefixList inst k` has no duplicates. -/
theorem rr2PrefixList_nodup (k : ℕ) : (rr2PrefixList inst k).Nodup :=
  ((rr2Order_perm inst).nodup_iff.mpr (List.nodup_finRange n)).take

/-- `rr2PrefixList inst k` has length `k` whenever `k ≤ n`. -/
theorem rr2PrefixList_length {k : ℕ} (hk : k ≤ n) : (rr2PrefixList inst k).length = k := by
  unfold rr2PrefixList
  rw [rr2Order_take inst k hk, (rr2State_inv inst k hk).len]

/-- Algorithm 3 (`strategyRR2`) is a non-adaptive strategy. -/
theorem isNonAdaptive_strategyRR2 : IsNonAdaptive (strategyRR2 inst) :=
  isNonAdaptive_nonAdaptiveEvalTree inst (rr2Order inst)

/-- Algorithm 3 (`strategyRR2`) is a valid evaluation strategy for `f`. -/
theorem isEvaluationStrategy_strategyRR2 : IsEvaluationStrategy inst (strategyRR2 inst) :=
  isEvaluationStrategy_nonAdaptiveEvalTree inst (rr2Order_perm inst)

/-- Total cost of the first `t` variables of `RR2` equals `K₀ + K₁`. -/
theorem sum_rr2Order_take_eq (t : ℕ) (ht : t ≤ n) :
    (((rr2Order inst).take t).map inst.cost).sum =
      (rr2State inst t).cost0 inst + (rr2State inst t).cost1 inst := by
  have hinv := rr2State_inv inst t ht
  rw [rr2Order_take inst t ht, ← List.sum_toFinset _ hinv.nodup, ← hinv.union_eq,
    Finset.sum_union hinv.disj01]
  rfl

/-- Sum of costs of `rr2PrefixSet inst k` equals `(rr2State inst k).cost0 + cost1`. -/
theorem sum_rr2PrefixSet_eq (k : ℕ) (hk : k ≤ n) :
    ∑ i ∈ rr2PrefixSet inst k, inst.cost i =
      (rr2State inst k).cost0 inst + (rr2State inst k).cost1 inst := by
  unfold rr2PrefixSet
  rw [List.sum_toFinset _ (rr2PrefixList_nodup inst k)]
  exact sum_rr2Order_take_eq inst k hk

/-- **2-way round-robin principle**: for any step `t < n`, the total cost of the first `t + 1`
variables of `RR2` is bounded by `2 * (K₀ + c(x₀))` and by `2 * (K₁ + c(x₁))`. -/
theorem sum_rr2Order_take_succ_le_two_mul (t : ℕ) (ht : t < n) :
    let s := rr2State inst t
    let hslen : s.seq.length < n := by rw [(rr2State_inv inst t (le_of_lt ht)).len]; exact ht
    let x0 := nextUntested (permP0 inst) s.seq
      (exists_untested_of_length_lt (permP0_perm inst) hslen)
    let x1 := nextUntested (permP1 inst) s.seq
      (exists_untested_of_length_lt (permP1_perm inst) hslen)
    (((rr2Order inst).take (t + 1)).map inst.cost).sum ≤ 2 * (s.cost0 inst + inst.cost x0) ∧
    (((rr2Order inst).take (t + 1)).map inst.cost).sum ≤ 2 * (s.cost1 inst + inst.cost x1) := by
  have hinv := rr2State_inv inst t (le_of_lt ht)
  set s := rr2State inst t
  have hslen : s.seq.length < n := by rw [hinv.len]; exact ht
  set x0 := nextUntested (permP0 inst) s.seq
    (exists_untested_of_length_lt (permP0_perm inst) hslen)
  set x1 := nextUntested (permP1 inst) s.seq
    (exists_untested_of_length_lt (permP1_perm inst) hslen)
  have hbal := hinv.bal hslen
  have hsum := sum_rr2Order_take_eq inst (t + 1) (Nat.succ_le_of_lt ht)
  have hnot_s0 : ∀ x, x ∉ s.seq → x ∉ s.s0 := fun x hx hm ↦
    hx (List.mem_toFinset.mp (hinv.union_eq ▸ Finset.mem_union_left _ hm))
  have hnot_s1 : ∀ x, x ∉ s.seq → x ∉ s.s1 := fun x hx hm ↦
    hx (List.mem_toFinset.mp (hinv.union_eq ▸ Finset.mem_union_right _ hm))
  have hnext : rr2State inst (t + 1) = rr2Step inst s := rfl
  rw [hsum, hnext]
  unfold rr2Step
  simp only [hslen, ↓reduceDIte]
  split_ifs with hpick0
  · have hp : s.cost0 inst + inst.cost x0 ≤ s.cost1 inst + inst.cost x1 := hpick0
    have hc0 : (⟨s.seq ++ [x0], insert x0 s.s0, s.s1⟩ : RR2State n).cost0 inst =
        s.cost0 inst + inst.cost x0 := by
      unfold RR2State.cost0
      rw [Finset.sum_insert (hnot_s0 x0 (nextUntested_notMem _ _ _)), add_comm]
    change (⟨s.seq ++ [x0], insert x0 s.s0, s.s1⟩ : RR2State n).cost0 inst + s.cost1 inst ≤
        2 * (s.cost0 inst + inst.cost x0) ∧
      (⟨s.seq ++ [x0], insert x0 s.s0, s.s1⟩ : RR2State n).cost0 inst + s.cost1 inst ≤
        2 * (s.cost1 inst + inst.cost x1)
    rw [hc0]
    exact ⟨by linarith [hbal.1], by linarith [hp, inst.cost_nonneg x1]⟩
  · push Not at hpick0
    have hp : s.cost1 inst + inst.cost x1 < s.cost0 inst + inst.cost x0 := hpick0
    have hc1 : (⟨s.seq ++ [x1], s.s0, insert x1 s.s1⟩ : RR2State n).cost1 inst =
        s.cost1 inst + inst.cost x1 := by
      unfold RR2State.cost1
      rw [Finset.sum_insert (hnot_s1 x1 (nextUntested_notMem _ _ _)), add_comm]
    change s.cost0 inst + (⟨s.seq ++ [x1], s.s0, insert x1 s.s1⟩ : RR2State n).cost1 inst ≤
        2 * (s.cost0 inst + inst.cost x0) ∧
      s.cost0 inst + (⟨s.seq ++ [x1], s.s0, insert x1 s.s1⟩ : RR2State n).cost1 inst ≤
        2 * (s.cost1 inst + inst.cost x1)
    rw [hc1]
    exact ⟨by linarith [hp, inst.cost_nonneg x0], by linarith [hbal.2]⟩

end TwoWayRRAlgorithm

section GreedyPrefixAndLemmas67

variable {n B : ℕ} (inst : SSClassInstance n B)

/-- Execution state for constructing the greedy set `Π'` (`arXiv:2212.02370`, Section 3.2):
at each step, compare the first remaining variables `x₀ ∈ P₀` and `x₁ ∈ P₁` and add the cheaper
one to `seq`, recording which sequence it came from (`from0` or `from1`). -/
@[ext]
structure GreedyState (n : ℕ) where
  /-- Ordered list of variables added to `Π'`. -/
  seq : List (Fin n)
  /-- Variables selected from `P₀`. -/
  from0 : Finset (Fin n)
  /-- Variables selected from `P₁`. -/
  from1 : Finset (Fin n)

/-- One greedy step comparing the heads of `P₀` and `P₁` and adding the cheaper variable. -/
noncomputable def greedyStep (s : GreedyState n) : GreedyState n := by
  classical
  exact
    if h : s.seq.length < n then
      let x0 := nextUntested (permP0 inst) s.seq (exists_untested_of_length_lt (permP0_perm inst) h)
      let x1 := nextUntested (permP1 inst) s.seq (exists_untested_of_length_lt (permP1_perm inst) h)
      if inst.cost x0 ≤ inst.cost x1 then
        ⟨s.seq ++ [x0], insert x0 s.from0, s.from1⟩
      else
        ⟨s.seq ++ [x1], s.from0, insert x1 s.from1⟩
    else s

/-- State of the greedy construction of `Π'` after `k` steps. -/
noncomputable def greedyState : ℕ → GreedyState n
  | 0 => ⟨[], ∅, ∅⟩
  | k + 1 => greedyStep inst (greedyState k)

/-- The `k`-element greedy list `Π'`. -/
noncomputable def greedyPrefixList (k : ℕ) : List (Fin n) :=
  (greedyState inst k).seq

/-- The `k`-element greedy set `Π'` (`arXiv:2212.02370`, Section 3.2). -/
noncomputable def greedyPrefixSet (k : ℕ) : Finset (Fin n) :=
  (greedyPrefixList inst k).toFinset

/-- Structural and downward-closure invariants of `greedyState inst k` for `k ≤ n`. -/
structure GreedyInv (k : ℕ) (s : GreedyState n) : Prop where
  /-- Exactly `k` variables have been selected. -/
  len : s.seq.length = k
  /-- No variable is selected twice. -/
  nodup : s.seq.Nodup
  /-- `from0 ∪ from1 = seq.toFinset`. -/
  union_eq : s.from0 ∪ s.from1 = s.seq.toFinset
  /-- Every variable preceding or equal to an element of `from0` in `P₀` lies in `seq`. -/
  down0 : ∀ u ∈ s.from0, ∀ y, (permP0 inst).idxOf y ≤ (permP0 inst).idxOf u → y ∈ s.seq
  /-- Every variable preceding or equal to an element of `from1` in `P₁` lies in `seq`. -/
  down1 : ∀ u ∈ s.from1, ∀ y, (permP1 inst).idxOf y ≤ (permP1 inst).idxOf u → y ∈ s.seq

theorem greedyState_inv : ∀ k ≤ n, GreedyInv inst k (greedyState inst k) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨rfl, List.nodup_nil, by simp [greedyState],
      fun _ h ↦ absurd h (Finset.notMem_empty _),
      fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | succ k ih =>
    intro hkn
    have hk_lt : k < n := Nat.lt_of_succ_le hkn
    have hinv := ih (Nat.le_of_succ_le hkn)
    set s := greedyState inst k
    have hslen : s.seq.length < n := by rw [hinv.len]; exact hk_lt
    obtain ⟨h0, h1⟩ : (∃ x ∈ permP0 inst, x ∉ s.seq) ∧ (∃ x ∈ permP1 inst, x ∉ s.seq) :=
      ⟨exists_untested_of_length_lt (permP0_perm inst) hslen,
        exists_untested_of_length_lt (permP1_perm inst) hslen⟩
    set x0 := nextUntested (permP0 inst) s.seq h0
    set x1 := nextUntested (permP1 inst) s.seq h1
    have hx0_nt : x0 ∉ s.seq := nextUntested_notMem _ _ h0
    have hx1_nt : x1 ∉ s.seq := nextUntested_notMem _ _ h1
    change GreedyInv inst (k + 1) (greedyStep inst s)
    unfold greedyStep
    simp only [hslen, ↓reduceDIte]
    split_ifs
    · change GreedyInv inst (k + 1) ⟨s.seq ++ [x0], insert x0 s.from0, s.from1⟩
      refine ⟨by simp [hinv.len],
        List.nodup_append.mpr ⟨hinv.nodup, List.nodup_singleton _, fun a ha b hb ↦ by
          rw [List.mem_singleton.mp hb]; exact fun h ↦ hx0_nt (h ▸ ha)⟩,
        by
          rw [Finset.insert_union, hinv.union_eq, List.toFinset_append,
            List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.union_singleton],
        ?_, ?_⟩
      · intro u hu y hy
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · rcases lt_or_eq_of_le hy with hlt | heq
          · exact List.mem_append_left [x0]
              (mem_tested_of_idxOf_lt_nextUntested h0 (mem_permP0 inst y) hlt)
          · have hlt1 := List.idxOf_lt_length_iff.mpr (mem_permP0 inst y)
            have hlt2 : (permP0 inst).idxOf x0 < (permP0 inst).length :=
              List.idxOf_lt_length_iff.mpr (nextUntested_mem _ _ h0)
            have hyx : y = x0 := by
              rw [← List.getElem_idxOf hlt1, ← List.getElem_idxOf hlt2]; congr 1
            exact List.mem_append_right s.seq (by simp [hyx])
        · exact List.mem_append_left [x0] (hinv.down0 u hu' y hy)
      · intro u hu y hy
        exact List.mem_append_left [x0] (hinv.down1 u hu y hy)
    · change GreedyInv inst (k + 1) ⟨s.seq ++ [x1], s.from0, insert x1 s.from1⟩
      refine ⟨by simp [hinv.len],
        List.nodup_append.mpr ⟨hinv.nodup, List.nodup_singleton _, fun a ha b hb ↦ by
          rw [List.mem_singleton.mp hb]; exact fun h ↦ hx1_nt (h ▸ ha)⟩,
        by
          rw [Finset.union_insert, hinv.union_eq, List.toFinset_append,
            List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.union_singleton],
        ?_, ?_⟩
      · intro u hu y hy
        exact List.mem_append_left [x1] (hinv.down0 u hu y hy)
      · intro u hu y hy
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · rcases lt_or_eq_of_le hy with hlt | heq
          · exact List.mem_append_left [x1]
              (mem_tested_of_idxOf_lt_nextUntested h1 (mem_permP1 inst y) hlt)
          · have hlt1 := List.idxOf_lt_length_iff.mpr (mem_permP1 inst y)
            have hlt2 : (permP1 inst).idxOf x1 < (permP1 inst).length :=
              List.idxOf_lt_length_iff.mpr (nextUntested_mem _ _ h1)
            have hyx : y = x1 := by
              rw [← List.getElem_idxOf hlt1, ← List.getElem_idxOf hlt2]; congr 1
            exact List.mem_append_right s.seq (by simp [hyx])
        · exact List.mem_append_left [x1] (hinv.down1 u hu' y hy)

/-- Key pointwise inequality in Lemma 6: for any untested variable `x*`, the cheaper of the
heads `x₀` of `P₀` and `x₁` of `P₁` satisfies `min(c(x₀), c(x₁)) ≤ 2 * c(x*)`. -/
theorem min_head_cost_le_two_mul {tested : List (Fin n)}
    (h0 : ∃ x ∈ permP0 inst, x ∉ tested) (h1 : ∃ x ∈ permP1 inst, x ∉ tested)
    {xStar : Fin n} (hxStar : xStar ∉ tested) :
    min (inst.cost (nextUntested (permP0 inst) tested h0))
      (inst.cost (nextUntested (permP1 inst) tested h1)) ≤ 2 * inst.cost xStar := by
  set x0 := nextUntested (permP0 inst) tested h0
  set x1 := nextUntested (permP1 inst) tested h1
  set m := min (inst.cost x0) (inst.cost x1)
  have hr0 : (1 - inst.prob xStar) / inst.cost xStar ≤ (1 - inst.prob x0) / inst.cost x0 := by
    have hmul := (relP0_iff_mul inst x0 xStar).mp
      (rel_of_idxOf_le (pairwise_permP0 inst) (relP0_refl inst)
        (nextUntested_mem _ _ h0) (mem_permP0 inst xStar)
        (idxOf_nextUntested_le h0 (mem_permP0 inst xStar) hxStar))
    rw [div_le_div_iff₀ (inst.cost_pos xStar) (inst.cost_pos x0)]
    linarith
  have hr1 : inst.prob xStar / inst.cost xStar ≤ inst.prob x1 / inst.cost x1 := by
    have hmul := (relP1_iff_mul inst x1 xStar).mp
      (rel_of_idxOf_le (pairwise_permP1 inst) (relP1_refl inst)
        (nextUntested_mem _ _ h1) (mem_permP1 inst xStar)
        (idxOf_nextUntested_le h1 (mem_permP1 inst xStar) hxStar))
    rw [div_le_div_iff₀ (inst.cost_pos xStar) (inst.cost_pos x1)]
    linarith
  have hsum : 1 / inst.cost xStar ≤
    (1 - inst.prob x0) / inst.cost x0 + inst.prob x1 / inst.cost x1 := by
    have hL : (1 - inst.prob xStar) / inst.cost xStar + inst.prob xStar / inst.cost xStar =
        1 / inst.cost xStar := by
      rw [← add_div, sub_add_cancel]
    linarith
  have hm_pos : 0 < m := lt_min (inst.cost_pos x0) (inst.cost_pos x1)
  have hm_le0 : m ≤ inst.cost x0 := min_le_left _ _
  have hm_le1 : m ≤ inst.cost x1 := min_le_right _ _
  have h1p0 : 0 ≤ 1 - inst.prob x0 := sub_nonneg.mpr (inst.prob_le_one x0)
  have hp1 : 0 ≤ inst.prob x1 := inst.prob_nonneg x1
  have hdiv0 : (1 - inst.prob x0) / inst.cost x0 ≤ (1 - inst.prob x0) / m :=
    div_le_div_of_nonneg_left h1p0 hm_pos hm_le0
  have hdiv1 : inst.prob x1 / inst.cost x1 ≤ inst.prob x1 / m :=
    div_le_div_of_nonneg_left hp1 hm_pos hm_le1
  have hcomb : 1 / inst.cost xStar ≤ (1 - inst.prob x0 + inst.prob x1) / m := by
    rw [add_div]
    linarith
  have hmul := (div_le_div_iff₀ (inst.cost_pos xStar) hm_pos).mp hcomb
  have hcoeff : 1 - inst.prob x0 + inst.prob x1 ≤ 2 := by
    linarith [inst.prob_nonneg x0, inst.prob_le_one x1]
  have h2 : (1 - inst.prob x0 + inst.prob x1) * inst.cost xStar ≤ 2 * inst.cost xStar :=
    mul_le_mul_of_nonneg_right hcoeff (inst.cost_nonneg xStar)
  linarith

/-- **Lemma 6** (`lemma:6`, `arXiv:2212.02370`):
for every `k ≤ n`, `∑_{i ∈ Π'} c_i ≤ 2 * ∑_{i ∈ Π} c_i`. -/
theorem sum_cost_greedyPrefix_le_two_mul_cheapestPrefix {k : ℕ} (hk : k ≤ n) :
    ∑ i ∈ greedyPrefixSet inst k, inst.cost i ≤
      2 * ∑ i ∈ cheapestPrefixSet inst k, inst.cost i := by
  induction k with
  | zero =>
    simp [greedyPrefixSet, greedyPrefixList, greedyState, cheapestPrefixSet_zero]
  | succ k ih =>
    have hk_lt : k < n := Nat.lt_of_succ_le hk
    have hprev := ih (Nat.le_of_succ_le hk)
    have hinv_k := greedyState_inv inst k (le_of_lt hk_lt)
    have hinv_k1 := greedyState_inv inst (k + 1) hk
    set s := greedyState inst k
    have hslen : s.seq.length < n := by rw [hinv_k.len]; exact hk_lt
    have h0 := exists_untested_of_length_lt (permP0_perm inst) hslen
    have h1 := exists_untested_of_length_lt (permP1_perm inst) hslen
    set x0 := nextUntested (permP0 inst) s.seq h0
    set x1 := nextUntested (permP1 inst) s.seq h1
    -- Step cost added to `Π'` equals `min (c x0) (c x1)`
    have hstep_greedy : ∑ i ∈ greedyPrefixSet inst (k + 1), inst.cost i =
        (∑ i ∈ greedyPrefixSet inst k, inst.cost i) + min (inst.cost x0) (inst.cost x1) := by
      unfold greedyPrefixSet greedyPrefixList
      rw [List.sum_toFinset _ hinv_k1.nodup, List.sum_toFinset _ hinv_k.nodup]
      change (((greedyStep inst s).seq).map inst.cost).sum = _
      unfold greedyStep
      simp only [hslen, ↓reduceDIte]
      split_ifs with hle
      · rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          min_eq_left hle]
      · rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          min_eq_right (le_of_not_ge hle)]
    -- Step cost added to `Π` equals `c ((permPc inst)[k])`
    have hkp : k < (permPc inst).length := by rw [permPc_length]; exact hk_lt
    set w_k := (permPc inst)[k]'hkp
    have hstep_cheap : ∑ i ∈ cheapestPrefixSet inst (k + 1), inst.cost i =
        (∑ i ∈ cheapestPrefixSet inst k, inst.cost i) + inst.cost w_k :=
      sum_cheapestPrefixSet_succ inst hk_lt
    -- Pigeonhole: some `w ∈ (permPc inst).take (k + 1)` is not in `s.seq`
    have hex_w : ∃ w ∈ cheapestPrefixSet inst (k + 1), w ∉ s.seq := by
      by_contra hall
      push Not at hall
      have hsub : cheapestPrefixSet inst (k + 1) ⊆ s.seq.toFinset := fun w hw ↦
        List.mem_toFinset.mpr (hall w hw)
      have hcard := Finset.card_le_card hsub
      rw [card_cheapestPrefixSet inst hk, List.toFinset_card_of_nodup hinv_k.nodup, hinv_k.len]
        at hcard
      omega
    obtain ⟨w, hw_mem, hw_nt⟩ := hex_w
    have hw_le_wk : inst.cost w ≤ inst.cost w_k := by
      have hw_take : w ∈ (permPc inst).take (k + 1) :=
        (mem_cheapestPrefixSet_iff inst (k + 1) w).mp hw_mem
      obtain ⟨r, hr_lt, hr_get⟩ := List.getElem_of_mem hw_take
      have hr_min : r < min (k + 1) (permPc inst).length := by
        rwa [List.length_take] at hr_lt
      have hr_le : r ≤ k := by omega
      have hr_len : r < (permPc inst).length := lt_of_lt_of_le hr_min (Nat.min_le_right _ _)
      have hw_eq : (permPc inst)[r]'hr_len = w := by rwa [List.getElem_take] at hr_get
      rcases eq_or_lt_of_le hr_le with rfl | hlt
      · rw [← hw_eq]
      · have hpw := List.pairwise_iff_getElem.mp (pairwise_permPc inst) r k hr_len hkp hlt
        rwa [hw_eq] at hpw
    have hmin_le : min (inst.cost x0) (inst.cost x1) ≤ 2 * inst.cost w :=
      min_head_cost_le_two_mul inst h0 h1 hw_nt
    rw [hstep_greedy, hstep_cheap]
    linarith

/-- Strengthened per-queue bound for Lemma 7: after `k ≤ n` steps of `RR2`, EACH queue's
accumulated cost (`K₀` and `K₁`) is individually at most `∑_{i ∈ Π'} c_i`. -/
theorem rr2State_costs_le_greedyPrefix {k : ℕ} (hk : k ≤ n) :
    (rr2State inst k).cost0 inst ≤ ∑ i ∈ greedyPrefixSet inst k, inst.cost i ∧
      (rr2State inst k).cost1 inst ≤ ∑ i ∈ greedyPrefixSet inst k, inst.cost i := by
  cases k with
  | zero =>
    simp [rr2State, RR2State.cost0, RR2State.cost1, greedyPrefixSet, greedyPrefixList, greedyState]
  | succ k' =>
    have hk'_lt : k' < n := Nat.lt_of_succ_le hk
    have hinv := rr2State_inv inst k' (le_of_lt hk'_lt)
    have hg_inv := greedyState_inv inst (k' + 1) hk
    set s := rr2State inst k'
    have hslen : s.seq.length < n := by rw [hinv.len]; exact hk'_lt
    have h0 := exists_untested_of_length_lt (permP0_perm inst) hslen
    have h1 := exists_untested_of_length_lt (permP1_perm inst) hslen
    set x0 := nextUntested (permP0 inst) s.seq h0
    set x1 := nextUntested (permP1 inst) s.seq h1
    have hx0_nt : x0 ∉ s.seq := nextUntested_notMem _ _ h0
    have hx1_nt : x1 ∉ s.seq := nextUntested_notMem _ _ h1
    have hnot_s0 : ∀ x, x ∉ s.seq → x ∉ s.s0 := fun x hx hm ↦
      hx (List.mem_toFinset.mp (hinv.union_eq ▸ Finset.mem_union_left _ hm))
    have hnot_s1 : ∀ x, x ∉ s.seq → x ∉ s.s1 := fun x hx hm ↦
      hx (List.mem_toFinset.mp (hinv.union_eq ▸ Finset.mem_union_right _ hm))
    have hbal := hinv.bal hslen
    -- Pigeonhole: `∃ u ∈ Π'` with `u ∉ s.seq`
    have hex_u : ∃ u ∈ greedyPrefixSet inst (k' + 1), u ∉ s.seq := by
      by_contra hall
      push Not at hall
      have hsub : greedyPrefixSet inst (k' + 1) ⊆ s.seq.toFinset := fun u hu ↦
        List.mem_toFinset.mpr (hall u hu)
      have hcard := Finset.card_le_card hsub
      unfold greedyPrefixSet greedyPrefixList at hcard
      rw [List.toFinset_card_of_nodup hg_inv.nodup, hg_inv.len,
        List.toFinset_card_of_nodup hinv.nodup, hinv.len] at hcard
      omega
    obtain ⟨u, hu_mem, hu_nt⟩ := hex_u
    have hu_union : u ∈ (greedyState inst (k' + 1)).from0 ∪ (greedyState inst (k' + 1)).from1 := by
      rwa [hg_inv.union_eq]
    -- Either `s.cost0 + c x0 ≤ ∑ Π'` or `s.cost1 + c x1 ≤ ∑ Π'`
    have hor : s.cost0 inst + inst.cost x0 ≤ ∑ i ∈ greedyPrefixSet inst (k' + 1), inst.cost i ∨
        s.cost1 inst + inst.cost x1 ≤ ∑ i ∈ greedyPrefixSet inst (k' + 1), inst.cost i := by
      rcases Finset.mem_union.mp hu_union with hu0 | hu1
      · left
        have hx0_le : (permP0 inst).idxOf x0 ≤ (permP0 inst).idxOf u :=
          idxOf_nextUntested_le h0 (mem_permP0 inst u) hu_nt
        have hsub : insert x0 s.s0 ⊆ greedyPrefixSet inst (k' + 1) := by
          intro z hz
          unfold greedyPrefixSet greedyPrefixList
          rw [List.mem_toFinset]
          rcases Finset.mem_insert.mp hz with rfl | hzs0
          · exact hg_inv.down0 u hu0 x0 hx0_le
          · exact hg_inv.down0 u hu0 z (le_trans (le_of_lt (hinv.ord0 z hzs0 x0 hx0_nt)) hx0_le)
        rw [RR2State.cost0, add_comm, ← Finset.sum_insert (hnot_s0 x0 hx0_nt)]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ ↦ inst.cost_nonneg i)
      · right
        have hx1_le : (permP1 inst).idxOf x1 ≤ (permP1 inst).idxOf u :=
          idxOf_nextUntested_le h1 (mem_permP1 inst u) hu_nt
        have hsub : insert x1 s.s1 ⊆ greedyPrefixSet inst (k' + 1) := by
          intro z hz
          unfold greedyPrefixSet greedyPrefixList
          rw [List.mem_toFinset]
          rcases Finset.mem_insert.mp hz with rfl | hzs1
          · exact hg_inv.down1 u hu1 x1 hx1_le
          · exact hg_inv.down1 u hu1 z (le_trans (le_of_lt (hinv.ord1 z hzs1 x1 hx1_nt)) hx1_le)
        rw [RR2State.cost1, add_comm, ← Finset.sum_insert (hnot_s1 x1 hx1_nt)]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ ↦ inst.cost_nonneg i)
    -- Step `k' → k' + 1` picks the minimum of `K₀ + c(x₀)` and `K₁ + c(x₁)`, so both new queue
    -- costs are bounded by `min(K₀ + c(x₀), K₁ + c(x₁))`!
    change (rr2Step inst s).cost0 inst ≤ _ ∧ (rr2Step inst s).cost1 inst ≤ _
    unfold rr2Step
    simp only [hslen, ↓reduceDIte]
    split_ifs with hpick0
    · have hc0 : (⟨s.seq ++ [x0], insert x0 s.s0, s.s1⟩ : RR2State n).cost0 inst =
          s.cost0 inst + inst.cost x0 := by
        unfold RR2State.cost0
        rw [Finset.sum_insert (hnot_s0 x0 hx0_nt), add_comm]
      change (⟨s.seq ++ [x0], insert x0 s.s0, s.s1⟩ : RR2State n).cost0 inst ≤ _ ∧ s.cost1 inst ≤ _
      rw [hc0]
      rcases hor with hle0 | hle1
      · exact ⟨hle0, le_trans hbal.1 hle0⟩
      · exact ⟨le_trans hpick0 hle1, le_trans hbal.1 (le_trans hpick0 hle1)⟩
    · push Not at hpick0
      have hc1 : (⟨s.seq ++ [x1], s.s0, insert x1 s.s1⟩ : RR2State n).cost1 inst =
          s.cost1 inst + inst.cost x1 := by
        unfold RR2State.cost1
        rw [Finset.sum_insert (hnot_s1 x1 hx1_nt), add_comm]
      change s.cost0 inst ≤ _ ∧ (⟨s.seq ++ [x1], s.s0, insert x1 s.s1⟩ : RR2State n).cost1 inst ≤ _
      rw [hc1]
      rcases hor with hle0 | hle1
      · exact ⟨le_trans hbal.2 (le_trans (le_of_lt hpick0) hle0),
          le_trans (le_of_lt hpick0) hle0⟩
      · exact ⟨le_trans hbal.2 hle1, hle1⟩

/-- **Lemma 7** (`lemma:7`, `arXiv:2212.02370`):
for every `k ≤ n`, `∑_{i ∈ Π''} c_i ≤ 2 * ∑_{i ∈ Π'} c_i`. -/
theorem sum_cost_rr2Prefix_le_two_mul_greedyPrefix {k : ℕ} (hk : k ≤ n) :
    ∑ i ∈ rr2PrefixSet inst k, inst.cost i ≤ 2 * ∑ i ∈ greedyPrefixSet inst k, inst.cost i := by
  rw [sum_rr2PrefixSet_eq inst k hk]
  have ⟨h0, h1⟩ := rr2State_costs_le_greedyPrefix inst hk
  linarith

/-- **Corollary 1** (`4times`, `arXiv:2212.02370`):
for every `k ≤ n`, `∑_{i ∈ Π''} c_i ≤ 4 * ∑_{i ∈ Π} c_i`. -/
theorem sum_cost_rr2Prefix_le_four_mul_cheapestPrefix {k : ℕ} (hk : k ≤ n) :
    ∑ i ∈ rr2PrefixSet inst k, inst.cost i ≤ 4 * ∑ i ∈ cheapestPrefixSet inst k, inst.cost i := by
  have h6 := sum_cost_greedyPrefix_le_two_mul_cheapestPrefix inst hk
  have h7 := sum_cost_rr2Prefix_le_two_mul_greedyPrefix inst hk
  linarith

/-- Per-queue consequence of Lemmas 6 and 7: each queue of `Π''` individually costs at most
`2 * ∑_{i ∈ Π} c_i`. -/
theorem rr2State_costs_le_two_mul_cheapestPrefix {k : ℕ} (hk : k ≤ n) :
    (rr2State inst k).cost0 inst ≤ 2 * ∑ i ∈ cheapestPrefixSet inst k, inst.cost i ∧
      (rr2State inst k).cost1 inst ≤ 2 * ∑ i ∈ cheapestPrefixSet inst k, inst.cost i := by
  have ⟨h0, h1⟩ := rr2State_costs_le_greedyPrefix inst hk
  have h6 := sum_cost_greedyPrefix_le_two_mul_cheapestPrefix inst hk
  exact ⟨le_trans h0 h6, le_trans h1 h6⟩

end GreedyPrefixAndLemmas67

section TheoremTwo

variable {n B : ℕ} (inst : SSClassInstance n B)

/-- Auxiliary adaptive verification strategy `V'` for block `j` used in the proof of Theorem 2
(`arXiv:2212.02370`, Section 3.2): runs `RR2` for `α_j + β_j` variables in phase 1, then follows
`P₀` or `P₁` on the remaining variables in phase 2. -/
noncomputable def strategyVPrime (j : Fin B) : DecisionTree (Fin n) Bool :=
  strategyVForList inst j (rr2PrefixList inst (inst.alphaLo j + inst.beta j))

/-- `strategyVPrime inst j` is a valid verification strategy for block `j`. -/
theorem isVerifyingStrategy_strategyVPrime (j : Fin B) :
    IsVerifyingStrategy inst j (strategyVPrime inst j) :=
  isVerifyingStrategy_strategyVForList inst j (rr2PrefixList_nodup inst _)
    (rr2PrefixList_length inst (inst.alphaLo_add_beta_le j))

/-- Auxiliary 5-approximation verification bound for `V'` (`arXiv:2212.02370`, proof of Theorem 2):
`E_j(V') ≤ 5 * E_j(OPT_j)`. -/
theorem verifyCost_strategyVPrime_le_five_mul_opt (j : Fin B) :
    verifyCost inst inst.cost j (strategyVPrime inst j) ≤ 5 * optVerifyCost inst inst.cost j := by
  set k := inst.alphaLo j + inst.beta j
  have hk_le : k ≤ n := inst.alphaLo_add_beta_le j
  have hdecomp := verifyCost_strategyVForList_eq_zeroed_add inst j (rr2PrefixList_nodup inst k)
  have hphase2 := verifyCost_strategyVForList_zeroedCost_le_opt inst j
    (rr2PrefixList_nodup inst k) (rr2PrefixList_length inst hk_le)
  have hcor1 := sum_cost_rr2Prefix_le_four_mul_cheapestPrefix inst hk_le
  rw [← phaseOneSet_eq_cheapestPrefixSet inst j] at hcor1
  have hphase1 := blockProb_mul_sum_phaseOneSet_le_opt inst j
  have hprob_nn : 0 ≤ ∑ a ∈ inst.blockSet j, inst.realizationProb a :=
    Finset.sum_nonneg fun a _ ↦ inst.realizationProb_nonneg a
  have hmul : (∑ a ∈ inst.blockSet j, inst.realizationProb a) *
      (∑ i ∈ rr2PrefixSet inst k, inst.cost i) ≤
      4 * ((∑ a ∈ inst.blockSet j, inst.realizationProb a) *
        (∑ i ∈ phaseOneSet inst j, inst.cost i)) := by
    have := mul_le_mul_of_nonneg_left hcor1 hprob_nn
    linarith
  change verifyCost inst inst.cost j (strategyVForList inst j (rr2PrefixList inst k)) ≤ _
  rw [hdecomp]
  change verifyCost inst (zeroedCost inst (rr2PrefixList inst k).toFinset) j
      (strategyVForList inst j (rr2PrefixList inst k)) +
    (∑ a ∈ inst.blockSet j, inst.realizationProb a) *
      (∑ i ∈ rr2PrefixSet inst k, inst.cost i) ≤ _
  linarith

/-- Pointwise bound for Theorem 2: for every block `j` and every realization `a ∈ M_j`,
`C_j(RR2, a) ≤ 4 * ∑_{i ∈ Π} c_i + 2 * C_j''(V', a)`, where `C_j''(V', a)` is the phase-2 cost
of `V'` on `a`. -/
theorem treeCost_strategyRR2_le_four_cheapest_add_two_phaseTwo (j : Fin B) {a : BitString n}
    (ha : a ∈ inst.blockSet j) :
    let k := inst.alphaLo j + inst.beta j
    treeCost inst.cost (strategyRR2 inst) a ≤
      4 * (∑ i ∈ phaseOneSet inst j, inst.cost i) +
        2 * treeCost (zeroedCost inst (rr2PrefixSet inst k)) (strategyVPrime inst j) a := by
  set k := inst.alphaLo j + inst.beta j
  have hk_le : k ≤ n := inst.alphaLo_add_beta_le j
  set lA := rr2PrefixList inst k
  have hlA_nd : lA.Nodup := rr2PrefixList_nodup inst k
  have hlA_len : lA.length = k := rr2PrefixList_length inst hk_le
  have hlA_eq : lA = (rr2State inst k).seq := rr2Order_take inst k hk_le
  have hinv_k := rr2State_inv inst k hk_le
  obtain ⟨t, htle, hcost_RR2, _, _, hmin_RR2⟩ :=
    nonAdaptiveEvalTree_prefix_stop inst inst.cost j (rr2Order_perm inst) ha
  rw [strategyRR2, hcost_RR2]
  have hV'_zeroed_nn : 0 ≤ treeCost (zeroedCost inst (rr2PrefixSet inst k))
      (strategyVPrime inst j) a :=
    treeCost_nonneg (zeroedCost_nonneg inst _) _ a
  by_cases htk : t ≤ k
  · -- `RR2` stops within phase 1 (`t ≤ k`): cost ≤ ∑_{Π''} c_i ≤ 4 ∑_Π c_i
    have htake_sub : ((rr2Order inst).take t).toFinset ⊆ rr2PrefixSet inst k := by
      intro x hx
      unfold rr2PrefixSet rr2PrefixList
      rw [List.mem_toFinset] at hx ⊢
      have hprefix : ((rr2Order inst).take k).take t = (rr2Order inst).take t := by
        rw [List.take_take, Nat.min_eq_left htk]
      rw [← hprefix] at hx
      exact List.mem_of_mem_take hx
    have hnd_t : ((rr2Order inst).take t).Nodup :=
      ((rr2Order_perm inst).nodup_iff.mpr (List.nodup_finRange n)).take
    have hle_k : (((rr2Order inst).take t).map inst.cost).sum ≤
        ∑ i ∈ rr2PrefixSet inst k, inst.cost i := by
      rw [← List.sum_toFinset _ hnd_t]
      exact Finset.sum_le_sum_of_subset_of_nonneg htake_sub (fun i _ _ ↦ inst.cost_nonneg i)
    have hcor1 := sum_cost_rr2Prefix_le_four_mul_cheapestPrefix inst hk_le
    rw [← phaseOneSet_eq_cheapestPrefixSet inst j] at hcor1
    linarith
  · -- `RR2` stops in phase 2 (`k < t`, so `t = t' + 1` with `k ≤ t' < n`)
    push Not at htk
    cases t with
    | zero => omega
    | succ t' =>
      have hkt' : k ≤ t' := Nat.le_of_lt_succ htk
      have hlen_ord : (rr2Order inst).length = n := by
        rw [(rr2Order_perm inst).length_eq, List.length_finRange]
      have ht'_lt : t' < n := by omega
      have hinv := rr2State_inv inst t' (le_of_lt ht'_lt)
      set s := rr2State inst t'
      have hslen : s.seq.length < n := by rw [hinv.len]; exact ht'_lt
      have hseq_eq : (rr2Order inst).take t' = s.seq := rr2Order_take inst t' (le_of_lt ht'_lt)
      have hnot_done : ¬(inst.alphaLo j ≤ countOnes s.seq a ∧
        inst.beta j ≤ countZeros s.seq a) := by
        rw [← hseq_eq]
        exact hmin_RR2 t' (Nat.lt_succ_self t')
      have hmono := rr2State_mono inst hkt' (le_of_lt ht'_lt)
      have hlA_sub_seq : ∀ u ∈ lA, u ∈ s.seq := by
        intro u hu
        rw [hlA_eq, ← hmono.1] at hu
        exact List.mem_of_mem_take hu
      have hcnt1_le : countOnes lA a ≤ countOnes s.seq a := by
        rw [countOnes_eq_card_filter_toFinset hlA_nd, countOnes_eq_card_filter_toFinset hinv.nodup]
        refine Finset.card_le_card fun i hi ↦ ?_
        simp only [Finset.mem_filter, List.mem_toFinset] at hi ⊢
        exact ⟨hlA_sub_seq i hi.1, hi.2⟩
      have hcnt0_le : countZeros lA a ≤ countZeros s.seq a := by
        rw [countZeros_eq_card_filter_toFinset hlA_nd,
          countZeros_eq_card_filter_toFinset hinv.nodup]
        refine Finset.card_le_card fun i hi ↦ ?_
        simp only [Finset.mem_filter, List.mem_toFinset] at hi ⊢
        exact ⟨hlA_sub_seq i hi.1, hi.2⟩
      have hnot_both : ¬(inst.alphaLo j ≤ countOnes lA a ∧ inst.beta j ≤ countZeros lA a) := by
        intro ⟨h1, h0⟩
        exact hnot_done ⟨le_trans h1 hcnt1_le, le_trans h0 hcnt0_le⟩
      have h2 := sum_rr2Order_take_succ_le_two_mul inst t' ht'_lt
      have hq_bounds := rr2State_costs_le_two_mul_cheapestPrefix inst hk_le
      have hlA_zero : (lA.map (zeroedCost inst (rr2PrefixSet inst k))).sum = 0 := by
        refine List.sum_eq_zero fun x hx ↦ ?_
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        exact zeroedCost_of_mem inst (List.mem_toFinset.mpr hi)
      have hV'_eq := treeCost_strategyVForList inst (zeroedCost inst (rr2PrefixSet inst k)) j lA a
      change treeCost (zeroedCost inst (rr2PrefixSet inst k)) (strategyVPrime inst j) a = _
        at hV'_eq
      rw [hlA_zero, zero_add] at hV'_eq
      simp only [hnot_both, ↓reduceIte] at hV'_eq
      have ha_counts := (inst.mem_blockSet_iff_counts j a).mp ha
      by_cases h1 : inst.alphaLo j ≤ countOnes lA a
      · -- Subcase 2a: `V'` needs more 0's and scans `P₀ \ lA` in phase 2
        have hrem0 : inst.beta j - countZeros lA a ≤
            countZeros ((permP0 inst).filter (· ∉ lA)) a := by
          have hsp := countZeros_add_filter_notMem hlA_nd (permP0_perm inst) a
          omega
        obtain ⟨m0, _, hm0_cost, hm0_cnt, _⟩ :=
          seqKZerosTree_prefix_stop (zeroedCost inst (rr2PrefixSet inst k))
            ((permP0 inst).filter (· ∉ lA)) (inst.beta j - countZeros lA a) hrem0
        set π' := ((permP0 inst).filter (· ∉ lA)).take m0
        have hπ'_nd : π'.Nodup := ((permP0_nodup inst).filter _).take
        have hπ'_disj_lA : ∀ x ∈ π', x ∉ lA := fun x hx ↦ by
          simpa using (List.mem_filter.mp (List.mem_of_mem_take hx)).2
        have hV'_val : treeCost (zeroedCost inst (rr2PrefixSet inst k)) (strategyVPrime inst j) a =
            ∑ i ∈ π'.toFinset, inst.cost i := by
          rw [hV'_eq]
          simp only [h1, ↓reduceIte]
          rw [hm0_cost, ← List.sum_toFinset _ hπ'_nd]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hni : i ∉ rr2PrefixSet inst k := by
            unfold rr2PrefixSet
            rw [List.mem_toFinset]
            exact hπ'_disj_lA i (List.mem_toFinset.mp hi)
          exact zeroedCost_of_notMem inst hni
        have hex_u : ∃ u ∈ π', u ∉ s.seq := by
          by_contra hall
          push Not at hall
          have h0_ge : inst.beta j ≤ countZeros s.seq a := by
            rw [countZeros_eq_card_filter_toFinset hinv.nodup]
            have hdisj : Disjoint (lA.toFinset.filter fun i ↦ a i = false)
                (π'.toFinset.filter fun i ↦ a i = false) := by
              rw [Finset.disjoint_left]
              intro x hx1 hx2
              exact hπ'_disj_lA x (List.mem_toFinset.mp (Finset.mem_filter.mp hx2).1)
                (List.mem_toFinset.mp (Finset.mem_filter.mp hx1).1)
            have hsub : (lA.toFinset.filter fun i ↦ a i = false) ∪
                (π'.toFinset.filter fun i ↦ a i = false) ⊆
                s.seq.toFinset.filter fun i ↦ a i = false := by
              intro x hx
              simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset] at hx ⊢
              rcases hx with ⟨hxp, hxa⟩ | ⟨hxp', hxa⟩
              · exact ⟨hlA_sub_seq x hxp, hxa⟩
              · exact ⟨hall x hxp', hxa⟩
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_union_of_disjoint hdisj, ← countZeros_eq_card_filter_toFinset hlA_nd,
              ← countZeros_eq_card_filter_toFinset hπ'_nd] at hcard
            omega
          exact hnot_done ⟨le_trans h1 hcnt1_le, h0_ge⟩
        obtain ⟨u, huπ', hus⟩ := hex_u
        have h0ex := exists_untested_of_length_lt (permP0_perm inst) hslen
        set x0 := nextUntested (permP0 inst) s.seq h0ex
        have hx0_nt : x0 ∉ s.seq := nextUntested_notMem _ _ h0ex
        have hx0_not_lA : x0 ∉ lA := fun hm ↦ hx0_nt (hlA_sub_seq x0 hm)
        have hx0_le_u : (permP0 inst).idxOf x0 ≤ (permP0 inst).idxOf u :=
          idxOf_nextUntested_le h0ex (mem_permP0 inst u) hus
        have hx0_mem : x0 ∈ π' :=
          mem_take_filter_of_idxOf_le (permP0_nodup inst) lA m0 (mem_permP0 inst x0) hx0_not_lA
            huπ' hx0_le_u
        have hsub_s0 : insert x0 s.s0 ⊆ (rr2State inst k).s0 ∪ π'.toFinset := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzs0
          · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hx0_mem)
          · by_cases hzlA : z ∈ lA
            · have hz_un : z ∈ (rr2State inst k).s0 ∪ (rr2State inst k).s1 := by
                rw [hinv_k.union_eq, ← hlA_eq, List.mem_toFinset]
                exact hzlA
              rcases Finset.mem_union.mp hz_un with hz0 | hz1
              · exact Finset.mem_union_left _ hz0
              · exact absurd (hmono.2.2 hz1) (Finset.disjoint_left.mp hinv.disj01 hzs0)
            · have hz_lt : (permP0 inst).idxOf z < (permP0 inst).idxOf x0 :=
                hinv.ord0 z hzs0 x0 hx0_nt
              exact Finset.mem_union_right _ (List.mem_toFinset.mpr
                (mem_take_filter_of_idxOf_le (permP0_nodup inst) lA m0 (mem_permP0 inst z)
                  hzlA hx0_mem (le_of_lt hz_lt)))
        have hx0_not_s0 : x0 ∉ s.s0 := fun hm ↦
          hx0_nt (List.mem_toFinset.mp (hinv.union_eq ▸ Finset.mem_union_left _ hm))
        have hdisj_k0_π' : Disjoint (rr2State inst k).s0 π'.toFinset := by
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          have hzlA : z ∈ lA := by
            rw [hlA_eq, ← List.mem_toFinset, ← hinv_k.union_eq]
            exact Finset.mem_union_left _ hz1
          exact hπ'_disj_lA z (List.mem_toFinset.mp hz2) hzlA
        have hK0_le : s.cost0 inst + inst.cost x0 ≤
            (rr2State inst k).cost0 inst + ∑ i ∈ π'.toFinset, inst.cost i := by
          rw [RR2State.cost0, RR2State.cost0, add_comm (∑ i ∈ s.s0, _),
            ← Finset.sum_insert hx0_not_s0, ← Finset.sum_union hdisj_k0_π']
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub_s0 (fun i _ _ ↦ inst.cost_nonneg i)
        have hk0_le : (rr2State inst k).cost0 inst ≤ 2 * ∑ i ∈ phaseOneSet inst j, inst.cost i := by
          rw [phaseOneSet_eq_cheapestPrefixSet inst j]
          exact hq_bounds.1
        dsimp only
        rw [hV'_val]
        linarith [h2.1]
      · -- Subcase 2b: `V'` needs more 1's and scans `P₁ \ lA` in phase 2
        have hrem1 : inst.alphaLo j - countOnes lA a ≤
            countOnes ((permP1 inst).filter (· ∉ lA)) a := by
          have hsp := countOnes_add_filter_notMem hlA_nd (permP1_perm inst) a
          omega
        obtain ⟨m1, _, hm1_cost, hm1_cnt, _⟩ :=
          seqKOnesTree_prefix_stop (zeroedCost inst (rr2PrefixSet inst k))
            ((permP1 inst).filter (· ∉ lA)) (inst.alphaLo j - countOnes lA a) hrem1
        set π' := ((permP1 inst).filter (· ∉ lA)).take m1
        have hπ'_nd : π'.Nodup := ((permP1_nodup inst).filter _).take
        have hπ'_disj_lA : ∀ x ∈ π', x ∉ lA := fun x hx ↦ by
          simpa using (List.mem_filter.mp (List.mem_of_mem_take hx)).2
        have hV'_val : treeCost (zeroedCost inst (rr2PrefixSet inst k)) (strategyVPrime inst j) a =
            ∑ i ∈ π'.toFinset, inst.cost i := by
          rw [hV'_eq]
          simp only [h1, ↓reduceIte]
          rw [hm1_cost, ← List.sum_toFinset _ hπ'_nd]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hni : i ∉ rr2PrefixSet inst k := by
            unfold rr2PrefixSet
            rw [List.mem_toFinset]
            exact hπ'_disj_lA i (List.mem_toFinset.mp hi)
          exact zeroedCost_of_notMem inst hni
        have h0_lA : inst.beta j ≤ countZeros lA a := by
          have hlen := countOnes_add_countZeros lA a
          rw [hlA_len] at hlen
          omega
        have hex_u : ∃ u ∈ π', u ∉ s.seq := by
          by_contra hall
          push Not at hall
          have h1_ge : inst.alphaLo j ≤ countOnes s.seq a := by
            rw [countOnes_eq_card_filter_toFinset hinv.nodup]
            have hdisj : Disjoint (lA.toFinset.filter fun i ↦ a i = true)
                (π'.toFinset.filter fun i ↦ a i = true) := by
              rw [Finset.disjoint_left]
              intro x hx1 hx2
              exact hπ'_disj_lA x (List.mem_toFinset.mp (Finset.mem_filter.mp hx2).1)
                (List.mem_toFinset.mp (Finset.mem_filter.mp hx1).1)
            have hsub : (lA.toFinset.filter fun i ↦ a i = true) ∪
                (π'.toFinset.filter fun i ↦ a i = true) ⊆
                s.seq.toFinset.filter fun i ↦ a i = true := by
              intro x hx
              simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset] at hx ⊢
              rcases hx with ⟨hxp, hxa⟩ | ⟨hxp', hxa⟩
              · exact ⟨hlA_sub_seq x hxp, hxa⟩
              · exact ⟨hall x hxp', hxa⟩
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_union_of_disjoint hdisj, ← countOnes_eq_card_filter_toFinset hlA_nd,
              ← countOnes_eq_card_filter_toFinset hπ'_nd] at hcard
            omega
          exact hnot_done ⟨h1_ge, le_trans h0_lA hcnt0_le⟩
        obtain ⟨u, huπ', hus⟩ := hex_u
        have h1ex := exists_untested_of_length_lt (permP1_perm inst) hslen
        set x1 := nextUntested (permP1 inst) s.seq h1ex
        have hx1_nt : x1 ∉ s.seq := nextUntested_notMem _ _ h1ex
        have hx1_not_lA : x1 ∉ lA := fun hm ↦ hx1_nt (hlA_sub_seq x1 hm)
        have hx1_le_u : (permP1 inst).idxOf x1 ≤ (permP1 inst).idxOf u :=
          idxOf_nextUntested_le h1ex (mem_permP1 inst u) hus
        have hx1_mem : x1 ∈ π' :=
          mem_take_filter_of_idxOf_le (permP1_nodup inst) lA m1 (mem_permP1 inst x1) hx1_not_lA
            huπ' hx1_le_u
        have hsub_s1 : insert x1 s.s1 ⊆ (rr2State inst k).s1 ∪ π'.toFinset := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzs1
          · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hx1_mem)
          · by_cases hzlA : z ∈ lA
            · have hz_un : z ∈ (rr2State inst k).s0 ∪ (rr2State inst k).s1 := by
                rw [hinv_k.union_eq, ← hlA_eq, List.mem_toFinset]
                exact hzlA
              rcases Finset.mem_union.mp hz_un with hz0 | hz1
              · exact absurd (hmono.2.1 hz0) (Finset.disjoint_right.mp hinv.disj01 hzs1)
              · exact Finset.mem_union_left _ hz1
            · have hz_lt : (permP1 inst).idxOf z < (permP1 inst).idxOf x1 :=
                hinv.ord1 z hzs1 x1 hx1_nt
              exact Finset.mem_union_right _ (List.mem_toFinset.mpr
                (mem_take_filter_of_idxOf_le (permP1_nodup inst) lA m1 (mem_permP1 inst z)
                  hzlA hx1_mem (le_of_lt hz_lt)))
        have hx1_not_s1 : x1 ∉ s.s1 := fun hm ↦
          hx1_nt (List.mem_toFinset.mp (hinv.union_eq ▸ Finset.mem_union_right _ hm))
        have hdisj_k1_π' : Disjoint (rr2State inst k).s1 π'.toFinset := by
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          have hzlA : z ∈ lA := by
            rw [hlA_eq, ← List.mem_toFinset, ← hinv_k.union_eq]
            exact Finset.mem_union_right _ hz1
          exact hπ'_disj_lA z (List.mem_toFinset.mp hz2) hzlA
        have hK1_le : s.cost1 inst + inst.cost x1 ≤
            (rr2State inst k).cost1 inst + ∑ i ∈ π'.toFinset, inst.cost i := by
          rw [RR2State.cost1, RR2State.cost1, add_comm (∑ i ∈ s.s1, _),
            ← Finset.sum_insert hx1_not_s1, ← Finset.sum_union hdisj_k1_π']
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub_s1 (fun i _ _ ↦ inst.cost_nonneg i)
        have hk1_le : (rr2State inst k).cost1 inst ≤ 2 * ∑ i ∈ phaseOneSet inst j, inst.cost i := by
          rw [phaseOneSet_eq_cheapestPrefixSet inst j]
          exact hq_bounds.2
        dsimp only
        rw [hV'_val]
        linarith [h2.2]

/-- Verification 6-approximation bound for `RR2` (`arXiv:2212.02370`, proof of Theorem 2):
for every block `j`, `E_j(RR2) ≤ 6 * E_j(OPT_j)`. -/
theorem verifyCost_strategyRR2_le_six_mul_opt (j : Fin B) :
    verifyCost inst inst.cost j (strategyRR2 inst) ≤ 6 * optVerifyCost inst inst.cost j := by
  set k := inst.alphaLo j + inst.beta j
  have hk_le : k ≤ n := inst.alphaLo_add_beta_le j
  have hsum_pt : verifyCost inst inst.cost j (strategyRR2 inst) ≤
      4 * ((∑ a ∈ inst.blockSet j, inst.realizationProb a) *
        (∑ i ∈ phaseOneSet inst j, inst.cost i)) +
      2 * verifyCost inst (zeroedCost inst (rr2PrefixSet inst k)) j (strategyVPrime inst j) := by
    rw [verifyCost_eq_sum, verifyCost_eq_sum,
      Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    have hpt := treeCost_strategyRR2_le_four_cheapest_add_two_phaseTwo inst j ha
    have hp := inst.realizationProb_nonneg a
    have hmul := mul_le_mul_of_nonneg_right hpt hp
    linarith
  have hphase1 := blockProb_mul_sum_phaseOneSet_le_opt inst j
  have hphase2 := verifyCost_strategyVForList_zeroedCost_le_opt inst j
    (rr2PrefixList_nodup inst k) (rr2PrefixList_length inst hk_le)
  change verifyCost inst (zeroedCost inst (rr2PrefixSet inst k)) j (strategyVPrime inst j) ≤
    optVerifyCost inst inst.cost j at hphase2
  linarith

/-- **Theorem 2** (`thm:2`, `arXiv:2212.02370`):
`RR2` is a 6-approximation non-adaptive evaluation strategy for `f`:
`E(RR2) ≤ 6 * E(OPT)`. -/
theorem evalCost_strategyRR2_le_six_mul_opt :
    evalCost inst (strategyRR2 inst) ≤ 6 * optEvalCost inst := by
  calc evalCost inst (strategyRR2 inst)
      = ∑ j : Fin B, verifyCost inst inst.cost j (strategyRR2 inst) :=
        evalCost_eq_sum_verifyCost inst (strategyRR2 inst)
    _ ≤ ∑ j : Fin B, 6 * optVerifyCost inst inst.cost j :=
        Finset.sum_le_sum fun j _ ↦ verifyCost_strategyRR2_le_six_mul_opt inst j
    _ = 6 * ∑ j : Fin B, optVerifyCost inst inst.cost j := by rw [← Finset.mul_sum]
    _ ≤ 6 * optEvalCost inst :=
        mul_le_mul_of_nonneg_left (sum_optVerifyCost_le_optEvalCost inst) (by norm_num)

/-- Direct universal formulation of Theorem 2: for every adaptive evaluation strategy `T`,
`E(RR2) ≤ 6 * E(T)`. -/
theorem evalCost_strategyRR2_le_six_mul {T : DecisionTree (Fin n) (Fin B)}
    (hT : IsEvaluationStrategy inst T) :
    evalCost inst (strategyRR2 inst) ≤ 6 * evalCost inst T :=
  le_trans (evalCost_strategyRR2_le_six_mul_opt inst)
    (mul_le_mul_of_nonneg_left (optEvalCost_le inst hT) (by norm_num))

end TheoremTwo

section NonVacuityWitness

/-- Concrete non-degenerate SSClass instance with `n = 4` variables, `B = 3` scoring blocks
`[0, 1]`, `[2, 2]`, `[3, 4]`, distinct positive costs `[1, 2, 3, 5]`, and distinct interior
probabilities `[1/5, 2/5, 3/5, 4/5]`. -/
noncomputable def nondegenerateInstance : SSClassInstance 4 3 where
  alpha := ![0, 2, 3, 5]
  alpha_zero := rfl
  alpha_last := rfl
  alpha_strictMono := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    change i < j at hij
    rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | j <;>
      first | omega | simp
  cost := ![1, 2, 3, 5]
  cost_pos := by
    rintro ⟨_ | _ | _ | _ | i, hi⟩ <;> first | omega | norm_num
  prob := ![1 / 5, 2 / 5, 3 / 5, 4 / 5]
  prob_nonneg := by
    rintro ⟨_ | _ | _ | _ | i, hi⟩ <;> first | omega | norm_num
  prob_le_one := by
    rintro ⟨_ | _ | _ | _ | i, hi⟩ <;> first | omega | norm_num

/-- Joint non-vacuity witness confirming that all hypotheses of Theorems 1 and 2 are simultaneously
inhabited on the concrete non-degenerate 4-variable, 3-block instance `nondegenerateInstance`,
with both `RR` and `RR2` valid non-adaptive 6-approximations. -/
theorem main_theorems_nonvacuous :
    ∃ inst : SSClassInstance 4 3,
      IsNonAdaptive (strategyRR inst) ∧
      IsEvaluationStrategy inst (strategyRR inst) ∧
      evalCost inst (strategyRR inst) ≤ 6 * optEvalCost inst ∧
      IsNonAdaptive (strategyRR2 inst) ∧
      IsEvaluationStrategy inst (strategyRR2 inst) ∧
      evalCost inst (strategyRR2 inst) ≤ 6 * optEvalCost inst :=
  ⟨nondegenerateInstance,
    isNonAdaptive_strategyRR nondegenerateInstance,
    isEvaluationStrategy_strategyRR nondegenerateInstance,
    evalCost_strategyRR_le_six_mul_opt nondegenerateInstance,
    isNonAdaptive_strategyRR2 nondegenerateInstance,
    isEvaluationStrategy_strategyRR2 nondegenerateInstance,
    evalCost_strategyRR2_le_six_mul_opt nondegenerateInstance⟩

end NonVacuityWitness

end Papers.arxiv_2212_02370
