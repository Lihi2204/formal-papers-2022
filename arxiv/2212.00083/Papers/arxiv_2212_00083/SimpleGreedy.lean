module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miranda Christ, Mihalis Yannakakis, "The
   Smoothed Complexity of Policy Iteration for Markov Decision Processes", arXiv:2212.00083,
   https://arxiv.org/abs/2212.00083. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
public import PaperLib.Probability.Control.AbsorbingMDP

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.1: Simple Construction and Hybrid Policy Iteration (`arXiv:2212.00083`)

Formalizes the simple MDP construction, hybrid policy iteration, the binary-counter invariant,
Propositions 1–4, Lemma 1, Properties 1–2, and Theorem 1 (`greedy.tex:10-200`).

## Main definitions

* `Papers.arxiv_2212_00083.SimpleState`, `Papers.arxiv_2212_00083.SimpleAction`,
  `Papers.arxiv_2212_00083.simpleMDP`: the base MDP of `fig:base_mdp_greedy`.
* `Papers.arxiv_2212_00083.IsHybridStep`: hybrid policy iteration (`greedy.tex:15-22`).
* `Papers.arxiv_2212_00083.SimpleInvariant`, `Papers.arxiv_2212_00083.simpleAllZeroPolicy`,
  `Papers.arxiv_2212_00083.bitVal`: the three-phase invariant and binary counter value.

## Main results

* `Papers.arxiv_2212_00083.prop_simple_rew1` (`prop:b_i-rew1`),
  `Papers.arxiv_2212_00083.prop_simple_rew2` (`prop:b_i-rew2`),
  `Papers.arxiv_2212_00083.prop_simple_rew3` (`prop:b_i-rew3`),
  `Papers.arxiv_2212_00083.prop_simple_rew4` (`prop:b_i-rew4`): value bounds under the invariant.
* `Papers.arxiv_2212_00083.lemma_simple_phases` (`lemma:phases`): exact switchable set under the
  invariant.
* `Papers.arxiv_2212_00083.simple_three_phase_round`: Properties 1 & 2 and 3-step increment.
* `Papers.arxiv_2212_00083.theorem_hybrid` (`thm:hybrid`): hybrid PI takes `3 * (2 ^ n - 1)`
  switches (at least `2 ^ n` iterations for `n ≥ 1`) from `π_0` to reach the optimal policy.
-/

public section

namespace Papers.arxiv_2212_00083

open PaperLib.Probability.Control

/-- States of the simple construction (`greedy.tex:26-33`, `fig:base_mdp_greedy`). -/
inductive SimpleState (n : ℕ) : Type
  | b (i : Fin n)
  | c (i : Fin n)
  | d (i : Fin n)
  | w (i : Fin (n + 1))
  | dTop
  | cTop
  | sink
  deriving DecidableEq

/-- Equivalence packaging `SimpleState n` as a finite sum type. -/
def simpleStateEquiv (n : ℕ) :
    SimpleState n ≃ Fin n ⊕ Fin n ⊕ Fin n ⊕ Fin (n + 1) ⊕ Fin 3 where
  toFun | .b i => .inl i | .c i => .inr (.inl i) | .d i => .inr (.inr (.inl i))
        | .w i => .inr (.inr (.inr (.inl i))) | .dTop => .inr (.inr (.inr (.inr 0)))
        | .cTop => .inr (.inr (.inr (.inr 1))) | .sink => .inr (.inr (.inr (.inr 2)))
  invFun | .inl i => .b i | .inr (.inl i) => .c i | .inr (.inr (.inl i)) => .d i
         | .inr (.inr (.inr (.inl i))) => .w i | .inr (.inr (.inr (.inr ⟨0, _⟩))) => .dTop
         | .inr (.inr (.inr (.inr ⟨1, _⟩))) => .cTop | .inr (.inr (.inr (.inr ⟨2, _⟩))) => .sink
  left_inv s := by cases s <;> rfl
  right_inv x := by
    rcases x with _ | _ | _ | _ | ⟨k, hk⟩ <;> try rfl
    match k, hk with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl

instance instFintypeSimpleState (n : ℕ) : Fintype (SimpleState n) :=
  Fintype.ofEquiv _ (simpleStateEquiv n).symm

/-- Actions available at each state of `SimpleState n`. -/
abbrev SimpleAction (n : ℕ) : SimpleState n → Type
  | .b _ => Bool
  | .c _ => Bool
  | .d _ => Bool
  | .w i => Option { j : Fin n // i.val ≤ j.val }
  | .dTop => Unit
  | .cTop => Unit
  | .sink => Unit

instance instDecidableEqSimpleAction (n : ℕ) (s : SimpleState n) :
    DecidableEq (SimpleAction n s) := by
  cases s <;> dsimp [SimpleAction] <;> infer_instance

instance instFintypeSimpleAction (n : ℕ) (s : SimpleState n) : Fintype (SimpleAction n s) := by
  cases s <;> dsimp [SimpleAction] <;> infer_instance

/-- Next `d`-state after `b i`: `d (i + 1)` if `i + 1 < n`, else `dTop` (`d_{n+1}`). -/
def simpleNextD {n : ℕ} (i : Fin n) : SimpleState n :=
  if h : i.val + 1 < n then .d ⟨i.val + 1, h⟩ else .dTop

/-- Deterministic transition target for each state and action of the simple construction. -/
def simpleTarget {n : ℕ} : (s : SimpleState n) → SimpleAction n s → SimpleState n
  | .b i, false => .w i.succ
  | .b i, true => simpleNextD i
  | .c i, false => .w i.succ
  | .c i, true => .b i
  | .d i, false => .w i.succ
  | .d i, true => .c i
  | .w _, none => .sink
  | .w _, some j => .b j.1
  | .dTop, () => .cTop
  | .cTop, () => .sink
  | .sink, () => .sink

/-- Immediate reward for each state and action of the simple construction (`greedy.tex:28-33`). -/
def simpleReward {n : ℕ} (r : Fin n → ℝ) (ε : ℝ) : (s : SimpleState n) → SimpleAction n s → ℝ
  | .b i, true => r i
  | .b _, false => 0
  | .c _, true => -ε
  | .c _, false => 0
  | .d _, true => -ε
  | .d _, false => 0
  | .w _, _ => 0
  | .dTop, () => -ε
  | .cTop, () => -ε
  | .sink, () => 0

/-- The simple construction MDP (`greedy.tex:24-33`, `fig:base_mdp_greedy`). -/
def simpleMDP (n : ℕ) (r : Fin n → ℝ) (ε : ℝ) :
    AbsorbingMDP (SimpleState n) (SimpleAction n) ℝ where
  sinks := {.sink}
  prob s a s' := if s = .sink then 0 else if s' = simpleTarget s a then 1 else 0
  reward := simpleReward r ε
  prob_nonneg _ _ _ := by split_ifs <;> norm_num
  prob_sum s hs _ := by simp [show s ≠ .sink by simpa using hs]
  prob_sink s hs _ _ := by simp [show s = .sink by simpa using hs]
  reward_sink s hs _ := by
    have heq : s = .sink := by simpa using hs
    subst heq; rfl

/-- Rank function certifying acyclicity of every policy on `simpleMDP`. -/
private def simpleRank {n : ℕ} : SimpleState n → ℕ
  | .sink => 0
  | .cTop => 1
  | .dTop => 2
  | .w i => if i.val < n then 4 * (n - i.val) + 5 else 3
  | .b i => 4 * (n - i.val) + 2
  | .c i => 4 * (n - i.val) + 3
  | .d i => 4 * (n - i.val) + 4

/-- Every action at every non-sink state strictly decreases `simpleRank`. -/
private theorem simpleRank_target_lt {n : ℕ} {s : SimpleState n} (hs : s ≠ .sink)
    (a : SimpleAction n s) : simpleRank (simpleTarget s a) < simpleRank s := by
  cases s with
  | b i =>
    cases a
    · simp only [simpleTarget, simpleRank, Fin.val_succ]; split_ifs <;> omega
    · simp only [simpleTarget, simpleNextD]; split_ifs <;> simp only [simpleRank] <;> omega
  | c i =>
    cases a
    · simp only [simpleTarget, simpleRank, Fin.val_succ]; split_ifs <;> omega
    · simp only [simpleTarget, simpleRank]; omega
  | d i =>
    cases a
    · simp only [simpleTarget, simpleRank, Fin.val_succ]; split_ifs <;> omega
    · simp only [simpleTarget, simpleRank]; omega
  | w i =>
    cases a with
    | none => simp only [simpleTarget, simpleRank]; split_ifs <;> omega
    | some j =>
      have hilt : i.val < n := lt_of_le_of_lt j.2 j.1.isLt
      simp only [simpleTarget, simpleRank, hilt, ↓reduceIte]
      have := j.2; omega
  | dTop => cases a; simp [simpleTarget, simpleRank]
  | cTop => cases a; simp [simpleTarget, simpleRank]
  | sink => exact absurd rfl hs

/-- Every positional policy of `simpleMDP` is proper. -/
theorem simpleMDP_isProper (n : ℕ) (r : Fin n → ℝ) (ε : ℝ)
    (π : AbsorbingMDP.Policy (SimpleState n) (SimpleAction n)) :
    (simpleMDP n r ε).IsProper π := by
  refine (simpleMDP n r ε).isProper_of_rank π simpleRank fun s hs ↦ ?_
  have hne : s ≠ .sink := by simpa [simpleMDP] using hs
  refine ⟨simpleTarget s (π s), by simp [simpleMDP, hne], ?_⟩
  by_cases ht : simpleTarget s (π s) = .sink
  · left; simp [simpleMDP, ht]
  · right; exact simpleRank_target_lt hne (π s)

theorem simpleMDP_val_eq (n : ℕ) (r : Fin n → ℝ) (ε : ℝ)
    (π : AbsorbingMDP.Policy (SimpleState n) (SimpleAction n)) {s : SimpleState n}
    (hs : s ≠ .sink) :
    (simpleMDP n r ε).val π s =
      simpleReward r ε s (π s) + (simpleMDP n r ε).val π (simpleTarget s (π s)) := by
  have h := (simpleMDP_isProper n r ε π).val_eq_bellman s
  simpa [simpleMDP, hs] using h

theorem simpleMDP_appeal_eq (n : ℕ) (r : Fin n → ℝ) (ε : ℝ)
    (π : AbsorbingMDP.Policy (SimpleState n) (SimpleAction n)) {s : SimpleState n} (hs : s ≠ .sink)
    (a : SimpleAction n s) :
    (simpleMDP n r ε).appeal π s a =
      simpleReward r ε s a + (simpleMDP n r ε).val π (simpleTarget s a) := by
  rw [AbsorbingMDP.appeal_eq]
  simp [simpleMDP, hs]

theorem simpleMDP_val_sink (n : ℕ) (r : Fin n → ℝ) (ε : ℝ)
    (π : AbsorbingMDP.Policy (SimpleState n) (SimpleAction n)) :
    (simpleMDP n r ε).val π .sink = 0 :=
  (simpleMDP_isProper n r ε π).val_sink (by simp [simpleMDP])

theorem simpleMDP_val_cTop (n : ℕ) (r : Fin n → ℝ) (ε : ℝ)
    (π : AbsorbingMDP.Policy (SimpleState n) (SimpleAction n)) :
    (simpleMDP n r ε).val π .cTop = -ε := by
  rw [simpleMDP_val_eq n r ε π (by simp)]; simp [simpleTarget, simpleReward, simpleMDP_val_sink]

theorem simpleMDP_val_dTop (n : ℕ) (r : Fin n → ℝ) (ε : ℝ)
    (π : AbsorbingMDP.Policy (SimpleState n) (SimpleAction n)) :
    (simpleMDP n r ε).val π .dTop = -2 * ε := by
  rw [simpleMDP_val_eq n r ε π (by simp)]
  simp only [simpleTarget, simpleReward, simpleMDP_val_cTop]; ring

theorem simpleMDP_val_wLast (n : ℕ) (r : Fin n → ℝ) (ε : ℝ)
    (π : AbsorbingMDP.Policy (SimpleState n) (SimpleAction n)) :
    (simpleMDP n r ε).val π (.w (Fin.last n)) = 0 := by
  have hpi : π (.w (Fin.last n)) = none := by
    cases h : π (.w (Fin.last n)) with
    | none => rfl | some j => exact absurd j.2 (not_le.mpr j.1.isLt)
  rw [simpleMDP_val_eq n r ε π (by simp), hpi]
  simp [simpleTarget, simpleReward, simpleMDP_val_sink]

/-! ### Hybrid policy iteration (`greedy.tex:15-22`) -/

/-- Predicate expressing that `s` is not a bit state `b i`. -/
@[expose] def IsNonBit {n : ℕ} : SimpleState n → Prop
  | .b _ => False
  | _ => True

/-- **Definition (hybrid policy iteration, `greedy.tex:15-22`)**. -/
@[expose] def IsHybridStep (n : ℕ) (r : Fin n → ℝ) (ε : ℝ)
    (π π' : AbsorbingMDP.Policy (SimpleState n) (SimpleAction n)) : Prop :=
  let M := simpleMDP n r ε
  (∀ s : SimpleState n, IsNonBit s →
    (¬M.Switchable π s → π' s = π s) ∧
    (M.Switchable π s → ∀ a : SimpleAction n s, M.appeal π s a ≤ M.appeal π s (π' s))) ∧
  (∀ i : Fin n,
    (¬M.Switchable π (.b i) → π' (.b i) = π (.b i)) ∧
    (M.Switchable π (.b i) → π (.b i) = true → π' (.b i) = false) ∧
    (M.Switchable π (.b i) → π (.b i) = false →
      (π' (.b i) = true ↔
        (∀ s, IsNonBit s → ¬M.Switchable π s) ∧ ∀ j : Fin n, j < i → π (.b j) = true)))

/-! ### Invariant, canonical policies, and binary counter (`greedy.tex:58-72`) -/

/-- The binary-counter invariant of the simple construction (`greedy.tex:58-60`). -/
def SimpleInvariant (n : ℕ) (π : AbsorbingMDP.Policy (SimpleState n) (SimpleAction n)) : Prop :=
  (∀ i : Fin n, π (.c i) = π (.b i) ∧ π (.d i) = π (.b i)) ∧
  (∀ i : Fin (n + 1),
    (∀ j : Fin n, i.val ≤ j.val → π (.b j) = false) → π (.w i) = none) ∧
  (∀ (i : Fin (n + 1)) (l : Fin n) (hil : i.val ≤ l.val),
    π (.b l) = true → (∀ j : Fin n, i.val ≤ j.val → j < l → π (.b j) = false) →
    π (.w i) = some ⟨l, hil⟩)

/-- Canonical policy realizing a bit configuration `bits : Fin n → Bool` under `SimpleInvariant`. -/
def simplePolicyOfBits (n : ℕ) (bits : Fin n → Bool) :
    AbsorbingMDP.Policy (SimpleState n) (SimpleAction n)
  | .b i => bits i
  | .c i => bits i
  | .d i => bits i
  | .w i =>
    if h : ∃ j : Fin n, i.val ≤ j.val ∧ bits j = true then
      let l := Nat.find (show ∃ k : ℕ, ∃ hk : k < n, i.val ≤ k ∧ bits ⟨k, hk⟩ = true by
        obtain ⟨j, hj1, hj2⟩ := h; exact ⟨j.val, j.isLt, hj1, hj2⟩)
      have hl := Nat.find_spec (show ∃ k : ℕ, ∃ hk : k < n, i.val ≤ k ∧ bits ⟨k, hk⟩ = true by
        obtain ⟨j, hj1, hj2⟩ := h; exact ⟨j.val, j.isLt, hj1, hj2⟩)
      some ⟨⟨l, hl.1⟩, hl.2.1⟩
    else none
  | .dTop => ()
  | .cTop => ()
  | .sink => ()

/-- The all-zero starting policy `π_0` (`greedy.tex:71`). -/
def simpleAllZeroPolicy (n : ℕ) : AbsorbingMDP.Policy (SimpleState n) (SimpleAction n) :=
  simplePolicyOfBits n (fun _ ↦ false)

/-- The optimal all-one policy. -/
def simpleAllOnePolicy (n : ℕ) : AbsorbingMDP.Policy (SimpleState n) (SimpleAction n) :=
  simplePolicyOfBits n (fun _ ↦ true)

theorem simpleInvariant_of_bits (n : ℕ) (bits : Fin n → Bool) :
    SimpleInvariant n (simplePolicyOfBits n bits) := by
  refine ⟨fun i ↦ ⟨rfl, rfl⟩, fun i hi ↦ ?_, fun i l hil hbl hmin ↦ ?_⟩
  · have hno : ¬∃ j : Fin n, i.val ≤ j.val ∧ bits j = true := by
      rintro ⟨j, hj1, hj2⟩
      exact absurd (hi j hj1) (by simp [simplePolicyOfBits, hj2])
    simp [simplePolicyOfBits, hno]
  · have hex : ∃ j : Fin n, i.val ≤ j.val ∧ bits j = true := ⟨l, hil, hbl⟩
    simp only [simplePolicyOfBits, hex, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq]
    ext
    dsimp only
    apply le_antisymm
    · exact Nat.find_min' _ ⟨l.isLt, hil, hbl⟩
    · by_contra hlt
      push Not at hlt
      have hP : ∃ k : ℕ, ∃ hk : k < n, i.val ≤ k ∧ bits ⟨k, hk⟩ = true := ⟨l.val, l.isLt, hil, hbl⟩
      have hspec := Nat.find_spec hP
      have hff := hmin ⟨Nat.find hP, hspec.1⟩ hspec.2.1 hlt
      change bits ⟨Nat.find hP, hspec.1⟩ = false at hff
      rw [hspec.2.2] at hff
      exact Bool.noConfusion hff

/-- Binary value of a bit configuration `bits : Fin n → Bool`. -/
def bitVal {n : ℕ} (bits : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if bits i then 2 ^ i.val else 0

theorem bitVal_false (n : ℕ) : bitVal (fun _ : Fin n ↦ false) = 0 := by
  simp [bitVal]

theorem bitVal_true (n : ℕ) : bitVal (fun _ : Fin n ↦ true) = 2 ^ n - 1 := by
  simp only [bitVal, ↓reduceIte]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    omega

theorem bitVal_eq_max_iff {n : ℕ} (bits : Fin n → Bool) :
    bitVal bits = 2 ^ n - 1 ↔ ∀ i : Fin n, bits i = true := by
  constructor
  · intro h i
    by_contra hne
    have hfi : bits i = false := Bool.eq_false_iff.mpr hne
    have hsum : bitVal bits + 2 ^ i.val ≤ bitVal (fun _ : Fin n ↦ true) := by
      have h1 : ∀ j : Fin n, (if bits j then 2 ^ j.val else 0) ≤ 2 ^ j.val := by
        intro j; cases bits j <;> simp
      have h2 := Finset.add_sum_erase Finset.univ (fun j : Fin n ↦ 2 ^ j.val) (Finset.mem_univ i)
      have h3 := Finset.add_sum_erase Finset.univ
        (fun j : Fin n ↦ if bits j then 2 ^ j.val else 0) (Finset.mem_univ i)
      have h4 : ∑ j ∈ Finset.univ.erase i, (if bits j then 2 ^ j.val else 0) ≤
          ∑ j ∈ Finset.univ.erase i, 2 ^ j.val := Finset.sum_le_sum fun j _ ↦ h1 j
      simp only [bitVal, hfi, Bool.false_eq_true, ↓reduceIte, zero_add] at h3 ⊢
      omega
    rw [bitVal_true] at hsum
    have hpi : 1 ≤ 2 ^ i.val := Nat.one_le_pow i.val 2 (by norm_num)
    omega
  · intro hall
    have : bits = fun _ ↦ true := funext hall
    rw [this, bitVal_true]

theorem bitVal_succ {n : ℕ} (bits bits' : Fin n → Bool) (i : Fin n)
    (hlow : ∀ j : Fin n, j < i → bits j = true)
    (hi : bits i = false)
    (h'low : ∀ j : Fin n, j < i → bits' j = false)
    (h'i : bits' i = true)
    (h'high : ∀ j : Fin n, i < j → bits' j = bits j) :
    bitVal bits' = bitVal bits + 1 := by
  have hsum_low : ∑ j ∈ Finset.univ.filter (· < i), (2 ^ j.val : ℕ) + 1 = 2 ^ i.val := by
    have hbij : ∑ j ∈ Finset.univ.filter (· < i), 2 ^ j.val =
        ∑ k ∈ Finset.range i.val, 2 ^ k := by
      refine Finset.sum_nbij Fin.val ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_range.mpr (by simpa using hj)
      · intro a _ b _ h; exact Fin.ext h
      · intro k hk
        exact ⟨⟨k, lt_trans (Finset.mem_range.mp hk) i.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩
      · intro _ _; rfl
    rw [hbij]
    clear hbij
    induction i.val with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      omega
  have hsplit : ∀ f : Fin n → ℕ,
      ∑ j : Fin n, f j =
        (∑ j ∈ Finset.univ.filter (· < i), f j) + f i +
        ∑ j ∈ Finset.univ.filter (i < ·), f j := by
    intro f
    have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (· < i) f
    have h2 : Finset.univ.filter (fun j : Fin n ↦ ¬j < i) =
        insert i (Finset.univ.filter (i < ·)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_lt]
      exact le_iff_eq_or_lt.trans (by simp [eq_comm])
    have hnot : i ∉ Finset.univ.filter (i < ·) := by simp
    rw [← h1, h2, Finset.sum_insert hnot]
    omega
  have hb := hsplit (fun j : Fin n ↦ if bits j then 2 ^ j.val else 0)
  have hb' := hsplit (fun j : Fin n ↦ if bits' j then 2 ^ j.val else 0)
  have h1 : ∑ j ∈ Finset.univ.filter (· < i), (if bits j then 2 ^ j.val else 0) =
      ∑ j ∈ Finset.univ.filter (· < i), 2 ^ j.val :=
    Finset.sum_congr rfl fun j hj ↦ by simp [hlow j (by simpa using hj)]
  have h2 : ∑ j ∈ Finset.univ.filter (· < i), (if bits' j then 2 ^ j.val else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [h'low j (by simpa using hj)]
  have h3 : ∑ j ∈ Finset.univ.filter (i < ·), (if bits' j then 2 ^ j.val else 0) =
      ∑ j ∈ Finset.univ.filter (i < ·), (if bits j then 2 ^ j.val else 0) :=
    Finset.sum_congr rfl fun j hj ↦ by simp [h'high j (by simpa using hj)]
  simp only [bitVal, hb, hb', h1, h2, h3, hi, h'i, Bool.false_eq_true, ↓reduceIte, zero_add]
  omega

/-! ### Reusable structural helpers -/

/-- Helper: extract the minimum active bit `l ≥ i` whenever one exists. -/
private theorem simple_min_active_bit {n : ℕ} (bits : Fin n → Bool) (i : Fin (n + 1))
    (hex : ∃ l : Fin n, i.val ≤ l.val ∧ bits l = true) :
    ∃ l₀ : Fin n, i.val ≤ l₀.val ∧ bits l₀ = true ∧
      ∀ m : Fin n, i.val ≤ m.val → m < l₀ → bits m = false := by
  obtain ⟨l, hil, hbl⟩ := hex
  have hP : ∃ k : ℕ, ∃ hk : k < n, i.val ≤ k ∧ bits ⟨k, hk⟩ = true := ⟨l.val, l.isLt, hil, hbl⟩
  let k₀ := Nat.find hP
  have hk₀ := Nat.find_spec hP
  refine ⟨⟨k₀, hk₀.1⟩, hk₀.2.1, hk₀.2.2, fun m hm1 hm2 ↦ ?_⟩
  cases hbm : bits m with
  | false => rfl
  | true => exact absurd (Nat.find_min' hP ⟨m.isLt, hm1, hbm⟩) (not_le.mpr hm2)

/-- Helper: reward growth implies all rewards are nonnegative and exceed `(2n + 2) * ε`. -/
private theorem simple_reward_bounds {n : ℕ} {r : Fin n → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hr : ∀ i : Fin n,
      (∑ j ∈ Finset.univ.filter (· < i), r j) + (2 * (n : ℝ) + 2) * ε < r i) :
    (∀ k : Fin n, 0 ≤ r k) ∧ (∀ k : Fin n, (2 * (n : ℝ) + 2) * ε < r k) := by
  have hnonneg : ∀ k : Fin n, 0 ≤ r k := by
    intro k
    induction hkval : k.val using Nat.strong_induction_on generalizing k with
    | ind v ih =>
      subst hkval
      have hsum : 0 ≤ ∑ m ∈ Finset.univ.filter (· < k), r m :=
        Finset.sum_nonneg fun m hm ↦ ih m.val (by simpa using hm) m rfl
      have : 0 < (2 * (n : ℝ) + 2) * ε := by positivity
      linarith [hr k]
  refine ⟨hnonneg, fun k ↦ ?_⟩
  have hsum : 0 ≤ ∑ m ∈ Finset.univ.filter (· < k), r m :=
    Finset.sum_nonneg fun m _ ↦ hnonneg m
  linarith [hr k]

/-- Helper: two policies agreeing on all states of rank `≤ k` have equal values on rank `≤ k`. -/
private theorem simple_val_eq_of_rank_agree {n : ℕ} {r : Fin n → ℝ} {ε : ℝ}
    {π₁ π₂ : AbsorbingMDP.Policy (SimpleState n) (SimpleAction n)}
    {k : ℕ} (hagree : ∀ s : SimpleState n, simpleRank s ≤ k → π₁ s = π₂ s) :
    ∀ s : SimpleState n, simpleRank s ≤ k →
      (simpleMDP n r ε).val π₁ s = (simpleMDP n r ε).val π₂ s := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s hs
    by_cases hsink : s = .sink
    · subst hsink; rw [simpleMDP_val_sink, simpleMDP_val_sink]
    · rw [simpleMDP_val_eq n r ε π₁ hsink, simpleMDP_val_eq n r ε π₂ hsink, hagree s hs]
      congr 1
      have hlt : simpleRank (simpleTarget s (π₂ s)) < simpleRank s :=
        simpleRank_target_lt hsink (π₂ s)
      exact ih _ (lt_of_lt_of_le hlt hs)
        (fun t ht ↦ hagree t (le_trans ht (le_of_lt (lt_of_lt_of_le hlt hs)))) _ le_rfl

/-- Helper: if `π₁` and `π₂` agree on all states with rank `< K`, then any state with rank `< K`
has identical switchability under `π₁` and `π₂`. -/
private theorem simple_switchable_iff_of_rank_agree {n : ℕ} {r : Fin n → ℝ} {ε : ℝ}
    {π₁ π₂ : AbsorbingMDP.Policy (SimpleState n) (SimpleAction n)}
    {K : ℕ} (hagree : ∀ s : SimpleState n, simpleRank s < K → π₁ s = π₂ s)
    {s : SimpleState n} (hs : simpleRank s < K) :
    (simpleMDP n r ε).Switchable π₁ s ↔ (simpleMDP n r ε).Switchable π₂ s := by
  have hval : ∀ t : SimpleState n, simpleRank t < K →
      (simpleMDP n r ε).val π₁ t = (simpleMDP n r ε).val π₂ t := fun t ht ↦
    simple_val_eq_of_rank_agree (fun u hu ↦ hagree u (lt_of_le_of_lt hu ht)) t le_rfl
  rw [AbsorbingMDP.switchable_iff, AbsorbingMDP.switchable_iff]
  refine and_congr_right fun hns ↦ exists_congr fun a ↦ ?_
  have hne : s ≠ .sink := by simpa [simpleMDP] using hns
  rw [simpleMDP_appeal_eq n r ε π₁ hne a, simpleMDP_appeal_eq n r ε π₂ hne a,
    hval s hs, hval (simpleTarget s a) (lt_trans (simpleRank_target_lt hne a) hs)]

private theorem simpleRank_tail_lt {n : ℕ} (i : Fin n) :
    ∀ s : SimpleState n,
      (match s with
        | .b j => i < j
        | .c j => i < j
        | .d j => i < j
        | .w j => i.succ.val ≤ j.val
        | .dTop => True
        | .cTop => True
        | .sink => True) →
      simpleRank s < simpleRank (.b i) := by
  intro s hs
  cases s with
  | b j => simp only [simpleRank]; have : i.val < j.val := hs; omega
  | c j => simp only [simpleRank]; have : i.val < j.val := hs; omega
  | d j => simp only [simpleRank]; have : i.val < j.val := hs; omega
  | w j => simp only [simpleRank, Fin.val_succ] at hs ⊢; split_ifs <;> omega
  | dTop => simp only [simpleRank]; omega
  | cTop => simp only [simpleRank]; omega
  | sink => simp only [simpleRank]; omega

/-! ### Propositions 1–4 and Lemma 1 (`greedy.tex:74-166`) -/

/-- **Proposition 1 (`prop:b_i-rew1`, `greedy.tex:74-76`)**. -/
theorem prop_simple_rew1 {n : ℕ} {r : Fin n → ℝ} {ε : ℝ}
    {π : AbsorbingMDP.Policy (SimpleState n) (SimpleAction n)} (hinv : SimpleInvariant n π)
    {i l : Fin n} (hbi : π (.b i) = false) (hil : i ≤ l) (hbl : π (.b l) = true)
    (hmin : ∀ j : Fin n, i ≤ j → j < l → π (.b j) = false) :
    let M := simpleMDP n r ε
    M.val π (.b i) = M.val π (.b l) ∧
    M.val π (.c i) = M.val π (.b l) ∧
    M.val π (.d i) = M.val π (.b l) := by
  have hlt : i < l := lt_of_le_of_ne hil (fun heq ↦ by subst heq; simp [hbi] at hbl)
  have hw : π (.w i.succ) = some ⟨l, hlt⟩ :=
    hinv.2.2 i.succ l hlt hbl (fun j hj1 hj2 ↦ hmin j (le_of_lt hj1) hj2)
  have hvw : (simpleMDP n r ε).val π (.w i.succ) = (simpleMDP n r ε).val π (.b l) := by
    rw [simpleMDP_val_eq n r ε π (by simp), hw, simpleTarget, simpleReward, zero_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [simpleMDP_val_eq n r ε π (by simp), hbi, simpleTarget, simpleReward, zero_add, hvw]
  · rw [simpleMDP_val_eq n r ε π (by simp), (hinv.1 i).1, hbi, simpleTarget, simpleReward,
      zero_add, hvw]
  · rw [simpleMDP_val_eq n r ε π (by simp), (hinv.1 i).2, hbi, simpleTarget, simpleReward,
      zero_add, hvw]

theorem simple_val_w_zero {n : ℕ} {r : Fin n → ℝ} {ε : ℝ}
    {π : AbsorbingMDP.Policy (SimpleState n) (SimpleAction n)} (hinv : SimpleInvariant n π)
    {i : Fin (n + 1)} (hall : ∀ j : Fin n, i.val ≤ j.val → π (.b j) = false) :
    (simpleMDP n r ε).val π (.w i) = 0 := by
  rw [simpleMDP_val_eq n r ε π (by simp), hinv.2.1 i hall, simpleTarget, simpleReward,
    simpleMDP_val_sink, add_zero]

theorem simple_val_cd_of_true {n : ℕ} {r : Fin n → ℝ} {ε : ℝ}
    {π : AbsorbingMDP.Policy (SimpleState n) (SimpleAction n)} (hinv : SimpleInvariant n π)
    {i : Fin n} (hbi : π (.b i) = true) :
    (simpleMDP n r ε).val π (.c i) = (simpleMDP n r ε).val π (.b i) - ε ∧
    (simpleMDP n r ε).val π (.d i) = (simpleMDP n r ε).val π (.b i) - 2 * ε := by
  have hvc : (simpleMDP n r ε).val π (.c i) = (simpleMDP n r ε).val π (.b i) - ε := by
    rw [simpleMDP_val_eq n r ε π (by simp), (hinv.1 i).1, hbi, simpleTarget, simpleReward]; ring
  refine ⟨hvc, by
    rw [simpleMDP_val_eq n r ε π (by simp), (hinv.1 i).2, hbi, simpleTarget, simpleReward, hvc]
    ring⟩

theorem simple_val_w_of_min {n : ℕ} {r : Fin n → ℝ} {ε : ℝ}
    {π : AbsorbingMDP.Policy (SimpleState n) (SimpleAction n)} (hinv : SimpleInvariant n π)
    {i : Fin (n + 1)} {l : Fin n} (hil : i.val ≤ l.val) (hbl : π (.b l) = true)
    (hmin : ∀ j : Fin n, i.val ≤ j.val → j < l → π (.b j) = false) :
    (simpleMDP n r ε).val π (.w i) = (simpleMDP n r ε).val π (.b l) := by
  rw [simpleMDP_val_eq n r ε π (by simp), hinv.2.2 i l hil hbl hmin, simpleTarget, simpleReward,
    zero_add]

/-- **Proposition 2 (`prop:b_i-rew2`, `greedy.tex:84-86`)**. -/
theorem prop_simple_rew2 {n : ℕ} {r : Fin n → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    {π : AbsorbingMDP.Policy (SimpleState n) (SimpleAction n)} (hinv : SimpleInvariant n π)
    (i : Fin n) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j ∧ π (.b j) = true), r j) -
        2 * ((n - i.val : ℕ) : ℝ) * ε ≤
      (simpleMDP n r ε).val π (.b i) ∧
    (simpleMDP n r ε).val π (.b i) ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j ∧ π (.b j) = true), r j := by
  suffices h : ∀ k : ℕ, ∀ i : Fin n, n - 1 - i.val = k →
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j ∧ π (.b j) = true), r j) -
          2 * ((n - i.val : ℕ) : ℝ) * ε ≤
        (simpleMDP n r ε).val π (.b i) ∧
      (simpleMDP n r ε).val π (.b i) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j ∧ π (.b j) = true), r j from
    h (n - 1 - i.val) i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i hi
    cases hbi : π (.b i) with
    | false =>
      by_cases hex : ∃ l : Fin n, i.val ≤ l.val ∧ π (.b l) = true
      · obtain ⟨l₀, hil₀, hbl₀, hmin⟩ := simple_min_active_bit (fun j ↦ π (.b j)) i.castSucc hex
        have hlt : i < l₀ := lt_of_le_of_ne hil₀ (fun h ↦ by subst h; simp [hbi] at hbl₀)
        have hrew1 := (prop_simple_rew1 (r := r) (ε := ε) hinv hbi hil₀ hbl₀ hmin).1
        have hih := ih (n - 1 - l₀.val) (by omega) l₀ rfl
        have hfilt : Finset.univ.filter (fun j : Fin n ↦ i ≤ j ∧ π (.b j) = true) =
            Finset.univ.filter (fun j : Fin n ↦ l₀ ≤ j ∧ π (.b j) = true) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨le_trans hil₀ h1, h2⟩⟩
          by_contra hlt'; push Not at hlt'; exact absurd (hmin j h1 hlt') (by simp [h2])
        rw [hfilt, hrew1]
        have hle_cast : ((n - l₀.val : ℕ) : ℝ) ≤ ((n - i.val : ℕ) : ℝ) := by
          exact_mod_cast (show n - l₀.val ≤ n - i.val by omega)
        exact ⟨by nlinarith, hih.2⟩
      · push Not at hex
        have hall : ∀ j : Fin n, i.succ.val ≤ j.val → π (.b j) = false :=
          fun j hj ↦ Bool.eq_false_iff.mpr (hex j (le_of_lt hj))
        have hval0 : (simpleMDP n r ε).val π (.b i) = 0 := by
          rw [simpleMDP_val_eq n r ε π (by simp), hbi, simpleTarget, simpleReward, zero_add,
            simple_val_w_zero hinv hall]
        have hempty : Finset.univ.filter (fun j : Fin n ↦ i ≤ j ∧ π (.b j) = true) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]; intro hij; exact hex j hij
        rw [hempty, Finset.sum_empty, hval0]
        have : 0 ≤ 2 * ((n - i.val : ℕ) : ℝ) * ε := by positivity
        exact ⟨by linarith, le_rfl⟩
    | true =>
      have hvb : (simpleMDP n r ε).val π (.b i) =
          r i + (simpleMDP n r ε).val π (simpleNextD i) := by
        rw [simpleMDP_val_eq n r ε π (by simp), hbi, simpleTarget, simpleReward]
      by_cases hlast : i.val + 1 < n
      · let i1 : Fin n := ⟨i.val + 1, hlast⟩
        have hnext : simpleNextD i = .d i1 := by simp [simpleNextD, hlast, i1]
        rw [hnext] at hvb
        have hfilt : Finset.univ.filter (fun j : Fin n ↦ i ≤ j ∧ π (.b j) = true) =
            insert i (Finset.univ.filter (fun j : Fin n ↦ i1 ≤ j ∧ π (.b j) = true)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          exact ⟨fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h1).imp Eq.symm (fun h ↦ ⟨h, h2⟩),
            fun h ↦ h.elim (fun h ↦ by subst h; exact ⟨le_rfl, hbi⟩)
              (fun ⟨h1, h2⟩ ↦ ⟨le_of_lt h1, h2⟩)⟩
        rw [hfilt, Finset.sum_insert (by simp [i1, Fin.le_def])]
        have hih := ih (n - 1 - i1.val) (by dsimp [i1]; omega) i1 rfl
        have hsub : ((n - i.val : ℕ) : ℝ) = ((n - i1.val : ℕ) : ℝ) + 1 := by
          exact_mod_cast (show n - i.val = (n - i1.val) + 1 by dsimp [i1]; omega)
        cases hbi1 : π (.b i1) with
        | true =>
          rw [(simple_val_cd_of_true hinv hbi1).2] at hvb
          rw [hvb, hsub]; exact ⟨by linarith [hih.1], by linarith [hih.2]⟩
        | false =>
          have hvd : (simpleMDP n r ε).val π (.d i1) = (simpleMDP n r ε).val π (.b i1) := by
            rw [simpleMDP_val_eq n r ε π (by simp : SimpleState.d i1 ≠ .sink), (hinv.1 i1).2,
              hbi1, simpleMDP_val_eq n r ε π (by simp : SimpleState.b i1 ≠ .sink), hbi1]; rfl
          rw [hvd] at hvb; rw [hvb, hsub]; exact ⟨by linarith [hih.1], by linarith [hih.2]⟩
      · have hnext : simpleNextD i = .dTop := by simp [simpleNextD, hlast]
        rw [hnext, simpleMDP_val_dTop] at hvb
        have hfilt : Finset.univ.filter (fun j : Fin n ↦ i ≤ j ∧ π (.b j) = true) = {i} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun ⟨h1, _⟩ ↦ Fin.ext (by have := j.isLt; have := Fin.le_def.mp h1; omega),
            fun h ↦ by subst h; exact ⟨le_rfl, hbi⟩⟩
        have hni : ((n - i.val : ℕ) : ℝ) = 1 := by exact_mod_cast (show n - i.val = 1 by omega)
        rw [hfilt, Finset.sum_singleton, hvb, hni]; exact ⟨by linarith, by linarith⟩

/-- **Proposition 3 (`prop:b_i-rew3`, `greedy.tex:113-115`)**. -/
theorem prop_simple_rew3 {n : ℕ} {r : Fin n → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hr : ∀ j : Fin n, 0 ≤ r j)
    {π : AbsorbingMDP.Policy (SimpleState n) (SimpleAction n)} (hinv : SimpleInvariant n π)
    {i l : Fin n} (hbi : π (.b i) = true) (hil : i < l) :
    (simpleMDP n r ε).val π (.b i) ≥
      (simpleMDP n r ε).val π (.b l) + r i - 2 * (n : ℝ) * ε := by
  have hi := (prop_simple_rew2 (r := r) hε hinv i).1
  have hl := (prop_simple_rew2 (r := r) hε hinv l).2
  have hsub : Finset.univ.filter (fun j : Fin n ↦ l ≤ j ∧ π (.b j) = true) ⊆
      (Finset.univ.filter (fun j : Fin n ↦ i ≤ j ∧ π (.b j) = true)).erase i := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hj ⊢
    exact ⟨ne_of_gt (lt_of_lt_of_le hil hj.1), le_trans (le_of_lt hil) hj.1, hj.2⟩
  have hmem : i ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j ∧ π (.b j) = true) := by simp [hbi]
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ ↦ hr j)
  have h2 := Finset.add_sum_erase
    (Finset.univ.filter (fun j : Fin n ↦ i ≤ j ∧ π (.b j) = true)) r hmem
  have hni : ((n - i.val : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n i.val
  nlinarith

/-- **Proposition 4 (`prop:b_i-rew4`, `greedy.tex:156-158`)**. -/
theorem prop_simple_rew4 {n : ℕ} {r : Fin n → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    {π : AbsorbingMDP.Policy (SimpleState n) (SimpleAction n)} (hinv : SimpleInvariant n π)
    (i : Fin n) :
    (simpleMDP n r ε).val π (.b i) - 2 * ε ≤ (simpleMDP n r ε).val π (.d i) ∧
    (simpleMDP n r ε).val π (.d i) ≤ (simpleMDP n r ε).val π (.b i) := by
  cases hbi : π (.b i) with
  | true => rw [(simple_val_cd_of_true hinv hbi).2]; exact ⟨le_rfl, by linarith⟩
  | false =>
    have hvd : (simpleMDP n r ε).val π (.d i) = (simpleMDP n r ε).val π (.b i) := by
      rw [simpleMDP_val_eq n r ε π (by simp : SimpleState.d i ≠ .sink), (hinv.1 i).2, hbi,
        simpleTarget, simpleReward, zero_add]
      rw [simpleMDP_val_eq n r ε π (by simp : SimpleState.b i ≠ .sink), hbi, simpleTarget,
        simpleReward, zero_add]
    rw [hvd]; exact ⟨by linarith, le_rfl⟩

private theorem simple_val_b_le_w {n : ℕ} {r : Fin n → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hr : ∀ i : Fin n,
      (∑ j ∈ Finset.univ.filter (· < i), r j) + (2 * (n : ℝ) + 2) * ε < r i)
    {π : AbsorbingMDP.Policy (SimpleState n) (SimpleAction n)} (hinv : SimpleInvariant n π)
    {i : Fin (n + 1)} {j : Fin n} (hij : i.val ≤ j.val) :
    (simpleMDP n r ε).val π (.b j) ≤ (simpleMDP n r ε).val π (.w i) := by
  obtain ⟨hr_pos, hri_gt⟩ := simple_reward_bounds hε hr
  by_cases hex : ∃ l : Fin n, i.val ≤ l.val ∧ π (.b l) = true
  · obtain ⟨l₀, hil₀, hbl₀, hmin⟩ := simple_min_active_bit (fun m ↦ π (.b m)) i hex
    rw [simple_val_w_of_min hinv hil₀ hbl₀ hmin]
    rcases lt_trichotomy j l₀ with hjl | rfl | hlj
    · rw [(prop_simple_rew1 hinv (hmin j hij hjl) (le_of_lt hjl) hbl₀
        (fun m hjm hml ↦ hmin m (le_trans hij hjm) hml)).1]
    · exact le_rfl
    · have h3 := prop_simple_rew3 hε.le hr_pos hinv hbl₀ hlj
      linarith [hri_gt l₀]
  · push Not at hex
    rw [simple_val_w_zero hinv (fun m hm ↦ Bool.eq_false_iff.mpr (hex m hm))]
    have h2 := (prop_simple_rew2 (r := r) hε.le hinv j).2
    have hempty : Finset.univ.filter (fun m : Fin n ↦ j ≤ m ∧ π (.b m) = true) = ∅ := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]; intro hjm; exact hex m (le_trans hij hjm)
    rwa [hempty, Finset.sum_empty] at h2

private theorem simple_val_nextD_bounds {n : ℕ} {r : Fin n → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    {π : AbsorbingMDP.Policy (SimpleState n) (SimpleAction n)} (hinv : SimpleInvariant n π)
    (i : Fin n) :
    (simpleMDP n r ε).val π (.w i.succ) - 2 * ε ≤ (simpleMDP n r ε).val π (simpleNextD i) ∧
    (simpleMDP n r ε).val π (simpleNextD i) ≤ (simpleMDP n r ε).val π (.w i.succ) := by
  by_cases hlast : i.val + 1 < n
  · let i1 : Fin n := ⟨i.val + 1, hlast⟩
    have hnext : simpleNextD i = .d i1 := by simp [simpleNextD, hlast, i1]
    rw [hnext]
    have hbi1_eq : (simpleMDP n r ε).val π (.b i1) = (simpleMDP n r ε).val π (.w i.succ) := by
      by_cases hex : ∃ l : Fin n, i.succ.val ≤ l.val ∧ π (.b l) = true
      · obtain ⟨l₀, hil₀, hbl₀, hmin⟩ := simple_min_active_bit (fun m ↦ π (.b m)) i.succ hex
        rw [simple_val_w_of_min hinv hil₀ hbl₀ hmin]
        cases hbi1 : π (.b i1) with
        | true =>
          have hle : l₀ ≤ i1 := by
            by_contra hgt; push Not at hgt
            exact absurd (hmin i1 le_rfl hgt) (by simp [hbi1])
          rw [le_antisymm (show i1 ≤ l₀ from hil₀) hle]
        | false => exact (prop_simple_rew1 hinv hbi1 hil₀ hbl₀ hmin).1
      · push Not at hex
        have hall : ∀ m : Fin n, i.succ.val ≤ m.val → π (.b m) = false :=
          fun m hm ↦ Bool.eq_false_iff.mpr (hex m hm)
        rw [simple_val_w_zero hinv hall]
        rw [simpleMDP_val_eq n r ε π (by simp), hall i1 le_rfl, simpleTarget, simpleReward,
          zero_add, simple_val_w_zero hinv (fun m hm ↦ hall m (by dsimp [i1] at hm ⊢; omega))]
    rw [← hbi1_eq]; exact prop_simple_rew4 hε hinv i1
  · have hnext : simpleNextD i = .dTop := by simp [simpleNextD, hlast]
    have hlast_eq : i.succ = Fin.last n := by ext; dsimp [Fin.last]; omega
    rw [hnext, simpleMDP_val_dTop, hlast_eq, simpleMDP_val_wLast]
    exact ⟨by linarith, by linarith⟩

/-- **Lemma 1 (`lemma:phases`, `greedy.tex:120-165`)**. -/
theorem lemma_simple_phases {n : ℕ} {r : Fin n → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hr : ∀ i : Fin n,
      (∑ j ∈ Finset.univ.filter (· < i), r j) + (2 * (n : ℝ) + 2) * ε < r i)
    {π : AbsorbingMDP.Policy (SimpleState n) (SimpleAction n)} (hinv : SimpleInvariant n π) :
    let M := simpleMDP n r ε
    (∀ s : SimpleState n, IsNonBit s → ¬M.Switchable π s) ∧
    (∀ i : Fin n, M.Switchable π (.b i) ↔ π (.b i) = false) := by
  obtain ⟨hr_pos, hri_gt⟩ := simple_reward_bounds hε hr
  have h4e : ∀ k : Fin n, 4 * ε < r k := fun k ↦ by
    have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) k.isLt)
    have := hri_gt k; nlinarith
  have hcd_false : ∀ (i : Fin n), π (.b i) = false →
      (simpleMDP n r ε).val π (.c i) = (simpleMDP n r ε).val π (.b i) ∧
      (simpleMDP n r ε).val π (.d i) = (simpleMDP n r ε).val π (.b i) := fun i hbi ↦
    ⟨by rw [simpleMDP_val_eq n r ε π (by simp : SimpleState.c i ≠ .sink), (hinv.1 i).1, hbi,
          simpleMDP_val_eq n r ε π (by simp : SimpleState.b i ≠ .sink), hbi]; rfl,
     by rw [simpleMDP_val_eq n r ε π (by simp : SimpleState.d i ≠ .sink), (hinv.1 i).2, hbi,
          simpleMDP_val_eq n r ε π (by simp : SimpleState.b i ≠ .sink), hbi]; rfl⟩
  constructor
  · intro s hs
    rw [AbsorbingMDP.switchable_iff]
    rintro ⟨hns, a, ha⟩
    cases s with
    | b _ => exact hs.elim
    | dTop =>
      rw [simpleMDP_appeal_eq n r ε π (by simp), simpleMDP_val_eq n r ε π (by simp)] at ha
      exact lt_irrefl _ ha
    | cTop =>
      rw [simpleMDP_appeal_eq n r ε π (by simp), simpleMDP_val_eq n r ε π (by simp)] at ha
      exact lt_irrefl _ ha
    | sink => exact hns (by simp [simpleMDP])
    | w i =>
      cases a with
      | none =>
        rw [simpleMDP_appeal_eq n r ε π (by simp)] at ha
        simp only [simpleTarget, simpleReward, simpleMDP_val_sink, add_zero] at ha
        by_cases hex : ∃ l : Fin n, i.val ≤ l.val ∧ π (.b l) = true
        · obtain ⟨l₀, hil₀, hbl₀, hmin⟩ := simple_min_active_bit (fun m ↦ π (.b m)) i hex
          rw [simple_val_w_of_min hinv hil₀ hbl₀ hmin] at ha
          have h2 := (prop_simple_rew2 (r := r) hε.le hinv l₀).1
          have hrl0 : r l₀ ≤
              ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ l₀ ≤ m ∧ π (.b m) = true), r m :=
            Finset.single_le_sum (fun m _ ↦ hr_pos m) (by simp [hbl₀])
          have hnl0 : ((n - l₀.val : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n l₀.val
          have := hri_gt l₀
          nlinarith
        · push Not at hex
          rw [simple_val_w_zero hinv (fun m hm ↦ Bool.eq_false_iff.mpr (hex m hm))] at ha
          exact lt_irrefl _ ha
      | some j =>
        rw [simpleMDP_appeal_eq n r ε π (by simp)] at ha
        simp only [simpleTarget, simpleReward, zero_add] at ha
        exact not_lt_of_ge (simple_val_b_le_w hε hr hinv j.2) ha
    | c i =>
      cases hbi : π (.b i) with
      | false =>
        cases a with
        | false =>
          rw [← hbi, ← (hinv.1 i).1, (simpleMDP_isProper n r ε π).appeal_self] at ha
          exact lt_irrefl _ ha
        | true =>
          rw [simpleMDP_appeal_eq n r ε π (by simp)] at ha
          simp only [simpleTarget, simpleReward] at ha
          linarith [(hcd_false i hbi).1]
      | true =>
        cases a with
        | true =>
          rw [← hbi, ← (hinv.1 i).1, (simpleMDP_isProper n r ε π).appeal_self] at ha
          exact lt_irrefl _ ha
        | false =>
          rw [simpleMDP_appeal_eq n r ε π (by simp)] at ha
          simp only [simpleTarget, simpleReward, zero_add] at ha
          have hvc := (simple_val_cd_of_true (r := r) (ε := ε) hinv hbi).1
          rw [simpleMDP_val_eq n r ε π (by simp : SimpleState.b i ≠ .sink), hbi] at hvc
          simp only [simpleTarget, simpleReward] at hvc
          linarith [(simple_val_nextD_bounds (r := r) hε.le hinv i).1, h4e i]
    | d i =>
      cases hbi : π (.b i) with
      | false =>
        cases a with
        | false =>
          rw [← hbi, ← (hinv.1 i).2, (simpleMDP_isProper n r ε π).appeal_self] at ha
          exact lt_irrefl _ ha
        | true =>
          rw [simpleMDP_appeal_eq n r ε π (by simp)] at ha
          simp only [simpleTarget, simpleReward] at ha
          linarith [(hcd_false i hbi).1, (hcd_false i hbi).2]
      | true =>
        cases a with
        | true =>
          rw [← hbi, ← (hinv.1 i).2, (simpleMDP_isProper n r ε π).appeal_self] at ha
          exact lt_irrefl _ ha
        | false =>
          rw [simpleMDP_appeal_eq n r ε π (by simp)] at ha
          simp only [simpleTarget, simpleReward, zero_add] at ha
          have hvd := (simple_val_cd_of_true (r := r) (ε := ε) hinv hbi).2
          rw [simpleMDP_val_eq n r ε π (by simp : SimpleState.b i ≠ .sink), hbi] at hvd
          simp only [simpleTarget, simpleReward] at hvd
          linarith [(simple_val_nextD_bounds (r := r) hε.le hinv i).1, h4e i]
  · intro i
    rw [AbsorbingMDP.switchable_iff]
    constructor
    · rintro ⟨_, a, ha⟩
      cases hbi : π (.b i) with
      | false => rfl
      | true =>
        cases a with
        | true =>
          rw [← hbi, (simpleMDP_isProper n r ε π).appeal_self] at ha
          exact absurd ha (lt_irrefl _)
        | false =>
          rw [simpleMDP_appeal_eq n r ε π (by simp)] at ha
          simp only [simpleTarget, simpleReward, zero_add] at ha
          rw [simpleMDP_val_eq n r ε π (by simp : SimpleState.b i ≠ .sink), hbi] at ha
          simp only [simpleTarget, simpleReward] at ha
          linarith [(simple_val_nextD_bounds (r := r) hε.le hinv i).1, h4e i]
    · intro hbi
      refine ⟨by simp [simpleMDP], true, ?_⟩
      rw [simpleMDP_appeal_eq n r ε π (by simp), simpleMDP_val_eq n r ε π (by simp), hbi]
      simp only [simpleTarget, simpleReward, zero_add]
      linarith [(simple_val_nextD_bounds (r := r) hε.le hinv i).1, h4e i]

/-! ### Three-phase binary-counter dynamics and Theorem 1 (`greedy.tex:37-200`) -/

/-- **Phase 1–3 round theorem (`greedy.tex:167-200`, Properties 1 & 2)**. -/
theorem simple_three_phase_round {n : ℕ} {r : Fin n → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hr : ∀ i : Fin n,
      (∑ j ∈ Finset.univ.filter (· < i), r j) + (2 * (n : ℝ) + 2) * ε < r i)
    {π π₁ π₂ π₃ : AbsorbingMDP.Policy (SimpleState n) (SimpleAction n)}
    (hinv : SimpleInvariant n π) (hnotmax : ∃ k : Fin n, π (.b k) = false)
    (hstep1 : IsHybridStep n r ε π π₁)
    (hstep2 : IsHybridStep n r ε π₁ π₂)
    (hstep3 : IsHybridStep n r ε π₂ π₃) :
    let M := simpleMDP n r ε
    (∃ s, M.Switchable π s) ∧ (∃ s, M.Switchable π₁ s) ∧ (∃ s, M.Switchable π₂ s) ∧
    (∀ k : Fin n, π₂ (.b k) = π₁ (.b k)) ∧
    SimpleInvariant n π₃ ∧
    bitVal (fun k ↦ π₃ (.b k)) = bitVal (fun k ↦ π (.b k)) + 1 := by
  obtain ⟨hr_pos, hri_gt⟩ := simple_reward_bounds hε hr
  have hP : ∃ m : ℕ, ∃ hm : m < n, π (.b ⟨m, hm⟩) = false := by
    obtain ⟨k₀, hk₀⟩ := hnotmax; exact ⟨k₀.val, k₀.isLt, hk₀⟩
  let i : Fin n := ⟨Nat.find hP, (Nat.find_spec hP).1⟩
  have hn1 : 1 ≤ n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have h4e : ∀ k : Fin n, 4 * ε < r k := fun k ↦ by
    have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have := hri_gt k; nlinarith
  have hbi : π (.b i) = false := (Nat.find_spec hP).2
  have hlow : ∀ j : Fin n, j < i → π (.b j) = true := fun j hj ↦ by
    cases hbj : π (.b j) with
    | true => rfl
    | false => exact absurd (Nat.find_min' hP ⟨j.isLt, hbj⟩) (not_le.mpr hj)
  obtain ⟨hnonbit, hbit⟩ := lemma_simple_phases hε hr hinv
  -- Phase 1: `π₁ = Function.update π (.b i) true`.
  have hπ₁_nonbit : ∀ s : SimpleState n, IsNonBit s → π₁ s = π s := fun s hs ↦
    (hstep1.1 s hs).1 (hnonbit s hs)
  have hπ₁_b : ∀ j : Fin n, π₁ (.b j) = if j = i then true else π (.b j) := by
    intro j
    by_cases hji : j = i
    · rw [hji, ite_eq_left rfl]
      exact ((hstep1.2 i).2.2 ((hbit i).mpr hbi) hbi).mpr ⟨hnonbit, hlow⟩
    · rw [ite_eq_right hji]
      cases hbj : π (.b j) with
      | true => exact ((hstep1.2 j).1 (by rw [hbit j]; simp [hbj])).trans hbj
      | false =>
        have hlt : i < j := lt_of_le_of_ne (Nat.find_min' hP ⟨j.isLt, hbj⟩) (Ne.symm hji)
        have hne : π₁ (.b j) ≠ true :=
          mt ((hstep1.2 j).2.2 ((hbit j).mpr hbj) hbj).mp
            (fun h ↦ by have := h.2 i hlt; simp [hbi] at this)
        exact Bool.eq_false_iff.mpr hne
  have hagree₁ : ∀ s : SimpleState n, simpleRank s < simpleRank (.b i) → π₁ s = π s := fun s hs ↦ by
    cases s with
    | b j => rw [hπ₁_b j, ite_eq_right (fun heq ↦ by subst heq; exact lt_irrefl _ hs)]
    | _ => exact hπ₁_nonbit _ trivial
  have hval₁_tail : ∀ s : SimpleState n, simpleRank s < simpleRank (.b i) →
      (simpleMDP n r ε).val π₁ s = (simpleMDP n r ε).val π s := fun s hs ↦
    simple_val_eq_of_rank_agree (fun t ht ↦ hagree₁ t (lt_of_le_of_lt ht hs)) s le_rfl
  have hval₁_wsucc : (simpleMDP n r ε).val π₁ (.w i.succ) = (simpleMDP n r ε).val π (.w i.succ) :=
    hval₁_tail _ (simpleRank_tail_lt i (.w i.succ) le_rfl)
  have hval₁_nextD : (simpleMDP n r ε).val π₁ (simpleNextD i) =
      (simpleMDP n r ε).val π (simpleNextD i) := by
    apply hval₁_tail; unfold simpleNextD
    split_ifs with hlt
    · exact simpleRank_tail_lt i (.d ⟨i.val + 1, hlt⟩) (by simp [Fin.lt_def])
    · exact simpleRank_tail_lt i .dTop trivial
  have hval₁_bi : (simpleMDP n r ε).val π₁ (.b i) =
      r i + (simpleMDP n r ε).val π (simpleNextD i) := by
    rw [simpleMDP_val_eq n r ε π₁ (by simp), hπ₁_b i, ite_eq_left rfl, simpleTarget, simpleReward,
      hval₁_nextD]
  have hval₁_bi_lo : (simpleMDP n r ε).val π (.w i.succ) + r i - 2 * ε ≤
      (simpleMDP n r ε).val π₁ (.b i) := by
    rw [hval₁_bi]; linarith [(simple_val_nextD_bounds (r := r) hε.le hinv i).1]
  have hval₁_di : (simpleMDP n r ε).val π₁ (.d i) = (simpleMDP n r ε).val π (.w i.succ) := by
    rw [simpleMDP_val_eq n r ε π₁ (by simp), hπ₁_nonbit (.d i) trivial, (hinv.1 i).2, hbi,
      simpleTarget, simpleReward, zero_add, hval₁_wsucc]
  have hval₁_ci : (simpleMDP n r ε).val π₁ (.c i) = (simpleMDP n r ε).val π (.w i.succ) := by
    rw [simpleMDP_val_eq n r ε π₁ (by simp), hπ₁_nonbit (.c i) trivial, (hinv.1 i).1, hbi,
      simpleTarget, simpleReward, zero_add, hval₁_wsucc]
  have hval₁_low_cd : ∀ j : Fin n, j < i →
      (simpleMDP n r ε).val π₁ (.c j) = (simpleMDP n r ε).val π₁ (.b j) - ε ∧
      (simpleMDP n r ε).val π₁ (.d j) = (simpleMDP n r ε).val π₁ (.b j) - 2 * ε := by
    intro j hj
    have hvc : (simpleMDP n r ε).val π₁ (.c j) = (simpleMDP n r ε).val π₁ (.b j) - ε := by
      rw [simpleMDP_val_eq n r ε π₁ (by simp), hπ₁_nonbit (.c j) trivial, (hinv.1 j).1, hlow j hj,
        simpleTarget, simpleReward]; ring
    have hvd : (simpleMDP n r ε).val π₁ (.d j) = (simpleMDP n r ε).val π₁ (.b j) - 2 * ε := by
      rw [simpleMDP_val_eq n r ε π₁ (by simp), hπ₁_nonbit (.d j) trivial, (hinv.1 j).2, hlow j hj,
        simpleTarget, simpleReward, hvc]; ring
    exact ⟨hvc, hvd⟩
  have hval₁_low_b_hi : ∀ j : Fin n, j < i →
      (simpleMDP n r ε).val π₁ (.b j) ≤ (simpleMDP n r ε).val π (.w i.succ) +
        ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ j ≤ m ∧ m < i), r m := by
    intro j hj
    suffices h : ∀ k : ℕ, ∀ j : Fin n, j < i → i.val - 1 - j.val = k →
        (simpleMDP n r ε).val π₁ (.b j) ≤ (simpleMDP n r ε).val π (.w i.succ) +
          ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ j ≤ m ∧ m < i), r m from
      h (i.val - 1 - j.val) j hj rfl
    intro k
    induction k with
    | zero =>
      intro j hj hkj
      have hji1 : j.val + 1 = i.val := by have : j.val < i.val := hj; omega
      have hlt : j.val + 1 < n := by omega
      have hnext : simpleNextD j = .d i := by
        simp only [simpleNextD, hlt, ↓reduceDIte]; congr 1; ext; exact hji1
      have hvb : (simpleMDP n r ε).val π₁ (.b j) =
          r j + (simpleMDP n r ε).val π (.w i.succ) := by
        rw [simpleMDP_val_eq n r ε π₁ (by simp), hπ₁_b j, ite_eq_right (ne_of_lt hj), hlow j hj,
          simpleTarget, simpleReward, hnext, hval₁_di]
      have hfilt : Finset.univ.filter (fun m : Fin n ↦ j ≤ m ∧ m < i) = {j} := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun ⟨h1, h2⟩ ↦ Fin.ext ?_, fun h ↦ by subst h; exact ⟨le_rfl, hj⟩⟩
        have := Fin.le_def.mp h1; have := Fin.lt_def.mp h2; omega
      rw [hfilt, Finset.sum_singleton, hvb]; linarith
    | succ k ih =>
      intro j hj hkj
      have hlt : j.val + 1 < n := by have := Fin.lt_def.mp hj; omega
      let j1 : Fin n := ⟨j.val + 1, hlt⟩
      have hj1i : j1 < i := by change j.val + 1 < i.val; have := Fin.lt_def.mp hj; omega
      have hih := ih j1 hj1i
        (by change i.val - 1 - (j.val + 1) = k; have := Fin.lt_def.mp hj; omega)
      have hvb : (simpleMDP n r ε).val π₁ (.b j) =
          r j + ((simpleMDP n r ε).val π₁ (.b j1) - 2 * ε) := by
        rw [simpleMDP_val_eq n r ε π₁ (by simp), hπ₁_b j, ite_eq_right (ne_of_lt hj), hlow j hj,
          simpleTarget, simpleReward, show simpleNextD j = .d j1 by simp [simpleNextD, hlt, j1],
          (hval₁_low_cd j1 hj1i).2]
      have hfilt : Finset.univ.filter (fun m : Fin n ↦ j ≤ m ∧ m < i) =
          insert j (Finset.univ.filter (fun m : Fin n ↦ j1 ≤ m ∧ m < i)) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h1).imp Eq.symm (fun h ↦ ⟨h, h2⟩),
          fun h ↦ h.elim (fun h ↦ by subst h; exact ⟨le_rfl, hj⟩)
            (fun ⟨h1, h2⟩ ↦ ⟨le_of_lt h1, h2⟩)⟩
      rw [hfilt, Finset.sum_insert (by simp [j1, Fin.le_def]), hvb]; linarith
  have hval₁_b_lt_bi : ∀ j : Fin n, j ≠ i →
      (simpleMDP n r ε).val π₁ (.b j) + 2 * ε < (simpleMDP n r ε).val π₁ (.b i) := by
    intro j hji
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · have hsub : Finset.univ.filter (fun m : Fin n ↦ j ≤ m ∧ m < i) ⊆
          Finset.univ.filter (· < i) := fun m hm ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢; exact hm.2
      have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ ↦ hr_pos m)
      have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have h2n : 2 * ε ≤ 2 * (n : ℝ) * ε := by nlinarith
      linarith [hval₁_low_b_hi j hlt, hr i]
    · rw [hval₁_tail (.b j) (simpleRank_tail_lt i (.b j) hgt)]
      have hle := simple_val_b_le_w hε hr hinv (show i.succ.val ≤ j.val from hgt)
      linarith [h4e i]
  have hval₁_bi_pos : 0 < (simpleMDP n r ε).val π₁ (.b i) := by
    have h0 : 0 ≤ (simpleMDP n r ε).val π (.w i.succ) := by
      by_cases hex : ∃ l : Fin n, i.succ.val ≤ l.val ∧ π (.b l) = true
      · obtain ⟨l, hil, hbl⟩ := hex
        have hle := simple_val_b_le_w hε hr hinv hil
        have h2 := (prop_simple_rew2 (r := r) hε.le hinv l).1
        have hrl : r l ≤ ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ l ≤ m ∧ π (.b m) = true), r m :=
          Finset.single_le_sum (fun m _ ↦ hr_pos m) (by simp [hbl])
        have hnl : ((n - l.val : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n l.val
        have := hri_gt l; nlinarith
      · push Not at hex
        rw [simple_val_w_zero hinv (fun m hm ↦ Bool.eq_false_iff.mpr (hex m hm))]
    linarith [h4e i]
  have hval₁_w_low : ∀ (j : Fin (n + 1)) (hj : j.val < i.val),
      (simpleMDP n r ε).val π₁ (.w j) =
        (simpleMDP n r ε).val π₁ (.b ⟨j.val, lt_trans hj i.isLt⟩) := by
    intro j hj
    let jf : Fin n := ⟨j.val, lt_trans hj i.isLt⟩
    have hwj : π₁ (.w j) = some ⟨jf, le_rfl⟩ := by
      rw [hπ₁_nonbit (.w j) trivial]
      exact hinv.2.2 j jf le_rfl (hlow jf hj) (fun m hm1 hm2 ↦ absurd hm2 (not_lt.mpr hm1))
    rw [simpleMDP_val_eq n r ε π₁ (by simp), hwj, simpleTarget, simpleReward, zero_add]
  have hval₁_wi : (simpleMDP n r ε).val π₁ (.w i.castSucc) =
      (simpleMDP n r ε).val π (.w i.succ) := by
    by_cases hex : ∃ l : Fin n, i.succ.val ≤ l.val ∧ π (.b l) = true
    · obtain ⟨l₀, hil₀, hbl₀, hmin⟩ := simple_min_active_bit (fun m ↦ π (.b m)) i.succ hex
      have hmin' : ∀ m : Fin n, i.castSucc.val ≤ m.val → m < l₀ → π (.b m) = false := by
        intro m hm1 hm2
        rcases eq_or_lt_of_le (show i.val ≤ m.val from hm1) with heq | hlt
        · rw [Fin.ext heq.symm, hbi]
        · exact hmin m hlt hm2
      have hw1 : π₁ (.w i.castSucc) = some ⟨l₀, le_of_lt hil₀⟩ := by
        rw [hπ₁_nonbit (.w i.castSucc) trivial]
        exact hinv.2.2 i.castSucc l₀ (le_of_lt hil₀) hbl₀ hmin'
      rw [simpleMDP_val_eq n r ε π₁ (by simp), hw1, simpleTarget, simpleReward, zero_add,
        hval₁_tail (.b l₀) (simpleRank_tail_lt i (.b l₀) hil₀),
        simple_val_w_of_min hinv hil₀ hbl₀ hmin]
    · push Not at hex
      have hall : ∀ m : Fin n, i.succ.val ≤ m.val → π (.b m) = false :=
        fun m hm ↦ Bool.eq_false_iff.mpr (hex m hm)
      have hall' : ∀ m : Fin n, i.castSucc.val ≤ m.val → π (.b m) = false := by
        intro m hm
        rcases eq_or_lt_of_le (show i.val ≤ m.val from hm) with heq | hlt
        · rw [Fin.ext heq.symm, hbi]
        · exact hall m hlt
      have hw1 : π₁ (.w i.castSucc) = none := by
        rw [hπ₁_nonbit (.w i.castSucc) trivial]; exact hinv.2.1 i.castSucc hall'
      rw [simpleMDP_val_eq n r ε π₁ (by simp), hw1, simpleTarget, simpleReward, zero_add,
        simpleMDP_val_sink, simple_val_w_zero hinv hall]
  -- Phase 2: determine `π₂`.
  have hswitch₁_ci : (simpleMDP n r ε).Switchable π₁ (.c i) := by
    rw [AbsorbingMDP.switchable_iff]
    refine ⟨by simp [simpleMDP], true, ?_⟩
    rw [simpleMDP_appeal_eq n r ε π₁ (by simp), simpleTarget, simpleReward, hval₁_ci]
    linarith [h4e i]
  have hπ₂_w : ∀ j : Fin (n + 1),
      π₂ (.w j) = if h : j.val ≤ i.val then some ⟨i, h⟩ else π (.w j) := by
    intro j
    by_cases hj : j.val ≤ i.val
    · rw [dite_eq_left hj]
      have hval_lt : (simpleMDP n r ε).val π₁ (.w j) < (simpleMDP n r ε).val π₁ (.b i) := by
        rcases lt_or_eq_of_le hj with hlt | heq
        · rw [hval₁_w_low j hlt]
          have hne : (⟨j.val, lt_trans hlt i.isLt⟩ : Fin n) ≠ i :=
            fun h ↦ absurd (congr_arg Fin.val h) (ne_of_lt hlt)
          linarith [hval₁_b_lt_bi ⟨j.val, lt_trans hlt i.isLt⟩ hne]
        · rw [show j = i.castSucc from Fin.ext heq, hval₁_wi]; linarith [h4e i]
      have hsw : (simpleMDP n r ε).Switchable π₁ (.w j) := by
        rw [AbsorbingMDP.switchable_iff]
        refine ⟨by simp [simpleMDP], some ⟨i, hj⟩, ?_⟩
        rwa [simpleMDP_appeal_eq n r ε π₁ (by simp), simpleTarget, simpleReward, zero_add]
      have hmax := (hstep2.1 (.w j) trivial).2 hsw (some ⟨i, hj⟩)
      rw [simpleMDP_appeal_eq n r ε π₁ (by simp), simpleMDP_appeal_eq n r ε π₁ (by simp)] at hmax
      cases hpi2 : π₂ (.w j) with
      | none =>
        simp only [hpi2, simpleTarget, simpleReward, simpleMDP_val_sink, add_zero, zero_add] at hmax
        linarith
      | some k =>
        simp only [hpi2, simpleTarget, simpleReward, zero_add] at hmax
        by_cases hki : k.1 = i
        · congr 1; exact Subtype.ext hki
        · linarith [hval₁_b_lt_bi k.1 hki]
    · rw [dite_eq_right hj]
      have hnosw : ¬(simpleMDP n r ε).Switchable π₁ (.w j) := by
        rw [simple_switchable_iff_of_rank_agree hagree₁
          (simpleRank_tail_lt i (.w j) (by dsimp [Fin.succ]; omega))]
        exact hnonbit (.w j) trivial
      rw [(hstep2.1 (.w j) trivial).1 hnosw, hπ₁_nonbit (.w j) trivial]
  have hπ₂_ci : π₂ (.c i) = true := by
    have hmax := (hstep2.1 (.c i) trivial).2 hswitch₁_ci true
    cases hpi2 : π₂ (.c i) with
    | true => rfl
    | false =>
      rw [hpi2, simpleMDP_appeal_eq n r ε π₁ (by simp),
        simpleMDP_appeal_eq n r ε π₁ (by simp)] at hmax
      simp only [simpleTarget, simpleReward, zero_add, hval₁_wsucc] at hmax
      linarith [h4e i]
  have hπ₂_di : π₂ (.d i) = false := by
    have hnosw : ¬(simpleMDP n r ε).Switchable π₁ (.d i) := by
      rw [AbsorbingMDP.switchable_iff]; rintro ⟨_, a, ha⟩
      cases a with
      | false =>
        rw [simpleMDP_appeal_eq n r ε π₁ (by simp)] at ha
        simp only [simpleTarget, simpleReward, zero_add, hval₁_wsucc, hval₁_di] at ha
        exact lt_irrefl _ ha
      | true =>
        rw [simpleMDP_appeal_eq n r ε π₁ (by simp)] at ha
        simp only [simpleTarget, simpleReward, hval₁_ci, hval₁_di] at ha; linarith
    rw [(hstep2.1 (.d i) trivial).1 hnosw, hπ₁_nonbit (.d i) trivial, (hinv.1 i).2, hbi]
  have hstep_val_low : ∀ j : Fin n, j < i →
      (simpleMDP n r ε).val π₁ (.w j.succ) + r j - 2 * ε ≤ (simpleMDP n r ε).val π₁ (.b j) := by
    intro j hj
    have hvb : (simpleMDP n r ε).val π₁ (.b j) =
        r j + (simpleMDP n r ε).val π₁ (simpleNextD j) := by
      rw [simpleMDP_val_eq n r ε π₁ (by simp), hπ₁_b j, ite_eq_right (ne_of_lt hj), hlow j hj,
        simpleTarget, simpleReward]
    have hlt : j.val + 1 < n := by have : j.val < i.val := hj; omega
    by_cases hji1 : j.val + 1 < i.val
    · let j1 : Fin n := ⟨j.val + 1, hlt⟩
      have hnext : simpleNextD j = .d j1 := by simp [simpleNextD, hlt, j1]
      rw [hnext, (hval₁_low_cd j1 hji1).2] at hvb
      rw [hval₁_w_low j.succ hji1, show (⟨j.succ.val, lt_trans hji1 i.isLt⟩ : Fin n) = j1 from
        Fin.ext rfl]
      linarith
    · have heq : j.val + 1 = i.val := by have : j.val < i.val := hj; omega
      have hnext : simpleNextD j = .d i := by
        simp only [simpleNextD, hlt, ↓reduceDIte]; congr 1; ext; exact heq
      rw [hnext, hval₁_di] at hvb
      rw [show j.succ = i.castSucc from Fin.ext heq, hval₁_wi]; linarith
  have hπ₂_cd_low : ∀ j : Fin n, j < i → π₂ (.c j) = true ∧ π₂ (.d j) = true := by
    intro j hj
    have hcj₁ : π₁ (.c j) = true := by rw [hπ₁_nonbit (.c j) trivial, (hinv.1 j).1, hlow j hj]
    have hdj₁ : π₁ (.d j) = true := by rw [hπ₁_nonbit (.d j) trivial, (hinv.1 j).2, hlow j hj]
    have hnosw_c : ¬(simpleMDP n r ε).Switchable π₁ (.c j) := by
      rw [AbsorbingMDP.switchable_iff]; rintro ⟨_, a, ha⟩
      cases a with
      | true => rw [← hcj₁, (simpleMDP_isProper n r ε π₁).appeal_self] at ha; exact lt_irrefl _ ha
      | false =>
        rw [simpleMDP_appeal_eq n r ε π₁ (by simp), simpleTarget, simpleReward, zero_add,
          (hval₁_low_cd j hj).1] at ha
        linarith [hstep_val_low j hj, h4e j]
    have hnosw_d : ¬(simpleMDP n r ε).Switchable π₁ (.d j) := by
      rw [AbsorbingMDP.switchable_iff]; rintro ⟨_, a, ha⟩
      cases a with
      | true => rw [← hdj₁, (simpleMDP_isProper n r ε π₁).appeal_self] at ha; exact lt_irrefl _ ha
      | false =>
        rw [simpleMDP_appeal_eq n r ε π₁ (by simp), simpleTarget, simpleReward, zero_add,
          (hval₁_low_cd j hj).2] at ha
        linarith [hstep_val_low j hj, h4e j]
    exact ⟨by rw [(hstep2.1 (.c j) trivial).1 hnosw_c, hcj₁],
           by rw [(hstep2.1 (.d j) trivial).1 hnosw_d, hdj₁]⟩
  have hπ₂_cd_high : ∀ j : Fin n, i < j → π₂ (.c j) = π (.c j) ∧ π₂ (.d j) = π (.d j) := by
    intro j hj
    have hnc : ¬(simpleMDP n r ε).Switchable π₁ (.c j) :=
      (simple_switchable_iff_of_rank_agree hagree₁ (simpleRank_tail_lt i (.c j) hj)).not.mpr
        (hnonbit (.c j) trivial)
    have hnd : ¬(simpleMDP n r ε).Switchable π₁ (.d j) :=
      (simple_switchable_iff_of_rank_agree hagree₁ (simpleRank_tail_lt i (.d j) hj)).not.mpr
        (hnonbit (.d j) trivial)
    exact ⟨by rw [(hstep2.1 (.c j) trivial).1 hnc, hπ₁_nonbit (.c j) trivial],
           by rw [(hstep2.1 (.d j) trivial).1 hnd, hπ₁_nonbit (.d j) trivial]⟩
  have hπ₂_b : ∀ j : Fin n, π₂ (.b j) = π₁ (.b j) := by
    intro j
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · have hbj₁ : π₁ (.b j) = true := by rw [hπ₁_b j, ite_eq_right (ne_of_lt hlt), hlow j hlt]
      have hnosw : ¬(simpleMDP n r ε).Switchable π₁ (.b j) := by
        rw [AbsorbingMDP.switchable_iff]; rintro ⟨_, a, ha⟩
        cases a with
        | true => rw [← hbj₁, (simpleMDP_isProper n r ε π₁).appeal_self] at ha; exact lt_irrefl _ ha
        | false =>
          rw [simpleMDP_appeal_eq n r ε π₁ (by simp), simpleTarget, simpleReward, zero_add] at ha
          linarith [hstep_val_low j hlt, h4e j]
      exact (hstep2.2 j).1 hnosw
    · have hbi₁ : π₁ (.b i) = true := by rw [hπ₁_b i, ite_eq_left rfl]
      have hnosw : ¬(simpleMDP n r ε).Switchable π₁ (.b i) := by
        rw [AbsorbingMDP.switchable_iff]; rintro ⟨_, a, ha⟩
        cases a with
        | true => rw [← hbi₁, (simpleMDP_isProper n r ε π₁).appeal_self] at ha; exact lt_irrefl _ ha
        | false =>
          rw [simpleMDP_appeal_eq n r ε π₁ (by simp), simpleTarget, simpleReward, zero_add,
            hval₁_wsucc] at ha
          linarith [h4e i]
      exact (hstep2.2 i).1 hnosw
    · cases hbj : π (.b j) with
      | true =>
        have hnosw : ¬(simpleMDP n r ε).Switchable π₁ (.b j) := by
          rw [simple_switchable_iff_of_rank_agree hagree₁ (simpleRank_tail_lt i (.b j) hgt), hbit j]
          simp [hbj]
        exact (hstep2.2 j).1 hnosw
      | false =>
        have hbj₁ : π₁ (.b j) = false := by rw [hπ₁_b j, ite_eq_right (ne_of_gt hgt), hbj]
        by_cases hsw : (simpleMDP n r ε).Switchable π₁ (.b j)
        · have hne : π₂ (.b j) ≠ true :=
            mt ((hstep2.2 j).2.2 hsw hbj₁).mp (fun h ↦ h.1 (.c i) trivial hswitch₁_ci)
          rw [hbj₁]; exact Bool.eq_false_iff.mpr hne
        · exact (hstep2.2 j).1 hsw
  -- Phase 3: values under `π₂` and determination of `π₃`.
  have hagree₂ : ∀ s : SimpleState n, simpleRank s < simpleRank (.b i) → π₂ s = π s := fun s hs ↦ by
    cases s with
    | b j =>
      have hji : i < j := by simp only [simpleRank] at hs; exact show i.val < j.val by omega
      rw [hπ₂_b j, hπ₁_b j, ite_eq_right (ne_of_gt hji)]
    | c j =>
      exact (hπ₂_cd_high j (by simp only [simpleRank] at hs; exact show i.val < j.val by omega)).1
    | d j =>
      exact (hπ₂_cd_high j (by simp only [simpleRank] at hs; exact show i.val < j.val by omega)).2
    | w j =>
      have hji : ¬j.val ≤ i.val := by simp only [simpleRank] at hs; split_ifs at hs <;> omega
      rw [hπ₂_w j, dite_eq_right hji]
    | dTop => rfl
    | cTop => rfl
    | sink => rfl
  have hval₂_tail : ∀ s : SimpleState n, simpleRank s < simpleRank (.b i) →
      (simpleMDP n r ε).val π₂ s = (simpleMDP n r ε).val π s := fun s hs ↦
    simple_val_eq_of_rank_agree (fun t ht ↦ hagree₂ t (lt_of_le_of_lt ht hs)) s le_rfl
  have hval₂_wsucc : (simpleMDP n r ε).val π₂ (.w i.succ) = (simpleMDP n r ε).val π (.w i.succ) :=
    hval₂_tail _ (simpleRank_tail_lt i (.w i.succ) le_rfl)
  have hval₂_bi : (simpleMDP n r ε).val π₂ (.b i) = (simpleMDP n r ε).val π₁ (.b i) := by
    rw [simpleMDP_val_eq n r ε π₂ (by simp), hπ₂_b i, hπ₁_b i, ite_eq_left rfl, simpleTarget,
      simpleReward, hval₁_bi]
    congr 1; apply hval₂_tail; unfold simpleNextD
    split_ifs with hlt
    · exact simpleRank_tail_lt i (.d ⟨i.val + 1, hlt⟩) (by simp [Fin.lt_def])
    · exact simpleRank_tail_lt i .dTop trivial
  have hval₂_ci : (simpleMDP n r ε).val π₂ (.c i) = (simpleMDP n r ε).val π₁ (.b i) - ε := by
    rw [simpleMDP_val_eq n r ε π₂ (by simp), hπ₂_ci, simpleTarget, simpleReward, hval₂_bi]; ring
  have hval₂_di : (simpleMDP n r ε).val π₂ (.d i) = (simpleMDP n r ε).val π (.w i.succ) := by
    rw [simpleMDP_val_eq n r ε π₂ (by simp), hπ₂_di, simpleTarget, simpleReward, zero_add,
      hval₂_wsucc]
  have hval₂_w_le : ∀ j : Fin (n + 1), j.val ≤ i.val →
      (simpleMDP n r ε).val π₂ (.w j) = (simpleMDP n r ε).val π₁ (.b i) := fun j hj ↦ by
    rw [simpleMDP_val_eq n r ε π₂ (by simp), hπ₂_w j, dite_eq_left hj, simpleTarget, simpleReward,
      zero_add, hval₂_bi]
  have hval₂_low_eq : ∀ j : Fin n, j < i →
      (simpleMDP n r ε).val π₂ (.b j) = (simpleMDP n r ε).val π₁ (.b j) ∧
      (simpleMDP n r ε).val π₂ (.c j) = (simpleMDP n r ε).val π₁ (.c j) ∧
      (simpleMDP n r ε).val π₂ (.d j) = (simpleMDP n r ε).val π₁ (.d j) := by
    have hcd : ∀ j : Fin n, j < i →
        (simpleMDP n r ε).val π₂ (.b j) = (simpleMDP n r ε).val π₁ (.b j) →
        (simpleMDP n r ε).val π₂ (.c j) = (simpleMDP n r ε).val π₁ (.c j) ∧
        (simpleMDP n r ε).val π₂ (.d j) = (simpleMDP n r ε).val π₁ (.d j) := fun j hj hvb ↦ by
      have hvc : (simpleMDP n r ε).val π₂ (.c j) = (simpleMDP n r ε).val π₁ (.c j) := by
        rw [simpleMDP_val_eq n r ε π₂ (by simp), simpleMDP_val_eq n r ε π₁ (by simp),
          (hπ₂_cd_low j hj).1, hπ₁_nonbit (.c j) trivial, (hinv.1 j).1, hlow j hj, simpleTarget,
          simpleReward, hvb]
      have hvd : (simpleMDP n r ε).val π₂ (.d j) = (simpleMDP n r ε).val π₁ (.d j) := by
        rw [simpleMDP_val_eq n r ε π₂ (by simp), simpleMDP_val_eq n r ε π₁ (by simp),
          (hπ₂_cd_low j hj).2, hπ₁_nonbit (.d j) trivial, (hinv.1 j).2, hlow j hj, simpleTarget,
          simpleReward, hvc]
      exact ⟨hvc, hvd⟩
    suffices h : ∀ k : ℕ, ∀ j : Fin n, j < i → i.val - 1 - j.val = k →
        (simpleMDP n r ε).val π₂ (.b j) = (simpleMDP n r ε).val π₁ (.b j) by
      intro j hj
      have hvb := h (i.val - 1 - j.val) j hj rfl
      exact ⟨hvb, hcd j hj hvb⟩
    intro k; induction k with
    | zero =>
      intro j hj hkj
      have hji1 : j.val + 1 = i.val := by have := Fin.lt_def.mp hj; omega
      have hlt : j.val + 1 < n := by omega
      have hnext : simpleNextD j = .d i := by
        simp only [simpleNextD, hlt, ↓reduceDIte]; congr 1; ext; exact hji1
      rw [simpleMDP_val_eq n r ε π₂ (by simp), simpleMDP_val_eq n r ε π₁ (by simp),
        hπ₂_b j, hπ₁_b j, ite_eq_right (ne_of_lt hj), hlow j hj, simpleTarget, simpleReward,
        hnext, hval₂_di, hval₁_di]
    | succ k ih =>
      intro j hj hkj
      have hlt : j.val + 1 < n := by have := Fin.lt_def.mp hj; omega
      let j1 : Fin n := ⟨j.val + 1, hlt⟩
      have hj1i : j1 < i := by change j.val + 1 < i.val; have := Fin.lt_def.mp hj; omega
      have hih := ih j1 hj1i
        (by change i.val - 1 - (j.val + 1) = k; have := Fin.lt_def.mp hj; omega)
      have hnext : simpleNextD j = .d j1 := by simp [simpleNextD, hlt, j1]
      rw [simpleMDP_val_eq n r ε π₂ (by simp), simpleMDP_val_eq n r ε π₁ (by simp),
        hπ₂_b j, hπ₁_b j, ite_eq_right (ne_of_lt hj), hlow j hj, simpleTarget, simpleReward,
        hnext, (hcd j1 hj1i hih).2]
  have hswitch₂_di : (simpleMDP n r ε).Switchable π₂ (.d i) := by
    rw [AbsorbingMDP.switchable_iff]; refine ⟨by simp [simpleMDP], true, ?_⟩
    rw [simpleMDP_appeal_eq n r ε π₂ (by simp), simpleTarget, simpleReward, hval₂_di, hval₂_ci]
    linarith [h4e i]
  have hπ₃_di : π₃ (.d i) = true := by
    have hmax := (hstep3.1 (.d i) trivial).2 hswitch₂_di true
    cases hpi3 : π₃ (.d i) with
    | true => rfl
    | false =>
      rw [hpi3, simpleMDP_appeal_eq n r ε π₂ (by simp),
        simpleMDP_appeal_eq n r ε π₂ (by simp)] at hmax
      simp only [simpleTarget, simpleReward, zero_add, hval₂_wsucc, hval₂_ci] at hmax
      linarith [h4e i]
  have hπ₃_ci : π₃ (.c i) = true := by
    have hnosw : ¬(simpleMDP n r ε).Switchable π₂ (.c i) := by
      rw [AbsorbingMDP.switchable_iff]; rintro ⟨_, a, ha⟩
      cases a with
      | true => rw [← hπ₂_ci, (simpleMDP_isProper n r ε π₂).appeal_self] at ha; exact lt_irrefl _ ha
      | false =>
        rw [simpleMDP_appeal_eq n r ε π₂ (by simp), simpleTarget, simpleReward, zero_add,
          hval₂_wsucc, hval₂_ci] at ha; linarith [h4e i]
    rw [(hstep3.1 (.c i) trivial).1 hnosw, hπ₂_ci]
  have hπ₃_bi : π₃ (.b i) = true := by
    have hbi₂ : π₂ (.b i) = true := by rw [hπ₂_b i, hπ₁_b i, ite_eq_left rfl]
    have hnosw : ¬(simpleMDP n r ε).Switchable π₂ (.b i) := by
      rw [AbsorbingMDP.switchable_iff]; rintro ⟨_, a, ha⟩
      cases a with
      | true => rw [← hbi₂, (simpleMDP_isProper n r ε π₂).appeal_self] at ha; exact lt_irrefl _ ha
      | false =>
        rw [simpleMDP_appeal_eq n r ε π₂ (by simp), simpleTarget, simpleReward, zero_add,
          hval₂_wsucc, hval₂_bi] at ha; linarith [h4e i]
    rw [(hstep3.2 i).1 hnosw, hbi₂]
  have hπ₃_w : ∀ j : Fin (n + 1), π₃ (.w j) = π₂ (.w j) := by
    intro j
    refine (hstep3.1 (.w j) trivial).1 ?_
    by_cases hj : j.val ≤ i.val
    · rw [AbsorbingMDP.switchable_iff]; rintro ⟨_, a, ha⟩
      rw [hval₂_w_le j hj, simpleMDP_appeal_eq n r ε π₂ (by simp)] at ha
      cases a with
      | none =>
        simp only [simpleTarget, simpleReward, simpleMDP_val_sink, add_zero] at ha; linarith
      | some k =>
        simp only [simpleTarget, simpleReward, zero_add] at ha
        rcases lt_trichotomy k.1 i with hlt | heq | hgt
        · rw [(hval₂_low_eq k.1 hlt).1] at ha; linarith [hval₁_b_lt_bi k.1 (ne_of_lt hlt)]
        · rw [heq, hval₂_bi] at ha; exact lt_irrefl _ ha
        · rw [hval₂_tail (.b k.1) (simpleRank_tail_lt i (.b k.1) hgt),
            ← hval₁_tail (.b k.1) (simpleRank_tail_lt i (.b k.1) hgt)] at ha
          linarith [hval₁_b_lt_bi k.1 (ne_of_gt hgt)]
    · rw [simple_switchable_iff_of_rank_agree hagree₂
        (simpleRank_tail_lt i (.w j) (by dsimp [Fin.succ]; omega))]
      exact hnonbit (.w j) trivial
  have hπ₃_low : ∀ j : Fin n, j < i →
      π₃ (.b j) = false ∧ π₃ (.c j) = false ∧ π₃ (.d j) = false := by
    intro j hj
    have hj1 : j.succ.val ≤ i.val := hj
    have hbj₂ : π₂ (.b j) = true := by rw [hπ₂_b j, hπ₁_b j, ite_eq_right (ne_of_lt hj), hlow j hj]
    have hsw_b : (simpleMDP n r ε).Switchable π₂ (.b j) := by
      rw [AbsorbingMDP.switchable_iff]; refine ⟨by simp [simpleMDP], false, ?_⟩
      rw [simpleMDP_appeal_eq n r ε π₂ (by simp), simpleTarget, simpleReward, zero_add,
        hval₂_w_le j.succ hj1, (hval₂_low_eq j hj).1]
      linarith [hval₁_b_lt_bi j (ne_of_lt hj)]
    have hsw_c : (simpleMDP n r ε).Switchable π₂ (.c j) := by
      rw [AbsorbingMDP.switchable_iff]; refine ⟨by simp [simpleMDP], false, ?_⟩
      rw [simpleMDP_appeal_eq n r ε π₂ (by simp), simpleTarget, simpleReward, zero_add,
        hval₂_w_le j.succ hj1, (hval₂_low_eq j hj).2.1, (hval₁_low_cd j hj).1]
      linarith [hval₁_b_lt_bi j (ne_of_lt hj)]
    have hsw_d : (simpleMDP n r ε).Switchable π₂ (.d j) := by
      rw [AbsorbingMDP.switchable_iff]; refine ⟨by simp [simpleMDP], false, ?_⟩
      rw [simpleMDP_appeal_eq n r ε π₂ (by simp), simpleTarget, simpleReward, zero_add,
        hval₂_w_le j.succ hj1, (hval₂_low_eq j hj).2.2, (hval₁_low_cd j hj).2]
      linarith [hval₁_b_lt_bi j (ne_of_lt hj)]
    have h3c : π₃ (.c j) = false := by
      have hmax := (hstep3.1 (.c j) trivial).2 hsw_c false
      cases hpi3 : π₃ (.c j) with
      | false => rfl
      | true =>
        rw [hpi3, simpleMDP_appeal_eq n r ε π₂ (by simp),
          simpleMDP_appeal_eq n r ε π₂ (by simp)] at hmax
        simp only [simpleTarget, simpleReward, zero_add, hval₂_w_le j.succ hj1,
          (hval₂_low_eq j hj).1] at hmax
        linarith [hval₁_b_lt_bi j (ne_of_lt hj)]
    have h3d : π₃ (.d j) = false := by
      have hmax := (hstep3.1 (.d j) trivial).2 hsw_d false
      cases hpi3 : π₃ (.d j) with
      | false => rfl
      | true =>
        rw [hpi3, simpleMDP_appeal_eq n r ε π₂ (by simp),
          simpleMDP_appeal_eq n r ε π₂ (by simp)] at hmax
        simp only [simpleTarget, simpleReward, zero_add, hval₂_w_le j.succ hj1,
          (hval₂_low_eq j hj).2.1, (hval₁_low_cd j hj).1] at hmax
        linarith [hval₁_b_lt_bi j (ne_of_lt hj)]
    exact ⟨(hstep3.2 j).2.1 hsw_b hbj₂, h3c, h3d⟩
  have hπ₃_high : ∀ j : Fin n, i < j →
      π₃ (.b j) = π (.b j) ∧ π₃ (.c j) = π (.c j) ∧ π₃ (.d j) = π (.d j) := by
    intro j hj
    have hnc : ¬(simpleMDP n r ε).Switchable π₂ (.c j) :=
      (simple_switchable_iff_of_rank_agree hagree₂ (simpleRank_tail_lt i (.c j) hj)).not.mpr
        (hnonbit (.c j) trivial)
    have hnd : ¬(simpleMDP n r ε).Switchable π₂ (.d j) :=
      (simple_switchable_iff_of_rank_agree hagree₂ (simpleRank_tail_lt i (.d j) hj)).not.mpr
        (hnonbit (.d j) trivial)
    have h3b : π₃ (.b j) = π (.b j) := by
      cases hbj : π (.b j) with
      | true =>
        have hnb : ¬(simpleMDP n r ε).Switchable π₂ (.b j) := by
          rw [simple_switchable_iff_of_rank_agree hagree₂ (simpleRank_tail_lt i (.b j) hj), hbit j]
          simp [hbj]
        rw [(hstep3.2 j).1 hnb, hπ₂_b j, hπ₁_b j, ite_eq_right (ne_of_gt hj), hbj]
      | false =>
        have hbj₂ : π₂ (.b j) = false := by rw [hπ₂_b j, hπ₁_b j, ite_eq_right (ne_of_gt hj), hbj]
        by_cases hsw : (simpleMDP n r ε).Switchable π₂ (.b j)
        · exact Bool.eq_false_iff.mpr
            (mt ((hstep3.2 j).2.2 hsw hbj₂).mp (fun h ↦ h.1 (.d i) trivial hswitch₂_di))
        · rw [(hstep3.2 j).1 hsw, hbj₂]
    exact ⟨h3b,
      by rw [(hstep3.1 (.c j) trivial).1 hnc, (hπ₂_cd_high j hj).1],
      by rw [(hstep3.1 (.d j) trivial).1 hnd, (hπ₂_cd_high j hj).2]⟩
  have hinv3 : SimpleInvariant n π₃ := by
    refine ⟨fun j ↦ ?_, fun j hj ↦ ?_, fun j l hjl hbl hmin ↦ ?_⟩
    · rcases lt_trichotomy j i with hlt | rfl | hgt
      · obtain ⟨hb, hc, hd⟩ := hπ₃_low j hlt; rw [hb, hc, hd]; exact ⟨rfl, rfl⟩
      · rw [hπ₃_bi, hπ₃_ci, hπ₃_di]; exact ⟨rfl, rfl⟩
      · obtain ⟨hb, hc, hd⟩ := hπ₃_high j hgt; rw [hb, hc, hd]; exact hinv.1 j
    · have hji : ¬j.val ≤ i.val := fun hle ↦ absurd (hj i hle) (by simp [hπ₃_bi])
      rw [hπ₃_w j, hπ₂_w j, dite_eq_right hji]
      refine hinv.2.1 j fun m hm ↦ ?_
      have him : i < m := by change i.val < m.val; omega
      rw [← (hπ₃_high m him).1]; exact hj m hm
    · by_cases hji : j.val ≤ i.val
      · have hli : l = i := by
          rcases lt_trichotomy l i with hlt | rfl | hgt
          · exact absurd hbl (by simp [(hπ₃_low l hlt).1])
          · rfl
          · exact absurd (hmin i hji hgt) (by simp [hπ₃_bi])
        subst hli; rw [hπ₃_w j, hπ₂_w j, dite_eq_left hji]
      · have hli : i < l := by change i.val < l.val; omega
        rw [hπ₃_w j, hπ₂_w j, dite_eq_right hji]
        refine hinv.2.2 j l hjl (by rwa [← (hπ₃_high l hli).1]) fun m hm1 hm2 ↦ ?_
        have him : i < m := by change i.val < m.val; omega
        rw [← (hπ₃_high m him).1]; exact hmin m hm1 hm2
  exact ⟨⟨.b i, (hbit i).mpr hbi⟩, ⟨.c i, hswitch₁_ci⟩, ⟨.d i, hswitch₂_di⟩, hπ₂_b, hinv3,
    bitVal_succ _ _ i hlow hbi (fun j hj ↦ (hπ₃_low j hj).1) hπ₃_bi
      (fun j hj ↦ (hπ₃_high j hj).1)⟩

/-- **Theorem 1 (`thm:hybrid`, `greedy.tex:167-200`)**: starting from `π_0`, any hybrid PI run takes
exactly `3 * (2 ^ n - 1)` switches (at least `2 ^ n` iterations for `n ≥ 1`) to reach the optimal
all-one policy, visiting all `2 ^ n` bit configurations. -/
theorem theorem_hybrid {n : ℕ} {r : Fin n → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hr : ∀ i : Fin n,
      (∑ j ∈ Finset.univ.filter (· < i), r j) + (2 * (n : ℝ) + 2) * ε < r i)
    (πs : ℕ → AbsorbingMDP.Policy (SimpleState n) (SimpleAction n))
    (hrun : AbsorbingMDP.IsRun (IsHybridStep n r ε) (simpleAllZeroPolicy n) (3 * (2 ^ n - 1)) πs) :
    (∀ m : ℕ, m < 2 ^ n →
      SimpleInvariant n (πs (3 * m)) ∧ bitVal (fun k ↦ πs (3 * m) (.b k)) = m) ∧
    (∀ t : ℕ, t < 3 * (2 ^ n - 1) → ∃ s, (simpleMDP n r ε).Switchable (πs t) s) ∧
    (∀ (π' : AbsorbingMDP.Policy (SimpleState n) (SimpleAction n)) (s : SimpleState n),
      (simpleMDP n r ε).val π' s ≤ (simpleMDP n r ε).val (πs (3 * (2 ^ n - 1))) s) := by
  rw [AbsorbingMDP.isRun_iff] at hrun
  have hnotmax_of : ∀ m < 2 ^ n - 1, bitVal (fun k ↦ πs (3 * m) (.b k)) = m →
      ∃ k : Fin n, πs (3 * m) (.b k) = false := fun m hm hv ↦ by
    by_contra hall; push Not at hall
    have := (bitVal_eq_max_iff (fun k ↦ πs (3 * m) (.b k))).mpr
      (fun k ↦ Bool.eq_true_of_not_eq_false (hall k)); omega
  have hmain : ∀ m : ℕ, m < 2 ^ n →
      SimpleInvariant n (πs (3 * m)) ∧ bitVal (fun k ↦ πs (3 * m) (.b k)) = m := by
    intro m; induction m with
    | zero => intro _; simp only [mul_zero, hrun.1]; exact ⟨simpleInvariant_of_bits n _,
      bitVal_false n⟩
    | succ m ih =>
      intro hm; obtain ⟨hinv_m, hval_m⟩ := ih (by omega)
      have hround := simple_three_phase_round hε hr hinv_m (hnotmax_of m (by omega) hval_m)
        (hrun.2 (3 * m) (by omega)) (hrun.2 (3 * m + 1) (by omega)) (hrun.2 (3 * m + 2) (by omega))
      rw [show 3 * m + 2 + 1 = 3 * (m + 1) by omega] at hround
      exact ⟨hround.2.2.2.2.1, by rw [hround.2.2.2.2.2, hval_m]⟩
  refine ⟨hmain, fun t ht ↦ ?_, ?_⟩
  · obtain ⟨hinv_m, hval_m⟩ := hmain (t / 3) (by omega)
    have hround := simple_three_phase_round hε hr hinv_m (hnotmax_of (t / 3) (by omega) hval_m)
      (hrun.2 (3 * (t / 3)) (by omega)) (hrun.2 (3 * (t / 3) + 1) (by omega))
      (hrun.2 (3 * (t / 3) + 2) (by omega))
    rcases (show t = 3 * (t / 3) ∨ t = 3 * (t / 3) + 1 ∨ t = 3 * (t / 3) + 2 by omega) with
      h0 | h1 | h2
    · rw [h0]; exact hround.1
    · rw [h1]; exact hround.2.1
    · rw [h2]; exact hround.2.2.1
  · have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    obtain ⟨hinv_last, hval_last⟩ := hmain (2 ^ n - 1) (by omega)
    have hall := (bitVal_eq_max_iff _).mp hval_last
    have hloc : (simpleMDP n r ε).IsLocallyOptimal (πs (3 * (2 ^ n - 1))) := by
      rw [AbsorbingMDP.isLocallyOptimal_iff]
      obtain ⟨hnb, hb⟩ := lemma_simple_phases hε hr hinv_last
      intro s; cases s with | b i => rw [hb i]; simp [hall i] | _ => exact hnb _ trivial
    exact fun π' ↦ (simpleMDP_isProper n r ε _).val_le_of_not_switchable
      (simpleMDP_isProper n r ε π') hloc

/-- Concrete Section 3.1 instantiation (`greedy.tex:29`): `r(i) = 2 ^ (2 * (i + 1))` and any
`0 < ε < 1 / (2 * n + 2)` satisfy the reward growth hypothesis of `theorem_hybrid`. -/
theorem simple_concrete_reward_growth {n : ℕ} {ε : ℝ} (_hε : 0 < ε)
    (hε_hi : ε < 1 / (2 * (n : ℝ) + 2)) (i : Fin n) :
    (∑ j ∈ Finset.univ.filter (· < i), (2 : ℝ) ^ (2 * (j.val + 1))) +
      (2 * (n : ℝ) + 2) * ε < (2 : ℝ) ^ (2 * (i.val + 1)) := by
  have hgeom : 3 * (∑ j ∈ Finset.univ.filter (· < i), (2 : ℝ) ^ (2 * (j.val + 1))) + 4 =
      (2 : ℝ) ^ (2 * (i.val + 1)) := by
    have hbij : ∑ j ∈ Finset.univ.filter (· < i), (2 : ℝ) ^ (2 * (j.val + 1)) =
        ∑ k ∈ Finset.range i.val, (4 : ℝ) ^ (k + 1) := by
      refine Finset.sum_nbij Fin.val (fun j hj ↦ Finset.mem_range.mpr (by simpa using hj))
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, lt_trans (Finset.mem_range.mp hk) i.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
        (fun j _ ↦ by rw [pow_mul]; norm_num)
    rw [hbij, show (2 : ℝ) ^ (2 * (i.val + 1)) = (4 : ℝ) ^ (i.val + 1) by rw [pow_mul]; norm_num]
    clear hbij
    induction i.val with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ, show (4 : ℝ) ^ (m + 1 + 1) =
        4 * (4 : ℝ) ^ (m + 1) by rw [pow_succ]; ring]
      linarith
  have h1 : (2 * (n : ℝ) + 2) * ε < 1 := (lt_div_iff₀' (by positivity)).mp hε_hi
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * (i.val + 1)) := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ (2 * (i.val + 1)) := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

end Papers.arxiv_2212_00083
