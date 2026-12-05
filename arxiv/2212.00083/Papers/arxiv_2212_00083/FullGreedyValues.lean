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
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2 (Part 1): Full Greedy Construction — MDP, Invariants, and Propositions

Formalizes the parameterized full Greedy PI construction of Section 3.2 (`greedy.tex:203-453`):
* `fullGadgetCount`: `f(i) = 6 * (i + 1) + 3` for `0`-based bit index `i` (matching `3 + 6i` in
  `1`-based indexing).
* `FullParams`, `FullGoodParams`: parameterized rewards, costs, probabilities, and Propositions 5, 6
  (repaired to `i > 1`, i.e., `0 < i.val`, with compiling `i = 1` failure witness), and 9.
* `FullState`, `FullAction`, `fullMDP`, `fullMDP_isProper`: the `(6n + 2)`-state MDP with `b_i^-`,
  `b_i^+`, and actions `a^i_0, …, a^i_{f(i)}, 1` at each `b_i` (`i > 0`).
* `FullWeakInvariant`, `FullStrongInvariant`: weak and strong invariants (`greedy.tex:238-266`).
* `lemma_wb` (`lemma:wb`), `prop_maxval` (`prop:maxval`), `prop_valbound` (`prop:valbound`),
  `lemma_delta` (`lemma:delta`), `lemma_action1` (`lemma:action1`),
  `lemma_switchable` (`lemma:switchable`).
* Concrete Section 3.2 parameters (`fullConcreteParams`) and their verification
  (`fullConcreteParams_good`), plus the compiling witness `prop_cost_fails_at_one` showing
  Proposition 6 fails at `i = 1` (`c(1) = 0`).
-/

public section

namespace Papers.arxiv_2212_00083

open PaperLib.Probability.Control

/-- Gadget action count `f(i) = 3 + 6 * (i + 1) = 6 * i + 9` for `0`-based bit index `i`
(`greedy.tex:205, 252`). -/
@[expose] def fullGadgetCount (i : ℕ) : ℕ := 6 * (i + 1) + 3

theorem fullGadgetCount_eq (i : ℕ) : fullGadgetCount i = 6 * (i + 1) + 3 := rfl

/-- Parameter bundle for the parameterized full Greedy PI construction (`greedy.tex:203-271`). -/
structure FullParams (n : ℕ) where
  /-- Large positive rewards `r(i)` collected along action 1 of `b_i`. -/
  r : Fin n → ℝ
  /-- Large costs `c(i)` on `b_i^- → b_i` (`c 0 = 0` by convention for `b_1`). -/
  c : Fin n → ℝ
  /-- Small costs `ε(c_i)` on action 1 of `c_i` (`i < n`). -/
  εc : Fin n → ℝ
  /-- Small costs `ε(d_i)` on action 1 of `d_i` (`i < n`). -/
  εd : Fin n → ℝ
  /-- Small cost `ε(c_{n+1})` on `c_{n+1} → sink`. -/
  εcTop : ℝ
  /-- Small cost `ε(d_{n+1})` on `d_{n+1} → c_{n+1}`. -/
  εdTop : ℝ
  /-- Common upper bound `ε_max` on all small `ε` costs. -/
  εMax : ℝ
  /-- Small rewards `δ^i_j` on gadget actions `a^i_j` (`δ i 0 = 0`). -/
  δ : (i : Fin n) → Fin (fullGadgetCount i.val + 1) → ℝ
  /-- Common upper bound `δ_max` on all small `δ` rewards. -/
  δMax : ℝ
  /-- Exit probabilities `p^i_j` on gadget actions `a^i_j` (`j ≥ 1`). -/
  p : (i : Fin n) → Fin (fullGadgetCount i.val + 1) → ℝ
  /-- Exit probabilities `α_i` on action 1 of `b_i` (`i > 0`). -/
  α : Fin n → ℝ

/-- Abstract parameter-range conditions (Propositions 5, 6 for `i > 1`, and 9) sufficient for
`lemma_switchable` and the 4-phase binary counter (`greedy.tex:280-399`, `greedy.tex:644-751`,
`reachability.tex:36-90`). -/
structure FullGoodParams {n : ℕ} (P : FullParams n) : Prop where
  hr_pos : ∀ i, 0 < P.r i
  hc_zero : ∀ h0 : 0 < n, P.c ⟨0, h0⟩ = 0
  hc_pos : ∀ i : Fin n, 0 < i.val → 0 < P.c i
  hεMax_pos : 0 < P.εMax
  hεc_pos : ∀ i, 0 < P.εc i
  hεc_le : ∀ i, P.εc i ≤ P.εMax
  hεd_pos : ∀ i, 0 < P.εd i
  hεd_le : ∀ i, P.εd i ≤ P.εMax
  hεcTop_pos : 0 < P.εcTop
  hεcTop_le : P.εcTop ≤ P.εMax
  hεdTop_pos : 0 < P.εdTop
  hεdTop_le : P.εdTop ≤ P.εMax
  hδMax_pos : 0 < P.δMax
  hδ_zero : ∀ i, P.δ i 0 = 0
  hδ_mono : ∀ i : Fin n, 0 < i.val → StrictMono (P.δ i)
  hδ_le : ∀ i j, P.δ i j ≤ P.δMax
  hp_pos : ∀ (i : Fin n) (j : Fin (fullGadgetCount i.val + 1)), 0 < j.val → 0 < P.p i j
  hp_lt : ∀ (i : Fin n) (j : Fin (fullGadgetCount i.val + 1)), 0 < j.val → P.p i j < 1
  hα_pos : ∀ i, 0 < P.α i
  hα_lt : ∀ i, P.α i < 1
  /-- **Proposition 5 (`prop:rewcost`)**: `r(i) - c(i) - 2n ε_max - δ_max > ∑_{j < i} r(j)`. -/
  hrewcost : ∀ i : Fin n,
    ∑ j ∈ Finset.univ.filter (· < i), P.r j < P.r i - P.c i - 2 * (n : ℝ) * P.εMax - P.δMax
  /-- Small-`n` guard (`n = 1` case; automatically implied by `hrewcost` when `n ≥ 2`). -/
  h4eps : ∀ i : Fin n, 4 * P.εMax < P.r i - P.c i
  /-- **Proposition 6 (`prop:cost`, repaired to `i > 1`)**:
  `c(i) > δ_max + 2n ε_max + ∑_{j < i} r(j)` for all `0 < i.val`. -/
  hcost : ∀ i : Fin n, 0 < i.val →
    P.δMax + 2 * (n : ℝ) * P.εMax + ∑ j ∈ Finset.univ.filter (· < i), P.r j < P.c i
  /-- **Proposition 9 (`prop:action1`)**, gadget ordering:
  `p_{j2} (δ_{j2} - δ_j) < p_{j1} (δ_{j1} - δ_j)` for `j < j1 < j2`. -/
  haction1_step : ∀ (i : Fin n), 0 < i.val →
    ∀ (j j1 j2 : Fin (fullGadgetCount i.val + 1)), j < j1 → j1 < j2 →
      P.p i j2 * (P.δ i j2 - P.δ i j) < P.p i j1 * (P.δ i j1 - P.δ i j)
  /-- **Proposition 9 (`prop:action1`)**, action 1 vs `a^i_{j1}` (`j < j1`). -/
  hα_vs_gadget : ∀ (i : Fin n), 0 < i.val →
    ∀ (j j1 : Fin (fullGadgetCount i.val + 1)), j < j1 →
      P.α i * (P.r i + ∑ k ∈ Finset.univ.filter (i < ·), P.r k) <
        P.p i j1 * (P.δ i j1 - P.δ i j)
  /-- Phase-3 reset guard (`greedy.tex:511` repair): action-1 appeal increment is smaller than the
  `val(w_1) - (val(b_1) + δ_max)` margin. -/
  hα_vs_reset : ∀ (i i' : Fin n), i < i' →
    P.α i' * (P.r i' + ∑ k ∈ Finset.univ.filter (i' < ·), P.r k) <
      P.r i - P.c i - 2 * (n : ℝ) * P.εMax - P.δMax - ∑ k ∈ Finset.univ.filter (· < i), P.r k

theorem FullGoodParams.hc_nonneg {n : ℕ} {P : FullParams n} (hP : FullGoodParams P) (i : Fin n) :
    0 ≤ P.c i := by
  by_cases hi : 0 < i.val
  · exact (hP.hc_pos i hi).le
  · have h0 : i = ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ := Fin.ext (by dsimp; omega)
    rw [h0, hP.hc_zero]

theorem FullGoodParams.hδ_nonneg {n : ℕ} {P : FullParams n} (hP : FullGoodParams P)
    (i : Fin n) (hi : 0 < i.val) (j : Fin (fullGadgetCount i.val + 1)) : 0 ≤ P.δ i j := by
  by_cases hj : j = 0
  · rw [hj, hP.hδ_zero]
  · have hpos : (0 : Fin (fullGadgetCount i.val + 1)) < j :=
      Fin.pos_of_ne_zero hj
    rw [← hP.hδ_zero i]
    exact (hP.hδ_mono i hi hpos).le

/-- States of the full Greedy PI construction (`greedy.tex:203-235`, `fig:b_i`):
`sink`, `w_1..w_{n+1}`, `b_1..b_n`, `b_i^-, b_i^+` for `i ≥ 2`, `c_1..c_{n+1}`, `d_1..d_{n+1}`
(`6n + 2` states for `n ≥ 1`). -/
inductive FullState (n : ℕ) : Type
  | sink
  | w (i : Fin (n + 1))
  | b (i : Fin n)
  | bMinus (i : { i : Fin n // 0 < i.val })
  | bPlus (i : { i : Fin n // 0 < i.val })
  | c (i : Fin (n + 1))
  | d (i : Fin (n + 1))
  deriving DecidableEq

/-- Equivalence packaging `FullState n` as a finite sum type. -/
def fullStateEquiv (n : ℕ) :
    FullState n ≃
      Unit ⊕ Fin (n + 1) ⊕ Fin n ⊕ { i : Fin n // 0 < i.val } ⊕
        { i : Fin n // 0 < i.val } ⊕ Fin (n + 1) ⊕ Fin (n + 1) where
  toFun
    | .sink => .inl ()
    | .w i => .inr (.inl i)
    | .b i => .inr (.inr (.inl i))
    | .bMinus i => .inr (.inr (.inr (.inl i)))
    | .bPlus i => .inr (.inr (.inr (.inr (.inl i))))
    | .c i => .inr (.inr (.inr (.inr (.inr (.inl i)))))
    | .d i => .inr (.inr (.inr (.inr (.inr (.inr i)))))
  invFun
    | .inl () => .sink
    | .inr (.inl i) => .w i
    | .inr (.inr (.inl i)) => .b i
    | .inr (.inr (.inr (.inl i))) => .bMinus i
    | .inr (.inr (.inr (.inr (.inl i)))) => .bPlus i
    | .inr (.inr (.inr (.inr (.inr (.inl i))))) => .c i
    | .inr (.inr (.inr (.inr (.inr (.inr i))))) => .d i
  left_inv s := by cases s <;> rfl
  right_inv x := by rcases x with ⟨⟩ | i | i | i | i | i | i <;> rfl

instance instFintypeFullState (n : ℕ) : Fintype (FullState n) :=
  Fintype.ofEquiv _ (fullStateEquiv n).symm

/-- Exact vertex count `Fintype.card (FullState n) = 6 * n + 2` for `n ≥ 1`. -/
theorem card_fullState {n : ℕ} (hn : 1 ≤ n) : Fintype.card (FullState n) = 6 * n + 2 := by
  have hsub : Fintype.card { i : Fin n // 0 < i.val } = n - 1 := by
    have h1 : Fintype.card { i : Fin n // 0 < i.val } =
        (Finset.univ.filter (fun i : Fin n ↦ 0 < i.val)).card := Fintype.card_subtype _
    rw [h1]
    have h2 : (Finset.univ.filter (fun i : Fin n ↦ 0 < i.val)) =
        Finset.univ.erase ⟨0, hn⟩ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase,
        ne_eq, Fin.ext_iff]; change 0 < i.val ↔ i.val ≠ 0; omega
    rw [h2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [Fintype.card_congr (fullStateEquiv n)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, hsub]
  omega

/-- Action space at each state of `FullState n`:
* `w i` (`i < n`): `none` = sink, `some ⟨j, _⟩` = `b_j` (`j ≥ i`).
* `b i` (`i > 0`): `some j` = gadget action `a^i_j` (`0 ≤ j ≤ f(i)`), `none` = action `1`.
* `b 0`: `Bool` (`false` = `w_2`, `true` = `d_2`).
* `c i`, `d i` (`i < n`): `Bool`.
* All other states (`sink`, `w n`, `bMinus`, `bPlus`, `c n`, `d n`): `Unit`. -/
abbrev FullAction (n : ℕ) : FullState n → Type
  | .sink => Unit
  | .w i => if i.val < n then Option { j : Fin n // i.val ≤ j.val } else Unit
  | .b i => if 0 < i.val then Option (Fin (fullGadgetCount i.val + 1)) else Bool
  | .bMinus _ => Unit
  | .bPlus _ => Unit
  | .c i => if i.val < n then Bool else Unit
  | .d i => if i.val < n then Bool else Unit

instance instDecidableEqFullAction (n : ℕ) (s : FullState n) : DecidableEq (FullAction n s) := by
  cases s with
  | sink | bMinus _ | bPlus _ => dsimp [FullAction]; infer_instance
  | w i | c i | d i => dsimp [FullAction]; split_ifs <;> infer_instance
  | b i => dsimp [FullAction]; split_ifs <;> infer_instance

instance instFintypeFullAction (n : ℕ) (s : FullState n) : Fintype (FullAction n s) := by
  cases s with
  | sink | bMinus _ | bPlus _ => dsimp [FullAction]; infer_instance
  | w i | c i | d i => dsimp [FullAction]; split_ifs <;> infer_instance
  | b i => dsimp [FullAction]; split_ifs <;> infer_instance

/-- Target state of `w_i` / `c_i` pointing to bit `j`: `b 0` if `j = 0`, else `bMinus j`. -/
@[expose] def fullBitEntry {n : ℕ} (j : Fin n) : FullState n :=
  if h : 0 < j.val then .bMinus ⟨j, h⟩ else .b j

theorem fullBitEntry_of_pos {n : ℕ} {j : Fin n} (hj : 0 < j.val) :
    fullBitEntry j = .bMinus ⟨j, hj⟩ := by
  simp [fullBitEntry, hj]

theorem fullBitEntry_of_zero {n : ℕ} {j : Fin n} (hj : j.val = 0) :
    fullBitEntry j = .b j := by
  simp [fullBitEntry, hj]

theorem fullAction_w_last_subsingleton {n : ℕ} {i : Fin (n + 1)} (hi : ¬i.val < n) :
    Subsingleton (FullAction n (.w i)) := by
  dsimp only [FullAction]; rw [ite_eq_right hi]; infer_instance

theorem fullAction_c_last_subsingleton {n : ℕ} {i : Fin (n + 1)} (hi : ¬i.val < n) :
    Subsingleton (FullAction n (.c i)) := by
  dsimp only [FullAction]; rw [ite_eq_right hi]; infer_instance

theorem fullAction_d_last_subsingleton {n : ℕ} {i : Fin (n + 1)} (hi : ¬i.val < n) :
    Subsingleton (FullAction n (.d i)) := by
  dsimp only [FullAction]; rw [ite_eq_right hi]; infer_instance

/-- Action constructor for `w i` (`i = Fin.last n`). -/
@[expose] def mkFullWActLast {n : ℕ} (i : Fin (n + 1)) (hi : ¬i.val < n) :
    FullAction n (.w i) :=
  cast (by simp [FullAction, hi]) ()

/-- Action constructor for `c i` (`i = Fin.last n`). -/
@[expose] def mkFullCActLast {n : ℕ} (i : Fin (n + 1)) (hi : ¬i.val < n) :
    FullAction n (.c i) :=
  cast (by simp [FullAction, hi]) ()

/-- Action constructor for `d i` (`i = Fin.last n`). -/
@[expose] def mkFullDActLast {n : ℕ} (i : Fin (n + 1)) (hi : ¬i.val < n) :
    FullAction n (.d i) :=
  cast (by simp [FullAction, hi]) ()

/-- Full Greedy PI construction MDP (`greedy.tex:203-235`, `fig:b_i`). -/
@[expose] def fullMDP {n : ℕ} (P : FullParams n) (hP : FullGoodParams P) :
    AbsorbingMDP (FullState n) (FullAction n) ℝ where
  sinks := {.sink}
  prob s a s' :=
    match s with
    | .sink => 0
    | .w i =>
      if h : i.val < n then
        let act : Option { j : Fin n // i.val ≤ j.val } := cast (by simp [FullAction, h]) a
        match act with
        | none => if s' = .sink then 1 else 0
        | some j => if s' = fullBitEntry j.1 then 1 else 0
      else if s' = .sink then 1 else 0
    | .b i =>
      if h : 0 < i.val then
        let act : Option (Fin (fullGadgetCount i.val + 1)) := cast (by simp [FullAction, h]) a
        match act with
        | none =>
          (if s' = .bPlus ⟨i, h⟩ then P.α i else 0) +
            (if s' = .b i then 1 - P.α i else 0)
        | some j =>
          if j.val = 0 then
            if s' = .w 0 then 1 else 0
          else
            (if s' = .b ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ then P.p i j else 0) +
              (if s' = .b i then 1 - P.p i j else 0)
      else
        let act : Bool := cast (by simp [FullAction, h]) a
        match act with
        | false => if s' = .w ⟨1, by omega⟩ then 1 else 0
        | true => if s' = .d ⟨1, by omega⟩ then 1 else 0
    | .bMinus i => if s' = .b i.1 then 1 else 0
    | .bPlus i => if s' = .d i.1.succ then 1 else 0
    | .c i =>
      if h : i.val < n then
        let act : Bool := cast (by simp [FullAction, h]) a
        match act with
        | false => if s' = .w ⟨i.val + 1, by omega⟩ then 1 else 0
        | true => if s' = fullBitEntry ⟨i.val, h⟩ then 1 else 0
      else if s' = .sink then 1 else 0
    | .d i =>
      if h : i.val < n then
        let act : Bool := cast (by simp [FullAction, h]) a
        match act with
        | false => if s' = .w ⟨i.val + 1, by omega⟩ then 1 else 0
        | true => if s' = .c i then 1 else 0
      else if s' = .c i then 1 else 0
  reward s a :=
    match s with
    | .sink => 0
    | .w _ => 0
    | .b i =>
      if h : 0 < i.val then
        let act : Option (Fin (fullGadgetCount i.val + 1)) := cast (by simp [FullAction, h]) a
        match act with
        | none => 0
        | some j => if j.val = 0 then 0 else P.p i j * P.δ i j
      else
        let act : Bool := cast (by simp [FullAction, h]) a
        if act then P.r i else 0
    | .bMinus i => -P.c i.1
    | .bPlus i => P.r i.1
    | .c i =>
      if h : i.val < n then
        let act : Bool := cast (by simp [FullAction, h]) a
        if act then -P.εc ⟨i.val, h⟩ else 0
      else -P.εcTop
    | .d i =>
      if h : i.val < n then
        let act : Bool := cast (by simp [FullAction, h]) a
        if act then -P.εd ⟨i.val, h⟩ else 0
      else -P.εdTop
  prob_nonneg s a s' := by
    cases s with
    | sink => exact le_rfl
    | bMinus _ | bPlus _ => dsimp only; split_ifs <;> norm_num
    | w i =>
      dsimp only
      by_cases h : i.val < n
      · simp only [h, ↓reduceDIte]
        generalize (cast (by simp [FullAction, h]) a : Option { j : Fin n // i.val ≤ j.val }) = act
        cases act <;> dsimp only <;> split_ifs <;> norm_num
      · simp only [h, ↓reduceDIte]; split_ifs <;> norm_num
    | c i | d i =>
      dsimp only
      by_cases h : i.val < n
      · simp only [h, ↓reduceDIte]
        generalize (cast (by simp [FullAction, h]) a : Bool) = act
        cases act <;> dsimp only <;> split_ifs <;> norm_num
      · simp only [h, ↓reduceDIte]; split_ifs <;> norm_num
    | b i =>
      dsimp only
      by_cases h : 0 < i.val
      · simp only [h, ↓reduceDIte]
        generalize (cast (by simp [FullAction, h]) a :
          Option (Fin (fullGadgetCount i.val + 1))) = act
        cases act with
        | none =>
          dsimp only
          apply add_nonneg <;> split_ifs
          · exact (hP.hα_pos i).le
          · exact le_rfl
          · linarith [hP.hα_lt i]
          · exact le_rfl
        | some j =>
          dsimp only
          by_cases hj0 : j.val = 0
          · simp only [hj0, ↓reduceIte]; split_ifs <;> norm_num
          · simp only [hj0, ↓reduceIte]
            have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
            apply add_nonneg <;> split_ifs
            · exact (hP.hp_pos i j hjpos).le
            · exact le_rfl
            · linarith [hP.hp_lt i j hjpos]
            · exact le_rfl
      · simp only [h, ↓reduceDIte]
        generalize (cast (by simp [FullAction, h]) a : Bool) = act
        cases act <;> dsimp only <;> split_ifs <;> norm_num
  prob_sum s hs a := by
    cases s with
    | sink => exact absurd (by simp) hs
    | bMinus _ | bPlus _ => simp
    | w i =>
      dsimp only
      by_cases h : i.val < n
      · simp only [h, ↓reduceDIte]
        generalize (cast (by simp [FullAction, h]) a : Option { j : Fin n // i.val ≤ j.val }) = act
        cases act <;> simp
      · simp [h]
    | c i | d i =>
      dsimp only
      by_cases h : i.val < n
      · simp only [h, ↓reduceDIte]
        generalize (cast (by simp [FullAction, h]) a : Bool) = act
        cases act <;> simp
      · simp [h]
    | b i =>
      dsimp only
      by_cases h : 0 < i.val
      · simp only [h, ↓reduceDIte]
        generalize (cast (by simp [FullAction, h]) a :
          Option (Fin (fullGadgetCount i.val + 1))) = act
        cases act with
        | none => dsimp only; rw [Finset.sum_add_distrib]; simp
        | some j =>
          dsimp only; by_cases hj0 : j.val = 0
          · simp [hj0]
          · simp only [hj0, ↓reduceIte]; rw [Finset.sum_add_distrib]; simp
      · simp only [h, ↓reduceDIte]
        generalize (cast (by simp [FullAction, h]) a : Bool) = act
        cases act <;> simp
  prob_sink s hs _ _ := by
    have : s = .sink := by simpa using hs
    subst this; rfl
  reward_sink s hs _ := by
    have : s = .sink := by simpa using hs
    subst this; rfl

/-! ### Clean action accessors & Bellman / appeal equations for `fullMDP` -/

/-- Policy accessor for `w i` (`i < n`). -/
@[expose] def fullWAct {n : ℕ} (π : AbsorbingMDP.Policy (FullState n) (FullAction n))
    (i : Fin n) : Option { j : Fin n // i.val ≤ j.val } :=
  cast (by simp [FullAction, i.isLt]) (π (.w i.castSucc))

/-- Policy accessor for `b i` (`0 < i.val`). -/
@[expose] def fullBAct {n : ℕ} (π : AbsorbingMDP.Policy (FullState n) (FullAction n))
    (i : Fin n) (hi : 0 < i.val) : Option (Fin (fullGadgetCount i.val + 1)) :=
  cast (by simp [FullAction, hi]) (π (.b i))

/-- Policy accessor for `b 0`. -/
@[expose] def fullB0Act {n : ℕ} (hn : 0 < n)
    (π : AbsorbingMDP.Policy (FullState n) (FullAction n)) : Bool :=
  cast (by simp [FullAction]) (π (.b ⟨0, hn⟩))

/-- Policy accessor for `c i` (`i < n`). -/
@[expose] def fullCAct {n : ℕ} (π : AbsorbingMDP.Policy (FullState n) (FullAction n))
    (i : Fin n) : Bool :=
  cast (by simp [FullAction, i.isLt]) (π (.c i.castSucc))

/-- Policy accessor for `d i` (`i < n`). -/
@[expose] def fullDAct {n : ℕ} (π : AbsorbingMDP.Policy (FullState n) (FullAction n))
    (i : Fin n) : Bool :=
  cast (by simp [FullAction, i.isLt]) (π (.d i.castSucc))

/-- Action constructor for `w i` (`i < n`). -/
@[expose] def mkFullWAct {n : ℕ} (i : Fin n)
    (act : Option { j : Fin n // i.val ≤ j.val }) : FullAction n (.w i.castSucc) :=
  cast (by simp [FullAction, i.isLt]) act

/-- Action constructor for `b i` (`0 < i.val`). -/
@[expose] def mkFullBAct {n : ℕ} (i : Fin n) (hi : 0 < i.val)
    (act : Option (Fin (fullGadgetCount i.val + 1))) : FullAction n (.b i) :=
  cast (by simp [FullAction, hi]) act

/-- Action constructor for `b 0`. -/
@[expose] def mkFullB0Act {n : ℕ} (hn : 0 < n) (act : Bool) : FullAction n (.b ⟨0, hn⟩) :=
  cast (by simp [FullAction]) act

/-- Action constructor for `c i` (`i < n`). -/
@[expose] def mkFullCAct {n : ℕ} (i : Fin n) (act : Bool) : FullAction n (.c i.castSucc) :=
  cast (by simp [FullAction, i.isLt]) act

/-- Action constructor for `d i` (`i < n`). -/
@[expose] def mkFullDAct {n : ℕ} (i : Fin n) (act : Bool) : FullAction n (.d i.castSucc) :=
  cast (by simp [FullAction, i.isLt]) act

@[simp] theorem fullWAct_mk {n : ℕ}
    (π : AbsorbingMDP.Policy (FullState n) (FullAction n)) (i : Fin n) :
    mkFullWAct i (fullWAct π i) = π (.w i.castSucc) := by
  simp [mkFullWAct, fullWAct]

@[simp] theorem fullBAct_mk {n : ℕ}
    (π : AbsorbingMDP.Policy (FullState n) (FullAction n)) (i : Fin n) (hi : 0 < i.val) :
    mkFullBAct i hi (fullBAct π i hi) = π (.b i) := by
  simp [mkFullBAct, fullBAct]

@[simp] theorem fullB0Act_mk {n : ℕ} (hn : 0 < n)
    (π : AbsorbingMDP.Policy (FullState n) (FullAction n)) :
    mkFullB0Act hn (fullB0Act hn π) = π (.b ⟨0, hn⟩) := by
  simp [mkFullB0Act, fullB0Act]

@[simp] theorem fullCAct_mk {n : ℕ}
    (π : AbsorbingMDP.Policy (FullState n) (FullAction n)) (i : Fin n) :
    mkFullCAct i (fullCAct π i) = π (.c i.castSucc) := by
  simp [mkFullCAct, fullCAct]

@[simp] theorem fullDAct_mk {n : ℕ}
    (π : AbsorbingMDP.Policy (FullState n) (FullAction n)) (i : Fin n) :
    mkFullDAct i (fullDAct π i) = π (.d i.castSucc) := by
  simp [mkFullDAct, fullDAct]

@[simp] theorem fullMDP_sinks {n : ℕ} (P : FullParams n) (hP : FullGoodParams P) :
    (fullMDP P hP).sinks = {.sink} := rfl

theorem cast_mkFullWAct {n : ℕ} (i : Fin n)
    (x : Option { j : Fin n // i.val ≤ j.val })
    (heq : FullAction n (.w i.castSucc) = Option { j : Fin n // i.val ≤ j.val }) :
    cast heq (mkFullWAct i x) = x := by
  simp [mkFullWAct]

theorem cast_mkFullBAct {n : ℕ} (i : Fin n) (hi : 0 < i.val)
    (x : Option (Fin (fullGadgetCount i.val + 1)))
    (heq : FullAction n (.b i) = Option (Fin (fullGadgetCount i.val + 1))) :
    cast heq (mkFullBAct i hi x) = x := by
  simp [mkFullBAct]

theorem cast_mkFullB0Act {n : ℕ} (hn : 0 < n) (x : Bool)
    (heq : FullAction n (.b ⟨0, hn⟩) = Bool) :
    cast heq (mkFullB0Act hn x) = x := by
  simp [mkFullB0Act]

theorem cast_mkFullCAct {n : ℕ} (i : Fin n) (x : Bool)
    (heq : FullAction n (.c i.castSucc) = Bool) :
    cast heq (mkFullCAct i x) = x := by
  simp [mkFullCAct]

theorem cast_mkFullDAct {n : ℕ} (i : Fin n) (x : Bool)
    (heq : FullAction n (.d i.castSucc) = Bool) :
    cast heq (mkFullDAct i x) = x := by
  simp [mkFullDAct]

theorem mkFullWAct_injective {n : ℕ} (i : Fin n) : Function.Injective (mkFullWAct i) :=
  fun x y h ↦ by
    have heq : FullAction n (.w i.castSucc) = Option { j : Fin n // i.val ≤ j.val } := by
      simp [FullAction, i.isLt]
    rw [← cast_mkFullWAct i x heq, ← cast_mkFullWAct i y heq, h]

theorem mkFullBAct_injective {n : ℕ} (i : Fin n) (hi : 0 < i.val) :
    Function.Injective (mkFullBAct i hi) := fun x y h ↦ by
  have heq : FullAction n (.b i) = Option (Fin (fullGadgetCount i.val + 1)) := by
    simp [FullAction, hi]
  rw [← cast_mkFullBAct i hi x heq, ← cast_mkFullBAct i hi y heq, h]

theorem mkFullB0Act_injective {n : ℕ} (hn : 0 < n) : Function.Injective (mkFullB0Act hn) :=
  fun x y h ↦ by
    have heq : FullAction n (.b ⟨0, hn⟩) = Bool := by simp [FullAction]
    rw [← cast_mkFullB0Act hn x heq, ← cast_mkFullB0Act hn y heq, h]

theorem mkFullCAct_injective {n : ℕ} (i : Fin n) : Function.Injective (mkFullCAct i) :=
  fun x y h ↦ by
    have heq : FullAction n (.c i.castSucc) = Bool := by simp [FullAction, i.isLt]
    rw [← cast_mkFullCAct i x heq, ← cast_mkFullCAct i y heq, h]

theorem mkFullDAct_injective {n : ℕ} (i : Fin n) : Function.Injective (mkFullDAct i) :=
  fun x y h ↦ by
    have heq : FullAction n (.d i.castSucc) = Bool := by simp [FullAction, i.isLt]
    rw [← cast_mkFullDAct i x heq, ← cast_mkFullDAct i y heq, h]

theorem exists_eq_mkFullWAct {n : ℕ} (i : Fin n) (a : FullAction n (.w i.castSucc)) :
    ∃ x, a = mkFullWAct i x :=
  ⟨cast (by simp [FullAction, i.isLt]) a, by simp [mkFullWAct]⟩

theorem exists_eq_mkFullBAct {n : ℕ} (i : Fin n) (hi : 0 < i.val) (a : FullAction n (.b i)) :
    ∃ x, a = mkFullBAct i hi x :=
  ⟨cast (by simp [FullAction, hi]) a, by simp [mkFullBAct]⟩

theorem exists_eq_mkFullB0Act {n : ℕ} (hn : 0 < n) (a : FullAction n (.b ⟨0, hn⟩)) :
    ∃ x, a = mkFullB0Act hn x :=
  ⟨cast (by simp [FullAction]) a, by simp [mkFullB0Act]⟩

theorem exists_eq_mkFullCAct {n : ℕ} (i : Fin n) (a : FullAction n (.c i.castSucc)) :
    ∃ x, a = mkFullCAct i x :=
  ⟨cast (by simp [FullAction, i.isLt]) a, by simp [mkFullCAct]⟩

theorem exists_eq_mkFullDAct {n : ℕ} (i : Fin n) (a : FullAction n (.d i.castSucc)) :
    ∃ x, a = mkFullDAct i x :=
  ⟨cast (by simp [FullAction, i.isLt]) a, by simp [mkFullDAct]⟩

theorem fullWAct_eq_of_mk {n : ℕ} {π : AbsorbingMDP.Policy (FullState n) (FullAction n)}
    {i : Fin n} {x : Option { j : Fin n // i.val ≤ j.val }}
    (h : π (.w i.castSucc) = mkFullWAct i x) : fullWAct π i = x :=
  mkFullWAct_injective i (by rw [fullWAct_mk, h])

theorem fullBAct_eq_of_mk {n : ℕ} {π : AbsorbingMDP.Policy (FullState n) (FullAction n)}
    {i : Fin n} {hi : 0 < i.val} {x : Option (Fin (fullGadgetCount i.val + 1))}
    (h : π (.b i) = mkFullBAct i hi x) : fullBAct π i hi = x :=
  mkFullBAct_injective i hi (by rw [fullBAct_mk, h])

theorem fullB0Act_eq_of_mk {n : ℕ} {π : AbsorbingMDP.Policy (FullState n) (FullAction n)}
    {hn : 0 < n} {x : Bool} (h : π (.b ⟨0, hn⟩) = mkFullB0Act hn x) : fullB0Act hn π = x :=
  mkFullB0Act_injective hn (by rw [fullB0Act_mk, h])

theorem fullCAct_eq_of_mk {n : ℕ} {π : AbsorbingMDP.Policy (FullState n) (FullAction n)}
    {i : Fin n} {x : Bool} (h : π (.c i.castSucc) = mkFullCAct i x) : fullCAct π i = x :=
  mkFullCAct_injective i (by rw [fullCAct_mk, h])

theorem fullDAct_eq_of_mk {n : ℕ} {π : AbsorbingMDP.Policy (FullState n) (FullAction n)}
    {i : Fin n} {x : Bool} (h : π (.d i.castSucc) = mkFullDAct i x) : fullDAct π i = x :=
  mkFullDAct_injective i (by rw [fullDAct_mk, h])

theorem fullWAct_congr {n : ℕ} {π₁ π₂ : AbsorbingMDP.Policy (FullState n) (FullAction n)}
    (i : Fin n) (h : π₁ (.w i.castSucc) = π₂ (.w i.castSucc)) : fullWAct π₁ i = fullWAct π₂ i :=
  mkFullWAct_injective i (by rw [fullWAct_mk, fullWAct_mk, h])

theorem fullBAct_congr {n : ℕ} {π₁ π₂ : AbsorbingMDP.Policy (FullState n) (FullAction n)}
    (i : Fin n) (hi : 0 < i.val) (h : π₁ (.b i) = π₂ (.b i)) :
    fullBAct π₁ i hi = fullBAct π₂ i hi :=
  mkFullBAct_injective i hi (by rw [fullBAct_mk, fullBAct_mk, h])

theorem fullB0Act_congr {n : ℕ} {π₁ π₂ : AbsorbingMDP.Policy (FullState n) (FullAction n)}
    (hn : 0 < n) (h : π₁ (.b ⟨0, hn⟩) = π₂ (.b ⟨0, hn⟩)) : fullB0Act hn π₁ = fullB0Act hn π₂ :=
  mkFullB0Act_injective hn (by rw [fullB0Act_mk, fullB0Act_mk, h])

theorem fullCAct_congr {n : ℕ} {π₁ π₂ : AbsorbingMDP.Policy (FullState n) (FullAction n)}
    (i : Fin n) (h : π₁ (.c i.castSucc) = π₂ (.c i.castSucc)) : fullCAct π₁ i = fullCAct π₂ i :=
  mkFullCAct_injective i (by rw [fullCAct_mk, fullCAct_mk, h])

theorem fullDAct_congr {n : ℕ} {π₁ π₂ : AbsorbingMDP.Policy (FullState n) (FullAction n)}
    (i : Fin n) (h : π₁ (.d i.castSucc) = π₂ (.d i.castSucc)) : fullDAct π₁ i = fullDAct π₂ i :=
  mkFullDAct_injective i (by rw [fullDAct_mk, fullDAct_mk, h])

/-- Exact Bellman-step formulas for every state and action of `fullMDP` and any vector `v`. -/
theorem fullMDP_bellman_step {n : ℕ} {P : FullParams n} (hP : FullGoodParams P)
    (v : FullState n → ℝ) :
    let M := fullMDP P hP
    (M.reward .sink () + ∑ s', M.prob .sink () s' * v s' = 0) ∧
    (∀ (i : Fin n) (j : { j : Fin n // i.val ≤ j.val }),
      M.reward (.w i.castSucc) (mkFullWAct i (some j)) +
        ∑ s', M.prob (.w i.castSucc) (mkFullWAct i (some j)) s' * v s' = v (fullBitEntry j.1)) ∧
    (∀ (i : Fin n),
      M.reward (.w i.castSucc) (mkFullWAct i none) +
        ∑ s', M.prob (.w i.castSucc) (mkFullWAct i none) s' * v s' = v .sink) ∧
    (∀ {i : Fin (n + 1)} (_ : ¬i.val < n) (a : FullAction n (.w i)),
      M.reward (.w i) a + ∑ s', M.prob (.w i) a s' * v s' = v .sink) ∧
    (∀ (i : { i : Fin n // 0 < i.val }),
      M.reward (.bMinus i) () + ∑ s', M.prob (.bMinus i) () s' * v s' = -P.c i.1 + v (.b i.1)) ∧
    (∀ (i : { i : Fin n // 0 < i.val }),
      M.reward (.bPlus i) () + ∑ s', M.prob (.bPlus i) () s' * v s' =
        P.r i.1 + v (.d i.1.succ)) ∧
    (∀ (i : Fin n) (hi : 0 < i.val),
      M.reward (.b i) (mkFullBAct i hi none) +
        ∑ s', M.prob (.b i) (mkFullBAct i hi none) s' * v s' =
        P.α i * v (.bPlus ⟨i, hi⟩) + (1 - P.α i) * v (.b i)) ∧
    (∀ (i : Fin n) (hi : 0 < i.val),
      M.reward (.b i) (mkFullBAct i hi (some 0)) +
        ∑ s', M.prob (.b i) (mkFullBAct i hi (some 0)) s' * v s' = v (.w 0)) ∧
    (∀ (i : Fin n) (hi : 0 < i.val) (j : Fin (fullGadgetCount i.val + 1)), 0 < j.val →
      M.reward (.b i) (mkFullBAct i hi (some j)) +
        ∑ s', M.prob (.b i) (mkFullBAct i hi (some j)) s' * v s' =
        P.p i j * (P.δ i j + v (.b ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩)) +
          (1 - P.p i j) * v (.b i)) ∧
    (∀ (hn : 0 < n),
      M.reward (.b ⟨0, hn⟩) (mkFullB0Act hn false) +
        ∑ s', M.prob (.b ⟨0, hn⟩) (mkFullB0Act hn false) s' * v s' = v (.w ⟨1, by omega⟩)) ∧
    (∀ (hn : 0 < n),
      M.reward (.b ⟨0, hn⟩) (mkFullB0Act hn true) +
        ∑ s', M.prob (.b ⟨0, hn⟩) (mkFullB0Act hn true) s' * v s' =
        P.r ⟨0, hn⟩ + v (.d ⟨1, by omega⟩)) ∧
    (∀ (i : Fin n),
      M.reward (.c i.castSucc) (mkFullCAct i false) +
        ∑ s', M.prob (.c i.castSucc) (mkFullCAct i false) s' * v s' = v (.w i.succ)) ∧
    (∀ (i : Fin n),
      M.reward (.c i.castSucc) (mkFullCAct i true) +
        ∑ s', M.prob (.c i.castSucc) (mkFullCAct i true) s' * v s' =
        -P.εc i + v (fullBitEntry i)) ∧
    (∀ {i : Fin (n + 1)} (_ : ¬i.val < n) (a : FullAction n (.c i)),
      M.reward (.c i) a + ∑ s', M.prob (.c i) a s' * v s' = -P.εcTop + v .sink) ∧
    (∀ (i : Fin n),
      M.reward (.d i.castSucc) (mkFullDAct i false) +
        ∑ s', M.prob (.d i.castSucc) (mkFullDAct i false) s' * v s' = v (.w i.succ)) ∧
    (∀ (i : Fin n),
      M.reward (.d i.castSucc) (mkFullDAct i true) +
        ∑ s', M.prob (.d i.castSucc) (mkFullDAct i true) s' * v s' =
        -P.εd i + v (.c i.castSucc)) ∧
    (∀ {i : Fin (n + 1)} (_ : ¬i.val < n) (a : FullAction n (.d i)),
      M.reward (.d i) a + ∑ s', M.prob (.d i) a s' * v s' = -P.εdTop + v (.c i)) := by
  refine ⟨by simp [fullMDP], fun i j ↦ by simp [fullMDP, mkFullWAct, i.isLt],
    fun i ↦ by simp [fullMDP, mkFullWAct, i.isLt], fun hi _ ↦ by simp [fullMDP, hi],
    fun i ↦ by simp [fullMDP], fun i ↦ by simp [fullMDP], fun i hi ↦ ?_,
    fun i hi ↦ by simp [fullMDP, mkFullBAct, hi], fun i hi j hj ↦ ?_,
    fun hn ↦ by simp [fullMDP, mkFullB0Act], fun hn ↦ by simp [fullMDP, mkFullB0Act],
    fun i ↦ by simp [fullMDP, mkFullCAct, i.isLt, Fin.succ],
    fun i ↦ by simp [fullMDP, mkFullCAct, i.isLt], fun hi _ ↦ by simp [fullMDP, hi],
    fun i ↦ by simp [fullMDP, mkFullDAct, i.isLt, Fin.succ],
    fun i ↦ by simp [fullMDP, mkFullDAct, i.isLt], fun hi _ ↦ by simp [fullMDP, hi]⟩
  · simp only [fullMDP, mkFullBAct, hi, ↓reduceDIte, cast_cast, cast_eq, zero_add, add_mul,
      Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · have hj0 : j.val ≠ 0 := by omega
    simp only [fullMDP, mkFullBAct, hi, ↓reduceDIte, cast_cast, cast_eq, hj0, ↓reduceIte, add_mul,
      Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
    ring

/-- Exact appeal formulas for every state and action of `fullMDP`. -/
theorem fullMDP_appeal {n : ℕ} {P : FullParams n} (hP : FullGoodParams P)
    (π : AbsorbingMDP.Policy (FullState n) (FullAction n)) :
    let M := fullMDP P hP
    (∀ (i : Fin n) (j : { j : Fin n // i.val ≤ j.val }),
      M.appeal π (.w i.castSucc) (mkFullWAct i (some j)) = M.val π (fullBitEntry j.1)) ∧
    (∀ (i : Fin n),
      M.appeal π (.w i.castSucc) (mkFullWAct i none) = M.val π .sink) ∧
    (∀ a : FullAction n (.w (Fin.last n)), M.appeal π (.w (Fin.last n)) a = M.val π .sink) ∧
    (∀ (i : { i : Fin n // 0 < i.val }),
      M.appeal π (.bMinus i) () = -P.c i.1 + M.val π (.b i.1)) ∧
    (∀ (i : { i : Fin n // 0 < i.val }),
      M.appeal π (.bPlus i) () = P.r i.1 + M.val π (.d i.1.succ)) ∧
    (∀ (i : Fin n) (hi : 0 < i.val),
      M.appeal π (.b i) (mkFullBAct i hi none) =
        P.α i * M.val π (.bPlus ⟨i, hi⟩) + (1 - P.α i) * M.val π (.b i)) ∧
    (∀ (i : Fin n) (hi : 0 < i.val),
      M.appeal π (.b i) (mkFullBAct i hi (some 0)) = M.val π (.w 0)) ∧
    (∀ (i : Fin n) (hi : 0 < i.val) (j : Fin (fullGadgetCount i.val + 1)), 0 < j.val →
      M.appeal π (.b i) (mkFullBAct i hi (some j)) =
        P.p i j * (P.δ i j + M.val π (.b ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩)) +
          (1 - P.p i j) * M.val π (.b i)) ∧
    (∀ (hn : 0 < n),
      M.appeal π (.b ⟨0, hn⟩) (mkFullB0Act hn false) = M.val π (.w ⟨1, by omega⟩)) ∧
    (∀ (hn : 0 < n),
      M.appeal π (.b ⟨0, hn⟩) (mkFullB0Act hn true) = P.r ⟨0, hn⟩ + M.val π (.d ⟨1, by omega⟩)) ∧
    (∀ (i : Fin n),
      M.appeal π (.c i.castSucc) (mkFullCAct i false) = M.val π (.w i.succ)) ∧
    (∀ (i : Fin n),
      M.appeal π (.c i.castSucc) (mkFullCAct i true) = -P.εc i + M.val π (fullBitEntry i)) ∧
    (∀ a : FullAction n (.c (Fin.last n)),
      M.appeal π (.c (Fin.last n)) a = -P.εcTop + M.val π .sink) ∧
    (∀ (i : Fin n),
      M.appeal π (.d i.castSucc) (mkFullDAct i false) = M.val π (.w i.succ)) ∧
    (∀ (i : Fin n),
      M.appeal π (.d i.castSucc) (mkFullDAct i true) = -P.εd i + M.val π (.c i.castSucc)) ∧
    (∀ a : FullAction n (.d (Fin.last n)),
      M.appeal π (.d (Fin.last n)) a = -P.εdTop + M.val π (.c (Fin.last n))) := by
  have hb := fullMDP_bellman_step hP ((fullMDP P hP).val π)
  exact ⟨fun i j ↦ by rw [AbsorbingMDP.appeal_eq]; exact hb.2.1 i j,
    fun i ↦ by rw [AbsorbingMDP.appeal_eq]; exact hb.2.2.1 i,
    fun a ↦ by rw [AbsorbingMDP.appeal_eq]; exact hb.2.2.2.1 (by simp) a,
    fun i ↦ by rw [AbsorbingMDP.appeal_eq]; exact hb.2.2.2.2.1 i,
    fun i ↦ by rw [AbsorbingMDP.appeal_eq]; exact hb.2.2.2.2.2.1 i,
    fun i hi ↦ by rw [AbsorbingMDP.appeal_eq]; exact hb.2.2.2.2.2.2.1 i hi,
    fun i hi ↦ by rw [AbsorbingMDP.appeal_eq]; exact hb.2.2.2.2.2.2.2.1 i hi,
    fun i hi j hj ↦ by rw [AbsorbingMDP.appeal_eq]; exact hb.2.2.2.2.2.2.2.2.1 i hi j hj,
    fun hn ↦ by rw [AbsorbingMDP.appeal_eq]; exact hb.2.2.2.2.2.2.2.2.2.1 hn,
    fun hn ↦ by rw [AbsorbingMDP.appeal_eq]; exact hb.2.2.2.2.2.2.2.2.2.2.1 hn,
    fun i ↦ by rw [AbsorbingMDP.appeal_eq]; exact hb.2.2.2.2.2.2.2.2.2.2.2.1 i,
    fun i ↦ by rw [AbsorbingMDP.appeal_eq]; exact hb.2.2.2.2.2.2.2.2.2.2.2.2.1 i,
    fun a ↦ by rw [AbsorbingMDP.appeal_eq]; exact hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by simp) a,
    fun i ↦ by rw [AbsorbingMDP.appeal_eq]; exact hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i,
    fun i ↦ by rw [AbsorbingMDP.appeal_eq]; exact hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i,
    fun a ↦ by rw [AbsorbingMDP.appeal_eq]; exact hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by simp) a⟩

/-! ### Weak and Strong Invariants (`greedy.tex:238-266`) -/

/-- **Weak Invariant (`greedy.tex:266`)** for a bit set `B : Fin n → Bool`:
* For `i ∈ B`: `c_i = d_i = 1`, `b_i = 1`, and `w_i` points to `b_i`.
* For `i ∉ B`: `c_i = d_i = 0`, `b_i` selects some gadget action `a^i_j` (if `i > 0`) or `0` (if
  `i = 0`), and `w_i` points to `b_ℓ` for the smallest `ℓ ∈ B` with `ℓ ≥ i` (or `sink` if none). -/
@[expose] def FullWeakInvariant {n : ℕ} (B : Fin n → Bool)
    (π : AbsorbingMDP.Policy (FullState n) (FullAction n)) : Prop :=
  (∀ i : Fin n,
    fullCAct π i = B i ∧ fullDAct π i = B i) ∧
  (∀ (i : Fin n),
    match fullWAct π i with
    | none => ∀ j : Fin n, i ≤ j → B j = false
    | some ℓ => B ℓ.1 = true ∧ ∀ j : Fin n, i ≤ j → j < ℓ.1 → B j = false) ∧
  (∀ (hn : 0 < n), fullB0Act hn π = B ⟨0, hn⟩) ∧
  (∀ (i : Fin n) (hi : 0 < i.val),
    if B i = true then fullBAct π i hi = none
    else ∃ j : Fin (fullGadgetCount i.val + 1), fullBAct π i hi = some j)

/-- **Strong Invariant (`greedy.tex:238-239`)**: weak invariant plus synchronized gadget actions
(`a^i_0` when `0 ∉ B`, and `a^i_3` when `0 ∈ B`; note both satisfy `a^i_0 ∨ a^i_3`). -/
@[expose] def FullStrongInvariant {n : ℕ} (B : Fin n → Bool)
    (π : AbsorbingMDP.Policy (FullState n) (FullAction n)) : Prop :=
  FullWeakInvariant B π ∧
  (∀ (i : Fin n) (hi : 0 < i.val), B i = false →
    fullBAct π i hi = some ⟨if B ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ then 3 else 0,
      by dsimp [fullGadgetCount]; split_ifs <;> omega⟩)

/-- Clean sufficient condition for properness on `fullMDP`: if there is a bit set `B'` (the
"right-column" bits that go up to `d_{i+1}`) such that all `w_j` point only to `sink` or `b_ℓ`
with `ℓ ∈ B'`, all `c_i = true` have `i ∈ B'`, and all `b_i` with `i ∈ B'` take action `1`,
then `π` is proper. -/
theorem fullMDP_isProper_of_dag {n : ℕ} {P : FullParams n} (hP : FullGoodParams P)
    (π : AbsorbingMDP.Policy (FullState n) (FullAction n))
    (B' : Fin n → Bool)
    (hw : ∀ i : Fin n, ∀ ℓ, fullWAct π i = some ℓ → B' ℓ.1 = true)
    (hc : ∀ i : Fin n, fullCAct π i = true → B' i = true)
    (hb0 : ∀ hn : 0 < n, B' ⟨0, hn⟩ = true → fullB0Act hn π = true)
    (hb : ∀ (i : Fin n) (hi : 0 < i.val), B' i = true → fullBAct π i hi = none) :
    (fullMDP P hP).IsProper π := by
  let rk' : FullState n → ℕ
    | .sink => 0
    | .c i => if i.val < n then 10 * (n - i.val) + 2 else 1
    | .d i => if i.val < n then 10 * (n - i.val) + 3 else 2
    | .w i => if i.val < n then 10 * (n - i.val) + 9 else 1
    | .bPlus i => 10 * (n - i.1.val) - 5
    | .b i => if B' i then 10 * (n - i.val) else if i.val = 0 then 10 * n + 10 else 10 * n + 15
    | .bMinus i => if B' i.1 then 10 * (n - i.1.val) + 1 else 10 * n + 16
  refine (fullMDP P hP).isProper_of_rank π rk' fun s hs ↦ ?_
  cases s with
  | sink => exact absurd (by simp [fullMDP]) hs
  | w i =>
    by_cases hi : i.val < n
    · let ii : Fin n := ⟨i.val, hi⟩
      have hieq : i = ii.castSucc := Fin.ext rfl
      rw [hieq]
      cases hact : fullWAct π ii with
      | none =>
        refine ⟨.sink, ?_, .inl (by simp [fullMDP])⟩
        rw [← fullWAct_mk π ii, hact]; simp [fullMDP, mkFullWAct]
      | some ℓ =>
        refine ⟨fullBitEntry ℓ.1, ?_, .inr ?_⟩
        · rw [← fullWAct_mk π ii, hact]; simp [fullMDP, mkFullWAct]
        · have hBℓ := hw ii ℓ hact
          have _hle : ii.val ≤ ℓ.1.val := ℓ.2
          have _hltℓ : ℓ.1.val < n := ℓ.1.isLt
          unfold fullBitEntry; split_ifs with hℓ0
          · dsimp only [rk']; simp only [hBℓ, ↓reduceIte, Fin.val_castSucc, ii.isLt]; omega
          · dsimp only [rk']; simp only [hBℓ, ↓reduceIte, Fin.val_castSucc, ii.isLt]; omega
    · refine ⟨.sink, ?_, .inl (by simp [fullMDP])⟩
      simp [fullMDP, hi]
  | c i =>
    by_cases hi : i.val < n
    · let ii : Fin n := ⟨i.val, hi⟩
      have hieq : i = ii.castSucc := Fin.ext rfl
      rw [hieq]
      cases hact : fullCAct π ii with
      | false =>
        refine ⟨.w ii.succ, ?_, .inr ?_⟩
        · rw [← fullCAct_mk π ii, hact]; simp [fullMDP, mkFullCAct, Fin.succ]
        · dsimp only [rk']; simp only [ii.isLt, ↓reduceIte, Fin.val_succ, Fin.val_castSucc]
          split_ifs <;> omega
      | true =>
        refine ⟨fullBitEntry ii, ?_, .inr ?_⟩
        · rw [← fullCAct_mk π ii, hact]; simp [fullMDP, mkFullCAct]
        · have hBi := hc ii hact
          unfold fullBitEntry; split_ifs with hi0
          · dsimp only [rk']; simp only [hBi, ↓reduceIte, Fin.val_castSucc, ii.isLt]; omega
          · dsimp only [rk']; simp only [hBi, ↓reduceIte, Fin.val_castSucc, ii.isLt]; omega
    · refine ⟨.sink, ?_, .inl (by simp [fullMDP])⟩
      simp [fullMDP, hi]
  | d i =>
    by_cases hi : i.val < n
    · let ii : Fin n := ⟨i.val, hi⟩
      have hieq : i = ii.castSucc := Fin.ext rfl
      rw [hieq]
      cases hact : fullDAct π ii with
      | false =>
        refine ⟨.w ii.succ, ?_, .inr ?_⟩
        · rw [← fullDAct_mk π ii, hact]; simp [fullMDP, mkFullDAct, Fin.succ]
        · dsimp only [rk']; simp only [ii.isLt, ↓reduceIte, Fin.val_succ, Fin.val_castSucc]
          split_ifs <;> omega
      | true =>
        refine ⟨.c ii.castSucc, ?_, .inr ?_⟩
        · rw [← fullDAct_mk π ii, hact]; simp [fullMDP, mkFullDAct]
        · dsimp only [rk']; simp only [ii.isLt, ↓reduceIte, Fin.val_castSucc]; omega
    · refine ⟨.c i, ?_, .inr ?_⟩
      · simp [fullMDP, hi]
      · simp only [rk', hi, ↓reduceIte]; omega
  | bMinus i =>
    refine ⟨.b i.1, ?_, .inr ?_⟩
    · simp [fullMDP]
    · simp only [rk', show i.1.val ≠ 0 by have := i.2; omega, ↓reduceIte]
      split_ifs <;> omega
  | bPlus i =>
    refine ⟨.d i.1.succ, ?_, .inr ?_⟩
    · simp [fullMDP]
    · simp only [rk', Fin.val_succ]; split_ifs <;> have := i.1.isLt <;> omega
  | b i =>
    by_cases hi : 0 < i.val
    · cases hact : fullBAct π i hi with
      | none =>
        refine ⟨.bPlus ⟨i, hi⟩, ?_, .inr ?_⟩
        · rw [← fullBAct_mk π i hi, hact]
          have hne : (FullState.bPlus ⟨i, hi⟩) ≠ .b i := by simp
          simpa [fullMDP, mkFullBAct, hi, hne] using hP.hα_pos i
        · simp only [rk', show i.val ≠ 0 by omega, ↓reduceIte]
          split_ifs <;> have := i.isLt <;> omega
      | some j =>
        by_cases hj0 : j.val = 0
        · have hBf : B' i = false := by
            by_contra hBt
            have hBt' : B' i = true := by cases h : B' i <;> simp_all
            have := hb i hi hBt'; simp [hact] at this
          have hjz : j = 0 := Fin.ext hj0
          refine ⟨.w 0, ?_, .inr ?_⟩
          · rw [← fullBAct_mk π i hi, hact]; simp [fullMDP, mkFullBAct, hi, hjz]
          · simp only [rk', hBf, Bool.false_eq_true, ↓reduceIte, show i.val ≠ 0 by omega,
              Fin.val_zero, show 0 < n by have := i.isLt; omega]
            omega
        · have hBf : B' i = false := by
            by_contra hBt
            have hBt' : B' i = true := by cases h : B' i <;> simp_all
            have := hb i hi hBt'; simp [hact] at this
          have hjne : j ≠ 0 := fun h ↦ hj0 (by rw [h]; rfl)
          have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
          refine ⟨.b ⟨0, hn0⟩, ?_, .inr ?_⟩
          · rw [← fullBAct_mk π i hi, hact]
            have hne : (FullState.b ⟨0, hn0⟩) ≠ .b i := by
              intro h; have := Fin.ext_iff.mp (FullState.b.inj h); dsimp at this; omega
            simpa [fullMDP, mkFullBAct, hi, hjne, hne] using
              hP.hp_pos i j (Nat.pos_of_ne_zero hj0)
          · simp only [rk', hBf, Bool.false_eq_true, ↓reduceIte, show i.val ≠ 0 by omega]
            split_ifs <;> omega
    · have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
      have hi0 : i = ⟨0, hn0⟩ := Fin.ext (by dsimp; omega)
      subst hi0
      cases hact : fullB0Act hn0 π with
      | false =>
        have hBf : B' ⟨0, hn0⟩ = false := by
          by_contra hBt
          have hBt' : B' ⟨0, hn0⟩ = true := by cases h : B' ⟨0, hn0⟩ <;> simp_all
          have := hb0 hn0 hBt'; simp [hact] at this
        refine ⟨.w ⟨1, by omega⟩, ?_, .inr ?_⟩
        · rw [← fullB0Act_mk hn0 π, hact]; simp [fullMDP, mkFullB0Act]
        · dsimp only [rk']; simp only [hBf, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> omega
      | true =>
        refine ⟨.d ⟨1, by omega⟩, ?_, .inr ?_⟩
        · rw [← fullB0Act_mk hn0 π, hact]; simp [fullMDP, mkFullB0Act]
        · dsimp only [rk']; split_ifs <;> omega

theorem fullMDP_isProper_of_weak {n : ℕ} {P : FullParams n} (hP : FullGoodParams P)
    {B : Fin n → Bool} {π : AbsorbingMDP.Policy (FullState n) (FullAction n)}
    (hW : FullWeakInvariant B π) : (fullMDP P hP).IsProper π :=
  fullMDP_isProper_of_dag hP π B
    (fun i ℓ h ↦ by have := hW.2.1 i; rw [h] at this; exact this.1)
    (fun i h ↦ by rw [← (hW.1 i).1]; exact h)
    (fun hn h ↦ by rw [hW.2.2.1 hn, h])
    (fun i hi h ↦ by have := hW.2.2.2 i hi; simpa [h] using this)

/-! ### Value formulas and Propositions 7, 8, 9 + Lemmas `wb`, `delta`, `action1`, `switchable` -/

/-- Exact Bellman equations for the key nodes under any proper policy on `fullMDP`. -/
theorem fullMDP_val_eqs {n : ℕ} {P : FullParams n} (hP : FullGoodParams P)
    {π : AbsorbingMDP.Policy (FullState n) (FullAction n)}
    (hπ : (fullMDP P hP).IsProper π) :
    let M := fullMDP P hP
    (M.val π .sink = 0) ∧
    (M.val π (.w (Fin.last n)) = 0) ∧
    (M.val π (.c (Fin.last n)) = -P.εcTop) ∧
    (M.val π (.d (Fin.last n)) = -P.εcTop - P.εdTop) ∧
    (∀ (i : { i : Fin n // 0 < i.val }), M.val π (.bMinus i) = M.val π (.b i.1) - P.c i.1) ∧
    (∀ (i : { i : Fin n // 0 < i.val }), M.val π (.bPlus i) = P.r i.1 + M.val π (.d i.1.succ)) ∧
    (∀ (i : Fin n), M.val π (.w i.castSucc) =
      match fullWAct π i with
      | none => 0
      | some ℓ => M.val π (.b ℓ.1) - P.c ℓ.1) ∧
    (∀ (i : Fin n), M.val π (.c i.castSucc) =
      if fullCAct π i then M.val π (.b i) - P.c i - P.εc i else M.val π (.w i.succ)) ∧
    (∀ (i : Fin n), M.val π (.d i.castSucc) =
      if fullDAct π i then M.val π (.c i.castSucc) - P.εd i else M.val π (.w i.succ)) ∧
    (∀ (hn : 0 < n), M.val π (.b ⟨0, hn⟩) =
      if fullB0Act hn π then P.r ⟨0, hn⟩ + M.val π (.d ⟨1, by omega⟩)
      else M.val π (.w ⟨1, by omega⟩)) ∧
    (∀ (i : Fin n) (hi : 0 < i.val), M.val π (.b i) =
      match fullBAct π i hi with
      | none => P.r i + M.val π (.d i.succ)
      | some j =>
        if j.val = 0 then M.val π (.w 0)
        else M.val π (.b ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩) + P.δ i j) := by
  set M := fullMDP P hP
  have hsink : M.val π .sink = 0 := hπ.val_sink (by simp [M, fullMDP])
  have hwn : M.val π (.w (Fin.last n)) = 0 := by
    rw [← hπ.appeal_self, (fullMDP_appeal hP π).2.2.1 (π (.w (Fin.last n))), hsink]
  have hcn : M.val π (.c (Fin.last n)) = -P.εcTop := by
    rw [← hπ.appeal_self, (fullMDP_appeal hP π).2.2.2.2.2.2.2.2.2.2.2.2.1 (π (.c (Fin.last n))),
      hsink, add_zero]
  have hdn : M.val π (.d (Fin.last n)) = -P.εcTop - P.εdTop := by
    rw [← hπ.appeal_self,
      (fullMDP_appeal hP π).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (π (.d (Fin.last n))), hcn]; ring
  have hbM : ∀ i : { i : Fin n // 0 < i.val },
      M.val π (.bMinus i) = M.val π (.b i.1) - P.c i.1 := by
    intro i; rw [← hπ.appeal_self, (fullMDP_appeal hP π).2.2.2.1 i]; ring
  have hbP : ∀ i : { i : Fin n // 0 < i.val },
      M.val π (.bPlus i) = P.r i.1 + M.val π (.d i.1.succ) := by
    intro i; rw [← hπ.appeal_self, (fullMDP_appeal hP π).2.2.2.2.1 i]
  have hbit : ∀ j : Fin n, M.val π (fullBitEntry j) = M.val π (.b j) - P.c j := by
    intro j; unfold fullBitEntry; split_ifs with hj
    · exact hbM ⟨j, hj⟩
    · have hj0 : j = ⟨0, lt_of_le_of_lt (Nat.zero_le _) j.isLt⟩ := Fin.ext (by simp; omega)
      rw [hj0, hP.hc_zero, sub_zero]
  refine ⟨hsink, hwn, hcn, hdn, hbM, hbP, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [← hπ.appeal_self, ← fullWAct_mk π i]
    cases h : fullWAct π i with
    | none => rw [(fullMDP_appeal hP π).2.1 i, hsink]
    | some ℓ => rw [(fullMDP_appeal hP π).1 i ℓ, hbit]
  · intro i
    rw [← hπ.appeal_self, ← fullCAct_mk π i]
    cases h : fullCAct π i with
    | false => rw [(fullMDP_appeal hP π).2.2.2.2.2.2.2.2.2.2.1 i]; rfl
    | true => rw [(fullMDP_appeal hP π).2.2.2.2.2.2.2.2.2.2.2.1 i, hbit]; simp; ring
  · intro i
    rw [← hπ.appeal_self, ← fullDAct_mk π i]
    cases h : fullDAct π i with
    | false => rw [(fullMDP_appeal hP π).2.2.2.2.2.2.2.2.2.2.2.2.2.1 i]; rfl
    | true => rw [(fullMDP_appeal hP π).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i]; simp; ring
  · intro hn
    rw [← hπ.appeal_self, ← fullB0Act_mk hn π]
    cases h : fullB0Act hn π with
    | false => rw [(fullMDP_appeal hP π).2.2.2.2.2.2.2.2.1 hn]; rfl
    | true => rw [(fullMDP_appeal hP π).2.2.2.2.2.2.2.2.2.1 hn]; rfl
  · intro i hi
    have hself := hπ.appeal_self (.b i)
    rw [← fullBAct_mk π i hi] at hself
    cases h : fullBAct π i hi with
    | none =>
      rw [h, (fullMDP_appeal hP π).2.2.2.2.2.1 i hi, hbP ⟨i, hi⟩] at hself
      have hαne : P.α i ≠ 0 := (hP.hα_pos i).ne'
      have h0 : P.α i * (M.val π (.b i) - (P.r i + M.val π (.d i.succ))) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hαne)
    | some j =>
      by_cases hj0 : j.val = 0
      · have hjz : j = 0 := Fin.ext hj0
        subst hjz
        rw [h, (fullMDP_appeal hP π).2.2.2.2.2.2.1 i hi] at hself
        simpa using hself.symm
      · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
        rw [h, (fullMDP_appeal hP π).2.2.2.2.2.2.2.1 i hi j hjpos] at hself
        simp only [hj0, ↓reduceIte]
        have hpne : P.p i j ≠ 0 := (hP.hp_pos i j hjpos).ne'
        have h0 : P.p i j * (M.val π (.b i) -
            (M.val π (.b ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩) + P.δ i j)) = 0 := by
          linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hpne)

/-- **Lemma `lemma_wb` (`lemma:wb`, `greedy.tex:353-359`)**:
when the weak invariant holds, `val(b_1) = val(w_1)` regardless of parameter values. -/
theorem lemma_wb {n : ℕ} (hn : 0 < n) {P : FullParams n} (hP : FullGoodParams P)
    {B : Fin n → Bool} {π : AbsorbingMDP.Policy (FullState n) (FullAction n)}
    (hW : FullWeakInvariant B π) :
    (fullMDP P hP).val π (.b ⟨0, hn⟩) = (fullMDP P hP).val π (.w 0) := by
  have hπ := fullMDP_isProper_of_weak hP hW
  obtain ⟨_, hwn, _, _, _, _, hw, _, _, hb0, _⟩ := fullMDP_val_eqs hP hπ
  have hw0 := hw ⟨0, hn⟩
  have h0eq : (⟨0, hn⟩ : Fin n).castSucc = 0 := Fin.ext rfl
  rw [h0eq] at hw0
  rw [hw0]
  cases hB0 : B ⟨0, hn⟩ with
  | true =>
    cases hact : fullWAct π ⟨0, hn⟩ with
    | none =>
      have := hW.2.1 ⟨0, hn⟩; rw [hact] at this
      exact absurd (this ⟨0, hn⟩ le_rfl) (by simp [hB0])
    | some ℓ =>
      dsimp only
      have hℓ := hW.2.1 ⟨0, hn⟩; rw [hact] at hℓ; dsimp only at hℓ
      have hℓ0 : ℓ.1 = ⟨0, hn⟩ := by
        by_contra hne
        have hlt : (⟨0, hn⟩ : Fin n) < ℓ.1 :=
          lt_of_le_of_ne ℓ.2 (fun h ↦ hne h.symm)
        exact absurd (hℓ.2 ⟨0, hn⟩ le_rfl hlt) (by simp [hB0])
      rw [hℓ0, hP.hc_zero, sub_zero]
  | false =>
    rw [hb0 hn, hW.2.2.1 hn, hB0]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hn1 : 1 < n
    · have hw1 := hw ⟨1, hn1⟩
      have h1eq : (⟨1, hn1⟩ : Fin n).castSucc = ⟨1, by omega⟩ := Fin.ext rfl
      rw [h1eq] at hw1; rw [hw1]
      have h0_spec := hW.2.1 ⟨0, hn⟩
      have h1_spec := hW.2.1 ⟨1, hn1⟩
      cases h0a : fullWAct π ⟨0, hn⟩ <;> cases h1a : fullWAct π ⟨1, hn1⟩
      · rfl
      · rename_i ℓ1
        rw [h0a] at h0_spec; rw [h1a] at h1_spec; dsimp only at h0_spec h1_spec
        exact absurd (h0_spec ℓ1.1 (Nat.zero_le _)) (by simp [h1_spec.1])
      · rename_i ℓ0
        rw [h0a] at h0_spec; rw [h1a] at h1_spec; dsimp only at h0_spec h1_spec
        have h0ne : ℓ0.1 ≠ ⟨0, hn⟩ := fun h ↦ by rw [h] at h0_spec; simp [hB0] at h0_spec
        have hge1 : (⟨1, hn1⟩ : Fin n) ≤ ℓ0.1 := by
          change 1 ≤ ℓ0.1.val; have : ℓ0.1.val ≠ 0 := fun h ↦ h0ne (Fin.ext h); omega
        exact absurd (h1_spec ℓ0.1 hge1) (by simp [h0_spec.1])
      · rename_i ℓ0 ℓ1
        dsimp only
        rw [h0a] at h0_spec; rw [h1a] at h1_spec; dsimp only at h0_spec h1_spec
        have h0ne : ℓ0.1 ≠ ⟨0, hn⟩ := fun h ↦ by rw [h] at h0_spec; simp [hB0] at h0_spec
        have hge1 : (⟨1, hn1⟩ : Fin n) ≤ ℓ0.1 := by
          change 1 ≤ ℓ0.1.val; have : ℓ0.1.val ≠ 0 := fun h ↦ h0ne (Fin.ext h); omega
        have heq : ℓ0.1 = ℓ1.1 := by
          rcases lt_trichotomy ℓ0.1 ℓ1.1 with hlt | heq | hgt
          · exact absurd (h1_spec.2 ℓ0.1 hge1 hlt) (by simp [h0_spec.1])
          · exact heq
          · exact absurd (h0_spec.2 ℓ1.1 (Nat.zero_le _) hgt) (by simp [h1_spec.1])
        rw [heq]
    · have hn_eq : n = 1 := by omega
      have h1last : (⟨1, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp [hn_eq])
      rw [h1last, hwn]
      cases h0a : fullWAct π ⟨0, hn⟩ with
      | none => rfl
      | some ℓ0 =>
        have h0_spec := hW.2.1 ⟨0, hn⟩; rw [h0a] at h0_spec; dsimp only at h0_spec
        have : ℓ0.1 = ⟨0, hn⟩ := Fin.ext (by have := ℓ0.1.isLt; simp; omega)
        rw [this] at h0_spec; simp [hB0] at h0_spec

/-- **Proposition 8 (`prop:valbound`, `greedy.tex:315-350`)** + **Proposition 7 (`prop:maxval`,
`greedy.tex:299-311`)** + upper bound on `d_{i+1}` and `w_i`:
proved cleanly by a single backwards induction on `i` from `n - 1` down to `0`! -/
theorem prop_valbound {n : ℕ} {P : FullParams n} (hP : FullGoodParams P)
    {B : Fin n → Bool} {π : AbsorbingMDP.Policy (FullState n) (FullAction n)}
    (hW : FullWeakInvariant B π) :
    let M := fullMDP P hP
    (∀ i : Fin n, B i = true →
      P.r i + (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j ∧ B j = true), (P.r j - P.c j)) -
        2 * ((n - i.val : ℕ) : ℝ) * P.εMax ≤ M.val π (.b i) ∧
      M.val π (.b i) ≤
        P.r i + (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j ∧ B j = true),
          (P.r j - P.c j))) ∧
    (∀ i : Fin n,
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j ∧ B j = true), (P.r j - P.c j)) -
        2 * ((n - i.val : ℕ) : ℝ) * P.εMax ≤ M.val π (.w i.castSucc) ∧
      M.val π (.w i.castSucc) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j ∧ B j = true), (P.r j - P.c j)) ∧
    (∀ i : Fin n,
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j ∧ B j = true), (P.r j - P.c j)) -
        2 * ((n - i.val : ℕ) : ℝ) * P.εMax ≤ M.val π (.d i.succ) ∧
      M.val π (.d i.succ) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j ∧ B j = true), (P.r j - P.c j)) := by
  set M := fullMDP P hP
  have hπ := fullMDP_isProper_of_weak hP hW
  obtain ⟨_hsink, hwn, _hcn, hdn, _, _, hw, hc, hd, hb0, hb⟩ := fullMDP_val_eqs hP hπ
  -- First prove the `b i` (`B i = true`) and `d i.succ` bounds together by backwards induction.
  suffices hbd : ∀ (k : ℕ) (i : Fin n), n - 1 - i.val = k →
      (B i = true →
        P.r i + (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j ∧ B j = true), (P.r j - P.c j)) -
          2 * ((n - i.val : ℕ) : ℝ) * P.εMax ≤ M.val π (.b i) ∧
        M.val π (.b i) ≤
          P.r i + (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j ∧ B j = true),
            (P.r j - P.c j))) ∧
      ((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j ∧ B j = true), (P.r j - P.c j)) -
        2 * ((n - i.val : ℕ) : ℝ) * P.εMax ≤ M.val π (.d i.succ) ∧
      M.val π (.d i.succ) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j ∧ B j = true), (P.r j - P.c j)) by
    have hb_all : ∀ i : Fin n, B i = true → _ := fun i hi ↦ (hbd (n - 1 - i.val) i rfl).1 hi
    have hd_all : ∀ i : Fin n, _ := fun i ↦ (hbd (n - 1 - i.val) i rfl).2
    refine ⟨hb_all, ?_, hd_all⟩
    intro i
    rw [hw i]
    cases hwa : fullWAct π i with
    | none =>
      have hspec := hW.2.1 i; rw [hwa] at hspec
      have hempty : Finset.univ.filter (fun j : Fin n ↦ i ≤ j ∧ B j = true) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro hle hB; exact absurd (hspec j hle) (by simp [hB])
      rw [hempty, Finset.sum_empty]
      have hnn : 0 ≤ 2 * ((n - i.val : ℕ) : ℝ) * P.εMax := by have := hP.hεMax_pos; positivity
      exact ⟨by linarith, le_rfl⟩
    | some ℓ =>
      have hspec := hW.2.1 i; rw [hwa] at hspec
      have hfilt : Finset.univ.filter (fun j : Fin n ↦ i ≤ j ∧ B j = true) =
          insert ℓ.1 (Finset.univ.filter (fun j : Fin n ↦ ℓ.1 < j ∧ B j = true)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hij, hBj⟩
          rcases lt_trichotomy j ℓ.1 with hlt | rfl | hgt
          · exact absurd (hspec.2 j hij hlt) (by simp [hBj])
          · exact .inl rfl
          · exact .inr ⟨hgt, hBj⟩
        · rintro (rfl | ⟨hgt, hBj⟩)
          · exact ⟨ℓ.2, hspec.1⟩
          · exact ⟨le_trans ℓ.2 hgt.le, hBj⟩
      have hnotmem : ℓ.1 ∉ Finset.univ.filter (fun j : Fin n ↦ ℓ.1 < j ∧ B j = true) := by
        simp
      rw [hfilt, Finset.sum_insert hnotmem]
      obtain ⟨hlo, hhi⟩ := hb_all ℓ.1 hspec.1
      have hle_n : ((n - ℓ.1.val : ℕ) : ℝ) ≤ ((n - i.val : ℕ) : ℝ) := by
        exact_mod_cast (show n - ℓ.1.val ≤ n - i.val by have : i.val ≤ ℓ.1.val := ℓ.2; omega)
      have := hP.hεMax_pos
      exact ⟨by nlinarith, by linarith⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i hik
    -- Step 1: prove `d i.succ` bounds from IH (for strictly larger indices `j > i`).
    have hdi : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j ∧ B j = true), (P.r j - P.c j)) -
        2 * ((n - i.val : ℕ) : ℝ) * P.εMax ≤ M.val π (.d i.succ) ∧
        M.val π (.d i.succ) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j ∧ B j = true), (P.r j - P.c j) := by
      by_cases hi1 : i.val + 1 < n
      · let i1 : Fin n := ⟨i.val + 1, hi1⟩
        have hsucc_eq : i.succ = i1.castSucc := Fin.ext rfl
        rw [hsucc_eq, hd i1]
        have hsub_eq : ∀ j : Fin n, i < j ↔ i1 ≤ j := fun j ↦ by
          change i.val < j.val ↔ i.val + 1 ≤ j.val; omega
        cases hB1 : B i1 with
        | true =>
          have hD1 : fullDAct π i1 = true := by rw [(hW.1 i1).2, hB1]
          have hC1 : fullCAct π i1 = true := by rw [(hW.1 i1).1, hB1]
          rw [hD1, ite_eq_left rfl, hc i1, hC1, ite_eq_left rfl]
          have hlt_k : n - 1 - i1.val < k := by dsimp [i1]; have := i.isLt; omega
          obtain ⟨hlo, hhi⟩ := (ih _ hlt_k i1 rfl).1 hB1
          have hfilt : Finset.univ.filter (fun j : Fin n ↦ i < j ∧ B j = true) =
              insert i1 (Finset.univ.filter (fun j : Fin n ↦ i1 < j ∧ B j = true)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              hsub_eq]
            constructor
            · rintro ⟨hle, hBj⟩
              rcases eq_or_lt_of_le hle with rfl | hgt
              · exact .inl rfl
              · exact .inr ⟨hgt, hBj⟩
            · rintro (rfl | ⟨hgt, hBj⟩)
              · exact ⟨le_rfl, hB1⟩
              · exact ⟨hgt.le, hBj⟩
          have hnm : i1 ∉ Finset.univ.filter (fun j : Fin n ↦ i1 < j ∧ B j = true) := by simp
          rw [hfilt, Finset.sum_insert hnm]
          have hε1 : P.εc i1 ≤ P.εMax := hP.hεc_le i1
          have hε2 : P.εd i1 ≤ P.εMax := hP.hεd_le i1
          have hε1p : 0 < P.εc i1 := hP.hεc_pos i1
          have hε2p : 0 < P.εd i1 := hP.hεd_pos i1
          have hnat : ((n - i.val : ℕ) : ℝ) = ((n - i1.val : ℕ) : ℝ) + 1 := by
            have : n - i.val = n - i1.val + 1 := by dsimp [i1]; omega
            exact_mod_cast this
          rw [hnat]
          exact ⟨by linarith, by linarith⟩
        | false =>
          have hD1 : fullDAct π i1 = false := by rw [(hW.1 i1).2, hB1]
          rw [hD1]; simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hi2 : i.val + 2 < n
          · let i2 : Fin n := ⟨i.val + 2, hi2⟩
            have hsucc2 : i1.succ = i2.castSucc := Fin.ext rfl
            rw [hsucc2, hw i2]
            cases hwa : fullWAct π i2 with
            | none =>
              have hspec := hW.2.1 i2; rw [hwa] at hspec
              have hempty : Finset.univ.filter (fun j : Fin n ↦ i < j ∧ B j = true) = ∅ := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.notMem_empty, iff_false, not_and]
                intro hlt hBj
                have : j ≠ i1 := fun h ↦ by rw [h] at hBj; simp [hB1] at hBj
                have hge2 : i2 ≤ j := by
                  change i.val + 2 ≤ j.val
                  have _h1 : i.val < j.val := hlt
                  have h2 : j.val ≠ i.val + 1 := fun h ↦ this (Fin.ext h)
                  omega
                exact absurd (hspec j hge2) (by simp [hBj])
              rw [hempty, Finset.sum_empty]
              have hnn : 0 ≤ 2 * ((n - i.val : ℕ) : ℝ) * P.εMax := by
                have := hP.hεMax_pos; positivity
              exact ⟨by linarith, le_rfl⟩
            | some ℓ =>
              have hspec := hW.2.1 i2; rw [hwa] at hspec
              have hlt_k : n - 1 - ℓ.1.val < k := by
                have h1 : i.val + 2 ≤ ℓ.1.val := ℓ.2
                have := ℓ.1.isLt; omega
              obtain ⟨hlo, hhi⟩ := (ih _ hlt_k ℓ.1 rfl).1 hspec.1
              have hfilt : Finset.univ.filter (fun j : Fin n ↦ i < j ∧ B j = true) =
                  insert ℓ.1 (Finset.univ.filter (fun j : Fin n ↦ ℓ.1 < j ∧ B j = true)) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                constructor
                · rintro ⟨hij, hBj⟩
                  have hne1 : j ≠ i1 := fun h ↦ by rw [h] at hBj; simp [hB1] at hBj
                  have hge2 : i2 ≤ j := by
                    change i.val + 2 ≤ j.val
                    have _h1 : i.val < j.val := hij
                    have h2 : j.val ≠ i.val + 1 := fun h ↦ hne1 (Fin.ext h)
                    omega
                  rcases lt_trichotomy j ℓ.1 with hlt | rfl | hgt
                  · exact absurd (hspec.2 j hge2 hlt) (by simp [hBj])
                  · exact .inl rfl
                  · exact .inr ⟨hgt, hBj⟩
                · rintro (rfl | ⟨hgt, hBj⟩)
                  · exact ⟨by change i.val < ℓ.1.val; have : i.val + 2 ≤ ℓ.1.val := ℓ.2; omega,
                      hspec.1⟩
                  · exact ⟨by change i.val < j.val; have : i.val + 2 ≤ ℓ.1.val := ℓ.2
                              have : ℓ.1.val < j.val := hgt; omega, hBj⟩
              have hnm : ℓ.1 ∉ Finset.univ.filter (fun j : Fin n ↦ ℓ.1 < j ∧ B j = true) := by simp
              rw [hfilt, Finset.sum_insert hnm]
              have hle_n : ((n - ℓ.1.val : ℕ) : ℝ) ≤ ((n - i.val : ℕ) : ℝ) := by
                exact_mod_cast (show n - ℓ.1.val ≤ n - i.val by
                  have : i.val + 2 ≤ ℓ.1.val := ℓ.2; omega)
              have := hP.hεMax_pos
              exact ⟨by nlinarith, by linarith⟩
          · have hlast : i1.succ = Fin.last n := Fin.ext (by dsimp [i1]; have := i.isLt; omega)
            rw [hlast, hwn]
            have hempty : Finset.univ.filter (fun j : Fin n ↦ i < j ∧ B j = true) = ∅ := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, not_and]
              intro hlt hBj
              have hjeq : j = i1 := Fin.ext (by
                dsimp [i1]; have := j.isLt; have : i.val < j.val := hlt; omega)
              rw [hjeq] at hBj; simp [hB1] at hBj
            rw [hempty, Finset.sum_empty]
            have hnn : 0 ≤ 2 * ((n - i.val : ℕ) : ℝ) * P.εMax := by
              have := hP.hεMax_pos; positivity
            exact ⟨by linarith, le_rfl⟩
      · have hlast : i.succ = Fin.last n :=
          Fin.ext (by simp [Fin.val_succ, Fin.val_last]; have := i.isLt; omega)
        rw [hlast, hdn]
        have hempty : Finset.univ.filter (fun j : Fin n ↦ i < j ∧ B j = true) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          intro hlt _; have := j.isLt; have : i.val < j.val := hlt; omega
        rw [hempty, Finset.sum_empty]
        have h1 := hP.hεcTop_pos; have h2 := hP.hεcTop_le
        have h3 := hP.hεdTop_pos; have h4 := hP.hεdTop_le
        have hge1 : (1 : ℝ) ≤ ((n - i.val : ℕ) : ℝ) := by
          exact_mod_cast (show 1 ≤ n - i.val by have := i.isLt; omega)
        have := hP.hεMax_pos
        exact ⟨by nlinarith, by linarith⟩
    -- Step 2: `b i` (`B i = true`) follows immediately from `val(b i) = r i + val(d i.succ)`!
    refine ⟨fun hBi ↦ ?_, hdi⟩
    have hval_bi : M.val π (.b i) = P.r i + M.val π (.d i.succ) := by
      by_cases hi0 : 0 < i.val
      · have := hb i hi0; have hact := hW.2.2.2 i hi0; simp only [hBi, ↓reduceIte] at hact
        rw [hact] at this; exact this
      · have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
        have hi_eq : i = ⟨0, hn0⟩ := Fin.ext (by simp; omega)
        subst hi_eq
        have hact : fullB0Act hn0 π = true := by rw [hW.2.2.1 hn0, hBi]
        have := hb0 hn0; rw [hact] at this; exact this
    rw [hval_bi]
    exact ⟨by linarith [hdi.1], by linarith [hdi.2]⟩

/-- **Proposition 7 (`prop:maxval`, `greedy.tex:299-311`)**:
under the weak invariant, `val(b_1) ≤ r(1) + ∑_{j > 1, j ∈ B} (r(j) - c(j))`. -/
theorem prop_maxval {n : ℕ} (hn : 0 < n) {P : FullParams n} (hP : FullGoodParams P)
    {B : Fin n → Bool} {π : AbsorbingMDP.Policy (FullState n) (FullAction n)}
    (hW : FullWeakInvariant B π) :
    (fullMDP P hP).val π (.b ⟨0, hn⟩) ≤
      P.r ⟨0, hn⟩ + ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (⟨0, hn⟩ : Fin n) < j ∧ B j = true),
        (P.r j - P.c j) := by
  have hvb := prop_valbound hP hW
  cases hB0 : B ⟨0, hn⟩ with
  | true => exact (hvb.1 ⟨0, hn⟩ hB0).2
  | false =>
    rw [lemma_wb hn hP hW]
    have h0eq : (⟨0, hn⟩ : Fin n).castSucc = 0 := Fin.ext rfl
    rw [← h0eq]
    have hle := (hvb.2.1 ⟨0, hn⟩).2
    have hfilt : Finset.univ.filter (fun j : Fin n ↦ (⟨0, hn⟩ : Fin n) ≤ j ∧ B j = true) =
        Finset.univ.filter (fun j : Fin n ↦ (⟨0, hn⟩ : Fin n) < j ∧ B j = true) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, hBj⟩
        refine ⟨?_, hBj⟩
        by_contra hnot
        have : j = ⟨0, hn⟩ := Fin.ext (by have : ¬(0 < j.val) := hnot; omega)
        rw [this] at hBj; simp [hB0] at hBj
      · rintro ⟨hlt, hBj⟩; exact ⟨hlt.le, hBj⟩
    rw [hfilt] at hle
    linarith [hP.hr_pos ⟨0, hn⟩]

/-- **Lemma `lemma_delta` (`lemma:delta`, `greedy.tex:698-711`)**:
under the weak invariant, if `b_i` (`i > 0`) selects `a^i_j`, then for any `j'`,
`appeal(b_i, a^i_{j'}) = val(b_i) + p^i_{j'} * (δ^i_{j'} - δ^i_j)` (`p^i_0 := 1`, `δ^i_0 = 0`). -/
theorem lemma_delta {n : ℕ} {P : FullParams n} (hP : FullGoodParams P)
    {B : Fin n → Bool} {π : AbsorbingMDP.Policy (FullState n) (FullAction n)}
    (hW : FullWeakInvariant B π) (i : Fin n) (hi : 0 < i.val)
    (j j' : Fin (fullGadgetCount i.val + 1)) (hact : fullBAct π i hi = some j) :
    let M := fullMDP P hP
    M.appeal π (.b i) (mkFullBAct i hi (some j')) =
      M.val π (.b i) +
        (if j'.val = 0 then 1 else P.p i j') * (P.δ i j' - P.δ i j) := by
  dsimp only
  set M := fullMDP P hP
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hπ := fullMDP_isProper_of_weak hP hW
  have hvb := (fullMDP_val_eqs hP hπ).2.2.2.2.2.2.2.2.2.2 i hi
  rw [hact] at hvb; dsimp only at hvb
  have hwb := lemma_wb hn0 hP hW
  have hval_bi : M.val π (.b i) = M.val π (.b ⟨0, hn0⟩) + P.δ i j := by
    rw [hvb]; split_ifs with hj0
    · have hjz : j = 0 := Fin.ext hj0
      rw [hjz, hP.hδ_zero, add_zero, hwb]
    · rfl
  by_cases hj'0 : j'.val = 0
  · have hj'z : j' = 0 := Fin.ext hj'0
    subst hj'z
    rw [(fullMDP_appeal hP π).2.2.2.2.2.2.1 i hi, ← hwb, hval_bi, hP.hδ_zero]
    simp only [Fin.val_zero, ↓reduceIte, one_mul]; ring
  · have hj'pos : 0 < j'.val := Nat.pos_of_ne_zero hj'0
    rw [(fullMDP_appeal hP π).2.2.2.2.2.2.2.1 i hi j' hj'pos, hval_bi]
    simp only [hj'0, ↓reduceIte]; ring

/-- **Lemma `lemma_action1` (`lemma:action1`, `greedy.tex:361-380`)**:
under the weak invariant, if `b_i = a^i_{f(i)}` (`i > 0`), then action `1` is strictly improving
and has strictly greater appeal than every `a^i_{j'}` (`j' < f(i)`). -/
theorem lemma_action1 {n : ℕ} {P : FullParams n} (hP : FullGoodParams P)
    {B : Fin n → Bool} {π : AbsorbingMDP.Policy (FullState n) (FullAction n)}
    (hW : FullWeakInvariant B π) (i : Fin n) (hi : 0 < i.val)
    (hact : fullBAct π i hi = some (Fin.last (fullGadgetCount i.val))) :
    let M := fullMDP P hP
    M.val π (.b i) < M.appeal π (.b i) (mkFullBAct i hi none) ∧
    ∀ j' : Fin (fullGadgetCount i.val + 1), j' ≠ Fin.last (fullGadgetCount i.val) →
      M.appeal π (.b i) (mkFullBAct i hi (some j')) < M.appeal π (.b i) (mkFullBAct i hi none) := by
  dsimp only
  set M := fullMDP P hP
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hπ := fullMDP_isProper_of_weak hP hW
  have hvb := (fullMDP_val_eqs hP hπ).2.2.2.2.2.2.2.2.2.2 i hi
  rw [hact] at hvb; dsimp only at hvb
  have hflast : (Fin.last (fullGadgetCount i.val)).val ≠ 0 := by
    simp [fullGadgetCount]
  simp only [hflast, ↓reduceIte] at hvb
  -- Show `val(b_1) + δ_max < r(i) + val(d_{i+1})`.
  have hstrict : M.val π (.b ⟨0, hn0⟩) + P.δMax < P.r i + M.val π (.d i.succ) := by
    have hmax := prop_maxval hn0 hP hW
    have hd_lo := (prop_valbound hP hW).2.2 i |>.1
    -- Split `∑_{j > 0, j ∈ B} (r j - c j)` into `j < i` (bounded by `∑_{j < i} r j`) and `j > i`!
    have hsum_split :
        P.r ⟨0, hn0⟩ +
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (⟨0, hn0⟩ : Fin n) < j ∧ B j = true),
            (P.r j - P.c j) ≤
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), P.r j) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j ∧ B j = true), (P.r j - P.c j)) := by
      have hBi : B i = false := by
        by_contra hBt
        have hBt' : B i = true := by cases h : B i <;> simp_all
        have := hW.2.2.2 i hi; simp only [hBt', ↓reduceIte] at this
        rw [hact] at this; cases this
      have hsub :
          insert (⟨0, hn0⟩ : Fin n)
            (Finset.univ.filter (fun j : Fin n ↦ (⟨0, hn0⟩ : Fin n) < j ∧ B j = true)) ⊆
          (Finset.univ.filter (fun j : Fin n ↦ j < i)) ∪
            (Finset.univ.filter (fun j : Fin n ↦ i < j ∧ B j = true)) := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union] at hj ⊢
        rcases hj with rfl | ⟨_, hBj⟩
        · exact .inl hi
        · rcases lt_trichotomy j i with hlt | rfl | hgt
          · exact .inl hlt
          · simp [hBi] at hBj
          · exact .inr ⟨hgt, hBj⟩
      have hdisj : Disjoint (Finset.univ.filter (fun j : Fin n ↦ j < i))
          (Finset.univ.filter (fun j : Fin n ↦ i < j ∧ B j = true)) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact absurd (lt_trans h1 h2.1) (lt_irrefl _)
      have h0nm : (⟨0, hn0⟩ : Fin n) ∉
          Finset.univ.filter (fun j : Fin n ↦ (⟨0, hn0⟩ : Fin n) < j ∧ B j = true) := by simp
      have hstep1 :
          P.r ⟨0, hn0⟩ +
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (⟨0, hn0⟩ : Fin n) < j ∧ B j = true),
              (P.r j - P.c j) =
          ∑ j ∈ insert (⟨0, hn0⟩ : Fin n)
            (Finset.univ.filter (fun j : Fin n ↦ (⟨0, hn0⟩ : Fin n) < j ∧ B j = true)),
              (P.r j - P.c j) := by
        rw [Finset.sum_insert h0nm, hP.hc_zero, sub_zero]
      have hstep2 :
          ∑ j ∈ insert (⟨0, hn0⟩ : Fin n)
            (Finset.univ.filter (fun j : Fin n ↦ (⟨0, hn0⟩ : Fin n) < j ∧ B j = true)),
              (P.r j - P.c j) ≤
          ∑ j ∈ (Finset.univ.filter (fun j : Fin n ↦ j < i)) ∪
            (Finset.univ.filter (fun j : Fin n ↦ i < j ∧ B j = true)),
              (P.r j - P.c j) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro j _ _
        have hrc := hP.hrewcost j
        have hsum_nn : 0 ≤ ∑ k ∈ Finset.univ.filter (· < j), P.r k :=
          Finset.sum_nonneg fun k _ ↦ (hP.hr_pos k).le
        have := hP.hεMax_pos; have := hP.hδMax_pos
        nlinarith
      rw [← hstep1, Finset.sum_union hdisj] at hstep2
      have hstep3 :
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), (P.r j - P.c j) ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), P.r j :=
        Finset.sum_le_sum fun j _ ↦ by linarith [hP.hc_nonneg j]
      linarith
    have hrc := hP.hrewcost i
    have hc_nn := hP.hc_nonneg i
    have hni : ((n - i.val : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n i.val
    have := hP.hεMax_pos
    nlinarith
  have hval_le : M.val π (.b i) ≤ M.val π (.b ⟨0, hn0⟩) + P.δMax := by
    rw [hvb]; linarith [hP.hδ_le i (Fin.last (fullGadgetCount i.val))]
  have happ1 : M.appeal π (.b i) (mkFullBAct i hi none) =
      M.val π (.b i) + P.α i * (P.r i + M.val π (.d i.succ) - M.val π (.b i)) := by
    rw [(fullMDP_appeal hP π).2.2.2.2.2.1 i hi,
      (fullMDP_val_eqs hP hπ).2.2.2.2.2.1 ⟨i, hi⟩]; ring
  have hgt : M.val π (.b i) < M.appeal π (.b i) (mkFullBAct i hi none) := by
    rw [happ1]; have := hP.hα_pos i; nlinarith
  refine ⟨hgt, fun j' hj' ↦ ?_⟩
  rw [lemma_delta hP hW i hi _ j' hact]
  have hlt_last : j' < Fin.last (fullGadgetCount i.val) := lt_of_le_of_ne (Fin.le_last j') hj'
  have hδ_lt : P.δ i j' < P.δ i (Fin.last (fullGadgetCount i.val)) := hP.hδ_mono i hi hlt_last
  have hp_pos : 0 < (if j'.val = 0 then (1 : ℝ) else P.p i j') := by
    split_ifs with h0
    · norm_num
    · exact hP.hp_pos i j' (Nat.pos_of_ne_zero h0)
  have : (if j'.val = 0 then (1 : ℝ) else P.p i j') *
      (P.δ i j' - P.δ i (Fin.last (fullGadgetCount i.val))) < 0 :=
    mul_neg_of_pos_of_neg hp_pos (sub_neg.mpr hδ_lt)
  linarith

end Papers.arxiv_2212_00083
