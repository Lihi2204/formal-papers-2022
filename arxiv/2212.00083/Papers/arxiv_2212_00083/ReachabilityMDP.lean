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

public import Papers.arxiv_2212_00083.ReachabilityParams

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.2a: Reachability MDP Construction and Value Bounds (`arXiv:2212.00083`)

Formalizes Section 4.2 (`reachability.tex:92-170`):
* `ReachState n` (`6n + 4` states): `FullState n ⊕ Bool`, with `0* = .inr false`, `1* = .inr true`,
  and `.inl .sink` transitioning to `1*` with probability `3/8` and to `0*` with probability `5/8`.
* `reachRawMDP`, `reachMDP := (reachRawMDP n hn).withReachabilityReward (.inr true) 1`:
  replaces every positive reward by `g_4` and every negative reward by `g_5`.
* `reachMDP_val_mem_Icc_of_dag`: non-circular value bound `val(s) ∈ [1/4, 1/2]` on every
  DAG-respecting policy for `n ≥ 8`.
* `reachEffParams`, `reachEffParams_matches`: every trajectory policy matches `fullMDP` for
  policy-dependent parameters in `IsReachRange` up to shift `3/8`.
* `theorem_reachability_greedy` (`thm:fullconstruction2`, `reachability.tex:167-169`):
  on `N = 6n + 4` vertices (`n ≥ 8`), Greedy PI under the reachability criterion starting from
  `reachAllZeroPolicy n` takes at least `2 ^ n` iterations (`2^{Ω(N)}`) to reach the optimal policy.
-/

public section

namespace Papers.arxiv_2212_00083

open PaperLib.Probability.Control

/-- State space for the Section 4 reachability construction (`6n + 4` states):
`.inl s` for the `6n + 2` states of `FullState n` (with `.inl .sink` transitioning to `1*` w.p.
`3/8` and `0*` w.p. `5/8`), plus `.inr false` (`0*` sink) and `.inr true` (`1*` sink). -/
abbrev ReachState (n : ℕ) : Type := FullState n ⊕ Bool

theorem card_reachState {n : ℕ} (hn : 1 ≤ n) : Fintype.card (ReachState n) = 6 * n + 4 := by
  rw [Fintype.card_sum, card_fullState hn, Fintype.card_bool]

/-- Action space of `ReachState n`: `FullAction n s` at `.inl s`, `Unit` at the two sinks. -/
abbrev ReachAction (n : ℕ) : ReachState n → Type
  | .inl s => FullAction n s
  | .inr _ => Unit

instance instFintypeReachAction (n : ℕ) (s : ReachState n) : Fintype (ReachAction n s) := by
  cases s <;> dsimp [ReachAction] <;> infer_instance

instance instDecidableEqReachAction (n : ℕ) (s : ReachState n) :
    DecidableEq (ReachAction n s) := by
  cases s <;> dsimp [ReachAction] <;> infer_instance

/-- Starting all-zero policy on `ReachState n`. -/
@[expose] def reachAllZeroPolicy (n : ℕ) : AbsorbingMDP.Policy (ReachState n) (ReachAction n)
  | .inl s => fullAllZeroPolicy n s
  | .inr _ => ()

@[simp] theorem reachAllZeroPolicy_inl (n : ℕ) (s : FullState n) :
    reachAllZeroPolicy n (.inl s) = fullAllZeroPolicy n s := rfl

/-- Edge probability `p_{r,i} = 2^{4(i+1)+3-5n}` for `g_4` positive-reward gadgets. -/
@[expose] noncomputable def reachPRew (n : ℕ) (i : Fin n) : ℝ :=
  (2 : ℝ) ^ ((4 * (i.val + 1) + 3 : ℤ) - 5 * (n : ℤ))

/-- Edge probability `p_{c,i} = 2^{4(i+1)+2-5n}` for `g_5` negative-reward gadgets. -/
@[expose] noncomputable def reachPCost (n : ℕ) (i : Fin n) : ℝ :=
  (2 : ℝ) ^ ((4 * (i.val + 1) + 2 : ℤ) - 5 * (n : ℤ))

/-- Edge probability `p_ε = 2^{-100n + 1}` for `g_5` small-cost gadgets. -/
@[expose] noncomputable def reachPEps (n : ℕ) : ℝ := 2 * (2 : ℝ)⁻¹ ^ (100 * n)

/-- Edge probability `p_{δ,j} = 2^{2j + 1 - 200n}` for `g_4` small-reward gadgets at `a^i_j`. -/
@[expose] noncomputable def reachPDelta (n j : ℕ) : ℝ :=
  (2 : ℝ) ^ ((2 * j + 1 : ℤ) - 200 * (n : ℤ))

theorem reachPRew_eq (n : ℕ) (i : Fin n) :
    reachPRew n i = (2 : ℝ) ^ ((4 * (i.val + 1) + 3 : ℤ) - 5 * (n : ℤ)) := rfl
theorem reachPCost_eq (n : ℕ) (i : Fin n) :
    reachPCost n i = (2 : ℝ) ^ ((4 * (i.val + 1) + 2 : ℤ) - 5 * (n : ℤ)) := rfl
theorem reachPEps_eq (n : ℕ) : reachPEps n = 2 * (2 : ℝ)⁻¹ ^ (100 * n) := rfl
theorem reachPDelta_eq (n j : ℕ) :
    reachPDelta n j = (2 : ℝ) ^ ((2 * j + 1 : ℤ) - 200 * (n : ℤ)) := rfl

/-- Exit probability `p_j = 2^{-400 j^2}` on gadget actions `a^i_j` (`j ≥ 1`). -/
@[expose] noncomputable def reachPJump (j : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (400 * j ^ 2)

/-- Exit probability `α = 2^{-400n - 400(6n+3)^2}` on action `1` of `b_i`. -/
@[expose] noncomputable def reachPAlpha (n : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ (400 * n + 400 * (6 * n + 3) ^ 2)

private theorem reachPRew_lt_one {n : ℕ} (hn : 8 ≤ n) (i : Fin n) : reachPRew n i < 1 := by
  dsimp [reachPRew]
  have : (4 * (i.val + 1) + 3 : ℤ) - 5 * (n : ℤ) < 0 := by have := i.isLt; omega
  exact lt_of_lt_of_eq (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) this) (zpow_zero 2)

private theorem reachPCost_lt_one {n : ℕ} (hn : 8 ≤ n) (i : Fin n) : reachPCost n i < 1 := by
  dsimp [reachPCost]
  have : (4 * (i.val + 1) + 2 : ℤ) - 5 * (n : ℤ) < 0 := by have := i.isLt; omega
  exact lt_of_lt_of_eq (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) this) (zpow_zero 2)

private theorem reachPEps_lt_one {n : ℕ} (hn : 8 ≤ n) : reachPEps n < 1 := by
  dsimp [reachPEps]
  have h1 : (2 : ℝ)⁻¹ ^ (100 * n) ≤ (2 : ℝ)⁻¹ ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  norm_num at h1; linarith

private theorem reachPDelta_lt_one {n : ℕ} (hn : 8 ≤ n) {j : ℕ} (hj : j ≤ 6 * n + 3) :
    reachPDelta n j < 1 := by
  dsimp [reachPDelta]
  have : (2 * j + 1 : ℤ) - 200 * (n : ℤ) < 0 := by omega
  exact lt_of_lt_of_eq (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) this) (zpow_zero 2)

private theorem reachPRew_nonneg (n : ℕ) (i : Fin n) : 0 ≤ reachPRew n i :=
  (zpow_pos (by norm_num) _).le

private theorem reachPCost_nonneg (n : ℕ) (i : Fin n) : 0 ≤ reachPCost n i :=
  (zpow_pos (by norm_num) _).le

private theorem reachPDelta_nonneg (n j : ℕ) : 0 ≤ reachPDelta n j :=
  (zpow_pos (by norm_num) _).le

/-- Raw transition MDP for Section 4 (`reachability.tex:110-166`) with `0* = .inr false` and
`1* = .inr true`, replacing every positive reward by `g_4`, every negative reward by `g_5`, and
routing `.inl .sink` to `1*` w.p. `3/8` (`0*` w.p. `5/8`). -/
@[expose] noncomputable def reachRawMDP (n : ℕ) (hn : 8 ≤ n) :
    AbsorbingMDP (ReachState n) (ReachAction n) ℝ where
  sinks := {.inr false, .inr true}
  prob s a s' :=
    match s with
    | .inr _ => 0
    | .inl .sink =>
      (if s' = .inr true then (3 / 8 : ℝ) else 0) +
        (if s' = .inr false then (5 / 8 : ℝ) else 0)
    | .inl (.w i) =>
      if h : i.val < n then
        match (cast (by simp [h]) a : Option { j : Fin n // i.val ≤ j.val }) with
        | none => if s' = .inl .sink then 1 else 0
        | some j => if s' = .inl (fullBitEntry j.1) then 1 else 0
      else if s' = .inl .sink then 1 else 0
    | .inl (.bMinus i) =>
      (if s' = .inr false then reachPCost n i.1 else 0) +
        (if s' = .inl (.b i.1) then 1 - reachPCost n i.1 else 0)
    | .inl (.bPlus i) =>
      (if s' = .inr true then reachPRew n i.1 else 0) +
        (if s' = .inl (.d i.1.succ) then 1 - reachPRew n i.1 else 0)
    | .inl (.c i) =>
      if h : i.val < n then
        match (cast (by simp [h]) a : Bool) with
        | false => if s' = .inl (.w ⟨i.val + 1, by omega⟩) then 1 else 0
        | true =>
          (if s' = .inr false then reachPEps n else 0) +
            (if s' = .inl (fullBitEntry ⟨i.val, h⟩) then 1 - reachPEps n else 0)
      else
        (if s' = .inr false then reachPEps n else 0) +
          (if s' = .inl .sink then 1 - reachPEps n else 0)
    | .inl (.d i) =>
      if h : i.val < n then
        match (cast (by simp [h]) a : Bool) with
        | false => if s' = .inl (.w ⟨i.val + 1, by omega⟩) then 1 else 0
        | true =>
          (if s' = .inr false then reachPEps n else 0) +
            (if s' = .inl (.c i) then 1 - reachPEps n else 0)
      else
        (if s' = .inr false then reachPEps n else 0) +
          (if s' = .inl (.c i) then 1 - reachPEps n else 0)
    | .inl (.b i) =>
      if h : 0 < i.val then
        match (cast (by simp [h]) a : Option (Fin (fullGadgetCount i.val + 1))) with
        | none =>
          (if s' = .inl (.bPlus ⟨i, h⟩) then reachPAlpha n else 0) +
            (if s' = .inl (.b i) then 1 - reachPAlpha n else 0)
        | some j =>
          if j.val = 0 then if s' = .inl (.w 0) then 1 else 0
          else
            (if s' = .inl (.b i) then 1 - reachPJump j.val else 0) +
              (if s' = .inl (.b ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩) then
                reachPJump j.val * (1 - reachPDelta n j.val) else 0) +
              (if s' = .inr true then reachPJump j.val * reachPDelta n j.val else 0)
      else
        match (cast (by simp [h]) a : Bool) with
        | false => if s' = .inl (.w ⟨1, by omega⟩) then 1 else 0
        | true =>
          (if s' = .inr true then reachPRew n i else 0) +
            (if s' = .inl (.d ⟨1, by omega⟩) then 1 - reachPRew n i else 0)
  reward _ _ := 0
  prob_nonneg s a s' := by
    cases s with
    | inr _ => exact le_rfl
    | inl fs =>
      cases fs with
      | sink => dsimp only; apply add_nonneg <;> split_ifs <;> norm_num
      | bMinus i =>
        dsimp only; apply add_nonneg <;> split_ifs
        · dsimp [reachPCost]; exact (zpow_pos (by norm_num) _).le
        · exact le_rfl
        · linarith [reachPCost_lt_one hn i.1]
        · exact le_rfl
      | bPlus i =>
        dsimp only; apply add_nonneg <;> split_ifs
        · dsimp [reachPRew]; exact (zpow_pos (by norm_num) _).le
        · exact le_rfl
        · linarith [reachPRew_lt_one hn i.1]
        · exact le_rfl
      | w i =>
        dsimp only; by_cases h : i.val < n
        · simp only [h, ↓reduceDIte]
          generalize (cast (by simp [h]) a :
            Option { j : Fin n // i.val ≤ j.val }) = act
          cases act <;> dsimp only <;> split_ifs <;> norm_num
        · simp only [h, ↓reduceDIte]; split_ifs <;> norm_num
      | c i | d i =>
        dsimp only; by_cases h : i.val < n
        · simp only [h, ↓reduceDIte]
          generalize (cast (by simp [h]) a : Bool) = act
          cases act
          · dsimp only; split_ifs <;> norm_num
          · dsimp only; apply add_nonneg <;> split_ifs
            · dsimp [reachPEps]; positivity
            · exact le_rfl
            · linarith [reachPEps_lt_one hn]
            · exact le_rfl
        · simp only [h, ↓reduceDIte]; apply add_nonneg <;> split_ifs
          · dsimp [reachPEps]; positivity
          · exact le_rfl
          · linarith [reachPEps_lt_one hn]
          · exact le_rfl
      | b i =>
        dsimp only; by_cases h : 0 < i.val
        · simp only [h, ↓reduceDIte]
          generalize (cast (by simp [h]) a :
            Option (Fin (fullGadgetCount i.val + 1))) = act
          cases act with
          | none =>
            dsimp only; apply add_nonneg <;> split_ifs
            · dsimp [reachPAlpha]; positivity
            · exact le_rfl
            · have : reachPAlpha n < 1 := by
                dsimp [reachPAlpha]; rw [inv_pow, inv_lt_one_iff₀]; right
                exact one_lt_pow₀ (by norm_num) (by omega)
              linarith
            · exact le_rfl
          | some j =>
            dsimp only; by_cases hj0 : j.val = 0
            · simp only [hj0, ↓reduceIte]; split_ifs <;> norm_num
            · simp only [hj0, ↓reduceIte]
              have hjp : 0 ≤ reachPJump j.val := by dsimp [reachPJump]; positivity
              have hj1 : reachPJump j.val ≤ 1 := by
                dsimp [reachPJump]; exact pow_le_one₀ (by norm_num) (by norm_num)
              have hdp : 0 ≤ reachPDelta n j.val := by
                dsimp [reachPDelta]; exact (zpow_pos (by norm_num) _).le
              have hd1 : reachPDelta n j.val ≤ 1 := (reachPDelta_lt_one hn (by
                have := j.isLt; have := fullGadgetCount_eq i.val; have := i.isLt; omega)).le
              apply add_nonneg
              · apply add_nonneg <;> split_ifs
                · linarith
                · exact le_rfl
                · exact mul_nonneg hjp (by linarith)
                · exact le_rfl
              · split_ifs
                · exact mul_nonneg hjp hdp
                · exact le_rfl
        · simp only [h, ↓reduceDIte]
          generalize (cast (by simp [h]) a : Bool) = act
          cases act
          · dsimp only; split_ifs <;> norm_num
          · dsimp only; apply add_nonneg <;> split_ifs
            · dsimp [reachPRew]; exact (zpow_pos (by norm_num) _).le
            · exact le_rfl
            · linarith [reachPRew_lt_one hn i]
            · exact le_rfl
  prob_sum s hs a := by
    cases s with
    | inr b => cases b <;> exact absurd (by simp) hs
    | inl fs =>
      cases fs with
      | sink =>
        dsimp only; rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; norm_num
      | bMinus _ | bPlus _ => dsimp only; rw [Finset.sum_add_distrib]; simp
      | w i =>
        dsimp only; by_cases h : i.val < n
        · simp only [h, ↓reduceDIte]
          generalize (cast (by simp [h]) a :
            Option { j : Fin n // i.val ≤ j.val }) = act
          cases act <;> simp
        · simp [h]
      | c i | d i =>
        dsimp only; by_cases h : i.val < n
        · simp only [h, ↓reduceDIte]
          generalize (cast (by simp [h]) a : Bool) = act
          cases act
          · simp
          · dsimp only; rw [Finset.sum_add_distrib]; simp
        · simp only [h, ↓reduceDIte]; rw [Finset.sum_add_distrib]; simp
      | b i =>
        dsimp only; by_cases h : 0 < i.val
        · simp only [h, ↓reduceDIte]
          generalize (cast (by simp [h]) a :
            Option (Fin (fullGadgetCount i.val + 1))) = act
          cases act with
          | none => dsimp only; rw [Finset.sum_add_distrib]; simp
          | some j =>
            dsimp only; by_cases hj0 : j.val = 0
            · simp [hj0]
            · simp only [hj0, ↓reduceIte]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
              simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        · simp only [h, ↓reduceDIte]
          generalize (cast (by simp [h]) a : Bool) = act
          cases act
          · simp
          · dsimp only; rw [Finset.sum_add_distrib]; simp
  prob_sink s hs _ _ := by
    rcases (by simpa using hs : s = .inr false ∨ s = .inr true) with rfl | rfl <;> rfl
  reward_sink _ _ _ := rfl

/-- Reachability-criterion MDP (`reachability.tex:160-169`): maximizes `Pr[reach 1*]`
(`(reachRawMDP n hn).withReachabilityReward (.inr true) 1`). -/
@[expose] noncomputable def reachMDP (n : ℕ) (hn : 8 ≤ n) :
    AbsorbingMDP (ReachState n) (ReachAction n) ℝ :=
  (reachRawMDP n hn).withReachabilityReward (.inr true) 1

@[simp] theorem reachMDP_sinks (n : ℕ) (hn : 8 ≤ n) :
    (reachMDP n hn).sinks = {.inr false, .inr true} := rfl
theorem reachMDP_prob_sink {n : ℕ} (hn : 8 ≤ n) (s' : ReachState n) :
    (reachMDP n hn).prob (.inl .sink) () s' =
      (if s' = .inr true then 3 / 8 else 0) + (if s' = .inr false then 5 / 8 else 0) := rfl
theorem reachMDP_prob_bMinus {n : ℕ} (hn : 8 ≤ n) (i : { i : Fin n // 0 < i.val })
    (s' : ReachState n) :
    (reachMDP n hn).prob (.inl (.bMinus i)) () s' =
      (if s' = .inr false then reachPCost n i.1 else 0) +
        (if s' = .inl (.b i.1) then 1 - reachPCost n i.1 else 0) := rfl
theorem reachMDP_prob_bPlus {n : ℕ} (hn : 8 ≤ n) (i : { i : Fin n // 0 < i.val })
    (s' : ReachState n) :
    (reachMDP n hn).prob (.inl (.bPlus i)) () s' =
      (if s' = .inr true then reachPRew n i.1 else 0) +
        (if s' = .inl (.d i.1.succ) then 1 - reachPRew n i.1 else 0) := rfl
theorem reachMDP_prob_w_none {n : ℕ} (hn : 8 ≤ n) (i : Fin n) (s' : ReachState n) :
    (reachMDP n hn).prob (.inl (.w i.castSucc)) (mkFullWAct i none) s' =
      if s' = .inl .sink then 1 else 0 := by
  simp only [reachMDP, AbsorbingMDP.withReachabilityReward_prob, reachRawMDP,
    Fin.val_castSucc, i.isLt, ↓reduceDIte]
  rw [cast_mkFullWAct]
theorem reachMDP_prob_w_some {n : ℕ} (hn : 8 ≤ n) (i : Fin n)
    (ℓ : { j : Fin n // i.val ≤ j.val }) (s' : ReachState n) :
    (reachMDP n hn).prob (.inl (.w i.castSucc)) (mkFullWAct i (some ℓ)) s' =
      if s' = .inl (fullBitEntry ℓ.1) then 1 else 0 := by
  simp only [reachMDP, AbsorbingMDP.withReachabilityReward_prob, reachRawMDP,
    Fin.val_castSucc, i.isLt, ↓reduceDIte]
  rw [cast_mkFullWAct]
theorem reachMDP_prob_w_last {n : ℕ} (hn : 8 ≤ n) {i : Fin (n + 1)} (hi : ¬i.val < n)
    (a : FullAction n (.w i)) (s' : ReachState n) :
    (reachMDP n hn).prob (.inl (.w i)) a s' = if s' = .inl .sink then 1 else 0 := by
  simp [reachMDP, reachRawMDP, hi]
theorem reachMDP_prob_c_false {n : ℕ} (hn : 8 ≤ n) (i : Fin n) (s' : ReachState n) :
    (reachMDP n hn).prob (.inl (.c i.castSucc)) (mkFullCAct i false) s' =
      if s' = .inl (.w i.succ) then 1 else 0 := by
  simp only [reachMDP, AbsorbingMDP.withReachabilityReward_prob, reachRawMDP,
    Fin.val_castSucc, i.isLt, ↓reduceDIte]
  rw [cast_mkFullCAct]; rfl
theorem reachMDP_prob_c_true {n : ℕ} (hn : 8 ≤ n) (i : Fin n) (s' : ReachState n) :
    (reachMDP n hn).prob (.inl (.c i.castSucc)) (mkFullCAct i true) s' =
      (if s' = .inr false then reachPEps n else 0) +
        (if s' = .inl (fullBitEntry i) then 1 - reachPEps n else 0) := by
  simp only [reachMDP, AbsorbingMDP.withReachabilityReward_prob, reachRawMDP,
    Fin.val_castSucc, i.isLt, ↓reduceDIte]
  rw [cast_mkFullCAct]
theorem reachMDP_prob_c_last {n : ℕ} (hn : 8 ≤ n) {i : Fin (n + 1)} (hi : ¬i.val < n)
    (a : FullAction n (.c i)) (s' : ReachState n) :
    (reachMDP n hn).prob (.inl (.c i)) a s' =
      (if s' = .inr false then reachPEps n else 0) +
        (if s' = .inl .sink then 1 - reachPEps n else 0) := by
  simp [reachMDP, reachRawMDP, hi]
theorem reachMDP_prob_d_false {n : ℕ} (hn : 8 ≤ n) (i : Fin n) (s' : ReachState n) :
    (reachMDP n hn).prob (.inl (.d i.castSucc)) (mkFullDAct i false) s' =
      if s' = .inl (.w i.succ) then 1 else 0 := by
  simp only [reachMDP, AbsorbingMDP.withReachabilityReward_prob, reachRawMDP,
    Fin.val_castSucc, i.isLt, ↓reduceDIte]
  rw [cast_mkFullDAct]; rfl
theorem reachMDP_prob_d_true {n : ℕ} (hn : 8 ≤ n) (i : Fin n) (s' : ReachState n) :
    (reachMDP n hn).prob (.inl (.d i.castSucc)) (mkFullDAct i true) s' =
      (if s' = .inr false then reachPEps n else 0) +
        (if s' = .inl (.c i.castSucc) then 1 - reachPEps n else 0) := by
  simp only [reachMDP, AbsorbingMDP.withReachabilityReward_prob, reachRawMDP,
    Fin.val_castSucc, i.isLt, ↓reduceDIte]
  rw [cast_mkFullDAct]
theorem reachMDP_prob_d_last {n : ℕ} (hn : 8 ≤ n) {i : Fin (n + 1)} (hi : ¬i.val < n)
    (a : FullAction n (.d i)) (s' : ReachState n) :
    (reachMDP n hn).prob (.inl (.d i)) a s' =
      (if s' = .inr false then reachPEps n else 0) +
        (if s' = .inl (.c i) then 1 - reachPEps n else 0) := by
  simp [reachMDP, reachRawMDP, hi]
theorem reachMDP_prob_b_none {n : ℕ} (hn : 8 ≤ n) (i : Fin n) (hi : 0 < i.val)
    (s' : ReachState n) :
    (reachMDP n hn).prob (.inl (.b i)) (mkFullBAct i hi none) s' =
      (if s' = .inl (.bPlus ⟨i, hi⟩) then reachPAlpha n else 0) +
        (if s' = .inl (.b i) then 1 - reachPAlpha n else 0) := by
  simp only [reachMDP, AbsorbingMDP.withReachabilityReward_prob, reachRawMDP, hi, ↓reduceDIte]
  rw [cast_mkFullBAct]
theorem reachMDP_prob_b_zero {n : ℕ} (hn : 8 ≤ n) (i : Fin n) (hi : 0 < i.val)
    (s' : ReachState n) :
    (reachMDP n hn).prob (.inl (.b i)) (mkFullBAct i hi (some 0)) s' =
      if s' = .inl (.w 0) then 1 else 0 := by
  simp only [reachMDP, AbsorbingMDP.withReachabilityReward_prob, reachRawMDP, hi, ↓reduceDIte]
  rw [cast_mkFullBAct]; simp
theorem reachMDP_prob_b_pos {n : ℕ} (hn : 8 ≤ n) (i : Fin n) (hi : 0 < i.val)
    {j : Fin (fullGadgetCount i.val + 1)} (hj : j.val ≠ 0) (s' : ReachState n) :
    (reachMDP n hn).prob (.inl (.b i)) (mkFullBAct i hi (some j)) s' =
      (if s' = .inl (.b i) then 1 - reachPJump j.val else 0) +
        (if s' = .inl (.b ⟨0, by omega⟩) then
          reachPJump j.val * (1 - reachPDelta n j.val) else 0) +
        (if s' = .inr true then reachPJump j.val * reachPDelta n j.val else 0) := by
  simp only [reachMDP, AbsorbingMDP.withReachabilityReward_prob, reachRawMDP, hi, ↓reduceDIte]
  rw [cast_mkFullBAct]; dsimp only; simp only [hj, ↓reduceIte]
theorem reachMDP_prob_b0_false {n : ℕ} (hn : 8 ≤ n) (s' : ReachState n) :
    (reachMDP n hn).prob (.inl (.b ⟨0, by omega⟩)) (mkFullB0Act (by omega) false) s' =
      if s' = .inl (.w ⟨1, by omega⟩) then 1 else 0 := by
  simp only [reachMDP, AbsorbingMDP.withReachabilityReward_prob, reachRawMDP, lt_irrefl,
    ↓reduceDIte]
  rw [cast_mkFullB0Act]
theorem reachMDP_prob_b0_true {n : ℕ} (hn : 8 ≤ n) (s' : ReachState n) :
    (reachMDP n hn).prob (.inl (.b ⟨0, by omega⟩)) (mkFullB0Act (by omega) true) s' =
      (if s' = .inr true then reachPRew n ⟨0, by omega⟩ else 0) +
        (if s' = .inl (.d ⟨1, by omega⟩) then 1 - reachPRew n ⟨0, by omega⟩ else 0) := by
  simp only [reachMDP, AbsorbingMDP.withReachabilityReward_prob, reachRawMDP, lt_irrefl,
    ↓reduceDIte]
  rw [cast_mkFullB0Act]

private theorem reachMDP_reward_eq {n : ℕ} (hn : 8 ≤ n) (s : FullState n) (a : FullAction n s) :
    (reachMDP n hn).reward (.inl s) a = (reachMDP n hn).prob (.inl s) a (.inr true) := by
  simp [reachMDP, reachRawMDP]
theorem reachMDP_reward_sink {n : ℕ} (hn : 8 ≤ n) :
    (reachMDP n hn).reward (.inl .sink) () = 3 / 8 := by simp [reachMDP, reachRawMDP]
theorem reachMDP_reward_bMinus {n : ℕ} (hn : 8 ≤ n) (i : { i : Fin n // 0 < i.val }) :
    (reachMDP n hn).reward (.inl (.bMinus i)) () = 0 := by simp [reachMDP, reachRawMDP]
theorem reachMDP_reward_bPlus {n : ℕ} (hn : 8 ≤ n) (i : { i : Fin n // 0 < i.val }) :
    (reachMDP n hn).reward (.inl (.bPlus i)) () = reachPRew n i.1 := by
  simp [reachMDP, reachRawMDP]
theorem reachMDP_reward_w {n : ℕ} (hn : 8 ≤ n) (i : Fin (n + 1)) (a : FullAction n (.w i)) :
    (reachMDP n hn).reward (.inl (.w i)) a = 0 := by
  rw [reachMDP_reward_eq]
  by_cases h : i.val < n
  · rcases (show ∃ ii : Fin n, i = ii.castSucc from ⟨⟨i.val, h⟩, Fin.ext rfl⟩) with ⟨ii, rfl⟩
    obtain ⟨x, rfl⟩ := exists_eq_mkFullWAct ii a
    cases x with
    | none => simp [reachMDP_prob_w_none]
    | some ℓ => simp [reachMDP_prob_w_some]
  · simp [reachMDP_prob_w_last hn h]
theorem reachMDP_reward_c {n : ℕ} (hn : 8 ≤ n) (i : Fin (n + 1)) (a : FullAction n (.c i)) :
    (reachMDP n hn).reward (.inl (.c i)) a = 0 := by
  rw [reachMDP_reward_eq]
  by_cases h : i.val < n
  · rcases (show ∃ ii : Fin n, i = ii.castSucc from ⟨⟨i.val, h⟩, Fin.ext rfl⟩) with ⟨ii, rfl⟩
    obtain ⟨x, rfl⟩ := exists_eq_mkFullCAct ii a
    cases x with
    | false => simp [reachMDP_prob_c_false]
    | true => simp [reachMDP_prob_c_true]
  · simp [reachMDP_prob_c_last hn h]
theorem reachMDP_reward_d {n : ℕ} (hn : 8 ≤ n) (i : Fin (n + 1)) (a : FullAction n (.d i)) :
    (reachMDP n hn).reward (.inl (.d i)) a = 0 := by
  rw [reachMDP_reward_eq]
  by_cases h : i.val < n
  · rcases (show ∃ ii : Fin n, i = ii.castSucc from ⟨⟨i.val, h⟩, Fin.ext rfl⟩) with ⟨ii, rfl⟩
    obtain ⟨x, rfl⟩ := exists_eq_mkFullDAct ii a
    cases x with
    | false => simp [reachMDP_prob_d_false]
    | true => simp [reachMDP_prob_d_true]
  · simp [reachMDP_prob_d_last hn h]
theorem reachMDP_reward_b_none {n : ℕ} (hn : 8 ≤ n) (i : Fin n) (hi : 0 < i.val) :
    (reachMDP n hn).reward (.inl (.b i)) (mkFullBAct i hi none) = 0 := by
  rw [reachMDP_reward_eq, reachMDP_prob_b_none]; simp
theorem reachMDP_reward_b_zero {n : ℕ} (hn : 8 ≤ n) (i : Fin n) (hi : 0 < i.val) :
    (reachMDP n hn).reward (.inl (.b i)) (mkFullBAct i hi (some 0)) = 0 := by
  rw [reachMDP_reward_eq, reachMDP_prob_b_zero]; simp
theorem reachMDP_reward_b_pos {n : ℕ} (hn : 8 ≤ n) (i : Fin n) (hi : 0 < i.val)
    {j : Fin (fullGadgetCount i.val + 1)} (hj : j.val ≠ 0) :
    (reachMDP n hn).reward (.inl (.b i)) (mkFullBAct i hi (some j)) =
      reachPJump j.val * reachPDelta n j.val := by
  rw [reachMDP_reward_eq, reachMDP_prob_b_pos hn i hi hj]; simp
theorem reachMDP_reward_b0_false {n : ℕ} (hn : 8 ≤ n) :
    (reachMDP n hn).reward (.inl (.b ⟨0, by omega⟩)) (mkFullB0Act (by omega) false) = 0 := by
  rw [reachMDP_reward_eq, reachMDP_prob_b0_false]; simp
theorem reachMDP_reward_b0_true {n : ℕ} (hn : 8 ≤ n) :
    (reachMDP n hn).reward (.inl (.b ⟨0, by omega⟩)) (mkFullB0Act (by omega) true) =
      reachPRew n ⟨0, by omega⟩ := by
  rw [reachMDP_reward_eq, reachMDP_prob_b0_true]; simp

private theorem dag_b_false_of_some {n : ℕ} {B' : Fin n → Bool}
    {πF : AbsorbingMDP.Policy (FullState n) (FullAction n)} {i : Fin n} {hi : 0 < i.val}
    {j : Fin (fullGadgetCount i.val + 1)}
    (hb : ∀ (i : Fin n) (hi : 0 < i.val), B' i = true → fullBAct πF i hi = none)
    (hact : fullBAct πF i hi = some j) : B' i = false := by
  by_contra hBt; have hBt' : B' i = true := by cases h : B' i <;> simp_all
  have hnone := hb i hi hBt'; rw [hact] at hnone; exact Option.some_ne_none _ hnone

private theorem dag_b0_false_of_false {n : ℕ} {B' : Fin n → Bool}
    {πF : AbsorbingMDP.Policy (FullState n) (FullAction n)} {hn0 : 0 < n}
    (hb0 : ∀ h0 : 0 < n, B' ⟨0, h0⟩ = true → fullB0Act h0 πF = true)
    (hact : fullB0Act hn0 πF = false) : B' ⟨0, hn0⟩ = false := by
  by_contra hBt; have hBt' : B' ⟨0, hn0⟩ = true := by cases h : B' ⟨0, hn0⟩ <;> simp_all
  have htrue := hb0 hn0 hBt'; rw [hact] at htrue; exact Bool.false_ne_true htrue

private theorem reach_totR_le {n : ℕ} (hn : 8 ≤ n) : ∑ j : Fin n, reachPRew n j ≤ 1 / 16 := by
  calc ∑ j : Fin n, reachPRew n j
      = ∑ j ∈ Finset.range n, (2 : ℝ) ^ ((4 * (j + 1) + 3 : ℤ) - 5 * (n : ℤ)) := by
        refine Finset.sum_bij (fun j _ ↦ j.val) (fun j _ ↦ Finset.mem_range.mpr j.isLt)
          (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ⟨⟨m, Finset.mem_range.mp hm⟩,
            Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    _ ≤ (8 / 15 : ℝ) * (2 : ℝ) ^ ((4 * (n + 1) : ℤ) - 5 * (n : ℤ)) := reach_sum_r_le n n
    _ ≤ (8 / 15 : ℝ) * (2 : ℝ) ^ (-4 : ℤ) :=
        mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num)
    _ ≤ 1 / 16 := by norm_num

/-- Properness of any DAG-respecting policy on `reachMDP`. -/
theorem reachMDP_isProper_of_dag {n : ℕ} (hn : 8 ≤ n)
    (π : AbsorbingMDP.Policy (ReachState n) (ReachAction n))
    (B' : Fin n → Bool)
    (hw : ∀ i : Fin n, ∀ ℓ,
      fullWAct (projFullPolicy Sum.inl (fun _ ↦ Equiv.refl _) π) i = some ℓ → B' ℓ.1 = true)
    (hc : ∀ i : Fin n,
      fullCAct (projFullPolicy Sum.inl (fun _ ↦ Equiv.refl _) π) i = true → B' i = true)
    (hb0 : ∀ h0 : 0 < n, B' ⟨0, h0⟩ = true →
      fullB0Act h0 (projFullPolicy Sum.inl (fun _ ↦ Equiv.refl _) π) = true)
    (hb : ∀ (i : Fin n) (hi : 0 < i.val), B' i = true →
      fullBAct (projFullPolicy Sum.inl (fun _ ↦ Equiv.refl _) π) i hi = none) :
    (reachMDP n hn).IsProper π := by
  let πF := projFullPolicy Sum.inl (fun _ ↦ Equiv.refl _) π
  let rk : ReachState n → ℕ
    | .inr _ => 0
    | .inl .sink => 1
    | .inl (.c i) => if i.val < n then 10 * (n - i.val) + 3 else 2
    | .inl (.d i) => if i.val < n then 10 * (n - i.val) + 4 else 3
    | .inl (.w i) => if i.val < n then 10 * (n - i.val) + 10 else 2
    | .inl (.bPlus i) => 10 * (n - i.1.val) - 4
    | .inl (.b i) =>
      if B' i then 10 * (n - i.val) + 1 else if i.val = 0 then 10 * n + 11 else 10 * n + 16
    | .inl (.bMinus i) => if B' i.1 then 10 * (n - i.1.val) + 2 else 10 * n + 17
  refine (reachMDP n hn).isProper_of_rank π rk fun s hs ↦ ?_
  cases s with
  | inr b => cases b <;> exact absurd (by simp [reachMDP, reachRawMDP]) hs
  | inl fs =>
    cases fs with
    | sink =>
      refine ⟨.inr true, ?_, .inl (by simp [reachMDP, reachRawMDP])⟩
      simp [reachMDP, reachRawMDP]
    | bMinus i =>
      refine ⟨.inl (.b i.1), ?_, .inr ?_⟩
      · simp [reachMDP, reachRawMDP]; linarith [reachPCost_lt_one hn i.1]
      · simp only [rk, show i.1.val ≠ 0 by have := i.2; omega, ↓reduceIte]; split_ifs <;> omega
    | bPlus i =>
      refine ⟨.inl (.d i.1.succ), ?_, .inr ?_⟩
      · simp [reachMDP, reachRawMDP]; linarith [reachPRew_lt_one hn i.1]
      · simp only [rk, Fin.val_succ]; split_ifs <;> have := i.1.isLt <;> omega
    | w i =>
      by_cases hi : i.val < n
      · let ii : Fin n := ⟨i.val, hi⟩
        have hieq : i = ii.castSucc := Fin.ext rfl
        rw [hieq]
        cases hact : fullWAct πF ii with
        | none =>
          refine ⟨.inl .sink, ?_, .inr (by dsimp [rk]; simp)⟩
          have h1 : π (.inl (.w ii.castSucc)) = mkFullWAct ii none := by
            rw [← hact]; exact (fullWAct_mk πF ii).symm
          rw [h1, reachMDP_prob_w_none]; norm_num
        | some ℓ =>
          refine ⟨.inl (fullBitEntry ℓ.1), ?_, .inr ?_⟩
          · have h1 : π (.inl (.w ii.castSucc)) = mkFullWAct ii (some ℓ) := by
              rw [← hact]; exact (fullWAct_mk πF ii).symm
            rw [h1, reachMDP_prob_w_some]; norm_num
          · have hBℓ := hw ii ℓ hact
            have _hle : ii.val ≤ ℓ.1.val := ℓ.2; have := ℓ.1.isLt
            by_cases hℓ0 : 0 < ℓ.1.val
            · rw [fullBitEntry_of_pos hℓ0]
              dsimp only [rk]; simp only [hBℓ, ↓reduceIte, Fin.val_castSucc, ii.isLt]; omega
            · rw [fullBitEntry_of_zero (by omega)]
              dsimp only [rk]; simp only [hBℓ, ↓reduceIte, Fin.val_castSucc, ii.isLt]; omega
      · refine ⟨.inl .sink, ?_, .inr (by dsimp [rk]; simp [hi])⟩
        rw [reachMDP_prob_w_last hn hi]; norm_num
    | c i =>
      by_cases hi : i.val < n
      · let ii : Fin n := ⟨i.val, hi⟩
        have hieq : i = ii.castSucc := Fin.ext rfl
        rw [hieq]
        cases hact : fullCAct πF ii with
        | false =>
          refine ⟨.inl (.w ii.succ), ?_, .inr ?_⟩
          · have h1 : π (.inl (.c ii.castSucc)) = mkFullCAct ii false := by
              rw [← hact]; exact (fullCAct_mk πF ii).symm
            rw [h1, reachMDP_prob_c_false]; norm_num
          · dsimp only [rk]; simp only [ii.isLt, ↓reduceIte, Fin.val_succ, Fin.val_castSucc]
            split_ifs <;> omega
        | true =>
          refine ⟨.inl (fullBitEntry ii), ?_, .inr ?_⟩
          · have h1 : π (.inl (.c ii.castSucc)) = mkFullCAct ii true := by
              rw [← hact]; exact (fullCAct_mk πF ii).symm
            rw [h1, reachMDP_prob_c_true]; simp; linarith [reachPEps_lt_one hn]
          · have hBi := hc ii hact
            by_cases hii : 0 < ii.val
            · rw [fullBitEntry_of_pos hii]
              dsimp only [rk]; simp only [hBi, ↓reduceIte, Fin.val_castSucc, ii.isLt]; omega
            · rw [fullBitEntry_of_zero (by omega)]
              dsimp only [rk]; simp only [hBi, ↓reduceIte, Fin.val_castSucc, ii.isLt]; omega
      · refine ⟨.inl .sink, ?_, .inr (by dsimp [rk]; simp [hi])⟩
        rw [reachMDP_prob_c_last hn hi]; simp; linarith [reachPEps_lt_one hn]
    | d i =>
      by_cases hi : i.val < n
      · let ii : Fin n := ⟨i.val, hi⟩
        have hieq : i = ii.castSucc := Fin.ext rfl
        rw [hieq]
        cases hact : fullDAct πF ii with
        | false =>
          refine ⟨.inl (.w ii.succ), ?_, .inr ?_⟩
          · have h1 : π (.inl (.d ii.castSucc)) = mkFullDAct ii false := by
              rw [← hact]; exact (fullDAct_mk πF ii).symm
            rw [h1, reachMDP_prob_d_false]; norm_num
          · dsimp only [rk]; simp only [ii.isLt, ↓reduceIte, Fin.val_succ, Fin.val_castSucc]
            split_ifs <;> omega
        | true =>
          refine ⟨.inl (.c ii.castSucc), ?_, .inr ?_⟩
          · have h1 : π (.inl (.d ii.castSucc)) = mkFullDAct ii true := by
              rw [← hact]; exact (fullDAct_mk πF ii).symm
            rw [h1, reachMDP_prob_d_true]; simp; linarith [reachPEps_lt_one hn]
          · dsimp only [rk]; simp only [ii.isLt, ↓reduceIte, Fin.val_castSucc]; omega
      · refine ⟨.inl (.c i), ?_, .inr (by dsimp [rk]; simp [hi])⟩
        rw [reachMDP_prob_d_last hn hi]; simp; linarith [reachPEps_lt_one hn]
    | b i =>
      by_cases hi : 0 < i.val
      · cases hact : fullBAct πF i hi with
        | none =>
          refine ⟨.inl (.bPlus ⟨i, hi⟩), ?_, .inr ?_⟩
          · have h1 : π (.inl (.b i)) = mkFullBAct i hi none := by
              rw [← hact]; exact (fullBAct_mk πF i hi).symm
            rw [h1, reachMDP_prob_b_none]; have hne : FullState.bPlus ⟨i, hi⟩ ≠ .b i := by simp
            simpa [hne] using (by dsimp [reachPAlpha]; positivity : (0 : ℝ) < reachPAlpha n)
          · simp only [rk, show i.val ≠ 0 by omega, ↓reduceIte]
            split_ifs <;> have := i.isLt <;> omega
        | some j =>
          have hBf : B' i = false := dag_b_false_of_some hb hact
          by_cases hj0 : j.val = 0
          · have hjz : j = 0 := Fin.ext hj0
            refine ⟨.inl (.w 0), ?_, .inr ?_⟩
            · have h1 : π (.inl (.b i)) = mkFullBAct i hi (some 0) := by
                rw [← hjz, ← hact]; exact (fullBAct_mk πF i hi).symm
              rw [h1, reachMDP_prob_b_zero]; norm_num
            · simp only [rk, hBf, Bool.false_eq_true, ↓reduceIte, show i.val ≠ 0 by omega,
                Fin.val_zero, show 0 < n by omega]; omega
          · have hn0 : 0 < n := by omega
            refine ⟨.inl (.b ⟨0, hn0⟩), ?_, .inr ?_⟩
            · have h1 : π (.inl (.b i)) = mkFullBAct i hi (some j) := by
                rw [← hact]; exact (fullBAct_mk πF i hi).symm
              rw [h1, reachMDP_prob_b_pos hn i hi hj0]
              have hne : FullState.b ⟨0, hn0⟩ ≠ .b i := by
                intro h; have := Fin.ext_iff.mp (FullState.b.inj h); dsimp at this; omega
              simpa [hne] using
                mul_pos (by dsimp [reachPJump]; positivity : (0 : ℝ) < reachPJump j.val)
                  (by linarith [reachPDelta_lt_one hn (j := j.val) (by
                    have := j.isLt; have := fullGadgetCount_eq i.val; have := i.isLt; omega)])
            · simp only [rk, hBf, Bool.false_eq_true, ↓reduceIte, show i.val ≠ 0 by omega]
              split_ifs <;> omega
      · have hn0 : 0 < n := by omega
        have hi_eq : i = ⟨0, hn0⟩ := Fin.ext (by simp; omega)
        subst hi_eq
        cases hact : fullB0Act hn0 πF with
        | false =>
          have hBf : B' ⟨0, hn0⟩ = false := dag_b0_false_of_false hb0 hact
          refine ⟨.inl (.w ⟨1, by omega⟩), ?_, .inr ?_⟩
          · have h1 : π (.inl (.b ⟨0, hn0⟩)) = mkFullB0Act hn0 false := by
              rw [← hact]; exact (fullB0Act_mk hn0 πF).symm
            rw [h1, reachMDP_prob_b0_false]; norm_num
          · dsimp only [rk]; simp only [hBf, Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> omega
        | true =>
          refine ⟨.inl (.d ⟨1, by omega⟩), ?_, .inr ?_⟩
          · have h1 : π (.inl (.b ⟨0, hn0⟩)) = mkFullB0Act hn0 true := by
              rw [← hact]; exact (fullB0Act_mk hn0 πF).symm
            rw [h1, reachMDP_prob_b0_true]; simp; linarith [reachPRew_lt_one hn ⟨0, hn0⟩]
          · dsimp only [rk]; split_ifs <;> omega

/-- Upper bound `val ≤ 1/2` for `reachMDP_val_mem_Icc_of_dag`, factored into a separate theorem
for clean heartbeat budgets. -/
private theorem reachMDP_val_le_half {n : ℕ} (hn : 8 ≤ n)
    (π : AbsorbingMDP.Policy (ReachState n) (ReachAction n))
    (B' : Fin n → Bool)
    (hw : ∀ i : Fin n, ∀ ℓ,
      fullWAct (projFullPolicy Sum.inl (fun _ ↦ Equiv.refl _) π) i = some ℓ → B' ℓ.1 = true)
    (hc : ∀ i : Fin n,
      fullCAct (projFullPolicy Sum.inl (fun _ ↦ Equiv.refl _) π) i = true → B' i = true)
    (hb0 : ∀ h0 : 0 < n, B' ⟨0, h0⟩ = true →
      fullB0Act h0 (projFullPolicy Sum.inl (fun _ ↦ Equiv.refl _) π) = true)
    (hb : ∀ (i : Fin n) (hi : 0 < i.val), B' i = true →
      fullBAct (projFullPolicy Sum.inl (fun _ ↦ Equiv.refl _) π) i hi = none)
    (hb0_conv : ∀ h0 : 0 < n,
      fullB0Act h0 (projFullPolicy Sum.inl (fun _ ↦ Equiv.refl _) π) = true → B' ⟨0, h0⟩ = true)
    (hb_conv : ∀ (i : Fin n) (hi : 0 < i.val),
      fullBAct (projFullPolicy Sum.inl (fun _ ↦ Equiv.refl _) π) i hi = none → B' i = true) :
    ∀ s : FullState n, (reachMDP n hn).val π (.inl s) ≤ 1 / 2 := by
  have hπ := reachMDP_isProper_of_dag hn π B' hw hc hb0 hb
  let πF := projFullPolicy Sum.inl (fun _ ↦ Equiv.refl _) π
  let sumR : ℕ → ℝ := fun k ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val ∧ B' j = true), reachPRew n j
  have htotR : ∑ j : Fin n, reachPRew n j ≤ 1 / 16 := reach_totR_le hn
  have hsumR_tot : sumR 0 ≤ (1 / 16 : ℝ) :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ ↦ reachPRew_nonneg n j)) htotR
  have hsumR_mono : ∀ k₁ k₂, k₁ ≤ k₂ → sumR k₂ ≤ sumR k₁ := fun k₁ k₂ hk ↦
    Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact ⟨by omega, hj.2⟩)
      (fun j _ _ ↦ reachPRew_nonneg n j)
  have hsumR_split : ∀ k : Fin n, B' k = true → sumR k.val = reachPRew n k + sumR (k.val + 1) := by
    intro k hBk
    have hfilt : Finset.univ.filter (fun j : Fin n ↦ k.val ≤ j.val ∧ B' j = true) =
        insert k (Finset.univ.filter (fun j : Fin n ↦ k.val + 1 ≤ j.val ∧ B' j = true)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; constructor
      · rintro ⟨hle, hBj⟩; rcases eq_or_lt_of_le hle with h | hlt
        · exact .inl h.symm
        · exact .inr ⟨by omega, hBj⟩
      · rintro (h | ⟨hle, hBj⟩)
        · have : j = k := Fin.ext h; subst this; exact ⟨le_rfl, hBk⟩
        · exact ⟨by omega, hBj⟩
    have hnm : k ∉ Finset.univ.filter (fun j : Fin n ↦ k.val + 1 ≤ j.val ∧ B' j = true) := by simp
    dsimp only [sumR]; rw [hfilt, Finset.sum_insert hnm]
  have hDelta_le : reachPDelta n (6 * n + 3) ≤ 1 / 16 := by
    dsimp [reachPDelta]
    calc (2 : ℝ) ^ ((2 * (6 * n + 3) + 1 : ℤ) - 200 * (n : ℤ))
        ≤ (2 : ℝ) ^ (-4 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 / 16 := by norm_num
  -- Upper bound `vHi`: `val ≤ 1/2` via `ge_val_of_bellman_ge`.
  let potR : FullState n → ℝ
    | .sink => 0
    | .w i => if i.val < n then sumR i.val else 0
    | .c i => if i.val < n then sumR i.val else 0
    | .d i => if i.val < n then sumR i.val else 0
    | .bPlus i => reachPRew n i.1 + sumR (i.1.val + 1)
    | .bMinus i => if B' i.1 then sumR i.1.val else sumR 0 + reachPDelta n (6 * n + 3)
    | .b i => if B' i then sumR i.val else if i.val = 0 then sumR 1 else
        sumR 0 + reachPDelta n (6 * n + 3)
  let vHi : ReachState n → ℝ
    | .inr _ => 0
    | .inl s => 3 / 8 + potR s
  have hpotR_nn : ∀ s, 0 ≤ potR s := fun s ↦ by
    cases s with
    | sink => exact le_rfl
    | w i | c i | d i =>
      dsimp only [potR]; split_ifs
      · exact Finset.sum_nonneg fun j _ ↦ reachPRew_nonneg n j
      · exact le_rfl
    | bPlus i =>
      dsimp only [potR]; refine add_nonneg (reachPRew_nonneg n i.1)
        (Finset.sum_nonneg fun j _ ↦ reachPRew_nonneg n j)
    | bMinus i =>
      dsimp only [potR]; split_ifs
      · exact Finset.sum_nonneg fun j _ ↦ reachPRew_nonneg n j
      · exact add_nonneg (Finset.sum_nonneg fun j _ ↦ reachPRew_nonneg n j)
          (reachPDelta_nonneg n _)
    | b i =>
      dsimp only [potR]; split_ifs
      · exact Finset.sum_nonneg fun j _ ↦ reachPRew_nonneg n j
      · exact Finset.sum_nonneg fun j _ ↦ reachPRew_nonneg n j
      · exact add_nonneg (Finset.sum_nonneg fun j _ ↦ reachPRew_nonneg n j)
          (reachPDelta_nonneg n _)
  have hpotR_le : ∀ s, potR s ≤ 1 / 8 := fun s ↦ by
    have hRle : ∀ k, sumR k ≤ 1 / 16 := fun k ↦
      le_trans (hsumR_mono 0 k (Nat.zero_le _)) hsumR_tot
    cases s with
    | sink => dsimp [potR]; norm_num
    | w i | c i | d i => dsimp only [potR]; split_ifs <;> linarith [hRle i.val]
    | bPlus i =>
      dsimp only [potR]
      have hr1 : reachPRew n i.1 ≤ 1 / 32 := by
        dsimp [reachPRew]
        calc (2 : ℝ) ^ ((4 * (i.1.val + 1) + 3 : ℤ) - 5 * (n : ℤ))
            ≤ (2 : ℝ) ^ (-5 : ℤ) :=
              zpow_le_zpow_right₀ (by norm_num) (by have := i.1.isLt; omega)
          _ = 1 / 32 := by norm_num
      linarith [hRle (i.1.val + 1)]
    | bMinus i => dsimp only [potR]; split_ifs <;> linarith [hRle i.1.val, hRle 0, hDelta_le]
    | b i => dsimp only [potR]; split_ifs <;> linarith [hRle i.val, hRle 1, hRle 0, hDelta_le]
  have hvHi_le : ∀ s, (reachMDP n hn).val π s ≤ vHi s := by
    refine hπ.ge_val_of_bellman_ge fun s ↦ ?_
    cases s with
    | inr b => cases b <;> simp [reachMDP, reachRawMDP, vHi]
    | inl fs =>
      cases fs with
      | sink =>
        have hpi : π (.inl .sink) = () := rfl
        simp [reachMDP, reachRawMDP, hpi, vHi, potR]
      | bMinus i =>
        have hpi : π (.inl (.bMinus i)) = () := rfl
        have hrew : (reachMDP n hn).reward (.inl (.bMinus i)) () = 0 := by
          simp [reachMDP, reachRawMDP]
        have hprob : ∀ s', (reachMDP n hn).prob (.inl (.bMinus i)) () s' =
            (if s' = .inr false then reachPCost n i.1 else 0) +
              (if s' = .inl (.b i.1) then 1 - reachPCost n i.1 else 0) := fun _ ↦ rfl
        rw [hpi, hrew, zero_add]
        simp only [hprob, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, vHi, mul_zero, zero_add]
        have hpc : 0 ≤ reachPCost n i.1 := reachPCost_nonneg n i.1
        have hpot_eq : potR (.b i.1) = potR (.bMinus i) := by
          dsimp only [potR]; simp [show i.1.val ≠ 0 by have := i.2; omega]
        rw [hpot_eq]; nlinarith [hpotR_nn (.bMinus i)]
      | bPlus i =>
        have hpi : π (.inl (.bPlus i)) = () := rfl
        have hrew : (reachMDP n hn).reward (.inl (.bPlus i)) () = reachPRew n i.1 := by
          simp [reachMDP, reachRawMDP]
        have hprob : ∀ s', (reachMDP n hn).prob (.inl (.bPlus i)) () s' =
            (if s' = .inr true then reachPRew n i.1 else 0) +
              (if s' = .inl (.d i.1.succ) then 1 - reachPRew n i.1 else 0) := fun _ ↦ rfl
        rw [hpi, hrew]
        simp only [hprob, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, vHi, mul_zero, zero_add]
        have hpd : potR (.d i.1.succ) = sumR (i.1.val + 1) := by
          dsimp only [potR, Fin.val_succ]; split_ifs with h1
          · rfl
          · symm; exact Finset.sum_eq_zero fun j hj ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; have := j.isLt; omega
        rw [hpd]; dsimp only [potR]
        have hpr : 0 ≤ reachPRew n i.1 := reachPRew_nonneg n i.1
        have hsr : 0 ≤ sumR (i.1.val + 1) := Finset.sum_nonneg fun j _ ↦ reachPRew_nonneg n j
        nlinarith
      | w i =>
        by_cases hi : i.val < n
        · let ii : Fin n := ⟨i.val, hi⟩
          have hieq : i = ii.castSucc := Fin.ext rfl
          rw [hieq]
          cases hact : fullWAct πF ii with
          | none =>
            have h1 : π (.inl (.w ii.castSucc)) = mkFullWAct ii none := by
              rw [← hact]; exact (fullWAct_mk πF ii).symm
            rw [h1, reachMDP_reward_w, zero_add]
            simpa [reachMDP_prob_w_none, vHi, potR] using
              Finset.sum_nonneg fun j _ ↦ reachPRew_nonneg n j
          | some ℓ =>
            have h1 : π (.inl (.w ii.castSucc)) = mkFullWAct ii (some ℓ) := by
              rw [← hact]; exact (fullWAct_mk πF ii).symm
            rw [h1, reachMDP_reward_w, zero_add]
            simp only [reachMDP_prob_w_some, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte, vHi]
            have hBℓ := hw ii ℓ hact
            have hpot : potR (fullBitEntry ℓ.1) = sumR ℓ.1.val := by
              by_cases hℓ0 : 0 < ℓ.1.val
              · rw [fullBitEntry_of_pos hℓ0]; simp [potR, hBℓ]
              · rw [fullBitEntry_of_zero (by omega)]; simp [potR, hBℓ]
            rw [hpot]; dsimp only [potR]; simp only [Fin.val_castSucc, ii.isLt, ↓reduceIte]
            linarith [hsumR_mono ii.val ℓ.1.val ℓ.2]
        · rw [reachMDP_reward_w, zero_add]; simp [reachMDP_prob_w_last hn hi, vHi, potR, hi]
      | c i =>
        by_cases hi : i.val < n
        · let ii : Fin n := ⟨i.val, hi⟩
          have hieq : i = ii.castSucc := Fin.ext rfl
          rw [hieq]
          cases hact : fullCAct πF ii with
          | false =>
            have h1 : π (.inl (.c ii.castSucc)) = mkFullCAct ii false := by
              rw [← hact]; exact (fullCAct_mk πF ii).symm
            rw [h1, reachMDP_reward_c, zero_add]
            simp only [reachMDP_prob_c_false, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte, vHi]
            dsimp only [potR]; simp only [Fin.val_castSucc, Fin.val_succ, ii.isLt, ↓reduceIte]
            split_ifs with h1
            · linarith [hsumR_mono ii.val (ii.val + 1) (by omega)]
            · linarith [Finset.sum_nonneg (s := Finset.univ.filter
                (fun j : Fin n ↦ ii.val ≤ j.val ∧ B' j = true))
                (fun j _ ↦ reachPRew_nonneg n j)]
          | true =>
            have h1 : π (.inl (.c ii.castSucc)) = mkFullCAct ii true := by
              rw [← hact]; exact (fullCAct_mk πF ii).symm
            rw [h1, reachMDP_reward_c, zero_add]
            simp only [reachMDP_prob_c_true, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, vHi, mul_zero, zero_add]
            have hBii := hc ii hact
            have hpot : potR (fullBitEntry ii) = sumR ii.val := by
              by_cases hii : 0 < ii.val
              · rw [fullBitEntry_of_pos hii]; simp [potR, hBii]
              · rw [fullBitEntry_of_zero (by omega)]; simp [potR, hBii]
            rw [hpot]; dsimp only [potR]; simp only [Fin.val_castSucc, ii.isLt, ↓reduceIte]
            have hpe : 0 ≤ reachPEps n := by dsimp [reachPEps]; positivity
            have hsr : 0 ≤ sumR ii.val := Finset.sum_nonneg fun j _ ↦ reachPRew_nonneg n j
            nlinarith
        · rw [reachMDP_reward_c, zero_add]
          simp only [reachMDP_prob_c_last hn hi, add_mul, Finset.sum_add_distrib, ite_mul,
            zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, vHi, mul_zero, zero_add,
            potR, hi]
          have hpe : 0 ≤ reachPEps n := by dsimp [reachPEps]; positivity
          nlinarith
      | d i =>
        by_cases hi : i.val < n
        · let ii : Fin n := ⟨i.val, hi⟩
          have hieq : i = ii.castSucc := Fin.ext rfl
          rw [hieq]
          cases hact : fullDAct πF ii with
          | false =>
            have h1 : π (.inl (.d ii.castSucc)) = mkFullDAct ii false := by
              rw [← hact]; exact (fullDAct_mk πF ii).symm
            rw [h1, reachMDP_reward_d, zero_add]
            simp only [reachMDP_prob_d_false, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte, vHi]
            dsimp only [potR]; simp only [Fin.val_castSucc, Fin.val_succ, ii.isLt, ↓reduceIte]
            split_ifs with h1
            · linarith [hsumR_mono ii.val (ii.val + 1) (by omega)]
            · linarith [Finset.sum_nonneg (s := Finset.univ.filter
                (fun j : Fin n ↦ ii.val ≤ j.val ∧ B' j = true))
                (fun j _ ↦ reachPRew_nonneg n j)]
          | true =>
            have h1 : π (.inl (.d ii.castSucc)) = mkFullDAct ii true := by
              rw [← hact]; exact (fullDAct_mk πF ii).symm
            rw [h1, reachMDP_reward_d, zero_add]
            simp only [reachMDP_prob_d_true, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, vHi, mul_zero, zero_add]
            dsimp only [potR]; simp only [Fin.val_castSucc, ii.isLt, ↓reduceIte]
            have hpe : 0 ≤ reachPEps n := by dsimp [reachPEps]; positivity
            have hsr : 0 ≤ sumR ii.val := Finset.sum_nonneg fun j _ ↦ reachPRew_nonneg n j
            nlinarith
        · rw [reachMDP_reward_d, zero_add]
          simp only [reachMDP_prob_d_last hn hi, add_mul, Finset.sum_add_distrib, ite_mul,
            zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, vHi, mul_zero, zero_add,
            potR, hi]
          have hpe : 0 ≤ reachPEps n := by dsimp [reachPEps]; positivity
          nlinarith
      | b i =>
        by_cases hi : 0 < i.val
        · cases hact : fullBAct πF i hi with
          | none =>
            have hBi := hb_conv i hi hact
            have h1 : π (.inl (.b i)) = mkFullBAct i hi none := by
              rw [← hact]; exact (fullBAct_mk πF i hi).symm
            rw [h1, reachMDP_reward_b_none, zero_add]
            simp only [reachMDP_prob_b_none, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, vHi]
            have _hpa : 0 ≤ reachPAlpha n := by dsimp [reachPAlpha]; positivity
            have hpot_eq : potR (.bPlus ⟨i, hi⟩) = potR (.b i) := by
              dsimp only [potR]; simp only [hBi, ↓reduceIte]; rw [hsumR_split i hBi]
            rw [hpot_eq]; nlinarith
          | some j =>
            have hBf : B' i = false := dag_b_false_of_some hb hact
            by_cases hj0 : j.val = 0
            · have hjz : j = 0 := Fin.ext hj0
              have h1 : π (.inl (.b i)) = mkFullBAct i hi (some 0) := by
                rw [← hjz, ← hact]; exact (fullBAct_mk πF i hi).symm
              rw [h1, reachMDP_reward_b_zero, zero_add]
              simp only [reachMDP_prob_b_zero, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
                Finset.mem_univ, ↓reduceIte, vHi]
              dsimp only [potR]; simp only [hBf, Bool.false_eq_true, ↓reduceIte,
                show i.val ≠ 0 by omega, Fin.val_zero, show 0 < n by omega]
              linarith [reachPDelta_nonneg n (6 * n + 3)]
            · have h1 : π (.inl (.b i)) = mkFullBAct i hi (some j) := by
                rw [← hact]; exact (fullBAct_mk πF i hi).symm
              rw [h1, reachMDP_reward_b_pos hn i hi hj0]
              simp only [reachMDP_prob_b_pos hn i hi hj0, add_mul, Finset.sum_add_distrib, ite_mul,
                zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, vHi, mul_zero, add_zero]
              have hjp : 0 ≤ reachPJump j.val := by dsimp [reachPJump]; positivity
              have hdp : 0 ≤ reachPDelta n j.val := reachPDelta_nonneg n j.val
              have hd1 : reachPDelta n j.val ≤ 1 := (reachPDelta_lt_one hn (j := j.val) (by
                have := j.isLt; have := fullGadgetCount_eq i.val; have := i.isLt; omega)).le
              have hd_le : reachPDelta n j.val ≤ reachPDelta n (6 * n + 3) := by
                dsimp [reachPDelta]
                exact zpow_le_zpow_right₀ (by norm_num) (by
                  have := j.isLt; have := fullGadgetCount_eq i.val; have := i.isLt; omega)
              have hpot0 : potR (.b ⟨0, by omega⟩) ≤ sumR 0 := by
                dsimp only [potR]; split_ifs
                · exact le_rfl
                · exact hsumR_mono 0 1 (by omega)
                · omega
              have hpot_i : potR (.b i) = sumR 0 + reachPDelta n (6 * n + 3) := by
                dsimp only [potR]; simp [hBf, show i.val ≠ 0 by omega]
              rw [hpot_i]
              have hsr0 : 0 ≤ sumR 0 := Finset.sum_nonneg fun j _ ↦ reachPRew_nonneg n j
              have hs1 : (1 - reachPDelta n j.val) * (3 / 8 + potR (.b ⟨0, by omega⟩)) ≤
                  (1 - reachPDelta n j.val) * (3 / 8 + sumR 0) :=
                mul_le_mul_of_nonneg_left (by linarith) (by linarith)
              have hs2 : reachPDelta n j.val + (1 - reachPDelta n j.val) * (3 / 8 + sumR 0) ≤
                  3 / 8 + sumR 0 + reachPDelta n (6 * n + 3) := by nlinarith
              have hs3 := mul_le_mul_of_nonneg_left (show reachPDelta n j.val +
                (1 - reachPDelta n j.val) * (3 / 8 + potR (.b ⟨0, by omega⟩)) ≤
                3 / 8 + sumR 0 + reachPDelta n (6 * n + 3) by linarith) hjp
              linarith
        · have hn0 : 0 < n := by omega
          have hi_eq : i = ⟨0, hn0⟩ := Fin.ext (by simp; omega)
          subst hi_eq
          cases hact : fullB0Act hn0 πF with
          | false =>
            have hBf : B' ⟨0, hn0⟩ = false := dag_b0_false_of_false hb0 hact
            have h1 : π (.inl (.b ⟨0, hn0⟩)) = mkFullB0Act hn0 false := by
              rw [← hact]; exact (fullB0Act_mk hn0 πF).symm
            rw [h1, reachMDP_reward_b0_false, zero_add]
            simp only [reachMDP_prob_b0_false, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte, vHi]
            dsimp only [potR]
            simp only [hBf, Bool.false_eq_true, ↓reduceIte, show (1 : ℕ) < n by omega]
            exact le_rfl
          | true =>
            have hB0 := hb0_conv hn0 hact
            have h1 : π (.inl (.b ⟨0, hn0⟩)) = mkFullB0Act hn0 true := by
              rw [← hact]; exact (fullB0Act_mk hn0 πF).symm
            rw [h1, reachMDP_reward_b0_true]
            simp only [reachMDP_prob_b0_true, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, vHi, mul_zero, zero_add]
            have hpr : 0 ≤ reachPRew n ⟨0, hn0⟩ := reachPRew_nonneg n ⟨0, hn0⟩
            have hsr : 0 ≤ sumR 1 := Finset.sum_nonneg fun j _ ↦ reachPRew_nonneg n j
            dsimp only [potR]; simp only [show (1 : ℕ) < n by omega, hB0, ↓reduceIte]
            rw [hsumR_split ⟨0, hn0⟩ hB0]; nlinarith
  intro s
  have hv := hvHi_le (.inl s); dsimp only [vHi] at hv
  linarith [hpotR_le s]

/-- Lower bound `1/4 ≤ val` for `reachMDP_val_mem_Icc_of_dag`, factored into a separate theorem
for clean heartbeat budgets. -/
private theorem reachMDP_quarter_le_val {n : ℕ} (hn : 8 ≤ n)
    (π : AbsorbingMDP.Policy (ReachState n) (ReachAction n))
    (B' : Fin n → Bool)
    (hw : ∀ i : Fin n, ∀ ℓ,
      fullWAct (projFullPolicy Sum.inl (fun _ ↦ Equiv.refl _) π) i = some ℓ → B' ℓ.1 = true)
    (hc : ∀ i : Fin n,
      fullCAct (projFullPolicy Sum.inl (fun _ ↦ Equiv.refl _) π) i = true → B' i = true)
    (hb0 : ∀ h0 : 0 < n, B' ⟨0, h0⟩ = true →
      fullB0Act h0 (projFullPolicy Sum.inl (fun _ ↦ Equiv.refl _) π) = true)
    (hb : ∀ (i : Fin n) (hi : 0 < i.val), B' i = true →
      fullBAct (projFullPolicy Sum.inl (fun _ ↦ Equiv.refl _) π) i hi = none)
    (hb0_conv : ∀ h0 : 0 < n,
      fullB0Act h0 (projFullPolicy Sum.inl (fun _ ↦ Equiv.refl _) π) = true → B' ⟨0, h0⟩ = true)
    (hb_conv : ∀ (i : Fin n) (hi : 0 < i.val),
      fullBAct (projFullPolicy Sum.inl (fun _ ↦ Equiv.refl _) π) i hi = none → B' i = true) :
    ∀ s : FullState n, (1 / 4 : ℝ) ≤ (reachMDP n hn).val π (.inl s) := by
  have hπ := reachMDP_isProper_of_dag hn π B' hw hc hb0 hb
  let πF := projFullPolicy Sum.inl (fun _ ↦ Equiv.refl _) π
  let sumC : ℕ → ℝ := fun k ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val), reachPCost n j
  have htotR : ∑ j : Fin n, reachPRew n j ≤ 1 / 16 := reach_totR_le hn
  have hsumC_tot : sumC 0 + 2 * ((n + 1 : ℕ) : ℝ) * reachPEps n ≤ (1 / 16 : ℝ) := by
    have hC1 : sumC 0 ≤ 1 / 32 := by
      calc sumC 0
          = (1 / 2 : ℝ) * ∑ j : Fin n, reachPRew n j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr (by ext j; simp) fun j _ ↦ ?_
            dsimp [reachPCost, reachPRew]
            rw [show (4 * (j.val + 1) + 3 : ℤ) - 5 * (n : ℤ) =
              ((4 * (j.val + 1) + 2 : ℤ) - 5 * (n : ℤ)) + 1 by omega,
              zpow_add₀ (by norm_num)]; norm_num; ring
        _ ≤ (1 / 2 : ℝ) * (1 / 16) := by linarith
        _ = 1 / 32 := by norm_num
    have hE1 : 2 * ((n + 1 : ℕ) : ℝ) * reachPEps n ≤ 1 / 32 := by
      dsimp [reachPEps]
      have h2n : (4 * ((n + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (50 * n) := by
        have hnat : 4 * (n + 1) ≤ 2 ^ (50 * n) := by
          have := Nat.lt_two_pow_self (n := 50 * n); omega
        exact_mod_cast hnat
      have hpow : (2 : ℝ) ^ (50 * n) * (2 : ℝ)⁻¹ ^ (100 * n) = (2 : ℝ)⁻¹ ^ (50 * n) := by
        rw [show 100 * n = 50 * n + 50 * n by omega, pow_add, inv_pow,
          ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      have hle : (2 : ℝ)⁻¹ ^ (50 * n) ≤ (2 : ℝ)⁻¹ ^ 5 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hmul : 2 * ((n + 1 : ℕ) : ℝ) * (2 * (2 : ℝ)⁻¹ ^ (100 * n)) =
          (4 * ((n + 1 : ℕ) : ℝ)) * (2 : ℝ)⁻¹ ^ (100 * n) := by ring
      rw [hmul]
      calc (4 * ((n + 1 : ℕ) : ℝ)) * (2 : ℝ)⁻¹ ^ (100 * n)
          ≤ (2 : ℝ) ^ (50 * n) * (2 : ℝ)⁻¹ ^ (100 * n) :=
            mul_le_mul_of_nonneg_right h2n (by positivity)
        _ = (2 : ℝ)⁻¹ ^ (50 * n) := hpow
        _ ≤ (2 : ℝ)⁻¹ ^ 5 := hle
        _ = 1 / 32 := by norm_num
    linarith
  have hsumC_mono : ∀ k₁ k₂, k₁ ≤ k₂ → sumC k₂ ≤ sumC k₁ := fun k₁ k₂ hk ↦
    Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega)
      (fun j _ _ ↦ reachPCost_nonneg n j)
  have hsumC_split : ∀ k : Fin n, sumC k.val = reachPCost n k + sumC (k.val + 1) := by
    intro k
    have hfilt : Finset.univ.filter (fun j : Fin n ↦ k.val ≤ j.val) =
        insert k (Finset.univ.filter (fun j : Fin n ↦ k.val + 1 ≤ j.val)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnm : k ∉ Finset.univ.filter (fun j : Fin n ↦ k.val + 1 ≤ j.val) := by simp
    dsimp only [sumC]; rw [hfilt, Finset.sum_insert hnm]
  have hsumC_n : sumC n = 0 := Finset.sum_eq_zero fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; have := j.isLt; omega
  let potC : FullState n → ℝ
    | .sink => 0
    | .w i => if i.val < n then sumC i.val + 2 * ((n - i.val + 1 : ℕ) : ℝ) * reachPEps n else 0
    | .c i => if i.val < n then sumC i.val + ((2 * (n - i.val) + 1 : ℕ) : ℝ) * reachPEps n
        else reachPEps n
    | .d i => if i.val < n then sumC i.val + ((2 * (n - i.val) + 2 : ℕ) : ℝ) * reachPEps n
        else 2 * reachPEps n
    | .bPlus i => sumC (i.1.val + 1) + ((2 * (n - i.1.val) : ℕ) : ℝ) * reachPEps n
    | .b i =>
      if B' i then sumC (i.val + 1) + ((2 * (n - i.val) : ℕ) : ℝ) * reachPEps n
      else sumC 0 + 2 * ((n + 1 : ℕ) : ℝ) * reachPEps n
    | .bMinus i =>
      if B' i.1 then
        reachPCost n i.1 + sumC (i.1.val + 1) + ((2 * (n - i.1.val) : ℕ) : ℝ) * reachPEps n
      else reachPCost n i.1 + sumC 0 + 2 * ((n + 1 : ℕ) : ℝ) * reachPEps n
  let vLo : ReachState n → ℝ
    | .inr _ => 0
    | .inl s => 3 / 8 - potC s
  have hpotC_nn : ∀ s, 0 ≤ potC s := fun s ↦ by
    have hCnn : ∀ k, 0 ≤ sumC k := fun _ ↦ Finset.sum_nonneg fun j _ ↦ reachPCost_nonneg n j
    have hpe : 0 ≤ reachPEps n := by dsimp [reachPEps]; positivity
    cases s with
    | sink => exact le_rfl
    | w i | c i | d i =>
      dsimp only [potC]; split_ifs
      · exact add_nonneg (hCnn _) (mul_nonneg (by positivity) hpe)
      · first | exact le_rfl | exact hpe | exact mul_nonneg (by norm_num) hpe
    | bPlus i =>
      dsimp only [potC]; exact add_nonneg (hCnn _) (mul_nonneg (by positivity) hpe)
    | b i =>
      dsimp only [potC]; split_ifs <;> exact add_nonneg (hCnn _) (mul_nonneg (by positivity) hpe)
    | bMinus i =>
      dsimp only [potC]; have hpc : 0 ≤ reachPCost n i.1 := reachPCost_nonneg n i.1
      split_ifs <;> exact add_nonneg (add_nonneg hpc (hCnn _)) (mul_nonneg (by positivity) hpe)
  have hpotC_le : ∀ s, potC s ≤ 1 / 8 := fun s ↦ by
    have hpe : 0 ≤ reachPEps n := by dsimp [reachPEps]; positivity
    have hCle : ∀ k, sumC k ≤ sumC 0 := fun k ↦ hsumC_mono 0 k (Nat.zero_le _)
    have hC0 : 0 ≤ sumC 0 := Finset.sum_nonneg fun j _ ↦ reachPCost_nonneg n j
    cases s with
    | sink => dsimp [potC]; norm_num
    | w i =>
      dsimp only [potC]; split_ifs with h
      · have h1 : ((n - i.val + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
        nlinarith [hCle i.val, hsumC_tot]
      · norm_num
    | c i =>
      dsimp only [potC]; split_ifs with h
      · have h1 : ((2 * (n - i.val) + 1 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 2 * (n - i.val) + 1 ≤ 2 * (n + 1) by omega)
        nlinarith [hCle i.val, hsumC_tot]
      · have h1 : (1 : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 1 ≤ 2 * (n + 1) by omega)
        nlinarith [hsumC_tot]
    | d i =>
      dsimp only [potC]; split_ifs with h
      · have h1 : ((2 * (n - i.val) + 2 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 2 * (n - i.val) + 2 ≤ 2 * (n + 1) by omega)
        nlinarith [hCle i.val, hsumC_tot]
      · have h1 : (2 : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 2 ≤ 2 * (n + 1) by omega)
        nlinarith [hsumC_tot]
    | bPlus i =>
      dsimp only [potC]
      have h1 : ((2 * (n - i.1.val) : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * (n - i.1.val) ≤ 2 * (n + 1) by omega)
      nlinarith [hCle (i.1.val + 1), hsumC_tot]
    | b i =>
      dsimp only [potC]; split_ifs
      · have h1 : ((2 * (n - i.val) : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 2 * (n - i.val) ≤ 2 * (n + 1) by omega)
        nlinarith [hCle (i.val + 1), hsumC_tot]
      · linarith [hsumC_tot]
    | bMinus i =>
      dsimp only [potC]
      have hpc : reachPCost n i.1 ≤ 1 / 32 := by
        dsimp [reachPCost]
        calc (2 : ℝ) ^ ((4 * (i.1.val + 1) + 2 : ℤ) - 5 * (n : ℤ))
            ≤ (2 : ℝ) ^ (-5 : ℤ) :=
              zpow_le_zpow_right₀ (by norm_num) (by have := i.1.isLt; omega)
          _ = 1 / 32 := by norm_num
      split_ifs
      · have h1 : ((2 * (n - i.1.val) : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 2 * (n - i.1.val) ≤ 2 * (n + 1) by omega)
        nlinarith [hCle (i.1.val + 1), hsumC_tot]
      · linarith [hsumC_tot]
  have hvLo_le : ∀ s, vLo s ≤ (reachMDP n hn).val π s := by
    refine hπ.val_le_of_bellman_le fun s ↦ ?_
    have hpe : 0 ≤ reachPEps n := by dsimp [reachPEps]; positivity
    cases s with
    | inr b => cases b <;> simp [reachMDP, reachRawMDP, vLo]
    | inl fs =>
      cases fs with
      | sink =>
        have hpi : π (.inl .sink) = () := rfl
        simp [reachMDP, reachRawMDP, hpi, vLo, potC]
      | bMinus i =>
        have hpi : π (.inl (.bMinus i)) = () := rfl
        have hrew : (reachMDP n hn).reward (.inl (.bMinus i)) () = 0 := by
          simp [reachMDP, reachRawMDP]
        have hprob : ∀ s', (reachMDP n hn).prob (.inl (.bMinus i)) () s' =
            (if s' = .inr false then reachPCost n i.1 else 0) +
              (if s' = .inl (.b i.1) then 1 - reachPCost n i.1 else 0) := fun _ ↦ rfl
        rw [hpi, hrew, zero_add]
        simp only [hprob, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, vLo, mul_zero, zero_add]
        have hpc : 0 ≤ reachPCost n i.1 := reachPCost_nonneg n i.1
        have hpot_eq : potC (.bMinus i) = reachPCost n i.1 + potC (.b i.1) := by
          dsimp only [potC]; split_ifs <;> ring
        rw [hpot_eq]; nlinarith [hpotC_nn (.b i.1)]
      | bPlus i =>
        have hpi : π (.inl (.bPlus i)) = () := rfl
        have hrew : (reachMDP n hn).reward (.inl (.bPlus i)) () = reachPRew n i.1 := by
          simp [reachMDP, reachRawMDP]
        have hprob : ∀ s', (reachMDP n hn).prob (.inl (.bPlus i)) () s' =
            (if s' = .inr true then reachPRew n i.1 else 0) +
              (if s' = .inl (.d i.1.succ) then 1 - reachPRew n i.1 else 0) := fun _ ↦ rfl
        rw [hpi, hrew]
        simp only [hprob, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, vLo, mul_zero, zero_add]
        have hpd : potC (.d i.1.succ) = potC (.bPlus i) := by
          dsimp only [potC, Fin.val_succ]; split_ifs with h1
          · have : 2 * (n - (i.1.val + 1)) + 2 = 2 * (n - i.1.val) := by omega
            rw [this]
          · have hni : i.1.val + 1 = n := by have := i.1.isLt; omega
            rw [hni, hsumC_n, show 2 * (n - i.1.val) = 2 by omega]; push_cast; ring
        rw [hpd]
        have hpr : 0 ≤ reachPRew n i.1 := reachPRew_nonneg n i.1
        nlinarith [hpotC_nn (.bPlus i)]
      | w i =>
        by_cases hi : i.val < n
        · let ii : Fin n := ⟨i.val, hi⟩
          have hieq : i = ii.castSucc := Fin.ext rfl
          rw [hieq]
          cases hact : fullWAct πF ii with
          | none =>
            have h1 : π (.inl (.w ii.castSucc)) = mkFullWAct ii none := by
              rw [← hact]; exact (fullWAct_mk πF ii).symm
            rw [h1, reachMDP_reward_w, zero_add]
            simp only [reachMDP_prob_w_none, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte, vLo, potC, sub_zero]
            have := hpotC_nn (.w ii.castSucc)
            dsimp only [potC] at this; simp only [Fin.val_castSucc, ii.isLt, ↓reduceIte] at this ⊢
            linarith
          | some ℓ =>
            have h1 : π (.inl (.w ii.castSucc)) = mkFullWAct ii (some ℓ) := by
              rw [← hact]; exact (fullWAct_mk πF ii).symm
            rw [h1, reachMDP_reward_w, zero_add]
            simp only [reachMDP_prob_w_some, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte, vLo]
            have hBℓ := hw ii ℓ hact
            have hpot : potC (fullBitEntry ℓ.1) ≤ potC (.w ii.castSucc) := by
              have hle : ii.val ≤ ℓ.1.val := ℓ.2
              by_cases hℓ0 : 0 < ℓ.1.val
              · rw [fullBitEntry_of_pos hℓ0]
                dsimp only [potC]; simp only [hBℓ, Fin.val_castSucc, ii.isLt, ↓reduceIte]
                rw [← hsumC_split ℓ.1]
                have h2 : ((2 * (n - ℓ.1.val) : ℕ) : ℝ) ≤ 2 * ((n - ii.val + 1 : ℕ) : ℝ) := by
                  exact_mod_cast (show 2 * (n - ℓ.1.val) ≤ 2 * (n - ii.val + 1) by omega)
                nlinarith [hsumC_mono ii.val ℓ.1.val hle]
              · rw [fullBitEntry_of_zero (by omega)]
                dsimp only [potC]; simp only [hBℓ, Fin.val_castSucc, ii.isLt, ↓reduceIte]
                have h2 : ((2 * (n - ℓ.1.val) : ℕ) : ℝ) ≤ 2 * ((n - ii.val + 1 : ℕ) : ℝ) := by
                  exact_mod_cast (show 2 * (n - ℓ.1.val) ≤ 2 * (n - ii.val + 1) by omega)
                nlinarith [hsumC_mono ii.val (ℓ.1.val + 1) (by omega)]
            linarith
        · rw [reachMDP_reward_w, zero_add]; simp [reachMDP_prob_w_last hn hi, vLo, potC, hi]
      | c i =>
        by_cases hi : i.val < n
        · let ii : Fin n := ⟨i.val, hi⟩
          have hieq : i = ii.castSucc := Fin.ext rfl
          rw [hieq]
          cases hact : fullCAct πF ii with
          | false =>
            have h1 : π (.inl (.c ii.castSucc)) = mkFullCAct ii false := by
              rw [← hact]; exact (fullCAct_mk πF ii).symm
            rw [h1, reachMDP_reward_c, zero_add]
            simp only [reachMDP_prob_c_false, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte, vLo]
            dsimp only [potC]; simp only [Fin.val_castSucc, Fin.val_succ, ii.isLt, ↓reduceIte]
            split_ifs with h1
            · have h2 : 2 * ((n - (ii.val + 1) + 1 : ℕ) : ℝ) ≤
                  ((2 * (n - ii.val) + 1 : ℕ) : ℝ) := by
                exact_mod_cast (show 2 * (n - (ii.val + 1) + 1) ≤ 2 * (n - ii.val) + 1 by omega)
              nlinarith [hsumC_mono ii.val (ii.val + 1) (by omega)]
            · have := hpotC_nn (.c ii.castSucc)
              dsimp only [potC] at this; simp only [Fin.val_castSucc, ii.isLt, ↓reduceIte] at this
              linarith
          | true =>
            have h1 : π (.inl (.c ii.castSucc)) = mkFullCAct ii true := by
              rw [← hact]; exact (fullCAct_mk πF ii).symm
            rw [h1, reachMDP_reward_c, zero_add]
            simp only [reachMDP_prob_c_true, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, vLo, mul_zero, zero_add]
            have hBii := hc ii hact
            have hpot : potC (fullBitEntry ii) + reachPEps n ≤ potC (.c ii.castSucc) := by
              by_cases hi0 : 0 < ii.val
              · rw [fullBitEntry_of_pos hi0]
                dsimp only [potC]; simp only [hBii, Fin.val_castSucc, ii.isLt, ↓reduceIte]
                rw [← hsumC_split ii, Nat.cast_add, Nat.cast_one]; linarith
              · rw [fullBitEntry_of_zero (by omega)]
                dsimp only [potC]; simp only [hBii, Fin.val_castSucc, ii.isLt, ↓reduceIte]
                have h2 : sumC (ii.val + 1) ≤ sumC ii.val :=
                  hsumC_mono ii.val (ii.val + 1) (by omega)
                rw [Nat.cast_add, Nat.cast_one]; linarith
            nlinarith [hpotC_nn (fullBitEntry ii)]
        · rw [reachMDP_reward_c, zero_add]
          simp only [reachMDP_prob_c_last hn hi, add_mul, Finset.sum_add_distrib, ite_mul,
            zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, vLo, mul_zero, zero_add,
            potC, hi]
          nlinarith
      | d i =>
        by_cases hi : i.val < n
        · let ii : Fin n := ⟨i.val, hi⟩
          have hieq : i = ii.castSucc := Fin.ext rfl
          rw [hieq]
          cases hact : fullDAct πF ii with
          | false =>
            have h1 : π (.inl (.d ii.castSucc)) = mkFullDAct ii false := by
              rw [← hact]; exact (fullDAct_mk πF ii).symm
            rw [h1, reachMDP_reward_d, zero_add]
            simp only [reachMDP_prob_d_false, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte, vLo]
            dsimp only [potC]; simp only [Fin.val_castSucc, Fin.val_succ, ii.isLt, ↓reduceIte]
            split_ifs with h1
            · have h2 : 2 * ((n - (ii.val + 1) + 1 : ℕ) : ℝ) ≤
                  ((2 * (n - ii.val) + 2 : ℕ) : ℝ) := by
                exact_mod_cast (show 2 * (n - (ii.val + 1) + 1) ≤ 2 * (n - ii.val) + 2 by omega)
              nlinarith [hsumC_mono ii.val (ii.val + 1) (by omega)]
            · have := hpotC_nn (.d ii.castSucc)
              dsimp only [potC] at this; simp only [Fin.val_castSucc, ii.isLt, ↓reduceIte] at this
              linarith
          | true =>
            have h1 : π (.inl (.d ii.castSucc)) = mkFullDAct ii true := by
              rw [← hact]; exact (fullDAct_mk πF ii).symm
            rw [h1, reachMDP_reward_d, zero_add]
            simp only [reachMDP_prob_d_true, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, vLo, mul_zero, zero_add]
            dsimp only [potC]; simp only [Fin.val_castSucc, ii.isLt, ↓reduceIte]
            have hnn : 0 ≤ sumC ii.val + ((2 * (n - ii.val) + 1 : ℕ) : ℝ) * reachPEps n :=
              add_nonneg (Finset.sum_nonneg fun j _ ↦ reachPCost_nonneg n j)
                (mul_nonneg (by positivity) hpe)
            have hcast : ((2 * (n - ii.val) + 2 : ℕ) : ℝ) =
                ((2 * (n - ii.val) + 1 : ℕ) : ℝ) + 1 := by
              rw [show 2 * (n - ii.val) + 2 = (2 * (n - ii.val) + 1) + 1 by omega,
                Nat.cast_add, Nat.cast_one]
            rw [hcast]; nlinarith
        · rw [reachMDP_reward_d, zero_add]
          simp only [reachMDP_prob_d_last hn hi, add_mul, Finset.sum_add_distrib, ite_mul,
            zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, vLo, mul_zero, zero_add,
            potC, hi]
          nlinarith
      | b i =>
        by_cases hi : 0 < i.val
        · cases hact : fullBAct πF i hi with
          | none =>
            have hBi := hb_conv i hi hact
            have h1 : π (.inl (.b i)) = mkFullBAct i hi none := by
              rw [← hact]; exact (fullBAct_mk πF i hi).symm
            rw [h1, reachMDP_reward_b_none, zero_add]
            simp only [reachMDP_prob_b_none, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, vLo]
            have hpot_eq : potC (.bPlus ⟨i, hi⟩) = potC (.b i) := by
              dsimp only [potC]; simp only [hBi, ↓reduceIte]
            rw [hpot_eq]; linarith
          | some j =>
            have hBf : B' i = false := dag_b_false_of_some hb hact
            by_cases hj0 : j.val = 0
            · have hjz : j = 0 := Fin.ext hj0
              have h1 : π (.inl (.b i)) = mkFullBAct i hi (some 0) := by
                rw [← hjz, ← hact]; exact (fullBAct_mk πF i hi).symm
              rw [h1, reachMDP_reward_b_zero, zero_add]
              simp only [reachMDP_prob_b_zero, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
                Finset.mem_univ, ↓reduceIte, vLo]
              dsimp only [potC]
              simp only [hBf, Bool.false_eq_true, ↓reduceIte, Fin.val_zero, show 0 < n by omega,
                Nat.sub_zero]
              exact le_rfl
            · have h1 : π (.inl (.b i)) = mkFullBAct i hi (some j) := by
                rw [← hact]; exact (fullBAct_mk πF i hi).symm
              rw [h1, reachMDP_reward_b_pos hn i hi hj0]
              simp only [reachMDP_prob_b_pos hn i hi hj0, add_mul, Finset.sum_add_distrib, ite_mul,
                zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, vLo, mul_zero, add_zero]
              have hjp : 0 ≤ reachPJump j.val := by dsimp [reachPJump]; positivity
              have hdp : 0 ≤ reachPDelta n j.val := reachPDelta_nonneg n j.val
              have hd1 : reachPDelta n j.val ≤ 1 := (reachPDelta_lt_one hn (j := j.val) (by
                have := j.isLt; have := fullGadgetCount_eq i.val; have := i.isLt; omega)).le
              have hpot0 : potC (.b ⟨0, by omega⟩) ≤ potC (.b i) := by
                dsimp only [potC]; simp only [hBf, Bool.false_eq_true, ↓reduceIte]
                split_ifs
                · have h2 : ((2 * (n - 0) : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
                    exact_mod_cast (show 2 * (n - 0) ≤ 2 * (n + 1) by omega)
                  nlinarith [hsumC_mono 0 1 (by omega)]
                · exact le_rfl
              have hs1 : (1 - reachPDelta n j.val) * (3 / 8 - potC (.b i)) ≤
                  (1 - reachPDelta n j.val) * (3 / 8 - potC (.b ⟨0, by omega⟩)) :=
                mul_le_mul_of_nonneg_left (by linarith) (by linarith)
              have hs2 : 3 / 8 - potC (.b i) ≤
                  reachPDelta n j.val + (1 - reachPDelta n j.val) * (3 / 8 - potC (.b i)) := by
                nlinarith [hpotC_nn (.b i)]
              have hs3 := mul_le_mul_of_nonneg_left
                (show 3 / 8 - potC (.b i) ≤ reachPDelta n j.val +
                  (1 - reachPDelta n j.val) * (3 / 8 - potC (.b ⟨0, by omega⟩)) by linarith) hjp
              linarith
        · have hn0 : 0 < n := by omega
          have hi_eq : i = ⟨0, hn0⟩ := Fin.ext (by simp; omega)
          subst hi_eq
          cases hact : fullB0Act hn0 πF with
          | false =>
            have hBf : B' ⟨0, hn0⟩ = false := dag_b0_false_of_false hb0 hact
            have h1 : π (.inl (.b ⟨0, hn0⟩)) = mkFullB0Act hn0 false := by
              rw [← hact]; exact (fullB0Act_mk hn0 πF).symm
            rw [h1, reachMDP_reward_b0_false, zero_add]
            simp only [reachMDP_prob_b0_false, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte, vLo]
            dsimp only [potC]
            simp only [hBf, Bool.false_eq_true, ↓reduceIte, show (1 : ℕ) < n by omega]
            have h2 : 2 * ((n - 1 + 1 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
              exact_mod_cast (show 2 * (n - 1 + 1) ≤ 2 * (n + 1) by omega)
            nlinarith [hsumC_mono 0 1 (by omega)]
          | true =>
            have hB0 := hb0_conv hn0 hact
            have h1 : π (.inl (.b ⟨0, hn0⟩)) = mkFullB0Act hn0 true := by
              rw [← hact]; exact (fullB0Act_mk hn0 πF).symm
            rw [h1, reachMDP_reward_b0_true]
            simp only [reachMDP_prob_b0_true, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, vLo, mul_zero, zero_add]
            have hpr : 0 ≤ reachPRew n ⟨0, hn0⟩ := reachPRew_nonneg n ⟨0, hn0⟩
            have hpd : potC (.d ⟨1, by omega⟩) = potC (.b ⟨0, hn0⟩) := by
              dsimp only [potC]; simp only [show (1 : ℕ) < n by omega, hB0, ↓reduceIte]
              rw [show 2 * (n - 1) + 2 = 2 * (n - 0) by omega]
            rw [hpd]; nlinarith [hpotC_nn (.b ⟨0, hn0⟩)]
  intro s
  have hv := hvLo_le (.inl s); dsimp only [vLo] at hv
  linarith [hpotC_le s]

/-- **Non-circular value bounds `[1/4, 1/2]`** (`reachability.tex:98-117`) on every DAG-respecting
policy of `reachMDP` for `n ≥ 8`. -/
theorem reachMDP_val_mem_Icc_of_dag {n : ℕ} (hn : 8 ≤ n)
    (π : AbsorbingMDP.Policy (ReachState n) (ReachAction n))
    (B' : Fin n → Bool)
    (hw : ∀ i : Fin n, ∀ ℓ,
      fullWAct (projFullPolicy Sum.inl (fun _ ↦ Equiv.refl _) π) i = some ℓ → B' ℓ.1 = true)
    (hc : ∀ i : Fin n,
      fullCAct (projFullPolicy Sum.inl (fun _ ↦ Equiv.refl _) π) i = true → B' i = true)
    (hb0 : ∀ h0 : 0 < n, B' ⟨0, h0⟩ = true →
      fullB0Act h0 (projFullPolicy Sum.inl (fun _ ↦ Equiv.refl _) π) = true)
    (hb : ∀ (i : Fin n) (hi : 0 < i.val), B' i = true →
      fullBAct (projFullPolicy Sum.inl (fun _ ↦ Equiv.refl _) π) i hi = none)
    (hb0_conv : ∀ h0 : 0 < n,
      fullB0Act h0 (projFullPolicy Sum.inl (fun _ ↦ Equiv.refl _) π) = true → B' ⟨0, h0⟩ = true)
    (hb_conv : ∀ (i : Fin n) (hi : 0 < i.val),
      fullBAct (projFullPolicy Sum.inl (fun _ ↦ Equiv.refl _) π) i hi = none → B' i = true) :
    ∀ s : FullState n,
      (1 / 4 : ℝ) ≤ (reachMDP n hn).val π (.inl s) ∧
      (reachMDP n hn).val π (.inl s) ≤ 1 / 2 := fun s ↦
  ⟨reachMDP_quarter_le_val hn π B' hw hc hb0 hb hb0_conv hb_conv s,
   reachMDP_val_le_half hn π B' hw hc hb0 hb hb0_conv hb_conv s⟩

end Papers.arxiv_2212_00083
