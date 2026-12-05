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

public import Papers.arxiv_2212_00083.RobustParams
public import Papers.arxiv_2212_00083.Perturbation

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.3b: Robust MDP, Vertex Bounds, and Perturbed Properness (`arXiv:2212.00083`)

Formalizes the gadget-expanded robust MDP `robustMDP` from Section 3.3 (`greedy.tex:606-626,
762-779`), replacing every exponential reward/cost/probability in `fullMDP` with `g_2` and `g_3`
gadgets whose raw rewards and probabilities all lie in `[-2, 2]`:
* `RobustState n`, `RobustAction n`, `robustMDP n hn`, `robustAllZeroPolicy n`.
* `robustMDP_raw_bounds`: every raw reward lies in `[-2, 2]` and every probability in `[0, 1]`.
* `card_robustState_ge`, `card_robustState_le`: vertex-count bounds
  `3000 * n^2 ≤ N` (for `n ≥ 150`), `N ≤ 25 * n^3` (for `n ≥ 1500`), plus the Case-1 witness
  `card_robustState_gt_six_cube` (`6 * n^3 < N` for `n ≥ 4`, documenting `f(i) = 6i + 3` vs.
  the `n + 3` typo in `greedy.tex:768-778`).
* `robustMDP_pert_isProper_of_dag`: every DAG-respecting policy on ANY perturbed `M'` within
  `σ ≤ 1 / (3000 * n^2)` of `robustMDP n hn` is proper.
-/

public section

namespace Papers.arxiv_2212_00083

open PaperLib.Probability.Control

/-- Index of the `2n + 2` small-cost `g_3(100n)` gadgets (`c_i, d_i` for `i < n`,
`c_n, d_n`). -/
inductive RobustEpsId (n : ℕ) : Type
  | c (i : Fin n)
  | d (i : Fin n)
  | cTop
  | dTop
  deriving DecidableEq

/-- Equivalence certifying `Fintype (RobustEpsId n)` with cardinality `2 * n + 2`. -/
def robustEpsIdEquiv (n : ℕ) :
    RobustEpsId n ≃ (Fin n ⊕ Fin n) ⊕ (Unit ⊕ Unit) where
  toFun
    | .c i => .inl (.inl i)
    | .d i => .inl (.inr i)
    | .cTop => .inr (.inl ())
    | .dTop => .inr (.inr ())
  invFun
    | .inl (.inl i) => .c i
    | .inl (.inr i) => .d i
    | .inr (.inl ()) => .cTop
    | .inr (.inr ()) => .dTop
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with (i | i) | (⟨⟩ | ⟨⟩) <;> rfl

instance instFintypeRobustEpsId (n : ℕ) : Fintype (RobustEpsId n) :=
  Fintype.ofEquiv _ (robustEpsIdEquiv n).symm

/-- Target main state reached upon exiting `g_3` gadget `e`. -/
@[expose] def robustEpsTarget {n : ℕ} : RobustEpsId n → FullState n
  | .c i => fullBitEntry i
  | .d i => .c i.castSucc
  | .cTop => .sink
  | .dTop => .c (Fin.last n)

/-- State space of the Section 3.3 robust MDP (`greedy.tex:606-625`), containing the `6n + 2` main
states of `FullState n`, an entry state `.b0Plus` for `r(1)`'s `g_2` gadget, and internal states of
all `g_2` and `g_3` gadgets (`r`, `c`, `ε`, `p_j`, `δ_j`, `α`). -/
inductive RobustState (n : ℕ) : Type
  | main (s : FullState n)
  | b0Plus
  | rNode (i : Fin n) (idx : Fin (7 * i.val + 6))
  | cNode (i : { i : Fin n // 0 < i.val }) (idx : Fin (7 * i.1.val + 3))
  | epsNode (e : RobustEpsId n) (idx : Fin (100 * n))
  | epsExit (e : RobustEpsId n)
  | pNode (i : { i : Fin n // 0 < i.val })
      (j : { j : Fin (fullGadgetCount i.1.val + 1) // 0 < j.val })
      (idx : Fin (4 * j.1.val + 3))
  | deltaNode (i : { i : Fin n // 0 < i.val })
      (j : { j : Fin (fullGadgetCount i.1.val + 1) // 0 < j.val })
  | alphaNode (i : { i : Fin n // 0 < i.val }) (idx : Fin (1000 * n + 2))
  deriving DecidableEq

/-- Equivalence certifying `Fintype (RobustState n)` and computing its exact vertex count. -/
def robustStateEquiv (n : ℕ) :
    RobustState n ≃
      (((FullState n ⊕ Unit) ⊕
        ((i : Fin n) × Fin (7 * i.val + 6)) ⊕
        ((i : { i : Fin n // 0 < i.val }) × Fin (7 * i.1.val + 3))) ⊕
       ((RobustEpsId n × Fin (100 * n)) ⊕ RobustEpsId n)) ⊕
      ((((i : { i : Fin n // 0 < i.val }) ×
          (j : { j : Fin (fullGadgetCount i.1.val + 1) // 0 < j.val }) ×
          Fin (4 * j.1.val + 3)) ⊕
        ((i : { i : Fin n // 0 < i.val }) ×
          { j : Fin (fullGadgetCount i.1.val + 1) // 0 < j.val })) ⊕
       ((_ : { i : Fin n // 0 < i.val }) × Fin (1000 * n + 2))) where
  toFun
    | .main s => .inl (.inl (.inl (.inl s)))
    | .b0Plus => .inl (.inl (.inl (.inr ())))
    | .rNode i idx => .inl (.inl (.inr (.inl ⟨i, idx⟩)))
    | .cNode i idx => .inl (.inl (.inr (.inr ⟨i, idx⟩)))
    | .epsNode e idx => .inl (.inr (.inl (e, idx)))
    | .epsExit e => .inl (.inr (.inr e))
    | .pNode i j idx => .inr (.inl (.inl ⟨i, j, idx⟩))
    | .deltaNode i j => .inr (.inl (.inr ⟨i, j⟩))
    | .alphaNode i idx => .inr (.inr ⟨i, idx⟩)
  invFun
    | .inl (.inl (.inl (.inl s))) => .main s
    | .inl (.inl (.inl (.inr ()))) => .b0Plus
    | .inl (.inl (.inr (.inl ⟨i, idx⟩))) => .rNode i idx
    | .inl (.inl (.inr (.inr ⟨i, idx⟩))) => .cNode i idx
    | .inl (.inr (.inl (e, idx))) => .epsNode e idx
    | .inl (.inr (.inr e)) => .epsExit e
    | .inr (.inl (.inl ⟨i, j, idx⟩)) => .pNode i j idx
    | .inr (.inl (.inr ⟨i, j⟩)) => .deltaNode i j
    | .inr (.inr ⟨i, idx⟩) => .alphaNode i idx
  left_inv s := by cases s <;> rfl
  right_inv s := by
    rcases s with (((s | ⟨⟩) | (⟨_, _⟩ | ⟨_, _⟩)) | (⟨_, _⟩ | _)) |
      ((⟨_, _, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) <;> rfl

instance instFintypeRobustState (n : ℕ) : Fintype (RobustState n) :=
  Fintype.ofEquiv _ (robustStateEquiv n).symm

/-- Action space of `RobustState n`: `FullAction n s` at `.main s`, `Unit` at all gadget states. -/
abbrev RobustAction (n : ℕ) : RobustState n → Type
  | .main s => FullAction n s
  | _ => Unit

instance instFintypeRobustAction (n : ℕ) (s : RobustState n) : Fintype (RobustAction n s) := by
  cases s <;> dsimp [RobustAction] <;> infer_instance

instance instDecidableEqRobustAction (n : ℕ) (s : RobustState n) :
    DecidableEq (RobustAction n s) := by
  cases s <;> dsimp [RobustAction] <;> infer_instance

/-- Starting all-zero policy on `RobustState n`. -/
@[expose] def robustAllZeroPolicy (n : ℕ) : AbsorbingMDP.Policy (RobustState n) (RobustAction n)
  | .main s => fullAllZeroPolicy n s
  | .b0Plus | .rNode _ _ | .cNode _ _ | .epsNode _ _ | .epsExit _ | .pNode _ _ _
  | .deltaNode _ _ | .alphaNode _ _ => ()

/-- Raw probability `q_i = 1/2 + 1/(40n)` in `g_2` for `r(i)` and `c(i)` (`k' = 10n`). -/
@[expose] noncomputable def robustQRC (n : ℕ) : ℝ := 1 / 2 + 1 / (40 * (n : ℝ))

/-- Raw probability `q_i = 1/2 + 1/(400n)` in `g_3(100n)` for `ε` (`k' = 100n`). -/
@[expose] noncomputable def robustQEps (n : ℕ) : ℝ := 1 / 2 + 1 / (400 * (n : ℝ))

/-- Raw probability `q_ℓ = 1/n + 1/(1000n^2)` in `g_2` for `p_j` and `α`. -/
@[expose] noncomputable def robustQProb (n : ℕ) : ℝ :=
  1 / (n : ℝ) + 1 / (1000 * (n : ℝ) ^ 2)

/-- Entry state of `r(i)`'s `g_2` gadget: `.main (.bPlus ⟨i, _⟩)` for `i > 0`,
`.b0Plus` for `i = 0`. -/
@[expose] def robustRStart {n : ℕ} (i : Fin n) : RobustState n :=
  if h : 0 < i.val then .main (.bPlus ⟨i, h⟩) else .b0Plus

/-- Forward successor along `r(i)`'s `g_2` chain. -/
@[expose] def robustRNext {n : ℕ} (i : Fin n) (idx : Fin (7 * i.val + 6)) : RobustState n :=
  if h : idx.val + 1 < 7 * i.val + 6 then .rNode i ⟨idx.val + 1, h⟩ else .main (.d i.succ)

/-- Forward successor along `c(i)`'s `g_2` chain. -/
@[expose] def robustCNext {n : ℕ} (i : { i : Fin n // 0 < i.val })
    (idx : Fin (7 * i.1.val + 3)) : RobustState n :=
  if h : idx.val + 1 < 7 * i.1.val + 3 then .cNode i ⟨idx.val + 1, h⟩ else .main (.b i.1)

/-- Forward successor along `g_3(100n)` chain `e`. -/
@[expose] def robustEpsNext {n : ℕ} (e : RobustEpsId n) (idx : Fin (100 * n)) : RobustState n :=
  if h : idx.val + 1 < 100 * n then .epsNode e ⟨idx.val + 1, h⟩ else .epsExit e

/-- Forward successor along `p_j`'s `g_2(4j + 3)` chain. -/
@[expose] def robustPNext {n : ℕ} (i : { i : Fin n // 0 < i.val })
    (j : { j : Fin (fullGadgetCount i.1.val + 1) // 0 < j.val })
    (idx : Fin (4 * j.1.val + 3)) : RobustState n :=
  if h : idx.val + 1 < 4 * j.1.val + 3 then .pNode i j ⟨idx.val + 1, h⟩ else .deltaNode i j

/-- Forward successor along `α`'s `g_2(1000n + 2)` chain. -/
@[expose] def robustAlphaNext {n : ℕ} (i : { i : Fin n // 0 < i.val })
    (idx : Fin (1000 * n + 2)) : RobustState n :=
  if h : idx.val + 1 < 1000 * n + 2 then .alphaNode i ⟨idx.val + 1, h⟩ else .main (.bPlus i)

private theorem robustQRC_bounds {n : ℕ} (hn : 17 ≤ n) :
    0 < robustQRC n ∧ robustQRC n < 1 := by
  have _hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnr : (17 : ℝ) ≤ n := by exact_mod_cast hn
  dsimp [robustQRC]
  constructor
  · positivity
  · have : (1 : ℝ) / (40 * (n : ℝ)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith

private theorem robustQEps_bounds {n : ℕ} (hn : 17 ≤ n) :
    0 < robustQEps n ∧ robustQEps n < 1 := by
  have _hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnr : (17 : ℝ) ≤ n := by exact_mod_cast hn
  dsimp [robustQEps]
  constructor
  · positivity
  · have : (1 : ℝ) / (400 * (n : ℝ)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith

private theorem robustQProb_bounds {n : ℕ} (hn : 17 ≤ n) :
    0 < robustQProb n ∧ robustQProb n < 1 := by
  have _hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnr : (17 : ℝ) ≤ n := by exact_mod_cast hn
  dsimp [robustQProb]
  constructor
  · positivity
  · have h1 : (1 : ℝ) / (n : ℝ) ≤ 1 / 17 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hnr
    have h2 : (1 : ℝ) / (1000 * (n : ℝ) ^ 2) ≤ 1 / 1000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
    linarith

/-- The Section 3.3 robust MDP (`greedy.tex:606-625`) for `n ≥ 17`, with all raw rewards in
`[-2, 2]` and all transition probabilities in `[0, 1]`. -/
@[expose] noncomputable def robustMDP (n : ℕ) (hn : 17 ≤ n) :
    AbsorbingMDP (RobustState n) (RobustAction n) ℝ where
  sinks := {.main .sink}
  prob s a s' :=
    match s with
    | .main .sink => 0
    | .main (.w i) =>
      if h : i.val < n then
        match (cast (by simp [h]) a : Option { j : Fin n // i.val ≤ j.val }) with
        | none => if s' = .main .sink then 1 else 0
        | some j => if s' = .main (fullBitEntry j.1) then 1 else 0
      else if s' = .main .sink then 1 else 0
    | .main (.bMinus i) => if s' = .cNode i ⟨0, by omega⟩ then 1 else 0
    | .main (.bPlus i) => if s' = .rNode i.1 ⟨0, by omega⟩ then 1 else 0
    | .b0Plus => if s' = .rNode ⟨0, by omega⟩ ⟨0, by omega⟩ then 1 else 0
    | .main (.c i) =>
      if h : i.val < n then
        match (cast (by simp [h]) a : Bool) with
        | false => if s' = .main (.w ⟨i.val + 1, by omega⟩) then 1 else 0
        | true => if s' = .epsNode (.c ⟨i.val, h⟩) ⟨0, by omega⟩ then 1 else 0
      else if s' = .epsNode .cTop ⟨0, by omega⟩ then 1 else 0
    | .main (.d i) =>
      if h : i.val < n then
        match (cast (by simp [h]) a : Bool) with
        | false => if s' = .main (.w ⟨i.val + 1, by omega⟩) then 1 else 0
        | true => if s' = .epsNode (.d ⟨i.val, h⟩) ⟨0, by omega⟩ then 1 else 0
      else if s' = .epsNode .dTop ⟨0, by omega⟩ then 1 else 0
    | .main (.b i) =>
      if h : 0 < i.val then
        match (cast (by simp [h]) a : Option (Fin (fullGadgetCount i.val + 1))) with
        | none => if s' = .alphaNode ⟨i, h⟩ ⟨0, by omega⟩ then 1 else 0
        | some j =>
          if hj : j.val = 0 then if s' = .main (.w 0) then 1 else 0
          else if s' = .pNode ⟨i, h⟩ ⟨j, Nat.pos_of_ne_zero hj⟩ ⟨0, by omega⟩ then 1 else 0
      else
        match (cast (by simp [h]) a : Bool) with
        | false => if s' = .main (.w ⟨1, by omega⟩) then 1 else 0
        | true => if s' = .b0Plus then 1 else 0
    | .rNode i idx =>
      (if s' = robustRNext i idx then robustQRC n else 0) +
        (if s' = robustRStart i then 1 - robustQRC n else 0)
    | .cNode i idx =>
      (if s' = robustCNext i idx then robustQRC n else 0) +
        (if s' = .main (.bMinus i) then 1 - robustQRC n else 0)
    | .epsNode e idx =>
      (if s' = robustEpsNext e idx then robustQEps n else 0) +
        (if s' = .main (robustEpsTarget e) then 1 - robustQEps n else 0)
    | .epsExit e => if s' = .main (robustEpsTarget e) then 1 else 0
    | .pNode i j idx =>
      (if s' = robustPNext i j idx then robustQProb n else 0) +
        (if s' = .main (.b i.1) then 1 - robustQProb n else 0)
    | .deltaNode _ _ => if s' = .main (.b ⟨0, by omega⟩) then 1 else 0
    | .alphaNode i idx =>
      (if s' = robustAlphaNext i idx then robustQProb n else 0) +
        (if s' = .main (.b i.1) then 1 - robustQProb n else 0)
  reward s _ :=
    match s with
    | .main (.bPlus i) => 1 - 1 / (2 * (7 * i.1.val + 6 : ℝ))
    | .b0Plus => 1 - 1 / (12 : ℝ)
    | .main (.bMinus i) => -(1 - 1 / (2 * (7 * i.1.val + 3 : ℝ)))
    | .epsExit _ => -(1 + 1 / (400 * (n : ℝ)))
    | .deltaNode _ j => (2 * (j.1.val : ℝ)) / (4 * (n : ℝ) ^ 2) + 1 / (8 * (n : ℝ) ^ 2)
    | _ => 0
  prob_nonneg s a s' := by
    obtain ⟨hrc0, hrc1⟩ := robustQRC_bounds hn
    obtain ⟨he0, he1⟩ := robustQEps_bounds hn
    obtain ⟨hp0, hp1⟩ := robustQProb_bounds hn
    cases s with
    | b0Plus | epsExit _ | deltaNode _ _ => dsimp only; split_ifs <;> norm_num
    | rNode _ _ | cNode _ _ => dsimp only; apply add_nonneg <;> split_ifs <;> linarith
    | epsNode _ _ => dsimp only; apply add_nonneg <;> split_ifs <;> linarith
    | pNode _ _ _ | alphaNode _ _ => dsimp only; apply add_nonneg <;> split_ifs <;> linarith
    | main fs =>
      cases fs with
      | sink => exact le_rfl
      | bMinus _ | bPlus _ => dsimp only; split_ifs <;> norm_num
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
          cases act <;> dsimp only <;> split_ifs <;> norm_num
        · simp only [h, ↓reduceDIte]; split_ifs <;> norm_num
      | b i =>
        dsimp only; by_cases h : 0 < i.val
        · simp only [h, ↓reduceDIte]
          generalize (cast (by simp [h]) a :
            Option (Fin (fullGadgetCount i.val + 1))) = act
          cases act with
          | none => dsimp only; split_ifs <;> norm_num
          | some j =>
            dsimp only; by_cases hj : j.val = 0 <;> simp only [hj, ↓reduceDIte] <;>
              split_ifs <;> norm_num
        · simp only [h, ↓reduceDIte]
          generalize (cast (by simp [h]) a : Bool) = act
          cases act <;> dsimp only <;> split_ifs <;> norm_num
  prob_sum s hs a := by
    cases s with
    | b0Plus | epsExit _ | deltaNode _ _ => simp
    | rNode _ _ | cNode _ _ | epsNode _ _ | pNode _ _ _ | alphaNode _ _ =>
      dsimp only; rw [Finset.sum_add_distrib]; simp
    | main fs =>
      cases fs with
      | sink => exact absurd (by simp) hs
      | bMinus _ | bPlus _ =>
        dsimp only; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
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
          cases act <;> simp
        · simp [h]
      | b i =>
        dsimp only; by_cases h : 0 < i.val
        · simp only [h, ↓reduceDIte]
          generalize (cast (by simp [h]) a :
            Option (Fin (fullGadgetCount i.val + 1))) = act
          cases act with
          | none => simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          | some j =>
            dsimp only; by_cases hj : j.val = 0
            · simp [hj]
            · simp only [hj, ↓reduceDIte, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        · simp only [h, ↓reduceDIte]
          generalize (cast (by simp [h]) a : Bool) = act
          cases act <;> simp
  prob_sink s hs _ _ := by
    have hse : s = .main .sink := by simpa using hs
    subst hse; rfl
  reward_sink s hs _ := by
    have hse : s = .main .sink := by simpa using hs
    subst hse; rfl

@[simp] theorem robustAllZeroPolicy_main (n : ℕ) (s : FullState n) :
    robustAllZeroPolicy n (.main s) = fullAllZeroPolicy n s := rfl

theorem robustQRC_eq (n : ℕ) : robustQRC n = 1 / 2 + 1 / (40 * (n : ℝ)) := rfl
theorem robustQEps_eq (n : ℕ) : robustQEps n = 1 / 2 + 1 / (400 * (n : ℝ)) := rfl
theorem robustQProb_eq (n : ℕ) : robustQProb n = 1 / (n : ℝ) + 1 / (1000 * (n : ℝ) ^ 2) := rfl

theorem robustEpsTarget_c {n : ℕ} (i : Fin n) : robustEpsTarget (.c i) = fullBitEntry i := rfl
theorem robustEpsTarget_d {n : ℕ} (i : Fin n) : robustEpsTarget (.d i) = .c i.castSucc := rfl
theorem robustEpsTarget_cTop {n : ℕ} : robustEpsTarget (n := n) .cTop = .sink := rfl
theorem robustEpsTarget_dTop {n : ℕ} : robustEpsTarget (n := n) .dTop = .c (Fin.last n) := rfl

theorem robustRStart_of_pos {n : ℕ} {i : Fin n} (hi : 0 < i.val) :
    robustRStart i = .main (.bPlus ⟨i, hi⟩) := by simp [robustRStart, hi]
theorem robustRStart_of_zero {n : ℕ} {i : Fin n} (hi : ¬0 < i.val) :
    robustRStart i = .b0Plus := by simp [robustRStart, hi]

theorem robustRNext_ne_start {n : ℕ} (i : Fin n) (idx : Fin (7 * i.val + 6)) :
    robustRNext i idx ≠ robustRStart i := by unfold robustRNext robustRStart; split_ifs <;> simp
theorem robustRNext_val {n : ℕ} (i : Fin n) (idx : Fin (7 * i.val + 6)) :
    robustRNext i idx =
      if h : idx.val + 1 < 7 * i.val + 6 then .rNode i ⟨idx.val + 1, h⟩
      else .main (.d i.succ) := rfl

theorem robustCNext_ne {n : ℕ} (i : { i : Fin n // 0 < i.val }) (idx : Fin (7 * i.1.val + 3)) :
    robustCNext i idx ≠ .main (.bMinus i) := by unfold robustCNext; split_ifs <;> simp
theorem robustCNext_val {n : ℕ} (i : { i : Fin n // 0 < i.val }) (idx : Fin (7 * i.1.val + 3)) :
    robustCNext i idx =
      if h : idx.val + 1 < 7 * i.1.val + 3 then .cNode i ⟨idx.val + 1, h⟩
      else .main (.b i.1) := rfl

theorem robustEpsNext_ne {n : ℕ} (e : RobustEpsId n) (idx : Fin (100 * n)) :
    robustEpsNext e idx ≠ .main (robustEpsTarget e) := by unfold robustEpsNext; split_ifs <;> simp
theorem robustEpsNext_val {n : ℕ} (e : RobustEpsId n) (idx : Fin (100 * n)) :
    robustEpsNext e idx =
      if h : idx.val + 1 < 100 * n then .epsNode e ⟨idx.val + 1, h⟩ else .epsExit e := rfl

theorem robustPNext_ne {n : ℕ} (i : { i : Fin n // 0 < i.val })
    (j : { j : Fin (fullGadgetCount i.1.val + 1) // 0 < j.val }) (idx : Fin (4 * j.1.val + 3)) :
    robustPNext i j idx ≠ .main (.b i.1) := by unfold robustPNext; split_ifs <;> simp
theorem robustPNext_val {n : ℕ} (i : { i : Fin n // 0 < i.val })
    (j : { j : Fin (fullGadgetCount i.1.val + 1) // 0 < j.val }) (idx : Fin (4 * j.1.val + 3)) :
    robustPNext i j idx =
      if h : idx.val + 1 < 4 * j.1.val + 3 then .pNode i j ⟨idx.val + 1, h⟩
      else .deltaNode i j := rfl

theorem robustAlphaNext_ne {n : ℕ} (i : { i : Fin n // 0 < i.val }) (idx : Fin (1000 * n + 2)) :
    robustAlphaNext i idx ≠ .main (.b i.1) := by unfold robustAlphaNext; split_ifs <;> simp
theorem robustAlphaNext_val {n : ℕ} (i : { i : Fin n // 0 < i.val }) (idx : Fin (1000 * n + 2)) :
    robustAlphaNext i idx =
      if h : idx.val + 1 < 1000 * n + 2 then .alphaNode i ⟨idx.val + 1, h⟩
      else .main (.bPlus i) := rfl

@[simp] theorem robustMDP_sinks (n : ℕ) (hn : 17 ≤ n) :
    (robustMDP n hn).sinks = {.main .sink} := rfl

theorem robustMDP_reward_bPlus {n : ℕ} (hn : 17 ≤ n) (i : { i : Fin n // 0 < i.val }) :
    (robustMDP n hn).reward (.main (.bPlus i)) () = 1 - 1 / (2 * (7 * i.1.val + 6 : ℝ)) := rfl
theorem robustMDP_reward_b0Plus {n : ℕ} (hn : 17 ≤ n) :
    (robustMDP n hn).reward .b0Plus () = 1 - 1 / (12 : ℝ) := rfl
theorem robustMDP_reward_bMinus {n : ℕ} (hn : 17 ≤ n) (i : { i : Fin n // 0 < i.val }) :
    (robustMDP n hn).reward (.main (.bMinus i)) () =
      -(1 - 1 / (2 * (7 * i.1.val + 3 : ℝ))) := rfl
theorem robustMDP_reward_epsExit {n : ℕ} (hn : 17 ≤ n) (e : RobustEpsId n) :
    (robustMDP n hn).reward (.epsExit e) () = -(1 + 1 / (400 * (n : ℝ))) := rfl
theorem robustMDP_reward_deltaNode {n : ℕ} (hn : 17 ≤ n) (i : { i : Fin n // 0 < i.val })
    (j : { j : Fin (fullGadgetCount i.1.val + 1) // 0 < j.val }) :
    (robustMDP n hn).reward (.deltaNode i j) () =
      (2 * (j.1.val : ℝ)) / (4 * (n : ℝ) ^ 2) + 1 / (8 * (n : ℝ) ^ 2) := rfl
theorem robustMDP_reward_main_w {n : ℕ} (hn : 17 ≤ n) (i : Fin (n + 1)) (a : FullAction n (.w i)) :
    (robustMDP n hn).reward (.main (.w i)) a = 0 := rfl
theorem robustMDP_reward_main_c {n : ℕ} (hn : 17 ≤ n) (i : Fin (n + 1)) (a : FullAction n (.c i)) :
    (robustMDP n hn).reward (.main (.c i)) a = 0 := rfl
theorem robustMDP_reward_main_d {n : ℕ} (hn : 17 ≤ n) (i : Fin (n + 1)) (a : FullAction n (.d i)) :
    (robustMDP n hn).reward (.main (.d i)) a = 0 := rfl
theorem robustMDP_reward_main_b {n : ℕ} (hn : 17 ≤ n) (i : Fin n) (a : FullAction n (.b i)) :
    (robustMDP n hn).reward (.main (.b i)) a = 0 := rfl
theorem robustMDP_reward_rNode {n : ℕ} (hn : 17 ≤ n) (i : Fin n) (idx : Fin (7 * i.val + 6)) :
    (robustMDP n hn).reward (.rNode i idx) () = 0 := rfl
theorem robustMDP_reward_cNode {n : ℕ} (hn : 17 ≤ n) (i : { i : Fin n // 0 < i.val })
    (idx : Fin (7 * i.1.val + 3)) : (robustMDP n hn).reward (.cNode i idx) () = 0 := rfl
theorem robustMDP_reward_epsNode {n : ℕ} (hn : 17 ≤ n) (e : RobustEpsId n) (idx : Fin (100 * n)) :
    (robustMDP n hn).reward (.epsNode e idx) () = 0 := rfl
theorem robustMDP_reward_pNode {n : ℕ} (hn : 17 ≤ n) (i : { i : Fin n // 0 < i.val })
    (j : { j : Fin (fullGadgetCount i.1.val + 1) // 0 < j.val }) (idx : Fin (4 * j.1.val + 3)) :
    (robustMDP n hn).reward (.pNode i j idx) () = 0 := rfl
theorem robustMDP_reward_alphaNode {n : ℕ} (hn : 17 ≤ n) (i : { i : Fin n // 0 < i.val })
    (idx : Fin (1000 * n + 2)) : (robustMDP n hn).reward (.alphaNode i idx) () = 0 := rfl

theorem robustMDP_prob_rNode {n : ℕ} (hn : 17 ≤ n) (i : Fin n) (idx : Fin (7 * i.val + 6))
    (s' : RobustState n) :
    (robustMDP n hn).prob (.rNode i idx) () s' =
      (if s' = robustRNext i idx then robustQRC n else 0) +
        (if s' = robustRStart i then 1 - robustQRC n else 0) := rfl
theorem robustMDP_prob_rNode_next {n : ℕ} (hn : 17 ≤ n) (i : Fin n) (idx : Fin (7 * i.val + 6)) :
    (robustMDP n hn).prob (.rNode i idx) () (robustRNext i idx) = robustQRC n := by
  simp [robustMDP_prob_rNode, robustRNext_ne_start]
theorem robustMDP_prob_cNode {n : ℕ} (hn : 17 ≤ n) (i : { i : Fin n // 0 < i.val })
    (idx : Fin (7 * i.1.val + 3)) (s' : RobustState n) :
    (robustMDP n hn).prob (.cNode i idx) () s' =
      (if s' = robustCNext i idx then robustQRC n else 0) +
        (if s' = .main (.bMinus i) then 1 - robustQRC n else 0) := rfl
theorem robustMDP_prob_cNode_next {n : ℕ} (hn : 17 ≤ n) (i : { i : Fin n // 0 < i.val })
    (idx : Fin (7 * i.1.val + 3)) :
    (robustMDP n hn).prob (.cNode i idx) () (robustCNext i idx) = robustQRC n := by
  simp [robustMDP_prob_cNode, robustCNext_ne]
theorem robustMDP_prob_epsNode {n : ℕ} (hn : 17 ≤ n) (e : RobustEpsId n) (idx : Fin (100 * n))
    (s' : RobustState n) :
    (robustMDP n hn).prob (.epsNode e idx) () s' =
      (if s' = robustEpsNext e idx then robustQEps n else 0) +
        (if s' = .main (robustEpsTarget e) then 1 - robustQEps n else 0) := rfl
theorem robustMDP_prob_epsNode_next {n : ℕ} (hn : 17 ≤ n) (e : RobustEpsId n)
    (idx : Fin (100 * n)) :
    (robustMDP n hn).prob (.epsNode e idx) () (robustEpsNext e idx) = robustQEps n := by
  simp [robustMDP_prob_epsNode, robustEpsNext_ne]
theorem robustMDP_prob_pNode {n : ℕ} (hn : 17 ≤ n) (i : { i : Fin n // 0 < i.val })
    (j : { j : Fin (fullGadgetCount i.1.val + 1) // 0 < j.val }) (idx : Fin (4 * j.1.val + 3))
    (s' : RobustState n) :
    (robustMDP n hn).prob (.pNode i j idx) () s' =
      (if s' = robustPNext i j idx then robustQProb n else 0) +
        (if s' = .main (.b i.1) then 1 - robustQProb n else 0) := rfl
theorem robustMDP_prob_pNode_next {n : ℕ} (hn : 17 ≤ n) (i : { i : Fin n // 0 < i.val })
    (j : { j : Fin (fullGadgetCount i.1.val + 1) // 0 < j.val }) (idx : Fin (4 * j.1.val + 3)) :
    (robustMDP n hn).prob (.pNode i j idx) () (robustPNext i j idx) = robustQProb n := by
  simp [robustMDP_prob_pNode, robustPNext_ne]
theorem robustMDP_prob_alphaNode {n : ℕ} (hn : 17 ≤ n) (i : { i : Fin n // 0 < i.val })
    (idx : Fin (1000 * n + 2)) (s' : RobustState n) :
    (robustMDP n hn).prob (.alphaNode i idx) () s' =
      (if s' = robustAlphaNext i idx then robustQProb n else 0) +
        (if s' = .main (.b i.1) then 1 - robustQProb n else 0) := rfl
theorem robustMDP_prob_alphaNode_next {n : ℕ} (hn : 17 ≤ n) (i : { i : Fin n // 0 < i.val })
    (idx : Fin (1000 * n + 2)) :
    (robustMDP n hn).prob (.alphaNode i idx) () (robustAlphaNext i idx) = robustQProb n := by
  simp [robustMDP_prob_alphaNode, robustAlphaNext_ne]
theorem robustMDP_prob_bPlus {n : ℕ} (hn : 17 ≤ n) (i : { i : Fin n // 0 < i.val }) :
    (robustMDP n hn).prob (.main (.bPlus i)) () (.rNode i.1 ⟨0, by omega⟩) = 1 := by
  simp [robustMDP]
theorem robustMDP_prob_b0Plus {n : ℕ} (hn : 17 ≤ n) :
    (robustMDP n hn).prob .b0Plus () (.rNode ⟨0, by omega⟩ ⟨0, by omega⟩) = 1 := by
  simp [robustMDP]
theorem robustMDP_prob_bMinus {n : ℕ} (hn : 17 ≤ n) (i : { i : Fin n // 0 < i.val }) :
    (robustMDP n hn).prob (.main (.bMinus i)) () (.cNode i ⟨0, by omega⟩) = 1 := by
  simp [robustMDP]
theorem robustMDP_prob_epsExit {n : ℕ} (hn : 17 ≤ n) (e : RobustEpsId n) :
    (robustMDP n hn).prob (.epsExit e) () (.main (robustEpsTarget e)) = 1 := by
  simp [robustMDP]
theorem robustMDP_prob_deltaNode {n : ℕ} (hn : 17 ≤ n) (i : { i : Fin n // 0 < i.val })
    (j : { j : Fin (fullGadgetCount i.1.val + 1) // 0 < j.val }) :
    (robustMDP n hn).prob (.deltaNode i j) () (.main (.b ⟨0, by omega⟩)) = 1 := by
  simp [robustMDP]
theorem robustMDP_prob_w_none {n : ℕ} (hn : 17 ≤ n) (i : Fin n) :
    (robustMDP n hn).prob (.main (.w i.castSucc)) (mkFullWAct i none) (.main .sink) = 1 := by
  simp only [robustMDP, Fin.val_castSucc, i.isLt, ↓reduceDIte]; rw [cast_mkFullWAct]; simp
theorem robustMDP_prob_w_some {n : ℕ} (hn : 17 ≤ n) (i : Fin n)
    (ℓ : { j : Fin n // i.val ≤ j.val }) :
    (robustMDP n hn).prob (.main (.w i.castSucc)) (mkFullWAct i (some ℓ))
      (.main (fullBitEntry ℓ.1)) = 1 := by
  simp only [robustMDP, Fin.val_castSucc, i.isLt, ↓reduceDIte]; rw [cast_mkFullWAct]; simp
theorem robustMDP_prob_w_last {n : ℕ} (hn : 17 ≤ n) {i : Fin (n + 1)} (hi : ¬i.val < n)
    (a : FullAction n (.w i)) :
    (robustMDP n hn).prob (.main (.w i)) a (.main .sink) = 1 := by
  simp [robustMDP, hi]
theorem robustMDP_prob_c_false {n : ℕ} (hn : 17 ≤ n) (i : Fin n) :
    (robustMDP n hn).prob (.main (.c i.castSucc)) (mkFullCAct i false) (.main (.w i.succ)) = 1 := by
  simp only [robustMDP, Fin.val_castSucc, i.isLt, ↓reduceDIte]
  rw [cast_mkFullCAct]; simp [Fin.succ]
theorem robustMDP_prob_c_true {n : ℕ} (hn : 17 ≤ n) (i : Fin n) :
    (robustMDP n hn).prob (.main (.c i.castSucc)) (mkFullCAct i true)
      (.epsNode (.c i) ⟨0, by omega⟩) = 1 := by
  simp only [robustMDP, Fin.val_castSucc, i.isLt, ↓reduceDIte]; rw [cast_mkFullCAct]; simp
theorem robustMDP_prob_c_last {n : ℕ} (hn : 17 ≤ n) {i : Fin (n + 1)} (hi : ¬i.val < n)
    (a : FullAction n (.c i)) :
    (robustMDP n hn).prob (.main (.c i)) a (.epsNode .cTop ⟨0, by omega⟩) = 1 := by
  simp [robustMDP, hi]
theorem robustMDP_prob_d_false {n : ℕ} (hn : 17 ≤ n) (i : Fin n) :
    (robustMDP n hn).prob (.main (.d i.castSucc)) (mkFullDAct i false) (.main (.w i.succ)) = 1 := by
  simp only [robustMDP, Fin.val_castSucc, i.isLt, ↓reduceDIte]
  rw [cast_mkFullDAct]; simp [Fin.succ]
theorem robustMDP_prob_d_true {n : ℕ} (hn : 17 ≤ n) (i : Fin n) :
    (robustMDP n hn).prob (.main (.d i.castSucc)) (mkFullDAct i true)
      (.epsNode (.d i) ⟨0, by omega⟩) = 1 := by
  simp only [robustMDP, Fin.val_castSucc, i.isLt, ↓reduceDIte]; rw [cast_mkFullDAct]; simp
theorem robustMDP_prob_d_last {n : ℕ} (hn : 17 ≤ n) {i : Fin (n + 1)} (hi : ¬i.val < n)
    (a : FullAction n (.d i)) :
    (robustMDP n hn).prob (.main (.d i)) a (.epsNode .dTop ⟨0, by omega⟩) = 1 := by
  simp [robustMDP, hi]
theorem robustMDP_prob_b_none {n : ℕ} (hn : 17 ≤ n) (i : Fin n) (hi : 0 < i.val) :
    (robustMDP n hn).prob (.main (.b i)) (mkFullBAct i hi none)
      (.alphaNode ⟨i, hi⟩ ⟨0, by omega⟩) = 1 := by
  simp only [robustMDP, hi, ↓reduceDIte]; rw [cast_mkFullBAct]; simp
theorem robustMDP_prob_b_zero {n : ℕ} (hn : 17 ≤ n) (i : Fin n) (hi : 0 < i.val) :
    (robustMDP n hn).prob (.main (.b i)) (mkFullBAct i hi (some 0)) (.main (.w 0)) = 1 := by
  simp only [robustMDP, hi, ↓reduceDIte]; rw [cast_mkFullBAct]; simp
theorem robustMDP_prob_b_pos {n : ℕ} (hn : 17 ≤ n) (i : Fin n) (hi : 0 < i.val)
    {j : Fin (fullGadgetCount i.val + 1)} (hj : j.val ≠ 0) :
    (robustMDP n hn).prob (.main (.b i)) (mkFullBAct i hi (some j))
      (.pNode ⟨i, hi⟩ ⟨j, Nat.pos_of_ne_zero hj⟩ ⟨0, by omega⟩) = 1 := by
  simp only [robustMDP, hi, ↓reduceDIte]; rw [cast_mkFullBAct]
  dsimp only; simp only [hj, ↓reduceDIte]; simp
theorem robustMDP_prob_b0_false {n : ℕ} (hn : 17 ≤ n) :
    (robustMDP n hn).prob (.main (.b ⟨0, by omega⟩)) (mkFullB0Act (by omega) false)
      (.main (.w ⟨1, by omega⟩)) = 1 := by
  simp only [robustMDP, lt_irrefl, ↓reduceDIte]; rw [cast_mkFullB0Act]; simp
theorem robustMDP_prob_b0_true {n : ℕ} (hn : 17 ≤ n) :
    (robustMDP n hn).prob (.main (.b ⟨0, by omega⟩)) (mkFullB0Act (by omega) true) .b0Plus = 1 := by
  simp only [robustMDP, lt_irrefl, ↓reduceDIte]; rw [cast_mkFullB0Act]; simp

/-- Every raw reward of `robustMDP n hn` lies in `[-2, 2]` (`greedy.tex:608`). -/
theorem robustMDP_raw_reward_bounds {n : ℕ} (hn : 17 ≤ n) (s : RobustState n)
    (a : RobustAction n s) :
    |(robustMDP n hn).reward s a| ≤ 2 := by
  have _hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnr : (17 : ℝ) ≤ n := by exact_mod_cast hn
  cases s with
  | b0Plus => dsimp [robustMDP]; rw [abs_of_nonneg (by norm_num)]; norm_num
  | epsExit _ =>
    dsimp [robustMDP]; rw [abs_neg, abs_of_nonneg (by positivity)]
    have : (1 : ℝ) / (400 * (n : ℝ)) ≤ 1 :=
      div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  | deltaNode i j =>
    dsimp [robustMDP]; rw [abs_of_nonneg (by positivity)]
    have hj_ub : (j.1.val : ℝ) ≤ 6 * (n : ℝ) + 3 := by
      exact_mod_cast (show j.1.val ≤ 6 * n + 3 by
        have := j.1.isLt; have := fullGadgetCount_eq i.1.val; have := i.1.isLt; omega)
    have h1 : (2 * (j.1.val : ℝ)) / (4 * (n : ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have h2 : (1 : ℝ) / (8 * (n : ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    linarith
  | rNode _ _ | cNode _ _ | epsNode _ _ | pNode _ _ _ | alphaNode _ _ =>
    simp [robustMDP]
  | main fs =>
    cases fs with
    | bPlus i =>
      dsimp [robustMDP]
      have h1 : (0 : ℝ) ≤ 1 / (2 * (7 * (i.1.val : ℝ) + 6)) := by positivity
      have h2 : (1 : ℝ) / (2 * (7 * (i.1.val : ℝ) + 6)) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ i.1.val by positivity]) (by positivity)
      rw [abs_of_nonneg (by linarith)]; linarith
    | bMinus i =>
      dsimp [robustMDP]
      have h1 : (0 : ℝ) ≤ 1 / (2 * (7 * (i.1.val : ℝ) + 3)) := by positivity
      have h2 : (1 : ℝ) / (2 * (7 * (i.1.val : ℝ) + 3)) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ i.1.val by positivity]) (by positivity)
      rw [abs_neg, abs_of_nonneg (by linarith)]; linarith
    | sink | w _ | c _ | d _ | b _ => simp [robustMDP]

/-! ### Exact and asymptotic vertex count of `RobustState n` (`greedy.tex:762-779`) -/

private theorem sum_range_sq_bounds (n : ℕ) :
    6 * (∑ i ∈ Finset.range n, i ^ 2) + 3 * n * n = 2 * n ^ 3 + n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h1 : 6 * (∑ i ∈ Finset.range m, i ^ 2 + m ^ 2) + 3 * (m + 1) * (m + 1) =
        (6 * (∑ i ∈ Finset.range m, i ^ 2) + 3 * m * m) + 6 * m ^ 2 + 6 * m + 3 := by ring
    rw [h1, ih]; ring

private theorem card_pGadget_sum (n : ℕ) :
    Fintype.card ((i : { i : Fin n // 0 < i.val }) ×
      (j : { j : Fin (fullGadgetCount i.1.val + 1) // 0 < j.val }) ×
      Fin (4 * j.1.val + 3)) +
    Fintype.card ((i : { i : Fin n // 0 < i.val }) ×
      { j : Fin (fullGadgetCount i.1.val + 1) // 0 < j.val }) =
    ∑ i ∈ Finset.range n, if 0 < i then 2 * (6 * i + 9) * (6 * i + 12) else 0 := by
  have hinner : ∀ M : ℕ,
      (∑ j ∈ Finset.univ.filter (fun j : Fin (M + 1) ↦ 0 < j.val), (4 * j.val + 4)) =
      2 * M * (M + 3) := by
    intro M
    have hbij : (∑ j ∈ Finset.univ.filter (fun j : Fin (M + 1) ↦ 0 < j.val), (4 * j.val + 4)) =
        ∑ j ∈ Finset.range M, (4 * (j + 1) + 4) := by
      refine Finset.sum_bij (fun j _ ↦ j.val - 1)
        (fun j hj ↦ Finset.mem_range.mpr (by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; have := j.isLt; omega))
        (fun a ha b hb h ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact Fin.ext (by omega))
        (fun m hm ↦ ⟨⟨m + 1, by have := Finset.mem_range.mp hm; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩)
        (fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega)
    rw [hbij]
    clear hbij
    induction M with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  simp only [Fintype.card_sigma, Fintype.card_fin]
  have hcomb : (∑ i : { i : Fin n // 0 < i.val },
        ∑ j : { j : Fin (fullGadgetCount i.1.val + 1) // 0 < j.val }, (4 * j.1.val + 3)) +
      (∑ i : { i : Fin n // 0 < i.val },
        Fintype.card { j : Fin (fullGadgetCount i.1.val + 1) // 0 < j.val }) =
      ∑ i : { i : Fin n // 0 < i.val },
        ∑ j : { j : Fin (fullGadgetCount i.1.val + 1) // 0 < j.val }, (4 * j.1.val + 4) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show Fintype.card { j : Fin (fullGadgetCount i.1.val + 1) // 0 < j.val } =
      ∑ _j : { j : Fin (fullGadgetCount i.1.val + 1) // 0 < j.val }, 1 by simp,
      ← Finset.sum_add_distrib]
  rw [hcomb]
  have hstep1 : ∀ i : { i : Fin n // 0 < i.val },
      (∑ j : { j : Fin (fullGadgetCount i.1.val + 1) // 0 < j.val }, (4 * j.1.val + 4)) =
      2 * (6 * i.1.val + 9) * (6 * i.1.val + 12) := fun i ↦ by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun j : Fin (fullGadgetCount i.1.val + 1) ↦
        0 < j.val)) (fun _ ↦ by simp) (fun j : Fin (fullGadgetCount i.1.val + 1) ↦ 4 * j.val + 4)]
    rw [hinner (fullGadgetCount i.1.val), fullGadgetCount_eq]
    ring
  simp_rw [hstep1]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun i : Fin n ↦ 0 < i.val)) (fun _ ↦ by simp)
      (fun i : Fin n ↦ 2 * (6 * i.val + 9) * (6 * i.val + 12))]
  rw [Finset.sum_filter]
  refine Finset.sum_bij (fun i _ ↦ i.val) (fun i _ ↦ Finset.mem_range.mpr i.isLt)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, Finset.mem_range.mp hm⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

/-- Case-1 witness (`greedy.tex:768-778`): because `f(i) = 6i + 3` (not `n + 3`), the actual
vertex count of `RobustState n` strictly exceeds `6 * n ^ 3` already for every `n ≥ 4`. -/
theorem card_robustState_gt_six_cube {n : ℕ} (hn : 4 ≤ n) :
    6 * n ^ 3 < Fintype.card (RobustState n) := by
  have h1 : Fintype.card ((i : { i : Fin n // 0 < i.val }) ×
      (j : { j : Fin (fullGadgetCount i.1.val + 1) // 0 < j.val }) ×
      Fin (4 * j.1.val + 3)) +
    Fintype.card ((i : { i : Fin n // 0 < i.val }) ×
      { j : Fin (fullGadgetCount i.1.val + 1) // 0 < j.val }) ≤ Fintype.card (RobustState n) := by
    rw [Fintype.card_congr (robustStateEquiv n)]
    simp only [Fintype.card_sum]; omega
  rw [card_pGadget_sum n] at h1
  have h2 : ∑ i ∈ Finset.range n, (72 * i ^ 2) ≤
      ∑ i ∈ Finset.range n, (if 0 < i then 2 * (6 * i + 9) * (6 * i + 12) else 0) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs with hi
    · nlinarith
    · have hi0 : i = 0 := by omega
      subst hi0; simp
  have hsq := sum_range_sq_bounds n
  have h72 : ∑ i ∈ Finset.range n, (72 * i ^ 2) = 72 * ∑ i ∈ Finset.range n, i ^ 2 := by
    rw [Finset.mul_sum]
  have h3 : 24 * n ^ 3 - 36 * n ^ 2 ≤ 72 * ∑ i ∈ Finset.range n, i ^ 2 := by
    have : 72 * ∑ i ∈ Finset.range n, i ^ 2 + 36 * n ^ 2 = 24 * n ^ 3 + 12 * n := by
      nlinarith [hsq]
    omega
  have h4 : 6 * n ^ 3 < 24 * n ^ 3 - 36 * n ^ 2 := by
    have h5 : 6 * n ^ 3 + 36 * n ^ 2 < 24 * n ^ 3 := by
      have : 36 * n ^ 2 < 18 * n ^ 3 := by nlinarith
      omega
    omega
  omega

/-- Lower bound `3000 * n ^ 2 ≤ Fintype.card (RobustState n)` for all `n ≥ 150`, ensuring
`1 / N ≤ 1 / (3000 * n ^ 2)`. -/
theorem card_robustState_ge {n : ℕ} (hn : 150 ≤ n) :
    3000 * n ^ 2 ≤ Fintype.card (RobustState n) := by
  have h1 : 20 * n ^ 3 ≤ Fintype.card (RobustState n) := by
    have hgt : Fintype.card ((i : { i : Fin n // 0 < i.val }) ×
        (j : { j : Fin (fullGadgetCount i.1.val + 1) // 0 < j.val }) ×
        Fin (4 * j.1.val + 3)) +
      Fintype.card ((i : { i : Fin n // 0 < i.val }) ×
        { j : Fin (fullGadgetCount i.1.val + 1) // 0 < j.val }) ≤ Fintype.card (RobustState n) := by
      rw [Fintype.card_congr (robustStateEquiv n)]
      simp only [Fintype.card_sum]; omega
    rw [card_pGadget_sum n] at hgt
    have h2 : ∑ i ∈ Finset.range n, (72 * i ^ 2) ≤
        ∑ i ∈ Finset.range n, (if 0 < i then 2 * (6 * i + 9) * (6 * i + 12) else 0) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs with hi
      · nlinarith
      · have hi0 : i = 0 := by omega
        subst hi0; simp
    have hsq := sum_range_sq_bounds n
    have h72 : ∑ i ∈ Finset.range n, (72 * i ^ 2) = 72 * ∑ i ∈ Finset.range n, i ^ 2 := by
      rw [Finset.mul_sum]
    have h3 : 20 * n ^ 3 ≤ 72 * ∑ i ∈ Finset.range n, i ^ 2 := by
      have h1 : 72 * ∑ i ∈ Finset.range n, i ^ 2 + 36 * n ^ 2 = 24 * n ^ 3 + 12 * n := by
        nlinarith [hsq]
      have h2 : 36 * n ^ 2 ≤ 4 * n ^ 3 := by nlinarith
      omega
    omega
  nlinarith

/-- Upper bound `Fintype.card (RobustState n) ≤ 25 * n ^ 3` for all `n ≥ 1500`, yielding the
subexponential lower bound `2 ^ n ≥ 2 ^ ((N / 25) ^ (1 / 3))`. -/
theorem card_robustState_le {n : ℕ} (hn : 1500 ≤ n) :
    Fintype.card (RobustState n) ≤ 25 * n ^ 3 := by
  have hsub : Fintype.card { i : Fin n // 0 < i.val } = n - 1 := by
    rw [Fintype.card_subtype]
    have h2 : Finset.univ.filter (fun i : Fin n ↦ 0 < i.val) = Finset.univ.erase ⟨0, by omega⟩ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase,
        ne_eq, Fin.ext_iff]; change 0 < i.val ↔ i.val ≠ 0; omega
    rw [h2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hr : Fintype.card ((i : Fin n) × Fin (7 * i.val + 6)) ≤ 7 * n ^ 2 := by
    simp only [Fintype.card_sigma, Fintype.card_fin]
    calc ∑ i : Fin n, (7 * i.val + 6)
        ≤ ∑ _i : Fin n, (7 * n) := Finset.sum_le_sum fun i _ ↦ by have := i.isLt; omega
      _ = 7 * n ^ 2 := by simp; ring
  have hc : Fintype.card ((i : { i : Fin n // 0 < i.val }) × Fin (7 * i.1.val + 3)) ≤
    7 * n ^ 2 := by
    simp only [Fintype.card_sigma, Fintype.card_fin]
    calc ∑ i : { i : Fin n // 0 < i.val }, (7 * i.1.val + 3)
        ≤ ∑ _i : { i : Fin n // 0 < i.val }, (7 * n) :=
          Finset.sum_le_sum fun i _ ↦ by have := i.1.isLt; omega
      _ ≤ 7 * n ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, hsub, smul_eq_mul]
        calc (n - 1) * (7 * n) ≤ n * (7 * n) := Nat.mul_le_mul_right _ (Nat.sub_le n 1)
          _ = 7 * n ^ 2 := by ring
  have heps : Fintype.card (RobustEpsId n) = 2 * n + 2 := by
    rw [Fintype.card_congr (robustEpsIdEquiv n)]
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega
  have halpha : Fintype.card ((i : { i : Fin n // 0 < i.val }) × Fin (1000 * n + 2)) ≤
      1000 * n ^ 2 := by
    simp only [Fintype.card_sigma, Fintype.card_fin, Finset.sum_const, Finset.card_univ, hsub,
      smul_eq_mul]
    cases n with
    | zero => omega
    | succ m => simp only [Nat.add_sub_cancel]; nlinarith
  have hp : Fintype.card ((i : { i : Fin n // 0 < i.val }) ×
        (j : { j : Fin (fullGadgetCount i.1.val + 1) // 0 < j.val }) ×
        Fin (4 * j.1.val + 3)) +
      Fintype.card ((i : { i : Fin n // 0 < i.val }) ×
        { j : Fin (fullGadgetCount i.1.val + 1) // 0 < j.val }) ≤ 24 * n ^ 3 + 260 * n ^ 2 := by
    rw [card_pGadget_sum n]
    have hle1 : ∑ i ∈ Finset.range n, (if 0 < i then 2 * (6 * i + 9) * (6 * i + 12) else 0) ≤
        ∑ i ∈ Finset.range n, (72 * i ^ 2 + 252 * n + 216) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have := Finset.mem_range.mp hi
      split_ifs <;> nlinarith
    have hsplit : ∑ i ∈ Finset.range n, (72 * i ^ 2 + 252 * n + 216) =
        72 * (∑ i ∈ Finset.range n, i ^ 2) + n * (252 * n + 216) := by
      simp [Finset.sum_add_distrib, Finset.mul_sum]; ring
    have hsq := sum_range_sq_bounds n
    have _h72 : 72 * (∑ i ∈ Finset.range n, i ^ 2) ≤ 24 * n ^ 3 := by
      have : 72 * ∑ i ∈ Finset.range n, i ^ 2 + 36 * n * n = 24 * n ^ 3 + 12 * n := by
        linarith [hsq]
      nlinarith
    nlinarith
  rw [Fintype.card_congr (robustStateEquiv n)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin,
    card_fullState (show 1 ≤ n by omega), heps]
  nlinarith

/-- Properness of any DAG-respecting policy on ANY perturbed MDP `M'` within radius
`σ ≤ 1 / (3000 * n^2)` of `robustMDP n hn`. -/
theorem robustMDP_pert_isProper_of_dag {n : ℕ} (hn : 17 ≤ n)
    {M' : AbsorbingMDP (RobustState n) (RobustAction n) ℝ} {σ : ℝ}
    (hpert : WithinPerturbationRadius (robustMDP n hn) M' σ)
    (hσ : σ ≤ 1 / (3000 * (n : ℝ) ^ 2))
    (π' : AbsorbingMDP.Policy (RobustState n) (RobustAction n))
    (B' : Fin n → Bool)
    (hw : ∀ i : Fin n, ∀ ℓ,
      fullWAct (projFullPolicy RobustState.main (fun _ ↦ Equiv.refl _) π') i = some ℓ →
      B' ℓ.1 = true)
    (hc : ∀ i : Fin n,
      fullCAct (projFullPolicy RobustState.main (fun _ ↦ Equiv.refl _) π') i = true →
      B' i = true)
    (hb0 : ∀ h0 : 0 < n, B' ⟨0, h0⟩ = true →
      fullB0Act h0 (projFullPolicy RobustState.main (fun _ ↦ Equiv.refl _) π') = true)
    (hb : ∀ (i : Fin n) (hi : 0 < i.val), B' i = true →
      fullBAct (projFullPolicy RobustState.main (fun _ ↦ Equiv.refl _) π') i hi = none) :
    M'.IsProper π' := by
  let πF := projFullPolicy RobustState.main (fun _ ↦ Equiv.refl _) π'
  have hnr : (17 : ℝ) ≤ n := by exact_mod_cast hn
  have hprob_det : ∀ s a s', (robustMDP n hn).prob s a s' = 1 → 0 < M'.prob s a s' := by
    intro s a s' h; rw [hpert.2.2.2.2.1 s a s' h]; norm_num
  have hqRC_pos : ∀ s a s', (robustMDP n hn).prob s a s' = robustQRC n → 0 < M'.prob s a s' := by
    intro s a s' h
    have habs := hpert.2.2.2.2.2 s a s'; rw [h] at habs
    have hlo := (abs_le.mp habs).1
    have h1 : (1 : ℝ) / (3000 * (n : ℝ) ^ 2) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    dsimp [robustQRC] at hlo; linarith [show (0 : ℝ) < 1 / (40 * (n : ℝ)) by positivity]
  have hqEps_pos : ∀ s a s', (robustMDP n hn).prob s a s' = robustQEps n →
      0 < M'.prob s a s' := by
    intro s a s' h
    have habs := hpert.2.2.2.2.2 s a s'; rw [h] at habs
    have hlo := (abs_le.mp habs).1
    have h1 : (1 : ℝ) / (3000 * (n : ℝ) ^ 2) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    dsimp [robustQEps] at hlo; linarith [show (0 : ℝ) < 1 / (400 * (n : ℝ)) by positivity]
  have hqProb_pos : ∀ s a s', (robustMDP n hn).prob s a s' = robustQProb n →
      0 < M'.prob s a s' := by
    intro s a s' h
    have habs := hpert.2.2.2.2.2 s a s'; rw [h] at habs
    have hlo := (abs_le.mp habs).1
    have h1 : (1 : ℝ) / (3000 * (n : ℝ) ^ 2) < 1 / (1000 * (n : ℝ) ^ 2) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
    dsimp [robustQProb] at hlo; linarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity]
  let M_base : ℕ := 1000 * n + 10
  let rkMain : FullState n → ℕ
    | .sink => 0
    | .c i => if i.val < n then 20 * (n - i.val) + 5 else 3
    | .d i => if i.val < n then 20 * (n - i.val) + 8 else 6
    | .w i => if i.val < n then 20 * (n - i.val) + 18 else 1
    | .bPlus i => 20 * (n - i.1.val) - 10
    | .b i =>
      if B' i then 20 * (n - i.val) + 1 else if i.val = 0 then 20 * n + 19 else 20 * n + 25
    | .bMinus i => if B' i.1 then 20 * (n - i.1.val) + 3 else 20 * n + 27
  let rk : RobustState n → ℕ
    | .main s => M_base * rkMain s
    | .b0Plus => M_base * (20 * n - 10)
    | .rNode i idx => M_base * (if i.val = 0 then 20 * n - 11 else 20 * (n - i.val) - 11) +
        (7 * i.val + 6 - idx.val)
    | .cNode i idx => M_base * (rkMain (.b i.1) + 1) + (7 * i.1.val + 3 - idx.val)
    | .epsNode e idx => M_base * (rkMain (robustEpsTarget e) + 1) + (100 * n + 1 - idx.val)
    | .epsExit e => M_base * (rkMain (robustEpsTarget e) + 1)
    | .pNode i j idx => M_base * (rkMain (.b ⟨0, by omega⟩) + 1) + (4 * j.1.val + 3 - idx.val)
    | .deltaNode _ _ => M_base * (rkMain (.b ⟨0, by omega⟩) + 1)
    | .alphaNode i idx => M_base * (rkMain (.bPlus i) + 1) + (1000 * n + 2 - idx.val)
  refine M'.isProper_of_rank π' rk fun s hs ↦ ?_
  have hs' : s ∉ (robustMDP n hn).sinks := by rwa [← hpert.1]
  cases s with
  | b0Plus =>
    refine ⟨.rNode ⟨0, by omega⟩ ⟨0, by omega⟩, hprob_det _ _ _ (by simp [robustMDP]), .inr ?_⟩
    have hmul : M_base * (20 * n - 10) = M_base * (20 * n - 11) + M_base := by
      rw [show 20 * n - 10 = (20 * n - 11) + 1 by omega, Nat.mul_succ]
    simp only [rk, ↓reduceIte]; dsimp [M_base] at hmul ⊢; omega
  | rNode i idx =>
    refine ⟨robustRNext i idx, hqRC_pos _ _ _ ?_, .inr ?_⟩
    · have hne : robustRNext i idx ≠ robustRStart i := by
        unfold robustRNext robustRStart; split_ifs <;> simp
      simp [robustMDP, hne]
    · unfold robustRNext; split_ifs with h1
      · simp only [rk]; omega
      · simp only [rk]
        have hlt : rkMain (.d i.succ) <
            (if i.val = 0 then 20 * n - 11 else 20 * (n - i.val) - 11) := by
          simp only [rkMain, Fin.val_succ]; split_ifs <;> have := i.isLt <;> omega
        exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt (by dsimp [M_base]; omega))
          (Nat.le_add_right _ _)
  | cNode i idx =>
    refine ⟨robustCNext i idx, hqRC_pos _ _ _ ?_, .inr ?_⟩
    · have hne : robustCNext i idx ≠ .main (.bMinus i) := by
        unfold robustCNext; split_ifs <;> simp
      simp [robustMDP, hne]
    · unfold robustCNext; split_ifs with h1
      · simp only [rk]; omega
      · simp only [rk]; have := idx.isLt
        have hmul : M_base * (rkMain (.b i.1) + 1) = M_base * rkMain (.b i.1) + M_base :=
          Nat.mul_succ _ _
        dsimp [M_base] at hmul ⊢; omega
  | epsNode e idx =>
    refine ⟨robustEpsNext e idx, hqEps_pos _ _ _ ?_, .inr ?_⟩
    · have hne : robustEpsNext e idx ≠ .main (robustEpsTarget e) := by
        unfold robustEpsNext; split_ifs <;> simp
      simp [robustMDP, hne]
    · unfold robustEpsNext; split_ifs with h1
      · simp only [rk]; omega
      · simp only [rk]; have := idx.isLt; omega
  | epsExit e =>
    refine ⟨.main (robustEpsTarget e), hprob_det _ _ _ (by simp [robustMDP]), .inr ?_⟩
    simp only [rk]
    have hmul : M_base * (rkMain (robustEpsTarget e) + 1) =
        M_base * rkMain (robustEpsTarget e) + M_base := Nat.mul_succ _ _
    dsimp [M_base] at hmul ⊢; omega
  | pNode i j idx =>
    refine ⟨robustPNext i j idx, hqProb_pos _ _ _ ?_, .inr ?_⟩
    · have hne : robustPNext i j idx ≠ .main (.b i.1) := by
        unfold robustPNext; split_ifs <;> simp
      simp [robustMDP, hne]
    · unfold robustPNext; split_ifs with h1
      · simp only [rk]; omega
      · simp only [rk]; have := idx.isLt; omega
  | deltaNode i j =>
    refine ⟨.main (.b ⟨0, by omega⟩), hprob_det _ _ _ (by simp [robustMDP]), .inr ?_⟩
    simp only [rk]
    have hmul : M_base * (rkMain (.b ⟨0, by omega⟩) + 1) =
        M_base * rkMain (.b ⟨0, by omega⟩) + M_base := Nat.mul_succ _ _
    dsimp [M_base] at hmul ⊢; omega
  | alphaNode i idx =>
    refine ⟨robustAlphaNext i idx, hqProb_pos _ _ _ ?_, .inr ?_⟩
    · have hne : robustAlphaNext i idx ≠ .main (.b i.1) := by
        unfold robustAlphaNext; split_ifs <;> simp
      simp [robustMDP, hne]
    · unfold robustAlphaNext; split_ifs with h1
      · simp only [rk]; omega
      · simp only [rk]; have := idx.isLt
        have hmul : M_base * (rkMain (.bPlus i) + 1) =
            M_base * rkMain (.bPlus i) + M_base := Nat.mul_succ _ _
        dsimp [M_base] at hmul ⊢; omega
  | main fs =>
    cases fs with
    | sink => exact absurd (by simp [robustMDP]) hs'
    | bMinus i =>
      refine ⟨.cNode i ⟨0, by omega⟩, hprob_det _ _ _ (by simp [robustMDP]), .inr ?_⟩
      simp only [rk, rkMain, show i.1.val ≠ 0 by have := i.2; omega, ↓reduceIte]
      have _hsub_lt : 7 * i.1.val + 3 < M_base := by have := i.1.isLt; dsimp [M_base]; omega
      split_ifs with hB
      · have h2 : M_base * (20 * (n - i.1.val) + 3) =
            M_base * (20 * (n - i.1.val) + 2) + M_base := Nat.mul_succ _ _
        rw [show 20 * (n - i.1.val) + 1 + 1 = 20 * (n - i.1.val) + 2 by omega]; omega
      · have h2 : M_base * (20 * n + 27) = M_base * (20 * n + 26) + M_base := Nat.mul_succ _ _
        rw [show 20 * n + 25 + 1 = 20 * n + 26 by omega]; omega
    | bPlus i =>
      refine ⟨.rNode i.1 ⟨0, by omega⟩, hprob_det _ _ _ (by simp [robustMDP]), .inr ?_⟩
      simp only [rk, rkMain, show i.1.val ≠ 0 by have := i.2; omega, ↓reduceIte]
      have _hsub_lt : 7 * i.1.val + 6 < M_base := by have := i.1.isLt; dsimp [M_base]; omega
      have h1 : M_base * (20 * (n - i.1.val) - 10) =
          M_base * (20 * (n - i.1.val) - 11) + M_base := by
        rw [show 20 * (n - i.1.val) - 10 = (20 * (n - i.1.val) - 11) + 1 by
          have := i.1.isLt; omega, Nat.mul_succ]
      omega
    | w i =>
      by_cases hi : i.val < n
      · let ii : Fin n := ⟨i.val, hi⟩
        have hieq : i = ii.castSucc := Fin.ext rfl; rw [hieq] at hi ⊢
        cases hact : fullWAct πF ii with
        | none =>
          refine ⟨.main .sink, hprob_det _ _ _ ?_, .inr ?_⟩
          · have h1 : π' (.main (.w ii.castSucc)) = mkFullWAct ii none := by
              rw [← hact]; exact (fullWAct_mk πF ii).symm
            rw [h1]; exact robustMDP_prob_w_none hn ii
          · simp only [rk, rkMain, Fin.val_castSucc, ii.isLt, ↓reduceIte, mul_zero]
            exact Nat.mul_pos (by dsimp [M_base]; omega) (by omega)
        | some ℓ =>
          refine ⟨.main (fullBitEntry ℓ.1), hprob_det _ _ _ ?_, .inr ?_⟩
          · have h1 : π' (.main (.w ii.castSucc)) = mkFullWAct ii (some ℓ) := by
              rw [← hact]; exact (fullWAct_mk πF ii).symm
            rw [h1]; exact robustMDP_prob_w_some hn ii ℓ
          · have hBℓ := hw ii ℓ hact
            have hlt : rkMain (fullBitEntry ℓ.1) < rkMain (.w ii.castSucc) := by
              have := ℓ.2; have := ℓ.1.isLt
              by_cases hℓ : 0 < ℓ.1.val
              · rw [fullBitEntry_of_pos hℓ]; simp [rkMain, hBℓ]; omega
              · rw [fullBitEntry_of_zero (by omega)]; simp [rkMain, hBℓ]; omega
            exact Nat.mul_lt_mul_of_pos_left hlt (by dsimp [M_base]; omega)
      · refine ⟨.main .sink, hprob_det _ _ _ (by simp [robustMDP, hi]), .inr ?_⟩
        simp only [rk, rkMain, hi, ↓reduceIte, mul_zero]
        exact Nat.mul_pos (by dsimp [M_base]; omega) (by omega)
    | c i =>
      by_cases hi : i.val < n
      · let ii : Fin n := ⟨i.val, hi⟩
        have hieq : i = ii.castSucc := Fin.ext rfl; rw [hieq] at hi ⊢
        cases hact : fullCAct πF ii with
        | false =>
          refine ⟨.main (.w ii.succ), hprob_det _ _ _ ?_, .inr ?_⟩
          · have h1 : π' (.main (.c ii.castSucc)) = mkFullCAct ii false := by
              rw [← hact]; exact (fullCAct_mk πF ii).symm
            rw [h1]; exact robustMDP_prob_c_false hn ii
          · have hlt : rkMain (.w ii.succ) < rkMain (.c ii.castSucc) := by
              simp only [rkMain, Fin.val_succ, Fin.val_castSucc, ii.isLt, ↓reduceIte]
              split_ifs <;> omega
            exact Nat.mul_lt_mul_of_pos_left hlt (by dsimp [M_base]; omega)
        | true =>
          refine ⟨.epsNode (.c ii) ⟨0, by omega⟩, hprob_det _ _ _ ?_, .inr ?_⟩
          · have h1 : π' (.main (.c ii.castSucc)) = mkFullCAct ii true := by
              rw [← hact]; exact (fullCAct_mk πF ii).symm
            rw [h1]; exact robustMDP_prob_c_true hn ii
          · have hBii := hc ii hact
            have hlt : rkMain (robustEpsTarget (.c ii)) + 1 < rkMain (.c ii.castSucc) := by
              dsimp only [robustEpsTarget]
              by_cases hii : 0 < ii.val
              · rw [fullBitEntry_of_pos hii]; simp [rkMain, hBii]
              · rw [fullBitEntry_of_zero (by omega)]; simp [rkMain, hBii]
            have hmul := Nat.mul_le_mul_left M_base hlt
            have hmul2 : M_base * (rkMain (robustEpsTarget (.c ii)) + 1 + 1) =
                M_base * (rkMain (robustEpsTarget (.c ii)) + 1) + M_base := Nat.mul_succ _ _
            simp only [rk, Nat.sub_zero]; dsimp [M_base] at hmul hmul2 ⊢; omega
      · refine ⟨.epsNode .cTop ⟨0, by omega⟩, hprob_det _ _ _ (by simp [robustMDP, hi]), .inr ?_⟩
        simp only [rk, robustEpsTarget, rkMain, hi, ↓reduceIte, Nat.sub_zero]
        dsimp [M_base]; omega
    | d i =>
      by_cases hi : i.val < n
      · let ii : Fin n := ⟨i.val, hi⟩
        have hieq : i = ii.castSucc := Fin.ext rfl; rw [hieq] at hi ⊢
        cases hact : fullDAct πF ii with
        | false =>
          refine ⟨.main (.w ii.succ), hprob_det _ _ _ ?_, .inr ?_⟩
          · have h1 : π' (.main (.d ii.castSucc)) = mkFullDAct ii false := by
              rw [← hact]; exact (fullDAct_mk πF ii).symm
            rw [h1]; exact robustMDP_prob_d_false hn ii
          · have hlt : rkMain (.w ii.succ) < rkMain (.d ii.castSucc) := by
              simp only [rkMain, Fin.val_succ, Fin.val_castSucc, ii.isLt, ↓reduceIte]
              split_ifs <;> omega
            exact Nat.mul_lt_mul_of_pos_left hlt (by dsimp [M_base]; omega)
        | true =>
          refine ⟨.epsNode (.d ii) ⟨0, by omega⟩, hprob_det _ _ _ ?_, .inr ?_⟩
          · have h1 : π' (.main (.d ii.castSucc)) = mkFullDAct ii true := by
              rw [← hact]; exact (fullDAct_mk πF ii).symm
            rw [h1]; exact robustMDP_prob_d_true hn ii
          · have hlt : rkMain (robustEpsTarget (.d ii)) + 1 < rkMain (.d ii.castSucc) := by
              simp [robustEpsTarget, rkMain]
            have hmul := Nat.mul_le_mul_left M_base hlt
            have hmul2 : M_base * (rkMain (robustEpsTarget (.d ii)) + 1 + 1) =
                M_base * (rkMain (robustEpsTarget (.d ii)) + 1) + M_base := Nat.mul_succ _ _
            simp only [rk, Nat.sub_zero]; dsimp [M_base] at hmul hmul2 ⊢; omega
      · refine ⟨.epsNode .dTop ⟨0, by omega⟩, hprob_det _ _ _ (by simp [robustMDP, hi]), .inr ?_⟩
        simp only [rk, robustEpsTarget, rkMain, hi, ↓reduceIte, Nat.sub_zero, Fin.val_last,
          lt_irrefl]
        have hmul : M_base * 6 = M_base * (3 + 1) + M_base + M_base := by ring
        dsimp [M_base] at hmul ⊢; omega
    | b i =>
      by_cases hi : 0 < i.val
      · cases hact : fullBAct πF i hi with
        | none =>
          refine ⟨.alphaNode ⟨i, hi⟩ ⟨0, by omega⟩, hprob_det _ _ _ ?_, .inr ?_⟩
          · have h1 : π' (.main (.b i)) = mkFullBAct i hi none := by
              rw [← hact]; exact (fullBAct_mk πF i hi).symm
            rw [h1]; exact robustMDP_prob_b_none hn i hi
          · have hlt : rkMain (.bPlus ⟨i, hi⟩) + 1 < rkMain (.b i) := by
              simp only [rkMain, show i.val ≠ 0 by omega, ↓reduceIte]
              split_ifs <;> have := i.isLt <;> omega
            have hmul := Nat.mul_le_mul_left M_base hlt
            have hmul2 : M_base * (rkMain (.bPlus ⟨i, hi⟩) + 1 + 1) =
                M_base * (rkMain (.bPlus ⟨i, hi⟩) + 1) + M_base := Nat.mul_succ _ _
            simp only [rk, Nat.sub_zero]; dsimp [M_base] at hmul hmul2 ⊢; omega
        | some j =>
          have hBf : B' i = false := by
            by_contra hBt; have hBt' : B' i = true := by cases h : B' i <;> simp_all
            have hnone := hb i hi hBt'; dsimp only [πF] at hact
            rw [hact] at hnone; exact Option.some_ne_none _ hnone
          by_cases hj0 : j.val = 0
          · have hjz : j = 0 := Fin.ext hj0
            refine ⟨.main (.w 0), hprob_det _ _ _ ?_, .inr ?_⟩
            · have h1 : π' (.main (.b i)) = mkFullBAct i hi (some 0) := by
                rw [← hjz, ← hact]; exact (fullBAct_mk πF i hi).symm
              rw [h1]; exact robustMDP_prob_b_zero hn i hi
            · have hlt : rkMain (.w 0) < rkMain (.b i) := by
                simp [rkMain, hBf, show i.val ≠ 0 by omega, show 0 < n by omega]
              exact Nat.mul_lt_mul_of_pos_left hlt (by dsimp [M_base]; omega)
          · refine ⟨.pNode ⟨i, hi⟩ ⟨j, Nat.pos_of_ne_zero hj0⟩ ⟨0, by omega⟩,
              hprob_det _ _ _ ?_, .inr ?_⟩
            · have h1 : π' (.main (.b i)) = mkFullBAct i hi (some j) := by
                rw [← hact]; exact (fullBAct_mk πF i hi).symm
              rw [h1]; exact robustMDP_prob_b_pos hn i hi hj0
            · have hlt : rkMain (.b ⟨0, by omega⟩) + 1 < rkMain (.b i) := by
                simp only [rkMain, hBf, Bool.false_eq_true, ↓reduceIte, show i.val ≠ 0 by omega]
                split_ifs <;> omega
              have hsub_lt : 4 * j.val + 3 < M_base := by
                have := j.isLt; have := fullGadgetCount_eq i.val; have := i.isLt
                dsimp [M_base]; omega
              have hmul := Nat.mul_le_mul_left M_base hlt
              have hmul2 : M_base * (rkMain (.b ⟨0, by omega⟩) + 1 + 1) =
                  M_base * (rkMain (.b ⟨0, by omega⟩) + 1) + M_base := Nat.mul_succ _ _
              simp only [rk, Nat.sub_zero]; dsimp [M_base] at hmul hmul2 ⊢; omega
      · have hn0 : 0 < n := by omega
        have hi_eq : i = ⟨0, hn0⟩ := Fin.ext (by simp; omega); clear hs hs'; subst hi_eq
        cases hact : fullB0Act hn0 πF with
        | false =>
          have hBf : B' ⟨0, hn0⟩ = false := by
            by_contra hBt
            have hBt' : B' ⟨0, hn0⟩ = true := by cases h : B' ⟨0, hn0⟩ <;> simp_all
            have htrue := hb0 hn0 hBt'; dsimp only [πF] at hact
            rw [hact] at htrue; exact Bool.false_ne_true htrue
          refine ⟨.main (.w ⟨1, by omega⟩), hprob_det _ _ _ ?_, .inr ?_⟩
          · have h1 : π' (.main (.b ⟨0, hn0⟩)) = mkFullB0Act hn0 false := by
              rw [← hact]; exact (fullB0Act_mk hn0 πF).symm
            rw [h1]; exact robustMDP_prob_b0_false hn
          · have hlt : rkMain (.w ⟨1, by omega⟩) < rkMain (.b ⟨0, hn0⟩) := by
              simp [rkMain, hBf, show 1 < n by omega]
            exact Nat.mul_lt_mul_of_pos_left hlt (by dsimp [M_base]; omega)
        | true =>
          refine ⟨.b0Plus, hprob_det _ _ _ ?_, .inr ?_⟩
          · have h1 : π' (.main (.b ⟨0, hn0⟩)) = mkFullB0Act hn0 true := by
              rw [← hact]; exact (fullB0Act_mk hn0 πF).symm
            rw [h1]; exact robustMDP_prob_b0_true hn
          · simp only [rk, rkMain, ↓reduceIte]
            refine Nat.mul_lt_mul_of_pos_left ?_ (by dsimp [M_base]; omega)
            split_ifs <;> omega

end Papers.arxiv_2212_00083
