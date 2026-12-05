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

public import Papers.arxiv_2212_02370.Verification

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

/-!
# The 3-Way Modified Round-Robin Algorithm (`RR`, Lemma 5 and Theorem 1)

Formalization of Algorithm 2 (`strategyRR`), Lemma 5 (`lemma:6-approx-verification`), and
Theorem 1 (`theorem:1`) from Naifeng Liu, "Two 6-approximation Algorithms for the Stochastic
Score Classification Problem" (`arXiv:2212.02370`, Section 3.1).

## Main definitions

- `nextUntested`: first variable in a permutation `P` not yet in the tested list `seq`.
- `RRState`, `rrStep`, `rrState`, `rrOrder`: state transition and variable ordering produced by
  the 3-way modified round-robin algorithm `RR` over `(P₀, P₁, P_c)`.
- `strategyRR`: Algorithm 2 (`alg:RR`), the non-adaptive evaluation strategy following `rrOrder`.

## Main results

- `isNonAdaptive_strategyRR` and `isEvaluationStrategy_strategyRR`: `RR` is a valid non-adaptive
  evaluation strategy for `f`.
- `treeCost_strategyRR_le_three_mul_strategyV`: pointwise bound `C_j(RR, a) ≤ 3 * C_j(V_j, a)`
  for every `a ∈ M_j`.
- `verifyCost_strategyRR_le_six_mul_opt` (Lemma 5, `lemma:6-approx-verification`):
  `E_j(RR) ≤ 6 * E_j(OPT_j)`.
- `evalCost_strategyRR_le_six_mul_opt` (Theorem 1, `theorem:1`):
  `E(RR) ≤ 6 * E(OPT)`.
-/

public section

namespace Papers.arxiv_2212_02370

open Cslib Cslib.BitString Cslib.DecisionTree

section UntestedSelectionHelpers

variable {n B : ℕ}

/-- First element of `P` not belonging to `tested` (defaulting to `⟨0, _⟩` only when all elements
of `P` are already in `tested`). -/
def nextUntested (P tested : List (Fin n)) (h : ∃ x ∈ P, x ∉ tested) : Fin n :=
  match hf : P.find? (fun x ↦ decide (x ∉ tested)) with
  | some x => x
  | none =>
      absurd (List.find?_eq_none.mp hf) (by
        push Not
        obtain ⟨x, hxP, hxt⟩ := h
        exact ⟨x, hxP, by simp [hxt]⟩)

/-- `nextUntested P tested h` belongs to `P`. -/
theorem nextUntested_mem (P tested : List (Fin n)) (h : ∃ x ∈ P, x ∉ tested) :
    nextUntested P tested h ∈ P := by
  unfold nextUntested
  split
  next x hx => exact List.mem_of_find?_eq_some hx
  next hf =>
    exfalso
    obtain ⟨x, hxP, hxt⟩ := h
    exact absurd (List.find?_eq_none.mp hf x hxP) (by simp [hxt])

/-- `nextUntested P tested h` does not belong to `tested`. -/
theorem nextUntested_notMem (P tested : List (Fin n)) (h : ∃ x ∈ P, x ∉ tested) :
    nextUntested P tested h ∉ tested := by
  unfold nextUntested
  split
  next x hx =>
    have := List.find?_some hx
    simpa using this
  next hf =>
    exfalso
    obtain ⟨x, hxP, hxt⟩ := h
    exact absurd (List.find?_eq_none.mp hf x hxP) (by simp [hxt])

/-- Every element strictly preceding `nextUntested P tested h` in `P` belongs to `tested`. -/
theorem mem_tested_of_idxOf_lt_nextUntested {P tested : List (Fin n)}
    (h : ∃ x ∈ P, x ∉ tested) {y : Fin n} (hyP : y ∈ P)
    (hlt : P.idxOf y < P.idxOf (nextUntested P tested h)) :
    y ∈ tested := by
  unfold nextUntested at hlt
  split at hlt
  next x hx =>
    clear h
    induction P with
    | nil => simp at hyP
    | cons a rest ih =>
      simp only [List.find?_cons] at hx
      by_cases ha : a ∈ tested
      · simp only [ha, not_true_eq_false, decide_false] at hx
        by_cases hya : y = a
        · exact hya ▸ ha
        · have hxa : x ≠ a := fun h ↦ by
            have := List.find?_some hx
            simp [h, ha] at this
          rw [List.idxOf_cons_ne _ (Ne.symm hya), List.idxOf_cons_ne _ (Ne.symm hxa)] at hlt
          exact ih ((List.mem_cons.mp hyP).resolve_left hya) hx (Nat.lt_of_succ_lt_succ hlt)
      · simp only [ha, not_false_eq_true, decide_true, Option.some.injEq] at hx
        subst hx
        rw [List.idxOf_cons_self] at hlt
        omega
  next hf =>
    exfalso
    obtain ⟨x, hxP, hxt⟩ := h
    exact absurd (List.find?_eq_none.mp hf x hxP) (by simp [hxt])

/-- `nextUntested P tested h` has the minimum index in `P` among all elements of `P` not in
`tested`. -/
theorem idxOf_nextUntested_le {P tested : List (Fin n)} (h : ∃ x ∈ P, x ∉ tested)
    {y : Fin n} (hyP : y ∈ P) (hyt : y ∉ tested) :
    P.idxOf (nextUntested P tested h) ≤ P.idxOf y := by
  by_contra hgt
  push Not at hgt
  exact hyt (mem_tested_of_idxOf_lt_nextUntested h hyP hgt)

/-- If `P` is `Pairwise R` and `x` precedes `y` in `P`, then `R x y`. -/
theorem rel_of_idxOf_lt {R : Fin n → Fin n → Prop} {P : List (Fin n)}
    (hP : P.Pairwise R) {x y : Fin n} (hx : x ∈ P) (hy : y ∈ P)
    (hlt : P.idxOf x < P.idxOf y) : R x y := by
  have hx_lt : P.idxOf x < P.length := List.idxOf_lt_length_iff.mpr hx
  have hy_lt : P.idxOf y < P.length := List.idxOf_lt_length_iff.mpr hy
  have hget := List.pairwise_iff_getElem.mp hP (P.idxOf x) (P.idxOf y) hx_lt hy_lt hlt
  rwa [List.getElem_idxOf hx_lt, List.getElem_idxOf hy_lt] at hget

/-- If `P` is `Nodup`, `Pairwise R` with reflexive `R`, and `idxOf x ≤ idxOf y`, then `R x y`. -/
theorem rel_of_idxOf_le {R : Fin n → Fin n → Prop} {P : List (Fin n)}
    (hP : P.Pairwise R) (hrefl : ∀ z, R z z) {x y : Fin n} (hx : x ∈ P) (hy : y ∈ P)
    (hle : P.idxOf x ≤ P.idxOf y) : R x y := by
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact rel_of_idxOf_lt hP hx hy hlt
  · have hx_lt : P.idxOf x < P.length := List.idxOf_lt_length_iff.mpr hx
    have hy_lt : P.idxOf y < P.length := List.idxOf_lt_length_iff.mpr hy
    have hxy : x = y := by
      rw [← List.getElem_idxOf hx_lt, ← List.getElem_idxOf hy_lt]
      congr 1
    rw [hxy]
    exact hrefl y

/-- Existence of an untested element in any permutation `P` of `List.finRange n` whenever
`tested.length < n`. -/
theorem exists_untested_of_length_lt {P tested : List (Fin n)}
    (hP : P.Perm (List.finRange n)) (hlen : tested.length < n) :
    ∃ x ∈ P, x ∉ tested := by
  by_contra hall
  push Not at hall
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ tested.toFinset := by
    intro x _
    exact List.mem_toFinset.mpr (hall x (hP.mem_iff.mpr (List.mem_finRange x)))
  have hcard : n ≤ tested.toFinset.card := by
    simpa [Fintype.card_fin] using Finset.card_le_card hsub
  have hle : tested.toFinset.card ≤ tested.length := List.toFinset_card_le tested
  omega

/-- Key cost-monotonicity property of the three sorted sequences `(P₀, P₁, P_c)`:
if `x` is the first untested variable in BOTH `P₀` and `P₁`, then `c x ≤ c y` for every
untested variable `y`. -/
theorem cost_le_of_head_P0_and_P1 (inst : SSClassInstance n B) {tested : List (Fin n)}
    (h0 : ∃ x ∈ permP0 inst, x ∉ tested) (h1 : ∃ x ∈ permP1 inst, x ∉ tested)
    (heq : nextUntested (permP0 inst) tested h0 = nextUntested (permP1 inst) tested h1)
    {y : Fin n} (hyt : y ∉ tested) :
    inst.cost (nextUntested (permP0 inst) tested h0) ≤ inst.cost y := by
  set x := nextUntested (permP0 inst) tested h0
  have hx0 : x ∈ permP0 inst := nextUntested_mem _ _ h0
  have hx1 : x ∈ permP1 inst := mem_permP1 inst x
  have hy0 : y ∈ permP0 inst := mem_permP0 inst y
  have hy1 : y ∈ permP1 inst := mem_permP1 inst y
  have hle0 : (permP0 inst).idxOf x ≤ (permP0 inst).idxOf y :=
    idxOf_nextUntested_le h0 hy0 hyt
  have hle1 : (permP1 inst).idxOf x ≤ (permP1 inst).idxOf y := by
    rw [heq]
    exact idxOf_nextUntested_le h1 hy1 hyt
  have hr0 : (1 - inst.prob y) / inst.cost y ≤ (1 - inst.prob x) / inst.cost x := by
    have hmul := (relP0_iff_mul inst x y).mp
      (rel_of_idxOf_le (pairwise_permP0 inst) (relP0_refl inst) hx0 hy0 hle0)
    rw [div_le_div_iff₀ (inst.cost_pos y) (inst.cost_pos x)]
    linarith
  have hr1 : inst.prob y / inst.cost y ≤ inst.prob x / inst.cost x := by
    have hmul := (relP1_iff_mul inst x y).mp
      (rel_of_idxOf_le (pairwise_permP1 inst) (relP1_refl inst) hx1 hy1 hle1)
    rw [div_le_div_iff₀ (inst.cost_pos y) (inst.cost_pos x)]
    linarith
  have hsum : 1 / inst.cost y ≤ 1 / inst.cost x := by
    have hadd := add_le_add hr0 hr1
    have hL : (1 - inst.prob y) / inst.cost y + inst.prob y / inst.cost y = 1 / inst.cost y := by
      rw [← add_div, sub_add_cancel]
    have hR : (1 - inst.prob x) / inst.cost x + inst.prob x / inst.cost x = 1 / inst.cost x := by
      rw [← add_div, sub_add_cancel]
    linarith
  have hcx := inst.cost_pos x
  have hcy := inst.cost_pos y
  have hmul := (div_le_div_iff₀ hcy hcx).mp hsum
  linarith

/-- If `x` is the first untested variable in `P_c`, then `c x ≤ c y` for every untested `y`. -/
theorem cost_le_of_head_Pc (inst : SSClassInstance n B) {tested : List (Fin n)}
    (hc : ∃ x ∈ permPc inst, x ∉ tested) {y : Fin n} (hyt : y ∉ tested) :
    inst.cost (nextUntested (permPc inst) tested hc) ≤ inst.cost y :=
  rel_of_idxOf_le (pairwise_permPc inst) (fun _ ↦ le_rfl)
    (nextUntested_mem _ _ hc) (mem_permPc inst y)
    (idxOf_nextUntested_le hc (mem_permPc inst y) hyt)

/-- Membership in a filtered prefix `(P.filter (· ∉ A)).take m` is downward-closed with respect
to index in `P` among elements outside `A`. -/
theorem mem_take_filter_of_idxOf_le {P : List (Fin n)} (hP : P.Nodup) (A : List (Fin n))
    (m : ℕ) {x u : Fin n} (hxP : x ∈ P) (hxA : x ∉ A) (hu : u ∈ (P.filter (· ∉ A)).take m)
    (hle : P.idxOf x ≤ P.idxOf u) :
    x ∈ (P.filter (· ∉ A)).take m := by
  have hu_filt : u ∈ P.filter (· ∉ A) := List.mem_of_mem_take hu
  have huP : u ∈ P := (List.mem_filter.mp hu_filt).1
  have hx_filt : x ∈ P.filter (· ∉ A) := List.mem_filter.mpr ⟨hxP, by simp [hxA]⟩
  have hidx_filt : (P.filter (· ∉ A)).idxOf x ≤ (P.filter (· ∉ A)).idxOf u := by
    clear hu hu_filt hx_filt
    induction P with
    | nil => simp at hxP
    | cons a rest ih =>
      rw [List.nodup_cons] at hP
      by_cases hax : a = x
      · subst hax
        simp [hxA]
      · by_cases hau : a = u
        · subst hau
          rw [List.idxOf_cons_self] at hle
          rw [List.idxOf_cons_ne _ hax] at hle
          omega
        · rw [List.idxOf_cons_ne _ hax, List.idxOf_cons_ne _ hau] at hle
          have hx_r : x ∈ rest := (List.mem_cons.mp hxP).resolve_left (Ne.symm hax)
          have hu_r : u ∈ rest := (List.mem_cons.mp huP).resolve_left (Ne.symm hau)
          have hsub := ih hP.2 hx_r (Nat.le_of_succ_le_succ hle) hu_r
          by_cases haA : a ∈ A
          · simpa [List.filter_cons, haA] using hsub
          · simp only [List.filter_cons, haA, not_false_eq_true, decide_true, ↓reduceIte]
            rw [List.idxOf_cons_ne _ hax, List.idxOf_cons_ne _ hau]
            exact Nat.succ_le_succ hsub
  have hnd_filt : (P.filter (· ∉ A)).Nodup := hP.filter _
  have hu_lt : (P.filter (· ∉ A)).idxOf u < m := by
    obtain ⟨k, hk_lt, hget⟩ := List.getElem_of_mem hu
    have hk_min : k < min m (P.filter (· ∉ A)).length := by
      rwa [List.length_take] at hk_lt
    have hk_len : k < (P.filter (· ∉ A)).length := lt_of_lt_of_le hk_min (Nat.min_le_right _ _)
    have hk_m : k < m := lt_of_lt_of_le hk_min (Nat.min_le_left _ _)
    have hget' : (P.filter (· ∉ A))[k]'hk_len = u := by
      rwa [List.getElem_take] at hget
    have hidx_eq : (P.filter (· ∉ A)).idxOf u = k := by
      rw [← hget', List.Nodup.idxOf_getElem hnd_filt]
    omega
  have hx_lt_m : (P.filter (· ∉ A)).idxOf x < m := lt_of_le_of_lt hidx_filt hu_lt
  have hx_lt_len : (P.filter (· ∉ A)).idxOf x < (P.filter (· ∉ A)).length :=
    List.idxOf_lt_length_iff.mpr hx_filt
  have hx_lt_take : (P.filter (· ∉ A)).idxOf x < ((P.filter (· ∉ A)).take m).length := by
    rw [List.length_take]
    exact lt_min hx_lt_m hx_lt_len
  have hget : ((P.filter (· ∉ A)).take m)[(P.filter (· ∉ A)).idxOf x]'hx_lt_take = x := by
    rw [List.getElem_take, List.getElem_idxOf hx_lt_len]
  rw [← hget]
  exact List.getElem_mem hx_lt_take

/-- Membership in a prefix `P.take m` is downward-closed with respect to index in `P`. -/
theorem mem_take_of_idxOf_le {P : List (Fin n)} (hP : P.Nodup) (m : ℕ) {x u : Fin n}
    (hxP : x ∈ P) (hu : u ∈ P.take m) (hle : P.idxOf x ≤ P.idxOf u) :
    x ∈ P.take m := by
  have hfilt : P.filter (· ∉ ([] : List (Fin n))) = P := by simp
  simpa [hfilt] using mem_take_filter_of_idxOf_le hP [] m hxP (by simp) (by simpa [hfilt] using hu)
    hle

end UntestedSelectionHelpers

section ThreeWayRRAlgorithm

variable {n B : ℕ} (inst : SSClassInstance n B)

/-- Execution state of the 3-way modified round-robin algorithm `RR` (Algorithm 2):
`seq` is the ordered list of tested variables, and `s0`, `s1`, `sc` partition the tested
variables by the sequence (`P₀`, `P₁`, `P_c`) from which each was selected. -/
@[ext]
structure RRState (n : ℕ) where
  /-- Ordered list of tested variables. -/
  seq : List (Fin n)
  /-- Variables selected from `P₀`. -/
  s0 : Finset (Fin n)
  /-- Variables selected from `P₁`. -/
  s1 : Finset (Fin n)
  /-- Variables selected from `P_c`. -/
  sc : Finset (Fin n)

/-- Accumulated cost `K₀` on sequence `P₀`. -/
def RRState.cost0 (s : RRState n) : ℝ := ∑ i ∈ s.s0, inst.cost i

/-- Accumulated cost `K₁` on sequence `P₁`. -/
def RRState.cost1 (s : RRState n) : ℝ := ∑ i ∈ s.s1, inst.cost i

/-- Accumulated cost `K_c` on sequence `P_c`. -/
def RRState.costC (s : RRState n) : ℝ := ∑ i ∈ s.sc, inst.cost i

/-- One step of the 3-way modified round-robin algorithm `RR` (Algorithm 2, lines 167–182). -/
noncomputable def rrStep (s : RRState n) : RRState n := by
  classical
  exact
    if h : s.seq.length < n then
      let x0 := nextUntested (permP0 inst) s.seq (exists_untested_of_length_lt (permP0_perm inst) h)
      let x1 := nextUntested (permP1 inst) s.seq (exists_untested_of_length_lt (permP1_perm inst) h)
      let xc := nextUntested (permPc inst) s.seq (exists_untested_of_length_lt (permPc_perm inst) h)
      let v0 := s.cost0 inst + inst.cost x0
      let v1 := s.cost1 inst + inst.cost x1
      let vc := s.costC inst + inst.cost xc
      if v0 ≤ v1 ∧ v0 ≤ vc then
        ⟨s.seq ++ [x0], insert x0 s.s0, s.s1, s.sc⟩
      else if v1 ≤ vc then
        ⟨s.seq ++ [x1], s.s0, insert x1 s.s1, s.sc⟩
      else
        ⟨s.seq ++ [xc], s.s0, s.s1, insert xc s.sc⟩
    else s

/-- State of Algorithm 2 after `t` iterations. -/
noncomputable def rrState : ℕ → RRState n
  | 0 => ⟨[], ∅, ∅, ∅⟩
  | t + 1 => rrStep inst (rrState t)

/-- The complete permutation of variables produced by the 3-way modified round-robin algorithm
`RR` (`arXiv:2212.02370`, Algorithm 2). -/
noncomputable def rrOrder : List (Fin n) :=
  (rrState inst n).seq

/-- **Algorithm 2** (`alg:RR`, `arXiv:2212.02370`): the 3-way modified round-robin evaluation
strategy `RR`. -/
noncomputable def strategyRR : DecisionTree (Fin n) (Fin B) :=
  nonAdaptiveEvalTree inst (rrOrder inst)

/-- Structural invariants maintained by `rrState inst t` for all `t ≤ n`. -/
structure RRInv (t : ℕ) (s : RRState n) : Prop where
  /-- Exactly `t` variables have been selected. -/
  len : s.seq.length = t
  /-- No variable is selected twice. -/
  nodup : s.seq.Nodup
  /-- `s0`, `s1` are disjoint. -/
  disj01 : Disjoint s.s0 s.s1
  /-- `s0`, `sc` are disjoint. -/
  disj0c : Disjoint s.s0 s.sc
  /-- `s1`, `sc` are disjoint. -/
  disj1c : Disjoint s.s1 s.sc
  /-- The three queues partition `s.seq.toFinset`. -/
  union_eq : s.s0 ∪ s.s1 ∪ s.sc = s.seq.toFinset
  /-- Every variable in `s0` precedes every untested variable in `P₀`. -/
  ord0 : ∀ z ∈ s.s0, ∀ y, y ∉ s.seq → (permP0 inst).idxOf z < (permP0 inst).idxOf y
  /-- Every variable in `s1` precedes every untested variable in `P₁`. -/
  ord1 : ∀ z ∈ s.s1, ∀ y, y ∉ s.seq → (permP1 inst).idxOf z < (permP1 inst).idxOf y
  /-- Every variable in `sc` precedes every untested variable in `P_c`. -/
  ordc : ∀ z ∈ s.sc, ∀ y, y ∉ s.seq → (permPc inst).idxOf z < (permPc inst).idxOf y
  /-- Round-robin balance invariant: whenever `t < n`, every queue's accumulated cost is bounded
  by every queue's next prospective cost `K_q + c(x_q)`. -/
  bal : ∀ h : s.seq.length < n,
    let x0 := nextUntested (permP0 inst) s.seq (exists_untested_of_length_lt (permP0_perm inst) h)
    let x1 := nextUntested (permP1 inst) s.seq (exists_untested_of_length_lt (permP1_perm inst) h)
    let xc := nextUntested (permPc inst) s.seq (exists_untested_of_length_lt (permPc_perm inst) h)
    (s.cost0 inst ≤ s.cost0 inst + inst.cost x0 ∧
      s.cost1 inst ≤ s.cost0 inst + inst.cost x0 ∧
      s.costC inst ≤ s.cost0 inst + inst.cost x0) ∧
    (s.cost0 inst ≤ s.cost1 inst + inst.cost x1 ∧
      s.cost1 inst ≤ s.cost1 inst + inst.cost x1 ∧
      s.costC inst ≤ s.cost1 inst + inst.cost x1) ∧
    (s.cost0 inst ≤ s.costC inst + inst.cost xc ∧
      s.cost1 inst ≤ s.costC inst + inst.cost xc ∧
      s.costC inst ≤ s.costC inst + inst.cost xc)

/-- Every step of `rrState` preserves all structural and round-robin balance invariants. -/
theorem rrState_inv : ∀ t ≤ n, RRInv inst t (rrState inst t) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨rfl, List.nodup_nil, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
      Finset.disjoint_empty_left _, by simp [rrState],
      fun _ h ↦ absurd h (Finset.notMem_empty _),
      fun _ h ↦ absurd h (Finset.notMem_empty _),
      fun _ h ↦ absurd h (Finset.notMem_empty _), ?_⟩
    intro h
    dsimp only [RRState.cost0, RRState.cost1, RRState.costC, rrState]
    simp only [Finset.sum_empty, zero_add]
    exact ⟨⟨inst.cost_nonneg _, inst.cost_nonneg _, inst.cost_nonneg _⟩,
      ⟨inst.cost_nonneg _, inst.cost_nonneg _, inst.cost_nonneg _⟩,
      ⟨inst.cost_nonneg _, inst.cost_nonneg _, inst.cost_nonneg _⟩⟩
  | succ t ih =>
    intro htn
    have ht_lt : t < n := Nat.lt_of_succ_le htn
    have hinv := ih (Nat.le_of_succ_le htn)
    set s := rrState inst t
    have hslen : s.seq.length < n := by rw [hinv.len]; exact ht_lt
    have h0 := exists_untested_of_length_lt (permP0_perm inst) hslen
    have h1 := exists_untested_of_length_lt (permP1_perm inst) hslen
    have hc := exists_untested_of_length_lt (permPc_perm inst) hslen
    set x0 := nextUntested (permP0 inst) s.seq h0
    set x1 := nextUntested (permP1 inst) s.seq h1
    set xc := nextUntested (permPc inst) s.seq hc
    have hx0_nt : x0 ∉ s.seq := nextUntested_notMem _ _ h0
    have hx1_nt : x1 ∉ s.seq := nextUntested_notMem _ _ h1
    have hxc_nt : xc ∉ s.seq := nextUntested_notMem _ _ hc
    have hnot_s0 : ∀ x, x ∉ s.seq → x ∉ s.s0 := fun x hx hm ↦
      hx (List.mem_toFinset.mp
        (hinv.union_eq ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hm)))
    have hnot_s1 : ∀ x, x ∉ s.seq → x ∉ s.s1 := fun x hx hm ↦
      hx (List.mem_toFinset.mp
        (hinv.union_eq ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hm)))
    have hnot_sc : ∀ x, x ∉ s.seq → x ∉ s.sc := fun x hx hm ↦
      hx (List.mem_toFinset.mp (hinv.union_eq ▸ Finset.mem_union_right _ hm))
    have hbal := hinv.bal hslen
    -- Helper: after appending `picked` to `s.seq`, each untouched queue's prospective cost does
    -- not decrease!
    have hmono_next : ∀ (picked : Fin n),
        (picked = x0 ∨ picked = x1 ∨ picked = xc) →
        ∀ h' : (s.seq ++ [picked]).length < n,
          let x0' := nextUntested (permP0 inst) (s.seq ++ [picked])
            (exists_untested_of_length_lt (permP0_perm inst) h')
          let x1' := nextUntested (permP1 inst) (s.seq ++ [picked])
            (exists_untested_of_length_lt (permP1_perm inst) h')
          let xc' := nextUntested (permPc inst) (s.seq ++ [picked])
            (exists_untested_of_length_lt (permPc_perm inst) h')
          (picked ≠ x0 → x0' = x0) ∧
          (picked ≠ x1 → x1' = x1) ∧
          (picked ≠ xc → xc' = xc) ∧
          (picked = x0 → picked = x1 →
            inst.cost x0 ≤ inst.cost x1' ∧ inst.cost x1 ≤ inst.cost x0') ∧
          (picked = x0 → picked = xc →
            inst.cost x0 ≤ inst.cost xc' ∧ inst.cost xc ≤ inst.cost x0') ∧
          (picked = x1 → picked = xc →
            inst.cost x1 ≤ inst.cost xc' ∧ inst.cost xc ≤ inst.cost x1') := by
      intro picked _ h'
      set seq' := s.seq ++ [picked]
      have h0' := exists_untested_of_length_lt (permP0_perm inst) h'
      have h1' := exists_untested_of_length_lt (permP1_perm inst) h'
      have hc' := exists_untested_of_length_lt (permPc_perm inst) h'
      set x0' := nextUntested (permP0 inst) seq' h0'
      set x1' := nextUntested (permP1 inst) seq' h1'
      set xc' := nextUntested (permPc inst) seq' hc'
      have hnt_old : ∀ y, y ∉ seq' → y ∉ s.seq := fun y hy hm ↦
        hy (List.mem_append_left [picked] hm)
      have hsame : ∀ (P : List (Fin n)) (hP : P.Nodup) (ha : ∃ x ∈ P, x ∉ s.seq)
          (hb : ∃ x ∈ P, x ∉ seq'),
          picked ≠ nextUntested P s.seq ha →
          nextUntested P seq' hb = nextUntested P s.seq ha := by
        intro P hP ha hb hne
        have h1le : P.idxOf (nextUntested P seq' hb) ≤ P.idxOf (nextUntested P s.seq ha) := by
          refine idxOf_nextUntested_le hb (nextUntested_mem _ _ ha) ?_
          intro hmem
          rw [List.mem_append, List.mem_singleton] at hmem
          rcases hmem with hmem | heq
          · exact nextUntested_notMem _ _ ha hmem
          · exact hne heq.symm
        have h2le : P.idxOf (nextUntested P s.seq ha) ≤ P.idxOf (nextUntested P seq' hb) :=
          idxOf_nextUntested_le ha (nextUntested_mem _ _ hb)
            (hnt_old _ (nextUntested_notMem _ _ hb))
        have heq_idx := le_antisymm h1le h2le
        have hlt1 := List.idxOf_lt_length_iff.mpr (nextUntested_mem _ _ hb)
        have hlt2 := List.idxOf_lt_length_iff.mpr (nextUntested_mem _ _ ha)
        rw [← List.getElem_idxOf hlt1, ← List.getElem_idxOf hlt2]
        congr 1
      refine ⟨hsame (permP0 inst) (permP0_nodup inst) h0 h0',
        hsame (permP1 inst) (permP1_nodup inst) h1 h1',
        hsame (permPc inst) (permPc_nodup inst) hc hc', ?_, ?_, ?_⟩
      · intro hp0 hp1
        have h01 : x0 = x1 := hp0.symm.trans hp1
        exact ⟨cost_le_of_head_P0_and_P1 inst h0 h1 h01 (hnt_old _ (nextUntested_notMem _ _ h1')),
          h01 ▸ cost_le_of_head_P0_and_P1 inst h0 h1 h01 (hnt_old _ (nextUntested_notMem _ _ h0'))⟩
      · intro hp0 hpc
        have h0c : x0 = xc := hp0.symm.trans hpc
        exact ⟨h0c ▸ cost_le_of_head_Pc inst hc (hnt_old _ (nextUntested_notMem _ _ hc')),
          cost_le_of_head_Pc inst hc (hnt_old _ (nextUntested_notMem _ _ h0'))⟩
      · intro hp1 hpc
        have h1c : x1 = xc := hp1.symm.trans hpc
        exact ⟨h1c ▸ cost_le_of_head_Pc inst hc (hnt_old _ (nextUntested_notMem _ _ hc')),
          cost_le_of_head_Pc inst hc (hnt_old _ (nextUntested_notMem _ _ h1'))⟩
    -- Now case split on the three branches of `rrStep`
    change RRInv inst (t + 1) (rrStep inst s)
    unfold rrStep
    simp only [hslen, ↓reduceDIte]
    split_ifs with hpick0 hpick1
    · -- Branch 0: pick `x0` from `P₀`
      change RRInv inst (t + 1) ⟨s.seq ++ [x0], insert x0 s.s0, s.s1, s.sc⟩
      have hcost0' : (⟨s.seq ++ [x0], insert x0 s.s0, s.s1, s.sc⟩ : RRState n).cost0 inst =
          s.cost0 inst + inst.cost x0 := by
        unfold RRState.cost0
        rw [Finset.sum_insert (hnot_s0 x0 hx0_nt), add_comm]
      have hcost1' : (⟨s.seq ++ [x0], insert x0 s.s0, s.s1, s.sc⟩ : RRState n).cost1 inst =
          s.cost1 inst := rfl
      have hcostc' : (⟨s.seq ++ [x0], insert x0 s.s0, s.s1, s.sc⟩ : RRState n).costC inst =
          s.costC inst := rfl
      refine ⟨by simp [hinv.len],
        List.nodup_append.mpr ⟨hinv.nodup, List.nodup_singleton _, fun a ha b hb ↦ by
          rw [List.mem_singleton.mp hb]; exact fun h ↦ hx0_nt (h ▸ ha)⟩,
        Finset.disjoint_insert_left.mpr ⟨hnot_s1 x0 hx0_nt, hinv.disj01⟩,
        Finset.disjoint_insert_left.mpr ⟨hnot_sc x0 hx0_nt, hinv.disj0c⟩,
        hinv.disj1c,
        by
          rw [Finset.insert_union, Finset.insert_union, hinv.union_eq, List.toFinset_append,
            List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.union_singleton],
        ?_, ?_, ?_, ?_⟩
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
      · intro z hz y hy
        exact hinv.ordc z hz y fun hm ↦ hy (List.mem_append_left [x0] hm)
      · intro h'
        dsimp only
        rw [hcost0', hcost1', hcostc']
        obtain ⟨_, h1eq, hceq, h01, h0c, _⟩ := hmono_next x0 (Or.inl rfl) h'
        have h1_ge : s.cost1 inst + inst.cost x1 ≤
            s.cost1 inst + inst.cost (nextUntested (permP1 inst) (s.seq ++ [x0])
              (exists_untested_of_length_lt (permP1_perm inst) h')) := by
          by_cases hx01 : x0 = x1
          · rw [← hx01]; linarith [(h01 rfl hx01).1]
          · rw [h1eq hx01]
        have hc_ge : s.costC inst + inst.cost xc ≤
            s.costC inst + inst.cost (nextUntested (permPc inst) (s.seq ++ [x0])
              (exists_untested_of_length_lt (permPc_perm inst) h')) := by
          by_cases hx0c : x0 = xc
          · rw [← hx0c]; linarith [(h0c rfl hx0c).1]
          · rw [hceq hx0c]
        have hx0'_nn := inst.cost_nonneg (nextUntested (permP0 inst) (s.seq ++ [x0])
          (exists_untested_of_length_lt (permP0_perm inst) h'))
        exact ⟨⟨by linarith, by linarith [hbal.1.2.1], by linarith [hbal.1.2.2]⟩,
          ⟨by linarith [hpick0.1], by linarith [hbal.2.1.2.1], by linarith [hbal.2.1.2.2]⟩,
          ⟨by linarith [hpick0.2], by linarith [hbal.2.2.2.1], by linarith [hbal.2.2.2.2]⟩⟩
    · -- Branch 1: pick `x1` from `P₁`
      change RRInv inst (t + 1) ⟨s.seq ++ [x1], s.s0, insert x1 s.s1, s.sc⟩
      have hcost0' : (⟨s.seq ++ [x1], s.s0, insert x1 s.s1, s.sc⟩ : RRState n).cost0 inst =
          s.cost0 inst := rfl
      have hcost1' : (⟨s.seq ++ [x1], s.s0, insert x1 s.s1, s.sc⟩ : RRState n).cost1 inst =
          s.cost1 inst + inst.cost x1 := by
        unfold RRState.cost1
        rw [Finset.sum_insert (hnot_s1 x1 hx1_nt), add_comm]
      have hcostc' : (⟨s.seq ++ [x1], s.s0, insert x1 s.s1, s.sc⟩ : RRState n).costC inst =
          s.costC inst := rfl
      have hv1_le_v0 : s.cost1 inst + inst.cost x1 ≤ s.cost0 inst + inst.cost x0 := by
        by_contra hgt
        push Not at hgt
        exact hpick0 ⟨le_of_lt hgt, le_trans (le_of_lt hgt) hpick1⟩
      refine ⟨by simp [hinv.len],
        List.nodup_append.mpr ⟨hinv.nodup, List.nodup_singleton _, fun a ha b hb ↦ by
          rw [List.mem_singleton.mp hb]; exact fun h ↦ hx1_nt (h ▸ ha)⟩,
        Finset.disjoint_insert_right.mpr ⟨hnot_s0 x1 hx1_nt, hinv.disj01⟩,
        hinv.disj0c,
        Finset.disjoint_insert_left.mpr ⟨hnot_sc x1 hx1_nt, hinv.disj1c⟩,
        by
          rw [Finset.union_insert, Finset.insert_union, hinv.union_eq, List.toFinset_append,
            List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.union_singleton],
        ?_, ?_, ?_, ?_⟩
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
      · intro z hz y hy
        exact hinv.ordc z hz y fun hm ↦ hy (List.mem_append_left [x1] hm)
      · intro h'
        dsimp only
        rw [hcost0', hcost1', hcostc']
        obtain ⟨h0eq, _, hceq, h01, _, h1c⟩ := hmono_next x1 (Or.inr (Or.inl rfl)) h'
        have h0_ge : s.cost0 inst + inst.cost x0 ≤
            s.cost0 inst + inst.cost (nextUntested (permP0 inst) (s.seq ++ [x1])
              (exists_untested_of_length_lt (permP0_perm inst) h')) := by
          by_cases hx10 : x1 = x0
          · rw [← hx10]; linarith [(h01 hx10 rfl).2]
          · rw [h0eq hx10]
        have hc_ge : s.costC inst + inst.cost xc ≤
            s.costC inst + inst.cost (nextUntested (permPc inst) (s.seq ++ [x1])
              (exists_untested_of_length_lt (permPc_perm inst) h')) := by
          by_cases hx1c : x1 = xc
          · rw [← hx1c]; linarith [(h1c rfl hx1c).1]
          · rw [hceq hx1c]
        have hx1'_nn := inst.cost_nonneg (nextUntested (permP1 inst) (s.seq ++ [x1])
          (exists_untested_of_length_lt (permP1_perm inst) h'))
        exact ⟨⟨by linarith [hbal.1.1], by linarith [hv1_le_v0], by linarith [hbal.1.2.2]⟩,
          ⟨by linarith [hbal.2.1.1], by linarith, by linarith [hbal.2.1.2.2]⟩,
          ⟨by linarith [hbal.2.2.1], by linarith [hpick1], by linarith [hbal.2.2.2.2]⟩⟩
    · -- Branch 2: pick `xc` from `P_c`
      change RRInv inst (t + 1) ⟨s.seq ++ [xc], s.s0, s.s1, insert xc s.sc⟩
      have hcost0' : (⟨s.seq ++ [xc], s.s0, s.s1, insert xc s.sc⟩ : RRState n).cost0 inst =
          s.cost0 inst := rfl
      have hcost1' : (⟨s.seq ++ [xc], s.s0, s.s1, insert xc s.sc⟩ : RRState n).cost1 inst =
          s.cost1 inst := rfl
      have hcostc' : (⟨s.seq ++ [xc], s.s0, s.s1, insert xc s.sc⟩ : RRState n).costC inst =
          s.costC inst + inst.cost xc := by
        unfold RRState.costC
        rw [Finset.sum_insert (hnot_sc xc hxc_nt), add_comm]
      have hvc_lt_v1 : s.costC inst + inst.cost xc < s.cost1 inst + inst.cost x1 :=
        lt_of_not_ge hpick1
      have hvc_le_v0 : s.costC inst + inst.cost xc ≤ s.cost0 inst + inst.cost x0 := by
        by_contra hgt
        push Not at hgt
        exact hpick0 ⟨le_of_lt (lt_trans hgt hvc_lt_v1), le_of_lt hgt⟩
      refine ⟨by simp [hinv.len],
        List.nodup_append.mpr ⟨hinv.nodup, List.nodup_singleton _, fun a ha b hb ↦ by
          rw [List.mem_singleton.mp hb]; exact fun h ↦ hxc_nt (h ▸ ha)⟩,
        hinv.disj01,
        Finset.disjoint_insert_right.mpr ⟨hnot_s0 xc hxc_nt, hinv.disj0c⟩,
        Finset.disjoint_insert_right.mpr ⟨hnot_s1 xc hxc_nt, hinv.disj1c⟩,
        by
          rw [Finset.union_insert, hinv.union_eq, List.toFinset_append,
            List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.union_singleton],
        ?_, ?_, ?_, ?_⟩
      · intro z hz y hy
        exact hinv.ord0 z hz y fun hm ↦ hy (List.mem_append_left [xc] hm)
      · intro z hz y hy
        exact hinv.ord1 z hz y fun hm ↦ hy (List.mem_append_left [xc] hm)
      · intro z hz y hy
        have hys : y ∉ s.seq := fun hm ↦ hy (List.mem_append_left [xc] hm)
        have hyxc : y ≠ xc := fun hm ↦ hy (List.mem_append_right s.seq (by simp [hm]))
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact lt_of_le_of_ne (idxOf_nextUntested_le hc (mem_permPc inst y) hys) (fun heq ↦ by
            have hlt1 : (permPc inst).idxOf xc < (permPc inst).length :=
              List.idxOf_lt_length_iff.mpr (nextUntested_mem _ _ hc)
            have hlt2 := List.idxOf_lt_length_iff.mpr (mem_permPc inst y)
            have : xc = y := by rw [← List.getElem_idxOf hlt1, ← List.getElem_idxOf hlt2]; congr 1
            exact hyxc this.symm)
        · exact hinv.ordc z hz' y hys
      · intro h'
        dsimp only
        rw [hcost0', hcost1', hcostc']
        obtain ⟨h0eq, h1eq, _, _, h0c, h1c⟩ := hmono_next xc (Or.inr (Or.inr rfl)) h'
        have h0_ge : s.cost0 inst + inst.cost x0 ≤
            s.cost0 inst + inst.cost (nextUntested (permP0 inst) (s.seq ++ [xc])
              (exists_untested_of_length_lt (permP0_perm inst) h')) := by
          by_cases hxc0 : xc = x0
          · rw [← hxc0]; linarith [(h0c hxc0 rfl).2]
          · rw [h0eq hxc0]
        have h1_ge : s.cost1 inst + inst.cost x1 ≤
            s.cost1 inst + inst.cost (nextUntested (permP1 inst) (s.seq ++ [xc])
              (exists_untested_of_length_lt (permP1_perm inst) h')) := by
          by_cases hxc1 : xc = x1
          · rw [← hxc1]; linarith [(h1c hxc1 rfl).2]
          · rw [h1eq hxc1]
        have hxc'_nn := inst.cost_nonneg (nextUntested (permPc inst) (s.seq ++ [xc])
          (exists_untested_of_length_lt (permPc_perm inst) h'))
        exact ⟨⟨by linarith [hbal.1.1], by linarith [hbal.1.2.1], by linarith [hvc_le_v0]⟩,
          ⟨by linarith [hbal.2.1.1], by linarith [hbal.2.1.2.1], by linarith [hvc_lt_v1]⟩,
          ⟨by linarith [hbal.2.2.1], by linarith [hbal.2.2.2.1], by linarith⟩⟩

/-- `(rrState inst t).seq` is a prefix of `(rrState inst m).seq` whenever `t ≤ m ≤ n`. -/
theorem rrState_seq_prefix {t m : ℕ} (htm : t ≤ m) (hmn : m ≤ n) :
    ((rrState inst m).seq).take t = (rrState inst t).seq := by
  induction m with
  | zero =>
    have ht0 : t = 0 := Nat.eq_zero_of_le_zero htm
    subst ht0; rfl
  | succ m ih =>
    rcases eq_or_lt_of_le htm with rfl | hlt
    · have hlen := (rrState_inv inst (m + 1) hmn).len
      exact List.take_of_length_le (le_of_eq hlen)
    · have htm' : t ≤ m := Nat.le_of_lt_succ hlt
      have hinv := rrState_inv inst m (Nat.le_of_succ_le hmn)
      have hslen : (rrState inst m).seq.length < n := by rw [hinv.len]; omega
      have hstep : ∃ x, (rrState inst (m + 1)).seq = (rrState inst m).seq ++ [x] := by
        change ∃ x, (rrStep inst (rrState inst m)).seq = _
        unfold rrStep
        simp only [hslen, ↓reduceDIte]
        split_ifs <;> exact ⟨_, rfl⟩
      obtain ⟨x, hx⟩ := hstep
      rw [hx, List.take_append_of_le_length (by rw [hinv.len]; exact htm')]
      exact ih htm' (Nat.le_of_succ_le hmn)

/-- `(rrOrder inst).take t = (rrState inst t).seq` for every `t ≤ n`. -/
theorem rrOrder_take (t : ℕ) (ht : t ≤ n) :
    (rrOrder inst).take t = (rrState inst t).seq :=
  rrState_seq_prefix inst ht le_rfl

/-- `rrOrder inst` is a permutation of `List.finRange n`. -/
theorem rrOrder_perm : (rrOrder inst).Perm (List.finRange n) := by
  have hinv := rrState_inv inst n le_rfl
  refine (List.perm_ext_iff_of_nodup hinv.nodup (List.nodup_finRange n)).mpr ?_
  have hcard : (rrOrder inst).toFinset.card = (Finset.univ : Finset (Fin n)).card := by
    unfold rrOrder
    rw [List.toFinset_card_of_nodup hinv.nodup, hinv.len, Finset.card_univ, Fintype.card_fin]
  have heq : (rrOrder inst).toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hcard)
  intro x
  simp only [List.mem_finRange, iff_true]
  exact List.mem_toFinset.mp (heq ▸ Finset.mem_univ x)

/-- Algorithm 2 (`strategyRR`) is a non-adaptive strategy. -/
theorem isNonAdaptive_strategyRR : IsNonAdaptive (strategyRR inst) :=
  isNonAdaptive_nonAdaptiveEvalTree inst (rrOrder inst)

/-- Algorithm 2 (`strategyRR`) is a valid evaluation strategy for `f`. -/
theorem isEvaluationStrategy_strategyRR : IsEvaluationStrategy inst (strategyRR inst) :=
  isEvaluationStrategy_nonAdaptiveEvalTree inst (rrOrder_perm inst)

/-- Total cost of the first `t` variables of `rrOrder` equals `K₀ + K₁ + K_c`. -/
theorem sum_rrOrder_take_eq (t : ℕ) (ht : t ≤ n) :
    (((rrOrder inst).take t).map inst.cost).sum =
      (rrState inst t).cost0 inst + (rrState inst t).cost1 inst + (rrState inst t).costC inst := by
  have hinv := rrState_inv inst t ht
  rw [rrOrder_take inst t ht, ← List.sum_toFinset _ hinv.nodup, ← hinv.union_eq]
  have hdisj01c : Disjoint ((rrState inst t).s0 ∪ (rrState inst t).s1) (rrState inst t).sc :=
    Finset.disjoint_union_left.mpr ⟨hinv.disj0c, hinv.disj1c⟩
  rw [Finset.sum_union hdisj01c, Finset.sum_union hinv.disj01]
  rfl

/-- **3-way round-robin principle**: for any step `t < n`, the total cost of the first `t + 1`
variables of `RR` is at most `3 * (K_q + c(x_q))` for each queue `q ∈ {0, 1, c}` right before
step `t`. -/
theorem sum_rrOrder_take_succ_le_three_mul (t : ℕ) (ht : t < n) :
    let s := rrState inst t
    let hslen : s.seq.length < n := by rw [(rrState_inv inst t (le_of_lt ht)).len]; exact ht
    let x0 := nextUntested (permP0 inst) s.seq
      (exists_untested_of_length_lt (permP0_perm inst) hslen)
    let x1 := nextUntested (permP1 inst) s.seq
      (exists_untested_of_length_lt (permP1_perm inst) hslen)
    let xc := nextUntested (permPc inst) s.seq
      (exists_untested_of_length_lt (permPc_perm inst) hslen)
    (((rrOrder inst).take (t + 1)).map inst.cost).sum ≤ 3 * (s.cost0 inst + inst.cost x0) ∧
    (((rrOrder inst).take (t + 1)).map inst.cost).sum ≤ 3 * (s.cost1 inst + inst.cost x1) ∧
    (((rrOrder inst).take (t + 1)).map inst.cost).sum ≤ 3 * (s.costC inst + inst.cost xc) := by
  have hinv := rrState_inv inst t (le_of_lt ht)
  set s := rrState inst t
  have hslen : s.seq.length < n := by rw [hinv.len]; exact ht
  set x0 := nextUntested (permP0 inst) s.seq
    (exists_untested_of_length_lt (permP0_perm inst) hslen)
  set x1 := nextUntested (permP1 inst) s.seq
    (exists_untested_of_length_lt (permP1_perm inst) hslen)
  set xc := nextUntested (permPc inst) s.seq
    (exists_untested_of_length_lt (permPc_perm inst) hslen)
  have hbal := hinv.bal hslen
  have hsum := sum_rrOrder_take_eq inst (t + 1) (Nat.succ_le_of_lt ht)
  have hnot_s0 : ∀ x, x ∉ s.seq → x ∉ s.s0 := fun x hx hm ↦
    hx (List.mem_toFinset.mp
      (hinv.union_eq ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hm)))
  have hnot_s1 : ∀ x, x ∉ s.seq → x ∉ s.s1 := fun x hx hm ↦
    hx (List.mem_toFinset.mp
      (hinv.union_eq ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hm)))
  have hnot_sc : ∀ x, x ∉ s.seq → x ∉ s.sc := fun x hx hm ↦
    hx (List.mem_toFinset.mp (hinv.union_eq ▸ Finset.mem_union_right _ hm))
  have hnext : rrState inst (t + 1) = rrStep inst s := rfl
  rw [hsum, hnext]
  unfold rrStep
  simp only [hslen, ↓reduceDIte]
  split_ifs with hpick0 hpick1
  · have hc0 : (⟨s.seq ++ [x0], insert x0 s.s0, s.s1, s.sc⟩ : RRState n).cost0 inst =
        s.cost0 inst + inst.cost x0 := by
      unfold RRState.cost0
      rw [Finset.sum_insert (hnot_s0 x0 (nextUntested_notMem _ _ _)), add_comm]
    change (⟨s.seq ++ [x0], insert x0 s.s0, s.s1, s.sc⟩ : RRState n).cost0 inst +
        s.cost1 inst + s.costC inst ≤ 3 * (s.cost0 inst + inst.cost x0) ∧
      (⟨s.seq ++ [x0], insert x0 s.s0, s.s1, s.sc⟩ : RRState n).cost0 inst +
        s.cost1 inst + s.costC inst ≤ 3 * (s.cost1 inst + inst.cost x1) ∧
      (⟨s.seq ++ [x0], insert x0 s.s0, s.s1, s.sc⟩ : RRState n).cost0 inst +
        s.cost1 inst + s.costC inst ≤ 3 * (s.costC inst + inst.cost xc)
    rw [hc0]
    exact ⟨by linarith [hbal.1.2.1, hbal.1.2.2],
      by linarith [hpick0.1, hbal.2.1.2.1, hbal.2.1.2.2],
      by linarith [hpick0.2, hbal.2.2.2.1, hbal.2.2.2.2]⟩
  · have hc1 : (⟨s.seq ++ [x1], s.s0, insert x1 s.s1, s.sc⟩ : RRState n).cost1 inst =
        s.cost1 inst + inst.cost x1 := by
      unfold RRState.cost1
      rw [Finset.sum_insert (hnot_s1 x1 (nextUntested_notMem _ _ _)), add_comm]
    have hv1_le_v0 : s.cost1 inst + inst.cost x1 ≤ s.cost0 inst + inst.cost x0 := by
      by_contra hgt
      push Not at hgt
      exact hpick0 ⟨le_of_lt hgt, le_trans (le_of_lt hgt) hpick1⟩
    change s.cost0 inst + (⟨s.seq ++ [x1], s.s0, insert x1 s.s1, s.sc⟩ : RRState n).cost1 inst +
        s.costC inst ≤ 3 * (s.cost0 inst + inst.cost x0) ∧
      s.cost0 inst + (⟨s.seq ++ [x1], s.s0, insert x1 s.s1, s.sc⟩ : RRState n).cost1 inst +
        s.costC inst ≤ 3 * (s.cost1 inst + inst.cost x1) ∧
      s.cost0 inst + (⟨s.seq ++ [x1], s.s0, insert x1 s.s1, s.sc⟩ : RRState n).cost1 inst +
        s.costC inst ≤ 3 * (s.costC inst + inst.cost xc)
    rw [hc1]
    exact ⟨by linarith [hv1_le_v0, hbal.1.1, hbal.1.2.2],
      by linarith [hbal.2.1.1, hbal.2.1.2.2],
      by linarith [hpick1, hbal.2.2.1, hbal.2.2.2.2]⟩
  · have hcc : (⟨s.seq ++ [xc], s.s0, s.s1, insert xc s.sc⟩ : RRState n).costC inst =
        s.costC inst + inst.cost xc := by
      unfold RRState.costC
      rw [Finset.sum_insert (hnot_sc xc (nextUntested_notMem _ _ _)), add_comm]
    have hvc_lt_v1 : s.costC inst + inst.cost xc < s.cost1 inst + inst.cost x1 :=
      lt_of_not_ge hpick1
    have hvc_le_v0 : s.costC inst + inst.cost xc ≤ s.cost0 inst + inst.cost x0 := by
      by_contra hgt
      push Not at hgt
      exact hpick0 ⟨le_of_lt (lt_trans hgt hvc_lt_v1), le_of_lt hgt⟩
    change s.cost0 inst + s.cost1 inst +
        (⟨s.seq ++ [xc], s.s0, s.s1, insert xc s.sc⟩ : RRState n).costC inst ≤
          3 * (s.cost0 inst + inst.cost x0) ∧
      s.cost0 inst + s.cost1 inst +
        (⟨s.seq ++ [xc], s.s0, s.s1, insert xc s.sc⟩ : RRState n).costC inst ≤
          3 * (s.cost1 inst + inst.cost x1) ∧
      s.cost0 inst + s.cost1 inst +
        (⟨s.seq ++ [xc], s.s0, s.s1, insert xc s.sc⟩ : RRState n).costC inst ≤
          3 * (s.costC inst + inst.cost xc)
    rw [hcc]
    exact ⟨by linarith [hvc_le_v0, hbal.1.1, hbal.1.2.1],
      by linarith [hvc_lt_v1, hbal.2.1.1, hbal.2.1.2.1],
      by linarith [hbal.2.2.1, hbal.2.2.2.1]⟩

/-- Pointwise 3-approximation bound between `RR` and `V_j`:
for every block `j` and every realization `a ∈ M_j`, `C_j(RR, a) ≤ 3 * C_j(V_j, a)`
(`arXiv:2212.02370`, proof of Lemma 5). -/
theorem treeCost_strategyRR_le_three_mul_strategyV (j : Fin B) {a : BitString n}
    (ha : a ∈ inst.blockSet j) :
    treeCost inst.cost (strategyRR inst) a ≤ 3 * treeCost inst.cost (strategyV inst j) a := by
  obtain ⟨t, htle, hcost_RR, _, _, hmin_RR⟩ :=
    nonAdaptiveEvalTree_prefix_stop inst inst.cost j (rrOrder_perm inst) ha
  rw [strategyRR, hcost_RR]
  cases t with
  | zero =>
    simp only [List.take_zero, List.map_nil, List.sum_nil]
    linarith [treeCost_nonneg inst.cost_nonneg (strategyV inst j) a]
  | succ t' =>
    have hlen_ord : (rrOrder inst).length = n := by
      rw [(rrOrder_perm inst).length_eq, List.length_finRange]
    have ht'_lt : t' < n := by omega
    have hinv := rrState_inv inst t' (le_of_lt ht'_lt)
    set s := rrState inst t'
    have hslen : s.seq.length < n := by rw [hinv.len]; exact ht'_lt
    have hseq_eq : (rrOrder inst).take t' = s.seq := rrOrder_take inst t' (le_of_lt ht'_lt)
    have hnot_done : ¬(inst.alphaLo j ≤ countOnes s.seq a ∧ inst.beta j ≤ countZeros s.seq a) := by
      rw [← hseq_eq]
      exact hmin_RR t' (Nat.lt_succ_self t')
    have h3 := sum_rrOrder_take_succ_le_three_mul inst t' ht'_lt
    set π := phaseOneList inst j
    have hπ_nd : π.Nodup := phaseOneList_nodup inst j
    have hπ_cost_sum : (π.map inst.cost).sum = ∑ i ∈ π.toFinset, inst.cost i :=
      (List.sum_toFinset _ hπ_nd).symm
    have hV_eq : treeCost inst.cost (strategyV inst j) a =
        (π.map inst.cost).sum +
          if inst.alphaLo j ≤ countOnes π a ∧ inst.beta j ≤ countZeros π a then 0
          else if inst.alphaLo j ≤ countOnes π a then
            treeCost inst.cost (seqKZerosTree ((permP0 inst).filter (· ∉ π))
              (inst.beta j - countZeros π a)) a
          else
            treeCost inst.cost (seqKOnesTree ((permP1 inst).filter (· ∉ π))
              (inst.alphaLo j - countOnes π a)) a := by
      rw [treeCost_strategyV, treeCost_strategyVForList]
    -- Helper: if some `u ∈ π` is not in `s.seq`, then `insert xc s.sc ⊆ π.toFinset`
    by_cases hpi_sub : ∀ u ∈ π, u ∈ s.seq
    · -- All of `π` is already in `s.seq`, so `π` alone did NOT verify `a`!
      have hcnt1_le : countOnes π a ≤ countOnes s.seq a := by
        rw [countOnes_eq_card_filter_toFinset hπ_nd, countOnes_eq_card_filter_toFinset hinv.nodup]
        refine Finset.card_le_card fun i hi ↦ ?_
        simp only [Finset.mem_filter, List.mem_toFinset] at hi ⊢
        exact ⟨hpi_sub i hi.1, hi.2⟩
      have hcnt0_le : countZeros π a ≤ countZeros s.seq a := by
        rw [countZeros_eq_card_filter_toFinset hπ_nd, countZeros_eq_card_filter_toFinset hinv.nodup]
        refine Finset.card_le_card fun i hi ↦ ?_
        simp only [Finset.mem_filter, List.mem_toFinset] at hi ⊢
        exact ⟨hpi_sub i hi.1, hi.2⟩
      have hnot_both : ¬(inst.alphaLo j ≤ countOnes π a ∧ inst.beta j ≤ countZeros π a) := by
        intro ⟨h1, h0⟩
        exact hnot_done ⟨le_trans h1 hcnt1_le, le_trans h0 hcnt0_le⟩
      have ha_counts := (inst.mem_blockSet_iff_counts j a).mp ha
      by_cases h1 : inst.alphaLo j ≤ countOnes π a
      · -- Case 2: `V_j` enters phase 2 along `P₀ \ π`
        have hrem0 : inst.beta j - countZeros π a ≤
            countZeros ((permP0 inst).filter (· ∉ π)) a := by
          have hsp := countZeros_add_filter_notMem hπ_nd (permP0_perm inst) a
          omega
        obtain ⟨m0, _, hm0_cost, hm0_cnt, _⟩ :=
          seqKZerosTree_prefix_stop inst.cost ((permP0 inst).filter (· ∉ π))
            (inst.beta j - countZeros π a) hrem0
        set π' := ((permP0 inst).filter (· ∉ π)).take m0
        have hπ'_nd : π'.Nodup := ((permP0_nodup inst).filter _).take
        have hV_val : treeCost inst.cost (strategyV inst j) a =
            ∑ i ∈ π.toFinset ∪ π'.toFinset, inst.cost i := by
          have h2 : ¬inst.beta j ≤ countZeros π a := fun h2 ↦ hnot_both ⟨h1, h2⟩
          rw [hV_eq]
          simp only [h1, h2, and_false, ↓reduceIte]
          rw [hm0_cost, hπ_cost_sum, ← List.sum_toFinset _ hπ'_nd, ← Finset.sum_union]
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have hx_filt := List.mem_of_mem_take (List.mem_toFinset.mp hx2)
          have hx_not : x ∉ π := by simpa using (List.mem_filter.mp hx_filt).2
          exact hx_not (List.mem_toFinset.mp hx1)
        -- There exists `u ∈ π'` with `u ∉ s.seq` (otherwise `s.seq` would have `≥ α_j` 1s & `≥ β_j`
        -- 0s)
        have hex_u : ∃ u ∈ π', u ∉ s.seq := by
          by_contra hall
          push Not at hall
          have h0_ge : inst.beta j ≤ countZeros s.seq a := by
            rw [countZeros_eq_card_filter_toFinset hinv.nodup]
            have hdisj : Disjoint (π.toFinset.filter fun i ↦ a i = false)
                (π'.toFinset.filter fun i ↦ a i = false) := by
              rw [Finset.disjoint_left]
              intro x hx1 hx2
              have hx_filt :=
                List.mem_of_mem_take (List.mem_toFinset.mp (Finset.mem_filter.mp hx2).1)
              have hx_not : x ∉ π := by simpa using (List.mem_filter.mp hx_filt).2
              exact hx_not (List.mem_toFinset.mp (Finset.mem_filter.mp hx1).1)
            have hsub : (π.toFinset.filter fun i ↦ a i = false) ∪
                (π'.toFinset.filter fun i ↦ a i = false) ⊆
                s.seq.toFinset.filter fun i ↦ a i = false := by
              intro x hx
              simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset] at hx ⊢
              rcases hx with ⟨hxp, hxa⟩ | ⟨hxp', hxa⟩
              · exact ⟨hpi_sub x hxp, hxa⟩
              · exact ⟨hall x hxp', hxa⟩
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_union_of_disjoint hdisj, ← countZeros_eq_card_filter_toFinset hπ_nd,
              ← countZeros_eq_card_filter_toFinset hπ'_nd] at hcard
            omega
          exact hnot_done ⟨le_trans h1 hcnt1_le, h0_ge⟩
        obtain ⟨u, huπ', hus⟩ := hex_u
        have h0ex := exists_untested_of_length_lt (permP0_perm inst) hslen
        set x0 := nextUntested (permP0 inst) s.seq h0ex
        have hx0_nt : x0 ∉ s.seq := nextUntested_notMem _ _ h0ex
        have hx0_not_π : x0 ∉ π := fun hm ↦ hx0_nt (hpi_sub x0 hm)
        have hx0_le_u : (permP0 inst).idxOf x0 ≤ (permP0 inst).idxOf u :=
          idxOf_nextUntested_le h0ex (mem_permP0 inst u) hus
        have hx0_mem : x0 ∈ π' :=
          mem_take_filter_of_idxOf_le (permP0_nodup inst) π m0 (mem_permP0 inst x0) hx0_not_π
            huπ' hx0_le_u
        have hsub_s0 : insert x0 s.s0 ⊆ π.toFinset ∪ π'.toFinset := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzs0
          · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hx0_mem)
          · by_cases hzπ : z ∈ π
            · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hzπ)
            · have hz_lt : (permP0 inst).idxOf z < (permP0 inst).idxOf x0 :=
                hinv.ord0 z hzs0 x0 hx0_nt
              exact Finset.mem_union_right _ (List.mem_toFinset.mpr
                (mem_take_filter_of_idxOf_le (permP0_nodup inst) π m0 (mem_permP0 inst z)
                  hzπ hx0_mem (le_of_lt hz_lt)))
        have hx0_not_s0 : x0 ∉ s.s0 := fun hm ↦
          hx0_nt (List.mem_toFinset.mp (hinv.union_eq ▸
            Finset.mem_union_left _ (Finset.mem_union_left _ hm)))
        have hK0_le : s.cost0 inst + inst.cost x0 ≤ treeCost inst.cost (strategyV inst j) a := by
          rw [hV_val, RRState.cost0, add_comm, ← Finset.sum_insert hx0_not_s0]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub_s0 (fun i _ _ ↦ inst.cost_nonneg i)
        linarith [h3.1]
      · -- Case 3: `V_j` enters phase 2 along `P₁ \ π`
        have hrem1 : inst.alphaLo j - countOnes π a ≤
            countOnes ((permP1 inst).filter (· ∉ π)) a := by
          have hsp := countOnes_add_filter_notMem hπ_nd (permP1_perm inst) a
          omega
        obtain ⟨m1, _, hm1_cost, hm1_cnt, _⟩ :=
          seqKOnesTree_prefix_stop inst.cost ((permP1 inst).filter (· ∉ π))
            (inst.alphaLo j - countOnes π a) hrem1
        set π' := ((permP1 inst).filter (· ∉ π)).take m1
        have hπ'_nd : π'.Nodup := ((permP1_nodup inst).filter _).take
        have hV_val : treeCost inst.cost (strategyV inst j) a =
            ∑ i ∈ π.toFinset ∪ π'.toFinset, inst.cost i := by
          rw [hV_eq]
          simp only [h1, false_and, ↓reduceIte]
          rw [hm1_cost, hπ_cost_sum, ← List.sum_toFinset _ hπ'_nd, ← Finset.sum_union]
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have hx_filt := List.mem_of_mem_take (List.mem_toFinset.mp hx2)
          have hx_not : x ∉ π := by simpa using (List.mem_filter.mp hx_filt).2
          exact hx_not (List.mem_toFinset.mp hx1)
        have h0_pi : inst.beta j ≤ countZeros π a := by
          have hlen := countOnes_add_countZeros π a
          rw [phaseOneList_length] at hlen
          omega
        have hex_u : ∃ u ∈ π', u ∉ s.seq := by
          by_contra hall
          push Not at hall
          have h1_ge : inst.alphaLo j ≤ countOnes s.seq a := by
            rw [countOnes_eq_card_filter_toFinset hinv.nodup]
            have hdisj : Disjoint (π.toFinset.filter fun i ↦ a i = true)
                (π'.toFinset.filter fun i ↦ a i = true) := by
              rw [Finset.disjoint_left]
              intro x hx1 hx2
              have hx_filt :=
                List.mem_of_mem_take (List.mem_toFinset.mp (Finset.mem_filter.mp hx2).1)
              have hx_not : x ∉ π := by simpa using (List.mem_filter.mp hx_filt).2
              exact hx_not (List.mem_toFinset.mp (Finset.mem_filter.mp hx1).1)
            have hsub : (π.toFinset.filter fun i ↦ a i = true) ∪
                (π'.toFinset.filter fun i ↦ a i = true) ⊆
                s.seq.toFinset.filter fun i ↦ a i = true := by
              intro x hx
              simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset] at hx ⊢
              rcases hx with ⟨hxp, hxa⟩ | ⟨hxp', hxa⟩
              · exact ⟨hpi_sub x hxp, hxa⟩
              · exact ⟨hall x hxp', hxa⟩
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_union_of_disjoint hdisj, ← countOnes_eq_card_filter_toFinset hπ_nd,
              ← countOnes_eq_card_filter_toFinset hπ'_nd] at hcard
            omega
          exact hnot_done ⟨h1_ge, le_trans h0_pi hcnt0_le⟩
        obtain ⟨u, huπ', hus⟩ := hex_u
        have h1ex := exists_untested_of_length_lt (permP1_perm inst) hslen
        set x1 := nextUntested (permP1 inst) s.seq h1ex
        have hx1_nt : x1 ∉ s.seq := nextUntested_notMem _ _ h1ex
        have hx1_not_π : x1 ∉ π := fun hm ↦ hx1_nt (hpi_sub x1 hm)
        have hx1_le_u : (permP1 inst).idxOf x1 ≤ (permP1 inst).idxOf u :=
          idxOf_nextUntested_le h1ex (mem_permP1 inst u) hus
        have hx1_mem : x1 ∈ π' :=
          mem_take_filter_of_idxOf_le (permP1_nodup inst) π m1 (mem_permP1 inst x1) hx1_not_π
            huπ' hx1_le_u
        have hsub_s1 : insert x1 s.s1 ⊆ π.toFinset ∪ π'.toFinset := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzs1
          · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hx1_mem)
          · by_cases hzπ : z ∈ π
            · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hzπ)
            · have hz_lt : (permP1 inst).idxOf z < (permP1 inst).idxOf x1 :=
                hinv.ord1 z hzs1 x1 hx1_nt
              exact Finset.mem_union_right _ (List.mem_toFinset.mpr
                (mem_take_filter_of_idxOf_le (permP1_nodup inst) π m1 (mem_permP1 inst z)
                  hzπ hx1_mem (le_of_lt hz_lt)))
        have hx1_not_s1 : x1 ∉ s.s1 := fun hm ↦
          hx1_nt (List.mem_toFinset.mp (hinv.union_eq ▸
            Finset.mem_union_left _ (Finset.mem_union_right _ hm)))
        have hK1_le : s.cost1 inst + inst.cost x1 ≤ treeCost inst.cost (strategyV inst j) a := by
          rw [hV_val, RRState.cost1, add_comm, ← Finset.sum_insert hx1_not_s1]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub_s1 (fun i _ _ ↦ inst.cost_nonneg i)
        linarith [h3.2.1]
    · -- Case 1 (and Case 2/3 when phase 1 of `V_j` is not yet contained in `s.seq`)
      push Not at hpi_sub
      obtain ⟨u, huπ, hus⟩ := hpi_sub
      have hcex := exists_untested_of_length_lt (permPc_perm inst) hslen
      set xc := nextUntested (permPc inst) s.seq hcex
      have hxc_nt : xc ∉ s.seq := nextUntested_notMem _ _ hcex
      have hxc_le_u : (permPc inst).idxOf xc ≤ (permPc inst).idxOf u :=
        idxOf_nextUntested_le hcex (mem_permPc inst u) hus
      have hxc_mem : xc ∈ π := by
        have huπ' : u ∈ (permPc inst).take (inst.alphaLo j + inst.beta j) := by
          rwa [← phaseOneList_eq_take inst j]
        rw [show π = (permPc inst).take (inst.alphaLo j + inst.beta j) from
          phaseOneList_eq_take inst j]
        exact mem_take_of_idxOf_le (permPc_nodup inst) _ (mem_permPc inst xc) huπ' hxc_le_u
      have hsub_sc : insert xc s.sc ⊆ π.toFinset := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzsc
        · exact List.mem_toFinset.mpr hxc_mem
        · have hz_lt : (permPc inst).idxOf z < (permPc inst).idxOf xc :=
            hinv.ordc z hzsc xc hxc_nt
          have hxc_take : xc ∈ (permPc inst).take (inst.alphaLo j + inst.beta j) := by
            rwa [← phaseOneList_eq_take inst j]
          exact List.mem_toFinset.mpr (by
            rw [show π = (permPc inst).take (inst.alphaLo j + inst.beta j) from
              phaseOneList_eq_take inst j]
            exact mem_take_of_idxOf_le (permPc_nodup inst) _ (mem_permPc inst z) hxc_take
              (le_of_lt hz_lt))
      have hxc_not_sc : xc ∉ s.sc := fun hm ↦
        hxc_nt (List.mem_toFinset.mp (hinv.union_eq ▸ Finset.mem_union_right _ hm))
      have hphase2_nn : 0 ≤
        treeCost inst.cost (strategyV inst j) a - ∑ i ∈ π.toFinset, inst.cost i := by
        rw [hV_eq, hπ_cost_sum]
        split_ifs
        · linarith
        · linarith [treeCost_nonneg inst.cost_nonneg
            (seqKZerosTree ((permP0 inst).filter (· ∉ π)) (inst.beta j - countZeros π a)) a]
        · linarith [treeCost_nonneg inst.cost_nonneg
            (seqKOnesTree ((permP1 inst).filter (· ∉ π)) (inst.alphaLo j - countOnes π a)) a]
      have hKc_le : s.costC inst + inst.cost xc ≤ treeCost inst.cost (strategyV inst j) a := by
        have h1 : s.costC inst + inst.cost xc ≤ ∑ i ∈ π.toFinset, inst.cost i := by
          rw [RRState.costC, add_comm, ← Finset.sum_insert hxc_not_sc]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub_sc (fun i _ _ ↦ inst.cost_nonneg i)
        linarith
      linarith [h3.2.2]

/-- **Lemma 5** (`lemma:6-approx-verification`, `arXiv:2212.02370`):
`RR` is a 6-approximation verification strategy for verifying block `j`, i.e.
`E_j(RR) ≤ 6 * E_j(OPT_j)`. -/
theorem verifyCost_strategyRR_le_six_mul_opt (j : Fin B) :
    verifyCost inst inst.cost j (strategyRR inst) ≤ 6 * optVerifyCost inst inst.cost j := by
  have h3 : verifyCost inst inst.cost j (strategyRR inst) ≤
      3 * verifyCost inst inst.cost j (strategyV inst j) := by
    rw [verifyCost_eq_sum, verifyCost_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    have hpt := treeCost_strategyRR_le_three_mul_strategyV inst j ha
    have hp := inst.realizationProb_nonneg a
    linarith [mul_le_mul_of_nonneg_right hpt hp]
  have h2 := verifyCost_strategyV_le_two_mul_opt inst j
  linarith

/-- **Theorem 1** (`theorem:1`, `arXiv:2212.02370`):
`RR` is a 6-approximation non-adaptive evaluation strategy for `f`:
`E(RR) ≤ 6 * E(OPT)`. -/
theorem evalCost_strategyRR_le_six_mul_opt :
    evalCost inst (strategyRR inst) ≤ 6 * optEvalCost inst := by
  calc evalCost inst (strategyRR inst)
      = ∑ j : Fin B, verifyCost inst inst.cost j (strategyRR inst) :=
        evalCost_eq_sum_verifyCost inst (strategyRR inst)
    _ ≤ ∑ j : Fin B, 6 * optVerifyCost inst inst.cost j :=
        Finset.sum_le_sum fun j _ ↦ verifyCost_strategyRR_le_six_mul_opt inst j
    _ = 6 * ∑ j : Fin B, optVerifyCost inst inst.cost j := by rw [← Finset.mul_sum]
    _ ≤ 6 * optEvalCost inst :=
        mul_le_mul_of_nonneg_left (sum_optVerifyCost_le_optEvalCost inst) (by norm_num)

/-- Direct universal formulation of Theorem 1: for every adaptive evaluation strategy `T`,
`E(RR) ≤ 6 * E(T)`. -/
theorem evalCost_strategyRR_le_six_mul {T : DecisionTree (Fin n) (Fin B)}
    (hT : IsEvaluationStrategy inst T) :
    evalCost inst (strategyRR inst) ≤ 6 * evalCost inst T :=
  le_trans (evalCost_strategyRR_le_six_mul_opt inst)
    (mul_le_mul_of_nonneg_left (optEvalCost_le inst hT) (by norm_num))

/-- Adaptivity gap corollary (`arXiv:2212.02370`, Section 1): there exists a non-adaptive
evaluation strategy whose expected cost is at most `6 * E(OPT)`. -/
theorem exists_nonAdaptive_six_approx :
    ∃ T : DecisionTree (Fin n) (Fin B),
      IsNonAdaptive T ∧ IsEvaluationStrategy inst T ∧ evalCost inst T ≤ 6 * optEvalCost inst :=
  ⟨strategyRR inst, isNonAdaptive_strategyRR inst, isEvaluationStrategy_strategyRR inst,
    evalCost_strategyRR_le_six_mul_opt inst⟩

end ThreeWayRRAlgorithm

end Papers.arxiv_2212_02370
