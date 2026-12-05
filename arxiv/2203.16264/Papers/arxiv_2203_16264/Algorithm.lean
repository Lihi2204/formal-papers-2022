module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Acharya, David M. Mount, "Optimally
   Tracking Labels on an Evolving Tree", arXiv:2203.16264, https://arxiv.org/abs/2203.16264.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16264.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tracking Algorithm and Adversarial Evolver Analysis

This module formalizes Section 5 (`alg:cap`, `lem:t1`, `lem:t2`) and Subsection 5.2
(`thm:fin2`, adversarial evolver with speedup `c > 2`) of Aditya Acharya and David M. Mount,
*Optimally Tracking Labels on an Evolving Tree* (`arXiv:2203.16264`).

## Main definitions

* `trackingAlg`: Algorithm 1 (`alg:cap`, Tracking Labels), iterating cyclically over labels
  `l_0, ..., l_{n-1}` and stepping each label toward its oracle direction until `null`.
* `trackingPhase`, `phaseTime`, `iterTime`, `iterLen`, `iterAlgMoves`, `iterSwaps`,
  `iterIncreasingSwaps`, `iterStartDist`: exact iteration-level observables.

## Main results

* `exists_time_trackingPhase_eq` and `iterLen_le_mul_two_card`: every iteration terminates in
  at most `n * (2 * |V| - 1)` ticks whenever `c ≥ 2`.
* `iterLen_eq_add_algMoves`: Lemma `lem:t1` (`Δt_j = n + A_j`).
* `iterStartDist_le_algMoves_add_two_mul_swaps`: core deterministic inequality `D_j ≤ A_j + 2 m_j`.
* `iterLen_ge_of_swaps_le`: exact Lemma `lem:t2` (`Δt_j ≥ c / (2 + c) * (D_j + n)`) whenever
  `m_j ≤ Δt_j / c`.
* `iterLen_ge_periodic`: sharp unconditional repair of Lemma `lem:t2` under the unaligned
  periodic clock (`Δt_j ≥ c / (2 + c) * (D_j + n - 2)`).
* `adversarial_evolver_steady_state_dist`: Theorem `thm:fin2` for any tree of size `n ≥ 1`,
  any adaptive adversarial evolver, and any speedup `c > 2`.
-/

public section

namespace Papers.arxiv_2203_16264

open SimpleGraph

private theorem sum_Ico_sub_of_mono {f : ℕ → ℕ} (hf : Monotone f) {a b : ℕ} (hab : a ≤ b) :
    ∑ t ∈ Finset.Ico a b, (f (t + 1) - f t) = f b - f a := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    rw [ha]
    simp
  | succ b ih =>
    by_cases hle : a ≤ b
    · rw [Finset.sum_Ico_succ_top hle, ih hle]
      have h1 : f a ≤ f b := hf hle
      have h2 : f b ≤ f (b + 1) := hf (Nat.le_succ b)
      omega
    · have ha : a = b + 1 := by omega
      rw [ha]
      simp

section TrackingAlgorithm

/-- Algorithm 1 (`alg:cap`, `main.tex:210-229`): Tracking Labels. Maintains `(iter, idx)` in
`ℕ × Fin n`, queries `(enum idx, M_H (enum idx))`, moves the label along the oracle edge while
non-`null`, and advances to the next label (wrapping to `(iter + 1, 0)`) upon `null`. -/
@[expose] noncomputable def trackingAlg {V L : Type*} (T : SimpleGraph V) {n : ℕ} (hn : 0 < n)
    (enum : Fin n ≃ L) : ClassCAlgorithm (L := L) T where
  State := ℕ × Fin n
  init := (0, ⟨0, hn⟩)
  query s M_H := (enum s.2, M_H (enum s.2))
  move s M_H ans := by
    classical
    exact match ans with
      | none => M_H (enum s.2)
      | some v => if T.Adj (M_H (enum s.2)) v then v else M_H (enum s.2)
  nextState s _ ans :=
    match ans with
    | some _ => s
    | none =>
      if h : s.2.val + 1 < n then (s.1, ⟨s.2.val + 1, h⟩) else (s.1 + 1, ⟨0, hn⟩)
  move_valid s M_H ans := by
    classical
    cases ans with
    | none => left; rfl
    | some v =>
      dsimp only
      split_ifs with hadj
      · right; exact hadj
      · left; rfl

/-- Linear phase counter `iter * n + idx` of Algorithm 1. Increments by `1` on each `null`
oracle response (fix step) and by `0` on each move step. -/
def trackingPhase {V L : Type*} {T : SimpleGraph V} {n : ℕ} {hn : 0 < n} {enum : Fin n ≃ L}
    (st : ExecState T (trackingAlg T hn enum)) : ℕ :=
  st.algState.1 * n + st.algState.2.val

/-- Explicit formula for `trackingPhase`. -/
theorem trackingPhase_eq {V L : Type*} {T : SimpleGraph V} {n : ℕ} {hn : 0 < n}
    {enum : Fin n ≃ L} (st : ExecState T (trackingAlg T hn enum)) :
    trackingPhase st = st.algState.1 * n + st.algState.2.val := by rfl

/-- Whether the algorithm step from `st` sees `none` (label already at its true vertex). -/
noncomputable def isFixState {V L : Type*} {T : SimpleGraph V} {n : ℕ} {hn : 0 < n}
    {enum : Fin n ≃ L} (st : ExecState T (trackingAlg T hn enum)) : Bool := by
  classical
  exact decide (st.hypLabeling (enum st.algState.2) = st.trueLabeling (enum st.algState.2))

/-- On a fix state, `algStep` leaves `hypLabeling` unchanged and increases `trackingPhase`
by `1`. -/
theorem algStep_tracking_of_fix {V L : Type*} [DecidableEq L] {T : SimpleGraph V} (hT : T.IsTree)
    {n : ℕ} {hn : 0 < n} {enum : Fin n ≃ L} (st : ExecState T (trackingAlg T hn enum))
    (hfix : isFixState st = true) :
    (algStep hT (trackingAlg T hn enum) st).hypLabeling = st.hypLabeling ∧
      trackingPhase (algStep hT (trackingAlg T hn enum) st) = trackingPhase st + 1 := by
  classical
  have heq : st.hypLabeling (enum st.algState.2) = st.trueLabeling (enum st.algState.2) := by
    simpa [isFixState] using hfix
  have horacle :
      treeOracle T hT st.trueLabeling (enum st.algState.2)
        (st.hypLabeling (enum st.algState.2)) = none :=
    (treeOracle_eq_none_iff hT st.trueLabeling _ _).mpr heq
  constructor
  · rw [algStep_hypLabeling]
    simp only [trackingAlg, horacle, Function.update_eq_self]
  · rw [trackingPhase, algStep_algState]
    simp only [trackingAlg, horacle]
    split_ifs with hlt
    · simp only [trackingPhase]
      omega
    · have hlast : st.algState.2.val + 1 = n := by
        have := st.algState.2.isLt
        omega
      simp only [trackingPhase]
      calc
        (st.algState.1 + 1) * n + 0 = st.algState.1 * n + n := by ring
        _ = st.algState.1 * n + st.algState.2.val + 1 := by omega

/-- On a non-fix (move) state, `algStep` keeps `algState` and `trackingPhase` unchanged, moves
only `enum st.algState.2`, and decreases that label's distance by `1`. -/
theorem algStep_tracking_of_move {V L : Type*} [DecidableEq L] {T : SimpleGraph V} (hT : T.IsTree)
    {n : ℕ} {hn : 0 < n} {enum : Fin n ≃ L} (st : ExecState T (trackingAlg T hn enum))
    (hmove : isFixState st = false) :
    (algStep hT (trackingAlg T hn enum) st).algState = st.algState ∧
      trackingPhase (algStep hT (trackingAlg T hn enum) st) = trackingPhase st ∧
      (∀ l : L, l ≠ enum st.algState.2 →
        (algStep hT (trackingAlg T hn enum) st).hypLabeling l = st.hypLabeling l) ∧
      T.dist (st.trueLabeling (enum st.algState.2))
          ((algStep hT (trackingAlg T hn enum) st).hypLabeling (enum st.algState.2)) + 1 =
        T.dist (st.trueLabeling (enum st.algState.2)) (st.hypLabeling (enum st.algState.2)) := by
  classical
  have hne : st.hypLabeling (enum st.algState.2) ≠ st.trueLabeling (enum st.algState.2) := by
    simpa [isFixState] using hmove
  have horacle_ne :
      treeOracle T hT st.trueLabeling (enum st.algState.2)
        (st.hypLabeling (enum st.algState.2)) ≠ none := by
    intro h
    exact hne ((treeOracle_eq_none_iff hT st.trueLabeling _ _).mp h)
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp horacle_ne
  have hadj : T.Adj (st.hypLabeling (enum st.algState.2)) v := treeOracle_eq_some_adj hv
  have hdist : T.dist v (st.trueLabeling (enum st.algState.2)) + 1 =
      T.dist (st.hypLabeling (enum st.algState.2)) (st.trueLabeling (enum st.algState.2)) :=
    treeOracle_eq_some_dist hv
  have hdist' : T.dist (st.trueLabeling (enum st.algState.2)) v + 1 =
      T.dist (st.trueLabeling (enum st.algState.2)) (st.hypLabeling (enum st.algState.2)) := by
    simpa [SimpleGraph.dist_comm] using hdist
  have hhyp :
      (algStep hT (trackingAlg T hn enum) st).hypLabeling =
        Function.update st.hypLabeling (enum st.algState.2) v := by
    rw [algStep_hypLabeling]
    simp only [trackingAlg, hv, hadj, ↓reduceIte]
  have hstate : (algStep hT (trackingAlg T hn enum) st).algState = st.algState := by
    rw [algStep_algState]
    simp only [trackingAlg, hv]
  refine ⟨hstate, by simp [trackingPhase, hstate], ?_, ?_⟩
  · intro l hl
    rw [hhyp, Function.update_of_ne hl]
  · rw [hhyp, Function.update_self]
    exact hdist'

/-- On a move state, `algStep` reduces `overallDist` by exactly `1`. -/
theorem overallDist_algStep_tracking_of_move {V L : Type*} [DecidableEq L] [Fintype L]
    {T : SimpleGraph V} (hT : T.IsTree) {n : ℕ} {hn : 0 < n} {enum : Fin n ≃ L}
    (st : ExecState T (trackingAlg T hn enum)) (hmove : isFixState st = false) :
    overallDist T st.trueLabeling (algStep hT (trackingAlg T hn enum) st).hypLabeling + 1 =
      overallDist T st.trueLabeling st.hypLabeling := by
  have hm := algStep_tracking_of_move hT st hmove
  have hdecomp (M : L → V) :
      overallDist T st.trueLabeling M =
        T.dist (st.trueLabeling (enum st.algState.2)) (M (enum st.algState.2)) +
          ∑ l ∈ Finset.univ.erase (enum st.algState.2), T.dist (st.trueLabeling l) (M l) := by
    rw [overallDist_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (enum st.algState.2))]
  have hrest :
      ∑ l ∈ Finset.univ.erase (enum st.algState.2),
        T.dist (st.trueLabeling l) ((algStep hT (trackingAlg T hn enum) st).hypLabeling l) =
      ∑ l ∈ Finset.univ.erase (enum st.algState.2),
        T.dist (st.trueLabeling l) (st.hypLabeling l) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [hm.2.2.1 l (Finset.ne_of_mem_erase hl)]
  rw [hdecomp _, hdecomp st.hypLabeling, hrest]
  have hd := hm.2.2.2
  omega

/-- `applyEvolverSwaps` preserves `trackingPhase`. -/
@[simp]
theorem applyEvolverSwaps_trackingPhase {V L : Type*} [DecidableEq V] {T : SimpleGraph V}
    {n : ℕ} {hn : 0 < n} {enum : Fin n ≃ L}
    (E : AdversarialEvolver T (trackingAlg T hn enum)) (r₀ m : ℕ)
    (st : ExecState T (trackingAlg T hn enum)) :
    trackingPhase (applyEvolverSwaps E r₀ m st) = trackingPhase st := by
  simp [trackingPhase]

/-- On any single tick, `trackingPhase` increases by `1` on a fix state and `0` otherwise. -/
theorem trackingPhase_tickStep {V L : Type*} [DecidableEq V] [DecidableEq L]
    {T : SimpleGraph V} (hT : T.IsTree) {n : ℕ} {hn : 0 < n} {enum : Fin n ≃ L}
    (E : AdversarialEvolver T (trackingAlg T hn enum)) (c : ℝ) (t : ℕ)
    (st : ExecState T (trackingAlg T hn enum)) :
    trackingPhase (tickStep hT (trackingAlg T hn enum) E c t st) =
      trackingPhase st + if isFixState st then 1 else 0 := by
  rw [tickStep_eq, applyEvolverSwaps_trackingPhase]
  cases hfix : isFixState st
  · simp [(algStep_tracking_of_move hT st hfix).2.1]
  · simp [(algStep_tracking_of_fix hT st hfix).2]

/-- `trackingPhase` along `runExec` is monotone in time. -/
theorem trackingPhase_runExec_mono {V L : Type*} [DecidableEq V] [DecidableEq L]
    {T : SimpleGraph V} (hT : T.IsTree) {n : ℕ} {hn : 0 < n} {enum : Fin n ≃ L}
    (E : AdversarialEvolver T (trackingAlg T hn enum)) (c : ℝ)
    (st₀ : ExecState T (trackingAlg T hn enum)) :
    Monotone (fun t ↦ trackingPhase (runExec hT (trackingAlg T hn enum) E c st₀ t)) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  rw [runExec_succ, trackingPhase_tickStep]
  omega

/-- Number of evolver swaps among `m` consecutive swaps starting at `r₀` that strictly increase
`overallDist`. -/
noncomputable def countIncreasingSwaps {V L : Type*} [DecidableEq V] [Fintype L]
    {T : SimpleGraph V} {A : ClassCAlgorithm (L := L) T} (E : AdversarialEvolver T A) :
    ℕ → ℕ → ExecState T A → ℕ
  | _, 0, _ => 0
  | r₀, m + 1, st =>
    let st' := evolverStep E r₀ st
    (if overallDist T st.trueLabeling st.hypLabeling <
        overallDist T st'.trueLabeling st'.hypLabeling then 1 else 0) +
      countIncreasingSwaps E (r₀ + 1) m st'

/-- `countIncreasingSwaps` on zero swaps is `0`. -/
@[simp]
theorem countIncreasingSwaps_zero {V L : Type*} [DecidableEq V] [Fintype L]
    {T : SimpleGraph V} {A : ClassCAlgorithm (L := L) T} (E : AdversarialEvolver T A)
    (r₀ : ℕ) (st : ExecState T A) :
    countIncreasingSwaps E r₀ 0 st = 0 := by rfl

/-- Step recurrence for `countIncreasingSwaps`. -/
theorem countIncreasingSwaps_succ {V L : Type*} [DecidableEq V] [Fintype L]
    {T : SimpleGraph V} {A : ClassCAlgorithm (L := L) T} (E : AdversarialEvolver T A)
    (r₀ m : ℕ) (st : ExecState T A) :
    countIncreasingSwaps E r₀ (m + 1) st =
      (if overallDist T st.trueLabeling st.hypLabeling <
          overallDist T (evolverStep E r₀ st).trueLabeling (evolverStep E r₀ st).hypLabeling
        then 1 else 0) +
      countIncreasingSwaps E (r₀ + 1) m (evolverStep E r₀ st) := by rfl

/-- `countIncreasingSwaps` is bounded above by the total number of swaps `m`. -/
theorem countIncreasingSwaps_le {V L : Type*} [DecidableEq V] [Fintype L] {T : SimpleGraph V}
    {A : ClassCAlgorithm (L := L) T} (E : AdversarialEvolver T A) (r₀ m : ℕ)
    (st : ExecState T A) :
    countIncreasingSwaps E r₀ m st ≤ m := by
  induction m generalizing r₀ st with
  | zero => simp [countIncreasingSwaps]
  | succ m ih =>
    simp only [countIncreasingSwaps]
    have := ih (r₀ + 1) (evolverStep E r₀ st)
    split_ifs <;> omega

/-- Sharp distance increase bound for `applyEvolverSwaps` in terms of `countIncreasingSwaps`. -/
theorem overallDist_applyEvolverSwaps_le_increasing {V L : Type*} [DecidableEq V] [Fintype L]
    {T : SimpleGraph V} (hconn : T.Connected) {A : ClassCAlgorithm (L := L) T}
    (E : AdversarialEvolver T A) (r₀ m : ℕ) (st : ExecState T A) :
    overallDist T (applyEvolverSwaps E r₀ m st).trueLabeling
        (applyEvolverSwaps E r₀ m st).hypLabeling ≤
      overallDist T st.trueLabeling st.hypLabeling + 2 * countIncreasingSwaps E r₀ m st := by
  induction m generalizing r₀ st with
  | zero =>
    rw [applyEvolverSwaps_zero, countIncreasingSwaps]
    omega
  | succ m ih =>
    rw [applyEvolverSwaps_succ, countIncreasingSwaps]
    have hrec := ih (r₀ + 1) (evolverStep E r₀ st)
    have hstep := overallDist_swapLabels_le_add_two hconn (E.chooseEdge st r₀).2
      st.trueLabeling st.hypLabeling
    simp only [evolverStep_trueLabeling, evolverStep_hypLabeling] at hrec ⊢
    split_ifs with hlt <;> omega

/-- Number of evolver swaps among `m` consecutive swaps starting at `r₀` that touch label `l`
(i.e. `l`'s true vertex is an endpoint of the swapped edge). -/
def countLabelTouches {V L : Type*} [DecidableEq V] {T : SimpleGraph V}
    {A : ClassCAlgorithm (L := L) T} (E : AdversarialEvolver T A) (l : L) :
    ℕ → ℕ → ExecState T A → ℕ
  | _, 0, _ => 0
  | r₀, m + 1, st =>
    (if st.trueLabeling l ∈ (E.chooseEdge st r₀).1 then 1 else 0) +
      countLabelTouches E l (r₀ + 1) m (evolverStep E r₀ st)

/-- Across all labels `l : L`, each evolver swap touches exactly `2` labels, so the sum of
`countLabelTouches` over `l : L` equals `2 * m`. -/
theorem sum_countLabelTouches {V L : Type*} [DecidableEq V] [Fintype L] {T : SimpleGraph V}
    {A : ClassCAlgorithm (L := L) T} (E : AdversarialEvolver T A) (r₀ m : ℕ)
    (st : ExecState T A) :
    ∑ l : L, countLabelTouches E l r₀ m st = 2 * m := by
  induction m generalizing r₀ st with
  | zero => simp [countLabelTouches]
  | succ m ih =>
    simp only [countLabelTouches, Finset.sum_add_distrib, ih]
    have htwo : ∑ l : L, (if st.trueLabeling l ∈ (E.chooseEdge st r₀).1 then 1 else 0) = 2 := by
      classical
      rcases E.chooseEdge st r₀ with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : T.Adj u v := (mem_edgeSet (G := T)).mp he
        have huv : u ≠ v := hadj.ne
        have hflt :
            (Finset.univ.filter fun l : L ↦ st.trueLabeling l ∈ s(u, v)) =
              {st.trueLabeling.symm u, st.trueLabeling.symm v} := by
          ext l
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (hu | hv)
            · left; exact st.trueLabeling.injective (by simpa using hu)
            · right; exact st.trueLabeling.injective (by simpa using hv)
          · rintro (rfl | rfl)
            · left; simp
            · right; simp
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, hflt,
          Finset.card_pair]
        intro h
        exact huv (by simpa using congrArg st.trueLabeling h)
    rw [htwo]
    omega

/-- A single label's distance changes by at most `countLabelTouches` during `applyEvolverSwaps`. -/
theorem dist_applyEvolverSwaps_sub_le_touches {V L : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hconn : T.Connected) {A : ClassCAlgorithm (L := L) T} (E : AdversarialEvolver T A)
    (l : L) (r₀ m : ℕ) (st : ExecState T A) :
    T.dist ((applyEvolverSwaps E r₀ m st).trueLabeling l) (st.hypLabeling l) ≤
        T.dist (st.trueLabeling l) (st.hypLabeling l) + countLabelTouches E l r₀ m st ∧
      T.dist (st.trueLabeling l) (st.hypLabeling l) ≤
        T.dist ((applyEvolverSwaps E r₀ m st).trueLabeling l) (st.hypLabeling l) +
          countLabelTouches E l r₀ m st := by
  induction m generalizing r₀ st with
  | zero =>
    rw [applyEvolverSwaps_zero, countLabelTouches]
    omega
  | succ m ih =>
    rw [applyEvolverSwaps_succ, countLabelTouches]
    have hrec := ih (r₀ + 1) (evolverStep E r₀ st)
    simp only [evolverStep_hypLabeling] at hrec
    by_cases hmem : st.trueLabeling l ∈ (E.chooseEdge st r₀).1
    · have h1 := dist_swapLabels_sub_le hconn (E.chooseEdge st r₀).2 st.trueLabeling
        st.hypLabeling l
      simp only [hmem, ↓reduceIte, evolverStep_trueLabeling] at hrec ⊢
      omega
    · have h0 := dist_swapLabels_of_not_mem (T := T) st.trueLabeling st.hypLabeling hmem
      simp only [hmem, ↓reduceIte, zero_add, evolverStep_trueLabeling] at hrec ⊢
      omega

/-- `countLabelTouches` is at most the total number of swaps `m`. -/
theorem countLabelTouches_le {V L : Type*} [DecidableEq V] {T : SimpleGraph V}
    {A : ClassCAlgorithm (L := L) T} (E : AdversarialEvolver T A) (l : L) (r₀ m : ℕ)
    (st : ExecState T A) :
    countLabelTouches E l r₀ m st ≤ m := by
  induction m generalizing r₀ st with
  | zero => simp [countLabelTouches]
  | succ m ih =>
    simp only [countLabelTouches]
    have := ih (r₀ + 1) (evolverStep E r₀ st)
    split_ifs <;> omega

/-- For `c ≥ 2`, the number of evolver swaps in any `m`-tick window is at most `(m + 1) / 2`. -/
theorem evolverSteps_sub_le_half_succ {c : ℝ} (hc : 2 ≤ c) {s m : ℕ} :
    evolverSteps c (s + m) - evolverSteps c s ≤ (m + 1) / 2 := by
  have hlt := evolverSteps_sub_lt_div_add_one (c := c) (by linarith) (Nat.le_add_right s m)
  rw [Nat.add_sub_cancel_left] at hlt
  have hdiv : (m : ℝ) / c ≤ (m : ℝ) / 2 :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by norm_num) hc
  have hlt2 : ((evolverSteps c (s + m) - evolverSteps c s : ℕ) : ℝ) < (m : ℝ) / 2 + 1 :=
    lt_of_lt_of_le hlt (by linarith)
  have hmul : (2 : ℝ) * ((evolverSteps c (s + m) - evolverSteps c s : ℕ) : ℝ) < (m : ℝ) + 2 := by
    linarith
  have hnat : 2 * (evolverSteps c (s + m) - evolverSteps c s) < m + 2 := by
    exact_mod_cast hmul
  omega

/-- From any time `s`, if `c ≥ 2`, Algorithm 1 completes the current label (reaches a fix state)
within at most `2 * d₀` move steps, where `d₀` is that label's distance at time `s`. -/
theorem exists_fix_within {V L : Type*} [DecidableEq V] [DecidableEq L]
    {T : SimpleGraph V} (hT : T.IsTree) {n : ℕ} {hn : 0 < n} {enum : Fin n ≃ L}
    (E : AdversarialEvolver T (trackingAlg T hn enum)) {c : ℝ} (hc : 2 ≤ c)
    (st₀ : ExecState T (trackingAlg T hn enum)) (s : ℕ) :
    let st := runExec hT (trackingAlg T hn enum) E c st₀ s
    let d₀ := T.dist (st.trueLabeling (enum st.algState.2)) (st.hypLabeling (enum st.algState.2))
    ∃ k ≤ 2 * d₀,
      trackingPhase (runExec hT (trackingAlg T hn enum) E c st₀ (s + k + 1)) =
        trackingPhase st + 1 := by
  intro st d₀
  by_contra hno
  push Not at hno
  have hinv : ∀ m ≤ 2 * d₀,
      (runExec hT (trackingAlg T hn enum) E c st₀ (s + m)).algState = st.algState ∧
      T.dist ((runExec hT (trackingAlg T hn enum) E c st₀ (s + m)).trueLabeling
          (enum st.algState.2))
          ((runExec hT (trackingAlg T hn enum) E c st₀ (s + m)).hypLabeling
            (enum st.algState.2)) + m ≤
        d₀ + (evolverSteps c (s + m) - evolverSteps c s) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [st, d₀]
    | succ m ih =>
      intro hm
      obtain ⟨hstate_m, hdist_m⟩ := ih (by omega)
      have hnotfix : isFixState (runExec hT (trackingAlg T hn enum) E c st₀ (s + m)) = false := by
        by_contra hf
        have htrue : isFixState (runExec hT (trackingAlg T hn enum) E c st₀ (s + m)) = true := by
          cases h : isFixState (runExec hT (trackingAlg T hn enum) E c st₀ (s + m))
          · exact absurd h hf
          · rfl
        have hph : trackingPhase (runExec hT (trackingAlg T hn enum) E c st₀ (s + m + 1)) =
            trackingPhase st + 1 := by
          rw [runExec_succ, trackingPhase_tickStep, htrue]
          simp [trackingPhase, hstate_m]
        exact hno m (by omega) hph
      have hmove := algStep_tracking_of_move hT
        (runExec hT (trackingAlg T hn enum) E c st₀ (s + m)) hnotfix
      have hnext_st : (runExec hT (trackingAlg T hn enum) E c st₀ (s + (m + 1))).algState =
          st.algState := by
        rw [show s + (m + 1) = (s + m) + 1 by omega, runExec_succ, tickStep_eq,
          applyEvolverSwaps_algState, hmove.1, hstate_m]
      refine ⟨hnext_st, ?_⟩
      let st_m := runExec hT (trackingAlg T hn enum) E c st₀ (s + m)
      let st_alg := algStep hT (trackingAlg T hn enum) st_m
      have hev := (dist_applyEvolverSwaps_sub_le_touches hT.connected E (enum st.algState.2)
        (evolverSteps c (s + m)) (evolverSteps c (s + m + 1) - evolverSteps c (s + m)) st_alg).1
      have htl := countLabelTouches_le E (enum st.algState.2)
        (evolverSteps c (s + m)) (evolverSteps c (s + m + 1) - evolverSteps c (s + m)) st_alg
      have halg_d :
          T.dist (st_alg.trueLabeling (enum st.algState.2))
              (st_alg.hypLabeling (enum st.algState.2)) + 1 =
            T.dist (st_m.trueLabeling (enum st.algState.2))
              (st_m.hypLabeling (enum st.algState.2)) := by
        have h := hmove.2.2.2
        rw [hstate_m] at h
        simpa [st_alg, st_m, algStep_trueLabeling] using h
      have hmono1 : evolverSteps c s ≤ evolverSteps c (s + m) :=
        evolverSteps_mono (by linarith) (Nat.le_add_right s m)
      have hmono2 : evolverSteps c (s + m) ≤ evolverSteps c (s + m + 1) :=
        evolverSteps_mono (by linarith) (Nat.le_succ _)
      have hhyp_eq :
          (runExec hT (trackingAlg T hn enum) E c st₀ (s + (m + 1))).hypLabeling =
            st_alg.hypLabeling := by
        rw [show s + (m + 1) = (s + m) + 1 by omega, runExec_succ, tickStep_eq,
          applyEvolverSwaps_hypLabeling]
      have htrue_eq :
          (runExec hT (trackingAlg T hn enum) E c st₀ (s + (m + 1))).trueLabeling =
            (applyEvolverSwaps E (evolverSteps c (s + m))
              (evolverSteps c (s + m + 1) - evolverSteps c (s + m)) st_alg).trueLabeling := by
        rw [show s + (m + 1) = (s + m) + 1 by omega, runExec_succ, tickStep_eq]
      rw [hhyp_eq, htrue_eq, show s + (m + 1) = s + m + 1 by omega]
      change T.dist _ _ + (m + 1) ≤ _
      change T.dist (st_m.trueLabeling (enum st.algState.2))
        (st_m.hypLabeling (enum st.algState.2)) + m ≤ _ at hdist_m
      omega
  obtain ⟨hstate_end, hdist_end⟩ := hinv (2 * d₀) le_rfl
  have hsw := evolverSteps_sub_le_half_succ hc (s := s) (m := 2 * d₀)
  have hd_zero :
      T.dist ((runExec hT (trackingAlg T hn enum) E c st₀ (s + 2 * d₀)).trueLabeling
        (enum st.algState.2))
        ((runExec hT (trackingAlg T hn enum) E c st₀ (s + 2 * d₀)).hypLabeling
          (enum st.algState.2)) = 0 := by
    omega
  have heq_end :
      (runExec hT (trackingAlg T hn enum) E c st₀ (s + 2 * d₀)).hypLabeling
        (enum (runExec hT (trackingAlg T hn enum) E c st₀ (s + 2 * d₀)).algState.2) =
      (runExec hT (trackingAlg T hn enum) E c st₀ (s + 2 * d₀)).trueLabeling
        (enum (runExec hT (trackingAlg T hn enum) E c st₀ (s + 2 * d₀)).algState.2) := by
    rw [hstate_end]
    exact ((hT.connected.dist_eq_zero_iff).mp hd_zero).symm
  have hfix_end : isFixState (runExec hT (trackingAlg T hn enum) E c st₀ (s + 2 * d₀)) = true := by
    classical
    simp [isFixState, heq_end]
  have hph_end :
      trackingPhase (runExec hT (trackingAlg T hn enum) E c st₀ (s + 2 * d₀ + 1)) =
        trackingPhase st + 1 := by
    rw [runExec_succ, trackingPhase_tickStep, hfix_end]
    simp [trackingPhase, hstate_end]
  exact hno (2 * d₀) le_rfl hph_end

/-- For `c ≥ 2` and initial state at phase `0`, every phase `p : ℕ` is eventually reached. -/
theorem exists_time_trackingPhase_eq {V L : Type*} [DecidableEq V] [DecidableEq L]
    {T : SimpleGraph V} (hT : T.IsTree) {n : ℕ} {hn : 0 < n} {enum : Fin n ≃ L}
    (E : AdversarialEvolver T (trackingAlg T hn enum)) {c : ℝ} (hc : 2 ≤ c)
    (st₀ : ExecState T (trackingAlg T hn enum)) (hinit : trackingPhase st₀ = 0) (p : ℕ) :
    ∃ t : ℕ, trackingPhase (runExec hT (trackingAlg T hn enum) E c st₀ t) = p := by
  induction p with
  | zero => exact ⟨0, by simpa using hinit⟩
  | succ p ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨k, _, hk⟩ := exists_fix_within hT E hc st₀ s
    exact ⟨s + k + 1, by rw [hk, hs]⟩

section PhaseAndIter

variable {V L : Type*} [DecidableEq V] [DecidableEq L] {T : SimpleGraph V} (hT : T.IsTree)
  {n : ℕ} {hn : 0 < n} {enum : Fin n ≃ L}
  (E : AdversarialEvolver T (trackingAlg T hn enum)) {c : ℝ} (hc : 2 ≤ c)
  (st₀ : ExecState T (trackingAlg T hn enum)) (hinit : trackingPhase st₀ = 0)

/-- First time instant at which Algorithm 1 reaches phase `p` (for `c ≥ 2`). -/
noncomputable def phaseTime (p : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_time_trackingPhase_eq hT E hc st₀ hinit p)

/-- At `phaseTime p`, the algorithm is at phase `p`. -/
theorem trackingPhase_phaseTime (p : ℕ) :
    trackingPhase (runExec hT (trackingAlg T hn enum) E c st₀
      (phaseTime hT E hc st₀ hinit p)) = p := by
  classical
  exact Nat.find_spec (exists_time_trackingPhase_eq hT E hc st₀ hinit p)

/-- `phaseTime p` is the minimal time reaching phase `p`. -/
theorem phaseTime_le_of_eq {p t : ℕ}
    (ht : trackingPhase (runExec hT (trackingAlg T hn enum) E c st₀ t) = p) :
    phaseTime hT E hc st₀ hinit p ≤ t := by
  classical
  exact Nat.find_min' (exists_time_trackingPhase_eq hT E hc st₀ hinit p) ht

/-- Strictly before `phaseTime p`, the algorithm has not yet reached phase `p`. -/
theorem trackingPhase_ne_of_lt_phaseTime {p t : ℕ}
    (ht : t < phaseTime hT E hc st₀ hinit p) :
    trackingPhase (runExec hT (trackingAlg T hn enum) E c st₀ t) ≠ p := by
  classical
  exact Nat.find_min (exists_time_trackingPhase_eq hT E hc st₀ hinit p) ht

/-- `phaseTime 0 = 0`. -/
@[simp]
theorem phaseTime_zero : phaseTime hT E hc st₀ hinit 0 = 0 := by
  classical
  exact Nat.eq_zero_of_le_zero (Nat.find_min' _ (by simpa using hinit))

/-- `phaseTime` is strictly monotone: `phaseTime p < phaseTime (p + 1)`. -/
theorem phaseTime_lt_succ (p : ℕ) :
    phaseTime hT E hc st₀ hinit p < phaseTime hT E hc st₀ hinit (p + 1) := by
  have hle : phaseTime hT E hc st₀ hinit p ≤ phaseTime hT E hc st₀ hinit (p + 1) := by
    by_contra hgt
    push Not at hgt
    have hmono := trackingPhase_runExec_mono hT E c st₀ (Nat.le_of_lt hgt)
    dsimp only at hmono
    rw [trackingPhase_phaseTime hT E hc st₀ hinit,
      trackingPhase_phaseTime hT E hc st₀ hinit] at hmono
    omega
  have hne : phaseTime hT E hc st₀ hinit p ≠ phaseTime hT E hc st₀ hinit (p + 1) := by
    intro heq
    have h1 := trackingPhase_phaseTime hT E hc st₀ hinit p
    have h2 := trackingPhase_phaseTime hT E hc st₀ hinit (p + 1)
    rw [heq] at h1
    omega
  omega

/-- `phaseTime` is strictly monotone in `p`. -/
theorem phaseTime_strictMono : StrictMono (phaseTime hT E hc st₀ hinit) :=
  strictMono_nat_of_lt_succ (phaseTime_lt_succ hT E hc st₀ hinit)

/-- Every tick `t ∈ [phaseTime p, phaseTime (p + 1))` has `trackingPhase = p`. -/
theorem trackingPhase_eq_of_mem_phase {p t : ℕ}
    (h1 : phaseTime hT E hc st₀ hinit p ≤ t) (h2 : t < phaseTime hT E hc st₀ hinit (p + 1)) :
    trackingPhase (runExec hT (trackingAlg T hn enum) E c st₀ t) = p := by
  classical
  have hge : p ≤ trackingPhase (runExec hT (trackingAlg T hn enum) E c st₀ t) := by
    have := trackingPhase_runExec_mono hT E c st₀ h1
    dsimp only at this
    rwa [trackingPhase_phaseTime hT E hc st₀ hinit] at this
  have hle : trackingPhase (runExec hT (trackingAlg T hn enum) E c st₀ t) ≤ p + 1 := by
    have := trackingPhase_runExec_mono hT E c st₀ (Nat.le_of_lt h2)
    dsimp only at this
    rwa [trackingPhase_phaseTime hT E hc st₀ hinit] at this
  have hne : trackingPhase (runExec hT (trackingAlg T hn enum) E c st₀ t) ≠ p + 1 :=
    Nat.find_min (exists_time_trackingPhase_eq hT E hc st₀ hinit (p + 1)) h2
  omega

/-- Inside `[phaseTime p, phaseTime (p + 1))`, a tick is a fix state iff it is the final tick. -/
theorem isFixState_mem_phase_iff {p t : ℕ}
    (h1 : phaseTime hT E hc st₀ hinit p ≤ t) (h2 : t < phaseTime hT E hc st₀ hinit (p + 1)) :
    isFixState (runExec hT (trackingAlg T hn enum) E c st₀ t) = true ↔
      t + 1 = phaseTime hT E hc st₀ hinit (p + 1) := by
  have hp := trackingPhase_eq_of_mem_phase hT E hc st₀ hinit h1 h2
  have hnext := trackingPhase_tickStep hT E c t (runExec hT (trackingAlg T hn enum) E c st₀ t)
  rw [← runExec_succ, hp] at hnext
  constructor
  · intro hfix
    rw [hfix] at hnext
    simp only [↓reduceIte] at hnext
    by_contra hne
    have hcontra := trackingPhase_eq_of_mem_phase hT E hc st₀ hinit (p := p) (t := t + 1)
      (by omega) (by omega)
    rw [hcontra] at hnext
    omega
  · intro heq
    rw [heq, trackingPhase_phaseTime hT E hc st₀ hinit] at hnext
    cases h : isFixState (runExec hT (trackingAlg T hn enum) E c st₀ t)
    · simp [h] at hnext
    · rfl

/-- Upper bound on the duration of a single phase: at most `2 * |V| - 1` ticks. -/
theorem phaseTime_succ_sub_le [Fintype V] (p : ℕ) :
    phaseTime hT E hc st₀ hinit (p + 1) - phaseTime hT E hc st₀ hinit p ≤
      2 * (Fintype.card V - 1) + 1 := by
  classical
  let s := phaseTime hT E hc st₀ hinit p
  obtain ⟨k, hk, hreach⟩ := exists_fix_within hT E hc st₀ s
  rw [trackingPhase_phaseTime hT E hc st₀ hinit] at hreach
  have hle : phaseTime hT E hc st₀ hinit (p + 1) ≤ s + k + 1 := Nat.find_min' _ hreach
  have hd : T.dist ((runExec hT (trackingAlg T hn enum) E c st₀ s).trueLabeling
      (enum (runExec hT (trackingAlg T hn enum) E c st₀ s).algState.2))
      ((runExec hT (trackingAlg T hn enum) E c st₀ s).hypLabeling
        (enum (runExec hT (trackingAlg T hn enum) E c st₀ s).algState.2)) ≤
      Fintype.card V - 1 := dist_le_card_pred hT.connected _ _
  omega

/-- Time at which the `j`-th iteration starts (`iterTime 0 = 0`, `iterTime (j + 1)` is the end of
the `j`-th iteration, matching `t_j` in `main.tex:237`). -/
noncomputable def iterTime (j : ℕ) : ℕ :=
  phaseTime hT E hc st₀ hinit (j * n)

/-- Duration `Δt_j = t_{j+1} - t_j` of the `j`-th iteration (`main.tex:245`). -/
noncomputable def iterLen (j : ℕ) : ℕ :=
  iterTime hT E hc st₀ hinit (j + 1) - iterTime hT E hc st₀ hinit j

/-- Total algorithm move steps `A_j` executed in the `j`-th iteration (`main.tex:239`). -/
noncomputable def iterAlgMoves (j : ℕ) : ℕ :=
  ∑ t ∈ Finset.Ico (iterTime hT E hc st₀ hinit j) (iterTime hT E hc st₀ hinit (j + 1)),
    if isFixState (runExec hT (trackingAlg T hn enum) E c st₀ t) then 0 else 1

/-- Number of evolver swaps `m_j` executed during the `j`-th iteration. -/
noncomputable def iterSwaps (j : ℕ) : ℕ :=
  evolverSteps c (iterTime hT E hc st₀ hinit (j + 1)) -
    evolverSteps c (iterTime hT E hc st₀ hinit j)

/-- Number of evolver swaps in the `j`-th iteration that strictly increase `overallDist`. -/
noncomputable def iterIncreasingSwaps [Fintype L] (j : ℕ) : ℕ :=
  ∑ t ∈ Finset.Ico (iterTime hT E hc st₀ hinit j) (iterTime hT E hc st₀ hinit (j + 1)),
    countIncreasingSwaps E (evolverSteps c t) (evolverSteps c (t + 1) - evolverSteps c t)
      (algStep hT (trackingAlg T hn enum) (runExec hT (trackingAlg T hn enum) E c st₀ t))

/-- Overall distance `D_j` at the start of the `j`-th iteration (`main.tex:237`). -/
noncomputable def iterStartDist [Fintype L] (j : ℕ) : ℕ :=
  let st := runExec hT (trackingAlg T hn enum) E c st₀ (iterTime hT E hc st₀ hinit j)
  overallDist T st.trueLabeling st.hypLabeling

/-- Every iteration finishes in at most `n * (2 * (|V| - 1) + 1)` ticks. -/
theorem iterLen_le_mul_two_card [Fintype V] (j : ℕ) :
    iterLen hT E hc st₀ hinit j ≤ n * (2 * (Fintype.card V - 1) + 1) := by
  have hsum : ∀ m : ℕ,
      phaseTime hT E hc st₀ hinit (j * n + m) - phaseTime hT E hc st₀ hinit (j * n) ≤
        m * (2 * (Fintype.card V - 1) + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep := phaseTime_succ_sub_le hT E hc st₀ hinit (j * n + m)
      have hmono : phaseTime hT E hc st₀ hinit (j * n) ≤
          phaseTime hT E hc st₀ hinit (j * n + m) :=
        (phaseTime_strictMono hT E hc st₀ hinit).monotone (Nat.le_add_right (j * n) m)
      have hmono2 : phaseTime hT E hc st₀ hinit (j * n + m) ≤
          phaseTime hT E hc st₀ hinit (j * n + m + 1) :=
        (phaseTime_strictMono hT E hc st₀ hinit).monotone (Nat.le_succ (j * n + m))
      rw [show j * n + (m + 1) = (j * n + m) + 1 by omega]
      calc
        phaseTime hT E hc st₀ hinit (j * n + m + 1) - phaseTime hT E hc st₀ hinit (j * n)
            = (phaseTime hT E hc st₀ hinit (j * n + m + 1) -
                phaseTime hT E hc st₀ hinit (j * n + m)) +
              (phaseTime hT E hc st₀ hinit (j * n + m) -
                phaseTime hT E hc st₀ hinit (j * n)) := by omega
        _ ≤ (2 * (Fintype.card V - 1) + 1) + m * (2 * (Fintype.card V - 1) + 1) :=
            Nat.add_le_add hstep ih
        _ = (m + 1) * (2 * (Fintype.card V - 1) + 1) := by ring
  simpa [iterLen, iterTime, Nat.succ_mul] using hsum n

/-- **Lemma `lem:t1` (`main.tex:244-246`)**: `Δt_j = t_{j+1} - t_j = n + A_j`. -/
theorem iterLen_eq_add_algMoves (j : ℕ) :
    iterLen hT E hc st₀ hinit j = n + iterAlgMoves hT E hc st₀ hinit j := by
  let a := iterTime hT E hc st₀ hinit j
  let b := iterTime hT E hc st₀ hinit (j + 1)
  have hab : a ≤ b := (phaseTime_strictMono hT E hc st₀ hinit).monotone (by
    rw [Nat.succ_mul]; omega)
  have htel := sum_Ico_sub_of_mono (trackingPhase_runExec_mono hT E c st₀) hab
  have hfix_eq :
      ∑ t ∈ Finset.Ico a b,
        (if isFixState (runExec hT (trackingAlg T hn enum) E c st₀ t) then 1 else 0) = n := by
    have hcongr :
        ∑ t ∈ Finset.Ico a b,
          (if isFixState (runExec hT (trackingAlg T hn enum) E c st₀ t) then 1 else 0) =
        ∑ t ∈ Finset.Ico a b,
          (trackingPhase (runExec hT (trackingAlg T hn enum) E c st₀ (t + 1)) -
            trackingPhase (runExec hT (trackingAlg T hn enum) E c st₀ t)) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [runExec_succ, trackingPhase_tickStep]
      omega
    rw [hcongr, htel]
    simp only [a, b, iterTime, trackingPhase_phaseTime, Nat.succ_mul]
    omega
  have hsplit :
      (∑ t ∈ Finset.Ico a b,
        (if isFixState (runExec hT (trackingAlg T hn enum) E c st₀ t) then 1 else 0)) +
      (∑ t ∈ Finset.Ico a b,
        (if isFixState (runExec hT (trackingAlg T hn enum) E c st₀ t) then 0 else 1)) =
      b - a := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ t ∈ Finset.Ico a b,
        (if isFixState (runExec hT (trackingAlg T hn enum) E c st₀ t) then 1 else 0) +
        (if isFixState (runExec hT (trackingAlg T hn enum) E c st₀ t) then 0 else 1) = 1 := by
      intro t _
      cases isFixState (runExec hT (trackingAlg T hn enum) E c st₀ t) <;> simp
    rw [Finset.sum_congr rfl h1]
    simp
  change b - a = n + ∑ t ∈ Finset.Ico a b,
    if isFixState (runExec hT (trackingAlg T hn enum) E c st₀ t) then 0 else 1
  omega

/-- Every iteration lasts at least `n` ticks (`Δt_j ≥ n`). -/
theorem card_le_iterLen (j : ℕ) : n ≤ iterLen hT E hc st₀ hinit j := by
  rw [iterLen_eq_add_algMoves]
  omega

/-- Sharp distance progression across iteration `j`:
`D_{j+1} + A_j ≤ D_j + 2 * iterIncreasingSwaps j`. -/
theorem iterStartDist_succ_add_algMoves_le [Fintype L] (j : ℕ) :
    iterStartDist hT E hc st₀ hinit (j + 1) + iterAlgMoves hT E hc st₀ hinit j ≤
      iterStartDist hT E hc st₀ hinit j + 2 * iterIncreasingSwaps hT E hc st₀ hinit j := by
  let a := iterTime hT E hc st₀ hinit j
  let b := iterTime hT E hc st₀ hinit (j + 1)
  have hab : a ≤ b := (phaseTime_strictMono hT E hc st₀ hinit).monotone (by
    rw [Nat.succ_mul]; omega)
  suffices hgen : ∀ k : ℕ, a ≤ k →
      overallDist T (runExec hT (trackingAlg T hn enum) E c st₀ k).trueLabeling
          (runExec hT (trackingAlg T hn enum) E c st₀ k).hypLabeling +
        (∑ t ∈ Finset.Ico a k,
          if isFixState (runExec hT (trackingAlg T hn enum) E c st₀ t) then 0 else 1) ≤
      overallDist T (runExec hT (trackingAlg T hn enum) E c st₀ a).trueLabeling
          (runExec hT (trackingAlg T hn enum) E c st₀ a).hypLabeling +
        2 * ∑ t ∈ Finset.Ico a k,
          countIncreasingSwaps E (evolverSteps c t) (evolverSteps c (t + 1) - evolverSteps c t)
            (algStep hT (trackingAlg T hn enum) (runExec hT (trackingAlg T hn enum) E c st₀ t)) by
    exact hgen b hab
  intro k
  induction k with
  | zero =>
    intro ha0
    have ha : a = 0 := Nat.eq_zero_of_le_zero ha0
    rw [ha]
    simp
  | succ k ih =>
    intro hak
    by_cases hle : a ≤ k
    · have hih := ih hle
      rw [Finset.sum_Ico_succ_top hle, Finset.sum_Ico_succ_top hle]
      let st_k := runExec hT (trackingAlg T hn enum) E c st₀ k
      let st_alg := algStep hT (trackingAlg T hn enum) st_k
      have hev := overallDist_applyEvolverSwaps_le_increasing hT.connected E
        (evolverSteps c k) (evolverSteps c (k + 1) - evolverSteps c k) st_alg
      rw [runExec_succ, tickStep_eq]
      change overallDist T (applyEvolverSwaps E (evolverSteps c k)
          (evolverSteps c (k + 1) - evolverSteps c k) st_alg).trueLabeling
          (applyEvolverSwaps E (evolverSteps c k)
          (evolverSteps c (k + 1) - evolverSteps c k) st_alg).hypLabeling +
        ((∑ t ∈ Finset.Ico a k,
            if isFixState (runExec hT (trackingAlg T hn enum) E c st₀ t) then 0 else 1) +
          if isFixState st_k then 0 else 1) ≤
        overallDist T (runExec hT (trackingAlg T hn enum) E c st₀ a).trueLabeling
            (runExec hT (trackingAlg T hn enum) E c st₀ a).hypLabeling +
          2 * ((∑ t ∈ Finset.Ico a k, countIncreasingSwaps E (evolverSteps c t)
              (evolverSteps c (t + 1) - evolverSteps c t)
              (algStep hT (trackingAlg T hn enum) (runExec hT (trackingAlg T hn enum) E c st₀ t))) +
            countIncreasingSwaps E (evolverSteps c k) (evolverSteps c (k + 1) - evolverSteps c k)
              st_alg)
      change overallDist T st_k.trueLabeling st_k.hypLabeling + _ ≤ _ at hih
      cases hfix : isFixState st_k
      · have halg_d :
            overallDist T st_alg.trueLabeling st_alg.hypLabeling + 1 =
              overallDist T st_k.trueLabeling st_k.hypLabeling := by
          simpa [st_alg, algStep_trueLabeling] using
            overallDist_algStep_tracking_of_move hT st_k hfix
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · have hfx := algStep_tracking_of_fix hT st_k hfix
        have halg_d :
            overallDist T st_alg.trueLabeling st_alg.hypLabeling =
              overallDist T st_k.trueLabeling st_k.hypLabeling := by
          simp [st_alg, algStep_trueLabeling, hfx.1]
        simp only [↓reduceIte, add_zero]
        omega
    · have ha : a = k + 1 := by omega
      rw [ha]
      simp

/-- `iterIncreasingSwaps j ≤ iterSwaps j`. -/
theorem iterIncreasingSwaps_le_iterSwaps [Fintype L] (j : ℕ) :
    iterIncreasingSwaps hT E hc st₀ hinit j ≤ iterSwaps hT E hc st₀ hinit j := by
  let a := iterTime hT E hc st₀ hinit j
  let b := iterTime hT E hc st₀ hinit (j + 1)
  have hab : a ≤ b := (phaseTime_strictMono hT E hc st₀ hinit).monotone (by
    rw [Nat.succ_mul]; omega)
  calc
    iterIncreasingSwaps hT E hc st₀ hinit j
        ≤ ∑ t ∈ Finset.Ico a b, (evolverSteps c (t + 1) - evolverSteps c t) :=
          Finset.sum_le_sum fun t _ ↦ countIncreasingSwaps_le E _ _ _
    _ = evolverSteps c b - evolverSteps c a :=
          sum_Ico_sub_of_mono (evolverSteps_mono (by linarith)) hab

/-- Core deterministic lower bound from the proof of Lemma `lem:t2` (`main.tex:265-268`):
`D_j ≤ A_j + 2 * m_j`. -/
theorem iterStartDist_le_algMoves_add_two_mul_swaps [Fintype L] (j : ℕ) :
    iterStartDist hT E hc st₀ hinit j ≤
      iterAlgMoves hT E hc st₀ hinit j + 2 * iterSwaps hT E hc st₀ hinit j := by
  let a := iterTime hT E hc st₀ hinit j
  let b := iterTime hT E hc st₀ hinit (j + 1)
  have hab : a ≤ b := (phaseTime_strictMono hT E hc st₀ hinit).monotone (by
    rw [Nat.succ_mul]; omega)
  have hlabel (idx : Fin n) :
      T.dist ((runExec hT (trackingAlg T hn enum) E c st₀ a).trueLabeling (enum idx))
          ((runExec hT (trackingAlg T hn enum) E c st₀ a).hypLabeling (enum idx)) ≤
        (∑ t ∈ Finset.Ico (phaseTime hT E hc st₀ hinit (j * n + idx.val))
            (phaseTime hT E hc st₀ hinit (j * n + idx.val + 1)),
          if isFixState (runExec hT (trackingAlg T hn enum) E c st₀ t) then 0 else 1) +
        ∑ t ∈ Finset.Ico a b,
          countLabelTouches E (enum idx) (evolverSteps c t)
            (evolverSteps c (t + 1) - evolverSteps c t)
            (algStep hT (trackingAlg T hn enum)
              (runExec hT (trackingAlg T hn enum) E c st₀ t)) := by
    let p := j * n + idx.val
    let s := phaseTime hT E hc st₀ hinit p
    let e := phaseTime hT E hc st₀ hinit (p + 1)
    have has : a ≤ s := (phaseTime_strictMono hT E hc st₀ hinit).monotone (Nat.le_add_right _ _)
    have hse : s < e := phaseTime_lt_succ hT E hc st₀ hinit p
    have heb : e ≤ b := (phaseTime_strictMono hT E hc st₀ hinit).monotone (by
      have := idx.isLt; simp only [p, Nat.succ_mul]; omega)
    let τ := e - 1
    have hsτ : s ≤ τ := by omega
    have hτe : τ < e := by omega
    have hτ_fix : isFixState (runExec hT (trackingAlg T hn enum) E c st₀ τ) = true :=
      (isFixState_mem_phase_iff hT E hc st₀ hinit hsτ hτe).mpr (by omega)
    have hτ_idx : (runExec hT (trackingAlg T hn enum) E c st₀ τ).algState.2 = idx := by
      have hph := trackingPhase_eq_of_mem_phase hT E hc st₀ hinit hsτ hτe
      simp only [trackingPhase, p] at hph
      apply Fin.ext
      have hmod := congrArg (· % n) hph
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt (runExec hT (trackingAlg T hn enum) E c st₀ τ).algState.2.isLt,
        Nat.mod_eq_of_lt idx.isLt] at hmod
      exact hmod
    have hdist_τ :
        T.dist ((runExec hT (trackingAlg T hn enum) E c st₀ τ).trueLabeling (enum idx))
          ((runExec hT (trackingAlg T hn enum) E c st₀ τ).hypLabeling (enum idx)) = 0 := by
      have heq : (runExec hT (trackingAlg T hn enum) E c st₀ τ).hypLabeling (enum idx) =
          (runExec hT (trackingAlg T hn enum) E c st₀ τ).trueLabeling (enum idx) := by
        simpa [isFixState, hτ_idx] using hτ_fix
      rw [heq, SimpleGraph.dist_self]
    have hstep_bound : ∀ k : ℕ, a ≤ k → k ≤ τ →
        T.dist ((runExec hT (trackingAlg T hn enum) E c st₀ a).trueLabeling (enum idx))
            ((runExec hT (trackingAlg T hn enum) E c st₀ a).hypLabeling (enum idx)) ≤
          T.dist ((runExec hT (trackingAlg T hn enum) E c st₀ k).trueLabeling (enum idx))
              ((runExec hT (trackingAlg T hn enum) E c st₀ k).hypLabeling (enum idx)) +
          (∑ t ∈ Finset.Ico a k,
            if s ≤ t ∧ ¬isFixState (runExec hT (trackingAlg T hn enum) E c st₀ t) then 1 else 0) +
          ∑ t ∈ Finset.Ico a k,
            countLabelTouches E (enum idx) (evolverSteps c t)
              (evolverSteps c (t + 1) - evolverSteps c t)
              (algStep hT (trackingAlg T hn enum)
                (runExec hT (trackingAlg T hn enum) E c st₀ t)) := by
      intro k
      induction k with
      | zero =>
        intro ha0 _
        have ha : a = 0 := Nat.eq_zero_of_le_zero ha0
        rw [ha]
        simp
      | succ k ih =>
        intro hak hkτ
        by_cases hle : a ≤ k
        · have hih := ih hle (by omega)
          rw [Finset.sum_Ico_succ_top hle, Finset.sum_Ico_succ_top hle]
          let st_k := runExec hT (trackingAlg T hn enum) E c st₀ k
          let st_alg := algStep hT (trackingAlg T hn enum) st_k
          have hev := (dist_applyEvolverSwaps_sub_le_touches hT.connected E (enum idx)
            (evolverSteps c k) (evolverSteps c (k + 1) - evolverSteps c k) st_alg).2
          have hhyp_eq :
              (runExec hT (trackingAlg T hn enum) E c st₀ (k + 1)).hypLabeling =
                st_alg.hypLabeling := by
            rw [runExec_succ, tickStep_eq, applyEvolverSwaps_hypLabeling]
          have htrue_eq :
              (runExec hT (trackingAlg T hn enum) E c st₀ (k + 1)).trueLabeling =
                (applyEvolverSwaps E (evolverSteps c k)
                  (evolverSteps c (k + 1) - evolverSteps c k) st_alg).trueLabeling := by
            rw [runExec_succ, tickStep_eq]
          rw [hhyp_eq, htrue_eq]
          change T.dist _ _ ≤ T.dist (st_k.trueLabeling (enum idx)) (st_k.hypLabeling (enum idx)) +
            _ + _ at hih
          by_cases hsk : s ≤ k
          · have hk_notfix : isFixState st_k = false := by
              cases hf : isFixState st_k
              · rfl
              · have := (isFixState_mem_phase_iff hT E hc st₀ hinit hsk (by omega)).mp hf
                omega
            have hk_idx : st_k.algState.2 = idx := by
              have hph := trackingPhase_eq_of_mem_phase hT E hc st₀ hinit hsk (by omega)
              simp only [trackingPhase, p] at hph
              apply Fin.ext
              have hmod := congrArg (· % n) hph
              rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
                Nat.mod_eq_of_lt st_k.algState.2.isLt, Nat.mod_eq_of_lt idx.isLt] at hmod
              exact hmod
            have hmv := (algStep_tracking_of_move hT st_k hk_notfix).2.2.2
            rw [hk_idx] at hmv
            have halg_d :
                T.dist (st_alg.trueLabeling (enum idx)) (st_alg.hypLabeling (enum idx)) + 1 =
                  T.dist (st_k.trueLabeling (enum idx)) (st_k.hypLabeling (enum idx)) := by
              simpa [st_alg, algStep_trueLabeling] using hmv
            have hcond : (if s ≤ k ∧ ¬isFixState st_k = true then 1 else 0) = 1 := by
              simp [hsk, hk_notfix]
            change _ ≤ _ + (_ + if s ≤ k ∧ ¬isFixState st_k = true then 1 else 0) +
              (_ + countLabelTouches E (enum idx) (evolverSteps c k)
                (evolverSteps c (k + 1) - evolverSteps c k) st_alg)
            rw [hcond]
            omega
          · have hk_lt_p : trackingPhase st_k < p := by
              have hlt_s : k < s := by omega
              have hle_p : trackingPhase st_k ≤ p := by
                have := trackingPhase_runExec_mono hT E c st₀ (Nat.le_of_lt hlt_s)
                dsimp only at this
                rwa [trackingPhase_phaseTime hT E hc st₀ hinit] at this
              have hne_p : trackingPhase st_k ≠ p := by
                classical
                exact Nat.find_min (exists_time_trackingPhase_eq hT E hc st₀ hinit p) hlt_s
              omega
            have hk_ge : j * n ≤ trackingPhase st_k := by
              have := trackingPhase_runExec_mono hT E c st₀ hle
              dsimp only at this
              rwa [show a = phaseTime hT E hc st₀ hinit (j * n) from rfl,
                trackingPhase_phaseTime hT E hc st₀ hinit] at this
            have hk_ne_idx : st_k.algState.2 ≠ idx := by
              intro heq
              have hph : trackingPhase st_k = st_k.algState.1 * n + idx.val := by
                simp [trackingPhase, heq]
              have h1 : j ≤ st_k.algState.1 := by
                by_contra hlt
                push Not at hlt
                have hmul : (st_k.algState.1 + 1) * n ≤ j * n :=
                  Nat.mul_le_mul_right n (by omega)
                rw [Nat.add_mul, one_mul] at hmul
                have := idx.isLt
                omega
              have h2 : st_k.algState.1 < j := by
                by_contra hge
                push Not at hge
                have hmul : j * n ≤ st_k.algState.1 * n := Nat.mul_le_mul_right n hge
                simp only [p] at hk_lt_p
                omega
              omega
            have hhyp_unchanged : st_alg.hypLabeling (enum idx) = st_k.hypLabeling (enum idx) := by
              cases hf : isFixState st_k
              · exact (algStep_tracking_of_move hT st_k hf).2.2.1 (enum idx)
                  (fun h ↦ hk_ne_idx (enum.injective h).symm)
              · rw [show st_alg = algStep hT (trackingAlg T hn enum) st_k from rfl,
                  (algStep_tracking_of_fix hT st_k hf).1]
            have halg_d :
                T.dist (st_alg.trueLabeling (enum idx)) (st_alg.hypLabeling (enum idx)) =
                  T.dist (st_k.trueLabeling (enum idx)) (st_k.hypLabeling (enum idx)) := by
              simp [st_alg, algStep_trueLabeling, hhyp_unchanged]
            have hcond : (if s ≤ k ∧ ¬isFixState st_k = true then 1 else 0) = 0 := by
              simp [hsk]
            change _ ≤ _ + (_ + if s ≤ k ∧ ¬isFixState st_k = true then 1 else 0) +
              (_ + countLabelTouches E (enum idx) (evolverSteps c k)
                (evolverSteps c (k + 1) - evolverSteps c k) st_alg)
            rw [hcond]
            omega
        · have ha : a = k + 1 := by omega
          rw [ha]
          simp
    have hτ := hstep_bound τ (by omega) le_rfl
    rw [hdist_τ, zero_add] at hτ
    have hmoves_le :
        (∑ t ∈ Finset.Ico a τ,
          if s ≤ t ∧ ¬isFixState (runExec hT (trackingAlg T hn enum) E c st₀ t) then 1 else 0) ≤
        ∑ t ∈ Finset.Ico s e,
          if isFixState (runExec hT (trackingAlg T hn enum) E c st₀ t) then 0 else 1 := by
      have hsub : Finset.Ico s τ ⊆ Finset.Ico s e := Finset.Ico_subset_Ico_right (by omega)
      calc
        (∑ t ∈ Finset.Ico a τ,
            if s ≤ t ∧ ¬isFixState (runExec hT (trackingAlg T hn enum) E c st₀ t) then 1 else 0)
            = ∑ t ∈ Finset.Ico s τ,
                if isFixState (runExec hT (trackingAlg T hn enum) E c st₀ t) then 0 else 1 := by
              rw [← Finset.sum_Ico_consecutive _ has hsτ]
              have hzero :
                  ∑ t ∈ Finset.Ico a s,
                    (if s ≤ t ∧ ¬isFixState (runExec hT (trackingAlg T hn enum) E c st₀ t)
                      then 1 else 0) = 0 := by
                refine Finset.sum_eq_zero fun t ht ↦ ?_
                have hts : t < s := (Finset.mem_Ico.mp ht).2
                have : ¬s ≤ t := by omega
                simp [this]
              rw [hzero, zero_add]
              refine Finset.sum_congr rfl fun t ht ↦ ?_
              have hst : s ≤ t := (Finset.mem_Ico.mp ht).1
              cases isFixState (runExec hT (trackingAlg T hn enum) E c st₀ t) <;> simp [hst]
        _ ≤ ∑ t ∈ Finset.Ico s e,
              if isFixState (runExec hT (trackingAlg T hn enum) E c st₀ t) then 0 else 1 :=
          Finset.sum_le_sum_of_subset hsub
    have htouch_le :
        ∑ t ∈ Finset.Ico a τ,
          countLabelTouches E (enum idx) (evolverSteps c t)
            (evolverSteps c (t + 1) - evolverSteps c t)
            (algStep hT (trackingAlg T hn enum) (runExec hT (trackingAlg T hn enum) E c st₀ t)) ≤
        ∑ t ∈ Finset.Ico a b,
          countLabelTouches E (enum idx) (evolverSteps c t)
            (evolverSteps c (t + 1) - evolverSteps c t)
            (algStep hT (trackingAlg T hn enum) (runExec hT (trackingAlg T hn enum) E c st₀ t)) :=
      Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (by omega))
    exact hτ.trans (Nat.add_le_add hmoves_le htouch_le)
  have hsum_dist :
      iterStartDist hT E hc st₀ hinit j =
        ∑ idx : Fin n,
          T.dist ((runExec hT (trackingAlg T hn enum) E c st₀ a).trueLabeling (enum idx))
            ((runExec hT (trackingAlg T hn enum) E c st₀ a).hypLabeling (enum idx)) := by
    simp only [iterStartDist, overallDist_eq_sum, a]
    exact (Fintype.sum_equiv enum _ _ fun _ ↦ rfl).symm
  have hsum_moves :
      ∑ idx : Fin n,
        (∑ t ∈ Finset.Ico (phaseTime hT E hc st₀ hinit (j * n + idx.val))
            (phaseTime hT E hc st₀ hinit (j * n + idx.val + 1)),
          if isFixState (runExec hT (trackingAlg T hn enum) E c st₀ t) then 0 else 1) =
      iterAlgMoves hT E hc st₀ hinit j := by
    let f : ℕ → ℕ := fun t ↦
      if isFixState (runExec hT (trackingAlg T hn enum) E c st₀ t) then 0 else 1
    have hgen : ∀ m : ℕ,
        ∑ i ∈ Finset.range m,
          ∑ t ∈ Finset.Ico (phaseTime hT E hc st₀ hinit (j * n + i))
              (phaseTime hT E hc st₀ hinit (j * n + i + 1)), f t =
        ∑ t ∈ Finset.Ico (phaseTime hT E hc st₀ hinit (j * n))
            (phaseTime hT E hc st₀ hinit (j * n + m)), f t := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, show j * n + (m + 1) = j * n + m + 1 by omega]
        exact Finset.sum_Ico_consecutive f
          ((phaseTime_strictMono hT E hc st₀ hinit).monotone (Nat.le_add_right _ _))
          ((phaseTime_strictMono hT E hc st₀ hinit).monotone (Nat.le_succ _))
    rw [Fin.sum_univ_eq_sum_range (fun i ↦
      ∑ t ∈ Finset.Ico (phaseTime hT E hc st₀ hinit (j * n + i))
        (phaseTime hT E hc st₀ hinit (j * n + i + 1)), f t) n, hgen n]
    simp only [iterAlgMoves, iterTime, Nat.succ_mul, f]
  have hsum_touches :
      ∑ idx : Fin n,
        ∑ t ∈ Finset.Ico a b,
          countLabelTouches E (enum idx) (evolverSteps c t)
            (evolverSteps c (t + 1) - evolverSteps c t)
            (algStep hT (trackingAlg T hn enum) (runExec hT (trackingAlg T hn enum) E c st₀ t)) =
      2 * iterSwaps hT E hc st₀ hinit j := by
    rw [Finset.sum_comm]
    have hinner (t : ℕ) :
        ∑ idx : Fin n,
          countLabelTouches E (enum idx) (evolverSteps c t)
            (evolverSteps c (t + 1) - evolverSteps c t)
            (algStep hT (trackingAlg T hn enum) (runExec hT (trackingAlg T hn enum) E c st₀ t)) =
        2 * (evolverSteps c (t + 1) - evolverSteps c t) := by
      rw [Fintype.sum_equiv enum _ (fun l ↦ countLabelTouches E l (evolverSteps c t)
        (evolverSteps c (t + 1) - evolverSteps c t)
        (algStep hT (trackingAlg T hn enum) (runExec hT (trackingAlg T hn enum) E c st₀ t)))
        (fun _ ↦ rfl)]
      exact sum_countLabelTouches E _ _ _
    rw [Finset.sum_congr rfl fun t _ ↦ hinner t, ← Finset.mul_sum,
      sum_Ico_sub_of_mono (evolverSteps_mono (by linarith)) hab]
    rfl
  calc
    iterStartDist hT E hc st₀ hinit j
        = ∑ idx : Fin n,
            T.dist ((runExec hT (trackingAlg T hn enum) E c st₀ a).trueLabeling (enum idx))
              ((runExec hT (trackingAlg T hn enum) E c st₀ a).hypLabeling (enum idx)) := hsum_dist
    _ ≤ ∑ idx : Fin n,
          ((∑ t ∈ Finset.Ico (phaseTime hT E hc st₀ hinit (j * n + idx.val))
              (phaseTime hT E hc st₀ hinit (j * n + idx.val + 1)),
            if isFixState (runExec hT (trackingAlg T hn enum) E c st₀ t) then 0 else 1) +
          ∑ t ∈ Finset.Ico a b,
            countLabelTouches E (enum idx) (evolverSteps c t)
              (evolverSteps c (t + 1) - evolverSteps c t)
              (algStep hT (trackingAlg T hn enum)
                (runExec hT (trackingAlg T hn enum) E c st₀ t))) :=
          Finset.sum_le_sum fun idx _ ↦ hlabel idx
    _ = iterAlgMoves hT E hc st₀ hinit j + 2 * iterSwaps hT E hc st₀ hinit j := by
          rw [Finset.sum_add_distrib, hsum_moves, hsum_touches]

/-- **Lemma `lem:t2` (`main.tex:258-260`, exact form when `m_j ≤ Δt_j / c`)**:
Whenever the number of evolver swaps during iteration `j` satisfies `m_j ≤ Δt_j / c`,
`Δt_j ≥ c / (2 + c) * (D_j + n)`. -/
theorem iterLen_ge_of_swaps_le [Fintype L] (j : ℕ)
    (hsw : (iterSwaps hT E hc st₀ hinit j : ℝ) ≤ (iterLen hT E hc st₀ hinit j : ℝ) / c) :
    c / (2 + c) * ((iterStartDist hT E hc st₀ hinit j : ℝ) + n) ≤
      (iterLen hT E hc st₀ hinit j : ℝ) := by
  have ht1R : (iterLen hT E hc st₀ hinit j : ℝ) =
      (n : ℝ) + (iterAlgMoves hT E hc st₀ hinit j : ℝ) := by
    exact_mod_cast iterLen_eq_add_algMoves hT E hc st₀ hinit j
  have hcoreR : (iterStartDist hT E hc st₀ hinit j : ℝ) ≤
      (iterAlgMoves hT E hc st₀ hinit j : ℝ) + 2 * (iterSwaps hT E hc st₀ hinit j : ℝ) := by
    exact_mod_cast iterStartDist_le_algMoves_add_two_mul_swaps hT E hc st₀ hinit j
  have hcpos : (0 : ℝ) < c := by linarith
  have h2c : (0 : ℝ) < 2 + c := by linarith
  have hmul : c * (iterSwaps hT E hc st₀ hinit j : ℝ) ≤ (iterLen hT E hc st₀ hinit j : ℝ) := by
    have := (le_div_iff₀ hcpos).mp hsw
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ h2c]
  nlinarith

/-- **Sharp unconditional Lemma `lem:t2` under the unaligned discrete periodic clock**:
`Δt_j ≥ c / (2 + c) * (D_j + n - 2)` holds unconditionally for every iteration `j`. -/
theorem iterLen_ge_periodic [Fintype L] (j : ℕ) :
    c / (2 + c) * ((iterStartDist hT E hc st₀ hinit j : ℝ) + n - 2) ≤
      (iterLen hT E hc st₀ hinit j : ℝ) := by
  have ht1R : (iterLen hT E hc st₀ hinit j : ℝ) =
      (n : ℝ) + (iterAlgMoves hT E hc st₀ hinit j : ℝ) := by
    exact_mod_cast iterLen_eq_add_algMoves hT E hc st₀ hinit j
  have hcoreR : (iterStartDist hT E hc st₀ hinit j : ℝ) ≤
      (iterAlgMoves hT E hc st₀ hinit j : ℝ) + 2 * (iterSwaps hT E hc st₀ hinit j : ℝ) := by
    exact_mod_cast iterStartDist_le_algMoves_add_two_mul_swaps hT E hc st₀ hinit j
  have hab : iterTime hT E hc st₀ hinit j ≤ iterTime hT E hc st₀ hinit (j + 1) :=
    (phaseTime_strictMono hT E hc st₀ hinit).monotone (by rw [Nat.succ_mul]; omega)
  have hsw := (evolverSteps_sub_lt_div_add_one (c := c) (by linarith) hab).le
  have hcpos : (0 : ℝ) < c := by linarith
  have h2c : (0 : ℝ) < 2 + c := by linarith
  have hmul : c * (iterSwaps hT E hc st₀ hinit j : ℝ) ≤
      (iterLen hT E hc st₀ hinit j : ℝ) + c := by
    have := mul_le_mul_of_nonneg_left hsw hcpos.le
    rw [mul_add, mul_div_cancel₀ _ hcpos.ne', mul_one] at this
    exact this
  rw [div_mul_eq_mul_div, div_le_iff₀ h2c]
  nlinarith

end PhaseAndIter

/-- Sharp specialization of `lem:t2` at `c = 2`: `D_j + n ≤ 2 * Δt_j + 1`. -/
theorem two_mul_iterLen_ge_at_two {V L : Type*} [DecidableEq V] [DecidableEq L] [Fintype L]
    {T : SimpleGraph V} (hT : T.IsTree) {n : ℕ} {hn : 0 < n} {enum : Fin n ≃ L}
    (E : AdversarialEvolver T (trackingAlg T hn enum))
    (st₀ : ExecState T (trackingAlg T hn enum)) (hinit : trackingPhase st₀ = 0) (j : ℕ) :
    iterStartDist hT E (le_refl 2) st₀ hinit j + n ≤
      2 * iterLen hT E (le_refl 2) st₀ hinit j + 1 := by
  have ht1 := iterLen_eq_add_algMoves hT E (le_refl 2) st₀ hinit j
  have hcore := iterStartDist_le_algMoves_add_two_mul_swaps hT E (le_refl 2) st₀ hinit j
  have hab : iterTime hT E (le_refl 2) st₀ hinit j ≤
      iterTime hT E (le_refl 2) st₀ hinit (j + 1) :=
    (phaseTime_strictMono hT E (le_refl 2) st₀ hinit).monotone (by rw [Nat.succ_mul]; omega)
  have hsw : iterSwaps hT E (le_refl 2) st₀ hinit j ≤
      (iterLen hT E (le_refl 2) st₀ hinit j + 1) / 2 := by
    have h := evolverSteps_sub_le_half_succ (c := 2) le_rfl
      (s := iterTime hT E (le_refl 2) st₀ hinit j) (m := iterLen hT E (le_refl 2) st₀ hinit j)
    have hadd : iterTime hT E (le_refl 2) st₀ hinit j +
        iterLen hT E (le_refl 2) st₀ hinit j =
        iterTime hT E (le_refl 2) st₀ hinit (j + 1) := by
      simp [iterLen]; omega
    simpa [iterSwaps, hadd] using h
  omega

/-- `iterTime j` equals `phaseTime (j * n)`. -/
theorem iterTime_eq_phaseTime {V L : Type*} [DecidableEq V] [DecidableEq L]
    {T : SimpleGraph V} (hT : T.IsTree) {n : ℕ} {hn : 0 < n} {enum : Fin n ≃ L}
    (E : AdversarialEvolver T (trackingAlg T hn enum)) {c : ℝ} (hc : 2 ≤ c)
    (st₀ : ExecState T (trackingAlg T hn enum)) (hinit : trackingPhase st₀ = 0) (j : ℕ) :
    iterTime hT E hc st₀ hinit j = phaseTime hT E hc st₀ hinit (j * n) := by
  rfl

/-- `iterTime` is strictly monotone in the iteration index `j`. -/
theorem iterTime_strictMono {V L : Type*} [DecidableEq V] [DecidableEq L]
    {T : SimpleGraph V} (hT : T.IsTree) {n : ℕ} {hn : 0 < n} {enum : Fin n ≃ L}
    (E : AdversarialEvolver T (trackingAlg T hn enum)) {c : ℝ} (hc : 2 ≤ c)
    (st₀ : ExecState T (trackingAlg T hn enum)) (hinit : trackingPhase st₀ = 0) :
    StrictMono (iterTime hT E hc st₀ hinit) := fun _ _ h ↦
  phaseTime_strictMono hT E hc st₀ hinit (Nat.mul_lt_mul_of_pos_right h hn)

/-- `iterTime j + iterLen j = iterTime (j + 1)`. -/
theorem iterTime_add_iterLen {V L : Type*} [DecidableEq V] [DecidableEq L]
    {T : SimpleGraph V} (hT : T.IsTree) {n : ℕ} {hn : 0 < n} {enum : Fin n ≃ L}
    (E : AdversarialEvolver T (trackingAlg T hn enum)) {c : ℝ} (hc : 2 ≤ c)
    (st₀ : ExecState T (trackingAlg T hn enum)) (hinit : trackingPhase st₀ = 0) (j : ℕ) :
    iterTime hT E hc st₀ hinit j + iterLen hT E hc st₀ hinit j =
      iterTime hT E hc st₀ hinit (j + 1) := by
  have hle : iterTime hT E hc st₀ hinit j ≤ iterTime hT E hc st₀ hinit (j + 1) :=
    (iterTime_strictMono hT E hc st₀ hinit (Nat.lt_succ_self j)).le
  change iterTime hT E hc st₀ hinit j +
    (iterTime hT E hc st₀ hinit (j + 1) - iterTime hT E hc st₀ hinit j) = _
  omega

/-- Deterministic upper bound on `iterTime j`: `iterTime j ≤ j * (n * (2 * (|V| - 1) + 1))`. -/
theorem iterTime_le_mul {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    {T : SimpleGraph V} (hT : T.IsTree) {n : ℕ} {hn : 0 < n} {enum : Fin n ≃ L}
    (E : AdversarialEvolver T (trackingAlg T hn enum)) {c : ℝ} (hc : 2 ≤ c)
    (st₀ : ExecState T (trackingAlg T hn enum)) (hinit : trackingPhase st₀ = 0) (j : ℕ) :
    iterTime hT E hc st₀ hinit j ≤ j * (n * (2 * (Fintype.card V - 1) + 1)) := by
  induction j with
  | zero =>
    rw [iterTime_eq_phaseTime, zero_mul, phaseTime_zero, zero_mul]
  | succ j ih =>
    have hadd := iterTime_add_iterLen hT E hc st₀ hinit j
    have hlen := iterLen_le_mul_two_card hT E hc st₀ hinit j
    rw [Nat.succ_mul]
    omega

/-- `iterSwaps j = evolverSteps c (iterTime (j + 1)) - evolverSteps c (iterTime j)`. -/
theorem iterSwaps_eq_sub {V L : Type*} [DecidableEq V] [DecidableEq L]
    {T : SimpleGraph V} (hT : T.IsTree) {n : ℕ} {hn : 0 < n} {enum : Fin n ≃ L}
    (E : AdversarialEvolver T (trackingAlg T hn enum)) {c : ℝ} (hc : 2 ≤ c)
    (st₀ : ExecState T (trackingAlg T hn enum)) (hinit : trackingPhase st₀ = 0) (j : ℕ) :
    iterSwaps hT E hc st₀ hinit j =
      evolverSteps c (iterTime hT E hc st₀ hinit (j + 1)) -
        evolverSteps c (iterTime hT E hc st₀ hinit j) := by
  rfl

/-- `iterStartDist j` equals `overallDist` at tick `iterTime j`. -/
theorem iterStartDist_eq_overallDist {V L : Type*} [DecidableEq V] [DecidableEq L] [Fintype L]
    {T : SimpleGraph V} (hT : T.IsTree) {n : ℕ} {hn : 0 < n} {enum : Fin n ≃ L}
    (E : AdversarialEvolver T (trackingAlg T hn enum)) {c : ℝ} (hc : 2 ≤ c)
    (st₀ : ExecState T (trackingAlg T hn enum)) (hinit : trackingPhase st₀ = 0) (j : ℕ) :
    iterStartDist hT E hc st₀ hinit j =
      overallDist T
        (runExec hT (trackingAlg T hn enum) E c st₀ (iterTime hT E hc st₀ hinit j)).trueLabeling
        (runExec hT (trackingAlg T hn enum) E c st₀
          (iterTime hT E hc st₀ hinit j)).hypLabeling := by
  rfl

/-- Number of non-increasing evolver swaps in iteration `j` equals the sum of per-tick
non-increasing counts over `[iterTime j, iterTime (j + 1))`. -/
theorem iterSwaps_sub_iterIncreasingSwaps_eq_sum {V L : Type*} [DecidableEq V] [DecidableEq L]
    [Fintype L] {T : SimpleGraph V} (hT : T.IsTree) {n : ℕ} {hn : 0 < n} {enum : Fin n ≃ L}
    (E : AdversarialEvolver T (trackingAlg T hn enum)) {c : ℝ} (hc : 2 ≤ c)
    (st₀ : ExecState T (trackingAlg T hn enum)) (hinit : trackingPhase st₀ = 0) (j : ℕ) :
    iterSwaps hT E hc st₀ hinit j - iterIncreasingSwaps hT E hc st₀ hinit j =
      ∑ t ∈ Finset.Ico (iterTime hT E hc st₀ hinit j) (iterTime hT E hc st₀ hinit (j + 1)),
        ((evolverSteps c (t + 1) - evolverSteps c t) -
          countIncreasingSwaps E (evolverSteps c t) (evolverSteps c (t + 1) - evolverSteps c t)
            (algStep hT (trackingAlg T hn enum)
              (runExec hT (trackingAlg T hn enum) E c st₀ t))) := by
  let a := iterTime hT E hc st₀ hinit j
  let b := iterTime hT E hc st₀ hinit (j + 1)
  have hab : a ≤ b := (iterTime_strictMono hT E hc st₀ hinit (Nat.lt_succ_self j)).le
  have hsum_add :
      (∑ t ∈ Finset.Ico a b,
        ((evolverSteps c (t + 1) - evolverSteps c t) -
          countIncreasingSwaps E (evolverSteps c t) (evolverSteps c (t + 1) - evolverSteps c t)
            (algStep hT (trackingAlg T hn enum)
              (runExec hT (trackingAlg T hn enum) E c st₀ t)))) +
      iterIncreasingSwaps hT E hc st₀ hinit j = iterSwaps hT E hc st₀ hinit j := by
    change _ + (∑ t ∈ Finset.Ico a b, _) = evolverSteps c b - evolverSteps c a
    rw [← Finset.sum_add_distrib]
    have hcongr :
        ∑ t ∈ Finset.Ico a b,
          ((evolverSteps c (t + 1) - evolverSteps c t -
            countIncreasingSwaps E (evolverSteps c t) (evolverSteps c (t + 1) - evolverSteps c t)
              (algStep hT (trackingAlg T hn enum)
                (runExec hT (trackingAlg T hn enum) E c st₀ t))) +
          countIncreasingSwaps E (evolverSteps c t) (evolverSteps c (t + 1) - evolverSteps c t)
            (algStep hT (trackingAlg T hn enum)
              (runExec hT (trackingAlg T hn enum) E c st₀ t))) =
        ∑ t ∈ Finset.Ico a b, (evolverSteps c (t + 1) - evolverSteps c t) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hle := countIncreasingSwaps_le E (evolverSteps c t)
        (evolverSteps c (t + 1) - evolverSteps c t)
        (algStep hT (trackingAlg T hn enum) (runExec hT (trackingAlg T hn enum) E c st₀ t))
      omega
    rw [hcongr, sum_Ico_sub_of_mono (evolverSteps_mono (by linarith)) hab]
  exact Nat.sub_eq_of_eq_add hsum_add.symm

/-- `isFixState st = true` iff the current label's hypothesized vertex equals its true vertex. -/
theorem isFixState_eq_true_iff {V L : Type*} {T : SimpleGraph V} {n : ℕ} {hn : 0 < n}
    {enum : Fin n ≃ L} (st : ExecState T (trackingAlg T hn enum)) :
    isFixState st = true ↔
      st.hypLabeling (enum st.algState.2) = st.trueLabeling (enum st.algState.2) := by
  classical
  simp [isFixState]

/-- `pathGraph n` is a tree for `n ≥ 1`. -/
theorem isTree_pathGraph {n : ℕ} (hn : 0 < n) : (pathGraph n).IsTree := by
  refine ⟨connected_pathGraph.mpr (by omega), ?_⟩
  have hcov (a b : Fin n) : a ⋖ b ↔ a.val + 1 = b.val := by
    constructor
    · rintro ⟨hab, hmid⟩
      have hlt : a.val < b.val := hab
      by_contra hne
      have hle : a.val + 1 < b.val := by omega
      exact hmid (show a < ⟨a.val + 1, by omega⟩ from Nat.lt_succ_self _) hle
    · intro heq
      refine ⟨by exact (by omega : a.val < b.val), fun c hac hcb ↦ ?_⟩
      have h1 : a.val < c.val := hac
      have h2 : c.val < b.val := hcb
      omega
  have heq : pathGraph n = SimpleGraph.hasse (Fin n) := by
    ext a b
    rw [pathGraph_adj, SimpleGraph.hasse_adj, hcov, hcov]
  rw [heq]
  exact SimpleGraph.isAcyclic_hasse_of_linearOrder (Fin n)

end TrackingAlgorithm

section AdversarialSpeedupGtTwo

/-- Elementary geometric recurrence inequality used in Theorems `thm:fin1` and `thm:fin2`. -/
theorem affine_contraction_iterate {r b : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hb : 0 ≤ b)
    (u : ℕ → ℝ) (hrec : ∀ j, u (j + 1) ≤ r * u j + b) (k j : ℕ) :
    u (j + k) ≤ r ^ k * u j + b / (1 - r) := by
  induction k with
  | zero =>
    simp only [add_zero, pow_zero, one_mul]
    have hnonneg : 0 ≤ b / (1 - r) := div_nonneg hb (by linarith)
    linarith
  | succ k ih =>
    have h1 := hrec (j + k)
    have h2 : r * u (j + k) ≤ r * (r ^ k * u j + b / (1 - r)) :=
      mul_le_mul_of_nonneg_left ih hr0
    have h1mr : 0 < 1 - r := by linarith
    calc
      u (j + (k + 1)) = u (j + k + 1) := by rw [add_assoc]
      _ ≤ r * u (j + k) + b := h1
      _ ≤ r * (r ^ k * u j + b / (1 - r)) + b := by linarith
      _ = r ^ (k + 1) * u j + b / (1 - r) := by
          rw [pow_succ']
          field_simp [h1mr.ne']
          ring

/-- **Theorem `thm:fin2` (`main.tex:379-403`)**:
For any finite tree `T` of size `n ≥ 1` (no degree bound required), any speedup factor `c > 2`,
any (possibly adaptive) adversarial evolver `E`, and any initial true/hypothesized labelings,
there exists `z : ℕ` (depending only on `n` and `c`) such that for all iterations `j > z`,
Algorithm 1 achieves `D_j ≤ (1 + 4 / (c - 2)) * n + 4 * c / (c - 2)` (`O(n)`). -/
theorem adversarial_evolver_steady_state_dist {V L : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq L] [Fintype L] {T : SimpleGraph V} (hT : T.IsTree) {n : ℕ} (hn : 0 < n)
    (hcard : Fintype.card V = n) (enum : Fin n ≃ L) {c : ℝ} (hc : 2 < c)
    (E : AdversarialEvolver T (trackingAlg T hn enum))
    (st₀ : ExecState T (trackingAlg T hn enum)) (hinit : trackingPhase st₀ = 0) :
    ∃ z : ℕ, ∀ j > z,
      (iterStartDist hT E hc.le st₀ hinit j : ℝ) ≤
        (1 + 4 / (c - 2)) * (n : ℝ) + 4 * c / (c - 2) := by
  let r : ℝ := 4 / (2 + c)
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := by
    dsimp [r]
    rw [div_lt_one (by linarith)]
    linarith
  let b : ℝ := 4 / (2 + c) * (n : ℝ) + 4 * c / (2 + c)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hrec : ∀ j : ℕ,
      (iterStartDist hT E hc.le st₀ hinit (j + 1) : ℝ) ≤
        r * (iterStartDist hT E hc.le st₀ hinit j : ℝ) + b := by
    intro j
    have hstep := iterStartDist_succ_add_algMoves_le hT E hc.le st₀ hinit j
    have hinc := iterIncreasingSwaps_le_iterSwaps hT E hc.le st₀ hinit j
    have ht1 := iterLen_eq_add_algMoves hT E hc.le st₀ hinit j
    have ht2 := iterLen_ge_periodic hT E hc.le st₀ hinit j
    have hab : iterTime hT E hc.le st₀ hinit j ≤ iterTime hT E hc.le st₀ hinit (j + 1) :=
      (phaseTime_strictMono hT E hc.le st₀ hinit).monotone (by rw [Nat.succ_mul]; omega)
    have hsw := (evolverSteps_sub_lt_div_add_one (c := c) (by linarith) hab).le
    have hstepR : (iterStartDist hT E hc.le st₀ hinit (j + 1) : ℝ) +
        (iterAlgMoves hT E hc.le st₀ hinit j : ℝ) ≤
        (iterStartDist hT E hc.le st₀ hinit j : ℝ) +
          2 * (iterSwaps hT E hc.le st₀ hinit j : ℝ) := by
      have : iterStartDist hT E hc.le st₀ hinit (j + 1) + iterAlgMoves hT E hc.le st₀ hinit j ≤
          iterStartDist hT E hc.le st₀ hinit j + 2 * iterSwaps hT E hc.le st₀ hinit j := by
        omega
      exact_mod_cast this
    have ht1R : (iterLen hT E hc.le st₀ hinit j : ℝ) =
        (n : ℝ) + (iterAlgMoves hT E hc.le st₀ hinit j : ℝ) := by exact_mod_cast ht1
    have h1sub : (0 : ℝ) < 1 - 2 / c := by
      rw [sub_pos, div_lt_one (by linarith)]
      exact hc
    have hmul_t2 : (1 - 2 / c) * (c / (2 + c) *
        ((iterStartDist hT E hc.le st₀ hinit j : ℝ) + n - 2)) ≤
        (1 - 2 / c) * (iterLen hT E hc.le st₀ hinit j : ℝ) :=
      mul_le_mul_of_nonneg_left ht2 h1sub.le
    have hc_ne : c ≠ 0 := by linarith
    have h2c_ne : 2 + c ≠ 0 := by linarith
    have halg_id :
        (1 - 2 / c) * (c / (2 + c) * ((iterStartDist hT E hc.le st₀ hinit j : ℝ) + n - 2)) =
          (c - 2) / (2 + c) * ((iterStartDist hT E hc.le st₀ hinit j : ℝ) + n - 2) := by
      field_simp [hc_ne, h2c_ne]
    have hcomb :
        (iterStartDist hT E hc.le st₀ hinit (j + 1) : ℝ) ≤
          (iterStartDist hT E hc.le st₀ hinit j : ℝ) + (n : ℝ) + 2 -
            (1 - 2 / c) * (iterLen hT E hc.le st₀ hinit j : ℝ) := by
      have hsw' : 2 * (iterSwaps hT E hc.le st₀ hinit j : ℝ) ≤
          2 / c * (iterLen hT E hc.le st₀ hinit j : ℝ) + 2 := by
        have := mul_le_mul_of_nonneg_left hsw (by norm_num : (0 : ℝ) ≤ 2)
        change 2 * (iterSwaps hT E hc.le st₀ hinit j : ℝ) ≤
          2 * ((iterLen hT E hc.le st₀ hinit j : ℝ) / c + 1) at this
        linarith [show 2 * ((iterLen hT E hc.le st₀ hinit j : ℝ) / c + 1) =
          2 / c * (iterLen hT E hc.le st₀ hinit j : ℝ) + 2 by ring]
      linarith
    have hfin :
        (iterStartDist hT E hc.le st₀ hinit j : ℝ) + (n : ℝ) + 2 -
            (c - 2) / (2 + c) * ((iterStartDist hT E hc.le st₀ hinit j : ℝ) + n - 2) =
          r * (iterStartDist hT E hc.le st₀ hinit j : ℝ) + b := by
      dsimp [r, b]
      field_simp [h2c_ne]
      ring
    linarith
  obtain ⟨z, hz⟩ : ∃ z : ℕ, r ^ z * (n : ℝ) ≤ 1 := by
    have hlim : Filter.Tendsto (fun k : ℕ ↦ r ^ k * (n : ℝ)) Filter.atTop (nhds (0 * (n : ℝ))) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).mul_const (n : ℝ)
    rw [zero_mul] at hlim
    obtain ⟨z, hz⟩ := Filter.eventually_atTop.mp (hlim.eventually (Iio_mem_nhds zero_lt_one))
    exact ⟨z, (hz z le_rfl).le⟩
  refine ⟨z, fun j hj ↦ ?_⟩
  have hiter := affine_contraction_iterate hr0.le hr1 hb
    (fun k ↦ (iterStartDist hT E hc.le st₀ hinit k : ℝ)) hrec z (j - z)
  rw [Nat.sub_add_cancel (by omega)] at hiter
  have hD_sq : (iterStartDist hT E hc.le st₀ hinit (j - z) : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h := overallDist_le_sq hT.connected
      (runExec hT (trackingAlg T hn enum) E c st₀
        (iterTime hT E hc.le st₀ hinit (j - z))).trueLabeling
      (runExec hT (trackingAlg T hn enum) E c st₀
        (iterTime hT E hc.le st₀ hinit (j - z))).hypLabeling
    rw [hcard] at h
    exact_mod_cast h
  have hterm1 : r ^ z * (iterStartDist hT E hc.le st₀ hinit (j - z) : ℝ) ≤ (n : ℝ) := by
    calc
      r ^ z * (iterStartDist hT E hc.le st₀ hinit (j - z) : ℝ)
          ≤ r ^ z * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hD_sq (pow_nonneg hr0.le z)
      _ = (r ^ z * (n : ℝ)) * (n : ℝ) := by ring
      _ ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg n)
      _ = (n : ℝ) := one_mul _
  have hterm2 : b / (1 - r) = 4 / (c - 2) * (n : ℝ) + 4 * c / (c - 2) := by
    have h2c : (2 + c : ℝ) ≠ 0 := by linarith
    have hc2 : (c - 2 : ℝ) ≠ 0 := by linarith
    have h1mr : 1 - r = (c - 2) / (2 + c) := by
      dsimp [r]
      field_simp [h2c]
      ring
    rw [h1mr]
    dsimp [b]
    field_simp [h2c, hc2]
  linarith

end AdversarialSpeedupGtTwo

end Papers.arxiv_2203_16264

end
