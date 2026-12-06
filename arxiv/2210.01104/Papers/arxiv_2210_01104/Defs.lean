module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Ghaffari, "Local Computation of
   Maximal Independent Set", arXiv:2210.01104, https://arxiv.org/abs/2210.01104. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat
public import PaperLib.Computability.QueryComplexity.StepCountedOracle
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Ghaffari's Local Computation Algorithm for MIS

Core definitions for the formalization of Mohsen Ghaffari,
*"Local Computation of Maximal Independent Set"* (`arXiv:2210.01104v1`).

This module defines:
1. `LocalConfig` and `RandTape`: the parameters `(Δ, K, T)` and finite-precision (`Θ(log Δ)`-bit)
   dyadic random tape `ρ : V → Fin T → Fin (2 ^ B)` used by the LOCAL algorithm of Section 2.1
   (`main.tex:238-308`). Because every marking probability `p_t(v)` is a dyadic rational `2^(-e)`
   with `1 ≤ e ≤ B`, the integer threshold test `ρ_t(v) < 2^(B - e)` realizes exact probability
   `p_t(v)` with zero discretization error.
2. `NodeState`, `initNodeState`, `step2ForTarget`, `localHist`, `localState`: the exact `T`-round
   synchronous LOCAL algorithm (Initialization + Steps 1–4 of `main.tex:270-308`), along with its
   output independent set `localIndepSet`, effective marking probabilities `effProb`, neighborhood
   probability sums `degSum`, and strict temporal causality lemmas.
3. `AdjListOracle` and `LCAQueryTree`: the operational Local Computation Algorithm (LCA) query
   and computation-step model (`main.tex:171,354,556,564`), with explicit graph-adjacency queries
   `(v, i) ↦ Option V`, random-tape queries `(v, t) ↦ Fin (2 ^ B)`, local computation charges
   `step`, evaluation `eval`, query counters `graphQueries`, `randQueries`, `totalQueries`, step
   counters `localSteps`, `totalSteps`, monadic composition `bind`, and an exact embedding
   `toOracleAlg` into `QueryComplexity.OracleAlg`.
-/

public section

namespace Papers.arxiv_2210_01104

open Finset

/-! ### 1. Algorithm Parameters and Finite-Precision Dyadic Random Tape -/

/-- Configuration parameters `(Δ, K, T)` for the `T`-round near-MIS LOCAL algorithm
(`main.tex:270-308`). -/
@[ext]
structure LocalConfig where
  /-- Upper bound `Δ` on the maximum degree of the graph. -/
  maxDeg : ℕ
  /-- Additive sleep threshold constant `K` (chosen as `⌈20 log₂(1 / δ)⌉` in the analysis). -/
  threshK : ℕ
  /-- Number of communication rounds `T`. -/
  rounds : ℕ
  deriving DecidableEq

namespace LocalConfig

/-- Initial marking probability exponent `⌈log₂ Δ⌉ + 1`, so `p₁(v) = 2 ^ (-initShift)`. -/
def initShift (cfg : LocalConfig) : ℕ :=
  Nat.clog 2 cfg.maxDeg + 1

/-- Bit precision `B = initShift + T` of the fixed dyadic random values `ρ_t(v) ∈ Fin (2 ^ B)`.
Every marking probability `p_t(v) = 2 ^ (-e)` reached during rounds `1 ≤ t ≤ T` satisfies
`1 ≤ e < B`, so `ρ_t(v) < 2 ^ (B - e)` holds with exact probability `2 ^ (-e)`. -/
def precBits (cfg : LocalConfig) : ℕ :=
  cfg.initShift + cfg.rounds

theorem one_le_initShift (cfg : LocalConfig) : 1 ≤ cfg.initShift :=
  Nat.le_add_left 1 (Nat.clog 2 cfg.maxDeg)

theorem initShift_le_precBits (cfg : LocalConfig) : cfg.initShift ≤ cfg.precBits :=
  Nat.le_add_right cfg.initShift cfg.rounds

theorem precBits_eq (cfg : LocalConfig) : cfg.precBits = cfg.initShift + cfg.rounds := by rfl

theorem initShift_eq (cfg : LocalConfig) : cfg.initShift = Nat.clog 2 cfg.maxDeg + 1 := by rfl

/-- The initial marking probability satisfies `Δ * 2 ^ (-initShift) ≤ 1 / 2` for every `Δ : ℕ`. -/
theorem maxDeg_mul_inv_two_pow_initShift_le (cfg : LocalConfig) :
    (cfg.maxDeg : ℝ) * ((2 : ℝ)⁻¹) ^ cfg.initShift ≤ 1 / 2 := by
  unfold initShift
  by_cases hΔ : cfg.maxDeg = 0
  · simp [hΔ]
  · have hclog : cfg.maxDeg ≤ 2 ^ Nat.clog 2 cfg.maxDeg := Nat.le_pow_clog (by decide) cfg.maxDeg
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ Nat.clog 2 cfg.maxDeg := by positivity
    rw [pow_succ, ← mul_assoc]
    have h1 : (cfg.maxDeg : ℝ) * ((2 : ℝ)⁻¹) ^ Nat.clog 2 cfg.maxDeg ≤ 1 := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_one hpow_pos]
      exact_mod_cast hclog
    linarith

end LocalConfig

/-- A fixed random tape assigning each vertex `v` and round `t : Fin cfg.rounds` (representing
1-indexed round `t.val + 1`) a `cfg.precBits`-bit integer in `Fin (2 ^ cfg.precBits)`. -/
abbrev RandTape (V : Type*) (cfg : LocalConfig) : Type _ :=
  V → Fin cfg.rounds → Fin (2 ^ cfg.precBits)

/-- Read the random integer `ρ_t(u)` for 1-indexed round `t` (`0` outside `1 ≤ t ≤ cfg.rounds`). -/
def randVal {V : Type*} {cfg : LocalConfig} (ρ : RandTape V cfg) (u : V) (t : ℕ) : ℕ :=
  if h : 1 ≤ t ∧ t ≤ cfg.rounds then (ρ u ⟨t - 1, by omega⟩).val else 0

theorem randVal_eq_of_mem {V : Type*} {cfg : LocalConfig} (ρ : RandTape V cfg) (u : V) {t : ℕ}
    (ht1 : 1 ≤ t) (htT : t ≤ cfg.rounds) :
    randVal ρ u t = (ρ u ⟨t - 1, by omega⟩).val := by
  simp [randVal, ht1, htT]

theorem randVal_eq_zero_of_not_mem {V : Type*} {cfg : LocalConfig} (ρ : RandTape V cfg) (u : V)
    {t : ℕ} (h : ¬ (1 ≤ t ∧ t ≤ cfg.rounds)) :
    randVal ρ u t = 0 := by
  simp [randVal, h]

theorem randVal_lt {V : Type*} {cfg : LocalConfig} (ρ : RandTape V cfg) (u : V) (t : ℕ) :
    randVal ρ u t < 2 ^ cfg.precBits := by
  unfold randVal
  split_ifs with h
  · exact (ρ u ⟨t - 1, by omega⟩).isLt
  · positivity

/-- Dyadic threshold test for `ρ_{t''}(u) ≤ p_r(u) * 2 ^ (t'' - r)`, where `p_r(u) = 2 ^ (-e)`
and `r ≤ t''`. -/
def belowDyadic (cfg : LocalConfig) (val e delta : ℕ) : Bool :=
  decide (val < 2 ^ (cfg.precBits - e + delta))

theorem belowDyadic_eq_true_iff (cfg : LocalConfig) (val e delta : ℕ) :
    belowDyadic cfg val e delta = true ↔ val < 2 ^ (cfg.precBits - e + delta) := by
  unfold belowDyadic
  exact @decide_eq_true_iff (val < 2 ^ (cfg.precBits - e + delta)) _

/-- Exact marking probability `2 ^ (-e)` represented by shift exponent `e`. -/
noncomputable def dyadicProb (e : ℕ) : ℝ :=
  ((2 : ℝ)⁻¹) ^ e

theorem dyadicProb_eq (e : ℕ) : dyadicProb e = ((2 : ℝ)⁻¹) ^ e := by
  rfl

theorem dyadicProb_pos (e : ℕ) : 0 < dyadicProb e := by
  unfold dyadicProb
  positivity

theorem dyadicProb_nonneg (e : ℕ) : 0 ≤ dyadicProb e :=
  (dyadicProb_pos e).le

theorem dyadicProb_le_half {e : ℕ} (he : 1 ≤ e) : dyadicProb e ≤ 1 / 2 := by
  unfold dyadicProb
  have h1 : ((2 : ℝ)⁻¹) ^ e ≤ ((2 : ℝ)⁻¹) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) he
  simpa using h1

theorem dyadicProb_succ (e : ℕ) : dyadicProb (e + 1) = dyadicProb e / 2 := by
  unfold dyadicProb
  rw [pow_succ, div_eq_mul_inv]

theorem dyadicProb_pred_max_one {e : ℕ} (he : 1 ≤ e) :
    dyadicProb (max (e - 1) 1) = min (2 * dyadicProb e) (1 / 2) := by
  unfold dyadicProb
  by_cases h1 : e = 1
  · subst h1
    norm_num
  · have h2 : 2 ≤ e := by omega
    have hmax : max (e - 1) 1 = e - 1 := Nat.max_eq_left (by omega)
    rw [hmax]
    have h2mul : 2 * ((2 : ℝ)⁻¹) ^ e = ((2 : ℝ)⁻¹) ^ (e - 1) := by
      have heq : e = (e - 1) + 1 := by omega
      conv_lhs => rw [heq, pow_succ]
      ring
    rw [h2mul, min_eq_left]
    have hle : ((2 : ℝ)⁻¹) ^ (e - 1) ≤ ((2 : ℝ)⁻¹) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    simpa using hle

/-! ### 2. The Synchronous LOCAL Algorithm (`main.tex:270-308`) -/

/-- Local state of a vertex `v` at the end of a round `t` (`t = 0` is initialization). -/
@[ext]
structure NodeState (V : Type*) where
  /-- Current set of relevant neighbors `N_{t''}(v)` for each round `t''`. -/
  relNbrs : ℕ → Finset V
  /-- Whether `N_{t''}(v)` itself has already crossed a sleep threshold and stopped refining. -/
  stopped : ℕ → Bool
  /-- Whether `v` has been declared sleeping for round `s`. -/
  sleeping : ℕ → Bool
  /-- Whether `v` is dead (joined `I` or observed a neighbor join `I`). -/
  dead : Bool
  /-- Whether `v` joined the independent set `I` in round `r` (`1 ≤ r ≤ t`). -/
  joinedAt : ℕ → Bool
  /-- Marking probability exponent `pShift` for the *next* round `t + 1`
  (so `p_{t+1}(v) = 2 ^ (-pShift)`). -/
  pShift : ℕ

/-- Initial relevant neighbor set `N_{t''}^{(0)}(v)` built in Initialization (`main.tex:271`):
all neighbors `u ∈ Γ(v)` with `ρ_{t''}(u) ≤ p₁(u) * 2 ^ (t'' - 1)`. -/
def initRelNbrs {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cfg : LocalConfig) (ρ : RandTape V cfg) (v : V) (t'' : ℕ) : Finset V :=
  if 1 ≤ t'' ∧ t'' ≤ cfg.rounds then
    (G.neighborFinset v).filter fun u =>
      belowDyadic cfg (randVal ρ u t'') cfg.initShift (t'' - 1) = true
  else ∅

/-- Whether `N_t^{(0)}(v)` exceeds its initialization threshold `2 ^ (5 * (t - 1)) + K`
(`main.tex:273`). -/
def initStopped {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cfg : LocalConfig) (ρ : RandTape V cfg) (v : V) (t : ℕ) : Bool :=
  if 1 ≤ t ∧ t ≤ cfg.rounds then
    decide (2 ^ (5 * (t - 1)) + cfg.threshK < (initRelNbrs G cfg ρ v t).card)
  else false

/-- Initial sleeping predicate from Initialization (`main.tex:273`): whenever
`|N_t^{(0)}(v)| > 2 ^ (5 * (t - 1)) + K` with `z` the greatest integer satisfying
`|N_t^{(0)}(v)| > 2 ^ (5 * (t + z - 1)) + K`, vertex `v` is declared sleeping on
`[t, max (2 * t - 1) (t + z)]`. (Covering `[t, 2 * t - 1]` ensures every later awake round `s`
has either `t ≤ s / 2` or a non-stopped Step 2 refinement, making Claim 2.2 hold unconditionally.)
-/
def initSleeping {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cfg : LocalConfig) (ρ : RandTape V cfg) (v : V) (s : ℕ) : Bool :=
  if 1 ≤ s ∧ s ≤ cfg.rounds then
    decide ((Finset.Icc 1 s).filter (fun t =>
      2 ^ (5 * (s - 1)) + cfg.threshK < (initRelNbrs G cfg ρ v t).card ∨
        (s < 2 * t ∧ 2 ^ (5 * (t - 1)) + cfg.threshK < (initRelNbrs G cfg ρ v t).card))).Nonempty
  else false

/-- Initial state of vertex `v` after Initialization (`t = 0`). -/
def initNodeState {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cfg : LocalConfig) (ρ : RandTape V cfg) (v : V) : NodeState V where
  relNbrs := initRelNbrs G cfg ρ v
  stopped := initStopped G cfg ρ v
  sleeping := initSleeping G cfg ρ v
  dead := false
  joinedAt := fun _ => false
  pShift := cfg.initShift

/-- The list of past rounds `r` scanned in Step 2 of round `t` for future round `t''`
(`main.tex:296`): all `r ∈ [1, t - 1]` satisfying `t - 2(t'' - t) ≤ r ≤ t - (t'' - t) - 1`,
written without truncated subtraction as `t ≤ r + 2 * (t'' - t)` and `r + 1 + (t'' - t) ≤ t`. -/
def step2Range (t t'' : ℕ) : List ℕ :=
  (List.range t).filter fun r =>
    1 ≤ r ∧ t ≤ r + 2 * (t'' - t) ∧ r + 1 + (t'' - t) ≤ t

theorem mem_step2Range {t t'' r : ℕ} :
    r ∈ step2Range t t'' ↔ 1 ≤ r ∧ r < t ∧ t ≤ r + 2 * (t'' - t) ∧ r + 1 + (t'' - t) ≤ t := by
  simp only [step2Range, List.mem_filter, List.mem_range, decide_eq_true_eq]
  tauto

theorem step2Range_pairwise_lt (t t'' : ℕ) : (step2Range t t'').Pairwise (· < ·) := by
  unfold step2Range
  exact (List.pairwise_lt_range (n := t)).filter _

/-- Inner loop of Step 2 (`main.tex:296-301`) for a single future round `t''`: refine `curSet`
sequentially across rounds `r ∈ rs` using `deadAt r u` and `pShiftAt r u`, returning the updated
relevant neighbor set, updated `stopped` flag for `t''`, and `some r` if `N_{t''}(v)` crossed the
sleep threshold `2 ^ (5 * (t'' - r)) + K` at round `r` (declaring sleep on
`[t'', t'' + (t'' - r)]`). -/
def refineStep2ForRound {V : Type*} (cfg : LocalConfig) (ρ : RandTape V cfg)
    (deadAt : ℕ → V → Bool) (pShiftAt : ℕ → V → ℕ) (t'' : ℕ) :
    List ℕ → Finset V × Bool → Finset V × Bool × Option ℕ
  | [], (curSet, curStopped) => (curSet, curStopped, none)
  | r :: rs, (curSet, curStopped) =>
    if curStopped then
      (curSet, true, none)
    else
      let nextSet := curSet.filter fun u =>
        !deadAt r u && belowDyadic cfg (randVal ρ u t'') (pShiftAt r u) (t'' - r)
      if 2 ^ (5 * (t'' - r)) + cfg.threshK < nextSet.card then
        (nextSet, true, some r)
      else
        refineStep2ForRound cfg ρ deadAt pShiftAt t'' rs (nextSet, false)

/-- Single-target Step 2 refinement for future round `t''` during round `t` (`main.tex:293-302`). -/
def step2ForTarget {V : Type*} (cfg : LocalConfig) (ρ : RandTape V cfg)
    (deadAt : ℕ → V → Bool) (pShiftAt : ℕ → V → ℕ) (t t'' : ℕ)
    (curSet : Finset V) (curStopped : Bool) : Finset V × Bool × Option ℕ :=
  if t ≤ t'' ∧ t'' ≤ cfg.rounds then
    refineStep2ForRound cfg ρ deadAt pShiftAt t'' (step2Range t t'') (curSet, curStopped)
  else
    (curSet, curStopped, none)

/-- Whether Step 2 in round `t` newly declares `v` sleeping for round `s`. -/
def step2NewSleep {V : Type*} (cfg : LocalConfig) (ρ : RandTape V cfg)
    (deadAt : ℕ → V → Bool) (pShiftAt : ℕ → V → ℕ) (t : ℕ)
    (relNbrs : ℕ → Finset V) (stopped : ℕ → Bool) (s : ℕ) : Bool :=
  decide ((Finset.Icc t (min s cfg.rounds)).filter fun t'' =>
    (match (step2ForTarget cfg ρ deadAt pShiftAt t t'' (relNbrs t'') (stopped t'')).2.2 with
      | some r => decide (t'' ≤ s ∧ s ≤ t'' + (t'' - r))
      | none => false) = true).Nonempty

/-- Step 1 death check in round `t` (`main.tex:291`): if `v` was already dead, it stays dead;
otherwise, if `v` is not sleeping in round `t`, `v` becomes dead if any `w ∈ N_r(v)` joined `I`
in some earlier round `r ∈ [1, t - 1]`. -/
def deadAfterStep1 {V : Type*} (prev : ℕ → V → NodeState V) (t : ℕ) (v : V) : Bool :=
  let st := prev (t - 1) v
  st.dead ||
    (!st.sleeping t &&
      decide ((Finset.Icc 1 (t - 1)).filter fun r =>
        ((st.relNbrs r).filter fun w => (prev r w).joinedAt r = true).Nonempty).Nonempty)

/-- Whether vertex `v` is active (not dead after Step 1) in round `t`. -/
def activeInRound {V : Type*} (prev : ℕ → V → NodeState V) (t : ℕ) (v : V) : Bool :=
  !deadAfterStep1 prev t v

/-- Whether vertex `v` is marked in round `t` (`main.tex:304,306`): alive at the start of round
`t` (not dead at the end of round `t - 1`) and `ρ_t(v) ≤ p_t(v)`. Using the start-of-round `dead`
flag keeps round-`t` marking mutually independent across vertices given rounds `< t` and lets
Step 4 of `lem:LCA` evaluate marks using only `Q(t - 1)` (`main.tex:399`); checking Step 1 death
before marking breaks Claim 2.7 (`claim_2_7_counterexample_literal_markedInRound`). -/
def markedInRound {V : Type*} (cfg : LocalConfig) (ρ : RandTape V cfg)
    (prev : ℕ → V → NodeState V) (t : ℕ) (v : V) : Bool :=
  !(prev (t - 1) v).dead &&
    belowDyadic cfg (randVal ρ v t) (prev (t - 1) v).pShift 0

/-- Complete history of node states `localHist G cfg ρ t : ℕ → V → NodeState V`
for rounds `0, 1, ..., t` (`0` = initialization, `1, ..., T` = main rounds). -/
def localHist {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cfg : LocalConfig) (ρ : RandTape V cfg) : (t : ℕ) → (ℕ → V → NodeState V)
  | 0 => fun _ v => initNodeState G cfg ρ v
  | t + 1 =>
    let prev := localHist G cfg ρ t
    let rCur := t + 1
    fun s v =>
      if s ≤ t then prev s v
      else
        let stPrev := prev t v
        -- Step 1: wake-up check for neighbors that joined I in rounds 1..t
        let d1 := deadAfterStep1 prev rCur v
        -- Step 2: refine N_{t''}(v) independently for each future round t'' ∈ [rCur, T]
        let deadAt := fun r u => (prev r u).dead
        let pShiftAt := fun r u => (prev (r - 1) u).pShift
        -- Step 3 & Step 4: marking, joining I, and updating p_{t+2}(v)
        let slp := stPrev.sleeping rCur
        let mkSelf := !stPrev.dead && belowDyadic cfg (randVal ρ v rCur) stPrev.pShift 0
        let anyNbrMk : Bool :=
          decide (∃ w ∈ stPrev.relNbrs rCur, markedInRound cfg ρ prev rCur w = true)
        let joinedNow : Bool := !d1 && !slp && mkSelf && !anyNbrMk
        let nextPShift : ℕ :=
          if slp then stPrev.pShift + 1
          else if anyNbrMk then stPrev.pShift + 1
          else max (stPrev.pShift - 1) 1
        { relNbrs := fun t'' =>
            (step2ForTarget cfg ρ deadAt pShiftAt rCur t''
              (stPrev.relNbrs t'') (stPrev.stopped t'')).1
          stopped := fun t'' =>
            (step2ForTarget cfg ρ deadAt pShiftAt rCur t''
              (stPrev.relNbrs t'') (stPrev.stopped t'')).2.1
          sleeping := fun s' =>
            stPrev.sleeping s' ||
              step2NewSleep cfg ρ deadAt pShiftAt rCur stPrev.relNbrs stPrev.stopped s'
          dead := d1 || joinedNow
          joinedAt := fun r => if r = rCur then joinedNow else stPrev.joinedAt r
          pShift := nextPShift }

/-- State of vertex `v` at the end of round `t` (`0` = initialization). -/
def localState {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) : NodeState V :=
  localHist G cfg ρ t t v

theorem localHist_eq_of_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) {s t : ℕ} (hst : s ≤ t)
    (v : V) :
    localHist G cfg ρ t s v = localState G cfg ρ s v := by
  induction t with
  | zero =>
    obtain rfl : s = 0 := Nat.le_zero.mp hst
    rfl
  | succ t ih =>
    by_cases hs : s ≤ t
    · simp only [localHist, hs, ↓reduceIte]
      exact ih hs
    · obtain rfl : s = t + 1 := by omega
      rfl

/-- Whether vertex `v` is dead after Step 1 of round `t` (`1 ≤ t ≤ T`). -/
def isDeadAfterStep1 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) : Bool :=
  deadAfterStep1 (localState G cfg ρ) t v

/-- Whether vertex `v` is active (alive after Step 1) in round `t` (`1 ≤ t ≤ T`). -/
def isActive {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) : Bool :=
  !isDeadAfterStep1 G cfg ρ t v

/-- Whether vertex `v` is marked in round `t` (`1 ≤ t ≤ T`). -/
def isMarked {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) : Bool :=
  !(localState G cfg ρ (t - 1) v).dead &&
    belowDyadic cfg (randVal ρ v t) (localState G cfg ρ (t - 1) v).pShift 0

/-- Whether vertex `v` is sleeping during round `t` (`1 ≤ t ≤ T`). -/
def isSleeping {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) : Bool :=
  (localState G cfg ρ (t - 1) v).sleeping t

/-- Whether vertex `v` joins the independent set `I` in round `t` (`1 ≤ t ≤ T`). -/
def joinedInRound {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) : Bool :=
  (localState G cfg ρ t v).joinedAt t

/-- The independent set `I` computed by the `T`-round LOCAL algorithm (`main.tex:246,306`). -/
def localIndepSet {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cfg : LocalConfig) (ρ : RandTape V cfg) : Finset V :=
  Finset.univ.filter fun v =>
    ((Finset.Icc 1 cfg.rounds).filter fun t => joinedInRound G cfg ρ t v = true).Nonempty

/-- The open neighborhood `Γ(I)` of a vertex set `I` (`main.tex:232`). -/
def graphNbrhd {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : Finset V) : Finset V :=
  Finset.univ.filter fun v => ∃ u ∈ I, G.Adj v u

/-- The uncovered vertices `V \ (I ∪ Γ(I))` remaining after the `T`-round LOCAL algorithm. -/
def uncoveredSet {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cfg : LocalConfig) (ρ : RandTape V cfg) : Finset V :=
  let I := localIndepSet G cfg ρ
  Finset.univ.filter fun v => v ∉ I ∧ v ∉ graphNbrhd G I

/-- Effective marking probability `p_t(v)` in round `t` (`0` if `v` is already dead at the end of
round `t - 1`). -/
noncomputable def effProb {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) : ℝ :=
  if !(localState G cfg ρ (t - 1) v).dead then
    dyadicProb (localState G cfg ρ (t - 1) v).pShift
  else 0

/-- Effective neighborhood probability sum `d_t(v) = ∑_{u ∈ Γ(v)} p_t(u)` (`main.tex:416`). -/
noncomputable def degSum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) : ℝ :=
  ∑ u ∈ G.neighborFinset v, effProb G cfg ρ t u

/-! ### 3. Unfolding Equations for `localState` -/

theorem localState_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (v : V) :
    localState G cfg ρ 0 v = initNodeState G cfg ρ v := by rfl

theorem mem_initRelNbrs {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (v u : V) (t'' : ℕ) :
    u ∈ initRelNbrs G cfg ρ v t'' ↔
      1 ≤ t'' ∧ t'' ≤ cfg.rounds ∧ G.Adj v u ∧
        randVal ρ u t'' < 2 ^ (cfg.precBits - cfg.initShift + (t'' - 1)) := by
  unfold initRelNbrs
  split_ifs with h
  · simp [SimpleGraph.mem_neighborFinset, belowDyadic_eq_true_iff, h]
  · simp only [Finset.notMem_empty, false_iff]
    rintro ⟨h1, h2, _⟩
    exact h ⟨h1, h2⟩

theorem initStopped_eq_true_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (v : V) (t : ℕ) :
    initStopped G cfg ρ v t = true ↔
      1 ≤ t ∧ t ≤ cfg.rounds ∧
        2 ^ (5 * (t - 1)) + cfg.threshK < (initRelNbrs G cfg ρ v t).card := by
  unfold initStopped
  split_ifs with h
  · simp [h]
  · constructor
    · intro h'; cases h'
    · rintro ⟨h1, h2, _⟩; exact (h ⟨h1, h2⟩).elim

theorem initSleeping_eq_true_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (v : V) (s : ℕ) :
    initSleeping G cfg ρ v s = true ↔
      1 ≤ s ∧ s ≤ cfg.rounds ∧
        ∃ t ∈ Finset.Icc 1 s,
          2 ^ (5 * (s - 1)) + cfg.threshK < (initRelNbrs G cfg ρ v t).card ∨
            (s < 2 * t ∧ 2 ^ (5 * (t - 1)) + cfg.threshK < (initRelNbrs G cfg ρ v t).card) := by
  unfold initSleeping
  split_ifs with h
  · simp [Finset.filter_nonempty_iff, h]
  · constructor
    · intro h'
      cases h'
    · rintro ⟨h1, h2, _⟩
      exact (h ⟨h1, h2⟩).elim

theorem localState_zero_relNbrs {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (v : V) :
    (localState G cfg ρ 0 v).relNbrs = initRelNbrs G cfg ρ v := by rfl

theorem localState_zero_stopped {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (v : V) :
    (localState G cfg ρ 0 v).stopped = initStopped G cfg ρ v := by rfl

theorem localState_zero_sleeping {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (v : V) :
    (localState G cfg ρ 0 v).sleeping = initSleeping G cfg ρ v := by rfl

theorem localState_zero_dead {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (v : V) :
    (localState G cfg ρ 0 v).dead = false := by rfl

theorem localState_zero_joinedAt {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (v : V) (r : ℕ) :
    (localState G cfg ρ 0 v).joinedAt r = false := by rfl

theorem localState_zero_pShift {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (v : V) :
    (localState G cfg ρ 0 v).pShift = cfg.initShift := by rfl

theorem refineStep2ForRound_nil {V : Type*} (cfg : LocalConfig) (ρ : RandTape V cfg)
    (deadAt : ℕ → V → Bool) (pShiftAt : ℕ → V → ℕ) (t'' : ℕ) (curSet : Finset V)
    (curStopped : Bool) :
    refineStep2ForRound cfg ρ deadAt pShiftAt t'' [] (curSet, curStopped) =
      (curSet, curStopped, none) := by rfl

theorem refineStep2ForRound_cons {V : Type*} (cfg : LocalConfig) (ρ : RandTape V cfg)
    (deadAt : ℕ → V → Bool) (pShiftAt : ℕ → V → ℕ) (t'' r : ℕ) (rs : List ℕ)
    (curSet : Finset V) (curStopped : Bool) :
    refineStep2ForRound cfg ρ deadAt pShiftAt t'' (r :: rs) (curSet, curStopped) =
      if curStopped then (curSet, true, none)
      else
        let nextSet := curSet.filter fun u =>
          !deadAt r u && belowDyadic cfg (randVal ρ u t'') (pShiftAt r u) (t'' - r)
        if 2 ^ (5 * (t'' - r)) + cfg.threshK < nextSet.card then
          (nextSet, true, some r)
        else
          refineStep2ForRound cfg ρ deadAt pShiftAt t'' rs (nextSet, false) := by
  rfl

theorem step2ForTarget_eq {V : Type*} (cfg : LocalConfig) (ρ : RandTape V cfg)
    (deadAt : ℕ → V → Bool) (pShiftAt : ℕ → V → ℕ) (t t'' : ℕ)
    (curSet : Finset V) (curStopped : Bool) :
    step2ForTarget cfg ρ deadAt pShiftAt t t'' curSet curStopped =
      if t ≤ t'' ∧ t'' ≤ cfg.rounds then
        refineStep2ForRound cfg ρ deadAt pShiftAt t'' (step2Range t t'') (curSet, curStopped)
      else (curSet, curStopped, none) := by rfl

theorem step2NewSleep_eq_true_iff {V : Type*} (cfg : LocalConfig) (ρ : RandTape V cfg)
    (deadAt : ℕ → V → Bool) (pShiftAt : ℕ → V → ℕ) (t : ℕ)
    (relNbrs : ℕ → Finset V) (stopped : ℕ → Bool) (s : ℕ) :
    step2NewSleep cfg ρ deadAt pShiftAt t relNbrs stopped s = true ↔
      ∃ t'' ∈ Finset.Icc t (min s cfg.rounds),
        ∃ r, (step2ForTarget cfg ρ deadAt pShiftAt t t'' (relNbrs t'') (stopped t'')).2.2 =
            some r ∧ t'' ≤ s ∧ s ≤ t'' + (t'' - r) := by
  unfold step2NewSleep
  simp only [decide_eq_true_eq, Finset.filter_nonempty_iff]
  constructor
  · rintro ⟨t'', ht'', hmatch⟩
    cases h : (step2ForTarget cfg ρ deadAt pShiftAt t t'' (relNbrs t'') (stopped t'')).2.2 with
    | none => simp [h] at hmatch
    | some r =>
      simp only [h, decide_eq_true_eq] at hmatch
      exact ⟨t'', ht'', r, h, hmatch⟩
  · rintro ⟨t'', ht'', r, hr, h1, h2⟩
    exact ⟨t'', ht'', by simp [hr, h1, h2]⟩

theorem isDeadAfterStep1_eq_true_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) :
    isDeadAfterStep1 G cfg ρ t v = true ↔
      (localState G cfg ρ (t - 1) v).dead = true ∨
        ((localState G cfg ρ (t - 1) v).sleeping t = false ∧
          ∃ r ∈ Finset.Icc 1 (t - 1),
            ∃ w ∈ (localState G cfg ρ (t - 1) v).relNbrs r,
              joinedInRound G cfg ρ r w = true) := by
  change deadAfterStep1 (localState G cfg ρ) t v = true ↔ _
  unfold deadAfterStep1 joinedInRound
  simp [Finset.filter_nonempty_iff]

theorem isActive_eq_true_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) :
    isActive G cfg ρ t v = true ↔ isDeadAfterStep1 G cfg ρ t v = false := by
  change (!isDeadAfterStep1 G cfg ρ t v) = true ↔ _
  simp

theorem isMarked_eq_true_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) :
    isMarked G cfg ρ t v = true ↔
      (localState G cfg ρ (t - 1) v).dead = false ∧
        randVal ρ v t < 2 ^ (cfg.precBits - (localState G cfg ρ (t - 1) v).pShift) := by
  change (!(localState G cfg ρ (t - 1) v).dead &&
    belowDyadic cfg (randVal ρ v t) (localState G cfg ρ (t - 1) v).pShift 0) = true ↔ _
  simp [belowDyadic_eq_true_iff]

theorem isSleeping_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) :
    isSleeping G cfg ρ t v = (localState G cfg ρ (t - 1) v).sleeping t := by rfl

theorem joinedInRound_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) :
    joinedInRound G cfg ρ t v = (localState G cfg ρ t v).joinedAt t := by rfl

theorem mem_localIndepSet {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (v : V) :
    v ∈ localIndepSet G cfg ρ ↔
      ∃ t ∈ Finset.Icc 1 cfg.rounds, joinedInRound G cfg ρ t v = true := by
  unfold localIndepSet
  simp [Finset.filter_nonempty_iff (s := Finset.Icc 1 cfg.rounds)]

theorem mem_graphNbrhd {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (I : Finset V) (v : V) :
    v ∈ graphNbrhd G I ↔ ∃ u ∈ I, G.Adj v u := by
  simp [graphNbrhd]

theorem mem_uncoveredSet {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (v : V) :
    v ∈ uncoveredSet G cfg ρ ↔
      v ∉ localIndepSet G cfg ρ ∧ v ∉ graphNbrhd G (localIndepSet G cfg ρ) := by
  change v ∈ Finset.univ.filter (fun u =>
    u ∉ localIndepSet G cfg ρ ∧ u ∉ graphNbrhd G (localIndepSet G cfg ρ)) ↔ _
  simp

theorem effProb_eq_ite {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) :
    effProb G cfg ρ t v =
      if !(localState G cfg ρ (t - 1) v).dead then
        dyadicProb (localState G cfg ρ (t - 1) v).pShift
      else 0 := by rfl

theorem degSum_eq_sum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) :
    degSum G cfg ρ t v = ∑ u ∈ G.neighborFinset v, effProb G cfg ρ t u := by rfl

theorem deadAfterStep1_localHist_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) :
    deadAfterStep1 (localHist G cfg ρ t) (t + 1) v = isDeadAfterStep1 G cfg ρ (t + 1) v := by
  unfold isDeadAfterStep1 deadAfterStep1
  simp only [Nat.add_sub_cancel, localHist_eq_of_le G cfg ρ le_rfl]
  congr 2
  refine decide_eq_decide.mpr ?_
  simp only [Finset.filter_nonempty_iff]
  constructor
  · rintro ⟨r, hr, w, hw, hj⟩
    exact ⟨r, hr, w, hw, by rwa [localHist_eq_of_le G cfg ρ (Finset.mem_Icc.mp hr).2] at hj⟩
  · rintro ⟨r, hr, w, hw, hj⟩
    exact ⟨r, hr, w, hw, by rwa [localHist_eq_of_le G cfg ρ (Finset.mem_Icc.mp hr).2]⟩

theorem markedInRound_localHist_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) :
    markedInRound cfg ρ (localHist G cfg ρ t) (t + 1) v = isMarked G cfg ρ (t + 1) v := by
  unfold markedInRound isMarked
  rw [Nat.add_sub_cancel, localHist_eq_of_le G cfg ρ le_rfl]

theorem refineStep2ForRound_congr {V : Type*} (cfg : LocalConfig) (ρ : RandTape V cfg)
    {d1 d2 : ℕ → V → Bool} {p1 p2 : ℕ → V → ℕ} {t'' : ℕ} {rs : List ℕ}
    (hd : ∀ r ∈ rs, ∀ u, d1 r u = d2 r u) (hp : ∀ r ∈ rs, ∀ u, p1 r u = p2 r u)
    (st : Finset V × Bool) :
    refineStep2ForRound cfg ρ d1 p1 t'' rs st = refineStep2ForRound cfg ρ d2 p2 t'' rs st := by
  induction rs generalizing st with
  | nil => rfl
  | cons r rs ih =>
    rcases st with ⟨curSet, curStopped⟩
    simp only [refineStep2ForRound]
    have hfilt : curSet.filter (fun u =>
        (!d1 r u && belowDyadic cfg (randVal ρ u t'') (p1 r u) (t'' - r)) = true) =
      curSet.filter (fun u =>
        (!d2 r u && belowDyadic cfg (randVal ρ u t'') (p2 r u) (t'' - r)) = true) := by
      refine Finset.filter_congr fun u _ => ?_
      rw [hd r List.mem_cons_self u, hp r List.mem_cons_self u]
    by_cases hst : curStopped = true
    · simp [hst]
    · simp only [hst, Bool.false_eq_true, ↓reduceIte]
      rw [hfilt]
      split_ifs with hcard
      · rfl
      · exact ih (fun r' hr' => hd r' (List.mem_cons_of_mem _ hr'))
          (fun r' hr' => hp r' (List.mem_cons_of_mem _ hr')) _

theorem step2ForTarget_localHist_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (t t'' : ℕ)
    (curSet : Finset V) (curStopped : Bool) :
    step2ForTarget cfg ρ (fun r u => (localHist G cfg ρ t r u).dead)
      (fun r u => (localHist G cfg ρ t (r - 1) u).pShift) (t + 1) t'' curSet curStopped =
    step2ForTarget cfg ρ (fun r u => (localState G cfg ρ r u).dead)
      (fun r u => (localState G cfg ρ (r - 1) u).pShift) (t + 1) t'' curSet curStopped := by
  unfold step2ForTarget
  split_ifs with h
  · refine refineStep2ForRound_congr cfg ρ ?_ ?_ _
    · intro r hr u
      have hlt : r ≤ t := by have := (mem_step2Range.mp hr).2.1; omega
      rw [localHist_eq_of_le G cfg ρ hlt]
    · intro r hr u
      have hlt : r - 1 ≤ t := by have := (mem_step2Range.mp hr).2.1; omega
      rw [localHist_eq_of_le G cfg ρ hlt]
  · rfl

theorem step2NewSleep_localHist_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ)
    (relNbrs : ℕ → Finset V) (stopped : ℕ → Bool) (s : ℕ) :
    step2NewSleep cfg ρ (fun r u => (localHist G cfg ρ t r u).dead)
      (fun r u => (localHist G cfg ρ t (r - 1) u).pShift) (t + 1) relNbrs stopped s =
    step2NewSleep cfg ρ (fun r u => (localState G cfg ρ r u).dead)
      (fun r u => (localState G cfg ρ (r - 1) u).pShift) (t + 1) relNbrs stopped s := by
  unfold step2NewSleep
  simp only [step2ForTarget_localHist_eq G cfg ρ t]

/-- Step equation expressing `localState G cfg ρ (t + 1) v` cleanly in terms of `localState` at
earlier rounds `≤ t`. -/
theorem localState_succ {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) :
    localState G cfg ρ (t + 1) v =
      let stPrev := localState G cfg ρ t v
      let rCur := t + 1
      let d1 := isDeadAfterStep1 G cfg ρ rCur v
      let deadAt := fun r u => (localState G cfg ρ r u).dead
      let pShiftAt := fun r u => (localState G cfg ρ (r - 1) u).pShift
      let slp := stPrev.sleeping rCur
      let mkSelf := isMarked G cfg ρ rCur v
      let anyNbrMk : Bool :=
        decide (∃ w ∈ stPrev.relNbrs rCur, isMarked G cfg ρ rCur w = true)
      let joinedNow : Bool := !d1 && !slp && mkSelf && !anyNbrMk
      let nextPShift : ℕ :=
        if slp then stPrev.pShift + 1
        else if anyNbrMk then stPrev.pShift + 1
        else max (stPrev.pShift - 1) 1
      { relNbrs := fun t'' =>
          (step2ForTarget cfg ρ deadAt pShiftAt rCur t''
            (stPrev.relNbrs t'') (stPrev.stopped t'')).1
        stopped := fun t'' =>
          (step2ForTarget cfg ρ deadAt pShiftAt rCur t''
            (stPrev.relNbrs t'') (stPrev.stopped t'')).2.1
        sleeping := fun s' =>
          stPrev.sleeping s' ||
            step2NewSleep cfg ρ deadAt pShiftAt rCur stPrev.relNbrs stPrev.stopped s'
        dead := d1 || joinedNow
        joinedAt := fun r => if r = rCur then joinedNow else stPrev.joinedAt r
        pShift := nextPShift } := by
  have h1 : localState G cfg ρ (t + 1) v = localHist G cfg ρ (t + 1) (t + 1) v := rfl
  rw [h1]
  simp only [localHist, show ¬ (t + 1 ≤ t) by omega, ↓reduceIte,
    localHist_eq_of_le G cfg ρ le_rfl, deadAfterStep1_localHist_eq,
    step2ForTarget_localHist_eq, step2NewSleep_localHist_eq, markedInRound_localHist_eq]
  rfl

/-! ### 4. Basic Properties of `pShift`, `dead`, and `joinedInRound` -/

/-- `pShift` always satisfies `1 ≤ pShift ≤ initShift + t` at the end of round `t`. -/
theorem pShift_bounds {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) :
    1 ≤ (localState G cfg ρ t v).pShift ∧
      (localState G cfg ρ t v).pShift ≤ cfg.initShift + t := by
  induction t generalizing v with
  | zero =>
    simp [localState_zero, initNodeState, cfg.one_le_initShift]
  | succ t ih =>
    rw [localState_succ]
    dsimp only
    obtain ⟨h1, h2⟩ := ih v
    split_ifs <;> omega

/-- Smoothness of `pShift` across consecutive rounds: `pShift` changes by at most `1` per round. -/
theorem pShift_succ_le_add_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) :
    (localState G cfg ρ (t + 1) v).pShift ≤ (localState G cfg ρ t v).pShift + 1 := by
  rw [localState_succ G cfg ρ t v]
  dsimp only
  split_ifs <;> omega

theorem pShift_le_succ_add_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) :
    (localState G cfg ρ t v).pShift ≤ (localState G cfg ρ (t + 1) v).pShift + 1 := by
  rw [localState_succ G cfg ρ t v]
  dsimp only
  split_ifs <;> omega

/-- Multi-round smoothness: for `r ≤ s`, `pShift r v ≤ pShift s v + (s - r)` (meaning
`p_{s+1}(v) ≤ p_{r+1}(v) * 2 ^ (s - r)`). -/
theorem pShift_le_add_sub {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) {r s : ℕ} (hrs : r ≤ s)
    (v : V) :
    (localState G cfg ρ r v).pShift ≤ (localState G cfg ρ s v).pShift + (s - r) := by
  induction s with
  | zero =>
    obtain rfl : r = 0 := Nat.le_zero.mp hrs
    simp
  | succ s ih =>
    rcases eq_or_lt_of_le hrs with rfl | hlt
    · simp
    · have h1 := ih (by omega)
      have h2 := pShift_le_succ_add_one G cfg ρ s v
      omega

/-- Multi-round lower smoothness: for `r ≤ s`, `pShift s v ≤ pShift r v + (s - r)`. -/
theorem pShift_le_earlier_add_sub {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) {r s : ℕ} (hrs : r ≤ s)
    (v : V) :
    (localState G cfg ρ s v).pShift ≤ (localState G cfg ρ r v).pShift + (s - r) := by
  induction s with
  | zero =>
    obtain rfl : r = 0 := Nat.le_zero.mp hrs
    simp
  | succ s ih =>
    rcases eq_or_lt_of_le hrs with rfl | hlt
    · simp
    · have h1 := ih (by omega)
      have h2 := pShift_succ_le_add_one G cfg ρ s v
      omega

/-- Monotonicity of `dead`: once a vertex is dead at round `r`, it remains dead for all `s ≥ r`. -/
theorem dead_mono {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cfg : LocalConfig) (ρ : RandTape V cfg) {r s : ℕ} (hrs : r ≤ s) {v : V}
    (hdead : (localState G cfg ρ r v).dead = true) :
    (localState G cfg ρ s v).dead = true := by
  induction s with
  | zero =>
    obtain rfl : r = 0 := Nat.le_zero.mp hrs
    exact hdead
  | succ s ih =>
    rcases eq_or_lt_of_le hrs with rfl | hlt
    · exact hdead
    · have hd := ih (by omega)
      rw [localState_succ]
      simp [isDeadAfterStep1, deadAfterStep1, hd]

theorem joinedAt_eq_of_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) {r s : ℕ} (hrs : r ≤ s)
    (v : V) :
    (localState G cfg ρ s v).joinedAt r = (localState G cfg ρ r v).joinedAt r := by
  induction s with
  | zero =>
    obtain rfl : r = 0 := Nat.le_zero.mp hrs
    rfl
  | succ s ih =>
    rcases eq_or_lt_of_le hrs with rfl | hlt
    · rfl
    · rw [localState_succ]
      dsimp only
      have hne : r ≠ s + 1 := by omega
      simp [hne, ih (by omega)]

theorem effProb_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) :
    0 ≤ effProb G cfg ρ t v := by
  rw [effProb_eq_ite G cfg ρ t v]
  split_ifs
  · exact dyadicProb_nonneg _
  · exact le_rfl

theorem effProb_le_half {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) :
    effProb G cfg ρ t v ≤ 1 / 2 := by
  unfold effProb
  split_ifs
  · exact dyadicProb_le_half (pShift_bounds G cfg ρ (t - 1) v).1
  · norm_num

theorem degSum_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) :
    0 ≤ degSum G cfg ρ t v :=
  Finset.sum_nonneg fun u _ => effProb_nonneg G cfg ρ t u

/-- Smoothness of `effProb`: `p_{t+1}(u) ≤ 2 * p_t(u)` for every vertex `u` and `t ≥ 1`. -/
theorem effProb_succ_le_two_mul {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) {t : ℕ} (ht : 1 ≤ t) (u : V) :
    effProb G cfg ρ (t + 1) u ≤ 2 * effProb G cfg ρ t u := by
  unfold effProb
  by_cases ha2 : (localState G cfg ρ t u).dead = false
  · have ha1 : (localState G cfg ρ (t - 1) u).dead = false := by
      cases h : (localState G cfg ρ (t - 1) u).dead
      · rfl
      · exact absurd (dead_mono G cfg ρ (by omega : t - 1 ≤ t) h) (by simp [ha2])
    simp only [Nat.add_sub_cancel, ha2, ha1, Bool.not_false, ↓reduceIte]
    have hps : (localState G cfg ρ (t - 1) u).pShift ≤ (localState G cfg ρ t u).pShift + 1 := by
      have heq : t = (t - 1) + 1 := by omega
      conv_rhs => rw [heq]
      exact pShift_le_succ_add_one G cfg ρ (t - 1) u
    unfold dyadicProb
    calc ((2 : ℝ)⁻¹) ^ (localState G cfg ρ t u).pShift
        = 2 * ((2 : ℝ)⁻¹) ^ ((localState G cfg ρ t u).pShift + 1) := by
            rw [pow_succ]; ring
      _ ≤ 2 * ((2 : ℝ)⁻¹) ^ (localState G cfg ρ (t - 1) u).pShift :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) hps) (by norm_num)
  · have hd2 : (localState G cfg ρ t u).dead = true := by
      cases h : (localState G cfg ρ t u).dead <;> simp_all
    simp only [Nat.add_sub_cancel, hd2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> linarith [dyadicProb_nonneg (localState G cfg ρ (t - 1) u).pShift]

/-- Smoothness of `degSum`: `d_{t+1}(v) ≤ 2 * d_t(v)` for every vertex `v` and `t ≥ 1`. -/
theorem degSum_succ_le_two_mul {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) {t : ℕ} (ht : 1 ≤ t) (v : V) :
    degSum G cfg ρ (t + 1) v ≤ 2 * degSum G cfg ρ t v := by
  unfold degSum
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun u _ => effProb_succ_le_two_mul G cfg ρ ht u

/-- Multi-round smoothness of `degSum`: for `1 ≤ r ≤ s`, `d_s(v) ≤ 2 ^ (s - r) * d_r(v)`. -/
theorem degSum_le_two_pow_mul {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) {r s : ℕ} (hr : 1 ≤ r)
    (hrs : r ≤ s) (v : V) :
    degSum G cfg ρ s v ≤ (2 : ℝ) ^ (s - r) * degSum G cfg ρ r v := by
  induction s with
  | zero => omega
  | succ s ih =>
    rcases eq_or_lt_of_le hrs with rfl | hlt
    · simp
    · have hs1 : 1 ≤ s := by omega
      have h1 := degSum_succ_le_two_mul G cfg ρ hs1 v
      have h2 := ih (by omega)
      have hsub : s + 1 - r = (s - r) + 1 := by omega
      rw [hsub, pow_succ]
      linarith

/-- Initial degree sum bound: `d₁(v) ≤ 1 / 2` whenever `G.degree v ≤ cfg.maxDeg`. -/
theorem degSum_one_le_half {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (hΔ : ∀ v, G.degree v ≤ cfg.maxDeg)
    (ρ : RandTape V cfg) (v : V) :
    degSum G cfg ρ 1 v ≤ 1 / 2 := by
  unfold degSum
  calc ∑ u ∈ G.neighborFinset v, effProb G cfg ρ 1 u
      ≤ ∑ _u ∈ G.neighborFinset v, ((2 : ℝ)⁻¹) ^ cfg.initShift := by
        refine Finset.sum_le_sum fun u _ => ?_
        unfold effProb dyadicProb
        split_ifs
        · simp [localState_zero, initNodeState]
        · positivity
    _ = ((G.neighborFinset v).card : ℝ) * ((2 : ℝ)⁻¹) ^ cfg.initShift := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (cfg.maxDeg : ℝ) * ((2 : ℝ)⁻¹) ^ cfg.initShift := by
        rw [G.card_neighborFinset_eq_degree]
        gcongr
        exact_mod_cast hΔ v
    _ ≤ 1 / 2 := cfg.maxDeg_mul_inv_two_pow_initShift_le

/-! ### 5. Operational Local Computation Algorithm (LCA) Query Model (`main.tex:171`) -/

/-- An adjacency-list oracle for a graph `G : SimpleGraph V` of maximum degree at most `Δ`:
each query `(v, i) : V × Fin Δ` returns the `i`-th neighbor of `v` or `none` if `v` has fewer
than `i + 1` neighbors (`main.tex:171`). -/
@[ext]
structure AdjListOracle {V : Type*} (G : SimpleGraph V) (Δ : ℕ) where
  /-- Adjacency-list lookup returning the `i`-th neighbor of `v`, or `none`. -/
  lookup : V → Fin Δ → Option V
  /-- `lookup v` enumerates exactly the neighbors of `v` in `G`. -/
  adj_iff : ∀ v w, G.Adj v w ↔ ∃ i : Fin Δ, lookup v i = some w
  /-- Distinct slots of `lookup v` return distinct neighbors. -/
  inj : ∀ v i j w, lookup v i = some w → lookup v j = some w → i = j

/-- Every finite simple graph `G` with `∀ v, G.degree v ≤ Δ` admits a canonical adjacency-list
oracle. -/
noncomputable def AdjListOracle.ofSimpleGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) :
    AdjListOracle G Δ where
  lookup v i :=
    if hi : i.val < (G.neighborFinset v).card then
      some (((G.neighborFinset v).equivFin.symm ⟨i.val, hi⟩).1)
    else none
  adj_iff v w := by
    constructor
    · intro hadj
      have hw : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr hadj
      let idx := (G.neighborFinset v).equivFin ⟨w, hw⟩
      have hlt : idx.val < Δ :=
        idx.isLt.trans_le ((G.card_neighborFinset_eq_degree v).le.trans (hΔ v))
      refine ⟨⟨idx.val, hlt⟩, ?_⟩
      simp only [idx.isLt, ↓reduceDIte, Option.some.injEq]
      exact congrArg Subtype.val ((G.neighborFinset v).equivFin.symm_apply_apply ⟨w, hw⟩)
    · rintro ⟨i, hi⟩
      split_ifs at hi with hlt
      · injection hi with hw
        rw [← hw]
        exact (G.mem_neighborFinset v _).mp ((G.neighborFinset v).equivFin.symm ⟨i.val, hlt⟩).2
  inj v i j w hi hj := by
    split_ifs at hi with hli
    · split_ifs at hj with hlj
      · injection hi with hwi
        injection hj with hwj
        have hsub :
            (G.neighborFinset v).equivFin.symm ⟨i.val, hli⟩ =
              (G.neighborFinset v).equivFin.symm ⟨j.val, hlj⟩ :=
          Subtype.ext (hwi.trans hwj.symm)
        have hfin := (G.neighborFinset v).equivFin.symm.injective hsub
        exact Fin.ext (Fin.mk.inj hfin)

/-- Adaptive query tree for a Local Computation Algorithm with graph adjacency-list queries
`(v, i) : V × Fin Δ`, random-tape queries `(v, t) : V × Fin T`, and explicit local computation
step charges `step cost` (`main.tex:171,354,556,564`).

Crucially, an `LCAQueryTree` does not receive the graph `G` or the random tape `ρ` as arguments;
it can only inspect them through explicit `queryAdj` and `queryRand` nodes. -/
inductive LCAQueryTree (V : Type*) (Δ T B : ℕ) (O : Type*) where
  /-- Terminate and return output `o`. -/
  | ret : O → LCAQueryTree V Δ T B O
  /-- Charge `cost : ℕ` non-query local computation steps and continue as `k`. -/
  | step : ℕ → LCAQueryTree V Δ T B O → LCAQueryTree V Δ T B O
  /-- Query the `i`-th neighbor of vertex `v` in the adjacency-list oracle. -/
  | queryAdj : V → Fin Δ → (Option V → LCAQueryTree V Δ T B O) → LCAQueryTree V Δ T B O
  /-- Query the random value `ρ_t(v) ∈ Fin (2 ^ B)` from the random tape. -/
  | queryRand : V → Fin T → (Fin (2 ^ B) → LCAQueryTree V Δ T B O) → LCAQueryTree V Δ T B O

namespace LCAQueryTree

variable {V O O₁ O₂ : Type*} {Δ T B : ℕ}

/-- Monadic bind composing two adaptive query trees. -/
def bind : LCAQueryTree V Δ T B O₁ → (O₁ → LCAQueryTree V Δ T B O₂) → LCAQueryTree V Δ T B O₂
  | ret o, f => f o
  | step c k, f => step c (k.bind f)
  | queryAdj v i k, f => queryAdj v i fun ans => (k ans).bind f
  | queryRand v t k, f => queryRand v t fun ans => (k ans).bind f

/-- Evaluate a query tree against an adjacency-list oracle `adj` and random tape `ρ`. -/
def eval (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B)) :
    LCAQueryTree V Δ T B O → O
  | ret o => o
  | step _ k => k.eval adj ρ
  | queryAdj v i k => (k (adj v i)).eval adj ρ
  | queryRand v t k => (k (ρ v t)).eval adj ρ

/-- Number of graph adjacency-list queries performed during evaluation on `(adj, ρ)`. -/
def graphQueries (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B)) :
    LCAQueryTree V Δ T B O → ℕ
  | ret _ => 0
  | step _ k => k.graphQueries adj ρ
  | queryAdj v i k => 1 + (k (adj v i)).graphQueries adj ρ
  | queryRand v t k => (k (ρ v t)).graphQueries adj ρ

/-- Number of random-tape queries performed during evaluation on `(adj, ρ)`. -/
def randQueries (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B)) :
    LCAQueryTree V Δ T B O → ℕ
  | ret _ => 0
  | step _ k => k.randQueries adj ρ
  | queryAdj v i k => (k (adj v i)).randQueries adj ρ
  | queryRand v t k => 1 + (k (ρ v t)).randQueries adj ρ

/-- Total number of oracle queries (graph + random tape) performed during evaluation. -/
def totalQueries (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (tree : LCAQueryTree V Δ T B O) : ℕ :=
  tree.graphQueries adj ρ + tree.randQueries adj ρ

/-- Number of non-query local computation steps (`step` charges) performed during evaluation. -/
def localSteps (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B)) :
    LCAQueryTree V Δ T B O → ℕ
  | ret _ => 0
  | step c k => c + k.localSteps adj ρ
  | queryAdj v i k => (k (adj v i)).localSteps adj ρ
  | queryRand v t k => (k (ρ v t)).localSteps adj ρ

/-- Total computation steps (oracle queries plus non-query local computation steps). -/
def totalSteps (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (tree : LCAQueryTree V Δ T B O) : ℕ :=
  tree.totalQueries adj ρ + tree.localSteps adj ρ

@[simp]
theorem eval_ret (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B)) (o : O) :
    (ret o : LCAQueryTree V Δ T B O).eval adj ρ = o := by
  rfl

@[simp]
theorem eval_step (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (c : ℕ) (k : LCAQueryTree V Δ T B O) :
    (step c k).eval adj ρ = k.eval adj ρ := by
  rfl

@[simp]
theorem graphQueries_ret (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B)) (o : O) :
    (ret o : LCAQueryTree V Δ T B O).graphQueries adj ρ = 0 := by
  rfl

@[simp]
theorem graphQueries_step (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (c : ℕ) (k : LCAQueryTree V Δ T B O) :
    (step c k).graphQueries adj ρ = k.graphQueries adj ρ := by
  rfl

@[simp]
theorem randQueries_ret (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B)) (o : O) :
    (ret o : LCAQueryTree V Δ T B O).randQueries adj ρ = 0 := by
  rfl

@[simp]
theorem randQueries_step (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (c : ℕ) (k : LCAQueryTree V Δ T B O) :
    (step c k).randQueries adj ρ = k.randQueries adj ρ := by
  rfl

@[simp]
theorem totalQueries_ret (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B)) (o : O) :
    (ret o : LCAQueryTree V Δ T B O).totalQueries adj ρ = 0 := by
  rfl

@[simp]
theorem totalQueries_step (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (c : ℕ) (k : LCAQueryTree V Δ T B O) :
    (step c k).totalQueries adj ρ = k.totalQueries adj ρ := by
  rfl

@[simp]
theorem localSteps_ret (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B)) (o : O) :
    (ret o : LCAQueryTree V Δ T B O).localSteps adj ρ = 0 := by
  rfl

@[simp]
theorem localSteps_step (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (c : ℕ) (k : LCAQueryTree V Δ T B O) :
    (step c k).localSteps adj ρ = c + k.localSteps adj ρ := by
  rfl

@[simp]
theorem totalSteps_ret (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B)) (o : O) :
    (ret o : LCAQueryTree V Δ T B O).totalSteps adj ρ = 0 := by
  rfl

@[simp]
theorem totalSteps_step (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (c : ℕ) (k : LCAQueryTree V Δ T B O) :
    (step c k).totalSteps adj ρ = c + k.totalSteps adj ρ := by
  simp only [totalSteps, totalQueries_step, localSteps_step]
  omega

@[simp]
theorem eval_queryAdj (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (v : V) (i : Fin Δ) (k : Option V → LCAQueryTree V Δ T B O) :
    (queryAdj v i k).eval adj ρ = (k (adj v i)).eval adj ρ := by
  rfl

@[simp]
theorem eval_queryRand (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (v : V) (t : Fin T) (k : Fin (2 ^ B) → LCAQueryTree V Δ T B O) :
    (queryRand v t k).eval adj ρ = (k (ρ v t)).eval adj ρ := by
  rfl

@[simp]
theorem graphQueries_queryAdj (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (v : V) (i : Fin Δ) (k : Option V → LCAQueryTree V Δ T B O) :
    (queryAdj v i k).graphQueries adj ρ = 1 + (k (adj v i)).graphQueries adj ρ := by
  rfl

@[simp]
theorem graphQueries_queryRand (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (v : V) (t : Fin T) (k : Fin (2 ^ B) → LCAQueryTree V Δ T B O) :
    (queryRand v t k).graphQueries adj ρ = (k (ρ v t)).graphQueries adj ρ := by
  rfl

@[simp]
theorem randQueries_queryAdj (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (v : V) (i : Fin Δ) (k : Option V → LCAQueryTree V Δ T B O) :
    (queryAdj v i k).randQueries adj ρ = (k (adj v i)).randQueries adj ρ := by
  rfl

@[simp]
theorem randQueries_queryRand (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (v : V) (t : Fin T) (k : Fin (2 ^ B) → LCAQueryTree V Δ T B O) :
    (queryRand v t k).randQueries adj ρ = 1 + (k (ρ v t)).randQueries adj ρ := by
  rfl

@[simp]
theorem localSteps_queryAdj (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (v : V) (i : Fin Δ) (k : Option V → LCAQueryTree V Δ T B O) :
    (queryAdj v i k).localSteps adj ρ = (k (adj v i)).localSteps adj ρ := by
  rfl

@[simp]
theorem localSteps_queryRand (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (v : V) (t : Fin T) (k : Fin (2 ^ B) → LCAQueryTree V Δ T B O) :
    (queryRand v t k).localSteps adj ρ = (k (ρ v t)).localSteps adj ρ := by
  rfl

theorem totalQueries_eq (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (tree : LCAQueryTree V Δ T B O) :
    tree.totalQueries adj ρ = tree.graphQueries adj ρ + tree.randQueries adj ρ := by
  rfl

theorem totalSteps_eq (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (tree : LCAQueryTree V Δ T B O) :
    tree.totalSteps adj ρ = tree.totalQueries adj ρ + tree.localSteps adj ρ := by
  rfl

theorem totalQueries_le_totalSteps (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (tree : LCAQueryTree V Δ T B O) :
    tree.totalQueries adj ρ ≤ tree.totalSteps adj ρ :=
  Nat.le_add_right _ _

@[simp]
theorem eval_bind (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (t : LCAQueryTree V Δ T B O₁) (f : O₁ → LCAQueryTree V Δ T B O₂) :
    (t.bind f).eval adj ρ = (f (t.eval adj ρ)).eval adj ρ := by
  induction t with
  | ret o => rfl
  | step _ _ ih => exact ih
  | queryAdj v i k ih => exact ih (adj v i)
  | queryRand v s k ih => exact ih (ρ v s)

@[simp]
theorem graphQueries_bind (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (t : LCAQueryTree V Δ T B O₁) (f : O₁ → LCAQueryTree V Δ T B O₂) :
    (t.bind f).graphQueries adj ρ =
      t.graphQueries adj ρ + (f (t.eval adj ρ)).graphQueries adj ρ := by
  induction t with
  | ret o => simp [bind]
  | step _ _ ih => exact ih
  | queryAdj v i k ih =>
    simp only [bind, graphQueries, eval, ih (adj v i)]
    omega
  | queryRand v s k ih => exact ih (ρ v s)

@[simp]
theorem randQueries_bind (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (t : LCAQueryTree V Δ T B O₁) (f : O₁ → LCAQueryTree V Δ T B O₂) :
    (t.bind f).randQueries adj ρ =
      t.randQueries adj ρ + (f (t.eval adj ρ)).randQueries adj ρ := by
  induction t with
  | ret o => simp [bind]
  | step _ _ ih => exact ih
  | queryAdj v i k ih => exact ih (adj v i)
  | queryRand v s k ih =>
    simp only [bind, randQueries, eval, ih (ρ v s)]
    omega

theorem totalQueries_bind (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (t : LCAQueryTree V Δ T B O₁) (f : O₁ → LCAQueryTree V Δ T B O₂) :
    (t.bind f).totalQueries adj ρ =
      t.totalQueries adj ρ + (f (t.eval adj ρ)).totalQueries adj ρ := by
  simp only [totalQueries, graphQueries_bind, randQueries_bind]
  omega

@[simp]
theorem localSteps_bind (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (t : LCAQueryTree V Δ T B O₁) (f : O₁ → LCAQueryTree V Δ T B O₂) :
    (t.bind f).localSteps adj ρ =
      t.localSteps adj ρ + (f (t.eval adj ρ)).localSteps adj ρ := by
  induction t with
  | ret o => simp [bind]
  | step c k ih =>
    simp only [bind, localSteps, eval, ih]
    omega
  | queryAdj v i k ih => exact ih (adj v i)
  | queryRand v s k ih => exact ih (ρ v s)

theorem totalSteps_bind (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (t : LCAQueryTree V Δ T B O₁) (f : O₁ → LCAQueryTree V Δ T B O₂) :
    (t.bind f).totalSteps adj ρ =
      t.totalSteps adj ρ + (f (t.eval adj ρ)).totalSteps adj ρ := by
  simp only [totalSteps, totalQueries_bind, localSteps_bind]
  omega

/-- Canonical embedding into `PaperLib`'s step-counted oracle algorithm `QueryComplexity.OracleAlg`,
identifying `totalQueries` with `OracleAlg.queries` and `totalSteps` with `OracleAlg.steps`. -/
def toOracleAlg :
    LCAQueryTree V Δ T B O →
      QueryComplexity.OracleAlg (V × Fin Δ ⊕ V × Fin T)
        (Sum.elim (fun _ => Option V) (fun _ => ULift (Fin (2 ^ B)))) O
  | ret o => .pure o
  | step c k => .step c k.toOracleAlg
  | queryAdj v i k => .query (Sum.inl (v, i)) fun ans => (k ans).toOracleAlg
  | queryRand v t k => .query (Sum.inr (v, t)) fun ans => (k ans.down).toOracleAlg

/-- Combined dependent oracle for `toOracleAlg`. -/
def toOracle {V : Type*} {Δ T B : ℕ} (adj : V → Fin Δ → Option V)
    (ρ : V → Fin T → Fin (2 ^ B)) :
    ∀ q : V × Fin Δ ⊕ V × Fin T,
      Sum.elim (fun _ => Option V) (fun _ => ULift (Fin (2 ^ B))) q
  | .inl (v, i) => adj v i
  | .inr (v, t) => ULift.up (ρ v t)

theorem run_toOracleAlg (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (t : LCAQueryTree V Δ T B O) :
    t.toOracleAlg.run (toOracle adj ρ) = t.eval adj ρ := by
  induction t with
  | ret _ => rfl
  | step _ _ ih => exact ih
  | queryAdj _ _ _ ih => exact ih _
  | queryRand _ _ _ ih => exact ih _

theorem queries_toOracleAlg (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (t : LCAQueryTree V Δ T B O) :
    t.toOracleAlg.queries (toOracle adj ρ) = t.totalQueries adj ρ := by
  induction t with
  | ret _ => rfl
  | step _ _ ih => exact ih
  | queryAdj v i k ih =>
    simp only [toOracleAlg, QueryComplexity.OracleAlg.queries_query, toOracle,
      totalQueries, graphQueries, randQueries, ih (adj v i)]
    omega
  | queryRand v s k ih =>
    simp only [toOracleAlg, QueryComplexity.OracleAlg.queries_query, toOracle,
      totalQueries, graphQueries, randQueries, ih (ρ v s)]
    omega

theorem steps_toOracleAlg (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (t : LCAQueryTree V Δ T B O) :
    t.toOracleAlg.steps (toOracle adj ρ) = t.totalSteps adj ρ := by
  induction t with
  | ret _ => rfl
  | step c k ih =>
    simp only [toOracleAlg, QueryComplexity.OracleAlg.steps_step, totalSteps_step, ih]
  | queryAdj v i k ih =>
    simp only [toOracleAlg, QueryComplexity.OracleAlg.steps_query, toOracle,
      totalSteps, totalQueries, graphQueries, randQueries, localSteps, ih (adj v i)]
    omega
  | queryRand v s k ih =>
    simp only [toOracleAlg, QueryComplexity.OracleAlg.steps_query, toOracle,
      totalSteps, totalQueries, graphQueries, randQueries, localSteps, ih (ρ v s)]
    omega

/-- Query all `Δ` adjacency-list slots of `v` and collect the resulting neighbor list, charging `1`
local bookkeeping step per slot for list accumulation. -/
def queryAllAdj (v : V) : LCAQueryTree V Δ T B (List V) :=
  go Δ (le_rfl) []
where
  go : (k : ℕ) → k ≤ Δ → List V → LCAQueryTree V Δ T B (List V)
    | 0, _, acc => ret acc
    | k + 1, hk, acc =>
      queryAdj v ⟨k, hk⟩ fun
        | none => step 1 (go k (Nat.le_of_succ_le hk) acc)
        | some u => step 1 (go k (Nat.le_of_succ_le hk) (u :: acc))

private theorem eval_queryAllAdj_go (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (v : V) (k : ℕ) (hk : k ≤ Δ) (acc : List V) :
    ∀ u, u ∈ (queryAllAdj.go v k hk acc).eval adj ρ ↔
      u ∈ acc ∨ ∃ i : Fin Δ, i.val < k ∧ adj v i = some u := by
  induction k generalizing acc with
  | zero =>
    intro u
    simp [queryAllAdj.go]
  | succ k ih =>
    intro u
    simp only [queryAllAdj.go, eval]
    cases h : adj v ⟨k, hk⟩ with
    | none =>
      simp only [eval_step]
      rw [ih (Nat.le_of_succ_le hk) acc u]
      constructor
      · rintro (hu | ⟨i, hik, hi⟩)
        · exact Or.inl hu
        · exact Or.inr ⟨i, by omega, hi⟩
      · rintro (hu | ⟨i, hik, hi⟩)
        · exact Or.inl hu
        · by_cases heq : i.val = k
          · have hi' : i = ⟨k, hk⟩ := Fin.ext heq
            rw [hi', h] at hi
            cases hi
          · exact Or.inr ⟨i, by omega, hi⟩
    | some w =>
      simp only [eval_step]
      rw [ih (Nat.le_of_succ_le hk) (w :: acc) u]
      simp only [List.mem_cons]
      constructor
      · rintro ((rfl | hu) | ⟨i, hik, hi⟩)
        · exact Or.inr ⟨⟨k, hk⟩, Nat.lt_succ_self k, h⟩
        · exact Or.inl hu
        · exact Or.inr ⟨i, by omega, hi⟩
      · rintro (hu | ⟨i, hik, hi⟩)
        · exact Or.inl (Or.inr hu)
        · by_cases heq : i.val = k
          · have hi' : i = ⟨k, hk⟩ := Fin.ext heq
            rw [hi', h] at hi
            injection hi with hwu
            exact Or.inl (Or.inl hwu.symm)
          · exact Or.inr ⟨i, by omega, hi⟩

theorem mem_eval_queryAllAdj {G : SimpleGraph V} (O : AdjListOracle G Δ)
    (ρ : V → Fin T → Fin (2 ^ B)) (v u : V) :
    u ∈ (queryAllAdj (Δ := Δ) (T := T) (B := B) v).eval O.lookup ρ ↔ G.Adj v u := by
  rw [queryAllAdj, eval_queryAllAdj_go]
  simp only [List.not_mem_nil, false_or, O.adj_iff v u]
  exact ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, i.isLt, hi⟩⟩

private theorem graphQueries_queryAllAdj_go (adj : V → Fin Δ → Option V)
    (ρ : V → Fin T → Fin (2 ^ B)) (v : V) (k : ℕ) (hk : k ≤ Δ) (acc : List V) :
    (queryAllAdj.go v k hk acc).graphQueries adj ρ = k := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih =>
    simp only [queryAllAdj.go, graphQueries]
    cases adj v ⟨k, hk⟩ <;> simp [ih] <;> omega

private theorem randQueries_queryAllAdj_go (adj : V → Fin Δ → Option V)
    (ρ : V → Fin T → Fin (2 ^ B)) (v : V) (k : ℕ) (hk : k ≤ Δ) (acc : List V) :
    (queryAllAdj.go v k hk acc).randQueries adj ρ = 0 := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih =>
    simp only [queryAllAdj.go, randQueries]
    cases adj v ⟨k, hk⟩ <;> simp [ih]

private theorem localSteps_queryAllAdj_go (adj : V → Fin Δ → Option V)
    (ρ : V → Fin T → Fin (2 ^ B)) (v : V) (k : ℕ) (hk : k ≤ Δ) (acc : List V) :
    (queryAllAdj.go v k hk acc).localSteps adj ρ = k := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih =>
    simp only [queryAllAdj.go, localSteps]
    cases adj v ⟨k, hk⟩ <;> simp [ih] <;> omega

theorem graphQueries_queryAllAdj (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (v : V) :
    (queryAllAdj (Δ := Δ) (T := T) (B := B) v).graphQueries adj ρ = Δ :=
  graphQueries_queryAllAdj_go adj ρ v Δ le_rfl []

theorem randQueries_queryAllAdj (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (v : V) :
    (queryAllAdj (Δ := Δ) (T := T) (B := B) v).randQueries adj ρ = 0 :=
  randQueries_queryAllAdj_go adj ρ v Δ le_rfl []

theorem localSteps_queryAllAdj (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (v : V) :
    (queryAllAdj (Δ := Δ) (T := T) (B := B) v).localSteps adj ρ = Δ :=
  localSteps_queryAllAdj_go adj ρ v Δ le_rfl []

theorem totalSteps_queryAllAdj (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (v : V) :
    (queryAllAdj (Δ := Δ) (T := T) (B := B) v).totalSteps adj ρ = 2 * Δ := by
  simp only [totalSteps, totalQueries, graphQueries_queryAllAdj, randQueries_queryAllAdj,
    localSteps_queryAllAdj]
  omega

/-- Sequence a list of query trees, collecting their outputs in order. -/
def sequence : List (LCAQueryTree V Δ T B O) → LCAQueryTree V Δ T B (List O)
  | [] => ret []
  | t :: ts => t.bind fun o => (sequence ts).bind fun os => ret (o :: os)

theorem eval_sequence (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (ts : List (LCAQueryTree V Δ T B O)) :
    (sequence ts).eval adj ρ = ts.map (fun t => t.eval adj ρ) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [sequence, ih]

theorem graphQueries_sequence (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (ts : List (LCAQueryTree V Δ T B O)) :
    (sequence ts).graphQueries adj ρ = (ts.map (fun t => t.graphQueries adj ρ)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [sequence, ih]

theorem randQueries_sequence (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (ts : List (LCAQueryTree V Δ T B O)) :
    (sequence ts).randQueries adj ρ = (ts.map (fun t => t.randQueries adj ρ)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [sequence, ih]

theorem totalQueries_sequence (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (ts : List (LCAQueryTree V Δ T B O)) :
    (sequence ts).totalQueries adj ρ = (ts.map (fun t => t.totalQueries adj ρ)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [sequence, totalQueries_bind, totalQueries_ret, add_zero, ih, List.map_cons,
      List.sum_cons]

theorem localSteps_sequence (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (ts : List (LCAQueryTree V Δ T B O)) :
    (sequence ts).localSteps adj ρ = (ts.map (fun t => t.localSteps adj ρ)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [sequence, ih]

theorem totalSteps_sequence (adj : V → Fin Δ → Option V) (ρ : V → Fin T → Fin (2 ^ B))
    (ts : List (LCAQueryTree V Δ T B O)) :
    (sequence ts).totalSteps adj ρ = (ts.map (fun t => t.totalSteps adj ρ)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [sequence, totalSteps_bind, totalSteps_ret, add_zero, ih, List.map_cons,
      List.sum_cons]

/-- Three-way status returned by the near-MIS LCA (`main.tex:354,556`). -/
inductive NearMISStatus where
  /-- `v ∈ I`. -/
  | inI
  /-- `v ∈ Γ(I)` (adjacent to some node in `I`). -/
  | inGammaI
  /-- `v ∉ I ∪ Γ(I)` (uncovered, belongs to the residual graph `H`). -/
  | uncovered
  deriving DecidableEq

end LCAQueryTree

attribute [nolint defsWithUnderscore]
  LocalConfig.maxDeg LocalConfig.threshK LocalConfig.rounds instDecidableEqLocalConfig
  instDecidableEqLocalConfig.decEq LocalConfig.initShift LocalConfig.precBits RandTape randVal
  belowDyadic dyadicProb NodeState.relNbrs NodeState.stopped NodeState.sleeping NodeState.dead
  NodeState.joinedAt NodeState.pShift initRelNbrs initStopped initSleeping initNodeState step2Range
  refineStep2ForRound step2ForTarget step2NewSleep deadAfterStep1 activeInRound markedInRound
  localHist localState isDeadAfterStep1 isActive isMarked isSleeping joinedInRound localIndepSet
  graphNbrhd uncoveredSet effProb degSum AdjListOracle.lookup AdjListOracle.ofSimpleGraph
  LCAQueryTree.bind LCAQueryTree.eval LCAQueryTree.graphQueries LCAQueryTree.randQueries
  LCAQueryTree.totalQueries LCAQueryTree.localSteps LCAQueryTree.totalSteps
  LCAQueryTree.toOracleAlg LCAQueryTree.toOracle LCAQueryTree.queryAllAdj LCAQueryTree.sequence
  LCAQueryTree.instDecidableEqNearMISStatus

end Papers.arxiv_2210_01104
