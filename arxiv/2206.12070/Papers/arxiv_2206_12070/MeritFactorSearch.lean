module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Dimitrov, "New Classes of Binary
   Sequences with High Merit Factor", arXiv:2206.12070 (v1), https://arxiv.org/abs/2206.12070.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12070.PseudoSkewSymmetric
public import Papers.arxiv_2206_12070.FlipEnergyUpdate

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Merit-Factor Search Step Soundness and Termination for `arXiv:2206.12070v1`

This module formalizes the invariant preservation, adjacent-length Golay merit-factor soundness,
and finite inner-loop termination of the heuristic search routine in Section V of Miroslav
Dimitrov, *"New Classes of Binary Sequences with High Merit
Factor"* (`arXiv:2206.12070v1`), together with a concrete length-$7$ non-trivial search trajectory
instantiating `MeritSearchIterate`, `IsImprovingFlip`, and `meritSearchStep`.

## Main declarations

* `Papers.arxiv_2206_12070.le_meritSearchStep_bestCurr`,
  `Papers.arxiv_2206_12070.le_meritSearchStep_bestNext`,
  `Papers.arxiv_2206_12070.le_meritSearchStep_bestPrev`.
* `Papers.arxiv_2206_12070.meritSearchStep_bestNext_eq_golayMeritFactor`,
  `Papers.arxiv_2206_12070.meritSearchStep_bestPrev_eq_golayMeritFactor`.
* `Papers.arxiv_2206_12070.meritSearchStep_mem_compositionSkewClass`,
  `Papers.arxiv_2206_12070.meritSearchStep_sidelobeEnergy_lt`,
  `Papers.arxiv_2206_12070.meritSearchStep_golayMeritFactor_lt`,
  `Papers.arxiv_2206_12070.meritSearchStep_card_visited`.
* `Papers.arxiv_2206_12070.meritSearch_trajectory_bounds`,
  `Papers.arxiv_2206_12070.meritSearch_inner_loop_terminates`.
* `Papers.arxiv_2206_12070.barkerSevenSeq`,
  `Papers.arxiv_2206_12070.barkerSevenInitIterate`,
  `Papers.arxiv_2206_12070.barkerSevenNextIterate`,
  `Papers.arxiv_2206_12070.isImprovingFlip_barkerSevenInitIterate`,
  `Papers.arxiv_2206_12070.barkerSevenNextIterate_soundness`.

## Source correspondence

* `bare_jrnl.tex` (`arXiv:2206.12070v1`, Section V
  `\label{sec:algorithm}`, L423–484):
  * Restriction subclass preservation and strict energy/merit-factor improvement (L436–446, L483):
    `meritSearchStep_mem_compositionSkewClass`, `meritSearchStep_sidelobeEnergy_lt`,
    `meritSearchStep_currentEnergy_lt`, `meritSearchStep_golayMeritFactor_lt`,
    `le_meritSearchStep_bestCurr`.
  * Activator-guarded $O(n)$ merit-factor probes at lengths $n + 1$ and $n - 1$ (L447–454):
    `meritSearchStep_bestNext_eq_golayMeritFactor`,
    `meritSearchStep_bestPrev_eq_golayMeritFactor`,
    `le_meritSearchStep_bestNext`, `le_meritSearchStep_bestPrev`.
  * Visited-set growth and finite inner-loop termination under $\mathbb{T}_i$ and binary state
    space bounds (L431–459, L473, L479): `meritSearchStep_card_visited`,
    `card_binarySeq_finset_le`, `meritSearch_trajectory_bounds`,
    `meritSearch_inner_loop_terminates`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_12070

open CodingTheory

/-! ### 1. Record Monotonicity and Adjacent-Length Merit-Factor Soundness -/

/-- Best recorded merit factor at length $n$ is nondecreasing across `meritSearchStep`. -/
theorem le_meritSearchStep_bestCurr {n : ℕ} (activatorThreshold : ℝ)
    (s : MeritSearchIterate n) (q : ℕ) (bn : ℤ) :
    s.bestCurr ≤ (meritSearchStep activatorThreshold s q bn).bestCurr := by
  rw [meritSearchStep_bestCurr]
  exact le_max_left _ _

/-- Best recorded merit factor at length $n + 1$ is nondecreasing across `meritSearchStep`. -/
theorem le_meritSearchStep_bestNext {n : ℕ} (activatorThreshold : ℝ)
    (s : MeritSearchIterate n) (q : ℕ) (bn : ℤ) :
    s.bestNext ≤ (meritSearchStep activatorThreshold s q bn).bestNext := by
  rw [meritSearchStep_bestNext]
  dsimp only
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

/-- Best recorded merit factor at length $n - 1$ is nondecreasing across `meritSearchStep`. -/
theorem le_meritSearchStep_bestPrev {n : ℕ} (activatorThreshold : ℝ)
    (s : MeritSearchIterate n) (q : ℕ) (bn : ℤ) :
    s.bestPrev ≤ (meritSearchStep activatorThreshold s q bn).bestPrev := by
  rw [meritSearchStep_bestPrev]
  dsimp only
  by_cases hact : activatorThreshold ≤ golayMeritFactor (flipSymmetricPair s.currentSeq q)
  · simp [hact]
  · simp [hact]

/-- Soundness of the length-$(n + 1)$ merit-factor update in `meritSearchStep`: for any binary
skew-symmetric sequence `s.currentSeq` of length $n$, flip index $q < n / 2$, and appended bit
$b_n \in \{1, -1\}$, the updated `bestNext` field compares against the exact Golay merit factor of
the pseudo-skew-symmetric sequence `appendBit (flipSymmetricPair s.currentSeq q) bn`. -/
theorem meritSearchStep_bestNext_eq_golayMeritFactor {n : ℕ} (activatorThreshold : ℝ)
    (s : MeritSearchIterate n) {q : ℕ} (hq : q < n / 2) {bn : ℤ} (hbn : bn = 1 ∨ bn = -1)
    (hB_bin : IsBinarySeq s.currentSeq) (hB_skew : IsSkewSymmetricSeq s.currentSeq) :
    (meritSearchStep activatorThreshold s q bn).bestNext =
      if activatorThreshold ≤ golayMeritFactor (flipSymmetricPair s.currentSeq q) then
        max s.bestNext (golayMeritFactor (appendBit (flipSymmetricPair s.currentSeq q) bn))
      else s.bestNext := by
  have hB'_bin : IsBinarySeq (flipSymmetricPair s.currentSeq q) :=
    isBinarySeq_flipSymmetricPair hB_bin q
  have hB'_skew : IsSkewSymmetricSeq (flipSymmetricPair s.currentSeq q) :=
    isSkewSymmetricSeq_flipSymmetricPair hB_skew hq
  rw [meritSearchStep_bestNext]
  dsimp only
  rw [golayMeritFactor_appendBit_of_isSkewSymmetricSeq hB'_bin hB'_skew hbn]

/-- Soundness of the length-$(n - 1)$ merit-factor update in `meritSearchStep`: for any binary
skew-symmetric sequence `s.currentSeq` of length $n \ge 3$ and flip index $q < n / 2$, the updated
`bestPrev` field compares against the exact Golay merit factor of the $(n - 1)$-prefix of
`flipSymmetricPair s.currentSeq q`. -/
theorem meritSearchStep_bestPrev_eq_golayMeritFactor {n : ℕ} (hn : 3 ≤ n)
    (activatorThreshold : ℝ) (s : MeritSearchIterate n) {q : ℕ} (hq : q < n / 2) (bn : ℤ)
    (hB_bin : IsBinarySeq s.currentSeq) (hB_skew : IsSkewSymmetricSeq s.currentSeq) :
    (meritSearchStep activatorThreshold s q bn).bestPrev =
      if activatorThreshold ≤ golayMeritFactor (flipSymmetricPair s.currentSeq q) then
        max s.bestPrev
          (golayMeritFactor
            (fun i : Fin (n - 1) ↦ flipSymmetricPair s.currentSeq q ⟨i.1, by omega⟩))
      else s.bestPrev := by
  have hB'_bin : IsBinarySeq (flipSymmetricPair s.currentSeq q) :=
    isBinarySeq_flipSymmetricPair hB_bin q
  have hB'_skew : IsSkewSymmetricSeq (flipSymmetricPair s.currentSeq q) :=
    isSkewSymmetricSeq_flipSymmetricPair hB_skew hq
  have h1 : 1 ≤ n := by omega
  rw [meritSearchStep_bestPrev]
  dsimp only
  simp only [h1, ↓reduceDIte]
  rw [golayMeritFactor_dropLast_of_isSkewSymmetricSeq hB'_bin hB'_skew hn]

/-! ### 2. Subclass Preservation, Strict Energy Descent, and Finite Termination -/

/-- Every improving flip step preserves membership in `compositionSkewClass n c`. -/
theorem meritSearchStep_mem_compositionSkewClass {n k : ℕ} (c : Composition k)
    (activatorThreshold : ℝ) (s : MeritSearchIterate n) {q : ℕ} (bn : ℤ)
    (hs : s.currentSeq ∈ compositionSkewClass n c)
    (hq : IsImprovingFlip k s.visited s.currentSeq q) :
    (meritSearchStep activatorThreshold s q bn).currentSeq ∈ compositionSkewClass n c := by
  rw [meritSearchStep_currentSeq]
  rw [isImprovingFlip_iff] at hq
  exact flipSymmetricPair_mem_compositionSkewClass hs hq.1 hq.2.1

/-- Every improving flip step strictly decreases the sidelobe energy of `currentSeq`. -/
theorem meritSearchStep_sidelobeEnergy_lt {n : ℕ} (k : ℕ) (activatorThreshold : ℝ)
    (s : MeritSearchIterate n) {q : ℕ} (bn : ℤ)
    (hq : IsImprovingFlip k s.visited s.currentSeq q) :
    sidelobeEnergy (meritSearchStep activatorThreshold s q bn).currentSeq <
      sidelobeEnergy s.currentSeq := by
  rw [meritSearchStep_currentSeq]
  exact (isImprovingFlip_iff.mp hq).2.2.2

/-- Under the invariant `s.currentEnergy = sidelobeEnergy s.currentSeq`, every improving flip step
strictly decreases `currentEnergy`. -/
theorem meritSearchStep_currentEnergy_lt {n : ℕ} (k : ℕ) (activatorThreshold : ℝ)
    (s : MeritSearchIterate n) {q : ℕ} (bn : ℤ)
    (hsE : s.currentEnergy = sidelobeEnergy s.currentSeq)
    (hq : IsImprovingFlip k s.visited s.currentSeq q) :
    (meritSearchStep activatorThreshold s q bn).currentEnergy < s.currentEnergy := by
  rw [meritSearchStep_currentEnergy, hsE]
  exact (isImprovingFlip_iff.mp hq).2.2.2

/-- For binary sequences of length $n \ge 2$, every improving flip step strictly increases the
Golay merit factor. -/
theorem meritSearchStep_golayMeritFactor_lt {n : ℕ} (hn : 2 ≤ n) (k : ℕ)
    (activatorThreshold : ℝ) (s : MeritSearchIterate n) {q : ℕ} (bn : ℤ)
    (hB : IsBinarySeq s.currentSeq) (hq : IsImprovingFlip k s.visited s.currentSeq q) :
    golayMeritFactor s.currentSeq <
      golayMeritFactor (meritSearchStep activatorThreshold s q bn).currentSeq := by
  have hB' : IsBinarySeq (meritSearchStep activatorThreshold s q bn).currentSeq := by
    rw [meritSearchStep_currentSeq]
    exact isBinarySeq_flipSymmetricPair hB q
  have hpos' :
      (0 : ℝ) < (sidelobeEnergy (meritSearchStep activatorThreshold s q bn).currentSeq : ℤ) := by
    exact_mod_cast sidelobeEnergy_pos_of_isBinarySeq hn hB'
  have hlt :
      ((sidelobeEnergy (meritSearchStep activatorThreshold s q bn).currentSeq : ℤ) : ℝ) <
        ((sidelobeEnergy s.currentSeq : ℤ) : ℝ) := by
    exact_mod_cast meritSearchStep_sidelobeEnergy_lt k activatorThreshold s bn hq
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  rw [golayMeritFactor_def, golayMeritFactor_def]
  exact div_lt_div_of_pos_left hn_pos (by linarith) (by linarith)

/-- Under an improving flip, the cardinality of `visited` and `innerCount` both increase by $1$. -/
theorem meritSearchStep_card_visited {n : ℕ} (k : ℕ) (activatorThreshold : ℝ)
    (s : MeritSearchIterate n) {q : ℕ} (bn : ℤ)
    (hq : IsImprovingFlip k s.visited s.currentSeq q) :
    (meritSearchStep activatorThreshold s q bn).visited.card = s.visited.card + 1 ∧
      (meritSearchStep activatorThreshold s q bn).innerCount = s.innerCount + 1 := by
  rw [isImprovingFlip_iff] at hq
  rw [meritSearchStep_visited, Finset.card_insert_of_notMem hq.2.2.1, meritSearchStep_innerCount]
  exact ⟨rfl, rfl⟩

/-- Every finite set of binary sequences of length $n$ has cardinality at most $2^n$. -/
theorem card_binarySeq_finset_le {n : ℕ} (S : Finset (Fin n → ℤ))
    (hS : ∀ B ∈ S, IsBinarySeq B) : S.card ≤ 2 ^ n := by
  let enc : (Fin n → Bool) → (Fin n → ℤ) := fun b i ↦ if b i then 1 else -1
  have hsub : S ⊆ (Finset.univ : Finset (Fin n → Bool)).image enc := by
    intro B hB
    rw [Finset.mem_image]
    refine ⟨fun i ↦ decide (B i = 1), Finset.mem_univ _, ?_⟩
    ext i
    dsimp [enc]
    rcases isBinarySeq_iff.mp (hS B hB) i with h1 | hm1
    · simp [h1]
    · simp [hm1]
  calc
    S.card ≤ ((Finset.univ : Finset (Fin n → Bool)).image enc).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_image_le
    _ = 2 ^ n := by simp

/-- Trajectory invariants across `steps` improving search updates: `innerCount` and `visited.card`
grow by exactly `steps`, binary and composition-class membership are preserved, and
`sidelobeEnergy` decreases by at least `steps`. -/
theorem meritSearch_trajectory_bounds {n k : ℕ} (c : Composition k) (activatorThreshold : ℝ)
    (traj : ℕ → MeritSearchIterate n) (q : ℕ → ℕ) (bn : ℕ → ℤ) (steps : ℕ)
    (hstep : ∀ t < steps, traj (t + 1) = meritSearchStep activatorThreshold (traj t) (q t) (bn t))
    (himp : ∀ t < steps, IsImprovingFlip k (traj t).visited (traj t).currentSeq (q t)) :
    (traj steps).innerCount = (traj 0).innerCount + steps ∧
      (traj steps).visited.card = (traj 0).visited.card + steps ∧
      (steps : ℤ) + sidelobeEnergy (traj steps).currentSeq ≤
        sidelobeEnergy (traj 0).currentSeq ∧
      ((traj 0).currentSeq ∈ compositionSkewClass n c →
        (traj steps).currentSeq ∈ compositionSkewClass n c) ∧
      (IsBinarySeq (traj 0).currentSeq → IsBinarySeq (traj steps).currentSeq) ∧
      (IsBinarySeq (traj 0).currentSeq →
        (∀ B ∈ (traj 0).visited, IsBinarySeq B) →
          ∀ B ∈ (traj steps).visited, IsBinarySeq B) := by
  induction steps with
  | zero =>
    simp
  | succ m ih =>
    have hm_step :
        ∀ t < m, traj (t + 1) = meritSearchStep activatorThreshold (traj t) (q t) (bn t) :=
      fun t ht ↦ hstep t (by omega)
    have hm_imp : ∀ t < m, IsImprovingFlip k (traj t).visited (traj t).currentSeq (q t) :=
      fun t ht ↦ himp t (by omega)
    rcases ih hm_step hm_imp with ⟨hcnt, hcard, henergy, hcls, hbin_seq, hbin_vis⟩
    have hlast := hstep m (by omega)
    have hvlast := himp m (by omega)
    have hcv := meritSearchStep_card_visited k activatorThreshold (traj m) (bn m) hvlast
    have helt := meritSearchStep_sidelobeEnergy_lt k activatorThreshold (traj m) (bn m) hvlast
    rw [hlast]
    refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
    · push_cast
      linarith
    · intro h0
      exact meritSearchStep_mem_compositionSkewClass c activatorThreshold (traj m) (bn m)
        (hcls h0) hvlast
    · intro h0
      rw [meritSearchStep_currentSeq]
      exact isBinarySeq_flipSymmetricPair (hbin_seq h0) (q m)
    · intro h0 hvis0 B hB
      rw [meritSearchStep_visited, Finset.mem_insert] at hB
      rcases hB with rfl | hBm
      · exact isBinarySeq_flipSymmetricPair (hbin_seq h0) (q m)
      · exact hbin_vis h0 hvis0 B hBm

/-- Finite inner-loop termination bound: any trajectory of `IsImprovingFlip` transitions starting
from a binary sequence with binary `visited` set, initial counter `(traj 0).innerCount = 0`, and
continuation guard `(traj (t + 1)).innerCount ≤ innerThreshold` before each subsequent transition
satisfies `steps ≤ min (innerThreshold + 1) (2 ^ n)`. -/
theorem meritSearch_inner_loop_terminates {n k : ℕ} (c : Composition k) (innerThreshold : ℕ)
    (activatorThreshold : ℝ) (traj : ℕ → MeritSearchIterate n) (q : ℕ → ℕ) (bn : ℕ → ℤ)
    (steps : ℕ) (hinit_bin : IsBinarySeq (traj 0).currentSeq)
    (hinit_vis : ∀ B ∈ (traj 0).visited, IsBinarySeq B)
    (hinit_cnt : (traj 0).innerCount = 0)
    (hstep : ∀ t < steps, traj (t + 1) = meritSearchStep activatorThreshold (traj t) (q t) (bn t))
    (himp : ∀ t < steps, IsImprovingFlip k (traj t).visited (traj t).currentSeq (q t))
    (hguard : ∀ t, t + 1 < steps → (traj (t + 1)).innerCount ≤ innerThreshold) :
    steps ≤ min (innerThreshold + 1) (2 ^ n) := by
  rcases meritSearch_trajectory_bounds c activatorThreshold traj q bn steps hstep himp with
    ⟨_, hcard, _, _, _, hbin_vis⟩
  refine le_min ?_ ?_
  · rcases Nat.eq_zero_or_pos steps with rfl | hpos
    · omega
    · by_cases h1 : steps = 1
      · omega
      · have ht : steps - 2 + 1 < steps := by omega
        have hcnt_sub :
            (traj (steps - 2 + 1)).innerCount = (traj 0).innerCount + (steps - 2 + 1) :=
          (meritSearch_trajectory_bounds c activatorThreshold traj q bn (steps - 2 + 1)
            (fun t h ↦ hstep t (by omega)) (fun t h ↦ himp t (by omega))).1
        have hg := hguard (steps - 2) ht
        omega
  · have hle : (traj steps).visited.card ≤ 2 ^ n :=
      card_binarySeq_finset_le (traj steps).visited (hbin_vis hinit_bin hinit_vis)
    omega

/-! ### 3. Concrete Length-7 Intended-Domain Search Trajectory Witness -/

/-- The length-$7$ skew-symmetric Barker sequence $(1, 1, 1, -1, -1, 1, -1)$ of sidelobe energy
$3$ and Golay merit factor $49 / 6$. -/
def barkerSevenSeq : Fin 7 → ℤ :=
  ![1, 1, 1, -1, -1, 1, -1]

theorem barkerSevenSeq_def : barkerSevenSeq = ![1, 1, 1, -1, -1, 1, -1] := by
  rfl

/-- Starting skew-symmetric binary sequence $(1, -1, 1, -1, -1, -1, -1)$ of length $7$ and sidelobe
energy $11$, differing from `barkerSevenSeq` by flipping the symmetric pair $(1, 5)$. -/
def barkerSevenNeighbor : Fin 7 → ℤ :=
  flipSymmetricPair barkerSevenSeq 1

theorem barkerSevenNeighbor_def : barkerSevenNeighbor = flipSymmetricPair barkerSevenSeq 1 := by
  rfl

/-- Concrete initial search iterate at length $n = 7$ starting from `barkerSevenNeighbor`. -/
noncomputable def barkerSevenInitIterate : MeritSearchIterate 7 where
  bestPrev := 0
  bestCurr := 0
  bestNext := 0
  innerCount := 0
  outerCount := 0
  visited := {barkerSevenNeighbor}
  currentSeq := barkerSevenNeighbor
  currentEnergy := sidelobeEnergy barkerSevenNeighbor

/-- Concrete stepped search iterate obtained from `barkerSevenInitIterate` by flipping free
coordinate pair $q = 1$ with activator threshold $\mathbb{T}_a = 8$ and appended sign $b_7 = 1$. -/
noncomputable def barkerSevenNextIterate : MeritSearchIterate 7 :=
  meritSearchStep 8 barkerSevenInitIterate 1 1

/-- `barkerSevenSeq` is binary and skew-symmetric with sidelobe energy $3$ and Golay merit factor
$49 / 6$. -/
theorem isBinarySeq_and_skew_barkerSevenSeq :
    IsBinarySeq barkerSevenSeq ∧ IsSkewSymmetricSeq barkerSevenSeq ∧
      sidelobeEnergy barkerSevenSeq = 3 ∧ golayMeritFactor barkerSevenSeq = 49 / 6 := by
  have hbin : IsBinarySeq barkerSevenSeq := by
    rw [isBinarySeq_iff, barkerSevenSeq_def]
    intro i
    fin_cases i <;> decide
  have hskew : IsSkewSymmetricSeq barkerSevenSeq := by
    rw [isSkewSymmetricSeq_iff, barkerSevenSeq_def]
    refine ⟨⟨3, rfl⟩, fun i hi ↦ ?_⟩
    have hi3 : i ≤ 3 := by omega
    interval_cases i <;> revert hi <;> decide
  have hE : sidelobeEnergy barkerSevenSeq = 3 := by
    rw [sidelobeEnergy_def, aperiodicAutocorr_def, barkerSevenSeq_def]
    decide
  have hMF : golayMeritFactor barkerSevenSeq = 49 / 6 := by
    rw [golayMeritFactor_def, hE]
    norm_num
  exact ⟨hbin, hskew, hE, hMF⟩

/-- Flipping coordinate pair $q = 1$ ($1 \le 1 < 7 / 2$) on `barkerSevenInitIterate` is a genuine
improving flip reducing sidelobe energy from $11$ to $3$. -/
theorem isImprovingFlip_barkerSevenInitIterate :
    IsImprovingFlip 1 barkerSevenInitIterate.visited barkerSevenInitIterate.currentSeq 1 := by
  have hE_start : sidelobeEnergy barkerSevenNeighbor = 11 := by
    rw [barkerSevenNeighbor_def, flipSymmetricPair_def, barkerSevenSeq_def, sidelobeEnergy_def,
      aperiodicAutocorr_def]
    decide
  have hE_barker := isBinarySeq_and_skew_barkerSevenSeq.2.2.1
  change IsImprovingFlip 1 {barkerSevenNeighbor} barkerSevenNeighbor 1
  rw [isImprovingFlip_iff, barkerSevenNeighbor_def, flipSymmetricPair_flipSymmetricPair,
    ← barkerSevenNeighbor_def]
  refine ⟨le_rfl, by decide, ?_, ?_⟩
  · rw [Finset.mem_singleton]
    intro heq
    have hcon := congrArg sidelobeEnergy heq
    rw [hE_barker, hE_start] at hcon
    norm_num at hcon
  · rw [hE_barker, hE_start]
    norm_num

/-- Joint non-vacuity and soundness certification on `barkerSevenInitIterate` $\mapsto$
`barkerSevenNextIterate`: both iterates belong to the non-trivial prefix subclass
`compositionSkewClass 7 (Composition.single 1 _)`, the step activates $\mathbb{T}_a = 8 \le 49 / 6$,
and `bestCurr`, `bestNext`, and `bestPrev` all update to the exact Golay merit factors of lengths
$7$, $8$, and $6$. -/
theorem barkerSevenNextIterate_soundness :
    let c : Composition 1 := Composition.single 1 (by decide)
    barkerSevenInitIterate.currentSeq ∈ compositionSkewClass 7 c ∧
      barkerSevenNextIterate.currentSeq ∈ compositionSkewClass 7 c ∧
      barkerSevenNextIterate.bestCurr = 49 / 6 ∧
      barkerSevenNextIterate.bestNext = golayMeritFactor (appendBit barkerSevenSeq 1) ∧
      barkerSevenNextIterate.bestPrev = golayMeritFactor (dropLast barkerSevenSeq) ∧
      0 < barkerSevenNextIterate.bestNext ∧
      0 < barkerSevenNextIterate.bestPrev := by
  intro c
  rcases isBinarySeq_and_skew_barkerSevenSeq with ⟨hbin7, hskew7, _, hMF7⟩
  have hbin_nb : IsBinarySeq barkerSevenNeighbor :=
    isBinarySeq_flipSymmetricPair hbin7 1
  have hskew_nb : IsSkewSymmetricSeq barkerSevenNeighbor :=
    isSkewSymmetricSeq_flipSymmetricPair hskew7 (by decide : 1 < 7 / 2)
  have hmem_init : barkerSevenInitIterate.currentSeq ∈ compositionSkewClass 7 c := by
    change barkerSevenNeighbor ∈ compositionSkewClass 7 c
    rw [mem_compositionSkewClass_iff]
    refine ⟨1, Or.inl rfl, mem_skewRestrictionClass_iff.mpr ⟨?_, hskew_nb⟩⟩
    rw [mem_restrictionClass_iff]
    refine ⟨hbin_nb, fun i hi ↦ ?_⟩
    fin_cases i
    dsimp only
    rw [barkerSevenNeighbor_def, flipSymmetricPair_apply, barkerSevenSeq_def,
      compositionPrefix_apply]
    have hidx : ∀ j : Fin 1, (c.index j : ℕ) = 0 := fun j ↦ by
      have h1 := (c.index j).2
      have h2 : c.length ≤ 1 := c.length_le
      omega
    rw [hidx]
    decide +revert
  have hmem_next : barkerSevenNextIterate.currentSeq ∈ compositionSkewClass 7 c :=
    meritSearchStep_mem_compositionSkewClass c 8 barkerSevenInitIterate 1 hmem_init
      isImprovingFlip_barkerSevenInitIterate
  have hflip_eq : flipSymmetricPair barkerSevenInitIterate.currentSeq 1 = barkerSevenSeq := by
    change flipSymmetricPair (flipSymmetricPair barkerSevenSeq 1) 1 = barkerSevenSeq
    exact flipSymmetricPair_flipSymmetricPair barkerSevenSeq 1
  have hact : (8 : ℝ) ≤ golayMeritFactor barkerSevenSeq := by
    rw [hMF7]; norm_num
  have hcurr : barkerSevenNextIterate.bestCurr = 49 / 6 := by
    change (meritSearchStep 8 barkerSevenInitIterate 1 1).bestCurr = 49 / 6
    rw [meritSearchStep_bestCurr, hflip_eq, hMF7]
    change max (0 : ℝ) (49 / 6) = 49 / 6
    norm_num
  have hpos_next : 0 < golayMeritFactor (appendBit barkerSevenSeq 1) :=
    golayMeritFactor_pos_of_isBinarySeq (by decide)
      (isBinarySeq_appendBit hbin7 (Or.inl rfl))
  have hpos_prev : 0 < golayMeritFactor (dropLast barkerSevenSeq) :=
    golayMeritFactor_pos_of_isBinarySeq (by decide) (isBinarySeq_dropLast hbin7)
  have hnext : barkerSevenNextIterate.bestNext = golayMeritFactor (appendBit barkerSevenSeq 1) := by
    change (meritSearchStep 8 barkerSevenInitIterate 1 1).bestNext = _
    rw [meritSearchStep_bestNext_eq_golayMeritFactor 8 barkerSevenInitIterate (by decide)
      (Or.inl rfl) hbin_nb hskew_nb, hflip_eq, ite_eq_left_iff.mpr fun h ↦ absurd hact h]
    exact max_eq_right (le_of_lt hpos_next)
  have hdrop_eq : (fun i : Fin 6 ↦ barkerSevenSeq ⟨i.1, by omega⟩) = dropLast barkerSevenSeq := by
    ext i
    rw [dropLast_apply]
    rfl
  have hprev : barkerSevenNextIterate.bestPrev = golayMeritFactor (dropLast barkerSevenSeq) := by
    change (meritSearchStep 8 barkerSevenInitIterate 1 1).bestPrev = _
    rw [meritSearchStep_bestPrev_eq_golayMeritFactor (by decide) 8 barkerSevenInitIterate
      (by decide) 1 hbin_nb hskew_nb, hflip_eq, ite_eq_left_iff.mpr fun h ↦ absurd hact h,
      hdrop_eq]
    exact max_eq_right (le_of_lt hpos_prev)
  refine ⟨hmem_init, hmem_next, hcurr, hnext, hprev, ?_, ?_⟩
  · rwa [hnext]
  · rwa [hprev]

end Papers.arxiv_2206_12070
