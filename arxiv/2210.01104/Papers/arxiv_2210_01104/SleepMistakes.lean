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

public import Papers.arxiv_2210_01104.LocalBounds
public import Papers.arxiv_2210_01104.ProbTools
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analysis Constants, Round Locality, and Sleeping Mistakes (Claims 2.4 & 2.8)

Formalizes the analysis constants, graph neighborhood balls, round-`t` locality lemmas,
deterministic sleeping halving (Claim 2.8), and the sleeping mistake analysis (Claim 2.4) from
Section 2.4 of `arXiv:2210.01104` (`main.tex:415-482`):

* Concrete constants `deltaConst = 2⁻¹¹`, `heavyConst = 11`, `threshKConst = 220`.
* Graph neighborhood balls `ball1 G v` (`Γ¹(v)`) and `ball2 G v` (`Γ²(v)`),
  `exists_marked_relNbrs_iff`, and round-`t` locality under `spliceRoundOn`.
* **Claim 2.8 (`main.tex:480-482`)**: deterministic sleeping halving `p_{t+1}(v) ≤ p_t(v) / 2`.
* **Claim 2.4 (`clm:sleepMistakes`, `main.tex:437-438`)**: per-target mistake tail bound,
  per-round mistake probability `≤ δ^5`, per-target exponential MGF bound
  `𝔼[exp(R^{t''}(v)) | ℱ_{t''-1}] ≤ exp(δ / 4)`, `mistakeSupermartingale`, and total sleeping
  mistakes `Pr[|{s | IsMistakenRound s v}| ≥ δ T] ≤ exp(-(3 / 4) δ T)` independent of `V \ Γ(v)`.
-/

public section

namespace Papers.arxiv_2210_01104

open Finset

/-! ### 1. Analysis Constants and Elementary Numerical Bounds -/

/-- Small constant `δ = 2⁻¹¹ = 1 / 2048 < 0.001` used in the analysis (`main.tex:437,541`). -/
noncomputable def deltaConst : ℝ :=
  ((2 : ℝ)⁻¹) ^ 11

/-- Heavy threshold `C_δ = log₂(1 / δ) = 11` (`main.tex:424`). -/
noncomputable def heavyConst : ℝ :=
  11

/-- Additive sleep threshold `K = 20 * log₂(1 / δ) = 220` (`main.tex:441,444`). -/
def threshKConst : ℕ :=
  220

theorem deltaConst_eq : deltaConst = ((2 : ℝ)⁻¹) ^ 11 := by rfl

theorem heavyConst_eq : heavyConst = 11 := by rfl

theorem threshKConst_eq : threshKConst = 220 := by rfl

theorem deltaConst_pos : 0 < deltaConst := by
  rw [deltaConst_eq]; positivity

theorem exp_neg_heavyConst_le : Real.exp (-heavyConst) ≤ deltaConst / 4 := by
  rw [heavyConst_eq, deltaConst_eq, Real.exp_neg]
  have he : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (2 : ℝ) ^ 13 ≤ Real.exp 11 := by
    have h11 : Real.exp 11 = (Real.exp 1) ^ 11 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h11]
    calc (2 : ℝ) ^ 13 ≤ (5 / 2 : ℝ) ^ 11 := by norm_num
      _ ≤ (Real.exp 1) ^ 11 := pow_le_pow_left₀ (by norm_num) he 11
  calc (Real.exp 11)⁻¹ ≤ ((2 : ℝ) ^ 13)⁻¹ := inv_anti₀ (by positivity) hpow
    _ = ((2 : ℝ)⁻¹) ^ 11 / 4 := by norm_num

theorem four_rpow_neg_heavyConst_eq : (4 : ℝ) ^ (-heavyConst) = deltaConst ^ 2 := by
  rw [heavyConst_eq, deltaConst_eq]
  have h1 : (-11 : ℝ) = ((-11 : ℤ) : ℝ) := by norm_num
  rw [h1, Real.rpow_intCast]
  norm_num

theorem exp_neg_nat_le_inv_two_pow (n : ℕ) : Real.exp (-(n : ℝ)) ≤ ((2 : ℝ)⁻¹) ^ n := by
  have h : Real.exp (-(n : ℝ)) = (Real.exp (-1)) ^ n := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [h]
  simpa only [one_div] using pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_one_le_half n

theorem exp_neg_five_eighths_K_add_two_le :
    Real.exp (-(5 / 8 : ℝ) * (threshKConst : ℝ) + 2) ≤ deltaConst ^ 5 / 64 := by
  rw [threshKConst_eq, deltaConst_eq]
  have h1 : Real.exp (-(5 / 8 : ℝ) * (220 : ℕ) + 2) ≤ Real.exp (-(135 : ℕ)) := by
    apply Real.exp_le_exp.mpr
    norm_num
  refine h1.trans ((exp_neg_nat_le_inv_two_pow 135).trans ?_)
  have hle : ((2 : ℝ)⁻¹) ^ 135 ≤ ((2 : ℝ)⁻¹) ^ 61 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  refine hle.trans_eq ?_
  norm_num

/-- Geometric sum bound `∑ k ∈ Finset.Icc 1 n, exp (-k) ≤ 1` (since `exp (-1) ≤ 1 / 2`). -/
theorem sum_exp_neg_le_one (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, Real.exp (-(k : ℝ)) ≤ 1 := by
  have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, ((2 : ℝ)⁻¹) ^ k ≤ 1 - ((2 : ℝ)⁻¹) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hpow : ((2 : ℝ)⁻¹) ^ (m + 1) + ((2 : ℝ)⁻¹) ^ (m + 1) = ((2 : ℝ)⁻¹) ^ m := by
        rw [pow_succ]; ring
      linarith
  calc ∑ k ∈ Finset.Icc 1 n, Real.exp (-(k : ℝ))
      ≤ ∑ k ∈ Finset.Icc 1 n, ((2 : ℝ)⁻¹) ^ k :=
        Finset.sum_le_sum fun k _ => exp_neg_nat_le_inv_two_pow k
    _ ≤ 1 - ((2 : ℝ)⁻¹) ^ n := hgeom n
    _ ≤ 1 := by linarith [show (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ n by positivity]

/-- Geometric tail bound `∑ j ∈ Finset.Icc a b, exp (-4 * j) ≤ 2 * exp (-4 * a)`. -/
theorem sum_exp_neg_four_mul_le (a b : ℕ) :
    ∑ j ∈ Finset.Icc a b, Real.exp (-(4 : ℝ) * (j : ℝ)) ≤
      2 * Real.exp (-(4 : ℝ) * (a : ℝ)) := by
  by_cases hab : b < a
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · have hshift :
        ∑ j ∈ Finset.Icc a b, Real.exp (-(4 : ℝ) * (j : ℝ)) =
          Real.exp (-(4 : ℝ) * (a : ℝ)) *
            ∑ d ∈ Finset.range (b - a + 1), Real.exp (-(4 : ℝ) * (d : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun j => j - a) (fun d => a + d) ?_ ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro d hd; rw [Finset.mem_range] at hd; rw [Finset.mem_Icc]; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; omega
      · intro d _; omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        rw [← Real.exp_add]
        congr 1
        have hcast : ((j - a : ℕ) : ℝ) = (j : ℝ) - (a : ℝ) := Nat.cast_sub hj.1
        rw [hcast]; ring
    rw [hshift]
    have hsum : ∑ d ∈ Finset.range (b - a + 1), Real.exp (-(4 : ℝ) * (d : ℝ)) ≤ 2 := by
      have h0 : Finset.range (b - a + 1) = insert 0 (Finset.Icc 1 (b - a)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [h0, Finset.sum_insert (by simp)]
      simp only [Nat.cast_zero, mul_zero, Real.exp_zero]
      have htail : ∑ d ∈ Finset.Icc 1 (b - a), Real.exp (-(4 : ℝ) * (d : ℝ)) ≤
          ∑ d ∈ Finset.Icc 1 (b - a), Real.exp (-(d : ℝ)) :=
        Finset.sum_le_sum fun d _ => Real.exp_le_exp.mpr (by
          have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
          linarith)
      linarith [sum_exp_neg_le_one (b - a)]
    calc Real.exp (-(4 : ℝ) * (a : ℝ)) *
          ∑ d ∈ Finset.range (b - a + 1), Real.exp (-(4 : ℝ) * (d : ℝ))
        ≤ Real.exp (-(4 : ℝ) * (a : ℝ)) * 2 :=
          mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
      _ = 2 * Real.exp (-(4 : ℝ) * (a : ℝ)) := mul_comm _ _

/-- Convenience wrapper for `randVal_spliceRoundOn_ne` using a plain `Nat` inequality `s ≠ t + 1`.
-/
theorem randVal_spliceRoundOn_ne_nat {V : Type*} [DecidableEq V] {cfg : LocalConfig}
    (ρ : RandTape V cfg) (S : Finset V) {t : ℕ} (ht : t < cfg.rounds)
    (slice : RoundSlice V cfg) (u : V) {s : ℕ} (hne : s ≠ t + 1) :
    randVal (spliceRoundOn ρ S ⟨t, ht⟩ slice) u s = randVal ρ u s :=
  randVal_spliceRoundOn_ne ρ S ⟨t, ht⟩ slice u hne

/-- Convenience wrapper for `randVal_spliceRoundOn_eq` at round `t + 1`. -/
theorem randVal_spliceRoundOn_eq_nat {V : Type*} [DecidableEq V] {cfg : LocalConfig}
    (ρ : RandTape V cfg) (S : Finset V) {t : ℕ} (ht : t < cfg.rounds)
    (slice : RoundSlice V cfg) (u : V) :
    randVal (spliceRoundOn ρ S ⟨t, ht⟩ slice) u (t + 1) =
      if u ∈ S then (slice u).val else randVal ρ u (t + 1) :=
  randVal_spliceRoundOn_eq ρ S ⟨t, ht⟩ slice u

/-! ### 2. Neighborhood Balls, `exists_marked_relNbrs_iff`, and Round-`t` Locality -/

section BallsAndLocality

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Closed 1-hop ball `Γ¹(v) = {v} ∪ Γ(v)` (`main.tex:232`). -/
def ball1 (v : V) : Finset V :=
  insert v (G.neighborFinset v)

/-- Closed 2-hop ball `Γ²(v) = ⋃_{w ∈ Γ¹(v)} Γ¹(w)` (`main.tex:232`). -/
def ball2 (v : V) : Finset V :=
  (ball1 G v).biUnion (ball1 G)

theorem mem_ball1 {v w : V} : w ∈ ball1 G v ↔ w = v ∨ G.Adj v w := by
  simp [ball1, SimpleGraph.mem_neighborFinset]

theorem self_mem_ball1 (v : V) : v ∈ ball1 G v :=
  (mem_ball1 G).mpr (Or.inl rfl)

theorem neighborFinset_subset_ball1 (v : V) : G.neighborFinset v ⊆ ball1 G v :=
  Finset.subset_insert v _

theorem mem_ball2 {v u : V} : u ∈ ball2 G v ↔ ∃ w ∈ ball1 G v, u ∈ ball1 G w := by
  unfold ball2
  exact Finset.mem_biUnion

theorem ball1_subset_ball2 (v : V) : ball1 G v ⊆ ball2 G v := by
  intro w hw
  unfold ball2
  exact Finset.mem_biUnion.mpr ⟨v, self_mem_ball1 G v, hw⟩

theorem neighborFinset_subset_ball2 (v : V) : G.neighborFinset v ⊆ ball2 G v :=
  (neighborFinset_subset_ball1 G v).trans (ball1_subset_ball2 G v)

theorem ball1_subset_ball2_of_adj {v w : V} (hadj : G.Adj v w) : ball1 G w ⊆ ball2 G v := by
  intro u hu
  unfold ball2
  exact Finset.mem_biUnion.mpr ⟨w, (mem_ball1 G).mpr (Or.inr hadj), hu⟩

theorem neighborFinset_subset_ball2_of_adj {v w : V} (hadj : G.Adj v w) :
    G.neighborFinset w ⊆ ball2 G v :=
  (neighborFinset_subset_ball1 G w).trans (ball1_subset_ball2_of_adj G hadj)

omit [DecidableEq V] in
/-- Crucial equivalence: a neighbor in `N_t(v)` is marked in round `t` iff SOME graph neighbor
`w ∈ Γ(v)` is marked in round `t` (by `mem_relNbrs_of_isMarked` and
`relNbrs_subset_neighborFinset`). -/
theorem exists_marked_relNbrs_iff (cfg : LocalConfig) (ρ : RandTape V cfg) {t : ℕ}
    (ht1 : 1 ≤ t) (htT : t ≤ cfg.rounds) (v : V) :
    (∃ w ∈ (localState G cfg ρ (t - 1) v).relNbrs t, isMarked G cfg ρ t w = true) ↔
      ∃ w ∈ G.neighborFinset v, isMarked G cfg ρ t w = true := by
  constructor
  · rintro ⟨w, hw, hmk⟩
    exact ⟨w, relNbrs_subset_neighborFinset G cfg ρ (t - 1) v t hw, hmk⟩
  · rintro ⟨w, hw, hmk⟩
    have hadj := (G.mem_neighborFinset v w).mp hw
    exact ⟨w, mem_relNbrs_of_isMarked G cfg ρ ht1 htT hadj hmk (t - 1), hmk⟩

omit [DecidableEq V] in
/-- Clean characterization of `joinedInRound G cfg ρ t v = true` in terms of `G.neighborFinset v`.
-/
theorem joinedInRound_eq_true_iff (cfg : LocalConfig) (ρ : RandTape V cfg) {t : ℕ}
    (ht1 : 1 ≤ t) (htT : t ≤ cfg.rounds) (v : V) :
    joinedInRound G cfg ρ t v = true ↔
      isDeadAfterStep1 G cfg ρ t v = false ∧
        isSleeping G cfg ρ t v = false ∧
        isMarked G cfg ρ t v = true ∧
        ∀ w ∈ G.neighborFinset v, isMarked G cfg ρ t w = false := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  have hex := exists_marked_relNbrs_iff G cfg ρ ht1 htT v
  rw [Nat.add_sub_cancel] at hex
  rw [joinedInRound_eq, localState_succ]
  simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    isSleeping_eq, Nat.add_sub_cancel]
  rw [hex]
  simp only [not_exists, not_and]
  constructor
  · rintro ⟨⟨⟨hd, hs⟩, hmk⟩, hnbr⟩
    refine ⟨hd, hs, hmk, fun w hw => ?_⟩
    cases hm : isMarked G cfg ρ (k + 1) w
    · rfl
    · exact absurd hm (hnbr w hw)
  · rintro ⟨hd, hs, hmk, hnbr⟩
    exact ⟨⟨⟨hd, hs⟩, hmk⟩, fun w hw h => by rw [hnbr w hw] at h; cases h⟩

omit [DecidableEq V] in
/-- Clean update rule for `pShift` at round `t` (`1 ≤ t ≤ cfg.rounds`). -/
theorem pShift_round_eq (cfg : LocalConfig) (ρ : RandTape V cfg) {t : ℕ}
    (ht1 : 1 ≤ t) (htT : t ≤ cfg.rounds) (v : V) :
    (localState G cfg ρ t v).pShift =
      if isSleeping G cfg ρ t v = true then (localState G cfg ρ (t - 1) v).pShift + 1
      else if ∃ w ∈ G.neighborFinset v, isMarked G cfg ρ t w = true then
        (localState G cfg ρ (t - 1) v).pShift + 1
      else max ((localState G cfg ρ (t - 1) v).pShift - 1) 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  have hex := exists_marked_relNbrs_iff G cfg ρ ht1 htT v
  rw [Nat.add_sub_cancel] at hex
  rw [localState_succ]
  dsimp only
  simp only [isSleeping_eq, Nat.add_sub_cancel]
  cases hs : (localState G cfg ρ k v).sleeping (k + 1)
  · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, hex]
  · simp only [↓reduceIte]

omit [DecidableEq V] in
/-- Clean update rule for `dead` at round `t` (`1 ≤ t ≤ cfg.rounds`). -/
theorem dead_round_eq (cfg : LocalConfig) (ρ : RandTape V cfg) {t : ℕ} (ht1 : 1 ≤ t) (v : V) :
    (localState G cfg ρ t v).dead =
      (isDeadAfterStep1 G cfg ρ t v || joinedInRound G cfg ρ t v) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  rw [joinedInRound_eq, localState_succ]
  simp

omit [DecidableEq V] in
/-- **Claim 2.8 (`main.tex:480-482`)**: in any round `t` where `v` is sleeping, `pShift` increases
by 1, i.e., `p_{t+1}(v) = p_t(v) / 2` (or `0` if `v` dies). -/
theorem claim_2_8_sleeping_halving (cfg : LocalConfig) (ρ : RandTape V cfg) {t : ℕ}
    (ht1 : 1 ≤ t) (htT : t ≤ cfg.rounds) (v : V) (hslp : isSleeping G cfg ρ t v = true) :
    (localState G cfg ρ t v).pShift = (localState G cfg ρ (t - 1) v).pShift + 1 ∧
      effProb G cfg ρ (t + 1) v ≤ effProb G cfg ρ t v / 2 := by
  have hp : (localState G cfg ρ t v).pShift = (localState G cfg ρ (t - 1) v).pShift + 1 := by
    rw [pShift_round_eq G cfg ρ ht1 htT v]
    simp only [hslp, ↓reduceIte]
  refine ⟨hp, ?_⟩
  rw [effProb_eq_ite, effProb_eq_ite, Nat.add_sub_cancel, hp, dyadicProb_succ]
  cases hd : (localState G cfg ρ t v).dead with
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> linarith [dyadicProb_nonneg (localState G cfg ρ (t - 1) v).pShift]
  | false =>
    have hd0 : (localState G cfg ρ (t - 1) v).dead = false := by
      cases h : (localState G cfg ρ (t - 1) v).dead
      · rfl
      · exfalso
        have := dead_mono G cfg ρ (by omega : t - 1 ≤ t) h
        rw [hd] at this; cases this
    simp [hd0]

omit [DecidableEq V] in
/-- If `v` has a marked neighbor in round `t`, then `effProb (t + 1) v ≤ effProb t v / 2`. -/
theorem effProb_succ_le_half_of_marked_nbr (cfg : LocalConfig) (ρ : RandTape V cfg) {t : ℕ}
    (ht1 : 1 ≤ t) (htT : t ≤ cfg.rounds) (v : V)
    (hmk : ∃ w ∈ G.neighborFinset v, isMarked G cfg ρ t w = true) :
    effProb G cfg ρ (t + 1) v ≤ effProb G cfg ρ t v / 2 := by
  have hp : (localState G cfg ρ t v).pShift = (localState G cfg ρ (t - 1) v).pShift + 1 := by
    rw [pShift_round_eq G cfg ρ ht1 htT v]
    simp only [hmk, ↓reduceIte, ite_self]
  rw [effProb_eq_ite, effProb_eq_ite, Nat.add_sub_cancel, hp, dyadicProb_succ]
  cases hd : (localState G cfg ρ t v).dead with
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> linarith [dyadicProb_nonneg (localState G cfg ρ (t - 1) v).pShift]
  | false =>
    have hd0 : (localState G cfg ρ (t - 1) v).dead = false := by
      cases h : (localState G cfg ρ (t - 1) v).dead
      · rfl
      · exfalso
        have := dead_mono G cfg ρ (by omega : t - 1 ≤ t) h
        rw [hd] at this; cases this
    simp [hd0]

theorem isMarked_spliceRoundOn_iff (cfg : LocalConfig) (ρ : RandTape V cfg) (S : Finset V)
    {t : ℕ} (ht : t < cfg.rounds) (slice : RoundSlice V cfg) {u : V} (hu : u ∈ S) :
    isMarked G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) u = true ↔
      (localState G cfg ρ t u).dead = false ∧
        (slice u).val < 2 ^ (cfg.precBits - (localState G cfg ρ t u).pShift) := by
  have hprev : ∀ x s, 1 ≤ s → s ≤ t →
      randVal (spliceRoundOn ρ S ⟨t, ht⟩ slice) x s = randVal ρ x s := fun x s _ hs =>
    randVal_spliceRoundOn_ne_nat ρ S ht slice x (by omega)
  have hst := localState_eq_of_rand_agree G cfg hprev t le_rfl u
  rw [isMarked_eq_true_iff, Nat.add_sub_cancel, hst.1, hst.2.1, randVal_spliceRoundOn_eq_nat]
  simp [hu]

theorem prob_isMarked_spliceRoundOn (cfg : LocalConfig) (ρ : RandTape V cfg) (S : Finset V)
    {t : ℕ} (ht : t < cfg.rounds) {u : V} (hu : u ∈ S) :
    prob (roundSlicePMF V cfg)
      {slice | isMarked G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) u = true} =
      effProb G cfg ρ (t + 1) u := by
  have heq : {slice : RoundSlice V cfg |
        isMarked G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) u = true} =
      {slice : RoundSlice V cfg |
        slice u ∈ {x : Fin (2 ^ cfg.precBits) |
          (localState G cfg ρ t u).dead = false ∧
            x.val < 2 ^ (cfg.precBits - (localState G cfg ρ t u).pShift)}} := by
    ext slice
    exact isMarked_spliceRoundOn_iff G cfg ρ S ht slice hu
  rw [heq, prob_roundSlicePMF_eval, effProb_eq_ite, Nat.add_sub_cancel]
  cases hd : (localState G cfg ρ t u).dead with
  | true =>
    simp only [Bool.true_eq_false, false_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hemp : {x : Fin (2 ^ cfg.precBits) | False} = ∅ := rfl
    rw [hemp, prob_eq_toReal]
    simp
  | false =>
    simp only [true_and, Bool.not_false, ↓reduceIte]
    have hps : (localState G cfg ρ t u).pShift ≤ cfg.precBits := by
      have hb := (pShift_bounds G cfg ρ t u).2
      have hpb := cfg.precBits_eq
      omega
    exact prob_fin_lt_pow_sub hps

theorem ownSleeping_spliceRoundOn_eq_of_agree (cfg : LocalConfig) (ρ : RandTape V cfg)
    (S : Finset V) {t : ℕ} (ht : t < cfg.rounds) {v : V} {s₁ s₂ : RoundSlice V cfg}
    (hagree : ∀ u ∈ G.neighborFinset v, s₁ u = s₂ u) :
    ownSleeping G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₁) (t + 1) v =
      ownSleeping G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₂) (t + 1) v := by
  refine ownSleeping_eq_of_nbr_rand_agree G cfg (by omega) ht v ?_ ?_
  · intro u s _ hs
    rw [randVal_spliceRoundOn_ne_nat ρ S ht s₁ u (by omega),
      randVal_spliceRoundOn_ne_nat ρ S ht s₂ u (by omega)]
  · intro u hu
    rw [randVal_spliceRoundOn_eq_nat, randVal_spliceRoundOn_eq_nat, hagree u hu]

theorem ownSleeping_spliceRoundOn_false_mono (cfg : LocalConfig) (ρ : RandTape V cfg)
    (S : Finset V) {t : ℕ} (ht : t < cfg.rounds) {v : V} {s₁ s₂ : RoundSlice V cfg}
    (hle : ∀ u ∈ G.neighborFinset v, s₁ u ≤ s₂ u)
    (h1 : ownSleeping G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₁) (t + 1) v = false) :
    ownSleeping G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₂) (t + 1) v = false := by
  refine ownSleeping_false_mono_in_round G cfg (by omega) ht v ?_ ?_ h1
  · intro u s _ hs
    rw [randVal_spliceRoundOn_ne_nat ρ S ht s₁ u (by omega),
      randVal_spliceRoundOn_ne_nat ρ S ht s₂ u (by omega)]
  · intro u hu
    rw [randVal_spliceRoundOn_eq_nat, randVal_spliceRoundOn_eq_nat]
    split_ifs
    · exact hle u hu
    · exact le_rfl

theorem isSleeping_spliceRoundOn_iff (cfg : LocalConfig) (ρ : RandTape V cfg) (S : Finset V)
    {t : ℕ} (ht : t < cfg.rounds) (slice : RoundSlice V cfg) (v : V) :
    isSleeping G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v = true ↔
      PreSleeping G cfg ρ (t + 1) v ∨
        ownSleeping G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v = true := by
  have hprev : ∀ x s, 1 ≤ s → s ≤ t →
      randVal (spliceRoundOn ρ S ⟨t, ht⟩ slice) x s = randVal ρ x s := fun x s _ hs =>
    randVal_spliceRoundOn_ne_nat ρ S ht slice x (by omega)
  rw [isSleeping_iff_preSleeping_or_ownSleeping G cfg _ (by omega) ht v,
    preSleeping_iff_of_rand_agree G cfg (fun x s hs1 hs2 => hprev x s hs1 (by omega)) v]

theorem isSleeping_spliceRoundOn_eq_of_agree (cfg : LocalConfig) (ρ : RandTape V cfg)
    (S : Finset V) {t : ℕ} (ht : t < cfg.rounds) {v : V} {s₁ s₂ : RoundSlice V cfg}
    (hagree : ∀ u ∈ G.neighborFinset v, s₁ u = s₂ u) :
    isSleeping G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₁) (t + 1) v =
      isSleeping G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₂) (t + 1) v := by
  apply Bool.eq_iff_iff.mpr
  rw [isSleeping_spliceRoundOn_iff G cfg ρ S ht s₁ v,
    isSleeping_spliceRoundOn_iff G cfg ρ S ht s₂ v,
    ownSleeping_spliceRoundOn_eq_of_agree G cfg ρ S ht hagree]

omit [Fintype V] in
private theorem randVal_spliceRoundOn_prev_eq (cfg : LocalConfig) (ρ : RandTape V cfg)
    (S : Finset V) {t : ℕ} (ht : t < cfg.rounds) (s₁ s₂ : RoundSlice V cfg) :
    ∀ x s, 1 ≤ s → s ≤ t →
      randVal (spliceRoundOn ρ S ⟨t, ht⟩ s₁) x s =
        randVal (spliceRoundOn ρ S ⟨t, ht⟩ s₂) x s := fun x s _ hs => by
  rw [randVal_spliceRoundOn_ne_nat _ _ _ _ _ (by omega),
    randVal_spliceRoundOn_ne_nat _ _ _ _ _ (by omega)]

theorem joinedInRound_spliceRoundOn_eq_of_agree (cfg : LocalConfig) (ρ : RandTape V cfg)
    (S : Finset V) {t : ℕ} (ht : t < cfg.rounds) {w : V} {s₁ s₂ : RoundSlice V cfg}
    (hagree : ∀ u ∈ ball1 G w, s₁ u = s₂ u) :
    joinedInRound G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₁) (t + 1) w =
      joinedInRound G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₂) (t + 1) w := by
  have hst := localState_eq_of_rand_agree G cfg (randVal_spliceRoundOn_prev_eq cfg ρ S ht s₁ s₂)
  have hslp := isSleeping_spliceRoundOn_eq_of_agree G cfg ρ S ht
    (fun u hu => hagree u (neighborFinset_subset_ball1 G w hu))
  have hd1 : isDeadAfterStep1 G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₁) (t + 1) w =
      isDeadAfterStep1 G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₂) (t + 1) w := by
    apply Bool.eq_iff_iff.mpr
    simp only [isDeadAfterStep1_eq_true_iff, Nat.add_sub_cancel, (hst t le_rfl w).1]
    have hslp' : (localState G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₁) t w).sleeping (t + 1) =
        (localState G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₂) t w).sleeping (t + 1) := by
      simpa [isSleeping_eq] using hslp
    rw [hslp']
    refine or_congr_right (and_congr_right fun _ => exists_congr fun r =>
      and_congr_right fun hr => ?_)
    have hrle : r ≤ t := (Finset.mem_Icc.mp hr).2
    rw [(hst t le_rfl w).2.2.2.2.2 r hrle]
    refine exists_congr fun u => and_congr_right fun _ => ?_
    rw [joinedInRound_eq, joinedInRound_eq, (hst r hrle u).2.2.1 r hrle]
  have hmk : ∀ u ∈ ball1 G w, isMarked G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₁) (t + 1) u =
      isMarked G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₂) (t + 1) u := by
    intro u hu
    apply Bool.eq_iff_iff.mpr
    simp only [isMarked_eq_true_iff, Nat.add_sub_cancel, (hst t le_rfl u).1, (hst t le_rfl u).2.1,
      randVal_spliceRoundOn_eq_nat, hagree u hu]
  apply Bool.eq_iff_iff.mpr
  rw [joinedInRound_eq_true_iff G cfg _ (by omega) ht w,
    joinedInRound_eq_true_iff G cfg _ (by omega) ht w,
    hd1, hslp, hmk w (self_mem_ball1 G w)]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun u => imp_congr_right fun hu => ?_
  rw [hmk u (neighborFinset_subset_ball1 G w hu)]

theorem effProb_succ_spliceRoundOn_eq_of_agree (cfg : LocalConfig) (ρ : RandTape V cfg)
    (S : Finset V) {t : ℕ} (ht : t < cfg.rounds) {w : V} {s₁ s₂ : RoundSlice V cfg}
    (hagree : ∀ u ∈ ball1 G w, s₁ u = s₂ u) :
    effProb G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₁) (t + 2) w =
      effProb G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₂) (t + 2) w := by
  have hst := localState_eq_of_rand_agree G cfg (randVal_spliceRoundOn_prev_eq cfg ρ S ht s₁ s₂)
  have hslp := isSleeping_spliceRoundOn_eq_of_agree G cfg ρ S ht
    (fun u hu => hagree u (neighborFinset_subset_ball1 G w hu))
  have hj := joinedInRound_spliceRoundOn_eq_of_agree G cfg ρ S ht hagree
  have hd1 : isDeadAfterStep1 G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₁) (t + 1) w =
      isDeadAfterStep1 G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₂) (t + 1) w := by
    apply Bool.eq_iff_iff.mpr
    simp only [isDeadAfterStep1_eq_true_iff, Nat.add_sub_cancel, (hst t le_rfl w).1]
    have hslp' : (localState G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₁) t w).sleeping (t + 1) =
        (localState G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₂) t w).sleeping (t + 1) := by
      simpa [isSleeping_eq] using hslp
    rw [hslp']
    refine or_congr_right (and_congr_right fun _ => exists_congr fun r =>
      and_congr_right fun hr => ?_)
    have hrle : r ≤ t := (Finset.mem_Icc.mp hr).2
    rw [(hst t le_rfl w).2.2.2.2.2 r hrle]
    refine exists_congr fun u => and_congr_right fun _ => ?_
    rw [joinedInRound_eq, joinedInRound_eq, (hst r hrle u).2.2.1 r hrle]
  have hmk : ∀ u ∈ G.neighborFinset w, isMarked G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₁) (t + 1) u =
      isMarked G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₂) (t + 1) u := by
    intro u hu
    apply Bool.eq_iff_iff.mpr
    simp only [isMarked_eq_true_iff, Nat.add_sub_cancel, (hst t le_rfl u).1, (hst t le_rfl u).2.1,
      randVal_spliceRoundOn_eq_nat, hagree u (neighborFinset_subset_ball1 G w hu)]
  have hdead : (localState G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₁) (t + 1) w).dead =
      (localState G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₂) (t + 1) w).dead := by
    rw [dead_round_eq G cfg _ (by omega), dead_round_eq G cfg _ (by omega), hd1, hj]
  have hp : (localState G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₁) (t + 1) w).pShift =
      (localState G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₂) (t + 1) w).pShift := by
    rw [pShift_round_eq G cfg _ (by omega) ht w, pShift_round_eq G cfg _ (by omega) ht w]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, hslp, (hst t le_rfl w).2.1]
    have hex : (∃ u ∈ G.neighborFinset w,
        isMarked G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₁) (t + 1) u = true) ↔
        (∃ u ∈ G.neighborFinset w,
          isMarked G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₂) (t + 1) u = true) :=
      exists_congr fun u => and_congr_right fun hu => by rw [hmk u hu]
    by_cases hslp2 : isSleeping G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₂) (t + 1) w = true
    · simp only [hslp2, ↓reduceIte]
    · simp only [hslp2, hex]
  rw [effProb_eq_ite, effProb_eq_ite, show t + 2 - 1 = t + 1 by omega, hdead, hp]

theorem degSum_succ_spliceRoundOn_eq_of_agree (cfg : LocalConfig) (ρ : RandTape V cfg)
    (S : Finset V) {t : ℕ} (ht : t < cfg.rounds) {v : V} {s₁ s₂ : RoundSlice V cfg}
    (hagree : ∀ u ∈ ball2 G v, s₁ u = s₂ u) :
    degSum G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₁) (t + 2) v =
      degSum G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₂) (t + 2) v := by
  rw [degSum_eq_sum, degSum_eq_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  exact effProb_succ_spliceRoundOn_eq_of_agree G cfg ρ S ht
    (fun u hu => hagree u (ball1_subset_ball2_of_adj G ((G.mem_neighborFinset v w).mp hw) hu))

end BallsAndLocality

/-! ### 3. Sleeping Mistake Classification and Claim 2.4 (`clm:sleepMistakes`) -/

section SleepMistakes

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Set of rounds `s ∈ [t'', T]` put to sleep by `initRelNbrs` at target `t''`. -/
def initSleepSet (cfg : LocalConfig) (ρ : RandTape V cfg) (t'' : ℕ) (v : V) : Finset ℕ :=
  (Finset.Icc t'' cfg.rounds).filter fun s =>
    2 ^ (5 * (s - 1)) + cfg.threshK < (initRelNbrs G cfg ρ v t'').card ∨
      (s < 2 * t'' ∧ 2 ^ (5 * (t'' - 1)) + cfg.threshK < (initRelNbrs G cfg ρ v t'').card)

theorem mem_initSleepSet (cfg : LocalConfig) (ρ : RandTape V cfg) (t'' : ℕ) (v : V) (s : ℕ) :
    s ∈ initSleepSet G cfg ρ t'' v ↔
      t'' ≤ s ∧ s ≤ cfg.rounds ∧
        (2 ^ (5 * (s - 1)) + cfg.threshK < (initRelNbrs G cfg ρ v t'').card ∨
          (s < 2 * t'' ∧
            2 ^ (5 * (t'' - 1)) + cfg.threshK < (initRelNbrs G cfg ρ v t'').card)) := by
  unfold initSleepSet
  rw [Finset.mem_filter, Finset.mem_Icc (b := cfg.rounds), and_assoc]

/-- Set of rounds `s ∈ [t'', T]` covered by a Step-2 sleeping mistake at target `t''` (where some
past round `r ∈ [1, t'' - 1]` has `d_r(v) ≤ 2 ^ (3 * (t'' - r))` yet more than
`2 ^ (5 * (t'' - r)) + K` alive-at-`r-1` neighbors pass the round-`t''` dyadic test). -/
noncomputable def step2MistakeSet (cfg : LocalConfig) (ρ : RandTape V cfg) (t'' : ℕ) (v : V) :
    Finset ℕ := by
  classical
  exact (Finset.Icc t'' cfg.rounds).filter fun s =>
    ∃ r ∈ Finset.Icc 1 (t'' - 1),
      s ≤ t'' + (t'' - r) ∧
      degSum G cfg ρ r v ≤ (2 : ℝ) ^ (3 * (t'' - r)) ∧
      2 ^ (5 * (t'' - r)) + cfg.threshK <
        ((G.neighborFinset v).filter fun u =>
          (localState G cfg ρ (r - 1) u).dead = false ∧
            belowDyadic cfg (randVal ρ u t'') (localState G cfg ρ (r - 1) u).pShift
              (t'' - r) = true).card

theorem mem_step2MistakeSet (cfg : LocalConfig) (ρ : RandTape V cfg) (t'' : ℕ) (v : V) (s : ℕ) :
    s ∈ step2MistakeSet G cfg ρ t'' v ↔
      t'' ≤ s ∧ s ≤ cfg.rounds ∧
        ∃ r ∈ Finset.Icc 1 (t'' - 1),
          s ≤ t'' + (t'' - r) ∧
          degSum G cfg ρ r v ≤ (2 : ℝ) ^ (3 * (t'' - r)) ∧
          2 ^ (5 * (t'' - r)) + cfg.threshK <
            ((G.neighborFinset v).filter fun u =>
              (localState G cfg ρ (r - 1) u).dead = false ∧
                belowDyadic cfg (randVal ρ u t'') (localState G cfg ρ (r - 1) u).pShift
                  (t'' - r) = true).card := by
  unfold step2MistakeSet
  simp only [Finset.mem_filter]
  rw [Finset.mem_Icc (b := cfg.rounds), and_assoc]

/-- All mistaken sleeping rounds caused by target `t''`. -/
noncomputable def mistakeSleepSet (cfg : LocalConfig) (ρ : RandTape V cfg) (t'' : ℕ) (v : V) :
    Finset ℕ :=
  initSleepSet G cfg ρ t'' v ∪ step2MistakeSet G cfg ρ t'' v

theorem mistakeSleepSet_eq (cfg : LocalConfig) (ρ : RandTape V cfg) (t'' : ℕ) (v : V) :
    mistakeSleepSet G cfg ρ t'' v = initSleepSet G cfg ρ t'' v ∪ step2MistakeSet G cfg ρ t'' v :=
  by rfl

/-- Number `R^{t''}(v)` of mistaken sleeping rounds generated by target `t''` (`main.tex:448`). -/
noncomputable def sleepMistakeLen (cfg : LocalConfig) (ρ : RandTape V cfg) (t'' : ℕ) (v : V) : ℕ :=
  (mistakeSleepSet G cfg ρ t'' v).card

theorem sleepMistakeLen_eq (cfg : LocalConfig) (ρ : RandTape V cfg) (t'' : ℕ) (v : V) :
    sleepMistakeLen G cfg ρ t'' v = (mistakeSleepSet G cfg ρ t'' v).card := by rfl

/-- Round `s` is a sleeping mistake round for `v` (`main.tex:418-421`). -/
def IsMistakenRound (cfg : LocalConfig) (ρ : RandTape V cfg) (s : ℕ) (v : V) : Prop :=
  ∃ t'' ∈ Finset.Icc 1 s, s ∈ mistakeSleepSet G cfg ρ t'' v

theorem isMistakenRound_iff (cfg : LocalConfig) (ρ : RandTape V cfg) (s : ℕ) (v : V) :
    IsMistakenRound G cfg ρ s v ↔ ∃ t'' ∈ Finset.Icc 1 s, s ∈ mistakeSleepSet G cfg ρ t'' v :=
  by rfl

/-- Round `s` is intact for `v` (`main.tex:419`). -/
def IsIntactRound (cfg : LocalConfig) (ρ : RandTape V cfg) (s : ℕ) (v : V) : Prop :=
  ¬ IsMistakenRound G cfg ρ s v

/-- Non-mistaken sleeping witness for round `s`: there exist `t'' ∈ [1, s]` and `r ∈ [1, t'' - 1]`
with `s ≤ t'' + (t'' - r)` and `d_r(v) > 2 ^ (3 * (t'' - r))` (`main.tex:444,508`). -/
def HasNonMistakeSleepWitness (cfg : LocalConfig) (ρ : RandTape V cfg) (s : ℕ) (v : V) : Prop :=
  ∃ t'' ∈ Finset.Icc 1 s, ∃ r ∈ Finset.Icc 1 (t'' - 1),
    s ≤ t'' + (t'' - r) ∧ (2 : ℝ) ^ (3 * (t'' - r)) < degSum G cfg ρ r v

theorem hasNonMistakeSleepWitness_iff (cfg : LocalConfig) (ρ : RandTape V cfg) (s : ℕ) (v : V) :
    HasNonMistakeSleepWitness G cfg ρ s v ↔
      ∃ t'' ∈ Finset.Icc 1 s, ∃ r ∈ Finset.Icc 1 (t'' - 1),
        s ≤ t'' + (t'' - r) ∧ (2 : ℝ) ^ (3 * (t'' - r)) < degSum G cfg ρ r v := by rfl

/-- Every sleeping round `s ∈ [1, T]` is either a mistaken round or has a non-mistake high-degree
ancestor (`HasNonMistakeSleepWitness`). -/
theorem isSleeping_imp_mistaken_or_witness (cfg : LocalConfig) (ρ : RandTape V cfg) {s : ℕ}
    (hsT : s ≤ cfg.rounds) (v : V) (hslp : isSleeping G cfg ρ s v = true) :
    IsMistakenRound G cfg ρ s v ∨ HasNonMistakeSleepWitness G cfg ρ s v := by
  rw [isSleeping_eq, sleeping_eq_true_iff] at hslp
  rcases hslp with hinit | ⟨a, ha, t'', ht'', r, hsome, ht''s, hsle⟩
  · rw [initSleeping_eq_true_iff] at hinit
    obtain ⟨_, _, t'', ht'', hcond⟩ := hinit
    left
    refine ⟨t'', ht'', Finset.mem_union_left _ ?_⟩
    rw [mem_initSleepSet]
    exact ⟨(Finset.mem_Icc.mp ht'').2, hsT, hcond⟩
  · rw [Finset.mem_Icc] at ha ht''
    have ht''le : t'' ≤ s := ht''.2.trans (min_le_left _ _)
    rw [step2ForTarget_eq] at hsome
    split_ifs at hsome with hrange
    have hspec := refineStep2ForRound_some_spec cfg ρ _ _ hsome
    have hrm := mem_step2Range.mp hspec.1
    have hr1 : 1 ≤ r := hrm.1
    have hrt'' : r ≤ t'' - 1 := by omega
    by_cases hdeg : degSum G cfg ρ r v ≤ (2 : ℝ) ^ (3 * (t'' - r))
    · left
      refine ⟨t'', Finset.mem_Icc.mpr ⟨by omega, ht''le⟩, Finset.mem_union_right _ ?_⟩
      rw [mem_step2MistakeSet]
      refine ⟨ht''le, hsT, r, Finset.mem_Icc.mpr ⟨hr1, hrt''⟩, hsle, hdeg, ?_⟩
      have hsub_all :
          (refineStep2ForRound cfg ρ (fun j u => (localState G cfg ρ j u).dead)
            (fun j u => (localState G cfg ρ (j - 1) u).pShift) t'' (step2Range a t'')
            ((localState G cfg ρ (a - 1) v).relNbrs t'',
              (localState G cfg ρ (a - 1) v).stopped t'')).1 ⊆
          (G.neighborFinset v).filter fun u =>
            (localState G cfg ρ (r - 1) u).dead = false ∧
              belowDyadic cfg (randVal ρ u t'') (localState G cfg ρ (r - 1) u).pShift
                (t'' - r) = true := by
        have hgen : ∀ (rs : List ℕ) (cs : Finset V) (cst : Bool),
            cs ⊆ G.neighborFinset v →
            (refineStep2ForRound cfg ρ (fun j u => (localState G cfg ρ j u).dead)
              (fun j u => (localState G cfg ρ (j - 1) u).pShift) t'' rs (cs, cst)).2.2 =
              some r →
            (refineStep2ForRound cfg ρ (fun j u => (localState G cfg ρ j u).dead)
              (fun j u => (localState G cfg ρ (j - 1) u).pShift) t'' rs (cs, cst)).1 ⊆
            (G.neighborFinset v).filter fun u =>
              (localState G cfg ρ (r - 1) u).dead = false ∧
                belowDyadic cfg (randVal ρ u t'') (localState G cfg ρ (r - 1) u).pShift
                  (t'' - r) = true := by
          intro rs
          induction rs with
          | nil => intro cs cst _ h; rw [refineStep2ForRound_nil] at h; cases h
          | cons x rs ih =>
            intro cs cst hcs h
            rw [refineStep2ForRound_cons] at h ⊢
            cases cst with
            | true => simp at h
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
              split_ifs at h ⊢ with hcard
              · injection h with hxr
                subst hxr
                intro u hu
                rw [Finset.mem_filter] at hu ⊢
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hu
                refine ⟨hcs hu.1, ?_, hu.2.2⟩
                cases hd : (localState G cfg ρ (x - 1) u).dead
                · rfl
                · exfalso
                  have := dead_mono G cfg ρ (Nat.sub_le x 1) hd
                  rw [hu.2.1] at this; cases this
              · exact ih _ false ((Finset.filter_subset _ _).trans hcs) h
        exact hgen _ _ _ (relNbrs_subset_neighborFinset G cfg ρ (a - 1) v t'') hsome
      exact hspec.2.2.2.trans_le (Finset.card_le_card hsub_all)
    · right
      exact ⟨t'', Finset.mem_Icc.mpr ⟨by omega, ht''le⟩,
        r, Finset.mem_Icc.mpr ⟨hr1, hrt''⟩, hsle, lt_of_not_ge hdeg⟩

/-- `mistakeSleepSet t'' v` under `spliceRoundOn ρ S ⟨t'' - 1, _⟩ slice` depends only on
`slice|_{G.neighborFinset v}`. -/
theorem mistakeSleepSet_spliceRoundOn_eq_of_agree [DecidableEq V] (cfg : LocalConfig)
    (ρ : RandTape V cfg)
    (S : Finset V) {t : ℕ} (ht : t < cfg.rounds) {v : V} {s₁ s₂ : RoundSlice V cfg}
    (hagree : ∀ u ∈ G.neighborFinset v, s₁ u = s₂ u) :
    mistakeSleepSet G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₁) (t + 1) v =
      mistakeSleepSet G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₂) (t + 1) v := by
  have hprev := randVal_spliceRoundOn_prev_eq cfg ρ S ht s₁ s₂
  have hst := localState_eq_of_rand_agree G cfg hprev
  have hinit : initRelNbrs G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₁) v (t + 1) =
      initRelNbrs G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₂) v (t + 1) := by
    ext u
    simp only [mem_initRelNbrs]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hadj => ?_
    rw [randVal_spliceRoundOn_eq_nat, randVal_spliceRoundOn_eq_nat,
      hagree u ((G.mem_neighborFinset v u).mpr hadj)]
  unfold mistakeSleepSet
  congr 1
  · ext s; simp only [mem_initSleepSet, hinit]
  · ext s
    simp only [mem_step2MistakeSet]
    refine and_congr_right fun _ => and_congr_right fun _ =>
      exists_congr fun r => and_congr_right fun hr => ?_
    rw [Finset.mem_Icc] at hr
    have hdeg : degSum G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₁) r v =
        degSum G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₂) r v :=
      degSum_eq_of_rand_agree G cfg (fun x a ha1 ha2 => hprev x a ha1 (by omega)) v
    have hfilt :
        ((G.neighborFinset v).filter fun u =>
          (localState G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₁) (r - 1) u).dead = false ∧
            belowDyadic cfg (randVal (spliceRoundOn ρ S ⟨t, ht⟩ s₁) u (t + 1))
              (localState G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₁) (r - 1) u).pShift
              (t + 1 - r) = true) =
        ((G.neighborFinset v).filter fun u =>
          (localState G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₂) (r - 1) u).dead = false ∧
            belowDyadic cfg (randVal (spliceRoundOn ρ S ⟨t, ht⟩ s₂) u (t + 1))
              (localState G cfg (spliceRoundOn ρ S ⟨t, ht⟩ s₂) (r - 1) u).pShift
              (t + 1 - r) = true) := by
      refine Finset.filter_congr fun u hu => ?_
      rw [(hst (r - 1) (by omega) u).1, (hst (r - 1) (by omega) u).2.1,
        randVal_spliceRoundOn_eq_nat, randVal_spliceRoundOn_eq_nat, hagree u hu]
    rw [hdeg, hfilt]

/-- `mistakeSleepSet t'' v` depends only on rounds `1 .. t''`. -/
theorem mistakeSleepSet_eq_of_rand_agree (cfg : LocalConfig) {ρ₁ ρ₂ : RandTape V cfg} {t'' : ℕ}
    (hagree : ∀ u s, 1 ≤ s → s ≤ t'' → randVal ρ₁ u s = randVal ρ₂ u s) (v : V) :
    mistakeSleepSet G cfg ρ₁ t'' v = mistakeSleepSet G cfg ρ₂ t'' v := by
  have hst := localState_eq_of_rand_agree G cfg hagree
  have hinit : initRelNbrs G cfg ρ₁ v t'' = initRelNbrs G cfg ρ₂ v t'' := by
    simpa [localState_zero_relNbrs] using (hst 0 (Nat.zero_le t'') v).2.2.2.2.2 t'' le_rfl
  unfold mistakeSleepSet
  congr 1
  · ext s; simp only [mem_initSleepSet, hinit]
  · ext s
    simp only [mem_step2MistakeSet]
    refine and_congr_right fun _ => and_congr_right fun _ =>
      exists_congr fun r => and_congr_right fun hr => ?_
    rw [Finset.mem_Icc] at hr
    have hdeg : degSum G cfg ρ₁ r v = degSum G cfg ρ₂ r v :=
      degSum_eq_of_rand_agree G cfg (fun u a ha1 ha2 => hagree u a ha1 (by omega)) v
    have hfilt :
        ((G.neighborFinset v).filter fun u =>
          (localState G cfg ρ₁ (r - 1) u).dead = false ∧
            belowDyadic cfg (randVal ρ₁ u t'') (localState G cfg ρ₁ (r - 1) u).pShift
              (t'' - r) = true) =
        ((G.neighborFinset v).filter fun u =>
          (localState G cfg ρ₂ (r - 1) u).dead = false ∧
            belowDyadic cfg (randVal ρ₂ u t'') (localState G cfg ρ₂ (r - 1) u).pShift
              (t'' - r) = true) := by
      refine Finset.filter_congr fun u _ => ?_
      rw [(hst (r - 1) (by omega) u).1, (hst (r - 1) (by omega) u).2.1,
        hagree u t'' (by omega) le_rfl]
    rw [hdeg, hfilt]

/-- Helper Chernoff bound for `|{u ∈ U | P u (slice u)}| > 2 ^ (5 * m) + K` with `K ≥ 220`. -/
private theorem chernoff_dyadic_tail [DecidableEq V] (cfg : LocalConfig)
    (hK : threshKConst ≤ cfg.threshK)
    (U : Finset V) (P : V → Fin (2 ^ cfg.precBits) → Prop) [∀ u, DecidablePred (P u)]
    (m : ℕ)
    (hmean : ∑ u ∈ U,
      prob (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ cfg.precBits))) {x | P u x} ≤
      if m = 0 then (1 / 2 : ℝ) else (2 : ℝ) ^ (4 * m)) :
    prob (roundSlicePMF V cfg)
      {s | 2 ^ (5 * m) + cfg.threshK < (U.filter fun u => P u (s u)).card} ≤
      Real.exp (-(5 / 8 : ℝ) * (threshKConst : ℝ) - (4 : ℝ) * (m : ℝ)) := by
  have hsub : {s : RoundSlice V cfg |
        2 ^ (5 * m) + cfg.threshK < (U.filter fun u => P u (s u)).card} ⊆
      {s : RoundSlice V cfg |
        ((2 ^ (5 * m) + cfg.threshK : ℕ) : ℝ) ≤ ((U.filter fun u => P u (s u)).card : ℝ)} :=
    fun s hs => by exact_mod_cast Nat.le_of_lt hs
  refine (prob_mono _ hsub).trans ?_
  have hch := chernoff_roundSlicePMF_card_ge U P (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    ((2 ^ (5 * m) + cfg.threshK : ℕ) : ℝ)
  refine hch.trans (Real.exp_le_exp.mpr ?_)
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hlog : (5 / 8 : ℝ) < Real.log 2 := five_eighths_lt_log_two
  have hKcast : (threshKConst : ℝ) ≤ (cfg.threshK : ℝ) := Nat.cast_le.mpr hK
  have hterm1 : -Real.log 2 * ((2 ^ (5 * m) + cfg.threshK : ℕ) : ℝ) ≤
      -(5 / 8 : ℝ) * ((2 : ℝ) ^ (5 * m) + (threshKConst : ℝ)) := by
    have h1 : (5 / 8 : ℝ) * ((2 : ℝ) ^ (5 * m) + (threshKConst : ℝ)) ≤
        Real.log 2 * ((2 ^ (5 * m) + cfg.threshK : ℕ) : ℝ) := by
      push_cast
      have hsum_le : (2 : ℝ) ^ (5 * m) + (threshKConst : ℝ) ≤
          (2 : ℝ) ^ (5 * m) + (cfg.threshK : ℝ) := by linarith
      calc (5 / 8 : ℝ) * ((2 : ℝ) ^ (5 * m) + (threshKConst : ℝ))
          ≤ (5 / 8 : ℝ) * ((2 : ℝ) ^ (5 * m) + (cfg.threshK : ℝ)) := by nlinarith
        _ ≤ Real.log 2 * ((2 : ℝ) ^ (5 * m) + (cfg.threshK : ℝ)) := by
            have : (0 : ℝ) ≤ (2 : ℝ) ^ (5 * m) + (cfg.threshK : ℝ) := by positivity
            nlinarith
    linarith
  cases m with
  | zero =>
    simp only [pow_zero, ↓reduceIte, Nat.cast_zero, mul_zero, sub_zero] at hmean hterm1 ⊢
    linarith
  | succ m' =>
    have hne : m' + 1 ≠ 0 := Nat.succ_ne_zero m'
    simp only [hne, ↓reduceIte] at hmean
    have hpow2 : 2 * (2 : ℝ) ^ (4 * (m' + 1)) ≤ (2 : ℝ) ^ (5 * (m' + 1)) := by
      have : (2 : ℝ) ^ (5 * (m' + 1)) = (2 : ℝ) ^ (m' + 1) * (2 : ℝ) ^ (4 * (m' + 1)) := by
        rw [← pow_add]; congr 1; omega
      rw [this]
      have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ (m' + 1) := by
        have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (m' + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        simpa using this
      exact mul_le_mul_of_nonneg_right h2m (by positivity)
    have h16 : (16 : ℝ) * ((m' + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (4 * (m' + 1)) := by
      have hnat : ∀ n : ℕ, 16 * (n + 1) ≤ 2 ^ (4 * (n + 1)) := by
        intro n
        induction n with
        | zero => decide
        | succ k ih =>
          have hstep : 2 ^ (4 * (k + 2)) = 16 * 2 ^ (4 * (k + 1)) := by
            rw [show 4 * (k + 2) = 4 + 4 * (k + 1) by omega, pow_add]; norm_num
          have hlin : 16 * (k + 2) ≤ 16 * (16 * (k + 1)) := by omega
          calc 16 * (k + 2) ≤ 16 * (16 * (k + 1)) := hlin
            _ ≤ 16 * 2 ^ (4 * (k + 1)) := Nat.mul_le_mul_left 16 ih
            _ = 2 ^ (4 * (k + 2)) := hstep.symm
      exact_mod_cast hnat m'
    linarith

/-- Per-target tail bound for `sleepMistakeLen G cfg ρ (t + 1) v` given rounds `< t + 1`:
for any `S ⊇ G.neighborFinset v`, `t < cfg.rounds`, and `k ≥ 1`,
`Pr[R^{t+1}(v) ≥ k | ℱ_t] ≤ (δ^5 / 16) * exp (-2 * k)`. -/
theorem prob_sleepMistakeLen_ge [DecidableEq V] (cfg : LocalConfig)
    (hΔ : ∀ v, G.degree v ≤ cfg.maxDeg) (hK : threshKConst ≤ cfg.threshK)
    (ρ : RandTape V cfg) (S : Finset V) {t : ℕ} (ht : t < cfg.rounds) {v : V}
    (hS : G.neighborFinset v ⊆ S) {k : ℕ} (hk : 1 ≤ k) :
    prob (roundSlicePMF V cfg)
      {slice | k ≤ sleepMistakeLen G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v} ≤
      (deltaConst ^ 5 / 16) * Real.exp (-(2 : ℝ) * (k : ℝ)) := by
  have hprev : ∀ slice x s, 1 ≤ s → s ≤ t →
      randVal (spliceRoundOn ρ S ⟨t, ht⟩ slice) x s = randVal ρ x s := fun slice x s _ hs =>
    randVal_spliceRoundOn_ne_nat ρ S ht slice x (by omega)
  let initEv : Set (RoundSlice V cfg) :=
    {slice | 2 ^ (5 * max t (k - 1)) + cfg.threshK <
      (initRelNbrs G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) v (t + 1)).card}
  let step2Ev (r : ℕ) : Set (RoundSlice V cfg) :=
    {slice | degSum G cfg ρ r v ≤ (2 : ℝ) ^ (3 * (t + 1 - r)) ∧
      2 ^ (5 * (t + 1 - r)) + cfg.threshK <
        ((G.neighborFinset v).filter fun u =>
          (localState G cfg ρ (r - 1) u).dead = false ∧
            belowDyadic cfg (slice u).val (localState G cfg ρ (r - 1) u).pShift
              (t + 1 - r) = true).card}
  have hcover :
      {slice : RoundSlice V cfg |
        k ≤ sleepMistakeLen G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v} ⊆
      initEv ∪ ⋃ r ∈ (Finset.Icc 1 t).filter (fun r => k - 1 ≤ t + 1 - r), step2Ev r := by
    intro slice hcard
    dsimp only [Set.mem_ofPred_eq] at hcard
    unfold sleepMistakeLen mistakeSleepSet at hcard
    have hex_s : ∃ s ∈ initSleepSet G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v ∪
        step2MistakeSet G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v,
        t + k ≤ s := by
      by_contra hall
      push Not at hall
      have hsub : initSleepSet G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v ∪
          step2MistakeSet G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v ⊆
          Finset.Icc (t + 1) (t + k - 1) := by
        intro s hs
        have hge : t + 1 ≤ s := by
          rcases Finset.mem_union.mp hs with h1 | h2
          · exact ((mem_initSleepSet G cfg _ _ _ _).mp h1).1
          · exact ((mem_step2MistakeSet G cfg _ _ _ _).mp h2).1
        have hlt : s < t + k := hall s hs
        rw [Finset.mem_Icc]; omega
      have hcard_Icc : (Finset.Icc (t + 1) (t + k - 1)).card = k - 1 := by
        rw [Nat.card_Icc]; omega
      have hc := (Finset.card_le_card hsub).trans_eq hcard_Icc
      omega
    obtain ⟨s, hs, hsk⟩ := hex_s
    rcases Finset.mem_union.mp hs with hinit | hst2
    · left
      rw [mem_initSleepSet] at hinit
      dsimp only [initEv, Set.mem_ofPred_eq]
      rcases hinit.2.2 with hbig | ⟨hslt, hbig⟩
      · have hm : max t (k - 1) ≤ s - 1 := by omega
        exact (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (by omega)) _).trans_lt hbig
      · have hm : max t (k - 1) = t := by omega
        rw [hm]
        simpa using hbig
    · right
      rw [mem_step2MistakeSet] at hst2
      obtain ⟨_, _, r, hr, hsle, hdeg, hcnt⟩ := hst2
      rw [Finset.mem_Icc] at hr
      rw [Set.mem_iUnion₂]
      refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr.1, by omega⟩, by omega⟩, ?_⟩
      have hst_r := localState_eq_of_rand_agree G cfg (hprev slice)
      have hdeg' : degSum G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) r v = degSum G cfg ρ r v :=
        degSum_eq_of_rand_agree G cfg (fun x a ha1 ha2 => hprev slice x a ha1 (by omega)) v
      rw [hdeg'] at hdeg
      refine ⟨hdeg, ?_⟩
      have hfilt_eq :
          ((G.neighborFinset v).filter fun u =>
            (localState G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (r - 1) u).dead = false ∧
              belowDyadic cfg (randVal (spliceRoundOn ρ S ⟨t, ht⟩ slice) u (t + 1))
                (localState G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (r - 1) u).pShift
                (t + 1 - r) = true) =
          ((G.neighborFinset v).filter fun u =>
            (localState G cfg ρ (r - 1) u).dead = false ∧
              belowDyadic cfg (slice u).val (localState G cfg ρ (r - 1) u).pShift
                (t + 1 - r) = true) := by
        refine Finset.filter_congr fun u hu => ?_
        rw [(hst_r (r - 1) (by omega) u).1, (hst_r (r - 1) (by omega) u).2.1,
          randVal_spliceRoundOn_eq_nat]
        simp only [hS hu, ↓reduceIte]
      rwa [hfilt_eq] at hcnt
  have hinit_prob : prob (roundSlicePMF V cfg) initEv ≤
      Real.exp (-(5 / 8 : ℝ) * (threshKConst : ℝ) + 2) * Real.exp (-(2 : ℝ) * (k : ℝ)) := by
    let m := max t (k - 1)
    let P : V → Fin (2 ^ cfg.precBits) → Prop := fun _ x =>
      x.val < 2 ^ (cfg.precBits - cfg.initShift + t)
    have hset : initEv = {s : RoundSlice V cfg |
        2 ^ (5 * m) + cfg.threshK < ((G.neighborFinset v).filter fun u => P u (s u)).card} := by
      ext slice
      dsimp only [initEv, Set.mem_ofPred_eq, m]
      have hcard_eq : (initRelNbrs G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) v (t + 1)).card =
          ((G.neighborFinset v).filter fun u => P u (slice u)).card := by
        congr 1
        ext u
        rw [mem_initRelNbrs, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        have ht1 : 1 ≤ t + 1 := by omega
        have htT : t + 1 ≤ cfg.rounds := by omega
        simp only [ht1, htT, true_and, Nat.add_sub_cancel]
        refine and_congr_right fun hadj => ?_
        rw [randVal_spliceRoundOn_eq_nat]
        simp only [hS ((G.mem_neighborFinset v u).mpr hadj), ↓reduceIte, P]
      rw [hcard_eq]
    rw [hset]
    have hmean : ∑ u ∈ G.neighborFinset v,
        prob (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ cfg.precBits))) {x | P u x} ≤
        if m = 0 then (1 / 2 : ℝ) else (2 : ℝ) ^ (4 * m) := by
      have hle_each : ∀ u ∈ G.neighborFinset v,
          prob (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ cfg.precBits))) {x | P u x} ≤
            dyadicProb cfg.initShift * (2 : ℝ) ^ t := fun u _ =>
        prob_fin_lt_pow_sub_add_le cfg.initShift_le_precBits
      have hsum_le : ∑ u ∈ G.neighborFinset v,
          prob (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ cfg.precBits))) {x | P u x} ≤
          (1 / 2 : ℝ) * (2 : ℝ) ^ t := by
        calc ∑ u ∈ G.neighborFinset v,
              prob (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ cfg.precBits))) {x | P u x}
            ≤ ∑ _u ∈ G.neighborFinset v, dyadicProb cfg.initShift * (2 : ℝ) ^ t :=
              Finset.sum_le_sum hle_each
          _ = ((G.neighborFinset v).card : ℝ) * (dyadicProb cfg.initShift * (2 : ℝ) ^ t) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (cfg.maxDeg : ℝ) * (dyadicProb cfg.initShift * (2 : ℝ) ^ t) := by
              rw [G.card_neighborFinset_eq_degree]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hΔ v)
                (mul_nonneg (dyadicProb_nonneg _) (by positivity))
          _ = ((cfg.maxDeg : ℝ) * ((2 : ℝ)⁻¹) ^ cfg.initShift) * (2 : ℝ) ^ t := by
              rw [dyadicProb_eq]; ring
          _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ t :=
              mul_le_mul_of_nonneg_right cfg.maxDeg_mul_inv_two_pow_initShift_le (by positivity)
      refine hsum_le.trans ?_
      split_ifs with hm0
      · have ht0 : t = 0 := by omega
        subst ht0; norm_num
      · have htm : t ≤ 4 * m := by omega
        calc (1 / 2 : ℝ) * (2 : ℝ) ^ t ≤ 1 * (2 : ℝ) ^ t := by
              linarith [show (0 : ℝ) < (2 : ℝ) ^ t by positivity]
          _ = (2 : ℝ) ^ t := one_mul _
          _ ≤ (2 : ℝ) ^ (4 * m) := pow_le_pow_right₀ (by norm_num) htm
    refine (chernoff_dyadic_tail cfg hK (G.neighborFinset v) P m hmean).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hmk : (k : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (show k ≤ m + 1 by omega)
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hstep2_prob : ∀ r ∈ (Finset.Icc 1 t).filter (fun r => k - 1 ≤ t + 1 - r),
      prob (roundSlicePMF V cfg) (step2Ev r) ≤
        Real.exp (-(5 / 8 : ℝ) * (threshKConst : ℝ)) *
          Real.exp (-(4 : ℝ) * ((t + 1 - r : ℕ) : ℝ)) := by
    intro r hr
    rw [Finset.mem_filter, Finset.mem_Icc] at hr
    by_cases hdeg : degSum G cfg ρ r v ≤ (2 : ℝ) ^ (3 * (t + 1 - r))
    · let j := t + 1 - r
      let P : V → Fin (2 ^ cfg.precBits) → Prop := fun u x =>
        (localState G cfg ρ (r - 1) u).dead = false ∧
          belowDyadic cfg x.val (localState G cfg ρ (r - 1) u).pShift j = true
      have hset : step2Ev r = {s : RoundSlice V cfg |
          2 ^ (5 * j) + cfg.threshK < ((G.neighborFinset v).filter fun u => P u (s u)).card} := by
        ext slice; simp [step2Ev, hdeg, P, j]
      rw [hset]
      have hjne : j ≠ 0 := by omega
      have hmean : ∑ u ∈ G.neighborFinset v,
          prob (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ cfg.precBits))) {x | P u x} ≤
          if j = 0 then (1 / 2 : ℝ) else (2 : ℝ) ^ (4 * j) := by
        simp only [hjne, ↓reduceIte]
        have hle_u : ∀ u ∈ G.neighborFinset v,
            prob (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ cfg.precBits))) {x | P u x} ≤
              effProb G cfg ρ r u * (2 : ℝ) ^ j := by
          intro u _
          rw [effProb_eq_ite]
          cases hd : (localState G cfg ρ (r - 1) u).dead with
          | true =>
            have hemp : {x : Fin (2 ^ cfg.precBits) | P u x} = ∅ := by
              ext x; simp [P, hd]
            rw [hemp, prob_eq_toReal]; simp
          | false =>
            simp only [Bool.not_false, ↓reduceIte]
            have hsub : {x : Fin (2 ^ cfg.precBits) | P u x} ⊆
                {x : Fin (2 ^ cfg.precBits) |
                  x.val < 2 ^ (cfg.precBits - (localState G cfg ρ (r - 1) u).pShift + j)} :=
              fun x hx => (belowDyadic_eq_true_iff _ _ _ _).mp hx.2
            refine (prob_mono _ hsub).trans (prob_fin_lt_pow_sub_add_le ?_)
            have hb := (pShift_bounds G cfg ρ (r - 1) u).2
            have hpb := cfg.precBits_eq
            omega
        calc ∑ u ∈ G.neighborFinset v,
              prob (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ cfg.precBits))) {x | P u x}
            ≤ ∑ u ∈ G.neighborFinset v, effProb G cfg ρ r u * (2 : ℝ) ^ j :=
              Finset.sum_le_sum hle_u
          _ = degSum G cfg ρ r v * (2 : ℝ) ^ j := by rw [← Finset.sum_mul, degSum_eq_sum]
          _ ≤ (2 : ℝ) ^ (3 * j) * (2 : ℝ) ^ j :=
              mul_le_mul_of_nonneg_right hdeg (by positivity)
          _ = (2 : ℝ) ^ (4 * j) := by rw [← pow_add]; congr 1; omega
      refine (chernoff_dyadic_tail cfg hK (G.neighborFinset v) P j hmean).trans_eq ?_
      rw [← Real.exp_add]; congr 1; ring
    · have hemp : step2Ev r = ∅ := by ext slice; simp [step2Ev, hdeg]
      rw [hemp, prob_eq_toReal]
      simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
      positivity
  have hsum2 :
      ∑ r ∈ (Finset.Icc 1 t).filter (fun r => k - 1 ≤ t + 1 - r),
        prob (roundSlicePMF V cfg) (step2Ev r) ≤
      2 * Real.exp (-(5 / 8 : ℝ) * (threshKConst : ℝ)) *
        Real.exp (-(2 : ℝ) * (k : ℝ)) := by
    calc ∑ r ∈ (Finset.Icc 1 t).filter (fun r => k - 1 ≤ t + 1 - r),
          prob (roundSlicePMF V cfg) (step2Ev r)
        ≤ ∑ r ∈ (Finset.Icc 1 t).filter (fun r => k - 1 ≤ t + 1 - r),
            Real.exp (-(5 / 8 : ℝ) * (threshKConst : ℝ)) *
              Real.exp (-(4 : ℝ) * ((t + 1 - r : ℕ) : ℝ)) :=
          Finset.sum_le_sum hstep2_prob
      _ = Real.exp (-(5 / 8 : ℝ) * (threshKConst : ℝ)) *
            ∑ r ∈ (Finset.Icc 1 t).filter (fun r => k - 1 ≤ t + 1 - r),
              Real.exp (-(4 : ℝ) * ((t + 1 - r : ℕ) : ℝ)) := by rw [← Finset.mul_sum]
      _ ≤ Real.exp (-(5 / 8 : ℝ) * (threshKConst : ℝ)) *
            ∑ j ∈ Finset.Icc (max 1 (k - 1)) t, Real.exp (-(4 : ℝ) * (j : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have hbij :
              ∑ r ∈ (Finset.Icc 1 t).filter (fun r => k - 1 ≤ t + 1 - r),
                Real.exp (-(4 : ℝ) * ((t + 1 - r : ℕ) : ℝ)) =
              ∑ j ∈ Finset.Icc (max 1 (k - 1)) t, Real.exp (-(4 : ℝ) * (j : ℝ)) := by
            refine Finset.sum_nbij' (fun r => t + 1 - r) (fun j => t + 1 - j) ?_ ?_ ?_ ?_ ?_
            · intro r hr; rw [Finset.mem_filter, Finset.mem_Icc] at hr; rw [Finset.mem_Icc]; omega
            · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_filter, Finset.mem_Icc]; omega
            · intro r hr; rw [Finset.mem_filter, Finset.mem_Icc] at hr; omega
            · intro j hj; rw [Finset.mem_Icc] at hj; omega
            · intro _ _; rfl
          exact le_of_eq hbij
      _ ≤ Real.exp (-(5 / 8 : ℝ) * (threshKConst : ℝ)) *
            (2 * Real.exp (-(4 : ℝ) * ((max 1 (k - 1) : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_exp_neg_four_mul_le _ _) (Real.exp_pos _).le
      _ ≤ 2 * Real.exp (-(5 / 8 : ℝ) * (threshKConst : ℝ)) *
            Real.exp (-(2 : ℝ) * (k : ℝ)) := by
          have hexp : Real.exp (-(4 : ℝ) * ((max 1 (k - 1) : ℕ) : ℝ)) ≤
              Real.exp (-(2 : ℝ) * (k : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have hnat : 2 * k ≤ 4 * max 1 (k - 1) := by omega
            have hcast : (2 : ℝ) * (k : ℝ) ≤ (4 : ℝ) * ((max 1 (k - 1) : ℕ) : ℝ) := by
              exact_mod_cast hnat
            linarith
          have hpos : 0 ≤ Real.exp (-(5 / 8 : ℝ) * (threshKConst : ℝ)) := (Real.exp_pos _).le
          nlinarith
  have hunion := (prob_mono _ hcover).trans ((prob_union_le _ _ _).trans
    (add_le_add hinit_prob ((prob_biUnion_finset_le _ _ _).trans hsum2)))
  refine hunion.trans ?_
  have hK1 : Real.exp (-(5 / 8 : ℝ) * (threshKConst : ℝ)) ≤ deltaConst ^ 5 / 64 := by
    refine (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_five_eighths_K_add_two_le
  have hK2 := exp_neg_five_eighths_K_add_two_le
  have hexp_pos : 0 < Real.exp (-(2 : ℝ) * (k : ℝ)) := Real.exp_pos _
  have hd5 : 0 ≤ deltaConst ^ 5 := by rw [deltaConst_eq]; positivity
  have hcomb : Real.exp (-(5 / 8 : ℝ) * (threshKConst : ℝ) + 2) +
      2 * Real.exp (-(5 / 8 : ℝ) * (threshKConst : ℝ)) ≤ deltaConst ^ 5 / 16 := by linarith
  nlinarith

/-- Per-target exponential MGF bound: `𝔼[exp(R^{t+1}(v)) | ℱ_t] ≤ exp(δ / 4)`. -/
theorem expect_exp_sleepMistakeLen_le [DecidableEq V] (cfg : LocalConfig)
    (hΔ : ∀ v, G.degree v ≤ cfg.maxDeg) (hK : threshKConst ≤ cfg.threshK)
    (ρ : RandTape V cfg) (S : Finset V) {t : ℕ} (ht : t < cfg.rounds) {v : V}
    (hS : G.neighborFinset v ⊆ S) :
    expect (roundSlicePMF V cfg) (fun slice =>
      Real.exp ((sleepMistakeLen G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v : ℝ))) ≤
      Real.exp (deltaConst / 4) := by
  have hle_T : ∀ slice : RoundSlice V cfg,
      sleepMistakeLen G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v ≤ cfg.rounds := by
    intro slice
    unfold sleepMistakeLen mistakeSleepSet
    have hsub : initSleepSet G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v ∪
        step2MistakeSet G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v ⊆
        Finset.Icc 1 cfg.rounds := by
      intro s hs
      rcases Finset.mem_union.mp hs with h1 | h2
      · have hm := (mem_initSleepSet G cfg _ _ _ _).mp h1
        rw [Finset.mem_Icc]; omega
      · have hm := (mem_step2MistakeSet G cfg _ _ _ _).mp h2
        rw [Finset.mem_Icc]; omega
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  have hpt : ∀ slice : RoundSlice V cfg,
      Real.exp ((sleepMistakeLen G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v : ℝ)) ≤
        1 + ∑ k ∈ Finset.Icc 1 cfg.rounds,
          Real.exp (k : ℝ) *
            if k ≤ sleepMistakeLen G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v then
              (1 : ℝ)
            else 0 := by
    intro slice
    set r := sleepMistakeLen G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v
    by_cases hr0 : r = 0
    · rw [hr0, Nat.cast_zero, Real.exp_zero]
      have h0 : 0 ≤ ∑ k ∈ Finset.Icc 1 cfg.rounds,
          Real.exp (k : ℝ) * if k ≤ 0 then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
      linarith
    · have hr_mem : r ∈ Finset.Icc 1 cfg.rounds := Finset.mem_Icc.mpr ⟨by omega, hle_T slice⟩
      have hsingle : Real.exp (r : ℝ) ≤
          ∑ k ∈ Finset.Icc 1 cfg.rounds,
            Real.exp (k : ℝ) * if k ≤ r then (1 : ℝ) else 0 := by
        calc Real.exp (r : ℝ)
            = Real.exp (r : ℝ) * if r ≤ r then (1 : ℝ) else 0 := by simp
          _ ≤ ∑ k ∈ Finset.Icc 1 cfg.rounds,
                Real.exp (k : ℝ) * if k ≤ r then (1 : ℝ) else 0 :=
              Finset.single_le_sum
                (f := fun k : ℕ => Real.exp (k : ℝ) * if k ≤ r then (1 : ℝ) else 0)
                (fun k _ => by split_ifs <;> positivity) hr_mem
      linarith
  calc expect (roundSlicePMF V cfg) (fun slice =>
        Real.exp ((sleepMistakeLen G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v : ℝ)))
      ≤ expect (roundSlicePMF V cfg) (fun slice =>
          1 + ∑ k ∈ Finset.Icc 1 cfg.rounds,
            Real.exp (k : ℝ) *
              if k ≤ sleepMistakeLen G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v then
                (1 : ℝ)
              else 0) := expect_mono _ hpt
    _ = 1 + ∑ k ∈ Finset.Icc 1 cfg.rounds,
          Real.exp (k : ℝ) * prob (roundSlicePMF V cfg)
            {slice | k ≤ sleepMistakeLen G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v} := by
        rw [expect_add, expect_const, expect_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [expect_const_mul]
        congr 1
        exact (prob_eq_expect_ite (roundSlicePMF V cfg)
          {slice | k ≤ sleepMistakeLen G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v}).symm
    _ ≤ 1 + ∑ k ∈ Finset.Icc 1 cfg.rounds,
          Real.exp (k : ℝ) * ((deltaConst ^ 5 / 16) * Real.exp (-(2 : ℝ) * (k : ℝ))) := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun k hk => ?_)
        exact mul_le_mul_of_nonneg_left
          (prob_sleepMistakeLen_ge G cfg hΔ hK ρ S ht hS (Finset.mem_Icc.mp hk).1)
          (Real.exp_pos _).le
    _ = 1 + (deltaConst ^ 5 / 16) * ∑ k ∈ Finset.Icc 1 cfg.rounds, Real.exp (-(k : ℝ)) := by
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hmul : Real.exp (k : ℝ) * Real.exp (-(2 : ℝ) * (k : ℝ)) = Real.exp (-(k : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (k : ℝ) * (deltaConst ^ 5 / 16 * Real.exp (-(2 : ℝ) * (k : ℝ)))
            = (deltaConst ^ 5 / 16) * (Real.exp (k : ℝ) * Real.exp (-(2 : ℝ) * (k : ℝ))) := by
              ring
          _ = deltaConst ^ 5 / 16 * Real.exp (-(k : ℝ)) := by rw [hmul]
    _ ≤ 1 + (deltaConst ^ 5 / 16) * 1 := by
        have hpos : 0 ≤ deltaConst ^ 5 / 16 := by rw [deltaConst_eq]; positivity
        linarith [mul_le_mul_of_nonneg_left (sum_exp_neg_le_one cfg.rounds) hpos]
    _ ≤ 1 + deltaConst / 4 := by
        rw [deltaConst_eq]; norm_num
    _ ≤ Real.exp (deltaConst / 4) := by linarith [Real.add_one_le_exp (deltaConst / 4)]

/-- Sleeping-mistake exponential supermartingale `M_mis(t, ρ) = ∏_{r=1}^t exp(R^r(v) - δ / 4)`. -/
noncomputable def mistakeSupermartingale (cfg : LocalConfig) (v : V) (t : ℕ)
    (ρ : RandTape V cfg) : ℝ :=
  ∏ r ∈ Finset.Icc 1 t,
    Real.exp ((sleepMistakeLen G cfg ρ r v : ℝ) - deltaConst / 4)

theorem mistakeSupermartingale_zero (cfg : LocalConfig) (v : V) (ρ : RandTape V cfg) :
    mistakeSupermartingale G cfg v 0 ρ = 1 := by
  change (∏ r ∈ Finset.Icc 1 0, Real.exp ((sleepMistakeLen G cfg ρ r v : ℝ) - deltaConst / 4)) = 1
  simp

theorem mistakeSupermartingale_nonneg (cfg : LocalConfig) (v : V) (t : ℕ) (ρ : RandTape V cfg) :
    0 ≤ mistakeSupermartingale G cfg v t ρ :=
  Finset.prod_nonneg fun r _ =>
    (Real.exp_pos ((sleepMistakeLen G cfg ρ r v : ℝ) - deltaConst / 4)).le

theorem exp_le_mistakeSupermartingale_of_card_ge (cfg : LocalConfig) (v : V) (ρ : RandTape V cfg)
    (hcard : deltaConst * (cfg.rounds : ℝ) ≤
      (((Finset.Icc 1 cfg.rounds).filter (fun s =>
        @decide (IsMistakenRound G cfg ρ s v) (Classical.propDecidable _))).card : ℝ)) :
    Real.exp ((3 / 4 : ℝ) * deltaConst * (cfg.rounds : ℝ)) ≤
      mistakeSupermartingale G cfg v cfg.rounds ρ := by
  have hcard_le :
      ((Finset.Icc 1 cfg.rounds).filter (fun s =>
        @decide (IsMistakenRound G cfg ρ s v) (Classical.propDecidable _))).card ≤
      ∑ t'' ∈ Finset.Icc 1 cfg.rounds, sleepMistakeLen G cfg ρ t'' v := by
    have hsub_u :
        (Finset.Icc 1 cfg.rounds).filter (fun s =>
          @decide (IsMistakenRound G cfg ρ s v) (Classical.propDecidable _)) ⊆
        (Finset.Icc 1 cfg.rounds).biUnion (fun t'' => mistakeSleepSet G cfg ρ t'' v) := by
      intro s hs
      rw [Finset.mem_filter, Finset.mem_Icc] at hs
      have hmis : IsMistakenRound G cfg ρ s v :=
        (@decide_eq_true_eq _ (Classical.propDecidable _)).mp hs.2
      obtain ⟨t'', ht'', hmem⟩ := hmis
      rw [Finset.mem_Icc] at ht''
      exact Finset.mem_biUnion.mpr ⟨t'', Finset.mem_Icc.mpr ⟨ht''.1, ht''.2.trans hs.1.2⟩, hmem⟩
    exact (Finset.card_le_card hsub_u).trans Finset.card_biUnion_le
  have hsum_ge : deltaConst * (cfg.rounds : ℝ) ≤
      ∑ t'' ∈ Finset.Icc 1 cfg.rounds, (sleepMistakeLen G cfg ρ t'' v : ℝ) := by
    have hcast : ((((Finset.Icc 1 cfg.rounds).filter (fun s =>
        @decide (IsMistakenRound G cfg ρ s v) (Classical.propDecidable _))).card : ℝ)) ≤
        ∑ t'' ∈ Finset.Icc 1 cfg.rounds, (sleepMistakeLen G cfg ρ t'' v : ℝ) := by
      exact_mod_cast hcard_le
    exact hcard.trans hcast
  unfold mistakeSupermartingale
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have hlen : ((cfg.rounds + 1 - 1 : ℕ) : ℝ) = (cfg.rounds : ℝ) := by simp
  rw [hlen]
  linarith

theorem mistakeSupermartingale_step_le [DecidableEq V] (cfg : LocalConfig)
    (hΔ : ∀ v, G.degree v ≤ cfg.maxDeg) (hK : threshKConst ≤ cfg.threshK)
    (S : Finset V) {v : V} (hS : G.neighborFinset v ⊆ S)
    {t : ℕ} (ht : t < cfg.rounds) (ρ : RandTape V cfg) :
    expect (roundSlicePMF V cfg)
      (fun slice => mistakeSupermartingale G cfg v (t + 1) (spliceRoundOn ρ S ⟨t, ht⟩ slice)) ≤
      mistakeSupermartingale G cfg v t ρ := by
  have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hfact : ∀ slice : RoundSlice V cfg,
      mistakeSupermartingale G cfg v (t + 1) (spliceRoundOn ρ S ⟨t, ht⟩ slice) =
        (mistakeSupermartingale G cfg v t ρ * Real.exp (-(deltaConst / 4))) *
          Real.exp ((sleepMistakeLen G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v : ℝ)) := by
    intro slice
    unfold mistakeSupermartingale
    rw [hIcc, Finset.prod_insert (by simp)]
    have hprev :
        ∏ r ∈ Finset.Icc 1 t,
          Real.exp ((sleepMistakeLen G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) r v : ℝ) -
            deltaConst / 4) =
        ∏ r ∈ Finset.Icc 1 t, Real.exp ((sleepMistakeLen G cfg ρ r v : ℝ) - deltaConst / 4) := by
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [Finset.mem_Icc] at hr
      have hm : mistakeSleepSet G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) r v =
          mistakeSleepSet G cfg ρ r v :=
        mistakeSleepSet_eq_of_rand_agree G cfg
          (fun u a _ ha2 => randVal_spliceRoundOn_ne_nat ρ S ht slice u (by omega)) v
      simp [sleepMistakeLen, hm]
    rw [hprev, sub_eq_add_neg, Real.exp_add]
    ring
  simp_rw [hfact]
  rw [expect_const_mul]
  have hpos : 0 ≤ mistakeSupermartingale G cfg v t ρ * Real.exp (-(deltaConst / 4)) :=
    mul_nonneg (mistakeSupermartingale_nonneg G cfg v t ρ) (Real.exp_pos _).le
  calc (mistakeSupermartingale G cfg v t ρ * Real.exp (-(deltaConst / 4))) *
        expect (roundSlicePMF V cfg) (fun slice =>
          Real.exp ((sleepMistakeLen G cfg (spliceRoundOn ρ S ⟨t, ht⟩ slice) (t + 1) v : ℝ)))
      ≤ (mistakeSupermartingale G cfg v t ρ * Real.exp (-(deltaConst / 4))) *
          Real.exp (deltaConst / 4) :=
        mul_le_mul_of_nonneg_left (expect_exp_sleepMistakeLen_le G cfg hΔ hK ρ S ht hS) hpos
    _ = mistakeSupermartingale G cfg v t ρ := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

theorem mistakeSupermartingale_loc (cfg : LocalConfig) (v : V) {t : ℕ} (ht : t < cfg.rounds)
    (ρ : RandTape V cfg) {s₁ s₂ : RoundSlice V cfg}
    (hagree : ∀ u ∈ G.neighborFinset v, s₁ u = s₂ u) :
    mistakeSupermartingale G cfg v (t + 1) (spliceRound ρ ⟨t, ht⟩ s₁) =
      mistakeSupermartingale G cfg v (t + 1) (spliceRound ρ ⟨t, ht⟩ s₂) := by
  classical
  rw [← spliceRoundOn_univ, ← spliceRoundOn_univ]
  unfold mistakeSupermartingale
  refine Finset.prod_congr rfl fun r hr => ?_
  rw [Finset.mem_Icc] at hr
  rcases eq_or_lt_of_le hr.2 with rfl | hlt
  · simp only [sleepMistakeLen,
      mistakeSleepSet_spliceRoundOn_eq_of_agree G cfg ρ Finset.univ ht hagree]
  · have hm : mistakeSleepSet G cfg (spliceRoundOn ρ Finset.univ ⟨t, ht⟩ s₁) r v =
        mistakeSleepSet G cfg (spliceRoundOn ρ Finset.univ ⟨t, ht⟩ s₂) r v :=
      mistakeSleepSet_eq_of_rand_agree G cfg (fun u a _ ha2 => by
        rw [randVal_spliceRoundOn_ne_nat _ _ _ _ _ (by omega),
          randVal_spliceRoundOn_ne_nat _ _ _ _ _ (by omega)]) v
    simp [sleepMistakeLen, hm]

/-- **Claim 2.4 (`clm:sleepMistakes`, `main.tex:437-438`)**:
(1) For every round `s ∈ [1, T]` and fixed randomness outside `S ⊇ Γ(v)`, the probability that `s`
is a mistaken round for `v` is at most `δ^5`.
(2) The total number of mistaken rounds `|{s ∈ [1, T] | IsMistakenRound s v}|` is bounded by
`∑_{t''=1}^T R^{t''}(v)`, which exceeds `δ * T` with probability at most `exp(-(3 / 4) * δ * T)`
independent of the randomness of `V \ Γ(v)`. -/
theorem claim_2_4_sleep_mistakes [DecidableEq V] (cfg : LocalConfig)
    (hΔ : ∀ v, G.degree v ≤ cfg.maxDeg) (hK : threshKConst ≤ cfg.threshK)
    (S : Finset V) (ρ₀ : RandTape V cfg) {v : V} (hS : G.neighborFinset v ⊆ S) :
    (∀ s ∈ Finset.Icc 1 cfg.rounds,
      prob (tapeOnSubsetPMF V cfg S ρ₀) {ρ | IsMistakenRound G cfg ρ s v} ≤ deltaConst ^ 5) ∧
    prob (tapeOnSubsetPMF V cfg S ρ₀)
      {ρ | deltaConst * (cfg.rounds : ℝ) ≤
        ((Finset.Icc 1 cfg.rounds).filter (fun s =>
          @decide (IsMistakenRound G cfg ρ s v) (Classical.propDecidable _))).card} ≤
      Real.exp (-(3 / 4 : ℝ) * deltaConst * (cfg.rounds : ℝ)) := by
  constructor
  · intro s hs
    rw [Finset.mem_Icc] at hs
    have hcov : {ρ : RandTape V cfg | IsMistakenRound G cfg ρ s v} ⊆
        ⋃ t'' ∈ Finset.Icc 1 s, {ρ | s - t'' + 1 ≤ sleepMistakeLen G cfg ρ t'' v} := by
      intro ρ ⟨t'', ht'', hmem⟩
      rw [Set.mem_iUnion₂]
      refine ⟨t'', ht'', ?_⟩
      have ht''le : t'' ≤ s := (Finset.mem_Icc.mp ht'').2
      have hsub : Finset.Icc t'' s ⊆ mistakeSleepSet G cfg ρ t'' v := by
        intro r hr
        rw [Finset.mem_Icc] at hr
        rcases Finset.mem_union.mp hmem with hinit | hst2
        · refine Finset.mem_union_left _ ?_
          rw [mem_initSleepSet] at hinit ⊢
          refine ⟨hr.1, hr.2.trans hs.2, ?_⟩
          rcases hinit.2.2 with h1 | ⟨h2, h3⟩
          · left
            exact (Nat.add_le_add_right
              (Nat.pow_le_pow_right (by decide) (by omega)) _).trans_lt h1
          · right
            exact ⟨by omega, h3⟩
        · refine Finset.mem_union_right _ ?_
          rw [mem_step2MistakeSet] at hst2 ⊢
          obtain ⟨_, _, r0, hr0, hsle, hdeg, hcnt⟩ := hst2
          exact ⟨hr.1, hr.2.trans hs.2, r0, hr0, hr.2.trans hsle, hdeg, hcnt⟩
      have hcard := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hcard
      dsimp only [Set.mem_ofPred_eq]
      unfold sleepMistakeLen
      omega
    refine (prob_mono _ hcov).trans ((prob_biUnion_finset_le _ _ _).trans ?_)
    have hterm : ∀ t'' ∈ Finset.Icc 1 s,
        prob (tapeOnSubsetPMF V cfg S ρ₀) {ρ | s - t'' + 1 ≤ sleepMistakeLen G cfg ρ t'' v} ≤
          (deltaConst ^ 5 / 16) * Real.exp (-(2 : ℝ) * ((s - t'' + 1 : ℕ) : ℝ)) := by
      intro t'' ht''
      rw [Finset.mem_Icc] at ht''
      have ht''lt : t'' - 1 < cfg.rounds := by omega
      classical
      rw [prob_eq_expect_ite,
        expect_tapeOnSubsetPMF_spliceRoundOn S ρ₀ ⟨t'' - 1, ht''lt⟩]
      have hinner : ∀ ρ : RandTape V cfg,
          expect (roundSlicePMF V cfg) (fun slice =>
            if spliceRoundOn ρ S ⟨t'' - 1, ht''lt⟩ slice ∈
                {ρ | s - t'' + 1 ≤ sleepMistakeLen G cfg ρ t'' v} then (1 : ℝ) else 0) ≤
            (deltaConst ^ 5 / 16) * Real.exp (-(2 : ℝ) * ((s - t'' + 1 : ℕ) : ℝ)) := by
        intro ρ
        have hpeq :
            expect (roundSlicePMF V cfg) (fun slice =>
              if spliceRoundOn ρ S ⟨t'' - 1, ht''lt⟩ slice ∈
                  {ρ | s - t'' + 1 ≤ sleepMistakeLen G cfg ρ t'' v} then (1 : ℝ) else 0) =
            prob (roundSlicePMF V cfg)
              {slice | s - t'' + 1 ≤
                sleepMistakeLen G cfg (spliceRoundOn ρ S ⟨t'' - 1, ht''lt⟩ slice) t'' v} := by
          rw [prob_eq_expect_ite]
          congr 1
        rw [hpeq]
        have heq : t'' - 1 + 1 = t'' := by omega
        have hb := prob_sleepMistakeLen_ge G cfg hΔ hK ρ S ht''lt hS (k := s - t'' + 1) (by omega)
        simpa only [heq] using hb
      exact (expect_mono _ hinner).trans_eq (expect_const _ _)
    calc ∑ t'' ∈ Finset.Icc 1 s,
          prob (tapeOnSubsetPMF V cfg S ρ₀) {ρ | s - t'' + 1 ≤ sleepMistakeLen G cfg ρ t'' v}
        ≤ ∑ t'' ∈ Finset.Icc 1 s,
            (deltaConst ^ 5 / 16) * Real.exp (-(2 : ℝ) * ((s - t'' + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (deltaConst ^ 5 / 16) *
            ∑ k ∈ Finset.Icc 1 s, Real.exp (-(2 : ℝ) * (k : ℝ)) := by
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_nbij' (fun t'' => s - t'' + 1) (fun k => s + 1 - k) ?_ ?_ ?_ ?_ ?_
          · intro t'' ht''; rw [Finset.mem_Icc] at ht'' ⊢; omega
          · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
          · intro t'' ht''; rw [Finset.mem_Icc] at ht''; omega
          · intro k hk; rw [Finset.mem_Icc] at hk; omega
          · intro _ _; rfl
      _ ≤ (deltaConst ^ 5 / 16) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by rw [deltaConst_eq]; positivity)
          exact (Finset.sum_le_sum fun k _ => Real.exp_le_exp.mpr (by
            have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith)).trans
            (sum_exp_neg_le_one s)
      _ ≤ deltaConst ^ 5 := by rw [deltaConst_eq]; norm_num
  · have hsuper := expect_tapeOnSubsetPMF_supermartingale S ρ₀ (mistakeSupermartingale G cfg v)
      (fun t ht ρ => mistakeSupermartingale_step_le G cfg hΔ hK S hS ht ρ)
    rw [show mistakeSupermartingale G cfg v 0 = fun _ => (1 : ℝ) from
      funext (mistakeSupermartingale_zero G cfg v), expect_const] at hsuper
    have hsub :
        {ρ : RandTape V cfg | deltaConst * (cfg.rounds : ℝ) ≤
          (((Finset.Icc 1 cfg.rounds).filter (fun s =>
            @decide (IsMistakenRound G cfg ρ s v) (Classical.propDecidable _))).card : ℝ)} ⊆
        {ρ | Real.exp ((3 / 4 : ℝ) * deltaConst * (cfg.rounds : ℝ)) ≤
          mistakeSupermartingale G cfg v cfg.rounds ρ} := by
      intro ρ hcard
      have hcard_le :
          ((Finset.Icc 1 cfg.rounds).filter (fun s =>
            @decide (IsMistakenRound G cfg ρ s v) (Classical.propDecidable _))).card ≤
          ∑ t'' ∈ Finset.Icc 1 cfg.rounds, sleepMistakeLen G cfg ρ t'' v := by
        have hsub_u :
            (Finset.Icc 1 cfg.rounds).filter (fun s =>
              @decide (IsMistakenRound G cfg ρ s v) (Classical.propDecidable _)) ⊆
            (Finset.Icc 1 cfg.rounds).biUnion (fun t'' => mistakeSleepSet G cfg ρ t'' v) := by
          intro s hs
          rw [Finset.mem_filter, Finset.mem_Icc] at hs
          have hmis : IsMistakenRound G cfg ρ s v :=
            (@decide_eq_true_eq _ (Classical.propDecidable _)).mp hs.2
          obtain ⟨t'', ht'', hmem⟩ := hmis
          rw [Finset.mem_Icc] at ht''
          exact Finset.mem_biUnion.mpr ⟨t'', Finset.mem_Icc.mpr ⟨ht''.1, ht''.2.trans hs.1.2⟩, hmem⟩
        exact (Finset.card_le_card hsub_u).trans (Finset.card_biUnion_le)
      have hsum_ge : deltaConst * (cfg.rounds : ℝ) ≤
          ∑ t'' ∈ Finset.Icc 1 cfg.rounds, (sleepMistakeLen G cfg ρ t'' v : ℝ) := by
        have hcast : ((((Finset.Icc 1 cfg.rounds).filter (fun s =>
            @decide (IsMistakenRound G cfg ρ s v) (Classical.propDecidable _))).card : ℝ)) ≤
            ∑ t'' ∈ Finset.Icc 1 cfg.rounds, (sleepMistakeLen G cfg ρ t'' v : ℝ) := by
          exact_mod_cast hcard_le
        exact hcard.trans hcast
      dsimp only [Set.mem_ofPred_eq]
      unfold mistakeSupermartingale
      rw [← Real.exp_sum]
      apply Real.exp_le_exp.mpr
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hlen : ((cfg.rounds + 1 - 1 : ℕ) : ℝ) = (cfg.rounds : ℝ) := by simp
      rw [hlen]
      linarith
    have hmk := markov_le (tapeOnSubsetPMF V cfg S ρ₀)
      (mistakeSupermartingale_nonneg G cfg v cfg.rounds)
      (Real.exp ((3 / 4 : ℝ) * deltaConst * (cfg.rounds : ℝ)))
    have hprob := (prob_mono _ hsub).trans ((le_div_iff₀' (Real.exp_pos _)).mpr (hmk.trans hsuper))
    refine hprob.trans_eq ?_
    rw [one_div, ← Real.exp_neg]
    congr 1; ring

attribute [nolint defsWithUnderscore]
  deltaConst heavyConst threshKConst ball1 ball2 initSleepSet step2MistakeSet
  mistakeSleepSet sleepMistakeLen IsMistakenRound IsIntactRound HasNonMistakeSleepWitness
  mistakeSupermartingale

end SleepMistakes

end Papers.arxiv_2210_01104
