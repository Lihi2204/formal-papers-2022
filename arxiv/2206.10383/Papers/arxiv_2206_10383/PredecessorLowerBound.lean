module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Bille, Inge Li Gørtz, Tord
   Stordalen, "The Complexity of the Co-Occurrence Problem", arXiv:2206.10383,
   https://arxiv.org/abs/2206.10383. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10383.CellProbeRoundElim
public import Papers.arxiv_2206_10383.PredecessorReduction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Static Predecessor Lower Bound (`[PT2007]`) & `Ω(log log n)` Query Bound (`arXiv:2206.10383`)

This module completes the unconditional proof of the $\Omega(\log\log n)$ cell-probe query-time
lower bound in Theorem 1(b) (`thm:overall_results`, `main.tex:129,137-140`) under standard Lean
axioms by combining:

1. `RecDB.encodePred` and `RecDB.encodePred_spec`: embedding the recursive top/bottom
   colored-predecessor family `RecDB L_base d` into static predecessor sets
   `X ⊆ [2, 2 ^ (bitLen L_base d + 1) + 1]` of size `≤ 2 ^ expL L_base d` for
   `Cslib.DataStructure.OrderedSet.predecessor`.
2. `roundState_iter_contra` and `predecessor_cellProbe_lower_bound`: iterating `roundState_step`
   for `t` rounds to obtain the Pătrașcu–Thorup (`[PT2007]`) $\Omega(\log\log u)$ static
   predecessor lower bound for `m · (log m)^{O(1)}`-cell, `O(log u)`-bit-word data structures.
3. `query_time_lower_bound_lmco` and `query_time_lower_bound_co`: composing
   `predecessor_cellProbe_lower_bound` with `predecessor_reduction_lmco` and
   `predecessor_reduction_co` (Theorem 2) to establish the $\Omega(\log\log n)$ query-time lower
   bound of Theorem 1(b) for any `d · (log d)^{O(1)}`-space cell-probe data structure.
-/

public section

namespace Papers.arxiv_2206_10383

open Finset
open Cslib.CellProbe

/-! ### Section 1: Encoding `RecDB` into Static Predecessor Instances -/

/-- Set of colored keys `(pos, color)` represented by `Y : RecDB L_base d`. -/
def RecDB.coloredKeys {L_base : ℕ} : ∀ {d : ℕ}, RecDB L_base d → Finset (ℕ × Bool)
  | 0, c =>
    (Finset.univ : Finset (Fin (2 ^ L_base))).image fun j => (j.val * 2 ^ (3 * L_base), c j)
  | d + 1, ((σ, aStar), sub) =>
    (Finset.univ : Finset (Fin (branchCount L_base d))).biUnion fun j =>
      ((sub j).coloredKeys).image fun p =>
        let subPos := j.val * 2 ^ bitLen L_base d + p.1
        if σ then (subPos * 2 ^ halfBits L_base (d + 1), p.2)
        else (aStar.val * 2 ^ halfBits L_base (d + 1) + subPos, p.2)

theorem RecDB.coloredKeys_lt {L_base : ℕ} :
    ∀ {d : ℕ} (Y : RecDB L_base d) (p : ℕ × Bool),
      p ∈ Y.coloredKeys → p.1 < 2 ^ bitLen L_base d
  | 0, c, p, hp => by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hp
    dsimp only
    have h4 : bitLen L_base 0 = L_base + 3 * L_base := by rw [bitLen_zero]; omega
    rw [h4, pow_add]
    exact Nat.mul_lt_mul_of_pos_right j.isLt (by positivity)
  | d + 1, ((σ, aStar), sub), p, hp => by
    obtain ⟨j, _, hpj⟩ := mem_biUnion.mp hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hpj
    have hq_lt : q.1 < 2 ^ bitLen L_base d := coloredKeys_lt (sub j) q hq
    have hsub_lt : j.val * 2 ^ bitLen L_base d + q.1 < 2 ^ halfBits L_base (d + 1) := by
      have h1 : j.val + 1 ≤ branchCount L_base d := j.isLt
      have h2 : (j.val + 1) * 2 ^ bitLen L_base d ≤
          branchCount L_base d * 2 ^ bitLen L_base d := Nat.mul_le_mul_right _ h1
      have h3 : branchCount L_base d * 2 ^ bitLen L_base d = 2 ^ halfBits L_base (d + 1) :=
        branchCount_mul_two_pow_bitLen L_base d
      nlinarith
    have hpow : 2 ^ bitLen L_base (d + 1) =
        2 ^ halfBits L_base (d + 1) * 2 ^ halfBits L_base (d + 1) := by
      rw [bitLen_eq_add_halfBits, pow_add]
    rw [hpow]
    cases σ
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ha : aStar.val + 1 ≤ 2 ^ halfBits L_base (d + 1) := aStar.isLt
      have hmul : (aStar.val + 1) * 2 ^ halfBits L_base (d + 1) ≤
          2 ^ halfBits L_base (d + 1) * 2 ^ halfBits L_base (d + 1) :=
        Nat.mul_le_mul_right _ ha
      nlinarith
    · simp only [↓reduceIte]
      exact Nat.mul_lt_mul_of_pos_right hsub_lt (Nat.pow_pos (by omega))

theorem RecDB.coloredKeys_card_le {L_base : ℕ} :
    ∀ {d : ℕ} (Y : RecDB L_base d), Y.coloredKeys.card ≤ 2 ^ expL L_base d
  | 0, c => by
    calc (RecDB.coloredKeys (d := 0) c).card
        ≤ (Finset.univ : Finset (Fin (2 ^ L_base))).card := Finset.card_image_le
      _ = 2 ^ expL L_base 0 := by simp [expL_zero]
  | d + 1, ((σ, aStar), sub) => by
    calc (RecDB.coloredKeys (d := d + 1) ((σ, aStar), sub)).card
        ≤ ∑ j : Fin (branchCount L_base d),
            (((sub j).coloredKeys).image fun p =>
              let subPos := j.val * 2 ^ bitLen L_base d + p.1
              if σ then (subPos * 2 ^ halfBits L_base (d + 1), p.2)
              else (aStar.val * 2 ^ halfBits L_base (d + 1) + subPos, p.2)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ j : Fin (branchCount L_base d), (sub j).coloredKeys.card :=
          Finset.sum_le_sum fun j _ => Finset.card_image_le
      _ ≤ ∑ _j : Fin (branchCount L_base d), 2 ^ expL L_base d :=
          Finset.sum_le_sum fun j _ => coloredKeys_card_le (sub j)
      _ = branchCount L_base d * 2 ^ expL L_base d := by simp
      _ = 2 ^ expL L_base (d + 1) := branchCount_mul_two_pow_expL L_base d

theorem RecDB.coloredKeys_pred_spec {L_base : ℕ} :
    ∀ {d : ℕ} (Y : RecDB L_base d) (x : Fin (2 ^ bitLen L_base d)),
      Y.validQuery x →
      ∃ y₀ : ℕ,
        (y₀, Y.evalColor x) ∈ Y.coloredKeys ∧
        y₀ ≤ x.val ∧
        ∀ p ∈ Y.coloredKeys, p.1 ≤ x.val →
          p.1 ≤ y₀ ∧ (p.1 = y₀ → p.2 = Y.evalColor x)
  | 0, c, x, _ => by
    have h4pow : 2 ^ bitLen L_base 0 = 2 ^ L_base * 2 ^ (3 * L_base) := by
      rw [← pow_add]; congr 1; rw [bitLen_zero]; omega
    let j : Fin (2 ^ L_base) :=
      ⟨x.val / 2 ^ (3 * L_base), by
        have hx : x.val < 2 ^ L_base * 2 ^ (3 * L_base) := h4pow ▸ x.isLt
        exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hx)⟩
    have hev : RecDB.evalColor (d := 0) c x = c j := RecDB.evalColor_zero c x j rfl
    rw [hev]
    refine ⟨j.val * 2 ^ (3 * L_base), ?_, ?_, ?_⟩
    · exact mem_image.mpr ⟨j, mem_univ j, rfl⟩
    · dsimp only [j]
      rw [mul_comm]
      exact Nat.mul_div_le x.val (2 ^ (3 * L_base))
    · intro p hp hpx
      obtain ⟨j', _, rfl⟩ := mem_image.mp hp
      dsimp only at hpx ⊢
      have hpos : 0 < 2 ^ (3 * L_base) := by positivity
      have hj'_le : j'.val ≤ j.val := by
        dsimp only [j]
        exact (Nat.le_div_iff_mul_le hpos).mpr hpx
      refine ⟨Nat.mul_le_mul_right _ hj'_le, fun heq => ?_⟩
      have hjeq : j' = j := Fin.ext (Nat.eq_of_mul_eq_mul_right hpos heq)
      subst hjeq; rfl
  | d + 1, ((σ, aStar), sub), x, hval => by
    set p := splitQuery L_base d x
    have hx_val : x.val = p.1.val * 2 ^ halfBits L_base (d + 1) + p.2.val := by
      have := congrArg Fin.val ((splitQuery L_base d).symm_apply_apply x)
      rw [← this, splitQuery_symm_val]
    cases σ
    · -- BOT mode (`σ = false`)
      have hval' := (RecDB.validQuery_succ_false aStar sub x).mp hval
      obtain ⟨ha_eq, hsub_val⟩ := hval'
      set q := splitHalf L_base d p.2
      have hb_val : p.2.val = q.1.val * 2 ^ bitLen L_base d + q.2.val := by
        have := congrArg Fin.val ((splitHalf L_base d).symm_apply_apply p.2)
        rw [← this, splitHalf_symm_val]
      obtain ⟨ySub, hySub_mem, hySub_le, hySub_max⟩ :=
        coloredKeys_pred_spec (sub q.1) q.2 hsub_val
      have heval_eq : RecDB.evalColor (d := d + 1) ((false, aStar), sub) x =
          (sub q.1).evalColor q.2 := RecDB.evalColor_succ_false aStar sub x
      rw [heval_eq]
      let y₀ := aStar.val * 2 ^ halfBits L_base (d + 1) +
        (q.1.val * 2 ^ bitLen L_base d + ySub)
      refine ⟨y₀, ?_, ?_, ?_⟩
      · exact mem_biUnion.mpr ⟨q.1, mem_univ _,
          mem_image.mpr ⟨(ySub, (sub q.1).evalColor q.2), hySub_mem, rfl⟩⟩
      · rw [hx_val, ha_eq, hb_val]; dsimp only [y₀]; omega
      · intro r hr hrx
        obtain ⟨j', _, hrj⟩ := mem_biUnion.mp hr
        obtain ⟨rSub, hrSub, rfl⟩ := mem_image.mp hrj
        simp only [Bool.false_eq_true, ↓reduceIte] at hrx ⊢
        rw [hx_val, ha_eq, hb_val] at hrx
        have hrSub_lt : rSub.1 < 2 ^ bitLen L_base d := coloredKeys_lt (sub j') rSub hrSub
        have hsum_le : j'.val * 2 ^ bitLen L_base d + rSub.1 ≤
            q.1.val * 2 ^ bitLen L_base d + q.2.val := by omega
        have hj'_le : j'.val ≤ q.1.val := by
          by_contra hgt
          have h1 : (q.1.val + 1) * 2 ^ bitLen L_base d ≤ j'.val * 2 ^ bitLen L_base d :=
            Nat.mul_le_mul_right _ (by omega)
          have h2 : q.2.val < 2 ^ bitLen L_base d := q.2.isLt
          nlinarith
        rcases eq_or_lt_of_le hj'_le with hj_eq | hj_lt
        · have hj_fin : j' = q.1 := Fin.ext hj_eq
          subst hj_fin
          have hle_y : rSub.1 ≤ q.2.val := by omega
          obtain ⟨h1, h2⟩ := hySub_max rSub hrSub hle_y
          refine ⟨by dsimp only [y₀]; omega, fun heq => h2 (by dsimp only [y₀] at heq; omega)⟩
        · have h1 : (j'.val + 1) * 2 ^ bitLen L_base d ≤ q.1.val * 2 ^ bitLen L_base d :=
            Nat.mul_le_mul_right _ (by omega)
          have hlt : j'.val * 2 ^ bitLen L_base d + rSub.1 <
              q.1.val * 2 ^ bitLen L_base d + ySub := by nlinarith
          exact ⟨by dsimp only [y₀]; omega, fun heq => by dsimp only [y₀] at heq; omega⟩
    · -- TOP mode (`σ = true`)
      have hval' := (RecDB.validQuery_succ_true aStar sub x).mp hval
      set q := splitHalf L_base d p.1
      have ha_val : p.1.val = q.1.val * 2 ^ bitLen L_base d + q.2.val := by
        have := congrArg Fin.val ((splitHalf L_base d).symm_apply_apply p.1)
        rw [← this, splitHalf_symm_val]
      obtain ⟨ySub, hySub_mem, hySub_le, hySub_max⟩ :=
        coloredKeys_pred_spec (sub q.1) q.2 hval'
      have heval_eq : RecDB.evalColor (d := d + 1) ((true, aStar), sub) x =
          (sub q.1).evalColor q.2 := RecDB.evalColor_succ_true aStar sub x
      rw [heval_eq]
      let y₀ := (q.1.val * 2 ^ bitLen L_base d + ySub) * 2 ^ halfBits L_base (d + 1)
      refine ⟨y₀, ?_, ?_, ?_⟩
      · exact mem_biUnion.mpr ⟨q.1, mem_univ _,
          mem_image.mpr ⟨(ySub, (sub q.1).evalColor q.2), hySub_mem, rfl⟩⟩
      · rw [hx_val, ha_val]; dsimp only [y₀]
        have hmul := Nat.mul_le_mul_right (2 ^ halfBits L_base (d + 1))
          (Nat.add_le_add_left hySub_le (q.1.val * 2 ^ bitLen L_base d))
        omega
      · intro r hr hrx
        obtain ⟨j', _, hrj⟩ := mem_biUnion.mp hr
        obtain ⟨rSub, hrSub, rfl⟩ := mem_image.mp hrj
        simp only [↓reduceIte] at hrx ⊢
        rw [hx_val, ha_val] at hrx
        have hhalf_pos : 0 < 2 ^ halfBits L_base (d + 1) := by positivity
        have hp2_lt : p.2.val < 2 ^ halfBits L_base (d + 1) := p.2.isLt
        have hsum_le : j'.val * 2 ^ bitLen L_base d + rSub.1 ≤
            q.1.val * 2 ^ bitLen L_base d + q.2.val := by
          by_contra hgt
          have h1 : (q.1.val * 2 ^ bitLen L_base d + q.2.val + 1) *
              2 ^ halfBits L_base (d + 1) ≤
              (j'.val * 2 ^ bitLen L_base d + rSub.1) * 2 ^ halfBits L_base (d + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          nlinarith
        have hrSub_lt : rSub.1 < 2 ^ bitLen L_base d := coloredKeys_lt (sub j') rSub hrSub
        have hj'_le : j'.val ≤ q.1.val := by
          by_contra hgt
          have h1 : (q.1.val + 1) * 2 ^ bitLen L_base d ≤ j'.val * 2 ^ bitLen L_base d :=
            Nat.mul_le_mul_right _ (by omega)
          have h2 : q.2.val < 2 ^ bitLen L_base d := q.2.isLt
          nlinarith
        rcases eq_or_lt_of_le hj'_le with hj_eq | hj_lt
        · have hj_fin : j' = q.1 := Fin.ext hj_eq
          subst hj_fin
          have hle_y : rSub.1 ≤ q.2.val := by omega
          obtain ⟨h1, h2⟩ := hySub_max rSub hrSub hle_y
          refine ⟨Nat.mul_le_mul_right _ (by omega), fun heq => ?_⟩
          have hcancel := Nat.eq_of_mul_eq_mul_right hhalf_pos heq
          exact h2 (by omega)
        · have h1 : (j'.val + 1) * 2 ^ bitLen L_base d ≤ q.1.val * 2 ^ bitLen L_base d :=
            Nat.mul_le_mul_right _ (by omega)
          have hlt : j'.val * 2 ^ bitLen L_base d + rSub.1 <
              q.1.val * 2 ^ bitLen L_base d + ySub := by nlinarith
          have hlt2 : (j'.val * 2 ^ bitLen L_base d + rSub.1) * 2 ^ halfBits L_base (d + 1) < y₀ :=
            Nat.mul_lt_mul_of_pos_right hlt hhalf_pos
          exact ⟨le_of_lt hlt2, fun heq => by omega⟩

/-- Encode `Y : RecDB L_base d` as a static predecessor set `X ⊆ [2, 2 ^ (bitLen + 1) + 1]`
mapping colored key `(pos, c)` to `2 * pos + (if c then 1 else 0) + 2`. -/
def RecDB.encodePred {L_base d : ℕ} (Y : RecDB L_base d) : Finset ℕ :=
  Y.coloredKeys.image fun p => 2 * p.1 + (if p.2 then 1 else 0) + 2

theorem RecDB.encodePred_spec {L_base d : ℕ} (Y : RecDB L_base d) :
    Y.encodePred.card ≤ 2 ^ expL L_base d ∧
    (∀ z ∈ Y.encodePred, 2 ≤ z ∧ z ≤ 2 ^ (bitLen L_base d + 1) + 1) ∧
    (∀ x : Fin (2 ^ bitLen L_base d), Y.validQuery x →
      ∃ z : ℕ,
        Cslib.DataStructure.OrderedSet.predecessor Y.encodePred (2 * x.val + 3 + 1) = some z ∧
        decide (z % 2 = 1) = Y.evalColor x) := by
  refine ⟨le_trans Finset.card_image_le (RecDB.coloredKeys_card_le Y), ?_, ?_⟩
  · intro z hz
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    have hlt := RecDB.coloredKeys_lt Y p hp
    have hpow : 2 ^ (bitLen L_base d + 1) = 2 * 2 ^ bitLen L_base d := by rw [pow_succ]; ring
    cases p.2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  · intro x hx
    obtain ⟨y₀, hy₀_mem, hy₀_le, hy₀_max⟩ := RecDB.coloredKeys_pred_spec Y x hx
    let z₀ := 2 * y₀ + (if Y.evalColor x then 1 else 0) + 2
    refine ⟨z₀, ?_, ?_⟩
    · rw [Cslib.DataStructure.OrderedSet.predecessor_eq_some_iff]
      refine ⟨mem_image.mpr ⟨(y₀, Y.evalColor x), hy₀_mem, rfl⟩, ?_, ?_⟩
      · dsimp only [z₀]; cases Y.evalColor x <;> simp <;> omega
      · intro z hz hlt
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
        have hp_le_x : p.1 ≤ x.val := by cases p.2 <;> simp at hlt <;> omega
        obtain ⟨hp_le_y, hp_eq⟩ := hy₀_max p hp hp_le_x
        rcases eq_or_lt_of_le hp_le_y with hpeq | hplt
        · rw [hp_eq hpeq, hpeq]
        · dsimp only [z₀]
          cases p.2 <;> cases Y.evalColor x <;> simp <;> omega
    · dsimp only [z₀]
      have hpar : ∀ b : Bool,
          decide (((2 * y₀ + if b = true then 1 else 0) + 2) % 2 = 1) = b := by
        intro b; cases b <;> simp
      exact hpar (Y.evalColor x)

/-! ### Section 2: Iterated Round Elimination and Non-Asymptotic Predecessor Bound -/

/-- Ideal subproblem count `2 ^ (L_base * (3 ^ t - 3 ^ (t - r)))` after `r` rounds starting from
depth `t`. -/
def totBranch (L_base t r : ℕ) : ℕ :=
  2 ^ (L_base * (3 ^ t - 3 ^ (t - r)))

private theorem totBranch_zero (L_base t : ℕ) : totBranch L_base t 0 = 1 := by
  simp [totBranch]

private theorem totBranch_succ {L_base t r : ℕ} (hr : r < t) :
    totBranch L_base t (r + 1) = totBranch L_base t r * branchCount L_base (t - (r + 1)) := by
  simp only [totBranch]
  rw [two_pow_mul_branchCount]
  congr 1
  have h1 : 3 ^ (t - r) = 3 * 3 ^ (t - (r + 1)) := by
    have : t - r = (t - (r + 1)) + 1 := by omega
    rw [this, pow_succ]; ring
  have h2 : 3 ^ (t - r) ≤ 3 ^ t := Nat.pow_le_pow_right (by omega) (Nat.sub_le t r)
  have h3 : 3 ^ (t - (r + 1)) ≤ 3 ^ t := Nat.pow_le_pow_right (by omega) (Nat.sub_le t (r + 1))
  have hexp : (3 ^ t - 3 ^ (t - r)) + 2 * 3 ^ (t - (r + 1)) = 3 ^ t - 3 ^ (t - (r + 1)) := by
    omega
  calc L_base * (3 ^ t - 3 ^ (t - (r + 1)))
      = L_base * ((3 ^ t - 3 ^ (t - r)) + 2 * 3 ^ (t - (r + 1))) := by rw [hexp]
    _ = L_base * (3 ^ t - 3 ^ (t - r)) + 2 * L_base * 3 ^ (t - (r + 1)) := by ring

private theorem totBranch_le_m (L_base t r : ℕ) :
    totBranch L_base t r ≤ 2 ^ (L_base * 3 ^ t) :=
  Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left L_base (Nat.sub_le _ _))

private theorem totBranch_mono {L_base t r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    totBranch L_base t r₁ ≤ totBranch L_base t r₂ := by
  apply Nat.pow_le_pow_right (by omega)
  apply Nat.mul_le_mul_left L_base
  apply Nat.sub_le_sub_left
  exact Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_left h t)

private theorem totBranch_sq_eq {L_base t r : ℕ} (hr : r < t) :
    (totBranch L_base t (r + 1)) ^ 2 =
      totBranch L_base t r * 2 ^ (L_base * 3 ^ t) * 2 ^ (L_base * 3 ^ (t - (r + 1))) := by
  simp only [totBranch, sq, ← pow_add]
  congr 1
  have h1 : 3 ^ (t - r) = 3 * 3 ^ (t - (r + 1)) := by
    have : t - r = (t - (r + 1)) + 1 := by omega
    rw [this, pow_succ]; ring
  have h2 : 3 ^ (t - r) ≤ 3 ^ t := Nat.pow_le_pow_right (by omega) (Nat.sub_le t r)
  have h3 : 3 ^ (t - (r + 1)) ≤ 3 ^ t := Nat.pow_le_pow_right (by omega) (Nat.sub_le t (r + 1))
  have hexp : 2 * (3 ^ t - 3 ^ (t - (r + 1))) =
      (3 ^ t - 3 ^ (t - r)) + 3 ^ t + 3 ^ (t - (r + 1)) := by omega
  calc L_base * (3 ^ t - 3 ^ (t - (r + 1))) + L_base * (3 ^ t - 3 ^ (t - (r + 1)))
      = L_base * (2 * (3 ^ t - 3 ^ (t - (r + 1)))) := by ring
    _ = L_base * ((3 ^ t - 3 ^ (t - r)) + 3 ^ t + 3 ^ (t - (r + 1))) := by rw [hexp]
    _ = L_base * (3 ^ t - 3 ^ (t - r)) + L_base * 3 ^ t + L_base * 3 ^ (t - (r + 1)) := by ring

private theorem two_pow_le_totBranch_of_pos {L_base t r : ℕ} (hr1 : 1 ≤ r) (hrt : r ≤ t) :
    2 ^ (2 * L_base) ≤ totBranch L_base t r := by
  have h1 : totBranch L_base t 1 ≤ totBranch L_base t r := totBranch_mono hr1
  refine le_trans ?_ h1
  apply Nat.pow_le_pow_right (by omega)
  have hpow : 3 ^ t = 3 * 3 ^ (t - 1) := by
    have : t = (t - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  have h3pos : 1 ≤ 3 ^ (t - 1) := Nat.one_le_pow _ _ (by omega)
  have hsub : 2 ≤ 3 ^ t - 3 ^ (t - 1) := by omega
  calc 2 * L_base = L_base * 2 := by ring
    _ ≤ L_base * (3 ^ t - 3 ^ (t - 1)) := Nat.mul_le_mul_left L_base hsub

/-- **Non-asymptotic iterated round-elimination contradiction**:
if `L_base, t, S, w ≥ 1` satisfy the single explicit inequality
`4 * F_loss ^ 2 * (S + m) * M_max ^ 2 ≤ m * 2 ^ L_base`, where `L₀ = L_base * 3 ^ t`,
`m = 2 ^ L₀`, `M_max = 3 * L₀ + 2`, and `F_loss = 256 * t * w * 2 ^ (11 * t + 3 * t ^ 2)`,
then no initial `RoundState L_base S w t 1 0 1` exists. -/
theorem roundState_iter_contra {L_base S w t : ℕ}
    (hL : 1 ≤ L_base) (hS : 0 < S) (hw : 1 ≤ w) (ht : 1 ≤ t)
    (hBound :
      let L₀ := L_base * 3 ^ t
      let m := 2 ^ L₀
      let M_max := 3 * L₀ + 2
      let F_loss := 256 * t * w * 2 ^ (11 * t + 3 * t ^ 2)
      4 * F_loss ^ 2 * (S + m) * M_max ^ 2 ≤ m * 2 ^ L_base)
    (st0 : RoundState L_base S w t 1 0 1) : False := by
  dsimp only at hBound
  set L₀ := L_base * 3 ^ t
  set m := 2 ^ L₀
  set M_max := 3 * L₀ + 2
  set F_loss := 256 * t * w * 2 ^ (11 * t + 3 * t ^ 2)
  have hm_pos : 0 < m := by dsimp only [m]; positivity
  have hF_pos : 0 < F_loss := by dsimp only [F_loss]; positivity
  have hM_pos : 0 < M_max := by dsimp only [M_max]; omega
  -- Consequences of hBound:
  have hFM_sq : 4 * F_loss ^ 2 * M_max ^ 2 ≤ 2 ^ L_base := by
    have h1 : (4 * F_loss ^ 2 * M_max ^ 2) * m ≤ 2 ^ L_base * m := by
      calc (4 * F_loss ^ 2 * M_max ^ 2) * m
          = 4 * F_loss ^ 2 * m * M_max ^ 2 := by ring
        _ ≤ 4 * F_loss ^ 2 * (S + m) * M_max ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_left m S))
        _ ≤ m * 2 ^ L_base := hBound
        _ = 2 ^ L_base * m := by ring
    exact Nat.le_of_mul_le_mul_right h1 hm_pos
  have h2FM_le : 2 * F_loss * M_max ≤ 2 ^ L_base := by
    have h1 : 2 * F_loss * M_max ≤ 4 * F_loss ^ 2 * M_max ^ 2 := by
      have hsq1 : F_loss ≤ F_loss ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hF_pos
      have hsq2 : M_max ≤ M_max ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hM_pos
      nlinarith
    exact le_trans h1 hFM_sq
  have hA_props : ∀ r, 1 ≤ r → r ≤ t →
      let A := totBranch L_base t r / F_loss
      M_max ≤ A ∧ 1 ≤ A ∧ totBranch L_base t r ≤ 2 * F_loss * A := by
    intro r hr1 hrt
    dsimp only
    have htb_ge : 2 * F_loss * M_max ≤ totBranch L_base t r := by
      calc 2 * F_loss * M_max ≤ 2 ^ L_base := h2FM_le
        _ ≤ 2 ^ (2 * L_base) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ totBranch L_base t r := two_pow_le_totBranch_of_pos hr1 hrt
    have hM_le_A : M_max ≤ totBranch L_base t r / F_loss := by
      rw [Nat.le_div_iff_mul_le hF_pos]
      calc M_max * F_loss ≤ 2 * F_loss * M_max := by nlinarith
        _ ≤ totBranch L_base t r := htb_ge
    have hA_pos : 1 ≤ totBranch L_base t r / F_loss := le_trans hM_pos hM_le_A
    have hdiv_lt : totBranch L_base t r < (totBranch L_base t r / F_loss + 1) * F_loss := by
      rw [mul_comm]; exact Nat.lt_mul_div_succ _ hF_pos
    have hle_2FA : totBranch L_base t r ≤ 2 * F_loss * (totBranch L_base t r / F_loss) := by
      nlinarith
    exact ⟨hM_le_A, hA_pos, hle_2FA⟩
  -- Helper: check the Chernoff / base-case ratio for any 1 ≤ r ≤ t.
  have hP_to_k : ∀ r k P, 1 ≤ r → r ≤ t →
      totBranch L_base t r ≤ 2 ^ (8 * r + 3 * r ^ 2) * k →
      P ≤ 6 * r * w * (totBranch L_base t r / F_loss) →
      32 * 8 ^ r * (P + 1) ≤ k := by
    intro r k P hr1 hrt hk_lo hP_hi
    set A := totBranch L_base t r / F_loss
    have hA1 : 1 ≤ A := (hA_props r hr1 hrt).2.1
    have hP1 : P + 1 ≤ 7 * t * w * A := by
      have h6 : 6 * r * w * A ≤ 6 * t * w * A :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 hrt))
      have h1 : 1 ≤ t * w * A := by
        have htw : 1 ≤ t * w := Nat.mul_pos ht hw
        exact Nat.mul_pos htw hA1
      have h7 : 6 * t * w * A + t * w * A = 7 * t * w * A := by ring
      omega
    have h8pow : 8 ^ r = 2 ^ (3 * r) := by
      rw [show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_mul]
    have hexp_le : 3 * r + (8 * r + 3 * r ^ 2) ≤ 11 * t + 3 * t ^ 2 := by
      have hsq : r ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left hrt 2
      omega
    have hmul : 2 ^ (8 * r + 3 * r ^ 2) * (32 * 8 ^ r * (P + 1)) ≤
        2 ^ (8 * r + 3 * r ^ 2) * k := by
      calc 2 ^ (8 * r + 3 * r ^ 2) * (32 * 8 ^ r * (P + 1))
          ≤ 2 ^ (8 * r + 3 * r ^ 2) * (32 * 8 ^ r * (7 * t * w * A)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hP1)
        _ = 224 * t * w * (2 ^ (3 * r) * 2 ^ (8 * r + 3 * r ^ 2)) * A := by rw [h8pow]; ring
        _ = 224 * t * w * 2 ^ (3 * r + (8 * r + 3 * r ^ 2)) * A := by rw [← pow_add]
        _ ≤ 256 * t * w * 2 ^ (11 * t + 3 * t ^ 2) * A := by
            have hpow := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hexp_le
            have h224 : 224 * t * w ≤ 256 * t * w := by nlinarith
            exact Nat.mul_le_mul_right A (Nat.mul_le_mul h224 hpow)
        _ = F_loss * (totBranch L_base t r / F_loss) := rfl
        _ ≤ totBranch L_base t r := Nat.mul_div_le _ _
        _ ≤ 2 ^ (8 * r + 3 * r ^ 2) * k := hk_lo
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  -- Main induction over rounds r = 0, 1, ..., t.
  have hiter : ∀ r ≤ t, ∃ k P : ℕ,
      1 ≤ k ∧
      k ≤ totBranch L_base t r ∧
      totBranch L_base t r ≤ 2 ^ (8 * r + 3 * r ^ 2) * k ∧
      P ≤ 6 * r * w * (totBranch L_base t r / F_loss) ∧
      Nonempty (RoundState L_base S w (t - r) k P (8 ^ r)) := by
    intro r hr
    induction r with
    | zero =>
      refine ⟨1, 0, le_rfl, ?_, ?_, ?_, ⟨by simpa using st0⟩⟩
      · simp [totBranch_zero]
      · simp [totBranch_zero]
      · simp
    | succ r ih =>
      obtain ⟨k, P, hk1, hk_hi, hk_lo, hP_hi, ⟨st⟩⟩ := ih (by omega)
      have hr_lt : r < t := by omega
      have hPcond : P = 0 ∨ 32 * 8 ^ r * (P + 1) ≤ k := by
        cases r with
        | zero => left; simp at hP_hi; omega
        | succ r' => right; exact hP_to_k (r' + 1) k P (by omega) (by omega) hk_lo hP_hi
      have hsub_eq : t - r = (t - (r + 1)) + 1 := by omega
      let stCast : RoundState L_base S w ((t - (r + 1)) + 1) k P (8 ^ r) := hsub_eq ▸ st
      obtain ⟨k', hk'1, hk'_hi, hk'_lo, ⟨st'⟩⟩ :=
        roundState_step hS hk1 (Nat.one_le_pow r 8 (by omega)) hPcond stCast
      set dNext := t - (r + 1)
      set P' := P + 1 + (2 * k * stepDeg L_base S dNext k + stepLogBound L_base dNext k) * w
      have h8succ : 8 * 8 ^ r = 8 ^ (r + 1) := by rw [pow_succ]; ring
      let st'Cast : RoundState L_base S w dNext k' P' (8 ^ (r + 1)) := h8succ ▸ st'
      refine ⟨k', P', hk'1, ?_, ?_, ?_, ⟨st'Cast⟩⟩
      · calc k' ≤ k * branchCount L_base dNext := hk'_hi
          _ ≤ totBranch L_base t r * branchCount L_base dNext := Nat.mul_le_mul_right _ hk_hi
          _ = totBranch L_base t (r + 1) := (totBranch_succ hr_lt).symm
      · have h256 : 256 * (8 ^ r) ^ 2 ≤ 2 ^ (8 + 6 * r + 3) := by
          rw [show (256 : ℕ) = 2 ^ 8 from rfl, show (8 : ℕ) = 2 ^ 3 from rfl,
            ← pow_mul, ← pow_mul, ← pow_add]
          apply Nat.pow_le_pow_right (by omega)
          omega
        have hexp_eq : 8 * (r + 1) + 3 * (r + 1) ^ 2 = (8 * r + 3 * r ^ 2) + (8 + 6 * r + 3) := by
          ring
        calc totBranch L_base t (r + 1)
            = totBranch L_base t r * branchCount L_base dNext := totBranch_succ hr_lt
          _ ≤ (2 ^ (8 * r + 3 * r ^ 2) * k) * branchCount L_base dNext :=
              Nat.mul_le_mul_right _ hk_lo
          _ = 2 ^ (8 * r + 3 * r ^ 2) * (k * branchCount L_base dNext) := by ring
          _ ≤ 2 ^ (8 * r + 3 * r ^ 2) * (256 * (8 ^ r) ^ 2 * k') :=
              Nat.mul_le_mul_left _ hk'_lo
          _ ≤ 2 ^ (8 * r + 3 * r ^ 2) * (2 ^ (8 + 6 * r + 3) * k') :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right k' h256)
          _ = 2 ^ (8 * (r + 1) + 3 * (r + 1) ^ 2) * k' := by rw [hexp_eq, pow_add]; ring
      · -- Bound P' ≤ 6 * (r + 1) * w * A_r
        set A := totBranch L_base t (r + 1) / F_loss
        obtain ⟨hM_le_A, hA_pos, hle_2FA⟩ := hA_props (r + 1) (by omega) hr
        have hMstep_le : stepLogBound L_base dNext k ≤ M_max := by
          have hst_def : stepLogBound L_base dNext k =
              2 * (L_base * 3 ^ (dNext + 1)) + Nat.log 2 k + 2 := stepLogBound_eq L_base dNext k
          have hd_le : 3 ^ (dNext + 1) ≤ 3 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
          have h1 : L_base * 3 ^ (dNext + 1) ≤ L₀ := Nat.mul_le_mul_left L_base hd_le
          have hk_le_m : k ≤ 2 ^ L₀ := le_trans hk_hi (totBranch_le_m L_base t r)
          have hlogk : Nat.log 2 k ≤ L₀ := by
            calc Nat.log 2 k ≤ Nat.log 2 (2 ^ L₀) := Nat.log_mono_right hk_le_m
              _ = L₀ := Nat.log_pow (by omega : 1 < 2) L₀
          rw [hst_def]
          dsimp only [M_max]
          omega
        have hAsq_ge : totBranch L_base t r * (S + m) * M_max ≤ A ^ 2 := by
          have hE_ge : L_base ≤ L_base * 3 ^ dNext :=
            Nat.le_mul_of_pos_right L_base (Nat.one_le_pow dNext 3 (by omega))
          have hmul : (4 * F_loss ^ 2) * (totBranch L_base t r * (S + m) * M_max) ≤
              (4 * F_loss ^ 2) * A ^ 2 := by
            calc (4 * F_loss ^ 2) * (totBranch L_base t r * (S + m) * M_max)
                ≤ (4 * F_loss ^ 2) * (totBranch L_base t r * (S + m) * M_max ^ 2) := by
                  have hmsq : M_max ≤ M_max ^ 2 := by
                    rw [sq]; exact Nat.le_mul_of_pos_left _ hM_pos
                  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmsq)
              _ = totBranch L_base t r * (4 * F_loss ^ 2 * (S + m) * M_max ^ 2) := by ring
              _ ≤ totBranch L_base t r * (m * 2 ^ L_base) := Nat.mul_le_mul_left _ hBound
              _ ≤ totBranch L_base t r * (m * 2 ^ (L_base * 3 ^ dNext)) :=
                  Nat.mul_le_mul_left _
                    (Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by omega) hE_ge))
              _ = totBranch L_base t r * m * 2 ^ (L_base * 3 ^ dNext) := by ring
              _ = (totBranch L_base t (r + 1)) ^ 2 := (totBranch_sq_eq hr_lt).symm
              _ ≤ (2 * F_loss * A) ^ 2 := Nat.pow_le_pow_left hle_2FA 2
              _ = (4 * F_loss ^ 2) * A ^ 2 := by ring
          exact Nat.le_of_mul_le_mul_left hmul (by positivity)
        have hkD_le : k * stepDeg L_base S dNext k ≤ 2 * A := by
          set M := stepLogBound L_base dNext k
          set s := Nat.sqrt ((S / k + 1) * M)
          have hks_sq : (k * s) ^ 2 ≤ A ^ 2 := by
            calc (k * s) ^ 2 = k ^ 2 * (s * s) := by ring
              _ ≤ k ^ 2 * ((S / k + 1) * M) := Nat.mul_le_mul_left _ (Nat.sqrt_le _)
              _ = k * (k * (S / k) + k) * M := by ring
              _ ≤ k * (S + k) * M :=
                  Nat.mul_le_mul_right M (Nat.mul_le_mul_left k
                    (Nat.add_le_add_right (Nat.mul_div_le S k) k))
              _ ≤ totBranch L_base t r * (S + m) * M_max := by
                  have hkm : k ≤ m := le_trans hk_hi (totBranch_le_m L_base t r)
                  exact Nat.mul_le_mul (Nat.mul_le_mul hk_hi (Nat.add_le_add_left hkm S)) hMstep_le
              _ ≤ A ^ 2 := hAsq_ge
          have hks_le : k * s ≤ A := by
            by_contra hgt
            have : A ^ 2 < (k * s) ^ 2 := Nat.pow_lt_pow_left (by omega) (by omega)
            omega
          have hk_sq : k ^ 2 ≤ A ^ 2 := by
            have hkm : k ≤ m := le_trans hk_hi (totBranch_le_m L_base t r)
            calc k ^ 2 = k * k * 1 := by ring
              _ ≤ totBranch L_base t r * (S + m) * M_max :=
                  Nat.mul_le_mul (Nat.mul_le_mul hk_hi (le_trans hkm (Nat.le_add_left m S))) hM_pos
              _ ≤ A ^ 2 := hAsq_ge
          have hk_le_A : k ≤ A := by
            by_contra hgt
            have : A ^ 2 < k ^ 2 := Nat.pow_lt_pow_left (by omega) (by omega)
            omega
          have hstep_eq : stepDeg L_base S dNext k = s + 1 := stepDeg_eq L_base S dNext k
          rw [hstep_eq, Nat.mul_add, mul_one]
          omega
        have hPprev_le : P ≤ 6 * r * w * A := by
          refine le_trans hP_hi ?_
          exact Nat.mul_le_mul_left _ (Nat.div_le_div_right (totBranch_mono (Nat.le_succ r)))
        have hstep_le : 1 + (2 * k * stepDeg L_base S dNext k + stepLogBound L_base dNext k) * w ≤
            6 * w * A := by
          have h1 : 2 * k * stepDeg L_base S dNext k + stepLogBound L_base dNext k ≤ 5 * A := by
            have h2kD : 2 * k * stepDeg L_base S dNext k = 2 * (k * stepDeg L_base S dNext k) := by
              ring
            omega
          have h2 : (2 * k * stepDeg L_base S dNext k + stepLogBound L_base dNext k) * w ≤
              5 * A * w := Nat.mul_le_mul_right w h1
          have h3 : 1 ≤ w * A := Nat.mul_pos hw hA_pos
          have h56 : 5 * A * w + w * A = 6 * w * A := by ring
          omega
        dsimp only [P']
        calc P + 1 + (2 * k * stepDeg L_base S dNext k + stepLogBound L_base dNext k) * w
            = P + (1 + (2 * k * stepDeg L_base S dNext k + stepLogBound L_base dNext k) * w) := by
              omega
          _ ≤ 6 * r * w * A + 6 * w * A := Nat.add_le_add hPprev_le hstep_le
          _ = 6 * (r + 1) * w * A := by ring
  obtain ⟨kt, Pt, _, _, hkt_lo, hPt_hi, ⟨stEnd⟩⟩ := hiter t le_rfl
  rw [Nat.sub_self] at stEnd
  have hfinal := hP_to_k t kt Pt ht le_rfl hkt_lo hPt_hi
  have h2L : 1 ≤ 2 ^ L_base := Nat.one_le_pow L_base 2 (by omega)
  have hlt : Pt * 8 ^ t < kt * 2 ^ L_base := by
    have h8pos : 0 < 8 ^ t := by positivity
    have hkt_le : kt ≤ kt * 2 ^ L_base := Nat.le_mul_of_pos_right kt h2L
    have h32 : 32 * 8 ^ t * (Pt + 1) = 32 * (Pt * 8 ^ t) + 32 * 8 ^ t := by ring
    omega
  exact roundState_zero_contra stEnd (Nat.one_le_pow t 8 (by omega)) hlt

/-- **Non-asymptotic Pătrașcu–Thorup static predecessor lower bound**:
under the explicit bound `4 * F_loss ^ 2 * (S + m) * M_max ^ 2 ≤ m * 2 ^ L_base`, no deterministic
static cell-probe data structure using `S` cells of `w`-bit words and `t` worst-case probes can
answer `Cslib.DataStructure.OrderedSet.predecessor` on subsets `X ⊆ [2, u]` of size `≤ m`,
where `L₀ = L_base * 3 ^ t`, `m = 2 ^ L₀`, and `u ≥ 2 ^ (4 * L₀ + 1) + 1`. -/
theorem predecessor_cellProbe_lower_bound_of_bound {L_base S w t m u : ℕ}
    (hL : 1 ≤ L_base) (hS : 0 < S) (hw : 1 ≤ w) (ht : 1 ≤ t)
    (hm : 2 ^ (L_base * 3 ^ t) ≤ m)
    (hu : 2 ^ (4 * (L_base * 3 ^ t) + 1) + 1 ≤ u)
    (hBound :
      let L₀ := L_base * 3 ^ t
      let m' := 2 ^ L₀
      let M_max := 3 * L₀ + 2
      let F_loss := 256 * t * w * 2 ^ (11 * t + 3 * t ^ 2)
      4 * F_loss ^ 2 * (S + m') * M_max ^ 2 ≤ m' * 2 ^ L_base)
    (pds : StaticCellProbeDS
      { X : Finset ℕ // X.card ≤ m ∧ ∀ x ∈ X, 2 ≤ x ∧ x ≤ u } ℕ (Option ℕ) S w t)
    (hcorrect : ∀ X, ∀ x ≤ u,
      pds.answer X x = Cslib.DataStructure.OrderedSet.predecessor X.1 (x + 1)) : False := by
  let encodeInst : RecDB L_base t → { X : Finset ℕ // X.card ≤ m ∧ ∀ x ∈ X, 2 ≤ x ∧ x ≤ u } :=
    fun Y =>
      let hsp := RecDB.encodePred_spec Y
      ⟨Y.encodePred, le_trans hsp.1 hm, fun z hz =>
        ⟨(hsp.2.1 z hz).1, le_trans (hsp.2.1 z hz).2 hu⟩⟩
  let roTree : Fin (2 ^ bitLen L_base t) → ReadOnlyTree S w Bool := fun x =>
    ReadOnlyTree.ofProbeTree (fun _ => none)
      ((fun opt : Option ℕ => match opt with | none => false | some z => decide (z % 2 = 1)) <$>
        pds.query (2 * x.val + 3))
  have hro_depth : ∀ x, (roTree x).depth ≤ t := fun x => by
    calc (roTree x).depth
        ≤ ((fun opt : Option ℕ =>
              match opt with | none => false | some z => decide (z % 2 = 1)) <$>
            pds.query (2 * x.val + 3)).depth := ReadOnlyTree.ofProbeTree_depth_le _ _
      _ = (pds.query (2 * x.val + 3)).depth := ProbeTree.depth_map _ _
      _ ≤ t := pds.depth_le _
  let st0 : RoundState L_base S w t 1 0 1 := {
    U := fun _ => Finset.univ
    hU_dense := fun _ => by simp
    trees := fun _ x => roTree x
    hdepth := fun _ x => hro_depth x
    F := Finset.univ
    hF_dense := by simp
    mem := fun Y => pds.table (encodeInst (Y 0))
    hcorrect := fun Y _ i x _ hxVal => by
      have hi0 : i = 0 := Fin.eq_zero i
      subst hi0
      dsimp only [roTree]
      rw [ReadOnlyTree.ofProbeTree_eval (fun _ => none) _ (pds.table (encodeInst (Y 0)))
        (pds.table (encodeInst (Y 0))) (fun _ => rfl)]
      simp only [ProbeTree.eval, ProbeTree.run_map]
      have hq_le : 2 * x.val + 3 ≤ u := by
        have hxlt : x.val < 2 ^ bitLen L_base t := x.isLt
        have hpow : 2 ^ (4 * (L_base * 3 ^ t) + 1) = 2 * 2 ^ bitLen L_base t := by
          have hb : 4 * (L_base * 3 ^ t) = bitLen L_base t := by
            rw [bitLen_eq_four_mul_pow]; ring
          rw [hb, pow_succ]; ring
        omega
      have hans : (pds.query (2 * x.val + 3)).eval (pds.table (encodeInst (Y 0))) =
          Cslib.DataStructure.OrderedSet.predecessor (Y 0).encodePred (2 * x.val + 3 + 1) := by
        rw [← StaticCellProbeDS.answer_eq]
        exact hcorrect (encodeInst (Y 0)) (2 * x.val + 3) hq_le
      change (match (pds.query (2 * x.val + 3)).eval (pds.table (encodeInst (Y 0))) with
        | none => false | some z => decide (z % 2 = 1)) = (Y 0).evalColor x
      rw [hans]
      obtain ⟨z, hz_pred, hz_col⟩ := (RecDB.encodePred_spec (Y 0)).2.2 x hxVal
      rw [hz_pred]
      exact hz_col
  }
  exact roundState_iter_contra hL hS hw ht hBound st0

/-! ### Section 3: Asymptotic `Ω(log log u)` and `Ω(log log n)` Lower Bounds -/

private theorem sq_le_two_pow {a : ℕ} (ha : 4 ≤ a) : a ^ 2 ≤ 2 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2 k]
    have h1 : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    nlinarith

private theorem mul_log_le_self {M x : ℕ} (h16 : 16 ≤ x) (hM : M ^ 2 ≤ x) :
    M * Nat.log 2 x ≤ x := by
  set a := Nat.log 2 x
  have ha4 : 4 ≤ a := by
    have : Nat.log 2 (2 ^ 4) ≤ Nat.log 2 x := Nat.log_mono_right (by omega)
    rwa [Nat.log_pow (by omega : 1 < 2) 4] at this
  have hasq : a ^ 2 ≤ x := le_trans (sq_le_two_pow ha4) (Nat.pow_log_le_self 2 (by omega))
  by_cases h : a ≤ M
  · calc M * a ≤ M * M := Nat.mul_le_mul_left M h
      _ = M ^ 2 := (sq M).symm
      _ ≤ x := hM
  · calc M * a ≤ a * a := Nat.mul_le_mul_right a (by omega)
      _ = a ^ 2 := (sq a).symm
      _ ≤ x := hasq

private theorem quad_le_pow9 {t : ℕ} (ht : 2 ≤ t) : 22 * t + 6 * t ^ 2 ≤ 3 ^ (2 * t) := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : 3 ^ (2 * (k + 1)) = 9 * 3 ^ (2 * k) := by
      have : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [this, pow_add]; ring
    rw [hstep]
    have h1 : 22 * (k + 1) + 6 * (k + 1) ^ 2 ≤ 9 * (22 * k + 6 * k ^ 2) := by nlinarith
    omega

/-- **Asymptotic Pătrașcu–Thorup (`[PT2007]`) static predecessor lower bound**:
for any polynomial-space parameters `C_s, K` and word-size constant `C_w`, there exists an explicit
threshold `m_min` such that for every `m ≥ m_min` and universe `u ≥ 2 ^ (4 * Nat.log 2 m + 1) + 1`,
every deterministic static cell-probe data structure solving `OrderedSet.predecessor` on subsets
`X ⊆ [2, u]` of size `≤ m` using `S ≤ C_s * m * (Nat.log 2 m + 1) ^ K` cells of
`w ≤ C_w * (Nat.log 2 m + 1)` bits requires `Nat.log 3 (Nat.log 2 m) / 4 < t` cell probes. -/
theorem predecessor_cellProbe_omega_loglog (C_s K C_w : ℕ) :
    ∃ m_min : ℕ, ∀ {m u S w t : ℕ},
      m_min ≤ m →
      2 ^ (4 * Nat.log 2 m + 1) + 1 ≤ u →
      0 < S → 1 ≤ w →
      S ≤ C_s * m * (Nat.log 2 m + 1) ^ K →
      w ≤ C_w * (Nat.log 2 m + 1) →
      (pds : StaticCellProbeDS
        { X : Finset ℕ // X.card ≤ m ∧ ∀ x ∈ X, 2 ≤ x ∧ x ≤ u } ℕ (Option ℕ) S w t) →
      (∀ X, ∀ x ≤ u,
        pds.answer X x = Cslib.DataStructure.OrderedSet.predecessor X.1 (x + 1)) →
      Nat.log 3 (Nat.log 2 m) / 4 < t := by
  let C_const := Nat.log 2 (C_w ^ 2 * (2 * C_s + 1) + 1) + 1
  let B_min := max 500 (max (8 * (K + 7) + 4) (8 * (C_const + 2 * (K + 7) + 80))) ^ 2
  let L_min := max (3 ^ 16) (B_min * B_min)
  refine ⟨2 ^ L_min, ?_⟩
  intro m u S w t hm hu hS hw hS_le hw_le pds hcorrect
  set L := Nat.log 2 m
  have hL_ge : L_min ≤ L := by
    have := Nat.log_mono_right (b := 2) hm
    rwa [Nat.log_pow (by omega : 1 < 2) L_min] at this
  have hL_pos : 3 ^ 16 ≤ L := le_trans (le_max_left _ _) hL_ge
  have hL_ge_Bsq : B_min * B_min ≤ L := le_trans (le_max_right _ _) hL_ge
  have hBmin_ge : 500 ^ 2 ≤ B_min := Nat.pow_le_pow_left (le_max_left _ _) 2
  by_contra hle_t
  push Not at hle_t
  -- Lift probe bound to t' = max 1 t ≤ Nat.log 3 L / 4 (so 1 ≤ t' and pds has depth ≤ t').
  set t' := max 1 t
  have ht'1 : 1 ≤ t' := le_max_left 1 t
  have ht'_le_log : t' ≤ Nat.log 3 L / 4 := by
    have hlog_ge : 16 ≤ Nat.log 3 L := by
      have := Nat.log_mono_right (b := 3) hL_pos
      rwa [Nat.log_pow (by omega : 1 < 3) 16] at this
    dsimp only [t']
    omega
  have h4t'_le : 3 ^ (4 * t') ≤ L := by
    calc 3 ^ (4 * t') ≤ 3 ^ (Nat.log 3 L) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ L := Nat.pow_log_le_self 3 (by omega)
  set L_base := L / 3 ^ t'
  set L₀ := L_base * 3 ^ t'
  set r := L - L₀
  have h3t'_pos : 0 < 3 ^ t' := by positivity
  have h3t'_ge3 : 3 ≤ 3 ^ t' := by
    calc 3 = 3 ^ 1 := (pow_one 3).symm
      _ ≤ 3 ^ t' := Nat.pow_le_pow_right (by omega) ht'1
  have hLbase_ge_3cube : 3 ^ (3 * t') ≤ L_base := by
    rw [Nat.le_div_iff_mul_le h3t'_pos, ← pow_add]
    have : 3 * t' + t' = 4 * t' := by omega
    rwa [this]
  have hLbase_ge_Bmin : B_min ≤ L_base := by
    have h1 : 3 ^ t' ≤ L_base := by
      calc 3 ^ t' ≤ 3 ^ (3 * t') := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ L_base := hLbase_ge_3cube
    have h2 : L < (L_base + 1) * 3 ^ t' := by
      rw [mul_comm]; exact Nat.lt_mul_div_succ L h3t'_pos
    have h3 : B_min * B_min < (L_base + 1) * L_base := by
      calc B_min * B_min ≤ L := hL_ge_Bsq
        _ < (L_base + 1) * 3 ^ t' := h2
        _ ≤ (L_base + 1) * L_base := Nat.mul_le_mul_left _ h1
    by_contra hlt
    have : (L_base + 1) * L_base ≤ B_min * B_min := by nlinarith
    omega
  have hr_lt : r < 3 ^ t' := by
    have h1 : L_base * 3 ^ t' ≤ L := by rw [mul_comm]; exact Nat.mul_div_le L (3 ^ t')
    have h2 : L < (L_base + 1) * 3 ^ t' := by rw [mul_comm]; exact Nat.lt_mul_div_succ L h3t'_pos
    have h3 : (L_base + 1) * 3 ^ t' = L₀ + 3 ^ t' := by dsimp only [L₀]; ring
    dsimp only [r, L₀] at h1 h3 ⊢
    omega
  have hL0_le : L₀ ≤ L := by
    dsimp only [L₀]
    rw [mul_comm]
    exact Nat.mul_div_le L (3 ^ t')
  have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hm'_le_m : 2 ^ L₀ ≤ m :=
    le_trans (Nat.pow_le_pow_right (by omega) hL0_le) (Nat.pow_log_le_self 2 (by omega))
  have hu'_le_u : 2 ^ (4 * L₀ + 1) + 1 ≤ u :=
    le_trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) (by omega)) 1) hu
  -- Lift pds from depth ≤ t to depth ≤ t'.
  let pds' : StaticCellProbeDS
      { X : Finset ℕ // X.card ≤ m ∧ ∀ x ∈ X, 2 ≤ x ∧ x ≤ u } ℕ (Option ℕ) S w t' :=
    { table := pds.table
      query := pds.query
      depth_le := fun q => le_trans (pds.depth_le q) (le_max_right 1 t) }
  -- Verify the single non-asymptotic inequality for (L_base, t', S, w).
  have hBound :
      let m' := 2 ^ L₀
      let M_max := 3 * L₀ + 2
      let F_loss := 256 * t' * w * 2 ^ (11 * t' + 3 * t' ^ 2)
      4 * F_loss ^ 2 * (S + m') * M_max ^ 2 ≤ m' * 2 ^ L_base := by
    dsimp only
    set m' := 2 ^ L₀
    set M_max := 3 * L₀ + 2
    set F_loss := 256 * t' * w * 2 ^ (11 * t' + 3 * t' ^ 2)
    have hm_lt : m < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) m
    have hm_le_r : m ≤ 2 ^ (r + 1) * m' := by
      have hLr : L + 1 = (r + 1) + L₀ := by dsimp only [r]; omega
      rw [← pow_add, ← hLr]
      exact le_of_lt hm_lt
    have hSm'_le : S + m' ≤ (2 * C_s + 1) * (L + 1) ^ K * 2 ^ r * m' := by
      have h1 : S ≤ C_s * (2 ^ (r + 1) * m') * (L + 1) ^ K :=
        le_trans hS_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C_s hm_le_r))
      have h2 : C_s * (2 ^ (r + 1) * m') * (L + 1) ^ K =
          2 * C_s * (L + 1) ^ K * 2 ^ r * m' := by rw [pow_succ]; ring
      have h3 : 1 ≤ (L + 1) ^ K * 2 ^ r :=
        Nat.mul_pos (Nat.one_le_pow K (L + 1) (by omega)) (by positivity)
      have h4 : m' ≤ (L + 1) ^ K * 2 ^ r * m' := Nat.le_mul_of_pos_left m' h3
      rw [h2] at h1
      calc S + m' ≤ 2 * C_s * (L + 1) ^ K * 2 ^ r * m' + (L + 1) ^ K * 2 ^ r * m' :=
            Nat.add_le_add h1 h4
        _ = (2 * C_s + 1) * (L + 1) ^ K * 2 ^ r * m' := by ring
    have ht'_le_L1 : t' ≤ L + 1 := by
      have : t' ≤ 3 ^ (4 * t') := by
        calc t' ≤ 4 * t' := by omega
          _ ≤ 3 ^ (4 * t') := Nat.le_of_lt (Nat.lt_pow_self (by omega : 1 < 3))
      omega
    have hM_le : M_max ≤ 4 * (L + 1) := by dsimp only [M_max]; omega
    have hFsq_le : F_loss ^ 2 ≤ 2 ^ (16 + 22 * t' + 6 * t' ^ 2) * C_w ^ 2 * (L + 1) ^ 4 := by
      have htw : t' * w ≤ C_w * (L + 1) ^ 2 := by
        calc t' * w ≤ (L + 1) * (C_w * (L + 1)) := Nat.mul_le_mul ht'_le_L1 hw_le
          _ = C_w * (L + 1) ^ 2 := by ring
      dsimp only [F_loss]
      calc (256 * t' * w * 2 ^ (11 * t' + 3 * t' ^ 2)) ^ 2
          = 256 ^ 2 * (t' * w) ^ 2 * (2 ^ (11 * t' + 3 * t' ^ 2)) ^ 2 := by ring
        _ ≤ 256 ^ 2 * (C_w * (L + 1) ^ 2) ^ 2 * (2 ^ (11 * t' + 3 * t' ^ 2)) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left htw 2))
        _ = 2 ^ 16 * 2 ^ (22 * t' + 6 * t' ^ 2) * C_w ^ 2 * (L + 1) ^ 4 := by
            rw [← pow_mul, show 256 ^ 2 = 2 ^ 16 from by norm_num]
            have : (11 * t' + 3 * t' ^ 2) * 2 = 22 * t' + 6 * t' ^ 2 := by ring
            rw [this]; ring
        _ = 2 ^ (16 + 22 * t' + 6 * t' ^ 2) * C_w ^ 2 * (L + 1) ^ 4 := by
            rw [← pow_add, show 16 + (22 * t' + 6 * t' ^ 2) = 16 + 22 * t' + 6 * t' ^ 2 by ring]
    have hconst_lt : C_w ^ 2 * (2 * C_s + 1) ≤ 2 ^ C_const := by
      have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (C_w ^ 2 * (2 * C_s + 1) + 1)
      dsimp only [C_const]; omega
    have hL1_lt : L + 1 ≤ (L_base + 1) ^ 2 := by
      have h1 : 3 ^ t' ≤ L_base := le_trans (Nat.pow_le_pow_right (by omega) (by omega))
        hLbase_ge_3cube
      have h2 : L < (L_base + 1) * 3 ^ t' := by rw [mul_comm]; exact Nat.lt_mul_div_succ L h3t'_pos
      have h3 : L < (L_base + 1) * L_base := lt_of_lt_of_le h2 (Nat.mul_le_mul_left _ h1)
      nlinarith
    have hL1_pow2 : L + 1 ≤ 2 ^ (2 * (Nat.log 2 (L_base + 1) + 1)) := by
      have h1 : L_base + 1 < 2 ^ (Nat.log 2 (L_base + 1) + 1) :=
        Nat.lt_pow_succ_log_self (by omega : 1 < 2) (L_base + 1)
      calc L + 1 ≤ (L_base + 1) ^ 2 := hL1_lt
        _ ≤ (2 ^ (Nat.log 2 (L_base + 1) + 1)) ^ 2 := Nat.pow_le_pow_left (le_of_lt h1) 2
        _ = 2 ^ (2 * (Nat.log 2 (L_base + 1) + 1)) := by rw [← pow_mul, mul_comm]
    -- Bound the exponent sum strictly below L_base:
    have hexp_le_Lbase :
        22 + 22 * t' + 6 * t' ^ 2 + C_const +
          (K + 6) * (2 * (Nat.log 2 (L_base + 1) + 1)) + r ≤ L_base := by
      have hpart1 : 22 * t' + 6 * t' ^ 2 ≤ L_base / 4 := by
        by_cases ht1 : t' = 1
        · rw [ht1]; omega
        · have hq := quad_le_pow9 (by omega : 2 ≤ t')
          have h9 : 9 * 3 ^ (2 * t') ≤ 3 ^ (3 * t') := by
            rw [show (9 : ℕ) = 3 ^ 2 from by norm_num, ← pow_add]
            exact Nat.pow_le_pow_right (by omega) (by omega)
          omega
      have hpart2 : r ≤ L_base / 4 := by
        have h9 : 9 * 3 ^ t' ≤ 3 ^ (3 * t') := by
          rw [show (9 : ℕ) = 3 ^ 2 from by norm_num, ← pow_add]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hpart3 : (K + 6) * (2 * Nat.log 2 (L_base + 1)) ≤ L_base / 4 + 1 := by
        let M_c := 8 * (K + 6)
        have hMc_sq : M_c ^ 2 ≤ L_base + 1 := by
          have h1 : M_c ≤ max 500 (max (8 * (K + 7) + 4) (8 * (C_const + 2 * (K + 7) + 80))) := by
            dsimp only [M_c]
            have : 8 * (K + 6) ≤ 8 * (K + 7) + 4 := by omega
            exact le_trans this (le_trans (le_max_left _ _) (le_max_right _ _))
          have h2 : M_c ^ 2 ≤ B_min := Nat.pow_le_pow_left h1 2
          omega
        have hml := mul_log_le_self (M := M_c) (x := L_base + 1) (by omega) hMc_sq
        dsimp only [M_c] at hml
        have hrew : (K + 6) * (2 * Nat.log 2 (L_base + 1)) * 4 =
            8 * (K + 6) * Nat.log 2 (L_base + 1) := by ring
        omega
      have hpart4 : 23 + C_const + 2 * (K + 6) ≤ L_base / 4 := by
        have h1 : 8 * (C_const + 2 * (K + 7) + 80) ≤
            max 500 (max (8 * (K + 7) + 4) (8 * (C_const + 2 * (K + 7) + 80))) :=
          le_trans (le_max_right _ _) (le_max_right _ _)
        have h2 : 8 * (C_const + 2 * (K + 7) + 80) ≤ B_min := by
          have hsq := Nat.pow_le_pow_left h1 2
          have hle_sq : 8 * (C_const + 2 * (K + 7) + 80) ≤
              (8 * (C_const + 2 * (K + 7) + 80)) ^ 2 := by
            rw [sq]; exact Nat.le_mul_of_pos_left _ (by omega)
          exact le_trans hle_sq hsq
        omega
      have hdist : (K + 6) * (2 * (Nat.log 2 (L_base + 1) + 1)) =
          (K + 6) * (2 * Nat.log 2 (L_base + 1)) + 2 * (K + 6) := by ring
      omega
    have hcoeff : 4 * F_loss ^ 2 * ((2 * C_s + 1) * (L + 1) ^ K * 2 ^ r) * M_max ^ 2 ≤
        2 ^ L_base := by
      calc 4 * F_loss ^ 2 * ((2 * C_s + 1) * (L + 1) ^ K * 2 ^ r) * M_max ^ 2
          ≤ 4 * (2 ^ (16 + 22 * t' + 6 * t' ^ 2) * C_w ^ 2 * (L + 1) ^ 4) *
              ((2 * C_s + 1) * (L + 1) ^ K * 2 ^ r) * (4 * (L + 1)) ^ 2 := by
            refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left hM_le 2)
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hFsq_le)
        _ = 64 * 2 ^ (16 + 22 * t' + 6 * t' ^ 2) * (C_w ^ 2 * (2 * C_s + 1)) *
              (L + 1) ^ (K + 6) * 2 ^ r := by
            have hpow_k : (L + 1) ^ 4 * (L + 1) ^ K * (L + 1) ^ 2 = (L + 1) ^ (K + 6) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            calc 4 * (2 ^ (16 + 22 * t' + 6 * t' ^ 2) * C_w ^ 2 * (L + 1) ^ 4) *
                  ((2 * C_s + 1) * (L + 1) ^ K * 2 ^ r) * (4 * (L + 1)) ^ 2
                = 64 * 2 ^ (16 + 22 * t' + 6 * t' ^ 2) * (C_w ^ 2 * (2 * C_s + 1)) *
                    ((L + 1) ^ 4 * (L + 1) ^ K * (L + 1) ^ 2) * 2 ^ r := by ring
              _ = 64 * 2 ^ (16 + 22 * t' + 6 * t' ^ 2) * (C_w ^ 2 * (2 * C_s + 1)) *
                    (L + 1) ^ (K + 6) * 2 ^ r := by rw [hpow_k]
        _ ≤ 2 ^ 6 * 2 ^ (16 + 22 * t' + 6 * t' ^ 2) * 2 ^ C_const *
              (2 ^ (2 * (Nat.log 2 (L_base + 1) + 1))) ^ (K + 6) * 2 ^ r := by
            rw [show (64 : ℕ) = 2 ^ 6 from by norm_num]
            refine Nat.mul_le_mul_right _ ?_
            refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left hL1_pow2 (K + 6))
            exact Nat.mul_le_mul_left _ hconst_lt
        _ = 2 ^ (22 + 22 * t' + 6 * t' ^ 2 + C_const +
              (K + 6) * (2 * (Nat.log 2 (L_base + 1) + 1)) + r) := by
            rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
            congr 1; ring
        _ ≤ 2 ^ L_base := Nat.pow_le_pow_right (by omega) hexp_le_Lbase
    calc 4 * F_loss ^ 2 * (S + m') * M_max ^ 2
        ≤ 4 * F_loss ^ 2 * ((2 * C_s + 1) * (L + 1) ^ K * 2 ^ r * m') * M_max ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hSm'_le)
      _ = m' * (4 * F_loss ^ 2 * ((2 * C_s + 1) * (L + 1) ^ K * 2 ^ r) * M_max ^ 2) := by ring
      _ ≤ m' * 2 ^ L_base := Nat.mul_le_mul_left m' hcoeff
  exact predecessor_cellProbe_lower_bound_of_bound (by omega) hS hw ht'1
    hm'_le_m hu'_le_u hBound pds' fun X x hx => by
      rw [StaticCellProbeDS.answer_eq, ← StaticCellProbeDS.answer_eq pds]
      exact hcorrect X x hx

private def hugePow (k : ℕ) : ℕ := 2 ^ (3 ^ k)

private theorem hugePow_pos (k : ℕ) : 0 < hugePow k := by
  unfold hugePow; positivity

private theorem log_hugePow (k : ℕ) : Nat.log 2 (hugePow k) = 3 ^ k :=
  Nat.log_pow (by decide : 1 < 2) (3 ^ k)

/-- **Theorem 1(b) query-time lower bound (`lmco` version)** (`thm:overall_results`,
`main.tex:129,137-140`):
for any `d · (log d)^{O(1)}`-space bound (`C_s, K`) and `O(log n)`-bit word size (`C_w`), there
exists `m_min` such that for every `m ≥ m_min`, on strings of length `n = 2 * u^2`
(`u = 2 ^ (4 * Nat.log 2 m + 1) + 1`, `q = 2`, `d ≤ 8 * m`), any static cell-probe data structure
solving `lmco` in `S ≤ C_s * (8 * m) * (Nat.log 2 (8 * m) + 1) ^ K` cells of
`w ≤ C_w * (Nat.log 2 n + 1)` bits requires `Nat.log 3 (Nat.log 2 n) / 5 < t` probes
(i.e. `Ω(log log n)` query time). -/
theorem query_time_lower_bound_lmco (C_s K C_w : ℕ) :
    ∃ m_min : ℕ, ∀ {m S w t : ℕ},
      m_min ≤ m →
      0 < S → 1 ≤ w →
      let u := 2 ^ (4 * Nat.log 2 m + 1) + 1
      let n := 2 * u * u
      S ≤ C_s * (8 * m) * (Nat.log 2 (8 * m) + 1) ^ K →
      w ≤ C_w * (Nat.log 2 n + 1) →
      (ds : StaticCellProbeDS { str : List IncAlpha // str.length = n ∧
        paramD str incQ ≤ 8 * m } ℕ ℕ S w t) →
      (∀ str, ∀ q ≤ n, ds.answer str q = lmco str.1 incQ q) →
      Nat.log 3 (Nat.log 2 m) / 4 < t ∧ Nat.log 3 (Nat.log 2 n) / 5 < t := by
  let C_s' := 8 * C_s * 4 ^ K
  let C_w' := 10 * C_w
  obtain ⟨m₀, hm₀⟩ := predecessor_cellProbe_omega_loglog C_s' K C_w'
  refine ⟨max m₀ (hugePow 10), ?_⟩
  intro m S w t hm hS hw u n hS_le hw_le ds hcorrect
  have hm_ge₀ : m₀ ≤ m := le_trans (le_max_left _ _) hm
  have hm_ge_big : hugePow 10 ≤ m := le_trans (le_max_right _ _) hm
  have hm_pos : 0 < m := lt_of_lt_of_le (hugePow_pos 10) hm_ge_big
  set L := Nat.log 2 m
  have hL_ge : 3 ^ 10 ≤ L := by
    have := Nat.log_mono_right (b := 2) hm_ge_big
    rwa [log_hugePow] at this
  have hL_ge6 : 6 ≤ L := le_trans (by norm_num : 6 ≤ 3 ^ 10) hL_ge
  have hlog8m : Nat.log 2 (8 * m) + 1 ≤ 4 * (L + 1) := by
    have hm_lt : m < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) m
    have h8m : 8 * m < 2 ^ (L + 4) := by
      have : 2 ^ (L + 4) = 8 * 2 ^ (L + 1) := by
        rw [show L + 4 = (L + 1) + 3 from by omega, pow_add]; ring
      omega
    have hlt := Nat.log_lt_of_lt_pow (by omega) h8m
    omega
  have hS'_le : S ≤ C_s' * m * (L + 1) ^ K := by
    calc S ≤ C_s * (8 * m) * (Nat.log 2 (8 * m) + 1) ^ K := hS_le
      _ ≤ C_s * (8 * m) * (4 * (L + 1)) ^ K :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog8m K)
      _ = (8 * C_s * 4 ^ K) * m * (L + 1) ^ K := by rw [mul_pow]; ring
  have hlogn_le : Nat.log 2 n + 1 ≤ 9 * L := by
    have hu_le : u ≤ 2 ^ (4 * L + 2) := by
      change 2 ^ (4 * L + 1) + 1 ≤ 2 ^ (4 * L + 2)
      have h1 : 1 ≤ 2 ^ (4 * L + 1) := Nat.one_le_pow _ 2 (by omega)
      have h2 : 2 ^ (4 * L + 2) = 2 * 2 ^ (4 * L + 1) := by
        rw [show 4 * L + 2 = (4 * L + 1) + 1 from by omega, pow_succ']
      omega
    have hn_lt : n < 2 ^ (8 * L + 6) := by
      dsimp only [n]
      calc 2 * u * u ≤ 2 * 2 ^ (4 * L + 2) * 2 ^ (4 * L + 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 hu_le) hu_le
        _ = 2 ^ (8 * L + 5) := by
            rw [mul_assoc, ← pow_add, ← pow_succ']
            congr 1; omega
        _ < 2 ^ (8 * L + 6) := Nat.pow_lt_pow_right (by omega) (by omega)
    have hlt := Nat.log_lt_of_lt_pow (by dsimp only [n, u]; positivity) hn_lt
    omega
  have hw'_le : w ≤ C_w' * (L + 1) := by
    calc w ≤ C_w * (Nat.log 2 n + 1) := hw_le
      _ ≤ C_w * (9 * L) := Nat.mul_le_mul_left C_w hlogn_le
      _ ≤ (10 * C_w) * (L + 1) := by nlinarith
  obtain ⟨pds, hpds⟩ := predecessor_reduction_lmco ds hcorrect
  have hlt_m : Nat.log 3 L / 4 < t := hm₀ hm_ge₀ le_rfl hS hw hS'_le hw'_le pds hpds
  have hlog3n : Nat.log 3 (Nat.log 2 n) ≤ Nat.log 3 L + 2 := by
    have h9L : 9 * L = (L * 3) * 3 := by ring
    calc Nat.log 3 (Nat.log 2 n) ≤ Nat.log 3 (9 * L) := Nat.log_mono_right (by omega)
      _ = Nat.log 3 ((L * 3) * 3) := by rw [h9L]
      _ = Nat.log 3 (L * 3) + 1 := Nat.log_mul_base (by omega : 1 < 3) (by positivity)
      _ = Nat.log 3 L + 2 := by
          rw [Nat.log_mul_base (by omega : 1 < 3) (by omega)]
  have hlog3L_ge : 10 ≤ Nat.log 3 L := by
    have := Nat.log_mono_right (b := 3) hL_ge
    rwa [Nat.log_pow (by omega : 1 < 3) 10] at this
  exact ⟨hlt_m, by omega⟩

/-- **Theorem 1(b) query-time lower bound (`co` version)** (`thm:overall_results`,
`main.tex:129,137-140`):
for any `d · (log d)^{O(1)}`-space bound (`C_s, K`) and `O(log n)`-bit word size (`C_w`, with
`n + 1 < 2 ^ w`), there exists `m_min` such that for every `m ≥ m_min`, on strings of length
`n = 2 * u^2` (`u = 2 ^ (4 * Nat.log 2 m + 1) + 1`, `q = 2`, `d ≤ 8 * m`), any static cell-probe
data structure solving `co` in `S ≤ C_s * (8 * m) * (Nat.log 2 (8 * m) + 1) ^ K` cells of
`w ≤ C_w * (Nat.log 2 n + 1)` bits requires `Nat.log 3 (Nat.log 2 n) / 10 < t` probes
(i.e. `Ω(log log n)` query time). -/
theorem query_time_lower_bound_co (C_s K C_w : ℕ) :
    ∃ m_min : ℕ, ∀ {m S w t : ℕ},
      m_min ≤ m →
      1 ≤ w →
      let u := 2 ^ (4 * Nat.log 2 m + 1) + 1
      let n := 2 * u * u
      n + 1 < 2 ^ w →
      S ≤ C_s * (8 * m) * (Nat.log 2 (8 * m) + 1) ^ K →
      w ≤ C_w * (Nat.log 2 n + 1) →
      (ds : StaticCellProbeDS { str : List IncAlpha // str.length = n ∧
        paramD str incQ ≤ 8 * m } ℕ ℕ S w t) →
      (∀ str, ∀ q ≤ n, ds.answer str q = co str.1 incQ q) →
      Nat.log 3 (Nat.log 2 m) / 4 < 2 * t + 1 ∧ Nat.log 3 (Nat.log 2 n) / 10 < t := by
  let C_s' := 8 * C_s * 4 ^ K + 1
  let C_w' := 10 * C_w
  obtain ⟨m₀, hm₀⟩ := predecessor_cellProbe_omega_loglog C_s' K C_w'
  refine ⟨max m₀ (hugePow 20), ?_⟩
  intro m S w t hm hw u n hw_fit hS_le hw_le ds hcorrect
  have hm_ge₀ : m₀ ≤ m := le_trans (le_max_left _ _) hm
  have hm_ge_big : hugePow 20 ≤ m := le_trans (le_max_right _ _) hm
  have hm_pos : 0 < m := lt_of_lt_of_le (hugePow_pos 20) hm_ge_big
  set L := Nat.log 2 m
  have hL_ge : 3 ^ 20 ≤ L := by
    have := Nat.log_mono_right (b := 2) hm_ge_big
    rwa [log_hugePow] at this
  have hL_ge6 : 6 ≤ L := le_trans (by norm_num : 6 ≤ 3 ^ 20) hL_ge
  have hlog8m : Nat.log 2 (8 * m) + 1 ≤ 4 * (L + 1) := by
    have hm_lt : m < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) m
    have h8m : 8 * m < 2 ^ (L + 4) := by
      have : 2 ^ (L + 4) = 8 * 2 ^ (L + 1) := by
        rw [show L + 4 = (L + 1) + 3 from by omega, pow_add]; ring
      omega
    have hlt := Nat.log_lt_of_lt_pow (by omega) h8m
    omega
  have hS'_le : S + 1 ≤ C_s' * m * (L + 1) ^ K := by
    have h1 : 1 ≤ m * (L + 1) ^ K :=
      Nat.mul_pos hm_pos (Nat.one_le_pow K (L + 1) (by omega))
    calc S + 1 ≤ C_s * (8 * m) * (Nat.log 2 (8 * m) + 1) ^ K + m * (L + 1) ^ K :=
          Nat.add_le_add hS_le h1
      _ ≤ C_s * (8 * m) * (4 * (L + 1)) ^ K + m * (L + 1) ^ K :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog8m K)) _
      _ = (8 * C_s * 4 ^ K + 1) * m * (L + 1) ^ K := by rw [mul_pow]; ring
  have hlogn_le : Nat.log 2 n + 1 ≤ 9 * L := by
    have hu_le : u ≤ 2 ^ (4 * L + 2) := by
      change 2 ^ (4 * L + 1) + 1 ≤ 2 ^ (4 * L + 2)
      have h1 : 1 ≤ 2 ^ (4 * L + 1) := Nat.one_le_pow _ 2 (by omega)
      have h2 : 2 ^ (4 * L + 2) = 2 * 2 ^ (4 * L + 1) := by
        rw [show 4 * L + 2 = (4 * L + 1) + 1 from by omega, pow_succ']
      omega
    have hn_lt : n < 2 ^ (8 * L + 6) := by
      dsimp only [n]
      calc 2 * u * u ≤ 2 * 2 ^ (4 * L + 2) * 2 ^ (4 * L + 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 hu_le) hu_le
        _ = 2 ^ (8 * L + 5) := by
            rw [mul_assoc, ← pow_add, ← pow_succ']
            congr 1; omega
        _ < 2 ^ (8 * L + 6) := Nat.pow_lt_pow_right (by omega) (by omega)
    have hlt := Nat.log_lt_of_lt_pow (by dsimp only [n, u]; positivity) hn_lt
    omega
  have hw'_le : w ≤ C_w' * (L + 1) := by
    calc w ≤ C_w * (Nat.log 2 n + 1) := hw_le
      _ ≤ C_w * (9 * L) := Nat.mul_le_mul_left C_w hlogn_le
      _ ≤ (10 * C_w) * (L + 1) := by nlinarith
  obtain ⟨pds, hpds⟩ := predecessor_reduction_co hw_fit ds hcorrect
  have hlt_m : Nat.log 3 L / 4 < 2 * t + 1 :=
    hm₀ hm_ge₀ le_rfl (Nat.succ_pos S) hw hS'_le hw'_le pds hpds
  have hlog3n : Nat.log 3 (Nat.log 2 n) ≤ Nat.log 3 L + 2 := by
    have h9L : 9 * L = (L * 3) * 3 := by ring
    calc Nat.log 3 (Nat.log 2 n) ≤ Nat.log 3 (9 * L) := Nat.log_mono_right (by omega)
      _ = Nat.log 3 ((L * 3) * 3) := by rw [h9L]
      _ = Nat.log 3 (L * 3) + 1 := Nat.log_mul_base (by omega : 1 < 3) (by positivity)
      _ = Nat.log 3 L + 2 := by
          rw [Nat.log_mul_base (by omega : 1 < 3) (by omega)]
  have hlog3L_ge : 20 ≤ Nat.log 3 L := by
    have := Nat.log_mono_right (b := 3) hL_ge
    rwa [Nat.log_pow (by omega : 1 < 3) 20] at this
  exact ⟨hlt_m, by omega⟩

end Papers.arxiv_2206_10383
