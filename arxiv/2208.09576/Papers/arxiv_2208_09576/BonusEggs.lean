module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harold R. Parks, Dean C. Wills, "Two eggs
   any style -- generalizing egg-drop experiments", arXiv:2208.09576,
   https://arxiv.org/abs/2208.09576, DOI: https://doi.org/10.2478/rmm-2025-0001. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09576.StandardReplacement
public import Papers.arxiv_2208_09576.Ballot
import Mathlib.Data.Rat.Cast.Defs

/-!
# Bonus Eggs, Tree Leaf Counts, and Theorem 3.8

Formalization of the Bonus Eggs tree-counting formulas from Subsection 3.3 (Figure 5,
Theorem 3.8) and the Bonus Eggs row of Table 2 (Figure 2) of Harold R. Parks and Dean C. Wills,
"Two eggs any style -- generalizing egg-drop experiments" (`arXiv:2208.09576v1`), in Lean with
standard axioms.

## Main declarations

- `eggsAlongPath`, `bonusZeroLeavesFrom`, `bonusPosLeavesFrom`, `bonusZeroLeaves`,
  `bonusPosLeaves`: remaining egg counts along root-to-leaf paths and exact zero-egg and
  positive-egg leaf counts wired directly to `shapeLeaves (eggShapeTree .bonus k d)` via
  `bonusZeroLeaves_eq_tree_count` and `bonusPosLeaves_eq_tree_count`.
- `bonusZeroLeaves_eq_zero_of_lt`, `bonusPosLeaves_eq_two_pow_of_lt`,
  `maxEggDropFloors_bonus_iff_of_lt`: Theorem 3.8 in the saturated regime `d < k`.
- `bonusZeroLeaves_eq_of_pos`, `bonusPosLeaves_eq_of_pos`, `bonusEggDropHeight_eq_of_pos`,
  `bonusZeroLeaves_cast_eq_of_pos`, `bonusEggDropHeight_cast_eq_of_pos`,
  `maxEggDropFloors_bonus_iff_of_pos`: Theorem 3.8 in the regime `1 ≤ k`, `k ≤ d` (in `ℕ`,
  exact `ℚ`-valued divisions, and end-to-end decision-tree solvability).
- `bonusZeroLeaves_zero_zero`, `bonusZeroLeaves_zero_k`, `bonusPosLeaves_zero_k`,
  `eggDropHeight_bonus_zero_k`: exact `k = 0` boundary values contradicting the unguarded `k = 0`
  specialization of Theorem 3.8.
- `bonusZeroLeaves_succ_sub_eq_depth_count`, `bonusZeroLeaves_one_odd_sub_even`,
  `fig5_bonus_new_zero_leaves_catalan`, `table2_bonus_exact`: exact Catalan count of new zero-egg
  leaves at odd depths `2r + 1` for `k = 1` (Figure 5) and Table 2 values (`k = 2, 3, 4`,
  `1 ≤ d ≤ 8`).
-/

public section

namespace Papers.arxiv_2208_09576

/-! ### Bonus Eggs Leaf Counts `Z_k(d)` and `M_k(d)` and Tree-Leaf Wiring -/

/-- Number of remaining eggs after following path `p` from `e` eggs under `(rule, k)`. -/
def eggsAlongPath (rule : EggRule) (k : ℕ) : ℕ → NodePos → ℕ
  | e, [] => e
  | e, d :: ps => eggsAlongPath rule k (rule.nextEggs k e d) ps

@[simp, grind =] theorem eggsAlongPath_nil (rule : EggRule) (k e : ℕ) :
    eggsAlongPath rule k e [] = e := by rfl
@[simp, grind =] theorem eggsAlongPath_cons (rule : EggRule) (k e : ℕ) (d : Bool)
    (ps : NodePos) :
    eggsAlongPath rule k e (d :: ps) = eggsAlongPath rule k (rule.nextEggs k e d) ps := by rfl

/-- Number of leaves in `eggShapeTreeFrom .bonus k e d` with `0` remaining eggs. -/
def bonusZeroLeavesFrom : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | e + 1, d + 1 => bonusZeroLeavesFrom e d + bonusZeroLeavesFrom (e + 2) d

@[simp, grind =] theorem bonusZeroLeavesFrom_zero_eggs (d : ℕ) :
    bonusZeroLeavesFrom 0 d = 1 := by cases d <;> rfl
@[simp, grind =] theorem bonusZeroLeavesFrom_succ_zero (e : ℕ) :
    bonusZeroLeavesFrom (e + 1) 0 = 0 := by rfl
@[simp, grind =] theorem bonusZeroLeavesFrom_succ_succ (e d : ℕ) :
    bonusZeroLeavesFrom (e + 1) (d + 1) =
      bonusZeroLeavesFrom e d + bonusZeroLeavesFrom (e + 2) d := by rfl

/-- Number of leaves in `eggShapeTreeFrom .bonus k e d` with at least `1` remaining egg. -/
def bonusPosLeavesFrom : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 1
  | e + 1, d + 1 => bonusPosLeavesFrom e d + bonusPosLeavesFrom (e + 2) d

@[simp, grind =] theorem bonusPosLeavesFrom_zero_eggs (d : ℕ) :
    bonusPosLeavesFrom 0 d = 0 := by cases d <;> rfl
@[simp, grind =] theorem bonusPosLeavesFrom_succ_zero (e : ℕ) :
    bonusPosLeavesFrom (e + 1) 0 = 1 := by rfl
@[simp, grind =] theorem bonusPosLeavesFrom_succ_succ (e d : ℕ) :
    bonusPosLeavesFrom (e + 1) (d + 1) =
      bonusPosLeavesFrom e d + bonusPosLeavesFrom (e + 2) d := by rfl

/-- `Z_k(d)` (Theorem 3.8): leaves with zero remaining eggs in the Bonus Eggs tree of depth `d`
starting with `k` eggs. -/
def bonusZeroLeaves (k d : ℕ) : ℕ :=
  bonusZeroLeavesFrom k d

theorem bonusZeroLeaves_def : bonusZeroLeaves = bonusZeroLeavesFrom := by rfl
@[simp] theorem bonusZeroLeaves_apply (k d : ℕ) :
    bonusZeroLeaves k d = bonusZeroLeavesFrom k d := by rfl

/-- `M_k(d)` (Theorem 3.8): leaves with positive remaining eggs in the Bonus Eggs tree of depth
`d` starting with `k` eggs. -/
def bonusPosLeaves (k d : ℕ) : ℕ :=
  bonusPosLeavesFrom k d

theorem bonusPosLeaves_def : bonusPosLeaves = bonusPosLeavesFrom := by rfl
@[simp] theorem bonusPosLeaves_apply (k d : ℕ) :
    bonusPosLeaves k d = bonusPosLeavesFrom k d := by rfl

private theorem eggShapeTreeFrom_zero_depth (rule : EggRule) (k e : ℕ) :
    eggShapeTreeFrom rule k e 0 = .nil := rfl
private theorem eggShapeTreeFrom_zero_eggs (rule : EggRule) (k d : ℕ) :
    eggShapeTreeFrom rule k 0 d = .nil := by cases d <;> rfl
private theorem eggShapeTreeFrom_succ_succ (rule : EggRule) (k e d : ℕ) :
    eggShapeTreeFrom rule k (e + 1) (d + 1) =
      .node () (eggShapeTreeFrom rule k (rule.nextEggs k (e + 1) false) d)
        (eggShapeTreeFrom rule k (rule.nextEggs k (e + 1) true) d) := rfl
private theorem shapeLeaves_nil : shapeLeaves .nil = [[]] := rfl
private theorem shapeLeaves_node (l r : BinaryTree Unit) :
    shapeLeaves (.node () l r) =
      (shapeLeaves l).map (false :: ·) ++ (shapeLeaves r).map (true :: ·) := rfl

private theorem eggShapeTreeFrom_bonus_countP (P : ℕ → Bool) (f : ℕ → ℕ → ℕ)
    (hf0 : ∀ d, f 0 d = if P 0 then 1 else 0)
    (hf1 : ∀ e, f (e + 1) 0 = if P (e + 1) then 1 else 0)
    (hfs : ∀ e d, f (e + 1) (d + 1) = f e d + f (e + 2) d) (k e d : ℕ) :
    f e d = (shapeLeaves (eggShapeTreeFrom .bonus k e d)).countP
      (fun p ↦ P (eggsAlongPath .bonus k e p)) := by
  induction d generalizing e with
  | zero => rw [eggShapeTreeFrom_zero_depth, shapeLeaves_nil]; cases e <;> simp [hf0, hf1]
  | succ d ih => cases e with
    | zero => rw [eggShapeTreeFrom_zero_eggs, shapeLeaves_nil]; simp [hf0]
    | succ e =>
        simp only [hfs, eggShapeTreeFrom_succ_succ, EggRule.nextEggs_bonus_false,
          EggRule.nextEggs_bonus_true, Nat.add_sub_cancel, shapeLeaves_node, List.countP_append,
          List.countP_map]
        rw [ih e, ih (e + 2)]; rfl

/-- `bonusZeroLeavesFrom e d` literally counts the leaves of `eggShapeTreeFrom .bonus k e d`
with `0` remaining eggs. -/
theorem bonusZeroLeavesFrom_eq_tree_count (k e d : ℕ) :
    bonusZeroLeavesFrom e d =
      (shapeLeaves (eggShapeTreeFrom .bonus k e d)).countP
        (fun p ↦ decide (eggsAlongPath .bonus k e p = 0)) :=
  eggShapeTreeFrom_bonus_countP (fun x ↦ decide (x = 0)) bonusZeroLeavesFrom
    (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ _ ↦ rfl) k e d

/-- `bonusPosLeavesFrom e d` literally counts the leaves of `eggShapeTreeFrom .bonus k e d`
with `> 0` remaining eggs. -/
theorem bonusPosLeavesFrom_eq_tree_count (k e d : ℕ) :
    bonusPosLeavesFrom e d =
      (shapeLeaves (eggShapeTreeFrom .bonus k e d)).countP
        (fun p ↦ decide (0 < eggsAlongPath .bonus k e p)) :=
  eggShapeTreeFrom_bonus_countP (fun x ↦ decide (0 < x)) bonusPosLeavesFrom
    (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ _ ↦ rfl) k e d

/-- `bonusZeroLeaves k d` literally counts the leaves of `eggShapeTree .bonus k d` with `0`
remaining eggs. -/
theorem bonusZeroLeaves_eq_tree_count (k d : ℕ) :
    bonusZeroLeaves k d =
      (shapeLeaves (eggShapeTree .bonus k d)).countP
        (fun p ↦ decide (eggsAlongPath .bonus k k p = 0)) :=
  bonusZeroLeavesFrom_eq_tree_count k k d

/-- `bonusPosLeaves k d` literally counts the leaves of `eggShapeTree .bonus k d` with `> 0`
remaining eggs. -/
theorem bonusPosLeaves_eq_tree_count (k d : ℕ) :
    bonusPosLeaves k d =
      (shapeLeaves (eggShapeTree .bonus k d)).countP
        (fun p ↦ decide (0 < eggsAlongPath .bonus k k p)) :=
  bonusPosLeavesFrom_eq_tree_count k k d

private theorem bonusZeroLeavesFrom_add_bonusPosLeavesFrom (k : ℕ) :
    ∀ (e d : ℕ), bonusZeroLeavesFrom e d + bonusPosLeavesFrom e d =
      eggDropLeavesFrom .bonus k e d
  | 0, d => by simp
  | _ + 1, 0 => by simp
  | e + 1, d + 1 => by
      have hstep : eggDropLeavesFrom .bonus k (e + 1) (d + 1) =
          eggDropLeavesFrom .bonus k e d + eggDropLeavesFrom .bonus k (e + 2) d := by
        rw [eggDropLeavesFrom_succ_succ, EggRule.nextEggs_bonus_false,
          EggRule.nextEggs_bonus_true, Nat.add_sub_cancel]
      simp only [bonusZeroLeavesFrom_succ_succ, bonusPosLeavesFrom_succ_succ, hstep]
      have ih1 := bonusZeroLeavesFrom_add_bonusPosLeavesFrom k e d
      have ih2 := bonusZeroLeavesFrom_add_bonusPosLeavesFrom k (e + 2) d
      omega

theorem bonusZeroLeaves_add_bonusPosLeaves (k d : ℕ) :
    bonusZeroLeaves k d + bonusPosLeaves k d = eggDropLeaves .bonus k d :=
  bonusZeroLeavesFrom_add_bonusPosLeavesFrom k k d

/-- Exact `k = 0` boundary values for Bonus Eggs (`0 = k ≤ d`): `Z_0(d) = 1`, `M_0(d) = 0`, and
`H_{B, 0}(d) = 0`, contradicting the `k = 0` specialization of Theorem 3.8 (`Z_0(d) = 0`). -/
theorem bonusZeroLeaves_zero_zero : bonusZeroLeaves 0 0 = 1 := by simp
theorem bonusZeroLeaves_zero_k (d : ℕ) : bonusZeroLeaves 0 d = 1 := by simp
theorem bonusPosLeaves_zero_k (d : ℕ) : bonusPosLeaves 0 d = 0 := by simp
theorem eggDropHeight_bonus_zero_k (d : ℕ) : eggDropHeight .bonus 0 d = 0 := by
  have h := bonusZeroLeaves_add_bonusPosLeaves 0 d
  rw [bonusZeroLeaves_zero_k, bonusPosLeaves_zero_k, eggDropLeaves_eq_height_succ] at h
  omega

/-! ### Theorem 3.8: Saturated Regime `d < k` and Main Regime `1 ≤ k`, `k ≤ d` -/

private theorem bonusZeroLeavesFrom_eq_zero_of_lt :
    ∀ {e d : ℕ}, d < e → bonusZeroLeavesFrom e d = 0
  | _ + 1, 0, _ => by rfl
  | 0, d, hlt => absurd hlt (Nat.not_lt_zero d)
  | e + 1, d + 1, hlt => by
      rw [bonusZeroLeavesFrom_succ_succ,
        bonusZeroLeavesFrom_eq_zero_of_lt (by omega : d < e),
        bonusZeroLeavesFrom_eq_zero_of_lt (by omega : d < e + 2)]

/-- Theorem 3.8 (`d < k` zero-egg leaves): when `d < k`, no leaf has `0` remaining eggs. -/
theorem bonusZeroLeaves_eq_zero_of_lt {k d : ℕ} (hdk : d < k) : bonusZeroLeaves k d = 0 :=
  bonusZeroLeavesFrom_eq_zero_of_lt hdk

/-- Theorem 3.8 (`d < k` positive-egg leaves): when `d < k`, all `2 ^ d` leaves still have
positive remaining eggs. -/
theorem bonusPosLeaves_eq_two_pow_of_lt {k d : ℕ} (hdk : d < k) :
    bonusPosLeaves k d = 2 ^ d := by
  have hsum := bonusZeroLeaves_add_bonusPosLeaves k d
  rw [bonusZeroLeaves_eq_zero_of_lt hdk, zero_add, eggDropLeaves_bonus_lt hdk] at hsum
  exact hsum

private theorem sum_Icc_split {a b c : ℕ} (hab : a ≤ b + 1) (hbc : b ≤ c) (f : ℕ → ℕ) :
    ∑ m ∈ Finset.Icc a c, f m =
      (∑ m ∈ Finset.Icc a b, f m) + ∑ m ∈ Finset.Icc (b + 1) c, f m := by
  have hsplit : Finset.Icc a c = Finset.Icc a b ∪ Finset.Icc (b + 1) c := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [hsplit, Finset.sum_union
    (Finset.disjoint_left.mpr (by intro x h1 h2; simp at h1 h2; omega))]

private theorem sum_Icc_zero_succ (n : ℕ) (f : ℕ → ℕ) :
    ∑ m ∈ Finset.Icc 0 n, f m = f 0 + ∑ m ∈ Finset.Icc 1 n, f m := by
  rw [sum_Icc_split (Nat.zero_le _) (Nat.zero_le _) f, Finset.Icc_self, Finset.sum_singleton]

private theorem sum_Icc_ge {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℕ) :
    ∑ m ∈ Finset.Icc a b, f m = ∑ m ∈ Finset.Icc 0 (b - a), f (m + a) := by
  have himg : Finset.Icc a b = (Finset.Icc 0 (b - a)).image (· + a) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_image]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨n - a, ⟨Nat.zero_le _, by omega⟩, Nat.sub_add_cancel h1⟩,
      fun ⟨m, ⟨_, hm2⟩, hmn⟩ ↦ by subst hmn; exact ⟨by omega, by omega⟩⟩
  rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h)]

private theorem bonusZeroLeavesFrom_eq_sum_ballot :
    ∀ (d e : ℕ), 1 ≤ e →
      bonusZeroLeavesFrom e d =
        if e ≤ d then ∑ m ∈ Finset.Icc 0 ((d - e) / 2), ballotSeqCount e m (m + e - 1)
        else 0 := by
  intro d
  induction d with
  | zero =>
      intro e he
      obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp he)
      simp
  | succ d ih =>
      intro e he
      obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp he)
      rw [Nat.succ_eq_add_one]
      simp only [bonusZeroLeavesFrom_succ_succ]
      by_cases hed : e' + 1 ≤ d + 1
      · simp only [hed, ↓reduceIte]
        have hstep_sum :
            ∑ m ∈ Finset.Icc 0 ((d + 1 - (e' + 1)) / 2),
              ballotSeqCount (e' + 1) m (m + (e' + 1) - 1) =
            (∑ m ∈ Finset.Icc 0 ((d + 1 - (e' + 1)) / 2),
              if m = 0 ∧ e' = 0 then 1
              else if 1 ≤ e' ∧ 1 ≤ m + e' then ballotSeqCount e' m (m + e' - 1) else 0) +
            (∑ m ∈ Finset.Icc 0 ((d + 1 - (e' + 1)) / 2),
              if 1 ≤ m then ballotSeqCount (e' + 2) (m - 1) (m + e') else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [show m + (e' + 1) - 1 = m + e' by omega]
          by_cases hm0 : m = 0 ∧ e' = 0
          · rcases hm0 with ⟨rfl, rfl⟩
            simp [ballotSeqCount_zero_zero]
          · have hs := ballotSeqCount_step (e := e' + 1) (a := m) (b := m + e')
              (by omega) (by omega)
            simp only [hm0, ↓reduceIte]
            simpa [Nat.add_sub_cancel] using hs
        rw [hstep_sum]
        have hleft :
            (∑ m ∈ Finset.Icc 0 ((d + 1 - (e' + 1)) / 2),
              if m = 0 ∧ e' = 0 then 1
              else if 1 ≤ e' ∧ 1 ≤ m + e' then ballotSeqCount e' m (m + e' - 1) else 0) =
            bonusZeroLeavesFrom e' d := by
          rcases Nat.eq_zero_or_pos e' with rfl | he'
          · rw [bonusZeroLeavesFrom_zero_eggs, sum_Icc_zero_succ]
            simp only [and_self, ↓reduceIte]
            rw [Finset.sum_eq_zero, add_zero]
            intro x hx
            have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
            simp [show x ≠ 0 by omega]
          · rw [ih e' he']
            simp only [show e' ≤ d by omega, ↓reduceIte,
              show (d + 1 - (e' + 1)) / 2 = (d - e') / 2 by omega]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            simp [show ¬ (m = 0 ∧ e' = 0) by omega, show 1 ≤ e' by omega,
              show 1 ≤ m + e' by omega]
        have hright :
            (∑ m ∈ Finset.Icc 0 ((d + 1 - (e' + 1)) / 2),
              if 1 ≤ m then ballotSeqCount (e' + 2) (m - 1) (m + e') else 0) =
            bonusZeroLeavesFrom (e' + 2) d := by
          rw [ih (e' + 2) (by omega)]
          by_cases he2 : e' + 2 ≤ d
          · simp only [he2, ↓reduceIte]
            rw [sum_Icc_zero_succ]
            simp only [show ¬ (1 ≤ (0 : ℕ)) by omega, ↓reduceIte, zero_add]
            rw [sum_Icc_ge (a := 1) (by omega),
              show (d + 1 - (e' + 1)) / 2 - 1 = (d - (e' + 2)) / 2 by omega]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
            congr 1; omega
          · simp only [he2, ↓reduceIte]
            rw [show (d + 1 - (e' + 1)) / 2 = 0 by omega, Finset.Icc_self, Finset.sum_singleton]
            simp
        rw [hleft, hright]
      · simp only [hed, show ¬ (e' ≤ d) by omega, show ¬ (e' + 2 ≤ d) by omega, ↓reduceIte,
          ih e' (by omega), ih (e' + 2) (by omega)]

private theorem bonusPosLeavesFrom_eq_sum_ballot :
    ∀ (d e : ℕ), 1 ≤ e →
      bonusPosLeavesFrom e d =
        ∑ n ∈ Finset.Icc 0 ((d + e - 1) / 2),
          if n ≤ d then ballotSeqCount e (d - n) n else 0 := by
  intro d
  induction d with
  | zero =>
      intro e he
      obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp he)
      rw [bonusPosLeavesFrom_succ_zero, Nat.zero_add, sum_Icc_zero_succ]
      simp only [le_refl, ↓reduceIte, Nat.sub_zero, ballotSeqCount_zero_zero]
      have h0 : ∑ n ∈ Finset.Icc 1 ((e' + 1 - 1) / 2),
          (if n ≤ 0 then ballotSeqCount (e' + 1) (0 - n) n else 0) = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          simp [show ¬ (n ≤ 0) by omega]
      rw [h0, add_zero]
  | succ d ih =>
      intro e he
      obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp he)
      rw [Nat.succ_eq_add_one]
      simp only [bonusPosLeavesFrom_succ_succ]
      have hstep_sum :
          (∑ n ∈ Finset.Icc 0 ((d + 1 + (e' + 1) - 1) / 2),
            if n ≤ d + 1 then ballotSeqCount (e' + 1) (d + 1 - n) n else 0) =
          (∑ n ∈ Finset.Icc 0 ((d + 1 + (e' + 1) - 1) / 2),
            if n ≤ d + 1 ∧ 1 ≤ e' ∧ 1 ≤ n then ballotSeqCount e' (d + 1 - n) (n - 1) else 0) +
          (∑ n ∈ Finset.Icc 0 ((d + 1 + (e' + 1) - 1) / 2),
            if n ≤ d then ballotSeqCount (e' + 2) (d - n) n else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        by_cases hnd : n ≤ d + 1
        · simp only [hnd, ↓reduceIte]
          have hs := ballotSeqCount_step (e := e' + 1) (a := d + 1 - n) (b := n)
            (by omega) (by omega)
          simp only [Nat.add_sub_cancel] at hs
          rw [hs]
          congr 1
          · by_cases he1 : 1 ≤ e'
            · by_cases hn1 : 1 ≤ n <;> simp [he1, hn1]
            · simp [he1]
          · by_cases hnd' : n ≤ d
            · simp [hnd', show 1 ≤ d + 1 - n by omega, show d + 1 - n - 1 = d - n by omega]
            · simp [hnd', show ¬ (1 ≤ d + 1 - n) by omega]
        · simp [hnd, show ¬ (n ≤ d) by omega]
      rw [hstep_sum]
      have hleft :
          (∑ n ∈ Finset.Icc 0 ((d + 1 + (e' + 1) - 1) / 2),
            if n ≤ d + 1 ∧ 1 ≤ e' ∧ 1 ≤ n then ballotSeqCount e' (d + 1 - n) (n - 1) else 0) =
          bonusPosLeavesFrom e' d := by
        rcases Nat.eq_zero_or_pos e' with rfl | he'
        · simp [bonusPosLeavesFrom_zero_eggs]
        · rw [ih e' he', sum_Icc_zero_succ]
          simp only [show ¬ (1 ≤ (0 : ℕ)) by omega, and_false, ↓reduceIte, zero_add]
          rw [sum_Icc_ge (a := 1) (by omega),
            show (d + 1 + (e' + 1) - 1) / 2 - 1 = (d + e' - 1) / 2 by omega]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          by_cases hrd : r ≤ d
          · simp [hrd, show 1 ≤ e' by omega, show r + 1 ≤ d + 1 by omega,
              show d + 1 - (r + 1) = d - r by omega]
          · simp [hrd]
      have hright :
          (∑ n ∈ Finset.Icc 0 ((d + 1 + (e' + 1) - 1) / 2),
            if n ≤ d then ballotSeqCount (e' + 2) (d - n) n else 0) =
          bonusPosLeavesFrom (e' + 2) d := by
        rw [ih (e' + 2) (by omega),
          show (d + 1 + (e' + 1) - 1) / 2 = (d + (e' + 2) - 1) / 2 by omega]
      rw [hleft, hright]

private theorem choose_le_choose_of_le_half {d a b : ℕ} (hab : a ≤ b) (hb : 2 * b ≤ d) :
    Nat.choose d a ≤ Nat.choose d b := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction r with
  | zero => simp
  | succ r ih =>
      have hle1 : Nat.choose d a ≤ Nat.choose d (a + r) := ih (by omega) (by omega)
      have hsucc := Nat.choose_succ_right_eq d (a + r)
      have hle_mul : Nat.choose d (a + r) * (a + r + 1) ≤
          Nat.choose d (a + r) * (d - (a + r)) := Nat.mul_le_mul_left _ (by omega)
      rw [← hsucc] at hle_mul
      exact le_trans hle1 (by simpa [Nat.add_assoc] using
        Nat.le_of_mul_le_mul_right hle_mul (Nat.succ_pos _))

private theorem choose_le_choose_of_symm {d a b : ℕ} (hab : a ≤ b) (hsym : a + b ≤ d) :
    Nat.choose d a ≤ Nat.choose d b := by
  by_cases hb : 2 * b ≤ d
  · exact choose_le_choose_of_le_half hab hb
  · rw [← Nat.choose_symm (by omega : b ≤ d)]
    exact choose_le_choose_of_le_half (by omega) (by omega)

/-- Theorem 3.8 (Part 1, `Z_k(d)`): for `1 ≤ k` and `k ≤ d`, the number of leaves with zero
remaining eggs in the Bonus Eggs tree of depth `d` starting with `k` eggs is
`∑ m ∈ Finset.Icc 0 ((d - k) / 2), k * Nat.choose (2 * m + k) m / (2 * m + k)`. -/
theorem bonusZeroLeaves_eq_of_pos {k d : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) :
    bonusZeroLeaves k d =
      ∑ m ∈ Finset.Icc 0 ((d - k) / 2), k * Nat.choose (2 * m + k) m / (2 * m + k) := by
  rw [bonusZeroLeaves_apply, bonusZeroLeavesFrom_eq_sum_ballot d k hk]
  simp only [hkd, ↓reduceIte]
  exact Finset.sum_congr rfl fun m _ ↦ ballotSeqCount_catalan_term hk

/-- Theorem 3.8 (Part 2, `M_k(d)`): for `1 ≤ k` and `k ≤ d`, the number of leaves with positive
remaining eggs in the Bonus Eggs tree of depth `d` starting with `k` eggs is
`∑ n ∈ Finset.Icc ((d - k + 1) / 2) ((d - k + 1) / 2 + k - 1), Nat.choose d n`. -/
theorem bonusPosLeaves_eq_of_pos {k d : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) :
    bonusPosLeaves k d =
      ∑ n ∈ Finset.Icc ((d - k + 1) / 2) ((d - k + 1) / 2 + k - 1), Nat.choose d n := by
  rw [bonusPosLeaves_apply, bonusPosLeavesFrom_eq_sum_ballot d k hk]
  have hnStar_le_d : (d + k - 1) / 2 ≤ d := by omega
  have hbeta2 : (d + k - 1) / 2 = (d - k + 1) / 2 + k - 1 := by omega
  set nStar := (d + k - 1) / 2
  have hkn_iff : k ≤ nStar ↔ k ≤ (d + k - 1) / 2 := Iff.rfl
  clear_value nStar
  have h1 : (∑ n ∈ Finset.Icc 0 nStar,
      if n ≤ d then ballotSeqCount k (d - n) n else 0) =
      ∑ n ∈ Finset.Icc 0 nStar,
        if n < k then Nat.choose d n else Nat.choose d n - Nat.choose d (n - k) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_le : n ≤ nStar := (Finset.mem_Icc.mp hn).2
    simp only [le_trans hn_le hnStar_le_d, ↓reduceIte]
    rw [ballotSeqCount_eq_of_pos hk (by omega), show d - n + n = d by omega]
  rw [h1]
  by_cases hkn : k ≤ nStar
  · have hk_le_div : k ≤ (d + k - 1) / 2 := hkn_iff.mp hkn
    have hbeta1 : nStar - k + 1 = (d - k + 1) / 2 := by omega
    rw [sum_Icc_split (by omega : 0 ≤ k - 1 + 1) (by omega : k - 1 ≤ nStar),
      show k - 1 + 1 = k by omega]
    have hlow : (∑ n ∈ Finset.Icc 0 (k - 1),
        if n < k then Nat.choose d n else Nat.choose d n - Nat.choose d (n - k)) =
        ∑ n ∈ Finset.Icc 0 (k - 1), Nat.choose d n :=
      Finset.sum_congr rfl fun n hn ↦ by
        simp [show n < k by have := (Finset.mem_Icc.mp hn).2; omega]
    have hhigh : (∑ n ∈ Finset.Icc k nStar,
        if n < k then Nat.choose d n else Nat.choose d n - Nat.choose d (n - k)) =
        (∑ n ∈ Finset.Icc k nStar, Nat.choose d n) -
          ∑ n ∈ Finset.Icc k nStar, Nat.choose d (n - k) := by
      rw [show (∑ n ∈ Finset.Icc k nStar,
          if n < k then Nat.choose d n else Nat.choose d n - Nat.choose d (n - k)) =
          ∑ n ∈ Finset.Icc k nStar, (Nat.choose d n - Nat.choose d (n - k)) from
        Finset.sum_congr rfl fun n hn ↦ by
          simp [show ¬ (n < k) by have := (Finset.mem_Icc.mp hn).1; omega],
        Finset.sum_tsub_distrib]
      intro n hn
      rcases Finset.mem_Icc.mp hn with ⟨hnk, hn_le⟩
      exact choose_le_choose_of_symm (by omega) (by omega)
    have hshift : ∑ n ∈ Finset.Icc k nStar, Nat.choose d (n - k) =
        ∑ m ∈ Finset.Icc 0 (nStar - k), Nat.choose d m := by
      rw [sum_Icc_ge hkn]; exact Finset.sum_congr rfl fun m _ ↦ by simp
    have htot := sum_Icc_split (by omega : 0 ≤ k - 1 + 1) (by omega : k - 1 ≤ nStar)
      (Nat.choose d)
    rw [show k - 1 + 1 = k by omega] at htot
    have htot2 := sum_Icc_split (Nat.zero_le _) (Nat.sub_le nStar k) (Nat.choose d)
    have hle_sum : ∑ m ∈ Finset.Icc 0 (nStar - k), Nat.choose d m ≤
        ∑ n ∈ Finset.Icc k nStar, Nat.choose d n := by
      rw [sum_Icc_ge hkn]
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hm_le : m ≤ nStar - k := (Finset.mem_Icc.mp hm).2
      exact choose_le_choose_of_symm (by omega) (by omega)
    rw [hlow, hhigh, hshift, ← add_tsub_assoc_of_le hle_sum, ← htot, htot2,
      Nat.add_sub_cancel_left, hbeta1, hbeta2]
  · have hlow_all : (∑ n ∈ Finset.Icc 0 nStar,
        if n < k then Nat.choose d n else Nat.choose d n - Nat.choose d (n - k)) =
        ∑ n ∈ Finset.Icc 0 nStar, Nat.choose d n :=
      Finset.sum_congr rfl fun n hn ↦ by
        simp [show n < k by have := (Finset.mem_Icc.mp hn).2; omega]
    rw [hlow_all, ← hbeta2, show (d - k + 1) / 2 = 0 by omega]

/-- Theorem 3.8 (Part 3, `H_{B, k}(d)`): for `1 ≤ k` and `k ≤ d`, the maximum number of inner
nodes (tallest building height) for Bonus Eggs starting with `k` eggs and at most `d` drops is
`(∑ m ∈ Finset.Icc 1 ((d - k) / 2), k * Nat.choose (2 * m + k) m / (2 * m + k)) +
  ∑ n ∈ Finset.Icc ((d - k + 1) / 2) ((d - k + 1) / 2 + k - 1), Nat.choose d n`. -/
theorem bonusEggDropHeight_eq_of_pos {k d : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) :
    eggDropHeight .bonus k d =
      (∑ m ∈ Finset.Icc 1 ((d - k) / 2), k * Nat.choose (2 * m + k) m / (2 * m + k)) +
        ∑ n ∈ Finset.Icc ((d - k + 1) / 2) ((d - k + 1) / 2 + k - 1), Nat.choose d n := by
  have hsum := bonusZeroLeaves_add_bonusPosLeaves k d
  rw [bonusZeroLeaves_eq_of_pos hk hkd, bonusPosLeaves_eq_of_pos hk hkd,
    eggDropLeaves_eq_height_succ, sum_Icc_zero_succ] at hsum
  have hm0 : k * Nat.choose (2 * 0 + k) 0 / (2 * 0 + k) = 1 := by
    simp only [mul_zero, zero_add, Nat.choose_zero_right, mul_one, Nat.div_self hk]
  rw [hm0] at hsum; omega

/-- Exact rational-valued form of Theorem 3.8 (Part 1, `Z_k(d)`) for `1 ≤ k` and `k ≤ d`,
eliminating integer-division ambiguity via `ballotSeqCount_catalan_term_rat`. -/
theorem bonusZeroLeaves_cast_eq_of_pos {k d : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) :
    (bonusZeroLeaves k d : ℚ) =
      ∑ m ∈ Finset.Icc 0 ((d - k) / 2),
        ((k : ℚ) / (2 * m + k : ℚ)) * (Nat.choose (2 * m + k) m : ℚ) := by
  rw [bonusZeroLeaves_eq_of_pos hk hkd, Nat.cast_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← ballotSeqCount_catalan_term hk, ballotSeqCount_catalan_term_rat hk]

/-- Exact rational-valued form of Theorem 3.8 (Part 3, `H_{B, k}(d)`) for `1 ≤ k` and `k ≤ d`,
eliminating integer-division ambiguity via `ballotSeqCount_catalan_term_rat`. -/
theorem bonusEggDropHeight_cast_eq_of_pos {k d : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) :
    (eggDropHeight .bonus k d : ℚ) =
      (∑ m ∈ Finset.Icc 1 ((d - k) / 2),
        ((k : ℚ) / (2 * m + k : ℚ)) * (Nat.choose (2 * m + k) m : ℚ)) +
        ∑ n ∈ Finset.Icc ((d - k + 1) / 2) ((d - k + 1) / 2 + k - 1), (Nat.choose d n : ℚ) := by
  rw [bonusEggDropHeight_eq_of_pos hk hkd, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← ballotSeqCount_catalan_term hk, ballotSeqCount_catalan_term_rat hk]

/-- End-to-end solvability characterization for Bonus Eggs (`1 ≤ k`, `k ≤ d`): an `N`-story
building is solvable with `k` bonus eggs in at most `d` drops iff `N` is bounded by the
Theorem 3.8 formula. -/
theorem maxEggDropFloors_bonus_iff_of_pos {k d : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) (N : ℕ) :
    (∃ t : DecisionTree,
        SolvesProblem (EggDropProblem.mk .bonus k N).toDecisionProblem t ∧
        ValidEggSupplyAlong (EggDropProblem.mk .bonus k N).toDecisionProblem .bonus k t ∧
        ∀ ω : (EggDropProblem.mk .bonus k N).toDecisionProblem.Inst,
          t.dropsUsed
            ((EggDropProblem.mk .bonus k N).toDecisionProblem.experiment ω) ≤ d) ↔
      N ≤
        (∑ m ∈ Finset.Icc 1 ((d - k) / 2), k * Nat.choose (2 * m + k) m / (2 * m + k)) +
          ∑ n ∈ Finset.Icc ((d - k + 1) / 2) ((d - k + 1) / 2 + k - 1), Nat.choose d n := by
  rw [maxEggDropFloors_iff, bonusEggDropHeight_eq_of_pos hk hkd]

/-- End-to-end solvability characterization for Bonus Eggs (`d < k`): an `N`-story building is
solvable with `k` bonus eggs in at most `d` drops iff `N ≤ 2 ^ d - 1`. -/
theorem maxEggDropFloors_bonus_iff_of_lt {k d : ℕ} (hdk : d < k) (N : ℕ) :
    (∃ t : DecisionTree,
        SolvesProblem (EggDropProblem.mk .bonus k N).toDecisionProblem t ∧
        ValidEggSupplyAlong (EggDropProblem.mk .bonus k N).toDecisionProblem .bonus k t ∧
        ∀ ω : (EggDropProblem.mk .bonus k N).toDecisionProblem.Inst,
          t.dropsUsed
            ((EggDropProblem.mk .bonus k N).toDecisionProblem.experiment ω) ≤ d) ↔
      N ≤ 2 ^ d - 1 := by
  rw [maxEggDropFloors_iff, eggDropHeight_bonus_lt hdk]

/-! ### Exact Computations for Figure 5 and Table 2 (Bonus Eggs) -/

private theorem bonusZeroLeavesFrom_le_succ (e d : ℕ) :
    bonusZeroLeavesFrom e d ≤ bonusZeroLeavesFrom e (d + 1) := by
  induction d generalizing e with
  | zero => cases e <;> simp
  | succ d ih => cases e with
    | zero => simp
    | succ e => simp only [bonusZeroLeavesFrom_succ_succ]; exact Nat.add_le_add (ih e) (ih (e + 2))

private theorem bonusZeroLeavesFrom_succ_sub_eq_depth_count (k e d : ℕ) :
    bonusZeroLeavesFrom e (d + 1) - bonusZeroLeavesFrom e d =
      (shapeLeaves (eggShapeTreeFrom .bonus k e (d + 1))).countP
        (fun p ↦ decide (eggsAlongPath .bonus k e p = 0 ∧ p.length = d + 1)) := by
  induction d generalizing e with
  | zero => cases e with
    | zero => rw [eggShapeTreeFrom_zero_eggs, shapeLeaves_nil]; simp
    | succ e =>
        rw [bonusZeroLeavesFrom_succ_zero, Nat.sub_zero,
          bonusZeroLeavesFrom_eq_tree_count k (e + 1) 1, eggShapeTreeFrom_succ_succ,
          EggRule.nextEggs_bonus_false, EggRule.nextEggs_bonus_true, Nat.add_sub_cancel,
          eggShapeTreeFrom_zero_depth, eggShapeTreeFrom_zero_depth, shapeLeaves_node,
          shapeLeaves_nil]
        simp [List.countP_cons]
  | succ d ih => cases e with
    | zero => rw [eggShapeTreeFrom_zero_eggs, shapeLeaves_nil]; simp
    | succ e =>
        rw [bonusZeroLeavesFrom_succ_succ e (d + 1), bonusZeroLeavesFrom_succ_succ e d]
        have hsub :
            (bonusZeroLeavesFrom e (d + 1) + bonusZeroLeavesFrom (e + 2) (d + 1)) -
              (bonusZeroLeavesFrom e d + bonusZeroLeavesFrom (e + 2) d) =
            (bonusZeroLeavesFrom e (d + 1) - bonusZeroLeavesFrom e d) +
              (bonusZeroLeavesFrom (e + 2) (d + 1) - bonusZeroLeavesFrom (e + 2) d) := by
          have := bonusZeroLeavesFrom_le_succ e d
          have := bonusZeroLeavesFrom_le_succ (e + 2) d; omega
        rw [hsub, ih e, ih (e + 2)]
        simp only [eggShapeTreeFrom_succ_succ, EggRule.nextEggs_bonus_false,
          EggRule.nextEggs_bonus_true, Nat.add_sub_cancel, shapeLeaves_node, List.countP_append,
          List.countP_map]
        rfl

/-- Exact count of new zero-egg leaves occurring at depth `d + 1` in
`eggShapeTree .bonus k (d + 1)`. -/
theorem bonusZeroLeaves_succ_sub_eq_depth_count (k d : ℕ) :
    bonusZeroLeaves k (d + 1) - bonusZeroLeaves k d =
      (shapeLeaves (eggShapeTree .bonus k (d + 1))).countP
        (fun p ↦ decide (eggsAlongPath .bonus k k p = 0 ∧ p.length = d + 1)) :=
  bonusZeroLeavesFrom_succ_sub_eq_depth_count k k d

/-- Subsection 3.3 / Figure 5 (`\label{bonus.eggs}`): starting with `1` Bonus Egg, the count of
new zero-egg leaves occurring at depth `2r + 1` equals the `r`-th Catalan number `catalan r`. -/
theorem bonusZeroLeaves_one_odd_sub_even (r : ℕ) :
    bonusZeroLeaves 1 (2 * r + 1) - bonusZeroLeaves 1 (2 * r) = catalan r := by
  rw [bonusZeroLeaves_apply, bonusZeroLeaves_apply,
    bonusZeroLeavesFrom_eq_sum_ballot (2 * r + 1) 1 le_rfl,
    bonusZeroLeavesFrom_eq_sum_ballot (2 * r) 1 le_rfl]
  rcases r with _ | r
  · simp [ballotSeqCount_zero_zero]
  · have h1 : 1 ≤ 2 * (r + 1) + 1 := by omega
    have h2 : 1 ≤ 2 * (r + 1) := by omega
    simp only [h1, h2, ↓reduceIte,
      show (2 * (r + 1) + 1 - 1) / 2 = r + 1 by omega,
      show (2 * (r + 1) - 1) / 2 = r by omega]
    rw [sum_Icc_split (a := 0) (b := r) (c := r + 1) (Nat.zero_le _) (Nat.le_succ r),
      Finset.Icc_self, Finset.sum_singleton, Nat.add_sub_cancel_left]
    simpa [Nat.add_sub_cancel] using ballotSeqCount_one_self_eq_catalan (r + 1)

/-- Subsection 3.3 / Figure 5 (`\label{bonus.eggs}`): starting with `1` Bonus Egg, the counts of
new zero-egg leaves occurring at depths `1, 3, 5, 7, 9` (`2r + 1` for `r = 0, 1, 2, 3, 4`) equal
the first five Catalan numbers `1, 1, 2, 5, 14`. -/
theorem fig5_bonus_new_zero_leaves_catalan :
    [0, 1, 2, 3, 4].map (fun r ↦ bonusZeroLeaves 1 (2 * r + 1) - bonusZeroLeaves 1 (2 * r)) =
      [1, 1, 2, 5, 14] ∧
    [0, 1, 2, 3, 4].map catalan = [1, 1, 2, 5, 14] := by
  have hcat_list : [0, 1, 2, 3, 4].map catalan = [1, 1, 2, 5, 14] := by
    simp only [List.map_cons, List.map_nil, catalan_zero, catalan_one, catalan_two,
      catalan_three, catalan_eq_centralBinom_div 4]
    decide
  refine ⟨?_, hcat_list⟩
  simp only [List.map_cons, List.map_nil, bonusZeroLeaves_one_odd_sub_even]
  exact hcat_list

/-- Table 2 (`\label{all.table}`, Bonus Eggs rows for `k = 2, 3, 4` and `1 ≤ d ≤ 8`). -/
theorem table2_bonus_exact :
    [1, 2, 3, 4, 5, 6, 7, 8].map (eggDropHeight .bonus 2) =
      [1, 3, 6, 12, 22, 42, 77, 147] ∧
    [1, 2, 3, 4, 5, 6, 7, 8].map (eggDropHeight .bonus 3) =
      [1, 3, 7, 14, 28, 53, 103, 194] ∧
    [1, 2, 3, 4, 5, 6, 7, 8].map (eggDropHeight .bonus 4) =
      [1, 3, 7, 15, 30, 60, 116, 228] := by decide

end Papers.arxiv_2208_09576
