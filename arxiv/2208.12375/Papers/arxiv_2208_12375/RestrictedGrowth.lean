module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Galvin, Yufei Zhang, "Totally
   non-negativity of a family of change-of-basis matrices", arXiv:2208.12375,
   https://arxiv.org/abs/2208.12375, DOI: https://doi.org/10.1016/j.laa.2023.07.009. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.OfFn

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Restricted Growth Sequences and the $O(n^2)$ Testing Algorithm

This module formalizes both notions of restricted growth sequences relative to a reference
sequence `a : Fin n → R`, following Section 1 of Galvin and Zhang
(`main.tex`):

1. Cap-index recurrence `weaklyRestrictedCapIdx` and predicate `IsWeaklyRestrictedGrowth`, plus
   Arndt's specialization `isWeaklyRestrictedGrowth_nat_iff` for `a_i = i` on `ℕ`.
2. The $O(n^2)$ list-reduction algorithm `resGrowthState` / `resGrowthReport`, general predicate
   `IsRestrictedGrowth`, and quadratic operation bound `resGrowthOps_le`.

## Main declarations

- **Cap-index**: `Papers.arxiv_2208_12375.weaklyRestrictedCapIdx`,
  `Papers.arxiv_2208_12375.weaklyRestrictedCapIdx_le`,
  `Papers.arxiv_2208_12375.weaklyRestrictedCapIdx_mono`,
  `Papers.arxiv_2208_12375.IsWeaklyRestrictedGrowth`,
  `Papers.arxiv_2208_12375.isWeaklyRestrictedGrowth_iff`,
  `Papers.arxiv_2208_12375.isWeaklyRestrictedGrowth_nat_iff`.
- **General $O(n^2)$ algorithm**:
  `Papers.arxiv_2208_12375.removeFirstGE`, `Papers.arxiv_2208_12375.removeFirstGE_none_iff`,
  `Papers.arxiv_2208_12375.removeFirstGE_eq_some_iff`,
  `Papers.arxiv_2208_12375.resGrowthState`, `Papers.arxiv_2208_12375.resGrowthList`,
  `Papers.arxiv_2208_12375.resGrowthList_length`, `Papers.arxiv_2208_12375.resGrowthReport`,
  `Papers.arxiv_2208_12375.IsRestrictedGrowth`,
  `Papers.arxiv_2208_12375.exists_step_of_not_isRestrictedGrowth`,
  `Papers.arxiv_2208_12375.resGrowthOps`, `Papers.arxiv_2208_12375.resGrowthOps_le`.

## Source correspondence

Source file: `main.tex`, Section 1:
- `\label{def-res-growth}` (`main.tex:112-123`): `IsWeaklyRestrictedGrowth`,
  `isWeaklyRestrictedGrowth_iff`, `isWeaklyRestrictedGrowth_nat_iff`.
- `\label{alg-res-growth}`, `\label{def-res-growth-gen}` (`main.tex:134-150, 217`):
  `resGrowthState`, `resGrowthReport`, `IsRestrictedGrowth`, `resGrowthOps_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_12375

open Finset

section WeaklyRestrictedGrowth

variable {n : ℕ} {R : Type*} [LinearOrder R]

/-- The $0$-indexed cap pointer at step `i` for `a, e : Fin n → R`, starting at `0` and
incrementing by `1` at `i < n` precisely when `e_i` attains its current cap `a_{f(i)}`. -/
def weaklyRestrictedCapIdx (a e : Fin n → R) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    let prev := weaklyRestrictedCapIdx a e i
    if h : prev < n ∧ i < n then
      if e ⟨i, h.2⟩ = a ⟨prev, h.1⟩ then prev + 1 else prev
    else prev

/-- Initial value `weaklyRestrictedCapIdx a e 0 = 0`. -/
@[simp, grind =]
theorem weaklyRestrictedCapIdx_zero (a e : Fin n → R) : weaklyRestrictedCapIdx a e 0 = 0 := rfl

/-- Upper bound `weaklyRestrictedCapIdx a e i ≤ i` for every step `i`. -/
theorem weaklyRestrictedCapIdx_le (a e : Fin n → R) (i : ℕ) :
    weaklyRestrictedCapIdx a e i ≤ i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => simp only [weaklyRestrictedCapIdx]; split_ifs <;> omega

/-- Step recurrence for `weaklyRestrictedCapIdx`. -/
theorem weaklyRestrictedCapIdx_succ (a e : Fin n → R) (i : ℕ) :
    weaklyRestrictedCapIdx a e (i + 1) =
      if hi : i < n then
        if e ⟨i, hi⟩ = a ⟨weaklyRestrictedCapIdx a e i,
            lt_of_le_of_lt (weaklyRestrictedCapIdx_le a e i) hi⟩ then
          weaklyRestrictedCapIdx a e i + 1 else weaklyRestrictedCapIdx a e i
      else weaklyRestrictedCapIdx a e i := by
  simp only [weaklyRestrictedCapIdx]
  by_cases hi : i < n
  · simp [hi, lt_of_le_of_lt (weaklyRestrictedCapIdx_le a e i) hi]
  · simp [hi]

/-- Case-split characterization of `weaklyRestrictedCapIdx`. -/
theorem weaklyRestrictedCapIdx_def (a e : Fin n → R) (i : ℕ) :
    weaklyRestrictedCapIdx a e i = match i with
      | 0 => 0
      | k + 1 =>
        if hk : k < n then
          if e ⟨k, hk⟩ = a ⟨weaklyRestrictedCapIdx a e k,
              lt_of_le_of_lt (weaklyRestrictedCapIdx_le a e k) hk⟩ then
            weaklyRestrictedCapIdx a e k + 1 else weaklyRestrictedCapIdx a e k
        else weaklyRestrictedCapIdx a e k := by
  cases i with | zero => rfl | succ k => exact weaklyRestrictedCapIdx_succ a e k

/-- Step recurrence for `weaklyRestrictedCapIdx` when `i < n`. -/
theorem weaklyRestrictedCapIdx_succ_of_lt (a e : Fin n → R) {i : ℕ} (hi : i < n) :
    weaklyRestrictedCapIdx a e (i + 1) =
      if e ⟨i, hi⟩ = a ⟨weaklyRestrictedCapIdx a e i,
          lt_of_le_of_lt (weaklyRestrictedCapIdx_le a e i) hi⟩ then
        weaklyRestrictedCapIdx a e i + 1 else weaklyRestrictedCapIdx a e i := by
  rw [weaklyRestrictedCapIdx_succ, dite_eq_left hi]

/-- Stationary step for `weaklyRestrictedCapIdx` once `n ≤ i`. -/
theorem weaklyRestrictedCapIdx_succ_of_ge (a e : Fin n → R) {i : ℕ} (hi : n ≤ i) :
    weaklyRestrictedCapIdx a e (i + 1) = weaklyRestrictedCapIdx a e i := by
  rw [weaklyRestrictedCapIdx_succ, dite_eq_right (not_lt_of_ge hi)]

/-- At each step, `weaklyRestrictedCapIdx` increases by at most `1`. -/
theorem weaklyRestrictedCapIdx_succ_le_succ (a e : Fin n → R) (i : ℕ) :
    weaklyRestrictedCapIdx a e (i + 1) ≤ weaklyRestrictedCapIdx a e i + 1 := by
  rw [weaklyRestrictedCapIdx_succ]; split_ifs <;> omega

/-- Monotonicity of `weaklyRestrictedCapIdx` in the step index. -/
theorem weaklyRestrictedCapIdx_mono (a e : Fin n → R) : Monotone (weaklyRestrictedCapIdx a e) :=
  monotone_nat_of_le_succ fun i ↦ by rw [weaklyRestrictedCapIdx_succ]; split_ifs <;> omega

/-- Cap-based restricted growth predicate: every `e i` is at most its cap `a_{f(i)}`. -/
def IsWeaklyRestrictedGrowth (a e : Fin n → R) : Prop :=
  ∀ i : Fin n,
    e i ≤ a ⟨weaklyRestrictedCapIdx a e i.1, lt_of_le_of_lt (weaklyRestrictedCapIdx_le a e i.1) i.2⟩

/-- Definitional characterization of `IsWeaklyRestrictedGrowth`. -/
theorem isWeaklyRestrictedGrowth_def (a e : Fin n → R) :
    IsWeaklyRestrictedGrowth a e ↔ ∀ i : Fin n, e i ≤ a ⟨weaklyRestrictedCapIdx a e i.1,
      lt_of_le_of_lt (weaklyRestrictedCapIdx_le a e i.1) i.2⟩ := Iff.rfl

/-- Empty sequences trivially satisfy `IsWeaklyRestrictedGrowth`. -/
@[simp]
theorem isWeaklyRestrictedGrowth_fin_zero (a e : Fin 0 → R) : IsWeaklyRestrictedGrowth a e :=
  fun i ↦ Fin.elim0 i

/-- Uniqueness of any cap-index sequence `f : Fin n → Fin n` obeying `f 0 = 0`, the `<` vs `=`
update rules, and `∀ i, e i ≤ a (f i)`. -/
theorem eq_weaklyRestrictedCapIdx_of_cap_step {a e : Fin n → R} {f : Fin n → Fin n}
    (hf0 : ∀ hn : 0 < n, f ⟨0, hn⟩ = ⟨0, hn⟩)
    (hfstep : ∀ i : ℕ, ∀ hi : i + 1 < n,
      (e ⟨i, Nat.lt_of_succ_lt hi⟩ < a (f ⟨i, Nat.lt_of_succ_lt hi⟩) →
        f ⟨i + 1, hi⟩ = f ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
      (e ⟨i, Nat.lt_of_succ_lt hi⟩ = a (f ⟨i, Nat.lt_of_succ_lt hi⟩) →
        (f ⟨i + 1, hi⟩).1 = (f ⟨i, Nat.lt_of_succ_lt hi⟩).1 + 1))
    (hle : ∀ i : Fin n, e i ≤ a (f i)) (i : Fin n) :
    (f i).1 = weaklyRestrictedCapIdx a e i.1 := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => simp [hf0 hk]
  | succ k ih =>
    have hk' : k < n := Nat.lt_of_succ_lt hk
    have hprev : f ⟨k, hk'⟩ =
        ⟨weaklyRestrictedCapIdx a e k, lt_of_le_of_lt (weaklyRestrictedCapIdx_le a e k) hk'⟩ :=
      Fin.ext (ih hk')
    rw [weaklyRestrictedCapIdx_succ_of_lt a e hk']
    rcases lt_or_eq_of_le (hle ⟨k, hk'⟩) with hlt | heq
    · rw [ite_eq_right (hprev ▸ ne_of_lt hlt), congrArg Fin.val ((hfstep k hk).1 hlt), ih hk']
    · rw [ite_eq_left (hprev ▸ heq), (hfstep k hk).2 heq, ih hk']

/-- Characterization of `IsWeaklyRestrictedGrowth` via existence of a cap-index
sequence `f : Fin n → Fin n` with initial value `0` and piecewise `<` vs `=` transitions. -/
theorem isWeaklyRestrictedGrowth_iff (a e : Fin n → R) :
    IsWeaklyRestrictedGrowth a e ↔
      ∃ f : Fin n → Fin n,
        (∀ hn : 0 < n, f ⟨0, hn⟩ = ⟨0, hn⟩) ∧
        (∀ i : ℕ, ∀ hi : i + 1 < n,
          (e ⟨i, Nat.lt_of_succ_lt hi⟩ < a (f ⟨i, Nat.lt_of_succ_lt hi⟩) →
            f ⟨i + 1, hi⟩ = f ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
          (e ⟨i, Nat.lt_of_succ_lt hi⟩ = a (f ⟨i, Nat.lt_of_succ_lt hi⟩) →
            (f ⟨i + 1, hi⟩).1 = (f ⟨i, Nat.lt_of_succ_lt hi⟩).1 + 1)) ∧
        (∀ i : Fin n, e i ≤ a (f i)) := by
  constructor
  · intro h
    refine ⟨fun i ↦ ⟨weaklyRestrictedCapIdx a e i.1,
      lt_of_le_of_lt (weaklyRestrictedCapIdx_le a e i.1) i.2⟩,
      fun hn ↦ Fin.ext rfl, fun i hi ↦ ?_, h⟩
    have hi' : i < n := Nat.lt_of_succ_lt hi
    refine ⟨fun hlt ↦ Fin.ext ?_, fun heq ↦ ?_⟩
    · dsimp only
      rw [weaklyRestrictedCapIdx_succ_of_lt a e hi', ite_eq_right (ne_of_lt hlt)]
    · dsimp only
      rw [weaklyRestrictedCapIdx_succ_of_lt a e hi', ite_eq_left heq]
  · rintro ⟨f, hf0, hfstep, hle⟩ i
    have hfi : f i = ⟨weaklyRestrictedCapIdx a e i.1,
        lt_of_le_of_lt (weaklyRestrictedCapIdx_le a e i.1) i.2⟩ :=
      Fin.ext (eq_weaklyRestrictedCapIdx_of_cap_step hf0 hfstep hle i)
    exact hfi ▸ hle i

end WeaklyRestrictedGrowth

section ArndtRestrictedGrowth

/-- For `a_i = i` on `ℕ`, whenever `e_j ≤ c_j` holds up to step `i < n`, the next cap index
equals `1 + max_{j ≤ i} e_j`. -/
theorem weaklyRestrictedCapIdx_nat_eq {n : ℕ} (e : Fin n → ℕ) {i : ℕ} (hi : i < n)
    (hle : ∀ j : ℕ, ∀ hj : j ≤ i,
      e ⟨j, lt_of_le_of_lt hj hi⟩ ≤ weaklyRestrictedCapIdx (fun k : Fin n ↦ k.1) e j) :
    weaklyRestrictedCapIdx (fun k : Fin n ↦ k.1) e (i + 1) =
      1 + (Finset.univ : Finset (Fin (i + 1))).sup
        (fun j ↦ e ⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_of_lt hi)⟩) := by
  induction i with
  | zero =>
    have he0 : e ⟨0, hi⟩ = 0 := by simpa using hle 0 le_rfl
    rw [weaklyRestrictedCapIdx_succ_of_lt _ e hi]
    have hsup : (Finset.univ : Finset (Fin 1)).sup
        (fun j ↦ e ⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_of_lt hi)⟩) = 0 :=
      le_antisymm (Finset.sup_le fun j _ ↦ by simp [he0]) (Nat.zero_le _)
    rw [hsup]; simp [he0]
  | succ i ih =>
    have hi' : i < n := Nat.lt_of_succ_lt hi
    have hih := ih hi' fun j hj ↦ hle j (Nat.le_succ_of_le hj)
    set M : ℕ := (Finset.univ : Finset (Fin (i + 1))).sup
      fun j ↦ e ⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_of_lt hi')⟩
    have hsup_succ :
        (Finset.univ : Finset (Fin (i + 2))).sup
          (fun j ↦ e ⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_of_lt hi)⟩) = M ⊔ e ⟨i + 1, hi⟩ := by
      refine le_antisymm (Finset.sup_le fun j _ ↦ ?_) (sup_le ?_ ?_)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp j.2 with hjlt | hjeq
        · exact le_sup_of_le_left (Finset.le_sup (f := fun x : Fin (i + 1) ↦
            e ⟨x.1, lt_of_lt_of_le x.2 (Nat.succ_le_of_lt hi')⟩) (Finset.mem_univ ⟨j.1, hjlt⟩))
        · exact le_sup_of_le_right (le_of_eq (congrArg e (Fin.ext hjeq)))
      · exact Finset.sup_le fun j _ ↦ Finset.le_sup (f := fun x : Fin (i + 2) ↦
          e ⟨x.1, lt_of_lt_of_le x.2 (Nat.succ_le_of_lt hi)⟩)
          (Finset.mem_univ ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
      · exact Finset.le_sup (f := fun x : Fin (i + 2) ↦
          e ⟨x.1, lt_of_lt_of_le x.2 (Nat.succ_le_of_lt hi)⟩)
          (Finset.mem_univ ⟨i + 1, Nat.lt_succ_self _⟩)
    have hle_last : e ⟨i + 1, hi⟩ ≤ 1 + M := hih ▸ hle (i + 1) le_rfl
    rw [weaklyRestrictedCapIdx_succ_of_lt _ e hi, hsup_succ]
    change (if e ⟨i + 1, hi⟩ = weaklyRestrictedCapIdx (fun k : Fin n ↦ k.1) e (i + 1) then
        weaklyRestrictedCapIdx (fun k : Fin n ↦ k.1) e (i + 1) + 1
      else weaklyRestrictedCapIdx (fun k : Fin n ↦ k.1) e (i + 1)) = 1 + (M ⊔ e ⟨i + 1, hi⟩)
    rw [hih]; split_ifs with heq
    · omega
    · rw [sup_eq_left.mpr (by omega)]

/-- Equivalence with Arndt's classical restricted growth condition: `e : Fin n → ℕ` is restricted
growth relative to `a_i = i` iff `e_0 = 0` (when `0 < n`) and `e_{i + 1} ≤ 1 + max_{j ≤ i} e_j`. -/
theorem isWeaklyRestrictedGrowth_nat_iff {n : ℕ} (e : Fin n → ℕ) :
    IsWeaklyRestrictedGrowth (fun i : Fin n ↦ i.1) e ↔
      (∀ hn : 0 < n, e ⟨0, hn⟩ = 0) ∧ ∀ i : ℕ, ∀ hi : i + 1 < n, e ⟨i + 1, hi⟩ ≤
        1 + (Finset.univ : Finset (Fin (i + 1))).sup (fun j ↦ e ⟨j.1, Nat.lt_trans j.2 hi⟩) := by
  constructor
  · intro h; refine ⟨fun hn ↦ by simpa using h ⟨0, hn⟩, fun i hi ↦ ?_⟩
    have hcap := weaklyRestrictedCapIdx_nat_eq e (Nat.lt_of_succ_lt hi) fun j hj ↦
      h ⟨j, lt_of_le_of_lt hj (Nat.lt_of_succ_lt hi)⟩
    have hi_le : e ⟨i + 1, hi⟩ ≤ weaklyRestrictedCapIdx (fun k : Fin n ↦ k.1) e (i + 1) :=
      h ⟨i + 1, hi⟩
    rwa [hcap] at hi_le
  · rintro ⟨h0, hstep⟩
    have hmain : ∀ k : ℕ, ∀ hk : k < n,
        e ⟨k, hk⟩ ≤ weaklyRestrictedCapIdx (fun i : Fin n ↦ i.1) e k := fun k ↦ by
      induction k using Nat.strong_induction_on with | ind k ih =>
      intro hk; cases k with
      | zero => simp [h0 hk]
      | succ i =>
        rw [weaklyRestrictedCapIdx_nat_eq e (Nat.lt_of_succ_lt hk) fun j hj ↦
          ih j (Nat.lt_succ_of_le hj) (lt_of_le_of_lt hj (Nat.lt_of_succ_lt hk))]
        exact hstep i hk
    exact fun ⟨k, hk⟩ ↦ hmain k hk

end ArndtRestrictedGrowth

/-! ### Locating and deleting the first list element at least a threshold -/

section RemoveFirstGE

variable {R : Type*} [LinearOrder R]

/-- Locate the first element `e'` of `X` satisfying `x ≤ e'`, returning `some (e', rest)` where
`rest` removes that first occurrence from `X`, or `none` if every element of `X` is `< x`. -/
def removeFirstGE (x : R) : List R → Option (R × List R)
  | [] => none
  | y :: ys => if x ≤ y then some (y, ys) else (removeFirstGE x ys).map fun p ↦ (p.1, y :: p.2)

/-- Case-split characterization of `removeFirstGE`. -/
theorem removeFirstGE_def (x : R) (X : List R) :
    removeFirstGE x X = match X with
      | [] => none
      | y :: ys =>
        if x ≤ y then some (y, ys) else (removeFirstGE x ys).map fun p ↦ (p.1, y :: p.2) := by
  cases X <;> rfl

/-- `removeFirstGE` on the empty list returns `none`. -/
@[simp, grind =] theorem removeFirstGE_nil (x : R) : removeFirstGE x ([] : List R) = none := rfl

/-- `removeFirstGE` on `y :: ys` splits on `x ≤ y`. -/
@[simp, grind =] theorem removeFirstGE_cons (x y : R) (ys : List R) : removeFirstGE x (y :: ys) =
    if x ≤ y then some (y, ys) else (removeFirstGE x ys).map fun p ↦ (p.1, y :: p.2) := rfl

/-- When `x ≤ y`, `removeFirstGE x (y :: ys)` immediately extracts `(y, ys)`. -/
theorem removeFirstGE_cons_of_le {x y : R} (ys : List R) (h : x ≤ y) :
    removeFirstGE x (y :: ys) = some (y, ys) := by rw [removeFirstGE_cons, ite_eq_left h]

/-- When `y < x`, `removeFirstGE x (y :: ys)` keeps `y` and recurses on `ys`. -/
theorem removeFirstGE_cons_of_lt {x y : R} (ys : List R) (h : y < x) :
    removeFirstGE x (y :: ys) = (removeFirstGE x ys).map fun p ↦ (p.1, y :: p.2) := by
  rw [removeFirstGE_cons, ite_eq_right (not_le_of_gt h)]

/-- `removeFirstGE x X` returns `none` iff every element of `X` is strictly less than `x`. -/
@[simp, grind =] theorem removeFirstGE_none_iff (x : R) (X : List R) :
    removeFirstGE x X = none ↔ ∀ y ∈ X, y < x := by
  induction X with
  | nil => simp
  | cons y ys ih =>
    rw [removeFirstGE_cons, List.forall_mem_cons]
    by_cases hxy : x ≤ y <;> simp [hxy, not_lt_of_ge, lt_of_not_ge, ih]

/-- Exact prefix-suffix decomposition of `removeFirstGE x X = some (e', rest)`. -/
theorem removeFirstGE_eq_some_iff (x : R) (X : List R) (e' : R) (rest : List R) :
    removeFirstGE x X = some (e', rest) ↔ ∃ pref suff : List R,
      X = pref ++ e' :: suff ∧ (∀ z ∈ pref, z < x) ∧ x ≤ e' ∧ rest = pref ++ suff := by
  constructor
  · induction X generalizing rest with
    | nil => simp
    | cons y ys ih =>
      rw [removeFirstGE_cons]; split_ifs with hxy
      · intro h; injection h with hp; injection hp with hy hrest; subst hy hrest
        exact ⟨[], ys, rfl, by simp, hxy, rfl⟩
      · simp only [Option.map_eq_some_iff, Prod.exists]
        rintro ⟨a, b, hab, hpair⟩; injection hpair with ha hb; subst ha hb
        obtain ⟨pref, suff, hys, hpref, hle, hrest⟩ := ih b hab
        exact ⟨y :: pref, suff, by simp [hys],
          List.forall_mem_cons.mpr ⟨lt_of_not_ge hxy, hpref⟩, hle, by simp [hrest]⟩
  · rintro ⟨pref, suff, rfl, hpref, hle, rfl⟩
    induction pref with
    | nil => simp [hle]
    | cons y pref ih =>
      rw [List.forall_mem_cons] at hpref
      simp [List.cons_append, removeFirstGE_cons_of_lt _ hpref.1, ih hpref.2]

/-- Any extracted element `e'` from `removeFirstGE x X = some (e', rest)` satisfies `x ≤ e'`. -/
theorem removeFirstGE_some_le {x e' : R} {X rest : List R}
    (h : removeFirstGE x X = some (e', rest)) : x ≤ e' :=
  ((removeFirstGE_eq_some_iff x X e' rest).mp h).choose_spec.choose_spec.2.2.1

/-- Any extracted element `e'` from `removeFirstGE x X = some (e', rest)` belongs to `X`. -/
theorem removeFirstGE_some_mem {x e' : R} {X rest : List R}
    (h : removeFirstGE x X = some (e', rest)) : e' ∈ X := by
  obtain ⟨pref, suff, rfl, _, _, _⟩ := (removeFirstGE_eq_some_iff x X e' rest).mp h; simp

/-- The residual list `rest` from `removeFirstGE x X = some (e', rest)` is a sublist of `X`. -/
theorem removeFirstGE_some_sublist {x e' : R} {X rest : List R}
    (h : removeFirstGE x X = some (e', rest)) : rest.Sublist X := by
  obtain ⟨pref, suff, rfl, _, _, rfl⟩ := (removeFirstGE_eq_some_iff x X e' rest).mp h
  exact List.Sublist.append_left (List.sublist_cons_self e' suff) pref

/-- Every element of `rest` in `removeFirstGE x X = some (e', rest)` belongs to `X`. -/
theorem removeFirstGE_some_mem_of_mem {x e' z : R} {X rest : List R}
    (h : removeFirstGE x X = some (e', rest)) (hz : z ∈ rest) : z ∈ X :=
  (removeFirstGE_some_sublist h).subset hz

/-- Length decrement `rest.length + 1 = X.length` when `removeFirstGE x X = some (e', rest)`. -/
theorem removeFirstGE_some_length {x e' : R} {X rest : List R}
    (h : removeFirstGE x X = some (e', rest)) : rest.length + 1 = X.length := by
  obtain ⟨pref, suff, rfl, _, _, rfl⟩ := (removeFirstGE_eq_some_iff x X e' rest).mp h
  simp [Nat.add_assoc]

/-- Length decrement `X.dropLast.length + 1 = X.length` on the `none` branch for nonempty `X`. -/
theorem removeFirstGE_dropLast_length {x : R} {X : List R}
    (h : removeFirstGE x X = none) (hX : X ≠ []) : X.dropLast.length + 1 = X.length := by
  have hlt := (removeFirstGE_none_iff x X).mp h
  cases X with
  | nil => exact absurd rfl hX
  | cons y ys => have := hlt y List.mem_cons_self; simp [List.length_dropLast]

/-- Number of comparisons performed by `removeFirstGE x X`. -/
def removeFirstGEOps (x : R) : List R → ℕ
  | [] => 0
  | y :: ys => if x ≤ y then 1 else 1 + removeFirstGEOps x ys

/-- Case-split characterization of `removeFirstGEOps`. -/
theorem removeFirstGEOps_def (x : R) (X : List R) : removeFirstGEOps x X =
    match X with | [] => 0 | y :: ys => if x ≤ y then 1 else 1 + removeFirstGEOps x ys := by
  cases X <;> rfl

/-- Zero comparisons on the empty list. -/
@[simp, grind =] theorem removeFirstGEOps_nil (x : R) : removeFirstGEOps x ([] : List R) = 0 := rfl

/-- Step count of `removeFirstGEOps` on `y :: ys`. -/
@[simp, grind =] theorem removeFirstGEOps_cons (x y : R) (ys : List R) :
    removeFirstGEOps x (y :: ys) = if x ≤ y then 1 else 1 + removeFirstGEOps x ys := rfl

/-- `removeFirstGEOps x X` never exceeds `X.length`. -/
theorem removeFirstGEOps_le_length (x : R) (X : List R) : removeFirstGEOps x X ≤ X.length := by
  induction X with
  | nil => simp
  | cons y ys ih => rw [removeFirstGEOps_cons, List.length_cons]; split_ifs <;> omega

end RemoveFirstGE

/-! ### General $O(n^2)$ restricted growth algorithm and report -/

section GeneralRestrictedGrowth

variable {n : ℕ} {R : Type*} [LinearOrder R]

/-- State `(X_k, stopReport)` after `k` steps of the restricted growth algorithm on `a, e`. -/
def resGrowthState (a e : Fin n → R) : ℕ → List R × Option ℕ
  | 0 => (List.ofFn e, none)
  | k + 1 =>
    match (resGrowthState a e k).2 with
    | some _ => resGrowthState a e k
    | none =>
      if hk : k < n then
        match removeFirstGE (a ⟨k, hk⟩) (resGrowthState a e k).1 with
        | none => ((resGrowthState a e k).1.dropLast, none)
        | some (e', rest) =>
          if e' = a ⟨k, hk⟩ then (rest, none) else ((resGrowthState a e k).1, some (k + 1))
      else resGrowthState a e k

/-- Case-split characterization of `resGrowthState`. -/
theorem resGrowthState_def (a e : Fin n → R) (k : ℕ) :
    resGrowthState a e k = match k with
      | 0 => (List.ofFn e, none)
      | m + 1 =>
        match (resGrowthState a e m).2 with
        | some _ => resGrowthState a e m
        | none =>
          if hm : m < n then
            match removeFirstGE (a ⟨m, hm⟩) (resGrowthState a e m).1 with
            | none => ((resGrowthState a e m).1.dropLast, none)
            | some (e', rest) =>
              if e' = a ⟨m, hm⟩ then (rest, none) else ((resGrowthState a e m).1, some (m + 1))
          else resGrowthState a e m := by
  cases k <;> rfl

/-- Initial state `(List.ofFn e, none)` at step `0`. -/
@[simp, grind =] theorem resGrowthState_zero (a e : Fin n → R) :
    resGrowthState a e 0 = (List.ofFn e, none) := rfl

/-- Single-step transition of `resGrowthState`. -/
theorem resGrowthState_succ (a e : Fin n → R) (k : ℕ) :
    resGrowthState a e (k + 1) = match (resGrowthState a e k).2 with
      | some _ => resGrowthState a e k
      | none =>
        if hk : k < n then
          match removeFirstGE (a ⟨k, hk⟩) (resGrowthState a e k).1 with
          | none => ((resGrowthState a e k).1.dropLast, none)
          | some (e', rest) =>
            if e' = a ⟨k, hk⟩ then (rest, none) else ((resGrowthState a e k).1, some (k + 1))
        else resGrowthState a e k := rfl

/-- Working list `X_k` after `k` steps of the restricted growth algorithm. -/
def resGrowthList (a e : Fin n → R) (k : ℕ) : List R := (resGrowthState a e k).1

/-- Definitional unfolding of `resGrowthList`. -/
theorem resGrowthList_def (a e : Fin n → R) (k : ℕ) :
    resGrowthList a e k = (resGrowthState a e k).1 := rfl

/-- Initial working list `resGrowthList a e 0 = List.ofFn e`. -/
@[simp, grind =]
theorem resGrowthList_zero (a e : Fin n → R) : resGrowthList a e 0 = List.ofFn e := rfl

/-- Once `resGrowthState` records `some r`, subsequent steps leave the state unchanged. -/
theorem resGrowthState_succ_of_some {a e : Fin n → R} {k r : ℕ}
    (h : (resGrowthState a e k).2 = some r) :
    resGrowthState a e (k + 1) = resGrowthState a e k := by rw [resGrowthState_succ, h]

/-- Monotone persistence of a halted state `some r` for all `m ≥ k`. -/
theorem resGrowthState_of_le_of_some {a e : Fin n → R} {k m r : ℕ} (hkm : k ≤ m)
    (h : (resGrowthState a e k).2 = some r) :
    resGrowthState a e m = resGrowthState a e k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm; clear hkm
  induction d with
  | zero => rfl
  | succ d ih => rw [Nat.add_succ, resGrowthState_succ_of_some (ih.symm ▸ h), ih]

/-- If the algorithm has not halted by step `m`, it did not halt at any earlier step `k ≤ m`. -/
theorem resGrowthState_snd_eq_none_of_le {a e : Fin n → R} {k m : ℕ} (hkm : k ≤ m)
    (h : (resGrowthState a e m).2 = none) : (resGrowthState a e k).2 = none := by
  cases hk : (resGrowthState a e k).2 with
  | none => rfl
  | some r =>
    have hm := congrArg Prod.snd (resGrowthState_of_le_of_some hkm hk)
    rw [h, hk] at hm; cases hm

/-- Step transition of `resGrowthState` when active (`snd = none`) at step `k < n`. -/
theorem resGrowthState_succ_of_none_of_lt {a e : Fin n → R} {k : ℕ}
    (hnone : (resGrowthState a e k).2 = none) (hk : k < n) :
    resGrowthState a e (k + 1) = match removeFirstGE (a ⟨k, hk⟩) (resGrowthList a e k) with
      | none => ((resGrowthList a e k).dropLast, none)
      | some (e', rest) =>
        if e' = a ⟨k, hk⟩ then (rest, none) else (resGrowthList a e k, some (k + 1)) := by
  rw [resGrowthState_succ, hnone, dite_eq_left hk, resGrowthList_def]

/-- Active `none`-branch step: deletes `(resGrowthList a e k).dropLast` and stays active. -/
theorem resGrowthState_succ_of_removeFirstGE_none {a e : Fin n → R} {k : ℕ}
    (hnone : (resGrowthState a e k).2 = none) (hk : k < n)
    (hrem : removeFirstGE (a ⟨k, hk⟩) (resGrowthList a e k) = none) :
    resGrowthState a e (k + 1) = ((resGrowthList a e k).dropLast, none) := by
  rw [resGrowthState_succ_of_none_of_lt hnone hk, hrem]

/-- Working-list update on the `none` branch of `removeFirstGE`. -/
theorem resGrowthList_succ_of_removeFirstGE_none {a e : Fin n → R} {k : ℕ}
    (hnone : (resGrowthState a e k).2 = none) (hk : k < n)
    (hrem : removeFirstGE (a ⟨k, hk⟩) (resGrowthList a e k) = none) :
    resGrowthList a e (k + 1) = (resGrowthList a e k).dropLast :=
  congrArg Prod.fst (resGrowthState_succ_of_removeFirstGE_none hnone hk hrem)

/-- Active equality-branch step: when `e' = a_k`, deletes `e'` and stays active. -/
theorem resGrowthState_succ_of_removeFirstGE_some_eq {a e : Fin n → R} {k : ℕ} {e' : R}
    {rest : List R} (hnone : (resGrowthState a e k).2 = none) (hk : k < n)
    (hrem : removeFirstGE (a ⟨k, hk⟩) (resGrowthList a e k) = some (e', rest))
    (heq : e' = a ⟨k, hk⟩) : resGrowthState a e (k + 1) = (rest, none) := by
  simp [resGrowthState_succ_of_none_of_lt hnone hk, hrem, heq]

/-- Working-list update on the equality branch `e' = a_k` of `removeFirstGE`. -/
theorem resGrowthList_succ_of_removeFirstGE_some_eq {a e : Fin n → R} {k : ℕ} {e' : R}
    {rest : List R} (hnone : (resGrowthState a e k).2 = none) (hk : k < n)
    (hrem : removeFirstGE (a ⟨k, hk⟩) (resGrowthList a e k) = some (e', rest))
    (heq : e' = a ⟨k, hk⟩) : resGrowthList a e (k + 1) = rest :=
  congrArg Prod.fst (resGrowthState_succ_of_removeFirstGE_some_eq hnone hk hrem heq)

/-- Halting branch: when `a_k < e'`, stops and records `some (k + 1)`. -/
theorem resGrowthState_succ_of_removeFirstGE_some_lt {a e : Fin n → R} {k : ℕ} {e' : R}
    {rest : List R} (hnone : (resGrowthState a e k).2 = none) (hk : k < n)
    (hrem : removeFirstGE (a ⟨k, hk⟩) (resGrowthList a e k) = some (e', rest))
    (hlt : a ⟨k, hk⟩ < e') : resGrowthState a e (k + 1) = (resGrowthList a e k, some (k + 1)) := by
  simp [resGrowthState_succ_of_none_of_lt hnone hk, hrem, ne_of_gt hlt]

/-- Stationary behavior of `resGrowthState` past step `n`. -/
theorem resGrowthState_succ_of_ge (a e : Fin n → R) {k : ℕ} (hk : n ≤ k) :
    resGrowthState a e (k + 1) = resGrowthState a e k := by
  rw [resGrowthState_succ]
  cases (resGrowthState a e k).2 with
  | some _ => rfl | none => exact dite_eq_right (not_lt_of_ge hk)

/-- Length invariant: whenever `(resGrowthState a e k).2 = none` and `k ≤ n`,
`(resGrowthList a e k).length = n - k`. -/
theorem resGrowthList_length {a e : Fin n → R} {k : ℕ}
    (hnone : (resGrowthState a e k).2 = none) (hk : k ≤ n) :
    (resGrowthList a e k).length = n - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < n := hk
    have hnone_k := resGrowthState_snd_eq_none_of_le (Nat.le_succ k) hnone
    have hlen_k := ih hnone_k (Nat.le_of_lt hk_lt)
    cases hrem : removeFirstGE (a ⟨k, hk_lt⟩) (resGrowthList a e k) with
    | none =>
      rw [resGrowthList_succ_of_removeFirstGE_none hnone_k hk_lt hrem, List.length_dropLast, hlen_k]
      omega
    | some p =>
      rcases p with ⟨e', rest⟩
      by_cases heq : e' = a ⟨k, hk_lt⟩
      · rw [resGrowthList_succ_of_removeFirstGE_some_eq hnone_k hk_lt hrem heq]
        have := removeFirstGE_some_length hrem; omega
      · have hlt := lt_of_le_of_ne (removeFirstGE_some_le hrem) (Ne.symm heq)
        have hst := congrArg Prod.snd
          (resGrowthState_succ_of_removeFirstGE_some_lt hnone_k hk_lt hrem hlt)
        rw [hnone] at hst; cases hst

/-- Bounds on any recorded halt value `(resGrowthState a e k).2 = some r`: `1 ≤ r ≤ k` and
`r ≤ n`. -/
theorem resGrowthState_snd_eq_some_bounds {a e : Fin n → R} {k r : ℕ}
    (h : (resGrowthState a e k).2 = some r) : 1 ≤ r ∧ r ≤ k ∧ r ≤ n := by
  induction k with
  | zero => simp at h
  | succ k ih =>
    cases hk2 : (resGrowthState a e k).2 with
    | some r' =>
      rw [resGrowthState_succ_of_some hk2, hk2] at h; injection h with hr; subst hr
      obtain ⟨h1, h2, h3⟩ := ih hk2; exact ⟨h1, Nat.le_succ_of_le h2, h3⟩
    | none =>
      by_cases hlt : k < n
      · cases hrem : removeFirstGE (a ⟨k, hlt⟩) (resGrowthList a e k) with
        | none => rw [resGrowthState_succ_of_removeFirstGE_none hk2 hlt hrem] at h; cases h
        | some p =>
          rcases p with ⟨e', rest⟩; by_cases heq : e' = a ⟨k, hlt⟩
          · rw [resGrowthState_succ_of_removeFirstGE_some_eq hk2 hlt hrem heq] at h; cases h
          · have hgt := lt_of_le_of_ne (removeFirstGE_some_le hrem) (Ne.symm heq)
            rw [resGrowthState_succ_of_removeFirstGE_some_lt hk2 hlt hrem hgt] at h
            injection h with hr; omega
      · rw [resGrowthState_succ_of_ge a e (Nat.le_of_not_lt hlt), hk2] at h; cases h

/-- Final numerical report in `{1, …, n + 1}` returned by the restricted growth algorithm. -/
def resGrowthReport (a e : Fin n → R) : ℕ := (resGrowthState a e n).2.getD (n + 1)

/-- Definitional unfolding of `resGrowthReport`. -/
theorem resGrowthReport_def (a e : Fin n → R) :
    resGrowthReport a e = (resGrowthState a e n).2.getD (n + 1) := rfl

/-- Lower bound `1 ≤ resGrowthReport a e`. -/
theorem one_le_resGrowthReport (a e : Fin n → R) : 1 ≤ resGrowthReport a e := by
  rw [resGrowthReport_def]
  cases h : (resGrowthState a e n).2 with
  | none => simp | some r => exact (resGrowthState_snd_eq_some_bounds h).1

/-- Upper bound `resGrowthReport a e ≤ n + 1`. -/
theorem resGrowthReport_le (a e : Fin n → R) : resGrowthReport a e ≤ n + 1 := by
  rw [resGrowthReport_def]
  cases h : (resGrowthState a e n).2 with
  | none => simp | some r => exact Nat.le_succ_of_le (resGrowthState_snd_eq_some_bounds h).2.2

/-- General restricted growth predicate: the reduction algorithm terminates with report `n + 1`. -/
def IsRestrictedGrowth (a e : Fin n → R) : Prop := resGrowthReport a e = n + 1

/-- Definitional characterization of `IsRestrictedGrowth`. -/
theorem isRestrictedGrowth_def (a e : Fin n → R) :
    IsRestrictedGrowth a e ↔ resGrowthReport a e = n + 1 := Iff.rfl

/-- `IsRestrictedGrowth a e` holds iff `resGrowthState a e n` has not halted (`snd = none`). -/
theorem isRestrictedGrowth_iff_snd_eq_none (a e : Fin n → R) :
    IsRestrictedGrowth a e ↔ (resGrowthState a e n).2 = none := by
  rw [isRestrictedGrowth_def, resGrowthReport_def]
  cases h : (resGrowthState a e n).2 with
  | none => simp
  | some r =>
    have := (resGrowthState_snd_eq_some_bounds h).2.2
    simp only [Option.getD_some, reduceCtorEq, iff_false]; omega

/-- Empty sequences trivially satisfy `IsRestrictedGrowth`. -/
@[simp] theorem isRestrictedGrowth_fin_zero (a e : Fin 0 → R) : IsRestrictedGrowth a e :=
  (isRestrictedGrowth_iff_snd_eq_none a e).mpr rfl

/-- Negation characterization `¬ IsRestrictedGrowth a e ↔ resGrowthReport a e ≤ n`. -/
theorem not_isRestrictedGrowth_iff_le (a e : Fin n → R) :
    ¬ IsRestrictedGrowth a e ↔ resGrowthReport a e ≤ n := by
  rw [isRestrictedGrowth_def]; have := resGrowthReport_le a e; omega

/-- Exact stopping-step anatomy when `¬ IsRestrictedGrowth a e`: there is an index `k₀ : Fin n`
with `resGrowthReport a e = k₀.1 + 1` at which `removeFirstGE` first encounters `e' > a k₀`. -/
theorem exists_step_of_not_isRestrictedGrowth {a e : Fin n → R}
    (hnot : ¬ IsRestrictedGrowth a e) :
    ∃ k₀ : Fin n, resGrowthReport a e = k₀.1 + 1 ∧
      (∀ j ≤ k₀.1, (resGrowthState a e j).2 = none) ∧
      resGrowthState a e (k₀.1 + 1) = (resGrowthList a e k₀.1, some (k₀.1 + 1)) ∧
      ∃ e' rest,
        removeFirstGE (a k₀) (resGrowthList a e k₀.1) = some (e', rest) ∧ a k₀ < e' := by
  rw [isRestrictedGrowth_iff_snd_eq_none] at hnot
  cases h : (resGrowthState a e n).2 with
  | none => exact absurd h hnot
  | some r =>
    have hexists : ∃ m ≤ n, (resGrowthState a e m).2 = some r := ⟨n, le_rfl, h⟩
    set m₀ := Nat.find hexists
    have hm₀_spec : m₀ ≤ n ∧ (resGrowthState a e m₀).2 = some r := Nat.find_spec hexists
    have hm₀_pos : 0 < m₀ := by
      by_contra h0; have hs := hm₀_spec.2
      rw [Nat.eq_zero_of_not_pos h0, resGrowthState_zero] at hs; cases hs
    let k : ℕ := m₀ - 1
    have hm₀_eq : m₀ = k + 1 := by omega
    have hk_lt_n : k < n := by omega
    have hk_none : (resGrowthState a e k).2 = none := by
      cases hk2 : (resGrowthState a e k).2 with
      | none => rfl
      | some r' =>
        have heq_n := congrArg Prod.snd (resGrowthState_of_le_of_some (by omega : k ≤ n) hk2)
        rw [h, hk2] at heq_n; injection heq_n with hrr
        exact absurd (Nat.find_min' hexists ⟨by omega, hrr ▸ hk2⟩) (by omega)
    have hm₀_snd : (resGrowthState a e (k + 1)).2 = some r := hm₀_eq ▸ hm₀_spec.2
    cases hrem : removeFirstGE (a ⟨k, hk_lt_n⟩) (resGrowthList a e k) with
    | none =>
      rw [resGrowthState_succ_of_removeFirstGE_none hk_none hk_lt_n hrem] at hm₀_snd; cases hm₀_snd
    | some p =>
      rcases p with ⟨e', rest⟩; by_cases heq : e' = a ⟨k, hk_lt_n⟩
      · rw [resGrowthState_succ_of_removeFirstGE_some_eq hk_none hk_lt_n hrem heq] at hm₀_snd
        cases hm₀_snd
      · have hlt := lt_of_le_of_ne (removeFirstGE_some_le hrem) (Ne.symm heq)
        have hstep := resGrowthState_succ_of_removeFirstGE_some_lt hk_none hk_lt_n hrem hlt
        rw [hstep] at hm₀_snd; injection hm₀_snd with hr_eq
        exact ⟨⟨k, hk_lt_n⟩, by simp [resGrowthReport_def, h, hr_eq],
          fun j hj ↦ resGrowthState_snd_eq_none_of_le hj hk_none, hstep, e', rest, hrem, hlt⟩

/-- Total number of elementary comparisons and list-update steps executed by the restricted
growth algorithm on `a, e : Fin n → R`. -/
def resGrowthOps (a e : Fin n → R) : ℕ :=
  (Finset.range n).sum fun k ↦ if hk : k < n then
    if (resGrowthState a e k).2 = none then
      removeFirstGEOps (a ⟨k, hk⟩) (resGrowthList a e k) + 1 else 0 else 0

/-- Definitional characterization of `resGrowthOps`. -/
theorem resGrowthOps_def (a e : Fin n → R) : resGrowthOps a e =
    (Finset.range n).sum fun k ↦ if hk : k < n then
      if (resGrowthState a e k).2 = none then
        removeFirstGEOps (a ⟨k, hk⟩) (resGrowthList a e k) + 1 else 0 else 0 := rfl

/-- Quadratic $O(n^2)$ operation bound `resGrowthOps a e ≤ n * (n + 1)` and `≤ (n + 1) ^ 2`. -/
theorem resGrowthOps_le (a e : Fin n → R) :
    resGrowthOps a e ≤ n * (n + 1) ∧ resGrowthOps a e ≤ (n + 1) ^ 2 := by
  have h1 : resGrowthOps a e ≤ n * (n + 1) := by
    rw [resGrowthOps_def]
    calc
      _ ≤ (Finset.range n).sum fun _ ↦ (n + 1) := Finset.sum_le_sum fun k hk_mem ↦ by
        have hk : k < n := Finset.mem_range.mp hk_mem
        rw [dite_eq_left hk]; split_ifs with hnone
        · have := resGrowthList_length hnone (Nat.le_of_lt hk)
          have := removeFirstGEOps_le_length (a ⟨k, hk⟩) (resGrowthList a e k); omega
        · exact Nat.zero_le _
      _ = n * (n + 1) := by simp
  exact ⟨h1, h1.trans (by nlinarith)⟩

end GeneralRestrictedGrowth

end Papers.arxiv_2208_12375
