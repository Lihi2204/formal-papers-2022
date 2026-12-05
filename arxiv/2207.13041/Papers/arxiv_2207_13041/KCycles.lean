module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pamela E. Harris, Brian M. Kamau, J. Carlos
   Martínez Mori, Roger Tian, "On the Outcome Map of MVP Parking Functions: Permutations
   Avoiding 321 and 3412, and Motzkin Paths", arXiv:2207.13041,
   https://arxiv.org/abs/2207.13041, DOI: https://doi.org/10.54550/ECA2023V3S2R11. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Fin
public import Papers.arxiv_2207_13041.PreferenceIndependence

import Mathlib.Tactic.FinCases

/-!
# MVP Outcome Fibers of Increasing and Decreasing Consecutive $k$-Cycles

This module formalizes Section 3.1 of `arXiv:2207.13041` under standard Lean axioms: consecutive
increasing $k$-cycles $\langle a, a + 1, \ldots, a + k - 1 \rangle$ and consecutive decreasing
$k$-cycles $\langle b, b - 1, \ldots, b - k + 1 \rangle$ built on `Fin.cycleIcc`, their one-line
evaluations, avoidance of $(3, 2, 1)$ and $(3, 4, 1, 2)$, allowed-spot sets, exact MVP outcome
fiber cardinalities ($k$ and $2^{k - 1}$, respectively), and concrete worked examples.

## Main declarations

- `Papers.arxiv_2207_13041.increasingKCycle`, `Papers.arxiv_2207_13041.IsIncreasingKCycle`,
  `Papers.arxiv_2207_13041.val_cycleIcc_of_le`, `Papers.arxiv_2207_13041.val_increasingKCycle`:
  consecutive increasing $k$-cycles and their one-line evaluation.
- `Papers.arxiv_2207_13041.avoids_perm321_cycleIcc`,
  `Papers.arxiv_2207_13041.avoids_perm3412_cycleIcc`,
  `Papers.arxiv_2207_13041.card_mvpFiber_cycleIcc`,
  `Papers.arxiv_2207_13041.card_mvpFiber_increasingKCycle`,
  `Papers.arxiv_2207_13041.card_mvpFiber_of_isIncreasingKCycle`:
  pattern avoidance and fiber cardinality $k$ for increasing $k$-cycles.
- `Papers.arxiv_2207_13041.decreasingKCycle`, `Papers.arxiv_2207_13041.IsDecreasingKCycle`,
  `Papers.arxiv_2207_13041.val_inv_cycleIcc_of_le`,
  `Papers.arxiv_2207_13041.val_decreasingKCycle`:
  consecutive decreasing $k$-cycles and their one-line evaluation.
- `Papers.arxiv_2207_13041.avoids_perm321_inv_cycleIcc`,
  `Papers.arxiv_2207_13041.avoids_perm3412_inv_cycleIcc`,
  `Papers.arxiv_2207_13041.card_mvpFiber_inv_cycleIcc`,
  `Papers.arxiv_2207_13041.card_mvpFiber_decreasingKCycle`,
  `Papers.arxiv_2207_13041.card_mvpFiber_of_isDecreasingKCycle`:
  pattern avoidance and fiber cardinality $2^{k - 1}$ for decreasing $k$-cycles.

## Source correspondence

- `main.tex` (`arXiv:2207.13041`):
  - Increasing $k$-cycle definition and `\label{eq:move a right}` (lines 783–794):
    `increasingKCycle`, `IsIncreasingKCycle`, `val_cycleIcc_of_le`, `val_increasingKCycle`.
  - `\label{ex:kcycles}` and fiber evaluations (lines 796–798, 817–819):
    `coe_cycleIcc_one_three`, `isIncreasingKCycle_one_three`, `card_mvpFiber_cycleIcc_one_three`,
    `coe_cycleIcc_zero_four`, `isIncreasingKCycle_zero_four`, `card_mvpFiber_cycleIcc_zero_four`.
  - `\label{lem:kcycles}` (lines 801–815):
    `card_mvpFiber_cycleIcc`, `card_mvpFiber_increasingKCycle`,
    `card_mvpFiber_of_isIncreasingKCycle`.
  - Decreasing $k$-cycle definition and `\label{eq:move b left}` (lines 822–830):
    `decreasingKCycle`, `IsDecreasingKCycle`, `val_inv_cycleIcc_of_le`, `val_decreasingKCycle`.
  - `\label{ex:inckcycles}` and fiber evaluations (lines 832–834, 862–863):
    `coe_inv_cycleIcc_three_five`, `isDecreasingKCycle_three_five`,
    `card_mvpFiber_inv_cycleIcc_three_five`, `coe_inv_cycleIcc_zero_four`,
    `isDecreasingKCycle_zero_four`, `not_isIncreasingKCycle_inv_cycleIcc_zero_four`,
    `card_mvpFiber_inv_cycleIcc_zero_four`.
  - `\label{lem:inckcycles}` (lines 843–859):
    `card_mvpFiber_inv_cycleIcc`, `card_mvpFiber_decreasingKCycle`,
    `card_mvpFiber_of_isDecreasingKCycle`.

## Formalization Notes

- Line 833 writes that $\tau = \langle 5, 4, 3, 2, 1 \rangle = (5, 1, 2, 3, 4)$ is an
  "increasing $5$-cycle with $b = 5$", whereas it is a decreasing $5$-cycle with $b = 5$
  (`isDecreasingKCycle_zero_four`, `not_isIncreasingKCycle_inv_cycleIcc_zero_four`).
- Line 863 writes $2^{2 - 1} = 4$ as an intermediate exponent typo for $2^{3 - 1} = 4$ on the
  decreasing $3$-cycle $(1, 2, 3, 6, 4, 5)$ (`card_mvpFiber_inv_cycleIcc_three_five`).
-/

public section

namespace Papers.arxiv_2207_13041

open Combinatorics Equiv Finset

/-! ### Pattern avoidance for permutations strictly monotone outside one index -/

private theorem avoids_perm321_and_perm3412_of_strictMono_ne {n : ℕ} {π : Equiv.Perm (Fin n)}
    (p : Fin n) (hmono : ∀ x y : Fin n, x < y → x ≠ p → y ≠ p → π x < π y) :
    π.AvoidsPattern PatternPerm.perm321 ∧ π.AvoidsPattern PatternPerm.perm3412 := by
  refine ⟨(Equiv.Perm.avoidsPattern_perm321_iff π).mpr fun i j k hij hjk ⟨hkj, hji⟩ ↦ ?_,
    (Equiv.Perm.avoidsPattern_perm3412_iff π).mpr fun i j k l hij hjk hkl ⟨hkl_v, hli, hij_v⟩ ↦ ?_⟩
  · by_cases hip : i = p
    · subst hip
      exact lt_asymm hkj (hmono j k hjk (ne_of_gt hij) (ne_of_gt (hij.trans hjk)))
    · by_cases hjp : j = p
      · subst hjp
        exact lt_asymm (hkj.trans hji) (hmono i k (hij.trans hjk) hip (ne_of_gt hjk))
      · exact lt_asymm hji (hmono i j hij hip hjp)
  · have hik_p : i = p ∨ k = p := by
      by_contra hnot
      push Not at hnot
      exact lt_asymm (hkl_v.trans hli) (hmono i k (hij.trans hjk) hnot.1 hnot.2)
    have hjl_p : j = p ∨ l = p := by
      by_contra hnot
      push Not at hnot
      exact lt_asymm (hli.trans hij_v) (hmono j l (hjk.trans hkl) hnot.1 hnot.2)
    rcases hik_p with rfl | rfl <;> rcases hjl_p with h1 | h1
    · exact ne_of_lt hij h1.symm
    · exact ne_of_lt (hij.trans (hjk.trans hkl)) h1.symm
    · exact ne_of_lt hjk h1
    · exact ne_of_lt hkl h1.symm

/-! ### Consecutive increasing `k`-cycles -/

/-- The consecutive increasing `k`-cycle $\langle a, a + 1, \ldots, a + k - 1 \rangle$ in `S_n`,
defined via `Fin.cycleIcc a ⟨a.1 + k - 1, hab⟩`. -/
def increasingKCycle {n : ℕ} (a : Fin n) (k : ℕ) (hk : 1 ≤ k) (hab : a.1 + k - 1 < n) :
    Equiv.Perm (Fin n) :=
  Fin.cycleIcc a ⟨a.1 + (k - 1), Nat.add_sub_assoc hk a.1 ▸ hab⟩

/-- Unfolding formula expressing `increasingKCycle` in terms of `Fin.cycleIcc`. -/
theorem increasingKCycle_def {n : ℕ} (a : Fin n) (k : ℕ) (hk : 1 ≤ k) (hab : a.1 + k - 1 < n) :
    increasingKCycle a k hk hab = Fin.cycleIcc a ⟨a.1 + k - 1, hab⟩ := by
  change Fin.cycleIcc a ⟨a.1 + (k - 1), _⟩ = Fin.cycleIcc a ⟨a.1 + k - 1, hab⟩
  congr 1
  exact Fin.ext (Nat.add_sub_assoc hk a.1).symm

/-- Predicate characterizing consecutive increasing `k`-cycles in `Perm (Fin n)`: permutations of
the form `Fin.cycleIcc a b` with `1 ≤ k`, `a ≤ b`, and `b.1 - a.1 + 1 = k`. -/
def IsIncreasingKCycle {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) : Prop :=
  1 ≤ k ∧ ∃ a b : Fin n, a ≤ b ∧ b.1 - a.1 + 1 = k ∧ π = Fin.cycleIcc a b

/-- Unfolding formula for `IsIncreasingKCycle`. -/
theorem isIncreasingKCycle_def {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) :
    IsIncreasingKCycle π k =
      (1 ≤ k ∧ ∃ a b : Fin n, a ≤ b ∧ b.1 - a.1 + 1 = k ∧ π = Fin.cycleIcc a b) := by
  rfl

@[simp] theorem isIncreasingKCycle_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {k : ℕ} :
    IsIncreasingKCycle π k ↔
      1 ≤ k ∧ ∃ a b : Fin n, a ≤ b ∧ b.1 - a.1 + 1 = k ∧ π = Fin.cycleIcc a b := by
  rfl

/-- Every `increasingKCycle a k hk hab` satisfies `IsIncreasingKCycle · k`. -/
theorem isIncreasingKCycle_increasingKCycle {n : ℕ} (a : Fin n) (k : ℕ) (hk : 1 ≤ k)
    (hab : a.1 + k - 1 < n) :
    IsIncreasingKCycle (increasingKCycle a k hk hab) k := by
  rw [isIncreasingKCycle_iff, increasingKCycle_def]
  refine ⟨hk, a, ⟨a.1 + k - 1, hab⟩, Fin.le_def.mpr (by simp; omega), by simp; omega, rfl⟩

/-- Every `Fin.cycleIcc a b` with `a ≤ b` is an increasing `(b.1 - a.1 + 1)`-cycle. -/
theorem isIncreasingKCycle_cycleIcc {n : ℕ} {a b : Fin n} (hab : a ≤ b) :
    IsIncreasingKCycle (Fin.cycleIcc a b) (b.1 - a.1 + 1) :=
  ⟨by omega, a, b, hab, rfl, rfl⟩

/-- Equivalence between `IsIncreasingKCycle` and the `increasingKCycle` constructor. -/
theorem isIncreasingKCycle_iff_exists_increasingKCycle {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) :
    IsIncreasingKCycle π k ↔
      ∃ (a : Fin n) (hk : 1 ≤ k) (hab : a.1 + k - 1 < n), π = increasingKCycle a k hk hab := by
  constructor
  · rintro ⟨hk, a, b, hab, hlen, rfl⟩
    have hle : a.1 ≤ b.1 := Fin.le_def.mp hab
    have hlt : a.1 + k - 1 < n := by have := b.isLt; omega
    refine ⟨a, hk, hlt, ?_⟩
    rw [increasingKCycle_def]
    congr 1
    exact Fin.ext (by simp; omega)
  · rintro ⟨a, hk, hab, rfl⟩
    exact isIncreasingKCycle_increasingKCycle a k hk hab

/-- One-line value formula for `Fin.cycleIcc a b` when `a ≤ b`: entries in `[a, b)` shift up by
`1`, index `b` maps to `a`, and all indices outside `[a, b]` are fixed. -/
theorem val_cycleIcc_of_le {n : ℕ} {a b : Fin n} (hab : a ≤ b) (j : Fin n) :
    (Fin.cycleIcc a b j).1 =
      if j < a then j.1
      else if j < b then j.1 + 1
      else if j = b then a.1
      else j.1 := by
  let _ : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)⟩
  split_ifs with hja hjb hjeq
  · rw [Fin.cycleIcc_of_lt hja]
  · rw [Fin.cycleIcc_of_ge_of_lt (not_lt.mp hja) hjb]
    have hlt : j.1 + 1 < n := Nat.lt_of_le_of_lt (Fin.lt_def.mp hjb) b.isLt
    simp only [Fin.add_def, Fin.val_one', Nat.add_mod_mod]
    exact Nat.mod_eq_of_lt hlt
  · subst hjeq
    rw [Fin.cycleIcc_of_last hab]
  · have hbj : b < j := lt_of_le_of_ne (not_lt.mp hjb) (Ne.symm hjeq)
    rw [Fin.cycleIcc_of_gt hbj]

/-- One-line value formula for `increasingKCycle a k hk hab`. -/
theorem val_increasingKCycle {n : ℕ} (a : Fin n) (k : ℕ) (hk : 1 ≤ k) (hab : a.1 + k - 1 < n)
    (j : Fin n) :
    (increasingKCycle a k hk hab j).1 =
      if j.1 < a.1 then j.1
      else if j.1 < a.1 + k - 1 then j.1 + 1
      else if j.1 = a.1 + k - 1 then a.1
      else j.1 := by
  let b : Fin n := ⟨a.1 + k - 1, hab⟩
  have hle : a ≤ b := Fin.le_def.mpr (by simp [b]; omega)
  rw [increasingKCycle_def, val_cycleIcc_of_le hle j]
  have h1 : (j < a) ↔ (j.1 < a.1) := Fin.lt_def
  have h2 : (j < b) ↔ (j.1 < a.1 + k - 1) := Fin.lt_def
  have h3 : (j = b) ↔ (j.1 = a.1 + k - 1) := Fin.ext_iff
  simp only [h1, h2, h3]

private theorem cycleIcc_strictMono_ne {n : ℕ} {a b : Fin n} (hab : a ≤ b) :
    ∀ x y : Fin n, x < y → x ≠ b → y ≠ b → Fin.cycleIcc a b x < Fin.cycleIcc a b y := by
  intro x y hxy hxb hyb
  rw [Fin.lt_def, val_cycleIcc_of_le hab x, val_cycleIcc_of_le hab y]
  have := Fin.lt_def.mp hxy
  have := Fin.le_def.mp hab
  split_ifs with h1 h2 h3 h4 h5 <;>
    simp_all only [Fin.lt_def, not_lt, Fin.le_def] <;> omega

/-- Every consecutive cycle `Fin.cycleIcc a b` with `a ≤ b` avoids `(3, 2, 1)`. -/
theorem avoids_perm321_cycleIcc {n : ℕ} {a b : Fin n} (hab : a ≤ b) :
    (Fin.cycleIcc a b).AvoidsPattern PatternPerm.perm321 :=
  (avoids_perm321_and_perm3412_of_strictMono_ne b (cycleIcc_strictMono_ne hab)).1

/-- Every consecutive cycle `Fin.cycleIcc a b` with `a ≤ b` avoids `(3, 4, 1, 2)`. -/
theorem avoids_perm3412_cycleIcc {n : ℕ} {a b : Fin n} (hab : a ≤ b) :
    (Fin.cycleIcc a b).AvoidsPattern PatternPerm.perm3412 :=
  (avoids_perm321_and_perm3412_of_strictMono_ne b (cycleIcc_strictMono_ne hab)).2

/-- For `a ≤ b` and `j ≠ b`, the only allowed spot at `j` for `Fin.cycleIcc a b` is `j` itself. -/
theorem allowedSpots_cycleIcc_of_ne {n : ℕ} {a b j : Fin n} (hab : a ≤ b) (hjb : j ≠ b) :
    allowedSpots (Fin.cycleIcc a b) j = {j} := by
  ext x
  rw [mem_allowedSpots_iff, Finset.mem_singleton]
  refine ⟨?_, fun h ↦ Or.inl h⟩
  rintro (rfl | ⟨hxj, hlt⟩)
  · rfl
  · exfalso
    by_cases hxb : x = b
    · subst x
      rw [Fin.lt_def, val_cycleIcc_of_le hab b, val_cycleIcc_of_le hab j] at hlt
      have := Fin.lt_def.mp hxj
      have := Fin.le_def.mp hab
      split_ifs at hlt <;> simp_all only [Fin.lt_def, not_lt, Fin.le_def] <;> omega
    · exact lt_asymm hlt (cycleIcc_strictMono_ne hab x j hxj hxb hjb)

/-- For `a ≤ b`, the allowed spots at `b` for `Fin.cycleIcc a b` are `Finset.Icc a b`. -/
theorem allowedSpots_cycleIcc_self {n : ℕ} {a b : Fin n} (hab : a ≤ b) :
    allowedSpots (Fin.cycleIcc a b) b = Finset.Icc a b := by
  ext x
  rw [mem_allowedSpots_iff, Finset.mem_Icc]
  constructor
  · rintro (rfl | ⟨hxb, hlt⟩)
    · exact ⟨hab, le_rfl⟩
    · refine ⟨?_, hxb.le⟩
      by_contra hnot
      have hxa : x < a := not_le.mp hnot
      rw [Fin.lt_def, val_cycleIcc_of_le hab b, val_cycleIcc_of_le hab x] at hlt
      have := Fin.lt_def.mp hxa
      have := Fin.le_def.mp hab
      split_ifs at hlt <;> simp_all only [Fin.lt_def, not_lt, Fin.le_def] <;> omega
  · rintro ⟨hax, hxb⟩
    rcases eq_or_lt_of_le hxb with rfl | hxb_lt
    · exact Or.inl rfl
    · refine Or.inr ⟨hxb_lt, ?_⟩
      rw [Fin.lt_def, val_cycleIcc_of_le hab b, val_cycleIcc_of_le hab x]
      have := Fin.le_def.mp hax
      have := Fin.lt_def.mp hxb_lt
      split_ifs <;> simp_all only [Fin.lt_def, not_lt, Fin.le_def] <;> omega

/-- For `a ≤ b`, the MVP outcome fiber of `Fin.cycleIcc a b` has cardinality `b.1 - a.1 + 1`. -/
theorem card_mvpFiber_cycleIcc {n : ℕ} {a b : Fin n} (hab : a ≤ b) :
    (mvpFiber (Fin.cycleIcc a b)).card = b.1 - a.1 + 1 := by
  rw [card_mvpFiber_eq_prod_of_avoids_perm321_and_perm3412
    (avoids_perm321_cycleIcc hab) (avoids_perm3412_cycleIcc hab)]
  rw [Finset.prod_eq_single b]
  · rw [allowedSpots_cycleIcc_self hab, Fin.card_Icc]
    have := Fin.le_def.mp hab
    omega
  · intro j _ hjb
    rw [allowedSpots_cycleIcc_of_ne hab hjb, Finset.card_singleton]
  · intro hb; exact absurd (Finset.mem_univ b) hb

/-- The MVP outcome fiber of `increasingKCycle a k hk hab` has cardinality `k`. -/
theorem card_mvpFiber_increasingKCycle {n : ℕ} (a : Fin n) (k : ℕ) (hk : 1 ≤ k)
    (hab : a.1 + k - 1 < n) :
    (mvpFiber (increasingKCycle a k hk hab)).card = k := by
  rw [increasingKCycle_def, card_mvpFiber_cycleIcc (Fin.le_def.mpr (by simp; omega))]
  simp only
  omega

/-- Every consecutive increasing `k`-cycle has MVP outcome fiber cardinality `k`. -/
theorem card_mvpFiber_of_isIncreasingKCycle {n : ℕ} {π : Equiv.Perm (Fin n)} {k : ℕ}
    (h : IsIncreasingKCycle π k) :
    (mvpFiber π).card = k := by
  obtain ⟨a, hk, hab, rfl⟩ := (isIncreasingKCycle_iff_exists_increasingKCycle π k).mp h
  exact card_mvpFiber_increasingKCycle a k hk hab

/-! ### Worked examples of increasing `k`-cycles -/

/-- One-line tuple evaluation of the increasing `3`-cycle `⟨2, 3, 4⟩ = (1, 3, 4, 2, 5, 6)` in `S_6`
(0-indexed `Fin.cycleIcc (1 : Fin 6) 3 = ![0, 2, 3, 1, 4, 5]`). -/
theorem coe_cycleIcc_one_three :
    ((Fin.cycleIcc (1 : Fin 6) 3 : Equiv.Perm (Fin 6)) : Fin 6 → Fin 6) =
      ![0, 2, 3, 1, 4, 5] := by
  funext j
  apply Fin.ext
  have hj := val_cycleIcc_of_le (by decide : (1 : Fin 6) ≤ 3) j
  fin_cases j <;> simpa using hj

/-- `Fin.cycleIcc (1 : Fin 6) 3` is an increasing `3`-cycle. -/
theorem isIncreasingKCycle_one_three :
    IsIncreasingKCycle (Fin.cycleIcc (1 : Fin 6) 3) 3 :=
  isIncreasingKCycle_cycleIcc (by decide : (1 : Fin 6) ≤ 3)

/-- Fiber cardinality of `(1, 3, 4, 2, 5, 6)`:
$|\mathcal{O}_{\mathrm{MVP}_6}^{-1}((1, 3, 4, 2, 5, 6))| = 3$. -/
theorem card_mvpFiber_cycleIcc_one_three :
    (mvpFiber (Fin.cycleIcc (1 : Fin 6) 3)).card = 3 :=
  card_mvpFiber_of_isIncreasingKCycle isIncreasingKCycle_one_three

/-- One-line tuple evaluation of the increasing `5`-cycle `⟨1, 2, 3, 4, 5⟩ = (2, 3, 4, 5, 1)` in
`S_5` (0-indexed `Fin.cycleIcc (0 : Fin 5) 4 = ![1, 2, 3, 4, 0]`). -/
theorem coe_cycleIcc_zero_four :
    ((Fin.cycleIcc (0 : Fin 5) 4 : Equiv.Perm (Fin 5)) : Fin 5 → Fin 5) =
      ![1, 2, 3, 4, 0] := by
  funext j
  apply Fin.ext
  have hj := val_cycleIcc_of_le (by decide : (0 : Fin 5) ≤ 4) j
  fin_cases j <;> simpa using hj

/-- `Fin.cycleIcc (0 : Fin 5) 4` is an increasing `5`-cycle. -/
theorem isIncreasingKCycle_zero_four :
    IsIncreasingKCycle (Fin.cycleIcc (0 : Fin 5) 4) 5 :=
  isIncreasingKCycle_cycleIcc (by decide : (0 : Fin 5) ≤ 4)

/-- Fiber cardinality of `(2, 3, 4, 5, 1)`:
$|\mathcal{O}_{\mathrm{MVP}_5}^{-1}((2, 3, 4, 5, 1))| = 5$. -/
theorem card_mvpFiber_cycleIcc_zero_four :
    (mvpFiber (Fin.cycleIcc (0 : Fin 5) 4)).card = 5 :=
  card_mvpFiber_of_isIncreasingKCycle isIncreasingKCycle_zero_four

/-! ### Consecutive decreasing `k`-cycles -/

/-- The consecutive decreasing `k`-cycle $\langle b, b - 1, \ldots, b - k + 1 \rangle$ in `S_n`,
defined as the inverse `(Fin.cycleIcc ⟨b.1 - (k - 1), _⟩ b)⁻¹`. -/
def decreasingKCycle {n : ℕ} (b : Fin n) (k : ℕ) (hk : 1 ≤ k) (hkb : k - 1 ≤ b.1) :
    Equiv.Perm (Fin n) :=
  (Fin.cycleIcc
    ⟨b.1 - (k - 1),
      calc b.1 - (k - 1) < b.1 - (k - 1) + k := Nat.lt_add_of_pos_right hk
        _ = b.1 - (k - 1) + (k - 1 + 1) := by rw [Nat.sub_add_cancel hk]
        _ = b.1 + 1 := by rw [← Nat.add_assoc, Nat.sub_add_cancel hkb]
        _ ≤ n := Nat.succ_le_of_lt b.isLt⟩
    b)⁻¹

/-- Unfolding formula expressing `decreasingKCycle` in terms of `(Fin.cycleIcc _ b)⁻¹`. -/
theorem decreasingKCycle_def {n : ℕ} (b : Fin n) (k : ℕ) (hk : 1 ≤ k) (hkb : k - 1 ≤ b.1) :
    decreasingKCycle b k hk hkb =
      (Fin.cycleIcc ⟨b.1 - (k - 1), Nat.lt_of_le_of_lt (Nat.sub_le _ _) b.isLt⟩ b)⁻¹ := by
  rfl

/-- Predicate characterizing consecutive decreasing `k`-cycles in `Perm (Fin n)`: permutations of
the form `(Fin.cycleIcc c b)⁻¹` with `1 ≤ k`, `c ≤ b`, and `b.1 - c.1 + 1 = k`. -/
def IsDecreasingKCycle {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) : Prop :=
  1 ≤ k ∧ ∃ c b : Fin n, c ≤ b ∧ b.1 - c.1 + 1 = k ∧ π = (Fin.cycleIcc c b)⁻¹

/-- Unfolding formula for `IsDecreasingKCycle`. -/
theorem isDecreasingKCycle_def {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) :
    IsDecreasingKCycle π k =
      (1 ≤ k ∧ ∃ c b : Fin n, c ≤ b ∧ b.1 - c.1 + 1 = k ∧ π = (Fin.cycleIcc c b)⁻¹) := by
  rfl

@[simp] theorem isDecreasingKCycle_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {k : ℕ} :
    IsDecreasingKCycle π k ↔
      1 ≤ k ∧ ∃ c b : Fin n, c ≤ b ∧ b.1 - c.1 + 1 = k ∧ π = (Fin.cycleIcc c b)⁻¹ := by
  rfl

/-- Every `decreasingKCycle b k hk hkb` satisfies `IsDecreasingKCycle · k`. -/
theorem isDecreasingKCycle_decreasingKCycle {n : ℕ} (b : Fin n) (k : ℕ) (hk : 1 ≤ k)
    (hkb : k - 1 ≤ b.1) :
    IsDecreasingKCycle (decreasingKCycle b k hk hkb) k := by
  rw [isDecreasingKCycle_iff, decreasingKCycle_def]
  refine ⟨hk, ⟨b.1 - (k - 1), Nat.lt_of_le_of_lt (Nat.sub_le _ _) b.isLt⟩, b,
    Fin.le_def.mpr (Nat.sub_le _ _), by simp; omega, rfl⟩

/-- Every `(Fin.cycleIcc c b)⁻¹` with `c ≤ b` is a decreasing `(b.1 - c.1 + 1)`-cycle. -/
theorem isDecreasingKCycle_inv_cycleIcc {n : ℕ} {c b : Fin n} (hcb : c ≤ b) :
    IsDecreasingKCycle ((Fin.cycleIcc c b)⁻¹) (b.1 - c.1 + 1) :=
  ⟨by omega, c, b, hcb, rfl, rfl⟩

/-- Equivalence between `IsDecreasingKCycle` and the `decreasingKCycle` constructor. -/
theorem isDecreasingKCycle_iff_exists_decreasingKCycle {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) :
    IsDecreasingKCycle π k ↔
      ∃ (b : Fin n) (hk : 1 ≤ k) (hkb : k - 1 ≤ b.1), π = decreasingKCycle b k hk hkb := by
  constructor
  · rintro ⟨hk, c, b, hcb, hlen, rfl⟩
    have hle : c.1 ≤ b.1 := Fin.le_def.mp hcb
    have hkb : k - 1 ≤ b.1 := by omega
    refine ⟨b, hk, hkb, ?_⟩
    rw [decreasingKCycle_def]
    congr 2
    exact Fin.ext (by simp; omega)
  · rintro ⟨b, hk, hkb, rfl⟩
    exact isDecreasingKCycle_decreasingKCycle b k hk hkb

/-- One-line value formula for `(Fin.cycleIcc c b)⁻¹` when `c ≤ b`: index `c` maps to `b`,
entries in `(c, b]` shift down by `1`, and all indices outside `[c, b]` are fixed. -/
theorem val_inv_cycleIcc_of_le {n : ℕ} {c b : Fin n} (hcb : c ≤ b) (j : Fin n) :
    ((Fin.cycleIcc c b)⁻¹ j).1 =
      if j < c then j.1
      else if j = c then b.1
      else if j ≤ b then j.1 - 1
      else j.1 := by
  have hinv : ∀ y : Fin n, Fin.cycleIcc c b y = j → ((Fin.cycleIcc c b)⁻¹ j).1 = y.1 := by
    intro y hy
    rw [← hy]
    simp
  split_ifs with hjc hjeq hjb
  · exact hinv j (Fin.ext (by rw [val_cycleIcc_of_le hcb j]; simp [hjc]))
  · subst hjeq
    exact hinv b (Fin.ext (by
      rw [val_cycleIcc_of_le hcb b]
      simp [not_lt.mpr hcb]))
  · have hcj : c < j := lt_of_le_of_ne (not_lt.mp hjc) (Ne.symm hjeq)
    have hlt_n : j.1 - 1 < n := Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt
    let y : Fin n := ⟨j.1 - 1, hlt_n⟩
    have hcy : ¬ y < c := by
      rw [Fin.lt_def]; have := Fin.lt_def.mp hcj; change ¬ j.1 - 1 < c.1; omega
    have hyb : y < b := by
      rw [Fin.lt_def]; have := Fin.lt_def.mp hcj; have := Fin.le_def.mp hjb
      change j.1 - 1 < b.1; omega
    have heq : Fin.cycleIcc c b y = j := Fin.ext (by
      rw [val_cycleIcc_of_le hcb y]
      simp only [hcy, hyb, ↓reduceIte]
      have := Fin.lt_def.mp hcj; change j.1 - 1 + 1 = j.1; omega)
    exact hinv y heq
  · have hbj : b < j := not_le.mp hjb
    have hjc' : ¬ j < c := not_lt.mpr (hcb.trans hbj.le)
    exact hinv j (Fin.ext (by
      rw [val_cycleIcc_of_le hcb j]
      simp [hjc', not_lt.mpr hbj.le, ne_of_gt hbj]))

/-- One-line value formula for `decreasingKCycle b k hk hkb`. -/
theorem val_decreasingKCycle {n : ℕ} (b : Fin n) (k : ℕ) (hk : 1 ≤ k) (hkb : k - 1 ≤ b.1)
    (j : Fin n) :
    (decreasingKCycle b k hk hkb j).1 =
      if j.1 < b.1 - (k - 1) then j.1
      else if j.1 = b.1 - (k - 1) then b.1
      else if j.1 ≤ b.1 then j.1 - 1
      else j.1 := by
  let c : Fin n := ⟨b.1 - (k - 1), Nat.lt_of_le_of_lt (Nat.sub_le _ _) b.isLt⟩
  have hcb : c ≤ b := Fin.le_def.mpr (Nat.sub_le _ _)
  rw [decreasingKCycle_def, val_inv_cycleIcc_of_le hcb j]
  have h1 : (j < c) ↔ (j.1 < b.1 - (k - 1)) := Fin.lt_def
  have h2 : (j = c) ↔ (j.1 = b.1 - (k - 1)) := Fin.ext_iff
  have h3 : (j ≤ b) ↔ (j.1 ≤ b.1) := Fin.le_def
  simp only [h1, h2, h3]

/-- Every inverse consecutive cycle `(Fin.cycleIcc c b)⁻¹` with `c ≤ b` avoids `(3, 2, 1)`. -/
theorem avoids_perm321_inv_cycleIcc {n : ℕ} {c b : Fin n} (hcb : c ≤ b) :
    ((Fin.cycleIcc c b)⁻¹).AvoidsPattern PatternPerm.perm321 := by
  rw [Equiv.Perm.avoidsPattern_inv_iff, PatternPerm.inv_perm321]
  exact avoids_perm321_cycleIcc hcb

/-- Every inverse consecutive cycle `(Fin.cycleIcc c b)⁻¹` with `c ≤ b` avoids `(3, 4, 1, 2)`. -/
theorem avoids_perm3412_inv_cycleIcc {n : ℕ} {c b : Fin n} (hcb : c ≤ b) :
    ((Fin.cycleIcc c b)⁻¹).AvoidsPattern PatternPerm.perm3412 := by
  rw [Equiv.Perm.avoidsPattern_inv_iff, PatternPerm.inv_perm3412]
  exact avoids_perm3412_cycleIcc hcb

/-- For `c ≤ b` and `j ∈ Finset.Ioc c b`, the allowed spots at `j` for `(Fin.cycleIcc c b)⁻¹`
are `{c, j}`. -/
theorem allowedSpots_inv_cycleIcc_of_mem_Ioc {n : ℕ} {c b j : Fin n} (hcb : c ≤ b)
    (hj : j ∈ Finset.Ioc c b) :
    allowedSpots ((Fin.cycleIcc c b)⁻¹) j = {c, j} := by
  obtain ⟨hcj, hjb⟩ := Finset.mem_Ioc.mp hj
  ext x
  rw [mem_allowedSpots_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | ⟨hxj, hlt⟩)
    · exact Or.inr rfl
    · left
      by_contra hxc
      rw [Fin.lt_def, val_inv_cycleIcc_of_le hcb j, val_inv_cycleIcc_of_le hcb x] at hlt
      have := Fin.lt_def.mp hcj
      have := Fin.le_def.mp hjb
      have := Fin.lt_def.mp hxj
      split_ifs at hlt <;> simp_all only [Fin.lt_def, not_lt, Fin.le_def] <;> omega
  · rintro (hxc | hxj)
    · subst x
      refine Or.inr ⟨hcj, ?_⟩
      rw [Fin.lt_def, val_inv_cycleIcc_of_le hcb j, val_inv_cycleIcc_of_le hcb c]
      have := Fin.lt_def.mp hcj
      have := Fin.le_def.mp hjb
      split_ifs <;> simp_all only [Fin.lt_def, not_lt, Fin.le_def] <;> omega
    · exact Or.inl hxj

/-- For `c ≤ b` and `j ∉ Finset.Ioc c b`, the only allowed spot at `j` for `(Fin.cycleIcc c b)⁻¹`
is `j` itself. -/
theorem allowedSpots_inv_cycleIcc_of_notMem_Ioc {n : ℕ} {c b j : Fin n} (hcb : c ≤ b)
    (hj : j ∉ Finset.Ioc c b) :
    allowedSpots ((Fin.cycleIcc c b)⁻¹) j = {j} := by
  rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hj
  ext x
  rw [mem_allowedSpots_iff, Finset.mem_singleton]
  refine ⟨?_, fun h ↦ Or.inl h⟩
  rintro (rfl | ⟨hxj, hlt⟩)
  · rfl
  · exfalso
    rw [Fin.lt_def, val_inv_cycleIcc_of_le hcb j, val_inv_cycleIcc_of_le hcb x] at hlt
    have := Fin.le_def.mp hcb
    have := Fin.lt_def.mp hxj
    rcases hj with hjc | hbj <;> [have := Fin.le_def.mp hjc; have := Fin.lt_def.mp hbj] <;>
      split_ifs at hlt <;> simp_all only [Fin.lt_def, not_lt, Fin.le_def] <;> omega

/-- For `c ≤ b`, the MVP outcome fiber of `(Fin.cycleIcc c b)⁻¹` has cardinality
`2 ^ (b.1 - c.1)`. -/
theorem card_mvpFiber_inv_cycleIcc {n : ℕ} {c b : Fin n} (hcb : c ≤ b) :
    (mvpFiber ((Fin.cycleIcc c b)⁻¹)).card = 2 ^ (b.1 - c.1) := by
  rw [card_mvpFiber_eq_prod_of_avoids_perm321_and_perm3412
    (avoids_perm321_inv_cycleIcc hcb) (avoids_perm3412_inv_cycleIcc hcb)]
  have hcard_j : ∀ j : Fin n,
      (allowedSpots ((Fin.cycleIcc c b)⁻¹) j).card = if j ∈ Finset.Ioc c b then 2 else 1 := by
    intro j
    by_cases hj : j ∈ Finset.Ioc c b
    · simp only [hj, ↓reduceIte, allowedSpots_inv_cycleIcc_of_mem_Ioc hcb hj,
        Finset.card_pair (ne_of_lt (Finset.mem_Ioc.mp hj).1)]
    · simp only [hj, ↓reduceIte,
        allowedSpots_inv_cycleIcc_of_notMem_Ioc hcb hj, Finset.card_singleton]
  simp only [hcard_j, Finset.prod_ite, Finset.prod_const_one, Finset.prod_const, mul_one]
  have hfilter : (Finset.univ.filter fun j : Fin n ↦ j ∈ Finset.Ioc c b) = Finset.Ioc c b := by
    ext j; simp
  rw [hfilter]
  congr 1
  have hins : insert c (Finset.Ioc c b) = Finset.Icc c b := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Ioc, Finset.mem_Icc]
    exact ⟨fun h ↦ h.elim (fun heq ↦ ⟨heq.symm.le, heq ▸ hcb⟩) fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩,
      fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h1).elim (fun heq ↦ Or.inl heq.symm)
        fun hlt ↦ Or.inr ⟨hlt, h2⟩⟩
  have hc_not : c ∉ Finset.Ioc c b := by simp
  have hcard_ins := congrArg Finset.card hins
  rw [Finset.card_insert_of_notMem hc_not, Fin.card_Icc] at hcard_ins
  have := Fin.le_def.mp hcb
  omega

/-- The MVP outcome fiber of `decreasingKCycle b k hk hkb` has cardinality `2 ^ (k - 1)`. -/
theorem card_mvpFiber_decreasingKCycle {n : ℕ} (b : Fin n) (k : ℕ) (hk : 1 ≤ k)
    (hkb : k - 1 ≤ b.1) :
    (mvpFiber (decreasingKCycle b k hk hkb)).card = 2 ^ (k - 1) := by
  rw [decreasingKCycle_def, card_mvpFiber_inv_cycleIcc (Fin.le_def.mpr (Nat.sub_le _ _))]
  congr 1
  simp only
  omega

/-- Every consecutive decreasing `k`-cycle has MVP outcome fiber cardinality `2 ^ (k - 1)`. -/
theorem card_mvpFiber_of_isDecreasingKCycle {n : ℕ} {π : Equiv.Perm (Fin n)} {k : ℕ}
    (h : IsDecreasingKCycle π k) :
    (mvpFiber π).card = 2 ^ (k - 1) := by
  obtain ⟨b, hk, hkb, rfl⟩ := (isDecreasingKCycle_iff_exists_decreasingKCycle π k).mp h
  exact card_mvpFiber_decreasingKCycle b k hk hkb

/-! ### Worked examples of decreasing `k`-cycles -/

/-- One-line tuple evaluation of the decreasing `3`-cycle `⟨6, 5, 4⟩ = (1, 2, 3, 6, 4, 5)` in `S_6`
(0-indexed `(Fin.cycleIcc (3 : Fin 6) 5)⁻¹ = ![0, 1, 2, 5, 3, 4]`). -/
theorem coe_inv_cycleIcc_three_five :
    (((Fin.cycleIcc (3 : Fin 6) 5)⁻¹ : Equiv.Perm (Fin 6)) : Fin 6 → Fin 6) =
      ![0, 1, 2, 5, 3, 4] := by
  funext j
  apply Fin.ext
  have hj := val_inv_cycleIcc_of_le (by decide : (3 : Fin 6) ≤ 5) j
  fin_cases j <;> simpa using hj

/-- `(Fin.cycleIcc (3 : Fin 6) 5)⁻¹` is a decreasing `3`-cycle. -/
theorem isDecreasingKCycle_three_five :
    IsDecreasingKCycle ((Fin.cycleIcc (3 : Fin 6) 5)⁻¹) 3 :=
  isDecreasingKCycle_inv_cycleIcc (by decide : (3 : Fin 6) ≤ 5)

/-- Fiber cardinality of `(1, 2, 3, 6, 4, 5)`:
$|\mathcal{O}_{\mathrm{MVP}_6}^{-1}((1, 2, 3, 6, 4, 5))| = 4$. -/
theorem card_mvpFiber_inv_cycleIcc_three_five :
    (mvpFiber ((Fin.cycleIcc (3 : Fin 6) 5)⁻¹)).card = 4 :=
  card_mvpFiber_of_isDecreasingKCycle isDecreasingKCycle_three_five

/-- Refutation of the intermediate exponent typo $2^{2 - 1}$ on `(1, 2, 3, 6, 4, 5)`: the fiber
cardinality is $2^{3 - 1} = 4 \neq 2^{2 - 1}$. -/
theorem card_mvpFiber_inv_cycleIcc_three_five_ne_two_pow_one :
    (mvpFiber ((Fin.cycleIcc (3 : Fin 6) 5)⁻¹)).card ≠ 2 ^ (2 - 1) := by
  rw [card_mvpFiber_inv_cycleIcc_three_five]
  decide

/-- One-line tuple evaluation of the decreasing `5`-cycle `⟨5, 4, 3, 2, 1⟩ = (5, 1, 2, 3, 4)` in
`S_5` (0-indexed `(Fin.cycleIcc (0 : Fin 5) 4)⁻¹ = ![4, 0, 1, 2, 3]`). -/
theorem coe_inv_cycleIcc_zero_four :
    (((Fin.cycleIcc (0 : Fin 5) 4)⁻¹ : Equiv.Perm (Fin 5)) : Fin 5 → Fin 5) =
      ![4, 0, 1, 2, 3] := by
  funext j
  apply Fin.ext
  have hj := val_inv_cycleIcc_of_le (by decide : (0 : Fin 5) ≤ 4) j
  fin_cases j <;> simpa using hj

/-- `(Fin.cycleIcc (0 : Fin 5) 4)⁻¹` is a decreasing `5`-cycle. -/
theorem isDecreasingKCycle_zero_four :
    IsDecreasingKCycle ((Fin.cycleIcc (0 : Fin 5) 4)⁻¹) 5 :=
  isDecreasingKCycle_inv_cycleIcc (by decide : (0 : Fin 5) ≤ 4)

/-- `(Fin.cycleIcc (0 : Fin 5) 4)⁻¹` (`(5, 1, 2, 3, 4)`) is not an increasing `5`-cycle. -/
theorem not_isIncreasingKCycle_inv_cycleIcc_zero_four :
    ¬ IsIncreasingKCycle ((Fin.cycleIcc (0 : Fin 5) 4)⁻¹) 5 := by
  rintro ⟨_, a, b, _, hlen, heq⟩
  have ha0 : a = 0 := Fin.ext (by have := b.isLt; omega)
  have hb4 : b = 4 := Fin.ext (by have := b.isLt; omega)
  subst ha0; subst hb4
  have h0 : ((Fin.cycleIcc (0 : Fin 5) 4)⁻¹ : Equiv.Perm (Fin 5)) 0 =
      (Fin.cycleIcc (0 : Fin 5) 4 : Equiv.Perm (Fin 5)) 0 := congrArg (fun σ ↦ σ 0) heq
  have hlhs := congrFun coe_inv_cycleIcc_zero_four 0
  have hrhs := congrFun coe_cycleIcc_zero_four 0
  rw [hlhs, hrhs] at h0
  revert h0; decide

/-- Fiber cardinality of `(5, 1, 2, 3, 4)`:
$|\mathcal{O}_{\mathrm{MVP}_5}^{-1}((5, 1, 2, 3, 4))| = 16$. -/
theorem card_mvpFiber_inv_cycleIcc_zero_four :
    (mvpFiber ((Fin.cycleIcc (0 : Fin 5) 4)⁻¹)).card = 16 :=
  card_mvpFiber_of_isDecreasingKCycle isDecreasingKCycle_zero_four

end Papers.arxiv_2207_13041
