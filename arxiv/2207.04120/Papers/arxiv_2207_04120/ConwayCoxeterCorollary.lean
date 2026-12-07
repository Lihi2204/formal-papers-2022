module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Pablo Maldonado, "Frieze matrices and
   infinite frieze patterns with coefficients", arXiv:2207.04120 (v3),
   https://arxiv.org/abs/2207.04120. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.ConwayCoxeterFrieze.Basic
public import Papers.arxiv_2207_04120.FriezeDeterminant

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conway–Coxeter Determinant Corollary and Canonical Frieze Bridges

Formalization of Corollary `\label{Cor:Theorem Conway-Coxeter}` (`[BroCI, Theorem 4]`) from
`arXiv:2207.04120v3` on both `Papers.arxiv_2207_04120.ConwayCoxeterFrieze` and
`Combinatorics.ClassicalFrieze`, together with two-way bridges between them, proved under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2207_04120

open PaperLib

/-! ### Conway–Coxeter Integer Frieze Pattern API -/

namespace ConwayCoxeterFrieze

/-- Congruence for `ConwayCoxeterFrieze.entry` across equal integer indices. -/
theorem entry_congr (F : ConwayCoxeterFrieze) {i₁ j₁ i₂ j₂ : ℤ} {h₁ : i₁ ≤ j₁}
    (hi : i₁ = i₂) (hj : j₁ = j₂) (h₂ : i₂ ≤ j₂ := by omega) :
    F.entry i₁ j₁ h₁ = F.entry i₂ j₂ h₂ := by
  subst hi hj; rfl

/-- Two Conway–Coxeter frieze patterns are equal iff all entries `F.entry i j` agree for
`i ≤ j`. -/
@[ext]
theorem ext_entry {F₁ F₂ : ConwayCoxeterFrieze}
    (h : ∀ (i j : ℤ) (hij : i ≤ j), F₁.entry i j hij = F₂.entry i j hij) : F₁ = F₂ := by
  ext ⟨⟨i, j⟩, hij⟩
  rw [← ConwayCoxeterFrieze.entry_def, ← ConwayCoxeterFrieze.entry_def]
  exact h i j hij

/-- Diagonal entries of a Conway–Coxeter frieze pattern vanish. -/
@[simp, grind =]
theorem diag_zero (F : ConwayCoxeterFrieze) (i : ℤ) : F.entry i i = 0 := by
  rw [ConwayCoxeterFrieze.entry_def]; exact F.diag_zero_aux i

/-- Superdiagonal entries `f_{i, i+1}` of a Conway–Coxeter frieze pattern equal `1`. -/
@[simp, grind =]
theorem superdiag_one (F : ConwayCoxeterFrieze) (i : ℤ) : F.entry i (i + 1) = 1 := by
  rw [ConwayCoxeterFrieze.entry_def]; exact F.superdiag_one_aux i

/-- Unimodular diamond relation `f_{i,j} f_{i+1,j+1} - f_{i+1,j} f_{i,j+1} = 1` for `i + 1 ≤ j`. -/
theorem diamond (F : ConwayCoxeterFrieze) (i j : ℤ) (hij : i + 1 ≤ j := by omega) :
    F.entry i j * F.entry (i + 1) (j + 1) - F.entry (i + 1) j * F.entry i (j + 1) = 1 := by
  simp only [ConwayCoxeterFrieze.entry_def]; exact F.diamond_aux i j hij

/-- The quiddity row `a_i = f_{i, i+2}` of a Conway–Coxeter frieze pattern. -/
@[expose] def quiddity (F : ConwayCoxeterFrieze) (i : ℤ) : ℤ := F.entry i (i + 2)

/-- Definitional unfolding of `ConwayCoxeterFrieze.quiddity`. -/
theorem quiddity_def (F : ConwayCoxeterFrieze) : F.quiddity = fun i : ℤ ↦ F.entry i (i + 2) := rfl

/-- Evaluation of `ConwayCoxeterFrieze.quiddity` at `i : ℤ`. -/
@[simp, grind =]
theorem quiddity_apply (F : ConwayCoxeterFrieze) (i : ℤ) : F.quiddity i = F.entry i (i + 2) := rfl

/-- The `k`-tuple quiddity sequence `(a_1, ..., a_k)` of a Conway–Coxeter frieze pattern. -/
@[expose] def quidditySeq (F : ConwayCoxeterFrieze) (k : ℕ) : Fin k → ℤ :=
  fun r ↦ F.quiddity ((r : ℕ) + 1)

/-- Definitional unfolding of `ConwayCoxeterFrieze.quidditySeq`. -/
theorem quidditySeq_def (F : ConwayCoxeterFrieze) (k : ℕ) :
    F.quidditySeq k = fun r : Fin k ↦ F.quiddity ((r : ℕ) + 1) := rfl

/-- Evaluation of `ConwayCoxeterFrieze.quidditySeq` at `r : Fin k`. -/
@[simp, grind =]
theorem quidditySeq_apply (F : ConwayCoxeterFrieze) (k : ℕ) (r : Fin k) :
    F.quidditySeq k r = F.quiddity ((r : ℕ) + 1) := rfl

/-- A Conway–Coxeter frieze pattern is finite of order `k` if `0 < k` and `f_{i, i + k - 1} = 1` for
all `i : ℤ`. -/
def HasOrder (F : ConwayCoxeterFrieze) (k : ℕ) : Prop :=
  0 < k ∧ ∀ i : ℤ, F.entry i (i + (k - 1 : ℕ)) = 1

/-- Unfolding characterization of `ConwayCoxeterFrieze.HasOrder`. -/
@[simp, grind =]
theorem hasOrder_iff (F : ConwayCoxeterFrieze) (k : ℕ) :
    F.HasOrder k ↔ 0 < k ∧ ∀ i : ℤ, F.entry i (i + (k - 1 : ℕ)) = 1 := Iff.rfl

/-- Equivalent `ℤ`-offset formulation of the row-of-ones identity for `F.HasOrder k`. -/
theorem HasOrder.entry_add_sub_one {F : ConwayCoxeterFrieze} {k : ℕ} (hk : F.HasOrder k) (i : ℤ) :
    F.entry i (i + k - 1) (by have := hk.1; omega) = 1 := by
  have hpos := hk.1
  rw [F.entry_congr rfl (show i + (k : ℤ) - 1 = i + ((k - 1 : ℕ) : ℤ) by omega)]
  exact hk.2 i

/-- Every Conway–Coxeter frieze pattern of order `k` satisfies `2 ≤ k`. -/
theorem HasOrder.two_le {F : ConwayCoxeterFrieze} {k : ℕ} (h : F.HasOrder k) : 2 ≤ k := by
  rcases h with ⟨hk0, hrow⟩
  by_contra hlt
  obtain rfl : k = 1 := by omega
  have h01 : F.entry 0 0 = 1 := by simpa using hrow 0
  rw [F.diag_zero 0] at h01
  omega

/-- A finite positive integer frieze pattern of order `k` has order `k` and strictly positive
entries in all intermediate rows `i < j < i + k`. -/
def IsPositiveOfOrder (F : ConwayCoxeterFrieze) (k : ℕ) : Prop :=
  F.HasOrder k ∧ ∀ (i j : ℤ) (hij : i < j), j < i + k → 0 < F.entry i j

/-- Unfolding characterization of `ConwayCoxeterFrieze.IsPositiveOfOrder`. -/
@[simp, grind =]
theorem isPositiveOfOrder_iff (F : ConwayCoxeterFrieze) (k : ℕ) :
    F.IsPositiveOfOrder k ↔
      F.HasOrder k ∧ ∀ (i j : ℤ) (hij : i < j), j < i + k → 0 < F.entry i j := Iff.rfl

/-- Global `p`-periodicity of a Conway–Coxeter frieze pattern across all `i ≤ j` in `ℤ`. -/
def HasPeriod (F : ConwayCoxeterFrieze) (p : ℕ) : Prop :=
  0 < p ∧ ∀ (i j : ℤ) (hij : i ≤ j), F.entry i j = F.entry (i + p) (j + p)

/-- Unfolding characterization of `ConwayCoxeterFrieze.HasPeriod`. -/
@[simp, grind =]
theorem hasPeriod_iff (F : ConwayCoxeterFrieze) (p : ℕ) :
    F.HasPeriod p ↔
      0 < p ∧ ∀ (i j : ℤ) (hij : i ≤ j), F.entry i j = F.entry (i + p) (j + p) := Iff.rfl

/-- Periodicity of period `p` on the fundamental frieze strip `i ≤ j ≤ i + p`. -/
def HasStripPeriod (F : ConwayCoxeterFrieze) (p : ℕ) : Prop :=
  0 < p ∧ ∀ (i j : ℤ) (hij : i ≤ j), j ≤ i + p → F.entry i j = F.entry (i + p) (j + p)

/-- Unfolding characterization of `ConwayCoxeterFrieze.HasStripPeriod`. -/
@[simp, grind =]
theorem hasStripPeriod_iff (F : ConwayCoxeterFrieze) (p : ℕ) :
    F.HasStripPeriod p ↔
      0 < p ∧ ∀ (i j : ℤ) (hij : i ≤ j), j ≤ i + p → F.entry i j = F.entry (i + p) (j + p) :=
  Iff.rfl

/-- Global `p`-periodicity implies `p`-periodicity on the fundamental frieze strip. -/
theorem HasPeriod.hasStripPeriod {F : ConwayCoxeterFrieze} {p : ℕ} (h : F.HasPeriod p) :
    F.HasStripPeriod p :=
  ⟨h.1, fun i j hij _ ↦ h.2 i j hij⟩

/-! ### Bounding Zero Row, Glide Symmetry, and Strip Periodicity -/

private def shiftedConeMatrix (F : ConwayCoxeterFrieze) (m : ℤ) (k : ℕ) :
    Matrix (Fin k) (Fin k) ℤ :=
  fun r s ↦
    if h : r ≤ s then F.entry (m + r) (m + s) (by have : (r : ℕ) ≤ (s : ℕ) := h; omega)
    else F.entry (m + s) (m + r) (by have : ¬ (r : ℕ) ≤ (s : ℕ) := h; omega)

private theorem shiftedConeMatrix_of_le (F : ConwayCoxeterFrieze) (m : ℤ) {k : ℕ} {r s : Fin k}
    (h : r ≤ s) :
    shiftedConeMatrix F m k r s =
      F.entry (m + r) (m + s) (by have : (r : ℕ) ≤ (s : ℕ) := h; omega) :=
  dite_eq_left h

private theorem isFriezeMatrix_shiftedConeMatrix {F : ConwayCoxeterFrieze} {k : ℕ}
    (hnz : ∀ (i j : ℤ) (hij : i < j), j < i + k → F.entry i j ≠ 0) (m : ℤ) :
    IsFriezeMatrix (shiftedConeMatrix F m k) where
  isSymm := Matrix.IsSymm.ext fun r s ↦ by
    rcases lt_trichotomy r s with hrs | rfl | hsr
    · simp [shiftedConeMatrix, hrs.le, not_le_of_gt hrs]
    · rfl
    · simp [shiftedConeMatrix, hsr.le, not_le_of_gt hsr]
  eq_zero_iff r s := by
    constructor
    · intro h0; by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [shiftedConeMatrix_of_le F m hlt.le] at h0
        have : (r : ℕ) < (s : ℕ) := hlt; exact hnz (m + r) (m + s) (by omega) (by omega) h0
      · have hs : shiftedConeMatrix F m k s r = 0 := by
          simpa [shiftedConeMatrix, hgt.le, not_le_of_gt hgt] using h0
        rw [shiftedConeMatrix_of_le F m hgt.le] at hs
        have : (s : ℕ) < (r : ℕ) := hgt; exact hnz (m + s) (m + r) (by omega) (by omega) hs
    · rintro rfl; simp [shiftedConeMatrix]
  diamond r r' s s' hr' hs' hrs := by
    have hrs_nat : (r : ℕ) < (s : ℕ) := hrs
    have ⟨hrr', hss', hr's, hrs', hr's'⟩ : r ≤ r' ∧ s ≤ s' ∧ r' ≤ s ∧ r ≤ s' ∧ r' ≤ s' :=
      ⟨Fin.le_def.mpr (by omega), Fin.le_def.mpr (by omega), Fin.le_def.mpr (by omega),
        Fin.le_def.mpr (by omega), Fin.le_def.mpr (by omega)⟩
    rw [shiftedConeMatrix_of_le F m hrs.le, shiftedConeMatrix_of_le F m hr's',
      shiftedConeMatrix_of_le F m hr's, shiftedConeMatrix_of_le F m hrs',
      shiftedConeMatrix_of_le F m hrr', shiftedConeMatrix_of_le F m hss']
    have mr' : m + (r' : ℕ) = m + (r : ℕ) + 1 := by omega
    have ms' : m + (s' : ℕ) = m + (s : ℕ) + 1 := by omega
    have h1 : F.entry (m + r) (m + r') (by omega) = 1 := by simp [mr']
    have h2 : F.entry (m + s) (m + s') (by omega) = 1 := by simp [ms']
    rw [h1, h2, mul_one, F.entry_congr mr' ms', F.entry_congr mr' rfl, F.entry_congr rfl ms']
    exact F.diamond (m + r) (m + s) (by omega)

/-- If `F` has order `k ≥ 3` and no intermediate entries in `i < j < i + k` vanish, then the
`k`-th diagonal `f_{i, i + k}` vanishes identically. -/
theorem HasOrder.entry_add_eq_zero {F : ConwayCoxeterFrieze} {k : ℕ} (hk : F.HasOrder k)
    (hk3 : 3 ≤ k) (hnz : ∀ (i j : ℤ) (hij : i < j), j < i + k → F.entry i j ≠ 0) (i : ℤ) :
    F.entry i (i + k) = 0 := by
  have hd := F.diamond i (i + k - 1) (by omega)
  have h1 : F.entry i (i + k - 1) = 1 := hk.entry_add_sub_one i
  have h2 : F.entry (i + 1) (i + k - 1 + 1) = 1 := by
    rw [F.entry_congr rfl (show i + (k : ℤ) - 1 + 1 = (i + 1) + (k : ℤ) - 1 by omega)]
    exact hk.entry_add_sub_one (i + 1)
  rw [h1, h2, mul_one] at hd
  have hmul : F.entry (i + 1) (i + k - 1) * F.entry i (i + k) = 0 := by
    rw [F.entry_congr rfl (show i + (k : ℤ) - 1 + 1 = i + k by omega)] at hd
    linear_combination -hd
  exact (mul_eq_zero.mp hmul).resolve_left (hnz (i + 1) (i + k - 1) (by omega) (by omega))

/-- Under the hypotheses of `HasOrder.entry_add_eq_zero`, the `(k + 1)`-st diagonal equals `-1`. -/
theorem HasOrder.entry_add_succ_eq_neg_one {F : ConwayCoxeterFrieze} {k : ℕ} (hk : F.HasOrder k)
    (hk3 : 3 ≤ k) (hnz : ∀ (i j : ℤ) (hij : i < j), j < i + k → F.entry i j ≠ 0) (i : ℤ) :
    F.entry i (i + k + 1) = -1 := by
  have hd := F.diamond i (i + k) (by omega)
  have h0b : F.entry (i + 1) (i + k + 1) = 0 := by
    rw [F.entry_congr rfl (show i + (k : ℤ) + 1 = (i + 1) + k by omega)]
    exact hk.entry_add_eq_zero hk3 hnz (i + 1)
  have h1 : F.entry (i + 1) (i + k) = 1 := by
    rw [F.entry_congr rfl (show i + (k : ℤ) = (i + 1) + k - 1 by omega)]
    exact hk.entry_add_sub_one (i + 1)
  rw [hk.entry_add_eq_zero hk3 hnz i, h0b, h1] at hd
  linear_combination -hd

/-- Glide reflection symmetry on the fundamental strip `i ≤ j ≤ i + k` of a finite Conway–Coxeter
frieze without internal zeros: `f_{i, j} = f_{j, i + k}`. -/
theorem HasOrder.glide_symm {F : ConwayCoxeterFrieze} {k : ℕ} (hk : F.HasOrder k) (hk3 : 3 ≤ k)
    (hnz : ∀ (i j : ℤ) (hij : i < j), j < i + k → F.entry i j ≠ 0) {i j : ℤ} (hij : i ≤ j)
    (hjk : j ≤ i + k) : F.entry i j = F.entry j (i + k) := by
  rcases eq_or_lt_of_le hij with rfl | hij_lt
  · rw [F.diag_zero, hk.entry_add_eq_zero hk3 hnz]
  rcases eq_or_lt_of_le hjk with rfl | hjk_lt
  · rw [hk.entry_add_eq_zero hk3 hnz, F.diag_zero]
  by_cases hj1 : j = i + k - 1
  · subst hj1
    have h2 : F.entry (i + k - 1) (i + k) = 1 := by
      rw [F.entry_congr rfl (show i + (k : ℤ) = (i + k - 1) + 1 by omega)]
      exact F.superdiag_one (i + k - 1)
    rw [hk.entry_add_sub_one i, h2]
  have hj_le : j ≤ i + k - 2 := by omega
  have hp1 := (isFriezeMatrix_shiftedConeMatrix hnz i).ptolemy_domain
    (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
    (k := ⟨(j - i).toNat, by omega⟩) (l := ⟨k - 1, by omega⟩)
    (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_le_mk.mpr (by omega))
  repeat rw [shiftedConeMatrix_of_le F i (Fin.mk_le_mk.mpr (by omega))] at hp1
  have hp2 := (isFriezeMatrix_shiftedConeMatrix hnz (i + 1)).ptolemy_domain
    (i := ⟨0, by omega⟩) (j := ⟨(j - i - 1).toNat, by omega⟩)
    (k := ⟨k - 2, by omega⟩) (l := ⟨k - 1, by omega⟩)
    (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_le_mk.mpr (by omega))
  repeat rw [shiftedConeMatrix_of_le F (i + 1) (Fin.mk_le_mk.mpr (by omega))] at hp2
  dsimp only at hp1 hp2
  have eq1 : F.entry i j * F.entry (i + 1) (i + k - 1) =
      F.entry j (i + k - 1) + F.entry (i + 1) j := by
    rw [F.entry_congr (show i + ((0 : ℕ) : ℤ) = i by omega)
        (show i + ((j - i).toNat : ℤ) = j by omega),
      F.entry_congr (show i + ((1 : ℕ) : ℤ) = i + 1 by omega)
        (show i + ((k - 1 : ℕ) : ℤ) = i + k - 1 by omega),
      F.entry_congr (show i + ((0 : ℕ) : ℤ) = i by omega)
        (show i + ((1 : ℕ) : ℤ) = i + 1 by omega),
      F.entry_congr (show i + ((j - i).toNat : ℤ) = j by omega)
        (show i + ((k - 1 : ℕ) : ℤ) = i + k - 1 by omega),
      F.entry_congr (show i + ((0 : ℕ) : ℤ) = i by omega)
        (show i + ((k - 1 : ℕ) : ℤ) = i + k - 1 by omega),
      F.entry_congr (show i + ((1 : ℕ) : ℤ) = i + 1 by omega)
        (show i + ((j - i).toNat : ℤ) = j by omega),
      F.superdiag_one, hk.entry_add_sub_one, one_mul, one_mul] at hp1
    exact hp1
  have eq2 : F.entry (i + 1) (i + k - 1) * F.entry j (i + k) =
      F.entry (i + 1) j + F.entry j (i + k - 1) := by
    rw [F.entry_congr (show i + 1 + ((0 : ℕ) : ℤ) = i + 1 by omega)
        (show i + 1 + ((k - 2 : ℕ) : ℤ) = i + k - 1 by omega),
      F.entry_congr (show i + 1 + ((j - i - 1).toNat : ℤ) = j by omega)
        (show i + 1 + ((k - 1 : ℕ) : ℤ) = i + k by omega),
      F.entry_congr (show i + 1 + ((0 : ℕ) : ℤ) = i + 1 by omega)
        (show i + 1 + ((j - i - 1).toNat : ℤ) = j by omega),
      F.entry_congr (show i + 1 + ((k - 2 : ℕ) : ℤ) = i + k - 1 by omega)
        (show i + 1 + ((k - 1 : ℕ) : ℤ) = (i + k - 1) + 1 by omega),
      F.entry_congr (show i + 1 + ((0 : ℕ) : ℤ) = i + 1 by omega)
        (show i + 1 + ((k - 1 : ℕ) : ℤ) = (i + 1) + k - 1 by omega),
      F.entry_congr (show i + 1 + ((j - i - 1).toNat : ℤ) = j by omega)
        (show i + 1 + ((k - 2 : ℕ) : ℤ) = i + k - 1 by omega),
      F.superdiag_one, hk.entry_add_sub_one, mul_one, one_mul] at hp2
    exact hp2
  refine mul_left_cancel₀ (hnz (i + 1) (i + k - 1) (by omega) (by omega)) ?_
  linear_combination eq1 - eq2

/-- Strip periodicity on `i ≤ j ≤ i + k` when `k ≥ 3` and no intermediate entries vanish. -/
theorem HasOrder.hasStripPeriod {F : ConwayCoxeterFrieze} {k : ℕ} (hk : F.HasOrder k)
    (hk3 : 3 ≤ k) (hnz : ∀ (i j : ℤ) (hij : i < j), j < i + k → F.entry i j ≠ 0) :
    F.HasStripPeriod k :=
  ⟨hk.1, fun i j hij hjk ↦ (hk.glide_symm hk3 hnz hij hjk).trans
    (hk.glide_symm hk3 hnz hjk (by omega))⟩

/-- Quiddity periodicity `a_{i + k} = a_i` for order `k ≥ 3` without internal zeros. -/
theorem HasOrder.quiddity_periodic {F : ConwayCoxeterFrieze} {k : ℕ} (hk : F.HasOrder k)
    (hk3 : 3 ≤ k) (hnz : ∀ (i j : ℤ) (hij : i < j), j < i + k → F.entry i j ≠ 0) (i : ℤ) :
    F.quiddity (i + k) = F.quiddity i := by
  have hper := (hk.hasStripPeriod hk3 hnz).2 i (i + 2) (by omega) (by omega)
  rw [quiddity_apply, quiddity_apply, hper]; exact F.entry_congr rfl (by omega)

/-- Any Conway–Coxeter frieze of order `k ≥ 3` without internal zeros that is `k`-antiperiodic in
width (`f_{i, j + k} = -f_{i, j}`) is globally `k`-periodic. -/
theorem HasOrder.hasPeriod_of_antiperiodic {F : ConwayCoxeterFrieze} {k : ℕ} (hk : F.HasOrder k)
    (hk3 : 3 ≤ k) (hnz : ∀ (i j : ℤ) (hij : i < j), j < i + k → F.entry i j ≠ 0)
    (hanti : ∀ (i j : ℤ) (hij : i ≤ j), F.entry i (j + k) = -F.entry i j) :
    F.HasPeriod k := by
  refine ⟨hk.1, fun i j hij ↦ ?_⟩
  suffices hall : ∀ d : ℕ, ∀ a : ℤ, F.entry a (a + d) = F.entry (a + k) (a + d + k) by
    have heq := hall (j - i).toNat i
    rw [F.entry_congr rfl (show j = i + ((j - i).toNat : ℤ) by omega),
      F.entry_congr rfl (show j + (k : ℤ) = i + ((j - i).toNat : ℤ) + k by omega)]
    exact heq
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
      intro a
      by_cases hdk : d ≤ k
      · exact (hk.hasStripPeriod hk3 hnz).2 a (a + d) (by omega) (by omega)
      · have h1 : F.entry a (a + d) = -F.entry a (a + (d - k : ℕ)) := by
          rw [F.entry_congr rfl (show a + (d : ℤ) = a + ((d - k : ℕ) : ℤ) + k by omega)]
          exact hanti a (a + (d - k : ℕ)) (by omega)
        have h2 : F.entry (a + k) (a + d + k) = -F.entry (a + k) (a + (d - k : ℕ) + k) := by
          rw [F.entry_congr rfl (show a + (d : ℤ) + k = (a + ((d - k : ℕ) : ℤ) + k) + k by omega)]
          exact hanti (a + k) (a + (d - k : ℕ) + k) (by omega)
        rw [h1, h2, ih (d - k) (by omega) a]

/-- For a positive integer frieze pattern of order `k ≥ 3`, `f_{i, i + k}` vanishes. -/
theorem IsPositiveOfOrder.entry_add_eq_zero {F : ConwayCoxeterFrieze} {k : ℕ}
    (h : F.IsPositiveOfOrder k) (hk3 : 3 ≤ k) (i : ℤ) : F.entry i (i + k) = 0 :=
  h.1.entry_add_eq_zero hk3 (fun a b hab hbk ↦ ne_of_gt (h.2 a b hab hbk)) i

/-- Glide symmetry on `i ≤ j ≤ i + k` for a positive integer frieze of order `k ≥ 3`. -/
theorem IsPositiveOfOrder.glide_symm {F : ConwayCoxeterFrieze} {k : ℕ}
    (h : F.IsPositiveOfOrder k) (hk3 : 3 ≤ k) {i j : ℤ} (hij : i ≤ j) (hjk : j ≤ i + k) :
    F.entry i j = F.entry j (i + k) :=
  h.1.glide_symm hk3 (fun a b hab hbk ↦ ne_of_gt (h.2 a b hab hbk)) hij hjk

/-- Strip periodicity on `i ≤ j ≤ i + k` for a positive frieze of order `k ≥ 3`. -/
theorem IsPositiveOfOrder.hasStripPeriod {F : ConwayCoxeterFrieze} {k : ℕ}
    (h : F.IsPositiveOfOrder k) (hk3 : 3 ≤ k) : F.HasStripPeriod k :=
  h.1.hasStripPeriod hk3 (fun a b hab hbk ↦ ne_of_gt (h.2 a b hab hbk))

/-- Quiddity periodicity `a_{i + k} = a_i` for a positive integer frieze of order `k ≥ 3`. -/
theorem IsPositiveOfOrder.quiddity_periodic {F : ConwayCoxeterFrieze} {k : ℕ}
    (h : F.IsPositiveOfOrder k) (hk3 : 3 ≤ k) (i : ℤ) : F.quiddity (i + k) = F.quiddity i :=
  h.1.quiddity_periodic hk3 (fun a b hab hbk ↦ ne_of_gt (h.2 a b hab hbk)) i

/-! ### Fundamental Matrix of a Finite Frieze Pattern -/

/-- The `k × k` symmetric integer matrix `M_F` whose upper-triangular part is `f_{i, j}`
(`1 ≤ i ≤ j ≤ k`). -/
@[expose] def fundamentalMatrix (F : ConwayCoxeterFrieze) (k : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  fun i j ↦
    if h : i ≤ j then F.entry ((i : ℕ) + 1) ((j : ℕ) + 1) (by have : (i : ℕ) ≤ (j : ℕ) := h; omega)
    else F.entry ((j : ℕ) + 1) ((i : ℕ) + 1) (by have : ¬ (i : ℕ) ≤ (j : ℕ) := h; omega)

/-- Definitional unfolding of `ConwayCoxeterFrieze.fundamentalMatrix`. -/
theorem fundamentalMatrix_def (F : ConwayCoxeterFrieze) (k : ℕ) :
    F.fundamentalMatrix k = fun i j : Fin k ↦
      if h : i ≤ j then
        F.entry ((i : ℕ) + 1) ((j : ℕ) + 1) (by have : (i : ℕ) ≤ (j : ℕ) := h; omega)
      else F.entry ((j : ℕ) + 1) ((i : ℕ) + 1) (by have : ¬ (i : ℕ) ≤ (j : ℕ) := h; omega) := rfl

/-- Upper-triangular evaluation of `fundamentalMatrix` (`i ≤ j`). -/
@[simp, grind =]
theorem fundamentalMatrix_apply_of_le (F : ConwayCoxeterFrieze) {k : ℕ} {i j : Fin k}
    (h : i ≤ j) :
    F.fundamentalMatrix k i j =
      F.entry ((i : ℕ) + 1) ((j : ℕ) + 1) (by have : (i : ℕ) ≤ (j : ℕ) := h; omega) :=
  dite_eq_left h

/-- Lower-triangular evaluation of `fundamentalMatrix` (`j ≤ i`). -/
@[simp, grind =]
theorem fundamentalMatrix_apply_of_ge (F : ConwayCoxeterFrieze) {k : ℕ} {i j : Fin k}
    (h : j ≤ i) :
    F.fundamentalMatrix k i j =
      F.entry ((j : ℕ) + 1) ((i : ℕ) + 1) (by have : (j : ℕ) ≤ (i : ℕ) := h; omega) := by
  by_cases hij : i ≤ j
  · obtain rfl : i = j := le_antisymm hij h; exact dite_eq_left hij
  · exact dite_eq_right hij

/-- The fundamental matrix `F.fundamentalMatrix k` is symmetric. -/
theorem isSymm_fundamentalMatrix (F : ConwayCoxeterFrieze) (k : ℕ) :
    (F.fundamentalMatrix k).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by
    rcases le_total i j with hij | hji
    · rw [F.fundamentalMatrix_apply_of_le hij, F.fundamentalMatrix_apply_of_ge hij]
    · rw [F.fundamentalMatrix_apply_of_ge hji, F.fundamentalMatrix_apply_of_le hji]

end ConwayCoxeterFrieze

/-! ### Broline–Crowe–Isaacs Determinant Corollary on `ConwayCoxeterFrieze` -/

/-- If all off-diagonal entries of the `k × k` fundamental region of `F` are non-zero, then
`F.fundamentalMatrix k` is a frieze matrix over `ℤ`. -/
theorem isFriezeMatrix_fundamentalMatrix {F : ConwayCoxeterFrieze} {k : ℕ}
    (h_nz : ∀ (i j : Fin k) (hij : i < j),
      F.entry ((i : ℕ) + 1) ((j : ℕ) + 1) (by have : (i : ℕ) < (j : ℕ) := hij; omega) ≠ 0) :
    IsFriezeMatrix (F.fundamentalMatrix k) where
  isSymm := F.isSymm_fundamentalMatrix k
  eq_zero_iff i j := by
    constructor
    · intro h0; by_contra hne
      rcases lt_or_gt_of_ne hne with hij | hji
      · rw [F.fundamentalMatrix_apply_of_le hij.le] at h0; exact h_nz i j hij h0
      · rw [F.fundamentalMatrix_apply_of_ge hji.le] at h0; exact h_nz j i hji h0
    · rintro rfl; rw [F.fundamentalMatrix_apply_of_le le_rfl]; exact F.diag_zero ((i : ℕ) + 1)
  diamond i i' j j' hi' hj' hij := by
    have hij_nat : (i : ℕ) < (j : ℕ) := hij
    have ⟨hii', hjj', hi'j, hij', hi'j'⟩ : i ≤ i' ∧ j ≤ j' ∧ i' ≤ j ∧ i ≤ j' ∧ i' ≤ j' :=
      ⟨Fin.le_def.mpr (by omega), Fin.le_def.mpr (by omega), Fin.le_def.mpr (by omega),
        Fin.le_def.mpr (by omega), Fin.le_def.mpr (by omega)⟩
    rw [F.fundamentalMatrix_apply_of_le hij.le, F.fundamentalMatrix_apply_of_le hi'j',
      F.fundamentalMatrix_apply_of_le hi'j, F.fundamentalMatrix_apply_of_le hij',
      F.fundamentalMatrix_apply_of_le hii', F.fundamentalMatrix_apply_of_le hjj']
    have ei' : ((i' : ℕ) : ℤ) + 1 = ((i : ℕ) : ℤ) + 1 + 1 := by omega
    have ej' : ((j' : ℕ) : ℤ) + 1 = ((j : ℕ) : ℤ) + 1 + 1 := by omega
    have h1 : F.entry ((i : ℕ) + 1) ((i' : ℕ) + 1) (by omega) = 1 := by simp [ei']
    have h2 : F.entry ((j : ℕ) + 1) ((j' : ℕ) + 1) (by omega) = 1 := by simp [ej']
    rw [h1, h2, mul_one, F.entry_congr ei' ej', F.entry_congr ei' rfl, F.entry_congr rfl ej']
    exact F.diamond ((i : ℕ) + 1) ((j : ℕ) + 1) (by omega)

/-- Under non-vanishing of strict upper-triangular fundamental entries, the mapped matrix
`(F.fundamentalMatrix k).map (algebraMap ℤ (FractionRing ℤ))` is a frieze matrix. -/
theorem isFriezeMatrix_fundamentalMatrix_map {F : ConwayCoxeterFrieze} {k : ℕ}
    (h_nz : ∀ (i j : Fin k) (hij : i < j),
      F.entry ((i : ℕ) + 1) ((j : ℕ) + 1) (by have : (i : ℕ) < (j : ℕ) := hij; omega) ≠ 0) :
    IsFriezeMatrix ((F.fundamentalMatrix k).map (algebraMap ℤ (FractionRing ℤ))) :=
  (isFriezeMatrix_fundamentalMatrix h_nz).map_of_injective
    (IsFractionRing.injective ℤ (FractionRing ℤ))

/-- Repaired determinant formula for the fundamental matrix of a finite Conway–Coxeter frieze of
order `k` whose off-diagonal fundamental entries are non-zero. -/
theorem det_fundamentalMatrix_of_ne_zero {F : ConwayCoxeterFrieze} {k : ℕ} (hk : F.HasOrder k)
    (h_nz : ∀ (i j : Fin k) (hij : i < j),
      F.entry ((i : ℕ) + 1) ((j : ℕ) + 1) (by have : (i : ℕ) < (j : ℕ) := hij; omega) ≠ 0) :
    (F.fundamentalMatrix k).det = -((-2 : ℤ) ^ (k - 2)) := by
  have hk2 : 2 ≤ k := hk.two_le
  let f := algebraMap ℤ (FractionRing ℤ)
  have hdet := (isFriezeMatrix_fundamentalMatrix_map h_nz).det_eq_of_two_le hk2
  have htop : (F.fundamentalMatrix k).map f ⟨0, by omega⟩ ⟨k - 1, by omega⟩ = 1 := by
    rw [Matrix.map_apply, F.fundamentalMatrix_apply_of_le (Fin.mk_le_mk.mpr (by omega)),
      F.entry_congr (show ((0 : ℕ) : ℤ) + 1 = 1 by omega)
        (show (((k - 1 : ℕ) : ℤ) + 1) = 1 + (k - 1 : ℕ) by omega) (by omega), hk.2 1, map_one]
  have hprod :
      (∏ i : Fin (k - 1), subdiagX ((F.fundamentalMatrix k).map f) i) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [subdiagX_apply, Matrix.map_apply,
      F.fundamentalMatrix_apply_of_le (Fin.mk_le_mk.mpr (by omega)),
      F.entry_congr (show ((⟨i.1, by omega⟩ : Fin k) : ℕ) + (1 : ℤ) = (i.1 : ℤ) + 1 by simp)
        (show (((⟨i.1 + 1, by omega⟩ : Fin k) : ℕ) : ℤ) + 1 = ((i.1 : ℤ) + 1) + 1 by simp)
        (by omega), F.superdiag_one, map_one]
  rw [htop, hprod, mul_one, mul_one] at hdet
  apply IsFractionRing.injective ℤ (FractionRing ℤ)
  change f (F.fundamentalMatrix k).det = f (-((-2 : ℤ) ^ (k - 2)))
  rw [RingHom.map_det]
  simpa [f] using hdet

/-- Broline–Crowe–Isaacs determinant formula for any finite positive integer frieze pattern of
order `k`: `(F.fundamentalMatrix k).det = -((-2) ^ (k - 2))`. -/
theorem det_fundamentalMatrix_of_isPositiveOfOrder {F : ConwayCoxeterFrieze} {k : ℕ}
    (h : F.IsPositiveOfOrder k) : (F.fundamentalMatrix k).det = -((-2 : ℤ) ^ (k - 2)) := by
  refine det_fundamentalMatrix_of_ne_zero h.1 fun i j hij ↦ ?_
  have hij_nat : (i : ℕ) < (j : ℕ) := hij
  exact ne_of_gt (h.2 ((i : ℕ) + 1) ((j : ℕ) + 1) (by omega) (by omega))

/-! ### Canonical `Combinatorics.ClassicalFrieze` Fundamental Matrix & Determinant -/

/-- The `(m + 3) × (m + 3)` symmetric fundamental matrix of a canonical classical frieze
`F : Combinatorics.ClassicalFrieze m`. -/
@[expose] def classicalFundamentalMatrix {m : ℕ} (F : Combinatorics.ClassicalFrieze m) :
    Matrix (Fin (m + 3)) (Fin (m + 3)) ℤ :=
  fun i j ↦
    if i ≤ j then F.entry ((i : ℕ) + 1) ((j : ℕ) + 1)
    else F.entry ((j : ℕ) + 1) ((i : ℕ) + 1)

/-- Definitional unfolding of `classicalFundamentalMatrix`. -/
theorem classicalFundamentalMatrix_def {m : ℕ} (F : Combinatorics.ClassicalFrieze m) :
    classicalFundamentalMatrix F = fun i j : Fin (m + 3) ↦
      if i ≤ j then F.entry ((i : ℕ) + 1) ((j : ℕ) + 1)
      else F.entry ((j : ℕ) + 1) ((i : ℕ) + 1) := rfl

/-- Upper-triangular evaluation of `classicalFundamentalMatrix` (`i ≤ j`). -/
@[simp, grind =]
theorem classicalFundamentalMatrix_apply_of_le {m : ℕ} (F : Combinatorics.ClassicalFrieze m)
    {i j : Fin (m + 3)} (h : i ≤ j) :
    classicalFundamentalMatrix F i j = F.entry ((i : ℕ) + 1) ((j : ℕ) + 1) :=
  ite_eq_left h

/-- Lower-triangular evaluation of `classicalFundamentalMatrix` (`j ≤ i`). -/
@[simp, grind =]
theorem classicalFundamentalMatrix_apply_of_ge {m : ℕ} (F : Combinatorics.ClassicalFrieze m)
    {i j : Fin (m + 3)} (h : j ≤ i) :
    classicalFundamentalMatrix F i j = F.entry ((j : ℕ) + 1) ((i : ℕ) + 1) := by
  by_cases hij : i ≤ j
  · obtain rfl : i = j := le_antisymm hij h; exact ite_eq_left hij
  · exact ite_eq_right hij

/-- The fundamental matrix `classicalFundamentalMatrix F` is symmetric. -/
theorem isSymm_classicalFundamentalMatrix {m : ℕ} (F : Combinatorics.ClassicalFrieze m) :
    (classicalFundamentalMatrix F).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by
    rcases le_total i j with hij | hji
    · rw [classicalFundamentalMatrix_apply_of_le F hij,
        classicalFundamentalMatrix_apply_of_ge F hij]
    · rw [classicalFundamentalMatrix_apply_of_ge F hji,
        classicalFundamentalMatrix_apply_of_le F hji]

/-- The fundamental matrix `classicalFundamentalMatrix F` of any canonical classical frieze pattern
is a frieze matrix over `ℤ`. -/
theorem isFriezeMatrix_classicalFundamentalMatrix {m : ℕ} (F : Combinatorics.ClassicalFrieze m) :
    IsFriezeMatrix (classicalFundamentalMatrix F) where
  isSymm := isSymm_classicalFundamentalMatrix F
  eq_zero_iff i j := by
    constructor
    · intro h0; by_contra hne
      rcases lt_or_gt_of_ne hne with hij | hji
      · rw [classicalFundamentalMatrix_apply_of_le F hij.le] at h0
        have : (i : ℕ) < (j : ℕ) := hij; exact F.entry_ne_zero (by omega) (by omega) h0
      · rw [classicalFundamentalMatrix_apply_of_ge F hji.le] at h0
        have : (j : ℕ) < (i : ℕ) := hji; exact F.entry_ne_zero (by omega) (by omega) h0
    · rintro rfl; rw [classicalFundamentalMatrix_apply_of_le F le_rfl, F.zero_top]
  diamond i i' j j' hi' hj' hij := by
    have hij_nat : (i : ℕ) < (j : ℕ) := hij
    have ⟨hii', hjj', hi'j, hij', hi'j'⟩ : i ≤ i' ∧ j ≤ j' ∧ i' ≤ j ∧ i ≤ j' ∧ i' ≤ j' :=
      ⟨Fin.le_def.mpr (by omega), Fin.le_def.mpr (by omega), Fin.le_def.mpr (by omega),
        Fin.le_def.mpr (by omega), Fin.le_def.mpr (by omega)⟩
    rw [classicalFundamentalMatrix_apply_of_le F hij.le,
      classicalFundamentalMatrix_apply_of_le F hi'j',
      classicalFundamentalMatrix_apply_of_le F hi'j,
      classicalFundamentalMatrix_apply_of_le F hij',
      classicalFundamentalMatrix_apply_of_le F hii',
      classicalFundamentalMatrix_apply_of_le F hjj',
      show ((i' : ℕ) : ℤ) + 1 = ((i : ℕ) : ℤ) + 1 + 1 by omega,
      show ((j' : ℕ) : ℤ) + 1 = ((j : ℕ) : ℤ) + 1 + 1 by omega, F.one_top, F.one_top, mul_one]
    exact F.diamond ((i : ℕ) + 1) ((j : ℕ) + 1) (by omega) (by omega)

/-- Broline–Crowe–Isaacs determinant formula for canonical `Combinatorics.ClassicalFrieze m`. -/
theorem det_classicalFundamentalMatrix {m : ℕ} (F : Combinatorics.ClassicalFrieze m) :
    (classicalFundamentalMatrix F).det = -((-2 : ℤ) ^ (m + 1)) := by
  let f := algebraMap ℤ (FractionRing ℤ)
  have hM : IsFriezeMatrix ((classicalFundamentalMatrix F).map f) :=
    (isFriezeMatrix_classicalFundamentalMatrix F).map_of_injective
      (IsFractionRing.injective ℤ (FractionRing ℤ))
  have hdet := hM.det_eq_of_two_le (show 2 ≤ m + 3 by omega)
  have htop : (classicalFundamentalMatrix F).map f ⟨0, by omega⟩ ⟨m + 3 - 1, by omega⟩ = 1 := by
    rw [Matrix.map_apply, classicalFundamentalMatrix_apply_of_le F (Fin.mk_le_mk.mpr (by omega)),
      show ((0 : ℕ) : ℤ) + 1 = 1 by norm_num,
      show ((m + 3 - 1 : ℕ) : ℤ) + 1 = 1 + (m : ℤ) + 2 by omega, F.one_bot 1, map_one]
  have hprod :
      (∏ i : Fin (m + 3 - 1), subdiagX ((classicalFundamentalMatrix F).map f) i) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [subdiagX_apply, Matrix.map_apply,
      classicalFundamentalMatrix_apply_of_le F (Fin.mk_le_mk.mpr (by omega)),
      show (((i.1 + 1 : ℕ) : ℤ) + 1) = ((i.1 : ℤ) + 1) + 1 by push_cast; ring, F.one_top, map_one]
  rw [htop, hprod, mul_one, mul_one] at hdet
  apply IsFractionRing.injective ℤ (FractionRing ℤ)
  change f (classicalFundamentalMatrix F).det = f (-((-2 : ℤ) ^ (m + 1)))
  rw [RingHom.map_det]
  simpa [f] using hdet

/-! ### Two-Way Bridge Between `ConwayCoxeterFrieze` and `Combinatorics.ClassicalFrieze` -/

/-- Convert a positive `ConwayCoxeterFrieze` to `Combinatorics.ClassicalFrieze m`. -/
def ConwayCoxeterFrieze.toClassicalFrieze {F : ConwayCoxeterFrieze} {m : ℕ}
    (h : F.IsPositiveOfOrder (m + 3)) : Combinatorics.ClassicalFrieze m :=
  Combinatorics.ClassicalFrieze.mkStrip m
    (fun i j ↦ if hij : i ≤ j then F.entry i j hij else 0)
    (fun i ↦ by rw [dite_eq_left le_rfl, F.diag_zero])
    (fun i ↦ by
      rw [dite_eq_left (by omega),
        F.entry_congr rfl (show i + (m : ℤ) + 3 = i + ((m + 3 : ℕ) : ℤ) by push_cast; ring)]
      exact h.entry_add_eq_zero (by omega) i)
    (fun i ↦ by rw [dite_eq_left (by omega), F.superdiag_one])
    (fun i ↦ by
      rw [dite_eq_left (by omega),
        F.entry_congr rfl (show i + (m : ℤ) + 2 = i + ((m + 3 - 1 : ℕ) : ℤ) by omega)]
      exact h.1.2 i)
    (fun i j h1 h2 ↦ by
      rw [dite_eq_left (by omega)]; exact h.2 i j (by omega) (by push_cast; omega))
    (fun i j h1 h2 ↦ by
      rw [dite_eq_left (by omega), dite_eq_left (by omega), dite_eq_left (by omega),
        dite_eq_left (by omega)]
      exact F.diamond i j (by omega))

/-- Strip entry agreement for `ConwayCoxeterFrieze.toClassicalFrieze` (`0 ≤ j - i ≤ m + 3`). -/
@[grind =]
theorem ConwayCoxeterFrieze.toClassicalFrieze_entry {F : ConwayCoxeterFrieze} {m : ℕ}
    (h : F.IsPositiveOfOrder (m + 3)) {i j : ℤ} (hlo : 0 ≤ j - i)
    (hhi : j - i ≤ (m : ℤ) + 3) :
    (ConwayCoxeterFrieze.toClassicalFrieze h).entry i j = F.entry i j (by omega) := by
  rw [ConwayCoxeterFrieze.toClassicalFrieze,
    Combinatorics.ClassicalFrieze.mkStrip_apply_of_mem hlo hhi, dite_eq_left (by omega)]

/-- Fundamental matrix agreement for `ConwayCoxeterFrieze.toClassicalFrieze`. -/
theorem ConwayCoxeterFrieze.classicalFundamentalMatrix_toClassicalFrieze
    {F : ConwayCoxeterFrieze} {m : ℕ} (h : F.IsPositiveOfOrder (m + 3)) :
    classicalFundamentalMatrix (ConwayCoxeterFrieze.toClassicalFrieze h) =
      F.fundamentalMatrix (m + 3) := by
  ext i j
  rcases le_total i j with hij | hji
  · have : (i : ℕ) ≤ (j : ℕ) := hij; have : (j : ℕ) < m + 3 := j.isLt
    rw [classicalFundamentalMatrix_apply_of_le _ hij, F.fundamentalMatrix_apply_of_le hij]
    exact ConwayCoxeterFrieze.toClassicalFrieze_entry h (by omega) (by omega)
  · have : (j : ℕ) ≤ (i : ℕ) := hji; have : (i : ℕ) < m + 3 := i.isLt
    rw [classicalFundamentalMatrix_apply_of_ge _ hji, F.fundamentalMatrix_apply_of_ge hji]
    exact ConwayCoxeterFrieze.toClassicalFrieze_entry h (by omega) (by omega)

/-- Extend `F : Combinatorics.ClassicalFrieze m` to `ConwayCoxeterFrieze` via `F.vecLift`. -/
def classicalFriezeToConwayCoxeter {m : ℕ} (F : Combinatorics.ClassicalFrieze m) :
    ConwayCoxeterFrieze where
  toFun p := F.vecLift p.1.1 0 * F.vecLift p.1.2 1 - F.vecLift p.1.1 1 * F.vecLift p.1.2 0
  diag_zero_aux i := by ring
  superdiag_one_aux i := by
    have hd := F.det_vecLift_add_one i; rw [Matrix.det_fin_two] at hd; exact hd
  diamond_aux i j _ := by
    have hi := F.det_vecLift_add_one i
    have hj := F.det_vecLift_add_one j
    rw [Matrix.det_fin_two] at hi hj
    change F.vecLift i 0 * F.vecLift (i + 1) 1 - F.vecLift i 1 * F.vecLift (i + 1) 0 = 1 at hi
    change F.vecLift j 0 * F.vecLift (j + 1) 1 - F.vecLift j 1 * F.vecLift (j + 1) 0 = 1 at hj
    change (F.vecLift i 0 * F.vecLift j 1 - F.vecLift i 1 * F.vecLift j 0) *
        (F.vecLift (i + 1) 0 * F.vecLift (j + 1) 1 -
          F.vecLift (i + 1) 1 * F.vecLift (j + 1) 0) -
      (F.vecLift (i + 1) 0 * F.vecLift j 1 - F.vecLift (i + 1) 1 * F.vecLift j 0) *
        (F.vecLift i 0 * F.vecLift (j + 1) 1 - F.vecLift i 1 * F.vecLift (j + 1) 0) = 1
    trans (F.vecLift i 0 * F.vecLift (i + 1) 1 - F.vecLift i 1 * F.vecLift (i + 1) 0) *
        (F.vecLift j 0 * F.vecLift (j + 1) 1 - F.vecLift j 1 * F.vecLift (j + 1) 0)
    · ring
    · rw [hi, hj, mul_one]

/-- Strip entry agreement for `classicalFriezeToConwayCoxeter F` (`0 ≤ j - i ≤ m + 3`). -/
@[grind =]
theorem classicalFriezeToConwayCoxeter_entry_of_mem {m : ℕ}
    (F : Combinatorics.ClassicalFrieze m) {i j : ℤ} (hlo : 0 ≤ j - i)
    (hhi : j - i ≤ (m : ℤ) + 3) :
    (classicalFriezeToConwayCoxeter F).entry i j (by omega) = F.entry i j := by
  rw [ConwayCoxeterFrieze.entry_def]
  change F.vecLift i 0 * F.vecLift j 1 - F.vecLift i 1 * F.vecLift j 0 = F.entry i j
  rw [← F.det_vecLift_eq_entry hlo hhi, Matrix.det_fin_two]; rfl

/-- `classicalFriezeToConwayCoxeter F` is a finite positive integer frieze of order `m + 3`. -/
theorem isPositiveOfOrder_classicalFriezeToConwayCoxeter {m : ℕ}
    (F : Combinatorics.ClassicalFrieze m) :
    (classicalFriezeToConwayCoxeter F).IsPositiveOfOrder (m + 3) := by
  refine ⟨⟨by omega, fun i ↦ ?_⟩, fun i j hij hjk ↦ ?_⟩
  · rw [classicalFriezeToConwayCoxeter_entry_of_mem F
        (i := i) (j := i + ((m + 3 - 1 : ℕ) : ℤ)) (by omega) (by omega),
      show i + ((m + 3 - 1 : ℕ) : ℤ) = i + (m : ℤ) + 2 by omega]
    exact F.one_bot i
  · rw [classicalFriezeToConwayCoxeter_entry_of_mem F
      (i := i) (j := j) (by omega) (by push_cast at hjk; omega)]
    exact F.pos i j (by omega) (by push_cast at hjk; omega)

/-- `classicalFriezeToConwayCoxeter F` is globally `(m + 3)`-periodic. -/
theorem hasPeriod_classicalFriezeToConwayCoxeter {m : ℕ}
    (F : Combinatorics.ClassicalFrieze m) :
    (classicalFriezeToConwayCoxeter F).HasPeriod (m + 3) := by
  refine ⟨by omega, fun i j hij ↦ ?_⟩
  simp only [ConwayCoxeterFrieze.entry_def]
  change F.vecLift i 0 * F.vecLift j 1 - F.vecLift i 1 * F.vecLift j 0 =
    F.vecLift (i + ((m + 3 : ℕ) : ℤ)) 0 * F.vecLift (j + ((m + 3 : ℕ) : ℤ)) 1 -
      F.vecLift (i + ((m + 3 : ℕ) : ℤ)) 1 * F.vecLift (j + ((m + 3 : ℕ) : ℤ)) 0
  rw [show ((m + 3 : ℕ) : ℤ) = (m : ℤ) + 3 by push_cast; rfl,
    F.vecLift_add_period i, F.vecLift_add_period j]
  simp only [Pi.neg_apply]; ring

/-- Fundamental matrix agreement between `classicalFriezeToConwayCoxeter F` and `F`. -/
theorem fundamentalMatrix_classicalFriezeToConwayCoxeter {m : ℕ}
    (F : Combinatorics.ClassicalFrieze m) :
    (classicalFriezeToConwayCoxeter F).fundamentalMatrix (m + 3) =
      classicalFundamentalMatrix F := by
  ext i j
  rcases le_total i j with hij | hji
  · have : (i : ℕ) ≤ (j : ℕ) := hij; have : (j : ℕ) < m + 3 := j.isLt
    rw [ConwayCoxeterFrieze.fundamentalMatrix_apply_of_le _ hij,
      classicalFundamentalMatrix_apply_of_le F hij]
    exact classicalFriezeToConwayCoxeter_entry_of_mem F (by omega) (by omega)
  · have : (j : ℕ) ≤ (i : ℕ) := hji; have : (i : ℕ) < m + 3 := i.isLt
    rw [ConwayCoxeterFrieze.fundamentalMatrix_apply_of_ge _ hji,
      classicalFundamentalMatrix_apply_of_ge F hji]
    exact classicalFriezeToConwayCoxeter_entry_of_mem F (by omega) (by omega)

/-- Round-trip identity: `toClassicalFrieze (classicalFriezeToConwayCoxeter F) = F`. -/
theorem toClassicalFrieze_classicalFriezeToConwayCoxeter {m : ℕ}
    (F : Combinatorics.ClassicalFrieze m) :
    ConwayCoxeterFrieze.toClassicalFrieze
      (isPositiveOfOrder_classicalFriezeToConwayCoxeter F) = F := by
  refine Combinatorics.ClassicalFrieze.ext_strip fun i j hlo hhi ↦ ?_
  rw [ConwayCoxeterFrieze.toClassicalFrieze_entry _ hlo hhi,
    classicalFriezeToConwayCoxeter_entry_of_mem F hlo hhi]

end Papers.arxiv_2207_04120
