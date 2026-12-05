module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Mark Shattuck, "Statistics
   on bargraphs of inversion sequences of permutations", arXiv:2203.07532,
   https://arxiv.org/abs/2203.07532. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07532.BargraphAreaPerimeter

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Sign Balance for Bargraph Area and Semi-Perimeter

This module formalizes Proposition 2.5 (`\label{p=-1}`, `\label{q=-1}`) from Section 2 of
Mansour and Shattuck (`arXiv:2203.07532`) via the paper's two direct sign-changing involutions on
`Combinatorics.InversionSequence n` for $n \ge 3$:

1. **Area sign-changing involution (`flipSecondEntry`)**: replacing the second 1-based coordinate
   $\rho_2 \in \{1, 2\}$ with $3 - \rho_2$ preserves the terminal entry $\rho_n$ (since $n \ge 3$)
   and changes `bargraphArea` by $\pm 1$, proving `areaSperPoly_neg_one_one`:
   $$a_n(y; -1, 1) = 0.$$
2. **Semi-perimeter sign-changing involution (`flipPreNonStaircase`)**: for an inversion sequence
   failing the near-staircase condition $\rho_i \in \{i - 1, i\}$ for all $i$, let $k \ge 3$ be
   the smallest index with $\rho_k \notin \{k - 1, k\}$. Replacing $\rho_{k-1} \in \{k - 2, k - 1\}$
   with $2k - 3 - \rho_{k-1}$ defines a terminal-entry-preserving involution changing
   `bargraphSemiPerimeter` by $\pm 1$. Its fixed points are the near-staircase sequences
   (`IsNearStaircase`), splitting into $2^{n-2}$ sequences in $I_{n,n-1}$ of semi-perimeter
   $2n - 1$ and $2^{n-2}$ sequences in $I_{n,n}$ of semi-perimeter $2n$, proving
   `areaSperPoly_one_neg_one`:
   $$a_n(y; 1, -1) = 2^{n-2} y^{n-1} (y - 1).$$

## Main declarations

- `Papers.«arxiv-2203.07532».flipSecondEntry`,
  `Papers.«arxiv-2203.07532».flipSecondEntry_involutive`,
  `Papers.«arxiv-2203.07532».bargraphArea_flipSecondEntry`,
  `Papers.«arxiv-2203.07532».areaSperPoly_neg_one_one`:
  area sign-changing involution $\rho_2 \leftrightarrow 3 - \rho_2$ and $a_n(y; -1, 1) = 0$.
- `Papers.«arxiv-2203.07532».IsNearStaircase`,
  `Papers.«arxiv-2203.07532».firstNonStaircaseIdx`,
  `Papers.«arxiv-2203.07532».flipPreNonStaircase`,
  `Papers.«arxiv-2203.07532».flipPreNonStaircase_involutive`,
  `Papers.«arxiv-2203.07532».bargraphSemiPerimeter_flipPreNonStaircase`,
  `Papers.«arxiv-2203.07532».card_isNearStaircase_lastEntry_sub_one`,
  `Papers.«arxiv-2203.07532».card_isNearStaircase_lastEntry_self`,
  `Papers.«arxiv-2203.07532».areaSperPoly_one_neg_one`:
  semi-perimeter sign-changing involution, near-staircase fixed-point enumeration, and
  $a_n(y; 1, -1) = 2^{n-2} y^{n-1} (y - 1)$.

## Source correspondence

Source file: `main.tex` (`arXiv:2203.07532`):
- Section 2, Proposition 2.5 (`\label{p=-1}`, `\label{q=-1}`): `areaSperPoly_neg_one_one` and
  `areaSperPoly_one_neg_one`, proved via `flipSecondEntry` and `flipPreNonStaircase`.
-/

@[expose] public section

namespace Papers.arxiv_2203_07532

open Combinatorics Finset

/-! ### Area sign-changing involution (`\label{p=-1}`) -/

section AreaSignBalance

/-- Sign-changing involution on `InversionSequence n` (`3 ≤ n`) replacing the second 1-based entry
$\rho_2 \in \{1, 2\}$ with $3 - \rho_2$ (at 0-based index `1`). -/
def flipSecondEntry {n : ℕ} (hn : 3 ≤ n) (ρ : InversionSequence n) : InversionSequence n :=
  let idx : Fin n := ⟨1, by omega⟩
  have hlt : 1 - (ρ idx : ℕ) < (idx : ℕ) + 1 := by
    dsimp only [idx]
    omega
  InversionSequence.update ρ idx ⟨1 - (ρ idx : ℕ), hlt⟩

/-- Definitional unfolding of `flipSecondEntry`. -/
theorem flipSecondEntry_def {n : ℕ} (hn : 3 ≤ n) (ρ : InversionSequence n) :
    flipSecondEntry hn ρ =
      let idx : Fin n := ⟨1, by omega⟩
      have hlt : 1 - (ρ idx : ℕ) < (idx : ℕ) + 1 := by
        dsimp only [idx]
        omega
      InversionSequence.update ρ idx ⟨1 - (ρ idx : ℕ), hlt⟩ := rfl

/-- On the second 1-based coordinate (0-based index `1`), `flipSecondEntry` maps $\rho_2$ to
$3 - \rho_2$. -/
theorem entry_flipSecondEntry_one {n : ℕ} (hn : 3 ≤ n) (ρ : InversionSequence n) :
    entry (flipSecondEntry hn ρ) ⟨1, by omega⟩ = 3 - entry ρ ⟨1, by omega⟩ := by
  have hle := InversionSequence.val_le_coe ρ ⟨1, by omega⟩
  rw [flipSecondEntry_def]
  dsimp only at hle ⊢
  rw [entry_def, InversionSequence.update_self, entry_def]
  dsimp only
  omega

/-- Outside the second 1-based coordinate, `flipSecondEntry` leaves all entries unchanged. -/
theorem entry_flipSecondEntry_of_ne {n : ℕ} (hn : 3 ≤ n) (ρ : InversionSequence n)
    {i : Fin n} (hi : i ≠ ⟨1, by omega⟩) :
    entry (flipSecondEntry hn ρ) i = entry ρ i := by
  rw [flipSecondEntry_def]
  dsimp only
  rw [entry_def, InversionSequence.update_of_ne _ _ _ hi, entry_def]

/-- `flipSecondEntry` is an involution on `InversionSequence n` for `3 ≤ n`. -/
@[simp, grind =]
theorem flipSecondEntry_involutive {n : ℕ} (hn : 3 ≤ n) (ρ : InversionSequence n) :
    flipSecondEntry hn (flipSecondEntry hn ρ) = ρ := by
  refine ext_entry fun i ↦ ?_
  by_cases hi : i = ⟨1, by omega⟩
  · subst hi
    have h1 := one_le_entry ρ ⟨1, by omega⟩
    have h2 := entry_le_succ ρ ⟨1, by omega⟩
    dsimp only at h2
    rw [entry_flipSecondEntry_one, entry_flipSecondEntry_one]
    omega
  · rw [entry_flipSecondEntry_of_ne hn _ hi, entry_flipSecondEntry_of_ne hn _ hi]

/-- For `3 ≤ n`, `flipSecondEntry` preserves the terminal 1-based entry `lastEntry`. -/
@[simp, grind =]
theorem lastEntry_flipSecondEntry {n : ℕ} (hn : 3 ≤ n) (ρ : InversionSequence n) :
    lastEntry (by omega : 0 < n) (flipSecondEntry hn ρ) =
      lastEntry (by omega : 0 < n) ρ := by
  rw [lastEntry_def, lastEntry_def]
  refine entry_flipSecondEntry_of_ne hn ρ ?_
  intro h
  have hv := congrArg Fin.val h
  dsimp only at hv
  omega

private lemma bargraphArea_eq_rank_add {n : ℕ} (ρ : InversionSequence n) :
    bargraphArea ρ = InversionSequence.rank ρ + n := by
  rw [bargraphArea_def, InversionSequence.rank_def]
  simp only [entry_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]

/-- `flipSecondEntry` changes `bargraphArea` by `1` (increasing by `1` when $\rho_2 = 1$ and
decreasing by `1` when $\rho_2 = 2$). -/
theorem bargraphArea_flipSecondEntry {n : ℕ} (hn : 3 ≤ n) (ρ : InversionSequence n) :
    bargraphArea (flipSecondEntry hn ρ) + entry ρ ⟨1, by omega⟩ =
      bargraphArea ρ + (3 - entry ρ ⟨1, by omega⟩) := by
  let idx : Fin n := ⟨1, by omega⟩
  have hlt : 1 - (ρ idx : ℕ) < (idx : ℕ) + 1 := by
    dsimp only [idx]
    omega
  have hrank := InversionSequence.rank_update ρ idx ⟨1 - (ρ idx : ℕ), hlt⟩
  have hle := InversionSequence.val_le_coe ρ idx
  rw [bargraphArea_eq_rank_add, bargraphArea_eq_rank_add, flipSecondEntry_def]
  dsimp only [idx] at hrank hle ⊢
  rw [entry_def]
  omega

private lemma neg_one_pow_bargraphArea_flipSecondEntry (R : Type*) [CommRing R] {n : ℕ}
    (hn : 3 ≤ n) (ρ : InversionSequence n) :
    (-1 : R) ^ bargraphArea (flipSecondEntry hn ρ) + (-1 : R) ^ bargraphArea ρ = 0 := by
  have harea := bargraphArea_flipSecondEntry hn ρ
  have h1 := one_le_entry ρ ⟨1, by omega⟩
  have h2 := entry_le_succ ρ ⟨1, by omega⟩
  dsimp only at h2
  rcases Nat.le_or_eq_of_le_succ h2 with hle1 | heq2
  · have heq1 : entry ρ ⟨1, by omega⟩ = 1 := by omega
    have hsucc : bargraphArea (flipSecondEntry hn ρ) = bargraphArea ρ + 1 := by omega
    rw [hsucc, pow_succ]
    ring
  · have hsucc : bargraphArea ρ = bargraphArea (flipSecondEntry hn ρ) + 1 := by omega
    rw [hsucc, pow_succ]
    ring

/-- **Proposition 2.5 (`\label{p=-1}`)**: for every $n \ge 3$ and commutative ring $R$,
$$a_n(y; -1, 1) = 0.$$ -/
theorem areaSperPoly_neg_one_one (R : Type*) [CommRing R] {n : ℕ} (hn : 3 ≤ n) (y : R) :
    areaSperPoly R n y (-1) 1 = 0 := by
  have hn0 : 0 < n := by omega
  rw [areaSperPoly_eq_sum R hn0 y (-1) 1]
  let S₀ : Finset (InversionSequence n) :=
    Finset.univ.filter fun ρ ↦ entry ρ ⟨1, by omega⟩ = 1
  let S₁ : Finset (InversionSequence n) :=
    Finset.univ.filter fun ρ ↦ entry ρ ⟨1, by omega⟩ = 2
  have hunion : S₀ ∪ S₁ = Finset.univ := by
    ext ρ
    simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have h1 := one_le_entry ρ ⟨1, by omega⟩
    have h2 := entry_le_succ ρ ⟨1, by omega⟩
    dsimp only at h2
    omega
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro ρ hρ₀ hρ₁
    simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hρ₀ hρ₁
    omega
  rw [← hunion, Finset.sum_union hdisj]
  have hbij :
      ∑ ρ ∈ S₁, (-1 : R) ^ bargraphArea ρ * (1 : R) ^ bargraphSemiPerimeter ρ *
          y ^ lastEntry hn0 ρ =
        ∑ ρ ∈ S₀, (-1 : R) ^ bargraphArea (flipSecondEntry hn ρ) *
          (1 : R) ^ bargraphSemiPerimeter (flipSecondEntry hn ρ) *
          y ^ lastEntry hn0 (flipSecondEntry hn ρ) := by
    refine Finset.sum_bij (fun ρ _ ↦ flipSecondEntry hn ρ) ?_ ?_ ?_ ?_
    · intro ρ hρ
      simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
      rw [entry_flipSecondEntry_one, hρ]
    · intro ρ₁ _ ρ₂ _ heq
      simpa using congrArg (flipSecondEntry hn) heq
    · intro ρ hρ
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
      refine ⟨flipSecondEntry hn ρ, ?_, flipSecondEntry_involutive hn ρ⟩
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [entry_flipSecondEntry_one, hρ]
    · intro ρ _
      rw [flipSecondEntry_involutive]
  rw [hbij, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun ρ _ ↦ ?_
  simp only [one_pow, mul_one, lastEntry_flipSecondEntry]
  calc
    (-1 : R) ^ bargraphArea ρ * y ^ lastEntry hn0 ρ +
        (-1 : R) ^ bargraphArea (flipSecondEntry hn ρ) * y ^ lastEntry hn0 ρ
      = ((-1 : R) ^ bargraphArea (flipSecondEntry hn ρ) + (-1 : R) ^ bargraphArea ρ) *
          y ^ lastEntry hn0 ρ := by ring
    _ = 0 := by rw [neg_one_pow_bargraphArea_flipSecondEntry, zero_mul]

end AreaSignBalance

/-! ### Semi-perimeter sign-changing involution and fixed points (`\label{q=-1}`) -/

section SemiPerimeterSignBalance

/-- An inversion sequence `ρ : InversionSequence n` is **near-staircase** if every 1-based entry
satisfies $\rho_i \in \{i - 1, i\}$ (in 0-based indexing,
`entry ρ i = (i : ℕ) ∨ entry ρ i = (i : ℕ) + 1`). These are the fixed points of the
semi-perimeter sign-changing involution. -/
def IsNearStaircase {n : ℕ} (ρ : InversionSequence n) : Prop :=
  ∀ i : Fin n, entry ρ i = (i : ℕ) ∨ entry ρ i = (i : ℕ) + 1

/-- Definitional unfolding of `IsNearStaircase`. -/
theorem isNearStaircase_def {n : ℕ} (ρ : InversionSequence n) :
    IsNearStaircase ρ = (∀ i : Fin n, entry ρ i = (i : ℕ) ∨ entry ρ i = (i : ℕ) + 1) := rfl

/-- Characterization of `IsNearStaircase`. -/
theorem isNearStaircase_iff {n : ℕ} {ρ : InversionSequence n} :
    IsNearStaircase ρ ↔ ∀ i : Fin n, entry ρ i = (i : ℕ) ∨ entry ρ i = (i : ℕ) + 1 := Iff.rfl

instance instDecidablePredIsNearStaircase {n : ℕ} :
    DecidablePred (IsNearStaircase (n := n)) :=
  fun _ ↦ Fintype.decidableForallFintype

/-- Every near-staircase inversion sequence is weakly increasing. -/
theorem isNearStaircase_monotone {m : ℕ} {ρ : InversionSequence (m + 1)}
    (h : IsNearStaircase ρ) (i : Fin m) :
    entry ρ i.castSucc ≤ entry ρ i.succ := by
  have h1 := entry_le_succ ρ i.castSucc
  have h2 := h i.succ
  simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
  omega

private lemma telescoping_monotone_sum {m : ℕ} (f : Fin (m + 1) → ℕ)
    (hf : ∀ i : Fin m, f i.castSucc ≤ f i.succ) :
    f 0 + ∑ i : Fin m, (f i.succ - f i.castSucc) = f (Fin.last m) := by
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rfl
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have h0 : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
    rw [h0]
    have hrec := ih (fun j : Fin (k + 1) ↦ f j.castSucc) fun j ↦ by
      simpa using hf j.castSucc
    have hlast : f (Fin.last k).castSucc ≤ f (Fin.last k).succ := hf (Fin.last k)
    simp only [← Fin.castSucc_succ]
    rw [← Fin.succ_last]
    omega

/-- Any near-staircase inversion sequence of length `n > 0` has semi-perimeter
`n + lastEntry hn ρ`. -/
theorem bargraphSemiPerimeter_of_isNearStaircase {n : ℕ} (hn : 0 < n)
    {ρ : InversionSequence n} (h : IsNearStaircase ρ) :
    bargraphSemiPerimeter ρ = n + lastEntry hn ρ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [bargraphSemiPerimeter_succ_def, add_assoc,
    telescoping_monotone_sum (entry ρ) (isNearStaircase_monotone h),
    lastEntry_succ, lastVal_def, entry_def]

/-- For `n ≥ 1`, any near-staircase sequence ending in `n - 1` has semi-perimeter `2 * n - 1`. -/
theorem bargraphSemiPerimeter_of_isNearStaircase_lastEntry_sub_one {n : ℕ} (hn : 1 ≤ n)
    {ρ : InversionSequence n} (h : IsNearStaircase ρ)
    (hlast : lastEntry (by omega : 0 < n) ρ = n - 1) :
    bargraphSemiPerimeter ρ = 2 * n - 1 := by
  rw [bargraphSemiPerimeter_of_isNearStaircase (by omega : 0 < n) h, hlast]
  omega

/-- For `n ≥ 1`, any near-staircase sequence ending in `n` has semi-perimeter `2 * n`. -/
theorem bargraphSemiPerimeter_of_isNearStaircase_lastEntry_self {n : ℕ} (hn : 1 ≤ n)
    {ρ : InversionSequence n} (h : IsNearStaircase ρ)
    (hlast : lastEntry (by omega : 0 < n) ρ = n) :
    bargraphSemiPerimeter ρ = 2 * n := by
  rw [bargraphSemiPerimeter_of_isNearStaircase (by omega : 0 < n) h, hlast]
  omega

/-- Set of 0-based coordinates `i : Fin n` where `entry ρ i ∉ {(i : ℕ), (i : ℕ) + 1}`. -/
def nonStaircaseIndices {n : ℕ} (ρ : InversionSequence n) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ ¬ (entry ρ i = (i : ℕ) ∨ entry ρ i = (i : ℕ) + 1)

/-- Definitional unfolding of `nonStaircaseIndices`. -/
theorem nonStaircaseIndices_def {n : ℕ} (ρ : InversionSequence n) :
    nonStaircaseIndices ρ =
      Finset.univ.filter fun i : Fin n ↦ ¬ (entry ρ i = (i : ℕ) ∨ entry ρ i = (i : ℕ) + 1) := rfl

/-- When `¬ IsNearStaircase ρ`, `nonStaircaseIndices ρ` is nonempty. -/
theorem nonStaircaseIndices_nonempty {n : ℕ} {ρ : InversionSequence n}
    (h : ¬ IsNearStaircase ρ) :
    (nonStaircaseIndices ρ).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  apply h
  intro i
  by_contra hi
  have hmem : i ∈ nonStaircaseIndices ρ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  rw [hemp] at hmem
  exact Finset.notMem_empty i hmem

/-- Smallest 0-based index `i : Fin n` where `entry ρ i ∉ {(i : ℕ), (i : ℕ) + 1}` (corresponding
to the smallest 1-based index $k \ge 3$ with $\rho_k \notin \{k - 1, k\}$) for a non-near-staircase
inversion sequence `ρ`. -/
def firstNonStaircaseIdx {n : ℕ} (ρ : InversionSequence n) (h : ¬ IsNearStaircase ρ) : Fin n :=
  (nonStaircaseIndices ρ).min' (nonStaircaseIndices_nonempty h)

/-- Definitional unfolding of `firstNonStaircaseIdx`. -/
theorem firstNonStaircaseIdx_def {n : ℕ} (ρ : InversionSequence n) (h : ¬ IsNearStaircase ρ) :
    firstNonStaircaseIdx ρ h =
      (nonStaircaseIndices ρ).min' (nonStaircaseIndices_nonempty h) := rfl

/-- At `firstNonStaircaseIdx ρ h`, the entry violates the near-staircase condition. -/
theorem not_nearStaircase_at_firstNonStaircaseIdx {n : ℕ} (ρ : InversionSequence n)
    (h : ¬ IsNearStaircase ρ) :
    ¬ (entry ρ (firstNonStaircaseIdx ρ h) = (firstNonStaircaseIdx ρ h : ℕ) ∨
        entry ρ (firstNonStaircaseIdx ρ h) = (firstNonStaircaseIdx ρ h : ℕ) + 1) := by
  rw [firstNonStaircaseIdx_def]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ (nonStaircaseIndices_nonempty h))).2

/-- Every coordinate strictly before `firstNonStaircaseIdx ρ h` satisfies the near-staircase
condition. -/
theorem nearStaircase_of_lt_firstNonStaircaseIdx {n : ℕ} (ρ : InversionSequence n)
    (h : ¬ IsNearStaircase ρ) {j : Fin n} (hj : j < firstNonStaircaseIdx ρ h) :
    entry ρ j = (j : ℕ) ∨ entry ρ j = (j : ℕ) + 1 := by
  by_contra hnot
  have hmem : j ∈ nonStaircaseIndices ρ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnot⟩
  rw [firstNonStaircaseIdx_def] at hj
  exact Nat.not_lt_of_ge (Finset.min'_le _ j hmem) hj

/-- The 0-based index `firstNonStaircaseIdx ρ h` is at least `2` (1-based index $k \ge 3$). -/
theorem two_le_firstNonStaircaseIdx {n : ℕ} (ρ : InversionSequence n)
    (h : ¬ IsNearStaircase ρ) :
    2 ≤ (firstNonStaircaseIdx ρ h : ℕ) := by
  let k₀ := firstNonStaircaseIdx ρ h
  have hknot := not_nearStaircase_at_firstNonStaircaseIdx ρ h
  have hle := entry_le_succ ρ k₀
  have h1 := one_le_entry ρ k₀
  change ¬ (entry ρ k₀ = (k₀ : ℕ) ∨ entry ρ k₀ = (k₀ : ℕ) + 1) at hknot
  omega

/-- Sign-changing involution on non-near-staircase inversion sequences replacing
$\rho_{k-1} \in \{k - 2, k - 1\}$ with $2k - 3 - \rho_{k-1}$ at the smallest 1-based index
$k \ge 3$ where $\rho_k \notin \{k - 1, k\}$. -/
def flipPreNonStaircase {n : ℕ} (ρ : InversionSequence n) (h : ¬ IsNearStaircase ρ) :
    InversionSequence n :=
  let k₀ := firstNonStaircaseIdx ρ h
  have hk := two_le_firstNonStaircaseIdx ρ h
  let k₁ : Fin n := ⟨(k₀ : ℕ) - 1, by omega⟩
  have hlt1 : k₁ < firstNonStaircaseIdx ρ h := by
    rw [Fin.lt_def]
    dsimp only [k₁, k₀]
    omega
  have hnear1 : entry ρ k₁ = (k₁ : ℕ) ∨ entry ρ k₁ = (k₁ : ℕ) + 1 :=
    nearStaircase_of_lt_firstNonStaircaseIdx ρ h (j := k₁) hlt1
  have hlt : 2 * (k₁ : ℕ) - 1 - (ρ k₁ : ℕ) < (k₁ : ℕ) + 1 := by
    rw [entry_def] at hnear1
    omega
  InversionSequence.update ρ k₁ ⟨2 * (k₁ : ℕ) - 1 - (ρ k₁ : ℕ), hlt⟩

/-- Definitional unfolding of `flipPreNonStaircase`. -/
theorem flipPreNonStaircase_def {n : ℕ} (ρ : InversionSequence n) (h : ¬ IsNearStaircase ρ) :
    flipPreNonStaircase ρ h =
      let k₀ := firstNonStaircaseIdx ρ h
      have hk := two_le_firstNonStaircaseIdx ρ h
      let k₁ : Fin n := ⟨(k₀ : ℕ) - 1, by omega⟩
      have hlt1 : k₁ < firstNonStaircaseIdx ρ h := by
        rw [Fin.lt_def]
        dsimp only [k₁, k₀]
        omega
      have hnear1 : entry ρ k₁ = (k₁ : ℕ) ∨ entry ρ k₁ = (k₁ : ℕ) + 1 :=
        nearStaircase_of_lt_firstNonStaircaseIdx ρ h (j := k₁) hlt1
      have hlt : 2 * (k₁ : ℕ) - 1 - (ρ k₁ : ℕ) < (k₁ : ℕ) + 1 := by
        rw [entry_def] at hnear1
        omega
      InversionSequence.update ρ k₁ ⟨2 * (k₁ : ℕ) - 1 - (ρ k₁ : ℕ), hlt⟩ := rfl

private lemma entry_flipPreNonStaircase_pred {n : ℕ} (ρ : InversionSequence n)
    (h : ¬ IsNearStaircase ρ) {k₁ : Fin n}
    (hk1 : (k₁ : ℕ) = (firstNonStaircaseIdx ρ h : ℕ) - 1) :
    entry (flipPreNonStaircase ρ h) k₁ = 2 * (k₁ : ℕ) + 1 - entry ρ k₁ := by
  have hk := two_le_firstNonStaircaseIdx ρ h
  have hk1_eq : k₁ = ⟨(firstNonStaircaseIdx ρ h : ℕ) - 1, by omega⟩ := Fin.ext hk1
  rw [hk1_eq]
  have hlt :
      (⟨(firstNonStaircaseIdx ρ h : ℕ) - 1, by omega⟩ : Fin n) < firstNonStaircaseIdx ρ h := by
    rw [Fin.lt_def]
    dsimp only
    omega
  have hnear := nearStaircase_of_lt_firstNonStaircaseIdx ρ h hlt
  rw [flipPreNonStaircase_def]
  dsimp only at hnear ⊢
  rw [entry_def, InversionSequence.update_self, entry_def]
  dsimp only
  omega

private lemma entry_flipPreNonStaircase_of_ne {n : ℕ} (ρ : InversionSequence n)
    (h : ¬ IsNearStaircase ρ) {j : Fin n}
    (hj : (j : ℕ) ≠ (firstNonStaircaseIdx ρ h : ℕ) - 1) :
    entry (flipPreNonStaircase ρ h) j = entry ρ j := by
  rw [flipPreNonStaircase_def]
  dsimp only
  rw [entry_def, InversionSequence.update_of_ne, entry_def]
  intro heq
  exact hj (congrArg Fin.val heq)

/-- `flipPreNonStaircase ρ h` is again not near-staircase. -/
theorem not_isNearStaircase_flipPreNonStaircase {n : ℕ} (ρ : InversionSequence n)
    (h : ¬ IsNearStaircase ρ) :
    ¬ IsNearStaircase (flipPreNonStaircase ρ h) := by
  intro hnear
  let k₀ := firstNonStaircaseIdx ρ h
  have hk := two_le_firstNonStaircaseIdx ρ h
  have hk0 : entry (flipPreNonStaircase ρ h) k₀ = entry ρ k₀ :=
    entry_flipPreNonStaircase_of_ne ρ h (by omega)
  have hmem := hnear k₀
  rw [hk0] at hmem
  exact not_nearStaircase_at_firstNonStaircaseIdx ρ h hmem

/-- `flipPreNonStaircase` preserves the smallest non-near-staircase index. -/
@[simp, grind =]
theorem firstNonStaircaseIdx_flipPreNonStaircase {n : ℕ} (ρ : InversionSequence n)
    (h : ¬ IsNearStaircase ρ) :
    firstNonStaircaseIdx (flipPreNonStaircase ρ h) (not_isNearStaircase_flipPreNonStaircase ρ h) =
      firstNonStaircaseIdx ρ h := by
  let k₀ := firstNonStaircaseIdx ρ h
  have hk := two_le_firstNonStaircaseIdx ρ h
  apply le_antisymm
  · rw [firstNonStaircaseIdx_def]
    apply Finset.min'_le
    rw [nonStaircaseIndices_def, Finset.mem_filter]
    refine ⟨Finset.mem_univ k₀, ?_⟩
    rw [entry_flipPreNonStaircase_of_ne ρ h (by omega)]
    exact not_nearStaircase_at_firstNonStaircaseIdx ρ h
  · rw [firstNonStaircaseIdx_def]
    apply Finset.le_min'
    intro j hj
    rw [nonStaircaseIndices_def, Finset.mem_filter] at hj
    by_contra hlt
    rw [not_le] at hlt
    by_cases hjk1 : (j : ℕ) = (k₀ : ℕ) - 1
    · have hlt1 : j < firstNonStaircaseIdx ρ h := by
        rw [Fin.lt_def]
        change (j : ℕ) < (k₀ : ℕ)
        omega
      have hnear1 : entry ρ j = (j : ℕ) ∨ entry ρ j = (j : ℕ) + 1 :=
        nearStaircase_of_lt_firstNonStaircaseIdx ρ h (j := j) hlt1
      have hent := entry_flipPreNonStaircase_pred ρ h hjk1
      apply hj.2
      omega
    · rw [entry_flipPreNonStaircase_of_ne ρ h hjk1] at hj
      exact hj.2 (nearStaircase_of_lt_firstNonStaircaseIdx ρ h hlt)

/-- `flipPreNonStaircase` is an involution on non-near-staircase inversion sequences. -/
@[simp, grind =]
theorem flipPreNonStaircase_involutive {n : ℕ} (ρ : InversionSequence n)
    (h : ¬ IsNearStaircase ρ) :
    flipPreNonStaircase (flipPreNonStaircase ρ h) (not_isNearStaircase_flipPreNonStaircase ρ h) =
      ρ := by
  refine ext_entry fun j ↦ ?_
  have hk := two_le_firstNonStaircaseIdx ρ h
  have hidx_val :
      (firstNonStaircaseIdx (flipPreNonStaircase ρ h)
        (not_isNearStaircase_flipPreNonStaircase ρ h) : ℕ) =
      (firstNonStaircaseIdx ρ h : ℕ) :=
    congrArg Fin.val (firstNonStaircaseIdx_flipPreNonStaircase ρ h)
  by_cases hjk1 : (j : ℕ) = (firstNonStaircaseIdx ρ h : ℕ) - 1
  · have hlt1 : j < firstNonStaircaseIdx ρ h := by
      rw [Fin.lt_def]
      omega
    have hnear1 : entry ρ j = (j : ℕ) ∨ entry ρ j = (j : ℕ) + 1 :=
      nearStaircase_of_lt_firstNonStaircaseIdx ρ h (j := j) hlt1
    have hent1 := entry_flipPreNonStaircase_pred ρ h (k₁ := j) hjk1
    have hent2 := entry_flipPreNonStaircase_pred
      (flipPreNonStaircase ρ h) (not_isNearStaircase_flipPreNonStaircase ρ h)
      (k₁ := j) (by omega)
    rw [hent2, hent1]
    omega
  · rw [entry_flipPreNonStaircase_of_ne
        (flipPreNonStaircase ρ h) (not_isNearStaircase_flipPreNonStaircase ρ h) (by omega),
      entry_flipPreNonStaircase_of_ne ρ h hjk1]

/-- `flipPreNonStaircase` preserves the terminal 1-based entry `lastEntry`. -/
@[simp, grind =]
theorem lastEntry_flipPreNonStaircase {n : ℕ} (hn : 0 < n) (ρ : InversionSequence n)
    (h : ¬ IsNearStaircase ρ) :
    lastEntry hn (flipPreNonStaircase ρ h) = lastEntry hn ρ := by
  rw [lastEntry_def, lastEntry_def]
  refine entry_flipPreNonStaircase_of_ne ρ h ?_
  have hk := two_le_firstNonStaircaseIdx ρ h
  have hk0 : (firstNonStaircaseIdx ρ h : ℕ) < n := (firstNonStaircaseIdx ρ h).isLt
  dsimp only
  omega

/-- `flipPreNonStaircase` changes `bargraphSemiPerimeter` by `1` (increasing by `1` when
$\rho_{k-1} = k - 2$ and decreasing by `1` when $\rho_{k-1} = k - 1$). -/
theorem bargraphSemiPerimeter_flipPreNonStaircase {n : ℕ} (ρ : InversionSequence n)
    (h : ¬ IsNearStaircase ρ) :
    let k₀ := firstNonStaircaseIdx ρ h
    have hk := two_le_firstNonStaircaseIdx ρ h
    let k₁ : Fin n := ⟨(k₀ : ℕ) - 1, by omega⟩
    bargraphSemiPerimeter (flipPreNonStaircase ρ h) + entry ρ k₁ =
      bargraphSemiPerimeter ρ + (2 * (k₁ : ℕ) + 1 - entry ρ k₁) := by
  dsimp only
  have hn1 : 1 ≤ n := by
    have hk := two_le_firstNonStaircaseIdx ρ h
    have hk0 : (firstNonStaircaseIdx ρ h : ℕ) < n := (firstNonStaircaseIdx ρ h).isLt
    omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let k₀ := firstNonStaircaseIdx ρ h
  have hk := two_le_firstNonStaircaseIdx ρ h
  have hk0_lt : (firstNonStaircaseIdx ρ h : ℕ) < m + 1 := (firstNonStaircaseIdx ρ h).isLt
  let k₁ : Fin (m + 1) :=
    ⟨(firstNonStaircaseIdx ρ h : ℕ) - 1,
      lt_of_le_of_lt (Nat.sub_le (firstNonStaircaseIdx ρ h : ℕ) 1) hk0_lt⟩
  rw [bargraphSemiPerimeter_succ_def, bargraphSemiPerimeter_succ_def]
  have hzero : entry (flipPreNonStaircase ρ h) 0 = entry ρ 0 :=
    entry_flipPreNonStaircase_of_ne ρ h (by rw [Fin.val_zero]; omega)
  rw [hzero]
  have hk1_lt_m : (firstNonStaircaseIdx ρ h : ℕ) - 1 < m :=
    Nat.sub_lt_right_of_lt_add (by omega : 1 ≤ (firstNonStaircaseIdx ρ h : ℕ)) hk0_lt
  let iPrev : Fin m := ⟨(k₁ : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ 1) hk1_lt_m⟩
  let iCurr : Fin m := ⟨(k₁ : ℕ), hk1_lt_m⟩
  have hne_idx : iPrev ≠ iCurr := by
    intro heq
    have hv := congrArg Fin.val heq
    dsimp only [iPrev, iCurr, k₁, k₀] at hv
    omega
  have hsplit1 :
      ∀ τ : InversionSequence (m + 1),
        ∑ i : Fin m, (entry τ i.succ - entry τ i.castSucc) =
          (entry τ iPrev.succ - entry τ iPrev.castSucc) +
            ((entry τ iCurr.succ - entry τ iCurr.castSucc) +
              ∑ i ∈ (Finset.univ.erase iPrev).erase iCurr,
                (entry τ i.succ - entry τ i.castSucc)) := by
    intro τ
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iPrev),
        ← Finset.add_sum_erase (Finset.univ.erase iPrev) _
          (Finset.mem_erase.mpr ⟨hne_idx.symm, Finset.mem_univ iCurr⟩)]
  rw [hsplit1 (flipPreNonStaircase ρ h), hsplit1 ρ]
  have hrest :
      ∑ i ∈ (Finset.univ.erase iPrev).erase iCurr,
          (entry (flipPreNonStaircase ρ h) i.succ - entry (flipPreNonStaircase ρ h) i.castSucc) =
        ∑ i ∈ (Finset.univ.erase iPrev).erase iCurr,
          (entry ρ i.succ - entry ρ i.castSucc) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hi
    have h1 : (i.succ : ℕ) ≠ (k₀ : ℕ) - 1 := by
      intro heq
      apply hi.2.1
      ext
      dsimp only [Fin.val_succ, iPrev, k₁] at heq ⊢
      omega
    have h2 : (i.castSucc : ℕ) ≠ (k₀ : ℕ) - 1 := by
      intro heq
      apply hi.1
      ext
      dsimp only [Fin.val_castSucc, iCurr, k₁] at heq ⊢
      omega
    rw [entry_flipPreNonStaircase_of_ne ρ h h1, entry_flipPreNonStaircase_of_ne ρ h h2]
  rw [hrest]
  have hiPrev_succ : iPrev.succ = k₁ := by
    ext
    dsimp only [Fin.val_succ, iPrev, k₁, k₀]
    omega
  have hiCurr_cast : iCurr.castSucc = k₁ := by
    ext
    dsimp only [Fin.val_castSucc, iCurr, k₁]
  have hiCurr_succ : iCurr.succ = k₀ := by
    ext
    dsimp only [Fin.val_succ, iCurr, k₁, k₀]
    omega
  rw [hiPrev_succ, hiCurr_cast, hiCurr_succ]
  have hprev_cast_eq :
      entry (flipPreNonStaircase ρ h) iPrev.castSucc = entry ρ iPrev.castSucc :=
    entry_flipPreNonStaircase_of_ne ρ h (by dsimp only [Fin.val_castSucc, iPrev, k₁, k₀]; omega)
  have hk0_eq : entry (flipPreNonStaircase ρ h) k₀ = entry ρ k₀ :=
    entry_flipPreNonStaircase_of_ne ρ h (by dsimp only [k₀]; omega)
  rw [hprev_cast_eq, hk0_eq]
  have hlt1 : k₁ < k₀ := by
    rw [Fin.lt_def]
    dsimp only [k₁, k₀]
    omega
  have hlt2 : iPrev.castSucc < k₀ := by
    rw [Fin.lt_def]
    dsimp only [Fin.val_castSucc, iPrev, k₁, k₀]
    omega
  have hnear1 : entry ρ k₁ = (k₁ : ℕ) ∨ entry ρ k₁ = (k₁ : ℕ) + 1 :=
    nearStaircase_of_lt_firstNonStaircaseIdx ρ h hlt1
  have hnear2 :
      entry ρ iPrev.castSucc = (iPrev.castSucc : ℕ) ∨
        entry ρ iPrev.castSucc = (iPrev.castSucc : ℕ) + 1 :=
    nearStaircase_of_lt_firstNonStaircaseIdx ρ h hlt2
  have hknot := not_nearStaircase_at_firstNonStaircaseIdx ρ h
  have hk0_le := entry_le_succ ρ k₀
  have hk0_ge := one_le_entry ρ k₀
  change ¬ (entry ρ k₀ = (k₀ : ℕ) ∨ entry ρ k₀ = (k₀ : ℕ) + 1) at hknot
  have hent_k1 := entry_flipPreNonStaircase_pred ρ h (k₁ := k₁) rfl
  rw [hent_k1]
  dsimp only [Fin.val_castSucc, iPrev, k₁, k₀] at hnear1 hnear2 hk0_le hk0_ge hknot ⊢
  omega

private lemma neg_one_pow_bargraphSemiPerimeter_flipPreNonStaircase (R : Type*) [CommRing R]
    {n : ℕ} (ρ : InversionSequence n) (h : ¬ IsNearStaircase ρ) :
    (-1 : R) ^ bargraphSemiPerimeter (flipPreNonStaircase ρ h) +
      (-1 : R) ^ bargraphSemiPerimeter ρ = 0 := by
  have hsper := bargraphSemiPerimeter_flipPreNonStaircase ρ h
  dsimp only at hsper
  have hk := two_le_firstNonStaircaseIdx ρ h
  let k₁ : Fin n := ⟨(firstNonStaircaseIdx ρ h : ℕ) - 1, by omega⟩
  have hlt1 : k₁ < firstNonStaircaseIdx ρ h := by
    rw [Fin.lt_def]
    dsimp only [k₁]
    omega
  have hnear1 : entry ρ k₁ = (k₁ : ℕ) ∨ entry ρ k₁ = (k₁ : ℕ) + 1 :=
    nearStaircase_of_lt_firstNonStaircaseIdx ρ h hlt1
  have hk1_eq : (⟨(firstNonStaircaseIdx ρ h : ℕ) - 1, by omega⟩ : Fin n) = k₁ := rfl
  rw [hk1_eq] at hsper
  dsimp only [k₁] at hnear1 hsper
  rcases hnear1 with heq0 | heq1
  · have hsucc : bargraphSemiPerimeter (flipPreNonStaircase ρ h) = bargraphSemiPerimeter ρ + 1 := by
      omega
    rw [hsucc, pow_succ]
    ring
  · have hsucc : bargraphSemiPerimeter ρ = bargraphSemiPerimeter (flipPreNonStaircase ρ h) + 1 := by
      omega
    rw [hsucc, pow_succ]
    ring

private def flipOrId {n : ℕ} (ρ : InversionSequence n) : InversionSequence n :=
  if h : ¬ IsNearStaircase ρ then flipPreNonStaircase ρ h else ρ

private lemma flipOrId_of_not_isNearStaircase {n : ℕ} {ρ : InversionSequence n}
    (h : ¬ IsNearStaircase ρ) :
    flipOrId ρ = flipPreNonStaircase ρ h := by
  unfold flipOrId
  split_ifs
  rfl

private lemma flipOrId_involutive {n : ℕ} (ρ : InversionSequence n) :
    flipOrId (flipOrId ρ) = ρ := by
  by_cases h : IsNearStaircase ρ
  · simp [flipOrId, h]
  · rw [flipOrId_of_not_isNearStaircase h,
      flipOrId_of_not_isNearStaircase (not_isNearStaircase_flipPreNonStaircase ρ h),
      flipPreNonStaircase_involutive]

private lemma lastEntry_flipOrId {n : ℕ} (hn : 0 < n) (ρ : InversionSequence n) :
    lastEntry hn (flipOrId ρ) = lastEntry hn ρ := by
  by_cases h : IsNearStaircase ρ
  · simp [flipOrId, h]
  · rw [flipOrId_of_not_isNearStaircase h, lastEntry_flipPreNonStaircase]

private def nearStaircaseCoord {n : ℕ} (b : Fin (n - 1) → Bool) : Fin n → ℕ
  | ⟨0, _⟩ => 0
  | ⟨m + 1, hi⟩ => if b ⟨m, by omega⟩ then m + 1 else m

private def nearStaircaseOfBool {n : ℕ} (b : Fin (n - 1) → Bool) :
    InversionSequence n :=
  InversionSequence.ofBound (nearStaircaseCoord b) fun i ↦ by
    rcases i with ⟨_ | m, hi⟩
    · exact le_rfl
    · simp only [nearStaircaseCoord]
      split_ifs <;> omega

private lemma isNearStaircase_nearStaircaseOfBool {n : ℕ}
    (b : Fin (n - 1) → Bool) :
    IsNearStaircase (nearStaircaseOfBool b) := by
  intro i
  rw [nearStaircaseOfBool, entry_def, InversionSequence.val_ofBound]
  rcases i with ⟨_ | m, hi⟩
  · right; rfl
  · simp only [nearStaircaseCoord]
    split_ifs <;> omega

private lemma nearStaircaseOfBool_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (nearStaircaseOfBool (n := n)) := by
  intro b₁ b₂ heq
  ext j
  have hcoord :
      (nearStaircaseOfBool b₁ ⟨(j : ℕ) + 1, by omega⟩ : ℕ) =
        (nearStaircaseOfBool b₂ ⟨(j : ℕ) + 1, by omega⟩ : ℕ) := by
    rw [heq]
  simp only [nearStaircaseOfBool, InversionSequence.val_ofBound, nearStaircaseCoord,
    Fin.eta] at hcoord
  cases hb1 : b₁ j <;> cases hb2 : b₂ j <;> simp_all

private lemma exists_nearStaircaseOfBool {n : ℕ} (hn : 1 ≤ n) {ρ : InversionSequence n}
    (h : IsNearStaircase ρ) :
    ∃ b : Fin (n - 1) → Bool, nearStaircaseOfBool b = ρ := by
  refine ⟨fun j : Fin (n - 1) ↦ decide (entry ρ ⟨(j : ℕ) + 1, by omega⟩ = (j : ℕ) + 2), ?_⟩
  ext i
  rw [nearStaircaseOfBool, InversionSequence.val_ofBound]
  rcases i with ⟨_ | m, hi⟩
  · exact (InversionSequence.val_zero ρ hn).symm
  · simp only [nearStaircaseCoord]
    have hnear := h ⟨m + 1, hi⟩
    rw [entry_def] at hnear
    split_ifs with hdec
    · rw [decide_eq_true_eq, entry_def] at hdec
      dsimp only at hdec ⊢
      omega
    · rw [decide_eq_true_eq, entry_def] at hdec
      dsimp only at hnear hdec ⊢
      omega

private lemma lastEntry_nearStaircaseOfBool {n : ℕ} (hn : 2 ≤ n) (b : Fin (n - 1) → Bool) :
    lastEntry (by omega : 0 < n) (nearStaircaseOfBool b) =
      if b ⟨n - 2, by omega⟩ then n else n - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [lastEntry_def, nearStaircaseOfBool, entry_def, InversionSequence.val_ofBound]
  have hlast : (⟨m + 2 - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ : Fin (m + 2)) =
      ⟨(m + 1) + 0, by omega⟩ := rfl
  rw [hlast]
  simp only [nearStaircaseCoord, Nat.add_sub_cancel]
  cases b ⟨m, by omega⟩ <;> simp

private def extendNearStaircase {n : ℕ} (hn : 3 ≤ n) (lastBit : Bool)
    (b : Fin (n - 2) → Bool) : InversionSequence n :=
  have hm : (n - 2) + 1 = n - 1 := by omega
  nearStaircaseOfBool
    (fun j : Fin (n - 1) ↦ Fin.snoc (α := fun _ ↦ Bool) b lastBit (Fin.cast hm.symm j))

private lemma card_isNearStaircase_lastBit {n : ℕ} (hn : 3 ≤ n) (lastBit : Bool) :
    (Finset.univ.filter fun ρ : InversionSequence n ↦
      IsNearStaircase ρ ∧
        lastEntry (by omega : 0 < n) ρ = if lastBit then n else n - 1).card = 2 ^ (n - 2) := by
  have hm : (n - 2) + 1 = n - 1 := by omega
  have hbij :
      (Finset.univ.filter fun ρ : InversionSequence n ↦
        IsNearStaircase ρ ∧
          lastEntry (by omega : 0 < n) ρ = if lastBit then n else n - 1).card =
      (Finset.univ : Finset (Fin (n - 2) → Bool)).card := by
    refine (Finset.card_bij (fun b _ ↦ extendNearStaircase hn lastBit b) ?_ ?_ ?_).symm
    · intro b _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨isNearStaircase_nearStaircaseOfBool _, ?_⟩
      rw [extendNearStaircase, lastEntry_nearStaircaseOfBool (by omega : 2 ≤ n)]
      have hlast : (Fin.cast hm.symm (⟨n - 2, by omega⟩ : Fin (n - 1))) = Fin.last (n - 2) := by
        ext
        rfl
      simp only [hlast, Fin.snoc_last]
    · intro b₁ _ b₂ _ heq
      rw [extendNearStaircase, extendNearStaircase] at heq
      have h1 := nearStaircaseOfBool_injective (by omega : 1 ≤ n) heq
      ext i
      have h2 := congrFun h1 (Fin.cast hm i.castSucc)
      simpa using h2
    · intro ρ hρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
      obtain ⟨b, hb⟩ := exists_nearStaircaseOfBool (by omega : 1 ≤ n) hρ.1
      have hlast := hρ.2
      rw [← hb, lastEntry_nearStaircaseOfBool (by omega : 2 ≤ n)] at hlast
      have hblast : b ⟨n - 2, by omega⟩ = lastBit := by
        cases hval : b ⟨n - 2, by omega⟩ <;> cases lastBit
        · rfl
        · simp [hval] at hlast
          omega
        · simp [hval] at hlast
          omega
        · rfl
      refine ⟨fun i : Fin (n - 2) ↦ b ⟨(i : ℕ), by omega⟩, Finset.mem_univ _, ?_⟩
      rw [extendNearStaircase, ← hb]
      congr 1
      ext j
      obtain ⟨k, rfl⟩ : ∃ k : Fin ((n - 2) + 1), j = Fin.cast hm k :=
        ⟨Fin.cast hm.symm j, by ext; rfl⟩
      have hcast : Fin.cast hm.symm (Fin.cast hm k) = k := by ext; rfl
      rw [hcast]
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · rw [Fin.snoc_last]
        have hidx : Fin.cast hm (Fin.last (n - 2)) = ⟨n - 2, by omega⟩ := rfl
        rw [hidx, hblast]
      · rw [Fin.snoc_castSucc]
        rfl
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- For $n \ge 3$, there are $2^{n-2}$ near-staircase inversion sequences in $I_{n,n-1}$. -/
theorem card_isNearStaircase_lastEntry_sub_one {n : ℕ} (hn : 3 ≤ n) :
    (Finset.univ.filter fun ρ : InversionSequence n ↦
      IsNearStaircase ρ ∧ lastEntry (by omega : 0 < n) ρ = n - 1).card = 2 ^ (n - 2) := by
  simpa using card_isNearStaircase_lastBit hn false

/-- For $n \ge 3$, there are $2^{n-2}$ near-staircase inversion sequences in $I_{n,n}$. -/
theorem card_isNearStaircase_lastEntry_self {n : ℕ} (hn : 3 ≤ n) :
    (Finset.univ.filter fun ρ : InversionSequence n ↦
      IsNearStaircase ρ ∧ lastEntry (by omega : 0 < n) ρ = n).card = 2 ^ (n - 2) := by
  simpa using card_isNearStaircase_lastBit hn true

private lemma isNearStaircase_lastEntry_cases {n : ℕ} (hn : 3 ≤ n)
    {ρ : InversionSequence n} (h : IsNearStaircase ρ) :
    lastEntry (by omega : 0 < n) ρ = n - 1 ∨ lastEntry (by omega : 0 < n) ρ = n := by
  have hn0 : 0 < n := by omega
  rw [lastEntry_def]
  have hnear := h ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩
  dsimp only at hnear
  omega

private lemma neg_one_pow_two_mul_sub_one (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (-1 : R) ^ (2 * n - 1) = -1 := by
  have hexp : 2 * n - 1 = 2 * (n - 1) + 1 := by omega
  rw [hexp, pow_succ, pow_mul]
  norm_num

private lemma neg_one_pow_two_mul (R : Type*) [CommRing R] (n : ℕ) :
    (-1 : R) ^ (2 * n) = 1 := by
  rw [pow_mul]
  norm_num

/-- **Proposition 2.5 (`\label{q=-1}`)**: for every $n \ge 3$ and commutative ring $R$,
$$a_n(y; 1, -1) = 2^{n-2} y^{n-1} (y - 1).$$ -/
theorem areaSperPoly_one_neg_one (R : Type*) [CommRing R] {n : ℕ} (hn : 3 ≤ n) (y : R) :
    areaSperPoly R n y 1 (-1) = (2 : R) ^ (n - 2) * y ^ (n - 1) * (y - 1) := by
  have hn0 : 0 < n := by omega
  rw [areaSperPoly_eq_sum R hn0 y 1 (-1)]
  let F : Finset (InversionSequence n) := Finset.univ.filter IsNearStaircase
  let A : Finset (InversionSequence n) := Finset.univ.filter (fun ρ ↦ ¬ IsNearStaircase ρ)
  have hunion : F ∪ A = Finset.univ := by
    ext ρ
    simp only [F, A, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em (IsNearStaircase ρ)
  have hdisj : Disjoint F A :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  rw [← hunion, Finset.sum_union hdisj]
  have hactive :
      ∑ ρ ∈ A, (1 : R) ^ bargraphArea ρ * (-1 : R) ^ bargraphSemiPerimeter ρ *
          y ^ lastEntry hn0 ρ = 0 := by
    let A₀ : Finset (InversionSequence n) :=
      A.filter fun ρ ↦ ∃ h : ¬ IsNearStaircase ρ,
        let k₀ := firstNonStaircaseIdx ρ h
        have hk := two_le_firstNonStaircaseIdx ρ h
        entry ρ ⟨(k₀ : ℕ) - 1, by omega⟩ = (k₀ : ℕ) - 1
    let A₁ : Finset (InversionSequence n) :=
      A.filter fun ρ ↦ ∃ h : ¬ IsNearStaircase ρ,
        let k₀ := firstNonStaircaseIdx ρ h
        have hk := two_le_firstNonStaircaseIdx ρ h
        entry ρ ⟨(k₀ : ℕ) - 1, by omega⟩ = (k₀ : ℕ)
    have hunionA : A₀ ∪ A₁ = A := by
      ext ρ
      simp only [A₀, A₁, A, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        let k₀ := firstNonStaircaseIdx ρ h
        have hk := two_le_firstNonStaircaseIdx ρ h
        let k₁ : Fin n := ⟨(k₀ : ℕ) - 1, by omega⟩
        have hlt1 : k₁ < k₀ := by
          rw [Fin.lt_def]
          dsimp only [k₁, k₀]
          omega
        rcases nearStaircase_of_lt_firstNonStaircaseIdx ρ h hlt1 with heq0 | heq1
        · exact Or.inl ⟨h, h, heq0⟩
        · refine Or.inr ⟨h, h, ?_⟩
          dsimp only [k₁, k₀] at heq1 ⊢
          omega
    have hdisjA : Disjoint A₀ A₁ := by
      rw [Finset.disjoint_left]
      intro ρ hρ₀ hρ₁
      simp only [A₀, A₁, Finset.mem_filter] at hρ₀ hρ₁
      obtain ⟨_, h, heq0⟩ := hρ₀
      obtain ⟨_, _, heq1⟩ := hρ₁
      have hk := two_le_firstNonStaircaseIdx ρ h
      omega
    rw [← hunionA, Finset.sum_union hdisjA]
    have hbijA :
        ∑ ρ ∈ A₁, (1 : R) ^ bargraphArea ρ * (-1 : R) ^ bargraphSemiPerimeter ρ *
            y ^ lastEntry hn0 ρ =
          ∑ ρ ∈ A₀,
            (1 : R) ^ bargraphArea (flipOrId ρ) *
              (-1 : R) ^ bargraphSemiPerimeter (flipOrId ρ) *
              y ^ lastEntry hn0 (flipOrId ρ) := by
      refine Finset.sum_bij (fun ρ _ ↦ flipOrId ρ) ?_ ?_ ?_ ?_
      · intro ρ hρ
        have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).2
        obtain ⟨_, heq1⟩ := (Finset.mem_filter.mp hρ).2
        rw [flipOrId_of_not_isNearStaircase h]
        simp only [A₀, A, Finset.mem_filter, Finset.mem_univ, true_and]
        have h' := not_isNearStaircase_flipPreNonStaircase ρ h
        refine ⟨h', h', ?_⟩
        have hidx_val :
            (firstNonStaircaseIdx (flipPreNonStaircase ρ h) h' : ℕ) =
              (firstNonStaircaseIdx ρ h : ℕ) :=
          congrArg Fin.val (firstNonStaircaseIdx_flipPreNonStaircase ρ h)
        have hk := two_le_firstNonStaircaseIdx ρ h
        have hent := entry_flipPreNonStaircase_pred ρ h
          (k₁ := ⟨(firstNonStaircaseIdx (flipPreNonStaircase ρ h) h' : ℕ) - 1, by
            have := two_le_firstNonStaircaseIdx (flipPreNonStaircase ρ h) h'
            omega⟩)
          (by dsimp only; omega)
        have hfin : (⟨(firstNonStaircaseIdx (flipPreNonStaircase ρ h) h' : ℕ) - 1, by
          have := two_le_firstNonStaircaseIdx (flipPreNonStaircase ρ h) h'
          omega⟩ : Fin n) = ⟨(firstNonStaircaseIdx ρ h : ℕ) - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hent, hfin, heq1]
        dsimp only
        omega
      · intro ρ₁ _ ρ₂ _ heq
        simpa [flipOrId_involutive] using congrArg flipOrId heq
      · intro ρ hρ
        have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).2
        obtain ⟨_, heq0⟩ := (Finset.mem_filter.mp hρ).2
        have h' := not_isNearStaircase_flipPreNonStaircase ρ h
        refine ⟨flipOrId ρ, ?_, flipOrId_involutive ρ⟩
        rw [flipOrId_of_not_isNearStaircase h]
        simp only [A₁, A, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨h', h', ?_⟩
        have hidx_val :
            (firstNonStaircaseIdx (flipPreNonStaircase ρ h) h' : ℕ) =
              (firstNonStaircaseIdx ρ h : ℕ) :=
          congrArg Fin.val (firstNonStaircaseIdx_flipPreNonStaircase ρ h)
        have hk := two_le_firstNonStaircaseIdx ρ h
        have hent := entry_flipPreNonStaircase_pred ρ h
          (k₁ := ⟨(firstNonStaircaseIdx (flipPreNonStaircase ρ h) h' : ℕ) - 1, by
            have := two_le_firstNonStaircaseIdx (flipPreNonStaircase ρ h) h'
            omega⟩)
          (by dsimp only; omega)
        have hfin : (⟨(firstNonStaircaseIdx (flipPreNonStaircase ρ h) h' : ℕ) - 1, by
          have := two_le_firstNonStaircaseIdx (flipPreNonStaircase ρ h) h'
          omega⟩ : Fin n) = ⟨(firstNonStaircaseIdx ρ h : ℕ) - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hent, hfin, heq0]
        dsimp only
        omega
      · intro ρ _
        rw [flipOrId_involutive]
    rw [hbijA, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun ρ hρ ↦ ?_
    have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).2
    rw [flipOrId_of_not_isNearStaircase h]
    simp only [one_pow, one_mul, lastEntry_flipPreNonStaircase]
    calc
      (-1 : R) ^ bargraphSemiPerimeter ρ * y ^ lastEntry hn0 ρ +
          (-1 : R) ^ bargraphSemiPerimeter (flipPreNonStaircase ρ h) * y ^ lastEntry hn0 ρ
        = ((-1 : R) ^ bargraphSemiPerimeter (flipPreNonStaircase ρ h) +
            (-1 : R) ^ bargraphSemiPerimeter ρ) * y ^ lastEntry hn0 ρ := by ring
      _ = 0 := by rw [neg_one_pow_bargraphSemiPerimeter_flipPreNonStaircase, zero_mul]
  rw [hactive, add_zero]
  let F₀ : Finset (InversionSequence n) :=
    Finset.univ.filter fun ρ ↦ IsNearStaircase ρ ∧ lastEntry hn0 ρ = n - 1
  let F₁ : Finset (InversionSequence n) :=
    Finset.univ.filter fun ρ ↦ IsNearStaircase ρ ∧ lastEntry hn0 ρ = n
  have hunionF : F₀ ∪ F₁ = F := by
    ext ρ
    simp only [F₀, F₁, F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases isNearStaircase_lastEntry_cases hn h with h0 | h1
      · exact Or.inl ⟨h, h0⟩
      · exact Or.inr ⟨h, h1⟩
  have hdisjF : Disjoint F₀ F₁ := by
    rw [Finset.disjoint_left]
    intro ρ hρ₀ hρ₁
    simp only [F₀, F₁, Finset.mem_filter] at hρ₀ hρ₁
    omega
  rw [← hunionF, Finset.sum_union hdisjF]
  have hsum0 :
      ∑ ρ ∈ F₀, (1 : R) ^ bargraphArea ρ * (-1 : R) ^ bargraphSemiPerimeter ρ *
          y ^ lastEntry hn0 ρ =
        (2 : R) ^ (n - 2) * (-1) * y ^ (n - 1) := by
    have hterm0 : ∀ ρ ∈ F₀,
        (1 : R) ^ bargraphArea ρ * (-1 : R) ^ bargraphSemiPerimeter ρ *
          y ^ lastEntry hn0 ρ = (-1 : R) * y ^ (n - 1) := by
      intro ρ hρ
      simp only [F₀, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
      rw [bargraphSemiPerimeter_of_isNearStaircase_lastEntry_sub_one (by omega : 1 ≤ n) hρ.1 hρ.2,
        neg_one_pow_two_mul_sub_one R (by omega : 1 ≤ n), hρ.2, one_pow, one_mul]
    rw [Finset.sum_congr rfl hterm0, Finset.sum_const, card_isNearStaircase_lastEntry_sub_one hn,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
  have hsum1 :
      ∑ ρ ∈ F₁, (1 : R) ^ bargraphArea ρ * (-1 : R) ^ bargraphSemiPerimeter ρ *
          y ^ lastEntry hn0 ρ =
        (2 : R) ^ (n - 2) * y ^ n := by
    have hterm1 : ∀ ρ ∈ F₁,
        (1 : R) ^ bargraphArea ρ * (-1 : R) ^ bargraphSemiPerimeter ρ *
          y ^ lastEntry hn0 ρ = y ^ n := by
      intro ρ hρ
      simp only [F₁, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
      rw [bargraphSemiPerimeter_of_isNearStaircase_lastEntry_self (by omega : 1 ≤ n) hρ.1 hρ.2,
        neg_one_pow_two_mul R n, hρ.2, one_pow, one_mul, one_mul]
    rw [Finset.sum_congr rfl hterm1, Finset.sum_const, card_isNearStaircase_lastEntry_self hn,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hsum0, hsum1]
  have hyn : y ^ n = y ^ (n - 1) * y := by
    have hn_eq : n = (n - 1) + 1 := by omega
    nth_rw 1 [hn_eq]
    rw [pow_succ]
  rw [hyn]
  ring

end SemiPerimeterSignBalance

end Papers.arxiv_2203_07532
