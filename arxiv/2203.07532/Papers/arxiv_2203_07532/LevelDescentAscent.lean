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

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2203_07532.WordStatistics

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Level, Descent, and Ascent Distributions on Inversion Sequences

This module formalizes the joint distribution polynomials for levels, descents, and ascents on
inversion sequences from Section 3 of Mansour and Shattuck (`arXiv:2203.07532`):

1. **Refined and aggregate distribution polynomials** (`ldaRefinedPoly` $b_{n,i}(p,q,r)$ and
   `ldaPoly` $b_n(y;p,q,r)$): sum representations `ldaPoly_eq_sum`, `ldaPoly_one_eq_sum`,
   the specialization `ldaPoly_one_one_one` ($b_n(1;1,1,1) = n!$), and small-$n$ evaluations
   `ldaPoly_one`, `ldaPoly_two`, `ldaPoly_three`.
2. **Last-entry recurrences** (`ldaRefinedPoly_one_one`, `ldaRefinedPoly_succ_self`,
   `ldaRefinedPoly_succ`) and the polynomial recurrence `ldaPoly_succ_eq` over a field.
3. **Statistic totals across $I_n$** (`totalLevelCount_eq`, `totalDescentCount_eq`,
   `totalAscentCount_eq`): exact rational formulas in terms of $n!$ and harmonic numbers $H_n$.
4. **Sign balance for the level statistic** (`ldaPoly_sign_balance`,
   `ldaPoly_one_sign_balance`): $b_n(y;-t,t,t) = (-1)^n 2^{n-2} t^{n-1} (y - 1) y$ and
   vanishing at $y = 1$ for $n \ge 2$.
5. **Three-term recurrence** (`ldaRefinedPoly_succ_one`, `ldaRefinedPoly_three_term`) for
   $b_{n,i}(p,q,r)$.

## Main declarations

- `Papers.«arxiv-2203.07532».ldaRefinedPoly`, `Papers.«arxiv-2203.07532».ldaPoly`,
  `Papers.«arxiv-2203.07532».ldaPoly_eq_sum`, `Papers.«arxiv-2203.07532».ldaPoly_one_one_one`,
  `Papers.«arxiv-2203.07532».ldaPoly_one`, `Papers.«arxiv-2203.07532».ldaPoly_two`,
  `Papers.«arxiv-2203.07532».ldaPoly_three`:
  refined and aggregate level/descent/ascent distribution polynomials and small-$n$ formulas.
- `Papers.«arxiv-2203.07532».ldaRefinedPoly_one_one`,
  `Papers.«arxiv-2203.07532».ldaRefinedPoly_succ_self`,
  `Papers.«arxiv-2203.07532».ldaRefinedPoly_succ`,
  `Papers.«arxiv-2203.07532».ldaPoly_succ_eq`:
  recurrences for $b_{n,i}(p,q,r)$ and $b_n(y;p,q,r)$.
- `Papers.«arxiv-2203.07532».totalLevelCount_eq`,
  `Papers.«arxiv-2203.07532».totalDescentCount_eq`,
  `Papers.«arxiv-2203.07532».totalAscentCount_eq`:
  totals of levels, descents, and ascents over `Combinatorics.InversionSequence n`.
- `Papers.«arxiv-2203.07532».ldaPoly_sign_balance`,
  `Papers.«arxiv-2203.07532».ldaPoly_one_sign_balance`:
  level sign balance for $n \ge 2$.
- `Papers.«arxiv-2203.07532».ldaRefinedPoly_succ_one`,
  `Papers.«arxiv-2203.07532».ldaRefinedPoly_three_term`:
  three-term recurrence for $b_{n,i}(p,q,r)$.

## Source correspondence

Source file: `main.tex` (`arXiv:2203.07532`):
- Section 3, definitions and small-$n$ examples (pp. 5--6, lines 288--298): `ldaRefinedPoly`,
  `ldaPoly`, `ldaPoly_eq_sum`, `ldaPoly_one_one_one`, `ldaPoly_one`, `ldaPoly_two`,
  `ldaPoly_three`.
- Lemma 3.1 (`\label{ldalem}`, `\label{ldaleme1}`, p. 5): `ldaRefinedPoly_one_one`,
  `ldaRefinedPoly_succ_self`, `ldaRefinedPoly_succ`.
- Equation (13) (`\label{ldae0}`, `\label{ldae1}`, pp. 5--6): `ldaPoly_succ_eq_sum_steps`,
  `one_sub_mul_ldaPoly_succ`, `ldaPoly_succ_eq`.
- Corollary 3.2 (`\label{totals}`, pp. 6--7): `totalLevelCount_eq`, `totalDescentCount_eq`,
  `totalAscentCount_eq`.
- Proposition 3.6 (`\label{balance}`, `\label{bale1}`, pp. 7--8): `ldaPoly_sign_balance`,
  `ldaPoly_one_sign_balance`.
- Proposition 3.2 (`\label{beq2}`, p. 8): `ldaRefinedPoly_succ_one`,
  `ldaRefinedPoly_three_term`.
-/

@[expose] public section

namespace Papers.arxiv_2203_07532

open Combinatorics Finset

/-! ### Refined and aggregate distribution polynomials $b_{n,i}(p,q,r)$ and $b_n(y;p,q,r)$ -/

section Definitions

/-- Refined joint distribution polynomial $b_{n,i}(p,q,r)$ for levels, descents, and ascents on
inversion sequences `ρ : InversionSequence n` whose 1-based terminal entry equals `i`. -/
def ldaRefinedPoly (R : Type*) [CommRing R] (n i : ℕ) (p q r : R) : R :=
  ∑ ρ : InversionSequence n with ∃ hn : 0 < n, lastEntry hn ρ = i,
    p ^ levelCount ρ * q ^ descentCount ρ * r ^ ascentCount ρ

/-- Definitional unfolding of `ldaRefinedPoly`. -/
theorem ldaRefinedPoly_def (R : Type*) [CommRing R] (n i : ℕ) (p q r : R) :
    ldaRefinedPoly R n i p q r =
      ∑ ρ : InversionSequence n with ∃ hn : 0 < n, lastEntry hn ρ = i,
        p ^ levelCount ρ * q ^ descentCount ρ * r ^ ascentCount ρ := rfl

@[simp, grind =]
theorem ldaRefinedPoly_zero (R : Type*) [CommRing R] (i : ℕ) (p q r : R) :
    ldaRefinedPoly R 0 i p q r = 0 := by
  simp [ldaRefinedPoly_def]

@[simp, grind =]
theorem ldaRefinedPoly_of_eq_zero (R : Type*) [CommRing R] (n : ℕ) (p q r : R) :
    ldaRefinedPoly R n 0 p q r = 0 := by
  rw [ldaRefinedPoly_def]
  refine Finset.sum_eq_zero fun ρ hρ ↦ ?_
  obtain ⟨hn, hlast⟩ := (Finset.mem_filter.mp hρ).2
  have h1 := one_le_lastEntry hn ρ
  omega

/-- When `n < i`, no inversion sequence of length `n` has 1-based last entry `i`, so
`ldaRefinedPoly R n i p q r = 0`. -/
theorem ldaRefinedPoly_of_gt (R : Type*) [CommRing R] {n i : ℕ} (hi : n < i) (p q r : R) :
    ldaRefinedPoly R n i p q r = 0 := by
  rw [ldaRefinedPoly_def]
  refine Finset.sum_eq_zero fun ρ hρ ↦ ?_
  obtain ⟨hn, hlast⟩ := (Finset.mem_filter.mp hρ).2
  have hle := lastEntry_le hn ρ
  omega

/-- Rewriting `ldaRefinedPoly R (m + 1) i p q r` for `1 ≤ i ≤ m + 1` as a sum over prefix
inversion sequences `ρ : InversionSequence m` extended by `⟨i - 1, _⟩`. -/
theorem ldaRefinedPoly_succ_eq_sum (R : Type*) [CommRing R] {m i : ℕ}
    (hi1 : 1 ≤ i) (him : i ≤ m + 1) (p q r : R) :
    ldaRefinedPoly R (m + 1) i p q r =
      ∑ ρ : InversionSequence m,
        p ^ levelCount (snoc ρ ⟨i - 1, by omega⟩) *
        q ^ descentCount (snoc ρ ⟨i - 1, by omega⟩) *
        r ^ ascentCount (snoc ρ ⟨i - 1, by omega⟩) := by
  rw [ldaRefinedPoly_def, Finset.sum_filter]
  let v₀ : Fin (m + 1) := ⟨i - 1, by omega⟩
  have hiff : ∀ (ρ : InversionSequence m) (v : Fin (m + 1)),
      (∃ hn : 0 < m + 1, lastEntry hn (snoc ρ v) = i) ↔ v = v₀ := by
    intro ρ v
    constructor
    · rintro ⟨hn, hlast⟩
      rw [lastEntry_snoc] at hlast
      ext
      dsimp only [v₀]
      omega
    · rintro rfl
      refine ⟨Nat.succ_pos m, ?_⟩
      rw [lastEntry_snoc]
      dsimp only [v₀]
      omega
  calc (∑ σ : InversionSequence (m + 1),
          if ∃ hn : 0 < m + 1, lastEntry hn σ = i then
            p ^ levelCount σ * q ^ descentCount σ * r ^ ascentCount σ
          else 0)
      = ∑ x : InversionSequence m × Fin (m + 1),
          if ∃ hn : 0 < m + 1, lastEntry hn (snoc x.1 x.2) = i then
            p ^ levelCount (snoc x.1 x.2) *
              q ^ descentCount (snoc x.1 x.2) *
              r ^ ascentCount (snoc x.1 x.2)
          else 0 := by
        refine Fintype.sum_equiv (snocEquiv m) _ _ fun σ ↦ ?_
        simp only [snocEquiv_apply, snoc_init_lastVal]
    _ = ∑ ρ : InversionSequence m, ∑ v : Fin (m + 1),
          if v = v₀ then
            p ^ levelCount (snoc ρ v) *
              q ^ descentCount (snoc ρ v) *
              r ^ ascentCount (snoc ρ v)
          else 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        exact if_congr (hiff ρ v) rfl rfl
    _ = ∑ ρ : InversionSequence m,
          p ^ levelCount (snoc ρ v₀) *
          q ^ descentCount (snoc ρ v₀) *
          r ^ ascentCount (snoc ρ v₀) := by
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        simp

/-- Aggregate joint distribution polynomial $b_n(y;p,q,r) = \sum_{i=1}^n b_{n,i}(p,q,r) y^i$
tracking levels (`p`), descents (`q`), ascents (`r`), and the terminal 1-based entry (`y`). -/
def ldaPoly (R : Type*) [CommRing R] (n : ℕ) (y p q r : R) : R :=
  ∑ i ∈ Finset.Icc 1 n, ldaRefinedPoly R n i p q r * y ^ i

/-- Definitional unfolding of `ldaPoly`. -/
theorem ldaPoly_def (R : Type*) [CommRing R] (n : ℕ) (y p q r : R) :
    ldaPoly R n y p q r =
      ∑ i ∈ Finset.Icc 1 n, ldaRefinedPoly R n i p q r * y ^ i := rfl

@[simp, grind =]
theorem ldaPoly_zero (R : Type*) [CommRing R] (y p q r : R) :
    ldaPoly R 0 y p q r = 0 := by
  simp [ldaPoly_def]

/-- Direct sum expansion of `ldaPoly R n y p q r` over all `ρ : InversionSequence n` (`0 < n`). -/
theorem ldaPoly_eq_sum (R : Type*) [CommRing R] {n : ℕ} (hn : 0 < n) (y p q r : R) :
    ldaPoly R n y p q r =
      ∑ ρ : InversionSequence n,
        p ^ levelCount ρ * q ^ descentCount ρ * r ^ ascentCount ρ * y ^ lastEntry hn ρ := by
  rw [ldaPoly_def]
  have hfiber :
      ∀ i ∈ Finset.Icc 1 n,
        ldaRefinedPoly R n i p q r * y ^ i =
          ∑ ρ ∈ (Finset.univ : Finset (InversionSequence n)).filter (fun ρ ↦ lastEntry hn ρ = i),
            p ^ levelCount ρ * q ^ descentCount ρ * r ^ ascentCount ρ * y ^ lastEntry hn ρ := by
    intro i _
    rw [ldaRefinedPoly_def, Finset.sum_mul]
    have hpred :
        (Finset.univ : Finset (InversionSequence n)).filter
            (fun ρ ↦ ∃ hn' : 0 < n, lastEntry hn' ρ = i) =
          (Finset.univ : Finset (InversionSequence n)).filter (fun ρ ↦ lastEntry hn ρ = i) := by
      ext ρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hn, h⟩⟩
    rw [hpred]
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    have hlast : lastEntry hn ρ = i := (Finset.mem_filter.mp hρ).2
    rw [hlast]
  rw [Finset.sum_congr rfl hfiber]
  exact Finset.sum_fiberwise_of_maps_to
    (fun ρ _ ↦ Finset.mem_Icc.mpr ⟨one_le_lastEntry hn ρ, lastEntry_le hn ρ⟩) _

/-- Evaluation `ldaPoly R n 1 p q r` at `y = 1` as a sum over all `ρ : InversionSequence n`
(`0 < n`). -/
theorem ldaPoly_one_eq_sum (R : Type*) [CommRing R] {n : ℕ} (hn : 0 < n) (p q r : R) :
    ldaPoly R n 1 p q r =
      ∑ ρ : InversionSequence n,
        p ^ levelCount ρ * q ^ descentCount ρ * r ^ ascentCount ρ := by
  rw [ldaPoly_eq_sum R hn 1 p q r]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [one_pow, mul_one]

/-- Setting all variables equal to `1` in `ldaPoly` counts `InversionSequence n`, giving `n!`. -/
theorem ldaPoly_one_one_one (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    ldaPoly R n 1 1 1 1 = (n.factorial : R) := by
  rw [ldaPoly_one_eq_sum R (by omega) 1 1 1]
  have h1 : ∀ ρ : InversionSequence n,
      (1 : R) ^ levelCount ρ * (1 : R) ^ descentCount ρ * (1 : R) ^ ascentCount ρ = 1 := by
    intro ρ
    rw [one_pow, one_pow, one_pow, mul_one, mul_one]
  simp_rw [h1]
  rw [Finset.sum_const, Finset.card_univ, InversionSequence.card n, nsmul_eq_mul, mul_one]

end Definitions

/-! ### Last-entry recurrences and small-$n$ evaluations -/

section Recurrences

/-- Base value $b_{1,1}(p,q,r) = 1$. -/
@[simp, grind =]
theorem ldaRefinedPoly_one_one (R : Type*) [CommRing R] (p q r : R) :
    ldaRefinedPoly R 1 1 p q r = 1 := by
  rw [ldaRefinedPoly_succ_eq_sum R le_rfl le_rfl p q r]
  have huniv : (Finset.univ : Finset (InversionSequence 0)) = {fun i ↦ Fin.elim0 i} := by
    ext ρ
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext i
    exact Fin.elim0 i
  rw [huniv, Finset.sum_singleton, levelCount_one, descentCount_one, ascentCount_one]
  ring

/-- Terminal recurrence $b_{n,n}(p,q,r) = r \sum_{i=1}^{n-1} b_{n-1,i}(p,q,r)$ for $n \ge 2$. -/
theorem ldaRefinedPoly_succ_self (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) (p q r : R) :
    ldaRefinedPoly R n n p q r =
      r * ∑ i ∈ Finset.Icc 1 (n - 1), ldaRefinedPoly R (n - 1) i p q r := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hsub : m + 2 - 1 = m + 1 := rfl
  rw [hsub, ldaRefinedPoly_succ_eq_sum R (by omega) le_rfl p q r]
  have hstep : ∀ ρ : InversionSequence (m + 1),
      p ^ levelCount (snoc ρ ⟨m + 1, Nat.lt_succ_self _⟩) *
        q ^ descentCount (snoc ρ ⟨m + 1, Nat.lt_succ_self _⟩) *
        r ^ ascentCount (snoc ρ ⟨m + 1, Nat.lt_succ_self _⟩) =
      r * (p ^ levelCount ρ * q ^ descentCount ρ * r ^ ascentCount ρ) := by
    intro ρ
    have hlt : (ρ (Fin.last m)).castSucc < (⟨m + 1, Nat.lt_succ_self _⟩ : Fin (m + 2)) := by
      rw [Fin.lt_def, Fin.val_castSucc]
      exact (ρ (Fin.last m)).isLt
    have hne : (⟨m + 1, Nat.lt_succ_self _⟩ : Fin (m + 2)) ≠ (ρ (Fin.last m)).castSucc :=
      ne_of_gt hlt
    have hnlt : ¬((⟨m + 1, Nat.lt_succ_self _⟩ : Fin (m + 2)) < (ρ (Fin.last m)).castSucc) :=
      not_lt.mpr (le_of_lt hlt)
    rw [levelCount_snoc, descentCount_snoc, ascentCount_snoc,
      ite_eq_right_iff.mpr fun h ↦ absurd h hne,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnlt,
      ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
      add_zero, add_zero, pow_succ]
    ring
  have hsum_step :
      (∑ ρ : InversionSequence (m + 1),
          p ^ levelCount (snoc ρ ⟨m + 1 + 1 - 1, _⟩) *
            q ^ descentCount (snoc ρ ⟨m + 1 + 1 - 1, _⟩) *
            r ^ ascentCount (snoc ρ ⟨m + 1 + 1 - 1, _⟩)) =
        ∑ ρ : InversionSequence (m + 1),
          r * (p ^ levelCount ρ * q ^ descentCount ρ * r ^ ascentCount ρ) :=
    Finset.sum_congr rfl fun ρ _ ↦ hstep ρ
  rw [hsum_step, ← Finset.mul_sum]
  congr 1
  rw [← ldaPoly_one_eq_sum R (Nat.succ_pos m) p q r, ldaPoly_def]
  simp only [one_pow, mul_one]

/-- Expressing `ldaRefinedPoly R n n p q r` in terms of `ldaPoly R (n - 1) 1 p q r` for `2 ≤ n`. -/
theorem ldaRefinedPoly_succ_self_eq_mul_ldaPoly (R : Type*) [CommRing R] {n : ℕ}
    (hn : 2 ≤ n) (p q r : R) :
    ldaRefinedPoly R n n p q r = r * ldaPoly R (n - 1) 1 p q r := by
  rw [ldaRefinedPoly_succ_self R hn p q r, ldaPoly_def]
  simp only [one_pow, mul_one]

/-- Recurrence for $b_{n,i}(p,q,r)$ when $n \ge 2$ and $1 \le i \le n - 1$:
$b_{n,i} = p b_{n-1,i} + q \sum_{j=i+1}^{n-1} b_{n-1,j} + r \sum_{j=1}^{i-1} b_{n-1,j}$. -/
theorem ldaRefinedPoly_succ (R : Type*) [CommRing R] {n i : ℕ}
    (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n - 1) (p q r : R) :
    ldaRefinedPoly R n i p q r =
      p * ldaRefinedPoly R (n - 1) i p q r +
      q * ∑ j ∈ Finset.Icc (i + 1) (n - 1), ldaRefinedPoly R (n - 1) j p q r +
      r * ∑ j ∈ Finset.Icc 1 (i - 1), ldaRefinedPoly R (n - 1) j p q r := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hsub : m + 2 - 1 = m + 1 := rfl
  rw [hsub] at hin ⊢
  rw [ldaRefinedPoly_succ_eq_sum R hi1 (by omega) p q r]
  let v₀ : Fin (m + 2) := ⟨i - 1, by omega⟩
  have hfib :
      (∑ ρ : InversionSequence (m + 1),
          p ^ levelCount (snoc ρ v₀) * q ^ descentCount (snoc ρ v₀) * r ^ ascentCount (snoc ρ v₀)) =
        ∑ j ∈ Finset.Icc 1 (m + 1),
          ∑ ρ ∈ (Finset.univ : Finset (InversionSequence (m + 1))).filter
              (fun ρ ↦ lastEntry (Nat.succ_pos m) ρ = j),
            p ^ levelCount (snoc ρ v₀) *
              q ^ descentCount (snoc ρ v₀) *
              r ^ ascentCount (snoc ρ v₀) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to
      (fun ρ _ ↦ Finset.mem_Icc.mpr
        ⟨one_le_lastEntry (Nat.succ_pos m) ρ, lastEntry_le (Nat.succ_pos m) ρ⟩) _
  have hfiber_val : ∀ j ∈ Finset.Icc 1 (m + 1),
      (∑ ρ ∈ (Finset.univ : Finset (InversionSequence (m + 1))).filter
          (fun ρ ↦ lastEntry (Nat.succ_pos m) ρ = j),
        p ^ levelCount (snoc ρ v₀) *
          q ^ descentCount (snoc ρ v₀) *
          r ^ ascentCount (snoc ρ v₀)) =
      (if j = i then p else if i < j then q else r) * ldaRefinedPoly R (m + 1) j p q r := by
    intro j _
    rw [ldaRefinedPoly_def, Finset.mul_sum]
    have hpred :
        (Finset.univ : Finset (InversionSequence (m + 1))).filter
            (fun ρ ↦ ∃ hn' : 0 < m + 1, lastEntry hn' ρ = j) =
          (Finset.univ : Finset (InversionSequence (m + 1))).filter
            (fun ρ ↦ lastEntry (Nat.succ_pos m) ρ = j) := by
      ext ρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨Nat.succ_pos m, h⟩⟩
    rw [hpred]
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    have hlast : lastEntry (Nat.succ_pos m) ρ = j := (Finset.mem_filter.mp hρ).2
    rw [lastEntry_succ] at hlast
    by_cases hji : j = i
    · have heq : v₀ = (ρ (Fin.last m)).castSucc := by
        ext
        dsimp only [v₀]
        rw [Fin.val_castSucc, lastVal_def] at *
        omega
      have hnlt1 : ¬(v₀ < (ρ (Fin.last m)).castSucc) := by rw [heq]; exact lt_irrefl _
      have hnlt2 : ¬((ρ (Fin.last m)).castSucc < v₀) := by rw [heq]; exact lt_irrefl _
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hji h, levelCount_snoc, descentCount_snoc,
        ascentCount_snoc, ite_eq_left_iff.mpr fun h ↦ absurd heq h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnlt1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnlt2, add_zero, add_zero, pow_succ]
      ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji]
      by_cases hij : i < j
      · have hlt : v₀ < (ρ (Fin.last m)).castSucc := by
          rw [Fin.lt_def, Fin.val_castSucc]
          dsimp only [v₀]
          rw [lastVal_def] at hlast
          omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h, levelCount_snoc, descentCount_snoc,
          ascentCount_snoc, ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt hlt),
          ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (le_of_lt hlt)),
          add_zero, add_zero, pow_succ]
        ring
      · have hgt : (ρ (Fin.last m)).castSucc < v₀ := by
          rw [Fin.lt_def, Fin.val_castSucc]
          dsimp only [v₀]
          rw [lastVal_def] at hlast
          omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij, levelCount_snoc, descentCount_snoc,
          ascentCount_snoc, ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hgt),
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (le_of_lt hgt)),
          ite_eq_left_iff.mpr fun h ↦ absurd hgt h, add_zero, add_zero, pow_succ]
        ring
  rw [hfib, Finset.sum_congr rfl hfiber_val]
  have hsplit : Finset.Icc 1 (m + 1) =
      (Finset.Icc 1 (i - 1) ∪ {i}) ∪ Finset.Icc (i + 1) (m + 1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
    omega
  have hdisj1 : Disjoint (Finset.Icc 1 (i - 1)) {i} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_Icc]
    omega
  have hdisj2 : Disjoint (Finset.Icc 1 (i - 1) ∪ {i}) (Finset.Icc (i + 1) (m + 1)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hj1 hj2
    omega
  rw [hsplit, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
  have hleft :
      (∑ j ∈ Finset.Icc 1 (i - 1),
          (if j = i then p else if i < j then q else r) * ldaRefinedPoly R (m + 1) j p q r) =
        r * ∑ j ∈ Finset.Icc 1 (i - 1), ldaRefinedPoly R (m + 1) j p q r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < i := by have := (Finset.mem_Icc.mp hj).2; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt hjlt),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (le_of_lt hjlt))]
  have hright :
      (∑ j ∈ Finset.Icc (i + 1) (m + 1),
          (if j = i then p else if i < j then q else r) * ldaRefinedPoly R (m + 1) j p q r) =
        q * ∑ j ∈ Finset.Icc (i + 1) (m + 1), ldaRefinedPoly R (m + 1) j p q r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjgt : i < j := by have := (Finset.mem_Icc.mp hj).1; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hjgt),
      ite_eq_left_iff.mpr fun h ↦ absurd hjgt h]
  rw [hleft, hright, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  ring

/-- Small-$n$ evaluation $b_1(y;p,q,r) = y$. -/
theorem ldaPoly_one (R : Type*) [CommRing R] (y p q r : R) :
    ldaPoly R 1 y p q r = y := by
  rw [ldaPoly_def, Finset.Icc_self, Finset.sum_singleton, ldaRefinedPoly_one_one]
  ring

/-- Small-$n$ evaluation $b_2(y;p,q,r) = y p + y^2 r$. -/
theorem ldaPoly_two (R : Type*) [CommRing R] (y p q r : R) :
    ldaPoly R 2 y p q r = y * p + y ^ 2 * r := by
  have hb21 : ldaRefinedPoly R 2 1 p q r = p := by
    rw [ldaRefinedPoly_succ R le_rfl le_rfl le_rfl p q r]
    simp
  have hb22 : ldaRefinedPoly R 2 2 p q r = r := by
    rw [ldaRefinedPoly_succ_self R le_rfl p q r]
    simp
  rw [ldaPoly_def]
  have hIcc : Finset.Icc 1 2 = {1, 2} := rfl
  rw [hIcc, Finset.sum_pair (by decide), hb21, hb22]
  ring

/-- Small-$n$ evaluation $b_3(y;p,q,r) = y(q r + p^2) + 2 y^2 p r + y^3 r(p + r)$. -/
theorem ldaPoly_three (R : Type*) [CommRing R] (y p q r : R) :
    ldaPoly R 3 y p q r = y * (q * r + p ^ 2) + 2 * y ^ 2 * p * r + y ^ 3 * r * (p + r) := by
  have hb21 : ldaRefinedPoly R 2 1 p q r = p := by
    rw [ldaRefinedPoly_succ R le_rfl le_rfl le_rfl p q r]; simp
  have hb22 : ldaRefinedPoly R 2 2 p q r = r := by
    rw [ldaRefinedPoly_succ_self R le_rfl p q r]; simp
  have hb31 : ldaRefinedPoly R 3 1 p q r = q * r + p ^ 2 := by
    rw [ldaRefinedPoly_succ R (by decide) le_rfl (by decide) p q r]
    simp [hb21, hb22]
    ring
  have hb32 : ldaRefinedPoly R 3 2 p q r = 2 * p * r := by
    rw [ldaRefinedPoly_succ R (by decide) (by decide) le_rfl p q r]
    simp [hb21, hb22]
    ring
  have hb33 : ldaRefinedPoly R 3 3 p q r = r * (p + r) := by
    rw [ldaRefinedPoly_succ_self R (by decide) p q r]
    have hsub3 : 3 - 1 = 2 := rfl
    have hIcc2 : Finset.Icc 1 2 = {1, 2} := rfl
    rw [hsub3, hIcc2, Finset.sum_pair (by decide), hb21, hb22]
  rw [ldaPoly_def]
  have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := rfl
  rw [hIcc3, Finset.sum_insert (by decide), Finset.sum_pair (by decide), hb31, hb32, hb33]
  ring

end Recurrences

/-! ### Polynomial recurrence for $b_n(y;p,q,r)$ -/

section PolynomialRecurrence

private lemma one_sub_mul_sum_Icc_pow (R : Type*) [CommRing R] (a b : ℕ) (y : R) :
    (1 - y) * ∑ i ∈ Finset.Icc a b, y ^ i = if a ≤ b then y ^ a - y ^ (b + 1) else 0 := by
  induction b with
  | zero =>
    by_cases ha : a = 0
    · subst ha
      simp only [Finset.Icc_self, Finset.sum_singleton, pow_zero, le_rfl, ↓reduceIte]
      ring
    · have hnotle : ¬(a ≤ 0) := by omega
      have hemp : Finset.Icc a 0 = ∅ := Finset.Icc_eq_empty hnotle
      simp [hemp, hnotle]
  | succ b ih =>
    by_cases hab : a ≤ b
    · have hIcc : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : b + 1 ∉ Finset.Icc a b := by simp
      rw [hIcc, Finset.sum_insert hnotmem, mul_add, ih,
        ite_eq_left_iff.mpr fun h ↦ absurd hab h,
        ite_eq_left_iff.mpr fun h ↦ absurd (by omega : a ≤ b + 1) h]
      ring
    · by_cases haeq : a = b + 1
      · subst haeq
        simp only [Finset.Icc_self, Finset.sum_singleton, le_rfl, ↓reduceIte]
        ring
      · have hnotle : ¬(a ≤ b + 1) := by omega
        have hemp : Finset.Icc a (b + 1) = ∅ := Finset.Icc_eq_empty hnotle
        simp [hemp, hnotle]

/-- Double-sum expansion of $b_{m+1}(y;p,q,r)$ in terms of $b_{m,j}(p,q,r)$ for $m \ge 1$. -/
theorem ldaPoly_succ_eq_sum_steps (R : Type*) [CommRing R] {m : ℕ} (hm : 1 ≤ m) (y p q r : R) :
    ldaPoly R (m + 1) y p q r =
      y ^ (m + 1) * r * ldaPoly R m 1 p q r +
      p * ldaPoly R m y p q r +
      q * ∑ j ∈ Finset.Icc 1 m,
        ldaRefinedPoly R m j p q r * ∑ i ∈ Finset.Icc 1 (j - 1), y ^ i +
      r * ∑ j ∈ Finset.Icc 1 m,
        ldaRefinedPoly R m j p q r * ∑ i ∈ Finset.Icc (j + 1) m, y ^ i := by
  rw [ldaPoly_def]
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp),
    ldaRefinedPoly_succ_self_eq_mul_ldaPoly R (by omega) p q r, Nat.add_sub_cancel]
  have hinner :
      (∑ i ∈ Finset.Icc 1 m, ldaRefinedPoly R (m + 1) i p q r * y ^ i) =
        p * ldaPoly R m y p q r +
        q * ∑ j ∈ Finset.Icc 1 m,
          ldaRefinedPoly R m j p q r * ∑ i ∈ Finset.Icc 1 (j - 1), y ^ i +
        r * ∑ j ∈ Finset.Icc 1 m,
          ldaRefinedPoly R m j p q r * ∑ i ∈ Finset.Icc (j + 1) m, y ^ i := by
    have hterm : ∀ i ∈ Finset.Icc 1 m,
        ldaRefinedPoly R (m + 1) i p q r * y ^ i =
          p * (ldaRefinedPoly R m i p q r * y ^ i) +
          q * (∑ j ∈ Finset.Icc 1 m, if i < j then ldaRefinedPoly R m j p q r * y ^ i else 0) +
          r * (∑ j ∈ Finset.Icc 1 m, if j < i then ldaRefinedPoly R m j p q r * y ^ i else 0) := by
      intro i hi
      obtain ⟨hi1, him⟩ := Finset.mem_Icc.mp hi
      rw [ldaRefinedPoly_succ R (by omega) hi1 him p q r, Nat.add_sub_cancel,
        add_mul, add_mul]
      simp_rw [mul_assoc, Finset.sum_mul]
      have hq :
          (∑ j ∈ Finset.Icc (i + 1) m, ldaRefinedPoly R m j p q r * y ^ i) =
            ∑ j ∈ Finset.Icc 1 m, if i < j then ldaRefinedPoly R m j p q r * y ^ i else 0 := by
        rw [← Finset.sum_filter]
        congr 1
        ext j
        simp only [Finset.mem_Icc, Finset.mem_filter]
        omega
      have hr :
          (∑ j ∈ Finset.Icc 1 (i - 1), ldaRefinedPoly R m j p q r * y ^ i) =
            ∑ j ∈ Finset.Icc 1 m, if j < i then ldaRefinedPoly R m j p q r * y ^ i else 0 := by
        rw [← Finset.sum_filter]
        congr 1
        ext j
        simp only [Finset.mem_Icc, Finset.mem_filter]
        omega
      rw [hq, hr]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← ldaPoly_def]
    congr 1
    · congr 1
      · congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
        rw [Finset.mul_sum, ← Finset.sum_filter]
        congr 1
        ext k
        simp only [Finset.mem_Icc, Finset.mem_filter]
        omega
    · congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
      rw [Finset.mul_sum, ← Finset.sum_filter]
      congr 1
      ext k
      simp only [Finset.mem_Icc, Finset.mem_filter]
      omega
  rw [hinner]
  ring

/-- Cleared-denominator recurrence for $b_n(y;p,q,r)$ over any commutative ring `R` (`2 ≤ n`). -/
theorem one_sub_mul_ldaPoly_succ (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) (y p q r : R) :
    (1 - y) * ldaPoly R n y p q r =
      ((1 - y) * p + y * r - q) * ldaPoly R (n - 1) y p q r +
        y * (q - y ^ n * r) * ldaPoly R (n - 1) 1 p q r := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, ldaPoly_succ_eq_sum_steps R (by omega) y p q r,
    mul_add, mul_add, mul_add]
  have hq :
      (1 - y) * (q * ∑ j ∈ Finset.Icc 1 m,
          ldaRefinedPoly R m j p q r * ∑ i ∈ Finset.Icc 1 (j - 1), y ^ i) =
        q * (y * ldaPoly R m 1 p q r - ldaPoly R m y p q r) := by
    have hsum :
        (1 - y) * ∑ j ∈ Finset.Icc 1 m,
            ldaRefinedPoly R m j p q r * ∑ i ∈ Finset.Icc 1 (j - 1), y ^ i =
          ∑ j ∈ Finset.Icc 1 m, ldaRefinedPoly R m j p q r * (y - y ^ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      obtain ⟨hj1, _⟩ := Finset.mem_Icc.mp hj
      have hmul :
          (1 - y) * (ldaRefinedPoly R m j p q r * ∑ i ∈ Finset.Icc 1 (j - 1), y ^ i) =
            ldaRefinedPoly R m j p q r * ((1 - y) * ∑ i ∈ Finset.Icc 1 (j - 1), y ^ i) := by ring
      rw [hmul, one_sub_mul_sum_Icc_pow]
      by_cases hj2 : 2 ≤ j
      · have hle : 1 ≤ j - 1 := by omega
        have hsucc : j - 1 + 1 = j := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, hsucc, pow_one]
      · have hj_eq : j = 1 := by omega
        subst hj_eq
        simp
    calc (1 - y) * (q * ∑ j ∈ Finset.Icc 1 m,
            ldaRefinedPoly R m j p q r * ∑ i ∈ Finset.Icc 1 (j - 1), y ^ i)
        = q * ((1 - y) * ∑ j ∈ Finset.Icc 1 m,
            ldaRefinedPoly R m j p q r * ∑ i ∈ Finset.Icc 1 (j - 1), y ^ i) := by ring
      _ = q * ∑ j ∈ Finset.Icc 1 m, ldaRefinedPoly R m j p q r * (y - y ^ j) := by rw [hsum]
      _ = q * (y * ldaPoly R m 1 p q r - ldaPoly R m y p q r) := by
          congr 1
          simp_rw [mul_sub, Finset.sum_sub_distrib, ldaPoly_def, one_pow, mul_one, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hr :
      (1 - y) * (r * ∑ j ∈ Finset.Icc 1 m,
          ldaRefinedPoly R m j p q r * ∑ i ∈ Finset.Icc (j + 1) m, y ^ i) =
        r * (y * ldaPoly R m y p q r - y ^ (m + 1) * ldaPoly R m 1 p q r) := by
    have hsum :
        (1 - y) * ∑ j ∈ Finset.Icc 1 m,
            ldaRefinedPoly R m j p q r * ∑ i ∈ Finset.Icc (j + 1) m, y ^ i =
          ∑ j ∈ Finset.Icc 1 m, ldaRefinedPoly R m j p q r * (y ^ (j + 1) - y ^ (m + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      obtain ⟨_, hjm⟩ := Finset.mem_Icc.mp hj
      have hmul :
          (1 - y) * (ldaRefinedPoly R m j p q r * ∑ i ∈ Finset.Icc (j + 1) m, y ^ i) =
            ldaRefinedPoly R m j p q r * ((1 - y) * ∑ i ∈ Finset.Icc (j + 1) m, y ^ i) := by ring
      rw [hmul, one_sub_mul_sum_Icc_pow]
      by_cases hjlt : j + 1 ≤ m
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hjlt h]
      · have hj_eq : j = m := by omega
        subst hj_eq
        simp
    calc (1 - y) * (r * ∑ j ∈ Finset.Icc 1 m,
            ldaRefinedPoly R m j p q r * ∑ i ∈ Finset.Icc (j + 1) m, y ^ i)
        = r * ((1 - y) * ∑ j ∈ Finset.Icc 1 m,
            ldaRefinedPoly R m j p q r * ∑ i ∈ Finset.Icc (j + 1) m, y ^ i) := by ring
      _ = r * ∑ j ∈ Finset.Icc 1 m,
            ldaRefinedPoly R m j p q r * (y ^ (j + 1) - y ^ (m + 1)) := by rw [hsum]
      _ = r * (y * ldaPoly R m y p q r - y ^ (m + 1) * ldaPoly R m 1 p q r) := by
          congr 1
          simp_rw [mul_sub, Finset.sum_sub_distrib, ldaPoly_def, one_pow, mul_one, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [pow_succ']
            ring
          · refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hq, hr]
  ring

/-- Polynomial recurrence for $b_n(y;p,q,r)$ over a field `K` (`2 ≤ n`, `y ≠ 1`). -/
theorem ldaPoly_succ_eq (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) {y : K} (hy : y ≠ 1)
    (p q r : K) :
    ldaPoly K n y p q r =
      (p + (y * r - q) / (1 - y)) * ldaPoly K (n - 1) y p q r +
        y * (q - y ^ n * r) / (1 - y) * ldaPoly K (n - 1) 1 p q r := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  have h := one_sub_mul_ldaPoly_succ K hn y p q r
  calc ldaPoly K n y p q r
      = ((1 - y) * ldaPoly K n y p q r) / (1 - y) := (mul_div_cancel_left₀ _ h1y).symm
    _ = (((1 - y) * p + y * r - q) * ldaPoly K (n - 1) y p q r +
          y * (q - y ^ n * r) * ldaPoly K (n - 1) 1 p q r) / (1 - y) := by rw [h]
    _ = (p + (y * r - q) / (1 - y)) * ldaPoly K (n - 1) y p q r +
          y * (q - y ^ n * r) / (1 - y) * ldaPoly K (n - 1) 1 p q r := by
        field_simp
        ring

end PolynomialRecurrence

/-! ### Totals of levels, descents, and ascents across `InversionSequence n` -/

section Totals

private lemma sum_levelCount_succ_succ (m : ℕ) :
    (∑ ρ : InversionSequence (m + 2), levelCount ρ) =
      (m + 2) * (∑ ρ : InversionSequence (m + 1), levelCount ρ) + (m + 1).factorial := by
  calc (∑ ρ : InversionSequence (m + 2), levelCount ρ)
      = ∑ x : InversionSequence (m + 1) × Fin (m + 2), levelCount (snoc x.1 x.2) := by
        refine Fintype.sum_equiv (snocEquiv (m + 1)) _ _ fun ρ ↦ ?_
        simp only [snocEquiv_apply, snoc_init_lastVal]
    _ = ∑ ρ : InversionSequence (m + 1), ∑ v : Fin (m + 2),
          (levelCount ρ + if v = (ρ (Fin.last m)).castSucc then 1 else 0) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        rw [levelCount_snoc]
    _ = ∑ ρ : InversionSequence (m + 1), ((m + 2) * levelCount ρ + 1) := by
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, Finset.sum_ite_eq']
        simp
    _ = (m + 2) * (∑ ρ : InversionSequence (m + 1), levelCount ρ) + (m + 1).factorial := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          InversionSequence.card (m + 1), smul_eq_mul, mul_one]

/-- Total number of levels across all `ρ : InversionSequence n` (`1 ≤ n`) equals
$n! (H_n - 1)$. -/
theorem totalLevelCount_eq {n : ℕ} (hn : 1 ≤ n) :
    (∑ ρ : InversionSequence n, (levelCount ρ : ℚ)) =
      (n.factorial : ℚ) * (harmonic n - 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hrec :
        (∑ ρ : InversionSequence (k + 2), (levelCount ρ : ℚ)) =
          ((k : ℚ) + 2) * (∑ ρ : InversionSequence (k + 1), (levelCount ρ : ℚ)) +
            ((k + 1).factorial : ℚ) := by
      exact_mod_cast sum_levelCount_succ_succ k
    have hharm : harmonic (k + 1 + 1) = harmonic (k + 1) + ((k : ℚ) + 2)⁻¹ := by
      rw [harmonic_succ]
      congr 1
      push_cast
      ring
    have hfact : ((k + 1 + 1).factorial : ℚ) = ((k : ℚ) + 2) * ((k + 1).factorial : ℚ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hrec, ih, hharm, hfact]
    have hk_ne : ((k : ℚ) + 2) ≠ 0 := by positivity
    field_simp
    ring

/-- Total number of ascents across all `ρ : InversionSequence n` (`1 ≤ n`) equals
$\frac{n - 1}{2} n!$. -/
theorem totalAscentCount_eq {n : ℕ} (hn : 1 ≤ n) :
    (∑ ρ : InversionSequence n, (ascentCount ρ : ℚ)) =
      ((n - 1 : ℚ) / 2) * (n.factorial : ℚ) := by
  have hrev :
      (∑ ρ : InversionSequence n, ascentCount ρ) =
        ∑ ρ : InversionSequence n, (levelCount ρ + descentCount ρ) := by
    calc (∑ ρ : InversionSequence n, ascentCount ρ)
        = ∑ ρ : InversionSequence n, ascentCount (revComplement n ρ) := by
          refine Fintype.sum_equiv (revComplement n) _ _ fun ρ ↦ ?_
          rw [revComplement_involutive]
      _ = ∑ ρ : InversionSequence n, (levelCount ρ + descentCount ρ) := by
          refine Finset.sum_congr rfl fun ρ _ ↦ ascentCount_revComplement ρ
  have htot :
      (∑ ρ : InversionSequence n, (levelCount ρ + descentCount ρ + ascentCount ρ)) =
        n.factorial * (n - 1) := by
    simp_rw [levelCount_add_descentCount_add_ascentCount hn]
    rw [Finset.sum_const, Finset.card_univ, InversionSequence.card n, smul_eq_mul]
  have hnat : 2 * (∑ ρ : InversionSequence n, ascentCount ρ) = n.factorial * (n - 1) := by
    have hsplit :
        (∑ ρ : InversionSequence n, (levelCount ρ + descentCount ρ + ascentCount ρ)) =
          (∑ ρ : InversionSequence n, (levelCount ρ + descentCount ρ)) +
            ∑ ρ : InversionSequence n, ascentCount ρ :=
      Finset.sum_add_distrib
    omega
  have hrat :
      2 * (∑ ρ : InversionSequence n, (ascentCount ρ : ℚ)) =
        (n.factorial : ℚ) * ((n : ℚ) - 1) := by
    have hcast :
        (2 : ℚ) * (∑ ρ : InversionSequence n, (ascentCount ρ : ℚ)) =
          (n.factorial : ℚ) * (((n - 1 : ℕ) : ℚ)) := by
      exact_mod_cast hnat
    rwa [Nat.cast_sub hn, Nat.cast_one] at hcast
  linarith

/-- Total number of descents across all `ρ : InversionSequence n` (`1 ≤ n`) equals
$\frac{1}{2}(n + 1)! - n! H_n$. -/
theorem totalDescentCount_eq {n : ℕ} (hn : 1 ≤ n) :
    (∑ ρ : InversionSequence n, (descentCount ρ : ℚ)) =
      ((n + 1).factorial : ℚ) / 2 - (n.factorial : ℚ) * harmonic n := by
  have htot :
      (∑ ρ : InversionSequence n, (levelCount ρ : ℚ)) +
        (∑ ρ : InversionSequence n, (descentCount ρ : ℚ)) +
        (∑ ρ : InversionSequence n, (ascentCount ρ : ℚ)) =
      (n.factorial : ℚ) * ((n : ℚ) - 1) := by
    have hnat :
        (∑ ρ : InversionSequence n, (levelCount ρ + descentCount ρ + ascentCount ρ)) =
          n.factorial * (n - 1) := by
      simp_rw [levelCount_add_descentCount_add_ascentCount hn]
      rw [Finset.sum_const, Finset.card_univ, InversionSequence.card n, smul_eq_mul]
    have hcast :
        (∑ ρ : InversionSequence n, ((levelCount ρ : ℚ) + (descentCount ρ : ℚ) +
          (ascentCount ρ : ℚ))) = (n.factorial : ℚ) * (((n - 1 : ℕ) : ℚ)) := by
      exact_mod_cast hnat
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Nat.cast_sub hn, Nat.cast_one] at hcast
    exact hcast
  rw [totalLevelCount_eq hn, totalAscentCount_eq hn] at htot
  rw [Nat.factorial_succ]
  push_cast at htot ⊢
  linarith

end Totals

/-! ### Sign balance for the level statistic -/

section SignBalance

private lemma sum_Icc_split_at (R : Type*) [AddCommMonoid R] {j m : ℕ}
    (hj1 : 1 ≤ j) (hjm : j ≤ m) (f : ℕ → R) :
    (∑ i ∈ Finset.Icc 1 (j - 1), f i) + f j + (∑ i ∈ Finset.Icc (j + 1) m, f i) =
      ∑ i ∈ Finset.Icc 1 m, f i := by
  have hsplit : Finset.Icc 1 m =
      (Finset.Icc 1 (j - 1) ∪ {j}) ∪ Finset.Icc (j + 1) m := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
    omega
  have hdisj1 : Disjoint (Finset.Icc 1 (j - 1)) {j} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_Icc]
    omega
  have hdisj2 : Disjoint (Finset.Icc 1 (j - 1) ∪ {j}) (Finset.Icc (j + 1) m) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hi1 hi2
    omega
  rw [hsplit, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]

/-- Sign balance identity $b_n(y;-t,t,t) = (-1)^n 2^{n-2} t^{n-1} (y - 1) y$ for $n \ge 2$. -/
theorem ldaPoly_sign_balance (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) (y t : R) :
    ldaPoly R n y (-t) t t = (-1 : R) ^ n * (2 : R) ^ (n - 2) * t ^ (n - 1) * (y - 1) * y := by
  induction n, hn using Nat.le_induction generalizing y with
  | base =>
    rw [ldaPoly_two]
    norm_num
    ring
  | succ m hm ih =>
    have ih1 : ldaPoly R m 1 (-t) t t = 0 := by
      rw [ih 1]
      ring
    have hstep : ldaPoly R (m + 1) y (-t) t t = -2 * t * ldaPoly R m y (-t) t t := by
      rw [ldaPoly_succ_eq_sum_steps R (by omega) y (-t) t t, ih1, mul_zero, zero_add]
      have hcomb :
          (-t) * ldaPoly R m y (-t) t t +
            t * ∑ j ∈ Finset.Icc 1 m,
              ldaRefinedPoly R m j (-t) t t * ∑ i ∈ Finset.Icc 1 (j - 1), y ^ i +
            t * ∑ j ∈ Finset.Icc 1 m,
              ldaRefinedPoly R m j (-t) t t * ∑ i ∈ Finset.Icc (j + 1) m, y ^ i =
          t * ∑ j ∈ Finset.Icc 1 m,
            ldaRefinedPoly R m j (-t) t t *
              ((∑ i ∈ Finset.Icc 1 m, y ^ i) - 2 * y ^ j) := by
        rw [ldaPoly_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
        have hrow := sum_Icc_split_at R hj1 hjm (fun i ↦ y ^ i)
        calc (-t) * (ldaRefinedPoly R m j (-t) t t * y ^ j) +
              t * (ldaRefinedPoly R m j (-t) t t * ∑ i ∈ Finset.Icc 1 (j - 1), y ^ i) +
              t * (ldaRefinedPoly R m j (-t) t t * ∑ i ∈ Finset.Icc (j + 1) m, y ^ i)
            = t * (ldaRefinedPoly R m j (-t) t t *
                ((∑ i ∈ Finset.Icc 1 (j - 1), y ^ i) + y ^ j +
                  (∑ i ∈ Finset.Icc (j + 1) m, y ^ i) - 2 * y ^ j)) := by ring
          _ = t * (ldaRefinedPoly R m j (-t) t t *
                ((∑ i ∈ Finset.Icc 1 m, y ^ i) - 2 * y ^ j)) := by rw [hrow]
      have hsum1 : (∑ j ∈ Finset.Icc 1 m, ldaRefinedPoly R m j (-t) t t) =
          ldaPoly R m 1 (-t) t t := by
        rw [ldaPoly_def]
        simp only [one_pow, mul_one]
      have hsumy :
          (∑ j ∈ Finset.Icc 1 m, ldaRefinedPoly R m j (-t) t t * (2 * y ^ j)) =
            2 * ldaPoly R m y (-t) t t := by
        rw [ldaPoly_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hcomb]
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, ih1, hsumy]
      ring
    rw [hstep, ih y]
    have hm1 : m + 1 - 2 = (m - 2) + 1 := by omega
    have hm2 : m + 1 - 1 = (m - 1) + 1 := by omega
    rw [pow_succ (-1 : R) m, hm1, pow_succ (2 : R) (m - 2), hm2, pow_succ t (m - 1)]
    ring

/-- The level statistic on `InversionSequence n` is sign-balanced for all $n \ge 2$:
$b_n(1;-t,t,t) = 0$. -/
theorem ldaPoly_one_sign_balance (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) (t : R) :
    ldaPoly R n 1 (-t) t t = 0 := by
  rw [ldaPoly_sign_balance R hn 1 t]
  ring

end SignBalance

/-! ### Three-term recurrence for $b_{n,i}(p,q,r)$ -/

section ThreeTermRecurrence

/-- Boundary recurrence $b_{n,1} = (p - q) b_{n-1,1} + q b_{n-1}(1)$ for $n \ge 2$. -/
theorem ldaRefinedPoly_succ_one (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) (p q r : R) :
    ldaRefinedPoly R n 1 p q r =
      (p - q) * ldaRefinedPoly R (n - 1) 1 p q r + q * ldaPoly R (n - 1) 1 p q r := by
  rw [ldaRefinedPoly_succ R hn le_rfl (by omega) p q r]
  have hemp : Finset.Icc 1 (1 - 1) = ∅ := Finset.Icc_eq_empty (by omega)
  have hsplit : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hsum :
      ldaRefinedPoly R (n - 1) 1 p q r +
          ∑ j ∈ Finset.Icc 2 (n - 1), ldaRefinedPoly R (n - 1) j p q r =
        ldaPoly R (n - 1) 1 p q r := by
    rw [ldaPoly_def]
    simp only [one_pow, mul_one]
    rw [hsplit, Finset.sum_insert (by simp)]
  rw [hemp, Finset.sum_empty, ← hsum]
  ring

/-- Three-term recurrence $b_{n,i} = b_{n,i-1} + (p - q) b_{n-1,i} + (r - p) b_{n-1,i-1}$
for $n \ge 3$ and $2 \le i \le n - 1$. -/
theorem ldaRefinedPoly_three_term (R : Type*) [CommRing R] {n i : ℕ}
    (hn : 3 ≤ n) (hi2 : 2 ≤ i) (hin : i ≤ n - 1) (p q r : R) :
    ldaRefinedPoly R n i p q r =
      ldaRefinedPoly R n (i - 1) p q r +
      (p - q) * ldaRefinedPoly R (n - 1) i p q r +
      (r - p) * ldaRefinedPoly R (n - 1) (i - 1) p q r := by
  have hi1_prev : 1 ≤ i - 1 := by omega
  have hin_prev : i - 1 ≤ n - 1 := by omega
  conv_lhs => rw [ldaRefinedPoly_succ R (by omega) (by omega) hin p q r]
  conv_rhs => rw [ldaRefinedPoly_succ R (by omega) hi1_prev hin_prev p q r]
  have hq_split :
      (∑ j ∈ Finset.Icc (i - 1 + 1) (n - 1), ldaRefinedPoly R (n - 1) j p q r) =
        ldaRefinedPoly R (n - 1) i p q r +
          ∑ j ∈ Finset.Icc (i + 1) (n - 1), ldaRefinedPoly R (n - 1) j p q r := by
    have hIcc : Finset.Icc (i - 1 + 1) (n - 1) = insert i (Finset.Icc (i + 1) (n - 1)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
  have hr_split :
      (∑ j ∈ Finset.Icc 1 (i - 1), ldaRefinedPoly R (n - 1) j p q r) =
        (∑ j ∈ Finset.Icc 1 (i - 1 - 1), ldaRefinedPoly R (n - 1) j p q r) +
          ldaRefinedPoly R (n - 1) (i - 1) p q r := by
    have hIcc : Finset.Icc 1 (i - 1) = insert (i - 1) (Finset.Icc 1 (i - 1 - 1)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : i - 1 ∉ Finset.Icc 1 (i - 1 - 1) := by
      rw [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnotmem, add_comm]
  rw [hq_split, hr_split]
  ring

end ThreeTermRecurrence

end Papers.arxiv_2203_07532
