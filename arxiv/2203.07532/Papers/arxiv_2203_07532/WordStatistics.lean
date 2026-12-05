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

public import PaperLib.Combinatorics.Enumerative.Twelvefold
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2203_07532.PermInversion

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Word Statistics, Complement Involution, and Permutation Cycle Totals

This module develops the word statistics (`levelCount`, `descentCount`, `ascentCount`), the
coordinatewise complement involution (`revComplement`), and the total cycle count in
$\mathfrak{S}_n$ used in Section 3 of Mansour and Shattuck (`arXiv:2203.07532`).

## Main declarations

- `Papers.«arxiv-2203.07532».levelCount`, `Papers.«arxiv-2203.07532».descentCount`,
  `Papers.«arxiv-2203.07532».ascentCount`,
  `Papers.«arxiv-2203.07532».levelCount_add_descentCount_add_ascentCount`:
  level, descent, and ascent counts on `Combinatorics.InversionSequence n` and total-step partition.
- `Papers.«arxiv-2203.07532».levelCount_snoc`, `Papers.«arxiv-2203.07532».descentCount_snoc`,
  `Papers.«arxiv-2203.07532».ascentCount_snoc`:
  exact `snoc` recurrences for levels, descents, and ascents.
- `Papers.«arxiv-2203.07532».revComplement`, `Papers.«arxiv-2203.07532».ascentCount_revComplement`,
  `Papers.«arxiv-2203.07532».levelCount_add_descentCount_revComplement`:
  coordinatewise complement involution sending $\rho_i \mapsto i + 1 - \rho_i$ and exchanging
  ascents with levels plus descents.
- `Papers.«arxiv-2203.07532».sum_orbitCount_perm_eq_factorial_mul_harmonic`:
  total number of cycles across `Equiv.Perm (Fin n)` equals $n!\, H_n$.

## Source correspondence

Source file: `main.tex` (`arXiv:2203.07532`):
- Section 3 (p. 5, preliminaries to `\label{ldalem}`; p. 7, proof of `\label{gth2}` and
  combinatorial proof of `\label{totals}` citing `[BQ, Theorem 12]`):
  `levelCount`, `descentCount`, `ascentCount`, `revComplement`, and
  `sum_orbitCount_perm_eq_factorial_mul_harmonic`.
-/

@[expose] public section

namespace Papers.arxiv_2203_07532

open Combinatorics Polynomial

/-! ### Word statistics (`levelCount`, `descentCount`, `ascentCount`) -/

section WordStatistics

variable {n : ℕ}

/-- Number of **levels** of an inversion sequence `ρ : InversionSequence n`, i.e., indices
`i` ($0 \le i < n - 1$) where consecutive entries satisfy $\rho_i = \rho_{i+1}$ (Section 3,
line 288). -/
def levelCount : ∀ {n : ℕ}, InversionSequence n → ℕ
  | 0, _ => 0
  | m + 1, ρ =>
      (Finset.univ.filter fun i : Fin m ↦ (ρ i.castSucc : ℕ) = (ρ i.succ : ℕ)).card

/-- Number of **descents** of an inversion sequence `ρ : InversionSequence n`, i.e., indices
`i` ($0 \le i < n - 1$) where consecutive entries satisfy $\rho_{i+1} < \rho_i$ (Section 3,
line 288). -/
def descentCount : ∀ {n : ℕ}, InversionSequence n → ℕ
  | 0, _ => 0
  | m + 1, ρ =>
      (Finset.univ.filter fun i : Fin m ↦ (ρ i.succ : ℕ) < (ρ i.castSucc : ℕ)).card

/-- Number of **ascents** of an inversion sequence `ρ : InversionSequence n`, i.e., indices
`i` ($0 \le i < n - 1$) where consecutive entries satisfy $\rho_i < \rho_{i+1}$ (Section 3,
line 288). -/
def ascentCount : ∀ {n : ℕ}, InversionSequence n → ℕ
  | 0, _ => 0
  | m + 1, ρ =>
      (Finset.univ.filter fun i : Fin m ↦ (ρ i.castSucc : ℕ) < (ρ i.succ : ℕ)).card

/-- Definitional unfolding of `levelCount` on `InversionSequence (m + 1)`. -/
theorem levelCount_succ_def {m : ℕ} (ρ : InversionSequence (m + 1)) :
    levelCount ρ =
      (Finset.univ.filter fun i : Fin m ↦ (ρ i.castSucc : ℕ) = (ρ i.succ : ℕ)).card := rfl

/-- Definitional unfolding of `descentCount` on `InversionSequence (m + 1)`. -/
theorem descentCount_succ_def {m : ℕ} (ρ : InversionSequence (m + 1)) :
    descentCount ρ =
      (Finset.univ.filter fun i : Fin m ↦ (ρ i.succ : ℕ) < (ρ i.castSucc : ℕ)).card := rfl

/-- Definitional unfolding of `ascentCount` on `InversionSequence (m + 1)`. -/
theorem ascentCount_succ_def {m : ℕ} (ρ : InversionSequence (m + 1)) :
    ascentCount ρ =
      (Finset.univ.filter fun i : Fin m ↦ (ρ i.castSucc : ℕ) < (ρ i.succ : ℕ)).card := rfl

/-- Equivalent characterization of `levelCount` in terms of 1-based `entry` values. -/
theorem levelCount_succ_eq_entry {m : ℕ} (ρ : InversionSequence (m + 1)) :
    levelCount ρ =
      (Finset.univ.filter fun i : Fin m ↦ entry ρ i.castSucc = entry ρ i.succ).card := by
  simp_rw [levelCount_succ_def, entry_eq_entry_iff]

/-- Equivalent characterization of `descentCount` in terms of 1-based `entry` values. -/
theorem descentCount_succ_eq_entry {m : ℕ} (ρ : InversionSequence (m + 1)) :
    descentCount ρ =
      (Finset.univ.filter fun i : Fin m ↦ entry ρ i.succ < entry ρ i.castSucc).card := by
  simp_rw [descentCount_succ_def, entry_lt_entry_iff]

/-- Equivalent characterization of `ascentCount` in terms of 1-based `entry` values. -/
theorem ascentCount_succ_eq_entry {m : ℕ} (ρ : InversionSequence (m + 1)) :
    ascentCount ρ =
      (Finset.univ.filter fun i : Fin m ↦ entry ρ i.castSucc < entry ρ i.succ).card := by
  simp_rw [ascentCount_succ_def, entry_lt_entry_iff]

@[simp, grind =]
theorem levelCount_zero (ρ : InversionSequence 0) : levelCount ρ = 0 := rfl

@[simp, grind =]
theorem descentCount_zero (ρ : InversionSequence 0) : descentCount ρ = 0 := rfl

@[simp, grind =]
theorem ascentCount_zero (ρ : InversionSequence 0) : ascentCount ρ = 0 := rfl

@[simp, grind =]
theorem levelCount_one (ρ : InversionSequence 1) : levelCount ρ = 0 := by
  simp [levelCount_succ_def]

@[simp, grind =]
theorem descentCount_one (ρ : InversionSequence 1) : descentCount ρ = 0 := by
  simp [descentCount_succ_def]

@[simp, grind =]
theorem ascentCount_one (ρ : InversionSequence 1) : ascentCount ρ = 0 := by
  simp [ascentCount_succ_def]

/-- Every non-terminal position in a nonempty inversion sequence `ρ : InversionSequence n`
($n \ge 1$) is uniquely a level, a descent, or an ascent, so
`levelCount ρ + descentCount ρ + ascentCount ρ = n - 1`. -/
theorem levelCount_add_descentCount_add_ascentCount {n : ℕ} (hn : 1 ≤ n)
    (ρ : InversionSequence n) :
    levelCount ρ + descentCount ρ + ascentCount ρ = n - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [levelCount_succ_def, descentCount_succ_def, ascentCount_succ_def, Nat.add_sub_cancel]
  let L : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ (ρ i.castSucc : ℕ) = (ρ i.succ : ℕ)
  let D : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ (ρ i.succ : ℕ) < (ρ i.castSucc : ℕ)
  let A : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ (ρ i.castSucc : ℕ) < (ρ i.succ : ℕ)
  have hLD : Disjoint L D := Finset.disjoint_filter.mpr fun i _ h₁ h₂ ↦ by omega
  have hLDA : Disjoint (L ∪ D) A := Finset.disjoint_left.mpr fun i hi hA ↦ by
    rcases Finset.mem_union.mp hi with hL | hD
    · have h₁ := (Finset.mem_filter.mp hL).2; have h₂ := (Finset.mem_filter.mp hA).2; omega
    · have h₁ := (Finset.mem_filter.mp hD).2; have h₂ := (Finset.mem_filter.mp hA).2; omega
  have hunion : (L ∪ D) ∪ A = Finset.univ := by
    ext i
    simp only [L, D, A, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  calc L.card + D.card + A.card
      = (L ∪ D).card + A.card := by rw [Finset.card_union_of_disjoint hLD]
    _ = ((L ∪ D) ∪ A).card := (Finset.card_union_of_disjoint hLDA).symm
    _ = m := by rw [hunion, Finset.card_univ, Fintype.card_fin]

private lemma card_step_snoc {m : ℕ} (R : ℕ → ℕ → Prop) [DecidableRel R]
    (ρ : InversionSequence (m + 1)) (v : Fin (m + 2)) :
    (Finset.univ.filter fun i : Fin (m + 1) ↦
        R ((snoc ρ v) i.castSucc : ℕ) ((snoc ρ v) i.succ : ℕ)).card =
      (Finset.univ.filter fun j : Fin m ↦ R (ρ j.castSucc : ℕ) (ρ j.succ : ℕ)).card +
        if R (ρ (Fin.last m) : ℕ) (v : ℕ) then 1 else 0 := by
  rw [Finset.card_filter, Fin.sum_univ_castSucc, Finset.card_filter]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsucc : j.castSucc.succ = j.succ.castSucc := (Fin.castSucc_succ j).symm
    rw [snoc_castSucc, hsucc, snoc_castSucc]
  · rw [snoc_castSucc, Fin.succ_last, snoc_last]

/-- `snoc` recurrence for `levelCount` on `InversionSequence (m + 1)`: appending `v : Fin (m + 2)`
increments `levelCount` by `1` when `v = (ρ (Fin.last m)).castSucc` and by `0` otherwise. -/
@[simp, grind =]
theorem levelCount_snoc {m : ℕ} (ρ : InversionSequence (m + 1)) (v : Fin (m + 2)) :
    levelCount (snoc ρ v) =
      levelCount ρ + if v = (ρ (Fin.last m)).castSucc then 1 else 0 := by
  rw [levelCount_succ_def, levelCount_succ_def, card_step_snoc Eq ρ v]
  congr 1
  exact if_congr (by rw [Fin.ext_iff, Fin.val_castSucc, eq_comm]) rfl rfl

/-- `snoc` recurrence for `descentCount` on `InversionSequence (m + 1)`: appending `v : Fin (m + 2)`
increments `descentCount` by `1` when `v < (ρ (Fin.last m)).castSucc` and by `0` otherwise. -/
@[simp, grind =]
theorem descentCount_snoc {m : ℕ} (ρ : InversionSequence (m + 1)) (v : Fin (m + 2)) :
    descentCount (snoc ρ v) =
      descentCount ρ + if v < (ρ (Fin.last m)).castSucc then 1 else 0 := by
  rw [descentCount_succ_def, descentCount_succ_def, card_step_snoc (fun a b ↦ b < a) ρ v]
  exact congrArg (descentCount ρ + ·) (if_congr (by rw [Fin.lt_def, Fin.val_castSucc]) rfl rfl)

/-- `snoc` recurrence for `ascentCount` on `InversionSequence (m + 1)`: appending `v : Fin (m + 2)`
increments `ascentCount` by `1` when `(ρ (Fin.last m)).castSucc < v` and by `0` otherwise. -/
@[simp, grind =]
theorem ascentCount_snoc {m : ℕ} (ρ : InversionSequence (m + 1)) (v : Fin (m + 2)) :
    ascentCount (snoc ρ v) =
      ascentCount ρ + if (ρ (Fin.last m)).castSucc < v then 1 else 0 := by
  rw [ascentCount_succ_def, ascentCount_succ_def, card_step_snoc (· < ·) ρ v]
  exact congrArg (ascentCount ρ + ·) (if_congr (by rw [Fin.lt_def, Fin.val_castSucc]) rfl rfl)

/-! ### Coordinatewise complement involution `revComplement` -/

/-- The coordinatewise complement involution $\rho \mapsto \rho'$ on `InversionSequence n` sending
each coordinate `ρ i : Fin ((i : ℕ) + 1)` to `(ρ i).rev` (in 1-based indexing with $1 \le j \le n$,
$\rho'_j = j + 1 - \rho_j$; Mansour--Shattuck Section 3, line 399). -/
def revComplement (n : ℕ) : InversionSequence n ≃ InversionSequence n where
  toFun ρ i := (ρ i).rev
  invFun ρ i := (ρ i).rev
  left_inv ρ := funext fun i ↦ Fin.rev_rev (ρ i)
  right_inv ρ := funext fun i ↦ Fin.rev_rev (ρ i)

/-- Definitional unfolding of `revComplement`. -/
theorem revComplement_def (n : ℕ) (ρ : InversionSequence n) (i : Fin n) :
    revComplement n ρ i = (ρ i).rev := rfl

@[simp, grind =]
theorem revComplement_apply (n : ℕ) (ρ : InversionSequence n) (i : Fin n) :
    revComplement n ρ i = (ρ i).rev := rfl

@[simp, grind =]
theorem revComplement_symm (n : ℕ) :
    (revComplement n).symm = revComplement n := rfl

@[simp, grind =]
theorem revComplement_involutive (n : ℕ) (ρ : InversionSequence n) :
    revComplement n (revComplement n ρ) = ρ :=
  (revComplement n).left_inv ρ

/-- 0-based coordinate value of `revComplement n ρ`. -/
theorem val_revComplement (ρ : InversionSequence n) (i : Fin n) :
    ((revComplement n ρ) i : ℕ) = (i : ℕ) - (ρ i : ℕ) := by
  rw [revComplement_apply, Fin.val_rev]
  omega

/-- 1-based entry formula for `revComplement n ρ`: at 0-based index `i : Fin n` (corresponding to
the paper's 1-based position $j = (i : \mathbb{N}) + 1$), the complemented entry is
$j + 1 - \rho_j = (i : \mathbb{N}) + 2 - \mathrm{entry}\,\rho\,i$ (Section 3, line 399). -/
theorem entry_revComplement (ρ : InversionSequence n) (i : Fin n) :
    entry (revComplement n ρ) i = (i : ℕ) + 2 - entry ρ i := by
  have hle := InversionSequence.val_le_coe ρ i
  rw [entry_def, val_revComplement, entry_def]
  omega

/-- Interaction of `revComplement` with `snoc`: complementing `snoc ρ v` equals appending `v.rev`
to `revComplement n ρ`. -/
@[simp, grind =]
theorem revComplement_snoc (ρ : InversionSequence n) (v : Fin (n + 1)) :
    revComplement (n + 1) (snoc ρ v) = snoc (revComplement n ρ) v.rev := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

/-- **Mansour--Shattuck ascent/level-descent duality** (Section 3, line 399): under the complement
involution `revComplement n`, the number of ascents of `revComplement n ρ` equals the sum of the
number of levels and descents of `ρ`. -/
@[simp, grind =]
theorem ascentCount_revComplement (ρ : InversionSequence n) :
    ascentCount (revComplement n ρ) = levelCount ρ + descentCount ρ := by
  cases n with
  | zero => rfl
  | succ m =>
    rw [ascentCount_succ_def, levelCount_succ_def, descentCount_succ_def]
    let L : Finset (Fin m) :=
      Finset.univ.filter fun i : Fin m ↦ (ρ i.castSucc : ℕ) = (ρ i.succ : ℕ)
    let D : Finset (Fin m) :=
      Finset.univ.filter fun i : Fin m ↦ (ρ i.succ : ℕ) < (ρ i.castSucc : ℕ)
    have hdisj : Disjoint L D := Finset.disjoint_filter.mpr fun i _ h₁ h₂ ↦ by omega
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext i
    simp only [L, D, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and,
      val_revComplement, Fin.val_castSucc, Fin.val_succ]
    have h₁ : (ρ i.castSucc : ℕ) ≤ (i : ℕ) :=
      (InversionSequence.val_le_coe ρ i.castSucc).trans_eq (Fin.val_castSucc i)
    have h₂ : (ρ i.succ : ℕ) ≤ (i : ℕ) + 1 :=
      (InversionSequence.val_le_coe ρ i.succ).trans_eq (Fin.val_succ i)
    omega

/-- Dual form of `ascentCount_revComplement`: the sum of levels and descents of `revComplement n ρ`
equals the number of ascents of `ρ`. -/
@[simp, grind =]
theorem levelCount_add_descentCount_revComplement (ρ : InversionSequence n) :
    levelCount (revComplement n ρ) + descentCount (revComplement n ρ) = ascentCount ρ := by
  have h := ascentCount_revComplement (revComplement n ρ)
  rw [revComplement_involutive] at h
  exact h.symm

end WordStatistics

/-! ### Total number of cycles in $\mathfrak{S}_n$ (`[BQ, Theorem 12]`) -/

/-- **Total number of cycles in $\mathfrak{S}_n$** (`[BQ, Theorem 12]`, cited in Section 3,
line 412 of Mansour--Shattuck): the sum of the number of disjoint cycles `TauCeti.orbitCount σ`
over all permutations `σ : Equiv.Perm (Fin n)` equals `n! * harmonic n` in `ℚ`. -/
theorem sum_orbitCount_perm_eq_factorial_mul_harmonic (n : ℕ) :
    (∑ σ : Equiv.Perm (Fin n), (TauCeti.orbitCount σ : ℚ)) =
      (n.factorial : ℚ) * harmonic n := by
  have hderiv_sum :
      (Polynomial.derivative
          (∑ σ : Equiv.Perm (Fin n),
            (Polynomial.X : Polynomial ℚ) ^ TauCeti.orbitCount σ)).eval 1 =
        ∑ σ : Equiv.Perm (Fin n), (TauCeti.orbitCount σ : ℚ) := by
    rw [map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Polynomial.derivative_X_pow]
  have hpoc_eval : ∀ k : ℕ, (ascPochhammer ℚ k).eval 1 = (k.factorial : ℚ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast, ih, Nat.factorial_succ]
      push_cast
      ring
  have hpoc_deriv : ∀ k : ℕ,
      (Polynomial.derivative (ascPochhammer ℚ k)).eval 1 =
        (k.factorial : ℚ) * harmonic k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hderiv_lin :
          Polynomial.derivative ((Polynomial.X : Polynomial ℚ) + (k : Polynomial ℚ)) = 1 := by
        rw [map_add, Polynomial.derivative_X, Polynomial.derivative_natCast, add_zero]
      rw [ascPochhammer_succ_right, Polynomial.derivative_mul, hderiv_lin, mul_one,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast, ih, hpoc_eval k, harmonic_succ, Nat.factorial_succ]
      push_cast
      have hk_ne : ((k : ℚ) + 1) ≠ 0 := by positivity
      calc (k.factorial : ℚ) * harmonic k * (1 + (k : ℚ)) + (k.factorial : ℚ)
          = ((k : ℚ) + 1) * (k.factorial : ℚ) * harmonic k +
              (((k : ℚ) + 1) * ((k : ℚ) + 1)⁻¹) * (k.factorial : ℚ) := by
            rw [mul_inv_cancel₀ hk_ne]
            ring
        _ = ((k : ℚ) + 1) * (k.factorial : ℚ) * (harmonic k + ((k : ℚ) + 1)⁻¹) := by ring
  have hpoly := Equiv.Perm.sum_X_pow_orbitCount (α := Fin n) ℚ
  rw [Fintype.card_fin] at hpoly
  rw [← hderiv_sum, hpoly, hpoc_deriv]

end Papers.arxiv_2203_07532
