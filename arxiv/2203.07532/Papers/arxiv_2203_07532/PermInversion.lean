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

public import PaperLib.Combinatorics.ParkingFunction.InversionSequence
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.PNat.Defs
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Inversion Sequences, `snoc` Decompositions, and Stanley's Inversion Table

This module develops the foundational representation of 1-based inversion sequences and Stanley's
inversion-table bijection from Section 1 of Mansour and Shattuck (`arXiv:2203.07532`):

1. **1-based entries and `snoc` decompositions** on `Combinatorics.InversionSequence n`:
   the positive-integer entry `entry` ($\rho_i \in \{1, \dots, i\}$), positive wrapper `entryPos`,
   right-extension constructor `snoc` with equivalence `snocEquiv`, and terminal-column statistic
   `lastEntry`.
2. **Stanley's inversion-table bijection**: `inversionTable` mapping a permutation
   $\sigma \in \mathfrak{S}_n$ to the sequence whose $i$-th coordinate counts letters $j < i$
   appearing to the right of $i$ in $\sigma$, its injectivity `inversionTable_injective`, the
   bundled equivalence `inversionTableEquiv`, and verification of the Figure 1 benchmark
   permutation $\pi = 524613 \in \mathfrak{S}_6$ (`fig1Perm`).

## Main declarations

- `Papers.«arxiv-2203.07532».entry`, `Papers.«arxiv-2203.07532».entryPos`:
  1-based positive-integer view of an inversion sequence.
- `Papers.«arxiv-2203.07532».snoc`, `Papers.«arxiv-2203.07532».init`,
  `Papers.«arxiv-2203.07532».lastVal`, `Papers.«arxiv-2203.07532».snocEquiv`,
  `Papers.«arxiv-2203.07532».lastEntry`:
  appending and peeling the final coordinate of an inversion sequence.
- `Papers.«arxiv-2203.07532».inversionTable`, `Papers.«arxiv-2203.07532».inversionTable_injective`,
  `Papers.«arxiv-2203.07532».inversionTableEquiv`, `Papers.«arxiv-2203.07532».fig1Perm`,
  `Papers.«arxiv-2203.07532».inversionTable_fig1Perm_val`,
  `Papers.«arxiv-2203.07532».inversionTable_fig1Perm_entry`:
  Stanley's inversion-table bijection $\mathfrak{S}_n \simeq \Delta_n$ and Figure 1 verification.

## Source correspondence

Source file: `main.tex` (`arXiv:2203.07532`):
- Section 1 (pp. 1--2, Figure `\label{figaa}`): 1-based inversion sequences $I_n$, Stanley's
  inversion-table bijection (`inversionTableEquiv`), and Figure 1 example $\pi = 524613$
  (`fig1Perm`, `inversionTable_fig1Perm_val`, `inversionTable_fig1Perm_entry`).
-/

@[expose] public section

namespace Papers.arxiv_2203_07532

open Combinatorics

/-! ### 1-based inversion sequence entries and `snoc` decomposition -/

section EntryAndSnoc

variable {n : ℕ}

/-- The 1-based positive-integer entry $\rho_i = (\rho(i) : \mathbb{N}) + 1 \in \{1, \dots, i + 1\}$
at coordinate `i : Fin n` of an inversion sequence `ρ : InversionSequence n`. -/
def entry (ρ : InversionSequence n) (i : Fin n) : ℕ :=
  (ρ i : ℕ) + 1

/-- Definitional unfolding of `entry`. -/
theorem entry_def (ρ : InversionSequence n) (i : Fin n) :
    entry ρ i = (ρ i : ℕ) + 1 := rfl

@[simp, grind =]
theorem entry_apply (ρ : InversionSequence n) (i : Fin n) :
    entry ρ i = (ρ i : ℕ) + 1 := rfl

/-- Every 1-based entry of an inversion sequence is at least `1`. -/
theorem one_le_entry (ρ : InversionSequence n) (i : Fin n) : 1 ≤ entry ρ i :=
  Nat.succ_le_succ (Nat.zero_le _)

/-- At 0-based index `i : Fin n`, the 1-based entry `entry ρ i` is at most `(i : ℕ) + 1`. -/
theorem entry_le_succ (ρ : InversionSequence n) (i : Fin n) : entry ρ i ≤ (i : ℕ) + 1 :=
  Nat.succ_le_succ (InversionSequence.val_le_coe ρ i)

/-- Two coordinates of inversion sequences have equal 1-based entries iff their `Fin` values are
equal. -/
theorem entry_eq_entry_iff {m : ℕ} {ρ : InversionSequence n} {τ : InversionSequence m}
    {i : Fin n} {j : Fin m} :
    entry ρ i = entry τ j ↔ (ρ i : ℕ) = (τ j : ℕ) :=
  Nat.add_right_cancel_iff

/-- Comparison of 1-based entries reduces to comparison of underlying 0-based `ℕ` coordinates. -/
theorem entry_lt_entry_iff {m : ℕ} {ρ : InversionSequence n} {τ : InversionSequence m}
    {i : Fin n} {j : Fin m} :
    entry ρ i < entry τ j ↔ (ρ i : ℕ) < (τ j : ℕ) :=
  Nat.add_lt_add_iff_right

/-- Comparison `≤` of 1-based entries reduces to comparison of underlying 0-based `ℕ`
coordinates. -/
theorem entry_le_entry_iff {m : ℕ} {ρ : InversionSequence n} {τ : InversionSequence m}
    {i : Fin n} {j : Fin m} :
    entry ρ i ≤ entry τ j ↔ (ρ i : ℕ) ≤ (τ j : ℕ) :=
  Nat.add_le_add_iff_right

/-- Extensionality of `InversionSequence n` via 1-based `entry` values. -/
theorem ext_entry {ρ₁ ρ₂ : InversionSequence n} (h : ∀ i : Fin n, entry ρ₁ i = entry ρ₂ i) :
    ρ₁ = ρ₂ :=
  funext fun i ↦ Fin.ext (Nat.add_right_cancel (h i))

/-- The initial 1-based entry `entry ρ ⟨0, hn⟩` of a nonempty inversion sequence is always `1`. -/
theorem entry_zero (ρ : InversionSequence n) (hn : 0 < n) : entry ρ ⟨0, hn⟩ = 1 := by
  rw [entry_def, InversionSequence.val_zero ρ hn]

/-- The 1-based positive-integer coordinate of `ρ : InversionSequence n` packaged in `ℕ+`. -/
def entryPos (ρ : InversionSequence n) (i : Fin n) : ℕ+ :=
  ⟨(ρ i : ℕ) + 1, Nat.succ_pos _⟩

/-- Definitional unfolding of `entryPos`. -/
theorem entryPos_def (ρ : InversionSequence n) (i : Fin n) :
    entryPos ρ i = ⟨(ρ i : ℕ) + 1, Nat.succ_pos _⟩ := rfl

@[simp, grind =]
theorem coe_entryPos (ρ : InversionSequence n) (i : Fin n) :
    ((entryPos ρ i : ℕ+) : ℕ) = entry ρ i := rfl

/-- Append a final coordinate `v : Fin (n + 1)` to an inversion sequence `ρ : InversionSequence n`,
producing an inversion sequence of length `n + 1`. -/
def snoc (ρ : InversionSequence n) (v : Fin (n + 1)) : InversionSequence (n + 1) :=
  Fin.snoc (α := fun i : Fin (n + 1) ↦ Fin ((i : ℕ) + 1)) ρ v

/-- Definitional unfolding of `snoc`. -/
theorem snoc_def (ρ : InversionSequence n) (v : Fin (n + 1)) :
    snoc ρ v = Fin.snoc (α := fun i : Fin (n + 1) ↦ Fin ((i : ℕ) + 1)) ρ v := rfl

@[simp, grind =]
theorem snoc_castSucc (ρ : InversionSequence n) (v : Fin (n + 1)) (i : Fin n) :
    snoc ρ v i.castSucc = ρ i := by
  simp [snoc_def]

@[simp, grind =]
theorem snoc_last (ρ : InversionSequence n) (v : Fin (n + 1)) :
    snoc ρ v (Fin.last n) = v := by
  simp [snoc_def]

/-- Evaluating `entry` of `snoc ρ v` at `i.castSucc` recovers `entry ρ i`. -/
theorem entry_snoc_castSucc (ρ : InversionSequence n) (v : Fin (n + 1)) (i : Fin n) :
    entry (snoc ρ v) i.castSucc = entry ρ i := by
  rw [entry_def, snoc_castSucc, entry_def]

/-- Evaluating `entry` of `snoc ρ v` at `Fin.last n` gives `(v : ℕ) + 1`. -/
theorem entry_snoc_last (ρ : InversionSequence n) (v : Fin (n + 1)) :
    entry (snoc ρ v) (Fin.last n) = (v : ℕ) + 1 := by
  rw [entry_def, snoc_last]

/-- Prefix inversion sequence of length `n` obtained by dropping the last coordinate of
`ρ : InversionSequence (n + 1)`. -/
def init (ρ : InversionSequence (n + 1)) : InversionSequence n :=
  fun i : Fin n ↦ ρ i.castSucc

/-- Definitional unfolding of `init`. -/
theorem init_def (ρ : InversionSequence (n + 1)) :
    init ρ = fun i : Fin n ↦ ρ i.castSucc := rfl

@[simp, grind =]
theorem init_apply (ρ : InversionSequence (n + 1)) (i : Fin n) :
    init ρ i = ρ i.castSucc := rfl

/-- The terminal 0-based coordinate `ρ (Fin.last n) : Fin (n + 1)` of an inversion sequence of
length `n + 1`. -/
def lastVal (ρ : InversionSequence (n + 1)) : Fin (n + 1) :=
  ρ (Fin.last n)

/-- Definitional unfolding of `lastVal`. -/
theorem lastVal_def (ρ : InversionSequence (n + 1)) :
    lastVal ρ = ρ (Fin.last n) := rfl

@[simp, grind =]
theorem init_snoc (ρ : InversionSequence n) (v : Fin (n + 1)) :
    init (snoc ρ v) = ρ :=
  funext fun i ↦ snoc_castSucc ρ v i

@[simp, grind =]
theorem lastVal_snoc (ρ : InversionSequence n) (v : Fin (n + 1)) :
    lastVal (snoc ρ v) = v :=
  snoc_last ρ v

@[simp, grind =]
theorem snoc_init_lastVal (ρ : InversionSequence (n + 1)) :
    snoc (init ρ) (lastVal ρ) = ρ := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [snoc_last, lastVal_def]
  · rw [snoc_castSucc, init_apply]

/-- Canonical decomposition equivalence peeling off the last coordinate of an inversion sequence of
length `n + 1`. -/
def snocEquiv (n : ℕ) : InversionSequence (n + 1) ≃ InversionSequence n × Fin (n + 1) where
  toFun ρ := (init ρ, lastVal ρ)
  invFun p := snoc p.1 p.2
  left_inv := snoc_init_lastVal
  right_inv p := Prod.ext (init_snoc p.1 p.2) (lastVal_snoc p.1 p.2)

/-- Definitional unfolding of `snocEquiv`. -/
theorem snocEquiv_def (n : ℕ) (ρ : InversionSequence (n + 1)) :
    snocEquiv n ρ = (init ρ, lastVal ρ) := rfl

@[simp, grind =]
theorem snocEquiv_apply (ρ : InversionSequence (n + 1)) :
    snocEquiv n ρ = (init ρ, lastVal ρ) := rfl

@[simp, grind =]
theorem snocEquiv_symm_apply (p : InversionSequence n × Fin (n + 1)) :
    (snocEquiv n).symm p = snoc p.1 p.2 := rfl

/-- The 1-based terminal entry $\rho_n \in \{1, \dots, n\}$ of a nonempty inversion sequence
`ρ : InversionSequence n` (`0 < n`), indexing the refined subsets $I_{n, i}$ in the paper. -/
def lastEntry (hn : 0 < n) (ρ : InversionSequence n) : ℕ :=
  entry ρ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩

/-- Definitional unfolding of `lastEntry`. -/
theorem lastEntry_def (hn : 0 < n) (ρ : InversionSequence n) :
    lastEntry hn ρ = entry ρ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := rfl

/-- Every nonempty inversion sequence has `1 ≤ lastEntry`. -/
theorem one_le_lastEntry (hn : 0 < n) (ρ : InversionSequence n) :
    1 ≤ lastEntry hn ρ :=
  one_le_entry ρ _

/-- Every nonempty inversion sequence of length `n` has `lastEntry ≤ n`. -/
theorem lastEntry_le (hn : 0 < n) (ρ : InversionSequence n) :
    lastEntry hn ρ ≤ n := by
  rw [lastEntry_def]
  have h := entry_le_succ ρ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  dsimp only at h
  omega

/-- On `InversionSequence (n + 1)`, `lastEntry` agrees with `(lastVal ρ : ℕ) + 1`. -/
theorem lastEntry_succ (ρ : InversionSequence (n + 1)) :
    lastEntry (Nat.succ_pos n) ρ = (lastVal ρ : ℕ) + 1 := by
  rw [lastEntry_def, entry_def, lastVal_def]
  have hlast : (⟨n + 1 - 1, Nat.sub_lt (Nat.succ_pos n) Nat.one_pos⟩ : Fin (n + 1)) =
      Fin.last n := Fin.ext (Nat.add_sub_cancel n 1)
  rw [hlast]

@[simp, grind =]
theorem lastEntry_snoc (ρ : InversionSequence n) (v : Fin (n + 1)) :
    lastEntry (Nat.succ_pos n) (snoc ρ v) = (v : ℕ) + 1 := by
  rw [lastEntry_succ, lastVal_snoc]

end EntryAndSnoc

/-! ### Stanley's inversion-table bijection on `Equiv.Perm (Fin n)` -/

section InversionTable

/-- The set of letters `j : Fin n` strictly smaller than `i` that appear to the right of `i` in the
one-line notation of `σ : Equiv.Perm (Fin n)` (i.e., `σ.symm i < σ.symm j`). -/
def rightSmallerLetters {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ j < i ∧ σ.symm i < σ.symm j

/-- Definitional unfolding of `rightSmallerLetters`. -/
theorem rightSmallerLetters_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    rightSmallerLetters σ i =
      Finset.univ.filter fun j : Fin n ↦ j < i ∧ σ.symm i < σ.symm j := rfl

@[simp, grind =]
theorem mem_rightSmallerLetters {n : ℕ} {σ : Equiv.Perm (Fin n)} {i j : Fin n} :
    j ∈ rightSmallerLetters σ i ↔ j < i ∧ σ.symm i < σ.symm j := by
  simp [rightSmallerLetters_def]

/-- For each letter `i : Fin n`, there are at most `(i : ℕ)` smaller letters to the right of `i` in
`σ`. -/
theorem card_rightSmallerLetters_le {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (rightSmallerLetters σ i).card ≤ (i : ℕ) := by
  have hsub : rightSmallerLetters σ i ⊆ Finset.Iio i := fun j hj ↦
    Finset.mem_Iio.mpr (mem_rightSmallerLetters.mp hj).1
  exact (Finset.card_le_card hsub).trans (by rw [Fin.card_Iio])

/-- **Inversion table** of a permutation `σ : Equiv.Perm (Fin n)` (Stanley, *Enumerative
Combinatorics* Vol. I, p. 21; Mansour--Shattuck Section 1): for each letter `i : Fin n`,
`inversionTable σ i` records the number of smaller letters `j < i` occurring to the right of `i`
in the one-line notation of `σ` (`σ.symm i < σ.symm j`). -/
def inversionTable {n : ℕ} (σ : Equiv.Perm (Fin n)) : InversionSequence n :=
  InversionSequence.ofBound (fun i ↦ (rightSmallerLetters σ i).card)
    (card_rightSmallerLetters_le σ)

/-- Definitional unfolding of `inversionTable`. -/
theorem inversionTable_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    inversionTable σ =
      InversionSequence.ofBound (fun i ↦ (rightSmallerLetters σ i).card)
        (card_rightSmallerLetters_le σ) := rfl

@[simp, grind =]
theorem val_inversionTable {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (inversionTable σ i : ℕ) =
      (Finset.univ.filter fun j : Fin n ↦ j < i ∧ σ.symm i < σ.symm j).card := rfl

/-- 1-based entry formula for `inversionTable`. -/
theorem entry_inversionTable {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    entry (inversionTable σ) i =
      (Finset.univ.filter fun j : Fin n ↦ j < i ∧ σ.symm i < σ.symm j).card + 1 := rfl

/-- The identity permutation has the bottom (all-zero) inversion table. -/
@[simp, grind =]
theorem inversionTable_one (n : ℕ) :
    inversionTable (1 : Equiv.Perm (Fin n)) = ⊥ := by
  ext i
  rw [val_inversionTable, InversionSequence.bot_apply, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro j _ ⟨hji, hij⟩
  exact lt_asymm hji hij

private lemma card_Ioi_symm_eq_inversionTable_add {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (Finset.Ioi (σ.symm i)).card =
      (inversionTable σ i : ℕ) +
        (Finset.univ.filter fun j : Fin n ↦ i < j ∧ σ.symm i < σ.symm j).card := by
  have hpart : Finset.Ioi (σ.symm i) =
      (Finset.univ.filter fun j : Fin n ↦ j < i ∧ σ.symm i < σ.symm j).map σ.symm.toEmbedding ∪
        (Finset.univ.filter fun j : Fin n ↦ i < j ∧ σ.symm i < σ.symm j).map
          σ.symm.toEmbedding := by
    ext p
    simp only [Finset.mem_Ioi, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
    constructor
    · intro hp
      have hne : σ p ≠ i := fun heq ↦ hp.ne' (by simpa using congrArg σ.symm heq)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨σ p, ⟨hlt, by simpa using hp⟩, σ.symm_apply_apply p⟩
      · exact Or.inr ⟨σ p, ⟨hgt, by simpa using hp⟩, σ.symm_apply_apply p⟩
    · rintro (⟨j, ⟨_, hp⟩, rfl⟩ | ⟨j, ⟨_, hp⟩, rfl⟩) <;> exact hp
  have hdisj : Disjoint
      ((Finset.univ.filter fun j : Fin n ↦ j < i ∧ σ.symm i < σ.symm j).map σ.symm.toEmbedding)
      ((Finset.univ.filter fun j : Fin n ↦ i < j ∧ σ.symm i < σ.symm j).map
        σ.symm.toEmbedding) := by
    rw [Finset.disjoint_map]
    exact Finset.disjoint_filter.mpr fun j _ h₁ h₂ ↦ lt_asymm h₁.1 h₂.1
  rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    val_inversionTable]

/-- **Stanley's reconstruction theorem** (injectivity form): a permutation
`σ : Equiv.Perm (Fin n)` is uniquely determined by its inversion table `inversionTable σ`. -/
theorem inversionTable_injective (n : ℕ) :
    Function.Injective (inversionTable (n := n)) := by
  intro σ₁ σ₂ h
  have hsymm_eq : ∀ k : ℕ, ∀ i : Fin n, (n - 1 - (i : ℕ)) ≤ k → σ₁.symm i = σ₂.symm i := by
    intro k
    induction k with
    | zero =>
      intro i hi
      have hempty : ∀ σ : Equiv.Perm (Fin n),
          (Finset.univ.filter fun j : Fin n ↦ i < j ∧ σ.symm i < σ.symm j) = ∅ := fun σ ↦ by
        rw [Finset.filter_eq_empty_iff]
        intro j _ ⟨hij, _⟩
        rw [Fin.lt_def] at hij
        have hjlt := j.isLt
        omega
      have hc1 := card_Ioi_symm_eq_inversionTable_add σ₁ i
      have hc2 := card_Ioi_symm_eq_inversionTable_add σ₂ i
      rw [hempty σ₁, Finset.card_empty, add_zero, Fin.card_Ioi, h] at hc1
      rw [hempty σ₂, Finset.card_empty, add_zero, Fin.card_Ioi] at hc2
      have hs1 := (σ₁.symm i).isLt
      have hs2 := (σ₂.symm i).isLt
      exact Fin.ext (by omega)
    | succ k ih =>
      intro i hi
      rcases Nat.le_or_eq_of_le_succ hi with hik | hik
      · exact ih i hik
      · have h_ih : ∀ j : Fin n, i < j → σ₁.symm j = σ₂.symm j := fun j hij ↦ by
          apply ih j
          rw [Fin.lt_def] at hij
          have hjlt := j.isLt
          omega
        have hlt_false : ∀ {τ₁ τ₂ : Equiv.Perm (Fin n)},
            (inversionTable τ₁ i : ℕ) = (inversionTable τ₂ i : ℕ) →
            (∀ j : Fin n, i < j → τ₁.symm j = τ₂.symm j) →
            ¬ (τ₁.symm i < τ₂.symm i) := by
          intro τ₁ τ₂ htab hrest hlt
          let P₁ : Finset (Fin n) :=
            (Finset.univ.filter fun j : Fin n ↦ i < j ∧ τ₁.symm i < τ₁.symm j).map
              τ₁.symm.toEmbedding
          let P₂ : Finset (Fin n) :=
            (Finset.univ.filter fun j : Fin n ↦ i < j ∧ τ₂.symm i < τ₂.symm j).map
              τ₂.symm.toEmbedding
          have hsub : P₁ ⊆ Finset.Ioo (τ₁.symm i) (τ₂.symm i) ∪ P₂ := fun p hp ↦ by
            obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hp
            obtain ⟨hij, hpos₁⟩ := (Finset.mem_filter.mp hj).2
            dsimp only [Equiv.coe_toEmbedding]
            rcases lt_trichotomy (τ₁.symm j) (τ₂.symm i) with hlt_p | heq_p | hgt_p
            · exact Finset.mem_union_left _ (Finset.mem_Ioo.mpr ⟨hpos₁, hlt_p⟩)
            · exfalso
              have hj_eq : j = i := by
                have h2 := congrArg τ₂ (heq_p.symm.trans (hrest j hij))
                simpa using h2.symm
              exact hij.ne' hj_eq
            · refine Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j, ?_, ?_⟩)
              · rw [hrest j hij] at hgt_p
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hgt_p⟩
              · exact (hrest j hij).symm
          have hcard_le : P₁.card ≤ (Finset.Ioo (τ₁.symm i) (τ₂.symm i)).card + P₂.card :=
            (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have hc1 := card_Ioi_symm_eq_inversionTable_add τ₁ i
          have hc2 := card_Ioi_symm_eq_inversionTable_add τ₂ i
          have hp1 : P₁.card =
              (Finset.univ.filter fun j : Fin n ↦ i < j ∧ τ₁.symm i < τ₁.symm j).card :=
            Finset.card_map _
          have hp2 : P₂.card =
              (Finset.univ.filter fun j : Fin n ↦ i < j ∧ τ₂.symm i < τ₂.symm j).card :=
            Finset.card_map _
          rw [Fin.card_Ioo] at hcard_le
          rw [Fin.card_Ioi, ← hp1, htab] at hc1
          rw [Fin.card_Ioi, ← hp2] at hc2
          have hs1 := (τ₁.symm i).isLt
          have hs2 := (τ₂.symm i).isLt
          rw [Fin.lt_def] at hlt
          omega
        have htab : (inversionTable σ₁ i : ℕ) = (inversionTable σ₂ i : ℕ) := by rw [h]
        rcases lt_trichotomy (σ₁.symm i) (σ₂.symm i) with hlt | heq | hgt
        · exact absurd hlt (hlt_false htab h_ih)
        · exact heq
        · exact absurd hgt (hlt_false htab.symm fun j hij ↦ (h_ih j hij).symm)
  have hsymm : σ₁.symm = σ₂.symm := Equiv.ext fun i ↦ hsymm_eq (n - 1 - (i : ℕ)) i le_rfl
  exact Equiv.symm_bijective.injective hsymm

/-- **Stanley's inversion-table bijection** $\mathfrak{S}_n \simeq \Delta_n$ between permutations of
`Fin n` and subdiagonal inversion sequences of length `n` (`main.tex`
line 105, citing Stanley `[RS, p. 21]`). -/
noncomputable def inversionTableEquiv (n : ℕ) : Equiv.Perm (Fin n) ≃ InversionSequence n :=
  Equiv.ofBijective inversionTable <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨inversionTable_injective n, ?_⟩
    rw [Fintype.card_perm, Fintype.card_fin, InversionSequence.card]

/-- Definitional unfolding of `inversionTableEquiv`. -/
theorem inversionTableEquiv_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    inversionTableEquiv n σ = inversionTable σ := rfl

@[simp, grind =]
theorem inversionTableEquiv_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    inversionTableEquiv n σ = inversionTable σ := rfl

@[simp, grind =]
theorem inversionTable_inversionTableEquiv_symm (n : ℕ) (ρ : InversionSequence n) :
    inversionTable ((inversionTableEquiv n).symm ρ) = ρ :=
  (inversionTableEquiv n).apply_symm_apply ρ

/-! ### Figure 1 example (`π = 524613 ∈ S_6`) -/

/-- The benchmark permutation $\pi = 524613 \in \mathfrak{S}_6$ (0-based `![4, 1, 3, 5, 0, 2]`)
featured in Section 1 and Figure 1 (`\label{figaa}`) of Mansour and Shattuck. -/
def fig1Perm : Equiv.Perm (Fin 6) where
  toFun := ![4, 1, 3, 5, 0, 2]
  invFun := ![4, 1, 5, 2, 0, 3]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Definitional evaluation of `fig1Perm` on `Fin 6`. -/
theorem fig1Perm_def (i : Fin 6) :
    fig1Perm i = (![4, 1, 3, 5, 0, 2] : Fin 6 → Fin 6) i := rfl

@[simp, grind =]
theorem fig1Perm_apply (i : Fin 6) :
    fig1Perm i = (![4, 1, 3, 5, 0, 2] : Fin 6 → Fin 6) i := rfl

@[simp, grind =]
theorem fig1Perm_symm_apply (i : Fin 6) :
    fig1Perm.symm i = (![4, 1, 5, 2, 0, 3] : Fin 6 → Fin 6) i := rfl

/-- The 0-based inversion table `a = 010242` of `fig1Perm` ($\pi = 524613$), matching Section 1
(line 105) of Mansour and Shattuck. -/
theorem inversionTable_fig1Perm_val :
    (fun i : Fin 6 ↦ (inversionTable fig1Perm i : ℕ)) = ![0, 1, 0, 2, 4, 2] := by
  ext i
  rw [val_inversionTable]
  fin_cases i <;> decide

/-- The 1-based inversion sequence `x = 121353` of `fig1Perm` ($\pi = 524613$), matching Section 1
and Figure 1 (line 109) of Mansour and Shattuck. -/
theorem inversionTable_fig1Perm_entry :
    entry (inversionTable fig1Perm) = ![1, 2, 1, 3, 5, 3] := by
  ext i
  have hval : (inversionTable fig1Perm i : ℕ) = (![0, 1, 0, 2, 4, 2] : Fin 6 → ℕ) i :=
    congrFun inversionTable_fig1Perm_val i
  rw [entry_def, hval]
  fin_cases i <;> rfl

end InversionTable

end Papers.arxiv_2203_07532
