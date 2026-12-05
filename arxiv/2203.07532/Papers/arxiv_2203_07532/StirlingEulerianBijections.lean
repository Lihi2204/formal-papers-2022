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

public import PaperLib.Combinatorics.Derangements.Excedance
public import PaperLib.Combinatorics.Enumerative.Twelvefold
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.GroupTheory.Perm.Option
public import Papers.arxiv_2203_07532.WordStatistics

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Stirling and Eulerian Bijections on Inversion Sequences (Theorem 3.5)

This module formalizes Theorem 3.5 (`\label{gth2}`, `\label{gth2e1}`, `\label{gth2e2}`) and the
bijective cycle and ascent enumerations of Mansour and Shattuck (`arXiv:2203.07532`, Section 3,
lines 384--400):

1. **Permutation ascents and canonical Eulerian numbers**: `permAscentCount` counting adjacent
   ascents in `Equiv.Perm (Fin n)`, linked to `Equiv.Perm.descentCount` via value reversal
   (`permAscentCount_eq_descentCount_revPerm_mul`) and enumerated by the canonical Eulerian
   numbers `Nat.eulerianNumber n k` (`card_filter_permAscentCount_eq_eulerianNumber`).
2. **Levels-to-cycles bijection (`\label{gth2e1}`)**: `levelsToCyclePermEquiv n` mapping
   `InversionSequence n ≃ Equiv.Perm (Fin n)` by iterative cycle insertion (`\pi_1 = (1)`, opening a
   new cycle on each level $\rho_j = \rho_{j-1}$ and inserting $j$ after the $i$-th element of
   $[j] \setminus \{\rho_{j-1}\}$ otherwise), proving
   `TauCeti.orbitCount (levelsToCyclePermEquiv n ρ) = levelCount ρ + 1` for $n \ge 1$, the
   Stirling distribution `card_filter_levelCount_eq`, the generating polynomial identity
   `sum_pow_levelCount_eq_sum_stirlingFirst`, and the benchmark $\rho = 12243377 \in I_8$.
3. **Ascents-to-ascents bijection (`\label{gth2e2}`)**: `ascentsToAscentsPermEquiv n` mapping
   `InversionSequence n ≃ Equiv.Perm (Fin n)` by iterative suffix insertion with threshold shifting
   (`Fin.succAbove`), proving `permAscentCount (ascentsToAscentsPermEquiv n ρ) = ascentCount ρ`,
   the Eulerian distributions `card_filter_ascentCount_eq` and
   `card_filter_levelCount_add_descentCount_eq` on `Nat.eulerianNumber n k`, the generating
   polynomial identities `sum_pow_ascentCount_eq_sum_eulerian` and
   `sum_pow_levelCount_add_descentCount_eq_sum_eulerian`, and the benchmark
   $\rho = 12142473 \in I_8 \mapsto 46172583 \in \mathfrak{S}_8$.

## Main declarations

- `Papers.«arxiv-2203.07532».permAscentCount`,
  `Papers.«arxiv-2203.07532».permAscentCount_eq_descentCount_revPerm_mul`,
  `Papers.«arxiv-2203.07532».card_filter_permAscentCount_eq_eulerianNumber`:
  permutation ascent statistic and connection to `Nat.eulerianNumber`.
- `Papers.«arxiv-2203.07532».levelsToCyclePermEquiv`,
  `Papers.«arxiv-2203.07532».orbitCount_levelsToCyclePermEquiv`,
  `Papers.«arxiv-2203.07532».card_filter_levelCount_eq`,
  `Papers.«arxiv-2203.07532».sum_pow_levelCount_eq_sum_stirlingFirst`:
  cycle-insertion bijection (`\label{gth2e1}`).
- `Papers.«arxiv-2203.07532».ascentsToAscentsPermEquiv`,
  `Papers.«arxiv-2203.07532».permAscentCount_ascentsToAscentsPermEquiv`,
  `Papers.«arxiv-2203.07532».card_filter_ascentCount_eq`,
  `Papers.«arxiv-2203.07532».card_filter_levelCount_add_descentCount_eq`,
  `Papers.«arxiv-2203.07532».sum_pow_ascentCount_eq_sum_eulerian`,
  `Papers.«arxiv-2203.07532».sum_pow_levelCount_add_descentCount_eq_sum_eulerian`:
  threshold-shift bijection (`\label{gth2e2}`).

## Source correspondence

Source file: `main.tex` (`arXiv:2203.07532`):
- Section 3 (pp. 6--7, lines 384--400, Theorem 3.3 `\label{gth2}`): Equations `\eqref{gth2e1}` and
  `\eqref{gth2e2}`, explicit bijections $f$ and $g$, and $n = 8$ examples $\rho = 12243377$ and
  $\rho = 12142473$.
-/

@[expose] public section

namespace Papers.arxiv_2203_07532

open Combinatorics Finset

/-! ### Permutation ascents and canonical Eulerian numbers -/

section EulerianNumbers

/-- Number of adjacent **ascents** of a permutation `σ : Equiv.Perm (Fin n)`, i.e., indices
`i : Fin m` (for `n = m + 1`) where `(σ i.castSucc : ℕ) < (σ i.succ : ℕ)` (`0` when `n = 0`). -/
def permAscentCount : ∀ {n : ℕ}, Equiv.Perm (Fin n) → ℕ
  | 0, _ => 0
  | m + 1, σ =>
      (Finset.univ.filter fun i : Fin m ↦ (σ i.castSucc : ℕ) < (σ i.succ : ℕ)).card

/-- Definitional unfolding of `permAscentCount` on `Equiv.Perm (Fin (m + 1))`. -/
theorem permAscentCount_succ_def {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    permAscentCount σ =
      (Finset.univ.filter fun i : Fin m ↦ (σ i.castSucc : ℕ) < (σ i.succ : ℕ)).card := rfl

@[simp, grind =]
theorem permAscentCount_zero (σ : Equiv.Perm (Fin 0)) : permAscentCount σ = 0 := rfl

@[simp, grind =]
theorem permAscentCount_one (σ : Equiv.Perm (Fin 1)) : permAscentCount σ = 0 := by
  simp [permAscentCount_succ_def]

/-- A permutation of `Fin (m + 1)` has at most `m` ascents. -/
theorem permAscentCount_le {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    permAscentCount σ ≤ m := by
  rw [permAscentCount_succ_def]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin m)

/-- A permutation of `Fin n` (`1 ≤ n`) has strictly fewer than `n` ascents. -/
theorem permAscentCount_lt {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    permAscentCount σ < n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact Nat.lt_succ_of_le (permAscentCount_le σ)

/-- Value reversal `Fin.revPerm * σ` turns adjacent ascents of `σ` into adjacent descents. -/
theorem permAscentCount_eq_descentCount_revPerm_mul {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permAscentCount σ = (Fin.revPerm * σ).descentCount := by
  cases n with
  | zero => simp
  | succ m =>
    rw [permAscentCount_succ_def, Equiv.Perm.descentCount_succ_eq_card_filter]
    congr 1; ext i
    simp [Fin.rev_lt_rev]

/-- The number of permutations in `Equiv.Perm (Fin n)` with `k` ascents equals the canonical
Eulerian number `Nat.eulerianNumber n k`. -/
theorem card_filter_permAscentCount_eq_eulerianNumber (n k : ℕ) :
    #{σ : Equiv.Perm (Fin n) | permAscentCount σ = k} = Nat.eulerianNumber n k := by
  rw [← Equiv.Perm.card_filter_descentCount_eq_eulerianNumber n k]
  refine Finset.card_bij (fun σ _ ↦ Fin.revPerm * σ)
    (fun σ hσ ↦ ?_)
    (fun _ _ _ _ h ↦ mul_left_cancel h)
    (fun τ hτ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rw [← permAscentCount_eq_descentCount_revPerm_mul, hσ]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    have hrev : Fin.revPerm * (Fin.revPerm * τ) = τ := by ext i; simp
    refine ⟨Fin.revPerm * τ, ?_, hrev⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [permAscentCount_eq_descentCount_revPerm_mul, hrev]
    exact hτ

end EulerianNumbers

/-! ### Cycle-insertion bijection (`\label{gth2e1}`) -/

section LevelsToCycles

/-- Equivalence `Fin (n + 1) ≃ Option (Fin n)` mapping the distinguished forbidden value `p` to
`none` and sending `p.succAbove i` to `some (σ₀ i)`. -/
def insertCycleOptionEquiv {n : ℕ} (p : Fin (n + 1)) (σ₀ : Equiv.Perm (Fin n)) :
    Fin (n + 1) ≃ Option (Fin n) where
  toFun := Fin.succAboveCases p none (fun i ↦ some (σ₀ i))
  invFun := Option.elim' p (fun j ↦ p.succAbove (σ₀.symm j))
  left_inv v := by
    induction v using p.succAboveCases with
    | x => simp
    | p i => simp
  right_inv o := by
    cases o <;> simp

@[simp]
private lemma insertCycleOptionEquiv_self {n : ℕ} (p : Fin (n + 1)) (σ₀ : Equiv.Perm (Fin n)) :
    insertCycleOptionEquiv p σ₀ p = none := by
  simp [insertCycleOptionEquiv]

@[simp]
private lemma insertCycleOptionEquiv_succAbove {n : ℕ} (p : Fin (n + 1))
    (σ₀ : Equiv.Perm (Fin n)) (i : Fin n) :
    insertCycleOptionEquiv p σ₀ (p.succAbove i) = some (σ₀ i) := by
  simp [insertCycleOptionEquiv]

/-- One-step cycle insertion extending `σ₀ : Equiv.Perm (Fin n)` to `Equiv.Perm (Fin (n + 1))`:
inserts `Fin.last n` as a singleton cycle when `v = p` and immediately after `i` in `σ₀` when
`v = p.succAbove i`. -/
def cycleInsertPerm {n : ℕ} (p : Fin (n + 1)) (σ₀ : Equiv.Perm (Fin n))
    (v : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.permCongr finSuccEquivLast.symm
    (Equiv.Perm.decomposeOption.symm (insertCycleOptionEquiv p σ₀ v, σ₀))

private lemma orbitCount_optionCongr {α : Type*} [Finite α] (σ : Equiv.Perm α) :
    TauCeti.orbitCount σ.optionCongr = TauCeti.orbitCount σ + 1 :=
  (TauCeti.orbitCount_add_one_eq_of_semiconj (f := Option.some) (p := none)
    (Option.some_injective α) (fun _ ↦ Option.some_ne_none _)
    (fun _ hy ↦ by obtain ⟨x, rfl⟩ := Option.ne_none_iff_exists'.1 hy; exact ⟨x, rfl⟩)
    (fun _ ↦ rfl)).symm

private lemma orbitCount_cycleInsertPerm_self {n : ℕ} (p : Fin (n + 1))
    (σ₀ : Equiv.Perm (Fin n)) :
    TauCeti.orbitCount (cycleInsertPerm p σ₀ p) = TauCeti.orbitCount σ₀ + 1 := by
  simp only [cycleInsertPerm, insertCycleOptionEquiv_self, Equiv.orbitCount_permCongr,
    Equiv.Perm.decomposeOption_symm_apply, Equiv.swap_self, ← Equiv.Perm.one_def, one_mul,
    orbitCount_optionCongr]

private lemma orbitCount_cycleInsertPerm_of_ne {n : ℕ} {p v : Fin (n + 1)} (hne : v ≠ p)
    (σ₀ : Equiv.Perm (Fin n)) :
    TauCeti.orbitCount (cycleInsertPerm p σ₀ v) = TauCeti.orbitCount σ₀ := by
  rcases Fin.eq_self_or_eq_succAbove p v with rfl | ⟨i, rfl⟩
  · exact absurd rfl hne
  · simp only [cycleInsertPerm, insertCycleOptionEquiv_succAbove, Equiv.orbitCount_permCongr,
      Equiv.Perm.decomposeOption_symm_apply]
    have hmul :
        TauCeti.orbitCount (Equiv.swap none (some (σ₀ i)) * σ₀.optionCongr) =
          TauCeti.orbitCount (σ₀.optionCongr * Equiv.swap (some (σ₀ i)) none) := by
      rw [TauCeti.orbitCount_mul_comm, Equiv.swap_comm]
    have hstep := TauCeti.orbitCount_mul_swap_add_one (τ := σ₀.optionCongr) (p := none)
      (a := some (σ₀ i)) rfl (Option.some_ne_none (σ₀ i))
    have hopt := orbitCount_optionCongr σ₀
    omega

/-- Inductive step equivalence lifting `ih : InversionSequence (m + 1) ≃ Equiv.Perm (Fin (m + 1))`
to `InversionSequence (m + 1) × Fin (m + 2) ≃ Equiv.Perm (Fin (m + 2))` via `cycleInsertPerm`. -/
def cycleStepEquiv (m : ℕ)
    (ih : InversionSequence (m + 1) ≃ Equiv.Perm (Fin (m + 1))) :
    InversionSequence (m + 1) × Fin (m + 2) ≃ Equiv.Perm (Fin (m + 2)) where
  toFun q := cycleInsertPerm (q.1 (Fin.last m)).castSucc (ih q.1) q.2
  invFun σ :=
    let d := Equiv.Perm.decomposeOption (Equiv.permCongr finSuccEquivLast σ)
    let ρ₀ := ih.symm d.2
    (ρ₀, (insertCycleOptionEquiv (ρ₀ (Fin.last m)).castSucc d.2).symm d.1)
  left_inv := fun ⟨ρ₀, v⟩ ↦ by
    have hconj :
        Equiv.permCongr finSuccEquivLast
          (cycleInsertPerm (ρ₀ (Fin.last m)).castSucc (ih ρ₀) v) =
          Equiv.Perm.decomposeOption.symm
            (insertCycleOptionEquiv (ρ₀ (Fin.last m)).castSucc (ih ρ₀) v, ih ρ₀) := by
      ext o
      simp [cycleInsertPerm]
    dsimp only
    rw [hconj, Equiv.Perm.decomposeOption.apply_symm_apply, ih.symm_apply_apply,
      Equiv.symm_apply_apply]
  right_inv σ := by
    dsimp only
    set d := Equiv.Perm.decomposeOption (Equiv.permCongr finSuccEquivLast σ)
    have h1 : ih (ih.symm d.2) = d.2 := ih.apply_symm_apply d.2
    have hd : (d.1, d.2) =
        Equiv.Perm.decomposeOption (Equiv.permCongr finSuccEquivLast σ) := rfl
    simp only [cycleInsertPerm, h1, Equiv.apply_symm_apply]
    rw [hd, Equiv.Perm.decomposeOption.symm_apply_apply]
    ext x
    simp

/-- **Mansour--Shattuck levels-to-cycles bijection** (`\label{gth2e1}`, Section 3, line 397):
for `n : ℕ`, `levelsToCyclePermEquiv n : InversionSequence n ≃ Equiv.Perm (Fin n)` constructs a
permutation recursively by starting with `(1)` at `n = 1` and, at step `j = m + 2`, either placing
`j` in a new singleton cycle when $\rho_j = \rho_{j-1}$ or inserting `j` immediately after the
`i`-th element of $[j] \setminus \{\rho_{j-1}\}$ when $\rho_j$ is its `i`-th smallest element. -/
def levelsToCyclePermEquiv : ∀ (n : ℕ), InversionSequence n ≃ Equiv.Perm (Fin n)
  | 0 =>
      { toFun := fun _ ↦ 1
        invFun := fun _ i ↦ Fin.elim0 i
        left_inv := fun ρ ↦ Subsingleton.elim _ ρ
        right_inv := fun σ ↦ Subsingleton.elim _ σ }
  | 1 =>
      { toFun := fun _ ↦ 1
        invFun := fun _ _ ↦ 0
        left_inv := fun ρ ↦ funext fun i ↦ by
          fin_cases i
          dsimp only
          exact Fin.ext (by omega)
        right_inv := fun σ ↦ Subsingleton.elim _ σ }
  | m + 2 =>
      (snocEquiv (m + 1)).trans (cycleStepEquiv m (levelsToCyclePermEquiv (m + 1)))

/-- Evaluation of `levelsToCyclePermEquiv (m + 2)` on a `snoc`-extended inversion sequence. -/
theorem levelsToCyclePermEquiv_snoc {m : ℕ} (ρ : InversionSequence (m + 1))
    (v : Fin (m + 2)) :
    levelsToCyclePermEquiv (m + 2) (snoc ρ v) =
      cycleInsertPerm (ρ (Fin.last m)).castSucc (levelsToCyclePermEquiv (m + 1) ρ) v := by
  simp [levelsToCyclePermEquiv, cycleStepEquiv]

/-- **Cycle-count preservation** (`\label{gth2e1}`): for every `ρ : InversionSequence n` with
`1 ≤ n`, the number of disjoint cycles of `levelsToCyclePermEquiv n ρ` equals `levelCount ρ + 1`.
-/
theorem orbitCount_levelsToCyclePermEquiv {n : ℕ} (hn : 1 ≤ n) (ρ : InversionSequence n) :
    TauCeti.orbitCount (levelsToCyclePermEquiv n ρ) = levelCount ρ + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    rw [Subsingleton.elim (levelsToCyclePermEquiv 1 ρ) (1 : Equiv.Perm (Fin 1)),
      TauCeti.orbitCount_one, Nat.card_eq_fintype_card, Fintype.card_fin, levelCount_one]
  | succ m ih =>
    rw [← snoc_init_lastVal ρ, levelsToCyclePermEquiv_snoc, levelCount_snoc]
    set ρ₀ := init ρ
    set v := lastVal ρ
    set p : Fin (m + 2) := (ρ₀ (Fin.last m)).castSucc
    have hm : 1 ≤ m + 1 := Nat.le_add_left 1 m
    by_cases hv : v = p
    · rw [hv, orbitCount_cycleInsertPerm_self, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ih hm ρ₀]
    · rw [orbitCount_cycleInsertPerm_of_ne hv, ite_eq_right_iff.mpr (fun h ↦ absurd h hv),
        ih hm ρ₀]

/-- **Level distribution on inversion sequences** (Mansour--Shattuck Section 3, line 397): for
`1 ≤ n` and `k : ℕ`, the number of inversion sequences of length `n` with `k` levels equals the
unsigned Stirling number of the first kind `n.stirlingFirst (k + 1)`. -/
theorem card_filter_levelCount_eq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    #{ρ : InversionSequence n | levelCount ρ = k} = n.stirlingFirst (k + 1) := by
  have hstirl := Equiv.Perm.card_filter_orbitCount_eq (α := Fin n) (k + 1)
  rw [Fintype.card_fin] at hstirl
  rw [← hstirl]
  refine Finset.card_bij (fun ρ _ ↦ levelsToCyclePermEquiv n ρ)
    (fun ρ hρ ↦ ?_)
    (fun _ _ _ _ h ↦ (levelsToCyclePermEquiv n).injective h)
    (fun σ hσ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
    rw [orbitCount_levelsToCyclePermEquiv hn ρ, hρ]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine ⟨(levelsToCyclePermEquiv n).symm σ, ?_, (levelsToCyclePermEquiv n).apply_symm_apply σ⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have horb := orbitCount_levelsToCyclePermEquiv hn ((levelsToCyclePermEquiv n).symm σ)
    rw [(levelsToCyclePermEquiv n).apply_symm_apply, hσ] at horb
    omega

/-- **Theorem 3.5, Equation (`\label{gth2e1}`)** of Mansour and Shattuck: over any commutative
ring `R`, for `1 ≤ n`,
$$\sum_{\rho \in I_n} t^{\mathrm{lev}(\rho)} = \sum_{k=0}^{n-1} c(n, k+1) t^k.$$ -/
theorem sum_pow_levelCount_eq_sum_stirlingFirst (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (t : R) :
    (∑ ρ : InversionSequence n, t ^ levelCount ρ) =
      ∑ k ∈ Finset.range n, (n.stirlingFirst (k + 1) : R) * t ^ k := by
  have hmaps : ∀ ρ ∈ (Finset.univ : Finset (InversionSequence n)),
      levelCount ρ ∈ Finset.range n := by
    intro ρ _
    rw [Finset.mem_range]
    have htot := levelCount_add_descentCount_add_ascentCount hn ρ
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst : ∑ ρ ∈ (Finset.univ : Finset (InversionSequence n)) with levelCount ρ = k,
      t ^ levelCount ρ =
      ∑ _ρ ∈ (Finset.univ : Finset (InversionSequence n)) with levelCount _ρ = k, t ^ k :=
    Finset.sum_congr rfl fun ρ hρ ↦ by rw [(Finset.mem_filter.mp hρ).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, card_filter_levelCount_eq hn k]

/-! #### Benchmark verification for `\label{gth2e1}` ($\rho = 12243377 \in I_8$) -/

/-- The benchmark inversion sequence $\rho = 12243377 \in I_8$ (0-based `01132266`) from the proof
of Theorem 3.5 (line 397) of Mansour and Shattuck. -/
def benchmarkCycleSeq : InversionSequence 8 :=
  InversionSequence.ofBound ![0, 1, 1, 3, 2, 2, 6, 6] (by decide)

/-- The 1-based entries of `benchmarkCycleSeq` are `![1, 2, 2, 4, 3, 3, 7, 7]`. -/
theorem entry_benchmarkCycleSeq :
    entry benchmarkCycleSeq = ![1, 2, 2, 4, 3, 3, 7, 7] := by
  ext i
  fin_cases i <;> rfl

/-- `benchmarkCycleSeq` has `3` levels (at 1-based positions `(2,3)`, `(5,6)`, and `(7,8)`). -/
theorem levelCount_benchmarkCycleSeq :
    levelCount benchmarkCycleSeq = 3 := by
  decide

private def cycleSeq1 : InversionSequence 1 := fun _ ↦ 0
private def cycleSeq2 : InversionSequence 2 := snoc cycleSeq1 1
private def cycleSeq3 : InversionSequence 3 := snoc cycleSeq2 1
private def cycleSeq4 : InversionSequence 4 := snoc cycleSeq3 3
private def cycleSeq5 : InversionSequence 5 := snoc cycleSeq4 2
private def cycleSeq6 : InversionSequence 6 := snoc cycleSeq5 2
private def cycleSeq7 : InversionSequence 7 := snoc cycleSeq6 6
private def cycleSeq8 : InversionSequence 8 := snoc cycleSeq7 6

private lemma benchmarkCycleSeq_eq_snoc : benchmarkCycleSeq = cycleSeq8 := by
  ext i
  fin_cases i <;> rfl

/-- Under `levelsToCyclePermEquiv 8`, `benchmarkCycleSeq` maps to the cycle permutation
$(1, 2)(3, 5, 4)(6, 7)(8) \in \mathfrak{S}_8$ (`![1, 0, 4, 2, 3, 6, 5, 7]` in 0-based one-line
form), matching line 397 of Mansour and Shattuck. -/
theorem levelsToCyclePermEquiv_benchmarkCycleSeq_apply (i : Fin 8) :
    levelsToCyclePermEquiv 8 benchmarkCycleSeq i =
      (![1, 0, 4, 2, 3, 6, 5, 7] : Fin 8 → Fin 8) i := by
  rw [benchmarkCycleSeq_eq_snoc]
  have h1 : levelsToCyclePermEquiv 1 cycleSeq1 = 1 := Subsingleton.elim _ _
  have h2 : levelsToCyclePermEquiv 2 cycleSeq2 =
      cycleInsertPerm (cycleSeq1 (Fin.last 0)).castSucc 1 1 := by
    rw [cycleSeq2, levelsToCyclePermEquiv_snoc, h1]
  have h3 : levelsToCyclePermEquiv 3 cycleSeq3 =
      cycleInsertPerm (cycleSeq2 (Fin.last 1)).castSucc (levelsToCyclePermEquiv 2 cycleSeq2) 1 :=
    levelsToCyclePermEquiv_snoc cycleSeq2 1
  have h4 : levelsToCyclePermEquiv 4 cycleSeq4 =
      cycleInsertPerm (cycleSeq3 (Fin.last 2)).castSucc (levelsToCyclePermEquiv 3 cycleSeq3) 3 :=
    levelsToCyclePermEquiv_snoc cycleSeq3 3
  have h5 : levelsToCyclePermEquiv 5 cycleSeq5 =
      cycleInsertPerm (cycleSeq4 (Fin.last 3)).castSucc (levelsToCyclePermEquiv 4 cycleSeq4) 2 :=
    levelsToCyclePermEquiv_snoc cycleSeq4 2
  have h6 : levelsToCyclePermEquiv 6 cycleSeq6 =
      cycleInsertPerm (cycleSeq5 (Fin.last 4)).castSucc (levelsToCyclePermEquiv 5 cycleSeq5) 2 :=
    levelsToCyclePermEquiv_snoc cycleSeq5 2
  have h7 : levelsToCyclePermEquiv 7 cycleSeq7 =
      cycleInsertPerm (cycleSeq6 (Fin.last 5)).castSucc (levelsToCyclePermEquiv 6 cycleSeq6) 6 :=
    levelsToCyclePermEquiv_snoc cycleSeq6 6
  have h8 : levelsToCyclePermEquiv 8 cycleSeq8 =
      cycleInsertPerm (cycleSeq7 (Fin.last 6)).castSucc (levelsToCyclePermEquiv 7 cycleSeq7) 6 :=
    levelsToCyclePermEquiv_snoc cycleSeq7 6
  rw [h8, h7, h6, h5, h4, h3, h2]
  fin_cases i <;> decide

/-- `levelsToCyclePermEquiv 8 benchmarkCycleSeq` has `4` disjoint cycles, matching line 397. -/
theorem orbitCount_levelsToCyclePermEquiv_benchmarkCycleSeq :
    TauCeti.orbitCount (levelsToCyclePermEquiv 8 benchmarkCycleSeq) = 4 := by
  rw [orbitCount_levelsToCyclePermEquiv (by decide), levelCount_benchmarkCycleSeq]

end LevelsToCycles

/-! ### Threshold-shift bijection (`\label{gth2e2}`) and Eulerian recurrence -/

section AscentsToAscents

/-- One-step suffix insertion with threshold shifting: appends `v : Fin (m + 1)` at `Fin.last m`
and maps each earlier value `σ₀ i` to `v.succAbove (σ₀ i)` (incrementing values `≥ v` by `1`). -/
def appendShiftPerm {m : ℕ} (σ₀ : Equiv.Perm (Fin m)) (v : Fin (m + 1)) :
    Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.lastCases v (fun i ↦ v.succAbove (σ₀ i))
  invFun := Fin.succAboveCases v (Fin.last m) (fun i ↦ (σ₀.symm i).castSucc)
  left_inv x := by
    cases x using Fin.lastCases with
    | last => simp
    | cast i => simp
  right_inv x := by
    induction x using v.succAboveCases with
    | x => simp
    | p i => simp

@[simp]
private lemma appendShiftPerm_castSucc {m : ℕ} (σ₀ : Equiv.Perm (Fin m)) (v : Fin (m + 1))
    (i : Fin m) :
    appendShiftPerm σ₀ v i.castSucc = v.succAbove (σ₀ i) := by
  simp [appendShiftPerm]

@[simp]
private lemma appendShiftPerm_last {m : ℕ} (σ₀ : Equiv.Perm (Fin m)) (v : Fin (m + 1)) :
    appendShiftPerm σ₀ v (Fin.last m) = v := by
  simp [appendShiftPerm]

/-- Equivalence decomposing `Equiv.Perm (Fin (m + 1))` into `Equiv.Perm (Fin m) × Fin (m + 1)`
via `appendShiftPerm`. -/
def appendShiftPermEquiv (m : ℕ) :
    Equiv.Perm (Fin m) × Fin (m + 1) ≃ Equiv.Perm (Fin (m + 1)) where
  toFun p := appendShiftPerm p.1 p.2
  invFun σ :=
    let v := σ (Fin.last m)
    let τ : Equiv.Perm (Option (Fin m)) :=
      finSuccEquivLast.symm.trans (σ.trans (insertCycleOptionEquiv v 1))
    ((Equiv.Perm.decomposeOption τ).2, v)
  left_inv := fun ⟨σ₀, v⟩ ↦ by
    have hv : appendShiftPerm σ₀ v (Fin.last m) = v := appendShiftPerm_last σ₀ v
    have hτ : finSuccEquivLast.symm.trans
        ((appendShiftPerm σ₀ v).trans (insertCycleOptionEquiv v 1)) =
        Equiv.Perm.decomposeOption.symm (none, σ₀) := by
      ext o
      cases o with
      | none => simp [hv]
      | some i => simp
    dsimp only
    rw [hv, hτ, Equiv.Perm.decomposeOption.apply_symm_apply]
  right_inv σ := by
    dsimp only
    set v := σ (Fin.last m)
    set τ : Equiv.Perm (Option (Fin m)) :=
      finSuccEquivLast.symm.trans (σ.trans (insertCycleOptionEquiv v 1))
    have hτnone : τ none = none := by
      simp [τ, v]
    have hdecomp :
        Equiv.Perm.decomposeOption.symm (none, (Equiv.Perm.decomposeOption τ).2) = τ := by
      have h1 : (none, (Equiv.Perm.decomposeOption τ).2) = Equiv.Perm.decomposeOption τ := by
        ext <;> simp [hτnone]
      rw [h1, Equiv.Perm.decomposeOption.symm_apply_apply]
    ext x
    cases x using Fin.lastCases with
    | last => simp [v]
    | cast i =>
      have hi : τ (some i) = some ((Equiv.Perm.decomposeOption τ).2 i) := by
        have hstep := Equiv.Perm.decomposeOption_symm_of_none_apply
          (Equiv.Perm.decomposeOption τ).2 (some i)
        rw [hdecomp] at hstep
        exact hstep
      have hi' : insertCycleOptionEquiv v 1 (σ i.castSucc) =
          some ((Equiv.Perm.decomposeOption τ).2 i) := by
        simpa [τ] using hi
      rw [appendShiftPerm_castSucc]
      have hback := congrArg (insertCycleOptionEquiv v 1).symm hi'
      simp only [Equiv.symm_apply_apply] at hback
      exact (congrArg Fin.val hback).symm

private lemma succAbove_lt_iff_castSucc_lt {k : ℕ} (v : Fin (k + 2)) (u : Fin (k + 1)) :
    (v.succAbove u : ℕ) < (v : ℕ) ↔ (u.castSucc : ℕ) < (v : ℕ) := by
  by_cases h : u.castSucc < v
  · rw [Fin.succAbove_of_castSucc_lt v u h]
  · rw [Fin.succAbove_of_le_castSucc v u (not_lt.mp h), Fin.val_succ, Fin.val_castSucc]
    rw [Fin.lt_def, Fin.val_castSucc] at h
    omega

private lemma permAscentCount_appendShiftPerm {k : ℕ} (σ₀ : Equiv.Perm (Fin (k + 1)))
    (v : Fin (k + 2)) :
    permAscentCount (appendShiftPerm σ₀ v) =
      permAscentCount σ₀ + if (σ₀ (Fin.last k)).castSucc < v then 1 else 0 := by
  rw [permAscentCount_succ_def, permAscentCount_succ_def, Finset.card_filter,
    Fin.sum_univ_castSucc, Finset.card_filter]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsucc : j.castSucc.succ = j.succ.castSucc := (Fin.castSucc_succ j).symm
    rw [appendShiftPerm_castSucc, hsucc, appendShiftPerm_castSucc]
    exact if_congr (by rw [← Fin.lt_def, Fin.succAbove_lt_succAbove_iff, Fin.lt_def]) rfl rfl
  · rw [appendShiftPerm_castSucc, Fin.succ_last, appendShiftPerm_last]
    exact if_congr (succAbove_lt_iff_castSucc_lt v (σ₀ (Fin.last k))) rfl rfl

/-- Inductive step equivalence lifting `ih : InversionSequence m ≃ Equiv.Perm (Fin m)` to
`InversionSequence m × Fin (m + 1) ≃ Equiv.Perm (Fin (m + 1))` via `appendShiftPerm`. -/
def ascentStepEquiv (m : ℕ) (ih : InversionSequence m ≃ Equiv.Perm (Fin m)) :
    InversionSequence m × Fin (m + 1) ≃ Equiv.Perm (Fin (m + 1)) where
  toFun q := appendShiftPerm (ih q.1) q.2
  invFun σ :=
    let p := (appendShiftPermEquiv m).symm σ
    (ih.symm p.1, p.2)
  left_inv := fun ⟨ρ₀, v⟩ ↦ by
    have h : (appendShiftPermEquiv m).symm (appendShiftPerm (ih ρ₀) v) = (ih ρ₀, v) :=
      (appendShiftPermEquiv m).left_inv (ih ρ₀, v)
    rw [Prod.mk.injEq] at h
    dsimp only
    exact Prod.ext (by rw [h.1, ih.symm_apply_apply]) h.2
  right_inv σ := by
    dsimp only
    rw [ih.apply_symm_apply]
    exact (appendShiftPermEquiv m).right_inv σ

/-- **Mansour--Shattuck ascents-to-ascents bijection** (`\label{gth2e2}`, Section 3, line 399):
for `n : ℕ`, `ascentsToAscentsPermEquiv n : InversionSequence n ≃ Equiv.Perm (Fin n)` starts from
$\pi_1 = 1$ and, at each step $j \ge 2$ with $\ell = \rho_j$, appends $\ell$ to $\pi_{j-1}$ while
incrementing all letters $\ge \ell$ by $1$ via `Fin.succAbove`. -/
def ascentsToAscentsPermEquiv : ∀ (n : ℕ), InversionSequence n ≃ Equiv.Perm (Fin n)
  | 0 =>
      { toFun := fun _ ↦ 1
        invFun := fun _ i ↦ Fin.elim0 i
        left_inv := fun ρ ↦ Subsingleton.elim _ ρ
        right_inv := fun σ ↦ Subsingleton.elim _ σ }
  | m + 1 =>
      (snocEquiv m).trans (ascentStepEquiv m (ascentsToAscentsPermEquiv m))

/-- Evaluation of `ascentsToAscentsPermEquiv (m + 1)` on `snoc ρ v` at `i.castSucc`. -/
@[simp, grind =]
theorem ascentsToAscentsPermEquiv_snoc_castSucc {m : ℕ} (ρ : InversionSequence m)
    (v : Fin (m + 1)) (i : Fin m) :
    ascentsToAscentsPermEquiv (m + 1) (snoc ρ v) i.castSucc =
      v.succAbove (ascentsToAscentsPermEquiv m ρ i) := by
  simp [ascentsToAscentsPermEquiv, ascentStepEquiv, appendShiftPerm]

/-- Evaluation of `ascentsToAscentsPermEquiv (m + 1)` on `snoc ρ v` at `Fin.last m`. -/
@[simp, grind =]
theorem ascentsToAscentsPermEquiv_snoc_last {m : ℕ} (ρ : InversionSequence m)
    (v : Fin (m + 1)) :
    ascentsToAscentsPermEquiv (m + 1) (snoc ρ v) (Fin.last m) = v := by
  simp [ascentsToAscentsPermEquiv, ascentStepEquiv, appendShiftPerm]

private lemma ascentsToAscentsPermEquiv_snoc_eq {m : ℕ} (ρ : InversionSequence m)
    (v : Fin (m + 1)) :
    ascentsToAscentsPermEquiv (m + 1) (snoc ρ v) =
      appendShiftPerm (ascentsToAscentsPermEquiv m ρ) v := by
  simp [ascentsToAscentsPermEquiv, ascentStepEquiv]

private lemma ascentsToAscentsPermEquiv_last_and_ascentCount :
    ∀ {k : ℕ} (ρ : InversionSequence (k + 1)),
      ascentsToAscentsPermEquiv (k + 1) ρ (Fin.last k) = ρ (Fin.last k) ∧
        permAscentCount (ascentsToAscentsPermEquiv (k + 1) ρ) = ascentCount ρ
  | 0, ρ => by
    refine ⟨Fin.ext (by omega), ?_⟩
    rw [permAscentCount_one, ascentCount_one]
  | k + 1, ρ => by
    rw [← snoc_init_lastVal ρ, ascentsToAscentsPermEquiv_snoc_eq, ascentCount_snoc]
    obtain ⟨hlast, hasc⟩ := ascentsToAscentsPermEquiv_last_and_ascentCount (init ρ)
    refine ⟨by simp, ?_⟩
    rw [permAscentCount_appendShiftPerm, hasc, hlast]

/-- **Ascent-count preservation** (`\label{gth2e2}`): for every `ρ : InversionSequence n`,
`permAscentCount (ascentsToAscentsPermEquiv n ρ) = ascentCount ρ`. -/
theorem permAscentCount_ascentsToAscentsPermEquiv {n : ℕ} (ρ : InversionSequence n) :
    permAscentCount (ascentsToAscentsPermEquiv n ρ) = ascentCount ρ := by
  cases n with
  | zero => rfl
  | succ k => exact (ascentsToAscentsPermEquiv_last_and_ascentCount ρ).2

/-- **Ascent distribution on inversion sequences** (Mansour--Shattuck Section 3, line 399): for
all `n k : ℕ`, the number of inversion sequences of length `n` with `k` ascents equals the
canonical Eulerian number `Nat.eulerianNumber n k`. -/
theorem card_filter_ascentCount_eq (n k : ℕ) :
    #{ρ : InversionSequence n | ascentCount ρ = k} = Nat.eulerianNumber n k := by
  rw [← card_filter_permAscentCount_eq_eulerianNumber n k]
  refine Finset.card_bij (fun ρ _ ↦ ascentsToAscentsPermEquiv n ρ)
    (fun ρ hρ ↦ ?_)
    (fun _ _ _ _ h ↦ (ascentsToAscentsPermEquiv n).injective h)
    (fun σ hσ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
    rw [permAscentCount_ascentsToAscentsPermEquiv, hρ]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine ⟨(ascentsToAscentsPermEquiv n).symm σ, ?_,
      (ascentsToAscentsPermEquiv n).apply_symm_apply σ⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← permAscentCount_ascentsToAscentsPermEquiv, (ascentsToAscentsPermEquiv n).apply_symm_apply]
    exact hσ

/-- **Levels-plus-descents distribution on inversion sequences** (Mansour--Shattuck Section 3,
line 399): via `revComplement n`, the number of inversion sequences of length `n` with
`levelCount ρ + descentCount ρ = k` equals the canonical Eulerian number
`Nat.eulerianNumber n k`. -/
theorem card_filter_levelCount_add_descentCount_eq (n k : ℕ) :
    #{ρ : InversionSequence n | levelCount ρ + descentCount ρ = k} = Nat.eulerianNumber n k := by
  rw [← card_filter_ascentCount_eq n k]
  refine Finset.card_bij (fun ρ _ ↦ revComplement n ρ)
    (fun ρ hρ ↦ ?_)
    (fun _ _ _ _ h ↦ (revComplement n).injective h)
    (fun ρ' hρ' ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
    rw [ascentCount_revComplement, hρ]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ'
    refine ⟨revComplement n ρ', ?_, revComplement_involutive n ρ'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [levelCount_add_descentCount_revComplement, hρ']

/-- **Theorem 3.5, Equation (`\label{gth2e2}`), ascent polynomial**: over any commutative ring `R`,
for `1 ≤ n`,
$$\sum_{\rho \in I_n} t^{\mathrm{asc}(\rho)} = \sum_{k=0}^{n-1} e(n, k) t^k.$$ -/
theorem sum_pow_ascentCount_eq_sum_eulerian (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (t : R) :
    (∑ ρ : InversionSequence n, t ^ ascentCount ρ) =
      ∑ k ∈ Finset.range n, (Nat.eulerianNumber n k : R) * t ^ k := by
  have hmaps : ∀ ρ ∈ (Finset.univ : Finset (InversionSequence n)),
      ascentCount ρ ∈ Finset.range n := by
    intro ρ _
    rw [Finset.mem_range]
    have htot := levelCount_add_descentCount_add_ascentCount hn ρ
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst : ∑ ρ ∈ (Finset.univ : Finset (InversionSequence n)) with ascentCount ρ = k,
      t ^ ascentCount ρ =
      ∑ _ρ ∈ (Finset.univ : Finset (InversionSequence n)) with ascentCount _ρ = k, t ^ k :=
    Finset.sum_congr rfl fun ρ hρ ↦ by rw [(Finset.mem_filter.mp hρ).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, card_filter_ascentCount_eq n k]

/-- **Theorem 3.5, Equation (`\label{gth2e2}`), levels-plus-descents polynomial**: over any
commutative ring `R`, for `1 ≤ n`,
$$\sum_{\rho \in I_n} t^{\mathrm{lev}(\rho) + \mathrm{des}(\rho)} =
  \sum_{k=0}^{n-1} e(n, k) t^k.$$ -/
theorem sum_pow_levelCount_add_descentCount_eq_sum_eulerian (R : Type*) [CommRing R] {n : ℕ}
    (hn : 1 ≤ n) (t : R) :
    (∑ ρ : InversionSequence n, t ^ (levelCount ρ + descentCount ρ)) =
      ∑ k ∈ Finset.range n, (Nat.eulerianNumber n k : R) * t ^ k := by
  rw [← sum_pow_ascentCount_eq_sum_eulerian R hn t, ← Equiv.sum_comp (revComplement n)]
  exact Finset.sum_congr rfl fun ρ _ ↦ by rw [levelCount_add_descentCount_revComplement]

/-! #### Benchmark verification for `\label{gth2e2}` ($\rho = 12142473 \in I_8 \mapsto 46172583$) -/

/-- The benchmark inversion sequence $\rho = 12142473 \in I_8$ (0-based `01031362`) from the proof
of Theorem 3.5 (line 399) of Mansour and Shattuck. -/
def benchmarkAscentSeq : InversionSequence 8 :=
  InversionSequence.ofBound ![0, 1, 0, 3, 1, 3, 6, 2] (by decide)

/-- The benchmark permutation $\pi = 46172583 \in \mathfrak{S}_8$ (0-based `35061472`) from the
proof of Theorem 3.5 (line 399) of Mansour and Shattuck. -/
def benchmarkAscentPerm : Equiv.Perm (Fin 8) where
  toFun := ![3, 5, 0, 6, 1, 4, 7, 2]
  invFun := ![2, 4, 7, 0, 5, 1, 3, 6]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The 1-based entries of `benchmarkAscentSeq` are `![1, 2, 1, 4, 2, 4, 7, 3]`. -/
theorem entry_benchmarkAscentSeq :
    entry benchmarkAscentSeq = ![1, 2, 1, 4, 2, 4, 7, 3] := by
  ext i
  fin_cases i <;> rfl

/-- `benchmarkAscentSeq` has `4` ascents. -/
theorem ascentCount_benchmarkAscentSeq :
    ascentCount benchmarkAscentSeq = 4 := by
  decide

private def ascentSeq1 : InversionSequence 1 := fun _ ↦ 0
private def ascentSeq2 : InversionSequence 2 := snoc ascentSeq1 1
private def ascentSeq3 : InversionSequence 3 := snoc ascentSeq2 0
private def ascentSeq4 : InversionSequence 4 := snoc ascentSeq3 3
private def ascentSeq5 : InversionSequence 5 := snoc ascentSeq4 1
private def ascentSeq6 : InversionSequence 6 := snoc ascentSeq5 3
private def ascentSeq7 : InversionSequence 7 := snoc ascentSeq6 6
private def ascentSeq8 : InversionSequence 8 := snoc ascentSeq7 2

private lemma benchmarkAscentSeq_eq_snoc : benchmarkAscentSeq = ascentSeq8 := by
  ext i
  fin_cases i <;> rfl

/-- Under `ascentsToAscentsPermEquiv 8`, `benchmarkAscentSeq` maps to `benchmarkAscentPerm`
($46172583 \in \mathfrak{S}_8$), matching line 399 of Mansour and Shattuck. -/
theorem ascentsToAscentsPermEquiv_benchmarkAscentSeq :
    ascentsToAscentsPermEquiv 8 benchmarkAscentSeq = benchmarkAscentPerm := by
  rw [benchmarkAscentSeq_eq_snoc]
  have h1 : ascentsToAscentsPermEquiv 1 ascentSeq1 = 1 := Subsingleton.elim _ _
  have h2 : ascentsToAscentsPermEquiv 2 ascentSeq2 = appendShiftPerm 1 1 := by
    rw [ascentSeq2, ascentsToAscentsPermEquiv_snoc_eq, h1]
  have h3 : ascentsToAscentsPermEquiv 3 ascentSeq3 =
      appendShiftPerm (ascentsToAscentsPermEquiv 2 ascentSeq2) 0 :=
    ascentsToAscentsPermEquiv_snoc_eq ascentSeq2 0
  have h4 : ascentsToAscentsPermEquiv 4 ascentSeq4 =
      appendShiftPerm (ascentsToAscentsPermEquiv 3 ascentSeq3) 3 :=
    ascentsToAscentsPermEquiv_snoc_eq ascentSeq3 3
  have h5 : ascentsToAscentsPermEquiv 5 ascentSeq5 =
      appendShiftPerm (ascentsToAscentsPermEquiv 4 ascentSeq4) 1 :=
    ascentsToAscentsPermEquiv_snoc_eq ascentSeq4 1
  have h6 : ascentsToAscentsPermEquiv 6 ascentSeq6 =
      appendShiftPerm (ascentsToAscentsPermEquiv 5 ascentSeq5) 3 :=
    ascentsToAscentsPermEquiv_snoc_eq ascentSeq5 3
  have h7 : ascentsToAscentsPermEquiv 7 ascentSeq7 =
      appendShiftPerm (ascentsToAscentsPermEquiv 6 ascentSeq6) 6 :=
    ascentsToAscentsPermEquiv_snoc_eq ascentSeq6 6
  have h8 : ascentsToAscentsPermEquiv 8 ascentSeq8 =
      appendShiftPerm (ascentsToAscentsPermEquiv 7 ascentSeq7) 2 :=
    ascentsToAscentsPermEquiv_snoc_eq ascentSeq7 2
  rw [h8, h7, h6, h5, h4, h3, h2]
  ext i
  fin_cases i <;> decide

/-- `benchmarkAscentPerm` has `4` ascents, matching line 399 of Mansour and Shattuck. -/
theorem permAscentCount_benchmarkAscentPerm :
    permAscentCount benchmarkAscentPerm = 4 := by
  decide

end AscentsToAscents

end Papers.arxiv_2203_07532
