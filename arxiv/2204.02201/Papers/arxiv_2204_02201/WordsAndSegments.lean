module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geyang Wang, Qi Wang, "On the size
   distribution of Levenshtein balls with radius one", arXiv:2204.02201 (2024-02-23 revision),
   https://arxiv.org/abs/2204.02201. Original paper copyright (c) 2022–2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Words, Runs, and Alternating Segments in $\mathbb{Z}_m^n$

This module formalizes Section 2 (Preliminaries, first part) of Geyang Wang and Qi Wang,
*"On the size distribution of the fixed-length Levenshtein balls with radius one"*
(`arXiv:2204.02201`, 2024-02-23 revision):

1. **$m$-ary words and subwords (`Word`, `subword`, `prefixWord`, `suffixWord`, `appendWord`,
   `snocWord`, `initWord`, `lastSymbol`, `revWord`)**:
   sequences $\boldsymbol{x} \in \mathbb{Z}_m^n$ modeled as `Fin n → Fin m`, together with
   contiguous subsegments $\boldsymbol{x}_{[i,j]}$, prefix/suffix decomposition, single-symbol
   extension, and reversal.
2. **Runs and run counts (`IsConstSegment`, `IsRun`, `runs`, `numRuns`, `adjNeFinset`)**:
   maximal constant contiguous segments of a word $\boldsymbol{x}$, the run count
   $\rho(\boldsymbol{x})$, its transition-count formula
   $\rho(\boldsymbol{x}) = 1 + \#\{k < n - 1 \mid x_k \ne x_{k+1}\}$, and prefix/suffix splitting
   formulas.
3. **Alternating segments (`IsAltSegment`, `IsMaxAltSegment`, `altSegments`, `numAltSegments`,
   `altSegLen`, `sumAltSegLen`, `sumAltSegLenSq`, `firstAltLen`, `lastAltLen`)**:
   maximal contiguous segments of the form $abab\dots ab$ or $abab\dots ba$ ($a \ne b$), the count
   $a(\boldsymbol{x})$ of alternating segments, the lengths $h(\boldsymbol{x})$ and
   $t(\boldsymbol{x})$ of the first and last alternating segments, the binary identity
   $\rho(\boldsymbol{x}) + a(\boldsymbol{x}) = n + 1$ for $\boldsymbol{x} \in \mathbb{Z}_2^n$,
   and the concrete verification of Example 2.1 ($\boldsymbol{x} = 001100101 \in \mathbb{Z}_2^9$).

## Main declarations

* `Papers.arxiv_2204_02201.Word`: $m$-ary words of length $n$ (`Fin n → Fin m`).
* `Papers.arxiv_2204_02201.subword`, `Papers.arxiv_2204_02201.prefixWord`,
  `Papers.arxiv_2204_02201.suffixWord`, `Papers.arxiv_2204_02201.appendWord`,
  `Papers.arxiv_2204_02201.snocWord`, `Papers.arxiv_2204_02201.revWord`.
* `Papers.arxiv_2204_02201.IsConstSegment`, `Papers.arxiv_2204_02201.IsRun`,
  `Papers.arxiv_2204_02201.runs`, `Papers.arxiv_2204_02201.numRuns`.
* `Papers.arxiv_2204_02201.IsAltSegment`, `Papers.arxiv_2204_02201.IsMaxAltSegment`,
  `Papers.arxiv_2204_02201.altSegments`, `Papers.arxiv_2204_02201.numAltSegments`,
  `Papers.arxiv_2204_02201.altSegLen`, `Papers.arxiv_2204_02201.sumAltSegLen`,
  `Papers.arxiv_2204_02201.sumAltSegLenSq`, `Papers.arxiv_2204_02201.firstAltLen`,
  `Papers.arxiv_2204_02201.lastAltLen`.
* `Papers.arxiv_2204_02201.numRuns_add_numAltSegments_binary`.
* `Papers.arxiv_2204_02201.exampleWord`,
  `Papers.arxiv_2204_02201.numRuns_exampleWord`,
  `Papers.arxiv_2204_02201.numAltSegments_exampleWord`,
  `Papers.arxiv_2204_02201.firstAltLen_exampleWord`,
  `Papers.arxiv_2204_02201.lastAltLen_exampleWord`.

## Source correspondence

* `fllball_arxiv.tex`, Section 2,
  lines 112–120 (notations, runs $\rho(\boldsymbol{x})$, alternating segments $a(\boldsymbol{x})$,
  $h(\boldsymbol{x})$, $t(\boldsymbol{x})$, and Example 2.1).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_02201

open Finset

/-! ### 1. Words, Subwords, Prefix/Suffix Splitting, and Reversal -/

/-- An $m$-ary word (sequence) of length $n$ over the alphabet $\mathbb{Z}_m = \{0, \dots, m-1\}$,
modeled as `Fin n → Fin m`. -/
@[nolint defsWithUnderscore]
abbrev Word (m n : ℕ) : Type := Fin n → Fin m

/-- The contiguous subsegment $\boldsymbol{x}_{[i, j]}$ (0-indexed from `i` of length `len`,
under `i + len ≤ n`) of a word `x : Word m n`. -/
@[expose, nolint defsWithUnderscore]
def subword {m n : ℕ} (x : Word m n) (i len : ℕ) (h : i + len ≤ n) : Word m len :=
  fun k ↦ x ⟨i + k.1, by omega⟩

/-- Pointwise evaluation of `subword`. -/
@[simp, grind =]
theorem subword_apply {m n : ℕ} (x : Word m n) (i len : ℕ) (h : i + len ≤ n) (k : Fin len) :
    subword x i len h k = x ⟨i + k.1, by omega⟩ :=
  rfl

/-- The length-`i` prefix $\boldsymbol{x}_{[1, i]}$ of `x : Word m n` for `i ≤ n`. -/
@[expose, nolint defsWithUnderscore]
def prefixWord {m n : ℕ} (x : Word m n) (i : ℕ) (hi : i ≤ n) : Word m i :=
  fun k ↦ x ⟨k.1, by omega⟩

/-- Definitional unfolding of `prefixWord`. -/
theorem prefixWord_def {m n : ℕ} (x : Word m n) (i : ℕ) (hi : i ≤ n) :
    prefixWord x i hi = fun k ↦ x ⟨k.1, by omega⟩ :=
  rfl

/-- Pointwise evaluation of `prefixWord`. -/
@[simp, grind =]
theorem prefixWord_apply {m n : ℕ} (x : Word m n) (i : ℕ) (hi : i ≤ n) (k : Fin i) :
    prefixWord x i hi k = x ⟨k.1, by omega⟩ :=
  rfl

/-- The length-`(n - i)` suffix $\boldsymbol{x}_{[i+1, n]}$ of `x : Word m n` for `i ≤ n`. -/
@[expose, nolint defsWithUnderscore]
def suffixWord {m n : ℕ} (x : Word m n) (i : ℕ) (hi : i ≤ n) : Word m (n - i) :=
  fun k ↦ x ⟨i + k.1, by omega⟩

/-- Definitional unfolding of `suffixWord`. -/
theorem suffixWord_def {m n : ℕ} (x : Word m n) (i : ℕ) (hi : i ≤ n) :
    suffixWord x i hi = fun k ↦ x ⟨i + k.1, by omega⟩ :=
  rfl

/-- Pointwise evaluation of `suffixWord`. -/
@[simp, grind =]
theorem suffixWord_apply {m n : ℕ} (x : Word m n) (i : ℕ) (hi : i ≤ n) (k : Fin (n - i)) :
    suffixWord x i hi k = x ⟨i + k.1, by omega⟩ :=
  rfl

/-- Concatenation of a word `u : Word m n₁` and a word `v : Word m n₂` into `Word m (n₁ + n₂)`. -/
@[nolint defsWithUnderscore]
def appendWord {m n₁ n₂ : ℕ} (u : Word m n₁) (v : Word m n₂) : Word m (n₁ + n₂) :=
  fun k ↦ if h : k.1 < n₁ then u ⟨k.1, h⟩ else v ⟨k.1 - n₁, by omega⟩

/-- Evaluating `appendWord u v` at an index `k < n₁`. -/
@[simp]
theorem appendWord_apply_left {m n₁ n₂ : ℕ} (u : Word m n₁) (v : Word m n₂)
    {k : Fin (n₁ + n₂)} (hk : k.1 < n₁) :
    appendWord u v k = u ⟨k.1, hk⟩ := by
  simp [appendWord, hk]

/-- Evaluating `appendWord u v` at an index `k ≥ n₁`. -/
@[simp]
theorem appendWord_apply_right {m n₁ n₂ : ℕ} (u : Word m n₁) (v : Word m n₂)
    {k : Fin (n₁ + n₂)} (hk : n₁ ≤ k.1) :
    appendWord u v k = v ⟨k.1 - n₁, by omega⟩ := by
  have hnot : ¬ k.1 < n₁ := by omega
  simp [appendWord, hnot]

/-- Appending a single symbol `a : Fin m` at the end of `x : Word m n` to form `Word m (n + 1)`. -/
@[nolint defsWithUnderscore]
def snocWord {m n : ℕ} (x : Word m n) (a : Fin m) : Word m (n + 1) :=
  Fin.snoc x a

/-- Evaluating `snocWord x a` at `k.castSucc` returns `x k`. -/
@[simp, grind =]
theorem snocWord_castSucc {m n : ℕ} (x : Word m n) (a : Fin m) (k : Fin n) :
    snocWord x a k.castSucc = x k :=
  Fin.snoc_castSucc (α := fun _ ↦ Fin m) a x k

/-- Evaluating `snocWord x a` at `Fin.last n` returns `a`. -/
@[simp, grind =]
theorem snocWord_last {m n : ℕ} (x : Word m n) (a : Fin m) :
    snocWord x a (Fin.last n) = a :=
  Fin.snoc_last (α := fun _ ↦ Fin m) a x

/-- The initial prefix of length `n` of a word `x : Word m (n + 1)`. -/
@[expose, nolint defsWithUnderscore]
def initWord {m n : ℕ} (x : Word m (n + 1)) : Word m n :=
  Fin.init x

/-- Pointwise evaluation of `initWord`. -/
@[simp, grind =]
theorem initWord_apply {m n : ℕ} (x : Word m (n + 1)) (k : Fin n) :
    initWord x k = x k.castSucc :=
  rfl

/-- The last symbol of a word `x : Word m (n + 1)`. -/
@[expose, nolint defsWithUnderscore]
def lastSymbol {m n : ℕ} (x : Word m (n + 1)) : Fin m :=
  x (Fin.last n)

/-- Pointwise unfolding of `lastSymbol`. -/
@[simp, grind =]
theorem lastSymbol_eq {m n : ℕ} (x : Word m (n + 1)) :
    lastSymbol x = x (Fin.last n) :=
  rfl

@[simp]
theorem initWord_snocWord {m n : ℕ} (x : Word m n) (a : Fin m) :
    initWord (snocWord x a) = x :=
  Fin.init_snoc (α := fun _ ↦ Fin m) a x

theorem lastSymbol_snocWord {m n : ℕ} (x : Word m n) (a : Fin m) :
    lastSymbol (snocWord x a) = a :=
  Fin.snoc_last (α := fun _ ↦ Fin m) a x

theorem snocWord_initWord_lastSymbol {m n : ℕ} (x : Word m (n + 1)) :
    snocWord (initWord x) (lastSymbol x) = x :=
  Fin.snoc_init_self (α := fun _ ↦ Fin m) x

/-- Equivalence decomposing `Word m (n + 1)` into `Word m n × Fin m` via `(initWord, lastSymbol)`
and `snocWord`. -/
@[expose, nolint defsWithUnderscore]
def snocEquiv (m n : ℕ) : Word m n × Fin m ≃ Word m (n + 1) where
  toFun p := snocWord p.1 p.2
  invFun x := (initWord x, lastSymbol x)
  left_inv p := Prod.ext (initWord_snocWord p.1 p.2) (lastSymbol_snocWord p.1 p.2)
  right_inv x := snocWord_initWord_lastSymbol x

/-- Reversal of a word `x : Word m n`, mapping index `k` to `x (Fin.rev k)`. -/
@[expose, nolint defsWithUnderscore]
def revWord {m n : ℕ} (x : Word m n) : Word m n :=
  fun k ↦ x k.rev

/-- Pointwise evaluation of `revWord`. -/
@[simp, grind =]
theorem revWord_apply {m n : ℕ} (x : Word m n) (k : Fin n) :
    revWord x k = x k.rev :=
  rfl

/-- Word reversal is an involution. -/
@[simp]
theorem revWord_revWord {m n : ℕ} (x : Word m n) :
    revWord (revWord x) = x := by
  funext k
  simp [Fin.rev_rev]

/-- Self-inverse equivalence on `Word m n` given by `revWord`. -/
@[expose, nolint defsWithUnderscore]
def revWordEquiv (m n : ℕ) : Word m n ≃ Word m n where
  toFun := revWord
  invFun := revWord
  left_inv := revWord_revWord
  right_inv := revWord_revWord

@[simp]
theorem prefixWord_snocWord_self {m n : ℕ} (x : Word m n) (a : Fin m) :
    prefixWord (snocWord x a) n (Nat.le_succ n) = x := by
  funext k
  change snocWord x a k.castSucc = x k
  exact snocWord_castSucc x a k

/-! ### 2. Constant Segments, Maximal Runs, and $\rho(\boldsymbol{x})$ -/

/-- A contiguous segment $[i, j]$ ($0 \le i \le j < n$) of `x : Word m n` is constant if all
adjacent symbols in $[i, j]$ are equal. -/
@[expose, nolint defsWithUnderscore]
def IsConstSegment {m n : ℕ} (x : Word m n) (i j : ℕ) : Prop :=
  i ≤ j ∧ j < n ∧
    ∀ (k₁ k₂ : Fin n), i ≤ k₁.1 → k₂.1 ≤ j → k₂.1 = k₁.1 + 1 → x k₁ = x k₂

@[nolint defsWithUnderscore]
instance instDecidableIsConstSegment {m n : ℕ} (x : Word m n) (i j : ℕ) :
    Decidable (IsConstSegment x i j) := by
  unfold IsConstSegment
  infer_instance

/-- A contiguous segment $[i, j]$ of `x : Word m n` is a **run** if it is a maximal constant
segment, i.e., `IsConstSegment x i j` holds and neither $[i-1, j]$ (when $i > 0$) nor
$[i, j+1]$ (when $j + 1 < n$) is constant. -/
@[expose, nolint defsWithUnderscore]
def IsRun {m n : ℕ} (x : Word m n) (i j : ℕ) : Prop :=
  IsConstSegment x i j ∧
    (0 < i → ¬ IsConstSegment x (i - 1) j) ∧
    (j + 1 < n → ¬ IsConstSegment x i (j + 1))

@[nolint defsWithUnderscore]
instance instDecidableIsRun {m n : ℕ} (x : Word m n) (i j : ℕ) :
    Decidable (IsRun x i j) := by
  unfold IsRun
  infer_instance

/-- The finite set of all runs $(i, j)$ of `x : Word m n`. -/
@[expose, nolint defsWithUnderscore]
def runs {m n : ℕ} (x : Word m n) : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n).filter fun p ↦ IsRun x p.1 p.2

@[simp, grind =]
theorem mem_runs_iff {m n : ℕ} (x : Word m n) (p : ℕ × ℕ) :
    p ∈ runs x ↔ IsRun x p.1 p.2 := by
  rw [runs, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by linarith [h.1.1, h.1.2.1], h.1.2.1⟩, h⟩⟩

/-- The number of runs $\rho(\boldsymbol{x})$ in a word `x : Word m n`. -/
@[expose, nolint defsWithUnderscore]
def numRuns {m n : ℕ} (x : Word m n) : ℕ :=
  (runs x).card

/-- Definitional unfolding of `numRuns`. -/
theorem numRuns_def {m n : ℕ} (x : Word m n) :
    numRuns x = (runs x).card :=
  rfl

private lemma isConstSegment_self {m n : ℕ} (x : Word m n) {i : ℕ} (hi : i < n) :
    IsConstSegment x i i :=
  ⟨le_rfl, hi, fun _ _ _ _ _ ↦ by omega⟩

private lemma isConstSegment_mono {m n : ℕ} {x : Word m n} {i₁ j₁ i₂ j₂ : ℕ}
    (h : IsConstSegment x i₁ j₁) (hi : i₁ ≤ i₂) (hj : j₂ ≤ j₁) (hij : i₂ ≤ j₂) :
    IsConstSegment x i₂ j₂ :=
  ⟨hij, Nat.lt_of_le_of_lt hj h.2.1, fun k₁ k₂ hk₁ hk₂ hstep ↦
    h.2.2 k₁ k₂ (hi.trans hk₁) (hk₂.trans hj) hstep⟩

private lemma isConstSegment_succ_right_iff {m n : ℕ} {x : Word m n} {i j : ℕ}
    (h : IsConstSegment x i j) (hj : j + 1 < n) :
    IsConstSegment x i (j + 1) ↔ x ⟨j, by omega⟩ = x ⟨j + 1, hj⟩ := by
  have hij := h.1
  have hj_lt : j < n := Nat.lt_trans (Nat.lt_succ_self j) hj
  refine ⟨fun h' ↦ h'.2.2 ⟨j, hj_lt⟩ ⟨j + 1, hj⟩ hij le_rfl rfl, fun heq ↦ ?_⟩
  refine ⟨by omega, hj, fun k₁ k₂ hk₁ hk₂ hstep ↦ ?_⟩
  by_cases hk₂_le : k₂.1 ≤ j
  · exact h.2.2 k₁ k₂ hk₁ hk₂_le hstep
  · have hk₁_eq : k₁ = ⟨j, hj_lt⟩ := Fin.ext (by dsimp; omega)
    have hk₂_eq : k₂ = ⟨j + 1, hj⟩ := Fin.ext (by dsimp; omega)
    exact (congrArg x hk₁_eq).trans (heq.trans (congrArg x hk₂_eq).symm)

private lemma isConstSegment_pred_left_iff {m n : ℕ} {x : Word m n} {i j : ℕ}
    (h : IsConstSegment x i j) (hi : 0 < i) :
    IsConstSegment x (i - 1) j ↔
      x ⟨i - 1, Nat.lt_trans (Nat.sub_lt hi Nat.one_pos) (Nat.lt_of_le_of_lt h.1 h.2.1)⟩ =
        x ⟨i, Nat.lt_of_le_of_lt h.1 h.2.1⟩ := by
  have hij := h.1
  have hjn := h.2.1
  have hi_lt : i < n := Nat.lt_of_le_of_lt hij hjn
  have hi1_lt : i - 1 < n := Nat.lt_trans (Nat.sub_lt hi Nat.one_pos) hi_lt
  refine ⟨fun h' ↦ h'.2.2 ⟨i - 1, hi1_lt⟩ ⟨i, hi_lt⟩ le_rfl hij (by dsimp; omega),
    fun heq ↦ ?_⟩
  refine ⟨by omega, hjn, fun k₁ k₂ hk₁ hk₂ hstep ↦ ?_⟩
  by_cases hk₁_ge : i ≤ k₁.1
  · exact h.2.2 k₁ k₂ hk₁_ge hk₂ hstep
  · have hk₁_eq : k₁ = ⟨i - 1, hi1_lt⟩ := Fin.ext (by dsimp; omega)
    have hk₂_eq : k₂ = ⟨i, hi_lt⟩ := Fin.ext (by dsimp; omega)
    exact (congrArg x hk₁_eq).trans (heq.trans (congrArg x hk₂_eq).symm)

private lemma isRun_right_unique {m n : ℕ} {x : Word m n} {i j₁ j₂ : ℕ}
    (h₁ : IsRun x i j₁) (h₂ : IsRun x i j₂) : j₁ = j₂ := by
  have hij₁ := h₁.1.1
  have hij₂ := h₂.1.1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hj₁ : j₁ + 1 < n := Nat.lt_of_le_of_lt hlt h₂.1.2.1
    exact h₁.2.2 hj₁ (isConstSegment_mono h₂.1 le_rfl hlt (by omega))
  · have hj₂ : j₂ + 1 < n := Nat.lt_of_le_of_lt hgt h₁.1.2.1
    exact h₂.2.2 hj₂ (isConstSegment_mono h₁.1 le_rfl hgt (by omega))

private def constRightEnd {m n : ℕ} (x : Word m n) (i : ℕ) : ℕ :=
  i + ((Finset.Ico i n).filter fun j ↦ IsConstSegment x i j).card - 1

private lemma isConstSegment_constRightEnd {m n : ℕ} (x : Word m n) {i : ℕ} (hi : i < n) :
    IsConstSegment x i (constRightEnd x i) ∧
      (constRightEnd x i + 1 < n → ¬ IsConstSegment x i (constRightEnd x i + 1)) := by
  set S := (Finset.Ico i n).filter fun j ↦ IsConstSegment x i j
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hi⟩,
    isConstSegment_self x hi⟩
  have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨i, hiS⟩
  have hS_le : S.card ≤ n - i :=
    (Finset.card_filter_le _ _).trans (by simp [Nat.card_Ico])
  have hclosed : ∀ j₁ j₂, i ≤ j₁ → j₁ ≤ j₂ → j₂ ∈ S → j₁ ∈ S := by
    intro j₁ j₂ hij₁ hj₁₂ hj₂
    have hj₂' := (Finset.mem_filter.mp hj₂).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hij₁, Nat.lt_of_le_of_lt hj₁₂ hj₂'.2.1⟩,
      isConstSegment_mono hj₂' le_rfl hj₁₂ hij₁⟩
  have hS_eq : S = Finset.Ico i (i + S.card) := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      rw [Finset.mem_Ico]
      have hij : i ≤ j := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).1
      refine ⟨hij, ?_⟩
      have hsub : Finset.Ico i (j + 1) ⊆ S := fun k hk ↦
        hclosed k j (Finset.mem_Ico.mp hk).1 (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2) hj
      have hcard := Finset.card_le_card hsub
      rw [Nat.card_Ico] at hcard
      omega
    · rw [Nat.card_Ico, Nat.add_sub_cancel_left]
  have hR_eq : constRightEnd x i = i + S.card - 1 := rfl
  have hR_mem : constRightEnd x i ∈ S := by
    rw [hS_eq, Finset.mem_Ico]
    omega
  refine ⟨(Finset.mem_filter.mp hR_mem).2, fun hlt hnext ↦ ?_⟩
  have hnext_mem : constRightEnd x i + 1 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hlt⟩, hnext⟩
  rw [hS_eq, Finset.mem_Ico] at hnext_mem
  omega

/-- Predicate characterizing indices `i < n` that begin a new maximal constant run of `x`. -/
@[expose, nolint defsWithUnderscore]
def IsRunStart {m n : ℕ} (x : Word m n) (i : ℕ) : Prop :=
  ∃ hi : i < n, ∀ h0 : 0 < i, x ⟨i - 1, by omega⟩ ≠ x ⟨i, hi⟩

@[nolint defsWithUnderscore]
instance instDecidableIsRunStart {m n : ℕ} (x : Word m n) (i : ℕ) :
    Decidable (IsRunStart x i) := by
  unfold IsRunStart
  infer_instance

private lemma isRun_iff_constRightEnd {m n : ℕ} (x : Word m n) (i j : ℕ) :
    IsRun x i j ↔ IsRunStart x i ∧ j = constRightEnd x i := by
  constructor
  · intro h
    have hi : i < n := Nat.lt_of_le_of_lt h.1.1 h.1.2.1
    have hR := isConstSegment_constRightEnd x hi
    refine ⟨⟨hi, fun h0 heq ↦ h.2.1 h0 ((isConstSegment_pred_left_iff h.1 h0).mpr heq)⟩, ?_⟩
    exact isRun_right_unique h ⟨hR.1, fun h0 hpred ↦
      h.2.1 h0 ((isConstSegment_pred_left_iff h.1 h0).mpr
        ((isConstSegment_pred_left_iff hR.1 h0).mp hpred)), hR.2⟩
  · rintro ⟨⟨hi, hstart⟩, rfl⟩
    have hR := isConstSegment_constRightEnd x hi
    exact ⟨hR.1, fun h0 hpred ↦ hstart h0 ((isConstSegment_pred_left_iff hR.1 h0).mp hpred), hR.2⟩

private lemma runs_eq_image_isRunStart {m n : ℕ} (x : Word m n) :
    runs x = ((Finset.range n).filter (IsRunStart x)).image (fun i ↦ (i, constRightEnd x i)) := by
  ext ⟨i, j⟩
  rw [mem_runs_iff]
  dsimp only
  rw [isRun_iff_constRightEnd, Finset.mem_image]
  constructor
  · rintro ⟨hstart, rfl⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hstart.1, hstart⟩, rfl⟩
  · rintro ⟨i', hi', hpair⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    exact ⟨(Finset.mem_filter.mp hi').2, rfl⟩

/-- The number of runs equals the number of run-start indices `i < n`. -/
theorem numRuns_eq_card_isRunStart {m n : ℕ} (x : Word m n) :
    numRuns x = ((Finset.range n).filter (IsRunStart x)).card := by
  rw [numRuns_def, runs_eq_image_isRunStart, Finset.card_image_of_injective]
  intro i₁ i₂ h
  exact (Prod.mk.inj h).1

/-- The empty word has $0$ runs. -/
@[simp, grind =]
theorem numRuns_zero {m : ℕ} (x : Word m 0) : numRuns x = 0 := by
  rw [numRuns_eq_card_isRunStart]
  rfl

/-- The set of adjacent transition indices `k : Fin (n - 1)` where `x k ≠ x (k + 1)`. -/
@[expose, nolint defsWithUnderscore]
def adjNeFinset {m n : ℕ} (x : Word m n) : Finset (Fin (n - 1)) :=
  Finset.univ.filter fun k ↦ x ⟨k.1, by omega⟩ ≠ x ⟨k.1 + 1, by omega⟩

/-- Definitional unfolding of `adjNeFinset`. -/
theorem adjNeFinset_def {m n : ℕ} (x : Word m n) :
    adjNeFinset x = Finset.univ.filter fun k ↦ x ⟨k.1, by omega⟩ ≠ x ⟨k.1 + 1, by omega⟩ :=
  rfl

/-- The set of adjacent equal-pair indices `k : Fin (n - 1)` where `x k = x (k + 1)`. -/
@[nolint defsWithUnderscore]
def adjEqFinset {m n : ℕ} (x : Word m n) : Finset (Fin (n - 1)) :=
  Finset.univ.filter fun k ↦ x ⟨k.1, by omega⟩ = x ⟨k.1 + 1, by omega⟩

/-- The adjacent non-equal and adjacent equal index sets partition `Fin (n - 1)`. -/
theorem card_adjNeFinset_add_card_adjEqFinset {m n : ℕ} (x : Word m n) :
    (adjNeFinset x).card + (adjEqFinset x).card = n - 1 := by
  rw [adjNeFinset, adjEqFinset, add_comm]
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (n - 1))))
    (p := fun k : Fin (n - 1) ↦ x ⟨k.1, by omega⟩ = x ⟨k.1 + 1, by omega⟩)
  simpa using h

/-- For $n \ge 1$, the number of runs $\rho(\boldsymbol{x})$ equals $1$ plus the number of adjacent
transitions $x_k \ne x_{k+1}$ ($k \in \mathrm{Fin}(n - 1)$). -/
theorem numRuns_eq_one_add_card_adjNe {m n : ℕ} (hn : 0 < n) (x : Word m n) :
    numRuns x = 1 + (adjNeFinset x).card := by
  rw [numRuns_eq_card_isRunStart]
  have hsplit : (Finset.range n).filter (IsRunStart x) =
      insert 0 ((adjNeFinset x).image (fun k ↦ k.1 + 1)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, IsRunStart, Finset.mem_insert,
      Finset.mem_image, adjNeFinset, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hi, _, hstart⟩
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · exact Or.inl rfl
      · right
        refine ⟨⟨i - 1, by omega⟩, ?_, by dsimp; omega⟩
        have hne := hstart hpos
        convert hne using 2; ext; dsimp; omega
    · rintro (rfl | ⟨k, hne, rfl⟩)
      · exact ⟨hn, hn, fun h0 ↦ by omega⟩
      · refine ⟨by omega, by omega, fun _ ↦ ?_⟩
        convert hne using 2; ext; dsimp
  have hnotMem : 0 ∉ (adjNeFinset x).image (fun k ↦ k.1 + 1) := by
    simp
  rw [hsplit, Finset.card_insert_of_notMem hnotMem, Nat.add_comm 1,
    Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by omega))]

/-- Every length-$1$ word has $\rho(\boldsymbol{x}) = 1$. -/
@[simp, grind =]
theorem numRuns_one {m : ℕ} (x : Word m 1) : numRuns x = 1 := by
  rw [numRuns_eq_one_add_card_adjNe Nat.one_pos x]
  have hle : (adjNeFinset x).card ≤ Fintype.card (Fin (1 - 1)) := Finset.card_le_univ _
  simp only [Nat.sub_self, Fintype.card_fin, Nat.le_zero] at hle
  omega

/-- For $n \ge 1$, every word has at least $1$ run: $1 \le \rho(\boldsymbol{x})$. -/
theorem one_le_numRuns {m n : ℕ} (hn : 0 < n) (x : Word m n) : 1 ≤ numRuns x := by
  rw [numRuns_eq_one_add_card_adjNe hn x]
  omega

/-- The number of runs of `x : Word m n` never exceeds `n`. -/
theorem numRuns_le_length {m n : ℕ} (x : Word m n) : numRuns x ≤ n := by
  rw [numRuns_eq_card_isRunStart]
  exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])

/-- Appending a symbol `a` to `x : Word m (n + 1)` preserves `numRuns` when `x (Fin.last n) = a`
and increments `numRuns` by $1$ when `x (Fin.last n) ≠ a`. -/
theorem numRuns_snocWord {m n : ℕ} (x : Word m (n + 1)) (a : Fin m) :
    numRuns (snocWord x a) =
      numRuns x + if x (Fin.last n) = a then 0 else 1 := by
  rw [numRuns_eq_card_isRunStart (snocWord x a), numRuns_eq_card_isRunStart x]
  rw [Finset.range_add_one, Finset.filter_insert]
  have hrest :
      (Finset.range (n + 1)).filter (IsRunStart (snocWord x a)) =
        (Finset.range (n + 1)).filter (IsRunStart x) := by
    refine Finset.filter_congr fun i hi ↦ ?_
    have hi_lt : i < n + 1 := Finset.mem_range.mp hi
    have hi_lt' : i < n + 1 + 1 := by omega
    simp only [IsRunStart, hi_lt, hi_lt', exists_true_left]
    refine forall_congr' fun h0 ↦ ?_
    have h1 : snocWord x a ⟨i - 1, by omega⟩ = x ⟨i - 1, by omega⟩ :=
      snocWord_castSucc x a ⟨i - 1, by omega⟩
    have h2 : snocWord x a ⟨i, hi_lt'⟩ = x ⟨i, hi_lt⟩ :=
      snocWord_castSucc x a ⟨i, hi_lt⟩
    rw [h1, h2]
  rw [hrest]
  have hlast : IsRunStart (snocWord x a) (n + 1) ↔ x (Fin.last n) ≠ a := by
    simp only [IsRunStart, Nat.lt_succ_self (n + 1), exists_true_left, Nat.succ_pos n,
      forall_true_left, Nat.add_sub_cancel]
    have h1 : snocWord x a ⟨n, by omega⟩ = x (Fin.last n) :=
      snocWord_castSucc x a (Fin.last n)
    have h2 : snocWord x a ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ = a :=
      snocWord_last x a
    rw [h1, h2]
  by_cases heq : x (Fin.last n) = a
  · have hnot : ¬ IsRunStart (snocWord x a) (n + 1) := by
      rw [hlast]; exact not_not.mpr heq
    simp [heq, hnot]
  · have hyes : IsRunStart (snocWord x a) (n + 1) := by
      rw [hlast]; exact heq
    have hnotMem : n + 1 ∉ (Finset.range (n + 1)).filter (IsRunStart x) := by simp
    simp [heq, hyes, Finset.card_insert_of_notMem hnotMem]

/-- Splitting a word `y : Word m n'` at `i` (`1 ≤ i < n'`) into prefix `prefixWord y i` and suffix
`suffixWord y i`: if `y (i - 1) = y i`, then
$\rho(\boldsymbol{y}) = \rho(\boldsymbol{y}_{[1,i]}) + \rho(\boldsymbol{y}_{[i+1,n']}) - 1$;
if `y (i - 1) ≠ y i`, then
$\rho(\boldsymbol{y}) = \rho(\boldsymbol{y}_{[1,i]}) + \rho(\boldsymbol{y}_{[i+1,n']})$. -/
theorem numRuns_prefix_add_suffix {m n' : ℕ} (y : Word m n') {i : ℕ}
    (hi_pos : 0 < i) (hi_lt : i < n') :
    numRuns (prefixWord y i hi_lt.le) + numRuns (suffixWord y i hi_lt.le) =
      numRuns y + if y ⟨i - 1, by omega⟩ = y ⟨i, hi_lt⟩ then 1 else 0 := by
  have hsub : 0 < n' - i := Nat.sub_pos_of_lt hi_lt
  rw [numRuns_eq_card_isRunStart (prefixWord y i hi_lt.le),
    numRuns_eq_card_isRunStart (suffixWord y i hi_lt.le),
    numRuns_eq_card_isRunStart y]
  set S_all := (Finset.range n').filter (IsRunStart y)
  set S_pre := (Finset.range i).filter (IsRunStart (prefixWord y i hi_lt.le))
  set S_suf := (Finset.range (n' - i)).filter (IsRunStart (suffixWord y i hi_lt.le))
  have hS_pre_eq : S_pre = (Finset.range i).filter (IsRunStart y) := by
    refine Finset.filter_congr fun k hk ↦ ?_
    have hk_lt : k < i := Finset.mem_range.mp hk
    have hk_n : k < n' := Nat.lt_trans hk_lt hi_lt
    simp [IsRunStart, hk_lt, hk_n]
  have h0_suf : 0 ∈ S_suf := by
    simp [S_suf, IsRunStart, hsub]
  have hS_suf_erase :
      (S_suf.erase 0).image (· + i) = (Finset.Ico (i + 1) n').filter (IsRunStart y) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_erase, S_suf, Finset.mem_filter,
      Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨d, ⟨hd_ne, hd_lt, _, hd_start⟩, rfl⟩
      have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_ne
      refine ⟨⟨by omega, by omega⟩, by omega, fun _ ↦ ?_⟩
      have hne := hd_start hd_pos
      simp only [suffixWord_apply] at hne
      convert hne using 2 <;> ext <;> dsimp <;> omega
    · rintro ⟨⟨hk_ge, hk_lt⟩, _, hk_start⟩
      refine ⟨k - i, ⟨by omega, ⟨by omega, by omega, fun _ ↦ ?_⟩⟩, by omega⟩
      simp only [suffixWord_apply]
      have hne := hk_start (by omega)
      convert hne using 2 <;> ext <;> dsimp <;> omega
  have hcard_suf :
      S_suf.card = 1 + ((Finset.Ico (i + 1) n').filter (IsRunStart y)).card := by
    have h1 : (S_suf.erase 0).card + 1 = S_suf.card := Finset.card_erase_add_one h0_suf
    have h2 : ((S_suf.erase 0).image (· + i)).card = (S_suf.erase 0).card :=
      Finset.card_image_of_injective _ (fun a b h ↦ by omega)
    rw [hS_suf_erase] at h2
    omega
  have hrange_split :
      Finset.range n' = Finset.range i ∪ (insert i (Finset.Ico (i + 1) n')) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hdisj1 : Disjoint (Finset.range i) (insert i (Finset.Ico (i + 1) n')) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico] at hk1 hk2
    omega
  have hcard_all :
      S_all.card = S_pre.card +
        ((insert i (Finset.Ico (i + 1) n')).filter (IsRunStart y)).card := by
    dsimp [S_all]
    rw [hrange_split, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj1), hS_pre_eq]
  rw [hcard_all, hcard_suf, Finset.filter_insert]
  have hi_start : IsRunStart y i ↔ y ⟨i - 1, by omega⟩ ≠ y ⟨i, hi_lt⟩ := by
    simp [IsRunStart, hi_lt, hi_pos]
  by_cases heq : y ⟨i - 1, by omega⟩ = y ⟨i, hi_lt⟩
  · have hnot : ¬ IsRunStart y i := by rw [hi_start]; exact not_not.mpr heq
    simp [heq, hnot]
    omega
  · have hyes : IsRunStart y i := by rw [hi_start]; exact heq
    have hnotMem : i ∉ (Finset.Ico (i + 1) n').filter (IsRunStart y) := by simp
    simp [heq, hyes, Finset.card_insert_of_notMem hnotMem]
    omega

/-! ### 3. Alternating Segments, $a(\boldsymbol{x})$, $h(\boldsymbol{x})$, $t(\boldsymbol{x})$ -/

/-- A contiguous segment $[i, j]$ ($0 \le i \le j < n$) of `x : Word m n` is **alternating**
(of the form $abab\dots ab$ or $abab\dots ba$ with $a \ne b$) if adjacent symbols in $[i, j]$ are
distinct and symbols at distance $2$ in $[i, j]$ are equal. -/
@[expose, nolint defsWithUnderscore]
def IsAltSegment {m n : ℕ} (x : Word m n) (i j : ℕ) : Prop :=
  i ≤ j ∧ j < n ∧
    (∀ (k₁ k₂ : Fin n), i ≤ k₁.1 → k₂.1 ≤ j → k₂.1 = k₁.1 + 1 → x k₁ ≠ x k₂) ∧
    (∀ (k₁ k₂ : Fin n), i ≤ k₁.1 → k₂.1 ≤ j → k₂.1 = k₁.1 + 2 → x k₁ = x k₂)

/-- Definitional unfolding of `IsAltSegment`. -/
theorem isAltSegment_def {m n : ℕ} (x : Word m n) (i j : ℕ) :
    IsAltSegment x i j ↔
      i ≤ j ∧ j < n ∧
        (∀ (k₁ k₂ : Fin n), i ≤ k₁.1 → k₂.1 ≤ j → k₂.1 = k₁.1 + 1 → x k₁ ≠ x k₂) ∧
        (∀ (k₁ k₂ : Fin n), i ≤ k₁.1 → k₂.1 ≤ j → k₂.1 = k₁.1 + 2 → x k₁ = x k₂) :=
  Iff.rfl

@[nolint defsWithUnderscore]
instance instDecidableIsAltSegment {m n : ℕ} (x : Word m n) (i j : ℕ) :
    Decidable (IsAltSegment x i j) := by
  unfold IsAltSegment
  infer_instance

/-- A contiguous segment $[i, j]$ of `x : Word m n` is a **maximal alternating segment** if
`IsAltSegment x i j` holds and neither $[i-1, j]$ (when $i > 0$) nor $[i, j+1]$ (when
$j + 1 < n$) is alternating. -/
@[expose, nolint defsWithUnderscore]
def IsMaxAltSegment {m n : ℕ} (x : Word m n) (i j : ℕ) : Prop :=
  IsAltSegment x i j ∧
    (0 < i → ¬ IsAltSegment x (i - 1) j) ∧
    (j + 1 < n → ¬ IsAltSegment x i (j + 1))

@[nolint defsWithUnderscore]
instance instDecidableIsMaxAltSegment {m n : ℕ} (x : Word m n) (i j : ℕ) :
    Decidable (IsMaxAltSegment x i j) := by
  unfold IsMaxAltSegment
  infer_instance

/-- The finite set of all maximal alternating segments $(i, j)$ of `x : Word m n`. -/
@[expose, nolint defsWithUnderscore]
def altSegments {m n : ℕ} (x : Word m n) : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n).filter fun p ↦ IsMaxAltSegment x p.1 p.2

/-- Definitional unfolding of `altSegments`. -/
theorem altSegments_def {m n : ℕ} (x : Word m n) :
    altSegments x =
      (Finset.range n ×ˢ Finset.range n).filter fun p ↦ IsMaxAltSegment x p.1 p.2 :=
  rfl

@[simp, grind =]
theorem mem_altSegments_iff {m n : ℕ} (x : Word m n) (p : ℕ × ℕ) :
    p ∈ altSegments x ↔ IsMaxAltSegment x p.1 p.2 := by
  rw [altSegments, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by linarith [h.1.1, h.1.2.1], h.1.2.1⟩, h⟩⟩

/-- The number of alternating segments $a(\boldsymbol{x})$ in a word `x : Word m n`. -/
@[expose, nolint defsWithUnderscore]
def numAltSegments {m n : ℕ} (x : Word m n) : ℕ :=
  (altSegments x).card

/-- Definitional unfolding of `numAltSegments`. -/
theorem numAltSegments_def {m n : ℕ} (x : Word m n) :
    numAltSegments x = (altSegments x).card :=
  rfl

/-- The length $s = j - i + 1$ of a segment $p = (i, j)$. -/
@[expose, nolint defsWithUnderscore]
def altSegLen (p : ℕ × ℕ) : ℕ :=
  p.2 + 1 - p.1

/-- Definitional unfolding of `altSegLen`. -/
theorem altSegLen_def (p : ℕ × ℕ) :
    altSegLen p = p.2 + 1 - p.1 :=
  rfl

/-- Pointwise unfolding of `altSegLen`. -/
@[simp, grind =]
theorem altSegLen_mk (i j : ℕ) : altSegLen (i, j) = j + 1 - i :=
  rfl

/-- The sum $\sum_{i=1}^{a(\boldsymbol{x})} s_i$ of the lengths of all maximal alternating
segments of `x : Word m n`. -/
@[expose, nolint defsWithUnderscore]
def sumAltSegLen {m n : ℕ} (x : Word m n) : ℕ :=
  ∑ p ∈ altSegments x, altSegLen p

/-- Definitional unfolding of `sumAltSegLen`. -/
theorem sumAltSegLen_def {m n : ℕ} (x : Word m n) :
    sumAltSegLen x = ∑ p ∈ altSegments x, altSegLen p :=
  rfl

/-- The sum $\sum_{i=1}^{a(\boldsymbol{x})} s_i^2$ of the squared lengths of all maximal
alternating segments of `x : Word m n`. -/
@[expose, nolint defsWithUnderscore]
def sumAltSegLenSq {m n : ℕ} (x : Word m n) : ℕ :=
  ∑ p ∈ altSegments x, (altSegLen p) ^ 2

/-- Definitional unfolding of `sumAltSegLenSq`. -/
theorem sumAltSegLenSq_def {m n : ℕ} (x : Word m n) :
    sumAltSegLenSq x = ∑ p ∈ altSegments x, (altSegLen p) ^ 2 :=
  rfl

/-- The length $h(\boldsymbol{x})$ of the first alternating segment of `x : Word m n`. -/
@[expose, nolint defsWithUnderscore]
def firstAltLen {m n : ℕ} (x : Word m n) : ℕ :=
  ((Finset.range n).filter fun j ↦ IsAltSegment x 0 j).card

/-- Definitional unfolding of `firstAltLen`. -/
theorem firstAltLen_def {m n : ℕ} (x : Word m n) :
    firstAltLen x = ((Finset.range n).filter fun j ↦ IsAltSegment x 0 j).card :=
  rfl

/-- The length $t(\boldsymbol{x})$ of the last alternating segment of `x : Word m n`. -/
@[expose, nolint defsWithUnderscore]
def lastAltLen {m n : ℕ} (x : Word m n) : ℕ :=
  ((Finset.range n).filter fun i ↦ IsAltSegment x i (n - 1)).card

/-- Definitional unfolding of `lastAltLen`. -/
theorem lastAltLen_def {m n : ℕ} (x : Word m n) :
    lastAltLen x = ((Finset.range n).filter fun i ↦ IsAltSegment x i (n - 1)).card :=
  rfl

theorem isAltSegment_self {m n : ℕ} (x : Word m n) {i : ℕ} (hi : i < n) :
    IsAltSegment x i i :=
  ⟨le_rfl, hi, fun _ _ _ _ _ ↦ by omega, fun _ _ _ _ _ ↦ by omega⟩

theorem isAltSegment_pair {m n : ℕ} {x : Word m n} {i : ℕ} (hi : i + 1 < n) :
    IsAltSegment x i (i + 1) ↔ x ⟨i, by omega⟩ ≠ x ⟨i + 1, hi⟩ := by
  have hi_lt : i < n := Nat.lt_trans (Nat.lt_succ_self i) hi
  refine ⟨fun h ↦ h.2.2.1 ⟨i, hi_lt⟩ ⟨i + 1, hi⟩ le_rfl le_rfl rfl, fun hne ↦ ?_⟩
  refine ⟨by omega, hi, fun k₁ k₂ hk₁ hk₂ hstep ↦ ?_, fun k₁ k₂ hk₁ hk₂ hstep ↦ by omega⟩
  have hk₁_eq : k₁ = ⟨i, hi_lt⟩ := Fin.ext (by dsimp; omega)
  have hk₂_eq : k₂ = ⟨i + 1, hi⟩ := Fin.ext (by dsimp; omega)
  rw [congrArg x hk₁_eq, congrArg x hk₂_eq]
  exact hne

theorem isAltSegment_mono {m n : ℕ} {x : Word m n} {i₁ j₁ i₂ j₂ : ℕ}
    (h : IsAltSegment x i₁ j₁) (hi : i₁ ≤ i₂) (hj : j₂ ≤ j₁) (hij : i₂ ≤ j₂) :
    IsAltSegment x i₂ j₂ :=
  ⟨hij, Nat.lt_of_le_of_lt hj h.2.1,
    fun k₁ k₂ hk₁ hk₂ hstep ↦ h.2.2.1 k₁ k₂ (hi.trans hk₁) (hk₂.trans hj) hstep,
    fun k₁ k₂ hk₁ hk₂ hstep ↦ h.2.2.2 k₁ k₂ (hi.trans hk₁) (hk₂.trans hj) hstep⟩

/-- **Overlap union lemma for alternating segments**: if two alternating segments $[i_1, j_1]$ and
$[i_2, j_2]$ overlap in at least $2$ positions ($\max(i_1, i_2) + 1 \le \min(j_1, j_2)$), then
their union $[\min(i_1, i_2), \max(j_1, j_2)]$ is also alternating. -/
theorem isAltSegment_union_of_overlap {m n : ℕ} {x : Word m n} {i₁ j₁ i₂ j₂ : ℕ}
    (h₁ : IsAltSegment x i₁ j₁) (h₂ : IsAltSegment x i₂ j₂)
    (hover : max i₁ i₂ + 1 ≤ min j₁ j₂) :
    IsAltSegment x (min i₁ i₂) (max j₁ j₂) := by
  refine ⟨by omega, max_lt h₁.2.1 h₂.2.1, fun k₁ k₂ hk₁ hk₂ hstep ↦ ?_,
    fun k₁ k₂ hk₁ hk₂ hstep ↦ ?_⟩
  · have hcases : (i₁ ≤ k₁.1 ∧ k₂.1 ≤ j₁) ∨ (i₂ ≤ k₁.1 ∧ k₂.1 ≤ j₂) := by omega
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact h₁.2.2.1 k₁ k₂ ha hb hstep
    · exact h₂.2.2.1 k₁ k₂ ha hb hstep
  · have hcases : (i₁ ≤ k₁.1 ∧ k₂.1 ≤ j₁) ∨ (i₂ ≤ k₁.1 ∧ k₂.1 ≤ j₂) := by omega
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact h₁.2.2.2 k₁ k₂ ha hb hstep
    · exact h₂.2.2.2 k₁ k₂ ha hb hstep

theorem isAltSegment_succ_right_iff {m n : ℕ} {x : Word m n} {i j : ℕ}
    (h : IsAltSegment x i j) (hj : j + 1 < n) :
    IsAltSegment x i (j + 1) ↔
      x ⟨j, by omega⟩ ≠ x ⟨j + 1, hj⟩ ∧
        (∀ hlt : i < j, x ⟨j - 1, by omega⟩ = x ⟨j + 1, hj⟩) := by
  have hij := h.1
  have hj_lt : j < n := Nat.lt_trans (Nat.lt_succ_self j) hj
  constructor
  · intro h'
    refine ⟨h'.2.2.1 ⟨j, hj_lt⟩ ⟨j + 1, hj⟩ hij le_rfl rfl, fun hlt ↦ ?_⟩
    exact h'.2.2.2 ⟨j - 1, by omega⟩ ⟨j + 1, hj⟩ (by dsimp; omega) le_rfl (by dsimp; omega)
  · rintro ⟨hne, heq2⟩
    refine ⟨by omega, hj, fun k₁ k₂ hk₁ hk₂ hstep ↦ ?_, fun k₁ k₂ hk₁ hk₂ hstep ↦ ?_⟩
    · by_cases hk₂_le : k₂.1 ≤ j
      · exact h.2.2.1 k₁ k₂ hk₁ hk₂_le hstep
      · have hk₁_eq : k₁ = ⟨j, hj_lt⟩ := Fin.ext (by dsimp; omega)
        have hk₂_eq : k₂ = ⟨j + 1, hj⟩ := Fin.ext (by dsimp; omega)
        rw [congrArg x hk₁_eq, congrArg x hk₂_eq]
        exact hne
    · by_cases hk₂_le : k₂.1 ≤ j
      · exact h.2.2.2 k₁ k₂ hk₁ hk₂_le hstep
      · have hlt : i < j := by omega
        have hj1_lt : j - 1 < n := Nat.lt_of_le_of_lt (Nat.sub_le j 1) hj_lt
        have hk₁_eq : k₁ = ⟨j - 1, hj1_lt⟩ := Fin.ext (by dsimp; omega)
        have hk₂_eq : k₂ = ⟨j + 1, hj⟩ := Fin.ext (by dsimp; omega)
        rw [congrArg x hk₁_eq, congrArg x hk₂_eq]
        exact heq2 hlt

theorem isAltSegment_pred_left_iff {m n : ℕ} {x : Word m n} {i j : ℕ}
    (h : IsAltSegment x i j) (hi : 0 < i) :
    IsAltSegment x (i - 1) j ↔
      x ⟨i - 1, Nat.lt_trans (Nat.sub_lt hi Nat.one_pos) (Nat.lt_of_le_of_lt h.1 h.2.1)⟩ ≠
        x ⟨i, Nat.lt_of_le_of_lt h.1 h.2.1⟩ ∧
        (∀ hlt : i < j,
          x ⟨i - 1, Nat.lt_trans (Nat.sub_lt hi Nat.one_pos) (Nat.lt_of_le_of_lt h.1 h.2.1)⟩ =
            x ⟨i + 1, Nat.lt_of_le_of_lt hlt h.2.1⟩) := by
  have hij := h.1
  have hjn := h.2.1
  have hi_lt : i < n := Nat.lt_of_le_of_lt hij hjn
  have hi1_lt : i - 1 < n := Nat.lt_trans (Nat.sub_lt hi Nat.one_pos) hi_lt
  constructor
  · intro h'
    refine ⟨h'.2.2.1 ⟨i - 1, hi1_lt⟩ ⟨i, hi_lt⟩ le_rfl hij (by dsimp; omega), fun hlt ↦ ?_⟩
    exact h'.2.2.2 ⟨i - 1, hi1_lt⟩ ⟨i + 1, Nat.lt_of_le_of_lt hlt hjn⟩
      le_rfl (by dsimp; omega) (by dsimp; omega)
  · rintro ⟨hne, heq2⟩
    refine ⟨by omega, hjn, fun k₁ k₂ hk₁ hk₂ hstep ↦ ?_, fun k₁ k₂ hk₁ hk₂ hstep ↦ ?_⟩
    · by_cases hk₁_ge : i ≤ k₁.1
      · exact h.2.2.1 k₁ k₂ hk₁_ge hk₂ hstep
      · have hk₁_eq : k₁ = ⟨i - 1, hi1_lt⟩ := Fin.ext (by dsimp; omega)
        have hk₂_eq : k₂ = ⟨i, hi_lt⟩ := Fin.ext (by dsimp; omega)
        rw [congrArg x hk₁_eq, congrArg x hk₂_eq]
        exact hne
    · by_cases hk₁_ge : i ≤ k₁.1
      · exact h.2.2.2 k₁ k₂ hk₁_ge hk₂ hstep
      · have hlt : i < j := by omega
        have hi_plus : i + 1 < n := Nat.lt_of_le_of_lt hlt hjn
        have hk₁_eq : k₁ = ⟨i - 1, hi1_lt⟩ := Fin.ext (by dsimp; omega)
        have hk₂_eq : k₂ = ⟨i + 1, hi_plus⟩ := Fin.ext (by dsimp; omega)
        rw [congrArg x hk₁_eq, congrArg x hk₂_eq]
        exact heq2 hlt

/-- Restriction of `IsAltSegment` to a prefix `prefixWord y i hi` for `q < i`. -/
theorem isAltSegment_prefixWord_iff {m n' : ℕ} (y : Word m n') {i : ℕ} (hi : i ≤ n')
    {p q : ℕ} (hq : q < i) :
    IsAltSegment (prefixWord y i hi) p q ↔ IsAltSegment y p q := by
  constructor
  · intro h
    refine ⟨h.1, Nat.lt_of_lt_of_le hq hi, fun k₁ k₂ hk₁ hk₂ hstep ↦ ?_,
      fun k₁ k₂ hk₁ hk₂ hstep ↦ ?_⟩
    · exact h.2.2.1 ⟨k₁.1, by omega⟩ ⟨k₂.1, by omega⟩ hk₁ hk₂ hstep
    · exact h.2.2.2 ⟨k₁.1, by omega⟩ ⟨k₂.1, by omega⟩ hk₁ hk₂ hstep
  · intro h
    refine ⟨h.1, hq, fun k₁ k₂ hk₁ hk₂ hstep ↦ ?_, fun k₁ k₂ hk₁ hk₂ hstep ↦ ?_⟩
    · exact h.2.2.1 ⟨k₁.1, by omega⟩ ⟨k₂.1, by omega⟩ hk₁ hk₂ hstep
    · exact h.2.2.2 ⟨k₁.1, by omega⟩ ⟨k₂.1, by omega⟩ hk₁ hk₂ hstep

/-- Restriction of `IsAltSegment` to a suffix `suffixWord y i hi`. -/
theorem isAltSegment_suffixWord_iff {m n' : ℕ} (y : Word m n') {i : ℕ} (hi : i ≤ n')
    {p q : ℕ} :
    IsAltSegment (suffixWord y i hi) p q ↔ IsAltSegment y (i + p) (i + q) := by
  constructor
  · intro h
    have hpq := h.1
    have hqn := h.2.1
    refine ⟨by omega, by omega, fun k₁ k₂ hk₁ hk₂ hstep ↦ ?_, fun k₁ k₂ hk₁ hk₂ hstep ↦ ?_⟩
    · have h1 := h.2.2.1 ⟨k₁.1 - i, by omega⟩ ⟨k₂.1 - i, by omega⟩
        (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      simp only [suffixWord_apply] at h1
      convert h1 using 2 <;> ext <;> dsimp <;> omega
    · have h2 := h.2.2.2 ⟨k₁.1 - i, by omega⟩ ⟨k₂.1 - i, by omega⟩
        (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      simp only [suffixWord_apply] at h2
      convert h2 using 2 <;> ext <;> dsimp <;> omega
  · intro h
    have hpq := h.1
    have hqn := h.2.1
    refine ⟨by omega, by omega, fun k₁ k₂ hk₁ hk₂ hstep ↦ ?_, fun k₁ k₂ hk₁ hk₂ hstep ↦ ?_⟩
    · simp only [suffixWord_apply]
      have hk₁' : k₁.1 < n' - i := k₁.2
      have hk₂' : k₂.1 < n' - i := k₂.2
      exact h.2.2.1 ⟨i + k₁.1, by omega⟩ ⟨i + k₂.1, by omega⟩
        (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    · simp only [suffixWord_apply]
      have hk₁' : k₁.1 < n' - i := k₁.2
      have hk₂' : k₂.1 < n' - i := k₂.2
      exact h.2.2.2 ⟨i + k₁.1, by omega⟩ ⟨i + k₂.1, by omega⟩
        (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)

/-- Over an alphabet of size $m > 1$, a segment $[i, j]$ ($i \le j < n$) is alternating if and
only if it has the two-symbol alternating form $abab\dots ab$ or $abab\dots ba$ with
$a, b \in \mathbb{Z}_m$ and $a \ne b$. -/
theorem isAltSegment_iff_two_symbols {m n : ℕ} (hm : 1 < m) (x : Word m n) {i j : ℕ}
    (hij : i ≤ j) (hjn : j < n) :
    IsAltSegment x i j ↔
      ∃ a b : Fin m, a ≠ b ∧
        ∀ k : Fin n, i ≤ k.1 → k.1 ≤ j →
          x k = if (k.1 - i) % 2 = 0 then a else b := by
  constructor
  · intro h
    let a : Fin m := x ⟨i, by omega⟩
    by_cases hij_eq : i = j
    · subst hij_eq
      let b : Fin m := ⟨(a.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
      have hab : a ≠ b := by
        intro heq
        have hval : a.1 = (a.1 + 1) % m := congrArg Fin.val heq
        have ha_lt : a.1 < m := a.isLt
        by_cases hlast : a.1 + 1 < m
        · rw [Nat.mod_eq_of_lt hlast] at hval; omega
        · have hm_eq : a.1 + 1 = m := by omega
          rw [hm_eq, Nat.mod_self] at hval; omega
      refine ⟨a, b, hab, fun k hk1 hk2 ↦ ?_⟩
      have hk_eq : k = ⟨i, hjn⟩ := Fin.ext (by dsimp; omega)
      subst hk_eq
      simp [a]
    · have hij_lt : i + 1 ≤ j := by omega
      let b : Fin m := x ⟨i + 1, by omega⟩
      have hab : a ≠ b := h.2.2.1 ⟨i, by omega⟩ ⟨i + 1, by omega⟩ le_rfl hij_lt rfl
      refine ⟨a, b, hab, fun k hk1 hk2 ↦ ?_⟩
      obtain ⟨d, hd⟩ : ∃ d, k.1 = i + d := ⟨k.1 - i, by omega⟩
      have hdn : i + d ≤ j := by omega
      have hid_lt : i + d < n := Nat.lt_of_le_of_lt hdn hjn
      have hk_eq : k = ⟨i + d, hid_lt⟩ := Fin.ext hd
      rw [hk_eq]
      simp only [Nat.add_sub_cancel_left]
      clear hk_eq hd hk1 hk2 k
      induction d using Nat.strongRecOn with
      | ind d ih =>
        match d with
        | 0 => simp [a]
        | 1 => simp [b]
        | d' + 2 =>
          have hstep := h.2.2.2 ⟨i + d', by omega⟩ ⟨i + (d' + 2), hid_lt⟩
            (by dsimp; omega) hdn (by dsimp; omega)
          rw [← hstep, ih d' (by omega) (by omega) (by omega)]
          have hmod : (d' + 2) % 2 = d' % 2 := Nat.add_mod_right d' 2
          rw [hmod]
  · rintro ⟨a, b, hab, hform⟩
    refine ⟨hij, hjn, fun k₁ k₂ hk₁ hk₂ hstep ↦ ?_, fun k₁ k₂ hk₁ hk₂ hstep ↦ ?_⟩
    · rw [hform k₁ hk₁ (by omega), hform k₂ (by omega) hk₂]
      have hmod : (k₂.1 - i) % 2 = ((k₁.1 - i) + 1) % 2 := by congr 1; omega
      rw [hmod]
      by_cases h0 : (k₁.1 - i) % 2 = 0
      · have h1 : ((k₁.1 - i) + 1) % 2 ≠ 0 := by omega
        simp [h0, h1, hab]
      · have h1 : ((k₁.1 - i) + 1) % 2 = 0 := by omega
        simp [h0, h1, Ne.symm hab]
    · rw [hform k₁ hk₁ (by omega), hform k₂ (by omega) hk₂]
      have hmod : (k₂.1 - i) % 2 = (k₁.1 - i) % 2 := by
        have h2 : k₂.1 - i = (k₁.1 - i) + 2 := by omega
        rw [h2, Nat.add_mod_right]
      rw [hmod]

/-- Right endpoint of the maximal alternating segment of `x : Word m n` starting at `i < n`. -/
@[nolint defsWithUnderscore]
def altRightEnd {m n : ℕ} (x : Word m n) (i : ℕ) : ℕ :=
  i + ((Finset.Ico i n).filter fun j ↦ IsAltSegment x i j).card - 1

/-- Left endpoint of the maximal alternating segment of `x : Word m n` ending at `j < n`. -/
@[nolint defsWithUnderscore]
def altLeftEnd {m n : ℕ} (x : Word m n) (j : ℕ) : ℕ :=
  j + 1 - ((Finset.range (j + 1)).filter fun i ↦ IsAltSegment x i j).card

theorem isAltSegment_altRightEnd {m n : ℕ} (x : Word m n) {i : ℕ} (hi : i < n) :
    IsAltSegment x i (altRightEnd x i) ∧
      (altRightEnd x i + 1 < n → ¬ IsAltSegment x i (altRightEnd x i + 1)) ∧
      ((Finset.Ico i n).filter fun j ↦ IsAltSegment x i j) =
        Finset.Ico i (altRightEnd x i + 1) := by
  set S := (Finset.Ico i n).filter fun j ↦ IsAltSegment x i j
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hi⟩,
    isAltSegment_self x hi⟩
  have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨i, hiS⟩
  have hS_le : S.card ≤ n - i :=
    (Finset.card_filter_le _ _).trans (by simp [Nat.card_Ico])
  have hclosed : ∀ j₁ j₂, i ≤ j₁ → j₁ ≤ j₂ → j₂ ∈ S → j₁ ∈ S := by
    intro j₁ j₂ hij₁ hj₁₂ hj₂
    have hj₂' := (Finset.mem_filter.mp hj₂).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hij₁, Nat.lt_of_le_of_lt hj₁₂ hj₂'.2.1⟩,
      isAltSegment_mono hj₂' le_rfl hj₁₂ hij₁⟩
  have hS_eq : S = Finset.Ico i (i + S.card) := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      rw [Finset.mem_Ico]
      have hij : i ≤ j := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).1
      refine ⟨hij, ?_⟩
      have hsub : Finset.Ico i (j + 1) ⊆ S := fun k hk ↦
        hclosed k j (Finset.mem_Ico.mp hk).1 (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2) hj
      have hcard := Finset.card_le_card hsub
      rw [Nat.card_Ico] at hcard
      omega
    · rw [Nat.card_Ico, Nat.add_sub_cancel_left]
  have hR_eq : altRightEnd x i = i + S.card - 1 := rfl
  have hR_mem : altRightEnd x i ∈ S := by
    rw [hS_eq, Finset.mem_Ico]
    omega
  refine ⟨(Finset.mem_filter.mp hR_mem).2, fun hlt hnext ↦ ?_, ?_⟩
  · have hnext_mem : altRightEnd x i + 1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hlt⟩, hnext⟩
    rw [hS_eq, Finset.mem_Ico] at hnext_mem
    omega
  · rw [hS_eq]
    congr 1
    omega

theorem isAltSegment_altLeftEnd {m n : ℕ} (x : Word m n) {j : ℕ} (hj : j < n) :
    IsAltSegment x (altLeftEnd x j) j ∧
      (0 < altLeftEnd x j → ¬ IsAltSegment x (altLeftEnd x j - 1) j) ∧
      ((Finset.range (j + 1)).filter fun i ↦ IsAltSegment x i j) =
        Finset.Ico (altLeftEnd x j) (j + 1) := by
  set S := (Finset.range (j + 1)).filter fun i ↦ IsAltSegment x i j
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self j),
    isAltSegment_self x hj⟩
  have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨j, hjS⟩
  have hS_le : S.card ≤ j + 1 :=
    (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
  have hclosed : ∀ i₁ i₂, i₁ ≤ i₂ → i₂ ≤ j → i₁ ∈ S → i₂ ∈ S := by
    intro i₁ i₂ hi₁₂ hi₂j hi₁
    have hi₁' := (Finset.mem_filter.mp hi₁).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi₂j),
      isAltSegment_mono hi₁' hi₁₂ le_rfl hi₂j⟩
  have hS_eq : S = Finset.Ico (j + 1 - S.card) (j + 1) := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      rw [Finset.mem_Ico]
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      refine ⟨?_, Nat.lt_succ_of_le hij⟩
      have hsub : Finset.Ico i (j + 1) ⊆ S := fun k hk ↦
        hclosed i k (Finset.mem_Ico.mp hk).1 (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2) hi
      have hcard := Finset.card_le_card hsub
      rw [Nat.card_Ico] at hcard
      omega
    · rw [Nat.card_Ico]
      omega
  have hL_eq : altLeftEnd x j = j + 1 - S.card := rfl
  have hL_mem : altLeftEnd x j ∈ S := by
    rw [hS_eq, Finset.mem_Ico]
    omega
  refine ⟨(Finset.mem_filter.mp hL_mem).2, fun hpos hprev ↦ ?_, hS_eq⟩
  have hprev_mem : altLeftEnd x j - 1 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprev⟩
  rw [hS_eq, Finset.mem_Ico] at hprev_mem
  omega

theorem isMaxAltSegment_right_unique {m n : ℕ} {x : Word m n} {i j₁ j₂ : ℕ}
    (h₁ : IsMaxAltSegment x i j₁) (h₂ : IsMaxAltSegment x i j₂) : j₁ = j₂ := by
  have hij₁ := h₁.1.1
  have hij₂ := h₂.1.1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hj₁ : j₁ + 1 < n := Nat.lt_of_le_of_lt hlt h₂.1.2.1
    exact h₁.2.2 hj₁ (isAltSegment_mono h₂.1 le_rfl hlt (by omega))
  · have hj₂ : j₂ + 1 < n := Nat.lt_of_le_of_lt hgt h₁.1.2.1
    exact h₂.2.2 hj₂ (isAltSegment_mono h₁.1 le_rfl hgt (by omega))

theorem isMaxAltSegment_left_unique {m n : ℕ} {x : Word m n} {i₁ i₂ j : ℕ}
    (h₁ : IsMaxAltSegment x i₁ j) (h₂ : IsMaxAltSegment x i₂ j) : i₁ = i₂ := by
  have hij₁ := h₁.1.1
  have hij₂ := h₂.1.1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hi₂ : 0 < i₂ := by omega
    exact h₂.2.1 hi₂ (isAltSegment_mono h₁.1 (by omega) le_rfl (by omega))
  · have hi₁ : 0 < i₁ := by omega
    exact h₁.2.1 hi₁ (isAltSegment_mono h₂.1 (by omega) le_rfl (by omega))

/-- Predicate characterizing indices `i < n` that begin a maximal alternating segment of `x`:
either `i = 0`, or `x (i - 1) = x i`, or `0 < i < n - 1` and `x (i - 1), x i, x (i + 1)` are
pairwise distinct. -/
@[expose, nolint defsWithUnderscore]
def IsAltStart {m n : ℕ} (x : Word m n) (i : ℕ) : Prop :=
  ∃ hi : i < n,
    i = 0 ∨
      (∃ h0 : 0 < i, x ⟨i - 1, by omega⟩ = x ⟨i, hi⟩) ∨
      (∃ h0 : 0 < i, ∃ h1 : i + 1 < n,
        x ⟨i - 1, by omega⟩ ≠ x ⟨i, hi⟩ ∧
        x ⟨i, hi⟩ ≠ x ⟨i + 1, h1⟩ ∧
        x ⟨i - 1, by omega⟩ ≠ x ⟨i + 1, h1⟩)

@[nolint defsWithUnderscore]
instance instDecidableIsAltStart {m n : ℕ} (x : Word m n) (i : ℕ) :
    Decidable (IsAltStart x i) := by
  unfold IsAltStart
  infer_instance

theorem isMaxAltSegment_iff_altRightEnd {m n : ℕ} (x : Word m n) (i j : ℕ) :
    IsMaxAltSegment x i j ↔ IsAltStart x i ∧ j = altRightEnd x i := by
  constructor
  · intro h
    have hij := h.1.1
    have hjn := h.1.2.1
    have hi : i < n := Nat.lt_of_le_of_lt hij hjn
    have hR := isAltSegment_altRightEnd x hi
    have hR_ge := hR.1.1
    have hj_eq : j = altRightEnd x i := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hj1 : j + 1 < n := Nat.lt_of_le_of_lt hlt hR.1.2.1
        exact h.2.2 hj1 (isAltSegment_mono hR.1 le_rfl hlt (by omega))
      · have hR1 : altRightEnd x i + 1 < n := Nat.lt_of_le_of_lt hgt hjn
        exact hR.2.1 hR1 (isAltSegment_mono h.1 le_rfl hgt (by omega))
    refine ⟨⟨hi, ?_⟩, hj_eq⟩
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact Or.inl rfl
    · right
      by_cases heq : x ⟨i - 1, by omega⟩ = x ⟨i, hi⟩
      · exact Or.inl ⟨hpos, heq⟩
      · right
        have hnot_pred := h.2.1 hpos
        rw [isAltSegment_pred_left_iff h.1 hpos] at hnot_pred
        have hij_lt : i < j := by
          by_contra hnot_lt
          exact hnot_pred ⟨heq, fun hlt ↦ absurd hlt hnot_lt⟩
        have hi1 : i + 1 < n := Nat.lt_of_le_of_lt hij_lt hjn
        have hne_next : x ⟨i, hi⟩ ≠ x ⟨i + 1, hi1⟩ :=
          h.1.2.2.1 ⟨i, hi⟩ ⟨i + 1, hi1⟩ le_rfl hij_lt rfl
        have hne_two : x ⟨i - 1, by omega⟩ ≠ x ⟨i + 1, hi1⟩ := fun heq2 ↦
          hnot_pred ⟨heq, fun _ ↦ heq2⟩
        exact ⟨hpos, hi1, heq, hne_next, hne_two⟩
  · rintro ⟨⟨hi, hstart⟩, rfl⟩
    have hR := isAltSegment_altRightEnd x hi
    refine ⟨hR.1, fun hpos hpred ↦ ?_, hR.2.1⟩
    rw [isAltSegment_pred_left_iff hR.1 hpos] at hpred
    rcases hstart with rfl | ⟨_, heq⟩ | ⟨_, hi1, _, hne_next, hne_two⟩
    · omega
    · exact hpred.1 heq
    · have hpair : IsAltSegment x i (i + 1) := (isAltSegment_pair hi1).mpr hne_next
      have hi1_mem : i + 1 ∈ (Finset.Ico i n).filter (fun j ↦ IsAltSegment x i j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hi1⟩, hpair⟩
      rw [hR.2.2, Finset.mem_Ico] at hi1_mem
      exact hne_two (hpred.2 (by omega))

private lemma altSegments_eq_image_isAltStart {m n : ℕ} (x : Word m n) :
    altSegments x =
      ((Finset.range n).filter (IsAltStart x)).image (fun i ↦ (i, altRightEnd x i)) := by
  ext ⟨i, j⟩
  rw [mem_altSegments_iff]
  dsimp only
  rw [isMaxAltSegment_iff_altRightEnd, Finset.mem_image]
  constructor
  · rintro ⟨hstart, rfl⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hstart.1, hstart⟩, rfl⟩
  · rintro ⟨i', hi', hpair⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    exact ⟨(Finset.mem_filter.mp hi').2, rfl⟩

/-- The number of alternating segments $a(\boldsymbol{x})$ equals the number of alternating-start
indices `i < n`. -/
theorem numAltSegments_eq_card_isAltStart {m n : ℕ} (x : Word m n) :
    numAltSegments x = ((Finset.range n).filter (IsAltStart x)).card := by
  rw [numAltSegments_def, altSegments_eq_image_isAltStart, Finset.card_image_of_injective]
  intro i₁ i₂ h
  exact (Prod.mk.inj h).1

/-- For $n \ge 1$, the first alternating segment length $h(\boldsymbol{x})$ satisfies
$1 \le h(\boldsymbol{x}) \le n$, and $(0, h(\boldsymbol{x}) - 1)$ is the unique maximal
alternating segment of $\boldsymbol{x}$ starting at index $0$. -/
theorem firstAltLen_spec {m n : ℕ} (hn : 0 < n) (x : Word m n) :
    1 ≤ firstAltLen x ∧ firstAltLen x ≤ n ∧
      altRightEnd x 0 = firstAltLen x - 1 ∧
      (0, firstAltLen x - 1) ∈ altSegments x := by
  have hR := isAltSegment_altRightEnd x hn
  have hrange : Finset.Ico 0 n = Finset.range n := Nat.Ico_zero_eq_range n
  have hcard : firstAltLen x = altRightEnd x 0 + 1 := by
    rw [firstAltLen_def, ← hrange, hR.2.2, Nat.card_Ico, Nat.sub_zero]
  have hle : altRightEnd x 0 < n := hR.1.2.1
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [mem_altSegments_iff]
  dsimp only
  rw [isMaxAltSegment_iff_altRightEnd]
  exact ⟨⟨hn, Or.inl rfl⟩, by omega⟩

/-- For $n \ge 1$, the last alternating segment length $t(\boldsymbol{x})$ satisfies
$1 \le t(\boldsymbol{x}) \le n$, and $(n - t(\boldsymbol{x}), n - 1)$ is the unique maximal
alternating segment of $\boldsymbol{x}$ ending at index $n - 1$. -/
theorem lastAltLen_spec {m n : ℕ} (hn : 0 < n) (x : Word m n) :
    1 ≤ lastAltLen x ∧ lastAltLen x ≤ n ∧
      altLeftEnd x (n - 1) = n - lastAltLen x ∧
      (n - lastAltLen x, n - 1) ∈ altSegments x := by
  have hn1 : n - 1 < n := Nat.sub_lt hn Nat.one_pos
  have hL := isAltSegment_altLeftEnd x hn1
  have hL_set := hL.2.2
  rw [Nat.sub_add_cancel hn] at hL_set
  have hcard : lastAltLen x = n - altLeftEnd x (n - 1) := by
    rw [lastAltLen_def, hL_set, Nat.card_Ico]
  have hle : altLeftEnd x (n - 1) ≤ n - 1 := hL.1.1
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [mem_altSegments_iff]
  have hL_eq : n - lastAltLen x = altLeftEnd x (n - 1) := by omega
  rw [hL_eq]
  exact ⟨hL.1, hL.2.1, fun hlt ↦ by omega⟩

/-- Reversal symmetry between `firstAltLen` and `lastAltLen`:
$t(\boldsymbol{x}) = h(\mathrm{rev}(\boldsymbol{x}))$. -/
theorem lastAltLen_eq_firstAltLen_revWord {m n : ℕ} (x : Word m n) :
    lastAltLen x = firstAltLen (revWord x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [lastAltLen_def, firstAltLen_def]
  · rw [lastAltLen_def, firstAltLen_def]
    have hbij :
        ((Finset.range n).filter fun j ↦ IsAltSegment (revWord x) 0 j) =
        ((Finset.range n).filter fun i ↦ IsAltSegment x i (n - 1)).image (fun i ↦ n - 1 - i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hj, halt⟩
        refine ⟨n - 1 - j, ⟨⟨by omega, ?_⟩, by omega⟩⟩
        refine ⟨by omega, by omega, fun k₁ k₂ hk₁ hk₂ hstep ↦ ?_, fun k₁ k₂ hk₁ hk₂ hstep ↦ ?_⟩
        · have hk₁' := k₁.2
          have hk₂' := k₂.2
          have hne := halt.2.2.1 k₂.rev k₁.rev (by simp [Fin.rev])
            (by simp [Fin.rev]; omega) (by simp [Fin.rev]; omega)
          intro heq
          exact hne (by simpa using heq.symm)
        · have hk₁' := k₁.2
          have hk₂' := k₂.2
          have heq := halt.2.2.2 k₂.rev k₁.rev (by simp [Fin.rev])
            (by simp [Fin.rev]; omega) (by simp [Fin.rev]; omega)
          simpa using heq.symm
      · rintro ⟨i, ⟨hi, halt⟩, rfl⟩
        refine ⟨by omega, ⟨by omega, by omega, fun k₁ k₂ hk₁ hk₂ hstep ↦ ?_,
          fun k₁ k₂ hk₁ hk₂ hstep ↦ ?_⟩⟩
        · have hk₁' := k₁.2
          have hk₂' := k₂.2
          have hne := halt.2.2.1 k₂.rev k₁.rev (by simp [Fin.rev]; omega)
            (by simp [Fin.rev]; omega) (by simp [Fin.rev]; omega)
          intro heq
          exact hne (by simpa using heq.symm)
        · have hk₁' := k₁.2
          have hk₂' := k₂.2
          have heq := halt.2.2.2 k₂.rev k₁.rev (by simp [Fin.rev]; omega)
            (by simp [Fin.rev]; omega) (by simp [Fin.rev]; omega)
          simpa using heq.symm
    rw [hbij]
    refine (Finset.card_image_of_injOn ?_).symm
    intro i₁ hi₁ i₂ hi₂ h
    have h1 : i₁ < n := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
    have h2 : i₂ < n := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
    dsimp at h
    omega

/-- Every length-$1$ word has $h(\boldsymbol{x}) = 1$. -/
@[simp, grind =]
theorem firstAltLen_one {m : ℕ} (x : Word m 1) : firstAltLen x = 1 := by
  have h := firstAltLen_spec Nat.one_pos x
  omega

/-- Every length-$1$ word has $t(\boldsymbol{x}) = 1$. -/
@[simp, grind =]
theorem lastAltLen_one {m : ℕ} (x : Word m 1) : lastAltLen x = 1 := by
  have h := lastAltLen_spec Nat.one_pos x
  omega

/-- The set of triple indices `k : Fin (n - 2)` where `x k, x (k + 1), x (k + 2)` are pairwise
distinct. -/
@[expose, nolint defsWithUnderscore]
def tripleDistinctFinset {m n : ℕ} (x : Word m n) : Finset (Fin (n - 2)) :=
  Finset.univ.filter fun k ↦
    x ⟨k.1, by omega⟩ ≠ x ⟨k.1 + 1, by omega⟩ ∧
    x ⟨k.1 + 1, by omega⟩ ≠ x ⟨k.1 + 2, by omega⟩ ∧
    x ⟨k.1, by omega⟩ ≠ x ⟨k.1 + 2, by omega⟩

/-- Definitional unfolding of `tripleDistinctFinset`. -/
theorem tripleDistinctFinset_def {m n : ℕ} (x : Word m n) :
    tripleDistinctFinset x =
      Finset.univ.filter fun k ↦
        x ⟨k.1, by omega⟩ ≠ x ⟨k.1 + 1, by omega⟩ ∧
        x ⟨k.1 + 1, by omega⟩ ≠ x ⟨k.1 + 2, by omega⟩ ∧
        x ⟨k.1, by omega⟩ ≠ x ⟨k.1 + 2, by omega⟩ :=
  rfl

/-- For $n \ge 1$, the number of alternating segments $a(\boldsymbol{x})$ equals $1$ plus the
number of adjacent equal pairs $x_k = x_{k+1}$ ($k \in \mathrm{Fin}(n - 1)$) plus the number of
triples $k \in \mathrm{Fin}(n - 2)$ where $x_k, x_{k+1}, x_{k+2}$ are pairwise distinct. -/
theorem numAltSegments_eq_one_add_cards {m n : ℕ} (hn : 0 < n) (x : Word m n) :
    numAltSegments x =
      1 + (adjEqFinset x).card + (tripleDistinctFinset x).card := by
  rw [numAltSegments_eq_card_isAltStart]
  set S_eq := (adjEqFinset x).image (fun k ↦ k.1 + 1)
  set S_3 := (tripleDistinctFinset x).image (fun k ↦ k.1 + 1)
  have hsplit : (Finset.range n).filter (IsAltStart x) = insert 0 (S_eq ∪ S_3) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, IsAltStart, Finset.mem_insert,
      Finset.mem_union, S_eq, S_3, Finset.mem_image, adjEqFinset, tripleDistinctFinset,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hi, _, rfl | ⟨h0, heq⟩ | ⟨h0, h1, hne1, hne2, hne3⟩⟩
      · exact Or.inl rfl
      · right; left
        refine ⟨⟨i - 1, by omega⟩, ?_, by dsimp; omega⟩
        convert heq using 2; ext; dsimp; omega
      · right; right
        refine ⟨⟨i - 1, by omega⟩, ⟨?_, ?_, ?_⟩, by dsimp; omega⟩
        · convert hne1 using 2; ext; dsimp; omega
        · convert hne2 using 2 <;> ext <;> dsimp <;> omega
        · convert hne3 using 2; ext; dsimp; omega
    · rintro (rfl | ⟨k, heq, rfl⟩ | ⟨k, ⟨hne1, hne2, hne3⟩, rfl⟩)
      · exact ⟨hn, hn, Or.inl rfl⟩
      · refine ⟨by omega, by omega, Or.inr (Or.inl ⟨by omega, ?_⟩)⟩
        convert heq using 2; ext; dsimp
      · refine ⟨by omega, by omega, Or.inr (Or.inr ⟨by omega, by omega, ?_, ?_, ?_⟩)⟩
        · convert hne1 using 2; ext; dsimp
        · convert hne2 using 2
        · convert hne3 using 2; ext; dsimp
  have h0_notMem : 0 ∉ S_eq ∪ S_3 := by
    simp [S_eq, S_3]
  have hdisj : Disjoint S_eq S_3 := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [S_eq, Finset.mem_image, adjEqFinset, Finset.mem_filter,
      Finset.mem_univ, true_and] at hi1
    simp only [S_3, Finset.mem_image, tripleDistinctFinset, Finset.mem_filter,
      Finset.mem_univ, true_and] at hi2
    rcases hi1 with ⟨k₁, heq, rfl⟩
    rcases hi2 with ⟨k₂, ⟨hne1, _, _⟩, hk_eq⟩
    have hk12 : k₁.1 = k₂.1 := by omega
    apply hne1
    convert heq using 2 <;> ext <;> dsimp <;> omega
  rw [hsplit, Finset.card_insert_of_notMem h0_notMem, Finset.card_union_of_disjoint hdisj]
  have hcard_eq : S_eq.card = (adjEqFinset x).card :=
    Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by omega))
  have hcard_3 : S_3.card = (tripleDistinctFinset x).card :=
    Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by omega))
  rw [hcard_eq, hcard_3]
  omega

/-- Every length-$1$ word has $a(\boldsymbol{x}) = 1$. -/
@[simp, grind =]
theorem numAltSegments_one {m : ℕ} (x : Word m 1) : numAltSegments x = 1 := by
  rw [numAltSegments_eq_one_add_cards Nat.one_pos x]
  have h1 : (adjEqFinset x).card ≤ Fintype.card (Fin (1 - 1)) := Finset.card_le_univ _
  have h2 : (tripleDistinctFinset x).card ≤ Fintype.card (Fin (1 - 2)) := Finset.card_le_univ _
  simp only [Nat.sub_self, Fintype.card_fin, Nat.le_zero] at h1 h2
  omega

/-- In any binary word `x : Word 2 n`, no three symbols can be pairwise distinct. -/
theorem tripleDistinctFinset_binary_empty {n : ℕ} (x : Word 2 n) :
    tripleDistinctFinset x = ∅ := by
  rw [tripleDistinctFinset, Finset.filter_eq_empty_iff]
  rintro k _ ⟨h1, h2, h3⟩
  have ha := (x ⟨k.1, by omega⟩).2
  have hb := (x ⟨k.1 + 1, by omega⟩).2
  have hc := (x ⟨k.1 + 2, by omega⟩).2
  have h1' : (x ⟨k.1, by omega⟩).1 ≠ (x ⟨k.1 + 1, by omega⟩).1 := fun h ↦ h1 (Fin.ext h)
  have h2' : (x ⟨k.1 + 1, by omega⟩).1 ≠ (x ⟨k.1 + 2, by omega⟩).1 := fun h ↦ h2 (Fin.ext h)
  have h3' : (x ⟨k.1, by omega⟩).1 ≠ (x ⟨k.1 + 2, by omega⟩).1 := fun h ↦ h3 (Fin.ext h)
  omega

/-- **Binary run-alternation sum identity**: for every binary word
$\boldsymbol{x} \in \mathbb{Z}_2^n$ of positive length $n \ge 1$,
$\rho(\boldsymbol{x}) + a(\boldsymbol{x}) = n + 1$. -/
theorem numRuns_add_numAltSegments_binary {n : ℕ} (hn : 0 < n) (x : Word 2 n) :
    numRuns x + numAltSegments x = n + 1 := by
  rw [numRuns_eq_one_add_card_adjNe hn x, numAltSegments_eq_one_add_cards hn x,
    tripleDistinctFinset_binary_empty x, Finset.card_empty, Nat.add_zero]
  have h := card_adjNeFinset_add_card_adjEqFinset x
  omega

/-! ### 4. Example 2.1 ($\boldsymbol{x} = 001100101 \in \mathbb{Z}_2^9$) -/

/-- The word $\boldsymbol{x} = 001100101 \in \mathbb{Z}_2^9$ from Example 2.1 of the paper. -/
@[expose, nolint defsWithUnderscore]
def exampleWord : Word 2 9 :=
  ![0, 0, 1, 1, 0, 0, 1, 0, 1]

/-- Example 2.1: $\rho(001100101) = 6$. -/
theorem numRuns_exampleWord : numRuns exampleWord = 6 := by
  decide

/-- Example 2.1: $a(001100101) = 4$. -/
theorem numAltSegments_exampleWord : numAltSegments exampleWord = 4 := by
  decide

/-- Example 2.1: $h(001100101) = 1$. -/
theorem firstAltLen_exampleWord : firstAltLen exampleWord = 1 := by
  decide

/-- Example 2.1: $t(001100101) = 4$. -/
theorem lastAltLen_exampleWord : lastAltLen exampleWord = 4 := by
  decide

/-- Example 2.1: the maximal alternating segments of $\boldsymbol{x} = 001100101$ are $[0,0]$
($0$, length $1$), $[1,2]$ ($01$, length $2$), $[3,4]$ ($10$, length $2$), and $[5,8]$
($0101$, length $4$). -/
theorem altSegments_exampleWord :
    altSegments exampleWord = {(0, 0), (1, 2), (3, 4), (5, 8)} := by
  decide

end Papers.arxiv_2204_02201
