module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Teimoori Faal, "On Lyndon-Word
   Representable Graphs", arXiv:2205.13752, https://arxiv.org/abs/2205.13752. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_13752.Defs
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Data.Real.Basic

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Ring.GeomSum

/-!
# Generalized Stirling Cycle Numbers, Coin Arrangements Identity, and Open Conjectures

Formalizes Subsection 2.2 (`Open Problems and Conjectures`, lines 404–468) of
*On Lyndon-Word Representable Graphs* (`arXiv:2205.13752`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2205.13752».strictLyndonWordsOfLength`,
  `Papers.«arxiv-2205.13752».genStirlingStrict`,
  `Papers.«arxiv-2205.13752».genStirlingDistinct`,
  `Papers.«arxiv-2205.13752».genStirlingTotalFactors`,
  `Papers.«arxiv-2205.13752».genStirlingPaperConv`,
  `Papers.«arxiv-2205.13752».genStirlingPoly`:
  generalized Stirling cycle numbers $S(N; n, k)$ and polynomial $S_N(x)$.
- `Papers.«arxiv-2205.13752».coin_arrangements_paperConv_false_two_two`,
  `Papers.«arxiv-2205.13752».not_splits_genStirlingPoly_paperConv_two_two`:
  counterexamples at $N = 2, n = 2$ showing the boundary convention $S(N; n, 0) = 1$ falsifies
  both conjectures.
- `Papers.«arxiv-2205.13752».coin_arrangements_identity`,
  `Papers.«arxiv-2205.13752».isRoot_neg_one_genStirlingPoly`:
  unconditional proof of the Coin Arrangements Identity for all $N \ge 2$ under
  `genStirlingStrict` ($S(N; n, 0) = 0$ for $N \ge 1$), plus root $x = -1$ of $S_N(x)$ for
  $N \ge 2$ and boundary witness $S_1(x) = x$ at $(N, n) = (1, 1)$.
- `Papers.«arxiv-2205.13752».GeneralizedStirlingRealRootsConjecture`,
  `Papers.«arxiv-2205.13752».splits_genStirlingPoly_one`,
  `Papers.«arxiv-2205.13752».splits_genStirlingPoly_two`,
  `Papers.«arxiv-2205.13752».splits_genStirlingPoly_three_two`,
  `Papers.«arxiv-2205.13752».splits_genStirlingPoly_three_three`:
  the real-roots conjecture for $S_N(x)$ (disproved at $(N, n) = (7, 4)$ in
  `RealRootsDisproof.lean`) and verified small-$N$ cases.
- `Papers.«arxiv-2205.13752».IsUniformWord`,
  `Papers.«arxiv-2205.13752».one_uniform_iff_perm`,
  `Papers.«arxiv-2205.13752».equivPerm_one_uniform`,
  `Papers.«arxiv-2205.13752».uniformGenStirling`:
  $l$-uniform words, characterization of $1$-uniform words as permutations (with canonical
  equivalence `Equiv.Perm (Fin n)`), and $l$-uniform generalized Stirling cycle numbers.

## Source correspondence

Compiled source `main.tex` (`arXiv:2205.13752v1`):
- Definition of $S(N; n, k)$ (lines 411–415): `genStirlingStrict`, `genStirlingPaperConv`,
  `genStirlingDistinct`, `genStirlingTotalFactors`.
- Conjecture `\label{keycoin1}` (lines 418–423) & Question (lines 464–468):
  `coin_arrangements_identity`, `coin_arrangements_paperConv_false_two_two`.
- Definition of $S_N(x)$ & Conjecture (lines 442–454): `genStirlingPoly`,
  `GeneralizedStirlingRealRootsConjecture`, `isRoot_neg_one_genStirlingPoly`,
  `not_isRoot_neg_one_genStirlingPoly_one_one`, `not_splits_genStirlingPoly_paperConv_two_two`,
  `splits_genStirlingPoly_one`, `splits_genStirlingPoly_two`,
  `splits_genStirlingPoly_three_two`, `splits_genStirlingPoly_three_three`.
- Definition of $l$-uniform words & Question (lines 456–462): `IsUniformWord`,
  `one_uniform_iff_perm`, `equivPerm_one_uniform`, `uniformGenStirling`.

## Formalization notes

- Boundary convention $S(N, n, 0) = 1$ (line 415): for $N \ge 1$ there are $0$ factorizations of a
  length-$N$ word into $0$ Lyndon factors; setting $S(N, n, 0) = 1$ yields alternating sum $1 \ne 0$
  and $S_2(x) = 1 + x + x^2$ (no real roots) at $N = n = 2$. Under the combinatorially natural
  $S(N; n, 0) = 0$ (`genStirlingStrict`), the Coin Arrangements Identity holds unconditionally for
  all $N \ge 2$.
- Boundary case $N = n = 1$ in the Real-Roots Conjecture (lines 449–454): $S_1(x) = x$ splits over
  $\mathbb{R}$ (`splits_genStirlingPoly_one`), whereas $-1$ is a root of $S_N(x)$ specifically for
  $N \ge 2$ (`isRoot_neg_one_genStirlingPoly` vs `not_isRoot_neg_one_genStirlingPoly_one_one`).
  For general $1 \le n \le N$, real-rootedness fails at $(N, n) = (7, 4)$; see
  `Papers/arxiv-2205.13752/RealRootsDisproof.lean`.
-/

public section

namespace Papers.arxiv_2205_13752

open List Polynomial

/-! ### Generalized Stirling Cycle Numbers and Polynomials -/

section GeneralizedStirling

private lemma isChain_gt_iff_isChain_ge_and_nodup {β : Type*} [LinearOrder β] {L : List β} :
    L.IsChain (· > ·) ↔ L.IsChain (· ≥ ·) ∧ L.Nodup := by
  refine ⟨fun h ↦ ?_, fun ⟨hge, hnd⟩ ↦ isChain_iff_pairwise.mpr
    (((isChain_iff_pairwise.mp hge).and (nodup_iff_pairwise_ne.mp hnd)).imp
      fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne.symm)⟩
  have hp := isChain_iff_pairwise.mp h
  exact ⟨isChain_iff_pairwise.mpr (hp.imp fun hgt ↦ le_of_lt hgt),
    nodup_iff_pairwise_ne.mpr (hp.imp fun hgt ↦ ne_of_gt hgt)⟩

/-- Words of length `N` over `α` whose Chen–Fox–Lyndon factorization has `k` distinct factors. -/
noncomputable def strictLyndonWordsOfLength (α : Type*) [Fintype α] [LinearOrder α]
    (N k : ℕ) : Finset (List α) :=
  (wordsOfLength α N).filter fun w ↦
    (lyndonFactorization w).length = k ∧ (lyndonFactorization w).Nodup

theorem strictLyndonWordsOfLength_def (α : Type*) [Fintype α] [LinearOrder α] (N k : ℕ) :
    strictLyndonWordsOfLength α N k = (wordsOfLength α N).filter fun w ↦
      (lyndonFactorization w).length = k ∧ (lyndonFactorization w).Nodup := by rfl

@[simp, grind =]
theorem mem_strictLyndonWordsOfLength {α : Type*} [Fintype α] [LinearOrder α] {N k : ℕ}
    {w : List α} :
    w ∈ strictLyndonWordsOfLength α N k ↔
      w.length = N ∧ (lyndonFactorization w).length = k ∧ (lyndonFactorization w).Nodup := by
  rw [strictLyndonWordsOfLength_def, Finset.mem_filter, mem_wordsOfLength]

/-- Equivalence with having a strictly decreasing Chen–Fox–Lyndon factorization of length `k`. -/
theorem mem_strictLyndonWordsOfLength_iff_isChain_gt {α : Type*} [Fintype α] [LinearOrder α]
    {N k : ℕ} {w : List α} :
    w ∈ strictLyndonWordsOfLength α N k ↔
      w.length = N ∧ (lyndonFactorization w).IsChain (· > ·) ∧
        (lyndonFactorization w).length = k := by
  rw [mem_strictLyndonWordsOfLength, isChain_gt_iff_isChain_ge_and_nodup]
  have hch := (isLyndonFactorization_lyndonFactorization w).isChain
  exact and_congr_right fun _ ↦
    ⟨fun ⟨hlen, hnd⟩ ↦ ⟨⟨hch, hnd⟩, hlen⟩, fun ⟨⟨_, hnd⟩, hlen⟩ ↦ ⟨hlen, hnd⟩⟩

@[simp]
theorem strictLyndonWordsOfLength_zero_left (α : Type*) [Fintype α] [LinearOrder α] {N : ℕ}
    (hN : 1 ≤ N) : strictLyndonWordsOfLength α N 0 = ∅ := by
  ext w; simp only [mem_strictLyndonWordsOfLength, Finset.notMem_empty, iff_false, not_and]
  intro hw hlen _; have hflat := (isLyndonFactorization_lyndonFactorization w).flatten_eq
  rw [length_eq_zero_iff.mp hlen, flatten_nil] at hflat
  rw [← hflat] at hw; simp only [length_nil] at hw; omega

@[simp]
theorem strictLyndonWordsOfLength_zero_zero (α : Type*) [Fintype α] [LinearOrder α] :
    strictLyndonWordsOfLength α 0 0 = {[]} := by
  ext w; simp only [mem_strictLyndonWordsOfLength, length_eq_zero_iff, Finset.mem_singleton]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h], by simp [h]⟩⟩

/-- For `k = 1`, `strictLyndonWordsOfLength α N 1` coincides with `List.lyndonWords α N`. -/
theorem strictLyndonWordsOfLength_one_eq_lyndonWords (α : Type*) [Fintype α] [LinearOrder α]
    (N : ℕ) : strictLyndonWordsOfLength α N 1 = lyndonWords α N := by
  ext w; rw [mem_strictLyndonWordsOfLength, mem_lyndonWords_iff]
  refine and_congr_right fun _ ↦ ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨hlen, _⟩; obtain ⟨l, hl⟩ := length_eq_one_iff.mp hlen
    have hly := isLyndonFactorization_lyndonFactorization w
    exact (by simpa [hl] using hly.flatten_eq : l = w) ▸ hly.isLyndon (hl ▸ mem_cons_self)
  · rw [lyndonFactorization_of_isLyndon hw]; exact ⟨rfl, nodup_singleton w⟩

/-- The canonical strict-factorization generalized Stirling cycle number `S(N; n, k)`. -/
noncomputable def genStirlingStrict (N n k : ℕ) : ℕ :=
  (strictLyndonWordsOfLength (Fin n) N k).card

theorem genStirlingStrict_def (N n k : ℕ) :
    genStirlingStrict N n k = (strictLyndonWordsOfLength (Fin n) N k).card := by rfl

@[simp] theorem genStirlingStrict_zero_of_pos {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    genStirlingStrict N n 0 = 0 := by
  rw [genStirlingStrict_def, strictLyndonWordsOfLength_zero_left _ hN, Finset.card_empty]

/-- At `k = 1`, `genStirlingStrict N n 1` equals the number of Lyndon words of length `N` over
`Fin n`. -/
theorem genStirlingStrict_one_eq_card_lyndonWords (N n : ℕ) :
    genStirlingStrict N n 1 = (lyndonWords (Fin n) N).card := by
  rw [genStirlingStrict_def, strictLyndonWordsOfLength_one_eq_lyndonWords]

/-- Words of length `N` over `α` with `k` distinct Lyndon factors (allowing repetitions). -/
noncomputable def distinctFactorWordsOfLength (α : Type*) [Fintype α] [LinearOrder α]
    (N k : ℕ) : Finset (List α) :=
  (wordsOfLength α N).filter fun w ↦ (lyndonFactorization w).toFinset.card = k

theorem distinctFactorWordsOfLength_def (α : Type*) [Fintype α] [LinearOrder α] (N k : ℕ) :
    distinctFactorWordsOfLength α N k = (wordsOfLength α N).filter fun w ↦
      (lyndonFactorization w).toFinset.card = k := by rfl

@[simp, grind =] theorem mem_distinctFactorWordsOfLength {α : Type*} [Fintype α]
    [LinearOrder α] {N k : ℕ} {w : List α} :
    w ∈ distinctFactorWordsOfLength α N k ↔
      w.length = N ∧ (lyndonFactorization w).toFinset.card = k := by
  rw [distinctFactorWordsOfLength_def, Finset.mem_filter, mem_wordsOfLength]

/-- Distinct-factor variant of `S(N; n, k)` allowing repeated Lyndon factors. -/
noncomputable def genStirlingDistinct (N n k : ℕ) : ℕ :=
  (distinctFactorWordsOfLength (Fin n) N k).card

theorem genStirlingDistinct_def (N n k : ℕ) :
    genStirlingDistinct N n k = (distinctFactorWordsOfLength (Fin n) N k).card := by rfl

/-- Words of length `N` over `α` whose Chen–Fox–Lyndon factorization has total length `k`. -/
noncomputable def totalFactorWordsOfLength (α : Type*) [Fintype α] [LinearOrder α]
    (N k : ℕ) : Finset (List α) :=
  (wordsOfLength α N).filter fun w ↦ (lyndonFactorization w).length = k

theorem totalFactorWordsOfLength_def (α : Type*) [Fintype α] [LinearOrder α] (N k : ℕ) :
    totalFactorWordsOfLength α N k = (wordsOfLength α N).filter fun w ↦
      (lyndonFactorization w).length = k := by rfl

@[simp, grind =] theorem mem_totalFactorWordsOfLength {α : Type*} [Fintype α] [LinearOrder α]
    {N k : ℕ} {w : List α} :
    w ∈ totalFactorWordsOfLength α N k ↔ w.length = N ∧ (lyndonFactorization w).length = k := by
  rw [totalFactorWordsOfLength_def, Finset.mem_filter, mem_wordsOfLength]

/-- Total-factor variant of `S(N; n, k)` counting total Lyndon factors with multiplicity. -/
noncomputable def genStirlingTotalFactors (N n k : ℕ) : ℕ :=
  (totalFactorWordsOfLength (Fin n) N k).card

theorem genStirlingTotalFactors_def (N n k : ℕ) :
    genStirlingTotalFactors N n k = (totalFactorWordsOfLength (Fin n) N k).card := by rfl

/-- Boundary-convention variant setting `S(N; n, 0) = 1` and agreeing with `genStirlingStrict`
for `k ≥ 1`. -/
noncomputable def genStirlingPaperConv (N n k : ℕ) : ℕ :=
  if k = 0 then 1 else genStirlingStrict N n k

theorem genStirlingPaperConv_def (N n k : ℕ) :
    genStirlingPaperConv N n k = if k = 0 then 1 else genStirlingStrict N n k := by rfl

@[simp] theorem genStirlingPaperConv_zero (N n : ℕ) : genStirlingPaperConv N n 0 = 1 := by
  simp [genStirlingPaperConv_def]

@[simp] theorem genStirlingPaperConv_succ (N n k : ℕ) :
    genStirlingPaperConv N n (k + 1) = genStirlingStrict N n (k + 1) := by
  simp [genStirlingPaperConv_def]

/-- The generalized Stirling cycle polynomial `S_N(x) = ∑_{k=0}^N S(N; n, k) x^k` over `ℝ`. -/
noncomputable def genStirlingPoly (S : ℕ → ℕ → ℕ → ℕ) (N n : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (N + 1), C (S N n k : ℝ) * X ^ k

theorem genStirlingPoly_def (S : ℕ → ℕ → ℕ → ℕ) (N n : ℕ) :
    genStirlingPoly S N n = ∑ k ∈ Finset.range (N + 1), C (S N n k : ℝ) * X ^ k := by rfl

@[simp] theorem coeff_genStirlingPoly (S : ℕ → ℕ → ℕ → ℕ) (N n k : ℕ) :
    (genStirlingPoly S N n).coeff k = if k ≤ N then (S N n k : ℝ) else 0 := by
  rw [genStirlingPoly_def, finsetSum_coeff]; simp only [coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single k (fun b _ hb ↦ by simp [hb.symm])
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]; simp
  · exact Finset.sum_eq_zero fun b hb ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hb) (by omega)

@[simp] theorem eval_genStirlingPoly (S : ℕ → ℕ → ℕ → ℕ) (N n : ℕ) (x : ℝ) :
    (genStirlingPoly S N n).eval x = ∑ k ∈ Finset.range (N + 1), (S N n k : ℝ) * x ^ k := by
  simp [genStirlingPoly_def, eval_finsetSum]

end GeneralizedStirling

/-! ### Exact `N = 2, n = 2` Counts and Disproofs of `S(N; n, 0) = 1` -/

section SmallValuesAndPaperConv

private lemma wordsOfLength_fin2_two :
    wordsOfLength (Fin 2) 2 = {[0, 0], [0, 1], [1, 0], [1, 1]} := by
  ext w; rw [mem_wordsOfLength]; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl | rfl | rfl) <;> rfl⟩
  rcases w with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · simp only [length_nil] at h; omega
  · simp only [length_singleton] at h; omega
  · fin_cases a <;> fin_cases b <;> simp
  · simp only [length_cons] at h; omega

private lemma card_filter_fin2_two (P : List (List (Fin 2)) → Prop) [DecidablePred P] :
    ((wordsOfLength (Fin 2) 2).filter fun w ↦ P (lyndonFactorization w)).card =
      (if P [[0], [0]] then 1 else 0) + (if P [[0, 1]] then 1 else 0) +
        (if P [[1], [0]] then 1 else 0) + (if P [[1], [1]] then 1 else 0) := by
  have h00 : lyndonFactorization ([0, 0] : List (Fin 2)) = [[0], [0]] :=
    (lyndonFactorization_eq_iff.mpr (by rw [isLyndonFactorization_iff]; decide)).symm
  have h01 : lyndonFactorization ([0, 1] : List (Fin 2)) = [[0, 1]] :=
    (lyndonFactorization_eq_iff.mpr (by rw [isLyndonFactorization_iff]; decide)).symm
  have h10 : lyndonFactorization ([1, 0] : List (Fin 2)) = [[1], [0]] :=
    (lyndonFactorization_eq_iff.mpr (by rw [isLyndonFactorization_iff]; decide)).symm
  have h11 : lyndonFactorization ([1, 1] : List (Fin 2)) = [[1], [1]] :=
    (lyndonFactorization_eq_iff.mpr (by rw [isLyndonFactorization_iff]; decide)).symm
  rw [Finset.card_filter, wordsOfLength_fin2_two, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    h00, h01, h10, h11]; omega

/-- Exact values of `genStirlingStrict` at `N = 2, n = 2`: `(0, 1, 1)`. -/
theorem genStirlingStrict_two_two :
    genStirlingStrict 2 2 0 = 0 ∧ genStirlingStrict 2 2 1 = 1 ∧ genStirlingStrict 2 2 2 = 1 := by
  refine ⟨genStirlingStrict_zero_of_pos (by omega) 2, ?_, ?_⟩
  · rw [genStirlingStrict_def, strictLyndonWordsOfLength_def,
      card_filter_fin2_two (fun L ↦ L.length = 1 ∧ L.Nodup)]; decide
  · rw [genStirlingStrict_def, strictLyndonWordsOfLength_def,
      card_filter_fin2_two (fun L ↦ L.length = 2 ∧ L.Nodup)]; decide

/-- Exact values of `genStirlingDistinct` at `N = 2, n = 2`: `(0, 3, 1)`. -/
theorem genStirlingDistinct_two_two :
    genStirlingDistinct 2 2 0 = 0 ∧ genStirlingDistinct 2 2 1 = 3 ∧
      genStirlingDistinct 2 2 2 = 1 := by
  simp only [genStirlingDistinct_def, distinctFactorWordsOfLength_def]
  rw [card_filter_fin2_two (fun L ↦ L.toFinset.card = 0),
    card_filter_fin2_two (fun L ↦ L.toFinset.card = 1),
    card_filter_fin2_two (fun L ↦ L.toFinset.card = 2)]; exact ⟨by decide, by decide, by decide⟩

/-- Exact values of `genStirlingTotalFactors` at `N = 2, n = 2`: `(0, 1, 3)`. -/
theorem genStirlingTotalFactors_two_two :
    genStirlingTotalFactors 2 2 0 = 0 ∧ genStirlingTotalFactors 2 2 1 = 1 ∧
      genStirlingTotalFactors 2 2 2 = 3 := by
  simp only [genStirlingTotalFactors_def, totalFactorWordsOfLength_def]
  rw [card_filter_fin2_two (fun L ↦ L.length = 0),
    card_filter_fin2_two (fun L ↦ L.length = 1),
    card_filter_fin2_two (fun L ↦ L.length = 2)]; exact ⟨by decide, by decide, by decide⟩

/-- Disproof of the Coin Arrangements Identity at `N = 2, n = 2` under `genStirlingPaperConv`:
the alternating sum equals `1 ≠ 0`. -/
theorem coin_arrangements_paperConv_false_two_two :
    ∑ k ∈ Finset.range 3, (-1 : ℤ) ^ k * (genStirlingPaperConv 2 2 k : ℤ) ≠ 0 := by
  have h := genStirlingStrict_two_two
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    genStirlingPaperConv_zero, genStirlingPaperConv_succ, h.2.1, h.2.2]; norm_num

/-- Distinct-factor and total-factor variants also fail the Coin Arrangements Identity at
`N = 2, n = 2` (`-2 ≠ 0` and `2 ≠ 0` directly; `-1 ≠ 0` and `3 ≠ 0` with `S₀ = 1`). -/
theorem coin_arrangements_variants_false_two_two :
    (∑ k ∈ Finset.range 3, (-1 : ℤ) ^ k * (genStirlingDistinct 2 2 k : ℤ) = -2) ∧
      (∑ k ∈ Finset.range 3, (-1 : ℤ) ^ k * (genStirlingTotalFactors 2 2 k : ℤ) = 2) ∧
      (∑ k ∈ Finset.range 3, (-1 : ℤ) ^ k *
        ((if k = 0 then 1 else genStirlingDistinct 2 2 k) : ℤ) = -1) ∧
      (∑ k ∈ Finset.range 3, (-1 : ℤ) ^ k *
        ((if k = 0 then 1 else genStirlingTotalFactors 2 2 k) : ℤ) = 3) := by
  have hd := genStirlingDistinct_two_two; have ht := genStirlingTotalFactors_two_two
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    hd.1, hd.2.1, hd.2.2, ht.1, ht.2.1, ht.2.2]; norm_num

/-- Explicit polynomial `S_2(x) = 1 + x + x^2` under `genStirlingPaperConv` at `N = 2, n = 2`. -/
theorem genStirlingPoly_paperConv_two_two :
    genStirlingPoly genStirlingPaperConv 2 2 = 1 + Polynomial.X + Polynomial.X ^ 2 := by
  have h := genStirlingStrict_two_two; rw [genStirlingPoly_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    genStirlingPaperConv_zero, genStirlingPaperConv_succ, h.2.1, h.2.2, Nat.cast_one, map_one,
    pow_zero, mul_one, pow_one, one_mul, add_assoc]

/-- Disproof of real-rootedness at `N = 2, n = 2` under `genStirlingPaperConv`:
`1 + x + x^2` has no real roots and fails to split over `ℝ`. -/
theorem not_splits_genStirlingPoly_paperConv_two_two :
    ¬ (genStirlingPoly genStirlingPaperConv 2 2).Splits := by
  rw [genStirlingPoly_paperConv_two_two]; intro hsp
  have hne : (1 + X + X ^ 2 : Polynomial ℝ) ≠ 0 := fun h0 ↦ by
    have := congrArg (fun p : Polynomial ℝ ↦ p.eval 0) h0; simp at this
  have hdeg : (1 + X + X ^ 2 : Polynomial ℝ).degree ≠ 0 := by
    rw [degree_eq_natDegree hne,
      show (1 + X + X ^ 2 : Polynomial ℝ).natDegree = 2 by compute_degree!]
    decide
  obtain ⟨x, hx⟩ := hsp.exists_eval_eq_zero hdeg
  simp only [eval_add, eval_one, eval_X, eval_pow] at hx; nlinarith [sq_nonneg (2 * x + 1)]

end SmallValuesAndPaperConv

/-! ### Coin Arrangements Identity (`\label{keycoin1}`) -/

section CoinArrangementsIdentity

private lemma list_eq_of_isChain_ge_of_count_eq {β : Type*} [LinearOrder β] [BEq β] [LawfulBEq β]
    {L₁ L₂ : List β} (h₁ : L₁.IsChain (· ≥ ·)) (h₂ : L₂.IsChain (· ≥ ·))
    (hcnt : ∀ x : β, L₁.count x = L₂.count x) : L₁ = L₂ :=
  (perm_iff_count.mpr hcnt).eq_of_pairwise'
    (isChain_iff_pairwise.mp h₁) (isChain_iff_pairwise.mp h₂)

private lemma sum_map_eq_sum_count {β : Type*} [BEq β] [LawfulBEq β]
    (S : Finset β) (g : β → ℕ) :
    ∀ L : List β, (∀ x ∈ L, x ∈ S) → (L.map g).sum = ∑ x ∈ S, L.count x * g x
  | [], _ => by simp
  | a :: t, hmem => by
    classical
    have ha : a ∈ S := hmem a mem_cons_self
    have iht := sum_map_eq_sum_count S g t fun x hx ↦ hmem x (mem_cons_of_mem a hx)
    have herase : ∑ x ∈ S.erase a, (a :: t).count x * g x = ∑ x ∈ S.erase a, t.count x * g x :=
      Finset.sum_congr rfl fun x hx ↦ by rw [count_cons_of_ne (Finset.ne_of_mem_erase hx).symm]
    rw [map_cons, sum_cons, iht, ← Finset.add_sum_erase S _ ha,
      ← Finset.add_sum_erase S (fun x ↦ (a :: t).count x * g x) ha,
      count_cons_self, Nat.succ_mul, herase]; omega

private lemma pairwise_flatten_map_replicate {β : Type*} [LinearOrder β] (g : β → ℕ) :
    ∀ M : List β, M.Pairwise (· ≥ ·) →
      (M.map (fun l ↦ replicate (g l) l)).flatten.Pairwise (· ≥ ·)
  | [], _ => .nil
  | a :: t, hM => by
    rw [pairwise_cons] at hM; rw [map_cons, flatten_cons, pairwise_append]
    refine ⟨pairwise_replicate_of_refl, pairwise_flatten_map_replicate g t hM.2, ?_⟩
    rintro x hx y hy; rw [mem_replicate] at hx
    obtain ⟨_, hl, hyl⟩ := mem_flatten.mp hy; obtain ⟨b, hb, rfl⟩ := mem_map.mp hl
    exact hx.2 ▸ (mem_replicate.mp hyl).2 ▸ hM.1 b hb

private lemma count_flatten_map_replicate {β : Type*} [BEq β] [LawfulBEq β]
    (g : β → ℕ) (x : β) :
    ∀ M : List β, M.Nodup →
      (M.map (fun l ↦ replicate (g l) l)).flatten.count x = if x ∈ M then g x else 0
  | [], _ => by simp
  | a :: t, hnd => by
    classical
    rw [nodup_cons] at hnd; rw [map_cons, flatten_cons, count_append]
    rw [count_flatten_map_replicate g x t hnd.2]
    by_cases hxa : x = a
    · subst hxa; simp [hnd.1]
    · simp [hxa, count_eq_zero, mem_replicate]

private lemma lyndonFactorization_sort_reverse_flatten {α : Type*} [LinearOrder α]
    {T : Finset (List α)} (hT : ∀ l ∈ T, IsLyndon l) :
    lyndonFactorization (T.sort (· ≤ ·)).reverse.flatten = (T.sort (· ≤ ·)).reverse :=
  (lyndonFactorization_eq_iff.mpr (isLyndonFactorization_iff.mpr
    ⟨fun l hl ↦ hT l (by simpa [mem_reverse] using hl),
      isChain_iff_pairwise.mpr
        (pairwise_reverse.mpr ((Finset.pairwise_sort T (· ≤ ·)).imp fun h ↦ h)), rfl⟩)).symm

private def lyndonWordsUpTo (n N : ℕ) : Finset (List (Fin n)) :=
  (Finset.Icc 1 N).biUnion (lyndonWords (Fin n))

private lemma mem_lyndonWordsUpTo {n N : ℕ} {l : List (Fin n)} :
    l ∈ lyndonWordsUpTo n N ↔ 1 ≤ l.length ∧ l.length ≤ N ∧ IsLyndon l := by
  simp only [lyndonWordsUpTo, Finset.mem_biUnion, Finset.mem_Icc, mem_lyndonWords_iff]
  exact ⟨fun ⟨_, ⟨hm1, hmN⟩, hlen, hly⟩ ↦ ⟨hlen ▸ hm1, hlen ▸ hmN, hly⟩,
    fun ⟨h1, h2, hly⟩ ↦ ⟨l.length, ⟨h1, h2⟩, rfl, hly⟩⟩

private lemma lyndonProd_coeff_eq {N n d : ℕ} (hd : d ≤ N) :
    (∏ l ∈ lyndonWordsUpTo n N, ∑ m ∈ Finset.range (N + 1),
      (X : ℤ[X]) ^ (m * l.length)).coeff d = (n : ℤ) ^ d := by
  let L_le_N := lyndonWordsUpTo n N
  let L_desc : List (List (Fin n)) := (L_le_N.sort (· ≤ ·)).reverse
  have hL_desc_mem (l) : l ∈ L_desc ↔ l ∈ L_le_N := by simp [L_desc, mem_reverse, Finset.mem_sort]
  have hL_desc_nd : L_desc.Nodup := by simp [L_desc, nodup_reverse, Finset.sort_nodup]
  let repCount (φ : L_le_N → Fin (N + 1)) (l : List (Fin n)) : ℕ :=
    if hl : l ∈ L_le_N then (φ ⟨l, hl⟩).val else 0
  let factorList (φ : L_le_N → Fin (N + 1)) : List (List (Fin n)) :=
    (L_desc.map fun l ↦ replicate (repCount φ l) l).flatten
  have hcount_fl (φ : L_le_N → Fin (N + 1)) (x : List (Fin n)) :
      (factorList φ).count x = repCount φ x := by
    dsimp only [factorList]; rw [count_flatten_map_replicate _ _ _ hL_desc_nd]
    by_cases hx : x ∈ L_le_N
    · simp [(hL_desc_mem x).mpr hx]
    · simp [show x ∉ L_desc from fun h ↦ hx ((hL_desc_mem x).mp h), repCount, hx]
  have hsum_fl (φ : L_le_N → Fin (N + 1)) :
      (factorList φ).flatten.length = ∑ l : L_le_N, (φ l).val * l.1.length := by
    rw [length_flatten, sum_map_eq_sum_count L_le_N length (factorList φ)]
    · rw [← Finset.sum_coe_sort L_le_N]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [hcount_fl φ l.1]; simp [repCount, l.2]
    · intro x hx; obtain ⟨_, hr, hxr⟩ := mem_flatten.mp hx; obtain ⟨l, hl, rfl⟩ := mem_map.mp hr
      exact (mem_replicate.mp hxr).2 ▸ (hL_desc_mem l).mp hl
  have hly_fl (φ : L_le_N → Fin (N + 1)) :
      IsLyndonFactorization (factorList φ).flatten (factorList φ) := by
    refine isLyndonFactorization_iff.mpr ⟨fun l hl ↦ ?_, isChain_iff_pairwise.mpr
      (pairwise_flatten_map_replicate _ _ (pairwise_reverse.mpr
        ((Finset.pairwise_sort L_le_N (· ≤ ·)).imp fun h ↦ h))), rfl⟩
    obtain ⟨_, hr, hlr⟩ := mem_flatten.mp hl; obtain ⟨b, hb, rfl⟩ := mem_map.mp hr
    exact (mem_replicate.mp hlr).2 ▸ (mem_lyndonWordsUpTo.mp ((hL_desc_mem b).mp hb)).2.2
  let S_fun := (Finset.univ : Finset (L_le_N → Fin (N + 1))).filter fun φ ↦
    ∑ l : L_le_N, (φ l).val * l.1.length = d
  have hcard_eq : S_fun.card = (wordsOfLength (Fin n) d).card := by
    refine Finset.card_bij (fun φ _ ↦ (factorList φ).flatten) ?_ ?_ ?_
    · intro φ hφ; rw [Finset.mem_filter] at hφ; rw [mem_wordsOfLength, hsum_fl φ, hφ.2]
    · intro φ₁ _ φ₂ _ heq
      have hfl : factorList φ₁ = factorList φ₂ := by
        rw [lyndonFactorization_eq_iff.mpr (hly_fl φ₁),
          lyndonFactorization_eq_iff.mpr (hly_fl φ₂), heq]
      ext l; have hc := congrArg (fun L : List (List (Fin n)) ↦ L.count l.1) hfl
      rw [hcount_fl φ₁ l.1, hcount_fl φ₂ l.1] at hc; simpa [repCount, l.2] using hc
    · intro w hw; rw [mem_wordsOfLength] at hw
      let L := lyndonFactorization w
      have hL := isLyndonFactorization_lyndonFactorization w
      have hmem_L : ∀ x ∈ L, x ∈ L_le_N := fun x hx ↦ mem_lyndonWordsUpTo.mpr
        ⟨length_pos_of_ne_nil (hL.ne_nil hx), (by
          rw [← hL.flatten_eq, length_flatten]
          exact single_le_sum (fun _ _ ↦ Nat.zero_le _) x.length (mem_map_of_mem hx) :
          x.length ≤ w.length).trans (hw ▸ hd), hL.isLyndon hx⟩
      have hcnt_lt (l : L_le_N) : L.count l.1 < N + 1 := by
        have h1 : 1 ≤ l.1.length := (mem_lyndonWordsUpTo.mp l.2).1
        have hprod : L.count l.1 * l.1.length ≤ d := by
          rw [← hw, ← hL.flatten_eq, length_flatten,
            sum_map_eq_sum_count L_le_N length L hmem_L, ← Finset.sum_coe_sort L_le_N]
          exact Finset.single_le_sum (f := fun x : L_le_N ↦ L.count x.1 * x.1.length)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)
        nlinarith
      let φ : L_le_N → Fin (N + 1) := fun l ↦ ⟨L.count l.1, hcnt_lt l⟩
      refine ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ φ, ?_⟩, ?_⟩
      · rw [Finset.sum_coe_sort L_le_N (fun x ↦ L.count x * x.length),
          ← sum_map_eq_sum_count L_le_N length L hmem_L, ← length_flatten, hL.flatten_eq, hw]
      · have hL_eq : factorList φ = L :=
          list_eq_of_isChain_ge_of_count_eq (hly_fl φ).isChain hL.isChain fun x ↦ by
            rw [hcount_fl φ x]; by_cases hx : x ∈ L_le_N
            · simp [repCount, hx, φ]
            · simp only [repCount, hx, ↓reduceDIte]
              exact (count_eq_zero.mpr fun hxin ↦ hx (hmem_L x hxin)).symm
        rw [hL_eq, hL.flatten_eq]
  rw [← Finset.prod_coe_sort L_le_N]
  have hprod_eq :
      (∏ l : L_le_N, ∑ m ∈ Finset.range (N + 1), (X : ℤ[X]) ^ (m * l.1.length)) =
        ∑ φ : L_le_N → Fin (N + 1),
          (X : ℤ[X]) ^ (∑ l : L_le_N, (φ l).val * l.1.length) := by
    simp_rw [← Fin.sum_univ_eq_sum_range
      (fun m ↦ (X : ℤ[X]) ^ (m * (_ : L_le_N).1.length)) (N + 1)]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    exact Finset.sum_congr rfl fun φ _ ↦
      Finset.prod_pow_eq_pow_sum Finset.univ (fun l : L_le_N ↦ (φ l).val * l.1.length) _
  rw [hprod_eq, finsetSum_coeff]; simp only [coeff_X_pow]; simp_rw [eq_comm (a := d)]
  rw [show (∑ φ : L_le_N → Fin (N + 1),
      if ∑ l : L_le_N, (φ l).val * l.1.length = d then (1 : ℤ) else 0) = (S_fun.card : ℤ) by
    rw [← Finset.sum_boole], hcard_eq, card_wordsOfLength, Fintype.card_fin]; push_cast; rfl

private lemma coeff_mul_eq_of_coeff_le {N : ℕ} {A P Q : ℤ[X]}
    (h : ∀ d ≤ N, P.coeff d = Q.coeff d) : ∀ d ≤ N, (A * P).coeff d = (A * Q).coeff d := by
  intro d hd; rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [h ij.2 ((by have := Finset.mem_antidiagonal.mp hij; omega : ij.2 ≤ d).trans hd)]

private lemma prod_coeff_eq_one_of_coeff_le {ι : Type*} {N : ℕ} (S : Finset ι) (f : ι → ℤ[X])
    (hf : ∀ i ∈ S, ∀ d ≤ N, (f i).coeff d = (1 : ℤ[X]).coeff d) :
    ∀ d ≤ N, (∏ i ∈ S, f i).coeff d = (1 : ℤ[X]).coeff d := by
  classical
  induction S using Finset.induction with
  | empty => intro d _; simp
  | @insert a s ha ih =>
    intro d hd; rw [Finset.prod_insert ha]
    have h1 := coeff_mul_eq_of_coeff_le (A := f a)
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) d hd
    rw [mul_one] at h1; rw [h1]; exact hf a (Finset.mem_insert_self a s) d hd

private lemma one_sub_mul_geom_sum {R : Type*} [Ring R] (x : R) (m : ℕ) :
    (1 - x) * ∑ i ∈ Finset.range m, x ^ i = 1 - x ^ m := by
  calc (1 - x) * ∑ i ∈ Finset.range m, x ^ i
      = -((x - 1) * ∑ i ∈ Finset.range m, x ^ i) := by rw [← neg_mul, neg_sub]
    _ = -(x ^ m - 1) := by rw [mul_geom_sum]
    _ = 1 - x ^ m := neg_sub _ _

private lemma prod_one_sub_X_pow_coeff_eq {N n : ℕ} :
    ∀ d ≤ N,
      (∏ l ∈ lyndonWordsUpTo n N, (1 - (X : ℤ[X]) ^ l.length)).coeff d =
        (1 - C (n : ℤ) * X).coeff d := by
  let L_le_N := lyndonWordsUpTo n N
  let A : ℤ[X] := ∏ l ∈ L_le_N, (1 - (X : ℤ[X]) ^ l.length)
  let B : ℤ[X] := 1 - C (n : ℤ) * X
  let G : ℤ[X] := ∏ l ∈ L_le_N, ∑ m ∈ Finset.range (N + 1), (X : ℤ[X]) ^ (m * l.length)
  let H : ℤ[X] := ∑ k ∈ Finset.range (N + 1), C ((n : ℤ) ^ k) * X ^ k
  have hGH : ∀ d ≤ N, G.coeff d = H.coeff d := fun d hd ↦ by
    rw [lyndonProd_coeff_eq hd]; simp only [H, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single d (fun b _ hb ↦ by simp [hb.symm])
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]; simp
  have hAG : ∀ d ≤ N, (A * G).coeff d = (1 : ℤ[X]).coeff d := by
    have hAG_eq : A * G = ∏ l ∈ L_le_N, (1 - (X : ℤ[X]) ^ ((N + 1) * l.length)) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun l _ ↦ ?_
      have hgeom := one_sub_mul_geom_sum ((X : ℤ[X]) ^ l.length) (N + 1)
      simp_rw [← pow_mul, Nat.mul_comm l.length _] at hgeom; exact hgeom
    rw [hAG_eq]; refine prod_coeff_eq_one_of_coeff_le L_le_N _ fun l hl d hd ↦ ?_
    have hl1 : 1 ≤ l.length := (mem_lyndonWordsUpTo.mp hl).1
    simp [coeff_one, coeff_X_pow, (by nlinarith : d < (N + 1) * l.length).ne]
  have hBH : ∀ d ≤ N, (B * H).coeff d = (1 : ℤ[X]).coeff d := fun d hd ↦ by
    have hH_eq : H = ∑ k ∈ Finset.range (N + 1), (C (n : ℤ) * X) ^ k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, ← map_pow]
    rw [show B * H = 1 - (C (n : ℤ) * X) ^ (N + 1) from
        hH_eq ▸ one_sub_mul_geom_sum (C (n : ℤ) * X) (N + 1), mul_pow, ← map_pow, coeff_sub,
      coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), sub_zero]
  intro d hd
  have hmul := coeff_mul_eq_of_coeff_le (A := A * B) hGH d hd
  rw [show A * B * G = B * (A * G) by ring, show A * B * H = A * (B * H) by ring] at hmul
  rw [← (by simpa [mul_one] using coeff_mul_eq_of_coeff_le (A := B) hAG d hd :
      (B * (A * G)).coeff d = B.coeff d),
    ← (by simpa [mul_one] using coeff_mul_eq_of_coeff_le (A := A) hBH d hd :
      (A * (B * H)).coeff d = A.coeff d), hmul]

private lemma prod_one_sub_X_pow_coeff_N_eq_sum {N n : ℕ} :
    (∏ l ∈ lyndonWordsUpTo n N, (1 - (X : ℤ[X]) ^ l.length)).coeff N =
      ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (genStirlingStrict N n k : ℤ) := by
  let L_le_N := lyndonWordsUpTo n N
  have hexp :
      (∏ l ∈ L_le_N, (1 - (X : ℤ[X]) ^ l.length)) =
        ∑ T ∈ L_le_N.powerset, C ((-1 : ℤ) ^ T.card) * (X : ℤ[X]) ^ (∑ l ∈ T, l.length) := by
    simp_rw [sub_eq_add_neg]; rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Finset.prod_neg, Finset.prod_pow_eq_pow_sum]; simp [map_pow]
  rw [hexp, finsetSum_coeff]; simp only [coeff_C_mul_X_pow]; simp_rw [eq_comm (a := N)]
  have hsplit :
      (∑ T ∈ L_le_N.powerset, if ∑ l ∈ T, l.length = N then (-1 : ℤ) ^ T.card else 0) =
        ∑ k ∈ Finset.range (N + 1),
          ∑ T ∈ (L_le_N.powersetCard k).filter (fun T ↦ ∑ l ∈ T, l.length = N), (-1 : ℤ) ^ k := by
    rw [← Finset.sum_filter (p := fun T : Finset (List (Fin n)) ↦ ∑ l ∈ T, l.length = N),
      ← Finset.sum_fiberwise_of_maps_to (s := L_le_N.powerset.filter
        (fun T ↦ ∑ l ∈ T, l.length = N)) (t := Finset.range (N + 1)) (g := Finset.card)
        (f := fun T ↦ (-1 : ℤ) ^ T.card) fun T hT ↦ by
          rw [Finset.mem_filter, Finset.mem_powerset] at hT
          have hle : T.card ≤ ∑ l ∈ T, l.length := by
            simpa using Finset.sum_le_sum fun l hl ↦ (mem_lyndonWordsUpTo.mp (hT.1 hl)).1
          rw [Finset.mem_range]; omega]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (L_le_N.powerset.filter (fun T ↦ ∑ l ∈ T, l.length = N)).filter
        (fun T ↦ T.card = k) =
        (L_le_N.powersetCard k).filter (fun T ↦ ∑ l ∈ T, l.length = N) by
      ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]; tauto]
    exact Finset.sum_congr rfl fun T hT ↦ by
      rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2]
  rw [hsplit]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm, genStirlingStrict_def]; congr 2
  refine Finset.card_bij (fun T _ ↦ (T.sort (· ≤ ·)).reverse.flatten) ?_ ?_ ?_
  · intro T hT; rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    rcases hT with ⟨⟨hTL, hcard⟩, hsum⟩
    have hlen_flat : (T.sort (· ≤ ·)).reverse.flatten.length = N := by
      rw [length_flatten, show ((T.sort (· ≤ ·)).reverse.map length).sum =
          ((T.sort (· ≤ ·)).map length).sum by simp [map_reverse, sum_reverse],
        ← sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset, hsum]
    rw [mem_strictLyndonWordsOfLength, lyndonFactorization_sort_reverse_flatten fun l hl ↦
      (mem_lyndonWordsUpTo.mp (hTL hl)).2.2]
    exact ⟨hlen_flat, by simp [hcard], by simp [nodup_reverse, Finset.sort_nodup]⟩
  · intro T₁ hT₁ T₂ hT₂ heq; rw [Finset.mem_filter, Finset.mem_powersetCard] at hT₁ hT₂
    have hcfl := congrArg lyndonFactorization heq
    rw [lyndonFactorization_sort_reverse_flatten fun l hl ↦
        (mem_lyndonWordsUpTo.mp (hT₁.1.1 hl)).2.2,
      lyndonFactorization_sort_reverse_flatten fun l hl ↦
        (mem_lyndonWordsUpTo.mp (hT₂.1.1 hl)).2.2] at hcfl
    simpa only [Finset.sort_toFinset] using congrArg List.toFinset (reverse_inj.mp hcfl)
  · intro w hw; rw [mem_strictLyndonWordsOfLength] at hw; rcases hw with ⟨hlen_w, hlen_L, hnd_L⟩
    let L := lyndonFactorization w
    have hL := isLyndonFactorization_lyndonFactorization w
    have hTL : L.toFinset ⊆ L_le_N := fun l hl ↦ by
      have hlL := mem_toFinset.mp hl
      exact mem_lyndonWordsUpTo.mpr ⟨length_pos_of_ne_nil (hL.ne_nil hlL), (by
        rw [← hL.flatten_eq, length_flatten]
        exact single_le_sum (fun _ _ ↦ Nat.zero_le _) l.length (mem_map_of_mem hlL) :
        l.length ≤ w.length).trans hlen_w.le, hL.isLyndon hlL⟩
    refine ⟨L.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hTL,
      by rw [toFinset_card_of_nodup hnd_L, hlen_L]⟩,
      by rw [sum_toFinset _ hnd_L, ← length_flatten, hL.flatten_eq, hlen_w]⟩, ?_⟩
    have hsort_eq : L.toFinset.sort (· ≤ ·) = L.reverse :=
      ((Finset.sort_perm_toList L.toFinset (· ≤ ·)).trans
        ((toFinset_toList hnd_L).trans (reverse_perm L).symm)).eq_of_pairwise'
        (Finset.pairwise_sort L.toFinset (· ≤ ·))
        (pairwise_reverse.mpr ((isChain_iff_pairwise.mp hL.isChain).imp fun h ↦ h))
    rw [hsort_eq, reverse_reverse, hL.flatten_eq]

/-- **Coin Arrangements Identity**: for every `N ≥ 2` and every `n : ℕ`,
`∑_{k=0}^N (-1)^k S(N; n, k) = 0` under `genStirlingStrict`. -/
theorem coin_arrangements_identity {N n : ℕ} (hN : 2 ≤ N) :
    ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (genStirlingStrict N n k : ℤ) = 0 := by
  rw [← prod_one_sub_X_pow_coeff_N_eq_sum, prod_one_sub_X_pow_coeff_eq N le_rfl,
    coeff_sub, coeff_one, coeff_C_mul_X]
  simp [show N ≠ 0 by omega, show N ≠ 1 by omega]

/-- For `N ≥ 2` and `n : ℕ`, `genStirlingPoly genStirlingStrict N n` vanishes at `x = -1`. -/
theorem eval_neg_one_genStirlingPoly_eq_zero {N n : ℕ} (hN : 2 ≤ N) :
    (genStirlingPoly genStirlingStrict N n).eval (-1) = 0 := by
  rw [eval_genStirlingPoly]
  have hz := congrArg (Int.cast (R := ℝ)) (coin_arrangements_identity (n := n) hN)
  push_cast at hz; simpa only [mul_comm ((-1 : ℝ) ^ _)] using hz

/-- For `N ≥ 2` and `n : ℕ`, `x = -1` is a real root of `genStirlingPoly genStirlingStrict N n`. -/
theorem isRoot_neg_one_genStirlingPoly {N n : ℕ} (hN : 2 ≤ N) :
    (genStirlingPoly genStirlingStrict N n).IsRoot (-1) :=
  eval_neg_one_genStirlingPoly_eq_zero hN

/-- At `N = 1, n = 1`, `genStirlingPoly genStirlingStrict 1 1 = X`, with unique root `0 ≠ -1`. -/
theorem genStirlingPoly_strict_one_one :
    genStirlingPoly genStirlingStrict 1 1 = Polynomial.X := by
  have h0 : genStirlingStrict 1 1 0 = 0 := genStirlingStrict_zero_of_pos le_rfl 1
  have h1 : genStirlingStrict 1 1 1 = 1 := by
    rw [genStirlingStrict_one_eq_card_lyndonWords, card_lyndonWords_one, Fintype.card_fin]
  simp [genStirlingPoly_def, Finset.sum_range_succ, h0, h1]

/-- At `N = 1, n = 1`, `-1` is not a root of `genStirlingPoly genStirlingStrict 1 1`. -/
theorem not_isRoot_neg_one_genStirlingPoly_one_one :
    ¬ (genStirlingPoly genStirlingStrict 1 1).IsRoot (-1) := by
  rw [genStirlingPoly_strict_one_one, IsRoot.def, eval_X]; norm_num

end CoinArrangementsIdentity

/-! ### Real-Roots Conjecture and `l`-Uniform Words -/

section RealRootsConjectureAndUniformWords

/-- **Generalized Stirling Cycle Polynomial Real-Roots Conjecture**: for all `1 ≤ n ≤ N`,
`S_N(x)` splits completely into linear factors over `ℝ`. -/
def GeneralizedStirlingRealRootsConjecture : Prop :=
  ∀ ⦃N n : ℕ⦄, 1 ≤ n → n ≤ N → (genStirlingPoly genStirlingStrict N n).Splits

theorem generalizedStirlingRealRootsConjecture_def :
    GeneralizedStirlingRealRootsConjecture =
      (∀ ⦃N n : ℕ⦄, 1 ≤ n → n ≤ N → (genStirlingPoly genStirlingStrict N n).Splits) := by rfl

@[grind =] theorem generalizedStirlingRealRootsConjecture_iff :
    GeneralizedStirlingRealRootsConjecture ↔
      ∀ ⦃N n : ℕ⦄, 1 ≤ n → n ≤ N → (genStirlingPoly genStirlingStrict N n).Splits := by
  exact Iff.rfl

/-- For `N = 1` and all `n : ℕ`, `S_1(x) = n * x` splits over `ℝ`. -/
theorem splits_genStirlingPoly_one (n : ℕ) : (genStirlingPoly genStirlingStrict 1 n).Splits := by
  have h0 : genStirlingStrict 1 n 0 = 0 := genStirlingStrict_zero_of_pos le_rfl n
  have hpoly : genStirlingPoly genStirlingStrict 1 n = C (genStirlingStrict 1 n 1 : ℝ) * X := by
    simp [genStirlingPoly_def, Finset.sum_range_succ, h0]
  rw [hpoly]; exact (Splits.C _).mul Splits.X

/-- For `N = 2` and all `n : ℕ`, `S_2(x) = S(2; n, 1) * x * (x + 1)` splits over `ℝ`. -/
theorem splits_genStirlingPoly_two (n : ℕ) : (genStirlingPoly genStirlingStrict 2 n).Splits := by
  have h0 : genStirlingStrict 2 n 0 = 0 := genStirlingStrict_zero_of_pos (by omega) n
  have hid := coin_arrangements_identity (N := 2) (n := n) (by omega)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, h0] at hid
  have heq : genStirlingStrict 2 n 1 = genStirlingStrict 2 n 2 := by omega
  have hpoly : genStirlingPoly genStirlingStrict 2 n =
      C (genStirlingStrict 2 n 1 : ℝ) * X * (X + 1) := by
    rw [genStirlingPoly_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, h0, heq,
      Nat.cast_zero, map_zero, zero_mul, zero_add, pow_one]; ring
  rw [hpoly]; exact ((Splits.C _).mul Splits.X).mul (Splits.X_add_C 1)

private lemma strictLyndon_three_factors {n : ℕ} {w : List (Fin n)}
    (hw : w ∈ strictLyndonWordsOfLength (Fin n) 3 3) :
    ∃ a b c : Fin n, c < b ∧ b < a ∧ w = [a, b, c] := by
  rw [mem_strictLyndonWordsOfLength_iff_isChain_gt] at hw
  rcases hw with ⟨hwlen, hgt, hlenL⟩
  have hL := isLyndonFactorization_lyndonFactorization w
  rcases hL_eq : lyndonFactorization w with _ | ⟨l₁, _ | ⟨l₂, _ | ⟨l₃, _ | t⟩⟩⟩ <;>
    try (exfalso; simp only [hL_eq, length_nil, length_cons] at hlenL; omega)
  have hne1 : 1 ≤ l₁.length := length_pos_of_ne_nil (hL.ne_nil (by simp [hL_eq]))
  have hne2 : 1 ≤ l₂.length := length_pos_of_ne_nil (hL.ne_nil (by simp [hL_eq]))
  have hne3 : 1 ≤ l₃.length := length_pos_of_ne_nil (hL.ne_nil (by simp [hL_eq]))
  have hfl := hL.flatten_eq
  have hlen_sum : l₁.length + l₂.length + l₃.length = 3 := by
    have := congrArg length hfl; simpa [hL_eq, hwlen, Nat.add_assoc] using this
  obtain ⟨a, ha⟩ := length_eq_one_iff.mp (by omega : l₁.length = 1)
  obtain ⟨b, hb⟩ := length_eq_one_iff.mp (by omega : l₂.length = 1)
  obtain ⟨c, hc⟩ := length_eq_one_iff.mp (by omega : l₃.length = 1)
  rw [hL_eq, ha, hb, hc, isChain_cons_cons, isChain_pair] at hgt; rw [hL_eq, ha, hb, hc] at hfl
  exact ⟨a, b, c, (lex_singleton_iff (r := (· < ·)) c b).mp hgt.2,
    (lex_singleton_iff (r := (· < ·)) b a).mp hgt.1, by simpa using hfl.symm⟩

/-- For `N = 3, n = 2`, `S_3(x) = 2x + 2x^2 = 2x(x + 1)` splits over `ℝ`. -/
theorem splits_genStirlingPoly_three_two : (genStirlingPoly genStirlingStrict 3 2).Splits := by
  have h0 : genStirlingStrict 3 2 0 = 0 := genStirlingStrict_zero_of_pos (by omega) 2
  have h1 : genStirlingStrict 3 2 1 = 2 := by
    rw [genStirlingStrict_one_eq_card_lyndonWords]; decide
  have h3 : genStirlingStrict 3 2 3 = 0 := by
    rw [genStirlingStrict_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw; obtain ⟨a, b, c, hcb, hba, _⟩ := strictLyndon_three_factors hw; omega
  have hid := coin_arrangements_identity (N := 3) (n := 2) (by omega)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    h0, h1, h3] at hid
  have h2 : genStirlingStrict 3 2 2 = 2 := by omega
  have hpoly : genStirlingPoly genStirlingStrict 3 2 = C 2 * X * (X + 1) := by
    rw [genStirlingPoly_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, h0, h1, h2,
      h3, Nat.cast_zero, Nat.cast_ofNat, map_zero, map_ofNat, zero_mul, zero_add, add_zero]; ring
  rw [hpoly]; exact ((Splits.C 2).mul Splits.X).mul (Splits.X_add_C 1)

/-- For `N = 3, n = 3`, `S_3(x) = 8x + 9x^2 + x^3 = x(x + 1)(x + 8)` splits over `ℝ`. -/
theorem splits_genStirlingPoly_three_three : (genStirlingPoly genStirlingStrict 3 3).Splits := by
  have h0 : genStirlingStrict 3 3 0 = 0 := genStirlingStrict_zero_of_pos (by omega) 3
  have h1 : genStirlingStrict 3 3 1 = 8 := by
    rw [genStirlingStrict_one_eq_card_lyndonWords]; decide
  have h3_set : strictLyndonWordsOfLength (Fin 3) 3 3 = {[2, 1, 0]} := by
    ext w; rw [Finset.mem_singleton]; refine ⟨fun hw ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨a, b, c, hcb, hba, hw_eq⟩ := strictLyndon_three_factors hw
      rw [hw_eq, (Fin.ext (by omega) : a = 2), (Fin.ext (by omega) : b = 1),
        (Fin.ext (by omega) : c = 0)]
    · subst h
      have hcfl : lyndonFactorization ([2, 1, 0] : List (Fin 3)) = [[2], [1], [0]] :=
        (lyndonFactorization_eq_iff.mpr (by rw [isLyndonFactorization_iff]; decide)).symm
      rw [mem_strictLyndonWordsOfLength, hcfl]; exact ⟨rfl, rfl, by decide⟩
  have h3 : genStirlingStrict 3 3 3 = 1 := by
    rw [genStirlingStrict_def, h3_set, Finset.card_singleton]
  have hid := coin_arrangements_identity (N := 3) (n := 3) (by omega)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    h0, h1, h3] at hid
  have h2 : genStirlingStrict 3 3 2 = 9 := by omega
  have hpoly : genStirlingPoly genStirlingStrict 3 3 = X * (X + 1) * (X + C 8) := by
    rw [genStirlingPoly_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, h0, h1, h2,
      h3, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, map_zero, map_one, map_ofNat, zero_mul,
      zero_add, one_mul]; ring
  rw [hpoly]; exact (Splits.X.mul (Splits.X_add_C 1)).mul (Splits.X_add_C 8)

/-- A word `w : List α` over an alphabet `α` is **`l`-uniform** if every letter `a : α` appears in
`w` exactly `l` times. -/
def IsUniformWord {α : Type*} [DecidableEq α] (l : ℕ) (w : List α) : Prop :=
  ∀ a : α, w.count a = l

theorem isUniformWord_def {α : Type*} [DecidableEq α] (l : ℕ) (w : List α) :
    IsUniformWord l w = (∀ a : α, w.count a = l) := by rfl

@[simp, grind =] theorem isUniformWord_iff {α : Type*} [DecidableEq α] {l : ℕ} {w : List α} :
    IsUniformWord l w ↔ ∀ a : α, w.count a = l := by exact Iff.rfl

/-- Decidability of `IsUniformWord l` over a finite alphabet with decidable equality. -/
instance instDecidablePredIsUniformWord {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ) :
    DecidablePred (IsUniformWord (α := α) l) :=
  fun _ ↦ decidable_of_iff _ isUniformWord_iff.symm

/-- Every `l`-uniform word over `α` has length `l * Fintype.card α`. -/
theorem IsUniformWord.length_eq {α : Type*} [Fintype α] [DecidableEq α] {l : ℕ} {w : List α}
    (hw : IsUniformWord l w) : w.length = l * Fintype.card α := by
  have hsum : w.length = ∑ a ∈ Finset.univ, w.count a * 1 := by
    rw [← sum_map_eq_sum_count Finset.univ (fun _ ↦ 1) w (fun _ _ ↦ Finset.mem_univ _)]; simp
  simp only [mul_one, hw _, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hsum
  exact hsum

/-- `1`-uniform words over `α` correspond exactly to permutations of `α` (`w.Nodup` and
`w.length = Fintype.card α`). -/
theorem one_uniform_iff_perm {α : Type*} [Fintype α] [DecidableEq α] {w : List α} :
    IsUniformWord 1 w ↔ w.Nodup ∧ w.length = Fintype.card α := by
  refine ⟨fun hw ↦ ⟨nodup_iff_count_le_one.mpr fun a ↦ (hw a).le, by simpa using hw.length_eq⟩,
    ?_⟩
  rintro ⟨hnd, hlen⟩ a
  have hcard : w.toFinset.card = (Finset.univ : Finset α).card := by
    rw [toFinset_card_of_nodup hnd, hlen, Finset.card_univ]
  have hpos : 1 ≤ w.count a := count_pos_iff.mpr
    (mem_toFinset.mp (Finset.eq_univ_of_card w.toFinset hcard ▸ Finset.mem_univ a))
  have hle : w.count a ≤ 1 := nodup_iff_count_le_one.mp hnd a
  omega

/-- Canonical bijection between `1`-uniform words over `Fin n` and permutations
`Equiv.Perm (Fin n)` (`main.tex:457`). -/
noncomputable def equivPerm_one_uniform (n : ℕ) :
    {w : List (Fin n) // IsUniformWord 1 w} ≃ Equiv.Perm (Fin n) where
  toFun w :=
    Equiv.ofBijective
      (fun i : Fin n ↦
        w.1[i.val]'(((one_uniform_iff_perm.mp w.2).2.trans (Fintype.card_fin n)).symm ▸ i.isLt))
      (Finite.injective_iff_bijective.mp fun i j hij ↦
        Fin.ext ((one_uniform_iff_perm.mp w.2).1.eq_of_getElem_eq
          (((one_uniform_iff_perm.mp w.2).2.trans (Fintype.card_fin n)).symm ▸ i.isLt)
          (((one_uniform_iff_perm.mp w.2).2.trans (Fintype.card_fin n)).symm ▸ j.isLt) hij))
  invFun σ :=
    ⟨List.ofFn σ, one_uniform_iff_perm.mpr ⟨List.nodup_ofFn.mpr σ.injective,
      by rw [List.length_ofFn, Fintype.card_fin]⟩⟩
  left_inv w := by
    apply Subtype.ext
    refine List.ext_getElem ?_ fun i hi₁ _ ↦ ?_
    · rw [List.length_ofFn, (one_uniform_iff_perm.mp w.2).2, Fintype.card_fin]
    · exact (List.getElem_ofFn hi₁).trans (Equiv.ofBijective_apply _ _ _)
  right_inv σ := by
    ext i
    rw [Equiv.ofBijective_apply, List.getElem_ofFn]

@[simp] theorem equivPerm_one_uniform_apply (n : ℕ)
    (w : {w : List (Fin n) // IsUniformWord 1 w}) (i : Fin n) :
    (equivPerm_one_uniform n w) i =
      w.1[i.val]'(((one_uniform_iff_perm.mp w.2).2.trans (Fintype.card_fin n)).symm ▸ i.isLt) :=
  by rfl

@[simp] theorem equivPerm_one_uniform_symm_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ((equivPerm_one_uniform n).symm σ).1 = List.ofFn σ := by rfl

/-- Finite set of `l`-uniform words over `Fin n` with `k` strictly decreasing Lyndon factors. -/
noncomputable def uniformStrictLyndonWords (l n k : ℕ) : Finset (List (Fin n)) :=
  (strictLyndonWordsOfLength (Fin n) (l * n) k).filter (IsUniformWord l)

theorem uniformStrictLyndonWords_def (l n k : ℕ) :
    uniformStrictLyndonWords l n k =
      (strictLyndonWordsOfLength (Fin n) (l * n) k).filter (IsUniformWord l) := by rfl

@[simp, grind =] theorem mem_uniformStrictLyndonWords {l n k : ℕ} {w : List (Fin n)} :
    w ∈ uniformStrictLyndonWords l n k ↔
      w ∈ strictLyndonWordsOfLength (Fin n) (l * n) k ∧ IsUniformWord l w := by
  rw [uniformStrictLyndonWords_def, Finset.mem_filter]

/-- The `l`-uniform generalized Stirling cycle numbers. -/
noncomputable def uniformGenStirling (l n k : ℕ) : ℕ :=
  (uniformStrictLyndonWords l n k).card

theorem uniformGenStirling_def (l n k : ℕ) :
    uniformGenStirling l n k = (uniformStrictLyndonWords l n k).card := by rfl

/-- For `1`-uniform words, the Chen–Fox–Lyndon factorization has `Nodup` factors. -/
theorem IsUniformWord.lyndonFactorization_nodup_of_one {α : Type*} [LinearOrder α]
    {w : List α} (hw : IsUniformWord 1 w) : (lyndonFactorization w).Nodup := by
  have hnd : w.Nodup := nodup_iff_count_le_one.mpr fun a ↦ (hw a).le
  rw [← (isLyndonFactorization_lyndonFactorization w).flatten_eq] at hnd
  rw [nodup_iff_pairwise_ne]
  have hne : ∀ l ∈ lyndonFactorization w, l ≠ [] :=
    fun l hl ↦ (isLyndonFactorization_lyndonFactorization w).ne_nil hl
  generalize lyndonFactorization w = L at hnd hne
  induction L with
  | nil => exact .nil
  | cons a t ih =>
    rw [flatten_cons, nodup_append] at hnd
    refine .cons (fun b hb heq ↦ ?_) (ih hnd.2.1 fun l hl ↦ hne l (mem_cons_of_mem a hl))
    obtain ⟨x, hx⟩ := exists_mem_of_ne_nil a (hne a mem_cons_self)
    exact hnd.2.2 x hx x (mem_flatten.mpr ⟨b, hb, heq ▸ hx⟩) rfl

end RealRootsConjectureAndUniformWords

end Papers.arxiv_2205_13752
