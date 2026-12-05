module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seokhwan Choi, Hanpil Kang, Dongjae Lim,
   "Simple deterministic O(n log n) algorithm finding a solution of Erd\H{o}s-Ginzburg-Ziv
   theorem", arXiv:2208.07728 (v1), https://arxiv.org/abs/2208.07728. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ZeroSumSubsequence
public import Mathlib.Algebra.Ring.Pointwise.Finset
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Erdős–Ginzburg–Ziv Theorem and Its Elementary Proof

This module formalizes Section 1 of Seokhwan Choi, Hanpil Kang, and Dongjae Lim,
*"Simple deterministic $\mathcal{O}(n \log n)$ algorithm finding a solution of
Erdős-Ginzburg-Ziv theorem"* (`arXiv:2208.07728v1`, `egz.tex`,
lines 63–185).

We formalize:
- The proposition $\mathrm{EGZ}(n)$ (`EgzProp`), index-subset solutions (`IsEgzSolution`),
  $0$–$1$ indicator-array solutions (`IsEgzIndicator`), and their equivalence with nonemptiness of
  the canonical zero-sum subsequence family `AddCommMonoid.zeroSumSubseqs` over `ZMod n`.
- Remainder sorting modulo $p$ (`modRem`, `IsModSorted`, `exists_perm_isModSorted`) and the
  equal-remainder contiguous window case (`isEgzSolution_windowFinset_of_isModSorted`).
- Paired remainder differences $d_j = b_{j+p} - b_j$ (`pairDiff`), the recursive prefix remainder
  sets $S_i$ (`prefixRemainderSet`), and modular sumsets $X \oplus_p Y$ (`modSumset`).
- **Lemma 1** (`prefixRemainderSet_succ`): $S_i = S_{i-1} \oplus_p \{0, d_{i-1}\}$ for
  $2 \le i \le p$.
- **Lemma 2** (`ssubset_modSumset_pair` and counterexample `not_ssubset_modSumset_univ` for
  $S = \mathrm{univ}$): for a nonempty proper subset $S \subsetneq \mathbb{Z}/p\mathbb{Z}$ and an
  integer $a$ not divisible by prime $p$, $S \subsetneq S \oplus_p \{0, a\}$, proved via the
  paper's multiplicative-inverse step $k \equiv (y - x) a^{-1} \pmod{p}$.
- **Lemma 3** (`le_card_prefixRemainderSet`): $|S_i| \ge i$ for $1 \le i \le p$ when
  $p \nmid d_j$, yielding $S_p = \mathbb{Z}/p\mathbb{Z}$ and $0 \in S_p$.
- **Theorem 1** (`egzProp_prime`): $\mathrm{EGZ}(p)$ holds for every prime $p$.
- **Theorem 2** (`egzProp_mul`): $\mathrm{EGZ}(p) \wedge \mathrm{EGZ}(q) \to \mathrm{EGZ}(p q)$,
  proved by extracting $2p - 1$ pairwise disjoint $q$-element blocks with sum divisible by $q$.
- **Theorem 3** (`egzProp_of_pos`): $\mathrm{EGZ}(n)$ holds for every positive integer $n$, proved
  by strong induction from $\mathrm{EGZ}(1)$, Theorem 1, and Theorem 2.

## Main declarations

- `Papers.«arxiv-2208.07728».IsEgzSolution`
- `Papers.«arxiv-2208.07728».IsEgzIndicator`
- `Papers.«arxiv-2208.07728».EgzProp`
- `Papers.«arxiv-2208.07728».modRem`, `Papers.«arxiv-2208.07728».IsModSorted`
- `Papers.«arxiv-2208.07728».pairDiff`, `Papers.«arxiv-2208.07728».choiceFinset`,
  `Papers.«arxiv-2208.07728».prefixRemainderSet`, `Papers.«arxiv-2208.07728».modSumset`
- `Papers.«arxiv-2208.07728».prefixRemainderSet_succ` (Lemma 1)
- `Papers.«arxiv-2208.07728».not_ssubset_modSumset_univ`,
  `Papers.«arxiv-2208.07728».ssubset_modSumset_pair` (Lemma 2)
- `Papers.«arxiv-2208.07728».le_card_prefixRemainderSet` (Lemma 3)
- `Papers.«arxiv-2208.07728».egzProp_prime` (Theorem 1)
- `Papers.«arxiv-2208.07728».egzProp_mul` (Theorem 2)
- `Papers.«arxiv-2208.07728».egzProp_of_pos` (Theorem 3)

## Source correspondence

- `egz.tex`, lines 65–73 (Definition of $\mathrm{EGZ}(n)$ and
  Theorem 1): `IsEgzSolution`, `EgzProp`, `egzProp_prime`.
- `egz.tex`, lines 75–90 (Sorting modulo $p$, $S_i$, and
  $\oplus_p$): `modRem`, `IsModSorted`, `exists_perm_isModSorted`, `windowFinset`,
  `isEgzSolution_windowFinset_of_isModSorted`, `pairDiff`, `choiceFinset`, `prefixRemainderSet`,
  `modSumset`.
- `egz.tex`, lines 91–122 (Lemma 1): `prefixRemainderSet_succ`.
- `egz.tex`, lines 128–137 (Lemma 2): `ssubset_modSumset_pair`,
  `not_ssubset_modSumset_univ`.
- `egz.tex`, lines 143–160 (Lemma 3 and completion of Theorem 1):
  `le_card_prefixRemainderSet`, `prefixRemainderSet_self_eq_univ`, `zero_mem_prefixRemainderSet`.
- `egz.tex`, lines 166–173 (Theorem 2):
  `exists_disjoint_egz_blocks`, `egzProp_mul`.
- `egz.tex`, lines 178–185 (Theorem 3): `egzProp_one`,
  `egzProp_of_pos`.

## Formalization notes

In Lemma 2 (`egz.tex`, line 129, `arXiv:2208.07728v1`), the
displayed statement omits the proper-subset hypothesis $S \neq \{0, 1, \dots, p - 1\}$ ($|S| < p$),
writing only "For non-empty subset $S$ of $\{0, 1, \dots, p - 1\}$", whereas the proof on line 136
explicitly uses that $S$ is a nontrivial subset having $y \notin S$ and the application in Lemma 3
on lines 153–155 case-splits on $|S_{i-1}| = p$ versus $|S_{i-1}| \neq p$. When
$S = \{0, 1, \dots, p - 1\}$, $S \oplus_p \{0, a\} = S$ (`not_ssubset_modSumset_univ`). See
`Papers/arxiv-2208.07728/README.md` (Formalization Notes).
-/

@[expose] public section

namespace Papers.arxiv_2208_07728

open Finset
open PaperLib
open scoped BigOperators Pointwise

/-! ### 1. Solutions of the Erdős–Ginzburg–Ziv Theorem and Canonical Carrier Bridges -/

/-- An index subset $I \subseteq \mathrm{Fin}(2n - 1)$ is a solution of the Erdős–Ginzburg–Ziv
theorem for a sequence $a : \mathrm{Fin}(2n - 1) \to \mathbb{Z}$ if $|I| = n$ and $n$ divides
$\sum_{i \in I} a_i$. -/
def IsEgzSolution (n : ℕ) (a : Fin (2 * n - 1) → ℤ) (I : Finset (Fin (2 * n - 1))) : Prop :=
  #I = n ∧ (n : ℤ) ∣ ∑ i ∈ I, a i

theorem isEgzSolution_def (n : ℕ) (a : Fin (2 * n - 1) → ℤ) (I : Finset (Fin (2 * n - 1))) :
    IsEgzSolution n a I ↔ #I = n ∧ (n : ℤ) ∣ ∑ i ∈ I, a i :=
  Iff.rfl

/-- `IsEgzSolution n a I` holds if and only if $I$ belongs to the canonical zero-sum subsequence
family `AddCommMonoid.zeroSumSubseqs` of the reduced sequence $i \mapsto (a_i : \mathrm{ZMod}\ n)$
at length $n$. -/
@[simp]
theorem isEgzSolution_iff_mem_zeroSumSubseqs (n : ℕ) (a : Fin (2 * n - 1) → ℤ)
    (I : Finset (Fin (2 * n - 1))) :
    IsEgzSolution n a I ↔ I ∈ AddCommMonoid.zeroSumSubseqs (fun i ↦ (a i : ZMod n)) n := by
  rw [IsEgzSolution, PaperLib.Int.mem_zeroSumSubseqs_zmod_iff]

/-- A $0$–$1$ array $L : \mathrm{Fin}(2n - 1) \to \mathbb{N}$ is an indicator solution of the
Erdős–Ginzburg–Ziv theorem for $a : \mathrm{Fin}(2n - 1) \to \mathbb{Z}$ if $L_i \in \{0, 1\}$ for
all $i$, $\sum_i L_i = n$, and $n \mid \sum_i a_i L_i$ (matching the output specification of
Procedures 2, 3, and 4). -/
def IsEgzIndicator (n : ℕ) (a : Fin (2 * n - 1) → ℤ) (L : Fin (2 * n - 1) → ℕ) : Prop :=
  (∀ i, L i = 0 ∨ L i = 1) ∧ ∑ i, L i = n ∧ (n : ℤ) ∣ ∑ i, a i * (L i : ℤ)

theorem isEgzIndicator_def (n : ℕ) (a : Fin (2 * n - 1) → ℤ) (L : Fin (2 * n - 1) → ℕ) :
    IsEgzIndicator n a L ↔
      (∀ i, L i = 0 ∨ L i = 1) ∧ ∑ i, L i = n ∧ (n : ℤ) ∣ ∑ i, a i * (L i : ℤ) :=
  Iff.rfl

/-- The $0$–$1$ indicator function of an index subset $I \subseteq \mathrm{Fin}\ m$. -/
def finsetIndicator {m : ℕ} (I : Finset (Fin m)) (i : Fin m) : ℕ :=
  if i ∈ I then 1 else 0

@[simp]
theorem finsetIndicator_apply {m : ℕ} (I : Finset (Fin m)) (i : Fin m) :
    finsetIndicator I i = if i ∈ I then 1 else 0 :=
  rfl

/-- The support index subset $\{i \mid L_i = 1\}$ of an indicator array $L : \mathrm{Fin}\ m \to
\mathbb{N}$. -/
def indicatorFinset {m : ℕ} (L : Fin m → ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun i ↦ L i = 1)

@[simp]
theorem mem_indicatorFinset {m : ℕ} (L : Fin m → ℕ) (i : Fin m) :
    i ∈ indicatorFinset L ↔ L i = 1 := by
  simp [indicatorFinset]

@[simp]
theorem indicatorFinset_finsetIndicator {m : ℕ} (I : Finset (Fin m)) :
    indicatorFinset (finsetIndicator I) = I := by
  ext i
  simp [finsetIndicator]

theorem finsetIndicator_indicatorFinset {m : ℕ} {L : Fin m → ℕ}
    (h01 : ∀ i, L i = 0 ∨ L i = 1) :
    finsetIndicator (indicatorFinset L) = L := by
  funext i
  rcases h01 i with h0 | h1
  · simp [finsetIndicator, h0]
  · simp [finsetIndicator, h1]

theorem sum_finsetIndicator {m : ℕ} (I : Finset (Fin m)) :
    ∑ i : Fin m, finsetIndicator I i = #I := by
  simp [finsetIndicator]

theorem weighted_sum_finsetIndicator {m : ℕ} (a : Fin m → ℤ) (I : Finset (Fin m)) :
    ∑ i : Fin m, a i * (finsetIndicator I i : ℤ) = ∑ i ∈ I, a i := by
  simp [finsetIndicator]

@[simp]
theorem isEgzIndicator_finsetIndicator_iff (n : ℕ) (a : Fin (2 * n - 1) → ℤ)
    (I : Finset (Fin (2 * n - 1))) :
    IsEgzIndicator n a (finsetIndicator I) ↔ IsEgzSolution n a I := by
  refine ⟨fun ⟨_, hcard, hdvd⟩ ↦ ⟨?_, ?_⟩, fun ⟨hcard, hdvd⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · simpa [sum_finsetIndicator] using hcard
  · simpa [weighted_sum_finsetIndicator] using hdvd
  · intro i
    by_cases hi : i ∈ I <;> simp [finsetIndicator, hi]
  · simpa [sum_finsetIndicator] using hcard
  · simpa [weighted_sum_finsetIndicator] using hdvd

theorem isEgzSolution_indicatorFinset {n : ℕ} {a : Fin (2 * n - 1) → ℤ}
    {L : Fin (2 * n - 1) → ℕ} (hL : IsEgzIndicator n a L) :
    IsEgzSolution n a (indicatorFinset L) := by
  rw [← isEgzIndicator_finsetIndicator_iff, finsetIndicator_indicatorFinset hL.1]
  exact hL

/-- The proposition $\mathrm{EGZ}(n)$: every sequence of $2n - 1$ integers contains an $n$-element
subsequence whose sum is divisible by $n$. -/
def EgzProp (n : ℕ) : Prop :=
  ∀ a : Fin (2 * n - 1) → ℤ, ∃ I : Finset (Fin (2 * n - 1)), IsEgzSolution n a I

theorem egzProp_def (n : ℕ) :
    EgzProp n ↔ ∀ a : Fin (2 * n - 1) → ℤ, ∃ I : Finset (Fin (2 * n - 1)), IsEgzSolution n a I :=
  Iff.rfl

theorem egzProp_iff_exists_indicator (n : ℕ) :
    EgzProp n ↔ ∀ a : Fin (2 * n - 1) → ℤ, ∃ L : Fin (2 * n - 1) → ℕ, IsEgzIndicator n a L := by
  refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · rcases h a with ⟨I, hI⟩
    exact ⟨finsetIndicator I, (isEgzIndicator_finsetIndicator_iff n a I).mpr hI⟩
  · rcases h a with ⟨L, hL⟩
    exact ⟨indicatorFinset L, isEgzSolution_indicatorFinset hL⟩

theorem egzProp_iff_zeroSumSubseqs_nonempty (n : ℕ) :
    EgzProp n ↔
      ∀ a : Fin (2 * n - 1) → ℤ,
        (AddCommMonoid.zeroSumSubseqs (fun i ↦ (a i : ZMod n)) n).Nonempty := by
  simp [EgzProp, Finset.Nonempty]

theorem isEgzSolution_map_perm {n : ℕ} {a : Fin (2 * n - 1) → ℤ}
    (π : Equiv.Perm (Fin (2 * n - 1))) {I : Finset (Fin (2 * n - 1))}
    (hI : IsEgzSolution n (a ∘ π) I) :
    IsEgzSolution n a (I.map π.toEmbedding) := by
  rcases hI with ⟨hcard, hdvd⟩
  refine ⟨by rw [card_map, hcard], ?_⟩
  simpa [sum_map] using hdvd

/-! ### 2. Sorting by Remainder Modulo `p` and the Equal-Remainder Window Case -/

/-- The canonical nonnegative remainder $x \bmod p \in \{0, \dots, p - 1\}$ of an integer $x$
modulo $p$. -/
def modRem (p : ℕ) (x : ℤ) : ℤ :=
  x % (p : ℤ)

theorem modRem_def (p : ℕ) (x : ℤ) : modRem p x = x % (p : ℤ) :=
  rfl

theorem modRem_nonneg {p : ℕ} (hp : 0 < p) (x : ℤ) : 0 ≤ modRem p x :=
  Int.emod_nonneg x (by positivity)

theorem modRem_lt {p : ℕ} (hp : 0 < p) (x : ℤ) : modRem p x < p :=
  Int.emod_lt_of_pos x (by positivity)

@[simp]
theorem intCast_modRem (p : ℕ) (x : ℤ) : ((modRem p x : ℤ) : ZMod p) = (x : ZMod p) := by
  rw [modRem, ZMod.intCast_mod]

theorem modRem_eq_iff_zmod_eq {p : ℕ} (x y : ℤ) :
    modRem p x = modRem p y ↔ (x : ZMod p) = (y : ZMod p) := by
  rw [← intCast_modRem p x, ← intCast_modRem p y]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  rcases eq_or_ne p 0 with rfl | hp0
  · simpa [modRem] using h
  · have hp : 0 < p := Nat.pos_of_ne_zero hp0
    have hdvd : (p : ℤ) ∣ (modRem p x - modRem p y) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h, sub_self]
    have hlt1 : modRem p x - modRem p y < p := by
      have := modRem_lt hp x
      have := modRem_nonneg hp y
      linarith
    have hlt2 : -(p : ℤ) < modRem p x - modRem p y := by
      have := modRem_nonneg hp x
      have := modRem_lt hp y
      linarith
    rcases hdvd with ⟨k, hk⟩
    have hk0 : k = 0 := by
      nlinarith
    rw [hk0, mul_zero, sub_eq_zero] at hk
    exact hk

/-- A sequence $b : \mathrm{Fin}\ m \to \mathbb{Z}$ is sorted by remainder modulo $p$ if
$i \le j \implies (b_i \bmod p) \le (b_j \bmod p)$. -/
def IsModSorted (p : ℕ) {m : ℕ} (b : Fin m → ℤ) : Prop :=
  Monotone (fun i : Fin m ↦ modRem p (b i))

/-- The canonical permutation sorting a sequence $a : \mathrm{Fin}\ m \to \mathbb{Z}$ by its
remainder modulo $p$. -/
def sortModPerm (p : ℕ) {m : ℕ} (a : Fin m → ℤ) : Equiv.Perm (Fin m) :=
  Tuple.sort (fun i : Fin m ↦ modRem p (a i))

theorem isModSorted_comp_sortModPerm (p : ℕ) {m : ℕ} (a : Fin m → ℤ) :
    IsModSorted p (a ∘ sortModPerm p a) :=
  Tuple.monotone_sort (fun i : Fin m ↦ modRem p (a i))

/-- Every sequence $a : \mathrm{Fin}\ m \to \mathbb{Z}$ admits a permutation $\pi$ sorting it in
nondecreasing order of remainders modulo $p$. -/
theorem exists_perm_isModSorted (p : ℕ) {m : ℕ} (a : Fin m → ℤ) :
    ∃ π : Equiv.Perm (Fin m), IsModSorted p (a ∘ π) :=
  ⟨sortModPerm p a, isModSorted_comp_sortModPerm p a⟩

/-- Embedding of `Fin p` into `Fin (2 * p - 1)` sending `r` to `k + r` for `k < p`. -/
def windowEmb (p k : ℕ) (hk : k < p) : Fin p ↪ Fin (2 * p - 1) :=
  ⟨fun r ↦ ⟨k + r.1, by omega⟩,
   fun r₁ r₂ h ↦ by
    have h' : k + r₁.1 = k + r₂.1 := congrArg (Fin.val : Fin (2 * p - 1) → ℕ) h
    exact Fin.ext (by omega)⟩

@[simp]
theorem windowEmb_apply (p k : ℕ) (hk : k < p) (r : Fin p) :
    windowEmb p k hk r = ⟨k + r.1, by omega⟩ :=
  rfl

/-- The contiguous window $\{k, k + 1, \dots, k + p - 1\}$ of $p$ indices inside
$\mathrm{Fin}(2p - 1)$ for $k < p$. -/
def windowFinset (p k : ℕ) (hk : k < p) : Finset (Fin (2 * p - 1)) :=
  Finset.univ.map (windowEmb p k hk)

@[simp]
theorem card_windowFinset {p k : ℕ} (hk : k < p) : #(windowFinset p k hk) = p := by
  simp [windowFinset]

/-- If $b$ is sorted modulo $p$ and $b_k \equiv b_{k+p-1} \pmod{p}$ for some $k < p$, then the
contiguous window `windowFinset p k hk` of length $p$ is an Erdős–Ginzburg–Ziv solution for $b$. -/
theorem isEgzSolution_windowFinset_of_isModSorted {p k : ℕ} (hp : 0 < p) (hk : k < p)
    {b : Fin (2 * p - 1) → ℤ} (hsort : IsModSorted p b)
    (heq : modRem p (b ⟨k, by omega⟩) = modRem p (b ⟨k + p - 1, by omega⟩)) :
    IsEgzSolution p b (windowFinset p k hk) := by
  refine ⟨card_windowFinset hk, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum, windowFinset, sum_map]
  have hconst : ∀ r ∈ (Finset.univ : Finset (Fin p)),
      (b (windowEmb p k hk r) : ZMod p) = (b ⟨k, by omega⟩ : ZMod p) := by
    intro r _
    rw [← modRem_eq_iff_zmod_eq, windowEmb_apply]
    have h1 : modRem p (b ⟨k, by omega⟩) ≤ modRem p (b ⟨k + r.1, by omega⟩) :=
      hsort (Fin.mk_le_mk.mpr (by omega))
    have h2 : modRem p (b ⟨k + r.1, by omega⟩) ≤ modRem p (b ⟨k + p - 1, by omega⟩) :=
      hsort (Fin.mk_le_mk.mpr (by omega))
    linarith
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

/-- In particular, if $b$ is sorted modulo $p$ and $b_k \equiv b_{k+p} \pmod{p}$ for some
$k < p - 1$ (as in `egz.tex`, line 77), then $b_k \equiv b_{k+p-1} \pmod{p}$ and the window
`windowFinset p k` of length $p$ is an Erdős–Ginzburg–Ziv solution for $b$. -/
theorem isEgzSolution_windowFinset_of_eq_add_p {p k : ℕ} (hp : 0 < p) (hk : k < p - 1)
    {b : Fin (2 * p - 1) → ℤ} (hsort : IsModSorted p b)
    (heq : (b ⟨k, by omega⟩ : ZMod p) = (b ⟨k + p, by omega⟩ : ZMod p)) :
    IsEgzSolution p b (windowFinset p k (by omega)) := by
  apply isEgzSolution_windowFinset_of_isModSorted hp (by omega) hsort
  have heq' : modRem p (b ⟨k, by omega⟩) = modRem p (b ⟨k + p, by omega⟩) :=
    (modRem_eq_iff_zmod_eq _ _).mpr heq
  have h1 : modRem p (b ⟨k, by omega⟩) ≤ modRem p (b ⟨k + p - 1, by omega⟩) :=
    hsort (Fin.mk_le_mk.mpr (by omega))
  have h2 : modRem p (b ⟨k + p - 1, by omega⟩) ≤ modRem p (b ⟨k + p, by omega⟩) :=
    hsort (Fin.mk_le_mk.mpr (by omega))
  linarith

/-! ### 3. Paired Differences `d_i`, Prefix Remainder Sets `S_i`, and Lemma 1 -/

/-- The paired difference $d_j = b_{j+p} - b_j$ for $0 \le j < p - 1$ (corresponding to
$d_i = b_{i+p} - b_i$ for $1 \le i \le p - 1$ in 1-based indexing). -/
def pairDiff (p : ℕ) (b : Fin (2 * p - 1) → ℤ) (j : ℕ) : ℤ :=
  if hj : j < p - 1 then b ⟨j + p, by omega⟩ - b ⟨j, by omega⟩ else 0

@[simp]
theorem pairDiff_of_lt {p : ℕ} (b : Fin (2 * p - 1) → ℤ) {j : ℕ} (hj : j < p - 1) :
    pairDiff p b j = b ⟨j + p, by omega⟩ - b ⟨j, by omega⟩ := by
  simp [pairDiff, hj]

/-- Embedding of `Fin p` into `Fin (2 * p - 1)` selecting `j + p` when `j ∈ J` and `j < p - 1`,
and `j` otherwise. -/
def choiceEmb (p : ℕ) (J : Finset ℕ) : Fin p ↪ Fin (2 * p - 1) :=
  ⟨fun j ↦ if hmem : j.1 ∈ J ∧ j.1 < p - 1 then ⟨j.1 + p, by omega⟩ else ⟨j.1, by omega⟩,
   fun j₁ j₂ h ↦ by
    dsimp at h
    split_ifs at h with h1 h2 h2
    · have h' : j₁.1 + p = j₂.1 + p := congrArg (Fin.val : Fin (2 * p - 1) → ℕ) h
      exact Fin.ext (by omega)
    · have h' : j₁.1 + p = j₂.1 := congrArg (Fin.val : Fin (2 * p - 1) → ℕ) h
      have := h1.2
      omega
    · have h' : j₁.1 = j₂.1 + p := congrArg (Fin.val : Fin (2 * p - 1) → ℕ) h
      have := h2.2
      omega
    · exact Fin.ext (congrArg (Fin.val : Fin (2 * p - 1) → ℕ) h)⟩

@[simp]
theorem choiceEmb_apply (p : ℕ) (J : Finset ℕ) (j : Fin p) :
    choiceEmb p J j =
      if hmem : j.1 ∈ J ∧ j.1 < p - 1 then ⟨j.1 + p, by omega⟩ else ⟨j.1, by omega⟩ :=
  rfl

/-- Given a subset $J \subseteq \{0, \dots, p - 2\}$ of swapped positions, `choiceFinset p J` is
the $p$-element index subset of $\mathrm{Fin}(2p - 1)$ picking index $j + p$ for $j \in J$ and
index $j$ for $j \in \{0, \dots, p - 1\} \setminus J$. -/
def choiceFinset (p : ℕ) (J : Finset ℕ) : Finset (Fin (2 * p - 1)) :=
  Finset.univ.map (choiceEmb p J)

theorem choiceFinset_def (p : ℕ) (J : Finset ℕ) :
    choiceFinset p J = Finset.univ.map (choiceEmb p J) :=
  rfl

@[simp]
theorem card_choiceFinset (p : ℕ) (J : Finset ℕ) : #(choiceFinset p J) = p := by
  simp [choiceFinset]

theorem sum_choiceFinset {p : ℕ} (b : Fin (2 * p - 1) → ℤ) {J : Finset ℕ}
    (hJ : J ⊆ Finset.range (p - 1)) :
    ∑ x ∈ choiceFinset p J, b x =
      (∑ j : Fin p, b ⟨j.1, by omega⟩) + ∑ j ∈ J, pairDiff p b j := by
  rw [choiceFinset, sum_map]
  have hsplit : ∀ j : Fin p,
      b (choiceEmb p J j) =
        b ⟨j.1, by omega⟩ + if j.1 ∈ J then pairDiff p b j.1 else 0 := by
    intro j
    rw [choiceEmb_apply]
    by_cases hjJ : j.1 ∈ J
    · have hjp1 : j.1 < p - 1 := mem_range.mp (hJ hjJ)
      simp only [hjJ, hjp1, and_self, ↓reduceDIte, ↓reduceIte, pairDiff_of_lt b hjp1]
      ring
    · simp [hjJ]
  simp only [hsplit, sum_add_distrib]
  congr 1
  have hbij : ∑ j : Fin p, (if j.1 ∈ J then pairDiff p b j.1 else 0) =
      ∑ j ∈ Finset.range p, (if j ∈ J then pairDiff p b j else 0) :=
    Fin.sum_univ_eq_sum_range (fun j ↦ if j ∈ J then pairDiff p b j else 0) p
  rw [hbij, ← sum_filter]
  have hfilter : (Finset.range p).filter (fun j ↦ j ∈ J) = J := by
    ext j
    simp only [mem_filter, mem_range, and_iff_right_iff_imp]
    intro hjJ
    have := mem_range.mp (hJ hjJ)
    omega
  rw [hfilter]

/-- The modular sumset $X \oplus_p Y = \{(x + y) \bmod p \mid x \in X, y \in Y\}$ of two subsets
$X, Y \subseteq \mathbb{Z}/p\mathbb{Z}$. -/
def modSumset (p : ℕ) (X Y : Finset (ZMod p)) : Finset (ZMod p) :=
  X + Y

theorem modSumset_def (p : ℕ) (X Y : Finset (ZMod p)) : modSumset p X Y = X + Y :=
  rfl

theorem mem_modSumset {p : ℕ} {X Y : Finset (ZMod p)} {z : ZMod p} :
    z ∈ modSumset p X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, x + y = z :=
  mem_add

/-- The sequence of remainder sets $S_i \subseteq \mathbb{Z}/p\mathbb{Z}$ ($1 \le i \le p$) from
`egz.tex`, lines 81–87, consisting of all remainders modulo $p$ of $\sum_{j=1}^p c_j$ with
$c_j \in \{b_j, b_{j+p}\}$ for $1 \le j < i$ and $c_j = b_j$ for $i \le j \le p$. -/
def prefixRemainderSet (p : ℕ) (b : Fin (2 * p - 1) → ℤ) (i : ℕ) : Finset (ZMod p) :=
  (Finset.range (i - 1)).powerset.image
    (fun J ↦ ((∑ x ∈ choiceFinset p J, b x : ℤ) : ZMod p))

theorem mem_prefixRemainderSet {p : ℕ} {b : Fin (2 * p - 1) → ℤ} {i : ℕ} {r : ZMod p} :
    r ∈ prefixRemainderSet p b i ↔
      ∃ J ⊆ Finset.range (i - 1), ((∑ x ∈ choiceFinset p J, b x : ℤ) : ZMod p) = r := by
  simp [prefixRemainderSet]

/-- For $i = 1$, $S_1 = \left\{\left(\sum_{j=1}^p b_j\right) \bmod p\right\}$ is a singleton. -/
theorem prefixRemainderSet_one (p : ℕ) (b : Fin (2 * p - 1) → ℤ) :
    prefixRemainderSet p b 1 = {((∑ x ∈ choiceFinset p ∅, b x : ℤ) : ZMod p)} := by
  simp [prefixRemainderSet]

@[simp]
theorem card_prefixRemainderSet_one (p : ℕ) (b : Fin (2 * p - 1) → ℤ) :
    #(prefixRemainderSet p b 1) = 1 := by
  rw [prefixRemainderSet_one, card_singleton]

theorem prefixRemainderSet_nonempty (p : ℕ) (b : Fin (2 * p - 1) → ℤ) (i : ℕ) :
    (prefixRemainderSet p b i).Nonempty := by
  refine ⟨((∑ x ∈ choiceFinset p ∅, b x : ℤ) : ZMod p), ?_⟩
  rw [mem_prefixRemainderSet]
  exact ⟨∅, empty_subset _, rfl⟩

/-- **Lemma 1** (`egz.tex`, lines 91–122): For $2 \le i \le p$,
$S_i = S_{i-1} \oplus_p \{0, d_{i-1}\}$ (where $d_{i-1}$ in 1-based indexing is
`pairDiff p b (i - 2)` in 0-based indexing). -/
theorem prefixRemainderSet_succ {p : ℕ} (b : Fin (2 * p - 1) → ℤ)
    {i : ℕ} (hi2 : 2 ≤ i) (hip : i ≤ p) :
    prefixRemainderSet p b i =
      modSumset p (prefixRemainderSet p b (i - 1)) {0, (pairDiff p b (i - 2) : ZMod p)} := by
  classical
  ext r
  rw [mem_prefixRemainderSet, mem_modSumset]
  have hrange : Finset.range (i - 1) = insert (i - 2) (Finset.range (i - 2)) := by
    have : i - 1 = (i - 2) + 1 := by omega
    rw [this, Finset.range_add_one]
  constructor
  · rintro ⟨J, hJ, rfl⟩
    have hJp : J ⊆ Finset.range (p - 1) :=
      hJ.trans (Finset.range_mono (by omega))
    by_cases hmem : i - 2 ∈ J
    · let J' := J.erase (i - 2)
      have hJ' : J' ⊆ Finset.range (i - 2) := by
        intro x hx
        have hxJ := mem_of_mem_erase hx
        have hxne := ne_of_mem_erase hx
        have hx' := hJ hxJ
        rw [hrange, mem_insert] at hx'
        exact hx'.resolve_left hxne
      have hJ'p : J' ⊆ Finset.range (p - 1) :=
        hJ'.trans (Finset.range_mono (by omega))
      have hJeq : J = insert (i - 2) J' := (insert_erase hmem).symm
      have hnotmem : i - 2 ∉ J' := notMem_erase (i - 2) J
      refine ⟨((∑ x ∈ choiceFinset p J', b x : ℤ) : ZMod p),
        mem_prefixRemainderSet.mpr ⟨J', hJ', rfl⟩,
        (pairDiff p b (i - 2) : ZMod p), by simp, ?_⟩
      rw [sum_choiceFinset b hJp, sum_choiceFinset b hJ'p, hJeq,
        sum_insert hnotmem]
      push_cast
      ring
    · have hJ' : J ⊆ Finset.range (i - 2) := by
        intro x hx
        have hx' := hJ hx
        rw [hrange, mem_insert] at hx'
        rcases hx' with rfl | hx''
        · exact (hmem hx).elim
        · exact hx''
      refine ⟨((∑ x ∈ choiceFinset p J, b x : ℤ) : ZMod p),
        mem_prefixRemainderSet.mpr ⟨J, hJ', rfl⟩, 0, by simp, by simp⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    rcases mem_prefixRemainderSet.mp hx with ⟨J', hJ', rfl⟩
    have hJ'p : J' ⊆ Finset.range (p - 1) :=
      hJ'.trans (Finset.range_mono (by omega))
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · refine ⟨J', hJ'.trans (Finset.range_mono (by omega)), by simp⟩
    · let J := insert (i - 2) J'
      have hnotmem : i - 2 ∉ J' := fun h ↦ by
        have := mem_range.mp (hJ' h)
        omega
      have hJ : J ⊆ Finset.range (i - 1) := by
        rw [hrange]
        exact insert_subset_insert (i - 2) hJ'
      have hJp : J ⊆ Finset.range (p - 1) :=
        hJ.trans (Finset.range_mono (by omega))
      refine ⟨J, hJ, ?_⟩
      rw [sum_choiceFinset b hJp, sum_choiceFinset b hJ'p, sum_insert hnotmem]
      push_cast
      ring

/-! ### 4. Lemma 2 (Strict Subset Growth under `⊕_p {0, a}`) and Lemma 3 -/

/-- Counterexample to the literal display of Lemma 2 when $S = \mathbb{Z}/p\mathbb{Z}$ (`egz.tex`,
line 129, see `README.md` Formalization Notes): the full residue set $S = \mathrm{Finset.univ}$
is nonempty, yet $S \oplus_p \{0, a\} = S$, so $S \subsetneq S \oplus_p \{0, a\}$ fails when
$|S| = p$. -/
theorem not_ssubset_modSumset_univ {p : ℕ} [Fact p.Prime] (a : ℤ) :
    (Finset.univ : Finset (ZMod p)).Nonempty ∧
      ¬((Finset.univ : Finset (ZMod p)) ⊂
        modSumset p (Finset.univ : Finset (ZMod p)) {0, (a : ZMod p)}) := by
  refine ⟨Finset.univ_nonempty, fun h ↦ ?_⟩
  exact h.ne (eq_univ_of_forall fun x ↦ h.subset (mem_univ x)).symm

/-- Concrete counterexample to the literal display of Lemma 2 (`egz.tex`, line 129) satisfying
all stated hypotheses (prime $p = 2$, nonempty $S = \mathbb{Z}/2\mathbb{Z}$, and $2 \nmid 1$)
while $S \subsetneq S \oplus_2 \{0, 1\}$ fails. -/
theorem lemma2_literal_counterexample :
    ∃ (p : ℕ) (_ : p.Prime) (S : Finset (ZMod p)) (a : ℤ),
      S.Nonempty ∧ ¬((p : ℤ) ∣ a) ∧ ¬(S ⊂ modSumset p S {0, (a : ZMod p)}) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨2, Nat.prime_two, Finset.univ, 1, (not_ssubset_modSumset_univ (p := 2) 1).1, ?_,
    (not_ssubset_modSumset_univ (p := 2) 1).2⟩
  decide

theorem subset_modSumset_pair {p : ℕ} (S : Finset (ZMod p)) (a : ZMod p) :
    S ⊆ modSumset p S {0, a} := by
  intro s hs
  rw [mem_modSumset]
  exact ⟨s, hs, 0, by simp, add_zero s⟩

private lemma add_nsmul_mem_of_modSumset_eq {p : ℕ} {S : Finset (ZMod p)} {a : ZMod p}
    (heq : modSumset p S {0, a} = S) {x : ZMod p} (hx : x ∈ S) (k : ℕ) :
    x + k • a ∈ S := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [succ_nsmul, ← add_assoc, ← heq, mem_modSumset]
    exact ⟨x + k • a, ih, a, by simp, rfl⟩

/-- **Lemma 2** (`egz.tex`, lines 128–137): For a nonempty proper subset
$S \subsetneq \mathbb{Z}/p\mathbb{Z}$ and an integer $a$ not divisible by prime $p$,
$S \subsetneq S \oplus_p \{0, a\}$. -/
theorem ssubset_modSumset_pair {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : S.Nonempty) (hproper : S ≠ Finset.univ) {a : ℤ} (ha : ¬((p : ℤ) ∣ a)) :
    S ⊂ modSumset p S {0, (a : ZMod p)} := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_modSumset_pair S (a : ZMod p), fun heq ↦ ?_⟩
  rcases hS with ⟨x, hx⟩
  have hnotall : ¬∀ y : ZMod p, y ∈ S := fun hall ↦ hproper (eq_univ_of_forall hall)
  push Not at hnotall
  rcases hnotall with ⟨y, hy⟩
  have ha0 : (a : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  let k : ℕ := ((y - x) * (a : ZMod p)⁻¹).val
  have hmem : x + k • (a : ZMod p) ∈ S := add_nsmul_mem_of_modSumset_eq heq.symm hx k
  have hk : x + k • (a : ZMod p) = y := by
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ ha0, mul_one,
      add_sub_cancel]
  exact hy (hk ▸ hmem)

/-- **Lemma 3** (`egz.tex`, lines 143–156): For prime $p$ and $1 \le i \le p$, if
$p \nmid d_j$ for all $0 \le j < i - 1$, then $|S_i| \ge i$. -/
theorem le_card_prefixRemainderSet {p : ℕ} [Fact p.Prime] (b : Fin (2 * p - 1) → ℤ)
    {i : ℕ} (hi1 : 1 ≤ i) (hip : i ≤ p)
    (hd : ∀ j < i - 1, ¬((p : ℤ) ∣ pairDiff p b j)) :
    i ≤ #(prefixRemainderSet p b i) := by
  induction i with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hi1 with h1 | hm1
    · have hm0 : m = 0 := by omega
      subst hm0
      simp
    · have hm_ge : 1 ≤ m := by omega
      have hm_le : m ≤ p := by omega
      have hih : m ≤ #(prefixRemainderSet p b m) :=
        ih hm_ge hm_le (fun j hj ↦ hd j (by omega))
      have hstep : prefixRemainderSet p b (m + 1) =
          modSumset p (prefixRemainderSet p b m) {0, (pairDiff p b (m - 1) : ZMod p)} := by
        simpa using prefixRemainderSet_succ b (i := m + 1) (by omega) hip
      by_cases hfull : prefixRemainderSet p b m = Finset.univ
      · have hfull' : prefixRemainderSet p b (m + 1) = Finset.univ := by
          rw [hstep, hfull]
          exact eq_univ_of_forall fun x ↦ subset_modSumset_pair _ _ (mem_univ x)
        rw [hfull', card_univ, ZMod.card]
        exact hip
      · have hss : prefixRemainderSet p b m ⊂ prefixRemainderSet p b (m + 1) := by
          rw [hstep]
          exact ssubset_modSumset_pair (prefixRemainderSet_nonempty p b m) hfull
            (hd (m - 1) (by omega))
        have hlt : #(prefixRemainderSet p b m) < #(prefixRemainderSet p b (m + 1)) :=
          card_lt_card hss
        omega

/-- At $i = p$, when $p \nmid d_j$ for all $0 \le j < p - 1$, $S_p = \mathbb{Z}/p\mathbb{Z}$ and
$|S_p| = p$ (`egz.tex`, line 159). -/
theorem prefixRemainderSet_self_eq_univ {p : ℕ} [Fact p.Prime] (b : Fin (2 * p - 1) → ℤ)
    (hd : ∀ j < p - 1, ¬((p : ℤ) ∣ pairDiff p b j)) :
    prefixRemainderSet p b p = Finset.univ := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hle : p ≤ #(prefixRemainderSet p b p) := le_card_prefixRemainderSet b hp1 le_rfl hd
  exact eq_univ_of_card (prefixRemainderSet p b p)
    (le_antisymm (card_le_univ _) (by simpa [ZMod.card] using hle))

/-- Consequently, $0 \in S_p$ whenever $p \nmid d_j$ for all $0 \le j < p - 1$ (`egz.tex`,
line 159). -/
theorem zero_mem_prefixRemainderSet {p : ℕ} [Fact p.Prime] (b : Fin (2 * p - 1) → ℤ)
    (hd : ∀ j < p - 1, ¬((p : ℤ) ∣ pairDiff p b j)) :
    (0 : ZMod p) ∈ prefixRemainderSet p b p := by
  rw [prefixRemainderSet_self_eq_univ b hd]
  exact mem_univ 0

/-- **Theorem 1** (`egz.tex`, lines 71–73 and 159): $\mathrm{EGZ}(p)$ holds for every prime $p$. -/
theorem egzProp_prime {p : ℕ} (hp : p.Prime) : EgzProp p := by
  have : Fact p.Prime := ⟨hp⟩
  intro a
  let π := sortModPerm p a
  let b := a ∘ π
  have hsort : IsModSorted p b := isModSorted_comp_sortModPerm p a
  by_cases hwin : ∃ j, ∃ hj : j < p - 1,
      (b ⟨j, by omega⟩ : ZMod p) = (b ⟨j + p, by omega⟩ : ZMod p)
  · rcases hwin with ⟨j, hj, heq⟩
    exact ⟨(windowFinset p j (by omega)).map π.toEmbedding,
      isEgzSolution_map_perm π (isEgzSolution_windowFinset_of_eq_add_p hp.pos hj hsort heq)⟩
  · push Not at hwin
    have hd : ∀ j < p - 1, ¬((p : ℤ) ∣ pairDiff p b j) := by
      intro j hj hdvd
      apply hwin j hj
      rw [pairDiff_of_lt b hj, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
        at hdvd
      exact hdvd.symm
    have h0 : (0 : ZMod p) ∈ prefixRemainderSet p b p := zero_mem_prefixRemainderSet b hd
    rcases mem_prefixRemainderSet.mp h0 with ⟨J, _, hJ0⟩
    have hsol_b : IsEgzSolution p b (choiceFinset p J) := by
      refine ⟨card_choiceFinset p J, ?_⟩
      rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨(choiceFinset p J).map π.toEmbedding, isEgzSolution_map_perm π hsol_b⟩

/-! ### 5. Composite Reduction (Theorem 2) and General Induction Proof (Theorem 3) -/

/-- Iterative block extraction (`egz.tex`, line 170): assuming $\mathrm{EGZ}(q)$ for $p, q \ge 1$,
from any sequence $a : \mathrm{Fin}(2pq - 1) \to \mathbb{Z}$ and any $k \le 2p - 1$, one can extract
a family of $k$ pairwise disjoint $q$-element subsets $B_1, \dots, B_k \subseteq
\mathrm{Fin}(2pq - 1)$ each having sum divisible by $q$. -/
theorem exists_disjoint_egz_blocks {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hEGZq : EgzProp q)
    (a : Fin (2 * (p * q) - 1) → ℤ) {k : ℕ} (hk : k ≤ 2 * p - 1) :
    ∃ 𝒜 : Finset (Finset (Fin (2 * (p * q) - 1))),
      #𝒜 = k ∧
      (𝒜 : Set (Finset (Fin (2 * (p * q) - 1)))).Pairwise Disjoint ∧
      ∀ B ∈ 𝒜, #B = q ∧ (q : ℤ) ∣ ∑ x ∈ B, a x := by
  classical
  induction k with
  | zero => exact ⟨∅, by simp⟩
  | succ k ih =>
    rcases ih (Nat.le_of_succ_le hk) with ⟨𝒜, h𝒜card, h𝒜disj, h𝒜⟩
    let rem : Finset (Fin (2 * (p * q) - 1)) := Finset.univ \ 𝒜.biUnion (fun x ↦ x)
    have hbi : #(𝒜.biUnion (fun x ↦ x)) = k * q := by
      rw [card_biUnion h𝒜disj, sum_const_nat fun B hB ↦ (h𝒜 B hB).1, h𝒜card]
    have hrem_card : 2 * q - 1 ≤ #rem := by
      have h1 : #(Finset.univ : Finset (Fin (2 * (p * q) - 1))) - #(𝒜.biUnion (fun x ↦ x)) ≤
          #rem :=
        le_card_sdiff (𝒜.biUnion (fun x ↦ x)) Finset.univ
      rw [card_fin, hbi] at h1
      have h2 : 2 * q - 1 ≤ 2 * (p * q) - 1 - k * q := by
        have hmul : k * q + 2 * q ≤ 2 * (p * q) := by
          have hkp : k + 2 ≤ 2 * p := by omega
          calc
            k * q + 2 * q = (k + 2) * q := by ring
            _ ≤ (2 * p) * q := Nat.mul_le_mul_right q hkp
            _ = 2 * (p * q) := by ring
        omega
      exact h2.trans h1
    rcases exists_subset_card_eq hrem_card with ⟨U, hUrem, hUcard⟩
    let e : Fin (2 * q - 1) ≃ U := (Fintype.equivFinOfCardEq (by simp [hUcard])).symm
    rcases hEGZq (fun i ↦ a (e i).1) with ⟨I₀, hI₀card, hI₀dvd⟩
    let B₀ : Finset (Fin (2 * (p * q) - 1)) :=
      I₀.map (e.toEmbedding.trans (Function.Embedding.subtype _))
    have hB₀U : B₀ ⊆ U := by
      intro x hx
      rcases mem_map.mp hx with ⟨i, _, rfl⟩
      exact (e i).2
    have hB₀rem : B₀ ⊆ rem := hB₀U.trans hUrem
    have hB₀card : #B₀ = q := by
      rw [card_map, hI₀card]
    have hB₀dvd : (q : ℤ) ∣ ∑ x ∈ B₀, a x := by
      simpa [B₀, sum_map] using hI₀dvd
    have hB₀_notMem : B₀ ∉ 𝒜 := by
      intro hmem
      have hdisj : Disjoint B₀ (𝒜.biUnion (fun x ↦ x)) := sdiff_disjoint.mono_left hB₀rem
      have hsub : B₀ ⊆ 𝒜.biUnion (fun x ↦ x) := subset_biUnion_of_mem (fun x ↦ x) hmem
      have hemp : B₀ = ∅ := disjoint_self.mp (hdisj.mono_right hsub)
      have : q = 0 := by simpa [hemp] using hB₀card.symm
      omega
    refine ⟨insert B₀ 𝒜, by rw [card_insert_of_notMem hB₀_notMem, h𝒜card], ?_, ?_⟩
    · rw [coe_insert, Set.pairwise_insert_of_symm]
      refine ⟨h𝒜disj, fun B hB _ ↦ ?_⟩
      exact sdiff_disjoint.mono hB₀rem (subset_biUnion_of_mem (fun x ↦ x) hB)
    · intro B hB
      rcases mem_insert.mp hB with rfl | hB'
      · exact ⟨hB₀card, hB₀dvd⟩
      · exact h𝒜 B hB'

/-- **Theorem 2** (`egz.tex`, lines 166–173):
$\mathrm{EGZ}(p) \wedge \mathrm{EGZ}(q) \to \mathrm{EGZ}(p q)$. -/
theorem egzProp_mul {p q : ℕ} : EgzProp p ∧ EgzProp q → EgzProp (p * q) := by
  classical
  rintro ⟨hEGZp, hEGZq⟩ a
  rcases eq_or_ne p 0 with rfl | hp0
  · exact ⟨∅, by simp [IsEgzSolution]⟩
  rcases eq_or_ne q 0 with rfl | hq0
  · exact ⟨∅, by simp [IsEgzSolution]⟩
  have hp : 0 < p := Nat.pos_of_ne_zero hp0
  have hq : 0 < q := Nat.pos_of_ne_zero hq0
  rcases exists_disjoint_egz_blocks hp hq hEGZq a le_rfl with ⟨𝒜, h𝒜card, h𝒜disj, h𝒜⟩
  let e : Fin (2 * p - 1) ≃ 𝒜 := (Fintype.equivFinOfCardEq (by simp [h𝒜card])).symm
  let s : Fin (2 * p - 1) → ℤ := fun i ↦ (∑ x ∈ (e i).1, a x) / (q : ℤ)
  rcases hEGZp s with ⟨K, hKcard, hKdvd⟩
  let ℬ : Finset (Finset (Fin (2 * (p * q) - 1))) :=
    K.map (e.toEmbedding.trans (Function.Embedding.subtype _))
  have hℬsub : ℬ ⊆ 𝒜 := by
    intro B hB
    rcases mem_map.mp hB with ⟨i, _, rfl⟩
    exact (e i).2
  have hℬdisj : (ℬ : Set (Finset (Fin (2 * (p * q) - 1)))).Pairwise Disjoint :=
    h𝒜disj.mono hℬsub
  refine ⟨ℬ.biUnion (fun x ↦ x), ?_, ?_⟩
  · rw [card_biUnion hℬdisj, sum_const_nat fun B hB ↦ (h𝒜 B (hℬsub hB)).1,
      card_map, hKcard]
  · rw [sum_biUnion hℬdisj]
    have hsum_eq : ∑ B ∈ ℬ, ∑ x ∈ B, a x = (q : ℤ) * ∑ i ∈ K, s i := by
      rw [Finset.mul_sum, sum_map]
      refine sum_congr rfl fun i _ ↦ ?_
      dsimp [s]
      exact (Int.mul_ediv_cancel' (h𝒜 (e i).1 (e i).2).2).symm
    rw [hsum_eq, Nat.cast_mul, mul_comm (p : ℤ) (q : ℤ)]
    exact mul_dvd_mul_left (q : ℤ) hKdvd

/-- Base case $\mathrm{EGZ}(1)$ (`egz.tex`, line 182): the full sequence of length $2(1) - 1 = 1$
has size $1$ and sum divisible by $1$. -/
theorem egzProp_one : EgzProp 1 := by
  intro a
  exact ⟨Finset.univ, by simp [IsEgzSolution]⟩

/-- **Theorem 3** (`egz.tex`, lines 178–185): $\mathrm{EGZ}(n)$ holds for every positive integer
$n$. -/
theorem egzProp_of_pos {n : ℕ} (hn : 0 < n) : EgzProp n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn2
    · exact egzProp_one
    · by_cases hp : n.Prime
      · exact egzProp_prime hp
      · let a := n.minFac
        let b := n / a
        have ha_prime : a.Prime := Nat.minFac_prime (by omega)
        have ha_dvd : a ∣ n := Nat.minFac_dvd n
        have hab : a * b = n := Nat.mul_div_cancel' ha_dvd
        have ha_pos : 0 < a := ha_prime.pos
        have ha_lt : a < n := lt_of_le_of_ne (Nat.minFac_le hn) (fun h ↦ hp (h ▸ ha_prime))
        have hb_pos : 0 < b := Nat.div_pos (Nat.minFac_le hn) ha_pos
        have hb_lt : b < n := Nat.div_lt_self hn ha_prime.one_lt
        rw [← hab]
        exact egzProp_mul ⟨ih a ha_lt ha_pos, ih b hb_lt hb_pos⟩

/-- Non-vacuity witness on prime modulus $p = 5$: concrete sequence of $2(5) - 1 = 9$ integers from
Figure 1 (`egz.tex`, line 270) together with its explicit $5$-element zero-sum solution. -/
theorem exists_isEgzSolution_prime_five :
    ∃ (a : Fin 9 → ℤ) (I : Finset (Fin 9)), IsEgzSolution 5 a I := by
  refine ⟨fun i ↦ ([0, 1, 6, 2, 7, 3, 8, 4, 9] : List ℤ).getD i.1 0, {0, 2, 4, 6, 7}, ?_⟩
  rw [isEgzSolution_def]
  decide

/-- Equivalence between `EgzProp n` and the subset-of-`Finset.univ` formulation matching
`Int.erdos_ginzburg_ziv`. -/
theorem egzProp_iff_forall_subset_univ (n : ℕ) :
    EgzProp n ↔
      ∀ a : Fin (2 * n - 1) → ℤ,
        ∃ I ⊆ (Finset.univ : Finset (Fin (2 * n - 1))), #I = n ∧ (n : ℤ) ∣ ∑ i ∈ I, a i := by
  refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · rcases h a with ⟨I, hI⟩
    exact ⟨I, Finset.subset_univ I, (isEgzSolution_def _ _ _).mp hI⟩
  · rcases h a with ⟨I, _, hcard, hdvd⟩
    exact ⟨I, hcard, hdvd⟩

/-- Non-vacuity witness for strict modular sumset growth on a nonempty proper subset of
$\mathbb{Z}/5\mathbb{Z}$. -/
theorem ssubset_modSumset_pair_witness :
    ({1} : Finset (ZMod 5)).Nonempty ∧
      ({1} : Finset (ZMod 5)) ≠ Finset.univ ∧
      ¬((5 : ℤ) ∣ 3) ∧
      ({1} : Finset (ZMod 5)) ⊂ modSumset 5 {1} {0, (3 : ZMod 5)} := by
  have h1 : ({1} : Finset (ZMod 5)).Nonempty := Finset.singleton_nonempty 1
  have h2 : ({1} : Finset (ZMod 5)) ≠ Finset.univ := fun h ↦ by
    have h0 : (0 : ZMod 5) ∈ ({1} : Finset (ZMod 5)) := h ▸ Finset.mem_univ 0
    simp only [Finset.mem_singleton] at h0
    exact absurd h0 (by decide)
  have h3 : ¬((5 : ℤ) ∣ 3) := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨h1, h2, h3, by simpa using ssubset_modSumset_pair h1 h2 h3⟩

end Papers.arxiv_2208_07728
