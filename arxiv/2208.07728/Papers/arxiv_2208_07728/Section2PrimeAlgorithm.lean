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

public import Papers.arxiv_2208_07728.Section2FindT

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prime-Case $\mathcal{O}(p \log p)$ Algorithm: Tree Representation, Figure 1, and `EGZ_prime`

This module formalizes the tree representation of single-element swaps, Figure 1, and Procedure 2
(`EGZ_prime`) with parent-pointer backtracking and $\mathcal{O}(p \log p)$ time complexity from
Subsection 2.1 of Seokhwan Choi, Hanpil Kang, and Dongjae Lim, *"Simple deterministic
$\mathcal{O}(n \log n)$ algorithm finding a solution of Erdős-Ginzburg-Ziv theorem"*
(`arXiv:2208.07728v1`, `egz.tex`, lines 244–328).

## Main declarations

- `Papers.«arxiv-2208.07728».choiceFinset_insert_eq_swap`,
  `Papers.«arxiv-2208.07728».sum_choiceFinset_insert_mod`
- `Papers.«arxiv-2208.07728».figure1Seq`, `Papers.«arxiv-2208.07728».figure1_tree_verification`,
  `Papers.«arxiv-2208.07728».figure1_c5_erratum`
- `Papers.«arxiv-2208.07728».EgzPrimeLoopState`, `Papers.«arxiv-2208.07728».egzPrimeInitState`,
  `Papers.«arxiv-2208.07728».egzPrimeStep`, `Papers.«arxiv-2208.07728».egzPrimeRunSteps`
- `Papers.«arxiv-2208.07728».egzPrimeRunSteps_invariant`,
  `Papers.«arxiv-2208.07728».zero_mem_egzPrimeRunSteps`
- `Papers.«arxiv-2208.07728».egzPrimeBacktrack`,
  `Papers.«arxiv-2208.07728».egzPrimeBacktrack_spec`
- `Papers.«arxiv-2208.07728».HasEqualModWindow`,
  `Papers.«arxiv-2208.07728».instDecidableHasEqualModWindow`
- `Papers.«arxiv-2208.07728».egzPrime`, `Papers.«arxiv-2208.07728».egzPrimeFindTCalls`,
  `Papers.«arxiv-2208.07728».egzPrimeTimeCost`
- `Papers.«arxiv-2208.07728».egzPrime_calls_findT_le`,
  `Papers.«arxiv-2208.07728».egzPrime_isEgzIndicator`,
  `Papers.«arxiv-2208.07728».egzPrimeTimeCost_le`,
  `Papers.«arxiv-2208.07728».egzPrimeTimeCost_le_mul_log`,
  `Papers.«arxiv-2208.07728».figure1_egzPrimeRunSteps`,
  `Papers.«arxiv-2208.07728».figure1_egzPrime_eq`

## Source correspondence

- `egz.tex`, lines 244–272 (Tree structure and Figure 1):
  `choiceFinset_insert_eq_swap`, `sum_choiceFinset_insert_mod`, `figure1Seq`,
  `figure1_tree_verification`, `figure1_c5_erratum`.
- `egz.tex`, lines 277–327 (Procedure 2 `EGZ_prime`):
  `EgzPrimeLoopState`, `egzPrimeInitState`, `egzPrimeStep`, `egzPrimeRunSteps`,
  `egzPrimeRunSteps_invariant`, `zero_mem_egzPrimeRunSteps`, `egzPrimeBacktrack`,
  `egzPrimeBacktrack_spec`, `HasEqualModWindow`, `egzPrime`, `egzPrimeFindTCalls`,
  `egzPrimeTimeCost`, `egzPrime_calls_findT_le`, `egzPrime_isEgzIndicator`,
  `egzPrimeTimeCost_le`, `egzPrimeTimeCost_le_mul_log`, `figure1_egzPrimeRunSteps`,
  `figure1_egzPrime_eq`.

## Formalization notes

- In Figure 1 (`egz.tex`, line 264, `arXiv:2208.07728v1`), for
  $p = 5$ and $A = \{0, 1, 6, 2, 7, 3, 8, 4, 9\}$ (already sorted modulo $5$ as
  $b = [0, 1, 6, 2, 7, 3, 8, 4, 9]$ in 1-based indexing), node $i = 5$ ($t_5 = 0$) is obtained
  from $C_3 = \{0, 8, 6, 2, 7\}$ by replacing $b_4 = 2$ with $b_9 = 9$, yielding
  $C_5 = \{0, 8, 6, 9, 7\}$ with sum $30 \equiv 0 \pmod{5}$; the figure prints `4` instead of
  `9` (`figure1_c5_erratum`). See `Papers/arxiv-2208.07728/README.md` (Formalization Notes).
-/

@[expose] public section

namespace Papers.arxiv_2208_07728

open Finset
open scoped BigOperators Pointwise

/-! ### 1. Tree Structure of Single-Element Swaps and Figure 1 Verification -/

/-- Single-element swap characterization (`egz.tex`, lines 246–248): for $j < p - 1$ with
$j \notin J$, adding $j$ to the swap set $J$ replaces index $j$ by index $j + p$ in
`choiceFinset p J`:
$\mathrm{choiceFinset}\ p\ (\mathrm{insert}\ j\ J) =
(\mathrm{choiceFinset}\ p\ J \setminus \{j\}) \cup \{j + p\}$. -/
theorem choiceFinset_insert_eq_swap {p j : ℕ} (hj : j < p - 1) {J : Finset ℕ} (hjJ : j ∉ J) :
    choiceFinset p (insert j J) =
      insert ⟨j + p, by omega⟩ ((choiceFinset p J).erase ⟨j, by omega⟩) := by
  ext x
  simp only [choiceFinset_def, mem_map, mem_univ, true_and, choiceEmb_apply, mem_insert,
    mem_erase]
  constructor
  · rintro ⟨r, rfl⟩
    by_cases hrj : r.1 = j
    · left
      simp [hrj, hj]
    · right
      refine ⟨?_, r, ?_⟩
      · intro hval
        have h' := congrArg (Fin.val : Fin (2 * p - 1) → ℕ) hval
        split_ifs at h' with h1
        · simp only at h'
          omega
        · simp only at h'
          exact hrj h'
      · simp [hrj]
  · rintro (rfl | ⟨hne, r, hr⟩)
    · refine ⟨⟨j, by omega⟩, ?_⟩
      simp [hj]
    · refine ⟨r, ?_⟩
      have hrj : r.1 ≠ j := by
        intro hEq
        apply hne
        rw [← hr]
        simp [hEq, hjJ]
      rw [← hr]
      simp [hrj]

/-- Remainder transition under a single-element swap (`egz.tex`, line 248): if $J \subseteq
\mathrm{range}(p - 1)$, $j < p - 1$, $j \notin J$, and `choiceFinset p J` has sum congruent to
$t - d_j \pmod{p}$, then `choiceFinset p (insert j J)` has sum congruent to $t \pmod{p}$. -/
theorem sum_choiceFinset_insert_mod {p j : ℕ} (b : Fin (2 * p - 1) → ℤ) (hj : j < p - 1)
    {J : Finset ℕ} (hJ : J ⊆ Finset.range (p - 1)) (hjJ : j ∉ J) {t : ZMod p}
    (hsum : ((∑ x ∈ choiceFinset p J, b x : ℤ) : ZMod p) = t - (pairDiff p b j : ZMod p)) :
    ((∑ x ∈ choiceFinset p (insert j J), b x : ℤ) : ZMod p) = t := by
  have hJ' : insert j J ⊆ Finset.range (p - 1) :=
    insert_subset_iff.mpr ⟨mem_range.mpr hj, hJ⟩
  have heq : ∑ x ∈ choiceFinset p (insert j J), b x =
      (∑ x ∈ choiceFinset p J, b x) + pairDiff p b j := by
    rw [sum_choiceFinset b hJ', sum_choiceFinset b hJ, sum_insert hjJ]
    ring
  rw [heq, Int.cast_add, hsum, sub_add_cancel]

/-- Input sequence $A = [0, 1, 6, 2, 7, 3, 8, 4, 9]$ for $p = 5$ in Figure 1 (`egz.tex`,
line 270). -/
def figure1Seq (i : Fin 9) : ℤ :=
  ([0, 1, 6, 2, 7, 3, 8, 4, 9] : List ℤ).getD i.1 0

/-- **Figure 1 Verification** (`egz.tex`, lines 250–272): for $p = 5$ and
$A = [0, 1, 6, 2, 7, 3, 8, 4, 9]$, the 5 tree nodes $C_1, C_2, C_3, C_4, C_5$ corresponding to
swap sets $\emptyset, \{0\}, \{1\}, \{0, 2\}, \{1, 3\}$ have remainders
$t_1 = 1, t_2 = 4, t_3 = 3, t_4 = 2, t_5 = 0 \pmod{5}$, with $C_5$ forming a valid
Erdős–Ginzburg–Ziv solution of size $5$. -/
theorem figure1_tree_verification :
    ((∑ x ∈ choiceFinset 5 ∅, figure1Seq x : ℤ) : ZMod 5) = 1 ∧
      ((∑ x ∈ choiceFinset 5 {0}, figure1Seq x : ℤ) : ZMod 5) = 4 ∧
      ((∑ x ∈ choiceFinset 5 {1}, figure1Seq x : ℤ) : ZMod 5) = 3 ∧
      ((∑ x ∈ choiceFinset 5 {0, 2}, figure1Seq x : ℤ) : ZMod 5) = 2 ∧
      ((∑ x ∈ choiceFinset 5 {1, 3}, figure1Seq x : ℤ) : ZMod 5) = 0 ∧
      IsEgzSolution 5 figure1Seq (choiceFinset 5 {1, 3}) := by
  rw [isEgzSolution_def]
  decide

/-- Verification of the minor Figure 1 typographical error (`egz.tex`, line 264): for $p = 5$ and
$A = [0, 1, 6, 2, 7, 3, 8, 4, 9]$, node $C_5 = (C_3 \setminus \{b_4\}) \cup \{b_9\}$
(`choiceFinset 5 {1, 3}`) has element set $\{0, 8, 6, 9, 7\}$ (`9` is present and `4` is absent,
whereas `egz.tex` line 264 prints $\{0, 8, 6, 4, 7\}$) and sum $30$. -/
theorem figure1_c5_erratum :
    (choiceFinset 5 {1, 3}).image figure1Seq = ({0, 8, 6, 9, 7} : Finset ℤ) ∧
      (9 : ℤ) ∈ (choiceFinset 5 {1, 3}).image figure1Seq ∧
      (4 : ℤ) ∉ (choiceFinset 5 {1, 3}).image figure1Seq ∧
      ∑ x ∈ choiceFinset 5 {1, 3}, figure1Seq x = 30 := by
  decide

/-! ### 2. Procedure 2 (`EGZ_prime`): Parent-Pointer Backtracking and $\mathcal{O}(p \log p)$ Cost
-/

/-- State of the iterative tree construction loop (lines 14–22 of Procedure 2 `EGZ_prime`,
`egz.tex`, lines 300–311):
- `T`: the subset of visited remainders in $\mathbb{Z}/p\mathbb{Z}$,
- `P`: the parent-step table mapping each remainder $c \in T \setminus \{s\}$ to the step index
  $i \in \{2, \dots, p\}$ that inserted $c$ (with `0` representing `NIL`),
- `calls`: the number of calls made to `Find_t`,
- `findTWork`: cumulative `findTTimeCost` of all `Find_t` calls executed so far. -/
structure EgzPrimeLoopState (p : ℕ) where
  /-- Visited remainders in `ZMod p`. -/
  T : Finset (ZMod p)
  /-- Parent step index `P_c` (`0` representing `NIL`). -/
  P : ZMod p → ℕ
  /-- Number of calls to `Find_t` executed so far. -/
  calls : ℕ
  /-- Cumulative elementary steps spent inside `Find_t` calls. -/
  findTWork : ℕ

/-- Initial state before line 18 of `EGZ_prime` (`egz.tex`, lines 300–305): $T = \{s\}$,
$P = \mathrm{NIL}$, `calls = 0`, and `findTWork = 0`. -/
def egzPrimeInitState (p : ℕ) (b : Fin (2 * p - 1) → ℤ) : EgzPrimeLoopState p where
  T := {((∑ x ∈ choiceFinset p ∅, b x : ℤ) : ZMod p)}
  P := fun _ ↦ 0
  calls := 0
  findTWork := 0

/-- Single step $m \in \{0, \dots, p - 2\}$ (corresponding to $i = m + 2 \in \{2, \dots, p\}$ on
lines 18–22 of `EGZ_prime`, `egz.tex`, lines 307–311): if $0 \notin T$, calls
`Find_t(p, T, d_m, s, 0)` to obtain $t_i$, inserts $t_i$ into $T$, records $P_{t_i} \gets m + 2$,
and charges `findTTimeCost p T d_m s 0` to `findTWork`. -/
def egzPrimeStep (p : ℕ) (b : Fin (2 * p - 1) → ℤ) (st : EgzPrimeLoopState p) (m : ℕ) :
    EgzPrimeLoopState p :=
  if (0 : ZMod p) ∈ st.T then
    st
  else
    let s : ZMod p := ((∑ x ∈ choiceFinset p ∅, b x : ℤ) : ZMod p)
    let d : ZMod p := (pairDiff p b m : ZMod p)
    let t : ZMod p := findT p st.T d s 0
    { T := insert t st.T
      P := fun c ↦ if c = t then m + 2 else st.P c
      calls := st.calls + 1
      findTWork := st.findTWork + findTTimeCost p st.T d s 0 }

private lemma egzPrimeStep_of_zero_mem {p : ℕ} (b : Fin (2 * p - 1) → ℤ) (st : EgzPrimeLoopState p)
    (m : ℕ) (h0 : (0 : ZMod p) ∈ st.T) :
    egzPrimeStep p b st m = st := by
  unfold egzPrimeStep
  split_ifs
  rfl

private lemma egzPrimeStep_of_zero_notMem {p : ℕ} (b : Fin (2 * p - 1) → ℤ)
    (st : EgzPrimeLoopState p) (m : ℕ) (h0 : (0 : ZMod p) ∉ st.T) :
    let s : ZMod p := ((∑ x ∈ choiceFinset p ∅, b x : ℤ) : ZMod p)
    let d : ZMod p := (pairDiff p b m : ZMod p)
    let t : ZMod p := findT p st.T d s 0
    egzPrimeStep p b st m =
      { T := insert t st.T
        P := fun c ↦ if c = t then m + 2 else st.P c
        calls := st.calls + 1
        findTWork := st.findTWork + findTTimeCost p st.T d s 0 } := by
  unfold egzPrimeStep
  split_ifs
  rfl

/-- Execution of the loop on lines 18–22 of `EGZ_prime` for $k$ steps ($m = 0, \dots, k - 1$,
corresponding to $i = 2, \dots, k + 1$). -/
def egzPrimeRunSteps (p : ℕ) (b : Fin (2 * p - 1) → ℤ) : ℕ → EgzPrimeLoopState p
  | 0 => egzPrimeInitState p b
  | k + 1 => egzPrimeStep p b (egzPrimeRunSteps p b k) k

/-- Invariant of `egzPrimeRunSteps`: after $k \le p - 1$ steps (when $p \nmid d_j$ for all
$j < p - 1$):
1. $s \in T_k$ and $P_s = 0$,
2. either $0 \in T_k$ or $|T_k| = k + 1$,
3. `calls ≤ k`,
4. `findTWork ≤ k * (3 * Nat.log 2 p + 5)`, and
5. every $c \in T_k \setminus \{s\}$ satisfies $2 \le P_c \le k + 1$,
   $c - d_{P_c - 2} \in T_k$, and $P_{c - d_{P_c - 2}} < P_c$. -/
theorem egzPrimeRunSteps_invariant {p : ℕ} [Fact p.Prime] (b : Fin (2 * p - 1) → ℤ)
    (hd : ∀ j < p - 1, ¬((p : ℤ) ∣ pairDiff p b j)) {k : ℕ} (hk : k ≤ p - 1) :
    let st := egzPrimeRunSteps p b k
    let s : ZMod p := ((∑ x ∈ choiceFinset p ∅, b x : ℤ) : ZMod p)
    (s ∈ st.T ∧ st.P s = 0) ∧
      ((0 : ZMod p) ∈ st.T ∨ #st.T = k + 1) ∧
      st.calls ≤ k ∧
      st.findTWork ≤ k * (3 * Nat.log 2 p + 5) ∧
      ∀ c ∈ st.T, c ≠ s →
        2 ≤ st.P c ∧
          st.P c ≤ k + 1 ∧
          c - (pairDiff p b (st.P c - 2) : ZMod p) ∈ st.T ∧
          st.P (c - (pairDiff p b (st.P c - 2) : ZMod p)) < st.P c := by
  induction k with
  | zero =>
    dsimp [egzPrimeRunSteps, egzPrimeInitState]
    refine ⟨⟨mem_singleton_self _, rfl⟩, Or.inr (card_singleton _), le_rfl, by simp, ?_⟩
    intro c hc hne
    exact False.elim (hne (mem_singleton.mp hc))
  | succ k ih =>
    rcases ih (by omega) with ⟨⟨hs_mem, hs_P⟩, hcard_or_zero, hcalls, hwork, hdag⟩
    rw [egzPrimeRunSteps]
    by_cases h0 : (0 : ZMod p) ∈ (egzPrimeRunSteps p b k).T
    · rw [egzPrimeStep_of_zero_mem b (egzPrimeRunSteps p b k) k h0]
      have hwork' : (egzPrimeRunSteps p b k).findTWork ≤ (k + 1) * (3 * Nat.log 2 p + 5) := by
        have hle : k * (3 * Nat.log 2 p + 5) ≤ (k + 1) * (3 * Nat.log 2 p + 5) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      refine ⟨⟨hs_mem, hs_P⟩, Or.inl h0, by omega, hwork', fun c hc hne ↦ ?_⟩
      rcases hdag c hc hne with ⟨h2, hle, hpar_mem, hpar_lt⟩
      exact ⟨h2, by omega, hpar_mem, hpar_lt⟩
    · rw [egzPrimeStep_of_zero_notMem b (egzPrimeRunSteps p b k) k h0]
      dsimp only
      have hcard : #(egzPrimeRunSteps p b k).T = k + 1 := hcard_or_zero.resolve_left h0
      have hk_lt : k < p - 1 := by omega
      let s : ZMod p := ((∑ x ∈ choiceFinset p ∅, b x : ℤ) : ZMod p)
      let d : ZMod p := (pairDiff p b k : ZMod p)
      have hd0 : d ≠ 0 := by
        intro hd_zero
        apply hd k hk_lt
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (pairDiff p b k) p).mp hd_zero
      rcases findT_correct (egzPrimeRunSteps p b k).T hd0 hs_mem h0 with
        ⟨ht_sub, ht_notMem, _⟩
      have hstep_work : findTTimeCost p (egzPrimeRunSteps p b k).T d s 0 ≤ 3 * Nat.log 2 p + 5 :=
        findTTimeCost_le (egzPrimeRunSteps p b k).T hd0 s 0
      set t : ZMod p := findT p (egzPrimeRunSteps p b k).T d s 0
      have hts : s ≠ t := fun hEq ↦ ht_notMem (by rw [← hEq]; exact hs_mem)
      have hwork' : (egzPrimeRunSteps p b k).findTWork +
          findTTimeCost p (egzPrimeRunSteps p b k).T d s 0 ≤
          (k + 1) * (3 * Nat.log 2 p + 5) := by
        rw [Nat.add_one_mul]
        omega
      refine ⟨⟨mem_insert_of_mem hs_mem, ?_⟩,
        Or.inr (by rw [card_insert_of_notMem ht_notMem, hcard]),
        by omega, hwork', ?_⟩
      · split_ifs
        · contradiction
        · exact hs_P
      · intro c hc hne
        rcases mem_insert.mp hc with rfl | hcT
        · have hpar_ne : t - d ≠ t := fun hEq ↦ ht_notMem (by rw [← hEq]; exact ht_sub)
          split_ifs
          · have : t - (pairDiff p b (k + 2 - 2) : ZMod p) = t := by assumption
            exact False.elim (hpar_ne this)
          · have hpar_lt : (egzPrimeRunSteps p b k).P (t - d) < k + 2 := by
              by_cases hpar_s : t - d = s
              · rw [hpar_s, hs_P]
                omega
              · have := (hdag (t - d) ht_sub hpar_s).2.1
                omega
            exact ⟨by omega, le_rfl, mem_insert_of_mem ht_sub, hpar_lt⟩
          · contradiction
          · contradiction
        · have hct : c ≠ t := fun hEq ↦ ht_notMem (by rw [← hEq]; exact hcT)
          rcases hdag c hcT hne with ⟨h2, hle, hpar_mem, hpar_lt⟩
          have hpar_ne :
              c - (pairDiff p b ((egzPrimeRunSteps p b k).P c - 2) : ZMod p) ≠ t :=
            fun hEq ↦ ht_notMem (by rw [← hEq]; exact hpar_mem)
          split_ifs
          · contradiction
          · contradiction
          · exact ⟨h2, by omega, mem_insert_of_mem hpar_mem, hpar_lt⟩

/-- After all $p - 1$ steps ($i = 2, \dots, p$) of the loop in `EGZ_prime`, $0 \in T_{p-1}$
(`egz.tex`, lines 307–313). -/
theorem zero_mem_egzPrimeRunSteps {p : ℕ} [Fact p.Prime] (b : Fin (2 * p - 1) → ℤ)
    (hd : ∀ j < p - 1, ¬((p : ℤ) ∣ pairDiff p b j)) :
    (0 : ZMod p) ∈ (egzPrimeRunSteps p b (p - 1)).T := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  rcases (egzPrimeRunSteps_invariant b hd le_rfl).2.1 with h0 | hcard
  · exact h0
  · have huniv : (egzPrimeRunSteps p b (p - 1)).T = Finset.univ := by
      refine eq_univ_of_card _ ?_
      rw [hcard, ZMod.card, Nat.sub_add_cancel hp1]
    rw [huniv]
    exact mem_univ 0

/-- Parent-pointer backtracking loop (lines 25–30 of `EGZ_prime`, `egz.tex`, lines 315–320):
starting from remainder `c` and indicator array `L`, follows parent pointers `i := P c` while
`c ≠ s`, updating `L[π (i + p - 1)] ← 1` and `L[π (i - 1)] ← 0` (in 0-based indexing:
`m := i - 2`, setting `π ⟨m + p, _⟩ ↦ 1` and `π ⟨m, _⟩ ↦ 0`), and returning `(L_out, steps)` where
`steps` is the number of backtracking iterations executed. -/
def egzPrimeBacktrack (p : ℕ) (π : Equiv.Perm (Fin (2 * p - 1)))
    (b : Fin (2 * p - 1) → ℤ) (P : ZMod p → ℕ) (s : ZMod p) :
    ℕ → ZMod p → (Fin (2 * p - 1) → ℕ) → (Fin (2 * p - 1) → ℕ) × ℕ
  | 0, _, L => (L, 0)
  | fuel + 1, c, L =>
    if c = s then
      (L, 0)
    else
      let i := P c
      let m := i - 2
      if hm : m < p - 1 then
        let L' := Function.update (Function.update L (π ⟨m + p, by omega⟩) 1)
          (π ⟨m, by omega⟩) 0
        let c' := c - (pairDiff p b m : ZMod p)
        let res := egzPrimeBacktrack p π b P s fuel c' L'
        (res.1, res.2 + 1)
      else
        (L, 0)

private lemma update_finsetIndicator_choiceFinset {p m : ℕ}
    (π : Equiv.Perm (Fin (2 * p - 1))) {J : Finset ℕ} (hm : m < p - 1) (hmJ : m ∉ J) :
    Function.update
      (Function.update (finsetIndicator ((choiceFinset p J).map π.toEmbedding))
        (π ⟨m + p, by omega⟩) 1)
      (π ⟨m, by omega⟩) 0 =
      finsetIndicator ((choiceFinset p (insert m J)).map π.toEmbedding) := by
  funext x
  rw [choiceFinset_insert_eq_swap hm hmJ, Finset.map_insert, Finset.map_erase]
  simp only [finsetIndicator_apply]
  by_cases hx1 : x = π ⟨m, by omega⟩
  · subst hx1
    have hne : π ⟨m, by omega⟩ ≠ π ⟨m + p, by omega⟩ := by
      intro hEq
      have hval := congrArg (Fin.val : Fin (2 * p - 1) → ℕ) (π.injective hEq)
      simp only at hval
      omega
    simp [Function.update, hne]
  · by_cases hx2 : x = π ⟨m + p, by omega⟩
    · rw [hx2]
      have hne' : π ⟨m + p, by omega⟩ ≠ π ⟨m, by omega⟩ := by
        intro hEq
        have hval := congrArg (Fin.val : Fin (2 * p - 1) → ℕ) (π.injective hEq)
        simp only at hval
        omega
      simp [Function.update, hne']
    · have hx1' : x ∉ insert (π ⟨m + p, by omega⟩)
          (((choiceFinset p J).map π.toEmbedding).erase (π ⟨m, by omega⟩)) ↔
          x ∉ (choiceFinset p J).map π.toEmbedding := by
        simp [hx1, hx2]
      simp [Function.update, hx1, hx2]

/-- Correctness and step bound of `egzPrimeBacktrack`: under the parent-pointer DAG invariant
for `T` and `P` (with `k ≤ p - 1`), for every `c ∈ T`, `fuel` with `P c ≤ fuel`, and swap subset
`J ⊆ Finset.range (p - 1)` such that `c ≠ s → ∀ j ∈ J, P c - 2 < j`, backtracking from `c` and
`finsetIndicator ((choiceFinset p J).map π.toEmbedding)` produces `(L_out, steps)` corresponding
to a valid swap subset `J' ⊆ Finset.range (p - 1)` whose sum modulo `p` equals
`(c - s) + ((∑ x ∈ choiceFinset p J, b x : ℤ) : ZMod p)`, in at most
`if c = s then 0 else P c - 1` steps. -/
theorem egzPrimeBacktrack_spec {p : ℕ} (π : Equiv.Perm (Fin (2 * p - 1)))
    (b : Fin (2 * p - 1) → ℤ) (T : Finset (ZMod p)) (P : ZMod p → ℕ)
    {k : ℕ} (hk : k ≤ p - 1)
    (hdag : ∀ c ∈ T, c ≠ ((∑ x ∈ choiceFinset p ∅, b x : ℤ) : ZMod p) →
      2 ≤ P c ∧ P c ≤ k + 1 ∧
        c - (pairDiff p b (P c - 2) : ZMod p) ∈ T ∧
        P (c - (pairDiff p b (P c - 2) : ZMod p)) < P c)
    (_hsP : P ((∑ x ∈ choiceFinset p ∅, b x : ℤ) : ZMod p) = 0) :
    let s : ZMod p := ((∑ x ∈ choiceFinset p ∅, b x : ℤ) : ZMod p)
    ∀ (fuel : ℕ) (c : ZMod p) (J : Finset ℕ),
      c ∈ T → P c ≤ fuel → J ⊆ Finset.range (p - 1) →
      (c ≠ s → ∀ j ∈ J, P c - 2 < j) →
      let res := egzPrimeBacktrack p π b P s fuel c
        (finsetIndicator ((choiceFinset p J).map π.toEmbedding))
      ∃ J' ⊆ Finset.range (p - 1),
        res.1 = finsetIndicator ((choiceFinset p J').map π.toEmbedding) ∧
        ((∑ x ∈ choiceFinset p J', b x : ℤ) : ZMod p) =
          c + ∑ j ∈ J, (pairDiff p b j : ZMod p) ∧
        res.2 ≤ if c = s then 0 else P c - 1 := by
  intro s fuel
  induction fuel with
  | zero =>
    intro c J _ hfuel hJ _
    have hcP0 : P c = 0 := by omega
    have hcs : c = s := by
      by_contra hne
      have h2 := (hdag c ‹c ∈ T› hne).1
      omega
    rw [hcs]
    simp only [egzPrimeBacktrack, ↓reduceIte]
    refine ⟨J, hJ, rfl, ?_, le_rfl⟩
    have hsum : ∑ x ∈ choiceFinset p J, b x =
        (∑ x ∈ choiceFinset p ∅, b x) + ∑ j ∈ J, pairDiff p b j := by
      rw [sum_choiceFinset b hJ, sum_choiceFinset b (empty_subset _), sum_empty, add_zero]
    rw [hsum, Int.cast_add]
    dsimp only [s]
    rw [Int.cast_sum]
    rw [Int.cast_sum]
  | succ fuel ih =>
    intro c J hcT hfuel hJ hJgt
    by_cases hcs : c = s
    · rw [hcs]
      simp only [egzPrimeBacktrack, ↓reduceIte]
      refine ⟨J, hJ, rfl, ?_, le_rfl⟩
      have hsum : ∑ x ∈ choiceFinset p J, b x =
          (∑ x ∈ choiceFinset p ∅, b x) + ∑ j ∈ J, pairDiff p b j := by
        rw [sum_choiceFinset b hJ, sum_choiceFinset b (empty_subset _), sum_empty, add_zero]
      rw [hsum, Int.cast_add]
      dsimp only [s]
      rw [Int.cast_sum]
      rw [Int.cast_sum]
    · rcases hdag c hcT hcs with ⟨hPc2, hPck, hc'_mem, hPc'_lt⟩
      have hm : P c - 2 < p - 1 := by omega
      have hmJ : P c - 2 ∉ J := fun hmem ↦ by
        have := hJgt hcs (P c - 2) hmem
        omega
      have hJ' : insert (P c - 2) J ⊆ Finset.range (p - 1) :=
        insert_subset_iff.mpr ⟨mem_range.mpr hm, hJ⟩
      have hc'P : P (c - (pairDiff p b (P c - 2) : ZMod p)) ≤ fuel := by omega
      have hc'gt : c - (pairDiff p b (P c - 2) : ZMod p) ≠ s →
          ∀ j ∈ insert (P c - 2) J,
            P (c - (pairDiff p b (P c - 2) : ZMod p)) - 2 < j := by
        intro hc's j hj
        have hPc'2 : 2 ≤ P (c - (pairDiff p b (P c - 2) : ZMod p)) :=
          (hdag _ hc'_mem hc's).1
        rcases mem_insert.mp hj with rfl | hjJ
        · omega
        · have := hJgt hcs j hjJ
          omega
      rcases ih (c - (pairDiff p b (P c - 2) : ZMod p)) (insert (P c - 2) J)
          hc'_mem hc'P hJ' hc'gt with
        ⟨J_out, hJ_out_sub, hL_out, hsum_out, hsteps_out⟩
      dsimp only [egzPrimeBacktrack]
      split_ifs
      rw [update_finsetIndicator_choiceFinset π hm hmJ]
      refine ⟨J_out, hJ_out_sub, hL_out, ?_, ?_⟩
      · rw [hsum_out, sum_insert hmJ]
        ring
      · by_cases hc's : c - (pairDiff p b (P c - 2) : ZMod p) = s
        · split_ifs at hsteps_out
          omega
        · split_ifs at hsteps_out
          have hPc'2 : 2 ≤ P (c - (pairDiff p b (P c - 2) : ZMod p)) :=
            (hdag _ hc'_mem hc's).1
          omega

/-- Predicate asserting the existence of a contiguous $p$-element equal-remainder window
$b_k \bmod p = b_{k+p-1} \bmod p$ (lines 7–12 of `EGZ_prime`, `egz.tex`, lines 293–298). -/
def HasEqualModWindow (p : ℕ) (b : Fin (2 * p - 1) → ℤ) : Prop :=
  ∃ k, ∃ _ : k < p, modRem p (b ⟨k, by omega⟩) = modRem p (b ⟨k + p - 1, by omega⟩)

instance instDecidableHasEqualModWindow (p : ℕ) (b : Fin (2 * p - 1) → ℤ) :
    Decidable (HasEqualModWindow p b) := by
  unfold HasEqualModWindow
  infer_instance

/-- **Procedure 2 (`EGZ_prime`)** (`egz.tex`, lines 277–327): given prime $p$ and a sequence
$a : \mathrm{Fin}(2p - 1) \to \mathbb{Z}$, sorts indices by remainder modulo $p$, checks for a
contiguous $p$-element equal-remainder window $a_{k_i} \bmod p = a_{k_{i+p-1}} \bmod p$, and
otherwise runs the `Find_t` loop and parent-pointer backtracking `egzPrimeBacktrack` to return a
$0$–$1$ solution array $L : \mathrm{Fin}(2p - 1) \to \mathbb{N}$. -/
def egzPrime (p : ℕ) (a : Fin (2 * p - 1) → ℤ) : Fin (2 * p - 1) → ℕ :=
  let π := sortModPerm p a
  let b := a ∘ π
  if hwin : HasEqualModWindow p b then
    let hwin' : ∃ k, ∃ _ : k < p,
        modRem p (b ⟨k, by omega⟩) = modRem p (b ⟨k + p - 1, by omega⟩) := hwin
    let k := Nat.find hwin'
    let hk : k < p := (Nat.find_spec hwin').fst
    finsetIndicator ((windowFinset p k hk).map π.toEmbedding)
  else
    let st := egzPrimeRunSteps p b (p - 1)
    let s : ZMod p := ((∑ x ∈ choiceFinset p ∅, b x : ℤ) : ZMod p)
    let L0 := finsetIndicator ((choiceFinset p ∅).map π.toEmbedding)
    (egzPrimeBacktrack p π b st.P s p 0 L0).1

/-- Number of calls to `Find_t` made by `EGZ_prime(p, a)`. -/
def egzPrimeFindTCalls (p : ℕ) (a : Fin (2 * p - 1) → ℤ) : ℕ :=
  let π := sortModPerm p a
  let b := a ∘ π
  if HasEqualModWindow p b then
    0
  else
    (egzPrimeRunSteps p b (p - 1)).calls

/-- Total operation count of `EGZ_prime(p, a)`, summing remainder sorting, window scanning,
initial sum/table setup, cumulative `Find_t` work (`findTWork + calls`), initial indicator
construction, and actual parent-pointer backtracking iterations. -/
def egzPrimeTimeCost (p : ℕ) (a : Fin (2 * p - 1) → ℤ) : ℕ :=
  let π := sortModPerm p a
  let b := a ∘ π
  let sortWork := (2 * p - 1) * (Nat.log 2 (2 * p) + 1)
  let initScanWork := 3 * p
  if HasEqualModWindow p b then
    sortWork + initScanWork + p
  else
    let st := egzPrimeRunSteps p b (p - 1)
    let s : ZMod p := ((∑ x ∈ choiceFinset p ∅, b x : ℤ) : ZMod p)
    let L0 := finsetIndicator ((choiceFinset p ∅).map π.toEmbedding)
    sortWork + initScanWork + 3 * p + st.findTWork + st.calls + p +
      (egzPrimeBacktrack p π b st.P s p 0 L0).2

private lemma not_dvd_pairDiff_of_not_hasEqualModWindow {p : ℕ} {b : Fin (2 * p - 1) → ℤ}
    (hsort : IsModSorted p b) (hwin : ¬HasEqualModWindow p b) :
    ∀ j < p - 1, ¬((p : ℤ) ∣ pairDiff p b j) := by
  intro j hj hdvd
  apply hwin
  refine ⟨j, by omega, ?_⟩
  rw [pairDiff_of_lt b hj, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    at hdvd
  have heq : modRem p (b ⟨j, by omega⟩) = modRem p (b ⟨j + p, by omega⟩) :=
    (modRem_eq_iff_zmod_eq _ _).mpr hdvd.symm
  have h1 : modRem p (b ⟨j, by omega⟩) ≤ modRem p (b ⟨j + p - 1, by omega⟩) :=
    hsort (Fin.mk_le_mk.mpr (by omega))
  have h2 : modRem p (b ⟨j + p - 1, by omega⟩) ≤ modRem p (b ⟨j + p, by omega⟩) :=
    hsort (Fin.mk_le_mk.mpr (by omega))
  linarith

/-- `EGZ_prime` calls `Find_t` at most $p - 1$ times (`egz.tex`, line 411). -/
theorem egzPrime_calls_findT_le {p : ℕ} (hp : p.Prime) (a : Fin (2 * p - 1) → ℤ) :
    egzPrimeFindTCalls p a ≤ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  unfold egzPrimeFindTCalls
  dsimp only
  split_ifs with hwin
  · exact Nat.zero_le _
  · exact (egzPrimeRunSteps_invariant (a ∘ sortModPerm p a)
      (not_dvd_pairDiff_of_not_hasEqualModWindow (isModSorted_comp_sortModPerm p a) hwin)
      le_rfl).2.2.1

/-- **Correctness of Procedure 2 (`EGZ_prime`)** (`egz.tex`, lines 277–327): for any prime $p$ and
sequence $a : \mathrm{Fin}(2p - 1) \to \mathbb{Z}$, `egzPrime p a` is a $0$–$1$ indicator array of
length $2p - 1$ satisfying $\sum_i L_i = p$ and $p \mid \sum_i a_i L_i$. -/
theorem egzPrime_isEgzIndicator {p : ℕ} (hp : p.Prime) (a : Fin (2 * p - 1) → ℤ) :
    IsEgzIndicator p a (egzPrime p a) := by
  have : Fact p.Prime := ⟨hp⟩
  let π := sortModPerm p a
  let b := a ∘ π
  have hsort : IsModSorted p b := isModSorted_comp_sortModPerm p a
  unfold egzPrime
  dsimp only
  split_ifs with hwin
  · let hwin' : ∃ k, ∃ _ : k < p,
        modRem p (b ⟨k, by omega⟩) = modRem p (b ⟨k + p - 1, by omega⟩) := hwin
    let k := Nat.find hwin'
    have hk : k < p := (Nat.find_spec hwin').fst
    have heq : modRem p (b ⟨k, by omega⟩) = modRem p (b ⟨k + p - 1, by omega⟩) :=
      (Nat.find_spec hwin').snd
    rw [isEgzIndicator_finsetIndicator_iff]
    exact isEgzSolution_map_perm π (isEgzSolution_windowFinset_of_isModSorted hp.pos hk hsort heq)
  · have hd := not_dvd_pairDiff_of_not_hasEqualModWindow hsort hwin
    let st := egzPrimeRunSteps p b (p - 1)
    let s : ZMod p := ((∑ x ∈ choiceFinset p ∅, b x : ℤ) : ZMod p)
    have hinv := egzPrimeRunSteps_invariant b hd le_rfl
    have h0 : (0 : ZMod p) ∈ st.T := zero_mem_egzPrimeRunSteps b hd
    have hP0 : st.P 0 ≤ p := by
      by_cases h0s : (0 : ZMod p) = s
      · rw [h0s, hinv.1.2]
        exact Nat.zero_le p
      · have hle : st.P 0 ≤ p - 1 + 1 := (hinv.2.2.2.2 0 h0 h0s).2.1
        have hp1 : 1 ≤ p := hp.one_le
        omega
    rcases egzPrimeBacktrack_spec π b st.T st.P le_rfl hinv.2.2.2.2 hinv.1.2 p 0 ∅
        h0 hP0 (empty_subset _) (fun _ _ hj ↦ False.elim (notMem_empty _ hj)) with
      ⟨J', _, hL_eq, hsum_eq, _⟩
    change IsEgzIndicator p a
      (egzPrimeBacktrack p π b st.P s p 0
        (finsetIndicator ((choiceFinset p ∅).map π.toEmbedding))).1
    rw [hL_eq, isEgzIndicator_finsetIndicator_iff]
    refine isEgzSolution_map_perm π ⟨card_choiceFinset p J', ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hsum_eq, sum_empty, add_zero]

/-- Explicit integer $\mathcal{O}(p \log p)$ upper bound on the total step count of `EGZ_prime`
for every prime $p$: `egzPrimeTimeCost p a ≤ 5 * p * Nat.log 2 p + 18 * p`. -/
theorem egzPrimeTimeCost_le {p : ℕ} (hp : p.Prime) (a : Fin (2 * p - 1) → ℤ) :
    egzPrimeTimeCost p a ≤ 5 * p * Nat.log 2 p + 18 * p := by
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 ≤ p := hp.one_le
  have hlog_2p : Nat.log 2 (2 * p) ≤ Nat.log 2 p + 1 := by
    have h2p_lt : 2 * p < 2 ^ (Nat.log 2 p + 2) := by
      have hlt : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by decide) p
      rw [pow_succ']
      omega
    have hlog_lt := Nat.log_lt_of_lt_pow (by omega) h2p_lt
    omega
  have hsort_le : (2 * p - 1) * (Nat.log 2 (2 * p) + 1) ≤ 2 * (p * Nat.log 2 p) + 4 * p := by
    have h1 : (2 * p - 1) * (Nat.log 2 (2 * p) + 1) ≤ (2 * p) * (Nat.log 2 p + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : (2 * p) * (Nat.log 2 p + 2) = 2 * (p * Nat.log 2 p) + 4 * p := by ring
    omega
  have h5p : 5 * p * Nat.log 2 p = 5 * (p * Nat.log 2 p) := by ring
  unfold egzPrimeTimeCost
  dsimp only
  split_ifs with hwin
  · omega
  · let π := sortModPerm p a
    let b := a ∘ π
    have hsort : IsModSorted p b := isModSorted_comp_sortModPerm p a
    have hd := not_dvd_pairDiff_of_not_hasEqualModWindow hsort hwin
    let st := egzPrimeRunSteps p b (p - 1)
    let s : ZMod p := ((∑ x ∈ choiceFinset p ∅, b x : ℤ) : ZMod p)
    have hinv := egzPrimeRunSteps_invariant b hd le_rfl
    have hcalls : st.calls ≤ p := by
      have hle : st.calls ≤ p - 1 := hinv.2.2.1
      omega
    have hwork : st.findTWork ≤ 3 * (p * Nat.log 2 p) + 5 * p := by
      have h1 : st.findTWork ≤ (p - 1) * (3 * Nat.log 2 p + 5) := hinv.2.2.2.1
      have h2 : (p - 1) * (3 * Nat.log 2 p + 5) ≤ p * (3 * Nat.log 2 p + 5) :=
        Nat.mul_le_mul_right _ (by omega)
      have h3 : p * (3 * Nat.log 2 p + 5) = 3 * (p * Nat.log 2 p) + 5 * p := by ring
      omega
    have h0 : (0 : ZMod p) ∈ st.T := zero_mem_egzPrimeRunSteps b hd
    have hP0 : st.P 0 ≤ p := by
      by_cases h0s : (0 : ZMod p) = s
      · rw [h0s, hinv.1.2]
        exact Nat.zero_le p
      · have hle : st.P 0 ≤ p - 1 + 1 := (hinv.2.2.2.2 0 h0 h0s).2.1
        omega
    rcases egzPrimeBacktrack_spec π b st.T st.P le_rfl hinv.2.2.2.2 hinv.1.2 p 0 ∅
        h0 hP0 (empty_subset _) (fun _ _ hj ↦ False.elim (notMem_empty _ hj)) with
      ⟨_, _, _, _, hbt_le⟩
    have hbt : (egzPrimeBacktrack p π b st.P s p 0
        (finsetIndicator ((choiceFinset p ∅).map π.toEmbedding))).2 ≤ p := by
      dsimp only [s] at hbt_le ⊢
      split_ifs at hbt_le <;> omega
    change (2 * p - 1) * (Nat.log 2 (2 * p) + 1) + 3 * p + 3 * p + st.findTWork + st.calls + p +
      (egzPrimeBacktrack p π b st.P s p 0
        (finsetIndicator ((choiceFinset p ∅).map π.toEmbedding))).2 ≤
      5 * p * Nat.log 2 p + 18 * p
    omega

/-- Real-valued $\mathcal{O}(p \log p)$ time complexity bound for `EGZ_prime`: for every prime $p$
and input sequence $a : \mathrm{Fin}(2p - 1) \to \mathbb{Z}$,
`(egzPrimeTimeCost p a : ℝ) ≤ (23 / Real.log 2) * (p : ℝ) * Real.log (p : ℝ)`. -/
theorem egzPrimeTimeCost_le_mul_log {p : ℕ} (hp : p.Prime) (a : Fin (2 * p - 1) → ℤ) :
    (egzPrimeTimeCost p a : ℝ) ≤ (23 / Real.log 2) * (p : ℝ) * Real.log (p : ℝ) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hlog_ge : 1 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide) (by simpa using hp2)
  have hcost_nat : egzPrimeTimeCost p a ≤ 23 * (p * Nat.log 2 p) := by
    have hle := egzPrimeTimeCost_le hp a
    have h18p : 18 * p ≤ 18 * (p * Nat.log 2 p) := by
      calc
        18 * p = 18 * (p * 1) := by ring
        _ ≤ 18 * (p * Nat.log 2 p) :=
          Nat.mul_le_mul_left 18 (Nat.mul_le_mul_left p hlog_ge)
    have h5p : 5 * p * Nat.log 2 p = 5 * (p * Nat.log 2 p) := by ring
    omega
  have hcost_real : (egzPrimeTimeCost p a : ℝ) ≤ 23 * (p : ℝ) * (Nat.log 2 p : ℝ) := by
    have hcast : (egzPrimeTimeCost p a : ℝ) ≤ ((23 * (p * Nat.log 2 p) : ℕ) : ℝ) := by
      exact_mod_cast hcost_nat
    push_cast at hcast
    linarith
  have hlog_real : (Nat.log 2 p : ℝ) ≤ Real.log (p : ℝ) / Real.log 2 :=
    nat_log_two_le_real_log_div (by omega)
  calc
    (egzPrimeTimeCost p a : ℝ)
      ≤ 23 * (p : ℝ) * (Nat.log 2 p : ℝ) := hcost_real
    _ ≤ 23 * (p : ℝ) * (Real.log (p : ℝ) / Real.log 2) := by
        exact mul_le_mul_of_nonneg_left hlog_real (by positivity)
    _ = (23 / Real.log 2) * (p : ℝ) * Real.log (p : ℝ) := by ring

/-- Concrete non-vacuity witness for `egzPrimeRunSteps` on Figure 1 (`egz.tex`, lines 250–272):
for $p = 5$ and $A = [0, 1, 6, 2, 7, 3, 8, 4, 9]$, after $4$ loop steps `st.T = Finset.univ` and
the parent-pointer table `st.P` records the exact Figure 1 tree:
$P_1 = 0$ (root), $P_4 = 2$, $P_3 = 3$, $P_2 = 4$, and $P_0 = 5$. -/
theorem figure1_egzPrimeRunSteps :
    let st := egzPrimeRunSteps 5 figure1Seq 4
    st.T = Finset.univ ∧
      st.P 1 = 0 ∧
      st.P 4 = 2 ∧
      st.P 3 = 3 ∧
      st.P 2 = 4 ∧
      st.P 0 = 5 := by
  decide +kernel

/-- Concrete end-to-end verification of `EGZ_prime` on Figure 1 (`egz.tex`, lines 250–272):
running `egzPrime` on $p = 5$ and $A = [0, 1, 6, 2, 7, 3, 8, 4, 9]$ produces the exact indicator
array of `choiceFinset 5 {1, 3}` ($C_5 = \{0, 8, 6, 9, 7\}$). -/
theorem figure1_egzPrime_eq :
    egzPrime 5 figure1Seq = finsetIndicator (choiceFinset 5 {1, 3}) := by
  have hsort : sortModPerm 5 figure1Seq = Equiv.refl (Fin 9) :=
    Tuple.sort_eq_refl_iff_monotone.mpr (by decide)
  have hwin : ¬HasEqualModWindow 5 (figure1Seq ∘ sortModPerm 5 figure1Seq) := by
    rw [hsort]
    decide
  rw [egzPrime]
  dsimp only
  rw [dite_eq_right_iff.mpr (fun h ↦ False.elim (hwin h)), hsort]
  decide +kernel

end Papers.arxiv_2208_07728
