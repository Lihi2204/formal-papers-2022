module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seokhwan Choi, Hanpil Kang, Dongjae Lim,
   "Simple deterministic O(n log n) algorithm finding a solution of Erd\H{o}s-Ginzburg-Ziv
   theorem", arXiv:2208.07728 (v2), https://arxiv.org/abs/2208.07728. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07728.Section2PrimeAlgorithm
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Composite-Case Reduction, Complete `EGZ` Algorithm, and $\mathcal{O}(n \log n)$ Time Complexity

This module formalizes Subsections 2.2 and 2.3 of Seokhwan Choi, Hanpil Kang, and Dongjae Lim,
*"Simple deterministic $\mathcal{O}(n \log n)$ algorithm finding a solution of
Erdős-Ginzburg-Ziv theorem"* (`arXiv:2208.07728v2`, `egz.tex`,
lines 329–418).

We formalize:
- **Procedure 3 (`EGZ_composite`)** (`egzCompositePoolSteps`, `egzComposite`,
  `egzComposite_isEgzIndicator`): given $p, q \ge 1$ and valid Erdős–Ginzburg–Ziv indicator solvers
  at sizes $p$ and $q$, maintains a rolling pool $S$ initialized to the first $p - 1$ indices,
  iteratively appends the $p$-element block $[i p, (i + 1) p - 1]$ for $i = 1, \dots, 2q - 1$ so
  $|S| = 2p - 1$, splits $S$ via the size-$p$ solver into a $p$-element zero-sum block $T_i$ and
  $(p - 1)$-element remainder pool $S$, and applies the size-$q$ solver to the block-sum quotients
  $\left(\sum_{t \in T_i} a_t\right) / p$ to return a $0$–$1$ solution array $L$ of length
  $2pq - 1$.
- **Procedure 4 (`EGZ`)** (`egzAlg`, `egzAlg_isEgzIndicator`, `egzAlg_isEgzSolution`,
  `egzAlg_mem_zeroSumSubseqs`): complete recursive deterministic Erdős–Ginzburg–Ziv solver
  returning `[1]` for $n = 1$, dispatching to `EGZ_composite(i, n / i, a)` at the smallest proper
  divisor $i \in \{2, \dots, n - 1\}$ when $n$ is composite, and dispatching to `EGZ_prime(n, a)`
  when $n$ is prime.
- **Theorem 5 ($\mathcal{O}(n \log n)$ Time Complexity of `EGZ`)**
  (`hasDerivAt_mul_log_div_sub_one`, `deriv_mul_log_div_sub_one_nonneg`,
  `monotoneOn_mul_log_div_sub_one`, `sub_one_mul_log_sub_le_zero`,
  `egz_composite_recurrence_identity`, `egz_composite_recurrence_step`,
  `egz_time_bound_of_recurrence`, `egzCompositeTimeSteps`, `egzTimeSteps`,
  `egzTimeSteps_le_mul_log_sub`, `egzWorstCaseTime`, `egzWorstCaseTime_le_mul_log_sub`,
  `egzWorstCaseTime_isBigO`): proves that $\frac{d}{dx} \frac{x \log x}{x - 1} =
  \frac{x - \log x - 1}{(x - 1)^2} \ge 0$ for $x \ge 2$, deduces monotonicity of
  $\frac{x \log x}{x - 1}$ on $[2, \infty)$ and the key inequality
  $(q - 1) p \log p - (p - 1) q \log q \le 0$ for $2 \le p \le q$, instruments the exact
  step counts `egzCompositeTimeSteps` and `egzTimeSteps` of Procedures 3 and 4, and proves by
  strong induction on $n \ge 2$ that the worst-case running time `egzWorstCaseTime n` satisfies
  $T(n) \le \frac{35}{\log 2} n \log n - 11 n = \mathcal{O}(n \log n)$.

## Main declarations

- `Papers.«arxiv-2208.07728».egzCompositePoolSteps`,
  `Papers.«arxiv-2208.07728».egzComposite`,
  `Papers.«arxiv-2208.07728».egzComposite_isEgzIndicator`,
  `Papers.«arxiv-2208.07728».egzCompositeStepWork`,
  `Papers.«arxiv-2208.07728».egzCompositePoolWork`,
  `Papers.«arxiv-2208.07728».egzCompositeTimeSteps` (Procedure 3)
- `Papers.«arxiv-2208.07728».egzAlg`,
  `Papers.«arxiv-2208.07728».egzAlg_isEgzIndicator`,
  `Papers.«arxiv-2208.07728».egzAlg_isEgzSolution`,
  `Papers.«arxiv-2208.07728».egzAlg_mem_zeroSumSubseqs`,
  `Papers.«arxiv-2208.07728».egzTimeSteps` (Procedure 4)
- `Papers.«arxiv-2208.07728».hasDerivAt_mul_log_div_sub_one`,
  `Papers.«arxiv-2208.07728».monotoneOn_mul_log_div_sub_one`,
  `Papers.«arxiv-2208.07728».sub_one_mul_log_sub_le_zero`,
  `Papers.«arxiv-2208.07728».egz_composite_recurrence_step`,
  `Papers.«arxiv-2208.07728».egz_time_bound_of_recurrence`,
  `Papers.«arxiv-2208.07728».egzTimeSteps_le_mul_log_sub`,
  `Papers.«arxiv-2208.07728».egzWorstCaseTime`,
  `Papers.«arxiv-2208.07728».egzWorstCaseTime_le_mul_log_sub`,
  `Papers.«arxiv-2208.07728».egzWorstCaseTime_isBigO` (Theorem 5)

## Source correspondence

- `egz.tex`, lines 331–367 (Procedure 3 `EGZ_composite`):
  `egzCompositeInitPool`, `egzCompositeBlock`, `egzCompositePoolSteps`, `egzComposite`,
  `egzComposite_isEgzIndicator`, `egzCompositeStepWork`, `egzCompositePoolWork`,
  `egzCompositeTimeSteps`.
- `egz.tex`, lines 369–398 (Procedure 4 `EGZ`):
  `egzAlg`, `egzAlg_isEgzIndicator`, `egzAlg_isEgzSolution`, `egzAlg_mem_zeroSumSubseqs`,
  `egzTimeSteps`.
- `egz.tex`, lines 400–418 (Theorem 5 and its proof):
  `hasDerivAt_mul_log_div_sub_one`, `deriv_mul_log_div_sub_one_nonneg`,
  `monotoneOn_mul_log_div_sub_one`, `sub_one_mul_log_sub_le_zero`,
  `egz_composite_recurrence_identity`, `egz_composite_recurrence_step`,
  `egz_time_bound_of_recurrence`, `egzTimeSteps_prime_le_mul_log_sub`,
  `egzTimeSteps_le_mul_log_sub`, `egzWorstCaseTime`, `egzWorstCaseTime_prime_le`,
  `egzWorstCaseTime_composite_le`, `egzWorstCaseTime_le_mul_log_sub`,
  `egzWorstCaseTime_isBigO`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_07728

open Finset
open PaperLib
open scoped BigOperators

/-! ### 1. Procedure 3 (`EGZ_composite`): Rolling-Pool Block Extraction -/

/-- The initial $(p - 1)$-element pool $S = [1, 2, \dots, p - 1]$ (0-based: $\{0, \dots, p - 2\}$)
on line 2 of Procedure 3 (`EGZ_composite`, `egz.tex`, line 346). -/
def egzCompositeInitPool (p q : ℕ) : Finset (Fin (2 * (p * q) - 1)) :=
  Finset.univ.filter (fun x : Fin (2 * (p * q) - 1) ↦ x.1 < p - 1)

@[simp]
theorem mem_egzCompositeInitPool {p q : ℕ} (x : Fin (2 * (p * q) - 1)) :
    x ∈ egzCompositeInitPool p q ↔ x.1 < p - 1 := by
  simp [egzCompositeInitPool]

theorem card_egzCompositeInitPool {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    #(egzCompositeInitPool p q) = p - 1 := by
  have hle : p - 1 ≤ 2 * (p * q) - 1 := by
    have : 1 * p ≤ (2 * q) * p := Nat.mul_le_mul_right p (by omega)
    have h2 : p ≤ 2 * (p * q) := by linarith
    omega
  refine (Finset.card_bij (fun (x : Fin (2 * (p * q) - 1)) _ ↦ x.1)
    (fun x hx ↦ mem_range.mpr ((mem_egzCompositeInitPool x).mp hx))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (mem_range.mp hm) hle⟩,
      (mem_egzCompositeInitPool _).mpr (mem_range.mp hm), rfl⟩)).trans (card_range (p - 1))

/-- The $p$-element index block $[i p, i p + 1, \dots, (i + 1) p - 1]$ (0-based step
$k = i - 1 \in \{0, \dots, 2q - 2\}$: indices $x$ with $(k + 1) p - 1 \le x < (k + 2) p - 1$)
appended to $S$ on line 5 of Procedure 3 (`EGZ_composite`, `egz.tex`, line 350). -/
def egzCompositeBlock (p q k : ℕ) : Finset (Fin (2 * (p * q) - 1)) :=
  Finset.univ.filter
    (fun x : Fin (2 * (p * q) - 1) ↦ (k + 1) * p - 1 ≤ x.1 ∧ x.1 < (k + 2) * p - 1)

@[simp]
theorem mem_egzCompositeBlock {p q k : ℕ} (x : Fin (2 * (p * q) - 1)) :
    x ∈ egzCompositeBlock p q k ↔ (k + 1) * p - 1 ≤ x.1 ∧ x.1 < (k + 2) * p - 1 := by
  simp [egzCompositeBlock]

theorem card_egzCompositeBlock {p q k : ℕ} (hp : 0 < p) (hk : k < 2 * q - 1) :
    #(egzCompositeBlock p q k) = p := by
  have hk2 : (k + 2) * p ≤ 2 * (p * q) := by
    have h1 : k + 2 ≤ 2 * q := by omega
    calc
      (k + 2) * p ≤ (2 * q) * p := Nat.mul_le_mul_right p h1
      _ = 2 * (p * q) := by ring
  have h1p : 1 ≤ (k + 1) * p := Nat.mul_pos (by omega) hp
  refine (Finset.card_bij (fun (x : Fin (2 * (p * q) - 1)) _ ↦ x.1 - ((k + 1) * p - 1))
    (fun x hx ↦ by
      rcases (mem_egzCompositeBlock x).mp hx with ⟨hge, hlt⟩
      rw [mem_range]
      have : (k + 2) * p = (k + 1) * p + p := by ring
      omega)
    (fun x₁ hx₁ x₂ hx₂ h ↦ by
      rcases (mem_egzCompositeBlock x₁).mp hx₁ with ⟨hge₁, _⟩
      rcases (mem_egzCompositeBlock x₂).mp hx₂ with ⟨hge₂, _⟩
      exact Fin.ext (by omega))
    (fun r hr ↦ by
      have hrp : r < p := mem_range.mp hr
      have hkp : (k + 2) * p = (k + 1) * p + p := by ring
      refine ⟨⟨((k + 1) * p - 1) + r, by omega⟩, ?_, by dsimp only; omega⟩
      rw [mem_egzCompositeBlock]
      dsimp only
      exact ⟨by omega, by omega⟩)).trans (card_range p)

/-- State of the rolling-pool loop (lines 4–8 of Procedure 3 `EGZ_composite`, `egz.tex`,
lines 349–353):
- `pool`: the remaining $(p - 1)$-element pool $S$,
- `blocks`: the extracted $p$-element zero-sum blocks $T_0, \dots, T_{k-1}$. -/
structure EgzCompositePoolState (p q : ℕ) where
  /-- Current working pool `S` of size `p - 1`. -/
  pool : Finset (Fin (2 * (p * q) - 1))
  /-- Extracted `p`-element blocks `T_i` indexed by step `0 ≤ i < k`. -/
  blocks : ℕ → Finset (Fin (2 * (p * q) - 1))

/-- Initial state before line 4 of `EGZ_composite`: $S = [1, \dots, p - 1]$ and
$T = \mathrm{NIL}$. -/
def egzCompositeInitState (p q : ℕ) : EgzCompositePoolState p q where
  pool := egzCompositeInitPool p q
  blocks := fun _ ↦ ∅

/-- Single iteration $k \in \{0, \dots, 2q - 2\}$ of lines 5–7 of `EGZ_composite` (`egz.tex`,
lines 350–352): appends `egzCompositeBlock p q k` to `st.pool`, invokes the size-$p$ solver
`solveP` on the resulting $(2p - 1)$-element pool $U$, sets $T_k = \{S_j \mid ret_j = 1\}$, and
updates $S = \{S_j \mid ret_j = 0\}$. -/
noncomputable def egzCompositeStep (p q : ℕ)
    (solveP : (Fin (2 * p - 1) → ℤ) → (Fin (2 * p - 1) → ℕ))
    (a : Fin (2 * (p * q) - 1) → ℤ) (st : EgzCompositePoolState p q) (k : ℕ) :
    EgzCompositePoolState p q :=
  let U := st.pool ∪ egzCompositeBlock p q k
  if hU : #U = 2 * p - 1 then
    let e : Fin (2 * p - 1) ≃o U := U.orderIsoOfFin hU
    let subA : Fin (2 * p - 1) → ℤ := fun j ↦ a (e j).1
    let ret : Fin (2 * p - 1) → ℕ := solveP subA
    let emb : Fin (2 * p - 1) ↪ Fin (2 * (p * q) - 1) :=
      e.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
    let Tk : Finset (Fin (2 * (p * q) - 1)) := (indicatorFinset ret).map emb
    { pool := U \ Tk
      blocks := fun i ↦ if i = k then Tk else st.blocks i }
  else
    st

/-- Execution of the rolling-pool loop on lines 4–8 of `EGZ_composite` for $k$ iterations. -/
noncomputable def egzCompositePoolSteps (p q : ℕ)
    (solveP : (Fin (2 * p - 1) → ℤ) → (Fin (2 * p - 1) → ℕ))
    (a : Fin (2 * (p * q) - 1) → ℤ) : ℕ → EgzCompositePoolState p q
  | 0 => egzCompositeInitState p q
  | k + 1 => egzCompositeStep p q solveP a (egzCompositePoolSteps p q solveP a k) k

/-- Invariant of `egzCompositePoolSteps` after $k \le 2q - 1$ iterations:
1. `#st.pool = p - 1`,
2. all indices in `st.pool` are $< (k + 1) p - 1$,
3. for every $i < k$, `#(st.blocks i) = p`, $p \mid \sum_{t \in st.blocks\ i} a_t$, all indices in
   `st.blocks i` are $< (k + 1) p - 1$, and `Disjoint (st.blocks i) st.pool`, and
4. for all $i < j < k$, `Disjoint (st.blocks i) (st.blocks j)`. -/
theorem egzCompositePoolSteps_invariant {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (solveP : (Fin (2 * p - 1) → ℤ) → (Fin (2 * p - 1) → ℕ))
    (hsolveP : ∀ b : Fin (2 * p - 1) → ℤ, IsEgzIndicator p b (solveP b))
    (a : Fin (2 * (p * q) - 1) → ℤ) {k : ℕ} (hk : k ≤ 2 * q - 1) :
    let st := egzCompositePoolSteps p q solveP a k
    #st.pool = p - 1 ∧
      (∀ x ∈ st.pool, x.1 < (k + 1) * p - 1) ∧
      (∀ i < k,
        #(st.blocks i) = p ∧
          (p : ℤ) ∣ ∑ x ∈ st.blocks i, a x ∧
          (∀ x ∈ st.blocks i, x.1 < (k + 1) * p - 1) ∧
          Disjoint (st.blocks i) st.pool) ∧
      (∀ i j, i < j → j < k → Disjoint (st.blocks i) (st.blocks j)) := by
  induction k with
  | zero =>
    dsimp [egzCompositePoolSteps, egzCompositeInitState]
    refine ⟨card_egzCompositeInitPool hp hq, ?_, by simp, by simp⟩
    intro x hx
    simpa using (mem_egzCompositeInitPool x).mp hx
  | succ k ih =>
    have hk_lt : k < 2 * q - 1 := by omega
    rcases ih (by omega) with ⟨hpool_card, hpool_bound, hblocks, hpair_disj⟩
    dsimp only [egzCompositePoolSteps, egzCompositeStep]
    set st := egzCompositePoolSteps p q solveP a k
    set B := egzCompositeBlock p q k
    set U := st.pool ∪ B
    have hdisj_pool_B : Disjoint st.pool B := by
      rw [Finset.disjoint_left]
      intro x hx_pool hx_B
      have h1 := hpool_bound x hx_pool
      have h2 := ((mem_egzCompositeBlock x).mp hx_B).1
      omega
    have hU_card : #U = 2 * p - 1 := by
      rw [card_union_of_disjoint hdisj_pool_B, hpool_card, card_egzCompositeBlock hp hk_lt]
      omega
    have hU_bound : ∀ x ∈ U, x.1 < (k + 2) * p - 1 := by
      intro x hx
      rcases mem_union.mp hx with hx_pool | hx_B
      · have h1 := hpool_bound x hx_pool
        have : (k + 1) * p ≤ (k + 2) * p := Nat.mul_le_mul_right p (by omega)
        omega
      · exact ((mem_egzCompositeBlock x).mp hx_B).2
    simp only [hU_card, ↓reduceDIte]
    let e : Fin (2 * p - 1) ≃o U := U.orderIsoOfFin hU_card
    let subA : Fin (2 * p - 1) → ℤ := fun j ↦ a (e j).1
    let ret : Fin (2 * p - 1) → ℕ := solveP subA
    let emb : Fin (2 * p - 1) ↪ Fin (2 * (p * q) - 1) :=
      e.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
    let Tk : Finset (Fin (2 * (p * q) - 1)) := (indicatorFinset ret).map emb
    have hsol : IsEgzSolution p subA (indicatorFinset ret) :=
      isEgzSolution_indicatorFinset (hsolveP subA)
    have hTk_sub_U : Tk ⊆ U := by
      intro x hx
      rcases mem_map.mp hx with ⟨j, _, rfl⟩
      exact (e j).2
    have hTk_card : #Tk = p := by
      rw [card_map, hsol.1]
    have hTk_dvd : (p : ℤ) ∣ ∑ x ∈ Tk, a x := by
      simpa [Tk, sum_map, emb, subA] using hsol.2
    have hnew_pool_card : #(U \ Tk) = p - 1 := by
      rw [card_sdiff_of_subset hTk_sub_U, hU_card, hTk_card]
      omega
    have hdisj_prev_U : ∀ i < k, Disjoint (st.blocks i) U := by
      intro i hi
      rw [disjoint_union_right]
      refine ⟨(hblocks i hi).2.2.2, ?_⟩
      rw [Finset.disjoint_left]
      intro x hxi hxB
      have h1 := (hblocks i hi).2.2.1 x hxi
      have h2 := ((mem_egzCompositeBlock x).mp hxB).1
      omega
    refine ⟨hnew_pool_card, ?_, ?_, ?_⟩
    · intro x hx
      exact hU_bound x (sdiff_subset hx)
    · intro i hi
      by_cases hik : i = k
      · subst hik
        simp only [↓reduceIte]
        exact ⟨hTk_card, hTk_dvd, fun x hx ↦ hU_bound x (hTk_sub_U hx), disjoint_sdiff⟩
      · have hil : i < k := by omega
        simp only [hik, ↓reduceIte]
        rcases hblocks i hil with ⟨hc, hd, hb, _⟩
        refine ⟨hc, hd, fun x hx ↦ ?_, (hdisj_prev_U i hil).mono_right sdiff_subset⟩
        have h1 := hb x hx
        have : (k + 1) * p ≤ (k + 1 + 1) * p := Nat.mul_le_mul_right p (by omega)
        omega
    · intro i j hij hjk
      by_cases hjk_eq : j = k
      · have hij_ne : i ≠ k := by omega
        subst hjk_eq
        simp only [hij_ne, ↓reduceIte]
        exact (hdisj_prev_U i hij).mono_right hTk_sub_U
      · have hjl : j < k := by omega
        have hik : i ≠ k := by omega
        simp only [hik, hjk_eq, ↓reduceIte]
        exact hpair_disj i j hij hjl

/-- **Procedure 3 (`EGZ_composite`)** (`egz.tex`, lines 333–367): given $p, q \ge 1$, a size-$p$
indicator solver `solveP`, a size-$q$ indicator solver `solveQ`, and an input sequence
$a : \mathrm{Fin}(2pq - 1) \to \mathbb{Z}$, extracts $2q - 1$ pairwise disjoint $p$-element blocks
$T_0, \dots, T_{2q-2}$ via the rolling $(p - 1)$-pool loop, runs `solveQ` on the quotients
$\left(\sum_{t \in T_i} a_t\right) / p$, and returns the $0$–$1$ indicator array of the union of
the selected $q$ blocks. -/
noncomputable def egzComposite (p q : ℕ)
    (solveP : (Fin (2 * p - 1) → ℤ) → (Fin (2 * p - 1) → ℕ))
    (solveQ : (Fin (2 * q - 1) → ℤ) → (Fin (2 * q - 1) → ℕ))
    (a : Fin (2 * (p * q) - 1) → ℤ) : Fin (2 * (p * q) - 1) → ℕ :=
  let st := egzCompositePoolSteps p q solveP a (2 * q - 1)
  let quotSeq : Fin (2 * q - 1) → ℤ :=
    fun i ↦ (∑ t ∈ st.blocks i.1, a t) / (p : ℤ)
  let retQ : Fin (2 * q - 1) → ℕ := solveQ quotSeq
  let chosen : Finset (Fin (2 * q - 1)) := indicatorFinset retQ
  finsetIndicator (chosen.biUnion (fun i ↦ st.blocks i.1))

/-- **Correctness of Procedure 3 (`EGZ_composite`)** (`egz.tex`, lines 333–367): if `solveP` and
`solveQ` are valid Erdős–Ginzburg–Ziv indicator solvers at sizes $p, q \ge 1$, then
`egzComposite p q solveP solveQ a` is a valid indicator solution of size $p q$ for $a$. -/
theorem egzComposite_isEgzIndicator {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (solveP : (Fin (2 * p - 1) → ℤ) → (Fin (2 * p - 1) → ℕ))
    (solveQ : (Fin (2 * q - 1) → ℤ) → (Fin (2 * q - 1) → ℕ))
    (hsolveP : ∀ b : Fin (2 * p - 1) → ℤ, IsEgzIndicator p b (solveP b))
    (hsolveQ : ∀ b : Fin (2 * q - 1) → ℤ, IsEgzIndicator q b (solveQ b))
    (a : Fin (2 * (p * q) - 1) → ℤ) :
    IsEgzIndicator (p * q) a (egzComposite p q solveP solveQ a) := by
  dsimp only [egzComposite]
  rw [isEgzIndicator_finsetIndicator_iff]
  set st := egzCompositePoolSteps p q solveP a (2 * q - 1)
  rcases egzCompositePoolSteps_invariant hp hq solveP hsolveP a le_rfl with
    ⟨_, _, hblocks, hpair_disj⟩
  let quotSeq : Fin (2 * q - 1) → ℤ := fun i ↦ (∑ t ∈ st.blocks i.1, a t) / (p : ℤ)
  let retQ : Fin (2 * q - 1) → ℕ := solveQ quotSeq
  let chosen : Finset (Fin (2 * q - 1)) := indicatorFinset retQ
  have hsolQ : IsEgzSolution q quotSeq chosen :=
    isEgzSolution_indicatorFinset (hsolveQ quotSeq)
  have hdisj : (chosen : Set (Fin (2 * q - 1))).PairwiseDisjoint (fun i ↦ st.blocks i.1) := by
    intro i _ j _ hij
    have hval_ne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact hpair_disj i.1 j.1 hlt j.2
    · exact (hpair_disj j.1 i.1 hgt i.2).symm
  refine ⟨?_, ?_⟩
  · rw [card_biUnion hdisj, sum_const_nat (fun i _ ↦ (hblocks i.1 i.2).1), hsolQ.1, mul_comm]
  · rw [sum_biUnion hdisj]
    have hsum_eq : ∑ i ∈ chosen, ∑ x ∈ st.blocks i.1, a x = (p : ℤ) * ∑ i ∈ chosen, quotSeq i := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      dsimp [quotSeq]
      exact (Int.mul_ediv_cancel' (hblocks i.1 i.2).2.1).symm
    rw [hsum_eq, Nat.cast_mul]
    exact mul_dvd_mul_left (p : ℤ) hsolQ.2

/-! ### 2. Procedure 4 (`EGZ`) and Its Full Correctness Proof -/

/-- Reindexing helper casting a sequence along $n = p q$. -/
def castSeqEq {m n : ℕ} (h : m = n) (a : Fin (2 * n - 1) → ℤ) : Fin (2 * m - 1) → ℤ :=
  fun i ↦ a (Fin.cast (by rw [h]) i)

/-- Reindexing helper casting an indicator array along $p q = n$. -/
def castIndicatorEq {m n : ℕ} (h : m = n) (L : Fin (2 * m - 1) → ℕ) : Fin (2 * n - 1) → ℕ :=
  fun i ↦ L (Fin.cast (by rw [h]) i)

theorem isEgzIndicator_castIndicatorEq {m n : ℕ} (h : m = n) (a : Fin (2 * n - 1) → ℤ)
    {L : Fin (2 * m - 1) → ℕ} (hL : IsEgzIndicator m (castSeqEq h a) L) :
    IsEgzIndicator n a (castIndicatorEq h L) := by
  subst h
  exact hL

/-- **Procedure 4 (`EGZ`)** (`egz.tex`, lines 369–395): complete deterministic algorithm computing
an Erdős–Ginzburg–Ziv $0$–$1$ solution array $L : \mathrm{Fin}(2n - 1) \to \mathbb{N}$:
- For $n = 1$, returns $[1]$.
- For composite $n \ge 2$, selects the first proper divisor $i = n.\mathrm{minFac} \in
  \{2, \dots, n - 1\}$ and calls `EGZ_composite(i, n / i, a)`.
- For prime $n \ge 2$, calls `EGZ_prime(n, a)`. -/
noncomputable def egzAlg (n : ℕ) (a : Fin (2 * n - 1) → ℤ) : Fin (2 * n - 1) → ℕ :=
  if hn1 : n ≤ 1 then
    fun _ ↦ 1
  else
    let p := n.minFac
    if hp_lt : p < n then
      let q := n / p
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have hpq : p * q = n := Nat.mul_div_cancel' hp_dvd
      have hq_lt : q < n :=
        Nat.div_lt_self (by omega) (Nat.minFac_prime (by omega)).one_lt
      let solveP : (Fin (2 * p - 1) → ℤ) → (Fin (2 * p - 1) → ℕ) := fun b ↦ egzAlg p b
      let solveQ : (Fin (2 * q - 1) → ℤ) → (Fin (2 * q - 1) → ℕ) := fun b ↦ egzAlg q b
      castIndicatorEq hpq (egzComposite p q solveP solveQ (castSeqEq hpq a))
    else
      egzPrime n a
termination_by n
decreasing_by
  · exact hp_lt
  · exact hq_lt

/-- At $n = 1$, `egzAlg 1 a` returns the constant-$1$ array `[1]` (`egz.tex`, lines 381–383). -/
@[simp]
theorem egzAlg_one (a : Fin 1 → ℤ) : egzAlg 1 a = fun _ ↦ 1 := by
  rw [egzAlg]
  simp

/-- For prime $p$, `egzAlg p a = egzPrime p a` (`egz.tex`, line 391). -/
theorem egzAlg_of_prime {p : ℕ} (hp : p.Prime) (a : Fin (2 * p - 1) → ℤ) :
    egzAlg p a = egzPrime p a := by
  rw [egzAlg]
  have h1 : ¬p ≤ 1 := by
    have := hp.two_le
    omega
  have hmin : p.minFac = p := hp.minFac_eq
  simp [h1, hmin]

/-- **Correctness of Procedure 4 (`EGZ`)** (`egz.tex`, lines 369–395): for every positive integer
$n$ and every sequence $a : \mathrm{Fin}(2n - 1) \to \mathbb{Z}$, `egzAlg n a` returns a $0$–$1$
array $L$ of length $2n - 1$ such that $\sum_{i=1}^{2n-1} L_i = n$ and
$n \mid \sum_{i=1}^{2n-1} a_i L_i$. -/
theorem egzAlg_isEgzIndicator {n : ℕ} (hn : 0 < n) (a : Fin (2 * n - 1) → ℤ) :
    IsEgzIndicator n a (egzAlg n a) := by
  revert a
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a
    rw [egzAlg]
    by_cases hn1 : n ≤ 1
    · have hn_eq : n = 1 := by omega
      subst hn_eq
      simp [isEgzIndicator_def]
    · simp only [hn1, ↓reduceDIte]
      have hp_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
      split_ifs with hp_lt
      · let p := n.minFac
        let q := n / p
        have hp_dvd : p ∣ n := Nat.minFac_dvd n
        have hpq : p * q = n := Nat.mul_div_cancel' hp_dvd
        have hp_pos : 0 < p := hp_prime.pos
        have hq_pos : 0 < q := Nat.div_pos (Nat.minFac_le hn) hp_pos
        have hq_lt : q < n := Nat.div_lt_self hn hp_prime.one_lt
        apply isEgzIndicator_castIndicatorEq hpq
        exact egzComposite_isEgzIndicator hp_pos hq_pos
          (fun b ↦ egzAlg p b) (fun b ↦ egzAlg q b)
          (ih p hp_lt hp_pos) (ih q hq_lt hq_pos) (castSeqEq hpq a)
      · have hp_le : n.minFac ≤ n := Nat.minFac_le hn
        have hp_eq : n.minFac = n := by omega
        exact egzPrime_isEgzIndicator (hp_eq ▸ hp_prime) a

/-- The index support `indicatorFinset (egzAlg n a)` is an explicit Erdős–Ginzburg–Ziv solution of
size $n$ for $a$. -/
theorem egzAlg_isEgzSolution {n : ℕ} (hn : 0 < n) (a : Fin (2 * n - 1) → ℤ) :
    IsEgzSolution n a (indicatorFinset (egzAlg n a)) :=
  isEgzSolution_indicatorFinset (egzAlg_isEgzIndicator hn a)

/-- The index support `indicatorFinset (egzAlg n a)` belongs to the canonical zero-sum subsequence
family `AddCommMonoid.zeroSumSubseqs` over `ZMod n`. -/
theorem egzAlg_mem_zeroSumSubseqs {n : ℕ} (hn : 0 < n) (a : Fin (2 * n - 1) → ℤ) :
    indicatorFinset (egzAlg n a) ∈
      AddCommMonoid.zeroSumSubseqs (fun i ↦ (a i : ZMod n)) n :=
  (isEgzSolution_iff_mem_zeroSumSubseqs n a _).mp (egzAlg_isEgzSolution hn a)

/-! ### 3. Theorem 5: $\mathcal{O}(n \log n)$ Time Complexity Analysis -/

/-- The auxiliary function $f(x) = \frac{x \log x}{x - 1}$ from the proof of Theorem 5 (`egz.tex`,
line 417). -/
noncomputable def mulLogDivSubOne (x : ℝ) : ℝ :=
  x * Real.log x / (x - 1)

/-- Derivative formula $\frac{d}{dx} \frac{x \log x}{x - 1} = \frac{x - \log x - 1}{(x - 1)^2}$ for
$x > 1$ (`egz.tex`, line 417). -/
theorem hasDerivAt_mul_log_div_sub_one {x : ℝ} (hx : 1 < x) :
    HasDerivAt mulLogDivSubOne ((x - Real.log x - 1) / (x - 1) ^ 2) x := by
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x - 1 ≠ 0 := by linarith
  have hnum : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
    (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0)
  have hden : HasDerivAt (fun t : ℝ ↦ t - 1) 1 x :=
    (hasDerivAt_id x).sub_const 1
  have hdiv : HasDerivAt mulLogDivSubOne
      (((1 * Real.log x + x * x⁻¹) * (x - 1) - x * Real.log x * 1) / (x - 1) ^ 2) x :=
    hnum.div hden hx1
  refine hdiv.congr_deriv ?_
  rw [mul_inv_cancel₀ hx0]
  ring

/-- For $x > 1$ (and in particular for $x \ge 2$), the derivative
$\frac{x - \log x - 1}{(x - 1)^2}$ is nonnegative (`egz.tex`, line 417). -/
theorem deriv_mul_log_div_sub_one_nonneg {x : ℝ} (hx : 1 < x) :
    0 ≤ (x - Real.log x - 1) / (x - 1) ^ 2 := by
  have hlog : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hnum : 0 ≤ x - Real.log x - 1 := by linarith
  have hden : 0 < (x - 1) ^ 2 := sq_pos_of_pos (by linarith)
  exact div_nonneg hnum hden.le

/-- The function $x \mapsto \frac{x \log x}{x - 1}$ is monotone nondecreasing on $[2, \infty)$
(`egz.tex`, line 417). -/
theorem monotoneOn_mul_log_div_sub_one :
    MonotoneOn mulLogDivSubOne (Set.Ici 2) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 2)
  · intro x hx
    have hx1 : 1 < x := by
      have : (2 : ℝ) ≤ x := hx
      linarith
    exact (hasDerivAt_mul_log_div_sub_one hx1).continuousAt.continuousWithinAt
  · intro x hx
    have hx1 : 1 < x := by
      rw [interior_Ici] at hx
      have : (2 : ℝ) < x := hx
      linarith
    exact (hasDerivAt_mul_log_div_sub_one hx1).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx1 : 1 < x := by
      have : (2 : ℝ) < x := hx
      linarith
    rw [(hasDerivAt_mul_log_div_sub_one hx1).deriv]
    exact deriv_mul_log_div_sub_one_nonneg hx1

/-- Key logarithmic inequality from the proof of Theorem 5 (`egz.tex`, line 417): for real numbers
$2 \le p \le q$, $(q - 1) p \log p - (p - 1) q \log q \le 0$. -/
theorem sub_one_mul_log_sub_le_zero {p q : ℝ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    (q - 1) * p * Real.log p - (p - 1) * q * Real.log q ≤ 0 := by
  have hq : 2 ≤ q := hp.trans hpq
  have hp1 : 0 < p - 1 := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hmono : mulLogDivSubOne p ≤ mulLogDivSubOne q :=
    monotoneOn_mul_log_div_sub_one hp hq hpq
  dsimp [mulLogDivSubOne] at hmono
  rw [div_le_div_iff₀ hp1 hq1] at hmono
  linarith

/-- Exact algebraic decomposition in the composite step of Theorem 5 (`egz.tex`, line 417):
for $p, q > 0$,
$$(2q - 1)(D p \log p - C p) + (D q \log q - C q) + C p q =
D \bigl(p q \log(p q) + (q - 1) p \log p - (p - 1) q \log q\bigr) - C(p q + q - p).$$ -/
theorem egz_composite_recurrence_identity {p q C D : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (2 * q - 1) * (D * p * Real.log p - C * p) + (D * q * Real.log q - C * q) + C * (p * q) =
      D * (p * q * Real.log (p * q) + (q - 1) * p * Real.log p - (p - 1) * q * Real.log q) -
        C * (p * q + q - p) := by
  rw [Real.log_mul hp.ne' hq.ne']
  ring

/-- Composite inductive inequality of Theorem 5 (`egz.tex`, line 417): for $2 \le p \le q$,
$C \ge 0$, and $D \ge 0$, if $T_p \le D p \log p - C p$ and $T_q \le D q \log q - C q$, then
$(2q - 1) T_p + T_q + C p q \le D (p q) \log(p q) - C (p q)$. -/
theorem egz_composite_recurrence_step {p q C D Tp Tq : ℝ}
    (hp : 2 ≤ p) (hpq : p ≤ q) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hTp : Tp ≤ D * p * Real.log p - C * p)
    (hTq : Tq ≤ D * q * Real.log q - C * q) :
    (2 * q - 1) * Tp + Tq + C * (p * q) ≤
      D * (p * q) * Real.log (p * q) - C * (p * q) := by
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by linarith
  have h2q1 : 0 ≤ 2 * q - 1 := by linarith
  have hlog_ineq : (q - 1) * p * Real.log p - (p - 1) * q * Real.log q ≤ 0 :=
    sub_one_mul_log_sub_le_zero hp hpq
  have hD_term :
      D * ((q - 1) * p * Real.log p - (p - 1) * q * Real.log q) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hD hlog_ineq
  have hC_term : 0 ≤ C * (q - p) := mul_nonneg hC (by linarith)
  calc
    (2 * q - 1) * Tp + Tq + C * (p * q)
      ≤ (2 * q - 1) * (D * p * Real.log p - C * p) +
          (D * q * Real.log q - C * q) + C * (p * q) := by
        nlinarith
    _ = D * (p * q * Real.log (p * q) + (q - 1) * p * Real.log p - (p - 1) * q * Real.log q) -
          C * (p * q + q - p) :=
        egz_composite_recurrence_identity hp_pos hq_pos
    _ = (D * (p * q) * Real.log (p * q) - C * (p * q)) +
          D * ((q - 1) * p * Real.log p - (p - 1) * q * Real.log q) - C * (q - p) := by
        ring
    _ ≤ D * (p * q) * Real.log (p * q) - C * (p * q) := by
        linarith

/-- **Theorem 5 (General Recurrence Bound)** (`egz.tex`, lines 403–418): for any time complexity
function $T : \mathbb{N} \to \mathbb{R}$ and constants $C, D \ge 0$ satisfying:
1. $T(p) \le D p \log p - C p$ for every prime $p$, and
2. $T(n) \le (2q - 1) T(p) + T(q) + C p q$ for every composite $n \ge 2$ with smallest prime factor
   $p = n.\mathrm{minFac}$ and cofactor $q = n / p$,
we have $T(n) \le D n \log n - C n$ for every integer $n \ge 2$. -/
theorem egz_time_bound_of_recurrence (T : ℕ → ℝ) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hprime : ∀ p : ℕ, p.Prime → T p ≤ D * (p : ℝ) * Real.log (p : ℝ) - C * (p : ℝ))
    (hcomp : ∀ n : ℕ, 2 ≤ n → ¬n.Prime →
      let p := n.minFac
      let q := n / p
      T n ≤ (2 * (q : ℝ) - 1) * T p + T q + C * ((p : ℝ) * (q : ℝ))) :
    ∀ n : ℕ, 2 ≤ n → T n ≤ D * (n : ℝ) * Real.log (n : ℝ) - C * (n : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn2
    by_cases hnp : n.Prime
    · exact hprime n hnp
    · let p := n.minFac
      let q := n / p
      have hp_prime : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have hpq_nat : p * q = n := Nat.mul_div_cancel' hp_dvd
      have hp2 : 2 ≤ p := hp_prime.two_le
      have hp_sq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hp_le_q : p ≤ q := by
        have : p * p ≤ p * q := by
          calc
            p * p = p ^ 2 := (sq p).symm
            _ ≤ n := hp_sq
            _ = p * q := hpq_nat.symm
        exact Nat.le_of_mul_le_mul_left this hp_prime.pos
      have hq2 : 2 ≤ q := hp2.trans hp_le_q
      have hp_lt : p < n :=
        lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun h ↦ hnp (h ▸ hp_prime))
      have hq_lt : q < n := Nat.div_lt_self (by omega) hp_prime.one_lt
      have hTp := ih p hp_lt hp2
      have hTq := ih q hq_lt hq2
      have hrec : T n ≤ (2 * (q : ℝ) - 1) * T p + T q + C * ((p : ℝ) * (q : ℝ)) :=
        hcomp n hn2 hnp
      have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      have hpq_real : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hp_le_q
      have hstep :=
        egz_composite_recurrence_step hp_real hpq_real hC hD hTp hTq
      have hpq_cast : (p : ℝ) * (q : ℝ) = (n : ℝ) := by exact_mod_cast hpq_nat
      calc
        T n ≤ (2 * (q : ℝ) - 1) * T p + T q + C * ((p : ℝ) * (q : ℝ)) := hrec
        _ ≤ D * ((p : ℝ) * (q : ℝ)) * Real.log ((p : ℝ) * (q : ℝ)) -
              C * ((p : ℝ) * (q : ℝ)) := hstep
        _ = D * (n : ℝ) * Real.log (n : ℝ) - C * (n : ℝ) := by rw [hpq_cast]

/-- Elementary operations performed in a single iteration $k$ of the rolling-pool loop of
`EGZ_composite` (`egz.tex`, lines 350–352): forming $U = S \cup B_k$, invoking the size-$p$ solver
on $[a_s \mid s \in U]$ (`costP subA` steps), and partitioning $U$ into $T_k$ and $U \setminus T_k$
($4p$ linear overhead). -/
noncomputable def egzCompositeStepWork (p q : ℕ)
    (solveP : (Fin (2 * p - 1) → ℤ) → (Fin (2 * p - 1) → ℕ))
    (costP : (Fin (2 * p - 1) → ℤ) → ℕ)
    (a : Fin (2 * (p * q) - 1) → ℤ) (st : EgzCompositePoolState p q) (k : ℕ) : ℕ :=
  let U := st.pool ∪ egzCompositeBlock p q k
  if hU : #U = 2 * p - 1 then
    let e : Fin (2 * p - 1) ≃o U := U.orderIsoOfFin hU
    let subA : Fin (2 * p - 1) → ℤ := fun j ↦ a (e j).1
    let ret : Fin (2 * p - 1) → ℕ := solveP subA
    let emb : Fin (2 * p - 1) ↪ Fin (2 * (p * q) - 1) :=
      e.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
    let Tk : Finset (Fin (2 * (p * q) - 1)) := (indicatorFinset ret).map emb
    costP subA + #U + #Tk + #(U \ Tk) + 2 * (2 * p - #U)
  else
    0

private lemma egzCompositeStepWork_eq (p q : ℕ)
    (solveP : (Fin (2 * p - 1) → ℤ) → (Fin (2 * p - 1) → ℕ))
    (costP : (Fin (2 * p - 1) → ℤ) → ℕ)
    (a : Fin (2 * (p * q) - 1) → ℤ) (st : EgzCompositePoolState p q) (k : ℕ) :
    egzCompositeStepWork p q solveP costP a st k =
      let U := st.pool ∪ egzCompositeBlock p q k
      if hU : #U = 2 * p - 1 then
        let e : Fin (2 * p - 1) ≃o U := U.orderIsoOfFin hU
        costP (fun j ↦ a (e j).1) + 4 * p
      else
        0 := by
  dsimp only [egzCompositeStepWork]
  split_ifs with hU
  · set U := st.pool ∪ egzCompositeBlock p q k
    set e := U.orderIsoOfFin hU
    set Tk := (indicatorFinset (solveP (fun j ↦ a (e j).1))).map
      (e.toEquiv.toEmbedding.trans (Function.Embedding.subtype _))
    have hTk : Tk ⊆ U := fun _ hx ↦ by
      rcases mem_map.mp hx with ⟨j, _, rfl⟩
      exact (e j).2
    have hcard := card_sdiff_add_card_eq_card hTk
    have hU' : #U = 2 * p - 1 := hU
    rw [add_assoc _ #Tk, add_comm #Tk, hcard, hU']
    omega
  · rfl

/-- Cumulative elementary work of the rolling-pool loop (`egzCompositePoolSteps`) over $k$
iterations ($m = 0, \dots, k - 1$). -/
noncomputable def egzCompositePoolWork (p q : ℕ)
    (solveP : (Fin (2 * p - 1) → ℤ) → (Fin (2 * p - 1) → ℕ))
    (costP : (Fin (2 * p - 1) → ℤ) → ℕ)
    (a : Fin (2 * (p * q) - 1) → ℤ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    egzCompositePoolWork p q solveP costP a k +
      egzCompositeStepWork p q solveP costP a (egzCompositePoolSteps p q solveP a k) k

/-- Upper bound on cumulative rolling-pool work over $k$ iterations when each size-$p$ call
costs at most $B_p \ge 0$ steps. -/
theorem egzCompositePoolWork_le_real (p q : ℕ)
    (solveP : (Fin (2 * p - 1) → ℤ) → (Fin (2 * p - 1) → ℕ))
    (costP : (Fin (2 * p - 1) → ℤ) → ℕ)
    (a : Fin (2 * (p * q) - 1) → ℤ) {Bp : ℝ} (hBp0 : 0 ≤ Bp)
    (hBp : ∀ b : Fin (2 * p - 1) → ℤ, (costP b : ℝ) ≤ Bp) (k : ℕ) :
    (egzCompositePoolWork p q solveP costP a k : ℝ) ≤ (k : ℝ) * (Bp + 4 * (p : ℝ)) := by
  induction k with
  | zero => simp [egzCompositePoolWork]
  | succ k ih =>
    have hstep : (egzCompositeStepWork p q solveP costP a
        (egzCompositePoolSteps p q solveP a k) k : ℝ) ≤ Bp + 4 * (p : ℝ) := by
      rw [egzCompositeStepWork_eq]
      dsimp only
      split_ifs with hU
      · push_cast
        have hcost := hBp (fun j ↦ a (((egzCompositePoolSteps p q solveP a k).pool ∪
          egzCompositeBlock p q k).orderIsoOfFin hU j).1)
        linarith
      · simp only [CharP.cast_eq_zero]; positivity
    calc
      (egzCompositePoolWork p q solveP costP a (k + 1) : ℝ)
        = (egzCompositePoolWork p q solveP costP a k : ℝ) +
            (egzCompositeStepWork p q solveP costP a
              (egzCompositePoolSteps p q solveP a k) k : ℝ) := by
          rw [egzCompositePoolWork, Nat.cast_add]
      _ ≤ (k : ℝ) * (Bp + 4 * (p : ℝ)) + (Bp + 4 * (p : ℝ)) := add_le_add ih hstep
      _ = ((k + 1 : ℕ) : ℝ) * (Bp + 4 * (p : ℝ)) := by push_cast; ring

/-- Total elementary step count of `EGZ_composite(p, q, a)` (`egz.tex`, lines 344–364), summing
initial pool setup ($p$), all $2q - 1$ rolling-pool iterations (`egzCompositePoolWork`), the
size-$q$ call on block-sum quotients (`costQ quotSeq`), and filling the selected blocks
($3pq$). -/
noncomputable def egzCompositeTimeSteps (p q : ℕ)
    (solveP : (Fin (2 * p - 1) → ℤ) → (Fin (2 * p - 1) → ℕ))
    (costP : (Fin (2 * p - 1) → ℤ) → ℕ)
    (costQ : (Fin (2 * q - 1) → ℤ) → ℕ)
    (a : Fin (2 * (p * q) - 1) → ℤ) : ℕ :=
  let st := egzCompositePoolSteps p q solveP a (2 * q - 1)
  let quotSeq : Fin (2 * q - 1) → ℤ := fun i ↦ (∑ t ∈ st.blocks i.1, a t) / (p : ℤ)
  p + egzCompositePoolWork p q solveP costP a (2 * q - 1) + costQ quotSeq + 3 * (p * q)

/-- Exact elementary step count of Procedure 4 (`EGZ(n, a)`, `egz.tex`, lines 380–392),
mirroring `egzAlg n a` 1-to-1: $1$ step for $n \le 1$, trial-division scan plus
`egzCompositeTimeSteps` for composite $n$, and trial-division scan plus `egzPrimeTimeCost n a`
for prime $n$. -/
noncomputable def egzTimeSteps (n : ℕ) (a : Fin (2 * n - 1) → ℤ) : ℕ :=
  if hn1 : n ≤ 1 then 1
  else
    let p := n.minFac
    if hp_lt : p < n then
      let q := n / p
      have hpq : p * q = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have hq_lt : q < n :=
        Nat.div_lt_self (by omega) (Nat.minFac_prime (by omega)).one_lt
      p + egzCompositeTimeSteps p q (egzAlg p) (egzTimeSteps p) (egzTimeSteps q)
        (castSeqEq hpq a)
    else n + egzPrimeTimeCost n a
termination_by n
decreasing_by
  · exact hp_lt
  · exact hq_lt

@[simp]
theorem egzTimeSteps_one (a : Fin 1 → ℤ) : egzTimeSteps 1 a = 1 := by
  rw [egzTimeSteps]; simp

theorem egzTimeSteps_of_prime {p : ℕ} (hp : p.Prime) (a : Fin (2 * p - 1) → ℤ) :
    egzTimeSteps p a = p + egzPrimeTimeCost p a := by
  rw [egzTimeSteps]
  have h1 : ¬p ≤ 1 := by have := hp.two_le; omega
  simp [h1, hp.minFac_eq]

theorem egzTimeSteps_of_composite {n : ℕ} (hn2 : 2 ≤ n) (hnp : ¬n.Prime)
    (a : Fin (2 * n - 1) → ℤ) :
    let p := n.minFac
    let q := n / p
    have hpq : p * q = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
    egzTimeSteps n a =
      p + egzCompositeTimeSteps p q (egzAlg p) (egzTimeSteps p) (egzTimeSteps q)
        (castSeqEq hpq a) := by
  rw [egzTimeSteps]
  have h1 : ¬n ≤ 1 := by omega
  have hp_lt : n.minFac < n :=
    lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun h ↦ hnp (h ▸ Nat.minFac_prime (by omega)))
  simp [h1, hp_lt]

/-- Prime-case $\mathcal{O}(p \log p)$ step bound for `EGZ(p, a)`: for every prime $p$ and
sequence $a : \mathrm{Fin}(2p - 1) \to \mathbb{Z}$,
`egzTimeSteps p a ≤ (35 / Real.log 2) * p * Real.log p - 11 * p`. -/
theorem egzTimeSteps_prime_le_mul_log_sub {p : ℕ} (hp : p.Prime) (a : Fin (2 * p - 1) → ℤ) :
    (egzTimeSteps p a : ℝ) ≤
      (35 / Real.log 2) * (p : ℝ) * Real.log (p : ℝ) - 11 * (p : ℝ) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hlog_ge : 1 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide) (by simpa using hp2)
  have hprime_le := egzPrimeTimeCost_le hp a
  have hsteps_nat : egzTimeSteps p a + 11 * p ≤ 35 * (p * Nat.log 2 p) := by
    rw [egzTimeSteps_of_prime hp a]
    have h30p : 30 * p ≤ 30 * (p * Nat.log 2 p) := by
      calc 30 * p = 30 * (p * 1) := by ring
        _ ≤ 30 * (p * Nat.log 2 p) := Nat.mul_le_mul_left 30 (Nat.mul_le_mul_left p hlog_ge)
    have h5p : 5 * p * Nat.log 2 p = 5 * (p * Nat.log 2 p) := by ring
    omega
  have hsteps_real :
      (egzTimeSteps p a : ℝ) + 11 * (p : ℝ) ≤ 35 * (p : ℝ) * (Nat.log 2 p : ℝ) := by
    have hcast :
        ((egzTimeSteps p a + 11 * p : ℕ) : ℝ) ≤ ((35 * (p * Nat.log 2 p) : ℕ) : ℝ) := by
      exact_mod_cast hsteps_nat
    push_cast at hcast; linarith
  have hlog_real := nat_log_two_le_real_log_div (by omega : 0 < p)
  have hbound : (egzTimeSteps p a : ℝ) + 11 * (p : ℝ) ≤
      (35 / Real.log 2) * (p : ℝ) * Real.log (p : ℝ) := by
    calc
      (egzTimeSteps p a : ℝ) + 11 * (p : ℝ) ≤ 35 * (p : ℝ) * (Nat.log 2 p : ℝ) := hsteps_real
      _ ≤ 35 * (p : ℝ) * (Real.log (p : ℝ) / Real.log 2) :=
          mul_le_mul_of_nonneg_left hlog_real (by positivity)
      _ = (35 / Real.log 2) * (p : ℝ) * Real.log (p : ℝ) := by ring
  linarith

private lemma egzTimeSteps_composite_bound {n : ℕ} (hn2 : 2 ≤ n) (hnp : ¬n.Prime)
    {Bp Bq : ℝ} (hBp0 : 0 ≤ Bp)
    (hBp : ∀ b : Fin (2 * n.minFac - 1) → ℤ, (egzTimeSteps n.minFac b : ℝ) ≤ Bp)
    (hBq : ∀ b : Fin (2 * (n / n.minFac) - 1) → ℤ,
      (egzTimeSteps (n / n.minFac) b : ℝ) ≤ Bq)
    (a : Fin (2 * n - 1) → ℤ) :
    let p := n.minFac
    let q := n / p
    (egzTimeSteps n a : ℝ) ≤
      (2 * (q : ℝ) - 1) * Bp + Bq + 11 * ((p : ℝ) * (q : ℝ)) := by
  intro p q
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hpq : p * q = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hq_pos : 1 ≤ q := Nat.div_pos (Nat.minFac_le (by omega)) hp_prime.pos
  have hsteps := egzTimeSteps_of_composite hn2 hnp a
  dsimp only at hsteps
  let a' := castSeqEq hpq a
  let st := egzCompositePoolSteps p q (egzAlg p) a' (2 * q - 1)
  let quotSeq : Fin (2 * q - 1) → ℤ := fun i ↦ (∑ t ∈ st.blocks i.1, a' t) / (p : ℤ)
  have hpool : (egzCompositePoolWork p q (egzAlg p) (egzTimeSteps p) a' (2 * q - 1) : ℝ) ≤
      (2 * (q : ℝ) - 1) * (Bp + 4 * (p : ℝ)) := by
    have hle := egzCompositePoolWork_le_real p q (egzAlg p) (egzTimeSteps p) a' hBp0 hBp
      (2 * q - 1)
    have hcast_q : ((2 * q - 1 : ℕ) : ℝ) = 2 * (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rwa [hcast_q] at hle
  have hq_step : (egzTimeSteps q quotSeq : ℝ) ≤ Bq := hBq quotSeq
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  calc
    (egzTimeSteps n a : ℝ)
      = (p : ℝ) + ((p : ℝ) +
          (egzCompositePoolWork p q (egzAlg p) (egzTimeSteps p) a' (2 * q - 1) : ℝ) +
          (egzTimeSteps q quotSeq : ℝ) + 3 * ((p : ℝ) * (q : ℝ))) := by
        rw [hsteps]; dsimp only [egzCompositeTimeSteps]; push_cast; ring
    _ ≤ (p : ℝ) + ((p : ℝ) + (2 * (q : ℝ) - 1) * (Bp + 4 * (p : ℝ)) +
          Bq + 3 * ((p : ℝ) * (q : ℝ))) := by gcongr
    _ = (2 * (q : ℝ) - 1) * Bp + Bq + 11 * ((p : ℝ) * (q : ℝ)) - 2 * (p : ℝ) := by ring
    _ ≤ (2 * (q : ℝ) - 1) * Bp + Bq + 11 * ((p : ℝ) * (q : ℝ)) := by linarith

/-- **Theorem 5 (Per-Input $\mathcal{O}(n \log n)$ Step Bound)** (`egz.tex`, lines 403–418):
for every $n \ge 2$ and input sequence $a : \mathrm{Fin}(2n - 1) \to \mathbb{Z}$,
`egzTimeSteps n a ≤ (35 / Real.log 2) * n * Real.log n - 11 * n`. -/
theorem egzTimeSteps_le_mul_log_sub {n : ℕ} (hn2 : 2 ≤ n) (a : Fin (2 * n - 1) → ℤ) :
    (egzTimeSteps n a : ℝ) ≤
      (35 / Real.log 2) * (n : ℝ) * Real.log (n : ℝ) - 11 * (n : ℝ) := by
  revert a
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a
    by_cases hnp : n.Prime
    · exact egzTimeSteps_prime_le_mul_log_sub hnp a
    · let p := n.minFac
      let q := n / p
      have hp_prime : p.Prime := Nat.minFac_prime (by omega)
      have hpq_nat : p * q = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have hp2 : 2 ≤ p := hp_prime.two_le
      have hp_le_q : p ≤ q := Nat.le_of_mul_le_mul_left
        (by calc p * p = p ^ 2 := (sq p).symm
          _ ≤ n := Nat.minFac_sq_le_self (by omega) hnp
          _ = p * q := hpq_nat.symm) hp_prime.pos
      have hq2 : 2 ≤ q := hp2.trans hp_le_q
      have hp_lt : p < n :=
        lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun h ↦ hnp (h ▸ hp_prime))
      have hq_lt : q < n := Nat.div_lt_self (by omega) hp_prime.one_lt
      let Bp : ℝ := (35 / Real.log 2) * (p : ℝ) * Real.log (p : ℝ) - 11 * (p : ℝ)
      let Bq : ℝ := (35 / Real.log 2) * (q : ℝ) * Real.log (q : ℝ) - 11 * (q : ℝ)
      have hBp0 : 0 ≤ Bp := by
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hlogp : Real.log 2 ≤ Real.log (p : ℝ) :=
          Real.log_le_log (by norm_num) (by exact_mod_cast hp2)
        have hmul : 35 ≤ (35 / Real.log 2) * Real.log (p : ℝ) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; linarith
        dsimp only [Bp]; nlinarith
      have hcomp := egzTimeSteps_composite_bound hn2 hnp hBp0
        (fun b ↦ ih p hp_lt hp2 b) (fun b ↦ ih q hq_lt hq2 b) a
      have hstep := egz_composite_recurrence_step (by exact_mod_cast hp2)
        (by exact_mod_cast hp_le_q) (by norm_num) (by positivity) (le_refl Bp) (le_refl Bq)
      have hpq_cast : (p : ℝ) * (q : ℝ) = (n : ℝ) := by exact_mod_cast hpq_nat
      calc
        (egzTimeSteps n a : ℝ)
          ≤ (2 * (q : ℝ) - 1) * Bp + Bq + 11 * ((p : ℝ) * (q : ℝ)) := hcomp
        _ ≤ (35 / Real.log 2) * ((p : ℝ) * (q : ℝ)) * Real.log ((p : ℝ) * (q : ℝ)) -
              11 * ((p : ℝ) * (q : ℝ)) := hstep
        _ = (35 / Real.log 2) * (n : ℝ) * Real.log (n : ℝ) - 11 * (n : ℝ) := by rw [hpq_cast]

/-- Worst-case elementary step count of Procedure 4 (`EGZ(n, a)`) over all input sequences
$a : \mathrm{Fin}(2n - 1) \to \mathbb{Z}$. -/
noncomputable def egzWorstCaseTime (n : ℕ) : ℝ :=
  sSup { c : ℝ | ∃ a : Fin (2 * n - 1) → ℤ, c = (egzTimeSteps n a : ℝ) }

theorem bddAbove_egzTimeSteps (n : ℕ) :
    BddAbove { c : ℝ | ∃ a : Fin (2 * n - 1) → ℤ, c = (egzTimeSteps n a : ℝ) } := by
  by_cases hn1 : n ≤ 1
  · exact ⟨1, by rintro c ⟨a, rfl⟩; rw [egzTimeSteps]; simp [hn1]⟩
  · exact ⟨(35 / Real.log 2) * (n : ℝ) * Real.log (n : ℝ) - 11 * (n : ℝ),
      by rintro c ⟨a, rfl⟩; exact egzTimeSteps_le_mul_log_sub (by omega) a⟩

theorem egzWorstCaseTime_nonneg (n : ℕ) : 0 ≤ egzWorstCaseTime n :=
  Real.sSup_nonneg (by rintro c ⟨a, rfl⟩; exact Nat.cast_nonneg _)

theorem egzTimeSteps_le_egzWorstCaseTime (n : ℕ) (a : Fin (2 * n - 1) → ℤ) :
    (egzTimeSteps n a : ℝ) ≤ egzWorstCaseTime n :=
  le_csSup (bddAbove_egzTimeSteps n) ⟨a, rfl⟩

theorem egzWorstCaseTime_prime_le {p : ℕ} (hp : p.Prime) :
    egzWorstCaseTime p ≤
      (35 / Real.log 2) * (p : ℝ) * Real.log (p : ℝ) - 11 * (p : ℝ) :=
  csSup_le ⟨_, fun _ ↦ 0, rfl⟩ (by rintro c ⟨a, rfl⟩; exact egzTimeSteps_prime_le_mul_log_sub hp a)

theorem egzWorstCaseTime_composite_le {n : ℕ} (hn2 : 2 ≤ n) (hnp : ¬n.Prime) :
    let p := n.minFac
    let q := n / p
    egzWorstCaseTime n ≤
      (2 * (q : ℝ) - 1) * egzWorstCaseTime p + egzWorstCaseTime q + 11 * ((p : ℝ) * (q : ℝ)) := by
  intro p q
  exact csSup_le ⟨_, fun _ ↦ 0, rfl⟩ (by
    rintro c ⟨a, rfl⟩
    exact egzTimeSteps_composite_bound hn2 hnp (egzWorstCaseTime_nonneg p)
      (egzTimeSteps_le_egzWorstCaseTime p) (egzTimeSteps_le_egzWorstCaseTime q) a)

/-- **Theorem 5 (Closed-Form Upper Bound on Worst-Case Running Time)** (`egz.tex`, lines 403–418):
for every $n \ge 2$,
`egzWorstCaseTime n ≤ (35 / Real.log 2) * n * Real.log n - 11 * n`. -/
theorem egzWorstCaseTime_le_mul_log_sub {n : ℕ} (hn2 : 2 ≤ n) :
    egzWorstCaseTime n ≤
      (35 / Real.log 2) * (n : ℝ) * Real.log (n : ℝ) - 11 * (n : ℝ) :=
  egz_time_bound_of_recurrence egzWorstCaseTime (by positivity) (by positivity)
    (fun _ hp ↦ egzWorstCaseTime_prime_le hp)
    (fun _ hm2 hmp ↦ egzWorstCaseTime_composite_le hm2 hmp)
    n hn2

/-- **Theorem 5 (Asymptotic $\mathcal{O}(n \log n)$ Bound on `EGZ`)** (`egz.tex`, lines 403–418):
the worst-case running time `egzWorstCaseTime` of Procedure 4 (`EGZ`) is $\mathcal{O}(n \log n)$
as $n \to \infty$. -/
theorem egzWorstCaseTime_isBigO :
    egzWorstCaseTime =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (35 / Real.log 2) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
  have hnonneg : 0 ≤ egzWorstCaseTime n := egzWorstCaseTime_nonneg n
  have hle := egzWorstCaseTime_le_mul_log_sub hn2
  have hprod : 0 ≤ (n : ℝ) * Real.log (n : ℝ) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hprod]
  nlinarith

end Papers.arxiv_2208_07728
