module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenhao Gu, Hao Zhang, "Identifying
   Correlation in Stream of Samples", arXiv:2211.10137, https://arxiv.org/abs/2211.10137.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Streaming.Basic
public import CslibFrontier.Foundations.Data.Finset.Median
public import CslibFrontier.Probability.KWiseIndependent
public import CslibFrontier.Probability.KWiseIndependent.Trinomial
public import Papers.arxiv_2211_10137.CounterMatrixMoments
import CslibFrontier.Foundations.Data.Finset.Expect.Chebyshev
import CslibFrontier.Probability.MedianTrick
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: Streaming Counter Matrix Algorithm and Space-Accuracy Guarantees

This module formalizes Algorithm 3, its multi-copy median amplification,
and the main Counter Matrix Algorithm theorem (`main.tex:431-436`) of Zhenhao Gu and Hao Zhang,
*"Identifying Correlation in Stream of Samples"* (`arXiv:2211.10137`).

## Main definitions

* `Papers.arxiv_2211_10137.counterMatrixSingleAlg`: single-copy $A \times A$ streaming
  Counter Matrix algorithm.
* `Papers.arxiv_2211_10137.CounterMatrixState`,
  `Papers.arxiv_2211_10137.counterMatrixAlg`,
  `Papers.arxiv_2211_10137.counterMatrixRandom`: $2 r$-copy median Counter Matrix streaming
  algorithm and its randomized public-coin distribution.

## Main results

* `Papers.arxiv_2211_10137.run_counterMatrixSingleAlg`,
  `Papers.arxiv_2211_10137.run_counterMatrixAlg`: exact stream invariants.
* `Papers.arxiv_2211_10137.dens_counterMatrixSingle_error_le`,
  `Papers.arxiv_2211_10137.dens_counterMatrixAlg_error_le`,
  `Papers.arxiv_2211_10137.solves_counterMatrixRandom`: Chebyshev and median-trick accuracy
  guarantees.
* `Papers.arxiv_2211_10137.spaceLE_counterMatrixRandom`,
  `Papers.arxiv_2211_10137.exists_injOn_iUnion_reachable_counterMatrix`: public-coin and
  seed-inclusive bit-space bounds.
* `Papers.arxiv_2211_10137.counterMatrix_algorithm_exists`,
  `Papers.arxiv_2211_10137.counterMatrix_trinomial_exists`: main
  $\mathcal{O}(\epsilon^{-4}\log\delta^{-1})$-space $(1 \pm \epsilon, \delta)$ Counter Matrix
  theorems (`main.tex:431-433`).
* `Papers.arxiv_2211_10137.counterMatrix_nonvacuity_witness`: unconditional non-degenerate
  witness on a correlated stream.
-/

public section

open Cslib Cslib.Probability Cslib.Streaming Finset Fintype
open scoped BigOperators

namespace Papers.arxiv_2211_10137

section StreamingAlgorithm

variable {α β ι₁ ι₂ : Type*}

/-- Single-copy Counter Matrix streaming algorithm (Algorithm 3, ):
maintains an $A \times A$ counter matrix initialized to zero, increments $C_{h_1(i), h_2(j)}$
for each stream pair `(i, j)`, and outputs
$(1 - 1/A)^{-2} \sum_{x, y} (C_{x,y}/N - (\sum C_{x,\cdot})(\sum C_{\cdot,y})/N^2)^2$. -/
@[expose] noncomputable def counterMatrixSingleAlg {A : ℕ}
    (h₁ : α → Fin A) (h₂ : β → Fin A) : Algorithm (Fin A → Fin A → ℕ) (α × β) ℝ where
  init := fun _ _ ↦ 0
  update C p := fun a b ↦ C a b + if h₁ p.1 = a ∧ h₂ p.2 = b then 1 else 0
  output C :=
    let N : ℝ := ∑ a : Fin A, ∑ b : Fin A, (C a b : ℝ)
    l2DiffSq (diffMatrix fun a b ↦ (C a b : ℝ) / N) / (1 - 1 / (A : ℝ)) ^ 2

private theorem stateFrom_counterMatrixSingleAlg {A : ℕ}
    (h₁ : α → Fin A) (h₂ : β → Fin A) (C : Fin A → Fin A → ℕ) (stream : List (α × β)) :
    (counterMatrixSingleAlg h₁ h₂).stateFrom C stream =
      fun a b ↦ C a b + (stream.filter fun p ↦ decide (h₁ p.1 = a ∧ h₂ p.2 = b)).length := by
  induction stream generalizing C with
  | nil =>
    ext a b
    simp [Algorithm.stateFrom_nil]
  | cons p tl ih =>
    rw [Algorithm.stateFrom_cons, ih]
    ext a b
    simp only [counterMatrixSingleAlg, List.filter_cons]
    by_cases hp : h₁ p.1 = a ∧ h₂ p.2 = b
    · rw [ite_eq_left hp, decide_eq_true hp]
      simp only [↓reduceIte, List.length_cons]
      omega
    · rw [ite_eq_right hp, decide_eq_false hp]
      simp

theorem state_counterMatrixSingleAlg {A : ℕ}
    (h₁ : α → Fin A) (h₂ : β → Fin A) (stream : List (α × β)) :
    (counterMatrixSingleAlg h₁ h₂).state stream =
      fun a b ↦ (stream.filter fun p ↦ decide (h₁ p.1 = a ∧ h₂ p.2 = b)).length := by
  rw [Algorithm.state, stateFrom_counterMatrixSingleAlg]
  ext a b
  simp [counterMatrixSingleAlg]

private theorem filter_length_eq_sum_pairCount [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {A : ℕ}
    (h₁ : α → Fin A) (h₂ : β → Fin A) (stream : List (α × β)) (a b : Fin A) :
    (stream.filter fun p ↦ decide (h₁ p.1 = a ∧ h₂ p.2 = b)).length =
      ∑ i with h₁ i = a, ∑ j with h₂ j = b, pairCount stream i j := by
  induction stream with
  | nil => simp [pairCount_nil]
  | cons p tl ih =>
    rcases p with ⟨x, y⟩
    simp only [List.filter_cons, pairCount_cons] at ih ⊢
    have hsplit : ∀ i j,
        (pairCount tl i j + if x = i ∧ y = j then 1 else 0) =
        pairCount tl i j + (if x = i then if y = j then 1 else 0 else 0) := by
      intro i j
      by_cases hi : x = i <;> by_cases hj : y = j <;> simp [hi, hj]
    simp_rw [hsplit, sum_add_distrib]
    by_cases hxy : h₁ x = a ∧ h₂ y = b
    · rw [decide_eq_true hxy]
      simp only [↓reduceIte, List.length_cons, ih]
      have h1 : (∑ i with h₁ i = a, ∑ j with h₂ j = b,
          if x = i then if y = j then 1 else 0 else 0) = 1 := by
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single y]
          · simp
          · intro j _ hj; simp [Ne.symm hj]
          · intro h'; exact absurd (mem_filter.mpr ⟨mem_univ y, hxy.2⟩) h'
        · intro i _ hi
          refine sum_eq_zero fun j _ ↦ ?_
          simp [Ne.symm hi]
        · intro h'; exact absurd (mem_filter.mpr ⟨mem_univ x, hxy.1⟩) h'
      rw [h1]
    · rw [decide_eq_false hxy]
      simp only [Bool.false_eq_true, ↓reduceIte, ih]
      have h0 : (∑ i with h₁ i = a, ∑ j with h₂ j = b,
          if x = i then if y = j then 1 else 0 else 0) = 0 := by
        refine sum_eq_zero fun i hi ↦ sum_eq_zero fun j hj ↦ ?_
        by_cases hix : x = i
        · subst hix
          by_cases hjy : y = j
          · subst hjy
            exact absurd ⟨(mem_filter.mp hi).2, (mem_filter.mp hj).2⟩ hxy
          · simp [hjy]
        · simp [hix]
      rw [h0, add_zero]

/-- **Algorithm 3 single-copy stream invariant**: on every stream `stream`,
the single-copy Counter Matrix streaming algorithm computes
`counterMatrixEstimator h₁ h₂ (empDiff stream)`. -/
theorem run_counterMatrixSingleAlg [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : ℕ} (h₁ : α → Fin A) (h₂ : β → Fin A) (stream : List (α × β)) :
    (counterMatrixSingleAlg h₁ h₂).run stream =
      counterMatrixEstimator h₁ h₂ (empDiff stream) := by
  rw [Algorithm.run, state_counterMatrixSingleAlg]
  simp only [counterMatrixSingleAlg, counterMatrixEstimator_eq_div]
  have hC : ∀ a b : Fin A,
      ((stream.filter fun p ↦ decide (h₁ p.1 = a ∧ h₂ p.2 = b)).length : ℝ) =
        ∑ i with h₁ i = a, ∑ j with h₂ j = b, (pairCount stream i j : ℝ) := by
    intro a b
    rw [filter_length_eq_sum_pairCount, Nat.cast_sum]
    refine sum_congr rfl fun i _ ↦ Nat.cast_sum _ _
  have hN : (∑ a : Fin A, ∑ b : Fin A,
      ((stream.filter fun p ↦ decide (h₁ p.1 = a ∧ h₂ p.2 = b)).length : ℝ)) =
      (stream.length : ℝ) := by
    simp_rw [hC]
    have hfib : (∑ a : Fin A, ∑ b : Fin A,
        ∑ i with h₁ i = a, ∑ j with h₂ j = b, (pairCount stream i j : ℝ)) =
        ∑ i : α, ∑ j : β, (pairCount stream i j : ℝ) := by
      have hswap : ∀ a : Fin A,
          (∑ b : Fin A, ∑ i with h₁ i = a, ∑ j with h₂ j = b, (pairCount stream i j : ℝ)) =
          ∑ i with h₁ i = a, ∑ b : Fin A, ∑ j with h₂ j = b, (pairCount stream i j : ℝ) :=
        fun _ ↦ sum_comm
      simp_rw [hswap]
      have hinner : ∀ i : α,
          (∑ b : Fin A, ∑ j with h₂ j = b, (pairCount stream i j : ℝ)) =
          ∑ j : β, (pairCount stream i j : ℝ) := fun i ↦
        sum_fiberwise_of_maps_to (g := h₂) (fun _ _ ↦ mem_univ _) _
      simp_rw [hinner]
      exact sum_fiberwise_of_maps_to (g := h₁) (fun _ _ ↦ mem_univ _) _
    rw [hfib]
    exact_mod_cast sum_pairCount stream
  have hcomp :
      (fun a b : Fin A ↦
        ((stream.filter fun p ↦ decide (h₁ p.1 = a ∧ h₂ p.2 = b)).length : ℝ) /
          (∑ a' : Fin A, ∑ b' : Fin A,
            ((stream.filter fun p ↦ decide (h₁ p.1 = a' ∧ h₂ p.2 = b')).length : ℝ))) =
      compressMatrix h₁ h₂ (empJoint stream) := by
    ext a b
    rw [hN, hC, compressMatrix_empJoint_eq_div]
  rw [hcomp, diffMatrix_compressMatrix]
  rfl

/-- Memory state of the $2 r$-copy median Counter Matrix streaming algorithm:
the $2 r$ seed pairs and $2 r$ counter matrices of size $A \times A$. -/
abbrev CounterMatrixState (ι₁ ι₂ : Type*) (r A : ℕ) : Type _ :=
  (Fin (2 * r) → ι₁ × ι₂) × (Fin (2 * r) → Fin A → Fin A → ℕ)

/-- The $2 r$-copy median Counter Matrix streaming algorithm (Section 4, Algorithm 3 + median
amplification): maintains $2 r$ independent $A \times A$ counter matrices and outputs the median
of their rescaled squared $\ell_2$ estimators. Seeds reside in initial memory so `update` and
`output` do not depend on the seed parameter `ω`. -/
@[expose] noncomputable def counterMatrixAlg {A : ℕ}
    (h₁ : ι₁ → α → Fin A) (h₂ : ι₂ → β → Fin A) (r : ℕ) (ω : Fin (2 * r) → ι₁ × ι₂) :
    Algorithm (CounterMatrixState ι₁ ι₂ r A) (α × β) ℝ where
  init := (ω, fun _ _ _ ↦ 0)
  update q p :=
    (q.1, fun k a b ↦
      q.2 k a b + if h₁ (q.1 k).1 p.1 = a ∧ h₂ (q.1 k).2 p.2 = b then 1 else 0)
  output q :=
    median fun k ↦
      let N : ℝ := ∑ a : Fin A, ∑ b : Fin A, (q.2 k a b : ℝ)
      l2DiffSq (diffMatrix fun a b ↦ (q.2 k a b : ℝ) / N) / (1 - 1 / (A : ℝ)) ^ 2

/-- The randomized Counter Matrix streaming algorithm with independent uniform seeds. -/
@[expose] noncomputable def counterMatrixRandom [Fintype ι₁] [Fintype ι₂]
    [Nonempty ι₁] [Nonempty ι₂] {A : ℕ}
    (h₁ : ι₁ → α → Fin A) (h₂ : ι₂ → β → Fin A) (r : ℕ) :
    Randomized (CounterMatrixState ι₁ ι₂ r A) (α × β) ℝ :=
  (PMF.uniformOfFintype (Fin (2 * r) → ι₁ × ι₂)).map (counterMatrixAlg h₁ h₂ r)

private theorem stateFrom_counterMatrixAlg {A : ℕ}
    (h₁ : ι₁ → α → Fin A) (h₂ : ι₂ → β → Fin A) (r : ℕ) (ω : Fin (2 * r) → ι₁ × ι₂)
    (q : CounterMatrixState ι₁ ι₂ r A) (stream : List (α × β)) :
    (counterMatrixAlg h₁ h₂ r ω).stateFrom q stream =
      (q.1, fun k ↦
        (counterMatrixSingleAlg (h₁ (q.1 k).1) (h₂ (q.1 k).2)).stateFrom (q.2 k) stream) := by
  induction stream generalizing q with
  | nil => simp [Algorithm.stateFrom_nil]
  | cons p tl ih =>
    rw [Algorithm.stateFrom_cons, ih]
    rfl

theorem state_counterMatrixAlg {A : ℕ}
    (h₁ : ι₁ → α → Fin A) (h₂ : ι₂ → β → Fin A) (r : ℕ) (ω : Fin (2 * r) → ι₁ × ι₂)
    (stream : List (α × β)) :
    (counterMatrixAlg h₁ h₂ r ω).state stream =
      (ω, fun k ↦ (counterMatrixSingleAlg (h₁ (ω k).1) (h₂ (ω k).2)).state stream) := by
  rw [Algorithm.state, stateFrom_counterMatrixAlg]
  rfl

/-- On every stream, `counterMatrixAlg` outputs the median of the `2 r` single-copy estimators. -/
theorem run_counterMatrixAlg [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : ℕ} (h₁ : ι₁ → α → Fin A) (h₂ : ι₂ → β → Fin A) (r : ℕ) (ω : Fin (2 * r) → ι₁ × ι₂)
    (stream : List (α × β)) :
    (counterMatrixAlg h₁ h₂ r ω).run stream =
      median fun k ↦ counterMatrixEstimator (h₁ (ω k).1) (h₂ (ω k).2) (empDiff stream) := by
  rw [Algorithm.run, state_counterMatrixAlg]
  simp only [counterMatrixAlg]
  congr 1
  ext k
  exact run_counterMatrixSingleAlg (h₁ (ω k).1) (h₂ (ω k).2) stream

/-- Single-copy Chebyshev error bound: for $A \ge 4$ with $32 \le A \epsilon^2$, a single
$A \times A$ counter matrix misses $\|\hat{\Delta}\|^2$ by more than $\epsilon \|\hat{\Delta}\|^2$
for at most $1 / 4$ (hence at most $1 / 3$) of the hash seeds. -/
theorem dens_counterMatrixSingle_error_le [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Fintype ι₁] [Fintype ι₂] {A : ℕ} (hA : 4 ≤ A)
    {h₁ : ι₁ → α → Fin A} {h₂ : ι₂ → β → Fin A}
    (hh₁ : IsKWiseIndependentHash 4 h₁) (hh₂ : IsKWiseIndependentHash 4 h₂)
    {ε : ℝ} (hε : 0 < ε) (hAε : 32 ≤ (A : ℝ) * ε ^ 2) (stream : List (α × β)) :
    (dens {q : ι₁ × ι₂ |
      ε * l2DiffSq (empDiff stream) <
        |counterMatrixEstimator (h₁ q.1) (h₂ q.2) (empDiff stream) -
          l2DiffSq (empDiff stream)|} : ℝ) ≤ 1 / 4 := by
  classical
  rcases eq_or_lt_of_le (l2DiffSq_nonneg (empDiff stream)) with h0 | hpos
  · have hzero : ∀ i j, empDiff stream i j = 0 := (l2DiffSq_eq_zero_iff _).mp h0.symm
    have hcomp0 : ∀ q : ι₁ × ι₂,
        counterMatrixEstimator (h₁ q.1) (h₂ q.2) (empDiff stream) = 0 :=
      fun q ↦ counterMatrixEstimator_eq_zero_of_eq_zero (h₁ q.1) (h₂ q.2) hzero
    simp only [hcomp0, ← h0, mul_zero, sub_self, abs_zero, lt_self_iff_false, filter_false,
      dens_empty, NNRat.cast_zero]
    norm_num
  · have hne : stream ≠ [] := by
      rintro rfl
      have : l2DiffSq (empDiff ([] : List (α × β))) = 0 := by
        simp [empDiff_nil]
      linarith
    have ht : 0 < ε * l2DiffSq (empDiff stream) := mul_pos hε hpos
    have hcheb := Fintype.dens_lt_abs_le_expect_sq_div_sq
      (fun q : ι₁ × ι₂ ↦
        counterMatrixEstimator (h₁ q.1) (h₂ q.2) (empDiff stream) - l2DiffSq (empDiff stream)) ht
    refine hcheb.trans ?_
    have hvar := variance_counterMatrixEstimator_le_eight_div hA hh₁ hh₂
      (hasZeroMarginals_empDiff hne)
    have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
    calc (𝔼 q : ι₁ × ι₂,
            (counterMatrixEstimator (h₁ q.1) (h₂ q.2) (empDiff stream) -
              l2DiffSq (empDiff stream)) ^ 2) / (ε * l2DiffSq (empDiff stream)) ^ 2
        ≤ (8 * (l2DiffSq (empDiff stream)) ^ 2 / (A : ℝ)) /
            (ε * l2DiffSq (empDiff stream)) ^ 2 :=
          div_le_div_of_nonneg_right hvar (sq_nonneg _)
      _ = 8 / ((A : ℝ) * ε ^ 2) := by
          field_simp [hpos.ne', hε.ne', hApos.ne']
      _ ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
          linarith

/-- Multi-copy median amplification bound: with $A \ge 4$ and $32 \le A \epsilon^2$, the $2 r$-copy
Counter Matrix algorithm misses $\|\hat{\Delta}\|^2$ by more than $\epsilon \|\hat{\Delta}\|^2$
for at most an $(8 / 9)^r$ fraction of the seeds. -/
theorem dens_counterMatrixAlg_error_le [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Fintype ι₁] [Fintype ι₂] {A : ℕ} (hA : 4 ≤ A)
    {h₁ : ι₁ → α → Fin A} {h₂ : ι₂ → β → Fin A}
    (hh₁ : IsKWiseIndependentHash 4 h₁) (hh₂ : IsKWiseIndependentHash 4 h₂)
    {ε : ℝ} (hε : 0 < ε) (hAε : 32 ≤ (A : ℝ) * ε ^ 2) (r : ℕ) (stream : List (α × β)) :
    (dens {ω : Fin (2 * r) → ι₁ × ι₂ |
      ε * l2DiffSq (empDiff stream) <
        |(counterMatrixAlg h₁ h₂ r ω).run stream - l2DiffSq (empDiff stream)|} : ℝ) ≤
      (8 / 9 : ℝ) ^ r := by
  classical
  have : Nonempty (ι₁ × ι₂) := ⟨(Classical.choice hh₁.nonempty, Classical.choice hh₂.nonempty)⟩
  simp_rw [run_counterMatrixAlg]
  have hsingle : (dens {q : ι₁ × ι₂ |
      ε * l2DiffSq (empDiff stream) <
        |counterMatrixEstimator (h₁ q.1) (h₂ q.2) (empDiff stream) -
          l2DiffSq (empDiff stream)|} : ℝ) ≤ 1 / 3 :=
    (dens_counterMatrixSingle_error_le hA hh₁ hh₂ hε hAε stream).trans (by norm_num)
  exact dens_abs_median_sub_gt_le
    (fun q : ι₁ × ι₂ ↦ counterMatrixEstimator (h₁ q.1) (h₂ q.2) (empDiff stream)) hsingle r

/-- Randomized accuracy theorem for `counterMatrixRandom`: with $A \ge 4$, $32 \le A \epsilon^2$,
and $(8 / 9)^r \le \delta$, `counterMatrixRandom` computes a $(1 \pm \epsilon)$-approximation
of $\|\hat{\Delta}\|^2$ with error probability at most $\delta$ on every stream. -/
theorem solves_counterMatrixRandom [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Fintype ι₁] [Fintype ι₂] [Nonempty ι₁] [Nonempty ι₂] {A : ℕ} (hA : 4 ≤ A)
    {h₁ : ι₁ → α → Fin A} {h₂ : ι₂ → β → Fin A}
    (hh₁ : IsKWiseIndependentHash 4 h₁) (hh₂ : IsKWiseIndependentHash 4 h₂)
    {ε δ : ℝ} (hε : 0 < ε) (hAε : 32 ≤ (A : ℝ) * ε ^ 2) {r : ℕ}
    (hδ : (8 / 9 : ℝ) ^ r ≤ δ) (m : ℕ) :
    (counterMatrixRandom h₁ h₂ r).Solves δ
      (fun s Y ↦ |Y - l2DiffSq (empDiff s)| ≤ ε * l2DiffSq (empDiff s)) m := by
  classical
  intro s _
  rw [counterMatrixRandom, Randomized.errorProb_map_uniformOfFintype]
  simp only [not_le]
  exact (dens_counterMatrixAlg_error_le hA hh₁ hh₂ hε hAε r s).trans hδ

/-- On streams of length at most `m`, every entry of every counter matrix lies in `[0, m]`. -/
theorem mem_Icc_state_counterMatrixAlg_snd {A : ℕ}
    (h₁ : ι₁ → α → Fin A) (h₂ : ι₂ → β → Fin A) (r : ℕ) (ω : Fin (2 * r) → ι₁ × ι₂)
    {m : ℕ} {stream : List (α × β)} (hs : stream.length ≤ m)
    (k : Fin (2 * r)) (a b : Fin A) :
    ((counterMatrixAlg h₁ h₂ r ω).state stream).2 k a b ∈ Icc 0 m := by
  rw [state_counterMatrixAlg]
  dsimp only
  rw [state_counterMatrixSingleAlg, mem_Icc]
  exact ⟨Nat.zero_le _, (List.length_filter_le _ _).trans hs⟩

/-- **Public-coin memory bound for `counterMatrixRandom`**: every algorithm in the support uses
at most `b` bits on streams of length at most `m` whenever $(m + 1)^{2 r A^2} \le 2^b$. -/
theorem spaceLE_counterMatrixRandom [Fintype ι₁] [Fintype ι₂] [Nonempty ι₁] [Nonempty ι₂]
    {A : ℕ} (h₁ : ι₁ → α → Fin A) (h₂ : ι₂ → β → Fin A) (r m b : ℕ)
    (hb : (m + 1) ^ (2 * r * A ^ 2) ≤ 2 ^ b) :
    (counterMatrixRandom h₁ h₂ r).SpaceLE m b := by
  classical
  intro alg halg
  rw [counterMatrixRandom, PMF.support_map] at halg
  obtain ⟨ω, -, rfl⟩ := halg
  let T : Finset (CounterMatrixState ι₁ ι₂ r A) :=
    {ω} ×ˢ Fintype.piFinset fun _ : Fin (2 * r) ↦
      Fintype.piFinset fun _ : Fin A ↦ Fintype.piFinset fun _ : Fin A ↦ Icc 0 m
  refine Algorithm.spaceLE_of_subset_finset (T := T) ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    simp only [T, mem_coe, mem_product, mem_singleton, Fintype.mem_piFinset]
    exact ⟨by simp [state_counterMatrixAlg],
      fun k a b ↦ mem_Icc_state_counterMatrixAlg_snd h₁ h₂ r ω hs k a b⟩
  · have hcard : T.card = (m + 1) ^ (2 * r * A ^ 2) := by
      simp only [T, card_product, card_singleton, one_mul, Fintype.card_piFinset,
        Nat.card_Icc, tsub_zero, prod_const, card_univ, Fintype.card_fin, ← pow_mul]
      congr 1
      ring
    rw [hcard]
    exact hb

/-- **Seed-inclusive memory bound for `counterMatrixAlg`**: the union of states reachable across
all seeds admits a single `b`-bit injective encoding whenever
$(|\iota_1| \cdot |\iota_2| \cdot (m + 1)^{A^2})^{2 r} \le 2^b$. -/
theorem exists_injOn_iUnion_reachable_counterMatrix [Fintype ι₁] [Fintype ι₂]
    {A : ℕ} (h₁ : ι₁ → α → Fin A) (h₂ : ι₂ → β → Fin A) (r m b : ℕ)
    (hb : (Fintype.card ι₁ * Fintype.card ι₂ * (m + 1) ^ (A ^ 2)) ^ (2 * r) ≤ 2 ^ b) :
    ∃ enc : CounterMatrixState ι₁ ι₂ r A → BitString b,
      Set.InjOn enc (⋃ ω, (counterMatrixAlg h₁ h₂ r ω).reachable m) := by
  classical
  let T : Finset (CounterMatrixState ι₁ ι₂ r A) :=
    (univ : Finset (Fin (2 * r) → ι₁ × ι₂)) ×ˢ
      Fintype.piFinset fun _ : Fin (2 * r) ↦
        Fintype.piFinset fun _ : Fin A ↦ Fintype.piFinset fun _ : Fin A ↦ Icc 0 m
  refine Algorithm.exists_injOn_of_subset_finset (T := T) ?_ ?_
  · rintro _ ⟨_, ⟨ω, rfl⟩, s, hs, rfl⟩
    simp only [T, mem_coe, mem_product, mem_univ, true_and, Fintype.mem_piFinset]
    exact fun k a b ↦ mem_Icc_state_counterMatrixAlg_snd h₁ h₂ r ω hs k a b
  · have hcard : T.card = (Fintype.card ι₁ * Fintype.card ι₂ * (m + 1) ^ (A ^ 2)) ^ (2 * r) := by
      simp only [T, card_product, card_univ, Fintype.card_pi, Fintype.card_prod,
        Fintype.card_piFinset, Nat.card_Icc, tsub_zero, prod_const, Fintype.card_fin, ← pow_mul]
      rw [← sq A, pow_mul (m + 1) (A ^ 2) (2 * r), ← mul_pow]
    rw [hcard]
    exact hb

private theorem eight_ninths_pow_le_of_ceil {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (8 / 9 : ℝ) ^ Nat.ceil (9 * Real.log (2 / δ)) ≤ δ := by
  have h2δ : (2 : ℝ) < 2 / δ := by
    rw [lt_div_iff₀ hδ0]
    linarith
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos (by linarith)
  set r : ℕ := Nat.ceil (9 * Real.log (2 / δ))
  have hr : 9 * Real.log (2 / δ) ≤ (r : ℝ) := Nat.le_ceil _
  have hexp9 : Real.exp 1 < (9 / 8 : ℝ) ^ 9 := by
    have h1 := Real.exp_one_lt_d9
    linarith [show (2.7182818286 : ℝ) < (9 / 8 : ℝ) ^ 9 by norm_num]
  have hlog98 : (1 : ℝ) / 9 < Real.log (9 / 8) := by
    have h1 : (1 : ℝ) < Real.log ((9 / 8 : ℝ) ^ 9) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hexp9
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hlog_neg : Real.log (8 / 9 : ℝ) = -Real.log (9 / 8) := by
    rw [← Real.log_inv]
    norm_num
  have hexp_le : (8 / 9 : ℝ) ^ r ≤ Real.exp (-Real.log (2 / δ)) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 8 / 9), ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    rw [hlog_neg]
    nlinarith
  have htarget : Real.exp (-Real.log (2 / δ)) = δ / 2 := by
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  linarith

/-- **Main Theorem (Counter Matrix Algorithm, `main.tex:431-436`)**:
For every domain size $n$, accuracy $\epsilon \in (0, 1]$, failure probability
$\delta \in (0, 1)$, and maximum stream length $m$, there exist counter matrix dimension
$A \ge 2$, repetition count $B = 2 r$ ($r \ge 1$) with total counter count
$A^2 B \le 23958 \, \epsilon^{-4} \ln(2 / \delta) = \mathcal{O}(\epsilon^{-4}\log \delta^{-1})$,
and a one-pass randomized streaming algorithm `μ` whose memory satisfies `μ.SpaceLE m b`
whenever $(m + 1)^{A^2 B} \le 2^b$ and which outputs an estimate
$\Upsilon \in [(1 - \epsilon)\|\hat{\Delta}\|^2, (1 + \epsilon)\|\hat{\Delta}\|^2]$
with probability at least $1 - \delta$ on every stream of length at most `m`. -/
theorem counterMatrix_algorithm_exists (n : ℕ) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (m : ℕ) :
    ∃ (A r : ℕ) (μ : Randomized (CounterMatrixState (Fin n → Fin A) (Fin n → Fin A) r A)
        (Fin n × Fin n) ℝ),
      2 ≤ A ∧ 1 ≤ r ∧
      ((A ^ 2 * (2 * r) : ℕ) : ℝ) ≤ 23958 * ε ^ (-4 : ℤ) * Real.log (2 / δ) ∧
      μ.Solves δ (fun s Y ↦ |Y - l2DiffSq (empDiff s)| ≤ ε * l2DiffSq (empDiff s)) m ∧
      (∀ b : ℕ, (m + 1) ^ (2 * r * A ^ 2) ≤ 2 ^ b → μ.SpaceLE m b) := by
  set A : ℕ := Nat.ceil (32 / ε ^ 2)
  set r : ℕ := Nat.ceil (9 * Real.log (2 / δ))
  have hεsq : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hεsq1 : ε ^ 2 ≤ 1 := by nlinarith
  have h32 : (32 : ℝ) ≤ 32 / ε ^ 2 := by
    rw [le_div_iff₀ hεsq]; nlinarith
  have hA_ge_real : (32 : ℝ) ≤ (A : ℝ) := h32.trans (Nat.le_ceil _)
  have hA4 : 4 ≤ A := by
    have : (4 : ℝ) ≤ (A : ℝ) := by linarith
    exact_mod_cast this
  have hA2 : 2 ≤ A := by omega
  have : Nonempty (Fin A) := ⟨⟨0, by omega⟩⟩
  have h2δ : (2 : ℝ) < 2 / δ := by rw [lt_div_iff₀ hδ0]; linarith
  have hlog2 : (1 : ℝ) / 2 < Real.log (2 / δ) := by
    have h1 : Real.log 2 < Real.log (2 / δ) := Real.log_lt_log (by norm_num) h2δ
    linarith [Real.log_two_gt_d9]
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ (r : ℝ) :=
      (by linarith : (1 : ℝ) ≤ 9 * Real.log (2 / δ)).trans (Nat.le_ceil _)
    exact_mod_cast this
  have hA_ub : (A : ℝ) ≤ 33 / ε ^ 2 := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 32 / ε ^ 2 by positivity)
    have h1 : (1 : ℝ) ≤ 1 / ε ^ 2 := by rw [le_div_iff₀ hεsq]; nlinarith
    have hsum : (32 : ℝ) / ε ^ 2 + 1 / ε ^ 2 = 33 / ε ^ 2 := by ring
    linarith
  have hr_ub : (r : ℝ) ≤ 11 * Real.log (2 / δ) := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 9 * Real.log (2 / δ) by linarith)
    linarith
  have hspace : ((A ^ 2 * (2 * r) : ℕ) : ℝ) ≤ 23958 * ε ^ (-4 : ℤ) * Real.log (2 / δ) := by
    push_cast
    have hA2_ub : (A : ℝ) ^ 2 ≤ (33 / ε ^ 2) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg A) hA_ub 2
    have hmul : (A : ℝ) ^ 2 * (2 * (r : ℝ)) ≤
        (33 / ε ^ 2) ^ 2 * (2 * (11 * Real.log (2 / δ))) := by
      gcongr
    have hz : ε ^ (-4 : ℤ) = (ε ^ 4)⁻¹ := by
      rw [zpow_neg, zpow_ofNat]
    refine hmul.trans_eq ?_
    rw [hz]
    field_simp [hε0.ne']
    ring
  have hh : IsKWiseIndependentHash 4 (id : (Fin n → Fin A) → Fin n → Fin A) :=
    isKWiseIndependentHash_id 4
  have hAε : 32 ≤ (A : ℝ) * ε ^ 2 := by
    have h1 : 32 / ε ^ 2 ≤ (A : ℝ) := Nat.le_ceil _
    rwa [div_le_iff₀ hεsq] at h1
  have hδr : (8 / 9 : ℝ) ^ r ≤ δ := eight_ninths_pow_le_of_ceil hδ0 hδ1
  exact ⟨A, r, counterMatrixRandom id id r, hA2, hr1, hspace,
    solves_counterMatrixRandom hA4 hh hh hε0 hAε hδr m,
    fun b hb ↦ spaceLE_counterMatrixRandom id id r m b hb⟩

/-- **Constructive seed-inclusive Counter Matrix Theorem** using explicit $4$-wise independent
trinomial polynomial hashes (`Cslib.Probability.trinomialPolyHash`):
rounding $A = 2^M$ to a power of two preserves the $O(\epsilon^{-4}\log\delta^{-1})$ counter
count while charging only $4 \cdot \mathrm{trinomialDeg}(n, M) = O(\log n + \log \epsilon^{-1})$
bits per hash seed. -/
theorem counterMatrix_trinomial_exists (n : ℕ) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (m : ℕ) :
    ∃ (M r : ℕ),
      let A : ℕ := 2 ^ M
      let t : ℕ := trinomialStep n M
      let h := trinomialPolyHash t 4 n M
      4 ≤ A ∧ 1 ≤ r ∧
      ((A ^ 2 * (2 * r) : ℕ) : ℝ) ≤ 95832 * ε ^ (-4 : ℤ) * Real.log (2 / δ) ∧
      (counterMatrixRandom h h r).Solves δ
        (fun s Y ↦ |Y - l2DiffSq (empDiff s)| ≤ ε * l2DiffSq (empDiff s)) m ∧
      (∀ b : ℕ,
        ((2 ^ (4 * trinomialDeg n M)) ^ 2 * (m + 1) ^ (A ^ 2)) ^ (2 * r) ≤ 2 ^ b →
        ∃ enc : CounterMatrixState (Fin 4 → Fin (2 ^ (2 * 3 ^ t)))
            (Fin 4 → Fin (2 ^ (2 * 3 ^ t))) r A → BitString b,
          Set.InjOn enc (⋃ ω, (counterMatrixAlg h h r ω).reachable m)) := by
  set M : ℕ := Nat.clog 2 (Nat.ceil (32 / ε ^ 2))
  set A : ℕ := 2 ^ M
  set t : ℕ := trinomialStep n M
  set r : ℕ := Nat.ceil (9 * Real.log (2 / δ))
  set h := trinomialPolyHash t 4 n M
  refine ⟨M, r, ?_⟩
  have hεsq : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hεsq1 : ε ^ 2 ≤ 1 := by nlinarith
  have h32 : (32 : ℝ) ≤ 32 / ε ^ 2 := by rw [le_div_iff₀ hεsq]; nlinarith
  have hc_ge : 32 ≤ Nat.ceil (32 / ε ^ 2) := by
    have : (32 : ℝ) ≤ (Nat.ceil (32 / ε ^ 2) : ℝ) := h32.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hA_ge_ceil : Nat.ceil (32 / ε ^ 2) ≤ A := Nat.le_pow_clog one_lt_two _
  have hA4 : 4 ≤ A := by omega
  have hA_lt_two : A < 2 * Nat.ceil (32 / ε ^ 2) := by
    have hMpos : 0 < M := Nat.clog_pos one_lt_two (by omega)
    have hlt : 2 ^ (M - 1) < Nat.ceil (32 / ε ^ 2) :=
      Nat.pow_pred_clog_lt_self (b := 2) (by omega)
    have hpow : 2 ^ M = 2 * 2 ^ (M - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hMpos]
    change 2 ^ M < 2 * Nat.ceil (32 / ε ^ 2)
    rw [hpow]
    omega
  have hc_ub : (Nat.ceil (32 / ε ^ 2) : ℝ) ≤ 33 / ε ^ 2 := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 32 / ε ^ 2 by positivity)
    have h1 : (1 : ℝ) ≤ 1 / ε ^ 2 := by rw [le_div_iff₀ hεsq]; nlinarith
    have hsum : (32 : ℝ) / ε ^ 2 + 1 / ε ^ 2 = 33 / ε ^ 2 := by ring
    linarith
  have hA_ub : (A : ℝ) ≤ 66 / ε ^ 2 := by
    have hlt : (A : ℝ) < 2 * (Nat.ceil (32 / ε ^ 2) : ℝ) := by exact_mod_cast hA_lt_two
    have h2 : 2 * ((33 : ℝ) / ε ^ 2) = 66 / ε ^ 2 := by ring
    linarith
  have h2δ : (2 : ℝ) < 2 / δ := by rw [lt_div_iff₀ hδ0]; linarith
  have hlog2 : (1 : ℝ) / 2 < Real.log (2 / δ) := by
    have h1 : Real.log 2 < Real.log (2 / δ) := Real.log_lt_log (by norm_num) h2δ
    linarith [Real.log_two_gt_d9]
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ (r : ℝ) :=
      (by linarith : (1 : ℝ) ≤ 9 * Real.log (2 / δ)).trans (Nat.le_ceil _)
    exact_mod_cast this
  have hr_ub : (r : ℝ) ≤ 11 * Real.log (2 / δ) := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 9 * Real.log (2 / δ) by linarith)
    linarith
  have hspace : ((A ^ 2 * (2 * r) : ℕ) : ℝ) ≤ 95832 * ε ^ (-4 : ℤ) * Real.log (2 / δ) := by
    push_cast
    have hA2_ub : (A : ℝ) ^ 2 ≤ (66 / ε ^ 2) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg A) hA_ub 2
    have hmul : (A : ℝ) ^ 2 * (2 * (r : ℝ)) ≤
        (66 / ε ^ 2) ^ 2 * (2 * (11 * Real.log (2 / δ))) := by gcongr
    have hz : ε ^ (-4 : ℤ) = (ε ^ 4)⁻¹ := by rw [zpow_neg, zpow_ofNat]
    refine hmul.trans_eq ?_
    rw [hz]
    field_simp [hε0.ne']
    ring
  have hh : IsKWiseIndependentHash 4 h :=
    isKWiseIndependentHash_trinomialPolyHash (k := 4)
      (le_two_pow_trinomialDeg n M) (le_trinomialDeg n M)
  have hAε : 32 ≤ (A : ℝ) * ε ^ 2 := by
    have h1 : 32 / ε ^ 2 ≤ (A : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hA_ge_ceil)
    rwa [div_le_iff₀ hεsq] at h1
  have hδr : (8 / 9 : ℝ) ^ r ≤ δ := eight_ninths_pow_le_of_ceil hδ0 hδ1
  refine ⟨hA4, hr1, hspace, solves_counterMatrixRandom hA4 hh hh hε0 hAε hδr m, fun b hb ↦ ?_⟩
  refine exists_injOn_iUnion_reachable_counterMatrix h h r m b ?_
  have hcard : Fintype.card (Fin 4 → Fin (2 ^ (2 * 3 ^ t))) = 2 ^ (4 * trinomialDeg n M) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]
    rfl
  rw [hcard, ← sq]
  exact hb

/-- **Joint non-vacuity witness** for the main Counter Matrix theorems: on the correlated stream
`[(0, 0), (1, 1)]` over `Fin 2 × Fin 2` ($\|\hat{\Delta}\|^2 = 1 / 4 > 0$) with
$\epsilon = 1 / 2$ and $\delta = 1 / 4$, the algorithm hypotheses are jointly inhabited and
produce a non-degenerate streaming estimator. -/
theorem counterMatrix_nonvacuity_witness :
    let stream : List (Fin 2 × Fin 2) := [(0, 0), (1, 1)]
    ∃ (A r : ℕ) (μ : Randomized (CounterMatrixState (Fin 2 → Fin A) (Fin 2 → Fin A) r A)
        (Fin 2 × Fin 2) ℝ),
      HasZeroMarginals (empDiff stream) ∧
      l2DiffSq (empDiff stream) = 1 / 4 ∧
      μ.errorProb (fun s Y ↦ |Y - l2DiffSq (empDiff s)| ≤ (1 / 2) * l2DiffSq (empDiff s))
        stream ≤ 1 / 4 := by
  intro stream
  obtain ⟨A, r, μ, -, -, -, hsolves, -⟩ := counterMatrix_algorithm_exists 2
    (ε := 1 / 2) (δ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2
  have hzero : HasZeroMarginals (empDiff stream) :=
    hasZeroMarginals_empDiff (by simp [stream])
  have hnorm : l2DiffSq (empDiff stream) = 1 / 4 := by
    rw [l2DiffSq_eq_sum_sq]
    simp only [empDiff_eq_sub_marginals, pairCount_cons, pairCount_nil, Fin.sum_univ_two, stream]
    norm_num
  exact ⟨A, r, μ, hzero, hnorm, hsolves stream (by simp [stream])⟩

end StreamingAlgorithm

end Papers.arxiv_2211_10137
