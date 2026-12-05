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
public import CslibFrontier.Probability.KWiseIndependent
public import Papers.arxiv_2211_10137.Defs
import CslibFrontier.Probability.KWiseIndependent.TugOfWar
import CslibFrontier.Probability.KWiseIndependent.TugOfWarProduct
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.1: Bilinear AMS Sketching for the $\ell_2$ Independence Metric

This module formalizes Section 2.1 of Zhenhao Gu and Hao Zhang,
*"Identifying Correlation in Stream of Samples"* (`arXiv:2211.10137`), covering the
Indyk–McGregor bilinear AMS estimator and streaming Algorithm 1.

## Formalization Notes on Lemma 1

Section 2.1 states that for independent $4$-wise independent vectors $x, y \in \{-1, 1\}^n$ and
$v \in \mathbb{R}^{n \times n}$, the estimator $\Upsilon = (\sum_{i,j} x_i y_j v_{i,j})^2$
satisfies $\mathbb{E}[\Upsilon] = \|v\|^2$ and
$\mathrm{Var}[\Upsilon] \le 3 (\mathbb{E}[\Upsilon])^2$.
The unbiasedness claim holds verbatim (already under pairwise independence). However, the variance
constant `3` is false for $n \ge 3$: for $v = \mathbf{1}_{3 \times 3}$ we have
$\mathbb{E}[\Upsilon] = 9$ and $\mathrm{Var}[\Upsilon] = 360 > 243 = 3 (\mathbb{E}[\Upsilon])^2$
(`not_variance_bilinearAms_le_three_mul`), and for a genuine $4 \times 4$ correlation difference
matrix $\Delta = s - r$ we have $\mathrm{Var}[\Upsilon] = \frac{21}{4} (\mathbb{E}[\Upsilon])^2 >
3 (\mathbb{E}[\Upsilon])^2$ (`not_variance_bilinearAms_le_three_mul_diffMatrix`).
The exact variance formula (`variance_bilinearAms_eq`) yields the sharp repaired bound
$\mathrm{Var}[\Upsilon] \le 8 (\mathbb{E}[\Upsilon])^2$ (`variance_bilinearAms_le`), matching the
asymptotic supremum $8 - 12/n + 4/n^2$ on rank-one sign matrices.

## Main definitions

* `Papers.arxiv_2211_10137.bilinearAms`: the bilinear AMS estimator
  $\Upsilon = (\sum_{i,j} x_i y_j v_{i,j})^2$.
* `Papers.arxiv_2211_10137.SketchL2State`, `Papers.arxiv_2211_10137.sketchL2Alg`:
  one-pass streaming implementation of Algorithm 1.

## Main results

* `Papers.arxiv_2211_10137.expect_bilinearAms`: unbiasedness $\mathbb{E}[\Upsilon] = \|v\|^2$
  (, Part 1).
* `Papers.arxiv_2211_10137.variance_bilinearAms_eq`,
  `Papers.arxiv_2211_10137.variance_bilinearAms_le`: exact variance identity and sharp repaired
  variance bound $\mathrm{Var}[\Upsilon] \le 8 (\mathbb{E}[\Upsilon])^2$ (,
  Part 2 repaired).
* `Papers.arxiv_2211_10137.not_variance_bilinearAms_le_three_mul`,
  `Papers.arxiv_2211_10137.not_variance_bilinearAms_le_three_mul_diffMatrix`: disproofs of the
  literal constant `3` on a $3 \times 3$ matrix and a $4 \times 4$ difference matrix
  $\Delta = s - r$.
* `Papers.arxiv_2211_10137.run_sketchL2Alg`: exact stream invariant for Algorithm 1.
-/

public section

open Cslib.Probability Cslib.Streaming Finset Fintype
open scoped BigOperators

namespace Papers.arxiv_2211_10137

/-! ### Bilinear AMS Estimator and Moments -/

section BilinearAms

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The bilinear AMS estimator $\Upsilon = \left(\sum_{i,j} x_i y_j v_{i,j}\right)^2$ from
Section 2.1. -/
@[expose] def bilinearAms (x : α → ℝ) (y : β → ℝ) (v : α → β → ℝ) : ℝ :=
  (∑ i, ∑ j, x i * y j * v i j) ^ 2

/-- Gram Frobenius term $\|v v^\top\|_F^2 = \sum_{i,k} \left(\sum_j v_{i,j} v_{k,j}\right)^2$. -/
@[expose] def gramNormSq (v : α → β → ℝ) : ℝ :=
  ∑ i, ∑ k, (∑ j, v i j * v k j) ^ 2

/-- Sum of squared row squared-norms $\sum_i \left(\sum_j v_{i,j}^2\right)^2$. -/
@[expose] def rowSqNormSq (v : α → β → ℝ) : ℝ :=
  ∑ i, (∑ j, (v i j) ^ 2) ^ 2

/-- Sum of squared column squared-norms $\sum_j \left(\sum_i v_{i,j}^2\right)^2$. -/
@[expose] def colSqNormSq (v : α → β → ℝ) : ℝ :=
  ∑ j, (∑ i, (v i j) ^ 2) ^ 2

/-- Fourth-power entry sum $\sum_{i,j} v_{i,j}^4$. -/
@[expose] def entryFourthSum (v : α → β → ℝ) : ℝ :=
  ∑ i, ∑ j, (v i j) ^ 4

theorem gramNormSq_le_l2DiffSq_sq (v : α → β → ℝ) :
    gramNormSq v ≤ (l2DiffSq v) ^ 2 := by
  have hcs : ∀ i k : α,
      (∑ j : β, v i j * v k j) ^ 2 ≤ (∑ j : β, (v i j) ^ 2) * (∑ j : β, (v k j) ^ 2) :=
    fun i k ↦ sum_mul_sq_le_sq_mul_sq univ (v i) (v k)
  calc gramNormSq v
      ≤ ∑ i, ∑ k, (∑ j, (v i j) ^ 2) * (∑ j, (v k j) ^ 2) :=
        sum_le_sum fun i _ ↦ sum_le_sum fun k _ ↦ hcs i k
    _ = (l2DiffSq v) ^ 2 := (l2DiffSq_sq_eq_sum_mul v).symm

theorem entryFourthSum_le_rowSqNormSq (v : α → β → ℝ) :
    entryFourthSum v ≤ rowSqNormSq v := by
  refine sum_le_sum fun i _ ↦ ?_
  have h := sum_sq_le_sq_sum_of_nonneg (s := (univ : Finset β))
    (f := fun j ↦ (v i j) ^ 2) (fun j _ ↦ sq_nonneg _)
  simpa only [← pow_mul] using h

theorem entryFourthSum_le_colSqNormSq (v : α → β → ℝ) :
    entryFourthSum v ≤ colSqNormSq v := by
  rw [entryFourthSum, sum_comm]
  refine sum_le_sum fun j _ ↦ ?_
  have h := sum_sq_le_sq_sum_of_nonneg (s := (univ : Finset α))
    (f := fun i ↦ (v i j) ^ 2) (fun i _ ↦ sq_nonneg _)
  simpa only [← pow_mul] using h

section HashMoments

variable {ι₁ ι₂ Y₁ Y₂ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype Y₁] [Fintype Y₂]
  [DecidableEq Y₁] [DecidableEq Y₂]

private theorem expect_prod_swap {A B : Type*} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    𝔼 p : A × B, f p = 𝔼 b : B, 𝔼 a : A, f (a, b) := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod,
    Nat.cast_mul, ← Finset.sum_div, div_div]
  rw [Finset.sum_comm]

/-- **Lemma 1 (, Part 1 — unbiasedness)**: For independent pairwise
(in particular $4$-wise) independent uniform $\{-1, 1\}$ vectors $x, y$,
$\mathbb{E}[\Upsilon] = \|v\|^2$. -/
theorem expect_bilinearAms {h₁ : ι₁ → α → Y₁} {h₂ : ι₂ → β → Y₂}
    {ε₁ : Y₁ → ℝ} {ε₂ : Y₂ → ℝ}
    (hh₁ : IsKWiseIndependentHash 2 h₁) (hh₂ : IsKWiseIndependentHash 2 h₂)
    (hε₁ : ∀ y, ε₁ y ^ 2 = 1) (hε₁₀ : 𝔼 y, ε₁ y = 0)
    (hε₂ : ∀ y, ε₂ y ^ 2 = 1) (hε₂₀ : 𝔼 y, ε₂ y = 0)
    (v : α → β → ℝ) :
    𝔼 p : ι₁ × ι₂, bilinearAms (fun i ↦ ε₁ (h₁ p.1 i)) (fun j ↦ ε₂ (h₂ p.2 j)) v =
      l2DiffSq v := by
  rw [expect_prod_swap]
  have hinner : ∀ p₂ : ι₂,
      𝔼 p₁ : ι₁, bilinearAms (fun i ↦ ε₁ (h₁ p₁ i)) (fun j ↦ ε₂ (h₂ p₂ j)) v =
        ∑ i, (∑ j, v i j * ε₂ (h₂ p₂ j)) ^ 2 := by
    intro p₂
    have hre : ∀ p₁ : ι₁,
        bilinearAms (fun i ↦ ε₁ (h₁ p₁ i)) (fun j ↦ ε₂ (h₂ p₂ j)) v =
        (∑ i, (∑ j, v i j * ε₂ (h₂ p₂ j)) * ε₁ (h₁ p₁ i)) ^ 2 := by
      intro p₁
      simp only [bilinearAms, sum_mul]
      congr 1
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
    simp_rw [hre]
    exact hh₁.expect_sq_sum_mul_sign hε₁ hε₁₀ univ (fun i ↦ ∑ j, v i j * ε₂ (h₂ p₂ j))
  simp_rw [hinner]
  rw [expect_sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  exact hh₂.expect_sq_sum_mul_sign hε₂ hε₂₀ univ (v i)

/-- Exact fourth moment of the bilinear AMS estimator under independent $4$-wise independent
uniform $\{-1, 1\}$ vectors:
$\mathbb{E}[\Upsilon^2] = 3\|v\|_F^4 + 6\|v v^\top\|_F^2 - 6 R - 6 C + 4 Q$. -/
theorem expect_bilinearAms_sq {h₁ : ι₁ → α → Y₁} {h₂ : ι₂ → β → Y₂}
    {ε₁ : Y₁ → ℝ} {ε₂ : Y₂ → ℝ}
    (hh₁ : IsKWiseIndependentHash 4 h₁) (hh₂ : IsKWiseIndependentHash 4 h₂)
    (hε₁ : ∀ y, ε₁ y ^ 2 = 1) (hε₁₀ : 𝔼 y, ε₁ y = 0)
    (hε₂ : ∀ y, ε₂ y ^ 2 = 1) (hε₂₀ : 𝔼 y, ε₂ y = 0)
    (v : α → β → ℝ) :
    𝔼 p : ι₁ × ι₂, (bilinearAms (fun i ↦ ε₁ (h₁ p.1 i)) (fun j ↦ ε₂ (h₂ p.2 j)) v) ^ 2 =
      3 * (l2DiffSq v) ^ 2 + 6 * gramNormSq v -
        6 * rowSqNormSq v - 6 * colSqNormSq v + 4 * entryFourthSum v := by
  have hι₂ := hh₂.nonempty
  rw [expect_prod_swap]
  have hinner : ∀ p₂ : ι₂,
      𝔼 p₁ : ι₁, (bilinearAms (fun i ↦ ε₁ (h₁ p₁ i)) (fun j ↦ ε₂ (h₂ p₂ j)) v) ^ 2 =
        3 * (∑ i, (∑ j, v i j * ε₂ (h₂ p₂ j)) ^ 2) ^ 2 -
          2 * ∑ i, (∑ j, v i j * ε₂ (h₂ p₂ j)) ^ 4 := by
    intro p₂
    have hre : ∀ p₁ : ι₁,
        (bilinearAms (fun i ↦ ε₁ (h₁ p₁ i)) (fun j ↦ ε₂ (h₂ p₂ j)) v) ^ 2 =
        (∑ i, (∑ j, v i j * ε₂ (h₂ p₂ j)) * ε₁ (h₁ p₁ i)) ^ 4 := by
      intro p₁
      simp only [bilinearAms, ← pow_mul, sum_mul]
      congr 1
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
    simp_rw [hre]
    exact hh₁.expect_sum_mul_sign_pow_four hε₁ hε₁₀ univ (fun i ↦ ∑ j, v i j * ε₂ (h₂ p₂ j))
  simp_rw [hinner]
  rw [expect_sub_distrib, ← mul_expect, ← mul_expect]
  have hpair : ∀ i k : α,
      𝔼 p₂ : ι₂, (∑ j, v i j * ε₂ (h₂ p₂ j)) ^ 2 * (∑ j, v k j * ε₂ (h₂ p₂ j)) ^ 2 =
        (∑ j, (v i j) ^ 2) * (∑ j, (v k j) ^ 2) + 2 * (∑ j, v i j * v k j) ^ 2 -
          2 * ∑ j, (v i j) ^ 2 * (v k j) ^ 2 := by
    intro i k
    have hvar := hh₂.expect_sq_sum_mul_sign_mul_sum_mul_sign_sub hε₂ hε₂₀ univ (v i) (v k)
    have hmean := (hh₂.mono (by norm_num : 2 ≤ 4)).expect_sum_mul_sign_mul_sum_mul_sign
      hε₂ hε₂₀ univ (v i) (v k)
    have hid : ∀ p₂ : ι₂,
        (∑ j, v i j * ε₂ (h₂ p₂ j)) ^ 2 * (∑ j, v k j * ε₂ (h₂ p₂ j)) ^ 2 =
        ((∑ j, v i j * ε₂ (h₂ p₂ j)) * (∑ j, v k j * ε₂ (h₂ p₂ j)) - ∑ j, v i j * v k j) ^ 2 +
          2 * (∑ j, v i j * v k j) *
            ((∑ j, v i j * ε₂ (h₂ p₂ j)) * (∑ j, v k j * ε₂ (h₂ p₂ j))) -
          (∑ j, v i j * v k j) ^ 2 := fun _ ↦ by ring
    simp_rw [hid]
    rw [expect_sub_distrib, expect_add_distrib, ← mul_expect, Fintype.expect_const, hvar, hmean]
    ring
  have hterm1 :
      𝔼 p₂ : ι₂, (∑ i, (∑ j, v i j * ε₂ (h₂ p₂ j)) ^ 2) ^ 2 =
        (l2DiffSq v) ^ 2 + 2 * gramNormSq v - 2 * colSqNormSq v := by
    have hsq : ∀ p₂ : ι₂,
        (∑ i, (∑ j, v i j * ε₂ (h₂ p₂ j)) ^ 2) ^ 2 =
        ∑ i, ∑ k, (∑ j, v i j * ε₂ (h₂ p₂ j)) ^ 2 * (∑ j, v k j * ε₂ (h₂ p₂ j)) ^ 2 :=
      fun _ ↦ by rw [sq, Fintype.sum_mul_sum]
    simp_rw [hsq]
    rw [expect_sum_comm]
    have hinner2 : ∀ i : α,
        𝔼 p₂ : ι₂, ∑ k, (∑ j, v i j * ε₂ (h₂ p₂ j)) ^ 2 * (∑ j, v k j * ε₂ (h₂ p₂ j)) ^ 2 =
        ∑ k, ((∑ j, (v i j) ^ 2) * (∑ j, (v k j) ^ 2) + 2 * (∑ j, v i j * v k j) ^ 2 -
          2 * ∑ j, (v i j) ^ 2 * (v k j) ^ 2) := by
      intro i
      rw [expect_sum_comm]
      exact sum_congr rfl fun k _ ↦ hpair i k
    simp_rw [hinner2, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    have hnorm : ∑ x, (∑ j, (v x j) ^ 2) * ∑ i, ∑ j, (v i j) ^ 2 = (l2DiffSq v) ^ 2 := by
      rw [← sum_mul, ← sq]
      rfl
    have hcol : ∑ i, ∑ k, ∑ j, (v i j) ^ 2 * (v k j) ^ 2 = colSqNormSq v := by
      calc ∑ i, ∑ k, ∑ j, (v i j) ^ 2 * (v k j) ^ 2
          = ∑ i, ∑ j, ∑ k, (v i j) ^ 2 * (v k j) ^ 2 := sum_congr rfl fun _ _ ↦ sum_comm
        _ = ∑ j, ∑ i, ∑ k, (v i j) ^ 2 * (v k j) ^ 2 := sum_comm
        _ = ∑ j, (∑ i, (v i j) ^ 2) ^ 2 :=
            sum_congr rfl fun j _ ↦ by rw [sq, Fintype.sum_mul_sum]
    rw [hnorm, hcol]
    rfl
  have hterm2 :
      𝔼 p₂ : ι₂, ∑ i, (∑ j, v i j * ε₂ (h₂ p₂ j)) ^ 4 =
        3 * rowSqNormSq v - 2 * entryFourthSum v := by
    rw [expect_sum_comm]
    simp_rw [hh₂.expect_sum_mul_sign_pow_four hε₂ hε₂₀ univ, sum_sub_distrib, ← mul_sum]
    rfl
  rw [hterm1, hterm2]
  ring

/-- Exact variance of the bilinear AMS estimator under independent $4$-wise independent uniform
$\{-1, 1\}$ vectors:
$\mathrm{Var}[\Upsilon] = 2\|v\|_F^4 + 6\|v v^\top\|_F^2 - 6 R - 6 C + 4 Q$. -/
theorem variance_bilinearAms_eq {h₁ : ι₁ → α → Y₁} {h₂ : ι₂ → β → Y₂}
    {ε₁ : Y₁ → ℝ} {ε₂ : Y₂ → ℝ}
    (hh₁ : IsKWiseIndependentHash 4 h₁) (hh₂ : IsKWiseIndependentHash 4 h₂)
    (hε₁ : ∀ y, ε₁ y ^ 2 = 1) (hε₁₀ : 𝔼 y, ε₁ y = 0)
    (hε₂ : ∀ y, ε₂ y ^ 2 = 1) (hε₂₀ : 𝔼 y, ε₂ y = 0)
    (v : α → β → ℝ) :
    𝔼 p : ι₁ × ι₂,
        (bilinearAms (fun i ↦ ε₁ (h₁ p.1 i)) (fun j ↦ ε₂ (h₂ p.2 j)) v - l2DiffSq v) ^ 2 =
      2 * (l2DiffSq v) ^ 2 + 6 * gramNormSq v -
        6 * rowSqNormSq v - 6 * colSqNormSq v + 4 * entryFourthSum v := by
  have : Nonempty (ι₁ × ι₂) := ⟨(Classical.choice hh₁.nonempty, Classical.choice hh₂.nonempty)⟩
  have hmean := expect_bilinearAms (hh₁.mono (by norm_num : 2 ≤ 4))
    (hh₂.mono (by norm_num : 2 ≤ 4)) hε₁ hε₁₀ hε₂ hε₂₀ v
  have hsq := expect_bilinearAms_sq hh₁ hh₂ hε₁ hε₁₀ hε₂ hε₂₀ v
  have hexp : ∀ p : ι₁ × ι₂,
      (bilinearAms (fun i ↦ ε₁ (h₁ p.1 i)) (fun j ↦ ε₂ (h₂ p.2 j)) v - l2DiffSq v) ^ 2 =
      (bilinearAms (fun i ↦ ε₁ (h₁ p.1 i)) (fun j ↦ ε₂ (h₂ p.2 j)) v) ^ 2 -
        2 * l2DiffSq v * bilinearAms (fun i ↦ ε₁ (h₁ p.1 i)) (fun j ↦ ε₂ (h₂ p.2 j)) v +
        (l2DiffSq v) ^ 2 := fun _ ↦ by ring
  simp_rw [hexp]
  rw [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const, hsq, hmean]
  ring

/-- **Repaired Lemma 1 (, Part 2 — sharp variance bound)**:
Under independent $4$-wise independent uniform $\{-1, 1\}$ vectors $x, y$,
$\mathrm{Var}[\Upsilon] \le 8 (\mathbb{E}[\Upsilon])^2$. -/
theorem variance_bilinearAms_le {h₁ : ι₁ → α → Y₁} {h₂ : ι₂ → β → Y₂}
    {ε₁ : Y₁ → ℝ} {ε₂ : Y₂ → ℝ}
    (hh₁ : IsKWiseIndependentHash 4 h₁) (hh₂ : IsKWiseIndependentHash 4 h₂)
    (hε₁ : ∀ y, ε₁ y ^ 2 = 1) (hε₁₀ : 𝔼 y, ε₁ y = 0)
    (hε₂ : ∀ y, ε₂ y ^ 2 = 1) (hε₂₀ : 𝔼 y, ε₂ y = 0)
    (v : α → β → ℝ) :
    𝔼 p : ι₁ × ι₂,
        (bilinearAms (fun i ↦ ε₁ (h₁ p.1 i)) (fun j ↦ ε₂ (h₂ p.2 j)) v - l2DiffSq v) ^ 2 ≤
      8 * (l2DiffSq v) ^ 2 := by
  rw [variance_bilinearAms_eq hh₁ hh₂ hε₁ hε₁₀ hε₂ hε₂₀ v]
  have hG := gramNormSq_le_l2DiffSq_sq v
  have hR := entryFourthSum_le_rowSqNormSq v
  have hC := entryFourthSum_le_colSqNormSq v
  have hQ : 0 ≤ entryFourthSum v :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity
  linarith

end HashMoments

/-! ### Counterexamples to the Literal Constant `3` in Lemma 1 -/

/-- Sign decoding map `Bool → {-1, 1}`. -/
@[expose] def boolSign (b : Bool) : ℝ :=
  if b then 1 else -1

private theorem boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by
  cases b <;> norm_num [boolSign]

private theorem expect_boolSign : 𝔼 b : Bool, boolSign b = 0 := by
  rw [Fintype.expect_eq_sum_div_card]
  norm_num [boolSign]

/-- **Disproof of the literal variance constant `3` in Lemma 1**:
For $n = 3$, uniform i.i.d. (hence $4$-wise independent) vectors $x, y \in \{-1, 1\}^3$, and
the all-ones matrix $v_{i,j} = 1$, we have $\mathbb{E}[\Upsilon] = 9$ and
$\mathrm{Var}[\Upsilon] = 360 > 243 = 3 (\mathbb{E}[\Upsilon])^2$. -/
theorem not_variance_bilinearAms_le_three_mul :
    let v : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1
    let μ := l2DiffSq v
    ¬ (𝔼 p : (Fin 3 → Bool) × (Fin 3 → Bool),
        (bilinearAms (fun i ↦ boolSign (p.1 i)) (fun j ↦ boolSign (p.2 j)) v - μ) ^ 2 ≤
      3 * μ ^ 2) := by
  intro v μ hle
  have hh := isKWiseIndependentHash_id (X := Fin 3) (Y := Bool) 4
  have hvar := variance_bilinearAms_eq hh hh boolSign_sq expect_boolSign
    boolSign_sq expect_boolSign v
  change 𝔼 p : (Fin 3 → Bool) × (Fin 3 → Bool),
      (bilinearAms (fun i ↦ boolSign (p.1 i)) (fun j ↦ boolSign (p.2 j)) v - l2DiffSq v) ^ 2 = _
    at hvar
  have hμ : μ = 9 := by
    change l2DiffSq v = 9
    rw [l2DiffSq_eq_sum_sq]
    norm_num [v]
  have hG : gramNormSq v = 81 := by norm_num [v, gramNormSq]
  have hR : rowSqNormSq v = 27 := by norm_num [v, rowSqNormSq]
  have hC : colSqNormSq v = 27 := by norm_num [v, colSqNormSq]
  have hQ : entryFourthSum v = 9 := by norm_num [v, entryFourthSum]
  have hμ' : l2DiffSq v = 9 := hμ
  rw [hvar, hμ', hG, hR, hC, hQ] at hle
  rw [hμ] at hle
  norm_num at hle

/-- **Disproof of constant `3` in Lemma 1 on a genuine difference matrix**:
There exists a valid joint probability distribution `s` on `Fin 4 × Fin 4` (`IsJointDist s`)
whose difference matrix $\Delta = s - r$ violates
$\mathrm{Var}[\Upsilon] \le 3 (\mathbb{E}[\Upsilon])^2$
(achieving $\mathrm{Var}[\Upsilon] / (\mathbb{E}[\Upsilon])^2 = 21/4 > 3$). -/
theorem not_variance_bilinearAms_le_three_mul_diffMatrix :
    ∃ s : Fin 4 → Fin 4 → ℝ, IsJointDist s ∧
      let Δ := diffMatrix s
      let μ := l2DiffSq Δ
      0 < μ ∧
      ¬ (𝔼 p : (Fin 4 → Bool) × (Fin 4 → Bool),
          (bilinearAms (fun i ↦ boolSign (p.1 i)) (fun j ↦ boolSign (p.2 j)) Δ - μ) ^ 2 ≤
        3 * μ ^ 2) := by
  let u : Fin 4 → ℝ := fun i ↦ if i.1 < 2 then 1 else -1
  let s : Fin 4 → Fin 4 → ℝ := fun i j ↦ (1 + u i * u j) / 16
  refine ⟨s, ?_, ?_, ?_⟩
  · constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [s, u]
    · simp only [Fin.sum_univ_four]
      norm_num [s, u]
  · rw [l2DiffSq_eq_sum_sq]
    simp only [diffMatrix_eq_sub_marginals, Fin.sum_univ_four]
    norm_num [s, u]
  · intro hle
    have hh := isKWiseIndependentHash_id (X := Fin 4) (Y := Bool) 4
    have hvar := variance_bilinearAms_eq hh hh boolSign_sq expect_boolSign
      boolSign_sq expect_boolSign (diffMatrix s)
    have hΔ : ∀ i j : Fin 4, diffMatrix s i j = u i * u j / 16 := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [diffMatrix_eq_sub_marginals, Fin.sum_univ_four, s, u] <;>
        norm_num
    have hμ : l2DiffSq (diffMatrix s) = 1 / 16 := by
      rw [l2DiffSq_eq_sum_sq]
      simp only [hΔ, Fin.sum_univ_four]
      norm_num [u]
    have hG : gramNormSq (diffMatrix s) = 1 / 256 := by
      simp only [gramNormSq, hΔ, Fin.sum_univ_four]
      norm_num [u]
    have hR : rowSqNormSq (diffMatrix s) = 1 / 1024 := by
      simp only [rowSqNormSq, hΔ, Fin.sum_univ_four]
      norm_num [u]
    have hC : colSqNormSq (diffMatrix s) = 1 / 1024 := by
      simp only [colSqNormSq, hΔ, Fin.sum_univ_four]
      norm_num [u]
    have hQ : entryFourthSum (diffMatrix s) = 1 / 4096 := by
      simp only [entryFourthSum, hΔ, Fin.sum_univ_four]
      norm_num [u]
    change 𝔼 p : (Fin 4 → Bool) × (Fin 4 → Bool),
        (bilinearAms (fun i ↦ boolSign (p.1 i)) (fun j ↦ boolSign (p.2 j)) (diffMatrix s) -
          l2DiffSq (diffMatrix s)) ^ 2 = _ at hvar
    rw [hvar, hμ, hG, hR, hC, hQ] at hle
    norm_num at hle

end BilinearAms

/-! ### Streaming Algorithm 1 -/

section SketchL2Algorithm

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Memory state `(N, t₁, t₂, t₃)` of Algorithm 1: stream length `N` and
the three running linear sketches. -/
abbrev SketchL2State : Type :=
  ℕ × ℝ × ℝ × ℝ

/-- Algorithm 1: one-pass streaming implementation of the Indyk–McGregor
bilinear AMS sketch for $\|s - r\|^2$ with fixed sign vectors `x : α → ℝ` and `y : β → ℝ`. -/
@[expose] noncomputable def sketchL2Alg (x : α → ℝ) (y : β → ℝ) :
    Algorithm SketchL2State (α × β) ℝ where
  init := (0, 0, 0, 0)
  update q p := (q.1 + 1, q.2.1 + x p.1 * y p.2, q.2.2.1 + x p.1, q.2.2.2 + y p.2)
  output q := (q.2.1 / (q.1 : ℝ) - q.2.2.1 * q.2.2.2 / (q.1 : ℝ) ^ 2) ^ 2

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
private theorem stateFrom_sketchL2Alg (x : α → ℝ) (y : β → ℝ)
    (q : SketchL2State) (stream : List (α × β)) :
    (sketchL2Alg x y).stateFrom q stream =
      (q.1 + stream.length,
        q.2.1 + (stream.map fun p ↦ x p.1 * y p.2).sum,
        q.2.2.1 + (stream.map fun p ↦ x p.1).sum,
        q.2.2.2 + (stream.map fun p ↦ y p.2).sum) := by
  induction stream generalizing q with
  | nil => simp [Algorithm.stateFrom_nil]
  | cons p tl ih =>
    rw [Algorithm.stateFrom_cons, ih]
    simp only [sketchL2Alg, List.length_cons, List.map_cons, List.sum_cons]
    refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem state_sketchL2Alg (x : α → ℝ) (y : β → ℝ) (stream : List (α × β)) :
    (sketchL2Alg x y).state stream =
      (stream.length,
        (stream.map fun p ↦ x p.1 * y p.2).sum,
        (stream.map fun p ↦ x p.1).sum,
        (stream.map fun p ↦ y p.2).sum) := by
  rw [Algorithm.state, stateFrom_sketchL2Alg]
  simp [sketchL2Alg]

/-- **Algorithm 1 stream invariant**: on every stream `stream`, the one-pass
streaming algorithm `sketchL2Alg x y` outputs the exact bilinear AMS estimator
`bilinearAms x y (empDiff stream)`. -/
theorem run_sketchL2Alg (x : α → ℝ) (y : β → ℝ) (stream : List (α × β)) :
    (sketchL2Alg x y).run stream = bilinearAms x y (empDiff stream) := by
  rw [Algorithm.run, state_sketchL2Alg]
  simp only [sketchL2Alg, bilinearAms]
  congr 1
  exact empDiff_bilinear_stream_eq x y stream

end SketchL2Algorithm

end Papers.arxiv_2211_10137
