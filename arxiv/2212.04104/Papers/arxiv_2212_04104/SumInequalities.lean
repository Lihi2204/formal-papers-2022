module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiheng Wei, Linlin Zhao, Kai Cao, Jinde
   Cao, "Some useful inequalities for nabla tempered fractional calculus", arXiv:2212.04104,
   https://arxiv.org/abs/2212.04104. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04104.DifferenceInequalities
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Tempered Nabla Fractional Sum Inequalities

This module formalizes all tempered nabla fractional sum inequalities from Section 3 of
`arXiv:2212.04104v1` (`Theorem 3.12`--`Theorem 3.19` and `Corollary 4`, corresponding to
`\label{Theorem3.28}`, and
`\label{Corollary3.3.1}`), together with verified counterexamples and the sharp repaired
Minkowski inequality.

## Main declarations

* `Papers.arxiv_2212_04104.temperedGLNabla_neg_one_pos`:
  positivity of the tempered fractional sum of `1`,
  `0 < temperedGLNabla a (-α) w 1 k`, for `0 < α` and `w` same-sign nonvanishing.
* `Papers.arxiv_2212_04104.temperedGLNabla_neg_sync_ge`,
  `Papers.arxiv_2212_04104.temperedGLNabla_neg_async_le`,
  `Papers.arxiv_2212_04104.temperedGLNabla_neg_sync_ge_of_ray`,
  `Papers.arxiv_2212_04104.temperedGLNabla_neg_async_le_of_ray`:
  Chebyshev fractional sum inequalities on `discreteRay (a + 1)` and `discreteRay a`
  (`Theorem 3.12`).
* `Papers.arxiv_2212_04104.temperedGLNabla_neg_biorder_sync_ge`,
  `Papers.arxiv_2212_04104.temperedGLNabla_neg_biorder_async_le`,
  `Papers.arxiv_2212_04104.temperedGLNabla_neg_biorder_sync_ge_of_ray`,
  `Papers.arxiv_2212_04104.temperedGLNabla_neg_biorder_async_le_of_ray`:
  two-order Chebyshev fractional sum inequalities on `discreteRay (a + 1)` and `discreteRay a`
  (`Theorem 3.13`).
* `Papers.arxiv_2212_04104.temperedGLNabla_neg_prod_ge`:
  `n`-sequence Chebyshev fractional sum inequality (`Theorem 3.14`).
* `Papers.arxiv_2212_04104.temperedGLNabla_neg_bounds`,
  `Papers.arxiv_2212_04104.temperedGLNabla_neg_bounds_on_Icc`:
  prefix-local and finite-window tempered fractional sum valuation bounds (`Theorem 3.15`).
* `Papers.arxiv_2212_04104.temperedGLNabla_neg_cauchy_schwarz`:
  Cauchy--Schwarz fractional sum inequality (`Theorem 3.16`).
* `Papers.arxiv_2212_04104.temperedGLNabla_neg_jensen`:
  Jensen fractional sum inequality on convex subsets (`Theorem 3.17`).
* `Papers.arxiv_2212_04104.temperedGLNabla_neg_holder_le`,
  `Papers.arxiv_2212_04104.temperedGLNabla_neg_holder_ge`:
  Hölder fractional sum inequality for `1 < p` and reverse Hölder inequality for `0 < p < 1`
  (`Theorem 3.18`).
* `Papers.arxiv_2212_04104.temperedGLNabla_neg_minkowski_le`,
  `Papers.arxiv_2212_04104.temperedGLNabla_neg_minkowski_ge`,
  `Papers.arxiv_2212_04104.temperedGLNabla_neg_minkowski_finset_le`,
  `Papers.arxiv_2212_04104.temperedGLNabla_neg_minkowski_finset_ge`:
  sharp repaired Minkowski and `n`-sequence Minkowski fractional sum inequalities (`Theorem 3.19`
  and `Corollary 4`, `\label{Theorem3.34}` and `\label{Corollary3.3.1}`).
* `Papers.arxiv_2212_04104.not_temperedGLNabla_neg_minkowski_untempered_second_term`:
  counterexample proving that omitting `, w(k)` from the second right-hand side term in
  `\label{Eq3.196}`--`\label{Eq3.197}` makes the published inequalities false.

## Source correspondence

* `tran-l-template.tex` (`arXiv:2212.04104v1`):
  - `\label{Theorem3.28}` (`Theorem 3.12`), `\label{Eq3.166}`:
    `temperedGLNabla_neg_sync_ge`, `temperedGLNabla_neg_async_le`,
    `temperedGLNabla_neg_sync_ge_of_ray`, `temperedGLNabla_neg_async_le_of_ray`.
  - `\label{Theorem3.29}` (`Theorem 3.13`), `\label{Eq3.171}`:
    `temperedGLNabla_neg_biorder_sync_ge`, `temperedGLNabla_neg_biorder_async_le`,
    `temperedGLNabla_neg_biorder_sync_ge_of_ray`, `temperedGLNabla_neg_biorder_async_le_of_ray`.
  - `\label{Theorem3.30}` (`Theorem 3.14`), `\label{Eq3.173}`:
    `temperedGLNabla_neg_prod_ge`.
  - `\label{Theorem3.6}` (`Theorem 3.15`), `\label{Eq3.32}`:
    `temperedGLNabla_neg_bounds`, `temperedGLNabla_neg_bounds_on_Icc`.
  - `\label{Theorem3.31}` (`Theorem 3.16`), `\label{Eq3.177}`:
    `temperedGLNabla_neg_cauchy_schwarz`.
  - `\label{Theorem3.32}` (`Theorem 3.17`), `\label{Eq3.182}`:
    `temperedGLNabla_neg_jensen`.
  - `\label{Theorem3.33}` (`Theorem 3.18`), `\label{Eq3.191}`:
    `temperedGLNabla_neg_holder_le`, `temperedGLNabla_neg_holder_ge`.
  - `\label{Theorem3.34}` (`Theorem 3.19`), `\label{Eq3.197}`:
    `temperedGLNabla_neg_minkowski_le`, `temperedGLNabla_neg_minkowski_ge`,
    `not_temperedGLNabla_neg_minkowski_untempered_second_term`.
  - `\label{Corollary3.3.1}` (`Corollary 4`), `\label{Eq3.201}`:
    `temperedGLNabla_neg_minkowski_finset_le`, `temperedGLNabla_neg_minkowski_finset_ge`.

## Formalization Notes

* `\label{Theorem3.34}` (`Theorem 3.19`, `\label{Eq3.196}`--`\label{Eq3.197}`): the second
  right-hand side term omits `, w(k)` (printing `[{}_a^G ∇_k^{-α} v^p(k)]^{1/p}` instead of
  `[{}_a^G ∇_k^{-α, w(k)} v^p(k)]^{1/p}`). The untempered second term violates scale invariance
  and homogeneity; see `not_temperedGLNabla_neg_minkowski_untempered_second_term`.
-/

public section

open Finset

namespace Papers.arxiv_2212_04104

section FractionalSumKernel

/-! ### Finite-Sum Representation and Positivity of Positive-Order Tempered Fractional Sums -/

/-- Exact positive-kernel finite sum form for `temperedGLNabla a (-α) w f (a + 1 + m)` when
`0 < α`. -/
private lemma temperedGLNabla_neg_add_natCast_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a α : ℝ} {w : ℝ → ℝ} (h0 : 0 < α) (f : ℝ → E) (m : ℕ) :
    temperedGLNabla a (-α) w f (a + 1 + (m : ℝ)) =
      (w (a + 1 + (m : ℝ)))⁻¹ •
        ∑ r ∈ Finset.range (m + 1),
          (Real.risingPow ((m - r : ℕ) + 1 : ℝ) (α - 1) / Real.Gamma α) •
            (w (a + 1 + (r : ℝ)) • f (a + 1 + (r : ℝ))) := by
  have hG : Real.Gamma (-(-α)) ≠ 0 := by rw [neg_neg]; exact (Real.Gamma_pos_of_pos h0).ne'
  have hmem : a + 1 + (m : ℝ) ∈ DiscreteFractional.discreteRay (a + 1) :=
    DiscreteFractional.add_natCast_mem_discreteRay (a + 1) m
  rw [temperedGLNabla_def, glNabla_eq_raySum_risingPow hG hmem, neg_neg,
    DiscreteFractional.raySum_add_natCast (a + 1) m
      (fun j ↦ (Real.risingPow (a + 1 + (m : ℝ) - j + 1) (α - 1)) • (w j • f j)),
    Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrle : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [smul_smul, show a + 1 + (m : ℝ) - (a + 1 + (r : ℝ)) + 1 = ((m - r : ℕ) + 1 : ℝ) by
      rw [Nat.cast_sub hrle]; ring,
    inv_mul_eq_div]

private lemma sum_kernel_weight_pos {α : ℝ} (h0 : 0 < α) (m r : ℕ) (_hrm : r ≤ m) :
    0 < Real.risingPow ((m - r : ℕ) + 1 : ℝ) (α - 1) / Real.Gamma α := by
  rw [Real.risingPow_def]
  have h1 : 0 < ((m - r : ℕ) : ℝ) + 1 := by positivity
  have h2 : 0 < ((m - r : ℕ) : ℝ) + 1 + (α - 1) := by linarith
  exact div_pos (div_pos (Real.Gamma_pos_of_pos h2) (Real.Gamma_pos_of_pos h1))
    (Real.Gamma_pos_of_pos h0)

/-- Positivity of `temperedGLNabla a (-α) w 1 k` for `0 < α` and any same-sign nonvanishing
weight `w` on `discreteRay a`. -/
theorem temperedGLNabla_neg_one_pos {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j) :
    0 < temperedGLNabla a (-α) w (fun _ ↦ (1 : ℝ)) k := by
  have hw_pos : ∀ (w' : ℝ → ℝ), (∀ j ∈ DiscreteFractional.discreteRay a, 0 < w' j) →
      0 < temperedGLNabla a (-α) w' (fun _ ↦ (1 : ℝ)) k := by
    intro w' hw'
    obtain ⟨m, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hk
    rw [temperedGLNabla_neg_add_natCast_eq h0]
    simp only [smul_eq_mul, mul_one]
    have hinv : 0 < (w' (a + 1 + (m : ℝ)))⁻¹ := inv_pos.mpr (hw' _ ⟨m + 1, by push_cast; ring⟩)
    refine mul_pos hinv (Finset.sum_pos' (fun r hr ↦ ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos m),
      ?_⟩)
    · have hrle : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      exact mul_nonneg (sum_kernel_weight_pos h0 m r hrle).le
        (hw' _ ⟨r + 1, by push_cast; ring⟩).le
    · exact mul_pos (sum_kernel_weight_pos h0 m 0 (Nat.zero_le m))
        (hw' _ ⟨0 + 1, by push_cast; ring⟩)
  rcases sameSignOn_discreteRay_iff.mp ⟨hwne, hwpos⟩ with hp | hn
  · exact hw_pos w hp
  · have h := hw_pos (fun j ↦ -w j) fun j hj ↦ neg_pos.mpr (hn j hj)
    have hsc := temperedGLNabla_const_mul_weight (E := ℝ) a (-α) (c := -1) (by norm_num) w
      (fun _ ↦ (1 : ℝ)) k
    simp only [neg_one_mul] at hsc
    rw [← hsc] at h
    exact h

private lemma temperedGLNabla_neg_weight_neg {F : Type*} [AddCommGroup F] [Module ℝ F]
    (a α : ℝ) (w : ℝ → ℝ) (f : ℝ → F) (k : ℝ) :
    temperedGLNabla a (-α) (fun j ↦ -w j) f k = temperedGLNabla a (-α) w f k := by
  have hsc := temperedGLNabla_const_mul_weight (E := F) a (-α) (c := -1) (by norm_num) w f k
  simpa using hsc.symm

end FractionalSumKernel

section ChebyshevSumInequalities

/-! ### Fractional Chebyshev Sum Inequalities -/

private lemma biorder_sync_ge_pos {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a α β k : ℝ} {w : ℝ → ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay a, 0 < w j)
    {u v : ℝ → E} (hsync : IsSynchronousOn (DiscreteFractional.discreteRay (a + 1)) u v) :
    inner ℝ (temperedGLNabla a (-α) w u k) (temperedGLNabla a (-β) w v k) +
        inner ℝ (temperedGLNabla a (-β) w u k) (temperedGLNabla a (-α) w v k) ≤
      temperedGLNabla a (-α) w (fun j ↦ inner ℝ (u j) (v j)) k *
          temperedGLNabla a (-β) w (fun _ ↦ (1 : ℝ)) k +
        temperedGLNabla a (-β) w (fun j ↦ inner ℝ (u j) (v j)) k *
          temperedGLNabla a (-α) w (fun _ ↦ (1 : ℝ)) k := by
  obtain ⟨m, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hk
  let Kα : ℕ → ℝ := fun r ↦
    (Real.risingPow ((m - r : ℕ) + 1 : ℝ) (α - 1) / Real.Gamma α) * w (a + 1 + (r : ℝ))
  let Kβ : ℕ → ℝ := fun i ↦
    (Real.risingPow ((m - i : ℕ) + 1 : ℝ) (β - 1) / Real.Gamma β) * w (a + 1 + (i : ℝ))
  have hKα : ∀ r ∈ Finset.range (m + 1), 0 ≤ Kα r := fun r hr ↦
    mul_nonneg (sum_kernel_weight_pos hα m r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).le
      (hwpos _ ⟨r + 1, by push_cast; ring⟩).le
  have hKβ : ∀ i ∈ Finset.range (m + 1), 0 ≤ Kβ i := fun i hi ↦
    mul_nonneg (sum_kernel_weight_pos hβ m i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).le
      (hwpos _ ⟨i + 1, by push_cast; ring⟩).le
  let c : ℝ := (w (a + 1 + (m : ℝ)))⁻¹
  have hc : 0 < c := inv_pos.mpr (hwpos _ ⟨m + 1, by push_cast; ring⟩)
  have hdouble :
      0 ≤ ∑ r ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m + 1),
        (Kα r * Kβ i) * inner ℝ (u (a + 1 + (r : ℝ)) - u (a + 1 + (i : ℝ)))
          (v (a + 1 + (r : ℝ)) - v (a + 1 + (i : ℝ))) := by
    refine Finset.sum_nonneg fun r hr ↦ Finset.sum_nonneg fun i hi ↦ ?_
    refine mul_nonneg (mul_nonneg (hKα r hr) (hKβ i hi)) ?_
    exact (isSynchronousOn_iff.mp hsync) _
      (DiscreteFractional.add_natCast_mem_discreteRay (a + 1) r) _
      (DiscreteFractional.add_natCast_mem_discreteRay (a + 1) i)
  have hexpand :
      (∑ r ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m + 1),
          (Kα r * Kβ i) * inner ℝ (u (a + 1 + (r : ℝ)) - u (a + 1 + (i : ℝ)))
            (v (a + 1 + (r : ℝ)) - v (a + 1 + (i : ℝ)))) =
        (∑ r ∈ Finset.range (m + 1), Kα r * inner ℝ (u (a + 1 + (r : ℝ))) (v (a + 1 + (r : ℝ)))) *
            (∑ i ∈ Finset.range (m + 1), Kβ i) +
          (∑ i ∈ Finset.range (m + 1), Kβ i * inner ℝ (u (a + 1 + (i : ℝ))) (v (a + 1 + (i : ℝ)))) *
            (∑ r ∈ Finset.range (m + 1), Kα r) -
          (inner ℝ (∑ r ∈ Finset.range (m + 1), Kα r • u (a + 1 + (r : ℝ)))
              (∑ i ∈ Finset.range (m + 1), Kβ i • v (a + 1 + (i : ℝ))) +
            inner ℝ (∑ i ∈ Finset.range (m + 1), Kβ i • u (a + 1 + (i : ℝ)))
              (∑ r ∈ Finset.range (m + 1), Kα r • v (a + 1 + (r : ℝ)))) := by
    simp_rw [inner_sub_left, inner_sub_right, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, RCLike.conj_to_real]
    have h1 : ∑ r ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m + 1),
        Kα r * Kβ i * inner ℝ (u (a + 1 + (r : ℝ))) (v (a + 1 + (r : ℝ))) =
        (∑ r ∈ Finset.range (m + 1), Kα r * inner ℝ (u (a + 1 + (r : ℝ))) (v (a + 1 + (r : ℝ)))) *
          (∑ i ∈ Finset.range (m + 1), Kβ i) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : ∑ r ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m + 1),
        Kα r * Kβ i * inner ℝ (u (a + 1 + (i : ℝ))) (v (a + 1 + (i : ℝ))) =
        (∑ i ∈ Finset.range (m + 1), Kβ i * inner ℝ (u (a + 1 + (i : ℝ))) (v (a + 1 + (i : ℝ)))) *
          (∑ r ∈ Finset.range (m + 1), Kα r) := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have h3 : ∑ r ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m + 1),
        Kα r * Kβ i * inner ℝ (u (a + 1 + (r : ℝ))) (v (a + 1 + (i : ℝ))) =
        ∑ x ∈ Finset.range (m + 1), ∑ x_1 ∈ Finset.range (m + 1),
          Kα x * (Kβ x_1 * inner ℝ (u (a + 1 + (x : ℝ))) (v (a + 1 + (x_1 : ℝ)))) := by
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    have h4 : ∑ r ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m + 1),
        Kα r * Kβ i * inner ℝ (u (a + 1 + (i : ℝ))) (v (a + 1 + (r : ℝ))) =
        ∑ x ∈ Finset.range (m + 1), ∑ x_1 ∈ Finset.range (m + 1),
          Kβ x * (Kα x_1 * inner ℝ (u (a + 1 + (x : ℝ))) (v (a + 1 + (x_1 : ℝ)))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    have hsum_A : ∑ x ∈ Finset.range (m + 1), (Kα x * ∑ i ∈ Finset.range (m + 1), Kβ i) *
          inner ℝ (u (a + 1 + (x : ℝ))) (v (a + 1 + (x : ℝ))) =
        (∑ r ∈ Finset.range (m + 1), Kα r * inner ℝ (u (a + 1 + (r : ℝ))) (v (a + 1 + (r : ℝ)))) *
          (∑ i ∈ Finset.range (m + 1), Kβ i) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    have hsum_B : ∑ x ∈ Finset.range (m + 1), ∑ x_1 ∈ Finset.range (m + 1),
          Kα x * Kβ x_1 * inner ℝ (u (a + 1 + (x_1 : ℝ))) (v (a + 1 + (x_1 : ℝ))) =
        (∑ i ∈ Finset.range (m + 1), Kβ i * inner ℝ (u (a + 1 + (i : ℝ))) (v (a + 1 + (i : ℝ)))) *
          (∑ r ∈ Finset.range (m + 1), Kα r) := h2
    have hsum_C : ∑ x ∈ Finset.range (m + 1), ∑ x_1 ∈ Finset.range (m + 1),
          Kα x * Kβ x_1 * inner ℝ (u (a + 1 + (x : ℝ))) (v (a + 1 + (x_1 : ℝ))) =
        ∑ x ∈ Finset.range (m + 1), Kα x * ∑ i ∈ Finset.range (m + 1),
          Kβ i * inner ℝ (u (a + 1 + (x : ℝ))) (v (a + 1 + (i : ℝ))) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum_D : ∑ x ∈ Finset.range (m + 1), ∑ x_1 ∈ Finset.range (m + 1),
          Kα x * Kβ x_1 * inner ℝ (u (a + 1 + (x_1 : ℝ))) (v (a + 1 + (x : ℝ))) =
        ∑ x ∈ Finset.range (m + 1), Kβ x * ∑ i ∈ Finset.range (m + 1),
          Kα i * inner ℝ (u (a + 1 + (x : ℝ))) (v (a + 1 + (i : ℝ))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith [hsum_A, hsum_B, hsum_C, hsum_D]
  have hmul_c : 0 ≤ c ^ 2 *
      ((∑ r ∈ Finset.range (m + 1), Kα r * inner ℝ (u (a + 1 + (r : ℝ))) (v (a + 1 + (r : ℝ)))) *
          (∑ i ∈ Finset.range (m + 1), Kβ i) +
        (∑ i ∈ Finset.range (m + 1), Kβ i * inner ℝ (u (a + 1 + (i : ℝ))) (v (a + 1 + (i : ℝ)))) *
          (∑ r ∈ Finset.range (m + 1), Kα r) -
        (inner ℝ (∑ r ∈ Finset.range (m + 1), Kα r • u (a + 1 + (r : ℝ)))
            (∑ i ∈ Finset.range (m + 1), Kβ i • v (a + 1 + (i : ℝ))) +
          inner ℝ (∑ i ∈ Finset.range (m + 1), Kβ i • u (a + 1 + (i : ℝ)))
            (∑ r ∈ Finset.range (m + 1), Kα r • v (a + 1 + (r : ℝ))))) :=
    mul_nonneg (sq_nonneg c) (hexpand ▸ hdouble)
  simp_rw [temperedGLNabla_neg_add_natCast_eq hα, temperedGLNabla_neg_add_natCast_eq hβ]
  simp only [smul_eq_mul, mul_one, ← smul_assoc]
  rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
  simp only [RCLike.conj_to_real]
  have hrewrite_eq :
      c ^ 2 *
          ((∑ r ∈ Finset.range (m + 1),
              Kα r * inner ℝ (u (a + 1 + (r : ℝ))) (v (a + 1 + (r : ℝ)))) *
              (∑ i ∈ Finset.range (m + 1), Kβ i) +
            (∑ i ∈ Finset.range (m + 1),
              Kβ i * inner ℝ (u (a + 1 + (i : ℝ))) (v (a + 1 + (i : ℝ)))) *
              (∑ r ∈ Finset.range (m + 1), Kα r) -
            (inner ℝ (∑ r ∈ Finset.range (m + 1), Kα r • u (a + 1 + (r : ℝ)))
                (∑ i ∈ Finset.range (m + 1), Kβ i • v (a + 1 + (i : ℝ))) +
              inner ℝ (∑ i ∈ Finset.range (m + 1), Kβ i • u (a + 1 + (i : ℝ)))
                (∑ r ∈ Finset.range (m + 1), Kα r • v (a + 1 + (r : ℝ))))) =
        (c * ∑ r ∈ Finset.range (m + 1),
              Kα r * inner ℝ (u (a + 1 + (r : ℝ))) (v (a + 1 + (r : ℝ)))) *
            (c * ∑ i ∈ Finset.range (m + 1), Kβ i) +
          (c * ∑ i ∈ Finset.range (m + 1),
              Kβ i * inner ℝ (u (a + 1 + (i : ℝ))) (v (a + 1 + (i : ℝ)))) *
            (c * ∑ r ∈ Finset.range (m + 1), Kα r) -
          (c * (c * inner ℝ (∑ r ∈ Finset.range (m + 1), Kα r • u (a + 1 + (r : ℝ)))
              (∑ i ∈ Finset.range (m + 1), Kβ i • v (a + 1 + (i : ℝ)))) +
            c * (c * inner ℝ (∑ i ∈ Finset.range (m + 1), Kβ i • u (a + 1 + (i : ℝ)))
              (∑ r ∈ Finset.range (m + 1), Kα r • v (a + 1 + (r : ℝ))))) := by
    ring
  dsimp only [Kα, Kβ, c] at hmul_c hrewrite_eq ⊢
  simp only [mul_assoc] at hmul_c hrewrite_eq ⊢
  rw [hrewrite_eq] at hmul_c
  linarith

/-- **Two-order Chebyshev fractional sum inequality (synchronous on `discreteRay (a + 1)`)**:
for `0 < α, β`, `u, v : ℝ → E` synchronous on `discreteRay (a + 1)`, and same-sign nonvanishing
weight `w` on `discreteRay a`. -/
theorem temperedGLNabla_neg_biorder_sync_ge {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a α β k : ℝ} {w : ℝ → ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    {u v : ℝ → E} (hsync : IsSynchronousOn (DiscreteFractional.discreteRay (a + 1)) u v) :
    inner ℝ (temperedGLNabla a (-α) w u k) (temperedGLNabla a (-β) w v k) +
        inner ℝ (temperedGLNabla a (-β) w u k) (temperedGLNabla a (-α) w v k) ≤
      temperedGLNabla a (-α) w (fun j ↦ inner ℝ (u j) (v j)) k *
          temperedGLNabla a (-β) w (fun _ ↦ (1 : ℝ)) k +
        temperedGLNabla a (-β) w (fun j ↦ inner ℝ (u j) (v j)) k *
          temperedGLNabla a (-α) w (fun _ ↦ (1 : ℝ)) k := by
  rcases sameSignOn_discreteRay_iff.mp ⟨hwne, hwpos⟩ with hp | hn
  · exact biorder_sync_ge_pos hα hβ hk hp hsync
  · have h := biorder_sync_ge_pos hα hβ hk (w := fun j ↦ -w j)
      (fun j hj ↦ neg_pos.mpr (hn j hj)) hsync
    have hcE (γ : ℝ) (f : ℝ → E) :
        temperedGLNabla a (-γ) (fun j ↦ -w j) f k = temperedGLNabla a (-γ) w f k := by
      have hsc := temperedGLNabla_const_mul_weight (E := E) a (-γ) (c := -1) (by norm_num) w f k
      simpa using hsc.symm
    have hcR (γ : ℝ) (f : ℝ → ℝ) :
        temperedGLNabla a (-γ) (fun j ↦ -w j) f k = temperedGLNabla a (-γ) w f k := by
      have hsc := temperedGLNabla_const_mul_weight (E := ℝ) a (-γ) (c := -1) (by norm_num) w f k
      simpa using hsc.symm
    rw [hcE α u, hcE β v, hcE β u, hcE α v, hcR α (fun j ↦ inner ℝ (u j) (v j)),
      hcR β (fun _ ↦ (1 : ℝ)), hcR β (fun j ↦ inner ℝ (u j) (v j)),
      hcR α (fun _ ↦ (1 : ℝ))] at h
    exact h

/-- **Two-order Chebyshev fractional sum inequality (asynchronous on `discreteRay (a + 1)`)**:
for `0 < α, β`, `u, v : ℝ → E` asynchronous on `discreteRay (a + 1)`, and same-sign nonvanishing
weight `w` on `discreteRay a`. -/
theorem temperedGLNabla_neg_biorder_async_le {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a α β k : ℝ} {w : ℝ → ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    {u v : ℝ → E} (hasync : IsAsynchronousOn (DiscreteFractional.discreteRay (a + 1)) u v) :
    temperedGLNabla a (-α) w (fun j ↦ inner ℝ (u j) (v j)) k *
          temperedGLNabla a (-β) w (fun _ ↦ (1 : ℝ)) k +
        temperedGLNabla a (-β) w (fun j ↦ inner ℝ (u j) (v j)) k *
          temperedGLNabla a (-α) w (fun _ ↦ (1 : ℝ)) k ≤
      inner ℝ (temperedGLNabla a (-α) w u k) (temperedGLNabla a (-β) w v k) +
        inner ℝ (temperedGLNabla a (-β) w u k) (temperedGLNabla a (-α) w v k) := by
  have h := temperedGLNabla_neg_biorder_sync_ge hα hβ hk hwne hwpos (u := u) (v := fun j ↦ -v j)
    (isAsynchronousOn_iff_isSynchronousOn_neg.mp hasync)
  have hneg : (fun j ↦ inner ℝ (u j) (-v j)) = fun j ↦ -inner ℝ (u j) (v j) := by
    ext j; exact inner_neg_right _ _
  rw [hneg, temperedGLNabla_neg (E := ℝ), temperedGLNabla_neg (E := ℝ),
    temperedGLNabla_neg (E := E), temperedGLNabla_neg (E := E),
    inner_neg_right, inner_neg_right] at h
  linarith

/-- **Two-order Chebyshev fractional sum inequality (synchronous on `discreteRay a`)**:
for `0 < α, β`, `u, v : ℝ → E` synchronous on `discreteRay a`, and same-sign nonvanishing weight
`w` on `discreteRay a`. -/
theorem temperedGLNabla_neg_biorder_sync_ge_of_ray {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a α β k : ℝ} {w : ℝ → ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    {u v : ℝ → E} (hsync : IsSynchronousOn (DiscreteFractional.discreteRay a) u v) :
    inner ℝ (temperedGLNabla a (-α) w u k) (temperedGLNabla a (-β) w v k) +
        inner ℝ (temperedGLNabla a (-β) w u k) (temperedGLNabla a (-α) w v k) ≤
      temperedGLNabla a (-α) w (fun j ↦ inner ℝ (u j) (v j)) k *
          temperedGLNabla a (-β) w (fun _ ↦ (1 : ℝ)) k +
        temperedGLNabla a (-β) w (fun j ↦ inner ℝ (u j) (v j)) k *
          temperedGLNabla a (-α) w (fun _ ↦ (1 : ℝ)) k :=
  temperedGLNabla_neg_biorder_sync_ge hα hβ hk hwne hwpos
    (hsync.mono (DiscreteFractional.discreteRay_add_one_subset a))

/-- **Two-order Chebyshev fractional sum inequality (asynchronous on `discreteRay a`)**:
for `0 < α, β`, `u, v : ℝ → E` asynchronous on `discreteRay a`, and same-sign nonvanishing weight
`w` on `discreteRay a`. -/
theorem temperedGLNabla_neg_biorder_async_le_of_ray {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a α β k : ℝ} {w : ℝ → ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    {u v : ℝ → E} (hasync : IsAsynchronousOn (DiscreteFractional.discreteRay a) u v) :
    temperedGLNabla a (-α) w (fun j ↦ inner ℝ (u j) (v j)) k *
          temperedGLNabla a (-β) w (fun _ ↦ (1 : ℝ)) k +
        temperedGLNabla a (-β) w (fun j ↦ inner ℝ (u j) (v j)) k *
          temperedGLNabla a (-α) w (fun _ ↦ (1 : ℝ)) k ≤
      inner ℝ (temperedGLNabla a (-α) w u k) (temperedGLNabla a (-β) w v k) +
        inner ℝ (temperedGLNabla a (-β) w u k) (temperedGLNabla a (-α) w v k) :=
  temperedGLNabla_neg_biorder_async_le hα hβ hk hwne hwpos
    (hasync.mono (DiscreteFractional.discreteRay_add_one_subset a))

/-- **Single-order Chebyshev fractional sum inequality (synchronous on `discreteRay (a + 1)`)**:
specialization of `temperedGLNabla_neg_biorder_sync_ge` to `β = α`. -/
theorem temperedGLNabla_neg_sync_ge {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    {u v : ℝ → E} (hsync : IsSynchronousOn (DiscreteFractional.discreteRay (a + 1)) u v) :
    inner ℝ (temperedGLNabla a (-α) w u k) (temperedGLNabla a (-α) w v k) ≤
      temperedGLNabla a (-α) w (fun j ↦ inner ℝ (u j) (v j)) k *
        temperedGLNabla a (-α) w (fun _ ↦ (1 : ℝ)) k := by
  have h := temperedGLNabla_neg_biorder_sync_ge h0 h0 hk hwne hwpos hsync
  linarith

/-- **Single-order Chebyshev fractional sum inequality (asynchronous on `discreteRay (a + 1)`)**:
specialization of `temperedGLNabla_neg_biorder_async_le` to `β = α`. -/
theorem temperedGLNabla_neg_async_le {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    {u v : ℝ → E} (hasync : IsAsynchronousOn (DiscreteFractional.discreteRay (a + 1)) u v) :
    temperedGLNabla a (-α) w (fun j ↦ inner ℝ (u j) (v j)) k *
        temperedGLNabla a (-α) w (fun _ ↦ (1 : ℝ)) k ≤
      inner ℝ (temperedGLNabla a (-α) w u k) (temperedGLNabla a (-α) w v k) := by
  have h := temperedGLNabla_neg_biorder_async_le h0 h0 hk hwne hwpos hasync
  linarith

/-- **Single-order Chebyshev fractional sum inequality (synchronous on `discreteRay a`)**:
for `0 < α`, `u, v : ℝ → E` synchronous on `discreteRay a`, and same-sign nonvanishing weight `w`
on `discreteRay a`. -/
theorem temperedGLNabla_neg_sync_ge_of_ray {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    {u v : ℝ → E} (hsync : IsSynchronousOn (DiscreteFractional.discreteRay a) u v) :
    inner ℝ (temperedGLNabla a (-α) w u k) (temperedGLNabla a (-α) w v k) ≤
      temperedGLNabla a (-α) w (fun j ↦ inner ℝ (u j) (v j)) k *
        temperedGLNabla a (-α) w (fun _ ↦ (1 : ℝ)) k :=
  temperedGLNabla_neg_sync_ge h0 hk hwne hwpos
    (hsync.mono (DiscreteFractional.discreteRay_add_one_subset a))

/-- **Single-order Chebyshev fractional sum inequality (asynchronous on `discreteRay a`)**:
for `0 < α`, `u, v : ℝ → E` asynchronous on `discreteRay a`, and same-sign nonvanishing weight `w`
on `discreteRay a`. -/
theorem temperedGLNabla_neg_async_le_of_ray {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    {u v : ℝ → E} (hasync : IsAsynchronousOn (DiscreteFractional.discreteRay a) u v) :
    temperedGLNabla a (-α) w (fun j ↦ inner ℝ (u j) (v j)) k *
        temperedGLNabla a (-α) w (fun _ ↦ (1 : ℝ)) k ≤
      inner ℝ (temperedGLNabla a (-α) w u k) (temperedGLNabla a (-α) w v k) :=
  temperedGLNabla_neg_async_le h0 hk hwne hwpos
    (hasync.mono (DiscreteFractional.discreteRay_add_one_subset a))

/-- **`n`-sequence Chebyshev fractional sum inequality**:
for `n ≥ 1` nonnegative monotone increasing sequences `u 0, ..., u (n - 1)` on
`discreteRay (a + 1)`, `0 < α`, and same-sign nonvanishing weight `w`,
`∏ i ∈ Finset.range n, temperedGLNabla a (-α) w (u i) k ≤`
`temperedGLNabla a (-α) w (fun j ↦ ∏ i ∈ Finset.range n, u i j) k *`
`(temperedGLNabla a (-α) w 1 k) ^ (n - 1)`. -/
theorem temperedGLNabla_neg_prod_ge {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    (n : ℕ) (hn : 1 ≤ n) (u : ℕ → ℝ → ℝ)
    (hu_nn : ∀ i ∈ Finset.range n, ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 ≤ u i j)
    (hu_mono : ∀ i ∈ Finset.range n, MonotoneOn (u i) (DiscreteFractional.discreteRay (a + 1))) :
    ∏ i ∈ Finset.range n, temperedGLNabla a (-α) w (u i) k ≤
      temperedGLNabla a (-α) w (fun j ↦ ∏ i ∈ Finset.range n, u i j) k *
        (temperedGLNabla a (-α) w (fun _ ↦ (1 : ℝ)) k) ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hprod_nn : ∀ j ∈ DiscreteFractional.discreteRay (a + 1),
        0 ≤ ∏ i ∈ Finset.range m, u i j := fun j hj ↦
      Finset.prod_nonneg fun i hi ↦
        hu_nn i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))) j hj
    have hprod_mono : MonotoneOn (fun j ↦ ∏ i ∈ Finset.range m, u i j)
        (DiscreteFractional.discreteRay (a + 1)) := by
      intro j₁ hj₁ j₂ hj₂ hle
      have hrec : ∀ k ≤ m, ∏ i ∈ Finset.range k, u i j₁ ≤ ∏ i ∈ Finset.range k, u i j₂ := by
        intro k hk'
        induction k with
        | zero => simp
        | succ k ihk =>
          have hk'' : k ≤ m := Nat.le_of_succ_le hk'
          have hk_mem : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
          rw [Finset.prod_range_succ, Finset.prod_range_succ]
          exact mul_le_mul (ihk hk'') (hu_mono k hk_mem hj₁ hj₂ hle)
            (hu_nn k hk_mem j₁ hj₁)
            (Finset.prod_nonneg fun i hi ↦
              hu_nn i (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)) j₂ hj₂)
      exact hrec m le_rfl
    have hsync : IsSynchronousOn (DiscreteFractional.discreteRay (a + 1)) (u m)
        (fun j ↦ ∏ i ∈ Finset.range m, u i j) :=
      isSynchronousOn_of_monotoneOn (hu_mono m (Finset.mem_range.mpr (Nat.lt_succ_self m)))
        hprod_mono
    have h2 := temperedGLNabla_neg_sync_ge h0 hk hwne hwpos hsync
    have hsum_nn : ∀ i ∈ Finset.range (m + 1), 0 ≤ temperedGLNabla a (-α) w (u i) k := by
      intro i hi
      have hw_pos : ∀ (w' : ℝ → ℝ), (∀ j ∈ DiscreteFractional.discreteRay a, 0 < w' j) →
          0 ≤ temperedGLNabla a (-α) w' (u i) k := by
        intro w' hw'
        obtain ⟨N, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hk
        rw [temperedGLNabla_neg_add_natCast_eq h0]
        simp only [smul_eq_mul]
        refine mul_nonneg (inv_nonneg.mpr (hw' _ ⟨N + 1, by push_cast; ring⟩).le)
          (Finset.sum_nonneg fun r hr ↦ ?_)
        have hrle : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        exact mul_nonneg (sum_kernel_weight_pos h0 N r hrle).le
          (mul_nonneg (hw' _ ⟨r + 1, by push_cast; ring⟩).le
            (hu_nn i hi _ (DiscreteFractional.add_natCast_mem_discreteRay (a + 1) r)))
      rcases sameSignOn_discreteRay_iff.mp ⟨hwne, hwpos⟩ with hp | hn'
      · exact hw_pos w hp
      · have h' := hw_pos (fun j ↦ -w j) fun j hj ↦ neg_pos.mpr (hn' j hj)
        have hsc := temperedGLNabla_const_mul_weight (E := ℝ) a (-α) (c := -1) (by norm_num) w
          (u i) k
        simp only [neg_one_mul] at hsc
        rw [← hsc] at h'
        exact h'
    have hih := ih
      (fun i hi j hj ↦ hu_nn i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
        j hj)
      (fun i hi ↦ hu_mono i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))))
    have h1_pos := temperedGLNabla_neg_one_pos h0 hk hwne hwpos (α := α)
    have hum := hsum_nn m (Finset.mem_range.mpr (Nat.lt_succ_self m))
    have hstep1 : ∏ i ∈ Finset.range (m + 1), temperedGLNabla a (-α) w (u i) k =
        temperedGLNabla a (-α) w (u m) k *
          ∏ i ∈ Finset.range m, temperedGLNabla a (-α) w (u i) k := by
      rw [Finset.prod_range_succ, mul_comm]
    have hstep2 : temperedGLNabla a (-α) w (u m) k *
          ∏ i ∈ Finset.range m, temperedGLNabla a (-α) w (u i) k ≤
        temperedGLNabla a (-α) w (u m) k *
          (temperedGLNabla a (-α) w (fun j ↦ ∏ i ∈ Finset.range m, u i j) k *
            (temperedGLNabla a (-α) w (fun _ ↦ (1 : ℝ)) k) ^ (m - 1)) :=
      mul_le_mul_of_nonneg_left hih hum
    have hstep3 :
        (temperedGLNabla a (-α) w (u m) k *
            temperedGLNabla a (-α) w (fun j ↦ ∏ i ∈ Finset.range m, u i j) k) *
          (temperedGLNabla a (-α) w (fun _ ↦ (1 : ℝ)) k) ^ (m - 1) ≤
        (temperedGLNabla a (-α) w (fun j ↦ u m j * ∏ i ∈ Finset.range m, u i j) k *
            temperedGLNabla a (-α) w (fun _ ↦ (1 : ℝ)) k) *
          (temperedGLNabla a (-α) w (fun _ ↦ (1 : ℝ)) k) ^ (m - 1) := by
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg h1_pos.le _)
      simpa [inner, mul_comm] using h2
    have hfun_prod : (fun j ↦ u m j * ∏ i ∈ Finset.range m, u i j) =
        fun j ↦ ∏ i ∈ Finset.range (m + 1), u i j := by
      ext j; rw [Finset.prod_range_succ, mul_comm]
    have hpow : temperedGLNabla a (-α) w (fun _ ↦ (1 : ℝ)) k *
          (temperedGLNabla a (-α) w (fun _ ↦ (1 : ℝ)) k) ^ (m - 1) =
        (temperedGLNabla a (-α) w (fun _ ↦ (1 : ℝ)) k) ^ (m + 1 - 1) := by
      rw [Nat.add_sub_cancel, ← pow_succ']
      congr 1; omega
    rw [hfun_prod] at hstep3
    rw [hstep1]
    calc temperedGLNabla a (-α) w (u m) k * ∏ i ∈ Finset.range m, temperedGLNabla a (-α) w (u i) k
        ≤ (temperedGLNabla a (-α) w (u m) k *
            temperedGLNabla a (-α) w (fun j ↦ ∏ i ∈ Finset.range m, u i j) k) *
          (temperedGLNabla a (-α) w (fun _ ↦ (1 : ℝ)) k) ^ (m - 1) := by
          linarith [hstep2]
      _ ≤ (temperedGLNabla a (-α) w (fun j ↦ ∏ i ∈ Finset.range (m + 1), u i j) k *
            temperedGLNabla a (-α) w (fun _ ↦ (1 : ℝ)) k) *
          (temperedGLNabla a (-α) w (fun _ ↦ (1 : ℝ)) k) ^ (m - 1) := hstep3
      _ = temperedGLNabla a (-α) w (fun j ↦ ∏ i ∈ Finset.range (m + 1), u i j) k *
          (temperedGLNabla a (-α) w (fun _ ↦ (1 : ℝ)) k) ^ (m + 1 - 1) := by
          rw [mul_assoc, hpow]

end ChebyshevSumInequalities

section BoundsCauchyJensenHolderMinkowski

/-! ### Bounds, Cauchy--Schwarz, Jensen, Hölder, and Sharp Minkowski Sum Inequalities -/

/-- **Prefix-local valuation bounds for nabla tempered fractional sums**: if `m ≤ x j ≤ M` for all
`j ∈ discreteRay (a + 1)` with `j ≤ k`, then for `0 < α` and same-sign nonvanishing `w`,
`m * temperedGLNabla a (-α) w 1 k ≤ temperedGLNabla a (-α) w x k ≤`
`M * temperedGLNabla a (-α) w 1 k`. -/
theorem temperedGLNabla_neg_bounds {a α k m M : ℝ} {w : ℝ → ℝ} (h0 : 0 < α)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    {x : ℝ → ℝ} (hx : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → m ≤ x j ∧ x j ≤ M) :
    m * temperedGLNabla a (-α) w (fun _ ↦ (1 : ℝ)) k ≤ temperedGLNabla a (-α) w x k ∧
      temperedGLNabla a (-α) w x k ≤ M * temperedGLNabla a (-α) w (fun _ ↦ (1 : ℝ)) k := by
  have hw_pos : ∀ (w' : ℝ → ℝ), (∀ j ∈ DiscreteFractional.discreteRay a, 0 < w' j) →
      m * temperedGLNabla a (-α) w' (fun _ ↦ (1 : ℝ)) k ≤ temperedGLNabla a (-α) w' x k ∧
        temperedGLNabla a (-α) w' x k ≤ M * temperedGLNabla a (-α) w' (fun _ ↦ (1 : ℝ)) k := by
    intro w' hw'
    obtain ⟨N, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hk
    rw [temperedGLNabla_neg_add_natCast_eq h0, temperedGLNabla_neg_add_natCast_eq h0]
    simp only [smul_eq_mul, mul_one]
    have hinv : 0 ≤ (w' (a + 1 + (N : ℝ)))⁻¹ :=
      inv_nonneg.mpr (hw' _ ⟨N + 1, by push_cast; ring⟩).le
    have hsum_lo : m * ∑ r ∈ Finset.range (N + 1),
          (Real.risingPow ((N - r : ℕ) + 1 : ℝ) (α - 1) / Real.Gamma α) * w' (a + 1 + (r : ℝ)) ≤
        ∑ r ∈ Finset.range (N + 1),
          (Real.risingPow ((N - r : ℕ) + 1 : ℝ) (α - 1) / Real.Gamma α) *
            (w' (a + 1 + (r : ℝ)) * x (a + 1 + (r : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hrle : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hmem_r : a + 1 + (r : ℝ) ∈ DiscreteFractional.discreteRay (a + 1) :=
        DiscreteFractional.add_natCast_mem_discreteRay (a + 1) r
      have hle_r : a + 1 + (r : ℝ) ≤ a + 1 + (N : ℝ) := by
        have : (r : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hrle; linarith
      have hker := (sum_kernel_weight_pos h0 N r hrle).le
      have hwr := (hw' _ (DiscreteFractional.discreteRay_add_one_subset a hmem_r)).le
      have hxlo := (hx _ hmem_r hle_r).1
      nlinarith [mul_nonneg hker hwr]
    have hsum_hi : ∑ r ∈ Finset.range (N + 1),
          (Real.risingPow ((N - r : ℕ) + 1 : ℝ) (α - 1) / Real.Gamma α) *
            (w' (a + 1 + (r : ℝ)) * x (a + 1 + (r : ℝ))) ≤
        M * ∑ r ∈ Finset.range (N + 1),
          (Real.risingPow ((N - r : ℕ) + 1 : ℝ) (α - 1) / Real.Gamma α) * w' (a + 1 + (r : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hrle : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hmem_r : a + 1 + (r : ℝ) ∈ DiscreteFractional.discreteRay (a + 1) :=
        DiscreteFractional.add_natCast_mem_discreteRay (a + 1) r
      have hle_r : a + 1 + (r : ℝ) ≤ a + 1 + (N : ℝ) := by
        have : (r : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hrle; linarith
      have hker := (sum_kernel_weight_pos h0 N r hrle).le
      have hwr := (hw' _ (DiscreteFractional.discreteRay_add_one_subset a hmem_r)).le
      have hxhi := (hx _ hmem_r hle_r).2
      nlinarith [mul_nonneg hker hwr]
    constructor
    · rw [← mul_assoc, mul_comm m _, mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum_lo hinv
    · rw [← mul_assoc, mul_comm M _, mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum_hi hinv
  rcases sameSignOn_discreteRay_iff.mp ⟨hwne, hwpos⟩ with hp | hn
  · exact hw_pos w hp
  · have h := hw_pos (fun j ↦ -w j) fun j hj ↦ neg_pos.mpr (hn j hj)
    have h1' := temperedGLNabla_const_mul_weight (E := ℝ) a (-α) (c := -1) (by norm_num) w
      (fun _ ↦ (1 : ℝ)) k
    have h2' := temperedGLNabla_const_mul_weight (E := ℝ) a (-α) (c := -1) (by norm_num) w x k
    simp only [neg_one_mul] at h1' h2'
    rw [← h1', ← h2'] at h
    exact h

/-- **Finite-window valuation bounds for nabla tempered fractional sums**: for
`b ∈ discreteRay (a + 1)`, `k ∈ discreteRay (a + 1)` with `k ≤ b`, and `x` taking values in
`[m, M]` on the discrete interval `discreteRay (a + 1) ∩ (-∞, b]`,
`m * temperedGLNabla a (-α) w 1 k ≤ temperedGLNabla a (-α) w x k ≤`
`M * temperedGLNabla a (-α) w 1 k`. -/
theorem temperedGLNabla_neg_bounds_on_Icc {a b α k m M : ℝ} {w : ℝ → ℝ} (h0 : 0 < α)
    (hb : b ∈ DiscreteFractional.discreteRay (a + 1))
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) (hkb : k ≤ b)
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    {x : ℝ → ℝ}
    (hx : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ b → m ≤ x j ∧ x j ≤ M) :
    m * temperedGLNabla a (-α) w (fun _ ↦ (1 : ℝ)) k ≤ temperedGLNabla a (-α) w x k ∧
      temperedGLNabla a (-α) w x k ≤ M * temperedGLNabla a (-α) w (fun _ ↦ (1 : ℝ)) k := by
  obtain ⟨B, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hb
  obtain ⟨N, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hk
  have hNB : N ≤ B := by exact_mod_cast (show (N : ℝ) ≤ (B : ℝ) by linarith)
  exact temperedGLNabla_neg_bounds h0
    (DiscreteFractional.add_natCast_mem_discreteRay (a + 1) N) hwne hwpos
    fun j hj hjle ↦ hx j hj
      (hjle.trans (by have : (N : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr hNB; linarith))

/-- **Cauchy--Schwarz fractional sum inequality**: for `0 < α`, `u, v : ℝ → E`, and same-sign
nonvanishing weight `w` on `discreteRay a`,
`(temperedGLNabla a (-α) w (fun j ↦ ⟪u j, v j⟫_ℝ) k) ^ 2 ≤`
`temperedGLNabla a (-α) w (fun j ↦ ⟪u j, u j⟫_ℝ) k *`
`temperedGLNabla a (-α) w (fun j ↦ ⟪v j, v j⟫_ℝ) k`. -/
theorem temperedGLNabla_neg_cauchy_schwarz {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    (u v : ℝ → E) :
    (temperedGLNabla a (-α) w (fun j ↦ inner ℝ (u j) (v j)) k) ^ 2 ≤
      temperedGLNabla a (-α) w (fun j ↦ inner ℝ (u j) (u j)) k *
        temperedGLNabla a (-α) w (fun j ↦ inner ℝ (v j) (v j)) k := by
  have hw_pos : ∀ (w' : ℝ → ℝ), (∀ j ∈ DiscreteFractional.discreteRay a, 0 < w' j) →
      (temperedGLNabla a (-α) w' (fun j ↦ inner ℝ (u j) (v j)) k) ^ 2 ≤
        temperedGLNabla a (-α) w' (fun j ↦ inner ℝ (u j) (u j)) k *
          temperedGLNabla a (-α) w' (fun j ↦ inner ℝ (v j) (v j)) k := by
    intro w' hw'
    obtain ⟨m, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hk
    let K : ℕ → ℝ := fun r ↦
      (Real.risingPow ((m - r : ℕ) + 1 : ℝ) (α - 1) / Real.Gamma α) * w' (a + 1 + (r : ℝ))
    have hK : ∀ r ∈ Finset.range (m + 1), 0 ≤ K r := fun r hr ↦
      mul_nonneg (sum_kernel_weight_pos h0 m r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).le
        (hw' _ ⟨r + 1, by push_cast; ring⟩).le
    let A := ∑ r ∈ Finset.range (m + 1), K r * inner ℝ (u (a + 1 + (r : ℝ))) (u (a + 1 + (r : ℝ)))
    let B := ∑ r ∈ Finset.range (m + 1), K r * inner ℝ (u (a + 1 + (r : ℝ))) (v (a + 1 + (r : ℝ)))
    let C := ∑ r ∈ Finset.range (m + 1), K r * inner ℝ (v (a + 1 + (r : ℝ))) (v (a + 1 + (r : ℝ)))
    have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C := by
      intro t
      have hsum : 0 ≤ ∑ r ∈ Finset.range (m + 1), K r *
          inner ℝ (t • u (a + 1 + (r : ℝ)) + v (a + 1 + (r : ℝ)))
            (t • u (a + 1 + (r : ℝ)) + v (a + 1 + (r : ℝ))) :=
        Finset.sum_nonneg fun r hr ↦ mul_nonneg (hK r hr) real_inner_self_nonneg
      have hexp : ∑ r ∈ Finset.range (m + 1), K r *
          inner ℝ (t • u (a + 1 + (r : ℝ)) + v (a + 1 + (r : ℝ)))
            (t • u (a + 1 + (r : ℝ)) + v (a + 1 + (r : ℝ))) =
          A * t ^ 2 + 2 * B * t + C := by
        have hpt : ∀ r, inner ℝ (t • u (a + 1 + (r : ℝ)) + v (a + 1 + (r : ℝ)))
            (t • u (a + 1 + (r : ℝ)) + v (a + 1 + (r : ℝ))) =
            t ^ 2 * inner ℝ (u (a + 1 + (r : ℝ))) (u (a + 1 + (r : ℝ))) +
              2 * t * inner ℝ (u (a + 1 + (r : ℝ))) (v (a + 1 + (r : ℝ))) +
              inner ℝ (v (a + 1 + (r : ℝ))) (v (a + 1 + (r : ℝ))) := by
          intro r
          rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
            inner_smul_left, inner_smul_right, real_inner_comm (v _) (u _)]
          simp only [RCLike.conj_to_real]
          ring
        simp_rw [hpt, mul_add, Finset.sum_add_distrib]
        have hA' : ∑ x ∈ Finset.range (m + 1), K x * (t ^ 2 * inner ℝ (u (a + 1 + (x : ℝ)))
            (u (a + 1 + (x : ℝ)))) = t ^ 2 * A := by
          dsimp [A]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
        have hB' : ∑ x ∈ Finset.range (m + 1), K x * (2 * t * inner ℝ (u (a + 1 + (x : ℝ)))
            (v (a + 1 + (x : ℝ)))) = 2 * t * B := by
          dsimp [B]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
        have hC' : ∑ x ∈ Finset.range (m + 1), K x * inner ℝ (v (a + 1 + (x : ℝ)))
            (v (a + 1 + (x : ℝ))) = C := rfl
        rw [hA', hB', hC']
        ring
      linarith
    have hdisc : B ^ 2 ≤ A * C := by
      rcases eq_or_lt_of_le (show 0 ≤ A from Finset.sum_nonneg fun r hr ↦
          mul_nonneg (hK r hr) real_inner_self_nonneg) with hA0 | hApos
      · have hB0 : B = 0 := by
          by_contra hBne
          have hneg := hquad (-(C + 1) / (2 * B))
          rw [← hA0, zero_mul, zero_add] at hneg
          have heq : 2 * B * (-(C + 1) / (2 * B)) + C = -1 := by
            field_simp [hBne]
            ring
          linarith
        rw [hB0, ← hA0]
        norm_num
      · have hval := hquad (-B / A)
        have heq : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A := by
          field_simp [hApos.ne']
          ring
        rw [heq, le_div_iff₀ hApos, zero_mul] at hval
        linarith
    rw [temperedGLNabla_neg_add_natCast_eq h0, temperedGLNabla_neg_add_natCast_eq h0,
      temperedGLNabla_neg_add_natCast_eq h0]
    simp only [smul_eq_mul, ← mul_assoc]
    let c := (w' (a + 1 + (m : ℝ)))⁻¹
    have h_eq : (c * B) ^ 2 ≤ (c * A) * (c * C) := by nlinarith [sq_nonneg c]
    dsimp only [c, A, B, C, K] at h_eq
    simpa only [mul_assoc] using h_eq
  rcases sameSignOn_discreteRay_iff.mp ⟨hwne, hwpos⟩ with hp | hn
  · exact hw_pos w hp
  · have h := hw_pos (fun j ↦ -w j) fun j hj ↦ neg_pos.mpr (hn j hj)
    rwa [temperedGLNabla_neg_weight_neg, temperedGLNabla_neg_weight_neg,
      temperedGLNabla_neg_weight_neg] at h

/-- **Jensen fractional sum inequality**: for convex `f : E → ℝ` on a convex set `D ⊆ E`,
`x : ℝ → E` taking values in `D` on `discreteRay (a + 1) ∩ (-∞, k]`, `0 < α`, and same-sign
nonvanishing `w` on `discreteRay a`,
`f ((temperedGLNabla a (-α) w 1 k)⁻¹ • temperedGLNabla a (-α) w x k) ≤`
`(temperedGLNabla a (-α) w 1 k)⁻¹ * temperedGLNabla a (-α) w (fun j ↦ f (x j)) k`. -/
theorem temperedGLNabla_neg_jensen {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    {D : Set E} {f : E → ℝ} (hf : ConvexOn ℝ D f)
    {x : ℝ → E} (hx : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → x j ∈ D) :
    f ((temperedGLNabla a (-α) w (fun _ ↦ (1 : ℝ)) k)⁻¹ • temperedGLNabla a (-α) w x k) ≤
      (temperedGLNabla a (-α) w (fun _ ↦ (1 : ℝ)) k)⁻¹ *
        temperedGLNabla a (-α) w (fun j ↦ f (x j)) k := by
  have hw_pos : ∀ (w' : ℝ → ℝ), (∀ j ∈ DiscreteFractional.discreteRay a, 0 < w' j) →
      f ((temperedGLNabla a (-α) w' (fun _ ↦ (1 : ℝ)) k)⁻¹ • temperedGLNabla a (-α) w' x k) ≤
        (temperedGLNabla a (-α) w' (fun _ ↦ (1 : ℝ)) k)⁻¹ *
          temperedGLNabla a (-α) w' (fun j ↦ f (x j)) k := by
    intro w' hw'
    obtain ⟨m, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hk
    have hw_m_pos : 0 < w' (a + 1 + (m : ℝ)) := hw' _ ⟨m + 1, by push_cast; ring⟩
    let S : ℝ := ∑ r ∈ Finset.range (m + 1),
      (Real.risingPow ((m - r : ℕ) + 1 : ℝ) (α - 1) / Real.Gamma α) * w' (a + 1 + (r : ℝ))
    have hS_pos : 0 < S := Finset.sum_pos'
      (fun r hr ↦ mul_nonneg (sum_kernel_weight_pos h0 m r (Nat.lt_succ_iff.mp
        (Finset.mem_range.mp hr))).le (hw' _ ⟨r + 1, by push_cast; ring⟩).le)
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos m), mul_pos
        (sum_kernel_weight_pos h0 m 0 (Nat.zero_le m)) (hw' _ ⟨0 + 1, by push_cast; ring⟩)⟩
    let lam : ℕ → ℝ := fun r ↦
      S⁻¹ * ((Real.risingPow ((m - r : ℕ) + 1 : ℝ) (α - 1) / Real.Gamma α) * w' (a + 1 + (r : ℝ)))
    have hlam_nn : ∀ r ∈ Finset.range (m + 1), 0 ≤ lam r := fun r hr ↦
      mul_nonneg (inv_nonneg.mpr hS_pos.le) (mul_nonneg (sum_kernel_weight_pos h0 m r
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).le (hw' _ ⟨r + 1, by push_cast; ring⟩).le)
    have hlam_sum : ∑ r ∈ Finset.range (m + 1), lam r = 1 := by
      dsimp [lam]
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ hS_pos.ne'
    have hmem : ∀ r ∈ Finset.range (m + 1), x (a + 1 + (r : ℝ)) ∈ D := fun r hr ↦ by
      have hrle : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      exact hx _ (DiscreteFractional.add_natCast_mem_discreteRay (a + 1) r)
        (by have : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hrle; linarith)
    have hjensen := hf.map_sum_le hlam_nn hlam_sum hmem
    have harg_eq : (temperedGLNabla a (-α) w' (fun _ ↦ (1 : ℝ)) (a + 1 + (m : ℝ)))⁻¹ •
          temperedGLNabla a (-α) w' x (a + 1 + (m : ℝ)) =
        ∑ r ∈ Finset.range (m + 1), lam r • x (a + 1 + (r : ℝ)) := by
      rw [temperedGLNabla_neg_add_natCast_eq h0, temperedGLNabla_neg_add_natCast_eq h0]
      simp only [smul_eq_mul, mul_one]
      change ((w' (a + 1 + (m : ℝ)))⁻¹ * S)⁻¹ •
          ((w' (a + 1 + (m : ℝ)))⁻¹ • ∑ r ∈ Finset.range (m + 1),
            (Real.risingPow ((m - r : ℕ) + 1 : ℝ) (α - 1) / Real.Gamma α) •
              (w' (a + 1 + (r : ℝ)) • x (a + 1 + (r : ℝ)))) =
        ∑ r ∈ Finset.range (m + 1), lam r • x (a + 1 + (r : ℝ))
      have hcoeff : ((w' (a + 1 + (m : ℝ)))⁻¹ * S)⁻¹ * (w' (a + 1 + (m : ℝ)))⁻¹ = S⁻¹ := by
        field_simp [hw_m_pos.ne', hS_pos.ne']
      rw [smul_smul, hcoeff, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [smul_smul, smul_smul, mul_assoc]
    have hrhs_eq : (temperedGLNabla a (-α) w' (fun _ ↦ (1 : ℝ)) (a + 1 + (m : ℝ)))⁻¹ *
          temperedGLNabla a (-α) w' (fun j ↦ f (x j)) (a + 1 + (m : ℝ)) =
        ∑ r ∈ Finset.range (m + 1), lam r * f (x (a + 1 + (r : ℝ))) := by
      rw [temperedGLNabla_neg_add_natCast_eq h0, temperedGLNabla_neg_add_natCast_eq h0]
      simp only [smul_eq_mul, mul_one]
      change ((w' (a + 1 + (m : ℝ)))⁻¹ * S)⁻¹ *
          ((w' (a + 1 + (m : ℝ)))⁻¹ * ∑ r ∈ Finset.range (m + 1),
            (Real.risingPow ((m - r : ℕ) + 1 : ℝ) (α - 1) / Real.Gamma α) *
              (w' (a + 1 + (r : ℝ)) * f (x (a + 1 + (r : ℝ))))) =
        ∑ r ∈ Finset.range (m + 1), lam r * f (x (a + 1 + (r : ℝ)))
      have hcoeff : ((w' (a + 1 + (m : ℝ)))⁻¹ * S)⁻¹ * (w' (a + 1 + (m : ℝ)))⁻¹ = S⁻¹ := by
        field_simp [hw_m_pos.ne', hS_pos.ne']
      rw [← mul_assoc, hcoeff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp [lam]; ring
    rw [harg_eq, hrhs_eq]
    simpa using hjensen
  rcases sameSignOn_discreteRay_iff.mp ⟨hwne, hwpos⟩ with hp | hn
  · exact hw_pos w hp
  · have h := hw_pos (fun j ↦ -w j) fun j hj ↦ neg_pos.mpr (hn j hj)
    have h1' := temperedGLNabla_const_mul_weight (E := ℝ) a (-α) (c := -1) (by norm_num) w
      (fun _ ↦ (1 : ℝ)) k
    have h2' := temperedGLNabla_const_mul_weight (E := E) a (-α) (c := -1) (by norm_num) w x k
    have h3' := temperedGLNabla_const_mul_weight (E := ℝ) a (-α) (c := -1) (by norm_num) w
      (fun j ↦ f (x j)) k
    simp only [neg_one_mul] at h1' h2' h3'
    rw [← h1', ← h2', ← h3'] at h
    exact h

/-- **Hölder fractional sum inequality (`1 < p`)**: for `0 < α`, `u, v : ℝ → ℝ` nonnegative on
`discreteRay (a + 1) ∩ (-∞, k]`, `p.HolderConjugate q`, and same-sign nonvanishing weight `w` on
`discreteRay a`,
`temperedGLNabla a (-α) w (fun j ↦ u j * v j) k ≤`
`(temperedGLNabla a (-α) w (fun j ↦ u j ^ p) k) ^ (1 / p) *`
`(temperedGLNabla a (-α) w (fun j ↦ v j ^ q) k) ^ (1 / q)`. -/
theorem temperedGLNabla_neg_holder_le {a α k p q : ℝ} {w : ℝ → ℝ} (h0 : 0 < α)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    (hpq : p.HolderConjugate q) {u v : ℝ → ℝ}
    (hu : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → 0 ≤ u j)
    (hv : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → 0 ≤ v j) :
    temperedGLNabla a (-α) w (fun j ↦ u j * v j) k ≤
      (temperedGLNabla a (-α) w (fun j ↦ u j ^ p) k) ^ (1 / p) *
        (temperedGLNabla a (-α) w (fun j ↦ v j ^ q) k) ^ (1 / q) := by
  have hw_pos : ∀ (w' : ℝ → ℝ), (∀ j ∈ DiscreteFractional.discreteRay a, 0 < w' j) →
      temperedGLNabla a (-α) w' (fun j ↦ u j * v j) k ≤
        (temperedGLNabla a (-α) w' (fun j ↦ u j ^ p) k) ^ (1 / p) *
          (temperedGLNabla a (-α) w' (fun j ↦ v j ^ q) k) ^ (1 / q) := by
    intro w' hw'
    obtain ⟨m, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hk
    let c : ℝ := (w' (a + 1 + (m : ℝ)))⁻¹
    have hc : 0 < c := inv_pos.mpr (hw' _ ⟨m + 1, by push_cast; ring⟩)
    let K : ℕ → ℝ := fun r ↦
      c * ((Real.risingPow ((m - r : ℕ) + 1 : ℝ) (α - 1) / Real.Gamma α) * w' (a + 1 + (r : ℝ)))
    have hK_nn : ∀ r ∈ Finset.range (m + 1), 0 ≤ K r := fun r hr ↦
      mul_nonneg hc.le (mul_nonneg (sum_kernel_weight_pos h0 m r (Nat.lt_succ_iff.mp
        (Finset.mem_range.mp hr))).le (hw' _ ⟨r + 1, by push_cast; ring⟩).le)
    let f : ℕ → ℝ := fun r ↦ K r ^ (1 / p) * u (a + 1 + (r : ℝ))
    let g : ℕ → ℝ := fun r ↦ K r ^ (1 / q) * v (a + 1 + (r : ℝ))
    have hf_nn : ∀ r ∈ Finset.range (m + 1), 0 ≤ f r := fun r hr ↦ by
      have hrle : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      exact mul_nonneg (Real.rpow_nonneg (hK_nn r hr) _)
        (hu _ (DiscreteFractional.add_natCast_mem_discreteRay (a + 1) r)
          (by have : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hrle; linarith))
    have hg_nn : ∀ r ∈ Finset.range (m + 1), 0 ≤ g r := fun r hr ↦ by
      have hrle : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      exact mul_nonneg (Real.rpow_nonneg (hK_nn r hr) _)
        (hv _ (DiscreteFractional.add_natCast_mem_discreteRay (a + 1) r)
          (by have : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hrle; linarith))
    have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.range (m + 1)) hpq hf_nn hg_nn
    have h1_eq : ∑ r ∈ Finset.range (m + 1), f r * g r =
        temperedGLNabla a (-α) w' (fun j ↦ u j * v j) (a + 1 + (m : ℝ)) := by
      rw [temperedGLNabla_neg_add_natCast_eq h0]
      simp only [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hK_pow : K r ^ (1 / p) * K r ^ (1 / q) = K r := by
        have h1p := hpq.pos
        have h1q := hpq.symm.pos
        rw [← Real.rpow_add' (hK_nn r hr) (by positivity), one_div, one_div,
          hpq.inv_add_inv_eq_one, Real.rpow_one]
      dsimp [f, g]
      calc (K r ^ (1 / p) * u (a + 1 + (r : ℝ))) * (K r ^ (1 / q) * v (a + 1 + (r : ℝ)))
          = (K r ^ (1 / p) * K r ^ (1 / q)) * (u (a + 1 + (r : ℝ)) * v (a + 1 + (r : ℝ))) := by
            ring
        _ = K r * (u (a + 1 + (r : ℝ)) * v (a + 1 + (r : ℝ))) := by rw [hK_pow]
        _ = _ := by dsimp [K, c]; ring
    have h2_eq : ∑ r ∈ Finset.range (m + 1), f r ^ p =
        temperedGLNabla a (-α) w' (fun j ↦ u j ^ p) (a + 1 + (m : ℝ)) := by
      rw [temperedGLNabla_neg_add_natCast_eq h0]
      simp only [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrle : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hu_nn : 0 ≤ u (a + 1 + (r : ℝ)) :=
        hu _ (DiscreteFractional.add_natCast_mem_discreteRay (a + 1) r)
          (by have : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hrle; linarith)
      dsimp [f]
      rw [Real.mul_rpow (Real.rpow_nonneg (hK_nn r hr) _) hu_nn,
        ← Real.rpow_mul (hK_nn r hr), one_div_mul_cancel hpq.pos.ne', Real.rpow_one]
      dsimp [K, c]; ring
    have h3_eq : ∑ r ∈ Finset.range (m + 1), g r ^ q =
        temperedGLNabla a (-α) w' (fun j ↦ v j ^ q) (a + 1 + (m : ℝ)) := by
      rw [temperedGLNabla_neg_add_natCast_eq h0]
      simp only [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrle : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hv_nn : 0 ≤ v (a + 1 + (r : ℝ)) :=
        hv _ (DiscreteFractional.add_natCast_mem_discreteRay (a + 1) r)
          (by have : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hrle; linarith)
      dsimp [g]
      rw [Real.mul_rpow (Real.rpow_nonneg (hK_nn r hr) _) hv_nn,
        ← Real.rpow_mul (hK_nn r hr), one_div_mul_cancel hpq.symm.pos.ne', Real.rpow_one]
      dsimp [K, c]; ring
    simpa [h1_eq, h2_eq, h3_eq] using hhold
  rcases sameSignOn_discreteRay_iff.mp ⟨hwne, hwpos⟩ with hp | hn
  · exact hw_pos w hp
  · have h := hw_pos (fun j ↦ -w j) fun j hj ↦ neg_pos.mpr (hn j hj)
    rwa [temperedGLNabla_neg_weight_neg, temperedGLNabla_neg_weight_neg,
      temperedGLNabla_neg_weight_neg] at h

/-- **Reverse Hölder fractional sum inequality (`0 < p < 1`)**: with `q = p / (p - 1) < 0`
(`1 / p + 1 / q = 1`), for positive sequences `u, v > 0` on `discreteRay (a + 1) ∩ (-∞, k]` and
same-sign nonvanishing weight `w` on `discreteRay a`,
`(temperedGLNabla a (-α) w (fun j ↦ u j ^ p) k) ^ (1 / p) *`
`(temperedGLNabla a (-α) w (fun j ↦ v j ^ q) k) ^ (1 / q) ≤`
`temperedGLNabla a (-α) w (fun j ↦ u j * v j) k`. -/
theorem temperedGLNabla_neg_holder_ge {a α k p q : ℝ} {w : ℝ → ℝ} (h0 : 0 < α)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    (hp0 : 0 < p) (hp1 : p < 1) (hpq : 1 / p + 1 / q = 1) {u v : ℝ → ℝ}
    (hu : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → 0 < u j)
    (hv : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → 0 < v j) :
    (temperedGLNabla a (-α) w (fun j ↦ u j ^ p) k) ^ (1 / p) *
        (temperedGLNabla a (-α) w (fun j ↦ v j ^ q) k) ^ (1 / q) ≤
      temperedGLNabla a (-α) w (fun j ↦ u j * v j) k := by
  let p' : ℝ := 1 / p
  let q' : ℝ := 1 / (1 - p)
  have hpq' : p'.HolderConjugate q' := by
    rw [Real.holderConjugate_iff]
    refine ⟨by dsimp [p']; exact one_lt_one_div hp0 hp1, ?_⟩
    dsimp [p', q']
    field_simp
    ring
  let U : ℝ → ℝ := fun j ↦ (u j * v j) ^ p
  let V : ℝ → ℝ := fun j ↦ v j ^ (-p)
  have hU_nn : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → 0 ≤ U j := fun j hj hjle ↦
    Real.rpow_nonneg (mul_nonneg (hu j hj hjle).le (hv j hj hjle).le) p
  have hV_nn : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → 0 ≤ V j := fun j hj hjle ↦
    Real.rpow_nonneg (hv j hj hjle).le (-p)
  have hhold := temperedGLNabla_neg_holder_le h0 hk hwne hwpos hpq' hU_nn hV_nn
  have hUV_eq : temperedGLNabla a (-α) w (fun j ↦ U j * V j) k =
      temperedGLNabla a (-α) w (fun j ↦ u j ^ p) k := by
    refine temperedGLNabla_congr hk (fun _ _ _ ↦ rfl) fun j hj hjle ↦ ?_
    have huj := hu j hj hjle
    have hvj := hv j hj hjle
    dsimp [U, V]
    rw [Real.mul_rpow huj.le hvj.le, mul_assoc, ← Real.rpow_add hvj, add_neg_cancel,
      Real.rpow_zero, mul_one]
  have hUp'_eq : temperedGLNabla a (-α) w (fun j ↦ U j ^ p') k =
      temperedGLNabla a (-α) w (fun j ↦ u j * v j) k := by
    refine temperedGLNabla_congr hk (fun _ _ _ ↦ rfl) fun j hj hjle ↦ ?_
    have huj := hu j hj hjle
    have hvj := hv j hj hjle
    dsimp [U, p']
    rw [← Real.rpow_mul (mul_nonneg huj.le hvj.le), mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hVq'_eq : temperedGLNabla a (-α) w (fun j ↦ V j ^ q') k =
      temperedGLNabla a (-α) w (fun j ↦ v j ^ q) k := by
    refine temperedGLNabla_congr hk (fun _ _ _ ↦ rfl) fun j hj hjle ↦ ?_
    have hvj := hv j hj hjle
    have hq_exp : (-p) * q' = q := by
      have hq' : q = -(p / (1 - p)) := by
        have h1q : 1 / q = (p - 1) / p := by
          have : 1 / q = 1 - 1 / p := by linarith
          rw [this]; field_simp [hp0.ne']
        have hqne : q ≠ 0 := by
          intro hq0; rw [hq0, div_zero] at h1q
          have h1p : p - 1 = 0 := (div_eq_zero_iff.mp h1q.symm).resolve_right hp0.ne'
          linarith
        have h1 : q * (p - 1) = p := by
          have := congrArg (fun z ↦ q * p * z) h1q
          field_simp [hqne, hp0.ne'] at this
          linarith
        have hpm1 : p - 1 ≠ 0 := by linarith
        have hq_eq : q = p / (p - 1) := (eq_div_iff hpm1).mpr h1
        rw [hq_eq, ← neg_sub (1 : ℝ) p, div_neg]
      dsimp [q']
      rw [hq']
      ring
    dsimp [V]
    rw [← Real.rpow_mul hvj.le, hq_exp]
  rw [hUV_eq, hUp'_eq, hVq'_eq] at hhold
  have hS_pos : ∀ (u' : ℝ → ℝ),
      (∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → 0 < u' j) →
      0 < temperedGLNabla a (-α) w u' k := by
    intro u' hu'
    have hw_pos : ∀ (w' : ℝ → ℝ), (∀ j ∈ DiscreteFractional.discreteRay a, 0 < w' j) →
        0 < temperedGLNabla a (-α) w' u' k := by
      intro w' hw'
      obtain ⟨m, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hk
      rw [temperedGLNabla_neg_add_natCast_eq h0]
      simp only [smul_eq_mul]
      refine mul_pos (inv_pos.mpr (hw' _ ⟨m + 1, by push_cast; ring⟩))
        (Finset.sum_pos' (fun r hr ↦ ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos m), ?_⟩)
      · have hrle : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        exact mul_nonneg (sum_kernel_weight_pos h0 m r hrle).le
          (mul_nonneg (hw' _ ⟨r + 1, by push_cast; ring⟩).le
            (hu' _ (DiscreteFractional.add_natCast_mem_discreteRay (a + 1) r)
              (by have : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hrle; linarith)).le)
      · exact mul_pos (sum_kernel_weight_pos h0 m 0 (Nat.zero_le m))
          (mul_pos (hw' _ ⟨0 + 1, by push_cast; ring⟩)
            (hu' _ (DiscreteFractional.add_natCast_mem_discreteRay (a + 1) 0)
              (by simp)))
    rcases sameSignOn_discreteRay_iff.mp ⟨hwne, hwpos⟩ with hp' | hn
    · exact hw_pos w hp'
    · have h' := hw_pos (fun j ↦ -w j) fun j hj ↦ neg_pos.mpr (hn j hj)
      have hsc := temperedGLNabla_const_mul_weight (E := ℝ) a (-α) (c := -1) (by norm_num) w u' k
      simp only [neg_one_mul] at hsc
      rw [← hsc] at h'
      exact h'
  let A := temperedGLNabla a (-α) w (fun j ↦ u j ^ p) k
  let B := temperedGLNabla a (-α) w (fun j ↦ v j ^ q) k
  let M := temperedGLNabla a (-α) w (fun j ↦ u j * v j) k
  have hA_pos : 0 < A := hS_pos _ fun j hj hjle ↦ Real.rpow_pos_of_pos (hu j hj hjle) p
  have hB_pos : 0 < B := hS_pos _ fun j hj hjle ↦ Real.rpow_pos_of_pos (hv j hj hjle) q
  have hM_pos : 0 < M := hS_pos _ fun j hj hjle ↦ mul_pos (hu j hj hjle) (hv j hj hjle)
  have hpow := Real.rpow_le_rpow hA_pos.le hhold (by positivity : 0 ≤ 1 / p)
  rw [Real.mul_rpow (Real.rpow_nonneg hM_pos.le _) (Real.rpow_nonneg hB_pos.le _),
    ← Real.rpow_mul hM_pos.le, ← Real.rpow_mul hB_pos.le] at hpow
  have hM_exp : (1 / p') * (1 / p) = 1 := by dsimp [p']; field_simp
  have hB_exp : (1 / q') * (1 / p) = -(1 / q) := by
    have hq_exp : 1 / q = 1 - 1 / p := by linarith
    dsimp [q']
    rw [one_div_one_div, hq_exp]
    field_simp [hp0.ne']
    ring
  rw [hM_exp, Real.rpow_one, hB_exp, Real.rpow_neg hB_pos.le] at hpow
  have hB_inv_pos : 0 < B ^ (1 / q) := Real.rpow_pos_of_pos hB_pos _
  have hres := mul_le_mul_of_nonneg_right hpow hB_inv_pos.le
  rw [mul_assoc, inv_mul_cancel₀ hB_inv_pos.ne', mul_one] at hres
  exact hres

/-- **Minkowski fractional sum inequality (`1 ≤ p`)**: for `0 < α`, `1 ≤ p`, nonnegative `u, v` on
`discreteRay (a + 1) ∩ (-∞, k]`, and same-sign nonvanishing `w` on `discreteRay a`,
`(temperedGLNabla a (-α) w (fun j ↦ (u j + v j) ^ p) k) ^ (1 / p) ≤`
`(temperedGLNabla a (-α) w (fun j ↦ u j ^ p) k) ^ (1 / p) +`
`(temperedGLNabla a (-α) w (fun j ↦ v j ^ p) k) ^ (1 / p)`. -/
theorem temperedGLNabla_neg_minkowski_le {a α k p : ℝ} {w : ℝ → ℝ} (h0 : 0 < α)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    (hp : 1 ≤ p) {u v : ℝ → ℝ}
    (hu : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → 0 ≤ u j)
    (hv : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → 0 ≤ v j) :
    (temperedGLNabla a (-α) w (fun j ↦ (u j + v j) ^ p) k) ^ (1 / p) ≤
      (temperedGLNabla a (-α) w (fun j ↦ u j ^ p) k) ^ (1 / p) +
        (temperedGLNabla a (-α) w (fun j ↦ v j ^ p) k) ^ (1 / p) := by
  have hw_pos : ∀ (w' : ℝ → ℝ), (∀ j ∈ DiscreteFractional.discreteRay a, 0 < w' j) →
      (temperedGLNabla a (-α) w' (fun j ↦ (u j + v j) ^ p) k) ^ (1 / p) ≤
        (temperedGLNabla a (-α) w' (fun j ↦ u j ^ p) k) ^ (1 / p) +
          (temperedGLNabla a (-α) w' (fun j ↦ v j ^ p) k) ^ (1 / p) := by
    intro w' hw'
    obtain ⟨m, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hk
    let c : ℝ := (w' (a + 1 + (m : ℝ)))⁻¹
    have hc : 0 < c := inv_pos.mpr (hw' _ ⟨m + 1, by push_cast; ring⟩)
    let K : ℕ → ℝ := fun r ↦
      c * ((Real.risingPow ((m - r : ℕ) + 1 : ℝ) (α - 1) / Real.Gamma α) * w' (a + 1 + (r : ℝ)))
    have hK_nn : ∀ r ∈ Finset.range (m + 1), 0 ≤ K r := fun r hr ↦
      mul_nonneg hc.le (mul_nonneg (sum_kernel_weight_pos h0 m r (Nat.lt_succ_iff.mp
        (Finset.mem_range.mp hr))).le (hw' _ ⟨r + 1, by push_cast; ring⟩).le)
    let f : ℕ → ℝ := fun r ↦ K r ^ (1 / p) * u (a + 1 + (r : ℝ))
    let g : ℕ → ℝ := fun r ↦ K r ^ (1 / p) * v (a + 1 + (r : ℝ))
    have hf_nn : ∀ r ∈ Finset.range (m + 1), 0 ≤ f r := fun r hr ↦ by
      have hrle : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      exact mul_nonneg (Real.rpow_nonneg (hK_nn r hr) _)
        (hu _ (DiscreteFractional.add_natCast_mem_discreteRay (a + 1) r)
          (by have : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hrle; linarith))
    have hg_nn : ∀ r ∈ Finset.range (m + 1), 0 ≤ g r := fun r hr ↦ by
      have hrle : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      exact mul_nonneg (Real.rpow_nonneg (hK_nn r hr) _)
        (hv _ (DiscreteFractional.add_natCast_mem_discreteRay (a + 1) r)
          (by have : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hrle; linarith))
    have hmink := Real.Lp_add_le_of_nonneg (s := Finset.range (m + 1)) hp hf_nn hg_nn
    have hsum_eq (h : ℝ → ℝ) (hh_nn : ∀ j ∈ DiscreteFractional.discreteRay (a + 1),
        j ≤ a + 1 + (m : ℝ) → 0 ≤ h j) :
        ∑ r ∈ Finset.range (m + 1), (K r ^ (1 / p) * h (a + 1 + (r : ℝ))) ^ p =
          temperedGLNabla a (-α) w' (fun j ↦ h j ^ p) (a + 1 + (m : ℝ)) := by
      rw [temperedGLNabla_neg_add_natCast_eq h0]
      simp only [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrle : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hhr := hh_nn _ (DiscreteFractional.add_natCast_mem_discreteRay (a + 1) r)
        (by have : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hrle; linarith)
      rw [Real.mul_rpow (Real.rpow_nonneg (hK_nn r hr) _) hhr,
        ← Real.rpow_mul (hK_nn r hr), one_div_mul_cancel (by linarith), Real.rpow_one]
      dsimp [K, c]; ring
    have hfg_eq : ∑ r ∈ Finset.range (m + 1), (f r + g r) ^ p =
        temperedGLNabla a (-α) w' (fun j ↦ (u j + v j) ^ p) (a + 1 + (m : ℝ)) := by
      have hsum_add : (fun r ↦ (f r + g r) ^ p) =
          fun r ↦ (K r ^ (1 / p) * (u (a + 1 + (r : ℝ)) + v (a + 1 + (r : ℝ)))) ^ p := by
        ext r; dsimp [f, g]; ring_nf
      rw [hsum_add]
      exact hsum_eq (fun j ↦ u j + v j) fun j hj hjle ↦ add_nonneg (hu j hj hjle) (hv j hj hjle)
    rw [hfg_eq, hsum_eq u hu, hsum_eq v hv] at hmink
    exact hmink
  rcases sameSignOn_discreteRay_iff.mp ⟨hwne, hwpos⟩ with hp' | hn
  · exact hw_pos w hp'
  · have h := hw_pos (fun j ↦ -w j) fun j hj ↦ neg_pos.mpr (hn j hj)
    have hc (f : ℝ → ℝ) : temperedGLNabla a (-α) (fun j ↦ -w j) f k =
        temperedGLNabla a (-α) w f k := by
      have hsc := temperedGLNabla_const_mul_weight (E := ℝ) a (-α) (c := -1) (by norm_num) w f k
      simpa using hsc.symm
    rwa [hc, hc, hc] at h

/-- **Reverse Minkowski fractional sum inequality (`0 < p < 1`)**: for `0 < α`, `0 < p < 1`,
positive `u, v` on `discreteRay (a + 1) ∩ (-∞, k]`, and same-sign nonvanishing `w` on
`discreteRay a`,
`(temperedGLNabla a (-α) w (fun j ↦ u j ^ p) k) ^ (1 / p) +`
`(temperedGLNabla a (-α) w (fun j ↦ v j ^ p) k) ^ (1 / p) ≤`
`(temperedGLNabla a (-α) w (fun j ↦ (u j + v j) ^ p) k) ^ (1 / p)`. -/
theorem temperedGLNabla_neg_minkowski_ge {a α k p : ℝ} {w : ℝ → ℝ} (h0 : 0 < α)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    (hp0 : 0 < p) (hp1 : p < 1) {u v : ℝ → ℝ}
    (hu : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → 0 < u j)
    (hv : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → 0 < v j) :
    (temperedGLNabla a (-α) w (fun j ↦ u j ^ p) k) ^ (1 / p) +
        (temperedGLNabla a (-α) w (fun j ↦ v j ^ p) k) ^ (1 / p) ≤
      (temperedGLNabla a (-α) w (fun j ↦ (u j + v j) ^ p) k) ^ (1 / p) := by
  let q : ℝ := p / (p - 1)
  have hpm1 : p - 1 ≠ 0 := by linarith
  have hpq : 1 / p + 1 / q = 1 := by
    dsimp [q]
    field_simp [hp0.ne', hpm1]
    ring
  have huv_pos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → 0 < u j + v j :=
    fun j hj hjle ↦ add_pos (hu j hj hjle) (hv j hj hjle)
  have h1 := temperedGLNabla_neg_holder_ge h0 hk hwne hwpos hp0 hp1 hpq hu
    (fun j hj hjle ↦ Real.rpow_pos_of_pos (huv_pos j hj hjle) (p - 1))
  have h2 := temperedGLNabla_neg_holder_ge h0 hk hwne hwpos hp0 hp1 hpq hv
    (fun j hj hjle ↦ Real.rpow_pos_of_pos (huv_pos j hj hjle) (p - 1))
  have hq_exp : (p - 1) * q = p := by
    dsimp [q]; field_simp [hpm1]
  have hcongr_pow :
      temperedGLNabla a (-α) w (fun j ↦ ((u j + v j) ^ (p - 1)) ^ q) k =
        temperedGLNabla a (-α) w (fun j ↦ (u j + v j) ^ p) k := by
    refine temperedGLNabla_congr hk (fun _ _ _ ↦ rfl) fun j hj hjle ↦ ?_
    rw [← Real.rpow_mul (huv_pos j hj hjle).le, hq_exp]
  rw [hcongr_pow] at h1 h2
  have hS_pos : ∀ (u' : ℝ → ℝ),
      (∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → 0 < u' j) →
      0 < temperedGLNabla a (-α) w u' k := by
    intro u' hu'
    have hw_pos : ∀ (w' : ℝ → ℝ), (∀ j ∈ DiscreteFractional.discreteRay a, 0 < w' j) →
        0 < temperedGLNabla a (-α) w' u' k := by
      intro w' hw'
      obtain ⟨m, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hk
      rw [temperedGLNabla_neg_add_natCast_eq h0]
      simp only [smul_eq_mul]
      refine mul_pos (inv_pos.mpr (hw' _ ⟨m + 1, by push_cast; ring⟩))
        (Finset.sum_pos' (fun r hr ↦ ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos m), ?_⟩)
      · have hrle : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        exact mul_nonneg (sum_kernel_weight_pos h0 m r hrle).le
          (mul_nonneg (hw' _ ⟨r + 1, by push_cast; ring⟩).le
            (hu' _ (DiscreteFractional.add_natCast_mem_discreteRay (a + 1) r)
              (by have : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hrle; linarith)).le)
      · exact mul_pos (sum_kernel_weight_pos h0 m 0 (Nat.zero_le m))
          (mul_pos (hw' _ ⟨0 + 1, by push_cast; ring⟩)
            (hu' _ (DiscreteFractional.add_natCast_mem_discreteRay (a + 1) 0)
              (by simp)))
    rcases sameSignOn_discreteRay_iff.mp ⟨hwne, hwpos⟩ with hp' | hn
    · exact hw_pos w hp'
    · have h' := hw_pos (fun j ↦ -w j) fun j hj ↦ neg_pos.mpr (hn j hj)
      have hsc := temperedGLNabla_const_mul_weight (E := ℝ) a (-α) (c := -1) (by norm_num) w u' k
      simp only [neg_one_mul] at hsc
      rw [← hsc] at h'
      exact h'
  let S := temperedGLNabla a (-α) w (fun j ↦ (u j + v j) ^ p) k
  have hS_gt0 : 0 < S := hS_pos _ fun j hj hjle ↦ Real.rpow_pos_of_pos (huv_pos j hj hjle) p
  have hrhs_add :
      temperedGLNabla a (-α) w (fun j ↦ u j * (u j + v j) ^ (p - 1)) k +
        temperedGLNabla a (-α) w (fun j ↦ v j * (u j + v j) ^ (p - 1)) k = S := by
    rw [← temperedGLNabla_add]
    refine temperedGLNabla_congr hk (fun _ _ _ ↦ rfl) fun j hj hjle ↦ ?_
    have hpos := huv_pos j hj hjle
    calc u j * (u j + v j) ^ (p - 1) + v j * (u j + v j) ^ (p - 1)
        = (u j + v j) * (u j + v j) ^ (p - 1) := by ring
      _ = (u j + v j) ^ (1 : ℝ) * (u j + v j) ^ (p - 1) := by rw [Real.rpow_one]
      _ = (u j + v j) ^ (1 + (p - 1)) := by rw [← Real.rpow_add hpos]
      _ = (u j + v j) ^ p := by ring_nf
  have hsum12 := add_le_add h1 h2
  rw [hrhs_add, ← add_mul] at hsum12
  have hSq_pos : 0 < S ^ (-(1 / q)) := Real.rpow_pos_of_pos hS_gt0 _
  have hmul := mul_le_mul_of_nonneg_right hsum12 hSq_pos.le
  have hexp_1q : 1 / q + (-(1 / q)) = 0 := by ring
  have hexp_S : 1 + (-(1 / q)) = 1 / p := by linarith
  rw [mul_assoc, ← Real.rpow_add hS_gt0, hexp_1q, Real.rpow_zero, mul_one,
    ← Real.rpow_one S, Real.rpow_one] at hmul
  calc (temperedGLNabla a (-α) w (fun j ↦ u j ^ p) k) ^ (1 / p) +
        (temperedGLNabla a (-α) w (fun j ↦ v j ^ p) k) ^ (1 / p)
      ≤ S * S ^ (-(1 / q)) := hmul
    _ = S ^ (1 : ℝ) * S ^ (-(1 / q)) := by rw [Real.rpow_one]
    _ = S ^ (1 + (-(1 / q))) := by rw [← Real.rpow_add hS_gt0]
    _ = S ^ (1 / p) := by rw [hexp_S]

/-- **`n`-sequence Minkowski fractional sum inequality (`1 ≤ p`)**: for `n ≥ 1`, `0 < α`, `1 ≤ p`,
nonnegative `u 0, ..., u (n - 1)` on `discreteRay (a + 1) ∩ (-∞, k]`, and same-sign nonvanishing
`w` on `discreteRay a`,
`(temperedGLNabla a (-α) w (fun j ↦ (∑ i ∈ Finset.range n, u i j) ^ p) k) ^ (1 / p) ≤`
`∑ i ∈ Finset.range n, (temperedGLNabla a (-α) w (fun j ↦ u i j ^ p) k) ^ (1 / p)`. -/
theorem temperedGLNabla_neg_minkowski_finset_le {a α k p : ℝ} {w : ℝ → ℝ} (h0 : 0 < α)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    (hp : 1 ≤ p) (n : ℕ) (hn : 1 ≤ n) (u : ℕ → ℝ → ℝ)
    (hu : ∀ i ∈ Finset.range n, ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → 0 ≤ u i j) :
    (temperedGLNabla a (-α) w (fun j ↦ (∑ i ∈ Finset.range n, u i j) ^ p) k) ^ (1 / p) ≤
      ∑ i ∈ Finset.range n, (temperedGLNabla a (-α) w (fun j ↦ u i j ^ p) k) ^ (1 / p) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hu_m : ∀ i ∈ Finset.range m, ∀ j ∈ DiscreteFractional.discreteRay (a + 1),
        j ≤ k → 0 ≤ u i j := fun i hi j hj hjle ↦
      hu i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))) j hj hjle
    have hsum_nn : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k →
        0 ≤ ∑ i ∈ Finset.range m, u i j := fun j hj hjle ↦
      Finset.sum_nonneg fun i hi ↦ hu_m i hi j hj hjle
    have hum_nn : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → 0 ≤ u m j :=
      hu m (Finset.mem_range.mpr (Nat.lt_succ_self m))
    have h2 := temperedGLNabla_neg_minkowski_le h0 hk hwne hwpos hp hsum_nn hum_nn
    have hfun : (fun j ↦ (∑ i ∈ Finset.range (m + 1), u i j) ^ p) =
        fun j ↦ ((∑ i ∈ Finset.range m, u i j) + u m j) ^ p := by
      ext j; rw [Finset.sum_range_succ]
    rw [hfun, Finset.sum_range_succ]
    exact h2.trans (add_le_add_left (ih hu_m) _)

/-- **`n`-sequence reverse Minkowski fractional sum inequality (`0 < p < 1`)**: for `n ≥ 1`,
`0 < α`, `0 < p < 1`, positive `u 0, ..., u (n - 1)` on `discreteRay (a + 1) ∩ (-∞, k]`, and
same-sign nonvanishing `w` on `discreteRay a`,
`∑ i ∈ Finset.range n, (temperedGLNabla a (-α) w (fun j ↦ u i j ^ p) k) ^ (1 / p) ≤`
`(temperedGLNabla a (-α) w (fun j ↦ (∑ i ∈ Finset.range n, u i j) ^ p) k) ^ (1 / p)`. -/
theorem temperedGLNabla_neg_minkowski_finset_ge {a α k p : ℝ} {w : ℝ → ℝ} (h0 : 0 < α)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) (hn : 1 ≤ n) (u : ℕ → ℝ → ℝ)
    (hu : ∀ i ∈ Finset.range n, ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → 0 < u i j) :
    ∑ i ∈ Finset.range n, (temperedGLNabla a (-α) w (fun j ↦ u i j ^ p) k) ^ (1 / p) ≤
      (temperedGLNabla a (-α) w (fun j ↦ (∑ i ∈ Finset.range n, u i j) ^ p) k) ^ (1 / p) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hu_m : ∀ i ∈ Finset.range m, ∀ j ∈ DiscreteFractional.discreteRay (a + 1),
        j ≤ k → 0 < u i j := fun i hi j hj hjle ↦
      hu i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))) j hj hjle
    have hsum_pos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k →
        0 < ∑ i ∈ Finset.range m, u i j := fun j hj hjle ↦
      Finset.sum_pos (fun i hi ↦ hu_m i hi j hj hjle) ⟨0, Finset.mem_range.mpr (by omega)⟩
    have hum_pos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → 0 < u m j :=
      hu m (Finset.mem_range.mpr (Nat.lt_succ_self m))
    have h2 := temperedGLNabla_neg_minkowski_ge h0 hk hwne hwpos hp0 hp1 hsum_pos hum_pos
    have hfun : (fun j ↦ (∑ i ∈ Finset.range (m + 1), u i j) ^ p) =
        fun j ↦ ((∑ i ∈ Finset.range m, u i j) + u m j) ^ p := by
      ext j; rw [Finset.sum_range_succ]
    rw [hfun, Finset.sum_range_succ]
    exact (add_le_add_left (ih hu_m) _).trans h2

/-- Counterexample showing that replacing the second tempered fractional sum on the right-hand side
of the Minkowski fractional sum inequality by an untempered Grünwald--Letnikov fractional sum yields
false inequalities for both `1 ≤ p` (`p = 2`) and `0 < p < 1` (`p = 1 / 2`). -/
theorem not_temperedGLNabla_neg_minkowski_untempered_second_term :
    (∃ a α k p : ℝ, ∃ w u v : ℝ → ℝ, 0 < α ∧ k ∈ DiscreteFractional.discreteRay (a + 1) ∧
      (∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0) ∧
      (∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j) ∧
      1 ≤ p ∧
      (∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → 0 < u j) ∧
      (∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → 0 < v j) ∧
      (temperedGLNabla a (-α) w (fun j ↦ u j ^ p) k) ^ (1 / p) +
          (glNabla a (-α) (fun j ↦ v j ^ p) k) ^ (1 / p) <
        (temperedGLNabla a (-α) w (fun j ↦ (u j + v j) ^ p) k) ^ (1 / p)) ∧
    (∃ a α k p : ℝ, ∃ w u v : ℝ → ℝ, 0 < α ∧ k ∈ DiscreteFractional.discreteRay (a + 1) ∧
      (∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0) ∧
      (∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j) ∧
      0 < p ∧ p < 1 ∧
      (∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → 0 < u j) ∧
      (∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → 0 < v j) ∧
      (temperedGLNabla a (-α) w (fun j ↦ (u j + v j) ^ p) k) ^ (1 / p) <
        (temperedGLNabla a (-α) w (fun j ↦ u j ^ p) k) ^ (1 / p) +
          (glNabla a (-α) (fun j ↦ v j ^ p) k) ^ (1 / p)) := by
  constructor
  · refine ⟨0, 1, 2, 2, fun j ↦ if j ≤ 1 then 10 else 1, fun _ ↦ 1,
      fun j ↦ if j ≤ 1 then 10 else 1, by norm_num, ⟨1, by ring⟩, ?_, ?_, by norm_num,
      fun _ _ _ ↦ by norm_num, fun j _ _ ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩
    · intro j _; dsimp only; split_ifs <;> norm_num
    · intro j _; dsimp only; split_ifs <;> norm_num
    · have h1_eq : temperedGLNabla 0 (-1) (fun j ↦ if j ≤ 1 then 10 else 1)
          (fun _ ↦ (1 : ℝ) ^ (2 : ℝ)) 2 = 11 := by
        rw [show (2 : ℝ) = 0 + 1 + ((1 : ℕ) : ℝ) by norm_num,
          temperedGLNabla_neg_add_natCast_eq (E := ℝ) (a := 0) (α := 1) (by norm_num) _ 1]
        simp [Finset.sum_range_succ, Real.risingPow_zero, Real.Gamma_one]
        norm_num
      have h2_eq : glNabla 0 (-1) (fun j ↦ (if j ≤ 1 then (10 : ℝ) else 1) ^ (2 : ℝ)) 2 = 101 := by
        rw [glNabla_eq_raySum_risingPow (a := 0) (α := -1)
          (by rw [neg_neg, Real.Gamma_one]; norm_num) ⟨1, by ring⟩]
        rw [show (2 : ℝ) = (0 + 1) + ((1 : ℕ) : ℝ) by norm_num,
          DiscreteFractional.raySum_add_natCast]
        simp [Finset.sum_range_succ, Real.risingPow_zero, Real.Gamma_one]
        norm_num
      have h3_eq : temperedGLNabla 0 (-1) (fun j ↦ if j ≤ 1 then 10 else 1)
          (fun j ↦ ((1 : ℝ) + if j ≤ 1 then 10 else 1) ^ (2 : ℝ)) 2 = 1214 := by
        rw [show (2 : ℝ) = 0 + 1 + ((1 : ℕ) : ℝ) by norm_num,
          temperedGLNabla_neg_add_natCast_eq (E := ℝ) (a := 0) (α := 1) (by norm_num) _ 1]
        simp [Finset.sum_range_succ, Real.risingPow_zero, Real.Gamma_one]
        norm_num
      rw [h1_eq, h2_eq, h3_eq]
      have hlt1 : (11 : ℝ) ^ (1 / 2 : ℝ) < 4 := by
        rw [← Real.sqrt_eq_rpow]
        exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      have hlt2 : (101 : ℝ) ^ (1 / 2 : ℝ) < 11 := by
        rw [← Real.sqrt_eq_rpow]
        exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      have hlt3 : (15 : ℝ) < (1214 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      linarith
  · refine ⟨0, 1, 2, 1 / 2, fun j ↦ if j ≤ 1 then 1 else 10, fun _ ↦ 1,
      fun j ↦ if j ≤ 1 then 100 else 1, by norm_num, ⟨1, by ring⟩, ?_, ?_, by norm_num,
      by norm_num, fun _ _ _ ↦ by norm_num, fun j _ _ ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩
    · intro j _; dsimp only; split_ifs <;> norm_num
    · intro j _; dsimp only; split_ifs <;> norm_num
    · have h1_eq : temperedGLNabla 0 (-1) (fun j ↦ if j ≤ 1 then 1 else 10)
          (fun _ ↦ (1 : ℝ) ^ (1 / 2 : ℝ)) 2 = 11 / 10 := by
        rw [show (2 : ℝ) = 0 + 1 + ((1 : ℕ) : ℝ) by norm_num,
          temperedGLNabla_neg_add_natCast_eq (E := ℝ) (a := 0) (α := 1) (by norm_num) _ 1]
        simp [Finset.sum_range_succ, Real.risingPow_zero, Real.Gamma_one]
        norm_num
      have h2_eq : glNabla 0 (-1) (fun j ↦ (if j ≤ 1 then (100 : ℝ) else 1) ^ (1 / 2 : ℝ)) 2 =
          11 := by
        rw [glNabla_eq_raySum_risingPow (a := 0) (α := -1)
          (by rw [neg_neg, Real.Gamma_one]; norm_num) ⟨1, by ring⟩]
        rw [show (2 : ℝ) = (0 + 1) + ((1 : ℕ) : ℝ) by norm_num,
          DiscreteFractional.raySum_add_natCast]
        simp [Finset.sum_range_succ, Real.risingPow_zero, Real.Gamma_one]
        norm_num [show ((1 + 1 : ℝ)⁻¹ : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      have h3_eq : temperedGLNabla 0 (-1) (fun j ↦ if j ≤ 1 then 1 else 10)
          (fun j ↦ ((1 : ℝ) + if j ≤ 1 then 100 else 1) ^ (1 / 2 : ℝ)) 2 =
          (Real.sqrt 101 + 10 * Real.sqrt 2) / 10 := by
        rw [show (2 : ℝ) = 0 + 1 + ((1 : ℕ) : ℝ) by norm_num,
          temperedGLNabla_neg_add_natCast_eq (E := ℝ) (a := 0) (α := 1) (by norm_num) _ 1]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
          Nat.cast_one, Nat.sub_self, Nat.sub_zero, Real.Gamma_one, div_one, smul_eq_mul, one_div]
        rw [show ((1 + 1 : ℝ)⁻¹ : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
          ← Real.sqrt_eq_rpow]
        norm_num
        ring
      rw [h1_eq, h2_eq, h3_eq]
      have h_sqrt101 : Real.sqrt 101 < 11 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      have h_sqrt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      have h_lhs_bd : (Real.sqrt 101 + 10 * Real.sqrt 2) / 10 < 4 := by linarith
      have h_p_inv : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
      rw [h_p_inv, Real.rpow_two, Real.rpow_two, Real.rpow_two]
      have hpos_sum : 0 ≤ (Real.sqrt 101 + 10 * Real.sqrt 2) / 10 := by positivity
      have hsq_lhs : ((Real.sqrt 101 + 10 * Real.sqrt 2) / 10) ^ 2 < 16 := by nlinarith
      linarith [show (121 : ℝ) < (11 / 10 : ℝ) ^ 2 + 11 ^ 2 by norm_num]

end BoundsCauchyJensenHolderMinkowski

end Papers.arxiv_2212_04104
