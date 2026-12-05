module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Pebody, "Extension of a Method of
   Gilmer", arXiv:2211.13139, https://arxiv.org/abs/2211.13139. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13139.JointEntropy
public import Papers.arxiv_2211_13139.Monotonicity

import Mathlib.Analysis.Convex.Jensen

/-!
# Section 2 Main Lemmas on Binary Entropy Ratios

This module formalizes Section 2 of Luke Pebody's *Extension of a method of Gilmer*
(`arXiv:2211.13139v1`, `GilmerPaper.tex`), together with the golden-ratio quotient bounds and the
boundary equality witness for the inverse quotient map `binEntropyDivInv`. All results hold under
standard Lean axioms.

## Main declarations

* `sum_binEntropy_mul_ge_of_weighted_ge`: rewritten main lemma, proving that for weights `p i ≥
  0` summing to `1` and `w i ∈ [0, 1]` with
  mean `∑ i, p i * w i ≥ β` where `(√5 - 1) / 2 ≤ β < 1`,
  `∑ i, ∑ j, p i * p j * H(w i * w j) ≥ (H(β^2) / H(β)) * ∑ i, p i * H(w i)`.
* `Papers.arxiv_2211_13139.sum_binEntropy_union_prob_ge`: main lemma, proving
  that for weights `p i ≥ 0` summing to `1` and `v i ∈ [0, 1]` with `∑ i, p i * v i ≤ α` where
  `0 < α ≤ (3 - √5) / 2`,
  `∑ i, ∑ j, p i * p j * H(v i + v j - v i * v j) ≥ (H(2α - α^2) / H(α)) * ∑ i, p i * H(v i)`.
* `Papers.arxiv_2211_13139.one_lt_binEntropy_two_mul_sub_sq_div`,
  `Papers.arxiv_2211_13139.one_le_binEntropy_two_mul_sub_sq_div`, and
  `Papers.arxiv_2211_13139.binEntropy_two_mul_sub_sq_div_at_threshold`: lower bounds `> 1`,
  `≥ 1`, and threshold equality `= 1` for `H(2α - α^2) / H(α)` on `(0, (3 - √5) / 2]`.
* `Papers.arxiv_2211_13139.one_lt_binEntropy_sq_div` and
  `Papers.arxiv_2211_13139.one_le_binEntropy_sq_div`: dual lower bounds `> 1` and `≥ 1` for
  `H(β^2) / H(β)` on `((√5 - 1) / 2, 1)` and `[(√5 - 1) / 2, 1)`.
* `Papers.arxiv_2211_13139.binEntropy_sq_div_lt_one` and
  `Papers.arxiv_2211_13139.binEntropy_sq_div_nonneg`: bounds `0 ≤ H(α^2) / H(α) < 1` on
  `(0, (3 - √5) / 2]`.
* `Papers.arxiv_2211_13139.exists_eq_binEntropyDivInv_at_binEntropy`: boundary witness showing
  that `binEntropyDivInv (u / t) = t` can occur with equality when `u = H(t)`.
* `Papers.arxiv_2211_13139.exists_nondegenerate_main_lemma_witness`: unconditional
  non-degenerate `Fin 2` joint-hypothesis witness showing that the hypotheses and conclusions of
  `\label{L:main}` (`sum_binEntropy_union_prob_ge`) and `\label{L:main2}`
  (`sum_binEntropy_mul_ge_of_weighted_ge`) are jointly satisfiable on non-constant inputs.

## Source correspondence

* `GilmerPaper.tex` (`arXiv:2211.13139v1`):
  * `\label{L:main2}` (`GilmerPaper.tex:79-83`, proof `258-281`):
    `sum_binEntropy_mul_ge_of_weighted_ge`.
  * `\label{L:main}` (`GilmerPaper.tex:66-70`): `sum_binEntropy_union_prob_ge`.

## Formalization notes

* In the proof of `\label{L:main2}` (`GilmerPaper.tex:268`), the text writes `f(v) = u / t ≤
  H(t) / t = f(t)` and concludes `t < v`; at `u = H(t)` equality `t = v` holds (witnessed by
  `exists_eq_binEntropyDivInv_at_binEntropy`), and `u = 0` or `t = 1` are handled separately.
-/

public section

namespace Papers.arxiv_2211_13139

open Filter Set Real
open scoped BigOperators

/-! ### Golden-ratio threshold and convex-sum helpers -/

private lemma sqrt_five_gt : (11 / 5 : ℝ) < sqrt 5 :=
  lt_sqrt_of_sq_lt (by norm_num)

private lemma sqrt_five_lt : sqrt 5 < 9 / 4 :=
  (sqrt_lt' (by norm_num)).mpr (by norm_num)

private lemma golden_pos : (0 : ℝ) < (sqrt 5 - 1) / 2 := by
  linarith [sqrt_five_gt]

private lemma three_sub_sqrt_five_div_two_pos : (0 : ℝ) < (3 - sqrt 5) / 2 := by
  linarith [sqrt_five_lt]

private lemma three_sub_sqrt_five_div_two_lt_one : (3 - sqrt 5) / 2 < (1 : ℝ) := by
  linarith [sqrt_five_gt]

private lemma sum_binEntropy_nonneg {ι : Type*} [Fintype ι] {p w : ι → ℝ}
    (hp₀ : ∀ i, 0 ≤ p i) (hw : ∀ i, w i ∈ Icc (0 : ℝ) 1) :
    0 ≤ ∑ i, p i * binEntropy (w i) :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp₀ i) (binEntropy_nonneg (hw i).1 (hw i).2)

private lemma sum_binEntropy_mul_nonneg {ι : Type*} [Fintype ι] {p w : ι → ℝ}
    (hp₀ : ∀ i, 0 ≤ p i) (hw : ∀ i, w i ∈ Icc (0 : ℝ) 1) :
    0 ≤ ∑ i, ∑ j, p i * p j * binEntropy (w i * w j) := by
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  have hwij : w i * w j ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (hw i).1 (hw j).1, (mul_le_of_le_one_left (hw j).1 (hw i).2).trans (hw j).2⟩
  exact mul_nonneg (mul_nonneg (hp₀ i) (hp₀ j)) (binEntropy_nonneg hwij.1 hwij.2)

private lemma sum_mul_le_one {ι : Type*} [Fintype ι] {p w : ι → ℝ}
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) (hw : ∀ i, w i ∈ Icc (0 : ℝ) 1) :
    ∑ i, p i * w i ≤ 1 := by
  calc
    ∑ i, p i * w i ≤ ∑ i, p i * 1 :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hw i).2 (hp₀ i)
    _ = 1 := by simp [hp₁]

private lemma sum_binEntropy_eq_zero_of_sum_mul_eq_one {ι : Type*} [Fintype ι] {p w : ι → ℝ}
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) (hw : ∀ i, w i ∈ Icc (0 : ℝ) 1)
    (ht₁ : ∑ i, p i * w i = 1) :
    ∑ i, p i * binEntropy (w i) = 0 := by
  have hdiff : ∑ i, p i * (1 - w i) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hp₁, ht₁, sub_self]
  have hterm : ∀ i ∈ Finset.univ, p i * (1 - w i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hp₀ i) (sub_nonneg.mpr (hw i).2)).mp hdiff
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rcases mul_eq_zero.mp (hterm i hi) with hp0 | hw1
  · simp [hp0]
  · rw [← sub_eq_zero.mp hw1, binEntropy_one, mul_zero]

private lemma sum_binEntropy_le_binEntropy_sum_mul {ι : Type*} [Fintype ι] {p w : ι → ℝ}
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) (hw : ∀ i, w i ∈ Icc (0 : ℝ) 1) :
    ∑ i, p i * binEntropy (w i) ≤ binEntropy (∑ i, p i * w i) := by
  simpa only [smul_eq_mul] using
    strictConcave_binEntropy.concaveOn.le_map_sum
      (fun i _ ↦ hp₀ i) hp₁ (fun i _ ↦ hw i)

/-! ### Section 2 main lemmas (`\label{L:main2}` and `\label{L:main}`) -/

/-- Rewritten main lemma: for weights `p i ≥ 0` summing to `1` and
`w i ∈ [0, 1]` with `∑ i, p i * w i ≥ β` where `(√5 - 1)/2 ≤ β < 1`,
`∑ i, ∑ j, p i * p j * H(w i * w j) ≥ (H(β^2) / H(β)) * ∑ i, p i * H(w i)`. -/
theorem sum_binEntropy_mul_ge_of_weighted_ge
    {ι : Type*} [Fintype ι] {p w : ι → ℝ}
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1)
    {β : ℝ} (hβ₀ : (Real.sqrt 5 - 1) / 2 ≤ β) (hβ₁ : β < 1)
    (hmean : β ≤ ∑ i, p i * w i) :
    Real.binEntropy (β ^ 2) / Real.binEntropy β * ∑ i, p i * Real.binEntropy (w i) ≤
      ∑ i, ∑ j, p i * p j * Real.binEntropy (w i * w j) := by
  set t : ℝ := ∑ i, p i * w i
  set u : ℝ := ∑ i, p i * binEntropy (w i)
  have hβ_pos : 0 < β := golden_pos.trans_le hβ₀
  have ht_pos : 0 < t := hβ_pos.trans_le hmean
  have ht_le : t ≤ 1 := sum_mul_le_one hp₀ hp₁ hw
  have hu_nonneg : 0 ≤ u := sum_binEntropy_nonneg hp₀ hw
  rcases hu_nonneg.eq_or_lt with hu_zero | hu_pos
  · rw [← hu_zero, mul_zero]
    exact sum_binEntropy_mul_nonneg hp₀ hw
  · have ht_lt : t < 1 := by
      refine lt_of_le_of_ne ht_le fun ht1 ↦ ?_
      have hu0 : u = 0 := sum_binEntropy_eq_zero_of_sum_mul_eq_one hp₀ hp₁ hw ht1
      linarith
    have hut : u ≤ binEntropy t := sum_binEntropy_le_binEntropy_sum_mul hp₀ hp₁ hw
    set v : ℝ := binEntropyDivInv (u / t)
    have hut_pos : 0 < u / t := div_pos hu_pos ht_pos
    have hv_mem : v ∈ Ioo (0 : ℝ) 1 := binEntropyDivInv_mem_Ioo hut_pos
    have hv_div : binEntropy v / v = u / t := by
      rw [← binEntropyDiv_def]
      exact binEntropyDiv_binEntropyDivInv hut_pos.le
    have ht_le_v : t ≤ v := by
      by_contra! hv_lt_t
      have hdiv_le : binEntropyDiv v ≤ binEntropyDiv t := by
        rw [binEntropyDiv_binEntropyDivInv hut_pos.le, binEntropyDiv_def]
        exact div_le_div_of_nonneg_right hut ht_pos.le
      have hanti :=
        strictAntiOn_binEntropyDiv (Ioo_subset_Ioc_self hv_mem) ⟨ht_pos, ht_lt.le⟩ hv_lt_t
      linarith
    have ht_Ico : t ∈ Ico ((sqrt 5 - 1) / 2) 1 := ⟨hβ₀.trans hmean, ht_lt⟩
    have hv_Ico : v ∈ Ico ((sqrt 5 - 1) / 2) 1 := ⟨ht_Ico.1.trans ht_le_v, hv_mem.2⟩
    have hnyssa : t ^ 2 * binEntropy (v ^ 2) / v ^ 2 ≤
        ∑ i, ∑ j, p i * p j * binEntropy (w i * w j) :=
      mul_binEntropy_div_sq_le_sum_binEntropy_mul hp₀ hp₁ hw ht_pos
    have hadric : binEntropy (t ^ 2) / (t * binEntropy t) ≤
        binEntropy (v ^ 2) / (v * binEntropy v) :=
      strictMonoOn_binEntropy_sq_div_mul.monotoneOn ht_Ico hv_Ico ht_le_v
    have hHt_ne : binEntropy t ≠ 0 := (binEntropy_pos ht_pos ht_lt).ne'
    have hHv_ne : binEntropy v ≠ 0 := (binEntropy_pos hv_mem.1 hv_mem.2).ne'
    have htu_eq : t * u * (binEntropy (t ^ 2) / (t * binEntropy t)) =
        binEntropy (t ^ 2) / binEntropy t * u := by
      field_simp [ht_pos.ne', hHt_ne]
    have htv_eq : t * u * (binEntropy (v ^ 2) / (v * binEntropy v)) =
        t ^ 2 * binEntropy (v ^ 2) / v ^ 2 := by
      have hvu : binEntropy v * t = v * u := by
        have h' := hv_div
        field_simp [hv_mem.1.ne', ht_pos.ne'] at h'
        exact h'
      calc
        t * u * (binEntropy (v ^ 2) / (v * binEntropy v))
            = t ^ 2 * binEntropy (v ^ 2) * (v * u) / (t * v ^ 2 * binEntropy v) := by
          field_simp [ht_pos.ne', hv_mem.1.ne', hHv_ne]
        _ = t ^ 2 * binEntropy (v ^ 2) * (binEntropy v * t) / (t * v ^ 2 * binEntropy v) := by
          rw [hvu]
        _ = t ^ 2 * binEntropy (v ^ 2) / v ^ 2 := by
          field_simp [ht_pos.ne', hv_mem.1.ne', hHv_ne]
    have hstep1 : binEntropy (t ^ 2) / binEntropy t * u ≤
        t ^ 2 * binEntropy (v ^ 2) / v ^ 2 := by
      rw [← htu_eq, ← htv_eq]
      exact mul_le_mul_of_nonneg_left hadric (mul_nonneg ht_pos.le hu_pos.le)
    have hturlough : binEntropy (β ^ 2) / binEntropy β ≤ binEntropy (t ^ 2) / binEntropy t :=
      strictMonoOn_binEntropy_sq_div.monotoneOn ⟨hβ_pos, hβ₁⟩ ⟨ht_pos, ht_lt⟩ hmean
    have hstep2 : binEntropy (β ^ 2) / binEntropy β * u ≤
        binEntropy (t ^ 2) / binEntropy t * u :=
      mul_le_mul_of_nonneg_right hturlough hu_pos.le
    exact hstep2.trans (hstep1.trans hnyssa)

/-- Main lemma: for weights `p i ≥ 0` summing to `1` and `v i ∈ [0, 1]` with
`∑ i, p i * v i ≤ α` where `0 < α ≤ (3 - √5)/2`,
`∑ i, ∑ j, p i * p j * H(v i + v j - v i * v j) ≥ (H(2α - α^2) / H(α)) * ∑ i, p i * H(v i)`. -/
theorem sum_binEntropy_union_prob_ge
    {ι : Type*} [Fintype ι] {p v : ι → ℝ}
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    (hv : ∀ i, v i ∈ Set.Icc (0 : ℝ) 1)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ (3 - Real.sqrt 5) / 2)
    (hmean : ∑ i, p i * v i ≤ α) :
    Real.binEntropy (2 * α - α ^ 2) / Real.binEntropy α * ∑ i, p i * Real.binEntropy (v i) ≤
      ∑ i, ∑ j, p i * p j * Real.binEntropy (v i + v j - v i * v j) := by
  let w : ι → ℝ := fun i ↦ 1 - v i
  have hw : ∀ i, w i ∈ Icc (0 : ℝ) 1 := fun i ↦
    ⟨sub_nonneg.mpr (hv i).2, sub_le_self 1 (hv i).1⟩
  have hβ₀ : (sqrt 5 - 1) / 2 ≤ 1 - α := by linarith [hα₁]
  have hβ₁ : 1 - α < 1 := sub_lt_self 1 hα₀
  have hmean' : 1 - α ≤ ∑ i, p i * w i := by
    have hsum : ∑ i, p i * w i = 1 - ∑ i, p i * v i := by
      simp only [w, mul_sub, mul_one, Finset.sum_sub_distrib, hp₁]
    linarith [hsum, hmean]
  have hmain := sum_binEntropy_mul_ge_of_weighted_ge hp₀ hp₁ hw hβ₀ hβ₁ hmean'
  have hα_sq : binEntropy ((1 - α) ^ 2) = binEntropy (2 * α - α ^ 2) := by
    rw [show (1 - α) ^ 2 = 1 - (2 * α - α ^ 2) by ring, binEntropy_one_sub]
  have hvw : ∀ i j, binEntropy (w i * w j) = binEntropy (v i + v j - v i * v j) := by
    intro i j
    rw [show w i * w j = 1 - (v i + v j - v i * v j) by dsimp [w]; ring, binEntropy_one_sub]
  simpa only [hα_sq, binEntropy_one_sub, w, hvw] using hmain

/-! ### Golden-ratio entropy quotient bounds and boundary witness -/

/-- On `(0, (3 - √5) / 2)`, the union-bound entropy ratio `H(2α - α^2) / H(α)` is strictly
greater than `1`. -/
theorem one_lt_binEntropy_two_mul_sub_sq_div
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) ((3 - Real.sqrt 5) / 2)) :
    1 < Real.binEntropy (2 * α - α ^ 2) / Real.binEntropy α := by
  have hα_lt_one : α < 1 := hα.2.trans three_sub_sqrt_five_div_two_lt_one
  exact (one_lt_div (binEntropy_pos hα.1 hα_lt_one)).mpr
    (binEntropy_lt_binEntropy_two_mul_sub_sq hα)

/-- On `(0, (3 - √5) / 2]`, the union-bound entropy ratio `H(2α - α^2) / H(α)` is at least `1`. -/
theorem one_le_binEntropy_two_mul_sub_sq_div
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) ((3 - Real.sqrt 5) / 2)) :
    1 ≤ Real.binEntropy (2 * α - α ^ 2) / Real.binEntropy α := by
  have hα_lt_one : α < 1 := hα.2.trans_lt three_sub_sqrt_five_div_two_lt_one
  exact (one_le_div (binEntropy_pos hα.1 hα_lt_one)).mpr
    (binEntropy_le_binEntropy_two_mul_sub_sq hα)

/-- At `α = (3 - √5) / 2`, the union-bound entropy ratio equals `1`, showing sharpness of the
threshold. -/
theorem binEntropy_two_mul_sub_sq_div_at_threshold :
    Real.binEntropy (2 * ((3 - Real.sqrt 5) / 2) - ((3 - Real.sqrt 5) / 2) ^ 2) /
        Real.binEntropy ((3 - Real.sqrt 5) / 2) = 1 := by
  have hpos : 0 < binEntropy ((3 - sqrt 5) / 2) :=
    binEntropy_pos three_sub_sqrt_five_div_two_pos three_sub_sqrt_five_div_two_lt_one
  have hsq : sqrt 5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have heq : 2 * ((3 - sqrt 5) / 2) - ((3 - sqrt 5) / 2) ^ 2 = 1 - (3 - sqrt 5) / 2 := by
    calc
      2 * ((3 - sqrt 5) / 2) - ((3 - sqrt 5) / 2) ^ 2
          = (12 - 4 * sqrt 5 - (9 - 6 * sqrt 5 + sqrt 5 ^ 2)) / 4 := by ring
      _ = (12 - 4 * sqrt 5 - (9 - 6 * sqrt 5 + 5)) / 4 := by rw [hsq]
      _ = 1 - (3 - sqrt 5) / 2 := by ring
  rw [heq, binEntropy_one_sub, div_self hpos.ne']

/-- On `((√5 - 1) / 2, 1)`, the dual ratio `H(β^2) / H(β)` is strictly greater than `1`. -/
theorem one_lt_binEntropy_sq_div
    {β : ℝ} (hβ : β ∈ Set.Ioo ((Real.sqrt 5 - 1) / 2) 1) :
    1 < Real.binEntropy (β ^ 2) / Real.binEntropy β := by
  have hβ_pos : 0 < β := golden_pos.trans hβ.1
  exact (one_lt_div (binEntropy_pos hβ_pos hβ.2)).mpr (binEntropy_lt_binEntropy_sq hβ)

/-- On `[(√5 - 1) / 2, 1)`, the dual ratio `H(β^2) / H(β)` is at least `1`. -/
theorem one_le_binEntropy_sq_div
    {β : ℝ} (hβ : β ∈ Set.Ico ((Real.sqrt 5 - 1) / 2) 1) :
    1 ≤ Real.binEntropy (β ^ 2) / Real.binEntropy β := by
  have hβ_pos : 0 < β := golden_pos.trans_le hβ.1
  exact (one_le_div (binEntropy_pos hβ_pos hβ.2)).mpr (binEntropy_le_binEntropy_sq hβ)

/-- On `(0, (3 - √5) / 2]`, the ratio `H(α^2) / H(α)` is strictly less than `1`. -/
theorem binEntropy_sq_div_lt_one
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) ((3 - Real.sqrt 5) / 2)) :
    Real.binEntropy (α ^ 2) / Real.binEntropy α < 1 := by
  have hα_lt_one : α < 1 := hα.2.trans_lt three_sub_sqrt_five_div_two_lt_one
  exact (div_lt_one (binEntropy_pos hα.1 hα_lt_one)).mpr (binEntropy_sq_lt_binEntropy hα)

/-- On `(0, (3 - √5) / 2]`, the ratio `H(α^2) / H(α)` is nonnegative. -/
theorem binEntropy_sq_div_nonneg
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) ((3 - Real.sqrt 5) / 2)) :
    0 ≤ Real.binEntropy (α ^ 2) / Real.binEntropy α := by
  have hα_lt_one : α < 1 := hα.2.trans_lt three_sub_sqrt_five_div_two_lt_one
  have hα2_le : α ^ 2 ≤ 1 := by nlinarith [hα.1, hα_lt_one]
  exact div_nonneg (binEntropy_nonneg (sq_nonneg α) hα2_le)
    (binEntropy_nonneg hα.1.le hα_lt_one.le)

/-- Boundary witness showing that equality `binEntropyDivInv (u / t) = t` can hold for
`t, u ∈ (0, 1)` satisfying `u ≤ binEntropy t` (at `t = 1 / 2` and `u = binEntropy (1 / 2)`). -/
theorem exists_eq_binEntropyDivInv_at_binEntropy :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ u ∈ Set.Ioo (0 : ℝ) 1,
      u ≤ Real.binEntropy t ∧ binEntropyDivInv (u / t) = t := by
  refine ⟨1 / 2, by norm_num, binEntropy (1 / 2),
    ⟨binEntropy_pos (by norm_num) (by norm_num), binEntropy_lt_one (1 / 2)⟩, le_rfl, ?_⟩
  rw [← binEntropyDiv_def]
  exact binEntropyDivInv_binEntropyDiv (by norm_num)

/-- Unconditional non-degenerate `Fin 2` joint-hypothesis witness showing that the hypotheses and
conclusions of `\label{L:main}` (`sum_binEntropy_union_prob_ge`) and `\label{L:main2}`
(`sum_binEntropy_mul_ge_of_weighted_ge`) are jointly satisfiable on non-constant inputs
(`p = ![1/2, 1/2]`, `v = ![1/10, 3/10]`, `w = ![9/10, 7/10]`, `α = 1/4`, `β = 3/4`). -/
theorem exists_nondegenerate_main_lemma_witness :
    ∃ (p v w : Fin 2 → ℝ) (α β : ℝ),
      (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
      (∀ i, v i ∈ Set.Ioo (0 : ℝ) 1) ∧ v 0 ≠ v 1 ∧
      (∀ i, w i = 1 - v i) ∧ w 0 ≠ w 1 ∧
      0 < α ∧ α < (3 - Real.sqrt 5) / 2 ∧
      0 < ∑ i, p i * v i ∧ ∑ i, p i * v i ≤ α ∧
      0 < ∑ i, p i * Real.binEntropy (v i) ∧
      (Real.sqrt 5 - 1) / 2 < β ∧ β < 1 ∧
      β ≤ ∑ i, p i * w i ∧ ∑ i, p i * w i < 1 ∧
      0 < ∑ i, p i * Real.binEntropy (w i) ∧
      Real.binEntropy (2 * α - α ^ 2) / Real.binEntropy α *
          ∑ i, p i * Real.binEntropy (v i) ≤
        ∑ i, ∑ j, p i * p j * Real.binEntropy (v i + v j - v i * v j) ∧
      Real.binEntropy (β ^ 2) / Real.binEntropy β *
          ∑ i, p i * Real.binEntropy (w i) ≤
        ∑ i, ∑ j, p i * p j * Real.binEntropy (w i * w j) := by
  let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let v : Fin 2 → ℝ := ![1 / 10, 3 / 10]
  let w : Fin 2 → ℝ := ![9 / 10, 7 / 10]
  have hp_pos : ∀ i, 0 < p i := Fin.forall_fin_two.mpr ⟨by norm_num [p], by norm_num [p]⟩
  have hp_sum : ∑ i, p i = 1 := by simp [p, Fin.sum_univ_two]; norm_num
  have hv_mem : ∀ i, v i ∈ Ioo (0 : ℝ) 1 :=
    Fin.forall_fin_two.mpr ⟨by norm_num [v], by norm_num [v]⟩
  have hv_ne : v 0 ≠ v 1 := by norm_num [v]
  have hw_eq : ∀ i, w i = 1 - v i :=
    Fin.forall_fin_two.mpr ⟨by norm_num [w, v], by norm_num [w, v]⟩
  have hw_ne : w 0 ≠ w 1 := by norm_num [w]
  have hw_mem : ∀ i, w i ∈ Ioo (0 : ℝ) 1 :=
    Fin.forall_fin_two.mpr ⟨by norm_num [w], by norm_num [w]⟩
  have hα₀ : (0 : ℝ) < 1 / 4 := by norm_num
  have hα₁ : (1 / 4 : ℝ) < (3 - sqrt 5) / 2 := by linarith [sqrt_five_lt]
  have hmean_v_pos : 0 < ∑ i, p i * v i := by simp [p, v, Fin.sum_univ_two]; norm_num
  have hmean_v_le : ∑ i, p i * v i ≤ 1 / 4 := by simp [p, v, Fin.sum_univ_two]; norm_num
  have hHv_pos : 0 < ∑ i, p i * binEntropy (v i) := by
    simp only [Fin.sum_univ_two]
    have h0 := binEntropy_pos (hv_mem 0).1 (hv_mem 0).2
    have h1 := binEntropy_pos (hv_mem 1).1 (hv_mem 1).2
    have hp0 := hp_pos 0
    have hp1 := hp_pos 1
    positivity
  have hβ₀ : (sqrt 5 - 1) / 2 < (3 / 4 : ℝ) := by linarith [sqrt_five_lt]
  have hβ₁ : (3 / 4 : ℝ) < 1 := by norm_num
  have hmean_w_ge : (3 / 4 : ℝ) ≤ ∑ i, p i * w i := by simp [p, w, Fin.sum_univ_two]; norm_num
  have hmean_w_lt : ∑ i, p i * w i < 1 := by simp [p, w, Fin.sum_univ_two]; norm_num
  have hHw_pos : 0 < ∑ i, p i * binEntropy (w i) := by
    simp only [Fin.sum_univ_two]
    have h0 := binEntropy_pos (hw_mem 0).1 (hw_mem 0).2
    have h1 := binEntropy_pos (hw_mem 1).1 (hw_mem 1).2
    have hp0 := hp_pos 0
    have hp1 := hp_pos 1
    positivity
  have hmain_v := sum_binEntropy_union_prob_ge
    (fun i ↦ (hp_pos i).le) hp_sum (fun i ↦ Ioo_subset_Icc_self (hv_mem i))
    hα₀ hα₁.le hmean_v_le
  have hmain_w := sum_binEntropy_mul_ge_of_weighted_ge
    (fun i ↦ (hp_pos i).le) hp_sum (fun i ↦ Ioo_subset_Icc_self (hw_mem i))
    hβ₀.le hβ₁ hmean_w_ge
  exact ⟨p, v, w, 1 / 4, 3 / 4, hp_pos, hp_sum, hv_mem, hv_ne, hw_eq, hw_ne,
    hα₀, hα₁, hmean_v_pos, hmean_v_le, hHv_pos, hβ₀, hβ₁, hmean_w_ge, hmean_w_lt,
    hHw_pos, hmain_v, hmain_w⟩

end Papers.arxiv_2211_13139
