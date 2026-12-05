module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luke Pebody, "Extension of a method of Gilmer", arXiv:2211.13139 (v1),
https://arxiv.org/abs/2211.13139. Original paper copyright (c) 2022 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2211_13139.EntropyQuotient

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Optimizing Joint Entropy on `[0, 1]`

Formalization of Section 5 of Luke Pebody's *Extension of a method of Gilmer*
(`arXiv:2211.13139v1`), reducing arbitrary distributions on `[0, 1]` to two-point distributions
supported on `{0, v}` while preserving the first moment and expected binary entropy and not
increasing the expected joint binary entropy `E[H(X₁ X₂)]`.

## Main declarations

* `Papers.arxiv_2211_13139.acePoint`, `aceWeight`, `acePoint_def`, `aceWeight_def`,
  `acePoint_mem`, `aceWeight_pos`, `aceWeight_mul_acePoint`, `aceWeight_mul_binEntropy_acePoint`:
  explicit construction and properties of the two-to-one collapse pair `(q, y)` combining two
  positive points in `(0, 1]`.
* `Papers.arxiv_2211_13139.exists_ace_pair` and `ace_properties`: existence and
  monotonicity/convexity inequalities for the collapse pair.
* `Papers.arxiv_2211_13139.exists_counterexample_ace_sq_typo`: explicit counterexample refuting
  the literal printed `q ^ 2 * H(y) ^ 2` bound in both nats and base-2 bits.
* `Papers.arxiv_2211_13139.binEntropy_lt_one`: upper bound `Real.binEntropy t < 1` in nats,
  showing that `u ≤ Real.binEntropy t` automatically implies `u < 1`.
* `Papers.arxiv_2211_13139.exists_twoPoint_le_sum_binEntropy_mul`: finite-sum two-point
  reduction on `[0, 1]`.
* `Papers.arxiv_2211_13139.exists_twoPoint_measure_binEntropy_mul_le`: general Borel probability
  measure version of the two-point reduction on `[0, 1]`, obtained by uniform grid approximation
  and compactness.
* `Papers.arxiv_2211_13139.mul_binEntropy_div_sq_le_integral_prod`,
  `exists_measure_integral_prod_eq_mul_binEntropy_div_sq`, `isLeast_integral_prod_binEntropy`, and
  `isLeast_integral_prod_binEntropy_of_lt_one`: exact minimization of `E[H(X₁ X₂)]` over Borel
  probability measures on `[0, 1]` with fixed mean `t` and expected binary entropy `u`.
* `Papers.arxiv_2211_13139.mul_binEntropy_div_sq_le_sum_binEntropy_mul`: finite-sum
  specialization of the lower bound for downstream combinatorics.
* `Papers.arxiv_2211_13139.exists_nondegenerate_ace_and_nyssa_witness`: unconditional
  non-degenerate joint-hypothesis witness for `\label{L:ace}` and `\label{C:nyssa}` at strict
  interior parameters.

## Source correspondence

Formalizes Section 5 of `GilmerPaper.tex` (`arXiv:2211.13139v1`):
* `\label{L:ace}` (`GilmerPaper.tex:162-172`): `acePoint`, `aceWeight`, `exists_ace_pair`,
  `ace_properties`, and `exists_counterexample_ace_sq_typo`.
* `\label{T:tegan}` (`GilmerPaper.tex:208-212`): `exists_twoPoint_le_sum_binEntropy_mul` and
  `exists_twoPoint_measure_binEntropy_mul_le`.
* `\label{C:nyssa}` (`GilmerPaper.tex:236-240`): `mul_binEntropy_div_sq_le_integral_prod`,
  `exists_measure_integral_prod_eq_mul_binEntropy_div_sq`, `isLeast_integral_prod_binEntropy`,
  `isLeast_integral_prod_binEntropy_of_lt_one`, and `mul_binEntropy_div_sq_le_sum_binEntropy_mul`.

## Formalization notes

* In `\label{L:ace}` item 3 (`GilmerPaper.tex:170`), the statement prints
  `p_1^2 H(x_1^2) + 2 p_1 p_2 H(x_1 x_2) + p_2^2 H(x_2^2) \ge q^2 H(y)^2` (and
  `GilmerPaper.tex:203` prints `H(x_1)^2`, `H(x_2)^2`), whereas line 201 of the proof writes and
  uses `q^2 H(y^2)`. For `p_1 = p_2 = 1/2` and `x_1 = x_2 = 1/10` (so `y = 1/10`, `q = 1`),
  `H(1/100) < H(1/10)^2` both in nats and in base-2 bits (`exists_counterexample_ace_sq_typo`),
  refuting `q^2 H(y)^2`; the repaired statement is `q^2 H(y^2)`.
* Under `\label{C:nyssa}` (`GilmerPaper.tex:244`), the proof states `t < v` from
  `f(v) = u / t \le H(t) / t = f(t)`; at the boundary `u = H(t)`, equality `t = v` holds and the
  distribution places mass `1` on `t`, so `t \le v` is the sharp inequality. In nats,
  `Real.binEntropy t \le Real.log 2 < 1`, so `0 < t < 1` and `0 < u \le Real.binEntropy t`
  automatically ensure `0 < u < 1`.
-/

@[expose] public section

namespace Papers.arxiv_2211_13139

open Filter Set Real
open scoped Topology

/-! ### Two-to-one collapse lemma -/

/-- The collapsed point
`binEntropyDivInv ((p₁ * binEntropy x₁ + p₂ * binEntropy x₂) / (p₁ * x₁ + p₂ * x₂))`; when
`0 < p₁, p₂` and `x₁, x₂ ∈ (0, 1]`, it lies in `(0, 1]` and matches the weighted entropy
quotient. -/
noncomputable def acePoint (p₁ p₂ x₁ x₂ : ℝ) : ℝ :=
  binEntropyDivInv ((p₁ * binEntropy x₁ + p₂ * binEntropy x₂) / (p₁ * x₁ + p₂ * x₂))

/-- Definitional unfolding of `acePoint`. -/
lemma acePoint_def (p₁ p₂ x₁ x₂ : ℝ) :
    acePoint p₁ p₂ x₁ x₂ =
      binEntropyDivInv ((p₁ * binEntropy x₁ + p₂ * binEntropy x₂) / (p₁ * x₁ + p₂ * x₂)) :=
  rfl

/-- The collapsed total weight `q = (p₁ * x₁ + p₂ * x₂) / acePoint p₁ p₂ x₁ x₂`. -/
noncomputable def aceWeight (p₁ p₂ x₁ x₂ : ℝ) : ℝ :=
  (p₁ * x₁ + p₂ * x₂) / acePoint p₁ p₂ x₁ x₂

/-- Definitional unfolding of `aceWeight`. -/
lemma aceWeight_def (p₁ p₂ x₁ x₂ : ℝ) :
    aceWeight p₁ p₂ x₁ x₂ = (p₁ * x₁ + p₂ * x₂) / acePoint p₁ p₂ x₁ x₂ :=
  rfl

private lemma ace_ratio_nonneg {p₁ p₂ x₁ x₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hx₁ : x₁ ∈ Ioc 0 1) (hx₂ : x₂ ∈ Ioc 0 1) :
    0 ≤ (p₁ * binEntropy x₁ + p₂ * binEntropy x₂) / (p₁ * x₁ + p₂ * x₂) := by
  refine div_nonneg ?_ (by positivity [hx₁.1, hx₂.1])
  exact add_nonneg (mul_nonneg hp₁.le (binEntropy_nonneg hx₁.1.le hx₁.2))
    (mul_nonneg hp₂.le (binEntropy_nonneg hx₂.1.le hx₂.2))

/-- For positive weights `p₁, p₂` and points `x₁, x₂ ∈ (0, 1]`, `acePoint p₁ p₂ x₁ x₂` lies
in `(0, 1]`. -/
lemma acePoint_mem {p₁ p₂ x₁ x₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hx₁ : x₁ ∈ Ioc 0 1) (hx₂ : x₂ ∈ Ioc 0 1) :
    acePoint p₁ p₂ x₁ x₂ ∈ Ioc 0 1 := by
  rw [acePoint_def]
  exact binEntropyDivInv_mem (ace_ratio_nonneg hp₁ hp₂ hx₁ hx₂)

/-- For positive weights `p₁, p₂` and points `x₁, x₂ ∈ (0, 1]`, `aceWeight p₁ p₂ x₁ x₂` is
strictly positive. -/
lemma aceWeight_pos {p₁ p₂ x₁ x₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hx₁ : x₁ ∈ Ioc 0 1) (hx₂ : x₂ ∈ Ioc 0 1) :
    0 < aceWeight p₁ p₂ x₁ x₂ := by
  rw [aceWeight_def]
  exact div_pos (by positivity [hx₁.1, hx₂.1]) (acePoint_mem hp₁ hp₂ hx₁ hx₂).1

/-- Product identity `aceWeight * acePoint = p₁ * x₁ + p₂ * x₂`. -/
lemma aceWeight_mul_acePoint {p₁ p₂ x₁ x₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hx₁ : x₁ ∈ Ioc 0 1) (hx₂ : x₂ ∈ Ioc 0 1) :
    aceWeight p₁ p₂ x₁ x₂ * acePoint p₁ p₂ x₁ x₂ = p₁ * x₁ + p₂ * x₂ := by
  rw [aceWeight_def]
  exact div_mul_cancel₀ _ (acePoint_mem hp₁ hp₂ hx₁ hx₂).1.ne'

/-- Entropy identity `aceWeight * binEntropy acePoint = p₁ * binEntropy x₁ + p₂ * binEntropy x₂`. -/
lemma aceWeight_mul_binEntropy_acePoint {p₁ p₂ x₁ x₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hx₁ : x₁ ∈ Ioc 0 1) (hx₂ : x₂ ∈ Ioc 0 1) :
    aceWeight p₁ p₂ x₁ x₂ * binEntropy (acePoint p₁ p₂ x₁ x₂) =
      p₁ * binEntropy x₁ + p₂ * binEntropy x₂ := by
  have hy := acePoint_mem hp₁ hp₂ hx₁ hx₂
  have hr := ace_ratio_nonneg hp₁ hp₂ hx₁ hx₂
  have hdiv : binEntropy (acePoint p₁ p₂ x₁ x₂) / acePoint p₁ p₂ x₁ x₂ =
      (p₁ * binEntropy x₁ + p₂ * binEntropy x₂) / (p₁ * x₁ + p₂ * x₂) := by
    rw [← binEntropyDiv_def, acePoint_def, binEntropyDiv_binEntropyDivInv hr]
  have hS : p₁ * x₁ + p₂ * x₂ ≠ 0 := (by positivity [hx₁.1, hx₂.1] : 0 < p₁ * x₁ + p₂ * x₂).ne'
  calc aceWeight p₁ p₂ x₁ x₂ * binEntropy (acePoint p₁ p₂ x₁ x₂)
    _ = ((p₁ * x₁ + p₂ * x₂) / acePoint p₁ p₂ x₁ x₂) *
        binEntropy (acePoint p₁ p₂ x₁ x₂) := by rw [aceWeight_def]
    _ = (p₁ * x₁ + p₂ * x₂) *
        (binEntropy (acePoint p₁ p₂ x₁ x₂) / acePoint p₁ p₂ x₁ x₂) := by ring
    _ = (p₁ * x₁ + p₂ * x₂) *
        ((p₁ * binEntropy x₁ + p₂ * binEntropy x₂) / (p₁ * x₁ + p₂ * x₂)) := by rw [hdiv]
    _ = p₁ * binEntropy x₁ + p₂ * binEntropy x₂ := mul_div_cancel₀ _ hS

/-- Existence of a collapsed pair `(q, y)` with `q > 0` and `y ∈ (0, 1]` matching the first
moment and expected binary entropy of two positive mass points in `(0, 1]`. -/
theorem exists_ace_pair {p₁ p₂ x₁ x₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hx₁ : x₁ ∈ Ioc 0 1) (hx₂ : x₂ ∈ Ioc 0 1) :
    ∃ q > 0, ∃ y ∈ Ioc (0 : ℝ) 1,
      p₁ * x₁ + p₂ * x₂ = q * y ∧
      p₁ * binEntropy x₁ + p₂ * binEntropy x₂ = q * binEntropy y :=
  ⟨aceWeight p₁ p₂ x₁ x₂, aceWeight_pos hp₁ hp₂ hx₁ hx₂,
    acePoint p₁ p₂ x₁ x₂, acePoint_mem hp₁ hp₂ hx₁ hx₂,
    (aceWeight_mul_acePoint hp₁ hp₂ hx₁ hx₂).symm,
    (aceWeight_mul_binEntropy_acePoint hp₁ hp₂ hx₁ hx₂).symm⟩

/-- Universal properties of any pair `q` and `y ∈ (0, 1]` satisfying `p₁ * x₁ + p₂ * x₂ = q * y`
and `p₁ * binEntropy x₁ + p₂ * binEntropy x₂ = q * binEntropy y`:
1. `0 < q ≤ p₁ + p₂`;
2. `q * binEntropy (z * y) ≤ p₁ * binEntropy (z * x₁) + p₂ * binEntropy (z * x₂)` for `z ∈ [0, 1]`;
3. `q ^ 2 * binEntropy (y ^ 2) ≤ p₁ ^ 2 * binEntropy (x₁ ^ 2) + 2 * p₁ * p₂ * binEntropy (x₁ * x₂)
   + p₂ ^ 2 * binEntropy (x₂ ^ 2)`. -/
theorem ace_properties {p₁ p₂ x₁ x₂ q y : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hx₁ : x₁ ∈ Ioc 0 1) (hx₂ : x₂ ∈ Ioc 0 1) (hy : y ∈ Ioc 0 1)
    (h₁ : p₁ * x₁ + p₂ * x₂ = q * y)
    (h₂ : p₁ * binEntropy x₁ + p₂ * binEntropy x₂ = q * binEntropy y) :
    (0 < q ∧ q ≤ p₁ + p₂) ∧
      (∀ z ∈ Icc (0 : ℝ) 1,
        q * binEntropy (z * y) ≤ p₁ * binEntropy (z * x₁) + p₂ * binEntropy (z * x₂)) ∧
      q ^ 2 * binEntropy (y ^ 2) ≤
        p₁ ^ 2 * binEntropy (x₁ ^ 2) + 2 * p₁ * p₂ * binEntropy (x₁ * x₂) +
          p₂ ^ 2 * binEntropy (x₂ ^ 2) := by
  have hS_pos : 0 < p₁ * x₁ + p₂ * x₂ := by positivity [hx₁.1, hx₂.1]
  have hq_pos : 0 < q := by
    nlinarith [hy.1, hS_pos, h₁]
  have hq_le : q ≤ p₁ + p₂ := by
    have hP_pos : 0 < p₁ + p₂ := add_pos hp₁ hp₂
    have hconc : (p₁ / (p₁ + p₂)) * binEntropy x₁ + (p₂ / (p₁ + p₂)) * binEntropy x₂ ≤
        binEntropy ((p₁ / (p₁ + p₂)) * x₁ + (p₂ / (p₁ + p₂)) * x₂) :=
      strictConcave_binEntropy.concaveOn.2 ⟨hx₁.1.le, hx₁.2⟩ ⟨hx₂.1.le, hx₂.2⟩
        (div_nonneg hp₁.le hP_pos.le) (div_nonneg hp₂.le hP_pos.le)
        (by field_simp [hP_pos.ne'])
    have hcomb : (p₁ / (p₁ + p₂)) * x₁ + (p₂ / (p₁ + p₂)) * x₂ = q * y / (p₁ + p₂) := by
      rw [← h₁]
      ring
    rw [hcomb] at hconc
    have hmul : q * binEntropy y ≤ (p₁ + p₂) * binEntropy (q * y / (p₁ + p₂)) := by
      have hscaled := mul_le_mul_of_nonneg_left hconc hP_pos.le
      have hlhs : (p₁ + p₂) *
          ((p₁ / (p₁ + p₂)) * binEntropy x₁ + (p₂ / (p₁ + p₂)) * binEntropy x₂) =
          p₁ * binEntropy x₁ + p₂ * binEntropy x₂ := by
        field_simp [hP_pos.ne']
      linarith [hlhs, h₂]
    by_contra! hgt
    set w := q * y / (p₁ + p₂)
    have hyw : y < w := by
      rw [lt_div_iff₀ hP_pos, mul_comm y]
      exact mul_lt_mul_of_pos_right hgt hy.1
    have hw_pos : 0 < w := hy.1.trans hyw
    rcases le_or_gt w 1 with hw1 | hw1
    · have hdiv_le : binEntropyDiv y ≤ binEntropyDiv w := by
        rw [binEntropyDiv_def, binEntropyDiv_def]
        have hqy_pos : 0 < q * y := mul_pos hq_pos hy.1
        have h1 : binEntropy y / y = q * binEntropy y / (q * y) := by
          field_simp [hq_pos.ne', hy.1.ne']
        have h2 : binEntropy w / w = (p₁ + p₂) * binEntropy w / (q * y) := by
          have hw_eq : (p₁ + p₂) * w = q * y := mul_div_cancel₀ _ hP_pos.ne'
          rw [← hw_eq]
          field_simp [hw_pos.ne', hP_pos.ne']
        rw [h1, h2]
        exact div_le_div_of_nonneg_right hmul hqy_pos.le
      have hanti := strictAntiOn_binEntropyDiv hy ⟨hw_pos, hw1⟩ hyw
      linarith
    · have hneg : binEntropy w < 0 := binEntropy_neg_of_one_lt hw1
      have hnonneg : 0 ≤ q * binEntropy y :=
        mul_nonneg hq_pos.le (binEntropy_nonneg hy.1.le hy.2)
      nlinarith
  have hitem2 : ∀ z ∈ Icc (0 : ℝ) 1,
      q * binEntropy (z * y) ≤ p₁ * binEntropy (z * x₁) + p₂ * binEntropy (z * x₂) := by
    intro z hz
    rcases hz.1.eq_or_lt with rfl | hz₀
    · simp
    rcases hz.2.eq_or_lt with rfl | hz₁
    · simp [h₂]
    let α := (p₁ * x₁) / (p₁ * x₁ + p₂ * x₂)
    have hα₀ : 0 ≤ α := div_nonneg (mul_pos hp₁ hx₁.1).le hS_pos.le
    have h1mα₀ : 0 ≤ 1 - α := by
      have h1mα : 1 - α = (p₂ * x₂) / (p₁ * x₁ + p₂ * x₂) := by
        dsimp [α]
        field_simp [hS_pos.ne']
        ring
      rw [h1mα]
      exact div_nonneg (mul_pos hp₂ hx₂.1).le hS_pos.le
    have hconv := (convexOn_binEntropyDiv_mul_binEntropyDivInv hz₀ hz₁).2
      (binEntropyDiv_nonneg hx₁) (binEntropyDiv_nonneg hx₂) hα₀ h1mα₀ (add_sub_cancel _ _)
    have hcomb : α * binEntropyDiv x₁ + (1 - α) * binEntropyDiv x₂ = binEntropyDiv y := by
      dsimp [α]
      rw [binEntropyDiv_def, binEntropyDiv_def, binEntropyDiv_def]
      have hlhs : p₁ * x₁ / (p₁ * x₁ + p₂ * x₂) * (binEntropy x₁ / x₁) +
          (1 - p₁ * x₁ / (p₁ * x₁ + p₂ * x₂)) * (binEntropy x₂ / x₂) =
          (p₁ * binEntropy x₁ + p₂ * binEntropy x₂) / (p₁ * x₁ + p₂ * x₂) := by
        field_simp [hS_pos.ne', hx₁.1.ne', hx₂.1.ne']
        ring
      have hrhs : binEntropy y / y = (q * binEntropy y) / (q * y) := by
        field_simp [hq_pos.ne', hy.1.ne']
      rw [hlhs, hrhs, h₁, h₂]
    simp only [smul_eq_mul] at hconv
    rw [hcomb, binEntropyDivInv_binEntropyDiv hy, binEntropyDivInv_binEntropyDiv hx₁,
      binEntropyDivInv_binEntropyDiv hx₂] at hconv
    rw [binEntropyDiv_def, binEntropyDiv_def, binEntropyDiv_def] at hconv
    have hqy_pos : 0 < q * y := mul_pos hq_pos hy.1
    have hzy_pos : 0 < z * y := mul_pos hz₀ hy.1
    have hscaled := mul_le_mul_of_nonneg_left hconv (mul_pos hz₀ hqy_pos).le
    have hlhs_eq : z * (q * y) * (binEntropy (z * y) / (z * y)) = q * binEntropy (z * y) := by
      field_simp [hz₀.ne', hy.1.ne', hqy_pos.ne']
    have hrhs_eq : z * (q * y) *
        (α * (binEntropy (z * x₁) / (z * x₁)) +
          (1 - α) * (binEntropy (z * x₂) / (z * x₂))) =
        p₁ * binEntropy (z * x₁) + p₂ * binEntropy (z * x₂) := by
      dsimp [α]
      rw [← h₁]
      field_simp [hz₀.ne', hx₁.1.ne', hx₂.1.ne', hS_pos.ne']
      ring
    linarith [hlhs_eq, hrhs_eq, hscaled]
  have hitem3 : q ^ 2 * binEntropy (y ^ 2) ≤
      p₁ ^ 2 * binEntropy (x₁ ^ 2) + 2 * p₁ * p₂ * binEntropy (x₁ * x₂) +
        p₂ ^ 2 * binEntropy (x₂ ^ 2) := by
    have hy_step := mul_le_mul_of_nonneg_left (hitem2 y ⟨hy.1.le, hy.2⟩) hq_pos.le
    have hx₁_step := hitem2 x₁ ⟨hx₁.1.le, hx₁.2⟩
    have hx₂_step := hitem2 x₂ ⟨hx₂.1.le, hx₂.2⟩
    rw [← sq] at hy_step hx₁_step hx₂_step
    rw [mul_comm x₁ y] at hx₁_step
    rw [mul_comm x₂ y] at hx₂_step
    rw [mul_comm x₂ x₁] at hx₂_step
    nlinarith [hp₁.le, hp₂.le]
  exact ⟨⟨hq_pos, hq_le⟩, hitem2, hitem3⟩

private lemma binEntropy_one_div_hundred_lt_sq :
    binEntropy (1 / 100) < (binEntropy (1 / 10)) ^ 2 := by
  have h_log10 : 2 * log 3 < log 10 := by
    have h9 : log 9 = 2 * log 3 := by
      rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, log_pow]
      norm_num
    rw [← h9]
    exact log_lt_log (by norm_num) (by norm_num)
  have h_log9_10 : 1 / 10 ≤ -log (9 / 10) := by
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 9 / 10 by norm_num)]
  have h_ent10 : 3 / 10 < binEntropy (1 / 10) := by
    have hform : binEntropy (1 / 10) = (1 / 10) * log 10 + (9 / 10) * (-log (9 / 10)) := by
      simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
      rw [show (1 : ℝ) - 1 / 10 = 9 / 10 by norm_num,
        show (1 / 10 : ℝ) = (10 : ℝ)⁻¹ by norm_num, log_inv]
      ring
    rw [hform]
    nlinarith [log_three_gt_d9, h_log10, h_log9_10]
  have h_log100 : log 100 < 2 * log 2 + 3 * log 3 := by
    have h108 : log 108 = 2 * log 2 + 3 * log 3 := by
      rw [show (108 : ℝ) = 2 ^ (2 : ℕ) * 3 ^ (3 : ℕ) by norm_num,
        log_mul (by norm_num) (by norm_num), log_pow, log_pow]
      norm_num
    rw [← h108]
    exact log_lt_log (by norm_num) (by norm_num)
  have h_log100_99 : log (100 / 99) ≤ 1 / 99 := by
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 100 / 99 by norm_num)]
  have h_ent100 : binEntropy (1 / 100) < 6 / 100 := by
    have hform : binEntropy (1 / 100) =
        (1 / 100) * log 100 + (99 / 100) * log (100 / 99) := by
      simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
      rw [show (1 : ℝ) - 1 / 100 = 99 / 100 by norm_num,
        show (1 / 100 : ℝ) = (100 : ℝ)⁻¹ by norm_num,
        show (99 / 100 : ℝ) = (100 / 99 : ℝ)⁻¹ by norm_num, log_inv, log_inv]
      ring
    rw [hform]
    nlinarith [log_two_lt_d9, log_three_lt_d9, h_log100, h_log100_99]
  nlinarith

/-- Counterexample showing that the literal printed bound `q ^ 2 * H(y) ^ 2` in item 3 of
`\label{L:ace}` (`arXiv:2211.13139v1`) fails in both nats and base-2 bits at `p₁ = p₂ = 1 / 2`,
`x₁ = x₂ = 1 / 10`, `q = 1`, and `y = 1 / 10`. -/
theorem exists_counterexample_ace_sq_typo :
    ∃ p₁ ∈ Ioc (0 : ℝ) 1, ∃ p₂ ∈ Ioc (0 : ℝ) 1,
      ∃ x₁ ∈ Ioc (0 : ℝ) 1, ∃ x₂ ∈ Ioc (0 : ℝ) 1,
      ∃ q > 0, ∃ y ∈ Ioc (0 : ℝ) 1,
        p₁ * x₁ + p₂ * x₂ = q * y ∧
        p₁ * binEntropy x₁ + p₂ * binEntropy x₂ = q * binEntropy y ∧
        p₁ ^ 2 * binEntropy (x₁ ^ 2) + 2 * p₁ * p₂ * binEntropy (x₁ * x₂) +
          p₂ ^ 2 * binEntropy (x₂ ^ 2) < q ^ 2 * (binEntropy y) ^ 2 ∧
        let H₂ : ℝ → ℝ := fun t ↦ binEntropy t / log 2
        p₁ ^ 2 * H₂ (x₁ ^ 2) + 2 * p₁ * p₂ * H₂ (x₁ * x₂) +
          p₂ ^ 2 * H₂ (x₂ ^ 2) < q ^ 2 * (H₂ y) ^ 2 := by
  refine ⟨1 / 2, by norm_num, 1 / 2, by norm_num, 1 / 10, by norm_num, 1 / 10, by norm_num,
    1, by norm_num, 1 / 10, by norm_num, by norm_num, by ring, ?_, ?_⟩
  · have hlhs : (1 / 2 : ℝ) ^ 2 * binEntropy ((1 / 10 : ℝ) ^ 2) +
        2 * (1 / 2) * (1 / 2) * binEntropy (1 / 10 * (1 / 10)) +
        (1 / 2) ^ 2 * binEntropy ((1 / 10) ^ 2) = binEntropy (1 / 100) := by
      norm_num
      ring
    rw [hlhs]
    simpa using binEntropy_one_div_hundred_lt_sq
  · have hlog2_pos : 0 < log 2 := log_pos one_lt_two
    have hlog2_lt : log 2 < 1 := lt_trans log_two_lt_d9 (by norm_num)
    have h_ent10_pos : 0 < binEntropy (1 / 10) := binEntropy_pos (by norm_num) (by norm_num)
    have hdiv_lt : binEntropy (1 / 100) / log 2 < (binEntropy (1 / 10)) ^ 2 / log 2 :=
      div_lt_div_of_pos_right binEntropy_one_div_hundred_lt_sq hlog2_pos
    have hdiv_le : (binEntropy (1 / 10)) ^ 2 / log 2 < (binEntropy (1 / 10) / log 2) ^ 2 := by
      rw [div_pow]
      exact div_lt_div_of_pos_left (sq_pos_of_pos h_ent10_pos) (sq_pos_of_pos hlog2_pos)
        (by nlinarith)
    have hlhs : (1 / 2 : ℝ) ^ 2 * (binEntropy ((1 / 10 : ℝ) ^ 2) / log 2) +
        2 * (1 / 2) * (1 / 2) * (binEntropy (1 / 10 * (1 / 10)) / log 2) +
        (1 / 2) ^ 2 * (binEntropy ((1 / 10) ^ 2) / log 2) = binEntropy (1 / 100) / log 2 := by
      norm_num
      ring
    dsimp only
    rw [hlhs]
    simpa using hdiv_lt.trans hdiv_le

/-! ### Finite-support two-point reduction -/

private lemma sum_binEntropy_mul_step {ι : Type*} [Fintype ι] [DecidableEq ι] {p w : ι → ℝ}
    {i₁ i₂ : ι} (hne : i₁ ≠ i₂) (hp₀ : ∀ i, 0 ≤ p i) (hw : ∀ i, w i ∈ Icc (0 : ℝ) 1)
    {q₀ y₀ : ℝ}
    (hitem2 : ∀ z ∈ Icc (0 : ℝ) 1,
      q₀ * binEntropy (z * y₀) ≤ p i₁ * binEntropy (z * w i₁) + p i₂ * binEntropy (z * w i₂))
    (hitem3 : q₀ ^ 2 * binEntropy (y₀ ^ 2) ≤
      p i₁ ^ 2 * binEntropy (w i₁ ^ 2) + 2 * p i₁ * p i₂ * binEntropy (w i₁ * w i₂) +
        p i₂ ^ 2 * binEntropy (w i₂ ^ 2)) :
    let p' : ι → ℝ := fun i ↦ if i = i₁ then q₀ else if i = i₂ then p i₁ + p i₂ - q₀ else p i
    let w' : ι → ℝ := fun i ↦ if i = i₁ then y₀ else if i = i₂ then 0 else w i
    ∑ i, ∑ j, p' i * p' j * binEntropy (w' i * w' j) ≤
      ∑ i, ∑ j, p i * p j * binEntropy (w i * w j) := by
  intro p' w'
  let U : Finset ι := (Finset.univ.erase i₂).erase i₁
  have hi₁U : i₁ ∉ U := by simp [U]
  have hi₂U : i₂ ∉ U := by simp [U]
  have hsum_split : ∀ F : ι → ι → ℝ,
      (∑ i, ∑ j, F i j) =
        (∑ i ∈ U, ∑ j ∈ U, F i j) +
          (∑ k ∈ U, (F k i₁ + F k i₂)) +
          (∑ k ∈ U, (F i₁ k + F i₂ k)) +
          (F i₁ i₁ + F i₁ i₂ + F i₂ i₁ + F i₂ i₂) := by
    intro F
    have hpart : ∀ f : ι → ℝ,
        (∑ i, f i) = (∑ i ∈ U, f i) + f i₁ + f i₂ := by
      intro f
      have hi₁_mem : i₁ ∈ Finset.univ.erase i₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₂),
        ← Finset.add_sum_erase (Finset.univ.erase i₂) f hi₁_mem]
      dsimp only [U]
      ring
    rw [hpart (fun i ↦ ∑ j, F i j)]
    simp_rw [hpart (fun j ↦ F _ j), Finset.sum_add_distrib]
    ring
  rw [hsum_split (fun i j ↦ p' i * p' j * binEntropy (w' i * w' j)),
    hsum_split (fun i j ↦ p i * p j * binEntropy (w i * w j))]
  have hp'1 : p' i₁ = q₀ := by simp [p']
  have hp'2 : p' i₂ = p i₁ + p i₂ - q₀ := by simp [p', hne.symm]
  have hw'1 : w' i₁ = y₀ := by simp [w']
  have hw'2 : w' i₂ = 0 := by simp [w', hne.symm]
  have hp'k : ∀ k ∈ U, p' k = p k := fun k hk ↦ by
    have hk1 : k ≠ i₁ := fun h ↦ hi₁U (h ▸ hk)
    have hk2 : k ≠ i₂ := fun h ↦ hi₂U (h ▸ hk)
    simp [p', hk1, hk2]
  have hw'k : ∀ k ∈ U, w' k = w k := fun k hk ↦ by
    have hk1 : k ≠ i₁ := fun h ↦ hi₁U (h ▸ hk)
    have hk2 : k ≠ i₂ := fun h ↦ hi₂U (h ▸ hk)
    simp [w', hk1, hk2]
  have hUU : (∑ i ∈ U, ∑ j ∈ U, p' i * p' j * binEntropy (w' i * w' j)) =
      ∑ i ∈ U, ∑ j ∈ U, p i * p j * binEntropy (w i * w j) := by
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hp'k i hi, hp'k j hj, hw'k i hi, hw'k j hj]
  have hright : (∑ k ∈ U, (p' k * p' i₁ * binEntropy (w' k * w' i₁) +
      p' k * p' i₂ * binEntropy (w' k * w' i₂))) ≤
      ∑ k ∈ U, (p k * p i₁ * binEntropy (w k * w i₁) +
        p k * p i₂ * binEntropy (w k * w i₂)) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [hp'k k hk, hw'k k hk, hp'1, hp'2, hw'1, hw'2, mul_zero, binEntropy_zero, mul_zero,
      add_zero]
    have hstep := mul_le_mul_of_nonneg_left (hitem2 (w k) (hw k)) (hp₀ k)
    linarith [hstep]
  have hleft : (∑ k ∈ U, (p' i₁ * p' k * binEntropy (w' i₁ * w' k) +
      p' i₂ * p' k * binEntropy (w' i₂ * w' k))) ≤
      ∑ k ∈ U, (p i₁ * p k * binEntropy (w i₁ * w k) +
        p i₂ * p k * binEntropy (w i₂ * w k)) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [hp'k k hk, hw'k k hk, hp'1, hp'2, hw'1, hw'2, zero_mul, binEntropy_zero, mul_zero,
      add_zero]
    have hstep := mul_le_mul_of_nonneg_left (hitem2 (w k) (hw k)) (hp₀ k)
    rw [mul_comm (w k) y₀, mul_comm (w k) (w i₁), mul_comm (w k) (w i₂)] at hstep
    linarith [hstep]
  have hdiag : p' i₁ * p' i₁ * binEntropy (w' i₁ * w' i₁) +
      p' i₁ * p' i₂ * binEntropy (w' i₁ * w' i₂) +
      p' i₂ * p' i₁ * binEntropy (w' i₂ * w' i₁) +
      p' i₂ * p' i₂ * binEntropy (w' i₂ * w' i₂) ≤
      p i₁ * p i₁ * binEntropy (w i₁ * w i₁) +
      p i₁ * p i₂ * binEntropy (w i₁ * w i₂) +
      p i₂ * p i₁ * binEntropy (w i₂ * w i₁) +
      p i₂ * p i₂ * binEntropy (w i₂ * w i₂) := by
    simp only [hp'1, hp'2, hw'1, hw'2, mul_zero, zero_mul, binEntropy_zero, add_zero]
    rw [← sq q₀, ← sq y₀, ← sq (p i₁), ← sq (p i₂), ← sq (w i₁), ← sq (w i₂),
      mul_comm (w i₂) (w i₁)]
    linarith [hitem3]
  linarith [hUU, hright, hleft, hdiag]

/-- Discrete version of `\label{T:tegan}`: any finite probability distribution supported in `[0, 1]`
can be collapsed to a two-point distribution placing weight `q ∈ [0, 1]` at `y ∈ (0, 1]` and
`1 - q` at `0`, preserving the mean and expected binary entropy and not increasing the expected
joint binary entropy. -/
theorem exists_twoPoint_le_sum_binEntropy_mul {ι : Type*} [Fintype ι]
    {p w : ι → ℝ} (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    (hw : ∀ i, w i ∈ Icc (0 : ℝ) 1) :
    ∃ q ∈ Icc (0 : ℝ) 1, ∃ y ∈ Ioc (0 : ℝ) 1,
      q * y = ∑ i, p i * w i ∧
      q * binEntropy y = ∑ i, p i * binEntropy (w i) ∧
      q ^ 2 * binEntropy (y ^ 2) ≤ ∑ i, ∑ j, p i * p j * binEntropy (w i * w j) := by
  classical
  let supportCard : (ι → ℝ) → (ι → ℝ) → ℕ :=
    fun a b ↦ (Finset.univ.filter fun i ↦ a i ≠ 0 ∧ b i ≠ 0).card
  have h_ind : ∀ n : ℕ, ∀ p w : ι → ℝ,
      supportCard p w = n →
      (∀ i, 0 ≤ p i) → (∑ i, p i = 1) → (∀ i, w i ∈ Icc (0 : ℝ) 1) →
      ∃ q ∈ Icc (0 : ℝ) 1, ∃ y ∈ Ioc (0 : ℝ) 1,
        q * y = ∑ i, p i * w i ∧
        q * binEntropy y = ∑ i, p i * binEntropy (w i) ∧
        q ^ 2 * binEntropy (y ^ 2) ≤ ∑ i, ∑ j, p i * p j * binEntropy (w i * w j) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro p w hcard hp₀ hp₁ hw
      let S := Finset.univ.filter fun i ↦ p i ≠ 0 ∧ w i ≠ 0
      rcases lt_trichotomy S.card 1 with h0 | h1 | hgt1
      · have hS_empty : S = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h0)
        have hzero : ∀ i, p i = 0 ∨ w i = 0 := by
          intro i
          by_contra! hne
          have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.1, hne.2⟩
          rw [hS_empty] at hi
          exact Finset.notMem_empty _ hi
        refine ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_lt_one, le_rfl⟩, ?_, ?_, ?_⟩
        · symm
          simpa using Finset.sum_eq_zero fun i _ ↦ by
            rcases hzero i with h_eq | h_eq <;> simp [h_eq]
        · symm
          simpa using Finset.sum_eq_zero fun i _ ↦ by
            rcases hzero i with h_eq | h_eq <;> simp [h_eq]
        · have hdbl : ∑ i, ∑ j, p i * p j * binEntropy (w i * w j) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
              rcases hzero i with h_eq | h_eq <;> simp [h_eq]
          simp [hdbl]
      · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
        have hi₀S : i₀ ∈ S := hi₀ ▸ Finset.mem_singleton_self i₀
        have hi₀_mem := Finset.mem_filter.mp hi₀S
        have hp_le : p i₀ ≤ 1 := by
          rw [← hp₁]
          exact Finset.single_le_sum (fun i _ ↦ hp₀ i) (Finset.mem_univ i₀)
        have hother : ∀ i, i ≠ i₀ → p i = 0 ∨ w i = 0 := by
          intro i hne
          by_contra! hne'
          have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'.1, hne'.2⟩
          rw [hi₀, Finset.mem_singleton] at hiS
          exact hne hiS
        have hw0_pos : 0 < w i₀ := lt_of_le_of_ne (hw i₀).1 hi₀_mem.2.2.symm
        refine ⟨p i₀, ⟨hp₀ i₀, hp_le⟩, w i₀, ⟨hw0_pos, (hw i₀).2⟩, ?_, ?_, ?_⟩
        · rw [← Finset.add_sum_erase Finset.univ (fun i ↦ p i * w i) (Finset.mem_univ i₀)]
          have hrem : ∑ i ∈ Finset.univ.erase i₀, p i * w i = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              rcases hother i (Finset.ne_of_mem_erase hi) with h_eq | h_eq <;> simp [h_eq]
          rw [hrem, add_zero]
        · rw [← Finset.add_sum_erase Finset.univ (fun i ↦ p i * binEntropy (w i))
            (Finset.mem_univ i₀)]
          have hrem : ∑ i ∈ Finset.univ.erase i₀, p i * binEntropy (w i) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              rcases hother i (Finset.ne_of_mem_erase hi) with h_eq | h_eq <;> simp [h_eq]
          rw [hrem, add_zero]
        · have hrow : ∀ i, ∑ j, p i * p j * binEntropy (w i * w j) =
              p i * p i₀ * binEntropy (w i * w i₀) := by
            intro i
            rw [← Finset.add_sum_erase Finset.univ (fun j ↦ p i * p j * binEntropy (w i * w j))
              (Finset.mem_univ i₀)]
            have hrem : ∑ j ∈ Finset.univ.erase i₀, p i * p j * binEntropy (w i * w j) = 0 :=
              Finset.sum_eq_zero fun j hj ↦ by
                rcases hother j (Finset.ne_of_mem_erase hj) with h_eq | h_eq <;> simp [h_eq]
            rw [hrem, add_zero]
          simp_rw [hrow]
          rw [← Finset.add_sum_erase Finset.univ (fun i ↦ p i * p i₀ * binEntropy (w i * w i₀))
            (Finset.mem_univ i₀)]
          have hrem : ∑ i ∈ Finset.univ.erase i₀, p i * p i₀ * binEntropy (w i * w i₀) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              rcases hother i (Finset.ne_of_mem_erase hi) with h_eq | h_eq <;> simp [h_eq]
          rw [hrem, add_zero, sq, sq]
      · obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp hgt1
        have hi₁f := Finset.mem_filter.mp hi₁
        have hi₂f := Finset.mem_filter.mp hi₂
        have hp₁_pos : 0 < p i₁ := lt_of_le_of_ne (hp₀ i₁) hi₁f.2.1.symm
        have hp₂_pos : 0 < p i₂ := lt_of_le_of_ne (hp₀ i₂) hi₂f.2.1.symm
        have hw₁ : w i₁ ∈ Ioc 0 1 := ⟨lt_of_le_of_ne (hw i₁).1 hi₁f.2.2.symm, (hw i₁).2⟩
        have hw₂ : w i₂ ∈ Ioc 0 1 := ⟨lt_of_le_of_ne (hw i₂).1 hi₂f.2.2.symm, (hw i₂).2⟩
        obtain ⟨q₀, hq₀_pos, y₀, hy₀, h₁, h₂⟩ := exists_ace_pair hp₁_pos hp₂_pos hw₁ hw₂
        obtain ⟨⟨_, hq₀_le⟩, hitem2, hitem3⟩ :=
          ace_properties hp₁_pos hp₂_pos hw₁ hw₂ hy₀ h₁ h₂
        let p' : ι → ℝ := fun i ↦ if i = i₁ then q₀ else if i = i₂ then p i₁ + p i₂ - q₀ else p i
        let w' : ι → ℝ := fun i ↦ if i = i₁ then y₀ else if i = i₂ then 0 else w i
        have hp'₀ : ∀ i, 0 ≤ p' i := by
          intro i
          dsimp [p']
          split_ifs
          · exact hq₀_pos.le
          · linarith
          · exact hp₀ i
        have hp'₁ : ∑ i, p' i = 1 := by
          have hpair : p' i₁ + p' i₂ = p i₁ + p i₂ := by
            simp only [p', ↓reduceIte, hne.symm]
            ring
          have h_rest : ∀ i ∈ (Finset.univ.erase i₂).erase i₁, p' i = p i := by
            intro i hi
            have hi1 : i ≠ i₁ := Finset.ne_of_mem_erase hi
            have hi2 : i ≠ i₂ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
            simp [p', hi1, hi2]
          have hi₁_mem : i₁ ∈ Finset.univ.erase i₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase Finset.univ p' (Finset.mem_univ i₂),
            ← Finset.add_sum_erase (Finset.univ.erase i₂) p' hi₁_mem,
            Finset.sum_congr rfl h_rest]
          rw [← hp₁, ← Finset.add_sum_erase Finset.univ p (Finset.mem_univ i₂),
            ← Finset.add_sum_erase (Finset.univ.erase i₂) p hi₁_mem]
          dsimp [p'] at hpair ⊢
          linarith
        have hw' : ∀ i, w' i ∈ Icc (0 : ℝ) 1 := by
          intro i
          dsimp [w']
          split_ifs
          · exact ⟨hy₀.1.le, hy₀.2⟩
          · exact ⟨le_rfl, zero_le_one⟩
          · exact hw i
        have hS'_sub : (Finset.univ.filter fun i ↦ p' i ≠ 0 ∧ w' i ≠ 0) ⊆ S.erase i₂ := by
          intro i hi
          have hif := Finset.mem_filter.mp hi
          by_cases hi2 : i = i₂
          · subst hi2
            simp [w', hne.symm] at hif
          · refine Finset.mem_erase.mpr ⟨hi2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            by_cases hi1 : i = i₁
            · subst hi1
              exact ⟨hi₁f.2.1, hi₁f.2.2⟩
            · simpa [p', w', hi1, hi2] using hif.2
        have hcard' : supportCard p' w' < n := by
          rw [← hcard]
          exact (Finset.card_le_card hS'_sub).trans_lt (Finset.card_erase_lt_of_mem hi₂)
        obtain ⟨q, hq, y, hy, hm, he, hmul⟩ := ih (supportCard p' w') hcard' p' w' rfl hp'₀ hp'₁ hw'
        have hm_eq : ∑ i, p' i * w' i = ∑ i, p i * w i := by
          have hi₁_mem : i₁ ∈ Finset.univ.erase i₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase Finset.univ (fun i ↦ p' i * w' i) (Finset.mem_univ i₂),
            ← Finset.add_sum_erase (Finset.univ.erase i₂) (fun i ↦ p' i * w' i) hi₁_mem]
          rw [← Finset.add_sum_erase Finset.univ (fun i ↦ p i * w i) (Finset.mem_univ i₂),
            ← Finset.add_sum_erase (Finset.univ.erase i₂) (fun i ↦ p i * w i) hi₁_mem]
          have h_rest : ∑ i ∈ (Finset.univ.erase i₂).erase i₁, p' i * w' i =
              ∑ i ∈ (Finset.univ.erase i₂).erase i₁, p i * w i :=
            Finset.sum_congr rfl fun i hi ↦ by
              have hi1 : i ≠ i₁ := Finset.ne_of_mem_erase hi
              have hi2 : i ≠ i₂ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
              simp [p', w', hi1, hi2]
          rw [h_rest]
          simp only [p', w', ↓reduceIte, hne.symm, mul_zero, zero_add]
          linarith [h₁]
        have he_eq : ∑ i, p' i * binEntropy (w' i) = ∑ i, p i * binEntropy (w i) := by
          have hi₁_mem : i₁ ∈ Finset.univ.erase i₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase Finset.univ (fun i ↦ p' i * binEntropy (w' i))
              (Finset.mem_univ i₂),
            ← Finset.add_sum_erase (Finset.univ.erase i₂) (fun i ↦ p' i * binEntropy (w' i))
              hi₁_mem]
          rw [← Finset.add_sum_erase Finset.univ (fun i ↦ p i * binEntropy (w i))
              (Finset.mem_univ i₂),
            ← Finset.add_sum_erase (Finset.univ.erase i₂) (fun i ↦ p i * binEntropy (w i))
              hi₁_mem]
          have h_rest : ∑ i ∈ (Finset.univ.erase i₂).erase i₁, p' i * binEntropy (w' i) =
              ∑ i ∈ (Finset.univ.erase i₂).erase i₁, p i * binEntropy (w i) :=
            Finset.sum_congr rfl fun i hi ↦ by
              have hi1 : i ≠ i₁ := Finset.ne_of_mem_erase hi
              have hi2 : i ≠ i₂ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
              simp [p', w', hi1, hi2]
          rw [h_rest]
          simp only [p', w', ↓reduceIte, hne.symm, binEntropy_zero, mul_zero, zero_add]
          linarith [h₂]
        have hmul_step := sum_binEntropy_mul_step hne hp₀ hw hitem2 hitem3
        exact ⟨q, hq, y, hy, hm.trans hm_eq, he.trans he_eq, hmul.trans hmul_step⟩
  exact h_ind (supportCard p w) p w rfl hp₀ hp₁ hw

/-- Finite-sum form of `\label{C:nyssa}`: for finite weights `p i ≥ 0` summing to `1` and points
`w i ∈ [0, 1]` with positive mean `t = ∑ i, p i * w i`, letting `u = ∑ i, p i * binEntropy (w i)`
and `v = binEntropyDivInv (u / t)`, one has `t ^ 2 * binEntropy (v ^ 2) / v ^ 2 ≤ ∑ i, ∑ j, p i *
p j * binEntropy (w i * w j)`. -/
theorem mul_binEntropy_div_sq_le_sum_binEntropy_mul {ι : Type*} [Fintype ι]
    {p w : ι → ℝ} (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    (hw : ∀ i, w i ∈ Icc (0 : ℝ) 1) (ht₀ : 0 < ∑ i, p i * w i) :
    (∑ i, p i * w i) ^ 2 *
        binEntropy (binEntropyDivInv ((∑ i, p i * binEntropy (w i)) / (∑ i, p i * w i)) ^ 2) /
        (binEntropyDivInv ((∑ i, p i * binEntropy (w i)) / (∑ i, p i * w i))) ^ 2 ≤
      ∑ i, ∑ j, p i * p j * binEntropy (w i * w j) := by
  obtain ⟨q, _, y, hy, hm, he, hmul⟩ := exists_twoPoint_le_sum_binEntropy_mul hp₀ hp₁ hw
  have hqy_pos : 0 < q * y := by linarith
  have hq_pos : 0 < q := by nlinarith [hy.1]
  have hy_eq : binEntropyDivInv ((∑ i, p i * binEntropy (w i)) / (∑ i, p i * w i)) = y := by
    rw [← hm, ← he, binEntropyDivInv_eq_iff]
    · rw [binEntropyDiv_def]
      field_simp [hq_pos.ne', hy.1.ne']
    · exact div_nonneg (mul_nonneg hq_pos.le (binEntropy_nonneg hy.1.le hy.2)) hqy_pos.le
    · exact hy
  rw [hy_eq, ← hm]
  have hsq : (q * y) ^ 2 * binEntropy (y ^ 2) / y ^ 2 = q ^ 2 * binEntropy (y ^ 2) := by
    field_simp [hy.1.ne']
  linarith [hsq, hmul]

/-- In nats, binary entropy is strictly less than `1` everywhere since
`binEntropy t ≤ log 2 < 1`. -/
theorem binEntropy_lt_one (t : ℝ) : binEntropy t < 1 :=
  binEntropy_le_log_two.trans_lt (lt_trans log_two_lt_d9 (by norm_num))

section MeasurePart

open MeasureTheory
open scoped ENNReal

/-! ### Discretization of Borel probability measures on `[0, 1]` -/

private noncomputable def unitPart (n : ℕ) : Option (Fin (n + 1)) → Set ℝ
  | none => {0}
  | some k => Ioc ((k : ℝ) / (n + 1 : ℝ)) (((k : ℝ) + 1) / (n + 1 : ℝ))

private noncomputable def unitPoint (n : ℕ) : Option (Fin (n + 1)) → ℝ
  | none => 0
  | some k => ((k : ℝ) + 1) / (n + 1 : ℝ)

private lemma unitPart_measurableSet (n : ℕ) (i : Option (Fin (n + 1))) :
    MeasurableSet (unitPart n i) := by
  cases i with
  | none => exact measurableSet_singleton 0
  | some k => exact measurableSet_Ioc

private lemma unitPart_pairwise_disjoint (n : ℕ) :
    Pairwise (fun i j ↦ Disjoint (unitPart n i) (unitPart n j)) := by
  have hlt_disjoint : ∀ a b : Fin (n + 1), a < b →
      Disjoint (unitPart n (some a)) (unitPart n (some b)) := by
    intro a b hab
    rw [Set.disjoint_iff]
    rintro x ⟨hx₁, hx₂⟩
    simp only [unitPart, mem_Ioc] at hx₁ hx₂
    have hle : ((a : ℝ) + 1) / (n + 1 : ℝ) ≤ (b : ℝ) / (n + 1 : ℝ) := by
      gcongr
      exact_mod_cast Nat.succ_le_of_lt hab
    linarith [hx₁.2, hx₂.1]
  intro i j hij
  rcases i with _ | k₁ <;> rcases j with _ | k₂
  · exact absurd rfl hij
  · dsimp only [unitPart]
    rw [Set.disjoint_singleton_left]
    simp only [mem_Ioc, not_and, not_le]
    intro hlt
    exfalso
    have hnonneg : (0 : ℝ) ≤ (k₂ : ℝ) / (n + 1 : ℝ) := by positivity
    linarith
  · dsimp only [unitPart]
    rw [Set.disjoint_singleton_right]
    simp only [mem_Ioc, not_and, not_le]
    intro hlt
    exfalso
    have hnonneg : (0 : ℝ) ≤ (k₁ : ℝ) / (n + 1 : ℝ) := by positivity
    linarith
  · have hne : k₁ ≠ k₂ := fun h ↦ hij (congrArg some h)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hlt_disjoint k₁ k₂ hlt
    · exact (hlt_disjoint k₂ k₁ hlt).symm

private lemma iUnion_unitPart (n : ℕ) : (⋃ i, unitPart n i) = Icc (0 : ℝ) 1 := by
  ext x
  simp only [mem_iUnion, mem_Icc]
  constructor
  · rintro ⟨i, hi⟩
    cases i with
    | none =>
      simp only [unitPart, mem_singleton_iff] at hi
      subst hi
      exact ⟨le_rfl, zero_le_one⟩
    | some k =>
      simp only [unitPart, mem_Ioc] at hi
      have hnonneg : (0 : ℝ) ≤ (k : ℝ) / (n + 1 : ℝ) := by positivity
      have hle1 : ((k : ℝ) + 1) / (n + 1 : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast Nat.succ_le_of_lt k.isLt
      exact ⟨(hnonneg.trans_lt hi.1).le, hi.2.trans hle1⟩
  · rintro ⟨hx0, hx1⟩
    rcases hx0.eq_or_lt with rfl | hx_pos
    · exact ⟨none, by simp [unitPart]⟩
    · have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have hxn_pos : 0 < x * (n + 1 : ℝ) := mul_pos hx_pos hn_pos
      have hxn_le : x * (n + 1 : ℝ) ≤ (n + 1 : ℝ) := by nlinarith
      let c := Nat.ceil (x * (n + 1 : ℝ))
      have hc_pos : 0 < c := Nat.ceil_pos.mpr hxn_pos
      have hc_le : c ≤ n + 1 := Nat.ceil_le.mpr (by exact_mod_cast hxn_le)
      let k : Fin (n + 1) := ⟨c - 1, by omega⟩
      refine ⟨some k, ?_⟩
      simp only [unitPart, mem_Ioc]
      have hk_cast : (k : ℝ) = (c : ℝ) - 1 := by
        simp only [k]
        rw [Nat.cast_sub hc_pos, Nat.cast_one]
      have hk1_cast : (k : ℝ) + 1 = (c : ℝ) := by linarith
      have hk_lt : (k : ℝ) < x * (n + 1 : ℝ) := by
        have hlt : c - 1 < Nat.ceil (x * (n + 1 : ℝ)) := Nat.sub_lt hc_pos zero_lt_one
        have hlt' := Nat.lt_ceil.mp hlt
        simpa [k] using hlt'
      have hle_c : x * (n + 1 : ℝ) ≤ (k : ℝ) + 1 := by
        rw [hk1_cast]
        exact Nat.le_ceil _
      exact ⟨(div_lt_iff₀ hn_pos).mpr hk_lt, (le_div_iff₀ hn_pos).mpr hle_c⟩

private lemma unitPoint_mem_Icc (n : ℕ) (i : Option (Fin (n + 1))) :
    unitPoint n i ∈ Icc (0 : ℝ) 1 := by
  cases i with
  | none => exact ⟨le_rfl, zero_le_one⟩
  | some k =>
    rw [unitPoint]
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.succ_le_of_lt k.isLt

private lemma dist_le_of_mem_unitPart (n : ℕ) (i : Option (Fin (n + 1))) {x : ℝ}
    (hx : x ∈ unitPart n i) : dist x (unitPoint n i) ≤ 1 / (n + 1 : ℝ) := by
  cases i with
  | none =>
    simp only [unitPart, mem_singleton_iff] at hx
    subst hx
    simp only [unitPoint, dist_self]
    positivity
  | some k =>
    simp only [unitPart, mem_Ioc] at hx
    simp only [unitPoint, Real.dist_eq]
    have hdiff_nonneg : 0 ≤ ((k : ℝ) + 1) / (n + 1 : ℝ) - x := sub_nonneg.mpr hx.2
    rw [abs_sub_comm, abs_of_nonneg hdiff_nonneg]
    have hstep : ((k : ℝ) + 1) / (n + 1 : ℝ) - (k : ℝ) / (n + 1 : ℝ) = 1 / (n + 1 : ℝ) := by
      ring
    linarith [hx.1, hstep]

private lemma prod_compl_Icc_eq_zero {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Icc (0 : ℝ) 1)ᶜ = 0) :
    (ν.prod ν) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [compl_prod_eq_union]
  exact measure_union_null (by simp [Measure.prod_prod, hν]) (by simp [Measure.prod_prod, hν])

private lemma integrable_binEntropy_mul_prod {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Icc (0 : ℝ) 1)ᶜ = 0) :
    Integrable (fun z : ℝ × ℝ ↦ binEntropy (z.1 * z.2)) (ν.prod ν) := by
  have hf_cont : Continuous (fun z : ℝ × ℝ ↦ binEntropy (z.1 * z.2)) :=
    binEntropy_continuous.comp (continuous_fst.mul continuous_snd)
  have h_ae : ∀ᵐ z ∂(ν.prod ν), z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ae_iff.mpr (prod_compl_Icc_eq_zero hν)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    hf_cont.continuousOn
  exact Integrable.of_bound hf_cont.aestronglyMeasurable C (h_ae.mono fun z hz ↦ hC z hz)

private lemma tendsto_sum_integral_of_partition {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (ν : Measure X) [IsProbabilityMeasure ν] {S : Set X} (hSc : IsCompact S)
    (hSν : ν Sᶜ = 0) {ι : ℕ → Type*} [∀ m, Fintype (ι m)]
    (P : ∀ m, ι m → Set X) (c : ∀ m, ι m → X)
    (hPm : ∀ m i, MeasurableSet (P m i))
    (hPd : ∀ m, Pairwise (fun i j ↦ Disjoint (P m i) (P m j)))
    (hPu : ∀ m, (⋃ i, P m i) = S)
    (hcS : ∀ m i, c m i ∈ S)
    (hmesh : ∀ δ > 0, ∀ᶠ m in atTop, ∀ i, ∀ x ∈ P m i, dist x (c m i) < δ)
    {f : X → ℝ} (hf : Continuous f) :
    Tendsto (fun m ↦ ∑ i, ν.real (P m i) * f (c m i)) atTop (𝓝 (∫ x, f x ∂ν)) := by
  have h_ae : ∀ᵐ x ∂ν, x ∈ S := ae_iff.mpr hSν
  obtain ⟨C, hC⟩ := hSc.exists_bound_of_continuousOn hf.continuousOn
  have hf_int : Integrable f ν :=
    Integrable.of_bound hf.aestronglyMeasurable C (h_ae.mono fun x hx ↦ hC x hx)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hSc.uniformContinuousOn_of_continuous hf.continuousOn) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hmesh δ hδ_pos)
  refine ⟨N, fun m hm ↦ ?_⟩
  have h_int_eq : ∫ x, f x ∂ν = ∑ i, ∫ x in P m i, f x ∂ν := by
    rw [integral_eq_setIntegral h_ae, ← hPu m,
      integral_iUnion_fintype (hPm m) (hPd m) (fun _ ↦ hf_int.integrableOn)]
  have h_term : ∀ i, ν.real (P m i) * f (c m i) = ∫ _ in P m i, f (c m i) ∂ν := by
    intro i
    simp
  have h_diff : ∑ i, ν.real (P m i) * f (c m i) - ∫ x, f x ∂ν =
      ∑ i, ∫ x in P m i, (f (c m i) - f x) ∂ν := by
    rw [h_int_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h_term i, ← integral_sub (integrableOn_const (measure_ne_top _ _)) hf_int.integrableOn]
  rw [Real.dist_eq, h_diff]
  have h_abs : |∑ i, ∫ x in P m i, (f (c m i) - f x) ∂ν| ≤
      ∑ i, ∫ x in P m i, |f (c m i) - f x| ∂ν := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun x ↦ f (c m i) - f x)
  have h_piece : ∀ i, ∫ x in P m i, |f (c m i) - f x| ∂ν ≤ ν.real (P m i) * (ε / 2) := by
    intro i
    have h_const_eq : ∫ _ in P m i, (ε / 2) ∂ν = ν.real (P m i) * (ε / 2) := by
      simp
    rw [← h_const_eq]
    refine setIntegral_mono_on ?_ (integrableOn_const (measure_ne_top _ _)) (hPm m i) fun x hx ↦ ?_
    · exact ((integrableOn_const (measure_ne_top _ _)).sub hf_int.integrableOn).abs
    · have hxS : x ∈ S := by
        rw [← hPu m]
        exact mem_iUnion.mpr ⟨i, hx⟩
      have hdist : dist x (c m i) < δ := hN m hm i x hx
      rw [← Real.dist_eq]
      exact (hδ (c m i) (hcS m i) x hxS (by rwa [dist_comm])).le
  have h_sum_weights : ∑ i, ν.real (P m i) ≤ 1 := by
    rw [← measureReal_iUnion_fintype (hPd m) (hPm m), hPu m]
    calc ν.real S ≤ ν.real univ := measureReal_mono (subset_univ S)
      _ = 1 := by simp
  have h_bound : ∑ i, ∫ x in P m i, |f (c m i) - f x| ∂ν ≤ ε / 2 := by
    calc ∑ i, ∫ x in P m i, |f (c m i) - f x| ∂ν
      _ ≤ ∑ i, ν.real (P m i) * (ε / 2) := Finset.sum_le_sum fun i _ ↦ h_piece i
      _ = (∑ i, ν.real (P m i)) * (ε / 2) := by rw [Finset.sum_mul]
      _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right h_sum_weights (half_pos hε).le
      _ = ε / 2 := one_mul _
  linarith [h_abs, h_bound]

private lemma twoPoint_measure_properties (q y : ℝ) (hq : q ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) :
    let ν : Measure ℝ := ENNReal.ofReal q • Measure.dirac y +
      ENNReal.ofReal (1 - q) • Measure.dirac 0
    IsProbabilityMeasure ν ∧ ν (Icc (0 : ℝ) 1)ᶜ = 0 ∧ (ν.support \ {0}).Subsingleton ∧
      (∀ f : ℝ → ℝ, Continuous f → ∫ x, f x ∂ν = q * f y + (1 - q) * f 0) ∧
      ∫ z : ℝ × ℝ, binEntropy (z.1 * z.2) ∂(ν.prod ν) = q ^ 2 * binEntropy (y ^ 2) := by
  intro ν
  have hprob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hq.1 (sub_nonneg.mpr hq.2), add_sub_cancel, ENNReal.ofReal_one]
  have hsupp_Icc : ν (Icc (0 : ℝ) 1)ᶜ = 0 := by
    simp only [ν, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Icc.compl]
    have hyc : y ∉ (Icc (0 : ℝ) 1)ᶜ := notMem_compl_iff.mpr hy
    have h0c : (0 : ℝ) ∉ (Icc (0 : ℝ) 1)ᶜ := notMem_compl_iff.mpr ⟨le_rfl, zero_le_one⟩
    simp [hyc, h0c]
  have hsupp_zero_y : ν ({0, y} : Set ℝ)ᶜ = 0 := by
    have h0y_meas : MeasurableSet ({0, y} : Set ℝ)ᶜ :=
      (measurableSet_singleton y |>.insert 0).compl
    simp only [ν, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ h0y_meas]
    have hyc : y ∉ ({0, y} : Set ℝ)ᶜ := notMem_compl_iff.mpr (by simp)
    have h0c : (0 : ℝ) ∉ ({0, y} : Set ℝ)ᶜ := notMem_compl_iff.mpr (by simp)
    simp [hyc, h0c]
  have hsub : (ν.support \ {0}).Subsingleton := by
    have hclosed : IsClosed ({0, y} : Set ℝ) := (Set.finite_singleton y |>.insert 0).isClosed
    have hsub_pair : ν.support ⊆ {0, y} := Measure.support_subset_of_isClosed hclosed hsupp_zero_y
    refine Set.Subsingleton.anti ?_ (Set.sdiff_subset_sdiff_left hsub_pair)
    intro a ha b hb
    simp only [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff] at ha hb
    rcases ha.1 with rfl | rfl
    · exact absurd rfl ha.2
    · rcases hb.1 with rfl | rfl
      · exact absurd rfl hb.2
      · rfl
  have hint : ∀ f : ℝ → ℝ, Continuous f → ∫ x, f x ∂ν = q * f y + (1 - q) * f 0 := by
    intro f hf
    have hint1 : Integrable f (ENNReal.ofReal q • Measure.dirac y) :=
      (Integrable.of_bound hf.aestronglyMeasurable (‖f y‖)
        (ae_iff.mpr (by simp))).smul_measure (by simp)
    have hint2 : Integrable f (ENNReal.ofReal (1 - q) • Measure.dirac 0) :=
      (Integrable.of_bound hf.aestronglyMeasurable (‖f 0‖)
        (ae_iff.mpr (by simp))).smul_measure (by simp)
    dsimp [ν]
    rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal hq.1,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hq.2), smul_eq_mul, smul_eq_mul]
  have hprod : ∫ z : ℝ × ℝ, binEntropy (z.1 * z.2) ∂(ν.prod ν) = q ^ 2 * binEntropy (y ^ 2) := by
    rw [integral_prod _ (integrable_binEntropy_mul_prod hsupp_Icc)]
    have h_inner : ∀ x : ℝ, ∫ z₂, binEntropy (x * z₂) ∂ν = q * binEntropy (x * y) := by
      intro x
      have hcx : Continuous (fun z₂ : ℝ ↦ binEntropy (x * z₂)) :=
        binEntropy_continuous.comp (continuous_const.mul continuous_id)
      rw [hint (fun z₂ ↦ binEntropy (x * z₂)) hcx]
      simp
    simp_rw [h_inner]
    have h_outer : Continuous (fun x : ℝ ↦ q * binEntropy (x * y)) :=
      continuous_const.mul (binEntropy_continuous.comp (continuous_id.mul continuous_const))
    rw [hint (fun x ↦ q * binEntropy (x * y)) h_outer]
    simp only [zero_mul, binEntropy_zero, mul_zero, add_zero, ← sq]
    ring
  exact ⟨hprob, hsupp_Icc, hsub, hint, hprod⟩

/-- General Borel probability measure version of `\label{T:tegan}`: for any Borel probability
measure `μ` on `ℝ` supported on `[0, 1]`, there exists a Borel probability measure `ν` on `ℝ`
supported on `[0, 1]` with at most one non-zero point in its support
(`(ν.support \ {0}).Subsingleton`) having the same mean and expected binary entropy as `μ` and no
larger expected joint binary entropy `∫ z, binEntropy (z.1 * z.2) ∂(ν.prod ν)`. -/
theorem exists_twoPoint_measure_binEntropy_mul_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν (Icc (0 : ℝ) 1)ᶜ = 0 ∧
      (ν.support \ {0}).Subsingleton ∧
      (∫ x, x ∂ν) = (∫ x, x ∂μ) ∧
      (∫ x, binEntropy x ∂ν) = (∫ x, binEntropy x ∂μ) ∧
      (∫ z : ℝ × ℝ, binEntropy (z.1 * z.2) ∂(ν.prod ν)) ≤
        ∫ z : ℝ × ℝ, binEntropy (z.1 * z.2) ∂(μ.prod μ) := by
  let p : ∀ m : ℕ, Option (Fin (m + 1)) → ℝ := fun m i ↦ μ.real (unitPart m i)
  let w : ∀ m : ℕ, Option (Fin (m + 1)) → ℝ := fun m i ↦ unitPoint m i
  have hpart_props : ∀ m : ℕ, ∃ q ∈ Icc (0 : ℝ) 1, ∃ y ∈ Ioc (0 : ℝ) 1,
      q * y = ∑ i, p m i * w m i ∧
      q * binEntropy y = ∑ i, p m i * binEntropy (w m i) ∧
      q ^ 2 * binEntropy (y ^ 2) ≤ ∑ i, ∑ j, p m i * p m j * binEntropy (w m i * w m j) := by
    intro m
    refine exists_twoPoint_le_sum_binEntropy_mul (fun _ ↦ measureReal_nonneg) ?_
      (fun i ↦ unitPoint_mem_Icc m i)
    dsimp [p]
    rw [← measureReal_iUnion_fintype (unitPart_pairwise_disjoint m) (unitPart_measurableSet m),
      iUnion_unitPart m]
    have hIcc : μ (Icc (0 : ℝ) 1) = 1 := by
      have huniv : μ (Icc (0 : ℝ) 1) + μ (Icc (0 : ℝ) 1)ᶜ = μ univ :=
        measure_add_measure_compl measurableSet_Icc
      rw [hμ, add_zero, measure_univ] at huniv
      exact huniv
    simp [Measure.real, hIcc]
  choose qm hqm ym hym hqm_mean hqm_ent hqm_mul using hpart_props
  let z : ℕ → ℝ × ℝ := fun m ↦ (qm m, ym m)
  have hz_mem : ∀ m, z m ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun m ↦
    ⟨hqm m, ⟨(hym m).1.le, (hym m).2⟩⟩
  obtain ⟨⟨q, y⟩, hqy_mem, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hz_mem
  have hq_lim : Tendsto (qm ∘ φ) atTop (𝓝 q) := continuous_fst.continuousAt.tendsto.comp hφ_lim
  have hy_lim : Tendsto (ym ∘ φ) atTop (𝓝 y) := continuous_snd.continuousAt.tendsto.comp hφ_lim
  have hmesh1 : ∀ δ > 0, ∀ᶠ m in atTop, ∀ i, ∀ x ∈ unitPart m i,
      dist x (unitPoint m i) < δ := by
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    rw [eventually_atTop]
    refine ⟨N, fun m hm i x hx ↦ ?_⟩
    have hle : dist x (unitPoint m i) ≤ 1 / (m + 1 : ℝ) := dist_le_of_mem_unitPart m i hx
    have hN' : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    exact hle.trans_lt (hN'.trans_lt hN)
  have h_t1 : Tendsto (fun m ↦ ∑ i, p m i * w m i) atTop (𝓝 (∫ x, x ∂μ)) :=
    tendsto_sum_integral_of_partition μ isCompact_Icc hμ unitPart unitPoint
      unitPart_measurableSet unitPart_pairwise_disjoint iUnion_unitPart unitPoint_mem_Icc
      hmesh1 continuous_id
  have h_t2 : Tendsto (fun m ↦ ∑ i, p m i * binEntropy (w m i)) atTop
      (𝓝 (∫ x, binEntropy x ∂μ)) :=
    tendsto_sum_integral_of_partition μ isCompact_Icc hμ unitPart unitPoint
      unitPart_measurableSet unitPart_pairwise_disjoint iUnion_unitPart unitPoint_mem_Icc
      hmesh1 binEntropy_continuous
  have hμ_prod : (μ.prod μ) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)ᶜ = 0 :=
    prod_compl_Icc_eq_zero hμ
  let P2 : ∀ m, Option (Fin (m + 1)) × Option (Fin (m + 1)) → Set (ℝ × ℝ) :=
    fun m ij ↦ unitPart m ij.1 ×ˢ unitPart m ij.2
  let c2 : ∀ m, Option (Fin (m + 1)) × Option (Fin (m + 1)) → ℝ × ℝ :=
    fun m ij ↦ (unitPoint m ij.1, unitPoint m ij.2)
  have hP2m : ∀ m ij, MeasurableSet (P2 m ij) := fun m ij ↦
    (unitPart_measurableSet m ij.1).prod (unitPart_measurableSet m ij.2)
  have hP2d : ∀ m, Pairwise (fun ij₁ ij₂ ↦ Disjoint (P2 m ij₁) (P2 m ij₂)) := by
    intro m ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne
    by_cases hi : i₁ = i₂
    · have hj : j₁ ≠ j₂ := fun h ↦ hne (Prod.ext hi h)
      exact Set.disjoint_prod.mpr (Or.inr (unitPart_pairwise_disjoint m hj))
    · exact Set.disjoint_prod.mpr (Or.inl (unitPart_pairwise_disjoint m hi))
  have hP2u : ∀ m, (⋃ ij, P2 m ij) = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    intro m
    ext ⟨x₁, x₂⟩
    simp only [P2, mem_iUnion, mem_prod, Prod.exists]
    constructor
    · rintro ⟨i, j, hx₁, hx₂⟩
      refine ⟨?_, ?_⟩
      · rw [← iUnion_unitPart m]; exact mem_iUnion.mpr ⟨i, hx₁⟩
      · rw [← iUnion_unitPart m]; exact mem_iUnion.mpr ⟨j, hx₂⟩
    · rintro ⟨hx₁, hx₂⟩
      rw [← iUnion_unitPart m] at hx₁ hx₂
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx₁
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx₂
      exact ⟨i, j, hi, hj⟩
  have hc2S : ∀ m ij, c2 m ij ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun m ij ↦
    ⟨unitPoint_mem_Icc m ij.1, unitPoint_mem_Icc m ij.2⟩
  have hmesh2 : ∀ δ > 0, ∀ᶠ m in atTop, ∀ ij, ∀ z ∈ P2 m ij, dist z (c2 m ij) < δ := by
    intro δ hδ
    filter_upwards [hmesh1 δ hδ] with m hm ⟨i, j⟩ ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
    exact max_lt (hm i x₁ hx₁) (hm j x₂ hx₂)
  have h_t3_raw := tendsto_sum_integral_of_partition (μ.prod μ)
    (isCompact_Icc.prod isCompact_Icc) hμ_prod P2 c2 hP2m hP2d hP2u hc2S hmesh2
    (binEntropy_continuous.comp (continuous_fst.mul continuous_snd))
  have h_t3 : Tendsto (fun m ↦ ∑ i, ∑ j, p m i * p m j * binEntropy (w m i * w m j))
      atTop (𝓝 (∫ z : ℝ × ℝ, binEntropy (z.1 * z.2) ∂(μ.prod μ))) := by
    refine h_t3_raw.congr fun m ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [P2, c2, p, w, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
  have h_mean_eq : q * y = ∫ x, x ∂μ := by
    have hlim_l : Tendsto (fun n ↦ qm (φ n) * ym (φ n)) atTop (𝓝 (q * y)) :=
      hq_lim.mul hy_lim
    have hlim_r : Tendsto (fun n ↦ qm (φ n) * ym (φ n)) atTop (𝓝 (∫ x, x ∂μ)) := by
      simp_rw [hqm_mean]
      exact h_t1.comp hφ_mono.tendsto_atTop
    exact tendsto_nhds_unique hlim_l hlim_r
  have h_ent_eq : q * binEntropy y = ∫ x, binEntropy x ∂μ := by
    have hlim_l : Tendsto (fun n ↦ qm (φ n) * binEntropy (ym (φ n))) atTop
        (𝓝 (q * binEntropy y)) :=
      hq_lim.mul (binEntropy_continuous.tendsto y |>.comp hy_lim)
    have hlim_r : Tendsto (fun n ↦ qm (φ n) * binEntropy (ym (φ n))) atTop
        (𝓝 (∫ x, binEntropy x ∂μ)) := by
      simp_rw [hqm_ent]
      exact h_t2.comp hφ_mono.tendsto_atTop
    exact tendsto_nhds_unique hlim_l hlim_r
  have h_mul_le : q ^ 2 * binEntropy (y ^ 2) ≤
      ∫ z : ℝ × ℝ, binEntropy (z.1 * z.2) ∂(μ.prod μ) := by
    have hlim_l : Tendsto (fun n ↦ qm (φ n) ^ 2 * binEntropy (ym (φ n) ^ 2)) atTop
        (𝓝 (q ^ 2 * binEntropy (y ^ 2))) :=
      (hq_lim.pow 2).mul (binEntropy_continuous.tendsto (y ^ 2) |>.comp (hy_lim.pow 2))
    have hlim_r : Tendsto
        (fun n ↦ ∑ i, ∑ j, p (φ n) i * p (φ n) j * binEntropy (w (φ n) i * w (φ n) j))
        atTop (𝓝 (∫ z : ℝ × ℝ, binEntropy (z.1 * z.2) ∂(μ.prod μ))) :=
      h_t3.comp hφ_mono.tendsto_atTop
    exact le_of_tendsto_of_tendsto hlim_l hlim_r (Eventually.of_forall fun n ↦ hqm_mul (φ n))
  obtain ⟨hprob, hsupp_Icc, hsub, hint, hprod⟩ :=
    twoPoint_measure_properties q y hqy_mem.1 hqy_mem.2
  refine ⟨_, hprob, hsupp_Icc, hsub, ?_, ?_, ?_⟩
  · rw [hint (fun x ↦ x) continuous_id, mul_zero, add_zero, h_mean_eq]
  · rw [hint binEntropy binEntropy_continuous, binEntropy_zero, mul_zero, add_zero, h_ent_eq]
  · rw [hprod]
    exact h_mul_le

/-! ### Exact minimization of joint entropy -/

private lemma twoPoint_params_of_subsingleton_support (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Icc (0 : ℝ) 1)ᶜ = 0) (hsub : (ν.support \ {0}).Subsingleton)
    {t : ℝ} (ht₀ : 0 < t) (hx : (∫ x, x ∂ν) = t) :
    ∃ v' ∈ Ioc (0 : ℝ) 1, ∃ q ∈ Ioc (0 : ℝ) 1,
      (∫ x, x ∂ν) = q * v' ∧
      (∫ x, binEntropy x ∂ν) = q * binEntropy v' ∧
      ∫ z : ℝ × ℝ, binEntropy (z.1 * z.2) ∂(ν.prod ν) = q ^ 2 * binEntropy (v' ^ 2) := by
  have hsupp_compl : ν ν.supportᶜ = 0 := Measure.measure_compl_support
  have hsupp_Icc : ν.support ⊆ Icc (0 : ℝ) 1 := Measure.support_subset_of_isClosed isClosed_Icc hν
  have hne_empty : (ν.support \ {0}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub0 : ν.support ⊆ {0} := Set.sdiff_eq_empty.mp hempty
    have h0c : ν ({0} : Set ℝ)ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr hsub0) hsupp_compl
    have h_ae0 : ∀ᵐ x ∂ν, x = 0 := ae_iff.mpr h0c
    have hx0 : ∫ x, x ∂ν = 0 := by
      rw [integral_congr_ae h_ae0, integral_zero]
    linarith
  obtain ⟨v', hv'⟩ := hne_empty
  have hv'_mem : v' ∈ Ioc (0 : ℝ) 1 := by
    have hv'_Icc := hsupp_Icc hv'.1
    have hv'_ne : v' ≠ 0 := hv'.2
    exact ⟨lt_of_le_of_ne hv'_Icc.1 hv'_ne.symm, hv'_Icc.2⟩
  have hsupp_sub : ν.support ⊆ {0, v'} := by
    intro x hx
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hx_diff : x ∈ ν.support \ {0} := ⟨hx, hx0⟩
      simp [hsub hx_diff hv']
  have hnull : ν ({0, v'} : Set ℝ)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hsupp_sub) hsupp_compl
  have h_ae_pair : ∀ᵐ x ∂ν, x ∈ ({0, v'} : Set ℝ) := ae_iff.mpr hnull
  have hint_pair : ∀ f : ℝ → ℝ, Continuous f →
      ∫ x, f x ∂ν = ν.real {0} * f 0 + ν.real {v'} * f v' := by
    intro f hf
    have h_ae_Icc : ∀ᵐ x ∂ν, x ∈ Icc (0 : ℝ) 1 := ae_iff.mpr hν
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
    have hf_int : Integrable f ν :=
      Integrable.of_bound hf.aestronglyMeasurable C (h_ae_Icc.mono fun x hx ↦ hC x hx)
    rw [integral_eq_setIntegral h_ae_pair]
    have hpair_eq : ({0, v'} : Set ℝ) = {0} ∪ {v'} := by ext; simp; tauto
    rw [hpair_eq, setIntegral_union (Set.disjoint_singleton.mpr hv'_mem.1.ne)
      (measurableSet_singleton v') hf_int.integrableOn hf_int.integrableOn]
    simp [Measure.real]
  have hq_le : ν.real {v'} ≤ 1 := by
    calc ν.real {v'} ≤ ν.real univ := measureReal_mono (subset_univ _)
      _ = 1 := by simp
  have hx_eq : (∫ x, x ∂ν) = ν.real {v'} * v' := by
    rw [hint_pair (fun x ↦ x) continuous_id]
    simp
  have hq_pos : 0 < ν.real {v'} := by
    nlinarith [hx, hx_eq, hv'_mem.1]
  have he_eq : (∫ x, binEntropy x ∂ν) = ν.real {v'} * binEntropy v' := by
    rw [hint_pair binEntropy binEntropy_continuous]
    simp
  have hprod_eq : ∫ z : ℝ × ℝ, binEntropy (z.1 * z.2) ∂(ν.prod ν) =
      (ν.real {v'}) ^ 2 * binEntropy (v' ^ 2) := by
    rw [integral_prod _ (integrable_binEntropy_mul_prod hν)]
    have h_inner : ∀ x : ℝ, ∫ z₂, binEntropy (x * z₂) ∂ν = ν.real {v'} * binEntropy (x * v') := by
      intro x
      rw [hint_pair (fun z₂ ↦ binEntropy (x * z₂))
        (binEntropy_continuous.comp (continuous_const.mul continuous_id))]
      simp
    simp_rw [h_inner]
    rw [hint_pair (fun x ↦ ν.real {v'} * binEntropy (x * v'))
      (continuous_const.mul (binEntropy_continuous.comp (continuous_id.mul continuous_const)))]
    simp only [zero_mul, binEntropy_zero, mul_zero, ← sq]
    ring
  exact ⟨v', hv'_mem, ν.real {v'}, ⟨hq_pos, hq_le⟩, hx_eq, he_eq, hprod_eq⟩

/-- Lower bound of `\label{C:nyssa}`: for `t > 0`, any Borel probability measure `μ` on `[0, 1]`
with `∫ x, x ∂μ = t` and `∫ x, binEntropy x ∂μ = u` satisfies
`t ^ 2 * binEntropy (v ^ 2) / v ^ 2 ≤ ∫ z, binEntropy (z.1 * z.2) ∂(μ.prod μ)` where
`v = binEntropyDivInv (u / t)`. -/
theorem mul_binEntropy_div_sq_le_integral_prod {t u : ℝ} (ht₀ : 0 < t)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0)
    (hx : (∫ x, x ∂μ) = t) (hH : (∫ x, binEntropy x ∂μ) = u) :
    t ^ 2 * binEntropy (binEntropyDivInv (u / t) ^ 2) / (binEntropyDivInv (u / t)) ^ 2 ≤
      ∫ z : ℝ × ℝ, binEntropy (z.1 * z.2) ∂(μ.prod μ) := by
  have hu₀ : 0 ≤ u := by
    rw [← hH]
    exact integral_nonneg_of_ae ((ae_iff.mpr hμ).mono fun x hx_mem ↦
      binEntropy_nonneg hx_mem.1 hx_mem.2)
  obtain ⟨ν, hν_prob, hν_supp, hν_sub, hν_x, hν_H, hν_mul⟩ :=
    exists_twoPoint_measure_binEntropy_mul_le μ hμ
  rw [hx] at hν_x
  rw [hH] at hν_H
  obtain ⟨v', hv'_mem, q, hq_mem, hqx, hqH, hq_prod⟩ :=
    twoPoint_params_of_subsingleton_support ν hν_supp hν_sub ht₀ hν_x
  have hv'_eq : binEntropyDivInv (u / t) = v' := by
    rw [binEntropyDivInv_eq_iff (div_nonneg hu₀ ht₀.le) hv'_mem, binEntropyDiv_def]
    have htx : t = q * v' := hν_x.symm.trans hqx
    have huH : u = q * binEntropy v' := hν_H.symm.trans hqH
    rw [htx, huH]
    field_simp [hq_mem.1.ne', hv'_mem.1.ne']
  rw [hv'_eq]
  have hq_eq : q = t / v' := by
    have htx : t = q * v' := hν_x.symm.trans hqx
    field_simp [hv'_mem.1.ne']
    linarith [htx]
  have hval : t ^ 2 * binEntropy (v' ^ 2) / v' ^ 2 = q ^ 2 * binEntropy (v' ^ 2) := by
    rw [hq_eq]
    field_simp [hv'_mem.1.ne']
  linarith [hval, hq_prod, hν_mul]

/-- Attainment of the lower bound in `\label{C:nyssa}`: for `0 < t < 1` and `0 ≤ u ≤ binEntropy t`,
letting `v = binEntropyDivInv (u / t)`, the two-point Borel probability measure putting weight
`t / v` on `v` and `1 - t / v` on `0` has mean `t`, expected binary entropy `u`, and expected joint
binary entropy `t ^ 2 * binEntropy (v ^ 2) / v ^ 2`. -/
theorem exists_measure_integral_prod_eq_mul_binEntropy_div_sq {t u : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    (hu₀ : 0 ≤ u) (hut : u ≤ binEntropy t) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν (Icc (0 : ℝ) 1)ᶜ = 0 ∧
      (∫ x, x ∂ν) = t ∧ (∫ x, binEntropy x ∂ν) = u ∧
      (∫ z : ℝ × ℝ, binEntropy (z.1 * z.2) ∂(ν.prod ν)) =
        t ^ 2 * binEntropy (binEntropyDivInv (u / t) ^ 2) / (binEntropyDivInv (u / t)) ^ 2 := by
  let v := binEntropyDivInv (u / t)
  have hv_mem : v ∈ Ioc (0 : ℝ) 1 := binEntropyDivInv_mem (div_nonneg hu₀ ht₀.le)
  have hf_le : binEntropyDiv v ≤ binEntropyDiv t := by
    dsimp [v]
    rw [binEntropyDiv_binEntropyDivInv (div_nonneg hu₀ ht₀.le), binEntropyDiv_def]
    exact div_le_div_of_nonneg_right hut ht₀.le
  have ht_le_v : t ≤ v := by
    by_contra! hv_lt
    have hanti := strictAntiOn_binEntropyDiv hv_mem ⟨ht₀, ht₁.le⟩ hv_lt
    linarith
  have hq_mem : t / v ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht₀.le hv_mem.1.le, (div_le_one hv_mem.1).mpr ht_le_v⟩
  obtain ⟨hprob, hsupp, _, hint, hprod⟩ :=
    twoPoint_measure_properties (t / v) v hq_mem ⟨hv_mem.1.le, hv_mem.2⟩
  refine ⟨_, hprob, hsupp, ?_, ?_, ?_⟩
  · rw [hint (fun x ↦ x) continuous_id, mul_zero, add_zero]
    exact div_mul_cancel₀ t hv_mem.1.ne'
  · rw [hint binEntropy binEntropy_continuous, binEntropy_zero, mul_zero, add_zero]
    have hdiv : binEntropy v / v = u / t := by
      rw [← binEntropyDiv_def]
      exact binEntropyDiv_binEntropyDivInv (div_nonneg hu₀ ht₀.le)
    calc t / v * binEntropy v = t * (binEntropy v / v) := by ring
      _ = t * (u / t) := by rw [hdiv]
      _ = u := mul_div_cancel₀ u ht₀.ne'
  · rw [hprod]
    dsimp [v]
    ring

/-- Combined minimum formulation of `\label{C:nyssa}`: for `0 < t < 1` and `0 ≤ u ≤ binEntropy t`,
the least value of `∫ z, binEntropy (z.1 * z.2) ∂(μ.prod μ)` over Borel probability measures `μ`
on `[0, 1]` with mean `t` and expected binary entropy `u` is
`t ^ 2 * binEntropy (v ^ 2) / v ^ 2` where `v = binEntropyDivInv (u / t)`. -/
theorem isLeast_integral_prod_binEntropy {t u : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    (hu₀ : 0 ≤ u) (hut : u ≤ binEntropy t) :
    IsLeast
      {val : ℝ | ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Icc (0 : ℝ) 1)ᶜ = 0 ∧
        (∫ x, x ∂μ) = t ∧ (∫ x, binEntropy x ∂μ) = u ∧
        val = ∫ z : ℝ × ℝ, binEntropy (z.1 * z.2) ∂(μ.prod μ)}
      (t ^ 2 * binEntropy (binEntropyDivInv (u / t) ^ 2) / (binEntropyDivInv (u / t)) ^ 2) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨ν, hprob, hsupp, hx, hH, hprod⟩ :=
      exists_measure_integral_prod_eq_mul_binEntropy_div_sq ht₀ ht₁ hu₀ hut
    exact ⟨ν, hprob, hsupp, hx, hH, hprod.symm⟩
  · rintro val ⟨μ, hprob, hsupp, hx, hH, rfl⟩
    exact mul_binEntropy_div_sq_le_integral_prod ht₀ μ hsupp hx hH

/-- Specialization of `isLeast_integral_prod_binEntropy` for `0 < t < 1` and
`0 < u ≤ binEntropy t` (which automatically satisfies `u < 1` in nats by
`binEntropy_lt_one`). -/
theorem isLeast_integral_prod_binEntropy_of_lt_one {t u : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    (hu₀ : 0 < u) (hut : u ≤ binEntropy t) :
    IsLeast
      {val : ℝ | ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Icc (0 : ℝ) 1)ᶜ = 0 ∧
        (∫ x, x ∂μ) = t ∧ (∫ x, binEntropy x ∂μ) = u ∧
        val = ∫ z : ℝ × ℝ, binEntropy (z.1 * z.2) ∂(μ.prod μ)}
      (t ^ 2 * binEntropy (binEntropyDivInv (u / t) ^ 2) / (binEntropyDivInv (u / t)) ^ 2) :=
  isLeast_integral_prod_binEntropy ht₀ ht₁ hu₀.le hut

/-- Unconditional non-degenerate joint-hypothesis witness showing that the hypotheses and
conclusions of `\label{L:ace}` (`exists_ace_pair`, `ace_properties`) and `\label{C:nyssa}`
(`isLeast_integral_prod_binEntropy_of_lt_one`) are jointly satisfiable at strict interior
non-degenerate parameters (`p₁ = 1 / 3`, `p₂ = 2 / 3`, `x₁ = 1 / 4`, `x₂ = 3 / 4`,
`q = aceWeight p₁ p₂ x₁ x₂`, `y = acePoint p₁ p₂ x₁ x₂`, and `t = u = 1 / 2`). -/
theorem exists_nondegenerate_ace_and_nyssa_witness :
    ∃ p₁ p₂ x₁ x₂ q y t u : ℝ,
      0 < p₁ ∧ 0 < p₂ ∧ p₁ + p₂ = 1 ∧
      x₁ ∈ Ioo (0 : ℝ) 1 ∧ x₂ ∈ Ioo (0 : ℝ) 1 ∧ x₁ ≠ x₂ ∧
      q = aceWeight p₁ p₂ x₁ x₂ ∧ y = acePoint p₁ p₂ x₁ x₂ ∧
      0 < q ∧ y ∈ Ioc (0 : ℝ) 1 ∧
      p₁ * x₁ + p₂ * x₂ = q * y ∧
      p₁ * binEntropy x₁ + p₂ * binEntropy x₂ = q * binEntropy y ∧
      (0 < q ∧ q ≤ p₁ + p₂) ∧
      (∀ z ∈ Icc (0 : ℝ) 1,
        q * binEntropy (z * y) ≤ p₁ * binEntropy (z * x₁) + p₂ * binEntropy (z * x₂)) ∧
      q ^ 2 * binEntropy (y ^ 2) ≤
        p₁ ^ 2 * binEntropy (x₁ ^ 2) + 2 * p₁ * p₂ * binEntropy (x₁ * x₂) +
          p₂ ^ 2 * binEntropy (x₂ ^ 2) ∧
      t ∈ Ioo (0 : ℝ) 1 ∧ u ∈ Ioo (0 : ℝ) 1 ∧ u < binEntropy t ∧
      IsLeast
        {val : ℝ | ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Icc (0 : ℝ) 1)ᶜ = 0 ∧
          (∫ x, x ∂μ) = t ∧ (∫ x, binEntropy x ∂μ) = u ∧
          val = ∫ z : ℝ × ℝ, binEntropy (z.1 * z.2) ∂(μ.prod μ)}
        (t ^ 2 * binEntropy (binEntropyDivInv (u / t) ^ 2) /
          (binEntropyDivInv (u / t)) ^ 2) := by
  let p₁ : ℝ := 1 / 3
  let p₂ : ℝ := 2 / 3
  let x₁ : ℝ := 1 / 4
  let x₂ : ℝ := 3 / 4
  let q : ℝ := aceWeight p₁ p₂ x₁ x₂
  let y : ℝ := acePoint p₁ p₂ x₁ x₂
  let t : ℝ := 1 / 2
  let u : ℝ := 1 / 2
  have hp₁ : 0 < p₁ := by norm_num [p₁]
  have hp₂ : 0 < p₂ := by norm_num [p₂]
  have hp_sum : p₁ + p₂ = 1 := by norm_num [p₁, p₂]
  have hx₁ : x₁ ∈ Ioo (0 : ℝ) 1 := by norm_num [x₁]
  have hx₂ : x₂ ∈ Ioo (0 : ℝ) 1 := by norm_num [x₂]
  have hx_ne : x₁ ≠ x₂ := by norm_num [x₁, x₂]
  have hx₁_ioc : x₁ ∈ Ioc (0 : ℝ) 1 := ⟨hx₁.1, hx₁.2.le⟩
  have hx₂_ioc : x₂ ∈ Ioc (0 : ℝ) 1 := ⟨hx₂.1, hx₂.2.le⟩
  have hq : 0 < q := aceWeight_pos hp₁ hp₂ hx₁_ioc hx₂_ioc
  have hy : y ∈ Ioc (0 : ℝ) 1 := acePoint_mem hp₁ hp₂ hx₁_ioc hx₂_ioc
  have h₁ : p₁ * x₁ + p₂ * x₂ = q * y :=
    (aceWeight_mul_acePoint hp₁ hp₂ hx₁_ioc hx₂_ioc).symm
  have h₂ : p₁ * binEntropy x₁ + p₂ * binEntropy x₂ = q * binEntropy y :=
    (aceWeight_mul_binEntropy_acePoint hp₁ hp₂ hx₁_ioc hx₂_ioc).symm
  have hace := ace_properties hp₁ hp₂ hx₁_ioc hx₂_ioc hy h₁ h₂
  have ht : t ∈ Ioo (0 : ℝ) 1 := by norm_num [t]
  have hu : u ∈ Ioo (0 : ℝ) 1 := by norm_num [u]
  have h_bin_half : binEntropy t = log 2 := by
    simp only [t, binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, log_inv]
    ring
  have hu_lt : u < binEntropy t := by
    have hlog2_gt : (1 / 2 : ℝ) < log 2 := lt_trans (by norm_num) log_two_gt_d9
    rw [h_bin_half]
    exact hlog2_gt
  have hnyssa := isLeast_integral_prod_binEntropy_of_lt_one ht.1 ht.2 hu.1 hu_lt.le
  exact ⟨p₁, p₂, x₁, x₂, q, y, t, u,
    hp₁, hp₂, hp_sum, hx₁, hx₂, hx_ne, rfl, rfl, hq, hy, h₁, h₂,
    hace.1, hace.2.1, hace.2.2, ht, hu, hu_lt, hnyssa⟩

end MeasurePart

end Papers.arxiv_2211_13139
