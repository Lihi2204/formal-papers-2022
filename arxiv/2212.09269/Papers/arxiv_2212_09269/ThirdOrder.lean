module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li-Chang Hung, "Generalization of
   Completely Monotone Conjecture for Tsallis entropy", arXiv:2212.09269v1,
   https://arxiv.org/abs/2212.09269. Original paper Copyright (c) 2022 Li-Chang Hung, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09269.PolyOpSimp

import Mathlib.Topology.Order.IntermediateValue

/-!
# Third-Order Time Derivative of Tsallis and Shannon Entropy

Section 5 of Li-Chang Hung, *"Generalization of Completely Monotone Conjecture for Tsallis
entropy"* (`arXiv:2212.09269v1`): spatial integration-by-parts polynomials `T_1, ..., T_7` for
`n = 3`, the sharp repaired positivity characterization for the six-variable sextic polynomial form
together with explicit counterexamples to the published reverse implications, existence and
uniqueness of the real cubic threshold `α_0 ∈ (0.38921, 0.38922)` of `9 α^3 - 12 α^2 + 29 α - 10`,
nonnegativity `(d^3/dt^3) H_α[u(t)] ≥ 0` for `α ∈ (α_0, 1) ∪ (1, 2]`, and both explicit Shannon
(`α = 1`) representations `(a)` and `(b)`.

## Main declarations

* `ibpPoly3_1`–`ibpPoly3_7`, `ibpPoly3`, `ibpPoly3_1_eq_ibpOp`–`ibpPoly3_7_eq_ibpOp`,
  `integral_rpow_mul_ibpPoly3_eq_zero`
* `sexticForm`, `sexticForm_published_2a_counterexample`,
  `sexticForm_published_2b_neg_counterexample`, `sexticForm_published_2b_zero_k6_counterexample`,
  `sexticForm_nonneg_iff`
* `thirdOrderCubic`, `strictMono_thirdOrderCubic`, `existsUnique_thirdOrderCubic_eq_zero`,
  `thirdOrderThreshold`, `thirdOrderCubic_thirdOrderThreshold`, `thirdOrderThreshold_unique`,
  `thirdOrderThreshold_mem_Ioo`, `thirdOrderCubic_nonneg_iff`, `thirdOrderCubic_pos_iff`
* `thirdOrderPoly`, `thirdOrderPoly_ibp_identity`, `exists_c6_c7_thirdOrderPoly_nonneg_iff`,
  `iteratedDeriv_three_tsallisDiffEntropy_eq`, `iteratedDeriv_three_tsallisDiffEntropy_nonneg`,
  `iteratedDeriv_three_tsallisDiffEntropy_nonneg_of_mem_Ioc`
* `iteratedDeriv_three_shannonDiffEntropy_eq`, `iteratedDeriv_three_shannonDiffEntropy_eq_a`,
  `iteratedDeriv_three_shannonDiffEntropy_eq_b`, `iteratedDeriv_three_shannonDiffEntropy_nonneg`

## Source correspondence (`arXiv:2212.09269v1`)

* Lemma 5.1 (`\thlabel{lem: IBP formula for 4th time derivative}`, `main.tex:1178-1202`):
  `ibpPoly3_1`–`ibpPoly3_7`, `ibpPoly3`, and `integral_rpow_mul_ibpPoly3_eq_zero`.
* Lemma 5.2 (`\thlabel{lem: discriminant for the 6th degree poly corresp. 3rd time derivative}`,
  `main.tex:1273-1300`): `sexticForm` and sharp repaired `sexticForm_nonneg_iff`.
* Theorem 5.3 (`\thlabel{def: Third Time Derivative}`, `main.tex:1318-1339`):
  `thirdOrderCubic`, `thirdOrderThreshold`, `thirdOrderPoly`,
  `iteratedDeriv_three_tsallisDiffEntropy_eq`, `iteratedDeriv_three_tsallisDiffEntropy_nonneg`,
  and `iteratedDeriv_three_tsallisDiffEntropy_nonneg_of_mem_Ioc`.
* Shannon limit formulas `(a)` and `(b)` (`main.tex:1344-1387`):
  `iteratedDeriv_three_shannonDiffEntropy_eq_a`, `iteratedDeriv_three_shannonDiffEntropy_eq_b`,
  and `iteratedDeriv_three_shannonDiffEntropy_nonneg`.

## Formalization Notes

1. In Lemma 5.2 (`main.tex:1285-1288`), the published sufficiency conditions `(2a)` and `(2b)` omit
   positivity of `k_6` and the degenerate `k_6 = 0` branch; concrete counterexamples are proved in
   `sexticForm_published_2a_counterexample`, `sexticForm_published_2b_neg_counterexample`, and
   `sexticForm_published_2b_zero_k6_counterexample`, and the exact equivalence is established in
   `sexticForm_nonneg_iff` (see `README.md#formalization-notes`).
2. For `α ∈ (α_0, 1)` and `α = 1`, integrability of `u(t, ·)^α` and `u(t, ·) log u(t, ·)` requires
   `HasAlphaHeatDecay α g` (automatic for `α > 1`); see `TailIntegrability.lean` and
   `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2212_09269

open MeasureTheory MvPolynomial Real Set

noncomputable section

section ThirdOrderIBP

/-- First spatial integration-by-parts polynomial `(α - 1) X_1 X_5 + X_6` for the third-order
time-derivative reduction. -/
def ibpPoly3_1 (α : ℝ) : MvPolynomial ℕ ℝ := C (α - 1) * X 1 * X 5 + X 6
/-- Unfolding lemma for `ibpPoly3_1`. -/
theorem ibpPoly3_1_def (α : ℝ) : ibpPoly3_1 α = C (α - 1) * X 1 * X 5 + X 6 := by rfl

/-- Second spatial integration-by-parts polynomial `(α - 2) X_1 X_2 X_3 + X_3^2 + X_2 X_4` for the
third-order time-derivative reduction. -/
def ibpPoly3_2 (α : ℝ) : MvPolynomial ℕ ℝ := C (α - 2) * X 1 * X 2 * X 3 + X 3 ^ 2 + X 2 * X 4
/-- Unfolding lemma for `ibpPoly3_2`. -/
theorem ibpPoly3_2_def (α : ℝ) :
    ibpPoly3_2 α = C (α - 2) * X 1 * X 2 * X 3 + X 3 ^ 2 + X 2 * X 4 := by rfl

/-- Third spatial integration-by-parts polynomial `(α - 2) X_1^2 X_4 + X_1 X_5 + X_2 X_4` for the
third-order time-derivative reduction. -/
def ibpPoly3_3 (α : ℝ) : MvPolynomial ℕ ℝ := C (α - 2) * X 1 ^ 2 * X 4 + X 1 * X 5 + X 2 * X 4
/-- Unfolding lemma for `ibpPoly3_3`. -/
theorem ibpPoly3_3_def (α : ℝ) :
    ibpPoly3_3 α = C (α - 2) * X 1 ^ 2 * X 4 + X 1 * X 5 + X 2 * X 4 := by rfl

/-- Fourth spatial integration-by-parts polynomial `(α - 3) X_1^2 X_2^2 + X_2^3 + 2 X_1 X_2 X_3`
for the third-order time-derivative reduction. -/
def ibpPoly3_4 (α : ℝ) : MvPolynomial ℕ ℝ :=
  C (α - 3) * X 1 ^ 2 * X 2 ^ 2 + X 2 ^ 3 + 2 * X 1 * X 2 * X 3
/-- Unfolding lemma for `ibpPoly3_4`. -/
theorem ibpPoly3_4_def (α : ℝ) :
    ibpPoly3_4 α = C (α - 3) * X 1 ^ 2 * X 2 ^ 2 + X 2 ^ 3 + 2 * X 1 * X 2 * X 3 := by rfl

/-- Fifth spatial integration-by-parts polynomial `(α - 3) X_1^3 X_3 + X_1^2 X_4 + 2 X_1 X_2 X_3`
for the third-order time-derivative reduction. -/
def ibpPoly3_5 (α : ℝ) : MvPolynomial ℕ ℝ :=
  C (α - 3) * X 1 ^ 3 * X 3 + X 1 ^ 2 * X 4 + 2 * X 1 * X 2 * X 3
/-- Unfolding lemma for `ibpPoly3_5`. -/
theorem ibpPoly3_5_def (α : ℝ) :
    ibpPoly3_5 α = C (α - 3) * X 1 ^ 3 * X 3 + X 1 ^ 2 * X 4 + 2 * X 1 * X 2 * X 3 := by rfl

/-- Sixth spatial integration-by-parts polynomial `(α - 4) X_1^4 X_2 + X_1^3 X_3 + 3 X_1^2 X_2^2`
for the third-order time-derivative reduction. -/
def ibpPoly3_6 (α : ℝ) : MvPolynomial ℕ ℝ :=
  C (α - 4) * X 1 ^ 4 * X 2 + X 1 ^ 3 * X 3 + 3 * X 1 ^ 2 * X 2 ^ 2
/-- Unfolding lemma for `ibpPoly3_6`. -/
theorem ibpPoly3_6_def (α : ℝ) :
    ibpPoly3_6 α = C (α - 4) * X 1 ^ 4 * X 2 + X 1 ^ 3 * X 3 + 3 * X 1 ^ 2 * X 2 ^ 2 := by rfl

/-- Seventh spatial integration-by-parts polynomial `(α - 5) X_1^6 + 5 X_1^4 X_2` for the
third-order time-derivative reduction. -/
def ibpPoly3_7 (α : ℝ) : MvPolynomial ℕ ℝ := C (α - 5) * X 1 ^ 6 + 5 * X 1 ^ 4 * X 2
/-- Unfolding lemma for `ibpPoly3_7`. -/
theorem ibpPoly3_7_def (α : ℝ) :
    ibpPoly3_7 α = C (α - 5) * X 1 ^ 6 + 5 * X 1 ^ 4 * X 2 := by rfl

/-- Indexed family of the seven third-order spatial integration-by-parts polynomials. -/
def ibpPoly3 (α : ℝ) : Fin 7 → MvPolynomial ℕ ℝ :=
  ![ibpPoly3_1 α, ibpPoly3_2 α, ibpPoly3_3 α, ibpPoly3_4 α, ibpPoly3_5 α, ibpPoly3_6 α,
    ibpPoly3_7 α]
/-- Unfolding lemma for `ibpPoly3`. -/
theorem ibpPoly3_def (α : ℝ) :
    ibpPoly3 α = ![ibpPoly3_1 α, ibpPoly3_2 α, ibpPoly3_3 α, ibpPoly3_4 α, ibpPoly3_5 α,
      ibpPoly3_6 α, ibpPoly3_7 α] := by rfl

/-- Identification of `ibpPoly3_1 α` with `ibpOp α (X 5)`. -/
theorem ibpPoly3_1_eq_ibpOp (α : ℝ) : ibpPoly3_1 α = ibpOp α (X 5) := by
  rw [ibpPoly3_1_def, ibpOp_eq_add_stepDeriv, stepDeriv_X]; simp only [map_sub, map_one]; ring
/-- Identification of `ibpPoly3_2 α` with `ibpOp α (X 2 * X 3)`. -/
theorem ibpPoly3_2_eq_ibpOp (α : ℝ) : ibpPoly3_2 α = ibpOp α (X 2 * X 3) := by
  rw [ibpPoly3_2_def, ibpOp_eq_add_stepDeriv, stepDeriv_mul, stepDeriv_X, stepDeriv_X]
  simp only [map_sub, map_ofNat]; ring
/-- Identification of `ibpPoly3_3 α` with `ibpOp α (X 1 * X 4)`. -/
theorem ibpPoly3_3_eq_ibpOp (α : ℝ) : ibpPoly3_3 α = ibpOp α (X 1 * X 4) := by
  rw [ibpPoly3_3_def, ibpOp_eq_add_stepDeriv, stepDeriv_mul, stepDeriv_X, stepDeriv_X]
  simp only [map_sub, map_ofNat]; ring
/-- Identification of `ibpPoly3_4 α` with `ibpOp α (X 1 * X 2 ^ 2)`. -/
theorem ibpPoly3_4_eq_ibpOp (α : ℝ) : ibpPoly3_4 α = ibpOp α (X 1 * X 2 ^ 2) := by
  rw [ibpPoly3_4_def, ibpOp_eq_add_stepDeriv, stepDeriv_mul, stepDeriv_pow, stepDeriv_X,
    stepDeriv_X]; simp only [Nat.cast_ofNat, map_ofNat, map_sub]; ring
/-- Identification of `ibpPoly3_5 α` with `ibpOp α (X 1 ^ 2 * X 3)`. -/
theorem ibpPoly3_5_eq_ibpOp (α : ℝ) : ibpPoly3_5 α = ibpOp α (X 1 ^ 2 * X 3) := by
  rw [ibpPoly3_5_def, ibpOp_eq_add_stepDeriv, stepDeriv_mul, stepDeriv_pow, stepDeriv_X,
    stepDeriv_X]; simp only [Nat.cast_ofNat, map_ofNat, map_sub]; ring
/-- Identification of `ibpPoly3_6 α` with `ibpOp α (X 1 ^ 3 * X 2)`. -/
theorem ibpPoly3_6_eq_ibpOp (α : ℝ) : ibpPoly3_6 α = ibpOp α (X 1 ^ 3 * X 2) := by
  rw [ibpPoly3_6_def, ibpOp_eq_add_stepDeriv, stepDeriv_mul, stepDeriv_pow, stepDeriv_X,
    stepDeriv_X]; simp only [Nat.cast_ofNat, map_ofNat, map_sub]; ring
/-- Identification of `ibpPoly3_7 α` with `ibpOp α (X 1 ^ 5)`. -/
theorem ibpPoly3_7_eq_ibpOp (α : ℝ) : ibpPoly3_7 α = ibpOp α (X 1 ^ 5) := by
  rw [ibpPoly3_7_def, ibpOp_eq_add_stepDeriv, stepDeriv_pow, stepDeriv_X]
  simp only [Nat.cast_ofNat, map_ofNat, map_sub]; ring

/-- Vanishing spatial integral `∫ u(t, x)^α * (ibpPoly3 α j)(ξ(t, x)) dx = 0` for all `j : Fin 7`.
-/
theorem integral_rpow_mul_ibpPoly3_eq_zero {g : ℝ → ℝ} {M α : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (hg : InformationTheory.IsProbabilityDensity g)
    (hα : 0 < α) (hdec : HasAlphaHeatDecay α g) {t : ℝ} (ht : 0 < t) (j : Fin 7) :
    ∫ x : ℝ, (heatSolution g t x) ^ α *
      MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g t) i x) (ibpPoly3 α j) = 0 := by
  rw [ibpPoly3_def]
  fin_cases j
  · rw [ibpPoly3_1_eq_ibpOp]; exact integral_rpow_mul_ibpOp_eq_zero hgc hM hg hα hdec ht _
  · rw [ibpPoly3_2_eq_ibpOp]; exact integral_rpow_mul_ibpOp_eq_zero hgc hM hg hα hdec ht _
  · rw [ibpPoly3_3_eq_ibpOp]; exact integral_rpow_mul_ibpOp_eq_zero hgc hM hg hα hdec ht _
  · rw [ibpPoly3_4_eq_ibpOp]; exact integral_rpow_mul_ibpOp_eq_zero hgc hM hg hα hdec ht _
  · rw [ibpPoly3_5_eq_ibpOp]; exact integral_rpow_mul_ibpOp_eq_zero hgc hM hg hα hdec ht _
  · rw [ibpPoly3_6_eq_ibpOp]; exact integral_rpow_mul_ibpOp_eq_zero hgc hM hg hα hdec ht _
  · rw [ibpPoly3_7_eq_ibpOp]; exact integral_rpow_mul_ibpOp_eq_zero hgc hM hg hα hdec ht _

end ThirdOrderIBP

section SexticDiscriminant

/-- Eleven-parameter polynomial form on `ℝ^6` arising in the third-order integration-by-parts
ansatz. -/
def sexticForm (k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ k₁₀ k₁₁ ξ₁ ξ₂ ξ₃ ξ₄ ξ₅ ξ₆ : ℝ) : ℝ :=
  k₁ * ξ₁ ^ 6 + k₂ * ξ₁ ^ 4 * ξ₂ + k₃ * ξ₁ ^ 3 * ξ₃ + k₄ * ξ₁ ^ 2 * ξ₂ ^ 2 +
    k₅ * ξ₁ * ξ₂ * ξ₃ + k₆ * ξ₃ ^ 2 + k₇ * ξ₂ ^ 3 + k₈ * ξ₁ ^ 2 * ξ₄ +
    k₉ * ξ₂ * ξ₄ + k₁₀ * ξ₁ * ξ₅ + k₁₁ * ξ₆

/-- Unfolding lemma for `sexticForm`. -/
theorem sexticForm_def (k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ k₁₀ k₁₁ ξ₁ ξ₂ ξ₃ ξ₄ ξ₅ ξ₆ : ℝ) :
    sexticForm k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ k₁₀ k₁₁ ξ₁ ξ₂ ξ₃ ξ₄ ξ₅ ξ₆ =
      k₁ * ξ₁ ^ 6 + k₂ * ξ₁ ^ 4 * ξ₂ + k₃ * ξ₁ ^ 3 * ξ₃ + k₄ * ξ₁ ^ 2 * ξ₂ ^ 2 +
        k₅ * ξ₁ * ξ₂ * ξ₃ + k₆ * ξ₃ ^ 2 + k₇ * ξ₂ ^ 3 + k₈ * ξ₁ ^ 2 * ξ₄ +
        k₉ * ξ₂ * ξ₄ + k₁₀ * ξ₁ * ξ₅ + k₁₁ * ξ₆ := by rfl

/-- Counterexample to the unguarded `(2a)` sufficiency condition when `k_6 < 0`:
`(k_1, k_2, k_3, k_4, k_5, k_6) = (0, 0, 0, -1, 0, -1)` with `k_7 = ... = k_11 = 0` satisfies
`4 k_4 k_6 - k_5^2 > 0` and `4 k_1 k_4 k_6 - k_1 k_5^2 - k_2^2 k_6 - k_3^2 k_4 + k_2 k_3 k_5 ≥ 0`,
yet evaluates to `-1 < 0` at `(0, 0, 1, 0, 0, 0)`. -/
theorem sexticForm_published_2a_counterexample :
    0 < 4 * (-1 : ℝ) * (-1) - 0 ^ 2 ∧
      0 ≤ 4 * (0 : ℝ) * (-1) * (-1) - 0 * 0 ^ 2 - 0 ^ 2 * (-1) - 0 ^ 2 * (-1) + 0 * 0 * 0 ∧
      sexticForm 0 0 0 (-1) 0 (-1) 0 0 0 0 0 0 0 1 0 0 0 < 0 := by
  simp only [sexticForm_def]; norm_num

/-- Counterexample to the unguarded `(2b)` sufficiency condition when `k_6 < 0`:
`(k_1, k_2, k_3, k_4, k_5, k_6) = (-1, 0, 0, 0, 0, -1)` with `k_7 = ... = k_11 = 0` satisfies
`4 k_4 k_6 - k_5^2 = 0`, `2 k_2 k_6 - k_3 k_5 = 0`, and `4 k_1 k_6 - k_3^2 ≥ 0`, yet evaluates to
`-1 < 0` at `(0, 0, 1, 0, 0, 0)`. -/
theorem sexticForm_published_2b_neg_counterexample :
    4 * (0 : ℝ) * (-1) - 0 ^ 2 = 0 ∧ 2 * (0 : ℝ) * (-1) - 0 * 0 = 0 ∧
      0 ≤ 4 * (-1 : ℝ) * (-1) - 0 ^ 2 ∧
      sexticForm (-1) 0 0 0 0 (-1) 0 0 0 0 0 0 0 1 0 0 0 < 0 := by
  simp only [sexticForm_def]; norm_num

/-- Counterexample to the unguarded `(2b)` sufficiency condition when `k_6 = 0` even with
nonnegative diagonal coefficients `k_1, k_4, k_6 ≥ 0`:
`(k_1, k_2, k_3, k_4, k_5, k_6) = (1, 3, 0, 1, 0, 0)` with `k_7 = ... = k_11 = 0` satisfies
`4 k_4 k_6 - k_5^2 = 0`, `2 k_2 k_6 - k_3 k_5 = 0`, and `4 k_1 k_6 - k_3^2 ≥ 0`, yet evaluates to
`-1 < 0` at `(1, -1, 0, 0, 0, 0)`. -/
theorem sexticForm_published_2b_zero_k6_counterexample :
    0 ≤ (1 : ℝ) ∧ 0 ≤ (1 : ℝ) ∧ 0 ≤ (0 : ℝ) ∧
      4 * (1 : ℝ) * 0 - 0 ^ 2 = 0 ∧ 2 * (3 : ℝ) * 0 - 0 * 0 = 0 ∧
      0 ≤ 4 * (1 : ℝ) * 0 - 0 ^ 2 ∧
      sexticForm 1 3 0 1 0 0 0 0 0 0 0 1 (-1) 0 0 0 0 < 0 := by
  simp only [sexticForm_def]; norm_num

private lemma quad1d_nonneg_iff {A B C : ℝ} :
    (∀ v : ℝ, 0 ≤ A * v ^ 2 + B * v + C) ↔
      (0 < A ∧ 0 ≤ 4 * A * C - B ^ 2) ∨ (A = 0 ∧ B = 0 ∧ 0 ≤ C) := by
  constructor
  · intro h
    have hA_nn : 0 ≤ A := by
      by_contra hA_lt
      have hA_neg : A < 0 := not_le.mp hA_lt
      have h2A : 2 * A ≠ 0 := by linarith
      let X : ℝ := B ^ 2 - 4 * A * C
      let v : ℝ := (X + 1 - B) / (2 * A)
      have hv : 2 * A * v + B = X + 1 := by dsimp only [v]; rw [mul_div_cancel₀ _ h2A]; ring
      have hid : 4 * A * (A * v ^ 2 + B * v + C) = (2 * A * v + B) ^ 2 - X := by ring
      rw [hv] at hid
      nlinarith [h v, sq_nonneg (X + 1 / 2)]
    rcases eq_or_lt_of_le hA_nn with hA_zero | hA_pos
    · have hA : A = 0 := hA_zero.symm
      have hC : 0 ≤ C := by linarith [h 0]
      have hB : B = 0 := by
        by_contra hB_ne
        have h0 := h (-(C + 1) / B)
        rw [hA] at h0
        linarith [mul_div_cancel₀ (-(C + 1)) hB_ne]
      exact Or.inr ⟨hA, hB, hC⟩
    · refine Or.inl ⟨hA_pos, ?_⟩
      have h0 := h (-B / (2 * A))
      have hid : 4 * A * (A * (-B / (2 * A)) ^ 2 + B * (-B / (2 * A)) + C) =
          4 * A * C - B ^ 2 := by field_simp [hA_pos.ne']; ring
      nlinarith
  · rintro (⟨hA_pos, hdisc⟩ | ⟨rfl, rfl, hC⟩) v
    · have hid : 4 * A * (A * v ^ 2 + B * v + C) =
          (2 * A * v + B) ^ 2 + (4 * A * C - B ^ 2) := by ring
      nlinarith [add_nonneg (sq_nonneg (2 * A * v + B)) hdisc]
    · simpa using hC

/-- Sharp necessary and sufficient condition for global nonnegativity of `sexticForm` on `ℝ^6`,
including `k_6 > 0` in the nondegenerate and rank-one Schur branches together with the degenerate
`k_6 = 0` branch. -/
theorem sexticForm_nonneg_iff {k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ k₁₀ k₁₁ : ℝ} :
    (∀ ξ₁ ξ₂ ξ₃ ξ₄ ξ₅ ξ₆ : ℝ,
      0 ≤ sexticForm k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ k₁₀ k₁₁ ξ₁ ξ₂ ξ₃ ξ₄ ξ₅ ξ₆) ↔
    (k₇ = 0 ∧ k₈ = 0 ∧ k₉ = 0 ∧ k₁₀ = 0 ∧ k₁₁ = 0) ∧
      ((0 < k₆ ∧ 0 < 4 * k₄ * k₆ - k₅ ^ 2 ∧
          0 ≤ 4 * k₁ * k₄ * k₆ - k₁ * k₅ ^ 2 - k₂ ^ 2 * k₆ - k₃ ^ 2 * k₄ + k₂ * k₃ * k₅) ∨
       (0 < k₆ ∧ 4 * k₄ * k₆ - k₅ ^ 2 = 0 ∧ 2 * k₂ * k₆ - k₃ * k₅ = 0 ∧
          0 ≤ 4 * k₁ * k₆ - k₃ ^ 2) ∨
       (k₆ = 0 ∧ k₃ = 0 ∧ k₅ = 0 ∧
          ((0 < k₄ ∧ 0 ≤ 4 * k₁ * k₄ - k₂ ^ 2) ∨ (k₂ = 0 ∧ k₄ = 0 ∧ 0 ≤ k₁)))) := by
  constructor
  · intro h
    have hk₁₁ : k₁₁ = 0 := by
      have h0 := h 0 0 0 0 0 (-k₁₁); simp only [sexticForm_def] at h0; nlinarith
    have hk₇ : k₇ = 0 := by
      have h0 := h 0 (-k₇) 0 0 0 0; simp only [sexticForm_def, hk₁₁] at h0
      have hsq : k₇ ^ 2 = 0 := by nlinarith [sq_nonneg (k₇ ^ 2)]
      nlinarith
    have hk₁₀ : k₁₀ = 0 := by
      by_contra hk₁₀_ne
      have h0 := h 1 0 0 0 (-(k₁ + 1) / k₁₀) 0; simp only [sexticForm_def, hk₇, hk₁₁] at h0
      linarith [mul_div_cancel₀ (-(k₁ + 1)) hk₁₀_ne]
    have hk₈ : k₈ = 0 := by
      by_contra hk₈_ne
      have h0 := h 1 0 0 (-(k₁ + 1) / k₈) 0 0; simp only [sexticForm_def, hk₇, hk₁₀, hk₁₁] at h0
      linarith [mul_div_cancel₀ (-(k₁ + 1)) hk₈_ne]
    have hk₉ : k₉ = 0 := by
      have h0 := h 0 1 0 (-k₉) 0 0; simp only [sexticForm_def, hk₇, hk₈, hk₁₀, hk₁₁] at h0
      nlinarith
    refine ⟨⟨hk₇, hk₈, hk₉, hk₁₀, hk₁₁⟩, ?_⟩
    have hQ : ∀ ξ₁ ξ₂ ξ₃ : ℝ,
        0 ≤ k₁ * ξ₁ ^ 6 + k₂ * ξ₁ ^ 4 * ξ₂ + k₃ * ξ₁ ^ 3 * ξ₃ +
          k₄ * ξ₁ ^ 2 * ξ₂ ^ 2 + k₅ * ξ₁ * ξ₂ * ξ₃ + k₆ * ξ₃ ^ 2 := fun ξ₁ ξ₂ ξ₃ ↦ by
      simpa [sexticForm_def, hk₇, hk₈, hk₉, hk₁₀, hk₁₁] using h ξ₁ ξ₂ ξ₃ 0 0 0
    rcases eq_or_lt_of_le (by linarith [hQ 0 0 1] : 0 ≤ k₆) with hk₆_zero | hk₆_pos
    · have hk₆ : k₆ = 0 := hk₆_zero.symm
      have hk₃ : k₃ = 0 := by
        by_contra hk₃_ne
        have h0 := hQ 1 0 (-(k₁ + 1) / k₃); rw [hk₆] at h0
        linarith [mul_div_cancel₀ (-(k₁ + 1)) hk₃_ne]
      have hk₅ : k₅ = 0 := by
        by_contra hk₅_ne
        have h0 := hQ 1 1 (-(k₁ + k₂ + k₄ + 1) / k₅); rw [hk₆, hk₃] at h0
        linarith [mul_div_cancel₀ (-(k₁ + k₂ + k₄ + 1)) hk₅_ne]
      have h1d : ∀ v : ℝ, 0 ≤ k₄ * v ^ 2 + k₂ * v + k₁ := fun v ↦ by
        have h0 := hQ 1 v 0; rw [hk₆, hk₃, hk₅] at h0; linarith
      rcases quad1d_nonneg_iff.mp h1d with ⟨hk₄_pos, hdisc⟩ | ⟨hk₄_z, hk₂_z, hk₁_nn⟩
      · exact Or.inr (Or.inr ⟨hk₆, hk₃, hk₅, Or.inl ⟨hk₄_pos, by linarith⟩⟩)
      · exact Or.inr (Or.inr ⟨hk₆, hk₃, hk₅, Or.inr ⟨hk₂_z, hk₄_z, hk₁_nn⟩⟩)
    · have h1d : ∀ v : ℝ,
          0 ≤ (4 * k₄ * k₆ - k₅ ^ 2) * v ^ 2 + (2 * (2 * k₂ * k₆ - k₃ * k₅)) * v +
            (4 * k₁ * k₆ - k₃ ^ 2) := fun v ↦ by
        let w : ℝ := -(k₅ * v + k₃) / (2 * k₆)
        have hid : 4 * k₆ * (k₁ * 1 ^ 6 + k₂ * 1 ^ 4 * v + k₃ * 1 ^ 3 * w +
              k₄ * 1 ^ 2 * v ^ 2 + k₅ * 1 * v * w + k₆ * w ^ 2) =
            (4 * k₄ * k₆ - k₅ ^ 2) * v ^ 2 + (2 * (2 * k₂ * k₆ - k₃ * k₅)) * v +
              (4 * k₁ * k₆ - k₃ ^ 2) := by dsimp only [w]; field_simp [hk₆_pos.ne']; ring
        nlinarith [hQ 1 v w]
      rcases quad1d_nonneg_iff.mp h1d with ⟨hA_pos, hdisc⟩ | ⟨hA_z, hB_z, hC_nn⟩
      · have hid : 4 * (4 * k₄ * k₆ - k₅ ^ 2) * (4 * k₁ * k₆ - k₃ ^ 2) -
            (2 * (2 * k₂ * k₆ - k₃ * k₅)) ^ 2 =
            16 * k₆ * (4 * k₁ * k₄ * k₆ - k₁ * k₅ ^ 2 - k₂ ^ 2 * k₆ -
              k₃ ^ 2 * k₄ + k₂ * k₃ * k₅) := by ring
        exact Or.inl ⟨hk₆_pos, hA_pos, by nlinarith⟩
      · exact Or.inr (Or.inl ⟨hk₆_pos, hA_z, by linarith, hC_nn⟩)
  · rintro ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, hcases⟩ ξ₁ ξ₂ ξ₃ ξ₄ ξ₅ ξ₆
    simp only [sexticForm_def]
    let u : ℝ := ξ₁ ^ 3; let v : ℝ := ξ₁ * ξ₂; let w : ℝ := ξ₃
    have hform : k₁ * ξ₁ ^ 6 + k₂ * ξ₁ ^ 4 * ξ₂ + k₃ * ξ₁ ^ 3 * ξ₃ +
          k₄ * ξ₁ ^ 2 * ξ₂ ^ 2 + k₅ * ξ₁ * ξ₂ * ξ₃ + k₆ * ξ₃ ^ 2 +
          0 * ξ₂ ^ 3 + 0 * ξ₁ ^ 2 * ξ₄ + 0 * ξ₂ * ξ₄ + 0 * ξ₁ * ξ₅ + 0 * ξ₆ =
        k₁ * u ^ 2 + k₂ * u * v + k₃ * u * w + k₄ * v ^ 2 + k₅ * v * w + k₆ * w ^ 2 := by
      dsimp only [u, v, w]; ring
    rw [hform]
    rcases hcases with ⟨hk₆, hA, hdet⟩ | ⟨hk₆, hA, hB, hC⟩ | ⟨rfl, rfl, rfl, hdeg⟩
    · have hid : 4 * k₆ * (4 * k₄ * k₆ - k₅ ^ 2) *
            (k₁ * u ^ 2 + k₂ * u * v + k₃ * u * w + k₄ * v ^ 2 + k₅ * v * w + k₆ * w ^ 2) =
          (4 * k₄ * k₆ - k₅ ^ 2) * (2 * k₆ * w + k₅ * v + k₃ * u) ^ 2 +
            ((4 * k₄ * k₆ - k₅ ^ 2) * v + (2 * k₂ * k₆ - k₃ * k₅) * u) ^ 2 +
            4 * k₆ * (4 * k₁ * k₄ * k₆ - k₁ * k₅ ^ 2 - k₂ ^ 2 * k₆ -
              k₃ ^ 2 * k₄ + k₂ * k₃ * k₅) * u ^ 2 := by ring
      have hnn : 0 ≤ (4 * k₄ * k₆ - k₅ ^ 2) * (2 * k₆ * w + k₅ * v + k₃ * u) ^ 2 +
          ((4 * k₄ * k₆ - k₅ ^ 2) * v + (2 * k₂ * k₆ - k₃ * k₅) * u) ^ 2 +
          4 * k₆ * (4 * k₁ * k₄ * k₆ - k₁ * k₅ ^ 2 - k₂ ^ 2 * k₆ -
            k₃ ^ 2 * k₄ + k₂ * k₃ * k₅) * u ^ 2 := by positivity
      have hpos : 0 < 4 * k₆ * (4 * k₄ * k₆ - k₅ ^ 2) := by positivity
      nlinarith
    · have hid : 4 * k₆ *
            (k₁ * u ^ 2 + k₂ * u * v + k₃ * u * w + k₄ * v ^ 2 + k₅ * v * w + k₆ * w ^ 2) =
          (2 * k₆ * w + k₅ * v + k₃ * u) ^ 2 + (4 * k₄ * k₆ - k₅ ^ 2) * v ^ 2 +
            2 * (2 * k₂ * k₆ - k₃ * k₅) * u * v + (4 * k₁ * k₆ - k₃ ^ 2) * u ^ 2 := by ring
      rw [hA, hB] at hid
      nlinarith [add_nonneg (sq_nonneg (2 * k₆ * w + k₅ * v + k₃ * u))
        (mul_nonneg hC (sq_nonneg u))]
    · rcases hdeg with ⟨hk₄, hdisc⟩ | ⟨rfl, rfl, hk₁⟩
      · have hid : 4 * k₄ *
              (k₁ * u ^ 2 + k₂ * u * v + 0 * u * w + k₄ * v ^ 2 + 0 * v * w + 0 * w ^ 2) =
            (2 * k₄ * v + k₂ * u) ^ 2 + (4 * k₁ * k₄ - k₂ ^ 2) * u ^ 2 := by ring
        nlinarith [add_nonneg (sq_nonneg (2 * k₄ * v + k₂ * u))
          (mul_nonneg hdisc (sq_nonneg u))]
      · have hid : k₁ * u ^ 2 + 0 * u * v + 0 * u * w + 0 * v ^ 2 + 0 * v * w + 0 * w ^ 2 =
            k₁ * u ^ 2 := by ring
        rw [hid]; exact mul_nonneg hk₁ (sq_nonneg _)

end SexticDiscriminant

section ThirdOrderThreshold

/-- Cubic polynomial `9 α^3 - 12 α^2 + 29 α - 10` governing the lower exponent threshold for the
third-order time derivative of Tsallis entropy. -/
def thirdOrderCubic (α : ℝ) : ℝ := 9 * α ^ 3 - 12 * α ^ 2 + 29 * α - 10

/-- Unfolding lemma for `thirdOrderCubic`. -/
theorem thirdOrderCubic_def (α : ℝ) :
    thirdOrderCubic α = 9 * α ^ 3 - 12 * α ^ 2 + 29 * α - 10 := by rfl
/-- Strict monotonicity of `thirdOrderCubic` on `ℝ`. -/
theorem strictMono_thirdOrderCubic : StrictMono thirdOrderCubic := fun a b hab ↦ by
  rw [thirdOrderCubic_def, thirdOrderCubic_def]
  have hid : (9 * b ^ 3 - 12 * b ^ 2 + 29 * b - 10) - (9 * a ^ 3 - 12 * a ^ 2 + 29 * a - 10) =
      (b - a) * (9 * (a + b / 2 - 2 / 3) ^ 2 + (27 / 4) * (b - 4 / 9) ^ 2 + 71 / 3) := by ring
  have hfac : 0 < 9 * (a + b / 2 - 2 / 3) ^ 2 + (27 / 4) * (b - 4 / 9) ^ 2 + 71 / 3 := by
    positivity
  nlinarith
private lemma thirdOrderCubic_lo_lt_zero : thirdOrderCubic (38921 / 100000 : ℝ) < 0 := by
  rw [thirdOrderCubic_def]; norm_num
private lemma thirdOrderCubic_hi_gt_zero : 0 < thirdOrderCubic (38922 / 100000 : ℝ) := by
  rw [thirdOrderCubic_def]; norm_num
/-- Existence and uniqueness of the real root of `thirdOrderCubic α = 0`. -/
theorem existsUnique_thirdOrderCubic_eq_zero : ∃! α₀ : ℝ, thirdOrderCubic α₀ = 0 := by
  have hcont : Continuous thirdOrderCubic := by unfold thirdOrderCubic; fun_prop
  obtain ⟨α₀, _, hα₀⟩ := intermediate_value_Icc
    (by norm_num : (38921 / 100000 : ℝ) ≤ 38922 / 100000) hcont.continuousOn
    ⟨thirdOrderCubic_lo_lt_zero.le, thirdOrderCubic_hi_gt_zero.le⟩
  exact ⟨α₀, hα₀, fun y hy ↦ strictMono_thirdOrderCubic.injective (hy.trans hα₀.symm)⟩
/-- Unique real root `α_0 ≈ 0.389214` of `9 α^3 - 12 α^2 + 29 α - 10 = 0`. -/
def thirdOrderThreshold : ℝ := Classical.choose existsUnique_thirdOrderCubic_eq_zero
/-- `thirdOrderThreshold` is a root of `thirdOrderCubic`. -/
@[simp] theorem thirdOrderCubic_thirdOrderThreshold :
    thirdOrderCubic thirdOrderThreshold = 0 :=
  (Classical.choose_spec existsUnique_thirdOrderCubic_eq_zero).1
/-- Uniqueness characterization of `thirdOrderThreshold` as the sole real root of
`thirdOrderCubic`. -/
theorem thirdOrderThreshold_unique {α : ℝ} :
    thirdOrderCubic α = 0 ↔ α = thirdOrderThreshold :=
  ⟨fun h ↦ (Classical.choose_spec existsUnique_thirdOrderCubic_eq_zero).2 α h,
    fun h ↦ h ▸ thirdOrderCubic_thirdOrderThreshold⟩
/-- Five-decimal enclosure `0.38921 < thirdOrderThreshold < 0.38922`. -/
theorem thirdOrderThreshold_mem_Ioo :
    thirdOrderThreshold ∈ Ioo (38921 / 100000 : ℝ) (38922 / 100000 : ℝ) :=
  ⟨by rw [← strictMono_thirdOrderCubic.lt_iff_lt, thirdOrderCubic_thirdOrderThreshold]
      exact thirdOrderCubic_lo_lt_zero,
   by rw [← strictMono_thirdOrderCubic.lt_iff_lt, thirdOrderCubic_thirdOrderThreshold]
      exact thirdOrderCubic_hi_gt_zero⟩
/-- Positivity `0 < thirdOrderThreshold`. -/
theorem thirdOrderThreshold_pos : 0 < thirdOrderThreshold := by
  linarith [thirdOrderThreshold_mem_Ioo.1]
/-- Upper bound `thirdOrderThreshold < 1`. -/
theorem thirdOrderThreshold_lt_one : thirdOrderThreshold < 1 := by
  linarith [thirdOrderThreshold_mem_Ioo.2]
/-- `thirdOrderCubic α ≥ 0` if and only if `thirdOrderThreshold ≤ α`. -/
theorem thirdOrderCubic_nonneg_iff {α : ℝ} :
    0 ≤ thirdOrderCubic α ↔ thirdOrderThreshold ≤ α := by
  rw [← thirdOrderCubic_thirdOrderThreshold, strictMono_thirdOrderCubic.le_iff_le]
/-- `thirdOrderCubic α > 0` if and only if `thirdOrderThreshold < α`. -/
theorem thirdOrderCubic_pos_iff {α : ℝ} :
    0 < thirdOrderCubic α ↔ thirdOrderThreshold < α := by
  rw [← thirdOrderCubic_thirdOrderThreshold, strictMono_thirdOrderCubic.lt_iff_lt]

end ThirdOrderThreshold

section ThirdOrderTsallis

/-- Two-parameter sextic polynomial in log-derivative coordinates obtained after eliminating
`X_2^3, X_1^2 X_4, X_2 X_4, X_1 X_5, X_6` via
`(c_1, c_2, c_3, c_4, c_5) = (0, 4, -1, α - 2, α - 2)`. -/
def thirdOrderPoly (α c₆ c₇ : ℝ) : MvPolynomial ℕ ℝ :=
  C ((α - 5) * c₇) * X 1 ^ 6 + C ((α - 4) * c₆ + 5 * c₇) * X 1 ^ 4 * X 2 +
    C ((α - 2) * (α - 3) + c₆) * X 1 ^ 3 * X 3 +
    C ((α - 2) * (α - 3) + 3 * c₆) * X 1 ^ 2 * X 2 ^ 2 +
    C (8 * (α - 2)) * X 1 * X 2 * X 3 + 4 * X 3 ^ 2

/-- Unfolding lemma for `thirdOrderPoly`. -/
theorem thirdOrderPoly_def (α c₆ c₇ : ℝ) :
    thirdOrderPoly α c₆ c₇ =
      C ((α - 5) * c₇) * X 1 ^ 6 + C ((α - 4) * c₆ + 5 * c₇) * X 1 ^ 4 * X 2 +
        C ((α - 2) * (α - 3) + c₆) * X 1 ^ 3 * X 3 +
        C ((α - 2) * (α - 3) + 3 * c₆) * X 1 ^ 2 * X 2 ^ 2 +
        C (8 * (α - 2)) * X 1 * X 2 * X 3 + 4 * X 3 ^ 2 := by rfl

/-- Exact algebraic decomposition of `(dtHatOp α)^[3] 1` into `-α (α - 1) * thirdOrderPoly α c₆ c₇`
plus an `ibpOp α`-exact divergence polynomial for all `c₆, c₇ ∈ ℝ`. -/
theorem thirdOrderPoly_ibp_identity (α c₆ c₇ : ℝ) :
    C ((-1 : ℝ) ^ 3 * α * (α - 1)) * thirdOrderPoly α c₆ c₇ +
      ibpOp α (C α * X 5 + C (4 * α * (α - 1)) * (X 2 * X 3) -
        C (α * (α - 1)) * (X 1 * X 4) +
        C (α * (α - 1) * (α - 2)) * (X 1 * X 2 ^ 2 + X 1 ^ 2 * X 3) +
        C (α * (α - 1) * c₆) * (X 1 ^ 3 * X 2) +
        C (α * (α - 1) * c₇) * X 1 ^ 5) =
      (dtHatOp α)^[3] 1 := by
  rw [dtHatOp_iter_three_one, thirdOrderPoly_def, ibpOp_eq_add_stepDeriv]
  simp only [stepDeriv_add, stepDeriv_sub, stepDeriv_mul, stepDeriv_pow, stepDeriv_C,
    stepDeriv_ofNat, stepDeriv_one, stepDeriv_X, Nat.cast_ofNat, map_ofNat, map_add, map_sub,
    map_mul, map_pow, map_neg, map_one]
  ring

/-- Third-order time derivative of Tsallis differential entropy along the Cauchy heat flow
expressed in terms of `thirdOrderPoly α c₆ c₇` for arbitrary `c₆, c₇ ∈ ℝ`. -/
theorem iteratedDeriv_three_tsallisDiffEntropy_eq {g : ℝ → ℝ} {M α : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (hg : InformationTheory.IsProbabilityDensity g)
    (hα₀ : 0 < α) (hα₁ : α ≠ 1) (hdec : HasAlphaHeatDecay α g)
    {t : ℝ} (ht : 0 < t) (c₆ c₇ : ℝ) :
    iteratedDeriv 3 (fun s : ℝ ↦ tsallisDiffEntropy α (heatSolution g s)) t =
      (α / 8) * ∫ x : ℝ, (heatSolution g t x) ^ α *
        MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g t) i x)
          (thirdOrderPoly α c₆ c₇) := by
  rw [iteratedDeriv_tsallisDiffEntropy_eq_of_eq_ibp hgc hM hg hα₀ hα₁ hdec (by norm_num : 1 ≤ 3)
    ht (thirdOrderPoly_ibp_identity α c₆ c₇)]
  ring

/-- Explicit sum-of-squares decomposition of `16 * thirdOrderPoly α c₆ c₇` at
`c₆ = (α - 2) (3 α - 5) / 3` and `c₇ = (α - 2) (3 α^2 - 9 α + 8) / 15`. -/
theorem eval_thirdOrderPoly_optimal (α : ℝ) (ξ : ℕ → ℝ) :
    16 * MvPolynomial.eval ξ (thirdOrderPoly α ((α - 2) * (3 * α - 5) / 3)
        ((α - 2) * (3 * α ^ 2 - 9 * α + 8) / 15)) =
      (8 * ξ 3 + 8 * (α - 2) * ξ 1 * ξ 2 + (α - 2) * (6 * α - 14) / 3 * (ξ 1) ^ 3) ^ 2 +
        (4 / 45) * (2 - α) * thirdOrderCubic α * (ξ 1) ^ 6 := by
  simp only [thirdOrderPoly_def, thirdOrderCubic_def, map_add, map_mul, map_pow, map_ofNat,
    eval_C, eval_X]
  ring

/-- Pointwise nonnegativity of `thirdOrderPoly` at the optimal parameters for all
`α ∈ [thirdOrderThreshold, 2]`. -/
theorem eval_thirdOrderPoly_optimal_nonneg {α : ℝ}
    (hα : α ∈ Icc thirdOrderThreshold 2) (ξ : ℕ → ℝ) :
    0 ≤ MvPolynomial.eval ξ (thirdOrderPoly α ((α - 2) * (3 * α - 5) / 3)
      ((α - 2) * (3 * α ^ 2 - 9 * α + 8) / 15)) := by
  have hcub : 0 ≤ thirdOrderCubic α := thirdOrderCubic_nonneg_iff.mpr hα.1
  have h2α : 0 ≤ 2 - α := sub_nonneg.mpr hα.2
  have hnn : 0 ≤ (8 * ξ 3 + 8 * (α - 2) * ξ 1 * ξ 2 +
        (α - 2) * (6 * α - 14) / 3 * (ξ 1) ^ 3) ^ 2 +
      (4 / 45) * (2 - α) * thirdOrderCubic α * (ξ 1) ^ 6 := by positivity
  linarith [eval_thirdOrderPoly_optimal α ξ]

/-- Sharp parameter characterization via `sexticForm_nonneg_iff`: real parameters `(c₆, c₇)` make
`thirdOrderPoly α c₆ c₇` globally nonnegative if and only if `α ∈ [thirdOrderThreshold, 2]`. -/
theorem exists_c6_c7_thirdOrderPoly_nonneg_iff {α : ℝ} :
    (∃ c₆ c₇ : ℝ, ∀ ξ : ℕ → ℝ, 0 ≤ MvPolynomial.eval ξ (thirdOrderPoly α c₆ c₇)) ↔
      α ∈ Icc thirdOrderThreshold 2 := by
  constructor
  · rintro ⟨c₆, c₇, hc⟩
    have hs : ∀ ξ₁ ξ₂ ξ₃ ξ₄ ξ₅ ξ₆ : ℝ,
        0 ≤ sexticForm ((α - 5) * c₇) ((α - 4) * c₆ + 5 * c₇)
          ((α - 2) * (α - 3) + c₆) ((α - 2) * (α - 3) + 3 * c₆)
          (8 * (α - 2)) 4 0 0 0 0 0 ξ₁ ξ₂ ξ₃ ξ₄ ξ₅ ξ₆ := fun ξ₁ ξ₂ ξ₃ _ _ _ ↦ by
      let ξ : ℕ → ℝ := fun i ↦
        if i = 1 then ξ₁ else if i = 2 then ξ₂ else if i = 3 then ξ₃ else 0
      simpa [thirdOrderPoly_def, sexticForm_def, ξ] using hc ξ
    have hprod_nn : 0 ≤ (2 - α) * thirdOrderCubic α := by
      rcases (sexticForm_nonneg_iff.mp hs).2 with ⟨_, hA, hdet⟩ | ⟨_, hA, hB, hC⟩ | ⟨hk6, _⟩
      · let u : ℝ := c₆ - (α - 2) * (3 * α - 5) / 3
        let w : ℝ := c₇ - (α - 2) * (3 * α ^ 2 - 9 * α + 8) / 15 - (2 / 5) * u
        have hu_pos : 0 < u := by
          have : 4 * ((α - 2) * (α - 3) + 3 * c₆) * 4 - (8 * (α - 2)) ^ 2 = 48 * u := by
            dsimp only [u]; ring
          linarith
        have hdet_id : 16 * (4 * ((α - 5) * c₇) * ((α - 2) * (α - 3) + 3 * c₆) * 4 -
              ((α - 5) * c₇) * (8 * (α - 2)) ^ 2 - ((α - 4) * c₆ + 5 * c₇) ^ 2 * 4 -
              ((α - 2) * (α - 3) + c₆) ^ 2 * ((α - 2) * (α - 3) + 3 * c₆) +
              ((α - 4) * c₆ + 5 * c₇) * ((α - 2) * (α - 3) + c₆) * (8 * (α - 2))) =
            (64 / 15) * u * (2 - α) * thirdOrderCubic α -
              (40 * w - (48 / 5) * (α - 5) * u) ^ 2 -
              (64 / 25) * (39 * (α - 85 / 78) ^ 2 + 575 / 156) * u ^ 2 - 48 * u ^ 3 := by
          dsimp only [u, w]; rw [thirdOrderCubic_def]; ring
        have hsq1 : 0 ≤ (40 * w - (48 / 5) * (α - 5) * u) ^ 2 := sq_nonneg _
        have hsq2 : 0 ≤ (64 / 25) * (39 * (α - 85 / 78) ^ 2 + 575 / 156) * u ^ 2 := by positivity
        have hu3 : 0 < 48 * u ^ 3 := by positivity
        have hmul_pos : 0 < (64 / 15) * u * (2 - α) * thirdOrderCubic α := by linarith
        nlinarith
      · have hc₆ : c₆ = (α - 2) * (3 * α - 5) / 3 := by linarith
        have hc₇ : c₇ = (α - 2) * (3 * α ^ 2 - 9 * α + 8) / 15 := by rw [hc₆] at hB; linarith
        have hC_id : 4 * ((α - 5) * c₇) * 4 - ((α - 2) * (α - 3) + c₆) ^ 2 =
            (4 / 45) * (2 - α) * thirdOrderCubic α := by rw [hc₆, hc₇, thirdOrderCubic_def]; ring
        linarith
      · norm_num at hk6
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have hneg : thirdOrderCubic α < 0 := by
        rw [← thirdOrderCubic_thirdOrderThreshold, strictMono_thirdOrderCubic.lt_iff_lt]; linarith
      nlinarith [thirdOrderThreshold_lt_one]
    · by_contra hgt
      have hcub_pos : 0 < thirdOrderCubic α := by
        rw [thirdOrderCubic_pos_iff]; linarith [thirdOrderThreshold_lt_one]
      nlinarith
  · exact fun hα ↦ ⟨(α - 2) * (3 * α - 5) / 3, (α - 2) * (3 * α ^ 2 - 9 * α + 8) / 15,
      eval_thirdOrderPoly_optimal_nonneg hα⟩

/-- Nonnegativity of the third time derivative of Tsallis differential entropy along the Cauchy
heat flow for `α ∈ (thirdOrderThreshold, 1) ∪ (1, 2]` under `HasAlphaHeatDecay α g`. -/
theorem iteratedDeriv_three_tsallisDiffEntropy_nonneg {g : ℝ → ℝ} {M α : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (hg : InformationTheory.IsProbabilityDensity g)
    (hα : α ∈ Ioo thirdOrderThreshold 1 ∪ Ioc 1 2) (hdec : HasAlphaHeatDecay α g)
    {t : ℝ} (ht : 0 < t) :
    0 ≤ iteratedDeriv 3 (fun s : ℝ ↦ tsallisDiffEntropy α (heatSolution g s)) t := by
  have hα₀ : 0 < α := by
    rcases hα with ⟨h0, _⟩ | ⟨h1, _⟩ <;> [linarith [thirdOrderThreshold_pos]; linarith]
  have hα₁ : α ≠ 1 := by rcases hα with ⟨_, h1⟩ | ⟨h1, _⟩ <;> linarith
  have hα_icc : α ∈ Icc thirdOrderThreshold 2 := by
    rcases hα with ⟨h0, h1⟩ | ⟨h1, h2⟩
    · exact ⟨h0.le, by linarith⟩
    · exact ⟨by linarith [thirdOrderThreshold_lt_one], h2⟩
  rw [iteratedDeriv_three_tsallisDiffEntropy_eq hgc hM hg hα₀ hα₁ hdec ht
    ((α - 2) * (3 * α - 5) / 3) ((α - 2) * (3 * α ^ 2 - 9 * α + 8) / 15)]
  exact mul_nonneg (by positivity) (integral_nonneg fun x ↦ mul_nonneg
    (Real.rpow_nonneg (nonneg_heatSolution hg.nonneg t x) α)
    (eval_thirdOrderPoly_optimal_nonneg hα_icc _))

/-- Unconditional nonnegativity of the third time derivative of Tsallis differential entropy for
`α ∈ (1, 2]`, where `HasAlphaHeatDecay α g` holds automatically for every bounded continuous
probability density `g`. -/
theorem iteratedDeriv_three_tsallisDiffEntropy_nonneg_of_mem_Ioc {g : ℝ → ℝ} {M α : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (hg : InformationTheory.IsProbabilityDensity g)
    (hα : α ∈ Ioc (1 : ℝ) 2) {t : ℝ} (ht : 0 < t) :
    0 ≤ iteratedDeriv 3 (fun s : ℝ ↦ tsallisDiffEntropy α (heatSolution g s)) t :=
  iteratedDeriv_three_tsallisDiffEntropy_nonneg hgc hM hg (Or.inr hα)
    (hasAlphaHeatDecay_of_one_lt hα.1 g) ht

end ThirdOrderTsallis

section ThirdOrderShannon

/-- Exact algebraic decomposition of `(dtHatOp 1)^[2] (X 1 ^ 2)` into `thirdOrderPoly 1 c₆ c₇` plus
an `ibpOp 1`-exact divergence polynomial for all `c₆, c₇ ∈ ℝ`. -/
theorem thirdOrderPoly_one_ibp_identity (c₆ c₇ : ℝ) :
    C ((-1 : ℝ) ^ (3 + 1)) * thirdOrderPoly 1 c₆ c₇ +
      ibpOp 1 (-2 * (X 2 * X 3) + 2 * (X 1 * X 4) + X 1 ^ 2 * X 3 -
        C c₆ * (X 1 ^ 3 * X 2) - C c₇ * X 1 ^ 5) =
      (dtHatOp 1)^[3 - 1] (X 1 ^ 2) := by
  rw [show (3 - 1 : ℕ) = 2 by rfl, dtHatOp_one_iter_two_X1_sq, thirdOrderPoly_def,
    ibpOp_eq_add_stepDeriv]
  simp only [stepDeriv_add, stepDeriv_sub, stepDeriv_neg, stepDeriv_mul, stepDeriv_pow,
    stepDeriv_C, stepDeriv_ofNat, stepDeriv_X, Nat.cast_ofNat, map_ofNat, map_add, map_sub,
    map_mul, map_pow, map_neg, map_one]
  ring

/-- Third-order time derivative of Shannon differential entropy along the Cauchy heat flow
expressed in terms of `thirdOrderPoly 1 c₆ c₇` for arbitrary `c₆, c₇ ∈ ℝ`. -/
theorem iteratedDeriv_three_shannonDiffEntropy_eq {g : ℝ → ℝ} {M : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (hg : InformationTheory.IsProbabilityDensity g)
    (hdec : HasAlphaHeatDecay 1 g) {t : ℝ} (ht : 0 < t) (c₆ c₇ : ℝ) :
    iteratedDeriv 3
        (fun s : ℝ ↦ InformationTheory.shannonDiffEntropy (heatSolution g s)) t =
      (1 / 8) * ∫ x : ℝ, heatSolution g t x *
        MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g t) i x)
          (thirdOrderPoly 1 c₆ c₇) := by
  rw [iteratedDeriv_shannonDiffEntropy_eq_of_eq_ibp hgc hM hg hdec (by norm_num : 1 ≤ 3) ht
    (thirdOrderPoly_one_ibp_identity c₆ c₇)]
  ring

/-- First Shannon third-derivative representation (`(c_6, c_7) = (2 / 3, -2 / 15)`):
`(d^3/dt^3) H_1[u(t)] = (1 / 2) ∫ u (((1 / 3) ξ_1^3 - ξ_1 ξ_2 + ξ_3)^2 + (1 / 45) ξ_1^6) dx`. -/
theorem iteratedDeriv_three_shannonDiffEntropy_eq_a {g : ℝ → ℝ} {M : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (hg : InformationTheory.IsProbabilityDensity g)
    (hdec : HasAlphaHeatDecay 1 g) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 3
        (fun s : ℝ ↦ InformationTheory.shannonDiffEntropy (heatSolution g s)) t =
      (1 / 2) * ∫ x : ℝ, heatSolution g t x *
        (((1 / 3) * (logDerivCoord (heatSolution g t) 1 x) ^ 3 -
            logDerivCoord (heatSolution g t) 1 x * logDerivCoord (heatSolution g t) 2 x +
            logDerivCoord (heatSolution g t) 3 x) ^ 2 +
          (1 / 45) * (logDerivCoord (heatSolution g t) 1 x) ^ 6) := by
  rw [iteratedDeriv_three_shannonDiffEntropy_eq hgc hM hg hdec ht (2 / 3) (-2 / 15)]
  have heq : (∫ x : ℝ, heatSolution g t x *
        MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g t) i x)
          (thirdOrderPoly 1 (2 / 3) (-2 / 15))) =
      4 * ∫ x : ℝ, heatSolution g t x *
        (((1 / 3) * (logDerivCoord (heatSolution g t) 1 x) ^ 3 -
            logDerivCoord (heatSolution g t) 1 x * logDerivCoord (heatSolution g t) 2 x +
            logDerivCoord (heatSolution g t) 3 x) ^ 2 +
          (1 / 45) * (logDerivCoord (heatSolution g t) 1 x) ^ 6) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [thirdOrderPoly_def, map_add, map_mul, map_pow, map_ofNat, eval_C, eval_X]
    ring
  rw [heq]; ring

private lemma eval_thirdOrderPoly_one_radical_sos (ξ : ℕ → ℝ) :
    MvPolynomial.eval ξ (thirdOrderPoly 1 (1283 / 1102) (-39 / 80)) =
      ((1 / 2) * √(39 / 5) * (ξ 1) ^ 3 -
          (17427 / 8816) * √(15 / 13) * ξ 1 * ξ 2 +
          (3487 / 1102) * √(5 / 39) * ξ 3) ^ 2 +
        ((√994272857 / (8816 * √13)) * ξ 1 * ξ 2 -
          (201352319 / (1102 * √12925547141)) * ξ 3) ^ 2 +
        (219395023060 / 1643533032621) * (ξ 3) ^ 2 := by
  let a₁ : ℝ := (1 / 2) * √(39 / 5)
  let a₂ : ℝ := (17427 / 8816) * √(15 / 13)
  let a₃ : ℝ := (3487 / 1102) * √(5 / 39)
  let b₂ : ℝ := √994272857 / (8816 * √13)
  let b₃ : ℝ := 201352319 / (1102 * √12925547141)
  have ha11 : a₁ ^ 2 = 39 / 20 := by
    dsimp only [a₁]; rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have ha12 : a₁ * a₂ = 52281 / 17632 := by
    dsimp only [a₁, a₂]
    have hmul : √(39 / 5 : ℝ) * √(15 / 13 : ℝ) = 3 := by
      rw [← Real.sqrt_mul (by norm_num), show (39 / 5 : ℝ) * (15 / 13) = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    calc (1 / 2 : ℝ) * √(39 / 5) * ((17427 / 8816) * √(15 / 13))
        = (1 / 2) * (17427 / 8816) * (√(39 / 5) * √(15 / 13)) := by ring
      _ = 52281 / 17632 := by rw [hmul]; norm_num
  have ha13 : a₁ * a₃ = 3487 / 2204 := by
    dsimp only [a₁, a₃]
    have hmul : √(39 / 5 : ℝ) * √(5 / 39 : ℝ) = 1 := by
      rw [← Real.sqrt_mul (by norm_num), show (39 / 5 : ℝ) * (5 / 39) = 1 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    calc (1 / 2 : ℝ) * √(39 / 5) * ((3487 / 1102) * √(5 / 39))
        = (1 / 2) * (3487 / 1102) * (√(39 / 5) * √(5 / 39)) := by ring
      _ = 3487 / 2204 := by rw [hmul]; norm_num
  have hab22 : a₂ ^ 2 + b₂ ^ 2 = 6053 / 1102 := by
    dsimp only [a₂, b₂]
    simp only [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15 / 13),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 994272857), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)]
    norm_num
  have hab23 : a₂ * a₃ + b₂ * b₃ = 4 := by
    dsimp only [a₂, a₃, b₂, b₃]
    have hm1 : √(15 / 13 : ℝ) * √(5 / 39 : ℝ) = 5 / 13 := by
      rw [← Real.sqrt_mul (by norm_num),
        show (15 / 13 : ℝ) * (5 / 39) = (5 / 13) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hm2 : (√994272857 / (8816 * √13)) * (201352319 / (1102 * √12925547141)) =
        201352319 / (8816 * 1102 * 13) := by
      rw [show (12925547141 : ℝ) = 13 * 994272857 by norm_num, Real.sqrt_mul (by norm_num)]
      have hs13 : (√13 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      have hs99 : (√994272857 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      field_simp [hs13, hs99]
      rw [Real.sq_sqrt (by norm_num)]
    calc (17427 / 8816 : ℝ) * √(15 / 13) * ((3487 / 1102) * √(5 / 39)) +
          (√994272857 / (8816 * √13)) * (201352319 / (1102 * √12925547141))
        = (17427 / 8816) * (3487 / 1102) * (√(15 / 13) * √(5 / 39)) +
            (√994272857 / (8816 * √13)) * (201352319 / (1102 * √12925547141)) := by ring
      _ = 4 := by rw [hm1, hm2]; norm_num
  have hab33 : a₃ ^ 2 + b₃ ^ 2 + 219395023060 / 1643533032621 = 4 := by
    dsimp only [a₃, b₃]
    simp only [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 39),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12925547141)]
    norm_num
  dsimp only [a₁, a₂, a₃, b₂, b₃] at ha11 ha12 ha13 hab22 hab23 hab33
  simp only [thirdOrderPoly_def, map_add, map_mul, map_pow, map_ofNat, eval_C, eval_X]
  linear_combination
    -(ξ 1) ^ 6 * ha11 + 2 * (ξ 1) ^ 4 * ξ 2 * ha12 - 2 * (ξ 1) ^ 3 * ξ 3 * ha13 -
      (ξ 1) ^ 2 * (ξ 2) ^ 2 * hab22 + 2 * ξ 1 * ξ 2 * ξ 3 * hab23 - (ξ 3) ^ 2 * hab33

/-- Second Shannon third-derivative representation (`(c_6, c_7) = (1283 / 1102, -39 / 80)`):
three-square radical decomposition of `(d^3/dt^3) H_1[u(t)]`. -/
theorem iteratedDeriv_three_shannonDiffEntropy_eq_b {g : ℝ → ℝ} {M : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (hg : InformationTheory.IsProbabilityDensity g)
    (hdec : HasAlphaHeatDecay 1 g) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 3
        (fun s : ℝ ↦ InformationTheory.shannonDiffEntropy (heatSolution g s)) t =
      (1 / 8) * ∫ x : ℝ, heatSolution g t x *
        (((1 / 2) * √(39 / 5) * (logDerivCoord (heatSolution g t) 1 x) ^ 3 -
            (17427 / 8816) * √(15 / 13) * logDerivCoord (heatSolution g t) 1 x *
              logDerivCoord (heatSolution g t) 2 x +
            (3487 / 1102) * √(5 / 39) * logDerivCoord (heatSolution g t) 3 x) ^ 2 +
          ((√994272857 / (8816 * √13)) * logDerivCoord (heatSolution g t) 1 x *
              logDerivCoord (heatSolution g t) 2 x -
            (201352319 / (1102 * √12925547141)) *
              logDerivCoord (heatSolution g t) 3 x) ^ 2 +
          (219395023060 / 1643533032621) *
            (logDerivCoord (heatSolution g t) 3 x) ^ 2) := by
  rw [iteratedDeriv_three_shannonDiffEntropy_eq hgc hM hg hdec ht (1283 / 1102) (-39 / 80)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [eval_thirdOrderPoly_one_radical_sos]

/-- Nonnegativity of the third time derivative of Shannon differential entropy along the Cauchy
heat flow: `(d^3/dt^3) H_1[u(t)] ≥ 0`. -/
theorem iteratedDeriv_three_shannonDiffEntropy_nonneg {g : ℝ → ℝ} {M : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (hg : InformationTheory.IsProbabilityDensity g)
    (hdec : HasAlphaHeatDecay 1 g) {t : ℝ} (ht : 0 < t) :
    0 ≤ iteratedDeriv 3
      (fun s : ℝ ↦ InformationTheory.shannonDiffEntropy (heatSolution g s)) t := by
  rw [iteratedDeriv_three_shannonDiffEntropy_eq_a hgc hM hg hdec ht]
  have hint : 0 ≤ ∫ x : ℝ, heatSolution g t x *
      (((1 / 3) * (logDerivCoord (heatSolution g t) 1 x) ^ 3 -
          logDerivCoord (heatSolution g t) 1 x * logDerivCoord (heatSolution g t) 2 x +
          logDerivCoord (heatSolution g t) 3 x) ^ 2 +
        (1 / 45) * (logDerivCoord (heatSolution g t) 1 x) ^ 6) :=
    integral_nonneg fun x ↦ mul_nonneg (nonneg_heatSolution hg.nonneg t x) (by positivity)
  linarith

end ThirdOrderShannon

end
end Papers.arxiv_2212_09269
