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

/-!
# Second-Order Time Derivative of Tsallis and Shannon Entropy

Section 4 of Li-Chang Hung, *"Generalization of Completely Monotone Conjecture for Tsallis
entropy"* (`arXiv:2212.09269v1`): spatial integration-by-parts polynomials `T_1, T_2, T_3` for
`n = 2`, the necessary and sufficient positivity criterion for the four-variable quartic form
`k_1 ξ_1^4 + k_2 ξ_1^2 ξ_2 + k_3 ξ_1 ξ_3 + k_4 ξ_2^2 + k_5 ξ_4`, the reduced polynomial family
`S_α(ξ)` depending on `c_3 ∈ ℝ`, nonpositivity `(d^2/dt^2) H_α[u(t)] ≤ 0` for
`α ∈ (0, 1) ∪ (1, 3]`, and the three explicit Shannon (`α = 1`) representations `(a)`, `(b)`, `(c)`.

## Main declarations

* `ibpPoly2_1`, `ibpPoly2_2`, `ibpPoly2_3`, `ibpPoly2_1_eq_ibpOp`, `ibpPoly2_2_eq_ibpOp`,
  `ibpPoly2_3_eq_ibpOp`, `integral_rpow_mul_ibpPoly2_1_eq_zero`,
  `integral_rpow_mul_ibpPoly2_2_eq_zero`, `integral_rpow_mul_ibpPoly2_3_eq_zero`
* `quarticForm`, `quarticForm_nonneg_iff`
* `secondOrderGeneralPoly`, `eval_secondOrderGeneralPoly_eq_quarticForm`, `secondOrderPoly`,
  `secondOrderPoly_ibp_identity`, `exists_c3_secondOrderPoly_nonneg_iff`
* `iteratedDeriv_two_tsallisDiffEntropy_eq`, `iteratedDeriv_two_tsallisDiffEntropy_nonpos`,
  `iteratedDeriv_two_tsallisDiffEntropy_nonpos_of_mem_Ioc`
* `iteratedDeriv_two_shannonDiffEntropy_eq`, `iteratedDeriv_two_shannonDiffEntropy_eq_a`,
  `iteratedDeriv_two_shannonDiffEntropy_eq_b`, `iteratedDeriv_two_shannonDiffEntropy_eq_c`,
  `iteratedDeriv_two_shannonDiffEntropy_nonpos`

## Source correspondence (`arXiv:2212.09269v1`)

* Lemma 4.1 (`\thlabel{lem: IBP formula for 2nd time derivative}`, `main.tex:965-998`):
  `ibpPoly2_1`–`ibpPoly2_3` and `integral_rpow_mul_ibpPoly2_1_eq_zero`–`_3_eq_zero`.
* Lemma 4.2 (`\thlabel{lem: discriminant for quadratic}`, `main.tex:1060-1080`):
  `quarticForm` and `quarticForm_nonneg_iff`.
* Theorem 4.3 (`\thlabel{def: Second Time Derivative}`, `main.tex:1082-1109`):
  `secondOrderPoly`, `iteratedDeriv_two_tsallisDiffEntropy_eq`,
  `iteratedDeriv_two_tsallisDiffEntropy_nonpos`, and
  `iteratedDeriv_two_tsallisDiffEntropy_nonpos_of_mem_Ioc`.
* Shannon limit formulas `(a)`, `(b)`, `(c)` (`main.tex:1113-1157`):
  `iteratedDeriv_two_shannonDiffEntropy_eq_a`, `_eq_b`, `_eq_c`, and
  `iteratedDeriv_two_shannonDiffEntropy_nonpos`.

## Formalization Notes

For `α ∈ (0, 1)` and `α = 1`, integrability of `u(t, ·)^α` and `u(t, ·) log u(t, ·)` requires
`HasAlphaHeatDecay α g` (automatic for `α > 1`); see `TailIntegrability.lean` and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2212_09269

open MeasureTheory MvPolynomial Real Set

noncomputable section

section SecondOrderIBP

/-- First spatial integration-by-parts polynomial `(α - 1) X_1 X_3 + X_4` for the second-order
time-derivative reduction, corresponding to the partition `(0, 0, 1)` of `3`. -/
def ibpPoly2_1 (α : ℝ) : MvPolynomial ℕ ℝ :=
  C (α - 1) * X 1 * X 3 + X 4

/-- Unfolding lemma for `ibpPoly2_1`. -/
theorem ibpPoly2_1_def (α : ℝ) :
    ibpPoly2_1 α = C (α - 1) * X 1 * X 3 + X 4 := by rfl

/-- Second spatial integration-by-parts polynomial `(α - 2) X_1^2 X_2 + X_1 X_3 + X_2^2` for the
second-order time-derivative reduction, corresponding to the partition `(1, 1, 0)` of `3`. -/
def ibpPoly2_2 (α : ℝ) : MvPolynomial ℕ ℝ :=
  C (α - 2) * X 1 ^ 2 * X 2 + X 1 * X 3 + X 2 ^ 2

/-- Unfolding lemma for `ibpPoly2_2`. -/
theorem ibpPoly2_2_def (α : ℝ) :
    ibpPoly2_2 α = C (α - 2) * X 1 ^ 2 * X 2 + X 1 * X 3 + X 2 ^ 2 := by rfl

/-- Third spatial integration-by-parts polynomial `(α - 3) X_1^4 + 3 X_1^2 X_2` for the
second-order time-derivative reduction, corresponding to the partition `(3, 0, 0)` of `3`. -/
def ibpPoly2_3 (α : ℝ) : MvPolynomial ℕ ℝ :=
  C (α - 3) * X 1 ^ 4 + 3 * X 1 ^ 2 * X 2

/-- Unfolding lemma for `ibpPoly2_3`. -/
theorem ibpPoly2_3_def (α : ℝ) :
    ibpPoly2_3 α = C (α - 3) * X 1 ^ 4 + 3 * X 1 ^ 2 * X 2 := by rfl

/-- Identification of `ibpPoly2_1 α` with `ibpOp α (X 3)`. -/
theorem ibpPoly2_1_eq_ibpOp (α : ℝ) :
    ibpPoly2_1 α = ibpOp α (X 3) := by
  rw [ibpPoly2_1_def, ibpOp_eq_add_stepDeriv, stepDeriv_X]
  simp only [map_sub, map_one]
  ring

/-- Identification of `ibpPoly2_2 α` with `ibpOp α (X 1 * X 2)`. -/
theorem ibpPoly2_2_eq_ibpOp (α : ℝ) :
    ibpPoly2_2 α = ibpOp α (X 1 * X 2) := by
  rw [ibpPoly2_2_def, ibpOp_eq_add_stepDeriv, stepDeriv_mul, stepDeriv_X, stepDeriv_X]
  simp only [map_sub, map_ofNat]
  ring

/-- Identification of `ibpPoly2_3 α` with `ibpOp α (X 1 ^ 3)`. -/
theorem ibpPoly2_3_eq_ibpOp (α : ℝ) :
    ibpPoly2_3 α = ibpOp α (X 1 ^ 3) := by
  rw [ibpPoly2_3_def, ibpOp_eq_add_stepDeriv, stepDeriv_pow, stepDeriv_X]
  simp only [Nat.cast_ofNat, map_ofNat, map_sub]
  ring

/-- Vanishing spatial integral `∫ u(t, x)^α * (ibpPoly2_1 α)(ξ(t, x)) dx = 0` along the Cauchy
heat flow. -/
theorem integral_rpow_mul_ibpPoly2_1_eq_zero {g : ℝ → ℝ} {M α : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (hg : InformationTheory.IsProbabilityDensity g)
    (hα : 0 < α) (hdec : HasAlphaHeatDecay α g) {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, (heatSolution g t x) ^ α *
      MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g t) i x) (ibpPoly2_1 α) = 0 := by
  rw [ibpPoly2_1_eq_ibpOp]
  exact integral_rpow_mul_ibpOp_eq_zero hgc hM hg hα hdec ht _

/-- Vanishing spatial integral `∫ u(t, x)^α * (ibpPoly2_2 α)(ξ(t, x)) dx = 0` along the Cauchy
heat flow. -/
theorem integral_rpow_mul_ibpPoly2_2_eq_zero {g : ℝ → ℝ} {M α : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (hg : InformationTheory.IsProbabilityDensity g)
    (hα : 0 < α) (hdec : HasAlphaHeatDecay α g) {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, (heatSolution g t x) ^ α *
      MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g t) i x) (ibpPoly2_2 α) = 0 := by
  rw [ibpPoly2_2_eq_ibpOp]
  exact integral_rpow_mul_ibpOp_eq_zero hgc hM hg hα hdec ht _

/-- Vanishing spatial integral `∫ u(t, x)^α * (ibpPoly2_3 α)(ξ(t, x)) dx = 0` along the Cauchy
heat flow. -/
theorem integral_rpow_mul_ibpPoly2_3_eq_zero {g : ℝ → ℝ} {M α : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (hg : InformationTheory.IsProbabilityDensity g)
    (hα : 0 < α) (hdec : HasAlphaHeatDecay α g) {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, (heatSolution g t x) ^ α *
      MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g t) i x) (ibpPoly2_3 α) = 0 := by
  rw [ibpPoly2_3_eq_ibpOp]
  exact integral_rpow_mul_ibpOp_eq_zero hgc hM hg hα hdec ht _

end SecondOrderIBP

section QuarticDiscriminant

/-- Five-parameter polynomial `k_1 ξ_1^4 + k_2 ξ_1^2 ξ_2 + k_3 ξ_1 ξ_3 + k_4 ξ_2^2 + k_5 ξ_4` on
`ℝ^4` arising in the second-order integration-by-parts ansatz. -/
def quarticForm (k₁ k₂ k₃ k₄ k₅ ξ₁ ξ₂ ξ₃ ξ₄ : ℝ) : ℝ :=
  k₁ * ξ₁ ^ 4 + k₂ * ξ₁ ^ 2 * ξ₂ + k₃ * ξ₁ * ξ₃ + k₄ * ξ₂ ^ 2 + k₅ * ξ₄

/-- Unfolding lemma for `quarticForm`. -/
theorem quarticForm_def (k₁ k₂ k₃ k₄ k₅ ξ₁ ξ₂ ξ₃ ξ₄ : ℝ) :
    quarticForm k₁ k₂ k₃ k₄ k₅ ξ₁ ξ₂ ξ₃ ξ₄ =
      k₁ * ξ₁ ^ 4 + k₂ * ξ₁ ^ 2 * ξ₂ + k₃ * ξ₁ * ξ₃ + k₄ * ξ₂ ^ 2 + k₅ * ξ₄ := by rfl

/-- Necessary and sufficient condition for global nonnegativity of `quarticForm` on `ℝ^4`:
the linear-indeterminate coefficients `k_3` and `k_5` vanish, and either `k_4 > 0` with nonnegative
discriminant `4 k_1 k_4 - k_2^2 ≥ 0`, or `k_2 = k_4 = 0` with `k_1 ≥ 0`. -/
theorem quarticForm_nonneg_iff {k₁ k₂ k₃ k₄ k₅ : ℝ} :
    (∀ ξ₁ ξ₂ ξ₃ ξ₄ : ℝ, 0 ≤ quarticForm k₁ k₂ k₃ k₄ k₅ ξ₁ ξ₂ ξ₃ ξ₄) ↔
      (k₃ = 0 ∧ k₅ = 0) ∧
        ((0 < k₄ ∧ 0 ≤ 4 * k₁ * k₄ - k₂ ^ 2) ∨ (k₂ = 0 ∧ k₄ = 0 ∧ 0 ≤ k₁)) := by
  constructor
  · intro h
    have hk₅ : k₅ = 0 := by
      have h0 := h 0 0 0 (-k₅)
      simp only [quarticForm] at h0
      nlinarith
    have hk₃ : k₃ = 0 := by
      by_contra hk₃_ne
      have h0 := h 1 0 (-(k₁ + 1) / k₃) 0
      simp only [quarticForm, hk₅] at h0
      have hmul : k₃ * (-(k₁ + 1) / k₃) = -(k₁ + 1) := mul_div_cancel₀ _ hk₃_ne
      linarith
    have hk₄_nn : 0 ≤ k₄ := by
      have h0 := h 0 1 0 0
      simp only [quarticForm] at h0
      linarith
    refine ⟨⟨hk₃, hk₅⟩, ?_⟩
    rcases eq_or_lt_of_le hk₄_nn with hk₄_zero | hk₄_pos
    · have hk₄ : k₄ = 0 := hk₄_zero.symm
      have hk₁ : 0 ≤ k₁ := by
        have h0 := h 1 0 0 0
        simp only [quarticForm, hk₃, hk₄, hk₅] at h0
        linarith
      have hk₂ : k₂ = 0 := by
        by_contra hk₂_ne
        have h0 := h 1 (-(k₁ + 1) / k₂) 0 0
        simp only [quarticForm, hk₃, hk₄, hk₅] at h0
        have hmul : k₂ * (-(k₁ + 1) / k₂) = -(k₁ + 1) := mul_div_cancel₀ _ hk₂_ne
        linarith
      exact Or.inr ⟨hk₂, hk₄, hk₁⟩
    · refine Or.inl ⟨hk₄_pos, ?_⟩
      have h0 := h 1 (-k₂ / (2 * k₄)) 0 0
      simp only [quarticForm, hk₃, hk₅] at h0
      have hid : 4 * k₄ * (1 ^ 4 * k₁ + 1 ^ 2 * k₂ * (-k₂ / (2 * k₄)) +
            k₄ * (-k₂ / (2 * k₄)) ^ 2) = 4 * k₁ * k₄ - k₂ ^ 2 := by
        field_simp [hk₄_pos.ne']
        ring
      nlinarith
  · rintro ⟨⟨rfl, rfl⟩, ⟨hk₄, hdisc⟩ | ⟨rfl, rfl, hk₁⟩⟩ ξ₁ ξ₂ ξ₃ ξ₄
    · simp only [quarticForm]
      have hid : 4 * k₄ * (k₁ * ξ₁ ^ 4 + k₂ * ξ₁ ^ 2 * ξ₂ + 0 * ξ₁ * ξ₃ +
            k₄ * ξ₂ ^ 2 + 0 * ξ₄) =
          (2 * k₄ * ξ₂ + k₂ * ξ₁ ^ 2) ^ 2 + (4 * k₁ * k₄ - k₂ ^ 2) * (ξ₁ ^ 2) ^ 2 := by ring
      have hnn : 0 ≤ (2 * k₄ * ξ₂ + k₂ * ξ₁ ^ 2) ^ 2 +
          (4 * k₁ * k₄ - k₂ ^ 2) * (ξ₁ ^ 2) ^ 2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg hdisc (sq_nonneg _))
      nlinarith
    · simp only [quarticForm]
      have hid : k₁ * ξ₁ ^ 4 + 0 * ξ₁ ^ 2 * ξ₂ + 0 * ξ₁ * ξ₃ + 0 * ξ₂ ^ 2 + 0 * ξ₄ =
          k₁ * (ξ₁ ^ 2) ^ 2 := by ring
      rw [hid]
      exact mul_nonneg hk₁ (sq_nonneg _)

end QuarticDiscriminant

section SecondOrderTsallis

/-- Full three-parameter polynomial `(X_2^2 - X_1 X_3) + c_1 T_1 + c_2 T_2 + c_3 T_3` prior to
eliminating `X_1 X_3` and `X_4`. -/
def secondOrderGeneralPoly (α c₁ c₂ c₃ : ℝ) : MvPolynomial ℕ ℝ :=
  (X 2 ^ 2 - X 1 * X 3) + C c₁ * ibpPoly2_1 α + C c₂ * ibpPoly2_2 α + C c₃ * ibpPoly2_3 α

/-- Unfolding lemma for `secondOrderGeneralPoly`. -/
theorem secondOrderGeneralPoly_def (α c₁ c₂ c₃ : ℝ) :
    secondOrderGeneralPoly α c₁ c₂ c₃ =
      (X 2 ^ 2 - X 1 * X 3) + C c₁ * ibpPoly2_1 α + C c₂ * ibpPoly2_2 α +
        C c₃ * ibpPoly2_3 α := by rfl

/-- Evaluation of `secondOrderGeneralPoly α c₁ c₂ c₃` matches `quarticForm` with coefficients
`k_1 = (α - 3) c_3`, `k_2 = (α - 2) c_2 + 3 c_3`, `k_3 = (α - 1) c_1 + c_2 - 1`, `k_4 = c_2 + 1`,
`k_5 = c_1`. -/
theorem eval_secondOrderGeneralPoly_eq_quarticForm (α c₁ c₂ c₃ : ℝ) (ξ : ℕ → ℝ) :
    MvPolynomial.eval ξ (secondOrderGeneralPoly α c₁ c₂ c₃) =
      quarticForm ((α - 3) * c₃) ((α - 2) * c₂ + 3 * c₃) ((α - 1) * c₁ + c₂ - 1) (c₂ + 1) c₁
        (ξ 1) (ξ 2) (ξ 3) (ξ 4) := by
  simp only [secondOrderGeneralPoly_def, ibpPoly2_1_def, ibpPoly2_2_def, ibpPoly2_3_def,
    quarticForm_def, map_add, map_sub, map_mul, map_pow, map_ofNat, eval_C, eval_X]
  ring

/-- Reduced one-parameter polynomial `(α - 3) c_3 X_1^4 + (α + 3 c_3 - 2) X_1^2 X_2 + 2 X_2^2`
obtained from `secondOrderGeneralPoly` at `(c_1, c_2) = (0, 1)`. -/
def secondOrderPoly (α c₃ : ℝ) : MvPolynomial ℕ ℝ :=
  C ((α - 3) * c₃) * X 1 ^ 4 + C (α + 3 * c₃ - 2) * X 1 ^ 2 * X 2 + 2 * X 2 ^ 2

/-- Unfolding lemma for `secondOrderPoly`. -/
theorem secondOrderPoly_def (α c₃ : ℝ) :
    secondOrderPoly α c₃ =
      C ((α - 3) * c₃) * X 1 ^ 4 + C (α + 3 * c₃ - 2) * X 1 ^ 2 * X 2 + 2 * X 2 ^ 2 := by rfl

/-- At `(c_1, c_2) = (0, 1)`, `secondOrderGeneralPoly` reduces to `secondOrderPoly`. -/
theorem secondOrderGeneralPoly_zero_one (α c₃ : ℝ) :
    secondOrderGeneralPoly α 0 1 c₃ = secondOrderPoly α c₃ := by
  simp only [secondOrderGeneralPoly_def, secondOrderPoly_def, ibpPoly2_1_def, ibpPoly2_2_def,
    ibpPoly2_3_def, map_zero, map_one, map_add, map_sub, map_mul, map_ofNat]
  ring

/-- Exact algebraic decomposition of `(dtHatOp α)^[2] 1` into `secondOrderPoly α c₃` plus an
`ibpOp α`-exact divergence polynomial for any `c_3 ∈ ℝ`. -/
theorem secondOrderPoly_ibp_identity (α c₃ : ℝ) :
    C ((-1 : ℝ) ^ 2 * α * (α - 1)) * secondOrderPoly α c₃ +
      ibpOp α (C α * X 3 - C (α * (α - 1)) * (X 1 * X 2 + C c₃ * X 1 ^ 3)) =
        (dtHatOp α)^[2] 1 := by
  rw [dtHatOp_iter_two_one, secondOrderPoly_def, ibpOp_eq_add_stepDeriv]
  simp only [stepDeriv_sub, stepDeriv_add, stepDeriv_mul, stepDeriv_pow, stepDeriv_C,
    stepDeriv_one, stepDeriv_X, Nat.cast_ofNat, map_ofNat, map_add, map_sub, map_mul, map_pow,
    map_neg, map_one]
  ring

/-- Second-order time derivative of Tsallis differential entropy along the Cauchy heat flow
expressed in terms of `secondOrderPoly α c₃` for any free integration-by-parts parameter `c₃`. -/
theorem iteratedDeriv_two_tsallisDiffEntropy_eq {g : ℝ → ℝ} {M α : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (hg : InformationTheory.IsProbabilityDensity g)
    (hα₀ : 0 < α) (hα₁ : α ≠ 1) (hdec : HasAlphaHeatDecay α g)
    {t : ℝ} (ht : 0 < t) (c₃ : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ tsallisDiffEntropy α (heatSolution g s)) t =
      -(α / 4) * ∫ x : ℝ, (heatSolution g t x) ^ α *
        MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g t) i x)
          (secondOrderPoly α c₃) := by
  rw [iteratedDeriv_tsallisDiffEntropy_eq_of_eq_ibp hgc hM hg hα₀ hα₁ hdec (by norm_num : 1 ≤ 2)
    ht (secondOrderPoly_ibp_identity α c₃)]
  ring

/-- Sum-of-squares decomposition of `secondOrderPoly α ((α - 6) / 9)`. -/
theorem eval_secondOrderPoly_optimal (α : ℝ) (ξ : ℕ → ℝ) :
    MvPolynomial.eval ξ (secondOrderPoly α ((α - 6) / 9)) =
      (1 / 2) * ((2 / 3) * (α - 3) * (ξ 1) ^ 2 + 2 * ξ 2) ^ 2 +
        (α * (3 - α) / 9) * (ξ 1) ^ 4 := by
  simp only [secondOrderPoly_def, map_add, map_mul, map_pow, map_ofNat, eval_C, eval_X]
  ring

/-- Pointwise nonnegativity of `secondOrderPoly α ((α - 6) / 9)` for all `α ∈ [0, 3]`. -/
theorem eval_secondOrderPoly_optimal_nonneg {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 3) (ξ : ℕ → ℝ) :
    0 ≤ MvPolynomial.eval ξ (secondOrderPoly α ((α - 6) / 9)) := by
  rw [eval_secondOrderPoly_optimal]
  have h1 : 0 ≤ α * (3 - α) / 9 := by
    have : 0 ≤ α * (3 - α) := mul_nonneg hα.1 (sub_nonneg.mpr hα.2)
    linarith
  exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg h1 (by positivity))

/-- Exact parameter range for global nonnegativity of `secondOrderPoly α c₃`: a real parameter
`c₃` makes `secondOrderPoly α c₃` globally nonnegative if and only if `α ∈ [0, 3]`. -/
theorem exists_c3_secondOrderPoly_nonneg_iff {α : ℝ} :
    (∃ c₃ : ℝ, ∀ ξ : ℕ → ℝ, 0 ≤ MvPolynomial.eval ξ (secondOrderPoly α c₃)) ↔
      α ∈ Icc (0 : ℝ) 3 := by
  constructor
  · rintro ⟨c₃, hc₃⟩
    have hq : ∀ ξ₁ ξ₂ ξ₃ ξ₄ : ℝ,
        0 ≤ quarticForm ((α - 3) * c₃) (α + 3 * c₃ - 2) 0 2 0 ξ₁ ξ₂ ξ₃ ξ₄ := by
      intro ξ₁ ξ₂ _ _
      let ξ : ℕ → ℝ := fun i ↦ if i = 1 then ξ₁ else if i = 2 then ξ₂ else 0
      have h0 := hc₃ ξ
      simpa [secondOrderPoly_def, quarticForm_def, ξ] using h0
    rcases (quarticForm_nonneg_iff.mp hq).2 with ⟨_, hdisc⟩ | ⟨_, h20, _⟩
    · have hid : 4 * ((α - 3) * c₃) * 2 - (α + 3 * c₃ - 2) ^ 2 =
          -9 * (c₃ - (α - 6) / 9) ^ 2 + (8 / 9) * α * (3 - α) := by ring
      have hprod : 0 ≤ α * (3 - α) := by nlinarith [sq_nonneg (c₃ - (α - 6) / 9)]
      refine ⟨?_, ?_⟩
      · by_contra hneg; nlinarith
      · by_contra hgt; nlinarith
    · norm_num at h20
  · exact fun hα ↦ ⟨(α - 6) / 9, eval_secondOrderPoly_optimal_nonneg hα⟩

/-- Nonpositivity of the second time derivative of Tsallis differential entropy along the Cauchy
heat flow for `α ∈ (0, 1) ∪ (1, 3]` under `HasAlphaHeatDecay α g`. -/
theorem iteratedDeriv_two_tsallisDiffEntropy_nonpos {g : ℝ → ℝ} {M α : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (hg : InformationTheory.IsProbabilityDensity g)
    (hα : α ∈ Ioo (0 : ℝ) 1 ∪ Ioc 1 3) (hdec : HasAlphaHeatDecay α g)
    {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 2 (fun s : ℝ ↦ tsallisDiffEntropy α (heatSolution g s)) t ≤ 0 := by
  have hα₀ : 0 < α := by rcases hα with ⟨h0, _⟩ | ⟨h1, _⟩ <;> linarith
  have hα₁ : α ≠ 1 := by rcases hα with ⟨_, h1⟩ | ⟨h1, _⟩ <;> linarith
  have hα_icc : α ∈ Icc (0 : ℝ) 3 := by
    rcases hα with ⟨h0, h1⟩ | ⟨h1, h3⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [iteratedDeriv_two_tsallisDiffEntropy_eq hgc hM hg hα₀ hα₁ hdec ht ((α - 6) / 9)]
  have hint : 0 ≤ ∫ x : ℝ, (heatSolution g t x) ^ α *
      MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g t) i x)
        (secondOrderPoly α ((α - 6) / 9)) :=
    integral_nonneg fun x ↦ mul_nonneg
      (Real.rpow_nonneg (nonneg_heatSolution hg.nonneg t x) α)
      (eval_secondOrderPoly_optimal_nonneg hα_icc _)
  nlinarith

/-- Unconditional nonpositivity of the second time derivative of Tsallis differential entropy for
`α ∈ (1, 3]`, where `HasAlphaHeatDecay α g` holds automatically for every bounded continuous
probability density `g`. -/
theorem iteratedDeriv_two_tsallisDiffEntropy_nonpos_of_mem_Ioc {g : ℝ → ℝ} {M α : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (hg : InformationTheory.IsProbabilityDensity g)
    (hα : α ∈ Ioc (1 : ℝ) 3) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 2 (fun s : ℝ ↦ tsallisDiffEntropy α (heatSolution g s)) t ≤ 0 :=
  iteratedDeriv_two_tsallisDiffEntropy_nonpos hgc hM hg (Or.inr hα)
    (hasAlphaHeatDecay_of_one_lt hα.1 g) ht

end SecondOrderTsallis

section SecondOrderShannon

/-- Exact algebraic decomposition of `(dtHatOp 1)^[1] (X 1 ^ 2)` into `-secondOrderPoly 1 c₃` plus
an `ibpOp 1`-exact divergence polynomial for any `c_3 ∈ ℝ`. -/
theorem secondOrderPoly_one_ibp_identity (c₃ : ℝ) :
    C ((-1 : ℝ) ^ (2 + 1)) * secondOrderPoly 1 c₃ +
      ibpOp 1 (2 * X 1 * X 2 + C c₃ * X 1 ^ 3) =
        (dtHatOp 1)^[2 - 1] (X 1 ^ 2) := by
  rw [show (2 - 1 : ℕ) = 1 by rfl, dtHatOp_one_iter_one_X1_sq, secondOrderPoly_def,
    ibpOp_eq_add_stepDeriv]
  simp only [stepDeriv_add, stepDeriv_mul, stepDeriv_pow, stepDeriv_C, stepDeriv_ofNat,
    stepDeriv_X, Nat.cast_ofNat, map_ofNat, map_add, map_sub, map_mul, map_pow, map_neg, map_one]
  ring

/-- Second-order time derivative of Shannon differential entropy along the Cauchy heat flow
expressed in terms of `secondOrderPoly 1 c₃` for any `c₃ ∈ ℝ`. -/
theorem iteratedDeriv_two_shannonDiffEntropy_eq {g : ℝ → ℝ} {M : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (hg : InformationTheory.IsProbabilityDensity g)
    (hdec : HasAlphaHeatDecay 1 g) {t : ℝ} (ht : 0 < t) (c₃ : ℝ) :
    iteratedDeriv 2
        (fun s : ℝ ↦ InformationTheory.shannonDiffEntropy (heatSolution g s)) t =
      -(1 / 4) * ∫ x : ℝ, heatSolution g t x *
        MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g t) i x)
          (secondOrderPoly 1 c₃) := by
  rw [iteratedDeriv_shannonDiffEntropy_eq_of_eq_ibp hgc hM hg hdec (by norm_num : 1 ≤ 2) ht
    (secondOrderPoly_one_ibp_identity c₃)]
  ring

/-- First Shannon second-derivative representation (`c_3 = -1`):
`(d^2/dt^2) H_1[u(t)] = -(1 / 2) ∫ u (ξ_1^2 - ξ_2)^2 dx`. -/
theorem iteratedDeriv_two_shannonDiffEntropy_eq_a {g : ℝ → ℝ} {M : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (hg : InformationTheory.IsProbabilityDensity g)
    (hdec : HasAlphaHeatDecay 1 g) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 2
        (fun s : ℝ ↦ InformationTheory.shannonDiffEntropy (heatSolution g s)) t =
      -(1 / 2) * ∫ x : ℝ, heatSolution g t x *
        ((logDerivCoord (heatSolution g t) 1 x) ^ 2 -
          logDerivCoord (heatSolution g t) 2 x) ^ 2 := by
  rw [iteratedDeriv_two_shannonDiffEntropy_eq hgc hM hg hdec ht (-1)]
  have heq : (∫ x : ℝ, heatSolution g t x *
        MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g t) i x)
          (secondOrderPoly 1 (-1))) =
      2 * ∫ x : ℝ, heatSolution g t x *
        ((logDerivCoord (heatSolution g t) 1 x) ^ 2 -
          logDerivCoord (heatSolution g t) 2 x) ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [secondOrderPoly_def, map_add, map_mul, map_pow, map_ofNat, eval_C, eval_X]
    ring
  rw [heq]
  ring

/-- Second Shannon second-derivative representation (`c_3 = -1 / 9`):
`(d^2/dt^2) H_1[u(t)] = -(1 / 18) ∫ u (ξ_1^2 - 3 ξ_2)^2 dx`. -/
theorem iteratedDeriv_two_shannonDiffEntropy_eq_b {g : ℝ → ℝ} {M : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (hg : InformationTheory.IsProbabilityDensity g)
    (hdec : HasAlphaHeatDecay 1 g) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 2
        (fun s : ℝ ↦ InformationTheory.shannonDiffEntropy (heatSolution g s)) t =
      -(1 / 18) * ∫ x : ℝ, heatSolution g t x *
        ((logDerivCoord (heatSolution g t) 1 x) ^ 2 -
          3 * logDerivCoord (heatSolution g t) 2 x) ^ 2 := by
  rw [iteratedDeriv_two_shannonDiffEntropy_eq hgc hM hg hdec ht (-1 / 9)]
  have heq : (∫ x : ℝ, heatSolution g t x *
        MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g t) i x)
          (secondOrderPoly 1 (-1 / 9))) =
      (2 / 9) * ∫ x : ℝ, heatSolution g t x *
        ((logDerivCoord (heatSolution g t) 1 x) ^ 2 -
          3 * logDerivCoord (heatSolution g t) 2 x) ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [secondOrderPoly_def, map_add, map_mul, map_pow, map_ofNat, eval_C, eval_X]
    ring
  rw [heq]
  ring

/-- Third Shannon second-derivative representation (`c_3 = -5 / 9`):
`(d^2/dt^2) H_1[u(t)] = -(1 / 4) ∫ u ((10 / 9) (ξ_1^2 - 6 ξ_2 / 5)^2 + 2 ξ_2^2 / 5) dx`. -/
theorem iteratedDeriv_two_shannonDiffEntropy_eq_c {g : ℝ → ℝ} {M : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (hg : InformationTheory.IsProbabilityDensity g)
    (hdec : HasAlphaHeatDecay 1 g) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 2
        (fun s : ℝ ↦ InformationTheory.shannonDiffEntropy (heatSolution g s)) t =
      -(1 / 4) * ∫ x : ℝ, heatSolution g t x *
        ((10 / 9) * ((logDerivCoord (heatSolution g t) 1 x) ^ 2 -
          6 * logDerivCoord (heatSolution g t) 2 x / 5) ^ 2 +
          2 * (logDerivCoord (heatSolution g t) 2 x) ^ 2 / 5) := by
  rw [iteratedDeriv_two_shannonDiffEntropy_eq hgc hM hg hdec ht (-5 / 9)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [secondOrderPoly_def, map_add, map_mul, map_pow, map_ofNat, eval_C, eval_X]
  ring

/-- Concavity of Shannon differential entropy along the Cauchy heat flow:
`(d^2/dt^2) H_1[u(t)] ≤ 0`. -/
theorem iteratedDeriv_two_shannonDiffEntropy_nonpos {g : ℝ → ℝ} {M : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (hg : InformationTheory.IsProbabilityDensity g)
    (hdec : HasAlphaHeatDecay 1 g) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 2
        (fun s : ℝ ↦ InformationTheory.shannonDiffEntropy (heatSolution g s)) t ≤ 0 := by
  rw [iteratedDeriv_two_shannonDiffEntropy_eq_a hgc hM hg hdec ht]
  have hint : 0 ≤ ∫ x : ℝ, heatSolution g t x *
      ((logDerivCoord (heatSolution g t) 1 x) ^ 2 -
        logDerivCoord (heatSolution g t) 2 x) ^ 2 :=
    integral_nonneg fun x ↦ mul_nonneg (nonneg_heatSolution hg.nonneg t x) (sq_nonneg _)
  linarith

end SecondOrderShannon

end
end Papers.arxiv_2212_09269
