module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Radu Ioan Boț and Dang-Khoa Nguyen, "Fast Krasnosel'skii-Mann algorithm with a convergence rate of
the fixed point iteration of o(1/k)", arXiv:2206.09462 (revised Aug 2023),
https://arxiv.org/abs/2206.09462. Original paper copyright (c) 2022–2023 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import Papers.arxiv_2206_09462.Defs

import Papers.arxiv_2206_09462.Auxiliary

/-!
# Discrete Lyapunov Energy Analysis for the Fast Krasnosel'skiĭ–Mann Algorithm

Lyapunov descent identity and inequality, sum-of-squares nonnegativity decomposition, and
feasible parameter window for the discrete energy function of Boț and Nguyen
(`arXiv:2206.09462`, revised Aug 2023; `fastkm20230824.tex`).

## Main declarations

- `Papers.arxiv_2206_09462.discreteEnergy_add_diff_eq`: exact discrete energy identity.
- `Papers.arxiv_2206_09462.discreteEnergy_sub_le`: repaired discrete energy descent inequality.
- `Papers.arxiv_2206_09462.not_discreteEnergy_sub_le_printed_omega3`,
  `Papers.arxiv_2206_09462.not_discreteEnergy_sub_le_printed_omega3_at_step_bound`,
  `Papers.arxiv_2206_09462.not_discreteEnergy_sub_le_printed_diff_coeff`: counterexamples on `ℝ`
  with `T = 0` (`θ = 1 / 2`) witnessing the printed `\omega_3` and `(α - 2) / (α - 1)`
  discrepancies in `\label{dec:inq}`.
- `Papers.arxiv_2206_09462.discreteEnergy_eq_sum_squares`,
  `Papers.arxiv_2206_09462.mul_norm_sub_sq_le_discreteEnergy`,
  `Papers.arxiv_2206_09462.discreteEnergy_nonneg`: sum-of-squares identity,
  coercive anchor lower bound, and nonnegativity.
- `Papers.arxiv_2206_09462.lambdaLower_pos`,
  `Papers.arxiv_2206_09462.lambdaLower_lt_lambdaUpper`,
  `Papers.arxiv_2206_09462.lambdaUpper_le_three_fourth`,
  `Papers.arxiv_2206_09462.lambdaUpper_lt_sub_one`,
  `Papers.arxiv_2206_09462.omega2_sq_sub_mul_omega1_omega4_neg`,
  `Papers.arxiv_2206_09462.exists_nat_truncQuad_nonpos`: feasible parameter interval and eventual
  nonpositivity of `truncQuad`.

## Source correspondence

- `\label{dec:pre}`: `discreteEnergy_add_diff_eq`.
- `\label{lem:dec:dif}`, `\label{dec:inq}`: `discreteEnergy_sub_le` (repaired), together with
  counterexamples `not_discreteEnergy_sub_le_printed_omega3`,
  `not_discreteEnergy_sub_le_printed_omega3_at_step_bound`, and
  `not_discreteEnergy_sub_le_printed_diff_coeff`.
- `\label{lem:dec:bnd}`, `\label{dec:eq}`: `discreteEnergy_eq_sum_squares`,
  `mul_norm_sub_sq_le_discreteEnergy`, `discreteEnergy_nonneg`.
- `\label{lem:trunc}`, `\label{trunc:Rk}`: `lambdaLower_pos`,
  `lambdaLower_lt_lambdaUpper`, `lambdaUpper_le_three_fourth`, `lambdaUpper_lt_sub_one`,
  `omega2_sq_sub_mul_omega1_omega4_neg`, `exists_nat_truncQuad_nonpos`.

## Formalization notes

1. In `\label{dec:const}` (printed expression `omega3Printed`), the factor `\lambda` is omitted
   in the final summand `2(2 - \alpha)\lambda(\alpha - 1)` of `\omega_3`.
2. In `\label{dec:inq}`, the printed coefficient of
   `(\alpha - 2)(s - 1 / \theta) s k^2 \|(\mathrm{Id} - T)(x_k) - (\mathrm{Id} - T)(x_{k-1})\|^2`
   is `1 / (\alpha - 1)` instead of `1 / (2(\alpha - 1))`, making the printed inequality
   stronger than the derivation yields (since `s ≤ 1 / \theta`). Counterexamples on `ℝ` with
   `T = 0` show that each printed discrepancy independently invalidates `\label{dec:inq}`;
   `discreteEnergy_sub_le` uses both repaired terms (`omega3` and `1 / (2(\alpha - 1))`).
-/

public section

namespace Papers.arxiv_2206_09462

open scoped InnerProductSpace

/-! ### Private Algebraic Helpers -/

section Helpers

private lemma norm_smul3_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b c : ℝ) (u v w : H) :
    ‖a • u + b • v + c • w‖ ^ 2 =
      a ^ 2 * ‖u‖ ^ 2 + b ^ 2 * ‖v‖ ^ 2 + c ^ 2 * ‖w‖ ^ 2 +
        2 * a * b * ⟪u, v⟫_ℝ + 2 * a * c * ⟪u, w⟫_ℝ + 2 * b * c * ⟪v, w⟫_ℝ := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm v u, real_inner_comm w u, real_inner_comm w v]
  ring

private lemma norm_smul4_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b c d : ℝ) (v₁ v₂ v₃ v₄ : H) :
    ‖a • v₁ + b • v₂ + c • v₃ + d • v₄‖ ^ 2 =
      a ^ 2 * ‖v₁‖ ^ 2 + b ^ 2 * ‖v₂‖ ^ 2 + c ^ 2 * ‖v₃‖ ^ 2 + d ^ 2 * ‖v₄‖ ^ 2 +
        2 * a * b * ⟪v₁, v₂⟫_ℝ + 2 * a * c * ⟪v₁, v₃⟫_ℝ + 2 * a * d * ⟪v₁, v₄⟫_ℝ +
        2 * b * c * ⟪v₂, v₃⟫_ℝ + 2 * b * d * ⟪v₂, v₄⟫_ℝ + 2 * c * d * ⟪v₃, v₄⟫_ℝ := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm v₂ v₁, real_inner_comm v₃ v₁, real_inner_comm v₄ v₁,
    real_inner_comm v₃ v₂, real_inner_comm v₄ v₂, real_inner_comm v₄ v₃]
  ring

private lemma inner_sub_right_sub_self_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a b : H) :
    2 * ⟪a, a - b⟫_ℝ = ‖a‖ ^ 2 + ‖a - b‖ ^ 2 - ‖b‖ ^ 2 := by
  have h := norm_sub_sq_real a b
  rw [inner_sub_right, real_inner_self_eq_norm_sq]
  linarith

end Helpers

/-! ### Lemma 3.1(i): Discrete Energy Identity and Descent Inequality -/

section LyapunovDescent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact discrete Lyapunov energy difference identity for `k ≥ 1` and
`α > 2`. -/
theorem discreteEnergy_add_diff_eq (T : H → H) (α s lam : ℝ) (x₀ x₁ xStar : H)
    {k : ℕ} (hα : 2 < α) (hk : 1 ≤ k) :
    (discreteEnergy T α s lam xStar (fastKM T α s x₀ x₁) (k + 1) +
        (α - 2) * α / (4 * (α - 1)) * s ^ 2 * ((k : ℝ) + 1) *
          ‖fastKM T α s x₀ x₁ k - T (fastKM T α s x₀ x₁ k)‖ ^ 2) -
      (discreteEnergy T α s lam xStar (fastKM T α s x₀ x₁) k +
        (α - 2) * α / (4 * (α - 1)) * s ^ 2 * (k : ℝ) *
          ‖fastKM T α s x₀ x₁ (k - 1) - T (fastKM T α s x₀ x₁ (k - 1))‖ ^ 2) =
      2 * (2 - α) * lam * s *
          ⟪fastKM T α s x₀ x₁ (k + 1) - xStar,
            fastKM T α s x₀ x₁ k - T (fastKM T α s x₀ x₁ k)⟫_ℝ +
        2 * (lam + 1 - α) * (2 * (k : ℝ) + α + 1) *
          ‖fastKM T α s x₀ x₁ (k + 1) - fastKM T α s x₀ x₁ k‖ ^ 2 +
        (2 - α) / (4 * (α - 1)) * s ^ 2 *
          (2 * (3 * α - 2) * (k : ℝ) + 2 * α ^ 2 + α - 2) *
          ‖fastKM T α s x₀ x₁ k - T (fastKM T α s x₀ x₁ k)‖ ^ 2 +
        (4 * (α - 1) * (lam + 1 - α) + α * (2 - α)) / (α - 1) * s * (k : ℝ) *
          ⟪fastKM T α s x₀ x₁ (k + 1) - fastKM T α s x₀ x₁ k,
            fastKM T α s x₀ x₁ k - T (fastKM T α s x₀ x₁ k)⟫_ℝ +
        (2 * α * (α - 1) * (lam + 1 - α) + α - 2 * (α - 1) ^ 2) / (α - 1) * s *
          ⟪fastKM T α s x₀ x₁ (k + 1) - fastKM T α s x₀ x₁ k,
            fastKM T α s x₀ x₁ k - T (fastKM T α s x₀ x₁ k)⟫_ℝ +
        (2 - α) / (α - 1) * s * ((k : ℝ) + α) * (k : ℝ) *
          ⟪fastKM T α s x₀ x₁ (k + 1) - fastKM T α s x₀ x₁ k,
            (fastKM T α s x₀ x₁ k - T (fastKM T α s x₀ x₁ k)) -
              (fastKM T α s x₀ x₁ (k - 1) - T (fastKM T α s x₀ x₁ (k - 1)))⟫_ℝ +
        (2 - α) / (4 * (α - 1)) * s ^ 2 * (k : ℝ) * (2 * (k : ℝ) + α) *
          ‖(fastKM T α s x₀ x₁ k - T (fastKM T α s x₀ x₁ k)) -
            (fastKM T α s x₀ x₁ (k - 1) - T (fastKM T α s x₀ x₁ (k - 1)))‖ ^ 2 := by
  set x : ℕ → H := fastKM T α s x₀ x₁
  have hkα : (k : ℝ) + α ≠ 0 := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hα1 : α - 1 ≠ 0 := by linarith
  have hrec := fastKM_recurrence_eq T α s x₀ x₁ hk hαk
  change (2 * ((k : ℝ) + α)) • (x (k + 1) - x k) =
    (2 * (k : ℝ)) • (x k - x (k - 1)) - (α * s) • (x k - T (x k)) -
      (2 * s * (k : ℝ)) • ((x k - T (x k)) - (x (k - 1) - T (x (k - 1)))) at hrec
  set v₁ : H := x (k + 1) - xStar
  set v₂ : H := x (k + 1) - x k
  set v₃ : H := x k - T (x k)
  set v₄ : H := (x k - T (x k)) - (x (k - 1) - T (x (k - 1)))
  have hxk_xs : x k - xStar = v₁ - v₂ := by
    dsimp only [v₁, v₂]
    abel
  have hrkm1 : x (k - 1) - T (x (k - 1)) = v₃ - v₄ := by
    dsimp only [v₃, v₄]
    abel
  have h2kd : (2 * (k : ℝ)) • (x k - x (k - 1)) =
      (2 * ((k : ℝ) + α)) • v₂ + (α * s) • v₃ + (2 * s * (k : ℝ)) • v₄ := by
    have hrec' : (2 * ((k : ℝ) + α)) • v₂ =
        (2 * (k : ℝ)) • (x k - x (k - 1)) - (α * s) • v₃ - (2 * s * (k : ℝ)) • v₄ := hrec
    rw [hrec']
    abel
  have hsub1 : (k + 1 : ℕ) - 1 = k := Nat.add_sub_cancel k 1
  have hu1 : energyVec T α s lam xStar x (k + 1) =
      (2 * lam) • v₁ + (2 * ((k : ℝ) + 1)) • v₂ +
        ((3 * α - 2) / (2 * (α - 1)) * s * ((k : ℝ) + 1)) • v₃ := by
    rw [energyVec_def, hsub1]
    push_cast
    rfl
  have hu0 : energyVec T α s lam xStar x k =
      (2 * lam) • v₁ + (2 * ((k : ℝ) + α) - 2 * lam) • v₂ +
        (α * s + (3 * α - 2) / (2 * (α - 1)) * s * (k : ℝ)) • v₃ +
        (2 * s * (k : ℝ) - (3 * α - 2) / (2 * (α - 1)) * s * (k : ℝ)) • v₄ := by
    rw [energyVec_def, hxk_xs, hrkm1]
    calc (2 * lam) • (v₁ - v₂) + (2 * (k : ℝ)) • (x k - x (k - 1)) +
          ((3 * α - 2) / (2 * (α - 1)) * s * (k : ℝ)) • (v₃ - v₄)
        = (2 * lam) • (v₁ - v₂) +
            ((2 * ((k : ℝ) + α)) • v₂ + (α * s) • v₃ + (2 * s * (k : ℝ)) • v₄) +
            ((3 * α - 2) / (2 * (α - 1)) * s * (k : ℝ)) • (v₃ - v₄) := by
          rw [h2kd]
      _ = (2 * lam) • v₁ + (2 * ((k : ℝ) + α) - 2 * lam) • v₂ +
            (α * s + (3 * α - 2) / (2 * (α - 1)) * s * (k : ℝ)) • v₃ +
            (2 * s * (k : ℝ) - (3 * α - 2) / (2 * (α - 1)) * s * (k : ℝ)) • v₄ := by
          module
  have hn_xk : ‖x k - xStar‖ ^ 2 =
      ‖v₁‖ ^ 2 - 2 * ⟪v₁, v₂⟫_ℝ + ‖v₂‖ ^ 2 := by
    rw [hxk_xs, norm_sub_sq_real]
  have hn_rk1 : ‖x (k - 1) - T (x (k - 1))‖ ^ 2 =
      ‖v₃‖ ^ 2 - 2 * ⟪v₃, v₄⟫_ℝ + ‖v₄‖ ^ 2 := by
    rw [hrkm1, norm_sub_sq_real]
  have hi_xk_rk1 : ⟪x k - xStar, x (k - 1) - T (x (k - 1))⟫_ℝ =
      ⟪v₁, v₃⟫_ℝ - ⟪v₁, v₄⟫_ℝ - ⟪v₂, v₃⟫_ℝ + ⟪v₂, v₄⟫_ℝ := by
    rw [hxk_xs, hrkm1]
    simp only [inner_sub_left, inner_sub_right]
    ring
  rw [discreteEnergy_def, discreteEnergy_def, hsub1, hu1, hu0, hn_xk, hn_rk1, hi_xk_rk1,
    norm_smul3_sq, norm_smul4_sq]
  push_cast
  change _ =
    2 * (2 - α) * lam * s * ⟪v₁, v₃⟫_ℝ +
      2 * (lam + 1 - α) * (2 * (k : ℝ) + α + 1) * ‖v₂‖ ^ 2 +
      (2 - α) / (4 * (α - 1)) * s ^ 2 *
        (2 * (3 * α - 2) * (k : ℝ) + 2 * α ^ 2 + α - 2) * ‖v₃‖ ^ 2 +
      (4 * (α - 1) * (lam + 1 - α) + α * (2 - α)) / (α - 1) * s * (k : ℝ) * ⟪v₂, v₃⟫_ℝ +
      (2 * α * (α - 1) * (lam + 1 - α) + α - 2 * (α - 1) ^ 2) / (α - 1) * s * ⟪v₂, v₃⟫_ℝ +
      (2 - α) / (α - 1) * s * ((k : ℝ) + α) * (k : ℝ) * ⟪v₂, v₄⟫_ℝ +
      (2 - α) / (4 * (α - 1)) * s ^ 2 * (k : ℝ) * (2 * (k : ℝ) + α) * ‖v₄‖ ^ 2
  field_simp [hα1]
  ring
where
  hαk : (k : ℝ) + α ≠ 0 := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith

/-- Repaired discrete Lyapunov energy descent inequality using the repaired coefficient `omega3`
and repaired final-term denominator
`2 * (α - 1)`. Hypotheses `0 < θ`, `s ≤ 1 / θ`, `0 ≤ lam`, and `Function.IsFixedPt T xStar` are
not needed for this single-step bound and are omitted. -/
theorem discreteEnergy_sub_le {T : H → H} {θ α s lam : ℝ}
    (hT : IsCocoercive (1 / (2 * θ)) (fun x ↦ x - T x))
    (hα : 2 < α) (hs : 0 ≤ s) (hlam : lam ≤ α - 1)
    (x₀ x₁ xStar : H) {k : ℕ} (hk : 1 ≤ k) :
    discreteEnergy T α s lam xStar (fastKM T α s x₀ x₁) (k + 1) -
        discreteEnergy T α s lam xStar (fastKM T α s x₀ x₁) k ≤
      2 * (2 - α) * lam * s *
          ⟪fastKM T α s x₀ x₁ k - xStar,
            fastKM T α s x₀ x₁ k - T (fastKM T α s x₀ x₁ k)⟫_ℝ +
        omega1 α lam * (k : ℝ) *
          ‖fastKM T α s x₀ x₁ (k + 1) - fastKM T α s x₀ x₁ k‖ ^ 2 +
        s * (omega2 α lam * (k : ℝ) + omega3 α lam) *
          ⟪fastKM T α s x₀ x₁ (k + 1) - fastKM T α s x₀ x₁ k,
            fastKM T α s x₀ x₁ k - T (fastKM T α s x₀ x₁ k)⟫_ℝ +
        omega4 α * s ^ 2 * (k : ℝ) *
          ‖fastKM T α s x₀ x₁ k - T (fastKM T α s x₀ x₁ k)‖ ^ 2 +
        (α - 2) / (2 * (α - 1)) * (s - 1 / θ) * s * (k : ℝ) ^ 2 *
          ‖(fastKM T α s x₀ x₁ k - T (fastKM T α s x₀ x₁ k)) -
            (fastKM T α s x₀ x₁ (k - 1) - T (fastKM T α s x₀ x₁ (k - 1)))‖ ^ 2 := by
  set x : ℕ → H := fastKM T α s x₀ x₁
  have hα1 : α - 1 ≠ 0 := by linarith
  have hkα : (k : ℝ) + α ≠ 0 := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hpre := discreteEnergy_add_diff_eq T α s lam x₀ x₁ xStar hα hk
  set r : ℕ → H := fun n ↦ x n - T (x n)
  have hrec := fastKM_recurrence_eq T α s x₀ x₁ hk hkα
  change (2 * ((k : ℝ) + α)) • (x (k + 1) - x k) =
    (2 * (k : ℝ)) • (x k - x (k - 1)) - (α * s) • r k -
      (2 * s * (k : ℝ)) • (r k - r (k - 1)) at hrec
  have hrec_inner :
      (2 * ((k : ℝ) + α)) * ⟪x (k + 1) - x k, r k - r (k - 1)⟫_ℝ =
        (2 * (k : ℝ)) * ⟪x k - x (k - 1), r k - r (k - 1)⟫_ℝ -
          (α * s) * ⟪r k, r k - r (k - 1)⟫_ℝ -
          (2 * s * (k : ℝ)) * ‖r k - r (k - 1)‖ ^ 2 := by
    calc (2 * ((k : ℝ) + α)) * ⟪x (k + 1) - x k, r k - r (k - 1)⟫_ℝ
        = ⟪(2 * ((k : ℝ) + α)) • (x (k + 1) - x k), r k - r (k - 1)⟫_ℝ := by
            rw [real_inner_smul_left]
      _ = ⟪(2 * (k : ℝ)) • (x k - x (k - 1)) - (α * s) • r k -
            (2 * s * (k : ℝ)) • (r k - r (k - 1)), r k - r (k - 1)⟫_ℝ := by rw [hrec]
      _ = (2 * (k : ℝ)) * ⟪x k - x (k - 1), r k - r (k - 1)⟫_ℝ -
            (α * s) * ⟪r k, r k - r (k - 1)⟫_ℝ -
            (2 * s * (k : ℝ)) * ‖r k - r (k - 1)‖ ^ 2 := by
            rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
              real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hcoco : (1 / (2 * θ)) * ‖r k - r (k - 1)‖ ^ 2 ≤
      ⟪x k - x (k - 1), r k - r (k - 1)⟫_ℝ := by
    have hc := hT (x k) (x (k - 1))
    rwa [real_inner_comm] at hc
  have hcoco_scaled : (1 / θ) * s * (k : ℝ) ^ 2 * ‖r k - r (k - 1)‖ ^ 2 ≤
      2 * s * (k : ℝ) ^ 2 * ⟪x k - x (k - 1), r k - r (k - 1)⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left hcoco (by positivity : 0 ≤ 2 * s * (k : ℝ) ^ 2)
    have hlhs : 2 * s * (k : ℝ) ^ 2 * (1 / (2 * θ) * ‖r k - r (k - 1)‖ ^ 2) =
        1 / θ * s * (k : ℝ) ^ 2 * ‖r k - r (k - 1)‖ ^ 2 := by
      ring
    linarith
  have hr_id : 2 * ⟪r k, r k - r (k - 1)⟫_ℝ =
      ‖r k‖ ^ 2 + ‖r k - r (k - 1)‖ ^ 2 - ‖r (k - 1)‖ ^ 2 :=
    inner_sub_right_sub_self_sq (r k) (r (k - 1))
  have hcross_bound :
      -2 * s * (k : ℝ) * ((k : ℝ) + α) * ⟪x (k + 1) - x k, r k - r (k - 1)⟫_ℝ ≤
        ((2 * s - 1 / θ) * s * (k : ℝ) ^ 2 + 1 / 2 * α * s ^ 2 * (k : ℝ)) *
          ‖r k - r (k - 1)‖ ^ 2 +
          1 / 2 * α * s ^ 2 * ((k : ℝ) + 1) * ‖r k‖ ^ 2 -
          1 / 2 * α * s ^ 2 * (k : ℝ) * ‖r (k - 1)‖ ^ 2 := by
    have hmul_rec :
        -2 * s * (k : ℝ) * ((k : ℝ) + α) * ⟪x (k + 1) - x k, r k - r (k - 1)⟫_ℝ =
          -(2 * s * (k : ℝ) ^ 2 * ⟪x k - x (k - 1), r k - r (k - 1)⟫_ℝ) +
            1 / 2 * α * s ^ 2 * (k : ℝ) * (2 * ⟪r k, r k - r (k - 1)⟫_ℝ) +
            2 * s ^ 2 * (k : ℝ) ^ 2 * ‖r k - r (k - 1)‖ ^ 2 := by
      have h1 := congrArg (fun z : ℝ ↦ -(s * (k : ℝ)) * z) hrec_inner
      linarith
    have hrk_nonneg : 0 ≤ 1 / 2 * α * s ^ 2 * ‖r k‖ ^ 2 := by positivity
    rw [hmul_rec, hr_id]
    linarith
  have hcross_scaled :
      (2 - α) / (α - 1) * s * ((k : ℝ) + α) * (k : ℝ) * ⟪x (k + 1) - x k, r k - r (k - 1)⟫_ℝ ≤
        (α - 2) / (2 * (α - 1)) *
          (((2 * s - 1 / θ) * s * (k : ℝ) ^ 2 + 1 / 2 * α * s ^ 2 * (k : ℝ)) *
            ‖r k - r (k - 1)‖ ^ 2 +
            1 / 2 * α * s ^ 2 * ((k : ℝ) + 1) * ‖r k‖ ^ 2 -
            1 / 2 * α * s ^ 2 * (k : ℝ) * ‖r (k - 1)‖ ^ 2) := by
    have hpos : 0 ≤ (α - 2) / (2 * (α - 1)) := by
      apply div_nonneg <;> linarith
    have hlhs :
        (2 - α) / (α - 1) * s * ((k : ℝ) + α) * (k : ℝ) * ⟪x (k + 1) - x k, r k - r (k - 1)⟫_ℝ =
          (α - 2) / (2 * (α - 1)) *
            (-2 * s * (k : ℝ) * ((k : ℝ) + α) * ⟪x (k + 1) - x k, r k - r (k - 1)⟫_ℝ) := by
      field_simp [hα1]
      ring
    rw [hlhs]
    exact mul_le_mul_of_nonneg_left hcross_bound hpos
  have hdrop1 : 2 * (lam + 1 - α) * (α + 1) * ‖x (k + 1) - x k‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  have hdrop2 : (2 - α) * (2 * α ^ 2 + α - 2) / (4 * (α - 1)) * s ^ 2 * ‖r k‖ ^ 2 ≤ 0 := by
    have hpoly : 0 < 2 * α ^ 2 + α - 2 := by nlinarith
    have hnum : (2 - α) * (2 * α ^ 2 + α - 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hpoly.le
    have hfrac : (2 - α) * (2 * α ^ 2 + α - 2) / (4 * (α - 1)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnum (by linarith)
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hfrac (sq_nonneg s))
      (sq_nonneg _)
  have hsplit : ⟪x (k + 1) - xStar, r k⟫_ℝ =
      ⟪x (k + 1) - x k, r k⟫_ℝ + ⟪x k - xStar, r k⟫_ℝ := by
    rw [← inner_add_left]
    congr 1
    abel
  rw [omega1_def, omega2_def, omega3_def, omega4_def]
  have hcombine :
      discreteEnergy T α s lam xStar x (k + 1) - discreteEnergy T α s lam xStar x k -
        (2 * (2 - α) * lam * s * ⟪x k - xStar, r k⟫_ℝ +
          4 * (lam + 1 - α) * (k : ℝ) * ‖x (k + 1) - x k‖ ^ 2 +
          s * ((4 * (α - 1) * (lam + 1 - α) + α * (2 - α)) / (α - 1) * (k : ℝ) +
            (2 * α * (α - 1) * (lam + 1 - α) + α - 2 * (α - 1) ^ 2 +
              2 * (2 - α) * lam * (α - 1)) / (α - 1)) * ⟪x (k + 1) - x k, r k⟫_ℝ +
          (2 - α) * (3 * α - 2) / (2 * (α - 1)) * s ^ 2 * (k : ℝ) * ‖r k‖ ^ 2 +
          (α - 2) / (2 * (α - 1)) * (s - 1 / θ) * s * (k : ℝ) ^ 2 * ‖r k - r (k - 1)‖ ^ 2) =
        ((2 - α) / (α - 1) * s * ((k : ℝ) + α) * (k : ℝ) * ⟪x (k + 1) - x k, r k - r (k - 1)⟫_ℝ -
          (α - 2) / (2 * (α - 1)) *
            (((2 * s - 1 / θ) * s * (k : ℝ) ^ 2 + 1 / 2 * α * s ^ 2 * (k : ℝ)) *
              ‖r k - r (k - 1)‖ ^ 2 +
              1 / 2 * α * s ^ 2 * ((k : ℝ) + 1) * ‖r k‖ ^ 2 -
              1 / 2 * α * s ^ 2 * (k : ℝ) * ‖r (k - 1)‖ ^ 2)) +
          2 * (lam + 1 - α) * (α + 1) * ‖x (k + 1) - x k‖ ^ 2 +
          (2 - α) * (2 * α ^ 2 + α - 2) / (4 * (α - 1)) * s ^ 2 * ‖r k‖ ^ 2 := by
    have hpre' :
        discreteEnergy T α s lam xStar x (k + 1) - discreteEnergy T α s lam xStar x k =
          2 * (2 - α) * lam * s * (⟪x (k + 1) - x k, r k⟫_ℝ + ⟪x k - xStar, r k⟫_ℝ) +
            2 * (lam + 1 - α) * (2 * (k : ℝ) + α + 1) * ‖x (k + 1) - x k‖ ^ 2 +
            (2 - α) / (4 * (α - 1)) * s ^ 2 *
              (2 * (3 * α - 2) * (k : ℝ) + 2 * α ^ 2 + α - 2) * ‖r k‖ ^ 2 +
            (4 * (α - 1) * (lam + 1 - α) + α * (2 - α)) / (α - 1) * s * (k : ℝ) *
              ⟪x (k + 1) - x k, r k⟫_ℝ +
            (2 * α * (α - 1) * (lam + 1 - α) + α - 2 * (α - 1) ^ 2) / (α - 1) * s *
              ⟪x (k + 1) - x k, r k⟫_ℝ +
            (2 - α) / (α - 1) * s * ((k : ℝ) + α) * (k : ℝ) *
              ⟪x (k + 1) - x k, r k - r (k - 1)⟫_ℝ +
            (2 - α) / (4 * (α - 1)) * s ^ 2 * (k : ℝ) * (2 * (k : ℝ) + α) *
              ‖r k - r (k - 1)‖ ^ 2 -
            (α - 2) * α / (4 * (α - 1)) * s ^ 2 * ((k : ℝ) + 1) * ‖r k‖ ^ 2 +
            (α - 2) * α / (4 * (α - 1)) * s ^ 2 * (k : ℝ) * ‖r (k - 1)‖ ^ 2 := by
      rw [← hsplit]
      linarith [hpre]
    rw [hpre']
    field_simp [hα1]
    ring
  linarith

end LyapunovDescent

/-! ### Printed-Statement Counterexamples for `\label{dec:inq}` -/

section Counterexamples

private lemma isAveraged_half_const_zero :
    IsAveraged (1 / 2 : ℝ) (0 : ℝ → ℝ) := by
  refine ⟨by norm_num, fun x ↦ -x, lipschitzWith_one_neg_id, fun x ↦ ?_⟩
  simp only [Pi.zero_apply, smul_eq_mul]
  ring

private lemma isCocoercive_one_id :
    IsCocoercive (1 / (2 * (1 / 2 : ℝ))) (fun x : ℝ ↦ x - (0 : ℝ → ℝ) x) := by
  intro x y
  simp only [Pi.zero_apply, sub_zero, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  norm_num

private lemma printed_ineq_neg5_aux {w3 c : ℝ}
    (hlt : -83 / 16 - 3 / 8 * w3 - 36 * c < -29 / 2) :
    ¬ (discreteEnergy (0 : ℝ → ℝ) 3 1 2 0 (fastKM (0 : ℝ → ℝ) 3 1 (-5) 1) 2 -
          discreteEnergy (0 : ℝ → ℝ) 3 1 2 0 (fastKM (0 : ℝ → ℝ) 3 1 (-5) 1) 1 ≤
        2 * (2 - 3) * 2 * 1 *
          ⟪fastKM (0 : ℝ → ℝ) 3 1 (-5) 1 1 - 0,
            fastKM (0 : ℝ → ℝ) 3 1 (-5) 1 1 - (0 : ℝ → ℝ) (fastKM (0 : ℝ → ℝ) 3 1 (-5) 1 1)⟫_ℝ +
          omega1 3 2 * ((1 : ℕ) : ℝ) *
            ‖fastKM (0 : ℝ → ℝ) 3 1 (-5) 1 (1 + 1) - fastKM (0 : ℝ → ℝ) 3 1 (-5) 1 1‖ ^ 2 +
          1 * (omega2 3 2 * ((1 : ℕ) : ℝ) + w3) *
            ⟪fastKM (0 : ℝ → ℝ) 3 1 (-5) 1 (1 + 1) - fastKM (0 : ℝ → ℝ) 3 1 (-5) 1 1,
              fastKM (0 : ℝ → ℝ) 3 1 (-5) 1 1 - (0 : ℝ → ℝ) (fastKM (0 : ℝ → ℝ) 3 1 (-5) 1 1)⟫_ℝ +
          omega4 3 * 1 ^ 2 * ((1 : ℕ) : ℝ) *
            ‖fastKM (0 : ℝ → ℝ) 3 1 (-5) 1 1 - (0 : ℝ → ℝ) (fastKM (0 : ℝ → ℝ) 3 1 (-5) 1 1)‖ ^ 2 +
          c * (1 - 1 / (1 / 2 : ℝ)) * 1 * ((1 : ℕ) : ℝ) ^ 2 *
            ‖(fastKM (0 : ℝ → ℝ) 3 1 (-5) 1 1 - (0 : ℝ → ℝ) (fastKM (0 : ℝ → ℝ) 3 1 (-5) 1 1)) -
              (fastKM (0 : ℝ → ℝ) 3 1 (-5) 1 (1 - 1) -
                (0 : ℝ → ℝ) (fastKM (0 : ℝ → ℝ) 3 1 (-5) 1 (1 - 1)))‖ ^ 2) := by
  have hx2 : fastKM (0 : ℝ → ℝ) 3 1 (-5) 1 2 = 5 / 8 := by
    rw [fastKM_succ_succ, fastKM_zero, fastKM_one]
    simp only [Pi.zero_apply, smul_eq_mul]
    norm_num
  have hlhs :
      discreteEnergy (0 : ℝ → ℝ) 3 1 2 0 (fastKM (0 : ℝ → ℝ) 3 1 (-5) 1) 2 -
        discreteEnergy (0 : ℝ → ℝ) 3 1 2 0 (fastKM (0 : ℝ → ℝ) 3 1 (-5) 1) 1 = -29 / 2 := by
    simp only [discreteEnergy_def, energyVec_def, Pi.zero_apply, sub_zero, RCLike.inner_apply,
      conj_trivial, Real.norm_eq_abs, sq_abs, smul_eq_mul, Nat.cast_one, Nat.reduceSub,
      fastKM_zero, fastKM_one, hx2]
    norm_num
  have hrhs :
      2 * (2 - 3) * 2 * 1 *
          ⟪fastKM (0 : ℝ → ℝ) 3 1 (-5) 1 1 - 0,
            fastKM (0 : ℝ → ℝ) 3 1 (-5) 1 1 - (0 : ℝ → ℝ) (fastKM (0 : ℝ → ℝ) 3 1 (-5) 1 1)⟫_ℝ +
          omega1 3 2 * ((1 : ℕ) : ℝ) *
            ‖fastKM (0 : ℝ → ℝ) 3 1 (-5) 1 (1 + 1) - fastKM (0 : ℝ → ℝ) 3 1 (-5) 1 1‖ ^ 2 +
          1 * (omega2 3 2 * ((1 : ℕ) : ℝ) + w3) *
            ⟪fastKM (0 : ℝ → ℝ) 3 1 (-5) 1 (1 + 1) - fastKM (0 : ℝ → ℝ) 3 1 (-5) 1 1,
              fastKM (0 : ℝ → ℝ) 3 1 (-5) 1 1 - (0 : ℝ → ℝ) (fastKM (0 : ℝ → ℝ) 3 1 (-5) 1 1)⟫_ℝ +
          omega4 3 * 1 ^ 2 * ((1 : ℕ) : ℝ) *
            ‖fastKM (0 : ℝ → ℝ) 3 1 (-5) 1 1 - (0 : ℝ → ℝ) (fastKM (0 : ℝ → ℝ) 3 1 (-5) 1 1)‖ ^ 2 +
          c * (1 - 1 / (1 / 2 : ℝ)) * 1 * ((1 : ℕ) : ℝ) ^ 2 *
            ‖(fastKM (0 : ℝ → ℝ) 3 1 (-5) 1 1 - (0 : ℝ → ℝ) (fastKM (0 : ℝ → ℝ) 3 1 (-5) 1 1)) -
              (fastKM (0 : ℝ → ℝ) 3 1 (-5) 1 (1 - 1) -
                (0 : ℝ → ℝ) (fastKM (0 : ℝ → ℝ) 3 1 (-5) 1 (1 - 1)))‖ ^ 2 =
        -83 / 16 - 3 / 8 * w3 - 36 * c := by
    simp only [omega1_def, omega2_def, omega4_def, Pi.zero_apply, sub_zero, RCLike.inner_apply,
      conj_trivial, Real.norm_eq_abs, sq_abs, Nat.cast_one, Nat.reduceAdd, Nat.reduceSub,
      fastKM_zero, fastKM_one, hx2]
    norm_num
    ring
  linarith

/-- Counterexample on `ℝ` (`T = 0`, `θ = 1 / 2`, `α = 3`, `s = 1`, `lam = 2`, `xStar = 0`,
`x₀ = -5`, `x₁ = 1`, `k = 1`) showing that the printed inequality `\label{dec:inq}` with
`omega3Printed` and `(α - 2) / (α - 1)` strictly fails (`-29 / 2 > -43 / 2`). -/
theorem not_discreteEnergy_sub_le_printed_omega3 :
    ∃ (T : ℝ → ℝ) (θ α s lam xStar x₀ x₁ : ℝ) (k : ℕ),
      θ ∈ Set.Ioc 0 1 ∧ IsAveraged θ T ∧ IsCocoercive (1 / (2 * θ)) (fun y ↦ y - T y) ∧
      2 < α ∧ 0 < s ∧ s ≤ 1 / θ ∧ 0 ≤ lam ∧ lam ≤ α - 1 ∧
      Function.IsFixedPt T xStar ∧ 1 ≤ k ∧
      ¬ (discreteEnergy T α s lam xStar (fastKM T α s x₀ x₁) (k + 1) -
          discreteEnergy T α s lam xStar (fastKM T α s x₀ x₁) k ≤
        2 * (2 - α) * lam * s *
          ⟪fastKM T α s x₀ x₁ k - xStar, fastKM T α s x₀ x₁ k - T (fastKM T α s x₀ x₁ k)⟫_ℝ +
          omega1 α lam * (k : ℝ) *
            ‖fastKM T α s x₀ x₁ (k + 1) - fastKM T α s x₀ x₁ k‖ ^ 2 +
          s * (omega2 α lam * (k : ℝ) + omega3Printed α lam) *
            ⟪fastKM T α s x₀ x₁ (k + 1) - fastKM T α s x₀ x₁ k,
              fastKM T α s x₀ x₁ k - T (fastKM T α s x₀ x₁ k)⟫_ℝ +
          omega4 α * s ^ 2 * (k : ℝ) *
            ‖fastKM T α s x₀ x₁ k - T (fastKM T α s x₀ x₁ k)‖ ^ 2 +
          (α - 2) / (α - 1) * (s - 1 / θ) * s * (k : ℝ) ^ 2 *
            ‖(fastKM T α s x₀ x₁ k - T (fastKM T α s x₀ x₁ k)) -
              (fastKM T α s x₀ x₁ (k - 1) - T (fastKM T α s x₀ x₁ (k - 1)))‖ ^ 2) :=
  ⟨0, 1 / 2, 3, 1, 2, 0, -5, 1, 1, ⟨by norm_num, by norm_num⟩, isAveraged_half_const_zero,
    isCocoercive_one_id, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, rfl,
    le_rfl, printed_ineq_neg5_aux (by simp only [omega3Printed_def]; norm_num)⟩

/-- Sharp counterexample on `ℝ` at the maximal step size `s = 1 / θ = 2` (`T = 0`, `θ = 1 / 2`,
`α = 3`, `s = 2`, `lam = 2`, `xStar = 0`, `x₀ = -8`, `x₁ = 1`, `k = 1`), where the
`(s - 1 / θ)` term vanishes identically, isolating the printed `\omega_3` discrepancy
(`22 > 21`). -/
theorem not_discreteEnergy_sub_le_printed_omega3_at_step_bound :
    ∃ (T : ℝ → ℝ) (θ α s lam xStar x₀ x₁ : ℝ) (k : ℕ),
      θ ∈ Set.Ioc 0 1 ∧ IsAveraged θ T ∧ IsCocoercive (1 / (2 * θ)) (fun y ↦ y - T y) ∧
      2 < α ∧ 0 < s ∧ s = 1 / θ ∧ 0 ≤ lam ∧ lam ≤ α - 1 ∧
      Function.IsFixedPt T xStar ∧ 1 ≤ k ∧
      ¬ (discreteEnergy T α s lam xStar (fastKM T α s x₀ x₁) (k + 1) -
          discreteEnergy T α s lam xStar (fastKM T α s x₀ x₁) k ≤
        2 * (2 - α) * lam * s *
          ⟪fastKM T α s x₀ x₁ k - xStar, fastKM T α s x₀ x₁ k - T (fastKM T α s x₀ x₁ k)⟫_ℝ +
          omega1 α lam * (k : ℝ) *
            ‖fastKM T α s x₀ x₁ (k + 1) - fastKM T α s x₀ x₁ k‖ ^ 2 +
          s * (omega2 α lam * (k : ℝ) + omega3Printed α lam) *
            ⟪fastKM T α s x₀ x₁ (k + 1) - fastKM T α s x₀ x₁ k,
              fastKM T α s x₀ x₁ k - T (fastKM T α s x₀ x₁ k)⟫_ℝ +
          omega4 α * s ^ 2 * (k : ℝ) *
            ‖fastKM T α s x₀ x₁ k - T (fastKM T α s x₀ x₁ k)‖ ^ 2 +
          (α - 2) / (α - 1) * (s - 1 / θ) * s * (k : ℝ) ^ 2 *
            ‖(fastKM T α s x₀ x₁ k - T (fastKM T α s x₀ x₁ k)) -
              (fastKM T α s x₀ x₁ (k - 1) - T (fastKM T α s x₀ x₁ (k - 1)))‖ ^ 2) := by
  refine ⟨0, 1 / 2, 3, 2, 2, 0, -8, 1, 1, ⟨by norm_num, by norm_num⟩, isAveraged_half_const_zero,
    isCocoercive_one_id, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, rfl,
    le_rfl, ?_⟩
  have hx2 : fastKM (0 : ℝ → ℝ) 3 2 (-8) 1 2 = -2 := by
    rw [fastKM_succ_succ, fastKM_zero, fastKM_one]
    simp only [Pi.zero_apply, smul_eq_mul]
    norm_num
  simp only [discreteEnergy_def, energyVec_def, omega1_def, omega2_def, omega3Printed_def,
    omega4_def, Pi.zero_apply, sub_zero, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs,
    sq_abs, smul_eq_mul, Nat.cast_one, Nat.reduceAdd, Nat.reduceSub, fastKM_zero, fastKM_one, hx2]
  norm_num

/-- Counterexample on `ℝ` (`T = 0`, `θ = 1 / 2`, `α = 3`, `s = 1`, `lam = 2`, `xStar = 0`,
`x₀ = -5`, `x₁ = 1`, `k = 1`) showing that even with the repaired `omega3`, the printed
`(α - 2) / (α - 1)` coefficient in the last term of `\label{dec:inq}` fails
(`-29 / 2 > -83 / 4`). -/
theorem not_discreteEnergy_sub_le_printed_diff_coeff :
    ∃ (T : ℝ → ℝ) (θ α s lam xStar x₀ x₁ : ℝ) (k : ℕ),
      θ ∈ Set.Ioc 0 1 ∧ IsAveraged θ T ∧ IsCocoercive (1 / (2 * θ)) (fun y ↦ y - T y) ∧
      2 < α ∧ 0 < s ∧ s ≤ 1 / θ ∧ 0 ≤ lam ∧ lam ≤ α - 1 ∧
      Function.IsFixedPt T xStar ∧ 1 ≤ k ∧
      ¬ (discreteEnergy T α s lam xStar (fastKM T α s x₀ x₁) (k + 1) -
          discreteEnergy T α s lam xStar (fastKM T α s x₀ x₁) k ≤
        2 * (2 - α) * lam * s *
          ⟪fastKM T α s x₀ x₁ k - xStar, fastKM T α s x₀ x₁ k - T (fastKM T α s x₀ x₁ k)⟫_ℝ +
          omega1 α lam * (k : ℝ) *
            ‖fastKM T α s x₀ x₁ (k + 1) - fastKM T α s x₀ x₁ k‖ ^ 2 +
          s * (omega2 α lam * (k : ℝ) + omega3 α lam) *
            ⟪fastKM T α s x₀ x₁ (k + 1) - fastKM T α s x₀ x₁ k,
              fastKM T α s x₀ x₁ k - T (fastKM T α s x₀ x₁ k)⟫_ℝ +
          omega4 α * s ^ 2 * (k : ℝ) *
            ‖fastKM T α s x₀ x₁ k - T (fastKM T α s x₀ x₁ k)‖ ^ 2 +
          (α - 2) / (α - 1) * (s - 1 / θ) * s * (k : ℝ) ^ 2 *
            ‖(fastKM T α s x₀ x₁ k - T (fastKM T α s x₀ x₁ k)) -
              (fastKM T α s x₀ x₁ (k - 1) - T (fastKM T α s x₀ x₁ (k - 1)))‖ ^ 2) :=
  ⟨0, 1 / 2, 3, 1, 2, 0, -5, 1, 1, ⟨by norm_num, by norm_num⟩, isAveraged_half_const_zero,
    isCocoercive_one_id, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, rfl,
    le_rfl, printed_ineq_neg5_aux (by simp only [omega3_def]; norm_num)⟩

end Counterexamples

/-! ### Lemma 3.1(ii): Sum-of-Squares Decomposition and Nonnegativity -/

section EnergyLowerBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Sum-of-squares decomposition of the discrete Lyapunov energy for
`α > 2`. -/
theorem discreteEnergy_eq_sum_squares (T : H → H) (α s lam : ℝ) (xStar : H)
    (x : ℕ → H) (k : ℕ) (hα : 2 < α) :
    discreteEnergy T α s lam xStar x k =
      α / (3 * α - 2) * ‖energyVec T α s lam xStar x k‖ ^ 2 +
        (α - 2) / (4 * (3 * α - 2)) *
          ‖(4 * lam) • (x k - xStar) + (2 * (k : ℝ)) • (x k - x (k - 1)) +
            ((3 * α - 2) / (α - 1) * s * (k : ℝ)) • (x (k - 1) - T (x (k - 1)))‖ ^ 2 +
        (α - 2) / (3 * α - 2) * (k : ℝ) ^ 2 * ‖x k - x (k - 1)‖ ^ 2 +
        2 * lam * (α - 1) * (1 - 4 * lam / (3 * α - 2)) * ‖x k - xStar‖ ^ 2 := by
  have hα1 : α - 1 ≠ 0 := by linarith
  have h3α : 3 * α - 2 ≠ 0 := by linarith
  rw [discreteEnergy_def, energyVec_def, norm_smul3_sq, norm_smul3_sq]
  field_simp [hα1, h3α]
  ring

/-- Coercive anchor lower bound on `‖x k - xStar‖ ^ 2` from `discreteEnergy` for `α > 2`. -/
theorem mul_norm_sub_sq_le_discreteEnergy (T : H → H) {α s lam : ℝ} (hα : 2 < α)
    (xStar : H) (x : ℕ → H) (k : ℕ) :
    2 * lam * (α - 1) * (1 - 4 * lam / (3 * α - 2)) * ‖x k - xStar‖ ^ 2 ≤
      discreteEnergy T α s lam xStar x k := by
  rw [discreteEnergy_eq_sum_squares T α s lam xStar x k hα]
  have h1 : 0 ≤ α / (3 * α - 2) * ‖energyVec T α s lam xStar x k‖ ^ 2 :=
    mul_nonneg (div_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  have h2 : 0 ≤ (α - 2) / (4 * (3 * α - 2)) *
      ‖(4 * lam) • (x k - xStar) + (2 * (k : ℝ)) • (x k - x (k - 1)) +
        ((3 * α - 2) / (α - 1) * s * (k : ℝ)) • (x (k - 1) - T (x (k - 1)))‖ ^ 2 :=
    mul_nonneg (div_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  have h3 : 0 ≤ (α - 2) / (3 * α - 2) * (k : ℝ) ^ 2 * ‖x k - x (k - 1)‖ ^ 2 :=
    mul_nonneg (mul_nonneg (div_nonneg (by linarith) (by linarith)) (sq_nonneg _)) (sq_nonneg _)
  linarith

/-- Nonnegativity of `discreteEnergy` for `α > 2` and
`0 ≤ lam ≤ 3 * α / 4 - 1 / 2`. -/
theorem discreteEnergy_nonneg (T : H → H) {α s lam : ℝ}
    (hα : 2 < α) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 3 * α / 4 - 1 / 2)
    (xStar : H) (x : ℕ → H) (k : ℕ) :
    0 ≤ discreteEnergy T α s lam xStar x k := by
  have hlb := mul_norm_sub_sq_le_discreteEnergy T (s := s) (lam := lam) hα xStar x k
  have h3α : 0 < 3 * α - 2 := by linarith
  have hfrac : 4 * lam / (3 * α - 2) ≤ 1 := (div_le_one h3α).mpr (by linarith)
  have hnonneg : 0 ≤ 2 * lam * (α - 1) * (1 - 4 * lam / (3 * α - 2)) * ‖x k - xStar‖ ^ 2 :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sub_nonneg.mpr hfrac))
      (sq_nonneg _)
  exact hnonneg.trans hlb

end EnergyLowerBound

/-! ### Lemma 3.2: Feasible Parameter Window and Eventual Nonpositivity of `truncQuad` -/

section TruncationLemma

/-- Strict positivity of the lower feasible parameter bound `lambdaLower α` for `α > 2`. -/
theorem lambdaLower_pos {α : ℝ} (hα : 2 < α) : 0 < lambdaLower α := by
  rw [lambdaLower_def]
  have hrad_nonneg : 0 ≤ (α - 2) * (5 * α - 2) := by nlinarith
  have hsqrt_nonneg : 0 ≤ (α - 2) * Real.sqrt ((α - 2) * (5 * α - 2)) :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hsq_lt : ((α - 2) * Real.sqrt ((α - 2) * (5 * α - 2))) ^ 2 < (4 * (α - 1) ^ 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrad_nonneg]
    have hdiff : (4 * (α - 1) ^ 2) ^ 2 - (α - 2) ^ 2 * ((α - 2) * (5 * α - 2)) =
        11 * (α - 2) ^ 4 + 56 * (α - 2) ^ 3 + 96 * (α - 2) ^ 2 + 64 * (α - 2) + 16 := by
      ring
    have hpos : 0 < 11 * (α - 2) ^ 4 + 56 * (α - 2) ^ 3 + 96 * (α - 2) ^ 2 +
        64 * (α - 2) + 16 := by
      have ht : 0 < α - 2 := by linarith
      positivity
    linarith
  have hlt_sq : (α - 2) * Real.sqrt ((α - 2) * (5 * α - 2)) < 4 * (α - 1) ^ 2 := by
    nlinarith [sq_nonneg (α - 1)]
  have hnum_pos : 0 < α ^ 2 + 4 * (α - 1) ^ 2 -
      (α - 2) * Real.sqrt ((α - 2) * (5 * α - 2)) := by
    nlinarith
  have heq : α ^ 2 / (8 * (α - 1)) + (α - 1) / 2 -
      (α - 2) * Real.sqrt ((α - 2) * (5 * α - 2)) / (8 * (α - 1)) =
      (α ^ 2 + 4 * (α - 1) ^ 2 - (α - 2) * Real.sqrt ((α - 2) * (5 * α - 2))) /
        (8 * (α - 1)) := by
    have hα1 : α - 1 ≠ 0 := by linarith
    field_simp [hα1]
    ring
  rw [heq]
  exact div_pos hnum_pos (by linarith)

/-- Nonemptiness of the feasible parameter interval `lambdaLower α < lambdaUpper α` for
`α > 2`. -/
theorem lambdaLower_lt_lambdaUpper {α : ℝ} (hα : 2 < α) : lambdaLower α < lambdaUpper α := by
  rw [lambdaLower_def, lambdaUpper_def]
  have hrad_pos : 0 < (α - 2) * (5 * α - 2) := by nlinarith
  have hsqrt_pos : 0 < (α - 2) * Real.sqrt ((α - 2) * (5 * α - 2)) :=
    mul_pos (by linarith) (Real.sqrt_pos.mpr hrad_pos)
  have hden_pos : 0 < 8 * (α - 1) := by linarith
  have hterm_pos : 0 < (α - 2) * Real.sqrt ((α - 2) * (5 * α - 2)) / (8 * (α - 1)) :=
    div_pos hsqrt_pos hden_pos
  have hmid_lt : α ^ 2 / (8 * (α - 1)) + (α - 1) / 2 < 3 * α / 4 - 1 / 2 := by
    have hα1 : α - 1 ≠ 0 := by linarith
    have hdiff : (3 * α / 4 - 1 / 2) - (α ^ 2 / (8 * (α - 1)) + (α - 1) / 2) =
        α * (α - 2) / (8 * (α - 1)) := by
      field_simp [hα1]
      ring
    have hpos : 0 < α * (α - 2) / (8 * (α - 1)) :=
      div_pos (mul_pos (by linarith) (by linarith)) hden_pos
    linarith
  refine lt_min (by linarith) (by linarith)

/-- Upper bound `lambdaUpper α ≤ 3 * α / 4 - 1 / 2`. -/
theorem lambdaUpper_le_three_fourth (α : ℝ) : lambdaUpper α ≤ 3 * α / 4 - 1 / 2 := by
  rw [lambdaUpper_def]
  exact min_le_left _ _

/-- Strict upper bound `lambdaUpper α < α - 1` for `α > 2`. -/
theorem lambdaUpper_lt_sub_one {α : ℝ} (hα : 2 < α) : lambdaUpper α < α - 1 := by
  have h1 := lambdaUpper_le_three_fourth α
  linarith

/-- Strict negativity of the quadratic discriminant coefficient
`omega2 α lam ^ 2 - 2 * (5 * α - 2) / (3 * α - 2) * omega1 α lam * omega4 α` on the open
feasible interval `(lambdaLower α, lambdaUpper α)` for `α > 2`. -/
theorem omega2_sq_sub_mul_omega1_omega4_neg {α lam : ℝ} (hα : 2 < α)
    (hlo : lambdaLower α < lam) (hhi : lam < lambdaUpper α) :
    omega2 α lam ^ 2 - 2 * (5 * α - 2) / (3 * α - 2) * omega1 α lam * omega4 α < 0 := by
  have hα1_pos : 0 < α - 1 := by linarith
  have h3α_pos : 0 < 3 * α - 2 := by linarith
  have hrad_nonneg : 0 ≤ (α - 2) * (5 * α - 2) := by nlinarith
  let mid : ℝ := α ^ 2 / (8 * (α - 1)) + (α - 1) / 2
  let rad : ℝ := (α - 2) * Real.sqrt ((α - 2) * (5 * α - 2)) / (8 * (α - 1))
  have hlo' : 0 < lam - (mid - rad) := by
    rw [lambdaLower_def] at hlo
    dsimp only [mid, rad]
    linarith
  have hhi' : lam - (mid + rad) < 0 := by
    have hupper : lambdaUpper α ≤ mid + rad := by
      rw [lambdaUpper_def]
      dsimp only [mid, rad]
      exact min_le_right _ _
    linarith
  have hrad_sq : rad ^ 2 = (α - 2) ^ 3 * (5 * α - 2) / (64 * (α - 1) ^ 2) := by
    dsimp only [rad]
    rw [div_pow, mul_pow, Real.sq_sqrt hrad_nonneg]
    ring
  have h34 : 2 * (5 * α - 2) / (3 * α - 2) * omega1 α lam * omega4 α =
      (5 * α - 2) * (2 - α) / (α - 1) * omega1 α lam := by
    rw [omega4_def]
    calc 2 * (5 * α - 2) / (3 * α - 2) * omega1 α lam *
          ((2 - α) * (3 * α - 2) / (2 * (α - 1)))
        = (2 * (5 * α - 2) / (3 * α - 2) * (3 * α - 2)) *
            ((2 - α) / (2 * (α - 1)) * omega1 α lam) := by ring
      _ = (2 * (5 * α - 2)) * ((2 - α) / (2 * (α - 1)) * omega1 α lam) := by
          rw [div_mul_cancel₀ _ h3α_pos.ne']
      _ = ((5 * α - 2) * (2 - α) * omega1 α lam) * ((2 * 1) / (2 * (α - 1))) := by ring
      _ = ((5 * α - 2) * (2 - α) * omega1 α lam) * (1 / (α - 1)) := by
          rw [mul_div_mul_left 1 (α - 1) two_ne_zero]
      _ = (5 * α - 2) * (2 - α) / (α - 1) * omega1 α lam := by ring
  have hid : omega2 α lam ^ 2 - 2 * (5 * α - 2) / (3 * α - 2) * omega1 α lam * omega4 α =
      16 * (lam - (mid - rad)) * (lam - (mid + rad)) := by
    have hmul : 16 * (lam - (mid - rad)) * (lam - (mid + rad)) =
        16 * ((lam - mid) ^ 2 - rad ^ 2) := by ring
    rw [h34, hmul, hrad_sq, omega1_def, omega2_def]
    dsimp only [mid]
    field_simp [hα1_pos.ne']
    ring
  rw [hid]
  exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) hlo') hhi'

private lemma exists_nat_disc_nonpos {α lam : ℝ} (hα : 2 < α)
    (hlo : lambdaLower α < lam) (hhi : lam < lambdaUpper α) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      (omega2 α lam * (k : ℝ) + omega3 α lam) ^ 2 -
        2 * (5 * α - 2) / (3 * α - 2) * omega1 α lam * omega4 α * (k : ℝ) ^ 2 ≤ 0 := by
  let A : ℝ := omega2 α lam ^ 2 - 2 * (5 * α - 2) / (3 * α - 2) * omega1 α lam * omega4 α
  let B : ℝ := 2 * omega2 α lam * omega3 α lam
  let C : ℝ := omega3 α lam ^ 2
  have hA : A < 0 := omega2_sq_sub_mul_omega1_omega4_neg hα hlo hhi
  obtain ⟨N, hN⟩ := exists_nat_ge ((|B| + C) / (-A) + 1)
  refine ⟨max 1 N, le_max_left 1 N, fun k hk ↦ ?_⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (le_trans (le_max_left 1 N) hk)
  have hkN : (N : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (le_trans (le_max_right 1 N) hk)
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hAk : (|B| + C) ≤ (-A) * (k : ℝ) := by
    have hdiv : (|B| + C) / (-A) ≤ (k : ℝ) := by linarith
    have hmul := (div_le_iff₀ (neg_pos.mpr hA)).mp hdiv
    linarith
  have hAk2 : |B| * (k : ℝ) + C * (k : ℝ) ≤ -(A * (k : ℝ) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right hAk hk_nonneg
    rw [neg_mul] at hmul
    linarith
  have hCk : C ≤ C * (k : ℝ) := by
    have hC0 : 0 ≤ C := sq_nonneg _
    nlinarith
  have hBk : B * (k : ℝ) ≤ |B| * (k : ℝ) :=
    mul_le_mul_of_nonneg_right (le_abs_self B) hk_nonneg
  have hexp : (omega2 α lam * (k : ℝ) + omega3 α lam) ^ 2 -
      2 * (5 * α - 2) / (3 * α - 2) * omega1 α lam * omega4 α * (k : ℝ) ^ 2 =
      A * (k : ℝ) ^ 2 + B * (k : ℝ) + C := by
    dsimp only [A, B, C]
    ring
  rw [hexp]
  linarith

/-- Eventual nonpositivity of the truncated quadratic
form `truncQuad` for `α > 2` and `lambdaLower α < lam < lambdaUpper α`, uniformly in `T`, `x`,
and `s`. -/
theorem exists_nat_truncQuad_nonpos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {α lam : ℝ} (hα : 2 < α) (hlo : lambdaLower α < lam) (hhi : lam < lambdaUpper α) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ (T : H → H) (x : ℕ → H) (s : ℝ), ∀ k ≥ k₀,
      truncQuad T α s lam x k ≤ 0 := by
  obtain ⟨k₀, hk₀, hdisc⟩ := exists_nat_disc_nonpos hα hlo hhi
  refine ⟨k₀, hk₀, fun T x s k hk ↦ ?_⟩
  have h3α_pos : 0 < 3 * α - 2 := by linarith
  have hk1 : 1 ≤ k := le_trans hk₀ hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hw1 : omega1 α lam < 0 :=
    omega1_neg_of_lt (hhi.trans (lambdaUpper_lt_sub_one hα))
  have hfrac_pos : 0 < (5 * α - 2) / (2 * (3 * α - 2)) :=
    div_pos (by linarith) (by linarith)
  have hsqrt_pos : 0 < Real.sqrt ((5 * α - 2) / (2 * (3 * α - 2))) :=
    Real.sqrt_pos.mpr hfrac_pos
  let a : ℝ := Real.sqrt ((5 * α - 2) / (2 * (3 * α - 2))) * omega1 α lam * (k : ℝ)
  let b : ℝ := (omega2 α lam * (k : ℝ) + omega3 α lam) / 2
  let c : ℝ := Real.sqrt ((5 * α - 2) / (2 * (3 * α - 2))) * omega4 α * (k : ℝ)
  have ha : a < 0 := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hsqrt_pos hw1) hk_pos
  have hac : a * c = (5 * α - 2) / (2 * (3 * α - 2)) * omega1 α lam * omega4 α * (k : ℝ) ^ 2 := by
    dsimp only [a, c]
    have hmul :
        (Real.sqrt ((5 * α - 2) / (2 * (3 * α - 2))) * omega1 α lam * (k : ℝ)) *
          (Real.sqrt ((5 * α - 2) / (2 * (3 * α - 2))) * omega4 α * (k : ℝ)) =
          (Real.sqrt ((5 * α - 2) / (2 * (3 * α - 2)))) ^ 2 *
            omega1 α lam * omega4 α * (k : ℝ) ^ 2 := by
      ring
    rw [hmul, Real.sq_sqrt hfrac_pos.le]
  have hb2 : b ^ 2 - a * c =
      1 / 4 * ((omega2 α lam * (k : ℝ) + omega3 α lam) ^ 2 -
        2 * (5 * α - 2) / (3 * α - 2) * omega1 α lam * omega4 α * (k : ℝ) ^ 2) := by
    rw [hac]
    dsimp only [b]
    field_simp
    ring
  have hdisc_le : b ^ 2 - a * c ≤ 0 := by
    rw [hb2]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hdisc k hk)
  have hq := quad_form_nonpos ha hdisc_le (x (k + 1) - x k) (s • (x k - T (x k)))
  have hrew : truncQuad T α s lam x k =
      a * ‖x (k + 1) - x k‖ ^ 2 + 2 * b * ⟪x (k + 1) - x k, s • (x k - T (x k))⟫_ℝ +
        c * ‖s • (x k - T (x k))‖ ^ 2 := by
    rw [truncQuad_def, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    dsimp only [a, b, c]
    ring
  rwa [hrew]

end TruncationLemma

end Papers.arxiv_2206_09462
