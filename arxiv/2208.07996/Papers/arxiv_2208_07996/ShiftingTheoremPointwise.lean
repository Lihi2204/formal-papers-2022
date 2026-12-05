module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Ma, Lexing Ying, "Correcting Convexity
   Bias in Function and Functional Estimate", arXiv:2208.07996 (v2),
   https://arxiv.org/abs/2208.07996. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07996.ShiftingTheoremLead

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Shifting Debiasing Mean Squared Error: Pointwise Second-Moment Bound

This module formalizes the pointwise second-moment bound for the conditional expected shift
$\bar{c}^2$ in terms of the leading quadratic term and five empirical-moment remainder terms
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.expectedShiftC_sq_pointwise_le`:
  pointwise upper bound on $\bar{c}^2$ via `abs_expectedShiftC_add_leading_le`.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{eqn:I_est}` (§6.2.1): `expectedShiftC_sq_pointwise_le`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

/-! ### Section 3b: Pointwise Second-Moment Bound -/

private lemma abs_thirdForm_T0_sum_le {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (T₀ : Fin d → Fin d → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    let CT₀ : ℝ := ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, |T₀ a b c|
    let E1 : ℝ := ((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) *
      ‖sampleAvg x - xStar μ‖
    |(2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n,
        thirdForm T₀ (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ)| ≤
      CT₀ * E1 := by
  intro CT₀ E1
  have hitem : ∀ i : Fin n,
      |thirdForm T₀ (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ)| ≤
        CT₀ * ‖x i - sampleAvg x‖ ^ 2 * ‖sampleAvg x - xStar μ‖ := fun i ↦
    (abs_thirdForm_le_sum_abs_mul_norm T₀ _ _ _).trans_eq (by dsimp [CT₀]; ring)
  have hsum_le : |∑ i : Fin n,
      thirdForm T₀ (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ)| ≤
      CT₀ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) * ‖sampleAvg x - xStar μ‖ := by
    calc |∑ i : Fin n,
            thirdForm T₀ (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ)|
        ≤ ∑ i : Fin n,
            |thirdForm T₀ (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, CT₀ * ‖x i - sampleAvg x‖ ^ 2 * ‖sampleAvg x - xStar μ‖ :=
          Finset.sum_le_sum fun i _ ↦ hitem i
      _ = CT₀ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) * ‖sampleAvg x - xStar μ‖ := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hhalf : (2 * (n : ℝ) ^ 2)⁻¹ ≤ ((n : ℝ) ^ 2)⁻¹ := by
    rw [mul_inv]
    have hnn : (0 : ℝ) ≤ ((n : ℝ) ^ 2)⁻¹ := by positivity
    linarith
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * (n : ℝ) ^ 2)⁻¹)]
  calc (2 * (n : ℝ) ^ 2)⁻¹ * |∑ i : Fin n, _|
      ≤ ((n : ℝ) ^ 2)⁻¹ * |∑ i : Fin n, _| :=
        mul_le_mul_of_nonneg_right hhalf (abs_nonneg _)
    _ ≤ ((n : ℝ) ^ 2)⁻¹ *
        (CT₀ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) * ‖sampleAvg x - xStar μ‖) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = CT₀ * E1 := by dsimp [E1]; ring

private lemma sq_sum_pow_le_mul_sum_two_mul {n : ℕ} (f : Fin n → ℝ) (k : ℕ) :
    (∑ i : Fin n, (f i) ^ k) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (f i) ^ (2 * k) := by
  have hsq := sq_sum_finset_le Finset.univ (fun i : Fin n ↦ (f i) ^ k)
  rw [Finset.card_univ, Fintype.card_fin] at hsq
  refine hsq.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← pow_mul, Nat.mul_comm k 2]

private lemma sq_inv_sq_sum_mul_le {n : ℕ} (hn_pos : (0 : ℝ) < (n : ℝ))
    (f : Fin n → ℝ) (c : ℝ) :
    (((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, (f i) ^ 2) * c) ^ 2 ≤
      ((n : ℝ) ^ 2)⁻¹ * (((n : ℝ)⁻¹ * ∑ i : Fin n, (f i) ^ 4) * c ^ 2) := by
  have hsq' : (∑ i : Fin n, (f i) ^ 2) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (f i) ^ 4 :=
    sq_sum_pow_le_mul_sum_two_mul f 2
  have heq : (((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, (f i) ^ 2) * c) ^ 2 =
      ((n : ℝ) ^ 4)⁻¹ * (∑ i : Fin n, (f i) ^ 2) ^ 2 * c ^ 2 := by ring
  rw [heq]
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsq' (by positivity : 0 ≤ ((n : ℝ) ^ 4)⁻¹)) (sq_nonneg c)
  refine hmul.trans_eq ?_
  field_simp [hn_pos.ne']

private lemma sq_inv_cube_sum_mul_le {n : ℕ} (hn_pos : (0 : ℝ) < (n : ℝ))
    (f : Fin n → ℝ) (k : ℕ) (c : ℝ) :
    (((n : ℝ) ^ 3)⁻¹ * (∑ i : Fin n, (f i) ^ k) * c) ^ 2 ≤
      ((n : ℝ) ^ 4)⁻¹ * (((n : ℝ)⁻¹ * ∑ i : Fin n, (f i) ^ (2 * k)) * c ^ 2) := by
  have hsq' : (∑ i : Fin n, (f i) ^ k) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (f i) ^ (2 * k) :=
    sq_sum_pow_le_mul_sum_two_mul f k
  have heq : (((n : ℝ) ^ 3)⁻¹ * (∑ i : Fin n, (f i) ^ k) * c) ^ 2 =
      ((n : ℝ) ^ 6)⁻¹ * (∑ i : Fin n, (f i) ^ k) ^ 2 * c ^ 2 := by ring
  rw [heq]
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsq' (by positivity : 0 ≤ ((n : ℝ) ^ 6)⁻¹)) (sq_nonneg c)
  refine hmul.trans_eq ?_
  field_simp [hn_pos.ne']

private lemma sq_inv_cube_sum_le {n : ℕ} (hn_pos : (0 : ℝ) < (n : ℝ))
    (f : Fin n → ℝ) (k : ℕ) :
    (((n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n, (f i) ^ k) ^ 2 ≤
      ((n : ℝ) ^ 4)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, (f i) ^ (2 * k)) := by
  have h := sq_inv_cube_sum_mul_le hn_pos f k 1
  rw [mul_one, one_pow, mul_one] at h
  exact h

/-- Pointwise second-moment bound for `expectedShiftC F x` in terms of the leading quadratic
term and the five empirical-moment remainder functions `F1`..`F5`. -/
lemma expectedShiftC_sq_pointwise_le {d n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {C_lead : ℝ} (hC_lead0 : 0 ≤ C_lead)
    (hlead : ∀ m : ℕ, 1 ≤ m → ∀ y : Fin m → EuclideanSpace ℝ (Fin d),
      |expectedShiftC F y +
        (2 * (m : ℝ) ^ 2)⁻¹ *
          ∑ i : Fin m, quadForm (hessianMatrix F (xStar μ)) (y i - sampleAvg y) +
        (2 * (m : ℝ) ^ 2)⁻¹ * ∑ i : Fin m,
          thirdForm (thirdDerivTensor F (xStar μ))
            (y i - sampleAvg y) (y i - sampleAvg y) (sampleAvg y - xStar μ)| ≤
        C_lead *
          ((((m : ℝ) ^ 2)⁻¹ * ∑ i : Fin m, ‖y i - sampleAvg y‖ ^ 2) *
              ‖sampleAvg y - xStar μ‖ ^ 2 +
            ((m : ℝ) ^ 3)⁻¹ * ∑ i : Fin m, ‖y i - sampleAvg y‖ ^ 3 +
            (((m : ℝ) ^ 3)⁻¹ * ∑ i : Fin m, ‖y i - sampleAvg y‖ ^ 3) *
              ‖sampleAvg y - xStar μ‖ +
            ((m : ℝ) ^ 3)⁻¹ * ∑ i : Fin m, ‖y i - sampleAvg y‖ ^ 4))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    let H₀ := hessianMatrix F (xStar μ)
    let T₀ := thirdDerivTensor F (xStar μ)
    let CT₀ : ℝ := ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, |T₀ a b c|
    let K_err : ℝ := max C_lead CT₀
    let A : ℝ := (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, quadForm H₀ (x i - sampleAvg x)
    let F1 : ℝ := ((n : ℝ) ^ 2)⁻¹ * (((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 4) *
      ‖sampleAvg x - xStar μ‖ ^ 2)
    let F2 : ℝ := ((n : ℝ) ^ 2)⁻¹ * (((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 4) *
      ‖sampleAvg x - xStar μ‖ ^ 4)
    let F3 : ℝ := ((n : ℝ) ^ 4)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 6)
    let F4 : ℝ := ((n : ℝ) ^ 4)⁻¹ * (((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 6) *
      ‖sampleAvg x - xStar μ‖ ^ 2)
    let F5 : ℝ := ((n : ℝ) ^ 4)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 8)
    (expectedShiftC F x) ^ 2 ≤
      (1 + (n : ℝ) ^ (-(1 : ℝ) / 2)) * A ^ 2 +
        (1 + (n : ℝ) ^ ((1 : ℝ) / 2)) * (5 * K_err ^ 2) * (F1 + F2 + F3 + F4 + F5) := by
  intro H₀ T₀ CT₀ K_err A F1 F2 F3 F4 F5
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let E1 : ℝ := ((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) *
    ‖sampleAvg x - xStar μ‖
  let E2 : ℝ := ((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) *
    ‖sampleAvg x - xStar μ‖ ^ 2
  let E3 : ℝ := ((n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 3
  let E4 : ℝ := ((n : ℝ) ^ 3)⁻¹ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 3) *
    ‖sampleAvg x - xStar μ‖
  let E5 : ℝ := ((n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 4
  have hT0_le : |(2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n,
      thirdForm T₀ (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ)| ≤
      CT₀ * E1 :=
    abs_thirdForm_T0_sum_le μ T₀ x
  have hdiff_le : |-expectedShiftC F x - A| ≤ K_err * (E1 + E2 + E3 + E4 + E5) := by
    have h1 := hlead n hn x
    have htri : |-expectedShiftC F x - A| ≤
        |expectedShiftC F x + A +
          (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n,
            thirdForm T₀ (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ)| +
        |(2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n,
          thirdForm T₀ (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ)| := by
      have hrew : -expectedShiftC F x - A =
          -(expectedShiftC F x + A +
            (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n,
              thirdForm T₀ (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ)) +
            (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n,
              thirdForm T₀ (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ) := by
        ring
      rw [hrew]
      simpa only [abs_neg] using abs_add_le
        (-(expectedShiftC F x + A +
          (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n,
            thirdForm T₀ (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ)))
        ((2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n,
          thirdForm T₀ (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ))
    have hE_nn : 0 ≤ E2 + E3 + E4 + E5 := by dsimp [E2, E3, E4, E5]; positivity
    have hE1_nn : 0 ≤ E1 := by dsimp [E1]; positivity
    have hC_K : C_lead ≤ K_err := le_max_left _ _
    have hCT_K : CT₀ ≤ K_err := le_max_right _ _
    change _ ≤ K_err * (E1 + E2 + E3 + E4 + E5)
    calc |-expectedShiftC F x - A|
        ≤ C_lead * (E2 + E3 + E4 + E5) + CT₀ * E1 := by
          dsimp [A, T₀, E2, E3, E4, E5] at htri h1 hT0_le ⊢
          linarith
      _ ≤ K_err * (E2 + E3 + E4 + E5) + K_err * E1 := by gcongr
      _ = K_err * (E1 + E2 + E3 + E4 + E5) := by ring
  have habs_c_le : |expectedShiftC F x| ≤ |A| + K_err * (E1 + E2 + E3 + E4 + E5) := by
    have htri := abs_sub_abs_le_abs_sub (-expectedShiftC F x) A
    rw [abs_neg] at htri
    linarith
  have hsq1 : (expectedShiftC F x) ^ 2 ≤ (|A| + K_err * (E1 + E2 + E3 + E4 + E5)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs_c_le 2
  have hε : 0 < (n : ℝ) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  have hε_inv : ((n : ℝ) ^ (-(1 : ℝ) / 2))⁻¹ = (n : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [neg_div, Real.rpow_neg hn_pos.le, inv_inv]
  have hsq2 := (sq_add_le_weighted hε (a := |A|)
    (b := K_err * (E1 + E2 + E3 + E4 + E5))).trans_eq (by rw [hε_inv, sq_abs])
  have hsum5 := sum_five_sq_le E1 E2 E3 E4 E5
  have hE1_sq : E1 ^ 2 ≤ F1 :=
    sq_inv_sq_sum_mul_le hn_pos (fun i ↦ ‖x i - sampleAvg x‖) ‖sampleAvg x - xStar μ‖
  have hE2_sq : E2 ^ 2 ≤ F2 :=
    (sq_inv_sq_sum_mul_le hn_pos (fun i ↦ ‖x i - sampleAvg x‖)
      (‖sampleAvg x - xStar μ‖ ^ 2)).trans_eq (by ring)
  have hE3_sq : E3 ^ 2 ≤ F3 :=
    sq_inv_cube_sum_le hn_pos (fun i ↦ ‖x i - sampleAvg x‖) 3
  have hE4_sq : E4 ^ 2 ≤ F4 :=
    sq_inv_cube_sum_mul_le hn_pos (fun i ↦ ‖x i - sampleAvg x‖) 3 ‖sampleAvg x - xStar μ‖
  have hE5_sq : E5 ^ 2 ≤ F5 :=
    sq_inv_cube_sum_le hn_pos (fun i ↦ ‖x i - sampleAvg x‖) 4
  have hK_err0 : 0 ≤ K_err := le_trans hC_lead0 (le_max_left _ _)
  have hpos_coef : 0 ≤ (1 + (n : ℝ) ^ ((1 : ℝ) / 2)) * (5 * K_err ^ 2) := by positivity
  calc (expectedShiftC F x) ^ 2
      ≤ (1 + (n : ℝ) ^ (-(1 : ℝ) / 2)) * A ^ 2 +
          (1 + (n : ℝ) ^ ((1 : ℝ) / 2)) * (K_err * (E1 + E2 + E3 + E4 + E5)) ^ 2 :=
        hsq1.trans hsq2
    _ ≤ (1 + (n : ℝ) ^ (-(1 : ℝ) / 2)) * A ^ 2 +
          (1 + (n : ℝ) ^ ((1 : ℝ) / 2)) *
            (5 * K_err ^ 2 * (E1 ^ 2 + E2 ^ 2 + E3 ^ 2 + E4 ^ 2 + E5 ^ 2)) := by
        have h1 : (K_err * (E1 + E2 + E3 + E4 + E5)) ^ 2 ≤
            5 * K_err ^ 2 * (E1 ^ 2 + E2 ^ 2 + E3 ^ 2 + E4 ^ 2 + E5 ^ 2) := by
          rw [mul_pow]
          calc K_err ^ 2 * (E1 + E2 + E3 + E4 + E5) ^ 2
              ≤ K_err ^ 2 * (5 * (E1 ^ 2 + E2 ^ 2 + E3 ^ 2 + E4 ^ 2 + E5 ^ 2)) :=
                mul_le_mul_of_nonneg_left hsum5 (sq_nonneg K_err)
            _ = 5 * K_err ^ 2 * (E1 ^ 2 + E2 ^ 2 + E3 ^ 2 + E4 ^ 2 + E5 ^ 2) := by ring
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 + (n : ℝ) ^ ((1 : ℝ) / 2)))
    _ ≤ (1 + (n : ℝ) ^ (-(1 : ℝ) / 2)) * A ^ 2 +
          (1 + (n : ℝ) ^ ((1 : ℝ) / 2)) * (5 * K_err ^ 2) * (F1 + F2 + F3 + F4 + F5) := by
        have hsum_le : E1 ^ 2 + E2 ^ 2 + E3 ^ 2 + E4 ^ 2 + E5 ^ 2 ≤ F1 + F2 + F3 + F4 + F5 :=
          add_le_add (add_le_add (add_le_add (add_le_add hE1_sq hE2_sq) hE3_sq) hE4_sq) hE5_sq
        rw [← mul_assoc]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_le hpos_coef)

end Papers.arxiv_2208_07996
