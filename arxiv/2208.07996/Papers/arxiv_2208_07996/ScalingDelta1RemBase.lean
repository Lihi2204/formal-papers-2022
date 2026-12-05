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

public import Papers.arxiv_2208_07996.ScalingDelta1Beta

/-!
# Elementary Inequalities and Taylor Linearization for the Scaling Fluctuation

This module formalizes elementary polynomial and quadratic inequalities, the uniform first-order
Taylor expansion bounds around a basepoint, and the exact algebraic linearization identity for the
leading scaling fluctuation numerator under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.abs_add_three_le`,
  `Papers.arxiv_2208_07996.add_sq_le_two_mul`,
  `Papers.arxiv_2208_07996.one_add_two_sq_le`,
  `Papers.arxiv_2208_07996.add_three_sq_le`,
  `Papers.arxiv_2208_07996.mul_le_sq_add_sq`,
  `Papers.arxiv_2208_07996.pow_four_le_sq_add_pow_eight`:
  elementary triangle, quadratic, and quartic inequalities for real numbers.
- `Papers.arxiv_2208_07996.abs_F_sub_taylor1_le`,
  `Papers.arxiv_2208_07996.abs_inner_gradVec_sub_le`:
  first-order Taylor remainder and gradient-difference inner-product bounds around a basepoint.
- `Papers.arxiv_2208_07996.scale_g_algebraic_eq`:
  algebraic decomposition of the linearized scaling numerator relative to a target value and
  linear approximation.
- `Papers.arxiv_2208_07996.one_add_poly_prod_le`:
  polynomial envelope bound supporting the remainder estimate in `ScalingDelta1Rem`.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{eqn:est_delta1_2}` (§7.2.4): `abs_F_sub_taylor1_le`, `abs_inner_gradVec_sub_le`,
  `scale_g_algebraic_eq`.
-/

public section

namespace Papers.arxiv_2208_07996

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

/-! ### Section 1: Elementary Inequalities and Taylor Linearization Remainder -/

/-- Triangle inequality for the sum of three real numbers. -/
lemma abs_add_three_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
  linarith [abs_add_le (a + b) c, abs_add_le a b]

/-- Elementary quadratic bound $(a + b)^2 \le 2 a^2 + 2 b^2$. -/
lemma add_sq_le_two_mul (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- Elementary quadratic bound $(1 + a + b)^2 \le 4 (1 + a^2 + b^2)$. -/
lemma one_add_two_sq_le (a b : ℝ) : (1 + a + b) ^ 2 ≤ 4 * (1 + a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (1 + a - b), sq_nonneg (1 - a)]

/-- Elementary quadratic bound $(a + b + c)^2 \le 3 (a^2 + b^2 + c^2)$. -/
lemma add_three_sq_le (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

/-- Elementary product bound $u v \le u^2 + v^2$. -/
lemma mul_le_sq_add_sq (u v : ℝ) : u * v ≤ u ^ 2 + v ^ 2 := by
  nlinarith [sq_nonneg (u - v)]

/-- Quartic domination $v^4 \le v^2 + v^8$ for nonnegative real numbers. -/
lemma pow_four_le_sq_add_pow_eight {v : ℝ} (hv : 0 ≤ v) :
    v ^ 4 ≤ v ^ 2 + v ^ 8 := by
  rcases le_total v 1 with h1 | h1
  · have hv2 : v ^ 2 ≤ 1 := by
      calc v ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hv h1 2
        _ = 1 := one_pow 2
    have hv4 : v ^ 4 ≤ v ^ 2 := by
      calc v ^ 4 = v ^ 2 * v ^ 2 := by ring
        _ ≤ v ^ 2 * 1 := mul_le_mul_of_nonneg_left hv2 (sq_nonneg v)
        _ = v ^ 2 := mul_one _
    linarith [pow_nonneg hv 8]
  · linarith [pow_le_pow_right₀ h1 (by omega : 4 ≤ 8), sq_nonneg v]

/-- First-order Taylor remainder bound for $F(\mathbf{y}) - F(\mathbf{x}) -
\langle \nabla F(\mathbf{x}), \mathbf{y} - \mathbf{x} \rangle$ with quadratic-quartic
polynomial growth around a basepoint $\mathbf{x}_0$ under `HasBoundedFourthDeriv`. -/
lemma abs_F_sub_taylor1_le {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ C ≥ (0 : ℝ), ∀ x y : EuclideanSpace ℝ (Fin d),
      |F y - F x - ⟪gradVec F x, y - x⟫_ℝ| ≤
        C * (1 + ‖x - x₀‖ ^ 2) * (‖y - x‖ ^ 2 + ‖y - x‖ ^ 4) := by
  obtain ⟨C_F, hCF_0, hCF⟩ := taylor_F_bound hF
  obtain ⟨C_H, hCH_0, hCH⟩ := taylor_quadForm_hessian_bound hF
  obtain ⟨C_T, hCT_0, _, hCT⟩ := taylor_thirdDeriv_bound hF
  let CH₀ : ℝ := ∑ a : Fin d, ∑ b : Fin d, |hessianMatrix F x₀ a b|
  let CT₀ : ℝ := ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, |thirdDerivTensor F x₀ a b c|
  have hCH₀ : 0 ≤ CH₀ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hCT₀ : 0 ≤ CT₀ := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let C : ℝ := C_F + (1 / 2 : ℝ) * (CH₀ + CT₀ + C_H) + (1 / 6 : ℝ) * (CT₀ + C_T)
  refine ⟨C, by dsimp [C]; positivity, fun x y ↦ ?_⟩
  have hu0 : 0 ≤ ‖x - x₀‖ := norm_nonneg _
  have hv0 : 0 ≤ ‖y - x‖ := norm_nonneg _
  have hu1 : ‖x - x₀‖ ≤ 1 + ‖x - x₀‖ ^ 2 := by
    simpa only [pow_one] using scaleDelta_pow_le_one_add_pow hu0 (by omega : 1 ≤ 2)
  have h1_u2 : 1 ≤ 1 + ‖x - x₀‖ ^ 2 := by linarith [sq_nonneg ‖x - x₀‖]
  have hv3 : ‖y - x‖ ^ 3 ≤ ‖y - x‖ ^ 2 + ‖y - x‖ ^ 4 := by
    nlinarith [mul_nonneg (sq_nonneg ‖y - x‖) (sq_nonneg (‖y - x‖ - 1)), pow_nonneg hv0 3]
  have hquad_le : |quadForm (hessianMatrix F x) (y - x)| ≤
      (CH₀ + CT₀ + C_H) * (1 + ‖x - x₀‖ ^ 2) * ‖y - x‖ ^ 2 := by
    have hrem := hCH x₀ x (y - x)
    have h0 := abs_quadForm_le_sum_abs_mul_norm_sq (hessianMatrix F x₀) (y - x)
    have h3 := abs_thirdForm_le_sum_abs_mul_norm (thirdDerivTensor F x₀) (y - x) (y - x) (x - x₀)
    have heq : quadForm (hessianMatrix F x) (y - x) =
        (quadForm (hessianMatrix F x) (y - x) - quadForm (hessianMatrix F x₀) (y - x) -
          thirdForm (thirdDerivTensor F x₀) (y - x) (y - x) (x - x₀)) +
        quadForm (hessianMatrix F x₀) (y - x) +
        thirdForm (thirdDerivTensor F x₀) (y - x) (y - x) (x - x₀) := by ring
    have htri := (congrArg abs heq).le.trans (abs_add_three_le _ _ _)
    have ht1 : |quadForm (hessianMatrix F x₀) (y - x)| ≤
        CH₀ * (1 + ‖x - x₀‖ ^ 2) * ‖y - x‖ ^ 2 := by
      have h0' : |quadForm (hessianMatrix F x₀) (y - x)| ≤ CH₀ * ‖y - x‖ ^ 2 := h0
      have hCH₀' : 0 ≤ CH₀ * ‖y - x‖ ^ 2 := mul_nonneg hCH₀ (sq_nonneg _)
      calc |quadForm (hessianMatrix F x₀) (y - x)|
          ≤ CH₀ * ‖y - x‖ ^ 2 := h0'
        _ = 1 * (CH₀ * ‖y - x‖ ^ 2) := (one_mul _).symm
        _ ≤ (1 + ‖x - x₀‖ ^ 2) * (CH₀ * ‖y - x‖ ^ 2) :=
            mul_le_mul_of_nonneg_right h1_u2 hCH₀'
        _ = CH₀ * (1 + ‖x - x₀‖ ^ 2) * ‖y - x‖ ^ 2 := by ring
    have ht2 : |thirdForm (thirdDerivTensor F x₀) (y - x) (y - x) (x - x₀)| ≤
        CT₀ * (1 + ‖x - x₀‖ ^ 2) * ‖y - x‖ ^ 2 := by
      calc |thirdForm (thirdDerivTensor F x₀) (y - x) (y - x) (x - x₀)|
          ≤ CT₀ * ‖y - x‖ * ‖y - x‖ * ‖x - x₀‖ := h3
        _ = CT₀ * ‖x - x₀‖ * ‖y - x‖ ^ 2 := by ring
        _ ≤ CT₀ * (1 + ‖x - x₀‖ ^ 2) * ‖y - x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu1 hCT₀) (sq_nonneg _)
    have ht3 : C_H * ‖y - x‖ ^ 2 * ‖x - x₀‖ ^ 2 ≤
        C_H * (1 + ‖x - x₀‖ ^ 2) * ‖y - x‖ ^ 2 := by
      calc C_H * ‖y - x‖ ^ 2 * ‖x - x₀‖ ^ 2
          = ‖x - x₀‖ ^ 2 * (C_H * ‖y - x‖ ^ 2) := by ring
        _ ≤ (1 + ‖x - x₀‖ ^ 2) * (C_H * ‖y - x‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = C_H * (1 + ‖x - x₀‖ ^ 2) * ‖y - x‖ ^ 2 := by ring
    linarith
  have hthird_le : |thirdForm (thirdDerivTensor F x) (y - x) (y - x) (y - x)| ≤
      (CT₀ + C_T) * (1 + ‖x - x₀‖ ^ 2) * (‖y - x‖ ^ 2 + ‖y - x‖ ^ 4) := by
    have hrem := hCT x₀ x (y - x) (y - x) (y - x)
    have h0 := abs_thirdForm_le_sum_abs_mul_norm (thirdDerivTensor F x₀) (y - x) (y - x) (y - x)
    have heq : thirdForm (thirdDerivTensor F x) (y - x) (y - x) (y - x) =
        (thirdForm (thirdDerivTensor F x) (y - x) (y - x) (y - x) -
          thirdForm (thirdDerivTensor F x₀) (y - x) (y - x) (y - x)) +
        thirdForm (thirdDerivTensor F x₀) (y - x) (y - x) (y - x) := by ring
    have htri := (congrArg abs heq).le.trans (abs_add_le _ _)
    have hrem' : |thirdForm (thirdDerivTensor F x) (y - x) (y - x) (y - x) -
          thirdForm (thirdDerivTensor F x₀) (y - x) (y - x) (y - x)| ≤
        C_T * ‖x - x₀‖ * ‖y - x‖ ^ 3 := hrem.trans_eq (by ring)
    have h0' : |thirdForm (thirdDerivTensor F x₀) (y - x) (y - x) (y - x)| ≤
        CT₀ * ‖y - x‖ ^ 3 := h0.trans_eq (by dsimp [CT₀]; ring)
    have h1 : (CT₀ + C_T * ‖x - x₀‖) * ‖y - x‖ ^ 3 ≤
        (CT₀ + C_T) * (1 + ‖x - x₀‖ ^ 2) * ‖y - x‖ ^ 3 := by
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hv0 3)
      calc CT₀ + C_T * ‖x - x₀‖
          ≤ CT₀ * (1 + ‖x - x₀‖ ^ 2) + C_T * (1 + ‖x - x₀‖ ^ 2) :=
            add_le_add (le_mul_of_one_le_right hCT₀ h1_u2) (mul_le_mul_of_nonneg_left hu1 hCT_0)
        _ = (CT₀ + C_T) * (1 + ‖x - x₀‖ ^ 2) := by ring
    have h2 : (CT₀ + C_T) * (1 + ‖x - x₀‖ ^ 2) * ‖y - x‖ ^ 3 ≤
        (CT₀ + C_T) * (1 + ‖x - x₀‖ ^ 2) * (‖y - x‖ ^ 2 + ‖y - x‖ ^ 4) :=
      mul_le_mul_of_nonneg_left hv3 (by positivity)
    linarith
  have hF_rem := hCF x y
  have hsplit : F y - F x - ⟪gradVec F x, y - x⟫_ℝ =
      (F y - (F x + ⟪gradVec F x, y - x⟫_ℝ + (1 / 2 : ℝ) * quadForm (hessianMatrix F x) (y - x) +
        (1 / 6 : ℝ) * thirdForm (thirdDerivTensor F x) (y - x) (y - x) (y - x))) +
      (1 / 2 : ℝ) * quadForm (hessianMatrix F x) (y - x) +
      (1 / 6 : ℝ) * thirdForm (thirdDerivTensor F x) (y - x) (y - x) (y - x) := by ring
  have htri : |F y - F x - ⟪gradVec F x, y - x⟫_ℝ| ≤
      C_F * ‖y - x‖ ^ 4 + (1 / 2 : ℝ) * |quadForm (hessianMatrix F x) (y - x)| +
        (1 / 6 : ℝ) * |thirdForm (thirdDerivTensor F x) (y - x) (y - x) (y - x)| := by
    have ha := (congrArg abs hsplit).le.trans (abs_add_three_le _ _ _)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)] at ha
    linarith
  have hF_dom : C_F * ‖y - x‖ ^ 4 ≤ C_F * (1 + ‖x - x₀‖ ^ 2) * (‖y - x‖ ^ 2 + ‖y - x‖ ^ 4) := by
    calc C_F * ‖y - x‖ ^ 4
        ≤ C_F * (1 + ‖x - x₀‖ ^ 2) * ‖y - x‖ ^ 4 :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCF_0 h1_u2) (pow_nonneg hv0 4)
      _ ≤ C_F * (1 + ‖x - x₀‖ ^ 2) * (‖y - x‖ ^ 2 + ‖y - x‖ ^ 4) :=
          mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖y - x‖]) (by positivity)
  have hQ_dom : (CH₀ + CT₀ + C_H) * (1 + ‖x - x₀‖ ^ 2) * ‖y - x‖ ^ 2 ≤
      (CH₀ + CT₀ + C_H) * (1 + ‖x - x₀‖ ^ 2) * (‖y - x‖ ^ 2 + ‖y - x‖ ^ 4) :=
    mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hv0 4]) (by positivity)
  dsimp [C]; linarith

/-- First-order Taylor difference bound for
$\langle \nabla F(\mathbf{x}) - \nabla F(\mathbf{x}_0), \mathbf{y} - \mathbf{x} \rangle$
with quadratic growth in $\|\mathbf{x} - \mathbf{x}_0\|$ under `HasBoundedFourthDeriv`. -/
lemma abs_inner_gradVec_sub_le {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ C ≥ (0 : ℝ), ∀ x y : EuclideanSpace ℝ (Fin d),
      |⟪gradVec F x - gradVec F x₀, y - x⟫_ℝ| ≤
        C * (1 + ‖x - x₀‖ ^ 2) * ‖x - x₀‖ * ‖y - x‖ := by
  obtain ⟨C_g, hCg_0, hCg⟩ := taylor_inner_grad_bound hF
  let CH₀ : ℝ := ∑ a : Fin d, ∑ b : Fin d, |hessianMatrix F x₀ a b|
  let CT₀ : ℝ := ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, |thirdDerivTensor F x₀ a b c|
  have hCH₀ : 0 ≤ CH₀ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hCT₀ : 0 ≤ CT₀ := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let C : ℝ := CH₀ + (1 / 2 : ℝ) * CT₀ + C_g
  refine ⟨C, by dsimp [C]; positivity, fun x y ↦ ?_⟩
  have hu0 : 0 ≤ ‖x - x₀‖ := norm_nonneg _
  have hv0 : 0 ≤ ‖y - x‖ := norm_nonneg _
  have h1_u2 : 1 ≤ 1 + ‖x - x₀‖ ^ 2 := by linarith [sq_nonneg ‖x - x₀‖]
  have hrem := hCg x₀ x (y - x)
  have hbilin : |∑ a : Fin d, ∑ b : Fin d,
      (y - x) a * hessianMatrix F x₀ a b * (x b - x₀ b)| ≤ CH₀ * ‖y - x‖ * ‖x - x₀‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a : Fin d, |∑ b : Fin d, (y - x) a * hessianMatrix F x₀ a b * (x b - x₀ b)|
        ≤ ∑ a : Fin d, ∑ b : Fin d, |(y - x) a * hessianMatrix F x₀ a b * (x b - x₀ b)| :=
          Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin d, ∑ b : Fin d, |hessianMatrix F x₀ a b| * (‖y - x‖ * ‖x - x₀‖) := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
          rw [abs_mul, abs_mul]
          have ha : |(y - x) a| ≤ ‖y - x‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) a
          have hb : |x b - x₀ b| ≤ ‖x - x₀‖ := by
            simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - x₀) b
          have hvu := mul_le_mul ha hb (abs_nonneg _) hv0
          calc |(y - x) a| * |hessianMatrix F x₀ a b| * |x b - x₀ b|
              = |hessianMatrix F x₀ a b| * (|(y - x) a| * |x b - x₀ b|) := by ring
            _ ≤ |hessianMatrix F x₀ a b| * (‖y - x‖ * ‖x - x₀‖) :=
                mul_le_mul_of_nonneg_left hvu (abs_nonneg _)
      _ = CH₀ * ‖y - x‖ * ‖x - x₀‖ := by simp_rw [← Finset.sum_mul]; dsimp [CH₀]; ring
  have htri3 := abs_thirdForm_le_sum_abs_mul_norm (thirdDerivTensor F x₀) (y - x) (x - x₀) (x - x₀)
  have htri3' : |thirdForm (thirdDerivTensor F x₀) (y - x) (x - x₀) (x - x₀)| ≤
      CT₀ * ‖y - x‖ * ‖x - x₀‖ ^ 2 := htri3.trans_eq (by dsimp [CT₀]; ring)
  have hsplit : ⟪gradVec F x - gradVec F x₀, y - x⟫_ℝ =
      (⟪gradVec F x, y - x⟫_ℝ -
        (⟪gradVec F x₀, y - x⟫_ℝ +
          ∑ a : Fin d, ∑ b : Fin d, (y - x) a * hessianMatrix F x₀ a b * (x b - x₀ b) +
          (1 / 2 : ℝ) * thirdForm (thirdDerivTensor F x₀) (y - x) (x - x₀) (x - x₀))) +
      (∑ a : Fin d, ∑ b : Fin d, (y - x) a * hessianMatrix F x₀ a b * (x b - x₀ b)) +
      (1 / 2 : ℝ) * thirdForm (thirdDerivTensor F x₀) (y - x) (x - x₀) (x - x₀) := by
    rw [inner_sub_left]; ring
  have htri : |⟪gradVec F x - gradVec F x₀, y - x⟫_ℝ| ≤
      C_g * ‖y - x‖ * ‖x - x₀‖ ^ 3 + CH₀ * ‖y - x‖ * ‖x - x₀‖ +
        (1 / 2 : ℝ) * CT₀ * ‖y - x‖ * ‖x - x₀‖ ^ 2 := by
    have ha := (congrArg abs hsplit).le.trans (abs_add_three_le _ _ _)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at ha
    linarith
  have hu2 : ‖x - x₀‖ ^ 2 ≤ (1 + ‖x - x₀‖ ^ 2) * ‖x - x₀‖ := by
    have hu1 : ‖x - x₀‖ ≤ 1 + ‖x - x₀‖ ^ 2 := by
      simpa only [pow_one] using scaleDelta_pow_le_one_add_pow hu0 (by omega : 1 ≤ 2)
    calc ‖x - x₀‖ ^ 2 = ‖x - x₀‖ * ‖x - x₀‖ := sq _
      _ ≤ (1 + ‖x - x₀‖ ^ 2) * ‖x - x₀‖ := mul_le_mul_of_nonneg_right hu1 hu0
  have h1 : CH₀ * ‖y - x‖ * ‖x - x₀‖ ≤ CH₀ * (1 + ‖x - x₀‖ ^ 2) * ‖x - x₀‖ * ‖y - x‖ := by
    calc CH₀ * ‖y - x‖ * ‖x - x₀‖
        = 1 * (CH₀ * ‖x - x₀‖ * ‖y - x‖) := by ring
      _ ≤ (1 + ‖x - x₀‖ ^ 2) * (CH₀ * ‖x - x₀‖ * ‖y - x‖) :=
          mul_le_mul_of_nonneg_right h1_u2 (by positivity)
      _ = CH₀ * (1 + ‖x - x₀‖ ^ 2) * ‖x - x₀‖ * ‖y - x‖ := by ring
  have h2 : (1 / 2 : ℝ) * CT₀ * ‖y - x‖ * ‖x - x₀‖ ^ 2 ≤
      (1 / 2 : ℝ) * CT₀ * (1 + ‖x - x₀‖ ^ 2) * ‖x - x₀‖ * ‖y - x‖ := by
    calc (1 / 2 : ℝ) * CT₀ * ‖y - x‖ * ‖x - x₀‖ ^ 2
        = ((1 / 2 : ℝ) * CT₀ * ‖y - x‖) * ‖x - x₀‖ ^ 2 := by ring
      _ ≤ ((1 / 2 : ℝ) * CT₀ * ‖y - x‖) * ((1 + ‖x - x₀‖ ^ 2) * ‖x - x₀‖) :=
          mul_le_mul_of_nonneg_left hu2 (by positivity)
      _ = (1 / 2 : ℝ) * CT₀ * (1 + ‖x - x₀‖ ^ 2) * ‖x - x₀‖ * ‖y - x‖ := by ring
  have h3 : C_g * ‖y - x‖ * ‖x - x₀‖ ^ 3 ≤
      C_g * (1 + ‖x - x₀‖ ^ 2) * ‖x - x₀‖ * ‖y - x‖ := by
    calc C_g * ‖y - x‖ * ‖x - x₀‖ ^ 3
        = ‖x - x₀‖ ^ 2 * (C_g * ‖x - x₀‖ * ‖y - x‖) := by ring
      _ ≤ (1 + ‖x - x₀‖ ^ 2) * (C_g * ‖x - x₀‖ * ‖y - x‖) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = C_g * (1 + ‖x - x₀‖ ^ 2) * ‖x - x₀‖ * ‖y - x‖ := by ring
  dsimp [C]; linarith

/-- Exact algebraic centering decomposition for the linearized first-order scaling numerator
relative to a target constant `Fstar` and linear term `L`. -/
lemma scale_g_algebraic_eq {d n : ℕ} (hn : 1 ≤ n)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (k₀ : Fin n → Fin n) (Fstar L : ℝ) :
    let F₀ := F (sampleAvg x)
    let Δ : (Fin n → Fin n) → ℝ := fun k₁ ↦ F (bootstrapMean x k₁) - F₀
    let e₁ := bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ F (bootstrapMean x k₁)) - F₀
    let v₂ := bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ (Δ k₁) ^ 2)
    F (bootstrapMean x k₀) *
        bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ (F (bootstrapMean x k₁)) ^ 2) -
      (F (bootstrapMean x k₀)) ^ 2 *
        bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ F (bootstrapMean x k₁)) +
      Fstar ^ 2 * L =
      -F₀ ^ 2 * (Δ k₀ - L) - (F₀ ^ 2 - Fstar ^ 2) * L +
        F₀ ^ 2 * e₁ + F₀ * v₂ + Δ k₀ * v₂ - F₀ * (Δ k₀) ^ 2 - (Δ k₀) ^ 2 * e₁ := by
  intro F₀ Δ e₁ v₂
  have he1_eq : bootstrapSingleExpect Δ = e₁ := by
    dsimp [Δ, e₁]; rw [bootstrapSingleExpect_sub, bootstrapSingleExpect_const hn]
  have hE2_eq : bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ (F (bootstrapMean x k₁)) ^ 2) =
      F₀ ^ 2 + 2 * F₀ * e₁ + v₂ := by
    have hpt : (fun k₁ : Fin n → Fin n ↦ (F (bootstrapMean x k₁)) ^ 2) =
        fun k₁ ↦ F₀ ^ 2 + 2 * F₀ * Δ k₁ + (Δ k₁) ^ 2 := by funext k₁; dsimp [Δ]; ring
    rw [hpt, bootstrapSingleExpect_add, bootstrapSingleExpect_add,
      bootstrapSingleExpect_const hn, bootstrapSingleExpect_const_mul, he1_eq]
  have h1 : F (bootstrapMean x k₀) = F₀ + Δ k₀ := by dsimp [Δ]; ring
  have h2 : bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ F (bootstrapMean x k₁)) =
      F₀ + e₁ := by dsimp [e₁]; ring
  rw [h1, hE2_eq, h2]; ring

/-- Polynomial product bound $(1 + u^a + v^a)(1 + u^b) \le 8 (1 + u^{16} + v^{16})$ for
$u, v \ge 0$ and $a + b \le 16$. -/
lemma one_add_poly_prod_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    {a b : ℕ} (ha : a ≤ 16) (hb : b ≤ 16) (hab : a + b ≤ 16) :
    (1 + u ^ a + v ^ a) * (1 + u ^ b) ≤ 8 * (1 + u ^ 16 + v ^ 16) := by
  have hua := scaleDelta_pow_le_one_add_pow hu ha
  have hub := scaleDelta_pow_le_one_add_pow hu hb
  have huab := scaleDelta_pow_le_one_add_pow hu hab
  have hva := scaleDelta_pow_le_one_add_pow hv ha
  have hvab := scaleDelta_pow_le_one_add_pow hv hab
  have huv := scaleDelta_pow_mul_pow_le_add_pow hv hu a b
  have heq : (1 + u ^ a + v ^ a) * (1 + u ^ b) =
      1 + u ^ a + u ^ b + u ^ (a + b) + v ^ a + v ^ a * u ^ b := by
    rw [pow_add]; ring
  rw [heq]; linarith [pow_nonneg hu 16, pow_nonneg hv 16]

end Papers.arxiv_2208_07996
