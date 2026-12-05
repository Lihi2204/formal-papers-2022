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

public import Papers.arxiv_2208_07996.ScalingDelta1RemBase

/-!
# Pointwise Remainder Bound for the First-Order Scaling Fluctuation

This module formalizes the pointwise polynomial remainder estimate `scale_g_remainder_bound` for
the linearized first-order scaling numerator under `HasBoundedFourthDeriv`, re-exporting
`ScalingDelta1RemBase`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.scale_g_remainder_bound`:
  pointwise polynomial remainder bound for the linearized first-order scaling numerator under
  `HasBoundedFourthDeriv`.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{eqn:est_delta1_2}` (§7.2.4): `scale_g_remainder_bound`.
-/

public section

namespace Papers.arxiv_2208_07996

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

/-! ### Pointwise Polynomial Remainder Bound -/

private lemma bootstrapSingleExpect_nonneg {n m : ℕ} {ϕ : (Fin m → Fin n) → ℝ}
    (hϕ : ∀ k : Fin m → Fin n, 0 ≤ ϕ k) :
    0 ≤ bootstrapSingleExpect ϕ := by
  rw [bootstrapSingleExpect_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hϕ k)

private lemma sq_le_of_abs_le_one_add_pow4 {a C_F u : ℝ}
    (ha : |a| ≤ C_F * (1 + u ^ 4)) :
    a ^ 2 ≤ 2 * C_F ^ 2 * (1 + u ^ 8) := by
  have h1 := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at h1
  have h2 : (1 + u ^ 4) ^ 2 ≤ 2 * (1 + u ^ 8) :=
    (add_sq_le_two_mul 1 (u ^ 4)).trans_eq (by ring)
  calc a ^ 2 ≤ (C_F * (1 + u ^ 4)) ^ 2 := h1
    _ = C_F ^ 2 * (1 + u ^ 4) ^ 2 := by ring
    _ ≤ C_F ^ 2 * (2 * (1 + u ^ 8)) := mul_le_mul_of_nonneg_left h2 (sq_nonneg C_F)
    _ = 2 * C_F ^ 2 * (1 + u ^ 8) := by ring

private lemma abs_sub_taylor1_sq_eight_le {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {C_t : ℝ} (hCt_0 : 0 ≤ C_t) {x₀ xbar y : EuclideanSpace ℝ (Fin d)}
    (ht : |F y - F xbar - ⟪gradVec F xbar, y - xbar⟫_ℝ| ≤
      C_t * (1 + ‖xbar - x₀‖ ^ 2) * (‖y - xbar‖ ^ 2 + ‖y - xbar‖ ^ 4)) :
    |F y - F xbar - ⟪gradVec F xbar, y - xbar⟫_ℝ| ≤
      2 * C_t * (1 + ‖xbar - x₀‖ ^ 2) * (‖y - xbar‖ ^ 2 + ‖y - xbar‖ ^ 8) := by
  have hv0 : 0 ≤ ‖y - xbar‖ := norm_nonneg _
  have hv4 : ‖y - xbar‖ ^ 4 ≤ ‖y - xbar‖ ^ 2 + ‖y - xbar‖ ^ 8 :=
    pow_four_le_sq_add_pow_eight hv0
  have hnn : 0 ≤ C_t * (1 + ‖xbar - x₀‖ ^ 2) := by positivity
  have hvsum :
      ‖y - xbar‖ ^ 2 + (‖y - xbar‖ ^ 2 + ‖y - xbar‖ ^ 8) ≤
        2 * (‖y - xbar‖ ^ 2 + ‖y - xbar‖ ^ 8) := by
    linarith [pow_nonneg hv0 8]
  calc |F y - F xbar - ⟪gradVec F xbar, y - xbar⟫_ℝ|
      ≤ C_t * (1 + ‖xbar - x₀‖ ^ 2) * (‖y - xbar‖ ^ 2 + ‖y - xbar‖ ^ 4) := ht
    _ ≤ C_t * (1 + ‖xbar - x₀‖ ^ 2) * (‖y - xbar‖ ^ 2 + (‖y - xbar‖ ^ 2 + ‖y - xbar‖ ^ 8)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hv4) hnn
    _ ≤ C_t * (1 + ‖xbar - x₀‖ ^ 2) * (2 * (‖y - xbar‖ ^ 2 + ‖y - xbar‖ ^ 8)) :=
        mul_le_mul_of_nonneg_left hvsum hnn
    _ = 2 * C_t * (1 + ‖xbar - x₀‖ ^ 2) * (‖y - xbar‖ ^ 2 + ‖y - xbar‖ ^ 8) := by ring

private lemma abs_sub_target_lin_le {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {C_t C_g : ℝ} (hCt_0 : 0 ≤ C_t) (hCg_0 : 0 ≤ C_g)
    {x₀ xbar y : EuclideanSpace ℝ (Fin d)}
    (h1 : |F y - F xbar - ⟪gradVec F xbar, y - xbar⟫_ℝ| ≤
      2 * C_t * (1 + ‖xbar - x₀‖ ^ 2) * (‖y - xbar‖ ^ 2 + ‖y - xbar‖ ^ 8))
    (h2 : |⟪gradVec F xbar - gradVec F x₀, y - xbar⟫_ℝ| ≤
      C_g * (1 + ‖xbar - x₀‖ ^ 2) * ‖xbar - x₀‖ * ‖y - xbar‖) :
    |F y - F xbar - ⟪gradVec F x₀, y - xbar⟫_ℝ| ≤
      2 * (C_t + C_g) * (1 + ‖xbar - x₀‖ ^ 2) *
        (‖xbar - x₀‖ ^ 2 + ‖y - xbar‖ ^ 2 + ‖y - xbar‖ ^ 8) := by
  have hsplit : F y - F xbar - ⟪gradVec F x₀, y - xbar⟫_ℝ =
      (F y - F xbar - ⟪gradVec F xbar, y - xbar⟫_ℝ) +
      ⟪gradVec F xbar - gradVec F x₀, y - xbar⟫_ℝ := by
    rw [inner_sub_left]; ring
  have htri := (congrArg abs hsplit).le.trans (abs_add_le _ _)
  have huv : ‖xbar - x₀‖ * ‖y - xbar‖ ≤
      ‖xbar - x₀‖ ^ 2 + ‖y - xbar‖ ^ 2 + ‖y - xbar‖ ^ 8 :=
    (mul_le_sq_add_sq _ _).trans (by linarith [pow_nonneg (norm_nonneg (y - xbar)) 8])
  have h1' : |F y - F xbar - ⟪gradVec F xbar, y - xbar⟫_ℝ| ≤
      2 * C_t * (1 + ‖xbar - x₀‖ ^ 2) *
        (‖xbar - x₀‖ ^ 2 + ‖y - xbar‖ ^ 2 + ‖y - xbar‖ ^ 8) :=
    h1.trans (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖xbar - x₀‖]) (by positivity))
  have h2' : |⟪gradVec F xbar - gradVec F x₀, y - xbar⟫_ℝ| ≤
      C_g * (1 + ‖xbar - x₀‖ ^ 2) *
        (‖xbar - x₀‖ ^ 2 + ‖y - xbar‖ ^ 2 + ‖y - xbar‖ ^ 8) := by
    calc |⟪gradVec F xbar - gradVec F x₀, y - xbar⟫_ℝ|
        ≤ C_g * (1 + ‖xbar - x₀‖ ^ 2) * (‖xbar - x₀‖ * ‖y - xbar‖) := h2.trans_eq (by ring)
      _ ≤ C_g * (1 + ‖xbar - x₀‖ ^ 2) *
            (‖xbar - x₀‖ ^ 2 + ‖y - xbar‖ ^ 2 + ‖y - xbar‖ ^ 8) :=
          mul_le_mul_of_nonneg_left huv (by positivity)
  have hcoeff : (2 * C_t + C_g) * (1 + ‖xbar - x₀‖ ^ 2) *
        (‖xbar - x₀‖ ^ 2 + ‖y - xbar‖ ^ 2 + ‖y - xbar‖ ^ 8) ≤
      2 * (C_t + C_g) * (1 + ‖xbar - x₀‖ ^ 2) *
        (‖xbar - x₀‖ ^ 2 + ‖y - xbar‖ ^ 2 + ‖y - xbar‖ ^ 8) := by
    have hKle : 2 * C_t + C_g ≤ 2 * (C_t + C_g) := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKle (by positivity))
      (by positivity)
  exact htri.trans ((add_le_add h1' h2').trans_eq (by ring) |>.trans hcoeff)

private lemma abs_bootstrapSingleExpect_sub_le {d n : ℕ} (hn : 1 ≤ n)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) {M : ℝ}
    (hDL_k : ∀ k₁ : Fin n → Fin n,
      |F (bootstrapMean x k₁) - F (sampleAvg x) -
        ⟪gradVec F (sampleAvg x), bootstrapMean x k₁ - sampleAvg x⟫_ℝ| ≤
        M * (‖bootstrapMean x k₁ - sampleAvg x‖ ^ 2 +
          ‖bootstrapMean x k₁ - sampleAvg x‖ ^ 8)) :
    |bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ F (bootstrapMean x k₁)) -
        F (sampleAvg x)| ≤
      M * (bootstrapSingleExpect
          (fun k₁ : Fin n → Fin n ↦ ‖bootstrapMean x k₁ - sampleAvg x‖ ^ 2) +
        bootstrapSingleExpect
          (fun k₁ : Fin n → Fin n ↦ ‖bootstrapMean x k₁ - sampleAvg x‖ ^ 8)) := by
  have hlin0 := bootstrapSingleExpect_inner_sub_sampleAvg hn hn x (gradVec F (sampleAvg x))
  have he1_rw :
      bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ F (bootstrapMean x k₁)) - F (sampleAvg x) =
        bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦
          F (bootstrapMean x k₁) - F (sampleAvg x) -
            ⟪gradVec F (sampleAvg x), bootstrapMean x k₁ - sampleAvg x⟫_ℝ) := by
    rw [bootstrapSingleExpect_sub, bootstrapSingleExpect_sub,
      bootstrapSingleExpect_const hn, hlin0, sub_zero]
  have habs :
      |bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ F (bootstrapMean x k₁)) -
          F (sampleAvg x)| ≤
        bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦
          |F (bootstrapMean x k₁) - F (sampleAvg x) -
            ⟪gradVec F (sampleAvg x), bootstrapMean x k₁ - sampleAvg x⟫_ℝ|) := by
    rw [he1_rw, bootstrapSingleExpect_def, bootstrapSingleExpect_def, abs_mul,
      abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  have hmono := bootstrapSingleExpect_mono hDL_k
  rw [bootstrapSingleExpect_const_mul, bootstrapSingleExpect_add] at hmono
  exact habs.trans hmono

private lemma sq_sub_le_six_eight {δ C_1 u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : |δ| ≤ C_1 * (1 + u ^ 3 + v ^ 3) * v) :
    δ ^ 2 ≤ 4 * C_1 ^ 2 * (1 + u ^ 6) * (v ^ 2 + v ^ 8) := by
  have hsq1 : δ ^ 2 ≤ (C_1 * (1 + u ^ 3 + v ^ 3) * v) ^ 2 :=
    sq_abs δ ▸ pow_le_pow_left₀ (abs_nonneg _) h 2
  have h13 : (1 + u ^ 3 + v ^ 3) ^ 2 ≤ 4 * (1 + u ^ 6 + v ^ 6) :=
    (one_add_two_sq_le (u ^ 3) (v ^ 3)).trans_eq (by ring)
  have hvv : (1 + u ^ 6 + v ^ 6) * v ^ 2 ≤ (1 + u ^ 6) * (v ^ 2 + v ^ 8) := by
    have h1_u6 : 1 ≤ 1 + u ^ 6 := by linarith [pow_nonneg hu 6]
    have h8_le : v ^ 8 ≤ (1 + u ^ 6) * v ^ 8 := le_mul_of_one_le_left (pow_nonneg hv 8) h1_u6
    calc (1 + u ^ 6 + v ^ 6) * v ^ 2
        = (1 + u ^ 6) * v ^ 2 + v ^ 8 := by ring
      _ ≤ (1 + u ^ 6) * v ^ 2 + (1 + u ^ 6) * v ^ 8 := add_le_add le_rfl h8_le
      _ = (1 + u ^ 6) * (v ^ 2 + v ^ 8) := by ring
  calc δ ^ 2 ≤ C_1 ^ 2 * ((1 + u ^ 3 + v ^ 3) ^ 2 * v ^ 2) := hsq1.trans_eq (by ring)
    _ ≤ C_1 ^ 2 * (4 * (1 + u ^ 6 + v ^ 6) * v ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h13 (sq_nonneg _)) (sq_nonneg _)
    _ = 4 * C_1 ^ 2 * ((1 + u ^ 6 + v ^ 6) * v ^ 2) := by ring
    _ ≤ 4 * C_1 ^ 2 * ((1 + u ^ 6) * (v ^ 2 + v ^ 8)) :=
        mul_le_mul_of_nonneg_left hvv (by positivity)
    _ = 4 * C_1 ^ 2 * (1 + u ^ 6) * (v ^ 2 + v ^ 8) := by ring

private lemma abs_sub_le_pow4 {δ C_1 u v : ℝ} (hC1_0 : 0 ≤ C_1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : |δ| ≤ C_1 * (1 + u ^ 3 + v ^ 3) * v) :
    |δ| ≤ 3 * C_1 * (1 + u ^ 4 + v ^ 4) := by
  have hv1 : v ≤ 1 + v ^ 4 := by
    simpa only [pow_one] using scaleDelta_pow_le_one_add_pow hv (by omega : 1 ≤ 4)
  have huv := scaleDelta_pow_mul_pow_le_add_pow hu hv 3 1
  have hv3_1 : v ^ 3 * v = v ^ 4 := by ring
  have hu4_nn : 0 ≤ u ^ 4 := pow_nonneg hu 4
  have hpoly : (1 + u ^ 3 + v ^ 3) * v ≤ 3 * (1 + u ^ 4 + v ^ 4) := by
    calc (1 + u ^ 3 + v ^ 3) * v
        = v + u ^ 3 * v ^ 1 + v ^ 3 * v := by ring
      _ ≤ (1 + v ^ 4) + (u ^ (3 + 1) + v ^ (3 + 1)) + v ^ 4 :=
          add_le_add (add_le_add hv1 huv) hv3_1.le
      _ = 1 + u ^ 4 + 3 * v ^ 4 := by ring
      _ ≤ 3 * (1 + u ^ 4 + v ^ 4) := by linarith
  calc |δ| ≤ C_1 * (1 + u ^ 3 + v ^ 3) * v := h
    _ = C_1 * ((1 + u ^ 3 + v ^ 3) * v) := mul_assoc _ _ _
    _ ≤ C_1 * (3 * (1 + u ^ 4 + v ^ 4)) := mul_le_mul_of_nonneg_left hpoly hC1_0
    _ = 3 * C_1 * (1 + u ^ 4 + v ^ 4) := by ring

private lemma sq_sub_le_pow8 {δ C_1 u v : ℝ}
    (h : |δ| ≤ 3 * C_1 * (1 + u ^ 4 + v ^ 4)) :
    δ ^ 2 ≤ 27 * C_1 ^ 2 * (1 + u ^ 8 + v ^ 8) := by
  have h1 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h1
  have h2 : (1 + u ^ 4 + v ^ 4) ^ 2 ≤ 3 * (1 + u ^ 8 + v ^ 8) :=
    (add_three_sq_le 1 (u ^ 4) (v ^ 4)).trans_eq (by ring)
  calc δ ^ 2 ≤ (3 * C_1) ^ 2 * (1 + u ^ 4 + v ^ 4) ^ 2 := h1.trans_eq (by ring)
    _ ≤ (3 * C_1) ^ 2 * (3 * (1 + u ^ 8 + v ^ 8)) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = 27 * C_1 ^ 2 * (1 + u ^ 8 + v ^ 8) := by ring

private lemma abs_sq_mul_le_prod {a b A B p₁ p₂ w P W : ℝ}
    (ha : a ^ 2 ≤ A * p₁) (hb : |b| ≤ B * p₂ * w)
    (hw : w ≤ W) (hp : p₁ * p₂ ≤ 8 * P)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hW : 0 ≤ W) :
    |a ^ 2 * b| ≤ 8 * A * B * P * W := by
  rw [abs_mul, abs_pow, sq_abs]
  have hb' : |b| ≤ B * p₂ * W := hb.trans (mul_le_mul_of_nonneg_left hw (mul_nonneg hB hp₂))
  calc a ^ 2 * |b|
      ≤ (A * p₁) * (B * p₂ * W) := mul_le_mul ha hb' (abs_nonneg _) (mul_nonneg hA hp₁)
    _ = A * B * (p₁ * p₂) * W := by ring
    _ ≤ A * B * (8 * P) * W :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (mul_nonneg hA hB)) hW
    _ = 8 * A * B * P * W := by ring

private lemma abs_mul_nonneg_le_prod {a b A B p₁ p₂ w P W : ℝ}
    (ha : |a| ≤ A * p₁) (hb : b ≤ B * p₂ * w)
    (hw : w ≤ W) (hp : p₁ * p₂ ≤ 8 * P)
    (hb0 : 0 ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hW : 0 ≤ W) :
    |a * b| ≤ 8 * A * B * P * W := by
  rw [abs_mul, abs_of_nonneg hb0]
  have hb' : b ≤ B * p₂ * W := hb.trans (mul_le_mul_of_nonneg_left hw (mul_nonneg hB hp₂))
  calc |a| * b
      ≤ (A * p₁) * (B * p₂ * W) := mul_le_mul ha hb' hb0 (mul_nonneg hA hp₁)
    _ = A * B * (p₁ * p₂) * W := by ring
    _ ≤ A * B * (8 * P) * W :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (mul_nonneg hA hB)) hW
    _ = 8 * A * B * P * W := by ring

private lemma abs_seven_signed_sum_le (a₁ b₁ a₂ a₃ a₄ a₅ a₆ a₇ : ℝ) :
    |-a₁ * b₁ - a₂ + a₃ + a₄ + a₅ - a₆ - a₇| ≤
      |a₁ * b₁| + |a₂| + |a₃| + |a₄| + |a₅| + |a₆| + |a₇| := by
  have h1 := abs_sub (-a₁ * b₁ - a₂ + a₃ + a₄ + a₅ - a₆) a₇
  have h2 := abs_sub (-a₁ * b₁ - a₂ + a₃ + a₄ + a₅) a₆
  have h3 := abs_add_three_le (-a₁ * b₁ - a₂ + a₃) a₄ a₅
  have h4 := abs_add_le (-a₁ * b₁ - a₂) a₃
  have h5 := (abs_sub (-a₁ * b₁) a₂).trans_eq (by rw [neg_mul, abs_neg])
  linarith

private lemma scale_g_combine_terms
    {F₀ Fstar Δ₀ L e₁ v₂ u v₀ V₂ V₈ C_F C_1 C_2 C_t C_g G₀ : ℝ}
    (hCF_0 : 0 ≤ C_F) (hC1_0 : 0 ≤ C_1) (hC2_0 : 0 ≤ C_2) (hCt_0 : 0 ≤ C_t) (hCg_0 : 0 ≤ C_g)
    (hG0 : 0 ≤ G₀) (hu0 : 0 ≤ u) (hv0 : 0 ≤ v₀) (hV2_0 : 0 ≤ V₂) (hV8_0 : 0 ≤ V₈)
    (hv2_0 : 0 ≤ v₂)
    (hF0_le : |F₀| ≤ C_F * (1 + u ^ 4))
    (hF0_sq : F₀ ^ 2 ≤ 2 * C_F ^ 2 * (1 + u ^ 8))
    (hDL : |Δ₀ - L| ≤ 2 * (C_t + C_g) * (1 + u ^ 2) * (u ^ 2 + v₀ ^ 2 + v₀ ^ 8))
    (he1_le : |e₁| ≤ 2 * C_t * (1 + u ^ 2) * (V₂ + V₈))
    (hv2_le : v₂ ≤ 4 * C_1 ^ 2 * (1 + u ^ 6) * (V₂ + V₈))
    (hDk0_sq_6 : Δ₀ ^ 2 ≤ 4 * C_1 ^ 2 * (1 + u ^ 6) * (v₀ ^ 2 + v₀ ^ 8))
    (hDk0_abs : |Δ₀| ≤ 3 * C_1 * (1 + u ^ 4 + v₀ ^ 4))
    (hDk0_sq : Δ₀ ^ 2 ≤ 27 * C_1 ^ 2 * (1 + u ^ 8 + v₀ ^ 8))
    (hFs : |F₀ ^ 2 - Fstar ^ 2| ≤ C_2 * (1 + u ^ 7) * u)
    (hL : |L| ≤ G₀ * v₀) :
    |-F₀ ^ 2 * (Δ₀ - L) - (F₀ ^ 2 - Fstar ^ 2) * L +
        F₀ ^ 2 * e₁ + F₀ * v₂ + Δ₀ * v₂ - F₀ * Δ₀ ^ 2 - Δ₀ ^ 2 * e₁| ≤
      (16 * C_F ^ 2 * (2 * (C_t + C_g)) + 2 * C_2 * G₀ + 16 * C_F ^ 2 * (2 * C_t) +
        8 * C_F * (4 * C_1 ^ 2) + 8 * (3 * C_1) * (4 * C_1 ^ 2) +
        8 * C_F * (4 * C_1 ^ 2) + 8 * (27 * C_1 ^ 2) * (2 * C_t)) *
        (1 + u ^ 16 + v₀ ^ 16) * (u ^ 2 + v₀ ^ 2 + v₀ ^ 8 + V₂ + V₈) := by
  let P := 1 + u ^ 16 + v₀ ^ 16
  let W := u ^ 2 + v₀ ^ 2 + v₀ ^ 8 + V₂ + V₈
  have hW0 : 0 ≤ W := by dsimp [W]; positivity
  have h182 := one_add_poly_prod_le hu0 hv0 (by omega : 8 ≤ 16) (by omega : 2 ≤ 16)
    (by omega : 8 + 2 ≤ 16)
  have h146 := one_add_poly_prod_le hu0 hv0 (by omega : 4 ≤ 16) (by omega : 6 ≤ 16)
    (by omega : 4 + 6 ≤ 16)
  have hu8_2 : (1 + u ^ 8) * (1 + u ^ 2) ≤ 8 * P :=
    (mul_le_mul_of_nonneg_right (by linarith [pow_nonneg hv0 8]) (by positivity)).trans h182
  have hu4_6 : (1 + u ^ 4) * (1 + u ^ 6) ≤ 8 * P :=
    (mul_le_mul_of_nonneg_right (by linarith [pow_nonneg hv0 4]) (by positivity)).trans h146
  have hu7_P : 1 + u ^ 7 ≤ 2 * P := by
    dsimp [P]
    linarith [scaleDelta_pow_le_one_add_pow hu0 (by omega : 7 ≤ 16), pow_nonneg hu0 16,
      pow_nonneg hv0 16]
  have hW_uv : u ^ 2 + v₀ ^ 2 + v₀ ^ 8 ≤ W := by dsimp [W]; linarith
  have hW_V : V₂ + V₈ ≤ W := by dsimp [W]; linarith [sq_nonneg u, sq_nonneg v₀, pow_nonneg hv0 8]
  have hW_v : v₀ ^ 2 + v₀ ^ 8 ≤ W := by dsimp [W]; linarith [sq_nonneg u, hV2_0, hV8_0]
  have huv_W : u * v₀ ≤ W :=
    (mul_le_sq_add_sq u v₀).trans (by dsimp [W]; linarith [pow_nonneg hv0 8])
  have ht1 : |F₀ ^ 2 * (Δ₀ - L)| ≤ 16 * C_F ^ 2 * (2 * (C_t + C_g)) * P * W :=
    (abs_sq_mul_le_prod hF0_sq hDL hW_uv hu8_2
      (by positivity) (by positivity) (by positivity) (by positivity) hW0).trans_eq (by ring)
  have ht2 : |(F₀ ^ 2 - Fstar ^ 2) * L| ≤ 2 * C_2 * G₀ * P * W := by
    rw [abs_mul]
    calc |F₀ ^ 2 - Fstar ^ 2| * |L|
        ≤ (C_2 * (1 + u ^ 7) * u) * (G₀ * v₀) :=
          mul_le_mul hFs hL (abs_nonneg _) (by positivity)
      _ = C_2 * G₀ * (1 + u ^ 7) * (u * v₀) := by ring
      _ ≤ C_2 * G₀ * (2 * P) * W :=
          mul_le_mul (mul_le_mul_of_nonneg_left hu7_P (by positivity)) huv_W
            (mul_nonneg hu0 hv0) (by dsimp [P]; positivity)
      _ = 2 * C_2 * G₀ * P * W := by ring
  have ht3 : |F₀ ^ 2 * e₁| ≤ 16 * C_F ^ 2 * (2 * C_t) * P * W :=
    (abs_sq_mul_le_prod hF0_sq he1_le hW_V hu8_2
      (by positivity) (by positivity) (by positivity) (by positivity) hW0).trans_eq (by ring)
  have ht4 : |F₀ * v₂| ≤ 8 * C_F * (4 * C_1 ^ 2) * P * W :=
    abs_mul_nonneg_le_prod hF0_le hv2_le hW_V hu4_6
      hv2_0 hCF_0 (by positivity) (by positivity) (by positivity) hW0
  have ht5 : |Δ₀ * v₂| ≤ 8 * (3 * C_1) * (4 * C_1 ^ 2) * P * W :=
    abs_mul_nonneg_le_prod hDk0_abs hv2_le hW_V h146
      hv2_0 (by positivity) (by positivity) (by positivity) (by positivity) hW0
  have ht6 : |F₀ * Δ₀ ^ 2| ≤ 8 * C_F * (4 * C_1 ^ 2) * P * W :=
    abs_mul_nonneg_le_prod hF0_le hDk0_sq_6 hW_v hu4_6
      (sq_nonneg _) hCF_0 (by positivity) (by positivity) (by positivity) hW0
  have ht7 : |Δ₀ ^ 2 * e₁| ≤ 8 * (27 * C_1 ^ 2) * (2 * C_t) * P * W :=
    abs_sq_mul_le_prod hDk0_sq he1_le hW_V h182
      (by positivity) (by positivity) (by positivity) (by positivity) hW0
  have htri := abs_seven_signed_sum_le (F₀ ^ 2) (Δ₀ - L) ((F₀ ^ 2 - Fstar ^ 2) * L)
    (F₀ ^ 2 * e₁) (F₀ * v₂) (Δ₀ * v₂) (F₀ * Δ₀ ^ 2) (Δ₀ ^ 2 * e₁)
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    ht1 ht2) ht3) ht4) ht5) ht6) ht7
  calc |-F₀ ^ 2 * (Δ₀ - L) - (F₀ ^ 2 - Fstar ^ 2) * L +
        F₀ ^ 2 * e₁ + F₀ * v₂ + Δ₀ * v₂ - F₀ * Δ₀ ^ 2 - Δ₀ ^ 2 * e₁|
      ≤ |F₀ ^ 2 * (Δ₀ - L)| + |(F₀ ^ 2 - Fstar ^ 2) * L| + |F₀ ^ 2 * e₁| +
          |F₀ * v₂| + |Δ₀ * v₂| + |F₀ * Δ₀ ^ 2| + |Δ₀ ^ 2 * e₁| := htri
    _ ≤ 16 * C_F ^ 2 * (2 * (C_t + C_g)) * P * W + 2 * C_2 * G₀ * P * W +
          16 * C_F ^ 2 * (2 * C_t) * P * W + 8 * C_F * (4 * C_1 ^ 2) * P * W +
          8 * (3 * C_1) * (4 * C_1 ^ 2) * P * W + 8 * C_F * (4 * C_1 ^ 2) * P * W +
          8 * (27 * C_1 ^ 2) * (2 * C_t) * P * W := hsum
    _ = (16 * C_F ^ 2 * (2 * (C_t + C_g)) + 2 * C_2 * G₀ + 16 * C_F ^ 2 * (2 * C_t) +
          8 * C_F * (4 * C_1 ^ 2) + 8 * (3 * C_1) * (4 * C_1 ^ 2) +
          8 * C_F * (4 * C_1 ^ 2) + 8 * (27 * C_1 ^ 2) * (2 * C_t)) * P * W := by ring

/-- Pointwise polynomial remainder bound for the linearized first-order scaling numerator
$F(\tilde{\mathbf{x}}_{k_0}) \mathbb{E}_{\tilde{\mathbf{x}}}[F(\tilde{\mathbf{x}})^2] -
F(\tilde{\mathbf{x}}_{k_0})^2 \mathbb{E}_{\tilde{\mathbf{x}}}[F(\tilde{\mathbf{x}})] +
F(\mathbf{x}^*)^2 \langle \nabla F(\mathbf{x}^*), \tilde{\mathbf{x}}_{k_0} -
\bar{\mathbf{x}} \rangle$ under `HasBoundedFourthDeriv`. -/
lemma scale_g_remainder_bound {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) :
    ∃ C ≥ (0 : ℝ), ∀ {n : ℕ}, 1 ≤ n →
      ∀ (x : Fin n → EuclideanSpace ℝ (Fin d)) (k₀ : Fin n → Fin n),
      |F (bootstrapMean x k₀) *
          bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ (F (bootstrapMean x k₁)) ^ 2) -
        (F (bootstrapMean x k₀)) ^ 2 *
          bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ F (bootstrapMean x k₁)) +
        (F (xStar μ)) ^ 2 * ⟪gradVec F (xStar μ), bootstrapMean x k₀ - sampleAvg x⟫_ℝ| ≤
        C * (1 + ‖sampleAvg x - xStar μ‖ ^ 16 + ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 16) *
          (‖sampleAvg x - xStar μ‖ ^ 2 + ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 2 +
            ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 8 +
            bootstrapSingleExpect
              (fun k₁ : Fin n → Fin n ↦ ‖bootstrapMean x k₁ - sampleAvg x‖ ^ 2) +
            bootstrapSingleExpect
              (fun k₁ : Fin n → Fin n ↦ ‖bootstrapMean x k₁ - sampleAvg x‖ ^ 8)) := by
  obtain ⟨C_F, hCF_0, hCF⟩ := exists_abs_le_of_hasBoundedFourthDeriv hF (xStar μ)
  obtain ⟨C_1, hC1_0, hC1⟩ := exists_abs_sub_le_of_hasBoundedFourthDeriv hF (xStar μ)
  obtain ⟨C_2, hC2_0, hC2⟩ := exists_sq_sub_sq_le_of_hasBoundedFourthDeriv hF (xStar μ)
  obtain ⟨C_t, hCt_0, ht⟩ := abs_F_sub_taylor1_le hF (xStar μ)
  obtain ⟨C_g, hCg_0, hg⟩ := abs_inner_gradVec_sub_le hF (xStar μ)
  let K_F : ℝ := C_F ^ 2
  let K_t : ℝ := 2 * (C_t + C_g)
  let K_e1 : ℝ := 2 * C_t
  let K_v2 : ℝ := 4 * C_1 ^ 2
  let K_d : ℝ := 3 * C_1
  let K_d2 : ℝ := 27 * C_1 ^ 2
  let C : ℝ := 16 * K_F * K_t + 2 * C_2 * ‖gradVec F (xStar μ)‖ + 16 * K_F * K_e1 +
    8 * C_F * K_v2 + 8 * K_d * K_v2 + 8 * C_F * K_v2 + 8 * K_d2 * K_e1
  refine ⟨C, by dsimp [C, K_F, K_t, K_e1, K_v2, K_d, K_d2]; positivity, fun {n} hn x k₀ ↦ ?_⟩
  let F₀ := F (sampleAvg x)
  let Fstar := F (xStar μ)
  let Δ : (Fin n → Fin n) → ℝ := fun k₁ ↦ F (bootstrapMean x k₁) - F₀
  let e₁ : ℝ := bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ F (bootstrapMean x k₁)) - F₀
  let v₂ : ℝ := bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ (Δ k₁) ^ 2)
  let u := ‖sampleAvg x - xStar μ‖
  let v : (Fin n → Fin n) → ℝ := fun k₁ ↦ ‖bootstrapMean x k₁ - sampleAvg x‖
  let V₂ := bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ (v k₁) ^ 2)
  let V₈ := bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ (v k₁) ^ 8)
  let L := ⟪gradVec F (xStar μ), bootstrapMean x k₀ - sampleAvg x⟫_ℝ
  have hu0 : 0 ≤ u := norm_nonneg _
  have hv0 : ∀ k₁, 0 ≤ v k₁ := fun _ ↦ norm_nonneg _
  have hV2_0 : 0 ≤ V₂ := bootstrapSingleExpect_nonneg fun _ ↦ sq_nonneg _
  have hV8_0 : 0 ≤ V₈ := bootstrapSingleExpect_nonneg fun k₁ ↦ pow_nonneg (hv0 k₁) 8
  have hv2_0 : 0 ≤ v₂ := bootstrapSingleExpect_nonneg fun _ ↦ sq_nonneg _
  have hF0_le : |F₀| ≤ C_F * (1 + u ^ 4) := hCF (sampleAvg x)
  have hF0_sq : F₀ ^ 2 ≤ 2 * K_F * (1 + u ^ 8) := sq_le_of_abs_le_one_add_pow4 hF0_le
  have hDL_k : ∀ k₁ : Fin n → Fin n,
      |Δ k₁ - ⟪gradVec F (sampleAvg x), bootstrapMean x k₁ - sampleAvg x⟫_ℝ| ≤
        K_e1 * (1 + u ^ 2) * ((v k₁) ^ 2 + (v k₁) ^ 8) :=
    fun k₁ ↦ abs_sub_taylor1_sq_eight_le hCt_0 (ht (sampleAvg x) (bootstrapMean x k₁))
  have hDL : |Δ k₀ - L| ≤ K_t * (1 + u ^ 2) * (u ^ 2 + (v k₀) ^ 2 + (v k₀) ^ 8) :=
    abs_sub_target_lin_le hCt_0 hCg_0 (hDL_k k₀) (hg (sampleAvg x) (bootstrapMean x k₀))
  have he1_le : |e₁| ≤ K_e1 * (1 + u ^ 2) * (V₂ + V₈) :=
    abs_bootstrapSingleExpect_sub_le hn F x hDL_k
  have hDk_sq : ∀ k₁ : Fin n → Fin n,
      (Δ k₁) ^ 2 ≤ K_v2 * (1 + u ^ 6) * ((v k₁) ^ 2 + (v k₁) ^ 8) :=
    fun k₁ ↦ sq_sub_le_six_eight hu0 (hv0 k₁) (hC1 (sampleAvg x) (bootstrapMean x k₁))
  have hv2_le : v₂ ≤ K_v2 * (1 + u ^ 6) * (V₂ + V₈) := by
    have hm := bootstrapSingleExpect_mono hDk_sq
    rw [bootstrapSingleExpect_const_mul, bootstrapSingleExpect_add] at hm; exact hm
  have hDk0_abs : |Δ k₀| ≤ K_d * (1 + u ^ 4 + (v k₀) ^ 4) :=
    abs_sub_le_pow4 hC1_0 hu0 (hv0 k₀) (hC1 (sampleAvg x) (bootstrapMean x k₀))
  have hDk0_sq : (Δ k₀) ^ 2 ≤ K_d2 * (1 + u ^ 8 + (v k₀) ^ 8) := sq_sub_le_pow8 hDk0_abs
  have hFs : |F₀ ^ 2 - Fstar ^ 2| ≤ C_2 * (1 + u ^ 7) * u := by
    have h := hC2 (xStar μ) (sampleAvg x)
    rw [sub_self, norm_zero, zero_pow (by omega : 7 ≠ 0), add_zero] at h
    exact h
  have hL : |L| ≤ ‖gradVec F (xStar μ)‖ * v k₀ := abs_real_inner_le_norm _ _
  rw [scale_g_algebraic_eq hn F x k₀ Fstar L]
  exact scale_g_combine_terms hCF_0 hC1_0 hC2_0 hCt_0 hCg_0 (norm_nonneg _)
    hu0 (hv0 k₀) hV2_0 hV8_0 hv2_0 hF0_le hF0_sq hDL he1_le hv2_le (hDk_sq k₀)
    hDk0_abs hDk0_sq hFs hL

end Papers.arxiv_2208_07996
