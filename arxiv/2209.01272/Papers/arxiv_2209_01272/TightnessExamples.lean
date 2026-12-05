module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moslem Zamani, Hadi Abbaszadehpeivasti,
   Etienne de Klerk, "Convergence rate analysis of the gradient descent-ascent method for
   convex-concave saddle-point problems", arXiv:2209.01272, https://arxiv.org/abs/2209.01272.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2209_01272.Defs
import Papers.arxiv_2209_01272.StrongConvexRate
import PaperLib.Optimization.FirstOrder.ConvexGradient

/-!
# Tightness Examples and Counterexample Without Strong Convexity

This module formalizes the bilinear saddle-point problem `(bP)` on `ℝ² × ℝ²` and proves the
tightness and necessity results from Section 2 of Zamani, Abbaszadehpeivasti, and de Klerk
(`arXiv:2209.01272`):

* `Papers.arxiv_2209_01272.bilinearSaddle`: The bilinear saddle-point problem `(bP)` on
  `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2209_01272.gradX_bilinearSaddle`,
  `Papers.arxiv_2209_01272.gradY_bilinearSaddle`: Explicit partial gradients of `(bP)`.
* `Papers.arxiv_2209_01272.bilinearSaddle_isSmoothConvexConcave`: Membership of `(bP)` in
  `ℱ(Lx, Ly, Lxy, μx, μy)`.
* `Papers.arxiv_2209_01272.bilinearSaddle_zero_mem_saddlePointSet`,
  `Papers.arxiv_2209_01272.bilinearSaddle_mem_saddlePointSet_iff`,
  `Papers.arxiv_2209_01272.bilinearSaddle_unique_saddlePoint_of_pos`: Saddle-point
  characterization and uniqueness for `(bP)`.
* `Papers.arxiv_2209_01272.prop2_exact_one_iteration`: Exactness of the one-iteration GDA rate
  when `Lx = Ly` and `min μx μy > 0` (Proposition 2.4).
* `Papers.arxiv_2209_01272.prop_no_strong_convexity_counterexample`: Non-contraction
  counterexample without strong convexity in `x` (Proposition 2.5).
-/

public section

namespace Papers.arxiv_2209_01272

open scoped RealInnerProductSpace
open Set PaperLib.Optimization.FirstOrder

/-! ### Private Euclidean `ℝ²` quadratic helpers -/

private lemma euclid2_inner (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma euclid2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, euclid2_inner]
  ring

private lemma euclid2_ext {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma hasFDerivAt_quad2 (a b c₀ c₁ d : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt
      (fun u : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * (a * u 0 ^ 2 + b * u 1 ^ 2) + c₀ * u 0 + c₁ * u 1 + d)
      (innerSL ℝ (WithLp.toLp 2 ![a * x 0 + c₀, b * x 1 + c₁])) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  set M : ℝ := (|a| + |b|) / 2 + 1
  have hM : 0 < M := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) (div_pos hε hM)] with h hh
  have hh_lt : ‖h‖ < ε / M := by simpa [Metric.mem_ball, dist_zero_right] using hh
  have hval :
      ((1 / 2 : ℝ) * (a * (x + h) 0 ^ 2 + b * (x + h) 1 ^ 2) +
          c₀ * (x + h) 0 + c₁ * (x + h) 1 + d) -
        ((1 / 2 : ℝ) * (a * x 0 ^ 2 + b * x 1 ^ 2) + c₀ * x 0 + c₁ * x 1 + d) -
        innerSL ℝ (WithLp.toLp 2 ![a * x 0 + c₀, b * x 1 + c₁]) h =
      (1 / 2 : ℝ) * (a * h 0 ^ 2 + b * h 1 ^ 2) := by
    simp only [innerSL_apply_apply, euclid2_inner, PiLp.add_apply]
    change _ - _ - ((a * x 0 + c₀) * h 0 + (b * x 1 + c₁) * h 1) = _
    ring
  rw [hval, Real.norm_eq_abs]
  have hsq := euclid2_norm_sq h
  have h0_le : h 0 ^ 2 ≤ ‖h‖ ^ 2 := by nlinarith [sq_nonneg (h 1)]
  have h1_le : h 1 ^ 2 ≤ ‖h‖ ^ 2 := by nlinarith [sq_nonneg (h 0)]
  have habs : |(1 / 2 : ℝ) * (a * h 0 ^ 2 + b * h 1 ^ 2)| ≤ M * ‖h‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    have htri : |a * h 0 ^ 2 + b * h 1 ^ 2| ≤ |a| * h 0 ^ 2 + |b| * h 1 ^ 2 := by
      calc |a * h 0 ^ 2 + b * h 1 ^ 2|
          ≤ |a * h 0 ^ 2| + |b * h 1 ^ 2| := abs_add_le _ _
        _ = |a| * h 0 ^ 2 + |b| * h 1 ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (h 0)), abs_of_nonneg (sq_nonneg (h 1))]
    have hle1 : |a| * h 0 ^ 2 + |b| * h 1 ^ 2 ≤ (|a| + |b|) * ‖h‖ ^ 2 := by
      nlinarith [abs_nonneg a, abs_nonneg b]
    dsimp only [M]
    nlinarith [sq_nonneg ‖h‖]
  have hmul : M * ‖h‖ ≤ ε := by
    have := mul_le_mul_of_nonneg_left hh_lt.le hM.le
    rwa [mul_div_cancel₀ _ hM.ne'] at this
  calc |(1 / 2 : ℝ) * (a * h 0 ^ 2 + b * h 1 ^ 2)|
      ≤ M * ‖h‖ ^ 2 := habs
    _ = (M * ‖h‖) * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hmul (norm_nonneg h)

private lemma hasLipschitzGrad_quad2 {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (c₀ c₁ d : ℝ) :
    TauCeti.HasLipschitzGrad a
      (fun u : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * (a * u 0 ^ 2 + b * u 1 ^ 2) + c₀ * u 0 + c₁ * u 1 + d)
      (fun u : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 ![a * u 0 + c₀, b * u 1 + c₁]) := by
  have ha0 : 0 ≤ a := hb0.trans hba
  refine TauCeti.hasLipschitzGrad_iff.2 ⟨ha0, hasFDerivAt_quad2 a b c₀ c₁ d, fun x₁ x₂ ↦ ?_⟩
  have hsq :
      ‖WithLp.toLp 2 ![a * x₁ 0 + c₀, b * x₁ 1 + c₁] -
          WithLp.toLp 2 ![a * x₂ 0 + c₀, b * x₂ 1 + c₁]‖ ^ 2 ≤
        (a * ‖x₁ - x₂‖) ^ 2 := by
    rw [euclid2_norm_sq, mul_pow, euclid2_norm_sq]
    simp only [PiLp.sub_apply]
    change (a * x₁ 0 + c₀ - (a * x₂ 0 + c₀)) ^ 2 + (b * x₁ 1 + c₁ - (b * x₂ 1 + c₁)) ^ 2 ≤ _
    have hb2 : b ^ 2 ≤ a ^ 2 := by nlinarith
    have hdiff :
        (a * x₁ 0 + c₀ - (a * x₂ 0 + c₀)) ^ 2 + (b * x₁ 1 + c₁ - (b * x₂ 1 + c₁)) ^ 2 =
          a ^ 2 * (x₁ 0 - x₂ 0) ^ 2 + b ^ 2 * (x₁ 1 - x₂ 1) ^ 2 := by ring
    rw [hdiff]
    nlinarith [sq_nonneg (x₁ 1 - x₂ 1)]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![a * x₁ 0 + c₀, b * x₁ 1 + c₁] -
      WithLp.toLp 2 ![a * x₂ 0 + c₀, b * x₂ 1 + c₁]),
    mul_nonneg ha0 (norm_nonneg (x₁ - x₂))]

private lemma strongConvexOn_quad2 {a b : ℝ} (hba : b ≤ a) (c₀ c₁ d : ℝ) :
    StrongConvexOn univ b
      (fun u : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * (a * u 0 ^ 2 + b * u 1 ^ 2) + c₀ * u 0 + c₁ * u 1 + d) := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun x₁ _ x₂ _ t₁ t₂ ht₁ ht₂ ht12 ↦ ?_⟩
  simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, euclid2_norm_sq]
  have hid :
      t₁ * x₁ 0 ^ 2 + t₂ * x₂ 0 ^ 2 - (t₁ * x₁ 0 + t₂ * x₂ 0) ^ 2 =
        t₁ * t₂ * (x₁ 0 - x₂ 0) ^ 2 := by
    calc t₁ * x₁ 0 ^ 2 + t₂ * x₂ 0 ^ 2 - (t₁ * x₁ 0 + t₂ * x₂ 0) ^ 2
        = (t₁ + t₂) * (t₁ * x₁ 0 ^ 2 + t₂ * x₂ 0 ^ 2) - (t₁ * x₁ 0 + t₂ * x₂ 0) ^ 2 := by
          rw [ht12, one_mul]
      _ = t₁ * t₂ * (x₁ 0 - x₂ 0) ^ 2 := by ring
  have h1 :
      (1 / 2 : ℝ) * (a * (t₁ * x₁ 0 + t₂ * x₂ 0) ^ 2 + b * (t₁ * x₁ 1 + t₂ * x₂ 1) ^ 2) +
          c₀ * (t₁ * x₁ 0 + t₂ * x₂ 0) + c₁ * (t₁ * x₁ 1 + t₂ * x₂ 1) + d -
          b / 2 * ((t₁ * x₁ 0 + t₂ * x₂ 0) ^ 2 + (t₁ * x₁ 1 + t₂ * x₂ 1) ^ 2) =
        (1 / 2 : ℝ) * (a - b) * (t₁ * x₁ 0 + t₂ * x₂ 0) ^ 2 +
          c₀ * (t₁ * x₁ 0 + t₂ * x₂ 0) + c₁ * (t₁ * x₁ 1 + t₂ * x₂ 1) + d := by ring
  have h2 :
      t₁ * ((1 / 2 : ℝ) * (a * x₁ 0 ^ 2 + b * x₁ 1 ^ 2) + c₀ * x₁ 0 + c₁ * x₁ 1 + d -
            b / 2 * (x₁ 0 ^ 2 + x₁ 1 ^ 2)) +
          t₂ * ((1 / 2 : ℝ) * (a * x₂ 0 ^ 2 + b * x₂ 1 ^ 2) + c₀ * x₂ 0 + c₁ * x₂ 1 + d -
            b / 2 * (x₂ 0 ^ 2 + x₂ 1 ^ 2)) =
        (1 / 2 : ℝ) * (a - b) * (t₁ * x₁ 0 ^ 2 + t₂ * x₂ 0 ^ 2) +
          c₀ * (t₁ * x₁ 0 + t₂ * x₂ 0) + c₁ * (t₁ * x₁ 1 + t₂ * x₂ 1) + (t₁ + t₂) * d := by ring
  rw [h1, h2, ht12, one_mul]
  have hnonneg : 0 ≤ t₁ * t₂ * (x₁ 0 - x₂ 0) ^ 2 := by
    exact mul_nonneg (mul_nonneg ht₁ ht₂) (sq_nonneg _)
  have hmul : 0 ≤ (1 / 2 : ℝ) * (a - b) *
      (t₁ * x₁ 0 ^ 2 + t₂ * x₂ 0 ^ 2 - (t₁ * x₁ 0 + t₂ * x₂ 0) ^ 2) := by
    rw [hid]
    exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hba)) hnonneg
  linarith

/-! ### Bilinear saddle-point problem `(bP)` -/

/-- The bilinear saddle-point problem `(bP)` on `ℝ² × ℝ²` with diagonal quadratic blocks
`(Lx, μx)` and `(Ly, μy)` and off-diagonal coupling `Lxy`. -/
noncomputable def bilinearSaddle (Lx Ly Lxy μx μy : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (Lx * x 0 ^ 2 + μx * x 1 ^ 2) + Lxy * (x 0 * y 1 + x 1 * y 0) -
    (1 / 2 : ℝ) * (Ly * y 0 ^ 2 + μy * y 1 ^ 2)

/-- Defining formula for `bilinearSaddle`. -/
theorem bilinearSaddle_def (Lx Ly Lxy μx μy : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    bilinearSaddle Lx Ly Lxy μx μy x y =
      (1 / 2 : ℝ) * (Lx * x 0 ^ 2 + μx * x 1 ^ 2) + Lxy * (x 0 * y 1 + x 1 * y 0) -
        (1 / 2 : ℝ) * (Ly * y 0 ^ 2 + μy * y 1 ^ 2) := by rfl

/-- Explicit partial gradient of `bilinearSaddle` with respect to `x`. -/
theorem gradX_bilinearSaddle (Lx Ly Lxy μx μy : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    gradX (bilinearSaddle Lx Ly Lxy μx μy) x y =
      WithLp.toLp 2 ![Lx * x 0 + Lxy * y 1, μx * x 1 + Lxy * y 0] := by
  refine gradX_eq_of_hasGradientAt (hasGradientAt_iff_hasFDerivAt_innerSL.2 ?_)
  have h := hasFDerivAt_quad2 Lx μx (Lxy * y 1) (Lxy * y 0)
    (-(1 / 2 : ℝ) * (Ly * y 0 ^ 2 + μy * y 1 ^ 2)) x
  convert h using 1
  ext u
  rw [bilinearSaddle_def]
  ring

/-- Explicit partial gradient of `bilinearSaddle` with respect to `y`. -/
theorem gradY_bilinearSaddle (Lx Ly Lxy μx μy : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    gradY (bilinearSaddle Lx Ly Lxy μx μy) x y =
      WithLp.toLp 2 ![Lxy * x 1 - Ly * y 0, Lxy * x 0 - μy * y 1] := by
  refine gradY_eq_of_hasGradientAt (hasGradientAt_iff_hasFDerivAt_innerSL.2 ?_)
  have h := hasFDerivAt_quad2 (-Ly) (-μy) (Lxy * x 1) (Lxy * x 0)
    ((1 / 2 : ℝ) * (Lx * x 0 ^ 2 + μx * x 1 ^ 2)) y
  convert h using 1
  · ext v
    rw [bilinearSaddle_def]
    ring
  · congr 1
    apply euclid2_ext <;> simp [sub_eq_add_neg, add_comm]

/-- Membership of `bilinearSaddle` in `ℱ(Lx, Ly, Lxy, μx, μy)`. -/
theorem bilinearSaddle_isSmoothConvexConcave {Lx Ly Lxy μx μy : ℝ}
    (hμx : 0 ≤ μx) (hμxLx : μx ≤ Lx) (hμy : 0 ≤ μy) (hμyLy : μy ≤ Ly) (hLxy : 0 ≤ Lxy) :
    IsSmoothConvexConcave Lx Ly Lxy μx μy (bilinearSaddle Lx Ly Lxy μx μy) := by
  have hLx : 0 ≤ Lx := hμx.trans hμxLx
  have hLy : 0 ≤ Ly := hμy.trans hμyLy
  refine isSmoothConvexConcave_iff.2 ⟨hLx, hLy, hLxy, hμx, hμy, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    have hq := hasLipschitzGrad_quad2 hμx hμxLx (Lxy * y 1) (Lxy * y 0)
      (-(1 / 2 : ℝ) * (Ly * y 0 ^ 2 + μy * y 1 ^ 2))
    have hfeq : (fun x ↦ bilinearSaddle Lx Ly Lxy μx μy x y) =
        (fun x : EuclideanSpace ℝ (Fin 2) ↦
          (1 / 2 : ℝ) * (Lx * x 0 ^ 2 + μx * x 1 ^ 2) +
            Lxy * y 1 * x 0 + Lxy * y 0 * x 1 +
            -(1 / 2 : ℝ) * (Ly * y 0 ^ 2 + μy * y 1 ^ 2)) := by
      ext x; rw [bilinearSaddle_def]; ring
    have hgeq : (fun x ↦ gradX (bilinearSaddle Lx Ly Lxy μx μy) x y) =
        (fun x : EuclideanSpace ℝ (Fin 2) ↦
          WithLp.toLp 2 ![Lx * x 0 + Lxy * y 1, μx * x 1 + Lxy * y 0]) := by
      funext x; exact gradX_bilinearSaddle Lx Ly Lxy μx μy x y
    rw [hfeq, hgeq]
    exact hq
  · intro x
    have hq := (hasLipschitzGrad_quad2 hμy hμyLy (-Lxy * x 1) (-Lxy * x 0)
      (-(1 / 2 : ℝ) * (Lx * x 0 ^ 2 + μx * x 1 ^ 2))).neg
    have hfeq : (fun y ↦ bilinearSaddle Lx Ly Lxy μx μy x y) =
        -(fun y : EuclideanSpace ℝ (Fin 2) ↦
          (1 / 2 : ℝ) * (Ly * y 0 ^ 2 + μy * y 1 ^ 2) +
            -Lxy * x 1 * y 0 + -Lxy * x 0 * y 1 +
            -(1 / 2 : ℝ) * (Lx * x 0 ^ 2 + μx * x 1 ^ 2)) := by
      ext y; simp only [Pi.neg_apply]; rw [bilinearSaddle_def]; ring
    have hgeq : (fun y ↦ gradY (bilinearSaddle Lx Ly Lxy μx μy) x y) =
        -(fun y : EuclideanSpace ℝ (Fin 2) ↦
          WithLp.toLp 2 ![Ly * y 0 + -Lxy * x 1, μy * y 1 + -Lxy * x 0]) := by
      funext y
      simp only [Pi.neg_apply, gradY_bilinearSaddle]
      apply euclid2_ext <;> simp <;> ring
    rw [hfeq, hgeq]
    exact hq
  · intro x y₁ y₂
    rw [gradX_bilinearSaddle, gradX_bilinearSaddle]
    have hsq :
        ‖WithLp.toLp 2 ![Lx * x 0 + Lxy * y₂ 1, μx * x 1 + Lxy * y₂ 0] -
            WithLp.toLp 2 ![Lx * x 0 + Lxy * y₁ 1, μx * x 1 + Lxy * y₁ 0]‖ ^ 2 =
          (Lxy * ‖y₂ - y₁‖) ^ 2 := by
      rw [euclid2_norm_sq, mul_pow, euclid2_norm_sq]
      simp only [PiLp.sub_apply]
      change (Lx * x 0 + Lxy * y₂ 1 - (Lx * x 0 + Lxy * y₁ 1)) ^ 2 +
          (μx * x 1 + Lxy * y₂ 0 - (μx * x 1 + Lxy * y₁ 0)) ^ 2 = _
      ring
    nlinarith [norm_nonneg (WithLp.toLp 2 ![Lx * x 0 + Lxy * y₂ 1, μx * x 1 + Lxy * y₂ 0] -
        WithLp.toLp 2 ![Lx * x 0 + Lxy * y₁ 1, μx * x 1 + Lxy * y₁ 0]),
      mul_nonneg hLxy (norm_nonneg (y₂ - y₁))]
  · intro x₁ x₂ y
    rw [gradY_bilinearSaddle, gradY_bilinearSaddle]
    have hsq :
        ‖WithLp.toLp 2 ![Lxy * x₂ 1 - Ly * y 0, Lxy * x₂ 0 - μy * y 1] -
            WithLp.toLp 2 ![Lxy * x₁ 1 - Ly * y 0, Lxy * x₁ 0 - μy * y 1]‖ ^ 2 =
          (Lxy * ‖x₂ - x₁‖) ^ 2 := by
      rw [euclid2_norm_sq, mul_pow, euclid2_norm_sq]
      simp only [PiLp.sub_apply]
      change (Lxy * x₂ 1 - Ly * y 0 - (Lxy * x₁ 1 - Ly * y 0)) ^ 2 +
          (Lxy * x₂ 0 - μy * y 1 - (Lxy * x₁ 0 - μy * y 1)) ^ 2 = _
      ring
    nlinarith [norm_nonneg (WithLp.toLp 2 ![Lxy * x₂ 1 - Ly * y 0, Lxy * x₂ 0 - μy * y 1] -
        WithLp.toLp 2 ![Lxy * x₁ 1 - Ly * y 0, Lxy * x₁ 0 - μy * y 1]),
      mul_nonneg hLxy (norm_nonneg (x₂ - x₁))]
  · intro y
    have hq := strongConvexOn_quad2 hμxLx (Lxy * y 1) (Lxy * y 0)
      (-(1 / 2 : ℝ) * (Ly * y 0 ^ 2 + μy * y 1 ^ 2))
    convert hq using 1
    ext x
    rw [bilinearSaddle_def]
    ring
  · intro x
    have hq := strongConvexOn_quad2 hμyLy (-Lxy * x 1) (-Lxy * x 0)
      (-(1 / 2 : ℝ) * (Lx * x 0 ^ 2 + μx * x 1 ^ 2))
    convert hq using 1
    ext y
    rw [bilinearSaddle_def]
    ring

/-- The origin `(0, 0)` is a saddle point of `bilinearSaddle`. -/
theorem bilinearSaddle_zero_mem_saddlePointSet {Lx Ly Lxy μx μy : ℝ}
    (hμx : 0 ≤ μx) (hμxLx : μx ≤ Lx) (hμy : 0 ≤ μy) (hμyLy : μy ≤ Ly) (hLxy : 0 ≤ Lxy) :
    WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), (0 : EuclideanSpace ℝ (Fin 2))) ∈
      saddlePointSet (bilinearSaddle Lx Ly Lxy μx μy) := by
  have hs := bilinearSaddle_isSmoothConvexConcave hμx hμxLx hμy hμyLy hLxy
  rw [mem_saddlePointSet_iff_grad_eq_zero hs]
  constructor
  · rw [gradX_bilinearSaddle]
    apply euclid2_ext <;> simp
  · rw [gradY_bilinearSaddle]
    apply euclid2_ext <;> simp

/-- Under positive block determinants `Lx * μy + Lxy ^ 2 > 0` and `μx * Ly + Lxy ^ 2 > 0`, the
origin `(0, 0)` is the unique saddle point of `bilinearSaddle`. -/
theorem bilinearSaddle_mem_saddlePointSet_iff {Lx Ly Lxy μx μy : ℝ}
    (hμx : 0 ≤ μx) (hμxLx : μx ≤ Lx) (hμy : 0 ≤ μy) (hμyLy : μy ≤ Ly) (hLxy : 0 ≤ Lxy)
    (hdet1 : 0 < Lx * μy + Lxy ^ 2) (hdet2 : 0 < μx * Ly + Lxy ^ 2)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    z ∈ saddlePointSet (bilinearSaddle Lx Ly Lxy μx μy) ↔
      z = WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), (0 : EuclideanSpace ℝ (Fin 2))) := by
  have hs := bilinearSaddle_isSmoothConvexConcave hμx hμxLx hμy hμyLy hLxy
  constructor
  · intro hz
    set x := (WithLp.ofLp z).1
    set y := (WithLp.ofLp z).2
    have hz_eq : z = WithLp.toLp 2 (x, y) := rfl
    rw [hz_eq, mem_saddlePointSet_iff_grad_eq_zero hs,
      gradX_bilinearSaddle, gradY_bilinearSaddle] at hz
    have hx0 : Lx * x 0 + Lxy * y 1 = 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hz.1
      simpa using this
    have hx1 : μx * x 1 + Lxy * y 0 = 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hz.1
      simpa using this
    have hy0 : Lxy * x 1 - Ly * y 0 = 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hz.2
      simpa using this
    have hy1 : Lxy * x 0 - μy * y 1 = 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hz.2
      simpa using this
    have h_x0 : x 0 = 0 := by
      have hmul : (Lx * μy + Lxy ^ 2) * x 0 = 0 := by linear_combination μy * hx0 + Lxy * hy1
      exact (mul_eq_zero.1 hmul).resolve_left hdet1.ne'
    have h_y1 : y 1 = 0 := by
      have hmul : (Lx * μy + Lxy ^ 2) * y 1 = 0 := by linear_combination Lxy * hx0 - Lx * hy1
      exact (mul_eq_zero.1 hmul).resolve_left hdet1.ne'
    have h_x1 : x 1 = 0 := by
      have hmul : (μx * Ly + Lxy ^ 2) * x 1 = 0 := by linear_combination Ly * hx1 + Lxy * hy0
      exact (mul_eq_zero.1 hmul).resolve_left hdet2.ne'
    have h_y0 : y 0 = 0 := by
      have hmul : (μx * Ly + Lxy ^ 2) * y 0 = 0 := by linear_combination Lxy * hx1 - μx * hy0
      exact (mul_eq_zero.1 hmul).resolve_left hdet2.ne'
    apply WithLp.ofLp_injective
    apply Prod.ext
    · exact euclid2_ext h_x0 h_x1
    · exact euclid2_ext h_y0 h_y1
  · rintro rfl
    exact bilinearSaddle_zero_mem_saddlePointSet hμx hμxLx hμy hμyLy hLxy

/-- Uniqueness of the saddle point `(0, 0)` of `bilinearSaddle` when `μx > 0` and `μy > 0`. -/
theorem bilinearSaddle_unique_saddlePoint_of_pos {Lx Ly Lxy μx μy : ℝ}
    (hμx : 0 < μx) (hμxLx : μx ≤ Lx) (hμy : 0 < μy) (hμyLy : μy ≤ Ly) (hLxy : 0 ≤ Lxy)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    z ∈ saddlePointSet (bilinearSaddle Lx Ly Lxy μx μy) ↔
      z = WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), (0 : EuclideanSpace ℝ (Fin 2))) := by
  have hLx : 0 < Lx := hμx.trans_le hμxLx
  have hLy : 0 < Ly := hμy.trans_le hμyLy
  exact bilinearSaddle_mem_saddlePointSet_iff hμx.le hμxLx hμy.le hμyLy hLxy
    (by positivity) (by positivity) z

/-! ### Private eigenvector identity for one-step GDA on `bilinearSaddle` -/

private lemma gda_bilinear_block_eigenvector {L μ Lxy t : ℝ}
    (hLxy : 0 < Lxy) (ht : 0 < t) :
    ∃ a b : ℝ,
      a ^ 2 + b ^ 2 = 1 ∧
      ((1 - t * μ) * a + t * Lxy * b) ^ 2 + (t * Lxy * a - (1 - t * L) * b) ^ 2 =
        gdaRate L μ Lxy t := by
  set d : ℝ := 2 - t * (L + μ)
  set β : ℝ := Real.sqrt ((L * t + μ * t - 2) ^ 2 + 4 * Lxy ^ 2 * t ^ 2)
  have hrad_pos : 0 < (L * t + μ * t - 2) ^ 2 + 4 * Lxy ^ 2 * t ^ 2 := by positivity
  have hβ_pos : 0 < β := Real.sqrt_pos.2 hrad_pos
  have hβ_sq : β ^ 2 = d ^ 2 + 4 * Lxy ^ 2 * t ^ 2 := by
    rw [Real.sq_sqrt hrad_pos.le]
    dsimp only [d]
    ring
  have hβ_gt_abs : |d| < β := by
    have hsq_lt : |d| ^ 2 < β ^ 2 := by
      rw [sq_abs, hβ_sq]
      nlinarith [sq_pos_of_pos (mul_pos hLxy ht)]
    nlinarith [abs_nonneg d, hβ_pos]
  set s : ℝ := d + β
  have hs_pos : 0 < s := by
    have := neg_abs_le d
    linarith
  set a : ℝ := Real.sqrt (s / (2 * β))
  set b : ℝ := Lxy * t * Real.sqrt (2 / (β * s))
  have ha_sq : a ^ 2 = s / (2 * β) := Real.sq_sqrt (by positivity)
  have hb_sq : b ^ 2 = Lxy ^ 2 * t ^ 2 * (2 / (β * s)) := by
    dsimp only [b]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have hab : a * b = Lxy * t / β := by
    dsimp only [a, b]
    have hmul : Real.sqrt (s / (2 * β)) * Real.sqrt (2 / (β * s)) = 1 / β := by
      rw [← Real.sqrt_mul (by positivity)]
      have hcancel : s / (2 * β) * (2 / (β * s)) = (1 / β) ^ 2 := by
        field_simp
      rw [hcancel, Real.sqrt_sq (by positivity)]
    calc Real.sqrt (s / (2 * β)) * (Lxy * t * Real.sqrt (2 / (β * s)))
        = Lxy * t * (Real.sqrt (s / (2 * β)) * Real.sqrt (2 / (β * s))) := by ring
      _ = Lxy * t * (1 / β) := by rw [hmul]
      _ = Lxy * t / β := by ring
  have hsum : a ^ 2 + b ^ 2 = 1 := by
    rw [ha_sq, hb_sq]
    field_simp
    have : 4 * Lxy ^ 2 * t ^ 2 = β ^ 2 - d ^ 2 := by linarith
    dsimp only [s]
    nlinarith
  have hdiff : a ^ 2 - b ^ 2 = d / β := by
    rw [ha_sq, hb_sq]
    field_simp
    have : 4 * Lxy ^ 2 * t ^ 2 = β ^ 2 - d ^ 2 := by linarith
    dsimp only [s]
    nlinarith
  refine ⟨a, b, hsum, ?_⟩
  rw [gdaRate_def]
  have hA : a ^ 2 = (1 + d / β) / 2 := by linarith
  have hB : b ^ 2 = (1 - d / β) / 2 := by linarith
  have hexp :
      ((1 - t * μ) * a + t * Lxy * b) ^ 2 + (t * Lxy * a - (1 - t * L) * b) ^ 2 =
        ((1 - t * μ) ^ 2 + t ^ 2 * Lxy ^ 2) * a ^ 2 +
          ((1 - t * L) ^ 2 + t ^ 2 * Lxy ^ 2) * b ^ 2 +
          2 * t ^ 2 * Lxy * (L - μ) * (a * b) := by ring
  rw [hexp, hA, hB, hab]
  have hβ_ne : β ≠ 0 := hβ_pos.ne'
  have hgoal :
      ((1 - t * μ) ^ 2 + t ^ 2 * Lxy ^ 2) * ((1 + d / β) / 2) +
          ((1 - t * L) ^ 2 + t ^ 2 * Lxy ^ 2) * ((1 - d / β) / 2) +
          2 * t ^ 2 * Lxy * (L - μ) * (Lxy * t / β) -
        (1 + (1 / 2 : ℝ) * (L ^ 2 + μ ^ 2 + 2 * Lxy ^ 2) * t ^ 2 - (L + μ) * t +
          (1 / 2 : ℝ) * (L - μ) * t * β) =
      (1 / 2 : ℝ) * (L - μ) * t * (d ^ 2 + 4 * Lxy ^ 2 * t ^ 2 - β ^ 2) / β := by
    dsimp only [d]
    field_simp
    ring
  have hzero : d ^ 2 + 4 * Lxy ^ 2 * t ^ 2 - β ^ 2 = 0 := by linarith
  rw [hzero] at hgoal
  simp only [mul_zero, zero_div] at hgoal
  linarith

private lemma gdaStep_bilinearSaddle_block2 (L Lxy μx μy t a b : ℝ) :
    let func := bilinearSaddle L L Lxy μx μy
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, a]
    let y₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-b, 0]
    let z₂ := WithLp.ofLp (gdaStep func t (WithLp.toLp 2 (x₁, y₁)))
    ‖z₂.1‖ ^ 2 + ‖z₂.2‖ ^ 2 =
      ((1 - t * μx) * a + t * Lxy * b) ^ 2 + (t * Lxy * a - (1 - t * L) * b) ^ 2 := by
  intro func x₁ y₁ z₂
  have hz1 : z₂.1 = x₁ - t • gradX func x₁ y₁ := gdaStep_fst func t x₁ y₁
  have hz2 : z₂.2 = y₁ + t • gradY func x₁ y₁ := gdaStep_snd func t x₁ y₁
  rw [hz1, hz2, gradX_bilinearSaddle, gradY_bilinearSaddle, euclid2_norm_sq, euclid2_norm_sq]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  change (0 - t * (L * 0 + Lxy * 0)) ^ 2 + (a - t * (μx * a + Lxy * -b)) ^ 2 +
      ((-b + t * (Lxy * a - L * -b)) ^ 2 + (0 + t * (Lxy * 0 - μy * 0)) ^ 2) = _
  ring

private lemma gdaStep_bilinearSaddle_block1 (L Lxy μx μy t a b : ℝ) :
    let func := bilinearSaddle L L Lxy μx μy
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![b, 0]
    let y₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, a]
    let z₂ := WithLp.ofLp (gdaStep func t (WithLp.toLp 2 (x₁, y₁)))
    ‖z₂.1‖ ^ 2 + ‖z₂.2‖ ^ 2 =
      ((1 - t * μy) * a + t * Lxy * b) ^ 2 + (t * Lxy * a - (1 - t * L) * b) ^ 2 := by
  intro func x₁ y₁ z₂
  have hz1 : z₂.1 = x₁ - t • gradX func x₁ y₁ := gdaStep_fst func t x₁ y₁
  have hz2 : z₂.2 = y₁ + t • gradY func x₁ y₁ := gdaStep_snd func t x₁ y₁
  rw [hz1, hz2, gradX_bilinearSaddle, gradY_bilinearSaddle, euclid2_norm_sq, euclid2_norm_sq]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  change (b - t * (L * b + Lxy * a)) ^ 2 + (0 - t * (μx * 0 + Lxy * 0)) ^ 2 +
      ((0 + t * (Lxy * 0 - L * 0)) ^ 2 + (a + t * (Lxy * b - μy * a)) ^ 2) = _
  ring

/-! ### Proposition 2.4: Exactness of the one-iteration GDA rate -/

/-- Exactness of the one-iteration GDA convergence rate when `Lx = Ly = L` and
`min μx μy > 0`: for every positive step length `t > 0` (and in particular every
`t ∈ (0, 2 μ / (μ L + Lxy²))`), there exists `func ∈ ℱ(L, L, Lxy, μx, μy)` with a unique
saddle point `(xStar, yStar)` and a non-stationary initial point `(x₁, y₁)` attaining equality
in the one-step rate bound. -/
theorem prop2_exact_one_iteration {L Lxy μx μy t : ℝ}
    (hμx : 0 < μx) (hμy : 0 < μy) (hμxL : μx ≤ L) (hμyL : μy ≤ L) (hLxy : 0 ≤ Lxy)
    (ht0 : 0 < t) :
    ∃ (func : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (xStar x₁ : EuclideanSpace ℝ (Fin 2)) (yStar y₁ : EuclideanSpace ℝ (Fin 2)),
      IsSmoothConvexConcave L L Lxy μx μy func ∧
      (∀ z, z ∈ saddlePointSet func ↔ z = WithLp.toLp 2 (xStar, yStar)) ∧
      0 < ‖x₁ - xStar‖ ^ 2 + ‖y₁ - yStar‖ ^ 2 ∧
      let z₂ := WithLp.ofLp (gdaStep func t (WithLp.toLp 2 (x₁, y₁)))
      ‖z₂.1 - xStar‖ ^ 2 + ‖z₂.2 - yStar‖ ^ 2 =
        gdaRate L (min μx μy) Lxy t * (‖x₁ - xStar‖ ^ 2 + ‖y₁ - yStar‖ ^ 2) := by
  set func := bilinearSaddle L L Lxy μx μy
  have hfunc : IsSmoothConvexConcave L L Lxy μx μy func :=
    bilinearSaddle_isSmoothConvexConcave hμx.le hμxL hμy.le hμyL hLxy
  have huniq : ∀ z, z ∈ saddlePointSet func ↔
      z = WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), (0 : EuclideanSpace ℝ (Fin 2))) :=
    bilinearSaddle_unique_saddlePoint_of_pos hμx hμxL hμy hμyL hLxy
  rcases hLxy.eq_or_lt with rfl | hLxy_pos
  · -- Case `Lxy = 0`: separable diagonal quadratic.
    set μ := min μx μy
    have hrate0 : gdaRate L μ 0 t =
        1 + (1 / 2 : ℝ) * (L ^ 2 + μ ^ 2) * t ^ 2 - (L + μ) * t +
          (1 / 2 : ℝ) * (L - μ) * t * |L * t + μ * t - 2| := by
      rw [gdaRate_def]
      have hsq : Real.sqrt ((L * t + μ * t - 2) ^ 2 + 4 * 0 ^ 2 * t ^ 2) =
          |L * t + μ * t - 2| := by
        simp [Real.sqrt_sq_eq_abs]
      rw [hsq]
      ring
    by_cases hsign : 2 ≤ (L + μ) * t
    · -- Largest eigenvalue is `(1 - L * t) ^ 2`; take `x₁ = (1, 0), y₁ = (0, 0)`.
      refine ⟨func, 0, WithLp.toLp 2 ![1, 0], 0, WithLp.toLp 2 ![0, 0], hfunc, huniq, ?_, ?_⟩
      · simp only [sub_zero, euclid2_norm_sq]
        change 0 < (1 : ℝ) ^ 2 + 0 ^ 2 + (0 ^ 2 + 0 ^ 2)
        norm_num
      · dsimp only
        simp only [sub_zero]
        have hstep := gdaStep_bilinearSaddle_block1 L 0 μx μy t 0 1
        dsimp only at hstep
        have hinit : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 +
            ‖(WithLp.toLp 2 ![0, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
          rw [euclid2_norm_sq, euclid2_norm_sq]
          change (1 : ℝ) ^ 2 + 0 ^ 2 + (0 ^ 2 + 0 ^ 2) = 1
          norm_num
        rw [hstep, hinit, mul_one, hrate0, abs_of_nonneg (by linarith)]
        ring
    · -- Largest eigenvalue is `(1 - μ * t) ^ 2`; choose the coordinate realizing `μ`.
      push Not at hsign
      have habs : |L * t + μ * t - 2| = -(L * t + μ * t - 2) :=
        abs_of_neg (by linarith)
      rcases le_total μx μy with hle | hle
      · have hμ_eq : μ = μx := min_eq_left hle
        refine ⟨func, 0, WithLp.toLp 2 ![0, 1], 0, WithLp.toLp 2 ![0, 0], hfunc, huniq, ?_, ?_⟩
        · simp only [sub_zero, euclid2_norm_sq]
          change 0 < (0 : ℝ) ^ 2 + 1 ^ 2 + (0 ^ 2 + 0 ^ 2)
          norm_num
        · dsimp only
          simp only [sub_zero]
          have hstep := gdaStep_bilinearSaddle_block2 L 0 μx μy t 1 0
          dsimp only at hstep
          have hneg0 : (WithLp.toLp 2 ![-(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) =
              WithLp.toLp 2 ![0, 0] := by apply euclid2_ext <;> simp
          rw [hneg0] at hstep
          have hinit : ‖(WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 +
              ‖(WithLp.toLp 2 ![0, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
            rw [euclid2_norm_sq, euclid2_norm_sq]
            change (0 : ℝ) ^ 2 + 1 ^ 2 + (0 ^ 2 + 0 ^ 2) = 1
            norm_num
          rw [hstep, hinit, mul_one, hrate0, habs, hμ_eq]
          ring
      · have hμ_eq : μ = μy := min_eq_right hle
        refine ⟨func, 0, WithLp.toLp 2 ![0, 0], 0, WithLp.toLp 2 ![0, 1], hfunc, huniq, ?_, ?_⟩
        · simp only [sub_zero, euclid2_norm_sq]
          change 0 < (0 : ℝ) ^ 2 + 0 ^ 2 + (0 ^ 2 + 1 ^ 2)
          norm_num
        · dsimp only
          simp only [sub_zero]
          have hstep := gdaStep_bilinearSaddle_block1 L 0 μx μy t 1 0
          dsimp only at hstep
          have hinit : ‖(WithLp.toLp 2 ![0, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 +
              ‖(WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
            rw [euclid2_norm_sq, euclid2_norm_sq]
            change (0 : ℝ) ^ 2 + 0 ^ 2 + (0 ^ 2 + 1 ^ 2) = 1
            norm_num
          rw [hstep, hinit, mul_one, hrate0, habs, hμ_eq]
          ring
  · -- Case `Lxy > 0`: use the exact block eigenvector from `gda_bilinear_block_eigenvector`.
    obtain ⟨a, b, hab_sq, hrate⟩ :=
      gda_bilinear_block_eigenvector (L := L) (μ := min μx μy) hLxy_pos ht0
    rcases le_total μx μy with hle | hle
    · have hμ_eq : min μx μy = μx := min_eq_left hle
      refine ⟨func, 0, WithLp.toLp 2 ![0, a], 0, WithLp.toLp 2 ![-b, 0], hfunc, huniq, ?_, ?_⟩
      · simp only [sub_zero, euclid2_norm_sq]
        change 0 < 0 ^ 2 + a ^ 2 + ((-b) ^ 2 + 0 ^ 2)
        nlinarith
      · dsimp only
        simp only [sub_zero]
        have hstep := gdaStep_bilinearSaddle_block2 L Lxy μx μy t a b
        dsimp only at hstep
        have hinit : ‖(WithLp.toLp 2 ![0, a] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 +
            ‖(WithLp.toLp 2 ![-b, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
          rw [euclid2_norm_sq, euclid2_norm_sq]
          change 0 ^ 2 + a ^ 2 + ((-b) ^ 2 + 0 ^ 2) = 1
          linarith
        rw [hμ_eq] at hrate
        rw [hstep, hinit, mul_one, hμ_eq, hrate]
    · have hμ_eq : min μx μy = μy := min_eq_right hle
      refine ⟨func, 0, WithLp.toLp 2 ![b, 0], 0, WithLp.toLp 2 ![0, a], hfunc, huniq, ?_, ?_⟩
      · simp only [sub_zero, euclid2_norm_sq]
        change 0 < b ^ 2 + 0 ^ 2 + (0 ^ 2 + a ^ 2)
        nlinarith
      · dsimp only
        simp only [sub_zero]
        have hstep := gdaStep_bilinearSaddle_block1 L Lxy μx μy t a b
        dsimp only at hstep
        have hinit : ‖(WithLp.toLp 2 ![b, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 +
            ‖(WithLp.toLp 2 ![0, a] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
          rw [euclid2_norm_sq, euclid2_norm_sq]
          change b ^ 2 + 0 ^ 2 + (0 ^ 2 + a ^ 2) = 1
          linarith
        rw [hμ_eq] at hrate
        rw [hstep, hinit, mul_one, hμ_eq, hrate]

/-! ### Proposition 2.5: Counterexample without strong convexity -/

/-- Without strong convexity in `x` (`μx = 0`), GDA may fail to contract even when the saddle point
is unique: for every `L, Lxy, μy, t, r > 0` with `μy ≤ L`, there exist
`func ∈ ℱ(L, L, Lxy, 0, μy)` with a unique saddle point `(xStar, yStar)`, an initial point at
distance `r > 0`, and `α ≥ 1` such that one GDA step expands squared distance by at least `α`. -/
theorem prop_no_strong_convexity_counterexample {L Lxy μy t r : ℝ}
    (hL : 0 < L) (hLxy : 0 < Lxy) (hμy : 0 < μy) (hμyL : μy ≤ L) (ht : 0 < t) (hr : 0 < r) :
    ∃ (func : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (xStar x₁ : EuclideanSpace ℝ (Fin 2)) (yStar y₁ : EuclideanSpace ℝ (Fin 2)) (α : ℝ),
      IsSmoothConvexConcave L L Lxy 0 μy func ∧
      (∀ z, z ∈ saddlePointSet func ↔ z = WithLp.toLp 2 (xStar, yStar)) ∧
      ‖x₁ - xStar‖ ^ 2 + ‖y₁ - yStar‖ ^ 2 = r ^ 2 ∧
      0 < ‖x₁ - xStar‖ ^ 2 + ‖y₁ - yStar‖ ^ 2 ∧
      1 ≤ α ∧
      let z₂ := WithLp.ofLp (gdaStep func t (WithLp.toLp 2 (x₁, y₁)))
      α * (‖x₁ - xStar‖ ^ 2 + ‖y₁ - yStar‖ ^ 2) ≤ ‖z₂.1 - xStar‖ ^ 2 + ‖z₂.2 - yStar‖ ^ 2 := by
  set func := bilinearSaddle L L Lxy 0 μy
  have hfunc : IsSmoothConvexConcave L L Lxy 0 μy func :=
    bilinearSaddle_isSmoothConvexConcave le_rfl hL.le hμy.le hμyL hLxy.le
  have huniq : ∀ z, z ∈ saddlePointSet func ↔
      z = WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), (0 : EuclideanSpace ℝ (Fin 2))) :=
    bilinearSaddle_mem_saddlePointSet_iff le_rfl hL.le hμy.le hμyL hLxy.le
      (by positivity) (by positivity)
  obtain ⟨a, b, hab_sq, hrate⟩ :=
    gda_bilinear_block_eigenvector (L := L) (μ := 0) hLxy ht
  set α := gdaRate L 0 Lxy t
  have hα_ge : 1 ≤ α := by
    dsimp only [α]
    rw [gdaRate_def]
    set β := Real.sqrt ((L * t + 0 * t - 2) ^ 2 + 4 * Lxy ^ 2 * t ^ 2)
    have hβ_ge : 2 - L * t ≤ β := by
      have h1 : (2 - L * t) ^ 2 ≤ (L * t + 0 * t - 2) ^ 2 + 4 * Lxy ^ 2 * t ^ 2 := by
        nlinarith [sq_nonneg (Lxy * t)]
      have h2 : |2 - L * t| ≤ β := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt h1
      exact (le_abs_self _).trans h2
    nlinarith [mul_pos hL ht, sq_nonneg (Lxy * t)]
  have hinit_eq :
      ‖(WithLp.toLp 2 ![0, r * a] : EuclideanSpace ℝ (Fin 2)) - 0‖ ^ 2 +
        ‖(WithLp.toLp 2 ![-(r * b), 0] : EuclideanSpace ℝ (Fin 2)) - 0‖ ^ 2 = r ^ 2 := by
    simp only [sub_zero, euclid2_norm_sq]
    change 0 ^ 2 + (r * a) ^ 2 + ((-(r * b)) ^ 2 + 0 ^ 2) = r ^ 2
    have : 0 ^ 2 + (r * a) ^ 2 + ((-(r * b)) ^ 2 + 0 ^ 2) = r ^ 2 * (a ^ 2 + b ^ 2) := by ring
    rw [this, hab_sq, mul_one]
  refine ⟨func, 0, WithLp.toLp 2 ![0, r * a], 0, WithLp.toLp 2 ![-(r * b), 0], α,
    hfunc, huniq, hinit_eq, hinit_eq.symm ▸ sq_pos_of_pos hr, hα_ge, ?_⟩
  dsimp only
  simp only [sub_zero]
  have hinit : ‖(WithLp.toLp 2 ![0, r * a] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 +
      ‖(WithLp.toLp 2 ![-(r * b), 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = r ^ 2 := by
    simpa only [sub_zero] using hinit_eq
  have hstep := gdaStep_bilinearSaddle_block2 L Lxy 0 μy t (r * a) (r * b)
  dsimp only at hstep
  rw [hinit, hstep]
  have hscale :
      ((1 - t * 0) * (r * a) + t * Lxy * (r * b)) ^ 2 +
          (t * Lxy * (r * a) - (1 - t * L) * (r * b)) ^ 2 =
        r ^ 2 * (((1 - t * 0) * a + t * Lxy * b) ^ 2 +
          (t * Lxy * a - (1 - t * L) * b) ^ 2) := by ring
  rw [hscale, hrate]
  dsimp only [α]
  linarith

/-- Membership-parametrized form of Proposition 2.4: assuming there exists at
least one `F₀ ∈ ℱ(L, L, Lxy, μx, μy)` on nontrivial Hilbert spaces with `min μx μy > 0`, the
parameter feasibility bounds `μx ≤ L` and `μy ≤ L` follow automatically, so `bilinearSaddle`
witnesses one-iteration exactness for `gdaRate L (min μx μy) Lxy t`. -/
theorem prop2_exact_one_iteration_of_mem {E' F' : Type*}
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [CompleteSpace E'] [Nontrivial E']
    [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [CompleteSpace F'] [Nontrivial F']
    {L Lxy μx μy t : ℝ} {F₀ : E' → F' → ℝ}
    (hF₀ : IsSmoothConvexConcave L L Lxy μx μy F₀)
    (hμ : 0 < min μx μy) (ht0 : 0 < t) :
    ∃ (func : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (xStar x₁ : EuclideanSpace ℝ (Fin 2)) (yStar y₁ : EuclideanSpace ℝ (Fin 2)),
      IsSmoothConvexConcave L L Lxy μx μy func ∧
      (∀ z, z ∈ saddlePointSet func ↔ z = WithLp.toLp 2 (xStar, yStar)) ∧
      0 < ‖x₁ - xStar‖ ^ 2 + ‖y₁ - yStar‖ ^ 2 ∧
      let z₂ := WithLp.ofLp (gdaStep func t (WithLp.toLp 2 (x₁, y₁)))
      ‖z₂.1 - xStar‖ ^ 2 + ‖z₂.2 - yStar‖ ^ 2 =
        gdaRate L (min μx μy) Lxy t * (‖x₁ - xStar‖ ^ 2 + ‖y₁ - yStar‖ ^ 2) :=
  prop2_exact_one_iteration (lt_of_lt_of_le hμ (min_le_left _ _))
    (lt_of_lt_of_le hμ (min_le_right _ _))
    ((hF₀.strongConvexOn_x 0).le_of_hasLipschitzGrad (hF₀.hasLipschitzGrad_x 0))
    ((hF₀.strongConvexOn_neg_y 0).le_of_hasLipschitzGrad ((hF₀.hasLipschitzGrad_y 0).neg))
    hF₀.lxy_nonneg ht0

/-- Emptiness of `ℱ(Lx, Ly, Lxy, μx, μy)` in the `x`-coordinate whenever `Lx < μx` and `E` is
nontrivial (note that Proposition 2.5 in `arXiv:2209.01272` omits the implicit condition
`μy ≤ L`). -/
theorem not_isSmoothConvexConcave_of_lx_lt_mux {E' F' : Type*}
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [CompleteSpace E'] [Nontrivial E']
    [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [CompleteSpace F'] [Nonempty F']
    {Lx Ly Lxy μx μy : ℝ} (hlt : Lx < μx) (func : E' → F' → ℝ) :
    ¬ IsSmoothConvexConcave Lx Ly Lxy μx μy func := by
  intro h
  obtain ⟨y₀⟩ := ‹Nonempty F'›
  have hle : μx ≤ Lx := (h.strongConvexOn_x y₀).le_of_hasLipschitzGrad (h.hasLipschitzGrad_x y₀)
  linarith

/-- Emptiness of `ℱ(Lx, Ly, Lxy, μx, μy)` in the `y`-coordinate whenever `Ly < μy` and `F` is
nontrivial (showing that Proposition 2.5 in `arXiv:2209.01272` cannot hold on nontrivial spaces
when `L < μy`). -/
theorem not_isSmoothConvexConcave_of_ly_lt_muy {E' F' : Type*}
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [CompleteSpace E'] [Nonempty E']
    [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [CompleteSpace F'] [Nontrivial F']
    {Lx Ly Lxy μx μy : ℝ} (hlt : Ly < μy) (func : E' → F' → ℝ) :
    ¬ IsSmoothConvexConcave Lx Ly Lxy μx μy func := by
  intro h
  obtain ⟨x₀⟩ := ‹Nonempty E'›
  have hle : μy ≤ Ly :=
    (h.strongConvexOn_neg_y x₀).le_of_hasLipschitzGrad ((h.hasLipschitzGrad_y x₀).neg)
  linarith

/-- Counterexample witness showing that the unguarded literal statement of Proposition 2.5
(`minimax_v_arXiv.tex:397`, omitting `μy ≤ L`) is false whenever `L < μy` on any nontrivial
`y`-space (and in particular on `ℝ² × ℝ²`). -/
theorem not_prop_no_strong_convexity_counterexample_of_lt {L Lxy μy : ℝ}
    (hlt : L < μy) :
    ¬ ∃ (func : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ),
      IsSmoothConvexConcave L L Lxy 0 μy func := by
  rintro ⟨func, hfunc⟩
  exact not_isSmoothConvexConcave_of_ly_lt_muy hlt func hfunc

/-- Full literal refutation of the unguarded existence statement in Proposition 2.5
(`minimax_v_arXiv.tex:397`) whenever `L < μy` on any nontrivial Hilbert spaces `E' × F'`. -/
theorem not_prop_no_strong_convexity_literal {E' F' : Type*}
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [CompleteSpace E'] [Nonempty E']
    [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [CompleteSpace F'] [Nontrivial F']
    {L Lxy μy t r : ℝ} (hlt : L < μy) :
    ¬ ∃ (func : E' → F' → ℝ) (xStar x₁ : E') (yStar y₁ : F') (α : ℝ),
      IsSmoothConvexConcave L L Lxy 0 μy func ∧
      (∀ z, z ∈ saddlePointSet func ↔ z = WithLp.toLp 2 (xStar, yStar)) ∧
      ‖x₁ - xStar‖ ^ 2 + ‖y₁ - yStar‖ ^ 2 = r ^ 2 ∧
      1 ≤ α ∧
      let z₂ := WithLp.ofLp (gdaStep func t (WithLp.toLp 2 (x₁, y₁)))
      α * (‖x₁ - xStar‖ ^ 2 + ‖y₁ - yStar‖ ^ 2) ≤ ‖z₂.1 - xStar‖ ^ 2 + ‖z₂.2 - yStar‖ ^ 2 := by
  rintro ⟨func, _, _, _, _, _, hfunc, _⟩
  exact not_isSmoothConvexConcave_of_ly_lt_muy hlt func hfunc

/-- Concrete instance on `ℝ² × ℝ²` with strictly positive parameters `L = 1, Lxy = 1, μy = 2,
t = 1, r = 1` (`L < μy`) refuting the unguarded literal claim of Proposition 2.5
(`minimax_v_arXiv.tex:397`). -/
theorem not_prop_no_strong_convexity_concrete :
    ¬ ∃ (func : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (xStar x₁ : EuclideanSpace ℝ (Fin 2)) (yStar y₁ : EuclideanSpace ℝ (Fin 2)) (α : ℝ),
      IsSmoothConvexConcave 1 1 1 0 2 func ∧
      (∀ z, z ∈ saddlePointSet func ↔ z = WithLp.toLp 2 (xStar, yStar)) ∧
      ‖x₁ - xStar‖ ^ 2 + ‖y₁ - yStar‖ ^ 2 = 1 ^ 2 ∧
      1 ≤ α ∧
      let z₂ := WithLp.ofLp (gdaStep func 1 (WithLp.toLp 2 (x₁, y₁)))
      α * (‖x₁ - xStar‖ ^ 2 + ‖y₁ - yStar‖ ^ 2) ≤ ‖z₂.1 - xStar‖ ^ 2 + ‖z₂.2 - yStar‖ ^ 2 :=
  not_prop_no_strong_convexity_literal (by norm_num : (1 : ℝ) < 2)

/-- Joint non-vacuity witness for the hypotheses of Theorem 2.2 (`gda_one_step_rate`),
Proposition 2.3 (`gdaOptStep_isMinOn`), and Proposition 2.4 (`prop2_exact_one_iteration`) on a
non-degenerate `ℝ² × ℝ²` saddle-point problem with `0 < μ < L` and `0 < Lxy`. -/
theorem strongConvex_rate_nonvacuity_witness :
    let func := bilinearSaddle 4 4 1 1 2
    IsSmoothConvexConcave 4 4 1 1 2 func ∧
    (∀ z, z ∈ saddlePointSet func ↔
      z = WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), (0 : EuclideanSpace ℝ (Fin 2)))) ∧
    gdaOptStep 4 1 1 ∈ Ioo 0 (2 * min 1 2 / (min 1 2 * max 4 4 + 1 ^ 2)) ∧
    gdaRate 4 1 1 (gdaOptStep 4 1 1) ∈ Ico 0 1 := by
  refine ⟨bilinearSaddle_isSmoothConvexConcave (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    bilinearSaddle_unique_saddlePoint_of_pos (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), ?_, ?_⟩
  · have hmem := gdaOptStep_mem_Ioo (L := 4) (μ := 1) (Lxy := 1)
      (by norm_num) (by norm_num) (by norm_num)
    simpa [min_eq_left (by norm_num : (1 : ℝ) ≤ 2), max_self] using hmem
  · have hmem := gdaOptStep_mem_Ioo (L := 4) (μ := 1) (Lxy := 1)
      (by norm_num) (by norm_num) (by norm_num)
    exact gdaRate_mem_Ico (by norm_num) (by norm_num) hmem

end Papers.arxiv_2209_01272
