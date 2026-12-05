module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilnura Usmanova, Yarden As, Maryam
   Kamgarpour, Andreas Krause, "Log Barriers for Safe Black-box Optimization with Application to
   Safe Reinforcement Learning", arXiv:2207.10415, https://arxiv.org/abs/2207.10415. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_10415.KeepingDistance
public import Papers.arxiv_2207_10415.ZerothOrderEstimator

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Genuine-Carrier Counterexamples to Boundary & Zeroth-Order Errata (Errata 7–8)

Compiling genuine-carrier counterexamples (satisfying all standing assumptions of
`arXiv:2207.10415v1`, `ExtendedLogBarriers.tex` L1–1848, under standard Lean axioms) for
compiled-source Discrepancies 7–8: the sign reversal and omitted diameter `R` in Section 4.5.3
(`corollary:zeroth-order`), and superset product monotonicity failure on `fact:alpha_prod` under
the unadjusted denominator `2 * m + 1`.

## Main declarations

- `Papers.«arxiv-2207.10415».erratum7_sec453_sign_and_diameter`
- `Papers.«arxiv-2207.10415».erratum8_fact1_alpha_prod_superset`

## Source correspondence

- `ExtendedLogBarriers.tex` (`\label{fact:alpha_prod}`, `\label{Appentix:Proof_fact:alpha_prod}`,
  Section 4.5.3, `\label{corollary:zeroth-order}`) of `arXiv:2207.10415v1`.

## Formalization notes

See `README.md#formalization-notes` (Items 7–8).
-/

public section

namespace Papers.arxiv_2207_10415

open Filter MeasureTheory Metric Optimization ProbabilityTheory Real Set
open scoped BigOperators ENNReal Gradient InnerProductSpace NNReal ProbabilityTheory Topology

/-! ### Private Helpers -/

private lemma euclid1_norm_sq_eq (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]

private lemma euclid1_norm_eq (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma euclid1_single_zero_norm (c : ℝ) : ‖EuclideanSpace.single (0 : Fin 1) c‖ = |c| := by
  rw [euclid1_norm_eq, PiLp.single_apply]; simp

private lemma hasGradientAt_const_mul_norm_sq_sub {d : ℕ} (a b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ a * ‖y‖ ^ 2 - b) ((2 * a) • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (((hasFDerivAt_id x).norm_sq.const_mul a).sub_const b).congr_fderiv ?_
  ext v; simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
    innerSL_apply_apply, id_eq]; ring

private lemma hasGradientAt_const_mul_coord0 {d : ℕ} [NeZero d] (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ c * y 0)
      (EuclideanSpace.single (0 : Fin d) c) x := by
  rw [hasGradientAt_iff_hasFDerivAt, show (fun y : EuclideanSpace ℝ (Fin d) ↦ c * y 0) =
    fun y ↦ ⟪EuclideanSpace.single (0 : Fin d) c, y⟫_ℝ from
      funext fun y ↦ by simp [EuclideanSpace.inner_single_left]]
  exact (innerSL ℝ (EuclideanSpace.single (0 : Fin d) c)).hasFDerivAt

private lemma grad_quad_con (P : BarrierProgram 1 1) (a b : ℝ)
    (hcon : ∀ x, P.con 0 x = a * (x 0) ^ 2 - b) (x : EuclideanSpace ℝ (Fin 1)) :
    ∇ (P.con 0) x = (2 * a) • x := by
  rw [show P.con 0 = fun y : EuclideanSpace ℝ (Fin 1) ↦ a * ‖y‖ ^ 2 - b from by
    ext y; rw [hcon y, euclid1_norm_sq_eq]]
  exact (hasGradientAt_const_mul_norm_sq_sub a b x).gradient

private lemma convexOn_quad_sub {d : ℕ} (a b : ℝ) (ha : 0 ≤ a) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin d) ↦ a * ‖x‖ ^ 2 - b) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  have hn : ‖u • x + v • y‖ ≤ u * ‖x‖ + v * ‖y‖ := (norm_add_le _ _).trans_eq
    (by rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv])
  have hsq : (u * ‖x‖ + v * ‖y‖) ^ 2 ≤ u * ‖x‖ ^ 2 + v * ‖y‖ ^ 2 := by
    have hid : u * ‖x‖ ^ 2 + v * ‖y‖ ^ 2 - (u * ‖x‖ + v * ‖y‖) ^ 2 =
        u * v * (‖x‖ - ‖y‖) ^ 2 := by rw [show v = 1 - u by linarith]; ring
    nlinarith [mul_nonneg hu hv, sq_nonneg (‖x‖ - ‖y‖)]
  have := mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hsq) ha
  dsimp only; rw [smul_eq_mul, smul_eq_mul]; nlinarith [show (u + v) * b = b by rw [huv, one_mul]]

private lemma fin1_quad_mem_feasibleSet (P : BarrierProgram 1 1) (a b r : ℝ)
    (ha : 0 < a) (hr : 0 ≤ r) (hab : a * r ^ 2 = b)
    (hcon : ∀ x, P.con 0 x = a * (x 0) ^ 2 - b) (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ P.feasibleSet ↔ |x 0| ≤ r := by
  rw [BarrierProgram.mem_feasibleSet_iff]
  refine ⟨fun h ↦ abs_le.mpr (abs_le_of_sq_le_sq'
    (le_of_mul_le_mul_left (by linarith [h 0, hcon x]) ha) hr), fun h i ↦ ?_⟩
  obtain rfl := Fin.eq_zero i; have := abs_le.mp h
  have : (x 0) ^ 2 ≤ r ^ 2 := by nlinarith [sq_abs (x 0)]
  rw [hcon x, ← hab]; nlinarith

private lemma fin1_poly_isConvex (P : BarrierProgram 1 1) (a b c₂ c₁ : ℝ)
    (ha : 0 ≤ a) (hc₂ : 0 ≤ c₂) (hobj : ∀ x, P.obj x = c₂ * (x 0) ^ 2 + c₁ * x 0)
    (hcon : ∀ x, P.con 0 x = a * (x 0) ^ 2 - b) : P.IsConvex := by
  have hobj_eq : P.obj = (fun x : EuclideanSpace ℝ (Fin 1) ↦ c₂ * ‖x‖ ^ 2 - 0) +
      fun x ↦ c₁ * x 0 := by ext x; simp [hobj x, euclid1_norm_sq_eq]
  refine ⟨hobj_eq ▸ (convexOn_quad_sub c₂ 0 hc₂).add ((c₁ • (EuclideanSpace.proj (𝕜 := ℝ)
    (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ)).convexOn convex_univ), fun i ↦ ?_⟩
  obtain rfl := Fin.eq_zero i
  rw [show P.con 0 = fun x : EuclideanSpace ℝ (Fin 1) ↦ a * ‖x‖ ^ 2 - b from by
    ext x; rw [hcon x, euclid1_norm_sq_eq]]; exact convexOn_quad_sub a b ha

private lemma fin1_poly_props (P : BarrierProgram 1 1) (a b r l c₂ c₁ L₀ M₀ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hab : a * r ^ 2 = b) (hl0 : 0 < l) (hl : l ≤ a * r)
    (hL₀ : 0 < L₀) (hM₀ : 0 < M₀) (hcL : 2 * |c₂| * r + |c₁| ≤ L₀) (hcM : 2 * |c₂| ≤ M₀)
    (hobj : ∀ x, P.obj x = c₂ * (x 0) ^ 2 + c₁ * x 0)
    (hcon : ∀ x, P.con 0 x = a * (x 0) ^ 2 - b) :
    P.HasBoundedDiameter (2 * r) ∧ P.HasSafeStart 0 b ∧ P.HasExtendedMFCQ b (b / 2) l ∧
      P.HasLipSmoothOn P.feasibleSet L₀ M₀ (fun _ ↦ 2 * a * r) (fun _ ↦ 2 * a) := by
  have hgrad_obj : ∀ x, HasGradientAt P.obj ((2 * c₂) • x + EuclideanSpace.single 0 c₁) x :=
    fun x ↦ by
      rw [show P.obj = (fun y : EuclideanSpace ℝ (Fin 1) ↦ c₂ * ‖y‖ ^ 2 - 0) + fun y ↦ c₁ * y 0
        from by ext y; simp [hobj y, euclid1_norm_sq_eq], hasGradientAt_iff_hasFDerivAt, map_add]
      exact (hasGradientAt_const_mul_norm_sq_sub c₂ 0 x).hasFDerivAt.add
        (hasGradientAt_const_mul_coord0 c₁ x).hasFDerivAt
  have hgrad_con : ∀ i : Fin 1, ∀ x, HasGradientAt (P.con i) ((2 * a) • x) x := fun i x ↦ by
    obtain rfl := Fin.eq_zero i
    rw [show P.con 0 = fun y : EuclideanSpace ℝ (Fin 1) ↦ a * ‖y‖ ^ 2 - b from by
      ext y; rw [hcon y, euclid1_norm_sq_eq]]
    exact hasGradientAt_const_mul_norm_sq_sub a b x
  have hmem := fin1_quad_mem_feasibleSet P a b r ha hr.le hab hcon
  have hsum : ∀ u ∈ P.feasibleSet, ∀ v ∈ P.feasibleSet, |u 0 + v 0| ≤ 2 * r :=
    fun u hu v hv ↦ (abs_add_le (u 0) (v 0)).trans (by linarith [(hmem u).mp hu, (hmem v).mp hv])
  refine ⟨⟨by positivity, fun u hu v hv ↦ by
    have hu' := abs_le.mp ((hmem u).mp hu); have hv' := abs_le.mp ((hmem v).mp hv)
    rw [euclid1_norm_eq, PiLp.sub_apply]; exact abs_le.mpr ⟨by linarith, by linarith⟩⟩,
    ⟨hb, fun i ↦ by obtain rfl := Fin.eq_zero i; rw [hcon 0]; simp⟩,
    ⟨by positivity, le_rfl, hl0, fun x _ ↦ by
      let s : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (if 0 ≤ x 0 then 1 else -1)
      refine ⟨s, by rw [euclid1_single_zero_norm]; split_ifs <;> norm_num, fun i hi ↦ ?_⟩
      obtain rfl := Fin.eq_zero i; rw [BarrierProgram.mem_approxActiveSet_iff, hcon x] at hi
      have hgt : r / 2 < |x 0| := by
        by_contra! hle
        have h1 : (x 0) ^ 2 ≤ r ^ 2 / 4 := by nlinarith [sq_abs (x 0), abs_nonneg (x 0)]
        nlinarith
      rw [(hgrad_con 0 x).gradient, real_inner_smul_right]
      dsimp only [s]; rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial]
      split_ifs with h0 <;>
        [rw [abs_of_nonneg h0] at hgt; rw [abs_of_neg (not_le.mp h0)] at hgt] <;> nlinarith⟩,
    hL₀, hM₀, fun _ ↦ by positivity, fun _ ↦ by positivity,
    fun x _ ↦ (hgrad_obj x).differentiableAt, fun i x _ ↦ (hgrad_con i x).differentiableAt,
    fun u hu v hv ↦ ?_, fun i u hu v hv ↦ ?_, fun u _ v _ ↦ ?_, fun i u _ v _ ↦ ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (hsum u hu v hv) (abs_nonneg c₂); rw [← abs_mul] at h1
    rw [show P.obj u - P.obj v = (c₂ * (u 0 + v 0) + c₁) * (u 0 - v 0) by
      rw [hobj u, hobj v]; ring, abs_mul, euclid1_norm_eq]
    exact mul_le_mul_of_nonneg_right (by linarith [abs_add_le (c₂ * (u 0 + v 0)) c₁])
      (abs_nonneg _)
  · obtain rfl := Fin.eq_zero i
    rw [show P.con 0 u - P.con 0 v = a * (u 0 + v 0) * (u 0 - v 0) by
      rw [hcon u, hcon v]; ring, abs_mul, abs_mul, abs_of_pos ha, euclid1_norm_eq, PiLp.sub_apply]
    nlinarith [mul_le_mul_of_nonneg_right (hsum u hu v hv) (abs_nonneg (u 0 - v 0)),
      abs_nonneg (u 0 - v 0)]
  · rw [(hgrad_obj u).gradient, (hgrad_obj v).gradient, add_sub_add_right_eq_sub, ← smul_sub,
      norm_smul, Real.norm_eq_abs, show |2 * c₂| = 2 * |c₂| by rw [abs_mul, abs_of_pos two_pos]]
    exact mul_le_mul_of_nonneg_right hcM (norm_nonneg _)
  · rw [(hgrad_con i u).gradient, (hgrad_con i v).gradient, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by positivity)]

/-- **Erratum 7 (`ExtendedLogBarriers.tex` Section 4.5.3 L1104, L1107, `corollary:zeroth-order`
L1120)**: sign typo `- ν ⟨∇ fⁱ(x_t), s_t⟩` and omitted diameter `R` in `η / (2 m M₀)`. -/
theorem erratum7_sec453_sign_and_diameter :
    (∃ (P : BarrierProgram 1 1) (xₜ sₜ : EuclideanSpace ℝ (Fin 1)),
      let ν : ℝ := 1 / 2; let M₁ : ℝ := 2
      P.HasBoundedDiameter 4 ∧ P.HasSafeStart 0 4 ∧ P.IsConvex ∧
      P.HasLipSmoothOn P.feasibleSet 1 1 (fun _ ↦ 4) (fun _ ↦ M₁) ∧
      P.HasExtendedMFCQ 4 2 1 ∧ xₜ ∈ P.strictFeasibleSet ∧ ‖sₜ‖ = 1 ∧
      xₜ + ν • sₜ ∈ P.strictFeasibleSet ∧
      P.con 0 xₜ - ν * ⟪∇ (P.con 0) xₜ, sₜ⟫_ℝ + ν ^ 2 * (M₁ / 2) * ‖sₜ‖ ^ 2 <
        P.con 0 (xₜ + ν • sₜ)) ∧
    (∃ (P' : BarrierProgram 1 1) (x : EuclideanSpace ℝ (Fin 1)),
      let m : ℝ := 1; let R : ℝ := 10; let M₀ : ℝ := 1; let M₁ : ℝ := 2; let η : ℝ := 1 / 2
      let νPaper : ℝ := min
        ((-P'.con 0 x) / (2 * ‖∇ (P'.con 0) x‖ + Real.sqrt ((-P'.con 0 x) * M₁)))
        (min ((-P'.con 0 x) / (2 * m * M₁ * R)) (η / (2 * m * M₀)))
      P'.HasBoundedDiameter R ∧ P'.HasSafeStart 0 25 ∧ P'.IsConvex ∧
      P'.HasExtendedMFCQ 25 (25 / 2) 1 ∧
      P'.HasLipSmoothOn P'.feasibleSet 5 M₀ (fun _ ↦ 10) (fun _ ↦ M₁) ∧
      x ∈ P'.strictFeasibleSet ∧ νPaper = 1 / 4 ∧
      η / ((3 * m + 2) * R) < νPaper * M₀ ∧ η / (2 * (3 * m + 2) * R) < νPaper * M₀) := by
  refine ⟨?_, ?_⟩
  · let P : BarrierProgram 1 1 := ⟨fun _ ↦ 0, fun _ x ↦ (x 0) ^ 2 - 4⟩
    have hcon : ∀ z, P.con 0 z = 1 * (z 0) ^ 2 - 4 := fun z ↦ by simp [P]
    have hp := fin1_poly_props P 1 4 2 1 0 0 1 1 one_pos (by norm_num) two_pos (by norm_num)
      one_pos (by norm_num) one_pos one_pos (by norm_num) (by norm_num) (fun _ ↦ by simp [P]) hcon
    let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have he : ‖e‖ = 1 := by rw [euclid1_single_zero_norm]; norm_num
    refine ⟨P, e, e, by norm_num only at *; exact hp.1, hp.2.1,
      fin1_poly_isConvex P 1 4 0 0 zero_le_one le_rfl (fun _ ↦ by simp [P]) hcon,
      by norm_num only at *; exact hp.2.2.2, by norm_num only at *; exact hp.2.2.1,
      fun i ↦ by obtain rfl := Fin.eq_zero i; change (1 : ℝ) ^ 2 - 4 < 0; norm_num, he,
      fun i ↦ by obtain rfl := Fin.eq_zero i; change ((1 : ℝ) + 1 / 2 * 1) ^ 2 - 4 < 0; norm_num,
      by rw [show ∇ (P.con 0) e = (2 : ℝ) • e by rw [grad_quad_con P 1 4 hcon e]; norm_num,
           he, real_inner_smul_left]; dsimp only [e]
         rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, PiLp.single_apply]
         simp only [P, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
           Fin.isValue, ↓reduceIte]; norm_num⟩
  · let P' : BarrierProgram 1 1 := ⟨fun x ↦ (x 0) ^ 2 / 2, fun _ x ↦ (x 0) ^ 2 - 25⟩
    have hobj : ∀ z, P'.obj z = (1 / 2 : ℝ) * (z 0) ^ 2 + 0 * z 0 := fun z ↦ by simp [P']; ring
    have hcon : ∀ z, P'.con 0 z = 1 * (z 0) ^ 2 - 25 := fun z ↦ by simp [P']
    have hp := fin1_poly_props P' 1 25 5 1 (1 / 2) 0 5 1 one_pos (by norm_num) (by norm_num)
      (by norm_num) one_pos (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num)
      hobj hcon
    have hν : min ((-P'.con 0 0) / (2 * ‖∇ (P'.con 0) 0‖ + Real.sqrt ((-P'.con 0 0) * 2)))
        (min ((-P'.con 0 0) / (2 * (1 : ℝ) * 2 * 10)) ((1 / 2 : ℝ) / (2 * (1 : ℝ) * 1))) =
          1 / 4 := by
      rw [show ∇ (P'.con 0) (0 : EuclideanSpace ℝ (Fin 1)) = 0 by
          rw [grad_quad_con P' 1 25 hcon 0, smul_zero], norm_zero,
        show -P'.con 0 0 = 25 by simp [P'], mul_zero, zero_add, show ((1 / 2 : ℝ) /
          (2 * (1 : ℝ) * 1)) = 1 / 4 by norm_num, min_eq_right (by norm_num : (1 / 4 : ℝ) ≤
          25 / (2 * (1 : ℝ) * 2 * 10))]
      exact min_eq_right ((by norm_num : (1 / 4 : ℝ) ≤ 25 / 8).trans (div_le_div_of_nonneg_left
        (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
        ((Real.sqrt_le_sqrt (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num)))))
    refine ⟨P', 0, by norm_num only at *; exact hp.1, hp.2.1,
      fin1_poly_isConvex P' 1 25 (1 / 2) 0 zero_le_one (by norm_num) hobj hcon,
      by norm_num only at *; exact hp.2.2.1, by norm_num only at *; exact hp.2.2.2,
      hp.2.1.mem_strictFeasibleSet, hν, ?_, ?_⟩ <;> · rw [hν]; norm_num

private lemma hasGradientAt_lin_sq_add_sin {d : ℕ} (e u x : EuclideanSpace ℝ (Fin d))
    (c₀ a b k : ℝ) :
    ∀ z : EuclideanSpace ℝ (Fin d),
      HasGradientAt (fun y ↦ c₀ - a * ⟪e, y - x⟫_ℝ ^ 2 + b * Real.sin (k * ⟪u, y - x⟫_ℝ))
        ((-(2 * a) * ⟪e, z - x⟫_ℝ) • e + (b * k * Real.cos (k * ⟪u, z - x⟫_ℝ)) • u) z := fun z ↦ by
  have h1 : HasFDerivAt (fun y ↦ ⟪e, y - x⟫_ℝ) (innerSL ℝ e) z := by
    refine ((innerSL ℝ e).hasFDerivAt.sub_const ⟪e, x⟫_ℝ).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp only [innerSL_apply_apply, inner_sub_right])
  have h2 : HasFDerivAt (fun y ↦ ⟪u, y - x⟫_ℝ) (innerSL ℝ u) z := by
    refine ((innerSL ℝ u).hasFDerivAt.sub_const ⟪u, x⟫_ℝ).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp only [innerSL_apply_apply, inner_sub_right])
  have hsq : HasFDerivAt (fun y ↦ c₀ - a * ⟪e, y - x⟫_ℝ ^ 2)
      ((-(2 * a) * ⟪e, z - x⟫_ℝ) • innerSL ℝ e) z := by
    refine (((h1.pow 2).const_mul a).const_sub c₀).congr_fderiv ?_
    ext w; simp only [neg_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]; ring
  have hsin : HasFDerivAt (fun y ↦ b * Real.sin (k * ⟪u, y - x⟫_ℝ))
      ((b * k * Real.cos (k * ⟪u, z - x⟫_ℝ)) • innerSL ℝ u) z := by
    refine (((Real.hasDerivAt_sin (k * ⟪u, z - x⟫_ℝ)).comp_hasFDerivAt z
      (h2.const_mul k)).const_mul b).congr_fderiv ?_
    ext w
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
    ring
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hsq.fun_add hsin).congr_fderiv ?_
  ext w
  simp only [add_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    innerSL_apply_apply, inner_add_left, real_inner_smul_left]

/-- **Erratum 8 (`ExtendedLogBarriers.tex` `fact:alpha_prod` L480–481 &
`Appentix:Proof_fact:alpha_prod` L1641, L1655–1682)**: with `bar c = l / (K * (2 * m + 1))`,
both `‖B‖ ≤ ‖A‖` and `∏ i ∈ s, (-fⁱ(x_t)) ≤ ∏ i ∈ s, (-fⁱ(x_t - γ_t g_t))` can fail on a
superset `s ⊇ smallSlackSet P η x_t` when `s \ smallSlackSet P η x_t` omits
`approxActiveSet ρ x_t`. -/
theorem erratum8_fact1_alpha_prod_superset :
    ∃ (P : BarrierProgram 2 20) (x g g₀ : EuclideanSpace ℝ (Fin 2))
      (gCon : Fin 20 → EuclideanSpace ℝ (Fin 2)) (barAlpha alphaLow thetaHat : Fin 20 → ℝ)
      (M : Fin 20 → ℝ) (s : Finset (Fin 20)),
      let L₀ : ℝ := 10; let M₀ : ℝ := 1; let β : ℝ := 1 / 50; let ρ : ℝ := 1 / 100
      let η : ℝ := 1 / 100; let l : ℝ := 1 / 10; let K : ℝ := 10
      let L : Fin 20 → ℝ := fun _ ↦ K
      let barCPaper : ℝ := l / (K * ((2 * (20 : ℕ) + 1 : ℕ) : ℝ))
      let γ := adaptiveGamma η M₀ M alphaLow thetaHat g
      let A := ∑ i ∈ s, (-P.con i x)⁻¹ • ∇ (P.con i) x
      let B := (1 / η) • g - A
      P.HasBoundedDiameter 20 ∧ P.HasSafeStart 0 β ∧ P.HasExtendedMFCQ β ρ l ∧
      (∀ i, Continuous (P.con i)) ∧ P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M ∧
      x ∈ P.strictFeasibleSet ∧ η ≤ ρ ∧ l ≤ K ∧ (∀ i, L i ≤ K) ∧
      smallSlackSet P η x ⊆ s ∧ ‖g₀‖ ≤ K ∧ (∀ i, ‖gCon i‖ ≤ K) ∧
      (∀ i ∈ P.approxActiveSet ρ x, ‖gCon i - ∇ (P.con i) x‖ ≤ (-P.con i x) * K / η) ∧
      (∀ i, |barAlpha i - (-P.con i x)| ≤
        min ((-P.con i x) / 2) ((-P.con i x) ^ 2 / (2 * η))) ∧
      g = lbGradEst η g₀ gCon barAlpha ∧
      (∀ i, (-P.con i x) / 2 ≤ alphaLow i ∧ alphaLow i ≤ -P.con i x) ∧
      (∀ i, |dirProj (∇ (P.con i) x) g| ≤ thetaHat i) ∧ (∀ i, |thetaHat i| ≤ K) ∧
      -P.con 0 x < barCPaper * η ∧ 0 < γ ∧ x - γ • g ∈ P.strictFeasibleSet ∧
      ‖A‖ < ‖B‖ ∧ ∏ i ∈ s, (-P.con i (x - γ • g)) < ∏ i ∈ s, (-P.con i x) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let u₀ : EuclideanSpace ℝ (Fin 2) := (-5 / 13 : ℝ) • e₀ + (12 / 13 : ℝ) • e₁
  let v₀ : EuclideanSpace ℝ (Fin 2) := (-12 / 13 : ℝ) • e₀ + (-5 / 13 : ℝ) • e₁
  let x : EuclideanSpace ℝ (Fin 2) := (10 - 1 / 42000 : ℝ) • e₀
  let P : BarrierProgram 2 20 :=
    ⟨fun z ↦ 10 * ⟪v₀, z⟫_ℝ, fun i z ↦ if i = 0 then (1 / 196 : ℝ) * (‖z‖ ^ 2 - 100) else
      -(1 / 99 : ℝ) - (1 / 5000 : ℝ) * (z 0 - x 0) ^ 2 +
        (1 / 10000 : ℝ) * Real.sin (99000 * ⟪u₀, z - x⟫_ℝ)⟩
  let η : ℝ := 1 / 100; let ρ : ℝ := 1 / 100; let β : ℝ := 1 / 50
  let l : ℝ := 1 / 10; let K : ℝ := 10; let L₀ : ℝ := 10; let M₀ : ℝ := 1
  let L : Fin 20 → ℝ := fun _ ↦ K
  let M : Fin 20 → ℝ := fun i ↦ if i = 0 then (1 / 98 : ℝ) else (10 ^ 6 : ℝ)
  let s : Finset (Fin 20) := Finset.univ
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have he₀_1 : e₀ 1 = 0 := by simp [e₀]
  have he₁_0 : e₁ 0 = 0 := by simp [e₁]
  have he₁_1 : e₁ 1 = 1 := by simp [e₁]
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, he₀_0, he₀_1]; norm_num
    nlinarith [norm_nonneg e₀]
  have hu₀_norm : ‖u₀‖ = 1 := by
    have hsq : ‖u₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [u₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₀_0, he₀_1, he₁_0, he₁_1]
      norm_num
    nlinarith [norm_nonneg u₀]
  have hv₀_norm : ‖v₀‖ = 1 := by
    have hsq : ‖v₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [v₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₀_0, he₀_1, he₁_0, he₁_1]
      norm_num
    nlinarith [norm_nonneg v₀]
  have hx_coord0 : x 0 = 10 - 1 / 42000 := by simp [x, he₀_0]
  have hx_norm_sq : ‖x‖ ^ 2 = (10 - 1 / 42000 : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hx_coord0,
      show x 1 = 0 by simp [x, he₀_1]]; ring
  have hfeas_norm : ∀ z : EuclideanSpace ℝ (Fin 2), z ∈ P.feasibleSet → ‖z‖ ≤ 10 := fun z hz ↦ by
    have h0 := hz 0; simp only [P, ↓reduceIte] at h0; nlinarith [norm_nonneg z]
  have hdiam : P.HasBoundedDiameter 20 := ⟨by norm_num, fun y hy z hz ↦
    (norm_sub_le y z).trans (by linarith [hfeas_norm y hy, hfeas_norm z hz])⟩
  have hcon0_val : ∀ z, P.con 0 z = (1 / 196 : ℝ) * (‖z‖ ^ 2 - 100) := fun _ ↦ rfl
  have hconS_val : ∀ {i : Fin 20}, i ≠ 0 → ∀ z, P.con i z = -(1 / 99 : ℝ) -
      (1 / 5000 : ℝ) * (z 0 - x 0) ^ 2 + (1 / 10000 : ℝ) * Real.sin (99000 * ⟪u₀, z - x⟫_ℝ) :=
    fun hi _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi
  have hsafe : P.HasSafeStart 0 β := by
    refine ⟨by norm_num [β], fun i ↦ ?_⟩
    by_cases hi : i = 0
    · subst hi; simp only [P, ↓reduceIte, norm_zero, zero_pow two_ne_zero]; norm_num [β]
    · rw [hconS_val hi]; simp only [PiLp.zero_apply, zero_sub, neg_sq, hx_coord0]
      have hsin := Real.sin_le_one (99000 * ⟪u₀, -x⟫_ℝ)
      have hbd : -(1 / 99 : ℝ) - (1 / 5000 : ℝ) * (10 - 1 / 42000) ^ 2 + 1 / 10000 ≤ -β := by
        norm_num [β]
      linarith
  have hgrad_obj : ∀ z, HasGradientAt P.obj ((10 : ℝ) • v₀) z := fun z ↦ by
    rw [show P.obj = fun y ↦ ⟪(10 : ℝ) • v₀, y⟫_ℝ from
      funext fun y ↦ by simp [P, real_inner_smul_left], hasGradientAt_iff_hasFDerivAt]
    exact (innerSL ℝ ((10 : ℝ) • v₀)).hasFDerivAt
  have hgrad_con0 : ∀ z, HasGradientAt (P.con 0) ((1 / 98 : ℝ) • z) z := fun z ↦ by
    rw [show P.con 0 = fun y ↦ (1 / 196 : ℝ) * ‖y‖ ^ 2 - (100 / 196 : ℝ) from
      funext fun y ↦ by simp only [P, ↓reduceIte]; ring,
      show (1 / 98 : ℝ) = 2 * (1 / 196) by norm_num]
    exact hasGradientAt_const_mul_norm_sq_sub (1 / 196) (100 / 196) z
  have hgrad_conS : ∀ {i : Fin 20}, i ≠ 0 → ∀ z, HasGradientAt (P.con i)
      ((-(1 / 2500 : ℝ) * (z 0 - x 0)) • e₀ +
        ((99 / 10 : ℝ) * Real.cos (99000 * ⟪u₀, z - x⟫_ℝ)) • u₀) z := fun {i} hi z ↦ by
    have he0_inner : ∀ y : EuclideanSpace ℝ (Fin 2), ⟪e₀, y - x⟫_ℝ = y 0 - x 0 := fun y ↦ by
      simp [e₀, EuclideanSpace.inner_single_left]
    rw [show P.con i = fun y ↦ -(1 / 99 : ℝ) - (1 / 5000 : ℝ) * ⟪e₀, y - x⟫_ℝ ^ 2 +
        (1 / 10000 : ℝ) * Real.sin (99000 * ⟪u₀, y - x⟫_ℝ) from funext fun y ↦ by
      rw [hconS_val hi, he0_inner],
      show (-(1 / 2500 : ℝ) * (z 0 - x 0)) • e₀ +
        ((99 / 10 : ℝ) * Real.cos (99000 * ⟪u₀, z - x⟫_ℝ)) • u₀ =
        (-(2 * (1 / 5000 : ℝ)) * ⟪e₀, z - x⟫_ℝ) • e₀ +
          (((1 / 10000 : ℝ) * 99000 * Real.cos (99000 * ⟪u₀, z - x⟫_ℝ)) • u₀) by
        rw [he0_inner]; congr 2 <;> norm_num]
    exact hasGradientAt_lin_sq_add_sin e₀ u₀ x (-(1 / 99)) (1 / 5000) (1 / 10000) 99000 z
  have hcon_cont : ∀ i, Continuous (P.con i) := fun i ↦ continuous_iff_continuousAt.mpr fun z ↦ by
    by_cases hi : i = 0
    · subst hi; exact (hgrad_con0 z).continuousAt
    · exact (hgrad_conS hi z).continuousAt
  have hmfcq : P.HasExtendedMFCQ β ρ l := by
    refine ⟨by norm_num [ρ], by norm_num [ρ, β], by norm_num [l], fun z _ ↦ ?_⟩
    have no_S : ∀ {i : Fin 20}, i ≠ 0 → i ∉ P.approxActiveSet ρ z := fun hi0 hi ↦ by
      rw [BarrierProgram.mem_approxActiveSet_iff, hconS_val hi0] at hi
      have hsin := Real.sin_le_one (99000 * ⟪u₀, z - x⟫_ℝ)
      linarith [sq_nonneg (z 0 - x 0), show ρ = 1 / 100 from rfl]
    by_cases h0 : 0 ∈ P.approxActiveSet ρ z
    · rw [BarrierProgram.mem_approxActiveSet_iff, hcon0_val] at h0
      have hzn_sq : (99 / 10 : ℝ) ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [show ρ = 1 / 100 from rfl]
      have hzn : (99 / 10 : ℝ) ≤ ‖z‖ := by nlinarith [norm_nonneg z]
      have hzn_pos : 0 < ‖z‖ := by linarith
      refine ⟨‖z‖⁻¹ • z, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hzn_pos.ne'],
        fun i hi ↦ ?_⟩
      by_cases hi0 : i = 0
      · subst hi0; rw [(hgrad_con0 z).gradient, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq,
          show ‖z‖⁻¹ * ((1 / 98 : ℝ) * ‖z‖ ^ 2) = ‖z‖ / 98 by field_simp [hzn_pos.ne']]
        dsimp only [l]; linarith
      · exact absurd hi (no_S hi0)
    · refine ⟨e₀, he₀_norm, fun i hi ↦ ?_⟩
      by_cases hi0 : i = 0
      · subst hi0; exact absurd hi h0
      · exact absurd hi (no_S hi0)
  have hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M := by
    refine ⟨by norm_num [L₀], by norm_num [M₀], fun _ ↦ by norm_num [L, K],
      fun i ↦ by dsimp only [M]; split_ifs <;> norm_num,
      fun z _ ↦ (hgrad_obj z).differentiableAt, fun i z _ ↦ ?_,
      fun y _ z _ ↦ ?_, fun i y hy z hz ↦ ?_, fun y _ z _ ↦ ?_, fun i y _ z _ ↦ ?_⟩
    · by_cases hi : i = 0
      · subst hi; exact (hgrad_con0 z).differentiableAt
      · exact (hgrad_conS hi z).differentiableAt
    · simp only [P]; rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10),
        ← inner_sub_right]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm v₀ (y - z)).trans_eq
        (by rw [hv₀_norm, one_mul])) (by norm_num)
    · by_cases hi : i = 0
      · subst hi; rw [hcon0_val, hcon0_val]
        have hy1 := hfeas_norm y hy; have hz1 := hfeas_norm z hz
        rw [show (1 / 196 : ℝ) * (‖y‖ ^ 2 - 100) - (1 / 196 : ℝ) * (‖z‖ ^ 2 - 100) =
          (1 / 196 : ℝ) * (‖y‖ + ‖z‖) * (‖y‖ - ‖z‖) by ring, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 196),
          abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact (mul_le_mul (by linarith : (1 / 196 : ℝ) * (‖y‖ + ‖z‖) ≤ 10 / 98)
          (abs_norm_sub_norm_le y z) (abs_nonneg _) (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by norm_num [L, K]) (norm_nonneg _))
      · have hdiff0 : |y 0 - z 0| ≤ ‖y - z‖ := by
          simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y - z) 0
        have hy0 := abs_le.mp ((PiLp.norm_apply_le y 0).trans (hfeas_norm y hy))
        have hz0 := abs_le.mp ((PiLp.norm_apply_le z 0).trans (hfeas_norm z hz))
        have hsum0 : |y 0 + z 0 - 2 * x 0| ≤ 40 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hsq_diff : |(1 / 5000 : ℝ) * (y 0 - x 0) ^ 2 - (1 / 5000 : ℝ) * (z 0 - x 0) ^ 2| ≤
            (1 / 125 : ℝ) * ‖y - z‖ := by
          rw [show (1 / 5000 : ℝ) * (y 0 - x 0) ^ 2 - (1 / 5000 : ℝ) * (z 0 - x 0) ^ 2 =
            (1 / 5000 : ℝ) * (y 0 + z 0 - 2 * x 0) * (y 0 - z 0) by ring, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5000)]
          nlinarith [mul_le_mul hsum0 hdiff0 (abs_nonneg _) (by norm_num)]
        have hsin_diff : |(1 / 10000 : ℝ) * Real.sin (99000 * ⟪u₀, y - x⟫_ℝ) -
            (1 / 10000 : ℝ) * Real.sin (99000 * ⟪u₀, z - x⟫_ℝ)| ≤ (99 / 10 : ℝ) * ‖y - z‖ := by
          rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10000)]
          have hlip := Real.lipschitzWith_sin.dist_le_mul (99000 * ⟪u₀, y - x⟫_ℝ)
            (99000 * ⟪u₀, z - x⟫_ℝ)
          simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
          have harg : |99000 * ⟪u₀, y - x⟫_ℝ - 99000 * ⟪u₀, z - x⟫_ℝ| ≤ 99000 * ‖y - z‖ := by
            rw [← mul_sub, ← inner_sub_right, show (y - x) - (z - x) = y - z by abel, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 99000)]
            exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm u₀ (y - z)).trans_eq
              (by rw [hu₀_norm, one_mul])) (by norm_num)
          nlinarith
        have hcomb : P.con i y - P.con i z =
            ((1 / 5000 : ℝ) * (z 0 - x 0) ^ 2 - (1 / 5000 : ℝ) * (y 0 - x 0) ^ 2) +
            ((1 / 10000 : ℝ) * Real.sin (99000 * ⟪u₀, y - x⟫_ℝ) -
              (1 / 10000 : ℝ) * Real.sin (99000 * ⟪u₀, z - x⟫_ℝ)) := by
          rw [hconS_val hi, hconS_val hi]; ring
        rw [← Real.norm_eq_abs, hcomb]
        refine (norm_add_le _ _).trans ?_
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm ((1 / 5000 : ℝ) * _)]
        linarith [show L i = 10 from rfl, norm_nonneg (y - z)]
    · rw [(hgrad_obj y).gradient, (hgrad_obj z).gradient, sub_self, norm_zero]; positivity
    · by_cases hi : i = 0
      · subst hi; rw [(hgrad_con0 y).gradient, (hgrad_con0 z).gradient, ← smul_sub, norm_smul,
          Real.norm_of_nonneg (by norm_num)]; simp [M]
      · rw [(hgrad_conS hi y).gradient, (hgrad_conS hi z).gradient]
        have hsplit : ((-(1 / 2500 : ℝ) * (y 0 - x 0)) • e₀ +
              ((99 / 10 : ℝ) * Real.cos (99000 * ⟪u₀, y - x⟫_ℝ)) • u₀) -
            ((-(1 / 2500 : ℝ) * (z 0 - x 0)) • e₀ +
              ((99 / 10 : ℝ) * Real.cos (99000 * ⟪u₀, z - x⟫_ℝ)) • u₀) =
            (-(1 / 2500 : ℝ) * (y 0 - z 0)) • e₀ +
              ((99 / 10 : ℝ) * (Real.cos (99000 * ⟪u₀, y - x⟫_ℝ) -
                Real.cos (99000 * ⟪u₀, z - x⟫_ℝ))) • u₀ := by
          ext k; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have hdiff0 : |y 0 - z 0| ≤ ‖y - z‖ := by
          simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y - z) 0
        have h1 : ‖(-(1 / 2500 : ℝ) * (y 0 - z 0)) • e₀‖ ≤ (1 / 2500 : ℝ) * ‖y - z‖ := by
          rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_mul,
            abs_of_neg (by norm_num : -(1 / 2500 : ℝ) < 0), neg_neg]
          exact mul_le_mul_of_nonneg_left hdiff0 (by norm_num)
        have h2 : ‖((99 / 10 : ℝ) * (Real.cos (99000 * ⟪u₀, y - x⟫_ℝ) -
              Real.cos (99000 * ⟪u₀, z - x⟫_ℝ))) • u₀‖ ≤ (980100 : ℝ) * ‖y - z‖ := by
          rw [norm_smul, hu₀_norm, mul_one, Real.norm_eq_abs, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 99 / 10)]
          have hlip := Real.lipschitzWith_cos.dist_le_mul (99000 * ⟪u₀, y - x⟫_ℝ)
            (99000 * ⟪u₀, z - x⟫_ℝ)
          simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
          have harg : |99000 * ⟪u₀, y - x⟫_ℝ - 99000 * ⟪u₀, z - x⟫_ℝ| ≤ 99000 * ‖y - z‖ := by
            rw [← mul_sub, ← inner_sub_right, show (y - x) - (z - x) = y - z by abel, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 99000)]
            exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm u₀ (y - z)).trans_eq
              (by rw [hu₀_norm, one_mul])) (by norm_num)
          nlinarith
        rw [hsplit]; exact (norm_add_le _ _).trans (by
          dsimp only [M]; simp only [hi, ↓reduceIte]; linarith [norm_nonneg (y - z)])
  have hx_con0_val : -P.con 0 x = 839999 / (196 * 42000 ^ 2) := by
    rw [hcon0_val, hx_norm_sq]; norm_num
  have hx_con0_pos : 0 < -P.con 0 x := by rw [hx_con0_val]; norm_num
  have hx_con0_lt : -P.con 0 x < (l / (K * ((2 * (20 : ℕ) + 1 : ℕ) : ℝ))) * η := by
    rw [hx_con0_val]; norm_num [l, K, η]
  have hx_conS_val : ∀ {i : Fin 20}, i ≠ 0 → -P.con i x = 1 / 99 := fun hi ↦ by simp [hconS_val hi]
  have hx_strict : x ∈ P.strictFeasibleSet := fun i ↦ by
    by_cases hi : i = 0
    · subst hi; linarith
    · linarith [hx_conS_val hi]
  have hact_zero : P.approxActiveSet ρ x = {0} := by
    ext i; rw [BarrierProgram.mem_approxActiveSet_iff, Set.mem_singleton_iff]
    refine ⟨fun hi ↦ by by_contra hne; have := hx_conS_val hne; dsimp only [ρ] at hi; linarith,
      fun hi ↦ ?_⟩
    subst hi; rw [hx_con0_val]; norm_num [ρ]
  let g₀ : EuclideanSpace ℝ (Fin 2) := (10 : ℝ) • v₀
  let gCon : Fin 20 → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ if i = 0 then ∇ (P.con 0) x else (10 : ℝ) • v₀
  let barAlpha : Fin 20 → ℝ := fun i ↦ if i = 0 then -P.con 0 x else 1 / 198
  let alphaLow := barAlpha; let thetaHat : Fin 20 → ℝ := fun _ ↦ K
  let g := lbGradEst η g₀ gCon barAlpha; let γ := adaptiveGamma η M₀ M alphaLow thetaHat g
  let A := ∑ i ∈ s, (-P.con i x)⁻¹ • ∇ (P.con i) x; let B := (1 / η) • g - A
  have hg₀_norm : ‖g₀‖ ≤ K := by
    rw [show g₀ = (10 : ℝ) • v₀ from rfl, norm_smul, Real.norm_of_nonneg (by norm_num), hv₀_norm]
    norm_num [K]
  have hgrad0_x : ∇ (P.con 0) x = ((10 - 1 / 42000 : ℝ) / 98) • e₀ := by
    rw [(hgrad_con0 x).gradient, show x = (10 - 1 / 42000 : ℝ) • e₀ from rfl, smul_smul]; ring_nf
  have hgradS_x : ∀ {i : Fin 20}, i ≠ 0 → ∇ (P.con i) x = (99 / 10 : ℝ) • u₀ := fun hi ↦ by
    rw [(hgrad_conS hi x).gradient, sub_self, mul_zero, zero_smul, zero_add, sub_self,
      inner_zero_right, mul_zero, Real.cos_zero, mul_one]
  have hgCon_norm : ∀ i, ‖gCon i‖ ≤ K := fun i ↦ by
    dsimp only [gCon]; split_ifs
    · rw [hgrad0_x, norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm]; norm_num [K]
    · rw [norm_smul, Real.norm_of_nonneg (by norm_num), hv₀_norm]; norm_num [K]
  have hgCon_err : ∀ i ∈ P.approxActiveSet ρ x,
      ‖gCon i - ∇ (P.con i) x‖ ≤ (-P.con i x) * K / η := fun i hi ↦ by
    rw [hact_zero, Set.mem_singleton_iff] at hi; subst hi
    simp only [gCon, ↓reduceIte, sub_self, norm_zero]
    exact div_nonneg (mul_nonneg hx_con0_pos.le (by norm_num [K])) (by norm_num [η])
  have hbarAlpha_err : ∀ i, |barAlpha i - (-P.con i x)| ≤
      min ((-P.con i x) / 2) ((-P.con i x) ^ 2 / (2 * η)) := fun i ↦ by
    by_cases hi : i = 0
    · subst hi; simp only [barAlpha, ↓reduceIte, sub_self, abs_zero]
      exact le_min (by linarith) (by positivity)
    · simp only [barAlpha, hi, ↓reduceIte, hx_conS_val hi]; norm_num [η]
  have halphaLow_bd : ∀ i, (-P.con i x) / 2 ≤ alphaLow i ∧ alphaLow i ≤ -P.con i x := fun i ↦ by
    by_cases hi : i = 0
    · subst hi; simp only [alphaLow, barAlpha, ↓reduceIte]; constructor <;> linarith [hx_con0_pos]
    · simp only [alphaLow, barAlpha, hi, ↓reduceIte, hx_conS_val hi]; constructor <;> norm_num
  have htheta_ge : ∀ i, |dirProj (∇ (P.con i) x) g| ≤ thetaHat i := fun i ↦ by
    refine (abs_dirProj_le_norm _ _).trans ?_
    by_cases hi : i = 0
    · subst hi; rw [hgrad0_x, norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm]
      norm_num [thetaHat, K]
    · rw [hgradS_x hi, norm_smul, Real.norm_of_nonneg (by norm_num), hu₀_norm]
      norm_num [thetaHat, K]
  have hA_eq : A = ((-P.con 0 x)⁻¹ * ((10 - 1 / 42000 : ℝ) / 98)) • e₀ +
      (186219 / 10 : ℝ) • u₀ := by
    dsimp only [A, s]; rw [Fin.sum_univ_succ]
    have hrest : ∑ k : Fin 19, (-P.con k.succ x)⁻¹ • ∇ (P.con k.succ) x =
        (186219 / 10 : ℝ) • u₀ := by
      have hterm : ∀ k : Fin 19,
          (-P.con k.succ x)⁻¹ • ∇ (P.con k.succ) x = (9801 / 10 : ℝ) • u₀ := fun k ↦ by
        rw [hx_conS_val k.succ_ne_zero, hgradS_x k.succ_ne_zero, smul_smul]; norm_num
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
    rw [hgrad0_x, smul_smul, hrest]
  have hG_eq : (1 / η) • g = ((-P.con 0 x)⁻¹ * ((10 - 1 / 42000 : ℝ) / 98)) • e₀ +
      (38620 : ℝ) • v₀ := by
    have hrest : ∑ k : Fin 19, (barAlpha k.succ)⁻¹ • gCon k.succ = (37620 : ℝ) • v₀ := by
      have hterm : ∀ k : Fin 19, (barAlpha k.succ)⁻¹ • gCon k.succ = (1980 : ℝ) • v₀ := fun k ↦ by
        simp only [barAlpha, gCon, k.succ_ne_zero, ↓reduceIte, smul_smul]; norm_num
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
    have h0_term : (barAlpha 0)⁻¹ • gCon 0 =
        ((-P.con 0 x)⁻¹ * ((10 - 1 / 42000 : ℝ) / 98)) • e₀ := by
      simp only [barAlpha, gCon, ↓reduceIte, hgrad0_x, smul_smul]
    dsimp only [g, g₀]
    rw [lbGradEst_apply, smul_add, smul_smul, smul_smul, one_div_mul_cancel (by norm_num [η]),
      one_smul, Fin.sum_univ_succ, h0_term, hrest,
      show (1 / η * 10 : ℝ) • v₀ = (1000 : ℝ) • v₀ by norm_num [η],
      show (1000 : ℝ) • v₀ + (((-P.con 0 x)⁻¹ * ((10 - 1 / 42000 : ℝ) / 98)) • e₀ +
        (37620 : ℝ) • v₀) = ((-P.con 0 x)⁻¹ * ((10 - 1 / 42000 : ℝ) / 98)) • e₀ +
          ((1000 : ℝ) + 37620) • v₀ by rw [add_smul]; abel,
      show (1000 : ℝ) + 37620 = 38620 by norm_num]
  let c₀ : ℝ := (-P.con 0 x)⁻¹ * ((10 - 1 / 42000 : ℝ) / 98)
  have hc₀_val : c₀ = 35279916000 / 839999 := by dsimp only [c₀]; rw [hx_con0_val]; norm_num
  have hG0 : ((1 / η) • g) 0 = c₀ - 463440 / 13 := by
    rw [hG_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v₀, he₀_0, he₁_0]
    change c₀ * 1 + 38620 * (-12 / 13 * 1 + -5 / 13 * 0) = c₀ - 463440 / 13; ring
  have hG1 : ((1 / η) • g) 1 = -193100 / 13 := by
    rw [hG_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v₀, he₀_1, he₁_1]
    norm_num
  have hinner_AG_neg : ⟪A, (1 / η) • g⟫_ℝ < -34000000 := by
    have hA0 : A 0 = c₀ - 186219 / 26 := by
      rw [hA_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u₀, he₀_0, he₁_0]
      change c₀ * 1 + 186219 / 10 * (-5 / 13 * 1 + 12 / 13 * 0) = c₀ - 186219 / 26; ring
    have hA1 : A 1 = 1117314 / 65 := by
      rw [hA_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u₀, he₀_1, he₁_1]
      norm_num
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
      hA0, hA1, hG0, hG1, hc₀_val]; norm_num
  have hAB_lt : ‖A‖ < ‖B‖ := by
    have hpos : 0 < ‖B‖ ^ 2 - ‖A‖ ^ 2 := by
      rw [show B = (1 / η) • g - A from rfl, norm_sub_sq_real, real_inner_comm A ((1 / η) • g)]
      have h2 : (68000000 : ℝ) < -(2 * ⟪A, (1 / η) • g⟫_ℝ) := by
        rw [show -(2 * ⟪A, (1 / η) • g⟫_ℝ) = (-2) * ⟪A, (1 / η) • g⟫_ℝ by ring]
        exact (by norm_num : (68000000 : ℝ) = (-2) * (-34000000)).trans_lt
          (mul_lt_mul_of_neg_left hinner_AG_neg (by norm_num))
      rw [show ‖(1 / η) • g‖ ^ 2 - 2 * ⟪A, (1 / η) • g⟫_ℝ + ‖A‖ ^ 2 - ‖A‖ ^ 2 =
        ‖(1 / η) • g‖ ^ 2 + -(2 * ⟪A, (1 / η) • g⟫_ℝ) by ring]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) ((by norm_num : (0 : ℝ) < 68000000).trans h2)
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg B) (sub_pos.mp hpos)
  have hα_pos : ∀ i, 0 < alphaLow i := fun i ↦ by
    by_cases hi : i = 0
    · subst hi; simpa [alphaLow, barAlpha] using hx_con0_pos
    · simp [alphaLow, barAlpha, hi]
  have hm2_pos : 0 < localSmoothConst η M₀ M alphaLow thetaHat :=
    localSmoothConst_pos (by norm_num [M₀]) (by norm_num [η])
      (fun i ↦ by dsimp only [M]; split_ifs <;> norm_num) hα_pos
  have hγ_pos : 0 < γ := by
    dsimp only [γ]; by_cases hg0 : g = 0
    · rw [hg0, adaptiveGamma_eq_inv_of_zero hα_pos]; exact inv_pos.mpr hm2_pos
    · rw [adaptiveGamma_eq_min hα_pos hg0]
      exact lt_min (div_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
        stepSafetyBound_pos (hα_pos i) (by dsimp only [M]; split_ifs <;> norm_num) (thetaHat i))
        (norm_pos_iff.mpr hg0)) (inv_pos.mpr hm2_pos)
  have hm2_ge : (10 ^ 11 : ℝ) ≤ localSmoothConst η M₀ M alphaLow thetaHat := by
    rw [localSmoothConst_apply]
    have hsum1 : 0 ≤ ∑ i : Fin 20, M i / alphaLow i := Finset.sum_nonneg fun i _ ↦
      div_nonneg (by dsimp only [M]; split_ifs <;> norm_num) (hα_pos i).le
    have hterm0 : (10 ^ 11 : ℝ) ≤ 8 * η * ((thetaHat 0) ^ 2 / (alphaLow 0) ^ 2) := by
      have ht0 : thetaHat 0 = 10 := rfl; have ha0 : alphaLow 0 = -P.con 0 x := rfl
      rw [ht0, ha0, hx_con0_val]; dsimp only [η]; norm_num
    have hterm0_le : (thetaHat 0) ^ 2 / (alphaLow 0) ^ 2 ≤
        ∑ i : Fin 20, (thetaHat i) ^ 2 / (alphaLow i) ^ 2 := by
      rw [Fin.sum_univ_succ]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦
        div_nonneg (sq_nonneg _) (sq_nonneg _))
    exact (hterm0.trans (mul_le_mul_of_nonneg_left hterm0_le (by norm_num [η]))).trans
      (le_add_of_nonneg_left (add_nonneg (by norm_num [M₀]) (mul_nonneg (by norm_num [η]) hsum1)))
  have hγ_le : γ ≤ (10 ^ 11 : ℝ)⁻¹ :=
    (adaptiveGamma_le_inv_localSmoothConst hα_pos g).trans (inv_anti₀ (by norm_num) hm2_ge)
  have hg_norm_le : ‖g‖ ≤ 170 := by
    have hsq : ‖(1 / η) • g‖ ^ 2 ≤ 17000 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hG0, hG1, hc₀_val]; norm_num
    have h100 : 100 * ‖g‖ ≤ 17000 := by
      have hle : ‖(1 / η) • g‖ ≤ 17000 :=
        (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
          ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num)))
      rwa [norm_smul, Real.norm_of_nonneg (by norm_num [η]),
        show (1 / η : ℝ) = 100 by norm_num [η]] at hle
    exact ((le_div_iff₀' (by norm_num : (0 : ℝ) < 100)).mpr h100).trans_eq (by norm_num)
  have hstep_bd : ∀ i, γ * ‖g‖ ≤
      stepSafetyBound (-P.con i x) (dirProj (∇ (P.con i) x) g) (M i) := fun i ↦
    (adaptiveGamma_mul_norm_le_stepSafetyBound hα_pos g i).trans
      (stepSafetyBound_mono (hα_pos i) (halphaLow_bd i).2 ((htheta_ge i).trans (le_abs_self _))
        (by dsimp only [M]; split_ifs <;> norm_num))
  have hboot := fun t ht ↦ lemma_adaptive_gamma hx_strict hcon_cont hls hγ_pos.le hstep_bd t ht
  have hx_next_strict : x - γ • g ∈ P.strictFeasibleSet :=
    (hboot γ (Set.right_mem_Icc.mpr hγ_pos.le)).1
  have hseg_strict : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      x + t • (-(γ • g)) ∈ P.strictFeasibleSet := fun t ht ↦ by
    simpa only [smul_neg, ← sub_eq_add_neg, smul_smul] using
      (hboot (t * γ) ⟨mul_nonneg ht.1 hγ_pos.le, mul_le_of_le_one_left hγ_pos.le ht.2⟩).1
  have hcon_lower : ∀ i, P.con i (x - γ • g) - P.con i x ≥
      -γ * ⟪∇ (P.con i) x, g⟫_ℝ - (M i / 2) * γ ^ 2 * ‖g‖ ^ 2 := fun i ↦ by
    have hrem := abs_sub_inner_gradient_le_of_gradient_lipschitzOn_segment zero_le_one hseg_strict
      (fun z hz ↦ hls.2.2.2.2.2.1 i z (P.strictFeasibleSet_subset_feasibleSet hz))
      (fun y hy z hz ↦ hls.2.2.2.2.2.2.2.2.2 i y (P.strictFeasibleSet_subset_feasibleSet hy)
        z (P.strictFeasibleSet_subset_feasibleSet hz))
    simp only [one_smul, smul_neg, ← sub_eq_add_neg, inner_neg_right, real_inner_smul_right,
      norm_neg, norm_smul, Real.norm_of_nonneg hγ_pos.le, one_pow, mul_one, mul_pow] at hrem
    have h1 : -(M i / 2 * (γ ^ 2 * ‖g‖ ^ 2)) ≤
        P.con i (x - γ • g) - P.con i x + γ * ⟪∇ (P.con i) x, g⟫_ℝ := by
      simpa only [one_mul, sub_neg_eq_add] using (abs_le.mp hrem).1
    have h2 := add_le_add_right h1 (-(γ * ⟪∇ (P.con i) x, g⟫_ℝ))
    exact (h2.trans_eq (by ring)).trans_eq' (by ring)
  have hlog_sum : ∑ i ∈ s, (-Real.log (-P.con i x)) <
      ∑ i ∈ s, (-Real.log (-P.con i (x - γ • g))) := by
    have hterm_log : ∀ i : Fin 20,
        (-γ * ⟪∇ (P.con i) x, g⟫_ℝ - (M i / 2) * γ ^ 2 * ‖g‖ ^ 2) / (-P.con i x) ≤
          (-Real.log (-P.con i (x - γ • g))) - (-Real.log (-P.con i x)) := fun i ↦ by
      have hu : 0 < -P.con i x := neg_pos.mpr (hx_strict i)
      have hv : 0 < -P.con i (x - γ • g) := neg_pos.mpr (hx_next_strict i)
      have hlog1 := Real.log_le_sub_one_of_pos (div_pos hv hu)
      rw [Real.log_div hv.ne' hu.ne'] at hlog1
      have hsub1 : (P.con i (x - γ • g) - P.con i x) / (-P.con i x) =
          1 - (-P.con i (x - γ • g)) / (-P.con i x) := by field_simp [(hx_strict i).ne]; ring
      have hd := (div_le_div_of_nonneg_right (hcon_lower i) hu.le).trans_eq hsub1
      have hneg := neg_le_neg hlog1
      rw [neg_sub, neg_sub] at hneg
      exact hd.trans (hneg.trans_eq (by ring))
    have hid : ∑ i ∈ s, (-γ * ⟪∇ (P.con i) x, g⟫_ℝ - (M i / 2) * γ ^ 2 * ‖g‖ ^ 2) / (-P.con i x) =
        γ * (-⟪A, g⟫_ℝ - γ * ‖g‖ ^ 2 * ∑ i ∈ s, M i / (2 * (-P.con i x))) := by
      dsimp only [A]; rw [sum_inner, mul_sub, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib,
        ← mul_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left]; field_simp [(hx_strict i).ne]; ring
    have hsum_ineq : γ * (-⟪A, g⟫_ℝ - γ * ‖g‖ ^ 2 * ∑ i ∈ s, M i / (2 * (-P.con i x))) ≤
        ∑ i ∈ s, (-Real.log (-P.con i (x - γ • g))) - ∑ i ∈ s, (-Real.log (-P.con i x)) :=
      hid.symm.trans_le ((Finset.sum_le_sum fun i _ ↦ hterm_log i).trans_eq
        (Finset.sum_sub_distrib _ _))
    have hAg_gt : (340000 : ℝ) < -⟪A, g⟫_ℝ := by
      have heq : -⟪A, g⟫_ℝ = -(1 / 100 : ℝ) * ⟪A, (1 / η) • g⟫_ℝ := by
        rw [real_inner_smul_right]; dsimp only [η]; ring
      rw [heq]
      exact (by norm_num : (340000 : ℝ) = (-(1 / 100 : ℝ)) * (-34000000)).trans_lt
        (mul_lt_mul_of_neg_left hinner_AG_neg (by norm_num))
    have hMsum_le : ∑ i ∈ s, M i / (2 * (-P.con i x)) ≤ 2 * 10 ^ 9 := by
      dsimp only [s]; rw [Fin.sum_univ_succ]
      have h0 : M 0 / (2 * (-P.con 0 x)) ≤ 5000 := by
        have hM0 : M 0 = 1 / 98 := rfl; rw [hM0, hx_con0_val]; norm_num
      have hrest : ∑ k : Fin 19, M k.succ / (2 * (-P.con k.succ x)) ≤ 10 ^ 9 := by
        have hterm : ∀ k : Fin 19, M k.succ / (2 * (-P.con k.succ x)) = 49500000 := fun k ↦ by
          have hMk : M k.succ = 10 ^ 6 := ite_eq_right_iff.mpr fun h ↦ absurd h k.succ_ne_zero
          rw [hMk, hx_conS_val k.succ_ne_zero]; norm_num
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
      exact (add_le_add h0 hrest).trans (by norm_num)
    have hrem_lt : γ * ‖g‖ ^ 2 * ∑ i ∈ s, M i / (2 * (-P.con i x)) < 1000 := by
      have hg_sq : ‖g‖ ^ 2 ≤ 170 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hg_norm_le 2
      have hsum_nn : 0 ≤ ∑ i ∈ s, M i / (2 * (-P.con i x)) := Finset.sum_nonneg fun i _ ↦
        div_nonneg (by dsimp only [M]; split_ifs <;> norm_num)
          (mul_nonneg zero_le_two (neg_pos.mpr (hx_strict i)).le)
      exact (mul_le_mul (mul_le_mul hγ_le hg_sq (sq_nonneg _) (by norm_num)) hMsum_le hsum_nn
        (by norm_num)).trans_lt (by norm_num)
    have hpos_diff : 0 < -⟪A, g⟫_ℝ - γ * ‖g‖ ^ 2 * ∑ i ∈ s, M i / (2 * (-P.con i x)) :=
      (by norm_num : (0 : ℝ) < 340000 - 1000).trans (sub_lt_sub hAg_gt hrem_lt)
    exact sub_pos.mp ((mul_pos hγ_pos hpos_diff).trans_le hsum_ineq)
  have hprod_lt : ∏ i ∈ s, (-P.con i (x - γ • g)) < ∏ i ∈ s, (-P.con i x) := by
    have hlog_prod : Real.log (∏ i ∈ s, (-P.con i (x - γ • g))) <
        Real.log (∏ i ∈ s, (-P.con i x)) := by
      rw [Real.log_prod fun i _ ↦ (neg_pos.mpr (hx_next_strict i)).ne',
        Real.log_prod fun i _ ↦ (neg_pos.mpr (hx_strict i)).ne']
      rw [← neg_lt_neg_iff, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
      exact hlog_sum
    exact (Real.log_lt_log_iff (Finset.prod_pos fun i _ ↦ neg_pos.mpr (hx_next_strict i))
      (Finset.prod_pos fun i _ ↦ neg_pos.mpr (hx_strict i))).mp hlog_prod
  exact ⟨P, x, g, g₀, gCon, barAlpha, alphaLow, thetaHat, M, s, hdiam, hsafe, hmfcq, hcon_cont,
    hls, hx_strict, le_rfl, by norm_num [l, K], fun _ ↦ le_rfl, Finset.subset_univ _, hg₀_norm,
    hgCon_norm, hgCon_err, hbarAlpha_err, rfl, halphaLow_bd, htheta_ge,
    fun _ ↦ by norm_num [thetaHat, K], hx_con0_lt, hγ_pos, hx_next_strict, hAB_lt, hprod_lt⟩

end Papers.arxiv_2207_10415
