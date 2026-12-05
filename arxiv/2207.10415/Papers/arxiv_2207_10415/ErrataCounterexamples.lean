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

public import Papers.arxiv_2207_10415.StronglyConvexConvergence
public import Papers.arxiv_2207_10415.NonConvexConvergence
public import Papers.arxiv_2207_10415.ZerothOrderEstimator

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Genuine-Carrier Counterexamples to Compiled-Source Discrepancies (Errata 1–6)

Compiling genuine-carrier counterexamples (satisfying all standing assumptions of
`arXiv:2207.10415v1`, `ExtendedLogBarriers.tex` L1–1848, under standard Lean axioms) for
compiled-source Discrepancies 1–6 across smoothness, Lemma 1 (`lemma:LBGradEstimatorVarBias`),
`thm:safety`, `Appendix:5`, `thm:convex`, and `thm:str-convex`. Counterexamples for Errata 7–8
live in `ErrataBoundaryZerothOrder`.

## Main declarations

- `Papers.«arxiv-2207.10415».erratum1_oneSided_smoothness_not_gradient_lipschitz`
- `Papers.«arxiv-2207.10415».erratum2_lemma1_missing_dim_and_union_bound`
- `Papers.«arxiv-2207.10415».erratum3_thm_safety_union_bound`
- `Papers.«arxiv-2207.10415».erratum4_appendix5_extraneous_eta`
- `Papers.«arxiv-2207.10415».erratum5_thm_convex_factor_two`
- `Papers.«arxiv-2207.10415».erratum6_thm_str_convex_eq2_eq3_T0`

## Source correspondence

- `ExtendedLogBarriers.tex` (`assumption:1`, `lemma:LBGradEstimatorVarBias`, `thm:safety`,
  `thm:non-convex`, `thm:convex`, `thm:str-convex`, `Appendix:5`) of `arXiv:2207.10415v1`.

## Formalization notes

See `README.md#formalization-notes` (Items 1–6).
-/

@[expose] public section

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

private lemma grad_linear_obj (P : BarrierProgram 1 1) (c : ℝ) (hobj : ∀ x, P.obj x = c * x 0)
    (x : EuclideanSpace ℝ (Fin 1)) : ∇ P.obj x = EuclideanSpace.single 0 c := by
  rw [show P.obj = fun y ↦ c * y 0 from funext hobj]
  exact (hasGradientAt_const_mul_coord0 c x).gradient

private lemma grad_quad_con (P : BarrierProgram 1 1) (a b : ℝ)
    (hcon : ∀ x, P.con 0 x = a * (x 0) ^ 2 - b) (x : EuclideanSpace ℝ (Fin 1)) :
    ∇ (P.con 0) x = (2 * a) • x := by
  rw [show P.con 0 = fun y : EuclideanSpace ℝ (Fin 1) ↦ a * ‖y‖ ^ 2 - b from by
    ext y; rw [hcon y, euclid1_norm_sq_eq]]
  exact (hasGradientAt_const_mul_norm_sq_sub a b x).gradient

private lemma fin1_unit_logBarrierGrad_zero (P : BarrierProgram 1 1) (c η : ℝ)
    (hobj : ∀ x, P.obj x = c * x 0) (hcon : ∀ x, P.con 0 x = (x 0) ^ 2 - 1) :
    P.logBarrierGrad η 0 = EuclideanSpace.single 0 c := by
  have hc0 : ∇ (P.con 0) (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
    rw [grad_quad_con P 1 1 (fun z ↦ by rw [hcon z, one_mul]) 0, smul_zero]
  simp [BarrierProgram.logBarrierGrad_apply, grad_linear_obj P c hobj 0, hc0]

private lemma fin1_unit_con_continuous (P : BarrierProgram 1 1)
    (hcon : ∀ x, P.con 0 x = (x 0) ^ 2 - 1) : ∀ i, Continuous (P.con i) := fun i ↦ by
  obtain rfl := Fin.eq_zero i; exact continuous_iff_continuousAt.mpr fun x ↦ by
    rw [show P.con 0 = fun y : EuclideanSpace ℝ (Fin 1) ↦ 1 * ‖y‖ ^ 2 - 1 from by
      ext y; rw [hcon y, one_mul, euclid1_norm_sq_eq]]
    exact (hasGradientAt_const_mul_norm_sq_sub 1 1 x).continuousAt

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

private lemma fin1_unit_strict_of_sq_lt {P : BarrierProgram 1 1}
    (hcon : ∀ x, P.con 0 x = (x 0) ^ 2 - 1) {r : ℝ} (hr : r ^ 2 < 1) :
    (r • EuclideanSpace.single (0 : Fin 1) 1) ∈ P.strictFeasibleSet := fun i ↦ by
  obtain rfl := Fin.eq_zero i; rw [hcon]
  simp only [PiLp.smul_apply, PiLp.single_apply, Fin.isValue, ↓reduceIte, smul_eq_mul, mul_one]
  linarith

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

private lemma fin1_unit_linear_props (P : BarrierProgram 1 1) (c L₀ M₀ : ℝ)
    (hL₀ : 0 < L₀) (hM₀ : 0 < M₀) (hc : |c| ≤ L₀)
    (hobj : ∀ x, P.obj x = c * x 0) (hcon : ∀ x, P.con 0 x = (x 0) ^ 2 - 1) :
    P.HasBoundedDiameter 2 ∧ P.HasSafeStart 0 1 ∧ P.IsConvex ∧ P.HasExtendedMFCQ 1 (1 / 2) 1 ∧
      P.HasLipSmoothOn P.feasibleSet L₀ M₀ (fun _ ↦ 2) (fun _ ↦ 2) := by
  have hp := fin1_poly_props P 1 1 1 1 0 c L₀ M₀ one_pos one_pos one_pos (by norm_num) one_pos
    (by norm_num) hL₀ hM₀ (by simpa using hc) (by simpa using hM₀.le)
    (fun x ↦ by rw [hobj x]; ring) (fun x ↦ by rw [hcon x]; ring)
  exact ⟨by simpa only [mul_one] using hp.1, hp.2.1, fin1_poly_isConvex P 1 1 0 c zero_le_one
    le_rfl (fun x ↦ by rw [hobj x]; ring) (fun x ↦ by rw [hcon x]; ring), hp.2.2.1,
    by simpa only [mul_one] using hp.2.2.2⟩

private lemma fin1_unit_min_logBarrier (P : BarrierProgram 1 1) (c η : ℝ) (hη : 0 < η)
    (hobj : ∀ x, P.obj x = c * x 0) (hcon : ∀ x, P.con 0 x = (x 0) ^ 2 - 1) :
    ∃ xEta ∈ P.strictFeasibleSet, IsMinOn (P.logBarrier η) P.strictFeasibleSet xEta := by
  have hb :=
    fin1_unit_linear_props P c (|c| + 1) 1 (by positivity) one_pos (by linarith) hobj hcon
  exact P.exists_isMinOn_logBarrier hb.1 hb.2.1 hη (continuous_iff_continuousAt.mpr fun x ↦ by
    rw [show P.obj = fun y ↦ c * y 0 from funext hobj]
    exact (hasGradientAt_const_mul_coord0 c x).continuousAt) (fin1_unit_con_continuous P hcon)

private lemma weightedAvgIterate_const {d : ℕ} (c : ℝ) (hc : c ≠ 0)
    (v : EuclideanSpace ℝ (Fin d)) {T : ℕ} (hT : 0 < T) :
    weightedAvgIterate (fun _ ↦ c) (fun _ ↦ v) T = v := by
  rw [weightedAvgIterate_apply, Finset.sum_const, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀
      (mul_ne_zero (Nat.cast_ne_zero.mpr hT.ne') hc), one_smul]

private lemma real_log_lt_one {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 2) : Real.log x < 1 := by
  rw [Real.log_lt_iff_lt_exp hx0]; linarith [Real.add_one_lt_exp one_ne_zero]

private lemma fin1_unit_neg910_logBarrier_lt (P : BarrierProgram 1 1) (c η : ℝ) (hη : 0 < η)
    (hobj : ∀ x, P.obj x = c * x 0) (hcon : ∀ x, P.con 0 x = (x 0) ^ 2 - 1)
    {xEta : EuclideanSpace ℝ (Fin 1)} (hmin : IsMinOn (P.logBarrier η) P.strictFeasibleSet xEta) :
    P.logBarrier η xEta < -(9 / 10 : ℝ) * c + 2 * η := by
  let z : EuclideanSpace ℝ (Fin 1) := (-9 / 10 : ℝ) • EuclideanSpace.single 0 1
  have hlog : Real.log (100 / 19 : ℝ) < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h4 : ∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / ((Nat.factorial i) : ℝ) = 8 / 3 := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    have h2 := pow_le_pow_left₀ (by norm_num)
      (h4 ▸ Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 4) 2
    rw [← Real.exp_nat_mul] at h2; norm_num at h2; linarith
  have hBz : P.logBarrier η z = -(9 / 10 : ℝ) * c + η * Real.log (100 / 19 : ℝ) := by
    rw [BarrierProgram.logBarrier_apply, Fin.sum_univ_one, hobj z, hcon z,
      show z 0 = -9 / 10 by simp [z], show -((-9 / 10 : ℝ) ^ 2 - 1) = 19 / 100 by norm_num,
      show -Real.log (19 / 100 : ℝ) = Real.log (100 / 19 : ℝ) by rw [← Real.log_inv]; norm_num]
    ring
  exact (hmin (a := z) (fin1_unit_strict_of_sq_lt hcon (by norm_num))).trans_lt
    (by rw [hBz]; nlinarith)

private lemma rademacherProductMeasure_real_finset {k : ℕ} (T : Finset (Fin k → Bool)) :
    (rademacherProductMeasure (Fin k)).real (T : Set (Fin k → Bool)) =
      (T.card : ℝ) * (1 / 2 : ℝ) ^ k := by
  have hb : ∀ b : Bool, (bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩).real
      {b} = (1 / 2 : ℝ) := fun b ↦ by
    cases b
    · rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false)
        (by decide) rfl]; norm_num
    · exact bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true)
        rfl (by decide)
  rw [Measure.real, show (T : Set (Fin k → Bool)) = ⋃ ω ∈ T, ({ω} : Set (Fin k → Bool)) by
    ext ω; simp, measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
    (fun _ _ ↦ measurableSet_singleton _), ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  simp_rw [show ∀ ω : Fin k → Bool,
      ((rademacherProductMeasure (Fin k)) {ω}).toReal = (1 / 2 : ℝ) ^ k from fun ω ↦ by
    rw [rademacherProductMeasure_def, Measure.pi_singleton, ENNReal.toReal_prod]
    simp_rw [show ∀ i, (bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
      {ω i}).toReal = (1 / 2 : ℝ) from fun i ↦ hb (ω i)]; simp, Finset.sum_const, nsmul_eq_mul]

/-- **Erratum 1 (`ExtendedLogBarriers.tex` L76–77, `assumption:1` L90, `P2` L1609)**:
one-sided quadratic smoothness does not imply gradient Lipschitz continuity. -/
theorem erratum1_oneSided_smoothness_not_gradient_lipschitz :
    ∃ (P : BarrierProgram 1 1) (y z : EuclideanSpace ℝ (Fin 1)),
      P.HasBoundedDiameter 2 ∧ P.HasSafeStart 0 1 ∧ P.HasExtendedMFCQ 1 (1 / 2) 1 ∧
      P.HasLipSmoothOn P.feasibleSet 10 10 (fun _ ↦ 2) (fun _ ↦ 2) ∧
      (∀ u v : EuclideanSpace ℝ (Fin 1),
        P.obj u ≤ P.obj v + ⟪∇ P.obj v, u - v⟫_ℝ + (1 / 2 : ℝ) * ‖u - v‖ ^ 2) ∧
      y ∈ P.feasibleSet ∧ z ∈ P.feasibleSet ∧ 1 * ‖y - z‖ < ‖∇ P.obj y - ∇ P.obj z‖ := by
  let P : BarrierProgram 1 1 := ⟨fun x ↦ -5 * (x 0) ^ 2, fun _ x ↦ (x 0) ^ 2 - 1⟩
  have hcon : ∀ x, P.con 0 x = 1 * (x 0) ^ 2 - 1 := fun x ↦ by simp [P]
  have hb := fin1_poly_props P 1 1 1 1 (-5) 0 10 10 one_pos one_pos one_pos (by norm_num) one_pos
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun x ↦ by simp [P]) hcon
  have hgrad : ∀ x, HasGradientAt P.obj ((-10 : ℝ) • x) x := fun x ↦ by
    rw [show P.obj = fun w : EuclideanSpace ℝ (Fin 1) ↦ -5 * ‖w‖ ^ 2 - 0 from by
      ext w; simp [P, euclid1_norm_sq_eq]]
    simpa [show (2 : ℝ) * -5 = -10 by norm_num] using
      hasGradientAt_const_mul_norm_sq_sub (-5) 0 x
  let y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hmem := fin1_quad_mem_feasibleSet P 1 1 1 one_pos zero_le_one (by norm_num) hcon
  exact ⟨P, y, 0, by simpa only [mul_one] using hb.1, hb.2.1, hb.2.2.1,
    by simpa only [mul_one] using hb.2.2.2, fun u v ↦ by
      rw [(hgrad v).gradient, real_inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_one, euclid1_norm_sq_eq]
      simp only [P, star_trivial, PiLp.sub_apply]; nlinarith [sq_nonneg (u 0 - v 0)],
    (hmem y).mpr (by simp [y]), (hmem 0).mpr (by simp), by
      rw [(hgrad y).gradient, (hgrad 0).gradient, sub_zero, smul_zero, sub_zero, norm_smul,
        Real.norm_of_nonpos (by norm_num), euclid1_single_zero_norm]; norm_num⟩

/-- **Erratum 2 (`ExtendedLogBarriers.tex` `lemma:LBGradEstimatorVarBias`, L266–279,
`eq:delta_bound`, `A:var` L1476–1496)**: omitted `√d` dimension factor and `2m + 1` union
bound. -/
theorem erratum2_lemma1_missing_dim_and_union_bound :
    (∃ (P : BarrierProgram 4 1) (O : StochasticOracle 4 1 (Fin 4 → Bool)),
      let μ := rademacherProductMeasure (Fin 4)
      P.HasBoundedDiameter 2 ∧ P.HasSafeStart 0 1 ∧ P.IsConvex ∧
      P.HasLipSmoothOn P.feasibleSet 1 1 (fun _ ↦ 2) (fun _ ↦ 2) ∧
      P.HasExtendedMFCQ 1 (1 / 2) (1 / 8) ∧
      IsSubgaussianVec (fun ω ↦ O.gradObj 0 ω - ∇ P.obj 0) 1 μ ∧
      (∫ ω, O.gradObj 0 ω ∂μ = ∇ P.obj 0) ∧
      (∀ i, HasSubgaussianMGF (fun ω ↦ O.valCon i 0 ω - P.con i 0) 0 μ ∧
        IsSubgaussianVec (fun ω ↦ O.gradCon i 0 ω - ∇ (P.con i) 0) 0 μ) ∧
      (∀ ω : Fin 1 → (Fin 4 → Bool),
        ‖oracleLBGradEst O (1 / 2) 0 1 ω - P.logBarrierGrad (1 / 2) 0‖ = 2) ∧
      (batchMeasure μ 1).real {ω | ‖oracleLBGradEst O (1 / 2) 0 1 ω -
        P.logBarrierGrad (1 / 2) 0‖ ≤ √(Real.log (1 / (1 / 2 : ℝ)))} = 0 ∧
      (batchMeasure μ 1).real {ω | ‖oracleLBGradEst O (1 / 2) 0 1 ω -
        P.logBarrierGrad (1 / 2) 0‖ ≤ 2 * √(Real.log (1 / (1 / 2 : ℝ)))} = 0 ∧
      (0 : ℝ) < 1 - (1 / 2 : ℝ)) ∧
    (∃ (P₁ : BarrierProgram 1 1) (O₁ : StochasticOracle 1 1 (Fin 6 → Bool)),
      let μ₁ := rademacherProductMeasure (Fin 6); let μn := batchMeasure μ₁ 1
      let δ : ℝ := 1 / 2
      P₁.HasBoundedDiameter 2 ∧ P₁.HasSafeStart 0 1 ∧ P₁.IsConvex ∧
      P₁.HasLipSmoothOn P₁.feasibleSet 1 1 (fun _ ↦ 2) (fun _ ↦ 2) ∧
      P₁.HasExtendedMFCQ 1 (1 / 2) 1 ∧
      IsSubgaussianVec (fun ω ↦ O₁.gradObj 0 ω - ∇ P₁.obj 0) 1 μ₁ ∧
      (∫ ω, O₁.gradObj 0 ω ∂μ₁ = ∇ P₁.obj 0) ∧
      IsSubgaussianVec (fun ω ↦ O₁.gradCon 0 0 ω - ∇ (P₁.con 0) 0) 1 μ₁ ∧
      (∫ ω, O₁.gradCon 0 0 ω ∂μ₁ = ∇ (P₁.con 0) 0) ∧
      HasSubgaussianMGF (fun ω ↦ O₁.valCon 0 0 ω - P₁.con 0 0) 1 μ₁ ∧
      (∫ ω, O₁.valCon 0 0 ω ∂μ₁ = P₁.con 0 0) ∧
      μn.real {ω | ‖batchAvgVec (O₁.gradObj 0) 1 ω - ∇ P₁.obj 0‖ ≤
        √(Real.log (1 / δ))} = 1 - δ ∧
      μn.real {ω | ‖batchAvgVec (O₁.gradCon 0 0) 1 ω - ∇ (P₁.con 0) 0‖ ≤
        √(Real.log (1 / δ))} = 1 - δ ∧
      μn.real {ω | |(-batchAvgScalar (O₁.valCon 0 0) 1 ω) - (-P₁.con 0 0)| ≤
        √(Real.log (1 / δ))} = 1 - δ ∧
      μn.real {ω | ‖batchAvgVec (O₁.gradObj 0) 1 ω - ∇ P₁.obj 0‖ ≤ √(Real.log (1 / δ)) ∧
        ‖batchAvgVec (O₁.gradCon 0 0) 1 ω - ∇ (P₁.con 0) 0‖ ≤ √(Real.log (1 / δ)) ∧
        |(-batchAvgScalar (O₁.valCon 0 0) 1 ω) - (-P₁.con 0 0)| ≤
          √(Real.log (1 / δ))} = 1 / 8 ∧ (1 / 8 : ℝ) < 1 - δ) := by
  refine ⟨?_, ?_⟩
  · let P : BarrierProgram 4 1 := ⟨fun _ ↦ 0, fun _ x ↦ ‖x‖ ^ 2 - 1⟩
    let O : StochasticOracle 4 1 (Fin 4 → Bool) :=
      { valObj := fun _ _ ↦ 0, valCon := fun i z _ ↦ P.con i z
        gradObj := fun _ ω ↦ rademacherEuclideanVec (Fin 4) ω
        gradCon := fun i z _ ↦ ∇ (P.con i) z }
    have hfeas : ∀ x : EuclideanSpace ℝ (Fin 4), x ∈ P.feasibleSet ↔ ‖x‖ ≤ 1 := fun x ↦ by
      rw [BarrierProgram.mem_feasibleSet_iff]
      exact ⟨fun h ↦ by nlinarith [h 0, norm_nonneg x], fun h i ↦ by
        obtain rfl := Fin.eq_zero i; change ‖x‖ ^ 2 - 1 ≤ 0; nlinarith [norm_nonneg x]⟩
    have hdiam : P.HasBoundedDiameter 2 := ⟨by norm_num, fun x hx y hy ↦
      (norm_sub_le x y).trans (by linarith [(hfeas x).mp hx, (hfeas y).mp hy])⟩
    have hsafe : P.HasSafeStart 0 1 := ⟨one_pos, fun i ↦ by obtain rfl := Fin.eq_zero i; simp [P]⟩
    have hconv : P.IsConvex := ⟨convexOn_const 0 convex_univ, fun i ↦ by
      obtain rfl := Fin.eq_zero i; simpa [P] using convexOn_quad_sub (d := 4) 1 1 zero_le_one⟩
    have hgc : ∀ i : Fin 1, ∀ x : EuclideanSpace ℝ (Fin 4),
        HasGradientAt (P.con i) ((2 : ℝ) • x) x := fun i x ↦ by
      obtain rfl := Fin.eq_zero i
      simpa [P] using hasGradientAt_const_mul_norm_sq_sub (d := 4) 1 1 x
    have hls : P.HasLipSmoothOn P.feasibleSet 1 1 (fun _ ↦ 2) (fun _ ↦ 2) :=
      ⟨one_pos, one_pos, fun _ ↦ two_pos, fun _ ↦ two_pos, fun _ _ ↦ differentiableAt_const 0,
      fun i x _ ↦ (hgc i x).differentiableAt, fun _ _ _ _ ↦ by simp [P], fun i x hx y hy ↦ by
        obtain rfl := Fin.eq_zero i
        rw [show P.con 0 x - P.con 0 y = (‖x‖ + ‖y‖) * (‖x‖ - ‖y‖) by simp [P]; ring,
          abs_mul, abs_of_nonneg (by positivity)]
        nlinarith [mul_le_mul (add_le_add ((hfeas x).mp hx) ((hfeas y).mp hy))
          (abs_norm_sub_norm_le x y) (abs_nonneg _) (by positivity)],
      fun _ _ _ _ ↦ by simp [P], fun i x _ y _ ↦ by
        rw [(hgc i x).gradient, (hgc i y).gradient, ← smul_sub, norm_smul,
          Real.norm_of_nonneg zero_le_two]⟩
    have hmfcq : P.HasExtendedMFCQ 1 (1 / 2) (1 / 8) := by
      convert P.hasExtendedMFCQ_of_convex hdiam hsafe hconv
        (fun i x _ ↦ (hgc i x).differentiableAt) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2) using 1; norm_num
    let μ := rademacherProductMeasure (Fin 4)
    have hrad := isSubgaussianVec_rademacherEuclideanVec (Fin 4)
    have hnorm : ∀ ω : Fin 1 → (Fin 4 → Bool),
        ‖oracleLBGradEst O (1 / 2) 0 1 ω - P.logBarrierGrad (1 / 2) 0‖ = 2 := fun ω ↦ by
      have hc0 : ∇ (P.con 0) (0 : EuclideanSpace ℝ (Fin 4)) = 0 := by
        simpa using (hgc 0 0).gradient
      rw [oracleLBGradEst_apply, lbGradEst_apply, Fin.sum_univ_one,
        show P.logBarrierGrad (1 / 2) 0 = 0 by simp [BarrierProgram.logBarrierGrad_apply, P, hc0],
        show batchAvgVec (O.gradObj 0) 1 ω = rademacherEuclideanVec (Fin 4) (ω 0) by
          simp [O, batchAvgVec_apply],
        show batchAvgVec (O.gradCon 0 0) 1 ω = 0 by simp [O, batchAvgVec_apply, hc0],
        smul_zero, smul_zero, add_zero, sub_zero, norm_rademacherEuclideanVec, Fintype.card_fin,
        Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hsemp : ∀ c ≤ (2 : ℝ), {ω : Fin 1 → (Fin 4 → Bool) | ‖oracleLBGradEst O (1 / 2) 0 1 ω -
        P.logBarrierGrad (1 / 2) 0‖ ≤ c * √(Real.log (1 / (1 / 2 : ℝ)))} = ∅ := fun c hc ↦ by
      have hlt : √(Real.log (1 / (1 / 2 : ℝ))) < 1 :=
        (Real.sqrt_lt' one_pos).mpr (by norm_num; exact real_log_lt_one zero_lt_two le_rfl)
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rw [hnorm ω]; nlinarith [Real.sqrt_nonneg (Real.log (1 / (1 / 2 : ℝ)))]
    exact ⟨P, O, hdiam, hsafe, hconv, hls, hmfcq, by simpa [O, P] using hrad, by
      simpa [O, P] using integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _
        Integrable.of_finite fun u ↦ (hrad.hasSubgaussianMGF_inner u).integral_eq_zero,
      fun i ↦ ⟨by simp [O], by simp only [O, sub_self]; exact IsSubgaussianVec.zero⟩,
      hnorm, by simpa using congrArg ((batchMeasure μ 1).real) (hsemp 1 one_le_two),
      by rw [hsemp 2 le_rfl]; simp, by norm_num⟩
  · let P₁ : BarrierProgram 1 1 := ⟨fun _ ↦ 0, fun _ x ↦ (x 0) ^ 2 - 1⟩
    have hb := fin1_unit_linear_props P₁ 0 1 1 one_pos one_pos (by norm_num)
      (fun _ ↦ by simp [P₁]) (fun _ ↦ rfl)
    let ψ : Fin 6 → Fin 6 → (Fin 6 → Bool) → ℝ := fun i j ω ↦
      (rademacherEuclideanVec (Fin 6) ω i + rademacherEuclideanVec (Fin 6) ω j) / 2
    let O₁ : StochasticOracle 1 1 (Fin 6 → Bool) :=
      { valObj := fun _ _ ↦ 0, valCon := fun i z ω ↦ P₁.con i z + ψ 4 5 ω
        gradObj := fun z ω ↦ ∇ P₁.obj z + EuclideanSpace.single 0 (ψ 0 1 ω)
        gradCon := fun i z ω ↦ ∇ (P₁.con i) z + EuclideanSpace.single 0 (ψ 2 3 ω) }
    let μ₁ := rademacherProductMeasure (Fin 6); let μn := batchMeasure μ₁ 1
    have hrad := isSubgaussianVec_rademacherEuclideanVec (Fin 6)
    have hpsi : ∀ i j, HasSubgaussianMGF (ψ i j) 1 μ₁ ∧ ∫ ω, ψ i j ω ∂μ₁ = 0 := fun i j ↦ by
      have hi := hrad.hasSubgaussianMGF_coord_euclideanSpace i
      have hj := hrad.hasSubgaussianMGF_coord_euclideanSpace j
      have hm : ∫ ω, ψ i j ω ∂μ₁ = 0 := by
        simp only [ψ, div_eq_mul_inv]; rw [integral_mul_const, integral_add hi.integrable
          hj.integrable, hi.integral_eq_zero, hj.integral_eq_zero, add_zero, zero_mul]
      exact ⟨hasSubgaussianMGF_of_abs_le_one_of_integral_eq_zero
        (Measurable.of_discrete).aemeasurable (ae_of_all _ fun ω ↦ by
          simp only [ψ, rademacherEuclideanVec_apply]
          cases ω i <;> cases ω j <;> norm_num) hm, hm⟩
    have hvec : ∀ i j,
        IsSubgaussianVec (fun ω ↦ EuclideanSpace.single (0 : Fin 1) (ψ i j ω)) 1 μ₁ :=
      fun i j ↦ isSubgaussianVec_iff.mpr fun u ↦ by
        rw [show (fun ω ↦ ⟪u, EuclideanSpace.single (0 : Fin 1) (ψ i j ω)⟫_ℝ) =
          fun ω ↦ u 0 * ψ i j ω from funext fun ω ↦ by
            simp [EuclideanSpace.inner_single_right]; ring]
        exact ((hpsi i j).1.const_mul (u 0)).mono
          (NNReal.coe_le_coe.mp (by change (u 0) ^ 2 * 1 ≤ ‖u‖ ^ 2 * 1; rw [euclid1_norm_sq_eq]))
    have hmean_s : ∀ i j (v : EuclideanSpace ℝ (Fin 1)),
        ∫ ω, v + EuclideanSpace.single (0 : Fin 1) (ψ i j ω) ∂μ₁ = v := fun i j v ↦ by
      have h0 := integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _ Integrable.of_finite
        fun u ↦ ((hvec i j).hasSubgaussianMGF_inner u).integral_eq_zero
      rw [integral_add (integrable_const _) Integrable.of_finite, integral_const, probReal_univ,
        one_smul, h0, add_zero]
    have hiff : ∀ i j ω, |ψ i j ω| ≤ √(Real.log (1 / (1 / 2 : ℝ))) ↔ ω i ≠ ω j := fun i j ω ↦ by
      simp only [ψ, rademacherEuclideanVec_apply]
      cases ω i <;> cases ω j <;> simp <;> linarith [real_log_lt_one zero_lt_two le_rfl]
    have hmeas : ∀ S : Finset (Fin 6 → Bool),
        μn.real {ω : Fin 1 → (Fin 6 → Bool) | ω 0 ∈ (S : Set (Fin 6 → Bool))} =
          (S.card : ℝ) * (1 / 2 : ℝ) ^ 6 := fun S ↦ by
      rw [Measure.real, show {ω : Fin 1 → (Fin 6 → Bool) | ω 0 ∈ (S : Set (Fin 6 → Bool))} =
          (fun ω ↦ ω 0) ⁻¹' (S : Set (Fin 6 → Bool)) from rfl,
        (measurePreserving_eval_batchMeasure μ₁ 1 0).measure_preimage
          S.measurableSet.nullMeasurableSet, ← Measure.real, rademacherProductMeasure_real_finset]
    have hpair : ∀ i j : Fin 6,
        (Finset.univ.filter (fun ξ : Fin 6 → Bool ↦ ξ i ≠ ξ j)).card = 32 →
        μn.real {ω | |ψ i j (ω 0)| ≤ √(Real.log (1 / (1 / 2 : ℝ)))} = 1 - (1 / 2 : ℝ) :=
      fun i j hc ↦ by
        rw [show {ω : Fin 1 → (Fin 6 → Bool) | |ψ i j (ω 0)| ≤ √(Real.log (1 / (1 / 2 : ℝ)))} =
            {ω | ω 0 ∈ (Finset.univ.filter (fun ξ : Fin 6 → Bool ↦ ξ i ≠ ξ j) :
              Set (Fin 6 → Bool))} from Set.ext fun ω ↦ by simpa using hiff i j (ω 0), hmeas, hc]
        norm_num
    have hval : ∀ ω : Fin 1 → (Fin 6 → Bool),
        ‖batchAvgVec (O₁.gradObj 0) 1 ω - ∇ P₁.obj 0‖ = |ψ 0 1 (ω 0)| ∧
        ‖batchAvgVec (O₁.gradCon 0 0) 1 ω - ∇ (P₁.con 0) 0‖ = |ψ 2 3 (ω 0)| ∧
        |(-batchAvgScalar (O₁.valCon 0 0) 1 ω) - (-P₁.con 0 0)| = |ψ 4 5 (ω 0)| := fun ω ↦ by
      simp only [O₁, batchAvgVec_apply, batchAvgScalar_apply, Fin.sum_univ_one, Nat.cast_one,
        inv_one, one_smul, one_mul, add_sub_cancel_left, euclid1_single_zero_norm]
      refine ⟨trivial, trivial, ?_⟩
      rw [show -(P₁.con 0 0 + ψ 4 5 (ω 0)) - -P₁.con 0 0 = -ψ 4 5 (ω 0) by ring, abs_neg]
    let T₃ := Finset.univ.filter (fun ξ : Fin 6 → Bool ↦ ξ 0 ≠ ξ 1 ∧ ξ 2 ≠ ξ 3 ∧ ξ 4 ≠ ξ 5)
    refine ⟨P₁, O₁, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.2, hb.2.2.2.1,
      by simpa [O₁] using hvec 0 1, hmean_s 0 1 _, by simpa [O₁] using hvec 2 3, hmean_s 2 3 _,
      by simpa [O₁] using (hpsi 4 5).1, by
        change ∫ ω, P₁.con 0 0 + ψ 4 5 ω ∂μ₁ = P₁.con 0 0
        rw [integral_add (integrable_const _) (hpsi 4 5).1.integrable, integral_const,
          probReal_univ, smul_eq_mul, one_mul, (hpsi 4 5).2, add_zero],
      by simp_rw [fun ω ↦ (hval ω).1]; exact hpair 0 1 (by decide),
      by simp_rw [fun ω ↦ (hval ω).2.1]; exact hpair 2 3 (by decide),
      by simp_rw [fun ω ↦ (hval ω).2.2]; exact hpair 4 5 (by decide), ?_, by norm_num⟩
    rw [show {ω : Fin 1 → (Fin 6 → Bool) |
        ‖batchAvgVec (O₁.gradObj 0) 1 ω - ∇ P₁.obj 0‖ ≤ √(Real.log (1 / (1 / 2 : ℝ))) ∧
        ‖batchAvgVec (O₁.gradCon 0 0) 1 ω - ∇ (P₁.con 0) 0‖ ≤ √(Real.log (1 / (1 / 2 : ℝ))) ∧
        |(-batchAvgScalar (O₁.valCon 0 0) 1 ω) - (-P₁.con 0 0)| ≤
          √(Real.log (1 / (1 / 2 : ℝ)))} = {ω | ω 0 ∈ (T₃ : Set (Fin 6 → Bool))} from
      Set.ext fun ω ↦ by
        simp only [(hval ω).1, (hval ω).2.1, (hval ω).2.2, hiff, Set.mem_ofPred_eq,
          Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, T₃],
      hmeas T₃, show T₃.card = 8 by decide]; norm_num

/-- **Erratum 3 (`ExtendedLogBarriers.tex` Theorem 1 `thm:safety`, L416–420 vs. L415 and L426)**:
per-step `δ = 1 / 4` without the `m T` union bound yields `9 / 16 < 1 - δ` for `T = 2`. -/
theorem erratum3_thm_safety_union_bound :
    ∃ (P : BarrierProgram 1 1) (x g : ℕ → (Fin 4 → Bool) → EuclideanSpace ℝ (Fin 1))
      (alphaLow thetaHat : ℕ → (Fin 4 → Bool) → Fin 1 → ℝ),
      let μ := rademacherProductMeasure (Fin 4); let η : ℝ := 1 / 10; let M₀ : ℝ := 1 / 10
      let M : Fin 1 → ℝ := fun _ ↦ 1 / 8; let δ : ℝ := 1 / 4
      P.HasBoundedDiameter 8 ∧ P.HasSafeStart 0 1 ∧ P.IsConvex ∧
      P.HasLipSmoothOn P.feasibleSet 1 M₀ (fun _ ↦ 1 / 2) M ∧
      P.HasExtendedMFCQ 1 (1 / 2) (1 / 32) ∧ (∀ ω, x 0 ω ∈ P.strictFeasibleSet) ∧
      (∀ t < 2, ∀ ω, x (t + 1) ω =
        x t ω - adaptiveGamma η M₀ M (alphaLow t ω) (thetaHat t ω) (g t ω) • g t ω) ∧
      (∀ t < 2, ∀ ω, x t ω ∈ P.strictFeasibleSet → g t ω = P.logBarrierGrad η (x t ω)) ∧
      (∀ t < 2, ∀ ω i, |dirProj (∇ (P.con i) (x t ω)) (g t ω)| ≤ thetaHat t ω i) ∧
      (∀ t < 2, ∀ i, μ.real {ω | -P.con i (x t ω) < alphaLow t ω i} ≤ δ) ∧
      μ.real {ω | ∀ t ≤ 2, x t ω ∈ P.feasibleSet} ≤ 9 / 16 ∧ (9 / 16 : ℝ) < 1 - δ := by
  classical
  let P : BarrierProgram 1 1 := ⟨fun x ↦ -x 0, fun _ x ↦ (x 0) ^ 2 / 16 - 1⟩
  let η : ℝ := 1 / 10; let M₀ : ℝ := 1 / 10; let M : Fin 1 → ℝ := fun _ ↦ 1 / 8
  have hobj : ∀ x, P.obj x = -1 * x 0 := fun x ↦ by simp [P]
  have hcon : ∀ x, P.con 0 x = (1 / 16 : ℝ) * (x 0) ^ 2 - 1 := fun x ↦ by simp [P]; ring
  have hp := fin1_poly_props P (1 / 16) 1 4 (1 / 32) 0 (-1) 1 M₀ (by norm_num) one_pos
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num)
    (by norm_num) (fun _ ↦ by simp [P]) hcon
  have hfeas :=
    fin1_quad_mem_feasibleSet P (1 / 16) 1 4 (by norm_num) (by norm_num) (by norm_num) hcon
  let bad0 : (Fin 4 → Bool) → Bool := fun ω ↦ decide (ω 0 = false ∧ ω 1 = false)
  let bad1 : (Fin 4 → Bool) → Bool := fun ω ↦ decide (ω 2 = false ∧ ω 3 = false)
  let x₀ : (Fin 4 → Bool) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let g₀ := fun ω ↦ P.logBarrierGrad η (x₀ ω)
  let α₀ : (Fin 4 → Bool) → Fin 1 → ℝ := fun ω _ ↦ if bad0 ω then 20 else -P.con 0 (x₀ ω)
  let θ₀ : (Fin 4 → Bool) → Fin 1 → ℝ := fun ω i ↦ |dirProj (∇ (P.con i) (x₀ ω)) (g₀ ω)|
  let x₁ := fun ω ↦ x₀ ω - adaptiveGamma η M₀ M (α₀ ω) (θ₀ ω) (g₀ ω) • g₀ ω
  let g₁ := fun ω ↦ if x₁ ω ∈ P.strictFeasibleSet then P.logBarrierGrad η (x₁ ω) else 0
  let α₁ : (Fin 4 → Bool) → Fin 1 → ℝ := fun ω _ ↦ if bad1 ω then 20 else -P.con 0 (x₁ ω)
  let θ₁ : (Fin 4 → Bool) → Fin 1 → ℝ := fun ω i ↦ |dirProj (∇ (P.con i) (x₁ ω)) (g₁ ω)|
  let x₂ := fun ω ↦ x₁ ω - adaptiveGamma η M₀ M (α₁ ω) (θ₁ ω) (g₁ ω) • g₁ ω
  let x : ℕ → (Fin 4 → Bool) → EuclideanSpace ℝ (Fin 1) | 0 => x₀ | 1 => x₁ | _ => x₂
  let g : ℕ → (Fin 4 → Bool) → EuclideanSpace ℝ (Fin 1) | 0 => g₀ | _ => g₁
  let alphaLow : ℕ → (Fin 4 → Bool) → Fin 1 → ℝ | 0 => α₀ | _ => α₁
  let thetaHat : ℕ → (Fin 4 → Bool) → Fin 1 → ℝ | 0 => θ₀ | _ => θ₁
  have hc0 : ∇ (P.con 0) (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
    rw [grad_quad_con P (1 / 16) 1 hcon 0, smul_zero]
  have hg0_eq : ∀ ω, g₀ ω = EuclideanSpace.single 0 (-1) := fun ω ↦ by
    simp [g₀, x₀, BarrierProgram.logBarrierGrad_apply, grad_linear_obj P (-1) hobj 0, hc0]
  have hg0_ne : ∀ ω, g₀ ω ≠ 0 :=
    fun ω h0 ↦ by simpa [hg0_eq ω] using congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h0
  have hg0_norm : ∀ ω, ‖g₀ ω‖ = 1 := fun ω ↦ by rw [hg0_eq ω, euclid1_single_zero_norm]; norm_num
  have hθ0_eq : ∀ ω, θ₀ ω = fun _ ↦ 0 := fun ω ↦ by
    ext i; obtain rfl := Fin.eq_zero i
    change |dirProj (∇ (P.con 0) (x₀ ω)) (g₀ ω)| = 0
    simp only [x₀]; rw [hc0, dirProj_zero_left, abs_zero]
  have hγ0_val : ∀ (ω : Fin 4 → Bool) (a : ℝ), 0 < a →
      adaptiveGamma η M₀ M (fun _ ↦ a) (fun _ ↦ 0) (g₀ ω) =
        min (a / Real.sqrt (a * (1 / 8))) ((1 / 10 : ℝ) + 1 / (8 * a))⁻¹ := fun ω a ha ↦ by
    rw [adaptiveGamma_eq_min (fun _ ↦ ha) (hg0_ne ω), localSmoothConst_apply, hg0_norm ω, div_one]
    simp only [η, M₀, M, Finset.univ_unique, Fin.default_eq_zero, Finset.inf'_singleton,
      Finset.sum_singleton, stepSafetyBound_apply, abs_zero, mul_zero, zero_add]
    rw [show (1 / 10 : ℝ) + 10 * (1 / 10) * (1 / 8 / a) + 8 * (1 / 10) * (0 ^ 2 / a ^ 2) =
      1 / 10 + 1 / (8 * a) by ring]
  have hx1_coord : ∀ ω, x 1 ω =
      EuclideanSpace.single 0 (adaptiveGamma η M₀ M (α₀ ω) (θ₀ ω) (g₀ ω)) := fun ω ↦ by
    change x₀ ω - _ • g₀ ω = _
    rw [hg0_eq ω]; ext i; obtain rfl := Fin.eq_zero i; simp [x₀]
  have hx1_good : ∀ ω, bad0 ω = false →
      x 1 ω = EuclideanSpace.single 0 (Real.sqrt 8) ∧ x 1 ω ∈ P.strictFeasibleSet :=
    fun ω hgood0 ↦ by
      have hα0 : α₀ ω = fun _ ↦ 1 := funext fun _ ↦ by simp [α₀, hgood0, x₀, P]
      have hγ0 : adaptiveGamma η M₀ M (α₀ ω) (θ₀ ω) (g₀ ω) = Real.sqrt 8 := by
        rw [hα0, hθ0_eq ω, hγ0_val ω 1 one_pos, one_mul, show (1 : ℝ) / Real.sqrt (1 / 8) =
          Real.sqrt 8 by rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div_one_div],
          show ((1 / 10 : ℝ) + 1 / (8 * 1))⁻¹ = 40 / 9 by norm_num]
        exact min_eq_left (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
      have hx1_eq : x 1 ω = EuclideanSpace.single 0 (Real.sqrt 8) := by rw [hx1_coord ω, hγ0]
      exact ⟨hx1_eq, fun i ↦ by
        obtain rfl := Fin.eq_zero i; rw [hx1_eq]; change (Real.sqrt 8) ^ 2 / 16 - 1 < 0
        rw [Real.sq_sqrt (by norm_num)]; norm_num⟩
  have hx1_unsafe : ∀ ω, bad0 ω = true → ¬ x 1 ω ∈ P.feasibleSet := fun ω hbad hmem ↦ by
    have hα0 : α₀ ω = fun _ ↦ 20 := funext fun _ ↦ by simp [α₀, hbad]
    have hγ0 : adaptiveGamma η M₀ M (α₀ ω) (θ₀ ω) (g₀ ω) = 160 / 17 := by
      rw [hα0, hθ0_eq ω, hγ0_val ω 20 (by norm_num),
        show ((1 / 10 : ℝ) + 1 / (8 * 20))⁻¹ = 160 / 17 by norm_num]
      exact min_eq_right (((by norm_num : (160 / 17 : ℝ) < 20 / 2).trans_le
        (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
          ((Real.sqrt_le_sqrt (by norm_num)).trans_eq (Real.sqrt_sq zero_le_two)))).le)
    have hle := (hfeas (x 1 ω)).mp hmem; rw [hx1_coord ω, hγ0] at hle; norm_num at hle
  have hx2_unsafe : ∀ ω, bad0 ω = false → bad1 ω = true → ¬ x 2 ω ∈ P.feasibleSet := by
    intro ω hgood0 hbad1; obtain ⟨hx1_eq, hx1_strict⟩ := hx1_good ω hgood0
    have hx1_con : -P.con 0 (x₁ ω) = 1 / 2 := by
      change -P.con 0 (x 1 ω) = _; rw [hx1_eq]; change -((Real.sqrt 8) ^ 2 / 16 - 1) = _
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    have hx1_grad : ∇ (P.con 0) (x₁ ω) = EuclideanSpace.single 0 (Real.sqrt 8 / 8) := by
      change ∇ (P.con 0) (x 1 ω) = _; rw [grad_quad_con P (1 / 16) 1 hcon (x 1 ω), hx1_eq]
      ext i; obtain rfl := Fin.eq_zero i; simp; ring
    let c : ℝ := 1 - Real.sqrt 8 / 40
    have h8 : (2 : ℝ) < Real.sqrt 8 ∧ Real.sqrt 8 < 3 :=
      ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
        (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩
    have hc : (9 / 10 : ℝ) < c ∧ c < 1 := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
    have hg1_eq : g₁ ω = EuclideanSpace.single 0 (-c) := by
      dsimp only [g₁]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (show x₁ ω ∈ P.strictFeasibleSet from hx1_strict) h,
        BarrierProgram.logBarrierGrad_apply, grad_linear_obj P (-1) hobj _, Fin.sum_univ_one,
        hx1_con, hx1_grad]; ext i; obtain rfl := Fin.eq_zero i; simp [η, c]; ring
    have hg1_ne : g₁ ω ≠ 0 := fun h0 ↦ absurd
      (congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h0) (by simp [hg1_eq]; linarith)
    have hg1_norm : ‖g₁ ω‖ = c := by
      rw [hg1_eq, euclid1_single_zero_norm, abs_of_neg (by linarith), neg_neg]
    have hθ1_eq : θ₁ ω = fun _ ↦ Real.sqrt 8 / 8 := by
      ext i; obtain rfl := Fin.eq_zero i; change |dirProj (∇ (P.con 0) (x₁ ω)) (g₁ ω)| = _
      have hsc : c⁻¹ • EuclideanSpace.single (0 : Fin 1) (-c) = EuclideanSpace.single 0 (-1) := by
        ext j; obtain rfl := Fin.eq_zero j; simp; field_simp [(by linarith : c ≠ 0)]
      rw [hx1_grad, dirProj_of_ne_zero hg1_ne, hg1_norm, hg1_eq, hsc,
        EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, PiLp.single_apply]
      simp [abs_of_nonneg (by positivity : 0 ≤ Real.sqrt 8 / 8)]
    have hα1 : α₁ ω = fun _ ↦ 20 := funext fun _ ↦ by simp [α₁, hbad1]
    have hγ1 : (7 : ℝ) < adaptiveGamma η M₀ M (α₁ ω) (θ₁ ω) (g₁ ω) := by
      rw [adaptiveGamma_eq_min (fun _ ↦ by simp [hα1]) hg1_ne]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.inf'_singleton]
      refine lt_min ?_ ?_
      · rw [hα1, hθ1_eq, hg1_norm, stepSafetyBound_apply]; dsimp only [M]
        have hden : 0 < 2 * |Real.sqrt 8 / 8| + Real.sqrt (20 * (1 / 8 : ℝ)) := by
          have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 20 * (1 / 8)); positivity
        have hsqrt : Real.sqrt (20 * (1 / 8 : ℝ)) ≤ 2 :=
          (Real.sqrt_le_sqrt (by norm_num)).trans_eq (Real.sqrt_sq zero_le_two)
        exact ((by norm_num : (7 : ℝ) < 20 / (11 / 4)).trans_le (div_le_div_of_nonneg_left
          (by norm_num) hden (by rw [abs_of_nonneg (by positivity)]; linarith))).trans_le
          (le_div_self (by positivity) (by linarith) hc.2.le)
      · rw [localSmoothConst_apply, hα1, hθ1_eq]; simp only [η, M₀, M, Fin.sum_univ_one]
        rw [show (Real.sqrt 8 / 8) ^ 2 = 1 / 8 by
          rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num]
        norm_num
    have hx2_gt : (4 : ℝ) < x 2 ω 0 := by
      change (x₁ ω - adaptiveGamma η M₀ M (α₁ ω) (θ₁ ω) (g₁ ω) • g₁ ω) 0 > 4
      have hx1' : x₁ ω = EuclideanSpace.single 0 (Real.sqrt 8) := hx1_eq
      rw [hg1_eq] at hγ1; rw [PiLp.sub_apply, hx1', hg1_eq, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply, PiLp.single_apply]
      simp only [Fin.isValue, ↓reduceIte, mul_neg, sub_neg_eq_add]; nlinarith
    intro hmem; linarith [(abs_le.mp ((hfeas (x 2 ω)).mp hmem)).2]
  let goodSet := Finset.univ.filter (fun ω : Fin 4 → Bool ↦ bad0 ω = false ∧ bad1 ω = false)
  have hsub_good : {ω : Fin 4 → Bool | ∀ t ≤ 2, x t ω ∈ P.feasibleSet} ⊆
      (goodSet : Set (Fin 4 → Bool)) := fun ω hω ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, goodSet]
    have hb0 : bad0 ω = false := by
      by_contra h0; exact hx1_unsafe ω (Bool.eq_true_of_not_eq_false h0) (hω 1 (by omega))
    exact ⟨hb0, by
      by_contra h1; exact hx2_unsafe ω hb0 (Bool.eq_true_of_not_eq_false h1) (hω 2 (by omega))⟩
  have hbad_le : ∀ (b : (Fin 4 → Bool) → Bool) (y : (Fin 4 → Bool) → EuclideanSpace ℝ (Fin 1)),
      (Finset.univ.filter (fun ω ↦ b ω = true)).card = 4 →
      (rademacherProductMeasure (Fin 4)).real
        {ω | -P.con 0 (y ω) < if b ω then 20 else -P.con 0 (y ω)} ≤ 1 / 4 := fun b y hc ↦ by
    refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans
      (by rw [rademacherProductMeasure_real_finset, hc]; norm_num)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hnb; simp [Bool.eq_false_iff.mpr hnb] at hω
  refine ⟨P, x, g, alphaLow, thetaHat, by norm_num only at *; exact hp.1, hp.2.1,
    fin1_poly_isConvex P (1 / 16) 1 0 (-1) (by norm_num) le_rfl (fun _ ↦ by simp [P]) hcon,
    by norm_num only at *; exact hp.2.2.2, hp.2.2.1, fun _ ↦ hp.2.1.mem_strictFeasibleSet,
    fun t _ ω ↦ by rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> rfl,
    fun t _ ω hmem ↦ by
      rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · rfl
      · exact ite_eq_left_iff.mpr fun h ↦ absurd hmem h,
    fun t _ ω i ↦ by rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> exact le_rfl,
    fun t _ i ↦ by
      obtain rfl := Fin.eq_zero i; rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · exact hbad_le bad0 x₀ (by decide)
      · exact hbad_le bad1 x₁ (by decide),
    (measureReal_mono hsub_good (measure_ne_top _ _)).trans (by
      rw [rademacherProductMeasure_real_finset goodSet, show goodSet.card = 9 by decide]
      norm_num), by norm_num⟩

/-- **Erratum 4 (`ExtendedLogBarriers.tex` `Appendix:5` L1737 vs. `eq:C` L439–440)**:
extraneous `η` factor in `C_appendix` yields `adaptiveGamma = 1 / 162 < 2 / 117 = η * C_appendix`
for `η = 8`. -/
theorem erratum4_appendix5_extraneous_eta :
    ∃ (P : BarrierProgram 1 1) (x g : EuclideanSpace ℝ (Fin 1)),
      let c : ℝ := 1 / 8; let η : ℝ := 8; let K : ℝ := 2; let M₀ : ℝ := 2; let Mmax : ℝ := 2
      let M : Fin 1 → ℝ := fun _ ↦ Mmax; let alphaLow : Fin 1 → ℝ := fun _ ↦ 1
      let thetaHat : Fin 1 → ℝ := fun _ ↦ 0
      let C_appendix : ℝ := (c * η / (2 * K ^ 2 * (1 + (1 : ℝ) / c))) *
        min (4 + 5 * Mmax * c * η / K ^ 2)⁻¹ (1 + Real.sqrt (Mmax * c * η / (4 * K ^ 2)))⁻¹
      P.HasBoundedDiameter 2 ∧ P.HasSafeStart 0 1 ∧ P.IsConvex ∧ P.HasExtendedMFCQ 1 (1 / 2) 1 ∧
      P.HasLipSmoothOn P.feasibleSet 1 M₀ (fun _ ↦ 2) M ∧
      x ∈ P.strictFeasibleSet ∧ c * η ≤ -P.con 0 x ∧ g = P.logBarrierGrad η x ∧
      gammaLowerConst 1 c K Mmax η * η ≤ adaptiveGamma η M₀ M alphaLow thetaHat g ∧
      adaptiveGamma η M₀ M alphaLow thetaHat g = 1 / 162 ∧
      η * C_appendix = 2 / 117 ∧ adaptiveGamma η M₀ M alphaLow thetaHat g < η * C_appendix := by
  let P : BarrierProgram 1 1 := ⟨fun x ↦ x 0, fun _ x ↦ (x 0) ^ 2 - 1⟩
  have hobj : ∀ z, P.obj z = 1 * z 0 := fun z ↦ by simp [P]
  have hb := fin1_unit_linear_props P 1 1 2 one_pos two_pos (by norm_num) hobj (fun _ ↦ rfl)
  let x : EuclideanSpace ℝ (Fin 1) := 0; let g : EuclideanSpace ℝ (Fin 1) := P.logBarrierGrad 8 x
  have hg_eq : g = EuclideanSpace.single 0 1 :=
    fin1_unit_logBarrierGrad_zero P 1 8 hobj (fun _ ↦ rfl)
  have hg_ne : g ≠ 0 := fun h0 ↦ absurd
    (congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h0) (by simp [hg_eq])
  have hg_norm : ‖g‖ = 1 := by rw [hg_eq, euclid1_single_zero_norm]; norm_num
  have hgamma : adaptiveGamma 8 2 (fun _ : Fin 1 ↦ 2) (fun _ : Fin 1 ↦ 1)
      (fun _ : Fin 1 ↦ 0) g = 1 / 162 := by
    rw [adaptiveGamma_eq_min (m := 1) (fun _ ↦ one_pos) hg_ne]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.inf'_singleton]
    rw [localSmoothConst_apply, stepSafetyBound_apply, hg_norm, div_one,
      show ((2 : ℝ) + 10 * 8 * ∑ i : Fin 1, (2 : ℝ) / 1 +
        8 * 8 * ∑ i : Fin 1, (0 : ℝ) ^ 2 / 1 ^ 2)⁻¹ = 1 / 162 by norm_num, min_eq_right (by
      simp only [abs_zero, mul_zero, zero_add]
      exact (by norm_num : (1 / 162 : ℝ) ≤ 1 / 2).trans (div_le_div_of_nonneg_left zero_le_one
        (Real.sqrt_pos.mpr (by norm_num))
        ((Real.sqrt_le_sqrt (by norm_num)).trans_eq (Real.sqrt_sq zero_le_two))))]
  have hC_app : (8 : ℝ) * (((1 / 8 : ℝ) * 8 / (2 * 2 ^ 2 * (1 + (1 : ℝ) / (1 / 8)))) *
      min (4 + 5 * 2 * (1 / 8) * 8 / 2 ^ 2)⁻¹
        (1 + Real.sqrt (2 * (1 / 8) * 8 / (4 * 2 ^ 2)))⁻¹) = 2 / 117 := by
    have hlt : Real.sqrt (2 * (1 / 8 : ℝ) * 8 / (4 * 2 ^ 2)) < 1 :=
      (Real.sqrt_lt' one_pos).mpr (by norm_num)
    rw [show (4 + 5 * 2 * (1 / 8 : ℝ) * 8 / 2 ^ 2 : ℝ) = 13 / 2 by norm_num,
      min_eq_left (inv_anti₀ (by positivity) (by linarith))]; norm_num
  exact ⟨P, x, g, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2, hb.2.1.mem_strictFeasibleSet,
    by simp [x, P], rfl, adaptiveGamma_ge_gammaLowerConst_mul (d := 1) (m := 1) (η := 8)
      (c := 1 / 8) (K := 2) (M₀ := 2) (Mmax := 2) (M := fun _ ↦ 2) (alphaLow := fun _ ↦ 1)
      (thetaHat := fun _ ↦ 0) (g := g) (by norm_num) (by norm_num) two_pos two_pos le_rfl
      (fun _ ↦ two_pos) (fun _ ↦ le_rfl) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (by rw [hg_norm]; norm_num), hgamma, hC_app, by rw [hgamma, hC_app]; norm_num⟩

/-- **Erratum 5 (`ExtendedLogBarriers.tex` `thm:convex`, L785, L796, L828–830 vs. L722)**:
dropping factor `2` in `(2 * γ_t * ⟨Δ_t, x_{t+1} - x*_η⟩) / (2 * ∑ γ_t)`, L828 `/ 2`, and L830 `2`
in `T ≥ ‖x_0 - x*_η‖² / (2 C η²)`. -/
theorem erratum5_thm_convex_factor_two :
    (∃ (P : BarrierProgram 1 1) (x g : ℕ → EuclideanSpace ℝ (Fin 1)) (γ : ℕ → ℝ)
      (xEta : EuclideanSpace ℝ (Fin 1)),
      let η : ℝ := 1 / 100; let Δ₀ : EuclideanSpace ℝ (Fin 1) := g 0 - P.logBarrierGrad η (x 0)
      P.HasBoundedDiameter 2 ∧ P.HasSafeStart 0 1 ∧ P.IsConvex ∧ P.HasExtendedMFCQ 1 (1 / 2) 1 ∧
      P.HasLipSmoothOn P.feasibleSet 4 1 (fun _ ↦ 2) (fun _ ↦ 2) ∧
      x 0 ∈ P.strictFeasibleSet ∧ x 1 = x 0 - γ 0 • g 0 ∧ 0 < γ 0 ∧
      γ 0 = adaptiveGamma η 1 (fun _ : Fin 1 ↦ 2) (fun _ : Fin 1 ↦ 1)
        (fun _ : Fin 1 ↦ 0) (g 0) ∧
      xEta ∈ P.strictFeasibleSet ∧ IsMinOn (P.logBarrier η) P.strictFeasibleSet xEta ∧
      ‖x 0 - xEta‖ ^ 2 / (2 * ∑ t ∈ Finset.range 1, γ t) + (1 / 2 : ℝ) * (-⟪Δ₀, x 1 - xEta⟫_ℝ) <
        P.logBarrier η (weightedAvgIterate γ (fun t ↦ x (t + 1)) 1) - P.logBarrier η xEta ∧
      ‖x 0 - xEta‖ ^ 2 / (2 * ∑ t ∈ Finset.range 1, γ t) + (1 / 2 : ℝ) * ⟪Δ₀, x 1 - xEta⟫_ℝ <
        P.logBarrier η (weightedAvgIterate γ (fun t ↦ x (t + 1)) 1) - P.logBarrier η xEta) ∧
    (∃ (P' : BarrierProgram 1 1) (x' g' : ℕ → EuclideanSpace ℝ (Fin 1)) (γ' : ℕ → ℝ)
      (xEta' : EuclideanSpace ℝ (Fin 1)),
      let η' : ℝ := 1 / 1000; let R : ℝ := 2; let T' : ℕ := 1000000; let C' : ℝ := 1 / 10
      let Δ' : EuclideanSpace ℝ (Fin 1) := g' 0 - P'.logBarrierGrad η' (x' 0)
      P'.HasBoundedDiameter R ∧ P'.HasSafeStart 0 1 ∧ P'.IsConvex ∧
      P'.HasExtendedMFCQ 1 (1 / 2) 1 ∧
      P'.HasLipSmoothOn P'.feasibleSet 1 1 (fun _ ↦ 2) (fun _ ↦ 2) ∧
      (∀ t ≤ T', x' t ∈ P'.strictFeasibleSet) ∧
      (∀ t < T', x' (t + 1) = x' t - γ' t • g' t ∧ C' * η' ≤ γ' t) ∧
      xEta' ∈ P'.strictFeasibleSet ∧ IsMinOn (P'.logBarrier η') P'.strictFeasibleSet xEta' ∧
      ‖x' 0 - xEta'‖ ^ 2 / ((T' : ℝ) * C' * η') + (‖Δ'‖ * R) / 2 <
        P'.logBarrier η' (weightedAvgIterate γ' (fun t ↦ x' (t + 1)) T') -
          P'.logBarrier η' xEta') ∧
    (∃ (x₀ xEta₀ : EuclideanSpace ℝ (Fin 1)) (C η₀ : ℝ) (T_bad : ℕ),
      0 < C ∧ 0 < η₀ ∧ 0 < T_bad ∧ ‖x₀ - xEta₀‖ ^ 2 / (2 * C * η₀ ^ 2) ≤ (T_bad : ℝ) ∧
      η₀ < ‖x₀ - xEta₀‖ ^ 2 / ((T_bad : ℝ) * C * η₀) + η₀ / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · let P : BarrierProgram 1 1 := ⟨fun x ↦ 4 * x 0, fun _ x ↦ (x 0) ^ 2 - 1⟩
    let η : ℝ := 1 / 100; have hobj : ∀ z, P.obj z = 4 * z 0 := fun _ ↦ rfl
    have hb :=
      fin1_unit_linear_props P 4 4 1 (by norm_num) one_pos (by norm_num) hobj (fun _ ↦ rfl)
    obtain ⟨xEta, hxEta_mem, hxEta_min⟩ :=
      fin1_unit_min_logBarrier P 4 η (by norm_num) hobj (fun _ ↦ rfl)
    let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let g : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let γ : ℕ → ℝ := fun _ ↦ adaptiveGamma η 1 (fun _ : Fin 1 ↦ 2) (fun _ ↦ 1)
      (fun _ ↦ 0) (0 : EuclideanSpace ℝ (Fin 1))
    have hγ0 : γ 0 = 5 / 6 := by
      dsimp only [γ]; rw [adaptiveGamma_eq_inv_of_zero (fun _ ↦ one_pos), localSmoothConst_apply]
      simp [η]; norm_num
    have hBxEta_lt : P.logBarrier η xEta < -358 / 100 := by
      linarith [fin1_unit_neg910_logBarrier_lt P 4 η (by norm_num) hobj (fun _ ↦ rfl) hxEta_min]
    have hsq : (xEta 0) ^ 2 < 1 := by linarith [hxEta_mem 0]
    have habs : -1 < xEta 0 ∧ xEta 0 < 1 := ⟨by nlinarith, by nlinarith⟩
    have hfirst : ‖x 0 - xEta‖ ^ 2 / (2 * ∑ t ∈ Finset.range 1, γ t) < 3 / 5 := by
      have hn : ‖x 0 - xEta‖ ^ 2 < 1 := by
        rw [show x 0 - xEta = -xEta by simp [x], norm_neg, euclid1_norm_sq_eq]; exact hsq
      rw [Finset.sum_range_one, hγ0, div_lt_iff₀ (by norm_num)]; linarith
    have hinner : ⟪g 0 - P.logBarrierGrad η (x 0), x 1 - xEta⟫_ℝ = 4 * xEta 0 := by
      rw [show x 0 = 0 from rfl, show g 0 = 0 from rfl, zero_sub,
        fin1_unit_logBarrierGrad_zero P 4 η hobj (fun _ ↦ rfl),
        show x 1 - xEta = -xEta by simp [x], inner_neg_left, inner_neg_right, neg_neg,
        EuclideanSpace.inner_single_left]; simp
    have hgap : (358 / 100 : ℝ) <
        P.logBarrier η (weightedAvgIterate γ (fun t ↦ x (t + 1)) 1) - P.logBarrier η xEta := by
      rw [show weightedAvgIterate γ (fun t ↦ x (t + 1)) 1 = 0 by
          simp [weightedAvgIterate_apply, x],
        show P.logBarrier η 0 = 0 by simp [BarrierProgram.logBarrier_apply, P, Real.log_one]]
      linarith
    exact ⟨P, x, g, γ, xEta, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2,
      hb.2.1.mem_strictFeasibleSet, by simp [x, g], by rw [hγ0]; norm_num, rfl,
      hxEta_mem, hxEta_min, by rw [hinner]; linarith, by rw [hinner]; linarith⟩
  · let P' : BarrierProgram 1 1 := ⟨fun x ↦ (1 / 2 : ℝ) * x 0, fun _ x ↦ (x 0) ^ 2 - 1⟩
    let η' : ℝ := 1 / 1000; let R : ℝ := 2; let T' : ℕ := 1000000; let C' : ℝ := 1 / 10
    have hobj : ∀ z, P'.obj z = (1 / 2 : ℝ) * z 0 := fun _ ↦ rfl
    have hb :=
      fin1_unit_linear_props P' (1 / 2) 1 1 one_pos one_pos (by norm_num) hobj (fun _ ↦ rfl)
    obtain ⟨xEta', hxEta'_mem, hxEta'_min⟩ :=
      fin1_unit_min_logBarrier P' (1 / 2) η' (by norm_num) hobj (fun _ ↦ rfl)
    let x₀' : EuclideanSpace ℝ (Fin 1) := (9 / 10 : ℝ) • EuclideanSpace.single 0 1
    let x' : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ x₀'
    let g' : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let γ' : ℕ → ℝ := fun _ ↦ adaptiveGamma η' 1 (fun _ : Fin 1 ↦ 2)
      (fun _ : Fin 1 ↦ 19 / 100) (fun _ : Fin 1 ↦ 0) (0 : EuclideanSpace ℝ (Fin 1))
    have hγ' : ∀ t, γ' t = 19 / 21 := fun _ ↦ by
      dsimp only [γ']; rw [adaptiveGamma_eq_inv_of_zero (fun _ ↦ by norm_num),
        localSmoothConst_apply]; simp [η']; norm_num
    have hx₀'_mem : x₀' ∈ P'.strictFeasibleSet :=
      fin1_unit_strict_of_sq_lt (fun _ ↦ rfl) (by norm_num)
    have havg' : weightedAvgIterate γ' (fun t ↦ x' (t + 1)) T' = x₀' := by
      rw [show γ' = fun _ ↦ 19 / 21 from funext hγ']
      exact weightedAvgIterate_const (19 / 21) (by norm_num) x₀' (by dsimp [T']; positivity)
    have hgap' : (9 / 10 : ℝ) ≤ P'.logBarrier η' x₀' - P'.logBarrier η' xEta' := by
      let zM : EuclideanSpace ℝ (Fin 1) := (-9 / 10 : ℝ) • EuclideanSpace.single 0 1
      have hd : P'.logBarrier η' x₀' - P'.logBarrier η' zM = 9 / 10 := by
        simp only [BarrierProgram.logBarrier_apply, Fin.sum_univ_one, P', x₀', zM]; norm_num
      have hm : P'.logBarrier η' xEta' ≤ P'.logBarrier η' zM :=
        hxEta'_min (fin1_unit_strict_of_sq_lt (fun _ ↦ rfl) (by norm_num))
      linarith
    have hnorm_le : ‖x' 0 - xEta'‖ ^ 2 ≤ 4 := by
      have hd := hb.1.2 (x' 0) (P'.strictFeasibleSet_subset_feasibleSet hx₀'_mem)
        xEta' (P'.strictFeasibleSet_subset_feasibleSet hxEta'_mem)
      nlinarith [norm_nonneg (x' 0 - xEta')]
    have hΔ' : ‖g' 0 - P'.logBarrierGrad η' (x' 0)‖ = 1 / 2 + 9 / 950 := by
      have hgrad0 : ∇ (P'.con 0) (x' 0) = (9 / 5 : ℝ) • EuclideanSpace.single 0 1 := by
        rw [grad_quad_con P' 1 1 (fun _ ↦ by simp [P']) (x' 0)]
        ext i; obtain rfl := Fin.eq_zero i; simp [x', x₀']; norm_num
      rw [show g' 0 = 0 from rfl, zero_sub, norm_neg, BarrierProgram.logBarrierGrad_apply,
        grad_linear_obj P' (1 / 2) hobj (x' 0), Fin.sum_univ_one,
        show -P'.con 0 (x' 0) = 19 / 100 by simp [P', x', x₀']; norm_num, hgrad0, smul_smul,
        smul_smul, show (EuclideanSpace.single 0 (1 / 2) : EuclideanSpace ℝ (Fin 1)) +
          (η' * (19 / 100)⁻¹ * (9 / 5)) • EuclideanSpace.single 0 1 = EuclideanSpace.single 0
          (1 / 2 + 9 / 950) by ext i; obtain rfl := Fin.eq_zero i; simp [η']; norm_num,
        euclid1_single_zero_norm]; norm_num
    have hfail' : ‖x' 0 - xEta'‖ ^ 2 / ((T' : ℝ) * C' * η') + (‖g' 0 - P'.logBarrierGrad η'
        (x' 0)‖ * R) / 2 < P'.logBarrier η' (weightedAvgIterate γ' (fun t ↦ x' (t + 1)) T') -
          P'.logBarrier η' xEta' := by
      rw [havg', hΔ']
      have h1 := div_le_div_of_nonneg_right hnorm_le
        (by positivity : (0 : ℝ) ≤ (T' : ℝ) * C' * η')
      dsimp only [T', C', η', R] at h1 ⊢; linarith
    exact ⟨P', x', g', γ', xEta', hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2,
      fun _ _ ↦ hx₀'_mem, fun t _ ↦ ⟨by simp [x', g'], by
        change C' * η' ≤ γ' t; rw [hγ' t]; norm_num [C', η']⟩, hxEta'_mem, hxEta'_min, hfail'⟩
  · refine ⟨(1 / 2 : ℝ) • EuclideanSpace.single 0 1, 0, 1 / 2, 1 / 4, 4,
      by norm_num, by norm_num, by norm_num, ?_, ?_⟩ <;>
    · rw [sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num), euclid1_single_zero_norm]
      norm_num

/-- **Erratum 6 (`ExtendedLogBarriers.tex` `thm:str-convex` L889 `eq:2`, L905 `eq:3`, L912)**:
missing `1 / 2` in `eq:2`, reversed `-fⁱ ≤ 1` monotonicity in `eq:3`, and missing square in
`T₀ ≥ R² / (C η₀²)`. -/
theorem erratum6_thm_str_convex_eq2_eq3_T0 :
    (∃ (P : BarrierProgram 1 1) (x x' : EuclideanSpace ℝ (Fin 1)),
      P.HasBoundedDiameter 2 ∧ P.HasSafeStart 0 1 ∧ P.IsConvex ∧ P.HasExtendedMFCQ 1 (1 / 2) 1 ∧
      P.HasLipSmoothOn P.feasibleSet 1 1 (fun _ ↦ 2) (fun _ ↦ 2) ∧
      StrongConvexOn Set.univ 1 P.obj ∧ IsMinOn P.obj Set.univ 0 ∧
      StrongConvexOn P.strictFeasibleSet 1 (P.logBarrier (1 / 100)) ∧
      IsMinOn (P.logBarrier (1 / 100)) P.strictFeasibleSet 0 ∧
      x ∈ P.feasibleSet ∧ x' ∈ P.strictFeasibleSet ∧
      (P.obj x - P.obj 0) / 1 < ‖x - 0‖ ^ 2 ∧
      (P.logBarrier (1 / 100) x' - P.logBarrier (1 / 100) 0) / 1 < ‖x' - 0‖ ^ 2) ∧
    (∃ (P₂ : BarrierProgram 1 1) (z xEta₀ xEta₁ : EuclideanSpace ℝ (Fin 1)),
      P₂.HasBoundedDiameter 2 ∧ P₂.HasSafeStart 0 1 ∧ P₂.IsConvex ∧
      P₂.HasExtendedMFCQ 1 (1 / 2) 1 ∧
      P₂.HasLipSmoothOn P₂.feasibleSet 1 1 (fun _ ↦ 2) (fun _ ↦ 2) ∧
      (∀ i, ∀ w ∈ P₂.feasibleSet, -P₂.con i w ≤ 1) ∧ z ∈ P₂.strictFeasibleSet ∧
      xEta₀ ∈ P₂.strictFeasibleSet ∧ IsMinOn (P₂.logBarrier (1 / 2)) P₂.strictFeasibleSet xEta₀ ∧
      xEta₁ ∈ P₂.strictFeasibleSet ∧ IsMinOn (P₂.logBarrier (1 / 4)) P₂.strictFeasibleSet xEta₁ ∧
      P₂.logBarrier (1 / 4) z < P₂.logBarrier (1 / 2) z ∧
      -P₂.logBarrier (1 / 2) xEta₀ < -P₂.logBarrier (1 / 4) xEta₁) ∧
    (∃ (P₃ : BarrierProgram 1 1) (x₀ xEta₃ : EuclideanSpace ℝ (Fin 1)),
      let R : ℝ := 2; let C : ℝ := 1 / 2; let η₀ : ℝ := 1 / 4
      P₃.HasBoundedDiameter R ∧ P₃.HasSafeStart 0 1 ∧ P₃.IsConvex ∧
      P₃.HasExtendedMFCQ 1 (1 / 2) 1 ∧
      P₃.HasLipSmoothOn P₃.feasibleSet 4 1 (fun _ ↦ 2) (fun _ ↦ 2) ∧
      x₀ ∈ P₃.strictFeasibleSet ∧ xEta₃ ∈ P₃.strictFeasibleSet ∧
      IsMinOn (P₃.logBarrier η₀) P₃.strictFeasibleSet xEta₃ ∧
      R ^ 2 / (C * η₀) = 32 ∧ R ^ 2 / (C * η₀ ^ 2) = 128 ∧
      R ^ 2 / (C * η₀) < R ^ 2 / (C * η₀ ^ 2) ∧
      R ^ 2 / (C * η₀) < ‖x₀ - xEta₃‖ ^ 2 / (C * η₀ ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · let P : BarrierProgram 1 1 := ⟨fun x ↦ ‖x‖ ^ 2 / 2, fun _ x ↦ (x 0) ^ 2 - 1⟩
    have hobj : ∀ z, P.obj z = (1 / 2 : ℝ) * (z 0) ^ 2 + 0 * z 0 := fun z ↦ by
      simp [P, euclid1_norm_sq_eq]; ring
    have hcon : ∀ z, P.con 0 z = 1 * (z 0) ^ 2 - 1 := fun z ↦ by simp [P]
    have hp := fin1_poly_props P 1 1 1 1 (1 / 2) 0 1 1 one_pos one_pos one_pos (by norm_num)
      one_pos (by norm_num) one_pos one_pos (by norm_num) (by norm_num) hobj hcon
    have hconv := fin1_poly_isConvex P 1 1 (1 / 2) 0 zero_le_one (by norm_num) hobj hcon
    have hstrong : StrongConvexOn Set.univ 1 P.obj := by
      rw [strongConvexOn_iff_convex, show (fun z : EuclideanSpace ℝ (Fin 1) ↦
        P.obj z - 1 / 2 * ‖z‖ ^ 2) = fun _ ↦ 0 from funext fun z ↦ by simp [P]; ring]
      exact convexOn_const 0 convex_univ
    let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1; let x' := (1 / 2 : ℝ) • x
    exact ⟨P, x, x', by simpa only [mul_one] using hp.1, hp.2.1, hconv, hp.2.2.1,
      by simpa only [mul_one] using hp.2.2.2, hstrong, fun z _ ↦ by
        simp only [Set.mem_ofPred_eq, P, norm_zero, zero_pow two_ne_zero, zero_div]; positivity,
      strongConvexOn_logBarrier_of_strongConvexOn_obj hconv (by norm_num) hstrong, fun z hz ↦ by
        simp only [Set.mem_ofPred_eq, show P.logBarrier (1 / 100) 0 = 0 by
          simp [BarrierProgram.logBarrier_apply, P, Real.log_one]]
        rw [BarrierProgram.logBarrier_apply, Fin.sum_univ_one]
        have := Real.log_nonpos (neg_pos.mpr (hz 0)).le
          (by change -((z 0) ^ 2 - 1) ≤ 1; linarith [sq_nonneg (z 0)])
        have : 0 ≤ P.obj z := by simp only [P]; positivity
        nlinarith,
      (fin1_quad_mem_feasibleSet P 1 1 1 one_pos zero_le_one (by norm_num) hcon x).mpr
        (by simp [x]),
      fin1_unit_strict_of_sq_lt (fun _ ↦ rfl) (by norm_num),
      by simp [P, show ‖x‖ = 1 by rw [euclid1_single_zero_norm]; norm_num]; norm_num, by
        have hx'n : ‖x'‖ = 1 / 2 := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), euclid1_single_zero_norm]; norm_num
        rw [show P.logBarrier (1 / 100) 0 = 0 by
            simp [BarrierProgram.logBarrier_apply, P, Real.log_one],
          sub_zero, div_one, sub_zero, hx'n, BarrierProgram.logBarrier_apply, Fin.sum_univ_one,
          show P.obj x' = 1 / 8 by simp [P, hx'n]; norm_num, show -P.con 0 x' = 3 / 4 by
            change -(((1 / 2 : ℝ) * 1) ^ 2 - 1) = 3 / 4; norm_num,
          show -Real.log (3 / 4 : ℝ) = Real.log (4 / 3 : ℝ) by rw [← Real.log_inv]; norm_num]
        linarith [real_log_lt_one (by norm_num : (0 : ℝ) < 4 / 3) (by norm_num)]⟩
  · let P₂ : BarrierProgram 1 1 := ⟨fun x ↦ x 0, fun _ x ↦ (x 0) ^ 2 - 1⟩
    have hobj : ∀ w, P₂.obj w = 1 * w 0 := fun w ↦ by simp [P₂]
    have hb := fin1_unit_linear_props P₂ 1 1 1 one_pos one_pos (by norm_num) hobj (fun _ ↦ rfl)
    obtain ⟨xEta₀, hxEta₀_mem, hxEta₀_min⟩ :=
      fin1_unit_min_logBarrier P₂ 1 (1 / 2) (by norm_num) hobj (fun _ ↦ rfl)
    obtain ⟨xEta₁, hxEta₁_mem, hxEta₁_min⟩ :=
      fin1_unit_min_logBarrier P₂ 1 (1 / 4) (by norm_num) hobj (fun _ ↦ rfl)
    have hxEta₀_ne0 : xEta₀ ≠ 0 := by
      rintro rfl; let w : EuclideanSpace ℝ (Fin 1) := (-1 / 2 : ℝ) • EuclideanSpace.single 0 1
      have hm : P₂.logBarrier (1 / 2) 0 ≤ P₂.logBarrier (1 / 2) w :=
        hxEta₀_min (fin1_unit_strict_of_sq_lt (fun _ ↦ rfl) (by norm_num : (-1 / 2 : ℝ) ^ 2 < 1))
      rw [show P₂.logBarrier (1 / 2) 0 = 0 by simp [BarrierProgram.logBarrier_apply, P₂],
        BarrierProgram.logBarrier_apply, Fin.sum_univ_one, show P₂.obj w = -1 / 2 by simp [P₂, w],
        show -P₂.con 0 w = 3 / 4 by simp [P₂, w]; norm_num,
        show -Real.log (3 / 4 : ℝ) = Real.log (4 / 3 : ℝ) by rw [← Real.log_inv]; norm_num] at hm
      linarith [real_log_lt_one (by norm_num : (0 : ℝ) < 4 / 3) (by norm_num)]
    exact ⟨P₂, (1 / 2 : ℝ) • EuclideanSpace.single 0 1, xEta₀, xEta₁, hb.1, hb.2.1, hb.2.2.1,
      hb.2.2.2.1, hb.2.2.2.2, fun i w _ ↦ by
        obtain rfl := Fin.eq_zero i; change -((w 0) ^ 2 - 1) ≤ 1; linarith [sq_nonneg (w 0)],
      fin1_unit_strict_of_sq_lt (fun _ ↦ rfl) (by norm_num), hxEta₀_mem, hxEta₀_min, hxEta₁_mem,
      hxEta₁_min, by
        have := neg_pos.mpr (Real.log_neg (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num))
        simp only [BarrierProgram.logBarrier_apply, Fin.sum_univ_one,
          show -P₂.con 0 ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) = 3 / 4 by
            change -(((1 / 2 : ℝ) * 1) ^ 2 - 1) = 3 / 4; norm_num]; linarith,
      neg_lt_neg (by
        have hc : -P₂.con 0 xEta₀ < 1 := by
          have := sq_pos_of_ne_zero fun h0 ↦
            hxEta₀_ne0 (by ext i; obtain rfl := Fin.eq_zero i; exact h0)
          change -((xEta₀ 0) ^ 2 - 1) < 1; linarith
        have := neg_pos.mpr (Real.log_neg (neg_pos.mpr (hxEta₀_mem 0)) hc)
        exact (hxEta₁_min hxEta₀_mem).trans_lt
          (by simp only [BarrierProgram.logBarrier_apply, Fin.sum_univ_one]; linarith))⟩
  · let P₃ : BarrierProgram 1 1 := ⟨fun x ↦ 4 * x 0, fun _ x ↦ (x 0) ^ 2 - 1⟩
    have hobj : ∀ w, P₃.obj w = 4 * w 0 := fun _ ↦ rfl
    have hb :=
      fin1_unit_linear_props P₃ 4 4 1 (by norm_num) one_pos (by norm_num) hobj (fun _ ↦ rfl)
    obtain ⟨xEta₃, hxEta₃_mem, hxEta₃_min⟩ :=
      fin1_unit_min_logBarrier P₃ 4 (1 / 4) (by norm_num) hobj (fun _ ↦ rfl)
    let x₀ : EuclideanSpace ℝ (Fin 1) := (9 / 10 : ℝ) • EuclideanSpace.single 0 1
    have hxEta₃_lt : xEta₃ 0 < -1 / 2 := by
      have hBx :=
        fin1_unit_neg910_logBarrier_lt P₃ 4 (1 / 4) (by norm_num) hobj (fun _ ↦ rfl) hxEta₃_min
      have := neg_nonneg.mpr (Real.log_nonpos (neg_pos.mpr (hxEta₃_mem 0)).le
        (by change -((xEta₃ 0) ^ 2 - 1) ≤ 1; linarith [sq_nonneg (xEta₃ 0)]))
      rw [BarrierProgram.logBarrier_apply, Fin.sum_univ_one] at hBx
      change 4 * xEta₃ 0 + _ < _ at hBx; nlinarith
    have hdist : (1 : ℝ) < ‖x₀ - xEta₃‖ ^ 2 := by
      rw [euclid1_norm_sq_eq, PiLp.sub_apply, show x₀ 0 = 9 / 10 by simp [x₀]]; nlinarith
    refine ⟨P₃, x₀, xEta₃, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2,
      fin1_unit_strict_of_sq_lt (fun _ ↦ rfl) (by norm_num), hxEta₃_mem, hxEta₃_min,
      by norm_num, by norm_num, by norm_num, ?_⟩
    rw [show (2 : ℝ) ^ 2 / ((1 / 2 : ℝ) * (1 / 4 : ℝ)) = 32 by norm_num]
    linarith [div_lt_div_of_pos_right hdist (by norm_num : (0 : ℝ) < (1 / 2 : ℝ) * (1 / 4) ^ 2),
      show (1 : ℝ) / ((1 / 2 : ℝ) * (1 / 4) ^ 2) = 32 by norm_num]

end Papers.arxiv_2207_10415
