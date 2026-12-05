/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, Marten van Dijk, "Gradient
   Descent-Type Methods: Background and Simple Unified Convergence Analysis", arXiv:2212.09413,
   https://arxiv.org/abs/2212.09413. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09413.Defs
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Analysis.Variational.DirectMethod
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity
public import Mathlib.Analysis.CStarAlgebra.Matrix

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.SmoothedNorm
import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Structural Properties, Models, Proximal Calculus, and Errata Repairs

Formalization of Sections 1 and 2.1–2.6 of Tran-Dinh and van Dijk, *Gradient Descent-Type Methods
-- Background and Simple Unified Convergence Analysis* (`arXiv:2212.09413`):

- **Section 1 (Concrete models, coercivity, existence, and errata)**: convexity and exact
  `‖X * Xᵀ‖`-smoothness of least squares (`leastSquares_convex`, `leastSquares_hasLipschitzGrad`);
  convexity, `M`-Lipschitz continuity, and `L`-smoothness of logistic regression
  (`logisticReg_convex`, `logisticReg_isLipschitzObj`, `logisticReg_hasLipschitzGrad`,
  `logisticReg_hasLipschitzGrad_binary`); `‖Q‖`-smoothness and nonconvexity of symmetric
  quadratics (`quadForm_hasLipschitzGrad`, `quadForm_nonconvex_witness`); coercivity of
  Lipschitz + quadratic regularized losses (`coerciveLipObj_isCoercive`), Weierstrass existence
  (`exists_minimizer_of_continuous_isCoercive`), and strong-convexity existence/uniqueness
  (`isStronglyConvex_implies_coercive_and_unique_min`); counterexamples and repairs for the
  false compact continuity/differentiability claims at `main.tex:119, 129, 371`
  (`not_lipschitz_of_continuous_on_compact_counterexample`,
  `not_lsmooth_of_contDiff_on_compact_counterexample`,
  `contDiff_two_convex_compact_lsmooth_or_lipschitz`).
- **Section 2.1 (Search directions)**: descent-direction decrease (`descent_direction_decrease`),
  steepest-descent optimality (`steepest_isStrictlyDescent`, `steepest_most_decrease`), and
  inexact Newton inner-product bound (`inexact_newton_angle`).
- **Sections 2.3 & 2.5 (Proximal operators and dual averaging)**: indicator projection
  (`proximalMap_indicator_eq_hilbertProjection`), separable coordinate decomposition
  (`proximalMap_separable_piLp`), Moreau identity (`proximalMap_moreau_identity`),
  differentiable proximal optimality (`proximalMap_diff_optimality_iff`), dual-averaging closed
  form (`dualAvgObj_isMinOn_iff`), and constant-step equivalence to gradient descent
  (`dualAvgClosedForm_const_eta_eq_gd`).
- **Section 2.6 (Structural assumptions & equivalences)**: smoothed norm Lipschitzness
  (`smoothedNormObj_isLipschitz`), Lipschitz-vs-bounded-gradient equivalence
  (`isLipschitzObj_iff_norm_grad_le`), GLM finite-sum smoothness (`glmFiniteSum_isLSmooth`),
  quadratic sandwich (`isLSmooth_quad_sandwich`), Baillon–Haddad cocoercivity
  (`convex_isLSmooth_cocoercive`), Hölder smoothness endpoints (`isHolderSmooth_one_and_zero`),
  PL condition and nonconvex witness (`isMuConvex_pos_implies_pl`), uniform/star convexity
  (`isMuConvex_eq_holderUniformConvex_two`, `isMuConvex_implies_starStronglyConvex`), and
  sharpness/quadratic-growth/error-bound implications (`isSharpAt_two_iff_quadraticGrowth`,
  `isMuConvex_pos_implies_quadraticGrowth`, `quadraticGrowth_convex_implies_errorBound`,
  `not_convex_but_quadraticGrowth_witness`).
-/

public section

noncomputable section

open BigOperators Filter Finset Metric Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2212_09413

/-! ### Section 1: Concrete models, coercivity, existence, and errata -/

section ConcreteModels

private lemma inner_toEuclideanLin_transpose {m p : ℕ} (X : Matrix (Fin p) (Fin m) ℝ)
    (w : EuclideanSpace ℝ (Fin p)) (z : EuclideanSpace ℝ (Fin m)) :
    ⟪Matrix.toEuclideanLin (Xᵀ) w, z⟫_ℝ = ⟪w, Matrix.toEuclideanLin X z⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma toEuclideanCLM_mul_transpose_apply {m p : ℕ} (X : Matrix (Fin p) (Fin m) ℝ)
    (w : EuclideanSpace ℝ (Fin p)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (X * Xᵀ) w =
      Matrix.toEuclideanLin X (Matrix.toEuclideanLin (Xᵀ) w) := by
  ext i
  simp only [Matrix.toEuclideanCLM_apply_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- The least-squares objective `leastSquaresObj X y` is globally convex on
`EuclideanSpace ℝ (Fin p)`. -/
theorem leastSquares_convex {m p : ℕ} (X : Matrix (Fin p) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    ConvexOn ℝ Set.univ (leastSquaresObj X y) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [leastSquaresObj_def, smul_eq_mul]
  let T := Matrix.toEuclideanLin (Xᵀ)
  have hlin : T (a • u + b • v) - y = a • (T u - y) + b • (T v - y) := by
    rw [map_add, map_smul, map_smul]
    have hy : a • y + b • y = y := by rw [← add_smul, hab, one_smul]
    calc a • T u + b • T v - y = a • T u + b • T v - (a • y + b • y) := by rw [hy]
      _ = (a • T u - a • y) + (b • T v - b • y) := by abel
      _ = a • (T u - y) + b • (T v - y) := by rw [smul_sub, smul_sub]
  have htri : ‖T (a • u + b • v) - y‖ ≤ a * ‖T u - y‖ + b * ‖T v - y‖ := by
    rw [hlin]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq : (a * ‖T u - y‖ + b * ‖T v - y‖) ^ 2 ≤ a * ‖T u - y‖ ^ 2 + b * ‖T v - y‖ ^ 2 := by
    have hdiff : a * ‖T u - y‖ ^ 2 + b * ‖T v - y‖ ^ 2 -
        (a * ‖T u - y‖ + b * ‖T v - y‖) ^ 2 = a * b * (‖T u - y‖ - ‖T v - y‖) ^ 2 := by
      conv_lhs => rw [← mul_one (a * ‖T u - y‖ ^ 2), ← mul_one (b * ‖T v - y‖ ^ 2), ← hab]
      ring
    nlinarith [mul_nonneg ha hb, sq_nonneg (‖T u - y‖ - ‖T v - y‖)]
  have hpow := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
  change 1 / 2 * ‖T (a • u + b • v) - y‖ ^ 2 ≤
    a * (1 / 2 * ‖T u - y‖ ^ 2) + b * (1 / 2 * ‖T v - y‖ ^ 2)
  linarith

/-- Operator-norm identifications `‖Matrix.toEuclideanCLM (𝕜 := ℝ) (X * Xᵀ)‖ = ‖X * Xᵀ‖ =
‖X‖ ^ 2` matching `main.tex:123`. -/
theorem leastSquares_opNorm_eq {m p : ℕ} (X : Matrix (Fin p) (Fin m) ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (X * Xᵀ)‖ = ‖X * Xᵀ‖ ∧ ‖X * Xᵀ‖ = ‖X‖ ^ 2 := by
  have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (X * Xᵀ)‖ = ‖X * Xᵀ‖ :=
    Matrix.l2_opNorm_toEuclideanCLM _
  have hct : (Xᵀ)ᴴ = X := by
    ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  have h2 : ‖X * Xᵀ‖ = ‖X‖ ^ 2 := by
    calc ‖X * Xᵀ‖ = ‖(Xᵀ)ᴴ * Xᵀ‖ := by rw [hct]
      _ = ‖Xᵀ‖ * ‖Xᵀ‖ := Matrix.l2_opNorm_conjTranspose_mul_self (Xᵀ)
      _ = ‖(Xᵀ)ᴴ‖ * ‖(Xᵀ)ᴴ‖ := by rw [Matrix.l2_opNorm_conjTranspose]
      _ = ‖X‖ ^ 2 := by rw [hct, sq]
  exact ⟨h1, h2⟩

/-- Least squares `leastSquaresObj X y` is `L`-smooth with exact Lipschitz gradient constant
`L = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (X * Xᵀ)‖` (`= ‖X * Xᵀ‖`, Section 1, `main.tex:123`). -/
theorem leastSquares_hasLipschitzGrad {m p : ℕ} (X : Matrix (Fin p) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    TauCeti.HasLipschitzGrad ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (X * Xᵀ)‖
      (leastSquaresObj X y) (leastSquaresGrad X y) := by
  refine ⟨norm_nonneg _, fun w ↦ ?_, fun w w' ↦ ?_⟩
  · let Tclm : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
      (Matrix.toEuclideanLin (Xᵀ)).toContinuousLinearMap
    have hline : HasFDerivAt (fun v ↦ Tclm v - y) Tclm w := Tclm.hasFDerivAt.sub_const y
    have hnorm : HasFDerivAt (fun v ↦ 1 / 2 * ‖Tclm v - y‖ ^ 2)
        ((1 / 2 : ℝ) • ((2 • innerSL ℝ (Tclm w - y)).comp Tclm)) w :=
      ((hasStrictFDerivAt_norm_sq (Tclm w - y)).hasFDerivAt.comp w hline).const_mul (1 / 2)
    have hfn : leastSquaresObj X y = fun v ↦ 1 / 2 * ‖Tclm v - y‖ ^ 2 :=
      funext fun v ↦ leastSquaresObj_def X y v
    rw [hfn]
    refine hnorm.congr_fderiv ?_
    ext h
    simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat, innerSL_apply_apply, leastSquaresGrad_def, Tclm,
      LinearMap.coe_toContinuousLinearMap']
    have hcomm :
        ⟪Matrix.toEuclideanLin (Xᵀ) w - y, Matrix.toEuclideanLin (Xᵀ) h⟫_ℝ =
          ⟪Matrix.toEuclideanLin X (Matrix.toEuclideanLin (Xᵀ) w - y), h⟫_ℝ := by
      rw [real_inner_comm, inner_toEuclideanLin_transpose, real_inner_comm]
    rw [hcomm]
    ring
  · have hdiff : leastSquaresGrad X y w - leastSquaresGrad X y w' =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (X * Xᵀ) (w - w') := by
      rw [leastSquaresGrad_def, leastSquaresGrad_def, toEuclideanCLM_mul_transpose_apply,
        ← map_sub, sub_sub_sub_cancel_right, ← map_sub]
    rw [hdiff]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (X * Xᵀ)).le_opNorm (w - w')

private lemma convexOn_sum_univ {E ι : Type*} [AddCommMonoid E] [Module ℝ E] [Fintype ι]
    {s : Set E} (hs : Convex ℝ s) {f : ι → E → ℝ} (hf : ∀ i : ι, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s (fun x ↦ ∑ i : ι, f i x) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ (hf i).2 hx hy ha hb hab

private lemma convexOn_log_one_add_exp :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.log (1 + Real.exp t)) := by
  let f : ℝ → ℝ := fun t ↦ Real.log (1 + Real.exp t)
  have hd : ∀ t : ℝ, HasDerivAt f (Real.sigmoid t) t := Real.hasDerivAt_log_one_add_exp
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun t ↦ (hd t).continuousAt
  have hmono : Monotone Real.sigmoid := by
    refine monotone_of_deriv_nonneg (fun t ↦ (Real.hasDerivAt_sigmoid t).differentiableAt)
      fun t ↦ ?_
    rw [(Real.hasDerivAt_sigmoid t).deriv]
    exact mul_nonneg (Real.sigmoid_nonneg t) (sub_nonneg.2 (Real.sigmoid_le_one t))
  have hle : ∀ u v a b : ℝ, u < v → 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a * u + b * v) ≤ a * f u + b * f v := by
    intro u v a b huv ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simp
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; simp
    let z : ℝ := a * u + b * v
    have hzu_eq : z - u = b * (v - u) := by
      dsimp [z]
      calc a * u + b * v - u = a * u + b * v - (a + b) * u := by rw [hab, one_mul]
        _ = b * (v - u) := by ring
    have hvz_eq : v - z = a * (v - u) := by
      dsimp [z]
      calc v - (a * u + b * v) = (a + b) * v - (a * u + b * v) := by rw [hab, one_mul]
        _ = a * (v - u) := by ring
    have huz : u < z := by nlinarith [sub_pos.2 huv]
    have hzv : z < v := by nlinarith [sub_pos.2 huv]
    obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope f Real.sigmoid huz
      hf_cont.continuousOn (fun t _ ↦ hd t)
    obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope f Real.sigmoid hzv
      hf_cont.continuousOn (fun t _ ↦ hd t)
    have hsig : Real.sigmoid c₁ ≤ Real.sigmoid c₂ := hmono (hc₁.2.le.trans hc₂.1.le)
    have h1 : f z - f u = Real.sigmoid c₁ * (b * (v - u)) := by
      rw [hs₁, hzu_eq, div_mul_cancel₀ _ (by positivity)]
    have h2 : f v - f z = Real.sigmoid c₂ * (a * (v - u)) := by
      rw [hs₂, hvz_eq, div_mul_cancel₀ _ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hsig (by positivity : 0 ≤ a * b * (v - u))
    have hdiff : a * (f z - f u) ≤ b * (f v - f z) := by nlinarith
    have hsum : (a + b) * f z ≤ a * f u + b * f v := by linarith
    rwa [hab, one_mul] at hsum
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hle x y a b hxy ha hb hab
  · refine le_of_eq ?_
    have h1 : a * x + b * x = x := by rw [← add_mul, hab, one_mul]
    have h2 : a * f x + b * f x = f x := by rw [← add_mul, hab, one_mul]
    dsimp only [f] at h2
    rw [h1, h2]
  · rw [add_comm (a * x), add_comm (a * f x)]
    exact hle y x b a hyx hb ha (by linarith)

private lemma sigmoid_eq_exp_div (t : ℝ) :
    Real.sigmoid t = Real.exp t / (1 + Real.exp t) := by
  rw [Real.sigmoid_def, Real.exp_neg]
  have hp : 0 < Real.exp t := Real.exp_pos t
  field_simp [hp.ne']
  ring

private lemma abs_sigmoid_sub_le (a b : ℝ) :
    |Real.sigmoid a - Real.sigmoid b| ≤ (1 / 4 : ℝ) * |a - b| := by
  have hderiv : ∀ x ∈ Set.univ,
      HasDerivWithinAt Real.sigmoid (Real.sigmoid x * (1 - Real.sigmoid x)) Set.univ x :=
    fun x _ ↦ (Real.hasDerivAt_sigmoid x).hasDerivWithinAt
  have hbound : ∀ x ∈ Set.univ, ‖Real.sigmoid x * (1 - Real.sigmoid x)‖ ≤ (1 / 4 : ℝ) := by
    intro x _
    have h0 := Real.sigmoid_nonneg x
    have h1 := Real.sigmoid_le_one x
    rw [Real.norm_of_nonneg (mul_nonneg h0 (sub_nonneg.2 h1))]
    nlinarith [sq_nonneg (Real.sigmoid x - 1 / 2)]
  simpa [Real.dist_eq] using
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (mem_univ b) (mem_univ a)

private lemma logisticReg_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (X : Fin n → E) (y : Fin n → ℝ) (w : E) :
    HasFDerivAt (logisticRegObj X y) (innerSL ℝ (logisticRegGrad X y w)) w := by
  have hterm : ∀ i : Fin n,
      HasFDerivAt (fun v : E ↦ Real.log (1 + Real.exp (y i * ⟪X i, v⟫_ℝ)))
        (innerSL ℝ ((y i * Real.sigmoid (y i * ⟪X i, w⟫_ℝ)) • X i)) w := fun i ↦ by
    have hlin : HasFDerivAt (fun v : E ↦ y i * ⟪X i, v⟫_ℝ) (y i • innerSL ℝ (X i)) w :=
      (innerSL ℝ (X i)).hasFDerivAt.const_mul (y i)
    have hcomp := (Real.hasDerivAt_log_one_add_exp (y i * ⟪X i, w⟫_ℝ)).comp_hasFDerivAt w hlin
    refine hcomp.congr_fderiv ?_
    ext h
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left]
    ring
  have hfn : logisticRegObj X y =
      fun v : E ↦ ∑ i : Fin n, Real.log (1 + Real.exp (y i * ⟪X i, v⟫_ℝ)) :=
    funext fun v ↦ logisticRegObj_def X y v
  rw [hfn]
  refine (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i).congr_fderiv ?_
  ext h
  simp only [FunLike.coe_sum, Finset.sum_apply, innerSL_apply_apply,
    logisticRegGrad_def, sum_inner, real_inner_smul_left, sigmoid_eq_exp_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The logistic regression objective `logisticRegObj X y` is convex on `E`. -/
theorem logisticReg_convex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (X : Fin n → E) (y : Fin n → ℝ) :
    ConvexOn ℝ Set.univ (logisticRegObj X y) := by
  have hfn : logisticRegObj X y =
      fun w : E ↦ ∑ i : Fin n, Real.log (1 + Real.exp (y i * ⟪X i, w⟫_ℝ)) :=
    funext fun w ↦ logisticRegObj_def X y w
  rw [hfn]
  refine convexOn_sum_univ convex_univ fun i ↦ ?_
  have hlin : (fun w : E ↦ Real.log (1 + Real.exp (y i * ⟪X i, w⟫_ℝ))) =
      (fun t : ℝ ↦ Real.log (1 + Real.exp t)) ∘ (y i • (innerSL ℝ (X i)).toLinearMap) := by
    ext w; simp
  rw [hlin]
  simpa using convexOn_log_one_add_exp.comp_linearMap (y i • (innerSL ℝ (X i)).toLinearMap)

/-- The logistic regression objective `logisticRegObj X y` is globally `M`-Lipschitz with
`M = ∑ i, |y i| * ‖X i‖` (`main.tex:118`). -/
theorem logisticReg_isLipschitzObj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (X : Fin n → E) (y : Fin n → ℝ) :
    IsLipschitzObj (∑ i : Fin n, |y i| * ‖X i‖) (logisticRegObj X y) := by
  rw [isLipschitzObj_iff]
  intro w w'
  have hderiv : ∀ x ∈ Set.univ, HasFDerivWithinAt (logisticRegObj X y)
      (innerSL ℝ (logisticRegGrad X y x)) Set.univ x := fun x _ ↦
    (logisticReg_hasFDerivAt X y x).hasFDerivWithinAt
  have hbound : ∀ x ∈ Set.univ,
      ‖innerSL ℝ (logisticRegGrad X y x)‖ ≤ ∑ i : Fin n, |y i| * ‖X i‖ := fun x _ ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)) fun v ↦ ?_
    rw [innerSL_apply_apply, Real.norm_eq_abs]
    calc |⟪logisticRegGrad X y x, v⟫_ℝ| ≤ ‖logisticRegGrad X y x‖ * ‖v‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (∑ i : Fin n, |y i| * ‖X i‖) * ‖v‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
          rw [logisticRegGrad_def]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs, mul_div_assoc, ← sigmoid_eq_exp_div, abs_mul,
            abs_of_nonneg (Real.sigmoid_nonneg _)]
          calc |y i| * Real.sigmoid (y i * ⟪X i, x⟫_ℝ) * ‖X i‖
              ≤ |y i| * 1 * ‖X i‖ := by gcongr; exact Real.sigmoid_le_one _
            _ = |y i| * ‖X i‖ := by ring
  simpa only [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbound
      (mem_univ w') (mem_univ w)

/-- Global `L`-smoothness of `logisticRegObj X y` on an arbitrary inner product space with
`L = (1 / 4) * ∑ i, (y i) ^ 2 * ‖X i‖ ^ 2`. -/
theorem logisticReg_hasLipschitzGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (X : Fin n → E) (y : Fin n → ℝ) :
    TauCeti.HasLipschitzGrad ((1 / 4 : ℝ) * ∑ i : Fin n, y i ^ 2 * ‖X i‖ ^ 2)
      (logisticRegObj X y) (logisticRegGrad X y) := by
  refine ⟨by positivity, logisticReg_hasFDerivAt X y, fun w w' ↦ ?_⟩
  have hdiff : logisticRegGrad X y w - logisticRegGrad X y w' =
      ∑ i : Fin n, (y i * (Real.sigmoid (y i * ⟪X i, w⟫_ℝ) -
        Real.sigmoid (y i * ⟪X i, w'⟫_ℝ))) • X i := by
    simp only [logisticRegGrad_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_div_assoc, mul_div_assoc, ← sigmoid_eq_exp_div, ← sigmoid_eq_exp_div, ← sub_smul,
      ← mul_sub]
  rw [hdiff]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i : Fin n, ‖(y i * (Real.sigmoid (y i * ⟪X i, w⟫_ℝ) -
          Real.sigmoid (y i * ⟪X i, w'⟫_ℝ))) • X i‖
      = ∑ i : Fin n, |y i| * |Real.sigmoid (y i * ⟪X i, w⟫_ℝ) -
          Real.sigmoid (y i * ⟪X i, w'⟫_ℝ)| * ‖X i‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_mul]
    _ ≤ ∑ i : Fin n, |y i| * ((1 / 4 : ℝ) * |y i * ⟪X i, w - w'⟫_ℝ|) * ‖X i‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          gcongr
          simpa only [inner_sub_right, mul_sub] using
            abs_sigmoid_sub_le (y i * ⟪X i, w⟫_ℝ) (y i * ⟪X i, w'⟫_ℝ)
    _ ≤ ∑ i : Fin n, (1 / 4 : ℝ) * y i ^ 2 * ‖X i‖ ^ 2 * ‖w - w'‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          have hcs := abs_real_inner_le_norm (X i) (w - w')
          have hsq : |y i| * |y i| = y i ^ 2 := by rw [← sq_abs, sq]
          calc |y i| * (1 / 4 * (|y i| * |⟪X i, w - w'⟫_ℝ|)) * ‖X i‖
              ≤ |y i| * (1 / 4 * (|y i| * (‖X i‖ * ‖w - w'‖))) * ‖X i‖ := by gcongr
            _ = 1 / 4 * (|y i| * |y i|) * (‖X i‖ * ‖X i‖) * ‖w - w'‖ := by ring
            _ = 1 / 4 * y i ^ 2 * ‖X i‖ ^ 2 * ‖w - w'‖ := by rw [hsq, ← sq]
    _ = ((1 / 4 : ℝ) * ∑ i : Fin n, y i ^ 2 * ‖X i‖ ^ 2) * ‖w - w'‖ := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring

/-- Exact `L = (1 / 4) * ‖X Xᵀ‖` smoothness of binary logistic regression on
`EuclideanSpace ℝ (Fin p)` when `∀ i, y i ^ 2 ≤ 1` (covering `y i ∈ {-1, 1}`, `main.tex:124`). -/
theorem logisticReg_hasLipschitzGrad_binary {n p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p))
    {y : Fin n → ℝ} (hy : ∀ i : Fin n, y i ^ 2 ≤ 1) :
    let Xmat : Matrix (Fin p) (Fin n) ℝ := Matrix.of fun j i ↦ X i j
    TauCeti.HasLipschitzGrad ((1 / 4 : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Xmat * Xmatᵀ)‖)
      (logisticRegObj X y) (logisticRegGrad X y) := by
  intro Xmat
  refine ⟨mul_nonneg (by norm_num) (norm_nonneg _), logisticReg_hasFDerivAt X y, fun w w' ↦ ?_⟩
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦
    y i * (Real.sigmoid (y i * ⟪X i, w⟫_ℝ) - Real.sigmoid (y i * ⟪X i, w'⟫_ℝ))
  have hdiff : logisticRegGrad X y w - logisticRegGrad X y w' = Matrix.toEuclideanLin Xmat u := by
    ext j
    simp only [WithLp.ofLp_sub, Pi.sub_apply, logisticRegGrad_def, ← Finset.sum_sub_distrib,
      WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Xmat, u]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_div_assoc, mul_div_assoc, ← sigmoid_eq_exp_div, ← sigmoid_eq_exp_div]
    ring
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    (Matrix.toEuclideanLin Xmat).toContinuousLinearMap
  let Tt : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin (Xmatᵀ)).toContinuousLinearMap
  have hu_norm : ‖u‖ ≤ (1 / 4 : ℝ) * ‖Tt (w - w')‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hui : ‖u i‖ ≤ (1 / 4 : ℝ) * ‖Tt (w - w') i‖ := by
      have hsig := abs_sigmoid_sub_le (y i * ⟪X i, w⟫_ℝ) (y i * ⟪X i, w'⟫_ℝ)
      have hinner : Tt (w - w') i = ⟪X i, w - w'⟫_ℝ := by
        simp only [Tt, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Matrix.of_apply, Xmat, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hinner]
      have huy : |u i| = |y i| * |Real.sigmoid (y i * ⟪X i, w⟫_ℝ) -
          Real.sigmoid (y i * ⟪X i, w'⟫_ℝ)| := by
        dsimp [u]; rw [abs_mul]
      rw [huy]
      have hsub : y i * ⟪X i, w⟫_ℝ - y i * ⟪X i, w'⟫_ℝ = y i * ⟪X i, w - w'⟫_ℝ := by
        rw [inner_sub_right, mul_sub]
      rw [hsub, abs_mul] at hsig
      calc |y i| * |Real.sigmoid (y i * ⟪X i, w⟫_ℝ) - Real.sigmoid (y i * ⟪X i, w'⟫_ℝ)|
          ≤ |y i| * ((1 / 4 : ℝ) * (|y i| * |⟪X i, w - w'⟫_ℝ|)) := by gcongr
        _ = (1 / 4 : ℝ) * y i ^ 2 * |⟪X i, w - w'⟫_ℝ| := by rw [← sq_abs, sq]; ring
        _ ≤ (1 / 4 : ℝ) * 1 * |⟪X i, w - w'⟫_ℝ| := by gcongr; exact hy i
        _ = (1 / 4 : ℝ) * |⟪X i, w - w'⟫_ℝ| := by ring
    simpa [mul_pow] using (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hui
  have hTnorm : ‖T‖ * ‖Tt‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Xmat * Xmatᵀ)‖ := by
    have hT : ‖T‖ = ‖Xmat‖ := (Matrix.l2_opNorm_def Xmat).symm
    have hTt : ‖Tt‖ = ‖Xmatᵀ‖ := (Matrix.l2_opNorm_def (Xmatᵀ)).symm
    rw [hT, hTt, (leastSquares_opNorm_eq Xmat).1, (leastSquares_opNorm_eq Xmat).2]
    have hct : (Xmatᵀ)ᴴ = Xmat := by
      ext j i; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rw [show ‖Xmatᵀ‖ = ‖Xmat‖ by rw [← Matrix.l2_opNorm_conjTranspose (Xmatᵀ), hct], sq]
  calc ‖logisticRegGrad X y w - logisticRegGrad X y w'‖ = ‖T u‖ := by rw [hdiff]; rfl
    _ ≤ ‖T‖ * ‖u‖ := T.le_opNorm u
    _ ≤ ‖T‖ * ((1 / 4 : ℝ) * ‖Tt (w - w')‖) := by gcongr
    _ ≤ ‖T‖ * ((1 / 4 : ℝ) * (‖Tt‖ * ‖w - w'‖)) := by gcongr; exact Tt.le_opNorm _
    _ = ((1 / 4 : ℝ) * (‖T‖ * ‖Tt‖)) * ‖w - w'‖ := by ring
    _ = ((1 / 4 : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Xmat * Xmatᵀ)‖) * ‖w - w'‖ := by
        rw [hTnorm]

/-- Specialization of `logisticReg_hasLipschitzGrad_binary` to binary labels `y i ∈ {1, -1}`. -/
theorem logisticReg_hasLipschitzGrad_pm_one {n p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p))
    {y : Fin n → ℝ} (hy : ∀ i : Fin n, y i = 1 ∨ y i = -1) :
    let Xmat : Matrix (Fin p) (Fin n) ℝ := Matrix.of fun j i ↦ X i j
    TauCeti.HasLipschitzGrad ((1 / 4 : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Xmat * Xmatᵀ)‖)
      (logisticRegObj X y) (logisticRegGrad X y) :=
  logisticReg_hasLipschitzGrad_binary X fun i ↦ by rcases hy i with h | h <;> simp [h]

/-- Symmetric quadratic form `quadFormObj Q q` is `‖Matrix.toEuclideanCLM (𝕜 := ℝ) Q‖`-smooth
with gradient `quadFormGrad Q q` (`main.tex:131`). -/
theorem quadForm_hasLipschitzGrad {p : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.IsSymm)
    (q : EuclideanSpace ℝ (Fin p)) :
    TauCeti.HasLipschitzGrad ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Q‖
      (quadFormObj Q q) (quadFormGrad Q q) := by
  refine ⟨norm_nonneg _, fun w ↦ ?_, fun w w' ↦ ?_⟩
  · let Qclm := Matrix.toEuclideanCLM (𝕜 := ℝ) Q
    have hquad : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin p) ↦ 1 / 2 * ⟪v, Qclm v⟫_ℝ + ⟪q, v⟫_ℝ)
        ((1 / 2 : ℝ) • (fderivInnerCLM ℝ (w, Qclm w) ∘SL
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p))).prod Qclm) + innerSL ℝ q) w :=
      (((hasFDerivAt_id w).inner ℝ Qclm.hasFDerivAt).const_mul (1 / 2)).add
        (innerSL ℝ q).hasFDerivAt
    have hfn : quadFormObj Q q = fun v ↦ 1 / 2 * ⟪v, Qclm v⟫_ℝ + ⟪q, v⟫_ℝ := by
      ext v; simp [quadFormObj_def, Qclm]
    rw [hfn]
    refine hquad.congr_fderiv ?_
    ext h
    have hsym : ⟪h, Qclm w⟫_ℝ = ⟪Qclm w, h⟫_ℝ := real_inner_comm _ _
    have hsym2 : ⟪w, Qclm h⟫_ℝ = ⟪Qclm w, h⟫_ℝ := by
      change ⟪w, Matrix.toEuclideanLin Q h⟫_ℝ = ⟪Matrix.toEuclideanLin Q w, h⟫_ℝ
      rw [← inner_toEuclideanLin_transpose, hQ.eq, real_inner_comm]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      innerSL_apply_apply, smul_eq_mul, quadFormGrad_def]
    rw [hsym, hsym2,
      show (Qclm w : EuclideanSpace ℝ (Fin p)) = Matrix.toEuclideanLin Q w from rfl,
      inner_add_left]
    ring
  · have hdiff : quadFormGrad Q q w - quadFormGrad Q q w' =
        Matrix.toEuclideanCLM (𝕜 := ℝ) Q (w - w') := by
      simp only [quadFormGrad_def, Matrix.toEuclideanCLM_apply, map_sub]
      abel
    rw [hdiff]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) Q).le_opNorm (w - w')

/-- Smooth nonconvex witness (`main.tex:131`): `quadFormObj (-1) 0` on `EuclideanSpace ℝ (Fin 1)` is
`1`-smooth (`TauCeti.HasLipschitzGrad 1`) yet not convex on `Set.univ`. -/
theorem quadForm_nonconvex_witness :
    TauCeti.HasLipschitzGrad 1 (quadFormObj (-1 : Matrix (Fin 1) (Fin 1) ℝ) 0)
        (quadFormGrad (-1 : Matrix (Fin 1) (Fin 1) ℝ) 0) ∧
      ¬ ConvexOn ℝ Set.univ (quadFormObj (-1 : Matrix (Fin 1) (Fin 1) ℝ) 0) := by
  have hsym : (-1 : Matrix (Fin 1) (Fin 1) ℝ).IsSymm := by
    ext i j; fin_cases i; fin_cases j; simp
  have hsmooth := quadForm_hasLipschitzGrad hsym (0 : EuclideanSpace ℝ (Fin 1))
  have hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (-1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
    rw [map_neg, map_one, norm_neg, norm_one]
  rw [hnorm] at hsmooth
  refine ⟨hsmooth, fun hconv ↦ ?_⟩
  let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  have hmid := hconv.2 (mem_univ e) (mem_univ (-e))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have he_neg : (1 / 2 : ℝ) • e + (1 / 2 : ℝ) • (-e) = 0 := by module
  rw [he_neg] at hmid
  have h0 : quadFormObj (-1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 0 := by simp [quadFormObj_def]
  have he1 : quadFormObj (-1 : Matrix (Fin 1) (Fin 1) ℝ) 0 e = -1 / 2 := by
    simp only [quadFormObj_def, inner_zero_left, add_zero, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.neg_apply,
      Matrix.one_apply_eq, e]
    norm_num
  have he2 : quadFormObj (-1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (-e) = -1 / 2 := by
    simpa [quadFormObj_def] using he1
  rw [h0, he1, he2, smul_eq_mul] at hmid
  linarith

/-- Convexity and non-global-smoothness witness (`main.tex:125`): `Real.exp` is convex on `ℝ`, yet
fails global `L`-smoothness for every `L : ℝ`. -/
theorem exp_convex_and_not_hasLipschitzGrad :
    ConvexOn ℝ Set.univ Real.exp ∧ ¬ ∃ L : ℝ, TauCeti.HasLipschitzGrad L Real.exp Real.exp := by
  refine ⟨convexOn_exp, fun ⟨L, hL⟩ ↦ ?_⟩
  let x : ℝ := Real.log (|L| + 2)
  have hlip := hL.lipschitz (x + 1) x
  have hpos : 0 < |L| + 2 := by positivity
  have hexp_x : Real.exp x = |L| + 2 := Real.exp_log hpos
  have hexp1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hnn : 0 ≤ (|L| + 2) * Real.exp 1 - (|L| + 2) := by nlinarith
  rw [Real.exp_add, hexp_x, add_sub_cancel_left, Real.norm_of_nonneg hnn, norm_one,
    mul_one] at hlip
  have hlow : |L| + 2 ≤ (|L| + 2) * (Real.exp 1 - 1) := by nlinarith
  have heq : (|L| + 2) * Real.exp 1 - (|L| + 2) = (|L| + 2) * (Real.exp 1 - 1) := by ring
  linarith [le_abs_self L]

private lemma coerciveLipObj_quad_lower_bound {E : Type*} [SeminormedAddCommGroup E]
    {M lam : ℝ} {Lfun : E → ℝ} (hLip : IsLipschitzObj M Lfun) (hlam : 0 < lam) (w : E) :
    lam / 4 * ‖w‖ ^ 2 + (Lfun 0 - M ^ 2 / lam) ≤ coerciveLipObj Lfun lam w := by
  have h0 := (abs_le.1 (by simpa using isLipschitzObj_iff.1 hLip w 0)).1
  have hsq : 0 ≤ lam / 4 * (‖w‖ - 2 * M / lam) ^ 2 := by positivity
  have hid : lam / 4 * (‖w‖ - 2 * M / lam) ^ 2 =
      lam / 4 * ‖w‖ ^ 2 - M * ‖w‖ + M ^ 2 / lam := by
    field_simp [hlam.ne']; ring
  rw [coerciveLipObj_def]
  linarith

/-- Adding quadratic regularization `(λ / 2) ‖w‖²` (`λ > 0`) to any globally `M`-Lipschitz
objective yields coercivity (`Tendsto` to `⊤`, `VariationalAnalysis.IsCoercive`, and
`TauCeti.IsNormCoercive`, `main.tex:157`). -/
theorem coerciveLipObj_isCoercive {E : Type*} [SeminormedAddCommGroup E] {M lam : ℝ}
    {Lfun : E → ℝ} (hLip : IsLipschitzObj M Lfun) (hlam : 0 < lam) :
    Filter.Tendsto (coerciveLipObj Lfun lam) (Filter.comap norm Filter.atTop) Filter.atTop ∧
      VariationalAnalysis.IsCoercive (fun w ↦ (coerciveLipObj Lfun lam w : EReal)) ∧
      TauCeti.IsNormCoercive (fun w ↦ (coerciveLipObj Lfun lam w : EReal)) := by
  have hlb := fun w ↦ coerciveLipObj_quad_lower_bound hLip hlam w
  have hcoer : VariationalAnalysis.IsCoercive (fun w ↦ (coerciveLipObj Lfun lam w : EReal)) := by
    rw [VariationalAnalysis.isCoercive_iff_forall_exists]
    intro C
    let K : ℝ := max 1 ((C - (Lfun 0 - M ^ 2 / lam)) / (lam / 4))
    refine ⟨K, fun w hw ↦ ?_⟩
    rw [EReal.coe_le_coe_iff]
    have hw1 : 1 ≤ ‖w‖ := (le_max_left _ _).trans hw
    have hw_sq : K ≤ ‖w‖ ^ 2 := hw.trans (by nlinarith)
    have hK : (C - (Lfun 0 - M ^ 2 / lam)) / (lam / 4) ≤ ‖w‖ ^ 2 := (le_max_right _ _).trans hw_sq
    have hmul := (div_le_iff₀ (by positivity : 0 < lam / 4)).1 hK
    linarith [hlb w]
  have htend :
      Filter.Tendsto (coerciveLipObj Lfun lam) (Filter.comap norm Filter.atTop) Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    obtain ⟨R, hR⟩ := VariationalAnalysis.isCoercive_iff_forall_exists.1 hcoer b
    refine Filter.mem_comap.2 ⟨Set.Ici R, Filter.Ici_mem_atTop R, fun w hw ↦ ?_⟩
    exact EReal.coe_le_coe_iff.1 (hR w hw)
  have hnorm : TauCeti.IsNormCoercive (fun w ↦ (coerciveLipObj Lfun lam w : EReal)) :=
    TauCeti.isNormCoercive_of_rpow_norm_le (α := lam / 4) (β := -(Lfun 0 - M ^ 2 / lam))
      (p := 2) (by positivity) (by norm_num) fun w ↦ by
      rw [EReal.coe_le_coe_iff, Real.rpow_two]
      linarith [hlb w]
  exact ⟨htend, hcoer, hnorm⟩

/-- **Weierstrass existence theorem** (`main.tex:158`): every continuous coercive function
`F : E → ℝ` on a finite-dimensional real normed space attains a global minimizer. -/
theorem exists_minimizer_of_continuous_isCoercive {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nonempty E] {F : E → ℝ}
    (hcont : Continuous F) (hcoer : VariationalAnalysis.IsCoercive (fun w ↦ (F w : EReal))) :
    ∃ wStar : E, IsMinOn F Set.univ wStar := by
  obtain ⟨w0⟩ := ‹Nonempty E›
  obtain ⟨R, hR⟩ := VariationalAnalysis.isCoercive_iff_forall_exists.1 hcoer (F w0 + 1)
  let R0 : ℝ := max R ‖w0‖
  have hw0 : w0 ∈ Metric.closedBall (0 : E) R0 := by
    simp only [Metric.mem_closedBall, dist_zero_right, R0]; exact le_max_right R ‖w0‖
  obtain ⟨wStar, _, hwStar_min⟩ :=
    (isCompact_closedBall (0 : E) R0).exists_isMinOn ⟨w0, hw0⟩ hcont.continuousOn
  refine ⟨wStar, fun y _ ↦ ?_⟩
  by_cases hy : y ∈ Metric.closedBall (0 : E) R0
  · exact hwStar_min hy
  · simp only [Metric.mem_closedBall, dist_zero_right, not_le, R0] at hy
    have hFy := EReal.coe_le_coe_iff.1 (hR y ((le_max_left R ‖w0‖).trans hy.le))
    exact (hwStar_min hw0).trans (by linarith)

/-- Any `μ`-strongly convex (`μ > 0`) differentiable function on a finite-dimensional real inner
product space is continuous, coercive, and admits a unique global minimizer (`main.tex:164`). -/
theorem isStronglyConvex_implies_coercive_and_unique_min {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {μ : ℝ} (hμ : 0 < μ) {F : E → ℝ}
    {g : E → E} (hconv : IsMuConvex μ F g)
    (hd : ∀ w : E, HasFDerivAt F (innerSL ℝ (g w)) w) :
    Continuous F ∧
      VariationalAnalysis.IsCoercive (fun w ↦ (F w : EReal)) ∧
      ∃! wStar : E, IsMinOn F Set.univ wStar := by
  rw [isMuConvex_iff] at hconv
  have hcont : Continuous F := continuous_iff_continuousAt.2 fun w ↦ (hd w).continuousAt
  have hcoer : VariationalAnalysis.IsCoercive (fun w ↦ (F w : EReal)) := by
    rw [VariationalAnalysis.isCoercive_iff_forall_exists]
    intro C
    have hquad : ∀ w : E, μ / 4 * ‖w‖ ^ 2 + (F 0 - ‖g 0‖ ^ 2 / μ) ≤ F w := fun w ↦ by
      have h0 := hconv 0 w
      rw [sub_zero] at h0
      have hcs : -‖g 0‖ * ‖w‖ ≤ ⟪g 0, w⟫_ℝ := by
        linarith [(abs_le.1 (abs_real_inner_le_norm (g 0) w)).1]
      have hsq : 0 ≤ μ / 4 * (‖w‖ - 2 * ‖g 0‖ / μ) ^ 2 := by positivity
      have hid : μ / 4 * (‖w‖ - 2 * ‖g 0‖ / μ) ^ 2 =
          μ / 4 * ‖w‖ ^ 2 - ‖g 0‖ * ‖w‖ + ‖g 0‖ ^ 2 / μ := by
        field_simp [hμ.ne']; ring
      linarith
    let K : ℝ := max 1 ((C - (F 0 - ‖g 0‖ ^ 2 / μ)) / (μ / 4))
    refine ⟨K, fun w hw ↦ ?_⟩
    rw [EReal.coe_le_coe_iff]
    have hw1 : 1 ≤ ‖w‖ := (le_max_left _ _).trans hw
    have hw_sq : K ≤ ‖w‖ ^ 2 := hw.trans (by nlinarith)
    have hK : (C - (F 0 - ‖g 0‖ ^ 2 / μ)) / (μ / 4) ≤ ‖w‖ ^ 2 := (le_max_right _ _).trans hw_sq
    have hmul := (div_le_iff₀ (by positivity : 0 < μ / 4)).1 hK
    linarith [hquad w]
  obtain ⟨wStar, hwStar_min⟩ := exists_minimizer_of_continuous_isCoercive hcont hcoer
  have hg0 : g wStar = 0 := by
    have hloc : IsLocalMin F wStar := Filter.Eventually.of_forall fun y ↦ hwStar_min (mem_univ y)
    exact innerSL_inj.1 ((IsLocalMin.hasFDerivAt_eq_zero hloc (hd wStar)).trans (map_zero _).symm)
  refine ⟨hcont, hcoer, wStar, hwStar_min, fun y hy_min ↦ ?_⟩
  have hgrow := hconv wStar y
  rw [hg0, inner_zero_left, add_zero] at hgrow
  have heq : F y ≤ F wStar := hy_min (mem_univ wStar)
  have hn0 : ‖y - wStar‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hn0 (sq_nonneg _))))

/-! ### Errata 1 & 2 (`main.tex:119, 129, 371`): counterexamples and sharp repairs -/

/-- **Erratum 1 counterexample (`main.tex:119`)**: `Real.sqrt` is continuous on the compact set
`Set.Icc (0 : ℝ) 1`, yet it is NOT Lipschitz continuous on `Set.Icc (0 : ℝ) 1`. -/
theorem not_lipschitz_of_continuous_on_compact_counterexample :
    IsCompact (Set.Icc (0 : ℝ) 1) ∧
      ContinuousOn Real.sqrt (Set.Icc (0 : ℝ) 1) ∧
      ¬ ∃ M : ℝ≥0, LipschitzOnWith M Real.sqrt (Set.Icc (0 : ℝ) 1) := by
  refine ⟨isCompact_Icc, Real.continuous_sqrt.continuousOn, fun ⟨M, hLip⟩ ↦ ?_⟩
  let k : ℝ := (M : ℝ) + 2
  have hk : 1 < k := by dsimp [k]; linarith [NNReal.coe_nonneg M]
  have hk_pos : 0 < k := zero_lt_one.trans hk
  let x : ℝ := k⁻¹ ^ 2
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    simpa [x] using pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hk.le)
  have hdist := hLip.dist_le_mul x ⟨hx0, hx1⟩ 0 ⟨le_rfl, zero_le_one⟩
  rw [Real.dist_eq, Real.dist_eq, Real.sqrt_zero, sub_zero, sub_zero,
    Real.sqrt_sq (by positivity), abs_of_nonneg (by positivity), abs_of_nonneg hx0] at hdist
  have hmul := mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ k ^ 2)
  have h1 : k ^ 2 * k⁻¹ = k := by field_simp [hk_pos.ne']
  have h2 : k ^ 2 * ((M : ℝ) * k⁻¹ ^ 2) = (M : ℝ) := by field_simp [hk_pos.ne']
  rw [h1, h2] at hmul
  dsimp [k] at hmul
  linarith

private lemma hasDerivAt_rectified_three_halves (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (2 / 3 : ℝ) * (max 0 s) ^ (3 / 2 : ℝ))
      (Real.sqrt (max 0 t)) t := by
  rw [Real.sqrt_eq_rpow]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ ↦ (2 / 3 : ℝ) * (max 0 s) ^ (3 / 2 : ℝ)) =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      rw [max_eq_left hs.le, Real.zero_rpow (by norm_num), mul_zero]
    rw [max_eq_left ht.le, Real.zero_rpow (by norm_num)]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, Real.zero_rpow (by norm_num), ← hasDerivWithinAt_univ,
      ← Iic_union_Ici (a := (0 : ℝ))]
    have hleft : HasDerivWithinAt (fun s : ℝ ↦ (2 / 3 : ℝ) * (max 0 s) ^ (3 / 2 : ℝ))
        0 (Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr
        (fun s hs ↦ by rw [max_eq_left hs, Real.zero_rpow (by norm_num), mul_zero])
        (by rw [max_self, Real.zero_rpow (by norm_num), mul_zero])
    have hright : HasDerivWithinAt (fun s : ℝ ↦ (2 / 3 : ℝ) * (max 0 s) ^ (3 / 2 : ℝ))
        0 (Ici 0) 0 := by
      have hd := ((Real.hasDerivAt_rpow_const (x := (0 : ℝ)) (p := 3 / 2)
        (Or.inr (by norm_num))).const_mul (2 / 3 : ℝ)).hasDerivWithinAt (s := Ici 0)
      norm_num at hd
      exact hd.congr (fun s hs ↦ by rw [max_eq_right hs]) (by rw [max_self])
    exact hleft.union hright
  · have hev : (fun s : ℝ ↦ (2 / 3 : ℝ) * (max 0 s) ^ (3 / 2 : ℝ)) =ᶠ[𝓝 t]
        fun s ↦ (2 / 3 : ℝ) * s ^ (3 / 2 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [max_eq_right hs.le]
    have hd := (Real.hasDerivAt_rpow_const (x := t) (p := 3 / 2) (Or.inl ht.ne')).const_mul
      (2 / 3 : ℝ)
    have hr : (2 / 3 : ℝ) * ((3 / 2 : ℝ) * t ^ (3 / 2 - 1 : ℝ)) = t ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num]; ring
    rw [hr] at hd
    rw [max_eq_right ht.le]
    exact hd.congr_of_eventuallyEq hev

/-- **Erratum 2 counterexample (`main.tex:129, 371`)**: `f(x) = (2 / 3) * (max 0 x) ^ (3 / 2)` is
continuously differentiable (`ContDiff ℝ 1`) on `ℝ` (with gradient `g(x) = Real.sqrt (max 0 x)`),
yet on the compact convex set `Set.Icc (0 : ℝ) 1`, `f` fails BOTH `HasHolderGradOn 1 L` (Lipschitz
gradient) AND `HasHolderCurvatureOn 1 L` (quadratic Taylor upper bound) for every `L : ℝ`. -/
theorem not_lsmooth_of_contDiff_on_compact_counterexample :
    let f : ℝ → ℝ := fun x ↦ (2 / 3 : ℝ) * (max 0 x) ^ (3 / 2 : ℝ)
    let g : ℝ → ℝ := fun x ↦ Real.sqrt (max 0 x)
    ContDiff ℝ 1 f ∧
      (∀ x : ℝ, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
      IsCompact (Set.Icc (0 : ℝ) 1) ∧ Convex ℝ (Set.Icc (0 : ℝ) 1) ∧
      (¬ ∃ L : ℝ, Optimization.HasHolderGradOn 1 L f g (Set.Icc (0 : ℝ) 1)) ∧
      (¬ ∃ L : ℝ, Optimization.HasHolderCurvatureOn 1 L f g (Set.Icc (0 : ℝ) 1)) := by
  intro f g
  have hderiv : ∀ x : ℝ, HasDerivAt f (g x) x := hasDerivAt_rectified_three_halves
  have hfd : ∀ x : ℝ, HasFDerivAt f (innerSL ℝ (g x)) x := fun x ↦
    (hderiv x).hasFDerivAt.congr_fderiv (by ext; simp)
  have hc1 : ContDiff ℝ 1 f := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hderiv x).differentiableAt, ?_⟩
    rw [show deriv f = g from funext fun x ↦ (hderiv x).deriv]
    exact (continuous_const.max continuous_id).sqrt
  refine ⟨hc1, hfd, isCompact_Icc, convex_Icc 0 1, ?_, ?_⟩
  · rintro ⟨L, hL⟩
    refine not_lipschitz_of_continuous_on_compact_counterexample.2.2 ⟨L.toNNReal, ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hhg := hL.norm_sub_le hy hx
    rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs] at hhg
    have hgx : g x = Real.sqrt x := by simp [g, max_eq_right hx.1]
    have hgy : g y = Real.sqrt y := by simp [g, max_eq_right hy.1]
    rw [hgx, hgy] at hhg
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal L hL.nonneg]
    exact hhg
  · rintro ⟨L, hL⟩
    let k : ℝ := max 1 (L + 2)
    have hk1 : 1 ≤ k := le_max_left _ _
    have hkL : L + 2 ≤ k := le_max_right _ _
    have hk_pos : 0 < k := zero_lt_one.trans_le hk1
    let y : ℝ := k⁻¹ ^ 2
    have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, by simpa [y] using pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hk1)⟩
    have hcurv := hL.apply_le (left_mem_Icc.2 zero_le_one) hy_mem
    have hf0 : f 0 = 0 := by simp [f]
    have hg0 : g 0 = 0 := by simp [g]
    have hfy : f y = (2 / 3 : ℝ) * k⁻¹ ^ 3 := by
      have hy0 : 0 ≤ y := by positivity
      have hrpow : y ^ (3 / 2 : ℝ) = k⁻¹ ^ 3 := by
        rw [show y = (k⁻¹) ^ 2 by rfl, ← Real.rpow_natCast (k⁻¹) 2,
          ← Real.rpow_mul (by positivity)]
        norm_num
      simp only [f, max_eq_right hy0, hrpow]
    have hnorm : ‖(0 : ℝ) - y‖ ^ (1 + (1 : ℝ)) = k⁻¹ ^ 4 := by
      rw [zero_sub, norm_neg, Real.norm_of_nonneg (by positivity : 0 ≤ y),
        show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]
      dsimp [y]; ring
    rw [hf0, hg0, inner_zero_left, zero_add, zero_add, hfy, hnorm] at hcurv
    have hmul := mul_le_mul_of_nonneg_left hcurv (by positivity : 0 ≤ k ^ 4)
    have h1 : k ^ 4 * ((2 / 3 : ℝ) * k⁻¹ ^ 3) = (2 / 3 : ℝ) * k := by field_simp [hk_pos.ne']
    have h2 : k ^ 4 * (L / (1 + 1) * k⁻¹ ^ 4) = L / 2 := by
      field_simp [hk_pos.ne']; ring
    rw [h1, h2] at hmul
    linarith

/-- **Repaired theorems for Errata 1 & 2 (`main.tex:119, 129, 371`)**:
(1) `ContDiff ℝ 1 f` on a compact set `W` implies `f` is Lipschitz on `W`;
(2) `ContDiff ℝ 2 f` on a convex compact set `W` implies `f` has Lipschitz gradient
(`HasHolderGradOn 1 L`) and quadratic Taylor bound (`HasHolderCurvatureOn 1 L`) on `W`. -/
theorem contDiff_two_convex_compact_lsmooth_or_lipschitz {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {W : Set E} (hW_conv : Convex ℝ W) (hW_comp : IsCompact W) :
    (∀ f : E → ℝ, ContDiff ℝ 1 f → ∃ M : ℝ≥0, LipschitzOnWith M f W) ∧
    (∀ (f : E → ℝ) (g : E → E), ContDiff ℝ 2 f → (∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) →
      ∃ L : ℝ, Optimization.HasHolderGradOn 1 L f g W ∧
        Optimization.HasHolderCurvatureOn 1 L f g W) := by
  refine ⟨fun f hf ↦ ?_, fun f g hf hd ↦ ?_⟩
  · rcases W.eq_empty_or_nonempty with rfl | hW_ne
    · exact ⟨0, by simp⟩
    · have hf_diff := (contDiff_one_iff_fderiv.1 hf).1
      have hf_cont := (contDiff_one_iff_fderiv.1 hf).2
      obtain ⟨x₀, _, hx₀⟩ := hW_comp.exists_isMaxOn hW_ne hf_cont.norm.continuousOn
      refine ⟨‖fderiv ℝ f x₀‖₊, lipschitzOnWith_iff_dist_le_mul.2 fun y hy x hx ↦ ?_⟩
      rw [Real.dist_eq, dist_eq_norm, ← Real.norm_eq_abs]
      exact hW_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z _ ↦ (hf_diff z).hasFDerivAt.hasFDerivWithinAt)
        (fun z hz ↦ hx₀ hz) hx hy
  · rcases W.eq_empty_or_nonempty with rfl | hW_ne
    · have hgrad : Optimization.HasHolderGradOn 1 0 f g ∅ :=
        ⟨zero_le_one, le_rfl, le_rfl, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
      exact ⟨0, hgrad, hgrad.hasHolderCurvatureOn hW_conv⟩
    · have hfd_c1 : ContDiff ℝ 1 (fderiv ℝ f) := (contDiff_succ_iff_fderiv (n := 1)).1 hf |>.2.2
      have hfd_diff := (contDiff_one_iff_fderiv.1 hfd_c1).1
      have hfd_cont := (contDiff_one_iff_fderiv.1 hfd_c1).2
      obtain ⟨x₀, _, hx₀⟩ := hW_comp.exists_isMaxOn hW_ne hfd_cont.norm.continuousOn
      let L : ℝ := ‖fderiv ℝ (fderiv ℝ f) x₀‖
      have hgrad : Optimization.HasHolderGradOn 1 L f g W := by
        refine ⟨zero_le_one, le_rfl, norm_nonneg _, fun x _ ↦ hd x, fun x hx y hy ↦ ?_⟩
        have hbd := hW_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun z _ ↦ (hfd_diff z).hasFDerivAt.hasFDerivWithinAt)
          (fun z hz ↦ hx₀ hz) hx hy
        rw [(hd y).fderiv, (hd x).fderiv, ← map_sub, innerSL_apply_norm] at hbd
        simpa only [Real.rpow_one] using hbd
      exact ⟨L, hgrad, hgrad.hasHolderCurvatureOn hW_conv⟩

end ConcreteModels

/-! ### Section 2.1: Search directions -/

section SearchDirections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Moving along a descent direction `⟪g w, d⟫ < 0` strictly decreases a differentiable objective
`F` for all sufficiently small positive stepsizes (`main.tex:206-211`). -/
theorem descent_direction_decrease {F : E → ℝ} {g : E → E} {w d : E}
    (hd : HasFDerivAt F (innerSL ℝ (g w)) w) (hdesc : IsDescentDirection g w d) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Set.Ioo 0 η₀, F (w + η • d) < F w := by
  rw [isDescentDirection_iff] at hdesc
  let φ : ℝ → ℝ := fun t ↦ F (w + t • d)
  have hpath : HasDerivAt (fun t : ℝ ↦ w + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add w
  have hφ : HasDerivAt φ ⟪g w, d⟫_ℝ 0 := by
    have hd0 : HasFDerivAt F (innerSL ℝ (g w)) (w + (0 : ℝ) • d) := by simpa using hd
    simpa [φ, Function.comp_def, innerSL_apply_apply] using hd0.comp_hasDerivAt 0 hpath
  have hlim : Filter.Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 ⟪g w, d⟫_ℝ) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hφ.hasDerivWithinAt
  have hev : ∀ᶠ η in 𝓝[>] 0, slope φ 0 η < 0 := hlim.eventually (Iio_mem_nhds hdesc)
  obtain ⟨η₀, hη₀_pos, hη₀_sub⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨η₀, hη₀_pos, fun η hη ↦ ?_⟩
  have hmem : η ∈ Metric.ball (0 : ℝ) η₀ ∩ Set.Ioi (0 : ℝ) := by
    refine ⟨?_, hη.1⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη.1]
    exact hη.2
  have hslope : slope φ 0 η < 0 := hη₀_sub hmem
  rw [slope_def_field, sub_zero] at hslope
  have hdiv : (φ η - φ 0) / η < 0 := hslope
  have hsub : φ η - φ 0 < 0 := by
    have hmul := mul_neg_of_neg_of_pos hdiv hη.1
    rwa [div_mul_cancel₀ _ hη.1.ne'] at hmul
  simpa [φ] using sub_lt_zero.1 hsub

/-- The steepest descent direction `-g w` is strictly descent with constant `c = 1`
(`main.tex:218`). -/
theorem steepest_isStrictlyDescent (g : E → E) (w : E) :
    IsStrictlyDescent g w (-g w) 1 := by
  rw [isStrictlyDescent_iff]
  refine ⟨zero_lt_one, ?_⟩
  rw [inner_neg_right, real_inner_self_eq_norm_sq, neg_one_mul]

/-- Cauchy–Schwarz optimality of the normalized steepest descent direction: for every unit vector
`d` (`‖d‖ = 1`), `-‖g w‖ ≤ ⟪g w, d⟫_ℝ` (`main.tex:220`). -/
theorem steepest_most_decrease (g : E → E) (w d : E) (hd : ‖d‖ = 1) :
    -‖g w‖ ≤ ⟪g w, d⟫_ℝ := by
  have h := (abs_le.1 (abs_real_inner_le_norm (g w) d)).1
  simpa [hd] using h

/-- Inner-product bound for inexact Newton directions `‖B d + g w‖ ≤ c ‖d‖`
(`main.tex:234`). -/
theorem inexact_newton_angle {B : E →L[ℝ] E} {g : E → E} {w d : E} {c : ℝ}
    (h : IsApproxNewtonDir B g w d c) :
    ⟪g w, d⟫_ℝ ≤ -⟪B d, d⟫_ℝ + c * ‖d‖ ^ 2 := by
  rw [isApproxNewtonDir_iff] at h
  have hcs : ⟪B d + g w, d⟫_ℝ ≤ ‖B d + g w‖ * ‖d‖ := real_inner_le_norm _ _
  have hbd : ‖B d + g w‖ * ‖d‖ ≤ (c * ‖d‖) * ‖d‖ :=
    mul_le_mul_of_nonneg_right h.2 (norm_nonneg d)
  rw [inner_add_left] at hcs
  linarith [show (c * ‖d‖) * ‖d‖ = c * ‖d‖ ^ 2 by ring]

end SearchDirections

/-! ### Sections 2.3 & 2.5: Proximal operators and dual averaging -/

section ProximalAndDualAveraging

/-- The proximal operator of the indicator of a nonempty closed convex set `W` coincides with the
Hilbert metric projection onto `W` (`main.tex:296`). -/
theorem proximalMap_indicator_eq_hilbertProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {W : Set H} [DecidablePred (· ∈ W)]
    (hne : W.Nonempty) (hclosed : IsClosed W) (hconv : Convex ℝ W) {γ : ℝ≥0} (hγ : 0 < γ)
    (w : H) :
    TauCeti.proximalMap (fun z ↦ if z ∈ W then (0 : EReal) else ⊤) γ w =
      GameTheory.hilbertProjection W hne hclosed.isComplete hconv w := by
  have hfun : (fun z : H ↦ if z ∈ W then (0 : EReal) else ⊤) =
      VariationalAnalysis.charIndicator W := by
    ext z; by_cases hz : z ∈ W <;> simp [hz]
  rw [hfun]
  have hprop : TauCeti.IsProper (VariationalAnalysis.charIndicator W) := by
    simpa [← hfun] using TauCeti.isProper_ite hne (fun _ ↦ (0 : ℝ))
  have hepi : Convex ℝ {p : H × ℝ | VariationalAnalysis.charIndicator W p.1 ≤ p.2} :=
    VariationalAnalysis.convex_epigraph_charIndicator_iff.2 hconv
  have hlsc : LowerSemicontinuous (VariationalAnalysis.charIndicator W) :=
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 hclosed
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop hepi hlsc hγ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hprop hepi hγ,
    VariationalAnalysis.mem_subdifferential_charIndicator_iff]
  refine ⟨GameTheory.hilbertProjection_mem W hne hclosed.isComplete hconv w, fun z hz ↦ ?_⟩
  rw [innerₗ_apply_apply, real_inner_smul_right, real_inner_comm]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (NNReal.coe_nonneg γ))
    (GameTheory.inner_hilbertProjection_le_zero hne hclosed.isComplete hconv w hz)

/-- **Moreau's proximal decomposition identity** (`main.tex:306`):
`prox_{γ φ}(w) = w - γ • prox_{γ⁻¹ φ⋆}(γ⁻¹ • w)`. -/
theorem proximalMap_moreau_identity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {γ : ℝ≥0} (hγ : 0 < γ) (w : H) :
    TauCeti.proximalMap φ γ w =
      w - (γ : ℝ) • TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ H) φ) γ⁻¹
        ((γ : ℝ)⁻¹ • w) := by
  have h := TauCeti.eq_proximalMap_add_smul_proximalMap_fenchelConjugate hφ hconv hlsc hγ w
  exact eq_sub_of_add_eq h.symm

private lemma convex_epigraph_coe_of_convexOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g) :
    Convex ℝ {p : E × ℝ | (g p.1 : EReal) ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at hp hq ⊢
  have h1 := hg.2 (mem_univ p.1) (mem_univ q.1) ha hb hab
  simp only [smul_eq_mul] at h1
  linarith [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb]

/-- First-order optimality characterization of the proximal operator of a convex differentiable
real-valued function `g` (`main.tex:309`): `z = prox_{γ g}(w) ↔ ∇g(z) + γ⁻¹ • (z - w) = 0`. -/
theorem proximalMap_diff_optimality_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {g : H → ℝ} {gradG : H → H} (hg_conv : ConvexOn ℝ Set.univ g)
    (hg_deriv : ∀ z : H, HasFDerivAt g (innerSL ℝ (gradG z)) z) {γ : ℝ≥0} (hγ : 0 < γ)
    (w z : H) :
    z = TauCeti.proximalMap (fun y ↦ (g y : EReal)) γ w ↔
      gradG z + (γ : ℝ)⁻¹ • (z - w) = 0 := by
  let φ : H → EReal := fun y ↦ (g y : EReal)
  have hprop : TauCeti.IsProper φ := TauCeti.isProper_coe g
  have hepi : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2} := convex_epigraph_coe_of_convexOn hg_conv
  have hlsc : LowerSemicontinuous φ :=
    (continuous_coe_real_ereal.comp
      (continuous_iff_continuousAt.2 fun x ↦ (hg_deriv x).continuousAt)).lowerSemicontinuous
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop hepi hlsc hγ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hprop hepi hγ]
  have hsub_iff : ∀ v : H, v ∈ TauCeti.subdifferential (innerₗ H) φ z ↔ v = gradG z := fun v ↦ by
    rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H)
      (fun x ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _)]
    simp only [EReal.toReal_coe, innerₗ_apply_apply]
    constructor
    · intro hle
      let d : H := v - gradG z
      let ψ : ℝ → ℝ := fun t ↦ g (z + t • d)
      have hpath : HasDerivAt (fun t : ℝ ↦ z + t • d) d 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add z
      have hψ : HasDerivAt ψ ⟪gradG z, d⟫_ℝ 0 := by
        have hd0 : HasFDerivAt g (innerSL ℝ (gradG z)) (z + (0 : ℝ) • d) := by
          simpa using hg_deriv z
        simpa [ψ, Function.comp_def, innerSL_apply_apply] using hd0.comp_hasDerivAt 0 hpath
      have hlim := ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hψ.hasDerivWithinAt)
      have hge : ∀ᶠ t in 𝓝[>] (0 : ℝ), ⟪v, d⟫_ℝ ≤ slope ψ 0 t := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have htz := hle (z + t • d) (EReal.coe_ne_top _)
        rw [add_sub_cancel_left, real_inner_smul_left, real_inner_comm v d] at htz
        rw [slope_def_field, sub_zero]
        simpa [ψ] using (le_div_iff₀ (Set.mem_Ioi.1 ht)).2 (by linarith)
      have hin : ⟪v, d⟫_ℝ ≤ ⟪gradG z, d⟫_ℝ := ge_of_tendsto hlim hge
      have hsq : ‖d‖ ^ 2 ≤ 0 := by
        rw [← real_inner_self_eq_norm_sq]
        change ⟪v - gradG z, d⟫_ℝ ≤ 0
        rw [inner_sub_left]; linarith
      exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))))
    · rintro rfl y _
      rw [real_inner_comm]
      exact hg_conv.add_inner_le_of_hasFDerivAt (hg_deriv z) y
  rw [hsub_iff, show w - z = -(z - w) by abel, smul_neg, neg_eq_iff_add_eq_zero]
  exact ⟨fun h ↦ by rw [add_comm, h], fun h ↦ by rw [add_comm]; exact h⟩

private lemma coe_finset_sum_ereal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, (f i : EReal)) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih, EReal.coe_add]

/-- **Separable proximal decomposition on `EuclideanSpace ℝ (Fin p)`** (`main.tex:303`): for a
coordinate-wise convex separable regularizer `∑ j, (g j (w j) : EReal)`, the `j`-th coordinate of
`proximalMap` is the 1D proximal map of `g j`. -/
theorem proximalMap_separable_piLp {p : ℕ} (g : Fin p → ℝ → ℝ)
    (hg_conv : ∀ j : Fin p, ConvexOn ℝ Set.univ (g j)) {γ : ℝ≥0} (hγ : 0 < γ)
    (w : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    TauCeti.proximalMap (fun z : EuclideanSpace ℝ (Fin p) ↦ ∑ i : Fin p, (g i (z i) : EReal)) γ
        w j =
      TauCeti.proximalMap (fun s : ℝ ↦ (g j s : EReal)) γ (w j) := by
  let Φ : EuclideanSpace ℝ (Fin p) → EReal := fun z ↦ ∑ i : Fin p, (g i (z i) : EReal)
  have hΦ_eq : Φ = fun z ↦ ((∑ i : Fin p, g i (z i) : ℝ) : EReal) :=
    funext fun z ↦ coe_finset_sum_ereal Finset.univ fun i ↦ g i (z i)
  have hprop : TauCeti.IsProper Φ := by rw [hΦ_eq]; exact TauCeti.isProper_coe _
  have hconv_sum :
      ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin p) ↦ ∑ i : Fin p, g i (z i)) :=
    convexOn_sum_univ convex_univ fun i ↦
      (hg_conv i).comp_linearMap (EuclideanSpace.proj i).toLinearMap
  have hepi : Convex ℝ {q : EuclideanSpace ℝ (Fin p) × ℝ | Φ q.1 ≤ q.2} := by
    rw [hΦ_eq]; exact convex_epigraph_coe_of_convexOn hconv_sum
  have hcont_sum : ∀ s : Finset (Fin p),
      Continuous (fun z : EuclideanSpace ℝ (Fin p) ↦ ∑ i ∈ s, g i (z i)) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons i s _ ih =>
      simp only [Finset.sum_cons]
      have hi_cont : Continuous (g i) :=
        continuousOn_univ.1 (ConvexOn.continuousOn isOpen_univ (hg_conv i))
      exact (hi_cont.comp (PiLp.continuous_apply 2 _ i)).add ih
  have hlsc : LowerSemicontinuous Φ := by
    rw [hΦ_eq]
    exact (continuous_coe_real_ereal.comp (hcont_sum Finset.univ)).lowerSemicontinuous
  let pStar : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 fun i ↦
    TauCeti.proximalMap (fun s : ℝ ↦ (g i s : EReal)) γ (w i)
  have hp_mem : pStar ∈ TauCeti.moreauYosidaResolvent Φ γ w := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff]
    refine ⟨edist_ne_top _ _, fun z _ ↦ ?_⟩
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ, dist_eq_norm, dist_eq_norm, hΦ_eq,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hsplit : ∀ v : EuclideanSpace ℝ (Fin p),
        (∑ i : Fin p, g i (v i)) + ‖w - v‖ ^ 2 / (2 * (γ : ℝ)) =
          ∑ i : Fin p, (g i (v i) + (w i - v i) ^ 2 / (2 * (γ : ℝ))) := fun v ↦ by
      rw [PiLp.norm_sq_eq_of_L2, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs]
    rw [hsplit pStar, hsplit z]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi_prop : TauCeti.IsProper (fun s : ℝ ↦ (g i s : EReal)) := TauCeti.isProper_coe _
    have hi_epi : Convex ℝ {q : ℝ × ℝ | (g i q.1 : EReal) ≤ q.2} :=
      convex_epigraph_coe_of_convexOn (hg_conv i)
    have hi_lsc : LowerSemicontinuous (fun s : ℝ ↦ (g i s : EReal)) :=
      (continuous_coe_real_ereal.comp
        (continuousOn_univ.1 (ConvexOn.continuousOn isOpen_univ (hg_conv i)))).lowerSemicontinuous
    have hi_res := TauCeti.proximalMap_mem_moreauYosidaResolvent hi_prop hi_epi hi_lsc hγ (w i)
    have hi_le := (TauCeti.mem_moreauYosidaResolvent_iff.1 hi_res).2 (z i) (edist_ne_top _ _)
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ, dist_eq_norm, dist_eq_norm,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hi_le
    simpa [pStar, Real.norm_eq_abs, sq_abs] using hi_le
  have hp_eq : pStar = TauCeti.proximalMap Φ γ w :=
    (TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop hepi hlsc hγ).2 hp_mem
  rw [← hp_eq]

/-- **Dual averaging unique minimizer characterization** (`\eqref{eq:dual_averg}`,
`main.tex:342, 348`): for `η t > 0`, `w` minimizes `dualAvgObj w0 g γ (η t) t` over `Set.univ`
if and only if `w = dualAvgClosedForm w0 g γ η t`. -/
theorem dualAvgObj_isMinOn_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w0 : E) (g : ℕ → E) (γ η : ℕ → ℝ) (t : ℕ) (hη : 0 < η t) (w : E) :
    IsMinOn (dualAvgObj w0 g γ (η t) t) Set.univ w ↔
      w = dualAvgClosedForm w0 g γ η t := by
  let S : E := ∑ j ∈ Finset.range (t + 1), γ j • g j
  let wStar : E := dualAvgClosedForm w0 g γ η t
  have hcomplete : ∀ v : E, dualAvgObj w0 g γ (η t) t v =
      dualAvgObj w0 g γ (η t) t wStar + 1 / (2 * η t) * ‖v - wStar‖ ^ 2 := fun v ↦ by
    have hsum_inner : ∑ j ∈ Finset.range (t + 1), γ j * ⟪g j, v⟫_ℝ = ⟪S, v⟫_ℝ := by
      simp only [S, sum_inner, real_inner_smul_left]
    have hsum_star : ∑ j ∈ Finset.range (t + 1), γ j * ⟪g j, wStar⟫_ℝ = ⟪S, wStar⟫_ℝ := by
      simp only [S, sum_inner, real_inner_smul_left]
    have hwStar_diff : wStar - w0 = -(η t • S) := by
      simp [wStar, dualAvgClosedForm_def, S]
    have hnsq : ‖v - w0‖ ^ 2 =
        ‖v - wStar‖ ^ 2 - 2 * η t * ⟪S, v - wStar⟫_ℝ + η t ^ 2 * ‖S‖ ^ 2 := by
      have hvw : v - w0 = (v - wStar) - η t • S := by
        calc v - w0 = (v - wStar) + (wStar - w0) := by abel
          _ = (v - wStar) - η t • S := by rw [hwStar_diff]; abel
      rw [hvw, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (v - wStar) S,
        norm_smul, Real.norm_of_nonneg hη.le, mul_pow]
      ring
    have hnsq_star : ‖wStar - w0‖ ^ 2 = η t ^ 2 * ‖S‖ ^ 2 := by
      rw [hwStar_diff, norm_neg, norm_smul, Real.norm_of_nonneg hη.le, mul_pow]
    simp only [dualAvgObj_def, hsum_inner, hsum_star, hnsq, hnsq_star]
    have hη_ne : η t ≠ 0 := hη.ne'
    have hinner_split : ⟪S, v⟫_ℝ - ⟪S, wStar⟫_ℝ = ⟪S, v - wStar⟫_ℝ :=
      (inner_sub_right S v wStar).symm
    field_simp
    linear_combination 2 * η t * hinner_split
  constructor
  · intro hmin
    have hle : dualAvgObj w0 g γ (η t) t w ≤ dualAvgObj w0 g γ (η t) t wStar :=
      hmin (mem_univ wStar)
    rw [hcomplete w] at hle
    have hpos : 0 < 1 / (2 * η t) := by positivity
    have hsq0 : ‖w - wStar‖ ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _))))
  · rintro rfl v _
    change dualAvgObj w0 g γ (η t) t wStar ≤ dualAvgObj w0 g γ (η t) t v
    rw [hcomplete v]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _))

/-- Constant-stepsize equivalence between Euclidean dual averaging and gradient descent
(`main.tex:349-350`): both the 1-step recurrence `w^{t+1} = w^t - (ηc * γ (t+1)) • g (t+1)` and
the trajectory identification with `steepestDescentSeq` (up to the index convention
`dualAvgClosedForm ... t = w^{t+1}`). -/
theorem dualAvgClosedForm_const_eta_eq_gd {E : Type*} [AddCommGroup E] [Module ℝ E]
    (w0 : E) (g : ℕ → E) (γ : ℕ → ℝ) (ηc : ℝ) :
    (∀ t : ℕ, dualAvgClosedForm w0 g γ (fun _ ↦ ηc) (t + 1) =
        dualAvgClosedForm w0 g γ (fun _ ↦ ηc) t - (ηc * γ (t + 1)) • g (t + 1)) ∧
    (∀ (gradF : E → E) (t : ℕ),
      dualAvgClosedForm w0
          (fun k ↦ gradF (steepestDescentSeq gradF (fun j ↦ ηc * γ j) w0 k))
          γ (fun _ ↦ ηc) t =
        steepestDescentSeq gradF (fun j ↦ ηc * γ j) w0 (t + 1)) := by
  have hstep : ∀ (gSeq : ℕ → E) (t : ℕ),
      dualAvgClosedForm w0 gSeq γ (fun _ ↦ ηc) (t + 1) =
        dualAvgClosedForm w0 gSeq γ (fun _ ↦ ηc) t - (ηc * γ (t + 1)) • gSeq (t + 1) :=
    fun gSeq t ↦ by
      simp only [dualAvgClosedForm_def, Finset.sum_range_succ, smul_add, smul_smul]
      abel
  refine ⟨hstep g, fun gradF t ↦ ?_⟩
  induction t with
  | zero =>
    simp [dualAvgClosedForm_def, steepestDescentSeq_succ, steepestDescentSeq_zero, smul_smul]
  | succ t ih =>
    rw [hstep (fun k ↦ gradF (steepestDescentSeq gradF (fun j ↦ ηc * γ j) w0 k)) t, ih,
      ← steepestDescentSeq_succ]

end ProximalAndDualAveraging

/-! ### Section 2.6: Structure assumptions and equivalences -/

section StructureEquivalences

/-- The smoothed `ℓ₁`-norm approximation `smoothedNormObj ε` is `Real.sqrt p`-Lipschitz on
`EuclideanSpace ℝ (Fin p)` (`main.tex:363`). -/
theorem smoothedNormObj_isLipschitz {p : ℕ} (ε : ℝ) :
    IsLipschitzObj (Real.sqrt p) (smoothedNormObj (p := p) ε) := by
  rw [isLipschitzObj_iff]
  intro w w'
  rw [smoothedNormObj_def, smoothedNormObj_def, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∑ j : Fin p, |Real.sqrt (w j ^ 2 + ε ^ 2) - Real.sqrt (w' j ^ 2 + ε ^ 2)| ≤
      ∑ j : Fin p, |w j - w' j| := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simpa [Optimization.smoothedNorm_def, add_comm, Real.norm_eq_abs] using
      Optimization.abs_smoothedNorm_sub_le (sq_nonneg ε) (w j) (w' j)
  refine hterm.trans ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p))
    (fun _ ↦ (1 : ℝ)) (fun j ↦ |w j - w' j|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hnorm_sq : ∑ j : Fin p, (w j - w' j) ^ 2 = ‖w - w'‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm_sq] at hcs
  have hsq : (∑ j : Fin p, |w j - w' j|) ^ 2 ≤ (Real.sqrt p * ‖w - w'‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]; exact hcs
  exact (sq_le_sq₀ (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1 hsq

/-- Global `M`-Lipschitz continuity is equivalent to `‖g w‖ ≤ M` everywhere for differentiable
objectives (assuming `0 ≤ M` for the `Subsingleton E` edge case, `main.tex:364`). -/
theorem isLipschitzObj_iff_norm_grad_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℝ} (hM : 0 ≤ M) {F : E → ℝ} {g : E → E}
    (hd : ∀ w : E, HasFDerivAt F (innerSL ℝ (g w)) w) :
    IsLipschitzObj M F ↔ ∀ w : E, ‖g w‖ ≤ M := by
  rw [isLipschitzObj_iff]
  constructor
  · intro hLip w
    by_cases hgw : g w = 0
    · simpa [hgw] using hM
    · have hpos : 0 < ‖g w‖ := norm_pos_iff.2 hgw
      let φ : ℝ → ℝ := fun t ↦ F (w + t • g w)
      have hpath : HasDerivAt (fun t : ℝ ↦ w + t • g w) (g w) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (g w)).const_add w
      have hφ : HasDerivAt φ (‖g w‖ ^ 2) 0 := by
        have hd0 : HasFDerivAt F (innerSL ℝ (g w)) (w + (0 : ℝ) • g w) := by simpa using hd w
        simpa [φ, Function.comp_def, innerSL_apply_apply, real_inner_self_eq_norm_sq] using
          hd0.comp_hasDerivAt 0 hpath
      have hlim := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hφ.hasDerivWithinAt
      have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope φ 0 t ≤ M * ‖g w‖ := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht_pos : 0 < t := Set.mem_Ioi.1 ht
        have hlt := hLip (w + t • g w) w
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le] at hlt
        rw [slope_def_field, sub_zero]
        dsimp only [φ]
        rw [zero_smul, add_zero]
        exact (div_le_iff₀ ht_pos).2 ((le_abs_self _).trans (hlt.trans (le_of_eq (by ring))))
      have hsq : ‖g w‖ ^ 2 ≤ M * ‖g w‖ := le_of_tendsto hlim hle
      exact le_of_mul_le_mul_right (by simpa [sq] using hsq) hpos
  · intro hbd w w'
    have hderiv : ∀ x ∈ Set.univ, HasFDerivWithinAt F (innerSL ℝ (g x)) Set.univ x := fun x _ ↦
      (hd x).hasFDerivWithinAt
    have hbound : ∀ x ∈ Set.univ, ‖innerSL ℝ (g x)‖ ≤ M := fun x _ ↦ by
      rw [innerSL_apply_norm]; exact hbd x
    simpa only [Real.norm_eq_abs] using
      convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbound
        (mem_univ w') (mem_univ w)

/-- Version of `isLipschitzObj_iff_norm_grad_le` on nontrivial spaces without an explicit `0 ≤ M`
assumption. -/
theorem isLipschitzObj_iff_norm_grad_le_of_nontrivial {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] {M : ℝ} {F : E → ℝ} {g : E → E}
    (hd : ∀ w : E, HasFDerivAt F (innerSL ℝ (g w)) w) :
    IsLipschitzObj M F ↔ ∀ w : E, ‖g w‖ ≤ M := by
  refine ⟨fun hLip ↦ ?_, fun hbd ↦ (isLipschitzObj_iff_norm_grad_le
    ((norm_nonneg (g 0)).trans (hbd 0)) hd).2 hbd⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hM : 0 ≤ M := by
    have h0 := (abs_nonneg _).trans (isLipschitzObj_iff.1 hLip v 0)
    rw [sub_zero] at h0
    exact nonneg_of_mul_nonneg_left h0 (norm_pos_iff.2 hv)
  exact (isLipschitzObj_iff_norm_grad_le hM hd).1 hLip

/-- GLM finite-sum smoothness (`main.tex:378`): if each scalar loss `ℓ_i` is `L_i`-smooth, then
`glmFiniteSumObj ell X y` is `L`-smooth with `L = n⁻¹ * ∑ i, L_i * ‖X i‖ ^ 2`. -/
theorem glmFiniteSum_isLSmooth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {ell ell' : Fin n → ℝ → ℝ} {L_i : Fin n → ℝ}
    (hell : ∀ i : Fin n, ∀ t : ℝ, HasDerivAt (ell i) (ell' i t) t)
    (hLip : ∀ i : Fin n, 0 ≤ L_i i ∧ ∀ s t : ℝ, |ell' i s - ell' i t| ≤ L_i i * |s - t|)
    (X : Fin n → E) (y : Fin n → ℝ) :
    TauCeti.HasLipschitzGrad ((n : ℝ)⁻¹ * ∑ i : Fin n, L_i i * ‖X i‖ ^ 2)
      (glmFiniteSumObj ell X y)
      (fun w ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, ell' i (⟪X i, w⟫_ℝ - y i) • X i) := by
  refine ⟨mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hLip i).1 (sq_nonneg _)),
    fun w ↦ ?_, fun w w' ↦ ?_⟩
  · have hterm : ∀ i : Fin n,
        HasFDerivAt (fun v : E ↦ ell i (⟪X i, v⟫_ℝ - y i))
          (innerSL ℝ (ell' i (⟪X i, w⟫_ℝ - y i) • X i)) w := fun i ↦ by
      have hlin : HasFDerivAt (fun v : E ↦ ⟪X i, v⟫_ℝ - y i) (innerSL ℝ (X i)) w :=
        (innerSL ℝ (X i)).hasFDerivAt.sub_const (y i)
      refine ((hell i _).comp_hasFDerivAt w hlin).congr_fderiv ?_
      ext h
      simp [innerSL_apply_apply]
    have hfn : glmFiniteSumObj ell X y =
        fun v : E ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ell i (⟪X i, v⟫_ℝ - y i) :=
      funext fun v ↦ glmFiniteSumObj_def ell X y v
    rw [hfn]
    refine ((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i).const_mul (n : ℝ)⁻¹
      ).congr_fderiv ?_
    ext h
    simp [innerSL_apply_apply]
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)),
      ← Finset.sum_sub_distrib]
    have hsum_le : ‖∑ i : Fin n, (ell' i (⟪X i, w⟫_ℝ - y i) • X i -
        ell' i (⟪X i, w'⟫_ℝ - y i) • X i)‖ ≤
        (∑ i : Fin n, L_i i * ‖X i‖ ^ 2) * ‖w - w'‖ := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i : Fin n, ‖ell' i (⟪X i, w⟫_ℝ - y i) • X i -
              ell' i (⟪X i, w'⟫_ℝ - y i) • X i‖
          = ∑ i : Fin n, |ell' i (⟪X i, w⟫_ℝ - y i) - ell' i (⟪X i, w'⟫_ℝ - y i)| * ‖X i‖ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← sub_smul, norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ i : Fin n, (L_i i * |⟪X i, w - w'⟫_ℝ|) * ‖X i‖ := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              gcongr
              simpa [inner_sub_right] using
                (hLip i).2 (⟪X i, w⟫_ℝ - y i) (⟪X i, w'⟫_ℝ - y i)
        _ ≤ ∑ i : Fin n, (L_i i * (‖X i‖ * ‖w - w'‖)) * ‖X i‖ := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              gcongr
              · exact (hLip i).1
              · exact abs_real_inner_le_norm _ _
        _ = (∑ i : Fin n, L_i i * ‖X i‖ ^ 2) * ‖w - w'‖ := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
    calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, _‖
        ≤ (n : ℝ)⁻¹ * ((∑ i : Fin n, L_i i * ‖X i‖ ^ 2) * ‖w - w'‖) := by gcongr
      _ = ((n : ℝ)⁻¹ * ∑ i : Fin n, L_i i * ‖X i‖ ^ 2) * ‖w - w'‖ := by ring

/-- Quadratic Taylor sandwich `\eqref{eq:L_smoothness2}` (`main.tex:383`). -/
theorem isLSmooth_quad_sandwich {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {F : E → ℝ} {g : E → E} (h : TauCeti.HasLipschitzGrad L F g) (w w' : E) :
    |F w' - F w - ⟪g w, w' - w⟫_ℝ| ≤ L / 2 * ‖w' - w‖ ^ 2 :=
  h.abs_sub_sub_inner_le w w'

/-- **Baillon–Haddad cocoercivity** and Bregman lower bound (`main.tex:386`) for convex `L`-smooth
objectives (valid for all `L ≥ 0`, with strict Bregman form for `0 < L`). -/
theorem convex_isLSmooth_cocoercive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {F : E → ℝ} {g : E → E} (hf : ConvexOn ℝ Set.univ F)
    (hsmooth : TauCeti.HasLipschitzGrad L F g) :
    (∀ w w' : E, ‖g w - g w'‖ ^ 2 ≤ L * ⟪g w - g w', w - w'⟫_ℝ) ∧
      (0 < L → ∀ w w' : E,
        1 / (2 * L) * ‖g w' - g w‖ ^ 2 ≤ F w' - F w - ⟪g w, w' - w⟫_ℝ) := by
  refine ⟨fun w w' ↦ ?_, fun hL w w' ↦ TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hL hf
    hsmooth.hasFDerivAt hsmooth.apply_le_add_inner_add_div_norm_sq w w'⟩
  rcases hsmooth.nonneg.eq_or_lt with hL0 | hLpos
  · have hlip := hsmooth.lipschitz w w'
    rw [← hL0, zero_mul, norm_le_zero_iff] at hlip
    simp [hlip, ← hL0]
  · exact TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound hLpos hf hsmooth.hasFDerivAt
      hsmooth.apply_le_add_inner_add_div_norm_sq w w'

/-- Endpoint characterizations of Hölder smoothness (`main.tex:387-388`):
(1) `ν = 1` on `Set.univ` coincides with `TauCeti.HasLipschitzGrad L F g`;
(2) bounded gradients `‖g w‖ ≤ M` give `(0, 2 * M)`-Hölder smoothness (`ν = 0`). -/
theorem isHolderSmooth_one_and_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {g : E → E} :
    (∀ L : ℝ, Optimization.HasHolderGradOn 1 L F g Set.univ ↔ TauCeti.HasLipschitzGrad L F g) ∧
    (∀ M : ℝ, 0 ≤ M → (∀ w : E, HasFDerivAt F (innerSL ℝ (g w)) w) → (∀ w : E, ‖g w‖ ≤ M) →
      Optimization.HasHolderGradOn 0 (2 * M) F g Set.univ) := by
  refine ⟨fun L ↦ ⟨fun h ↦ ⟨h.nonneg, fun x ↦ h.hasFDerivAt (mem_univ x), fun x y ↦ ?_⟩,
      fun h ↦ Optimization.HasHolderGradOn.of_hasLipschitzGrad h⟩,
    fun M hM hd hbd ↦ ⟨le_rfl, zero_le_one, by positivity, fun x _ ↦ hd x, fun x _ y _ ↦ ?_⟩⟩
  · simpa only [Real.rpow_one] using h.norm_sub_le (mem_univ y) (mem_univ x)
  · rw [Real.rpow_zero, mul_one]
    exact (norm_sub_le (g y) (g x)).trans (by linarith [hbd y, hbd x])

/-- Strong convexity (`IsMuConvex μ F g`, `0 < μ`) implies the Polyak–Łojasiewicz (gradient
dominance) condition with parameter `μ` (`σ = 1 / (2 * μ)`, `main.tex:408`). -/
theorem isMuConvex_pos_implies_pl {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : ℝ} (hμ : 0 < μ) {F : E → ℝ} {g : E → E} (hconv : IsMuConvex μ F g)
    {wStar : E} (hmin : IsMinOn F Set.univ wStar) :
    TauCeti.IsPolyakLojasiewicz μ (F wStar) F g := by
  rw [isMuConvex_iff] at hconv
  refine ⟨hμ, fun w ↦ ⟨hmin (mem_univ w), ?_⟩⟩
  have h1 := hconv w wStar
  have hsq : 0 ≤ μ / 2 * ‖(w - wStar) - μ⁻¹ • g w‖ ^ 2 := by positivity
  have hexp : ‖(w - wStar) - μ⁻¹ • g w‖ ^ 2 =
      ‖w - wStar‖ ^ 2 - 2 * μ⁻¹ * ⟪g w, w - wStar⟫_ℝ + μ⁻¹ ^ 2 * ‖g w‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (w - wStar) (g w), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hμ.le), mul_pow]
    ring
  have hid : μ / 2 * ‖(w - wStar) - μ⁻¹ • g w‖ ^ 2 =
      μ / 2 * ‖w - wStar‖ ^ 2 - ⟪g w, w - wStar⟫_ℝ + (2 * μ)⁻¹ * ‖g w‖ ^ 2 := by
    rw [hexp]; field_simp [hμ.ne']
  have hinner : -⟪g w, wStar - w⟫_ℝ = ⟪g w, w - wStar⟫_ℝ := by
    rw [show wStar - w = -(w - wStar) by abel, inner_neg_right, neg_neg]
  rw [norm_sub_rev wStar w] at h1
  have hdom : F w - F wStar ≤ (2 * μ)⁻¹ * ‖g w‖ ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hdom (by positivity : 0 ≤ 2 * μ)
  rwa [← mul_assoc, mul_inv_cancel₀ (by positivity : 2 * μ ≠ 0), one_mul] at hmul

/-- Nonconvex Polyak–Łojasiewicz witness (`main.tex:409`): `TauCeti.plNonconvexWitness` is
`1 / 32`-PL yet fails convexity on `Set.univ`. -/
theorem plNonconvexWitness_isPolyakLojasiewicz_and_nonconvex :
    TauCeti.IsPolyakLojasiewicz (1 / 32) 0 TauCeti.plNonconvexWitness
        (fun t ↦ 2 * t + 3 * Real.sin (2 * t)) ∧
      ¬ ConvexOn ℝ Set.univ TauCeti.plNonconvexWitness :=
  ⟨TauCeti.isPolyakLojasiewicz_plNonconvexWitness, TauCeti.not_convexOn_plNonconvexWitness⟩

/-- Equivalence of `μ`-strong convexity and order-`2` Hölder uniform convexity
(`main.tex:417`). -/
theorem isMuConvex_eq_holderUniformConvex_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ : ℝ) (F : E → ℝ) (g : E → E) :
    IsMuConvex μ F g ↔ IsHolderUniformConvex μ 2 F g := by
  simp only [isMuConvex_iff, isHolderUniformConvex_iff, Real.rpow_two]

/-- `μ`-convexity implies `μ`-star strong convexity at any point `wStar` (`main.tex:418`). -/
theorem isMuConvex_implies_starStronglyConvex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : ℝ} {F : E → ℝ} {g : E → E}
    (h : IsMuConvex μ F g) (wStar : E) :
    IsStarStronglyConvex μ F g wStar := by
  rw [isMuConvex_iff] at h
  rw [isStarStronglyConvex_iff]
  exact fun w' ↦ h wStar w'

/-- Order-`2` sharpness (`IsSharpAt γ 2`) coincides with quadratic growth (`HasQuadraticGrowth γ`,
`main.tex:423-425`). -/
theorem isSharpAt_two_iff_quadraticGrowth {E : Type*} [SeminormedAddCommGroup E]
    (γ : ℝ) (F : E → ℝ) (wStar : E) :
    IsSharpAt γ 2 F wStar ↔ HasQuadraticGrowth γ F wStar := by
  simp only [isSharpAt_iff, hasQuadraticGrowth_iff, Real.rpow_two]

/-- Strong convexity implies quadratic growth at any minimizer `wStar` (`main.tex:426`). -/
theorem isMuConvex_pos_implies_quadraticGrowth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : ℝ} {F : E → ℝ} {g : E → E}
    (hconv : IsMuConvex μ F g) {wStar : E} (hmin : IsMinOn F Set.univ wStar)
    (hd : HasFDerivAt F (innerSL ℝ (g wStar)) wStar) :
    HasQuadraticGrowth μ F wStar := by
  have hg0 : g wStar = 0 := by
    have hloc : IsLocalMin F wStar := Filter.Eventually.of_forall fun y ↦ hmin (mem_univ y)
    exact innerSL_inj.1 ((IsLocalMin.hasFDerivAt_eq_zero hloc hd).trans (map_zero _).symm)
  rw [hasQuadraticGrowth_iff]
  rw [isMuConvex_iff] at hconv
  intro w
  have h1 := hconv wStar w
  rw [hg0, inner_zero_left, add_zero] at h1
  linarith

/-- For convex differentiable objectives, quadratic growth (`HasQuadraticGrowth γ`) with `0 < γ`
implies the error bound `HasErrorBound (2 / γ) g wStar` (`main.tex:429-430`). -/
theorem quadraticGrowth_convex_implies_errorBound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {γ : ℝ} (hγ : 0 < γ) {F : E → ℝ} {g : E → E}
    (hconv : IsMuConvex 0 F g) {wStar : E} (hqg : HasQuadraticGrowth γ F wStar) :
    HasErrorBound (2 / γ) g wStar := by
  rw [hasErrorBound_iff]
  rw [isMuConvex_iff] at hconv
  rw [hasQuadraticGrowth_iff] at hqg
  intro w
  by_cases hw : w = wStar
  · subst hw; simp only [sub_self, norm_zero]; positivity
  · have hpos : 0 < ‖w - wStar‖ := norm_pos_iff.2 (sub_ne_zero.2 hw)
    have hgrow := hqg w
    have htan := hconv w wStar
    simp only [zero_div, zero_mul, add_zero] at htan
    have hcs : F w - F wStar ≤ ‖g w‖ * ‖w - wStar‖ := by
      have hin : -⟪g w, wStar - w⟫_ℝ = ⟪g w, w - wStar⟫_ℝ := by
        rw [show wStar - w = -(w - wStar) by abel, inner_neg_right, neg_neg]
      linarith [real_inner_le_norm (g w) (w - wStar)]
    have hquad : γ / 2 * ‖w - wStar‖ ^ 2 ≤ ‖g w‖ * ‖w - wStar‖ := hgrow.trans hcs
    have hlin : γ / 2 * ‖w - wStar‖ ≤ ‖g w‖ :=
      le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hquad) hpos
    have hmul := mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ 2 / γ)
    rwa [← mul_assoc, show (2 / γ) * (γ / 2) = 1 by field_simp [hγ.ne'], one_mul] at hmul

/-- Nonconvex quadratic-growth witness (`main.tex:427`): `TauCeti.plNonconvexWitness` satisfies
`HasQuadraticGrowth 2` at `0` while failing convexity on `Set.univ`. -/
theorem not_convex_but_quadraticGrowth_witness :
    HasQuadraticGrowth 2 TauCeti.plNonconvexWitness 0 ∧
      ¬ ConvexOn ℝ Set.univ TauCeti.plNonconvexWitness := by
  rw [hasQuadraticGrowth_iff]
  refine ⟨fun t ↦ ?_, TauCeti.not_convexOn_plNonconvexWitness⟩
  simp only [TauCeti.plNonconvexWitness_def, Real.sin_zero, sub_zero, Real.norm_eq_abs, sq_abs]
  linarith [sq_nonneg (Real.sin t)]

end StructureEquivalences

end Papers.arxiv_2212_09413

end
