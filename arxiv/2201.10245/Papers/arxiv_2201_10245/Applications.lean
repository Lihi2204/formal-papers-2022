/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Wang, Mikael Johansson, "On Uniform
   Boundedness Properties of SGD and its Momentum Variants", arXiv:2201.10245 (v1),
   https://arxiv.org/abs/2201.10245. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10245.ApplicationsModels
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Papers.arxiv_2201_10245.SGDQuadratic
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Optimization Applications and Non-Vacuity Witnesses for `arXiv:2201.10245v1`
Formalization of Sections 3.1 (L358–428), 4 (L549), and 4.1 / Appendix D.2 (L569, L1864–1875) of
Xiaoyu Wang & Mikael Johansson (*arXiv:2201.10245v1*), plus unconditional non-vacuity witnesses.
All results use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped InnerProductSpace MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2201_10245

/-! ### Private gradient and dissipativity helpers -/
private theorem hasGradientAt_of_hasFDerivAt_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {v x : E}
    (h : HasFDerivAt f (innerSL ℝ v) x) : HasGradientAt f v x := by
  rw [hasGradientAt_iff_hasFDerivAt]; convert h using 1; ext y
  exact InnerProductSpace.toDual_apply_apply
private theorem hasGradientAt_add_fun {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f g : E → ℝ} {v w x : E}
    (hf : HasGradientAt f v x) (hg : HasGradientAt g w x) :
    HasGradientAt (fun y ↦ f y + g y) (v + w) x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢; rw [map_add]; exact hf.add hg
private theorem hasGradientAt_weighted_sum_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ} (c : ℝ) (a : Fin n → E)
    (φ : Fin n → ℝ → ℝ) (φ' : Fin n → ℝ) (x : E)
    (hφ : ∀ i : Fin n, HasDerivAt (φ i) (φ' i) ⟪a i, x⟫_ℝ) :
    HasGradientAt (fun y : E ↦ c * ∑ i : Fin n, φ i ⟪a i, y⟫_ℝ)
      (c • ∑ i : Fin n, φ' i • a i) x := by
  have ht : ∀ i : Fin n, HasGradientAt (fun y : E ↦ φ i ⟪a i, y⟫_ℝ) (φ' i • a i) x := fun i ↦
    (hφ i).comp_hasGradientAt (g := fun y : E ↦ ⟪a i, y⟫_ℝ)
      (hasGradientAt_of_hasFDerivAt_inner (innerSL ℝ (a i)).hasFDerivAt)
  rw [hasGradientAt_iff_hasFDerivAt, map_smul, map_sum]
  exact (HasFDerivAt.fun_sum fun i _ ↦ hasGradientAt_iff_hasFDerivAt.mp (ht i)).const_mul c
private theorem hasGradientAt_half_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c : ℝ) (x : E) :
    HasGradientAt (fun y : E ↦ c / 2 * ‖y‖ ^ 2) (c • x) x := by
  simpa only [add_zero] using TauCeti.hasGradientAt_mul_norm_sq_add c 0 x
private theorem hasGradientAt_half_avg_inner_l2 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ} (a : Fin n → E) (lam : ℝ)
    (φ : Fin n → ℝ → ℝ) (φ' : Fin n → ℝ) (x : E)
    (hφ : ∀ i : Fin n, HasDerivAt (φ i) (2 * φ' i) ⟪a i, x⟫_ℝ) :
    HasGradientAt (fun y : E ↦ (1 / (2 * (n : ℝ))) * ∑ i : Fin n, φ i ⟪a i, y⟫_ℝ +
        (lam / 2) * ‖y‖ ^ 2) (((1 / (n : ℝ)) : ℝ) • ∑ i : Fin n, φ' i • a i + lam • x) x := by
  have h := hasGradientAt_add_fun (hasGradientAt_weighted_sum_inner (1 / (2 * (n : ℝ))) a φ
    (fun i ↦ 2 * φ' i) x hφ) (hasGradientAt_half_mul_norm_sq lam x)
  convert h using 1; congr 1; rw [Finset.smul_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, smul_smul]; congr 1; ring
private theorem young_inner_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {lam G : ℝ} (hlam : 0 < lam) {u v : E} (hv : ‖v‖ ≤ G) :
    lam / 2 * ‖u‖ ^ 2 - G ^ 2 / (2 * lam) ≤ ⟪u, v + lam • u⟫_ℝ := by
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hcs : -⟪u, v⟫_ℝ ≤ ‖u‖ * G := (neg_le_abs _).trans
    ((abs_real_inner_le_norm u v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg u)))
  linarith [mul_le_young_sq hlam ‖u‖ G, show 1 / (2 * lam) * G ^ 2 = G ^ 2 / (2 * lam) by ring]
private theorem isRDissipative_avg_add_l2 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam)
    (f : E → Fin n → E) (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (hpt : ∀ x i, -c i ≤ ⟪x, f x i⟫_ℝ) :
    IsRDissipative (fun x ↦ ((1 / (n : ℝ)) : ℝ) • (∑ i : Fin n, f x i) + lam • x)
      0 lam ((1 / (n : ℝ)) * ∑ i : Fin n, c i) 0 := by
  refine Optimization.isRDissipative_iff.mpr ⟨hlam,
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hc i), le_rfl, fun x _ ↦ ?_⟩
  rw [sub_zero, inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
    inner_sum]
  have hsum : -(∑ i : Fin n, c i) ≤ ∑ i : Fin n, ⟪x, f x i⟫_ℝ := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun i _ ↦ hpt x i
  linarith [mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 1 / n by positivity), hn]

/-! ### 1. Least squares (`main_extension.tex:358–362`) -/
section LeastSquares
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
/-- Least-squares objective `f(x) = (1/2) ‖P x - b‖^2` (`main_extension.tex:362`). -/
@[expose] def leastSquaresObj (P : E →L[ℝ] F) (b : F) (x : E) : ℝ := (1 / 2 : ℝ) * ‖P x - b‖ ^ 2
/-- Gradient `P* (P x - b)` of `leastSquaresObj`. -/
@[expose] def leastSquaresGrad (P : E →L[ℝ] F) (b : F) (x : E) : E := P.adjoint (P x - b)
theorem hasGradientAt_leastSquaresObj (P : E →L[ℝ] F) (b : F) (x : E) :
    HasGradientAt (leastSquaresObj P b) (leastSquaresGrad P b x) x := by
  have h1 : HasFDerivAt (leastSquaresObj P b) _ x := ((hasGradientAt_iff_hasFDerivAt.mp
    (TauCeti.hasGradientAt_norm_sq_sub b (P x))).comp x P.hasFDerivAt).const_mul (1 / 2 : ℝ)
  refine hasGradientAt_of_hasFDerivAt_inner ?_; convert h1 using 1; ext v
  rw [innerSL_apply_apply, FunLike.coe_smul, ContinuousLinearMap.coe_comp, Pi.smul_apply,
    Function.comp_apply, InnerProductSpace.toDual_apply_apply, inner_smul_left, conj_trivial,
    leastSquaresGrad, ContinuousLinearMap.adjoint_inner_left, smul_eq_mul]; ring
/-- Least squares (`main_extension.tex:358–362`). -/
theorem app_least_squares (P : E →L[ℝ] F) (b : F) {lamMin : ℝ} (hlam : 0 < lamMin)
    (hcoerc : ∀ v : E, lamMin * ‖v‖ ^ 2 ≤ ‖P v‖ ^ 2) {xStar : E}
    (hstat : leastSquaresGrad P b xStar = 0) :
    IsRDissipative (leastSquaresGrad P b) xStar lamMin 0 0 := by
  refine Optimization.isRDissipative_iff.mpr ⟨hlam, le_rfl, le_rfl, fun x _ ↦ ?_⟩
  have hsub : leastSquaresGrad P b x = P.adjoint (P (x - xStar)) := by
    rw [leastSquaresGrad, ← sub_zero (P.adjoint (P x - b)), ← hstat, leastSquaresGrad,
      ← map_sub, sub_sub_sub_cancel_right, ← map_sub]
  rw [hsub, ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq, sub_zero]
  exact hcoerc (x - xStar)
/-- Finite-dimensional Euclidean matrix specialization of `app_least_squares`. -/
theorem app_least_squares_matrix {m d : ℕ} (P : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {lamMin : ℝ} (hlam : 0 < lamMin)
    (hcoerc : ∀ v : EuclideanSpace ℝ (Fin d), lamMin * ‖v‖ ^ 2 ≤ ‖Matrix.toEuclideanLin P v‖ ^ 2)
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hstat : leastSquaresGrad (Matrix.toEuclideanLin P).toContinuousLinearMap b xStar = 0) :
    IsRDissipative (leastSquaresGrad (Matrix.toEuclideanLin P).toContinuousLinearMap b)
      xStar lamMin 0 0 :=
  app_least_squares (Matrix.toEuclideanLin P).toContinuousLinearMap b hlam hcoerc hstat
end LeastSquares

/-! ### 2. `ℓ₂`-regularized problems (`main_extension.tex:364–366`) -/
section L2Regularized
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- `ℓ₂`-regularized objective `f(x) + (λ / 2) ‖x‖^2` (`main_extension.tex:364`). -/
@[expose] def l2RegObj (f : E → ℝ) (lam : ℝ) (x : E) : ℝ := f x + (lam / 2) * ‖x‖ ^ 2
/-- Gradient `∇f(x) + λ x` of `l2RegObj`. -/
@[expose] def l2RegGrad (gradf : E → E) (lam : ℝ) (x : E) : E := gradf x + lam • x
theorem hasGradientAt_l2RegObj [CompleteSpace E] {f : E → ℝ} {gradf : E → E} {lam : ℝ} {x : E}
    (hf : HasGradientAt f (gradf x) x) :
    HasGradientAt (l2RegObj f lam) (l2RegGrad gradf lam x) x :=
  hasGradientAt_add_fun hf (hasGradientAt_half_mul_norm_sq lam x)
/-- Origin-centered `R`-dissipativity (`main_extension.tex:364–366`). -/
theorem app_l2_regularized_origin {gradf : E → E} {lam G : ℝ} (hlam : 0 < lam)
    (hbd : ∀ x : E, ‖gradf x‖ ≤ G) :
    IsRDissipative (l2RegGrad gradf lam) 0 (lam / 2) (G ^ 2 / (2 * lam)) 0 :=
  Optimization.isRDissipative_iff.mpr ⟨by positivity, by positivity, le_rfl, fun x _ ↦ by
    simpa only [sub_zero, l2RegGrad] using young_inner_ge hlam (u := x) (v := gradf x) (hbd x)⟩
/-- Stationary-point `R`-dissipativity around any `xStar` with `l2RegGrad gradf lam xStar = 0`. -/
theorem app_l2_regularized {gradf : E → E} {xStar : E} {lam G : ℝ} (hlam : 0 < lam)
    (hbd : ∀ x : E, ‖gradf x‖ ≤ G) (hstat : l2RegGrad gradf lam xStar = 0) :
    IsRDissipative (l2RegGrad gradf lam) xStar (lam / 2) (2 * G ^ 2 / lam) 0 := by
  refine Optimization.isRDissipative_iff.mpr ⟨by positivity, by positivity, le_rfl, fun x _ ↦ ?_⟩
  have hdiff : l2RegGrad gradf lam x = (gradf x - gradf xStar) + lam • (x - xStar) := by
    rw [← sub_zero (l2RegGrad gradf lam x), ← hstat]; simp only [l2RegGrad, smul_sub]; abel
  have hy := young_inner_ge hlam (G := 2 * G) (u := x - xStar)
    ((norm_sub_le (gradf x) (gradf xStar)).trans (by linarith [hbd x, hbd xStar]))
  rw [hdiff]; linarith [hy, show (2 * G) ^ 2 / (2 * lam) = 2 * G ^ 2 / lam by field_simp [hlam.ne']]
/-- Counterexample refuting the literal `θ₂ = G / (2 λ)` typo (`main_extension.tex:366`). -/
theorem erratum_l2_regularized_theta2_counterexample :
    let f : ℝ → ℝ := fun x ↦ 16 * (1 - Real.cos x); let gradf : ℝ → ℝ := fun x ↦ 16 * Real.sin x
    (∀ x : ℝ, HasGradientAt f (gradf x) x) ∧ (∀ x : ℝ, ‖gradf x‖ ≤ 16) ∧
    l2RegGrad gradf 1 0 = 0 ∧ (∀ x : ℝ, l2RegObj f 1 0 ≤ l2RegObj f 1 x) ∧
    ¬ IsRDissipative (l2RegGrad gradf 1) 0 (1 / 2) (16 / (2 * 1)) 0 := by
  intro f gradf
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, by simp [l2RegGrad, gradf], fun x ↦ ?_, fun hdiss ↦ ?_⟩
  · exact HasDerivAt.hasGradientAt' (by
      convert ((Real.hasDerivAt_cos x).const_sub (1 : ℝ)).const_mul (16 : ℝ) using 1
      dsimp only [gradf]; ring)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]
    nlinarith [Real.abs_sin_le_one x]
  · simp only [l2RegObj, f, Real.cos_zero, sub_self, mul_zero, norm_zero, sq, add_zero]
    have : 0 ≤ 1 - Real.cos x := by linarith [Real.cos_le_one x]
    positivity
  · have hpt := hdiss.inner_ge (x := 3 * Real.pi / 2) (norm_nonneg _)
    have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    simp only [sub_zero, l2RegGrad, gradf, hsin, RCLike.inner_apply, conj_trivial, smul_eq_mul,
      one_mul, Real.norm_eq_abs, sq_abs] at hpt; nlinarith [Real.pi_gt_three, Real.pi_lt_four]
end L2Regularized

/-! ### 3. Phase retrieval (`main_extension.tex:398–400`) -/
section PhaseRetrieval
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Phase-retrieval objective `(1 / (2n)) ∑ (|⟪a_i, x⟫| - b_i)^2` (`main_extension.tex:398`). -/
@[expose] def phaseRetrievalObj {n : ℕ} (a : Fin n → E) (b : Fin n → ℝ) (x : E) : ℝ :=
  (1 / (2 * (n : ℝ))) * ∑ i : Fin n, (|⟪a i, x⟫_ℝ| - b i) ^ 2
/-- Subgradient of `phaseRetrievalObj` (`main_extension.tex:403`). -/
@[expose] def phaseRetrievalSubgrad {n : ℕ} (a : Fin n → E) (b : Fin n → ℝ) (x : E) : E :=
  ((1 / (n : ℝ)) : ℝ) • ∑ i : Fin n, (⟪a i, x⟫_ℝ - realSign ⟪a i, x⟫_ℝ * b i) • a i
theorem hasGradientAt_phaseRetrievalObj [CompleteSpace E] {n : ℕ} (a : Fin n → E)
    (b : Fin n → ℝ) {x : E} (hne : ∀ i : Fin n, ⟪a i, x⟫_ℝ ≠ 0) :
    HasGradientAt (phaseRetrievalObj a b) (phaseRetrievalSubgrad a b x) x := by
  have hφ : ∀ i : Fin n, HasDerivAt (fun t : ℝ ↦ (|t| - b i) ^ 2)
      (2 * (⟪a i, x⟫_ℝ - realSign ⟪a i, x⟫_ℝ * b i)) ⟪a i, x⟫_ℝ := fun i ↦ by
    rcases lt_or_gt_of_ne (hne i) with hlt | hgt
    · have hs : realSign ⟪a i, x⟫_ℝ = -1 := by rw [realSign_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd hlt (not_lt.mpr h.le)),
        ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
      convert (((hasDerivAt_id' ⟪a i, x⟫_ℝ).fun_neg.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun _ ht ↦ abs_of_neg ht)).sub_const
          (b i)).fun_pow 2 using 1; rw [hs, abs_of_neg hlt]; ring
    · have hs : realSign ⟪a i, x⟫_ℝ = 1 := by
        rw [realSign_def, ite_eq_left_iff.mpr (fun h ↦ absurd hgt h)]
      convert (((hasDerivAt_id' ⟪a i, x⟫_ℝ).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun _ ht ↦ abs_of_pos ht)).sub_const
          (b i)).fun_pow 2 using 1; rw [hs, abs_of_pos hgt]; ring
  change HasGradientAt (fun y : E ↦ (1 / (2 * (n : ℝ))) * ∑ i : Fin n, (|⟪a i, y⟫_ℝ| - b i) ^ 2)
    (((1 / (n : ℝ)) : ℝ) • ∑ i : Fin n, (⟪a i, x⟫_ℝ - realSign ⟪a i, x⟫_ℝ * b i) • a i) x
  simpa only [zero_div, zero_mul, add_zero, zero_smul] using hasGradientAt_half_avg_inner_l2 a 0
    (fun i t ↦ (|t| - b i) ^ 2) (fun i ↦ ⟪a i, x⟫_ℝ - realSign ⟪a i, x⟫_ℝ * b i) x hφ
/-- Phase retrieval (`main_extension.tex:398–400`). -/
theorem app_phase_retrieval {n : ℕ} (hn : 0 < n) (a : Fin n → E) (b : Fin n → ℝ)
    {lamMin : ℝ} (hlam : 0 < lamMin)
    (hcoerc : ∀ x : E, lamMin * ‖x‖ ^ 2 ≤ ∑ i : Fin n, ⟪a i, x⟫_ℝ ^ 2) :
    IsRDissipative (phaseRetrievalSubgrad a b) 0 (lamMin / (2 * (n : ℝ)))
      ((∑ i : Fin n, b i ^ 2) / (2 * (n : ℝ))) 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine Optimization.isRDissipative_iff.mpr ⟨by positivity,
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity), le_rfl, fun x _ ↦ ?_⟩
  rw [sub_zero, phaseRetrievalSubgrad, inner_smul_right, inner_sum]
  have hsum : (1 / 2 : ℝ) * ((∑ i : Fin n, ⟪a i, x⟫_ℝ ^ 2) - ∑ i : Fin n, b i ^ 2) ≤
      ∑ i : Fin n, ⟪x, (⟪a i, x⟫_ℝ - realSign ⟪a i, x⟫_ℝ * b i) • a i⟫_ℝ := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [inner_smul_right, real_inner_comm (a i) x]
    have h1 : realSign ⟪a i, x⟫_ℝ * b i * ⟪a i, x⟫_ℝ = |⟪a i, x⟫_ℝ| * b i := by
      rw [mul_right_comm, realSign_mul_self]
    nlinarith [sq_nonneg (|⟪a i, x⟫_ℝ| - b i), sq_abs ⟪a i, x⟫_ℝ]
  linarith [mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 1 / n by positivity),
    mul_le_mul_of_nonneg_left (hcoerc x) (show (0 : ℝ) ≤ 1 / (2 * n) by positivity),
    show 1 / (n : ℝ) * ((1 / 2 : ℝ) * ((∑ i : Fin n, ⟪a i, x⟫_ℝ ^ 2) - ∑ i : Fin n, b i ^ 2)) =
      1 / (2 * (n : ℝ)) * (∑ i : Fin n, ⟪a i, x⟫_ℝ ^ 2) - (∑ i : Fin n, b i ^ 2) / (2 * (n : ℝ))
      by ring, show 1 / (2 * (n : ℝ)) * (lamMin * ‖x‖ ^ 2) = lamMin / (2 * (n : ℝ)) * ‖x‖ ^ 2
      by ring]
end PhaseRetrieval

/-! ### 4. Heavy-tailed linear regression MLE (`main_extension.tex:408–410`) -/
section HeavyTailedMLE
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Heavy-tailed regularized MLE objective (`main_extension.tex:410`). -/
@[expose] def heavyTailedMLEObj {n : ℕ} (a : Fin n → E) (b : Fin n → ℝ) (lam : ℝ) (x : E) : ℝ :=
  (1 / (2 * (n : ℝ))) * (∑ i : Fin n, Real.log (1 + (b i - ⟪a i, x⟫_ℝ) ^ 2)) + (lam / 2) * ‖x‖ ^ 2
/-- Gradient of `heavyTailedMLEObj`. -/
@[expose] def heavyTailedMLEGrad {n : ℕ} (a : Fin n → E) (b : Fin n → ℝ) (lam : ℝ) (x : E) : E :=
  ((1 / (n : ℝ)) : ℝ) •
    (∑ i : Fin n, ((⟪a i, x⟫_ℝ - b i) / (1 + (b i - ⟪a i, x⟫_ℝ) ^ 2)) • a i) + lam • x
theorem hasGradientAt_heavyTailedMLEObj [CompleteSpace E] {n : ℕ} (a : Fin n → E)
    (b : Fin n → ℝ) (lam : ℝ) (x : E) :
    HasGradientAt (heavyTailedMLEObj a b lam) (heavyTailedMLEGrad a b lam x) x :=
  hasGradientAt_half_avg_inner_l2 a lam (fun i t ↦ Real.log (1 + (b i - t) ^ 2))
    (fun i ↦ (⟪a i, x⟫_ℝ - b i) / (1 + (b i - ⟪a i, x⟫_ℝ) ^ 2)) x fun i ↦ by
      have h1 := (((hasDerivAt_id' ⟪a i, x⟫_ℝ).const_sub (b i)).fun_pow 2).const_add (1 : ℝ)
      convert (by convert h1 using 1; ring :
        HasDerivAt (fun t : ℝ ↦ 1 + (b i - t) ^ 2) (2 * (⟪a i, x⟫_ℝ - b i)) ⟪a i, x⟫_ℝ).log
          (by positivity : 1 + (b i - ⟪a i, x⟫_ℝ) ^ 2 ≠ 0) using 1; ring
/-- Heavy-tailed regularized MLE (`main_extension.tex:408–410`). -/
theorem app_heavy_tailed_mle {n : ℕ} (hn : 0 < n) (a : Fin n → E) (b : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    IsRDissipative (heavyTailedMLEGrad a b lam) 0 lam ((1 / (n : ℝ)) * ∑ i : Fin n, |b i|) 0 := by
  refine isRDissipative_avg_add_l2 hn hlam
    (fun x i ↦ ((⟪a i, x⟫_ℝ - b i) / (1 + (b i - ⟪a i, x⟫_ℝ) ^ 2)) • a i)
    (fun i ↦ |b i|) (fun _ ↦ abs_nonneg _) fun x i ↦ ?_
  rw [inner_smul_right, real_inner_comm (a i) x]; set r := ⟪a i, x⟫_ℝ - b i
  rw [show (b i - ⟪a i, x⟫_ℝ) ^ 2 = r ^ 2 by dsimp only [r]; ring,
    show r / (1 + r ^ 2) * ⟪a i, x⟫_ℝ = (r ^ 2 + r * b i) / (1 + r ^ 2) by dsimp only [r]; ring,
    neg_le_iff_add_nonneg, show (r ^ 2 + r * b i) / (1 + r ^ 2) + |b i| =
      (r ^ 2 + r * b i + |b i| * (1 + r ^ 2)) / (1 + r ^ 2) by field_simp]
  have hrb : -(|r| * |b i|) ≤ r * b i := by rw [← abs_mul]; exact neg_abs_le _
  exact div_nonneg (by nlinarith [sq_nonneg (|r| - 1 / 2), sq_abs r, sq_nonneg r, abs_nonneg (b i)])
    (by positivity)
end HeavyTailedMLE

/-! ### 5. Blake–Zisserman MLE (`main_extension.tex:412–413`) -/
section BlakeZisserman
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Blake–Zisserman regularized MLE objective (`main_extension.tex:412`). -/
@[expose] def blakeZissermanObj {n : ℕ} (a : Fin n → E) (b : Fin n → ℝ) (lam ν : ℝ) (x : E) : ℝ :=
  -(1 / (2 * (n : ℝ))) * (∑ i : Fin n, Real.log (ν + Real.exp (-(b i - ⟪a i, x⟫_ℝ) ^ 2))) +
    (lam / 2) * ‖x‖ ^ 2
/-- Gradient of `blakeZissermanObj`. -/
@[expose] def blakeZissermanGrad {n : ℕ} (a : Fin n → E) (b : Fin n → ℝ) (lam ν : ℝ) (x : E) : E :=
  ((1 / (n : ℝ)) : ℝ) • (∑ i : Fin n, (((⟪a i, x⟫_ℝ - b i) *
    Real.exp (-(b i - ⟪a i, x⟫_ℝ) ^ 2)) / (ν + Real.exp (-(b i - ⟪a i, x⟫_ℝ) ^ 2))) • a i) +
    lam • x
theorem hasGradientAt_blakeZissermanObj [CompleteSpace E] {n : ℕ} (a : Fin n → E)
    (b : Fin n → ℝ) (lam : ℝ) {ν : ℝ} (hν : 0 < ν) (x : E) :
    HasGradientAt (blakeZissermanObj a b lam ν) (blakeZissermanGrad a b lam ν x) x := by
  have h := hasGradientAt_half_avg_inner_l2 a lam
    (fun i t ↦ -Real.log (ν + Real.exp (-(b i - t) ^ 2)))
    (fun i ↦ (⟪a i, x⟫_ℝ - b i) * Real.exp (-(b i - ⟪a i, x⟫_ℝ) ^ 2) /
      (ν + Real.exp (-(b i - ⟪a i, x⟫_ℝ) ^ 2))) x fun i ↦ by
    have hq : HasDerivAt (fun t : ℝ ↦ -(b i - t) ^ 2) (-2 * (⟪a i, x⟫_ℝ - b i)) ⟪a i, x⟫_ℝ := by
      convert ((((hasDerivAt_id' ⟪a i, x⟫_ℝ).const_sub (b i)).fun_pow 2).fun_neg) using 1; ring
    convert ((hq.exp.const_add ν).log
      (by positivity : ν + Real.exp (-(b i - ⟪a i, x⟫_ℝ) ^ 2) ≠ 0)).fun_neg using 1; ring
  convert h using 1
  · ext y; simp only [blakeZissermanObj, Finset.sum_neg_distrib]; ring
  · rfl
private theorem blakeZisserman_scalar_bound {ν : ℝ} (hν : 0 < ν) (r : ℝ) :
    |r| * Real.exp (-r ^ 2) / (ν + Real.exp (-r ^ 2)) ≤ 1 / (2 * Real.sqrt (ν * (ν + 1))) := by
  set t := Real.exp (-r ^ 2); have ht : 0 < t := Real.exp_pos _
  have hr2 : r ^ 2 ≤ (1 - t) / t := by
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
    rw [Real.log_inv, Real.log_exp, neg_neg] at hlog
    linarith [show t⁻¹ - 1 = (1 - t) / t by field_simp [ht.ne']]
  have hre : (|r| * t) ^ 2 ≤ t * (1 - t) := by
    rw [mul_pow, sq_abs]; linarith [mul_le_mul_of_nonneg_right hr2 (sq_nonneg t),
      show (1 - t) / t * t ^ 2 = t * (1 - t) by field_simp [ht.ne']]
  have hsq : (2 * Real.sqrt (ν * (ν + 1)) * (|r| * t)) ^ 2 ≤ (ν + t) ^ 2 := by
    rw [show (2 * Real.sqrt (ν * (ν + 1)) * (|r| * t)) ^ 2 = 4 * (ν * (ν + 1)) * (|r| * t) ^ 2 by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ ν * (ν + 1))]; ring]
    exact (mul_le_mul_of_nonneg_left hre (by positivity)).trans
      (by nlinarith [sq_nonneg ((ν + 1) * t - ν * (1 - t))])
  rw [div_le_div_iff₀ (by positivity : 0 < ν + t) (by positivity)]
  linarith [(sq_le_sq₀ (by positivity) (by positivity)).mp hsq]
/-- Blake–Zisserman MLE (`main_extension.tex:412–413`). -/
theorem app_blake_zisserman_mle {n : ℕ} (hn : 0 < n) (a : Fin n → E) (b : Fin n → ℝ)
    {lam ν : ℝ} (hlam : 0 < lam) (hν : 0 < ν) :
    IsRDissipative (blakeZissermanGrad a b lam ν) 0 lam
      ((1 / (2 * (n : ℝ))) * ∑ i : Fin n, |b i| / Real.sqrt (ν * (ν + 1))) 0 := by
  rw [show (1 / (2 * (n : ℝ))) * ∑ i : Fin n, |b i| / Real.sqrt (ν * (ν + 1)) =
    (1 / (n : ℝ)) * ∑ i : Fin n, |b i| / (2 * Real.sqrt (ν * (ν + 1))) by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  refine isRDissipative_avg_add_l2 hn hlam
    (fun x i ↦ (((⟪a i, x⟫_ℝ - b i) * Real.exp (-(b i - ⟪a i, x⟫_ℝ) ^ 2)) /
      (ν + Real.exp (-(b i - ⟪a i, x⟫_ℝ) ^ 2))) • a i)
    (fun i ↦ |b i| / (2 * Real.sqrt (ν * (ν + 1))))
    (fun _ ↦ div_nonneg (abs_nonneg _) (by positivity)) fun x i ↦ ?_
  rw [inner_smul_right, real_inner_comm (a i) x]; set r := ⟪a i, x⟫_ℝ - b i
  rw [show (b i - ⟪a i, x⟫_ℝ) ^ 2 = r ^ 2 by dsimp only [r]; ring,
    show r * Real.exp (-r ^ 2) / (ν + Real.exp (-r ^ 2)) * ⟪a i, x⟫_ℝ =
      r ^ 2 * Real.exp (-r ^ 2) / (ν + Real.exp (-r ^ 2)) +
        (Real.exp (-r ^ 2) / (ν + Real.exp (-r ^ 2))) * (r * b i) by dsimp only [r]; ring]
  have h1 : 0 ≤ r ^ 2 * Real.exp (-r ^ 2) / (ν + Real.exp (-r ^ 2)) := by positivity
  have hrb : -(|r| * |b i|) ≤ r * b i := by rw [← abs_mul]; exact neg_abs_le _
  linarith [mul_le_mul_of_nonneg_left hrb (show 0 ≤ Real.exp (-r ^ 2) / (ν + Real.exp (-r ^ 2))
      by positivity),
    mul_le_mul_of_nonneg_right (blakeZisserman_scalar_bound hν r) (abs_nonneg (b i)),
    show Real.exp (-r ^ 2) / (ν + Real.exp (-r ^ 2)) * -(|r| * |b i|) =
      -(|r| * Real.exp (-r ^ 2) / (ν + Real.exp (-r ^ 2)) * |b i|) by ring,
    show 1 / (2 * Real.sqrt (ν * (ν + 1))) * |b i| = |b i| / (2 * Real.sqrt (ν * (ν + 1)))
      by ring]
end BlakeZisserman

/-! ### 6. Exterior regularizer (Remark 3, `main_extension.tex:421–428`) -/
section ExteriorRegularizer
variable {E : Type*} [NormedAddCommGroup E]
/-- Exterior quadratic regularizer `(c / 2) max(‖x‖^2 - R^2, 0)` (Remark 3). -/
@[expose] def exteriorRegObj (c R : ℝ) (x : E) : ℝ := (c / 2) * max (‖x‖ ^ 2 - R ^ 2) 0
/-- Subgradient of `exteriorRegObj` (`c • x` for `‖x‖ ≥ R`, `0` inside the ball). -/
@[expose] def exteriorRegSubgrad [SMul ℝ E] (c R : ℝ) (x : E) : E := if R ≤ ‖x‖ then c • x else 0
theorem exteriorRegObj_eq_zero_of_lt {c R : ℝ} (hR : 0 ≤ R) {x : E} (hx : ‖x‖ < R) :
    exteriorRegObj c R x = 0 := by
  rw [exteriorRegObj, max_eq_right (by nlinarith [norm_nonneg x]), mul_zero]
theorem hasGradientAt_exteriorRegObj_of_lt [InnerProductSpace ℝ E] [CompleteSpace E]
    {c R : ℝ} (hR : 0 ≤ R) {x : E} (hx : ‖x‖ < R) : HasGradientAt (exteriorRegObj c R) 0 x :=
  (hasGradientAt_const (c := (0 : ℝ)) (x := x)).congr_of_eventuallyEq
    (Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hx)
      fun _ hy ↦ exteriorRegObj_eq_zero_of_lt hR hy)
theorem hasGradientAt_exteriorRegObj_of_gt [InnerProductSpace ℝ E] [CompleteSpace E]
    {c R : ℝ} (hR : 0 ≤ R) {x : E} (hx : R < ‖x‖) :
    HasGradientAt (exteriorRegObj c R) (c • x) x :=
  (TauCeti.hasGradientAt_mul_norm_sq_add c (-(c / 2) * R ^ 2) x).congr_of_eventuallyEq
    (Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hx)
      fun y hy ↦ by
        have : R < ‖y‖ := hy; rw [exteriorRegObj, max_eq_left (by nlinarith [norm_nonneg y])]; ring)
/-- Remark 3 (`main_extension.tex:421–428`). -/
theorem app_exterior_regularizer [InnerProductSpace ℝ E] {gradf : E → E} {c R G : ℝ}
    (hc : 0 < c) (hR : 0 ≤ R) (hbd : ∀ x : E, ‖gradf x‖ ≤ G) :
    IsRDissipative (fun x ↦ gradf x + exteriorRegSubgrad c R x) 0 (c / 2) (G ^ 2 / (2 * c)) R := by
  refine Optimization.isRDissipative_iff.mpr ⟨by positivity, by positivity, hR, fun x hx ↦ ?_⟩
  rw [sub_zero] at hx ⊢; rw [exteriorRegSubgrad, ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]
  exact young_inner_ge hc (u := x) (v := gradf x) (hbd x)
end ExteriorRegularizer

/-! ### 7. Section 4 canonical examples (`main_extension.tex:549`) -/
section GeneralizedExamples
variable {E : Type*} [NormedAddCommGroup E]
/-- Log-quadratic potential `c log(1 + (1/2) ‖x‖^2)` (`main_extension.tex:549`). -/
@[expose] def logQuadObj (c : ℝ) (x : E) : ℝ := c * Real.log (1 + (1 / 2 : ℝ) * ‖x‖ ^ 2)
/-- Gradient of `logQuadObj`. -/
@[expose] def logQuadGrad [SMul ℝ E] (c : ℝ) (x : E) : E := (c / (1 + (1 / 2 : ℝ) * ‖x‖ ^ 2)) • x
theorem hasGradientAt_logQuadObj [InnerProductSpace ℝ E] [CompleteSpace E] (c : ℝ) (x : E) :
    HasGradientAt (logQuadObj c) (logQuadGrad c x) x := by
  have hg : HasGradientAt (fun y : E ↦ 1 + (1 / 2 : ℝ) * ‖y‖ ^ 2) x x := by
    simpa only [one_smul, add_comm] using TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) 1 x
  have hf : HasDerivAt (fun t : ℝ ↦ c * Real.log t) (c / (1 + (1 / 2 : ℝ) * ‖x‖ ^ 2))
      (1 + (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
    convert (Real.hasDerivAt_log (by positivity : 1 + (1 / 2 : ℝ) * ‖x‖ ^ 2 ≠ 0)).const_mul c
      using 1; ring
  exact hf.comp_hasGradientAt (g := fun y : E ↦ 1 + (1 / 2 : ℝ) * ‖y‖ ^ 2) hg
/-- Log-quadratic example (`main_extension.tex:549`): `p = 0, θ₁ = 2 c, θ₂ = 4 c / 3, R = 1`. -/
theorem app_log_quad_generalized_dissipative [InnerProductSpace ℝ E] {c : ℝ} (hc : 0 < c) :
    IsGeneralizedRDissipative (logQuadGrad c (E := E)) 0 0 (2 * c) (4 * c / 3) 1 := by
  refine Optimization.isGeneralizedRDissipative_iff.mpr
    ⟨le_rfl, by norm_num, by positivity, by positivity, zero_le_one, fun x hx ↦ ?_⟩
  rw [sub_zero] at hx ⊢; rw [Real.rpow_zero, mul_one, logQuadGrad, inner_smul_left, conj_trivial,
    real_inner_self_eq_norm_sq]
  have hden : 0 < 1 + (1 / 2 : ℝ) * ‖x‖ ^ 2 := by positivity
  rw [show c / (1 + (1 / 2 : ℝ) * ‖x‖ ^ 2) * ‖x‖ ^ 2 = 2 * c * ‖x‖ ^ 2 / (2 + ‖x‖ ^ 2) by
    field_simp [hden.ne'], le_div_iff₀ (by positivity : (0 : ℝ) < 2 + ‖x‖ ^ 2)]
  nlinarith [show (1 : ℝ) ≤ ‖x‖ ^ 2 by nlinarith]
/-- Log-quadratic example (`main_extension.tex:549`): `τ = 0, θ₃ = 2 c ^ 2 / 3, R = 1`. -/
theorem app_log_quad_tau_growth [InnerProductSpace ℝ E] {c : ℝ} (hc : 0 < c) :
    HasTauGrowthGradOutside (logQuadGrad c (E := E)) 0 0 (2 * c ^ 2 / 3) 1 := by
  refine Optimization.hasTauGrowthGradOutside_iff.mpr
    ⟨le_rfl, by positivity, zero_le_one, fun x hx ↦ ?_⟩
  rw [sub_zero] at hx ⊢; rw [mul_zero, Real.rpow_zero, logQuadGrad, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  have hden : 0 < 1 + (1 / 2 : ℝ) * ‖x‖ ^ 2 := by positivity
  rw [show (c / (1 + (1 / 2 : ℝ) * ‖x‖ ^ 2)) ^ 2 * ‖x‖ ^ 2 = 4 * c ^ 2 * ‖x‖ ^ 2 /
      (2 + ‖x‖ ^ 2) ^ 2 by field_simp [hden.ne']; ring,
    div_le_iff₀ (by positivity : (0 : ℝ) < (2 + ‖x‖ ^ 2) ^ 2)]
  linarith [mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖x‖ ^ 2)] :
    3 * ‖x‖ ^ 2 ≤ (2 + ‖x‖ ^ 2) ^ 2) (by positivity : 0 ≤ (4 / 3 : ℝ) * c ^ 2), hc]
/-- Power-tail potential `c ‖x‖^α` (`main_extension.tex:549`). -/
@[expose] def powerTailObj (c α : ℝ) (x : E) : ℝ := c * ‖x‖ ^ α
/-- Gradient `(c α ‖x‖^(α - 2)) • x` of `powerTailObj` away from the origin. -/
@[expose] def powerTailGrad [SMul ℝ E] (c α : ℝ) (x : E) : E := (c * α * ‖x‖ ^ (α - 2)) • x
theorem hasGradientAt_powerTailObj [InnerProductSpace ℝ E] [CompleteSpace E] (c α : ℝ) {x : E}
    (hx : x ≠ 0) : HasGradientAt (powerTailObj c α) (powerTailGrad c α x) x := by
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have heq : powerTailObj c α = fun y : E ↦ c * (‖y‖ ^ 2) ^ (α / 2) := by
    ext y; rw [powerTailObj, ← Real.rpow_natCast ‖y‖ 2,
      ← Real.rpow_mul (norm_nonneg y)]; congr 2; ring
  have hg : HasGradientAt (fun y : E ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
    simpa only [sub_zero] using TauCeti.hasGradientAt_norm_sq_sub (0 : E) x
  have hcomp := ((Real.hasDerivAt_rpow_const (p := α / 2)
    (Or.inl (sq_pos_of_pos hnorm_pos).ne')).const_mul c).comp_hasGradientAt
    (g := fun y : E ↦ ‖y‖ ^ 2) hg
  have hval : (c * (α / 2 * (‖x‖ ^ 2) ^ (α / 2 - 1))) • (2 : ℝ) • x = powerTailGrad c α x := by
    rw [powerTailGrad, smul_smul]; congr 1
    rw [show (‖x‖ ^ 2) ^ (α / 2 - 1) = ‖x‖ ^ (α - 2) by
      rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hnorm_pos.le]; congr 1; ring]
    ring
  rw [heq, ← hval]
  exact hcomp
/-- Power-tail example (`main_extension.tex:549`): `p = α, θ₁ = c * α, θ₂ = 0, R = 1`. -/
theorem app_power_tail_generalized_dissipative [InnerProductSpace ℝ E] {c α : ℝ} (hc : 0 < c)
    (hα0 : 0 < α) (hα2 : α < 2) :
    IsGeneralizedRDissipative (powerTailGrad c α (E := E)) 0 α (c * α) 0 1 := by
  refine Optimization.isGeneralizedRDissipative_iff.mpr
    ⟨hα0.le, hα2, mul_pos hc hα0, le_rfl, zero_le_one, fun x hx ↦ ?_⟩
  rw [sub_zero] at hx ⊢; rw [sub_zero, powerTailGrad, inner_smul_left, conj_trivial,
    real_inner_self_eq_norm_sq, mul_assoc (c * α), show ‖x‖ ^ (α - 2) * ‖x‖ ^ 2 = ‖x‖ ^ α by
      rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_add (lt_of_lt_of_le zero_lt_one hx)]; norm_num]
/-- Power-tail example (`main_extension.tex:549`): `τ = α - 1, θ₃ = (c * α) ^ 2, R = 1`. -/
theorem app_power_tail_tau_growth [InnerProductSpace ℝ E] (c : ℝ) {α : ℝ} (hα1 : 1 ≤ α) :
    HasTauGrowthGradOutside (powerTailGrad c α (E := E)) 0 (α - 1) ((c * α) ^ 2) 1 := by
  refine Optimization.hasTauGrowthGradOutside_iff.mpr
    ⟨by linarith, sq_nonneg _, zero_le_one, fun x hx ↦ ?_⟩
  rw [sub_zero] at hx ⊢; have hpos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
  rw [powerTailGrad, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hp : (‖x‖ ^ (α - 2)) ^ 2 * ‖x‖ ^ 2 = ‖x‖ ^ (2 * (α - 1)) := by
    rw [← Real.rpow_natCast (‖x‖ ^ (α - 2)) 2, ← Real.rpow_mul hpos.le,
      ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_add hpos]; congr 1; norm_num; ring
  rw [show (c * α * ‖x‖ ^ (α - 2)) ^ 2 * ‖x‖ ^ 2 = (c * α) ^ 2 * ((‖x‖ ^ (α - 2)) ^ 2 * ‖x‖ ^ 2)
    by ring, hp]; nlinarith [sq_nonneg (c * α)]
end GeneralizedExamples

/-! ### 8. Logistic regression with `ℓ₁` regularizer (`main_extension.tex:569, 1864–1875`) -/
section LogisticL1
/-- Unregularized logistic loss `(1/n) ∑ log(1 + exp(-b_i ⟪a_i, x⟫))` (`main_extension.tex:569`). -/
@[expose] def logisticDataObj {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, Real.log (1 + Real.exp (-b i * ⟪a i, x⟫_ℝ))
/-- `ℓ₁`-regularized logistic regression objective (`main_extension.tex:569`). -/
@[expose] def logisticL1Obj {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  logisticDataObj a b x + lam * ∑ k : Fin d, |x.ofLp k|
/-- Subgradient of `logisticL1Obj` (`main_extension.tex:1866`). -/
@[expose] def logisticL1Subgrad {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((1 / (n : ℝ)) : ℝ) • (∑ i : Fin n,
    (-(b i) * Real.exp (-b i * ⟪a i, x⟫_ℝ) / (1 + Real.exp (-b i * ⟪a i, x⟫_ℝ))) • a i) +
    lam • signVec x
theorem hasGradientAt_logisticDataObj {n d : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (logisticDataObj a b) (((1 / (n : ℝ)) : ℝ) • ∑ i : Fin n,
      (-(b i) * Real.exp (-b i * ⟪a i, x⟫_ℝ) / (1 + Real.exp (-b i * ⟪a i, x⟫_ℝ))) • a i) x :=
  hasGradientAt_weighted_sum_inner (1 / (n : ℝ)) a (fun i t ↦ Real.log (1 + Real.exp (-b i * t)))
    (fun i ↦ -(b i) * Real.exp (-b i * ⟪a i, x⟫_ℝ) / (1 + Real.exp (-b i * ⟪a i, x⟫_ℝ))) x
    fun i ↦ by
      have hlin := (hasDerivAt_id' ⟪a i, x⟫_ℝ).const_mul (-b i)
      convert (hlin.exp.const_add (1 : ℝ)).log
        (by positivity : 1 + Real.exp (-b i * ⟪a i, x⟫_ℝ) ≠ 0) using 1; ring
/-- Logistic regression with `ℓ₁` regularizer (`main_extension.tex:569, 1864–1875`). -/
theorem app_logistic_l1_generalized_dissipative {n d : ℕ} (hn : 0 < n)
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    IsGeneralizedRDissipative (logisticL1Subgrad a b lam) 0 1 lam (1 / 2) 0 := by
  refine Optimization.isGeneralizedRDissipative_iff.mpr
    ⟨zero_le_one, by norm_num, hlam, by norm_num, le_rfl, fun x _ ↦ ?_⟩
  rw [sub_zero, Real.rpow_one, logisticL1Subgrad, inner_add_left, inner_smul_left,
    inner_smul_left, conj_trivial, conj_trivial, sum_inner, inner_signVec_self]
  have hterm : ∀ i : Fin n, -(1 / 2 : ℝ) ≤
      ⟪(-(b i) * Real.exp (-b i * ⟪a i, x⟫_ℝ) / (1 + Real.exp (-b i * ⟪a i, x⟫_ℝ))) • a i, x⟫_ℝ :=
    fun i ↦ by
      rw [inner_smul_left, conj_trivial, show (-(b i) * Real.exp (-b i * ⟪a i, x⟫_ℝ) /
          (1 + Real.exp (-b i * ⟪a i, x⟫_ℝ))) * ⟪a i, x⟫_ℝ = (-b i * ⟪a i, x⟫_ℝ) *
          Real.exp (-b i * ⟪a i, x⟫_ℝ) / (1 + Real.exp (-b i * ⟪a i, x⟫_ℝ)) by ring]
      exact neg_half_le_mul_exp_div_one_add (-b i * ⟪a i, x⟫_ℝ)
  nlinarith [avg_ge_of_forall hn hterm, norm_le_sum_abs x]
/-- Logistic regression with `ℓ₁` regularizer (`main_extension.tex:569`): global `τ`-growth
gradient with `τ = 0` and `θ₃ = (2 / n) * ∑ ‖a_i‖ ^ 2 + 2 * λ ^ 2 * d`. -/
theorem app_logistic_l1_tau_growth {n d : ℕ} (hn : 0 < n)
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (hb : ∀ i, b i = 1 ∨ b i = -1)
    {lam : ℝ} (hlam : 0 < lam) :
    HasTauGrowthGrad (logisticL1Subgrad a b lam) 0 0
      ((2 / (n : ℝ)) * (∑ i : Fin n, ‖a i‖ ^ 2) + 2 * lam ^ 2 * (d : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h0 : 0 ≤ (2 / (n : ℝ)) * ∑ i : Fin n, ‖a i‖ ^ 2 + 2 * lam ^ 2 * (d : ℝ) := by positivity
  refine Optimization.hasTauGrowthGrad_iff.mpr ⟨le_rfl, h0, fun x ↦ ?_⟩
  rw [sub_zero, mul_zero, Real.rpow_zero, logisticL1Subgrad]
  set u := ((1 / (n : ℝ)) : ℝ) • ∑ i : Fin n,
    (-(b i) * Real.exp (-b i * ⟪a i, x⟫_ℝ) / (1 + Real.exp (-b i * ⟪a i, x⟫_ℝ))) • a i
  set v := lam • signVec x
  have huv : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2, sq_nonneg (‖u‖ - ‖v‖)]
  have hu : ‖u‖ ^ 2 ≤ (1 / (n : ℝ)) * ∑ i : Fin n, ‖a i‖ ^ 2 := by
    dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow]
    have hns : ‖∑ i : Fin n, (-(b i) * Real.exp (-b i * ⟪a i, x⟫_ℝ) /
        (1 + Real.exp (-b i * ⟪a i, x⟫_ℝ))) • a i‖ ≤ ∑ i : Fin n, ‖a i‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]; have habs_b : |-(b i)| = 1 := by
        rcases hb i with h | h <;> simp [h]
      have hfr : |-(b i) * Real.exp (-b i * ⟪a i, x⟫_ℝ) /
          (1 + Real.exp (-b i * ⟪a i, x⟫_ℝ))| ≤ 1 := by
        rw [abs_div, abs_mul, habs_b, one_mul, abs_of_pos (Real.exp_pos _),
          abs_of_pos (by positivity : 0 < 1 + Real.exp (-b i * ⟪a i, x⟫_ℝ)),
          div_le_one (by positivity)]; linarith
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hfr (norm_nonneg (a i))
    have hcs : (∑ i : Fin n, ‖a i‖) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, ‖a i‖ ^ 2 := by
      simpa [Finset.card_univ, Fintype.card_fin] using
        sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun i ↦ ‖a i‖)
    linarith [mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hns 2).trans hcs)
      (sq_nonneg (1 / (n : ℝ))), show (1 / (n : ℝ)) ^ 2 * ((n : ℝ) * ∑ i : Fin n, ‖a i‖ ^ 2) =
        (1 / (n : ℝ)) * ∑ i : Fin n, ‖a i‖ ^ 2 by field_simp [hn_pos.ne']]
  have hv : ‖v‖ ^ 2 ≤ lam ^ 2 * (d : ℝ) := by
    dsimp only [v]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_left (by simpa only [Fintype.card_fin] using norm_sq_signVec_le x)
      (sq_nonneg lam)
  linarith [show 2 * (1 / (n : ℝ) * ∑ i : Fin n, ‖a i‖ ^ 2) =
    (2 / (n : ℝ)) * ∑ i : Fin n, ‖a i‖ ^ 2 by ring, hlam]
/-- Counterexample refuting `1 / n` on `λ ^ 2 d` in `main_extension.tex:569`. -/
theorem erratum_logistic_l1_theta3_counterexample :
    let a : Fin 5 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0; let b : Fin 5 → ℝ := fun _ ↦ 1
    ¬ HasTauGrowthGrad (logisticL1Subgrad a b 1) 0 0
        ((2 / (5 : ℝ)) * ((∑ i : Fin 5, ‖a i‖ ^ 2) + 1 ^ 2 * (1 : ℝ))) := by
  intro a b hg; let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hpt := (Optimization.hasTauGrowthGrad_iff.mp hg).2.2 x
  have hsub : logisticL1Subgrad a b 1 x = x := by
    ext k; simp [logisticL1Subgrad, a, x, signVec_apply, realSign_def]
  rw [hsub, EuclideanSpace.norm_sq_eq] at hpt
  simp only [a, x, norm_zero, sq, mul_zero, Finset.sum_const_zero, zero_add, one_mul, sub_zero,
    Real.rpow_zero, Real.norm_eq_abs, abs_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_one] at hpt; norm_num at hpt
end LogisticL1

/-! ### 9. Unconditional non-vacuity witnesses -/
section NonVacuity
/-- Unconditional non-degenerate witness inhabiting all Section 3.1, 4, and 4.1 applications. -/
theorem nonvacuous_applications :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (a : Fin 2 → EuclideanSpace ℝ (Fin 2)) (b : Fin 2 → ℝ),
      (∀ j, b j = 1 ∨ b j = -1) ∧
      IsRDissipative (leastSquaresGrad (Matrix.toEuclideanLin P).toContinuousLinearMap 0) 0 1 0 0 ∧
      IsRDissipative (l2RegGrad (fun _ : EuclideanSpace ℝ (Fin 2) ↦ 0) 1) 0 (1 / 2)
        (1 ^ 2 / (2 * 1)) 0 ∧
      IsRDissipative (phaseRetrievalSubgrad a b) 0 (1 / (2 * (2 : ℝ)))
        ((∑ i : Fin 2, b i ^ 2) / (2 * (2 : ℝ))) 0 ∧
      IsRDissipative (heavyTailedMLEGrad a b 1) 0 1 ((1 / (2 : ℝ)) * ∑ i : Fin 2, |b i|) 0 ∧
      IsRDissipative (blakeZissermanGrad a b 1 1) 0 1
        ((1 / (2 * (2 : ℝ))) * ∑ i : Fin 2, |b i| / Real.sqrt (1 * (1 + 1))) 0 ∧
      IsRDissipative (fun x : EuclideanSpace ℝ (Fin 2) ↦ exteriorRegSubgrad 1 1 x) 0 (1 / 2)
        (1 ^ 2 / (2 * 1)) 1 ∧
      IsGeneralizedRDissipative (logQuadGrad (E := EuclideanSpace ℝ (Fin 2)) 1) 0 0 2 (4 / 3) 1 ∧
      HasTauGrowthGradOutside (logQuadGrad (E := EuclideanSpace ℝ (Fin 2)) 1) 0 0 (2 / 3) 1 ∧
      IsGeneralizedRDissipative (powerTailGrad (E := EuclideanSpace ℝ (Fin 2)) 1 1) 0 1 1 0 1 ∧
      HasTauGrowthGradOutside (powerTailGrad (E := EuclideanSpace ℝ (Fin 2)) 1 1) 0 0 1 1 ∧
      IsGeneralizedRDissipative (logisticL1Subgrad a b 1) 0 1 1 (1 / 2) 0 ∧
      HasTauGrowthGrad (logisticL1Subgrad a b 1) 0 0
        ((2 / (2 : ℝ)) * (∑ i : Fin 2, ‖a i‖ ^ 2) + 2 * 1 ^ 2 * (2 : ℝ)) := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := 1; let b : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  let a : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ WithLp.toLp 2 (fun k ↦ if i = k then (1 : ℝ) else 0)
  have hb : ∀ j : Fin 2, b j = 1 ∨ b j = -1 := fun j ↦ by fin_cases j <;> simp [b]
  have hacoerc : ∀ x : EuclideanSpace ℝ (Fin 2), 1 * ‖x‖ ^ 2 ≤ ∑ i : Fin 2, ⟪a i, x⟫_ℝ ^ 2 := by
    intro x; rw [one_mul, EuclideanSpace.norm_sq_eq]; refine le_of_eq (Finset.sum_congr rfl ?_)
    intro i _; rw [EuclideanSpace.inner_eq_star_dotProduct, Real.norm_eq_abs,
      sq_abs]; simp [dotProduct, a]
  have hpt1 : IsGeneralizedRDissipative (powerTailGrad 1 1 (E := EuclideanSpace ℝ (Fin 2)))
      0 1 1 0 1 := by
    simpa only [mul_one] using app_power_tail_generalized_dissipative
      (E := EuclideanSpace ℝ (Fin 2)) zero_lt_one zero_lt_one (by norm_num)
  have hpt2 : HasTauGrowthGradOutside (powerTailGrad 1 1 (E := EuclideanSpace ℝ (Fin 2)))
      0 0 1 1 := by
    simpa only [sub_self, mul_one, one_pow] using app_power_tail_tau_growth
      (E := EuclideanSpace ℝ (Fin 2)) 1 le_rfl
  exact ⟨P, a, b, hb, app_least_squares_matrix P 0 zero_lt_one (fun v ↦ by simp [P])
    (by simp [leastSquaresGrad]), app_l2_regularized_origin zero_lt_one (fun _ ↦ by simp),
    app_phase_retrieval (by decide) a b zero_lt_one hacoerc,
    app_heavy_tailed_mle (by decide) a b zero_lt_one,
    app_blake_zisserman_mle (by decide) a b zero_lt_one zero_lt_one,
    by simpa only [zero_add] using (app_exterior_regularizer (E := EuclideanSpace ℝ (Fin 2))
      (gradf := fun _ ↦ 0) (c := 1) (R := 1) (G := 1) zero_lt_one zero_le_one (fun _ ↦ by simp)),
    by simpa only [mul_one] using app_log_quad_generalized_dissipative (E := _) zero_lt_one,
    by simpa only [one_pow, mul_one] using app_log_quad_tau_growth (E := _) zero_lt_one,
    hpt1, hpt2,
    app_logistic_l1_generalized_dissipative (by decide) a b zero_lt_one,
    app_logistic_l1_tau_growth (by decide) a b hb zero_lt_one⟩
/-- Unconditional non-vacuity witness inhabiting all standing hypotheses of `thm_sgd_general`
on a genuine nontrivial stochastic oracle over `Ω = Bool`, `E = ℝ` (`g ≠ gradf`). -/
theorem nonvacuity_sgd_quadratic :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (x₀ : Bool → ℝ) (g : ℕ → Bool → ℝ) (η : ℕ → ℝ),
      IsProbabilityMeasure μ ∧ IsLSmooth 1 (fun x : ℝ ↦ ‖x‖ ^ 2 / 2) id ∧ id (0 : ℝ) = 0 ∧
      IsRDissipative (id : ℝ → ℝ) 0 1 0 0 ∧ IsStochasticOracle id (sgdIterate x₀ g η) g ℱ μ 0 1 ∧
      StronglyMeasurable[ℱ 0] x₀ ∧ MemLp x₀ 2 μ ∧ (∀ k, 0 ≤ η k) ∧
      (∀ k, η k ≤ 1 / ((0 + 1) * 1 ^ 2)) ∧ g 0 true ≠ id (sgdIterate x₀ g η 0 true) ∧
      ∀ n, ∫ ω, ‖sgdIterate x₀ g η n ω - 0‖ ^ 2 ∂μ ≤
        max (∫ ω, ‖x₀ ω - 0‖ ^ 2 ∂μ)
          (2 * (1 ^ 2 + (1 + 0) * 1 ^ 2 * 1) * 1 ^ 2 / ((1 + 0) ^ 2 * 1 ^ 4) + 2 * 1) := by
  obtain ⟨μ, ℱ, d, hμ, hd, hd0, hd1, hd_succ, _⟩ :=
    MeasureTheory.exists_nontrivial_isMartingaleDifference_bool
  let x₀ : Bool → ℝ := fun _ ↦ 0; let η : ℕ → ℝ := fun _ ↦ 1 / 2
  let g : ℕ → Bool → ℝ := fun n b ↦ if n = 0 then d 0 b else -(1 / 2 : ℝ) ^ n * d 0 b
  have hiter : ∀ n b, sgdIterate x₀ g η n b = if n = 0 then 0 else -(1 / 2 : ℝ) ^ n * d 0 b := by
    intro n; induction n with | zero => intro _; rfl | succ k ih =>
      intro b; rw [sgdIterate_succ, ih b]; by_cases hk : k = 0
      · subst hk; simp [g, η]
      · simp [g, η, hk, pow_succ]; ring
  have hg_eq : ∀ n b, g n b = sgdIterate x₀ g η n b + d n b := fun n b ↦ by
    rw [hiter n b]; cases n with | zero => simp [g] | succ k => simp [g, hd_succ k b]
  have hd_le1 : ∀ n b, ‖d n b‖ ≤ 1 := fun n b ↦ by
    cases n with | zero => cases b <;> simp [hd0, hd1] | succ m => rw [hd_succ m b]; simp
  have hd_L2 : ∀ n, MemLp (d n) 2 μ := fun n ↦ (memLp_const (1 : ℝ)).mono'
    (hd.integrable n).aestronglyMeasurable (ae_of_all _ fun b ↦ hd_le1 n b)
  have hg_m : ∀ n, StronglyMeasurable[ℱ (n + 1)] (g n) := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; simpa [g] using hd.stronglyMeasurable_succ 0
    · simpa only [g, hn, ↓reduceIte] using ((hd.stronglyMeasurable_succ 0).const_mul
        (-(1 / 2 : ℝ) ^ n)).mono (ℱ.mono (Nat.succ_le_succ (Nat.zero_le n)))
  have hx_m := ProbabilityTheory.sgdIter_stronglyAdapted (x₀ := x₀) (η := η)
    stronglyMeasurable_const hg_m
  have hg_L2 : ∀ n, MemLp (g n) 2 μ := fun n ↦ (memLp_const (1 : ℝ)).mono'
    ((hg_m n).mono (ℱ.le (n + 1))).aestronglyMeasurable (ae_of_all _ fun b ↦ by
      by_cases hn : n = 0
      · subst hn; simpa [g] using hd_le1 0 b
      · simp only [g, hn, ↓reduceIte, norm_mul, norm_neg, Real.norm_eq_abs]
        have hp : |(1 / 2 : ℝ) ^ n| ≤ 1 :=
          (abs_of_nonneg (by positivity)).trans_le (pow_le_one₀ (by norm_num) (by norm_num))
        exact (mul_le_mul hp (by simpa only [Real.norm_eq_abs] using hd_le1 0 b)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hx_L2 := ProbabilityTheory.sgdIter_memLp (η := η) (memLp_const (0 : ℝ)) hg_L2
  have horacle : IsStochasticOracle id (sgdIterate x₀ g η) g ℱ μ 0 1 := by
    refine ⟨le_rfl, zero_le_one, hg_m, hg_L2, hx_m, hx_L2, fun n ↦ ?_, fun n ↦ ?_⟩
    · rw [show g n = sgdIterate x₀ g η n + d n from funext (hg_eq n)]
      have hce := condExp_of_stronglyMeasurable (ℱ.le n) (hx_m n) ((hx_L2 n).integrable one_le_two)
      filter_upwards [condExp_add ((hx_L2 n).integrable one_le_two) (hd.integrable n) (ℱ n),
        hd.condExp_ae_eq_zero n] with b ha h0
      simp only [Pi.add_apply, Pi.zero_apply] at ha h0 ⊢; rw [ha, hce, h0, add_zero]; rfl
    · rw [show (fun b ↦ ‖g n b - id (sgdIterate x₀ g η n b)‖ ^ 2) = fun b ↦ ‖d n b‖ ^ 2 by
        ext b; simp [hg_eq n b]]
      have hm := condExp_mono ((hd_L2 n).integrable_norm_pow (by norm_num))
        (integrable_const (1 : ℝ)) (Filter.Eventually.of_forall fun b ↦ by
          nlinarith [hd_le1 n b, norm_nonneg (d n b)]) (μ := μ) (m := ℱ n)
      rw [condExp_const (ℱ.le n) (1 : ℝ)] at hm; filter_upwards [hm] with b hb; simpa using hb
  have hdiss : IsRDissipative (id : ℝ → ℝ) 0 1 0 0 :=
    Optimization.isRDissipative_iff.mpr ⟨zero_lt_one, le_rfl, le_rfl, fun x _ ↦ by simp⟩
  refine ⟨μ, ℱ, x₀, g, η, hμ, TauCeti.hasLipschitzGrad_half_norm_sq, rfl, hdiss, horacle,
    stronglyMeasurable_const, memLp_const 0, fun _ ↦ by norm_num [η], fun _ ↦ by norm_num [η],
    by simp [g, x₀, hd1], fun n ↦ by
      simpa only [show sgdQuadRadiusSq 1 0 0 1 0 1 = 1 by
        simp [sgdQuadRadiusSq_apply, sgdQuadEffTheta₂_apply]] using
        thm_sgd_general (xStar := (0 : ℝ)) zero_lt_one TauCeti.hasLipschitzGrad_half_norm_sq rfl
          hdiss horacle stronglyMeasurable_const (memLp_const 0)
          (fun _ ↦ by norm_num [η]) (fun _ ↦ by norm_num [η]) n⟩
end NonVacuity

end Papers.arxiv_2201_10245
