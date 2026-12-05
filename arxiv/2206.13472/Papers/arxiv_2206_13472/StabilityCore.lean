/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Rigollet, Austin J. Stromme, "On
   the sample complexity of entropic optimal transport", arXiv:2206.13472 (v1),
   https://arxiv.org/abs/2206.13472. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_13472.EOTDuality
public import Papers.arxiv_2206_13472.EmpiricalDual
public import Papers.arxiv_2206_13472.Optimization

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2206_13472.Concentration
import all Papers.arxiv_2206_13472.EOTDuality
import all Papers.arxiv_2206_13472.EmpiricalDual

/-!
# Empirical-Population Stability Core for Entropic Optimal Transport

Core stability bridge between the empirical and population entropic OT dual problems:
shifted potentials (`barFStar`, `barGStar`), PL (`eq:boundgrad1`) and error (`eq:EB`) bounds,
Lipschitz comparison inequalities (`prop:lipschitz`), gradient deviation (`lem:emp_dev_gradphi`),
and the `L^2` bridge (`lem:pop_to_emp_norms_expectation`) with constant `popToEmpConst`.

## Main declarations

* `barFStar`, `barGStar`, `pairCostMat`, `empDualGradNormSqStar`, `measurable_barFStar`,
  `measurable_barGStar`, `measurable_empDualGradNormSqStar`, `barFStar_add_barGStar`,
  `abs_barFStar_le_two`, `abs_barGStar_le_two`, `barPair_mem_empPotBall_two`,
  `empPotVec_mem_empPotBall_two`, `empEntropicCost_eq_empDualObjMat`, `empDualObjMat_bar_eq`,
  `empDualObjMat_sub_star_nonneg`, `empDualObjMat_sub_star_le`, `empPairNormSq_sub_bar_le`,
  `empDualGradNormSqStar_le`
* `abs_barFStar_sub_empDualPotentialF_le`, `abs_barGStar_sub_empDualPotentialG_le_of_col`,
  `abs_barGStar_sub_empDualPotentialG_le`, `abs_popDensity_sub_empDensity_le`
* `integral_empDualGradNormSqStar_le`
* `popToEmpConst`, `popToEmpConst_pos`,
  `integral_integral_empDualPotentialF_sub_barFStar_sq_le`,
  `integral_integral_empDualPotentialG_sub_barGStar_sq_le`

## Source correspondence

* `main.tex`: Sections 2.1, 5.1 (`eq:EB`, `prop:lipschitz`),
  5.2 (`lem:emp_dev_gradphi`, `eq:boundgrad1`, `lem:pop_to_emp_norms_expectation`),
  Appendix B.3 (`subsec:lipschitz`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal

open ProbabilityTheory

namespace Papers.arxiv_2206_13472

variable {d : ℕ}
local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

private theorem popDualPotentialF_eq (η : ℝ) (μ ν : Measure ℝᵈ) (x : ℝᵈ) :
    popDualPotentialF η μ ν x = -(1 / η) * Real.log
      (∫ y, Real.exp (-η * ‖x - y‖ ^ 2 + η * popDualPotentialG η μ ν y) ∂ν) := rfl

private theorem popDensity_eq (η : ℝ) (μ ν : Measure ℝᵈ) (x y : ℝᵈ) :
    popDensity η μ ν x y = Real.exp (-η *
      (‖x - y‖ ^ 2 - popDualPotentialF η μ ν x - popDualPotentialG η μ ν y)) := rfl

private theorem empDualPotentialF_eq {n : ℕ} (η : ℝ) (x y : Fin n → ℝᵈ) (u : ℝᵈ) :
    empDualPotentialF η x y u = -(1 / η) * Real.log ((n : ℝ)⁻¹ *
      ∑ j, Real.exp (-η * ‖u - y j‖ ^ 2 + η * empPotVecG η x y j)) := rfl

private theorem empDualPotentialG_eq {n : ℕ} (η : ℝ) (x y : Fin n → ℝᵈ) (v : ℝᵈ) :
    empDualPotentialG η x y v = -(1 / η) * Real.log ((n : ℝ)⁻¹ *
      ∑ i, Real.exp (-η * ‖x i - v‖ ^ 2 + η * empPotVecF η x y i)) := rfl

private theorem empDensity_eq {n : ℕ} (η : ℝ) (x y : Fin n → ℝᵈ) (u v : ℝᵈ) :
    empDensity η x y u v = Real.exp (-η *
      (‖u - v‖ ^ 2 - empDualPotentialF η x y u - empDualPotentialG η x y v)) := rfl

private theorem avg_le_of_le {n : ℕ} (hn : 0 < n) {C : ℝ} {f : Fin n → ℝ}
    (hf : ∀ j, f j ≤ C) : (n : ℝ)⁻¹ * ∑ j, f j ≤ C := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hf j) (by positivity)).trans_eq ?_
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hn0]

private theorem avg_ge_of_ge {n : ℕ} (hn : 0 < n) {C : ℝ} {f : Fin n → ℝ}
    (hf : ∀ j, C ≤ f j) : C ≤ (n : ℝ)⁻¹ * ∑ j, f j := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 : C = (n : ℝ)⁻¹ * ∑ _j : Fin n, C := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hn0]
  exact h1.trans_le (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hf j) (by positivity))

/-! ### 1. Shifted population potentials and empirical-population bridge -/

/-- Shifted population first dual potential `f_⋆(u) + n⁻¹ ∑ j, g_⋆(y_j)`. -/
noncomputable def barFStar {n : ℕ} (η : ℝ) (μ ν : Measure ℝᵈ) (y : Fin n → ℝᵈ)
    (u : ℝᵈ) : ℝ :=
  popDualPotentialF η μ ν u + (n : ℝ)⁻¹ * ∑ j : Fin n, popDualPotentialG η μ ν (y j)

/-- Defining equation for `ProbabilityTheory.EntropicOT.barFStar`. -/
theorem barFStar_def {n : ℕ} (η : ℝ) (μ ν : Measure ℝᵈ) (y : Fin n → ℝᵈ)
    (u : ℝᵈ) : barFStar η μ ν y u =
    popDualPotentialF η μ ν u + (n : ℝ)⁻¹ * ∑ j, popDualPotentialG η μ ν (y j) := rfl

/-- Shifted population second dual potential `g_⋆(v) - n⁻¹ ∑ j, g_⋆(y_j)`. -/
noncomputable def barGStar {n : ℕ} (η : ℝ) (μ ν : Measure ℝᵈ) (y : Fin n → ℝᵈ)
    (v : ℝᵈ) : ℝ :=
  popDualPotentialG η μ ν v - (n : ℝ)⁻¹ * ∑ j : Fin n, popDualPotentialG η μ ν (y j)

/-- Defining equation for `ProbabilityTheory.EntropicOT.barGStar`. -/
theorem barGStar_def {n : ℕ} (η : ℝ) (μ ν : Measure ℝᵈ) (y : Fin n → ℝᵈ)
    (v : ℝᵈ) : barGStar η μ ν y v =
    popDualPotentialG η μ ν v - (n : ℝ)⁻¹ * ∑ j, popDualPotentialG η μ ν (y j) := rfl

/-- Empirical pairwise squared-distance cost matrix `C_{ij} = ‖x_i - y_j‖ ^ 2`. -/
noncomputable def pairCostMat {n : ℕ} (x y : Fin n → ℝᵈ) (i j : Fin n) : ℝ :=
  ‖x i - y j‖ ^ 2

/-- Defining equation for `ProbabilityTheory.EntropicOT.pairCostMat`. -/
theorem pairCostMat_def {n : ℕ} (x y : Fin n → ℝᵈ) (i j : Fin n) :
    pairCostMat x y i j = ‖x i - y j‖ ^ 2 := rfl

/-- Squared empirical dual gradient norm `‖∇Φ_n(f_⋆, g_⋆)‖_n^2` at `f_⋆, g_⋆`. -/
noncomputable def empDualGradNormSqStar {n : ℕ} (η : ℝ) (μ ν : Measure ℝᵈ)
    (x y : Fin n → ℝᵈ) : ℝ :=
  empDualGradNormSqMat η (pairCostMat x y)
    (fun i ↦ popDualPotentialF η μ ν (x i)) (fun j ↦ popDualPotentialG η μ ν (y j))

/-- Defining equation for `ProbabilityTheory.EntropicOT.empDualGradNormSqStar`. -/
theorem empDualGradNormSqStar_def {n : ℕ} (η : ℝ) (μ ν : Measure ℝᵈ)
    (x y : Fin n → ℝᵈ) : empDualGradNormSqStar η μ ν x y =
    empDualGradNormSqMat η (pairCostMat x y) (fun i ↦ popDualPotentialF η μ ν (x i))
      (fun j ↦ popDualPotentialG η μ ν (y j)) := rfl

/-- Joint measurability of `barFStar` in `(y, u)`. -/
@[fun_prop]
theorem measurable_barFStar {n : ℕ} (η : ℝ) (μ ν : Measure ℝᵈ) [SFinite ν] :
    Measurable (fun p : (Fin n → ℝᵈ) × ℝᵈ ↦ barFStar η μ ν p.1 p.2) := by
  simp only [barFStar_def]
  exact ((measurable_popDualPotentialF η μ ν).comp measurable_snd).add (measurable_const.mul
    (Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_popDualPotentialG η μ ν).comp ((measurable_pi_apply j).comp measurable_fst)))

/-- Joint measurability of `barGStar` in `(y, v)`. -/
@[fun_prop]
theorem measurable_barGStar {n : ℕ} (η : ℝ) (μ ν : Measure ℝᵈ) :
    Measurable (fun p : (Fin n → ℝᵈ) × ℝᵈ ↦ barGStar η μ ν p.1 p.2) := by
  simp only [barGStar_def]
  exact ((measurable_popDualPotentialG η μ ν).comp measurable_snd).sub (measurable_const.mul
    (Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_popDualPotentialG η μ ν).comp ((measurable_pi_apply j).comp measurable_fst)))

/-- Joint measurability of `empDualGradNormSqStar` in `(x, y)`. -/
@[fun_prop]
theorem measurable_empDualGradNormSqStar {n : ℕ} (η : ℝ) (μ ν : Measure ℝᵈ)
    [SFinite ν] : Measurable (fun p : (Fin n → ℝᵈ) × (Fin n → ℝᵈ) ↦
      empDualGradNormSqStar η μ ν p.1 p.2) := by
  simp only [empDualGradNormSqStar_def, empDualGradNormSqMat_def, empPairNormSq_def,
    empPairInner_def, empDualGradFMat_def, empDualGradGMat_def, pairCostMat_def]
  have hE : ∀ i j : Fin n, Measurable (fun p : (Fin n → ℝᵈ) × (Fin n → ℝᵈ) ↦
      Real.exp (-η * ‖p.1 i - p.2 j‖ ^ 2 + η * popDualPotentialF η μ ν (p.1 i) +
        η * popDualPotentialG η μ ν (p.2 j))) := fun i j ↦
    Real.measurable_exp.comp (((measurable_const.mul ((((measurable_pi_apply i).comp
      measurable_fst).sub ((measurable_pi_apply j).comp measurable_snd)).norm.pow_const 2)).add
      (measurable_const.mul ((measurable_popDualPotentialF η μ ν).comp
        ((measurable_pi_apply i).comp measurable_fst)))).add
      (measurable_const.mul ((measurable_popDualPotentialG η μ ν).comp
        ((measurable_pi_apply j).comp measurable_snd))))
  have hr : ∀ i : Fin n, Measurable (fun p : (Fin n → ℝᵈ) × (Fin n → ℝᵈ) ↦
      1 - (n : ℝ)⁻¹ * ∑ j, Real.exp (-η * ‖p.1 i - p.2 j‖ ^ 2 +
        η * popDualPotentialF η μ ν (p.1 i) + η * popDualPotentialG η μ ν (p.2 j))) :=
    fun i ↦ measurable_const.sub
      (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ hE i j))
  have hc : ∀ j : Fin n, Measurable (fun p : (Fin n → ℝᵈ) × (Fin n → ℝᵈ) ↦
      1 - (n : ℝ)⁻¹ * ∑ i, Real.exp (-η * ‖p.1 i - p.2 j‖ ^ 2 +
        η * popDualPotentialF η μ ν (p.1 i) + η * popDualPotentialG η μ ν (p.2 j))) :=
    fun j ↦ measurable_const.sub
      (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ hE i j))
  exact (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ (hr i).mul (hr i))).add
    (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ (hc j).mul (hc j)))

/-- Shift cancellation: `barFStar η μ ν y u + barGStar η μ ν y v = f_⋆ u + g_⋆ v`. -/
theorem barFStar_add_barGStar {n : ℕ} (η : ℝ) (μ ν : Measure ℝᵈ) (y : Fin n → ℝᵈ)
    (u v : ℝᵈ) :
    barFStar η μ ν y u + barGStar η μ ν y v =
      popDualPotentialF η μ ν u + popDualPotentialG η μ ν v := by
  rw [barFStar_def, barGStar_def]; ring

private theorem abs_avg_popDualPotentialG_le_one {n : ℕ} (η : ℝ) (μ ν : Measure ℝᵈ)
    (y : Fin n → ℝᵈ) :
    |(n : ℝ)⁻¹ * ∑ j : Fin n, popDualPotentialG η μ ν (y j)| ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    exact (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans
      (avg_le_of_le hn fun j ↦ abs_popDualPotentialG_le_one η μ ν (y j))

/-- Uniform bound `|barFStar η μ ν y u| ≤ 2` when `‖u‖ ≤ 1 / 2`. -/
theorem abs_barFStar_le_two {n : ℕ} {η : ℝ} (hη : 0 < η) {μ ν : Measure ℝᵈ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2)
    (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) (y : Fin n → ℝᵈ) {u : ℝᵈ} (hu : ‖u‖ ≤ 1 / 2) :
    |barFStar η μ ν y u| ≤ 2 := by
  rw [barFStar_def]
  have hf : |popDualPotentialF η μ ν u| ≤ 1 := abs_le.mpr
    ⟨neg_one_le_popDualPotentialF hη μ ν u, popDualPotentialF_le_one hη hμ hν hu⟩
  exact (abs_add_le _ _).trans (by linarith [abs_avg_popDualPotentialG_le_one η μ ν y])

/-- Uniform bound `|barGStar η μ ν y v| ≤ 2` everywhere. -/
theorem abs_barGStar_le_two {n : ℕ} (η : ℝ) (μ ν : Measure ℝᵈ) (y : Fin n → ℝᵈ)
    (v : ℝᵈ) : |barGStar η μ ν y v| ≤ 2 := by
  rw [barGStar_def]
  exact (abs_sub _ _).trans (by
    linarith [abs_popDualPotentialG_le_one η μ ν v, abs_avg_popDualPotentialG_le_one η μ ν y])

/-- Zero-sum normalization of `barGStar` on the empirical sample `y`. -/
theorem sum_barGStar_eq_zero {n : ℕ} (hn : 0 < n) (η : ℝ) (μ ν : Measure ℝᵈ)
    (y : Fin n → ℝᵈ) : ∑ j : Fin n, barGStar η μ ν y (y j) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [barGStar_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn0]; ring

/-- The shifted population potential pair on `(x, y)` lies in `empPotBall n 2`. -/
theorem barPair_mem_empPotBall_two {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {x : Fin n → ℝᵈ} (y : Fin n → ℝᵈ) (hx : ∀ i, ‖x i‖ ≤ 1 / 2) :
    (fun i ↦ barFStar η μ ν y (x i), fun j ↦ barGStar η μ ν y (y j)) ∈
      empPotBall n 2 :=
  mem_empPotBall.mpr ⟨fun i ↦ abs_barFStar_le_two hη hμ hν y (hx i),
    fun j ↦ abs_barGStar_le_two η μ ν y (y j), sum_barGStar_eq_zero hn η μ ν y⟩

/-- `(empPotVecF η x y, empPotVecG η x y)` lies in `empPotBall n 2`. -/
theorem empPotVec_mem_empPotBall_two {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {x y : Fin n → ℝᵈ} (hx : ∀ i, ‖x i‖ ≤ 1 / 2) (hy : ∀ j, ‖y j‖ ≤ 1 / 2) :
    (empPotVecF η x y, empPotVecG η x y) ∈ empPotBall n 2 :=
  mem_empPotBall.mpr ⟨fun i ↦ (abs_empPotVecF_le_one hn hη hx hy i).trans (by norm_num),
    fun j ↦ (abs_empPotVecG_le_one hn hη hx hy j).trans (by norm_num),
    sum_empPotVecG_eq_zero hn η x y⟩

private theorem pairCostMat_bounds {n : ℕ} {x y : Fin n → ℝᵈ}
    (hx : ∀ i, ‖x i‖ ≤ 1 / 2) (hy : ∀ j, ‖y j‖ ≤ 1 / 2) (i j : Fin n) :
    0 ≤ pairCostMat x y i j ∧ pairCostMat x y i j ≤ 1 := by
  rw [pairCostMat_def]
  exact ⟨sq_nonneg _, pow_le_one₀ (norm_nonneg _)
    ((norm_sub_le (x i) (y j)).trans (by linarith [hx i, hy j]))⟩

/-- The empirical entropic cost equals `empDualObjMat` at `(empPotVecF, empPotVecG)`. -/
theorem empEntropicCost_eq_empDualObjMat {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    (x y : Fin n → ℝᵈ) :
    empEntropicCost η x y =
      empDualObjMat η (pairCostMat x y) (empPotVecF η x y) (empPotVecG η x y) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [empEntropicCost_eq hn hη x y, empDualObjMat_def]
  simp only [pairCostMat_def, sum_empPotVecG_eq_zero hn η x y, mul_zero, add_zero]
  have hsum : (n : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, Real.exp (-η * ‖x i - y j‖ ^ 2 +
      η * empPotVecF η x y i + η * empPotVecG η x y j) = 1 := by
    rw [show (n : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, Real.exp (-η * ‖x i - y j‖ ^ 2 +
        η * empPotVecF η x y i + η * empPotVecG η x y j) = (n : ℝ)⁻¹ * ∑ i, ((n : ℝ)⁻¹ *
        ∑ j, Real.exp (-η * ‖x i - y j‖ ^ 2 + η * empPotVecF η x y i +
          η * empPotVecG η x y j)) by simp_rw [← Finset.mul_sum]; ring]
    simp_rw [empPotVec_row_avg_eq_one hn hη x y]
    simp [nsmul_eq_mul, inv_mul_cancel₀ hn0]
  rw [hsum, sub_self, mul_zero, sub_zero]

/-- Translation invariance of `empDualObjMat` for `(barFStar, barGStar)`. -/
theorem empDualObjMat_bar_eq {n : ℕ} (hn : 0 < n) (η : ℝ) (μ ν : Measure ℝᵈ)
    (x y : Fin n → ℝᵈ) :
    empDualObjMat η (pairCostMat x y)
        (fun i ↦ barFStar η μ ν y (x i)) (fun j ↦ barGStar η μ ν y (y j)) =
      empDualObjMat η (pairCostMat x y)
        (fun i ↦ popDualPotentialF η μ ν (x i))
        (fun j ↦ popDualPotentialG η μ ν (y j)) := by
  simpa only [barFStar_def, barGStar_def] using empDualObjMat_add_sub hn η (pairCostMat x y)
    (fun i ↦ popDualPotentialF η μ ν (x i)) (fun j ↦ popDualPotentialG η μ ν (y j))
    ((n : ℝ)⁻¹ * ∑ j : Fin n, popDualPotentialG η μ ν (y j))

private theorem empDualGradNormSqMat_bar_eq {n : ℕ} (η : ℝ) (μ ν : Measure ℝᵈ)
    (x y : Fin n → ℝᵈ) : empDualGradNormSqMat η (pairCostMat x y)
      (fun i ↦ barFStar η μ ν y (x i)) (fun j ↦ barGStar η μ ν y (y j)) =
      empDualGradNormSqStar η μ ν x y := by
  simpa only [barFStar_def, barGStar_def, empDualGradNormSqStar_def] using
    empDualGradNormSqMat_add_sub η (pairCostMat x y)
      (fun i ↦ popDualPotentialF η μ ν (x i)) (fun j ↦ popDualPotentialG η μ ν (y j))
      ((n : ℝ)⁻¹ * ∑ j : Fin n, popDualPotentialG η μ ν (y j))

/-- Nonnegativity of `empEntropicCost η x y - empDualObjMat η (pairCostMat x y) f_* g_*`. -/
theorem empDualObjMat_sub_star_nonneg {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    (μ ν : Measure ℝᵈ) (x y : Fin n → ℝᵈ) :
    0 ≤ empEntropicCost η x y - empDualObjMat η (pairCostMat x y)
      (fun i ↦ popDualPotentialF η μ ν (x i))
      (fun j ↦ popDualPotentialG η μ ν (y j)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [empEntropicCost_eq hn hη x y, empDualObjMat_def]
  set f₀ := empPotVecF η x y; set g₀ := empPotVecG η x y
  set f := fun i ↦ popDualPotentialF η μ ν (x i)
  set g := fun j ↦ popDualPotentialG η μ ν (y j)
  let p : Fin n → Fin n → ℝ := fun i j ↦
    Real.exp (-η * ‖x i - y j‖ ^ 2 + η * f₀ i + η * g₀ j)
  have hp_r : ∀ i, ∑ j, p i j = (n : ℝ) := fun i ↦ by
    simpa [p, ← mul_assoc, mul_inv_cancel₀ hn0] using
      congrArg ((n : ℝ) * ·) (empPotVec_row_avg_eq_one hn hη x y i)
  have hp_c : ∀ j, ∑ i, p i j = (n : ℝ) := fun j ↦ by
    simpa [p, ← mul_assoc, mul_inv_cancel₀ hn0] using
      congrArg ((n : ℝ) * ·) (empPotVec_col_avg_eq_one hn hη x y j)
  have hraw := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ show
      p i j + p i j * (η * ((f i - f₀ i) + (g j - g₀ j))) ≤
        Real.exp (-η * pairCostMat x y i j + η * f i + η * g j) from by
      have hadd : 1 + η * ((f i - f₀ i) + (g j - g₀ j)) ≤
          Real.exp (η * ((f i - f₀ i) + (g j - g₀ j))) := by
        linarith [Real.add_one_le_exp (η * ((f i - f₀ i) + (g j - g₀ j)))]
      have h1 := mul_le_mul_of_nonneg_left hadd
        (Real.exp_pos (-η * ‖x i - y j‖ ^ 2 + η * f₀ i + η * g₀ j)).le
      rw [mul_add, mul_one] at h1
      exact h1.trans_eq <| by simp only [pairCostMat_def, ← Real.exp_add]; congr 1; ring
  have hsp : ∑ i, ∑ j, p i j = (n : ℝ) ^ 2 := by
    simp [hp_r, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsfg : ∑ i, ∑ j, p i j * (η * ((f i - f₀ i) + (g j - g₀ j))) =
      (n : ℝ) * η * (∑ i, (f i - f₀ i) + ∑ j, (g j - g₀ j)) := by
    have h1 : ∀ i j, p i j * (η * ((f i - f₀ i) + (g j - g₀ j))) =
        η * (p i j * (f i - f₀ i)) + η * (p i j * (g j - g₀ j)) := fun i j ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp_r]
    rw [Finset.sum_comm (f := fun i j ↦ p i j * (g j - g₀ j))]
    simp_rw [← Finset.sum_mul, hp_c, ← Finset.mul_sum]; ring
  simp only [Finset.sum_add_distrib, hsp, hsfg] at hraw
  have havg := mul_le_mul_of_nonneg_left hraw (by positivity : 0 ≤ (n : ℝ)⁻¹ ^ 2)
  have heq : (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) ^ 2 + (n : ℝ) * η * (∑ i, (f i - f₀ i) +
      ∑ j, (g j - g₀ j))) = 1 + η * ((n : ℝ)⁻¹ * ∑ i, (f i - f₀ i) +
      (n : ℝ)⁻¹ * ∑ j, (g j - g₀ j)) := by field_simp [hn0]
  have hmul : η * ((n : ℝ)⁻¹ * ∑ i, (f i - f₀ i) + (n : ℝ)⁻¹ * ∑ j, (g j - g₀ j)) ≤
      (n : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, Real.exp (-η * pairCostMat x y i j + η * f i + η * g j) -
        1 := by linarith
  have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hη.le)
  rw [← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul] at hdiv
  have hg₀ : ∑ j, g₀ j = 0 := sum_empPotVecG_eq_zero hn η x y
  simp_rw [Finset.sum_sub_distrib, hg₀, sub_zero, mul_sub] at hdiv; linarith

/-- Empirical dual PL inequality (`eq:boundgrad1`) instantiated at population potentials. -/
theorem empDualObjMat_sub_star_le {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {x y : Fin n → ℝᵈ} (hx : ∀ i, ‖x i‖ ≤ 1 / 2) (hy : ∀ j, ‖y j‖ ≤ 1 / 2) :
    empEntropicCost η x y - empDualObjMat η (pairCostMat x y)
        (fun i ↦ popDualPotentialF η μ ν (x i))
        (fun j ↦ popDualPotentialG η μ ν (y j)) ≤
      (Real.exp (5 * η) / (2 * η)) * empDualGradNormSqStar η μ ν x y := by
  rw [empEntropicCost_eq_empDualObjMat hn hη x y, ← empDualObjMat_bar_eq hn η μ ν x y]
  have hpl := empDualObjMat_pl hn hη (by norm_num : (0 : ℝ) < 2) (pairCostMat_bounds hx hy)
    (empPotVec_mem_empPotBall_two hn hη hx hy) (barPair_mem_empPotBall_two hn hη hμ hν y hx)
  rwa [show η * (2 * (2 : ℝ) + 1) = 5 * η by ring, empDualGradNormSqMat_bar_eq] at hpl

/-- Quadratic error bound (`eq:EB`) comparing `(empPotVecF, empPotVecG)` to
`(barFStar, barGStar)`. -/
theorem empPairNormSq_sub_bar_le {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {x y : Fin n → ℝᵈ} (hx : ∀ i, ‖x i‖ ≤ 1 / 2) (hy : ∀ j, ‖y j‖ ≤ 1 / 2) :
    empPairNormSq (empPotVecF η x y - fun i ↦ barFStar η μ ν y (x i))
        (empPotVecG η x y - fun j ↦ barGStar η μ ν y (y j)) ≤
      (Real.exp (10 * η) / η ^ 2) * empDualGradNormSqStar η μ ν x y := by
  have heb := empDualObjMat_error_bound_of_grad_eq_zero hn hη (pairCostMat_bounds hx hy)
    (empPotVec_mem_empPotBall_two hn hη hx hy)
    (fun i ↦ by rw [empDualGradFMat_def]; simp only [pairCostMat_def,
      empPotVec_row_avg_eq_one hn hη x y i, sub_self])
    (fun j ↦ by rw [empDualGradGMat_def]; simp only [pairCostMat_def,
      empPotVec_col_avg_eq_one hn hη x y j, sub_self])
    (barPair_mem_empPotBall_two hn hη hμ hν y hx)
  rwa [empDualGradNormSqMat_bar_eq] at heb

/-- Nonnegativity of `empDualGradNormSqStar`. -/
theorem empDualGradNormSqStar_nonneg {n : ℕ} (η : ℝ) (μ ν : Measure ℝᵈ)
    (x y : Fin n → ℝᵈ) : 0 ≤ empDualGradNormSqStar η μ ν x y :=
  empPairNormSq_nonneg _ _

private theorem one_sub_avg_sq_le_of_nonneg_le {n : ℕ} (hn : 0 < n) {M : ℝ}
    {f : Fin n → ℝ} (h0 : ∀ j, 0 ≤ f j) (hM : ∀ j, f j ≤ M) :
    (1 - (n : ℝ)⁻¹ * ∑ j : Fin n, f j) ^ 2 ≤ (1 + M) ^ 2 := by
  rw [← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
  rw [abs_one, abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ h0 j))]
  linarith [avg_le_of_le hn hM]

/-- Uniform upper bound `empDualGradNormSqStar η μ ν x y ≤ 2 * (1 + Real.exp (5 * η)) ^ 2`
on the `1 / 2`-ball. -/
theorem empDualGradNormSqStar_le {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {x y : Fin n → ℝᵈ} (hx : ∀ i, ‖x i‖ ≤ 1 / 2) :
    empDualGradNormSqStar η μ ν x y ≤ 2 * (1 + Real.exp (5 * η)) ^ 2 := by
  have hp_le : ∀ i j : Fin n, Real.exp (-η * pairCostMat x y i j +
      η * popDualPotentialF η μ ν (x i) + η * popDualPotentialG η μ ν (y j)) ≤
      Real.exp (5 * η) := fun i j ↦ Real.exp_le_exp.mpr <| by
    rw [pairCostMat_def]
    nlinarith [sq_nonneg ‖x i - y j‖, popDualPotentialF_le_one hη hμ hν (hx i),
      (abs_le.mp (abs_popDualPotentialG_le_one η μ ν (y j))).2]
  rw [empDualGradNormSqStar_def, empDualGradNormSqMat_def, empPairNormSq_def, empPairInner_def]
  simp_rw [← sq, empDualGradFMat_def, empDualGradGMat_def]
  linarith [avg_le_of_le hn (fun i ↦ one_sub_avg_sq_le_of_nonneg_le hn
    (fun j ↦ (Real.exp_pos _).le) (hp_le i)), avg_le_of_le hn (fun j ↦
    one_sub_avg_sq_le_of_nonneg_le hn (fun i ↦ (Real.exp_pos _).le) (fun i ↦ hp_le i j))]

/-! ### 2. Comparison inequalities for dual potentials and densities (`prop:lipschitz`) -/

private theorem abs_log_sub_log_le {m A B : ℝ} (hm : 0 < m) (hA : m ≤ A) (hB : m ≤ B) :
    |Real.log A - Real.log B| ≤ m⁻¹ * |A - B| := by
  have hlog : ∀ {x y : ℝ}, m ≤ x → x ≤ y → Real.log y - Real.log x ≤ m⁻¹ * (y - x) :=
    fun {x y} hx hxy ↦ by
      have hx_pos := hm.trans_le hx; have hy_pos := hx_pos.trans_le hxy
      have h1 := Real.log_le_sub_one_of_pos (div_pos hy_pos hx_pos)
      rw [Real.log_div hy_pos.ne' hx_pos.ne'] at h1
      have h2 := div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hm hx
      linarith [show y / x - 1 = (y - x) / x by field_simp [hx_pos.ne'],
        show (y - x) / m = m⁻¹ * (y - x) by ring]
  rcases le_total A B with h | h
  · rw [abs_sub_comm (Real.log A), abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (hm.trans_le hA)
      h)), abs_sub_comm A, abs_of_nonneg (sub_nonneg.mpr h)]; exact hlog hA h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (hm.trans_le hB) h)),
      abs_of_nonneg (sub_nonneg.mpr h)]; exact hlog hB h

private theorem abs_exp_sub_exp_le {M a b : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
    |Real.exp a - Real.exp b| ≤ Real.exp M * |a - b| := by
  have hexp : ∀ {x y : ℝ}, y ≤ M → x ≤ y → Real.exp y - Real.exp x ≤ Real.exp M * (y - x) :=
    fun {x y} hy hxy ↦ by
      rw [show Real.exp y - Real.exp x = Real.exp y * (1 - Real.exp (x - y)) by
        rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]]
      exact (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (x - y)])
        (Real.exp_pos y).le).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hy) (sub_nonneg.mpr hxy))
  rcases le_total a b with h | h
  · rw [abs_sub_comm (Real.exp a), abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)),
      abs_sub_comm a, abs_of_nonneg (sub_nonneg.mpr h)]; exact hexp hb h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)),
      abs_of_nonneg (sub_nonneg.mpr h)]; exact hexp ha h

private theorem norm_sub_sq_le_one' {u v : ℝᵈ} (hu : ‖u‖ ≤ 1 / 2)
    (hv : ‖v‖ ≤ 1 / 2) : ‖u - v‖ ^ 2 ≤ 1 :=
  pow_le_one₀ (norm_nonneg _) ((norm_sub_le u v).trans (by linarith))

private theorem integrable_exp_kernel {η : ℝ} (hη : 0 < η) {ρ : Measure ℝᵈ}
    [IsProbabilityMeasure ρ] {pot : ℝᵈ → ℝ} (hpot : Measurable pot)
    (hbd : ∀ᵐ z ∂ρ, pot z ≤ 1) (u : ℝᵈ) :
    Integrable (fun z ↦ Real.exp (-η * ‖u - z‖ ^ 2 + η * pot z)) ρ := by
  have hm : Measurable (fun z : ℝᵈ ↦ Real.exp (-η * ‖u - z‖ ^ 2 + η * pot z)) :=
    Real.measurable_exp.comp ((measurable_const.mul ((measurable_const.sub
      measurable_id).norm.pow_const 2)).add (measurable_const.mul hpot))
  refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp η) ?_
  filter_upwards [hbd] with z hz
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  nlinarith [sq_nonneg ‖u - z‖]

private theorem logSumExp_diff_le {n : ℕ} (hn : 0 < n) {η L : ℝ} (hη : 0 < η)
    {pts a b : Fin n → ℝ} (ha_lo : ∀ j, -(1 + L) * η ≤ -η * pts j + η * a j)
    (hb_lo : ∀ j, -(1 + L) * η ≤ -η * pts j + η * b j)
    (ha_hi : ∀ j, -η * pts j + η * a j ≤ L * η)
    (hb_hi : ∀ j, -η * pts j + η * b j ≤ L * η) :
    |-(1 / η) * Real.log ((n : ℝ)⁻¹ * ∑ j, Real.exp (-η * pts j + η * a j)) -
        -(1 / η) * Real.log ((n : ℝ)⁻¹ * ∑ j, Real.exp (-η * pts j + η * b j))| ≤
      Real.exp ((1 + 2 * L) * η) * ((n : ℝ)⁻¹ * ∑ j, |a j - b j|) := by
  have hlog := abs_log_sub_log_le (Real.exp_pos (-(1 + L) * η))
    (avg_ge_of_ge hn fun j ↦ Real.exp_le_exp.mpr (ha_lo j))
    (avg_ge_of_ge hn fun j ↦ Real.exp_le_exp.mpr (hb_lo j))
  have hexp_diff : |(n : ℝ)⁻¹ * ∑ j, Real.exp (-η * pts j + η * a j) -
        (n : ℝ)⁻¹ * ∑ j, Real.exp (-η * pts j + η * b j)| ≤
      η * Real.exp (L * η) * ((n : ℝ)⁻¹ * ∑ j, |a j - b j|) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹),
      ← Finset.sum_sub_distrib]
    calc (n : ℝ)⁻¹ * |∑ j, (Real.exp (-η * pts j + η * a j) -
            Real.exp (-η * pts j + η * b j))|
        ≤ (n : ℝ)⁻¹ * ∑ j, |Real.exp (-η * pts j + η * a j) -
            Real.exp (-η * pts j + η * b j)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (n : ℝ)⁻¹ * ∑ j, (Real.exp (L * η) * (η * |a j - b j|)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
              (abs_exp_sub_exp_le (ha_hi j) (hb_hi j)).trans_eq <| by
                rw [show (-η * pts j + η * a j) - (-η * pts j + η * b j) = η * (a j - b j)
                    by ring, abs_mul, abs_of_nonneg hη.le]) (by positivity)
      _ = η * Real.exp (L * η) * ((n : ℝ)⁻¹ * ∑ j, |a j - b j|) := by
            simp_rw [← Finset.mul_sum]; ring
  rw [show |-(1 / η) * Real.log ((n : ℝ)⁻¹ * ∑ j, Real.exp (-η * pts j + η * a j)) -
      -(1 / η) * Real.log ((n : ℝ)⁻¹ * ∑ j, Real.exp (-η * pts j + η * b j))| =
      η⁻¹ * |Real.log ((n : ℝ)⁻¹ * ∑ j, Real.exp (-η * pts j + η * a j)) -
      Real.log ((n : ℝ)⁻¹ * ∑ j, Real.exp (-η * pts j + η * b j))| by
    rw [← mul_sub, abs_mul, abs_neg, one_div, abs_of_nonneg (by positivity)]]
  refine (mul_le_mul_of_nonneg_left (hlog.trans (mul_le_mul_of_nonneg_left hexp_diff
    (by positivity))) (by positivity)).trans_eq ?_
  rw [show -(1 + L) * η = -((1 + L) * η) by ring, Real.exp_neg, inv_inv]
  have hexp : Real.exp ((1 + L) * η) * Real.exp (L * η) = Real.exp ((1 + 2 * L) * η) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← hexp]; field_simp [hη.ne']

private theorem lipschitz_split_bound {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {c I : ℝ} {pts fstar fbar fn : Fin n → ℝ}
    (hI_lo : Real.exp (-2 * η) ≤ I) (hA_lo : ∀ j, -2 * η ≤ -η * pts j + η * fstar j)
    (hfbar_bd : ∀ j, |fbar j| ≤ 2) (hfn_bd : ∀ j, |fn j| ≤ 2) (hpts_le : ∀ j, pts j ≤ 1)
    (hpts_nn : ∀ j, 0 ≤ pts j) (hfbar_eq : ∀ j, fbar j = fstar j - c) :
    |(-(1 / η) * Real.log I + c) -
        (-(1 / η) * Real.log ((n : ℝ)⁻¹ * ∑ j, Real.exp (-η * pts j + η * fn j)))| ≤
      (Real.exp (2 * η) / η) *
          |(n : ℝ)⁻¹ * ∑ j, Real.exp (-η * pts j + η * fstar j) - I| +
        Real.exp (5 * η) * ((n : ℝ)⁻¹ * ∑ j, |fbar j - fn j|) := by
  let A : ℝ := (n : ℝ)⁻¹ * ∑ j, Real.exp (-η * pts j + η * fstar j)
  let tF : ℝ :=
    -(1 / η) * Real.log ((n : ℝ)⁻¹ * ∑ j, Real.exp (-η * pts j + η * fbar j))
  have hA_pos : 0 < A := mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _)
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)))
  have htF_eq : tF = c - (1 / η) * Real.log A := by
    have hsum : (n : ℝ)⁻¹ * ∑ j, Real.exp (-η * pts j + η * fbar j) =
        Real.exp (-(η * c)) * A := by
      rw [show ∑ j, Real.exp (-η * pts j + η * fbar j) =
          ∑ j, Real.exp (-(η * c)) * Real.exp (-η * pts j + η * fstar j) from
        Finset.sum_congr rfl fun j _ ↦ by rw [← Real.exp_add, hfbar_eq j]; congr 1; ring,
        ← Finset.mul_sum]; dsimp only [A]; ring
    rw [show tF = -(1 / η) * Real.log (Real.exp (-(η * c)) * A) from
        congrArg (-(1 / η) * Real.log ·) hsum,
      Real.log_mul (Real.exp_ne_zero _) hA_pos.ne', Real.log_exp]
    field_simp [hη.ne']; ring
  have hterm1 : |(-(1 / η) * Real.log I + c) - tF| ≤ (Real.exp (2 * η) / η) * |A - I| := by
    rw [show (-(1 / η) * Real.log I + c) - tF = (1 / η) * (Real.log A - Real.log I) by
        rw [htF_eq]; ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / η), one_div]
    refine (mul_le_mul_of_nonneg_left (abs_log_sub_log_le (Real.exp_pos _)
      (avg_ge_of_ge hn fun j ↦ Real.exp_le_exp.mpr (hA_lo j)) hI_lo) (by positivity)).trans_eq ?_
    rw [show (-2 * η : ℝ) = -(2 * η) by ring, Real.exp_neg, inv_inv]; ring
  have hterm2 := logSumExp_diff_le hn hη (L := 2) (pts := pts) (a := fbar) (b := fn)
    (fun j ↦ by nlinarith [hpts_le j, (abs_le.mp (hfbar_bd j)).1])
    (fun j ↦ by nlinarith [hpts_le j, (abs_le.mp (hfn_bd j)).1])
    (fun j ↦ by nlinarith [hpts_nn j, (abs_le.mp (hfbar_bd j)).2])
    (fun j ↦ by nlinarith [hpts_nn j, (abs_le.mp (hfn_bd j)).2])
  rw [show (1 + 2 * (2 : ℝ)) * η = 5 * η by ring] at hterm2
  exact (abs_sub_le _ tF _).trans (add_le_add hterm1 hterm2)

/-- Potential comparison inequality (`prop:lipschitz`, `f` direction): for `‖u‖ ≤ 1 / 2`,
bounds `|barFStar η μ ν y u - empDualPotentialF η x y u|`. -/
theorem abs_barFStar_sub_empDualPotentialF_le {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) {x y : Fin n → ℝᵈ} (hx : ∀ i, ‖x i‖ ≤ 1 / 2)
    (hy : ∀ j, ‖y j‖ ≤ 1 / 2) {u : ℝᵈ} (hu : ‖u‖ ≤ 1 / 2) :
    |barFStar η μ ν y u - empDualPotentialF η x y u| ≤
      (Real.exp (2 * η) / η) * |(n : ℝ)⁻¹ * ∑ j,
          Real.exp (-η * ‖u - y j‖ ^ 2 + η * popDualPotentialG η μ ν (y j)) -
            ∫ z, Real.exp (-η * ‖u - z‖ ^ 2 + η * popDualPotentialG η μ ν z) ∂ν| +
        Real.exp (5 * η) *
          ((n : ℝ)⁻¹ * ∑ j, |barGStar η μ ν y (y j) - empPotVecG η x y j|) := by
  rw [barFStar_def, popDualPotentialF_eq, empDualPotentialF_eq]
  refine lipschitz_split_bound hn hη ?_ ?_ (fun j ↦ abs_barGStar_le_two η μ ν y (y j))
    (fun j ↦ (abs_empPotVecG_le_one hn hη hx hy j).trans (by norm_num))
    (fun j ↦ norm_sub_sq_le_one' hu (hy j)) (fun j ↦ sq_nonneg _)
    (fun j ↦ by rw [barGStar_def])
  · rw [show Real.exp (-2 * η) = ∫ _z : ℝᵈ, Real.exp (-2 * η) ∂ν by simp]
    refine integral_mono_ae (integrable_const _) (integrable_exp_kernel hη
      (measurable_popDualPotentialG η μ ν)
      (ae_of_all _ fun z ↦ (abs_le.mp (abs_popDualPotentialG_le_one η μ ν z)).2) u) ?_
    filter_upwards [hν] with z hz; rw [Real.exp_le_exp]
    nlinarith [norm_sub_sq_le_one' hu hz, (abs_le.mp (abs_popDualPotentialG_le_one η μ ν z)).1]
  · intro j; nlinarith [norm_sub_sq_le_one' hu (hy j),
      (abs_le.mp (abs_popDualPotentialG_le_one η μ ν (y j))).1]

/-- Pointwise `g`-potential comparison inequality (`prop:lipschitz`) at `v` with `‖v‖ ≤ 1 / 2`
satisfying `∫ z, popDensity η μ ν z v ∂μ = 1`. -/
theorem abs_barGStar_sub_empDualPotentialG_le_of_col {n : ℕ} (hn : 0 < n) {η : ℝ}
    (hη : 0 < η) {μ ν : Measure ℝᵈ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {x y : Fin n → ℝᵈ} (hx : ∀ i, ‖x i‖ ≤ 1 / 2) (hy : ∀ j, ‖y j‖ ≤ 1 / 2)
    {v : ℝᵈ} (hv : ‖v‖ ≤ 1 / 2) (hcol : ∫ z, popDensity η μ ν z v ∂μ = 1) :
    |barGStar η μ ν y v - empDualPotentialG η x y v| ≤
      (Real.exp (2 * η) / η) * |(n : ℝ)⁻¹ * ∑ i,
          Real.exp (-η * ‖x i - v‖ ^ 2 + η * popDualPotentialF η μ ν (x i)) -
            ∫ z, Real.exp (-η * ‖z - v‖ ^ 2 + η * popDualPotentialF η μ ν z) ∂μ| +
        Real.exp (5 * η) *
          ((n : ℝ)⁻¹ * ∑ i, |barFStar η μ ν y (x i) - empPotVecF η x y i|) := by
  have hg_eq : popDualPotentialG η μ ν v = -(1 / η) * Real.log
      (∫ z, Real.exp (-η * ‖z - v‖ ^ 2 + η * popDualPotentialF η μ ν z) ∂μ) := by
    have hsplit : (fun z ↦ popDensity η μ ν z v) = fun z ↦
        Real.exp (η * popDualPotentialG η μ ν v) *
          Real.exp (-η * ‖z - v‖ ^ 2 + η * popDualPotentialF η μ ν z) :=
      funext fun z ↦ by rw [popDensity_eq, ← Real.exp_add]; congr 1; ring
    rw [hsplit, integral_const_mul] at hcol
    rw [eq_inv_of_mul_eq_one_right hcol, ← Real.exp_neg, Real.log_exp]; field_simp [hη.ne']
  rw [barGStar_def, hg_eq, empDualPotentialG_eq, sub_eq_add_neg]
  refine lipschitz_split_bound hn hη ?_ ?_ (fun i ↦ abs_barFStar_le_two hη hμ hν y (hx i))
    (fun i ↦ (abs_empPotVecF_le_one hn hη hx hy i).trans (by norm_num))
    (fun i ↦ norm_sub_sq_le_one' (hx i) hv) (fun i ↦ sq_nonneg _)
    (fun i ↦ by rw [barFStar_def]; ring)
  · simp_rw [norm_sub_rev _ v]
    rw [show Real.exp (-2 * η) = ∫ _z : ℝᵈ, Real.exp (-2 * η) ∂μ by simp]
    refine integral_mono_ae (integrable_const _) (integrable_exp_kernel hη
      (measurable_popDualPotentialF η μ ν)
      ((ae_abs_popDualPotentialF_le_one hη hμ hν).mono fun z hz ↦ (abs_le.mp hz).2) v) ?_
    filter_upwards [hμ] with z hz; rw [Real.exp_le_exp, norm_sub_rev v z]
    nlinarith [norm_sub_sq_le_one' hz hv, neg_one_le_popDualPotentialF hη μ ν z]
  · intro i
    nlinarith [norm_sub_sq_le_one' (hx i) hv, neg_one_le_popDualPotentialF hη μ ν (x i)]

/-- Potential comparison inequality (`prop:lipschitz`, `g` direction) for `ν`-a.e. `v`. -/
theorem abs_barGStar_sub_empDualPotentialG_le {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {x y : Fin n → ℝᵈ} (hx : ∀ i, ‖x i‖ ≤ 1 / 2) (hy : ∀ j, ‖y j‖ ≤ 1 / 2) :
    ∀ᵐ v ∂ν, |barGStar η μ ν y v - empDualPotentialG η x y v| ≤
      (Real.exp (2 * η) / η) * |(n : ℝ)⁻¹ * ∑ i,
          Real.exp (-η * ‖x i - v‖ ^ 2 + η * popDualPotentialF η μ ν (x i)) -
            ∫ z, Real.exp (-η * ‖z - v‖ ^ 2 + η * popDualPotentialF η μ ν z) ∂μ| +
        Real.exp (5 * η) *
          ((n : ℝ)⁻¹ * ∑ i, |barFStar η μ ν y (x i) - empPotVecF η x y i|) :=
  (hν.and (popDensity_col_integral_eq_one hη hμ hν)).mono fun _ ⟨hv, hcol⟩ ↦
    abs_barGStar_sub_empDualPotentialG_le_of_col hn hη hμ hν hx hy hv hcol

/-- Density comparison inequality (`prop:lipschitz`, `eqn:pstar-pn`) on the `1 / 2`-ball. -/
theorem abs_popDensity_sub_empDensity_le {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {x y : Fin n → ℝᵈ} (hx : ∀ i, ‖x i‖ ≤ 1 / 2) (hy : ∀ j, ‖y j‖ ≤ 1 / 2)
    {u v : ℝᵈ} (hu : ‖u‖ ≤ 1 / 2) (hv : ‖v‖ ≤ 1 / 2) :
    |popDensity η μ ν u v - empDensity η x y u v| ≤
      η * Real.exp (4 * η) *
        (|barFStar η μ ν y u - empDualPotentialF η x y u| +
          |barGStar η μ ν y v - empDualPotentialG η x y v|) := by
  rw [popDensity_eq, empDensity_eq,
    show -η * (‖u - v‖ ^ 2 - popDualPotentialF η μ ν u - popDualPotentialG η μ ν v) =
      -η * ‖u - v‖ ^ 2 + η * (barFStar η μ ν y u + barGStar η μ ν y v) by
      rw [barFStar_add_barGStar]; ring,
    show -η * (‖u - v‖ ^ 2 - empDualPotentialF η x y u - empDualPotentialG η x y v) =
      -η * ‖u - v‖ ^ 2 +
        η * (empDualPotentialF η x y u + empDualPotentialG η x y v) by ring]
  have hM1 : -η * ‖u - v‖ ^ 2 + η * (barFStar η μ ν y u + barGStar η μ ν y v) ≤ 4 * η := by
    rw [barFStar_add_barGStar]
    nlinarith [sq_nonneg ‖u - v‖, popDualPotentialF_le_one hη hμ hν hu,
      (abs_le.mp (abs_popDualPotentialG_le_one η μ ν v)).2]
  have hM2 : -η * ‖u - v‖ ^ 2 +
      η * (empDualPotentialF η x y u + empDualPotentialG η x y v) ≤ 4 * η := by
    nlinarith [sq_nonneg ‖u - v‖, empDualPotentialF_le_two hn hη hx hy hu,
      empDualPotentialG_le_two hn hη hx hy hv]
  have hexp := abs_exp_sub_exp_le hM1 hM2
  rw [show (-η * ‖u - v‖ ^ 2 + η * (barFStar η μ ν y u + barGStar η μ ν y v)) -
      (-η * ‖u - v‖ ^ 2 + η * (empDualPotentialF η x y u + empDualPotentialG η x y v)) =
      η * ((barFStar η μ ν y u - empDualPotentialF η x y u) +
        (barGStar η μ ν y v - empDualPotentialG η x y v)) by ring,
    abs_mul, abs_of_nonneg hη.le] at hexp
  calc |Real.exp _ - Real.exp _|
      ≤ Real.exp (4 * η) * (η * |(barFStar η μ ν y u - empDualPotentialF η x y u) +
          (barGStar η μ ν y v - empDualPotentialG η x y v)|) := hexp
    _ ≤ Real.exp (4 * η) * (η * (|barFStar η μ ν y u - empDualPotentialF η x y u| +
          |barGStar η μ ν y v - empDualPotentialG η x y v|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_add_le _ _) hη.le)
            (Real.exp_pos _).le
    _ = η * Real.exp (4 * η) * (|barFStar η μ ν y u - empDualPotentialF η x y u| +
          |barGStar η μ ν y v - empDualPotentialG η x y v|) := by ring

/-! ### 3. Gradient deviation expectation (`lem:emp_dev_gradphi`) -/

private theorem integral_pi_avg_sq_le {E : Type*} [MeasurableSpace E] {n : ℕ} (hn : 0 < n)
    {ν : Measure E} [IsProbabilityMeasure ν] {ψ : E → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hψ_meas : Measurable ψ) (hψ_int : ∫ z, ψ z ∂ν = 0)
    (hψ_bd : ∀ᵐ z ∂ν, |ψ z| ≤ M) :
    ∫ y : Fin n → E, ((n : ℝ)⁻¹ * ∑ j, ψ (y j)) ^ 2 ∂(Measure.pi fun _ ↦ ν) ≤
      M ^ 2 / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmp : ∀ j : Fin n,
      MeasurePreserving (fun y : Fin n → E ↦ y j) (Measure.pi fun _ ↦ ν) ν :=
    fun j ↦ measurePreserving_eval (fun _ : Fin n ↦ ν) j
  have h_ae : ∀ j : Fin n, ∀ᵐ y ∂(Measure.pi fun _ : Fin n ↦ ν), |ψ (y j)| ≤ M :=
    fun j ↦ (hmp j).quasiMeasurePreserving.ae hψ_bd
  have hint : ∀ j l : Fin n,
      Integrable (fun y : Fin n → E ↦ ψ (y j) * ψ (y l)) (Measure.pi fun _ ↦ ν) :=
    fun j l ↦ Integrable.of_bound ((hψ_meas.comp (measurable_pi_apply j)).mul
      (hψ_meas.comp (measurable_pi_apply l))).aestronglyMeasurable (M ^ 2) <|
      (h_ae j).and (h_ae l) |>.mono fun y ⟨hj, hl⟩ ↦ by
        rw [Real.norm_eq_abs, abs_mul, sq]; exact mul_le_mul hj hl (abs_nonneg _) hM
  have hcross : ∀ j l : Fin n, j ≠ l →
      ∫ y : Fin n → E, ψ (y j) * ψ (y l) ∂(Measure.pi fun _ ↦ ν) = 0 :=
    fun j l hjl ↦ by
      have hind := (iIndepFun_pi (μ := fun _ : Fin n ↦ ν) (X := fun _ : Fin n ↦ (id : E → E))
        (fun _ ↦ aemeasurable_id)).indepFun hjl
      have hmul := hind.integral_fun_comp_mul_comp (measurable_pi_apply j).aemeasurable
        (measurable_pi_apply l).aemeasurable
        hψ_meas.aestronglyMeasurable hψ_meas.aestronglyMeasurable
      dsimp only [id] at hmul
      have hj0 : ∫ y : Fin n → E, ψ (y j) ∂(Measure.pi fun _ ↦ ν) = 0 := by
        rw [← integral_map (measurable_pi_apply j).aemeasurable hψ_meas.aestronglyMeasurable,
          (hmp j).map_eq, hψ_int]
      rw [hmul, hj0, zero_mul]
  have hdiag : ∀ j : Fin n,
      ∫ y : Fin n → E, ψ (y j) * ψ (y j) ∂(Measure.pi fun _ ↦ ν) ≤ M ^ 2 := fun j ↦
    (integral_mono_ae (hint j j) (integrable_const _) <| (h_ae j).mono fun y hy ↦ by
      dsimp only; rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2).trans_eq
      (by simp)
  simp_rw [show ∀ y : Fin n → E, ((n : ℝ)⁻¹ * ∑ j, ψ (y j)) ^ 2 =
    (n : ℝ)⁻¹ ^ 2 * ∑ j, ∑ l, ψ (y j) * ψ (y l) from fun y ↦ by
      rw [mul_pow, sq (∑ j, ψ (y j)), Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _]
  rw [integral_const_mul,
    integral_finsetSum _ (fun j _ ↦ integrable_finsetSum _ (fun l _ ↦ hint j l))]
  have hsum : ∑ j, ∫ y : Fin n → E, ∑ l, ψ (y j) * ψ (y l) ∂(Measure.pi fun _ ↦ ν) =
      ∑ j, ∫ y : Fin n → E, ψ (y j) * ψ (y j) ∂(Measure.pi fun _ ↦ ν) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_finsetSum _ (fun l _ ↦ hint j l)]
      exact Finset.sum_eq_single j (fun l _ hlj ↦ hcross j l hlj.symm)
        (fun hj ↦ absurd (Finset.mem_univ j) hj)
  rw [hsum]
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hdiag j) (by positivity)).trans_eq
    (by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hn0])

private theorem empGrad_margin_bound {γ : Type*} [MeasurableSpace γ] {P₀ : Measure γ}
    {n : ℕ} (hn : 0 < n) {M : ℝ} (hM : 1 ≤ M)
    {ρ₁ ρ₂ : Measure ℝᵈ} [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
    {proj : γ → ℝᵈ × (Fin n → ℝᵈ)}
    (hproj : MeasurePreserving proj P₀ (ρ₁.prod (Measure.pi fun _ ↦ ρ₂)))
    (f : ℝᵈ → ℝᵈ → ℝ) (hf_meas : Measurable (Function.uncurry f))
    (hf0 : ∀ a b, 0 ≤ f a b) (hfM : ∀ᵐ a ∂ρ₁, ∀ᵐ b ∂ρ₂, f a b ≤ M)
    (hf_int : ∀ᵐ a ∂ρ₁, ∫ b, f a b ∂ρ₂ = 1)
    (hbd_prod : ∀ᵐ q ∂(ρ₁.prod (Measure.pi fun _ ↦ ρ₂)), ∀ j : Fin n, f q.1 (q.2 j) ≤ M) :
    Integrable (fun z ↦ (1 - (n : ℝ)⁻¹ * ∑ j, f (proj z).1 ((proj z).2 j)) ^ 2) P₀ ∧
      ∫ z, (1 - (n : ℝ)⁻¹ * ∑ j, f (proj z).1 ((proj z).2 j)) ^ 2 ∂P₀ ≤
        M ^ 2 / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let g : ℝᵈ × (Fin n → ℝᵈ) → ℝ :=
    fun q ↦ (1 - (n : ℝ)⁻¹ * ∑ j, f q.1 (q.2 j)) ^ 2
  have hg_meas : Measurable g := (measurable_const.sub (measurable_const.mul
    (Finset.measurable_sum _ fun j _ ↦ hf_meas.comp
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))))).pow_const 2
  have hg_int : Integrable g (ρ₁.prod (Measure.pi fun _ ↦ ρ₂)) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable ((1 + M) ^ 2) <|
      hbd_prod.mono fun q hq ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact one_sub_avg_sq_le_of_nonneg_le hn (fun j ↦ hf0 q.1 (q.2 j)) hq
  refine ⟨hproj.integrable_comp_of_integrable hg_int, ?_⟩
  have hmap : ∫ q, g q ∂(ρ₁.prod (Measure.pi fun _ ↦ ρ₂)) =
      ∫ z, g (proj z) ∂P₀ := by
    rw [← hproj.map_eq, integral_map hproj.measurable.aemeasurable hg_meas.aestronglyMeasurable]
  rw [← hmap, integral_prod _ hg_int]
  refine (integral_mono_ae hg_int.integral_prod_left
    (integrable_const (M ^ 2 / (n : ℝ))) ?_).trans_eq (by simp)
  filter_upwards [hfM, hf_int] with a haM ha1
  dsimp only [g]
  simp_rw [show ∀ y : Fin n → ℝᵈ,
    (1 - (n : ℝ)⁻¹ * ∑ j, f a (y j)) ^ 2 = ((n : ℝ)⁻¹ * ∑ j, (1 - f a (y j))) ^ 2 from
    fun y ↦ by congr 1; simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_sub]; field_simp [hn0]]
  have hm1 : Measurable (fun b : ℝᵈ ↦ f a b) :=
    hf_meas.comp (Measurable.prodMk measurable_const measurable_id)
  have hint1 : Integrable (fun b : ℝᵈ ↦ f a b) ρ₂ :=
    Integrable.of_bound hm1.aestronglyMeasurable M
      (haM.mono fun b hb ↦ by rw [Real.norm_of_nonneg (hf0 a b)]; exact hb)
  have hψ_meas : Measurable (fun b : ℝᵈ ↦ 1 - f a b) := measurable_const.sub hm1
  have hψ_int : ∫ b, (1 - f a b) ∂ρ₂ = 0 := by
    rw [integral_sub (integrable_const _) hint1, integral_const, ha1]; simp
  exact integral_pi_avg_sq_le hn (by linarith) hψ_meas hψ_int
    (haM.mono fun b hb ↦ abs_le.mpr ⟨by linarith [hf0 a b, hM], by linarith [hf0 a b]⟩)

private theorem measurable_popDensity_swap (η : ℝ) (μ ν : Measure ℝᵈ) [SFinite ν] :
    Measurable (Function.uncurry (fun b a ↦ popDensity η μ ν a b)) :=
  Measurable.comp (g := fun z : ℝᵈ × ℝᵈ ↦ popDensity η μ ν z.1 z.2)
    (f := Prod.swap) (measurable_popDensity η μ ν) measurable_swap

private theorem empGrad_row_bound {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) (i : Fin n) :
    Integrable (fun p : (Fin n → ℝᵈ) × (Fin n → ℝᵈ) ↦
      (1 - (n : ℝ)⁻¹ * ∑ j, popDensity η μ ν (p.1 i) (p.2 j)) ^ 2)
        ((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ ν)) ∧
      ∫ p : (Fin n → ℝᵈ) × (Fin n → ℝᵈ),
        (1 - (n : ℝ)⁻¹ * ∑ j, popDensity η μ ν (p.1 i) (p.2 j)) ^ 2
          ∂((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ ν)) ≤
        Real.exp (10 * η) / (n : ℝ) := by
  have hM : (1 : ℝ) ≤ Real.exp (5 * η) := Real.one_le_exp (by positivity)
  have hexp_sq : (Real.exp (5 * η)) ^ 2 = Real.exp (10 * η) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [← hexp_sq]
  exact empGrad_margin_bound hn hM
    ((measurePreserving_eval (fun _ : Fin n ↦ μ) i).prod (MeasurePreserving.id _))
    (popDensity η μ ν) (measurable_popDensity η μ ν) (popDensity_nonneg η μ ν)
    (hμ.mono fun a ha ↦ ae_of_all _ fun b ↦ popDensity_le_exp_five_eta hη hμ hν ha)
    (ae_of_all _ fun a ↦ popDensity_row_integral_eq_one hη μ ν a)
    ((measurePreserving_fst.quasiMeasurePreserving.ae hμ).mono fun q hq j ↦
      popDensity_le_exp_five_eta hη hμ hν hq)

private theorem empGrad_col_bound {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) (j : Fin n) :
    Integrable (fun p : (Fin n → ℝᵈ) × (Fin n → ℝᵈ) ↦
      (1 - (n : ℝ)⁻¹ * ∑ i, popDensity η μ ν (p.1 i) (p.2 j)) ^ 2)
        ((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ ν)) ∧
      ∫ p : (Fin n → ℝᵈ) × (Fin n → ℝᵈ),
        (1 - (n : ℝ)⁻¹ * ∑ i, popDensity η μ ν (p.1 i) (p.2 j)) ^ 2
          ∂((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ ν)) ≤
        Real.exp (10 * η) / (n : ℝ) := by
  have hM : (1 : ℝ) ≤ Real.exp (5 * η) := Real.one_le_exp (by positivity)
  have hexp_sq : (Real.exp (5 * η)) ^ 2 = Real.exp (10 * η) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [← hexp_sq]
  exact empGrad_margin_bound hn hM
    (((measurePreserving_eval (fun _ : Fin n ↦ ν) j).prod (MeasurePreserving.id _)).comp
      Measure.measurePreserving_swap)
    (fun b a ↦ popDensity η μ ν a b) (measurable_popDensity_swap η μ ν)
    (fun b a ↦ popDensity_nonneg η μ ν a b)
    (ae_of_all _ fun b ↦ hμ.mono fun a ha ↦ popDensity_le_exp_five_eta hη hμ hν ha)
    (popDensity_col_integral_eq_one hη hμ hν)
    ((measurePreserving_snd.quasiMeasurePreserving.ae (ae_all_iff.mpr fun i ↦
      (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving.ae hμ)).mono
      fun q hq i ↦ popDensity_le_exp_five_eta hη hμ hν (hq i))

/-- Gradient deviation expectation (`lem:emp_dev_gradphi`):
`E ‖∇Φ_n(f_⋆, g_⋆)‖_n^2 ≤ 2 * exp (10 * η) / n`. -/
theorem integral_empDualGradNormSqStar_le {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Fin n → Ω → ℝᵈ}
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ j, Measurable (Y j))
    (hX_map : ∀ i, P.map (X i) = μ) (hY_map : ∀ j, P.map (Y j) = ν)
    (hX_indep : iIndepFun X P) (hY_indep : iIndepFun Y P)
    (hXY_indep : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P) :
    ∫ ω, empDualGradNormSqStar η μ ν (fun i ↦ X i ω) (fun j ↦ Y j ω) ∂P ≤
      2 * Real.exp (10 * η) / (n : ℝ) := by
  have hmp := measurePreserving_samplePair hX_meas hY_meas hX_map hY_map hX_indep hY_indep hXY_indep
  rw [show ∫ ω, empDualGradNormSqStar η μ ν (fun i ↦ X i ω) (fun j ↦ Y j ω) ∂P =
      ∫ p : (Fin n → ℝᵈ) × (Fin n → ℝᵈ), empDualGradNormSqStar η μ ν p.1 p.2
        ∂((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ ν)) from by
    rw [← integral_map hmp.measurable.aemeasurable
      (measurable_empDualGradNormSqStar η μ ν).aestronglyMeasurable, hmp.map_eq]]
  have heq : ∀ p : (Fin n → ℝᵈ) × (Fin n → ℝᵈ),
      empDualGradNormSqStar η μ ν p.1 p.2 =
        (n : ℝ)⁻¹ * ∑ i, (1 - (n : ℝ)⁻¹ * ∑ j, popDensity η μ ν (p.1 i) (p.2 j)) ^ 2 +
        (n : ℝ)⁻¹ * ∑ j, (1 - (n : ℝ)⁻¹ * ∑ i, popDensity η μ ν (p.1 i) (p.2 j)) ^ 2 :=
    fun p ↦ by
      rw [empDualGradNormSqStar_def, empDualGradNormSqMat_def, empPairNormSq_def, empPairInner_def]
      simp_rw [← sq, empDualGradFMat_def, empDualGradGMat_def, pairCostMat_def, popDensity_eq]
      congr 2 <;> refine Finset.sum_congr rfl fun k _ ↦ by
        congr 2; congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_; congr 1; ring
  have hrow := empGrad_row_bound (n := n) hn hη hμ hν
  have hcol := empGrad_col_bound (n := n) hn hη hμ hν
  simp_rw [heq]
  rw [integral_add (Integrable.const_mul (integrable_finsetSum _ fun i _ ↦ (hrow i).1) _)
      (Integrable.const_mul (integrable_finsetSum _ fun j _ ↦ (hcol j).1) _),
    integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun i _ ↦ (hrow i).1), integral_finsetSum _ (fun j _ ↦ (hcol j).1)]
  exact (add_le_add (avg_le_of_le hn fun i ↦ (hrow i).2)
    (avg_le_of_le hn fun j ↦ (hcol j).2)).trans_eq (by ring)

/-! ### 4. Population-to-empirical `L^2` bridge (`lem:pop_to_emp_norms_expectation`) -/

/-- Explicit dimension-free constant `C(η) = 2 * exp (10 * η) + 2 * exp (6 * η) / η ^ 2` for
`lem:pop_to_emp_norms_expectation`. -/
noncomputable def popToEmpConst (η : ℝ) : ℝ :=
  2 * Real.exp (10 * η) + 2 * Real.exp (6 * η) / η ^ 2

/-- Positivity of `popToEmpConst η` for `0 < η`. -/
theorem popToEmpConst_pos {η : ℝ} (hη : 0 < η) : 0 < popToEmpConst η := by
  unfold popToEmpConst; positivity

private noncomputable def kernelDisc {n : ℕ} (η : ℝ) (ρ₀ : Measure ℝᵈ)
    (pot : ℝᵈ → ℝ) (p : (Fin n → ℝᵈ) × ℝᵈ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j, Real.exp (-η * ‖p.2 - p.1 j‖ ^ 2 + η * pot (p.1 j)) -
    ∫ z, Real.exp (-η * ‖p.2 - z‖ ^ 2 + η * pot z) ∂ρ₀

private theorem kernelDisc_spec {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {ρ₀ ρ : Measure ℝᵈ} [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ρ]
    {pot : ℝᵈ → ℝ} (hpot_meas : Measurable pot) (hpot_bd : ∀ᵐ z ∂ρ₀, pot z ≤ 1) :
    Measurable (kernelDisc (n := n) η ρ₀ pot) ∧
      (∀ᵐ p ∂((Measure.pi fun _ : Fin n ↦ ρ₀).prod ρ),
        |kernelDisc (n := n) η ρ₀ pot p| ≤ Real.exp η) ∧
      ∫ p : (Fin n → ℝᵈ) × ℝᵈ, (kernelDisc (n := n) η ρ₀ pot p) ^ 2
        ∂((Measure.pi fun _ ↦ ρ₀).prod ρ) ≤ Real.exp (2 * η) / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hk_meas : Measurable (fun q : ℝᵈ × ℝᵈ ↦
      Real.exp (-η * ‖q.1 - q.2‖ ^ 2 + η * pot q.2)) :=
    Real.measurable_exp.comp ((measurable_const.mul
      ((measurable_fst.sub measurable_snd).norm.pow_const 2)).add
      (measurable_const.mul (hpot_meas.comp measurable_snd)))
  have hk_bd : ∀ u : ℝᵈ, ∀ᵐ z ∂ρ₀,
      Real.exp (-η * ‖u - z‖ ^ 2 + η * pot z) ≤ Real.exp η :=
    fun u ↦ hpot_bd.mono fun z hz ↦ Real.exp_le_exp.mpr <| by nlinarith [sq_nonneg ‖u - z‖]
  have hk_int := fun u ↦ integrable_exp_kernel hη hpot_meas hpot_bd u
  have hI_bd : ∀ u : ℝᵈ, 0 ≤ ∫ z, Real.exp (-η * ‖u - z‖ ^ 2 + η * pot z) ∂ρ₀ ∧
      ∫ z, Real.exp (-η * ‖u - z‖ ^ 2 + η * pot z) ∂ρ₀ ≤ Real.exp η := fun u ↦
    ⟨integral_nonneg fun z ↦ (Real.exp_pos _).le,
      (integral_mono_ae (hk_int u) (integrable_const _) (hk_bd u)).trans_eq (by simp)⟩
  have hπ_bd : ∀ᵐ y ∂(Measure.pi fun _ : Fin n ↦ ρ₀), ∀ j : Fin n, pot (y j) ≤ 1 :=
    ae_all_iff.mpr fun j ↦
      (measurePreserving_eval (fun _ : Fin n ↦ ρ₀) j).quasiMeasurePreserving.ae hpot_bd
  have hK_meas : Measurable (kernelDisc (n := n) η ρ₀ pot) :=
    (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ hk_meas.comp
      (measurable_snd.prodMk ((measurable_pi_apply j).comp measurable_fst)))).sub
      (hk_meas.stronglyMeasurable.integral_prod_right'.measurable.comp measurable_snd)
  have hK_bd : ∀ᵐ p ∂((Measure.pi fun _ : Fin n ↦ ρ₀).prod ρ),
      |kernelDisc (n := n) η ρ₀ pot p| ≤ Real.exp η := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hπ_bd] with p hp
    have h0 : 0 ≤ (n : ℝ)⁻¹ * ∑ j,
        Real.exp (-η * ‖p.2 - p.1 j‖ ^ 2 + η * pot (p.1 j)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ (Real.exp_pos _).le)
    have hle : (n : ℝ)⁻¹ * ∑ j,
        Real.exp (-η * ‖p.2 - p.1 j‖ ^ 2 + η * pot (p.1 j)) ≤ Real.exp η :=
      avg_le_of_le hn fun j ↦ Real.exp_le_exp.mpr <| by nlinarith [sq_nonneg ‖p.2 - p.1 j‖, hp j]
    dsimp only [kernelDisc]
    exact abs_le.mpr ⟨by linarith [(hI_bd p.2).2], by linarith [(hI_bd p.2).1]⟩
  have hH_int : Integrable (fun p : (Fin n → ℝᵈ) × ℝᵈ ↦
      (kernelDisc (n := n) η ρ₀ pot p) ^ 2) ((Measure.pi fun _ ↦ ρ₀).prod ρ) :=
    Integrable.of_bound (hK_meas.pow_const 2).aestronglyMeasurable (Real.exp (2 * η)) <|
      hK_bd.mono fun p hp ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), show Real.exp (2 * η) = (Real.exp η) ^ 2 by
          rw [← Real.exp_nat_mul]; ring_nf, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hp 2
  refine ⟨hK_meas, hK_bd, ?_⟩
  rw [integral_prod_symm _ hH_int]
  refine (integral_mono_of_nonneg (ae_of_all _ fun u ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (integrable_const (Real.exp (2 * η) / (n : ℝ))) (ae_of_all _ fun u ↦ ?_)).trans_eq
    (by simp)
  dsimp only [kernelDisc]
  simp_rw [show ∀ y : Fin n → ℝᵈ,
    ((n : ℝ)⁻¹ * ∑ j, Real.exp (-η * ‖u - y j‖ ^ 2 + η * pot (y j)) -
      ∫ z, Real.exp (-η * ‖u - z‖ ^ 2 + η * pot z) ∂ρ₀) ^ 2 =
    ((n : ℝ)⁻¹ * ∑ j, (Real.exp (-η * ‖u - y j‖ ^ 2 + η * pot (y j)) -
      ∫ z, Real.exp (-η * ‖u - z‖ ^ 2 + η * pot z) ∂ρ₀)) ^ 2 from fun y ↦ by
    congr 1; simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_sub]; field_simp [hn0]]
  have hψ_meas : Measurable (fun z : ℝᵈ ↦ Real.exp (-η * ‖u - z‖ ^ 2 + η * pot z) -
      ∫ w, Real.exp (-η * ‖u - w‖ ^ 2 + η * pot w) ∂ρ₀) :=
    (Real.measurable_exp.comp ((measurable_const.mul ((measurable_const.sub
      measurable_id).norm.pow_const 2)).add (measurable_const.mul hpot_meas))).sub measurable_const
  have hψ_int : ∫ z, (Real.exp (-η * ‖u - z‖ ^ 2 + η * pot z) -
      ∫ w, Real.exp (-η * ‖u - w‖ ^ 2 + η * pot w) ∂ρ₀) ∂ρ₀ = 0 := by
    rw [integral_sub (hk_int u) (integrable_const _)]; simp
  have hpi := integral_pi_avg_sq_le hn (Real.exp_pos η).le hψ_meas hψ_int
    ((hk_bd u).mono fun z hz ↦ abs_le.mpr
      ⟨by linarith [(Real.exp_pos (-η * ‖u - z‖ ^ 2 + η * pot z)).le, (hI_bd u).2],
       by linarith [(hI_bd u).1]⟩)
  rwa [← Real.exp_nat_mul, show (2 : ℕ) * η = 2 * η by ring] at hpi

private theorem l2_pop_to_emp_sample_bridge {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν ρ₀ ρ : Measure ℝᵈ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ρ] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Fin n → Ω → ℝᵈ}
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ j, Measurable (Y j))
    (hX_map : ∀ i, P.map (X i) = μ) (hY_map : ∀ j, P.map (Y j) = ν)
    (hX_indep : iIndepFun X P) (hY_indep : iIndepFun Y P)
    (hXY_indep : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P)
    {proj : (Fin n → ℝᵈ) × (Fin n → ℝᵈ) → (Fin n → ℝᵈ)}
    (hproj : MeasurePreserving proj
      ((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ ν)) (Measure.pi fun _ ↦ ρ₀))
    {pot : ℝᵈ → ℝ} (hpot_meas : Measurable pot) (hpot_bd : ∀ᵐ z ∂ρ₀, pot z ≤ 1)
    (F : (Fin n → ℝᵈ) × (Fin n → ℝᵈ) → ℝᵈ → ℝ)
    (G : (Fin n → ℝᵈ) × (Fin n → ℝᵈ) → Fin n → ℝ)
    (hF_meas : Measurable (fun q : ((Fin n → ℝᵈ) × (Fin n → ℝᵈ)) × ℝᵈ ↦ F q.1 q.2))
    (hG_meas : ∀ j, Measurable (fun p : (Fin n → ℝᵈ) × (Fin n → ℝᵈ) ↦ G p j))
    (hF_bd : ∀ᵐ q ∂(((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ ν)).prod ρ),
      |F q.1 q.2| ≤ 4)
    (hG_bd : ∀ᵐ p ∂((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ ν)), ∀ j, |G p j| ≤ 4)
    (hpt : ∀ᵐ q ∂(((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ ν)).prod ρ),
      |F q.1 q.2| ≤ (Real.exp (2 * η) / η) * |kernelDisc η ρ₀ pot (proj q.1, q.2)| +
        Real.exp (5 * η) * ((n : ℝ)⁻¹ * ∑ j, |G q.1 j|)) :
    ∫ ω, (∫ u, (F (fun i ↦ X i ω, fun j ↦ Y j ω) u) ^ 2 ∂ρ) ∂P ≤
      popToEmpConst η * (∫ ω, (n : ℝ)⁻¹ * ∑ j,
        (G (fun i ↦ X i ω, fun j ↦ Y j ω) j) ^ 2 ∂P + 1 / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmp := measurePreserving_samplePair hX_meas hY_meas hX_map hY_map hX_indep hY_indep hXY_indep
  have hGm : Measurable (fun p : (Fin n → ℝᵈ) × (Fin n → ℝᵈ) ↦
      (n : ℝ)⁻¹ * ∑ j, (G p j) ^ 2) :=
    measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ (hG_meas j).pow_const 2)
  rw [show ∫ ω, (∫ u, (F (fun i ↦ X i ω, fun j ↦ Y j ω) u) ^ 2 ∂ρ) ∂P =
      ∫ p : (Fin n → ℝᵈ) × (Fin n → ℝᵈ), (∫ u, (F p u) ^ 2 ∂ρ)
        ∂((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ ν)) from by
    rw [← integral_map hmp.measurable.aemeasurable
      (hF_meas.pow_const 2).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable,
      hmp.map_eq],
    show ∫ ω, (n : ℝ)⁻¹ * ∑ j, (G (fun i ↦ X i ω, fun j ↦ Y j ω) j) ^ 2 ∂P =
      ∫ p : (Fin n → ℝᵈ) × (Fin n → ℝᵈ), (n : ℝ)⁻¹ * ∑ j, (G p j) ^ 2
        ∂((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ ν)) from by
    rw [← integral_map hmp.measurable.aemeasurable hGm.aestronglyMeasurable, hmp.map_eq]]
  obtain ⟨hK_meas, hK_bd_base, hK_disc⟩ := kernelDisc_spec (n := n) hn hη (ρ := ρ)
    hpot_meas hpot_bd
  have hprod_mp := hproj.prod (MeasurePreserving.id ρ)
  have hF_int : Integrable (fun q : ((Fin n → ℝᵈ) × (Fin n → ℝᵈ)) × ℝᵈ ↦ (F q.1 q.2) ^ 2)
      (((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ ν)).prod ρ) :=
    Integrable.of_bound (hF_meas.pow_const 2).aestronglyMeasurable 16 <|
      hF_bd.mono fun q hq ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) hq 2).trans (by norm_num)
  have hK2_int : Integrable (fun q : ((Fin n → ℝᵈ) × (Fin n → ℝᵈ)) × ℝᵈ ↦
      (kernelDisc η ρ₀ pot (proj q.1, q.2)) ^ 2)
      (((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ ν)).prod ρ) :=
    Integrable.of_bound ((hK_meas.comp hprod_mp.measurable).pow_const 2).aestronglyMeasurable
      (Real.exp (2 * η)) <| (hprod_mp.quasiMeasurePreserving.ae hK_bd_base).mono fun q hq ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), show Real.exp (2 * η) = (Real.exp η) ^ 2 by
          rw [← Real.exp_nat_mul]; ring_nf, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hq 2
  have hG_sum_int : Integrable (fun p : (Fin n → ℝᵈ) × (Fin n → ℝᵈ) ↦
      (n : ℝ)⁻¹ * ∑ j, (G p j) ^ 2) ((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ ν)) :=
    Integrable.of_bound hGm.aestronglyMeasurable 16 <| hG_bd.mono fun p hp ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun j _ ↦ sq_nonneg _))]
      exact avg_le_of_le hn fun j ↦ by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (hp j) 2).trans (by norm_num)
  have hG_prod_int := hG_sum_int.comp_fst ρ
  let c1 : ℝ := 2 * Real.exp (4 * η) / η ^ 2; let c2 : ℝ := 2 * Real.exp (10 * η)
  have hsq_ae : ∀ᵐ q ∂(((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ ν)).prod ρ),
      (F q.1 q.2) ^ 2 ≤ c1 * (kernelDisc η ρ₀ pot (proj q.1, q.2)) ^ 2 +
        c2 * ((n : ℝ)⁻¹ * ∑ j, (G q.1 j) ^ 2) := by
    filter_upwards [hpt] with q hq
    have hsq1 : (F q.1 q.2) ^ 2 ≤ ((Real.exp (2 * η) / η) *
        |kernelDisc η ρ₀ pot (proj q.1, q.2)| +
        Real.exp (5 * η) * ((n : ℝ)⁻¹ * ∑ j, |G q.1 j|)) ^ 2 := by
      rw [← sq_abs (F q.1 q.2)]; exact pow_le_pow_left₀ (abs_nonneg _) hq 2
    have hcs : ((n : ℝ)⁻¹ * ∑ j, |G q.1 j|) ^ 2 ≤ (n : ℝ)⁻¹ * ∑ j, (G q.1 j) ^ 2 := by
      have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin n ↦ |G q.1 j|)
      simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at hsq
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by field_simp [hn0])
    calc (F q.1 q.2) ^ 2
        ≤ 2 * ((Real.exp (2 * η) / η) * |kernelDisc η ρ₀ pot (proj q.1, q.2)|) ^ 2 +
            2 * (Real.exp (5 * η) * ((n : ℝ)⁻¹ * ∑ j, |G q.1 j|)) ^ 2 :=
            hsq1.trans (by nlinarith [sq_nonneg ((Real.exp (2 * η) / η) *
              |kernelDisc η ρ₀ pot (proj q.1, q.2)| -
              Real.exp (5 * η) * ((n : ℝ)⁻¹ * ∑ j, |G q.1 j|))])
      _ = c1 * (kernelDisc η ρ₀ pot (proj q.1, q.2)) ^ 2 +
            c2 * ((n : ℝ)⁻¹ * ∑ j, |G q.1 j|) ^ 2 := by
            rw [mul_pow, div_pow, sq_abs, ← Real.exp_nat_mul, mul_pow, ← Real.exp_nat_mul]
            dsimp only [c1, c2]; ring_nf
      _ ≤ c1 * (kernelDisc η ρ₀ pot (proj q.1, q.2)) ^ 2 +
            c2 * ((n : ℝ)⁻¹ * ∑ j, (G q.1 j) ^ 2) := by gcongr
  have hint_mono := integral_mono_ae hF_int
    ((hK2_int.const_mul c1).add (hG_prod_int.const_mul c2)) hsq_ae
  rw [integral_prod _ hF_int, integral_add' (hK2_int.const_mul c1) (hG_prod_int.const_mul c2),
    integral_const_mul, integral_const_mul, integral_prod _ hG_prod_int] at hint_mono
  simp only [integral_const, Measure.real_def, IsProbabilityMeasure.measure_univ,
    ENNReal.toReal_one, one_smul] at hint_mono
  have hK_map : ∫ p : (Fin n → ℝᵈ) × ℝᵈ, (kernelDisc η ρ₀ pot p) ^ 2
      ∂((Measure.pi fun _ ↦ ρ₀).prod ρ) =
      ∫ q : ((Fin n → ℝᵈ) × (Fin n → ℝᵈ)) × ℝᵈ,
        (kernelDisc η ρ₀ pot (proj q.1, q.2)) ^ 2
        ∂(((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ ν)).prod ρ) := by
    rw [← hprod_mp.map_eq, integral_map hprod_mp.measurable.aemeasurable
      (hK_meas.pow_const 2).aestronglyMeasurable]; rfl
  have hK_int : ∫ q : ((Fin n → ℝᵈ) × (Fin n → ℝᵈ)) × ℝᵈ,
      (kernelDisc η ρ₀ pot (proj q.1, q.2)) ^ 2
      ∂(((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ ν)).prod ρ) ≤
      Real.exp (2 * η) / (n : ℝ) := hK_map ▸ hK_disc
  have hc1_prod : c1 * (Real.exp (2 * η) / (n : ℝ)) =
      (2 * Real.exp (6 * η) / η ^ 2) * (1 / (n : ℝ)) := by
    dsimp only [c1]
    have hexp : Real.exp (4 * η) * Real.exp (2 * η) = Real.exp (6 * η) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [show (2 * Real.exp (4 * η) / η ^ 2) * (Real.exp (2 * η) / (n : ℝ)) =
      (2 * (Real.exp (4 * η) * Real.exp (2 * η)) / η ^ 2) * (1 / (n : ℝ)) by ring, hexp]
  have hc1_le : 2 * Real.exp (6 * η) / η ^ 2 ≤ popToEmpConst η := by
    unfold popToEmpConst; linarith [Real.exp_pos (10 * η)]
  have hc2_le : c2 ≤ popToEmpConst η := by
    dsimp only [c2]; unfold popToEmpConst
    linarith [show 0 ≤ 2 * Real.exp (6 * η) / η ^ 2 by positivity]
  calc ∫ p, (∫ u, (F p u) ^ 2 ∂ρ) ∂((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ ν))
      ≤ c1 * ∫ q, (kernelDisc η ρ₀ pot (proj q.1, q.2)) ^ 2
            ∂(((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ ν)).prod ρ) +
          c2 * ∫ p, ((n : ℝ)⁻¹ * ∑ j, (G p j) ^ 2)
            ∂((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ ν)) := hint_mono
    _ ≤ c1 * (Real.exp (2 * η) / (n : ℝ)) +
          c2 * ∫ p, ((n : ℝ)⁻¹ * ∑ j, (G p j) ^ 2)
            ∂((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ ν)) := by gcongr
    _ ≤ popToEmpConst η * (1 / (n : ℝ)) +
          popToEmpConst η * ∫ p, ((n : ℝ)⁻¹ * ∑ j, (G p j) ^ 2)
            ∂((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ ν)) := by
          rw [hc1_prod]
          exact add_le_add (mul_le_mul_of_nonneg_right hc1_le (by positivity))
            (mul_le_mul_of_nonneg_right hc2_le (integral_nonneg fun p ↦ mul_nonneg (by positivity)
              (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)))
    _ = popToEmpConst η * (∫ p, ((n : ℝ)⁻¹ * ∑ j, (G p j) ^ 2)
          ∂((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ ν)) + 1 / (n : ℝ)) := by ring

private theorem measurable_barFStar_prod {n : ℕ} (η : ℝ) (μ ν : Measure ℝᵈ)
    [SFinite ν] : Measurable (fun q : ((Fin n → ℝᵈ) × (Fin n → ℝᵈ)) × ℝᵈ ↦
      barFStar η μ ν q.1.2 q.2) := by
  fun_prop

private theorem measurable_barGStar_prod {n : ℕ} (η : ℝ) (μ ν : Measure ℝᵈ) :
    Measurable (fun q : ((Fin n → ℝᵈ) × (Fin n → ℝᵈ)) × ℝᵈ ↦
      barGStar η μ ν q.1.2 q.2) := by
  fun_prop

private theorem measurable_barFStar_sample {n : ℕ} (η : ℝ) (μ ν : Measure ℝᵈ)
    [SFinite ν] (i : Fin n) : Measurable (fun p : (Fin n → ℝᵈ) × (Fin n → ℝᵈ) ↦
      barFStar η μ ν p.2 (p.1 i)) := by
  fun_prop

private theorem measurable_barGStar_sample {n : ℕ} (η : ℝ) (μ ν : Measure ℝᵈ)
    (j : Fin n) : Measurable (fun p : (Fin n → ℝᵈ) × (Fin n → ℝᵈ) ↦
      barGStar η μ ν p.2 (p.2 j)) := by
  fun_prop

private theorem ae_samplePair_ball {n : ℕ} {μ ν : Measure ℝᵈ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2)
    (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) :
    ∀ᵐ p ∂((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)),
      (∀ i, ‖p.1 i‖ ≤ 1 / 2) ∧ (∀ j, ‖p.2 j‖ ≤ 1 / 2) :=
  (measurePreserving_fst.quasiMeasurePreserving.ae (ae_all_iff.mpr fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving.ae hμ)).and
    (measurePreserving_snd.quasiMeasurePreserving.ae (ae_all_iff.mpr fun j ↦
    (measurePreserving_eval (fun _ : Fin n ↦ ν) j).quasiMeasurePreserving.ae hν))

/-- Population-to-empirical `L^2` bridge (`lem:pop_to_emp_norms_expectation`, `f` direction):
bounds `E ‖empDualPotentialF - barFStar‖_{L^2(μ)}^2` by
`popToEmpConst η * (E ‖empPotVecG - barGStar‖_{L^2(ν_n)}^2 + 1 / n)`. -/
theorem integral_integral_empDualPotentialF_sub_barFStar_sq_le {n : ℕ} (hn : 0 < n)
    {η : ℝ} (hη : 0 < η) {μ ν : Measure ℝᵈ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2)
    (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Fin n → Ω → ℝᵈ} (hX_meas : ∀ i, Measurable (X i))
    (hY_meas : ∀ j, Measurable (Y j)) (hX_map : ∀ i, P.map (X i) = μ)
    (hY_map : ∀ j, P.map (Y j) = ν) (hX_indep : iIndepFun X P)
    (hY_indep : iIndepFun Y P)
    (hXY_indep : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P) :
    ∫ ω, (∫ u, (empDualPotentialF η (fun i ↦ X i ω) (fun j ↦ Y j ω) u -
        barFStar η μ ν (fun j ↦ Y j ω) u) ^ 2 ∂μ) ∂P ≤
      popToEmpConst η * (∫ ω, (n : ℝ)⁻¹ * ∑ j,
          (empPotVecG η (fun i ↦ X i ω) (fun j ↦ Y j ω) j -
            barGStar η μ ν (fun j ↦ Y j ω) (Y j ω)) ^ 2 ∂P + 1 / (n : ℝ)) := by
  have hpair_bd := ae_samplePair_ball (n := n) hμ hν
  have hF_meas : Measurable (fun q : ((Fin n → ℝᵈ) × (Fin n → ℝᵈ)) × ℝᵈ ↦
      empDualPotentialF η q.1.1 q.1.2 q.2 - barFStar η μ ν q.1.2 q.2) :=
    (measurable_empDualPotentialF η).sub (measurable_barFStar_prod η μ ν)
  refine l2_pop_to_emp_sample_bridge hn hη hX_meas hY_meas hX_map hY_map hX_indep hY_indep
    hXY_indep measurePreserving_snd (measurable_popDualPotentialG η μ ν)
    (ae_of_all _ fun z ↦ (abs_le.mp (abs_popDualPotentialG_le_one η μ ν z)).2)
    (fun p u ↦ empDualPotentialF η p.1 p.2 u - barFStar η μ ν p.2 u)
    (fun p j ↦ empPotVecG η p.1 p.2 j - barGStar η μ ν p.2 (p.2 j))
    hF_meas (fun j ↦ ((measurable_pi_apply j).comp (measurable_empPotVecG η)).sub
      (measurable_barGStar_sample η μ ν j)) ?_ ?_ ?_
  · filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hpair_bd,
      measurePreserving_snd.quasiMeasurePreserving.ae hμ] with q ⟨hx, hy⟩ hu
    exact (abs_sub _ _).trans <| by
      linarith [abs_empDualPotentialF_le_two hn hη hx hy hu,
        abs_barFStar_le_two hη hμ hν q.1.2 hu]
  · filter_upwards [hpair_bd] with p ⟨hx, hy⟩ j
    exact (abs_sub _ _).trans <| by
      linarith [abs_empPotVecG_le_one hn hη hx hy j, abs_barGStar_le_two η μ ν p.2 (p.2 j)]
  · filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hpair_bd,
      measurePreserving_snd.quasiMeasurePreserving.ae hμ] with q ⟨hx, hy⟩ hu
    simpa only [kernelDisc, abs_sub_comm (empDualPotentialF _ _ _ _) (barFStar _ _ _ _ _),
      abs_sub_comm (empPotVecG _ _ _ _) (barGStar _ _ _ _ _)] using
      abs_barFStar_sub_empDualPotentialF_le hn hη hν hx hy hu

/-- Population-to-empirical `L^2` bridge (`lem:pop_to_emp_norms_expectation`, `g` direction):
bounds `E ‖empDualPotentialG - barGStar‖_{L^2(ν)}^2` by
`popToEmpConst η * (E ‖empPotVecF - barFStar‖_{L^2(μ_n)}^2 + 1 / n)`. -/
theorem integral_integral_empDualPotentialG_sub_barGStar_sq_le {n : ℕ} (hn : 0 < n)
    {η : ℝ} (hη : 0 < η) {μ ν : Measure ℝᵈ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2)
    (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Fin n → Ω → ℝᵈ} (hX_meas : ∀ i, Measurable (X i))
    (hY_meas : ∀ j, Measurable (Y j)) (hX_map : ∀ i, P.map (X i) = μ)
    (hY_map : ∀ j, P.map (Y j) = ν) (hX_indep : iIndepFun X P)
    (hY_indep : iIndepFun Y P)
    (hXY_indep : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P) :
    ∫ ω, (∫ v, (empDualPotentialG η (fun i ↦ X i ω) (fun j ↦ Y j ω) v -
        barGStar η μ ν (fun j ↦ Y j ω) v) ^ 2 ∂ν) ∂P ≤
      popToEmpConst η * (∫ ω, (n : ℝ)⁻¹ * ∑ i,
          (empPotVecF η (fun i ↦ X i ω) (fun j ↦ Y j ω) i -
            barFStar η μ ν (fun j ↦ Y j ω) (X i ω)) ^ 2 ∂P + 1 / (n : ℝ)) := by
  have hpair_bd := ae_samplePair_ball (n := n) hμ hν
  have hF_meas : Measurable (fun q : ((Fin n → ℝᵈ) × (Fin n → ℝᵈ)) × ℝᵈ ↦
      empDualPotentialG η q.1.1 q.1.2 q.2 - barGStar η μ ν q.1.2 q.2) :=
    (measurable_empDualPotentialG η).sub (measurable_barGStar_prod η μ ν)
  refine l2_pop_to_emp_sample_bridge hn hη hX_meas hY_meas hX_map hY_map hX_indep hY_indep
    hXY_indep measurePreserving_fst (measurable_popDualPotentialF η μ ν)
    ((ae_abs_popDualPotentialF_le_one hη hμ hν).mono fun z hz ↦ (abs_le.mp hz).2)
    (fun p v ↦ empDualPotentialG η p.1 p.2 v - barGStar η μ ν p.2 v)
    (fun p i ↦ empPotVecF η p.1 p.2 i - barFStar η μ ν p.2 (p.1 i))
    hF_meas (fun i ↦ ((measurable_pi_apply i).comp (measurable_empPotVecF η)).sub
      (measurable_barFStar_sample η μ ν i)) ?_ ?_ ?_
  · filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hpair_bd,
      measurePreserving_snd.quasiMeasurePreserving.ae hν] with q ⟨hx, hy⟩ hv
    exact (abs_sub _ _).trans <| by
      linarith [abs_empDualPotentialG_le_two hn hη hx hy hv,
        abs_barGStar_le_two η μ ν q.1.2 q.2]
  · filter_upwards [hpair_bd] with p ⟨hx, hy⟩ i
    exact (abs_sub _ _).trans <| by
      linarith [abs_empPotVecF_le_one hn hη hx hy i, abs_barFStar_le_two hη hμ hν p.2 (hx i)]
  · filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hpair_bd,
      measurePreserving_snd.quasiMeasurePreserving.ae
        (hν.and (popDensity_col_integral_eq_one hη hμ hν))] with q ⟨hx, hy⟩ ⟨hv, hcol⟩
    rw [abs_sub_comm (empDualPotentialG _ _ _ _) (barGStar _ _ _ _ _)]
    refine (abs_barGStar_sub_empDualPotentialG_le_of_col hn hη hμ hν hx hy hv hcol).trans_eq ?_
    have h1 : (n : ℝ)⁻¹ * ∑ i, Real.exp (-η * ‖q.1.1 i - q.2‖ ^ 2 +
        η * popDualPotentialF η μ ν (q.1.1 i)) =
        (n : ℝ)⁻¹ * ∑ j, Real.exp (-η * ‖q.2 - q.1.1 j‖ ^ 2 +
        η * popDualPotentialF η μ ν (q.1.1 j)) := by
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [norm_sub_rev]
    have h2 : ∫ z, Real.exp (-η * ‖z - q.2‖ ^ 2 + η * popDualPotentialF η μ ν z) ∂μ =
        ∫ z, Real.exp (-η * ‖q.2 - z‖ ^ 2 + η * popDualPotentialF η μ ν z) ∂μ :=
      integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [norm_sub_rev])
    have h3 : (n : ℝ)⁻¹ * ∑ i, |barFStar η μ ν q.1.2 (q.1.1 i) - empPotVecF η q.1.1 q.1.2 i| =
        (n : ℝ)⁻¹ * ∑ j, |empPotVecF η q.1.1 q.1.2 j - barFStar η μ ν q.1.2 (q.1.1 j)| := by
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ abs_sub_comm _ _
    dsimp only [kernelDisc]; rw [h1, h2, h3]

end Papers.arxiv_2206_13472
