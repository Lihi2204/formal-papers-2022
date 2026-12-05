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
public import Papers.arxiv_2206_13472.Optimization

import PaperLib.Probability.Concentration.BoundedDifferences
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2206_13472.Concentration
import TauCeti.Probability.Moments.SampleMean

import all Papers.arxiv_2206_13472.EOTDuality

/-!
# Empirical Dual Gradient and $L^2$-Kernel Tail Bounds for Entropic Optimal Transport

Finite-sample concentration bounds for entropic optimal transport (Appendix A, arXiv:2206.13472):
1. Empirical dual gradient norm tail (`lem:eps_sub_g`), `C_grad = 16 * (1 + Real.exp (5 * η)) ^ 2`.
2. General $L^2(\mu)$-norm bounded-differences concentration (`8 * C ^ 2 * t / m`, `2 * exp (-t)`).
3. Kernel empirical deviation (`lem:extended_control`) and barycentric $L^2$
   (`subsec:proof_maps_full`).

## Main declarations

* `ProbabilityTheory.EntropicOT.measureReal_empDualGradNormSqMat_gt_le`
* `ProbabilityTheory.EntropicOT.one_sub_four_exp_le_measureReal_empDualGradNormSqMat_le`
* `ProbabilityTheory.EntropicOT.exists_const_empDualGradNormSqMat_tail`
* `ProbabilityTheory.EntropicOT.measureReal_integral_normSq_average_gt_le_pi`
* `ProbabilityTheory.EntropicOT.measureReal_integral_normSq_average_gt_le`
* `ProbabilityTheory.EntropicOT.one_sub_two_exp_le_measureReal_integral_normSq_average_le`
* `ProbabilityTheory.EntropicOT.measureReal_integral_kernelExpG_sq_gt_le`
* `ProbabilityTheory.EntropicOT.one_sub_two_exp_le_measureReal_integral_kernelExpG_sq_le`
* `ProbabilityTheory.EntropicOT.measureReal_integral_kernelExpF_sq_gt_le`
* `ProbabilityTheory.EntropicOT.one_sub_two_exp_le_measureReal_integral_kernelExpF_sq_le`
* `ProbabilityTheory.EntropicOT.measureReal_integral_empBarycentricStar_sq_gt_le`
* `ProbabilityTheory.EntropicOT.one_sub_two_exp_le_measureReal_integral_empBarycentricStar_sq_le`

## Source correspondence (`main.tex`)

* Appendix A.1 (`\label{lem:eps_sub_g}`, `\eqref{eqn:norm_gradphin_star}`):
  `measureReal_empDualGradNormSqMat_gt_le`,
  `one_sub_four_exp_le_measureReal_empDualGradNormSqMat_le`,
  `exists_const_empDualGradNormSqMat_tail`.
* Appendix A.2 (`\label{lem:extended_control}`):
  `measureReal_integral_kernelExpG_sq_gt_le`,
  `one_sub_two_exp_le_measureReal_integral_kernelExpG_sq_le`,
  `measureReal_integral_kernelExpF_sq_gt_le`,
  `one_sub_two_exp_le_measureReal_integral_kernelExpF_sq_le`.
* Appendix A.4 (`\label{subsec:proof_maps_full}` first term):
  `measureReal_integral_empBarycentricStar_sq_gt_le`,
  `one_sub_two_exp_le_measureReal_integral_empBarycentricStar_sq_le`.
-/

public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2206_13472

private lemma measureReal_le_eq_compl_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) (r b : ℝ)
    (hgt : P.real {ω | r < f ω} ≤ b) : 1 - b ≤ P.real {ω | f ω ≤ r} := by
  have hc : {ω | f ω ≤ r} = {ω | r < f ω}ᶜ := by ext ω; simp [Set.mem_compl_iff]
  rw [hc, probReal_compl_eq_one_sub (measurableSet_lt measurable_const hf)]; linarith

/-! ### 1. Lemma 10 (`lem:eps_sub_g`): Empirical Dual Gradient Norm Tail -/

section EmpiricalDualGradTail

private lemma measurable_popDensity_comp {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (η : ℝ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [SFinite ν]
    {X Y : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X) (hY : Measurable Y) :
    Measurable fun ω ↦ popDensity η μ ν (X ω) (Y ω) := by
  have hdef : ∀ x y, popDensity η μ ν x y = Real.exp (-η * (‖x - y‖ ^ 2 -
      popDualPotentialF η μ ν x - popDualPotentialG η μ ν y)) := fun _ _ ↦ rfl
  simp_rw [hdef]
  exact (((((hX.sub hY).norm.pow_const 2).sub
    ((measurable_popDualPotentialF η μ ν).comp hX)).sub
    ((measurable_popDualPotentialG η μ ν).comp hY)).const_mul (-η)).exp

private lemma empDualGradNormSqMat_pop_eq {d n : ℕ} (η : ℝ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) (x y : Fin n → EuclideanSpace ℝ (Fin d)) :
    empDualGradNormSqMat η (fun i j ↦ ‖x i - y j‖ ^ 2)
        (fun i ↦ popDualPotentialF η μ ν (x i)) (fun j ↦ popDualPotentialG η μ ν (y j)) =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
          (1 - (n : ℝ)⁻¹ * ∑ j : Fin n, popDensity η μ ν (x i) (y j)) ^ 2 +
        (n : ℝ)⁻¹ * ∑ j : Fin n,
          (1 - (n : ℝ)⁻¹ * ∑ i : Fin n, popDensity η μ ν (x i) (y j)) ^ 2 := by
  rw [empDualGradNormSqMat_def, empPairNormSq_def, empPairInner_def]
  simp only [empDualGradFMat_def, empDualGradGMat_def]
  have hexp (i j : Fin n) : Real.exp (-η * ‖x i - y j‖ ^ 2 +
      η * popDualPotentialF η μ ν (x i) + η * popDualPotentialG η μ ν (y j)) =
      popDensity η μ ν (x i) (y j) := by change Real.exp _ = Real.exp _; congr 1; ring
  simp_rw [hexp, ← sq]

private lemma measurable_empDualGradSum {α : Type*} [MeasurableSpace α] {n : ℕ}
    {K : Fin n → Fin n → α → ℝ} (hK : ∀ i j, Measurable (K i j)) :
    Measurable fun p : α ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, (1 - (n : ℝ)⁻¹ * ∑ j : Fin n, K i j p) ^ 2 :=
  (Finset.measurable_sum Finset.univ fun i _ ↦ ((Finset.measurable_sum Finset.univ
    fun j _ ↦ hK i j).const_mul _ |>.const_sub _).pow_const 2).const_mul _

private lemma norm_inv_sqrt_toLp_le {n : ℕ} (hn : 0 < n) {C : ℝ} (hC : 0 ≤ C)
    {v : Fin n → ℝ} (hv : ∀ i, |v i| ≤ C) :
    ‖(Real.sqrt (n : ℝ))⁻¹ • WithLp.toLp 2 v‖ ≤ C := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine le_of_sq_le_sq ?_ hC
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
    Real.sq_sqrt hn_pos.le, EuclideanSpace.norm_sq_eq]
  have hsum : ∑ i : Fin n, ‖v i‖ ^ 2 ≤ n • C ^ 2 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.sum_le_card_nsmul Finset.univ (fun i : Fin n ↦ ‖v i‖ ^ 2) (C ^ 2) fun i _ ↦ by
        rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  rw [nsmul_eq_mul]; field_simp [hn_pos.ne']

private lemma norm_avg_eucl_sq_eq {n : ℕ} (hn : 0 < n) (a : Fin n → Fin n → ℝ) :
    ‖(n : ℝ)⁻¹ • ∑ j : Fin n,
        (Real.sqrt (n : ℝ))⁻¹ • WithLp.toLp 2 (fun i ↦ a i j)‖ ^ 2 =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ)⁻¹ * ∑ j : Fin n, a i j) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc : ((n : ℝ)⁻¹ • ∑ j : Fin n,
        (Real.sqrt (n : ℝ))⁻¹ • WithLp.toLp 2 (fun k ↦ a k j)) i =
      (Real.sqrt (n : ℝ))⁻¹ * ((n : ℝ)⁻¹ * ∑ j : Fin n, a i j) := by
    change (EuclideanSpace.proj i) ((n : ℝ)⁻¹ • ∑ j : Fin n,
      (Real.sqrt (n : ℝ))⁻¹ • WithLp.toLp 2 (fun k ↦ a k j)) = _
    simp only [map_smul, map_sum, PiLp.proj_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Real.norm_eq_abs, sq_abs, hc, mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]

private lemma grad_half_tail_pi {E : Type*} [MeasurableSpace E] {γ : Measure E}
    [IsProbabilityMeasure γ] {n : ℕ} (hn : 0 < n) {C : ℝ} (hC : 0 ≤ C)
    {f : Fin n → E → ℝ} (hf_meas : ∀ i, Measurable (f i))
    (hf_bd : ∀ i, ∀ᵐ v ∂γ, |1 - f i v| ≤ C) (hf_mean : ∀ i, ∫ v, f i v ∂γ = 1)
    {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : Fin n ↦ γ).real {w | 8 * C ^ 2 * t / (n : ℝ) <
        (n : ℝ)⁻¹ * ∑ i : Fin n, (1 - (n : ℝ)⁻¹ * ∑ j : Fin n, f i (w j)) ^ 2} ≤
      2 * Real.exp (-t) := by
  let πγ := Measure.pi (fun _ : Fin n ↦ γ)
  let zFun : E → EuclideanSpace ℝ (Fin n) :=
    fun v ↦ (Real.sqrt (n : ℝ))⁻¹ • WithLp.toLp 2 (fun i ↦ 1 - f i v)
  let Z : Fin n → (Fin n → E) → EuclideanSpace ℝ (Fin n) := fun j w ↦ zFun (w j)
  have hz_meas : Measurable zFun :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp
      (Measurable.of_eval fun i ↦ (measurable_const (a := (1 : ℝ))).sub (hf_meas i))).const_smul
      (Real.sqrt (n : ℝ))⁻¹
  have hZ_meas : ∀ j, Measurable (Z j) := fun j ↦ hz_meas.comp (measurable_pi_apply j)
  have hZ_bd : ∀ j, ∀ᵐ w ∂πγ, ‖Z j w‖ ≤ C := fun j ↦
    ((measurePreserving_eval (fun _ : Fin n ↦ γ) j).quasiMeasurePreserving.ae
      (ae_all_iff.mpr hf_bd)).mono fun w hw ↦ norm_inv_sqrt_toLp_le hn hC hw
  have hZ_mean : ∀ j, ∫ w, Z j w ∂πγ = 0 := fun j ↦ by
    ext i
    have hev := (EuclideanSpace.proj i).integral_comp_comm
      ((integrable_const C).mono' (hZ_meas j).aestronglyMeasurable (hZ_bd j))
    have hcomp : ∫ w, Z j w i ∂πγ = ∫ v, (Real.sqrt (n : ℝ))⁻¹ * (1 - f i v) ∂γ := by
      rw [← (measurePreserving_eval (fun _ : Fin n ↦ γ) j).map_eq, integral_map
        (measurable_pi_apply j).aemeasurable
        (measurable_const.mul (measurable_const.sub (hf_meas i))).aestronglyMeasurable]; rfl
    have hi : Integrable (f i) γ := (integrable_const (1 + C)).mono'
      (hf_meas i).aestronglyMeasurable ((hf_bd i).mono fun v hv ↦ by
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [abs_le.mp hv])
    have hi0 : ∫ v, (Real.sqrt (n : ℝ))⁻¹ * (1 - f i v) ∂γ = 0 := by
      rw [integral_const_mul, integral_sub (integrable_const 1) hi, integral_const,
        probReal_univ, smul_eq_mul, mul_one, hf_mean i, sub_self, mul_zero]
    simpa [EuclideanSpace.proj] using hev.symm.trans (hcomp.trans hi0)
  have hnorm_eq : ∀ w, ‖(n : ℝ)⁻¹ • ∑ j : Fin n, Z j w‖ ^ 2 =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (1 - (n : ℝ)⁻¹ * ∑ j : Fin n, f i (w j)) ^ 2 := fun w ↦ by
    rw [norm_avg_eucl_sq_eq hn]
    refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ hn_ne]
  dsimp only [Z] at hnorm_eq
  simpa only [hnorm_eq] using measureReal_norm_average_sq_gt_le hn
    (iIndepFun_pi (fun _ ↦ hz_meas.aemeasurable)) hZ_meas hZ_mean hC hZ_bd ht

private lemma prod_measureReal_le_of_ae_slice {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ₁ : Measure α} {μ₂ : Measure β} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] {S : Set (α × β)} (hS : MeasurableSet S) {r : ℝ} (hr : 0 ≤ r)
    (hae : ∀ᵐ x ∂μ₁, μ₂.real (Prod.mk x ⁻¹' S) ≤ r) : (μ₁.prod μ₂).real S ≤ r := by
  rw [measureReal_def]; refine ENNReal.toReal_le_of_le_ofReal hr ?_; rw [Measure.prod_apply hS]
  calc ∫⁻ x, μ₂ (Prod.mk x ⁻¹' S) ∂μ₁
      ≤ ∫⁻ _x, ENNReal.ofReal r ∂μ₁ := lintegral_mono_ae (hae.mono fun x hx ↦ by
          rw [← ofReal_measureReal (s := Prod.mk x ⁻¹' S)]; exact ENNReal.ofReal_le_ofReal hx)
    _ = ENNReal.ofReal r := by simp

private lemma prod_measureReal_le_of_ae_slice_symm {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ₁ : Measure α} {μ₂ : Measure β} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] {S : Set (α × β)} (hS : MeasurableSet S) {r : ℝ} (hr : 0 ≤ r)
    (hae : ∀ᵐ y ∂μ₂, μ₁.real ((fun x ↦ (x, y)) ⁻¹' S) ≤ r) : (μ₁.prod μ₂).real S ≤ r := by
  rw [measureReal_def]; refine ENNReal.toReal_le_of_le_ofReal hr ?_
  rw [Measure.prod_apply_symm hS]
  calc ∫⁻ y, μ₁ ((fun x ↦ (x, y)) ⁻¹' S) ∂μ₂
      ≤ ∫⁻ _y, ENNReal.ofReal r ∂μ₂ := lintegral_mono_ae (hae.mono fun y hy ↦ by
          rw [← ofReal_measureReal (s := (fun x ↦ (x, y)) ⁻¹' S)]
          exact ENNReal.ofReal_le_ofReal hy)
    _ = ENNReal.ofReal r := by simp

private lemma abs_one_sub_popDensity_le {d : ℕ} {η : ℝ} (hη : 0 < η)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ 1 / 2) :
    |1 - popDensity η μ ν x y| ≤ 1 + Real.exp (5 * η) :=
  abs_le.mpr
    ⟨by linarith [popDensity_le_exp_five_eta hη hμ hν hx (y := y)],
     by linarith [popDensity_nonneg η μ ν x y, Real.exp_pos (5 * η)]⟩

/-- **Lemma 10 (`lem:eps_sub_g`, explicit constant)**: for `η > 0`, `0 < n`, mutually independent
i.i.d. samples `X, Y` from `(μ, ν)` supported on the `1 / 2`-ball, and `t > 0`, the squared
empirical dual gradient norm at `(f_⋆, g_⋆)` exceeds `16 * (1 + Real.exp (5 * η)) ^ 2 * t / n`
with probability at most `4 * Real.exp (-t)`. -/
theorem measureReal_empDualGradNormSqMat_gt_le
    {d n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hX_meas : ∀ i, Measurable (X i))
    (hY_meas : ∀ j, Measurable (Y j)) (hX_map : ∀ i, P.map (X i) = μ)
    (hY_map : ∀ j, P.map (Y j) = ν) (hX_indep : iIndepFun X P) (hY_indep : iIndepFun Y P)
    (hXY_indep : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P) {t : ℝ} (ht : 0 < t) :
    P.real {ω | 16 * (1 + Real.exp (5 * η)) ^ 2 * t / (n : ℝ) <
        empDualGradNormSqMat η (fun i j ↦ ‖X i ω - Y j ω‖ ^ 2)
          (fun i ↦ popDualPotentialF η μ ν (X i ω))
          (fun j ↦ popDualPotentialG η μ ν (Y j ω))} ≤ 4 * Real.exp (-t) := by
  let πμ := Measure.pi (fun _ : Fin n ↦ μ); let πν := Measure.pi (fun _ : Fin n ↦ ν)
  let T₁ : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun p ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
      (1 - (n : ℝ)⁻¹ * ∑ j : Fin n, popDensity η μ ν (p.1 i) (p.2 j)) ^ 2
  let T₂ : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun p ↦ (n : ℝ)⁻¹ * ∑ j : Fin n,
      (1 - (n : ℝ)⁻¹ * ∑ i : Fin n, popDensity η μ ν (p.1 i) (p.2 j)) ^ 2
  let C := 1 + Real.exp (5 * η); let M := 8 * C ^ 2 * t / (n : ℝ)
  have hC : 0 ≤ C := by positivity
  have hK : ∀ i j : Fin n, Measurable fun p :
      (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
        popDensity η μ ν (p.1 i) (p.2 j) := fun i j ↦ measurable_popDensity_comp η μ ν
    ((measurable_pi_apply i).comp measurable_fst) ((measurable_pi_apply j).comp measurable_snd)
  have hT₁ : Measurable T₁ := measurable_empDualGradSum hK
  have hT₂ : Measurable T₂ := measurable_empDualGradSum fun j i ↦ hK i j
  have hS₁ : (πμ.prod πν).real {p | M < T₁ p} ≤ 2 * Real.exp (-t) :=
    prod_measureReal_le_of_ae_slice (measurableSet_lt measurable_const hT₁) (by positivity)
      ((ae_all_iff.mpr fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ) i
        ).quasiMeasurePreserving.ae hμ).mono fun x hx ↦ grad_half_tail_pi hn hC
        (f := fun i v ↦ popDensity η μ ν (x i) v)
        (fun i ↦ measurable_popDensity_comp η μ ν measurable_const measurable_id)
        (fun i ↦ ae_of_all ν fun _ ↦ abs_one_sub_popDensity_le hη hμ hν (hx i))
        (fun i ↦ popDensity_row_integral_eq_one hη μ ν (x i)) ht)
  have hS₂ : (πμ.prod πν).real {p | M < T₂ p} ≤ 2 * Real.exp (-t) :=
    prod_measureReal_le_of_ae_slice_symm (measurableSet_lt measurable_const hT₂) (by positivity)
      ((ae_all_iff.mpr fun j ↦ (measurePreserving_eval (fun _ : Fin n ↦ ν) j
        ).quasiMeasurePreserving.ae (popDensity_col_integral_eq_one hη hμ hν)).mono fun y hy ↦
        grad_half_tail_pi hn hC (f := fun j u ↦ popDensity η μ ν u (y j))
          (fun j ↦ measurable_popDensity_comp η μ ν measurable_id measurable_const)
          (fun j ↦ hμ.mono fun _ hu ↦ abs_one_sub_popDensity_le hη hμ hν hu) hy ht)
  have hmp :=
    measurePreserving_samplePair hX_meas hY_meas hX_map hY_map hX_indep hY_indep hXY_indep
  have hsub : {p | 2 * M < T₁ p + T₂ p} ⊆ {p | M < T₁ p} ∪ {p | M < T₂ p} := fun p hp ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hp ⊢
    by_contra hnot; push Not at hnot; linarith
  have h2M : 2 * M = 16 * (1 + Real.exp (5 * η)) ^ 2 * t / (n : ℝ) := by dsimp [M, C]; ring
  have hpre : {ω | 16 * (1 + Real.exp (5 * η)) ^ 2 * t / (n : ℝ) <
      empDualGradNormSqMat η (fun i j ↦ ‖X i ω - Y j ω‖ ^ 2)
        (fun i ↦ popDualPotentialF η μ ν (X i ω))
        (fun j ↦ popDualPotentialG η μ ν (Y j ω))} =
      (fun ω ↦ (fun i ↦ X i ω, fun j ↦ Y j ω)) ⁻¹' {p | 2 * M < T₁ p + T₂ p} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, empDualGradNormSqMat_pop_eq, h2M, T₁, T₂]
  have hTsum : Measurable fun p ↦ T₁ p + T₂ p := hT₁.add hT₂
  rw [hpre, hmp.measureReal_preimage
    (measurableSet_lt (measurable_const (a := 2 * M)) hTsum).nullMeasurableSet]
  calc (πμ.prod πν).real {p | 2 * M < T₁ p + T₂ p}
      ≤ (πμ.prod πν).real ({p | M < T₁ p} ∪ {p | M < T₂ p}) := measureReal_mono hsub
    _ ≤ (πμ.prod πν).real {p | M < T₁ p} + (πμ.prod πν).real {p | M < T₂ p} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-t) + 2 * Real.exp (-t) := add_le_add hS₁ hS₂
    _ = 4 * Real.exp (-t) := by ring

/-- High-probability complement form of `measureReal_empDualGradNormSqMat_gt_le`. -/
theorem one_sub_four_exp_le_measureReal_empDualGradNormSqMat_le
    {d n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hX_meas : ∀ i, Measurable (X i))
    (hY_meas : ∀ j, Measurable (Y j)) (hX_map : ∀ i, P.map (X i) = μ)
    (hY_map : ∀ j, P.map (Y j) = ν) (hX_indep : iIndepFun X P) (hY_indep : iIndepFun Y P)
    (hXY_indep : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P) {t : ℝ} (ht : 0 < t) :
    1 - 4 * Real.exp (-t) ≤
      P.real {ω | empDualGradNormSqMat η (fun i j ↦ ‖X i ω - Y j ω‖ ^ 2)
          (fun i ↦ popDualPotentialF η μ ν (X i ω))
          (fun j ↦ popDualPotentialG η μ ν (Y j ω)) ≤
        16 * (1 + Real.exp (5 * η)) ^ 2 * t / (n : ℝ)} := by
  have hK : ∀ i j : Fin n, Measurable fun ω ↦ popDensity η μ ν (X i ω) (Y j ω) := fun i j ↦
    measurable_popDensity_comp η μ ν (hX_meas i) (hY_meas j)
  have hmeas : Measurable fun ω ↦ empDualGradNormSqMat η (fun i j ↦ ‖X i ω - Y j ω‖ ^ 2)
      (fun i ↦ popDualPotentialF η μ ν (X i ω)) (fun j ↦ popDualPotentialG η μ ν (Y j ω)) := by
    simp_rw [empDualGradNormSqMat_pop_eq]
    exact (measurable_empDualGradSum hK).add (measurable_empDualGradSum fun j i ↦ hK i j)
  exact measureReal_le_eq_compl_lt hmeas _ _ (measureReal_empDualGradNormSqMat_gt_le hn hη hμ hν
    hX_meas hY_meas hX_map hY_map hX_indep hY_indep hXY_indep ht)

/-- **Lemma 10 (`lem:eps_sub_g`, uniform constant existence)**: for `η > 0`, there exists
`C_grad > 0` depending only on `η` satisfying the `4 * exp (-t)` empirical dual gradient bounds. -/
theorem exists_const_empDualGradNormSqMat_tail {η : ℝ} (hη : 0 < η) :
    ∃ C_grad > 0, ∀ {d n : ℕ}, 0 < n →
      ∀ {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
        [IsProbabilityMeasure ν], (∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) → (∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {X Y : Fin n → Ω → EuclideanSpace ℝ (Fin d)},
          (∀ i, Measurable (X i)) → (∀ j, Measurable (Y j)) →
          (∀ i, P.map (X i) = μ) → (∀ j, P.map (Y j) = ν) →
          iIndepFun X P → iIndepFun Y P →
          IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P → ∀ {t : ℝ}, 0 < t →
            P.real {ω | C_grad * t / (n : ℝ) <
                empDualGradNormSqMat η (fun i j ↦ ‖X i ω - Y j ω‖ ^ 2)
                  (fun i ↦ popDualPotentialF η μ ν (X i ω))
                  (fun j ↦ popDualPotentialG η μ ν (Y j ω))} ≤ 4 * Real.exp (-t) ∧
              1 - 4 * Real.exp (-t) ≤
                P.real {ω | empDualGradNormSqMat η (fun i j ↦ ‖X i ω - Y j ω‖ ^ 2)
                    (fun i ↦ popDualPotentialF η μ ν (X i ω))
                    (fun j ↦ popDualPotentialG η μ ν (Y j ω)) ≤ C_grad * t / (n : ℝ)} :=
  ⟨16 * (1 + Real.exp (5 * η)) ^ 2, by positivity,
    fun hn _ _ _ _ hμ hν _ _ _ _ X Y hXm hYm hXp hYp hXi hYi hXY t ht ↦
    ⟨measureReal_empDualGradNormSqMat_gt_le hn hη hμ hν hXm hYm hXp hYp hXi hYi hXY ht,
     one_sub_four_exp_le_measureReal_empDualGradNormSqMat_le hn hη hμ hν hXm hYm hXp hYp
       hXi hYi hXY ht⟩⟩

end EmpiricalDualGradTail

/-! ### 2. General $L^2(\mu)$-Norm Bounded-Differences Concentration -/

section L2BoundedDifferences

private lemma one_le_two_mul_exp_neg_of_le_half {t : ℝ} (ht : t ≤ 1 / 2) :
    1 ≤ 2 * Real.exp (-t) := by
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
    rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
    linarith [Real.exp_one_lt_d9]
  have h1 : 1 ≤ 2 * Real.exp (-(1 / 2 : ℝ)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  linarith [Real.exp_le_exp.mpr (by linarith : -(1 / 2 : ℝ) ≤ -t)]

private lemma integrable_sq_of_bound {α H : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [NormedAddCommGroup H] {u : α → H} (hu : AEStronglyMeasurable u μ)
    {C : ℝ} (huC : ∀ a, ‖u a‖ ≤ C) : Integrable (fun a ↦ ‖u a‖ ^ 2) μ :=
  (integrable_const (C ^ 2)).mono' (hu.norm.pow 2) (ae_of_all _ fun a ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (huC a) 2)

private lemma sqrt_integral_norm_sq_eq {α H : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup H] {w : α → H} (hw : AEStronglyMeasurable w μ) :
    Real.sqrt (∫ a, ‖w a‖ ^ 2 ∂μ) = (eLpNorm w 2 μ).toReal := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hw,
    ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
  congr 1
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) (hw.norm.pow 2)]
  congr 1; refine lintegral_congr fun a ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.rpow_two]; simp [eNorm]

private lemma l2_sqrt_sub_abs_le {α H : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] [NormedAddCommGroup H] {u v : α → H}
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    {C D : ℝ} (huC : ∀ a, ‖u a‖ ≤ C) (hvC : ∀ a, ‖v a‖ ≤ C)
    (hD : 0 ≤ D) (hdiff : ∀ a, ‖u a - v a‖ ≤ D) :
    |Real.sqrt (∫ a, ‖u a‖ ^ 2 ∂μ) - Real.sqrt (∫ a, ‖v a‖ ^ 2 ∂μ)| ≤ D := by
  rw [sqrt_integral_norm_sq_eq hu, sqrt_integral_norm_sq_eq hv]
  have h1 : eLpNorm u 2 μ ≤ eLpNorm v 2 μ + eLpNorm (u - v) 2 μ := by
    have h := eLpNorm_add_le (f := v) (g := u - v) (p := 2) (μ := μ) one_le_two
    rwa [add_sub_cancel] at h
  have h2 : eLpNorm v 2 μ ≤ eLpNorm u 2 μ + eLpNorm (u - v) 2 μ := by
    have h := eLpNorm_add_le (f := u) (g := v - u) (p := 2) (μ := μ) one_le_two
    rwa [add_sub_cancel, ← neg_sub u v, eLpNorm_neg] at h
  have hfu : eLpNorm u 2 μ ≠ ⊤ := (MemLp.of_bound hu C (ae_of_all _ huC)).eLpNorm_lt_top.ne
  have hfv : eLpNorm v 2 μ ≠ ⊤ := (MemLp.of_bound hv C (ae_of_all _ hvC)).eLpNorm_lt_top.ne
  have hfd : eLpNorm (u - v) 2 μ ≠ ⊤ :=
    (MemLp.of_bound (hu.sub hv) D (ae_of_all _ hdiff)).eLpNorm_lt_top.ne
  have hle : (eLpNorm (u - v) 2 μ).toReal ≤ D := by
    have hb := eLpNorm_le_of_ae_bound (p := 2) (hu.sub hv) (ae_of_all _ hdiff)
    rw [measure_univ, ENNReal.one_rpow, one_mul] at hb
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal hD)
  have ht1 := (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfv, hfd⟩) h1).trans_eq
    (ENNReal.toReal_add hfv hfd)
  have ht2 := (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfu, hfd⟩) h2).trans_eq
    (ENNReal.toReal_add hfu hfd)
  rw [abs_sub_le_iff]; constructor <;> linarith

private lemma sq_integral_le_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    {C : ℝ} (hfC : ∀ a, |f a| ≤ C) : (∫ a, f a ∂μ) ^ 2 ≤ ∫ a, f a ^ 2 ∂μ := by
  have hle : eLpNorm f 1 μ ≤ eLpNorm f 2 μ := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  have hf2 : eLpNorm f 2 μ ≠ ⊤ := (MemLp.of_bound hf C (ae_of_all _ hfC)).eLpNorm_lt_top.ne
  have h1 : |∫ a, f a ∂μ| ≤ (eLpNorm f 1 μ).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hf, ← integral_norm_eq_lintegral_eNorm hf]
    exact norm_integral_le_integral_norm f
  have h2 := h1.trans ((ENNReal.toReal_mono hf2 hle).trans_eq (sqrt_integral_norm_sq_eq hf).symm)
  simpa [sq_abs, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] using
    pow_le_pow_left₀ (abs_nonneg _) h2 2

private lemma norm_sum_avg_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {m : ℕ} (hm : 0 < m) {C : ℝ} {f : Fin m → H} (hf : ∀ j, ‖f j‖ ≤ C) :
    ‖(m : ℝ)⁻¹ • ∑ j : Fin m, f j‖ ≤ C := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ ↦ hf j)) (by positivity)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hm_pos.ne']

private lemma measurable_integral_normSq_avg_sub {Ω α H : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure α} [SFinite μ] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {m : ℕ}
    {g : Fin m → Ω → α → H} (hg : ∀ j, Measurable (fun p : Ω × α ↦ g j p.1 p.2))
    {b : α → H} (hb : Measurable b) :
    Measurable fun ω ↦ ∫ a, ‖(m : ℝ)⁻¹ • ∑ j : Fin m, g j ω a - b a‖ ^ 2 ∂μ :=
  ((((Finset.measurable_sum Finset.univ fun j _ ↦ hg j).const_smul _).sub
    (hb.comp measurable_snd)).norm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable

private lemma measurable_integral_normSq_avg {Ω α H : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure α} [SFinite μ] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {m : ℕ}
    {g : Fin m → Ω → α → H} (hg : ∀ j, Measurable (fun p : Ω × α ↦ g j p.1 p.2)) :
    Measurable fun ω ↦ ∫ a, ‖(m : ℝ)⁻¹ • ∑ j : Fin m, g j ω a‖ ^ 2 ∂μ := by
  simpa only [sub_zero] using
    measurable_integral_normSq_avg_sub hg (measurable_const (a := (0 : H)))

private lemma integral_normSq_avg_slice_le {α β H : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {ν : Measure β} [IsProbabilityMeasure ν]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {m : ℕ} (hm : 0 < m) {φ : α → β → H} (hφ_meas : Measurable (Function.uncurry φ))
    {C : ℝ} (hφ_bound : ∀ a b, ‖φ a b‖ ≤ C) {a : α} (ha : ∫ b, φ a b ∂ν = 0) :
    ∫ y, ‖(m : ℝ)⁻¹ • ∑ j : Fin m, φ a (y j)‖ ^ 2 ∂(Measure.pi fun _ : Fin m ↦ ν) ≤
      C ^ 2 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let πm := Measure.pi (fun _ : Fin m ↦ ν)
  have hφa : Measurable (φ a) := hφ_meas.comp (measurable_const.prodMk measurable_id)
  have hX_lp : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      MemLp (fun y : Fin m → β ↦ φ a (y j)) 2 πm := fun j _ ↦ MemLp.of_bound
    (hφa.comp (measurable_pi_apply j)).aestronglyMeasurable C (ae_of_all _ fun y ↦ hφ_bound a (y j))
  have hX_mean : ∀ j ∈ (Finset.univ : Finset (Fin m)), ∫ y, φ a (y j) ∂πm = 0 := fun j _ ↦ by
    calc ∫ y, φ a (y j) ∂πm = ∫ b, φ a b ∂(πm.map (Function.eval j)) :=
            (integral_map (measurable_pi_apply j).aemeasurable hφa.aestronglyMeasurable).symm
      _ = ∫ b, φ a b ∂ν := by rw [(measurePreserving_eval (fun _ : Fin m ↦ ν) j).map_eq]
      _ = 0 := ha
  have hind := iIndepFun_pi (μ := fun _ : Fin m ↦ ν) (fun _ ↦ hφa.aemeasurable)
  have hbien := TauCeti.integral_norm_sum_sq_of_pairwise_indepFun hX_lp hX_mean
    (fun j _ k _ hjk ↦ hind.indepFun hjk)
  have hrew : (fun y : Fin m → β ↦ ‖(m : ℝ)⁻¹ • ∑ j : Fin m, φ a (y j)‖ ^ 2) =
      fun y ↦ (m : ℝ)⁻¹ ^ 2 * ‖∑ j : Fin m, φ a (y j)‖ ^ 2 := funext fun y ↦ by
    simp only [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹), mul_pow]
  rw [hrew, integral_const_mul, hbien]
  have hsum_le : ∑ j : Fin m, ∫ y, ‖φ a (y j)‖ ^ 2 ∂πm ≤ m • C ^ 2 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.sum_le_card_nsmul Finset.univ
      _ (C ^ 2) fun j _ ↦ (integral_mono (integrable_sq_of_bound
        (hX_lp j (Finset.mem_univ j)).aestronglyMeasurable (fun y ↦ hφ_bound a (y j)))
        (integrable_const (C ^ 2)) fun y ↦
          pow_le_pow_left₀ (norm_nonneg _) (hφ_bound a (y j)) 2).trans_eq (by simp)
  refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_
  rw [nsmul_eq_mul]; field_simp [hm_pos.ne']

/-- **General $L^2(\mu)$-norm bounded-differences concentration on `Measure.pi`**: for a jointly
measurable `C`-bounded kernel `φ : α → β → H` (`0 ≤ C`) with `∫ b, φ a b ∂ν = 0` for
`μ`-a.e. `a`, `∫ a, ‖m⁻¹ • ∑ j, φ a (y j)‖² dμ` exceeds `8 * C ^ 2 * t / m` with probability
at most `2 * Real.exp (-t)`. -/
theorem measureReal_integral_normSq_average_gt_le_pi
    {α β H : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {ν : Measure β} [IsProbabilityMeasure ν]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {m : ℕ} (hm : 0 < m) {φ : α → β → H} (hφ_meas : Measurable (Function.uncurry φ))
    {C : ℝ} (hC : 0 ≤ C) (hφ_bound : ∀ a b, ‖φ a b‖ ≤ C)
    (hφ_mean : ∀ᵐ a ∂μ, ∫ b, φ a b ∂ν = 0) {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : Fin m ↦ ν).real {y | 8 * C ^ 2 * t / (m : ℝ) <
        ∫ a, ‖(m : ℝ)⁻¹ • ∑ j : Fin m, φ a (y j)‖ ^ 2 ∂μ} ≤ 2 * Real.exp (-t) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let πm := Measure.pi (fun _ : Fin m ↦ ν)
  let S : (Fin m → β) → α → H := fun y a ↦ (m : ℝ)⁻¹ • ∑ j : Fin m, φ a (y j)
  have hS_joint : Measurable fun p : (Fin m → β) × α ↦ S p.1 p.2 :=
    (Finset.measurable_sum Finset.univ fun j _ ↦ hφ_meas.comp
      (measurable_snd.prodMk ((measurable_pi_apply j).comp measurable_fst))).const_smul _
  have hS_bd : ∀ y a, ‖S y a‖ ≤ C := fun y a ↦ norm_sum_avg_le hm fun j ↦ hφ_bound a (y j)
  rcases hC.eq_or_lt with rfl | hC_pos
  · have h_empty :
        {y : Fin m → β | 8 * (0 : ℝ) ^ 2 * t / (m : ℝ) < ∫ a, ‖S y a‖ ^ 2 ∂μ} = ∅ :=
      Set.eq_empty_of_forall_notMem fun y ↦ by
        have h0 : ∀ a, S y a = 0 := fun a ↦ norm_le_zero_iff.mp (hS_bd y a); simp [h0]
    change πm.real {y : Fin m → β | 8 * (0 : ℝ) ^ 2 * t / (m : ℝ) < ∫ a, ‖S y a‖ ^ 2 ∂μ} ≤ _
    rw [h_empty, measureReal_empty]; positivity
  · rcases le_or_gt t (1 / 2 : ℝ) with ht_small | _
    · exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans
        (one_le_two_mul_exp_neg_of_le_half ht_small)
    · let G : (Fin m → β) × α → ℝ := fun p ↦ ‖S p.1 p.2‖ ^ 2
      let I_sq : (Fin m → β) → ℝ := fun y ↦ ∫ a, G (y, a) ∂μ
      let F : (Fin m → β) → ℝ := fun y ↦ Real.sqrt (I_sq y)
      have hF_meas : Measurable F :=
        (hS_joint.norm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable.sqrt
      have hSy_meas : ∀ z : Fin m → β, AEStronglyMeasurable (S z) μ := fun z ↦
        (hS_joint.comp ((measurable_const (a := z)).prodMk measurable_id)).aestronglyMeasurable
      have hF_bd : HasBoundedDifferences F (fun _ : Fin m ↦ 2 * C / (m : ℝ)) := by
        rw [hasBoundedDifferences_iff]; intro i y y' hyy'
        refine l2_sqrt_sub_abs_le (hSy_meas y) (hSy_meas y') (hS_bd y) (hS_bd y') (by positivity)
          fun a ↦ ?_
        have hdiff : S y a - S y' a = (m : ℝ)⁻¹ • (φ a (y i) - φ a (y' i)) := by
          simp only [S, ← smul_sub, ← Finset.sum_sub_distrib]; congr 1
          exact Finset.sum_eq_single i (fun j _ hji ↦ by rw [hyy' j hji, sub_self])
            (fun hi ↦ absurd (Finset.mem_univ i) hi)
        rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
          (add_le_add (hφ_bound a (y i)) (hφ_bound a (y' i)))) (by positivity)).trans_eq (by ring)
      have hF_abs_le : ∀ y, |F y| ≤ C := fun y ↦ by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        exact (Real.sqrt_le_sqrt ((integral_mono (integrable_sq_of_bound (hSy_meas y) (hS_bd y))
          (integrable_const _) fun a ↦ pow_le_pow_left₀ (norm_nonneg _) (hS_bd y a) 2).trans_eq
            (by simp))).trans_eq (Real.sqrt_sq hC_pos.le)
      have hG_int : Integrable G (πm.prod μ) :=
        integrable_sq_of_bound hS_joint.aestronglyMeasurable (fun p ↦ hS_bd p.1 p.2)
      have h_mean_sq : ∫ y, F y ^ 2 ∂πm ≤ C ^ 2 / (m : ℝ) := by
        rw [show (fun y ↦ F y ^ 2) = I_sq from
          funext fun y ↦ Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
        change ∫ y, ∫ a, G (y, a) ∂μ ∂πm ≤ C ^ 2 / (m : ℝ); rw [integral_integral_swap hG_int]
        exact (integral_mono_ae hG_int.integral_prod_right (integrable_const _)
          (hφ_mean.mono fun _ ha ↦ integral_normSq_avg_slice_le hm hφ_meas hφ_bound ha)).trans_eq
            (by simp)
      have h_mean_norm : ∫ y, F y ∂πm ≤ C / Real.sqrt (m : ℝ) :=
        (Real.le_sqrt_of_sq_le ((sq_integral_le_integral_sq hF_meas.aestronglyMeasurable
          hF_abs_le).trans h_mean_sq)).trans_eq
            (by rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hC_pos.le])
      set ε := Real.sqrt (2 * C ^ 2 * t / (m : ℝ))
      have hC_le : C / Real.sqrt (m : ℝ) ≤ ε := by
        rw [← Real.sqrt_sq (div_nonneg hC_pos.le (Real.sqrt_nonneg _))]
        refine Real.sqrt_le_sqrt ?_
        rw [div_pow, Real.sq_sqrt hm_pos.le, div_le_div_iff_of_pos_right hm_pos]
        nlinarith [sq_nonneg C]
      have h2ε : 2 * ε = Real.sqrt (8 * C ^ 2 * t / (m : ℝ)) := by
        rw [show (2 : ℝ) = Real.sqrt 4 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
          ← Real.sqrt_mul (by norm_num)]; congr 1; ring
      have h_sub : {y : Fin m → β | 8 * C ^ 2 * t / (m : ℝ) < I_sq y} ⊆
          {y : Fin m → β | ε ≤ F y - ∫ z, F z ∂πm} := fun y hy ↦ by
        simp only [Set.mem_ofPred_eq] at hy ⊢
        have hF2 : I_sq y = F y ^ 2 := (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm
        have hF_gt : Real.sqrt (8 * C ^ 2 * t / (m : ℝ)) < F y :=
          (Real.sqrt_lt' (Real.sqrt_pos.mpr (lt_of_le_of_lt (by positivity) hy))).mpr (hF2 ▸ hy)
        linarith
      have h_exp_eq : -2 * ε ^ 2 / ∑ _ : Fin m, (2 * C / (m : ℝ)) ^ 2 = -t := by
        rw [Real.sq_sqrt (by positivity), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; field_simp [hC_pos.ne', hm_pos.ne']
      calc πm.real {y | 8 * C ^ 2 * t / (m : ℝ) < I_sq y}
          ≤ πm.real {y | ε ≤ F y - ∫ z, F z ∂πm} := measureReal_mono h_sub
        _ ≤ Real.exp (-2 * ε ^ 2 / ∑ _ : Fin m, (2 * C / (m : ℝ)) ^ 2) :=
            hF_bd.measureReal_sub_integral_ge_le (fun _ ↦ ν) hF_meas (Real.sqrt_nonneg _)
        _ = Real.exp (-t) := by rw [h_exp_eq]
        _ ≤ 2 * Real.exp (-t) := by linarith [Real.exp_pos (-t)]

/-- **General $L^2(\mu)$-norm bounded-differences concentration for i.i.d. samples**: for `0 < m`,
a jointly measurable `C`-bounded kernel `φ : α → β → H` (`0 ≤ C`) with `∫ b, φ a b ∂ν = 0` for
`μ`-a.e. `a`, and i.i.d. samples `Y : Fin m → Ω → β` with law `ν`,
`∫ a, ‖m⁻¹ • ∑ j, φ a (Y j ω)‖² dμ` exceeds `8 * C ^ 2 * t / m` with probability at most
`2 * Real.exp (-t)`. -/
theorem measureReal_integral_normSq_average_gt_le
    {Ω α β H : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} {μ : Measure α} [IsProbabilityMeasure μ]
    {ν : Measure β} [IsProbabilityMeasure ν]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {m : ℕ} (hm : 0 < m) {φ : α → β → H} (hφ_meas : Measurable (Function.uncurry φ))
    {C : ℝ} (hC : 0 ≤ C) (hφ_bound : ∀ a b, ‖φ a b‖ ≤ C)
    (hφ_mean : ∀ᵐ a ∂μ, ∫ b, φ a b ∂ν = 0) {Y : Fin m → Ω → β} (hY_indep : iIndepFun Y P)
    (hY_meas : ∀ j, Measurable (Y j)) (hY_map : ∀ j, P.map (Y j) = ν) {t : ℝ} (ht : 0 < t) :
    P.real {ω | 8 * C ^ 2 * t / (m : ℝ) <
        ∫ a, ‖(m : ℝ)⁻¹ • ∑ j : Fin m, φ a (Y j ω)‖ ^ 2 ∂μ} ≤ 2 * Real.exp (-t) := by
  have hmp : MeasurePreserving (fun ω j ↦ Y j ω) P (Measure.pi fun _ : Fin m ↦ ν) := by
    refine ⟨Measurable.of_eval hY_meas, ?_⟩
    rw [hY_indep.map_fun_eq_pi_map fun j ↦ (hY_meas j).aemeasurable]; simp_rw [hY_map]
  have hI_meas := measurable_integral_normSq_avg (μ := μ)
    (g := fun j (y : Fin m → β) a ↦ φ a (y j)) fun j ↦
      hφ_meas.comp (measurable_snd.prodMk ((measurable_pi_apply j).comp measurable_fst))
  rw [show {ω | 8 * C ^ 2 * t / (m : ℝ) <
        ∫ a, ‖(m : ℝ)⁻¹ • ∑ j : Fin m, φ a (Y j ω)‖ ^ 2 ∂μ} =
      (fun ω j ↦ Y j ω) ⁻¹' {y : Fin m → β | 8 * C ^ 2 * t / (m : ℝ) <
        ∫ a, ‖(m : ℝ)⁻¹ • ∑ j : Fin m, φ a (y j)‖ ^ 2 ∂μ} from rfl,
    hmp.measureReal_preimage (measurableSet_lt measurable_const hI_meas).nullMeasurableSet]
  exact measureReal_integral_normSq_average_gt_le_pi hm hφ_meas hC hφ_bound hφ_mean ht

/-- Complement high-probability form of `measureReal_integral_normSq_average_gt_le`. -/
theorem one_sub_two_exp_le_measureReal_integral_normSq_average_le
    {Ω α β H : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α} [IsProbabilityMeasure μ]
    {ν : Measure β} [IsProbabilityMeasure ν]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {m : ℕ} (hm : 0 < m) {φ : α → β → H} (hφ_meas : Measurable (Function.uncurry φ))
    {C : ℝ} (hC : 0 ≤ C) (hφ_bound : ∀ a b, ‖φ a b‖ ≤ C)
    (hφ_mean : ∀ᵐ a ∂μ, ∫ b, φ a b ∂ν = 0) {Y : Fin m → Ω → β} (hY_indep : iIndepFun Y P)
    (hY_meas : ∀ j, Measurable (Y j)) (hY_map : ∀ j, P.map (Y j) = ν) {t : ℝ} (ht : 0 < t) :
    1 - 2 * Real.exp (-t) ≤ P.real {ω |
      ∫ a, ‖(m : ℝ)⁻¹ • ∑ j : Fin m, φ a (Y j ω)‖ ^ 2 ∂μ ≤ 8 * C ^ 2 * t / (m : ℝ)} :=
  measureReal_le_eq_compl_lt (measurable_integral_normSq_avg (μ := μ)
      (g := fun j ω a ↦ φ a (Y j ω)) fun j ↦
        hφ_meas.comp (measurable_snd.prodMk ((hY_meas j).comp measurable_fst))) _ _
    (measureReal_integral_normSq_average_gt_le hm hφ_meas hC hφ_bound hφ_mean
      hY_indep hY_meas hY_map ht)

end L2BoundedDifferences

/-! ### 3. Kernel Empirical Deviation and Barycentric First-Term $L^2$ Tails -/

section KernelAndBarycentricTails

private lemma inv_smul_sum_sub_const {H : Type*} [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (hn : 0 < n) (f : Fin n → H) (b : H) :
    (n : ℝ)⁻¹ • ∑ j : Fin n, (f j - b) = (n : ℝ)⁻¹ • ∑ j : Fin n, f j - b := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_sub,
    ← Nat.cast_smul_eq_nsmul ℝ n b, smul_smul, inv_mul_cancel₀ hn_ne, one_smul]

private lemma ae_measureReal_eq_of_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hfg : f =ᵐ[P] g) (r : ℝ) :
    P.real {ω | r < f ω} = P.real {ω | r < g ω} := by
  have h_ae : ({ω | r < f ω} : Set Ω) =ᵐ[P] {ω | r < g ω} :=
    hfg.mono fun ω hω ↦ by simp only [Set.mem_ofPred_eq, hω]
  rw [measureReal_def, measureReal_def, measure_congr h_ae]

private lemma measurable_kernelExp_comp {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (η : ℝ)
    {pot : EuclideanSpace ℝ (Fin d) → ℝ} (hpot : Measurable pot)
    {U V : Ω → EuclideanSpace ℝ (Fin d)} (hU : Measurable U) (hV : Measurable V) :
    Measurable fun ω ↦ Real.exp (-η * ‖U ω - V ω‖ ^ 2 + η * pot (V ω)) :=
  ((((hU.sub hV).norm.pow_const 2).const_mul (-η)).add ((hpot.comp hV).const_mul η)).exp

private lemma measurable_integral_kernelExp {d : ℕ} (η : ℝ)
    {γ : Measure (EuclideanSpace ℝ (Fin d))} [SFinite γ]
    {pot : EuclideanSpace ℝ (Fin d) → ℝ} (hpot : Measurable pot) :
    Measurable fun u : EuclideanSpace ℝ (Fin d) ↦
      ∫ v', Real.exp (-η * ‖u - v'‖ ^ 2 + η * pot v') ∂γ :=
  (measurable_kernelExp_comp η hpot measurable_fst measurable_snd).stronglyMeasurable
    |>.integral_prod_right'.measurable

private lemma kernel_exp_tail_core
    {d n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ γ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    {pot : EuclideanSpace ℝ (Fin d) → ℝ} (hpot_meas : Measurable pot)
    (hpot_bd : ∀ᵐ v ∂γ, pot v ≤ 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hZ_indep : iIndepFun Z P)
    (hZ_meas : ∀ j, Measurable (Z j)) (hZ_map : ∀ j, P.map (Z j) = γ) {t : ℝ} (ht : 0 < t) :
    P.real {ω | 32 * Real.exp (2 * η) * t / (n : ℝ) <
        ∫ u, ((n : ℝ)⁻¹ * ∑ j : Fin n, Real.exp (-η * ‖u - Z j ω‖ ^ 2 + η * pot (Z j ω)) -
          ∫ v', Real.exp (-η * ‖u - v'‖ ^ 2 + η * pot v') ∂γ) ^ 2 ∂μ} ≤ 2 * Real.exp (-t) := by
  let ker : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u v ↦ Real.exp (-η * ‖u - v‖ ^ 2 + η * pot v)
  let mker : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ ∫ v', ker u v' ∂γ
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u v ↦ if pot v ≤ 1 then ker u v - mker u else 0
  have hφ_meas : Measurable (Function.uncurry φ) := Measurable.ite
    (measurableSet_le (hpot_meas.comp measurable_snd) measurable_const)
    ((measurable_kernelExp_comp η hpot_meas measurable_fst measurable_snd).sub
      ((measurable_integral_kernelExp η hpot_meas).comp measurable_fst)) measurable_const
  have hker_bd : ∀ u v, pot v ≤ 1 → 0 ≤ ker u v ∧ ker u v ≤ Real.exp η := fun u v hv ↦
    ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖u - v‖])⟩
  have hker_int : ∀ u, Integrable (ker u) γ := fun u ↦ (integrable_const (Real.exp η)).mono'
    (measurable_kernelExp_comp η hpot_meas measurable_const measurable_id).aestronglyMeasurable
    (hpot_bd.mono fun v hv ↦ by
      rw [Real.norm_of_nonneg (hker_bd u v hv).1]; exact (hker_bd u v hv).2)
  have hmker_bd : ∀ u, 0 ≤ mker u ∧ mker u ≤ Real.exp η := fun u ↦
    ⟨integral_nonneg fun _ ↦ (Real.exp_pos _).le, (integral_mono_ae (hker_int u)
      (integrable_const _) (hpot_bd.mono fun v hv ↦ (hker_bd u v hv).2)).trans_eq (by simp)⟩
  have hφ_bd : ∀ u v, ‖φ u v‖ ≤ 2 * Real.exp η := fun u v ↦ by
    dsimp only [φ]; split_ifs with hv
    · rw [Real.norm_eq_abs, abs_le]; constructor <;>
        linarith [(hker_bd u v hv).1, (hker_bd u v hv).2, (hmker_bd u).1, (hmker_bd u).2]
    · rw [norm_zero]; positivity
  have hφ_mean : ∀ᵐ u ∂μ, ∫ v, φ u v ∂γ = 0 := ae_of_all _ fun u ↦ by
    have hcongr : (fun v ↦ φ u v) =ᵐ[γ] fun v ↦ ker u v - mker u :=
      hpot_bd.mono fun v hv ↦ by simp [φ, hv]
    rw [integral_congr_ae hcongr, integral_sub (hker_int u) (integrable_const (mker u)),
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hZ_bd : ∀ᵐ ω ∂P, ∀ j : Fin n, pot (Z j ω) ≤ 1 := ae_all_iff.mpr fun j ↦
    (⟨hZ_meas j, hZ_map j⟩ : MeasurePreserving (Z j) P γ).quasiMeasurePreserving.ae hpot_bd
  have h_ae_eq :
      (fun ω ↦ ∫ u, ((n : ℝ)⁻¹ * ∑ j : Fin n, ker u (Z j ω) - mker u) ^ 2 ∂μ) =ᵐ[P]
        fun ω ↦ ∫ u, ‖(n : ℝ)⁻¹ • ∑ j : Fin n, φ u (Z j ω)‖ ^ 2 ∂μ :=
    hZ_bd.mono fun ω hω ↦ integral_congr_ae (ae_of_all _ fun u ↦ by
      have hφ_eq : ∀ j : Fin n, φ u (Z j ω) = ker u (Z j ω) - mker u := fun j ↦ by
        simp [φ, hω j]
      dsimp only; rw [Real.norm_eq_abs, sq_abs]
      simp_rw [hφ_eq]; rw [inv_smul_sum_sub_const (H := ℝ) hn, smul_eq_mul])
  have hC_eq : 8 * (2 * Real.exp η) ^ 2 = 32 * Real.exp (2 * η) := by
    rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]; ring
  have hconc := measureReal_integral_normSq_average_gt_le hn hφ_meas (by positivity) hφ_bd
    hφ_mean hZ_indep hZ_meas hZ_map ht
  rw [hC_eq] at hconc; exact (ae_measureReal_eq_of_ae_eq h_ae_eq _).trans_le hconc

private lemma measurable_integral_kernelExp_sub_sq
    {d n : ℕ} (η : ℝ) {μ γ : Measure (EuclideanSpace ℝ (Fin d))} [SFinite μ] [SFinite γ]
    {pot : EuclideanSpace ℝ (Fin d) → ℝ} (hpot : Measurable pot)
    {Ω : Type*} [MeasurableSpace Ω] {Z : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hZ_meas : ∀ j, Measurable (Z j)) :
    Measurable fun ω ↦ ∫ u, ((n : ℝ)⁻¹ * ∑ j : Fin n,
        Real.exp (-η * ‖u - Z j ω‖ ^ 2 + η * pot (Z j ω)) -
      ∫ v', Real.exp (-η * ‖u - v'‖ ^ 2 + η * pot v') ∂γ) ^ 2 ∂μ :=
  (((Finset.measurable_sum Finset.univ fun j _ ↦ measurable_kernelExp_comp η hpot measurable_snd
      ((hZ_meas j).comp measurable_fst)).const_mul _ |>.sub
    ((measurable_integral_kernelExp η hpot).comp measurable_snd)).pow_const
    2).stronglyMeasurable.integral_prod_right'.measurable

/-- **Kernel empirical deviation tail (`lem:extended_control`, `Y` side)**: for `0 < n`,
`0 < η`, and i.i.d. samples `Y : Fin n → Ω → E` from `ν`, the $L^2(\mu)$ deviation of the
empirical kernel average from `y' ↦ ∫ exp (-η ‖u - y'‖² + η g_⋆(y')) dν` exceeds
`32 * exp (2 * η) * t / n` with probability at most `2 * exp (-t)`. -/
theorem measureReal_integral_kernelExpG_sq_gt_le
    {d n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hY_indep : iIndepFun Y P) (hY_meas : ∀ j, Measurable (Y j))
    (hY_map : ∀ j, P.map (Y j) = ν) {t : ℝ} (ht : 0 < t) :
    P.real {ω | 32 * Real.exp (2 * η) * t / (n : ℝ) <
        ∫ u, ((n : ℝ)⁻¹ * ∑ j : Fin n,
            Real.exp (-η * ‖u - Y j ω‖ ^ 2 + η * popDualPotentialG η μ ν (Y j ω)) -
          ∫ y', Real.exp (-η * ‖u - y'‖ ^ 2 +
            η * popDualPotentialG η μ ν y') ∂ν) ^ 2 ∂μ} ≤ 2 * Real.exp (-t) :=
  kernel_exp_tail_core hn hη (measurable_popDualPotentialG η μ ν)
    (ae_of_all _ fun v ↦ (abs_le.mp (abs_popDualPotentialG_le_one η μ ν v)).2)
    hY_indep hY_meas hY_map ht

/-- Complement high-probability form of `measureReal_integral_kernelExpG_sq_gt_le`. -/
theorem one_sub_two_exp_le_measureReal_integral_kernelExpG_sq_le
    {d n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hY_indep : iIndepFun Y P) (hY_meas : ∀ j, Measurable (Y j))
    (hY_map : ∀ j, P.map (Y j) = ν) {t : ℝ} (ht : 0 < t) :
    1 - 2 * Real.exp (-t) ≤
      P.real {ω | ∫ u, ((n : ℝ)⁻¹ * ∑ j : Fin n,
          Real.exp (-η * ‖u - Y j ω‖ ^ 2 + η * popDualPotentialG η μ ν (Y j ω)) -
        ∫ y', Real.exp (-η * ‖u - y'‖ ^ 2 + η * popDualPotentialG η μ ν y') ∂ν) ^ 2 ∂μ ≤
        32 * Real.exp (2 * η) * t / (n : ℝ)} :=
  measureReal_le_eq_compl_lt
    (measurable_integral_kernelExp_sub_sq η (measurable_popDualPotentialG η μ ν) hY_meas) _ _
    (measureReal_integral_kernelExpG_sq_gt_le hn hη hY_indep hY_meas hY_map ht)

/-- **Kernel empirical deviation tail (`lem:extended_control`, `X` side)**: for `0 < n`,
`0 < η`, `μ, ν` supported on the `1 / 2`-ball, and i.i.d. samples `X : Fin n → Ω → E` from `μ`,
the $L^2(\nu)$ deviation of the empirical kernel average from
`x' ↦ ∫ exp (-η ‖x' - v‖² + η f_⋆(x')) dμ` exceeds `32 * exp (2 * η) * t / n` with probability
at most `2 * exp (-t)`. -/
theorem measureReal_integral_kernelExpF_sq_gt_le
    {d n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hX_indep : iIndepFun X P)
    (hX_meas : ∀ i, Measurable (X i)) (hX_map : ∀ i, P.map (X i) = μ) {t : ℝ} (ht : 0 < t) :
    P.real {ω | 32 * Real.exp (2 * η) * t / (n : ℝ) <
        ∫ v, ((n : ℝ)⁻¹ * ∑ i : Fin n,
            Real.exp (-η * ‖X i ω - v‖ ^ 2 + η * popDualPotentialF η μ ν (X i ω)) -
          ∫ x', Real.exp (-η * ‖x' - v‖ ^ 2 +
            η * popDualPotentialF η μ ν x') ∂μ) ^ 2 ∂ν} ≤ 2 * Real.exp (-t) := by
  simpa only [norm_sub_rev _ (_ : EuclideanSpace ℝ (Fin d))] using
    kernel_exp_tail_core hn hη (measurable_popDualPotentialF η μ ν)
      (hμ.mono fun x hx ↦ popDualPotentialF_le_one hη hμ hν hx) hX_indep hX_meas hX_map ht

/-- Complement high-probability form of `measureReal_integral_kernelExpF_sq_gt_le`. -/
theorem one_sub_two_exp_le_measureReal_integral_kernelExpF_sq_le
    {d n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hX_indep : iIndepFun X P)
    (hX_meas : ∀ i, Measurable (X i)) (hX_map : ∀ i, P.map (X i) = μ) {t : ℝ} (ht : 0 < t) :
    1 - 2 * Real.exp (-t) ≤
      P.real {ω | ∫ v, ((n : ℝ)⁻¹ * ∑ i : Fin n,
          Real.exp (-η * ‖X i ω - v‖ ^ 2 + η * popDualPotentialF η μ ν (X i ω)) -
        ∫ x', Real.exp (-η * ‖x' - v‖ ^ 2 + η * popDualPotentialF η μ ν x') ∂μ) ^ 2 ∂ν ≤
        32 * Real.exp (2 * η) * t / (n : ℝ)} := by
  have hrev : ∀ a b : EuclideanSpace ℝ (Fin d), ‖a - b‖ = ‖b - a‖ := norm_sub_rev
  have hm' : Measurable fun ω ↦ ∫ v, ((n : ℝ)⁻¹ * ∑ i : Fin n,
      Real.exp (-η * ‖X i ω - v‖ ^ 2 + η * popDualPotentialF η μ ν (X i ω)) -
    ∫ x', Real.exp (-η * ‖x' - v‖ ^ 2 + η * popDualPotentialF η μ ν x') ∂μ) ^ 2 ∂ν := by
    simpa only [hrev] using measurable_integral_kernelExp_sub_sq η (μ := ν) (γ := μ) (Z := X)
      (measurable_popDualPotentialF η μ ν) hX_meas
  exact measureReal_le_eq_compl_lt hm' _ _
    (measureReal_integral_kernelExpF_sq_gt_le hn hη hμ hν hX_indep hX_meas hX_map ht)

/-- **Barycentric-map first-term $L^2(\mu)$ tail (`subsec:proof_maps_full`)**: for `0 < n`,
`0 < η`, `μ, ν` supported on the `1 / 2`-ball, and i.i.d. samples `Y : Fin n → Ω → E` from `ν`,
the $L^2(\mu)$ distance squared between `u ↦ n⁻¹ • ∑ j, p_⋆(u, Y j ω) • Y j ω` and
`popBarycentricMap η μ ν` exceeds `8 * exp (10 * η) * t / n` with probability at most
`2 * exp (-t)`. -/
theorem measureReal_integral_empBarycentricStar_sq_gt_le
    {d n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hY_indep : iIndepFun Y P)
    (hY_meas : ∀ j, Measurable (Y j)) (hY_map : ∀ j, P.map (Y j) = ν) {t : ℝ} (ht : 0 < t) :
    P.real {ω | 8 * Real.exp (10 * η) * t / (n : ℝ) <
        ∫ u, ‖(n : ℝ)⁻¹ • ∑ j : Fin n, popDensity η μ ν u (Y j ω) • Y j ω -
          popBarycentricMap η μ ν u‖ ^ 2 ∂μ} ≤ 2 * Real.exp (-t) := by
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun u v ↦ if ‖u‖ ≤ 1 / 2 ∧ ‖v‖ ≤ 1 / 2 then
      popDensity η μ ν u v • v - popBarycentricMap η μ ν u else 0
  have hball : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      ‖p.1‖ ≤ 1 / 2 ∧ ‖p.2‖ ≤ 1 / 2} :=
    ((isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
      (isClosed_le (continuous_norm.comp continuous_snd) continuous_const)).measurableSet
  have hφ_meas : Measurable (Function.uncurry φ) := Measurable.ite hball
    (((measurable_popDensity_comp η μ ν measurable_fst measurable_snd).smul measurable_snd).sub
      ((measurable_popBarycentricMap η μ ν).comp measurable_fst)) measurable_const
  have hφ_bd : ∀ u v, ‖φ u v‖ ≤ Real.exp (5 * η) := fun u v ↦ by
    dsimp only [φ]; split_ifs with huv
    · have hp := popDensity_le_exp_five_eta hη hμ hν huv.1 (y := v)
      have hb := norm_popBarycentricMap_le hη μ ν hν u
      have hexp : 1 ≤ Real.exp (5 * η) := Real.one_le_exp (by linarith)
      have htri : ‖popDensity η μ ν u v • v - popBarycentricMap η μ ν u‖ ≤
          popDensity η μ ν u v * ‖v‖ + ‖popBarycentricMap η μ ν u‖ := by
        simpa [norm_smul, Real.norm_of_nonneg (popDensity_nonneg _ _ _ _ _)] using
          norm_sub_le (popDensity η μ ν u v • v) (popBarycentricMap η μ ν u)
      linarith [mul_le_mul hp huv.2 (norm_nonneg _) (Real.exp_pos _).le]
    · rw [norm_zero]; positivity
  have hφ_mean : ∀ᵐ u ∂μ, ∫ v, φ u v ∂ν = 0 := ae_of_all _ fun u ↦ by
    by_cases hu : ‖u‖ ≤ 1 / 2
    · have hcongr : (fun v ↦ φ u v) =ᵐ[ν]
          fun v ↦ popDensity η μ ν u v • v - popBarycentricMap η μ ν u :=
        hν.mono fun _ hv ↦ ite_eq_left ⟨hu, hv⟩
      have hint : Integrable (fun v ↦ popDensity η μ ν u v • v) ν :=
        (integrable_const (Real.exp (5 * η) * (1 / 2))).mono'
          ((measurable_popDensity_comp η μ ν measurable_const measurable_id).smul
            measurable_id).aestronglyMeasurable
          (hν.mono fun v hv ↦ by
            rw [norm_smul, Real.norm_of_nonneg (popDensity_nonneg _ _ _ _ _)]
            exact mul_le_mul (popDensity_le_exp_five_eta hη hμ hν hu) hv (norm_nonneg _)
              (Real.exp_pos _).le)
      rw [integral_congr_ae hcongr,
        integral_sub hint (integrable_const (popBarycentricMap η μ ν u)), integral_const,
        probReal_univ, one_smul, sub_eq_zero]; rfl
    · have h0 : (fun v ↦ φ u v) = fun _ ↦ 0 := funext fun _ ↦ ite_eq_right fun h ↦ hu h.1
      simp [h0]
  have hY_ball : ∀ᵐ ω ∂P, ∀ j : Fin n, ‖Y j ω‖ ≤ 1 / 2 := ae_all_iff.mpr fun j ↦
    (⟨hY_meas j, hY_map j⟩ : MeasurePreserving (Y j) P ν).quasiMeasurePreserving.ae hν
  have h_ae_eq :
      (fun ω ↦ ∫ u, ‖(n : ℝ)⁻¹ • ∑ j : Fin n, popDensity η μ ν u (Y j ω) • Y j ω -
          popBarycentricMap η μ ν u‖ ^ 2 ∂μ) =ᵐ[P]
        fun ω ↦ ∫ u, ‖(n : ℝ)⁻¹ • ∑ j : Fin n, φ u (Y j ω)‖ ^ 2 ∂μ :=
    hY_ball.mono fun ω hω ↦ integral_congr_ae (hμ.mono fun u hu ↦ by
      have hφ_eq : ∀ j : Fin n,
          φ u (Y j ω) = popDensity η μ ν u (Y j ω) • Y j ω - popBarycentricMap η μ ν u :=
        fun j ↦ ite_eq_left ⟨hu, hω j⟩
      simp_rw [hφ_eq, inv_smul_sum_sub_const hn])
  have hC_eq : 8 * (Real.exp (5 * η)) ^ 2 = 8 * Real.exp (10 * η) := by
    rw [← Real.exp_nat_mul]; congr 2; ring
  have hconc := measureReal_integral_normSq_average_gt_le hn hφ_meas (Real.exp_pos _).le
    hφ_bd hφ_mean hY_indep hY_meas hY_map ht
  rw [hC_eq] at hconc; exact (ae_measureReal_eq_of_ae_eq h_ae_eq _).trans_le hconc

/-- Complement high-probability form of `measureReal_integral_empBarycentricStar_sq_gt_le`. -/
theorem one_sub_two_exp_le_measureReal_integral_empBarycentricStar_sq_le
    {d n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hY_indep : iIndepFun Y P)
    (hY_meas : ∀ j, Measurable (Y j)) (hY_map : ∀ j, P.map (Y j) = ν) {t : ℝ} (ht : 0 < t) :
    1 - 2 * Real.exp (-t) ≤
      P.real {ω | ∫ u, ‖(n : ℝ)⁻¹ • ∑ j : Fin n, popDensity η μ ν u (Y j ω) • Y j ω -
          popBarycentricMap η μ ν u‖ ^ 2 ∂μ ≤ 8 * Real.exp (10 * η) * t / (n : ℝ)} :=
  measureReal_le_eq_compl_lt
    (measurable_integral_normSq_avg_sub (μ := μ)
      (g := fun j ω u ↦ popDensity η μ ν u (Y j ω) • Y j ω)
      (fun j ↦ (measurable_popDensity_comp η μ ν measurable_snd
        ((hY_meas j).comp measurable_fst)).smul ((hY_meas j).comp measurable_fst))
      (measurable_popBarycentricMap η μ ν)) _ _
    (measureReal_integral_empBarycentricStar_sq_gt_le hn hη hμ hν hY_indep hY_meas hY_map ht)

end KernelAndBarycentricTails

end Papers.arxiv_2206_13472
