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

public import Papers.arxiv_2206_13472.ClassificationMargin
public import Papers.arxiv_2206_13472.EOTDuality
public import Papers.arxiv_2206_13472.EmpiricalDual

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2206_13472.Concentration
import Papers.arxiv_2206_13472.StabilityCore
import Papers.arxiv_2206_13472.TailBounds

/-!
# Entropic Optimal Transport for Transfer Learning: Regression and Classification

This module formalizes the transfer-learning applications of entropic optimal transport from
Rigollet and Stromme, *On the sample complexity of entropic optimal transport* (arXiv:2206.13472,
Section 3.2 and Section 5.3):

1. **Population and empirical transfer regression**:
   - The joint transfer law `transferJointLaw η μ ν q` of `(X, Y, A)` with `(X, Y) ~ π_⋆` and
     conditional label law `A | Y ~ q(· | Y)`.
   - The population regression function `popTransferReg η μ ν ω x = E_ω[A * p_⋆(x, Y)]`
     (`eqn:def_h_star`), its conditional-expectation characterization
     `setIntegral_popTransferReg_eq`, and its `L²(μ)` least-squares minimality
     `popTransferReg_isMin_L2` (`eqn:pop_npls_problem`).
   - The empirical transfer regression estimator
     `empTransferReg η x y a u = n⁻¹ ∑ j, a_j p_n(u, y_j)` (`eqn:emp_npls_soln`) and its empirical
     weighted least-squares minimality `empTransferReg_isMin_emp` (`eqn:emp_npls_problem`).
2. **Transfer regression sample complexity** (`thm:sample_complexity_npls`):
   dimension-free `O(1 / n)` expected squared `L²(μ)` estimation error under bounded labels
   `|A| ≤ 1` and bounded support on the `1 / 2`-ball.
3. **Pointwise deviation and plug-in classification excess risk** (`eqn:devbdclassif`,
   `thm:classif`):
   - Explicit sub-Gaussian pointwise deviation bound `|h_n(x) - h_⋆(x)| ≤ C(η) √(t / n)` with
     probability at least `1 - 8 exp (-t)` for every `x` with `‖x‖ ≤ 1 / 2` and `t > 0`.
   - Under binary labels `A ∈ {0, 1}` and the Mammen–Tsybakov margin condition with exponent
     `α > 0`, expected plug-in classification excess risk `O(n ^ (-(1 + α) / 2))`.

## Main declarations

* `ProbabilityTheory.EntropicOT.transferJointLaw`,
  `ProbabilityTheory.EntropicOT.transferJointLaw_def`,
  `ProbabilityTheory.EntropicOT.isProbabilityMeasure_transferJointLaw`,
  `ProbabilityTheory.EntropicOT.transferJointLaw_map_xy`,
  `ProbabilityTheory.EntropicOT.transferJointLaw_map_fst`,
  `ProbabilityTheory.EntropicOT.transferJointLaw_map_snd`,
  `ProbabilityTheory.EntropicOT.transferJointLaw_eq_withDensity`
* `ProbabilityTheory.EntropicOT.popTransferReg`,
  `ProbabilityTheory.EntropicOT.popTransferReg_def`,
  `ProbabilityTheory.EntropicOT.measurable_popTransferReg`,
  `ProbabilityTheory.EntropicOT.abs_popTransferReg_le_one`,
  `ProbabilityTheory.EntropicOT.integral_mul_popTransferReg`,
  `ProbabilityTheory.EntropicOT.setIntegral_popTransferReg_eq`,
  `ProbabilityTheory.EntropicOT.integral_sub_sq_eq_add_popTransferReg`,
  `ProbabilityTheory.EntropicOT.popTransferReg_isMin_L2`
* `ProbabilityTheory.EntropicOT.empTransferReg`,
  `ProbabilityTheory.EntropicOT.empTransferReg_def`,
  `ProbabilityTheory.EntropicOT.measurable_empTransferReg`,
  `ProbabilityTheory.EntropicOT.empTransferReg_sub_sq_eq_add`,
  `ProbabilityTheory.EntropicOT.empTransferReg_isMin_emp`
* `ProbabilityTheory.EntropicOT.transferRegression_L2_rate`
* `ProbabilityTheory.EntropicOT.transferPointwiseConst`,
  `ProbabilityTheory.EntropicOT.transferPointwiseConst_pos`,
  `ProbabilityTheory.EntropicOT.measureReal_abs_empTransferReg_sub_popTransferReg_gt_le`,
  `ProbabilityTheory.EntropicOT.one_sub_eight_exp_le_measureReal_abs_empTransferReg_sub_le`,
  `ProbabilityTheory.EntropicOT.transferClassification_excessRisk_le`

## Source correspondence

Corresponds to `main.tex`:
* Section 3.2 (`subsec:transfer_learning_main`):
  - Joint model `(X, Y) ~ π_⋆, A ~ q(· | Y)`: `transferJointLaw`.
  - `eqn:pop_npls_problem`: `integral_sub_sq_eq_add_popTransferReg`, `popTransferReg_isMin_L2`.
  - `eqn:def_h_star`: `popTransferReg`, `setIntegral_popTransferReg_eq`.
  - `eqn:emp_npls_problem`: `empTransferReg_sub_sq_eq_add`, `empTransferReg_isMin_emp`.
  - `eqn:emp_npls_soln`: `empTransferReg`.
  - `thm:sample_complexity_npls`: `transferRegression_L2_rate`.
  - `thm:classif`: `transferClassification_excessRisk_le`.
* Section 5.3 (`sec:pr_transfer`):
  - `eqn:classification_main` and `eqn:devbdclassif`:
    `measureReal_abs_empTransferReg_sub_popTransferReg_gt_le`,
    `one_sub_eight_exp_le_measureReal_abs_empTransferReg_sub_le`.

## Formalization notes

None. (In `main.tex` lines 635–637, the inline classification error
notation `P[ℓ(X) ≠ Y]` is a typographical slip for `P[ℓ(X) ≠ A]`, as line 635 states explicitly
that the task is to predict the binary label `A ∈ {0, 1}` from `X`.)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Set
open scoped ENNReal NNReal

open ProbabilityTheory

namespace Papers.arxiv_2206_13472

variable {d : ℕ}
local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

private lemma sq_sub_le_of_abs_le {a b c d : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ d) :
    (a - b) ^ 2 ≤ (c + d) ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add ha hb)) 2

/-! ### 1. Joint Transfer Distribution and Population / Empirical Regression -/

section TransferRegression

/-- The joint distribution `ω` of `(X, Y, A)` on `ℝ^d × ℝ^d × ℝ` in which `(X, Y) ~ π_⋆`
(`popOptimalCoupling η μ ν`) and conditionally on `(X, Y)`, `A ~ q(· | Y)`. -/
noncomputable def transferJointLaw (η : ℝ) (μ ν : Measure ℝᵈ) (q : Kernel ℝᵈ ℝ) :
    Measure (ℝᵈ × ℝᵈ × ℝ) :=
  ((popOptimalCoupling η μ ν).compProd (q.comap Prod.snd measurable_snd)).map
    MeasurableEquiv.prodAssoc

/-- Defining equation for `ProbabilityTheory.EntropicOT.transferJointLaw`. -/
theorem transferJointLaw_def (η : ℝ) (μ ν : Measure ℝᵈ) (q : Kernel ℝᵈ ℝ) :
    transferJointLaw η μ ν q =
      ((popOptimalCoupling η μ ν).compProd (q.comap Prod.snd measurable_snd)).map
        MeasurableEquiv.prodAssoc := rfl

private lemma isProbabilityMeasure_popOptimalCoupling {η : ℝ} (hη : 0 < η) {μ ν : Measure ℝᵈ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) :
    IsProbabilityMeasure (popOptimalCoupling η μ ν) := by
  have hπ := popOptimalCoupling_isCoupling hη hμ hν
  refine ⟨?_⟩
  have h1 : (popOptimalCoupling η μ ν).map Prod.fst Set.univ = 1 := by
    rw [hπ.measurePreserving_fst.map_eq, measure_univ]
  simpa only [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] using h1

/-- Under bounded support and a Markov label kernel `q`, `transferJointLaw η μ ν q` is a
probability measure. -/
theorem isProbabilityMeasure_transferJointLaw {η : ℝ} (hη : 0 < η) {μ ν : Measure ℝᵈ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    (q : Kernel ℝᵈ ℝ) [IsMarkovKernel q] :
    IsProbabilityMeasure (transferJointLaw η μ ν q) := by
  have : IsProbabilityMeasure (popOptimalCoupling η μ ν) :=
    isProbabilityMeasure_popOptimalCoupling hη hμ hν
  rw [transferJointLaw_def]; infer_instance

/-- The `(X, Y)`-marginal of `transferJointLaw η μ ν q` is `popOptimalCoupling η μ ν`. -/
theorem transferJointLaw_map_xy {η : ℝ} (hη : 0 < η) {μ ν : Measure ℝᵈ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    (q : Kernel ℝᵈ ℝ) [IsMarkovKernel q] :
    (transferJointLaw η μ ν q).map (fun z ↦ (z.1, z.2.1)) = popOptimalCoupling η μ ν := by
  have : IsProbabilityMeasure (popOptimalCoupling η μ ν) :=
    isProbabilityMeasure_popOptimalCoupling hη hμ hν
  have hxy : Measurable (fun z : ℝᵈ × ℝᵈ × ℝ ↦ (z.1, z.2.1)) := by fun_prop
  rw [transferJointLaw_def, Measure.map_map hxy MeasurableEquiv.prodAssoc.measurable]
  exact Measure.fst_compProd (popOptimalCoupling η μ ν) (q.comap Prod.snd measurable_snd)

/-- The `X`-marginal of `transferJointLaw η μ ν q` is `μ`. -/
theorem transferJointLaw_map_fst {η : ℝ} (hη : 0 < η) {μ ν : Measure ℝᵈ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    (q : Kernel ℝᵈ ℝ) [IsMarkovKernel q] :
    (transferJointLaw η μ ν q).map Prod.fst = μ := by
  have hxy : Measurable (fun z : ℝᵈ × ℝᵈ × ℝ ↦ (z.1, z.2.1)) := by fun_prop
  have hcomp : Prod.fst ∘ (fun z : ℝᵈ × ℝᵈ × ℝ ↦ (z.1, z.2.1)) = Prod.fst := rfl
  rw [← hcomp, ← Measure.map_map measurable_fst hxy, transferJointLaw_map_xy hη hμ hν q]
  exact (popOptimalCoupling_isCoupling hη hμ hν).measurePreserving_fst.map_eq

/-- The `(Y, A)`-marginal of `transferJointLaw η μ ν q` is `ν.compProd q`. -/
theorem transferJointLaw_map_snd {η : ℝ} (hη : 0 < η) {μ ν : Measure ℝᵈ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    (q : Kernel ℝᵈ ℝ) [IsMarkovKernel q] :
    (transferJointLaw η μ ν q).map Prod.snd = ν.compProd q := by
  have : IsProbabilityMeasure (popOptimalCoupling η μ ν) :=
    isProbabilityMeasure_popOptimalCoupling hη hμ hν
  ext s hs
  rw [transferJointLaw_def, Measure.map_map measurable_snd MeasurableEquiv.prodAssoc.measurable,
    Measure.map_apply (measurable_snd.comp MeasurableEquiv.prodAssoc.measurable) hs,
    Measure.compProd_apply
      (hs.preimage (measurable_snd.comp MeasurableEquiv.prodAssoc.measurable)),
    Measure.compProd_apply hs]
  simp only [Kernel.comap_apply]
  have hm : Measurable (fun y : ℝᵈ ↦ q y (Prod.mk y ⁻¹' s)) :=
    Kernel.measurable_kernel_prodMk_left (κ := q) hs
  have hpre : ∀ p : ℝᵈ × ℝᵈ,
      Prod.mk p ⁻¹' ((Prod.snd ∘ MeasurableEquiv.prodAssoc) ⁻¹' s) = Prod.mk p.2 ⁻¹' s :=
    fun _ ↦ rfl
  simp_rw [hpre]
  rw [← lintegral_map hm measurable_snd,
    (popOptimalCoupling_isCoupling hη hμ hν).measurePreserving_snd.map_eq]

/-- Density representation of `transferJointLaw η μ ν q` with respect to the product of `μ` and the
`(Y, A)`-marginal: `dω(x, y, a) = p_⋆(x, y) dμ(x) dω_{Y, A}(y, a)`. -/
theorem transferJointLaw_eq_withDensity {η : ℝ} (hη : 0 < η) {μ ν : Measure ℝᵈ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    (q : Kernel ℝᵈ ℝ) [IsMarkovKernel q] :
    transferJointLaw η μ ν q =
      (μ.prod ((transferJointLaw η μ ν q).map Prod.snd)).withDensity
        fun z ↦ ENNReal.ofReal (popDensity η μ ν z.1 z.2.1) := by
  have : IsProbabilityMeasure (popOptimalCoupling η μ ν) :=
    isProbabilityMeasure_popOptimalCoupling hη hμ hν
  rw [transferJointLaw_map_snd hη hμ hν q]
  ext s hs
  rw [transferJointLaw_def, Measure.map_apply MeasurableEquiv.prodAssoc.measurable hs,
    Measure.compProd_apply (hs.preimage MeasurableEquiv.prodAssoc.measurable),
    popOptimalCoupling_eq_withDensity hη hμ hν, withDensity_apply _ hs]
  have hq_meas : Measurable (fun p : ℝᵈ × ℝᵈ ↦
      (q.comap Prod.snd measurable_snd) p (Prod.mk p ⁻¹' (MeasurableEquiv.prodAssoc ⁻¹' s))) :=
    Kernel.measurable_kernel_prodMk_left (hs.preimage MeasurableEquiv.prodAssoc.measurable)
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_popDensity η μ ν).ennreal_ofReal hq_meas]
  have hind_meas : Measurable (fun z : ℝᵈ × ℝᵈ × ℝ ↦
      s.indicator (fun w ↦ ENNReal.ofReal (popDensity η μ ν w.1 w.2.1)) z) :=
    ((measurable_popDensity η μ ν).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).ennreal_ofReal.indicator hs
  have hmul_meas : Measurable (fun p : ℝᵈ × ℝᵈ ↦ ENNReal.ofReal (popDensity η μ ν p.1 p.2) *
      (q.comap Prod.snd measurable_snd) p (Prod.mk p ⁻¹' (MeasurableEquiv.prodAssoc ⁻¹' s))) :=
    (measurable_popDensity η μ ν).ennreal_ofReal.mul hq_meas
  rw [← lintegral_indicator hs, lintegral_prod _ hind_meas.aemeasurable]
  change ∫⁻ p, ENNReal.ofReal (popDensity η μ ν p.1 p.2) *
      (q.comap Prod.snd measurable_snd) p (Prod.mk p ⁻¹' (MeasurableEquiv.prodAssoc ⁻¹' s))
      ∂(μ.prod ν) = _
  rw [lintegral_prod _ hmul_meas.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  have hx_meas : Measurable (fun ya : ℝᵈ × ℝ ↦
      s.indicator (fun w ↦ ENNReal.ofReal (popDensity η μ ν w.1 w.2.1)) (x, ya)) :=
    hind_meas.comp (measurable_const.prodMk measurable_id)
  rw [Measure.lintegral_compProd hx_meas]
  refine lintegral_congr fun y ↦ ?_
  have hset : MeasurableSet {a : ℝ | (x, y, a) ∈ s} :=
    hs.preimage (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have h1 : ∫⁻ a, s.indicator (fun w ↦ ENNReal.ofReal (popDensity η μ ν w.1 w.2.1)) (x, y, a)
      ∂(q y) = ∫⁻ a, {a : ℝ | (x, y, a) ∈ s}.indicator
        (fun _ ↦ ENNReal.ofReal (popDensity η μ ν x y)) a ∂(q y) :=
    lintegral_congr fun a ↦ by by_cases ha : (x, y, a) ∈ s <;> simp [ha]
  rw [h1, lintegral_indicator hset, setLIntegral_const, Kernel.comap_apply]; rfl

/-- The population entropic transfer regression function
`h_⋆(x) = E_ω[A * p_⋆(x, Y)]` (`eqn:def_h_star`). -/
noncomputable def popTransferReg (η : ℝ) (μ ν : Measure ℝᵈ)
    (ω : Measure (ℝᵈ × ℝᵈ × ℝ)) (x : ℝᵈ) : ℝ :=
  ∫ z, z.2.2 * popDensity η μ ν x z.2.1 ∂ω

/-- Defining equation for `ProbabilityTheory.EntropicOT.popTransferReg`. -/
theorem popTransferReg_def (η : ℝ) (μ ν : Measure ℝᵈ)
    (ω : Measure (ℝᵈ × ℝᵈ × ℝ)) (x : ℝᵈ) :
    popTransferReg η μ ν ω x = ∫ z, z.2.2 * popDensity η μ ν x z.2.1 ∂ω := rfl

/-- Measurability of `popTransferReg η μ ν ω`. -/
@[fun_prop]
theorem measurable_popTransferReg (η : ℝ) (μ ν : Measure ℝᵈ) [SFinite ν]
    (ω : Measure (ℝᵈ × ℝᵈ × ℝ)) [SFinite ω] :
    Measurable (popTransferReg η μ ν ω) := by
  have hm : Measurable (fun p : ℝᵈ × (ℝᵈ × ℝᵈ × ℝ) ↦
      p.2.2.2 * popDensity η μ ν p.1 p.2.2.1) :=
    (measurable_snd.comp (measurable_snd.comp measurable_snd)).mul
      ((measurable_popDensity η μ ν).comp
        (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private lemma ae_abs_snd_le_one_of_map {ω : Measure (ℝᵈ × ℝᵈ × ℝ)}
    (hA : ∀ᵐ z ∂ω, |z.2.2| ≤ 1) : ∀ᵐ ya ∂(ω.map Prod.snd), |ya.2| ≤ 1 :=
  (ae_map_iff measurable_snd.aemeasurable
    (measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const)).mpr hA

private lemma measurePreserving_ω_y {η : ℝ} (hη : 0 < η) {μ ν : Measure ℝᵈ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {ω : Measure (ℝᵈ × ℝᵈ × ℝ)}
    (hω_xy : ω.map (fun z ↦ (z.1, z.2.1)) = popOptimalCoupling η μ ν) :
    MeasurePreserving (fun z : ℝᵈ × ℝᵈ × ℝ ↦ z.2.1) ω ν := by
  have hxy : Measurable (fun z : ℝᵈ × ℝᵈ × ℝ ↦ (z.1, z.2.1)) := by fun_prop
  refine ⟨by fun_prop, ?_⟩
  have hcomp : (fun z : ℝᵈ × ℝᵈ × ℝ ↦ z.2.1) = Prod.snd ∘ (fun z ↦ (z.1, z.2.1)) := rfl
  rw [hcomp, ← Measure.map_map measurable_snd hxy, hω_xy]
  exact (popOptimalCoupling_isCoupling hη hμ hν).measurePreserving_snd.map_eq

/-- Uniform bound `|popTransferReg η μ ν ω x| ≤ 1` for every `x ∈ ℝ^d` when `|A| ≤ 1` `ω`-a.e. -/
theorem abs_popTransferReg_le_one {η : ℝ} (hη : 0 < η) {μ ν : Measure ℝᵈ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {ω : Measure (ℝᵈ × ℝᵈ × ℝ)}
    (hω_xy : ω.map (fun z ↦ (z.1, z.2.1)) = popOptimalCoupling η μ ν)
    (hA : ∀ᵐ z ∂ω, |z.2.2| ≤ 1) (x : ℝᵈ) :
    |popTransferReg η μ ν ω x| ≤ 1 := by
  have hmp := measurePreserving_ω_y hη hμ hν hω_xy
  have hint_p : Integrable (fun z : ℝᵈ × ℝᵈ × ℝ ↦ popDensity η μ ν x z.2.1) ω :=
    hmp.integrable_comp_of_integrable
      (integrable_of_integral_eq_one (popDensity_row_integral_eq_one hη μ ν x))
  have hm_y : Measurable (fun y : ℝᵈ ↦ popDensity η μ ν x y) :=
    (measurable_popDensity η μ ν).comp (measurable_const.prodMk measurable_id)
  have hdom : ∀ᵐ z ∂ω, ‖z.2.2 * popDensity η μ ν x z.2.1‖ ≤ popDensity η μ ν x z.2.1 :=
    hA.mono fun z hz ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (popDensity_nonneg η μ ν x z.2.1)]
      exact mul_le_of_le_one_left (popDensity_nonneg η μ ν x z.2.1) hz
  have hint_ap := hint_p.mono' ((measurable_snd.comp measurable_snd).mul
    (hm_y.comp hmp.measurable)).aestronglyMeasurable hdom
  have h1 : ∫ z, popDensity η μ ν x z.2.1 ∂ω = 1 := by
    rw [← integral_map hmp.measurable.aemeasurable hm_y.aestronglyMeasurable, hmp.map_eq,
      popDensity_row_integral_eq_one hη μ ν x]
  rw [popTransferReg_def, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hint_ap.norm hint_p hdom).trans_eq h1)

/-- Orthogonality of the population transfer regression residual under `transferJointLaw η μ ν q`:
`∫ x, φ x * popTransferReg η μ ν ω x ∂μ = ∫ z, φ z.1 * z.2.2 ∂ω` for every `φ ∈ L¹(μ)`. -/
theorem integral_mul_popTransferReg {η : ℝ} (hη : 0 < η) {μ ν : Measure ℝᵈ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {q : Kernel ℝᵈ ℝ} [IsMarkovKernel q]
    (hA : ∀ᵐ z ∂transferJointLaw η μ ν q, |z.2.2| ≤ 1)
    {φ : ℝᵈ → ℝ} (hφ : Integrable φ μ) :
    ∫ x, φ x * popTransferReg η μ ν (transferJointLaw η μ ν q) x ∂μ =
      ∫ z, φ z.1 * z.2.2 ∂transferJointLaw η μ ν q := by
  let ω := transferJointLaw η μ ν q
  have : IsProbabilityMeasure ω := isProbabilityMeasure_transferJointLaw hη hμ hν q
  let ωYA := ω.map Prod.snd
  have hp_meas : Measurable (fun z : ℝᵈ × ℝᵈ × ℝ ↦ popDensity η μ ν z.1 z.2.1) :=
    (measurable_popDensity η μ ν).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hint_prod : Integrable
      (fun z : ℝᵈ × ℝᵈ × ℝ ↦ popDensity η μ ν z.1 z.2.1 * (φ z.1 * z.2.2)) (μ.prod ωYA) := by
    refine ((hφ.norm.comp_fst ωYA).const_mul (Real.exp (5 * η))).mono'
      (hp_meas.aestronglyMeasurable.mul
        ((hφ.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).mul
          (measurable_snd.comp measurable_snd).aestronglyMeasurable)) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ,
      Measure.quasiMeasurePreserving_snd.ae (ae_abs_snd_le_one_of_map hA)] with z hx ha
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (popDensity_nonneg η μ ν z.1 z.2.1)]
    calc popDensity η μ ν z.1 z.2.1 * (|φ z.1| * |z.2.2|)
        ≤ Real.exp (5 * η) * |φ z.1| :=
          mul_le_mul (popDensity_le_exp_five_eta hη hμ hν hx)
            (mul_le_of_le_one_right (abs_nonneg _) ha) (by positivity) (Real.exp_pos _).le
      _ = Real.exp (5 * η) * ‖φ z.1‖ := by rw [Real.norm_eq_abs]
  conv_rhs => rw [transferJointLaw_eq_withDensity hη hμ hν q]
  rw [integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (popDensity_nonneg _ _ _ _ _), smul_eq_mul]
  rw [integral_prod _ hint_prod]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  have hrew : (fun ya : ℝᵈ × ℝ ↦ popDensity η μ ν x ya.1 * (φ x * ya.2)) =
      fun ya ↦ φ x * (ya.2 * popDensity η μ ν x ya.1) := funext fun _ ↦ by ring
  rw [hrew, integral_const_mul, popTransferReg_def]
  have hm : Measurable (fun ya : ℝᵈ × ℝ ↦ ya.2 * popDensity η μ ν x ya.1) :=
    measurable_snd.mul ((measurable_popDensity η μ ν).comp
      (measurable_const.prodMk measurable_fst))
  exact congrArg (φ x * ·) (integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable).symm

/-- Conditional expectation identity (`eqn:def_h_star`): for every measurable set `s ⊆ ℝ^d`,
`∫ p in s ×ˢ univ, p.2 ∂ωXA = ∫ x in s, popTransferReg η μ ν ω x ∂μ`. -/
theorem setIntegral_popTransferReg_eq {η : ℝ} (hη : 0 < η) {μ ν : Measure ℝᵈ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {q : Kernel ℝᵈ ℝ} [IsMarkovKernel q]
    (hA : ∀ᵐ z ∂transferJointLaw η μ ν q, |z.2.2| ≤ 1)
    {s : Set ℝᵈ} (hs : MeasurableSet s) :
    ∫ p in s ×ˢ Set.univ, p.2 ∂((transferJointLaw η μ ν q).map fun z ↦ (z.1, z.2.2)) =
      ∫ x in s, popTransferReg η μ ν (transferJointLaw η μ ν q) x ∂μ := by
  let ω := transferJointLaw η μ ν q
  have horth := integral_mul_popTransferReg hη hμ hν hA ((integrable_const (1 : ℝ)).indicator hs)
  have hlhs : ∫ x, s.indicator (fun _ ↦ (1 : ℝ)) x * popTransferReg η μ ν ω x ∂μ =
      ∫ x in s, popTransferReg η μ ν ω x ∂μ := by
    rw [← integral_indicator hs]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by by_cases hx : x ∈ s <;> simp [hx])
  have hrhs : ∫ z, s.indicator (fun _ ↦ (1 : ℝ)) z.1 * z.2.2 ∂ω =
      ∫ p in s ×ˢ Set.univ, p.2 ∂(ω.map fun z ↦ (z.1, z.2.2)) := by
    have hmap : Measurable (fun z : ℝᵈ × ℝᵈ × ℝ ↦ (z.1, z.2.2)) := by fun_prop
    rw [← integral_indicator (hs.prod MeasurableSet.univ),
      integral_map hmap.aemeasurable
        (measurable_snd.indicator (hs.prod MeasurableSet.univ)).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by by_cases hx : z.1 ∈ s <;> simp [hx])
  exact hrhs.symm.trans (horth.symm.trans hlhs)

/-- Pythagorean decomposition for population transfer regression (`eqn:pop_npls_problem`):
`E_ω[(h(X) - A)^2] = E_μ[(h(X) - h_⋆(X))^2] + E_ω[(h_⋆(X) - A)^2]` for every `h ∈ L²(μ)`. -/
theorem integral_sub_sq_eq_add_popTransferReg {η : ℝ} (hη : 0 < η) {μ ν : Measure ℝᵈ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {q : Kernel ℝᵈ ℝ} [IsMarkovKernel q]
    (hA : ∀ᵐ z ∂transferJointLaw η μ ν q, |z.2.2| ≤ 1)
    {h : ℝᵈ → ℝ} (hh : MemLp h 2 μ) :
    ∫ z, (h z.1 - z.2.2) ^ 2 ∂transferJointLaw η μ ν q =
      ∫ x, (h x - popTransferReg η μ ν (transferJointLaw η μ ν q) x) ^ 2 ∂μ +
        ∫ z, (popTransferReg η μ ν (transferJointLaw η μ ν q) z.1 - z.2.2) ^ 2
          ∂transferJointLaw η μ ν q := by
  let ω := transferJointLaw η μ ν q
  have : IsProbabilityMeasure ω := isProbabilityMeasure_transferJointLaw hη hμ hν q
  have hmp_x : MeasurePreserving (fun z : ℝᵈ × ℝᵈ × ℝ ↦ z.1) ω μ :=
    ⟨measurable_fst, transferJointLaw_map_fst hη hμ hν q⟩
  let hs := popTransferReg η μ ν ω
  have hsm : Measurable hs := measurable_popTransferReg η μ ν ω
  have hs_bd : ∀ x, |hs x| ≤ 1 :=
    abs_popTransferReg_le_one hη hμ hν (transferJointLaw_map_xy hη hμ hν q) hA
  have hdiff_lp : MemLp (fun x ↦ h x - hs x) 2 μ :=
    hh.sub (MemLp.of_bound hsm.aestronglyMeasurable 1 (ae_of_all _ hs_bd))
  have hdiff_sq : Integrable (fun x ↦ (h x - hs x) ^ 2) μ :=
    ((memLp_two_iff_integrable_sq_norm hdiff_lp.aestronglyMeasurable).1 hdiff_lp).congr
      (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hdiff_int : Integrable (fun x ↦ h x - hs x) μ := hdiff_lp.integrable one_le_two
  have h1_int : Integrable (fun z : ℝᵈ × ℝᵈ × ℝ ↦ (h z.1 - hs z.1) ^ 2) ω :=
    hmp_x.integrable_comp_of_integrable hdiff_sq
  have h2_int : Integrable (fun z : ℝᵈ × ℝᵈ × ℝ ↦ (hs z.1 - z.2.2) ^ 2) ω :=
    Integrable.of_bound (((hsm.comp measurable_fst).sub
      (measurable_snd.comp measurable_snd)).pow_const 2).aestronglyMeasurable 4 <|
      hA.mono fun z hz ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (sq_sub_le_of_abs_le (hs_bd z.1) hz).trans (by norm_num)
  have hmul_int {g : ℝᵈ × ℝᵈ × ℝ → ℝ} (hgm : Measurable g) (hgb : ∀ᵐ z ∂ω, |g z| ≤ 1) :
      Integrable (fun z : ℝᵈ × ℝᵈ × ℝ ↦ (h z.1 - hs z.1) * g z) ω :=
    (hmp_x.integrable_comp_of_integrable hdiff_int.norm).mono'
      ((hdiff_int.aestronglyMeasurable.comp_quasiMeasurePreserving
        hmp_x.quasiMeasurePreserving).mul hgm.aestronglyMeasurable)
      (hgb.mono fun z hz ↦ by
        dsimp only [Function.comp_apply]; rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) hz)
  have hch : Integrable (fun z : ℝᵈ × ℝᵈ × ℝ ↦ (h z.1 - hs z.1) * hs z.1) ω :=
    hmul_int (hsm.comp measurable_fst) (ae_of_all _ fun z ↦ hs_bd z.1)
  have hca : Integrable (fun z : ℝᵈ × ℝᵈ × ℝ ↦ (h z.1 - hs z.1) * z.2.2) ω :=
    hmul_int (measurable_snd.comp measurable_snd) hA
  have hc_int : Integrable (fun z : ℝᵈ × ℝᵈ × ℝ ↦ 2 * ((h z.1 - hs z.1) * (hs z.1 - z.2.2))) ω :=
    ((hch.sub hca).const_mul 2).congr (ae_of_all _ fun _ ↦ by dsimp only [Pi.sub_apply]; ring)
  have hc0 : ∫ z, 2 * ((h z.1 - hs z.1) * (hs z.1 - z.2.2)) ∂ω = 0 := by
    have hmap_ch : ∫ z, (h z.1 - hs z.1) * hs z.1 ∂ω = ∫ x, (h x - hs x) * hs x ∂μ := by
      have hm : AEStronglyMeasurable (fun x ↦ (h x - hs x) * hs x) (ω.map Prod.fst) :=
        hmp_x.map_eq.symm ▸ (hdiff_int.aestronglyMeasurable.mul hsm.aestronglyMeasurable)
      rw [← hmp_x.map_eq, integral_map hmp_x.measurable.aemeasurable hm]
    have hrew : (fun z : ℝᵈ × ℝᵈ × ℝ ↦ 2 * ((h z.1 - hs z.1) * (hs z.1 - z.2.2))) =
        fun z ↦ 2 * ((h z.1 - hs z.1) * hs z.1 - (h z.1 - hs z.1) * z.2.2) :=
      funext fun _ ↦ by ring
    rw [hrew, integral_const_mul, integral_sub hch hca, hmap_ch,
      integral_mul_popTransferReg hη hμ hν hA hdiff_int, sub_self, mul_zero]
  have hmap_sq : ∫ z, (h z.1 - hs z.1) ^ 2 ∂ω = ∫ x, (h x - hs x) ^ 2 ∂μ := by
    have hm : AEStronglyMeasurable (fun x ↦ (h x - hs x) ^ 2) (ω.map Prod.fst) :=
      hmp_x.map_eq.symm ▸ hdiff_sq.aestronglyMeasurable
    rw [← hmp_x.map_eq, integral_map hmp_x.measurable.aemeasurable hm]
  have h1c_int : Integrable (fun z : ℝᵈ × ℝᵈ × ℝ ↦
      (h z.1 - hs z.1) ^ 2 + 2 * ((h z.1 - hs z.1) * (hs z.1 - z.2.2))) ω := h1_int.add hc_int
  have hsq : (fun z : ℝᵈ × ℝᵈ × ℝ ↦ (h z.1 - z.2.2) ^ 2) =
      fun z ↦ ((h z.1 - hs z.1) ^ 2 + 2 * ((h z.1 - hs z.1) * (hs z.1 - z.2.2))) +
        (hs z.1 - z.2.2) ^ 2 := funext fun _ ↦ by ring
  change ∫ z, (h z.1 - z.2.2) ^ 2 ∂ω =
    ∫ x, (h x - hs x) ^ 2 ∂μ + ∫ z, (hs z.1 - z.2.2) ^ 2 ∂ω
  rw [hsq, integral_add h1c_int h2_int, integral_add h1_int hc_int, hc0, add_zero, hmap_sq]

/-- **Equation (17) (`eqn:pop_npls_problem`)**: `popTransferReg` minimizes
`E_ω[(h(X) - A)^2]` over all `h ∈ L²(μ)`. -/
theorem popTransferReg_isMin_L2 {η : ℝ} (hη : 0 < η) {μ ν : Measure ℝᵈ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {q : Kernel ℝᵈ ℝ} [IsMarkovKernel q]
    (hA : ∀ᵐ z ∂transferJointLaw η μ ν q, |z.2.2| ≤ 1)
    {h : ℝᵈ → ℝ} (hh : MemLp h 2 μ) :
    ∫ z, (popTransferReg η μ ν (transferJointLaw η μ ν q) z.1 - z.2.2) ^ 2
        ∂transferJointLaw η μ ν q ≤
      ∫ z, (h z.1 - z.2.2) ^ 2 ∂transferJointLaw η μ ν q := by
  rw [integral_sub_sq_eq_add_popTransferReg hη hμ hν hA hh]
  exact le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _)

/-- The empirical entropic transfer regression estimator
`h_n(u) = n⁻¹ ∑ j, a_j p_n(u, y_j)` (`eqn:emp_npls_soln`). -/
noncomputable def empTransferReg {n : ℕ} (η : ℝ) (x y : Fin n → ℝᵈ)
    (a : Fin n → ℝ) (u : ℝᵈ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j : Fin n, a j * empDensity η x y u (y j)

/-- Defining equation for `ProbabilityTheory.EntropicOT.empTransferReg`. -/
theorem empTransferReg_def {n : ℕ} (η : ℝ) (x y : Fin n → ℝᵈ)
    (a : Fin n → ℝ) (u : ℝᵈ) :
    empTransferReg η x y a u = (n : ℝ)⁻¹ * ∑ j : Fin n, a j * empDensity η x y u (y j) := rfl

/-- Joint measurability of `empTransferReg` in `((x, ya), u)`. -/
@[fun_prop]
theorem measurable_empTransferReg {n : ℕ} (η : ℝ) :
    Measurable (fun p : ((Fin n → ℝᵈ) × (Fin n → ℝᵈ × ℝ)) × ℝᵈ ↦
      empTransferReg η p.1.1 (fun j ↦ (p.1.2 j).1) (fun j ↦ (p.1.2 j).2) p.2) := by
  simp_rw [empTransferReg_def]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
  have hy : Measurable (fun p : ((Fin n → ℝᵈ) × (Fin n → ℝᵈ × ℝ)) × ℝᵈ ↦
      fun k : Fin n ↦ (p.1.2 k).1) :=
    Measurable.of_eval fun k ↦ measurable_fst.comp
      ((measurable_pi_apply k).comp (measurable_snd.comp measurable_fst))
  exact (by fun_prop : Measurable fun p : ((Fin n → ℝᵈ) × (Fin n → ℝᵈ × ℝ)) × ℝᵈ ↦ (p.1.2 j).2).mul
    ((measurable_empDensity (d := d) (n := n) η).comp
      (((measurable_fst.comp measurable_fst).prodMk hy).prodMk
        (measurable_snd.prodMk (by fun_prop))))

/-- Exact Pythagorean decomposition for the empirical weighted least-squares objective
(`eqn:emp_npls_problem`). -/
theorem empTransferReg_sub_sq_eq_add {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    (x y : Fin n → ℝᵈ) (a : Fin n → ℝ) (h : ℝᵈ → ℝ) :
    (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        empDensity η x y (x i) (y j) * (h (x i) - a j) ^ 2 =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (h (x i) - empTransferReg η x y a (x i)) ^ 2 +
        (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
          empDensity η x y (x i) (y j) * (empTransferReg η x y a (x i) - a j) ^ 2 := by
  let hnF := empTransferReg η x y a
  have hrow_eq (i : Fin n) :
      (n : ℝ)⁻¹ * ∑ j : Fin n, empDensity η x y (x i) (y j) * (h (x i) - a j) ^ 2 =
        (h (x i) - hnF (x i)) ^ 2 +
          (n : ℝ)⁻¹ * ∑ j : Fin n, empDensity η x y (x i) (y j) * (hnF (x i) - a j) ^ 2 := by
    have hexp (j : Fin n) : empDensity η x y (x i) (y j) * (h (x i) - a j) ^ 2 =
        empDensity η x y (x i) (y j) * (h (x i) - hnF (x i)) ^ 2 + 2 * (h (x i) - hnF (x i)) *
          (empDensity η x y (x i) (y j) * hnF (x i) - a j * empDensity η x y (x i) (y j)) +
          empDensity η x y (x i) (y j) * (hnF (x i) - a j) ^ 2 := by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, ← Finset.sum_mul]
    have h1 := empDensity_row_avg_eq_one hn hη x y (x i)
    have hcross : (n : ℝ)⁻¹ * ((∑ j, empDensity η x y (x i) (y j)) * hnF (x i) -
        ∑ j, a j * empDensity η x y (x i) (y j)) = 0 := by
      rw [mul_sub, ← mul_assoc, h1, one_mul]; exact sub_self _
    have hlin : (n : ℝ)⁻¹ * ((∑ j, empDensity η x y (x i) (y j)) * (h (x i) - hnF (x i)) ^ 2 +
          2 * (h (x i) - hnF (x i)) * ((∑ j, empDensity η x y (x i) (y j)) * hnF (x i) -
            ∑ j, a j * empDensity η x y (x i) (y j)) +
          ∑ j, empDensity η x y (x i) (y j) * (hnF (x i) - a j) ^ 2) =
        ((n : ℝ)⁻¹ * ∑ j, empDensity η x y (x i) (y j)) * (h (x i) - hnF (x i)) ^ 2 +
          2 * (h (x i) - hnF (x i)) * ((n : ℝ)⁻¹ * ((∑ j, empDensity η x y (x i) (y j)) *
            hnF (x i) - ∑ j, a j * empDensity η x y (x i) (y j))) +
          (n : ℝ)⁻¹ * ∑ j, empDensity η x y (x i) (y j) * (hnF (x i) - a j) ^ 2 := by ring
    rw [hlin, h1, one_mul, hcross, mul_zero, add_zero]
  rw [sq, mul_assoc, Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ hrow_eq i,
    Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, ← mul_assoc, ← sq]

/-- **Equation (21) (`eqn:emp_npls_problem`)**: `empTransferReg η x y a` minimizes the empirical
weighted least-squares objective over all `h : ℝ^d → ℝ`. -/
theorem empTransferReg_isMin_emp {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    (x y : Fin n → ℝᵈ) (a : Fin n → ℝ) (h : ℝᵈ → ℝ) :
    (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        empDensity η x y (x i) (y j) * (empTransferReg η x y a (x i) - a j) ^ 2 ≤
      (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        empDensity η x y (x i) (y j) * (h (x i) - a j) ^ 2 := by
  rw [empTransferReg_sub_sq_eq_add hn hη x y a h]
  exact le_add_of_nonneg_left (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

end TransferRegression

/-! ### 2. Shared Sample-Extraction, Deterministic, and Concentration Helpers -/

section Helpers

private lemma map_fst_YA {η : ℝ} (hη : 0 < η) {μ ν : Measure ℝᵈ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {ω : Measure (ℝᵈ × ℝᵈ × ℝ)}
    (hω_xy : ω.map (fun z ↦ (z.1, z.2.1)) = popOptimalCoupling η μ ν)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {YA : Ω → ℝᵈ × ℝ} (hYA_meas : Measurable YA) (hYA_map : P.map YA = ω.map Prod.snd) :
    P.map (fun ω₀ ↦ (YA ω₀).1) = ν := by
  have hcomp : (fun ω₀ ↦ (YA ω₀).1) = Prod.fst ∘ YA := rfl
  rw [hcomp, ← Measure.map_map measurable_fst hYA_meas, hYA_map,
    Measure.map_map measurable_fst measurable_snd]
  exact (measurePreserving_ω_y hη hμ hν hω_xy).map_eq

private lemma ae_empTransferReg_ball_label {n : ℕ} {η : ℝ} (hη : 0 < η) {μ ν : Measure ℝᵈ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {ω : Measure (ℝᵈ × ℝᵈ × ℝ)}
    (hω_xy : ω.map (fun z ↦ (z.1, z.2.1)) = popOptimalCoupling η μ ν)
    (hA : ∀ᵐ z ∂ω, |z.2.2| ≤ 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin n → Ω → ℝᵈ} {YA : Fin n → Ω → ℝᵈ × ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hYA_meas : ∀ j, Measurable (YA j))
    (hX_map : ∀ i, P.map (X i) = μ) (hYA_map : ∀ j, P.map (YA j) = ω.map Prod.snd) :
    ∀ᵐ ω₀ ∂P, (∀ i, ‖X i ω₀‖ ≤ 1 / 2) ∧ (∀ j, ‖(YA j ω₀).1‖ ≤ 1 / 2) ∧
      (∀ j, |(YA j ω₀).2| ≤ 1) :=
  (ae_all_iff.mpr fun i ↦
    (MeasurePreserving.mk (hX_meas i) (hX_map i)).quasiMeasurePreserving.ae hμ).and
    ((ae_all_iff.mpr fun j ↦ (MeasurePreserving.mk (measurable_fst.comp (hYA_meas j))
      (map_fst_YA hη hμ hν hω_xy (hYA_meas j) (hYA_map j))).quasiMeasurePreserving.ae hν).and
      (ae_all_iff.mpr fun j ↦ (MeasurePreserving.mk (hYA_meas j)
        (hYA_map j)).quasiMeasurePreserving.ae (ae_abs_snd_le_one_of_map hA)))

private lemma avg_sub_const_eq {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) (c : ℝ) :
    (n : ℝ)⁻¹ * ∑ j : Fin n, f j - c = (n : ℝ)⁻¹ * ∑ j : Fin n, (f j - c) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_sub]
  field_simp [hn0]

private lemma integrable_integral_of_ae_bound {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure E} [IsProbabilityMeasure μ]
    {f : Ω × E → ℝ} (hf : Measurable f) {C : ℝ}
    (hbd : ∀ᵐ ω₀ ∂P, ∀ᵐ x ∂μ, 0 ≤ f (ω₀, x) ∧ f (ω₀, x) ≤ C) :
    Integrable (fun ω₀ ↦ ∫ x, f (ω₀, x) ∂μ) P :=
  Integrable.of_bound hf.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable C <|
    hbd.mono fun ω₀ hω₀ ↦ by
      rw [Real.norm_of_nonneg (integral_nonneg_of_ae (hω₀.mono fun _ h ↦ h.1))]
      have hint : Integrable (fun x ↦ f (ω₀, x)) μ := Integrable.of_bound
        (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable C
        (hω₀.mono fun _ h ↦ by rw [Real.norm_of_nonneg h.1]; exact h.2)
      exact (integral_mono_ae hint (integrable_const C) (hω₀.mono fun _ h ↦ h.2)).trans_eq
        (by simp)

private lemma popStarCentered_props {η : ℝ} (hη : 0 < η) {μ ν : Measure ℝᵈ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {ω : Measure (ℝᵈ × ℝᵈ × ℝ)} [IsProbabilityMeasure ω]
    (hω_xy : ω.map (fun z ↦ (z.1, z.2.1)) = popOptimalCoupling η μ ν)
    (hA : ∀ᵐ z ∂ω, |z.2.2| ≤ 1) {x : ℝᵈ} (hx : ‖x‖ ≤ 1 / 2) :
    Measurable (fun ya : ℝᵈ × ℝ ↦ ya.2 * popDensity η μ ν x ya.1 - popTransferReg η μ ν ω x) ∧
    (∀ᵐ ya ∂(ω.map Prod.snd),
      |ya.2 * popDensity η μ ν x ya.1 - popTransferReg η μ ν ω x| ≤ 1 + Real.exp (5 * η)) ∧
    ∫ ya, (ya.2 * popDensity η μ ν x ya.1 - popTransferReg η μ ν ω x) ∂(ω.map Prod.snd) = 0 := by
  have hA_ya := ae_abs_snd_le_one_of_map hA
  have hm1 : Measurable (fun ya : ℝᵈ × ℝ ↦ ya.2 * popDensity η μ ν x ya.1) :=
    measurable_snd.mul ((measurable_popDensity η μ ν).comp
      (measurable_const.prodMk measurable_fst))
  have h1_ae : ∀ᵐ ya ∂(ω.map Prod.snd), |ya.2 * popDensity η μ ν x ya.1| ≤ Real.exp (5 * η) :=
    hA_ya.mono fun ya hya ↦ by
      rw [abs_mul, abs_of_nonneg (popDensity_nonneg η μ ν x ya.1)]
      exact (mul_le_of_le_one_left (popDensity_nonneg _ _ _ _ _) hya).trans
        (popDensity_le_exp_five_eta hη hμ hν hx)
  refine ⟨hm1.sub measurable_const,
    h1_ae.mono fun ya h1 ↦ (abs_sub _ _).trans
      (by linarith [abs_popTransferReg_le_one hη hμ hν hω_xy hA x]), ?_⟩
  have hint1 : Integrable (fun ya : ℝᵈ × ℝ ↦ ya.2 * popDensity η μ ν x ya.1) (ω.map Prod.snd) :=
    Integrable.of_bound hm1.aestronglyMeasurable (Real.exp (5 * η))
      (h1_ae.mono fun _ h ↦ by rwa [Real.norm_eq_abs])
  rw [integral_sub hint1 (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
    one_mul, integral_map measurable_snd.aemeasurable hm1.aestronglyMeasurable,
    ← popTransferReg_def, sub_self]

private lemma integrable_empPotVecG_sub_barGStar_sq {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ}
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Fin n → Ω → ℝᵈ} (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ j, Measurable (Y j))
    (hX_map : ∀ i, P.map (X i) = μ) (hY_map : ∀ j, P.map (Y j) = ν) :
    Integrable (fun ω₀ ↦ (n : ℝ)⁻¹ * ∑ j : Fin n,
      (empPotVecG η (fun i ↦ X i ω₀) (fun j ↦ Y j ω₀) j -
        barGStar η μ ν (fun j ↦ Y j ω₀) (Y j ω₀)) ^ 2) P := by
  have hXY_m : Measurable (fun ω₀ ↦ (fun i ↦ X i ω₀, fun j ↦ Y j ω₀)) :=
    (Measurable.of_eval hX_meas).prodMk (Measurable.of_eval hY_meas)
  have hG_meas : Measurable (fun ω₀ ↦ (n : ℝ)⁻¹ * ∑ j : Fin n,
      (empPotVecG η (fun i ↦ X i ω₀) (fun j ↦ Y j ω₀) j -
        barGStar η μ ν (fun j ↦ Y j ω₀) (Y j ω₀)) ^ 2) :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
      ((((measurable_pi_apply j).comp (measurable_empPotVecG η)).comp hXY_m).sub
        ((measurable_barGStar η μ ν).comp
          ((Measurable.of_eval hY_meas).prodMk (hY_meas j)))).pow_const 2)
  have hX_ae : ∀ᵐ ω₀ ∂P, ∀ i, ‖X i ω₀‖ ≤ 1 / 2 := ae_all_iff.mpr fun i ↦
    (MeasurePreserving.mk (hX_meas i) (hX_map i)).quasiMeasurePreserving.ae hμ
  have hY_ae : ∀ᵐ ω₀ ∂P, ∀ j, ‖Y j ω₀‖ ≤ 1 / 2 := ae_all_iff.mpr fun j ↦
    (MeasurePreserving.mk (hY_meas j) (hY_map j)).quasiMeasurePreserving.ae hν
  refine Integrable.of_bound hG_meas.aestronglyMeasurable 9 ?_
  filter_upwards [hX_ae, hY_ae] with ω₀ hx hy
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  calc (n : ℝ)⁻¹ * ∑ j, (empPotVecG η (fun i ↦ X i ω₀) (fun j ↦ Y j ω₀) j -
          barGStar η μ ν (fun j ↦ Y j ω₀) (Y j ω₀)) ^ 2
      ≤ (n : ℝ)⁻¹ * ∑ _j : Fin n, (9 : ℝ) := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ ↦ (sq_sub_le_of_abs_le (abs_empPotVecG_le_one hn hη hx hy j)
          (abs_barGStar_le_two η μ ν (fun j ↦ Y j ω₀) (Y j ω₀))).trans (by norm_num))
        (by positivity)
    _ = 9 := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hn0]

private lemma abs_empTransferReg_le_one {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    (x y : Fin n → ℝᵈ) {a : Fin n → ℝ} (ha : ∀ j, |a j| ≤ 1) (u : ℝᵈ) :
    |empTransferReg η x y a u| ≤ 1 := by
  rw [empTransferReg_def, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
  calc (n : ℝ)⁻¹ * |∑ j, a j * empDensity η x y u (y j)|
      ≤ (n : ℝ)⁻¹ * ∑ j, |a j * empDensity η x y u (y j)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (n : ℝ)⁻¹ * ∑ j, empDensity η x y u (y j) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (empDensity_pos η x y u (y j)).le]
          exact mul_le_of_le_one_left (empDensity_pos η x y u (y j)).le (ha j)) (by positivity)
    _ = 1 := empDensity_row_avg_eq_one hn hη x y u

private lemma abs_empStar_avg_le {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η) {μ ν : Measure ℝᵈ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {y : Fin n → ℝᵈ} {a : Fin n → ℝ} (ha : ∀ j, |a j| ≤ 1) {u : ℝᵈ} (hu : ‖u‖ ≤ 1 / 2) :
    |(n : ℝ)⁻¹ * ∑ j, a j * popDensity η μ ν u (y j)| ≤ Real.exp (5 * η) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
  calc (n : ℝ)⁻¹ * |∑ j, a j * popDensity η μ ν u (y j)|
      ≤ (n : ℝ)⁻¹ * ∑ j, |a j * popDensity η μ ν u (y j)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (n : ℝ)⁻¹ * ∑ _j : Fin n, Real.exp (5 * η) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (popDensity_nonneg _ _ _ _ _)]
          exact (mul_le_of_le_one_left (popDensity_nonneg _ _ _ _ _) (ha j)).trans
            (popDensity_le_exp_five_eta hη hμ hν hu)) (by positivity)
    _ = Real.exp (5 * η) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hn0]

private lemma avg_sq_le_avg_sq {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) :
    ((n : ℝ)⁻¹ * ∑ j : Fin n, f j) ^ 2 ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, (f j) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f)
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by field_simp [hn0])

private lemma avg_empPotVecG_sub_barGStar_sq_le_grad {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {x y : Fin n → ℝᵈ} (hx : ∀ i, ‖x i‖ ≤ 1 / 2) (hy : ∀ j, ‖y j‖ ≤ 1 / 2) :
    (n : ℝ)⁻¹ * ∑ j : Fin n, (empPotVecG η x y j - barGStar η μ ν y (y j)) ^ 2 ≤
      (Real.exp (10 * η) / η ^ 2) * empDualGradNormSqStar η μ ν x y := by
  have hle : (n : ℝ)⁻¹ * ∑ j : Fin n, (empPotVecG η x y j - barGStar η μ ν y (y j)) ^ 2 ≤
      empPairNormSq (empPotVecF η x y - fun i ↦ barFStar η μ ν y (x i))
        (empPotVecG η x y - fun j ↦ barGStar η μ ν y (y j)) := by
    rw [empPairNormSq_def, empPairInner_def]; simp_rw [Pi.sub_apply, ← sq]
    exact le_add_of_nonneg_left (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  exact hle.trans (empPairNormSq_sub_bar_le hn hη hμ hν hx hy)

private lemma sq_empTransferReg_sub_popTransferReg_le {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    (ω : Measure (ℝᵈ × ℝᵈ × ℝ)) {x y : Fin n → ℝᵈ} {a : Fin n → ℝ}
    (hx : ∀ i, ‖x i‖ ≤ 1 / 2) (hy : ∀ j, ‖y j‖ ≤ 1 / 2) (ha : ∀ j, |a j| ≤ 1)
    {u : ℝᵈ} (hu : ‖u‖ ≤ 1 / 2) :
    (empTransferReg η x y a u - popTransferReg η μ ν ω u) ^ 2 ≤
      2 * ((n : ℝ)⁻¹ * ∑ j : Fin n, a j * popDensity η μ ν u (y j) -
        popTransferReg η μ ν ω u) ^ 2 +
      4 * η ^ 2 * Real.exp (8 * η) *
        ((empDualPotentialF η x y u - barFStar η μ ν y u) ^ 2 +
          (n : ℝ)⁻¹ * ∑ j : Fin n, (empPotVecG η x y j - barGStar η μ ν y (y j)) ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set d1 : ℝ := (n : ℝ)⁻¹ * ∑ j, a j * popDensity η μ ν u (y j) - popTransferReg η μ ν ω u
  set d2 : ℝ := (n : ℝ)⁻¹ * ∑ j, a j * (empDensity η x y u (y j) - popDensity η μ ν u (y j))
  have hsplit : empTransferReg η x y a u - popTransferReg η μ ν ω u = d1 + d2 := by
    dsimp only [d1, d2]; rw [empTransferReg_def]; simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  have hsq1 : (empTransferReg η x y a u - popTransferReg η μ ν ω u) ^ 2 ≤
      2 * d1 ^ 2 + 2 * d2 ^ 2 := by rw [hsplit]; nlinarith [sq_nonneg (d1 - d2)]
  have hcs := avg_sq_le_avg_sq hn
    (fun j ↦ a j * (empDensity η x y u (y j) - popDensity η μ ν u (y j)))
  have hexp8 : (Real.exp (4 * η)) ^ 2 = Real.exp (8 * η) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hsum_le : ∑ j : Fin n, (a j * (empDensity η x y u (y j) - popDensity η μ ν u (y j))) ^ 2 ≤
      ∑ j : Fin n, 2 * η ^ 2 * Real.exp (8 * η) *
        ((empDualPotentialF η x y u - barFStar η μ ν y u) ^ 2 +
          (empPotVecG η x y j - barGStar η μ ν y (y j)) ^ 2) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hAj : (a j) ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (ha j) 2).trans (by norm_num)
    have hlip := abs_popDensity_sub_empDensity_le hn hη hμ hν hx hy hu (hy j)
    rw [empDualPotentialG_apply_sample hn hη x y j] at hlip
    set df := |barFStar η μ ν y u - empDualPotentialF η x y u|
    set dg := |barGStar η μ ν y (y j) - empPotVecG η x y j|
    have hsq_p : (empDensity η x y u (y j) - popDensity η μ ν u (y j)) ^ 2 ≤
        (η * Real.exp (4 * η) * (df + dg)) ^ 2 := by
      rw [← sq_abs, abs_sub_comm]; exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
    have hquad : (η * Real.exp (4 * η) * (df + dg)) ^ 2 ≤
        2 * η ^ 2 * Real.exp (8 * η) *
          ((empDualPotentialF η x y u - barFStar η μ ν y u) ^ 2 +
            (empPotVecG η x y j - barGStar η μ ν y (y j)) ^ 2) := by
      rw [mul_pow, mul_pow, hexp8]
      have hF : df ^ 2 = (empDualPotentialF η x y u - barFStar η μ ν y u) ^ 2 := by
        dsimp only [df]; rw [sq_abs]; ring
      have hG : dg ^ 2 = (empPotVecG η x y j - barGStar η μ ν y (y j)) ^ 2 := by
        dsimp only [dg]; rw [sq_abs]; ring
      nlinarith [sq_nonneg (df - dg), mul_nonneg (sq_nonneg η) (Real.exp_pos (8 * η)).le]
    rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) hAj).trans (hsq_p.trans hquad)
  have hterm2 : 2 * d2 ^ 2 ≤ 4 * η ^ 2 * Real.exp (8 * η) *
      ((empDualPotentialF η x y u - barFStar η μ ν y u) ^ 2 +
        (n : ℝ)⁻¹ * ∑ j, (empPotVecG η x y j - barGStar η μ ν y (y j)) ^ 2) := by
    calc 2 * d2 ^ 2
        ≤ 2 * ((n : ℝ)⁻¹ * ∑ j, (a j * (empDensity η x y u (y j) -
            popDensity η μ ν u (y j))) ^ 2) := by gcongr
      _ ≤ 2 * ((n : ℝ)⁻¹ * ∑ j, 2 * η ^ 2 * Real.exp (8 * η) *
            ((empDualPotentialF η x y u - barFStar η μ ν y u) ^ 2 +
              (empPotVecG η x y j - barGStar η μ ν y (y j)) ^ 2)) := by gcongr
      _ = 4 * η ^ 2 * Real.exp (8 * η) * ((empDualPotentialF η x y u - barFStar η μ ν y u) ^ 2 +
            (n : ℝ)⁻¹ * ∑ j, (empPotVecG η x y j - barGStar η μ ν y (y j)) ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]; field_simp [hn0]; ring
  linarith

private lemma integral_pi_avg_sq_le' {E : Type*} [MeasurableSpace E] {n : ℕ} (hn : 0 < n)
    {ρ : Measure E} [IsProbabilityMeasure ρ] {ψ : E → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hψ_meas : Measurable ψ) (hψ_int : ∫ z, ψ z ∂ρ = 0) (hψ_bd : ∀ᵐ z ∂ρ, |ψ z| ≤ M) :
    ∫ y : Fin n → E, ((n : ℝ)⁻¹ * ∑ j, ψ (y j)) ^ 2 ∂(Measure.pi fun _ ↦ ρ) ≤
      M ^ 2 / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let πρ := Measure.pi (fun _ : Fin n ↦ ρ)
  have hmp : ∀ j : Fin n, MeasurePreserving (fun y : Fin n → E ↦ y j) πρ ρ :=
    fun j ↦ measurePreserving_eval (fun _ : Fin n ↦ ρ) j
  have h_ae : ∀ j : Fin n, ∀ᵐ y ∂πρ, |ψ (y j)| ≤ M :=
    fun j ↦ (hmp j).quasiMeasurePreserving.ae hψ_bd
  have hint : ∀ j l : Fin n, Integrable (fun y : Fin n → E ↦ ψ (y j) * ψ (y l)) πρ :=
    fun j l ↦ Integrable.of_bound ((hψ_meas.comp (measurable_pi_apply j)).mul
      (hψ_meas.comp (measurable_pi_apply l))).aestronglyMeasurable (M ^ 2) <|
      (h_ae j).and (h_ae l) |>.mono fun y ⟨hj, hl⟩ ↦ by
        rw [Real.norm_eq_abs, abs_mul, sq]; exact mul_le_mul hj hl (abs_nonneg _) hM
  have hcross : ∀ j l : Fin n, j ≠ l → ∫ y : Fin n → E, ψ (y j) * ψ (y l) ∂πρ = 0 :=
    fun j l hjl ↦ by
      have hind := (iIndepFun_pi (μ := fun _ : Fin n ↦ ρ) (X := fun _ : Fin n ↦ (id : E → E))
        (fun _ ↦ aemeasurable_id)).indepFun hjl
      have hmul := hind.integral_fun_comp_mul_comp (measurable_pi_apply j).aemeasurable
        (measurable_pi_apply l).aemeasurable
        hψ_meas.aestronglyMeasurable hψ_meas.aestronglyMeasurable
      dsimp only [id] at hmul
      have hj0 : ∫ y : Fin n → E, ψ (y j) ∂πρ = 0 := by
        rw [← integral_map (measurable_pi_apply j).aemeasurable hψ_meas.aestronglyMeasurable,
          (hmp j).map_eq, hψ_int]
      rw [hmul, hj0, zero_mul]
  have hdiag : ∀ j : Fin n, ∫ y : Fin n → E, ψ (y j) * ψ (y j) ∂πρ ≤ M ^ 2 := fun j ↦
    (integral_mono_ae (hint j j) (integrable_const _) <| (h_ae j).mono fun y hy ↦ by
      dsimp only; rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2).trans_eq
      (by simp)
  simp_rw [show ∀ y : Fin n → E, ((n : ℝ)⁻¹ * ∑ j, ψ (y j)) ^ 2 =
    (n : ℝ)⁻¹ ^ 2 * ∑ j, ∑ l, ψ (y j) * ψ (y l) from fun y ↦ by
      rw [mul_pow, sq (∑ j, ψ (y j)), Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _]
  rw [integral_const_mul,
    integral_finsetSum _ (fun j _ ↦ integrable_finsetSum _ (fun l _ ↦ hint j l))]
  have hsum : ∑ j, ∫ y : Fin n → E, ∑ l, ψ (y j) * ψ (y l) ∂πρ =
      ∑ j, ∫ y : Fin n → E, ψ (y j) * ψ (y j) ∂πρ :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_finsetSum _ (fun l _ ↦ hint j l)]
      exact Finset.sum_eq_single j (fun l _ hlj ↦ hcross j l hlj.symm)
        (fun hj ↦ absurd (Finset.mem_univ j) hj)
  rw [hsum]
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hdiag j) (by positivity)).trans_eq
    (by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hn0])

private lemma measureReal_abs_avg_gt_le_hoeffding
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ρ : Measure E}
    {n : ℕ} (hn : 0 < n) {Z : Fin n → Ω → E}
    (hZ_meas : ∀ j, Measurable (Z j)) (hZ_map : ∀ j, P.map (Z j) = ρ)
    (hZ_indep : iIndepFun Z P) {ψ : E → ℝ} (hψ_meas : Measurable ψ)
    {M : ℝ} (hM : 0 < M) (hψ_bd : ∀ᵐ z ∂ρ, |ψ z| ≤ M)
    (hψ_mean : ∫ z, ψ z ∂ρ = 0) {t : ℝ} (ht : 0 < t) :
    P.real {ω | Real.sqrt (2 * t / (n : ℝ)) * M < |(n : ℝ)⁻¹ * ∑ j : Fin n, ψ (Z j ω)|} ≤
      2 * Real.exp (-t) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsubG_term (j : Fin n) :
      HasSubgaussianMGF (fun ω ↦ ψ (Z j ω)) (M.toNNReal ^ 2) P := by
    have h0 := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := P)
      (X := fun ω ↦ ψ (Z j ω)) (a := -M) (b := M) (hψ_meas.comp (hZ_meas j)).aemeasurable
      (((MeasurePreserving.mk (hZ_meas j) (hZ_map j)).quasiMeasurePreserving.ae hψ_bd).mono
        fun _ hω ↦ abs_le.mp hω)
      (by rw [← integral_map (hZ_meas j).aemeasurable hψ_meas.aestronglyMeasurable,
        hZ_map j, hψ_mean])
    have hparam : (‖M - -M‖₊ / 2 : ℝ≥0) ^ 2 = M.toNNReal ^ 2 := by
      ext; simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
        Real.norm_eq_abs, Real.coe_toNNReal M hM.le]
      rw [div_pow, sq_abs]; ring
    rwa [hparam] at h0
  have havg := (HasSubgaussianMGF.sum_of_iIndepFun (hZ_indep.comp (fun _ ↦ ψ) (fun _ ↦ hψ_meas))
    (s := Finset.univ) (fun j _ ↦ hsubG_term j)).const_mul (n : ℝ)⁻¹
  let U : Ω → ℝ := fun ω ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, ψ (Z j ω)
  have hparam_avg :
      (⟨(n : ℝ)⁻¹ ^ 2, sq_nonneg _⟩ * ∑ _j : Fin n, M.toNNReal ^ 2 : ℝ≥0) =
        M.toNNReal ^ 2 / (n : ℝ≥0) := by
    have h1 : (⟨(n : ℝ)⁻¹ ^ 2, sq_nonneg _⟩ : ℝ≥0) = ((n : ℝ≥0) ^ 2)⁻¹ := by
      ext; simp [inv_pow]
    have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn']
  have hU_subG : HasSubgaussianMGF U (M.toNNReal ^ 2 / (n : ℝ≥0)) P := hparam_avg ▸ havg
  set ε : ℝ := Real.sqrt (2 * t / (n : ℝ)) * M
  have hε : 0 ≤ ε := by positivity
  have hsub : {ω | ε < |U ω|} ⊆ {ω | ε ≤ U ω} ∪ {ω | ε ≤ (-U) ω} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.neg_apply] at hω ⊢
    rcases le_or_gt 0 (U ω) with h0 | h0
    · left; rw [abs_of_nonneg h0] at hω; exact hω.le
    · right; rw [abs_of_neg h0] at hω; exact hω.le
  have hexp : -ε ^ 2 / (2 * ((M.toNNReal ^ 2 / (n : ℝ≥0) : ℝ≥0) : ℝ)) = -t := by
    simp only [ε, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * t / (n : ℝ)),
      NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast, Real.coe_toNNReal M hM.le]
    field_simp [hn_pos.ne', hM.ne']
  have hpos := hU_subG.measure_ge_le hε
  have hneg := hU_subG.neg.measure_ge_le hε
  rw [hexp] at hpos hneg
  calc P.real {ω | ε < |U ω|}
      ≤ P.real ({ω | ε ≤ U ω} ∪ {ω | ε ≤ (-U) ω}) := measureReal_mono hsub
    _ ≤ P.real {ω | ε ≤ U ω} + P.real {ω | ε ≤ (-U) ω} := measureReal_union_le _ _
    _ ≤ Real.exp (-t) + Real.exp (-t) := add_le_add hpos hneg
    _ = 2 * Real.exp (-t) := by ring

end Helpers

/-! ### 3. Theorem 6 (`thm:sample_complexity_npls`): Transfer Regression `L²(μ)` Rate -/

section SampleComplexityRegression

private lemma integral_empStar_sub_popTransferReg_sq_le
    {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η) {μ ν : Measure ℝᵈ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {ω : Measure (ℝᵈ × ℝᵈ × ℝ)} [IsProbabilityMeasure ω]
    (hω_xy : ω.map (fun z ↦ (z.1, z.2.1)) = popOptimalCoupling η μ ν)
    (hA : ∀ᵐ z ∂ω, |z.2.2| ≤ 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {YA : Fin n → Ω → ℝᵈ × ℝ} (hYA_meas : ∀ j, Measurable (YA j))
    (hYA_map : ∀ j, P.map (YA j) = ω.map Prod.snd) (hYA_indep : iIndepFun YA P) :
    ∫ ω₀, (∫ x, ((n : ℝ)⁻¹ * ∑ j : Fin n,
        (YA j ω₀).2 * popDensity η μ ν x (YA j ω₀).1 - popTransferReg η μ ν ω x) ^ 2 ∂μ) ∂P ≤
      (1 + Real.exp (5 * η)) ^ 2 / (n : ℝ) := by
  let ωYA := ω.map Prod.snd
  let πYA := Measure.pi (fun _ : Fin n ↦ ωYA)
  have hmp_ya : MeasurePreserving (fun ω₀ j ↦ YA j ω₀) P πYA := by
    refine ⟨Measurable.of_eval hYA_meas, ?_⟩
    rw [hYA_indep.map_fun_eq_pi_map (fun j ↦ (hYA_meas j).aemeasurable)]
    simp_rw [hYA_map]; rfl
  let F : (Fin n → ℝᵈ × ℝ) × ℝᵈ → ℝ := fun p ↦
    ((n : ℝ)⁻¹ * ∑ j : Fin n, (p.1 j).2 * popDensity η μ ν p.2 (p.1 j).1 -
      popTransferReg η μ ν ω p.2) ^ 2
  have hF_meas : Measurable F :=
    ((measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_snd.comp ((measurable_pi_apply j).comp measurable_fst)).mul
        ((measurable_popDensity η μ ν).comp
          (measurable_snd.prodMk
            (measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst)))))).sub
      ((measurable_popTransferReg η μ ν ω).comp measurable_snd)).pow_const 2
  have hA_pi : ∀ᵐ v ∂πYA, ∀ j : Fin n, |(v j).2| ≤ 1 := ae_all_iff.mpr fun j ↦
    (measurePreserving_eval (fun _ : Fin n ↦ ωYA) j).quasiMeasurePreserving.ae
      (ae_abs_snd_le_one_of_map hA)
  have hF_int : Integrable F (πYA.prod μ) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable ((1 + Real.exp (5 * η)) ^ 2) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hA_pi,
      Measure.quasiMeasurePreserving_snd.ae hμ] with p ha hx
    rw [Real.norm_of_nonneg (sq_nonneg _), add_comm 1 (Real.exp (5 * η))]
    exact sq_sub_le_of_abs_le (abs_empStar_avg_le hn hη hμ hν (y := fun j ↦ (p.1 j).1) ha hx)
      (abs_popTransferReg_le_one hη hμ hν hω_xy hA p.2)
  have hpush : ∫ ω₀, (∫ x, ((n : ℝ)⁻¹ * ∑ j : Fin n,
        (YA j ω₀).2 * popDensity η μ ν x (YA j ω₀).1 - popTransferReg η μ ν ω x) ^ 2 ∂μ) ∂P =
      ∫ v, (∫ x, F (v, x) ∂μ) ∂πYA := by
    rw [← hmp_ya.map_eq, integral_map hmp_ya.measurable.aemeasurable
      hF_meas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable]
  rw [hpush, ← integral_prod _ hF_int, integral_prod_symm _ hF_int]
  refine (integral_mono_ae hF_int.integral_prod_right
    (integrable_const ((1 + Real.exp (5 * η)) ^ 2 / (n : ℝ))) ?_).trans_eq (by simp)
  filter_upwards [hμ] with x hx
  obtain ⟨hψ_meas, hψ_bd, hψ_mean⟩ := popStarCentered_props hη hμ hν hω_xy hA hx
  simp_rw [F, avg_sub_const_eq hn]
  exact integral_pi_avg_sq_le' hn (by positivity) hψ_meas hψ_mean hψ_bd

private lemma integral_empPotVecG_sub_barGStar_sq_le
    {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η) {μ ν : Measure ℝᵈ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Fin n → Ω → ℝᵈ} (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ j, Measurable (Y j))
    (hX_map : ∀ i, P.map (X i) = μ) (hY_map : ∀ j, P.map (Y j) = ν)
    (hX_indep : iIndepFun X P) (hY_indep : iIndepFun Y P)
    (hXY_indep : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P) :
    ∫ ω₀, (n : ℝ)⁻¹ * ∑ j : Fin n,
        (empPotVecG η (fun i ↦ X i ω₀) (fun j ↦ Y j ω₀) j -
          barGStar η μ ν (fun j ↦ Y j ω₀) (Y j ω₀)) ^ 2 ∂P ≤
      (2 * Real.exp (20 * η) / η ^ 2) / (n : ℝ) := by
  have hXY_m : Measurable (fun ω₀ ↦ (fun i ↦ X i ω₀, fun j ↦ Y j ω₀)) :=
    (Measurable.of_eval hX_meas).prodMk (Measurable.of_eval hY_meas)
  have hX_ae : ∀ᵐ ω₀ ∂P, ∀ i, ‖X i ω₀‖ ≤ 1 / 2 := ae_all_iff.mpr fun i ↦
    (MeasurePreserving.mk (hX_meas i) (hX_map i)).quasiMeasurePreserving.ae hμ
  have hY_ae : ∀ᵐ ω₀ ∂P, ∀ j, ‖Y j ω₀‖ ≤ 1 / 2 := ae_all_iff.mpr fun j ↦
    (MeasurePreserving.mk (hY_meas j) (hY_map j)).quasiMeasurePreserving.ae hν
  have hG_int := integrable_empPotVecG_sub_barGStar_sq hn hη hμ hν hX_meas hY_meas hX_map hY_map
  have hgrad_int : Integrable
      (fun ω₀ ↦ empDualGradNormSqStar η μ ν (fun i ↦ X i ω₀) (fun j ↦ Y j ω₀)) P :=
    Integrable.of_bound ((measurable_empDualGradNormSqStar η μ ν).comp hXY_m).aestronglyMeasurable
      (2 * (1 + Real.exp (5 * η)) ^ 2) <| hX_ae.mono fun ω₀ hx ↦ by
        rw [Real.norm_of_nonneg (empDualGradNormSqStar_nonneg _ _ _ _ _)]
        exact empDualGradNormSqStar_le hn hη hμ hν hx
  have hexp : Real.exp (10 * η) * Real.exp (10 * η) = Real.exp (20 * η) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ∫ ω₀, (n : ℝ)⁻¹ * ∑ j : Fin n,
          (empPotVecG η (fun i ↦ X i ω₀) (fun j ↦ Y j ω₀) j -
            barGStar η μ ν (fun j ↦ Y j ω₀) (Y j ω₀)) ^ 2 ∂P
      ≤ ∫ ω₀, (Real.exp (10 * η) / η ^ 2) *
          empDualGradNormSqStar η μ ν (fun i ↦ X i ω₀) (fun j ↦ Y j ω₀) ∂P :=
        integral_mono_ae hG_int (hgrad_int.const_mul _) ((hX_ae.and hY_ae).mono fun _ ⟨hx, hy⟩ ↦
          avg_empPotVecG_sub_barGStar_sq_le_grad hn hη hμ hν hx hy)
    _ = (Real.exp (10 * η) / η ^ 2) *
          ∫ ω₀, empDualGradNormSqStar η μ ν (fun i ↦ X i ω₀) (fun j ↦ Y j ω₀) ∂P :=
        integral_const_mul _ _
    _ ≤ (Real.exp (10 * η) / η ^ 2) * (2 * Real.exp (10 * η) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (integral_empDualGradNormSqStar_le hn hη hμ hν hX_meas hY_meas hX_map hY_map
            hX_indep hY_indep hXY_indep) (by positivity)
    _ = (2 * Real.exp (20 * η) / η ^ 2) / (n : ℝ) := by
        rw [← hexp]; ring

private lemma integral_sq_empTransferReg_sub_le_split {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {ω : Measure (ℝᵈ × ℝᵈ × ℝ)} [IsProbabilityMeasure ω]
    (hω_xy : ω.map (fun z ↦ (z.1, z.2.1)) = popOptimalCoupling η μ ν)
    (hA : ∀ᵐ z ∂ω, |z.2.2| ≤ 1) {x y : Fin n → ℝᵈ} {a : Fin n → ℝ}
    (hx : ∀ i, ‖x i‖ ≤ 1 / 2) (hy : ∀ j, ‖y j‖ ≤ 1 / 2) (ha : ∀ j, |a j| ≤ 1) :
    ∫ u, (empTransferReg η x y a u - popTransferReg η μ ν ω u) ^ 2 ∂μ ≤
      2 * ∫ u, ((n : ℝ)⁻¹ * ∑ j, a j * popDensity η μ ν u (y j) - popTransferReg η μ ν ω u) ^ 2 ∂μ +
      4 * η ^ 2 * Real.exp (8 * η) *
        (∫ u, (empDualPotentialF η x y u - barFStar η μ ν y u) ^ 2 ∂μ +
          (n : ℝ)⁻¹ * ∑ j, (empPotVecG η x y j - barGStar η μ ν y (y j)) ^ 2) := by
  have hL_int : Integrable
      (fun u : ℝᵈ ↦ (empTransferReg η x y a u - popTransferReg η μ ν ω u) ^ 2) μ :=
    Integrable.of_bound ((((measurable_empTransferReg (d := d) (n := n) η).comp
      (measurable_const (a := (x, fun j ↦ (y j, a j))).prodMk measurable_id)).sub
      (measurable_popTransferReg η μ ν ω)).pow_const 2).aestronglyMeasurable 4
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (sq_sub_le_of_abs_le (abs_empTransferReg_le_one hn hη x y ha u)
          (abs_popTransferReg_le_one hη hμ hν hω_xy hA u)).trans (by norm_num))
  have h1_int : Integrable (fun u : ℝᵈ ↦
      ((n : ℝ)⁻¹ * ∑ j, a j * popDensity η μ ν u (y j) - popTransferReg η μ ν ω u) ^ 2) μ :=
    Integrable.of_bound (((measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul ((measurable_popDensity η μ ν).comp
        (measurable_id.prodMk measurable_const)))).sub
      (measurable_popTransferReg η μ ν ω)).pow_const 2).aestronglyMeasurable
      ((1 + Real.exp (5 * η)) ^ 2) (hμ.mono fun u hu ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), add_comm 1 (Real.exp (5 * η))]
        exact sq_sub_le_of_abs_le (abs_empStar_avg_le hn hη hμ hν ha hu)
          (abs_popTransferReg_le_one hη hμ hν hω_xy hA u))
  have hF_int : Integrable (fun u : ℝᵈ ↦ (empDualPotentialF η x y u - barFStar η μ ν y u) ^ 2) μ :=
    Integrable.of_bound ((((measurable_empDualPotentialF η).comp
      (measurable_const (a := (x, y)).prodMk measurable_id)).sub
      ((measurable_barFStar η μ ν).comp
        (measurable_const.prodMk measurable_id))).pow_const 2).aestronglyMeasurable 16
      (hμ.mono fun u hu ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (sq_sub_le_of_abs_le (abs_empDualPotentialF_le_two hn hη hx hy hu)
          (abs_barFStar_le_two hη hμ hν y hu)).trans (by norm_num))
  let gTerm : ℝ := (n : ℝ)⁻¹ * ∑ j, (empPotVecG η x y j - barGStar η μ ν y (y j)) ^ 2
  let c2 : ℝ := 4 * η ^ 2 * Real.exp (8 * η)
  have hmono := integral_mono_ae hL_int
    ((h1_int.const_mul 2).add ((hF_int.add (integrable_const gTerm)).const_mul c2))
    (hμ.mono fun u hu ↦ sq_empTransferReg_sub_popTransferReg_le hn hη hμ hν ω hx hy ha hu)
  rwa [integral_add' (h1_int.const_mul 2) ((hF_int.add (integrable_const gTerm)).const_mul c2),
    integral_const_mul, integral_const_mul, integral_add' hF_int (integrable_const gTerm),
    integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono

/-- **Theorem 6 (`thm:sample_complexity_npls`)**: for every `η > 0`, there exists a
dimension-free constant `C > 0` depending only on `η` such that under bounded support on the
`1 / 2`-ball and bounded labels `|A| ≤ 1`, the expected squared `L²(μ)` error of the empirical
entropic transfer regression estimator satisfies `E ‖h_n - h_⋆‖_{L²(μ)}^2 ≤ C / n`. -/
theorem transferRegression_L2_rate {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ {d n : ℕ}, 0 < n →
      ∀ {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
        [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        (∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) → (∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) →
        ∀ {ω : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ)}
          [IsProbabilityMeasure ω],
          ω.map (fun z ↦ (z.1, z.2.1)) = popOptimalCoupling η μ ν →
          (∀ᵐ z ∂ω, |z.2.2| ≤ 1) →
          ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
            {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
            {YA : Fin n → Ω → EuclideanSpace ℝ (Fin d) × ℝ},
            (∀ i, Measurable (X i)) → (∀ j, Measurable (YA j)) →
            (∀ i, P.map (X i) = μ) → (∀ j, P.map (YA j) = ω.map Prod.snd) →
            iIndepFun X P → iIndepFun YA P →
            IndepFun (fun ω₀ i ↦ X i ω₀) (fun ω₀ j ↦ YA j ω₀) P →
            ∫ ω₀, (∫ x, (empTransferReg η (fun i ↦ X i ω₀)
                (fun j ↦ (YA j ω₀).1) (fun j ↦ (YA j ω₀).2) x -
                popTransferReg η μ ν ω x) ^ 2 ∂μ) ∂P ≤ C / (n : ℝ) := by
  let C_g : ℝ := 2 * Real.exp (20 * η) / η ^ 2
  let C_tot : ℝ := 2 * (1 + Real.exp (5 * η)) ^ 2 +
    4 * η ^ 2 * Real.exp (8 * η) * (popToEmpConst η * (C_g + 1) + C_g)
  have hC_g_pos : 0 < C_g := by positivity
  have hC_p_pos : 0 < popToEmpConst η := popToEmpConst_pos hη
  refine ⟨C_tot, by positivity, ?_⟩
  intro d n hn μ ν _ _ hμ hν ω _ hω_xy hA Ω _ P _ X YA hX_meas hYA_meas hX_map hYA_map
    hX_indep hYA_indep hXYA_indep
  let Y : Fin n → Ω → EuclideanSpace ℝ (Fin d) := fun j ω₀ ↦ (YA j ω₀).1
  let A : Fin n → Ω → ℝ := fun j ω₀ ↦ (YA j ω₀).2
  have hY_meas : ∀ j, Measurable (Y j) := fun j ↦ measurable_fst.comp (hYA_meas j)
  have hY_map : ∀ j, P.map (Y j) = ν :=
    fun j ↦ map_fst_YA hη hμ hν hω_xy (hYA_meas j) (hYA_map j)
  have hY_indep : iIndepFun Y P := hYA_indep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  have hXY_indep : IndepFun (fun ω₀ i ↦ X i ω₀) (fun ω₀ j ↦ Y j ω₀) P :=
    hXYA_indep.comp measurable_id
      (Measurable.of_eval fun j ↦ measurable_fst.comp (measurable_pi_apply j))
  have hae_good := ae_empTransferReg_ball_label hη hμ hν hω_xy hA hX_meas hYA_meas hX_map hYA_map
  have hXYA_m : Measurable (fun ω₀ ↦ (fun i ↦ X i ω₀, fun j ↦ YA j ω₀)) :=
    (Measurable.of_eval hX_meas).prodMk (Measurable.of_eval hYA_meas)
  have hXY_m : Measurable (fun ω₀ ↦ (fun i ↦ X i ω₀, fun j ↦ Y j ω₀)) :=
    (Measurable.of_eval hX_meas).prodMk (Measurable.of_eval hY_meas)
  let L : Ω → ℝ := fun ω₀ ↦ ∫ x, (empTransferReg η (fun i ↦ X i ω₀) (fun j ↦ Y j ω₀)
    (fun j ↦ A j ω₀) x - popTransferReg η μ ν ω x) ^ 2 ∂μ
  let T1 : Ω → ℝ := fun ω₀ ↦ ∫ x, ((n : ℝ)⁻¹ * ∑ j : Fin n,
    A j ω₀ * popDensity η μ ν x (Y j ω₀) - popTransferReg η μ ν ω x) ^ 2 ∂μ
  let T2F : Ω → ℝ := fun ω₀ ↦ ∫ x, (empDualPotentialF η (fun i ↦ X i ω₀) (fun j ↦ Y j ω₀) x -
    barFStar η μ ν (fun j ↦ Y j ω₀) x) ^ 2 ∂μ
  let T2G : Ω → ℝ := fun ω₀ ↦ (n : ℝ)⁻¹ * ∑ j : Fin n,
    (empPotVecG η (fun i ↦ X i ω₀) (fun j ↦ Y j ω₀) j -
      barGStar η μ ν (fun j ↦ Y j ω₀) (Y j ω₀)) ^ 2
  have hL_int : Integrable L P := integrable_integral_of_ae_bound (C := 4)
    ((((measurable_empTransferReg (d := d) (n := n) η).comp
        ((hXYA_m.comp measurable_fst).prodMk measurable_snd)).sub
      ((measurable_popTransferReg η μ ν ω).comp measurable_snd)).pow_const 2)
    (hae_good.mono fun ω₀ ⟨_, _, ha⟩ ↦ ae_of_all _ fun x ↦ ⟨sq_nonneg _,
      (sq_sub_le_of_abs_le (abs_empTransferReg_le_one hn hη (fun i ↦ X i ω₀) (fun j ↦ Y j ω₀) ha x)
        (abs_popTransferReg_le_one hη hμ hν hω_xy hA x)).trans (by norm_num)⟩)
  have hT1_int : Integrable T1 P :=
    integrable_integral_of_ae_bound (C := (1 + Real.exp (5 * η)) ^ 2)
      (((measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
        ((measurable_snd.comp (hYA_meas j)).comp measurable_fst).mul
          ((measurable_popDensity η μ ν).comp
            (measurable_snd.prodMk ((hY_meas j).comp measurable_fst))))).sub
        ((measurable_popTransferReg η μ ν ω).comp measurable_snd)).pow_const 2)
      (hae_good.mono fun ω₀ ⟨_, _, ha⟩ ↦ hμ.mono fun x hx ↦ ⟨sq_nonneg _, by
        rw [add_comm 1 (Real.exp (5 * η))]
        exact sq_sub_le_of_abs_le (abs_empStar_avg_le hn hη hμ hν (y := fun j ↦ Y j ω₀) ha hx)
          (abs_popTransferReg_le_one hη hμ hν hω_xy hA x)⟩)
  have hT2F_int : Integrable T2F P := integrable_integral_of_ae_bound (C := 16)
    ((((measurable_empDualPotentialF η).comp
        ((hXY_m.comp measurable_fst).prodMk measurable_snd)).sub
      ((measurable_barFStar η μ ν).comp
        (((Measurable.of_eval hY_meas).comp measurable_fst).prodMk measurable_snd))).pow_const 2)
    (hae_good.mono fun ω₀ ⟨hx, hy, _⟩ ↦ hμ.mono fun x hx0 ↦ ⟨sq_nonneg _,
      (sq_sub_le_of_abs_le (abs_empDualPotentialF_le_two hn hη hx hy hx0)
        (abs_barFStar_le_two hη hμ hν (fun j ↦ Y j ω₀) hx0)).trans (by norm_num)⟩)
  have hT2G_int : Integrable T2G P :=
    integrable_empPotVecG_sub_barGStar_sq hn hη hμ hν hX_meas hY_meas hX_map hY_map
  let c2 : ℝ := 4 * η ^ 2 * Real.exp (8 * η)
  have hbound_P : ∫ ω₀, L ω₀ ∂P ≤
      2 * ∫ ω₀, T1 ω₀ ∂P + c2 * (∫ ω₀, T2F ω₀ ∂P + ∫ ω₀, T2G ω₀ ∂P) := by
    have h1 := integral_mono_ae hL_int
      ((hT1_int.const_mul 2).add ((hT2F_int.add hT2G_int).const_mul c2))
      (hae_good.mono fun _ ⟨hx, hy, ha⟩ ↦
        integral_sq_empTransferReg_sub_le_split hn hη hμ hν hω_xy hA hx hy ha)
    rwa [integral_add' (hT1_int.const_mul 2) ((hT2F_int.add hT2G_int).const_mul c2),
      integral_const_mul, integral_const_mul, integral_add' hT2F_int hT2G_int] at h1
  have h1 := integral_empStar_sub_popTransferReg_sq_le hn hη hμ hν hω_xy hA
    hYA_meas hYA_map hYA_indep
  have hG := integral_empPotVecG_sub_barGStar_sq_le hn hη hμ hν hX_meas hY_meas hX_map hY_map
    hX_indep hY_indep hXY_indep
  have hF : ∫ ω₀, T2F ω₀ ∂P ≤ popToEmpConst η * (C_g + 1) / (n : ℝ) := by
    calc ∫ ω₀, T2F ω₀ ∂P
        ≤ popToEmpConst η * (∫ ω₀, T2G ω₀ ∂P + 1 / (n : ℝ)) :=
          integral_integral_empDualPotentialF_sub_barFStar_sq_le hn hη hμ hν
            hX_meas hY_meas hX_map hY_map hX_indep hY_indep hXY_indep
      _ ≤ popToEmpConst η * (C_g / (n : ℝ) + 1 / (n : ℝ)) := by gcongr
      _ = popToEmpConst η * (C_g + 1) / (n : ℝ) := by ring
  calc ∫ ω₀, L ω₀ ∂P
      ≤ 2 * ∫ ω₀, T1 ω₀ ∂P + c2 * (∫ ω₀, T2F ω₀ ∂P + ∫ ω₀, T2G ω₀ ∂P) := hbound_P
    _ ≤ 2 * ((1 + Real.exp (5 * η)) ^ 2 / (n : ℝ)) +
          c2 * (popToEmpConst η * (C_g + 1) / (n : ℝ) + C_g / (n : ℝ)) := by gcongr
    _ = C_tot / (n : ℝ) := by dsimp only [C_tot, c2]; ring

end SampleComplexityRegression

/-! ### 4. Theorem 7 (`thm:classif`): Pointwise Deviation and Plug-In Classification Excess Risk -/

section Classification

/-- Explicit dimension-free constant in the pointwise deviation bound (`eqn:devbdclassif`) for
`empTransferReg` around `popTransferReg`. -/
noncomputable def transferPointwiseConst (η : ℝ) : ℝ :=
  Real.sqrt 2 * (1 + Real.exp (5 * η)) +
    Real.exp (6 * η) * (Real.sqrt 2 * Real.exp η) +
    Real.exp (9 * η) * (Real.exp (5 * η) + 1) * (4 * (1 + Real.exp (5 * η)))

/-- Positivity of `transferPointwiseConst η` for all `η : ℝ`. -/
theorem transferPointwiseConst_pos (η : ℝ) : 0 < transferPointwiseConst η := by
  unfold transferPointwiseConst; positivity

private lemma abs_empTransferReg_sub_popTransferReg_det_le
    {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η) {μ ν : Measure ℝᵈ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    (ω : Measure (ℝᵈ × ℝᵈ × ℝ)) {x y : Fin n → ℝᵈ} {a : Fin n → ℝ}
    (hx : ∀ i, ‖x i‖ ≤ 1 / 2) (hy : ∀ j, ‖y j‖ ≤ 1 / 2) (ha : ∀ j, |a j| ≤ 1)
    {u : ℝᵈ} (hu : ‖u‖ ≤ 1 / 2) {t : ℝ} (ht : 0 < t)
    (h1 : |(n : ℝ)⁻¹ * ∑ j, (a j * popDensity η μ ν u (y j) - popTransferReg η μ ν ω u)| ≤
      Real.sqrt 2 * (1 + Real.exp (5 * η)) * Real.sqrt (t / (n : ℝ)))
    (h2 : |(n : ℝ)⁻¹ * ∑ j, (Real.exp (-η * ‖u - y j‖ ^ 2 + η * popDualPotentialG η μ ν (y j)) -
        ∫ z, Real.exp (-η * ‖u - z‖ ^ 2 + η * popDualPotentialG η μ ν z) ∂ν)| ≤
      Real.sqrt 2 * Real.exp η * Real.sqrt (t / (n : ℝ)))
    (h3 : empDualGradNormSqStar η μ ν x y ≤ 16 * (1 + Real.exp (5 * η)) ^ 2 * t / (n : ℝ)) :
    |empTransferReg η x y a u - popTransferReg η μ ν ω u| ≤
      transferPointwiseConst η * Real.sqrt (t / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set avg1 : ℝ := (n : ℝ)⁻¹ * ∑ j, (a j * popDensity η μ ν u (y j) - popTransferReg η μ ν ω u)
  set avg2 : ℝ := (n : ℝ)⁻¹ * ∑ j, (Real.exp (-η * ‖u - y j‖ ^ 2 +
    η * popDualPotentialG η μ ν (y j)) -
    ∫ z, Real.exp (-η * ‖u - z‖ ^ 2 + η * popDualPotentialG η μ ν z) ∂ν)
  have hstep1 : |empTransferReg η x y a u - popTransferReg η μ ν ω u| ≤
      |avg1| + (n : ℝ)⁻¹ * ∑ j, |popDensity η μ ν u (y j) - empDensity η x y u (y j)| := by
    have hdiff : empTransferReg η x y a u - popTransferReg η μ ν ω u =
        avg1 + (n : ℝ)⁻¹ * ∑ j, a j * (empDensity η x y u (y j) - popDensity η μ ν u (y j)) := by
      dsimp only [avg1]; rw [empTransferReg_def, ← avg_sub_const_eq hn]
      simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
    rw [hdiff]
    refine (abs_add_le _ _).trans ?_
    gcongr
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, abs_sub_comm]; exact mul_le_of_le_one_left (abs_nonneg _) (ha j)))
      (by positivity)
  let gL1 : ℝ := (n : ℝ)⁻¹ * ∑ j, |barGStar η μ ν y (y j) - empPotVecG η x y j|
  have hstep2 : (n : ℝ)⁻¹ * ∑ j, |popDensity η μ ν u (y j) - empDensity η x y u (y j)| ≤
      η * Real.exp (4 * η) * (|barFStar η μ ν y u - empDualPotentialF η x y u| + gL1) := by
    calc (n : ℝ)⁻¹ * ∑ j, |popDensity η μ ν u (y j) - empDensity η x y u (y j)|
        ≤ (n : ℝ)⁻¹ * ∑ j, η * Real.exp (4 * η) *
            (|barFStar η μ ν y u - empDualPotentialF η x y u| +
              |barGStar η μ ν y (y j) - empPotVecG η x y j|) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ by
            have hlip := abs_popDensity_sub_empDensity_le hn hη hμ hν hx hy hu (hy j)
            rwa [empDualPotentialG_apply_sample hn hη x y j] at hlip) (by positivity)
      _ = η * Real.exp (4 * η) * (|barFStar η μ ν y u - empDualPotentialF η x y u| + gL1) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]; dsimp only [gL1]; field_simp [hn0]
  have hlipF : |barFStar η μ ν y u - empDualPotentialF η x y u| ≤
      (Real.exp (2 * η) / η) * |avg2| + Real.exp (5 * η) * gL1 := by
    have h := abs_barFStar_sub_empDualPotentialF_le hn hη (μ := μ) hν hx hy hu
    rwa [avg_sub_const_eq hn] at h
  have hgL1_le : gL1 ≤ (Real.exp (5 * η) / η) *
      (4 * (1 + Real.exp (5 * η)) * Real.sqrt (t / (n : ℝ))) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have hsq_eq : (n : ℝ)⁻¹ * ∑ j, |barGStar η μ ν y (y j) - empPotVecG η x y j| ^ 2 =
        (n : ℝ)⁻¹ * ∑ j, (empPotVecG η x y j - barGStar η μ ν y (y j)) ^ 2 := by
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [sq_abs]; ring
    have hexp10 : (Real.exp (5 * η)) ^ 2 = Real.exp (10 * η) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    calc gL1 ^ 2
        ≤ (n : ℝ)⁻¹ * ∑ j, (empPotVecG η x y j - barGStar η μ ν y (y j)) ^ 2 :=
          hsq_eq ▸ avg_sq_le_avg_sq hn (fun j ↦ |barGStar η μ ν y (y j) - empPotVecG η x y j|)
      _ ≤ (Real.exp (10 * η) / η ^ 2) * empDualGradNormSqStar η μ ν x y :=
          avg_empPotVecG_sub_barGStar_sq_le_grad hn hη hμ hν hx hy
      _ ≤ (Real.exp (10 * η) / η ^ 2) * (16 * (1 + Real.exp (5 * η)) ^ 2 * t / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = ((Real.exp (5 * η) / η) *
            (4 * (1 + Real.exp (5 * η)) * Real.sqrt (t / (n : ℝ)))) ^ 2 := by
          rw [mul_pow, div_pow, hexp10, mul_pow, mul_pow,
            Real.sq_sqrt (by positivity : 0 ≤ t / (n : ℝ))]; ring
  have hexp6 : η * Real.exp (4 * η) * (Real.exp (2 * η) / η) = Real.exp (6 * η) := by
    field_simp [hη.ne']; rw [← Real.exp_add]; congr 1; ring
  have hexp9 : η * Real.exp (4 * η) * (Real.exp (5 * η) + 1) * (Real.exp (5 * η) / η) =
      Real.exp (9 * η) * (Real.exp (5 * η) + 1) := by
    field_simp [hη.ne']; rw [← Real.exp_add]; congr 1; ring
  have hstep2' : (n : ℝ)⁻¹ * ∑ j, |popDensity η μ ν u (y j) - empDensity η x y u (y j)| ≤
      η * Real.exp (4 * η) * (((Real.exp (2 * η) / η) * |avg2| +
        Real.exp (5 * η) * gL1) + gL1) := hstep2.trans (by gcongr)
  calc |empTransferReg η x y a u - popTransferReg η μ ν ω u|
      ≤ |avg1| + η * Real.exp (4 * η) * (((Real.exp (2 * η) / η) * |avg2| +
          Real.exp (5 * η) * gL1) + gL1) := hstep1.trans (by gcongr)
    _ = |avg1| + (η * Real.exp (4 * η) * (Real.exp (2 * η) / η)) * |avg2| +
          (η * Real.exp (4 * η) * (Real.exp (5 * η) + 1)) * gL1 := by ring
    _ ≤ Real.sqrt 2 * (1 + Real.exp (5 * η)) * Real.sqrt (t / (n : ℝ)) +
          Real.exp (6 * η) * (Real.sqrt 2 * Real.exp η * Real.sqrt (t / (n : ℝ))) +
          (η * Real.exp (4 * η) * (Real.exp (5 * η) + 1)) *
            ((Real.exp (5 * η) / η) * (4 * (1 + Real.exp (5 * η)) * Real.sqrt (t / (n : ℝ)))) := by
        rw [hexp6]; gcongr
    _ = transferPointwiseConst η * Real.sqrt (t / (n : ℝ)) := by
        rw [← mul_assoc (η * Real.exp (4 * η) * (Real.exp (5 * η) + 1)), hexp9]
        unfold transferPointwiseConst; ring

/-- **Pointwise deviation tail bound (`eqn:devbdclassif`)**: for every `x ∈ ℝ^d` with `‖x‖ ≤ 1 / 2`
and every `t > 0`, `|h_n(x) - h_⋆(x)|` exceeds `transferPointwiseConst η * √(t / n)` with
probability at most `8 * exp (-t)`. -/
theorem measureReal_abs_empTransferReg_sub_popTransferReg_gt_le
    {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η) {μ ν : Measure ℝᵈ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {ω : Measure (ℝᵈ × ℝᵈ × ℝ)} [IsProbabilityMeasure ω]
    (hω_xy : ω.map (fun z ↦ (z.1, z.2.1)) = popOptimalCoupling η μ ν)
    (hA : ∀ᵐ z ∂ω, |z.2.2| ≤ 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝᵈ} {YA : Fin n → Ω → ℝᵈ × ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hYA_meas : ∀ j, Measurable (YA j))
    (hX_map : ∀ i, P.map (X i) = μ) (hYA_map : ∀ j, P.map (YA j) = ω.map Prod.snd)
    (hX_indep : iIndepFun X P) (hYA_indep : iIndepFun YA P)
    (hXYA_indep : IndepFun (fun ω₀ i ↦ X i ω₀) (fun ω₀ j ↦ YA j ω₀) P)
    {x : ℝᵈ} (hx : ‖x‖ ≤ 1 / 2) {t : ℝ} (ht : 0 < t) :
    P.real {ω₀ | transferPointwiseConst η * Real.sqrt (t / (n : ℝ)) <
        |empTransferReg η (fun i ↦ X i ω₀) (fun j ↦ (YA j ω₀).1) (fun j ↦ (YA j ω₀).2) x -
          popTransferReg η μ ν ω x|} ≤
      8 * Real.exp (-t) := by
  let Y : Fin n → Ω → ℝᵈ := fun j ω₀ ↦ (YA j ω₀).1
  have hY_meas : ∀ j, Measurable (Y j) := fun j ↦ measurable_fst.comp (hYA_meas j)
  have hY_map : ∀ j, P.map (Y j) = ν :=
    fun j ↦ map_fst_YA hη hμ hν hω_xy (hYA_meas j) (hYA_map j)
  have hY_indep : iIndepFun Y P := hYA_indep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  have hXY_indep : IndepFun (fun ω₀ i ↦ X i ω₀) (fun ω₀ j ↦ Y j ω₀) P :=
    hXYA_indep.comp measurable_id
      (Measurable.of_eval fun j ↦ measurable_fst.comp (measurable_pi_apply j))
  obtain ⟨hψ₁_meas, hψ₁_bd, hψ₁_mean⟩ := popStarCentered_props hη hμ hν hω_xy hA hx
  have hsqrt2 : ∀ M : ℝ, Real.sqrt (2 * t / (n : ℝ)) * M =
      Real.sqrt 2 * M * Real.sqrt (t / (n : ℝ)) := fun M ↦ by
    rw [mul_div_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring
  let ψ₁ : ℝᵈ × ℝ → ℝ := fun ya ↦ ya.2 * popDensity η μ ν x ya.1 - popTransferReg η μ ν ω x
  let B₁ : Set Ω := {ω₀ | Real.sqrt 2 * (1 + Real.exp (5 * η)) * Real.sqrt (t / (n : ℝ)) <
    |(n : ℝ)⁻¹ * ∑ j : Fin n, ψ₁ (YA j ω₀)|}
  have hB₁ : P.real B₁ ≤ 2 * Real.exp (-t) := by
    have h := measureReal_abs_avg_gt_le_hoeffding hn hYA_meas hYA_map hYA_indep
      hψ₁_meas (by positivity : 0 < 1 + Real.exp (5 * η)) hψ₁_bd hψ₁_mean ht
    rwa [hsqrt2] at h
  let Kx : ℝᵈ → ℝ := fun y ↦ Real.exp (-η * ‖x - y‖ ^ 2 + η * popDualPotentialG η μ ν y)
  have hKx_meas : Measurable Kx := Real.measurable_exp.comp ((measurable_const.mul
    ((measurable_const.sub measurable_id).norm.pow_const 2)).add
    (measurable_const.mul (measurable_popDualPotentialG η μ ν)))
  have hKx_le : ∀ y, Kx y ≤ Real.exp η := fun y ↦ Real.exp_le_exp.mpr <| by
    nlinarith [sq_nonneg ‖x - y‖, (abs_le.mp (abs_popDualPotentialG_le_one η μ ν y)).2]
  have hKx_int : Integrable Kx ν :=
    Integrable.of_bound hKx_meas.aestronglyMeasurable (Real.exp η) (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hKx_le y)
  let ψ₂ : ℝᵈ → ℝ := fun y ↦ Kx y - ∫ z, Kx z ∂ν
  have hψ₂_bd : ∀ᵐ y ∂ν, |ψ₂ y| ≤ Real.exp η := ae_of_all _ fun y ↦ by
    have hI0 : 0 ≤ ∫ z, Kx z ∂ν := integral_nonneg fun z ↦ (Real.exp_pos _).le
    have hI1 : ∫ z, Kx z ∂ν ≤ Real.exp η :=
      (integral_mono hKx_int (integrable_const _) hKx_le).trans_eq (by simp)
    exact abs_le.mpr ⟨by linarith [(Real.exp_pos (-η * ‖x - y‖ ^ 2 +
      η * popDualPotentialG η μ ν y)).le], by linarith [hKx_le y]⟩
  have hψ₂_mean : ∫ y, ψ₂ y ∂ν = 0 := by rw [integral_sub hKx_int (integrable_const _)]; simp
  let B₂ : Set Ω := {ω₀ | Real.sqrt 2 * Real.exp η * Real.sqrt (t / (n : ℝ)) <
    |(n : ℝ)⁻¹ * ∑ j : Fin n, ψ₂ (Y j ω₀)|}
  have hB₂ : P.real B₂ ≤ 2 * Real.exp (-t) := by
    have h := measureReal_abs_avg_gt_le_hoeffding hn hY_meas hY_map hY_indep
      (hKx_meas.sub measurable_const) (Real.exp_pos η) hψ₂_bd hψ₂_mean ht
    rwa [hsqrt2] at h
  let B₃ : Set Ω := {ω₀ | 16 * (1 + Real.exp (5 * η)) ^ 2 * t / (n : ℝ) <
    empDualGradNormSqStar η μ ν (fun i ↦ X i ω₀) (fun j ↦ Y j ω₀)}
  have hB₃ : P.real B₃ ≤ 4 * Real.exp (-t) := by
    have hcost : ∀ ω₀, pairCostMat (fun i ↦ X i ω₀) (fun j ↦ Y j ω₀) =
        fun i j ↦ ‖X i ω₀ - Y j ω₀‖ ^ 2 := fun _ ↦ funext fun i ↦ funext fun j ↦
      pairCostMat_def _ _ i j
    simpa only [B₃, empDualGradNormSqStar_def, hcost] using
      measureReal_empDualGradNormSqMat_gt_le hn hη hμ hν hX_meas hY_meas hX_map hY_map
        hX_indep hY_indep hXY_indep ht
  let E_bad : Set Ω := {ω₀ | transferPointwiseConst η * Real.sqrt (t / (n : ℝ)) <
    |empTransferReg η (fun i ↦ X i ω₀) (fun j ↦ Y j ω₀) (fun j ↦ (YA j ω₀).2) x -
      popTransferReg η μ ν ω x|}
  have hsub_ae : ∀ᵐ ω₀ ∂P, ω₀ ∈ E_bad → ω₀ ∈ B₁ ∪ B₂ ∪ B₃ := by
    filter_upwards [ae_empTransferReg_ball_label hη hμ hν hω_xy hA
      hX_meas hYA_meas hX_map hYA_map] with ω₀ ⟨hx_s, hy_s, ha_s⟩ hbad
    by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt, B₁, B₂, B₃] at hnot
    rcases hnot with ⟨⟨h1, h2⟩, h3⟩
    exact not_lt_of_ge (abs_empTransferReg_sub_popTransferReg_det_le hn hη hμ hν ω hx_s hy_s ha_s
      hx ht h1 h2 h3) hbad
  calc P.real E_bad
      ≤ P.real (B₁ ∪ B₂ ∪ B₃) := by
        rw [measureReal_def, measureReal_def]
        exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub_ae)
    _ ≤ P.real (B₁ ∪ B₂) + P.real B₃ := measureReal_union_le _ _
    _ ≤ (P.real B₁ + P.real B₂) + P.real B₃ := by gcongr; exact measureReal_union_le _ _
    _ ≤ (2 * Real.exp (-t) + 2 * Real.exp (-t)) + 4 * Real.exp (-t) :=
        add_le_add (add_le_add hB₁ hB₂) hB₃
    _ = 8 * Real.exp (-t) := by ring

/-- High-probability complement form of
`ProbabilityTheory.EntropicOT.measureReal_abs_empTransferReg_sub_popTransferReg_gt_le`
(`eqn:devbdclassif`): for `‖x‖ ≤ 1 / 2` and `t > 0`, `|h_n(x) - h_⋆(x)| ≤ C(η) √(t / n)` with
probability at least `1 - 8 * exp (-t)`. -/
theorem one_sub_eight_exp_le_measureReal_abs_empTransferReg_sub_le
    {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η) {μ ν : Measure ℝᵈ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {ω : Measure (ℝᵈ × ℝᵈ × ℝ)} [IsProbabilityMeasure ω]
    (hω_xy : ω.map (fun z ↦ (z.1, z.2.1)) = popOptimalCoupling η μ ν)
    (hA : ∀ᵐ z ∂ω, |z.2.2| ≤ 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝᵈ} {YA : Fin n → Ω → ℝᵈ × ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hYA_meas : ∀ j, Measurable (YA j))
    (hX_map : ∀ i, P.map (X i) = μ) (hYA_map : ∀ j, P.map (YA j) = ω.map Prod.snd)
    (hX_indep : iIndepFun X P) (hYA_indep : iIndepFun YA P)
    (hXYA_indep : IndepFun (fun ω₀ i ↦ X i ω₀) (fun ω₀ j ↦ YA j ω₀) P)
    {x : ℝᵈ} (hx : ‖x‖ ≤ 1 / 2) {t : ℝ} (ht : 0 < t) :
    1 - 8 * Real.exp (-t) ≤
      P.real {ω₀ | |empTransferReg η (fun i ↦ X i ω₀) (fun j ↦ (YA j ω₀).1)
          (fun j ↦ (YA j ω₀).2) x - popTransferReg η μ ν ω x| ≤
        transferPointwiseConst η * Real.sqrt (t / (n : ℝ))} := by
  have hXYA_m : Measurable (fun ω₀ ↦ (fun i ↦ X i ω₀, fun j ↦ YA j ω₀)) :=
    (Measurable.of_eval hX_meas).prodMk (Measurable.of_eval hYA_meas)
  have hmeas : Measurable (fun ω₀ ↦ |empTransferReg η (fun i ↦ X i ω₀)
      (fun j ↦ (YA j ω₀).1) (fun j ↦ (YA j ω₀).2) x - popTransferReg η μ ν ω x|) :=
    continuous_abs.measurable.comp
      (((measurable_empTransferReg (d := d) (n := n) η).comp
        (hXYA_m.prodMk measurable_const)).sub measurable_const)
  have hcompl :
      {ω₀ | |empTransferReg η (fun i ↦ X i ω₀) (fun j ↦ (YA j ω₀).1)
          (fun j ↦ (YA j ω₀).2) x - popTransferReg η μ ν ω x| ≤
        transferPointwiseConst η * Real.sqrt (t / (n : ℝ))} =
      {ω₀ | transferPointwiseConst η * Real.sqrt (t / (n : ℝ)) <
        |empTransferReg η (fun i ↦ X i ω₀) (fun j ↦ (YA j ω₀).1)
          (fun j ↦ (YA j ω₀).2) x - popTransferReg η μ ν ω x|}ᶜ := by
    ext ω₀; simp [Set.mem_compl_iff]
  rw [hcompl, probReal_compl_eq_one_sub (measurableSet_lt measurable_const hmeas)]
  linarith [measureReal_abs_empTransferReg_sub_popTransferReg_gt_le hn hη hμ hν hω_xy hA
    hX_meas hYA_meas hX_map hYA_map hX_indep hYA_indep hXYA_indep hx ht]

/-- **Theorem 7 (`thm:classif`)**: under binary labels `A ∈ {0, 1}` generated from a Markov
kernel `q(· | Y)` on top of `(X, Y) ~ π_⋆` and the Mammen–Tsybakov margin condition with
parameters `α > 0, C₀ > 0`, the expected excess risk of the plug-in classifier
`ℓ_n(x) = 1(h_n(x) > 1 / 2)` is bounded by `C * n ^ (-(1 + α) / 2)` for a dimension-free
constant `C > 0` depending only on `η, α, C₀`. -/
theorem transferClassification_excessRisk_le
    {η α C₀ : ℝ} (hη : 0 < η) (hα : 0 < α) (hC₀ : 0 < C₀) :
    ∃ C > 0, ∀ {d n : ℕ}, 0 < n →
      ∀ {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
        [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        (∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) → (∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) →
        ∀ {q : Kernel (EuclideanSpace ℝ (Fin d)) ℝ} [IsMarkovKernel q],
          (∀ᵐ z ∂transferJointLaw η μ ν q, z.2.2 = 0 ∨ z.2.2 = 1) →
          IsMammenTsybakov μ (popTransferReg η μ ν (transferJointLaw η μ ν q)) α C₀ →
          ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
            {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
            {YA : Fin n → Ω → EuclideanSpace ℝ (Fin d) × ℝ},
            (∀ i, Measurable (X i)) → (∀ j, Measurable (YA j)) →
            (∀ i, P.map (X i) = μ) →
            (∀ j, P.map (YA j) = (transferJointLaw η μ ν q).map Prod.snd) →
            iIndepFun X P → iIndepFun YA P →
            IndepFun (fun ω₀ i ↦ X i ω₀) (fun ω₀ j ↦ YA j ω₀) P →
            let ω := transferJointLaw η μ ν q
            let ωXA := ω.map (fun z ↦ (z.1, z.2.2))
            let ℓStar := bayesPlugIn (popTransferReg η μ ν ω)
            let ℓn : Ω → EuclideanSpace ℝ (Fin d) → ℝ := fun ω₀ ↦
              bayesPlugIn (empTransferReg η (fun i ↦ X i ω₀)
                (fun j ↦ (YA j ω₀).1) (fun j ↦ (YA j ω₀).2))
            ∫ ω₀, (ωXA.real {p | ℓn ω₀ p.1 ≠ p.2} - ωXA.real {p | ℓStar p.1 ≠ p.2}) ∂P ≤
              C * (n : ℝ) ^ (-(1 + α) / 2) := by
  obtain ⟨C, hC_pos, hAT⟩ := audibert_tsybakov_excess_risk hα hC₀ (by norm_num : (0 : ℝ) < 8)
    (transferPointwiseConst_pos η)
  refine ⟨C, hC_pos, ?_⟩
  intro d n hn μ ν _ _ hμ hν q _ hLabel hMT Ω _ P _ X YA hX_meas hYA_meas hX_map hYA_map
    hX_indep hYA_indep hXYA_indep
  dsimp only
  let ω := transferJointLaw η μ ν q
  have : IsProbabilityMeasure ω := isProbabilityMeasure_transferJointLaw hη hμ hν q
  have hω_xy := transferJointLaw_map_xy hη hμ hν q
  have hA : ∀ᵐ z ∂ω, |z.2.2| ≤ 1 := hLabel.mono fun _ hz ↦ by rcases hz with h | h <;> simp [h]
  let ωXA := ω.map (fun z ↦ (z.1, z.2.2))
  have hXA_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ ↦
      (z.1, z.2.2)) := by fun_prop
  have hωXA_fst : μ = ωXA.fst := by
    change μ = ωXA.map Prod.fst
    rw [Measure.map_map measurable_fst hXA_meas]
    exact (transferJointLaw_map_fst hη hμ hν q).symm
  have hLabel_XA : ∀ᵐ p ∂ωXA, p.2 = 0 ∨ p.2 = 1 :=
    (ae_map_iff hXA_meas.aemeasurable ((measurableSet_eq_fun measurable_snd measurable_const).union
      (measurableSet_eq_fun measurable_snd measurable_const))).mpr hLabel
  let hStar := popTransferReg η μ ν ω
  have hhStar : Measurable hStar := measurable_popTransferReg η μ ν ω
  let hEst : Ω → EuclideanSpace ℝ (Fin d) → ℝ := fun ω₀ x ↦
    if ‖x‖ ≤ 1 / 2 then
      empTransferReg η (fun i ↦ X i ω₀) (fun j ↦ (YA j ω₀).1) (fun j ↦ (YA j ω₀).2) x
    else hStar x
  have hXYA_m : Measurable (fun ω₀ ↦ (fun i ↦ X i ω₀, fun j ↦ YA j ω₀)) :=
    (Measurable.of_eval hX_meas).prodMk (Measurable.of_eval hYA_meas)
  have hhEst : Measurable (Function.uncurry hEst) := Measurable.ite
    (measurableSet_le (continuous_norm.measurable.comp measurable_snd) measurable_const)
    ((measurable_empTransferReg (d := d) (n := n) η).comp
      ((hXYA_m.comp measurable_fst).prodMk measurable_snd))
    (hhStar.comp measurable_snd)
  have hTail : ∀ x : EuclideanSpace ℝ (Fin d), ∀ t : ℝ, 0 < t →
      P.real {ω₀ | transferPointwiseConst η * Real.sqrt (t / (n : ℝ)) < |hEst ω₀ x - hStar x|} ≤
        8 * Real.exp (-t) := by
    intro x t ht
    by_cases hx : ‖x‖ ≤ 1 / 2
    · simpa only [hEst, hx, ↓reduceIte] using
        measureReal_abs_empTransferReg_sub_popTransferReg_gt_le hn hη hμ hν hω_xy hA
          hX_meas hYA_meas hX_map hYA_map hX_indep hYA_indep hXYA_indep hx ht
    · have hempty : {ω₀ | transferPointwiseConst η * Real.sqrt (t / (n : ℝ)) <
          |hEst ω₀ x - hStar x|} = ∅ := by
        ext ω₀
        simp only [hEst, hx, ↓reduceIte, sub_self, abs_zero, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false, not_lt]
        have hpos := transferPointwiseConst_pos η; positivity
      rw [hempty, measureReal_empty]; positivity
  have hGoal_eq :
      (∫ ω₀, (ωXA.real {p | bayesPlugIn (empTransferReg η (fun i ↦ X i ω₀)
          (fun j ↦ (YA j ω₀).1) (fun j ↦ (YA j ω₀).2)) p.1 ≠ p.2} -
        ωXA.real {p | bayesPlugIn hStar p.1 ≠ p.2}) ∂P) =
      ∫ ω₀, (∫ x, 2 * |hStar x - 1 / 2| *
        (if bayesPlugIn (hEst ω₀) x ≠ bayesPlugIn hStar x then (1 : ℝ) else 0) ∂μ) ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω₀ ↦ ?_); dsimp only
    have hℓn_meas : Measurable (bayesPlugIn (empTransferReg η (fun i ↦ X i ω₀)
        (fun j ↦ (YA j ω₀).1) (fun j ↦ (YA j ω₀).2))) :=
      measurable_bayesPlugIn ((measurable_empTransferReg (d := d) (n := n) η).comp
        (measurable_const (a := (fun i ↦ X i ω₀, fun j ↦ YA j ω₀)).prodMk measurable_id))
    rw [excessRisk_eq_integral_margin hLabel_XA hωXA_fst hhStar
      (fun _ hs ↦ setIntegral_popTransferReg_eq hη hμ hν hA hs) hℓn_meas
      (bayesPlugIn_zero_or_one _)]
    exact integral_congr_ae (hμ.mono fun x hx ↦ by
      simp only [bayesPlugIn_def, hEst, hx, ↓reduceIte]; rfl)
  exact hGoal_eq.trans_le (hAT hhStar hMT hhEst hn hTail)

end Classification

end Papers.arxiv_2206_13472
