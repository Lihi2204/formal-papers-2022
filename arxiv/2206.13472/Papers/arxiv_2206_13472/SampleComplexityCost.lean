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

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2206_13472.Concentration
import Papers.arxiv_2206_13472.StabilityCore
import Papers.arxiv_2206_13472.TailBounds

import all Papers.arxiv_2206_13472.EOTDuality

/-!
# Sample Complexity of Entropic Optimal Transport Cost

Finite-sample expectation, bias, and high-probability deviation bounds for the entropic optimal
transport cost from Rigollet and Stromme, *On the sample complexity of entropic optimal transport*
(`arXiv:2206.13472`), under bounded support `‖x‖ ≤ 1 / 2`, `‖y‖ ≤ 1 / 2` and independent i.i.d.
samples `X, Y`:

* Nonnegative bias `0 ≤ E[S_n] - S` and sharp bias bound `E[S_n] - S ≤ exp (15 * η) / (η * n)`.
* Mean squared error `E[(S_n - S)^2] ≤ C / n` with dimension-free constant `C > 0` depending
  only on `η`.
* High-probability tail bound `|S_n - S| ≤ C * (t / n + √(t / n))` with probability at least
  `1 - 6 * exp (-t)` for all `t > 0`.

## Main declarations

* `ProbabilityTheory.EntropicOT.entropicCost_bias_nonneg`
* `ProbabilityTheory.EntropicOT.entropicCost_bias_le`
* `ProbabilityTheory.EntropicOT.sampleComplexity_cost_bias`
* `ProbabilityTheory.EntropicOT.sampleComplexity_cost_mse`
* `ProbabilityTheory.EntropicOT.sampleComplexity_cost_tail`

## Source correspondence

Corresponds to `main.tex`:
* Section 3.1 (`\label{thm:sample_complexity_cost}`), Section 4.2, Appendix A.3
  (`\label{subsec:proof_costs_full}`): `entropicCost_bias_nonneg`, `entropicCost_bias_le`,
  `sampleComplexity_cost_bias`, `sampleComplexity_cost_mse`, `sampleComplexity_cost_tail`.

-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2206_13472

variable {d : ℕ}
local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

section Helpers

variable {n : ℕ}

private theorem popDensity_eq (η : ℝ) (μ ν : Measure ℝᵈ) (x y : ℝᵈ) :
    popDensity η μ ν x y = Real.exp (-η *
      (‖x - y‖ ^ 2 - popDualPotentialF η μ ν x - popDualPotentialG η μ ν y)) := by
  change Real.exp _ = Real.exp _; congr 1

private lemma avg_le_of_le' (hn : 0 < n) {C : ℝ} {f : Fin n → ℝ}
    (hf : ∀ j, f j ≤ C) : (n : ℝ)⁻¹ * ∑ j, f j ≤ C := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hf j)
    (by positivity)).trans_eq ?_
  simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn0]

private lemma cs_avg_sq (hn : 0 < n) (f : Fin n → ℝ) :
    ((n : ℝ)⁻¹ * ∑ j : Fin n, f j) ^ 2 ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, f j ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f)
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by field_simp [hn0])

private lemma integrable_sq_of_ae_abs_le {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    [IsProbabilityMeasure ρ] {f : α → ℝ} (hf : Measurable f) {M : ℝ}
    (hbd : ∀ᵐ a ∂ρ, |f a| ≤ M) :
    Integrable (fun a ↦ f a ^ 2) ρ ∧ ∫ a, f a ^ 2 ∂ρ ≤ M ^ 2 := by
  have h2 : ∀ᵐ a ∂ρ, f a ^ 2 ≤ M ^ 2 :=
    hbd.mono fun _ ha ↦ by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hint : Integrable (fun a ↦ f a ^ 2) ρ :=
    Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable (M ^ 2) <|
      h2.mono fun _ h ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)]
  exact ⟨hint, (integral_mono_ae hint (integrable_const (M ^ 2)) h2).trans_eq (by simp)⟩

private lemma integral_prod_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν] {f : α → ℝ}
    (hf : Measurable f) : ∫ z : α × β, f z.1 ∂μ.prod ν = ∫ x, f x ∂μ := by
  have h := (integral_map (μ := μ.prod ν) measurable_fst.aemeasurable hf.aestronglyMeasurable).symm
  rwa [(measurePreserving_fst (μ := μ) (ν := ν)).map_eq] at h

private lemma integral_prod_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [SFinite ν] {g : β → ℝ}
    (hg : Measurable g) : ∫ z : α × β, g z.2 ∂μ.prod ν = ∫ y, g y ∂ν := by
  have h := (integral_map (μ := μ.prod ν) measurable_snd.aemeasurable hg.aestronglyMeasurable).symm
  rwa [(measurePreserving_snd (μ := μ) (ν := ν)).map_eq] at h

private lemma ae_sample_ball {μ : Measure ℝᵈ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin n → Ω → ℝᵈ} (hXm : ∀ i, Measurable (X i)) (hXp : ∀ i, P.map (X i) = μ)
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) : ∀ᵐ ω ∂P, ∀ i : Fin n, ‖X i ω‖ ≤ 1 / 2 :=
  ae_all_iff.mpr fun i ↦
    (⟨hXm i, hXp i⟩ : MeasurePreserving (X i) P μ).quasiMeasurePreserving.ae hμ

private lemma measureReal_not_sample_ball_eq_zero {μ ν : Measure ℝᵈ}
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Fin n → Ω → ℝᵈ}
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ j, Measurable (Y j))
    (hXp : ∀ i, P.map (X i) = μ) (hYp : ∀ j, P.map (Y j) = ν) :
    P.real {ω | ¬ (∀ i, ‖X i ω‖ ≤ 1 / 2) ∨ ¬ (∀ j, ‖Y j ω‖ ≤ 1 / 2)} = 0 := by
  have h_ae := (ae_sample_ball hXm hXp hμ).and (ae_sample_ball hYm hYp hν)
  have h_eq : {ω | ¬ (∀ i, ‖X i ω‖ ≤ 1 / 2) ∨ ¬ (∀ j, ‖Y j ω‖ ≤ 1 / 2)} =
      {ω | ¬ ((∀ i, ‖X i ω‖ ≤ 1 / 2) ∧ (∀ j, ‖Y j ω‖ ≤ 1 / 2))} := by
    ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_and_or]
  rw [h_eq, measureReal_def, ae_iff.mp h_ae, ENNReal.toReal_zero]

private lemma union_three_bad_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B C G : Set Ω} {a b c : ℝ} (hG : MeasurableSet G)
    (hsub : Gᶜ ⊆ A ∪ B ∪ C) (hA : P.real A ≤ a) (hB : P.real B ≤ b) (hC : P.real C ≤ c) :
    1 - (a + b + c) ≤ P.real G ∧ P.real Gᶜ ≤ a + b + c := by
  have hbad : P.real Gᶜ ≤ a + b + c := (measureReal_mono hsub).trans
    ((measureReal_union_le (A ∪ B) C).trans
      (add_le_add ((measureReal_union_le A B).trans (add_le_add hA hB)) hC))
  rw [probReal_compl_eq_one_sub hG] at hbad ⊢; exact ⟨by linarith, hbad⟩

end Helpers

/-! ### 1. Cost Sample Complexity (`thm:sample_complexity_cost`) -/

section CostSampleComplexity

variable {n : ℕ}

private noncomputable def costScorePop (η : ℝ) (μ ν : Measure ℝᵈ) (z : ℝᵈ × ℝᵈ) : ℝ :=
  popDualPotentialF η μ ν z.1 + popDualPotentialG η μ ν z.2 -
    η⁻¹ * (popDensity η μ ν z.1 z.2 - 1)

private lemma measurable_costScorePop (η : ℝ) (μ ν : Measure ℝᵈ) [SFinite ν] :
    Measurable (costScorePop η μ ν) :=
  ((measurable_popDualPotentialF η μ ν).comp measurable_fst |>.add
    ((measurable_popDualPotentialG η μ ν).comp measurable_snd)).sub
    (measurable_const.mul ((measurable_popDensity η μ ν).sub measurable_const))

private lemma empDualObjMat_pop_eq (hn : 0 < n) {η : ℝ} (hη : 0 < η) (μ ν : Measure ℝᵈ)
    (x y : Fin n → ℝᵈ) :
    empDualObjMat η (pairCostMat x y) (fun i ↦ popDualPotentialF η μ ν (x i))
        (fun j ↦ popDualPotentialG η μ ν (y j)) =
      (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, costScorePop η μ ν (x i, y j) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hexp (i j : Fin n) : Real.exp (-η * pairCostMat x y i j +
      η * popDualPotentialF η μ ν (x i) + η * popDualPotentialG η μ ν (y j)) =
      popDensity η μ ν (x i) (y j) := by
    rw [popDensity_eq, pairCostMat_def]; congr 1; ring
  have hcomm : ∑ i : Fin n, ∑ j : Fin n, popDualPotentialG η μ ν (y j) =
      (n : ℝ) * ∑ j : Fin n, popDualPotentialG η μ ν (y j) := by
    rw [Finset.sum_comm]; simp [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  rw [empDualObjMat_def]; simp_rw [hexp, costScorePop]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hcomm, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp [hn0, hη.ne']

private lemma abs_entropicCost_le_one {η : ℝ} (hη : 0 < η) {μ ν : Measure ℝᵈ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2)
    (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) : |entropicCost η μ ν| ≤ 1 := by
  rw [entropicCost_eq_integral_popDualPotentialF hη hμ hν]
  have hint : Integrable (fun x ↦ |popDualPotentialF η μ ν x|) μ :=
    Integrable.of_bound (continuous_abs.measurable.comp
      (measurable_popDualPotentialF η μ ν)).aestronglyMeasurable 1
      ((ae_abs_popDualPotentialF_le_one hη hμ hν).mono fun _ hz ↦ by simpa [Real.norm_eq_abs])
  exact abs_integral_le_integral_abs.trans
    ((integral_mono_ae hint (integrable_const 1)
      (ae_abs_popDualPotentialF_le_one hη hμ hν)).trans_eq (by simp))

private lemma abs_empEntropicCost_le_one (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {x y : Fin n → ℝᵈ} (hx : ∀ i, ‖x i‖ ≤ 1 / 2) (hy : ∀ j, ‖y j‖ ≤ 1 / 2) :
    |empEntropicCost η x y| ≤ 1 := by
  rw [empEntropicCost_eq hn hη, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  exact (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans
    (avg_le_of_le' hn fun i ↦ abs_empPotVecF_le_one hn hη hx hy i)

private lemma abs_costScorePop_le_of_ball {η : ℝ} (hη : 0 < η) {μ ν : Measure ℝᵈ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2)
    (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) {u v : ℝᵈ} (hu : ‖u‖ ≤ 1 / 2) :
    |costScorePop η μ ν (u, v)| ≤ 2 + η⁻¹ * (1 + Real.exp (5 * η)) := by
  have hf1 : |popDualPotentialF η μ ν u| ≤ 1 :=
    abs_le.mpr ⟨neg_one_le_popDualPotentialF hη μ ν u, popDualPotentialF_le_one hη hμ hν hu⟩
  have hg1 := abs_popDualPotentialG_le_one η μ ν v
  have hp1 := popDensity_le_exp_five_eta hη hμ hν hu (y := v)
  have hp0 := popDensity_nonneg η μ ν u v
  have hsub1 : |popDensity η μ ν u v - 1| ≤ 1 + Real.exp (5 * η) :=
    abs_le.mpr ⟨by linarith [Real.exp_pos (5 * η)], by linarith⟩
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hη.le)]
  have := abs_add_le (popDualPotentialF η μ ν u) (popDualPotentialG η μ ν v)
  nlinarith [inv_nonneg.mpr hη.le]

private lemma integrable_costScorePop {η : ℝ} (hη : 0 < η) {μ ν : Measure ℝᵈ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2)
    (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) :
    Integrable (costScorePop η μ ν) (μ.prod ν) :=
  Integrable.of_bound (measurable_costScorePop η μ ν).aestronglyMeasurable
    (2 + η⁻¹ * (1 + Real.exp (5 * η)))
    ((Measure.quasiMeasurePreserving_fst.ae hμ).mono fun _ hz ↦ by
      simpa [Real.norm_eq_abs] using abs_costScorePop_le_of_ball hη hμ hν hz)

private lemma integral_costScorePop_eq {η : ℝ} (hη : 0 < η) {μ ν : Measure ℝᵈ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2)
    (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) :
    ∫ z, costScorePop η μ ν z ∂μ.prod ν = entropicCost η μ ν := by
  have hf_int : Integrable (popDualPotentialF η μ ν) μ :=
    Integrable.of_bound (measurable_popDualPotentialF η μ ν).aestronglyMeasurable 1
      ((ae_abs_popDualPotentialF_le_one hη hμ hν).mono fun _ h ↦ by simpa [Real.norm_eq_abs])
  have hg_int : Integrable (popDualPotentialG η μ ν) ν :=
    Integrable.of_bound (measurable_popDualPotentialG η μ ν).aestronglyMeasurable 1
      (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using abs_popDualPotentialG_le_one η μ ν y)
  have hp_int : Integrable (fun z : ℝᵈ × ℝᵈ ↦ popDensity η μ ν z.1 z.2 - 1) (μ.prod ν) :=
    Integrable.of_bound ((measurable_popDensity η μ ν).sub measurable_const).aestronglyMeasurable
      (1 + Real.exp (5 * η)) ((ae_popDensity_le_exp_five_eta hη hμ hν).mono fun z hz ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [popDensity_nonneg η μ ν z.1 z.2, Real.exp_pos (5 * η)], by linarith⟩)
  have hp1_int : Integrable (fun z : ℝᵈ × ℝᵈ ↦ popDensity η μ ν z.1 z.2) (μ.prod ν) :=
    (hp_int.add (integrable_const 1)).congr (ae_of_all _ fun _ ↦ sub_add_cancel _ _)
  have hp_sub_zero : ∫ z, (popDensity η μ ν z.1 z.2 - 1) ∂μ.prod ν = 0 := by
    have hp_eq_one : ∫ z, popDensity η μ ν z.1 z.2 ∂μ.prod ν = 1 := by
      rw [integral_prod _ hp1_int]
      simp_rw [popDensity_row_integral_eq_one hη μ ν, integral_const, probReal_univ, smul_eq_mul,
        mul_one]
    rw [integral_sub hp1_int (integrable_const 1), hp_eq_one, integral_const, probReal_univ,
      smul_eq_mul, mul_one, sub_self]
  have hsub := integral_sub ((hf_int.comp_fst ν).add (hg_int.comp_snd μ)) (hp_int.const_mul η⁻¹)
  have hadd := integral_add (hf_int.comp_fst ν) (hg_int.comp_snd μ)
  dsimp only [Pi.sub_apply, Pi.add_apply] at hsub hadd
  change ∫ z, (popDualPotentialF η μ ν z.1 + popDualPotentialG η μ ν z.2 -
      η⁻¹ * (popDensity η μ ν z.1 z.2 - 1)) ∂μ.prod ν = entropicCost η μ ν
  rw [hsub, hadd, integral_prod_fst μ ν (measurable_popDualPotentialF η μ ν),
    integral_prod_snd μ ν (measurable_popDualPotentialG η μ ν), integral_const_mul,
    hp_sub_zero, mul_zero, sub_zero, integral_popDualPotentialG_eq_zero hη hμ hν, add_zero,
    ← entropicCost_eq_integral_popDualPotentialF hη hμ hν]

private lemma integrable_empDualObjMat_pop (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Fin n → Ω → ℝᵈ}
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ j, Measurable (Y j))
    (hXp : ∀ i, P.map (X i) = μ) (hYp : ∀ j, P.map (Y j) = ν)
    (hXY : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P) :
    Integrable (fun ω ↦ empDualObjMat η (pairCostMat (fun i ↦ X i ω) (fun j ↦ Y j ω))
      (fun i ↦ popDualPotentialF η μ ν (X i ω))
      (fun j ↦ popDualPotentialG η μ ν (Y j ω))) P ∧
    ∫ ω, empDualObjMat η (pairCostMat (fun i ↦ X i ω) (fun j ↦ Y j ω))
        (fun i ↦ popDualPotentialF η μ ν (X i ω))
        (fun j ↦ popDualPotentialG η μ ν (Y j ω)) ∂P = entropicCost η μ ν := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hscore_int := integrable_costScorePop hη hμ hν
  have hpair (i j : Fin n) : MeasurePreserving (fun ω ↦ (X i ω, Y j ω)) P (μ.prod ν) :=
    ⟨(hXm i).prodMk (hYm j), map_pair_eq_prod hXm hYm hXp hYp hXY i j⟩
  have hij_int (i j : Fin n) : Integrable (fun ω ↦ costScorePop η μ ν (X i ω, Y j ω)) P :=
    (hpair i j).integrable_comp_of_integrable hscore_int
  have hij_val (i j : Fin n) :
      ∫ ω, costScorePop η μ ν (X i ω, Y j ω) ∂P = entropicCost η μ ν := by
    rw [← integral_map ((hXm i).prodMk (hYm j)).aemeasurable
      (measurable_costScorePop η μ ν).aestronglyMeasurable, (hpair i j).map_eq]
    exact integral_costScorePop_eq hη hμ hν
  simp_rw [empDualObjMat_pop_eq hn hη μ ν]
  refine ⟨Integrable.const_mul (integrable_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ hij_int i j) _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ hij_int i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hij_int _ j, hij_val, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn0]

private lemma integrable_empEntropicCost_sample (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Fin n → Ω → ℝᵈ}
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ j, Measurable (Y j))
    (hXp : ∀ i, P.map (X i) = μ) (hYp : ∀ j, P.map (Y j) = ν) :
    Integrable (fun ω ↦ empEntropicCost η (fun i ↦ X i ω) (fun j ↦ Y j ω)) P :=
  Integrable.of_bound ((measurable_empEntropicCost (d := d) hn hη).comp
    ((Measurable.of_eval hXm).prodMk (Measurable.of_eval hYm))).aestronglyMeasurable 1 <|
    ((ae_sample_ball hXm hXp hμ).and (ae_sample_ball hYm hYp hν)).mono fun _ ⟨hX, hY⟩ ↦ by
      simpa [Real.norm_eq_abs] using abs_empEntropicCost_le_one hn hη hX hY

private lemma integrable_empDualGradNormSqStar_sample (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Fin n → Ω → ℝᵈ}
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ j, Measurable (Y j))
    (hXp : ∀ i, P.map (X i) = μ) :
    Integrable (fun ω ↦ empDualGradNormSqStar η μ ν (fun i ↦ X i ω) (fun j ↦ Y j ω)) P :=
  Integrable.of_bound ((measurable_empDualGradNormSqStar (d := d) (n := n) η μ ν).comp
    ((Measurable.of_eval hXm).prodMk (Measurable.of_eval hYm))).aestronglyMeasurable
    (2 * (1 + Real.exp (5 * η)) ^ 2) <| (ae_sample_ball hXm hXp hμ).mono fun _ hX ↦ by
      rw [Real.norm_of_nonneg (empDualGradNormSqStar_nonneg η μ ν _ _)]
      exact empDualGradNormSqStar_le hn hη hμ hν hX

/-- The empirical entropic optimal transport cost has nonnegative bias `0 ≤ E[S_n] - S` for
independent i.i.d. samples from `μ` and `ν` supported on the `1 / 2`-ball. -/
theorem entropicCost_bias_nonneg {d n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hX_meas : ∀ i, Measurable (X i))
    (hY_meas : ∀ j, Measurable (Y j)) (hX_map : ∀ i, P.map (X i) = μ)
    (hY_map : ∀ j, P.map (Y j) = ν)
    (hXY_indep : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P) :
    0 ≤ ∫ ω, empEntropicCost η (fun i ↦ X i ω) (fun j ↦ Y j ω) ∂P -
      entropicCost η μ ν := by
  have hS_int := integrable_empEntropicCost_sample hn hη hμ hν hX_meas hY_meas hX_map hY_map
  obtain ⟨hD_int, hD_eq⟩ :=
    integrable_empDualObjMat_pop hn hη hμ hν hX_meas hY_meas hX_map hY_map hXY_indep
  rw [← hD_eq, ← integral_sub hS_int hD_int]
  exact integral_nonneg fun ω ↦ empDualObjMat_sub_star_nonneg hn hη μ ν _ _

/-- The empirical entropic optimal transport cost bias satisfies
`E[S_n] - S ≤ exp (15 * η) / (η * n)` for independent i.i.d. samples from `μ` and `ν`
supported on the `1 / 2`-ball. -/
theorem entropicCost_bias_le {d n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hX_meas : ∀ i, Measurable (X i))
    (hY_meas : ∀ j, Measurable (Y j)) (hX_map : ∀ i, P.map (X i) = μ)
    (hY_map : ∀ j, P.map (Y j) = ν) (hX_indep : iIndepFun X P) (hY_indep : iIndepFun Y P)
    (hXY_indep : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P) :
    ∫ ω, empEntropicCost η (fun i ↦ X i ω) (fun j ↦ Y j ω) ∂P - entropicCost η μ ν ≤
      Real.exp (15 * η) / (η * (n : ℝ)) := by
  have hS_int := integrable_empEntropicCost_sample hn hη hμ hν hX_meas hY_meas hX_map hY_map
  obtain ⟨hD_int, hD_eq⟩ :=
    integrable_empDualObjMat_pop hn hη hμ hν hX_meas hY_meas hX_map hY_map hXY_indep
  have hG_int := integrable_empDualGradNormSqStar_sample hn hη hμ hν hX_meas hY_meas hX_map
  have hpl : (fun ω ↦ empEntropicCost η (fun i ↦ X i ω) (fun j ↦ Y j ω) -
      empDualObjMat η (pairCostMat (fun i ↦ X i ω) (fun j ↦ Y j ω))
        (fun i ↦ popDualPotentialF η μ ν (X i ω))
        (fun j ↦ popDualPotentialG η μ ν (Y j ω))) ≤ᵐ[P]
      fun ω ↦ (Real.exp (5 * η) / (2 * η)) *
        empDualGradNormSqStar η μ ν (fun i ↦ X i ω) (fun j ↦ Y j ω) :=
    ((ae_sample_ball hX_meas hX_map hμ).and (ae_sample_ball hY_meas hY_map hν)).mono
      fun _ ⟨hX, hY⟩ ↦ empDualObjMat_sub_star_le hn hη hμ hν hX hY
  have hint := integral_mono_ae (hS_int.sub hD_int) (hG_int.const_mul _) hpl
  have hsub := integral_sub hS_int hD_int
  dsimp only [Pi.sub_apply] at hsub hint
  rw [hD_eq] at hsub; rw [hsub, integral_const_mul] at hint
  have hgrad := integral_empDualGradNormSqStar_le hn hη hμ hν hX_meas hY_meas hX_map hY_map
    hX_indep hY_indep hXY_indep
  have hexp : Real.exp (5 * η) * Real.exp (10 * η) = Real.exp (15 * η) := by
    rw [← Real.exp_add]; congr 1; ring
  refine hint.trans ((mul_le_mul_of_nonneg_left hgrad (by positivity)).trans_eq ?_)
  rw [show (Real.exp (5 * η) / (2 * η)) * (2 * Real.exp (10 * η) / (n : ℝ)) =
    (Real.exp (5 * η) * Real.exp (10 * η)) / (η * (n : ℝ)) by field_simp [hη.ne'], hexp]

/-- Dimension-free `O(1 / n)` bias bound for the empirical entropic optimal transport cost: for
every `η > 0`, there exists `C > 0` depending only on `η` such that `0 ≤ E[S_n] - S` and
`|E[S_n] - S| ≤ C / n`. -/
theorem sampleComplexity_cost_bias {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ {d n : ℕ}, 0 < n →
      ∀ {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
        [IsProbabilityMeasure ν], (∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) → (∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {X Y : Fin n → Ω → EuclideanSpace ℝ (Fin d)},
          (∀ i, Measurable (X i)) → (∀ j, Measurable (Y j)) → (∀ i, P.map (X i) = μ) →
          (∀ j, P.map (Y j) = ν) → iIndepFun X P → iIndepFun Y P →
          IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P →
            0 ≤ ∫ ω, empEntropicCost η (fun i ↦ X i ω) (fun j ↦ Y j ω) ∂P -
                entropicCost η μ ν ∧
              |∫ ω, empEntropicCost η (fun i ↦ X i ω) (fun j ↦ Y j ω) ∂P -
                entropicCost η μ ν| ≤ C / (n : ℝ) := by
  refine ⟨Real.exp (15 * η) / η, by positivity,
    fun {d n} hn {μ ν} _ _ hμ hν {Ω} _ {P} _ {X Y} hXm hYm hXp hYp hXi hYi hXY ↦ ?_⟩
  have hnn := entropicCost_bias_nonneg hn hη hμ hν hXm hYm hXp hYp hXY
  exact ⟨hnn, (abs_of_nonneg hnn).le.trans
    ((entropicCost_bias_le hn hη hμ hν hXm hYm hXp hYp hXi hYi hXY).trans_eq (by ring))⟩

private lemma cost_star_dev_sq_le_grad (hn : 0 < n) (η : ℝ) (μ ν : Measure ℝᵈ)
    (x y : Fin n → ℝᵈ) :
    ((n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        (popDensity η μ ν (x i) (y j) - 1)) ^ 2 ≤ empDualGradNormSqStar η μ ν x y := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum_eq : (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        (popDensity η μ ν (x i) (y j) - 1) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ)⁻¹ * ∑ j : Fin n, popDensity η μ ν (x i) (y j) - 1) := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, mul_one, ← Finset.mul_sum]; field_simp [hn0]
  have hrow := cs_avg_sq hn fun i ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, popDensity η μ ν (x i) (y j) - 1
  simp_rw [sub_sq_comm _ (1 : ℝ)] at hrow
  have hgrad_eq : empDualGradNormSqStar η μ ν x y =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (1 - (n : ℝ)⁻¹ * ∑ j : Fin n, popDensity η μ ν (x i) (y j)) ^ 2 +
        (n : ℝ)⁻¹ * ∑ j : Fin n,
          (1 - (n : ℝ)⁻¹ * ∑ i : Fin n, popDensity η μ ν (x i) (y j)) ^ 2 := by
    rw [empDualGradNormSqStar_def, empDualGradNormSqMat_def, empPairNormSq_def, empPairInner_def]
    simp_rw [← sq, empDualGradFMat_def, empDualGradGMat_def, pairCostMat_def, popDensity_eq]
    congr 2 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;>
      · congr 2; congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_; congr 1; ring
  rw [hsum_eq, hgrad_eq]
  exact hrow.trans (le_add_of_nonneg_right (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))

private lemma avg_sq_le_of_iIndepFun {μ : Measure ℝᵈ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hn : 0 < n) {f : ℝᵈ → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ᵐ z ∂μ, |f z| ≤ M) {X : Fin n → Ω → ℝᵈ}
    (hXm : ∀ i, Measurable (X i)) (hXp : ∀ i, P.map (X i) = μ) (hXi : iIndepFun X P)
    (hf_mean : ∫ z, f z ∂μ = 0) :
    ∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n, f (X i ω)) ^ 2 ∂P ≤ M ^ 2 / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h_ae (i : Fin n) : ∀ᵐ ω ∂P, |f (X i ω)| ≤ M :=
    (⟨hXm i, hXp i⟩ : MeasurePreserving (X i) P μ).quasiMeasurePreserving.ae hf_bd
  have hint (i k : Fin n) : Integrable (fun ω ↦ f (X i ω) * f (X k ω)) P :=
    Integrable.of_bound ((hf_meas.comp (hXm i)).mul
      (hf_meas.comp (hXm k))).aestronglyMeasurable (M ^ 2) <|
      ((h_ae i).and (h_ae k)).mono fun _ ⟨hi, hk⟩ ↦ by
        rw [Real.norm_eq_abs, abs_mul, sq]; exact mul_le_mul hi hk (abs_nonneg _) hM
  have hcross (i k : Fin n) (hik : i ≠ k) : ∫ ω, f (X i ω) * f (X k ω) ∂P = 0 := by
    have hmul := (hXi.indepFun hik).integral_fun_comp_mul_comp (hXm i).aemeasurable
      (hXm k).aemeasurable hf_meas.aestronglyMeasurable hf_meas.aestronglyMeasurable
    have hi0 : ∫ ω, f (X i ω) ∂P = 0 := by
      rw [← integral_map (hXm i).aemeasurable hf_meas.aestronglyMeasurable, hXp i, hf_mean]
    rw [hmul, hi0, zero_mul]
  have hdiag (i : Fin n) : ∫ ω, f (X i ω) * f (X i ω) ∂P ≤ M ^ 2 :=
    (integral_mono_ae (hint i i) (integrable_const _) <| (h_ae i).mono fun _ hω ↦ by
      dsimp only; rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hω 2).trans_eq
      (by simp)
  simp_rw [show ∀ ω : Ω, ((n : ℝ)⁻¹ * ∑ i : Fin n, f (X i ω)) ^ 2 =
    (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ k : Fin n, f (X i ω) * f (X k ω) from fun ω ↦ by
      rw [mul_pow, sq (∑ i, f (X i ω)), Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _]
  rw [integral_const_mul,
    integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun k _ ↦ hint i k))]
  have hsum : ∑ i, ∫ ω, ∑ k, f (X i ω) * f (X k ω) ∂P =
      ∑ i, ∫ ω, f (X i ω) * f (X i ω) ∂P :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_finsetSum _ (fun k _ ↦ hint i k)]
      exact Finset.sum_eq_single i (fun k _ hki ↦ hcross i k hki.symm)
        (fun hi ↦ absurd (Finset.mem_univ i) hi)
  rw [hsum]
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hdiag i) (by positivity)).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hn0])

private lemma empDualObjMat_pop_sub_cost_sq_bound (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Fin n → Ω → ℝᵈ}
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ j, Measurable (Y j))
    (hXp : ∀ i, P.map (X i) = μ) (hYp : ∀ j, P.map (Y j) = ν) (hXi : iIndepFun X P)
    (hYi : iIndepFun Y P) (hXY : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P) :
    Integrable (fun ω ↦ (empDualObjMat η (pairCostMat (fun i ↦ X i ω) (fun j ↦ Y j ω))
      (fun i ↦ popDualPotentialF η μ ν (X i ω))
      (fun j ↦ popDualPotentialG η μ ν (Y j ω)) - entropicCost η μ ν) ^ 2) P ∧
    ∫ ω, (empDualObjMat η (pairCostMat (fun i ↦ X i ω) (fun j ↦ Y j ω))
        (fun i ↦ popDualPotentialF η μ ν (X i ω))
        (fun j ↦ popDualPotentialG η μ ν (Y j ω)) - entropicCost η μ ν) ^ 2 ∂P ≤
      (15 + 6 * Real.exp (10 * η) / η ^ 2) / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hf_meas := measurable_popDualPotentialF η μ ν
  have hg_meas := measurable_popDualPotentialG η μ ν
  have hS_bd := abs_entropicCost_le_one hη hμ hν
  have hD_meas : Measurable (fun ω ↦ empDualObjMat η
      (pairCostMat (fun i ↦ X i ω) (fun j ↦ Y j ω))
      (fun i ↦ popDualPotentialF η μ ν (X i ω))
      (fun j ↦ popDualPotentialG η μ ν (Y j ω)) - entropicCost η μ ν) := by
    simp_rw [empDualObjMat_pop_eq hn hη μ ν]
    exact (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      Finset.measurable_sum _ fun j _ ↦
        (measurable_costScorePop η μ ν).comp ((hXm i).prodMk (hYm j)))).sub measurable_const
  have hD_sq_int : Integrable (fun ω ↦ (empDualObjMat η
      (pairCostMat (fun i ↦ X i ω) (fun j ↦ Y j ω))
      (fun i ↦ popDualPotentialF η μ ν (X i ω))
      (fun j ↦ popDualPotentialG η μ ν (Y j ω)) - entropicCost η μ ν) ^ 2) P := by
    refine (integrable_sq_of_ae_abs_le hD_meas (M := 3 + η⁻¹ * (1 + Real.exp (5 * η))) ?_).1
    filter_upwards [ae_sample_ball hXm hXp hμ] with ω hX
    rw [empDualObjMat_pop_eq hn hη μ ν]
    have hsum_bd : |(n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        costScorePop η μ ν (X i ω, Y j ω)| ≤ 2 + η⁻¹ * (1 + Real.exp (5 * η)) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)) (by positivity)).trans ?_
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun _ _ ↦
        abs_costScorePop_le_of_ball hη hμ hν (hX i)) (by positivity)).trans_eq ?_
      simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hn0]
    exact (abs_sub _ _).trans (by linarith)
  have hF_mean : ∫ x, (popDualPotentialF η μ ν x - entropicCost η μ ν) ∂μ = 0 := by
    have hf_int : Integrable (popDualPotentialF η μ ν) μ :=
      Integrable.of_bound hf_meas.aestronglyMeasurable 1
        ((ae_abs_popDualPotentialF_le_one hη hμ hν).mono fun _ h ↦ by simpa [Real.norm_eq_abs])
    rw [integral_sub hf_int (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
      one_mul, ← entropicCost_eq_integral_popDualPotentialF hη hμ hν, sub_self]
  have hF_bd : ∀ᵐ x ∂μ, |popDualPotentialF η μ ν x - entropicCost η μ ν| ≤ 2 :=
    (ae_abs_popDualPotentialF_le_one hη hμ hν).mono fun x hx ↦ (abs_sub _ _).trans (by linarith)
  have hF_avg := avg_sq_le_of_iIndepFun hn (f := fun x ↦ popDualPotentialF η μ ν x -
    entropicCost η μ ν) (hf_meas.sub measurable_const) (by positivity) hF_bd hXm hXp hXi hF_mean
  have hG_avg := avg_sq_le_of_iIndepFun hn hg_meas (by positivity)
    (ae_of_all _ fun y ↦ abs_popDualPotentialG_le_one η μ ν y)
    hYm hYp hYi (integral_popDualPotentialG_eq_zero hη hμ hν)
  have hF_int : Integrable (fun ω ↦ ((n : ℝ)⁻¹ * ∑ i : Fin n,
      (popDualPotentialF η μ ν (X i ω) - entropicCost η μ ν)) ^ 2) P :=
    (integrable_sq_of_ae_abs_le (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (hf_meas.comp (hXm i)).sub measurable_const)) (M := 2) <|
      (ae_sample_ball hXm hXp hμ).mono fun ω hX ↦ by
        dsimp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply]
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans
          (avg_le_of_le' hn fun i ↦ (abs_sub _ _).trans <| by
            linarith [abs_le.mpr ⟨neg_one_le_popDualPotentialF hη μ ν (X i ω),
              popDualPotentialF_le_one hη hμ hν (hX i)⟩, hS_bd])).1
  have hG_int : Integrable (fun ω ↦ ((n : ℝ)⁻¹ * ∑ j : Fin n,
      popDualPotentialG η μ ν (Y j ω)) ^ 2) P :=
    (integrable_sq_of_ae_abs_le (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      hg_meas.comp (hYm j))) (M := 1) <| ae_of_all _ fun ω ↦ by
        dsimp only [Pi.mul_apply, Function.comp_apply]
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans
          (avg_le_of_le' hn fun j ↦ abs_popDualPotentialG_le_one η μ ν (Y j ω))).1
  have hGr_int := integrable_empDualGradNormSqStar_sample hn hη hμ hν hXm hYm hXp
  have hGr_exp := integral_empDualGradNormSqStar_le hn hη hμ hν hXm hYm hXp hYp hXi hYi hXY
  have hpt : (fun ω ↦ (empDualObjMat η (pairCostMat (fun i ↦ X i ω) (fun j ↦ Y j ω))
      (fun i ↦ popDualPotentialF η μ ν (X i ω)) (fun j ↦ popDualPotentialG η μ ν (Y j ω)) -
      entropicCost η μ ν) ^ 2) ≤ᵐ[P] fun ω ↦
      3 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          (popDualPotentialF η μ ν (X i ω) - entropicCost η μ ν)) ^ 2 +
        3 * ((n : ℝ)⁻¹ * ∑ j : Fin n, popDualPotentialG η μ ν (Y j ω)) ^ 2 +
        (3 / η ^ 2) * empDualGradNormSqStar η μ ν (fun i ↦ X i ω) (fun j ↦ Y j ω) :=
    ae_of_all _ fun ω ↦ by
      let A := (n : ℝ)⁻¹ * ∑ i : Fin n, (popDualPotentialF η μ ν (X i ω) - entropicCost η μ ν)
      let B := (n : ℝ)⁻¹ * ∑ j : Fin n, popDualPotentialG η μ ν (Y j ω)
      let C := η⁻¹ * ((n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        (popDensity η μ ν (X i ω) (Y j ω) - 1))
      have hsplit : empDualObjMat η (pairCostMat (fun i ↦ X i ω) (fun j ↦ Y j ω))
          (fun i ↦ popDualPotentialF η μ ν (X i ω))
          (fun j ↦ popDualPotentialG η μ ν (Y j ω)) - entropicCost η μ ν = A + B - C := by
        rw [empDualObjMat_pop_eq hn hη μ ν]; dsimp only [costScorePop, A, B, C]
        have hcomm : ∑ i : Fin n, ∑ j : Fin n, popDualPotentialG η μ ν (Y j ω) =
            (n : ℝ) * ∑ j : Fin n, popDualPotentialG η μ ν (Y j ω) := by
          rw [Finset.sum_comm]; simp [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hcomm, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        field_simp [hn0, hη.ne']; ring
      have hC_le : 3 * C ^ 2 ≤
          (3 / η ^ 2) * empDualGradNormSqStar η μ ν (fun i ↦ X i ω) (fun j ↦ Y j ω) := by
        dsimp only [C]; rw [mul_pow, inv_pow, ← mul_assoc, show 3 * (η ^ 2)⁻¹ = 3 / η ^ 2 by ring]
        exact mul_le_mul_of_nonneg_left (cost_star_dev_sq_le_grad hn η μ ν _ _) (by positivity)
      dsimp only; rw [hsplit]
      nlinarith [sq_nonneg (A - B), sq_nonneg (A + C), sq_nonneg (B + C)]
  have hint := integral_mono_ae hD_sq_int
    (((hF_int.const_mul 3).add (hG_int.const_mul 3)).add (hGr_int.const_mul (3 / η ^ 2))) hpt
  have h1 := integral_add ((hF_int.const_mul 3).add (hG_int.const_mul 3))
    (hGr_int.const_mul (3 / η ^ 2))
  have h2 := integral_add (hF_int.const_mul 3) (hG_int.const_mul 3)
  dsimp only [Pi.add_apply] at h1 h2 hint
  rw [h1, h2, integral_const_mul, integral_const_mul, integral_const_mul] at hint
  refine ⟨hD_sq_int, hint.trans ?_⟩
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hF_avg (by positivity))
    (mul_le_mul_of_nonneg_left hG_avg (by positivity)))
    (mul_le_mul_of_nonneg_left hGr_exp (by positivity))).trans_eq (by ring)

/-- Dimension-free `O(1 / n)` mean squared error bound for the empirical entropic optimal
transport cost: for every `η > 0`, there exists `C > 0` depending only on `η` such that
`E[(S_n - S)^2] ≤ C / n`. -/
theorem sampleComplexity_cost_mse {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ {d n : ℕ}, 0 < n →
      ∀ {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
        [IsProbabilityMeasure ν], (∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) → (∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {X Y : Fin n → Ω → EuclideanSpace ℝ (Fin d)},
          (∀ i, Measurable (X i)) → (∀ j, Measurable (Y j)) → (∀ i, P.map (X i) = μ) →
          (∀ j, P.map (Y j) = ν) → iIndepFun X P → iIndepFun Y P →
          IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P →
            ∫ ω, (empEntropicCost η (fun i ↦ X i ω) (fun j ↦ Y j ω) -
              entropicCost η μ ν) ^ 2 ∂P ≤ C / (n : ℝ) := by
  let k : ℝ := 2 * (Real.exp (5 * η) / (2 * η)) ^ 2 * (2 * (1 + Real.exp (5 * η)) ^ 2)
  let C₁ : ℝ := k * (2 * Real.exp (10 * η))
  let C₂ : ℝ := 2 * (15 + 6 * Real.exp (10 * η) / η ^ 2)
  refine ⟨C₁ + C₂, by positivity,
    fun {d n} hn {μ ν} _ _ hμ hν {Ω} _ {P} _ {X Y} hXm hYm hXp hYp hXi hYi hXY ↦ ?_⟩
  have hS_bd := abs_entropicCost_le_one hη hμ hν
  have hS_sq_int : Integrable (fun ω ↦ (empEntropicCost η (fun i ↦ X i ω) (fun j ↦ Y j ω) -
      entropicCost η μ ν) ^ 2) P :=
    (integrable_sq_of_ae_abs_le (((measurable_empEntropicCost (d := d) hn hη).comp
      ((Measurable.of_eval hXm).prodMk (Measurable.of_eval hYm))).sub measurable_const) (M := 2)
      (((ae_sample_ball hXm hXp hμ).and (ae_sample_ball hYm hYp hν)).mono fun ω ⟨hX, hY⟩ ↦ by
        change |empEntropicCost η (fun i ↦ X i ω) (fun j ↦ Y j ω) - entropicCost η μ ν| ≤ 2
        exact (abs_sub _ _).trans (by linarith [abs_empEntropicCost_le_one hn hη hX hY]))).1
  have hG_int := integrable_empDualGradNormSqStar_sample hn hη hμ hν hXm hYm hXp
  obtain ⟨hD_sq_int, hD_bd⟩ :=
    empDualObjMat_pop_sub_cost_sq_bound hn hη hμ hν hXm hYm hXp hYp hXi hYi hXY
  have hpt : (fun ω ↦ (empEntropicCost η (fun i ↦ X i ω) (fun j ↦ Y j ω) -
      entropicCost η μ ν) ^ 2) ≤ᵐ[P] fun ω ↦
      k * empDualGradNormSqStar η μ ν (fun i ↦ X i ω) (fun j ↦ Y j ω) +
        2 * (empDualObjMat η (pairCostMat (fun i ↦ X i ω) (fun j ↦ Y j ω))
          (fun i ↦ popDualPotentialF η μ ν (X i ω))
          (fun j ↦ popDualPotentialG η μ ν (Y j ω)) - entropicCost η μ ν) ^ 2 := by
    filter_upwards [ae_sample_ball hXm hXp hμ, ae_sample_ball hYm hYp hν] with ω hX hY
    set S_n := empEntropicCost η (fun i ↦ X i ω) (fun j ↦ Y j ω)
    set D_n := empDualObjMat η (pairCostMat (fun i ↦ X i ω) (fun j ↦ Y j ω))
      (fun i ↦ popDualPotentialF η μ ν (X i ω)) (fun j ↦ popDualPotentialG η μ ν (Y j ω))
    set G_n := empDualGradNormSqStar η μ ν (fun i ↦ X i ω) (fun j ↦ Y j ω)
    have h1 := pow_le_pow_left₀ (empDualObjMat_sub_star_nonneg hn hη μ ν _ _)
      (empDualObjMat_sub_star_le hn hη hμ hν hX hY) 2
    have hG_le : G_n ≤ 2 * (1 + Real.exp (5 * η)) ^ 2 := empDualGradNormSqStar_le hn hη hμ hν hX
    have hG_nn : 0 ≤ G_n := empDualGradNormSqStar_nonneg η μ ν _ _
    have h3 : (Real.exp (5 * η) / (2 * η)) ^ 2 * G_n * G_n ≤
        (Real.exp (5 * η) / (2 * η)) ^ 2 * (2 * (1 + Real.exp (5 * η)) ^ 2) * G_n := by
      have : 0 ≤ (Real.exp (5 * η) / (2 * η)) ^ 2 * G_n := by positivity
      nlinarith
    have h_sq1 : 2 * (S_n - D_n) ^ 2 ≤ k * G_n := by
      dsimp only [k]; linarith [show ((Real.exp (5 * η) / (2 * η)) * G_n) ^ 2 =
        (Real.exp (5 * η) / (2 * η)) ^ 2 * G_n * G_n by ring]
    nlinarith [sq_nonneg ((S_n - D_n) - (D_n - entropicCost η μ ν))]
  have hmono := integral_mono_ae hS_sq_int ((hG_int.const_mul k).add (hD_sq_int.const_mul 2)) hpt
  have h1 := integral_add (hG_int.const_mul k) (hD_sq_int.const_mul 2)
  dsimp only [Pi.add_apply] at h1 hmono
  rw [h1, integral_const_mul, integral_const_mul] at hmono
  have hgrad := integral_empDualGradNormSqStar_le hn hη hμ hν hXm hYm hXp hYp hXi hYi hXY
  refine hmono.trans ((add_le_add (mul_le_mul_of_nonneg_left hgrad (by positivity))
    (mul_le_mul_of_nonneg_left hD_bd (by positivity))).trans_eq ?_)
  dsimp only [C₁, C₂]; ring

/-- High-probability deviation bound for the empirical entropic optimal transport cost: for every
`η > 0`, there exists `C > 0` depending only on `η` such that for all `t > 0`, with probability at
least `1 - 6 * exp (-t)`, `|S_n - S| ≤ C * (t / n + √(t / n))`. -/
theorem sampleComplexity_cost_tail {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ {d n : ℕ}, 0 < n →
      ∀ {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
        [IsProbabilityMeasure ν], (∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) → (∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {X Y : Fin n → Ω → EuclideanSpace ℝ (Fin d)},
          (∀ i, Measurable (X i)) → (∀ j, Measurable (Y j)) → (∀ i, P.map (X i) = μ) →
          (∀ j, P.map (Y j) = ν) → iIndepFun X P → iIndepFun Y P →
          IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P → ∀ {t : ℝ}, 0 < t →
            1 - 6 * Real.exp (-t) ≤ P.real {ω |
                |empEntropicCost η (fun i ↦ X i ω) (fun j ↦ Y j ω) - entropicCost η μ ν| ≤
                  C * (t / (n : ℝ) + Real.sqrt (t / (n : ℝ)))} ∧
              P.real {ω | C * (t / (n : ℝ) + Real.sqrt (t / (n : ℝ))) <
                  |empEntropicCost η (fun i ↦ X i ω) (fun j ↦ Y j ω) -
                    entropicCost η μ ν|} ≤ 6 * Real.exp (-t) := by
  let C₁ : ℝ := (Real.exp (5 * η) / (2 * η)) * (16 * (1 + Real.exp (5 * η)) ^ 2)
  let M_tot : ℝ := 3 + η⁻¹ * (1 + Real.exp (5 * η))
  let C : ℝ := max C₁ (Real.sqrt 2 * M_tot)
  refine ⟨C, lt_of_lt_of_le (by positivity : 0 < C₁) (le_max_left _ _),
    fun {d n} hn {μ ν} _ _ hμ hν {Ω} _ {P} _ {X Y} hXm hYm hXp hYp hXi hYi hXY {t} ht ↦ ?_⟩
  have ha_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      costScorePop η μ ν z - entropicCost η μ ν) :=
    (measurable_costScorePop η μ ν).sub measurable_const
  have ha_mean : ∫ z, (costScorePop η μ ν z - entropicCost η μ ν) ∂μ.prod ν = 0 := by
    rw [integral_sub (integrable_costScorePop hη hμ hν) (integrable_const _),
      integral_costScorePop_eq hη hμ hν, integral_const, probReal_univ, smul_eq_mul, one_mul,
      sub_self]
  have hS_bd := abs_entropicCost_le_one hη hμ hν
  have ha_bd : ∀ᵐ z ∂μ.prod ν, |costScorePop η μ ν z - entropicCost η μ ν| ≤ M_tot :=
    (Measure.quasiMeasurePreserving_fst.ae hμ).mono fun z hz ↦ (abs_sub _ _).trans (by
      have hcz := abs_costScorePop_le_of_ball (v := z.2) hη hμ hν hz
      dsimp only [M_tot]; linarith)
  have hU_tail := measureReal_abs_empiricalProduct_avg_gt_le hn ha_meas
    (by positivity : 0 ≤ M_tot) ha_bd ha_mean hXm hYm hXp hYp hXi hYi hXY ht
  have hG_tail :=
    measureReal_empDualGradNormSqMat_gt_le hn hη hμ hν hXm hYm hXp hYp hXi hYi hXY ht
  let A := {ω | 16 * (1 + Real.exp (5 * η)) ^ 2 * t / (n : ℝ) <
    empDualGradNormSqMat η (fun i j ↦ ‖X i ω - Y j ω‖ ^ 2)
      (fun i ↦ popDualPotentialF η μ ν (X i ω)) (fun j ↦ popDualPotentialG η μ ν (Y j ω))}
  let B := {ω | Real.sqrt (2 * t / (n : ℝ)) * M_tot <
    |(n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
      (costScorePop η μ ν (X i ω, Y j ω) - entropicCost η μ ν)|}
  let N_null := {ω | ¬ (∀ i, ‖X i ω‖ ≤ 1 / 2) ∨ ¬ (∀ j, ‖Y j ω‖ ≤ 1 / 2)}
  have hN_null : P.real N_null = 0 := measureReal_not_sample_ball_eq_zero hμ hν hXm hYm hXp hYp
  let G := {ω | |empEntropicCost η (fun i ↦ X i ω) (fun j ↦ Y j ω) - entropicCost η μ ν| ≤
    C * (t / (n : ℝ) + Real.sqrt (t / (n : ℝ)))}
  have hG_meas : MeasurableSet G :=
    measurableSet_le (continuous_abs.measurable.comp
      (((measurable_empEntropicCost (d := d) hn hη).comp
        ((Measurable.of_eval hXm).prodMk (Measurable.of_eval hYm))).sub measurable_const))
      measurable_const
  have hsub : Gᶜ ⊆ A ∪ B ∪ N_null := fun ω hω ↦ by
    simp only [Set.mem_compl_iff, G, Set.mem_ofPred_eq, not_le] at hω
    by_cases hball : (∀ i, ‖X i ω‖ ≤ 1 / 2) ∧ (∀ j, ‖Y j ω‖ ≤ 1 / 2)
    · by_contra hnot
      simp only [Set.mem_union, A, B, N_null, Set.mem_ofPred_eq, not_or, not_lt, not_not] at hnot
      rcases hnot with ⟨⟨hA, hB⟩, -⟩
      set S_n := empEntropicCost η (fun i ↦ X i ω) (fun j ↦ Y j ω)
      set D_n := empDualObjMat η (pairCostMat (fun i ↦ X i ω) (fun j ↦ Y j ω))
        (fun i ↦ popDualPotentialF η μ ν (X i ω)) (fun j ↦ popDualPotentialG η μ ν (Y j ω))
      have h_pl : |S_n - D_n| ≤ C₁ * (t / (n : ℝ)) := by
        rw [abs_of_nonneg (empDualObjMat_sub_star_nonneg hn hη μ ν _ _)]
        exact ((empDualObjMat_sub_star_le hn hη hμ hν hball.1 hball.2).trans
          (mul_le_mul_of_nonneg_left hA (by positivity))).trans_eq (by dsimp only [C₁]; ring)
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hD_diff : D_n - entropicCost η μ ν = (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
          (costScorePop η μ ν (X i ω, Y j ω) - entropicCost η μ ν) := by
        dsimp only [D_n]; rw [empDualObjMat_pop_eq hn hη μ ν]
        simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub]; field_simp [hn0]
      have h_sqrt : Real.sqrt (2 * t / (n : ℝ)) * M_tot =
          Real.sqrt 2 * M_tot * Real.sqrt (t / (n : ℝ)) := by
        rw [show 2 * t / (n : ℝ) = 2 * (t / (n : ℝ)) by ring, Real.sqrt_mul (by norm_num)]; ring
      have h_u : |D_n - entropicCost η μ ν| ≤ Real.sqrt 2 * M_tot * Real.sqrt (t / (n : ℝ)) := by
        rw [hD_diff, ← h_sqrt]; exact hB
      have h_tri : |S_n - entropicCost η μ ν| ≤ C * (t / (n : ℝ) + Real.sqrt (t / (n : ℝ))) :=
        (abs_sub_le S_n D_n (entropicCost η μ ν)).trans <| (add_le_add h_pl h_u).trans <|
          (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))).trans_eq
          (by ring)
      exact absurd h_tri (not_le_of_gt hω)
    · exact Or.inr (by simp only [N_null, Set.mem_ofPred_eq]; tauto)
  have hres := union_three_bad_le hG_meas hsub hG_tail hU_tail (le_of_eq hN_null)
  rw [show 4 * Real.exp (-t) + 2 * Real.exp (-t) + 0 = 6 * Real.exp (-t) by ring] at hres
  refine ⟨hres.1, ?_⟩
  have hcompl : {ω | C * (t / (n : ℝ) + Real.sqrt (t / (n : ℝ))) <
      |empEntropicCost η (fun i ↦ X i ω) (fun j ↦ Y j ω) - entropicCost η μ ν|} = Gᶜ := by
    ext ω; simp [G]
  rw [hcompl]; exact hres.2

end CostSampleComplexity

end Papers.arxiv_2206_13472
