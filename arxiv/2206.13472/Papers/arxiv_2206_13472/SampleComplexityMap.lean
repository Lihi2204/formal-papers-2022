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

public import Papers.arxiv_2206_13472.StabilityCore

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2206_13472.TailBounds
import all Papers.arxiv_2206_13472.EmpiricalDual

/-!
# Entropic Barycentric Map Sample Complexity and Shared Stability Helpers

Shared measure, measurability, potential, and density stability infrastructure for entropic
optimal transport (`arXiv:2206.13472`), together with Theorem 3 (`thm:sample_complexity_map`) for
the empirical entropic barycentric map `b_n`:
- MSE bound `E[‖b_n - b_⋆‖_{L²(μ)}²] ≤ C / n` (`sampleComplexity_map_mse`).
- High-probability `1 - 8 * exp (-t)` bound `‖b_n - b_⋆‖_{L²(μ)}² ≤ C * t / n`
  (`sampleComplexity_map_tail`).

## Main declarations

* Helpers: `avg_le_of_le'`, `cs_avg_sq`, `integrable_sq_of_ae_abs_le`, `integral_prod_fst`,
  `integral_prod_snd`, `ae_sample_ball`, `measureReal_not_sample_ball_eq_zero`,
  `union_three_bad_le`, `union_four_bad_le`, `measurable_empPotF_comp`, `measurable_empPotG_comp`,
  `measurable_empDensity_comp`, `measurable_empBarycentricMap_comp`.
* Potential & density stability: `integrable_empDualGradNormSqStar_sample`,
  `empPotVecG_sub_barGStar_sq_le_grad`, `empPotVecF_sub_barFStar_sq_le_grad`,
  `integrable_empPotF_sub_barFStar_sq_mu`, `integrable_empPotG_sub_barGStar_sq_nu`,
  `empDualPotentialF_L2_le_of_kernel_and_empG`, `empDualPotentialG_L2_le_of_kernel_and_empF`,
  `extendedControl_F_tail`, `extendedControl_G_tail`,
  `density_sub_pop_sq_le`, `integrable_integral_empPotF_sub_barFStar_sq`,
  `integrable_integral_empPotG_sub_barGStar_sq`, `integrable_empPotVecG_sub_barGStar_sq`,
  `integrable_empPotVecF_sub_barFStar_sq`, `integral_empPotVecG_sub_barGStar_sq_le`,
  `integral_empPotVecF_sub_barFStar_sq_le`, `integral_L2_empPotF_sub_barFStar_le`,
  `integral_L2_empPotG_sub_barGStar_le`.
* Theorem 3 (`thm:sample_complexity_map`): `sampleComplexity_map_mse`, `sampleComplexity_map_tail`.

## Source correspondence

* `main.tex`: Section 3.1 (`\label{thm:sample_complexity_map}`),
  Section 4.2, Appendix A.2 (`\label{lem:extended_control}`),
  Appendix A.4 (`\label{subsec:proof_maps_full}`).
-/

public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2206_13472

variable {d : ℕ}
local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

/-! ### 1. General Measure, Averaging, and Measurability Helpers -/

section Helpers

variable {n : ℕ}

/-- Uniform upper bound on a finite sample average of length `n > 0`. -/
lemma avg_le_of_le' (hn : 0 < n) {C : ℝ} {f : Fin n → ℝ} (hf : ∀ j, f j ≤ C) :
    (n : ℝ)⁻¹ * ∑ j, f j ≤ C := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hf j)
    (by positivity)).trans_eq ?_
  simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn0]

/-- Cauchy–Schwarz for finite averages: `(n⁻¹ ∑ j f j) ^ 2 ≤ n⁻¹ ∑ j f j ^ 2`. -/
lemma cs_avg_sq (hn : 0 < n) (f : Fin n → ℝ) :
    ((n : ℝ)⁻¹ * ∑ j : Fin n, f j) ^ 2 ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, f j ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f)
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by field_simp [hn0])

/-- Square integrability and second-moment bound from an a.e. uniform bound `|f a| ≤ M`. -/
lemma integrable_sq_of_ae_abs_le {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    [IsProbabilityMeasure ρ] {f : α → ℝ} (hf : Measurable f) {M : ℝ}
    (hbd : ∀ᵐ a ∂ρ, |f a| ≤ M) :
    Integrable (fun a ↦ f a ^ 2) ρ ∧ ∫ a, f a ^ 2 ∂ρ ≤ M ^ 2 := by
  have h2 : ∀ᵐ a ∂ρ, f a ^ 2 ≤ M ^ 2 :=
    hbd.mono fun _ ha ↦ by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hint : Integrable (fun a ↦ f a ^ 2) ρ :=
    Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable (M ^ 2) <|
      h2.mono fun _ h ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)]
  exact ⟨hint, (integral_mono_ae hint (integrable_const (M ^ 2)) h2).trans_eq (by simp)⟩

/-- Integrating a measurable function of the first coordinate over a product probability measure. -/
lemma integral_prod_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν] {f : α → ℝ}
    (hf : Measurable f) : ∫ z : α × β, f z.1 ∂μ.prod ν = ∫ x, f x ∂μ := by
  conv_rhs => rw [← (measurePreserving_fst (μ := μ) (ν := ν)).map_eq]
  exact (integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable).symm

/-- Integrating a measurable function of the second coordinate over a product measure. -/
lemma integral_prod_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [SFinite ν] {g : β → ℝ}
    (hg : Measurable g) : ∫ z : α × β, g z.2 ∂μ.prod ν = ∫ y, g y ∂ν := by
  conv_rhs => rw [← (measurePreserving_snd (μ := μ) (ν := ν)).map_eq]
  exact (integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable).symm

/-- Almost surely all `n` i.i.d. samples from a measure on the `1 / 2`-ball lie in it. -/
lemma ae_sample_ball {μ : Measure ℝᵈ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin n → Ω → ℝᵈ} (hXm : ∀ i, Measurable (X i)) (hXp : ∀ i, P.map (X i) = μ)
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) : ∀ᵐ ω ∂P, ∀ i : Fin n, ‖X i ω‖ ≤ 1 / 2 :=
  ae_all_iff.mpr fun i ↦
    (⟨hXm i, hXp i⟩ : MeasurePreserving (X i) P μ).quasiMeasurePreserving.ae hμ

/-- The event that some sample point falls outside the `1 / 2`-ball has `P.real` measure 0. -/
lemma measureReal_not_sample_ball_eq_zero {μ ν : Measure ℝᵈ}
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

/-- Three-event union bound for `P.real G` and `P.real Gᶜ`. -/
lemma union_three_bad_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B C G : Set Ω} {a b c : ℝ} (hG : MeasurableSet G)
    (hsub : Gᶜ ⊆ A ∪ B ∪ C) (hA : P.real A ≤ a) (hB : P.real B ≤ b) (hC : P.real C ≤ c) :
    1 - (a + b + c) ≤ P.real G ∧ P.real Gᶜ ≤ a + b + c := by
  have hbad : P.real Gᶜ ≤ a + b + c := (measureReal_mono hsub).trans
    ((measureReal_union_le (A ∪ B) C).trans
      (add_le_add ((measureReal_union_le A B).trans (add_le_add hA hB)) hC))
  rw [probReal_compl_eq_one_sub hG] at hbad ⊢; exact ⟨by linarith, hbad⟩

/-- Four-event union bound for `P.real G` and `P.real Gᶜ`. -/
lemma union_four_bad_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B C D G : Set Ω} {a b c d : ℝ} (hG : MeasurableSet G)
    (hsub : Gᶜ ⊆ A ∪ B ∪ C ∪ D) (hA : P.real A ≤ a) (hB : P.real B ≤ b)
    (hC : P.real C ≤ c) (hD : P.real D ≤ d) :
    1 - (a + b + c + d) ≤ P.real G ∧ P.real Gᶜ ≤ a + b + c + d := by
  have hbad : P.real Gᶜ ≤ a + b + c + d := (measureReal_mono hsub).trans
    ((measureReal_union_le (A ∪ B ∪ C) D).trans
      (add_le_add ((measureReal_union_le (A ∪ B) C).trans
        (add_le_add ((measureReal_union_le A B).trans (add_le_add hA hB)) hC)) hD))
  rw [probReal_compl_eq_one_sub hG] at hbad ⊢; exact ⟨by linarith, hbad⟩

/-- Composition measurability of `empDualPotentialF`. -/
lemma measurable_empPotF_comp {α : Type*} [MeasurableSpace α] (η : ℝ)
    {x y : α → Fin n → ℝᵈ} {u : α → ℝᵈ}
    (hx : Measurable x) (hy : Measurable y) (hu : Measurable u) :
    Measurable fun a ↦ empDualPotentialF η (x a) (y a) (u a) := by
  simpa only [Function.comp_def] using
    (measurable_empDualPotentialF (d := d) (n := n) η).comp ((hx.prodMk hy).prodMk hu)

/-- Composition measurability of `empDualPotentialG`. -/
lemma measurable_empPotG_comp {α : Type*} [MeasurableSpace α] (η : ℝ)
    {x y : α → Fin n → ℝᵈ} {v : α → ℝᵈ}
    (hx : Measurable x) (hy : Measurable y) (hv : Measurable v) :
    Measurable fun a ↦ empDualPotentialG η (x a) (y a) (v a) := by
  simpa only [Function.comp_def] using
    (measurable_empDualPotentialG (d := d) (n := n) η).comp ((hx.prodMk hy).prodMk hv)

/-- Composition measurability of `empDensity`. -/
lemma measurable_empDensity_comp {α : Type*} [MeasurableSpace α] (η : ℝ)
    {x y : α → Fin n → ℝᵈ} {u v : α → ℝᵈ}
    (hx : Measurable x) (hy : Measurable y) (hu : Measurable u) (hv : Measurable v) :
    Measurable fun a ↦ empDensity η (x a) (y a) (u a) (v a) := by
  simpa only [Function.comp_def] using
    (measurable_empDensity (d := d) (n := n) η).comp ((hx.prodMk hy).prodMk (hu.prodMk hv))

/-- Composition measurability of `empBarycentricMap`. -/
lemma measurable_empBarycentricMap_comp {α : Type*} [MeasurableSpace α] (η : ℝ)
    {x y : α → Fin n → ℝᵈ} {u : α → ℝᵈ}
    (hx : Measurable x) (hy : Measurable y) (hu : Measurable u) :
    Measurable fun a ↦ empBarycentricMap η (x a) (y a) (u a) := by
  simpa only [Function.comp_def] using
    (measurable_empBarycentricMap (d := d) (n := n) η).comp ((hx.prodMk hy).prodMk hu)

end Helpers

/-! ### 2. Shared Potential & Density Stability Helpers -/

section PotentialStabilityHelpers

variable {n : ℕ}

/-- Integrability of `empDualGradNormSqStar` for samples on the `1 / 2`-ball. -/
lemma integrable_empDualGradNormSqStar_sample (hn : 0 < n) {η : ℝ} (hη : 0 < η)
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

/-- Empirical `L²(νₙ)` error of `empPotVecG - barGStar` bounded by `empDualGradNormSqStar`. -/
lemma empPotVecG_sub_barGStar_sq_le_grad (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) {x y : Fin n → ℝᵈ}
    (hx : ∀ i, ‖x i‖ ≤ 1 / 2) (hy : ∀ j, ‖y j‖ ≤ 1 / 2) :
    (n : ℝ)⁻¹ * ∑ j : Fin n, (empPotVecG η x y j - barGStar η μ ν y (y j)) ^ 2 ≤
      (Real.exp (10 * η) / η ^ 2) * empDualGradNormSqStar η μ ν x y := by
  refine le_trans ?_ (empPairNormSq_sub_bar_le hn hη hμ hν hx hy)
  rw [empPairNormSq_def, empPairInner_def]; simp_rw [Pi.sub_apply, ← sq]
  exact le_add_of_nonneg_left (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Empirical `L²(μₙ)` error of `empPotVecF - barFStar` bounded by `empDualGradNormSqStar`. -/
lemma empPotVecF_sub_barFStar_sq_le_grad (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) {x y : Fin n → ℝᵈ}
    (hx : ∀ i, ‖x i‖ ≤ 1 / 2) (hy : ∀ j, ‖y j‖ ≤ 1 / 2) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, (empPotVecF η x y i - barFStar η μ ν y (x i)) ^ 2 ≤
      (Real.exp (10 * η) / η ^ 2) * empDualGradNormSqStar η μ ν x y := by
  refine le_trans ?_ (empPairNormSq_sub_bar_le hn hη hμ hν hx hy)
  rw [empPairNormSq_def, empPairInner_def]; simp_rw [Pi.sub_apply, ← sq]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private lemma pot_L2_le_of_ker_and_vec (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {ρ₀ ρ : Measure ℝᵈ} [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ρ]
    {pot : ℝᵈ → ℝ} (hpot_m : Measurable pot) (hpot_bd : ∀ z, pot z ≤ 1)
    {pts : Fin n → ℝᵈ} {empPot barPot : ℝᵈ → ℝ}
    (h_int : Integrable (fun u ↦ (empPot u - barPot u) ^ 2) ρ) {empVec barVec : Fin n → ℝ}
    (h_pt : ∀ᵐ u ∂ρ, |barPot u - empPot u| ≤
      (Real.exp (2 * η) / η) * |(n : ℝ)⁻¹ * ∑ j : Fin n,
          Real.exp (-η * ‖u - pts j‖ ^ 2 + η * pot (pts j)) -
        ∫ z, Real.exp (-η * ‖u - z‖ ^ 2 + η * pot z) ∂ρ₀| +
      Real.exp (5 * η) * ((n : ℝ)⁻¹ * ∑ j : Fin n, |barVec j - empVec j|)) :
    ∫ u, (empPot u - barPot u) ^ 2 ∂ρ ≤
      2 * (Real.exp (2 * η) / η) ^ 2 * ∫ u, ((n : ℝ)⁻¹ * ∑ j : Fin n,
          Real.exp (-η * ‖u - pts j‖ ^ 2 + η * pot (pts j)) -
        ∫ z, Real.exp (-η * ‖u - z‖ ^ 2 + η * pot z) ∂ρ₀) ^ 2 ∂ρ +
      2 * Real.exp (10 * η) * ((n : ℝ)⁻¹ * ∑ j : Fin n, (empVec j - barVec j) ^ 2) := by
  have hk_bd (u z : ℝᵈ) : 0 ≤ Real.exp (-η * ‖u - z‖ ^ 2 + η * pot z) ∧
      Real.exp (-η * ‖u - z‖ ^ 2 + η * pot z) ≤ Real.exp η :=
    ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖u - z‖, hpot_bd z])⟩
  have hk : Measurable (fun q : ℝᵈ × ℝᵈ ↦ Real.exp (-η * ‖q.1 - q.2‖ ^ 2 + η * pot q.2)) :=
    Real.measurable_exp.comp ((measurable_const.mul
      ((measurable_fst.sub measurable_snd).norm.pow_const 2)).add
      (measurable_const.mul (hpot_m.comp measurable_snd)))
  have hmK : Measurable (fun u ↦ ((n : ℝ)⁻¹ * ∑ j : Fin n,
      Real.exp (-η * ‖u - pts j‖ ^ 2 + η * pot (pts j)) -
      ∫ z, Real.exp (-η * ‖u - z‖ ^ 2 + η * pot z) ∂ρ₀) ^ 2) :=
    ((measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      hk.comp (measurable_id.prodMk measurable_const))).sub
      hk.stronglyMeasurable.integral_prod_right'.measurable).pow_const 2
  have hintK : Integrable (fun u ↦ ((n : ℝ)⁻¹ * ∑ j : Fin n,
      Real.exp (-η * ‖u - pts j‖ ^ 2 + η * pot (pts j)) -
      ∫ z, Real.exp (-η * ‖u - z‖ ^ 2 + η * pot z) ∂ρ₀) ^ 2) ρ := by
    refine Integrable.of_bound hmK.aestronglyMeasurable (4 * Real.exp (2 * η)) <|
      ae_of_all _ fun u ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    have hsum_le := avg_le_of_le' hn fun j ↦ (hk_bd u (pts j)).2
    have hsum_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ j : Fin n,
        Real.exp (-η * ‖u - pts j‖ ^ 2 + η * pot (pts j)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ (hk_bd u (pts j)).1)
    have hk_int : Integrable (fun z ↦ Real.exp (-η * ‖u - z‖ ^ 2 + η * pot z)) ρ₀ :=
      Integrable.of_bound (hk.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Real.exp η) (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (hk_bd u z).1]; exact (hk_bd u z).2)
    have hint_le : ∫ z, Real.exp (-η * ‖u - z‖ ^ 2 + η * pot z) ∂ρ₀ ≤ Real.exp η :=
      (integral_mono_ae hk_int (integrable_const (Real.exp η))
        (ae_of_all _ fun z ↦ (hk_bd u z).2)).trans_eq (by simp)
    have hint_nn : 0 ≤ ∫ z, Real.exp (-η * ‖u - z‖ ^ 2 + η * pot z) ∂ρ₀ :=
      integral_nonneg fun _ ↦ (Real.exp_pos _).le
    have hab : |(n : ℝ)⁻¹ * ∑ j : Fin n, Real.exp (-η * ‖u - pts j‖ ^ 2 + η * pot (pts j)) -
        ∫ z, Real.exp (-η * ‖u - z‖ ^ 2 + η * pot z) ∂ρ₀| ≤ 2 * Real.exp η :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact (pow_le_pow_left₀ (abs_nonneg _) hab 2).trans_eq <| by
      rw [mul_pow, ← Real.exp_nat_mul]; norm_num
  let cVec := (n : ℝ)⁻¹ * ∑ j : Fin n, (empVec j - barVec j) ^ 2
  have hpt : (fun u ↦ (empPot u - barPot u) ^ 2) ≤ᵐ[ρ] fun u ↦
      2 * (Real.exp (2 * η) / η) ^ 2 * ((n : ℝ)⁻¹ * ∑ j : Fin n,
        Real.exp (-η * ‖u - pts j‖ ^ 2 + η * pot (pts j)) -
        ∫ z, Real.exp (-η * ‖u - z‖ ^ 2 + η * pot z) ∂ρ₀) ^ 2 +
      2 * Real.exp (10 * η) * cVec :=
    h_pt.mono fun u hu ↦ by
      rw [abs_sub_comm] at hu
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hu 2; rw [sq_abs] at hsq
      have hcs : ((n : ℝ)⁻¹ * ∑ j : Fin n, |barVec j - empVec j|) ^ 2 ≤ cVec :=
        (cs_avg_sq hn fun j ↦ |barVec j - empVec j|).trans_eq <| by
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [sq_abs, sub_sq_comm]
      have hexp : (Real.exp (5 * η)) ^ 2 = Real.exp (10 * η) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      set K := |(n : ℝ)⁻¹ * ∑ j : Fin n, Real.exp (-η * ‖u - pts j‖ ^ 2 + η * pot (pts j)) -
        ∫ z, Real.exp (-η * ‖u - z‖ ^ 2 + η * pot z) ∂ρ₀|
      set G := (n : ℝ)⁻¹ * ∑ j : Fin n, |barVec j - empVec j|
      have h2 : (empPot u - barPot u) ^ 2 ≤
          2 * (Real.exp (2 * η) / η) ^ 2 * K ^ 2 + 2 * Real.exp (10 * η) * G ^ 2 := by
        nlinarith [sq_nonneg ((Real.exp (2 * η) / η) * K - Real.exp (5 * η) * G),
          show ((Real.exp (2 * η) / η) * K) ^ 2 = (Real.exp (2 * η) / η) ^ 2 * K ^ 2 by ring,
          show (Real.exp (5 * η) * G) ^ 2 = Real.exp (10 * η) * G ^ 2 by rw [mul_pow, hexp]]
      calc (empPot u - barPot u) ^ 2
          ≤ 2 * (Real.exp (2 * η) / η) ^ 2 * K ^ 2 + 2 * Real.exp (10 * η) * G ^ 2 := h2
        _ ≤ 2 * (Real.exp (2 * η) / η) ^ 2 * K ^ 2 + 2 * Real.exp (10 * η) * cVec :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hcs (by positivity))
        _ = _ := by rw [sq_abs]
  have hint_le := integral_mono_ae h_int
    ((hintK.const_mul _).add (integrable_const (2 * Real.exp (10 * η) * cVec))) hpt
  have h1 := integral_add (hintK.const_mul (2 * (Real.exp (2 * η) / η) ^ 2))
    (integrable_const (2 * Real.exp (10 * η) * cVec))
  dsimp only [Pi.add_apply] at h1 hint_le
  rw [h1, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hint_le
  exact hint_le

private lemma sq_sub_le_sq_sum {a b M N : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ N) :
    (a - b) ^ 2 ≤ (M + N) ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub a b).trans (add_le_add ha hb)) 2

/-- `μ`-integrability of `(empDualPotentialF η x y u - barFStar η μ ν y u) ^ 2`. -/
lemma integrable_empPotF_sub_barFStar_sq_mu (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) {x y : Fin n → ℝᵈ}
    (hx : ∀ i, ‖x i‖ ≤ 1 / 2) (hy : ∀ j, ‖y j‖ ≤ 1 / 2) :
    Integrable (fun u ↦ (empDualPotentialF η x y u - barFStar η μ ν y u) ^ 2) μ := by
  refine Integrable.of_bound
    (((measurable_empPotF_comp η measurable_const measurable_const measurable_id).sub
      ((measurable_barFStar η μ ν).comp (measurable_const.prodMk measurable_id))).pow_const
      2).aestronglyMeasurable 16 (hμ.mono fun u hu ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (sq_sub_le_sq_sum (abs_empDualPotentialF_le_two hn hη hx hy hu)
    (abs_barFStar_le_two hη hμ hν y hu)).trans (by norm_num)

/-- `ν`-integrability of `(empDualPotentialG η x y v - barGStar η μ ν y v) ^ 2`. -/
lemma integrable_empPotG_sub_barGStar_sq_nu (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} [IsProbabilityMeasure ν] (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {x y : Fin n → ℝᵈ} (hx : ∀ i, ‖x i‖ ≤ 1 / 2) (hy : ∀ j, ‖y j‖ ≤ 1 / 2) :
    Integrable (fun v ↦ (empDualPotentialG η x y v - barGStar η μ ν y v) ^ 2) ν := by
  refine Integrable.of_bound
    (((measurable_empPotG_comp η measurable_const measurable_const measurable_id).sub
      ((measurable_barGStar η μ ν).comp (measurable_const.prodMk measurable_id))).pow_const
      2).aestronglyMeasurable 16 (hν.mono fun v hv ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (sq_sub_le_sq_sum (abs_empDualPotentialG_le_two hn hη hx hy hv)
    (abs_barGStar_le_two η μ ν y v)).trans (by norm_num)

/-- Pointwise-in-sample `L²(μ)` bound for `f_n - barFStar` via kernel and `g_n - barGStar`. -/
lemma empDualPotentialF_L2_le_of_kernel_and_empG (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) {x y : Fin n → ℝᵈ}
    (hx : ∀ i, ‖x i‖ ≤ 1 / 2) (hy : ∀ j, ‖y j‖ ≤ 1 / 2) :
    ∫ u, (empDualPotentialF η x y u - barFStar η μ ν y u) ^ 2 ∂μ ≤
      2 * (Real.exp (2 * η) / η) ^ 2 * ∫ u, ((n : ℝ)⁻¹ * ∑ j : Fin n,
          Real.exp (-η * ‖u - y j‖ ^ 2 + η * popDualPotentialG η μ ν (y j)) -
        ∫ y', Real.exp (-η * ‖u - y'‖ ^ 2 + η * popDualPotentialG η μ ν y') ∂ν) ^ 2 ∂μ +
      2 * Real.exp (10 * η) *
        ((n : ℝ)⁻¹ * ∑ j : Fin n, (empPotVecG η x y j - barGStar η μ ν y (y j)) ^ 2) :=
  pot_L2_le_of_ker_and_vec hn hη (measurable_popDualPotentialG η μ ν)
    (fun z ↦ (abs_le.mp (abs_popDualPotentialG_le_one η μ ν z)).2)
    (integrable_empPotF_sub_barFStar_sq_mu hn hη hμ hν hx hy)
    (hμ.mono fun _ hu ↦ abs_barFStar_sub_empDualPotentialF_le hn hη hν hx hy hu)

/-- Pointwise-in-sample `L²(ν)` bound for `g_n - barGStar` via kernel and `f_n - barFStar`. -/
lemma empDualPotentialG_L2_le_of_kernel_and_empF (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) {x y : Fin n → ℝᵈ}
    (hx : ∀ i, ‖x i‖ ≤ 1 / 2) (hy : ∀ j, ‖y j‖ ≤ 1 / 2) :
    ∫ v, (empDualPotentialG η x y v - barGStar η μ ν y v) ^ 2 ∂ν ≤
      2 * (Real.exp (2 * η) / η) ^ 2 * ∫ v, ((n : ℝ)⁻¹ * ∑ i : Fin n,
          Real.exp (-η * ‖x i - v‖ ^ 2 + η * popDualPotentialF η μ ν (x i)) -
        ∫ x', Real.exp (-η * ‖x' - v‖ ^ 2 + η * popDualPotentialF η μ ν x') ∂μ) ^ 2 ∂ν +
      2 * Real.exp (10 * η) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, (empPotVecF η x y i - barFStar η μ ν y (x i)) ^ 2) := by
  let potX : ℝᵈ → ℝ := fun z ↦ if ‖z‖ ≤ 1 / 2 then popDualPotentialF η μ ν z else 0
  have hpot_x (z : ℝᵈ) : potX z ≤ 1 := by
    dsimp only [potX]; split_ifs with hz
    · exact popDualPotentialF_le_one hη hμ hν hz
    · norm_num
  have hsum_eq (v : ℝᵈ) : ∑ i : Fin n, Real.exp (-η * ‖v - x i‖ ^ 2 + η * potX (x i)) =
      ∑ i : Fin n, Real.exp (-η * ‖x i - v‖ ^ 2 + η * popDualPotentialF η μ ν (x i)) :=
    Finset.sum_congr rfl fun i _ ↦ by simp only [potX, hx i, ↓reduceIte, norm_sub_rev]
  have hint_eq (v : ℝᵈ) : ∫ x', Real.exp (-η * ‖v - x'‖ ^ 2 + η * potX x') ∂μ =
      ∫ x', Real.exp (-η * ‖x' - v‖ ^ 2 + η * popDualPotentialF η μ ν x') ∂μ :=
    integral_congr_ae (hμ.mono fun x' hx' ↦ by
      dsimp only; simp only [potX, hx', ↓reduceIte, norm_sub_rev])
  have hres := pot_L2_le_of_ker_and_vec hn hη (Measurable.ite
      (isClosed_le continuous_norm continuous_const).measurableSet
      (measurable_popDualPotentialF η μ ν) measurable_const) hpot_x
    (integrable_empPotG_sub_barGStar_sq_nu hn hη hν hx hy)
    ((abs_barGStar_sub_empDualPotentialG_le hn hη hμ hν hx hy).mono fun v hv ↦ by
      simpa only [← hsum_eq v, ← hint_eq v, norm_sub_rev v] using hv)
  rw [show (fun v ↦ ((n : ℝ)⁻¹ * ∑ i : Fin n,
      Real.exp (-η * ‖v - x i‖ ^ 2 + η * potX (x i)) -
      ∫ x', Real.exp (-η * ‖v - x'‖ ^ 2 + η * potX x') ∂μ) ^ 2) = fun v ↦
      ((n : ℝ)⁻¹ * ∑ i : Fin n, Real.exp (-η * ‖x i - v‖ ^ 2 + η * popDualPotentialF η μ ν (x i)) -
      ∫ x', Real.exp (-η * ‖x' - v‖ ^ 2 + η * popDualPotentialF η μ ν x') ∂μ) ^ 2 by
    ext v; rw [hsum_eq v, hint_eq v]] at hres
  exact hres

private lemma extendedControl_prob_of_subset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G B N_null : Set Ω} (hG_meas : MeasurableSet G)
    (hsub : Gᶜ ⊆ B ∪ N_null) {t : ℝ} (hB : P.real B ≤ 2 * Real.exp (-t))
    (hN_null : P.real N_null = 0) :
    1 - 2 * Real.exp (-t) ≤ P.real G ∧ P.real Gᶜ ≤ 2 * Real.exp (-t) := by
  have hbad : P.real Gᶜ ≤ 2 * Real.exp (-t) := by
    have hm : P.real Gᶜ ≤ P.real (B ∪ N_null) := measureReal_mono hsub
    have hu : P.real (B ∪ N_null) ≤ P.real B + P.real N_null := measureReal_union_le B N_null
    linarith
  have hgood : 1 - 2 * Real.exp (-t) ≤ P.real G := by
    have hcomp : P.real Gᶜ = 1 - P.real G := by
      rw [measureReal_compl hG_meas, probReal_univ]
    linarith
  exact ⟨hgood, hbad⟩

/-- **Lemma 20 (`lem:extended_control`, `Y` side)**: for any `t > 0` and fixed `x` in the
`1 / 2`-ball, with probability at least `1 - 2 * exp (-t)` over `Y`,
`‖\bar f_\star - f_n‖_{L²(μ)}² ≤ C * (‖\bar g_\star - g_n‖_{L²(ν_n)}² + t / n)`. -/
theorem extendedControl_F_tail {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ {d n : ℕ}, 0 < n →
      ∀ {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
        [IsProbabilityMeasure ν], (∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) → (∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) →
        ∀ {x : Fin n → EuclideanSpace ℝ (Fin d)}, (∀ i, ‖x i‖ ≤ 1 / 2) →
          ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
            {Y : Fin n → Ω → EuclideanSpace ℝ (Fin d)},
            (∀ j, Measurable (Y j)) → (∀ j, P.map (Y j) = ν) → iIndepFun Y P →
            ∀ {t : ℝ}, 0 < t →
              1 - 2 * Real.exp (-t) ≤ P.real {ω |
                  ∫ u, (empDualPotentialF η x (fun j ↦ Y j ω) u -
                    barFStar η μ ν (fun j ↦ Y j ω) u) ^ 2 ∂μ ≤
                    C * ((n : ℝ)⁻¹ * ∑ j : Fin n,
                      (empPotVecG η x (fun j ↦ Y j ω) j -
                        barGStar η μ ν (fun j ↦ Y j ω) (Y j ω)) ^ 2 + t / (n : ℝ))} ∧
                P.real {ω | C * ((n : ℝ)⁻¹ * ∑ j : Fin n,
                    (empPotVecG η x (fun j ↦ Y j ω) j -
                      barGStar η μ ν (fun j ↦ Y j ω) (Y j ω)) ^ 2 + t / (n : ℝ)) <
                  ∫ u, (empDualPotentialF η x (fun j ↦ Y j ω) u -
                    barFStar η μ ν (fun j ↦ Y j ω) u) ^ 2 ∂μ} ≤ 2 * Real.exp (-t) := by
  let C : ℝ := max (2 * (Real.exp (2 * η) / η) ^ 2 * (32 * Real.exp (2 * η)))
    (2 * Real.exp (10 * η))
  have hC : 0 < C := lt_of_lt_of_le (by positivity : 0 < 2 * Real.exp (10 * η)) (le_max_right _ _)
  refine ⟨C, hC, fun {d n} hn {μ ν} _ _ hμ hν {x} hx {Ω} _ {P} _ {Y} hYm hYp hYi {t} ht ↦ ?_⟩
  have hker := measureReal_integral_kernelExpG_sq_gt_le (μ := μ) hn hη hYi hYm hYp ht
  let B := {ω | 32 * Real.exp (2 * η) * t / (n : ℝ) <
    ∫ u, ((n : ℝ)⁻¹ * ∑ j : Fin n,
        Real.exp (-η * ‖u - Y j ω‖ ^ 2 + η * popDualPotentialG η μ ν (Y j ω)) -
      ∫ y', Real.exp (-η * ‖u - y'‖ ^ 2 + η * popDualPotentialG η μ ν y') ∂ν) ^ 2 ∂μ}
  let N_null := {ω | ¬ ∀ j, ‖Y j ω‖ ≤ 1 / 2}
  have hN_null : P.real N_null = 0 := by
    rw [measureReal_def, ae_iff.mp (ae_sample_ball hYm hYp hν), ENNReal.toReal_zero]
  let G := {ω | ∫ u, (empDualPotentialF η x (fun j ↦ Y j ω) u -
      barFStar η μ ν (fun j ↦ Y j ω) u) ^ 2 ∂μ ≤
    C * ((n : ℝ)⁻¹ * ∑ j : Fin n, (empPotVecG η x (fun j ↦ Y j ω) j -
      barGStar η μ ν (fun j ↦ Y j ω) (Y j ω)) ^ 2 + t / (n : ℝ))}
  have hL_meas : Measurable fun ω ↦ ∫ u, (empDualPotentialF η x (fun j ↦ Y j ω) u -
      barFStar η μ ν (fun j ↦ Y j ω) u) ^ 2 ∂μ :=
    ((measurable_empPotF_comp η measurable_const
      ((Measurable.of_eval hYm).comp measurable_fst) measurable_snd).sub
      ((measurable_barFStar η μ ν).comp
        (((Measurable.of_eval hYm).comp measurable_fst).prodMk measurable_snd))).pow_const 2
      |>.stronglyMeasurable.integral_prod_right'.measurable
  have hR_meas : Measurable fun ω ↦ C * ((n : ℝ)⁻¹ * ∑ j : Fin n,
      (empPotVecG η x (fun j ↦ Y j ω) j - barGStar η μ ν (fun j ↦ Y j ω) (Y j ω)) ^ 2 +
      t / (n : ℝ)) :=
    measurable_const.mul ((measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      (((measurable_pi_apply j).comp ((measurable_empPotVecG (d := d) (n := n) η).comp
        (measurable_const.prodMk (Measurable.of_eval hYm)))).sub
        ((measurable_barGStar η μ ν).comp ((Measurable.of_eval hYm).prodMk (hYm j)))).pow_const
        2)).add measurable_const)
  have hG_meas : MeasurableSet G := measurableSet_le hL_meas hR_meas
  have hsub : Gᶜ ⊆ B ∪ N_null := fun ω hω ↦ by
    simp only [Set.mem_compl_iff, G, Set.mem_ofPred_eq, not_le] at hω
    by_cases hY : ∀ j, ‖Y j ω‖ ≤ 1 / 2
    · by_contra hnot
      simp only [Set.mem_union, B, N_null, Set.mem_ofPred_eq, not_or, not_lt, not_not] at hnot
      have hdet := empDualPotentialF_L2_le_of_kernel_and_empG hn hη hμ hν hx hY
      have h1 : 2 * (Real.exp (2 * η) / η) ^ 2 * ∫ u, ((n : ℝ)⁻¹ * ∑ j : Fin n,
            Real.exp (-η * ‖u - Y j ω‖ ^ 2 + η * popDualPotentialG η μ ν (Y j ω)) -
          ∫ y', Real.exp (-η * ‖u - y'‖ ^ 2 + η * popDualPotentialG η μ ν y') ∂ν) ^ 2 ∂μ ≤
          C * (t / (n : ℝ)) := by
        calc 2 * (Real.exp (2 * η) / η) ^ 2 * ∫ u, ((n : ℝ)⁻¹ * ∑ j : Fin n,
                Real.exp (-η * ‖u - Y j ω‖ ^ 2 + η * popDualPotentialG η μ ν (Y j ω)) -
              ∫ y', Real.exp (-η * ‖u - y'‖ ^ 2 + η * popDualPotentialG η μ ν y') ∂ν) ^ 2 ∂μ
            ≤ 2 * (Real.exp (2 * η) / η) ^ 2 * (32 * Real.exp (2 * η) * t / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hnot.1 (by positivity)
          _ = (2 * (Real.exp (2 * η) / η) ^ 2 * (32 * Real.exp (2 * η))) * (t / (n : ℝ)) := by ring
          _ ≤ C * (t / (n : ℝ)) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have h2 : 2 * Real.exp (10 * η) * ((n : ℝ)⁻¹ * ∑ j : Fin n,
            (empPotVecG η x (fun j ↦ Y j ω) j - barGStar η μ ν (fun j ↦ Y j ω) (Y j ω)) ^ 2) ≤
          C * ((n : ℝ)⁻¹ * ∑ j : Fin n,
            (empPotVecG η x (fun j ↦ Y j ω) j - barGStar η μ ν (fun j ↦ Y j ω) (Y j ω)) ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _)
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have hle := hdet.trans (add_le_add h1 h2)
      linarith
    · exact Or.inr hY
  have hres := extendedControl_prob_of_subset hG_meas hsub hker hN_null
  have hcompl : {ω | C * ((n : ℝ)⁻¹ * ∑ j : Fin n, (empPotVecG η x (fun j ↦ Y j ω) j -
      barGStar η μ ν (fun j ↦ Y j ω) (Y j ω)) ^ 2 + t / (n : ℝ)) <
      ∫ u, (empDualPotentialF η x (fun j ↦ Y j ω) u -
        barFStar η μ ν (fun j ↦ Y j ω) u) ^ 2 ∂μ} = Gᶜ := by
    ext ω; simp [G]
  rwa [hcompl]

/-- **Lemma 20 (`lem:extended_control`, `X` side)**: for any `t > 0` and fixed `y` in the
`1 / 2`-ball, with probability at least `1 - 2 * exp (-t)` over `X`,
`‖\bar g_\star - g_n‖_{L²(ν)}² ≤ C * (‖\bar f_\star - f_n‖_{L²(μ_n)}² + t / n)`. -/
theorem extendedControl_G_tail {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ {d n : ℕ}, 0 < n →
      ∀ {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
        [IsProbabilityMeasure ν], (∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) → (∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) →
        ∀ {y : Fin n → EuclideanSpace ℝ (Fin d)}, (∀ j, ‖y j‖ ≤ 1 / 2) →
          ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
            {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)},
            (∀ i, Measurable (X i)) → (∀ i, P.map (X i) = μ) → iIndepFun X P →
            ∀ {t : ℝ}, 0 < t →
              1 - 2 * Real.exp (-t) ≤ P.real {ω |
                  ∫ v, (empDualPotentialG η (fun i ↦ X i ω) y v -
                    barGStar η μ ν y v) ^ 2 ∂ν ≤
                    C * ((n : ℝ)⁻¹ * ∑ i : Fin n,
                      (empPotVecF η (fun i ↦ X i ω) y i -
                        barFStar η μ ν y (X i ω)) ^ 2 + t / (n : ℝ))} ∧
                P.real {ω | C * ((n : ℝ)⁻¹ * ∑ i : Fin n,
                    (empPotVecF η (fun i ↦ X i ω) y i -
                      barFStar η μ ν y (X i ω)) ^ 2 + t / (n : ℝ)) <
                  ∫ v, (empDualPotentialG η (fun i ↦ X i ω) y v -
                    barGStar η μ ν y v) ^ 2 ∂ν} ≤ 2 * Real.exp (-t) := by
  let C : ℝ := max (2 * (Real.exp (2 * η) / η) ^ 2 * (32 * Real.exp (2 * η)))
    (2 * Real.exp (10 * η))
  have hC : 0 < C := lt_of_lt_of_le (by positivity : 0 < 2 * Real.exp (10 * η)) (le_max_right _ _)
  refine ⟨C, hC, fun {d n} hn {μ ν} _ _ hμ hν {y} hy {Ω} _ {P} _ {X} hXm hXp hXi {t} ht ↦ ?_⟩
  have hker := measureReal_integral_kernelExpF_sq_gt_le hn hη hμ hν hXi hXm hXp ht
  let B := {ω | 32 * Real.exp (2 * η) * t / (n : ℝ) <
    ∫ v, ((n : ℝ)⁻¹ * ∑ i : Fin n,
        Real.exp (-η * ‖X i ω - v‖ ^ 2 + η * popDualPotentialF η μ ν (X i ω)) -
      ∫ x', Real.exp (-η * ‖x' - v‖ ^ 2 + η * popDualPotentialF η μ ν x') ∂μ) ^ 2 ∂ν}
  let N_null := {ω | ¬ ∀ i, ‖X i ω‖ ≤ 1 / 2}
  have hN_null : P.real N_null = 0 := by
    rw [measureReal_def, ae_iff.mp (ae_sample_ball hXm hXp hμ), ENNReal.toReal_zero]
  let G := {ω | ∫ v, (empDualPotentialG η (fun i ↦ X i ω) y v -
      barGStar η μ ν y v) ^ 2 ∂ν ≤
    C * ((n : ℝ)⁻¹ * ∑ i : Fin n, (empPotVecF η (fun i ↦ X i ω) y i -
      barFStar η μ ν y (X i ω)) ^ 2 + t / (n : ℝ))}
  have hL_meas : Measurable fun ω ↦ ∫ v, (empDualPotentialG η (fun i ↦ X i ω) y v -
      barGStar η μ ν y v) ^ 2 ∂ν :=
    ((measurable_empPotG_comp η ((Measurable.of_eval hXm).comp measurable_fst)
      measurable_const measurable_snd).sub
      ((measurable_barGStar η μ ν).comp
        (measurable_const.prodMk measurable_snd))).pow_const 2
      |>.stronglyMeasurable.integral_prod_right'.measurable
  have hR_meas : Measurable fun ω ↦ C * ((n : ℝ)⁻¹ * ∑ i : Fin n,
      (empPotVecF η (fun i ↦ X i ω) y i - barFStar η μ ν y (X i ω)) ^ 2 + t / (n : ℝ)) :=
    measurable_const.mul ((measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (((measurable_pi_apply i).comp ((measurable_empPotVecF (d := d) (n := n) η).comp
        ((Measurable.of_eval hXm).prodMk measurable_const))).sub
        ((measurable_barFStar η μ ν).comp (measurable_const.prodMk (hXm i)))).pow_const
        2)).add measurable_const)
  have hG_meas : MeasurableSet G := measurableSet_le hL_meas hR_meas
  have hsub : Gᶜ ⊆ B ∪ N_null := fun ω hω ↦ by
    simp only [Set.mem_compl_iff, G, Set.mem_ofPred_eq, not_le] at hω
    by_cases hX : ∀ i, ‖X i ω‖ ≤ 1 / 2
    · by_contra hnot
      simp only [Set.mem_union, B, N_null, Set.mem_ofPred_eq, not_or, not_lt, not_not] at hnot
      have hdet := empDualPotentialG_L2_le_of_kernel_and_empF hn hη hμ hν hX hy
      have h1 : 2 * (Real.exp (2 * η) / η) ^ 2 * ∫ v, ((n : ℝ)⁻¹ * ∑ i : Fin n,
            Real.exp (-η * ‖X i ω - v‖ ^ 2 + η * popDualPotentialF η μ ν (X i ω)) -
          ∫ x', Real.exp (-η * ‖x' - v‖ ^ 2 + η * popDualPotentialF η μ ν x') ∂μ) ^ 2 ∂ν ≤
          C * (t / (n : ℝ)) := by
        calc 2 * (Real.exp (2 * η) / η) ^ 2 * ∫ v, ((n : ℝ)⁻¹ * ∑ i : Fin n,
                Real.exp (-η * ‖X i ω - v‖ ^ 2 + η * popDualPotentialF η μ ν (X i ω)) -
              ∫ x', Real.exp (-η * ‖x' - v‖ ^ 2 + η * popDualPotentialF η μ ν x') ∂μ) ^ 2 ∂ν
            ≤ 2 * (Real.exp (2 * η) / η) ^ 2 * (32 * Real.exp (2 * η) * t / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hnot.1 (by positivity)
          _ = (2 * (Real.exp (2 * η) / η) ^ 2 * (32 * Real.exp (2 * η))) * (t / (n : ℝ)) := by ring
          _ ≤ C * (t / (n : ℝ)) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have h2 : 2 * Real.exp (10 * η) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
            (empPotVecF η (fun i ↦ X i ω) y i - barFStar η μ ν y (X i ω)) ^ 2) ≤
          C * ((n : ℝ)⁻¹ * ∑ i : Fin n,
            (empPotVecF η (fun i ↦ X i ω) y i - barFStar η μ ν y (X i ω)) ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _)
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have hle := hdet.trans (add_le_add h1 h2)
      linarith
    · exact Or.inr hX
  have hres := extendedControl_prob_of_subset hG_meas hsub hker hN_null
  have hcompl : {ω | C * ((n : ℝ)⁻¹ * ∑ i : Fin n, (empPotVecF η (fun i ↦ X i ω) y i -
      barFStar η μ ν y (X i ω)) ^ 2 + t / (n : ℝ)) <
      ∫ v, (empDualPotentialG η (fun i ↦ X i ω) y v -
        barGStar η μ ν y v) ^ 2 ∂ν} = Gᶜ := by
    ext ω; simp [G]
  rwa [hcompl]

/-- Pointwise squared Lipschitz bound comparing `empDensity` and `popDensity`. -/
lemma density_sub_pop_sq_le (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) {x y : Fin n → ℝᵈ}
    (hx : ∀ i, ‖x i‖ ≤ 1 / 2) (hy : ∀ j, ‖y j‖ ≤ 1 / 2) {u v : ℝᵈ}
    (hu : ‖u‖ ≤ 1 / 2) (hv : ‖v‖ ≤ 1 / 2) :
    (empDensity η x y u v - popDensity η μ ν u v) ^ 2 ≤
      2 * η ^ 2 * Real.exp (8 * η) *
        ((empDualPotentialF η x y u - barFStar η μ ν y u) ^ 2 +
          (empDualPotentialG η x y v - barGStar η μ ν y v) ^ 2) := by
  rw [← sq_abs, abs_sub_comm]
  have hsq := pow_le_pow_left₀ (abs_nonneg _)
    (abs_popDensity_sub_empDensity_le hn hη hμ hν hx hy hu hv) 2
  have hexp : (Real.exp (4 * η)) ^ 2 = Real.exp (8 * η) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hab : (|barFStar η μ ν y u - empDualPotentialF η x y u| +
      |barGStar η μ ν y v - empDualPotentialG η x y v|) ^ 2 ≤
      2 * ((empDualPotentialF η x y u - barFStar η μ ν y u) ^ 2 +
        (empDualPotentialG η x y v - barGStar η μ ν y v) ^ 2) := by
    rw [abs_sub_comm (barFStar _ _ _ _ _), abs_sub_comm (barGStar _ _ _ _ _)]
    nlinarith [sq_nonneg (|empDualPotentialF η x y u - barFStar η μ ν y u| -
        |empDualPotentialG η x y v - barGStar η μ ν y v|),
      sq_abs (empDualPotentialF η x y u - barFStar η μ ν y u),
      sq_abs (empDualPotentialG η x y v - barGStar η μ ν y v)]
  calc (|popDensity η μ ν u v - empDensity η x y u v|) ^ 2
      ≤ η ^ 2 * Real.exp (8 * η) * (|barFStar η μ ν y u - empDualPotentialF η x y u| +
          |barGStar η μ ν y v - empDualPotentialG η x y v|) ^ 2 :=
        hsq.trans_eq (by rw [mul_pow, mul_pow, hexp])
    _ ≤ η ^ 2 * Real.exp (8 * η) *
          (2 * ((empDualPotentialF η x y u - barFStar η μ ν y u) ^ 2 +
            (empDualPotentialG η x y v - barGStar η μ ν y v) ^ 2)) :=
        mul_le_mul_of_nonneg_left hab (by positivity)
    _ = _ := by ring

/-- `P`-integrability of the `L²(μ)` squared error `∫ (f_n - barFStar)^2 dμ`. -/
lemma integrable_integral_empPotF_sub_barFStar_sq (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Fin n → Ω → ℝᵈ}
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ j, Measurable (Y j))
    (hXp : ∀ i, P.map (X i) = μ) (hYp : ∀ j, P.map (Y j) = ν) :
    Integrable (fun ω ↦ ∫ u, (empDualPotentialF η (fun i ↦ X i ω) (fun j ↦ Y j ω) u -
      barFStar η μ ν (fun j ↦ Y j ω) u) ^ 2 ∂μ) P := by
  have hm : Measurable (fun ω ↦ ∫ u, (empDualPotentialF η (fun i ↦ X i ω) (fun j ↦ Y j ω) u -
      barFStar η μ ν (fun j ↦ Y j ω) u) ^ 2 ∂μ) :=
    ((measurable_empPotF_comp η ((Measurable.of_eval hXm).comp measurable_fst)
      ((Measurable.of_eval hYm).comp measurable_fst) measurable_snd).sub
      ((measurable_barFStar η μ ν).comp
        (((Measurable.of_eval hYm).comp measurable_fst).prodMk
          measurable_snd))).pow_const 2 |>.stronglyMeasurable.integral_prod_right'.measurable
  refine Integrable.of_bound hm.aestronglyMeasurable 16 <|
    ((ae_sample_ball hXm hXp hμ).and (ae_sample_ball hYm hYp hν)).mono fun ω ⟨hX, hY⟩ ↦ ?_
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact (integral_mono_ae (integrable_empPotF_sub_barFStar_sq_mu hn hη hμ hν hX hY)
    (integrable_const (16 : ℝ)) (hμ.mono fun u hu ↦ (sq_sub_le_sq_sum
      (abs_empDualPotentialF_le_two hn hη hX hY hu)
      (abs_barFStar_le_two hη hμ hν (fun j ↦ Y j ω) hu)).trans (by norm_num))).trans_eq
    (by simp)

/-- `P`-integrability of the `L²(ν)` squared error `∫ (g_n - barGStar)^2 dν`. -/
lemma integrable_integral_empPotG_sub_barGStar_sq (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} [IsProbabilityMeasure ν] (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Fin n → Ω → ℝᵈ} (hXm : ∀ i, Measurable (X i))
    (hYm : ∀ j, Measurable (Y j)) (hXp : ∀ i, P.map (X i) = μ) (hYp : ∀ j, P.map (Y j) = ν)
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) :
    Integrable (fun ω ↦ ∫ v, (empDualPotentialG η (fun i ↦ X i ω) (fun j ↦ Y j ω) v -
      barGStar η μ ν (fun j ↦ Y j ω) v) ^ 2 ∂ν) P := by
  have hm : Measurable (fun ω ↦ ∫ v, (empDualPotentialG η (fun i ↦ X i ω) (fun j ↦ Y j ω) v -
      barGStar η μ ν (fun j ↦ Y j ω) v) ^ 2 ∂ν) :=
    ((measurable_empPotG_comp η ((Measurable.of_eval hXm).comp measurable_fst)
      ((Measurable.of_eval hYm).comp measurable_fst) measurable_snd).sub
      ((measurable_barGStar η μ ν).comp
        (((Measurable.of_eval hYm).comp measurable_fst).prodMk
          measurable_snd))).pow_const 2 |>.stronglyMeasurable.integral_prod_right'.measurable
  refine Integrable.of_bound hm.aestronglyMeasurable 16 <|
    ((ae_sample_ball hXm hXp hμ).and (ae_sample_ball hYm hYp hν)).mono fun ω ⟨hX, hY⟩ ↦ ?_
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact (integral_mono_ae (integrable_empPotG_sub_barGStar_sq_nu hn hη hν hX hY)
    (integrable_const (16 : ℝ)) (hν.mono fun v hv ↦ (sq_sub_le_sq_sum
      (abs_empDualPotentialG_le_two hn hη hX hY hv)
      (abs_barGStar_le_two η μ ν (fun j ↦ Y j ω) v)).trans (by norm_num))).trans_eq (by simp)

/-- `P`-integrability of the empirical `L²(νₙ)` squared error of `empPotVecG - barGStar`. -/
lemma integrable_empPotVecG_sub_barGStar_sq (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Fin n → Ω → ℝᵈ} (hXm : ∀ i, Measurable (X i)) (hYm : ∀ j, Measurable (Y j))
    (hXp : ∀ i, P.map (X i) = μ) (hYp : ∀ j, P.map (Y j) = ν) :
    Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ j : Fin n,
      (empPotVecG η (fun i ↦ X i ω) (fun j ↦ Y j ω) j -
        barGStar η μ ν (fun j ↦ Y j ω) (Y j ω)) ^ 2) P := by
  have hm : Measurable (fun ω ↦ (n : ℝ)⁻¹ * ∑ j : Fin n,
      (empPotVecG η (fun i ↦ X i ω) (fun j ↦ Y j ω) j -
        barGStar η μ ν (fun j ↦ Y j ω) (Y j ω)) ^ 2) :=
    measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      (((measurable_pi_apply j).comp ((measurable_empPotVecG (d := d) (n := n) η).comp
        ((Measurable.of_eval hXm).prodMk (Measurable.of_eval hYm)))).sub
        ((measurable_barGStar η μ ν).comp
          ((Measurable.of_eval hYm).prodMk (hYm j)))).pow_const 2)
  refine Integrable.of_bound hm.aestronglyMeasurable 9 <|
    ((ae_sample_ball hXm hXp hμ).and (ae_sample_ball hYm hYp hν)).mono fun ω ⟨hX, hY⟩ ↦ ?_
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
  exact avg_le_of_le' hn fun j ↦ (sq_sub_le_sq_sum (abs_empPotVecG_le_one hn hη hX hY j)
    (abs_barGStar_le_two η μ ν (fun j ↦ Y j ω) (Y j ω))).trans (by norm_num)

/-- `P`-integrability of the empirical `L²(μₙ)` squared error of `empPotVecF - barFStar`. -/
lemma integrable_empPotVecF_sub_barFStar_sq (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Fin n → Ω → ℝᵈ}
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ j, Measurable (Y j))
    (hXp : ∀ i, P.map (X i) = μ) (hYp : ∀ j, P.map (Y j) = ν) :
    Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
      (empPotVecF η (fun i ↦ X i ω) (fun j ↦ Y j ω) i -
        barFStar η μ ν (fun j ↦ Y j ω) (X i ω)) ^ 2) P := by
  have hm : Measurable (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
      (empPotVecF η (fun i ↦ X i ω) (fun j ↦ Y j ω) i -
        barFStar η μ ν (fun j ↦ Y j ω) (X i ω)) ^ 2) :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (((measurable_pi_apply i).comp ((measurable_empPotVecF (d := d) (n := n) η).comp
        ((Measurable.of_eval hXm).prodMk (Measurable.of_eval hYm)))).sub
        ((measurable_barFStar η μ ν).comp
          ((Measurable.of_eval hYm).prodMk (hXm i)))).pow_const 2)
  refine Integrable.of_bound hm.aestronglyMeasurable 9 <|
    ((ae_sample_ball hXm hXp hμ).and (ae_sample_ball hYm hYp hν)).mono fun ω ⟨hX, hY⟩ ↦ ?_
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
  exact avg_le_of_le' hn fun i ↦ (sq_sub_le_sq_sum (abs_empPotVecF_le_one hn hη hX hY i)
    (abs_barFStar_le_two hη hμ hν (fun j ↦ Y j ω) (hX i))).trans (by norm_num)

/-- Expectation bound `O(1 / n)` for `empPotVecG - barGStar` in `L²(νₙ)`. -/
lemma integral_empPotVecG_sub_barGStar_sq_le (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Fin n → Ω → ℝᵈ}
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ j, Measurable (Y j))
    (hXp : ∀ i, P.map (X i) = μ) (hYp : ∀ j, P.map (Y j) = ν) (hXi : iIndepFun X P)
    (hYi : iIndepFun Y P) (hXY : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P) :
    ∫ ω, (n : ℝ)⁻¹ * ∑ j : Fin n, (empPotVecG η (fun i ↦ X i ω) (fun j ↦ Y j ω) j -
      barGStar η μ ν (fun j ↦ Y j ω) (Y j ω)) ^ 2 ∂P ≤
      (Real.exp (10 * η) / η ^ 2) * (2 * Real.exp (10 * η)) / (n : ℝ) := by
  have hint := integral_mono_ae
    (integrable_empPotVecG_sub_barGStar_sq hn hη hμ hν hXm hYm hXp hYp)
    ((integrable_empDualGradNormSqStar_sample hn hη hμ hν hXm hYm hXp).const_mul
      (Real.exp (10 * η) / η ^ 2))
    (((ae_sample_ball hXm hXp hμ).and (ae_sample_ball hYm hYp hν)).mono fun _ ⟨hX, hY⟩ ↦
      empPotVecG_sub_barGStar_sq_le_grad hn hη hμ hν hX hY)
  rw [integral_const_mul (Real.exp (10 * η) / η ^ 2)] at hint
  have hgr := integral_empDualGradNormSqStar_le hn hη hμ hν hXm hYm hXp hYp hXi hYi hXY
  exact hint.trans ((mul_le_mul_of_nonneg_left hgr (by positivity)).trans_eq <| by
    field_simp [hη.ne'])

/-- Expectation bound `O(1 / n)` for `empPotVecF - barFStar` in `L²(μₙ)`. -/
lemma integral_empPotVecF_sub_barFStar_sq_le (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Fin n → Ω → ℝᵈ}
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ j, Measurable (Y j))
    (hXp : ∀ i, P.map (X i) = μ) (hYp : ∀ j, P.map (Y j) = ν) (hXi : iIndepFun X P)
    (hYi : iIndepFun Y P) (hXY : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P) :
    ∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, (empPotVecF η (fun i ↦ X i ω) (fun j ↦ Y j ω) i -
      barFStar η μ ν (fun j ↦ Y j ω) (X i ω)) ^ 2 ∂P ≤
      (Real.exp (10 * η) / η ^ 2) * (2 * Real.exp (10 * η)) / (n : ℝ) := by
  have hint := integral_mono_ae
    (integrable_empPotVecF_sub_barFStar_sq hn hη hμ hν hXm hYm hXp hYp)
    ((integrable_empDualGradNormSqStar_sample hn hη hμ hν hXm hYm hXp).const_mul
      (Real.exp (10 * η) / η ^ 2))
    (((ae_sample_ball hXm hXp hμ).and (ae_sample_ball hYm hYp hν)).mono fun _ ⟨hX, hY⟩ ↦
      empPotVecF_sub_barFStar_sq_le_grad hn hη hμ hν hX hY)
  rw [integral_const_mul (Real.exp (10 * η) / η ^ 2)] at hint
  have hgr := integral_empDualGradNormSqStar_le hn hη hμ hν hXm hYm hXp hYp hXi hYi hXY
  exact hint.trans ((mul_le_mul_of_nonneg_left hgr (by positivity)).trans_eq <| by
    field_simp [hη.ne'])

/-- Expectation bound `O(1 / n)` for `empDualPotentialF - barFStar` in `L²(μ)`. -/
lemma integral_L2_empPotF_sub_barFStar_le (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Fin n → Ω → ℝᵈ}
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ j, Measurable (Y j))
    (hXp : ∀ i, P.map (X i) = μ) (hYp : ∀ j, P.map (Y j) = ν) (hXi : iIndepFun X P)
    (hYi : iIndepFun Y P) (hXY : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P) :
    ∫ ω, (∫ u, (empDualPotentialF η (fun i ↦ X i ω) (fun j ↦ Y j ω) u -
      barFStar η μ ν (fun j ↦ Y j ω) u) ^ 2 ∂μ) ∂P ≤
      popToEmpConst η * ((Real.exp (10 * η) / η ^ 2) * (2 * Real.exp (10 * η)) + 1) /
        (n : ℝ) := by
  have hbr := integral_integral_empDualPotentialF_sub_barFStar_sq_le hn hη hμ hν
    hXm hYm hXp hYp hXi hYi hXY
  have hg := integral_empPotVecG_sub_barGStar_sq_le hn hη hμ hν hXm hYm hXp hYp hXi hYi hXY
  have h1 : ∫ ω, (n : ℝ)⁻¹ * ∑ j : Fin n, (empPotVecG η (fun i ↦ X i ω) (fun j ↦ Y j ω) j -
      barGStar η μ ν (fun j ↦ Y j ω) (Y j ω)) ^ 2 ∂P + 1 / (n : ℝ) ≤
      ((Real.exp (10 * η) / η ^ 2) * (2 * Real.exp (10 * η)) + 1) / (n : ℝ) := by
    linarith [show ((Real.exp (10 * η) / η ^ 2) * (2 * Real.exp (10 * η))) / (n : ℝ) +
      1 / (n : ℝ) = ((Real.exp (10 * η) / η ^ 2) * (2 * Real.exp (10 * η)) + 1) / (n : ℝ) by ring]
  exact hbr.trans ((mul_le_mul_of_nonneg_left h1 (popToEmpConst_pos hη).le).trans_eq (by ring))

/-- Expectation bound `O(1 / n)` for `empDualPotentialG - barGStar` in `L²(ν)`. -/
lemma integral_L2_empPotG_sub_barGStar_le (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Fin n → Ω → ℝᵈ}
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ j, Measurable (Y j))
    (hXp : ∀ i, P.map (X i) = μ) (hYp : ∀ j, P.map (Y j) = ν) (hXi : iIndepFun X P)
    (hYi : iIndepFun Y P) (hXY : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P) :
    ∫ ω, (∫ v, (empDualPotentialG η (fun i ↦ X i ω) (fun j ↦ Y j ω) v -
      barGStar η μ ν (fun j ↦ Y j ω) v) ^ 2 ∂ν) ∂P ≤
      popToEmpConst η * ((Real.exp (10 * η) / η ^ 2) * (2 * Real.exp (10 * η)) + 1) /
        (n : ℝ) := by
  have hbr := integral_integral_empDualPotentialG_sub_barGStar_sq_le hn hη hμ hν
    hXm hYm hXp hYp hXi hYi hXY
  have hf := integral_empPotVecF_sub_barFStar_sq_le hn hη hμ hν hXm hYm hXp hYp hXi hYi hXY
  have h1 : ∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, (empPotVecF η (fun i ↦ X i ω) (fun j ↦ Y j ω) i -
      barFStar η μ ν (fun j ↦ Y j ω) (X i ω)) ^ 2 ∂P + 1 / (n : ℝ) ≤
      ((Real.exp (10 * η) / η ^ 2) * (2 * Real.exp (10 * η)) + 1) / (n : ℝ) := by
    linarith [show ((Real.exp (10 * η) / η ^ 2) * (2 * Real.exp (10 * η))) / (n : ℝ) +
      1 / (n : ℝ) = ((Real.exp (10 * η) / η ^ 2) * (2 * Real.exp (10 * η)) + 1) / (n : ℝ) by ring]
  exact hbr.trans ((mul_le_mul_of_nonneg_left h1 (popToEmpConst_pos hη).le).trans_eq (by ring))

end PotentialStabilityHelpers

/-! ### 3. Map Sample Complexity (Theorem 3, `thm:sample_complexity_map`) -/

section MapSampleComplexity

variable {n : ℕ}

private lemma measurable_empBarycentric_sub_pop_sq (η : ℝ) (μ ν : Measure ℝᵈ)
    [SFinite μ] [SFinite ν] {Ω : Type*} [MeasurableSpace Ω] {X Y : Fin n → Ω → ℝᵈ}
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ j, Measurable (Y j)) :
    Measurable fun ω ↦ ∫ x, ‖empBarycentricMap η (fun i ↦ X i ω) (fun j ↦ Y j ω) x -
      popBarycentricMap η μ ν x‖ ^ 2 ∂μ :=
  (((measurable_empBarycentricMap_comp η ((Measurable.of_eval hXm).comp measurable_fst)
    ((Measurable.of_eval hYm).comp measurable_fst) measurable_snd).sub
    ((measurable_popBarycentricMap η μ ν).comp measurable_snd)).norm.pow_const 2
    ).stronglyMeasurable.integral_prod_right'.measurable

private lemma norm_empBarycentricMap_le (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    (x y : Fin n → ℝᵈ) (hy : ∀ j, ‖y j‖ ≤ 1 / 2) (u : ℝᵈ) :
    ‖empBarycentricMap η x y u‖ ≤ 1 / 2 := by
  change ‖(n : ℝ)⁻¹ • ∑ j : Fin n, empDensity η x y u (y j) • y j‖ ≤ 1 / 2
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have htri : ‖∑ j : Fin n, empDensity η x y u (y j) • y j‖ ≤
      ∑ j : Fin n, empDensity η x y u (y j) * (1 / 2) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (empDensity_pos η x y u (y j)).le]
    exact mul_le_mul_of_nonneg_left (hy j) (empDensity_pos η x y u (y j)).le
  have h2 := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ (n : ℝ)⁻¹)
  rw [← Finset.sum_mul, ← mul_assoc, empDensity_row_avg_eq_one hn hη x y u, one_mul] at h2
  exact h2

private lemma integrable_barycentric_diff_sq_mu (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) {x y : Fin n → ℝᵈ} (hy : ∀ j, ‖y j‖ ≤ 1 / 2) :
    Integrable (fun u ↦ ‖empBarycentricMap η x y u - popBarycentricMap η μ ν u‖ ^ 2) μ := by
  have hm : Measurable (fun u ↦ ‖empBarycentricMap η x y u - popBarycentricMap η μ ν u‖ ^ 2) :=
    ((measurable_empBarycentricMap_comp η measurable_const measurable_const measurable_id).sub
      (measurable_popBarycentricMap η μ ν)).norm.pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (norm_nonneg _) ((norm_sub_le _ _).trans
    (by linarith [norm_empBarycentricMap_le hn hη x y hy u, norm_popBarycentricMap_le hη μ ν hν u]))

private lemma norm_barycentricStar_le (hn : 0 < n) {η : ℝ} (hη : 0 < η) {μ ν : Measure ℝᵈ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2)
    (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) {y : Fin n → ℝᵈ} (hy : ∀ j, ‖y j‖ ≤ 1 / 2) {u : ℝᵈ}
    (hu : ‖u‖ ≤ 1 / 2) :
    ‖(n : ℝ)⁻¹ • ∑ j : Fin n, popDensity η μ ν u (y j) • y j‖ ≤ Real.exp (5 * η) / 2 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have htri : ‖∑ j : Fin n, popDensity η μ ν u (y j) • y j‖ ≤
      ∑ j : Fin n, Real.exp (5 * η) * (1 / 2) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (popDensity_nonneg _ _ _ _ _)]
      exact mul_le_mul (popDensity_le_exp_five_eta hη hμ hν hu) (hy j) (norm_nonneg _)
        (Real.exp_pos _).le)
  exact (mul_le_mul_of_nonneg_left htri (by positivity)).trans
    ((avg_le_of_le' hn (C := Real.exp (5 * η) * (1 / 2)) fun _ ↦ le_rfl).trans_eq (by ring))

private lemma integrable_barycentricStar_diff_sq_mu (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) {y : Fin n → ℝᵈ}
    (hy : ∀ j, ‖y j‖ ≤ 1 / 2) :
    Integrable (fun u ↦ ‖(n : ℝ)⁻¹ • ∑ j : Fin n, popDensity η μ ν u (y j) • y j -
      popBarycentricMap η μ ν u‖ ^ 2) μ := by
  have hm : Measurable (fun u ↦ ‖(n : ℝ)⁻¹ • ∑ j : Fin n, popDensity η μ ν u (y j) • y j -
      popBarycentricMap η μ ν u‖ ^ 2) :=
    (((Finset.measurable_sum _ fun j _ ↦ ((measurable_popDensity η μ ν).comp
      (measurable_id.prodMk measurable_const)).smul measurable_const).const_smul
      (n : ℝ)⁻¹).sub (measurable_popBarycentricMap η μ ν)).norm.pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable ((Real.exp (5 * η) / 2 + 1 / 2) ^ 2)
    (hμ.mono fun u hu ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
    (add_le_add (norm_barycentricStar_le hn hη hμ hν hy hu)
      (norm_popBarycentricMap_le hη μ ν hν u))) 2

private lemma barycentric_diff_sq_integral_le (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) {x y : Fin n → ℝᵈ}
    (hx : ∀ i, ‖x i‖ ≤ 1 / 2) (hy : ∀ j, ‖y j‖ ≤ 1 / 2) :
    ∫ u, ‖empBarycentricMap η x y u - popBarycentricMap η μ ν u‖ ^ 2 ∂μ ≤
      2 * ∫ u, ‖(n : ℝ)⁻¹ • ∑ j : Fin n, popDensity η μ ν u (y j) • y j -
          popBarycentricMap η μ ν u‖ ^ 2 ∂μ +
        η ^ 2 * Real.exp (8 * η) *
          (∫ u, (empDualPotentialF η x y u - barFStar η μ ν y u) ^ 2 ∂μ +
            (n : ℝ)⁻¹ * ∑ j : Fin n, (empPotVecG η x y j - barGStar η μ ν y (y j)) ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hint0 := integrable_barycentric_diff_sq_mu (μ := μ) hn hη hν (x := x) hy
  have hint1 := integrable_barycentricStar_diff_sq_mu hn hη hμ hν hy
  have hint2 := integrable_empPotF_sub_barFStar_sq_mu hn hη hμ hν hx hy
  let cG : ℝ := (n : ℝ)⁻¹ * ∑ j : Fin n, (empPotVecG η x y j - barGStar η μ ν y (y j)) ^ 2
  have hpt : (fun u ↦ ‖empBarycentricMap η x y u - popBarycentricMap η μ ν u‖ ^ 2) ≤ᵐ[μ]
      fun u ↦ 2 * ‖(n : ℝ)⁻¹ • ∑ j : Fin n, popDensity η μ ν u (y j) • y j -
          popBarycentricMap η μ ν u‖ ^ 2 +
        η ^ 2 * Real.exp (8 * η) *
          ((empDualPotentialF η x y u - barFStar η μ ν y u) ^ 2 + cG) :=
    hμ.mono fun u hu ↦ by
      let bstar : ℝᵈ := (n : ℝ)⁻¹ • ∑ j : Fin n, popDensity η μ ν u (y j) • y j
      have h1 : ‖empBarycentricMap η x y u - popBarycentricMap η μ ν u‖ ^ 2 ≤
          2 * ‖bstar - popBarycentricMap η μ ν u‖ ^ 2 +
            2 * ‖empBarycentricMap η x y u - bstar‖ ^ 2 := by
        rw [show empBarycentricMap η x y u - popBarycentricMap η μ ν u =
          (bstar - popBarycentricMap η μ ν u) + (empBarycentricMap η x y u - bstar) by abel]
        have hsq := pow_le_pow_left₀ (norm_nonneg _)
          (norm_add_le (bstar - popBarycentricMap η μ ν u) (empBarycentricMap η x y u - bstar)) 2
        nlinarith [sq_nonneg (‖bstar - popBarycentricMap η μ ν u‖ -
          ‖empBarycentricMap η x y u - bstar‖)]
      have hdiff : empBarycentricMap η x y u - bstar = (n : ℝ)⁻¹ • ∑ j : Fin n,
          (empDensity η x y u (y j) - popDensity η μ ν u (y j)) • y j := by
        change (n : ℝ)⁻¹ • ∑ j : Fin n, empDensity η x y u (y j) • y j - bstar = _
        simp only [bstar, ← smul_sub, ← Finset.sum_sub_distrib, sub_smul]
      have h2 : 2 * ‖empBarycentricMap η x y u - bstar‖ ^ 2 ≤
          (2⁻¹ : ℝ) * (n : ℝ)⁻¹ * ∑ j : Fin n,
            (empDensity η x y u (y j) - popDensity η μ ν u (y j)) ^ 2 := by
        have htri : ‖empBarycentricMap η x y u - bstar‖ ≤
            2⁻¹ * ((n : ℝ)⁻¹ * ∑ j : Fin n,
              |empDensity η x y u (y j) - popDensity η μ ν u (y j)|) := by
          rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), mul_left_comm, Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum
            fun j _ ↦ ?_)) (by positivity)
          rw [norm_smul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (by linarith [hy j]) (abs_nonneg _)
        have hsq : ‖empBarycentricMap η x y u - bstar‖ ^ 2 ≤ 2⁻¹ ^ 2 * ((n : ℝ)⁻¹ * ∑ j : Fin n,
            (empDensity η x y u (y j) - popDensity η μ ν u (y j)) ^ 2) :=
          (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (by
            rw [mul_pow]; refine mul_le_mul_of_nonneg_left ((cs_avg_sq hn _).trans_eq ?_)
              (by positivity)
            simp_rw [sq_abs])
        exact (mul_le_mul_of_nonneg_left hsq zero_le_two).trans_eq (by ring)
      have h3 : (2⁻¹ : ℝ) * (n : ℝ)⁻¹ * ∑ j : Fin n,
            (empDensity η x y u (y j) - popDensity η μ ν u (y j)) ^ 2 ≤
          η ^ 2 * Real.exp (8 * η) *
            ((empDualPotentialF η x y u - barFStar η μ ν y u) ^ 2 + cG) := by
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ by
          simpa only [empDualPotentialG_apply_sample hn hη x y j] using
            density_sub_pop_sq_le hn hη hμ hν hx hy hu (hy j))
          (by positivity : 0 ≤ (2⁻¹ : ℝ) * (n : ℝ)⁻¹)).trans_eq ?_
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; dsimp only [cG]; field_simp [hn0]
      exact h1.trans (add_le_add le_rfl (h2.trans h3))
  have hint := integral_mono_ae hint0
    ((hint1.const_mul 2).add ((hint2.add (integrable_const cG)).const_mul
      (η ^ 2 * Real.exp (8 * η)))) hpt
  have h1 := integral_add (hint1.const_mul 2)
    ((hint2.add (integrable_const cG)).const_mul (η ^ 2 * Real.exp (8 * η)))
  have h2 := integral_add hint2 (integrable_const cG)
  dsimp only [Pi.add_apply] at h1 h2 hint
  rw [h1, integral_const_mul, integral_const_mul, h2, integral_const, probReal_univ, smul_eq_mul,
    one_mul] at hint
  exact hint

private lemma ae_popBarycentricMap_eq_integral {η : ℝ} (hη : 0 < η) {μ ν : Measure ℝᵈ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2)
    (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) :
    ∀ᵐ u ∂μ, popBarycentricMap η μ ν u = ∫ y, popDensity η μ ν u y • y ∂ν := by
  classical
  let rhs : ℝᵈ → ℝᵈ := fun u ↦ if ‖u‖ ≤ 1 / 2 then ∫ y, popDensity η μ ν u y • y ∂ν else 0
  have hrhs_meas : Measurable rhs := Measurable.ite
    (isClosed_le continuous_norm continuous_const).measurableSet
    (((measurable_popDensity η μ ν).smul measurable_snd).stronglyMeasurable
      ).integral_prod_right'.measurable measurable_const
  have hrow_bd {u y : ℝᵈ} (hu : ‖u‖ ≤ 1 / 2) (hy : ‖y‖ ≤ 1 / 2) :
      ‖popDensity η μ ν u y • y‖ ≤ Real.exp (5 * η) / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (popDensity_nonneg _ _ _ _ _)]
    exact (mul_le_mul (popDensity_le_exp_five_eta hη hμ hν hu) hy (norm_nonneg _)
      (Real.exp_pos _).le).trans_eq (by ring)
  have hrow_int {u : ℝᵈ} (hu : ‖u‖ ≤ 1 / 2) : Integrable (fun y ↦ popDensity η μ ν u y • y) ν :=
    Integrable.of_bound (((measurable_popDensity η μ ν).comp
      (measurable_const.prodMk measurable_id)).smul measurable_id).aestronglyMeasurable
      (Real.exp (5 * η) / 2) (hν.mono fun _ hy ↦ hrow_bd hu hy)
  have hrhs_bd (u : ℝᵈ) : ‖rhs u‖ ≤ Real.exp (5 * η) / 2 := by
    dsimp only [rhs]; split_ifs with hu
    · exact (norm_integral_le_integral_norm _).trans <| (integral_mono_ae (hrow_int hu).norm
        (integrable_const (Real.exp (5 * η) / 2)) (hν.mono fun _ hy ↦ hrow_bd hu hy)).trans_eq
        (by simp)
    · rw [norm_zero]; positivity
  have hpop_int : Integrable (popBarycentricMap η μ ν) μ :=
    Integrable.of_bound (measurable_popBarycentricMap η μ ν).aestronglyMeasurable (1 / 2)
      (ae_of_all _ (norm_popBarycentricMap_le hη μ ν hν))
  have hrhs_int : Integrable rhs μ :=
    Integrable.of_bound hrhs_meas.aestronglyMeasurable (Real.exp (5 * η) / 2)
      (ae_of_all _ hrhs_bd)
  have hcoord (k : Fin d) :
      (fun u ↦ innerSL ℝ (EuclideanSpace.single k (1 : ℝ)) (popBarycentricMap η μ ν u)) =ᵐ[μ]
      fun u ↦ innerSL ℝ (EuclideanSpace.single k (1 : ℝ)) (rhs u) := by
    let e : ℝᵈ := EuclideanSpace.single k (1 : ℝ)
    refine ((innerSL ℝ e).integrable_comp hpop_int).ae_eq_of_forall_setIntegral_eq _ _
      ((innerSL ℝ e).integrable_comp hrhs_int) fun s hs _ ↦ ?_
    let φ : ℝᵈ → ℝᵈ := s.indicator (fun _ ↦ e)
    have hφ_m : Measurable φ := measurable_const.indicator hs
    have hφ_bd (u : ℝᵈ) : ‖φ u‖ ≤ 1 := by
      dsimp only [φ]; rw [Set.indicator_apply]; split_ifs <;> simp [e, PiLp.norm_single]
    have h_inner_pop :=
      integral_inner_popBarycentricMap hη hμ hν ((integrable_const e).indicator hs)
    have hint_prod : Integrable (fun z : ℝᵈ × ℝᵈ ↦
        popDensity η μ ν z.1 z.2 * ⟪φ z.1, z.2⟫) (μ.prod ν) := by
      refine Integrable.of_bound ((measurable_popDensity η μ ν).aestronglyMeasurable.mul
        ((hφ_m.comp measurable_fst).aestronglyMeasurable.inner
          measurable_snd.aestronglyMeasurable)) (Real.exp (5 * η) / 2) ?_
      filter_upwards [ae_popDensity_le_exp_five_eta hη hμ hν,
        Measure.quasiMeasurePreserving_snd.ae hν] with z hp hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (popDensity_nonneg _ _ _ _ _)]
      have hiz : |⟪φ z.1, z.2⟫| ≤ 1 / 2 := (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul (hφ_bd z.1) hy (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      exact (mul_le_mul hp hiz (abs_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)
    have h_rhs_prod : ∫ z, ⟪φ z.1, z.2⟫ ∂popOptimalCoupling η μ ν = ∫ u, ⟪φ u, rhs u⟫ ∂μ := by
      rw [popOptimalCoupling_eq_withDensity hη hμ hν, integral_withDensity_eq_integral_toReal_smul
        (measurable_popDensity η μ ν).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      simp_rw [ENNReal.toReal_ofReal (popDensity_nonneg _ _ _ _ _), smul_eq_mul]
      rw [integral_prod _ hint_prod]
      refine integral_congr_ae (hμ.mono fun u hu ↦ ?_)
      have h_eq : (fun y ↦ popDensity η μ ν u y * ⟪φ u, y⟫) =
          fun y ↦ innerSL ℝ (φ u) (popDensity η μ ν u y • y) := by ext y; simp
      dsimp only; rw [h_eq, (innerSL ℝ (φ u)).integral_comp_comm (hrow_int hu)]
      dsimp only [rhs]; rw [ite_eq_left hu]; simp
    have h_ind_eq (f : ℝᵈ → ℝᵈ) : ∫ u in s, innerSL ℝ e (f u) ∂μ = ∫ u, ⟪φ u, f u⟫ ∂μ := by
      rw [← integral_indicator hs]; refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only [φ]; by_cases hu : u ∈ s <;> simp [hu]
    rw [h_ind_eq (popBarycentricMap η μ ν), h_ind_eq rhs, h_inner_pop, h_rhs_prod]
  have h_ae_rhs : popBarycentricMap η μ ν =ᵐ[μ] rhs :=
    (ae_all_iff.mpr hcoord).mono fun u hu ↦ by
      ext k; simpa [EuclideanSpace.inner_single_left] using hu k
  exact (hμ.and h_ae_rhs).mono fun u ⟨hu, heq⟩ ↦ by
    dsimp only [rhs] at heq; rwa [ite_eq_left hu] at heq

private lemma integral_avg_norm_sq_le_of_mean_zero (hn : 0 < n) {ν : Measure ℝᵈ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Fin n → Ω → ℝᵈ} (hYm : ∀ j, Measurable (Y j)) (hYp : ∀ j, P.map (Y j) = ν)
    (hYi : iIndepFun Y P) {f : ℝᵈ → ℝᵈ} (hf_m : Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (hf_bd : ∀ v, ‖f v‖ ≤ M) (hf_mean : ∫ v, f v ∂ν = 0) :
    ∫ ω, ‖(n : ℝ)⁻¹ • ∑ j : Fin n, f (Y j ω)‖ ^ 2 ∂P ≤ M ^ 2 / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hint_j (j : Fin n) : Integrable (fun ω ↦ f (Y j ω)) P :=
    Integrable.of_bound (hf_m.comp (hYm j)).aestronglyMeasurable M (ae_of_all _ fun _ ↦ hf_bd _)
  have hmean_j (j : Fin n) : ∫ ω, f (Y j ω) ∂P = 0 := by
    rw [← hf_mean, ← hYp j, integral_map (hYm j).aemeasurable hf_m.aestronglyMeasurable]
  have hcross (j l : Fin n) (hjl : j ≠ l) : ∫ ω, ⟪f (Y j ω), f (Y l ω)⟫ ∂P = 0 := by
    have hbil := ((hYi.indepFun hjl).comp hf_m hf_m).integral_bilin
      (hint_j j) (hint_j l) (innerSL ℝ)
    simp only [Function.comp_apply] at hbil; rwa [hmean_j j, map_zero, zero_apply] at hbil
  have hint_in (j l : Fin n) : Integrable (fun ω ↦ ⟪f (Y j ω), f (Y l ω)⟫) P :=
    Integrable.of_bound ((hf_m.comp (hYm j)).aestronglyMeasurable.inner
      (hf_m.comp (hYm l)).aestronglyMeasurable) (M ^ 2) <| ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, sq]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hf_bd _) (hf_bd _) (norm_nonneg _) hM)
  have hdiag (j : Fin n) : ∫ ω, ⟪f (Y j ω), f (Y j ω)⟫ ∂P ≤ M ^ 2 :=
    (integral_mono (hint_in j j) (integrable_const (M ^ 2)) fun ω ↦ by
      rw [real_inner_self_eq_norm_sq]; exact pow_le_pow_left₀ (norm_nonneg _) (hf_bd _) 2).trans_eq
      (by simp)
  simp_rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹), mul_pow,
    ← real_inner_self_eq_norm_sq, sum_inner, inner_sum]
  rw [integral_const_mul,
    integral_finsetSum _ (fun j _ ↦ integrable_finsetSum _ (fun l _ ↦ hint_in j l))]
  have hsum : ∑ j, ∫ ω, ∑ l, ⟪f (Y j ω), f (Y l ω)⟫ ∂P =
      ∑ j, ∫ ω, ⟪f (Y j ω), f (Y j ω)⟫ ∂P :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_finsetSum _ (fun l _ ↦ hint_in j l)]
      exact Finset.sum_eq_single j (fun l _ hlj ↦ hcross j l hlj.symm)
        (fun hj ↦ absurd (Finset.mem_univ j) hj)
  rw [hsum]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hdiag j)
    (by positivity)).trans_eq ?_
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hn0]

private lemma barycentricStar_mse_le (hn : 0 < n) {η : ℝ} (hη : 0 < η) {μ ν : Measure ℝᵈ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2)
    (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Fin n → Ω → ℝᵈ} (hYm : ∀ j, Measurable (Y j))
    (hYp : ∀ j, P.map (Y j) = ν) (hYi : iIndepFun Y P) :
    ∫ ω, (∫ u, ‖(n : ℝ)⁻¹ • ∑ j : Fin n, popDensity η μ ν u (Y j ω) • Y j ω -
        popBarycentricMap η μ ν u‖ ^ 2 ∂μ) ∂P ≤ Real.exp (10 * η) / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let φ : ℝᵈ → ℝᵈ → ℝᵈ := fun u v ↦ if ‖u‖ ≤ 1 / 2 ∧ ‖v‖ ≤ 1 / 2 then
    popDensity η μ ν u v • v - popBarycentricMap η μ ν u else 0
  have hφ_meas : Measurable (Function.uncurry φ) := Measurable.ite
    ((isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
      (isClosed_le (continuous_norm.comp continuous_snd) continuous_const)).measurableSet
    ((((measurable_popDensity η μ ν).smul measurable_snd).sub
      ((measurable_popBarycentricMap η μ ν).comp measurable_fst))) measurable_const
  have hφ_bd (u v : ℝᵈ) : ‖φ u v‖ ≤ Real.exp (5 * η) := by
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
  have hm_prod : Measurable (fun q : Ω × ℝᵈ ↦ ‖(n : ℝ)⁻¹ • ∑ j : Fin n, φ q.2 (Y j q.1)‖ ^ 2) :=
    ((Finset.measurable_sum _ fun j _ ↦ hφ_meas.comp
      (measurable_snd.prodMk ((hYm j).comp measurable_fst))).const_smul (n : ℝ)⁻¹).norm.pow_const 2
  have hint_prod : Integrable (fun q : Ω × ℝᵈ ↦
      ‖(n : ℝ)⁻¹ • ∑ j : Fin n, φ q.2 (Y j q.1)‖ ^ 2) (P.prod μ) :=
    Integrable.of_bound hm_prod.aestronglyMeasurable (Real.exp (10 * η)) <| ae_of_all _ fun q ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_of_nonneg (by positivity),
        mul_pow, show Real.exp (10 * η) = (Real.exp (5 * η)) ^ 2 by
          rw [← Real.exp_nat_mul]; congr 1; ring]
      have htri : ‖∑ j : Fin n, φ q.2 (Y j q.1)‖ ≤ (n : ℝ) * Real.exp (5 * η) :=
        (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ ↦ hφ_bd _ _).trans_eq (by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      calc (n : ℝ)⁻¹ ^ 2 * ‖∑ j : Fin n, φ q.2 (Y j q.1)‖ ^ 2
          ≤ (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * Real.exp (5 * η)) ^ 2 := by gcongr
        _ = (Real.exp (5 * η)) ^ 2 := by field_simp [hn0]
  have h_ae_eq :
      (fun ω ↦ ∫ u, ‖(n : ℝ)⁻¹ • ∑ j : Fin n, popDensity η μ ν u (Y j ω) • Y j ω -
        popBarycentricMap η μ ν u‖ ^ 2 ∂μ) =ᵐ[P]
      fun ω ↦ ∫ u, ‖(n : ℝ)⁻¹ • ∑ j : Fin n, φ u (Y j ω)‖ ^ 2 ∂μ := by
    filter_upwards [ae_sample_ball hYm hYp hν] with ω hY
    refine integral_congr_ae (hμ.mono fun u hu ↦ ?_)
    have hφ_eq (j : Fin n) : φ u (Y j ω) =
        popDensity η μ ν u (Y j ω) • Y j ω - popBarycentricMap η μ ν u := by
      dsimp only [φ]; simp only [hu, hY j, and_self, ↓reduceIte]
    simp_rw [hφ_eq, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ n, smul_smul, inv_mul_cancel₀ hn0, one_smul]
  rw [integral_congr_ae h_ae_eq, ← integral_prod _ hint_prod, integral_prod_symm _ hint_prod]
  refine (integral_mono_ae hint_prod.integral_prod_right
    (integrable_const (Real.exp (10 * η) / (n : ℝ)))
    ((hμ.and (ae_popBarycentricMap_eq_integral hη hμ hν)).mono fun u ⟨hu, hbar⟩ ↦ ?_)).trans_eq
    (by simp)
  have hmean : ∫ v, φ u v ∂ν = 0 := by
    have hcongr : (fun v ↦ φ u v) =ᵐ[ν] fun v ↦
        popDensity η μ ν u v • v - popBarycentricMap η μ ν u :=
      hν.mono fun v hv ↦ by dsimp only [φ]; simp only [hu, hv, and_self, ↓reduceIte]
    have hint_pop : Integrable (fun v ↦ popDensity η μ ν u v • v) ν :=
      Integrable.of_bound (((measurable_popDensity η μ ν).comp
        (measurable_const.prodMk measurable_id)).smul measurable_id).aestronglyMeasurable
        (Real.exp (5 * η) / 2) (hν.mono fun v hv ↦ by
          rw [norm_smul, Real.norm_of_nonneg (popDensity_nonneg _ _ _ _ _)]
          exact (mul_le_mul (popDensity_le_exp_five_eta hη hμ hν hu) hv (norm_nonneg _)
            (Real.exp_pos _).le).trans_eq (by ring))
    rw [integral_congr_ae hcongr, integral_sub hint_pop (integrable_const _), integral_const,
      probReal_univ, one_smul, hbar, sub_self]
  exact (integral_avg_norm_sq_le_of_mean_zero hn hYm hYp hYi
    (hφ_meas.comp (measurable_const.prodMk measurable_id)) (Real.exp_pos _).le (hφ_bd u)
    hmean).trans_eq (by rw [← Real.exp_nat_mul]; congr 2; ring)

/-- **Theorem 3 (`thm:sample_complexity_map`, MSE)**: there exists `C > 0` depending only on `η`
such that `E[‖b_n - b_⋆‖_{L²(μ)}²] ≤ C / n`. -/
theorem sampleComplexity_map_mse {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ {d n : ℕ}, 0 < n →
      ∀ {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
        [IsProbabilityMeasure ν], (∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) → (∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {X Y : Fin n → Ω → EuclideanSpace ℝ (Fin d)},
          (∀ i, Measurable (X i)) → (∀ j, Measurable (Y j)) → (∀ i, P.map (X i) = μ) →
          (∀ j, P.map (Y j) = ν) → iIndepFun X P → iIndepFun Y P →
          IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P →
            ∫ ω, (∫ x, ‖empBarycentricMap η (fun i ↦ X i ω) (fun j ↦ Y j ω) x -
              popBarycentricMap η μ ν x‖ ^ 2 ∂μ) ∂P ≤ C / (n : ℝ) := by
  let C_grad : ℝ := (Real.exp (10 * η) / η ^ 2) * (2 * Real.exp (10 * η))
  let C_pot : ℝ := popToEmpConst η * (C_grad + 1) + C_grad
  let C : ℝ := 2 * Real.exp (10 * η) + η ^ 2 * Real.exp (8 * η) * C_pot
  refine ⟨C, by have := popToEmpConst_pos hη; positivity,
    fun {d n} hn {μ ν} _ _ hμ hν {Ω} _ {P} _ {X Y} hXm hYm hXp hYp hXi hYi hXY ↦ ?_⟩
  have hint_lhs : Integrable (fun ω ↦ ∫ x,
      ‖empBarycentricMap η (fun i ↦ X i ω) (fun j ↦ Y j ω) x -
        popBarycentricMap η μ ν x‖ ^ 2 ∂μ) P := by
    refine Integrable.of_bound (measurable_empBarycentric_sub_pop_sq η μ ν hXm hYm
      ).aestronglyMeasurable 1 <| (ae_sample_ball hYm hYp hν).mono fun ω hY ↦ ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact (integral_mono_ae (integrable_barycentric_diff_sq_mu hn hη hν hY) (integrable_const 1)
      (ae_of_all _ fun u ↦ pow_le_one₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by
        linarith [norm_empBarycentricMap_le hn hη (fun i ↦ X i ω) (fun j ↦ Y j ω) hY u,
          norm_popBarycentricMap_le hη μ ν hν u])))).trans_eq (by simp)
  have hterm1 := barycentricStar_mse_le hn hη hμ hν hYm hYp hYi
  have hT1_int : Integrable (fun ω ↦ ∫ u, ‖(n : ℝ)⁻¹ • ∑ j : Fin n,
      popDensity η μ ν u (Y j ω) • Y j ω - popBarycentricMap η μ ν u‖ ^ 2 ∂μ) P := by
    have hm : Measurable (fun ω ↦ ∫ u, ‖(n : ℝ)⁻¹ • ∑ j : Fin n,
        popDensity η μ ν u (Y j ω) • Y j ω - popBarycentricMap η μ ν u‖ ^ 2 ∂μ) :=
      (((Finset.measurable_sum _ fun j _ ↦ ((measurable_popDensity η μ ν).comp
        (measurable_snd.prodMk ((hYm j).comp measurable_fst))).smul
        ((hYm j).comp measurable_fst)).const_smul (n : ℝ)⁻¹).sub
        ((measurable_popBarycentricMap η μ ν).comp measurable_snd)).norm.pow_const
        2 |>.stronglyMeasurable.integral_prod_right'.measurable
    refine Integrable.of_bound hm.aestronglyMeasurable ((Real.exp (5 * η) / 2 + 1 / 2) ^ 2) <|
      (ae_sample_ball hYm hYp hν).mono fun ω hY ↦ ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact (integral_mono_ae (integrable_barycentricStar_diff_sq_mu hn hη hμ hν hY)
      (integrable_const _) (hμ.mono fun u hu ↦ pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (add_le_add (norm_barycentricStar_le hn hη hμ hν hY hu)
          (norm_popBarycentricMap_le hη μ ν hν u))) 2)).trans_eq (by simp)
  have hF_int := integrable_integral_empPotF_sub_barFStar_sq hn hη hμ hν hXm hYm hXp hYp
  have hG_int := integrable_empPotVecG_sub_barGStar_sq hn hη hμ hν hXm hYm hXp hYp
  have hG_le := integral_empPotVecG_sub_barGStar_sq_le hn hη hμ hν hXm hYm hXp hYp hXi hYi hXY
  have hF_le := integral_L2_empPotF_sub_barFStar_le hn hη hμ hν hXm hYm hXp hYp hXi hYi hXY
  have hint_all := integral_mono_ae hint_lhs
    ((hT1_int.const_mul 2).add ((hF_int.add hG_int).const_mul (η ^ 2 * Real.exp (8 * η))))
    (((ae_sample_ball hXm hXp hμ).and (ae_sample_ball hYm hYp hν)).mono fun _ ⟨hX, hY⟩ ↦
      barycentric_diff_sq_integral_le hn hη hμ hν hX hY)
  have h1 := integral_add (hT1_int.const_mul 2)
    ((hF_int.add hG_int).const_mul (η ^ 2 * Real.exp (8 * η)))
  have h2 := integral_add hF_int hG_int
  dsimp only [Pi.add_apply] at h1 h2 hint_all
  rw [h1, integral_const_mul, integral_const_mul, h2] at hint_all
  exact hint_all.trans ((add_le_add (mul_le_mul_of_nonneg_left hterm1 zero_le_two)
    (mul_le_mul_of_nonneg_left (add_le_add hF_le hG_le) (by positivity))).trans_eq
    (by dsimp only [C, C_pot, C_grad]; ring))

/-- **Theorem 3 (`thm:sample_complexity_map`, high probability)**: there exists `C > 0` depending
only on `η` such that for all `t > 0`, with probability at least `1 - 8 * exp (-t)`,
`‖b_n - b_⋆‖_{L²(μ)}² ≤ C * t / n`. -/
theorem sampleComplexity_map_tail {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ {d n : ℕ}, 0 < n →
      ∀ {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
        [IsProbabilityMeasure ν], (∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) → (∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {X Y : Fin n → Ω → EuclideanSpace ℝ (Fin d)},
          (∀ i, Measurable (X i)) → (∀ j, Measurable (Y j)) → (∀ i, P.map (X i) = μ) →
          (∀ j, P.map (Y j) = ν) → iIndepFun X P → iIndepFun Y P →
          IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P → ∀ {t : ℝ}, 0 < t →
            1 - 8 * Real.exp (-t) ≤ P.real {ω |
                ∫ x, ‖empBarycentricMap η (fun i ↦ X i ω) (fun j ↦ Y j ω) x -
                  popBarycentricMap η μ ν x‖ ^ 2 ∂μ ≤ C * t / (n : ℝ)} ∧
              P.real {ω | C * t / (n : ℝ) <
                ∫ x, ‖empBarycentricMap η (fun i ↦ X i ω) (fun j ↦ Y j ω) x -
                  popBarycentricMap η μ ν x‖ ^ 2 ∂μ} ≤ 8 * Real.exp (-t) := by
  let C_grad : ℝ := (Real.exp (10 * η) / η ^ 2) * (16 * (1 + Real.exp (5 * η)) ^ 2)
  let C_ker : ℝ := 2 * (Real.exp (2 * η) / η) ^ 2 * (32 * Real.exp (2 * η)) +
    2 * Real.exp (10 * η) * C_grad
  let C : ℝ := 2 * (8 * Real.exp (10 * η)) + η ^ 2 * Real.exp (8 * η) * (C_ker + C_grad)
  refine ⟨C, by positivity,
    fun {d n} hn {μ ν} _ _ hμ hν {Ω} _ {P} _ {X Y} hXm hYm hXp hYp hXi hYi hXY {t} ht ↦ ?_⟩
  have h1_tail := measureReal_integral_empBarycentricStar_sq_gt_le hn hη hμ hν hYi hYm hYp ht
  have h2_tail := measureReal_integral_kernelExpG_sq_gt_le (μ := μ) hn hη hYi hYm hYp ht
  have h3_tail :=
    measureReal_empDualGradNormSqMat_gt_le hn hη hμ hν hXm hYm hXp hYp hXi hYi hXY ht
  let A := {ω | 8 * Real.exp (10 * η) * t / (n : ℝ) <
    ∫ u, ‖(n : ℝ)⁻¹ • ∑ j : Fin n, popDensity η μ ν u (Y j ω) • Y j ω -
      popBarycentricMap η μ ν u‖ ^ 2 ∂μ}
  let B := {ω | 32 * Real.exp (2 * η) * t / (n : ℝ) <
    ∫ u, ((n : ℝ)⁻¹ * ∑ j : Fin n,
        Real.exp (-η * ‖u - Y j ω‖ ^ 2 + η * popDualPotentialG η μ ν (Y j ω)) -
      ∫ y', Real.exp (-η * ‖u - y'‖ ^ 2 + η * popDualPotentialG η μ ν y') ∂ν) ^ 2 ∂μ}
  let E := {ω | 16 * (1 + Real.exp (5 * η)) ^ 2 * t / (n : ℝ) <
    empDualGradNormSqMat η (fun i j ↦ ‖X i ω - Y j ω‖ ^ 2)
      (fun i ↦ popDualPotentialF η μ ν (X i ω)) (fun j ↦ popDualPotentialG η μ ν (Y j ω))}
  let N_null := {ω | ¬ (∀ i, ‖X i ω‖ ≤ 1 / 2) ∨ ¬ (∀ j, ‖Y j ω‖ ≤ 1 / 2)}
  have hN_null : P.real N_null = 0 := measureReal_not_sample_ball_eq_zero hμ hν hXm hYm hXp hYp
  let G := {ω | ∫ x, ‖empBarycentricMap η (fun i ↦ X i ω) (fun j ↦ Y j ω) x -
    popBarycentricMap η μ ν x‖ ^ 2 ∂μ ≤ C * t / (n : ℝ)}
  have hG_meas : MeasurableSet G :=
    measurableSet_le (measurable_empBarycentric_sub_pop_sq η μ ν hXm hYm) measurable_const
  have hsub : Gᶜ ⊆ A ∪ B ∪ E ∪ N_null := fun ω hω ↦ by
    simp only [Set.mem_compl_iff, G, Set.mem_ofPred_eq, not_le] at hω
    by_cases hball : (∀ i, ‖X i ω‖ ≤ 1 / 2) ∧ (∀ j, ‖Y j ω‖ ≤ 1 / 2)
    · by_contra hnot
      simp only [Set.mem_union, A, B, E, N_null, Set.mem_ofPred_eq, not_or, not_lt, not_not]
        at hnot
      rcases hnot with ⟨⟨⟨hA, hB⟩, hE⟩, -⟩
      have hG_norm : (n : ℝ)⁻¹ * ∑ j : Fin n,
          (empPotVecG η (fun i ↦ X i ω) (fun j ↦ Y j ω) j -
            barGStar η μ ν (fun j ↦ Y j ω) (Y j ω)) ^ 2 ≤ C_grad * t / (n : ℝ) :=
        ((empPotVecG_sub_barGStar_sq_le_grad hn hη hμ hν hball.1 hball.2).trans
          (mul_le_mul_of_nonneg_left hE (by positivity))).trans_eq (by dsimp only [C_grad]; ring)
      have hF_norm : ∫ u, (empDualPotentialF η (fun i ↦ X i ω) (fun j ↦ Y j ω) u -
          barFStar η μ ν (fun j ↦ Y j ω) u) ^ 2 ∂μ ≤ C_ker * t / (n : ℝ) :=
        ((empDualPotentialF_L2_le_of_kernel_and_empG hn hη hμ hν hball.1 hball.2).trans
          (add_le_add (mul_le_mul_of_nonneg_left hB (by positivity))
            (mul_le_mul_of_nonneg_left hG_norm (by positivity)))).trans_eq
          (by dsimp only [C_ker]; ring)
      have h_all : ∫ x, ‖empBarycentricMap η (fun i ↦ X i ω) (fun j ↦ Y j ω) x -
          popBarycentricMap η μ ν x‖ ^ 2 ∂μ ≤ C * t / (n : ℝ) :=
        ((barycentric_diff_sq_integral_le hn hη hμ hν hball.1 hball.2).trans
          (add_le_add (mul_le_mul_of_nonneg_left hA zero_le_two)
            (mul_le_mul_of_nonneg_left (add_le_add hF_norm hG_norm) (by positivity)))).trans_eq
          (by dsimp only [C]; ring)
      exact absurd h_all (not_le_of_gt hω)
    · exact Or.inr (by simp only [N_null, Set.mem_ofPred_eq]; tauto)
  have hres := union_four_bad_le hG_meas hsub h1_tail h2_tail h3_tail (le_of_eq hN_null)
  have hcompl : {ω | C * t / (n : ℝ) <
      ∫ x, ‖empBarycentricMap η (fun i ↦ X i ω) (fun j ↦ Y j ω) x -
        popBarycentricMap η μ ν x‖ ^ 2 ∂μ} = Gᶜ := by ext ω; simp [G]
  rw [hcompl]
  exact ⟨hres.1.trans_eq' (by ring), hres.2.trans_eq (by ring)⟩

end MapSampleComplexity

end Papers.arxiv_2206_13472
