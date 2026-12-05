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
import Papers.arxiv_2206_13472.SampleComplexityMap
import Papers.arxiv_2206_13472.TailBounds

/-!
# Sample Complexity of Entropic Optimal Transport Densities and Couplings

Finite-sample expectation and high-probability deviation bounds for the empirical entropic optimal
transport density `p_n` and coupling `π_n` from Rigollet and Stromme, *On the sample complexity of
entropic optimal transport* (`arXiv:2206.13472`), under bounded support `‖x‖ ≤ 1 / 2`,
`‖y‖ ≤ 1 / 2` and independent i.i.d. samples `X, Y`:

* Density MSE bound `E[‖p_n - p_⋆‖_{L²(μ ⊗ ν)}²] ≤ C / n` with dimension-free constant `C > 0`
  depending only on `η` (`sampleComplexity_density_mse`).
* Joint `1 - 16 * exp (-t)` high-probability bound for both `‖p_n - p_⋆‖_{L²(μ_n ⊗ ν_n)}²` and
  `‖p_n - p_⋆‖_{L²(μ ⊗ ν)}²` (`sampleComplexity_density_tail`).
* Sub-Gaussian `1 - 18 * exp (-t²)` coupling deviation
  `|∫ φ dπ_⋆ - ∫ φ dπ_n| ≤ C * ‖φ‖_{L^∞(μ ⊗ ν)} * t / √n` for bounded measurable `φ`
  (`sampleComplexity_coupling_tail`).

## Main declarations

* `ProbabilityTheory.EntropicOT.sampleComplexity_density_mse`
* `ProbabilityTheory.EntropicOT.sampleComplexity_density_tail`
* `ProbabilityTheory.EntropicOT.sampleComplexity_coupling_tail`

## Source correspondence

Corresponds to `main.tex`:
* Section 3.1 (`\label{thm:sample_complexity_density}`), Section 4.2, Appendix A.5
  (`\label{subsec:proof_densities_full}`): `sampleComplexity_density_mse`,
  `sampleComplexity_density_tail`.
* Section 3.1 (`\label{thm:main_conv}`), Section 4.3 (`\label{subsec:main_conv}`):
  `sampleComplexity_coupling_tail`.

-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2206_13472

/-! ### 1. Density Sample Complexity -/

section DensitySampleComplexity

section Helpers

variable {d n : ℕ}
local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

private lemma measurable_empDensity_sub_pop_sq_prod (η : ℝ) (μ ν : Measure ℝᵈ)
    [SFinite μ] [SFinite ν] {Ω : Type*} [MeasurableSpace Ω] {X Y : Fin n → Ω → ℝᵈ}
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ j, Measurable (Y j)) :
    Measurable fun ω ↦ ∫ z : ℝᵈ × ℝᵈ,
      (empDensity η (fun i ↦ X i ω) (fun j ↦ Y j ω) z.1 z.2 -
        popDensity η μ ν z.1 z.2) ^ 2 ∂(μ.prod ν) := by
  have hm_emp :
      Measurable (fun q : Ω × (ℝᵈ × ℝᵈ) ↦
        empDensity η (fun i ↦ X i q.1) (fun j ↦ Y j q.1) q.2.1 q.2.2) :=
    measurable_empDensity_comp η ((Measurable.of_eval hXm).comp measurable_fst)
      ((Measurable.of_eval hYm).comp measurable_fst)
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
  exact ((hm_emp.sub ((measurable_popDensity η μ ν).comp measurable_snd)).pow_const 2
    ).stronglyMeasurable.integral_prod_right'.measurable

private lemma measurable_empDensity_sub_pop_sq_emp (η : ℝ) (μ ν : Measure ℝᵈ)
    [SFinite ν] {Ω : Type*} [MeasurableSpace Ω] {X Y : Fin n → Ω → ℝᵈ}
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ j, Measurable (Y j)) :
    Measurable fun ω ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
      (empDensity η (fun k ↦ X k ω) (fun l ↦ Y l ω) (X i ω) (Y j ω) -
        popDensity η μ ν (X i ω) (Y j ω)) ^ 2 := by
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
    Finset.measurable_sum _ fun j _ ↦ ?_)
  have hm_emp : Measurable fun ω ↦
      empDensity η (fun k ↦ X k ω) (fun l ↦ Y l ω) (X i ω) (Y j ω) :=
    measurable_empDensity_comp η (Measurable.of_eval hXm) (Measurable.of_eval hYm)
      (hXm i) (hYm j)
  exact (hm_emp.sub ((measurable_popDensity η μ ν).comp ((hXm i).prodMk (hYm j)))).pow_const 2

private lemma density_emp_L2_le (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) {x y : Fin n → ℝᵈ}
    (hx : ∀ i, ‖x i‖ ≤ 1 / 2) (hy : ∀ j, ‖y j‖ ≤ 1 / 2) :
    (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        (empDensity η x y (x i) (y j) - popDensity η μ ν (x i) (y j)) ^ 2 ≤
      2 * η ^ 2 * Real.exp (8 * η) * (Real.exp (10 * η) / η ^ 2) *
        empDualGradNormSqStar η μ ν x y := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpt (i j : Fin n) :
      (empDensity η x y (x i) (y j) - popDensity η μ ν (x i) (y j)) ^ 2 ≤
        2 * η ^ 2 * Real.exp (8 * η) *
          ((empPotVecF η x y i - barFStar η μ ν y (x i)) ^ 2 +
            (empPotVecG η x y j - barGStar η μ ν y (y j)) ^ 2) := by
    have hs := density_sub_pop_sq_le hn hη hμ hν hx hy (hx i) (hy j)
    rwa [empDualPotentialF_apply_sample η x y i, empDualPotentialG_apply_sample hn hη x y j] at hs
  have hsum : (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        (empDensity η x y (x i) (y j) - popDensity η μ ν (x i) (y j)) ^ 2 ≤
      2 * η ^ 2 * Real.exp (8 * η) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, (empPotVecF η x y i - barFStar η μ ν y (x i)) ^ 2 +
          (n : ℝ)⁻¹ * ∑ j : Fin n, (empPotVecG η x y j - barGStar η μ ν y (y j)) ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ ↦
        Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun j _ ↦ hpt i j)
      (by positivity : 0 ≤ (n : ℝ)⁻¹ ^ 2)
    refine h1.trans_eq ?_
    have hcomm : ∑ i : Fin n, ∑ j : Fin n, (empPotVecG η x y j - barGStar η μ ν y (y j)) ^ 2 =
        (n : ℝ) * ∑ j : Fin n, (empPotVecG η x y j - barGStar η μ ν y (y j)) ^ 2 := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
    simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    rw [hcomm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    field_simp [hn0]
  have h_eb : (n : ℝ)⁻¹ * ∑ i : Fin n, (empPotVecF η x y i - barFStar η μ ν y (x i)) ^ 2 +
      (n : ℝ)⁻¹ * ∑ j : Fin n, (empPotVecG η x y j - barGStar η μ ν y (y j)) ^ 2 ≤
      (Real.exp (10 * η) / η ^ 2) * empDualGradNormSqStar η μ ν x y := by
    have heb := empPairNormSq_sub_bar_le hn hη hμ hν hx hy
    rw [empPairNormSq_def, empPairInner_def] at heb
    have heq : (n : ℝ)⁻¹ * ∑ i : Fin n, (empPotVecF η x y i - barFStar η μ ν y (x i)) ^ 2 +
        (n : ℝ)⁻¹ * ∑ j : Fin n, (empPotVecG η x y j - barGStar η μ ν y (y j)) ^ 2 =
        (n : ℝ)⁻¹ * ∑ i : Fin n, (empPotVecF η x y i - barFStar η μ ν y (x i)) *
          (empPotVecF η x y i - barFStar η μ ν y (x i)) +
        (n : ℝ)⁻¹ * ∑ j : Fin n, (empPotVecG η x y j - barGStar η μ ν y (y j)) *
          (empPotVecG η x y j - barGStar η μ ν y (y j)) := by
      congr 1 <;> congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ sq _
    rwa [heq]
  calc (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        (empDensity η x y (x i) (y j) - popDensity η μ ν (x i) (y j)) ^ 2
      ≤ 2 * η ^ 2 * Real.exp (8 * η) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, (empPotVecF η x y i - barFStar η μ ν y (x i)) ^ 2 +
            (n : ℝ)⁻¹ * ∑ j : Fin n,
              (empPotVecG η x y j - barGStar η μ ν y (y j)) ^ 2) := hsum
    _ ≤ 2 * η ^ 2 * Real.exp (8 * η) *
          ((Real.exp (10 * η) / η ^ 2) * empDualGradNormSqStar η μ ν x y) :=
        mul_le_mul_of_nonneg_left h_eb (by positivity)
    _ = _ := by ring

private lemma integrable_density_diff_sq_prod (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) {x y : Fin n → ℝᵈ}
    (hx : ∀ i, ‖x i‖ ≤ 1 / 2) (hy : ∀ j, ‖y j‖ ≤ 1 / 2) :
    Integrable (fun z : ℝᵈ × ℝᵈ ↦
      (empDensity η x y z.1 z.2 - popDensity η μ ν z.1 z.2) ^ 2) (μ.prod ν) := by
  have hm : Measurable (fun z : ℝᵈ × ℝᵈ ↦
      (empDensity η x y z.1 z.2 - popDensity η μ ν z.1 z.2) ^ 2) :=
    ((measurable_empDensity_comp η measurable_const measurable_const
      measurable_fst measurable_snd).sub (measurable_popDensity η μ ν)).pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable ((2 * Real.exp (5 * η)) ^ 2) <|
    ((Measure.quasiMeasurePreserving_fst.ae hμ).and
      (Measure.quasiMeasurePreserving_snd.ae hν)).mono fun z ⟨hz1, hz2⟩ ↦ ?_
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  have h1 := empDensity_le_exp_five_eta hn hη hx hy hz1 hz2
  have h2 := popDensity_le_exp_five_eta hη hμ hν hz1 (y := z.2)
  have h3 := (empDensity_pos η x y z.1 z.2).le
  have h4 := popDensity_nonneg η μ ν z.1 z.2
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2

private lemma density_pop_L2_le (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {μ ν : Measure ℝᵈ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) {x y : Fin n → ℝᵈ}
    (hx : ∀ i, ‖x i‖ ≤ 1 / 2) (hy : ∀ j, ‖y j‖ ≤ 1 / 2) :
    ∫ z : ℝᵈ × ℝᵈ,
        (empDensity η x y z.1 z.2 - popDensity η μ ν z.1 z.2) ^ 2 ∂(μ.prod ν) ≤
      2 * η ^ 2 * Real.exp (8 * η) *
        (∫ u, (empDualPotentialF η x y u - barFStar η μ ν y u) ^ 2 ∂μ +
          ∫ v, (empDualPotentialG η x y v - barGStar η μ ν y v) ^ 2 ∂ν) := by
  have hint := integrable_density_diff_sq_prod hn hη hμ hν hx hy
  have hintF := integrable_empPotF_sub_barFStar_sq_mu hn hη hμ hν hx hy
  have hintG := integrable_empPotG_sub_barGStar_sq_nu (μ := μ) hn hη hν hx hy
  have hmF : Measurable fun u ↦ (empDualPotentialF η x y u - barFStar η μ ν y u) ^ 2 :=
    ((measurable_empPotF_comp η measurable_const measurable_const measurable_id).sub
      ((measurable_barFStar η μ ν).comp (measurable_const.prodMk measurable_id))).pow_const 2
  have hmG : Measurable fun v ↦ (empDualPotentialG η x y v - barGStar η μ ν y v) ^ 2 :=
    ((measurable_empPotG_comp η measurable_const measurable_const measurable_id).sub
      ((measurable_barGStar η μ ν).comp (measurable_const.prodMk measurable_id))).pow_const 2
  have hpt : (fun z : ℝᵈ × ℝᵈ ↦
      (empDensity η x y z.1 z.2 - popDensity η μ ν z.1 z.2) ^ 2) ≤ᵐ[μ.prod ν] fun z ↦
      2 * η ^ 2 * Real.exp (8 * η) *
        ((empDualPotentialF η x y z.1 - barFStar η μ ν y z.1) ^ 2 +
          (empDualPotentialG η x y z.2 - barGStar η μ ν y z.2) ^ 2) :=
    ((Measure.quasiMeasurePreserving_fst.ae hμ).and
      (Measure.quasiMeasurePreserving_snd.ae hν)).mono fun _ ⟨hu, hv⟩ ↦
      density_sub_pop_sq_le hn hη hμ hν hx hy hu hv
  have hint_mono := integral_mono_ae hint
    ((hintF.comp_fst ν |>.add (hintG.comp_snd μ)).const_mul (2 * η ^ 2 * Real.exp (8 * η))) hpt
  have h1 := integral_add (hintF.comp_fst ν) (hintG.comp_snd μ)
  dsimp only [Pi.add_apply] at h1 hint_mono
  rw [integral_const_mul, h1, integral_prod_fst μ ν hmF, integral_prod_snd μ ν hmG] at hint_mono
  exact hint_mono

end Helpers

/-- Expected `L²(μ ⊗ ν)` squared error bound for the empirical entropic optimal transport density:
for every `η > 0`, there exists `C > 0` depending only on `η` such that
`E[‖p_n - p_⋆‖_{L²(μ ⊗ ν)}²] ≤ C / n`. -/
theorem sampleComplexity_density_mse {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ {d n : ℕ}, 0 < n →
      ∀ {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
        [IsProbabilityMeasure ν], (∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) → (∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {X Y : Fin n → Ω → EuclideanSpace ℝ (Fin d)},
          (∀ i, Measurable (X i)) → (∀ j, Measurable (Y j)) → (∀ i, P.map (X i) = μ) →
          (∀ j, P.map (Y j) = ν) → iIndepFun X P → iIndepFun Y P →
          IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P →
            ∫ ω, (∫ z, (empDensity η (fun i ↦ X i ω) (fun j ↦ Y j ω) z.1 z.2 -
              popDensity η μ ν z.1 z.2) ^ 2 ∂(μ.prod ν)) ∂P ≤ C / (n : ℝ) := by
  let C_grad : ℝ := (Real.exp (10 * η) / η ^ 2) * (2 * Real.exp (10 * η))
  let C : ℝ := 4 * η ^ 2 * Real.exp (8 * η) * popToEmpConst η * (C_grad + 1)
  refine ⟨C, by have := popToEmpConst_pos hη; positivity,
    fun {d n} hn {μ ν} _ _ hμ hν {Ω} _ {P} _ {X Y} hXm hYm hXp hYp hXi hYi hXY ↦ ?_⟩
  have hm_lhs := measurable_empDensity_sub_pop_sq_prod η μ ν hXm hYm
  have hint_lhs : Integrable (fun ω ↦ ∫ z,
      (empDensity η (fun i ↦ X i ω) (fun j ↦ Y j ω) z.1 z.2 -
        popDensity η μ ν z.1 z.2) ^ 2 ∂(μ.prod ν)) P := by
    refine Integrable.of_bound hm_lhs.aestronglyMeasurable ((2 * Real.exp (5 * η)) ^ 2) ?_
    filter_upwards [ae_sample_ball hXm hXp hμ, ae_sample_ball hYm hYp hν] with ω hX hY
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    refine (integral_mono_ae (integrable_density_diff_sq_prod hn hη hμ hν hX hY)
      (integrable_const ((2 * Real.exp (5 * η)) ^ 2))
      (((Measure.quasiMeasurePreserving_fst.ae hμ).and
        (Measure.quasiMeasurePreserving_snd.ae hν)).mono fun z ⟨hz1, hz2⟩ ↦ by
        dsimp only; rw [← sq_abs]
        have h1 := empDensity_le_exp_five_eta hn hη hX hY hz1 hz2
        have h2 := popDensity_le_exp_five_eta hη hμ hν hz1 (y := z.2)
        have h3 := (empDensity_pos η (fun i ↦ X i ω) (fun j ↦ Y j ω) z.1 z.2).le
        have h4 := popDensity_nonneg η μ ν z.1 z.2
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_le.mpr ⟨by linarith, by linarith⟩) 2)).trans_eq (by simp)
  have hF_int := integrable_integral_empPotF_sub_barFStar_sq hn hη hμ hν hXm hYm hXp hYp
  have hG_int := integrable_integral_empPotG_sub_barGStar_sq hn hη hν hXm hYm hXp hYp hμ
  have hF_le := integral_L2_empPotF_sub_barFStar_le hn hη hμ hν hXm hYm hXp hYp hXi hYi hXY
  have hG_le := integral_L2_empPotG_sub_barGStar_le hn hη hμ hν hXm hYm hXp hYp hXi hYi hXY
  have hint_all := integral_mono_ae hint_lhs
    ((hF_int.add hG_int).const_mul (2 * η ^ 2 * Real.exp (8 * η)))
    (((ae_sample_ball hXm hXp hμ).and (ae_sample_ball hYm hYp hν)).mono fun _ ⟨hX, hY⟩ ↦
      density_pop_L2_le hn hη hμ hν hX hY)
  have h1 := integral_add hF_int hG_int
  dsimp only [Pi.add_apply] at h1 hint_all
  rw [integral_const_mul, h1] at hint_all
  calc ∫ ω, (∫ z, (empDensity η (fun i ↦ X i ω) (fun j ↦ Y j ω) z.1 z.2 -
          popDensity η μ ν z.1 z.2) ^ 2 ∂(μ.prod ν)) ∂P
      ≤ 2 * η ^ 2 * Real.exp (8 * η) *
          (∫ ω, (∫ u, (empDualPotentialF η (fun i ↦ X i ω) (fun j ↦ Y j ω) u -
              barFStar η μ ν (fun j ↦ Y j ω) u) ^ 2 ∂μ) ∂P +
            ∫ ω, (∫ v, (empDualPotentialG η (fun i ↦ X i ω) (fun j ↦ Y j ω) v -
              barGStar η μ ν (fun j ↦ Y j ω) v) ^ 2 ∂ν) ∂P) := hint_all
    _ ≤ 2 * η ^ 2 * Real.exp (8 * η) *
          ((popToEmpConst η * (C_grad + 1)) / (n : ℝ) +
            (popToEmpConst η * (C_grad + 1)) / (n : ℝ)) := by gcongr
    _ = C / (n : ℝ) := by dsimp only [C, C_grad]; ring

/-- Joint high-probability deviation bound for the empirical entropic optimal transport density:
for every `η > 0`, there exists `C > 0` depending only on `η` such that for all `t > 0`, with
probability at least `1 - 16 * exp (-t)`, both `‖p_n - p_⋆‖_{L²(μ_n ⊗ ν_n)}² ≤ C * t / n` and
`‖p_n - p_⋆‖_{L²(μ ⊗ ν)}² ≤ C * t / n` hold simultaneously. -/
theorem sampleComplexity_density_tail {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ {d n : ℕ}, 0 < n →
      ∀ {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
        [IsProbabilityMeasure ν], (∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) → (∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {X Y : Fin n → Ω → EuclideanSpace ℝ (Fin d)},
          (∀ i, Measurable (X i)) → (∀ j, Measurable (Y j)) → (∀ i, P.map (X i) = μ) →
          (∀ j, P.map (Y j) = ν) → iIndepFun X P → iIndepFun Y P →
          IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P → ∀ {t : ℝ}, 0 < t →
            1 - 16 * Real.exp (-t) ≤ P.real {ω |
                (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
                    (empDensity η (fun k ↦ X k ω) (fun l ↦ Y l ω) (X i ω) (Y j ω) -
                      popDensity η μ ν (X i ω) (Y j ω)) ^ 2 ≤ C * t / (n : ℝ) ∧
                  ∫ z, (empDensity η (fun k ↦ X k ω) (fun l ↦ Y l ω) z.1 z.2 -
                    popDensity η μ ν z.1 z.2) ^ 2 ∂(μ.prod ν) ≤ C * t / (n : ℝ)} ∧
              P.real {ω | C * t / (n : ℝ) <
                  (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
                    (empDensity η (fun k ↦ X k ω) (fun l ↦ Y l ω) (X i ω) (Y j ω) -
                      popDensity η μ ν (X i ω) (Y j ω)) ^ 2 ∨
                C * t / (n : ℝ) <
                  ∫ z, (empDensity η (fun k ↦ X k ω) (fun l ↦ Y l ω) z.1 z.2 -
                    popDensity η μ ν z.1 z.2) ^ 2 ∂(μ.prod ν)} ≤ 16 * Real.exp (-t) := by
  let C_grad : ℝ := (Real.exp (10 * η) / η ^ 2) * (16 * (1 + Real.exp (5 * η)) ^ 2)
  let C_ker : ℝ := 2 * (Real.exp (2 * η) / η) ^ 2 * (32 * Real.exp (2 * η)) +
    2 * Real.exp (10 * η) * C_grad
  let C_emp : ℝ := 2 * η ^ 2 * Real.exp (8 * η) * C_grad
  let C_pop : ℝ := 4 * η ^ 2 * Real.exp (8 * η) * C_ker
  let C : ℝ := max C_emp C_pop
  refine ⟨C, lt_of_lt_of_le (by positivity : 0 < C_emp) (le_max_left _ _),
    fun {d n} hn {μ ν} _ _ hμ hν {Ω} _ {P} _ {X Y} hXm hYm hXp hYp hXi hYi hXY {t} ht ↦ ?_⟩
  have hK1_tail := measureReal_integral_kernelExpG_sq_gt_le (μ := μ) hn hη hYi hYm hYp ht
  have hK2_tail := measureReal_integral_kernelExpF_sq_gt_le hn hη hμ hν hXi hXm hXp ht
  have hE_tail :=
    measureReal_empDualGradNormSqMat_gt_le hn hη hμ hν hXm hYm hXp hYp hXi hYi hXY ht
  let A := {ω | 32 * Real.exp (2 * η) * t / (n : ℝ) <
    ∫ u, ((n : ℝ)⁻¹ * ∑ j : Fin n,
        Real.exp (-η * ‖u - Y j ω‖ ^ 2 + η * popDualPotentialG η μ ν (Y j ω)) -
      ∫ y', Real.exp (-η * ‖u - y'‖ ^ 2 + η * popDualPotentialG η μ ν y') ∂ν) ^ 2 ∂μ}
  let B := {ω | 32 * Real.exp (2 * η) * t / (n : ℝ) <
    ∫ v, ((n : ℝ)⁻¹ * ∑ i : Fin n,
        Real.exp (-η * ‖X i ω - v‖ ^ 2 + η * popDualPotentialF η μ ν (X i ω)) -
      ∫ x', Real.exp (-η * ‖x' - v‖ ^ 2 + η * popDualPotentialF η μ ν x') ∂μ) ^ 2 ∂ν}
  let E := {ω | 16 * (1 + Real.exp (5 * η)) ^ 2 * t / (n : ℝ) <
    empDualGradNormSqMat η (fun i j ↦ ‖X i ω - Y j ω‖ ^ 2)
      (fun i ↦ popDualPotentialF η μ ν (X i ω)) (fun j ↦ popDualPotentialG η μ ν (Y j ω))}
  let N_null := {ω | ¬ (∀ i, ‖X i ω‖ ≤ 1 / 2) ∨ ¬ (∀ j, ‖Y j ω‖ ≤ 1 / 2)}
  have hN_null : P.real N_null = 0 := measureReal_not_sample_ball_eq_zero hμ hν hXm hYm hXp hYp
  let G := {ω | (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
      (empDensity η (fun k ↦ X k ω) (fun l ↦ Y l ω) (X i ω) (Y j ω) -
        popDensity η μ ν (X i ω) (Y j ω)) ^ 2 ≤ C * t / (n : ℝ) ∧
    ∫ z, (empDensity η (fun k ↦ X k ω) (fun l ↦ Y l ω) z.1 z.2 -
      popDensity η μ ν z.1 z.2) ^ 2 ∂(μ.prod ν) ≤ C * t / (n : ℝ)}
  have hG_meas : MeasurableSet G :=
    (measurableSet_le (measurable_empDensity_sub_pop_sq_emp η μ ν hXm hYm)
      measurable_const).inter
      (measurableSet_le (measurable_empDensity_sub_pop_sq_prod η μ ν hXm hYm) measurable_const)
  have hsub : Gᶜ ⊆ A ∪ B ∪ E ∪ N_null := fun ω hω ↦ by
    simp only [Set.mem_compl_iff, G, Set.mem_ofPred_eq, not_and_or, not_le] at hω
    by_cases hball : (∀ i, ‖X i ω‖ ≤ 1 / 2) ∧ (∀ j, ‖Y j ω‖ ≤ 1 / 2)
    · by_contra hnot
      simp only [Set.mem_union, A, B, E, N_null, Set.mem_ofPred_eq, not_or, not_lt, not_not]
        at hnot
      rcases hnot with ⟨⟨⟨hA, hB⟩, hE⟩, -⟩
      have hemp_bd : (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
          (empDensity η (fun k ↦ X k ω) (fun l ↦ Y l ω) (X i ω) (Y j ω) -
            popDensity η μ ν (X i ω) (Y j ω)) ^ 2 ≤ C_emp * t / (n : ℝ) :=
        ((density_emp_L2_le hn hη hμ hν hball.1 hball.2).trans
          (mul_le_mul_of_nonneg_left hE (by positivity))).trans_eq
          (by dsimp only [C_emp, C_grad]; ring)
      have hG_norm : (n : ℝ)⁻¹ * ∑ j : Fin n,
          (empPotVecG η (fun i ↦ X i ω) (fun j ↦ Y j ω) j -
            barGStar η μ ν (fun j ↦ Y j ω) (Y j ω)) ^ 2 ≤ C_grad * t / (n : ℝ) :=
        ((empPotVecG_sub_barGStar_sq_le_grad hn hη hμ hν hball.1 hball.2).trans
          (mul_le_mul_of_nonneg_left hE (by positivity))).trans_eq (by dsimp only [C_grad]; ring)
      have hF_norm : (n : ℝ)⁻¹ * ∑ i : Fin n,
          (empPotVecF η (fun i ↦ X i ω) (fun j ↦ Y j ω) i -
            barFStar η μ ν (fun j ↦ Y j ω) (X i ω)) ^ 2 ≤ C_grad * t / (n : ℝ) :=
        ((empPotVecF_sub_barFStar_sq_le_grad hn hη hμ hν hball.1 hball.2).trans
          (mul_le_mul_of_nonneg_left hE (by positivity))).trans_eq (by dsimp only [C_grad]; ring)
      have hF_L2 : ∫ u, (empDualPotentialF η (fun i ↦ X i ω) (fun j ↦ Y j ω) u -
          barFStar η μ ν (fun j ↦ Y j ω) u) ^ 2 ∂μ ≤ C_ker * t / (n : ℝ) := by
        refine (empDualPotentialF_L2_le_of_kernel_and_empG hn hη hμ hν hball.1 hball.2).trans ?_
        refine (add_le_add (mul_le_mul_of_nonneg_left hA (by positivity))
          (mul_le_mul_of_nonneg_left hG_norm (by positivity))).trans_eq ?_
        dsimp only [C_ker]; ring
      have hG_L2 : ∫ v, (empDualPotentialG η (fun i ↦ X i ω) (fun j ↦ Y j ω) v -
          barGStar η μ ν (fun j ↦ Y j ω) v) ^ 2 ∂ν ≤ C_ker * t / (n : ℝ) := by
        refine (empDualPotentialG_L2_le_of_kernel_and_empF hn hη hμ hν hball.1 hball.2).trans ?_
        refine (add_le_add (mul_le_mul_of_nonneg_left hB (by positivity))
          (mul_le_mul_of_nonneg_left hF_norm (by positivity))).trans_eq ?_
        dsimp only [C_ker]; ring
      have hpop_bd : ∫ z, (empDensity η (fun k ↦ X k ω) (fun l ↦ Y l ω) z.1 z.2 -
          popDensity η μ ν z.1 z.2) ^ 2 ∂(μ.prod ν) ≤ C_pop * t / (n : ℝ) := by
        refine (density_pop_L2_le hn hη hμ hν hball.1 hball.2).trans ?_
        refine (mul_le_mul_of_nonneg_left (add_le_add hF_L2 hG_L2) (by positivity)).trans_eq ?_
        dsimp only [C_pop]; ring
      have h_emp_C : (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
          (empDensity η (fun k ↦ X k ω) (fun l ↦ Y l ω) (X i ω) (Y j ω) -
            popDensity η μ ν (X i ω) (Y j ω)) ^ 2 ≤ C * t / (n : ℝ) :=
        hemp_bd.trans (by dsimp only [C]; gcongr; exact le_max_left _ _)
      have h_pop_C : ∫ z, (empDensity η (fun k ↦ X k ω) (fun l ↦ Y l ω) z.1 z.2 -
          popDensity η μ ν z.1 z.2) ^ 2 ∂(μ.prod ν) ≤ C * t / (n : ℝ) :=
        hpop_bd.trans (by dsimp only [C]; gcongr; exact le_max_right _ _)
      rcases hω with hlt | hlt
      · exact absurd h_emp_C (not_le_of_gt hlt)
      · exact absurd h_pop_C (not_le_of_gt hlt)
    · exact Or.inr (by simp only [N_null, Set.mem_ofPred_eq]; tauto)
  have hres := union_four_bad_le hG_meas hsub hK1_tail hK2_tail hE_tail (le_of_eq hN_null)
  have hsum_le : 2 * Real.exp (-t) + 2 * Real.exp (-t) + 4 * Real.exp (-t) + 0 ≤
      16 * Real.exp (-t) := by linarith [Real.exp_pos (-t)]
  refine ⟨by linarith [hres.1], ?_⟩
  have hcompl : {ω | C * t / (n : ℝ) <
      (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        (empDensity η (fun k ↦ X k ω) (fun l ↦ Y l ω) (X i ω) (Y j ω) -
          popDensity η μ ν (X i ω) (Y j ω)) ^ 2 ∨
      C * t / (n : ℝ) <
        ∫ z, (empDensity η (fun k ↦ X k ω) (fun l ↦ Y l ω) z.1 z.2 -
          popDensity η μ ν z.1 z.2) ^ 2 ∂(μ.prod ν)} = Gᶜ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, G, not_and_or, not_le]
  rw [hcompl]; exact hres.2.trans hsum_le

end DensitySampleComplexity

/-! ### 2. Coupling Convergence -/

section CouplingConvergence

/-- Sub-Gaussian deviation bound for the empirical entropic optimal transport coupling against
bounded measurable test functions: for every `η > 0`, there exists `C > 0` depending only on `η`
such that for any bounded measurable `φ : ℝᵈ × ℝᵈ → ℝ` with `eLpNorm φ ⊤ (μ.prod ν) ≠ ⊤` and any
`t > 0`, with probability at least `1 - 18 * exp (-t ^ 2)`,
`|∫ φ dπ_⋆ - ∫ φ dπ_n| ≤ C * (eLpNorm φ ⊤ (μ.prod ν)).toReal * t / √n`. -/
theorem sampleComplexity_coupling_tail {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ {d n : ℕ}, 0 < n →
      ∀ {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
        [IsProbabilityMeasure ν], (∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) → (∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {X Y : Fin n → Ω → EuclideanSpace ℝ (Fin d)},
          (∀ i, Measurable (X i)) → (∀ j, Measurable (Y j)) → (∀ i, P.map (X i) = μ) →
          (∀ j, P.map (Y j) = ν) → iIndepFun X P → iIndepFun Y P →
          IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P →
          ∀ {φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ},
            Measurable φ → eLpNorm φ ⊤ (μ.prod ν) ≠ ⊤ → ∀ {t : ℝ}, 0 < t →
              1 - 18 * Real.exp (-t ^ 2) ≤ P.real {ω |
                  |∫ z, φ z ∂popOptimalCoupling η μ ν -
                    ∫ z, φ z ∂empOptimalCoupling η (fun i ↦ X i ω) (fun j ↦ Y j ω)| ≤
                    C * (eLpNorm φ ⊤ (μ.prod ν)).toReal * t / Real.sqrt (n : ℝ)} ∧
                P.real {ω | C * (eLpNorm φ ⊤ (μ.prod ν)).toReal * t / Real.sqrt (n : ℝ) <
                    |∫ z, φ z ∂popOptimalCoupling η μ ν -
                      ∫ z, φ z ∂empOptimalCoupling η (fun i ↦ X i ω) (fun j ↦ Y j ω)|} ≤
                  18 * Real.exp (-t ^ 2) := by
  obtain ⟨C_dens, hC_dens_pos, h_dens⟩ := sampleComplexity_density_tail hη
  let C : ℝ := Real.sqrt C_dens + 2 * Real.sqrt 2 * Real.exp (5 * η)
  refine ⟨C, by positivity,
    fun {d n} hn {μ ν} _ _ hμ hν {Ω} _ {P} _ {X Y} hXm hYm hXp hYp hXi hYi hXY
      {φ} hφ_meas hφ_top {t} ht ↦ ?_⟩
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  set M_φ : ℝ := (eLpNorm φ ⊤ (μ.prod ν)).toReal
  have hM_nn : 0 ≤ M_φ := ENNReal.toReal_nonneg
  have hφ_ae : ∀ᵐ z ∂μ.prod ν, |φ z| ≤ M_φ := by
    have h_enorm : ∀ᵐ z ∂μ.prod ν, ‖φ z‖ₑ ≤ eLpNorm φ ⊤ (μ.prod ν) := by
      simpa only [eLpNorm_exponent_top hφ_meas.aestronglyMeasurable] using
        eNorm_ae_le_eLpNormEssSup φ (μ.prod ν)
    filter_upwards [h_enorm] with z hz
    have h1 : (‖φ z‖ₑ).toReal ≤ M_φ := ENNReal.toReal_mono hφ_top hz
    simpa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using h1
  have hφ_int_prod : Integrable (fun z ↦ popDensity η μ ν z.1 z.2 * φ z) (μ.prod ν) :=
    Integrable.of_bound ((measurable_popDensity η μ ν).mul hφ_meas).aestronglyMeasurable
      (Real.exp (5 * η) * M_φ) <|
      ((ae_popDensity_le_exp_five_eta hη hμ hν).and hφ_ae).mono fun z ⟨hp, hφz⟩ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (popDensity_nonneg _ _ _ _ _)]
        exact mul_le_mul hp hφz (abs_nonneg _) (Real.exp_pos _).le
  have h_pop_eq : ∫ z, φ z ∂popOptimalCoupling η μ ν =
      ∫ z, popDensity η μ ν z.1 z.2 * φ z ∂μ.prod ν := by
    rw [popOptimalCoupling_eq_withDensity hη hμ hν,
      integral_withDensity_eq_integral_toReal_smul (measurable_popDensity η μ ν).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (popDensity_nonneg _ _ _ _ _), smul_eq_mul]
  let a : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ popDensity η μ ν z.1 z.2 * φ z - ∫ w, φ w ∂popOptimalCoupling η μ ν
  have ha_meas : Measurable a :=
    ((measurable_popDensity η μ ν).mul hφ_meas).sub measurable_const
  have ha_mean : ∫ z, a z ∂μ.prod ν = 0 := by
    dsimp only [a]
    rw [integral_sub hφ_int_prod (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul, h_pop_eq, sub_self]
  have hpop_abs : |∫ z, φ z ∂popOptimalCoupling η μ ν| ≤ Real.exp (5 * η) * M_φ := by
    rw [h_pop_eq]
    refine abs_integral_le_integral_abs.trans ?_
    exact (integral_mono_ae hφ_int_prod.abs (integrable_const (Real.exp (5 * η) * M_φ))
      (((ae_popDensity_le_exp_five_eta hη hμ hν).and hφ_ae).mono fun z ⟨hp, hφz⟩ ↦ by
        dsimp only; rw [abs_mul, abs_of_nonneg (popDensity_nonneg _ _ _ _ _)]
        exact mul_le_mul hp hφz (abs_nonneg _) (Real.exp_pos _).le)).trans_eq (by simp)
  have ha_bd : ∀ᵐ z ∂μ.prod ν, |a z| ≤ 2 * Real.exp (5 * η) * M_φ :=
    ((ae_popDensity_le_exp_five_eta hη hμ hν).and hφ_ae).mono fun z ⟨hp, hφz⟩ ↦ by
      have hmul : |popDensity η μ ν z.1 z.2 * φ z| ≤ Real.exp (5 * η) * M_φ := by
        rw [abs_mul, abs_of_nonneg (popDensity_nonneg _ _ _ _ _)]
        exact mul_le_mul hp hφz (abs_nonneg _) (Real.exp_pos _).le
      exact (abs_sub _ _).trans (by linarith)
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  have hU_tail := measureReal_abs_empiricalProduct_avg_gt_le hn ha_meas
    (by positivity : 0 ≤ 2 * Real.exp (5 * η) * M_φ) ha_bd ha_mean
    hXm hYm hXp hYp hXi hYi hXY ht2
  have hD_tail := (h_dens hn hμ hν hXm hYm hXp hYp hXi hYi hXY ht2).2
  let A := {ω | C_dens * t ^ 2 / (n : ℝ) <
      (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        (empDensity η (fun k ↦ X k ω) (fun l ↦ Y l ω) (X i ω) (Y j ω) -
          popDensity η μ ν (X i ω) (Y j ω)) ^ 2 ∨
    C_dens * t ^ 2 / (n : ℝ) <
      ∫ z, (empDensity η (fun k ↦ X k ω) (fun l ↦ Y l ω) z.1 z.2 -
        popDensity η μ ν z.1 z.2) ^ 2 ∂(μ.prod ν)}
  let B := {ω | Real.sqrt (2 * t ^ 2 / (n : ℝ)) * (2 * Real.exp (5 * η) * M_φ) <
    |(n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, a (X i ω, Y j ω)|}
  let N_null := {ω | ¬ ∀ i j : Fin n, |φ (X i ω, Y j ω)| ≤ M_φ}
  have hN_null : P.real N_null = 0 := by
    have hpair (i j : Fin n) : ∀ᵐ ω ∂P, |φ (X i ω, Y j ω)| ≤ M_φ :=
      (⟨(hXm i).prodMk (hYm j), map_pair_eq_prod hXm hYm hXp hYp hXY i j⟩ :
        MeasurePreserving (fun ω ↦ (X i ω, Y j ω)) P (μ.prod ν)).quasiMeasurePreserving.ae
        hφ_ae
    have h_ae : ∀ᵐ ω ∂P, ∀ i j : Fin n, |φ (X i ω, Y j ω)| ≤ M_φ :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hpair i j
    rw [measureReal_def, ae_iff.mp h_ae, ENNReal.toReal_zero]
  let G := {ω | |∫ z, φ z ∂popOptimalCoupling η μ ν -
    ∫ z, φ z ∂empOptimalCoupling η (fun i ↦ X i ω) (fun j ↦ Y j ω)| ≤
      C * M_φ * t / Real.sqrt (n : ℝ)}
  have hm_emp_int : Measurable fun ω ↦
      ∫ z, φ z ∂empOptimalCoupling η (fun i ↦ X i ω) (fun j ↦ Y j ω) := by
    simp_rw [integral_empOptimalCoupling]
    refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      Finset.measurable_sum _ fun j _ ↦ ?_)
    have hm1 : Measurable fun ω ↦
        empDensity η (fun k ↦ X k ω) (fun l ↦ Y l ω) (X i ω) (Y j ω) :=
      measurable_empDensity_comp η (Measurable.of_eval hXm) (Measurable.of_eval hYm)
        (hXm i) (hYm j)
    exact hm1.mul (hφ_meas.comp ((hXm i).prodMk (hYm j)))
  have hG_meas : MeasurableSet G :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_const.sub hm_emp_int))
      measurable_const
  have hsub : Gᶜ ⊆ A ∪ B ∪ N_null := fun ω hω ↦ by
    simp only [Set.mem_compl_iff, G, Set.mem_ofPred_eq, not_le] at hω
    by_cases hφ_pts : ∀ i j : Fin n, |φ (X i ω, Y j ω)| ≤ M_φ
    · by_contra hnot
      simp only [Set.mem_union, A, B, N_null, Set.mem_ofPred_eq, not_or, not_lt, not_not]
        at hnot
      rcases hnot with ⟨⟨⟨hA1, _⟩, hB⟩, -⟩
      rw [integral_empOptimalCoupling] at hω
      have h_split : ∫ z, φ z ∂popOptimalCoupling η μ ν -
          (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
            empDensity η (fun k ↦ X k ω) (fun l ↦ Y l ω) (X i ω) (Y j ω) *
              φ (X i ω, Y j ω) =
          (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
            (popDensity η μ ν (X i ω) (Y j ω) -
              empDensity η (fun k ↦ X k ω) (fun l ↦ Y l ω) (X i ω) (Y j ω)) *
              φ (X i ω, Y j ω) -
          (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, a (X i ω, Y j ω) := by
        dsimp only [a]
        simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        have hconst :
            (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * ((n : ℝ) * ∫ z, φ z ∂popOptimalCoupling η μ ν)) =
              ∫ z, φ z ∂popOptimalCoupling η μ ν := by field_simp [hn0]
        rw [mul_sub, mul_sub, hconst]; ring
      have h_term1 : |(n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
          (popDensity η μ ν (X i ω) (Y j ω) -
            empDensity η (fun k ↦ X k ω) (fun l ↦ Y l ω) (X i ω) (Y j ω)) *
            φ (X i ω, Y j ω)| ≤ Real.sqrt C_dens * M_φ * t / Real.sqrt (n : ℝ) := by
        have h1 : |(n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
            (popDensity η μ ν (X i ω) (Y j ω) -
              empDensity η (fun k ↦ X k ω) (fun l ↦ Y l ω) (X i ω) (Y j ω)) *
              φ (X i ω, Y j ω)| ≤
            M_φ * ((n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
              |empDensity η (fun k ↦ X k ω) (fun l ↦ Y l ω) (X i ω) (Y j ω) -
                popDensity η μ ν (X i ω) (Y j ω)|) := by
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹ ^ 2)]
          have hsum : |∑ i : Fin n, ∑ j : Fin n,
              (popDensity η μ ν (X i ω) (Y j ω) -
                empDensity η (fun k ↦ X k ω) (fun l ↦ Y l ω) (X i ω) (Y j ω)) *
                φ (X i ω, Y j ω)| ≤
              ∑ i : Fin n, ∑ j : Fin n,
                |(popDensity η μ ν (X i ω) (Y j ω) -
                  empDensity η (fun k ↦ X k ω) (fun l ↦ Y l ω) (X i ω) (Y j ω)) *
                  φ (X i ω, Y j ω)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
          have hsum2 : ∑ i : Fin n, ∑ j : Fin n,
              |(popDensity η μ ν (X i ω) (Y j ω) -
                empDensity η (fun k ↦ X k ω) (fun l ↦ Y l ω) (X i ω) (Y j ω)) *
                φ (X i ω, Y j ω)| ≤
              ∑ i : Fin n, ∑ j : Fin n,
                |empDensity η (fun k ↦ X k ω) (fun l ↦ Y l ω) (X i ω) (Y j ω) -
                  popDensity η μ ν (X i ω) (Y j ω)| * M_φ :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul, abs_sub_comm]
              exact mul_le_mul_of_nonneg_left (hφ_pts i j) (abs_nonneg _)
          simp_rw [← Finset.sum_mul] at hsum2
          calc (n : ℝ)⁻¹ ^ 2 * |∑ i, ∑ j,
                (popDensity η μ ν (X i ω) (Y j ω) -
                  empDensity η (fun k ↦ X k ω) (fun l ↦ Y l ω) (X i ω) (Y j ω)) *
                  φ (X i ω, Y j ω)|
              ≤ (n : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j,
                |(popDensity η μ ν (X i ω) (Y j ω) -
                  empDensity η (fun k ↦ X k ω) (fun l ↦ Y l ω) (X i ω) (Y j ω)) *
                  φ (X i ω, Y j ω)| :=
                mul_le_mul_of_nonneg_left hsum (by positivity)
            _ ≤ (n : ℝ)⁻¹ ^ 2 * ((∑ i, ∑ j,
                  |empDensity η (fun k ↦ X k ω) (fun l ↦ Y l ω) (X i ω) (Y j ω) -
                    popDensity η μ ν (X i ω) (Y j ω)|) * M_φ) :=
                mul_le_mul_of_nonneg_left hsum2 (by positivity)
            _ = M_φ * ((n : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j,
                  |empDensity η (fun k ↦ X k ω) (fun l ↦ Y l ω) (X i ω) (Y j ω) -
                    popDensity η μ ν (X i ω) (Y j ω)|) := by ring
        have hcs : ((n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
            |empDensity η (fun k ↦ X k ω) (fun l ↦ Y l ω) (X i ω) (Y j ω) -
              popDensity η μ ν (X i ω) (Y j ω)|) ^ 2 ≤
            (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
              (empDensity η (fun k ↦ X k ω) (fun l ↦ Y l ω) (X i ω) (Y j ω) -
                popDensity η μ ν (X i ω) (Y j ω)) ^ 2 := by
          let f : Fin n × Fin n → ℝ := fun p ↦
            |empDensity η (fun k ↦ X k ω) (fun l ↦ Y l ω) (X p.1 ω) (Y p.2 ω) -
              popDensity η μ ν (X p.1 ω) (Y p.2 ω)|
          have hq := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f)
          simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
            Fintype.sum_prod_type, f, sq_abs] at hq
          rw [mul_pow]
          refine (mul_le_mul_of_nonneg_left hq (by positivity)).trans_eq ?_
          field_simp [hn0]
        have h_l1_le : (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
            |empDensity η (fun k ↦ X k ω) (fun l ↦ Y l ω) (X i ω) (Y j ω) -
              popDensity η μ ν (X i ω) (Y j ω)| ≤
            Real.sqrt C_dens * t / Real.sqrt (n : ℝ) := by
          have hsqrt := Real.sqrt_le_sqrt (hcs.trans hA1)
          rw [Real.sqrt_sq (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))] at hsqrt
          refine hsqrt.trans_eq ?_
          rw [show C_dens * t ^ 2 / (n : ℝ) = (C_dens / (n : ℝ)) * t ^ 2 by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq ht.le, Real.sqrt_div hC_dens_pos.le]
          ring
        calc |(n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
              (popDensity η μ ν (X i ω) (Y j ω) -
                empDensity η (fun k ↦ X k ω) (fun l ↦ Y l ω) (X i ω) (Y j ω)) *
                φ (X i ω, Y j ω)|
            ≤ M_φ * ((n : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j,
                |empDensity η (fun k ↦ X k ω) (fun l ↦ Y l ω) (X i ω) (Y j ω) -
                  popDensity η μ ν (X i ω) (Y j ω)|) := h1
          _ ≤ M_φ * (Real.sqrt C_dens * t / Real.sqrt (n : ℝ)) :=
              mul_le_mul_of_nonneg_left h_l1_le hM_nn
          _ = Real.sqrt C_dens * M_φ * t / Real.sqrt (n : ℝ) := by ring
      have h_term2 : |(n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, a (X i ω, Y j ω)| ≤
          2 * Real.sqrt 2 * Real.exp (5 * η) * M_φ * t / Real.sqrt (n : ℝ) := by
        refine hB.trans_eq ?_
        have h2 : Real.sqrt (2 * t ^ 2 / (n : ℝ)) = Real.sqrt 2 * t / Real.sqrt (n : ℝ) := by
          rw [show 2 * t ^ 2 / (n : ℝ) = (2 / (n : ℝ)) * t ^ 2 by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq ht.le, Real.sqrt_div (by norm_num)]
          ring
        rw [h2]; ring
      have h_tri : |∫ z, φ z ∂popOptimalCoupling η μ ν -
          (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
            empDensity η (fun k ↦ X k ω) (fun l ↦ Y l ω) (X i ω) (Y j ω) *
              φ (X i ω, Y j ω)| ≤ C * M_φ * t / Real.sqrt (n : ℝ) := by
        rw [h_split]
        refine (abs_sub _ _).trans ((add_le_add h_term1 h_term2).trans_eq ?_)
        dsimp only [C]; ring
      exact absurd h_tri (not_le_of_gt hω)
    · exact Or.inr (by simp only [N_null, Set.mem_ofPred_eq]; exact hφ_pts)
  have hres := union_three_bad_le hG_meas hsub hD_tail hU_tail (le_of_eq hN_null)
  rw [show 16 * Real.exp (-t ^ 2) + 2 * Real.exp (-t ^ 2) + 0 =
    18 * Real.exp (-t ^ 2) by ring] at hres
  refine ⟨hres.1, ?_⟩
  have hcompl : {ω | C * M_φ * t / Real.sqrt (n : ℝ) <
      |∫ z, φ z ∂popOptimalCoupling η μ ν -
        ∫ z, φ z ∂empOptimalCoupling η (fun i ↦ X i ω) (fun j ↦ Y j ω)|} = Gᶜ := by
    ext ω; simp [G]
  rw [hcompl]; exact hres.2

end CouplingConvergence

end Papers.arxiv_2206_13472
