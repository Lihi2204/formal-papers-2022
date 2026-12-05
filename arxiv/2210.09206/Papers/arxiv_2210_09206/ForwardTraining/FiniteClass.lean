module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kwangjun Ahn, Zakaria Mhammedi, Horia Mania, Zhang-Wei Hong, Ali Jadbabaie,
"Model Predictive Control via On-Policy Imitation Learning", arXiv:2210.09206 (v1),
https://arxiv.org/abs/2210.09206. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.Concentration.EmpiricalBernstein
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2210_09206.ControlAffine
public import Papers.arxiv_2210_09206.ForwardTraining.Core

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Finite-Class Forward Training Sample Complexity

Formalization of Section 2.1 (, , `main.tex:134–155`),
Appendix B (`(B.3)`, `main.tex:690–693`), and Appendices C.1–C.2 (`main.tex:703–737`) from
`arXiv:2210.09206v1`: single-stage ERM concentration (via direct product-measure binomial bound
and via Maurer--Pontil empirical Bernstein), the multi-stage training event `forwardGoodEvent`,
and the Markov test-trajectory policy-error bound.

## Main declarations

- `Papers.arxiv_2210_09206.single_stage_erm_zero_loss_bad_prob_le`,
  `single_stage_erm_empiricalBernstein_bad_prob_le`.
- `Papers.arxiv_2210_09206.forwardGoodEvent`, `forwardGoodEvent_def`,
  `forward_empirical_bernstein_bound`, `sum_integral_imitation_loss_le`,
  `forward_markov_high_prob_bound_of_deltaTest`, `forward_markov_high_prob_bound`.

## Source correspondence

In `main.tex` (`arXiv:2210.09206v1`):
- Section 2.1 & Appendix C.1 (, ,
  `main.tex:134–143, 703–715`): `forwardGoodEvent`, `forward_empirical_bernstein_bound`.
- Appendix B (`(B.3)`, `main.tex:690–693`): `sum_integral_imitation_loss_le`.
- Section 2.1 & Appendix C.2 (, ,
  `main.tex:145–155, 721–737`): `forward_markov_high_prob_bound_of_deltaTest`,
  `forward_markov_high_prob_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_09206

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

section FiniteEmpiricalBernstein

variable {X U : Type*} [MeasurableSpace X] [NormedAddCommGroup U]

private lemma one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  linarith [Real.add_one_le_exp (-x)]

/-- Key single-stage ERM concentration bound (proved directly under standard Lean axioms):
for a probability measure `P` on `X`, finite policy class `PiSet` with
`∀ π ∈ PiSet, ∀ x, ‖π x‖ ≤ Bu`, `πStar ∈ PiSet`, `0 ≤ Bu`, `m ≥ 1`, and `δ' ∈ (0, 1)`, the
`P^{\otimes m}`-probability that there exists `π ∈ PiSet` with
`empiricalImitationLoss πStar π xs = 0` and
`7 * Bu * log (2 * PiSet.card / δ') / m < ∫ x, ‖πStar x - π x‖ ∂P` is at most `δ'`. -/
theorem single_stage_erm_zero_loss_bad_prob_le [MeasurableSpace U] [BorelSpace U]
    [SecondCountableTopology U]
    {P : Measure X} [IsProbabilityMeasure P]
    {PiSet : Finset (X → U)} {πStar : X → U} {Bu : ℝ}
    (hStar_mem : πStar ∈ PiSet) (hBu_nn : 0 ≤ Bu) (hBd : ∀ π ∈ PiSet, ∀ x, ‖π x‖ ≤ Bu)
    (hStar_meas : Measurable πStar) (hPiSet_meas : ∀ π ∈ PiSet, Measurable π)
    {m : ℕ} (hm : 1 ≤ m) {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' < 1) :
    (Measure.pi fun _ : Fin m ↦ P).real
      {xs : Fin m → X | ∃ π ∈ PiSet,
        empiricalImitationLoss πStar π xs = 0 ∧
          7 * Bu * Real.log (2 * (PiSet.card : ℝ) / δ') / (m : ℝ) <
            ∫ x, ‖πStar x - π x‖ ∂P} ≤ δ' := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hm)
  have hcard_pos : 0 < PiSet.card := Finset.card_pos.mpr ⟨πStar, hStar_mem⟩
  have hcardR_pos : (0 : ℝ) < (PiSet.card : ℝ) := Nat.cast_pos.mpr hcard_pos
  let PiSetbad : Finset (X → U) := PiSet.filter fun π ↦
    7 * Bu * Real.log (2 * (PiSet.card : ℝ) / δ') / (m : ℝ) < ∫ x, ‖πStar x - π x‖ ∂P
  let μpi : Measure (Fin m → X) := Measure.pi fun _ : Fin m ↦ P
  have hbad_sub :
      {xs : Fin m → X | ∃ π ∈ PiSet,
        empiricalImitationLoss πStar π xs = 0 ∧
          7 * Bu * Real.log (2 * (PiSet.card : ℝ) / δ') / (m : ℝ) <
            ∫ x, ‖πStar x - π x‖ ∂P} ⊆
        ⋃ π ∈ PiSetbad, {xs : Fin m → X | empiricalImitationLoss πStar π xs = 0} := by
    rintro xs ⟨π, hπ, hloss0, hgt⟩
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hπ, hgt⟩) hloss0
  have hpi_each : ∀ π ∈ PiSetbad,
      μpi.real {xs : Fin m → X | empiricalImitationLoss πStar π xs = 0} ≤
        δ' / (PiSet.card : ℝ) := by
    intro π hπbad
    have hπ : π ∈ PiSet := (Finset.mem_filter.mp hπbad).1
    have hgt : 7 * Bu * Real.log (2 * (PiSet.card : ℝ) / δ') / (m : ℝ) <
        ∫ x, ‖πStar x - π x‖ ∂P := (Finset.mem_filter.mp hπbad).2
    have hBu_pos : 0 < Bu := by
      by_contra hnot
      have hBu0 : Bu = 0 := le_antisymm (le_of_not_gt hnot) hBu_nn
      have h0 : ∀ x, ‖πStar x - π x‖ = 0 := fun x ↦ by
        have h1 : πStar x = 0 := norm_le_zero_iff.mp (hBu0 ▸ hBd πStar hStar_mem x)
        have h2 : π x = 0 := norm_le_zero_iff.mp (hBu0 ▸ hBd π hπ x)
        rw [h1, h2, sub_self, norm_zero]
      simp only [h0, integral_zero, hBu0, mul_zero, zero_mul, zero_div, lt_self_iff_false] at hgt
    let f : X → ℝ := fun x ↦ ‖πStar x - π x‖
    have hf_meas : Measurable f := (hStar_meas.sub (hPiSet_meas π hπ)).norm
    have hf_bdd : ∀ x, f x ≤ 2 * Bu := fun x ↦
      (norm_sub_le (πStar x) (π x)).trans (by linarith [hBd πStar hStar_mem x, hBd π hπ x])
    have hf_int : Integrable f P :=
      Integrable.of_bound hf_meas.aestronglyMeasurable (2 * Bu)
        (Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hf_bdd x)
    let Spos : Set X := {x | 0 < f x}
    let Szero : Set X := {x | f x = 0}
    have hSpos_meas : MeasurableSet Spos := measurableSet_lt measurable_const hf_meas
    have hSzero_eq : Szero = Sposᶜ := by
      ext x; simp only [Szero, Spos, Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
      exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (norm_nonneg _)⟩
    have hf_le_ind : ∀ x, f x ≤ (2 * Bu) * Spos.indicator 1 x := fun x ↦ by
      by_cases hx : 0 < f x
      · simp [Spos, hx, hf_bdd x]
      · have hx0 : f x = 0 := le_antisymm (le_of_not_gt hx) (norm_nonneg _)
        simp [Spos, hx0]
    have hmean_le : ∫ x, f x ∂P ≤ (2 * Bu) * P.real Spos := by
      calc ∫ x, f x ∂P
          ≤ ∫ x, (2 * Bu) * Spos.indicator 1 x ∂P :=
            integral_mono hf_int (((integrable_const 1).indicator hSpos_meas).const_mul _) hf_le_ind
        _ = (2 * Bu) * ∫ x, Spos.indicator 1 x ∂P := integral_const_mul _ _
        _ = (2 * Bu) * P.real Spos := by rw [integral_indicator_one hSpos_meas]
    have hSzero_prob : P.real Szero ≤ 1 - (∫ x, f x ∂P) / (2 * Bu) := by
      rw [hSzero_eq, probReal_compl_eq_one_sub hSpos_meas]
      have : (∫ x, f x ∂P) / (2 * Bu) ≤ P.real Spos := by rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    have hSzero_exp : P.real Szero ≤ Real.exp (-(∫ x, f x ∂P) / (2 * Bu)) := by
      have h1 := one_sub_le_exp_neg ((∫ x, f x ∂P) / (2 * Bu))
      rw [show -((∫ x, f x ∂P) / (2 * Bu)) = -(∫ x, f x ∂P) / (2 * Bu) by ring] at h1
      exact hSzero_prob.trans h1
    have hset_pi : {xs : Fin m → X | empiricalImitationLoss πStar π xs = 0} =
        Set.univ.pi (fun _ : Fin m ↦ Szero) := by
      ext xs; rw [Set.mem_ofPred_eq, empiricalImitationLoss_eq_zero_iff hm xs, Set.mem_univ_pi]
      refine ⟨fun h i ↦ by simp [Szero, f, h i], fun h i ↦ ?_⟩
      have hi := h i; simp only [Szero, f, Set.mem_ofPred_eq, norm_eq_zero, sub_eq_zero] at hi
      exact hi.symm
    have hmeas_pi :
        μpi.real {xs : Fin m → X | empiricalImitationLoss πStar π xs = 0} = (P.real Szero) ^ m := by
      rw [hset_pi, measureReal_def, Measure.pi_pi]; simp [measureReal_def]
    have hpow_exp : (P.real Szero) ^ m ≤ Real.exp (-((m : ℝ) * (∫ x, f x ∂P) / (2 * Bu))) := by
      calc (P.real Szero) ^ m
          ≤ (Real.exp (-(∫ x, f x ∂P) / (2 * Bu))) ^ m :=
            pow_le_pow_left₀ measureReal_nonneg hSzero_exp m
        _ = Real.exp ((m : ℝ) * (-(∫ x, f x ∂P) / (2 * Bu))) := (Real.exp_nat_mul _ m).symm
        _ = Real.exp (-((m : ℝ) * (∫ x, f x ∂P) / (2 * Bu))) := by ring_nf
    have hexp_bound : Real.exp (-((m : ℝ) * (∫ x, f x ∂P) / (2 * Bu))) ≤ δ' / (PiSet.card : ℝ) := by
      have hlog_pos : 0 < Real.log (2 * (PiSet.card : ℝ) / δ') := by
        apply Real.log_pos; rw [one_lt_div hδ0]
        have hcard1 : (1 : ℝ) ≤ (PiSet.card : ℝ) := by exact_mod_cast hcard_pos
        nlinarith
      have h72 : 7 / 2 * Real.log (2 * (PiSet.card : ℝ) / δ') <
          (m : ℝ) * (∫ x, f x ∂P) / (2 * Bu) := by
        have hmul := mul_lt_mul_of_pos_left hgt hm_pos
        rw [show (m : ℝ) * (7 * Bu * Real.log (2 * (PiSet.card : ℝ) / δ') / (m : ℝ)) =
            7 * Bu * Real.log (2 * (PiSet.card : ℝ) / δ') by field_simp [hm_pos.ne']] at hmul
        have hdiv := div_lt_div_of_pos_right hmul (by positivity : (0 : ℝ) < 2 * Bu)
        rwa [show 7 * Bu * Real.log (2 * (PiSet.card : ℝ) / δ') / (2 * Bu) =
            7 / 2 * Real.log (2 * (PiSet.card : ℝ) / δ') by field_simp [hBu_pos.ne']] at hdiv
      have hlog_ge : Real.log (2 * (PiSet.card : ℝ) / δ') ≤ (m : ℝ) * (∫ x, f x ∂P) / (2 * Bu) := by
        linarith
      calc Real.exp (-((m : ℝ) * (∫ x, f x ∂P) / (2 * Bu)))
          ≤ Real.exp (-Real.log (2 * (PiSet.card : ℝ) / δ')) := by gcongr
        _ = δ' / (2 * (PiSet.card : ℝ)) := by
              rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
        _ ≤ δ' / (PiSet.card : ℝ) := div_le_div_of_nonneg_left hδ0.le hcardR_pos (by linarith)
    rw [hmeas_pi]; exact hpow_exp.trans hexp_bound
  have hU_ne : μpi (⋃ π ∈ PiSetbad, {xs | empiricalImitationLoss πStar π xs = 0}) ≠ ∞ :=
    measure_ne_top _ _
  calc μpi.real {xs : Fin m → X | ∃ π ∈ PiSet,
        empiricalImitationLoss πStar π xs = 0 ∧
          7 * Bu * Real.log (2 * (PiSet.card : ℝ) / δ') / (m : ℝ) < ∫ x, ‖πStar x - π x‖ ∂P}
      ≤ μpi.real (⋃ π ∈ PiSetbad, {xs : Fin m → X | empiricalImitationLoss πStar π xs = 0}) :=
        measureReal_mono hbad_sub hU_ne
    _ ≤ ∑ π ∈ PiSetbad, μpi.real {xs : Fin m → X | empiricalImitationLoss πStar π xs = 0} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _π ∈ PiSetbad, δ' / (PiSet.card : ℝ) := Finset.sum_le_sum hpi_each
    _ = (PiSetbad.card : ℝ) * (δ' / (PiSet.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (PiSet.card : ℝ) * (δ' / (PiSet.card : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le PiSet _)
          (div_nonneg hδ0.le hcardR_pos.le)
    _ = δ' := mul_div_cancel₀ δ' hcardR_pos.ne'

/-- Direct companion bridge to
`ProbabilityTheory.measureReal_integral_sub_sampleMean_gt_empiricalBernstein_le`: for `m ≥ 3`,
Maurer--Pontil's empirical Bernstein inequality yields the same tail bound
`7 * Bu * log (2 * PiSet.card / δ') / m` whenever `empiricalImitationLoss πStar π xs = 0`. -/
theorem single_stage_erm_empiricalBernstein_bad_prob_le [MeasurableSpace U] [BorelSpace U]
    [SecondCountableTopology U]
    {P : Measure X} [IsProbabilityMeasure P]
    {PiSet : Finset (X → U)} {πStar : X → U} {Bu : ℝ}
    (hStar_mem : πStar ∈ PiSet) (hBd : ∀ π ∈ PiSet, ∀ x, ‖π x‖ ≤ Bu)
    (hStar_meas : Measurable πStar) (hPiSet_meas : ∀ π ∈ PiSet, Measurable π)
    {m : ℕ} (hm : 3 ≤ m) {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' < 1) :
    (Measure.pi fun _ : Fin m ↦ P).real
      {xs : Fin m → X | ∃ π ∈ PiSet,
        empiricalImitationLoss πStar π xs = 0 ∧
          7 * Bu * Real.log (2 * (PiSet.card : ℝ) / δ') / (m : ℝ) <
            ∫ x, ‖πStar x - π x‖ ∂P} ≤ δ' := by
  have hX_ne : Nonempty X := by
    by_contra h
    have : IsEmpty X := not_nonempty_iff.mp h
    have h0 : (P Set.univ : ℝ≥0∞) = 0 := by rw [Set.univ_eq_empty_iff.mpr ‹_›, measure_empty]
    exact one_ne_zero (h0.symm.trans measure_univ).symm
  have hBu_nn : 0 ≤ Bu := (norm_nonneg _).trans (hBd πStar hStar_mem (Classical.arbitrary X))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hcard_pos : 0 < PiSet.card := Finset.card_pos.mpr ⟨πStar, hStar_mem⟩
  have hcardR_pos : (0 : ℝ) < (PiSet.card : ℝ) := Nat.cast_pos.mpr hcard_pos
  let μpi : Measure (Fin m → X) := Measure.pi fun _ : Fin m ↦ P
  let δi : ℝ := δ' / (PiSet.card : ℝ)
  have hδi0 : 0 < δi := div_pos hδ0 hcardR_pos
  have hδi1 : δi ≤ 1 := (div_le_one hcardR_pos).mpr (by
    have : (1 : ℝ) ≤ (PiSet.card : ℝ) := by exact_mod_cast hcard_pos
    linarith)
  have hlog_eq : 2 / δi = 2 * (PiSet.card : ℝ) / δ' := by
    dsimp only [δi]; field_simp [hδ0.ne', hcardR_pos.ne']
  have hlog_nn : 0 ≤ Real.log (2 / δi) :=
    Real.log_nonneg ((one_le_div hδi0).mpr (by linarith))
  have hbad_sub :
      {xs : Fin m → X | ∃ π ∈ PiSet,
        empiricalImitationLoss πStar π xs = 0 ∧
          7 * Bu * Real.log (2 * (PiSet.card : ℝ) / δ') / (m : ℝ) <
            ∫ x, ‖πStar x - π x‖ ∂P} ⊆
        ⋃ π ∈ PiSet, {xs : Fin m → X |
          √(2 * unbiasedSampleVariance (fun i ↦ ‖πStar (xs i) - π (xs i)‖) * Real.log (2 / δi) /
              (Fintype.card (Fin m) : ℝ)) +
            7 * (2 * Bu - 0) * Real.log (2 / δi) / (3 * ((Fintype.card (Fin m) : ℝ) - 1)) <
            (∫ y : Fin m → X, ‖πStar (y ⟨0, by omega⟩) - π (y ⟨0, by omega⟩)‖ ∂μpi) -
              sampleMean (fun i ↦ ‖πStar (xs i) - π (xs i)‖)} := by
    rintro xs ⟨π, hπ, hloss0, hgt⟩
    refine Set.mem_biUnion hπ ?_
    simp only [Set.mem_ofPred_eq]
    have hzero : ∀ i : Fin m, ‖πStar (xs i) - π (xs i)‖ = 0 := fun i ↦ by
      rw [(empiricalImitationLoss_eq_zero_iff (by omega) xs).mp hloss0 i, sub_self, norm_zero]
    have hvar0 : unbiasedSampleVariance (fun i ↦ ‖πStar (xs i) - π (xs i)‖) = 0 := by
      simp only [hzero, unbiasedSampleVariance_const]
    have hmean0 : sampleMean (fun i ↦ ‖πStar (xs i) - π (xs i)‖) = 0 := by
      simp only [sampleMean_apply, hzero, Finset.sum_const_zero, zero_div]
    have hint_eq : ∫ y : Fin m → X, ‖πStar (y ⟨0, by omega⟩) - π (y ⟨0, by omega⟩)‖ ∂μpi =
        ∫ x, ‖πStar x - π x‖ ∂P := by
      let g : X → ℝ := fun x ↦ ‖πStar x - π x‖
      have hg_meas : Measurable g := (hStar_meas.sub (hPiSet_meas π hπ)).norm
      have hmap := (measurePreserving_eval (fun _ : Fin m ↦ P) ⟨0, by omega⟩).map_eq
      calc ∫ y : Fin m → X, g (y ⟨0, by omega⟩) ∂μpi
          = ∫ x, g x ∂Measure.map (Function.eval ⟨0, by omega⟩) μpi :=
            (integral_map (measurable_pi_apply _).aemeasurable hg_meas.aestronglyMeasurable).symm
        _ = ∫ x, g x ∂P := by
            rw [show μpi = Measure.pi (fun _ : Fin m ↦ P) from rfl, hmap]
    rw [hvar0, hmean0, hint_eq, mul_zero, zero_mul, zero_div, Real.sqrt_zero, zero_add, sub_zero,
      Fintype.card_fin, sub_zero, hlog_eq]
    have h7_le :
        7 * (2 * Bu) * Real.log (2 * (PiSet.card : ℝ) / δ') / (3 * ((m : ℝ) - 1)) ≤
          7 * Bu * Real.log (2 * (PiSet.card : ℝ) / δ') / (m : ℝ) := by
      have h3m : 2 * (m : ℝ) ≤ 3 * ((m : ℝ) - 1) := by
        have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      have hlog_nn' : 0 ≤ Real.log (2 * (PiSet.card : ℝ) / δ') := hlog_eq ▸ hlog_nn
      calc 7 * (2 * Bu) * Real.log (2 * (PiSet.card : ℝ) / δ') / (3 * ((m : ℝ) - 1))
          = (2 / (3 * ((m : ℝ) - 1))) * (7 * Bu * Real.log (2 * (PiSet.card : ℝ) / δ')) := by ring
        _ ≤ (1 / (m : ℝ)) * (7 * Bu * Real.log (2 * (PiSet.card : ℝ) / δ')) :=
            mul_le_mul_of_nonneg_right (by rw [div_le_div_iff₀ (by positivity) hm_pos]; linarith)
              (by positivity)
        _ = 7 * Bu * Real.log (2 * (PiSet.card : ℝ) / δ') / (m : ℝ) := by ring
    exact lt_of_le_of_lt h7_le hgt
  have heach : ∀ π ∈ PiSet,
      μpi.real {xs : Fin m → X |
        √(2 * unbiasedSampleVariance (fun i ↦ ‖πStar (xs i) - π (xs i)‖) * Real.log (2 / δi) /
            (Fintype.card (Fin m) : ℝ)) +
          7 * (2 * Bu - 0) * Real.log (2 / δi) / (3 * ((Fintype.card (Fin m) : ℝ) - 1)) <
          (∫ y : Fin m → X, ‖πStar (y ⟨0, by omega⟩) - π (y ⟨0, by omega⟩)‖ ∂μpi) -
            sampleMean (fun i ↦ ‖πStar (xs i) - π (xs i)‖)} ≤ δi := by
    intro π hπ
    let Y : Fin m → (Fin m → X) → ℝ := fun i xs ↦ ‖πStar (xs i) - π (xs i)‖
    let i₀ : Fin m := ⟨0, by omega⟩
    have hY_meas : Fin m → Measurable (fun x : X ↦ ‖πStar x - π x‖) := fun _ ↦
      (hStar_meas.sub (hPiSet_meas π hπ)).norm
    have h_indep : iIndepFun Y μpi := iIndepFun_pi (fun i ↦ (hY_meas i).aemeasurable)
    have h_ident : ∀ i, IdentDistrib (Y i) (Y i₀) μpi μpi := fun i ↦
      ⟨((hY_meas i).comp (measurable_pi_apply i)).aemeasurable,
        ((hY_meas i₀).comp (measurable_pi_apply i₀)).aemeasurable, by
        have hmi := (measurePreserving_eval (fun _ : Fin m ↦ P) i).map_eq
        have hm0 := (measurePreserving_eval (fun _ : Fin m ↦ P) i₀).map_eq
        change Measure.map ((fun x ↦ ‖πStar x - π x‖) ∘ Function.eval i) μpi =
          Measure.map ((fun x ↦ ‖πStar x - π x‖) ∘ Function.eval i₀) μpi
        rw [← Measure.map_map (hY_meas i) (measurable_pi_apply i), hmi,
          ← Measure.map_map (hY_meas i₀) (measurable_pi_apply i₀), hm0]⟩
    have h_mem : ∀ᵐ xs ∂μpi, Y i₀ xs ∈ Set.Icc (0 : ℝ) (2 * Bu) :=
      Eventually.of_forall fun xs ↦ ⟨norm_nonneg _, (norm_sub_le _ _).trans
        (by linarith [hBd πStar hStar_mem (xs i₀), hBd π hπ (xs i₀)])⟩
    exact measureReal_integral_sub_sampleMean_gt_empiricalBernstein_le
      (by simp only [Fintype.card_fin]; omega) i₀ (by positivity) hδi0 hδi1
      h_indep h_ident h_mem
  have hU_ne : μpi (⋃ π ∈ PiSet, {xs : Fin m → X |
      √(2 * unbiasedSampleVariance (fun i ↦ ‖πStar (xs i) - π (xs i)‖) * Real.log (2 / δi) /
          (Fintype.card (Fin m) : ℝ)) +
        7 * (2 * Bu - 0) * Real.log (2 / δi) / (3 * ((Fintype.card (Fin m) : ℝ) - 1)) <
        (∫ y : Fin m → X, ‖πStar (y ⟨0, by omega⟩) - π (y ⟨0, by omega⟩)‖ ∂μpi) -
          sampleMean (fun i ↦ ‖πStar (xs i) - π (xs i)‖)}) ≠ ∞ := measure_ne_top _ _
  calc μpi.real {xs : Fin m → X | ∃ π ∈ PiSet,
        empiricalImitationLoss πStar π xs = 0 ∧
          7 * Bu * Real.log (2 * (PiSet.card : ℝ) / δ') / (m : ℝ) < ∫ x, ‖πStar x - π x‖ ∂P}
      ≤ μpi.real (⋃ π ∈ PiSet, _) := measureReal_mono hbad_sub hU_ne
    _ ≤ ∑ π ∈ PiSet, μpi.real _ := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _π ∈ PiSet, δi := Finset.sum_le_sum heach
    _ = (PiSet.card : ℝ) * (δ' / (PiSet.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = δ' := mul_div_cancel₀ δ' hcardR_pos.ne'

omit [NormedAddCommGroup U] in
private lemma measurable_stageRollout_const [MeasurableSpace U]
    {F : X → U → X} (hF : Measurable (fun p : X × U ↦ F p.1 p.2)) :
    ∀ {t : ℕ} (πPrev : Fin t → X → U), (∀ s : Fin t, Measurable (πPrev s)) →
      Measurable (fun x₀ ↦ stageRollout F πPrev x₀)
  | 0, _, _ => measurable_id
  | t + 1, πPrev, hπ => by
    have hprev := measurable_stageRollout_const hF (fun s : Fin t ↦ πPrev s.castSucc)
      (fun s ↦ hπ s.castSucc)
    have hlast := (hπ ⟨t, Nat.lt_succ_self t⟩).comp hprev
    have hcomp : Measurable (fun x₀ ↦
        F (stageRollout F (fun s : Fin t ↦ πPrev s.castSucc) x₀)
          (πPrev ⟨t, Nat.lt_succ_self t⟩
            (stageRollout F (fun s : Fin t ↦ πPrev s.castSucc) x₀))) :=
      hF.comp (hprev.prodMk hlast)
    simpa only [stageRollout_succ] using hcomp

omit [NormedAddCommGroup U] in
private lemma measurable_policyRollout_extend {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    {F : X → U → X} (hF : Measurable (fun p : X × U ↦ F p.1 p.2))
    {T : ℕ} {πHat : Ω → Fin T → X → U} {πStar : X → U}
    (hπHat : ∀ t : Fin T, Measurable (fun p : Ω × X ↦ πHat p.1 t p.2)) :
    ∀ {k : ℕ}, k ≤ T →
      Measurable (fun p : Ω × X ↦ policyRollout F (extendPolicy (πHat p.1) πStar) p.2 k)
  | 0, _ => measurable_snd
  | k + 1, hk => by
    have hk_lt : k < T := hk
    have hprev := measurable_policyRollout_extend (πStar := πStar) hF hπHat (Nat.le_of_succ_le hk)
    have hact := (hπHat ⟨k, hk_lt⟩).comp (measurable_fst.prodMk hprev)
    have heq : (fun p : Ω × X ↦ policyRollout F (extendPolicy (πHat p.1) πStar) p.2 (k + 1)) =
        fun p : Ω × X ↦ F (policyRollout F (extendPolicy (πHat p.1) πStar) p.2 k)
          (πHat p.1 ⟨k, hk_lt⟩ (policyRollout F (extendPolicy (πHat p.1) πStar) p.2 k)) := by
      funext p; simp only [policyRollout_succ, extendPolicy_of_lt _ _ hk_lt]
    rw [heq]; exact hF.comp (hprev.prodMk hact)

private lemma measurable_stage_integral_loss {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    [BorelSpace U] [SecondCountableTopology U]
    {D : Measure X} [IsProbabilityMeasure D]
    {F : X → U → X} (hF : Measurable (fun p : X × U ↦ F p.1 p.2))
    {T : ℕ} {πHat : Ω → Fin T → X → U} {πStar : X → U} (hStar : Measurable πStar)
    (hπHat : ∀ t : Fin T, Measurable (fun p : Ω × X ↦ πHat p.1 t p.2)) (t₀ : Fin T) :
    Measurable (fun ω : Ω ↦
      ∫ x₀, ‖πStar (policyRollout F (extendPolicy (πHat ω) πStar) x₀ t₀.1) -
        πHat ω t₀ (policyRollout F (extendPolicy (πHat ω) πStar) x₀ t₀.1)‖ ∂D) := by
  have hx := measurable_policyRollout_extend (πStar := πStar) hF hπHat t₀.2.le
  exact (((hStar.comp hx).sub ((hπHat t₀).comp
    (measurable_fst.prodMk hx))).norm).stronglyMeasurable.integral_prod_right'.measurable

/-- The high-probability training event `ℰ` of Theorem : on `ℰ`, every
stage `t : Fin T` satisfies the empirical Bernstein expectation bound. -/
def forwardGoodEvent (D : Measure X) (F : X → U → X) (πStar : X → U)
    (cardPi n T : ℕ) (Bu δ : ℝ)
    (πHat : (∀ t : Fin T, Fin (forwardSampleSize n t) → X) → Fin T → (X → U)) :
    Set (∀ t : Fin T, Fin (forwardSampleSize n t) → X) :=
  {ω | ∀ t : Fin T,
    ∫ x₀, ‖πStar (policyRollout F (extendPolicy (πHat ω) πStar) x₀ t.1) -
        πHat ω t (policyRollout F (extendPolicy (πHat ω) πStar) x₀ t.1)‖ ∂D ≤
      7 * Bu * Real.log (2 * (T : ℝ) * (cardPi : ℝ) / δ) / (forwardSampleSize n t : ℝ)}

/-- Definitional unfolding of `forwardGoodEvent`. -/
theorem forwardGoodEvent_def (D : Measure X) (F : X → U → X) (πStar : X → U)
    (cardPi n T : ℕ) (Bu δ : ℝ)
    (πHat : (∀ t : Fin T, Fin (forwardSampleSize n t) → X) → Fin T → (X → U)) :
    forwardGoodEvent D F πStar cardPi n T Bu δ πHat =
      {ω | ∀ t : Fin T,
        ∫ x₀, ‖πStar (policyRollout F (extendPolicy (πHat ω) πStar) x₀ t.1) -
            πHat ω t (policyRollout F (extendPolicy (πHat ω) πStar) x₀ t.1)‖ ∂D ≤
          7 * Bu * Real.log (2 * (T : ℝ) * (cardPi : ℝ) / δ) / (forwardSampleSize n t : ℝ)} :=
  rfl

/-- **Theorem **: under Assumption  (`IsPolicyClass`),
for horizon `T ≥ 1`, sample parameter `n ≥ 1` (hence all `n ≥ 2`), confidence `δ ∈ (0, 1)`, and
any measurable forward ERM algorithm `πHat` (`IsForwardERM`), the measurable event
`ℰ = forwardGoodEvent D F πStar PiSet.card n T Bu δ πHat` has training probability at least `1 - δ`,
and on `ℰ` every stage `t : Fin T` satisfies
`∫ x₀, ‖πStar (xHat t x₀) - πHat ω t (xHat t x₀)‖ ∂D ≤`
`7 * Bu * log (2 * T * PiSet.card / δ) / n_t`. -/
theorem forward_empirical_bernstein_bound [MeasurableSpace U] [BorelSpace U]
    [SecondCountableTopology U]
    {D : Measure X} [IsProbabilityMeasure D]
    {F : X → U → X} (hF : Measurable (fun p : X × U ↦ F p.1 p.2))
    {PiSet : Finset (X → U)} {πStar : X → U} {𝒰 : Set U} {Bu : ℝ}
    (hPiSet : IsPolicyClass PiSet πStar 𝒰 Bu) (hPiSet_meas : ∀ π ∈ PiSet, Measurable π)
    {n T : ℕ} (hn : 1 ≤ n) (hT : 1 ≤ T)
    {πHat : (∀ t : Fin T, Fin (forwardSampleSize n t) → X) → Fin T → (X → U)}
    (herm : IsForwardERM F PiSet πStar n T πHat)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let ℰ := forwardGoodEvent D F πStar PiSet.card n T Bu δ πHat
    MeasurableSet ℰ ∧
      1 - δ ≤ (forwardTrainMeasure D n T).real ℰ ∧
      ∀ ω ∈ ℰ, ∀ t : Fin T,
        ∫ x₀, ‖πStar (policyRollout F (extendPolicy (πHat ω) πStar) x₀ t.1) -
            πHat ω t (policyRollout F (extendPolicy (πHat ω) πStar) x₀ t.1)‖ ∂D ≤
          7 * Bu * Real.log (2 * (T : ℝ) * (PiSet.card : ℝ) / δ) / (forwardSampleSize n t : ℝ) := by
  classical
  have hStar_meas : Measurable πStar := hPiSet_meas πStar hPiSet.1
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hT)
  let δ' : ℝ := δ / (T : ℝ)
  have hδ'0 : 0 < δ' := div_pos hδ0 hT_pos
  have hδ'1 : δ' < 1 := by
    have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    exact (div_lt_one hT_pos).mpr (lt_of_lt_of_le hδ1 hT_ge1)
  have hlog_eq : 2 * (PiSet.card : ℝ) / δ' = 2 * (T : ℝ) * (PiSet.card : ℝ) / δ := by
    dsimp only [δ']; field_simp [hδ0.ne', hT_pos.ne']
  let μs : ∀ s : Fin T, Measure (Fin (forwardSampleSize n s) → X) :=
    fun s ↦ Measure.pi (fun _ : Fin (forwardSampleSize n s) ↦ D)
  let bad : Fin T → Set (∀ s : Fin T, Fin (forwardSampleSize n s) → X) := fun t₀ ↦
    {ω | 7 * Bu * Real.log (2 * (T : ℝ) * (PiSet.card : ℝ) / δ) / (forwardSampleSize n t₀ : ℝ) <
      ∫ x₀, ‖πStar (policyRollout F (extendPolicy (πHat ω) πStar) x₀ t₀.1) -
        πHat ω t₀ (policyRollout F (extendPolicy (πHat ω) πStar) x₀ t₀.1)‖ ∂D}
  have hbad_meas : ∀ t₀ : Fin T, MeasurableSet (bad t₀) := fun t₀ ↦
    measurableSet_lt measurable_const (measurable_stage_integral_loss hF hStar_meas herm.2.2.2 t₀)
  have hbad_le : ∀ t₀ : Fin T, (forwardTrainMeasure D n T).real (bad t₀) ≤ δ' := by
    intro t₀
    have hmt_le : forwardTrainMeasure D n T (bad t₀) ≤ ENNReal.ofReal δ' := by
      rw [forwardTrainMeasure_def]
      calc Measure.pi μs (bad t₀)
          = ∫⁻ ω, (bad t₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂Measure.pi μs :=
            (lintegral_indicator_one (hbad_meas t₀)).symm
        _ = ∫⁻ ω, ∫⁻ y, (bad t₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) (Function.update ω t₀ y)
              ∂μs t₀ ∂Measure.pi μs :=
            (TauCeti.lintegral_pi_update μs (measurable_const.indicator (hbad_meas t₀)) t₀).symm
        _ ≤ ∫⁻ _ω, ENNReal.ofReal δ' ∂Measure.pi μs := by
              refine lintegral_mono fun ω ↦ ?_
              let prev : Fin t₀.1 → X → U := fun s ↦ πHat ω ⟨s.1, lt_trans s.2 t₀.2⟩
              let ϕ : X → X := fun x₀ ↦ stageRollout F prev x₀
              have hϕ_meas : Measurable ϕ :=
                measurable_stageRollout_const hF prev fun s ↦ hPiSet_meas _ (herm.1 ω _)
              let P : Measure X := D.map ϕ
              have hP : IsProbabilityMeasure P :=
                ⟨by rw [Measure.map_apply hϕ_meas MeasurableSet.univ]; simp⟩
              let BadP : Set (Fin (forwardSampleSize n t₀) → X) :=
                {xs | ∃ π ∈ PiSet, empiricalImitationLoss πStar π xs = 0 ∧
                  7 * Bu * Real.log (2 * (PiSet.card : ℝ) / δ') / (forwardSampleSize n t₀ : ℝ) <
                    ∫ x, ‖πStar x - π x‖ ∂P}
              have hslice_sub :
                  {y : Fin (forwardSampleSize n t₀) → X | Function.update ω t₀ y ∈ bad t₀} ⊆
                    (fun y i ↦ ϕ (y i)) ⁻¹' BadP := by
                intro y hy
                simp only [Set.mem_ofPred_eq, Set.mem_preimage, BadP] at hy ⊢
                let ω' := Function.update ω t₀ y
                have hprev_eq : ∀ s : Fin t₀.1, πHat ω' ⟨s.1, lt_trans s.2 t₀.2⟩ = prev s :=
                  fun s ↦ herm.2.1 ⟨s.1, lt_trans s.2 t₀.2⟩ ω' ω fun r hr ↦
                    Function.update_of_ne
                      (fun hEq ↦ by rw [hEq] at hr; exact absurd hr (not_le_of_gt s.2)) y ω
                have hroll_eq : ∀ x₀ : X,
                    policyRollout F (extendPolicy (πHat ω') πStar) x₀ t₀.1 = ϕ x₀ := fun x₀ ↦ by
                  symm; exact stageRollout_eq_policyRollout F prev _
                    (fun s ↦ by rw [extendPolicy_of_lt _ _ (lt_trans s.2 t₀.2), hprev_eq s]) x₀
                refine ⟨πHat ω' t₀, herm.1 ω' t₀, ?_, ?_⟩
                · apply le_antisymm _ (empiricalImitationLoss_nonneg _ _ _)
                  have hxs_eq :
                      (fun i ↦ stageRollout F
                        (fun s : Fin t₀.1 ↦ πHat ω' ⟨s.1, lt_trans s.2 t₀.2⟩) (ω' t₀ i)) =
                      (fun i ↦ ϕ (y i)) := by
                    funext i
                    have h1 : (fun s : Fin t₀.1 ↦ πHat ω' ⟨s.1, lt_trans s.2 t₀.2⟩) = prev :=
                      funext hprev_eq
                    have hupd : ω' t₀ = y := Function.update_self t₀ y ω
                    rw [h1, hupd]
                  simpa only [hxs_eq, empiricalImitationLoss_self] using
                    herm.2.2.1 t₀ ω' πStar hPiSet.1
                · rw [hlog_eq]
                  have hint_P : ∫ x, ‖πStar x - πHat ω' t₀ x‖ ∂P =
                      ∫ x₀, ‖πStar (ϕ x₀) - πHat ω' t₀ (ϕ x₀)‖ ∂D :=
                    integral_map hϕ_meas.aemeasurable
                      ((hStar_meas.sub (hPiSet_meas _ (herm.1 ω' t₀))).norm.aestronglyMeasurable)
                  rw [hint_P]
                  have hy' : ω' ∈ bad t₀ := hy
                  simp only [bad, Set.mem_ofPred_eq, hroll_eq] at hy'
                  exact hy'
              have hslice_meas : MeasurableSet
                  {y : Fin (forwardSampleSize n t₀) → X | Function.update ω t₀ y ∈ bad t₀} :=
                (measurable_update (a := t₀) ω) (hbad_meas t₀)
              have hind_eq : ∫⁻ y, (bad t₀).indicator (fun _ ↦ (1 : ℝ≥0∞))
                  (Function.update ω t₀ y) ∂μs t₀ =
                  μs t₀ {y | Function.update ω t₀ y ∈ bad t₀} := by
                rw [← lintegral_indicator_one hslice_meas]
                refine lintegral_congr fun y ↦ ?_
                by_cases hy : Function.update ω t₀ y ∈ bad t₀
                · simp [hy]
                · simp [hy]
              have hmp_pi : MeasurePreserving (fun (y : Fin (forwardSampleSize n t₀) → X) i ↦
                  ϕ (y i)) (μs t₀) (Measure.pi fun _ : Fin (forwardSampleSize n t₀) ↦ P) :=
                measurePreserving_pi (fun _ ↦ D) (fun _ ↦ P) (fun _ ↦ ⟨hϕ_meas, rfl⟩)
              have hBadP_meas : MeasurableSet BadP := by
                have hBadP_eq : BadP = ⋃ π ∈ PiSet.filter (fun π ↦
                    7 * Bu * Real.log (2 * (PiSet.card : ℝ) / δ') / (forwardSampleSize n t₀ : ℝ) <
                      ∫ x, ‖πStar x - π x‖ ∂P),
                    {xs | empiricalImitationLoss πStar π xs = 0} := by
                  ext xs; simp only [BadP, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter]
                  exact ⟨fun ⟨π, hπ, h0, hlt⟩ ↦ ⟨π, ⟨hπ, hlt⟩, h0⟩,
                    fun ⟨π, ⟨hπ, hlt⟩, h0⟩ ↦ ⟨π, hπ, h0, hlt⟩⟩
                rw [hBadP_eq]
                refine MeasurableSet.biUnion (Finset.countable_toSet _) fun π hπ ↦ ?_
                exact (measurable_empiricalImitationLoss hStar_meas
                  (hPiSet_meas π (Finset.mem_filter.mp hπ).1) _) (measurableSet_singleton 0)
              have hsingle := single_stage_erm_zero_loss_bad_prob_le (P := P) hPiSet.1 hPiSet.2.2.2
                (fun π hπ x ↦ norm_le_of_isPolicyClass hPiSet hπ x) hStar_meas hPiSet_meas
                (le_trans hn (le_forwardSampleSize n t₀)) hδ'0 hδ'1
              rw [hind_eq]
              calc μs t₀ {y | Function.update ω t₀ y ∈ bad t₀}
                  ≤ μs t₀ ((fun y i ↦ ϕ (y i)) ⁻¹' BadP) := measure_mono hslice_sub
                _ = (Measure.pi fun _ : Fin (forwardSampleSize n t₀) ↦ P) BadP :=
                      hmp_pi.measure_preimage hBadP_meas.nullMeasurableSet
                _ = ENNReal.ofReal ((Measure.pi fun _ : Fin (forwardSampleSize n t₀) ↦ P).real
                      BadP) := (ofReal_measureReal (measure_ne_top _ _)).symm
                _ ≤ ENNReal.ofReal δ' := ENNReal.ofReal_le_ofReal hsingle
        _ = ENNReal.ofReal δ' := by simp
    rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal hδ'0.le hmt_le
  let ℰ := forwardGoodEvent D F πStar PiSet.card n T Bu δ πHat
  have hℰ_eq : ℰ = (⋃ t₀ : Fin T, bad t₀)ᶜ := by
    ext ω; simp only [ℰ, forwardGoodEvent_def, bad, Set.mem_ofPred_eq, Set.mem_compl_iff,
      Set.mem_iUnion, not_exists, not_lt]
  have hℰ_meas : MeasurableSet ℰ := by rw [hℰ_eq]; exact (MeasurableSet.iUnion hbad_meas).compl
  have hℰ_prob : 1 - δ ≤ (forwardTrainMeasure D n T).real ℰ := by
    rw [hℰ_eq, probReal_compl_eq_one_sub (MeasurableSet.iUnion hbad_meas)]
    have hunion : (forwardTrainMeasure D n T).real (⋃ t₀ : Fin T, bad t₀) ≤ δ := calc
      (forwardTrainMeasure D n T).real (⋃ t₀ : Fin T, bad t₀)
          ≤ ∑ t₀ : Fin T, (forwardTrainMeasure D n T).real (bad t₀) :=
            measureReal_iUnion_fintype_le _
      _ ≤ ∑ _t₀ : Fin T, δ' := Finset.sum_le_sum fun t₀ _ ↦ hbad_le t₀
      _ = δ := by simp [δ', mul_div_cancel₀ δ hT_pos.ne']
    linarith
  exact ⟨hℰ_meas, hℰ_prob, fun ω hω t ↦ hω t⟩

/-- **Summed-expectation bound (`(B.4)`)**: whenever stage `t : Fin T` satisfies
`a t ≤ 7 * Bu * log (2 * T * cardPi / δ) / forwardSampleSize n t`, summing across `t : Fin T`
yields `∑ t : Fin T, a t ≤ 14 * Bu * log (2 * T * cardPi / δ) / n`. -/
theorem sum_integral_imitation_loss_le {n T cardPi : ℕ} (hn : 1 ≤ n) (hT : 1 ≤ T)
    (hcard : 1 ≤ cardPi) {Bu δ : ℝ} (hBu_nn : 0 ≤ Bu) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {a : Fin T → ℝ}
    (ha : ∀ t : Fin T,
      a t ≤ 7 * Bu * Real.log (2 * (T : ℝ) * (cardPi : ℝ) / δ) / (forwardSampleSize n t : ℝ)) :
    ∑ t : Fin T, a t ≤ 14 * Bu * Real.log (2 * (T : ℝ) * (cardPi : ℝ) / δ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn)
  have hcard1 : (1 : ℝ) ≤ (cardPi : ℝ) := by exact_mod_cast hcard
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hlog_nn : 0 ≤ Real.log (2 * (T : ℝ) * (cardPi : ℝ) / δ) := by
    apply Real.log_nonneg; rw [one_le_div hδ0]; nlinarith
  set C : ℝ := 7 * Bu * Real.log (2 * (T : ℝ) * (cardPi : ℝ) / δ)
  have hC_nn : 0 ≤ C := by positivity
  let t0 : Fin T := ⟨0, lt_of_lt_of_le zero_lt_one hT⟩
  have hsplit : ∑ t : Fin T, a t = a t0 + ∑ t ∈ Finset.univ.erase t0, a t :=
    (Finset.add_sum_erase Finset.univ a (Finset.mem_univ t0)).symm
  have h0_le : a t0 ≤ C / (n : ℝ) := by simpa only [t0, forwardSampleSize_zero, C] using ha t0
  have htail_le : ∑ t ∈ Finset.univ.erase t0, a t ≤ C / (n : ℝ) := by
    have hterm : ∀ t ∈ Finset.univ.erase t0,
        a t ≤ (C / (forwardSeriesConst * (n : ℝ))) *
          (1 / ((t.1 : ℝ) * (Real.log ((t.1 : ℝ) + 1)) ^ 2)) := by
      intro t ht
      have ht_pos : 0 < t.1 := Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp ht).1 (Fin.ext h0)
      have htR_pos : (0 : ℝ) < (t.1 : ℝ) := Nat.cast_pos.mpr ht_pos
      have ht1 : (1 : ℝ) ≤ (t.1 : ℝ) := by exact_mod_cast ht_pos
      have hlogt_pos : 0 < Real.log ((t.1 : ℝ) + 1) := Real.log_pos (by linarith)
      have hc_pos : 0 < forwardSeriesConst := forwardSeriesConst_pos
      have hden_pos :
          0 < forwardSeriesConst * (n : ℝ) * (t.1 : ℝ) * (Real.log ((t.1 : ℝ) + 1)) ^ 2 := by
        positivity
      calc a t ≤ C / (forwardSampleSize n t.1 : ℝ) := ha t
        _ ≤ C / (forwardSeriesConst * (n : ℝ) * (t.1 : ℝ) * (Real.log ((t.1 : ℝ) + 1)) ^ 2) :=
              div_le_div_of_nonneg_left hC_nn hden_pos
                (by linarith [forwardSampleSize_ge_bound n t.1])
        _ = (C / (forwardSeriesConst * (n : ℝ))) *
              (1 / ((t.1 : ℝ) * (Real.log ((t.1 : ℝ) + 1)) ^ 2)) := by ring
    have hsum_ico :
        ∑ t ∈ Finset.univ.erase t0, (1 / ((t.1 : ℝ) * (Real.log ((t.1 : ℝ) + 1)) ^ 2)) =
          ∑ k ∈ Finset.Ico 1 T, 1 / ((k : ℝ) * (Real.log ((k : ℝ) + 1)) ^ 2) := by
      refine Finset.sum_bij (fun t _ ↦ t.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_ (fun _ _ ↦ rfl)
      · intro t ht
        exact Finset.mem_Ico.mpr
          ⟨Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp ht).1 (Fin.ext h0), t.2⟩
      · intro k hk; obtain ⟨_, hkT⟩ := Finset.mem_Ico.mp hk
        exact ⟨⟨k, hkT⟩, Finset.mem_erase.mpr ⟨fun h ↦ by
          have : k = 0 := congrArg Fin.val h; omega, Finset.mem_univ _⟩, rfl⟩
    calc ∑ t ∈ Finset.univ.erase t0, a t
        ≤ ∑ t ∈ Finset.univ.erase t0, (C / (forwardSeriesConst * (n : ℝ))) *
            (1 / ((t.1 : ℝ) * (Real.log ((t.1 : ℝ) + 1)) ^ 2)) := Finset.sum_le_sum hterm
      _ = (C / (forwardSeriesConst * (n : ℝ))) *
            ∑ k ∈ Finset.Ico 1 T, 1 / ((k : ℝ) * (Real.log ((k : ℝ) + 1)) ^ 2) := by
              rw [← Finset.mul_sum, hsum_ico]
      _ ≤ (C / (forwardSeriesConst * (n : ℝ))) * forwardSeriesConst :=
            mul_le_mul_of_nonneg_left (sum_inv_mul_log_sq_le_forwardSeriesConst T)
              (div_nonneg hC_nn (mul_nonneg forwardSeriesConst_pos.le hn_pos.le))
      _ = C / (n : ℝ) := by
            have hc_ne : forwardSeriesConst ≠ 0 := forwardSeriesConst_pos.ne'
            field_simp [hc_ne, hn_pos.ne']
  rw [hsplit]
  have h2C : C / (n : ℝ) + C / (n : ℝ) =
      14 * Bu * Real.log (2 * (T : ℝ) * (cardPi : ℝ) / δ) / (n : ℝ) := by dsimp only [C]; ring
  linarith

/-- **Parameterized Corollary **: on the same high-probability training event
`ℰ = forwardGoodEvent D F πStar PiSet.card n T Bu δ πHat` (of probability `≥ 1 - δ`), for any test
failure budget `δTest > 0` and every `ω ∈ ℰ`, the initial-state probability that
`‖πStar (xHat t x₀) - πHat ω t (xHat t x₀)‖ ≤ 14 * Bu * log (2 * T * PiSet.card / δ) / (n * δTest)`
for all `t : Fin T` is at least `1 - δTest`. -/
theorem forward_markov_high_prob_bound_of_deltaTest [MeasurableSpace U] [BorelSpace U]
    [SecondCountableTopology U]
    {D : Measure X} [IsProbabilityMeasure D]
    {F : X → U → X} (hF : Measurable (fun p : X × U ↦ F p.1 p.2))
    {PiSet : Finset (X → U)} {πStar : X → U} {𝒰 : Set U} {Bu : ℝ}
    (hPiSet : IsPolicyClass PiSet πStar 𝒰 Bu) (hPiSet_meas : ∀ π ∈ PiSet, Measurable π)
    {n T : ℕ} (hn : 1 ≤ n) (hT : 1 ≤ T)
    {πHat : (∀ t : Fin T, Fin (forwardSampleSize n t) → X) → Fin T → (X → U)}
    (herm : IsForwardERM F PiSet πStar n T πHat)
    {δ δTest : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδTest0 : 0 < δTest) :
    let ℰ := forwardGoodEvent D F πStar PiSet.card n T Bu δ πHat
    MeasurableSet ℰ ∧
      1 - δ ≤ (forwardTrainMeasure D n T).real ℰ ∧
      ∀ ω ∈ ℰ,
        1 - δTest ≤ D.real {x₀ : X | ∀ t : Fin T,
          ‖πStar (policyRollout F (extendPolicy (πHat ω) πStar) x₀ t.1) -
              πHat ω t (policyRollout F (extendPolicy (πHat ω) πStar) x₀ t.1)‖ ≤
            14 * Bu * Real.log (2 * (T : ℝ) * (PiSet.card : ℝ) / δ) / ((n : ℝ) * δTest)} := by
  have hmain := forward_empirical_bernstein_bound (D := D) hF hPiSet hPiSet_meas hn hT herm hδ0 hδ1
  refine ⟨hmain.1, hmain.2.1, fun ω hω ↦ ?_⟩
  have hStar_meas : Measurable πStar := hPiSet_meas πStar hPiSet.1
  have hcard_pos : 1 ≤ PiSet.card := Finset.card_pos.mpr ⟨πStar, hPiSet.1⟩
  set εn : ℝ := 14 * Bu * Real.log (2 * (T : ℝ) * (PiSet.card : ℝ) / δ) / (n : ℝ)
  have hsum_le := sum_integral_imitation_loss_le hn hT hcard_pos hPiSet.2.2.2 hδ0 hδ1
    (hmain.2.2 ω hω)
  let f : Fin T → X → ℝ := fun t x₀ ↦
    ‖πStar (policyRollout F (extendPolicy (πHat ω) πStar) x₀ t.1) -
      πHat ω t (policyRollout F (extendPolicy (πHat ω) πStar) x₀ t.1)‖
  have hf_meas : ∀ t : Fin T, Measurable (f t) := fun t ↦ by
    have hroll_meas :
        Measurable (fun x₀ ↦ policyRollout F (extendPolicy (πHat ω) πStar) x₀ t.1) := by
      have hst : (fun x₀ ↦ policyRollout F (extendPolicy (πHat ω) πStar) x₀ t.1) =
          fun x₀ ↦ stageRollout F (fun s : Fin t.1 ↦ πHat ω ⟨s.1, lt_trans s.2 t.2⟩) x₀ :=
        funext fun x₀ ↦ (stageRollout_eq_policyRollout F _ _
          (fun s ↦ extendPolicy_of_lt _ _ (lt_trans s.2 t.2)) x₀).symm
      rw [hst]; exact measurable_stageRollout_const hF _ fun s ↦ hPiSet_meas _ (herm.1 ω _)
    exact ((hStar_meas.comp hroll_meas).sub ((hPiSet_meas _ (herm.1 ω t)).comp hroll_meas)).norm
  have hf_int : ∀ t : Fin T, Integrable (f t) D := fun t ↦ by
    refine Integrable.of_bound (hf_meas t).aestronglyMeasurable (2 * Bu)
      (Eventually.of_forall fun x₀ ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have h1 := norm_le_of_isPolicyClass hPiSet hPiSet.1
      (policyRollout F (extendPolicy (πHat ω) πStar) x₀ t.1)
    have h2 := norm_le_of_isPolicyClass hPiSet (herm.1 ω t)
      (policyRollout F (extendPolicy (πHat ω) πStar) x₀ t.1)
    exact (norm_sub_le _ _).trans (by linarith)
  let S : X → ℝ := fun x₀ ↦ ∑ t : Fin T, f t x₀
  have hS_int : Integrable S D := integrable_finsetSum Finset.univ fun t _ ↦ hf_int t
  have hS_nn : 0 ≤ᵐ[D] S := Eventually.of_forall fun x₀ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hS_integral : ∫ x₀, S x₀ ∂D ≤ εn :=
    (integral_finsetSum Finset.univ fun t _ ↦ hf_int t).symm ▸ hsum_le
  have hthr_eq : 14 * Bu * Real.log (2 * (T : ℝ) * (PiSet.card : ℝ) / δ) / ((n : ℝ) * δTest) =
      εn / δTest := by dsimp only [εn]; rw [div_div]
  let Good : Set X := {x₀ | ∀ t : Fin T, f t x₀ ≤ εn / δTest}
  have hGood_meas : MeasurableSet Good := by
    have hEq : Good = ⋂ t : Fin T, {x₀ | f t x₀ ≤ εn / δTest} := by ext x₀; simp [Good]
    rw [hEq]; exact MeasurableSet.iInter fun t ↦ measurableSet_le (hf_meas t) measurable_const
  have hεn_nn : 0 ≤ εn := by
    have hlog_nn : 0 ≤ Real.log (2 * (T : ℝ) * (PiSet.card : ℝ) / δ) := by
      apply Real.log_nonneg; rw [one_le_div hδ0]
      have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      have hC1 : (1 : ℝ) ≤ (PiSet.card : ℝ) := by exact_mod_cast hcard_pos
      nlinarith
    have hBu_nn := hPiSet.2.2.2; positivity
  have hcompl_le : D.real Goodᶜ ≤ δTest := by
    rcases hεn_nn.eq_or_lt with hε0 | hε_pos
    · have hS_int0 : ∫ x₀, S x₀ ∂D = 0 := le_antisymm (hS_integral.trans_eq hε0.symm)
        (integral_nonneg fun x₀ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      have hGood_ae : ∀ᵐ x₀ ∂D, x₀ ∈ Good := by
        filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hS_nn hS_int).mp hS_int0] with x₀ hx₀
        intro t
        have hft0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ norm_nonneg _)).mp hx₀ t
          (Finset.mem_univ t)
        change f t x₀ = 0 at hft0
        rw [hft0, ← hε0, zero_div]
      rw [measureReal_def]
      have hzero : D Goodᶜ = 0 := ae_iff.mp hGood_ae
      rw [hzero, ENNReal.toReal_zero]; exact hδTest0.le
    · have hthr_pos : 0 < εn / δTest := div_pos hε_pos hδTest0
      have hsub : Goodᶜ ⊆ {x₀ | εn / δTest ≤ S x₀} := fun x₀ hx₀ ↦ by
        simp only [Good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hx₀
        rcases hx₀ with ⟨t, ht⟩
        exact ht.le.trans (Finset.single_le_sum (f := fun t ↦ f t x₀)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ t))
      have hge_le : D.real {x₀ | εn / δTest ≤ S x₀} ≤ δTest := by
        have h1 := (mul_meas_ge_le_integral_of_nonneg hS_nn hS_int (εn / δTest)).trans hS_integral
        have h2 := (le_div_iff₀' hthr_pos).mpr h1
        rwa [show εn / (εn / δTest) = δTest by field_simp [hε_pos.ne', hδTest0.ne']] at h2
      exact (measureReal_mono hsub).trans hge_le
  have hGood_prob : 1 - δTest ≤ D.real Good := by
    have hcomp := probReal_compl_eq_one_sub (μ := D) hGood_meas; linarith
  simpa only [Good, f, hthr_eq] using hGood_prob

/-- **Corollary **: specialization of
`forward_markov_high_prob_bound_of_deltaTest` at `δTest = δ`. -/
theorem forward_markov_high_prob_bound [MeasurableSpace U] [BorelSpace U]
    [SecondCountableTopology U]
    {D : Measure X} [IsProbabilityMeasure D]
    {F : X → U → X} (hF : Measurable (fun p : X × U ↦ F p.1 p.2))
    {PiSet : Finset (X → U)} {πStar : X → U} {𝒰 : Set U} {Bu : ℝ}
    (hPiSet : IsPolicyClass PiSet πStar 𝒰 Bu) (hPiSet_meas : ∀ π ∈ PiSet, Measurable π)
    {n T : ℕ} (hn : 1 ≤ n) (hT : 1 ≤ T)
    {πHat : (∀ t : Fin T, Fin (forwardSampleSize n t) → X) → Fin T → (X → U)}
    (herm : IsForwardERM F PiSet πStar n T πHat)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let ℰ := forwardGoodEvent D F πStar PiSet.card n T Bu δ πHat
    MeasurableSet ℰ ∧
      1 - δ ≤ (forwardTrainMeasure D n T).real ℰ ∧
      ∀ ω ∈ ℰ,
        1 - δ ≤ D.real {x₀ : X | ∀ t : Fin T,
          ‖πStar (policyRollout F (extendPolicy (πHat ω) πStar) x₀ t.1) -
              πHat ω t (policyRollout F (extendPolicy (πHat ω) πStar) x₀ t.1)‖ ≤
            14 * Bu * Real.log (2 * (T : ℝ) * (PiSet.card : ℝ) / δ) / ((n : ℝ) * δ)} :=
  forward_markov_high_prob_bound_of_deltaTest hF hPiSet hPiSet_meas hn hT herm hδ0 hδ1 hδ0

end FiniteEmpiricalBernstein

end Papers.arxiv_2210_09206

