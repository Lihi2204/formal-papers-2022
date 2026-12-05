module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Braides, "A simplified
   counterexample to the integral representation of the relaxation of double integrals",
   arXiv:2212.11200, https://arxiv.org/abs/2212.11200, DOI: https://doi.org/10.5802/crmath.558.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11200.Biconjugate

import PaperLib.Analysis.Variational.DirectMethod
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Two-value structure of finite-energy states and relaxation lower bound

This module proves that any `u ∈ L¹(0, 1)` with `braidesEnergy u < ⊤` takes at most two values
`z` and `z + 1` almost everywhere, computes `braidesEnergy u` explicitly in terms of the mean
`∫ u` and `z` (and in terms of the cross-set measure `{x | u x = z} ×ˢ {y | u y = z + 1}`), defines
the admissibility constraint `braidesConstraint` and variational characterization formula
`braidesCharacFormula`, establishes the sequential weak-$L^1$ lower bound via subsequence
extraction, proves convexity of the real epigraph and weak-$L^1$ lower semicontinuity of
`braidesCharacFormula`, and deduces `braidesCharacFormula ≤ weakLscEnvelope braidesEnergy` together
with the global lower bound `1 / 2 ≤ weakLscEnvelope braidesEnergy u`.

## Main declarations

* Two-value structure and cross-measure identity:
  `exists_ae_mem_pair_of_braidesEnergy_lt_top`, `braidesEnergy_eq_of_ae_mem_pair`,
  `braidesEnergy_eq_one_sub_two_mul_cross_measure`.
* Admissibility constraint and characterization formula:
  `braidesConstraint`, `braidesConstraint_def`, `braidesConstraint_iff`,
  `braidesConstraint_iff_ae_mem_Icc`, `nonempty_braidesConstraint_iff`,
  `isCompact_braidesConstraint`, `braidesCharacFormula`, `braidesCharacFormula_def`,
  `braidesCharacFormula_eq_top_of_not_essOsc`, `braidesCharacFormula_le_of_braidesConstraint`,
  `exists_isMinOn_braidesCharacFormula`.
* Sequential and topological weak-$L^1$ lower bounds:
  `exists_braidesConstraint_and_tendsto_of_weak_liminf_lt_top`,
  `braidesCharacFormula_le_liminf_of_tendsto_weak`, `braidesCharacFormula_le_braidesEnergy`,
  `convex_epigraph_braidesCharacFormula`, `lowerSemicontinuous_braidesCharacFormula`,
  `lowerSemicontinuous_weakSpace_braidesCharacFormula`, `braidesCharacFormula_le_weakLscEnvelope`,
  `half_le_braidesCharacFormula`, `half_le_weakLscEnvelope_braidesEnergy`.

## Source correspondence

* Source paper: `main.tex` (`arXiv:2212.11200`):
  - Lines 97–129, `\eqref{constraint}`, `\eqref{limFj}`, `\eqref{tuz}`, `\eqref{charac}`:
    `exists_ae_mem_pair_of_braidesEnergy_lt_top`, `braidesEnergy_eq_of_ae_mem_pair`,
    `braidesConstraint`, `braidesCharacFormula`, `exists_isMinOn_braidesCharacFormula`,
    `exists_braidesConstraint_and_tendsto_of_weak_liminf_lt_top`,
    `braidesCharacFormula_le_liminf_of_tendsto_weak`, `braidesCharacFormula_le_weakLscEnvelope`,
    `half_le_weakLscEnvelope_braidesEnergy`.
  - Line 192: `braidesEnergy_eq_one_sub_two_mul_cross_measure`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_11200

open MeasureTheory Filter Set Topology
open scoped ENNReal

/-! ### Two-value structure lemma and cross-measure identity -/

/-- Any `u ∈ L¹(0, 1)` with finite energy `braidesEnergy u < ⊤` takes at most two values
`z` and `z + 1` almost everywhere. -/
theorem exists_ae_mem_pair_of_braidesEnergy_lt_top {u : Lp ℝ 1 unitLebesgue}
    (hu : braidesEnergy u < ⊤) :
    ∃ z : ℝ, ∀ᵐ x ∂unitLebesgue, u x = z ∨ u x = z + 1 := by
  let u' : ℝ → ℝ := (Lp.aestronglyMeasurable u).mk u
  have hu' : ⇑u =ᵐ[unitLebesgue] u' := (Lp.aestronglyMeasurable u).ae_eq_mk
  have hu'_meas : Measurable u' := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable
  have hlin_lt :
      ∫⁻ p : ℝ × ℝ, braidesIntegrand (u' p.1 - u' p.2) ∂(unitLebesgue.prod unitLebesgue) < ⊤ := by
    have hE := hu
    rw [braidesEnergy_eq_doubleIntegral, doubleIntegral_congr_fun_ae _ hu'] at hE
    exact EReal.coe_ennreal_lt_coe_ennreal_iff.mp hE
  have hint_meas : Measurable (fun p : ℝ × ℝ ↦ braidesIntegrand (u' p.1 - u' p.2)) :=
    measurable_braidesIntegrand.comp
      ((hu'_meas.comp measurable_fst).sub (hu'_meas.comp measurable_snd))
  have hae_lt : ∀ᵐ p : ℝ × ℝ ∂(unitLebesgue.prod unitLebesgue),
      braidesIntegrand (u' p.1 - u' p.2) < ⊤ :=
    ae_lt_top hint_meas hlin_lt.ne
  have hae_pair : ∀ᵐ x ∂unitLebesgue, ∀ᵐ y ∂unitLebesgue,
      u' x - u' y = 0 ∨ u' x - u' y = 1 ∨ u' x - u' y = -1 := by
    refine Measure.ae_ae_of_ae_prod (μ := unitLebesgue) (ν := unitLebesgue)
      (p := fun p : ℝ × ℝ ↦
        u' p.1 - u' p.2 = 0 ∨ u' p.1 - u' p.2 = 1 ∨ u' p.1 - u' p.2 = -1) ?_
    filter_upwards [hae_lt] with p hp
    by_contra hnot
    push Not at hnot
    rw [braidesIntegrand_of_ne hnot.1 hnot.2.1 hnot.2.2] at hp
    exact lt_irrefl (⊤ : ℝ≥0∞) hp
  obtain ⟨x₀, hx₀⟩ := hae_pair.exists
  let z₀ : ℝ := u' x₀
  have hae3 : ∀ᵐ y ∂unitLebesgue, u' y = z₀ ∨ u' y = z₀ + 1 ∨ u' y = z₀ - 1 :=
    hx₀.mono fun y hy ↦ by
      rcases hy with h | h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inr (by linarith))
      · exact Or.inr (Or.inl (by linarith))
  let Apos : Set ℝ := {x | u' x = z₀ + 1}
  let Aneg : Set ℝ := {x | u' x = z₀ - 1}
  by_cases hpos_zero : unitLebesgue Apos = 0
  · refine ⟨z₀ - 1, ?_⟩
    have hae_not : ∀ᵐ x ∂unitLebesgue, u' x ≠ z₀ + 1 :=
      ae_iff.mpr (by simpa only [ne_eq, not_not, Apos] using hpos_zero)
    filter_upwards [hu', hae3, hae_not] with x hux h3 hne
    rw [hux]
    rcases h3 with h | h | h
    · exact Or.inr (by linarith)
    · exact (hne h).elim
    · exact Or.inl h
  · by_cases hneg_zero : unitLebesgue Aneg = 0
    · refine ⟨z₀, ?_⟩
      have hae_not : ∀ᵐ x ∂unitLebesgue, u' x ≠ z₀ - 1 :=
        ae_iff.mpr (by simpa only [ne_eq, not_not, Aneg] using hneg_zero)
      filter_upwards [hu', hae3, hae_not] with x hux h3 hne
      rw [hux]
      rcases h3 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (hne h).elim
    · exfalso
      have hprod_pos : 0 < (unitLebesgue.prod unitLebesgue) (Apos ×ˢ Aneg) := by
        rw [Measure.prod_prod]
        exact ENNReal.mul_pos hpos_zero hneg_zero
      have htop_le : ⊤ ≤
          ∫⁻ p : ℝ × ℝ, braidesIntegrand (u' p.1 - u' p.2) ∂(unitLebesgue.prod unitLebesgue) := by
        calc
          (⊤ : ℝ≥0∞) = ⊤ * (unitLebesgue.prod unitLebesgue) (Apos ×ˢ Aneg) :=
            (ENNReal.top_mul hprod_pos.ne').symm
          _ = ∫⁻ _ in Apos ×ˢ Aneg, (⊤ : ℝ≥0∞) ∂(unitLebesgue.prod unitLebesgue) :=
            (setLIntegral_const (Apos ×ˢ Aneg) ⊤).symm
          _ ≤ ∫⁻ p in Apos ×ˢ Aneg,
              braidesIntegrand (u' p.1 - u' p.2) ∂(unitLebesgue.prod unitLebesgue) := by
            refine setLIntegral_mono hint_meas fun p hp ↦ ?_
            have hp1 : u' p.1 = z₀ + 1 := hp.1
            have hp2 : u' p.2 = z₀ - 1 := hp.2
            have hdiff : u' p.1 - u' p.2 = 2 := by linarith
            rw [hdiff, braidesIntegrand_of_ne (by norm_num) (by norm_num) (by norm_num)]
          _ ≤ ∫⁻ p : ℝ × ℝ,
              braidesIntegrand (u' p.1 - u' p.2) ∂(unitLebesgue.prod unitLebesgue) :=
            setLIntegral_le_lintegral _ _
      exact hlin_lt.not_ge htop_le

/-- Exact formula for `t = unitLebesgue.real {x | u x = z + 1}` and `braidesEnergy u` when
`u x ∈ {z, z + 1}` almost everywhere. -/
theorem braidesEnergy_eq_of_ae_mem_pair {u : Lp ℝ 1 unitLebesgue} {z : ℝ}
    (hu : ∀ᵐ x ∂unitLebesgue, u x = z ∨ u x = z + 1) :
    unitLebesgue.real {x | u x = z + 1} = ∫ x, u x ∂unitLebesgue - z ∧
      braidesEnergy u =
        (((∫ x, u x ∂unitLebesgue - z) ^ 2 +
          (∫ x, u x ∂unitLebesgue - z - 1) ^ 2 : ℝ) : EReal) := by
  let u' : ℝ → ℝ := (Lp.aestronglyMeasurable u).mk u
  have hu' : ⇑u =ᵐ[unitLebesgue] u' := (Lp.aestronglyMeasurable u).ae_eq_mk
  have hu'_meas : Measurable u' := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable
  let A : Set ℝ := {x | u' x = z + 1}
  let B : Set ℝ := {x | u' x = z}
  have hA_meas : MeasurableSet A := hu'_meas (measurableSet_singleton (z + 1))
  have hB_meas : MeasurableSet B := hu'_meas (measurableSet_singleton z)
  have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun x hxA hxB ↦ by
    have h1 : u' x = z + 1 := hxA
    have h2 : u' x = z := hxB
    linarith
  have hAB_ae : ∀ᵐ x ∂unitLebesgue, x ∈ A ∪ B := by
    filter_upwards [hu, hu'] with x hx hux
    rw [hux] at hx
    exact hx.symm
  have h_real_eq : unitLebesgue.real {x | u x = z + 1} = unitLebesgue.real A :=
    measureReal_congr (hu'.mono fun x hux ↦ by simp [A, hux])
  let t : ℝ := unitLebesgue.real A
  have ht_sum : t + unitLebesgue.real B = 1 := by
    have huniv : unitLebesgue.real (A ∪ B) = 1 := by
      have hcongr : A ∪ B =ᵐ[unitLebesgue] Set.univ :=
        hAB_ae.mono fun x hx ↦ by simp [hx]
      rw [measureReal_congr hcongr, probReal_univ]
    rw [← huniv, measureReal_union hAB_disj hB_meas]
  have hB_real : unitLebesgue.real B = 1 - t := by linarith
  have hu_ind : ⇑u =ᵐ[unitLebesgue] fun x ↦ z + A.indicator (fun _ ↦ (1 : ℝ)) x := by
    filter_upwards [hu, hu'] with x hx hux
    rw [hux] at hx ⊢
    by_cases hxA : x ∈ A
    · have h1 : u' x = z + 1 := hxA
      simp [hxA, h1]
    · have h2 : u' x = z := hx.resolve_right hxA
      simp [hxA, h2]
  have hint : ∫ x, u x ∂unitLebesgue = z + t := by
    have hind_int : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) unitLebesgue :=
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top unitLebesgue A)).integrable_indicator
        hA_meas
    rw [integral_congr_ae hu_ind, integral_add (integrable_const z) hind_int,
      integral_const, smul_eq_mul, probReal_univ, one_mul,
      integral_indicator hA_meas, setIntegral_const, smul_eq_mul, mul_one]
  have ht_eq : t = ∫ x, u x ∂unitLebesgue - z := by linarith
  refine ⟨h_real_eq.trans ht_eq, ?_⟩
  have hE_ind : ∀ᵐ p : ℝ × ℝ ∂(unitLebesgue.prod unitLebesgue),
      braidesIntegrand (u' p.1 - u' p.2) =
        ((A ×ˢ A) ∪ (B ×ˢ B)).indicator (fun _ ↦ (1 : ℝ≥0∞)) p := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hAB_ae,
      Measure.quasiMeasurePreserving_snd.ae hAB_ae] with p hp1 hp2
    rcases hp1 with h1A | h1B <;> rcases hp2 with h2A | h2B
    · have h1 : u' p.1 = z + 1 := h1A
      have h2 : u' p.2 = z + 1 := h2A
      rw [Set.indicator_of_mem (Or.inl ⟨h1A, h2A⟩), show u' p.1 - u' p.2 = 0 by linarith,
        braidesIntegrand_zero]
    · have hp_not : p ∉ (A ×ˢ A) ∪ (B ×ˢ B) := by
        rintro (⟨_, hA⟩ | ⟨hB, _⟩)
        · exact Set.disjoint_left.mp hAB_disj hA h2B
        · exact Set.disjoint_left.mp hAB_disj h1A hB
      have h1 : u' p.1 = z + 1 := h1A
      have h2 : u' p.2 = z := h2B
      rw [Set.indicator_of_notMem hp_not, show u' p.1 - u' p.2 = 1 by linarith,
        braidesIntegrand_one]
    · have hp_not : p ∉ (A ×ˢ A) ∪ (B ×ˢ B) := by
        rintro (⟨hA, _⟩ | ⟨_, hB⟩)
        · exact Set.disjoint_left.mp hAB_disj hA h1B
        · exact Set.disjoint_left.mp hAB_disj h2A hB
      have h1 : u' p.1 = z := h1B
      have h2 : u' p.2 = z + 1 := h2A
      rw [Set.indicator_of_notMem hp_not, show u' p.1 - u' p.2 = -1 by linarith,
        braidesIntegrand_neg_one]
    · have h1 : u' p.1 = z := h1B
      have h2 : u' p.2 = z := h2B
      rw [Set.indicator_of_mem (Or.inr ⟨h1B, h2B⟩), show u' p.1 - u' p.2 = 0 by linarith,
        braidesIntegrand_zero]
  have hAA_meas : MeasurableSet (A ×ˢ A) := hA_meas.prod hA_meas
  have hBB_meas : MeasurableSet (B ×ˢ B) := hB_meas.prod hB_meas
  have hprod_disj : Disjoint (A ×ˢ A) (B ×ˢ B) :=
    Set.disjoint_left.mpr fun _ hpA hpB ↦ Set.disjoint_left.mp hAB_disj hpA.1 hpB.1
  have hlin : ∫⁻ p : ℝ × ℝ, braidesIntegrand (u' p.1 - u' p.2)
      ∂(unitLebesgue.prod unitLebesgue) =
      unitLebesgue A * unitLebesgue A + unitLebesgue B * unitLebesgue B := by
    rw [lintegral_congr_ae hE_ind, lintegral_indicator (hAA_meas.union hBB_meas),
      setLIntegral_one, measure_union hprod_disj hBB_meas, Measure.prod_prod, Measure.prod_prod]
  rw [braidesEnergy_eq_doubleIntegral, doubleIntegral_congr_fun_ae _ hu', hlin]
  have hA_ne_top : unitLebesgue A ≠ ⊤ := measure_ne_top unitLebesgue A
  have hB_ne_top : unitLebesgue B ≠ ⊤ := measure_ne_top unitLebesgue B
  have hmul_ne_top : unitLebesgue A * unitLebesgue A ≠ ⊤ := ENNReal.mul_ne_top hA_ne_top hA_ne_top
  have hmulB_ne_top : unitLebesgue B * unitLebesgue B ≠ ⊤ := ENNReal.mul_ne_top hB_ne_top hB_ne_top
  have hreal_sum :
      (unitLebesgue A * unitLebesgue A + unitLebesgue B * unitLebesgue B).toReal =
        (∫ x, u x ∂unitLebesgue - z) ^ 2 + (∫ x, u x ∂unitLebesgue - z - 1) ^ 2 := by
    rw [ENNReal.toReal_add hmul_ne_top hmulB_ne_top, ENNReal.toReal_mul, ENNReal.toReal_mul]
    change t * t + unitLebesgue.real B * unitLebesgue.real B = _
    rw [hB_real, ht_eq]
    ring
  rw [← EReal.coe_ennreal_toReal (ENNReal.add_ne_top.mpr ⟨hmul_ne_top, hmulB_ne_top⟩), hreal_sum]

/-- When `u x ∈ {z, z + 1}` almost everywhere, `braidesEnergy u` equals
`1 - 2 * (unitLebesgue.prod unitLebesgue).real ({x | u x = z} ×ˢ {y | u y = z + 1})`, so
minimizing `braidesEnergy` maximizes the measure of `{(x, y) | u x = z ∧ u y = z + 1}`. -/
theorem braidesEnergy_eq_one_sub_two_mul_cross_measure {u : Lp ℝ 1 unitLebesgue} {z : ℝ}
    (hu : ∀ᵐ x ∂unitLebesgue, u x = z ∨ u x = z + 1) :
    braidesEnergy u =
      ((1 - 2 * (unitLebesgue.prod unitLebesgue).real
        ({x | u x = z} ×ˢ {y | u y = z + 1}) : ℝ) : EReal) := by
  let u' : ℝ → ℝ := (Lp.aestronglyMeasurable u).mk u
  have hu' : ⇑u =ᵐ[unitLebesgue] u' := (Lp.aestronglyMeasurable u).ae_eq_mk
  have hu'_meas : Measurable u' := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable
  let A : Set ℝ := {x | u' x = z + 1}
  let B : Set ℝ := {x | u' x = z}
  have hA_meas : MeasurableSet A := hu'_meas (measurableSet_singleton (z + 1))
  have hB_meas : MeasurableSet B := hu'_meas (measurableSet_singleton z)
  have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun x hxA hxB ↦ by
    have h1 : u' x = z + 1 := hxA
    have h2 : u' x = z := hxB
    linarith
  have hAB_ae : A ∪ B =ᵐ[unitLebesgue] Set.univ := by
    filter_upwards [hu, hu'] with x hx hux
    rw [hux] at hx
    simp [A, B, hx.symm]
  have hA_eq : unitLebesgue.real {x | u x = z + 1} = unitLebesgue.real A :=
    measureReal_congr (hu'.mono fun x hux ↦ by simp [A, hux])
  have hB_eq : unitLebesgue.real {x | u x = z} = unitLebesgue.real B :=
    measureReal_congr (hu'.mono fun x hux ↦ by simp [B, hux])
  have hsum : unitLebesgue.real A + unitLebesgue.real B = 1 := by
    rw [← measureReal_union hAB_disj hB_meas, measureReal_congr hAB_ae, probReal_univ]
  obtain ⟨ht_eq, hE_eq⟩ := braidesEnergy_eq_of_ae_mem_pair hu
  have hprod : (unitLebesgue.prod unitLebesgue).real ({x | u x = z} ×ˢ {y | u y = z + 1}) =
      unitLebesgue.real B * unitLebesgue.real A := by
    simp only [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
    rw [← measureReal_def, ← measureReal_def, hB_eq, hA_eq, measureReal_def, measureReal_def]
  rw [hE_eq, hprod]
  have htA : unitLebesgue.real A = ∫ x, u x ∂unitLebesgue - z := hA_eq.symm.trans ht_eq
  have htB : unitLebesgue.real B = 1 - (∫ x, u x ∂unitLebesgue - z) := by linarith
  rw [htA, htB]
  congr 1
  ring

/-! ### Admissibility constraint and characterization formula -/

/-- The admissible parameter constraint `z ≤ essInf u` and `essSup u ≤ z + 1` in `EReal`. -/
def braidesConstraint (u : Lp ℝ 1 unitLebesgue) (z : ℝ) : Prop :=
  (z : EReal) ≤ essInfEReal u ∧ essSupEReal u ≤ ((z + 1 : ℝ) : EReal)

/-- Definitional unfolding of `braidesConstraint`. -/
theorem braidesConstraint_def (u : Lp ℝ 1 unitLebesgue) (z : ℝ) :
    braidesConstraint u z =
      ((z : EReal) ≤ essInfEReal u ∧ essSupEReal u ≤ ((z + 1 : ℝ) : EReal)) := by rfl

/-- Characterization of `braidesConstraint` in terms of `essInfEReal` and `essSupEReal`. -/
@[simp, grind =]
theorem braidesConstraint_iff {u : Lp ℝ 1 unitLebesgue} {z : ℝ} :
    braidesConstraint u z ↔
      (z : EReal) ≤ essInfEReal u ∧ essSupEReal u ≤ ((z + 1 : ℝ) : EReal) := by
  rfl

/-- `braidesConstraint u z` holds iff `u x ∈ [z, z + 1]` almost everywhere on `(0, 1)`. -/
theorem braidesConstraint_iff_ae_mem_Icc {u : Lp ℝ 1 unitLebesgue} {z : ℝ} :
    braidesConstraint u z ↔ ∀ᵐ x ∂unitLebesgue, u x ∈ Set.Icc z (z + 1) := by
  constructor
  · rintro ⟨h1, h2⟩
    filter_upwards [ae_essInfEReal_le u, ae_le_essSupEReal u] with x hx1 hx2
    exact ⟨EReal.coe_le_coe_iff.mp (h1.trans hx1), EReal.coe_le_coe_iff.mp (hx2.trans h2)⟩
  · intro h
    exact ⟨le_essInfEReal_of_ae_le (h.mono fun _ hx ↦ EReal.coe_le_coe_iff.mpr hx.1),
      essSupEReal_le_of_ae_le (h.mono fun _ hx ↦ EReal.coe_le_coe_iff.mpr hx.2)⟩

/-- The constraint set `{z : ℝ | braidesConstraint u z}` is nonempty iff
`essSupEReal u - essInfEReal u ≤ 1`. -/
theorem nonempty_braidesConstraint_iff {u : Lp ℝ 1 unitLebesgue} :
    {z : ℝ | braidesConstraint u z}.Nonempty ↔ essSupEReal u - essInfEReal u ≤ 1 := by
  simp only [Set.Nonempty, Set.mem_ofPred_eq, braidesConstraint_iff]
  simpa only [EReal.coe_one] using (essSupEReal_sub_essInfEReal_le_iff (u := u) (r := 1)).symm

/-- For every `u ∈ L¹(0, 1)`, the constraint set `{z : ℝ | braidesConstraint u z}` is compact. -/
theorem isCompact_braidesConstraint (u : Lp ℝ 1 unitLebesgue) :
    IsCompact {z : ℝ | braidesConstraint u z} := by
  by_cases hosc : essSupEReal u - essInfEReal u ≤ 1
  · obtain ⟨a₀, ha₀_le, hb₀_le⟩ := nonempty_braidesConstraint_iff.mpr hosc
    have hinf_ne_bot : essInfEReal u ≠ ⊥ := ((EReal.bot_lt_coe a₀).trans_le ha₀_le).ne'
    have hsup_ne_top : essSupEReal u ≠ ⊤ := (hb₀_le.trans_lt (EReal.coe_lt_top _)).ne
    let a : ℝ := (essInfEReal u).toReal
    let b : ℝ := (essSupEReal u).toReal
    have ha : (a : EReal) = essInfEReal u := EReal.coe_toReal (essInfEReal_lt_top u).ne hinf_ne_bot
    have hb : (b : EReal) = essSupEReal u := EReal.coe_toReal hsup_ne_top (bot_lt_essSupEReal u).ne'
    have heq : {z : ℝ | braidesConstraint u z} = Set.Icc (b - 1) a := by
      ext z
      simp only [Set.mem_ofPred_eq, braidesConstraint_iff, ← ha, ← hb, EReal.coe_le_coe_iff,
        Set.mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith⟩⟩
    rw [heq]
    exact isCompact_Icc
  · have hempty : {z : ℝ | braidesConstraint u z} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦
        hosc (nonempty_braidesConstraint_iff.mp ⟨z, hz⟩)
    rw [hempty]
    exact isCompact_empty

/-- The explicit characterization formula for the weak-$L^1$ lower-semicontinuous envelope of
`braidesEnergy`. -/
def braidesCharacFormula (u : Lp ℝ 1 unitLebesgue) : EReal :=
  sInf ((fun z : ℝ ↦
    (((∫ x, u x ∂unitLebesgue - z) ^ 2 +
      (∫ x, u x ∂unitLebesgue - z - 1) ^ 2 : ℝ) : EReal)) ''
    {z : ℝ | braidesConstraint u z})

/-- Definitional unfolding of `braidesCharacFormula`. -/
theorem braidesCharacFormula_def (u : Lp ℝ 1 unitLebesgue) :
    braidesCharacFormula u =
      sInf ((fun z : ℝ ↦
        (((∫ x, u x ∂unitLebesgue - z) ^ 2 +
          (∫ x, u x ∂unitLebesgue - z - 1) ^ 2 : ℝ) : EReal)) ''
        {z : ℝ | braidesConstraint u z}) := by
  rfl

/-- Outside the essential oscillation bound `essSupEReal u - essInfEReal u ≤ 1`,
`braidesCharacFormula u = ⊤`. -/
theorem braidesCharacFormula_eq_top_of_not_essOsc {u : Lp ℝ 1 unitLebesgue}
    (hu : ¬ essSupEReal u - essInfEReal u ≤ 1) : braidesCharacFormula u = ⊤ := by
  have hempty : {z : ℝ | braidesConstraint u z} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ hu (nonempty_braidesConstraint_iff.mp ⟨z, hz⟩)
  rw [braidesCharacFormula_def, hempty, Set.image_empty, sInf_empty]

/-- Every admissible `z` satisfying `braidesConstraint u z` gives an upper bound on
`braidesCharacFormula u`. -/
theorem braidesCharacFormula_le_of_braidesConstraint {u : Lp ℝ 1 unitLebesgue} {z : ℝ}
    (hz : braidesConstraint u z) :
    braidesCharacFormula u ≤
      (((∫ x, u x ∂unitLebesgue - z) ^ 2 +
        (∫ x, u x ∂unitLebesgue - z - 1) ^ 2 : ℝ) : EReal) :=
  sInf_le ⟨z, hz, rfl⟩

/-- Whenever `essSupEReal u - essInfEReal u ≤ 1`, the infimum in `braidesCharacFormula u` is
attained at some admissible parameter `z`. -/
theorem exists_isMinOn_braidesCharacFormula {u : Lp ℝ 1 unitLebesgue}
    (hu : essSupEReal u - essInfEReal u ≤ 1) :
    ∃ z : ℝ, braidesConstraint u z ∧
      IsMinOn (fun w : ℝ ↦ (∫ x, u x ∂unitLebesgue - w) ^ 2 +
        (∫ x, u x ∂unitLebesgue - w - 1) ^ 2) {w | braidesConstraint u w} z ∧
      braidesCharacFormula u =
        (((∫ x, u x ∂unitLebesgue - z) ^ 2 +
          (∫ x, u x ∂unitLebesgue - z - 1) ^ 2 : ℝ) : EReal) := by
  let φ : ℝ → ℝ := fun w ↦
    (∫ x, u x ∂unitLebesgue - w) ^ 2 + (∫ x, u x ∂unitLebesgue - w - 1) ^ 2
  have hcont : ContinuousOn φ {w | braidesConstraint u w} := Continuous.continuousOn (by fun_prop)
  obtain ⟨z, hz, hmin⟩ :=
    (isCompact_braidesConstraint u).exists_isMinOn (nonempty_braidesConstraint_iff.mpr hu) hcont
  refine ⟨z, hz, hmin, le_antisymm (braidesCharacFormula_le_of_braidesConstraint hz) ?_⟩
  refine le_sInf ?_
  rintro r ⟨w, hw, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (hmin hw)

/-! ### Sequential and topological weak-$L^1$ lower bounds -/

private lemma ae_le_of_tendsto_toWeakSpace_of_ae_le {u : Lp ℝ 1 unitLebesgue}
    {v : ℕ → Lp ℝ 1 unitLebesgue}
    (hv : Tendsto (fun j ↦ toWeakSpace ℝ (Lp ℝ 1 unitLebesgue) (v j))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 1 unitLebesgue) u)))
    {a : ℕ → ℝ} {a₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀))
    (hle : ∀ j, ∀ᵐ x ∂unitLebesgue, a j ≤ v j x) :
    ∀ᵐ x ∂unitLebesgue, a₀ ≤ u x := by
  let u' : ℝ → ℝ := (Lp.aestronglyMeasurable u).mk u
  have hu' : ⇑u =ᵐ[unitLebesgue] u' := (Lp.aestronglyMeasurable u).ae_eq_mk
  have hu'_meas : Measurable u' := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable
  have hstep : ∀ n : ℕ, ∀ᵐ x ∂unitLebesgue, a₀ - 1 / ((n : ℝ) + 1) ≤ u' x := by
    intro n
    let ε : ℝ := 1 / ((n : ℝ) + 1)
    let E : Set ℝ := {x | u' x < a₀ - ε}
    have hE_meas : MeasurableSet E := hu'_meas measurableSet_Iio
    let φ : StrongDual ℝ (Lp ℝ 1 unitLebesgue) := Lp.toDual ℝ unitLebesgue ∞ 1
      (indicatorConstLp ∞ hE_meas (measure_ne_top _ _) (1 : ℝ))
    have hφ_eval (w : Lp ℝ 1 unitLebesgue) : φ w = ∫ x in E, w x ∂unitLebesgue := by
      simp only [φ, Lp.toDual_apply]
      have hmul : (fun x ↦ (indicatorConstLp ∞ hE_meas (measure_ne_top unitLebesgue E)
          (1 : ℝ) : ℝ → ℝ) x * w x) =ᵐ[unitLebesgue] E.indicator (fun x ↦ w x) := by
        filter_upwards [indicatorConstLp_coeFn (p := ∞) (μ := unitLebesgue)
          (hs := hE_meas) (hμs := measure_ne_top _ _) (c := (1 : ℝ))] with x hx
        rw [hx]
        by_cases hxE : x ∈ E <;> simp [hxE]
      rw [integral_congr_ae hmul, integral_indicator hE_meas]
    have hlim_E : Tendsto (fun j ↦ ∫ x in E, v j x ∂unitLebesgue) atTop
        (𝓝 (∫ x in E, u x ∂unitLebesgue)) := by
      simpa only [hφ_eval] using TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hv φ
    have hev_a : ∀ᶠ j in atTop, a₀ - ε ≤ a j :=
      ha.eventually (le_mem_nhds (sub_lt_self a₀ (by positivity)))
    have hlower : (a₀ - ε) * unitLebesgue.real E ≤ ∫ x in E, u' x ∂unitLebesgue := by
      rw [← integral_congr_ae (ae_restrict_of_ae hu')]
      refine ge_of_tendsto hlim_E (hev_a.mono fun j hj ↦ ?_)
      calc
        (a₀ - ε) * unitLebesgue.real E = ∫ _ in E, (a₀ - ε) ∂unitLebesgue := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in E, v j x ∂unitLebesgue := by
          refine setIntegral_mono_ae_restrict integrableOn_const
            (L1.integrable_coeFn (v j)).integrableOn ?_
          exact (ae_restrict_of_ae (hle j)).mono fun x hx ↦ hj.trans hx
    have hdiff_nn : ∀ᵐ x ∂unitLebesgue.restrict E, 0 ≤ (a₀ - ε) - u' x :=
      (ae_restrict_mem hE_meas).mono fun x hx ↦ sub_nonneg.mpr (le_of_lt hx)
    have hint_u' : IntegrableOn u' E unitLebesgue :=
      ((L1.integrable_coeFn u).congr hu').integrableOn
    have hint_diff : IntegrableOn (fun x ↦ (a₀ - ε) - u' x) E unitLebesgue :=
      IntegrableOn.sub integrableOn_const hint_u'
    have hdiff_zero : ∫ x in E, ((a₀ - ε) - u' x) ∂unitLebesgue = 0 := by
      refine le_antisymm ?_ (integral_nonneg_of_ae hdiff_nn)
      rw [integral_sub integrableOn_const hint_u', setIntegral_const, smul_eq_mul]
      linarith
    have hE_null : unitLebesgue E = 0 := by
      have hbot : ∀ᵐ x ∂unitLebesgue.restrict E, False := by
        filter_upwards [ae_restrict_mem hE_meas,
          (integral_eq_zero_iff_of_nonneg_ae hdiff_nn hint_diff).mp hdiff_zero] with x hx hzx
        rw [Pi.zero_apply] at hzx
        have hlt : u' x < a₀ - ε := hx
        linarith
      rw [ae_iff] at hbot
      simpa [Measure.restrict_apply_univ] using hbot
    rw [ae_iff]
    simpa only [not_le, E] using hE_null
  filter_upwards [hu', ae_all_iff.mpr hstep] with x hux hx
  rw [hux]
  have hlim_sub : Tendsto (fun n : ℕ ↦ a₀ - 1 / ((n : ℝ) + 1)) atTop (𝓝 a₀) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact le_of_tendsto hlim_sub (Eventually.of_forall hx)

private lemma exists_subseq_braidesConstraint_of_tendsto_weak {u : Lp ℝ 1 unitLebesgue}
    {v : ℕ → Lp ℝ 1 unitLebesgue}
    (hv : Tendsto (fun j ↦ toWeakSpace ℝ (Lp ℝ 1 unitLebesgue) (v j))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 1 unitLebesgue) u)))
    {zj : ℕ → ℝ} (hzj : ∀ j, braidesConstraint (v j) (zj j)) :
    ∃ (z : ℝ) (ψ : ℕ → ℕ), StrictMono ψ ∧
      Tendsto (fun k ↦ zj (ψ k)) atTop (𝓝 z) ∧ braidesConstraint u z := by
  have hint_lim : Tendsto (fun j ↦ ∫ x, v j x ∂unitLebesgue) atTop
      (𝓝 (∫ x, u x ∂unitLebesgue)) := tendsto_integral_of_tendsto_toWeakSpace hv
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hint_lim.eventually (Metric.ball_mem_nhds _ one_pos))
  let M : ℝ := max (|∫ x, u x ∂unitLebesgue| + 2)
    ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ fun j ↦ |zj j|)
  have hM : ∀ j, |zj j| ≤ M := fun j ↦ by
    by_cases hjN : j < N + 1
    · exact (Finset.le_sup' (fun k ↦ |zj k|) (Finset.mem_range.mpr hjN)).trans (le_max_right _ _)
    · have hdist : |∫ x, v j x ∂unitLebesgue - ∫ x, u x ∂unitLebesgue| < 1 := by
        simpa [Real.dist_eq] using hN j ((Nat.le_succ N).trans (Nat.le_of_not_lt hjN))
      have hae := braidesConstraint_iff_ae_mem_Icc.mp (hzj j)
      have hlo : zj j ≤ ∫ x, v j x ∂unitLebesgue := by
        calc
          zj j = ∫ _ : ℝ, zj j ∂unitLebesgue := by
            rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
          _ ≤ ∫ x, v j x ∂unitLebesgue :=
            integral_mono_ae (integrable_const _) (L1.integrable_coeFn _)
              (hae.mono fun _ hx ↦ hx.1)
      have hhi : ∫ x, v j x ∂unitLebesgue ≤ zj j + 1 := by
        calc
          ∫ x, v j x ∂unitLebesgue ≤ ∫ _ : ℝ, (zj j + 1) ∂unitLebesgue :=
            integral_mono_ae (L1.integrable_coeFn _) (integrable_const _)
              (hae.mono fun _ hx ↦ hx.2)
          _ = zj j + 1 := by
            rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
      have habs : |zj j| ≤ |∫ x, u x ∂unitLebesgue| + 2 :=
        abs_le.mpr ⟨by linarith [(abs_lt.mp hdist).1, abs_le.mp (le_refl |∫ x, u x ∂unitLebesgue|)],
          by linarith [(abs_lt.mp hdist).2, abs_le.mp (le_refl |∫ x, u x ∂unitLebesgue|)]⟩
      exact habs.trans (le_max_left _ _)
  obtain ⟨z, -, ψ, hψ_mono, hz_lim⟩ :=
    (isCompact_Icc (a := -M) (b := M)).tendsto_subseq (fun j ↦ abs_le.mp (hM j))
  have hcon_u : braidesConstraint u z := by
    rw [braidesConstraint_iff_ae_mem_Icc]
    have hlow : ∀ᵐ x ∂unitLebesgue, z ≤ u x :=
      ae_le_of_tendsto_toWeakSpace_of_ae_le (hv.comp hψ_mono.tendsto_atTop) hz_lim
        fun k ↦ (braidesConstraint_iff_ae_mem_Icc.mp (hzj (ψ k))).mono fun _ hx ↦ hx.1
    have hup : ∀ᵐ x ∂unitLebesgue, -(z + 1) ≤ (-u) x := by
      have hweak_neg : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 1 unitLebesgue) (-v (ψ k)))
          atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 1 unitLebesgue) (-u))) := by
        rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hv ⊢
        intro φ
        simpa only [map_neg, Function.comp_def] using ((hv φ).comp hψ_mono.tendsto_atTop).neg
      refine ae_le_of_tendsto_toWeakSpace_of_ae_le hweak_neg (hz_lim.add_const 1).neg
        fun k ↦ ?_
      filter_upwards [Lp.coeFn_neg (v (ψ k)),
        braidesConstraint_iff_ae_mem_Icc.mp (hzj (ψ k))] with x hneg hx
      rw [hneg, Pi.neg_apply]
      dsimp only [Function.comp_apply]
      linarith [hx.2]
    filter_upwards [hlow, hup, Lp.coeFn_neg u] with x hx1 hx2 hneg
    rw [hneg, Pi.neg_apply] at hx2
    exact ⟨hx1, by linarith⟩
  exact ⟨z, ψ, hψ_mono, hz_lim, hcon_u⟩

private lemma exists_subseq_tendsto_liminf_real {a : ℕ → EReal}
    (hnn : ∀ j, 0 ≤ a j) (hlim : Filter.liminf a Filter.atTop < ⊤) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ k, a (φ k) < ⊤) ∧
      Tendsto (fun k ↦ a (φ k)) atTop (𝓝 (Filter.liminf a Filter.atTop)) := by
  have hge0 : 0 ≤ Filter.liminf a Filter.atTop := by
    rw [← liminf_const (f := (atTop : Filter ℕ)) (0 : EReal)]
    exact liminf_le_liminf (Eventually.of_forall hnn)
  have hne_bot : Filter.liminf a Filter.atTop ≠ ⊥ := ((EReal.bot_lt_coe 0).trans_le hge0).ne'
  let L : ℝ := (Filter.liminf a Filter.atTop).toReal
  have hL : (L : EReal) = Filter.liminf a Filter.atTop := EReal.coe_toReal hlim.ne hne_bot
  have hfreq : ∀ k : ℕ, ∃ᶠ n in atTop,
      ((L - 1 / ((k : ℝ) + 1) : ℝ) : EReal) < a n ∧
        a n < ((L + 1 / ((k : ℝ) + 1) : ℝ) : EReal) := fun k ↦ by
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hlow : ((L - 1 / ((k : ℝ) + 1) : ℝ) : EReal) < Filter.liminf a Filter.atTop := by
      rw [← hL, EReal.coe_lt_coe_iff]; linarith
    have hhi : Filter.liminf a Filter.atTop < ((L + 1 / ((k : ℝ) + 1) : ℝ) : EReal) := by
      rw [← hL, EReal.coe_lt_coe_iff]; linarith
    exact ((frequently_lt_of_liminf_lt (by isBoundedDefault) hhi).and_eventually
      (eventually_lt_of_lt_liminf hlow)).mono fun _ h ↦ ⟨h.2, h.1⟩
  obtain ⟨φ, hφ_mono, hφ_in⟩ := extraction_forall_of_frequently hfreq
  refine ⟨φ, hφ_mono, fun k ↦ (hφ_in k).2.trans (EReal.coe_lt_top _), ?_⟩
  rw [← hL]
  refine tendsto_order.mpr ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · induction c with
    | bot => exact Eventually.of_forall fun k ↦ (EReal.bot_lt_coe 0).trans_le (hnn (φ k))
    | top => exact False.elim ((EReal.coe_lt_top L).not_ge hc.le)
    | coe r =>
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hc))
      filter_upwards [eventually_ge_atTop K] with k hk
      have hdiv : 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      exact (EReal.coe_lt_coe_iff.mpr (by linarith)).trans (hφ_in k).1
  · induction c with
    | bot => exact False.elim ((EReal.bot_lt_coe L).not_ge hc.le)
    | top => exact Eventually.of_forall fun k ↦ (hφ_in k).2.trans (EReal.coe_lt_top _)
    | coe r =>
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hc))
      filter_upwards [eventually_ge_atTop K] with k hk
      have hdiv : 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      exact (hφ_in k).2.trans (EReal.coe_lt_coe_iff.mpr (by linarith))

/-- Sequential weak-$L^1$ lower-bound extraction: if `v j ⇀ u` in `L¹(0, 1)`
with finite `liminf F(v j) < ⊤`, then there exist `z : ℝ` satisfying `braidesConstraint u z` and a
subsequence along which `braidesEnergy (v (φ k))` converges to the formula value at `z`, which
equals `liminf F(v j)`. -/
theorem exists_braidesConstraint_and_tendsto_of_weak_liminf_lt_top
    {u : Lp ℝ 1 unitLebesgue} {v : ℕ → Lp ℝ 1 unitLebesgue}
    (hv : Tendsto (fun j ↦ toWeakSpace ℝ (Lp ℝ 1 unitLebesgue) (v j))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 1 unitLebesgue) u)))
    (hlim : Filter.liminf (fun j ↦ braidesEnergy (v j)) Filter.atTop < ⊤) :
    ∃ (z : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ braidesConstraint u z ∧
      Tendsto (fun k ↦ braidesEnergy (v (φ k))) atTop
        (𝓝 (((∫ x, u x ∂unitLebesgue - z) ^ 2 +
          (∫ x, u x ∂unitLebesgue - z - 1) ^ 2 : ℝ) : EReal)) ∧
      Filter.liminf (fun j ↦ braidesEnergy (v j)) Filter.atTop =
        (((∫ x, u x ∂unitLebesgue - z) ^ 2 +
          (∫ x, u x ∂unitLebesgue - z - 1) ^ 2 : ℝ) : EReal) := by
  obtain ⟨φ₀, hφ₀_mono, hφ₀_lt, hφ₀_lim⟩ :=
    exists_subseq_tendsto_liminf_real (fun j ↦ braidesEnergy_nonneg (v j)) hlim
  have hv₀ : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 1 unitLebesgue) (v (φ₀ k)))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 1 unitLebesgue) u)) := hv.comp hφ₀_mono.tendsto_atTop
  choose zk hzk using fun k ↦ exists_ae_mem_pair_of_braidesEnergy_lt_top (hφ₀_lt k)
  have hcon₀ (k : ℕ) : braidesConstraint (v (φ₀ k)) (zk k) :=
    braidesConstraint_iff_ae_mem_Icc.mpr ((hzk k).mono fun _ hx ↦ by
      rcases hx with h | h <;> simp [h])
  obtain ⟨z, ψ, hψ_mono, hz_lim, hcon_u⟩ :=
    exists_subseq_braidesConstraint_of_tendsto_weak hv₀ hcon₀
  let φ : ℕ → ℕ := φ₀ ∘ ψ
  have hφ_mono : StrictMono φ := hφ₀_mono.comp hψ_mono
  have hint_lim : Tendsto (fun k ↦ ∫ x, v (φ k) x ∂unitLebesgue) atTop
      (𝓝 (∫ x, u x ∂unitLebesgue)) :=
    tendsto_integral_of_tendsto_toWeakSpace (hv.comp hφ_mono.tendsto_atTop)
  have hval_lim : Tendsto (fun k ↦ braidesEnergy (v (φ k))) atTop
      (𝓝 (((∫ x, u x ∂unitLebesgue - z) ^ 2 +
        (∫ x, u x ∂unitLebesgue - z - 1) ^ 2 : ℝ) : EReal)) := by
    have heq (k : ℕ) : braidesEnergy (v (φ k)) =
        (((∫ x, v (φ k) x ∂unitLebesgue - zk (ψ k)) ^ 2 +
          (∫ x, v (φ k) x ∂unitLebesgue - zk (ψ k) - 1) ^ 2 : ℝ) : EReal) :=
      (braidesEnergy_eq_of_ae_mem_pair (hzk (ψ k))).2
    simp_rw [heq]
    refine (continuous_coe_real_ereal.tendsto _).comp ?_
    exact ((hint_lim.sub hz_lim).pow 2).add (((hint_lim.sub hz_lim).sub_const 1).pow 2)
  have hlim_eq : Filter.liminf (fun j ↦ braidesEnergy (v j)) Filter.atTop =
      (((∫ x, u x ∂unitLebesgue - z) ^ 2 +
        (∫ x, u x ∂unitLebesgue - z - 1) ^ 2 : ℝ) : EReal) :=
    tendsto_nhds_unique (hφ₀_lim.comp hψ_mono.tendsto_atTop) hval_lim
  exact ⟨z, φ, hφ_mono, hcon_u, hval_lim, hlim_eq⟩

/-- Sequential weak-$L^1$ lower bound: `braidesCharacFormula u ≤ liminf F(v j)` whenever
`v j ⇀ u` weakly in `L¹(0, 1)`. -/
theorem braidesCharacFormula_le_liminf_of_tendsto_weak {u : Lp ℝ 1 unitLebesgue}
    {v : ℕ → Lp ℝ 1 unitLebesgue}
    (hv : Tendsto (fun j ↦ toWeakSpace ℝ (Lp ℝ 1 unitLebesgue) (v j))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 1 unitLebesgue) u))) :
    braidesCharacFormula u ≤ Filter.liminf (fun j ↦ braidesEnergy (v j)) Filter.atTop := by
  by_cases hlim : Filter.liminf (fun j ↦ braidesEnergy (v j)) Filter.atTop < ⊤
  · obtain ⟨z, -, -, hz, -, heq⟩ :=
      exists_braidesConstraint_and_tendsto_of_weak_liminf_lt_top hv hlim
    rw [heq]
    exact braidesCharacFormula_le_of_braidesConstraint hz
  · have htop : Filter.liminf (fun j ↦ braidesEnergy (v j)) Filter.atTop = ⊤ :=
      top_le_iff.mp (not_lt.mp hlim)
    rw [htop]
    exact le_top

/-- Direct pointwise bound `braidesCharacFormula u ≤ braidesEnergy u`. -/
theorem braidesCharacFormula_le_braidesEnergy (u : Lp ℝ 1 unitLebesgue) :
    braidesCharacFormula u ≤ braidesEnergy u := by
  by_cases hu : braidesEnergy u < ⊤
  · obtain ⟨z, hz⟩ := exists_ae_mem_pair_of_braidesEnergy_lt_top hu
    have hcon : braidesConstraint u z :=
      braidesConstraint_iff_ae_mem_Icc.mpr (hz.mono fun _ hx ↦ by
        rcases hx with h | h <;> simp [h])
    rw [(braidesEnergy_eq_of_ae_mem_pair hz).2]
    exact braidesCharacFormula_le_of_braidesConstraint hcon
  · have htop : braidesEnergy u = ⊤ := top_le_iff.mp (not_lt.mp hu)
    rw [htop]
    exact le_top

/-- The real epigraph `{(u, r) | braidesCharacFormula u ≤ r}` is convex. -/
theorem convex_epigraph_braidesCharacFormula :
    Convex ℝ {p : Lp ℝ 1 unitLebesgue × ℝ | braidesCharacFormula p.1 ≤ (p.2 : EReal)} := by
  rintro ⟨u₁, r₁⟩ hu₁ ⟨u₂, r₂⟩ hu₂ a b ha hb hab
  dsimp only [Set.mem_ofPred_eq] at hu₁ hu₂
  have h1_lt : braidesCharacFormula u₁ < ⊤ := hu₁.trans_lt (EReal.coe_lt_top r₁)
  have h2_lt : braidesCharacFormula u₂ < ⊤ := hu₂.trans_lt (EReal.coe_lt_top r₂)
  have hosc₁ : essSupEReal u₁ - essInfEReal u₁ ≤ 1 := by
    by_contra hnot
    rw [braidesCharacFormula_eq_top_of_not_essOsc hnot] at h1_lt
    exact lt_irrefl (⊤ : EReal) h1_lt
  have hosc₂ : essSupEReal u₂ - essInfEReal u₂ ≤ 1 := by
    by_contra hnot
    rw [braidesCharacFormula_eq_top_of_not_essOsc hnot] at h2_lt
    exact lt_irrefl (⊤ : EReal) h2_lt
  obtain ⟨z₁, hz₁, -, heq₁⟩ := exists_isMinOn_braidesCharacFormula hosc₁
  obtain ⟨z₂, hz₂, -, heq₂⟩ := exists_isMinOn_braidesCharacFormula hosc₂
  have hz_comb : braidesConstraint (a • u₁ + b • u₂) (a * z₁ + b * z₂) := by
    rw [braidesConstraint_iff_ae_mem_Icc] at hz₁ hz₂ ⊢
    filter_upwards [Lp.coeFn_add (a • u₁) (b • u₂), Lp.coeFn_smul a u₁,
      Lp.coeFn_smul b u₂, hz₁, hz₂] with x hadd hsm1 hsm2 hx1 hx2
    rw [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact ⟨by nlinarith [hx1.1, hx2.1], by nlinarith [hx1.2, hx2.2]⟩
  have hint_comb : ∫ x, (a • u₁ + b • u₂) x ∂unitLebesgue =
      a * ∫ x, u₁ x ∂unitLebesgue + b * ∫ x, u₂ x ∂unitLebesgue := by
    have hadd : ∫ x, (a • u₁ + b • u₂) x ∂unitLebesgue =
        ∫ x, ((a • u₁) x + (b • u₂) x) ∂unitLebesgue :=
      integral_congr_ae (Lp.coeFn_add (a • u₁) (b • u₂))
    have hsm1 : ∫ x, (a • u₁) x ∂unitLebesgue = a * ∫ x, u₁ x ∂unitLebesgue := by
      rw [integral_congr_ae ((Lp.coeFn_smul a u₁).mono fun x hx ↦ by
        simpa [Pi.smul_apply] using hx), integral_const_mul]
    have hsm2 : ∫ x, (b • u₂) x ∂unitLebesgue = b * ∫ x, u₂ x ∂unitLebesgue := by
      rw [integral_congr_ae ((Lp.coeFn_smul b u₂).mono fun x hx ↦ by
        simpa [Pi.smul_apply] using hx), integral_const_mul]
    rw [hadd, integral_add (L1.integrable_coeFn _) (L1.integrable_coeFn _), hsm1, hsm2]
  rw [heq₁, EReal.coe_le_coe_iff] at hu₁
  rw [heq₂, EReal.coe_le_coe_iff] at hu₂
  let d₁ : ℝ := ∫ x, u₁ x ∂unitLebesgue - z₁
  let d₂ : ℝ := ∫ x, u₂ x ∂unitLebesgue - z₂
  have hsq1 : (a * d₁ + b * d₂) ^ 2 ≤ a * d₁ ^ 2 + b * d₂ ^ 2 := by
    have hnonneg : 0 ≤ a * b * (d₁ - d₂) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    nlinarith [show a * d₁ ^ 2 + b * d₂ ^ 2 - (a * d₁ + b * d₂) ^ 2 =
      a * b * (d₁ - d₂) ^ 2 + (1 - (a + b)) * (a * d₁ ^ 2 + b * d₂ ^ 2) by ring, hab]
  have hsq2 : (a * (d₁ - 1) + b * (d₂ - 1)) ^ 2 ≤ a * (d₁ - 1) ^ 2 + b * (d₂ - 1) ^ 2 := by
    have hnonneg : 0 ≤ a * b * ((d₁ - 1) - (d₂ - 1)) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    nlinarith [show a * (d₁ - 1) ^ 2 + b * (d₂ - 1) ^ 2 - (a * (d₁ - 1) + b * (d₂ - 1)) ^ 2 =
      a * b * ((d₁ - 1) - (d₂ - 1)) ^ 2 +
        (1 - (a + b)) * (a * (d₁ - 1) ^ 2 + b * (d₂ - 1) ^ 2) by ring, hab]
  have he1 : ∫ x, (a • u₁ + b • u₂) x ∂unitLebesgue - (a * z₁ + b * z₂) = a * d₁ + b * d₂ := by
    rw [hint_comb]
    dsimp only [d₁, d₂]
    ring
  have he2 : ∫ x, (a • u₁ + b • u₂) x ∂unitLebesgue - (a * z₁ + b * z₂) - 1 =
      a * (d₁ - 1) + b * (d₂ - 1) := by
    rw [he1]
    calc
      a * d₁ + b * d₂ - 1 = a * d₁ + b * d₂ - (a + b) := by rw [hab]
      _ = a * (d₁ - 1) + b * (d₂ - 1) := by ring
  have hval : (∫ x, (a • u₁ + b • u₂) x ∂unitLebesgue - (a * z₁ + b * z₂)) ^ 2 +
      (∫ x, (a • u₁ + b • u₂) x ∂unitLebesgue - (a * z₁ + b * z₂) - 1) ^ 2 ≤
      a * r₁ + b * r₂ := by
    rw [he2, he1]
    nlinarith
  exact (braidesCharacFormula_le_of_braidesConstraint hz_comb).trans
    (EReal.coe_le_coe_iff.mpr hval)

/-- `braidesCharacFormula` is norm-lower-semicontinuous on `L¹(0, 1)`. -/
theorem lowerSemicontinuous_braidesCharacFormula :
    LowerSemicontinuous braidesCharacFormula := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  refine isSeqClosed_iff_isClosed.mp fun v u hv hlim ↦ ?_
  induction c with
  | top => exact (le_top : braidesCharacFormula u ≤ ⊤)
  | bot =>
    exfalso
    have h0 : (0 : EReal) ≤ braidesCharacFormula (v 0) := by
      refine le_sInf ?_
      rintro r ⟨z, -, rfl⟩
      exact EReal.coe_nonneg.mpr (by positivity)
    exact (EReal.bot_lt_coe 0).not_ge (h0.trans (hv 0))
  | coe r =>
    have hweak : Tendsto (fun j ↦ toWeakSpace ℝ (Lp ℝ 1 unitLebesgue) (v j))
        atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 1 unitLebesgue) u)) :=
      ((toWeakSpaceCLM ℝ (Lp ℝ 1 unitLebesgue)).continuous.tendsto u).comp hlim
    have hosc (j : ℕ) : essSupEReal (v j) - essInfEReal (v j) ≤ 1 := by
      by_contra hnot
      have hj : braidesCharacFormula (v j) ≤ (r : EReal) := hv j
      rw [braidesCharacFormula_eq_top_of_not_essOsc hnot] at hj
      exact (EReal.coe_lt_top r).not_ge hj
    choose zj hzj_con _ hzj_eq using fun j ↦ exists_isMinOn_braidesCharacFormula (hosc j)
    obtain ⟨z, ψ, hψ_mono, hz_lim, hcon_u⟩ :=
      exists_subseq_braidesConstraint_of_tendsto_weak hweak hzj_con
    have hint_lim : Tendsto (fun k ↦ ∫ x, v (ψ k) x ∂unitLebesgue) atTop
        (𝓝 (∫ x, u x ∂unitLebesgue)) :=
      tendsto_integral_of_tendsto_toWeakSpace (hweak.comp hψ_mono.tendsto_atTop)
    have hval_lim : Tendsto (fun k ↦
        (∫ x, v (ψ k) x ∂unitLebesgue - zj (ψ k)) ^ 2 +
          (∫ x, v (ψ k) x ∂unitLebesgue - zj (ψ k) - 1) ^ 2) atTop
        (𝓝 ((∫ x, u x ∂unitLebesgue - z) ^ 2 + (∫ x, u x ∂unitLebesgue - z - 1) ^ 2)) :=
      ((hint_lim.sub hz_lim).pow 2).add (((hint_lim.sub hz_lim).sub_const 1).pow 2)
    have hval_le : (∫ x, u x ∂unitLebesgue - z) ^ 2 +
        (∫ x, u x ∂unitLebesgue - z - 1) ^ 2 ≤ r := by
      refine le_of_tendsto hval_lim (Eventually.of_forall fun k ↦ ?_)
      have hjk : braidesCharacFormula (v (ψ k)) ≤ (r : EReal) := hv (ψ k)
      rw [hzj_eq (ψ k), EReal.coe_le_coe_iff] at hjk
      exact hjk
    exact (braidesCharacFormula_le_of_braidesConstraint hcon_u).trans
      (EReal.coe_le_coe_iff.mpr hval_le)

/-- `braidesCharacFormula` is lower semicontinuous in the weak topology of `L¹(0, 1)`. -/
theorem lowerSemicontinuous_weakSpace_braidesCharacFormula :
    LowerSemicontinuous (fun w : WeakSpace ℝ (Lp ℝ 1 unitLebesgue) ↦
      braidesCharacFormula ((toWeakSpace ℝ (Lp ℝ 1 unitLebesgue)).symm w)) :=
  (TauCeti.lowerSemicontinuous_iff_weakSpace_of_convex_epigraph
    convex_epigraph_braidesCharacFormula).mp lowerSemicontinuous_braidesCharacFormula

/-- Lower bound `braidesCharacFormula u ≤ weakLscEnvelope braidesEnergy u`. -/
theorem braidesCharacFormula_le_weakLscEnvelope (u : Lp ℝ 1 unitLebesgue) :
    braidesCharacFormula u ≤ weakLscEnvelope braidesEnergy u :=
  le_weakLscEnvelope_of_lowerSemicontinuous lowerSemicontinuous_weakSpace_braidesCharacFormula
    braidesCharacFormula_le_braidesEnergy u

/-- Global lower bound `1 / 2 ≤ braidesCharacFormula u`. -/
theorem half_le_braidesCharacFormula (u : Lp ℝ 1 unitLebesgue) :
    ((1 / 2 : ℝ) : EReal) ≤ braidesCharacFormula u := by
  refine le_sInf ?_
  rintro r ⟨z, -, rfl⟩
  rw [EReal.coe_le_coe_iff]
  nlinarith [sq_nonneg ((∫ x, u x ∂unitLebesgue - z) - 1 / 2)]

/-- Global lower bound `1 / 2 ≤ weakLscEnvelope braidesEnergy u`. -/
theorem half_le_weakLscEnvelope_braidesEnergy (u : Lp ℝ 1 unitLebesgue) :
    ((1 / 2 : ℝ) : EReal) ≤ weakLscEnvelope braidesEnergy u :=
  (half_le_braidesCharacFormula u).trans (braidesCharacFormula_le_weakLscEnvelope u)

end Papers.arxiv_2212_11200

end

end
