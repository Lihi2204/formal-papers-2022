module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Fissler, Hajo Holzmann,
   "Measurability of functionals and of ideal point forecasts", arXiv:2203.08635 (v1),
   https://arxiv.org/abs/2203.08635, DOI: https://doi.org/10.1214/22-EJS2062. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.SpectralRiskMeasure
public import Papers.arxiv_2203_08635.MomentsAndQuantiles
public import Papers.arxiv_2203_08635.RegulatedWeights

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Weighted Quantile Averages, Composed Thresholds, CoVaR/CoES, and Weak Continuity

This module formalizes the remaining examples, technical lemma, and continuity remark in
Section 3 of Tobias Fissler and Hajo Holzmann, *Measurability of functionals and of ideal point
forecasts* (`arXiv:2203.08635v1`, `main.tex`, lines 515–591):

- **Weighted averages of quantiles (Example 3.5, lines 515–524)**:
  regulated nonnegative weight functions `IsRegulatedWeight w`, the extended-real well-defined
  domain `erealWeightedQuantileProbaSet w` and extended-real functional
  `erealWeightedQuantileFunctional w : ProbabilityMeasure ℝ → EReal` alongside its
  finite-integral real restriction `weightedQuantileFunctional w` (bridged to
  `ProbabilityTheory.spectralRiskMeasure`),
  Riemann-sum approximation proofs of trace-Giry measurability
  `measurable_erealWeightedQuantileFunctional` and `measurable_weightedQuantileFunctional`, and
  specializations to upper Expected Shortfall (`erealUpperExpectedShortfallFunctional`,
  `upperExpectedShortfallFunctional`), lower Expected Shortfall
  (`erealLowerExpectedShortfallFunctional`, `lowerExpectedShortfallFunctional`), and Range Value at
  Risk (`rangeVaRFunctional`).
- **Composed threshold evaluations (Lemma 3.6, lines 527–555)**:
  trace-Giry measurability of `F ↦ evalProba (Set.Ioi (T F)) F.1`,
  `F ↦ evalProba (Set.Iio (T F)) F.1`, and `F ↦ evalProba {T F} F.1` for measurable
  `T : ↥S → ℝ`.
- **Conditional Value at Risk and Expected Shortfall (Example 3.7, lines 559–577)**:
  marginal projections, the Fissler–Hoga discontinuity-corrected conditioning map
  `covarCondDist β : ProbabilityMeasure (ℝ × ℝ) → ProbabilityMeasure ℝ`, its trace-Giry
  measurability `measurable_covarCondDist`, and measurability of `coVaRFunctional`,
  `coESFunctional`, and `erealCoESFunctional`.
- **Continuity remark (Remark 3.8, lines 579–591)**:
  trace-Giry measurability of weakly continuous functionals (`measurable_of_continuous_weakBorel`)
  and characterization of weak continuity of interior quantiles (`quantile_weakContinuousAt_iff`).

## Source correspondence

Source file: `main.tex` (`arXiv:2203.08635v1`, Section 3,
lines 515–591):
- Example 3.5 (lines 515–524): `IsRegulatedWeight`,
  `erealWeightedQuantileProbaSet`, `erealWeightedQuantileFunctional`,
  `measurable_erealWeightedQuantileFunctional`, `weightedQuantileProbaSet`,
  `weightedQuantileFunctional`, `measurable_weightedQuantileFunctional`,
  `erealUpperExpectedShortfallFunctional`, `upperExpectedShortfallFunctional`,
  `erealLowerExpectedShortfallFunctional`, `lowerExpectedShortfallFunctional`,
  `rangeVaRFunctional`.
- Lemma 3.6 (lines 527–555): `measurable_evalProba_Ioi_of_measurable`,
  `measurable_evalProba_Iio_of_measurable`, `measurable_evalProba_singleton_of_measurable`.
- Example 3.7 (lines 559–577): `fstMarginalProba`, `covarCondDist`,
  `evalProba_covarCondDist`, `measurable_covarCondDist`, `coVaRFunctional`, `coESFunctional`,
  `erealCoESFunctional`.
- Remark 3.8 (lines 579–591): `measurable_of_continuous_weakBorel`,
  `quantile_weakContinuousAt_iff`.
-/

public section

namespace Papers.arxiv_2203_08635

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

/-! ### Section 1: Weighted averages of quantiles (Example 3.5) -/

section WeightedQuantiles

/-- The finite-integral domain of probability measures on `ℝ` for which
`γ ↦ q_γ⁻(P) w(γ)` is Lebesgue integrable on `(0, 1)`. -/
@[expose] def weightedQuantileProbaSet (w : ℝ → ℝ) : Set (ProbabilityMeasure ℝ) :=
  {P : ProbabilityMeasure ℝ |
    IntegrableOn (fun γ ↦ (P : Measure ℝ).quantile γ * w γ) (Set.Ioo (0 : ℝ) 1)}

/-- Definitional unfolding of `weightedQuantileProbaSet`. -/
theorem weightedQuantileProbaSet_def (w : ℝ → ℝ) :
    weightedQuantileProbaSet w =
      {P : ProbabilityMeasure ℝ |
        IntegrableOn (fun γ ↦ (P : Measure ℝ).quantile γ * w γ) (Set.Ioo (0 : ℝ) 1)} :=
  rfl

/-- Membership characterization for `weightedQuantileProbaSet`. -/
@[simp, grind =]
theorem mem_weightedQuantileProbaSet_iff {w : ℝ → ℝ} {P : ProbabilityMeasure ℝ} :
    P ∈ weightedQuantileProbaSet w ↔
      IntegrableOn (fun γ ↦ (P : Measure ℝ).quantile γ * w γ) (Set.Ioo (0 : ℝ) 1) :=
  Iff.rfl

/-- Every probability law with finite first moment belongs to `weightedQuantileProbaSet w`
whenever `w` is a regulated weight function on `[0, 1]`. -/
theorem integrableProbaSet_subset_weightedQuantileProbaSet {w : ℝ → ℝ}
    (hw : IsRegulatedWeight w) :
    integrableProbaSet ℝ ⊆ weightedQuantileProbaSet w := by
  intro P hP
  rw [mem_weightedQuantileProbaSet_iff]
  obtain ⟨M, _, hM⟩ := isRegulatedWeight_bddAbove hw
  have hq : IntegrableOn (P : Measure ℝ).quantile (Set.Ioo (0 : ℝ) 1) :=
    ((P : Measure ℝ).integrableOn_quantile_iff).mpr hP
  refine (hq.bdd_mul (c := M) hw.2.1.aestronglyMeasurable ?_).congr
    (Eventually.of_forall fun γ ↦ mul_comm _ _)
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun γ hγ ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hw.1 γ (Set.Ioo_subset_Icc_self hγ))]
  exact hM γ (Set.Ioo_subset_Icc_self hγ)

/-- Real-valued weighted average of quantiles functional
`T_w(F) = ∫_0^1 q_γ⁻(F) w(γ) dγ` on `ProbabilityMeasure ℝ`
(Example 3.5, line 519). -/
@[expose] noncomputable def weightedQuantileFunctional (w : ℝ → ℝ) (P : ProbabilityMeasure ℝ) :
    ℝ :=
  ∫ γ in Set.Ioo (0 : ℝ) 1, (P : Measure ℝ).quantile γ * w γ

/-- Definitional unfolding of `weightedQuantileFunctional`. -/
theorem weightedQuantileFunctional_def (w : ℝ → ℝ) :
    weightedQuantileFunctional w =
      fun P : ProbabilityMeasure ℝ ↦ ∫ γ in Set.Ioo (0 : ℝ) 1, (P : Measure ℝ).quantile γ * w γ :=
  rfl

/-- Evaluation formula for `weightedQuantileFunctional`. -/
@[simp, grind =]
theorem weightedQuantileFunctional_apply (w : ℝ → ℝ) (P : ProbabilityMeasure ℝ) :
    weightedQuantileFunctional w P =
      ∫ γ in Set.Ioo (0 : ℝ) 1, (P : Measure ℝ).quantile γ * w γ :=
  rfl

/-- `weightedQuantileFunctional` coincides with `ProbabilityTheory.spectralRiskMeasure` up to
commuting the factors `w γ` and `(P : Measure ℝ).quantile γ`. -/
theorem weightedQuantileFunctional_eq_spectralRiskMeasure (w : ℝ → ℝ) (P : ProbabilityMeasure ℝ) :
    weightedQuantileFunctional w P = spectralRiskMeasure w (P : Measure ℝ) := by
  rw [weightedQuantileFunctional_apply, spectralRiskMeasure_apply]
  refine setIntegral_congr_fun measurableSet_Ioo fun γ _ ↦ mul_comm _ _

private noncomputable def weightedQuantilePosLint (w : ℝ → ℝ) (P : ProbabilityMeasure ℝ) : ℝ≥0∞ :=
  ∫⁻ γ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (max ((P : Measure ℝ).quantile γ * w γ) 0)

private noncomputable def weightedQuantileNegLint (w : ℝ → ℝ) (P : ProbabilityMeasure ℝ) : ℝ≥0∞ :=
  ∫⁻ γ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (max (-((P : Measure ℝ).quantile γ * w γ)) 0)

/-- The extended-real well-definedness domain $\mathcal{P}_w$ of probability measures on
$\mathbb{R}$ for which $\int_0^1 q_\gamma^-(P) w(\gamma)\,d\gamma \in \overline{\mathbb{R}}$
is well-defined (at least one of the positive or negative parts has finite Lebesgue integral on
`(0, 1)`; Example 3.5, line 520). -/
@[expose] def erealWeightedQuantileProbaSet (w : ℝ → ℝ) : Set (ProbabilityMeasure ℝ) :=
  {P : ProbabilityMeasure ℝ |
    (∫⁻ γ in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (max ((P : Measure ℝ).quantile γ * w γ) 0)) ≠ ⊤ ∨
    (∫⁻ γ in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (max (-((P : Measure ℝ).quantile γ * w γ)) 0)) ≠ ⊤}

/-- Definitional unfolding of `erealWeightedQuantileProbaSet`. -/
theorem erealWeightedQuantileProbaSet_def (w : ℝ → ℝ) :
    erealWeightedQuantileProbaSet w =
      {P : ProbabilityMeasure ℝ |
        (∫⁻ γ in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (max ((P : Measure ℝ).quantile γ * w γ) 0)) ≠ ⊤ ∨
        (∫⁻ γ in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (max (-((P : Measure ℝ).quantile γ * w γ)) 0)) ≠ ⊤} :=
  rfl

/-- Membership characterization for `erealWeightedQuantileProbaSet`. -/
theorem mem_erealWeightedQuantileProbaSet_iff {w : ℝ → ℝ} {P : ProbabilityMeasure ℝ} :
    P ∈ erealWeightedQuantileProbaSet w ↔
      (∫⁻ γ in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (max ((P : Measure ℝ).quantile γ * w γ) 0)) ≠ ⊤ ∨
      (∫⁻ γ in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (max (-((P : Measure ℝ).quantile γ * w γ)) 0)) ≠ ⊤ :=
  Iff.rfl

/-- Every finite-integral distribution in `weightedQuantileProbaSet w` belongs to
`erealWeightedQuantileProbaSet w`. -/
theorem weightedQuantileProbaSet_subset_erealWeightedQuantileProbaSet (w : ℝ → ℝ) :
    weightedQuantileProbaSet w ⊆ erealWeightedQuantileProbaSet w := by
  intro P hP
  left
  have hpos : IntegrableOn (fun γ ↦ max ((P : Measure ℝ).quantile γ * w γ) 0)
      (Set.Ioo (0 : ℝ) 1) := hP.sup integrableOn_zero
  rw [← ofReal_integral_eq_lintegral_ofReal hpos (Eventually.of_forall fun _ ↦ le_max_right _ _)]
  exact ENNReal.ofReal_ne_top

/-- Extended-real weighted average of quantiles functional
$T_w(F) = \int_0^1 q_\gamma^-(F) w(\gamma)\,d\gamma \in \overline{\mathbb{R}}$
(Example 3.5, line 519). -/
@[expose] noncomputable def erealWeightedQuantileFunctional (w : ℝ → ℝ)
    (P : ProbabilityMeasure ℝ) : EReal :=
  ((∫⁻ γ in Set.Ioo (0 : ℝ) 1,
    ENNReal.ofReal (max ((P : Measure ℝ).quantile γ * w γ) 0) : ℝ≥0∞) : EReal) -
    ((∫⁻ γ in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (max (-((P : Measure ℝ).quantile γ * w γ)) 0) : ℝ≥0∞) : EReal)

/-- Definitional unfolding of `erealWeightedQuantileFunctional`. -/
theorem erealWeightedQuantileFunctional_def (w : ℝ → ℝ) :
    erealWeightedQuantileFunctional w = fun P : ProbabilityMeasure ℝ ↦
      ((∫⁻ γ in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (max ((P : Measure ℝ).quantile γ * w γ) 0) : ℝ≥0∞) : EReal) -
        ((∫⁻ γ in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (max (-((P : Measure ℝ).quantile γ * w γ)) 0) : ℝ≥0∞) : EReal) :=
  rfl

/-- Evaluation formula for `erealWeightedQuantileFunctional`. -/
@[simp, grind =]
theorem erealWeightedQuantileFunctional_apply (w : ℝ → ℝ) (P : ProbabilityMeasure ℝ) :
    erealWeightedQuantileFunctional w P =
      ((∫⁻ γ in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (max ((P : Measure ℝ).quantile γ * w γ) 0) : ℝ≥0∞) : EReal) -
        ((∫⁻ γ in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (max (-((P : Measure ℝ).quantile γ * w γ)) 0) : ℝ≥0∞) : EReal) :=
  rfl

/-- On the finite-integral domain `weightedQuantileProbaSet w`,
`erealWeightedQuantileFunctional w P` agrees with `(weightedQuantileFunctional w P : EReal)`. -/
theorem erealWeightedQuantileFunctional_eq_coe_of_mem {w : ℝ → ℝ}
    {P : ProbabilityMeasure ℝ} (hP : P ∈ weightedQuantileProbaSet w) :
    erealWeightedQuantileFunctional w P = (weightedQuantileFunctional w P : EReal) := by
  have hpos : IntegrableOn (fun γ ↦ max ((P : Measure ℝ).quantile γ * w γ) 0)
      (Set.Ioo (0 : ℝ) 1) := hP.sup integrableOn_zero
  have hneg : IntegrableOn (fun γ ↦ max (-((P : Measure ℝ).quantile γ * w γ)) 0)
      (Set.Ioo (0 : ℝ) 1) := hP.neg.sup integrableOn_zero
  have hlpos : (∫⁻ γ in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (max ((P : Measure ℝ).quantile γ * w γ) 0)) =
      ENNReal.ofReal (∫ γ in Set.Ioo (0 : ℝ) 1, max ((P : Measure ℝ).quantile γ * w γ) 0) :=
    (ofReal_integral_eq_lintegral_ofReal hpos (Eventually.of_forall fun _ ↦ le_max_right _ _)).symm
  have hlneg : (∫⁻ γ in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (max (-((P : Measure ℝ).quantile γ * w γ)) 0)) =
      ENNReal.ofReal (∫ γ in Set.Ioo (0 : ℝ) 1,
        max (-((P : Measure ℝ).quantile γ * w γ)) 0) :=
    (ofReal_integral_eq_lintegral_ofReal hneg (Eventually.of_forall fun _ ↦ le_max_right _ _)).symm
  have hsplit : (fun γ ↦ (P : Measure ℝ).quantile γ * w γ) =
      fun γ ↦ max ((P : Measure ℝ).quantile γ * w γ) 0 -
        max (-((P : Measure ℝ).quantile γ * w γ)) 0 := by
    ext γ
    rcases le_total ((P : Measure ℝ).quantile γ * w γ) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  have hnn₁ : 0 ≤ ∫ γ in Set.Ioo (0 : ℝ) 1, max ((P : Measure ℝ).quantile γ * w γ) 0 :=
    integral_nonneg fun _ ↦ le_max_right _ _
  have hnn₂ : 0 ≤ ∫ γ in Set.Ioo (0 : ℝ) 1, max (-((P : Measure ℝ).quantile γ * w γ)) 0 :=
    integral_nonneg fun _ ↦ le_max_right _ _
  rw [erealWeightedQuantileFunctional_apply, hlpos, hlneg,
    EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
    max_eq_left hnn₁, max_eq_left hnn₂,
    ← EReal.coe_sub, ← integral_sub hpos hneg, weightedQuantileFunctional_apply]
  congr 1; exact congrArg (∫ γ in Set.Ioo (0 : ℝ) 1, · γ) hsplit.symm

private lemma measurable_setIntegral_Ioo_quantile_mul {w : ℝ → ℝ} (hw : IsRegulatedWeight w)
    (S : Set (ProbabilityMeasure ℝ)) {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) :
    Measurable (fun P : ↥S ↦
      ∫ γ in Set.Ioo a b, (P.1 : Measure ℝ).quantile γ * w γ) :=
  measurable_setIntegral_Ioo_comp_quantile_mul hw continuous_id (fun _ ↦ le_rfl) S ha0 hab hb1

private lemma integrableOn_quantile_mul_Ioo {w : ℝ → ℝ} (hw : IsRegulatedWeight w)
    (P : ProbabilityMeasure ℝ) {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) :
    IntegrableOn (fun γ ↦ (P : Measure ℝ).quantile γ * w γ) (Set.Ioo a b) := by
  obtain ⟨M, hM0, hM⟩ := isRegulatedWeight_bddAbove hw
  let B : ℝ := max (|(P : Measure ℝ).quantile a|) (|(P : Measure ℝ).quantile b|) * M
  have hB0 : 0 ≤ B := mul_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) hM0
  refine IntegrableOn.of_bound (measure_Ioo_lt_top (μ := volume))
    ((P : Measure ℝ).measurable_quantile.mul hw.2.1).aestronglyMeasurable B ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun γ hγ ↦ ?_
  have hγ_Ioo : γ ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha0.trans hγ.1, hγ.2.trans hb1⟩
  have hq_lo : (P : Measure ℝ).quantile a ≤ (P : Measure ℝ).quantile γ :=
    (P : Measure ℝ).monotoneOn_quantile ⟨ha0, hab.trans hb1⟩ hγ_Ioo hγ.1.le
  have hq_hi : (P : Measure ℝ).quantile γ ≤ (P : Measure ℝ).quantile b :=
    (P : Measure ℝ).monotoneOn_quantile hγ_Ioo ⟨ha0.trans hab, hb1⟩ hγ.2.le
  have hq_abs : |(P : Measure ℝ).quantile γ| ≤
      max (|(P : Measure ℝ).quantile a|) (|(P : Measure ℝ).quantile b|) := by
    rw [abs_le]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hq_lo),
      hq_hi.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hw_abs : |w γ| ≤ M := by
    rw [abs_of_nonneg (hw.1 γ (Set.Ioo_subset_Icc_self hγ_Ioo))]
    exact hM γ (Set.Ioo_subset_Icc_self hγ_Ioo)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul hq_abs hw_abs (abs_nonneg _) (le_trans (abs_nonneg _) (le_max_left _ _))

private lemma measurable_lintegral_Ioo_comp_quantile_mul {w : ℝ → ℝ} (hw : IsRegulatedWeight w)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_nonneg : ∀ x : ℝ, 0 ≤ φ x)
    (hφ_bound : ∀ x : ℝ, |φ x| ≤ |x|) (S : Set (ProbabilityMeasure ℝ)) :
    Measurable (fun P : ↥S ↦ ∫⁻ γ in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (φ ((P.1 : Measure ℝ).quantile γ * w γ))) := by
  let a : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 3)
  let b : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 3)
  have ha0 : ∀ m : ℕ, 0 < a m := fun m ↦ by dsimp [a]; positivity
  have hab : ∀ m : ℕ, a m < b m := fun m ↦ by
    dsimp [a, b]
    have hm : (3 : ℝ) ≤ (m : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hdiv : 1 / ((m : ℝ) + 3) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hm
    linarith
  have hb1 : ∀ m : ℕ, b m < 1 := fun m ↦ by dsimp [b]; linarith [ha0 m]
  have ha_anti : Antitone a := fun m n hmn ↦ by
    dsimp [a]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hb_mono : Monotone b := fun m n hmn ↦ by
    dsimp [b]; linarith [ha_anti hmn]
  have htrunc : ∀ m : ℕ, Measurable (fun P : ↥S ↦
      ENNReal.ofReal (∫ γ in Set.Ioo (a m) (b m),
        φ ((P.1 : Measure ℝ).quantile γ * w γ))) := fun m ↦
    ENNReal.measurable_ofReal.comp
      (measurable_setIntegral_Ioo_comp_quantile_mul hw hφ_cont hφ_bound S
        (ha0 m) (hab m) (hb1 m))
  have heq : (fun P : ↥S ↦ ∫⁻ γ in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (φ ((P.1 : Measure ℝ).quantile γ * w γ))) =
      fun P : ↥S ↦ ⨆ m : ℕ, ENNReal.ofReal (∫ γ in Set.Ioo (a m) (b m),
        φ ((P.1 : Measure ℝ).quantile γ * w γ)) := by
    ext P
    let F : ℝ → ℝ≥0∞ := fun γ ↦ ENNReal.ofReal (φ ((P.1 : Measure ℝ).quantile γ * w γ))
    have hF_meas : Measurable F :=
      ENNReal.measurable_ofReal.comp
        (hφ_cont.measurable.comp ((P.1 : Measure ℝ).measurable_quantile.mul hw.2.1))
    let f : ℕ → ℝ → ℝ≥0∞ := fun m γ ↦ Set.indicator (Set.Ioo (a m) (b m)) F γ
    have hf_meas : ∀ m : ℕ, Measurable (f m) := fun m ↦ hF_meas.indicator measurableSet_Ioo
    have hf_mono : Monotone f := fun m n hmn γ ↦ by
      dsimp only [f]
      by_cases hγm : γ ∈ Set.Ioo (a m) (b m)
      · have hγn : γ ∈ Set.Ioo (a n) (b n) :=
          ⟨(ha_anti hmn).trans_lt hγm.1, hγm.2.trans_le (hb_mono hmn)⟩
        simp [Set.indicator_of_mem hγm, Set.indicator_of_mem hγn]
      · simp [Set.indicator_of_notMem hγm]
    have hsup_eq : ∀ γ ∈ Set.Ioo (0 : ℝ) 1, (⨆ m : ℕ, f m γ) = F γ := by
      intro γ hγ
      have ha_tend : Tendsto a atTop (𝓝 0) := by
        have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
        refine ht.congr fun m ↦ ?_; dsimp [a]; push_cast; ring
      have hb_tend : Tendsto b atTop (𝓝 1) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub ha_tend
      obtain ⟨m₀, hm₀⟩ := (ha_tend.eventually (gt_mem_nhds hγ.1)).and
        (hb_tend.eventually (lt_mem_nhds hγ.2)) |>.exists
      refine le_antisymm (iSup_le fun m ↦ by
        by_cases h : γ ∈ Set.Ioo (a m) (b m)
        · simp [f, Set.indicator_of_mem h]
        · simp [f, Set.indicator_of_notMem h]) ?_
      refine le_iSup_of_le m₀ ?_
      simp [f, Set.indicator_of_mem (s := Set.Ioo (a m₀) (b m₀)) hm₀]
    rw [← setLIntegral_congr_fun measurableSet_Ioo hsup_eq,
      lintegral_iSup hf_meas hf_mono]
    refine iSup_congr fun m ↦ ?_
    dsimp only [f]
    rw [lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo (ha0 m).le (hb1 m).le)]
    have hint_m : IntegrableOn (fun γ ↦ φ ((P.1 : Measure ℝ).quantile γ * w γ))
        (Set.Ioo (a m) (b m)) := by
      have hqm := integrableOn_quantile_mul_Ioo hw P.1 (ha0 m) (hab m) (hb1 m)
      refine hqm.norm.mono'
        (hφ_cont.measurable.comp
          ((P.1 : Measure ℝ).measurable_quantile.mul hw.2.1)).aestronglyMeasurable
        (Eventually.of_forall fun γ ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact hφ_bound _
    exact (ofReal_integral_eq_lintegral_ofReal hint_m
      (Eventually.of_forall fun γ ↦ hφ_nonneg _)).symm
  rw [heq]
  exact Measurable.iSup htrunc

private lemma measurable_weightedQuantilePosLint {w : ℝ → ℝ} (hw : IsRegulatedWeight w)
    (S : Set (ProbabilityMeasure ℝ)) :
    Measurable (fun P : ↥S ↦ weightedQuantilePosLint w P.1) :=
  measurable_lintegral_Ioo_comp_quantile_mul hw (continuous_id.max continuous_const)
    (fun _ ↦ le_max_right _ _) (fun x ↦ by
      dsimp only [id_eq]
      rcases le_total x 0 with hx | hx
      · rw [max_eq_right hx, abs_zero]; exact abs_nonneg _
      · rw [max_eq_left hx]) S

private lemma measurable_weightedQuantileNegLint {w : ℝ → ℝ} (hw : IsRegulatedWeight w)
    (S : Set (ProbabilityMeasure ℝ)) :
    Measurable (fun P : ↥S ↦ weightedQuantileNegLint w P.1) :=
  measurable_lintegral_Ioo_comp_quantile_mul hw (continuous_id.neg.max continuous_const)
    (fun _ ↦ le_max_right _ _) (fun x ↦ by
      dsimp only [Pi.neg_apply, id_eq]
      rcases le_total (-x) 0 with hx | hx
      · rw [max_eq_right hx, abs_zero]; exact abs_nonneg _
      · rw [max_eq_left hx, abs_neg]) S

/-- For any regulated weight function `w` on `[0, 1]`, the extended-real well-definedness domain
`erealWeightedQuantileProbaSet w` is measurable in the Giry $\sigma$-algebra on
`ProbabilityMeasure ℝ`. -/
theorem measurableSet_erealWeightedQuantileProbaSet {w : ℝ → ℝ} (hw : IsRegulatedWeight w) :
    MeasurableSet (erealWeightedQuantileProbaSet w) := by
  let j : ProbabilityMeasure ℝ → ↥(Set.univ : Set (ProbabilityMeasure ℝ)) :=
    fun P ↦ ⟨P, Set.mem_univ P⟩
  have hj : Measurable j := by
    rintro U ⟨V, hV, rfl⟩
    exact hV
  have hpos : Measurable (fun P : ProbabilityMeasure ℝ ↦ weightedQuantilePosLint w P) :=
    (measurable_weightedQuantilePosLint hw Set.univ).comp hj
  have hneg : Measurable (fun P : ProbabilityMeasure ℝ ↦ weightedQuantileNegLint w P) :=
    (measurable_weightedQuantileNegLint hw Set.univ).comp hj
  have h1 : MeasurableSet {P : ProbabilityMeasure ℝ | weightedQuantilePosLint w P ≠ ⊤} :=
    hpos (measurableSet_singleton ⊤).compl
  have h2 : MeasurableSet {P : ProbabilityMeasure ℝ | weightedQuantileNegLint w P ≠ ⊤} :=
    hneg (measurableSet_singleton ⊤).compl
  have heq : erealWeightedQuantileProbaSet w =
      {P : ProbabilityMeasure ℝ | weightedQuantilePosLint w P ≠ ⊤} ∪
      {P : ProbabilityMeasure ℝ | weightedQuantileNegLint w P ≠ ⊤} := by
    ext P; rfl
  rw [heq]
  exact h1.union h2

private lemma measurable_ereal_coe_sub_coe {α : Type*} [MeasurableSpace α]
    {f g : α → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hwell : ∀ x, f x ≠ ⊤ ∨ g x ≠ ⊤) :
    Measurable (fun x ↦ (f x : EReal) - (g x : EReal)) := by
  refine measurable_of_Iic fun c ↦ ?_
  induction c using EReal.rec with
  | bot =>
    have heq : (fun x ↦ (f x : EReal) - (g x : EReal)) ⁻¹' Set.Iic ⊥ = {x | g x = ⊤} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, le_bot_iff, Set.mem_ofPred_eq]
      rcases eq_or_ne (g x) ⊤ with hg_top | hg_ne
      · have hf_ne : f x ≠ ⊤ := (hwell x).resolve_right (not_not.mpr hg_top)
        have hf_coe : (f x : EReal) = ((f x).toReal : EReal) :=
          (EReal.coe_ennreal_toReal hf_ne).symm
        simp [hg_top, hf_coe]
      · rcases eq_or_ne (f x) ⊤ with hf_top | hf_ne
        · have hg_coe : (g x : EReal) = ((g x).toReal : EReal) :=
            (EReal.coe_ennreal_toReal hg_ne).symm
          simp [hf_top, hg_coe, hg_ne]
        · have hf_coe : (f x : EReal) = ((f x).toReal : EReal) :=
            (EReal.coe_ennreal_toReal hf_ne).symm
          have hg_coe : (g x : EReal) = ((g x).toReal : EReal) :=
            (EReal.coe_ennreal_toReal hg_ne).symm
          simp [hf_coe, hg_coe, ← EReal.coe_sub, hg_ne]
    rw [heq]
    exact hg (measurableSet_singleton ⊤)
  | top =>
    simp
  | coe z =>
    have heq : (fun x ↦ (f x : EReal) - (g x : EReal)) ⁻¹' Set.Iic (z : EReal) =
        {x | g x = ⊤} ∪ ({x | f x ≠ ⊤} ∩ {x | g x ≠ ⊤} ∩
          {x | (f x).toReal - (g x).toReal ≤ z}) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      rcases eq_or_ne (g x) ⊤ with hg_top | hg_ne
      · have hf_ne : f x ≠ ⊤ := (hwell x).resolve_right (not_not.mpr hg_top)
        have hf_coe : (f x : EReal) = ((f x).toReal : EReal) :=
          (EReal.coe_ennreal_toReal hf_ne).symm
        simp [hg_top, hf_coe]
      · rcases eq_or_ne (f x) ⊤ with hf_top | hf_ne
        · have hg_coe : (g x : EReal) = ((g x).toReal : EReal) :=
            (EReal.coe_ennreal_toReal hg_ne).symm
          simp [hf_top, hg_coe, hg_ne]
        · have hf_coe : (f x : EReal) = ((f x).toReal : EReal) :=
            (EReal.coe_ennreal_toReal hf_ne).symm
          have hg_coe : (g x : EReal) = ((g x).toReal : EReal) :=
            (EReal.coe_ennreal_toReal hg_ne).symm
          simp [hf_coe, hg_coe, ← EReal.coe_sub, hg_ne, hf_ne]
    rw [heq]
    exact (hg (measurableSet_singleton ⊤)).union
      (((hf (measurableSet_singleton ⊤).compl).inter (hg (measurableSet_singleton ⊤).compl)).inter
        (measurableSet_le (hf.ennreal_toReal.sub hg.ennreal_toReal) measurable_const))

/-- **Measurability of extended-real weighted averages of quantiles
(Example 3.5, line 521).** For any regulated nonnegative weight `w` on
`[0, 1]` and any subfamily `S ⊆ erealWeightedQuantileProbaSet w`,
`P ↦ erealWeightedQuantileFunctional w P.1` is measurable from the trace Giry $\sigma$-algebra on
`↥S` to the Borel $\sigma$-algebra on `EReal`. -/
@[fun_prop]
theorem measurable_erealWeightedQuantileFunctional {w : ℝ → ℝ} (hw : IsRegulatedWeight w)
    {S : Set (ProbabilityMeasure ℝ)} (hS : S ⊆ erealWeightedQuantileProbaSet w) :
    Measurable (fun P : ↥S ↦ erealWeightedQuantileFunctional w P.1) :=
  measurable_ereal_coe_sub_coe (measurable_weightedQuantilePosLint hw S)
    (measurable_weightedQuantileNegLint hw S) fun P ↦ hS P.2

/-- **Measurability of weighted averages of quantiles (Example 3.5,
line 521).** For any regulated nonnegative weight function `w` on `[0, 1]` and any subfamily
`S ⊆ weightedQuantileProbaSet w`, `P ↦ weightedQuantileFunctional w P.1` is trace-Giry
measurable. -/
@[fun_prop]
theorem measurable_weightedQuantileFunctional {w : ℝ → ℝ} (hw : IsRegulatedWeight w)
    {S : Set (ProbabilityMeasure ℝ)} (hS : S ⊆ weightedQuantileProbaSet w) :
    Measurable (fun P : ↥S ↦ weightedQuantileFunctional w P.1) := by
  let a : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 3)
  let b : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 3)
  have ha0 : ∀ m : ℕ, 0 < a m := fun m ↦ by dsimp [a]; positivity
  have hab : ∀ m : ℕ, a m < b m := fun m ↦ by
    dsimp [a, b]
    have hm : (3 : ℝ) ≤ (m : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hdiv : 1 / ((m : ℝ) + 3) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) hm
    linarith
  have hb1 : ∀ m : ℕ, b m < 1 := fun m ↦ by
    dsimp [b]
    linarith [ha0 m]
  have htrunc : ∀ m : ℕ,
      Measurable (fun P : ↥S ↦ ∫ γ in Set.Ioo (a m) (b m), (P.1 : Measure ℝ).quantile γ * w γ) :=
    fun m ↦ measurable_setIntegral_Ioo_quantile_mul hw S (ha0 m) (hab m) (hb1 m)
  refine measurable_of_tendsto_metrizable htrunc (tendsto_pi_nhds.mpr fun P ↦ ?_)
  have hint : IntegrableOn (fun γ ↦ (P.1 : Measure ℝ).quantile γ * w γ) (Set.Ioo (0 : ℝ) 1) :=
    hS P.2
  have h_eq : ∀ m : ℕ,
      (∫ γ in Set.Ioo (a m) (b m), (P.1 : Measure ℝ).quantile γ * w γ) =
        ∫ γ in Set.Ioo (0 : ℝ) 1,
          Set.indicator (Set.Ioo (a m) (b m))
            (fun u ↦ (P.1 : Measure ℝ).quantile u * w u) γ := by
    intro m
    rw [setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo (ha0 m).le (hb1 m).le)]
  simp_rw [h_eq, weightedQuantileFunctional_apply]
  refine tendsto_integral_of_dominated_convergence
    (fun γ ↦ ‖(P.1 : Measure ℝ).quantile γ * w γ‖)
    (fun m ↦ hint.aestronglyMeasurable.indicator measurableSet_Ioo)
    hint.norm
    (fun m ↦ Eventually.of_forall fun γ ↦ ?_) ?_
  · by_cases hγm : γ ∈ Set.Ioo (a m) (b m)
    · simp [Set.indicator_of_mem hγm]
    · rw [Set.indicator_of_notMem hγm, norm_zero]
      exact norm_nonneg _
  · rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun γ hγ ↦ ?_
    have ha_tend : Tendsto a atTop (𝓝 0) := by
      have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
      refine ht.congr fun m ↦ ?_
      dsimp [a]; push_cast; ring
    have hb_tend : Tendsto b atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub ha_tend
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ha_tend.eventually (gt_mem_nhds hγ.1), hb_tend.eventually (lt_mem_nhds hγ.2)]
      with m hma hmb
    exact (Set.indicator_of_mem (s := Set.Ioo (a m) (b m)) ⟨hma, hmb⟩
      (fun u ↦ (P.1 : Measure ℝ).quantile u * w u)).symm

/-- Upper Expected Shortfall functional at level `α` on `ProbabilityMeasure ℝ`
(Example 3.5, line 523). -/
@[expose] noncomputable def upperExpectedShortfallFunctional (α : ℝ) (P : ProbabilityMeasure ℝ) :
    ℝ :=
  expectedShortfall (P : Measure ℝ) α

/-- Definitional unfolding of `upperExpectedShortfallFunctional`. -/
theorem upperExpectedShortfallFunctional_def (α : ℝ) :
    upperExpectedShortfallFunctional α =
      fun P : ProbabilityMeasure ℝ ↦ expectedShortfall (P : Measure ℝ) α :=
  rfl

/-- Evaluation formula for `upperExpectedShortfallFunctional`. -/
@[simp, grind =]
theorem upperExpectedShortfallFunctional_apply (α : ℝ) (P : ProbabilityMeasure ℝ) :
    upperExpectedShortfallFunctional α P = expectedShortfall (P : Measure ℝ) α :=
  rfl

/-- For `α ∈ (0, 1)`, `upperExpectedShortfallFunctional α P` equals
`weightedQuantileFunctional (cvarSpectrum α) P`. -/
theorem upperExpectedShortfallFunctional_eq_weightedQuantileFunctional {α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) (P : ProbabilityMeasure ℝ) :
    upperExpectedShortfallFunctional α P = weightedQuantileFunctional (cvarSpectrum α) P := by
  rw [upperExpectedShortfallFunctional_apply, weightedQuantileFunctional_eq_spectralRiskMeasure,
    spectralRiskMeasure_cvarSpectrum_eq_expectedShortfall ⟨h0.le, h1⟩]

private lemma isRegulatedWeight_cvarSpectrum {α : ℝ} (h1 : α < 1) :
    IsRegulatedWeight (cvarSpectrum α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr h1
  refine ⟨fun γ _ ↦ ?_, ?_, fun x hx_Icc ↦ ?_, fun x hx_Icc ↦ ?_⟩
  · rw [cvarSpectrum_apply]
    split_ifs
    · positivity
    · exact le_rfl
  · have heq : cvarSpectrum α =
        Set.piecewise (Set.Icc α 1) (fun _ ↦ (1 - α)⁻¹) (fun _ ↦ 0) := by
      ext t
      rw [cvarSpectrum_apply, Set.piecewise]
      rfl
    rw [heq]
    exact measurable_const.piecewise measurableSet_Icc measurable_const
  · rcases le_or_gt x α with hxa | hax
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [cvarSpectrum_apply]
      split_ifs with h
      · exfalso; linarith [h.1, Set.mem_Iio.mp ht]
      · rfl
    · refine ⟨(1 - α)⁻¹, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [inter_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hax))
        self_mem_nhdsWithin] with t ht
      rw [cvarSpectrum_apply]
      split_ifs with h
      · rfl
      · exfalso; exact h ⟨(Set.mem_Ioi.mp ht.1).le, (Set.mem_Iio.mp ht.2).le.trans hx_Icc.2⟩
  · rcases lt_or_ge x α with hxa | hax
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hxa)] with t ht
      rw [cvarSpectrum_apply]
      split_ifs with h
      · exfalso; linarith [h.1, Set.mem_Iio.mp ht]
      · rfl
    · refine ⟨(1 - α)⁻¹, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [inter_mem (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hx_Icc.2))
        self_mem_nhdsWithin] with t ht
      rw [cvarSpectrum_apply]
      split_ifs with h
      · rfl
      · exfalso; exact h ⟨hax.trans (Set.mem_Ioi.mp ht.2).le, (Set.mem_Iio.mp ht.1).le⟩

/-- Trace-Giry measurability of `upperExpectedShortfallFunctional α` on any subfamily of
`weightedQuantileProbaSet (cvarSpectrum α)` (one-sided finite upper tail, strictly containing
`integrableProbaSet ℝ`) for `α ∈ (0, 1)` (Example 3.5, line 523). -/
@[fun_prop]
theorem measurable_upperExpectedShortfallFunctional {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    {S : Set (ProbabilityMeasure ℝ)} (hS : S ⊆ weightedQuantileProbaSet (cvarSpectrum α)) :
    Measurable (fun P : ↥S ↦ upperExpectedShortfallFunctional α P.1) := by
  have heq : (fun P : ↥S ↦ upperExpectedShortfallFunctional α P.1) =
      fun P : ↥S ↦ weightedQuantileFunctional (cvarSpectrum α) P.1 :=
    funext fun P ↦ upperExpectedShortfallFunctional_eq_weightedQuantileFunctional h0 h1 P.1
  rw [heq]
  exact measurable_weightedQuantileFunctional (isRegulatedWeight_cvarSpectrum h1) hS

/-- Extended-real upper Expected Shortfall functional at level `α` on `ProbabilityMeasure ℝ`
(Example 3.5, line 523). -/
@[expose] noncomputable def erealUpperExpectedShortfallFunctional (α : ℝ)
    (P : ProbabilityMeasure ℝ) : EReal :=
  erealWeightedQuantileFunctional (cvarSpectrum α) P

/-- Definitional unfolding of `erealUpperExpectedShortfallFunctional`. -/
theorem erealUpperExpectedShortfallFunctional_def (α : ℝ) :
    erealUpperExpectedShortfallFunctional α =
      erealWeightedQuantileFunctional (cvarSpectrum α) :=
  rfl

/-- Evaluation formula for `erealUpperExpectedShortfallFunctional`. -/
@[simp, grind =]
theorem erealUpperExpectedShortfallFunctional_apply (α : ℝ) (P : ProbabilityMeasure ℝ) :
    erealUpperExpectedShortfallFunctional α P =
      erealWeightedQuantileFunctional (cvarSpectrum α) P :=
  rfl

/-- On `weightedQuantileProbaSet (cvarSpectrum α)` (in particular on `integrableProbaSet ℝ`),
`erealUpperExpectedShortfallFunctional α P` agrees with
`(upperExpectedShortfallFunctional α P : EReal)`. -/
theorem erealUpperExpectedShortfallFunctional_eq_coe_of_mem {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    {P : ProbabilityMeasure ℝ} (hP : P ∈ weightedQuantileProbaSet (cvarSpectrum α)) :
    erealUpperExpectedShortfallFunctional α P =
      (upperExpectedShortfallFunctional α P : EReal) := by
  rw [erealUpperExpectedShortfallFunctional_apply,
    erealWeightedQuantileFunctional_eq_coe_of_mem hP,
    upperExpectedShortfallFunctional_eq_weightedQuantileFunctional h0 h1]

/-- For every `α ∈ (0, 1)`, the negative part of `γ ↦ q_γ⁻(P) cvarSpectrum α γ` is uniformly
bounded below, so `erealWeightedQuantileProbaSet (cvarSpectrum α) = Set.univ`. -/
theorem erealWeightedQuantileProbaSet_cvarSpectrum_eq_univ {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    erealWeightedQuantileProbaSet (cvarSpectrum α) = Set.univ := by
  ext P
  simp only [Set.mem_univ, iff_true, mem_erealWeightedQuantileProbaSet_iff]
  right
  have h1α : 0 < 1 - α := sub_pos.mpr h1
  let C : ℝ≥0∞ := ENNReal.ofReal (max (-((P : Measure ℝ).quantile α * (1 - α)⁻¹)) 0)
  have hC_lt : C < ⊤ := ENNReal.ofReal_lt_top
  have hle : (∫⁻ γ in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (max (-((P : Measure ℝ).quantile γ * cvarSpectrum α γ)) 0)) ≤ C := by
    calc (∫⁻ γ in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (max (-((P : Measure ℝ).quantile γ * cvarSpectrum α γ)) 0))
      _ ≤ ∫⁻ _ in Set.Ioo (0 : ℝ) 1, C := by
          refine setLIntegral_mono' measurableSet_Ioo fun γ hγ ↦ ENNReal.ofReal_le_ofReal ?_
          rw [cvarSpectrum_apply]
          split_ifs with h
          · have hq : (P : Measure ℝ).quantile α ≤ (P : Measure ℝ).quantile γ :=
              (P : Measure ℝ).monotoneOn_quantile ⟨h0, h1⟩ hγ h.1
            have hmul : (P : Measure ℝ).quantile α * (1 - α)⁻¹ ≤
                (P : Measure ℝ).quantile γ * (1 - α)⁻¹ :=
              mul_le_mul_of_nonneg_right hq (inv_nonneg.mpr h1α.le)
            exact max_le_max (neg_le_neg hmul) le_rfl
          · simp
      _ = C * volume (Set.Ioo (0 : ℝ) 1) := setLIntegral_const (Set.Ioo (0 : ℝ) 1) C
      _ = C := by simp [Real.volume_Ioo]
  exact ne_of_lt (hle.trans_lt hC_lt)

/-- Trace-Giry measurability of `erealUpperExpectedShortfallFunctional α` on any subfamily
`S : Set (ProbabilityMeasure ℝ)` for `α ∈ (0, 1)` (Example 3.5,
line 523). -/
@[fun_prop]
theorem measurable_erealUpperExpectedShortfallFunctional {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (S : Set (ProbabilityMeasure ℝ)) :
    Measurable (fun P : ↥S ↦ erealUpperExpectedShortfallFunctional α P.1) :=
  measurable_erealWeightedQuantileFunctional (isRegulatedWeight_cvarSpectrum h1)
    (by rw [erealWeightedQuantileProbaSet_cvarSpectrum_eq_univ h0 h1]; exact Set.subset_univ S)

/-- Lower Expected Shortfall functional at level `α` with weight `w = 𝟙_{[0, α]} / α`
(Example 3.5, line 523). -/
@[expose] noncomputable def lowerExpectedShortfallFunctional (α : ℝ) (P : ProbabilityMeasure ℝ) :
    ℝ :=
  weightedQuantileFunctional (Set.indicator (Set.Icc (0 : ℝ) α) (fun _ ↦ α⁻¹)) P

/-- Definitional unfolding of `lowerExpectedShortfallFunctional`. -/
theorem lowerExpectedShortfallFunctional_def (α : ℝ) :
    lowerExpectedShortfallFunctional α =
      weightedQuantileFunctional (Set.indicator (Set.Icc (0 : ℝ) α) (fun _ ↦ α⁻¹)) :=
  rfl

/-- Evaluation formula for `lowerExpectedShortfallFunctional`. -/
@[simp, grind =]
theorem lowerExpectedShortfallFunctional_apply (α : ℝ) (P : ProbabilityMeasure ℝ) :
    lowerExpectedShortfallFunctional α P =
      weightedQuantileFunctional (Set.indicator (Set.Icc (0 : ℝ) α) (fun _ ↦ α⁻¹)) P :=
  rfl

private lemma isRegulatedWeight_indicator_Icc {a b c : ℝ} (hc : 0 ≤ c) :
    IsRegulatedWeight (Set.indicator (Set.Icc a b) (fun _ ↦ c)) := by
  refine ⟨fun γ _ ↦ Set.indicator_nonneg (fun _ _ ↦ hc) γ,
    measurable_const.indicator measurableSet_Icc, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · by_cases hx : x ∈ Set.Ioc a b
    · refine ⟨c, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [inter_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hx.1))
        self_mem_nhdsWithin] with t ht
      have hmem : t ∈ Set.Icc a b :=
        ⟨(Set.mem_Ioi.mp ht.1).le, (Set.mem_Iio.mp ht.2).le.trans hx.2⟩
      simp [Set.indicator_of_mem hmem]
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with hxa | hbx
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have hnmem : t ∉ Set.Icc a b := fun h ↦ by linarith [h.1, Set.mem_Iio.mp ht]
        simp [Set.indicator_of_notMem hnmem]
      · filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hbx)] with t ht
        have hnmem : t ∉ Set.Icc a b := fun h ↦ by linarith [h.2, Set.mem_Ioi.mp ht]
        simp [Set.indicator_of_notMem hnmem]
  · by_cases hx : x ∈ Set.Ico a b
    · refine ⟨c, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [inter_mem (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hx.2))
        self_mem_nhdsWithin] with t ht
      have hmem : t ∈ Set.Icc a b :=
        ⟨hx.1.trans (Set.mem_Ioi.mp ht.2).le, (Set.mem_Iio.mp ht.1).le⟩
      simp [Set.indicator_of_mem hmem]
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      rw [Set.mem_Ico, not_and_or, not_le, not_lt] at hx
      rcases hx with hxa | hbx
      · filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hxa)] with t ht
        have hnmem : t ∉ Set.Icc a b := fun h ↦ by linarith [h.1, Set.mem_Iio.mp ht]
        simp [Set.indicator_of_notMem hnmem]
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have hnmem : t ∉ Set.Icc a b := fun h ↦ by linarith [h.2, Set.mem_Ioi.mp ht]
        simp [Set.indicator_of_notMem hnmem]

/-- Trace-Giry measurability of `lowerExpectedShortfallFunctional α` on any subfamily of
`weightedQuantileProbaSet (Set.indicator (Set.Icc (0 : ℝ) α) (fun _ ↦ α⁻¹))` (one-sided finite
lower tail, strictly containing `integrableProbaSet ℝ`) for `α > 0`
(Example 3.5, line 523). -/
@[fun_prop]
theorem measurable_lowerExpectedShortfallFunctional {α : ℝ} (h0 : 0 < α)
    {S : Set (ProbabilityMeasure ℝ)}
    (hS : S ⊆ weightedQuantileProbaSet (Set.indicator (Set.Icc (0 : ℝ) α) (fun _ ↦ α⁻¹))) :
    Measurable (fun P : ↥S ↦ lowerExpectedShortfallFunctional α P.1) :=
  measurable_weightedQuantileFunctional (isRegulatedWeight_indicator_Icc (inv_nonneg.mpr h0.le)) hS

/-- Extended-real lower Expected Shortfall functional at level `α` with weight
`w = 𝟙_{[0, α]} / α` (Example 3.5, line 523). -/
@[expose] noncomputable def erealLowerExpectedShortfallFunctional (α : ℝ)
    (P : ProbabilityMeasure ℝ) : EReal :=
  erealWeightedQuantileFunctional (Set.indicator (Set.Icc (0 : ℝ) α) (fun _ ↦ α⁻¹)) P

/-- Definitional unfolding of `erealLowerExpectedShortfallFunctional`. -/
theorem erealLowerExpectedShortfallFunctional_def (α : ℝ) :
    erealLowerExpectedShortfallFunctional α =
      erealWeightedQuantileFunctional (Set.indicator (Set.Icc (0 : ℝ) α) (fun _ ↦ α⁻¹)) :=
  rfl

/-- Evaluation formula for `erealLowerExpectedShortfallFunctional`. -/
@[simp, grind =]
theorem erealLowerExpectedShortfallFunctional_apply (α : ℝ) (P : ProbabilityMeasure ℝ) :
    erealLowerExpectedShortfallFunctional α P =
      erealWeightedQuantileFunctional (Set.indicator (Set.Icc (0 : ℝ) α) (fun _ ↦ α⁻¹)) P :=
  rfl

/-- On `weightedQuantileProbaSet (Set.indicator (Set.Icc (0 : ℝ) α) (fun _ ↦ α⁻¹))`,
`erealLowerExpectedShortfallFunctional α P` agrees with
`(lowerExpectedShortfallFunctional α P : EReal)`. -/
theorem erealLowerExpectedShortfallFunctional_eq_coe_of_mem {α : ℝ}
    {P : ProbabilityMeasure ℝ}
    (hP : P ∈ weightedQuantileProbaSet (Set.indicator (Set.Icc (0 : ℝ) α) (fun _ ↦ α⁻¹))) :
    erealLowerExpectedShortfallFunctional α P =
      (lowerExpectedShortfallFunctional α P : EReal) :=
  erealWeightedQuantileFunctional_eq_coe_of_mem hP

/-- For every `α ∈ (0, 1)`, the positive part of `γ ↦ q_γ⁻(P) * (𝟙_{[0, α]}(γ) / α)` is
uniformly bounded above, so
`erealWeightedQuantileProbaSet (Set.indicator (Set.Icc (0 : ℝ) α) (fun _ ↦ α⁻¹)) = Set.univ`. -/
theorem erealWeightedQuantileProbaSet_lowerES_eq_univ {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    erealWeightedQuantileProbaSet (Set.indicator (Set.Icc (0 : ℝ) α) (fun _ ↦ α⁻¹)) =
      Set.univ := by
  ext P
  simp only [Set.mem_univ, iff_true, mem_erealWeightedQuantileProbaSet_iff]
  left
  let C : ℝ≥0∞ := ENNReal.ofReal (max ((P : Measure ℝ).quantile α * α⁻¹) 0)
  have hC_lt : C < ⊤ := ENNReal.ofReal_lt_top
  have hle : (∫⁻ γ in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (max ((P : Measure ℝ).quantile γ *
        Set.indicator (Set.Icc (0 : ℝ) α) (fun _ ↦ α⁻¹) γ) 0)) ≤ C := by
    calc (∫⁻ γ in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (max ((P : Measure ℝ).quantile γ *
            Set.indicator (Set.Icc (0 : ℝ) α) (fun _ ↦ α⁻¹) γ) 0))
      _ ≤ ∫⁻ _ in Set.Ioo (0 : ℝ) 1, C := by
          refine setLIntegral_mono' measurableSet_Ioo fun γ hγ ↦ ENNReal.ofReal_le_ofReal ?_
          by_cases hmem : γ ∈ Set.Icc (0 : ℝ) α
          · rw [Set.indicator_of_mem hmem]
            have hq : (P : Measure ℝ).quantile γ ≤ (P : Measure ℝ).quantile α :=
              (P : Measure ℝ).monotoneOn_quantile hγ ⟨h0, h1⟩ hmem.2
            have hmul : (P : Measure ℝ).quantile γ * α⁻¹ ≤ (P : Measure ℝ).quantile α * α⁻¹ :=
              mul_le_mul_of_nonneg_right hq (inv_nonneg.mpr h0.le)
            exact max_le_max hmul le_rfl
          · simp [Set.indicator_of_notMem hmem]
      _ = C * volume (Set.Ioo (0 : ℝ) 1) := setLIntegral_const (Set.Ioo (0 : ℝ) 1) C
      _ = C := by simp [Real.volume_Ioo]
  exact ne_of_lt (hle.trans_lt hC_lt)

/-- Trace-Giry measurability of `erealLowerExpectedShortfallFunctional α` on any subfamily
`S : Set (ProbabilityMeasure ℝ)` for `α ∈ (0, 1)` (Example 3.5,
line 523). -/
@[fun_prop]
theorem measurable_erealLowerExpectedShortfallFunctional {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (S : Set (ProbabilityMeasure ℝ)) :
    Measurable (fun P : ↥S ↦ erealLowerExpectedShortfallFunctional α P.1) :=
  measurable_erealWeightedQuantileFunctional
    (isRegulatedWeight_indicator_Icc (inv_nonneg.mpr h0.le))
    (by rw [erealWeightedQuantileProbaSet_lowerES_eq_univ h0 h1]; exact Set.subset_univ S)

/-- Range Value at Risk functional at levels `0 < α < β < 1` with weight
`w = 𝟙_{[α, β]} / (β - α)` (Example 3.5, line 523). -/
@[expose] noncomputable def rangeVaRFunctional (α β : ℝ) (P : ProbabilityMeasure ℝ) : ℝ :=
  weightedQuantileFunctional (Set.indicator (Set.Icc α β) (fun _ ↦ (β - α)⁻¹)) P

/-- Definitional unfolding of `rangeVaRFunctional`. -/
theorem rangeVaRFunctional_def (α β : ℝ) :
    rangeVaRFunctional α β =
      weightedQuantileFunctional (Set.indicator (Set.Icc α β) (fun _ ↦ (β - α)⁻¹)) :=
  rfl

/-- Evaluation formula for `rangeVaRFunctional`. -/
@[simp, grind =]
theorem rangeVaRFunctional_apply (α β : ℝ) (P : ProbabilityMeasure ℝ) :
    rangeVaRFunctional α β P =
      weightedQuantileFunctional (Set.indicator (Set.Icc α β) (fun _ ↦ (β - α)⁻¹)) P :=
  rfl

/-- Trace-Giry measurability of `rangeVaRFunctional α β` on any subfamily of
`ProbabilityMeasure ℝ` for `0 < α < β < 1` (Example 3.5, line 523). -/
@[fun_prop]
theorem measurable_rangeVaRFunctional {α β : ℝ} (h0 : 0 < α) (hab : α < β) (h1 : β < 1)
    (S : Set (ProbabilityMeasure ℝ)) :
    Measurable (fun P : ↥S ↦ rangeVaRFunctional α β P.1) := by
  have hw : IsRegulatedWeight (Set.indicator (Set.Icc α β) (fun _ ↦ (β - α)⁻¹)) :=
    isRegulatedWeight_indicator_Icc (inv_nonneg.mpr (sub_pos.mpr hab).le)
  refine measurable_weightedQuantileFunctional hw fun P _ ↦ ?_
  rw [mem_weightedQuantileProbaSet_iff]
  let C : ℝ := max (|(P : Measure ℝ).quantile α|) (|(P : Measure ℝ).quantile β|) * (β - α)⁻¹
  refine IntegrableOn.mono_set ?_ Subset.rfl
  have h_eq : Set.EqOn
      (fun γ ↦ (P : Measure ℝ).quantile γ *
        Set.indicator (Set.Icc α β) (fun _ ↦ (β - α)⁻¹) γ)
      (Set.indicator (Set.Icc α β) (fun γ ↦ (P : Measure ℝ).quantile γ * (β - α)⁻¹))
      (Set.Ioo (0 : ℝ) 1) := fun γ _ ↦ by
    by_cases hγ : γ ∈ Set.Icc α β
    · simp [Set.indicator_of_mem hγ]
    · simp [Set.indicator_of_notMem hγ]
  rw [integrableOn_congr_fun h_eq measurableSet_Ioo]
  have hC_nonneg : 0 ≤ C :=
    mul_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) (inv_nonneg.mpr (sub_pos.mpr hab).le)
  refine IntegrableOn.of_bound (measure_Ioo_lt_top (μ := volume))
    ((((P : Measure ℝ).measurable_quantile.mul measurable_const).indicator
      measurableSet_Icc).aestronglyMeasurable) C ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun γ _ ↦ ?_
  by_cases hγ : γ ∈ Set.Icc α β
  · rw [Set.indicator_of_mem hγ, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (sub_pos.mpr hab).le)]
    have hq_lo : (P : Measure ℝ).quantile α ≤ (P : Measure ℝ).quantile γ :=
      (P : Measure ℝ).monotoneOn_quantile ⟨h0, hab.trans h1⟩
        ⟨h0.trans_le hγ.1, hγ.2.trans_lt h1⟩ hγ.1
    have hq_hi : (P : Measure ℝ).quantile γ ≤ (P : Measure ℝ).quantile β :=
      (P : Measure ℝ).monotoneOn_quantile ⟨h0.trans_le hγ.1, hγ.2.trans_lt h1⟩
        ⟨h0.trans hab, h1⟩ hγ.2
    have hq_abs : |(P : Measure ℝ).quantile γ| ≤
        max (|(P : Measure ℝ).quantile α|) (|(P : Measure ℝ).quantile β|) := by
      rw [abs_le]
      exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hq_lo),
        hq_hi.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    exact mul_le_mul_of_nonneg_right hq_abs (inv_nonneg.mpr (sub_pos.mpr hab).le)
  · rw [Set.indicator_of_notMem hγ, norm_zero]
    exact hC_nonneg

end WeightedQuantiles

/-! ### Section 2: Composed threshold evaluations (Lemma 3.6) -/

section ComposedThresholds

/-- **First claim of Lemma 3.6 (eq. (2), line 530).**
For any trace-Giry measurable functional `T : ↥S → ℝ`, `F ↦ evalProba (Set.Ioi (T F)) F.1` is
trace-Giry measurable on `↥S`. -/
@[fun_prop]
theorem measurable_evalProba_Ioi_of_measurable {S : Set (ProbabilityMeasure ℝ)} {T : ↥S → ℝ}
    (hT : Measurable T) :
    Measurable (fun F : ↥S ↦ evalProba (Set.Ioi (T F)) F.1) := by
  simpa only [evalProba_apply] using measurable_measureReal_Ioi_subtype hT

/-- **Second claim of Lemma 3.6 (eq. (2), line 531).**
For any trace-Giry measurable functional `T : ↥S → ℝ`, `F ↦ evalProba (Set.Iio (T F)) F.1` is
trace-Giry measurable on `↥S`. -/
@[fun_prop]
theorem measurable_evalProba_Iio_of_measurable {S : Set (ProbabilityMeasure ℝ)} {T : ↥S → ℝ}
    (hT : Measurable T) :
    Measurable (fun F : ↥S ↦ evalProba (Set.Iio (T F)) F.1) := by
  simpa only [evalProba_apply] using measurable_measureReal_Iio_subtype hT

/-- **Third claim of Lemma 3.6 (eq. (2), line 532).**
For any trace-Giry measurable functional `T : ↥S → ℝ`, `F ↦ evalProba {T F} F.1` is
trace-Giry measurable on `↥S`. -/
@[fun_prop]
theorem measurable_evalProba_singleton_of_measurable {S : Set (ProbabilityMeasure ℝ)} {T : ↥S → ℝ}
    (hT : Measurable T) :
    Measurable (fun F : ↥S ↦ evalProba {T F} F.1) := by
  simpa only [evalProba_apply] using measurable_measureReal_singleton_subtype hT

end ComposedThresholds

/-! ### Section 3: Conditional Value at Risk and Expected Shortfall (Example 3.7) -/

section CoVaRAndCoES

/-- First marginal distribution $\mathrm{P}_X$ of a bivariate probability law
$\mathrm{P}_{X,Y} \in \mathcal{P}(\mathbb{R}^2)$. -/
@[expose] noncomputable def fstMarginalProba (P : ProbabilityMeasure (ℝ × ℝ)) :
    ProbabilityMeasure ℝ :=
  P.map Prod.fst

/-- Definitional unfolding of `fstMarginalProba`. -/
theorem fstMarginalProba_def :
    fstMarginalProba = fun P : ProbabilityMeasure (ℝ × ℝ) ↦ P.map Prod.fst :=
  rfl

/-- Evaluation of `fstMarginalProba P` on a measurable set `B : Set ℝ`. -/
theorem evalProba_fstMarginalProba {B : Set ℝ} (hB : MeasurableSet B)
    (P : ProbabilityMeasure (ℝ × ℝ)) :
    evalProba B (fstMarginalProba P) = evalProba (B ×ˢ Set.univ) P := by
  rw [fstMarginalProba_def, evalProba_apply, evalProba_apply,
    ProbabilityMeasure.toMeasure_map P,
    Measure.real_def, Measure.map_apply measurable_fst hB, ← Measure.real_def]
  congr 1
  ext ⟨x, y⟩
  simp

/-- `fstMarginalProba` is Giry-measurable from `ProbabilityMeasure (ℝ × ℝ)` to
`ProbabilityMeasure ℝ`. -/
@[fun_prop]
theorem measurable_fstMarginalProba : Measurable fstMarginalProba := by
  rw [measurable_probabilityMeasure_iff_forall_evalProba]
  intro B hB
  have heq : (fun P : ProbabilityMeasure (ℝ × ℝ) ↦ evalProba B (fstMarginalProba P)) =
      fun P : ProbabilityMeasure (ℝ × ℝ) ↦ evalProba (B ×ˢ Set.univ) P :=
    funext (evalProba_fstMarginalProba hB)
  rw [heq]
  exact measurable_evalProba (hB.prod MeasurableSet.univ)

/-- Unnormalized/normalized upper-tail conditional measure used to define `covarCondDist`. -/
@[expose] noncomputable def covarCondMeasure (β : ℝ) (P : ProbabilityMeasure (ℝ × ℝ)) :
    Measure ℝ :=
  let v := valueAtRiskFunctional β (fstMarginalProba P)
  let pX_gt := evalProba (Set.Ioi v) (fstMarginalProba P)
  let pX_eq := evalProba {v} (fstMarginalProba P)
  let w₁ : ℝ := (1 - β)⁻¹
  let w₂ : ℝ := (1 - β - pX_gt) / ((1 - β) * pX_eq)
  ENNReal.ofReal w₁ • (((P : Measure (ℝ × ℝ)).restrict (Set.Ioi v ×ˢ Set.univ)).map Prod.snd) +
    ENNReal.ofReal w₂ • (((P : Measure (ℝ × ℝ)).restrict ({v} ×ˢ Set.univ)).map Prod.snd)

/-- Definitional unfolding of `covarCondMeasure`. -/
theorem covarCondMeasure_def (β : ℝ) (P : ProbabilityMeasure (ℝ × ℝ)) :
    covarCondMeasure β P =
      ENNReal.ofReal (1 - β)⁻¹ •
          (((P : Measure (ℝ × ℝ)).restrict
            (Set.Ioi (valueAtRiskFunctional β (fstMarginalProba P)) ×ˢ Set.univ)).map Prod.snd) +
        ENNReal.ofReal ((1 - β - evalProba
            (Set.Ioi (valueAtRiskFunctional β (fstMarginalProba P))) (fstMarginalProba P)) /
            ((1 - β) * evalProba {valueAtRiskFunctional β (fstMarginalProba P)}
              (fstMarginalProba P))) •
          (((P : Measure (ℝ × ℝ)).restrict
            ({valueAtRiskFunctional β (fstMarginalProba P)} ×ˢ Set.univ)).map Prod.snd) :=
  rfl

/-- `covarCondMeasure β P` is a probability measure whenever `0 < β < 1`. -/
lemma isProbabilityMeasure_covarCondMeasure {β : ℝ} (h0 : 0 < β) (h1 : β < 1)
    (P : ProbabilityMeasure (ℝ × ℝ)) :
    IsProbabilityMeasure (covarCondMeasure β P) := by
  refine ⟨?_⟩
  let PX := fstMarginalProba P
  let v := valueAtRiskFunctional β PX
  have h1β : 0 < 1 - β := sub_pos.mpr h1
  have hcdf_ge : β ≤ (PX : Measure ℝ).real (Set.Iic v) := by
    have hq := (Measure.quantile_le_iff (PX : Measure ℝ) h0 h1).mp
      (valueAtRiskFunctional_eq_quantile β PX).symm.le
    rwa [cdf_eq_real] at hq
  have hcdf_lt : (PX : Measure ℝ).real (Set.Iio v) ≤ β := by
    let xn : ℕ → ℝ := fun n ↦ v - 1 / ((n : ℝ) + 1)
    have hmono : Monotone (fun n : ℕ ↦ Set.Iic (xn n)) := by
      intro m n hmn
      refine Set.Iic_subset_Iic.mpr ?_
      dsimp [xn]
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by gcongr)
      linarith
    have hunion : (⋃ n : ℕ, Set.Iic (xn n)) = Set.Iio v := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_Iio]
      constructor
      · rintro ⟨n, hxn⟩
        have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
        dsimp [xn] at hxn
        linarith
      · intro hxv
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (v - x))
        refine ⟨n, ?_⟩
        dsimp [xn]
        have h1 : 1 / ((n : ℝ) + 1) ≤ v - x := by
          rw [div_le_iff₀ (by positivity)]
          have h2 : 1 < (n : ℝ) * (v - x) := (div_lt_iff₀ (sub_pos.mpr hxv)).mp hn
          nlinarith [sub_pos.mpr hxv]
        linarith
    have ht_enn : Tendsto (fun n : ℕ ↦ (PX : Measure ℝ) (Set.Iic (xn n)))
        atTop (𝓝 ((PX : Measure ℝ) (Set.Iio v))) := by
      rw [← hunion]
      exact tendsto_measure_iUnion_atTop hmono
    have ht : Tendsto (fun n : ℕ ↦ (PX : Measure ℝ).real (Set.Iic (xn n)))
        atTop (𝓝 ((PX : Measure ℝ).real (Set.Iio v))) :=
      (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht_enn
    refine le_of_tendsto' ht fun n ↦ ?_
    have hx_lt : xn n < (PX : Measure ℝ).quantile β := by
      rw [← valueAtRiskFunctional_eq_quantile]
      change v - 1 / ((n : ℝ) + 1) < v
      exact sub_lt_self v (by positivity)
    have hlt := (Measure.lt_quantile_iff (PX : Measure ℝ) h0 h1).mp hx_lt
    rw [cdf_eq_real] at hlt
    exact hlt.le
  have hIoi_eq : evalProba (Set.Ioi v) PX = 1 - (PX : Measure ℝ).real (Set.Iic v) := by
    rw [evalProba_apply, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  have hIic_split : (PX : Measure ℝ).real (Set.Iic v) =
      (PX : Measure ℝ).real (Set.Iio v) + evalProba {v} PX := by
    rw [evalProba_apply, ← measureReal_union
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ (Set.mem_singleton_iff.mp h2 ▸ h1).ne rfl)
      (measurableSet_singleton v), Set.Iio_union_right]
  have hnum_nonneg : 0 ≤ 1 - β - evalProba (Set.Ioi v) PX := by linarith
  have hnum_le : 1 - β - evalProba (Set.Ioi v) PX ≤ evalProba {v} PX := by linarith
  have hm1 : (((P : Measure (ℝ × ℝ)).restrict (Set.Ioi v ×ˢ Set.univ)).map Prod.snd) Set.univ =
      ENNReal.ofReal (evalProba (Set.Ioi v) PX) := by
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      evalProba_fstMarginalProba measurableSet_Ioi P, evalProba_apply,
      Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hm2 : (((P : Measure (ℝ × ℝ)).restrict ({v} ×ˢ Set.univ)).map Prod.snd) Set.univ =
      ENNReal.ofReal (evalProba {v} PX) := by
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      evalProba_fstMarginalProba (measurableSet_singleton v) P, evalProba_apply,
      Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  change (covarCondMeasure β P) Set.univ = 1
  rw [covarCondMeasure]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  change ENNReal.ofReal (1 - β)⁻¹ *
      (((P : Measure (ℝ × ℝ)).restrict (Set.Ioi v ×ˢ Set.univ)).map Prod.snd) Set.univ +
    ENNReal.ofReal ((1 - β - evalProba (Set.Ioi v) PX) / ((1 - β) * evalProba {v} PX)) *
      (((P : Measure (ℝ × ℝ)).restrict ({v} ×ˢ Set.univ)).map Prod.snd) Set.univ = 1
  rw [hm1, hm2, ← ENNReal.ofReal_mul (inv_nonneg.mpr h1β.le),
    ← ENNReal.ofReal_mul (div_nonneg hnum_nonneg
      (mul_nonneg h1β.le (evalProba_nonneg {v} PX))),
    ← ENNReal.ofReal_add
      (mul_nonneg (inv_nonneg.mpr h1β.le) (evalProba_nonneg (Set.Ioi v) PX))
      (mul_nonneg (div_nonneg hnum_nonneg (mul_nonneg h1β.le (evalProba_nonneg {v} PX)))
        (evalProba_nonneg {v} PX))]
  suffices hsum : (1 - β)⁻¹ * evalProba (Set.Ioi v) PX +
      (1 - β - evalProba (Set.Ioi v) PX) / ((1 - β) * evalProba {v} PX) * evalProba {v} PX = 1 by
    rw [hsum, ENNReal.ofReal_one]
  rcases eq_or_ne (evalProba {v} PX) 0 with heq0 | hne0
  · have hnum0 : 1 - β - evalProba (Set.Ioi v) PX = 0 := le_antisymm (heq0 ▸ hnum_le) hnum_nonneg
    rw [heq0, mul_zero, add_zero]
    have : evalProba (Set.Ioi v) PX = 1 - β := by linarith
    rw [this, inv_mul_cancel₀ h1β.ne']
  · field_simp [h1β.ne', hne0]
    ring

/-- The discontinuity-corrected CoVaR/CoES conditional distribution map
$\eta : \mathcal{P}(\mathbb{R}^2) \to \mathcal{P}(\mathbb{R})$ (Example 3.7,
lines 568–574, following Fissler & Hoga 2021, Remark C.1). For $\beta \in (0, 1)$, it returns the
exact upper-tail conditional distribution given $X \succcurlyeq \mathrm{VaR}_\beta(X)$ with
$0/0 = 0$; outside $(0, 1)$ it defaults to $\delta_0$. -/
@[expose] noncomputable def covarCondDist (β : ℝ) (P : ProbabilityMeasure (ℝ × ℝ)) :
    ProbabilityMeasure ℝ :=
  if h : 0 < β ∧ β < 1 then
    ⟨covarCondMeasure β P, isProbabilityMeasure_covarCondMeasure h.1 h.2 P⟩
  else
    ⟨Measure.dirac 0, inferInstance⟩

/-- Definitional unfolding of `covarCondDist`. -/
theorem covarCondDist_def (β : ℝ) (P : ProbabilityMeasure (ℝ × ℝ)) :
    covarCondDist β P =
      if h : 0 < β ∧ β < 1 then
        ⟨covarCondMeasure β P, isProbabilityMeasure_covarCondMeasure h.1 h.2 P⟩
      else
        ⟨Measure.dirac 0, inferInstance⟩ :=
  rfl

/-- Evaluation formula for `covarCondDist β P` on any Borel set `B : Set ℝ` for `β ∈ (0, 1)`
(Example 3.7, lines 568–573). -/
theorem evalProba_covarCondDist {β : ℝ} (h0 : 0 < β) (h1 : β < 1)
    (P : ProbabilityMeasure (ℝ × ℝ)) {B : Set ℝ} (hB : MeasurableSet B) :
    evalProba B (covarCondDist β P) =
      (1 - β)⁻¹ *
        (evalProba (Set.Ioi (valueAtRiskFunctional β (fstMarginalProba P)) ×ˢ B) P +
          (1 - β - evalProba (Set.Ioi (valueAtRiskFunctional β (fstMarginalProba P)))
            (fstMarginalProba P)) *
          evalProba ({valueAtRiskFunctional β (fstMarginalProba P)} ×ˢ B) P /
          evalProba {valueAtRiskFunctional β (fstMarginalProba P)} (fstMarginalProba P)) := by
  have hβ : 0 < β ∧ β < 1 := ⟨h0, h1⟩
  have h1β : 0 < 1 - β := sub_pos.mpr h1
  let PX := fstMarginalProba P
  let v := valueAtRiskFunctional β PX
  have hcdf_ge : β ≤ (PX : Measure ℝ).real (Set.Iic v) := by
    have hq := (Measure.quantile_le_iff (PX : Measure ℝ) h0 h1).mp
      (valueAtRiskFunctional_eq_quantile β PX).symm.le
    rwa [cdf_eq_real] at hq
  have hIoi_eq : evalProba (Set.Ioi v) PX = 1 - (PX : Measure ℝ).real (Set.Iic v) := by
    rw [evalProba_apply, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  have hnum_nonneg : 0 ≤ 1 - β - evalProba (Set.Ioi v) PX := by linarith
  have hcoe : (covarCondDist β P : Measure ℝ) = covarCondMeasure β P := by
    rw [covarCondDist]
    exact congrArg (fun Q : ProbabilityMeasure ℝ ↦ (Q : Measure ℝ))
      (dite_eq_left (α := ProbabilityMeasure ℝ) hβ)
  rw [evalProba_apply, hcoe]
  rw [covarCondMeasure]
  have hm1 : (((P : Measure (ℝ × ℝ)).restrict (Set.Ioi v ×ˢ Set.univ)).map Prod.snd).real B =
      evalProba (Set.Ioi v ×ˢ B) P := by
    rw [Measure.real_def, Measure.map_apply measurable_snd hB,
      Measure.restrict_apply (hB.preimage measurable_snd), ← Measure.real_def, evalProba_apply]
    congr 1
    ext ⟨x, y⟩
    simp [and_comm]
  have hm2 : (((P : Measure (ℝ × ℝ)).restrict ({v} ×ˢ Set.univ)).map Prod.snd).real B =
      evalProba ({v} ×ˢ B) P := by
    rw [Measure.real_def, Measure.map_apply measurable_snd hB,
      Measure.restrict_apply (hB.preimage measurable_snd), ← Measure.real_def, evalProba_apply]
    congr 1
    ext ⟨x, y⟩
    simp [and_comm]
  have hfin1 : (ENNReal.ofReal (1 - β)⁻¹ •
      (((P : Measure (ℝ × ℝ)).restrict (Set.Ioi v ×ˢ Set.univ)).map Prod.snd)) B ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hfin2 : (ENNReal.ofReal ((1 - β - evalProba (Set.Ioi v) PX) /
      ((1 - β) * evalProba {v} PX)) •
      (((P : Measure (ℝ × ℝ)).restrict ({v} ×ˢ Set.univ)).map Prod.snd)) B ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [Measure.real_def, FunLike.coe_add, Pi.add_apply, ENNReal.toReal_add hfin1 hfin2,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr h1β.le), ← Measure.real_def, hm1,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg hnum_nonneg
      (mul_nonneg h1β.le (evalProba_nonneg {v} PX))),
    ← Measure.real_def, hm2, div_eq_mul_inv, mul_inv]
  ring

private noncomputable def sliceProbaMeasure (B : Set ℝ) (P : ProbabilityMeasure (ℝ × ℝ)) :
    Measure ℝ :=
  if 0 < evalProba (Set.univ ×ˢ B) P then
    ENNReal.ofReal (evalProba (Set.univ ×ˢ B) P)⁻¹ •
      (((P : Measure (ℝ × ℝ)).restrict (Set.univ ×ˢ B)).map Prod.fst)
  else
    Measure.dirac 0

private lemma isProbabilityMeasure_sliceProbaMeasure (B : Set ℝ)
    (P : ProbabilityMeasure (ℝ × ℝ)) :
    IsProbabilityMeasure (sliceProbaMeasure B P) := by
  refine ⟨?_⟩
  dsimp only [sliceProbaMeasure]
  split_ifs with hpos
  · rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real_def,
      ← evalProba_apply, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]
  · exact measure_univ

private noncomputable def sliceProba (B : Set ℝ)
    (P : ProbabilityMeasure (ℝ × ℝ)) : ProbabilityMeasure ℝ :=
  ⟨sliceProbaMeasure B P, isProbabilityMeasure_sliceProbaMeasure B P⟩

private lemma evalProba_sliceProba (B : Set ℝ)
    (P : ProbabilityMeasure (ℝ × ℝ)) {C : Set ℝ} (hC : MeasurableSet C) :
    evalProba C (sliceProba B P) =
      if 0 < evalProba (Set.univ ×ˢ B) P then
        evalProba (C ×ˢ B) P / evalProba (Set.univ ×ˢ B) P
      else
        (Measure.dirac (0 : ℝ)).real C := by
  rw [evalProba_apply]
  change (sliceProbaMeasure B P).real C = _
  dsimp only [sliceProbaMeasure]
  split_ifs with hpos
  · rw [Measure.real_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le),
      Measure.map_apply measurable_fst hC,
      Measure.restrict_apply (hC.preimage measurable_fst),
      ← Measure.real_def, evalProba_apply, div_eq_inv_mul]
    congr 2
    ext ⟨x, y⟩
    simp
  · rfl

private lemma measurable_sliceProba {B : Set ℝ} (hB : MeasurableSet B) :
    Measurable (sliceProba B) := by
  rw [measurable_probabilityMeasure_iff_forall_evalProba]
  intro C hC
  have heq : (fun P : ProbabilityMeasure (ℝ × ℝ) ↦ evalProba C (sliceProba B P)) =
      fun P : ProbabilityMeasure (ℝ × ℝ) ↦
        if 0 < evalProba (Set.univ ×ˢ B) P then
          evalProba (C ×ˢ B) P / evalProba (Set.univ ×ˢ B) P
        else
          (Measure.dirac (0 : ℝ)).real C :=
    funext fun P ↦ evalProba_sliceProba B P hC
  rw [heq]
  exact ((measurable_evalProba (hC.prod hB)).div
    (measurable_evalProba (MeasurableSet.univ.prod hB))).piecewise
    (measurableSet_lt measurable_const (measurable_evalProba (MeasurableSet.univ.prod hB)))
    measurable_const

private lemma evalProba_prod_eq_mul_sliceProba (B : Set ℝ)
    (P : ProbabilityMeasure (ℝ × ℝ)) {C : Set ℝ} (hC : MeasurableSet C) :
    evalProba (C ×ˢ B) P = evalProba (Set.univ ×ˢ B) P * evalProba C (sliceProba B P) := by
  rw [evalProba_sliceProba B P hC]
  split_ifs with hpos
  · exact (mul_div_cancel₀ _ hpos.ne').symm
  · push Not at hpos
    have h0 : evalProba (Set.univ ×ˢ B) P = 0 :=
      le_antisymm hpos (evalProba_nonneg (Set.univ ×ˢ B) P)
    have hle : evalProba (C ×ˢ B) P ≤ evalProba (Set.univ ×ˢ B) P := by
      rw [evalProba_apply, evalProba_apply]
      exact measureReal_mono (Set.prod_mono (Set.subset_univ C) Subset.rfl)
    rw [h0, zero_mul]
    exact le_antisymm (h0 ▸ hle) (evalProba_nonneg (C ×ˢ B) P)

private lemma measurable_evalProba_prod_threshold_Ioi {S : Set (ProbabilityMeasure (ℝ × ℝ))}
    {T : ↥S → ℝ} (hT : Measurable T) {B : Set ℝ} (hB : MeasurableSet B) :
    Measurable (fun P : ↥S ↦ evalProba (Set.Ioi (T P) ×ˢ B) P.1) := by
  have heq : (fun P : ↥S ↦ evalProba (Set.Ioi (T P) ×ˢ B) P.1) =
      fun P : ↥S ↦
        evalProba (Set.univ ×ˢ B) P.1 *
          ((sliceProba B P.1 : Measure ℝ).real (Set.Ioi (T P))) := by
    ext P
    rw [evalProba_prod_eq_mul_sliceProba B P.1 measurableSet_Ioi, evalProba_apply (Set.Ioi (T P))]
  rw [heq]
  exact (measurable_evalProba_subtype (MeasurableSet.univ.prod hB)).mul
    (measurable_measureReal_Ioi_of_measurable
      ((measurable_sliceProba hB).comp measurable_subtype_coe) hT)

private lemma measurable_evalProba_prod_threshold_singleton
    {S : Set (ProbabilityMeasure (ℝ × ℝ))}
    {T : ↥S → ℝ} (hT : Measurable T) {B : Set ℝ} (hB : MeasurableSet B) :
    Measurable (fun P : ↥S ↦ evalProba ({T P} ×ˢ B) P.1) := by
  have heq : (fun P : ↥S ↦ evalProba ({T P} ×ˢ B) P.1) =
      fun P : ↥S ↦
        evalProba (Set.univ ×ˢ B) P.1 *
          ((sliceProba B P.1 : Measure ℝ).real {T P}) := by
    ext P
    rw [evalProba_prod_eq_mul_sliceProba B P.1 (measurableSet_singleton _), evalProba_apply {T P}]
  rw [heq]
  exact (measurable_evalProba_subtype (MeasurableSet.univ.prod hB)).mul
    (measurable_measureReal_singleton_of_measurable
      ((measurable_sliceProba hB).comp measurable_subtype_coe) hT)

/-- **Measurability of the CoVaR/CoES conditioning map (Example 3.7, line 575).**
For any $\beta \in (0, 1)$ and any subfamilies `S₂ : Set (ProbabilityMeasure (ℝ × ℝ))` and
`S₁ : Set (ProbabilityMeasure ℝ)` with `∀ P ∈ S₂, covarCondDist β P ∈ S₁`, the induced map
`P ↦ ⟨covarCondDist β P.1, hmem P.1 P.2⟩` is measurable for the trace Giry $\sigma$-algebras. -/
theorem measurable_covarCondDist {β : ℝ} (h0 : 0 < β) (h1 : β < 1)
    {S₂ : Set (ProbabilityMeasure (ℝ × ℝ))} {S₁ : Set (ProbabilityMeasure ℝ)}
    (hmem : ∀ P ∈ S₂, covarCondDist β P ∈ S₁) :
    Measurable (fun P : ↥S₂ ↦ (⟨covarCondDist β P.1, hmem P.1 P.2⟩ : ↥S₁)) := by
  rw [measurable_subtype_probabilityMeasure_iff_forall_evalProba]
  intro B hB
  let v : ↥S₂ → ℝ := fun P ↦ valueAtRiskFunctional β (fstMarginalProba P.1)
  have hv : Measurable v :=
    (measurable_valueAtRiskFunctional β).comp
      (measurable_fstMarginalProba.comp measurable_subtype_coe)
  have hPX_meas : Measurable (fun P : ↥S₂ ↦ fstMarginalProba P.1) :=
    measurable_fstMarginalProba.comp measurable_subtype_coe
  have hpX_gt : Measurable (fun P : ↥S₂ ↦ evalProba (Set.Ioi (v P)) (fstMarginalProba P.1)) := by
    simpa only [evalProba_apply] using measurable_measureReal_Ioi_of_measurable hPX_meas hv
  have hpX_eq : Measurable (fun P : ↥S₂ ↦ evalProba {v P} (fstMarginalProba P.1)) := by
    simpa only [evalProba_apply] using measurable_measureReal_singleton_of_measurable hPX_meas hv
  have heq : (fun P : ↥S₂ ↦ evalProba B (covarCondDist β P.1)) =
      fun P : ↥S₂ ↦
        (1 - β)⁻¹ *
          (evalProba (Set.Ioi (v P) ×ˢ B) P.1 +
            (1 - β - evalProba (Set.Ioi (v P)) (fstMarginalProba P.1)) *
            evalProba ({v P} ×ˢ B) P.1 /
            evalProba {v P} (fstMarginalProba P.1)) :=
    funext fun P ↦ evalProba_covarCondDist h0 h1 P.1 hB
  rw [heq]
  refine measurable_const.mul
    ((measurable_evalProba_prod_threshold_Ioi hv hB).add
      (((measurable_const.sub hpX_gt).mul
        (measurable_evalProba_prod_threshold_singleton hv hB)).div hpX_eq))

/-- Conditional Value at Risk $\mathrm{CoVaR}_{\alpha, \beta}(\mathrm{P}_{X,Y}) =
\mathrm{VaR}_\alpha(\eta(\mathrm{P}_{X,Y}))$ (Example 3.7, line 562). -/
@[expose] noncomputable def coVaRFunctional (α β : ℝ) (P : ProbabilityMeasure (ℝ × ℝ)) : ℝ :=
  valueAtRiskFunctional α (covarCondDist β P)

/-- Definitional unfolding of `coVaRFunctional`. -/
theorem coVaRFunctional_def (α β : ℝ) :
    coVaRFunctional α β =
      fun P : ProbabilityMeasure (ℝ × ℝ) ↦ valueAtRiskFunctional α (covarCondDist β P) :=
  rfl

/-- Evaluation formula for `coVaRFunctional`. -/
@[simp, grind =]
theorem coVaRFunctional_apply (α β : ℝ) (P : ProbabilityMeasure (ℝ × ℝ)) :
    coVaRFunctional α β P = valueAtRiskFunctional α (covarCondDist β P) :=
  rfl

/-- Trace-Giry measurability of `coVaRFunctional α β` on any subfamily `S₂` for `β ∈ (0, 1)`
(Example 3.7, line 563). -/
@[fun_prop]
theorem measurable_coVaRFunctional (α : ℝ) {β : ℝ} (h0 : 0 < β) (h1 : β < 1)
    (S₂ : Set (ProbabilityMeasure (ℝ × ℝ))) :
    Measurable (fun P : ↥S₂ ↦ coVaRFunctional α β P.1) :=
  (measurable_valueAtRiskFunctional_subtype Set.univ α).comp
    (measurable_covarCondDist h0 h1 fun _ _ ↦ Set.mem_univ _)

/-- Conditional Expected Shortfall $\mathrm{CoES}_{\alpha, \beta}(\mathrm{P}_{X,Y}) =
\mathrm{ES}_\alpha(\eta(\mathrm{P}_{X,Y}))$ (Example 3.7, line 562). -/
@[expose] noncomputable def coESFunctional (α β : ℝ) (P : ProbabilityMeasure (ℝ × ℝ)) : ℝ :=
  upperExpectedShortfallFunctional α (covarCondDist β P)

/-- Definitional unfolding of `coESFunctional`. -/
theorem coESFunctional_def (α β : ℝ) :
    coESFunctional α β =
      fun P : ProbabilityMeasure (ℝ × ℝ) ↦ upperExpectedShortfallFunctional α (covarCondDist β P) :=
  rfl

/-- Evaluation formula for `coESFunctional`. -/
@[simp, grind =]
theorem coESFunctional_apply (α β : ℝ) (P : ProbabilityMeasure (ℝ × ℝ)) :
    coESFunctional α β P = upperExpectedShortfallFunctional α (covarCondDist β P) :=
  rfl

/-- Trace-Giry measurability of `coESFunctional α β` on any subfamily `S₂` with
`covarCondDist β '' S₂ ⊆ weightedQuantileProbaSet (cvarSpectrum α)` for `α, β ∈ (0, 1)`
(Example 3.7, line 563). -/
theorem measurable_coESFunctional_of_mem_weightedQuantile {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) {S₂ : Set (ProbabilityMeasure (ℝ × ℝ))}
    (hmem : ∀ P ∈ S₂, covarCondDist β P ∈ weightedQuantileProbaSet (cvarSpectrum α)) :
    Measurable (fun P : ↥S₂ ↦ coESFunctional α β P.1) :=
  (measurable_upperExpectedShortfallFunctional hα0 hα1 Subset.rfl).comp
    (measurable_covarCondDist hβ0 hβ1 hmem)

/-- Trace-Giry measurability of `coESFunctional α β` on any subfamily `S₂` with
`covarCondDist β '' S₂ ⊆ integrableProbaSet ℝ` for `α, β ∈ (0, 1)`
(Example 3.7, line 563). -/
@[fun_prop]
theorem measurable_coESFunctional {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) {S₂ : Set (ProbabilityMeasure (ℝ × ℝ))}
    (hmem : ∀ P ∈ S₂, covarCondDist β P ∈ integrableProbaSet ℝ) :
    Measurable (fun P : ↥S₂ ↦ coESFunctional α β P.1) :=
  measurable_coESFunctional_of_mem_weightedQuantile hα0 hα1 hβ0 hβ1 fun P hP ↦
    integrableProbaSet_subset_weightedQuantileProbaSet (isRegulatedWeight_cvarSpectrum hα1)
      (hmem P hP)

/-- Extended-real Conditional Expected Shortfall $\mathrm{CoES}_{\alpha, \beta}(\mathrm{P}_{X,Y}) =
\mathrm{ES}_\alpha(\eta(\mathrm{P}_{X,Y})) \in \overline{\mathbb{R}}$
(Example 3.7, line 562). -/
@[expose] noncomputable def erealCoESFunctional (α β : ℝ)
    (P : ProbabilityMeasure (ℝ × ℝ)) : EReal :=
  erealUpperExpectedShortfallFunctional α (covarCondDist β P)

/-- Definitional unfolding of `erealCoESFunctional`. -/
theorem erealCoESFunctional_def (α β : ℝ) :
    erealCoESFunctional α β = fun P : ProbabilityMeasure (ℝ × ℝ) ↦
      erealUpperExpectedShortfallFunctional α (covarCondDist β P) :=
  rfl

/-- Evaluation formula for `erealCoESFunctional`. -/
@[simp, grind =]
theorem erealCoESFunctional_apply (α β : ℝ) (P : ProbabilityMeasure (ℝ × ℝ)) :
    erealCoESFunctional α β P = erealUpperExpectedShortfallFunctional α (covarCondDist β P) :=
  rfl

/-- Trace-Giry measurability of `erealCoESFunctional α β` on any subfamily `S₂` for `α, β ∈ (0, 1)`
(Example 3.7, line 563). -/
@[fun_prop]
theorem measurable_erealCoESFunctional {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (S₂ : Set (ProbabilityMeasure (ℝ × ℝ))) :
    Measurable (fun P : ↥S₂ ↦ erealCoESFunctional α β P.1) := by
  let j : ProbabilityMeasure ℝ → ↥(Set.univ : Set (ProbabilityMeasure ℝ)) :=
    fun P ↦ ⟨P, Set.mem_univ P⟩
  have hj : Measurable j := by
    rintro U ⟨V, hV, rfl⟩
    exact hV
  have h1 : Measurable (fun P : ProbabilityMeasure ℝ ↦
      erealUpperExpectedShortfallFunctional α P) :=
    (measurable_erealUpperExpectedShortfallFunctional hα0 hα1 Set.univ).comp hj
  have h2 : Measurable (fun P : ↥S₂ ↦ covarCondDist β P.1) :=
    measurable_subtype_coe.comp (measurable_covarCondDist hβ0 hβ1 fun _ _ ↦ Set.mem_univ _)
  exact h1.comp h2

end CoVaRAndCoES

/-! ### Section 4: Continuity of statistical functionals (lines 579–591) -/

section ContinuityRemark

/-- **Weak continuity implies trace-Giry measurability (lines 580–582).** On any Borel subset
`O ⊆ EuclideanSpace ℝ (Fin d)` and any subfamily `S : Set (ProbabilityMeasure ↥O)`, a functional
`T : ↥S → ℝ` that is continuous with respect to the topology of weak convergence is measurable
for the trace Giry $\sigma$-algebra on `↥S`. -/
theorem measurable_of_continuous_weakBorel {d : ℕ} {O : Set (EuclideanSpace ℝ (Fin d))}
    (hO : MeasurableSet O) (S : Set (ProbabilityMeasure ↥O)) {T : ↥S → ℝ}
    (hT : Continuous T) :
    Measurable T := by
  have : BorelSpace ↥S := traceGiry_eq_weakBorel_euclidean hO S
  exact hT.measurable

/-- **Weak continuity characterization for interior quantiles (line 583, van der Vaart
Lemma 21.2).** For any `P₀ : ProbabilityMeasure ℝ` and `α ∈ (0, 1)`, `valueAtRiskFunctional α`
is weakly continuous at `P₀` if and only if `(P₀ : Measure ℝ).quantile α =
(P₀ : Measure ℝ).upperQuantile α`. -/
theorem quantile_weakContinuousAt_iff (P₀ : ProbabilityMeasure ℝ) {α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) :
    ContinuousAt (valueAtRiskFunctional α) P₀ ↔
      (P₀ : Measure ℝ).quantile α = (P₀ : Measure ℝ).upperQuantile α := by
  have heq : valueAtRiskFunctional α = fun P : ProbabilityMeasure ℝ ↦ (P : Measure ℝ).quantile α :=
    funext (valueAtRiskFunctional_eq_quantile α)
  rw [heq]
  exact P₀.continuousAt_quantile_iff_eq_upperQuantile h0 h1

end ContinuityRemark

end Papers.arxiv_2203_08635
