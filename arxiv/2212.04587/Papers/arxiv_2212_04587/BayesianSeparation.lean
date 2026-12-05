module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Pilosov, Carlos
   del-Castillo-Negrete, Tian Yu Yen, Troy Butler, Clint Dawson, "Parameter Estimation with
   Maximal Updated Densities", arXiv:2212.04587 (v1), https://arxiv.org/abs/2212.04587, DOI:
   https://doi.org/10.1016/j.cma.2023.115906. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Count
public import Papers.arxiv_2212_04587.DataConsistent

/-!
# Separation Between Data-Consistent Updated Measures and Bayesian Posteriors

Formalization of the structural comparison between the data-consistent updated density and the
classical Bayesian posterior in
Sections 2.1.2 and 2.2 of M. Pilosov, C. del-Castillo-Negrete, T. Yu Yen, T. Butler, and
C. Dawson, *Parameter Estimation with Maximal Updated Densities* (`arXiv:2212.04587`).

On a non-trivial parameter space `Bool × Bool` and data space `Bool` equipped with counting
measures, we construct a quantity-of-interest map `sepQ (a, b) = a && b` having fibers of
different cardinalities (`3` over `false` and `1` over `true`), a uniform initial/prior density
`sepInitPrior = 1 / 4`, and a non-uniform predictable observed density `sepObsDensity`. Under
standard Lean axioms:

1. `Papers.arxiv_2212_04587.sepUpdatedMeasure_isDataConsistentPullback` proves that the
   data-consistent updated measure `dciUpdatedMeasure` pushes forward to the observed measure.
2. `Papers.arxiv_2212_04587.sepBayesianPosterior_not_isDataConsistentPullback` proves that the
   Bayesian posterior `bayesianPosterior` with identical prior (`π_prior = π_init`) and exact
   data-likelihood (`likelihood = π_obs ∘ Q`) assigns pushforward mass `1 / 2` to `{true}` rather
   than `3 / 4`, hence fails to solve the Stochastic Inverse Problem.
3. `Papers.arxiv_2212_04587.exists_bayesianPosterior_map_ne_observed` packages this witness into
   an existential separation theorem on `[Nontrivial]` parameter and data spaces under full
   predictability and probability-measure hypotheses.

## Main declarations

- `Papers.arxiv_2212_04587.sepQ`, `Papers.arxiv_2212_04587.sepInitPrior`,
  `Papers.arxiv_2212_04587.sepObsDensity`, `Papers.arxiv_2212_04587.sepPredDensity`.
- `Papers.arxiv_2212_04587.sepUpdatedMeasure_isDataConsistentPullback`.
- `Papers.arxiv_2212_04587.sepBayesianPosterior_not_isDataConsistentPullback`.
- `Papers.arxiv_2212_04587.exists_bayesianPosterior_map_ne_observed`.

## Source correspondence

* `main.tex`, Sections 2.1.2 and 2.2:
  - Data-consistent pullback vs. Bayesian posterior pushforward discrepancy under non-constant
    contour volume: `sepUpdatedMeasure_isDataConsistentPullback`,
    `sepBayesianPosterior_not_isDataConsistentPullback`,
    `exists_bayesianPosterior_map_ne_observed`.
-/

public section

namespace Papers.arxiv_2212_04587

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal

noncomputable section

section BayesianSeparationWitness

/-- Quantity-of-interest map `(a, b) ↦ a && b` on `Bool × Bool`, with fibers of sizes `3` and
`1`. -/
@[expose] def sepQ (p : Bool × Bool) : Bool :=
  p.1 && p.2

lemma sepQ_def : sepQ = fun p : Bool × Bool ↦ p.1 && p.2 :=
  rfl

@[simp, grind =]
lemma sepQ_apply (p : Bool × Bool) : sepQ p = (p.1 && p.2) :=
  rfl

/-- Uniform initial and prior density `1 / 4` on `Bool × Bool` with respect to `Measure.count`. -/
@[expose] def sepInitPrior (_ : Bool × Bool) : ℝ≥0∞ :=
  1 / 4

lemma sepInitPrior_def : sepInitPrior = fun _ : Bool × Bool ↦ (1 / 4 : ℝ≥0∞) :=
  rfl

@[simp, grind =]
lemma sepInitPrior_apply (p : Bool × Bool) : sepInitPrior p = 1 / 4 :=
  rfl

/-- Non-uniform observed density on `Bool` (`3 / 4` at `true`, `1 / 4` at `false`). -/
@[expose] def sepObsDensity (b : Bool) : ℝ≥0∞ :=
  if b then 3 / 4 else 1 / 4

lemma sepObsDensity_def : sepObsDensity = fun b : Bool ↦ if b then 3 / 4 else 1 / 4 :=
  rfl

@[simp, grind =]
lemma sepObsDensity_apply (b : Bool) : sepObsDensity b = if b then 3 / 4 else 1 / 4 :=
  rfl

/-- Predicted density of `sepQ` under `sepInitPrior` (`1 / 4` at `true`, `3 / 4` at `false`). -/
@[expose] def sepPredDensity (b : Bool) : ℝ≥0∞ :=
  if b then 1 / 4 else 3 / 4

lemma sepPredDensity_def : sepPredDensity = fun b : Bool ↦ if b then 1 / 4 else 3 / 4 :=
  rfl

@[simp, grind =]
lemma sepPredDensity_apply (b : Bool) : sepPredDensity b = if b then 1 / 4 else 3 / 4 :=
  rfl

private lemma lintegral_bool_prod (f : Bool × Bool → ℝ≥0∞) :
    ∫⁻ p : Bool × Bool, f p ∂Measure.count =
      f (false, false) + f (false, true) + f (true, false) + f (true, true) := by
  rw [lintegral_count]
  simp only [tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool]
  ac_rfl

private lemma lintegral_bool (f : Bool → ℝ≥0∞) :
    ∫⁻ b : Bool, f b ∂Measure.count = f false + f true := by
  rw [lintegral_count]
  simp only [tsum_fintype, Fintype.sum_bool]
  rw [add_comm]

private lemma sep_three_four_eq : (3 / 4 : ℝ≥0∞) = (((3 / 4 : ℝ≥0) : ℝ≥0∞)) := by
  rw [ENNReal.coe_div (by norm_num)]
  rfl

private lemma sep_four_inv_eq : (4⁻¹ : ℝ≥0∞) = (((4⁻¹ : ℝ≥0) : ℝ≥0∞)) := by
  rw [ENNReal.coe_inv (by norm_num)]
  rfl

private lemma sep_quarter_add_three_quarter : (4⁻¹ : ℝ≥0∞) + 3 / 4 = 1 := by
  rw [sep_three_four_eq, sep_four_inv_eq, ← ENNReal.coe_add, ← ENNReal.coe_one, ENNReal.coe_inj]
  norm_num

private lemma sep_three_quarter_sum : (4⁻¹ : ℝ≥0∞) + 4⁻¹ + 4⁻¹ = 3 / 4 := by
  rw [sep_three_four_eq, sep_four_inv_eq, ← ENNReal.coe_add, ← ENNReal.coe_add, ENNReal.coe_inj]
  norm_num

private lemma sep_four_quarters : (4⁻¹ : ℝ≥0∞) + 4⁻¹ + 4⁻¹ + 4⁻¹ = 1 := by
  rw [sep_three_quarter_sum, add_comm, sep_quarter_add_three_quarter]

private lemma sep_evidence_eq :
    (4⁻¹ * 4⁻¹ + 4⁻¹ * 4⁻¹ + 4⁻¹ * 4⁻¹ + 4⁻¹ * (3 / 4) : ℝ≥0∞) = 3 / 8 := by
  rw [sep_three_four_eq, sep_four_inv_eq,
    show (3 / 8 : ℝ≥0∞) = (((3 / 8 : ℝ≥0) : ℝ≥0∞)) by rw [ENNReal.coe_div (by norm_num)]; rfl]
  norm_cast
  norm_num

private lemma sep_num_eq : (4⁻¹ * (3 / 4) : ℝ≥0∞) = 3 / 16 := by
  rw [sep_three_four_eq, sep_four_inv_eq,
    show (3 / 16 : ℝ≥0∞) = (((3 / 16 : ℝ≥0) : ℝ≥0∞)) by rw [ENNReal.coe_div (by norm_num)]; rfl]
  norm_cast
  norm_num

private lemma sep_ratio_eq : (3 / 16 : ℝ≥0∞) / (3 / 8) = 2⁻¹ := by
  rw [show (3 / 16 : ℝ≥0∞) = (((3 / 16 : ℝ≥0) : ℝ≥0∞)) by
      rw [ENNReal.coe_div (by norm_num)]; rfl,
    show (3 / 8 : ℝ≥0∞) = (((3 / 8 : ℝ≥0) : ℝ≥0∞)) by
      rw [ENNReal.coe_div (by norm_num)]; rfl,
    show (2⁻¹ : ℝ≥0∞) = (((2⁻¹ : ℝ≥0) : ℝ≥0∞)) by rw [ENNReal.coe_inv (by norm_num)]; rfl,
    ← ENNReal.coe_div (by norm_num), ENNReal.coe_inj]
  norm_num

private lemma sep_predicted_eq :
    dciPredictedMeasure sepQ (Measure.count.withDensity sepInitPrior) =
      Measure.count.withDensity sepPredDensity := by
  ext E hE
  rw [dciPredictedMeasure_apply _ _ (measurable_of_finite sepQ) hE,
    withDensity_apply _ (MeasurableSet.of_discrete),
    withDensity_apply _ hE, ← lintegral_indicator (MeasurableSet.of_discrete),
    ← lintegral_indicator hE, lintegral_bool_prod, lintegral_bool]
  by_cases hf : false ∈ E <;> by_cases ht : true ∈ E
  · rw [Set.indicator_of_mem (by simpa [sepQ] using hf),
      Set.indicator_of_mem (by simpa [sepQ] using hf),
      Set.indicator_of_mem (by simpa [sepQ] using hf),
      Set.indicator_of_mem (by simpa [sepQ] using ht),
      Set.indicator_of_mem hf, Set.indicator_of_mem ht]
    simp only [sepInitPrior_apply, sepPredDensity_apply, one_div, Bool.false_eq_true, ↓reduceIte]
    rw [sep_four_quarters, add_comm (3 / 4 : ℝ≥0∞), sep_quarter_add_three_quarter]
  · rw [Set.indicator_of_mem (by simpa [sepQ] using hf),
      Set.indicator_of_mem (by simpa [sepQ] using hf),
      Set.indicator_of_mem (by simpa [sepQ] using hf),
      Set.indicator_of_notMem (by simpa [sepQ] using ht),
      Set.indicator_of_mem hf, Set.indicator_of_notMem ht]
    simp only [sepInitPrior_apply, sepPredDensity_apply, one_div, Bool.false_eq_true, ↓reduceIte,
      add_zero]
    exact sep_three_quarter_sum
  · rw [Set.indicator_of_notMem (by simpa [sepQ] using hf),
      Set.indicator_of_notMem (by simpa [sepQ] using hf),
      Set.indicator_of_notMem (by simpa [sepQ] using hf),
      Set.indicator_of_mem (by simpa [sepQ] using ht),
      Set.indicator_of_notMem hf, Set.indicator_of_mem ht]
    simp only [sepInitPrior_apply, sepPredDensity_apply, one_div, ↓reduceIte, zero_add]
  · rw [Set.indicator_of_notMem (by simpa [sepQ] using hf),
      Set.indicator_of_notMem (by simpa [sepQ] using hf),
      Set.indicator_of_notMem (by simpa [sepQ] using hf),
      Set.indicator_of_notMem (by simpa [sepQ] using ht),
      Set.indicator_of_notMem hf, Set.indicator_of_notMem ht]
    simp only [add_zero]

private lemma sep_isPredictable : IsPredictable sepObsDensity sepPredDensity Measure.count := by
  rw [isPredictable_iff]
  refine ⟨3, by norm_num, ae_of_all _ fun b ↦ ?_⟩
  cases b
  · simp only [sepObsDensity_apply, sepPredDensity_apply, Bool.false_eq_true, ↓reduceIte, one_div]
    rw [sep_four_inv_eq, sep_three_four_eq, ← ENNReal.coe_mul, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe]
    push_cast
    norm_num
  · simp only [sepObsDensity_apply, sepPredDensity_apply, ↓reduceIte, one_div]
    rw [sep_four_inv_eq, sep_three_four_eq, ← ENNReal.coe_mul, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe]
    push_cast
    norm_num

private lemma sep_init_isProbabilityMeasure :
    IsProbabilityMeasure (Measure.count.withDensity sepInitPrior) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_bool_prod]
  simp only [sepInitPrior_apply, one_div]
  exact sep_four_quarters

private lemma sep_obs_isProbabilityMeasure :
    IsProbabilityMeasure (Measure.count.withDensity sepObsDensity) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_bool]
  simp only [sepObsDensity_apply, Bool.false_eq_true, ↓reduceIte, one_div]
  exact sep_quarter_add_three_quarter

private lemma sep_evidence_val :
    (∫⁻ p, sepInitPrior p * sepObsDensity (sepQ p) ∂Measure.count) = 3 / 8 := by
  rw [lintegral_bool_prod]
  simp only [sepInitPrior_apply, one_div, sepQ_apply, Bool.and_self, sepObsDensity_apply,
    Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.and_false]
  exact sep_evidence_eq

/-- Data-consistent updated measure solves the SIP on the `Bool × Bool` witness. -/
theorem sepUpdatedMeasure_isDataConsistentPullback :
    IsDataConsistentPullback sepQ (Measure.count.withDensity sepObsDensity)
      (dciUpdatedMeasure Measure.count sepQ sepInitPrior sepObsDensity sepPredDensity) := by
  refine dciUpdatedMeasure_map_eq Measure.count Measure.count sepQ
    sepInitPrior sepObsDensity sepPredDensity (Measure.count.withDensity sepObsDensity)
    (measurable_of_finite sepQ) (measurable_of_finite sepInitPrior)
    (measurable_of_finite sepObsDensity) (measurable_of_finite sepPredDensity)
    sep_predicted_eq rfl ?_ ?_
  · refine ae_of_all _ fun b ↦ ?_
    cases b
    · simp only [sepPredDensity_apply, Bool.false_eq_true, ↓reduceIte]
      exact ENNReal.div_ne_top (by norm_num) (by norm_num)
    · simp only [sepPredDensity_apply, ↓reduceIte, one_div]
      exact ENNReal.inv_ne_top.2 (by norm_num)
  · refine ae_of_all _ fun b ↦ ?_
    cases b <;> simp [sepPredDensity]

/-- Even when `π_prior = π_init` and `likelihood = π_obs ∘ Q` on the `Bool × Bool` witness,
the Bayesian posterior pushforward assigns mass `1 / 2` to `{true}` rather than `3 / 4`, hence
fails to be data-consistent. -/
theorem sepBayesianPosterior_not_isDataConsistentPullback :
    ¬ IsDataConsistentPullback sepQ (Measure.count.withDensity sepObsDensity)
      (bayesianPosterior Measure.count sepInitPrior (fun p ↦ sepObsDensity (sepQ p))) := by
  intro h
  have htrue := h.apply (measurable_of_finite sepQ) (measurableSet_singleton true)
  have hZ_pos : 0 < ∫⁻ p, sepInitPrior p * sepObsDensity (sepQ p) ∂Measure.count := by
    rw [sep_evidence_val]
    exact ENNReal.div_pos (by norm_num) (by norm_num)
  have hnum : (∫⁻ p in sepQ ⁻¹' {true}, sepInitPrior p * sepObsDensity (sepQ p) ∂Measure.count) =
      3 / 16 := by
    rw [← lintegral_indicator MeasurableSet.of_discrete, lintegral_bool_prod]
    rw [Set.indicator_of_notMem (by simp [sepQ]),
      Set.indicator_of_notMem (by simp [sepQ]),
      Set.indicator_of_notMem (by simp [sepQ]),
      Set.indicator_of_mem (by simp [sepQ])]
    simp only [zero_add, sepInitPrior_apply, one_div, sepQ_apply, Bool.and_self,
      sepObsDensity_apply, ↓reduceIte]
    exact sep_num_eq
  have hlhs : bayesianPosterior Measure.count sepInitPrior (fun p ↦ sepObsDensity (sepQ p))
      (sepQ ⁻¹' {true}) = 2⁻¹ := by
    rw [bayesianPosterior_apply_eq_div _ _ _ hZ_pos MeasurableSet.of_discrete, hnum,
      sep_evidence_val]
    exact sep_ratio_eq
  have hrhs : (Measure.count.withDensity sepObsDensity) {true} = 3 / 4 := by
    rw [withDensity_apply _ (measurableSet_singleton true),
      ← lintegral_indicator (measurableSet_singleton true), lintegral_bool]
    simp [sepObsDensity]
  rw [hlhs, hrhs] at htrue
  have hneq := congrArg ENNReal.toReal htrue
  simp only [ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_ofNat] at hneq
  norm_num at hneq

/-- Existential separation theorem on `[Nontrivial]` parameter and data spaces: even when
`π_prior = π_init`, `likelihood = π_obs ∘ Q`, the predicted measure has density `π_pred`,
`IsPredictable π_obs π_pred μD` holds, and the initial, observed, and Bayesian posterior measures
are all probability measures, `dciUpdatedMeasure` solves the Stochastic Inverse Problem while
`bayesianPosterior` does not. -/
theorem exists_bayesianPosterior_map_ne_observed :
    ∃ (μΛ : Measure (Bool × Bool)) (μD : Measure Bool) (P_obs : Measure Bool)
      (Q : Bool × Bool → Bool) (π_init π_prior likelihood : Bool × Bool → ℝ≥0∞)
      (π_obs π_pred : Bool → ℝ≥0∞),
      Nontrivial (Bool × Bool) ∧ Nontrivial Bool ∧
      π_prior = π_init ∧
      likelihood = (fun lam ↦ π_obs (Q lam)) ∧
      dciPredictedMeasure Q (μΛ.withDensity π_init) = μD.withDensity π_pred ∧
      P_obs = μD.withDensity π_obs ∧
      IsPredictable π_obs π_pred μD ∧
      IsProbabilityMeasure (μΛ.withDensity π_init) ∧
      IsProbabilityMeasure P_obs ∧
      IsProbabilityMeasure (bayesianPosterior μΛ π_prior likelihood) ∧
      IsDataConsistentPullback Q P_obs (dciUpdatedMeasure μΛ Q π_init π_obs π_pred) ∧
      (bayesianPosterior μΛ π_prior likelihood).map Q ≠ P_obs := by
  have hpost_prob : IsProbabilityMeasure
      (bayesianPosterior Measure.count sepInitPrior (fun p ↦ sepObsDensity (sepQ p))) := by
    refine isProbabilityMeasure_bayesianPosterior _ _ _ ?_ ?_
    · rw [sep_evidence_val]
      exact ENNReal.div_pos (by norm_num) (by norm_num)
    · rw [sep_evidence_val]
      exact ENNReal.div_ne_top (by norm_num) (by norm_num)
  exact ⟨Measure.count, Measure.count, Measure.count.withDensity sepObsDensity, sepQ,
    sepInitPrior, sepInitPrior, fun p ↦ sepObsDensity (sepQ p), sepObsDensity, sepPredDensity,
    inferInstance, inferInstance, rfl, rfl, sep_predicted_eq, rfl, sep_isPredictable,
    sep_init_isProbabilityMeasure, sep_obs_isProbabilityMeasure, hpost_prob,
    sepUpdatedMeasure_isDataConsistentPullback,
    by simpa only [isDataConsistentPullback_iff] using
      sepBayesianPosterior_not_isDataConsistentPullback⟩

end BayesianSeparationWitness

end

end Papers.arxiv_2212_04587
