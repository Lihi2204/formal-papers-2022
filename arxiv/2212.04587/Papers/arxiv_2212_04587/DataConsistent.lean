module


/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Pilosov, Carlos
   del-Castillo-Negrete, Tian Yu Yen, Troy Butler, Clint Dawson, "Parameter Estimation with
   Maximal Updated Densities", arXiv:2212.04587, https://arxiv.org/abs/2212.04587, DOI:
   https://doi.org/10.1016/j.cma.2023.115906. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Data-Consistent Inversion, Updated Densities, and Bayesian Comparison

Formalization of Section 2 of M. Pilosov,
C. del-Castillo-Negrete, T. Yu Yen, T. Butler, and C. Dawson, *Parameter Estimation with Maximal
Updated Densities* (`arXiv:2212.04587`).

We develop the measure-theoretic formulation of the Stochastic Forward Problem (SFP), the
Stochastic Inverse Problem (SIP) via data-consistent pullback measures, the density-based
updated measure of Butler–Jakeman–Wilde under the predictability assumption, the Parameter
Identification Problem (PIP) and Maximal Updated Density (MUD) points, normalized Bayesian
posteriors, conditional probability preservation along generalized contours, and uniqueness of the
contour-constant data-consistent density ratio.

## Main declarations

- **Forward, inverse, and updated measures**:
  `Papers.arxiv_2212_04587.dciPredictedMeasure`,
  `Papers.arxiv_2212_04587.isProbabilityMeasure_dciPredictedMeasure`,
  `Papers.arxiv_2212_04587.IsDataConsistentPullback`,
  `Papers.arxiv_2212_04587.dciDensityRatio`,
  `Papers.arxiv_2212_04587.dciUpdatedDensity`,
  `Papers.arxiv_2212_04587.dciUpdatedMeasure`,
  `Papers.arxiv_2212_04587.IsPredictable`,
  `Papers.arxiv_2212_04587.IsPredictable.ae_eq_zero_of_eq_zero`,
  `Papers.arxiv_2212_04587.IsPredictable.of_forall_pos`.
- **MUD points and Bayesian posteriors**:
  `Papers.arxiv_2212_04587.IsMudPoint`,
  `Papers.arxiv_2212_04587.IsMudPointReal`,
  `Papers.arxiv_2212_04587.IsUniqueMudPointReal`,
  `Papers.arxiv_2212_04587.isMudPoint_ofReal_iff`,
  `Papers.arxiv_2212_04587.bayesianPosterior`,
  `Papers.arxiv_2212_04587.isProbabilityMeasure_bayesianPosterior`.
- **Data-consistency, diagnostics, contour conditioning, and uniqueness**:
  `Papers.arxiv_2212_04587.dciUpdatedMeasure_map_eq`,
  `Papers.arxiv_2212_04587.dciUpdatedMeasure_map_eq_of_isPredictable`,
  `Papers.arxiv_2212_04587.isProbabilityMeasure_dciUpdatedMeasure`,
  `Papers.arxiv_2212_04587.lintegral_dciDensityRatio_eq_one`,
  `Papers.arxiv_2212_04587.integrable_toReal_dciDensityRatio`,
  `Papers.arxiv_2212_04587.integral_toReal_dciDensityRatio_eq_one`,
  `Papers.arxiv_2212_04587.lintegral_dciUpdatedDensity_eq_one`,
  `Papers.arxiv_2212_04587.dciUpdatedDensity_const_on_contour`,
  `Papers.arxiv_2212_04587.dciUpdatedMeasure_apply_of_subset_contour`,
  `Papers.arxiv_2212_04587.dciUpdatedMeasure_cond_eq_of_subset_contour`,
  `Papers.arxiv_2212_04587.dciUpdatedMeasure_unique_of_contour_ratio`.

## Source correspondence

* `main.tex`, Section 2:
  - `\label{def:forward-problem}`: `dciPredictedMeasure`.
  - `\label{def:inverse-problem}`, `\label{eq:data-consistent}`: `IsDataConsistentPullback`.
  - `\label{eq:r}`, `\label{eq:updated-pdf}`: `dciDensityRatio`, `dciUpdatedDensity`,
    `dciUpdatedMeasure`, `dciUpdatedMeasure_map_eq`.
  - Predictability assumption and `\label{eq:exp_r_deriv}`: `IsPredictable`,
    `lintegral_dciDensityRatio_eq_one`, `integral_toReal_dciDensityRatio_eq_one`,
    `lintegral_dciUpdatedDensity_eq_one`.
  - Contour proportionality, conditional preservation, and uniqueness (`main.tex:496-497, 571-572`):
    `dciUpdatedDensity_const_on_contour`, `dciUpdatedMeasure_apply_of_subset_contour`,
    `dciUpdatedMeasure_cond_eq_of_subset_contour`, `dciUpdatedMeasure_unique_of_contour_ratio`.
  - `\label{def:PIP}`, `\label{eq:mudpt_inital_defn}`: `IsMudPoint`, `IsMudPointReal`,
    `IsUniqueMudPointReal`.
  - `\label{tab:dens_comparisons}`: `bayesianPosterior`.

## Formalization Notes

None (see `ComparisonExample` for `\label{sec:comparison_example}`, and `Errata` for
`\label{eq:exp_r_deriv}`).
-/

public section

namespace Papers.arxiv_2212_04587

open Filter MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal Real

noncomputable section

section CoreDefinitions

variable {Λ 𝒟 : Type*} [MeasurableSpace Λ] [MeasurableSpace 𝒟]

/-- Pushforward of an initial probability measure `P_init` through the quantity-of-interest
map `Q`, solving the Stochastic Forward Problem. -/
@[expose] def dciPredictedMeasure (Q : Λ → 𝒟) (P_init : Measure Λ) : Measure 𝒟 :=
  P_init.map Q

lemma dciPredictedMeasure_def (Q : Λ → 𝒟) (P_init : Measure Λ) :
    dciPredictedMeasure Q P_init = P_init.map Q :=
  rfl

@[simp, grind =]
lemma dciPredictedMeasure_apply (Q : Λ → 𝒟) (P_init : Measure Λ)
    (hQ : Measurable Q) {E : Set 𝒟} (hE : MeasurableSet E) :
    dciPredictedMeasure Q P_init E = P_init (Q ⁻¹' E) := by
  rw [dciPredictedMeasure_def, Measure.map_apply hQ hE]

/-- The predicted measure of a probability measure is a probability measure. -/
scoped instance isProbabilityMeasure_dciPredictedMeasure (Q : Λ → 𝒟) (P_init : Measure Λ)
    [IsProbabilityMeasure P_init] :
    IsProbabilityMeasure (dciPredictedMeasure Q P_init) := by
  rw [dciPredictedMeasure_def]
  infer_instance

/-- Predicate expressing that `P_Λ` solves the Stochastic Inverse Problem for observed measure
`P_obs` and QoI map `Q`, i.e.,
`P_Λ.map Q = P_obs`. -/
def IsDataConsistentPullback (Q : Λ → 𝒟) (P_obs : Measure 𝒟) (P_Λ : Measure Λ) : Prop :=
  P_Λ.map Q = P_obs

lemma isDataConsistentPullback_def (Q : Λ → 𝒟) (P_obs : Measure 𝒟) (P_Λ : Measure Λ) :
    IsDataConsistentPullback Q P_obs P_Λ ↔ P_Λ.map Q = P_obs :=
  Iff.rfl

@[simp, grind =]
lemma isDataConsistentPullback_iff (Q : Λ → 𝒟) (P_obs : Measure 𝒟) (P_Λ : Measure Λ) :
    IsDataConsistentPullback Q P_obs P_Λ ↔ P_Λ.map Q = P_obs :=
  Iff.rfl

lemma isDataConsistentPullback_iff_forall (Q : Λ → 𝒟) (P_obs : Measure 𝒟) (P_Λ : Measure Λ)
    (hQ : Measurable Q) :
    IsDataConsistentPullback Q P_obs P_Λ ↔
      ∀ E : Set 𝒟, MeasurableSet E → P_Λ (Q ⁻¹' E) = P_obs E := by
  rw [isDataConsistentPullback_iff, Measure.ext_iff]
  refine forall_congr' fun E ↦ forall_congr' fun hE ↦ ?_
  rw [Measure.map_apply hQ hE]

lemma IsDataConsistentPullback.apply {Q : Λ → 𝒟} {P_obs : Measure 𝒟} {P_Λ : Measure Λ}
    (h : IsDataConsistentPullback Q P_obs P_Λ) (hQ : Measurable Q)
    {E : Set 𝒟} (hE : MeasurableSet E) :
    P_Λ (Q ⁻¹' E) = P_obs E :=
  (isDataConsistentPullback_iff_forall Q P_obs P_Λ hQ).1 h E hE

end CoreDefinitions

section DensityDefinitions

/-- Observed-to-predicted density ratio `r(q) = π_obs(q) / π_pred(q)`. -/
@[expose] def dciDensityRatio {𝒟 : Type*} (π_obs π_pred : 𝒟 → ℝ≥0∞) (q : 𝒟) : ℝ≥0∞ :=
  π_obs q / π_pred q

lemma dciDensityRatio_def {𝒟 : Type*} (π_obs π_pred : 𝒟 → ℝ≥0∞) :
    dciDensityRatio π_obs π_pred = fun q ↦ π_obs q / π_pred q :=
  rfl

@[simp, grind =]
lemma dciDensityRatio_apply {𝒟 : Type*} (π_obs π_pred : 𝒟 → ℝ≥0∞) (q : 𝒟) :
    dciDensityRatio π_obs π_pred q = π_obs q / π_pred q :=
  rfl

@[fun_prop]
lemma measurable_dciDensityRatio {𝒟 : Type*} [MeasurableSpace 𝒟] {π_obs π_pred : 𝒟 → ℝ≥0∞}
    (hobs : Measurable π_obs) (hpred : Measurable π_pred) :
    Measurable (dciDensityRatio π_obs π_pred) :=
  show Measurable (fun q ↦ π_obs q / π_pred q) from hobs.div hpred

@[fun_prop]
lemma aemeasurable_dciDensityRatio {𝒟 : Type*} [MeasurableSpace 𝒟] {μD : Measure 𝒟}
    {π_obs π_pred : 𝒟 → ℝ≥0∞} (hobs : AEMeasurable π_obs μD) (hpred : AEMeasurable π_pred μD) :
    AEMeasurable (dciDensityRatio π_obs π_pred) μD :=
  show AEMeasurable (fun q ↦ π_obs q / π_pred q) μD from hobs.div hpred

/-- Data-consistent updated density `π_update(λ) = π_init(λ) * (π_obs(Q(λ)) / π_pred(Q(λ)))`. -/
@[expose] def dciUpdatedDensity {Λ 𝒟 : Type*} (Q : Λ → 𝒟) (π_init : Λ → ℝ≥0∞)
    (π_obs π_pred : 𝒟 → ℝ≥0∞) (lam : Λ) : ℝ≥0∞ :=
  π_init lam * dciDensityRatio π_obs π_pred (Q lam)

lemma dciUpdatedDensity_def {Λ 𝒟 : Type*} (Q : Λ → 𝒟) (π_init : Λ → ℝ≥0∞)
    (π_obs π_pred : 𝒟 → ℝ≥0∞) :
    dciUpdatedDensity Q π_init π_obs π_pred =
      fun lam ↦ π_init lam * dciDensityRatio π_obs π_pred (Q lam) :=
  rfl

@[simp, grind =]
lemma dciUpdatedDensity_apply {Λ 𝒟 : Type*} (Q : Λ → 𝒟) (π_init : Λ → ℝ≥0∞)
    (π_obs π_pred : 𝒟 → ℝ≥0∞) (lam : Λ) :
    dciUpdatedDensity Q π_init π_obs π_pred lam =
      π_init lam * dciDensityRatio π_obs π_pred (Q lam) :=
  rfl

@[fun_prop]
lemma measurable_dciUpdatedDensity {Λ 𝒟 : Type*} [MeasurableSpace Λ] [MeasurableSpace 𝒟]
    {Q : Λ → 𝒟} {π_init : Λ → ℝ≥0∞} {π_obs π_pred : 𝒟 → ℝ≥0∞}
    (hQ : Measurable Q) (hinit : Measurable π_init) (hobs : Measurable π_obs)
    (hpred : Measurable π_pred) :
    Measurable (dciUpdatedDensity Q π_init π_obs π_pred) :=
  hinit.mul ((measurable_dciDensityRatio hobs hpred).comp hQ)

@[fun_prop]
lemma aemeasurable_dciUpdatedDensity {Λ 𝒟 : Type*} [MeasurableSpace Λ] [MeasurableSpace 𝒟]
    {μΛ : Measure Λ} {Q : Λ → 𝒟} {π_init : Λ → ℝ≥0∞} {π_obs π_pred : 𝒟 → ℝ≥0∞}
    (hQ : Measurable Q) (hinit : AEMeasurable π_init μΛ) (hobs : Measurable π_obs)
    (hpred : Measurable π_pred) :
    AEMeasurable (dciUpdatedDensity Q π_init π_obs π_pred) μΛ :=
  hinit.mul ((measurable_dciDensityRatio hobs hpred).comp_aemeasurable hQ.aemeasurable)

/-- Data-consistent updated measure `μΛ.withDensity (dciUpdatedDensity Q π_init π_obs π_pred)`. -/
@[expose] def dciUpdatedMeasure {Λ 𝒟 : Type*} [MeasurableSpace Λ] (μΛ : Measure Λ)
    (Q : Λ → 𝒟) (π_init : Λ → ℝ≥0∞) (π_obs π_pred : 𝒟 → ℝ≥0∞) : Measure Λ :=
  μΛ.withDensity (dciUpdatedDensity Q π_init π_obs π_pred)

lemma dciUpdatedMeasure_def {Λ 𝒟 : Type*} [MeasurableSpace Λ] (μΛ : Measure Λ)
    (Q : Λ → 𝒟) (π_init : Λ → ℝ≥0∞) (π_obs π_pred : 𝒟 → ℝ≥0∞) :
    dciUpdatedMeasure μΛ Q π_init π_obs π_pred =
      μΛ.withDensity (dciUpdatedDensity Q π_init π_obs π_pred) :=
  rfl

@[simp, grind =]
lemma dciUpdatedMeasure_apply {Λ 𝒟 : Type*} [MeasurableSpace Λ] (μΛ : Measure Λ)
    (Q : Λ → 𝒟) (π_init : Λ → ℝ≥0∞) (π_obs π_pred : 𝒟 → ℝ≥0∞)
    {s : Set Λ} (hs : MeasurableSet s) :
    dciUpdatedMeasure μΛ Q π_init π_obs π_pred s =
      ∫⁻ lam in s, dciUpdatedDensity Q π_init π_obs π_pred lam ∂μΛ := by
  rw [dciUpdatedMeasure_def, withDensity_apply _ hs]

lemma dciUpdatedMeasure_absolutelyContinuous {Λ 𝒟 : Type*} [MeasurableSpace Λ] (μΛ : Measure Λ)
    (Q : Λ → 𝒟) (π_init : Λ → ℝ≥0∞) (π_obs π_pred : 𝒟 → ℝ≥0∞) :
    dciUpdatedMeasure μΛ Q π_init π_obs π_pred ≪ μΛ :=
  withDensity_absolutelyContinuous _ _

lemma dciUpdatedMeasure_eq_withDensity_initial {Λ 𝒟 : Type*} [MeasurableSpace Λ]
    [MeasurableSpace 𝒟] (μΛ : Measure Λ) (Q : Λ → 𝒟) (π_init : Λ → ℝ≥0∞)
    (π_obs π_pred : 𝒟 → ℝ≥0∞) (hQ : Measurable Q) (hinit : Measurable π_init)
    (hobs : Measurable π_obs) (hpred : Measurable π_pred) :
    dciUpdatedMeasure μΛ Q π_init π_obs π_pred =
      (μΛ.withDensity π_init).withDensity (fun lam ↦ dciDensityRatio π_obs π_pred (Q lam)) := by
  rw [dciUpdatedMeasure_def, dciUpdatedDensity_def]
  exact withDensity_mul μΛ hinit ((measurable_dciDensityRatio hobs hpred).comp hQ)

/-- Practical predictability assumption: there exists `C > 0` such that `π_obs ≤ C * π_pred`
almost everywhere with respect to `μD`. -/
def IsPredictable {𝒟 : Type*} [MeasurableSpace 𝒟] (π_obs π_pred : 𝒟 → ℝ≥0∞)
    (μD : Measure 𝒟) : Prop :=
  ∃ C : ℝ≥0, 0 < C ∧ ∀ᵐ q ∂μD, π_obs q ≤ (C : ℝ≥0∞) * π_pred q

lemma isPredictable_def {𝒟 : Type*} [MeasurableSpace 𝒟] (π_obs π_pred : 𝒟 → ℝ≥0∞)
    (μD : Measure 𝒟) :
    IsPredictable π_obs π_pred μD ↔
      ∃ C : ℝ≥0, 0 < C ∧ ∀ᵐ q ∂μD, π_obs q ≤ (C : ℝ≥0∞) * π_pred q :=
  Iff.rfl

@[simp, grind =]
lemma isPredictable_iff {𝒟 : Type*} [MeasurableSpace 𝒟] (π_obs π_pred : 𝒟 → ℝ≥0∞)
    (μD : Measure 𝒟) :
    IsPredictable π_obs π_pred μD ↔
      ∃ C : ℝ≥0, 0 < C ∧ ∀ᵐ q ∂μD, π_obs q ≤ (C : ℝ≥0∞) * π_pred q :=
  Iff.rfl

/-- Predictability forces `π_obs` to vanish `μD`-a.e. wherever `π_pred` vanishes. -/
lemma IsPredictable.ae_eq_zero_of_eq_zero {𝒟 : Type*} [MeasurableSpace 𝒟]
    {π_obs π_pred : 𝒟 → ℝ≥0∞} {μD : Measure 𝒟} (h : IsPredictable π_obs π_pred μD) :
    ∀ᵐ q ∂μD, π_pred q = 0 → π_obs q = 0 := by
  rcases h with ⟨C, _, hC⟩
  filter_upwards [hC] with q hq hp0
  simpa [hp0] using hq

/-- Predictability bounds the density ratio `dciDensityRatio π_obs π_pred` `μD`-a.e. -/
lemma IsPredictable.ae_dciDensityRatio_le {𝒟 : Type*} [MeasurableSpace 𝒟]
    {π_obs π_pred : 𝒟 → ℝ≥0∞} {μD : Measure 𝒟} (h : IsPredictable π_obs π_pred μD) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ᵐ q ∂μD, dciDensityRatio π_obs π_pred q ≤ (C : ℝ≥0∞) := by
  rcases h with ⟨C, hC, hle⟩
  refine ⟨C, hC, ?_⟩
  filter_upwards [hle] with q hq
  exact ENNReal.div_le_of_le_mul hq

/-- If `π_pred` is everywhere strictly positive and the density ratio is uniformly bounded by a
positive constant `C`, then `(π_obs, π_pred)` satisfies `IsPredictable`. -/
lemma IsPredictable.of_forall_pos {𝒟 : Type*} [MeasurableSpace 𝒟]
    {π_obs π_pred : 𝒟 → ℝ≥0∞} {μD : Measure 𝒟} (hpos : ∀ q, 0 < π_pred q)
    {C : ℝ≥0} (hC : 0 < C) (hratio : ∀ q, dciDensityRatio π_obs π_pred q ≤ C) :
    IsPredictable π_obs π_pred μD := by
  refine ⟨C, hC, ae_of_all _ fun q ↦ ?_⟩
  exact (ENNReal.div_le_iff_le_mul (Or.inl (hpos q).ne')
    (Or.inr (ENNReal.coe_ne_zero.2 hC.ne'))).1 (hratio q)

/-- `IsPredictable` from `μD`-a.e. positivity of `π_pred` and an a.e. bound on the ratio. -/
lemma IsPredictable.of_ae_pos {𝒟 : Type*} [MeasurableSpace 𝒟]
    {π_obs π_pred : 𝒟 → ℝ≥0∞} {μD : Measure 𝒟} (hpos : ∀ᵐ q ∂μD, 0 < π_pred q)
    {C : ℝ≥0} (hC : 0 < C) (hratio : ∀ᵐ q ∂μD, dciDensityRatio π_obs π_pred q ≤ C) :
    IsPredictable π_obs π_pred μD := by
  refine ⟨C, hC, ?_⟩
  filter_upwards [hpos, hratio] with q hqp hqr
  exact (ENNReal.div_le_iff_le_mul (Or.inl hqp.ne')
    (Or.inr (ENNReal.coe_ne_zero.2 hC.ne'))).1 hqr

/-- Maximal updated density (MUD) point for an `ℝ≥0∞`-valued density. -/
def IsMudPoint {Λ : Type*} (π_update : Λ → ℝ≥0∞) (lam : Λ) : Prop :=
  ∀ lam' : Λ, π_update lam' ≤ π_update lam

lemma isMudPoint_def {Λ : Type*} (π_update : Λ → ℝ≥0∞) (lam : Λ) :
    IsMudPoint π_update lam ↔ ∀ lam' : Λ, π_update lam' ≤ π_update lam :=
  Iff.rfl

@[simp, grind =]
lemma isMudPoint_iff {Λ : Type*} (π_update : Λ → ℝ≥0∞) (lam : Λ) :
    IsMudPoint π_update lam ↔ ∀ lam' : Λ, π_update lam' ≤ π_update lam :=
  Iff.rfl

/-- Maximal updated density (MUD) point for a real-valued density. -/
def IsMudPointReal {Λ : Type*} (f : Λ → ℝ) (lam : Λ) : Prop :=
  ∀ lam' : Λ, f lam' ≤ f lam

lemma isMudPointReal_def {Λ : Type*} (f : Λ → ℝ) (lam : Λ) :
    IsMudPointReal f lam ↔ ∀ lam' : Λ, f lam' ≤ f lam :=
  Iff.rfl

@[simp, grind =]
lemma isMudPointReal_iff {Λ : Type*} (f : Λ → ℝ) (lam : Λ) :
    IsMudPointReal f lam ↔ ∀ lam' : Λ, f lam' ≤ f lam :=
  Iff.rfl

/-- Unique maximal updated density (MUD) point for a real-valued density. -/
def IsUniqueMudPointReal {Λ : Type*} (f : Λ → ℝ) (lam : Λ) : Prop :=
  IsMudPointReal f lam ∧ ∀ lam', IsMudPointReal f lam' → lam' = lam

lemma isUniqueMudPointReal_def {Λ : Type*} (f : Λ → ℝ) (lam : Λ) :
    IsUniqueMudPointReal f lam ↔
      IsMudPointReal f lam ∧ ∀ lam', IsMudPointReal f lam' → lam' = lam :=
  Iff.rfl

@[simp, grind =]
lemma isUniqueMudPointReal_iff {Λ : Type*} (f : Λ → ℝ) (lam : Λ) :
    IsUniqueMudPointReal f lam ↔
      IsMudPointReal f lam ∧ ∀ lam', IsMudPointReal f lam' → lam' = lam :=
  Iff.rfl

lemma IsUniqueMudPointReal.isMudPointReal {Λ : Type*} {f : Λ → ℝ} {lam : Λ}
    (h : IsUniqueMudPointReal f lam) : IsMudPointReal f lam :=
  h.1

lemma IsUniqueMudPointReal.eq_of_isMudPointReal {Λ : Type*} {f : Λ → ℝ} {lam lam' : Λ}
    (h : IsUniqueMudPointReal f lam) (h' : IsMudPointReal f lam') : lam' = lam :=
  h.2 lam' h'

/-- When `f lam ≥ 0`, `lam` maximizes `ENNReal.ofReal ∘ f` iff `lam` maximizes `f`. -/
lemma isMudPoint_ofReal_iff {Λ : Type*} {f : Λ → ℝ} {lam : Λ} (hf : 0 ≤ f lam) :
    IsMudPoint (fun x ↦ ENNReal.ofReal (f x)) lam ↔ IsMudPointReal f lam := by
  constructor
  · intro h lam'
    exact (ENNReal.ofReal_le_ofReal_iff hf).1 (h lam')
  · intro h lam'
    exact ENNReal.ofReal_le_ofReal (h lam')

/-- When `f` takes at least one strictly positive value, `lam` maximizes `ENNReal.ofReal ∘ f`
iff `lam` maximizes `f`. -/
lemma isMudPoint_ofReal_iff_of_exists_pos {Λ : Type*} {f : Λ → ℝ} {lam : Λ}
    (hf : ∃ x, 0 < f x) :
    IsMudPoint (fun x ↦ ENNReal.ofReal (f x)) lam ↔ IsMudPointReal f lam := by
  constructor
  · intro h
    rcases hf with ⟨x, hx⟩
    have hx_le : ENNReal.ofReal (f x) ≤ ENNReal.ofReal (f lam) := h x
    have hlam_pos : 0 < ENNReal.ofReal (f lam) := (ENNReal.ofReal_pos.2 hx).trans_le hx_le
    exact (isMudPoint_ofReal_iff (ENNReal.ofReal_pos.1 hlam_pos).le).1 h
  · intro h lam'
    exact ENNReal.ofReal_le_ofReal (h lam')

/-- Normalized Bayesian posterior measure. -/
@[expose] def bayesianPosterior {Λ : Type*} [MeasurableSpace Λ] (μΛ : Measure Λ)
    (π_prior likelihood : Λ → ℝ≥0∞) : Measure Λ :=
  μΛ.withDensity fun lam ↦
    (π_prior lam * likelihood lam) / ∫⁻ lam', π_prior lam' * likelihood lam' ∂μΛ

lemma bayesianPosterior_def {Λ : Type*} [MeasurableSpace Λ] (μΛ : Measure Λ)
    (π_prior likelihood : Λ → ℝ≥0∞) :
    bayesianPosterior μΛ π_prior likelihood =
      μΛ.withDensity fun lam ↦
        (π_prior lam * likelihood lam) / ∫⁻ lam', π_prior lam' * likelihood lam' ∂μΛ :=
  rfl

@[simp, grind =]
lemma bayesianPosterior_apply {Λ : Type*} [MeasurableSpace Λ] (μΛ : Measure Λ)
    (π_prior likelihood : Λ → ℝ≥0∞) {s : Set Λ} (hs : MeasurableSet s) :
    bayesianPosterior μΛ π_prior likelihood s =
      ∫⁻ lam in s,
        (π_prior lam * likelihood lam) / ∫⁻ lam', π_prior lam' * likelihood lam' ∂μΛ ∂μΛ := by
  rw [bayesianPosterior_def, withDensity_apply _ hs]

lemma bayesianPosterior_apply_eq_div {Λ : Type*} [MeasurableSpace Λ] (μΛ : Measure Λ)
    (π_prior likelihood : Λ → ℝ≥0∞)
    (hpos : 0 < ∫⁻ lam', π_prior lam' * likelihood lam' ∂μΛ)
    {s : Set Λ} (hs : MeasurableSet s) :
    bayesianPosterior μΛ π_prior likelihood s =
      (∫⁻ lam in s, π_prior lam * likelihood lam ∂μΛ) /
        ∫⁻ lam', π_prior lam' * likelihood lam' ∂μΛ := by
  rw [bayesianPosterior_apply _ _ _ hs]
  simp_rw [div_eq_mul_inv]
  exact lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hpos.ne')

/-- When the Bayesian evidence is positive and finite, `bayesianPosterior` is a probability
measure. -/
theorem isProbabilityMeasure_bayesianPosterior {Λ : Type*} [MeasurableSpace Λ] (μΛ : Measure Λ)
    (π_prior likelihood : Λ → ℝ≥0∞)
    (hpos : 0 < ∫⁻ lam', π_prior lam' * likelihood lam' ∂μΛ)
    (hfin : ∫⁻ lam', π_prior lam' * likelihood lam' ∂μΛ ≠ ⊤) :
    IsProbabilityMeasure (bayesianPosterior μΛ π_prior likelihood) := by
  refine ⟨?_⟩
  rw [bayesianPosterior_apply_eq_div μΛ π_prior likelihood hpos MeasurableSet.univ,
    setLIntegral_univ]
  exact ENNReal.div_self hpos.ne' hfin

end DensityDefinitions

section DataConsistencyTheorems

/-- On the generalized contour `Q ⁻¹' {q}`, the updated density is proportional to `π_init` with
constant factor `dciDensityRatio π_obs π_pred q`. -/
theorem dciUpdatedDensity_const_on_contour {Λ 𝒟 : Type*} (Q : Λ → 𝒟) (π_init : Λ → ℝ≥0∞)
    (π_obs π_pred : 𝒟 → ℝ≥0∞) {q : 𝒟} {lam : Λ} (hlam : lam ∈ Q ⁻¹' {q}) :
    dciUpdatedDensity Q π_init π_obs π_pred lam =
      π_init lam * dciDensityRatio π_obs π_pred q := by
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hlam
  rw [dciUpdatedDensity_apply, hlam]

variable {Λ 𝒟 : Type*} [MeasurableSpace Λ] [MeasurableSpace 𝒟]

/-- Main data-consistency theorem (Butler–Jakeman–Wilde): if the
predicted measure has density `π_pred` and the observed measure has density `π_obs` with respect
to `μD`, where `π_pred` is `μD`-a.e. finite and `π_obs` vanishes `μD`-a.e. where `π_pred` vanishes,
then `dciUpdatedMeasure` solves the Stochastic Inverse Problem for `P_obs`. -/
theorem dciUpdatedMeasure_map_eq
    (μΛ : Measure Λ) (μD : Measure 𝒟) (Q : Λ → 𝒟)
    (π_init : Λ → ℝ≥0∞) (π_obs π_pred : 𝒟 → ℝ≥0∞) (P_obs : Measure 𝒟)
    (hQ : Measurable Q) (hπ_init : Measurable π_init)
    (hπ_obs : Measurable π_obs) (hπ_pred : Measurable π_pred)
    (hpred : dciPredictedMeasure Q (μΛ.withDensity π_init) = μD.withDensity π_pred)
    (hobs : P_obs = μD.withDensity π_obs)
    (hfin : ∀ᵐ q ∂μD, π_pred q ≠ ⊤)
    (hnull : ∀ᵐ q ∂μD, π_pred q = 0 → π_obs q = 0) :
    IsDataConsistentPullback Q P_obs (dciUpdatedMeasure μΛ Q π_init π_obs π_pred) := by
  rw [isDataConsistentPullback_iff]
  ext E hE
  rw [Measure.map_apply hQ hE,
    dciUpdatedMeasure_eq_withDensity_initial μΛ Q π_init π_obs π_pred hQ hπ_init hπ_obs hπ_pred,
    withDensity_apply _ (hQ hE)]
  have hr_meas : Measurable (dciDensityRatio π_obs π_pred) :=
    measurable_dciDensityRatio hπ_obs hπ_pred
  rw [← setLIntegral_map hE hr_meas hQ, ← dciPredictedMeasure_def, hpred,
    setLIntegral_withDensity_eq_setLIntegral_mul μD hπ_pred hr_meas hE]
  have hae : (fun q ↦ (π_pred * dciDensityRatio π_obs π_pred) q) =ᵐ[μD] π_obs := by
    filter_upwards [hfin, hnull] with q hqf hqn
    exact ENNReal.mul_div_cancel' hqn (fun htop ↦ absurd htop hqf)
  rw [lintegral_congr_ae (ae_restrict_of_ae hae), ← withDensity_apply π_obs hE, ← hobs]

/-- Data-consistency under `IsPredictable` and a finite initial measure. -/
theorem dciUpdatedMeasure_map_eq_of_isPredictable
    (μΛ : Measure Λ) (μD : Measure 𝒟) (Q : Λ → 𝒟)
    (π_init : Λ → ℝ≥0∞) (π_obs π_pred : 𝒟 → ℝ≥0∞) (P_obs : Measure 𝒟)
    (hQ : Measurable Q) (hπ_init : Measurable π_init)
    (hπ_obs : Measurable π_obs) (hπ_pred : Measurable π_pred)
    [IsFiniteMeasure (μΛ.withDensity π_init)]
    (hpred : dciPredictedMeasure Q (μΛ.withDensity π_init) = μD.withDensity π_pred)
    (hobs : P_obs = μD.withDensity π_obs)
    (hpredict : IsPredictable π_obs π_pred μD) :
    IsDataConsistentPullback Q P_obs (dciUpdatedMeasure μΛ Q π_init π_obs π_pred) := by
  have hfin_pred : IsFiniteMeasure (μD.withDensity π_pred) := by
    rw [← hpred, dciPredictedMeasure_def]
    infer_instance
  have hlint : ∫⁻ q, π_pred q ∂μD < ⊤ := by
    rw [← setLIntegral_univ, ← withDensity_apply π_pred MeasurableSet.univ]
    exact hfin_pred.measure_univ_lt_top
  have hfin : ∀ᵐ q ∂μD, π_pred q ≠ ⊤ := by
    filter_upwards [ae_lt_top hπ_pred hlint.ne] with q hq
    exact hq.ne
  exact dciUpdatedMeasure_map_eq μΛ μD Q π_init π_obs π_pred P_obs
    hQ hπ_init hπ_obs hπ_pred hpred hobs hfin hpredict.ae_eq_zero_of_eq_zero

/-- When the observed measure `P_obs` is a probability measure, `dciUpdatedMeasure` is a
probability measure. -/
theorem isProbabilityMeasure_dciUpdatedMeasure
    (μΛ : Measure Λ) (μD : Measure 𝒟) (Q : Λ → 𝒟)
    (π_init : Λ → ℝ≥0∞) (π_obs π_pred : 𝒟 → ℝ≥0∞) (P_obs : Measure 𝒟)
    [IsProbabilityMeasure P_obs]
    (hQ : Measurable Q) (hπ_init : Measurable π_init)
    (hπ_obs : Measurable π_obs) (hπ_pred : Measurable π_pred)
    (hpred : dciPredictedMeasure Q (μΛ.withDensity π_init) = μD.withDensity π_pred)
    (hobs : P_obs = μD.withDensity π_obs)
    (hfin : ∀ᵐ q ∂μD, π_pred q ≠ ⊤)
    (hnull : ∀ᵐ q ∂μD, π_pred q = 0 → π_obs q = 0) :
    IsProbabilityMeasure (dciUpdatedMeasure μΛ Q π_init π_obs π_pred) := by
  have hmap : (dciUpdatedMeasure μΛ Q π_init π_obs π_pred).map Q = P_obs :=
    (isDataConsistentPullback_iff _ _ _).1 <|
      dciUpdatedMeasure_map_eq μΛ μD Q π_init π_obs π_pred P_obs
        hQ hπ_init hπ_obs hπ_pred hpred hobs hfin hnull
  refine ⟨?_⟩
  rw [← Set.preimage_univ (f := Q), ← Measure.map_apply hQ MeasurableSet.univ, hmap, measure_univ]

/-- Normalization diagnostic `\mathbb{E}_{\mathbb{P}_{\mathrm{pred}}}[r] = 1` in `ℝ≥0∞`. -/
theorem lintegral_dciDensityRatio_eq_one
    (μΛ : Measure Λ) (μD : Measure 𝒟) (Q : Λ → 𝒟)
    (π_init : Λ → ℝ≥0∞) (π_obs π_pred : 𝒟 → ℝ≥0∞) (P_obs : Measure 𝒟)
    [IsProbabilityMeasure P_obs]
    (hπ_obs : Measurable π_obs) (hπ_pred : Measurable π_pred)
    (hpred : dciPredictedMeasure Q (μΛ.withDensity π_init) = μD.withDensity π_pred)
    (hobs : P_obs = μD.withDensity π_obs)
    (hfin : ∀ᵐ q ∂μD, π_pred q ≠ ⊤)
    (hnull : ∀ᵐ q ∂μD, π_pred q = 0 → π_obs q = 0) :
    ∫⁻ q, dciDensityRatio π_obs π_pred q ∂(dciPredictedMeasure Q (μΛ.withDensity π_init)) = 1 := by
  have hr_meas : Measurable (dciDensityRatio π_obs π_pred) :=
    measurable_dciDensityRatio hπ_obs hπ_pred
  rw [hpred, lintegral_withDensity_eq_lintegral_mul μD hπ_pred hr_meas]
  have hae : (fun q ↦ (π_pred * dciDensityRatio π_obs π_pred) q) =ᵐ[μD] π_obs := by
    filter_upwards [hfin, hnull] with q hqf hqn
    exact ENNReal.mul_div_cancel' hqn (fun htop ↦ absurd htop hqf)
  rw [lintegral_congr_ae hae, ← setLIntegral_univ, ← withDensity_apply π_obs MeasurableSet.univ,
    ← hobs, measure_univ]

/-- Integrability of `(dciDensityRatio π_obs π_pred).toReal` under the predicted measure when
`P_obs` is a probability measure. -/
theorem integrable_toReal_dciDensityRatio
    (μΛ : Measure Λ) (μD : Measure 𝒟) (Q : Λ → 𝒟)
    (π_init : Λ → ℝ≥0∞) (π_obs π_pred : 𝒟 → ℝ≥0∞) (P_obs : Measure 𝒟)
    [IsProbabilityMeasure P_obs]
    (hπ_obs : Measurable π_obs) (hπ_pred : Measurable π_pred)
    (hpred : dciPredictedMeasure Q (μΛ.withDensity π_init) = μD.withDensity π_pred)
    (hobs : P_obs = μD.withDensity π_obs)
    (hfin : ∀ᵐ q ∂μD, π_pred q ≠ ⊤)
    (hnull : ∀ᵐ q ∂μD, π_pred q = 0 → π_obs q = 0) :
    Integrable (fun q ↦ (dciDensityRatio π_obs π_pred q).toReal)
      (dciPredictedMeasure Q (μΛ.withDensity π_init)) := by
  have hr_meas : Measurable (dciDensityRatio π_obs π_pred) :=
    measurable_dciDensityRatio hπ_obs hπ_pred
  have hlint : ∫⁻ q, dciDensityRatio π_obs π_pred q
      ∂(dciPredictedMeasure Q (μΛ.withDensity π_init)) = 1 :=
    lintegral_dciDensityRatio_eq_one μΛ μD Q π_init π_obs π_pred P_obs
      hπ_obs hπ_pred hpred hobs hfin hnull
  refine ⟨hr_meas.ennreal_toReal.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  calc
    ∫⁻ q, ‖(dciDensityRatio π_obs π_pred q).toReal‖ₑ
        ∂(dciPredictedMeasure Q (μΛ.withDensity π_init))
      ≤ ∫⁻ q, dciDensityRatio π_obs π_pred q
          ∂(dciPredictedMeasure Q (μΛ.withDensity π_init)) := by
        refine lintegral_mono fun q ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_toReal_le
    _ < ⊤ := by rw [hlint]; exact ENNReal.one_lt_top

/-- Real Bochner integral diagnostic `\mathbb{E}_{\mathbb{P}_{\mathrm{pred}}}[r] = 1` under
`IsPredictable` and `[IsProbabilityMeasure P_obs]`. -/
theorem integral_toReal_dciDensityRatio_eq_one
    (μΛ : Measure Λ) (μD : Measure 𝒟) (Q : Λ → 𝒟)
    (π_init : Λ → ℝ≥0∞) (π_obs π_pred : 𝒟 → ℝ≥0∞) (P_obs : Measure 𝒟)
    [IsProbabilityMeasure P_obs]
    (hπ_obs : Measurable π_obs) (hπ_pred : Measurable π_pred)
    (hpred : dciPredictedMeasure Q (μΛ.withDensity π_init) = μD.withDensity π_pred)
    (hobs : P_obs = μD.withDensity π_obs)
    (hfin : ∀ᵐ q ∂μD, π_pred q ≠ ⊤)
    (hpredict : IsPredictable π_obs π_pred μD) :
    ∫ q, (dciDensityRatio π_obs π_pred q).toReal
      ∂(dciPredictedMeasure Q (μΛ.withDensity π_init)) = 1 := by
  have hr_meas : Measurable (dciDensityRatio π_obs π_pred) :=
    measurable_dciDensityRatio hπ_obs hπ_pred
  have hr_lt_top : ∀ᵐ q ∂(dciPredictedMeasure Q (μΛ.withDensity π_init)),
      dciDensityRatio π_obs π_pred q < ⊤ := by
    rw [hpred]
    rcases hpredict.ae_dciDensityRatio_le with ⟨C, _, hC⟩
    refine (withDensity_absolutelyContinuous μD π_pred).ae_le ?_
    filter_upwards [hC] with q hq
    exact hq.trans_lt ENNReal.coe_lt_top
  rw [integral_toReal hr_meas.aemeasurable hr_lt_top,
    lintegral_dciDensityRatio_eq_one μΛ μD Q π_init π_obs π_pred P_obs
      hπ_obs hπ_pred hpred hobs hfin hpredict.ae_eq_zero_of_eq_zero,
    ENNReal.toReal_one]

/-- Normalization of the updated density: `∫⁻ π_update ∂μΛ = 1`. -/
theorem lintegral_dciUpdatedDensity_eq_one
    (μΛ : Measure Λ) (μD : Measure 𝒟) (Q : Λ → 𝒟)
    (π_init : Λ → ℝ≥0∞) (π_obs π_pred : 𝒟 → ℝ≥0∞) (P_obs : Measure 𝒟)
    [IsProbabilityMeasure P_obs]
    (hQ : Measurable Q) (hπ_init : Measurable π_init)
    (hπ_obs : Measurable π_obs) (hπ_pred : Measurable π_pred)
    (hpred : dciPredictedMeasure Q (μΛ.withDensity π_init) = μD.withDensity π_pred)
    (hobs : P_obs = μD.withDensity π_obs)
    (hfin : ∀ᵐ q ∂μD, π_pred q ≠ ⊤)
    (hnull : ∀ᵐ q ∂μD, π_pred q = 0 → π_obs q = 0) :
    ∫⁻ lam, dciUpdatedDensity Q π_init π_obs π_pred lam ∂μΛ = 1 := by
  have hprob : IsProbabilityMeasure (dciUpdatedMeasure μΛ Q π_init π_obs π_pred) :=
    isProbabilityMeasure_dciUpdatedMeasure μΛ μD Q π_init π_obs π_pred P_obs
      hQ hπ_init hπ_obs hπ_pred hpred hobs hfin hnull
  rw [← setLIntegral_univ, ← dciUpdatedMeasure_apply _ _ _ _ _ MeasurableSet.univ,
    hprob.measure_univ]

omit [MeasurableSpace 𝒟] in
/-- On any measurable subset `A` of the contour `Q ⁻¹' {q}`, the updated measure scales the
initial measure by the constant `dciDensityRatio π_obs π_pred q`. -/
theorem dciUpdatedMeasure_apply_of_subset_contour (μΛ : Measure Λ) (Q : Λ → 𝒟)
    (π_init : Λ → ℝ≥0∞) (π_obs π_pred : 𝒟 → ℝ≥0∞) (hπ_init : AEMeasurable π_init μΛ)
    {q : 𝒟} {A : Set Λ} (hA : MeasurableSet A) (hsub : A ⊆ Q ⁻¹' {q}) :
    dciUpdatedMeasure μΛ Q π_init π_obs π_pred A =
      dciDensityRatio π_obs π_pred q * (μΛ.withDensity π_init) A := by
  rw [dciUpdatedMeasure_apply _ _ _ _ _ hA]
  have hcongr : ∫⁻ lam in A, dciUpdatedDensity Q π_init π_obs π_pred lam ∂μΛ =
      ∫⁻ lam in A, π_init lam * dciDensityRatio π_obs π_pred q ∂μΛ :=
    setLIntegral_congr_fun hA fun lam hlam ↦
      dciUpdatedDensity_const_on_contour Q π_init π_obs π_pred (hsub hlam)
  rw [hcongr, lintegral_mul_const'' _ hπ_init.restrict, mul_comm, withDensity_apply π_init hA]

omit [MeasurableSpace 𝒟] in
/-- Conditional probability structure along generalized contours (`main.tex:496-497, 571-572`):
for measurable subsets `A, B` of a contour `Q ⁻¹' {q}` on which `dciDensityRatio π_obs π_pred q`
is nonzero and finite, the ratio of updated measures equals the ratio of initial measures. -/
theorem dciUpdatedMeasure_cond_eq_of_subset_contour (μΛ : Measure Λ) (Q : Λ → 𝒟)
    (π_init : Λ → ℝ≥0∞) (π_obs π_pred : 𝒟 → ℝ≥0∞) (hπ_init : AEMeasurable π_init μΛ)
    {q : 𝒟} {A B : Set Λ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hsubA : A ⊆ Q ⁻¹' {q}) (hsubB : B ⊆ Q ⁻¹' {q})
    (hr0 : dciDensityRatio π_obs π_pred q ≠ 0) (hrtop : dciDensityRatio π_obs π_pred q ≠ ⊤) :
    dciUpdatedMeasure μΛ Q π_init π_obs π_pred A /
        dciUpdatedMeasure μΛ Q π_init π_obs π_pred B =
      (μΛ.withDensity π_init) A / (μΛ.withDensity π_init) B := by
  rw [dciUpdatedMeasure_apply_of_subset_contour μΛ Q π_init π_obs π_pred hπ_init hA hsubA,
    dciUpdatedMeasure_apply_of_subset_contour μΛ Q π_init π_obs π_pred hπ_init hB hsubB]
  exact ENNReal.mul_div_mul_left _ _ hr0 hrtop

/-- Uniqueness of the contour-constant data-consistent density ratio (`main.tex:496-497`): if a
measurable contour multiplier `lam ↦ g (Q lam)` reweights the initial measure
`μΛ.withDensity π_init` into a data-consistent pullback for `P_obs = μD.withDensity π_obs` and
`π_pred` is `μD`-a.e. strictly positive and finite, then `g ∘ Q` agrees
`(μΛ.withDensity π_init)`-a.e. with `dciDensityRatio π_obs π_pred ∘ Q` and produces
`dciUpdatedMeasure`. -/
theorem dciUpdatedMeasure_unique_of_contour_ratio
    (μΛ : Measure Λ) (μD : Measure 𝒟) [SigmaFinite μD] (Q : Λ → 𝒟)
    (π_init : Λ → ℝ≥0∞) (π_obs π_pred g : 𝒟 → ℝ≥0∞) (P_obs : Measure 𝒟)
    (hQ : Measurable Q) (hπ_init : Measurable π_init)
    (hπ_obs : Measurable π_obs) (hπ_pred : Measurable π_pred) (hg : Measurable g)
    (hpred : dciPredictedMeasure Q (μΛ.withDensity π_init) = μD.withDensity π_pred)
    (hobs : P_obs = μD.withDensity π_obs)
    (hfin : ∀ᵐ q ∂μD, π_pred q ≠ ⊤)
    (hpos : ∀ᵐ q ∂μD, 0 < π_pred q)
    (hdc : IsDataConsistentPullback Q P_obs
      ((μΛ.withDensity π_init).withDensity (fun lam ↦ g (Q lam)))) :
    (fun lam ↦ g (Q lam)) =ᵐ[μΛ.withDensity π_init]
        (fun lam ↦ dciDensityRatio π_obs π_pred (Q lam)) ∧
      (μΛ.withDensity π_init).withDensity (fun lam ↦ g (Q lam)) =
        dciUpdatedMeasure μΛ Q π_init π_obs π_pred := by
  have hwd_eq : μD.withDensity (fun q ↦ π_pred q * g q) = μD.withDensity π_obs := by
    ext E hE
    have hE_dc := hdc.apply hQ hE
    rw [withDensity_apply _ (hQ hE), ← setLIntegral_map hE hg hQ, ← dciPredictedMeasure_def,
      hpred, setLIntegral_withDensity_eq_setLIntegral_mul μD hπ_pred hg hE, hobs,
      withDensity_apply _ hE] at hE_dc
    rw [withDensity_apply _ hE, withDensity_apply _ hE]
    exact hE_dc
  have hae_mul : (fun q ↦ π_pred q * g q) =ᵐ[μD] π_obs :=
    (withDensity_eq_iff_of_sigmaFinite (hπ_pred.mul hg).aemeasurable hπ_obs.aemeasurable).1 hwd_eq
  have hae_q : g =ᵐ[μD] dciDensityRatio π_obs π_pred := by
    filter_upwards [hae_mul, hfin, hpos] with q hq hqf hqp
    rw [dciDensityRatio_apply, ← hq, mul_comm (π_pred q) (g q),
      ENNReal.mul_div_cancel_right hqp.ne' hqf]
  have hae_pred : g =ᵐ[dciPredictedMeasure Q (μΛ.withDensity π_init)]
      dciDensityRatio π_obs π_pred := by
    rw [hpred]
    exact (withDensity_absolutelyContinuous μD π_pred).ae_le hae_q
  have hae_lam : (fun lam ↦ g (Q lam)) =ᵐ[μΛ.withDensity π_init]
      (fun lam ↦ dciDensityRatio π_obs π_pred (Q lam)) :=
    ae_of_ae_map hQ.aemeasurable hae_pred
  refine ⟨hae_lam, ?_⟩
  rw [withDensity_congr_ae hae_lam,
    ← dciUpdatedMeasure_eq_withDensity_initial μΛ Q π_init π_obs π_pred hQ hπ_init hπ_obs hπ_pred]

end DataConsistencyTheorems

end

end Papers.arxiv_2212_04587
