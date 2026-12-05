module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ludwig Baringhaus and Rudolf Grübel, "Discrete mixture representations of parametric distribution
families: geometry and statistics", arXiv:2206.11094 (v1), https://arxiv.org/abs/2206.11094.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2206_11094.GeometricChiSquared
public import Papers.arxiv_2206_11094.GeometricExtensions

import TauCeti.Analysis.CompletelyMonotone.Bernstein.Kernel
import TauCeti.Probability.Distributions.ChiSquared.Basic

/-!
# Barycenter Pushforwards, Mixture Hull Inclusions, and Barycenter Convexity

Formalizes Dynkin's barycenter evaluation and pushforward formulas, barycentric convex hull
minimality, the mixture-hull inclusion formulas, measurable-section criteria for barycenter
convexity, and concrete barycenter-convexity and barycentric-extremality results for the central
odd-degree and one-degree-of-freedom noncentral chi-squared mixture hulls from Section 4 of
`arXiv:2206.11094v1`.

## Main declarations

* `barycenter_apply`, `barycenter_real_apply`, `isBarycenterConvex_isProbabilityMeasure`:
  barycenter evaluation and barycenter convexity of the ambient space of probability measures.
* `mem_mixtureHull_self`, `toMixtureHull`, `measurable_toMixtureHull`,
  `measurable_toProbabilityMeasureSet`, `barycenter_map_toMixtureHull_eq_bind`,
  `barycenter_map_kernel_eq_bind`, `mixtureHull_subset_isProbabilityMeasure`,
  `mixtureHull_subset_of_isBarycenterConvex`, `discreteMixtureHull_subset_of_isBarycenterConvex`:
  Giry pushforward representation of mixtures as barycenters and minimality of `mixtureHull` and
  `discreteMixtureHull` among barycenter-convex supersets.
* `discreteMixtureHull_subset_discreteMixtureHull_of_range_subset`,
  `discreteMixtureHull_subset_of_discreteMixtureRepr`,
  `mixtureHull_subset_discreteMixtureHull_of_measurable_weights`,
  `mixtureHull_subset_mixtureHull_of_bind`: mixture-of-mixtures hull inclusion theorems.
* `isBarycenterConvex_mixtureHull_of_measurable_section`,
  `isBarycenterConvex_discreteMixtureHull_of_measurable_weights`: general measurable-section and
  measurable-weight criteria for `IsBarycenterConvex`.
* `isBarycenterConvex_discreteMixtureHull_chiSquared_odd`, `isExtremeMeasure_chiSquared_odd`,
  `isBarycenterExtremeMeasure_chiSquared_odd`,
  `barycenterExtremeMeasures_discreteMixtureHull_chiSquared_odd`,
  `isBarycenterConvex_mixtureHull_noncentralChiSq_one`,
  `isBarycenterExtremeMeasure_noncentralChiSq_one`,
  `barycenterExtremeMeasures_mixtureHull_noncentralChiSq_one`: positive intended-domain
  barycenter-convexity and barycentric-extremality theorems for the chi-squared hulls.

## Source correspondence

From `BaringhausGruebelEJSfinal.tex` (`arXiv:2206.11094v1`):
* Section 4 (`\label{sec:geo}`, lines 647–659), Eq. (14) (`\label{eq:bary}`):
  `barycenter_apply`, `barycenter_real_apply`, `isBarycenterConvex_isProbabilityMeasure`.
* Section 4 (lines 667–676): `mem_mixtureHull_self`, `toMixtureHull`, `measurable_toMixtureHull`,
  `measurable_toProbabilityMeasureSet`, `barycenter_map_toMixtureHull_eq_bind`,
  `barycenter_map_kernel_eq_bind`, `mixtureHull_subset_isProbabilityMeasure`,
  `mixtureHull_subset_of_isBarycenterConvex`, `discreteMixtureHull_subset_of_isBarycenterConvex`,
  `isBarycenterConvex_mixtureHull_of_measurable_section`,
  `isBarycenterConvex_discreteMixtureHull_of_measurable_weights`.
* Section 4 (lines 678–703), Eq. (15) (`\label{eq:mixsubsets}`):
  `discreteMixtureHull_subset_discreteMixtureHull_of_range_subset`,
  `discreteMixtureHull_subset_of_discreteMixtureRepr`,
  `mixtureHull_subset_discreteMixtureHull_of_measurable_weights`,
  `mixtureHull_subset_mixtureHull_of_bind`.
* Section 4, Theorem 10(a) (`\label{thm:simplexchi}`, lines 707–733):
  `isBarycenterConvex_discreteMixtureHull_chiSquared_odd`, `isExtremeMeasure_chiSquared_odd`,
  `isBarycenterExtremeMeasure_chiSquared_odd`,
  `barycenterExtremeMeasures_discreteMixtureHull_chiSquared_odd`,
  `isBarycenterConvex_mixtureHull_noncentralChiSq_one`,
  `isBarycenterExtremeMeasure_noncentralChiSq_one`,
  `barycenterExtremeMeasures_mixtureHull_noncentralChiSq_one`.

-/

public section

noncomputable section

namespace Papers.arxiv_2206_11094

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology ProbabilityTheory

/-! ### Ambient probability space barycenters and barycenter convexity -/

section AmbientProbabilityBarycenter

variable {S : Type*} [MeasurableSpace S]

/-- Setwise evaluation of the barycenter `Ξ.bind Subtype.val` of a measure `Ξ` on a set `M` of
measures on `S`. -/
theorem barycenter_apply {M : Set (Measure S)} (Ξ : Measure M) {A : Set S} (hA : MeasurableSet A) :
    (Ξ.bind Subtype.val) A = ∫⁻ R : M, R.1 A ∂Ξ :=
  Measure.bind_apply hA measurable_subtype_coe.aemeasurable

/-- Real-valued setwise evaluation of the barycenter `Ξ.bind Subtype.val` for a probability measure
`Ξ` on a set `M` of probability measures. -/
theorem barycenter_real_apply {M : Set (Measure S)} (hM : ∀ P ∈ M, IsProbabilityMeasure P)
    (Ξ : Measure M) [IsProbabilityMeasure Ξ] {A : Set S} (hA : MeasurableSet A) :
    (Ξ.bind Subtype.val).real A = ∫ R : M, R.1.real A ∂Ξ := by
  have hm_real : Measurable fun R : M ↦ R.1.real A :=
    ENNReal.measurable_toReal.comp ((Measure.measurable_coe hA).comp measurable_subtype_coe)
  have hint : Integrable (fun R : M ↦ R.1.real A) Ξ := by
    refine Integrable.of_bound hm_real.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun R ↦ ?_)
    have _ : IsProbabilityMeasure R.1 := hM R.1 R.2
    rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  have hlin : ∫⁻ R : M, R.1 A ∂Ξ = ENNReal.ofReal (∫ R : M, R.1.real A ∂Ξ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)]
    refine lintegral_congr fun R ↦ ?_
    have _ : IsProbabilityMeasure R.1 := hM R.1 R.2
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top R.1 A)]
  rw [measureReal_def, barycenter_apply Ξ hA, hlin,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]

/-- The ambient set `{P : Measure S | IsProbabilityMeasure P}` of all probability measures on `S`
is barycenter convex. -/
theorem isBarycenterConvex_isProbabilityMeasure :
    IsBarycenterConvex {P : Measure S | IsProbabilityMeasure P} :=
  ⟨fun _ hP ↦ hP, fun _ _ ↦ isProbabilityMeasure_bind measurable_subtype_coe.aemeasurable
    (Filter.Eventually.of_forall fun R ↦ R.2)⟩

end AmbientProbabilityBarycenter

/-! ### Giry pushforward barycenters and minimality of mixture hulls -/

section GiryPushforwardAndMinimality

variable {E S : Type*} [MeasurableSpace E] [MeasurableSpace S]

/-- Every component `Q y` of a Giry-measurable family `Q : E → Measure S` belongs to its general
mixture hull `mixtureHull Q`. -/
theorem mem_mixtureHull_self {Q : E → Measure S} (hQ : Measurable Q) (y : E) :
    Q y ∈ mixtureHull Q :=
  ⟨Measure.dirac y, inferInstance, (Measure.dirac_bind hQ y).symm⟩

/-- Canonical map sending a parameter `y : E` to the component measure `Q y` viewed as an element
of `mixtureHull Q`. -/
def toMixtureHull {Q : E → Measure S} (hQ : Measurable Q) (y : E) : mixtureHull Q :=
  ⟨Q y, mem_mixtureHull_self hQ y⟩

/-- Unfolding lemma for `toMixtureHull`. -/
theorem toMixtureHull_def {Q : E → Measure S} (hQ : Measurable Q) :
    toMixtureHull hQ = fun y : E ↦ ⟨Q y, mem_mixtureHull_self hQ y⟩ := by rfl

/-- Coercion of `toMixtureHull hQ y` to `Measure S` recovers `Q y`. -/
@[simp, grind =]
theorem coe_toMixtureHull {Q : E → Measure S} (hQ : Measurable Q) (y : E) :
    (toMixtureHull hQ y : Measure S) = Q y := by rfl

/-- If `Q : E → Measure S` is Giry-measurable, then the canonical map `toMixtureHull hQ` into
`mixtureHull Q` (equipped with the trace Giry sigma-algebra) is measurable. -/
theorem measurable_toMixtureHull {Q : E → Measure S} (hQ : Measurable Q) :
    Measurable (toMixtureHull hQ) :=
  hQ.subtype_mk

/-- For a Giry-measurable family `Q : E → Measure S` of probability measures, the map
`y ↦ ⟨Q y, hQ_prob y⟩` into `{P : Measure S | IsProbabilityMeasure P}` is measurable and every
`Q`-mixture `τ.bind Q` is the barycenter of the pushforward of `τ` under this map. -/
theorem measurable_toProbabilityMeasureSet {Q : E → Measure S} (hQ : Measurable Q)
    (hQ_prob : ∀ y, IsProbabilityMeasure (Q y)) :
    Measurable (fun y : E ↦
        (⟨Q y, hQ_prob y⟩ : {P : Measure S | IsProbabilityMeasure P})) ∧
      ∀ τ : Measure E,
        (τ.map (fun y : E ↦
          (⟨Q y, hQ_prob y⟩ : {P : Measure S | IsProbabilityMeasure P}))).bind Subtype.val =
            τ.bind Q :=
  ⟨hQ.subtype_mk, fun _ ↦
    Measure.bind_map hQ.subtype_mk.aemeasurable measurable_subtype_coe.aemeasurable⟩

/-- If `Q : E → Measure S` is a Giry-measurable family of probability measures, then every member
of `mixtureHull Q` is a probability measure. -/
theorem mixtureHull_subset_isProbabilityMeasure {Q : E → Measure S} (hQ : Measurable Q)
    (hQ_prob : ∀ y, IsProbabilityMeasure (Q y)) :
    mixtureHull Q ⊆ {P : Measure S | IsProbabilityMeasure P} := by
  rintro P ⟨_, _, rfl⟩
  exact isProbabilityMeasure_bind hQ.aemeasurable (Filter.Eventually.of_forall hQ_prob)

/-- Every `Q`-mixture `τ.bind Q` coincides with the barycenter `(τ.map (toMixtureHull hQ)).bind
Subtype.val` of the pushforward of `τ` into `mixtureHull Q`. -/
theorem barycenter_map_toMixtureHull_eq_bind {Q : E → Measure S} (hQ : Measurable Q)
    (τ : Measure E) :
    (τ.map (toMixtureHull hQ)).bind Subtype.val = τ.bind Q :=
  Measure.bind_map (measurable_toMixtureHull hQ).aemeasurable measurable_subtype_coe.aemeasurable

/-- For a Markov kernel `κ : Kernel E S`, the mixed measure `τ.bind κ` coincides with the
barycenter of the pushforward of `τ` along `y ↦ κ y` into `{P : Measure S | IsProbabilityMeasure P}`
as well as into `mixtureHull κ`. -/
theorem barycenter_map_kernel_eq_bind (κ : Kernel E S) [IsMarkovKernel κ] (τ : Measure E) :
    (τ.map (fun y : E ↦
        (⟨κ y, ProbabilityTheory.IsMarkovKernel.isProbabilityMeasure y⟩ :
          {P : Measure S | IsProbabilityMeasure P}))).bind Subtype.val = τ.bind κ ∧
      (τ.map (toMixtureHull κ.measurable)).bind Subtype.val = τ.bind κ :=
  ⟨Measure.bind_map κ.measurable.subtype_mk.aemeasurable measurable_subtype_coe.aemeasurable,
    barycenter_map_toMixtureHull_eq_bind κ.measurable τ⟩

/-- Minimality of `mixtureHull Q` among barycenter-convex sets: every barycenter-convex set `M` of
probability measures containing all components `Q y` contains `mixtureHull Q`. -/
theorem mixtureHull_subset_of_isBarycenterConvex {M : Set (Measure S)}
    (hM : IsBarycenterConvex M) {Q : E → Measure S} (hQ : Measurable Q) (hQM : ∀ y, Q y ∈ M) :
    mixtureHull Q ⊆ M := by
  rintro P ⟨τ, hτ, rfl⟩
  let Φ : E → M := fun y ↦ ⟨Q y, hQM y⟩
  have hΦ : Measurable Φ := hQ.subtype_mk
  have hΞ : IsProbabilityMeasure (τ.map Φ) :=
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).mpr hτ
  exact (Measure.bind_map hΦ.aemeasurable measurable_subtype_coe.aemeasurable) ▸ hM.2 (τ.map Φ) hΞ

/-- Minimality of `discreteMixtureHull Q` among barycenter-convex sets on a countable index type:
every barycenter-convex set `M` containing all components `Q i` contains `discreteMixtureHull Q`. -/
theorem discreteMixtureHull_subset_of_isBarycenterConvex {I : Type*} [Countable I]
    {M : Set (Measure S)} (hM : IsBarycenterConvex M) {Q : I → Measure S} (hQM : ∀ i, Q i ∈ M) :
    discreteMixtureHull Q ⊆ M := by
  let _ : MeasurableSpace I := ⊤
  have _ : DiscreteMeasurableSpace I := ⟨fun _ ↦ trivial⟩
  rw [discreteMixtureHull_eq_mixtureHull Q]
  exact mixtureHull_subset_of_isBarycenterConvex hM Measurable.of_discrete hQM

end GiryPushforwardAndMinimality

/-! ### Mixture-of-mixtures hull inclusion theorems -/

section HullInclusions

variable {S : Type*} [MeasurableSpace S]

/-- If every member of a family `P` belongs to `discreteMixtureHull Q`, then
`discreteMixtureHull P ⊆ discreteMixtureHull Q`. -/
theorem discreteMixtureHull_subset_discreteMixtureHull_of_range_subset {Θ E : Type*}
    {P : Θ → Measure S} {Q : E → Measure S}
    (hsub : Set.range P ⊆ discreteMixtureHull Q) :
    discreteMixtureHull P ⊆ discreteMixtureHull Q := by
  rintro μ ⟨a, ha, hsum_a, rfl⟩
  exact sum_mem_discreteMixtureHull Q (fun θ ↦ hsub ⟨θ, rfl⟩) ha hsum_a

/-- If a family `P : Θ → Measure S` admits a discrete mixture representation in terms of `Q`, then
`discreteMixtureHull P ⊆ discreteMixtureHull Q`. -/
theorem discreteMixtureHull_subset_of_discreteMixtureRepr {Θ E : Type*}
    {P : Θ → Measure S} {Q : E → Measure S} {w : Θ → E → ℝ}
    (hw0 : ∀ θ i, 0 ≤ w θ i) (hws : ∀ θ, HasSum (w θ) 1)
    (hP : ∀ θ, P θ = Measure.sum fun i ↦ ENNReal.ofReal (w θ i) • Q i) :
    discreteMixtureHull P ⊆ discreteMixtureHull Q :=
  discreteMixtureHull_subset_discreteMixtureHull_of_range_subset <| by
    rintro _ ⟨θ, rfl⟩; exact ⟨w θ, hw0 θ, hws θ, hP θ⟩

/-- If `P : Θ → Measure S` admits a discrete mixture representation in terms of a countable family
`Q : E → Measure S` with measurably varying weights `θ ↦ w θ i`, then the general mixture hull
`mixtureHull P` is contained in `discreteMixtureHull Q`. -/
theorem mixtureHull_subset_discreteMixtureHull_of_measurable_weights {Θ E : Type*}
    [MeasurableSpace Θ] [Countable E] {P : Θ → Measure S} {Q : E → Measure S} {w : Θ → E → ℝ}
    (hw0 : ∀ θ i, 0 ≤ w θ i) (hws : ∀ θ, HasSum (w θ) 1)
    (hwm : ∀ i, Measurable (fun θ ↦ w θ i))
    (hP : ∀ θ, P θ = Measure.sum fun i ↦ ENNReal.ofReal (w θ i) • Q i) :
    mixtureHull P ⊆ discreteMixtureHull Q := by
  rintro μ ⟨τ, hτ, rfl⟩
  obtain ⟨hw'0, hw's, hbind⟩ :=
    measure_bind_sum_ofReal_smul Q w hw0 hws hwm hP (fun _ : Unit ↦ τ) (fun _ ↦ hτ)
  exact ⟨fun i ↦ ∫ θ, w θ i ∂τ, hw'0 (), hw's (), hbind ()⟩

/-- If every `P θ` arises as a `Q`-mixture `(τ θ).bind Q` for a Giry-measurable family of mixing
probability measures `τ : Θ → Measure E`, then `mixtureHull P ⊆ mixtureHull Q`. -/
theorem mixtureHull_subset_mixtureHull_of_bind {Θ E : Type*}
    [MeasurableSpace Θ] [MeasurableSpace E] {P : Θ → Measure S} {Q : E → Measure S}
    (hQ : Measurable Q) {τ : Θ → Measure E} (hτ : Measurable τ)
    (hτ_prob : ∀ θ, IsProbabilityMeasure (τ θ)) (hP : ∀ θ, P θ = (τ θ).bind Q) :
    mixtureHull P ⊆ mixtureHull Q := by
  rintro μ ⟨ρ, _, rfl⟩
  rw [funext hP]; exact bind_mem_mixtureHull_of_kernel Q hQ ρ τ hτ hτ_prob

end HullInclusions

/-! ### General measurable-section criteria for barycenter convexity -/

section MeasurableSectionCriteria

variable {S : Type*} [MeasurableSpace S]

/-- If `Q : E → Measure S` is a Giry-measurable family of probability measures and `mixtureHull Q`
admits a Giry-measurable mixing-measure section `ψ : mixtureHull Q → Measure E`, then
`mixtureHull Q` is barycenter convex. -/
theorem isBarycenterConvex_mixtureHull_of_measurable_section {E : Type*} [MeasurableSpace E]
    {Q : E → Measure S} (hQ : Measurable Q) (hQ_prob : ∀ y, IsProbabilityMeasure (Q y))
    {ψ : mixtureHull Q → Measure E} (hψ : Measurable ψ)
    (hψ_spec : ∀ R : mixtureHull Q, IsProbabilityMeasure (ψ R) ∧ R.1 = (ψ R).bind Q) :
    IsBarycenterConvex (mixtureHull Q) := by
  refine ⟨fun P hP ↦ mixtureHull_subset_isProbabilityMeasure hQ hQ_prob hP, fun Ξ _ ↦ ?_⟩
  refine ⟨Ξ.bind ψ, isProbabilityMeasure_bind hψ.aemeasurable
    (Filter.Eventually.of_forall fun R ↦ (hψ_spec R).1), ?_⟩
  rw [show (Subtype.val : mixtureHull Q → Measure S) = fun R ↦ (ψ R).bind Q from
    funext fun R ↦ (hψ_spec R).2]
  exact (Measure.bind_bind hψ.aemeasurable hQ.aemeasurable).symm

/-- If `Q : E → Measure S` is a countable family of probability measures and `discreteMixtureHull Q`
admits measurably varying mixing weights `w : discreteMixtureHull Q → E → ℝ`, then
`discreteMixtureHull Q` is barycenter convex. -/
theorem isBarycenterConvex_discreteMixtureHull_of_measurable_weights {E : Type*} [Countable E]
    {Q : E → Measure S} (hQ : ∀ i, IsProbabilityMeasure (Q i))
    {w : discreteMixtureHull Q → E → ℝ}
    (hw_meas : ∀ i, Measurable fun R : discreteMixtureHull Q ↦ w R i)
    (hw_spec : ∀ R : discreteMixtureHull Q,
      (∀ i, 0 ≤ w R i) ∧ HasSum (w R) 1 ∧
        R.1 = Measure.sum fun i ↦ ENNReal.ofReal (w R i) • Q i) :
    IsBarycenterConvex (discreteMixtureHull Q) := by
  refine ⟨?_, fun Ξ hΞ ↦ ?_⟩
  · rintro P ⟨u, hu0, hus, rfl⟩; refine ⟨?_⟩
    rw [measure_sum_ofReal_smul_apply Q u MeasurableSet.univ]
    simp_rw [fun i ↦ (hQ i).measure_univ, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hu0 hus.summable, hus.tsum_eq, ENNReal.ofReal_one]
  · obtain ⟨hw'0, hw's, hbind⟩ :=
      measure_bind_sum_ofReal_smul Q w (fun R i ↦ (hw_spec R).1 i) (fun R ↦ (hw_spec R).2.1)
        hw_meas (fun R ↦ (hw_spec R).2.2) (fun _ : Unit ↦ Ξ) (fun _ ↦ hΞ)
    exact ⟨fun i ↦ ∫ R, w R i ∂Ξ, hw'0 (), hw's (), hbind ()⟩

end MeasurableSectionCriteria

/-! ### Barycenter convexity and barycentric extremality for chi-squared mixture hulls -/

section ChiSquaredBarycenterConvexity

private lemma measurable_coeff_of_powerSeries_eq {α : Type*} [MeasurableSpace α]
    {c : α → ℕ → ℝ} {G : α → ℝ → ℝ}
    (hc0 : ∀ a n, 0 ≤ c a n) (hcs : ∀ a, HasSum (c a) 1)
    (hGm : ∀ v ∈ Set.Ioo (0 : ℝ) 1, Measurable fun a ↦ G a v)
    (hGeq : ∀ a, ∀ v ∈ Set.Ioo (0 : ℝ) 1, G a v = ∑' n : ℕ, c a n * v ^ n) :
    ∀ k : ℕ, Measurable fun a ↦ c a k := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    let v : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 2)
    have hv_pos : ∀ m, 0 < v m := fun m ↦ by dsimp only [v]; positivity
    have hv_lt1 : ∀ m, v m < 1 := fun m ↦ by
      dsimp only [v]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hv_mem : ∀ m, v m ∈ Set.Ioo (0 : ℝ) 1 := fun m ↦ ⟨hv_pos m, hv_lt1 m⟩
    let approx : ℕ → α → ℝ := fun m a ↦
      (G a (v m) - ∑ j ∈ Finset.range k, c a j * v m ^ j) / v m ^ k
    have happrox_meas : ∀ m, Measurable (approx m) := fun m ↦
      ((hGm (v m) (hv_mem m)).sub (Finset.measurable_sum (Finset.range k) fun j hj ↦
        (ih j (Finset.mem_range.mp hj)).mul_const _)).div_const _
    have htend : ∀ a, Tendsto (fun m ↦ approx m a) atTop (𝓝 (c a k)) := fun a ↦ by
      have hdecomp : ∀ m, approx m a =
          c a k + v m * ∑' n : ℕ, c a (n + 1 + k) * v m ^ n := fun m ↦ by
        let x := v m; have hx0 := hv_pos m; have hx1 := (hv_lt1 m).le
        have hs_x : Summable fun n : ℕ ↦ c a n * x ^ n :=
          Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hc0 a n) (pow_nonneg hx0.le n))
            (fun n ↦ mul_le_of_le_one_right (hc0 a n) (pow_le_one₀ hx0.le hx1)) (hcs a).summable
        have hs_xk : Summable fun n : ℕ ↦ c a (n + k) * x ^ (n + k) :=
          (summable_nat_add_iff k).mpr hs_x
        have h1 : G a x - ∑ j ∈ Finset.range k, c a j * x ^ j =
            ∑' n : ℕ, c a (n + k) * x ^ (n + k) := by
          rw [hGeq a x (hv_mem m), ← hs_x.sum_add_tsum_nat_add k, add_sub_cancel_left]
        have h2 : (∑' n : ℕ, c a (n + k) * x ^ (n + k)) =
            c a k * x ^ k + ∑' n : ℕ, c a (n + 1 + k) * x ^ (n + 1 + k) := by
          rw [← hs_xk.sum_add_tsum_nat_add 1, Finset.sum_range_one, zero_add]
        have h3 : (∑' n : ℕ, c a (n + 1 + k) * x ^ (n + 1 + k)) =
            x ^ (k + 1) * ∑' n : ℕ, c a (n + 1 + k) * x ^ n := by
          rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
        have hxk_ne : x ^ k ≠ 0 := pow_ne_zero k hx0.ne'
        change (G a x - ∑ j ∈ Finset.range k, c a j * x ^ j) / x ^ k =
          c a k + x * ∑' n : ℕ, c a (n + 1 + k) * x ^ n
        rw [h1, h2, h3, pow_succ, mul_assoc, add_div, mul_div_cancel_right₀ _ hxk_ne,
          mul_div_cancel_left₀ _ hxk_ne]
      have htail_le : ∀ m, (∑' n : ℕ, c a (n + 1 + k) * v m ^ n) ≤ 1 := fun m ↦ by
        have hs_tail : Summable fun n : ℕ ↦ c a (n + 1 + k) :=
          ((summable_nat_add_iff (k + 1)).mpr (hcs a).summable).congr fun n ↦ by
            rw [add_assoc, add_comm 1 k]
        have hs_v : Summable fun n : ℕ ↦ c a (n + 1 + k) * v m ^ n :=
          Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hc0 a _) (pow_nonneg (hv_pos m).le n))
            (fun n ↦ mul_le_of_le_one_right (hc0 a _) (pow_le_one₀ (hv_pos m).le (hv_lt1 m).le))
            hs_tail
        calc ∑' n : ℕ, c a (n + 1 + k) * v m ^ n
            ≤ ∑' n : ℕ, c a (n + 1 + k) := hs_v.tsum_le_tsum
              (fun n ↦ mul_le_of_le_one_right (hc0 a _) (pow_le_one₀ (hv_pos m).le (hv_lt1 m).le))
              hs_tail
          _ = ∑' n : ℕ, c a (n + (k + 1)) := tsum_congr fun n ↦ by rw [add_assoc, add_comm 1 k]
          _ ≤ (∑ j ∈ Finset.range (k + 1), c a j) + ∑' n : ℕ, c a (n + (k + 1)) :=
              le_add_of_nonneg_left (Finset.sum_nonneg fun j _ ↦ hc0 a j)
          _ = 1 := by rw [(hcs a).summable.sum_add_tsum_nat_add (k + 1), (hcs a).tsum_eq]
      have hv_tendsto : Tendsto v atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hupper : Tendsto (fun m ↦ c a k + v m) atTop (𝓝 (c a k)) := by
        simpa using tendsto_const_nhds.add hv_tendsto
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
        (fun m ↦ ?_) (fun m ↦ by rw [hdecomp m]; nlinarith [htail_le m, hv_pos m])
      rw [hdecomp m]
      exact le_add_of_nonneg_right (mul_nonneg (hv_pos m).le
        (tsum_nonneg fun n ↦ mul_nonneg (hc0 a _) (pow_nonneg (hv_pos m).le n)))
    exact measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr htend)

private def oddChiSqWeight
    (R : discreteMixtureHull fun k : ℕ ↦ chiSquaredMeasure (1 + 2 * (k : ℝ))) : ℕ → ℝ :=
  R.2.choose

private lemma oddChiSqWeight_spec
    (R : discreteMixtureHull fun k : ℕ ↦ chiSquaredMeasure (1 + 2 * (k : ℝ))) :
    (∀ k, 0 ≤ oddChiSqWeight R k) ∧ HasSum (oddChiSqWeight R) 1 ∧
      R.1 = Measure.sum fun k : ℕ ↦
        ENNReal.ofReal (oddChiSqWeight R k) • chiSquaredMeasure (1 + 2 * (k : ℝ)) :=
  R.2.choose_spec

private lemma oddChiSqWeight_eq_of_sum
    (R : discreteMixtureHull fun k : ℕ ↦ chiSquaredMeasure (1 + 2 * (k : ℝ)))
    {p : ℕ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hps : HasSum p 1)
    (hR : R.1 = Measure.sum fun k : ℕ ↦
      ENNReal.ofReal (p k) • chiSquaredMeasure (1 + 2 * (k : ℝ))) :
    oddChiSqWeight R = p :=
  chiSquared_odd_mixture_injective (oddChiSqWeight_spec R).1 hp0
    (oddChiSqWeight_spec R).2.1 hps ((oddChiSqWeight_spec R).2.2.symm.trans hR)

private lemma lintegral_truncExp_chiSquared_odd (k : ℕ) {v : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    let u : ℝ := -(1 - v) / (2 * v)
    ∫⁻ x : ℝ, ENNReal.ofReal (if 0 ≤ x then Real.exp (u * x) else 0)
        ∂chiSquaredMeasure (1 + 2 * (k : ℝ)) =
      ENNReal.ofReal (v ^ (1 / 2 : ℝ) * v ^ k) := by
  intro u
  have hu : u < 0 := div_neg_of_neg_of_pos (by linarith [hv.2]) (by linarith [hv.1])
  have h12u : 1 - 2 * u = v⁻¹ := by have := hv.1.ne'; dsimp only [u]; field_simp; ring
  have hd : 0 ≤ 1 + 2 * (k : ℝ) := by positivity
  have _ : IsProbabilityMeasure (chiSquaredMeasure (1 + 2 * (k : ℝ))) :=
    isProbabilityMeasure_chiSquaredMeasure hd
  have hae : (fun x : ℝ ↦ ENNReal.ofReal (if 0 ≤ x then Real.exp (u * x) else 0)) =ᵐ[
      chiSquaredMeasure (1 + 2 * (k : ℝ))] fun x ↦ ENNReal.ofReal (Real.exp (u * x)) :=
    (ae_nonneg_chiSquaredMeasure (1 + 2 * (k : ℝ))).mono fun x hx ↦ by simp [hx]
  have hmgf : (∫ x : ℝ, Real.exp (u * x) ∂chiSquaredMeasure (1 + 2 * (k : ℝ))) =
      (1 - 2 * u) ^ (-((1 + 2 * (k : ℝ)) / 2)) := by
    simpa only [mgf, id_eq] using mgf_id_chiSquaredMeasure hd (hu.trans (by norm_num))
  have hint : Integrable (fun x : ℝ ↦ Real.exp (u * x))
      (chiSquaredMeasure (1 + 2 * (k : ℝ))) :=
    mgf_pos_iff.mp (by rw [mgf, hmgf, h12u]; exact Real.rpow_pos_of_pos (inv_pos.mpr hv.1) _)
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), hmgf, h12u,
    ← Real.rpow_neg_one v, ← Real.rpow_mul hv.1.le,
    show (-1 : ℝ) * -((1 + 2 * (k : ℝ)) / 2) = 1 / 2 + (k : ℝ) by ring,
    Real.rpow_add hv.1, Real.rpow_natCast]

private lemma measurable_oddChiSqWeight (k : ℕ) :
    Measurable fun R : discreteMixtureHull (fun n : ℕ ↦ chiSquaredMeasure (1 + 2 * (n : ℝ))) ↦
      oddChiSqWeight R k := by
  let M_odd := discreteMixtureHull fun n : ℕ ↦ chiSquaredMeasure (1 + 2 * (n : ℝ))
  let g : ℝ → ℝ → ℝ := fun v x ↦ if 0 ≤ x then Real.exp ((-(1 - v) / (2 * v)) * x) else 0
  let G : M_odd → ℝ → ℝ := fun R v ↦
    v ^ (-(1 / 2 : ℝ)) * (∫⁻ x : ℝ, ENNReal.ofReal (g v x) ∂R.1).toReal
  have hg_meas : ∀ v : ℝ, Measurable (g v) := fun _ ↦
    Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
  have hGm : ∀ v ∈ Set.Ioo (0 : ℝ) 1, Measurable fun R : M_odd ↦ G R v := fun v _ ↦
    measurable_const.mul (ENNReal.measurable_toReal.comp
      ((Measure.measurable_lintegral (hg_meas v).ennreal_ofReal).comp measurable_subtype_coe))
  have hGeq : ∀ (R : M_odd), ∀ v ∈ Set.Ioo (0 : ℝ) 1,
      G R v = ∑' n : ℕ, oddChiSqWeight R n * v ^ n := fun R v hv ↦ by
    obtain ⟨hw0, hws, hR⟩ := oddChiSqWeight_spec R
    have hv_prod_le : ∀ n : ℕ, v ^ (1 / 2 : ℝ) * v ^ n ≤ 1 := fun n ↦ by
      simpa using mul_le_mul (Real.rpow_le_one hv.1.le hv.2.le (by norm_num))
        (pow_le_one₀ hv.1.le hv.2.le) (pow_nonneg hv.1.le n) zero_le_one
    have hsumm : Summable fun n : ℕ ↦ oddChiSqWeight R n * (v ^ (1 / 2 : ℝ) * v ^ n) :=
      Summable.of_nonneg_of_le (fun n ↦ by have := hw0 n; have := hv.1; positivity)
        (fun n ↦ mul_le_of_le_one_right (hw0 n) (hv_prod_le n)) hws.summable
    have hlint : ∫⁻ x : ℝ, ENNReal.ofReal (g v x) ∂R.1 =
        ENNReal.ofReal (∑' n : ℕ, oddChiSqWeight R n * (v ^ (1 / 2 : ℝ) * v ^ n)) := by
      rw [hR, lintegral_sum_measure]
      simp only [g, lintegral_smul_measure, smul_eq_mul, lintegral_truncExp_chiSquared_odd _ hv]
      rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by have := hw0 n; have := hv.1; positivity) hsumm]
      exact tsum_congr fun n ↦ (ENNReal.ofReal_mul (hw0 n)).symm
    dsimp only [G]
    rw [hlint, ENNReal.toReal_ofReal
      (tsum_nonneg fun n ↦ by have := hw0 n; have := hv.1; positivity), ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    calc v ^ (-(1 / 2 : ℝ)) * (oddChiSqWeight R n * (v ^ (1 / 2 : ℝ) * v ^ n))
        = oddChiSqWeight R n * ((v ^ (-(1 / 2 : ℝ)) * v ^ (1 / 2 : ℝ)) * v ^ n) := by ring
      _ = oddChiSqWeight R n * v ^ n := by
          rw [← Real.rpow_add hv.1, neg_add_cancel, Real.rpow_zero, one_mul]
  exact measurable_coeff_of_powerSeries_eq
    (fun R ↦ (oddChiSqWeight_spec R).1) (fun R ↦ (oddChiSqWeight_spec R).2.1) hGm hGeq k

/-- The discrete mixture hull `Mix {χ²_{1 + 2k} : k ∈ ℕ}` of odd-degree central chi-squared
distributions is barycenter convex. -/
theorem isBarycenterConvex_discreteMixtureHull_chiSquared_odd :
    IsBarycenterConvex (discreteMixtureHull fun k : ℕ ↦ chiSquaredMeasure (1 + 2 * (k : ℝ))) :=
  isBarycenterConvex_discreteMixtureHull_of_measurable_weights
    (fun _ ↦ isProbabilityMeasure_chiSquaredMeasure (by positivity))
    measurable_oddChiSqWeight oddChiSqWeight_spec

/-- Every odd-degree central chi-squared distribution `χ²_{1 + 2k}` is a classical extreme point
of `Mix {χ²_{1 + 2n} : n ∈ ℕ}`. -/
theorem isExtremeMeasure_chiSquared_odd (k : ℕ) :
    IsExtremeMeasure (discreteMixtureHull fun n : ℕ ↦ chiSquaredMeasure (1 + 2 * (n : ℝ)))
      (chiSquaredMeasure (1 + 2 * (k : ℝ))) := by
  have hmem_self : ∀ m : ℕ, chiSquaredMeasure (1 + 2 * (m : ℝ)) =
      Measure.sum fun n : ℕ ↦ ENNReal.ofReal (if n = m then (1 : ℝ) else 0) •
        chiSquaredMeasure (1 + 2 * (n : ℝ)) := fun m ↦ by
    ext s hs; simp only [Measure.sum_apply _ hs, _root_.smul_apply, smul_eq_mul]
    rw [tsum_eq_single m (fun n hn ↦ by simp [hn])]; simp
  refine ⟨⟨fun n ↦ if n = k then 1 else 0, fun n ↦ by dsimp only; split_ifs <;> norm_num,
    hasSum_ite_eq k (1 : ℝ), hmem_self k⟩, ?_⟩
  rintro P₁ P₂ ⟨w₁, hw₁, hs₁, rfl⟩ ⟨w₂, hw₂, hs₂, rfl⟩ α hα0 hα1 hdecomp
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hcomb : ENNReal.ofReal α •
        (Measure.sum fun n : ℕ ↦ ENNReal.ofReal (w₁ n) • chiSquaredMeasure (1 + 2 * (n : ℝ))) +
      ENNReal.ofReal (1 - α) •
        (Measure.sum fun n : ℕ ↦ ENNReal.ofReal (w₂ n) • chiSquaredMeasure (1 + 2 * (n : ℝ))) =
      Measure.sum fun n : ℕ ↦
        ENNReal.ofReal (α * w₁ n + (1 - α) * w₂ n) • chiSquaredMeasure (1 + 2 * (n : ℝ)) := by
    ext s hs
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, Measure.sum_apply _ hs]
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_congr fun n ↦ ?_
    rw [ENNReal.ofReal_add (mul_nonneg hα0.le (hw₁ n)) (mul_nonneg h1α.le (hw₂ n)),
      ENNReal.ofReal_mul hα0.le, ENNReal.ofReal_mul h1α.le, add_mul, mul_assoc, mul_assoc]
  have hs_comb : HasSum (fun n ↦ α * w₁ n + (1 - α) * w₂ n) 1 := by
    simpa [mul_one, add_sub_cancel] using (hs₁.mul_left α).add (hs₂.mul_left (1 - α))
  have hw_eq := chiSquared_odd_mixture_injective (fun n ↦ by split_ifs <;> norm_num)
    (fun n ↦ add_nonneg (mul_nonneg hα0.le (hw₁ n)) (mul_nonneg h1α.le (hw₂ n)))
    (hasSum_ite_eq k (1 : ℝ)) hs_comb ((hmem_self k).symm.trans (hdecomp.trans hcomb))
  suffices w₁ = w₂ by rw [this]
  funext n; have hn := congrFun hw_eq n
  split_ifs at hn with hnk
  · nlinarith [le_hasSum hs₁ n (fun i _ ↦ hw₁ i), le_hasSum hs₂ n (fun i _ ↦ hw₂ i)]
  · nlinarith [hw₁ n, hw₂ n]

/-- Every odd-degree central chi-squared distribution `χ²_{1 + 2k}` is a barycentric extreme point
of `Mix {χ²_{1 + 2n} : n ∈ ℕ}`. -/
theorem isBarycenterExtremeMeasure_chiSquared_odd (k : ℕ) :
    IsBarycenterExtremeMeasure
      (discreteMixtureHull fun n : ℕ ↦ chiSquaredMeasure (1 + 2 * (n : ℝ)))
      (chiSquaredMeasure (1 + 2 * (k : ℝ))) :=
  (isBarycenterExtremeMeasure_iff_isExtremeMeasure
    isBarycenterConvex_discreteMixtureHull_chiSquared_odd).mpr
    (isExtremeMeasure_chiSquared_odd k)

/-- The barycentric extreme points of `Mix {χ²_{1 + 2k} : k ∈ ℕ}` are precisely the odd-degree
central chi-squared distributions `{χ²_{1 + 2k} : k ∈ ℕ}`. -/
theorem barycenterExtremeMeasures_discreteMixtureHull_chiSquared_odd :
    {P : Measure ℝ |
      IsBarycenterExtremeMeasure
        (discreteMixtureHull fun k : ℕ ↦ chiSquaredMeasure (1 + 2 * (k : ℝ))) P} =
      Set.range (fun k : ℕ ↦ chiSquaredMeasure (1 + 2 * (k : ℝ))) := by
  ext P; simp only [Set.mem_ofPred_eq,
    isBarycenterExtremeMeasure_iff_isExtremeMeasure
      isBarycenterConvex_discreteMixtureHull_chiSquared_odd]
  exact ⟨extreme_subset_range_of_discreteMixtureHull _,
    fun ⟨k, hk⟩ ↦ hk ▸ isExtremeMeasure_chiSquared_odd k⟩

private def ncOneMixingMeasure
    (R : mixtureHull fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure 1 θ) : Measure ℝ≥0 :=
  (existsUnique_mixing_measure_noncentralChiSq_one R.2).choose.1

private instance isProbabilityMeasure_ncOneMixingMeasure
    (R : mixtureHull fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure 1 θ) :
    IsProbabilityMeasure (ncOneMixingMeasure R) :=
  (existsUnique_mixing_measure_noncentralChiSq_one R.2).choose.2

private lemma ncOneMixingMeasure_bind_eq
    (R : mixtureHull fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure 1 θ) :
    R.1 = (ncOneMixingMeasure R).bind (noncentralChiSquaredMeasure 1) :=
  (existsUnique_mixing_measure_noncentralChiSq_one R.2).choose_spec.1

private def ncOneHalfMixingMeasure
    (R : mixtureHull fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure 1 θ) : Measure ℝ≥0 :=
  (ncOneMixingMeasure R).map (· / 2)

private instance isProbabilityMeasure_ncOneHalfMixingMeasure
    (R : mixtureHull fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure 1 θ) :
    IsProbabilityMeasure (ncOneHalfMixingMeasure R) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_id.div_const 2).aemeasurable).mpr inferInstance

private lemma map_two_mul_ncOneHalfMixingMeasure
    (R : mixtureHull fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure 1 θ) :
    (ncOneHalfMixingMeasure R).map (2 * ·) = ncOneMixingMeasure R := by
  have hmul2 : Measurable (fun x : ℝ≥0 ↦ 2 * x) := measurable_const.mul measurable_id
  have hdiv2 : Measurable (fun x : ℝ≥0 ↦ x / 2) := measurable_id.div_const 2
  rw [ncOneHalfMixingMeasure, Measure.map_map hmul2 hdiv2,
    show (fun x : ℝ≥0 ↦ 2 * x) ∘ (· / 2) = id by funext x; simp [mul_div_cancel₀], Measure.map_id]

private def scaledPoissonCoeff (r : ℕ)
    (R : mixtureHull fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure 1 θ) (j : ℕ) : ℝ :=
  ∫ x : ℝ≥0, Real.exp (-((3 / 2 : ℝ) ^ r) * (x : ℝ)) *
      (((3 / 2 : ℝ) ^ r) * (x : ℝ)) ^ j / (j.factorial : ℝ) ∂ncOneHalfMixingMeasure R

private lemma exp_neg_mul_pow_div_factorial_le_one {u : ℝ} (hu : 0 ≤ u) (N : ℕ) :
    Real.exp (-u) * u ^ N / (N.factorial : ℝ) ≤ 1 := by
  calc Real.exp (-u) * u ^ N / (N.factorial : ℝ)
      = Real.exp (-u) * (u ^ N / (N.factorial : ℝ)) := by ring
    _ ≤ Real.exp (-u) * Real.exp u :=
        mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp u hu N) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private lemma integrable_scaledPoissonIntegrand (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (A : ℝ) (hA : 0 ≤ A) (j : ℕ) :
    Integrable (fun x : ℝ≥0 ↦
      Real.exp (-A * (x : ℝ)) * (A * (x : ℝ)) ^ j / (j.factorial : ℝ)) μ := by
  refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by have := mul_nonneg hA x.coe_nonneg; positivity),
    show -A * (x : ℝ) = -(A * (x : ℝ)) by ring]
  exact exp_neg_mul_pow_div_factorial_le_one (mul_nonneg hA x.coe_nonneg) j

private lemma choose_div_factorial_eq (j m : ℕ) :
    ((j + m).choose j : ℝ) / ((j + m).factorial : ℝ) =
      1 / ((j.factorial : ℝ) * (m.factorial : ℝ)) := by
  have hcast : ((j + m).choose j : ℝ) * (m.factorial : ℝ) * (j.factorial : ℝ) =
      ((j + m).factorial : ℝ) := by
    exact_mod_cast (by
      simpa [add_comm, Nat.choose_symm_add] using Nat.add_choose_mul_factorial_mul_factorial m j :
        (j + m).choose j * m.factorial * j.factorial = (j + m).factorial)
  have hj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hjm : ((j + m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + m))
  rw [div_eq_div_iff hjm (mul_ne_zero hj hm), one_mul, ← hcast]; ring

private lemma summable_choose_half_pow (j : ℕ) :
    Summable fun m : ℕ ↦ ((j + m).choose j : ℝ) * (3 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ m := by
  have hgeom : Summable fun n : ℕ ↦ (n : ℝ) ^ j * (1 / 2 : ℝ) ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one j (by norm_num)
  have hshift : Summable fun m : ℕ ↦
      (3 : ℝ) ^ j * (((j + m : ℕ) : ℝ) ^ j * (1 / 2 : ℝ) ^ (j + m)) :=
    (((summable_nat_add_iff j).mpr hgeom).congr fun m ↦ by rw [add_comm]).mul_left ((3 : ℝ) ^ j)
  refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) hshift
  have hch_nat : (j + m).choose j ≤ (j + m) ^ j := by
    have h1 : 1 * (j + m).choose j ≤ j.factorial * (j + m).choose j :=
      Nat.mul_le_mul_right _ (Nat.factorial_pos j)
    rw [one_mul, ← Nat.descFactorial_eq_factorial_mul_choose] at h1
    exact h1.trans (Nat.descFactorial_le_pow (j + m) j)
  have hch : ((j + m).choose j : ℝ) ≤ ((j + m : ℕ) : ℝ) ^ j := by exact_mod_cast hch_nat
  calc ((j + m).choose j : ℝ) * (3 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ m
      = (3 : ℝ) ^ j * (((j + m).choose j : ℝ) * (1 / 2 : ℝ) ^ (j + m)) := by
          rw [show (3 / 2 : ℝ) = 3 * (1 / 2) by norm_num, mul_pow, pow_add]; ring
    _ ≤ (3 : ℝ) ^ j * (((j + m : ℕ) : ℝ) ^ j * (1 / 2 : ℝ) ^ (j + m)) := by gcongr

private lemma integral_sum_range {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : ℕ → α → ℝ} (M : ℕ) (hf : ∀ m, Integrable (f m) μ) :
    ∫ x, (∑ m ∈ Finset.range M, f m x) ∂μ = ∑ m ∈ Finset.range M, ∫ x, f m x ∂μ := by
  suffices Integrable (fun x ↦ ∑ m ∈ Finset.range M, f m x) μ ∧
      ∫ x, (∑ m ∈ Finset.range M, f m x) ∂μ = ∑ m ∈ Finset.range M, ∫ x, f m x ∂μ from this.2
  induction M with
  | zero => simp
  | succ M ih =>
    simp_rw [Finset.sum_range_succ]
    exact ⟨ih.1.add (hf M), by rw [integral_add ih.1 (hf M), ih.2]⟩

private lemma scaledPoissonCoeff_zero_eq
    (R : mixtureHull fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure 1 θ) (j : ℕ) :
    scaledPoissonCoeff 0 R j =
      oddChiSqWeight ⟨R.1, mixtureHull_noncentralChiSq_one_ssubset.subset R.2⟩ j := by
  let ρ := ncOneHalfMixingMeasure R; let μ := mixedPoissonMeasure ρ
  have hhalf : Measurable (fun θ : ℝ≥0 ↦ θ / 2) := measurable_id.div_const 2
  have hbind : (ncOneMixingMeasure R).bind (noncentralChiSquaredMeasure 1) =
      μ.bind (fun n : ℕ ↦ chiSquaredMeasure (1 + 2 * (n : ℝ))) := by
    rw [show noncentralChiSquaredMeasure 1 = fun θ : ℝ≥0 ↦ (poissonMeasure (θ / 2)).bind
        fun n : ℕ ↦ chiSquaredMeasure (1 + 2 * (n : ℝ)) from
          funext (noncentralChiSquaredMeasure_of_nonneg zero_le_one),
      ← Measure.bind_bind (show Measurable fun θ : ℝ≥0 ↦ poissonMeasure (θ / 2) from
        measurable_poissonMeasure.comp hhalf).aemeasurable .of_discrete]
    dsimp only [μ, ρ, ncOneHalfMixingMeasure]
    rw [mixedPoissonMeasure_def,
      Measure.bind_map hhalf.aemeasurable measurable_poissonMeasure.aemeasurable]
  have hsum_R : R.1 = Measure.sum fun n : ℕ ↦
      ENNReal.ofReal (μ.real {n}) • chiSquaredMeasure (1 + 2 * (n : ℝ)) := by
    rw [ncOneMixingMeasure_bind_eq R, hbind]; ext s hs
    rw [Measure.bind_apply hs .of_discrete, lintegral_countable', Measure.sum_apply _ hs]
    exact tsum_congr fun n ↦ by
      rw [_root_.smul_apply, smul_eq_mul, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top μ _), mul_comm]
  have htsum : ∑' n : ℕ, μ {n} = 1 := by
    rw [← measure_iUnion (fun _ _ hij ↦ Set.disjoint_singleton.mpr hij) measurableSet_singleton,
      show (⋃ n : ℕ, ({n} : Set ℕ)) = Set.univ by ext; simp, measure_univ]
  have hsumm : Summable fun n : ℕ ↦ μ.real {n} := by
    simp_rw [measureReal_def]; exact ENNReal.summable_toReal (htsum ▸ ENNReal.one_ne_top)
  have hprob_nat : HasSum (fun n : ℕ ↦ μ.real {n}) 1 := (show ∑' n : ℕ, μ.real {n} = 1 by
    simp_rw [measureReal_def]
    rw [← ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top μ _, htsum, ENNReal.toReal_one]) ▸
    hsumm.hasSum
  have hw := oddChiSqWeight_eq_of_sum ⟨R.1, mixtureHull_noncentralChiSq_one_ssubset.subset R.2⟩
    (fun _ ↦ measureReal_nonneg) hprob_nat hsum_R
  rw [congrFun hw j]; dsimp only [μ, scaledPoissonCoeff]; rw [mixedPoissonMeasure_real_singleton]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [pow_zero])

private lemma measurable_scaledPoissonCoeff (r : ℕ) :
    ∀ j : ℕ, Measurable fun R : mixtureHull (fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure 1 θ) ↦
      scaledPoissonCoeff r R j := by
  let M_nc := mixtureHull fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure 1 θ
  induction r with
  | zero =>
    intro j
    let incl : M_nc → discreteMixtureHull (fun n : ℕ ↦ chiSquaredMeasure (1 + 2 * (n : ℝ))) :=
      fun R ↦ ⟨R.1, mixtureHull_noncentralChiSq_one_ssubset.subset R.2⟩
    rw [show (fun R : M_nc ↦ scaledPoissonCoeff 0 R j) =
      fun R ↦ oddChiSqWeight (incl R) j from funext fun R ↦ scaledPoissonCoeff_zero_eq R j]
    exact (measurable_oddChiSqWeight j).comp measurable_subtype_coe.subtype_mk
  | succ r ih =>
    intro j
    let c : ℕ → ℝ := fun m ↦ ((j + m).choose j : ℝ) * (3 / 2 : ℝ) ^ j * (-1 / 2 : ℝ) ^ m
    let c_abs : ℕ → ℝ := fun m ↦ ((j + m).choose j : ℝ) * (3 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ m
    have hc_summ : Summable c_abs := summable_choose_half_pow j
    let S : ℕ → M_nc → ℝ := fun M R ↦ ∑ m ∈ Finset.range M, c m * scaledPoissonCoeff r R (j + m)
    have hS_meas : ∀ M, Measurable (S M) := fun M ↦
      Finset.measurable_sum (Finset.range M) fun m _ ↦ measurable_const.mul (ih (j + m))
    have htend : ∀ R : M_nc, Tendsto (fun M ↦ S M R) atTop (𝓝 (scaledPoissonCoeff (r + 1) R j)) :=
      fun R ↦ by
        let A : ℝ := (3 / 2 : ℝ) ^ r
        have hA : 0 ≤ A := by dsimp only [A]; positivity
        let term : ℕ → ℝ≥0 → ℝ := fun m x ↦
          c m * (Real.exp (-A * (x : ℝ)) * (A * (x : ℝ)) ^ (j + m) / ((j + m).factorial : ℝ))
        have hS_int : ∀ M, S M R =
            ∫ x : ℝ≥0, (∑ m ∈ Finset.range M, term m x) ∂ncOneHalfMixingMeasure R := fun M ↦ by
          dsimp only [S, scaledPoissonCoeff, term, A]
          rw [integral_sum_range _ M fun m ↦
            (integrable_scaledPoissonIntegrand _ _ hA (j + m)).const_mul (c m)]
          exact Finset.sum_congr rfl fun m _ ↦ (integral_const_mul _ _).symm
        simp_rw [hS_int]
        refine tendsto_integral_of_dominated_convergence (fun _ : ℝ≥0 ↦ ∑' m : ℕ, c_abs m)
          (fun M ↦ Continuous.aestronglyMeasurable (by dsimp only [term, c]; fun_prop))
          (integrable_const _) (fun M ↦ Filter.Eventually.of_forall fun x ↦ ?_)
          (Filter.Eventually.of_forall fun x ↦ ?_)
        · calc ‖∑ m ∈ Finset.range M, term m x‖
              ≤ ∑ m ∈ Finset.range M, ‖term m x‖ := norm_sum_le _ _
            _ ≤ ∑ m ∈ Finset.range M, c_abs m := Finset.sum_le_sum fun m _ ↦ by
                have hf_nn : 0 ≤ Real.exp (-A * (x : ℝ)) * (A * (x : ℝ)) ^ (j + m) /
                    ((j + m).factorial : ℝ) := by positivity
                have hf_le : Real.exp (-A * (x : ℝ)) * (A * (x : ℝ)) ^ (j + m) /
                    ((j + m).factorial : ℝ) ≤ 1 := by
                  rw [show -A * (x : ℝ) = -(A * (x : ℝ)) by ring]
                  exact exp_neg_mul_pow_div_factorial_le_one (mul_nonneg hA x.coe_nonneg) (j + m)
                have hc_norm : ‖c m‖ = c_abs m := by
                  dsimp only [c, c_abs]
                  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
                    abs_of_nonneg (by positivity), abs_pow, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
                rw [norm_mul, hc_norm, Real.norm_of_nonneg hf_nn]
                exact mul_le_of_le_one_right (by dsimp only [c_abs]; positivity) hf_le
            _ ≤ ∑' m : ℕ, c_abs m := hc_summ.sum_le_tsum (Finset.range M)
                (fun _ _ ↦ by dsimp only [c_abs]; positivity)
        · let u : ℝ := A * (x : ℝ)
          have hterm_eq : ∀ m : ℕ, term m x =
              (Real.exp (-u) * ((3 / 2 : ℝ) * u) ^ j / (j.factorial : ℝ)) *
                (((-1 / 2 : ℝ) * u) ^ m / (m.factorial : ℝ)) := fun m ↦ by
            dsimp only [term, c, u]
            calc ((j + m).choose j : ℝ) * (3 / 2 : ℝ) ^ j * (-1 / 2 : ℝ) ^ m *
                  (Real.exp (-A * (x : ℝ)) * (A * (x : ℝ)) ^ (j + m) / ((j + m).factorial : ℝ))
                = (((j + m).choose j : ℝ) / ((j + m).factorial : ℝ)) *
                    (Real.exp (-u) * (3 / 2 : ℝ) ^ j * (-1 / 2 : ℝ) ^ m * u ^ (j + m)) := by
                    dsimp only [u]; ring
              _ = (1 / ((j.factorial : ℝ) * (m.factorial : ℝ))) *
                    (Real.exp (-u) * (3 / 2 : ℝ) ^ j * (-1 / 2 : ℝ) ^ m * (u ^ j * u ^ m)) := by
                    rw [choose_div_factorial_eq j m, pow_add]
              _ = (Real.exp (-u) * ((3 / 2 : ℝ) * u) ^ j / (j.factorial : ℝ)) *
                    (((-1 / 2 : ℝ) * u) ^ m / (m.factorial : ℝ)) := by ring
          simp_rw [hterm_eq]
          have hexp : HasSum (fun m : ℕ ↦ ((-1 / 2 : ℝ) * u) ^ m / (m.factorial : ℝ))
              (Real.exp ((-1 / 2 : ℝ) * u)) :=
            Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp ((-1 / 2 : ℝ) * u)
          have hmul := (hexp.mul_left
            (Real.exp (-u) * ((3 / 2 : ℝ) * u) ^ j / (j.factorial : ℝ))).tendsto_sum_nat
          have htarget : (Real.exp (-u) * ((3 / 2 : ℝ) * u) ^ j / (j.factorial : ℝ)) *
              Real.exp ((-1 / 2 : ℝ) * u) =
              Real.exp (-((3 / 2 : ℝ) ^ (r + 1)) * (x : ℝ)) *
                (((3 / 2 : ℝ) ^ (r + 1)) * (x : ℝ)) ^ j / (j.factorial : ℝ) := by
            have hpow : (3 / 2 : ℝ) ^ (r + 1) * (x : ℝ) = (3 / 2 : ℝ) * u := by
              dsimp only [u, A]; ring
            have hexp_sum : Real.exp (-u) * Real.exp ((-1 / 2 : ℝ) * u) =
                Real.exp (-((3 / 2 : ℝ) ^ (r + 1)) * (x : ℝ)) := by
              rw [← Real.exp_add]; congr 1; dsimp only [u, A]; ring
            calc (Real.exp (-u) * ((3 / 2 : ℝ) * u) ^ j / (j.factorial : ℝ)) *
                  Real.exp ((-1 / 2 : ℝ) * u)
                = (Real.exp (-u) * Real.exp ((-1 / 2 : ℝ) * u)) *
                    ((3 / 2 : ℝ) * u) ^ j / (j.factorial : ℝ) := by ring
              _ = Real.exp (-((3 / 2 : ℝ) ^ (r + 1)) * (x : ℝ)) *
                    (((3 / 2 : ℝ) ^ (r + 1)) * (x : ℝ)) ^ j / (j.factorial : ℝ) := by
                    rw [hexp_sum, hpow]
          rwa [htarget] at hmul
    exact measurable_of_tendsto_metrizable hS_meas (tendsto_pi_nhds.mpr htend)

private lemma natCast_lt_three_halves_even_pow (n : ℕ) : (n : ℝ) < (3 / 2 : ℝ) ^ (2 * n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · norm_num
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hpow : (3 / 2 : ℝ) ^ (2 * (n + 1)) = (9 / 4 : ℝ) * (3 / 2 : ℝ) ^ (2 * n) := by
        rw [Nat.mul_add, pow_add]; norm_num; ring
      push_cast; linarith

private lemma measurable_laplaceTransform_ncOneHalfMixingMeasure (n : ℕ) :
    Measurable fun R : mixtureHull (fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure 1 θ) ↦
      TauCeti.laplaceTransform (ncOneHalfMixingMeasure R) (n : ℝ) := by
  let M_nc := mixtureHull fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure 1 θ
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [show (fun R : M_nc ↦
        TauCeti.laplaceTransform (ncOneHalfMixingMeasure R) ((0 : ℕ) : ℝ)) = fun _ ↦ 1 from
      funext fun _ ↦ by simp [TauCeti.laplaceTransform_zero]]
    exact measurable_const
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    let A : ℝ := (3 / 2 : ℝ) ^ (2 * n)
    have hA_gt : (n : ℝ) < A := natCast_lt_three_halves_even_pow n
    have hA_pos : 0 < A := hn_pos.trans hA_gt
    let q : ℝ := 1 - (n : ℝ) / A
    have hq_pos : 0 < q := sub_pos.mpr ((div_lt_one hA_pos).mpr hA_gt)
    let T : ℕ → M_nc → ℝ := fun M R ↦
      ∑ j ∈ Finset.range M, scaledPoissonCoeff (2 * n) R j * q ^ j
    have hT_meas : ∀ M, Measurable (T M) := fun M ↦
      Finset.measurable_sum (Finset.range M) fun j _ ↦
        (measurable_scaledPoissonCoeff (2 * n) j).mul_const _
    have htend : ∀ R : M_nc, Tendsto (fun M ↦ T M R) atTop
        (𝓝 (TauCeti.laplaceTransform (ncOneHalfMixingMeasure R) (n : ℝ))) := fun R ↦ by
      let term : ℕ → ℝ≥0 → ℝ := fun j x ↦
        (Real.exp (-A * (x : ℝ)) * (A * (x : ℝ)) ^ j / (j.factorial : ℝ)) * q ^ j
      have hT_int : ∀ M, T M R =
          ∫ x : ℝ≥0, (∑ j ∈ Finset.range M, term j x) ∂ncOneHalfMixingMeasure R := fun M ↦ by
        dsimp only [T, scaledPoissonCoeff, term, A]
        rw [integral_sum_range _ M fun j ↦
          (integrable_scaledPoissonIntegrand _ _ hA_pos.le j).mul_const (q ^ j)]
        exact Finset.sum_congr rfl fun _ _ ↦ (integral_mul_const _ _).symm
      simp_rw [hT_int, TauCeti.laplaceTransform_apply]
      refine tendsto_integral_of_dominated_convergence (fun _ : ℝ≥0 ↦ (1 : ℝ))
        (fun M ↦ Continuous.aestronglyMeasurable (by dsimp only [term]; fun_prop))
        (integrable_const 1) (fun M ↦ Filter.Eventually.of_forall fun x ↦ ?_)
        (Filter.Eventually.of_forall fun x ↦ ?_)
      · have hAqx : 0 ≤ A * q * (x : ℝ) := mul_nonneg (mul_nonneg hA_pos.le hq_pos.le) x.coe_nonneg
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.range M, term j x := Finset.sum_nonneg fun _ _ ↦ by
          have := hA_pos.le; have := hq_pos.le; have := x.coe_nonneg; dsimp only [term]; positivity
        have hsum_eq : (∑ j ∈ Finset.range M, term j x) = Real.exp (-A * (x : ℝ)) *
            ∑ j ∈ Finset.range M, (A * q * (x : ℝ)) ^ j / (j.factorial : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [term]; ring
        have hAq_sub : -A * (x : ℝ) + A * q * (x : ℝ) = -((n : ℝ) * (x : ℝ)) := by
          have := hA_pos.ne'; dsimp only [q]; field_simp; ring
        rw [Real.norm_of_nonneg hsum_nn, hsum_eq]
        calc Real.exp (-A * (x : ℝ)) *
              ∑ j ∈ Finset.range M, (A * q * (x : ℝ)) ^ j / (j.factorial : ℝ)
            ≤ Real.exp (-A * (x : ℝ)) * Real.exp (A * q * (x : ℝ)) :=
              mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hAqx M) (Real.exp_pos _).le
          _ = Real.exp (-((n : ℝ) * (x : ℝ))) := by rw [← Real.exp_add, hAq_sub]
          _ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hn_pos.le x.coe_nonneg))
      · simp_rw [show ∀ j : ℕ, term j x =
            Real.exp (-A * (x : ℝ)) * ((A * q * (x : ℝ)) ^ j / (j.factorial : ℝ)) from
          fun _ ↦ by dsimp only [term]; ring]
        have hexp : HasSum (fun j : ℕ ↦ (A * q * (x : ℝ)) ^ j / (j.factorial : ℝ))
            (Real.exp (A * q * (x : ℝ))) :=
          Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp (A * q * (x : ℝ))
        have hmul := (hexp.mul_left (Real.exp (-A * (x : ℝ)))).tendsto_sum_nat
        have htarget : Real.exp (-A * (x : ℝ)) * Real.exp (A * q * (x : ℝ)) =
            Real.exp (-((n : ℝ) * (x : ℝ))) := by
          rw [← Real.exp_add]; congr 1; have := hA_pos.ne'; dsimp only [q]; field_simp; ring
        rwa [htarget] at hmul
    exact measurable_of_tendsto_metrizable hT_meas (tendsto_pi_nhds.mpr htend)

/-- The mixture hull `Mix {χ²_1(θ) : θ ≥ 0}` of one-degree-of-freedom noncentral chi-squared
distributions is barycenter convex. -/
theorem isBarycenterConvex_mixtureHull_noncentralChiSq_one :
    IsBarycenterConvex (mixtureHull fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure 1 θ) := by
  let M_nc := mixtureHull fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure 1 θ
  have hQ_meas : Measurable (fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure 1 θ) :=
    measurable_noncentralChiSquaredMeasure.comp (measurable_const.prodMk measurable_id)
  have hρ_eq : ncOneHalfMixingMeasure = fun R : M_nc ↦
      TauCeti.bernsteinMeasure (TauCeti.laplaceTransform (ncOneHalfMixingMeasure R)) :=
    funext fun R ↦ TauCeti.eq_bernsteinMeasure (ncOneHalfMixingMeasure R)
      (TauCeti.representsLaplace_iff.mpr ⟨inferInstance, fun _ _ ↦ rfl⟩)
  have hρ_meas : Measurable ncOneHalfMixingMeasure := by
    rw [hρ_eq]
    exact TauCeti.measurable_bernsteinMeasure
      (fun R ↦ TauCeti.isContinuousCompletelyMonotoneOnIoi_laplaceTransform
        (ncOneHalfMixingMeasure R))
      measurable_laplaceTransform_ncOneHalfMixingMeasure
  have hτ_meas : Measurable ncOneMixingMeasure := by
    rw [show ncOneMixingMeasure = fun R : M_nc ↦ (ncOneHalfMixingMeasure R).map (2 * ·) from
      funext fun R ↦ (map_two_mul_ncOneHalfMixingMeasure R).symm]
    exact (Measure.measurable_map (fun x : ℝ≥0 ↦ 2 * x)
      (measurable_const.mul measurable_id)).comp hρ_meas
  exact isBarycenterConvex_mixtureHull_of_measurable_section hQ_meas
    (fun θ ↦ isProbabilityMeasure_noncentralChiSquaredMeasure zero_le_one θ) hτ_meas
    (fun R ↦ ⟨inferInstance, ncOneMixingMeasure_bind_eq R⟩)

/-- Every one-degree-of-freedom noncentral chi-squared distribution `χ²_1(η)` is a barycentric
extreme point of `Mix {χ²_1(θ) : θ ≥ 0}`. -/
theorem isBarycenterExtremeMeasure_noncentralChiSq_one (η : ℝ≥0) :
    IsBarycenterExtremeMeasure
      (mixtureHull fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure 1 θ)
      (noncentralChiSquaredMeasure 1 η) :=
  (isBarycenterExtremeMeasure_iff_isExtremeMeasure
    isBarycenterConvex_mixtureHull_noncentralChiSq_one).mpr
    (isExtremeMeasure_noncentralChiSq_one η)

/-- The barycentric extreme points of `Mix {χ²_1(θ) : θ ≥ 0}` coincide with the generating family
`{χ²_1(θ) : θ ≥ 0}`. -/
theorem barycenterExtremeMeasures_mixtureHull_noncentralChiSq_one :
    {P : Measure ℝ |
      IsBarycenterExtremeMeasure
        (mixtureHull fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure 1 θ) P} =
      Set.range (fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure 1 θ) := by
  simp_rw [isBarycenterExtremeMeasure_iff_isExtremeMeasure
    isBarycenterConvex_mixtureHull_noncentralChiSq_one]
  exact extremeMeasures_mixtureHull_noncentralChiSq_one

end ChiSquaredBarycenterConvexity

end Papers.arxiv_2206_11094
