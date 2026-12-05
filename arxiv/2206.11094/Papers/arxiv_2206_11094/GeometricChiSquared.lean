module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ludwig Baringhaus and Rudolf Grübel, "Discrete mixture representations of parametric distribution
families: geometry and statistics", arXiv:2206.11094 (v1), https://arxiv.org/abs/2206.11094.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import TauCeti.Probability.Distributions.NoncentralChiSquared.Basic

import Mathlib.Analysis.Real.Cardinality
import TauCeti.Probability.Distributions.NoncentralChiSquared.Moments
import TauCeti.Probability.Distributions.Poisson.Mixed.Basic

/-!
# Geometric Aspects of Discrete Mixture Representations and Chi-Squared Families

This file formalizes Dynkin's barycenter convexity, mixture hulls, extreme measures, and the
geometric structure of noncentral chi-squared mixture families from arXiv:2206.11094v1.

## Main declarations

* `IsBarycenterConvex`: Dynkin's barycenter convexity for a set of probability measures equipped
  with the trace of the Giry sigma-algebra.
* `mixtureHull` and `discreteMixtureHull`: general and discrete mixture hulls of a family of
  measures.
* `discreteMixtureHull_eq_mixtureHull`: equivalence of the discrete and general mixture hulls on a
  countable discrete index space.
* `bind_mem_mixtureHull_of_kernel`, `convex_combination_mem_discreteMixtureHull`, and
  `sum_mem_discreteMixtureHull`: closure of mixture hulls under mixtures of mixtures, binary convex
  combinations, and countable mixtures.
* `finiteSupportProbNat_convex_not_isBarycenterConvex`: finitely supported probability measures on
  `ℕ` are closed under binary convex combinations yet fail to be barycenter convex.
* `IsExtremeMeasure`, `IsBarycenterExtremeMeasure`, `isBarycenterExtremeMeasure_def`,
  `isBarycenterExtremeMeasure_iff`, `isBarycenterExtremeMeasure_iff_isExtremeMeasure`, and
  `extreme_subset_range_of_discreteMixtureHull`: equivalence of classical and barycentric extreme
  points under barycenter convexity, and containment of extreme points of a discrete mixture hull
  among the generators.
* `chiSquared_parity_mixture_injective` and `chiSquared_odd_mixture_injective`: uniqueness of
  discrete mixing weights for same-parity central chi-squared families, and disjointness across
  opposite parities (`disjoint_discreteMixtureHull_chiSquared_of_parity_ne`).
* `mixtureHull_noncentralChiSq_one_ssubset`, `isExtremeMeasure_noncentralChiSq_one`,
  `not_exists_minimal_discreteMixtureRepr_noncentralChiSq_one`: non-minimality, extremality of
  every component, and non-existence of any minimal discrete mixture representation for the
  one-degree-of-freedom noncentral chi-squared family.
* `mixtureHull_noncentralChiSq_all_eq`: minimality of the central chi-squared mixture
  representation for the full positive-integer-degree noncentral chi-squared family.
* `disjoint_mixtureHull_noncentralChiSq_of_parity_ne`: disjointness of mixture hulls of noncentral
  chi-squared families whose degrees of freedom have opposite parities.

## Source correspondence

* Section 4, `eq:bary` and extreme-point equivalence (lines 645–665, 690–704; see
  `Papers.«arxiv-2206.11094».BarycenterHull` for Giry pushforwards, `eq:mixsubsets`, and positive
  `IsBarycenterConvex` instantiations): `IsBarycenterConvex`, `mixtureHull`,
  `discreteMixtureHull`, `discreteMixtureHull_eq_mixtureHull`, `bind_mem_mixtureHull_of_kernel`,
  `convex_combination_mem_discreteMixtureHull`, `sum_mem_discreteMixtureHull`,
  `finiteSupportProbNat_convex_not_isBarycenterConvex`, `IsExtremeMeasure`,
  `IsBarycenterExtremeMeasure`, `isBarycenterExtremeMeasure_def`,
  `isBarycenterExtremeMeasure_iff`, `isBarycenterExtremeMeasure_iff_isExtremeMeasure`,
  `extreme_subset_range_of_discreteMixtureHull`.
* `thm:simplexchi` part (a): `mixtureHull_noncentralChiSq_one_ssubset`,
  `chiSquared_three_mem_sdiff_mixtureHull_noncentralChiSq_one`,
  `isExtremeMeasure_noncentralChiSq_one`,
  `not_exists_minimal_discreteMixtureRepr_noncentralChiSq_one`.
* `thm:simplexchi` part (b): `mixtureHull_noncentralChiSq_all_eq`.
* `thm:simplexchi` part (c): `disjoint_mixtureHull_noncentralChiSq_of_parity_ne`.

## Formalization notes

None. Note that `TauCeti.Probability.noncentralChiSquaredMeasure` uses the standard noncentrality
parameter `θ` with Poisson mixing rate `θ / 2` (so the mean of `χ²_k(θ)` is `k + θ`), whereas
the source paper parametrizes the same family by `λ = θ / 2`; since `θ ↦ θ / 2` is a measurable
bijection on `[0, ∞)`, all mixture hulls and geometric assertions coincide verbatim.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_11094

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology ProbabilityTheory

/-! ### Dynkin's barycenter convexity, mixture hulls, and extreme points -/

section BarycenterConvexity

variable {S : Type*} [MeasurableSpace S]

/-- A set `M` of measures on `(S, 𝒮)` is *barycenter convex* (in Dynkin's sense) if every element
of `M` is a probability measure and the barycenter `Ξ.bind Subtype.val` of every probability
measure `Ξ` on `M` (equipped with the trace of the Giry sigma-algebra) belongs to `M`. -/
@[expose] def IsBarycenterConvex (M : Set (Measure S)) : Prop :=
  (∀ P ∈ M, IsProbabilityMeasure P) ∧
    ∀ (Ξ : Measure M), IsProbabilityMeasure Ξ → Ξ.bind Subtype.val ∈ M

/-- The general mixture hull of a family `Q : E → Measure S`, consisting of all `Q`-mixtures
`τ.bind Q` as `τ` ranges over probability measures on `E`. -/
@[expose] def mixtureHull {E : Type*} [MeasurableSpace E] (Q : E → Measure S) :
    Set (Measure S) :=
  {P : Measure S | ∃ τ : Measure E, IsProbabilityMeasure τ ∧ P = τ.bind Q}

/-- The discrete mixture hull of a family `Q : E → Measure S`, consisting of all weighted sums
`∑' i, w i • Q i` with nonnegative real weights `w` summing to `1`. -/
@[expose] def discreteMixtureHull {E : Type*} (Q : E → Measure S) : Set (Measure S) :=
  {P : Measure S | ∃ w : E → ℝ, (∀ i, 0 ≤ w i) ∧ HasSum w 1 ∧
    P = Measure.sum fun i ↦ ENNReal.ofReal (w i) • Q i}

/-- An element `P ∈ M` is an *extreme measure* of `M` if it cannot be written as a nontrivial
convex combination of two distinct elements of `M`. -/
@[expose] def IsExtremeMeasure (M : Set (Measure S)) (P : Measure S) : Prop :=
  P ∈ M ∧ ∀ (P₁ P₂ : Measure S), P₁ ∈ M → P₂ ∈ M → ∀ α : ℝ, 0 < α → α < 1 →
    P = ENNReal.ofReal α • P₁ + ENNReal.ofReal (1 - α) • P₂ → P₁ = P₂

/-- An element `P ∈ M` is a *barycentric extreme measure* of `M` if the only probability measure
`Ξ` on `M` with barycenter `P` is the Dirac point mass at `⟨P, hP⟩`. -/
@[expose] def IsBarycenterExtremeMeasure (M : Set (Measure S)) (P : Measure S) : Prop :=
  ∃ hP : P ∈ M, ∀ (Ξ : Measure M), IsProbabilityMeasure Ξ →
    Ξ.bind Subtype.val = P → Ξ = Measure.dirac ⟨P, hP⟩

/-- Unfolding lemma for `IsBarycenterExtremeMeasure`. -/
theorem isBarycenterExtremeMeasure_def (M : Set (Measure S)) (P : Measure S) :
    IsBarycenterExtremeMeasure M P ↔
      ∃ hP : P ∈ M, ∀ (Ξ : Measure M), IsProbabilityMeasure Ξ →
        Ξ.bind Subtype.val = P → Ξ = Measure.dirac ⟨P, hP⟩ :=
  Iff.rfl

/-- Equivalence characterization of `IsBarycenterExtremeMeasure`. -/
@[simp, grind =]
theorem isBarycenterExtremeMeasure_iff (M : Set (Measure S)) (P : Measure S) :
    IsBarycenterExtremeMeasure M P ↔
      P ∈ M ∧ ∀ (hP : P ∈ M) (Ξ : Measure M), IsProbabilityMeasure Ξ →
        Ξ.bind Subtype.val = P → Ξ = Measure.dirac ⟨P, hP⟩ :=
  ⟨fun ⟨hP, h⟩ ↦ ⟨hP, fun _ ↦ h⟩, fun ⟨hP, h⟩ ↦ ⟨hP, h hP⟩⟩

private lemma bind_eq_sum_of_countable {E : Type*} [Countable E]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (τ : Measure E) (Q : E → Measure S) :
    τ.bind Q = Measure.sum fun i ↦ τ {i} • Q i := by
  ext s hs
  rw [Measure.bind_apply hs (.of_discrete), lintegral_countable', Measure.sum_apply _ hs]
  simp only [_root_.smul_apply, smul_eq_mul, mul_comm]

private lemma hasSum_measureReal_singleton_of_prob {E : Type*} [Countable E]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (τ : Measure E) [IsProbabilityMeasure τ] :
    HasSum (fun i : E ↦ τ.real {i}) 1 := by
  have hne : ∀ i : E, τ {i} ≠ ⊤ := fun _ ↦ measure_ne_top τ _
  have hu : (⋃ i : E, ({i} : Set E)) = Set.univ := by
    ext i
    simp
  have htsum_enn : ∑' i : E, τ {i} = 1 := by
    rw [← measure_iUnion (fun i j hij ↦ Set.disjoint_singleton.mpr hij)
      (fun i ↦ measurableSet_singleton i), hu, measure_univ]
  have hsumm : Summable fun i : E ↦ τ.real {i} := by
    simp_rw [measureReal_def]
    exact ENNReal.summable_toReal (by rw [htsum_enn]; exact ENNReal.one_ne_top)
  have heq : ∑' i : E, τ.real {i} = 1 := by
    simp_rw [measureReal_def]
    rw [← ENNReal.tsum_toReal_eq hne, htsum_enn, ENNReal.toReal_one]
  simpa only [heq] using hsumm.hasSum

/-- On a countable index type equipped with the discrete sigma-algebra, the discrete mixture hull
and the general mixture hull coincide. -/
theorem discreteMixtureHull_eq_mixtureHull {E : Type*} [Countable E]
    [MeasurableSpace E] [DiscreteMeasurableSpace E] (Q : E → Measure S) :
    discreteMixtureHull Q = mixtureHull Q := by
  ext P
  constructor
  · rintro ⟨w, hw, hsum, rfl⟩
    let τ : Measure E := Measure.sum fun i ↦ ENNReal.ofReal (w i) • Measure.dirac i
    have hτ_univ : τ Set.univ = 1 := by
      simp only [τ, Measure.sum_apply _ MeasurableSet.univ, _root_.smul_apply,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
        mul_one]
      rw [← ENNReal.ofReal_tsum_of_nonneg hw hsum.summable, hsum.tsum_eq, ENNReal.ofReal_one]
    have hprob : IsProbabilityMeasure τ := ⟨hτ_univ⟩
    refine ⟨τ, hprob, ?_⟩
    rw [bind_eq_sum_of_countable]
    congr 1
    funext i
    have hτi : τ {i} = ENNReal.ofReal (w i) := by
      simp only [τ, Measure.sum_apply _ (measurableSet_singleton i), _root_.smul_apply,
        smul_eq_mul]
      rw [tsum_eq_single i]
      · simp
      · intro j hj
        simp [hj]
    rw [hτi]
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨fun i ↦ τ.real {i}, fun _ ↦ measureReal_nonneg,
      hasSum_measureReal_singleton_of_prob τ, ?_⟩
    rw [bind_eq_sum_of_countable]
    congr 1
    funext i
    dsimp only
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top τ _)]

/-- A mixture of `Q`-mixtures indexed by a measurable family of mixing probability measures is
again in the mixture hull of `Q`. -/
theorem bind_mem_mixtureHull_of_kernel {I E : Type*} [MeasurableSpace I] [MeasurableSpace E]
    (Q : E → Measure S) (hQ : Measurable Q)
    (ρ : Measure I) [IsProbabilityMeasure ρ]
    (τ : I → Measure E) (hτ : Measurable τ) (hτ_prob : ∀ i, IsProbabilityMeasure (τ i)) :
    ρ.bind (fun i ↦ (τ i).bind Q) ∈ mixtureHull Q := by
  have hprob : IsProbabilityMeasure (ρ.bind τ) :=
    isProbabilityMeasure_bind hτ.aemeasurable (ae_of_all _ hτ_prob)
  refine ⟨ρ.bind τ, hprob, ?_⟩
  rw [Measure.bind_bind hτ.aemeasurable hQ.aemeasurable]

/-- The discrete mixture hull is closed under binary convex combinations. -/
theorem convex_combination_mem_discreteMixtureHull {E : Type*} (Q : E → Measure S)
    {P₁ P₂ : Measure S} (h₁ : P₁ ∈ discreteMixtureHull Q) (h₂ : P₂ ∈ discreteMixtureHull Q)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ENNReal.ofReal α • P₁ + ENNReal.ofReal (1 - α) • P₂ ∈ discreteMixtureHull Q := by
  rcases h₁ with ⟨w₁, hw₁, hs₁, rfl⟩
  rcases h₂ with ⟨w₂, hw₂, hs₂, rfl⟩
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  refine ⟨fun i ↦ α * w₁ i + (1 - α) * w₂ i,
    fun i ↦ add_nonneg (mul_nonneg hα0 (hw₁ i)) (mul_nonneg h1α (hw₂ i)), ?_, ?_⟩
  · have hs := (hs₁.mul_left α).add (hs₂.mul_left (1 - α))
    simpa [mul_one, add_sub_cancel] using hs
  · ext s hs
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.sum_apply _ hs]
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_congr fun i ↦ ?_
    rw [ENNReal.ofReal_add (mul_nonneg hα0 (hw₁ i)) (mul_nonneg h1α (hw₂ i)),
      ENNReal.ofReal_mul hα0, ENNReal.ofReal_mul h1α, add_mul, mul_assoc, mul_assoc]

/-- The discrete mixture hull is closed under countable convex combinations. -/
theorem sum_mem_discreteMixtureHull {E I : Type*} (Q : E → Measure S)
    {P : I → Measure S} (hP : ∀ k, P k ∈ discreteMixtureHull Q)
    {a : I → ℝ} (ha : ∀ k, 0 ≤ a k) (hsum_a : HasSum a 1) :
    (Measure.sum fun k ↦ ENNReal.ofReal (a k) • P k) ∈ discreteMixtureHull Q := by
  choose w hw hsum_w hP_eq using hP
  have hpair_nonneg : ∀ p : I × E, 0 ≤ a p.1 * w p.1 p.2 :=
    fun p ↦ mul_nonneg (ha p.1) (hw p.1 p.2)
  have hrow_sum : ∀ k : I, HasSum (fun i : E ↦ a k * w k i) (a k) := fun k ↦ by
    simpa only [mul_one] using (hsum_w k).mul_left (a k)
  have hpair_summ : Summable fun p : I × E ↦ a p.1 * w p.1 p.2 :=
    (summable_prod_of_nonneg hpair_nonneg).mpr
      ⟨fun k ↦ (hrow_sum k).summable, by
        simpa only [fun k ↦ (hrow_sum k).tsum_eq] using hsum_a.summable⟩
  have hcol_summ : ∀ i : E, Summable fun k : I ↦ a k * w k i := fun i ↦
    hpair_summ.comp_injective (i := fun k : I ↦ (k, i)) (fun _ _ h ↦ congrArg Prod.fst h)
  let v : E → ℝ := fun i ↦ ∑' k : I, a k * w k i
  have hv_nonneg : ∀ i, 0 ≤ v i := fun i ↦ tsum_nonneg fun k ↦ mul_nonneg (ha k) (hw k i)
  have hsum_v : HasSum v 1 := by
    have hprod_eq : ∑' p : I × E, a p.1 * w p.1 p.2 = 1 := by
      rw [hpair_summ.tsum_prod]
      simp_rw [(hrow_sum _).tsum_eq]
      exact hsum_a.tsum_eq
    have htsum_v : Summable v := by
      have hsym : Summable fun p : E × I ↦ a p.2 * w p.2 p.1 := hpair_summ.prod_symm
      exact ((summable_prod_of_nonneg (fun p : E × I ↦ mul_nonneg (ha p.2) (hw p.2 p.1))).mp
        hsym).2
    have hv_eq : ∑' i : E, v i = 1 := by
      rw [← hprod_eq, hpair_summ.tsum_prod' (fun k ↦ (hrow_sum k).summable)]
      have hcomm := tsum_comm (f := fun k i ↦ ENNReal.ofReal (a k * w k i))
      have h1 : ENNReal.ofReal (∑' i, v i) = ∑' i, ENNReal.ofReal (v i) :=
        ENNReal.ofReal_tsum_of_nonneg hv_nonneg htsum_v
      have h2 : ∀ i, ENNReal.ofReal (v i) = ∑' k, ENNReal.ofReal (a k * w k i) :=
        fun i ↦ ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (ha k) (hw k i)) (hcol_summ i)
      have h3 : ENNReal.ofReal (∑' k, ∑' i, a k * w k i) =
          ∑' k, ∑' i, ENNReal.ofReal (a k * w k i) := by
        rw [ENNReal.ofReal_tsum_of_nonneg
          (fun k ↦ tsum_nonneg fun i ↦ mul_nonneg (ha k) (hw k i))
          (by simpa only [fun k ↦ (hrow_sum k).tsum_eq] using hsum_a.summable)]
        refine tsum_congr fun k ↦
          ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (ha k) (hw k i)) (hrow_sum k).summable
      have hoff : ENNReal.ofReal (∑' i, v i) = ENNReal.ofReal (∑' k, ∑' i, a k * w k i) := by
        rw [h1, h3]
        simp_rw [h2]
        exact hcomm.symm
      exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hv_nonneg)
        (tsum_nonneg fun k ↦ tsum_nonneg fun i ↦ mul_nonneg (ha k) (hw k i))).mp hoff
    simpa only [hv_eq] using htsum_v.hasSum
  refine ⟨v, hv_nonneg, hsum_v, ?_⟩
  ext s hs
  simp only [Measure.sum_apply _ hs, _root_.smul_apply, smul_eq_mul]
  have hlhs : ∑' k, ENNReal.ofReal (a k) * P k s =
      ∑' k, ∑' i, ENNReal.ofReal (a k * w k i) * Q i s := by
    refine tsum_congr fun k ↦ ?_
    rw [hP_eq k, Measure.sum_apply _ hs, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun i ↦ ?_
    simp only [_root_.smul_apply, smul_eq_mul, ENNReal.ofReal_mul (ha k), mul_assoc]
  rw [hlhs, tsum_comm]
  refine tsum_congr fun i ↦ ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (ha k) (hw k i)) (hcol_summ i),
    ENNReal.tsum_mul_right]

/-- The set of finitely supported probability measures on `ℕ` is closed under binary convex
combinations, yet fails to be barycenter convex. -/
theorem finiteSupportProbNat_convex_not_isBarycenterConvex :
    let M : Set (Measure ℕ) :=
      {P : Measure ℕ | IsProbabilityMeasure P ∧ ∃ F : Finset ℕ, P (Fᶜ : Set ℕ) = 0}
    (∀ P₁ ∈ M, ∀ P₂ ∈ M, ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
        ENNReal.ofReal α • P₁ + ENNReal.ofReal (1 - α) • P₂ ∈ M) ∧
      ¬ IsBarycenterConvex M := by
  classical
  dsimp only
  set M : Set (Measure ℕ) :=
    {P : Measure ℕ | IsProbabilityMeasure P ∧ ∃ F : Finset ℕ, P (Fᶜ : Set ℕ) = 0}
  constructor
  · rintro P₁ ⟨hP₁, F₁, hF₁⟩ P₂ ⟨hP₂, F₂, hF₂⟩ α hα0 hα1
    have hprob : IsProbabilityMeasure (ENNReal.ofReal α • P₁ + ENNReal.ofReal (1 - α) • P₂) := by
      constructor
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
        hP₁.measure_univ, hP₂.measure_univ, mul_one]
      rw [← ENNReal.ofReal_add hα0 (sub_nonneg.mpr hα1), add_sub_cancel, ENNReal.ofReal_one]
    refine ⟨hprob, F₁ ∪ F₂, ?_⟩
    have hsub₁ : ((F₁ ∪ F₂ : Finset ℕ) : Set ℕ)ᶜ ⊆ (F₁ : Set ℕ)ᶜ := by
      intro x hx
      simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_union, not_or] at hx ⊢
      exact hx.1
    have hsub₂ : ((F₁ ∪ F₂ : Finset ℕ) : Set ℕ)ᶜ ⊆ (F₂ : Set ℕ)ᶜ := by
      intro x hx
      simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_union, not_or] at hx ⊢
      exact hx.2
    have h1 : P₁ (((F₁ ∪ F₂ : Finset ℕ) : Set ℕ)ᶜ) = 0 := measure_mono_null hsub₁ hF₁
    have h2 : P₂ (((F₁ ∪ F₂ : Finset ℕ) : Set ℕ)ᶜ) = 0 := measure_mono_null hsub₂ hF₂
    rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, h1, h2]
    simp
  · intro hbc
    let d : ℕ → M := fun n ↦ ⟨Measure.dirac n, inferInstance, {n}, by simp⟩
    have hd_meas : Measurable d := Measurable.subtype_mk Measure.measurable_dirac
    let w : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ ^ (n + 1)
    have hw_nonneg : ∀ n, 0 ≤ w n := fun n ↦ by positivity
    have hsum_w : HasSum w 1 := by
      have hgeom := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1)
      have hmul := hgeom.mul_left (2 : ℝ)⁻¹
      have heq : (2 : ℝ)⁻¹ * (1 - (2 : ℝ)⁻¹)⁻¹ = 1 := by norm_num
      rw [heq] at hmul
      refine hmul.congr_fun fun n ↦ ?_
      simp [w, pow_succ']
    let ρ : Measure ℕ := Measure.sum fun n ↦ ENNReal.ofReal (w n) • Measure.dirac n
    have hρ_prob : IsProbabilityMeasure ρ := by
      constructor
      simp only [ρ, Measure.sum_apply _ MeasurableSet.univ, _root_.smul_apply,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
        mul_one]
      rw [← ENNReal.ofReal_tsum_of_nonneg hw_nonneg hsum_w.summable, hsum_w.tsum_eq,
        ENNReal.ofReal_one]
    let Ξ : Measure M := ρ.map d
    have hΞ_prob : IsProbabilityMeasure Ξ := inferInstance
    have hmem : Ξ.bind Subtype.val ∈ M := hbc.2 Ξ hΞ_prob
    have hbind : Ξ.bind Subtype.val = ρ := by
      rw [Measure.bind_map hd_meas.aemeasurable measurable_subtype_coe.aemeasurable]
      simpa only [d] using Measure.bind_dirac (m := ρ)
    rw [hbind] at hmem
    rcases hmem with ⟨_, F, hF⟩
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n ∉ F := by
      refine ⟨F.sup id + 1, fun hmemF ↦ ?_⟩
      have hle : F.sup id + 1 ≤ F.sup id := Finset.le_sup (f := id) hmemF
      omega
    have hpos : 0 < ρ {n} := by
      simp only [ρ, Measure.sum_apply _ (measurableSet_singleton n), _root_.smul_apply,
        smul_eq_mul]
      rw [tsum_eq_single n]
      · simp only [Measure.dirac_apply' _ (measurableSet_singleton n), Set.indicator_of_mem
          (Set.mem_singleton n), Pi.one_apply, mul_one, ENNReal.ofReal_pos]
        positivity
      · intro k hk
        simp [hk]
    have hzero : ρ {n} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr (by simpa using hn)) hF
    exact hpos.ne' hzero

/-- Every extreme measure of a discrete mixture hull belongs to the range of the generating
family. -/
theorem extreme_subset_range_of_discreteMixtureHull {E : Type*} (Q : E → Measure S)
    {P : Measure S} (hP : IsExtremeMeasure (discreteMixtureHull Q) P) : P ∈ Set.range Q := by
  classical
  rcases hP with ⟨⟨w, hw, hsum, rfl⟩, hext⟩
  have hex : ∃ j : E, 0 < w j := by
    by_contra hall
    push Not at hall
    have hzero : ∀ i, w i = 0 := fun i ↦ le_antisymm (hall i) (hw i)
    have hts : ∑' i, w i = 0 := by simp [hzero]
    rw [hsum.tsum_eq] at hts
    exact one_ne_zero hts
  obtain ⟨j, hjpos⟩ := hex
  have hjle : w j ≤ 1 := by
    have hle := hsum.summable.le_tsum j (fun i _ ↦ hw i)
    rwa [hsum.tsum_eq] at hle
  by_cases hj1 : w j = 1
  · have hother : ∀ i, i ≠ j → w i = 0 := by
      intro i hij
      by_contra hne
      have hipos : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm hne)
      have hsum_pair : w i + w j ≤ ∑' k, w k := by
        have := hsum.summable.sum_le_tsum ({i, j} : Finset E) (fun k _ ↦ hw k)
        simpa [Finset.sum_pair hij] using this
      rw [hsum.tsum_eq, hj1] at hsum_pair
      linarith
    refine ⟨j, ?_⟩
    ext s hs
    simp only [Measure.sum_apply _ hs, _root_.smul_apply, smul_eq_mul]
    rw [tsum_eq_single j]
    · simp [hj1]
    · intro i hij
      simp [hother i hij]
  · have hjlt : w j < 1 := lt_of_le_of_ne hjle hj1
    have h1sub : 0 < 1 - w j := sub_pos.mpr hjlt
    let v : E → ℝ := fun i ↦ if i = j then 0 else w i / (1 - w j)
    have hv_nonneg : ∀ i, 0 ≤ v i := fun i ↦ by
      dsimp only [v]
      split_ifs
      · exact le_rfl
      · exact div_nonneg (hw i) h1sub.le
    have hsum_sub : HasSum (fun i ↦ if i = j then 0 else w i) (1 - w j) := by
      have hsingle : HasSum (fun i ↦ if i = j then w j else 0) (w j) := hasSum_ite_eq j (w j)
      have hdiff := hsum.sub hsingle
      refine hdiff.congr_fun fun i ↦ ?_
      split_ifs with hij
      · subst hij; ring
      · ring
    have hsum_v : HasSum v 1 := by
      have hdiv := hsum_sub.div_const (1 - w j)
      rw [div_self h1sub.ne'] at hdiv
      refine hdiv.congr_fun fun i ↦ ?_
      dsimp only [v]
      split_ifs <;> simp
    let P₁ : Measure S := Q j
    let P₂ : Measure S := Measure.sum fun i ↦ ENNReal.ofReal (v i) • Q i
    have hP₁_mem : P₁ ∈ discreteMixtureHull Q := by
      refine ⟨fun i ↦ if i = j then 1 else 0, fun i ↦ by dsimp only; split_ifs <;> norm_num,
        hasSum_ite_eq j (1 : ℝ), ?_⟩
      ext s hs
      simp only [P₁, Measure.sum_apply _ hs, _root_.smul_apply, smul_eq_mul]
      rw [tsum_eq_single j]
      · simp
      · intro i hij
        simp [hij]
    have hP₂_mem : P₂ ∈ discreteMixtureHull Q := ⟨v, hv_nonneg, hsum_v, rfl⟩
    have hdecomp : (Measure.sum fun i ↦ ENNReal.ofReal (w i) • Q i) =
        ENNReal.ofReal (w j) • P₁ + ENNReal.ofReal (1 - w j) • P₂ := by
      ext s hs
      simp only [P₁, P₂, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
        Measure.sum_apply _ hs]
      rw [← ENNReal.tsum_mul_left]
      have hts : ∑' i, ENNReal.ofReal (w i) * Q i s =
          ENNReal.ofReal (w j) * Q j s +
            ∑' i, (if i = j then 0 else ENNReal.ofReal (w i) * Q i s) := by
        have h1 : (fun i ↦ ENNReal.ofReal (w i) * Q i s) =
            fun i ↦ (if i = j then ENNReal.ofReal (w j) * Q j s else 0) +
              (if i = j then 0 else ENNReal.ofReal (w i) * Q i s) := by
          funext i
          split_ifs with hij
          · subst hij; simp
          · simp
        rw [h1, tsum_add, tsum_ite_eq]
      rw [hts]
      congr 1
      refine tsum_congr fun i ↦ ?_
      dsimp only [v]
      split_ifs with hij
      · simp
      · rw [← mul_assoc, ← ENNReal.ofReal_mul h1sub.le, mul_div_cancel₀ _ h1sub.ne']
    have heq : P₁ = P₂ := hext P₁ P₂ hP₁_mem hP₂_mem (w j) hjpos hjlt hdecomp
    have hQj : (Measure.sum fun i ↦ ENNReal.ofReal (w i) • Q i) = Q j := by
      rw [hdecomp, ← heq]
      ext s hs
      simp only [P₁, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
      rw [← add_mul, ← ENNReal.ofReal_add hjpos.le h1sub.le, add_sub_cancel, ENNReal.ofReal_one,
        one_mul]
    exact ⟨j, hQj.symm⟩

private lemma countable_support_of_measurableSet_measure {U : Set (Measure S)}
    (hU : MeasurableSet U) :
    ∃ A : ℕ → Set S, (∀ n, MeasurableSet (A n)) ∧
      ∀ μ ν : Measure S, (∀ n, μ (A n) = ν (A n)) → (μ ∈ U ↔ ν ∈ U) := by
  let S_gen : Set (Set (Measure S)) :=
    {V : Set (Measure S) | ∃ A : Set S, MeasurableSet A ∧
      ∃ B : Set ℝ≥0∞, MeasurableSet B ∧ V = (fun μ : Measure S ↦ μ A) ⁻¹' B}
  have hm_le : MeasurableSet[MeasurableSpace.generateFrom S_gen] U := by
    have hmeas : @Measurable (Measure S) (Measure S)
        (MeasurableSpace.generateFrom S_gen) inferInstance id :=
      @Measure.measurable_of_measurable_coe S (Measure S) _
        (MeasurableSpace.generateFrom S_gen) id fun A hA B hB ↦
          MeasurableSpace.measurableSet_generateFrom ⟨A, hA, B, hB, rfl⟩
    exact hmeas hU
  change MeasurableSpace.GenerateMeasurable S_gen U at hm_le
  clear hU
  induction hm_le with
  | basic V hV =>
    rcases hV with ⟨A₀, hA₀, B, _, rfl⟩
    refine ⟨fun _ ↦ A₀, fun _ ↦ hA₀, fun μ ν h ↦ ?_⟩
    simp only [Set.mem_preimage, h 0]
  | empty =>
    exact ⟨fun _ ↦ ∅, fun _ ↦ MeasurableSet.empty, fun _ _ _ ↦ Iff.rfl⟩
  | compl T _ ih =>
    rcases ih with ⟨A, hAm, hAeq⟩
    exact ⟨A, hAm, fun μ ν h ↦ (hAeq μ ν h).not⟩
  | iUnion f _ ih =>
    choose A hAm hAeq using ih
    refine ⟨fun n ↦ A (Nat.unpair n).1 (Nat.unpair n).2,
      fun n ↦ hAm (Nat.unpair n).1 (Nat.unpair n).2, fun μ ν h ↦ ?_⟩
    simp only [Set.mem_iUnion]
    refine exists_congr fun k ↦ hAeq k μ ν fun m ↦ ?_
    simpa only [Nat.unpair_pair] using h (Nat.pair k m)

private lemma lintegral_lt_of_ae_lt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ≥0∞} (hf : Measurable f) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hae : ∀ᵐ x ∂μ, f x < c) : ∫⁻ x, f x ∂μ < c := by
  have hle : ∫⁻ x, f x ∂μ ≤ c := by
    calc ∫⁻ x, f x ∂μ
        ≤ ∫⁻ _ : α, c ∂μ := lintegral_mono_ae (hae.mono fun _ h ↦ h.le)
      _ = c := by simp
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hsub_add : ∫⁻ x, (c - f x) ∂μ + ∫⁻ x, f x ∂μ = c := by
    have hadd : ∫⁻ x, (c - f x) ∂μ + ∫⁻ x, f x ∂μ = ∫⁻ x, ((c - f x) + f x) ∂μ :=
      (lintegral_add_left (measurable_const.sub hf) f).symm
    have hcongr : (fun x ↦ (c - f x) + f x) =ᵐ[μ] fun _ ↦ c :=
      hae.mono fun x hx ↦ tsub_add_cancel_of_le hx.le
    rw [hadd, lintegral_congr_ae hcongr, lintegral_const, measure_univ, mul_one]
  rw [heq] at hsub_add
  have hzero : ∫⁻ x, (c - f x) ∂μ = 0 := by
    have := ENNReal.eq_sub_of_add_eq hc hsub_add
    simpa using this
  have hae_zero : (fun x ↦ c - f x) =ᵐ[μ] 0 :=
    (lintegral_eq_zero_iff (measurable_const.sub hf)).mp hzero
  have hcontra : ∀ᵐ x ∂μ, False := (hae.and hae_zero).mono fun x ⟨h1, h2⟩ ↦ by
    have hle' : c ≤ f x := tsub_eq_zero_iff_le.mp h2
    exact not_le_of_gt h1 hle'
  have huniv : μ Set.univ = 0 := by
    have hsub : (Set.univ : Set α) ⊆ {x | ¬ False} := fun _ _ h ↦ h
    exact measure_mono_null hsub (ae_iff.mp hcontra)
  exact one_ne_zero (measure_univ.symm.trans huniv)

private lemma lt_lintegral_of_ae_lt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ≥0∞} (hf : Measurable f) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hae : ∀ᵐ x ∂μ, c < f x) : c < ∫⁻ x, f x ∂μ := by
  have hle : c ≤ ∫⁻ x, f x ∂μ := by
    calc c = ∫⁻ _ : α, c ∂μ := by simp
      _ ≤ ∫⁻ x, f x ∂μ := lintegral_mono_ae (hae.mono fun _ h ↦ h.le)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hsub_add : ∫⁻ x, (f x - c) ∂μ + c = ∫⁻ x, f x ∂μ := by
    have hc_eq : c = ∫⁻ _ : α, c ∂μ := by simp
    have hadd : ∫⁻ x, (f x - c) ∂μ + ∫⁻ _ : α, c ∂μ = ∫⁻ x, ((f x - c) + c) ∂μ :=
      (lintegral_add_left (hf.sub measurable_const) (fun _ ↦ c)).symm
    have hcongr : (fun x ↦ (f x - c) + c) =ᵐ[μ] f :=
      hae.mono fun x hx ↦ tsub_add_cancel_of_le hx.le
    rw [← hc_eq] at hadd
    rw [hadd, lintegral_congr_ae hcongr]
  rw [← heq] at hsub_add
  have hzero : ∫⁻ x, (f x - c) ∂μ = 0 := by
    have := ENNReal.eq_sub_of_add_eq hc hsub_add
    simpa using this
  have hae_zero : (fun x ↦ f x - c) =ᵐ[μ] 0 :=
    (lintegral_eq_zero_iff (hf.sub measurable_const)).mp hzero
  have hcontra : ∀ᵐ x ∂μ, False := (hae.and hae_zero).mono fun x ⟨h1, h2⟩ ↦ by
    have hle' : f x ≤ c := tsub_eq_zero_iff_le.mp h2
    exact not_le_of_gt h1 hle'
  have huniv : μ Set.univ = 0 := by
    have hsub : (Set.univ : Set α) ⊆ {x | ¬ False} := fun _ _ h ↦ h
    exact measure_mono_null hsub (ae_iff.mp hcontra)
  exact one_ne_zero (measure_univ.symm.trans huniv)

/-- For a barycenter convex set `M` of probability measures, an element `P` is a barycentric
extreme measure if and only if it is a classical extreme measure of `M`. -/
theorem isBarycenterExtremeMeasure_iff_isExtremeMeasure {M : Set (Measure S)}
    (hM : IsBarycenterConvex M) {P : Measure S} :
    IsBarycenterExtremeMeasure M P ↔ IsExtremeMeasure M P := by
  constructor
  · rintro ⟨hP, hbar⟩
    refine ⟨hP, fun P₁ P₂ hP₁ hP₂ α hα0 hα1 hdecomp ↦ ?_⟩
    let Ξ : Measure M :=
      ENNReal.ofReal α • Measure.dirac ⟨P₁, hP₁⟩ +
        ENNReal.ofReal (1 - α) • Measure.dirac ⟨P₂, hP₂⟩
    have hΞ_prob : IsProbabilityMeasure Ξ := by
      constructor
      simp only [Ξ, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_add hα0.le (sub_pos.mpr hα1).le, add_sub_cancel, ENNReal.ofReal_one]
    have hbind : Ξ.bind Subtype.val = P := by
      ext A hA
      have hm_eval : Measurable fun R : M ↦ R.1 A :=
        (Measure.measurable_coe hA).comp measurable_subtype_coe
      rw [Measure.bind_apply hA measurable_subtype_coe.aemeasurable]
      simp only [Ξ, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
      rw [lintegral_dirac' ⟨P₁, hP₁⟩ hm_eval, lintegral_dirac' ⟨P₂, hP₂⟩ hm_eval, hdecomp]
      simp [_root_.smul_apply, smul_eq_mul]
    have hΞ_dirac : Ξ = Measure.dirac ⟨P, hP⟩ := hbar Ξ hΞ_prob hbind
    have hEqP : ∀ (Q : Measure S) (hQ : Q ∈ M) (c : ℝ), 0 < c →
        ∀ E : Set M, MeasurableSet E → (ENNReal.ofReal c • Measure.dirac ⟨Q, hQ⟩ ≤ Ξ) →
        ⟨P, hP⟩ ∉ E → ⟨Q, hQ⟩ ∉ E := by
      intro Q hQ c hc E hE hle hPnot hQmem
      have hdir0 : Measure.dirac ⟨P, hP⟩ E = 0 := by
        rw [Measure.dirac_apply' _ hE, Set.indicator_of_notMem hPnot]
      have hΞ0 : Ξ E = 0 := by rw [hΞ_dirac, hdir0]
      have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
      have hleE := hle E
      rw [hΞ0, _root_.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hE,
        Set.indicator_of_mem hQmem, Pi.one_apply, mul_one] at hleE
      exact hc0 (le_antisymm hleE zero_le)
    have hP12 : ∀ A : Set S, MeasurableSet A → P₁ A = P A ∧ P₂ A = P A := by
      intro A hA
      let E : Set M := (fun R : M ↦ R.1 A) ⁻¹' ({P A}ᶜ)
      have hE : MeasurableSet E :=
        ((Measure.measurable_coe hA).comp measurable_subtype_coe) (measurableSet_singleton _).compl
      have hPnot : ⟨P, hP⟩ ∉ E := by simp [E]
      have h1not := hEqP P₁ hP₁ α hα0 E hE (Measure.le_add_right le_rfl) hPnot
      have h2not := hEqP P₂ hP₂ (1 - α) (sub_pos.mpr hα1) E hE (Measure.le_add_left le_rfl) hPnot
      simp only [E, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, not_not]
        at h1not h2not
      exact ⟨h1not, h2not⟩
    ext A hA
    exact (hP12 A hA).1.trans (hP12 A hA).2.symm
  · rintro ⟨hP, hext⟩
    refine ⟨hP, fun Ξ hΞ_prob hbind ↦ ?_⟩
    by_contra hneq
    have hex_set : ∃ E : Set M, MeasurableSet E ∧ Ξ E ≠ (Measure.dirac ⟨P, hP⟩) E := by
      by_contra hnone
      push Not at hnone
      exact hneq (Measure.ext fun E hE ↦ hnone E hE)
    obtain ⟨E, hE, hE_ne⟩ := hex_set
    rcases hE with ⟨E₀, hE₀, rfl⟩
    obtain ⟨A, hAm, hAeq⟩ := countable_support_of_measurableSet_measure hE₀
    have hex_A : ∃ n : ℕ, 0 < Ξ {R : M | R.1 (A n) ≠ P (A n)} := by
      by_contra hnone
      push Not at hnone
      have hzero : ∀ n : ℕ, Ξ {R : M | R.1 (A n) ≠ P (A n)} = 0 :=
        fun n ↦ le_antisymm (hnone n) zero_le
      let D : Set M := ⋃ n : ℕ, {R : M | R.1 (A n) ≠ P (A n)}
      have hD : Ξ D = 0 := measure_iUnion_null hzero
      have hcompl : ∀ R ∈ Dᶜ, R ∈ Subtype.val ⁻¹' E₀ ↔ ⟨P, hP⟩ ∈ Subtype.val ⁻¹' E₀ := by
        intro R hR
        have hReq : ∀ n, R.1 (A n) = P (A n) := by
          intro n
          by_contra hne
          exact hR (Set.mem_iUnion.mpr ⟨n, hne⟩)
        exact hAeq R.1 P hReq
      by_cases hPin : ⟨P, hP⟩ ∈ Subtype.val ⁻¹' E₀
      · have hdir1 : Measure.dirac ⟨P, hP⟩ (Subtype.val ⁻¹' E₀) = 1 := by
          rw [Measure.dirac_apply' _ (measurable_subtype_coe hE₀), Set.indicator_of_mem hPin,
            Pi.one_apply]
        have hsub : (Subtype.val ⁻¹' E₀)ᶜ ⊆ D := by
          intro R hR
          by_contra hnotD
          exact hR ((hcompl R hnotD).mpr hPin)
        have hc0 : Ξ (Subtype.val ⁻¹' E₀)ᶜ = 0 := measure_mono_null hsub hD
        have hΞ1 : Ξ (Subtype.val ⁻¹' E₀) = 1 := by
          have hadd := measure_add_measure_compl (μ := Ξ) (measurable_subtype_coe hE₀)
          rw [hc0, add_zero, measure_univ] at hadd
          exact hadd
        exact hE_ne (hΞ1.trans hdir1.symm)
      · have hdir0 : Measure.dirac ⟨P, hP⟩ (Subtype.val ⁻¹' E₀) = 0 := by
          rw [Measure.dirac_apply' _ (measurable_subtype_coe hE₀), Set.indicator_of_notMem hPin]
        have hsub : Subtype.val ⁻¹' E₀ ⊆ D := by
          intro R hR
          by_contra hnotD
          exact hPin ((hcompl R hnotD).mp hR)
        have hΞ0 : Ξ (Subtype.val ⁻¹' E₀) = 0 := measure_mono_null hsub hD
        exact hE_ne (hΞ0.trans hdir0.symm)
    obtain ⟨n₀, hn₀⟩ := hex_A
    let A₀ : Set S := A n₀
    have hA₀ : MeasurableSet A₀ := hAm n₀
    let f : M → ℝ≥0∞ := fun R ↦ R.1 A₀
    have hf : Measurable f := (Measure.measurable_coe hA₀).comp measurable_subtype_coe
    have hP_prob : IsProbabilityMeasure P := hM.1 P hP
    have hPA₀_ne_top : P A₀ ≠ ⊤ := measure_ne_top P A₀
    have hint_f : ∫⁻ R : M, f R ∂Ξ = P A₀ := by
      rw [← Measure.bind_apply hA₀ measurable_subtype_coe.aemeasurable, hbind]
    let S_lt : Set M := {R : M | f R < P A₀}
    let S_gt : Set M := {R : M | P A₀ < f R}
    have hS_lt_meas : MeasurableSet S_lt := hf measurableSet_Iio
    have hS_gt_meas : MeasurableSet S_gt := hf measurableSet_Ioi
    have hS_lt_lt1 : Ξ S_lt < 1 := by
      refine lt_of_le_of_ne prob_le_one fun h1 ↦ ?_
      have hc0 : Ξ S_ltᶜ = 0 := by
        have hadd := measure_add_measure_compl (μ := Ξ) hS_lt_meas
        rw [h1, measure_univ, add_comm] at hadd
        simpa only [tsub_self] using ENNReal.eq_sub_of_add_eq ENNReal.one_ne_top hadd
      have hae : ∀ᵐ R ∂Ξ, f R < P A₀ := by
        rw [ae_iff]
        exact hc0
      have hlt := lintegral_lt_of_ae_lt hf hPA₀_ne_top hae
      rw [hint_f] at hlt
      exact lt_irrefl _ hlt
    have hS_gt_lt1 : Ξ S_gt < 1 := by
      refine lt_of_le_of_ne prob_le_one fun h1 ↦ ?_
      have hc0 : Ξ S_gtᶜ = 0 := by
        have hadd := measure_add_measure_compl (μ := Ξ) hS_gt_meas
        rw [h1, measure_univ, add_comm] at hadd
        simpa only [tsub_self] using ENNReal.eq_sub_of_add_eq ENNReal.one_ne_top hadd
      have hae : ∀ᵐ R ∂Ξ, P A₀ < f R := by
        rw [ae_iff]
        exact hc0
      have hlt := lt_lintegral_of_ae_lt hf hPA₀_ne_top hae
      rw [hint_f] at hlt
      exact lt_irrefl _ hlt
    have hsplit_ex : 0 < Ξ S_lt ∨ 0 < Ξ S_gt := by
      have hsub : {R : M | R.1 A₀ ≠ P A₀} ⊆ S_lt ∪ S_gt := fun R hR ↦ by
        rcases lt_or_gt_of_ne hR with hlt | hgt
        · exact Or.inl hlt
        · exact Or.inr hgt
      have hle : Ξ {R : M | R.1 A₀ ≠ P A₀} ≤ Ξ S_lt + Ξ S_gt :=
        (measure_mono hsub).trans (measure_union_le S_lt S_gt)
      by_contra hnone
      push Not at hnone
      have h0 : Ξ S_lt = 0 ∧ Ξ S_gt = 0 :=
        ⟨le_antisymm hnone.1 zero_le, le_antisymm hnone.2 zero_le⟩
      rw [h0.1, h0.2, add_zero] at hle
      exact not_le_of_gt hn₀ hle
    let S₁ : Set M := if 0 < Ξ S_lt then S_lt else S_gt
    have hS₁_meas : MeasurableSet S₁ := by
      dsimp only [S₁]
      split_ifs
      exacts [hS_lt_meas, hS_gt_meas]
    have hS₁_pos : 0 < Ξ S₁ := by
      dsimp only [S₁]
      split_ifs with h
      · exact h
      · exact hsplit_ex.resolve_left h
    have hS₁_lt1 : Ξ S₁ < 1 := by
      dsimp only [S₁]
      split_ifs
      exacts [hS_lt_lt1, hS_gt_lt1]
    have hS₁_ne_top : Ξ S₁ ≠ ⊤ := (hS₁_lt1.trans ENNReal.one_lt_top).ne
    let S₂ : Set M := S₁ᶜ
    have hS₂_meas : MeasurableSet S₂ := hS₁_meas.compl
    have hS₁₂ : Ξ S₁ + Ξ S₂ = 1 := by
      simpa only [measure_univ] using measure_add_measure_compl (μ := Ξ) hS₁_meas
    have hS₂_eq : Ξ S₂ = 1 - Ξ S₁ :=
      ENNReal.eq_sub_of_add_eq hS₁_ne_top (by simpa only [add_comm] using hS₁₂)
    have hS₂_pos : 0 < Ξ S₂ := by
      rw [hS₂_eq, tsub_pos_iff_lt]
      exact hS₁_lt1
    have hS₂_ne_top : Ξ S₂ ≠ ⊤ := measure_ne_top Ξ S₂
    let α : ℝ := (Ξ S₁).toReal
    have hα0 : 0 < α := ENNReal.toReal_pos hS₁_pos.ne' hS₁_ne_top
    have hα1 : α < 1 := by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono ENNReal.one_ne_top hS₁_lt1
    have hofReal_α : ENNReal.ofReal α = Ξ S₁ := ENNReal.ofReal_toReal hS₁_ne_top
    have hofReal_1α : ENNReal.ofReal (1 - α) = Ξ S₂ := by
      rw [hS₂_eq, ← hofReal_α, ENNReal.ofReal_sub 1 hα0.le, ENNReal.ofReal_one]
    let Ξ₁ : Measure M := (Ξ S₁)⁻¹ • Ξ.restrict S₁
    let Ξ₂ : Measure M := (Ξ S₂)⁻¹ • Ξ.restrict S₂
    have hΞ₁_prob : IsProbabilityMeasure Ξ₁ := by
      constructor
      rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter]
      exact ENNReal.inv_mul_cancel hS₁_pos.ne' hS₁_ne_top
    have hΞ₂_prob : IsProbabilityMeasure Ξ₂ := by
      constructor
      rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter]
      exact ENNReal.inv_mul_cancel hS₂_pos.ne' hS₂_ne_top
    have hΞ_decomp : Ξ = ENNReal.ofReal α • Ξ₁ + ENNReal.ofReal (1 - α) • Ξ₂ := by
      rw [hofReal_α, hofReal_1α]
      have h1 : Ξ S₁ • Ξ₁ = Ξ.restrict S₁ := by
        dsimp only [Ξ₁]
        rw [smul_smul, ENNReal.mul_inv_cancel hS₁_pos.ne' hS₁_ne_top, one_smul]
      have h2 : Ξ S₂ • Ξ₂ = Ξ.restrict S₂ := by
        dsimp only [Ξ₂]
        rw [smul_smul, ENNReal.mul_inv_cancel hS₂_pos.ne' hS₂_ne_top, one_smul]
      rw [h1, h2]
      exact (Measure.restrict_add_restrict_compl (μ := Ξ) hS₁_meas).symm
    let P₁ : Measure S := Ξ₁.bind Subtype.val
    let P₂ : Measure S := Ξ₂.bind Subtype.val
    have hP₁_mem : P₁ ∈ M := hM.2 Ξ₁ hΞ₁_prob
    have hP₂_mem : P₂ ∈ M := hM.2 Ξ₂ hΞ₂_prob
    have hP_decomp : P = ENNReal.ofReal α • P₁ + ENNReal.ofReal (1 - α) • P₂ := by
      ext B hB
      rw [← hbind, Measure.bind_apply hB measurable_subtype_coe.aemeasurable,
        hΞ_decomp, lintegral_add_measure]
      simp_rw [lintegral_smul_measure]
      simp only [P₁, P₂, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
        Measure.bind_apply hB measurable_subtype_coe.aemeasurable]
    have hP₁_eq_P₂ : P₁ = P₂ := hext P₁ P₂ hP₁_mem hP₂_mem α hα0 hα1 hP_decomp
    have hP₁_eq_P : P₁ = P := by
      rw [hP_decomp, ← hP₁_eq_P₂]
      ext B hB
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
      rw [← add_mul, ← ENNReal.ofReal_add hα0.le (sub_pos.mpr hα1).le, add_sub_cancel,
        ENNReal.ofReal_one, one_mul]
    have hP₁_apply : P₁ A₀ = ∫⁻ R : M, f R ∂Ξ₁ :=
      Measure.bind_apply hA₀ measurable_subtype_coe.aemeasurable
    have hΞ₁_ae : ∀ᵐ R ∂Ξ₁, R ∈ S₁ := by
      rw [ae_iff, show {a : M | a ∉ S₁} = S₁ᶜ from rfl]
      dsimp only [Ξ₁]
      rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply hS₁_meas.compl,
        Set.compl_inter_self, measure_empty, mul_zero]
    have hP₁_ne_P : P₁ A₀ ≠ P A₀ := by
      dsimp only [S₁] at hΞ₁_ae
      split_ifs at hΞ₁_ae with h
      · have hlt := lintegral_lt_of_ae_lt hf hPA₀_ne_top hΞ₁_ae
        rw [← hP₁_apply] at hlt
        exact hlt.ne
      · have hlt := lt_lintegral_of_ae_lt hf hPA₀_ne_top hΞ₁_ae
        rw [← hP₁_apply] at hlt
        exact hlt.ne'
    exact hP₁_ne_P (by rw [hP₁_eq_P])

end BarycenterConvexity

/-! ### Power-series uniqueness for central chi-squared parity mixtures -/

section ChiSquaredUniqueness

private lemma lintegral_exp_mul_chiSquared (k : ℕ) (t : ℝ) (ht : t < 0) :
    ∫⁻ x, ENNReal.ofReal (exp (t * x)) ∂chiSquaredMeasure (k : ℝ) =
      ENNReal.ofReal (((1 - 2 * t) ^ (-(2⁻¹ : ℝ))) ^ k) := by
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hprob : IsProbabilityMeasure (chiSquaredMeasure (k : ℝ)) :=
    isProbabilityMeasure_chiSquaredMeasure hk
  have ht' : t < 2⁻¹ := ht.trans (by norm_num)
  have hb : 0 < 1 - 2 * t := by linarith
  have hmgf : (∫ x, exp (t * x) ∂chiSquaredMeasure (k : ℝ)) =
      (1 - 2 * t) ^ (-((k : ℝ) / 2)) := by
    simpa only [mgf, id_eq] using mgf_id_chiSquaredMeasure hk ht'
  have hint : Integrable (fun x : ℝ ↦ exp (t * x)) (chiSquaredMeasure (k : ℝ)) := by
    apply mgf_pos_iff.mp
    rw [mgf, hmgf]
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (exp_pos _).le), hmgf]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
  congr 1
  ring

private lemma lintegral_exp_mul_sum_chiSquared {k : ℕ} {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n)
    (hsum : HasSum p 1) (t : ℝ) (ht : t < 0) :
    ∫⁻ x, ENNReal.ofReal (exp (t * x))
        ∂(Measure.sum fun n : ℕ ↦
            ENNReal.ofReal (p n) • chiSquaredMeasure ((k + 2 * n : ℕ) : ℝ)) =
      ENNReal.ofReal (∑' n : ℕ, p n * ((1 - 2 * t) ^ (-(2⁻¹ : ℝ))) ^ (k + 2 * n)) := by
  have hb : 0 < 1 - 2 * t := by linarith
  set u : ℝ := (1 - 2 * t) ^ (-(2⁻¹ : ℝ))
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hb _
  have hu_le : u ≤ 1 := by
    have h1 : 1 ≤ 1 - 2 * t := by linarith
    exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  have hsumm : Summable fun n : ℕ ↦ p n * u ^ (k + 2 * n) := by
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hp n) (pow_nonneg hu_pos.le _))
      (fun n ↦ ?_) hsum.summable
    exact mul_le_of_le_one_right (hp n) (pow_le_one₀ hu_pos.le hu_le)
  rw [lintegral_sum_measure]
  simp only [lintegral_smul_measure, smul_eq_mul, lintegral_exp_mul_chiSquared _ t ht]
  rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (hp n) (pow_nonneg hu_pos.le _)) hsumm]
  refine tsum_congr fun n ↦ ?_
  rw [ENNReal.ofReal_mul (hp n)]

private lemma pow_series_eq_of_eqOn_Ioo {a b : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hsa : Summable a) (hsb : Summable b)
    (heq : ∀ u ∈ Set.Ioo (0 : ℝ) 1, (∑' n : ℕ, a n * u ^ n) = ∑' n : ℕ, b n * u ^ n) :
    a = b := by
  let μ : Measure ℕ := Measure.sum fun n ↦ ENNReal.ofReal (a n) • Measure.dirac n
  let ν : Measure ℕ := Measure.sum fun n ↦ ENNReal.ofReal (b n) • Measure.dirac n
  have hμ_sing : ∀ n : ℕ, μ {n} = ENNReal.ofReal (a n) := fun n ↦ by
    simp only [μ, Measure.sum_apply _ (measurableSet_singleton n), _root_.smul_apply, smul_eq_mul]
    rw [tsum_eq_single n]
    · simp
    · intro m hm; simp [hm]
  have hν_sing : ∀ n : ℕ, ν {n} = ENNReal.ofReal (b n) := fun n ↦ by
    simp only [ν, Measure.sum_apply _ (measurableSet_singleton n), _root_.smul_apply, smul_eq_mul]
    rw [tsum_eq_single n]
    · simp
    · intro m hm; simp [hm]
  have hμ_fin : IsFiniteMeasure μ := by
    constructor
    simp only [μ, Measure.sum_apply _ MeasurableSet.univ, _root_.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg ha hsa]
    exact ENNReal.ofReal_lt_top
  have hν_fin : IsFiniteMeasure ν := by
    constructor
    simp only [ν, Measure.sum_apply _ MeasurableSet.univ, _root_.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hb hsb]
    exact ENNReal.ofReal_lt_top
  have hμ_real : ∀ n : ℕ, μ.real {n} = a n := fun n ↦ by
    rw [measureReal_def, hμ_sing, ENNReal.toReal_ofReal (ha n)]
  have hν_real : ∀ n : ℕ, ν.real {n} = b n := fun n ↦ by
    rw [measureReal_def, hν_sing, ENNReal.toReal_ofReal (hb n)]
  have hpgf_eq : Set.EqOn (pgf id μ) (pgf id ν) (Set.Ioo (0 : ℝ) 1) := by
    intro u hu
    have hu_abs : |u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], hu.2.le⟩
    rw [pgf_eq_tsum μ hu_abs, pgf_eq_tsum ν hu_abs]
    simp_rw [hμ_real, hν_real]
    exact heq u hu
  have hanal : Set.EqOn (pgf id μ) (pgf id ν) (Set.Ioo (-1 : ℝ) 1) := by
    have hpre : IsPreconnected (Set.Ioo (-1 : ℝ) 1) := isPreconnected_Ioo
    have hz : (1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
    have hev : pgf id μ =ᶠ[𝓝 (1 / 2 : ℝ)] pgf id ν :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds (by norm_num) (by norm_num)) hpgf_eq
    exact (analyticOnNhd_pgf μ).eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_pgf ν) hpre hz hev
  have hmeas_eq : μ = ν := measure_eq_of_pgf_eqOn hanal
  funext n
  rw [← hμ_real n, ← hν_real n, hmeas_eq]

private lemma chiSquared_shifted_series_eq {k l : ℕ} {p q : ℕ → ℝ}
    (hp : ∀ n, 0 ≤ p n) (hq : ∀ n, 0 ≤ q n) (hsp : HasSum p 1) (hsq : HasSum q 1)
    (heq : (Measure.sum fun n : ℕ ↦
        ENNReal.ofReal (p n) • chiSquaredMeasure ((k + 2 * n : ℕ) : ℝ)) =
      Measure.sum fun n : ℕ ↦
        ENNReal.ofReal (q n) • chiSquaredMeasure ((l + 2 * n : ℕ) : ℝ)) :
    (fun m : ℕ ↦ if k ≤ m ∧ (m - k) % 2 = 0 then p ((m - k) / 2) else 0) =
      fun m : ℕ ↦ if l ≤ m ∧ (m - l) % 2 = 0 then q ((m - l) / 2) else 0 := by
  let a : ℕ → ℝ := fun m ↦ if k ≤ m ∧ (m - k) % 2 = 0 then p ((m - k) / 2) else 0
  let b : ℕ → ℝ := fun m ↦ if l ≤ m ∧ (m - l) % 2 = 0 then q ((m - l) / 2) else 0
  have ha : ∀ m, 0 ≤ a m := fun m ↦ by
    dsimp only [a]
    split_ifs
    · exact hp _
    · exact le_rfl
  have hb : ∀ m, 0 ≤ b m := fun m ↦ by
    dsimp only [b]
    split_ifs
    · exact hq _
    · exact le_rfl
  have hinj_k : Function.Injective (fun n : ℕ ↦ k + 2 * n) := fun n₁ n₂ h ↦ by
    dsimp only at h
    omega
  have hinj_l : Function.Injective (fun n : ℕ ↦ l + 2 * n) := fun n₁ n₂ h ↦ by
    dsimp only at h
    omega
  have hsa : Summable a := by
    have hcomp : Summable (a ∘ fun n ↦ k + 2 * n) := by
      refine hsp.summable.congr fun n ↦ ?_
      simp [a]
    refine (hinj_k.summable_iff fun m hm ↦ ?_).mp hcomp
    dsimp only [a]
    split_ifs with h
    · exfalso
      apply hm
      refine ⟨(m - k) / 2, ?_⟩
      dsimp only
      omega
    · rfl
  have hsb : Summable b := by
    have hcomp : Summable (b ∘ fun n ↦ l + 2 * n) := by
      refine hsq.summable.congr fun n ↦ ?_
      simp [b]
    refine (hinj_l.summable_iff fun m hm ↦ ?_).mp hcomp
    dsimp only [b]
    split_ifs with h
    · exfalso
      apply hm
      refine ⟨(m - l) / 2, ?_⟩
      dsimp only
      omega
    · rfl
  apply pow_series_eq_of_eqOn_Ioo ha hb hsa hsb
  intro u hu
  let t : ℝ := (1 - u ^ (-(2 : ℝ))) / 2
  have hu2 : 1 < u ^ (-(2 : ℝ)) := by
    rw [Real.rpow_neg hu.1.le, Real.rpow_two]
    have hsq_lt : u ^ 2 < 1 := by nlinarith [hu.1, hu.2]
    have hsq_pos : 0 < u ^ 2 := pow_pos hu.1 2
    exact (one_lt_inv₀ hsq_pos).mpr hsq_lt
  have ht : t < 0 := by dsimp only [t]; linarith
  have hu_eq : (1 - 2 * t) ^ (-(2⁻¹ : ℝ)) = u := by
    have h12t : 1 - 2 * t = u ^ (-(2 : ℝ)) := by dsimp only [t]; ring
    rw [h12t, ← Real.rpow_mul hu.1.le]
    norm_num
  have hlint :
      ENNReal.ofReal (∑' n : ℕ, p n * u ^ (k + 2 * n)) =
        ENNReal.ofReal (∑' n : ℕ, q n * u ^ (l + 2 * n)) := by
    have h1 := lintegral_exp_mul_sum_chiSquared (k := k) hp hsp t ht
    have h2 := lintegral_exp_mul_sum_chiSquared (k := l) hq hsq t ht
    rw [heq, h2] at h1
    simpa only [hu_eq] using h1.symm
  have hsum_eq : (∑' n : ℕ, p n * u ^ (k + 2 * n)) = ∑' n : ℕ, q n * u ^ (l + 2 * n) :=
    (ENNReal.ofReal_eq_ofReal_iff
      (tsum_nonneg fun n ↦ mul_nonneg (hp n) (pow_nonneg hu.1.le _))
      (tsum_nonneg fun n ↦ mul_nonneg (hq n) (pow_nonneg hu.1.le _))).mp hlint
  have ha_summ_u : Summable fun m : ℕ ↦ a m * u ^ m := by
    refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (ha m) (pow_nonneg hu.1.le _))
      (fun m ↦ mul_le_of_le_one_right (ha m) (pow_le_one₀ hu.1.le hu.2.le)) hsa
  have hb_summ_u : Summable fun m : ℕ ↦ b m * u ^ m := by
    refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (hb m) (pow_nonneg hu.1.le _))
      (fun m ↦ mul_le_of_le_one_right (hb m) (pow_le_one₀ hu.1.le hu.2.le)) hsb
  have ha_tsum : (∑' m : ℕ, a m * u ^ m) = ∑' n : ℕ, p n * u ^ (k + 2 * n) := by
    have hhs := (hinj_k.hasSum_iff (f := fun m : ℕ ↦ a m * u ^ m)
      (a := ∑' m : ℕ, a m * u ^ m) fun m hm ↦ by
        have ham : a m = 0 := by
          dsimp only [a]
          split_ifs with h
          · exfalso; exact hm ⟨(m - k) / 2, by dsimp only; omega⟩
          · rfl
        simp [ham]).mpr ha_summ_u.hasSum
    have hhs' : HasSum (fun n : ℕ ↦ p n * u ^ (k + 2 * n)) (∑' m : ℕ, a m * u ^ m) :=
      hhs.congr_fun fun n ↦ by simp [a]
    exact hhs'.tsum_eq.symm
  have hb_tsum : (∑' m : ℕ, b m * u ^ m) = ∑' n : ℕ, q n * u ^ (l + 2 * n) := by
    have hhs := (hinj_l.hasSum_iff (f := fun m : ℕ ↦ b m * u ^ m)
      (a := ∑' m : ℕ, b m * u ^ m) fun m hm ↦ by
        have hbm : b m = 0 := by
          dsimp only [b]
          split_ifs with h
          · exfalso; exact hm ⟨(m - l) / 2, by dsimp only; omega⟩
          · rfl
        simp [hbm]).mpr hb_summ_u.hasSum
    have hhs' : HasSum (fun n : ℕ ↦ q n * u ^ (l + 2 * n)) (∑' m : ℕ, b m * u ^ m) :=
      hhs.congr_fun fun n ↦ by simp [b]
    exact hhs'.tsum_eq.symm
  rw [ha_tsum, hb_tsum, hsum_eq]

/-- Discrete mixture representations in the central chi-squared family `{χ²_{k + 2n} : n ∈ ℕ}` are
unique for every `k : ℕ`. -/
theorem chiSquared_parity_mixture_injective (k : ℕ) {p q : ℕ → ℝ}
    (hp : ∀ n, 0 ≤ p n) (hq : ∀ n, 0 ≤ q n) (hsp : HasSum p 1) (hsq : HasSum q 1)
    (heq : (Measure.sum fun n : ℕ ↦
        ENNReal.ofReal (p n) • chiSquaredMeasure ((k + 2 * n : ℕ) : ℝ)) =
      Measure.sum fun n : ℕ ↦
        ENNReal.ofReal (q n) • chiSquaredMeasure ((k + 2 * n : ℕ) : ℝ)) :
    p = q := by
  have h := chiSquared_shifted_series_eq hp hq hsp hsq heq
  funext n
  have hn := congrFun h (k + 2 * n)
  simpa using hn

/-- Discrete mixture representations in the odd-degree central chi-squared family
`{χ²_{1 + 2n} : n ∈ ℕ}` are unique. -/
theorem chiSquared_odd_mixture_injective {p q : ℕ → ℝ}
    (hp : ∀ n, 0 ≤ p n) (hq : ∀ n, 0 ≤ q n) (hsp : HasSum p 1) (hsq : HasSum q 1)
    (heq : (Measure.sum fun n : ℕ ↦ ENNReal.ofReal (p n) • chiSquaredMeasure (1 + 2 * (n : ℝ))) =
      Measure.sum fun n : ℕ ↦ ENNReal.ofReal (q n) • chiSquaredMeasure (1 + 2 * (n : ℝ))) :
    p = q := by
  apply chiSquared_parity_mixture_injective 1 hp hq hsp hsq
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] using heq

/-- Discrete mixture hulls of central chi-squared families `{χ²_{k + 2n} : n ∈ ℕ}` and
`{χ²_{l + 2n} : n ∈ ℕ}` with opposite parities `k % 2 ≠ l % 2` are disjoint. -/
theorem disjoint_discreteMixtureHull_chiSquared_of_parity_ne {k l : ℕ} (hpar : k % 2 ≠ l % 2) :
    Disjoint (discreteMixtureHull fun n : ℕ ↦ chiSquaredMeasure ((k + 2 * n : ℕ) : ℝ))
      (discreteMixtureHull fun n : ℕ ↦ chiSquaredMeasure ((l + 2 * n : ℕ) : ℝ)) := by
  rw [Set.disjoint_left]
  rintro μ ⟨p, hp, hsp, rfl⟩ ⟨q, hq, hsq, heq⟩
  have h := chiSquared_shifted_series_eq hp hq hsp hsq heq
  have hp0 : ∀ n, p n = 0 := fun n ↦ by
    have hn := congrFun h (k + 2 * n)
    have hnot : ¬ (l ≤ k + 2 * n ∧ (k + 2 * n - l) % 2 = 0) := by omega
    simpa [hnot] using hn
  have hts : ∑' n, p n = 0 := by simp [hp0]
  rw [hsp.tsum_eq] at hts
  exact one_ne_zero hts

end ChiSquaredUniqueness

/-! ### Geometric structure of noncentral chi-squared mixture families -/

section NoncentralChiSquaredGeometry

private lemma measurable_noncentralChiSquared_const (k : ℝ) :
    Measurable fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure k θ :=
  measurable_noncentralChiSquaredMeasure.comp (measurable_const.prodMk measurable_id)

private lemma bind_noncentralChiSquared_eq_mixedPoisson_bind (k : ℕ) (ν : Measure ℝ≥0) :
    ν.bind (fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure (k : ℝ) θ) =
      (mixedPoissonMeasure (ν.map (· / 2))).bind
        (fun n : ℕ ↦ chiSquaredMeasure ((k + 2 * n : ℕ) : ℝ)) := by
  have hhalf : Measurable (fun θ : ℝ≥0 ↦ θ / 2) := measurable_id.div_const 2
  have hcast : ∀ n : ℕ, chiSquaredMeasure ((k : ℝ) + 2 * (n : ℝ)) =
      chiSquaredMeasure ((k + 2 * n : ℕ) : ℝ) := fun n ↦ by push_cast; rfl
  calc
    ν.bind (fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure (k : ℝ) θ)
        = ν.bind (fun θ : ℝ≥0 ↦
            (poissonMeasure (θ / 2)).bind fun n : ℕ ↦
              chiSquaredMeasure ((k + 2 * n : ℕ) : ℝ)) := by
          congr 1
          funext θ
          rw [noncentralChiSquaredMeasure_of_nonneg (Nat.cast_nonneg k)]
          simp_rw [hcast]
    _ = (ν.bind fun θ : ℝ≥0 ↦ poissonMeasure (θ / 2)).bind
          (fun n : ℕ ↦ chiSquaredMeasure ((k + 2 * n : ℕ) : ℝ)) := by
          symm
          exact Measure.bind_bind (measurable_poissonMeasure.comp hhalf).aemeasurable .of_discrete
    _ = (mixedPoissonMeasure (ν.map (· / 2))).bind
          (fun n : ℕ ↦ chiSquaredMeasure ((k + 2 * n : ℕ) : ℝ)) := by
          rw [mixedPoissonMeasure_def, Measure.bind_map hhalf.aemeasurable
            measurable_poissonMeasure.aemeasurable]

private lemma mixtureHull_noncentralChiSq_subset_discreteMixtureHull (k : ℕ) :
    mixtureHull (fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure (k : ℝ) θ) ⊆
      discreteMixtureHull fun n : ℕ ↦ chiSquaredMeasure ((k + 2 * n : ℕ) : ℝ) := by
  rw [discreteMixtureHull_eq_mixtureHull]
  rintro P ⟨ν, hν, rfl⟩
  have hmap_prob : IsProbabilityMeasure (ν.map (· / 2)) := inferInstance
  refine ⟨mixedPoissonMeasure (ν.map (· / 2)), inferInstance, ?_⟩
  exact bind_noncentralChiSquared_eq_mixedPoisson_bind k ν

/-- The central chi-squared distribution with 3 degrees of freedom lies in the discrete mixture
hull of odd-degree central chi-squared distributions, but not in the mixture hull of one-degree-
of-freedom noncentral chi-squared distributions. -/
theorem chiSquared_three_mem_sdiff_mixtureHull_noncentralChiSq_one :
    chiSquaredMeasure 3 ∈
      (discreteMixtureHull fun k : ℕ ↦ chiSquaredMeasure (1 + 2 * (k : ℝ))) \
        mixtureHull (fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure 1 θ) := by
  constructor
  · refine ⟨fun k ↦ if k = 1 then 1 else 0, fun k ↦ by dsimp only; split_ifs <;> norm_num,
      hasSum_ite_eq 1 (1 : ℝ), ?_⟩
    ext s hs
    simp only [Measure.sum_apply _ hs, _root_.smul_apply, smul_eq_mul]
    rw [tsum_eq_single 1]
    · norm_num
    · intro k hk
      simp [hk]
  · rintro ⟨ν, hν, heq⟩
    have hmap_prob : IsProbabilityMeasure (ν.map (· / 2)) := inferInstance
    let μ := mixedPoissonMeasure (ν.map (· / 2))
    have hμ_prob : IsProbabilityMeasure μ := inferInstance
    have hbind : ν.bind (fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure 1 θ) =
        Measure.sum fun n : ℕ ↦ ENNReal.ofReal (μ.real {n}) •
          chiSquaredMeasure ((1 + 2 * n : ℕ) : ℝ) := by
      have h1 := bind_noncentralChiSquared_eq_mixedPoisson_bind 1 ν
      simp only [Nat.cast_one] at h1
      rw [h1, bind_eq_sum_of_countable]
      congr 1
      funext n
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
    have hchi3 : chiSquaredMeasure 3 =
        Measure.sum fun n : ℕ ↦ ENNReal.ofReal (if n = 1 then (1 : ℝ) else 0) •
          chiSquaredMeasure ((1 + 2 * n : ℕ) : ℝ) := by
      ext s hs
      simp only [Measure.sum_apply _ hs, _root_.smul_apply, smul_eq_mul]
      rw [tsum_eq_single 1]
      · norm_num
      · intro n hn; simp [hn]
    have hweights := chiSquared_parity_mixture_injective 1
      (fun n ↦ by split_ifs <;> norm_num) (fun _ ↦ measureReal_nonneg)
      (hasSum_ite_eq 1 (1 : ℝ)) (hasSum_measureReal_singleton_of_prob μ)
      (by rw [← hchi3, ← hbind, heq])
    have hzero : μ.real {0} = 0 := by
      have := congrFun hweights 0
      simpa using this.symm
    have hpos : 0 < μ.real {0} :=
      mixedPoissonMeasure_real_singleton_zero_pos (ν.map (· / 2))
    exact hpos.ne' hzero

/-- The mixture hull of one-degree-of-freedom noncentral chi-squared distributions is strictly
contained in the discrete mixture hull of odd-degree central chi-squared distributions. -/
theorem mixtureHull_noncentralChiSq_one_ssubset :
    mixtureHull (fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure 1 θ) ⊂
      discreteMixtureHull fun k : ℕ ↦ chiSquaredMeasure (1 + 2 * (k : ℝ)) := by
  have hsub : mixtureHull (fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure 1 θ) ⊆
      discreteMixtureHull fun k : ℕ ↦ chiSquaredMeasure (1 + 2 * (k : ℝ)) := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] using
      mixtureHull_noncentralChiSq_subset_discreteMixtureHull 1
  refine Set.ssubset_iff_exists.mpr ⟨hsub, chiSquaredMeasure 3,
    chiSquared_three_mem_sdiff_mixtureHull_noncentralChiSq_one.1,
    chiSquared_three_mem_sdiff_mixtureHull_noncentralChiSq_one.2⟩

private lemma eq_dirac_of_mixedPoissonMeasure_eq_poissonMeasure {ρ : Measure ℝ≥0}
    [IsProbabilityMeasure ρ] {r : ℝ≥0} (h : mixedPoissonMeasure ρ = poissonMeasure r) :
    ρ = Measure.dirac r := by
  have hmem2_pois : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (poissonMeasure r) := by
    have hreal : MemLp id 2 (Po(ℝ, r)) := memLp_id_map_cast_poissonMeasure r 2
    have hcomp := (memLp_map_measure_iff (p := 2) (μ := poissonMeasure r)
      (f := (Nat.cast : ℕ → ℝ)) (g := id) (by fun_prop) (by fun_prop)).mp hreal
    simpa only [Function.id_comp] using hcomp
  have hmem2_ρ : MemLp (fun x : ℝ≥0 ↦ (x : ℝ)) 2 ρ :=
    memLp_two_natCast_mixedPoissonMeasure_iff.mp (h ▸ hmem2_pois)
  have hmean : ∫ x, (x : ℝ) ∂ρ = (r : ℝ) := by
    have := integral_natCast_mixedPoissonMeasure ρ
    rw [h, integral_natCast_poissonMeasure] at this
    exact this.symm
  have hvar : variance (fun x : ℝ≥0 ↦ (x : ℝ)) ρ = 0 := by
    have hv := variance_mixedPoissonMeasure ρ hmem2_ρ
    rw [h, variance_natCast_poissonMeasure, hmean] at hv
    linarith
  have hae : ∀ᵐ x : ℝ≥0 ∂ρ, (x : ℝ) = (r : ℝ) := by
    have := ae_eq_integral_of_variance_eq_zero hmem2_ρ hvar
    simpa only [hmean] using this
  have hae_nn : ∀ᵐ x ∂ρ, x = r := hae.mono fun x hx ↦ NNReal.coe_injective hx
  ext s hs
  have h1 : ρ s = ρ (s ∩ {r}) := by
    refine measure_congr ?_
    filter_upwards [hae_nn] with x hx
    simp [hx]
  rw [h1, Measure.dirac_apply' r hs]
  by_cases hr : r ∈ s
  · have hsr : s ∩ {r} = {r} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hr)
    have hcompl : ρ ({r}ᶜ : Set ℝ≥0) = 0 := by
      have hset : ({r}ᶜ : Set ℝ≥0) = {x : ℝ≥0 | ¬ x = r} := rfl
      rw [hset, ← ae_iff]
      exact hae_nn
    have huniv : ρ {r} = 1 := by
      have := measure_add_measure_compl (μ := ρ) (measurableSet_singleton r)
      rw [hcompl, add_zero, measure_univ] at this
      exact this
    rw [hsr]
    simp [hr, huniv]
  · have hsr : s ∩ {r} = ∅ := Set.inter_singleton_eq_empty.mpr hr
    rw [hsr]
    simp [hr]

private lemma eq_dirac_of_convex_eq_dirac {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {ν₁ ν₂ : Measure α}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] {a : α} {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1)
    (heq : ENNReal.ofReal c • ν₁ + ENNReal.ofReal (1 - c) • ν₂ = Measure.dirac a) :
    ν₁ = Measure.dirac a ∧ ν₂ = Measure.dirac a := by
  have hc_ne : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc0).ne'
  have h1c_ne : ENNReal.ofReal (1 - c) ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hc1)).ne'
  have hcompl : (ENNReal.ofReal c • ν₁ + ENNReal.ofReal (1 - c) • ν₂) ({a}ᶜ) = 0 := by
    rw [heq]
    simp
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, add_eq_zero,
    mul_eq_zero, hc_ne, h1c_ne, false_or] at hcompl
  have hdir : ∀ (ν : Measure α) [IsProbabilityMeasure ν], ν ({a}ᶜ) = 0 → ν = Measure.dirac a := by
    intro ν hν h0
    ext s hs
    rw [Measure.dirac_apply' a hs]
    by_cases ha : a ∈ s
    · have hsc : sᶜ ⊆ {a}ᶜ := fun x hx hxa ↦ hx (hxa ▸ ha)
      have hsc0 : ν sᶜ = 0 := measure_mono_null hsc h0
      have := measure_add_measure_compl (μ := ν) hs
      rw [hsc0, add_zero, hν.measure_univ] at this
      simp [ha, this]
    · have hs_sub : s ⊆ {a}ᶜ := fun x hx hxa ↦ ha (hxa ▸ hx)
      simp [ha, measure_mono_null hs_sub h0]
  exact ⟨hdir ν₁ hcompl.1, hdir ν₂ hcompl.2⟩

/-- Every one-degree-of-freedom noncentral chi-squared distribution `χ²_1(η)` is an extreme point
of the mixture hull `Mix {χ²_1(θ) : θ ≥ 0}`. -/
theorem isExtremeMeasure_noncentralChiSq_one (η : ℝ≥0) :
    IsExtremeMeasure (mixtureHull fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure 1 θ)
      (noncentralChiSquaredMeasure 1 η) := by
  have hmeas := measurable_noncentralChiSquared_const 1
  refine ⟨⟨Measure.dirac η, inferInstance, (Measure.dirac_bind hmeas η).symm⟩, ?_⟩
  rintro P₁ P₂ ⟨ν₁, hν₁, rfl⟩ ⟨ν₂, hν₂, rfl⟩ α hα0 hα1 hdecomp
  let ν : Measure ℝ≥0 := ENNReal.ofReal α • ν₁ + ENNReal.ofReal (1 - α) • ν₂
  have hν_prob : IsProbabilityMeasure ν := by
    constructor
    simp only [ν, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      hν₁.measure_univ, hν₂.measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hα0.le (sub_pos.mpr hα1).le, add_sub_cancel, ENNReal.ofReal_one]
  have hbind_ν : ν.bind (fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure 1 θ) =
      noncentralChiSquaredMeasure 1 η := by
    rw [hdecomp]
    ext s hs
    simp only [ν, Measure.bind_apply hs hmeas.aemeasurable, _root_.add_apply,
      _root_.smul_apply, smul_eq_mul, lintegral_add_measure, lintegral_smul_measure]
  have hmap_prob : IsProbabilityMeasure (ν.map (· / 2)) := inferInstance
  let μ := mixedPoissonMeasure (ν.map (· / 2))
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  have hμ_eq_sum : ν.bind (fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure 1 θ) =
      Measure.sum fun n : ℕ ↦ ENNReal.ofReal (μ.real {n}) •
        chiSquaredMeasure ((1 + 2 * n : ℕ) : ℝ) := by
    have h1 := bind_noncentralChiSquared_eq_mixedPoisson_bind 1 ν
    simp only [Nat.cast_one] at h1
    rw [h1, bind_eq_sum_of_countable]
    congr 1
    funext n
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hη_eq_sum : noncentralChiSquaredMeasure 1 η =
      Measure.sum fun n : ℕ ↦ ENNReal.ofReal ((poissonMeasure (η / 2)).real {n}) •
        chiSquaredMeasure ((1 + 2 * n : ℕ) : ℝ) := by
    rw [noncentralChiSquaredMeasure_eq_sum (by norm_num)]
    congr 1
    funext n
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    push_cast
    rfl
  have hweights := chiSquared_parity_mixture_injective 1
    (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_nonneg)
    (hasSum_measureReal_singleton_of_prob μ)
    (hasSum_measureReal_singleton_of_prob (poissonMeasure (η / 2)))
    (by rw [← hμ_eq_sum, ← hη_eq_sum, hbind_ν])
  have hμ_pois : μ = poissonMeasure (η / 2) := by
    apply Measure.ext_of_singleton
    intro n
    have hn : μ.real {n} = (poissonMeasure (η / 2)).real {n} := congrFun hweights n
    rw [measureReal_def, measureReal_def] at hn
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top _ _)).mp hn
  have hmap_dirac : ν.map (· / 2) = Measure.dirac (η / 2) :=
    eq_dirac_of_mixedPoissonMeasure_eq_poissonMeasure hμ_pois
  have hν_dirac : ν = Measure.dirac η := by
    have hmul2 : Measurable (fun x : ℝ≥0 ↦ 2 * x) := measurable_const.mul measurable_id
    have hdiv2 : Measurable (fun x : ℝ≥0 ↦ x / 2) := measurable_id.div_const 2
    have hcomp : (fun x : ℝ≥0 ↦ 2 * x) ∘ (fun x : ℝ≥0 ↦ x / 2) = id := by
      funext x
      simp [mul_div_cancel₀]
    have h1 := congrArg (Measure.map (fun x : ℝ≥0 ↦ 2 * x)) hmap_dirac
    rw [Measure.map_map hmul2 hdiv2, hcomp, Measure.map_id, Measure.map_dirac' hmul2] at h1
    simpa [mul_div_cancel₀] using h1
  obtain ⟨h1, h2⟩ := eq_dirac_of_convex_eq_dirac hα0 hα1 hν_dirac
  rw [h1, h2]

/-- No countable family of measures provides a minimal discrete mixture representation of the
one-degree-of-freedom noncentral chi-squared family `{χ²_1(θ) : θ ≥ 0}`. -/
theorem not_exists_minimal_discreteMixtureRepr_noncentralChiSq_one
    {E : Type*} [Countable E] (Q : E → Measure ℝ) :
    mixtureHull (fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure 1 θ) ≠ discreteMixtureHull Q := by
  intro heq
  have hrange_sub : Set.range (fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure 1 θ) ⊆ Set.range Q := by
    rintro P ⟨θ, rfl⟩
    have hext := isExtremeMeasure_noncentralChiSq_one θ
    rw [heq] at hext
    exact extreme_subset_range_of_discreteMixtureHull Q hext
  have hinj : Function.Injective (fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure 1 θ) := by
    intro θ₁ θ₂ h
    have hmean := congrArg (fun μ : Measure ℝ ↦ ∫ x, x ∂μ) h
    simp only [integral_id_noncentralChiSquaredMeasure (by norm_num : (0 : ℝ) ≤ 1)] at hmean
    exact NNReal.coe_injective (by linarith)
  have hcount_range : (Set.range (fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure 1 θ)).Countable :=
    (Set.countable_range Q).mono hrange_sub
  have hcount_nnreal : Countable ℝ≥0 := by
    have : Countable (Set.range (fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure 1 θ)) :=
      hcount_range.to_subtype
    exact Function.Injective.countable (f := Set.rangeFactorization
      (fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure 1 θ)) (fun θ₁ θ₂ h ↦
        hinj (congrArg Subtype.val h))
  have hcount_Ici : (Set.Ici (0 : ℝ)).Countable := by
    have hbij : Set.range (NNReal.toReal) = Set.Ici (0 : ℝ) := by
      ext x
      simp only [Set.mem_range, Set.mem_Ici]
      exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ r.coe_nonneg, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
    rw [← hbij]
    exact Set.countable_range _
  exact not_countable_univ (α := ℝ) (by
    have hunion : (Set.univ : Set ℝ) = Set.Ici 0 ∪ (Neg.neg '' Set.Ici (0 : ℝ)) := by
      ext x
      simp only [Set.mem_univ, Set.mem_union, Set.mem_Ici, Set.mem_image, true_iff]
      rcases le_total 0 x with hx | hx
      · exact Or.inl hx
      · exact Or.inr ⟨-x, neg_nonneg.mpr hx, neg_neg x⟩
    rw [hunion]
    exact hcount_Ici.union (hcount_Ici.image _))

/-- The representation of the full positive-integer-degree noncentral chi-squared family
`{χ²_k(θ) : k > 0, θ ≥ 0}` in terms of central chi-squared distributions `{χ²_k : k > 0}` is
minimal: their mixture hulls are equal. -/
theorem mixtureHull_noncentralChiSq_all_eq :
    mixtureHull (fun p : {k : ℕ // 0 < k} × ℝ≥0 ↦ noncentralChiSquaredMeasure (p.1.1 : ℝ) p.2) =
      discreteMixtureHull fun k : {k : ℕ // 0 < k} ↦ chiSquaredMeasure (k.1 : ℝ) := by
  classical
  let PosNat := {k : ℕ // 0 < k}
  have hmeas_all :
      Measurable (fun p : PosNat × ℝ≥0 ↦ noncentralChiSquaredMeasure (p.1.1 : ℝ) p.2) :=
    measurable_noncentralChiSquaredMeasure.comp
      (((Measurable.of_discrete (f := fun k : PosNat ↦ (k.1 : ℝ))).comp measurable_fst).prodMk
        measurable_snd)
  apply Set.Subset.antisymm
  · rw [discreteMixtureHull_eq_mixtureHull]
    rintro P ⟨τ, hτ, rfl⟩
    let step : PosNat → ℕ → PosNat := fun k n ↦ ⟨k.1 + 2 * n, by have := k.2; positivity⟩
    let K : PosNat × ℝ≥0 → Measure PosNat := fun p ↦ (poissonMeasure (p.2 / 2)).map (step p.1)
    have hK_meas : Measurable K := by
      apply Measure.measurable_measure.2
      intro s hs
      have hK_apply : ∀ p : PosNat × ℝ≥0, K p s =
          ∑' n : ℕ, if step p.1 n ∈ s then poissonMeasure (p.2 / 2) {n} else 0 := fun p ↦ by
        dsimp only [K]
        rw [Measure.map_apply .of_discrete hs]
        have hu : (step p.1 ⁻¹' s) =
            ⋃ n : ℕ, if step p.1 n ∈ s then {n} else ∅ := by
          ext n
          simp only [Set.mem_preimage, Set.mem_iUnion]
          constructor
          · intro hn; exact ⟨n, by simp [hn]⟩
          · rintro ⟨m, hm⟩
            split_ifs at hm with h
            · rw [Set.mem_singleton_iff.mp hm]; exact h
            · simp at hm
        rw [hu, measure_iUnion]
        · refine tsum_congr fun n ↦ ?_
          split_ifs <;> simp
        · intro i j hij
          dsimp only [Function.onFun]
          split_ifs <;> simp [hij]
        · intro n
          split_ifs <;> simp
      simp_rw [hK_apply]
      refine Measurable.tsum fun n ↦ ?_
      have hset : MeasurableSet {p : PosNat × ℝ≥0 | step p.1 n ∈ s} := by
        have hcomp : Measurable (fun p : PosNat × ℝ≥0 ↦ step p.1 n) :=
          (Measurable.of_discrete (f := fun k : PosNat ↦ step k n)).comp measurable_fst
        exact hcomp hs
      exact Measurable.ite hset
        ((Measure.measurable_coe (measurableSet_singleton n)).comp
          (measurable_poissonMeasure.comp (measurable_snd.div_const 2)))
        measurable_const
    have hK_prob : ∀ p, IsProbabilityMeasure (K p) := fun p ↦
      (Measure.isProbabilityMeasure_map_iff
        (Measurable.of_discrete (f := step p.1)).aemeasurable).mpr inferInstance
    have hbind_eq : ∀ p : PosNat × ℝ≥0,
        noncentralChiSquaredMeasure (p.1.1 : ℝ) p.2 =
          (K p).bind (fun k : PosNat ↦ chiSquaredMeasure (k.1 : ℝ)) := fun p ↦ by
      dsimp only [K]
      rw [noncentralChiSquaredMeasure_of_nonneg (Nat.cast_nonneg _),
        Measure.bind_map .of_discrete .of_discrete]
      congr 1
      funext n
      congr 1
      simp [step]
    have hτK_prob : IsProbabilityMeasure (τ.bind K) :=
      isProbabilityMeasure_bind hK_meas.aemeasurable (ae_of_all _ hK_prob)
    refine ⟨τ.bind K, hτK_prob, ?_⟩
    rw [Measure.bind_bind hK_meas.aemeasurable .of_discrete]
    congr 1
    funext p
    exact hbind_eq p
  · rw [discreteMixtureHull_eq_mixtureHull]
    rintro P ⟨μ, hμ, rfl⟩
    let emb : PosNat → PosNat × ℝ≥0 := fun k ↦ (k, 0)
    have hemb_meas : Measurable emb := Measurable.of_discrete
    have hmap_prob : IsProbabilityMeasure (μ.map emb) := inferInstance
    refine ⟨μ.map emb, hmap_prob, ?_⟩
    rw [Measure.bind_map hemb_meas.aemeasurable hmeas_all.aemeasurable]
    congr 1
    funext k
    simp [emb]

/-- If natural numbers `k` and `l` have different parities, then the mixture hulls of the
noncentral chi-squared families `{χ²_k(θ) : θ ≥ 0}` and `{χ²_l(θ) : θ ≥ 0}` are disjoint. -/
theorem disjoint_mixtureHull_noncentralChiSq_of_parity_ne {k l : ℕ}
    (hpar : k % 2 ≠ l % 2) :
    Disjoint (mixtureHull fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure (k : ℝ) θ)
      (mixtureHull fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure (l : ℝ) θ) :=
  (disjoint_discreteMixtureHull_chiSquared_of_parity_ne hpar).mono
    (mixtureHull_noncentralChiSq_subset_discreteMixtureHull k)
    (mixtureHull_noncentralChiSq_subset_discreteMixtureHull l)

end NoncentralChiSquaredGeometry

end Papers.arxiv_2206_11094
