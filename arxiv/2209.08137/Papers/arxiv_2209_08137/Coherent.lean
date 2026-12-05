module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Freddy Delbaen, "Monetary Utility Functions
   on $C_b(X)$ Spaces", arXiv:2209.08137, https://arxiv.org/abs/2209.08137. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_2209_08137.Basic
public import Papers.arxiv_2209_08137.DualityCompact
public import Papers.arxiv_2209_08137.Topology

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Representation of Fatou Coherent Monetary Utility Functions on $C_b(X)$

This module formalizes Sections 3 and 4 of Freddy Delbaen's *"Monetary Utility Functions on
$C_b(X)$ Spaces"* (`arXiv:2209.08137`), proving that every Fatou coherent monetary utility
function $u : C_b(X) \to \mathbb{R}$ on a Polish space $X$ admits a dual representation
$$
u(f) = \inf_{\mu \in \mathcal{S}_0} \int_X f\,d\mu, \qquad
\mathcal{A} = \left\{f \in C_b(X) \;\middle|\; \forall \mu \in \mathcal{S}_0,\;
\int_X f\,d\mu \ge 0\right\}
$$
for a nonempty weak$^*$ closed convex set $\mathcal{S}_0$ of Borel probability measures on $X$.

## Main declarations

- `Papers.arxiv_2209_08137.pullbackProbabilityMeasure` and
  `Papers.arxiv_2209_08137.integral_pullbackProbabilityMeasure`: restriction/pullback of a Borel
  probability measure on a compactification $Y$ assigning zero mass to the remainder $Y \setminus X$
  to a Borel probability measure on $X$, preserving integrals of continuous extensions.
- `Papers.arxiv_2209_08137.probToWeakDualBcf`: weak$^*$ embedding of `ProbabilityMeasure X`
  into `WeakDual ℝ (X →ᵇ ℝ)`.
- `Papers.arxiv_2209_08137.stoneCechDualSlice`,
  `Papers.arxiv_2209_08137.isOpen_coherent_slice_measure_lt`, and
  `Papers.arxiv_2209_08137.dense_coherent_slice_measure_lt`: Lemma 1 (Section 3), showing that
  for each compact $G_\delta$ remainder piece $M_n \subseteq \beta X \setminus X$ and
  $\varepsilon > 0$, the slice $\{\mu \in \mathcal{S}_\beta \mid \mu(M_n) < \varepsilon\}$ is open
  and dense in $\mathcal{S}_\beta$.
- `Papers.arxiv_2209_08137.coherent_representation_theorem`: Theorem 1 (Section 3 proof via
  the Stone–Čech compactification $\beta X$ and Baire category).
- `Papers.arxiv_2209_08137.coherent_representation_via_compactification`: Section 4 alternative
  proof via the metrizable compactification $K$, Baire category, and infimal-convolution
  approximation from above.

## Source correspondence

- Section 3, Lemma 1 (`main.tex`, lines 243–253):
  `stoneCechDualSlice`, `isOpen_coherent_slice_measure_lt`, `dense_coherent_slice_measure_lt`.
- Section 1, Theorem 1 and Section 3 (`main.tex`, lines 187–194
  and 234–263): `pullbackProbabilityMeasure`, `integral_pullbackProbabilityMeasure`,
  `coherent_representation_theorem`.
- Section 4 (`main.tex`, lines 264–294):
  `coherent_representation_via_compactification`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2209_08137

section PullbackMeasure

/-- Pull back a Borel probability measure `μ` on `Y` along a topological embedding `ι : X → Y`
whose complement `(Set.range ι)ᶜ` is a countable union of measurable sets and carries zero `μ`-mass,
producing a Borel probability measure on `X`. -/
noncomputable def pullbackProbabilityMeasure
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {ι : X → Y} (hι : Topology.IsEmbedding ι)
    {M : ℕ → Set Y} (hM_union : (Set.range ι)ᶜ = ⋃ n : ℕ, M n)
    (hM_meas : ∀ n, MeasurableSet (M n))
    (μ : ProbabilityMeasure Y) (hμ_zero : (μ : Measure Y) (Set.range ι)ᶜ = 0) :
    ProbabilityMeasure X :=
  have hrange_meas : MeasurableSet (Set.range ι) :=
    (hM_union ▸ MeasurableSet.iUnion hM_meas).of_compl
  have hemb : MeasurableEmbedding ι := hι.measurableEmbedding hrange_meas
  ⟨(μ : Measure Y).comap ι, ⟨by
    rw [hemb.comap_apply, Set.image_univ]
    have hsum := measure_add_measure_compl (μ := (μ : Measure Y)) hrange_meas
    rwa [hμ_zero, add_zero, measure_univ] at hsum⟩⟩

@[simp]
theorem pullbackProbabilityMeasure_coe
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {ι : X → Y} (hι : Topology.IsEmbedding ι)
    {M : ℕ → Set Y} (hM_union : (Set.range ι)ᶜ = ⋃ n : ℕ, M n)
    (hM_meas : ∀ n, MeasurableSet (M n))
    (μ : ProbabilityMeasure Y) (hμ_zero : (μ : Measure Y) (Set.range ι)ᶜ = 0) :
    (pullbackProbabilityMeasure hι hM_union hM_meas μ hμ_zero : Measure X) =
      (μ : Measure Y).comap ι :=
  rfl

/-- Integrating `f : X →ᵇ ℝ` against `pullbackProbabilityMeasure` equals integrating any
continuous extension `g : C(Y, ℝ)` against `μ`. -/
theorem integral_pullbackProbabilityMeasure
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {ι : X → Y} (hι : Topology.IsEmbedding ι)
    {M : ℕ → Set Y} (hM_union : (Set.range ι)ᶜ = ⋃ n : ℕ, M n)
    (hM_meas : ∀ n, MeasurableSet (M n))
    (μ : ProbabilityMeasure Y) (hμ_zero : (μ : Measure Y) (Set.range ι)ᶜ = 0)
    (f : X →ᵇ ℝ) (g : C(Y, ℝ)) (hfg : ∀ x, g (ι x) = f x) :
    ∫ x, f x ∂(pullbackProbabilityMeasure hι hM_union hM_meas μ hμ_zero) = ∫ y, g y ∂μ := by
  have hemb : MeasurableEmbedding ι :=
    hι.measurableEmbedding (hM_union ▸ MeasurableSet.iUnion hM_meas).of_compl
  calc
    ∫ x, f x ∂(pullbackProbabilityMeasure hι hM_union hM_meas μ hμ_zero)
      = ∫ x, g (ι x) ∂((μ : Measure Y).comap ι) := by simp_rw [hfg]; rfl
    _ = ∫ y, g y ∂(((μ : Measure Y).comap ι).map ι) := (hemb.integral_map g).symm
    _ = ∫ y, g y ∂((μ : Measure Y).restrict (Set.range ι)) := by rw [hemb.map_comap]
    _ = ∫ y, g y ∂μ := by rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ_zero)]

end PullbackMeasure

section WeakDualBcf

/-- Embed a Borel probability measure on `X` into `WeakDual ℝ (X →ᵇ ℝ)` via `f ↦ ∫ x, f x ∂μ`. -/
noncomputable def probToWeakDualBcf {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : ProbabilityMeasure X) : WeakDual ℝ (X →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun f := ∫ x, f x ∂μ
      map_add' f₁ f₂ := integral_add
        (BoundedContinuousFunction.integrable (μ : Measure X) f₁)
        (BoundedContinuousFunction.integrable (μ : Measure X) f₂)
      map_smul' r f := integral_smul r f }
    1
    fun f ↦ by
      rw [one_mul]
      calc ‖∫ x, f x ∂μ‖
        _ ≤ ‖f‖ * (μ : Measure X).real Set.univ :=
            norm_integral_le_of_norm_le_const (ae_of_all _ fun x ↦ f.norm_coe_le_norm x)
        _ = ‖f‖ := by simp [Measure.real]

@[simp]
theorem probToWeakDualBcf_apply {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : ProbabilityMeasure X) (f : X →ᵇ ℝ) :
    probToWeakDualBcf μ f = ∫ x, f x ∂μ :=
  rfl

/-- `probToWeakDualBcf` is continuous with respect to the weak$^*$ topologies. -/
theorem continuous_probToWeakDualBcf {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] : Continuous (probToWeakDualBcf (X := X)) :=
  WeakDual.continuous_of_continuous_eval fun f ↦
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction f

private noncomputable def convexCombProbMeasure
    {Y : Type*} [MeasurableSpace Y]
    (μ₁ μ₂ : ProbabilityMeasure Y) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ProbabilityMeasure Y :=
  let ν : Measure Y := ENNReal.ofReal a • (μ₁ : Measure Y) + ENNReal.ofReal b • (μ₂ : Measure Y)
  ⟨ν, ⟨by
    simp only [ν, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]⟩⟩

private lemma integral_convexCombProbMeasure
    {Y : Type*} [MeasurableSpace Y]
    (μ₁ μ₂ : ProbabilityMeasure Y) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {g : Y → ℝ} (hg₁ : Integrable g (μ₁ : Measure Y)) (hg₂ : Integrable g (μ₂ : Measure Y)) :
    ∫ y, g y ∂(convexCombProbMeasure μ₁ μ₂ ha hb hab) =
      a * ∫ y, g y ∂μ₁ + b * ∫ y, g y ∂μ₂ := by
  change ∫ y, g y ∂(ENNReal.ofReal a • (μ₁ : Measure Y) + ENNReal.ofReal b • (μ₂ : Measure Y)) = _
  rw [integral_add_measure (hg₁.smul_measure ENNReal.ofReal_ne_top)
    (hg₂.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure]
  simp [ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

private lemma convex_image_probToWeakDualBcf_acceptDual
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (u : (X →ᵇ ℝ) → ℝ) :
    Convex ℝ (probToWeakDualBcf ''
      {μ : ProbabilityMeasure X | ∀ f ∈ acceptSet u, 0 ≤ ∫ x, f x ∂μ}) := by
  rintro _ ⟨μ₁, hμ₁, rfl⟩ _ ⟨μ₂, hμ₂, rfl⟩ a b ha hb hab
  let ν := convexCombProbMeasure μ₁ μ₂ ha hb hab
  have hν_int : ∀ f : X →ᵇ ℝ, ∫ x, f x ∂ν = a * ∫ x, f x ∂μ₁ + b * ∫ x, f x ∂μ₂ := fun f ↦
    integral_convexCombProbMeasure μ₁ μ₂ ha hb hab
      (BoundedContinuousFunction.integrable (μ₁ : Measure X) f)
      (BoundedContinuousFunction.integrable (μ₂ : Measure X) f)
  refine ⟨ν, fun f hf ↦ ?_, ContinuousLinearMap.ext fun f ↦ ?_⟩
  · rw [hν_int]
    exact add_nonneg (mul_nonneg ha (hμ₁ f hf)) (mul_nonneg hb (hμ₂ f hf))
  · change ∫ x, f x ∂ν = a * ∫ x, f x ∂μ₁ + b * ∫ x, f x ∂μ₂
    exact hν_int f

private lemma isClosed_acceptDual
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (u : (X →ᵇ ℝ) → ℝ) :
    IsClosed {μ : ProbabilityMeasure X | ∀ f ∈ acceptSet u, 0 ≤ ∫ x, f x ∂μ} := by
  have heq : {μ : ProbabilityMeasure X | ∀ f ∈ acceptSet u, 0 ≤ ∫ x, f x ∂μ} =
      ⋂ f ∈ acceptSet u, {μ : ProbabilityMeasure X | 0 ≤ ∫ x, f x ∂μ} := by
    ext μ
    simp
  rw [heq]
  exact isClosed_biInter fun f _ ↦
    isClosed_le continuous_const
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f)

private lemma eq_sInf_of_acceptSet_eq_forall_integral
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {u : (X →ᵇ ℝ) → ℝ} (hu : IsConcaveMonetaryUtility u)
    {S₀ : Set (ProbabilityMeasure X)} (hS₀_ne : S₀.Nonempty)
    (hacc : acceptSet u = {f : X →ᵇ ℝ | ∀ μ ∈ S₀, 0 ≤ ∫ x, f x ∂μ})
    (f : X →ᵇ ℝ) :
    u f = sInf ((fun μ : ProbabilityMeasure X ↦ ∫ x, f x ∂μ) '' S₀) ∧
      u f = ⨅ μ : S₀, ∫ x, f x ∂μ.1 := by
  let E : Set ℝ := (fun μ : ProbabilityMeasure X ↦ ∫ x, f x ∂μ) '' S₀
  have hE_ne : E.Nonempty := hS₀_ne.image _
  have hE_bdd : BddBelow E := by
    refine ⟨-‖f‖, ?_⟩
    rintro _ ⟨μ, -, rfl⟩
    have habs : |∫ x, f x ∂μ| ≤ ‖f‖ := by
      calc |∫ x, f x ∂μ|
        _ ≤ ∫ x, |f x| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _ : X, ‖f‖ ∂μ :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
              (integrable_const ‖f‖) (ae_of_all _ fun x ↦ f.norm_coe_le_norm x)
        _ = ‖f‖ := by simp
    exact (abs_le.mp habs).1
  have hsub_int : ∀ (μ : ProbabilityMeasure X) (a : ℝ),
      ∫ x, (f - BoundedContinuousFunction.const X a) x ∂μ = ∫ x, f x ∂μ - a := by
    intro μ a
    simp only [FunLike.coe_sub, Pi.sub_apply, BoundedContinuousFunction.const_apply]
    rw [integral_sub (BoundedContinuousFunction.integrable (μ : Measure X) f)
      (integrable_const a)]
    simp
  have hset_eq : {a : ℝ | f - BoundedContinuousFunction.const X a ∈ acceptSet u} =
      lowerBounds E := by
    ext a
    rw [hacc]
    simp only [mem_ofPred_eq, mem_lowerBounds, mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, E, hsub_int]
    exact forall₂_congr fun _ _ ↦ sub_nonneg
  have hsInf_eq : u f = sInf E := by
    rw [hu.eq_sSup_acceptSet f, hset_eq]
    refine le_antisymm ?_ ?_
    · obtain ⟨b, hb⟩ := hE_bdd
      exact csSup_le ⟨b, hb⟩ fun a ha ↦ le_csInf hE_ne ha
    · exact le_csSup hE_ne.bddAbove_lowerBounds fun y hy ↦ csInf_le hE_bdd hy
  refine ⟨hsInf_eq, ?_⟩
  rw [hsInf_eq]
  change sInf ((fun μ : ProbabilityMeasure X ↦ ∫ x, f x ∂μ) '' S₀) = _
  rw [sInf_image']

end WeakDualBcf

section CompactificationBaire

private lemma real_measure_le_integral_pow
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {M_set : Set Y} (hM_meas : MeasurableSet M_set)
    {ψ : C(Y, ℝ)} (hψ_01 : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1)
    (hM_eq : M_set = {y | ψ y = 1})
    (μ : ProbabilityMeasure Y) (k : ℕ) :
    (μ : Measure Y).real M_set ≤ ∫ y, (ψ ^ (k + 1)) y ∂μ := by
  let ind : Y → ℝ := M_set.indicator (fun _ ↦ (1 : ℝ))
  have h1 : (μ : Measure Y).real M_set = ∫ y, ind y ∂μ := by
    rw [integral_indicator_const (1 : ℝ) hM_meas]
    simp [Measure.real]
  rw [h1]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator hM_meas)
    ((ψ ^ (k + 1)).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    fun y ↦ ?_
  by_cases hy : y ∈ M_set
  · have hψ1 : ψ y = 1 := by
      rw [hM_eq] at hy
      exact hy
    have hpow1 : (ψ ^ (k + 1)) y = 1 := by
      change (ψ y) ^ (k + 1) = 1
      rw [hψ1, one_pow]
    simp [ind, hy, hpow1]
  · simp [ind, hy, pow_nonneg (hψ_01 y).1 _]

private lemma measure_lt_ofReal_iff_exists_integral_pow_lt
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {M_set : Set Y} (hM_meas : MeasurableSet M_set)
    {ψ : C(Y, ℝ)} (hψ_01 : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1)
    (hM_eq : M_set = {y | ψ y = 1})
    (μ : ProbabilityMeasure Y) {ε : ℝ} (hε : 0 < ε) :
    (μ : Measure Y) M_set < ENNReal.ofReal ε ↔
      ∃ k : ℕ, ∫ y, (ψ ^ (k + 1)) y ∂μ < ε := by
  rw [← ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hε.le]
  let ind : Y → ℝ := M_set.indicator (fun _ ↦ (1 : ℝ))
  have hind_real : ∫ y, ind y ∂μ = (μ : Measure Y).real M_set := by
    rw [integral_indicator_const (1 : ℝ) hM_meas]
    simp [Measure.real]
  have htend : Filter.Tendsto (fun k : ℕ ↦ ∫ y, (ψ ^ (k + 1)) y ∂μ) Filter.atTop
      (nhds ((μ : Measure Y).real M_set)) := by
    rw [← hind_real]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ (ψ ^ (k + 1)).continuous.aestronglyMeasurable) (integrable_const 1)
      (fun k ↦ ae_of_all _ fun y ↦ ?_) (ae_of_all _ fun y ↦ ?_)
    · change |(ψ y) ^ (k + 1)| ≤ 1
      rw [abs_of_nonneg (pow_nonneg (hψ_01 y).1 _)]
      exact pow_le_one₀ (hψ_01 y).1 (hψ_01 y).2
    · by_cases hy : y ∈ M_set
      · have hψ1 : ψ y = 1 := by
          rw [hM_eq] at hy
          exact hy
        have hconst : (fun k : ℕ ↦ (ψ ^ (k + 1)) y) = fun _ ↦ (1 : ℝ) := by
          ext k
          change (ψ y) ^ (k + 1) = 1
          rw [hψ1, one_pow]
        rw [hconst]
        simp [ind, hy]
      · have hne1 : ψ y ≠ 1 := fun h1 ↦ hy (hM_eq.symm ▸ h1)
        have hlim0 : Filter.Tendsto (fun k : ℕ ↦ (ψ ^ (k + 1)) y) Filter.atTop (nhds 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (hψ_01 y).1
            (lt_of_le_of_ne (hψ_01 y).2 hne1)).comp (tendsto_add_atTop_nat 1)
        simpa [ind, hy] using hlim0
  exact ⟨fun hreal ↦ (htend.eventually (gt_mem_nhds hreal)).exists,
    fun ⟨k, hk⟩ ↦ lt_of_le_of_lt (real_measure_le_integral_pow hM_meas hψ_01 hM_eq μ k) hk⟩

private lemma isOpen_compactification_slice
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (S : Set (ProbabilityMeasure Y))
    {M_set : Set Y} (hM_meas : MeasurableSet M_set)
    {ψ : C(Y, ℝ)} (hψ_01 : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1)
    (hM_eq : M_set = {y | ψ y = 1})
    {ε : ℝ} (hε : 0 < ε) :
    IsOpen {μ : S | (μ.1 : Measure Y) M_set < ENNReal.ofReal ε} := by
  have heq : {μ : S | (μ.1 : Measure Y) M_set < ENNReal.ofReal ε} =
      ⋃ k : ℕ, {μ : S | ∫ y, (ψ ^ (k + 1)) y ∂μ.1 < ε} := by
    ext μ
    simp only [mem_ofPred_eq, mem_iUnion]
    exact measure_lt_ofReal_iff_exists_integral_pow_lt hM_meas hψ_01 hM_eq μ.1 hε
  rw [heq]
  exact isOpen_iUnion fun k ↦ isOpen_gt' ε |>.preimage
    ((ProbabilityMeasure.continuous_integral_continuousMap (ψ ^ (k + 1))).comp
      continuous_subtype_val)

private lemma dense_compactification_slice
    {X Y : Type*}
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {ι : X → Y}
    {K_Y : Set C(Y, ℝ)}
    (hK_closed : IsClosed K_Y) (hK_conv : Convex ℝ K_Y) (hK_zero : (0 : C(Y, ℝ)) ∈ K_Y)
    (hK_smul : ∀ c : ℝ, 0 ≤ c → ∀ g ∈ K_Y, c • g ∈ K_Y)
    (hK_nonneg : ∀ g : C(Y, ℝ), 0 ≤ g → g ∈ K_Y)
    (hK_neg_one : (-1 : C(Y, ℝ)) ∉ K_Y)
    (hK_downward : ∀ (g : ℕ → C(Y, ℝ)) (g₀ : C(Y, ℝ)),
      (∀ m, g m ∈ K_Y) →
      (∀ m₁ m₂, m₁ ≤ m₂ → ∀ x, g m₂ (ι x) ≤ g m₁ (ι x)) →
      (∀ x, Filter.Tendsto (fun m ↦ g m (ι x)) Filter.atTop (nhds (g₀ (ι x)))) →
      g₀ ∈ K_Y)
    {M_set : Set Y} (hM_meas : MeasurableSet M_set)
    {ψ : C(Y, ℝ)} (hψ_01 : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1)
    (hM_eq : M_set = {y | ψ y = 1})
    (hψ_lt_one : ∀ x, ψ (ι x) < 1)
    {ε : ℝ} (hε : 0 < ε) :
    let S : Set (ProbabilityMeasure Y) := {μ | ∀ g ∈ K_Y, 0 ≤ ∫ y, g y ∂μ}
    Dense {μ : S | (μ.1 : Measure Y) M_set < ENNReal.ofReal ε} := by
  intro S
  obtain ⟨_, hS_closed, _, hK_bip⟩ :=
    cone_bipolar_probabilityMeasure hK_closed hK_conv hK_zero hK_smul hK_nonneg hK_neg_one
  let V : Set S := {μ : S | (μ.1 : Measure Y) M_set < ENNReal.ofReal ε}
  let W : Set S := closure V
  rw [dense_iff_closure_eq]
  change W = Set.univ
  by_contra hW_ne_univ
  have hnot_all : ¬ ∀ μ : S, μ ∈ W := fun hall ↦ hW_ne_univ (Set.eq_univ_of_forall hall)
  push Not at hnot_all
  obtain ⟨μ₀, hμ₀W⟩ := hnot_all
  let W' : Set (ProbabilityMeasure Y) := Subtype.val '' W
  have hW'_closed : IsClosed W' := hS_closed.isClosedMap_subtype_val W isClosed_closure
  have hμ₀W' : μ₀.1 ∉ W' := by
    rintro ⟨μ, hμW, heq⟩
    exact hμ₀W (Subtype.ext heq ▸ hμW)
  let V' : Set (ProbabilityMeasure Y) := Subtype.val '' V
  have hV'_conv : Convex ℝ (probToWeakDual '' V') := by
    rintro _ ⟨_, ⟨μ₁, hμ₁V, rfl⟩, rfl⟩ _ ⟨_, ⟨μ₂, hμ₂V, rfl⟩, rfl⟩ a b ha hb hab
    let ν := convexCombProbMeasure μ₁.1 μ₂.1 ha hb hab
    have hν_int : ∀ g : C(Y, ℝ), ∫ y, g y ∂ν = a * ∫ y, g y ∂μ₁.1 + b * ∫ y, g y ∂μ₂.1 := fun g ↦
      integral_convexCombProbMeasure μ₁.1 μ₂.1 ha hb hab
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    have hν_S : ν ∈ S := fun g hg ↦ by
      rw [hν_int]
      exact add_nonneg (mul_nonneg ha (μ₁.2 g hg)) (mul_nonneg hb (μ₂.2 g hg))
    have hν_lt : (ν : Measure Y) M_set < ENNReal.ofReal ε := by
      have h1r : (μ₁.1 : Measure Y).real M_set < ε :=
        (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 hμ₁V
      have h2r : (μ₂.1 : Measure Y).real M_set < ε :=
        (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 hμ₂V
      have hcomb : a * (μ₁.1 : Measure Y).real M_set + b * (μ₂.1 : Measure Y).real M_set < ε := by
        rcases ha.eq_or_lt with rfl | ha_pos
        · simp only [zero_mul, zero_add] at hab ⊢
          subst hab
          simpa using h2r
        · nlinarith
      have hν_real : (ν : Measure Y).real M_set =
          a * (μ₁.1 : Measure Y).real M_set + b * (μ₂.1 : Measure Y).real M_set := by
        change ((ENNReal.ofReal a • (μ₁.1 : Measure Y) +
          ENNReal.ofReal b • (μ₂.1 : Measure Y)) M_set).toReal = _
        simp only [add_apply, smul_apply, smul_eq_mul]
        rw [ENNReal.toReal_add
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
          ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha,
          ENNReal.toReal_ofReal hb]
        rfl
      rw [← ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hε.le]
      change (ν : Measure Y).real M_set < ε
      rw [hν_real]
      exact hcomb
    refine ⟨ν, ⟨⟨ν, hν_S⟩, hν_lt, rfl⟩, ContinuousLinearMap.ext fun g ↦ ?_⟩
    change ∫ y, g y ∂ν = a * ∫ y, g y ∂μ₁.1 + b * ∫ y, g y ∂μ₂.1
    exact hν_int g
  have hW'_eq : W' = closure V' := Set.Subset.antisymm
    (image_closure_subset_closure_image continuous_subtype_val)
    (hW'_closed.closure_subset_iff.2 (Set.image_mono subset_closure))
  have hW'_image : probToWeakDual '' W' = closure (probToWeakDual '' V') := Set.Subset.antisymm
    (hW'_eq ▸ image_closure_subset_closure_image continuous_probToWeakDual)
    ((hW'_closed.isCompact.image continuous_probToWeakDual).isClosed.closure_subset_iff.2
      (Set.image_mono (Set.image_mono subset_closure)))
  obtain ⟨g₀, hg₀_neg, hg₀_W'⟩ :=
    exists_continuousMap_sep_closed_convex_prob hW'_closed (hW'_image ▸ hV'_conv.closure) hμ₀W'
  have hg₀_norm_pos : 0 < ‖g₀‖ := by
    by_contra hle
    have h0 : ‖g₀‖ = 0 := le_antisymm (not_lt.1 hle) (norm_nonneg g₀)
    rw [norm_eq_zero.1 h0] at hg₀_neg
    simp at hg₀_neg
  let g : C(Y, ℝ) := (‖g₀‖⁻¹) • g₀
  have hg_norm : ‖g‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hg₀_norm_pos.le),
      inv_mul_cancel₀ hg₀_norm_pos.ne']
  have hg_neg : ∫ y, g y ∂μ₀.1 < 0 := by
    change ∫ y, ‖g₀‖⁻¹ * g₀ y ∂μ₀.1 < 0
    rw [integral_const_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.2 hg₀_norm_pos) hg₀_neg
  have hg_W : ∀ μ : S, μ ∈ W → 0 ≤ ∫ y, g y ∂μ.1 := fun μ hμW ↦ by
    change 0 ≤ ∫ y, ‖g₀‖⁻¹ * g₀ y ∂μ.1
    rw [integral_const_mul]
    exact mul_nonneg (inv_nonneg.2 hg₀_norm_pos.le) (hg₀_W' μ.1 ⟨μ, hμW, rfl⟩)
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / ε)
  have hkε : 1 ≤ (k : ℝ) * ε := (div_le_iff₀ hε).1 hk
  let g_seq : ℕ → C(Y, ℝ) := fun m ↦ g + (k : ℝ) • (ψ ^ (m + 1))
  have hg_seq_mem : ∀ m : ℕ, g_seq m ∈ K_Y := by
    intro m
    rw [hK_bip]
    intro μ hμS
    let μS : S := ⟨μ, hμS⟩
    have hg_int : Integrable g (μ : Measure Y) :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hψ_int : Integrable (ψ ^ (m + 1)) (μ : Measure Y) :=
      (ψ ^ (m + 1)).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hdecomp : ∫ y, g_seq m y ∂μ =
        ∫ y, g y ∂μ + (k : ℝ) * ∫ y, (ψ ^ (m + 1)) y ∂μ := by
      calc ∫ y, g_seq m y ∂μ
        _ = ∫ y, (g y + (k : ℝ) * (ψ ^ (m + 1)) y) ∂μ := rfl
        _ = ∫ y, g y ∂μ + ∫ y, (k : ℝ) * (ψ ^ (m + 1)) y ∂μ :=
            integral_add hg_int (hψ_int.const_mul (k : ℝ))
        _ = ∫ y, g y ∂μ + (k : ℝ) * ∫ y, (ψ ^ (m + 1)) y ∂μ := by
            rw [integral_const_mul]
    rw [hdecomp]
    by_cases hμW : μS ∈ W
    · exact add_nonneg (hg_W μS hμW) (mul_nonneg (Nat.cast_nonneg k) (integral_nonneg fun y ↦
        pow_nonneg (hψ_01 y).1 _))
    · have hge_real : ε ≤ (μ : Measure Y).real M_set :=
        (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1
          (not_lt.1 fun hV ↦ hμW (subset_closure hV))
      have hg_low : -1 ≤ ∫ y, g y ∂μ := by
        calc (-1 : ℝ) = ∫ _ : Y, (-1 : ℝ) ∂μ := by simp
          _ ≤ ∫ y, g y ∂μ := integral_mono (integrable_const (-1 : ℝ)) hg_int fun y ↦
              (abs_le.mp (by simpa [Real.norm_eq_abs] using (g.norm_coe_le_norm y).trans hg_norm)).1
      have hprod : 1 ≤ (k : ℝ) * ∫ y, (ψ ^ (m + 1)) y ∂μ := hkε.trans
        (mul_le_mul_of_nonneg_left (hge_real.trans
          (real_measure_le_integral_pow hM_meas hψ_01 hM_eq μ m)) (Nat.cast_nonneg k))
      linarith
  have hg_seq_anti : ∀ m₁ m₂, m₁ ≤ m₂ → ∀ x, g_seq m₂ (ι x) ≤ g_seq m₁ (ι x) := by
    intro m₁ m₂ hm x
    dsimp only [g_seq]
    change g (ι x) + (k : ℝ) * (ψ (ι x)) ^ (m₂ + 1) ≤ g (ι x) + (k : ℝ) * (ψ (ι x)) ^ (m₁ + 1)
    have hpow := pow_le_pow_of_le_one (hψ_01 (ι x)).1 (hψ_01 (ι x)).2 (Nat.add_le_add_right hm 1)
    linarith [mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg k)]
  have hg_seq_tend : ∀ x, Filter.Tendsto (fun m ↦ g_seq m (ι x)) Filter.atTop (nhds (g (ι x))) := by
    intro x
    have hpow_tend : Filter.Tendsto (fun m : ℕ ↦ (ψ (ι x)) ^ (m + 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (hψ_01 (ι x)).1 (hψ_lt_one x)).comp
        (tendsto_add_atTop_nat 1)
    simpa [g_seq] using tendsto_const_nhds.add (tendsto_const_nhds.mul hpow_tend)
  have hnonneg : 0 ≤ ∫ y, g y ∂μ₀.1 :=
    μ₀.2 g (hK_downward g_seq g hg_seq_mem hg_seq_anti hg_seq_tend)
  linarith

private lemma compactification_baire_zero_remainder
    {X Y : Type*}
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {ι : X → Y}
    {K_Y : Set C(Y, ℝ)}
    (hK_closed : IsClosed K_Y) (hK_conv : Convex ℝ K_Y) (hK_zero : (0 : C(Y, ℝ)) ∈ K_Y)
    (hK_smul : ∀ c : ℝ, 0 ≤ c → ∀ g ∈ K_Y, c • g ∈ K_Y)
    (hK_nonneg : ∀ g : C(Y, ℝ), 0 ≤ g → g ∈ K_Y)
    (hK_neg_one : (-1 : C(Y, ℝ)) ∉ K_Y)
    (hK_downward : ∀ (g : ℕ → C(Y, ℝ)) (g₀ : C(Y, ℝ)),
      (∀ m, g m ∈ K_Y) →
      (∀ m₁ m₂, m₁ ≤ m₂ → ∀ x, g m₂ (ι x) ≤ g m₁ (ι x)) →
      (∀ x, Filter.Tendsto (fun m ↦ g m (ι x)) Filter.atTop (nhds (g₀ (ι x)))) →
      g₀ ∈ K_Y)
    {M : ℕ → Set Y} (hM_union : (Set.range ι)ᶜ = ⋃ n, M n)
    (hM_meas : ∀ n, MeasurableSet (M n))
    {ψ : ℕ → C(Y, ℝ)} (hψ_01 : ∀ n y, 0 ≤ ψ n y ∧ ψ n y ≤ 1)
    (hM_eq : ∀ n, M n = {y | ψ n y = 1})
    (hψ_lt_one : ∀ n x, ψ n (ι x) < 1) :
    let S : Set (ProbabilityMeasure Y) := {μ | ∀ g ∈ K_Y, 0 ≤ ∫ y, g y ∂μ}
    ∃ G : Set S,
      G.Nonempty ∧
      (∀ μ ∈ G, (μ.1 : Measure Y) (Set.range ι)ᶜ = 0) ∧
      K_Y = {g : C(Y, ℝ) | ∀ μ ∈ G, 0 ≤ ∫ y, g y ∂μ.1} := by
  intro S
  obtain ⟨hS_ne, hS_closed, _, hK_bip⟩ :=
    cone_bipolar_probabilityMeasure hK_closed hK_conv hK_zero hK_smul hK_nonneg hK_neg_one
  have : R1Space (ProbabilityMeasure Y) := isInducing_probToWeakDual.r1Space
  have : CompactSpace (ProbabilityMeasure Y) := compactSpace_probabilityMeasure_of_compact
  have : R1Space S := Topology.IsInducing.subtypeVal.r1Space
  have : LocallyCompactSpace S := hS_closed.locallyCompactSpace
  have : BaireSpace S := BaireSpace.of_t2Space_locallyCompactSpace
  have : Nonempty S := hS_ne.to_subtype
  let U : ℕ → Set S := fun k ↦
    let p := Nat.unpair k
    {μ : S | (μ.1 : Measure Y) (M p.1) < ENNReal.ofReal (1 / ((p.2 : ℝ) + 1))}
  have hU_open : ∀ k : ℕ, IsOpen (U k) := fun k ↦ by
    let p := Nat.unpair k
    exact isOpen_compactification_slice S (hM_meas p.1) (hψ_01 p.1) (hM_eq p.1) (by positivity)
  have hU_dense : ∀ k : ℕ, Dense (U k) := fun k ↦ by
    let p := Nat.unpair k
    exact dense_compactification_slice hK_closed hK_conv hK_zero hK_smul hK_nonneg hK_neg_one
      hK_downward (hM_meas p.1) (hψ_01 p.1) (hM_eq p.1) (hψ_lt_one p.1) (by positivity)
  let G : Set S := ⋂ k : ℕ, U k
  have hG_dense : Dense G := dense_iInter_of_isOpen_nat hU_open hU_dense
  refine ⟨G, hG_dense.nonempty, ?_, ?_⟩
  · intro μ hμG
    rw [hM_union]
    refine measure_iUnion_null fun n ↦ ?_
    by_contra hne0
    have hpos : 0 < (μ.1 : Measure Y).real (M n) :=
      ENNReal.toReal_pos hne0 (measure_ne_top _ _)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (μ.1 : Measure Y).real (M n))
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hlt_real : 1 / ((N : ℝ) + 1) < (μ.1 : Measure Y).real (M n) := by
      rw [div_lt_iff₀ hN_pos]
      have h1 : 1 < (N : ℝ) * (μ.1 : Measure Y).real (M n) := (div_lt_iff₀ hpos).1 hN
      have h2 : (N : ℝ) * (μ.1 : Measure Y).real (M n) ≤
          ((N : ℝ) + 1) * (μ.1 : Measure Y).real (M n) :=
        mul_le_mul_of_nonneg_right (by linarith) hpos.le
      linarith
    have hmemU : μ ∈ U (Nat.pair n N) := Set.mem_iInter.1 hμG (Nat.pair n N)
    simp only [U, Nat.unpair_pair, mem_ofPred_eq] at hmemU
    have hlt_mem : (μ.1 : Measure Y).real (M n) < 1 / ((N : ℝ) + 1) :=
      (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 hmemU
    linarith
  · ext g
    simp only [mem_ofPred_eq]
    refine ⟨fun hg μ _ ↦ μ.2 g hg, fun hall ↦ ?_⟩
    rw [hK_bip]
    intro μ hμS
    have hcl : IsClosed {ν : S | 0 ≤ ∫ y, g y ∂ν.1} :=
      isClosed_le continuous_const
        ((ProbabilityMeasure.continuous_integral_continuousMap g).comp continuous_subtype_val)
    have huniv : ({ν : S | 0 ≤ ∫ y, g y ∂ν.1}) = Set.univ :=
      Set.eq_univ_of_univ_subset (hG_dense.closure_eq ▸ hcl.closure_subset_iff.2 hall)
    have hmem : (⟨μ, hμS⟩ : S) ∈ ({ν : S | 0 ≤ ∫ y, g y ∂ν.1}) := huniv.symm ▸ Set.mem_univ _
    exact hmem

end CompactificationBaire

section Section3StoneCech

/-- The weak$^*$ closed convex slice
`𝒮_β = {μ ∈ 𝒫(βX) | ∀ f ∈ acceptSet u, 0 ≤ ∫ y, stoneCechLinearIsometryEquiv X f y ∂μ}`
of Borel probability measures on `StoneCech X` (equipped with `borel (StoneCech X)`). -/
def stoneCechDualSlice {X : Type*} [TopologicalSpace X] (u : (X →ᵇ ℝ) → ℝ) :
    Set (@ProbabilityMeasure (StoneCech X) (borel (StoneCech X))) :=
  let : MeasurableSpace (StoneCech X) := borel (StoneCech X)
  {μ | ∀ f ∈ acceptSet u, 0 ≤ ∫ y, stoneCechLinearIsometryEquiv X f y ∂μ}

private lemma stoneCech_accept_cone_props
    {X : Type*} [TopologicalSpace X] {u : (X →ᵇ ℝ) → ℝ}
    (hu : IsCoherentMonetaryUtility u) (hfatou : HasFatouProperty u) :
    let K_β : Set C(StoneCech X, ℝ) := stoneCechLinearIsometryEquiv X '' acceptSet u
    IsClosed K_β ∧ Convex ℝ K_β ∧ (0 : C(StoneCech X, ℝ)) ∈ K_β ∧
      (∀ c : ℝ, 0 ≤ c → ∀ g ∈ K_β, c • g ∈ K_β) ∧
      (∀ g : C(StoneCech X, ℝ), 0 ≤ g → g ∈ K_β) ∧
      (-1 : C(StoneCech X, ℝ)) ∉ K_β ∧
      (∀ (g : ℕ → C(StoneCech X, ℝ)) (g₀ : C(StoneCech X, ℝ)),
        (∀ m, g m ∈ K_β) →
        (∀ m₁ m₂, m₁ ≤ m₂ → ∀ x, g m₂ (stoneCechUnit x) ≤ g m₁ (stoneCechUnit x)) →
        (∀ x, Filter.Tendsto (fun m ↦ g m (stoneCechUnit x)) Filter.atTop
          (nhds (g₀ (stoneCechUnit x)))) →
        g₀ ∈ K_β) := by
  let e := stoneCechLinearIsometryEquiv X
  refine ⟨e.isometry.isClosedEmbedding.isClosedMap _ hu.isClosed_acceptSet,
    hu.convex_acceptSet.linear_image e.toLinearMap,
    ⟨0, mem_acceptSet_iff.2 hu.nonneg_zero, map_zero e⟩,
    ?_, ?_, ?_, ?_⟩
  · rintro c hc _ ⟨f, hf, rfl⟩
    exact ⟨c • f, hu.smul_mem_acceptSet hc hf, map_smul e c f⟩
  · intro g hg
    refine ⟨e.symm g, hu.nonneg_of_nonneg _ fun x ↦ ?_, e.apply_symm_apply g⟩
    have h0 : (0 : ℝ) ≤ g (stoneCechUnit x) := hg (stoneCechUnit x)
    exact h0
  · rintro ⟨f, hf, heq⟩
    apply hu.neg_one_notMem_acceptSet
    have hconst : e (-BoundedContinuousFunction.const X 1) = (-1 : C(StoneCech X, ℝ)) := by
      rw [map_neg, stoneCechLinearIsometryEquiv_const]
      rfl
    have hfeq : f = -BoundedContinuousFunction.const X 1 := e.injective (heq.trans hconst.symm)
    rwa [← hfeq]
  · intro g g₀ hg_mem hg_anti hg_tend
    have hf_mem : ∀ m, e.symm (g m) ∈ acceptSet u := by
      intro m
      obtain ⟨f, hf, hfeq⟩ := hg_mem m
      have hsymm : e.symm (g m) = f := by rw [← hfeq, e.symm_apply_apply]
      rwa [hsymm]
    exact ⟨e.symm g₀,
      hfatou.mem_acceptSet_of_antitone_tendsto hf_mem
        (fun m₁ m₂ hm x ↦ hg_anti m₁ m₂ hm x) (fun x ↦ hg_tend x),
      e.apply_symm_apply g₀⟩

/-- **Lemma 1 (Section 3, openness)**: for every compact $G_\delta$ remainder piece
$M_n \subseteq \beta X \setminus X$ and $\varepsilon > 0$, the slice
`{μ : stoneCechDualSlice u | (μ.1 : Measure (StoneCech X)) (M n) < ENNReal.ofReal ε}` is open in
`stoneCechDualSlice u`. -/
theorem isOpen_coherent_slice_measure_lt
    {X : Type*} [TopologicalSpace X]
    {u : (X →ᵇ ℝ) → ℝ}
    {M : ℕ → Set (StoneCech X)} {φ : ℕ → (X →ᵇ ℝ)}
    (hM_meas : ∀ n, @MeasurableSet _ (borel (StoneCech X)) (M n))
    (hφ_01 : ∀ n y, 0 ≤ stoneCechExtendBcf (φ n) y ∧ stoneCechExtendBcf (φ n) y ≤ 1)
    (hM_eq : ∀ n, M n = {y | stoneCechExtendBcf (φ n) y = 1})
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    @IsOpen (stoneCechDualSlice u)
      (@instTopologicalSpaceSubtype
        (@ProbabilityMeasure (StoneCech X) (borel (StoneCech X))) _
        (@ProbabilityMeasure.instTopologicalSpace (StoneCech X)
          (borel (StoneCech X)) inferInstance
          (@OpensMeasurableSpace.mk (StoneCech X) inferInstance (borel (StoneCech X)) le_rfl)))
      {μ : stoneCechDualSlice u |
        (μ.1 : @Measure (StoneCech X) (borel (StoneCech X))) (M n) < ENNReal.ofReal ε} := by
  let : MeasurableSpace (StoneCech X) := borel (StoneCech X)
  have : BorelSpace (StoneCech X) := ⟨rfl⟩
  exact isOpen_compactification_slice (stoneCechDualSlice u) (hM_meas n) (hφ_01 n) (hM_eq n) hε

/-- **Lemma 1 (Section 3, density)**: for a Fatou coherent monetary utility function `u`, every
compact $G_\delta$ remainder piece $M_n \subseteq \beta X \setminus X$, and every $\varepsilon > 0$,
the slice `{μ : stoneCechDualSlice u | (μ.1 : Measure (StoneCech X)) (M n) < ENNReal.ofReal ε}`
is dense in `stoneCechDualSlice u`. -/
theorem dense_coherent_slice_measure_lt
    {X : Type*} [TopologicalSpace X]
    {u : (X →ᵇ ℝ) → ℝ}
    (hu : IsCoherentMonetaryUtility u) (hfatou : HasFatouProperty u)
    {M : ℕ → Set (StoneCech X)} {φ : ℕ → (X →ᵇ ℝ)}
    (hM_meas : ∀ n, @MeasurableSet _ (borel (StoneCech X)) (M n))
    (hφ_01 : ∀ n y, 0 ≤ stoneCechExtendBcf (φ n) y ∧ stoneCechExtendBcf (φ n) y ≤ 1)
    (hM_eq : ∀ n, M n = {y | stoneCechExtendBcf (φ n) y = 1})
    (hφ_lt_one : ∀ n x, φ n x < 1)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    @Dense (stoneCechDualSlice u)
      (@instTopologicalSpaceSubtype
        (@ProbabilityMeasure (StoneCech X) (borel (StoneCech X))) _
        (@ProbabilityMeasure.instTopologicalSpace (StoneCech X)
          (borel (StoneCech X)) inferInstance
          (@OpensMeasurableSpace.mk (StoneCech X) inferInstance (borel (StoneCech X)) le_rfl)))
      {μ : stoneCechDualSlice u |
        (μ.1 : @Measure (StoneCech X) (borel (StoneCech X))) (M n) < ENNReal.ofReal ε} := by
  let : MeasurableSpace (StoneCech X) := borel (StoneCech X)
  have : BorelSpace (StoneCech X) := ⟨rfl⟩
  let K_β : Set C(StoneCech X, ℝ) := stoneCechLinearIsometryEquiv X '' acceptSet u
  have hS_eq : stoneCechDualSlice u =
      {μ : ProbabilityMeasure (StoneCech X) | ∀ g ∈ K_β, 0 ≤ ∫ y, g y ∂μ} := by
    ext μ
    simp [stoneCechDualSlice, K_β]
  rw [hS_eq]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := stoneCech_accept_cone_props hu hfatou
  exact dense_compactification_slice (ι := (stoneCechUnit : X → StoneCech X))
    h1 h2 h3 h4 h5 h6 h7 (hM_meas n) (hφ_01 n) (hM_eq n)
    (fun x ↦ by rw [stoneCechExtendBcf_stoneCechUnit]; exact hφ_lt_one n x) hε

/-- **Theorem 1 (Section 3 proof via Stone–Čech compactification and Baire category)**:
for every Fatou coherent monetary utility function $u : C_b(X) \to \mathbb{R}$ on a Polish space
$X$, there exists a nonempty weak$^*$ closed subset $\mathcal{S}_0$ of Borel probability measures
on $X$ whose weak$^*$ image in `WeakDual ℝ (X →ᵇ ℝ)` is convex and satisfies
$\mathcal{A} = \{f \in C_b(X) \mid \forall \mu \in \mathcal{S}_0,\, \int_X f\,d\mu \ge 0\}$ and
$u(f) = \inf_{\mu \in \mathcal{S}_0} \int_X f\,d\mu$. -/
theorem coherent_representation_theorem
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {u : (X →ᵇ ℝ) → ℝ}
    (hu : IsCoherentMonetaryUtility u) (hfatou : HasFatouProperty u) :
    ∃ S₀ : Set (ProbabilityMeasure X),
      S₀.Nonempty ∧
      IsClosed S₀ ∧
      Convex ℝ (probToWeakDualBcf '' S₀) ∧
      acceptSet u = {f : X →ᵇ ℝ | ∀ μ ∈ S₀, 0 ≤ ∫ x, f x ∂μ} ∧
      (∀ f : X →ᵇ ℝ, u f = sInf ((fun μ : ProbabilityMeasure X ↦ ∫ x, f x ∂μ) '' S₀)) ∧
      (∀ f : X →ᵇ ℝ, u f = ⨅ μ : S₀, ∫ x, f x ∂μ.1) := by
  let : MeasurableSpace (StoneCech X) := borel (StoneCech X)
  have : BorelSpace (StoneCech X) := ⟨rfl⟩
  obtain ⟨M, φ, hM_union, _, hM_meas, hφ_01, hM_eq, hφ_lt_one⟩ :=
    exists_peak_function_stoneCech (X := X)
  let e := stoneCechLinearIsometryEquiv X
  let K_β : Set C(StoneCech X, ℝ) := e '' acceptSet u
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := stoneCech_accept_cone_props hu hfatou
  obtain ⟨G, hG_ne, hG_zero, hK_bip⟩ :=
    compactification_baire_zero_remainder (ι := (stoneCechUnit : X → StoneCech X))
      (K_Y := K_β) h1 h2 h3 h4 h5 h6 h7 hM_union hM_meas hφ_01 hM_eq
      (fun n x ↦ by rw [stoneCechExtendBcf_stoneCechUnit]; exact hφ_lt_one n x)
  have hunit_emb : Topology.IsEmbedding (stoneCechUnit : X → StoneCech X) :=
    Topology.IsEmbedding.of_comp continuous_stoneCechUnit continuous_stoneCechToCompactification
      (by
        have hcomp : stoneCechToCompactification ∘ (stoneCechUnit : X → StoneCech X) =
            polishCompactEmbed :=
          funext stoneCechToCompactification_stoneCechUnit
        rw [hcomp]
        exact isDenseEmbedding_polishCompactEmbed.isEmbedding)
  let S₀ : Set (ProbabilityMeasure X) :=
    {ν : ProbabilityMeasure X | ∀ f ∈ acceptSet u, 0 ≤ ∫ x, f x ∂ν}
  have hpull_mem : ∀ μ (hμG : μ ∈ G),
      pullbackProbabilityMeasure hunit_emb hM_union hM_meas μ.1 (hG_zero μ hμG) ∈ S₀ := by
    intro μ hμG f hf
    rw [integral_pullbackProbabilityMeasure hunit_emb hM_union hM_meas μ.1
      (hG_zero μ hμG) f (e f) (fun x ↦ stoneCechLinearIsometryEquiv_apply_stoneCechUnit X f x)]
    exact μ.2 (e f) ⟨f, hf, rfl⟩
  obtain ⟨μ₀, hμ₀G⟩ := hG_ne
  have hS₀_ne : S₀.Nonempty := ⟨_, hpull_mem μ₀ hμ₀G⟩
  have hacc : acceptSet u = {f : X →ᵇ ℝ | ∀ ν ∈ S₀, 0 ≤ ∫ x, f x ∂ν} := by
    ext f
    simp only [mem_ofPred_eq]
    refine ⟨fun hf ν hν ↦ hν f hf, fun hall ↦ ?_⟩
    have hef_mem : e f ∈ K_β := by
      rw [hK_bip]
      intro μ hμG
      have hν_int := integral_pullbackProbabilityMeasure hunit_emb hM_union hM_meas
        μ.1 (hG_zero μ hμG) f (e f)
        (fun x ↦ stoneCechLinearIsometryEquiv_apply_stoneCechUnit X f x)
      rw [← hν_int]
      exact hall _ (hpull_mem μ hμG)
    obtain ⟨f', hf', hfeq⟩ := hef_mem
    rwa [← e.injective hfeq]
  refine ⟨S₀, hS₀_ne, isClosed_acceptDual u, convex_image_probToWeakDualBcf_acceptDual u, hacc,
    fun f ↦ (eq_sInf_of_acceptSet_eq_forall_integral hu.toIsConcaveMonetaryUtility hS₀_ne hacc f).1,
    fun f ↦ (eq_sInf_of_acceptSet_eq_forall_integral hu.toIsConcaveMonetaryUtility hS₀_ne hacc f).2⟩

end Section3StoneCech

section Section4Compactification

/-- **Theorem 1 (Section 4 alternative proof via metrizable compactification and infimal
convolution)**: using the metrizable compactification `K = PolishCompactification X`, Baire
category on the dual slice of uniformly continuous acceptable functions $\mathcal{A}_u$, and
pointwise downward infimal-convolution approximation from `C(K, ℝ)`, obtain the same dual
representation of a Fatou coherent monetary utility function $u : C_b(X) \to \mathbb{R}$. -/
theorem coherent_representation_via_compactification
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {u : (X →ᵇ ℝ) → ℝ}
    (hu : IsCoherentMonetaryUtility u) (hfatou : HasFatouProperty u) :
    ∃ S₀ : Set (ProbabilityMeasure X),
      S₀.Nonempty ∧
      IsClosed S₀ ∧
      Convex ℝ (probToWeakDualBcf '' S₀) ∧
      acceptSet u = {f : X →ᵇ ℝ | ∀ μ ∈ S₀, 0 ≤ ∫ x, f x ∂μ} ∧
      (∀ f : X →ᵇ ℝ, u f = sInf ((fun μ : ProbabilityMeasure X ↦ ∫ x, f x ∂μ) '' S₀)) ∧
      (∀ f : X →ᵇ ℝ, u f = ⨅ μ : S₀, ∫ x, f x ∂μ.1) := by
  classical
  let := TopologicalSpace.metrizableSpaceMetric (PolishCompactification X)
  let : MeasurableSpace (PolishCompactification X) := borel (PolishCompactification X)
  have : BorelSpace (PolishCompactification X) := ⟨rfl⟩
  let ι : X → PolishCompactification X := polishCompactEmbed
  let ιC : C(X, PolishCompactification X) := ⟨ι, isDenseEmbedding_polishCompactEmbed.continuous⟩
  let restrictK : C(PolishCompactification X, ℝ) →ₗ[ℝ] (X →ᵇ ℝ) :=
    { toFun h := (BoundedContinuousFunction.mkOfCompact h).compContinuous ιC
      map_add' h₁ h₂ := by
        ext x
        rfl
      map_smul' c h := by
        ext x
        rfl }
  have hrestrictK_cont : Continuous restrictK := by
    refine ContinuousLinearMap.continuous
      (LinearMap.mkContinuous restrictK 1 fun h ↦ ?_)
    rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg h)]
    intro x
    exact h.norm_coe_le_norm (ι x)
  let A_u : Set C(PolishCompactification X, ℝ) := {h | restrictK h ∈ acceptSet u}
  obtain ⟨L, hL_union, hL⟩ := exists_compact_isGδ_union_compl_polishCompactEmbed (X := X)
  have hexψ : ∀ n, ∃ ψ : C(PolishCompactification X, ℝ),
      (∀ k, 0 ≤ ψ k ∧ ψ k ≤ 1) ∧ L n = {k | ψ k = 1} :=
    fun n ↦ exists_peak_function_compactification (hL n).1.isClosed
  let ψ : ℕ → C(PolishCompactification X, ℝ) := fun n ↦ Classical.choose (hexψ n)
  have hψ_01 : ∀ n k, 0 ≤ ψ n k ∧ ψ n k ≤ 1 := fun n ↦ (Classical.choose_spec (hexψ n)).1
  have hL_eq : ∀ n, L n = {k | ψ n k = 1} := fun n ↦ (Classical.choose_spec (hexψ n)).2
  have hψ_lt_one : ∀ n x, ψ n (ι x) < 1 := by
    intro n x
    have hnotL : ι x ∉ L n := by
      intro hmem
      have hmemU : ι x ∈ ⋃ m, L m := Set.mem_iUnion.2 ⟨n, hmem⟩
      rw [← hL_union] at hmemU
      exact hmemU ⟨x, rfl⟩
    exact lt_of_le_of_ne (hψ_01 n (ι x)).2 fun heq ↦ hnotL (hL_eq n ▸ heq)
  obtain ⟨G, hG_ne, hG_zero, hA_u_bip⟩ :=
    compactification_baire_zero_remainder (ι := ι) (K_Y := A_u)
      (hu.isClosed_acceptSet.preimage hrestrictK_cont)
      (hu.convex_acceptSet.linear_preimage restrictK)
      (by
        change restrictK 0 ∈ acceptSet u
        have h0 : restrictK 0 = 0 := map_zero restrictK
        rw [h0]
        exact mem_acceptSet_iff.2 hu.nonneg_zero)
      (fun c hc h hh ↦ by
        change restrictK (c • h) ∈ acceptSet u
        rw [map_smul]
        exact hu.smul_mem_acceptSet hc hh)
      (fun h hh ↦ hu.nonneg_of_nonneg (restrictK h) fun x ↦ hh (ι x))
      (fun hneg1 ↦ by
        apply hu.neg_one_notMem_acceptSet
        have hconst : restrictK (-1 : C(PolishCompactification X, ℝ)) =
            -BoundedContinuousFunction.const X 1 := by
          ext x
          rfl
        rw [← hconst]
        exact hneg1)
      (fun g g₀ hg_mem hg_anti hg_tend ↦
        hfatou.mem_acceptSet_of_antitone_tendsto hg_mem
          (fun m₁ m₂ hm x ↦ hg_anti m₁ m₂ hm x) (fun x ↦ hg_tend x))
      hL_union (fun n ↦ (hL n).1.measurableSet) hψ_01 hL_eq hψ_lt_one
  let S₀ : Set (ProbabilityMeasure X) :=
    {ν : ProbabilityMeasure X | ∀ f ∈ acceptSet u, 0 ≤ ∫ x, f x ∂ν}
  have hpull_mem : ∀ μ (hμG : μ ∈ G),
      pullbackProbabilityMeasure isDenseEmbedding_polishCompactEmbed.isEmbedding hL_union
        (fun n ↦ (hL n).1.measurableSet) μ.1 (hG_zero μ hμG) ∈ S₀ := by
    intro μ hμG f hf
    let ν := pullbackProbabilityMeasure isDenseEmbedding_polishCompactEmbed.isEmbedding hL_union
      (fun n ↦ (hL n).1.measurableSet) μ.1 (hG_zero μ hμG)
    obtain ⟨_, h, _, _, _, hant, hge, htend⟩ :=
      exists_monotone_and_antitone_continuous_tendsto
        isDenseEmbedding_polishCompactEmbed.isEmbedding.isInducing f
    have hh_nonneg : ∀ n : ℕ, 0 ≤ ∫ x, restrictK (h n) x ∂ν := fun n ↦ by
      rw [integral_pullbackProbabilityMeasure isDenseEmbedding_polishCompactEmbed.isEmbedding
        hL_union (fun n ↦ (hL n).1.measurableSet) μ.1 (hG_zero μ hμG)
        (restrictK (h n)) (h n) (fun _ ↦ rfl)]
      exact μ.2 (h n) (hu.toIsConcaveMonetaryUtility.mem_acceptSet_of_le hf fun x ↦ hge n x)
    let B : ℝ := max ‖restrictK (h 0)‖ ‖f‖
    have hint_tend : Filter.Tendsto (fun n : ℕ ↦ ∫ x, restrictK (h n) x ∂ν) Filter.atTop
        (nhds (∫ x, f x ∂ν)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ B)
        (fun n ↦ (BoundedContinuousFunction.integrable (ν : Measure X)
          (restrictK (h n))).aestronglyMeasurable)
        (integrable_const B)
        (fun n ↦ ae_of_all _ fun x ↦ ?_)
        (ae_of_all _ fun x ↦ htend x)
      have hlow : -B ≤ restrictK (h n) x := by
        have h1 : -‖f‖ ≤ f x := f.neg_norm_le_apply x
        have h2 : f x ≤ restrictK (h n) x := hge n x
        have h3 : ‖f‖ ≤ B := le_max_right _ _
        linarith
      have hhigh : restrictK (h n) x ≤ B := by
        have h1 : restrictK (h n) x ≤ restrictK (h 0) x := hant (Nat.zero_le n) (ι x)
        have h2 : restrictK (h 0) x ≤ ‖restrictK (h 0)‖ := (restrictK (h 0)).apply_le_norm x
        have h3 : ‖restrictK (h 0)‖ ≤ B := le_max_left _ _
        linarith
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨hlow, hhigh⟩
    exact ge_of_tendsto' hint_tend hh_nonneg
  obtain ⟨μ₀, hμ₀G⟩ := hG_ne
  have hS₀_ne : S₀.Nonempty := ⟨_, hpull_mem μ₀ hμ₀G⟩
  have hacc : acceptSet u = {f : X →ᵇ ℝ | ∀ ν ∈ S₀, 0 ≤ ∫ x, f x ∂ν} := by
    ext f
    simp only [mem_ofPred_eq]
    refine ⟨fun hf ν hν ↦ hν f hf, fun hall ↦ ?_⟩
    obtain ⟨_, h, _, _, _, hant, hge, htend⟩ :=
      exists_monotone_and_antitone_continuous_tendsto
        isDenseEmbedding_polishCompactEmbed.isEmbedding.isInducing f
    have hh_mem : ∀ n : ℕ, restrictK (h n) ∈ acceptSet u := by
      intro n
      change h n ∈ A_u
      rw [hA_u_bip]
      intro μ hμG
      let ν := pullbackProbabilityMeasure isDenseEmbedding_polishCompactEmbed.isEmbedding hL_union
        (fun n ↦ (hL n).1.measurableSet) μ.1 (hG_zero μ hμG)
      rw [← integral_pullbackProbabilityMeasure isDenseEmbedding_polishCompactEmbed.isEmbedding
        hL_union (fun n ↦ (hL n).1.measurableSet) μ.1 (hG_zero μ hμG)
        (restrictK (h n)) (h n) (fun _ ↦ rfl)]
      exact le_trans (hall ν (hpull_mem μ hμG))
        (integral_mono (BoundedContinuousFunction.integrable (ν : Measure X) f)
          (BoundedContinuousFunction.integrable (ν : Measure X) (restrictK (h n)))
          (fun x ↦ hge n x))
    exact hfatou.mem_acceptSet_of_antitone_tendsto hh_mem
      (fun m₁ m₂ hm x ↦ hant hm (ι x)) htend
  refine ⟨S₀, hS₀_ne, isClosed_acceptDual u, convex_image_probToWeakDualBcf_acceptDual u, hacc,
    fun f ↦ (eq_sInf_of_acceptSet_eq_forall_integral hu.toIsConcaveMonetaryUtility hS₀_ne hacc f).1,
    fun f ↦ (eq_sInf_of_acceptSet_eq_forall_integral hu.toIsConcaveMonetaryUtility hS₀_ne hacc f).2⟩

end Section4Compactification

end Papers.arxiv_2209_08137
