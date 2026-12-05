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

public import Papers.arxiv_2209_08137.Basic
public import Papers.arxiv_2209_08137.DualityCompact
public import Papers.arxiv_2209_08137.Topology

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Topology.MetricSpace.Polish.GDelta

/-!
# Representation of Concave Monetary Utility Functions on $C_b(X)$

This module formalizes Section 5 (Theorem 3) and the full Fatou `limsup` corollary of Remark 1
from Freddy Delbaen's *"Monetary Utility Functions on $C_b(X)$ Spaces"* (`arXiv:2209.08137`). All
results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_08137.conjugatePenaltyCb`: the Fenchel conjugate penalty function
  `c : ProbabilityMeasure X → ℝ≥0∞` associated with a utility functional `u : (X →ᵇ ℝ) → ℝ`.
- `Papers.arxiv_2209_08137.conjugatePenaltyCb_eq_iSup` and
  `Papers.arxiv_2209_08137.lowerSemicontinuous_conjugatePenaltyCb`: the dual variational formula
  `c(μ) = sup_{f ∈ C_b(X)} (u(f) - ∫ f dμ)` and weak$^*$ lower semicontinuity of `c`.
- `Papers.arxiv_2209_08137.exists_prob_finite_conjugatePenaltyCb`: existence of a Borel
  probability measure on a Polish space `X` with finite conjugate penalty.
- `Papers.arxiv_2209_08137.fenchel_moreau_concave_monetary_polish`: Fenchel–Moreau variational
  representation `u(f) = inf_{μ ∈ 𝒫(X)} (∫ f dμ + c(μ))` for Fatou concave monetary utility
  functions on `X →ᵇ ℝ` over a Polish space `X`.
- `Papers.arxiv_2209_08137.limsup_apply_le_of_tendsto_of_bdd_of_fatou`: upper semicontinuity
  `limsup u(f_n) ≤ u(f)` along uniformly bounded pointwise convergent sequences in `X →ᵇ ℝ`.

## Source correspondence

- Section 5 (`main.tex`, lines 298–302):
  `conjugatePenaltyCb`, `conjugatePenaltyCb_eq_iSup`, `lowerSemicontinuous_conjugatePenaltyCb`.
- Section 5, Theorem 3 (`main.tex`, lines 308–338):
  `exists_prob_finite_conjugatePenaltyCb` and `fenchel_moreau_concave_monetary_polish`.
- Section 1, Remark 1 (`main.tex`, lines 175–176):
  `limsup_apply_le_of_tendsto_of_bdd_of_fatou`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2209_08137

section ConjugatePenaltyCb

/-- The Fenchel conjugate penalty function `c : ProbabilityMeasure X → ℝ≥0∞` associated with a
functional `u : (X →ᵇ ℝ) → ℝ`, defined as
`c(μ) = sup { ∫ (-f) dμ | f ∈ acceptSet u }`. -/
noncomputable def conjugatePenaltyCb {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (u : (X →ᵇ ℝ) → ℝ) (μ : ProbabilityMeasure X) : ℝ≥0∞ :=
  ⨆ f ∈ acceptSet u, ENNReal.ofReal (∫ x, (-f x) ∂μ)

/-- For a concave monetary utility function `u` on `X →ᵇ ℝ`, the conjugate penalty satisfies
`conjugatePenaltyCb u μ = sup_{f : X →ᵇ ℝ} (u f - ∫ f dμ)`. -/
theorem conjugatePenaltyCb_eq_iSup {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {u : (X →ᵇ ℝ) → ℝ} (hu : IsConcaveMonetaryUtility u)
    (μ : ProbabilityMeasure X) :
    conjugatePenaltyCb u μ = ⨆ f : X →ᵇ ℝ, ENNReal.ofReal (u f - ∫ x, f x ∂μ) := by
  apply le_antisymm
  · refine iSup₂_le fun f hf ↦ le_iSup_of_le f (ENNReal.ofReal_le_ofReal ?_)
    have hint : ∫ x, (-f x) ∂μ = -∫ x, f x ∂μ := integral_neg (fun x ↦ f x)
    linarith [show 0 ≤ u f from hf]
  · refine iSup_le fun g ↦ ?_
    let f : X →ᵇ ℝ := g + BoundedContinuousFunction.const X (-u g)
    have hf_acc : f ∈ acceptSet u := by
      simp [f, hu.translate]
    refine le_iSup₂_of_le f hf_acc (ENNReal.ofReal_le_ofReal ?_)
    have hg_int : Integrable (-g) (μ : Measure X) :=
      Integrable.of_bound (-g).continuous.aestronglyMeasurable ‖-g‖
        (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using (-g).norm_coe_le_norm x)
    have hint : ∫ x, (-f x) ∂μ = u g - ∫ x, g x ∂μ := by
      have hfun : (fun x ↦ -f x) = (fun x ↦ (-g) x + u g) := by
        ext x
        simp [f]
        ring
      rw [hfun, integral_add hg_int (integrable_const (u g))]
      simp [integral_neg, sub_eq_neg_add]
    exact hint.ge

/-- The conjugate penalty `conjugatePenaltyCb u` is weak$^*$ lower semicontinuous on
`ProbabilityMeasure X`. -/
theorem lowerSemicontinuous_conjugatePenaltyCb {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {u : (X →ᵇ ℝ) → ℝ}
    (hu : IsConcaveMonetaryUtility u) :
    LowerSemicontinuous (conjugatePenaltyCb u) := by
  have heq : conjugatePenaltyCb u =
      fun μ : ProbabilityMeasure X ↦ ⨆ f : X →ᵇ ℝ, ENNReal.ofReal (u f - ∫ x, f x ∂μ) :=
    funext (conjugatePenaltyCb_eq_iSup hu)
  rw [heq]
  refine lowerSemicontinuous_iSup fun f ↦ ?_
  exact (ENNReal.continuous_ofReal.comp
    (continuous_const.sub
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f))).lowerSemicontinuous

end ConjugatePenaltyCb

section Section5Helpers

/-- Restriction of a continuous function on `PolishCompactification X` to `X →ᵇ ℝ` along
`polishCompactEmbed`. -/
private noncomputable def restrictToCb {X : Type*} [TopologicalSpace X] [PolishSpace X]
    (h : C(PolishCompactification X, ℝ)) : X →ᵇ ℝ :=
  (BoundedContinuousFunction.mkOfCompact h).compContinuous
    ⟨polishCompactEmbed, isDenseEmbedding_polishCompactEmbed.continuous⟩

@[simp]
private theorem restrictToCb_apply {X : Type*} [TopologicalSpace X] [PolishSpace X]
    (h : C(PolishCompactification X, ℝ)) (x : X) :
    restrictToCb h x = h (polishCompactEmbed x) :=
  rfl

private theorem restrictToCb_add {X : Type*} [TopologicalSpace X] [PolishSpace X]
    (h₁ h₂ : C(PolishCompactification X, ℝ)) :
    restrictToCb (h₁ + h₂) = restrictToCb h₁ + restrictToCb h₂ := by
  ext x
  rfl

private theorem restrictToCb_smul {X : Type*} [TopologicalSpace X] [PolishSpace X]
    (c : ℝ) (h : C(PolishCompactification X, ℝ)) :
    restrictToCb (c • h) = c • restrictToCb h := by
  ext x
  rfl

private theorem restrictToCb_const {X : Type*} [TopologicalSpace X] [PolishSpace X] (a : ℝ) :
    restrictToCb (ContinuousMap.const (PolishCompactification X) a) =
      BoundedContinuousFunction.const X a := by
  ext x
  rfl

/-- Pullback of a functional `u : (X →ᵇ ℝ) → ℝ` to `C(PolishCompactification X, ℝ)`. -/
private noncomputable def compactifyUtility {X : Type*} [TopologicalSpace X] [PolishSpace X]
    (u : (X →ᵇ ℝ) → ℝ) (h : C(PolishCompactification X, ℝ)) : ℝ :=
  u (restrictToCb h)

private theorem compactifyUtility_concave {X : Type*} [TopologicalSpace X] [PolishSpace X]
    {u : (X →ᵇ ℝ) → ℝ} (hu : IsConcaveMonetaryUtility u) :
    ConcaveOn ℝ Set.univ (compactifyUtility u) := by
  refine ⟨convex_univ, fun h₁ _ h₂ _ a b ha hb hab ↦ ?_⟩
  simpa [compactifyUtility, restrictToCb_add, restrictToCb_smul] using
    hu.concave.2 (Set.mem_univ (restrictToCb h₁)) (Set.mem_univ (restrictToCb h₂)) ha hb hab

private theorem compactifyUtility_nonneg {X : Type*} [TopologicalSpace X] [PolishSpace X]
    {u : (X →ᵇ ℝ) → ℝ} (hu : IsConcaveMonetaryUtility u)
    (h : C(PolishCompactification X, ℝ)) (hh : 0 ≤ h) :
    0 ≤ compactifyUtility u h :=
  hu.nonneg_of_nonneg (restrictToCb h) fun x ↦ hh (polishCompactEmbed x)

private theorem compactifyUtility_translate {X : Type*} [TopologicalSpace X] [PolishSpace X]
    {u : (X →ᵇ ℝ) → ℝ} (hu : IsConcaveMonetaryUtility u)
    (h : C(PolishCompactification X, ℝ)) (a : ℝ) :
    compactifyUtility u (h + ContinuousMap.const (PolishCompactification X) a) =
      compactifyUtility u h + a := by
  simpa [compactifyUtility, restrictToCb_add, restrictToCb_const] using
    hu.translate (restrictToCb h) a

private theorem compactifyUtility_mono {X : Type*} [TopologicalSpace X] [PolishSpace X]
    {u : (X →ᵇ ℝ) → ℝ} (hu : IsConcaveMonetaryUtility u)
    {h₁ h₂ : C(PolishCompactification X, ℝ)} (h12 : h₁ ≤ h₂) :
    compactifyUtility u h₁ ≤ compactifyUtility u h₂ :=
  hu.monotone fun x ↦ h12 (polishCompactEmbed x)

/-- Any closed set in `ProbabilityMeasure Y × ℝ` has closed image in `WeakDual ℝ C(Y, ℝ) × ℝ`. -/
private theorem isClosed_image_weakDualProd {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] {W : Set (ProbabilityMeasure Y × ℝ)}
    (hW : IsClosed W) :
    IsClosed ((fun p : ProbabilityMeasure Y × ℝ ↦ (probToWeakDual p.1, p.2)) '' W) := by
  let Φ : ProbabilityMeasure Y × ℝ → WeakDual ℝ C(Y, ℝ) × ℝ :=
    fun p ↦ (probToWeakDual p.1, p.2)
  have hind : Topology.IsInducing Φ :=
    isInducing_probToWeakDual.prodMap Topology.IsInducing.id
  have hrange : IsClosed (Set.range Φ) := by
    have h1 : Set.range Φ = (probToWeakDual '' Set.univ) ×ˢ Set.univ := by
      ext ⟨L, t⟩
      simp [Φ]
    rw [h1]
    exact (isCompact_univ.image continuous_probToWeakDual).isClosed.prod isClosed_univ
  have heq : Φ '' W = Set.range Φ ∩ closure (Φ '' W) := by
    ext y
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_range]
    constructor
    · rintro ⟨p, hpW, rfl⟩
      exact ⟨⟨p, rfl⟩, subset_closure ⟨p, hpW, rfl⟩⟩
    · rintro ⟨⟨p, rfl⟩, hy_cl⟩
      have hp_cl : p ∈ closure W := by
        rwa [hind.closure_eq_preimage_closure_image]
      exact ⟨p, hW.closure_eq ▸ hp_cl, rfl⟩
  rw [heq]
  exact hrange.inter isClosed_closure

/-- For a closed peak set `F = {k | ψ k = 1}` (`0 ≤ ψ ≤ 1`) in a compact space `Y`,
`μ F < ENNReal.ofReal ε` holds iff `∫ ψ^(N+1) dμ < ε` for some `N : ℕ`. -/
private theorem measure_peakSet_lt_ofReal_iff {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {F : Set Y} (hF : IsClosed F)
    {ψ : C(Y, ℝ)} (hψ01 : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1) (hψF : F = {y | ψ y = 1})
    (μ : ProbabilityMeasure Y) (ε : ℝ) :
    (μ : Measure Y) F < ENNReal.ofReal ε ↔ ∃ N : ℕ, ∫ y, (ψ ^ (N + 1)) y ∂μ < ε := by
  have hind_le : ∀ N : ℕ, F.indicator (fun _ ↦ (1 : ℝ)) ≤ fun y ↦ (ψ ^ (N + 1)) y := by
    intro N y
    by_cases hy : y ∈ F
    · have h1 : ψ y = 1 := by simpa [hψF] using hy
      simp [hy, h1]
    · simp only [hy, not_false_eq_true, Set.indicator_of_notMem, ContinuousMap.pow_apply]
      exact pow_nonneg (hψ01 y).1 (N + 1)
  have hint_ind : ∫ y, F.indicator (fun _ ↦ (1 : ℝ)) y ∂μ = ((μ : Measure Y) F).toReal := by
    rw [integral_indicator_const (1 : ℝ) hF.measurableSet, smul_eq_mul, mul_one]
    rfl
  have hle_int : ∀ N : ℕ, ((μ : Measure Y) F).toReal ≤ ∫ y, (ψ ^ (N + 1)) y ∂μ := by
    intro N
    rw [← hint_ind]
    refine integral_mono (Integrable.indicator (integrable_const (1 : ℝ)) hF.measurableSet)
      ((ψ ^ (N + 1)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (hind_le N)
  have htend_pt : ∀ y : Y,
      Filter.Tendsto (fun N : ℕ ↦ (ψ ^ (N + 1)) y) Filter.atTop
        (nhds (F.indicator (fun _ ↦ (1 : ℝ)) y)) := by
    intro y
    by_cases hy : y ∈ F
    · have h1 : ψ y = 1 := by simpa [hψF] using hy
      simp [hy, h1]
    · have hne1 : ψ y ≠ 1 := by
        intro h1
        apply hy
        rw [hψF]
        exact h1
      have hlt1 : ψ y < 1 := lt_of_le_of_ne (hψ01 y).2 hne1
      simp only [hy, not_false_eq_true, Set.indicator_of_notMem, ContinuousMap.pow_apply]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (hψ01 y).1 hlt1).comp
        (tendsto_add_atTop_nat 1)
  have htend_int : Filter.Tendsto (fun N : ℕ ↦ ∫ y, (ψ ^ (N + 1)) y ∂μ) Filter.atTop
      (nhds (((μ : Measure Y) F).toReal)) := by
    rw [← hint_ind]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ (ψ ^ (N + 1)).continuous.aestronglyMeasurable) (integrable_const (1 : ℝ))
      (fun N ↦ Filter.Eventually.of_forall fun y ↦ ?_)
      (Filter.Eventually.of_forall htend_pt)
    simp only [ContinuousMap.pow_apply, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hψ01 y).1 _)]
    exact pow_le_one₀ (hψ01 y).1 (hψ01 y).2
  have hfin : (μ : Measure Y) F ≠ ⊤ := measure_ne_top (μ : Measure Y) F
  constructor
  · intro hlt
    have hlt_real : ((μ : Measure Y) F).toReal < ε := ENNReal.toReal_lt_of_lt_ofReal hlt
    obtain ⟨N, hN⟩ := (htend_int.eventually (gt_mem_nhds hlt_real)).exists
    exact ⟨N, hN⟩
  · rintro ⟨N, hN⟩
    exact (ENNReal.lt_ofReal_iff_toReal_lt hfin).2 ((hle_int N).trans_lt hN)

/-- Lower bound for `∫ (h + k • ψ^(N+1)) dμ` in terms of `μ F` when `F = {y | ψ y = 1}`. -/
private theorem bound_integral_add_peak {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {F : Set Y} (hF : IsClosed F)
    {ψ : C(Y, ℝ)} (hψ01 : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1) (hψF : F = {y | ψ y = 1})
    (μ : ProbabilityMeasure Y) (h : C(Y, ℝ)) (k N : ℕ) :
    -‖h‖ + (k : ℝ) * ((μ : Measure Y) F).toReal ≤
      ∫ y, (h + (k : ℝ) • (ψ ^ (N + 1))) y ∂μ := by
  have hint_ind :
      ∫ y, (-‖h‖ + (k : ℝ) * F.indicator (fun _ ↦ (1 : ℝ)) y) ∂μ =
        -‖h‖ + (k : ℝ) * ((μ : Measure Y) F).toReal := by
    rw [integral_add (integrable_const (-‖h‖))
      ((Integrable.indicator (integrable_const (1 : ℝ)) hF.measurableSet).const_mul (k : ℝ)),
      integral_const_mul, integral_indicator_const (1 : ℝ) hF.measurableSet]
    simp [Measure.real]
  rw [← hint_ind]
  refine integral_mono
    ((integrable_const (-‖h‖)).add
      ((Integrable.indicator (integrable_const (1 : ℝ)) hF.measurableSet).const_mul (k : ℝ)))
    ((h + (k : ℝ) • (ψ ^ (N + 1))).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) fun y ↦ ?_
  have hh_low : -‖h‖ ≤ h y := by
    have hnorm : |h y| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using h.norm_coe_le_norm y
    linarith [neg_abs_le (h y)]
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.pow_apply,
    smul_eq_mul]
  by_cases hy : y ∈ F
  · have h1 : ψ y = 1 := by simpa [hψF] using hy
    simp only [hy, Set.indicator_of_mem, mul_one, h1, one_pow]
    linarith
  · simp only [hy, not_false_eq_true, Set.indicator_of_notMem, mul_zero, add_zero]
    have hnonneg : 0 ≤ (k : ℝ) * (ψ y) ^ (N + 1) :=
      mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (hψ01 y).1 _)
    linarith

/-- If `μ : ProbabilityMeasure K` assigns zero mass to `(Set.range polishCompactEmbed)ᶜ`, it
pulls back along `polishCompactEmbed` to a `ProbabilityMeasure X` with `μ = μ_X.map ι`. -/
private theorem exists_pullback_prob_polish {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace (PolishCompactification X)]
    [BorelSpace (PolishCompactification X)] (μ : ProbabilityMeasure (PolishCompactification X))
    (hnull : (μ : Measure (PolishCompactification X))
      (Set.range (polishCompactEmbed (X := X)))ᶜ = 0) :
    ∃ μ_X : ProbabilityMeasure X,
      ∀ h : C(PolishCompactification X, ℝ),
        ∫ y, h y ∂μ = ∫ x, h (polishCompactEmbed x) ∂μ_X := by
  let ι : X → PolishCompactification X := polishCompactEmbed
  have hι_emb : MeasurableEmbedding ι :=
    isDenseEmbedding_polishCompactEmbed.continuous.measurableEmbedding
      isDenseEmbedding_polishCompactEmbed.injective
  let ν : Measure X := (μ : Measure (PolishCompactification X)).comap ι
  have hrange_one : (μ : Measure (PolishCompactification X)) (Set.range ι) = 1 := by
    have h := prob_compl_eq_zero_iff (μ := (μ : Measure (PolishCompactification X)))
      hι_emb.measurableSet_range
    exact h.1 hnull
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    dsimp [ν]
    rw [hι_emb.comap_apply (μ : Measure (PolishCompactification X)) Set.univ, Set.image_univ]
    exact hrange_one
  let μ_X : ProbabilityMeasure X := ⟨ν, hν_prob⟩
  have hmap : ν.map ι = (μ : Measure (PolishCompactification X)) := by
    ext S hS
    rw [Measure.map_apply hι_emb.measurable hS]
    dsimp [ν]
    rw [hι_emb.comap_apply (μ : Measure (PolishCompactification X)) (ι ⁻¹' S),
      Set.image_preimage_eq_inter_range]
    have hsub : S ⊆ (S ∩ Set.range ι) ∪ (Set.range ι)ᶜ := fun y hy ↦ by
      by_cases hy' : y ∈ Set.range ι <;> simp [hy, hy']
    exact le_antisymm (measure_mono Set.inter_subset_left)
      ((measure_mono hsub).trans ((measure_union_le _ _).trans (by simp [ι, hnull])))
  refine ⟨μ_X, fun h ↦ ?_⟩
  change ∫ y, h y ∂(μ : Measure (PolishCompactification X)) = ∫ x, h (ι x) ∂ν
  rw [← hmap, integral_map hι_emb.measurable.aemeasurable h.continuous.aestronglyMeasurable]

/-- For a measure `μ` on `PolishCompactification X` concentrated on `Set.range polishCompactEmbed`,
the pulled-back measure `μ_X` on `X` has `conjugatePenaltyCb u μ_X ≤ conjugatePenalty v μ`. -/
private theorem conjugatePenaltyCb_le_conjugatePenalty_of_pullback {X : Type*} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (PolishCompactification X)]
    {u : (X →ᵇ ℝ) → ℝ} (hu : IsConcaveMonetaryUtility u)
    (μ : ProbabilityMeasure (PolishCompactification X))
    (μ_X : ProbabilityMeasure X)
    (hint_eq : ∀ h : C(PolishCompactification X, ℝ),
      ∫ y, h y ∂μ = ∫ x, h (polishCompactEmbed x) ∂μ_X) :
    conjugatePenaltyCb u μ_X ≤ conjugatePenalty (compactifyUtility u) μ := by
  let ι : X → PolishCompactification X := polishCompactEmbed
  let := TopologicalSpace.metrizableSpaceMetric (PolishCompactification X)
  refine iSup₂_le fun f hfA ↦ ?_
  obtain ⟨_, h, _, _, _, hh_ant, hf_le_h, hh_tend⟩ :=
    exists_monotone_and_antitone_continuous_tendsto
      isDenseEmbedding_polishCompactEmbed.isEmbedding.isInducing f
  have hh_acc : ∀ n : ℕ, 0 ≤ compactifyUtility u (h n) := by
    intro n
    exact hu.mem_acceptSet_of_le hfA fun x ↦ hf_le_h n x
  have hle_each : ∀ n : ℕ,
      ENNReal.ofReal (∫ x, (-h n (ι x)) ∂μ_X) ≤ conjugatePenalty (compactifyUtility u) μ := by
    intro n
    have heq : ∫ x, (-h n (ι x)) ∂μ_X = ∫ y, (-h n) y ∂μ := by
      simpa using (hint_eq (-h n)).symm
    rw [heq]
    exact le_iSup₂ (f := fun g : C(PolishCompactification X, ℝ) ↦
      fun _ : g ∈ {k | 0 ≤ compactifyUtility u k} ↦ ENNReal.ofReal (∫ y, (-g y) ∂μ))
      (h n) (hh_acc n)
  let B : ℝ := max ‖h 0‖ ‖f‖
  have htend_int : Filter.Tendsto (fun n : ℕ ↦ ∫ x, (-h n (ι x)) ∂μ_X) Filter.atTop
      (nhds (∫ x, (-f x) ∂μ_X)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ B)
      (fun n ↦ (h n).continuous.neg.comp isDenseEmbedding_polishCompactEmbed.continuous
        |>.aestronglyMeasurable)
      (integrable_const B)
      (fun n ↦ Filter.Eventually.of_forall fun x ↦ ?_)
      (Filter.Eventually.of_forall fun x ↦ (hh_tend x).neg)
    have hlow : -‖f‖ ≤ f x := f.neg_norm_le_apply x
    have hle1 : f x ≤ h n (ι x) := hf_le_h n x
    have hle2 : h n (ι x) ≤ h 0 (ι x) := hh_ant (Nat.zero_le n) (ι x)
    have hhigh : h 0 (ι x) ≤ ‖h 0‖ := by
      have hnorm : |h 0 (ι x)| ≤ ‖h 0‖ := by
        simpa [Real.norm_eq_abs] using (h 0).norm_coe_le_norm (ι x)
      linarith [le_abs_self (h 0 (ι x))]
    rw [Real.norm_eq_abs, abs_neg, abs_le]
    dsimp only [B]
    refine ⟨?_, ?_⟩
    · linarith [le_max_right ‖h 0‖ ‖f‖]
    · linarith [le_max_left ‖h 0‖ ‖f‖]
  exact le_of_tendsto' (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_int) hle_each

/-- Key approximation step for Theorem 3: on a Polish space `X`, for every `f : X →ᵇ ℝ` and
`ε > 0`, there exists `μ : ProbabilityMeasure X` with `conjugatePenaltyCb u μ ≠ ⊤` and
`∫ f dμ + (conjugatePenaltyCb u μ).toReal < u f + ε`. -/
private theorem exists_prob_penalty_lt_add
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {u : (X →ᵇ ℝ) → ℝ} (hu : IsConcaveMonetaryUtility u) (hfatou : HasFatouProperty u)
    (f : X →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : ProbabilityMeasure X,
      conjugatePenaltyCb u μ ≠ ⊤ ∧
        ∫ x, f x ∂μ + (conjugatePenaltyCb u μ).toReal < u f + ε := by
  let K := PolishCompactification X
  let ι : X → K := polishCompactEmbed
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let := TopologicalSpace.metrizableSpaceMetric K
  let v : C(K, ℝ) → ℝ := compactifyUtility u
  have hv_conc := compactifyUtility_concave hu
  have hv_nonneg := compactifyUtility_nonneg hu
  have hv_mon := compactifyUtility_translate hu
  have hv_mono : ∀ h₁ h₂ : C(K, ℝ), h₁ ≤ h₂ → v h₁ ≤ v h₂ :=
    fun _ _ h12 ↦ compactifyUtility_mono hu h12
  have hpol_prob : PolishSpace (ProbabilityMeasure K) := by
    let := TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure K)
    have : CompleteSpace (ProbabilityMeasure K) :=
      completeSpace_iff_isComplete_univ.2 isCompact_univ.isComplete
    infer_instance
  let C_epi : Set (ProbabilityMeasure K × ℝ) :=
    {p : ProbabilityMeasure K × ℝ | 0 ≤ p.2 ∧ conjugatePenalty v p.1 ≤ ENNReal.ofReal p.2}
  have hC_eq : C_epi =
      {p : ProbabilityMeasure K × ℝ | 0 ≤ p.2} ∩
        ⋂ g : C(K, ℝ), {p : ProbabilityMeasure K × ℝ | v g - ∫ y, g y ∂p.1 ≤ p.2} := by
    ext p
    simp only [C_epi, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    refine ⟨fun ⟨hp2, hc⟩ ↦ ⟨hp2, fun g ↦ ?_⟩, fun ⟨hp2, hall⟩ ↦ ⟨hp2, ?_⟩⟩
    · have hle : ENNReal.ofReal (v g - ∫ y, g y ∂p.1) ≤ ENNReal.ofReal p.2 := by
        rw [conjugatePenalty_eq_iSup hv_mon] at hc
        exact (le_iSup (fun h : C(K, ℝ) ↦ ENNReal.ofReal (v h - ∫ y, h y ∂p.1)) g).trans hc
      exact (ENNReal.ofReal_le_ofReal_iff hp2).1 hle
    · rw [conjugatePenalty_eq_iSup hv_mon]
      exact iSup_le fun g ↦ ENNReal.ofReal_le_ofReal (hall g)
  have hC_closed : IsClosed C_epi := by
    rw [hC_eq]
    refine IsClosed.inter (isClosed_Ici.preimage continuous_snd) (isClosed_iInter fun g ↦ ?_)
    exact isClosed_le
      (continuous_const.sub
        ((ProbabilityMeasure.continuous_integral_continuousMap g).comp continuous_fst))
      continuous_snd
  have : PolishSpace C_epi := hC_closed.polishSpace
  obtain ⟨L, hL_union, hL⟩ := exists_compact_isGδ_union_compl_polishCompactEmbed (X := X)
  have hexψ : ∀ n : ℕ, ∃ ψ : C(K, ℝ), (∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1) ∧ L n = {y | ψ y = 1} :=
    fun n ↦ exists_peak_function_compactification (hL n).1.isClosed
  let ψ : ℕ → C(K, ℝ) := fun n ↦ Classical.choose (hexψ n)
  have hψ01 : ∀ n y, 0 ≤ ψ n y ∧ ψ n y ≤ 1 := fun n ↦ (Classical.choose_spec (hexψ n)).1
  have hψL : ∀ n, L n = {y | ψ n y = 1} := fun n ↦ (Classical.choose_spec (hexψ n)).2
  have hψX_lt1 : ∀ (n : ℕ) (x : X), ψ n (ι x) < 1 := by
    intro n x
    have hnot : ι x ∉ L n := by
      intro hmem
      have hmemU : ι x ∈ ⋃ m, L m := Set.mem_iUnion.2 ⟨n, hmem⟩
      rw [← hL_union] at hmemU
      exact hmemU ⟨x, rfl⟩
    have hne1 : ψ n (ι x) ≠ 1 := fun h1 ↦ hnot (by rw [hψL n]; exact h1)
    exact lt_of_le_of_ne (hψ01 n (ι x)).2 hne1
  have hV_open_dense : ∀ (n : ℕ) (δ : ℝ), 0 < δ →
      IsOpen {p : C_epi | (p.1.1 : Measure K) (L n) < ENNReal.ofReal δ} ∧
        Dense {p : C_epi | (p.1.1 : Measure K) (L n) < ENNReal.ofReal δ} := by
    intro n δ hδ
    let V : Set C_epi := {p : C_epi | (p.1.1 : Measure K) (L n) < ENNReal.ofReal δ}
    refine ⟨?_, ?_⟩
    · change IsOpen V
      have hV_eq : V = ⋃ N : ℕ, {p : C_epi | ∫ y, (ψ n ^ (N + 1)) y ∂p.1.1 < δ} := by
        ext p
        simp only [V, Set.mem_ofPred_eq, Set.mem_iUnion]
        exact measure_peakSet_lt_ofReal_iff (hL n).1.isClosed (hψ01 n) (hψL n) p.1.1 δ
      rw [hV_eq]
      refine isOpen_iUnion fun N ↦ ?_
      exact isOpen_lt
        ((ProbabilityMeasure.continuous_integral_continuousMap (ψ n ^ (N + 1))).comp
          (continuous_fst.comp continuous_subtype_val))
        continuous_const
    · by_contra hnot_dense
      rcases V.eq_empty_or_nonempty with hV_empty | hV_ne
      · let h : C(K, ℝ) := -ContinuousMap.const K (v 0 + 1)
        have hv0 : 0 ≤ v 0 := hv_nonneg 0 le_rfl
        have hneX : Nonempty X := by
          by_contra hemp
          have : IsEmpty X := not_nonempty_iff.1 hemp
          have h01 : (0 : X →ᵇ ℝ) + BoundedContinuousFunction.const X 1 = 0 := by
            ext x
            exact IsEmpty.elim ‹IsEmpty X› x
          have ht := hu.translate 0 1
          rw [h01] at ht
          linarith
        have hnorm_h : ‖h‖ = v 0 + 1 := by
          refine le_antisymm ?_ ?_
          · rw [ContinuousMap.norm_le _ (by linarith)]
            intro y
            simp only [h, ContinuousMap.neg_apply, ContinuousMap.const_apply, Real.norm_eq_abs,
              abs_neg, abs_of_nonneg (by linarith : 0 ≤ v 0 + 1), le_refl]
          · obtain ⟨x₀⟩ := hneX
            have h1 := h.norm_coe_le_norm (ι x₀)
            simp only [h, ContinuousMap.neg_apply, ContinuousMap.const_apply, Real.norm_eq_abs,
              abs_neg, abs_of_nonneg (by linarith : 0 ≤ v 0 + 1)] at h1
            exact h1
        obtain ⟨k, hk⟩ := exists_nat_ge ((v 0 + 1) / δ)
        have hkδ : v 0 + 1 ≤ (k : ℝ) * δ := (div_le_iff₀ hδ).1 hk
        let hseq : ℕ → C(K, ℝ) := fun N ↦ h + (k : ℝ) • (ψ n ^ (N + 1))
        have hhseq_acc : ∀ N : ℕ, restrictToCb (hseq N) ∈ acceptSet u := by
          intro N
          rw [mem_acceptSet_iff]
          change 0 ≤ v (hseq N)
          suffices hE : ((0 : ℝ) : EReal) ≤ (v (hseq N) : EReal) from EReal.coe_le_coe_iff.1 hE
          rw [(fenchel_moreau_concave_monetary hv_conc hv_nonneg hv_mon hv_mono (hseq N)).1]
          refine le_iInf fun μ ↦ ?_
          by_cases htop : conjugatePenalty v μ = ⊤
          · simp [v, htop]
          · let t : ℝ := (conjugatePenalty v μ).toReal
            have hpC : (μ, t) ∈ C_epi :=
              ⟨ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal htop).ge⟩
            have hnotV : (⟨(μ, t), hpC⟩ : C_epi) ∉ V := by
              rw [hV_empty]
              exact Set.notMem_empty _
            have hge_ofReal : ENNReal.ofReal δ ≤ (μ : Measure K) (L n) :=
              not_lt.1 hnotV
            have hge_real : δ ≤ ((μ : Measure K) (L n)).toReal :=
              (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top (μ : Measure K) (L n))).1 hge_ofReal
            have hint_ge := bound_integral_add_peak (hL n).1.isClosed (hψ01 n) (hψL n) μ h k N
            rw [hnorm_h] at hint_ge
            have hsum_nonneg : 0 ≤ ∫ y, (hseq N) y ∂μ + t := by
              have ht_nonneg : 0 ≤ t := ENNReal.toReal_nonneg
              nlinarith
            rw [← EReal.coe_ennreal_toReal htop, ← EReal.coe_add, EReal.coe_le_coe_iff]
            exact hsum_nonneg
        have hhseq_ant : Antitone (fun N ↦ restrictToCb (hseq N)) := by
          intro M N hMN x
          change h (ι x) + (k : ℝ) * (ψ n (ι x)) ^ (N + 1) ≤
            h (ι x) + (k : ℝ) * (ψ n (ι x)) ^ (M + 1)
          have hpow : (ψ n (ι x)) ^ (N + 1) ≤ (ψ n (ι x)) ^ (M + 1) :=
            pow_le_pow_of_le_one (hψ01 n (ι x)).1 (hψ01 n (ι x)).2 (Nat.add_le_add_right hMN 1)
          linarith [mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (α := ℝ) k)]
        have hhseq_tend : ∀ x : X,
            Filter.Tendsto (fun N ↦ restrictToCb (hseq N) x) Filter.atTop
              (nhds (restrictToCb h x)) := by
          intro x
          have hpow_tend : Filter.Tendsto (fun N : ℕ ↦ (ψ n (ι x)) ^ (N + 1)) Filter.atTop
              (nhds 0) :=
            (tendsto_pow_atTop_nhds_zero_of_lt_one (hψ01 n (ι x)).1 (hψX_lt1 n x)).comp
              (tendsto_add_atTop_nat 1)
          simpa [hseq] using tendsto_const_nhds.add (tendsto_const_nhds.mul hpow_tend)
        have hh_acc := hfatou.mem_acceptSet_of_antitone_tendsto hhseq_acc hhseq_ant hhseq_tend
        rw [mem_acceptSet_iff] at hh_acc
        have hvh : v h = v 0 - (v 0 + 1) := by
          have heq : h = (0 : C(K, ℝ)) + ContinuousMap.const K (-(v 0 + 1)) := by
            ext y
            simp [h]
          rw [heq]
          dsimp only [v]
          rw [hv_mon]
          ring
        change 0 ≤ v h at hh_acc
        linarith
      · let V_ext : Set (ProbabilityMeasure K × ℝ) := Subtype.val '' V
        let W : Set (ProbabilityMeasure K × ℝ) := closure V_ext
        have hV_ext_sub : V_ext ⊆ C_epi := by rintro _ ⟨p, _, rfl⟩; exact p.2
        have hW_sub : W ⊆ C_epi := hC_closed.closure_subset_iff.2 hV_ext_sub
        have hW_ne_C : W ≠ C_epi := by
          intro hEq
          apply hnot_dense
          rw [dense_iff_closure_eq]
          ext p
          simp only [_root_.mem_closure_iff, Set.mem_univ, iff_true]
          intro U hUo hpU
          rw [isOpen_induced_iff] at hUo
          obtain ⟨U', hU'o, rfl⟩ := hUo
          have hpW : (p : ProbabilityMeasure K × ℝ) ∈ W := by rw [hEq]; exact p.2
          obtain ⟨q, hqU', q', hq'V, rfl⟩ := _root_.mem_closure_iff.1 hpW U' hU'o hpU
          exact ⟨q', ⟨hqU', hq'V⟩⟩
        obtain ⟨p₀, hp₀C, hp₀W⟩ : ∃ p₀, p₀ ∈ C_epi ∧ p₀ ∉ W := by
          by_contra hall; push Not at hall; exact hW_ne_C (Set.Subset.antisymm hW_sub hall)
        let Φ : ProbabilityMeasure K × ℝ → WeakDual ℝ C(K, ℝ) × ℝ :=
          fun p ↦ (probToWeakDual p.1, p.2)
        have hV_ext_conv : Convex ℝ (Φ '' V_ext) := by
          rintro _ ⟨_, ⟨q₁, hq₁V, rfl⟩, rfl⟩ _ ⟨_, ⟨q₂, hq₂V, rfl⟩, rfl⟩ a b ha hb hab
          obtain ⟨p₃, hp₃C, hp₃_eq⟩ := convex_epigraph_conjugatePenalty v
            ⟨q₁.1, q₁.2, rfl⟩ ⟨q₂.1, q₂.2, rfl⟩ ha hb hab
          have hprob_eq : probToWeakDual p₃.1 =
              a • probToWeakDual q₁.1.1 + b • probToWeakDual q₂.1.1 := congrArg Prod.fst hp₃_eq
          have hmeas_eq : (p₃.1 : Measure K) =
              ENNReal.ofReal a • (q₁.1.1 : Measure K) +
                ENNReal.ofReal b • (q₂.1.1 : Measure K) := by
            let ν : Measure K :=
              ENNReal.ofReal a • (q₁.1.1 : Measure K) + ENNReal.ofReal b • (q₂.1.1 : Measure K)
            have hν : IsProbabilityMeasure ν := ⟨by
              simp only [ν, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
                smul_eq_mul, measure_univ, mul_one]
              rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]⟩
            have hinsep : Inseparable p₃.1 ν.toProbabilityMeasure := by
              rw [← isInducing_probToWeakDual.inseparable_iff, hprob_eq]
              refine Inseparable.of_eq (ContinuousLinearMap.ext fun g ↦ ?_)
              have hg₁ : Integrable g (q₁.1.1 : Measure K) :=
                g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
              have hg₂ : Integrable g (q₂.1.1 : Measure K) :=
                g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
              change a * ∫ y, g y ∂q₁.1.1 + b * ∫ y, g y ∂q₂.1.1 = ∫ y, g y ∂ν
              dsimp [ν]
              rw [integral_add_measure (hg₁.smul_measure ENNReal.ofReal_ne_top)
                (hg₂.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
                integral_smul_measure]
              simp [ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
            rw [hinsep.eq, Measure.coe_toProbabilityMeasure]
          have hp₃_lt : (p₃.1 : Measure K) (L n) < ENNReal.ofReal δ := by
            rw [hmeas_eq]
            simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have hmul1 : ENNReal.ofReal a * (q₁.1.1 : Measure K) (L n) ≤
                ENNReal.ofReal a * ENNReal.ofReal δ :=
              mul_le_mul_of_nonneg_left (le_of_lt hq₁V) (zero_le : (0 : ℝ≥0∞) ≤ _)
            have hmul2 : ENNReal.ofReal b * (q₂.1.1 : Measure K) (L n) ≤
                ENNReal.ofReal b * ENNReal.ofReal δ :=
              mul_le_mul_of_nonneg_left (le_of_lt hq₂V) (zero_le : (0 : ℝ≥0∞) ≤ _)
            have hsum_eq :
                ENNReal.ofReal a * ENNReal.ofReal δ + ENNReal.ofReal b * ENNReal.ofReal δ =
                  ENNReal.ofReal δ := by
              rw [← add_mul, ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one, one_mul]
            rcases ha.eq_or_lt with rfl | ha_pos
            · simp only [ENNReal.ofReal_zero, zero_mul, zero_add] at hsum_eq ⊢
              rw [← hsum_eq]
              exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 (by linarith)).ne'
                ENNReal.ofReal_ne_top hq₂V
            · rw [← hsum_eq]
              exact ENNReal.add_lt_add_of_lt_of_le
                (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
                  (measure_ne_top (q₂.1.1 : Measure K) (L n)))
                (ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 ha_pos).ne'
                  ENNReal.ofReal_ne_top hq₁V) hmul2
          refine ⟨p₃, ⟨⟨p₃, hp₃C⟩, hp₃_lt, rfl⟩, hp₃_eq⟩
        have hW_conv : Convex ℝ (Φ '' W) := by
          have hΦ_cont : Continuous Φ := continuous_probToWeakDual.prodMap continuous_id
          have hsub1 : Φ '' W ⊆ closure (Φ '' V_ext) :=
            image_closure_subset_closure_image hΦ_cont
          have hsub2 : closure (Φ '' V_ext) ⊆ Φ '' W :=
            (isClosed_image_weakDualProd isClosed_closure).closure_subset_iff.2
              (Set.image_mono subset_closure)
          rw [Set.Subset.antisymm hsub1 hsub2]
          exact hV_ext_conv.closure
        have hW_up : ∀ p ∈ W, ∀ s : ℝ, 0 ≤ s → (p.1, p.2 + s) ∈ W := by
          intro p hpW s hs
          let shift : ProbabilityMeasure K × ℝ → ProbabilityMeasure K × ℝ :=
            fun q ↦ (q.1, q.2 + s)
          have hshift_cont : Continuous shift :=
            continuous_fst.prodMk (continuous_snd.add continuous_const)
          have hshift_sub : shift '' V_ext ⊆ V_ext := by
            rintro _ ⟨_, ⟨q, hqV, rfl⟩, rfl⟩
            have hqC : (q.1.1, q.1.2 + s) ∈ C_epi :=
              ⟨by linarith [q.2.1],
                q.2.2.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩
            exact ⟨⟨(q.1.1, q.1.2 + s), hqC⟩, hqV, rfl⟩
          exact closure_mono hshift_sub
            (image_closure_subset_closure_image hshift_cont ⟨p, hpW, rfl⟩)
        obtain ⟨p₁, hp₁V⟩ := hV_ne
        have hp₁W : (p₁ : ProbabilityMeasure K × ℝ) ∈ W :=
          subset_closure (Set.mem_image_of_mem Subtype.val hp₁V)
        obtain ⟨h, hsep₀, hsepW⟩ := exists_continuousMap_sep_closed_convex_prob_prod
          isClosed_closure ⟨(p₁ : ProbabilityMeasure K × ℝ), hp₁W⟩
          hW_conv hW_up ⟨0, fun p hpW ↦ (hW_sub hpW).1⟩ hp₀W
        have hvh_neg : v h < 0 := by
          have hc_top : conjugatePenalty v p₀.1 ≠ ⊤ :=
            ne_top_of_le_ne_top ENNReal.ofReal_ne_top hp₀C.2
          have hc_le : (conjugatePenalty v p₀.1).toReal ≤ p₀.2 :=
            ENNReal.toReal_le_of_le_ofReal hp₀C.1 hp₀C.2
          have hv_le : (v h : EReal) ≤
              ((∫ y, h y ∂p₀.1 + (conjugatePenalty v p₀.1).toReal : ℝ) : EReal) := by
            rw [(fenchel_moreau_concave_monetary hv_conc hv_nonneg hv_mon hv_mono h).1,
              EReal.coe_add, EReal.coe_ennreal_toReal hc_top]
            exact iInf_le _ p₀.1
          have hv_real : v h ≤ ∫ y, h y ∂p₀.1 + (conjugatePenalty v p₀.1).toReal :=
            EReal.coe_le_coe_iff.1 hv_le
          linarith
        obtain ⟨k, hk⟩ := exists_nat_ge (‖h‖ / δ)
        have hkδ : ‖h‖ ≤ (k : ℝ) * δ := (div_le_iff₀ hδ).1 hk
        let hseq : ℕ → C(K, ℝ) := fun N ↦ h + (k : ℝ) • (ψ n ^ (N + 1))
        have hhseq_acc : ∀ N : ℕ, restrictToCb (hseq N) ∈ acceptSet u := by
          intro N
          rw [mem_acceptSet_iff]
          change 0 ≤ v (hseq N)
          suffices hE : ((0 : ℝ) : EReal) ≤ (v (hseq N) : EReal) from EReal.coe_le_coe_iff.1 hE
          rw [(fenchel_moreau_concave_monetary hv_conc hv_nonneg hv_mon hv_mono (hseq N)).1]
          refine le_iInf fun μ ↦ ?_
          by_cases htop : conjugatePenalty v μ = ⊤
          · simp [v, htop]
          · let t : ℝ := (conjugatePenalty v μ).toReal
            have hpC : (μ, t) ∈ C_epi :=
              ⟨ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal htop).ge⟩
            rw [← EReal.coe_ennreal_toReal htop, ← EReal.coe_add, EReal.coe_le_coe_iff]
            by_cases hpW : (μ, t) ∈ W
            · have hint_mono : ∫ y, h y ∂μ ≤ ∫ y, (hseq N) y ∂μ := by
                refine integral_mono
                  (h.continuous.integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _))
                  ((hseq N).continuous.integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _)) fun y ↦ ?_
                simp only [hseq, ContinuousMap.add_apply, ContinuousMap.smul_apply,
                  ContinuousMap.pow_apply, smul_eq_mul]
                have hnonneg : 0 ≤ (k : ℝ) * (ψ n y) ^ (N + 1) :=
                  mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (hψ01 n y).1 _)
                linarith
              linarith [hsepW (μ, t) hpW]
            · have hnotV : (⟨(μ, t), hpC⟩ : C_epi) ∉ V := fun hmemV ↦
                hpW (subset_closure ⟨⟨(μ, t), hpC⟩, hmemV, rfl⟩)
              have hge_ofReal : ENNReal.ofReal δ ≤ (μ : Measure K) (L n) := not_lt.1 hnotV
              have hge_real : δ ≤ ((μ : Measure K) (L n)).toReal :=
                (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top (μ : Measure K) (L n))).1
                  hge_ofReal
              have hint_ge := bound_integral_add_peak (hL n).1.isClosed (hψ01 n) (hψL n) μ h k N
              have ht_nonneg : 0 ≤ t := ENNReal.toReal_nonneg
              nlinarith
        have hhseq_ant : Antitone (fun N ↦ restrictToCb (hseq N)) := by
          intro M N hMN x
          change h (ι x) + (k : ℝ) * (ψ n (ι x)) ^ (N + 1) ≤
            h (ι x) + (k : ℝ) * (ψ n (ι x)) ^ (M + 1)
          have hpow : (ψ n (ι x)) ^ (N + 1) ≤ (ψ n (ι x)) ^ (M + 1) :=
            pow_le_pow_of_le_one (hψ01 n (ι x)).1 (hψ01 n (ι x)).2 (Nat.add_le_add_right hMN 1)
          linarith [mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (α := ℝ) k)]
        have hhseq_tend : ∀ x : X,
            Filter.Tendsto (fun N ↦ restrictToCb (hseq N) x) Filter.atTop
              (nhds (restrictToCb h x)) := by
          intro x
          have hpow_tend : Filter.Tendsto (fun N : ℕ ↦ (ψ n (ι x)) ^ (N + 1)) Filter.atTop
              (nhds 0) :=
            (tendsto_pow_atTop_nhds_zero_of_lt_one (hψ01 n (ι x)).1 (hψX_lt1 n x)).comp
              (tendsto_add_atTop_nat 1)
          simpa [hseq] using tendsto_const_nhds.add (tendsto_const_nhds.mul hpow_tend)
        have hh_acc := hfatou.mem_acceptSet_of_antitone_tendsto hhseq_acc hhseq_ant hhseq_tend
        rw [mem_acceptSet_iff] at hh_acc
        change 0 ≤ v h at hh_acc
        linarith
  let C₀ : Set C_epi :=
    {p : C_epi | (p.1.1 : Measure K) (Set.range ι)ᶜ = 0}
  have hC₀_dense : Dense C₀ := by
    let G : ℕ × ℕ → Set C_epi :=
      fun nm ↦ {p : C_epi | (p.1.1 : Measure K) (L nm.1) < ENNReal.ofReal (1 / ((nm.2 : ℝ) + 1))}
    have hG_open : ∀ nm : ℕ × ℕ, IsOpen (G nm) :=
      fun nm ↦ (hV_open_dense nm.1 (1 / ((nm.2 : ℝ) + 1)) (by positivity)).1
    have hG_dense : ∀ nm : ℕ × ℕ, Dense (G nm) :=
      fun nm ↦ (hV_open_dense nm.1 (1 / ((nm.2 : ℝ) + 1)) (by positivity)).2
    have hInter_dense : Dense (⋂ nm : ℕ × ℕ, G nm) :=
      dense_iInter_of_isOpen hG_open hG_dense
    refine hInter_dense.mono fun p hp ↦ ?_
    simp only [Set.mem_iInter, G, Set.mem_ofPred_eq] at hp
    have hLn_zero : ∀ n : ℕ, (p.1.1 : Measure K) (L n) = 0 := by
      intro n
      have hfin : (p.1.1 : Measure K) (L n) ≠ ⊤ := measure_ne_top (p.1.1 : Measure K) (L n)
      have htoReal : ((p.1.1 : Measure K) (L n)).toReal = 0 := by
        refine le_antisymm ?_ ENNReal.toReal_nonneg
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
        have hlt_m : ((p.1.1 : Measure K) (L n)).toReal < 1 / ((m : ℝ) + 1) :=
          ENNReal.toReal_lt_of_lt_ofReal (hp (n, m))
        have hm_lt : 1 / ((m : ℝ) + 1) < δ := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 : 1 < (m : ℝ) * δ := (div_lt_iff₀ hδ).1 hm
          nlinarith
        linarith
      exact ((ENNReal.toReal_eq_zero_iff _).1 htoReal).resolve_right hfin
    change (p.1.1 : Measure K) (Set.range ι)ᶜ = 0
    rw [hL_union]
    exact measure_iUnion_null hLn_zero
  obtain ⟨_, h, _, _, _, hh_ant, hf_le_h, hh_tend⟩ :=
    exists_monotone_and_antitone_continuous_tendsto
      isDenseEmbedding_polishCompactEmbed.isEmbedding.isInducing f
  have hv_tend : Filter.Tendsto (fun n : ℕ ↦ v (h n)) Filter.atTop (nhds (u f)) :=
    hfatou (fun n ↦ restrictToCb (h n)) f
      (fun m n hmn x ↦ hh_ant hmn (ι x)) hh_tend
  obtain ⟨N, hN⟩ := (hv_tend.eventually (gt_mem_nhds (by linarith : u f < u f + ε / 2))).exists
  let h₀ : C(K, ℝ) := h N
  obtain ⟨μ₀, hcμ₀_top, hv_h₀⟩ :=
    (fenchel_moreau_concave_monetary hv_conc hv_nonneg hv_mon hv_mono h₀).2
  let p₀ : ProbabilityMeasure K × ℝ := (μ₀, (conjugatePenalty v μ₀).toReal)
  have hp₀C : p₀ ∈ C_epi :=
    ⟨ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hcμ₀_top).ge⟩
  let U_open : Set C_epi := {p : C_epi | ∫ y, h₀ y ∂p.1.1 + p.1.2 < u f + ε / 2}
  have hU_open : IsOpen U_open :=
    isOpen_lt
      (((ProbabilityMeasure.continuous_integral_continuousMap h₀).comp
        (continuous_fst.comp continuous_subtype_val)).add
        (continuous_snd.comp continuous_subtype_val))
      continuous_const
  have hp₀U : (⟨p₀, hp₀C⟩ : C_epi) ∈ U_open := by
    change ∫ y, h₀ y ∂μ₀ + (conjugatePenalty v μ₀).toReal < u f + ε / 2
    linarith [hv_h₀, hN]
  obtain ⟨p, hpU, hpC₀⟩ := mem_closure_iff.1 (hC₀_dense ⟨p₀, hp₀C⟩) U_open hU_open hp₀U
  obtain ⟨μ_X, hint_eq⟩ := exists_pullback_prob_polish p.1.1 hpC₀
  have hc_le_v : conjugatePenaltyCb u μ_X ≤ conjugatePenalty v p.1.1 :=
    conjugatePenaltyCb_le_conjugatePenalty_of_pullback hu p.1.1 μ_X hint_eq
  have hc_le_p2 : conjugatePenaltyCb u μ_X ≤ ENNReal.ofReal p.1.2 :=
    hc_le_v.trans p.2.2
  have hc_top : conjugatePenaltyCb u μ_X ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hc_le_p2
  have hc_real : (conjugatePenaltyCb u μ_X).toReal ≤ p.1.2 :=
    ENNReal.toReal_le_of_le_ofReal p.2.1 hc_le_p2
  have hint_f_le : ∫ x, f x ∂μ_X ≤ ∫ y, h₀ y ∂p.1.1 := by
    rw [hint_eq h₀]
    refine integral_mono
      (Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
        (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x))
      (Integrable.of_bound
        ((h₀.continuous.comp isDenseEmbedding_polishCompactEmbed.continuous).aestronglyMeasurable)
        ‖h₀‖ (ae_of_all _ fun x ↦ by
          simpa [Real.norm_eq_abs] using h₀.norm_coe_le_norm (ι x)))
      (fun x ↦ hf_le_h N x)
  have hlt_U : ∫ y, h₀ y ∂p.1.1 + p.1.2 < u f + ε / 2 := hpU
  exact ⟨μ_X, hc_top, by linarith⟩

end Section5Helpers

section Theorem3AndRemark1

/-- On a Polish space `X`, every Fatou concave monetary utility function `u : (X →ᵇ ℝ) → ℝ`
admits at least one Borel probability measure `μ : ProbabilityMeasure X` with finite conjugate
penalty `conjugatePenaltyCb u μ ≠ ⊤`. -/
theorem exists_prob_finite_conjugatePenaltyCb
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {u : (X →ᵇ ℝ) → ℝ} (hu : IsConcaveMonetaryUtility u) (hfatou : HasFatouProperty u) :
    ∃ μ : ProbabilityMeasure X, conjugatePenaltyCb u μ ≠ ⊤ := by
  obtain ⟨μ, hμ, _⟩ := exists_prob_penalty_lt_add hu hfatou 0 zero_lt_one
  exact ⟨μ, hμ⟩

/-- **Theorem 3 (Delbaen, `arXiv:2209.08137`, Section 5)**: Let `X` be a Polish space and let
`u : (X →ᵇ ℝ) → ℝ` be a concave monetary utility function with the Fatou property. Then for
every `f : X →ᵇ ℝ`, `u f` admits the Fenchel–Moreau variational representation over Borel
probability measures on `X`:
`(u f : EReal) = ⨅ μ : ProbabilityMeasure X,`
`  (∫ x, f x ∂μ : EReal) + (conjugatePenaltyCb u μ : EReal)`,
and `u f` equals the real infimum over all `μ : ProbabilityMeasure X` with finite penalty. -/
theorem fenchel_moreau_concave_monetary_polish
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {u : (X →ᵇ ℝ) → ℝ} (hu : IsConcaveMonetaryUtility u) (hfatou : HasFatouProperty u)
    (f : X →ᵇ ℝ) :
    (u f : EReal) = ⨅ μ : ProbabilityMeasure X,
      ((∫ x, f x ∂μ : ℝ) : EReal) + (conjugatePenaltyCb u μ : EReal) ∧
    u f = sInf {r : ℝ | ∃ μ : ProbabilityMeasure X,
      conjugatePenaltyCb u μ ≠ ⊤ ∧ r = ∫ x, f x ∂μ + (conjugatePenaltyCb u μ).toReal} := by
  have hlow_real : ∀ μ : ProbabilityMeasure X, conjugatePenaltyCb u μ ≠ ⊤ →
      u f ≤ ∫ x, f x ∂μ + (conjugatePenaltyCb u μ).toReal := by
    intro μ htop
    have h0 : ENNReal.ofReal (u f - ∫ x, f x ∂μ) ≤ conjugatePenaltyCb u μ := by
      rw [conjugatePenaltyCb_eq_iSup hu]
      exact le_iSup (fun g : X →ᵇ ℝ ↦ ENNReal.ofReal (u g - ∫ x, g x ∂μ)) f
    have h1 : u f - ∫ x, f x ∂μ ≤ (conjugatePenaltyCb u μ).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal htop).1 h0
    linarith
  have hlow_ereal : ∀ μ : ProbabilityMeasure X,
      (u f : EReal) ≤ ((∫ x, f x ∂μ : ℝ) : EReal) + (conjugatePenaltyCb u μ : EReal) := by
    intro μ
    by_cases htop : conjugatePenaltyCb u μ = ⊤
    · simp [htop]
    · rw [← EReal.coe_ennreal_toReal htop, ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact hlow_real μ htop
  refine ⟨le_antisymm (le_iInf hlow_ereal) ?_, le_antisymm ?_ ?_⟩
  · by_contra hnot_le
    push Not at hnot_le
    obtain ⟨w, hw1, hw2⟩ := exists_between hnot_le
    induction w using EReal.rec with
    | bot => exact not_lt_of_ge bot_le hw1
    | top => exact not_lt_of_ge le_top hw2
    | coe a =>
      rw [EReal.coe_lt_coe_iff] at hw1
      obtain ⟨μ, htop, hlt⟩ := exists_prob_penalty_lt_add hu hfatou f (sub_pos.2 hw1)
      have hle : ((∫ x, f x ∂μ : ℝ) : EReal) + (conjugatePenaltyCb u μ : EReal) ≤ (a : EReal) := by
        rw [← EReal.coe_ennreal_toReal htop, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
      exact not_lt_of_ge ((iInf_le _ μ).trans hle) hw2
  · refine le_csInf ?_ ?_
    · obtain ⟨μ, htop, _⟩ := exists_prob_penalty_lt_add hu hfatou f zero_lt_one
      exact ⟨∫ x, f x ∂μ + (conjugatePenaltyCb u μ).toReal, μ, htop, rfl⟩
    · rintro r ⟨μ, htop, rfl⟩; exact hlow_real μ htop
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨μ, htop, hlt⟩ := exists_prob_penalty_lt_add hu hfatou f hε
    have hbdd : BddBelow {r : ℝ | ∃ μ : ProbabilityMeasure X,
        conjugatePenaltyCb u μ ≠ ⊤ ∧ r = ∫ x, f x ∂μ + (conjugatePenaltyCb u μ).toReal} :=
      ⟨u f, by rintro r ⟨μ', htop', rfl⟩; exact hlow_real μ' htop'⟩
    exact (csInf_le hbdd ⟨μ, htop, rfl⟩).trans hlt.le

/-- **Remark 1 (Delbaen, `arXiv:2209.08137`, Section 1)**: For any Fatou concave monetary utility
function `u` on `X →ᵇ ℝ` over a Polish space `X`, `u` is upper semicontinuous along every
uniformly bounded sequence `(f n)` in `X →ᵇ ℝ` converging pointwise to `f₀ : X →ᵇ ℝ`:
`Filter.limsup (fun n ↦ u (f n)) Filter.atTop ≤ u f₀`. -/
theorem limsup_apply_le_of_tendsto_of_bdd_of_fatou
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {u : (X →ᵇ ℝ) → ℝ} (hu : IsConcaveMonetaryUtility u) (hfatou : HasFatouProperty u)
    {f : ℕ → (X →ᵇ ℝ)} {f₀ : X →ᵇ ℝ}
    (hbdd : ∃ M : ℝ, ∀ n x, |f n x| ≤ M)
    (htend : ∀ x, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (nhds (f₀ x))) :
    Filter.limsup (fun n ↦ u (f n)) Filter.atTop ≤ u f₀ := by
  obtain ⟨μ₀, _⟩ := exists_prob_finite_conjugatePenaltyCb hu hfatou
  refine limsup_apply_le_of_tendsto_of_bdd_of_penalty_rep
    (S := Set.univ) ⟨μ₀, Set.mem_univ μ₀⟩ (c := conjugatePenaltyCb u) (fun g ↦ ?_) hbdd htend
  simpa only [iInf_univ] using (fenchel_moreau_concave_monetary_polish hu hfatou g).1

end Theorem3AndRemark1

end Papers.arxiv_2209_08137
