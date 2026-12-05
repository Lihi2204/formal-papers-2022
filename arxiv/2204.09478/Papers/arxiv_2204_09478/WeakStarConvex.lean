module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. N. N. Namboodiri, "Regularity Of The
   Semi-group Of Regular Probability Measures On Compact Hausdorff Topological Groups",
   arXiv:2204.09478 (v1), https://arxiv.org/abs/2204.09478v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Papers.arxiv_2204_09478.Regularity

import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Weak$^*$ Compactness, Extreme Points, and Krein–Milman Theorem for $P(G)$

This module formalizes Remark 3.6 (`Regularity.tex:261–263`) of M. N. N. Namboodiri,
*Regularity Of The Semi-group Of Regular Probability Measures On Compact Hausdorff Topological
Groups* (`arXiv:2204.09478v1`, 2022-04-20):

1. **Canonical weak$^*$ embedding**: `toStrongDualCMap` and `toWeakDual` embed
   `MeasureTheory.RegularProbabilityMeasure G` into `WeakDual ℝ C(G, ℝ)` via integration
   `f ↦ ∫ x, f x ∂μ.toMeasure`, with injectivity `toWeakDual_injective`.
2. **Positivity, normalization, convexity, and weak$^*$ compactness**: `mem_weakStarProbSet_iff`
   characterizes the embedded set `weakStarProbSet G` via positivity and `φ 1 = 1` via
   Riesz–Markov–Kakutani representation, yielding `convex_weakStarProbSet`,
   `isClosed_weakStarProbSet`, and `isCompact_weakStarProbSet` (via Banach–Alaoglu).
3. **Extreme points and Krein–Milman**: `mem_extremePoints_weakStarProbSet_iff` links Mathlib's
   `Set.extremePoints ℝ (weakStarProbSet G)` to `IsExtremePoint`, `extremePoints_weakStarProbSet_eq`
   identifies the extreme points with `weakStarDiracSet G`, `image_toWeakDual_convDiracSubmonoid`
   identifies `convDiracSubmonoid G` with `convexHull ℝ (weakStarDiracSet G)`, and
   `closure_convexHull_weakStarDiracSet_eq` deduces `closure (convexHull ℝ (weakStarDiracSet G)) =
   weakStarProbSet G` from `closure_convexHull_extremePoints`.

## Main declarations

* `Papers.arxiv_2204_09478.toStrongDualCMap`,
  `Papers.arxiv_2204_09478.toWeakDual`,
  `Papers.arxiv_2204_09478.toWeakDual_apply`,
  `Papers.arxiv_2204_09478.toWeakDual_injective`
* `Papers.arxiv_2204_09478.weakStarProbSet`,
  `Papers.arxiv_2204_09478.weakStarDiracSet`,
  `Papers.arxiv_2204_09478.mem_weakStarProbSet_iff`
* `Papers.arxiv_2204_09478.convex_weakStarProbSet`,
  `Papers.arxiv_2204_09478.isClosed_weakStarProbSet`,
  `Papers.arxiv_2204_09478.isCompact_weakStarProbSet`
* `Papers.arxiv_2204_09478.mem_extremePoints_weakStarProbSet_iff`,
  `Papers.arxiv_2204_09478.extremePoints_weakStarProbSet_eq`,
  `Papers.arxiv_2204_09478.image_toWeakDual_convDiracSubmonoid`,
  `Papers.arxiv_2204_09478.closure_convexHull_weakStarDiracSet_eq`

## Source correspondence

* `Regularity.tex`: Section 3, Remark 3.6
  (`Regularity.tex:261–263`), connecting `convDiracSubmonoid` and `IsExtremePoint` to the
  weak$^*$ topology on `WeakDual ℝ C(G, ℝ)` and the Krein–Milman theorem.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction CompactlySupported ENNReal NNReal Topology

namespace Papers.arxiv_2204_09478

section WeakStarEmbedding

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G]

/-- Integration linear functional `f ↦ ∫ x, f x ∂μ.toMeasure` on `C(G, ℝ)` as an element of
`StrongDual ℝ C(G, ℝ)`. -/
noncomputable def toStrongDualCMap (μ : RegularProbabilityMeasure G) : StrongDual ℝ C(G, ℝ) :=
  LinearMap.mkContinuous
    { toFun f := ∫ x, f x ∂μ.toMeasure
      map_add' f₁ f₂ := integral_add
        (f₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (f₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' c f := integral_smul c f }
    1 fun f ↦ by
      rw [one_mul]
      calc ‖∫ x, f x ∂μ.toMeasure‖
          ≤ ∫ x, ‖f x‖ ∂μ.toMeasure := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : G, ‖f‖ ∂μ.toMeasure :=
            integral_mono
              (f.continuous.norm.integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              (integrable_const _) (fun x ↦ f.norm_coe_le_norm x)
        _ = ‖f‖ := by simp

/-- Pointwise evaluation of `toStrongDualCMap`. -/
@[simp]
theorem toStrongDualCMap_apply (μ : RegularProbabilityMeasure G) (f : C(G, ℝ)) :
    toStrongDualCMap μ f = ∫ x, f x ∂μ.toMeasure := by
  simp [toStrongDualCMap]

/-- The strong-dual functional associated to a regular probability measure has operator norm at
most `1`. -/
theorem norm_toStrongDualCMap_le_one (μ : RegularProbabilityMeasure G) :
    ‖toStrongDualCMap μ‖ ≤ 1 := by
  simpa [toStrongDualCMap] using LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Embedding of `RegularProbabilityMeasure G` into the weak$^*$ dual `WeakDual ℝ C(G, ℝ)`. -/
noncomputable def toWeakDual (μ : RegularProbabilityMeasure G) : WeakDual ℝ C(G, ℝ) :=
  StrongDual.toWeakDual (toStrongDualCMap μ)

/-- Pointwise evaluation of `toWeakDual`. -/
@[simp]
theorem toWeakDual_apply (μ : RegularProbabilityMeasure G) (f : C(G, ℝ)) :
    toWeakDual μ f = ∫ x, f x ∂μ.toMeasure := by
  simp [toWeakDual]

/-- Recovering `toStrongDualCMap μ` via `WeakDual.toStrongDual`. -/
@[simp]
theorem toStrongDual_toWeakDual (μ : RegularProbabilityMeasure G) :
    WeakDual.toStrongDual (toWeakDual μ) = toStrongDualCMap μ := by
  simp [toWeakDual]

variable (G) in
/-- The image of `RegularProbabilityMeasure G` inside `WeakDual ℝ C(G, ℝ)`. -/
noncomputable def weakStarProbSet : Set (WeakDual ℝ C(G, ℝ)) :=
  Set.range (toWeakDual (G := G))

/-- Definitional unfolding of `weakStarProbSet`. -/
theorem weakStarProbSet_def :
    weakStarProbSet G = Set.range (toWeakDual (G := G)) := by
  simp [weakStarProbSet]

/-- Every embedded regular probability measure belongs to `weakStarProbSet G`. -/
@[simp]
theorem toWeakDual_mem_weakStarProbSet (μ : RegularProbabilityMeasure G) :
    toWeakDual μ ∈ weakStarProbSet G := by
  rw [weakStarProbSet_def]
  exact ⟨μ, rfl⟩

/-- The image `weakStarProbSet G` lies inside the closed unit ball of `StrongDual ℝ C(G, ℝ)`. -/
theorem weakStarProbSet_subset_closedBall :
    weakStarProbSet G ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1 := by
  rw [weakStarProbSet_def]
  rintro _ ⟨μ, rfl⟩
  rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, toStrongDual_toWeakDual]
  exact norm_toStrongDualCMap_le_one μ

end WeakStarEmbedding

section WeakStarDirac

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [R1Space G] [MeasurableSpace G]
  [BorelSpace G]

variable (G) in
/-- The set of Dirac point masses inside `WeakDual ℝ C(G, ℝ)`. -/
noncomputable def weakStarDiracSet : Set (WeakDual ℝ C(G, ℝ)) :=
  Set.range (fun x : G ↦ toWeakDual (RegularProbabilityMeasure.dirac x))

/-- Definitional unfolding of `weakStarDiracSet`. -/
theorem weakStarDiracSet_def :
    weakStarDiracSet G =
      Set.range (fun x : G ↦ toWeakDual (RegularProbabilityMeasure.dirac x)) := by
  simp [weakStarDiracSet]

/-- Every Dirac measure `toWeakDual (dirac x)` belongs to `weakStarDiracSet G`. -/
@[simp]
theorem dirac_mem_weakStarDiracSet (x : G) :
    toWeakDual (RegularProbabilityMeasure.dirac x) ∈ weakStarDiracSet G := by
  rw [weakStarDiracSet_def]
  exact ⟨x, rfl⟩

end WeakStarDirac

section WeakStarCompactness

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G]

/-- Injectivity of the weak$^*$ embedding `toWeakDual` on a compact Hausdorff space. -/
theorem toWeakDual_injective : Function.Injective (toWeakDual (G := G)) := by
  intro μ ν h
  exact RegularProbabilityMeasure.ext_of_integral_eq fun f ↦ by
    simpa only [toWeakDual_apply] using DFunLike.congr_fun h f

/-- Characterization of `weakStarProbSet G`: a weak$^*$ continuous linear functional on `C(G, ℝ)`
comes from a regular probability measure if and only if it is nonnegative on nonnegative functions
and sends `1` to `1`. -/
theorem mem_weakStarProbSet_iff (φ : WeakDual ℝ C(G, ℝ)) :
    φ ∈ weakStarProbSet G ↔ (∀ f : C(G, ℝ), 0 ≤ f → 0 ≤ φ f) ∧ φ 1 = 1 := by
  rw [weakStarProbSet_def]
  constructor
  · rintro ⟨μ, rfl⟩
    refine ⟨fun f hf ↦ ?_, ?_⟩
    · rw [toWeakDual_apply]
      exact integral_nonneg fun x ↦ hf x
    · rw [toWeakDual_apply]
      change ∫ _ : G, (1 : ℝ) ∂μ.toMeasure = 1
      simp
  · rintro ⟨hpos, hone⟩
    let Λ : C_c(G, ℝ) →ₚ[ℝ] ℝ :=
      { toFun f := φ f.toContinuousMap
        map_add' f₁ f₂ := map_add φ f₁.toContinuousMap f₂.toContinuousMap
        map_smul' c f := map_smul φ c f.toContinuousMap
        monotone' f₁ f₂ hf := by
          have hdiff : 0 ≤ φ (f₂.toContinuousMap - f₁.toContinuousMap) :=
            hpos _ fun x ↦ sub_nonneg.mpr (hf x)
          rw [map_sub] at hdiff
          exact sub_nonneg.mp hdiff }
    let μ : RegularProbabilityMeasure G :=
      { toMeasure := RealRMK.rieszMeasure Λ
        isProbabilityMeasure := by
          refine ⟨?_⟩
          let oneC : C_c(G, ℝ) := ⟨1, HasCompactSupport.of_compactSpace _⟩
          have h_int : ∫ x, (oneC : G → ℝ) x ∂RealRMK.rieszMeasure Λ = Λ oneC :=
            RealRMK.integral_rieszMeasure Λ oneC
          have h_eval : Λ oneC = 1 := hone
          rw [h_eval] at h_int
          have h_univ : (RealRMK.rieszMeasure Λ).real Set.univ = 1 := by
            simpa [oneC, measureReal_def] using h_int
          rw [measureReal_def] at h_univ
          exact (ENNReal.toReal_eq_one_iff _).mp h_univ
        regular := RealRMK.regular_rieszMeasure Λ }
    refine ⟨μ, DFunLike.ext _ _ fun f ↦ ?_⟩
    rw [toWeakDual_apply]
    exact RealRMK.integral_rieszMeasure Λ ⟨f, HasCompactSupport.of_compactSpace _⟩

/-- The set `weakStarProbSet G` of regular probability measures in `WeakDual ℝ C(G, ℝ)` is
convex. -/
theorem convex_weakStarProbSet : Convex ℝ (weakStarProbSet G) := by
  intro φ hφ ψ hψ a b ha hb hab
  rw [mem_weakStarProbSet_iff] at hφ hψ ⊢
  refine ⟨fun f hf ↦ ?_, ?_⟩
  · change 0 ≤ a * φ f + b * ψ f
    exact add_nonneg (mul_nonneg ha (hφ.1 f hf)) (mul_nonneg hb (hψ.1 f hf))
  · change a * φ 1 + b * ψ 1 = 1
    rw [hφ.2, hψ.2]
    linarith

/-- The set `weakStarProbSet G` of regular probability measures is weak$^*$ closed in
`WeakDual ℝ C(G, ℝ)`. -/
theorem isClosed_weakStarProbSet : IsClosed (weakStarProbSet G) := by
  have h : weakStarProbSet G =
      (⋂ (f : C(G, ℝ)) (_ : 0 ≤ f), {φ : WeakDual ℝ C(G, ℝ) | 0 ≤ φ f}) ∩
        {φ : WeakDual ℝ C(G, ℝ) | φ 1 = 1} := by
    ext φ
    rw [mem_weakStarProbSet_iff]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [h]
  exact (isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦
    isClosed_le continuous_const (WeakDual.eval_continuous (𝕜 := ℝ) f)).inter
      (isClosed_eq (WeakDual.eval_continuous (𝕜 := ℝ) (1 : C(G, ℝ))) continuous_const)

/-- The set `weakStarProbSet G` of regular probability measures is weak$^*$ compact in
`WeakDual ℝ C(G, ℝ)` by the Banach–Alaoglu theorem. -/
theorem isCompact_weakStarProbSet : IsCompact (weakStarProbSet G) :=
  (WeakDual.isCompact_closedBall 0 1).of_isClosed_subset isClosed_weakStarProbSet
    weakStarProbSet_subset_closedBall

end WeakStarCompactness

section ConvexCombo

private lemma convexComboMeasure_isProb {G : Type*} [TopologicalSpace G] [MeasurableSpace G]
    (μ₁ μ₂ : RegularProbabilityMeasure G)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsProbabilityMeasure (a.toNNReal • μ₁.toMeasure + b.toNNReal • μ₂.toMeasure) := by
  refine ⟨?_⟩
  have hsum : a.toNNReal + b.toNNReal = 1 := NNReal.coe_inj.mp (by
    rw [NNReal.coe_add, Real.coe_toNNReal a ha, Real.coe_toNNReal b hb, hab, NNReal.coe_one])
  rw [FunLike.coe_add, Pi.add_apply, smul_apply, smul_apply,
    μ₁.measure_univ, μ₂.measure_univ, ← add_smul, hsum, one_smul]

private noncomputable def convexComboMeasure {G : Type*} [TopologicalSpace G] [MeasurableSpace G]
    (μ₁ μ₂ : RegularProbabilityMeasure G)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    RegularProbabilityMeasure G where
  toMeasure := a.toNNReal • μ₁.toMeasure + b.toNNReal • μ₂.toMeasure
  isProbabilityMeasure := convexComboMeasure_isProb μ₁ μ₂ ha hb hab
  regular :=
    let _ := convexComboMeasure_isProb μ₁ μ₂ ha hb hab
    { lt_top_of_isCompact K _ := measure_lt_top _ K
      outerRegular := (inferInstance : Measure.OuterRegular _).outerRegular
      innerRegular := Measure.InnerRegularWRT.add (fun _ _ ↦ IsCompact.union)
        Measure.Regular.innerRegular Measure.Regular.innerRegular }

private lemma toMeasure_convexComboMeasure {G : Type*} [TopologicalSpace G] [MeasurableSpace G]
    (μ₁ μ₂ : RegularProbabilityMeasure G)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (convexComboMeasure μ₁ μ₂ a b ha hb hab).toMeasure =
      a.toNNReal • μ₁.toMeasure + b.toNNReal • μ₂.toMeasure := by
  simp [convexComboMeasure]

private lemma toWeakDual_convexComboMeasure {G : Type*} [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace G] (μ₁ μ₂ : RegularProbabilityMeasure G)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    toWeakDual (convexComboMeasure μ₁ μ₂ a b ha hb hab) =
      a • toWeakDual μ₁ + b • toWeakDual μ₂ := by
  refine DFunLike.ext _ _ fun f ↦ ?_
  rw [toWeakDual_apply, toMeasure_convexComboMeasure]
  change (∫ x, f x ∂(a.toNNReal • μ₁.toMeasure + b.toNNReal • μ₂.toMeasure)) =
    a * toWeakDual μ₁ f + b * toWeakDual μ₂ f
  have hf1 : Integrable f (a.toNNReal • μ₁.toMeasure) :=
    (f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).smul_measure ENNReal.coe_ne_top
  have hf2 : Integrable f (b.toNNReal • μ₂.toMeasure) :=
    (f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).smul_measure ENNReal.coe_ne_top
  rw [integral_add_measure hf1 hf2, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure]
  simp only [NNReal.smul_def, Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb,
    smul_eq_mul, toWeakDual_apply]

end ConvexCombo

section ExtremePointsAndKreinMilman

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G]

/-- An embedded regular probability measure `toWeakDual μ` is an extreme point of
`weakStarProbSet G` in `WeakDual ℝ C(G, ℝ)` if and only if `μ` satisfies `IsExtremePoint μ`. -/
theorem mem_extremePoints_weakStarProbSet_iff (μ : RegularProbabilityMeasure G) :
    toWeakDual μ ∈ (weakStarProbSet G).extremePoints ℝ ↔ IsExtremePoint μ := by
  rw [mem_extremePoints]
  constructor
  · rintro ⟨-, h⟩ ν₁ ν₂ t ht0 ht1 hcomb
    have hmem1 : toWeakDual ν₁ ∈ weakStarProbSet G := toWeakDual_mem_weakStarProbSet ν₁
    have hmem2 : toWeakDual ν₂ ∈ weakStarProbSet G := toWeakDual_mem_weakStarProbSet ν₂
    have h1t_nn : (0 : ℝ) ≤ 1 - (t : ℝ) := by
      have : (t : ℝ) < 1 := ht1
      linarith
    have hsum : (t : ℝ) + (1 - (t : ℝ)) = 1 := by ring
    let ρ := convexComboMeasure ν₁ ν₂ (t : ℝ) (1 - (t : ℝ)) ht0.le h1t_nn hsum
    have hρ_eq : ρ = μ := by
      refine RegularProbabilityMeasure.ext ?_
      change (t : ℝ).toNNReal • ν₁.toMeasure + (1 - (t : ℝ)).toNNReal • ν₂.toMeasure =
        μ.toMeasure
      have h1t_eq : (1 - (t : ℝ)).toNNReal = 1 - t := NNReal.coe_inj.mp (by
        rw [Real.coe_toNNReal _ h1t_nn, NNReal.coe_sub ht1.le, NNReal.coe_one])
      rw [Real.toNNReal_coe, h1t_eq, ← hcomb]
    have hseg : toWeakDual μ ∈ openSegment ℝ (toWeakDual ν₁) (toWeakDual ν₂) := by
      refine ⟨(t : ℝ), 1 - (t : ℝ), ht0, sub_pos.mpr ht1, hsum, ?_⟩
      rw [← toWeakDual_convexComboMeasure ν₁ ν₂ (t : ℝ) (1 - (t : ℝ)) ht0.le h1t_nn hsum]
      exact congrArg toWeakDual hρ_eq
    obtain ⟨h1, h2⟩ := h (toWeakDual ν₁) hmem1 (toWeakDual ν₂) hmem2 hseg
    exact ⟨toWeakDual_injective h1, toWeakDual_injective h2⟩
  · intro hμ
    refine ⟨toWeakDual_mem_weakStarProbSet μ, ?_⟩
    rintro φ₁ ⟨ν₁, rfl⟩ φ₂ ⟨ν₂, rfl⟩ ⟨a, b, ha, hb, hab, heq⟩
    set t : ℝ≥0 := a.toNNReal
    have ht0 : 0 < t := by
      change 0 < (a.toNNReal : ℝ)
      rwa [Real.coe_toNNReal a ha.le]
    have ht1 : t < 1 := by
      change (a.toNNReal : ℝ) < 1
      rw [Real.coe_toNNReal a ha.le]
      linarith
    have hρ_toWeak : toWeakDual (convexComboMeasure ν₁ ν₂ a b ha.le hb.le hab) = toWeakDual μ := by
      rw [toWeakDual_convexComboMeasure, heq]
    have hρ_eq : convexComboMeasure ν₁ ν₂ a b ha.le hb.le hab = μ :=
      toWeakDual_injective hρ_toWeak
    have hcomb : μ.toMeasure = t • ν₁.toMeasure + (1 - t) • ν₂.toMeasure := by
      have hb_eq : b.toNNReal = 1 - t := NNReal.coe_inj.mp (by
        rw [Real.coe_toNNReal b hb.le, NNReal.coe_sub ht1.le, NNReal.coe_one]
        change b = 1 - (a.toNNReal : ℝ)
        rw [Real.coe_toNNReal a ha.le]
        linarith)
      have h := congrArg RegularProbabilityMeasure.toMeasure hρ_eq
      rw [toMeasure_convexComboMeasure, hb_eq] at h
      exact h.symm
    obtain ⟨h1, h2⟩ := hμ ν₁ ν₂ t ht0 ht1 hcomb
    exact ⟨congrArg toWeakDual h1, congrArg toWeakDual h2⟩

end ExtremePointsAndKreinMilman

section GroupKreinMilman

private lemma sum_smul_weakDual_apply {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] (s : Finset ι) (w : ι → ℝ) (ψ : ι → WeakDual ℝ E) (f : E) :
    (∑ i ∈ s, w i • ψ i) f = ∑ i ∈ s, w i * ψ i f := by
  classical
  induction s using Finset.induction with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      rfl
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hadd : (w a • ψ a + ∑ i ∈ s, w i • ψ i) f =
          (w a • ψ a) f + (∑ i ∈ s, w i • ψ i) f := rfl
      rw [hadd, ih]
      rfl

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- The extreme points of `weakStarProbSet G` in `WeakDual ℝ C(G, ℝ)` are precisely the Dirac
point masses `weakStarDiracSet G`. -/
theorem extremePoints_weakStarProbSet_eq :
    (weakStarProbSet G).extremePoints ℝ = weakStarDiracSet G := by
  ext φ
  constructor
  · intro hφ
    obtain ⟨μ, rfl⟩ := extremePoints_subset hφ
    rw [mem_extremePoints_weakStarProbSet_iff, isExtremePoint_iff_exists_eq_dirac] at hφ
    obtain ⟨x, rfl⟩ := hφ
    exact dirac_mem_weakStarDiracSet x
  · rintro ⟨x, rfl⟩
    rw [mem_extremePoints_weakStarProbSet_iff, isExtremePoint_iff_exists_eq_dirac]
    exact ⟨x, rfl⟩

/-- The weak$^*$ image of `convDiracSubmonoid G` equals the convex hull of `weakStarDiracSet G`
in `WeakDual ℝ C(G, ℝ)`. -/
theorem image_toWeakDual_convDiracSubmonoid :
    toWeakDual '' (convDiracSubmonoid G : Set (RegularProbabilityMeasure G)) =
      convexHull ℝ (weakStarDiracSet G) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨μ, hμ, rfl⟩
    rw [SetLike.mem_coe, mem_convDiracSubmonoid_iff_exists_finsetSum] at hμ
    obtain ⟨n, w, hw, x, rfl⟩ := hμ
    have heq : toWeakDual (RegularProbabilityMeasure.finsetSum w hw x) =
        ∑ i : Fin n, (w i : ℝ) • toWeakDual (RegularProbabilityMeasure.dirac (x i)) := by
      refine DFunLike.ext _ _ fun f ↦ ?_
      rw [toWeakDual_apply, RegularProbabilityMeasure.integral_finsetSum, sum_smul_weakDual_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_eq_mul, toWeakDual_apply, RegularProbabilityMeasure.toMeasure_dirac',
        integral_dirac]
    rw [heq]
    refine (convex_convexHull ℝ (weakStarDiracSet G)).sum_mem
      (fun i _ ↦ NNReal.coe_nonneg (w i)) ?_ fun i _ ↦
      subset_convexHull ℝ (weakStarDiracSet G) (dirac_mem_weakStarDiracSet (x i))
    have := congrArg NNReal.toReal hw
    simpa using this
  · refine convexHull_min ?_ ?_
    · intro φ hφ
      rw [weakStarDiracSet_def] at hφ
      rcases hφ with ⟨x, rfl⟩
      refine ⟨RegularProbabilityMeasure.dirac x, ⟨{x}, by simp⟩, rfl⟩
    · rintro _ ⟨μ₁, ⟨s₁, hs₁⟩, rfl⟩ _ ⟨μ₂, ⟨s₂, hs₂⟩, rfl⟩ a b ha hb hab
      classical
      let ρ := convexComboMeasure μ₁ μ₂ a b ha hb hab
      have hρ_mem : ρ ∈ convDiracSubmonoid G := by
        refine ⟨s₁ ∪ s₂, RegularProbabilityMeasure.support_subset_of_isClosed
          (s₁ ∪ s₂).finite_toSet.isClosed ?_⟩
        have hcompl1 : μ₁.toMeasure ((s₁ ∪ s₂ : Finset G) : Set G)ᶜ = 0 := by
          refine measure_mono_null (t := μ₁.supportᶜ) (fun y hy hy_supp ↦ hy ?_)
            μ₁.measure_compl_support
          exact Finset.mem_coe.mpr (Finset.mem_union_left s₂ (Finset.mem_coe.mp (hs₁ hy_supp)))
        have hcompl2 : μ₂.toMeasure ((s₁ ∪ s₂ : Finset G) : Set G)ᶜ = 0 := by
          refine measure_mono_null (t := μ₂.supportᶜ) (fun y hy hy_supp ↦ hy ?_)
            μ₂.measure_compl_support
          exact Finset.mem_coe.mpr (Finset.mem_union_right s₁ (Finset.mem_coe.mp (hs₂ hy_supp)))
        have hcompl : ρ.toMeasure ((s₁ ∪ s₂ : Finset G) : Set G)ᶜ = 0 := by
          rw [toMeasure_convexComboMeasure, FunLike.coe_add, Pi.add_apply, smul_apply, smul_apply,
            hcompl1, hcompl2, smul_zero, smul_zero, add_zero]
        exact (prob_compl_eq_zero_iff (s₁ ∪ s₂).finite_toSet.isClosed.measurableSet).mp hcompl
      refine ⟨ρ, hρ_mem, ?_⟩
      exact toWeakDual_convexComboMeasure μ₁ μ₂ a b ha hb hab

/-- By the Krein–Milman theorem, the weak$^*$ closed convex hull of the Dirac point masses
`weakStarDiracSet G` equals `weakStarProbSet G`. -/
theorem closure_convexHull_weakStarDiracSet_eq :
    closure (convexHull ℝ (weakStarDiracSet G)) = weakStarProbSet G := by
  let _ : LocallyConvexSpace ℝ (WeakDual ℝ C(G, ℝ)) :=
    (WeakDual.withSeminorms ℝ C(G, ℝ)).toLocallyConvexSpace
  rw [← extremePoints_weakStarProbSet_eq]
  exact closure_convexHull_extremePoints isCompact_weakStarProbSet convex_weakStarProbSet

/-- The weak$^*$ closure of the embedded convex Dirac submonoid `convDiracSubmonoid G` equals
`weakStarProbSet G`. -/
theorem closure_image_toWeakDual_convDiracSubmonoid :
    closure (toWeakDual '' (convDiracSubmonoid G : Set (RegularProbabilityMeasure G))) =
      weakStarProbSet G := by
  rw [image_toWeakDual_convDiracSubmonoid]
  exact closure_convexHull_weakStarDiracSet_eq

/-- By Wendel's characterization of invertible measures (`IsUnit μ ↔ ∃ x, μ = dirac x`),
`RegularProbabilityMeasure G` is a group (every element is invertible) if and only if `G` is
trivial (`Subsingleton G`). -/
theorem forall_isUnit_iff_subsingleton :
    (∀ μ : RegularProbabilityMeasure G, IsUnit μ) ↔ Subsingleton G := by
  refine ⟨fun hunit ↦ ?_, fun _ μ ↦ ?_⟩
  · by_contra hnt
    rw [not_subsingleton_iff_nontrivial] at hnt
    obtain ⟨x, hx⟩ := exists_ne (1 : G)
    obtain ⟨y, hy⟩ := (RegularProbabilityMeasure.isUnit_iff_exists_eq_dirac _).mp
      (hunit (halfDiracOneAdd x))
    have hsupp := congrArg RegularProbabilityMeasure.support hy
    rw [support_halfDiracOneAdd, RegularProbabilityMeasure.support_dirac] at hsupp
    have h1 : (1 : G) ∈ ({y} : Set G) := hsupp ▸ by simp
    have hx_mem : x ∈ ({y} : Set G) := hsupp ▸ by simp
    rw [Set.mem_singleton_iff] at h1 hx_mem
    exact hx (hx_mem.trans h1.symm)
  · refine (RegularProbabilityMeasure.isUnit_iff_exists_eq_dirac μ).mpr ⟨1, ?_⟩
    exact RegularProbabilityMeasure.eq_dirac_of_support_subset_singleton fun x _ ↦
      Set.mem_singleton_iff.mpr (Subsingleton.elim x 1)

end GroupKreinMilman

end Papers.arxiv_2204_09478
