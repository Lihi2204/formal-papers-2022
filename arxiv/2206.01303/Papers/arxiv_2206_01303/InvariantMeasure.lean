module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel A. Hokamp, "Spaces of Bounded
   Measurable Functions Invariant Under a Group Action", arXiv:2206.01303 (v1),
   https://arxiv.org/abs/2206.01303. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Papers.arxiv_2206_01303.ActionInvariance
public import TauCeti.RepresentationTheory.Compact.Haar

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Unique Invariant Borel Probability Measure and Isometric Group Actions on `L^p(μ)`

This module formalizes Weil's unique `G`-invariant regular Borel probability measure on a compact
homogeneous space `X`, its characterization via Borel set invariance, the isometric precomposition
operators `L_α` on `Lp E p μ` (`1 ≤ p ≤ ∞`), Hölder duality switching, and orbit continuity in
`Lp ℂ p μ` (`1 ≤ p < ∞`) from Samuel A. Hokamp, *Spaces of Bounded Measurable Functions Invariant
Under a Group Action* (`arXiv:2206.01303v1`), Sections 2, 3, and 5.

## Main declarations

- `Papers.arxiv_2206_01303.haarOrbitFunctional`,
  `Papers.arxiv_2206_01303.haarOrbitMeasure`,
  `Papers.arxiv_2206_01303.existsUnique_regular_isProbabilityMeasure_forall_integral_precomp_smul`
  Weil's unique `G`-invariant regular Borel probability measure on `X`.
- `Papers.arxiv_2206_01303.smulInvariantMeasure_iff_forall_integral_precomp_smul`,
  `Papers.arxiv_2206_01303.forall_measure_smul_eq_iff_forall_integral_precomp_smul`:
  equivalence between integral invariance on `C(X, ℂ)` and Borel set invariance `μ (α • E) = μ E`.
- `Papers.arxiv_2206_01303.integral_eq_integral_haarProb_orbit_real`,
  `Papers.arxiv_2206_01303.integral_eq_integral_haarProb_orbit_complex`,
  `Papers.arxiv_2206_01303.exists_continuous_bump_nhds_one`: orbit-average integral formulas and
  continuous unit-mass bump functions around `1 : G`.
- `Papers.arxiv_2206_01303.LpSpace.precompSMul`,
  `Papers.arxiv_2206_01303.LpSpace.integral_precompSMul_mul_eq`,
  `Papers.arxiv_2206_01303.LpSpace.IsActionInvariant`,
  `Papers.arxiv_2206_01303.LpSpace.IsActionInvariant.topologicalClosure`,
  `Papers.arxiv_2206_01303.LpSpace.continuous_precompSMul`: bijective linear isometries on
  `Lp E p μ`, Hölder duality switching across conjugate pairs, `G`-invariance of `Lp` closures,
  and strong orbit continuity for `1 ≤ p < ∞`.

## Source correspondence

- Standing invariant probability measure Eq. (2.1) (`main.tex:115-120`):
  `haarOrbitMeasure`, `integral_precomp_smul_haarOrbitMeasure`,
  `eq_haarOrbitMeasure_of_regular_isProbabilityMeasure`,
  `existsUnique_regular_isProbabilityMeasure_forall_integral_precomp_smul`,
  `integral_eq_integral_haarProb_orbit_real`, `integral_eq_integral_haarProb_orbit_complex`.
- Remark 2.2 (`main.tex:132-134`): `LpSpace.integrable_precompSMul_mul`,
  `LpSpace.integral_precompSMul_mul_eq`.
- Remark 2.5 (`main.tex:163-165`):
  `smulInvariantMeasure_iff_forall_integral_precomp_smul`,
  `forall_measure_smul_eq_iff_forall_integral_precomp_smul`, `MemLp.precomp_smul`,
  `LpSpace.integral_precompSMul_eq`, `LpSpace.IsActionInvariant.top`.
- Theorem 3.1 (`main.tex:285-293`, `L^p` case): `LpSpace.precompSMul`.
- Corollary 3.2 (`main.tex:295-297`, `L^p` case):
  `LpSpace.IsActionInvariantSet.closure`, `LpSpace.IsActionInvariant.topologicalClosure`.
- Section 5 (`main.tex:389`, citing Lemma 6.2 of Hokamp, `arXiv:2110.12060`):
  `LpSpace.continuous_precompSMul`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2206_01303

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal CompactlySupported InnerProductSpace Topology

private theorem integrable_of_compact_continuous {α E : Type*} [TopologicalSpace α]
    [CompactSpace α] [MeasurableSpace α] [OpensMeasurableSpace α] [NormedAddCommGroup E]
    {ν : Measure α} [IsFiniteMeasureOnCompacts ν] {f : α → E} (hf : Continuous f) :
    Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-! ### Weil's invariant Borel probability measure, Borel set invariance, and bump functions -/

private theorem orbit_haarProb_integral_indep (G X : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [MulAction G X] [MulAction.IsPretransitive G X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : C(X, E)) (x y : X) :
    ∫ α : G, f (α • x) ∂TauCeti.haarProb G = ∫ α : G, f (α • y) ∂TauCeti.haarProb G := by
  obtain ⟨β, rfl⟩ := MulAction.exists_smul_eq G x y
  symm
  simpa [mul_smul] using
    (measurePreserving_mul_right (TauCeti.haarProb G) β).integral_comp
      (Homeomorph.mulRight β).measurableEmbedding (fun α : G ↦ f (α • x))

section HaarOrbitMeasureDef

variable (G X : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [Nonempty X] [MulAction G X] [ContinuousSMul G X]

/-- Positive linear functional `f ↦ ∫ α : G, f (α • x₀) ∂haarProb G` on `C_c(X, ℝ)`, equipping `G`
internally with its Borel `σ`-algebra. -/
@[expose, nolint defsWithUnderscore] noncomputable def haarOrbitFunctional : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let x₀ : X := Classical.arbitrary X
  { toFun := fun f ↦ ∫ α : G, f (α • x₀) ∂TauCeti.haarProb G
    map_add' := fun f g ↦ integral_add
      ((f.continuous.comp (continuous_id.smul continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((g.continuous.comp (continuous_id.smul continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    map_smul' := fun c f ↦ integral_smul c (fun α : G ↦ f (α • x₀))
    monotone' := fun f g hfg ↦ integral_mono
      ((f.continuous.comp (continuous_id.smul continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((g.continuous.comp (continuous_id.smul continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (fun α ↦ hfg (α • x₀)) }

/-- Unfolding equation for `haarOrbitFunctional`. -/
theorem haarOrbitFunctional_def (f : C_c(X, ℝ)) : haarOrbitFunctional G X f =
    let _ : MeasurableSpace G := borel G; have _ : BorelSpace G := ⟨rfl⟩
    ∫ α : G, f (α • Classical.arbitrary X) ∂TauCeti.haarProb G := rfl

@[simp, grind =] theorem haarOrbitFunctional_apply (f : C_c(X, ℝ)) :
    haarOrbitFunctional G X f =
      let _ : MeasurableSpace G := borel G; have _ : BorelSpace G := ⟨rfl⟩
      ∫ α : G, f (α • Classical.arbitrary X) ∂TauCeti.haarProb G := by
  rw [haarOrbitFunctional_def]

variable [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- Weil's `G`-invariant regular Borel probability measure on a nonempty compact Hausdorff space
`X` acted upon continuously by a compact group `G`, constructed as the Riesz–Markov–Kakutani
measure of `haarOrbitFunctional G X`. -/
@[expose, nolint defsWithUnderscore] noncomputable def haarOrbitMeasure : Measure X :=
  RealRMK.rieszMeasure (haarOrbitFunctional G X)

/-- Unfolding equation for `haarOrbitMeasure`. -/
theorem haarOrbitMeasure_def :
    haarOrbitMeasure G X = RealRMK.rieszMeasure (haarOrbitFunctional G X) := rfl

/-- Regularity of `haarOrbitMeasure G X`. -/
instance instRegularHaarOrbitMeasure : (haarOrbitMeasure G X).Regular := by
  rw [haarOrbitMeasure_def]; infer_instance

/-- `haarOrbitMeasure G X` is a probability measure. -/
instance instIsProbabilityMeasureHaarOrbitMeasure :
    IsProbabilityMeasure (haarOrbitMeasure G X) := by
  let _ : MeasurableSpace G := borel G; have _ : BorelSpace G := ⟨rfl⟩
  have : IsFiniteMeasure (haarOrbitMeasure G X) := by rw [haarOrbitMeasure_def]; infer_instance
  refine ⟨?_⟩
  let oneCc : C_c(X, ℝ) := ⟨ContinuousMap.const X (1 : ℝ), HasCompactSupport.of_compactSpace _⟩
  have hrmk : ∫ y : X, oneCc y ∂haarOrbitMeasure G X = haarOrbitFunctional G X oneCc :=
    RealRMK.integral_rieszMeasure (haarOrbitFunctional G X) oneCc
  have hint : ∫ y : X, (1 : ℝ) ∂haarOrbitMeasure G X = 1 := by
    simpa [oneCc, haarOrbitFunctional_apply] using hrmk
  rw [integral_const, Measure.real, smul_eq_mul, mul_one] at hint
  exact (ENNReal.toReal_eq_one_iff _).mp hint

private theorem integral_haarOrbitMeasure_eq_basepoint_real (f : C(X, ℝ)) :
    ∫ y, f y ∂haarOrbitMeasure G X =
      let _ : MeasurableSpace G := borel G; have _ : BorelSpace G := ⟨rfl⟩
      ∫ α : G, f (α • Classical.arbitrary X) ∂TauCeti.haarProb G :=
  RealRMK.integral_rieszMeasure (haarOrbitFunctional G X) ⟨f, HasCompactSupport.of_compactSpace f⟩

private theorem integral_haarOrbitMeasure_eq_basepoint_complex (f : C(X, ℂ)) :
    ∫ y, f y ∂haarOrbitMeasure G X =
      let _ : MeasurableSpace G := borel G
      have _ : BorelSpace G := ⟨rfl⟩
      ∫ α : G, f (α • Classical.arbitrary X) ∂TauCeti.haarProb G := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let x₀ : X := Classical.arbitrary X
  have hre := integral_haarOrbitMeasure_eq_basepoint_real G X
    ⟨fun y ↦ (f y).re, Complex.continuous_re.comp f.continuous⟩
  have him := integral_haarOrbitMeasure_eq_basepoint_real G X
    ⟨fun y ↦ (f y).im, Complex.continuous_im.comp f.continuous⟩
  have hintX : Integrable f (haarOrbitMeasure G X) :=
    integrable_of_compact_continuous f.continuous
  have hintG : Integrable (fun α : G ↦ f (α • x₀)) (TauCeti.haarProb G) :=
    integrable_of_compact_continuous (f.continuous.comp (continuous_id.smul continuous_const))
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hintX,
      ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hintG]; exact hre
  · rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hintX,
      ← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hintG]; exact him

/-- Integral `G`-invariance of `haarOrbitMeasure G X` on continuous complex-valued functions:
`∫ x, f x ∂haarOrbitMeasure G X = ∫ x, f (α • x) ∂haarOrbitMeasure G X`. -/
theorem integral_precomp_smul_haarOrbitMeasure (f : C(X, ℂ)) (α : G) :
    ∫ x, f x ∂haarOrbitMeasure G X = ∫ x, f (α • x) ∂haarOrbitMeasure G X := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let x₀ : X := Classical.arbitrary X
  change ∫ x, f x ∂haarOrbitMeasure G X =
    ∫ x, ContinuousFn.precompSMul (𝕜 := ℂ) α f x ∂haarOrbitMeasure G X
  rw [integral_haarOrbitMeasure_eq_basepoint_complex G X f,
    integral_haarOrbitMeasure_eq_basepoint_complex G X (ContinuousFn.precompSMul (𝕜 := ℂ) α f)]
  symm
  simpa [mul_smul] using
    (measurePreserving_mul_left (TauCeti.haarProb G) α).integral_comp
      (Homeomorph.mulLeft α).measurableEmbedding (fun γ : G ↦ f (γ • x₀))

end HaarOrbitMeasureDef

section RegularInvarianceEquiv

variable {G X : Type*} [Group G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- For a regular Borel measure `μ` on a compact Hausdorff space `X` with a continuous `G`-action,
`SMulInvariantMeasure G X μ` is equivalent to integral invariance on `C(X, ℂ)`. -/
theorem smulInvariantMeasure_iff_forall_integral_precomp_smul (μ : Measure X) [μ.Regular] :
    SMulInvariantMeasure G X μ ↔
      ∀ (f : C(X, ℂ)) (α : G), ∫ x, f x ∂μ = ∫ x, f (α • x) ∂μ := by
  refine ⟨fun _ f α ↦ ((measurePreserving_smul α μ).integral_comp
    (Homeomorph.smul α).measurableEmbedding f).symm, fun hint ↦ ?_⟩
  have hmap : ∀ α : G, Measure.map (fun x : X ↦ α • x) μ = μ := fun α ↦ by
    have : (Measure.map (fun x : X ↦ α • x) μ).Regular := Measure.Regular.map (Homeomorph.smul α)
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro g
    have hmap_int : ∫ x, g x ∂Measure.map (fun x : X ↦ α • x) μ = ∫ x, g (α • x) ∂μ :=
      integral_map (measurable_const_smul α).aemeasurable g.continuous.aestronglyMeasurable
    rw [hmap_int]
    let gC : C(X, ℂ) := ⟨fun x ↦ (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
    have hC := (congrArg Complex.re (hint gC α)).symm
    have hint1 : Integrable (fun x ↦ gC (α • x)) μ :=
      integrable_of_compact_continuous (gC.continuous.comp (continuous_const_smul α))
    have hint2 : Integrable gC μ := integrable_of_compact_continuous gC.continuous
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint1,
      ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint2] at hC
    exact hC
  exact ⟨fun α s hs ↦ by rw [← Measure.map_apply (measurable_const_smul α) hs, hmap α]⟩

/-- For a regular Borel measure `μ` on a compact Hausdorff space `X` with a continuous `G`-action,
Borel set invariance `μ ((α • ·) '' E) = μ E` for all measurable `E ⊆ X` and `α : G` is equivalent
to integral invariance on `C(X, ℂ)`. -/
theorem forall_measure_smul_eq_iff_forall_integral_precomp_smul (μ : Measure X) [μ.Regular] :
    (∀ E : Set X, MeasurableSet E → ∀ α : G, μ ((α • ·) '' E) = μ E) ↔
      ∀ (f : C(X, ℂ)) (α : G), ∫ x, f x ∂μ = ∫ x, f (α • x) ∂μ := by
  rw [← smulInvariantMeasure_iff_forall_integral_precomp_smul]
  refine ⟨fun h ↦ ⟨fun α s hs ↦ by simpa [Set.image_smul, Set.preimage_smul] using h s hs α⁻¹⟩,
    fun _ E _ α ↦ by simp [Set.image_smul]⟩

end RegularInvarianceEquiv

/-- `haarOrbitMeasure G X` is `G`-invariant as a Borel measure (`SMulInvariantMeasure`). -/
instance instSMulInvariantMeasureHaarOrbitMeasure (G X : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X] [MulAction G X] [ContinuousSMul G X] :
    SMulInvariantMeasure G X (haarOrbitMeasure G X) :=
  (smulInvariantMeasure_iff_forall_integral_precomp_smul (haarOrbitMeasure G X)).mpr
    (integral_precomp_smul_haarOrbitMeasure G X)

/-- Every regular `G`-invariant Borel probability measure on `X` under a continuous pretransitive
action assigns strictly positive measure to every nonempty open set (`IsOpenPosMeasure`). -/
theorem isOpenPosMeasure_of_regular_smulInvariantMeasure (G : Type*) [Group G] {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [MulAction.IsPretransitive G X] (μ : Measure X) [IsProbabilityMeasure μ] [μ.Regular]
    [SMulInvariantMeasure G X μ] : μ.IsOpenPosMeasure :=
  ⟨fun _ hU hne ↦
    (measure_isOpen_pos_of_smulInvariant_of_ne_zero G (IsProbabilityMeasure.ne_zero μ) hU hne).ne'⟩

/-- Under a continuous pretransitive action, `haarOrbitMeasure G X` is strictly positive on
nonempty open sets. -/
instance instIsOpenPosMeasureHaarOrbitMeasure (G X : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X] [MulAction G X] [ContinuousSMul G X]
    [MulAction.IsPretransitive G X] : (haarOrbitMeasure G X).IsOpenPosMeasure :=
  isOpenPosMeasure_of_regular_smulInvariantMeasure G (haarOrbitMeasure G X)

/-- Any regular `G`-invariant Borel probability measure `μ` on a nonempty compact Hausdorff
`G`-homogeneous space `X` coincides with `haarOrbitMeasure G X`. -/
theorem eq_haarOrbitMeasure_of_regular_isProbabilityMeasure (G : Type*) {X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    [MulAction G X] [ContinuousSMul G X] [MulAction.IsPretransitive G X]
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.Regular] [SMulInvariantMeasure G X μ] :
    μ = haarOrbitMeasure G X := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let x₀ : X := Classical.arbitrary X
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  change ∫ x, f.toContinuousMap x ∂μ = ∫ x, f.toContinuousMap x ∂haarOrbitMeasure G X
  rw [integral_haarOrbitMeasure_eq_basepoint_real G X f.toContinuousMap]
  have hint_boch : Integrable
      (fun α : G ↦ ContinuousFn.precompSMul (𝕜 := ℝ) α f.toContinuousMap) (TauCeti.haarProb G) :=
    integrable_of_compact_continuous (ContinuousFn.continuous_precompSMul f.toContinuousMap)
  let H : C(X, ℝ) :=
    ∫ α : G, ContinuousFn.precompSMul (𝕜 := ℝ) α f.toContinuousMap ∂TauCeti.haarProb G
  have hH_eval : ∀ y : X, H y = ∫ α : G, f (α • y) ∂TauCeti.haarProb G := fun y ↦ by
    simpa [H] using
      (ContinuousLinearMap.integral_comp_comm (ContinuousMap.evalCLM ℝ y) hint_boch).symm
  have hH_const : ∀ y : X, H y = H x₀ := fun y ↦ by
    rw [hH_eval y, hH_eval x₀]
    exact orbit_haarProb_integral_indep G X f.toContinuousMap y x₀
  let intCLM : C(X, ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ y, g y ∂μ
      map_add' := fun g₁ g₂ ↦
        integral_add (integrable_of_compact_continuous g₁.continuous)
          (integrable_of_compact_continuous g₂.continuous)
      map_smul' := fun c g ↦ integral_smul c g } 1
    (fun g ↦ by
      refine (norm_integral_le_integral_norm _).trans ((integral_mono
        (integrable_of_compact_continuous g.continuous.norm) (integrable_const ‖g‖)
        (ContinuousMap.norm_coe_le_norm g)).trans_eq ?_); simp)
  have h1 : intCLM H = ∫ y, f y ∂μ := by
    rw [← ContinuousLinearMap.integral_comp_comm intCLM hint_boch]
    have hint_inv : ∀ α : G, intCLM (ContinuousFn.precompSMul (𝕜 := ℝ) α f.toContinuousMap) =
        ∫ y, f y ∂μ := fun α ↦
      (measurePreserving_smul α μ).integral_comp (Homeomorph.smul α).measurableEmbedding f
    simp [hint_inv]
  have h2 : intCLM H = H x₀ := by change ∫ y, H y ∂μ = H x₀; simp_rw [hH_const]; simp
  exact h1.symm.trans (h2.trans (hH_eval x₀))

/-- **Weil's Existence and Uniqueness Theorem**: on a nonempty compact Hausdorff space `X` acted on
continuously and transitively by a compact group `G`, there exists a unique regular Borel
probability measure `μ` on `X` satisfying `∫ x, f x ∂μ = ∫ x, f (α • x) ∂μ` for all
`f : C(X, ℂ)` and `α : G`. -/
theorem existsUnique_regular_isProbabilityMeasure_forall_integral_precomp_smul (G X : Type*)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [Nonempty X] [MulAction G X] [ContinuousSMul G X] [MulAction.IsPretransitive G X] :
    ∃! μ : Measure X, μ.Regular ∧ IsProbabilityMeasure μ ∧
      ∀ (f : C(X, ℂ)) (α : G), ∫ x, f x ∂μ = ∫ x, f (α • x) ∂μ := by
  refine ⟨haarOrbitMeasure G X,
    ⟨inferInstance, inferInstance, integral_precomp_smul_haarOrbitMeasure G X⟩, ?_⟩
  rintro ν ⟨hreg, hprob, hint⟩
  have hinv : SMulInvariantMeasure G X ν :=
    (smulInvariantMeasure_iff_forall_integral_precomp_smul ν).mpr hint
  exact eq_haarOrbitMeasure_of_regular_isProbabilityMeasure G ν

section OrbitMasterIdentity

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
  [MulAction.IsPretransitive G X]

/-- For any regular `G`-invariant Borel probability measure `μ` on a compact Hausdorff
`G`-homogeneous space `X`, any `f : C(X, ℝ)`, and any `x : X`,
`∫ y, f y ∂μ = ∫ α : G, f (α • x) ∂TauCeti.haarProb G`. -/
theorem integral_eq_integral_haarProb_orbit_real
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.Regular] [SMulInvariantMeasure G X μ]
    (f : C(X, ℝ)) (x : X) :
    ∫ y, f y ∂μ = ∫ α : G, f (α • x) ∂TauCeti.haarProb G := by
  have : Nonempty X := ⟨x⟩
  have hborel : ‹MeasurableSpace G› = borel G := BorelSpace.measurable_eq; subst hborel
  let _ : MeasurableSpace G := borel G; have _ : BorelSpace G := ⟨rfl⟩
  rw [eq_haarOrbitMeasure_of_regular_isProbabilityMeasure G μ,
    integral_haarOrbitMeasure_eq_basepoint_real G X f]
  exact orbit_haarProb_integral_indep G X f (Classical.arbitrary X) x

/-- For any regular `G`-invariant Borel probability measure `μ` on a compact Hausdorff
`G`-homogeneous space `X`, any `f : C(X, ℂ)`, and any `x : X`,
`∫ y, f y ∂μ = ∫ α : G, f (α • x) ∂TauCeti.haarProb G`. -/
theorem integral_eq_integral_haarProb_orbit_complex
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.Regular] [SMulInvariantMeasure G X μ]
    (f : C(X, ℂ)) (x : X) :
    ∫ y, f y ∂μ = ∫ α : G, f (α • x) ∂TauCeti.haarProb G := by
  have : Nonempty X := ⟨x⟩
  have hborel : ‹MeasurableSpace G› = borel G := BorelSpace.measurable_eq; subst hborel
  let _ : MeasurableSpace G := borel G; have _ : BorelSpace G := ⟨rfl⟩
  rw [eq_haarOrbitMeasure_of_regular_isProbabilityMeasure G μ,
    integral_haarOrbitMeasure_eq_basepoint_complex G X f]
  exact orbit_haarProb_integral_indep G X f (Classical.arbitrary X) x

end OrbitMasterIdentity

/-- Existence of a continuous nonnegative unit-mass bump function on a compact group `G` supported
inside any prescribed neighborhood `N ∈ 𝓝 (1 : G)`. -/
theorem exists_continuous_bump_nhds_one {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {N : Set G} (hN : N ∈ 𝓝 (1 : G)) :
    ∃ ψ : C(G, ℝ), (∀ α, 0 ≤ ψ α) ∧ (∀ α ∉ N, ψ α = 0) ∧
      ∫ α, ψ α ∂TauCeti.haarProb G = 1 := by
  obtain ⟨U, hUN, hUopen, h1U⟩ := mem_nhds_iff.mp hN
  obtain ⟨φ, hφ1, hφ0, -, hφIcc⟩ :=
    exists_continuous_one_zero_of_isCompact (X := G) isCompact_singleton hUopen.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr (singleton_subset_iff.mpr h1U))
  have hpos : 0 < ∫ α, φ α ∂TauCeti.haarProb G := by
    rw [integral_pos_iff_support_of_nonneg (fun α ↦ (hφIcc α).1)
      (integrable_of_compact_continuous φ.continuous)]
    exact IsOpen.measure_pos (TauCeti.haarProb G) φ.continuous.isOpen_support
      ⟨1, by simp [hφ1 rfl]⟩
  let c : ℝ := (∫ α, φ α ∂TauCeti.haarProb G)⁻¹
  refine ⟨c • φ, fun α ↦ mul_nonneg (inv_pos.mpr hpos).le (hφIcc α).1,
    fun α hα ↦ by simp [hφ0 fun h ↦ hα (hUN h)], ?_⟩
  change ∫ α, c * φ α ∂TauCeti.haarProb G = 1
  rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']

/-! ### `L^p(μ)` isometric group action, Hölder switching, and `G`-invariant closures -/

/-- Precomposition with a measure-preserving group action preserves `MemLp` for all `0 ≤ p ≤ ∞`. -/
theorem memLp_precomp_smul {G X E : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
    [MeasurableConstSMul G X] [NormedAddCommGroup E] {f : X → E} {p : ℝ≥0∞} {μ : Measure X}
    [SMulInvariantMeasure G X μ] (hf : MemLp f p μ) (α : G) :
    MemLp (fun x ↦ f (α • x)) p μ :=
  hf.comp_measurePreserving (measurePreserving_smul α μ)

namespace LpSpace

section LpPrecompSMul

variable {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]
  {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure X) [SMulInvariantMeasure G X μ]

/-- Precomposition `f ↦ f ∘ (α • ·)` as a `𝕜`-linear isometric equivalence on `Lp E p μ` for all
`1 ≤ p ≤ ∞`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def precompSMul (α : G) : Lp E p μ ≃ₗᵢ[𝕜] Lp E p μ :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun f ↦ Lp.compMeasurePreserving (fun x ↦ α • x) (measurePreserving_smul α μ) f
      invFun := fun f ↦ Lp.compMeasurePreserving (fun x ↦ α⁻¹ • x) (measurePreserving_smul α⁻¹ μ) f
      left_inv := fun f ↦ by
        dsimp only; rw [← Lp.compMeasurePreserving_comp_apply]
        have hid : (fun x : X ↦ α • x) ∘ (fun x : X ↦ α⁻¹ • x) = id := by ext x; simp
        simp [hid]
      right_inv := fun f ↦ by
        dsimp only; rw [← Lp.compMeasurePreserving_comp_apply]
        have hid : (fun x : X ↦ α⁻¹ • x) ∘ (fun x : X ↦ α • x) = id := by ext x; simp
        simp [hid]
      map_add' := fun f g ↦ map_add _ f g
      map_smul' := by rintro c ⟨⟨_⟩, _⟩; rfl }
    (fun f ↦ (Lp.norm_compMeasurePreserving f (measurePreserving_smul α μ)).le)
    (fun f ↦ (Lp.norm_compMeasurePreserving f (measurePreserving_smul α⁻¹ μ)).le)

/-- Unfolding equation for `LpSpace.precompSMul`. -/
theorem precompSMul_def (α : G) (f : Lp E p μ) :
    precompSMul (𝕜 := 𝕜) p μ α f =
      Lp.compMeasurePreserving (fun x ↦ α • x) (measurePreserving_smul α μ) f := rfl

/-- Pointwise a.e. evaluation of `LpSpace.precompSMul`. -/
theorem coeFn_precompSMul (α : G) (f : Lp E p μ) :
    (precompSMul (𝕜 := 𝕜) p μ α f : X → E) =ᵐ[μ] fun x ↦ f (α • x) := by
  rw [precompSMul_def]
  exact Lp.coeFn_compMeasurePreserving f (measurePreserving_smul α μ)

@[simp] theorem precompSMul_symm (α : G) :
    (precompSMul p μ α : Lp E p μ ≃ₗᵢ[𝕜] Lp E p μ).symm = precompSMul p μ α⁻¹ := by ext : 1; rfl

@[simp] theorem precompSMul_one (f : Lp E p μ) : precompSMul (𝕜 := 𝕜) p μ (1 : G) f = f := by
  apply Lp.ext
  filter_upwards [coeFn_precompSMul (𝕜 := 𝕜) p μ (1 : G) f] with x hx; simpa using hx

/-- Contravariant group composition law `precompSMul (α * β) = precompSMul β ∘ precompSMul α`. -/
theorem precompSMul_mul (α β : G) (f : Lp E p μ) :
    precompSMul (𝕜 := 𝕜) p μ (α * β) f =
      precompSMul (𝕜 := 𝕜) p μ β (precompSMul (𝕜 := 𝕜) p μ α f) := by
  apply Lp.ext
  filter_upwards [coeFn_precompSMul (𝕜 := 𝕜) p μ (α * β) f,
    coeFn_precompSMul (𝕜 := 𝕜) p μ β (precompSMul (𝕜 := 𝕜) p μ α f),
    (measurePreserving_smul β μ).quasiMeasurePreserving.ae_eq_comp
      (coeFn_precompSMul (𝕜 := 𝕜) p μ α f)] with x h1 h2 h3
  rw [h1, h2]; simpa [Function.comp_apply, mul_smul] using h3.symm

@[simp] theorem precompSMul_inv_precompSMul (α : G) (f : Lp E p μ) :
    precompSMul (𝕜 := 𝕜) p μ α⁻¹ (precompSMul (𝕜 := 𝕜) p μ α f) = f := by
  rw [← precompSMul_mul, mul_inv_cancel, precompSMul_one]

@[simp] theorem precompSMul_precompSMul_inv (α : G) (f : Lp E p μ) :
    precompSMul (𝕜 := 𝕜) p μ α (precompSMul (𝕜 := 𝕜) p μ α⁻¹ f) = f := by
  rw [← precompSMul_mul, inv_mul_cancel, precompSMul_one]

/-- `LpSpace.precompSMul p μ α` preserves the `Lp` norm. -/
theorem norm_precompSMul (α : G) (f : Lp E p μ) : ‖precompSMul (𝕜 := 𝕜) p μ α f‖ = ‖f‖ :=
  (precompSMul (𝕜 := 𝕜) p μ α).norm_map f

end LpPrecompSMul

section LpAction

variable {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]

/-- Adjointness of `precompSMul 2 μ α` with respect to the `L^2(μ)` inner product:
`⟪g, precompSMul 2 μ α f⟫_ℂ = ⟪precompSMul 2 μ α⁻¹ g, f⟫_ℂ`. -/
theorem inner_precompSMul_right (μ : Measure X) [SMulInvariantMeasure G X μ]
    (α : G) (g f : Lp ℂ 2 μ) :
    ⟪g, precompSMul (𝕜 := ℂ) 2 μ α f⟫_ℂ = ⟪precompSMul (𝕜 := ℂ) 2 μ α⁻¹ g, f⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  have h1 : (fun x ↦ ⟪(g : X → ℂ) x, (precompSMul (𝕜 := ℂ) 2 μ α f : X → ℂ) x⟫_ℂ) =ᵐ[μ]
      fun x ↦ ⟪(g : X → ℂ) x, (f : X → ℂ) (α • x)⟫_ℂ := by
    filter_upwards [coeFn_precompSMul (𝕜 := ℂ) 2 μ α f] with x hx; rw [hx]
  have h2 : (fun x ↦ ⟪(precompSMul (𝕜 := ℂ) 2 μ α⁻¹ g : X → ℂ) x, (f : X → ℂ) x⟫_ℂ) =ᵐ[μ]
      fun x ↦ ⟪(g : X → ℂ) (α⁻¹ • x), (f : X → ℂ) x⟫_ℂ := by
    filter_upwards [coeFn_precompSMul (𝕜 := ℂ) 2 μ α⁻¹ g] with x hx; rw [hx]
  rw [integral_congr_ae h1, integral_congr_ae h2]; symm
  simpa [smul_inv_smul] using
    (measurePreserving_smul α⁻¹ μ).integral_comp (MeasurableEquiv.smul α⁻¹).measurableEmbedding
      (fun x ↦ ⟪(g : X → ℂ) x, (f : X → ℂ) (α • x)⟫_ℂ)

/-- Integral invariance `∫ x, f x ∂μ = ∫ x, (precompSMul p μ α f) x ∂μ` for every `f ∈ Lp ℂ p μ`
(`1 ≤ p ≤ ∞`) on a `G`-invariant measure space. -/
theorem integral_precompSMul_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (μ : Measure X)
    [SMulInvariantMeasure G X μ] (f : Lp ℂ p μ) (α : G) :
    ∫ x, (f : X → ℂ) x ∂μ = ∫ x, (precompSMul (𝕜 := ℂ) p μ α f : X → ℂ) x ∂μ := by
  rw [integral_congr_ae (coeFn_precompSMul (𝕜 := ℂ) p μ α f)]
  exact ((measurePreserving_smul α μ).integral_comp
    (MeasurableEquiv.smul α).measurableEmbedding f).symm

/-- For Hölder conjugate exponents `p` and `q` (`[p.HolderConjugate q]`), the product
`(precompSMul p μ α f) * g` is `μ`-integrable for all `f ∈ Lp ℂ p μ` and `g ∈ Lp ℂ q μ`. -/
theorem integrable_precompSMul_mul {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]
    (μ : Measure X) [SMulInvariantMeasure G X μ] (α : G) (f : Lp ℂ p μ) (g : Lp ℂ q μ) :
    Integrable (fun x ↦ (precompSMul (𝕜 := ℂ) p μ α f : X → ℂ) x * (g : X → ℂ) x) μ := by
  let B : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.mul ℂ ℂ
  exact (memLp_one_iff_integrable.mp (Lp.memLp (B.holder 1 (precompSMul (𝕜 := ℂ) p μ α f) g))).congr
    (ContinuousLinearMap.coeFn_holder B (precompSMul (𝕜 := ℂ) p μ α f) g)

/-- **Hölder Duality Switching Formula**: for all Hölder conjugate exponents `p` and `q`
(`[p.HolderConjugate q]`, including `(∞, 1)` and `(1, ∞)`), `f ∈ Lp ℂ p μ`, `g ∈ Lp ℂ q μ`, and
`α : G`, `∫ (f ∘ φ_α) · g dμ = ∫ f · (g ∘ φ_{α⁻¹}) dμ`. -/
theorem integral_precompSMul_mul_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (μ : Measure X) [SMulInvariantMeasure G X μ]
    (α : G) (f : Lp ℂ p μ) (g : Lp ℂ q μ) :
    ∫ x, (precompSMul (𝕜 := ℂ) p μ α f : X → ℂ) x * (g : X → ℂ) x ∂μ =
      ∫ x, (f : X → ℂ) x * (precompSMul (𝕜 := ℂ) q μ α⁻¹ g : X → ℂ) x ∂μ := by
  let B : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.mul ℂ ℂ
  have hprod : B.holder 1 (precompSMul (𝕜 := ℂ) p μ α f) g =
      precompSMul (𝕜 := ℂ) 1 μ α (B.holder 1 f (precompSMul (𝕜 := ℂ) q μ α⁻¹ g)) := by
    apply Lp.ext
    filter_upwards [B.coeFn_holder (r := 1) (precompSMul (𝕜 := ℂ) p μ α f) g,
      coeFn_precompSMul (𝕜 := ℂ) p μ α f,
      coeFn_precompSMul (𝕜 := ℂ) 1 μ α (B.holder 1 f (precompSMul (𝕜 := ℂ) q μ α⁻¹ g)),
      (measurePreserving_smul α μ).quasiMeasurePreserving.ae_eq_comp
        (B.coeFn_holder (r := 1) f (precompSMul (𝕜 := ℂ) q μ α⁻¹ g)),
      (measurePreserving_smul α μ).quasiMeasurePreserving.ae_eq_comp
        (coeFn_precompSMul (𝕜 := ℂ) q μ α⁻¹ g)] with x h1 h2 h3 h4 h5
    have h4' : (B.holder 1 f (precompSMul (𝕜 := ℂ) q μ α⁻¹ g) : X → ℂ) (α • x) =
        (f : X → ℂ) (α • x) * (precompSMul (𝕜 := ℂ) q μ α⁻¹ g : X → ℂ) (α • x) := h4
    have h5' : (precompSMul (𝕜 := ℂ) q μ α⁻¹ g : X → ℂ) (α • x) = (g : X → ℂ) x := by
      simpa [Function.comp_apply, inv_smul_smul] using h5
    rw [h1, h3, h4', h5', ContinuousLinearMap.mul_apply', h2]
  calc
    ∫ x, (precompSMul (𝕜 := ℂ) p μ α f : X → ℂ) x * (g : X → ℂ) x ∂μ
        = ∫ x, (B.holder 1 (precompSMul (𝕜 := ℂ) p μ α f) g : X → ℂ) x ∂μ :=
      (integral_congr_ae (B.coeFn_holder (r := 1) (precompSMul (𝕜 := ℂ) p μ α f) g)).symm
    _ = ∫ x, (precompSMul (𝕜 := ℂ) 1 μ α
          (B.holder 1 f (precompSMul (𝕜 := ℂ) q μ α⁻¹ g)) : X → ℂ) x ∂μ := by rw [hprod]
    _ = ∫ x, (B.holder 1 f (precompSMul (𝕜 := ℂ) q μ α⁻¹ g) : X → ℂ) x ∂μ :=
      (integral_precompSMul_eq μ (B.holder 1 f (precompSMul (𝕜 := ℂ) q μ α⁻¹ g)) α).symm
    _ = ∫ x, (f : X → ℂ) x * (precompSMul (𝕜 := ℂ) q μ α⁻¹ g : X → ℂ) x ∂μ :=
      integral_congr_ae (B.coeFn_holder (r := 1) f (precompSMul (𝕜 := ℂ) q μ α⁻¹ g))

end LpAction

/-- Compatibility of `ContinuousMap.toLp` with group precomposition. -/
theorem toLp_precompSMul {G X : Type*} [Group G] [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SecondCountableTopologyEither X E] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (μ : Measure X) [IsFiniteMeasure μ] [SMulInvariantMeasure G X μ] (α : G) (f : C(X, E)) :
    ContinuousMap.toLp p μ 𝕜 (ContinuousFn.precompSMul (𝕜 := 𝕜) α f) =
      precompSMul (𝕜 := 𝕜) p μ α (ContinuousMap.toLp p μ 𝕜 f) := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := p) (𝕜 := 𝕜) μ
      (ContinuousFn.precompSMul (𝕜 := 𝕜) α f),
    coeFn_precompSMul (𝕜 := 𝕜) p μ α (ContinuousMap.toLp p μ 𝕜 f),
    (measurePreserving_smul α μ).quasiMeasurePreserving.ae_eq_comp
      (ContinuousMap.coeFn_toLp (p := p) (𝕜 := 𝕜) μ f)] with x h1 h2 h3
  rw [h1, ContinuousFn.precompSMul_apply, h2]; exact h3.symm

section LpInvariance

variable (G : Type*) [Group G] {X : Type*} [MeasurableSpace X] [MulAction G X]
  [MeasurableConstSMul G X] {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure X}
  [SMulInvariantMeasure G X μ]

/-- A subset `Y` of `Lp ℂ p μ` (`1 ≤ p ≤ ∞`) is `G`-invariant if `precompSMul p μ α f ∈ Y` for all
`f ∈ Y` and `α : G`. -/
@[expose, nolint defsWithUnderscore] def IsActionInvariantSet (Y : Set (Lp ℂ p μ)) : Prop :=
  ∀ ⦃f : Lp ℂ p μ⦄, f ∈ Y → ∀ α : G, precompSMul (𝕜 := ℂ) p μ α f ∈ Y

/-- Unfolding equation for `LpSpace.IsActionInvariantSet`. -/
theorem isActionInvariantSet_def (Y : Set (Lp ℂ p μ)) :
    IsActionInvariantSet G Y = (∀ ⦃f⦄, f ∈ Y → ∀ α : G, precompSMul (𝕜 := ℂ) p μ α f ∈ Y) := rfl

@[simp, grind =] theorem isActionInvariantSet_iff {Y : Set (Lp ℂ p μ)} :
    IsActionInvariantSet G Y ↔ ∀ ⦃f⦄, f ∈ Y → ∀ α : G, precompSMul (𝕜 := ℂ) p μ α f ∈ Y := Iff.rfl

variable {G} in
/-- The norm closure of a `G`-invariant subset of `Lp ℂ p μ` (`1 ≤ p ≤ ∞`) is `G`-invariant. -/
theorem IsActionInvariantSet.closure {Y : Set (Lp ℂ p μ)} (hY : IsActionInvariantSet G Y) :
    IsActionInvariantSet G (closure Y) :=
  fun _ hf α ↦ map_mem_closure (precompSMul (𝕜 := ℂ) p μ α).continuous hf fun _ hg ↦ hY hg α

/-- A `ℂ`-linear subspace `Y` of `Lp ℂ p μ` (`1 ≤ p ≤ ∞`) is `G`-invariant if
`precompSMul p μ α f ∈ Y` for all `f ∈ Y` and `α : G`. -/
@[expose, nolint defsWithUnderscore] def IsActionInvariant (Y : Submodule ℂ (Lp ℂ p μ)) : Prop :=
  ∀ ⦃f : Lp ℂ p μ⦄, f ∈ Y → ∀ α : G, precompSMul (𝕜 := ℂ) p μ α f ∈ Y

/-- Unfolding equation for `LpSpace.IsActionInvariant`. -/
theorem isActionInvariant_def (Y : Submodule ℂ (Lp ℂ p μ)) :
    IsActionInvariant G Y = (∀ ⦃f⦄, f ∈ Y → ∀ α : G, precompSMul (𝕜 := ℂ) p μ α f ∈ Y) := rfl

@[simp, grind =] theorem isActionInvariant_iff {Y : Submodule ℂ (Lp ℂ p μ)} :
    IsActionInvariant G Y ↔ ∀ ⦃f⦄, f ∈ Y → ∀ α : G, precompSMul (𝕜 := ℂ) p μ α f ∈ Y := Iff.rfl

/-- The trivial subspace `⊥ ≤ Lp ℂ p μ` is `G`-invariant. -/
theorem IsActionInvariant.bot : IsActionInvariant G (⊥ : Submodule ℂ (Lp ℂ p μ)) := by
  intro f hf α; rw [Submodule.mem_bot] at hf ⊢; simp [hf]

/-- The entire space `Lp ℂ p μ` (`1 ≤ p ≤ ∞`) is `G`-invariant. -/
theorem IsActionInvariant.top : IsActionInvariant G (⊤ : Submodule ℂ (Lp ℂ p μ)) :=
  fun _ _ _ ↦ Submodule.mem_top

variable {G} in
/-- The intersection of two `G`-invariant subspaces of `Lp ℂ p μ` is `G`-invariant. -/
theorem IsActionInvariant.inf {Y₁ Y₂ : Submodule ℂ (Lp ℂ p μ)}
    (h₁ : IsActionInvariant G Y₁) (h₂ : IsActionInvariant G Y₂) :
    IsActionInvariant G (Y₁ ⊓ Y₂) := fun _ hf α ↦ ⟨h₁ hf.1 α, h₂ hf.2 α⟩

variable {G} in
/-- The norm closure of a `G`-invariant subspace of `Lp ℂ p μ` (`1 ≤ p ≤ ∞`) is `G`-invariant. -/
theorem IsActionInvariant.topologicalClosure {Y : Submodule ℂ (Lp ℂ p μ)}
    (hY : IsActionInvariant G Y) : IsActionInvariant G Y.topologicalClosure :=
  IsActionInvariantSet.closure hY

end LpInvariance

/-- In `L^2(μ)`, the orthogonal complement of a `G`-invariant subspace is `G`-invariant. -/
theorem IsActionInvariant.orthogonal {G X : Type*} [Group G] [MeasurableSpace X]
    [MulAction G X] [MeasurableConstSMul G X] {μ : Measure X} [SMulInvariantMeasure G X μ]
    {Y : Submodule ℂ (Lp ℂ 2 μ)} (hY : IsActionInvariant G Y) : IsActionInvariant G Yᗮ := by
  intro f hf α; rw [Submodule.mem_orthogonal] at hf ⊢; intro y hy
  rw [inner_precompSMul_right]; exact hf (precompSMul (𝕜 := ℂ) 2 μ α⁻¹ y) (hY hy α⁻¹)

/-- For `1 ≤ p < ∞` and any regular finite `G`-invariant Borel measure `μ` on a compact Hausdorff
space `X`, the orbit map `α ↦ precompSMul p μ α f` is continuous from `G` into `Lp ℂ p μ`. -/
theorem continuous_precompSMul {G X : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular] [SMulInvariantMeasure G X μ]
    (f : Lp ℂ p μ) : Continuous (fun α : G ↦ precompSMul (𝕜 := ℂ) p μ α f) := by
  rw [continuous_iff_continuousAt]; intro α₀; rw [Metric.continuousAt_iff']; intro ε hε
  obtain ⟨g, hg⟩ := Metric.denseRange_iff.mp
    (ContinuousMap.toLp_denseRange ℂ μ ℂ hp) f (ε / 3) (by positivity)
  have hcont_g :
      Continuous (fun α : G ↦ precompSMul (𝕜 := ℂ) p μ α (ContinuousMap.toLp p μ ℂ g)) := by
    have heq : (fun α : G ↦ precompSMul (𝕜 := ℂ) p μ α (ContinuousMap.toLp p μ ℂ g)) =
        (ContinuousMap.toLp p μ ℂ) ∘ (fun α : G ↦ ContinuousFn.precompSMul (𝕜 := ℂ) α g) :=
      funext fun α ↦ (toLp_precompSMul (𝕜 := ℂ) p μ α g).symm
    rw [heq]
    exact (ContinuousMap.toLp p μ ℂ).continuous.comp (ContinuousFn.continuous_precompSMul g)
  filter_upwards [Metric.tendsto_nhds.mp hcont_g.continuousAt (ε / 3) (by positivity)] with α hα
  have hd1 : dist (precompSMul (𝕜 := ℂ) p μ α f)
      (precompSMul (𝕜 := ℂ) p μ α (ContinuousMap.toLp p μ ℂ g)) < ε / 3 := by
    rwa [(precompSMul (𝕜 := ℂ) p μ α).isometry.dist_eq]
  have hd3 : dist (precompSMul (𝕜 := ℂ) p μ α₀ (ContinuousMap.toLp p μ ℂ g))
      (precompSMul (𝕜 := ℂ) p μ α₀ f) < ε / 3 := by
    rwa [(precompSMul (𝕜 := ℂ) p μ α₀).isometry.dist_eq, dist_comm]
  linarith [dist_triangle4 (precompSMul (𝕜 := ℂ) p μ α f)
    (precompSMul (𝕜 := ℂ) p μ α (ContinuousMap.toLp p μ ℂ g))
    (precompSMul (𝕜 := ℂ) p μ α₀ (ContinuousMap.toLp p μ ℂ g))
    (precompSMul (𝕜 := ℂ) p μ α₀ f)]

end LpSpace

end Papers.arxiv_2206_01303
