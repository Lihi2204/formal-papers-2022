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

public import Mathlib.Analysis.Normed.Operator.Extend
public import Papers.arxiv_2206_01303.InvariantMeasure

import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Haar Convolution Smoothing and the `C(X)`–`L^p(μ)` Density/Closure Bridges

This module formalizes Bochner Haar-convolution smoothing `haarConvSmooth` on `C(X, ℂ)`, its
bounded linear extension `haarConvSmoothL2 : Lp ℂ 2 μ →L[ℂ] C(X, ℂ)`, density of `Y ∩ C(X, ℂ)` in
every closed `G`-invariant subspace `Y ≤ Lp ℂ p μ` (`1 ≤ p < ∞`), and consistency of uniform and
`L^2(μ)` closures for `G`-invariant subspaces of `C(X, ℂ)`, supporting Theorem 4.2 (Theorem 5.1 of
Hokamp, `arXiv:2110.12060`) of Samuel A. Hokamp, *Spaces of Bounded Measurable Functions Invariant
Under a Group Action* (`arXiv:2206.01303v1`).

## Main declarations

- `Papers.arxiv_2206_01303.ContinuousFn.haarConvSmooth`,
  `Papers.arxiv_2206_01303.ContinuousFn.haarConvSmoothLinear`: Bochner Haar-convolution
  smoothing on `C(X, ℂ)` and its uniform-norm bounds against `L^p(μ)` (`1 ≤ p ≤ ∞`).
- `Papers.arxiv_2206_01303.ContinuousFn.haarConvSmoothL2`,
  `Papers.arxiv_2206_01303.ContinuousFn.toLp_two_haarConvSmoothL2`: bounded extension
  `Lp ℂ 2 μ →L[ℂ] C(X, ℂ)` of Haar-convolution smoothing.
- `Papers.arxiv_2206_01303.ContinuousFn.comap_toLp_two_closure_eq_self`
  (and `notMem_topologicalClosure_toLp_two_of_notMem_topologicalClosure`): separation of
  `g ∉ Ȳ` from `Ȳ^2` and pullback identity `Ȳ^2 ∩ C(X, ℂ) = Ȳ` for `G`-invariant subspaces of
  `C(X, ℂ)`.
- `Papers.arxiv_2206_01303.LpSpace.topologicalClosure_inter_continuousMap_eq_self`: density of
  `Y ∩ C(X, ℂ)` in any closed `G`-invariant subspace `Y ≤ Lp ℂ p μ` (`1 ≤ p < ∞`).

## Source correspondence

Supports Theorem 4.2 (Theorem 5.1 of Hokamp, `arXiv:2110.12060`) via the continuous-slice
density and uniform-vs.-`L^2(μ)` closure lemmas of Section 6 of `arXiv:2110.12060`.
-/

public section

namespace Papers.arxiv_2206_01303

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace Topology

private theorem integrable_of_compact_cont {α E : Type*} [TopologicalSpace α]
    [CompactSpace α] [MeasurableSpace α] [OpensMeasurableSpace α] [NormedAddCommGroup E]
    {ν : Measure α} [IsFiniteMeasureOnCompacts ν] {f : α → E} (hf : Continuous f) :
    Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem exists_dual_eq_zero_on_of_notMem_closure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (S : Submodule ℂ E) {g : E} (hg : g ∉ S.topologicalClosure) :
    ∃ ℓ : StrongDual ℂ E, (∀ y ∈ S.topologicalClosure, ℓ y = 0) ∧ ℓ g = 1 := by
  let K : Submodule ℂ E := S.topologicalClosure
  have : IsClosed (K : Set E) := Submodule.isClosed_topologicalClosure S
  let q : E ⧸ K := Submodule.Quotient.mk g
  have hq_ne : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr fun h0 ↦ hg ((Submodule.Quotient.mk_eq_zero K).mp h0)
  obtain ⟨φ, -, hφq⟩ := exists_dual_vector ℂ q hq_ne
  let mkQCLM : E →L[ℂ] E ⧸ K :=
    LinearMap.mkContinuous K.mkQ 1 (fun x ↦ by simpa using Submodule.Quotient.norm_mk_le K x)
  refine ⟨((‖q‖ : ℂ)⁻¹ • φ).comp mkQCLM, fun y hy ↦ ?_, ?_⟩
  · have hy0 : mkQCLM y = 0 := (Submodule.Quotient.mk_eq_zero K).mpr hy; simp [hy0]
  · change (‖q‖ : ℂ)⁻¹ * φ q = 1; rw [hφq]; exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hq_ne)

private theorem integral_mem_of_isClosed_submodule {α E : Type*} [MeasurableSpace α]
    {ν : Measure α} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {Y : Submodule ℂ E} (hY : IsClosed (Y : Set E)) {F : α → E} (hF : Integrable F ν)
    (hmem : ∀ a, F a ∈ Y) : ∫ a, F a ∂ν ∈ Y := by
  rw [← (SetLike.ext' hY.closure_eq : Y.topologicalClosure = Y)]
  by_contra hnot
  obtain ⟨ℓ, hℓ0, hℓ1⟩ := exists_dual_eq_zero_on_of_notMem_closure Y hnot
  have hcomm : ∫ a, ℓ (F a) ∂ν = ℓ (∫ a, F a ∂ν) := ContinuousLinearMap.integral_comp_comm ℓ hF
  simp_rw [fun a ↦ hℓ0 (F a) (Y.le_topologicalClosure (hmem a))] at hcomm
  rw [integral_zero, hℓ1] at hcomm
  exact zero_ne_one hcomm

namespace ContinuousFn

section HaarConvSmooth

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [CompactSpace X]
  [MulAction G X] [ContinuousSMul G X]

/-- Bochner Haar-convolution smoothing `u ↦ ∫ α : G, (ψ α : ℂ) • precompSMul α u ∂haarProb G` on
`C(X, ℂ)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def haarConvSmooth (ψ : C(G, ℝ)) (u : C(X, ℂ)) : C(X, ℂ) :=
  ∫ α : G, (ψ α : ℂ) • precompSMul (𝕜 := ℂ) α u ∂TauCeti.haarProb G

/-- Unfolding equation for `haarConvSmooth`. -/
theorem haarConvSmooth_def (ψ : C(G, ℝ)) (u : C(X, ℂ)) :
    haarConvSmooth ψ u =
      ∫ α : G, (ψ α : ℂ) • precompSMul (𝕜 := ℂ) α u ∂TauCeti.haarProb G := rfl

private theorem integrable_haarConvSmooth_integrand (ψ : C(G, ℝ)) (u : C(X, ℂ)) :
    Integrable (fun α : G ↦ (ψ α : ℂ) • precompSMul (𝕜 := ℂ) α u) (TauCeti.haarProb G) :=
  integrable_of_compact_cont
    ((Complex.continuous_ofReal.comp ψ.continuous).smul (continuous_precompSMul u))

@[simp, grind =] theorem haarConvSmooth_apply (ψ : C(G, ℝ)) (u : C(X, ℂ)) (x : X) :
    haarConvSmooth ψ u x = ∫ α : G, (ψ α : ℂ) * u (α • x) ∂TauCeti.haarProb G := by
  simpa [haarConvSmooth_def] using
    (ContinuousLinearMap.integral_comp_comm (ContinuousMap.evalCLM ℂ x)
      (integrable_haarConvSmooth_integrand ψ u)).symm

/-- Additivity of `haarConvSmooth ψ`. -/
theorem haarConvSmooth_add (ψ : C(G, ℝ)) (u v : C(X, ℂ)) :
    haarConvSmooth ψ (u + v) = haarConvSmooth ψ u + haarConvSmooth ψ v := by
  simp only [haarConvSmooth_def, map_add, smul_add]
  exact integral_add (integrable_haarConvSmooth_integrand ψ u)
    (integrable_haarConvSmooth_integrand ψ v)

/-- Subtractivity of `haarConvSmooth ψ`. -/
theorem haarConvSmooth_sub (ψ : C(G, ℝ)) (u v : C(X, ℂ)) :
    haarConvSmooth ψ (u - v) = haarConvSmooth ψ u - haarConvSmooth ψ v := by
  simp only [haarConvSmooth_def, map_sub, smul_sub]
  exact integral_sub (integrable_haarConvSmooth_integrand ψ u)
    (integrable_haarConvSmooth_integrand ψ v)

/-- `ℂ`-linearity in the second argument of `haarConvSmooth ψ`. -/
theorem haarConvSmooth_smul (ψ : C(G, ℝ)) (c : ℂ) (u : C(X, ℂ)) :
    haarConvSmooth ψ (c • u) = c • haarConvSmooth ψ u := by
  rw [haarConvSmooth_def, haarConvSmooth_def, ← integral_smul]
  exact integral_congr_ae (Eventually.of_forall fun α ↦ by dsimp only; rw [map_smul, smul_comm])

/-- `haarConvSmooth ψ` bundled as a `ℂ`-linear map on `C(X, ℂ)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def haarConvSmoothLinear (ψ : C(G, ℝ)) : C(X, ℂ) →ₗ[ℂ] C(X, ℂ) where
  toFun := haarConvSmooth ψ
  map_add' := haarConvSmooth_add ψ
  map_smul' := haarConvSmooth_smul ψ

/-- Unfolding equation for `haarConvSmoothLinear`. -/
theorem haarConvSmoothLinear_def (ψ : C(G, ℝ)) :
    haarConvSmoothLinear (X := X) ψ =
      { toFun := haarConvSmooth ψ
        map_add' := haarConvSmooth_add ψ
        map_smul' := haarConvSmooth_smul ψ } := rfl

@[simp, grind =] theorem haarConvSmoothLinear_apply (ψ : C(G, ℝ)) (u : C(X, ℂ)) :
    haarConvSmoothLinear ψ u = haarConvSmooth ψ u := rfl

end HaarConvSmooth

section HaarConvSmoothBounds

private theorem norm_toLp_two_sq {α E : Type*} [RCLike E] [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [BorelSpace α] (ν : Measure α) [IsFiniteMeasure ν] (f : C(α, E)) :
    ‖ContinuousMap.toLp 2 ν E f‖ ^ 2 = ∫ a : α, ‖f a‖ ^ 2 ∂ν := by
  let f2 := ContinuousMap.toLp 2 ν E f
  have hi : ⟪f2, f2⟫_E = (‖f2‖ ^ 2 : E) := inner_self_eq_norm_sq_to_K (𝕜 := E) f2
  have hi2 : ⟪f2, f2⟫_E = ∫ a, ⟪(f2 : α → E) a, (f2 : α → E) a⟫_E ∂ν := L2.inner_def (𝕜 := E) f2 f2
  have hae : (fun a ↦ ⟪(f2 : α → E) a, (f2 : α → E) a⟫_E) =ᵐ[ν]
      fun a ↦ ((‖f a‖ ^ 2 : ℝ) : E) := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := E) ν f] with a ha
    rw [ha, inner_self_eq_norm_sq_to_K (𝕜 := E)]; norm_cast
  have hofReal : ∫ a : α, ((‖f a‖ ^ 2 : ℝ) : E) ∂ν = ((∫ a : α, ‖f a‖ ^ 2 ∂ν : ℝ) : E) :=
    (RCLike.ofRealCLM (K := E)).integral_comp_comm
      (integrable_of_compact_cont ((f.continuous.norm).pow 2))
  rw [integral_congr_ae hae, hofReal] at hi2
  exact_mod_cast hi.symm.trans hi2

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
  [MulAction.IsPretransitive G X]

/-- Uniform-norm bound `‖haarConvSmooth ψ u‖ ≤ ‖ψ‖ * ‖toLp p μ ℂ u‖` (`1 ≤ p ≤ ∞`) for any regular
`G`-invariant Borel probability measure `μ` on `X`. -/
theorem norm_haarConvSmooth_le_norm_toLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.Regular] [SMulInvariantMeasure G X μ]
    (ψ : C(G, ℝ)) (u : C(X, ℂ)) :
    ‖haarConvSmooth ψ u‖ ≤ ‖ψ‖ * ‖ContinuousMap.toLp p μ ℂ u‖ := by
  refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun x ↦ ?_
  rw [haarConvSmooth_apply]
  have hu_int : Integrable (fun α : G ↦ ‖u (α • x)‖) (TauCeti.haarProb G) :=
    integrable_of_compact_cont (u.continuous.norm.comp (continuous_id.smul continuous_const))
  calc
    ‖∫ α : G, (ψ α : ℂ) * u (α • x) ∂TauCeti.haarProb G‖
        ≤ ∫ α : G, ‖(ψ α : ℂ) * u (α • x)‖ ∂TauCeti.haarProb G := norm_integral_le_integral_norm _
    _ ≤ ∫ α : G, ‖ψ‖ * ‖u (α • x)‖ ∂TauCeti.haarProb G := by
      refine integral_mono (integrable_of_compact_cont
          ((Complex.continuous_ofReal.comp ψ.continuous).mul
            (u.continuous.comp (continuous_id.smul continuous_const))).norm)
        (hu_int.const_mul ‖ψ‖) fun α ↦ ?_
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm ψ α) (norm_nonneg _)
    _ = ‖ψ‖ * ∫ y : X, ‖u y‖ ∂μ := by
      rw [integral_const_mul]; congr 1
      exact (integral_eq_integral_haarProb_orbit_real (G := G) μ
        ⟨fun y ↦ ‖u y‖, u.continuous.norm⟩ x).symm
    _ ≤ ‖ψ‖ * ‖ContinuousMap.toLp p μ ℂ u‖ := by
      gcongr
      have hae1 := ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) μ u
      have haep := ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) μ u
      have h1 : ∫ y : X, ‖u y‖ ∂μ = ‖ContinuousMap.toLp 1 μ ℂ u‖ := by
        have hint : Integrable u μ := integrable_of_compact_cont u.continuous
        rw [Lp.norm_def, eLpNorm_congr_ae hae1, eLpNorm_one_eq_lintegral_eNorm,
          ← ofReal_integral_norm_eq_lintegral_eNorm hint,
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
        exact hint.aestronglyMeasurable
      rw [h1, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hae1, eLpNorm_congr_ae haep]
      have hp_lt : eLpNorm u p μ < ⊤ :=
        (eLpNorm_congr_ae haep).symm ▸ Lp.eLpNorm_lt_top (ContinuousMap.toLp p μ ℂ u)
      exact ENNReal.toReal_mono hp_lt.ne (eLpNorm_le_eLpNorm_of_exponent_le (Fact.out : 1 ≤ p))

/-- Cauchy–Schwarz uniform-norm bound
`‖haarConvSmooth ψ u‖ ≤ ‖toLp 2 (haarProb G) ℝ ψ‖ * ‖toLp 2 μ ℂ u‖` for any regular `G`-invariant
Borel probability measure `μ` on `X`. -/
theorem norm_haarConvSmooth_le_norm_toLp_two
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.Regular] [SMulInvariantMeasure G X μ]
    (ψ : C(G, ℝ)) (u : C(X, ℂ)) :
    ‖haarConvSmooth ψ u‖ ≤
      ‖ContinuousMap.toLp 2 (TauCeti.haarProb G) ℝ ψ‖ * ‖ContinuousMap.toLp 2 μ ℂ u‖ := by
  refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun x ↦ ?_
  rw [haarConvSmooth_apply]
  let ψC : C(G, ℂ) := ⟨fun α ↦ (ψ α : ℂ), Complex.continuous_ofReal.comp ψ.continuous⟩
  let ux : C(G, ℂ) := ⟨fun α ↦ u (α • x), u.continuous.comp (continuous_id.smul continuous_const)⟩
  let fψ := ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ ψC
  let fu := ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ ux
  have hinner_eq : ∫ α : G, (ψ α : ℂ) * u (α • x) ∂TauCeti.haarProb G = ⟪fψ, fu⟫_ℂ := by
    rw [L2.inner_def (𝕜 := ℂ)]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (TauCeti.haarProb G) ψC,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (TauCeti.haarProb G) ux] with α h1 h2
    rw [h1, h2]; simp [ψC, ux, RCLike.inner_apply, mul_comm]
  have hψ_norm : ‖fψ‖ = ‖ContinuousMap.toLp 2 (TauCeti.haarProb G) ℝ ψ‖ := by
    have hsq : ‖fψ‖ ^ 2 = ‖ContinuousMap.toLp 2 (TauCeti.haarProb G) ℝ ψ‖ ^ 2 := by
      rw [norm_toLp_two_sq (TauCeti.haarProb G) ψC, norm_toLp_two_sq (TauCeti.haarProb G) ψ]
      exact integral_congr_ae (Eventually.of_forall fun α ↦ by simp [ψC])
    nlinarith [norm_nonneg fψ, norm_nonneg (ContinuousMap.toLp 2 (TauCeti.haarProb G) ℝ ψ)]
  have hu_norm : ‖fu‖ = ‖ContinuousMap.toLp 2 μ ℂ u‖ := by
    have hsq : ‖fu‖ ^ 2 = ‖ContinuousMap.toLp 2 μ ℂ u‖ ^ 2 := by
      rw [norm_toLp_two_sq (TauCeti.haarProb G) ux, norm_toLp_two_sq μ u]
      exact (integral_eq_integral_haarProb_orbit_real (G := G) μ
        ⟨fun y ↦ ‖u y‖ ^ 2, (u.continuous.norm).pow 2⟩ x).symm
    nlinarith [norm_nonneg fu, norm_nonneg (ContinuousMap.toLp 2 μ ℂ u)]
  rw [hinner_eq, ← hψ_norm, ← hu_norm]
  exact norm_inner_le_norm fψ fu

end HaarConvSmoothBounds

end ContinuousFn

namespace LpSpace

section HaarConvSmoothExt

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]

private theorem integrable_haarConvSmoothLp_integrand {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular] [SMulInvariantMeasure G X μ]
    (ψ : C(G, ℝ)) (F : Lp ℂ p μ) :
    Integrable (fun α : G ↦ (ψ α : ℂ) • precompSMul (𝕜 := ℂ) p μ α F) (TauCeti.haarProb G) :=
  integrable_of_compact_cont
    ((Complex.continuous_ofReal.comp ψ.continuous).smul (continuous_precompSMul hp μ F))

private noncomputable def haarConvSmoothLpCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular] [SMulInvariantMeasure G X μ]
    (ψ : C(G, ℝ)) : Lp ℂ p μ →L[ℂ] Lp ℂ p μ :=
  LinearMap.mkContinuous
    { toFun := fun F ↦ ∫ α : G, (ψ α : ℂ) • precompSMul (𝕜 := ℂ) p μ α F ∂TauCeti.haarProb G
      map_add' := fun F₁ F₂ ↦ by
        rw [← integral_add (integrable_haarConvSmoothLp_integrand hp μ ψ F₁)
          (integrable_haarConvSmoothLp_integrand hp μ ψ F₂)]
        exact integral_congr_ae (Eventually.of_forall fun α ↦ by dsimp only; rw [map_add, smul_add])
      map_smul' := fun c F ↦ by
        simp only [RingHom.id_apply]; rw [← integral_smul]
        exact integral_congr_ae
          (Eventually.of_forall fun α ↦ by dsimp only; rw [map_smul, smul_comm]) } ‖ψ‖
    (fun F ↦ by
      calc
        ‖∫ α : G, (ψ α : ℂ) • precompSMul (𝕜 := ℂ) p μ α F ∂TauCeti.haarProb G‖
            ≤ ∫ α : G, ‖(ψ α : ℂ) • precompSMul (𝕜 := ℂ) p μ α F‖ ∂TauCeti.haarProb G :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ _ : G, ‖ψ‖ * ‖F‖ ∂TauCeti.haarProb G :=
          integral_mono (integrable_haarConvSmoothLp_integrand hp μ ψ F).norm (integrable_const _)
            fun α ↦ by
              rw [norm_smul, Complex.norm_real, norm_precompSMul]
              exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm ψ α) (norm_nonneg _)
        _ = ‖ψ‖ * ‖F‖ := by simp)

private theorem toLp_extendOfNorm_haarConvSmooth [MulAction.IsPretransitive G X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.Regular] [SMulInvariantMeasure G X μ]
    (ψ : C(G, ℝ)) (F : Lp ℂ p μ) :
    ContinuousMap.toLp p μ ℂ
      (LinearMap.extendOfNorm (ContinuousFn.haarConvSmoothLinear ψ)
        (ContinuousMap.toLp p μ ℂ).toLinearMap F) =
      ∫ α : G, (ψ α : ℂ) • precompSMul (𝕜 := ℂ) p μ α F ∂TauCeti.haarProb G := by
  have hdense : DenseRange (ContinuousMap.toLp p μ ℂ) := ContinuousMap.toLp_denseRange ℂ μ ℂ hp
  let extCLM : Lp ℂ p μ →L[ℂ] C(X, ℂ) :=
    LinearMap.extendOfNorm (ContinuousFn.haarConvSmoothLinear ψ)
      (ContinuousMap.toLp p μ ℂ).toLinearMap
  let L₁ : Lp ℂ p μ →L[ℂ] Lp ℂ p μ := (ContinuousMap.toLp p μ ℂ).comp extCLM
  let L₂ : Lp ℂ p μ →L[ℂ] Lp ℂ p μ := haarConvSmoothLpCLM hp μ ψ
  change L₁ F = L₂ F
  refine hdense.induction ?_ (isClosed_eq L₁.continuous L₂.continuous) F
  rintro _ ⟨u, rfl⟩
  have hext : extCLM (ContinuousMap.toLp p μ ℂ u) = ContinuousFn.haarConvSmooth ψ u :=
    LinearMap.extendOfNorm_eq hdense
      ⟨‖ψ‖, ContinuousFn.norm_haarConvSmooth_le_norm_toLp μ ψ⟩ u
  have hintC : Integrable (fun α : G ↦ (ψ α : ℂ) • ContinuousFn.precompSMul (𝕜 := ℂ) α u)
      (TauCeti.haarProb G) :=
    integrable_of_compact_cont
      ((Complex.continuous_ofReal.comp ψ.continuous).smul (ContinuousFn.continuous_precompSMul u))
  simp only [L₁, L₂, haarConvSmoothLpCLM, ContinuousLinearMap.comp_apply,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, hext,
    ContinuousFn.haarConvSmooth_def, ← (ContinuousMap.toLp p μ ℂ).integral_comp_comm hintC]
  exact integral_congr_ae
    (Eventually.of_forall fun α ↦ by dsimp only; rw [map_smul, toLp_precompSMul (𝕜 := ℂ)])

end HaarConvSmoothExt

end LpSpace

namespace ContinuousFn

section HaarConvSmoothL2Def

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]

/-- Continuous linear extension `Lp ℂ 2 μ →L[ℂ] C(X, ℂ)` of `haarConvSmooth ψ` from the dense
subspace `ContinuousMap.toLp 2 μ ℂ '' C(X, ℂ) ⊆ Lp ℂ 2 μ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def haarConvSmoothL2 (μ : Measure X) [IsFiniteMeasure μ] (ψ : C(G, ℝ)) :
    Lp ℂ 2 μ →L[ℂ] C(X, ℂ) :=
  LinearMap.extendOfNorm (haarConvSmoothLinear ψ) (ContinuousMap.toLp 2 μ ℂ).toLinearMap

/-- Unfolding equation for `haarConvSmoothL2`. -/
theorem haarConvSmoothL2_def (μ : Measure X) [IsFiniteMeasure μ] (ψ : C(G, ℝ)) :
    haarConvSmoothL2 μ ψ =
      LinearMap.extendOfNorm (haarConvSmoothLinear ψ) (ContinuousMap.toLp 2 μ ℂ).toLinearMap := rfl

end HaarConvSmoothL2Def

section HaarConvSmoothL2Props

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
  [MulAction.IsPretransitive G X]

/-- On continuous functions embedded in `Lp ℂ 2 μ`, `haarConvSmoothL2 μ ψ` agrees with
`haarConvSmooth ψ`. -/
@[simp, grind =]
theorem haarConvSmoothL2_toLp (μ : Measure X) [IsProbabilityMeasure μ] [μ.Regular]
    [SMulInvariantMeasure G X μ] (ψ : C(G, ℝ)) (u : C(X, ℂ)) :
    haarConvSmoothL2 μ ψ (ContinuousMap.toLp 2 μ ℂ u) = haarConvSmooth ψ u := by
  rw [haarConvSmoothL2_def]
  exact LinearMap.extendOfNorm_eq
    (ContinuousMap.toLp_denseRange ℂ μ ℂ (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
    ⟨‖ContinuousMap.toLp 2 (TauCeti.haarProb G) ℝ ψ‖, norm_haarConvSmooth_le_norm_toLp_two μ ψ⟩ u

/-- Uniform-norm bound `‖haarConvSmoothL2 μ ψ F‖ ≤ ‖toLp 2 ψ‖ * ‖F‖` for all `F ∈ Lp ℂ 2 μ`. -/
theorem norm_haarConvSmoothL2_apply_le (μ : Measure X) [IsProbabilityMeasure μ] [μ.Regular]
    [SMulInvariantMeasure G X μ] (ψ : C(G, ℝ)) (F : Lp ℂ 2 μ) :
    ‖haarConvSmoothL2 μ ψ F‖ ≤
      ‖ContinuousMap.toLp 2 (TauCeti.haarProb G) ℝ ψ‖ * ‖F‖ := by
  rw [haarConvSmoothL2_def]
  exact LinearMap.norm_extendOfNorm_apply_le
    (ContinuousMap.toLp_denseRange ℂ μ ℂ (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
    ‖ContinuousMap.toLp 2 (TauCeti.haarProb G) ℝ ψ‖
    (norm_haarConvSmooth_le_norm_toLp_two μ ψ) F

/-- Embedding `haarConvSmoothL2 μ ψ F` back into `Lp ℂ 2 μ` coincides with the `L^2(μ)` Bochner
Haar convolution `∫ α : G, (ψ α : ℂ) • LpSpace.precompSMul 2 μ α F ∂haarProb G`. -/
theorem toLp_two_haarConvSmoothL2 (μ : Measure X) [IsProbabilityMeasure μ] [μ.Regular]
    [SMulInvariantMeasure G X μ] (ψ : C(G, ℝ)) (F : Lp ℂ 2 μ) :
    ContinuousMap.toLp 2 μ ℂ (haarConvSmoothL2 μ ψ F) =
      ∫ α : G, (ψ α : ℂ) • LpSpace.precompSMul (𝕜 := ℂ) 2 μ α F ∂TauCeti.haarProb G := by
  rw [haarConvSmoothL2_def]
  exact LpSpace.toLp_extendOfNorm_haarConvSmooth (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ ψ F

end HaarConvSmoothL2Props

section UniformL2ClosureBridge

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X] [MulAction.IsPretransitive G X]

/-- **Consistency of Uniform and `L^2(μ)` Closures**: if `Y ⊆ C(X, ℂ)` is a `G`-invariant subspace
and `g ∉ Y.topologicalClosure`, then `toLp 2 μ ℂ g` does not belong to the `L^2(μ)`-closure of
`toLp 2 μ ℂ '' Y`. -/
theorem notMem_topologicalClosure_toLp_two_of_notMem_topologicalClosure
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.Regular] [SMulInvariantMeasure G X μ]
    {Y : Submodule ℂ C(X, ℂ)} (hY : IsActionInvariant G Y)
    {g : C(X, ℂ)} (hg : g ∉ Y.topologicalClosure) :
    ContinuousMap.toLp 2 μ ℂ g ∉
      (Y.map (ContinuousMap.toLp 2 μ ℂ).toLinearMap).topologicalClosure := by
  borelize G
  obtain ⟨ℓ, hℓ0, hℓ1⟩ := exists_dual_eq_zero_on_of_notMem_closure Y hg
  have hcont_re : Continuous (fun α : G ↦ (ℓ (precompSMul (𝕜 := ℂ) α g)).re) :=
    Complex.continuous_re.comp (ℓ.continuous.comp (continuous_precompSMul g))
  have hnhds : {α : G | (1 / 2 : ℝ) < (ℓ (precompSMul (𝕜 := ℂ) α g)).re} ∈ 𝓝 (1 : G) :=
    (isOpen_lt continuous_const hcont_re).mem_nhds (by
      change (1 / 2 : ℝ) < (ℓ (precompSMul (𝕜 := ℂ) (1 : G) g)).re
      rw [precompSMul_one, hℓ1]; norm_num)
  obtain ⟨ψ, hψ_nonneg, hψ_supp, hψ_int⟩ := exists_continuous_bump_nhds_one hnhds
  let Λ₁ : Lp ℂ 2 μ →L[ℂ] ℂ := ℓ.comp (haarConvSmoothL2 μ ψ)
  have hΛ₁_ker : ((Y.map (ContinuousMap.toLp 2 μ ℂ).toLinearMap).topologicalClosure :
      Set (Lp ℂ 2 μ)) ⊆ (LinearMap.ker Λ₁.toLinearMap : Set (Lp ℂ 2 μ)) := by
    rw [Submodule.topologicalClosure_coe]
    refine closure_minimal ?_ Λ₁.isClosed_ker
    rintro _ ⟨f, hfY, rfl⟩
    change ℓ (haarConvSmoothL2 μ ψ (ContinuousMap.toLp 2 μ ℂ f)) = 0
    rw [haarConvSmoothL2_toLp, haarConvSmooth_def,
      ← ContinuousLinearMap.integral_comp_comm ℓ (integrable_haarConvSmooth_integrand ψ f)]
    have hval : ∀ α : G, ℓ ((ψ α : ℂ) • precompSMul (𝕜 := ℂ) α f) = 0 := fun α ↦ by
      rw [map_smul, hℓ0 _ (Y.le_topologicalClosure (hY hfY α)), smul_zero]
    simp_rw [hval]; exact integral_zero _ _
  have hΛ₁_g : (1 / 2 : ℝ) ≤ (Λ₁ (ContinuousMap.toLp 2 μ ℂ g)).re := by
    change (1 / 2 : ℝ) ≤ (ℓ (haarConvSmoothL2 μ ψ (ContinuousMap.toLp 2 μ ℂ g))).re
    rw [haarConvSmoothL2_toLp, haarConvSmooth_def,
      ← ContinuousLinearMap.integral_comp_comm ℓ (integrable_haarConvSmooth_integrand ψ g)]
    have hint_re : Integrable (fun α : G ↦ (ψ α : ℂ) * ℓ (precompSMul (𝕜 := ℂ) α g))
        (TauCeti.haarProb G) :=
      integrable_of_compact_cont ((Complex.continuous_ofReal.comp ψ.continuous).mul
        (ℓ.continuous.comp (continuous_precompSMul (𝕜 := ℂ) g)))
    have h1 : (∫ α : G, ℓ ((ψ α : ℂ) • precompSMul (𝕜 := ℂ) α g) ∂TauCeti.haarProb G).re =
        ∫ α : G, ψ α * (ℓ (precompSMul (𝕜 := ℂ) α g)).re ∂TauCeti.haarProb G := by
      have htmp : (∫ α : G, ℓ ((ψ α : ℂ) • precompSMul (𝕜 := ℂ) α g) ∂TauCeti.haarProb G).re =
          ∫ α : G, ((ψ α : ℂ) * ℓ (precompSMul (𝕜 := ℂ) α g)).re ∂TauCeti.haarProb G := by
        simpa only [map_smul, smul_eq_mul, Complex.reCLM_apply] using
          (ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_re).symm
      exact htmp.trans (integral_congr_ae (Eventually.of_forall fun α ↦ by simp))
    rw [h1]
    have hle : ∀ α : G, (1 / 2 : ℝ) * ψ α ≤ ψ α * (ℓ (precompSMul (𝕜 := ℂ) α g)).re := fun α ↦ by
      by_cases hα : α ∈ {β : G | (1 / 2 : ℝ) < (ℓ (precompSMul (𝕜 := ℂ) β g)).re}
      · have hgt : (1 / 2 : ℝ) < (ℓ (precompSMul (𝕜 := ℂ) α g)).re := hα
        nlinarith [hψ_nonneg α]
      · rw [hψ_supp α hα]; ring_nf; rfl
    calc
      (1 / 2 : ℝ) = ∫ α : G, (1 / 2 : ℝ) * ψ α ∂TauCeti.haarProb G := by
        rw [integral_const_mul, hψ_int, mul_one]
      _ ≤ ∫ α : G, ψ α * (ℓ (precompSMul (𝕜 := ℂ) α g)).re ∂TauCeti.haarProb G :=
        integral_mono ((integrable_of_compact_cont ψ.continuous).const_mul _)
          (integrable_of_compact_cont (ψ.continuous.mul hcont_re)) hle
  intro hg_mem
  have hzero : Λ₁ (ContinuousMap.toLp 2 μ ℂ g) = 0 := hΛ₁_ker hg_mem
  rw [hzero, Complex.zero_re] at hΛ₁_g; linarith

/-- Pullback identity `(toLp 2 μ ℂ '' Y)^{L^2} ∩ C(X) = closure Y` for every `G`-invariant
subspace `Y ⊆ C(X, ℂ)`. -/
theorem comap_toLp_two_closure_eq_self
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.Regular] [SMulInvariantMeasure G X μ]
    {Y : Submodule ℂ C(X, ℂ)} (hY : IsActionInvariant G Y) :
    (Y.map (ContinuousMap.toLp 2 μ ℂ).toLinearMap).topologicalClosure.comap
      (ContinuousMap.toLp 2 μ ℂ).toLinearMap = Y.topologicalClosure := by
  refine le_antisymm (fun g hg ↦ ?_)
    (fun g hg ↦ map_mem_closure (ContinuousMap.toLp 2 μ ℂ).continuous hg fun f hf ↦ ⟨f, hf, rfl⟩)
  by_contra hnot
  exact notMem_topologicalClosure_toLp_two_of_notMem_topologicalClosure μ hY hnot hg

end UniformL2ClosureBridge

end ContinuousFn

namespace LpSpace

/-- **Density of Continuous Functions in Closed `G`-Invariant `L^p(μ)` Subspaces**: for
`1 ≤ p < ∞` and any closed `G`-invariant subspace `Y` of `Lp ℂ p μ`, the continuous slice
`Y ∩ C(X)` has `L^p(μ)`-norm closure equal to `Y`. -/
theorem topologicalClosure_inter_continuousMap_eq_self {G X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X] [MulAction.IsPretransitive G X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.Regular] [SMulInvariantMeasure G X μ]
    {Y : Submodule ℂ (Lp ℂ p μ)} (hY_closed : IsClosed (Y : Set (Lp ℂ p μ)))
    (hY_inv : IsActionInvariant G Y) :
    ((Y.comap (ContinuousMap.toLp p μ ℂ).toLinearMap).map
      (ContinuousMap.toLp p μ ℂ).toLinearMap).topologicalClosure = Y := by
  borelize G
  refine le_antisymm ?_ fun f hfY ↦ ?_
  · rw [← SetLike.coe_subset_coe, Submodule.topologicalClosure_coe]
    exact closure_minimal (by rintro _ ⟨g, hgY, rfl⟩; exact hgY) hY_closed
  · rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
    intro ε hε
    have hcont := continuous_precompSMul (G := G) hp μ f
    have hnhds : {α : G | ‖f - precompSMul (𝕜 := ℂ) p μ α f‖ < ε / 2} ∈ 𝓝 (1 : G) :=
      (isOpen_lt ((continuous_const.sub hcont).norm) continuous_const).mem_nhds
        (by change ‖f - precompSMul (𝕜 := ℂ) p μ (1 : G) f‖ < ε / 2; simp [half_pos hε])
    obtain ⟨ψ, hψ_nonneg, hψ_supp, hψ_int⟩ := exists_continuous_bump_nhds_one hnhds
    let g : C(X, ℂ) := LinearMap.extendOfNorm (ContinuousFn.haarConvSmoothLinear ψ)
      (ContinuousMap.toLp p μ ℂ).toLinearMap f
    have hg : ContinuousMap.toLp p μ ℂ g =
        ∫ α : G, (ψ α : ℂ) • precompSMul (𝕜 := ℂ) p μ α f ∂TauCeti.haarProb G :=
      toLp_extendOfNorm_haarConvSmooth hp μ ψ f
    have hg_mem : g ∈ Y.comap (ContinuousMap.toLp p μ ℂ).toLinearMap := by
      rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, hg]
      exact integral_mem_of_isClosed_submodule hY_closed
        (integrable_haarConvSmoothLp_integrand hp μ ψ f) (fun α ↦ Y.smul_mem _ (hY_inv hfY α))
    refine ⟨ContinuousMap.toLp p μ ℂ g, ⟨g, hg_mem, rfl⟩, ?_⟩
    rw [hg, _root_.dist_eq_norm]
    have hdiff : f - ∫ α : G, (ψ α : ℂ) • precompSMul (𝕜 := ℂ) p μ α f ∂TauCeti.haarProb G =
        ∫ α : G, (ψ α : ℂ) • (f - precompSMul (𝕜 := ℂ) p μ α f) ∂TauCeti.haarProb G := by
      have hint1 : Integrable (fun α : G ↦ (ψ α : ℂ) • f) (TauCeti.haarProb G) :=
        integrable_of_compact_cont
          ((Complex.continuous_ofReal.comp ψ.continuous).smul continuous_const)
      have hint_ψ : Integrable ψ (TauCeti.haarProb G) := integrable_of_compact_cont ψ.continuous
      have h1 : ∫ α : G, (ψ α : ℂ) ∂TauCeti.haarProb G = 1 := by
        simpa [hψ_int] using ((RCLike.ofRealCLM (K := ℂ)).integral_comp_comm hint_ψ)
      have hf_eq : f = ∫ α : G, (ψ α : ℂ) • f ∂TauCeti.haarProb G := by
        rw [integral_smul_const, h1, one_smul]
      nth_rw 1 [hf_eq]
      rw [← integral_sub hint1 (integrable_haarConvSmoothLp_integrand (G := G) hp μ ψ f)]
      exact integral_congr_ae (Eventually.of_forall fun α ↦ by dsimp only; rw [smul_sub])
    rw [hdiff]
    calc
      ‖∫ α : G, (ψ α : ℂ) • (f - precompSMul (𝕜 := ℂ) p μ α f) ∂TauCeti.haarProb G‖
          ≤ ∫ α : G, ‖(ψ α : ℂ) • (f - precompSMul (𝕜 := ℂ) p μ α f)‖ ∂TauCeti.haarProb G :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ α : G, ψ α * (ε / 2) ∂TauCeti.haarProb G := by
        refine integral_mono (integrable_of_compact_cont
            ((Complex.continuous_ofReal.comp ψ.continuous).smul (continuous_const.sub hcont)).norm)
          ((integrable_of_compact_cont ψ.continuous).mul_const _) fun α ↦ ?_
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hψ_nonneg α)]
        by_cases hα : α ∈ {β : G | ‖f - precompSMul (𝕜 := ℂ) p μ β f‖ < ε / 2}
        · exact mul_le_mul_of_nonneg_left (le_of_lt hα) (hψ_nonneg α)
        · rw [hψ_supp α hα]; simp
      _ = ε / 2 := by rw [integral_mul_const, hψ_int, one_mul]
      _ < ε := half_lt_self hε

end LpSpace

end Papers.arxiv_2206_01303
