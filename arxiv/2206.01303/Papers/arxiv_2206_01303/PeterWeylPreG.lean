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

public import Papers.arxiv_2206_01303.GCollection
public import Papers.arxiv_2206_01303.TorusHardy
public import TauCeti.RepresentationTheory.Compact.PeterWeyl

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.RepresentationTheory.Compact.IsotypicBlock.Basic
import TauCeti.RepresentationTheory.Compact.IsotypicBlock.Equivariance
import TauCeti.RepresentationTheory.Compact.SchurOrthogonality

/-!
# Peter–Weyl Pre-`G`-Collections and Finite-Dimensionality of `G`-Minimal Blocks

This module formalizes Remark 2.10 (general existence of a pre-`G`-collection via Peter–Weyl and
non-uniqueness without condition `(*)`) from Section 2 of Samuel A. Hokamp, *Spaces of Bounded
Measurable Functions Invariant Under a Group Action* (`arXiv:2206.01303v1`):

For every compact group `G` acting continuously and transitively on a compact Hausdorff space `X`
with regular `G`-invariant Borel probability measure `μ`, there exists a family `(H_i)_{i ∈ I}`
of closed `G`-minimal subspaces of `C(X, ℂ)` satisfying `(1)`–`(3)` of Definition 2.9
(`IsPreGCollection`), constructed from orthonormal bases of the `K`-fixed subspaces of
irreducible unitary representations of `G` (where `K = MulAction.stabilizer G x₀`). Every closed
`G`-minimal subspace of `C(X, ℂ)` is finite-dimensional. Without condition `(*)`, however, a
pre-`G`-collection need not be unique: on `G = X = Matrix.unitaryGroup (Fin 2) ℂ`, two
pre-`G`-collections can have distinct block sets.

## Main declarations

- `Papers.arxiv_2206_01303.isPreGCollection_of_orthonormalBasis`: parameterized construction of a
  pre-`G`-collection from any family of orthonormal bases of `K`-fixed subspaces.
- `Papers.arxiv_2206_01303.exists_isPreGCollection`: **Remark 2.10 (Peter–Weyl existence)** —
  existence of a pre-`G`-collection `IsPreGCollection G μ H` for any compact `G` acting
  continuously and transitively on a compact Hausdorff space `X`.
- `Papers.arxiv_2206_01303.ContinuousFn.finiteDimensional_of_isClosed_isActionMinimal`: every
  uniformly closed `G`-minimal subspace of `C(X, ℂ)` is finite-dimensional.
- `Papers.arxiv_2206_01303.ContinuousFn.not_unique_isPreGCollection_unitaryTwo`: counterexample on
  `Matrix.unitaryGroup (Fin 2) ℂ` refuting uniqueness of pre-`G`-collections lacking `(*)`.

## Source correspondence

- Remark 2.10 (`main.tex:230-232`): `exists_isPreGCollection`,
  `ContinuousFn.not_unique_isPreGCollection_unitaryTwo`.
-/

public section

namespace Papers.arxiv_2206_01303

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace Topology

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

private theorem norm_toLp_two_sq {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [BorelSpace α] (ν : Measure α) [IsFiniteMeasure ν] (f : C(α, ℂ)) :
    ‖ContinuousMap.toLp 2 ν ℂ f‖ ^ 2 = ∫ a : α, ‖f a‖ ^ 2 ∂ν := by
  let f2 := ContinuousMap.toLp 2 ν ℂ f
  have hi : ⟪f2, f2⟫_ℂ = (‖f2‖ ^ 2 : ℂ) := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f2
  have hi2 : ⟪f2, f2⟫_ℂ = ∫ a, ⟪(f2 : α → ℂ) a, (f2 : α → ℂ) a⟫_ℂ ∂ν := L2.inner_def (𝕜 := ℂ) f2 f2
  have hae : (fun a ↦ ⟪(f2 : α → ℂ) a, (f2 : α → ℂ) a⟫_ℂ) =ᵐ[ν]
      fun a ↦ ((‖f a‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν f] with a ha
    rw [ha, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
  have hint : Integrable (fun a : α ↦ ‖f a‖ ^ 2) ν :=
    ((f.continuous.norm).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hofReal : ∫ a : α, ((‖f a‖ ^ 2 : ℝ) : ℂ) ∂ν = ((∫ a : α, ‖f a‖ ^ 2 ∂ν : ℝ) : ℂ) :=
    (RCLike.ofRealCLM (K := ℂ)).integral_comp_comm hint
  rw [integral_congr_ae hae, hofReal] at hi2
  exact_mod_cast hi.symm.trans hi2

/-! ### Orbit pullback from `X` to `G` -/

section OrbitPullback

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  [MulAction.IsPretransitive G X]

/-- Orbit evaluation `f ↦ (α ↦ f (α • x₀))` as a `ℂ`-linear isometry `C(X, ℂ) →ₗᵢ[ℂ] C(G, ℂ)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ContinuousFn.orbitMapC (x₀ : X) : C(X, ℂ) →ₗᵢ[ℂ] C(G, ℂ) :=
  { toFun := fun f ↦ f.comp ⟨fun α : G ↦ α • x₀, continuous_id.smul continuous_const⟩
    map_add' := fun _ _ ↦ by ext; rfl
    map_smul' := fun _ _ ↦ by ext; rfl
    norm_map' := fun f ↦ by
      refine le_antisymm ?_ ?_
      · exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun α ↦ f.norm_coe_le_norm (α • x₀)
      · exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ by
          obtain ⟨α, rfl⟩ := MulAction.exists_smul_eq G x₀ x
          exact ContinuousMap.norm_coe_le_norm
            (f.comp ⟨fun β : G ↦ β • x₀, continuous_id.smul continuous_const⟩) α }

omit [IsTopologicalGroup G] [T2Space X] in
/-- Unfolding equation for `ContinuousFn.orbitMapC`. -/
theorem ContinuousFn.orbitMapC_def (x₀ : X) (f : C(X, ℂ)) :
    ContinuousFn.orbitMapC (G := G) x₀ f =
      f.comp ⟨fun α : G ↦ α • x₀, continuous_id.smul continuous_const⟩ := rfl

omit [IsTopologicalGroup G] [T2Space X] in
@[simp, grind =]
theorem ContinuousFn.orbitMapC_apply (x₀ : X) (f : C(X, ℂ)) (α : G) :
    ContinuousFn.orbitMapC (G := G) x₀ f α = f (α • x₀) := rfl

omit [T2Space X] in
theorem ContinuousFn.orbitMapC_precompSMul (x₀ : X) (β : G) (f : C(X, ℂ)) :
    ContinuousFn.orbitMapC (G := G) x₀ (ContinuousFn.precompSMul (𝕜 := ℂ) β f) =
      (ContinuousFn.orbitMapC (G := G) x₀ f).comp
        ⟨fun α : G ↦ β * α, continuous_const.mul continuous_id⟩ := by
  ext α; simp [mul_smul]

omit [IsTopologicalGroup G] [T2Space X] in
theorem ContinuousFn.orbitMapC_mulRight_stabilizer (x₀ : X) (f : C(X, ℂ)) (α : G)
    {γ : G} (hγ : γ ∈ MulAction.stabilizer G x₀) :
    ContinuousFn.orbitMapC (G := G) x₀ f (α * γ) = ContinuousFn.orbitMapC (G := G) x₀ f α := by
  simp only [orbitMapC_apply, mul_smul]
  rw [MulAction.mem_stabilizer_iff.mp hγ]

omit [IsTopologicalGroup G] in
/-- Any continuous function on `G` that is right-invariant under `MulAction.stabilizer G x₀`
descends to a continuous function on `X` via `ContinuousFn.orbitMapC x₀`. -/
theorem ContinuousFn.exists_orbitMapC_eq_of_mulRight_stabilizer (x₀ : X) {F : C(G, ℂ)}
    (hF : ∀ (α : G) {γ : G}, γ ∈ MulAction.stabilizer G x₀ → F (α * γ) = F α) :
    ∃ f : C(X, ℂ), ContinuousFn.orbitMapC (G := G) x₀ f = F := by
  let q : G → X := fun α ↦ α • x₀
  have hq_cont : Continuous q := continuous_id.smul continuous_const
  have hq_surj : Function.Surjective q := fun x ↦ MulAction.exists_smul_eq G x₀ x
  have hq_quot : Topology.IsQuotientMap q := (hq_cont.isClosedMap).isQuotientMap hq_cont hq_surj
  let gfun : X → ℂ := fun x ↦ F (Classical.choose (hq_surj x))
  have hgfun_comp : gfun ∘ q = F := by
    ext α
    dsimp only [Function.comp_apply, gfun]
    let α' := Classical.choose (hq_surj (q α))
    have hα' : α' • x₀ = α • x₀ := Classical.choose_spec (hq_surj (q α))
    have hstab : α⁻¹ * α' ∈ MulAction.stabilizer G x₀ := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, hα', inv_smul_smul]
    have hmul : α' = α * (α⁻¹ * α') := by group
    change F α' = F α
    rw [hmul]
    exact hF α hstab
  have hgfun_cont : Continuous gfun := by
    rw [hq_quot.continuous_iff, hgfun_comp]
    exact F.continuous
  refine ⟨⟨gfun, hgfun_cont⟩, ContinuousMap.ext fun α ↦ ?_⟩
  exact congrFun hgfun_comp α

namespace LpSpace

section OrbitL2

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ] [μ.Regular] [SMulInvariantMeasure G X μ]

private theorem norm_toLp_orbitMapC_eq (x₀ : X) (f : C(X, ℂ)) :
    ‖ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ (ContinuousFn.orbitMapC (G := G) x₀ f)‖ =
      ‖ContinuousMap.toLp 2 μ ℂ f‖ := by
  have h1 : ‖ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ
      (ContinuousFn.orbitMapC (G := G) x₀ f)‖ ^ 2 =
      ‖ContinuousMap.toLp 2 μ ℂ f‖ ^ 2 := by
    rw [norm_toLp_two_sq (TauCeti.haarProb G), norm_toLp_two_sq μ]
    let nsq : C(X, ℝ) := ⟨fun x ↦ ‖f x‖ ^ 2, (f.continuous.norm).pow 2⟩
    simpa [nsq] using (integral_eq_integral_haarProb_orbit_real (G := G) μ nsq x₀).symm
  nlinarith [norm_nonneg (ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ
      (ContinuousFn.orbitMapC (G := G) x₀ f)),
    norm_nonneg (ContinuousMap.toLp 2 μ ℂ f)]

private noncomputable def orbitMapL2CLM (x₀ : X) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 (TauCeti.haarProb G) :=
  LinearMap.extendOfNorm
    ((ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ).toLinearMap.comp
      (ContinuousFn.orbitMapC (G := G) x₀).toLinearMap)
    (ContinuousMap.toLp 2 μ ℂ).toLinearMap

private theorem orbitMapL2CLM_toLp (x₀ : X) (u : C(X, ℂ)) :
    orbitMapL2CLM (G := G) μ x₀ (ContinuousMap.toLp 2 μ ℂ u) =
      ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ (ContinuousFn.orbitMapC (G := G) x₀ u) := by
  have hdense : DenseRange (ContinuousMap.toLp 2 μ ℂ) :=
    ContinuousMap.toLp_denseRange ℂ μ ℂ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  let baseLM : C(X, ℂ) →ₗ[ℂ] Lp ℂ 2 (TauCeti.haarProb G) :=
    (ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ).toLinearMap.comp
      (ContinuousFn.orbitMapC (G := G) x₀).toLinearMap
  have hbd : ∃ C : ℝ, ∀ f : C(X, ℂ), ‖baseLM f‖ ≤ C * ‖ContinuousMap.toLp 2 μ ℂ f‖ :=
    ⟨1, fun f ↦ by
      change ‖ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ
        (ContinuousFn.orbitMapC (G := G) x₀ f)‖ ≤ 1 * ‖ContinuousMap.toLp 2 μ ℂ f‖
      rw [one_mul, norm_toLp_orbitMapC_eq μ]⟩
  exact LinearMap.extendOfNorm_eq hdense hbd u

/-- Orbit pullback on `L^2`: the linear isometry `Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 (TauCeti.haarProb G)`
extending `f ↦ (α ↦ f (α • x₀))`. -/
private noncomputable def orbitMapL2 (x₀ : X) :
    Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 (TauCeti.haarProb G) :=
  { (orbitMapL2CLM (G := G) μ x₀).toLinearMap with
    norm_map' := fun f ↦ by
      have hdense : DenseRange (ContinuousMap.toLp 2 μ ℂ) :=
        ContinuousMap.toLp_denseRange ℂ μ ℂ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      rw [eq_comm]
      refine hdense.induction ?_
        (isClosed_eq continuous_norm
          (continuous_norm.comp (orbitMapL2CLM (G := G) μ x₀).continuous)) f
      rintro _ ⟨u, rfl⟩
      change ‖ContinuousMap.toLp 2 μ ℂ u‖ =
        ‖orbitMapL2CLM (G := G) μ x₀ (ContinuousMap.toLp 2 μ ℂ u)‖
      rw [orbitMapL2CLM_toLp, norm_toLp_orbitMapC_eq μ] }

/-- Unfolding on continuous functions for `LpSpace.orbitMapL2`. -/
private theorem orbitMapL2_toLp (x₀ : X) (u : C(X, ℂ)) :
    orbitMapL2 (G := G) μ x₀ (ContinuousMap.toLp 2 μ ℂ u) =
      ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ (ContinuousFn.orbitMapC (G := G) x₀ u) :=
  orbitMapL2CLM_toLp (G := G) μ x₀ u

private theorem orbitMapL2_precompSMul (x₀ : X) (β : G) (f : Lp ℂ 2 μ) :
    orbitMapL2 (G := G) μ x₀ (precompSMul (𝕜 := ℂ) 2 μ β f) =
      TauCeti.leftRegularLp ℂ G β⁻¹ (orbitMapL2 (G := G) μ x₀ f) := by
  have hdense : DenseRange (ContinuousMap.toLp 2 μ ℂ) :=
    ContinuousMap.toLp_denseRange ℂ μ ℂ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  let L₁ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 (TauCeti.haarProb G) :=
    (orbitMapL2 (G := G) μ x₀).toContinuousLinearMap.comp
      (precompSMul (𝕜 := ℂ) 2 μ β).toLinearIsometry.toContinuousLinearMap
  let L₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 (TauCeti.haarProb G) :=
    (TauCeti.leftRegularLp ℂ G β⁻¹).comp
      (orbitMapL2 (G := G) μ x₀).toContinuousLinearMap
  change L₁ f = L₂ f
  refine hdense.induction ?_ (isClosed_eq L₁.continuous L₂.continuous) f
  rintro _ ⟨u, rfl⟩
  simp only [L₁, L₂, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, ← toLp_precompSMul,
    orbitMapL2_toLp, TauCeti.leftRegularLp_toLp, ContinuousFn.orbitMapC_precompSMul]
  congr 2; ext α; simp

private theorem rightRegularLp_orbitMapL2_of_mem_stabilizer (x₀ : X) {γ : G}
    (hγ : γ ∈ MulAction.stabilizer G x₀) (f : Lp ℂ 2 μ) :
    TauCeti.rightRegularLp ℂ G γ (orbitMapL2 (G := G) μ x₀ f) =
      orbitMapL2 (G := G) μ x₀ f := by
  have hdense : DenseRange (ContinuousMap.toLp 2 μ ℂ) :=
    ContinuousMap.toLp_denseRange ℂ μ ℂ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  let L₁ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 (TauCeti.haarProb G) :=
    (TauCeti.rightRegularLp ℂ G γ).comp
      (orbitMapL2 (G := G) μ x₀).toContinuousLinearMap
  let L₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 (TauCeti.haarProb G) :=
    (orbitMapL2 (G := G) μ x₀).toContinuousLinearMap
  change L₁ f = L₂ f
  refine hdense.induction ?_ (isClosed_eq L₁.continuous L₂.continuous) f
  rintro _ ⟨u, rfl⟩
  simp only [L₁, L₂, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    orbitMapL2_toLp, TauCeti.rightRegularLp_toLp]
  congr 2; ext α
  exact ContinuousFn.orbitMapC_mulRight_stabilizer x₀ u α hγ

end OrbitL2

end LpSpace

end OrbitPullback

/-! ### Remark 2.10: Peter–Weyl existence of a pre-`G`-collection -/

section PeterWeylPreG

/-- Subspace of vectors in an irreducible unitary model `m` fixed by the subgroup `K ≤ G`. -/
@[expose, nolint defsWithUnderscore]
def irrepFixedSubspace (G : Type*) [Group G] [TopologicalSpace G]
    (K : Subgroup G) (m : TauCeti.IrrepModel ℂ G) :
    Submodule ℂ (EuclideanSpace ℂ (Fin m.dim)) where
  carrier := {v | ∀ γ ∈ K, m.rep γ v = v}
  zero_mem' _ _ := map_zero _
  add_mem' hv hw γ hγ := by rw [map_add, hv γ hγ, hw γ hγ]
  smul_mem' c v hv γ hγ := by rw [map_smul, hv γ hγ]

theorem irrepFixedSubspace_def (G : Type*) [Group G] [TopologicalSpace G]
    (K : Subgroup G) (m : TauCeti.IrrepModel ℂ G) :
    irrepFixedSubspace G K m =
      { carrier := {v | ∀ γ ∈ K, m.rep γ v = v}
        zero_mem' := fun _ _ ↦ map_zero _
        add_mem' := fun hv hw γ hγ ↦ by rw [map_add, hv γ hγ, hw γ hγ]
        smul_mem' := fun c v hv γ hγ ↦ by rw [map_smul, hv γ hγ] } := rfl

theorem mem_irrepFixedSubspace_iff {G : Type*} [Group G] [TopologicalSpace G]
    {K : Subgroup G} {m : TauCeti.IrrepModel ℂ G} {v : EuclideanSpace ℂ (Fin m.dim)} :
    v ∈ irrepFixedSubspace G K m ↔ ∀ γ ∈ K, m.rep γ v = v := Iff.rfl

private theorem matrixCoeff_mulRight_stabilizer {G X : Type*} [Group G] [TopologicalSpace G]
    [MulAction G X] (x₀ : X) (m : TauCeti.IrrepModel ℂ G)
    (v : irrepFixedSubspace G (MulAction.stabilizer G x₀) m) (w : EuclideanSpace ℂ (Fin m.dim))
    (α : G) {γ : G} (hγ : γ ∈ MulAction.stabilizer G x₀) :
    ContRepresentation.matrixCoeff m.rep m.continuous_rep v.1 w (α * γ) =
      ContRepresentation.matrixCoeff m.rep m.continuous_rep v.1 w α := by
  rw [ContRepresentation.matrixCoeff_apply_mul_right, mem_irrepFixedSubspace_iff.mp v.2 γ hγ]

/-- Map sending `w` in the irreducible model `m` to the continuous function on `X` whose orbit
pullback at `x₀` is the matrix coefficient `α ↦ ⟪m.rep α v, w⟫`. -/
@[nolint defsWithUnderscore]
noncomputable def orbitMatrixCoeffMap {G X : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X] [MulAction.IsPretransitive G X]
    (x₀ : X) (m : TauCeti.IrrepModel ℂ G)
    (v : irrepFixedSubspace G (MulAction.stabilizer G x₀) m) :
    EuclideanSpace ℂ (Fin m.dim) →ₗ[ℂ] C(X, ℂ) where
  toFun w :=
    Classical.choose (ContinuousFn.exists_orbitMapC_eq_of_mulRight_stabilizer x₀
      (F := ContRepresentation.matrixCoeff m.rep m.continuous_rep v.1 w)
      (matrixCoeff_mulRight_stabilizer x₀ m v w))
  map_add' w₁ w₂ := by
    apply (ContinuousFn.orbitMapC (G := G) x₀).injective
    have hspec : ∀ w, ContinuousFn.orbitMapC (G := G) x₀
        (Classical.choose (ContinuousFn.exists_orbitMapC_eq_of_mulRight_stabilizer x₀
          (F := ContRepresentation.matrixCoeff m.rep m.continuous_rep v.1 w)
          (matrixCoeff_mulRight_stabilizer x₀ m v w))) =
        ContRepresentation.matrixCoeff m.rep m.continuous_rep v.1 w :=
      fun w ↦ Classical.choose_spec
        (ContinuousFn.exists_orbitMapC_eq_of_mulRight_stabilizer x₀
          (F := ContRepresentation.matrixCoeff m.rep m.continuous_rep v.1 w)
          (matrixCoeff_mulRight_stabilizer x₀ m v w))
    rw [map_add, hspec, hspec, hspec, ContRepresentation.matrixCoeff_add_right]
  map_smul' c w := by
    apply (ContinuousFn.orbitMapC (G := G) x₀).injective
    have hspec : ∀ w', ContinuousFn.orbitMapC (G := G) x₀
        (Classical.choose (ContinuousFn.exists_orbitMapC_eq_of_mulRight_stabilizer x₀
          (F := ContRepresentation.matrixCoeff m.rep m.continuous_rep v.1 w')
          (matrixCoeff_mulRight_stabilizer x₀ m v w'))) =
        ContRepresentation.matrixCoeff m.rep m.continuous_rep v.1 w' :=
      fun w' ↦ Classical.choose_spec
        (ContinuousFn.exists_orbitMapC_eq_of_mulRight_stabilizer x₀
          (F := ContRepresentation.matrixCoeff m.rep m.continuous_rep v.1 w')
          (matrixCoeff_mulRight_stabilizer x₀ m v w'))
    rw [RingHom.id_apply, map_smul, hspec, hspec, ContRepresentation.matrixCoeff_smul_right]

/-- Orbit pullback of `orbitMatrixCoeffMap` equals the matrix coefficient on `G`. -/
theorem orbitMapC_orbitMatrixCoeffMap {G X : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X] [MulAction.IsPretransitive G X]
    (x₀ : X) (m : TauCeti.IrrepModel ℂ G)
    (v : irrepFixedSubspace G (MulAction.stabilizer G x₀) m) (w : EuclideanSpace ℂ (Fin m.dim)) :
    ContinuousFn.orbitMapC (G := G) x₀ (orbitMatrixCoeffMap x₀ m v w) =
      ContRepresentation.matrixCoeff m.rep m.continuous_rep v.1 w :=
  Classical.choose_spec
    (ContinuousFn.exists_orbitMapC_eq_of_mulRight_stabilizer x₀
      (F := ContRepresentation.matrixCoeff m.rep m.continuous_rep v.1 w)
      (matrixCoeff_mulRight_stabilizer x₀ m v w))

/-- Pointwise evaluation of `orbitMatrixCoeffMap` along the `G`-orbit of `x₀`. -/
theorem orbitMatrixCoeffMap_apply {G X : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X] [MulAction.IsPretransitive G X]
    (x₀ : X) (m : TauCeti.IrrepModel ℂ G)
    (v : irrepFixedSubspace G (MulAction.stabilizer G x₀) m) (w : EuclideanSpace ℂ (Fin m.dim))
    (α : G) :
    orbitMatrixCoeffMap x₀ m v w (α • x₀) =
      ContRepresentation.matrixCoeff m.rep m.continuous_rep v.1 w α :=
  ContinuousMap.congr_fun (orbitMapC_orbitMatrixCoeffMap x₀ m v w) α

private theorem orbitMatrixCoeffMap_injective {G X : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X] [MulAction.IsPretransitive G X]
    (x₀ : X) (m : TauCeti.IrrepModel ℂ G)
    {v : irrepFixedSubspace G (MulAction.stabilizer G x₀) m} (hv : v ≠ 0) :
    Function.Injective (orbitMatrixCoeffMap x₀ m v) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have hmc : ContRepresentation.matrixCoeff m.rep m.continuous_rep v.1 w = 0 := by
    rw [← orbitMapC_orbitMatrixCoeffMap x₀ m v w, hw, map_zero]
  let S : Submodule ℂ (EuclideanSpace ℂ (Fin m.dim)) :=
    Submodule.span ℂ (Set.range fun g : G ↦ m.rep g v.1)
  have hS_inv : ∀ g : G, ∀ u ∈ S, m.rep g u ∈ S := by
    intro g u hu
    induction hu using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨h, rfl⟩
      have hmul : m.rep (g * h) v.1 = m.rep g (m.rep h v.1) := by simp [map_mul]
      rw [← hmul]
      exact Submodule.subset_span ⟨g * h, rfl⟩
    | zero => simp
    | add _ _ _ _ hu₁ hu₂ => rw [map_add]; exact S.add_mem hu₁ hu₂
    | smul c _ _ hu₁ => rw [map_smul]; exact S.smul_mem c hu₁
  have hS_ne : (⟨S, hS_inv⟩ : Subrepresentation m.rep.toRepresentation) ≠ ⊥ := by
    intro hbot
    have hbot' : S = ⊥ := congrArg Subrepresentation.toSubmodule hbot
    have hvS : v.1 ∈ S := Submodule.subset_span ⟨1, by simp⟩
    rw [hbot', Submodule.mem_bot] at hvS
    exact hv (Subtype.ext hvS)
  have hS_top' : (⟨S, hS_inv⟩ : Subrepresentation m.rep.toRepresentation) = ⊤ :=
    (m.isIrreducible.eq_bot_or_eq_top ⟨S, hS_inv⟩).resolve_left hS_ne
  have hS_top : S = ⊤ := congrArg Subrepresentation.toSubmodule hS_top'
  have horth : ∀ u ∈ S, ⟪u, w⟫_ℂ = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨g, rfl⟩
      have h0 := ContinuousMap.congr_fun hmc g
      simpa [ContRepresentation.matrixCoeff_apply] using h0
    | zero => simp
    | add _ _ _ _ hu₁ hu₂ => rw [inner_add_left, hu₁, hu₂, add_zero]
    | smul c _ _ hu₁ => rw [inner_smul_left, hu₁, mul_zero]
  have hself : ⟪w, w⟫_ℂ = 0 := horth w (hS_top ▸ Submodule.mem_top)
  exact inner_self_eq_zero.mp hself

private theorem precompSMul_orbitMatrixCoeffMap {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X] [MulAction.IsPretransitive G X]
    (x₀ : X) (m : TauCeti.IrrepModel ℂ G)
    (v : irrepFixedSubspace G (MulAction.stabilizer G x₀) m)
    (β : G) (w : EuclideanSpace ℂ (Fin m.dim)) :
    ContinuousFn.precompSMul (𝕜 := ℂ) β (orbitMatrixCoeffMap x₀ m v w) =
      orbitMatrixCoeffMap x₀ m v (m.rep β⁻¹ w) := by
  apply (ContinuousFn.orbitMapC (G := G) x₀).injective
  rw [orbitMapC_orbitMatrixCoeffMap]
  ext α
  have hmc := DFunLike.congr_fun
    (ContRepresentation.matrixCoeff_comp_mulLeft m.continuous_rep m.isUnitary v.1 w β) α
  simpa [ContinuousFn.orbitMapC_precompSMul, orbitMapC_orbitMatrixCoeffMap] using hmc

private theorem isClosed_and_isActionMinimal_range_orbitMatrixCoeffMap
    {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
    [MulAction.IsPretransitive G X]
    (x₀ : X) (m : TauCeti.IrrepModel ℂ G)
    {v : irrepFixedSubspace G (MulAction.stabilizer G x₀) m} (hv : v ≠ 0) :
    IsClosed (LinearMap.range (orbitMatrixCoeffMap x₀ m v) : Set C(X, ℂ)) ∧
      ContinuousFn.IsActionMinimal G (LinearMap.range (orbitMatrixCoeffMap x₀ m v)) := by
  let W := LinearMap.range (orbitMatrixCoeffMap x₀ m v)
  have hfin : FiniteDimensional ℂ W := Module.Finite.range _
  have hclosed : IsClosed (W : Set C(X, ℂ)) := W.isClosed_of_finiteDimensional
  have hinj := orbitMatrixCoeffMap_injective x₀ m hv
  have hne : W ≠ ⊥ := by
    intro hbot
    have hmem : orbitMatrixCoeffMap x₀ m v v.1 ∈ W := ⟨v.1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have hv0 : v.1 = 0 := hinj (by simpa using hmem)
    exact hv (Subtype.ext hv0)
  have hinv : ContinuousFn.IsActionInvariant G W := by
    rintro _ ⟨w, rfl⟩ β
    rw [precompSMul_orbitMatrixCoeffMap]
    exact ⟨m.rep β⁻¹ w, rfl⟩
  refine ⟨hclosed, hne, hinv, fun Z hZW hZinv ↦ ?_⟩
  let Z' : Submodule ℂ (EuclideanSpace ℂ (Fin m.dim)) :=
    Z.comap (orbitMatrixCoeffMap x₀ m v)
  have hZ'_inv : ∀ g : G, ∀ w ∈ Z', m.rep g w ∈ Z' := by
    intro g w hw
    rw [Submodule.mem_comap, ← inv_inv g, ← precompSMul_orbitMatrixCoeffMap]
    exact hZinv hw g⁻¹
  rcases m.isIrreducible.eq_bot_or_eq_top ⟨Z', hZ'_inv⟩ with hbot | htop
  · left
    have hbot' : Z' = ⊥ := congrArg Subrepresentation.toSubmodule hbot
    rw [Submodule.eq_bot_iff]
    rintro z hz
    rcases hZW hz with ⟨w, rfl⟩
    have hw : w ∈ Z' := hz
    rw [hbot', Submodule.mem_bot] at hw
    rw [hw, map_zero]
  · right
    have htop' : Z' = ⊤ := congrArg Subrepresentation.toSubmodule htop
    refine le_antisymm hZW ?_
    rintro _ ⟨w, rfl⟩
    have hw : w ∈ Z' := htop' ▸ Submodule.mem_top
    exact hw

/-- **Remark 2.10 (Peter–Weyl pre-`G`-collection from bases of `K`-fixed subspaces)**:
any choice of orthonormal bases `b i` of the stabilizer-fixed subspaces `irrepFixedSubspace G
(MulAction.stabilizer G x₀) i.model` yields a pre-`G`-collection indexed by `Σ i, ι i`. -/
theorem isPreGCollection_of_orthonormalBasis
    (G : Type*) {X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X] [MulAction.IsPretransitive G X]
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.Regular] [SMulInvariantMeasure G X μ]
    (x₀ : X) {ι : TauCeti.IrrepClass ℂ G → Type*} [∀ i, Fintype (ι i)]
    (b : ∀ i : TauCeti.IrrepClass ℂ G,
      OrthonormalBasis (ι i) ℂ (irrepFixedSubspace G (MulAction.stabilizer G x₀) i.model)) :
    IsPreGCollection G μ
      (fun p : Σ i : TauCeti.IrrepClass ℂ G, ι i ↦
        LinearMap.range (orbitMatrixCoeffMap x₀ p.1.model (b p.1 p.2))) := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let H : (Σ i : TauCeti.IrrepClass ℂ G, ι i) → Submodule ℂ C(X, ℂ) :=
    fun p ↦ LinearMap.range (orbitMatrixCoeffMap x₀ p.1.model (b p.1 p.2))
  have hb_ne : ∀ (i : TauCeti.IrrepClass ℂ G) (a : ι i), b i a ≠ 0 := fun i a h0 ↦ by
    have hnorm := (b i).orthonormal.1 a
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  refine ⟨fun p ↦ isClosed_and_isActionMinimal_range_orbitMatrixCoeffMap x₀ p.1.model
      (hb_ne p.1 p.2), ?_, ?_⟩
  · intro p q hpq f₁ hf₁ f₂ hf₂
    rcases hf₁ with ⟨w₁, rfl⟩
    rcases hf₂ with ⟨w₂, rfl⟩
    have hint_eq : ∫ x, (orbitMatrixCoeffMap x₀ p.1.model (b p.1 p.2) w₁) x *
        starRingEnd ℂ ((orbitMatrixCoeffMap x₀ q.1.model (b q.1 q.2) w₂) x) ∂μ =
        ⟪LpSpace.orbitMapL2 (G := G) μ x₀ (ContinuousMap.toLp 2 μ ℂ
            (orbitMatrixCoeffMap x₀ q.1.model (b q.1 q.2) w₂)),
          LpSpace.orbitMapL2 (G := G) μ x₀ (ContinuousMap.toLp 2 μ ℂ
            (orbitMatrixCoeffMap x₀ p.1.model (b p.1 p.2) w₁))⟫_ℂ := by
      rw [(LpSpace.orbitMapL2 (G := G) μ x₀).inner_map_map, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ
          (orbitMatrixCoeffMap x₀ p.1.model (b p.1 p.2) w₁),
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ
          (orbitMatrixCoeffMap x₀ q.1.model (b q.1 q.2) w₂)] with x hx₁ hx₂
      rw [hx₁, hx₂, RCLike.inner_apply, mul_comm]
    rw [hint_eq, LpSpace.orbitMapL2_toLp, LpSpace.orbitMapL2_toLp,
      orbitMapC_orbitMatrixCoeffMap, orbitMapC_orbitMatrixCoeffMap,
      ← ContRepresentation.matrixCoeffLp_def, ← ContRepresentation.matrixCoeffLp_def]
    by_cases hij : q.1 = p.1
    · rcases p with ⟨i, a⟩; rcases q with ⟨j, a'⟩
      dsimp only at hij; subst hij
      have haa' : a' ≠ a := fun h ↦ hpq (by subst h; rfl)
      rw [ContRepresentation.schur_orthogonality_self j.model.rep j.model.continuous_rep
        j.model.isUnitary j.model.isIrreducible]
      have horth : ⟪(b j a' : EuclideanSpace ℂ (Fin j.model.dim)),
          (b j a : EuclideanSpace ℂ (Fin j.model.dim))⟫_ℂ = 0 :=
        (b j).orthonormal.2 haa'
      rw [horth, map_zero, zero_mul, mul_zero]
    · exact ContRepresentation.schur_orthogonality q.1.model.rep q.1.model.continuous_rep
        p.1.model.rep p.1.model.continuous_rep p.1.model.isUnitary
        q.1.model.isIrreducible p.1.model.isIrreducible
        ((TauCeti.isIrrepSkeleton_model ℂ G).pairwise_isEmpty_equiv hij) _ _ _ _
  · let V : (Σ i : TauCeti.IrrepClass ℂ G, ι i) → Submodule ℂ (Lp ℂ 2 μ) :=
      fun p ↦ (H p).map (ContinuousMap.toLp 2 μ ℂ).toLinearMap
    have hfin : ∀ p, FiniteDimensional ℂ (V p) := fun p ↦ by
      have : FiniteDimensional ℂ (H p) := Module.Finite.range _
      exact Module.Finite.map _ _
    have : ∀ p, CompleteSpace (V p) := fun p ↦ FiniteDimensional.completeSpace ℂ (V p)
    have horth_fam : OrthogonalFamily ℂ
        (fun p ↦ ↥(V p)) (fun p ↦ (V p).subtypeₗᵢ) := by
      intro p q hpq u v
      rcases u.2 with ⟨f₁, hf₁, hfu⟩; rcases v.2 with ⟨f₂, hf₂, hgv⟩
      change ⟪u.1, v.1⟫_ℂ = 0; rw [← hfu, ← hgv]
      change ⟪ContinuousMap.toLp 2 μ ℂ f₁, ContinuousMap.toLp 2 μ ℂ f₂⟫_ℂ = 0
      rw [L2.inner_def]
      have hae : (fun x ↦ ⟪(ContinuousMap.toLp 2 μ ℂ f₁ : X → ℂ) x,
          (ContinuousMap.toLp 2 μ ℂ f₂ : X → ℂ) x⟫_ℂ) =ᵐ[μ]
          fun x ↦ f₂ x * starRingEnd ℂ (f₁ x) := by
        filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ f₁,
          ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ f₂] with x hx₁ hx₂
        rw [hx₁, hx₂, RCLike.inner_apply, mul_comm]
      rw [integral_congr_ae hae]
      rcases hf₁ with ⟨w₁, rfl⟩; rcases hf₂ with ⟨w₂, rfl⟩
      have hint_eq : ∫ x, (orbitMatrixCoeffMap x₀ q.1.model (b q.1 q.2) w₂) x *
          starRingEnd ℂ ((orbitMatrixCoeffMap x₀ p.1.model (b p.1 p.2) w₁) x) ∂μ =
          ⟪LpSpace.orbitMapL2 (G := G) μ x₀ (ContinuousMap.toLp 2 μ ℂ
              (orbitMatrixCoeffMap x₀ p.1.model (b p.1 p.2) w₁)),
            LpSpace.orbitMapL2 (G := G) μ x₀ (ContinuousMap.toLp 2 μ ℂ
              (orbitMatrixCoeffMap x₀ q.1.model (b q.1 q.2) w₂))⟫_ℂ := by
        rw [(LpSpace.orbitMapL2 (G := G) μ x₀).inner_map_map, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ
            (orbitMatrixCoeffMap x₀ p.1.model (b p.1 p.2) w₁),
          ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ
            (orbitMatrixCoeffMap x₀ q.1.model (b q.1 q.2) w₂)] with x hx₁ hx₂
        rw [hx₁, hx₂, RCLike.inner_apply, mul_comm]
      rw [hint_eq, LpSpace.orbitMapL2_toLp, LpSpace.orbitMapL2_toLp,
        orbitMapC_orbitMatrixCoeffMap, orbitMapC_orbitMatrixCoeffMap,
        ← ContRepresentation.matrixCoeffLp_def, ← ContRepresentation.matrixCoeffLp_def]
      by_cases hij : p.1 = q.1
      · rcases p with ⟨i, a⟩; rcases q with ⟨j, a'⟩
        dsimp only at hij; subst hij
        have haa' : a ≠ a' := fun h ↦ hpq (by subst h; rfl)
        rw [ContRepresentation.schur_orthogonality_self i.model.rep i.model.continuous_rep
          i.model.isUnitary i.model.isIrreducible]
        have horth : ⟪(b i a : EuclideanSpace ℂ (Fin i.model.dim)),
            (b i a' : EuclideanSpace ℂ (Fin i.model.dim))⟫_ℂ = 0 :=
          (b i).orthonormal.2 haa'
        rw [horth, map_zero, zero_mul, mul_zero]
      · exact ContRepresentation.schur_orthogonality p.1.model.rep p.1.model.continuous_rep
          q.1.model.rep q.1.model.continuous_rep q.1.model.isUnitary
          p.1.model.isIrreducible q.1.model.isIrreducible
          ((TauCeti.isIrrepSkeleton_model ℂ G).pairwise_isEmpty_equiv hij) _ _ _ _
    refine IsHilbertSum.mkInternal V horth_fam ?_
    rw [top_le_iff, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro f hf_orth
    let F : Lp ℂ 2 (TauCeti.haarProb G) := LpSpace.orbitMapL2 (G := G) μ x₀ f
    have hF_right : ∀ γ ∈ MulAction.stabilizer G x₀, TauCeti.rightRegularLp ℂ G γ F = F :=
      fun γ hγ ↦ LpSpace.rightRegularLp_orbitMapL2_of_mem_stabilizer μ x₀ hγ f
    have hF_fixed : ∀ (i : TauCeti.IrrepClass ℂ G)
        (v : irrepFixedSubspace G (MulAction.stabilizer G x₀) i.model)
        (w : EuclideanSpace ℂ (Fin i.model.dim)),
        ⟪ContRepresentation.matrixCoeffLp i.model.rep i.model.continuous_rep v.1 w, F⟫_ℂ = 0 := by
      intro i v w
      have hv_span : v ∈ Submodule.span ℂ (Set.range (b i)) := by
        rw [← OrthonormalBasis.coe_toBasis, (b i).toBasis.span_eq]; trivial
      induction hv_span using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨a, rfl⟩
        have hmemV : ContinuousMap.toLp 2 μ ℂ
            (orbitMatrixCoeffMap x₀ i.model (b i a) w) ∈ V ⟨i, a⟩ :=
          ⟨_, ⟨w, rfl⟩, rfl⟩
        have h0 : ⟪ContinuousMap.toLp 2 μ ℂ
            (orbitMatrixCoeffMap x₀ i.model (b i a) w), f⟫_ℂ = 0 :=
          (Submodule.mem_orthogonal _ _).mp hf_orth _ (le_iSup V ⟨i, a⟩ hmemV)
        rw [← (LpSpace.orbitMapL2 (G := G) μ x₀).inner_map_map, LpSpace.orbitMapL2_toLp,
          orbitMapC_orbitMatrixCoeffMap, ← ContRepresentation.matrixCoeffLp_def] at h0
        exact h0
      | zero => simp
      | add u₁ u₂ _ _ hu₁ hu₂ =>
        change ⟪ContRepresentation.matrixCoeffLp i.model.rep i.model.continuous_rep
            (u₁.1 + u₂.1) w, F⟫_ℂ = 0
        rw [ContRepresentation.matrixCoeffLp_add_left, inner_add_left, hu₁, hu₂, add_zero]
      | smul c u₁ _ hu₁ =>
        change ⟪ContRepresentation.matrixCoeffLp i.model.rep i.model.continuous_rep
            (c • u₁.1) w, F⟫_ℂ = 0
        rw [ContRepresentation.matrixCoeffLp_smul_left, inner_smul_left, hu₁, mul_zero]
    let K := MulAction.stabilizer G x₀
    have hK_closed : IsClosed (K : Set G) :=
      isClosed_eq (continuous_id.smul continuous_const) continuous_const
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK_closed.isCompact
    let _ : MeasurableSpace K := borel K
    have _ : BorelSpace K := ⟨rfl⟩
    have hF_blocks : F ∈ (⨆ i : TauCeti.IrrepClass ℂ G, TauCeti.peterWeylBlock i.model)ᗮ := by
      rw [TauCeti.iSup_peterWeylBlock_eq_span_peterWeylFamily
        (fun i : TauCeti.IrrepClass ℂ G ↦ i.model), Submodule.mem_orthogonal]
      intro u hu
      induction hu using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨⟨i, a, b_idx⟩, rfl⟩
        rw [TauCeti.peterWeylFamily_apply, inner_smul_left]
        let v := i.model.basis a
        let w := i.model.basis b_idx
        suffices hinner0 :
            ⟪ContRepresentation.matrixCoeffLp i.model.rep i.model.continuous_rep v w, F⟫_ℂ = 0 by
          rw [hinner0, mul_zero]
        let vK : EuclideanSpace ℂ (Fin i.model.dim) :=
          ∫ γ : K, i.model.rep (γ : G) v ∂TauCeti.haarProb K
        have hv_cont : Continuous (fun γ : K ↦ i.model.rep (γ : G) v) :=
          ((i.model.continuous_rep.comp continuous_subtype_val).clm_apply continuous_const)
        have hv_int : Integrable (fun γ : K ↦ i.model.rep (γ : G) v) (TauCeti.haarProb K) :=
          hv_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hvK_mem : vK ∈ irrepFixedSubspace G K i.model := by
          intro γ₀ hγ₀
          let γ₀' : K := ⟨γ₀, hγ₀⟩
          have hcomm := (i.model.rep γ₀).toContinuousLinearMap.integral_comp_comm hv_int
          change ((i.model.rep γ₀).toContinuousLinearMap) vK = vK
          rw [← hcomm]
          have hfun : (fun γ : K ↦
              ((i.model.rep γ₀).toContinuousLinearMap) (i.model.rep (γ : G) v)) =
              fun γ : K ↦ i.model.rep ((γ₀' * γ : K) : G) v := by
            ext γ; simp [γ₀', map_mul]
          rw [hfun]
          exact (MeasureTheory.measurePreserving_mul_left (TauCeti.haarProb K) γ₀').integral_comp
            (Homeomorph.mulLeft γ₀').measurableEmbedding (fun γ : K ↦ i.model.rep (γ : G) v)
        let Φ : EuclideanSpace ℂ (Fin i.model.dim) →ₗ[ℂ] ℂ :=
          { toFun := fun u ↦
              ⟪ContRepresentation.matrixCoeffLp i.model.rep i.model.continuous_rep u w, F⟫_ℂ
            map_add' := fun u₁ u₂ ↦ by
              rw [ContRepresentation.matrixCoeffLp_add_left, inner_add_left]
            map_smul' := fun c u ↦ by
              change ⟪ContRepresentation.matrixCoeffLp i.model.rep i.model.continuous_rep
                  (c • u) w, F⟫_ℂ =
                c • ⟪ContRepresentation.matrixCoeffLp i.model.rep i.model.continuous_rep u w, F⟫_ℂ
              rw [ContRepresentation.matrixCoeffLp_smul_left, inner_smul_left,
                Complex.conj_conj, smul_eq_mul] }
        let ΦCLM : EuclideanSpace ℂ (Fin i.model.dim) →L[ℂ] ℂ :=
          Φ.toContinuousLinearMap
        have hΦ_vK : ΦCLM vK = 0 := hF_fixed i ⟨vK, hvK_mem⟩ w
        have hΦ_const : ∀ γ : K, ΦCLM (i.model.rep (γ : G) v) = ΦCLM v := by
          intro γ
          change ⟪ContRepresentation.matrixCoeffLp i.model.rep i.model.continuous_rep
              (i.model.rep (γ : G) v) w, F⟫_ℂ =
            ⟪ContRepresentation.matrixCoeffLp i.model.rep i.model.continuous_rep v w, F⟫_ℂ
          have hright_mc :
              ContRepresentation.matrixCoeffLp i.model.rep i.model.continuous_rep
                  (i.model.rep (γ : G) v) w =
                TauCeti.rightRegularLp ℂ G (γ : G)
                  (ContRepresentation.matrixCoeffLp i.model.rep i.model.continuous_rep v w) := by
            symm
            rw [ContRepresentation.matrixCoeffLp_def, TauCeti.rightRegularLp_toLp,
              ContRepresentation.matrixCoeff_comp_mulRight, ← ContRepresentation.matrixCoeffLp_def]
          rw [hright_mc, (TauCeti.isUnitary_rightRegularLp ℂ G).inner_map_left,
            hF_right (γ : G)⁻¹ (K.inv_mem γ.2)]
        have hcomm := ΦCLM.integral_comp_comm hv_int
        have hval : ΦCLM vK = ΦCLM v := by
          change ΦCLM (∫ γ : K, i.model.rep (γ : G) v ∂TauCeti.haarProb K) = ΦCLM v
          rw [← hcomm]
          simp_rw [hΦ_const, integral_const]
          simp [Measure.real]
        change ΦCLM v = 0
        rw [← hval]
        exact hΦ_vK
      | zero => simp
      | add _ _ _ _ hu₁ hu₂ => rw [inner_add_left, hu₁, hu₂, add_zero]
      | smul c _ _ hu₁ => rw [inner_smul_left, hu₁, mul_zero]
    have hbot := TauCeti.orthogonal_iSup_peterWeylBlock_eq_bot
      (TauCeti.isIrrepSkeleton_model ℂ G)
    rw [hbot, Submodule.mem_bot] at hF_blocks
    exact (LpSpace.orbitMapL2 (G := G) μ x₀).injective (by simpa [F] using hF_blocks)

/-- **Remark 2.10 (Peter–Weyl existence of a pre-`G`-collection)**: for any compact group `G`
acting continuously and transitively on a compact Hausdorff space `X` equipped with a regular
`G`-invariant Borel probability measure `μ`, there exists a family `H : I → Submodule ℂ C(X, ℂ)`
satisfying `(1)`–`(3)` of Definition 2.9 (`IsPreGCollection`). -/
theorem exists_isPreGCollection.{u, v} (G : Type u) {X : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
    [MulAction.IsPretransitive G X] (μ : Measure X) [IsProbabilityMeasure μ] [μ.Regular]
    [SMulInvariantMeasure G X μ] :
    ∃ (I : Type u) (H : I → Submodule ℂ C(X, ℂ)), IsPreGCollection G μ H := by
  have hXne : Nonempty X := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    exact IsProbabilityMeasure.ne_zero μ (Measure.eq_zero_of_isEmpty μ)
  let x₀ : X := Classical.arbitrary X
  let b : ∀ i : TauCeti.IrrepClass ℂ G,
      OrthonormalBasis
        (Fin (Module.finrank ℂ (irrepFixedSubspace G (MulAction.stabilizer G x₀) i.model)))
        ℂ (irrepFixedSubspace G (MulAction.stabilizer G x₀) i.model) :=
    fun i ↦ stdOrthonormalBasis ℂ _
  exact ⟨_, _, isPreGCollection_of_orthonormalBasis G μ x₀ b⟩

/-- **Finite-dimensionality of closed `G`-minimal subspaces**: every uniformly closed
`G`-minimal subspace `W ≤ C(X, ℂ)` is finite-dimensional over `ℂ`. -/
theorem ContinuousFn.finiteDimensional_of_isClosed_isActionMinimal
    {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
    [MulAction.IsPretransitive G X] (μ : Measure X) [IsProbabilityMeasure μ] [μ.Regular]
    [SMulInvariantMeasure G X μ] {W : Submodule ℂ C(X, ℂ)}
    (hW_closed : IsClosed (W : Set C(X, ℂ))) (hW_min : ContinuousFn.IsActionMinimal G W) :
    FiniteDimensional ℂ W := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  have hXne : Nonempty X := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    exact IsProbabilityMeasure.ne_zero μ (Measure.eq_zero_of_isEmpty μ)
  let x₀ : X := Classical.arbitrary X
  obtain ⟨u, huW, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_min.ne_bot
  have hopen : μ.IsOpenPosMeasure := isOpenPosMeasure_of_regular_smulInvariantMeasure G μ
  have hu_lp_ne : ContinuousMap.toLp 2 μ ℂ u ≠ 0 := fun h ↦
    hu_ne ((ContinuousMap.toLp_injective (p := 2) (μ := μ) (𝕜 := ℂ)) (by simpa using h))
  let F : Lp ℂ 2 (TauCeti.haarProb G) :=
    LpSpace.orbitMapL2 (G := G) μ x₀ (ContinuousMap.toLp 2 μ ℂ u)
  have hF_ne : F ≠ 0 := fun h ↦ hu_lp_ne ((LpSpace.orbitMapL2 (G := G) μ x₀).injective
    (by simpa [F] using h))
  have hex_i : ∃ i : TauCeti.IrrepClass ℂ G,
      TauCeti.peterWeylBlockAveraging i.model F ≠ 0 := by
    by_contra hall
    push Not at hall
    have hF_orth : F ∈ (⨆ i : TauCeti.IrrepClass ℂ G, TauCeti.peterWeylBlock i.model)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      have : (⨆ i : TauCeti.IrrepClass ℂ G, TauCeti.peterWeylBlock i.model) ≤
          (Submodule.span ℂ {F})ᗮ := by
        refine iSup_le fun i w hw ↦ ?_
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
        have hproj : (TauCeti.peterWeylBlock i.model).starProjection F = 0 := by
          rw [← TauCeti.peterWeylBlockAveraging_eq_starProjection
            (TauCeti.isIrrepSkeleton_model ℂ G) i]
          exact hall i
        calc
          ⟪w, F⟫_ℂ = ⟪(TauCeti.peterWeylBlock i.model).starProjection w, F⟫_ℂ := by
            rw [(TauCeti.peterWeylBlock i.model).starProjection_eq_self_iff.mpr hw]
          _ = ⟪w, (TauCeti.peterWeylBlock i.model).starProjection F⟫_ℂ :=
            Submodule.inner_starProjection_left_eq_right _ w F
          _ = 0 := by rw [hproj, inner_zero_right]
      exact (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (this hv))
    have hbot := TauCeti.orthogonal_iSup_peterWeylBlock_eq_bot
      (TauCeti.isIrrepSkeleton_model ℂ G)
    rw [hbot, Submodule.mem_bot] at hF_orth
    exact hF_ne hF_orth
  obtain ⟨i, hi_ne⟩ := hex_i
  let k : C(G, ℂ) := (i.model.dim : ℂ) •
    star (ContRepresentation.character i.model.rep i.model.continuous_rep)
  let hint_u : Integrable (fun α : G ↦ k α • ContinuousFn.precompSMul (𝕜 := ℂ) α⁻¹ u)
      (TauCeti.haarProb G) :=
    (k.continuous.smul ((ContinuousFn.continuous_precompSMul (G := G) u).comp
      continuous_inv)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let Tu : C(X, ℂ) := ∫ α : G, k α • ContinuousFn.precompSMul (𝕜 := ℂ) α⁻¹ u ∂TauCeti.haarProb G
  have hTu_mem : Tu ∈ W :=
    integral_mem_of_isClosed_submodule hW_closed hint_u fun α ↦
      W.smul_mem (k α) (hW_min.isActionInvariant huW α⁻¹)
  have hTu_orb : LpSpace.orbitMapL2 (G := G) μ x₀ (ContinuousMap.toLp 2 μ ℂ Tu) =
      TauCeti.peterWeylBlockAveraging i.model F := by
    let Tmap : C(X, ℂ) →L[ℂ] Lp ℂ 2 (TauCeti.haarProb G) :=
      (LpSpace.orbitMapL2 (G := G) μ x₀).toContinuousLinearMap.comp (ContinuousMap.toLp 2 μ ℂ)
    rw [TauCeti.peterWeylBlockAveraging_def]
    change Tmap Tu = TauCeti.convolutionOperator k F
    rw [← Tmap.integral_comp_comm hint_u,
      TauCeti.convolutionOperator_apply_eq_integral_leftRegularLp k F]
    refine integral_congr_ae (Eventually.of_forall fun α ↦ ?_)
    simp only [Tmap, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      map_smul, LpSpace.toLp_precompSMul, LpSpace.orbitMapL2_precompSMul, inv_inv, F]
  have hTu_ne : Tu ≠ 0 := fun h0 ↦ hi_ne (by
    rw [← hTu_orb, h0, map_zero, map_zero])
  let Z : Submodule ℂ C(X, ℂ) :=
    W ⊓ (TauCeti.peterWeylBlock i.model).comap
      (((LpSpace.orbitMapL2 (G := G) μ x₀).toLinearMap).comp
        (ContinuousMap.toLp 2 μ ℂ).toLinearMap)
  have hZ_le : Z ≤ W := inf_le_left
  have hZ_ne : Z ≠ ⊥ := by
    intro hbot
    have hTu_Z : Tu ∈ Z := ⟨hTu_mem, by
      change LpSpace.orbitMapL2 (G := G) μ x₀ (ContinuousMap.toLp 2 μ ℂ Tu) ∈
        TauCeti.peterWeylBlock i.model
      rw [hTu_orb]
      exact TauCeti.peterWeylBlockAveraging_apply_mem_peterWeylBlock
        (TauCeti.isIrrepSkeleton_model ℂ G) i F⟩
    rw [hbot, Submodule.mem_bot] at hTu_Z
    exact hTu_ne hTu_Z
  have hZ_inv : ContinuousFn.IsActionInvariant G Z := by
    refine hW_min.isActionInvariant.inf fun v hv β ↦ ?_
    change LpSpace.orbitMapL2 (G := G) μ x₀
        (ContinuousMap.toLp 2 μ ℂ (ContinuousFn.precompSMul (𝕜 := ℂ) β v)) ∈
      TauCeti.peterWeylBlock i.model
    rw [LpSpace.toLp_precompSMul, LpSpace.orbitMapL2_precompSMul]
    exact TauCeti.leftRegularLp_mem_peterWeylBlock i.model β⁻¹ hv
  have hZW : Z = W := (hW_min.eq_bot_or_eq_of_le hZ_le hZ_inv).resolve_left hZ_ne
  let ιW : W →ₗ[ℂ] TauCeti.peterWeylBlock i.model :=
    { toFun := fun v ↦ ⟨LpSpace.orbitMapL2 (G := G) μ x₀ (ContinuousMap.toLp 2 μ ℂ v.1),
        (hZW.ge v.2).2⟩
      map_add' := fun v₁ v₂ ↦ Subtype.ext (by simp)
      map_smul' := fun c v ↦ Subtype.ext (by simp) }
  have hιW_inj : Function.Injective ιW := fun v₁ v₂ h ↦ Subtype.ext <| by
    have h1 := congrArg Subtype.val h
    exact (ContinuousMap.toLp_injective (p := 2) (μ := μ) (𝕜 := ℂ))
      ((LpSpace.orbitMapL2 (G := G) μ x₀).injective h1)
  exact FiniteDimensional.of_injective ιW hιW_inj

end PeterWeylPreG

section UnitaryTwoCounterexample

private noncomputable def conjStdRep :
    ContRepresentation ℂ (Matrix.unitaryGroup (Fin 2) ℂ) (EuclideanSpace ℂ (Fin 2)) :=
  ContRepresentation.ofMonoidHom
    { toFun := fun U ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ WithLp.toLp 2 fun i ↦
            starRingEnd ℂ (U.1 i 0) * v.ofLp 0 + starRingEnd ℂ (U.1 i 1) * v.ofLp 1
          map_add' := fun v w ↦ by ext i; simp only [PiLp.add_apply]; ring
          map_smul' := fun c v ↦ by
            ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      map_one' := by
        ext v i
        fin_cases i <;> simp
      map_mul' := fun U V ↦ by
        ext v i
        rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        change starRingEnd ℂ ((U.1 * V.1) i 0) * v.ofLp 0 +
            starRingEnd ℂ ((U.1 * V.1) i 1) * v.ofLp 1 =
          starRingEnd ℂ (U.1 i 0) * (starRingEnd ℂ (V.1 0 0) * v.ofLp 0 +
              starRingEnd ℂ (V.1 0 1) * v.ofLp 1) +
            starRingEnd ℂ (U.1 i 1) * (starRingEnd ℂ (V.1 1 0) * v.ofLp 0 +
              starRingEnd ℂ (V.1 1 1) * v.ofLp 1)
        fin_cases i <;>
          · simp only [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
            ring }

private theorem continuous_conjStdRep : Continuous conjStdRep := by
  let fLin : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ]
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    { toFun := fun M ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ M i 0 * v.ofLp 0 + M i 1 * v.ofLp 1
          map_add' := fun v w ↦ by ext i; simp only [PiLp.add_apply]; ring
          map_smul' := fun c v ↦ by
            ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun M N ↦ by
        ext v i
        simp only [add_apply, PiLp.add_apply, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, Matrix.add_apply]
        ring
      map_smul' := fun c M ↦ by
        ext v i
        simp only [FunLike.coe_smul, Pi.smul_apply, PiLp.smul_apply,
          LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          PiLp.toLp_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hfLin : Continuous fLin := fLin.continuous_of_finiteDimensional
  have hmap : Continuous fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦ U.1.map (starRingEnd ℂ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ Complex.continuous_conj.comp
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))
  exact hfLin.comp hmap

private theorem isUnitary_conjStdRep : ContRepresentation.IsUnitary conjStdRep := by
  rw [ContRepresentation.isUnitary_iff_norm_map]
  intro U v
  have hU : U.1.conjTranspose * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have h00 : starRingEnd ℂ (U.1 0 0) * U.1 0 0 + starRingEnd ℂ (U.1 1 0) * U.1 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hU 0) 0
  have h01 : starRingEnd ℂ (U.1 0 0) * U.1 0 1 + starRingEnd ℂ (U.1 1 0) * U.1 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hU 0) 1
  have h10 : starRingEnd ℂ (U.1 0 1) * U.1 0 0 + starRingEnd ℂ (U.1 1 1) * U.1 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hU 1) 0
  have h11 : starRingEnd ℂ (U.1 0 1) * U.1 0 1 + starRingEnd ℂ (U.1 1 1) * U.1 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hU 1) 1
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.ofReal_inj]
  have hsq_lhs : ((‖conjStdRep U v‖ ^ 2 : ℝ) : ℂ) =
      conjStdRep U v 0 * starRingEnd ℂ (conjStdRep U v 0) +
        conjStdRep U v 1 * starRingEnd ℂ (conjStdRep U v 1) := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Complex.ofReal_add,
      ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have hsq_rhs : ((‖v‖ ^ 2 : ℝ) : ℂ) =
      v 0 * starRingEnd ℂ (v 0) + v 1 * starRingEnd ℂ (v 1) := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Complex.ofReal_add,
      ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  rw [hsq_lhs, hsq_rhs]
  change (starRingEnd ℂ (U.1 0 0) * v.ofLp 0 + starRingEnd ℂ (U.1 0 1) * v.ofLp 1) *
        starRingEnd ℂ (starRingEnd ℂ (U.1 0 0) * v.ofLp 0 + starRingEnd ℂ (U.1 0 1) * v.ofLp 1) +
      (starRingEnd ℂ (U.1 1 0) * v.ofLp 0 + starRingEnd ℂ (U.1 1 1) * v.ofLp 1) *
        starRingEnd ℂ (starRingEnd ℂ (U.1 1 0) * v.ofLp 0 + starRingEnd ℂ (U.1 1 1) * v.ofLp 1) =
    v.ofLp 0 * starRingEnd ℂ (v.ofLp 0) + v.ofLp 1 * starRingEnd ℂ (v.ofLp 1)
  simp only [map_add, map_mul, Complex.conj_conj]
  linear_combination (v.ofLp 0 * starRingEnd ℂ (v.ofLp 0)) * h00 +
    (v.ofLp 1 * starRingEnd ℂ (v.ofLp 0)) * h10 +
    (v.ofLp 0 * starRingEnd ℂ (v.ofLp 1)) * h01 +
    (v.ofLp 1 * starRingEnd ℂ (v.ofLp 1)) * h11

private theorem isIrreducible_conjStdRep : conjStdRep.toRepresentation.IsIrreducible := by
  refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := fun S ↦ ?_ }
  · intro h
    have hmem : (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℂ (Fin 2)) ∈
        (⊤ : Subrepresentation conjStdRep.toRepresentation).toSubmodule := trivial
    rw [← h] at hmem
    have h0 : WithLp.toLp 2 (![1, 0] : Fin 2 → ℂ) = 0 := hmem
    simpa using congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h0
  · by_cases hS : S = ⊥
    · exact Or.inl hS
    · right
      have hne : S.toSubmodule ≠ ⊥ := fun h0 ↦ hS (_root_.Subrepresentation.ext h0)
      obtain ⟨u, huS, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      let r : ℝ := ‖u‖
      have hr_pos : 0 < r := norm_pos_iff.mpr hu_ne
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have hnorm_sq : (r : ℂ) ^ 2 = u 0 * starRingEnd ℂ (u 0) + u 1 * starRingEnd ℂ (u 1) := by
        have hsq : r ^ 2 = ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 := by
          simp [r, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have hc0 : ((‖u 0‖ ^ 2 : ℝ) : ℂ) = u 0 * starRingEnd ℂ (u 0) := by
          rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
        have hc1 : ((‖u 1‖ ^ 2 : ℝ) : ℂ) = u 1 * starRingEnd ℂ (u 1) := by
          rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
        calc
          (r : ℂ) ^ 2 = ((r ^ 2 : ℝ) : ℂ) := by push_cast; rfl
          _ = ((‖u 0‖ ^ 2 : ℝ) : ℂ) + ((‖u 1‖ ^ 2 : ℝ) : ℂ) := by rw [hsq]; push_cast; rfl
          _ = u 0 * starRingEnd ℂ (u 0) + u 1 * starRingEnd ℂ (u 1) := by rw [hc0, hc1]
      let V : Matrix.unitaryGroup (Fin 2) ℂ :=
        ⟨Matrix.of ![![u 0 / r, u 1 / r],
            ![-starRingEnd ℂ (u 1) / r, starRingEnd ℂ (u 0) / r]], by
          rw [Matrix.mem_unitaryGroup_iff']
          ext i j
          fin_cases i <;> fin_cases j
          · suffices (starRingEnd ℂ (u 0) / r) * (u 0 / r) +
                (-(u 1) / r) * (-(starRingEnd ℂ (u 1)) / r) = 1 by
              simpa [Matrix.mul_apply, Fin.sum_univ_two]
            have h1 : (starRingEnd ℂ (u 0) / r) * (u 0 / r) +
                (-(u 1) / r) * (-(starRingEnd ℂ (u 1)) / r) =
                (u 0 * starRingEnd ℂ (u 0) + u 1 * starRingEnd ℂ (u 1)) / (r : ℂ) ^ 2 := by ring
            rw [h1, ← hnorm_sq, div_self (pow_ne_zero 2 hr_ne)]
          · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
          · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
          · suffices (starRingEnd ℂ (u 1) / r) * (u 1 / r) +
                (u 0 / r) * (starRingEnd ℂ (u 0) / r) = 1 by
              simpa [Matrix.mul_apply, Fin.sum_univ_two]
            have h1 : (starRingEnd ℂ (u 1) / r) * (u 1 / r) +
                (u 0 / r) * (starRingEnd ℂ (u 0) / r) =
                (u 0 * starRingEnd ℂ (u 0) + u 1 * starRingEnd ℂ (u 1)) / (r : ℂ) ^ 2 := by ring
            rw [h1, ← hnorm_sq, div_self (pow_ne_zero 2 hr_ne)]⟩
      have hVu_eq : conjStdRep V u = WithLp.toLp 2 ![(r : ℂ), 0] := by
        ext i
        change starRingEnd ℂ (V.1 i 0) * u.ofLp 0 + starRingEnd ℂ (V.1 i 1) * u.ofLp 1 =
          (![(r : ℂ), 0] : Fin 2 → ℂ) i
        fin_cases i
        · suffices (starRingEnd ℂ (u 0) / r) * u 0 + (starRingEnd ℂ (u 1) / r) * u 1 = r by
            simpa [V]
          have h0 : (starRingEnd ℂ (u 0) / r) * u 0 + (starRingEnd ℂ (u 1) / r) * u 1 =
              (u 0 * starRingEnd ℂ (u 0) + u 1 * starRingEnd ℂ (u 1)) / r := by ring
          rw [h0, ← hnorm_sq, sq, mul_div_cancel_right₀ _ hr_ne]
        · simp only [V]; simp; ring
      have hVu_mem : WithLp.toLp 2 ![(r : ℂ), 0] ∈ S.toSubmodule := by
        rw [← hVu_eq]
        exact S.apply_mem_toSubmodule V huS
      have he0 : WithLp.toLp 2 (![1, 0] : Fin 2 → ℂ) ∈ S.toSubmodule := by
        have heq : (r : ℂ)⁻¹ • WithLp.toLp 2 ![(r : ℂ), 0] = WithLp.toLp 2 ![1, 0] := by
          ext i; fin_cases i <;> simp [inv_mul_cancel₀ hr_ne]
        rw [← heq]
        exact S.toSubmodule.smul_mem _ hVu_mem
      let Vswap : Matrix.unitaryGroup (Fin 2) ℂ :=
        ⟨Matrix.of ![![0, 1], ![1, 0]], by
          rw [Matrix.mem_unitaryGroup_iff']
          ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
      have he1 : WithLp.toLp 2 (![0, 1] : Fin 2 → ℂ) ∈ S.toSubmodule := by
        have heq : conjStdRep Vswap (WithLp.toLp 2 ![1, 0]) = WithLp.toLp 2 ![0, 1] := by
          ext i
          change starRingEnd ℂ (Vswap.1 i 0) * (![1, 0] : Fin 2 → ℂ) 0 +
              starRingEnd ℂ (Vswap.1 i 1) * (![1, 0] : Fin 2 → ℂ) 1 =
            (![0, 1] : Fin 2 → ℂ) i
          fin_cases i <;> simp [Vswap]
        rw [← heq]
        exact S.apply_mem_toSubmodule Vswap he0
      refine _root_.Subrepresentation.ext (eq_top_iff.mpr fun z _ ↦ ?_)
      have hz : z = z 0 • WithLp.toLp 2 ![1, 0] + z 1 • WithLp.toLp 2 ![0, 1] := by
        ext i; fin_cases i <;> simp
      rw [hz]
      exact S.toSubmodule.add_mem (S.toSubmodule.smul_mem _ he0) (S.toSubmodule.smul_mem _ he1)

private theorem matrixCoeff_congr_eq_aux {G V W : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (e : V ≃ₗᵢ[ℂ] W) {π : ContRepresentation ℂ G V} (hπ : Continuous π)
    {ρ : ContRepresentation ℂ G W} (hρ : Continuous ρ)
    (h : ContinuousLinearEquiv.congr e.toContinuousLinearEquiv π = ρ) (u w : V) :
    ContRepresentation.matrixCoeff ρ hρ (e u) (e w) = ContRepresentation.matrixCoeff π hπ u w := by
  subst h
  exact LinearIsometryEquiv.matrixCoeff_congr e _ u w

private theorem range_orbitMatrixCoeffMap_unitaryTwo (i₀ : TauCeti.IrrepClass ℂ
    (Matrix.unitaryGroup (Fin 2) ℂ))
    (e : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin i₀.model.dim))
    (he : ContinuousLinearEquiv.congr e.toContinuousLinearEquiv conjStdRep = i₀.model.rep)
    (v₀ : Fin 2 → ℝ)
    (hv₀ : e (WithLp.toLp 2 (fun k ↦ (v₀ k : ℂ))) ∈
      irrepFixedSubspace (Matrix.unitaryGroup (Fin 2) ℂ)
        (MulAction.stabilizer (Matrix.unitaryGroup (Fin 2) ℂ) 1) i₀.model) :
    LinearMap.range (orbitMatrixCoeffMap (1 : Matrix.unitaryGroup (Fin 2) ℂ) i₀.model
        ⟨e (WithLp.toLp 2 (fun k ↦ (v₀ k : ℂ))), hv₀⟩) =
      ContinuousFn.unitaryTwoColSpace (fun k ↦ (v₀ k : ℂ)) := by
  have heq : ∀ w' : EuclideanSpace ℂ (Fin i₀.model.dim),
      orbitMatrixCoeffMap (1 : Matrix.unitaryGroup (Fin 2) ℂ) i₀.model
          ⟨e (WithLp.toLp 2 (fun k ↦ (v₀ k : ℂ))), hv₀⟩ w' =
        ContinuousFn.unitaryTwoColEval (fun k ↦ (v₀ k : ℂ)) (e.symm w').ofLp := by
    intro w'
    ext U
    have h1 : ContinuousFn.orbitMapC (G := Matrix.unitaryGroup (Fin 2) ℂ) 1
        (orbitMatrixCoeffMap (1 : Matrix.unitaryGroup (Fin 2) ℂ) i₀.model
          ⟨e (WithLp.toLp 2 (fun k ↦ (v₀ k : ℂ))), hv₀⟩ w') U =
        orbitMatrixCoeffMap (1 : Matrix.unitaryGroup (Fin 2) ℂ) i₀.model
          ⟨e (WithLp.toLp 2 (fun k ↦ (v₀ k : ℂ))), hv₀⟩ w' U := by
      simp [ContinuousFn.orbitMapC_apply, mul_one]
    rw [← h1, orbitMapC_orbitMatrixCoeffMap]
    have hmc := DFunLike.congr_fun
      (matrixCoeff_congr_eq_aux e continuous_conjStdRep i₀.model.continuous_rep he
        (WithLp.toLp 2 (fun k ↦ (v₀ k : ℂ))) (e.symm w')) U
    simp only [LinearIsometryEquiv.apply_symm_apply] at hmc
    rw [hmc]
    simp only [ContRepresentation.matrixCoeff_apply, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply]
    change (e.symm w').ofLp 0 *
          starRingEnd ℂ (starRingEnd ℂ (U.1 0 0) * (v₀ 0 : ℂ) +
            starRingEnd ℂ (U.1 0 1) * (v₀ 1 : ℂ)) +
        (e.symm w').ofLp 1 *
          starRingEnd ℂ (starRingEnd ℂ (U.1 1 0) * (v₀ 0 : ℂ) +
            starRingEnd ℂ (U.1 1 1) * (v₀ 1 : ℂ)) =
      ContinuousFn.unitaryTwoColEval (fun k ↦ (v₀ k : ℂ)) (e.symm w').ofLp U
    simp only [map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal,
      ContinuousFn.unitaryTwoColEval_apply]
  ext f
  simp only [LinearMap.mem_range, ContinuousFn.unitaryTwoColSpace_def]
  constructor
  · rintro ⟨w', rfl⟩
    exact ⟨(e.symm w').ofLp, (heq w').symm⟩
  · rintro ⟨w, rfl⟩
    exact ⟨e (WithLp.toLp 2 w), by simpa using heq (e (WithLp.toLp 2 w))⟩

/-- **Remark 2.10 (Non-uniqueness of pre-`G`-collections without condition `(*)`)**: on the
compact group `G = X = Matrix.unitaryGroup (Fin 2) ℂ`, two pre-`G`-collections can have distinct
sets of blocks. -/
theorem ContinuousFn.not_unique_isPreGCollection_unitaryTwo :
    let : MeasurableSpace (Matrix.unitaryGroup (Fin 2) ℂ) := borel _
    have : BorelSpace (Matrix.unitaryGroup (Fin 2) ℂ) := ⟨rfl⟩
    ∀ (μ : Measure (Matrix.unitaryGroup (Fin 2) ℂ)) [IsProbabilityMeasure μ] [μ.Regular]
      [SMulInvariantMeasure (Matrix.unitaryGroup (Fin 2) ℂ) (Matrix.unitaryGroup (Fin 2) ℂ) μ],
      ∃ (I₁ I₂ : Type) (H₁ : I₁ → Submodule ℂ C(Matrix.unitaryGroup (Fin 2) ℂ, ℂ))
        (H₂ : I₂ → Submodule ℂ C(Matrix.unitaryGroup (Fin 2) ℂ, ℂ)),
        IsPreGCollection (Matrix.unitaryGroup (Fin 2) ℂ) μ H₁ ∧
        IsPreGCollection (Matrix.unitaryGroup (Fin 2) ℂ) μ H₂ ∧
        Set.range H₁ ≠ Set.range H₂ := by
  let : MeasurableSpace (Matrix.unitaryGroup (Fin 2) ℂ) := borel _
  have : BorelSpace (Matrix.unitaryGroup (Fin 2) ℂ) := ⟨rfl⟩
  dsimp only
  intro μ _ _ _
  let U₂ := Matrix.unitaryGroup (Fin 2) ℂ
  let K := MulAction.stabilizer U₂ (1 : U₂)
  obtain ⟨i₀, e, he⟩ := (TauCeti.isIrrepSkeleton_model ℂ U₂).exists_congr_eq 2
    conjStdRep continuous_conjStdRep isUnitary_conjStdRep isIrreducible_conjStdRep
  have htop : irrepFixedSubspace U₂ K i₀.model = ⊤ := by
    rw [eq_top_iff]; intro v _; rw [mem_irrepFixedSubspace_iff]; intro γ hγ
    have hγ1 : γ = 1 := mul_one γ ▸ hγ
    subst hγ1; simp
  let mkBasis : ∀ (u₀ u₁ : Fin 2 → ℝ),
      Orthonormal ℝ ![WithLp.toLp 2 u₀, WithLp.toLp 2 u₁] →
      OrthonormalBasis (Fin 2) ℂ (irrepFixedSubspace U₂ K i₀.model) := fun u₀ u₁ horthR ↦ by
    let v₀ℂ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (fun k ↦ (u₀ k : ℂ))
    let v₁ℂ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (fun k ↦ (u₁ k : ℂ))
    let w : Fin 2 → irrepFixedSubspace U₂ K i₀.model :=
      ![⟨e v₀ℂ, htop ▸ trivial⟩, ⟨e v₁ℂ, htop ▸ trivial⟩]
    have hv_inner : ∀ (a b : Fin 2 → ℝ),
        ⟪WithLp.toLp 2 (fun k ↦ (a k : ℂ)), WithLp.toLp 2 (fun k ↦ (b k : ℂ))⟫_ℂ =
          ((⟪WithLp.toLp 2 a, WithLp.toLp 2 b⟫_ℝ : ℝ) : ℂ) := fun a b ↦ by
      simp [PiLp.inner_apply, Fin.sum_univ_two, Complex.conj_ofReal]
    have h0_nrm : ‖WithLp.toLp 2 u₀‖ = 1 := horthR.1 0
    have h1_nrm : ‖WithLp.toLp 2 u₁‖ = 1 := horthR.1 1
    have h01_inn : ⟪WithLp.toLp 2 u₀, WithLp.toLp 2 u₁⟫_ℝ = 0 :=
      horthR.2 (by decide : (0 : Fin 2) ≠ 1)
    have h00 : ⟪v₀ℂ, v₀ℂ⟫_ℂ = 1 := by
      rw [hv_inner, real_inner_self_eq_norm_sq, h0_nrm]; norm_num
    have h01 : ⟪v₀ℂ, v₁ℂ⟫_ℂ = 0 := by
      rw [hv_inner, h01_inn]; norm_num
    have h10 : ⟪v₁ℂ, v₀ℂ⟫_ℂ = 0 := by
      rw [hv_inner, real_inner_comm, h01_inn]; norm_num
    have h11 : ⟪v₁ℂ, v₁ℂ⟫_ℂ = 1 := by
      rw [hv_inner, real_inner_self_eq_norm_sq, h1_nrm]; norm_num
    have horthC : Orthonormal ℂ w := by
      rw [orthonormal_iff_ite]; intro j k
      fin_cases j <;> fin_cases k
      · change ⟪e v₀ℂ, e v₀ℂ⟫_ℂ = 1; rw [e.inner_map_map, h00]
      · change ⟪e v₀ℂ, e v₁ℂ⟫_ℂ = 0; rw [e.inner_map_map, h01]
      · change ⟪e v₁ℂ, e v₀ℂ⟫_ℂ = 0; rw [e.inner_map_map, h10]
      · change ⟪e v₁ℂ, e v₁ℂ⟫_ℂ = 1; rw [e.inner_map_map, h11]
    have hspan : ⊤ ≤ Submodule.span ℂ (Set.range w) := by
      intro z _
      have hbasis2 : ∀ y : EuclideanSpace ℂ (Fin 2),
          y = ⟪v₀ℂ, y⟫_ℂ • v₀ℂ + ⟪v₁ℂ, y⟫_ℂ • v₁ℂ := fun y ↦ by
        have hdet : (v₀ℂ 0 * v₁ℂ 1 - v₀ℂ 1 * v₁ℂ 0) ≠ 0 := by
          have hgram : (v₀ℂ 0 * v₁ℂ 1 - v₀ℂ 1 * v₁ℂ 0) *
              starRingEnd ℂ (v₀ℂ 0 * v₁ℂ 1 - v₀ℂ 1 * v₁ℂ 0) = 1 := by
            have hnorm : ⟪v₀ℂ, v₀ℂ⟫_ℂ * ⟪v₁ℂ, v₁ℂ⟫_ℂ - ⟪v₀ℂ, v₁ℂ⟫_ℂ * ⟪v₁ℂ, v₀ℂ⟫_ℂ = 1 := by
              rw [h00, h11, h01, h10]; norm_num
            rw [← hnorm]
            simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, map_sub, map_mul]
            ring
          intro hz0; rw [hz0, zero_mul] at hgram; exact zero_ne_one hgram
        let d : ℂ := v₀ℂ.ofLp 0 * v₁ℂ.ofLp 1 - v₀ℂ.ofLp 1 * v₁ℂ.ofLp 0
        have hd : d ≠ 0 := hdet
        let a : ℂ := (v₁ℂ.ofLp 1 * y.ofLp 0 - v₁ℂ.ofLp 0 * y.ofLp 1) / d
        let b : ℂ := (-v₀ℂ.ofLp 1 * y.ofLp 0 + v₀ℂ.ofLp 0 * y.ofLp 1) / d
        have hyeq : y = a • v₀ℂ + b • v₁ℂ := by
          ext k
          fin_cases k
          · change y.ofLp 0 = a * v₀ℂ.ofLp 0 + b * v₁ℂ.ofLp 0
            calc
              y.ofLp 0 = y.ofLp 0 * d / d := (mul_div_cancel_right₀ _ hd).symm
              _ = a * v₀ℂ.ofLp 0 + b * v₁ℂ.ofLp 0 := by simp only [a, b, d]; ring
          · change y.ofLp 1 = a * v₀ℂ.ofLp 1 + b * v₁ℂ.ofLp 1
            calc
              y.ofLp 1 = y.ofLp 1 * d / d := (mul_div_cancel_right₀ _ hd).symm
              _ = a * v₀ℂ.ofLp 1 + b * v₁ℂ.ofLp 1 := by simp only [a, b, d]; ring
        have ha : ⟪v₀ℂ, y⟫_ℂ = a := by
          rw [hyeq, inner_add_right, inner_smul_right, inner_smul_right, h00, h01]; ring
        have hb : ⟪v₁ℂ, y⟫_ℂ = b := by
          rw [hyeq, inner_add_right, inner_smul_right, inner_smul_right, h10, h11]; ring
        rw [ha, hb]; exact hyeq
      have hz_eq : z = ⟪e v₀ℂ, z.1⟫_ℂ • w 0 + ⟪e v₁ℂ, z.1⟫_ℂ • w 1 := by
        apply Subtype.ext
        change z.1 = ⟪e v₀ℂ, z.1⟫_ℂ • e v₀ℂ + ⟪e v₁ℂ, z.1⟫_ℂ • e v₁ℂ
        calc
          z.1 = e (e.symm z.1) := (e.apply_symm_apply z.1).symm
          _ = e (⟪v₀ℂ, e.symm z.1⟫_ℂ • v₀ℂ + ⟪v₁ℂ, e.symm z.1⟫_ℂ • v₁ℂ) :=
            congrArg e (hbasis2 (e.symm z.1))
          _ = ⟪e v₀ℂ, z.1⟫_ℂ • e v₀ℂ + ⟪e v₁ℂ, z.1⟫_ℂ • e v₁ℂ := by
            simp [map_add, map_smul, ← e.inner_map_map]
      rw [hz_eq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    exact OrthonormalBasis.mk horthC hspan
  let s : ℝ := 1 / Real.sqrt 2
  have horth_std : Orthonormal ℝ
      ![WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ), WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)] := by
    rw [orthonormal_iff_ite]; intro j k
    fin_cases j <;> fin_cases k <;>
      · rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
  have horth_had : Orthonormal ℝ
      ![WithLp.toLp 2 ![s, s], WithLp.toLp 2 ![s, -s]] := by
    have hs_sq : s ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hn : ∀ a b : ℝ, a ^ 2 = 1 / 2 → b ^ 2 = 1 / 2 →
        ⟪WithLp.toLp 2 ![a, b], WithLp.toLp 2 ![a, b]⟫_ℝ = 1 := fun a b ha hb ↦ by
      simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        RCLike.inner_apply, conj_trivial]
      linarith [ha, hb]
    rw [orthonormal_iff_ite]; intro j k
    fin_cases j <;> fin_cases k
    · exact hn s s hs_sq hs_sq
    · simp [PiLp.inner_apply, Fin.sum_univ_two]
    · simp [PiLp.inner_apply, Fin.sum_univ_two]
    · exact hn s (-s) hs_sq (by simpa using hs_sq)
  let b_std := mkBasis ![1, 0] ![0, 1] horth_std
  let b_had := mkBasis ![s, s] ![s, -s] horth_had
  have hfin : Module.finrank ℂ (irrepFixedSubspace U₂ K i₀.model) = 2 := by
    simpa using Module.finrank_eq_card_basis b_std.toBasis
  let _ := Classical.decEq (TauCeti.IrrepClass ℂ U₂)
  let B₁ : ∀ i : TauCeti.IrrepClass ℂ U₂,
      OrthonormalBasis (Fin (Module.finrank ℂ (irrepFixedSubspace U₂ K i.model))) ℂ
        (irrepFixedSubspace U₂ K i.model) := fun i ↦
    if hi : i = i₀ then hi ▸ b_std.reindex (finCongr hfin.symm)
    else stdOrthonormalBasis ℂ (irrepFixedSubspace U₂ K i.model)
  let B₂ : ∀ i : TauCeti.IrrepClass ℂ U₂,
      OrthonormalBasis (Fin (Module.finrank ℂ (irrepFixedSubspace U₂ K i.model))) ℂ
        (irrepFixedSubspace U₂ K i.model) := fun i ↦
    if hi : i = i₀ then hi ▸ b_had.reindex (finCongr hfin.symm)
    else stdOrthonormalBasis ℂ (irrepFixedSubspace U₂ K i.model)
  let H₁ : (Σ i : TauCeti.IrrepClass ℂ U₂,
      Fin (Module.finrank ℂ (irrepFixedSubspace U₂ K i.model))) → Submodule ℂ C(U₂, ℂ) :=
    fun p ↦ LinearMap.range (orbitMatrixCoeffMap (1 : U₂) p.1.model (B₁ p.1 p.2))
  let H₂ : (Σ i : TauCeti.IrrepClass ℂ U₂,
      Fin (Module.finrank ℂ (irrepFixedSubspace U₂ K i.model))) → Submodule ℂ C(U₂, ℂ) :=
    fun p ↦ LinearMap.range (orbitMatrixCoeffMap (1 : U₂) p.1.model (B₂ p.1 p.2))
  have hH₁ : IsPreGCollection U₂ μ H₁ := isPreGCollection_of_orthonormalBasis U₂ μ 1 B₁
  have hH₂ : IsPreGCollection U₂ μ H₂ := isPreGCollection_of_orthonormalBasis U₂ μ 1 B₂
  let idx₀ : Σ i : TauCeti.IrrepClass ℂ U₂,
      Fin (Module.finrank ℂ (irrepFixedSubspace U₂ K i.model)) :=
    ⟨i₀, ⟨0, by omega⟩⟩
  have hB₁_0 : B₁ i₀ ⟨0, by omega⟩ = b_std 0 := by
    simp only [B₁, dite_eq_left rfl, OrthonormalBasis.reindex_apply]
    congr 1
  have hB₂_0 : B₂ i₀ ⟨0, by omega⟩ = b_had 0 := by
    simp only [B₂, dite_eq_left rfl, OrthonormalBasis.reindex_apply]
    congr 1
  have hH₁_0 : H₁ idx₀ = ContinuousFn.unitaryTwoColSpace ![1, 0] := by
    change LinearMap.range (orbitMatrixCoeffMap (1 : U₂) i₀.model
      (B₁ i₀ ⟨0, by omega⟩)) = _
    rw [hB₁_0]
    have he0 : (fun k : Fin 2 ↦ ((![1, 0] : Fin 2 → ℝ) k : ℂ)) = ![1, 0] := by
      ext k; fin_cases k <;> simp
    have hrange := range_orbitMatrixCoeffMap_unitaryTwo i₀ e he ![1, 0] (htop ▸ trivial)
    simpa [b_std, mkBasis, OrthonormalBasis.coe_mk, he0] using hrange
  have hH₂_0 : H₂ idx₀ = ContinuousFn.unitaryTwoColSpace ![1, 1] := by
    change LinearMap.range (orbitMatrixCoeffMap (1 : U₂) i₀.model
      (B₂ i₀ ⟨0, by omega⟩)) = _
    rw [hB₂_0]
    have hrange := range_orbitMatrixCoeffMap_unitaryTwo i₀ e he ![s, s] (htop ▸ trivial)
    have hsc : ContinuousFn.unitaryTwoColSpace (fun k : Fin 2 ↦ ((![s, s] : Fin 2 → ℝ) k : ℂ)) =
        ContinuousFn.unitaryTwoColSpace ![1, 1] := by
      have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      ext f
      simp only [ContinuousFn.unitaryTwoColSpace_def, LinearMap.mem_range]
      constructor
      · rintro ⟨w, rfl⟩
        refine ⟨(s : ℂ) • w, ?_⟩
        ext U; simp only [ContinuousFn.unitaryTwoColEval_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      · rintro ⟨w, rfl⟩
        refine ⟨(s : ℂ)⁻¹ • w, ?_⟩
        ext U
        simp only [ContinuousFn.unitaryTwoColEval_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        calc
          ((s : ℂ)⁻¹ * w 0) * (U.1 0 0 * s + U.1 0 1 * s) +
              ((s : ℂ)⁻¹ * w 1) * (U.1 1 0 * s + U.1 1 1 * s)
            = ((s : ℂ)⁻¹ * s) * (w 0 * (U.1 0 0 * 1 + U.1 0 1 * 1) +
                w 1 * (U.1 1 0 * 1 + U.1 1 1 * 1)) := by ring
          _ = w 0 * (U.1 0 0 * 1 + U.1 0 1 * 1) + w 1 * (U.1 1 0 * 1 + U.1 1 1 * 1) := by
            rw [inv_mul_cancel₀ hsC, one_mul]
    rw [← hsc]
    simpa [b_had, mkBasis, OrthonormalBasis.coe_mk] using hrange
  refine ⟨_, _, H₁, H₂, hH₁, hH₂, fun hrange ↦ ?_⟩
  have hmem : ContinuousFn.unitaryTwoColSpace ![1, 1] ∈ Set.range H₁ := by
    rw [hrange]; exact ⟨idx₀, hH₂_0⟩
  rcases hmem with ⟨p, hp⟩
  have hp_ne : p ≠ idx₀ := fun h ↦
    ContinuousFn.unitaryTwoColSpace_e0_ne_ones (hH₁_0.symm.trans (h ▸ hp))
  obtain ⟨f, hf, g, hg, hne⟩ := ContinuousFn.exists_integral_mul_star_ne_zero_unitaryTwoColSpace μ
  exact hne (hH₁.orthogonal_integral hp_ne.symm (hH₁_0 ▸ hf) (hp ▸ hg))

end UnitaryTwoCounterexample

end Papers.arxiv_2206_01303
