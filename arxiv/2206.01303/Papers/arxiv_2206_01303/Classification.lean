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
public import Papers.arxiv_2206_01303.ReproducingKernel
public import Papers.arxiv_2206_01303.TorusHardy

import Mathlib.Analysis.Normed.Module.HahnBanach
import Papers.arxiv_2206_01303.HaarSmoothing

/-!
# Classification of Closed and Weak*-Closed `G`-Invariant Subspaces

This module proves the classification theorems of Samuel A. Hokamp, *Spaces of Bounded Measurable
Functions Invariant Under a Group Action* (`arXiv:2206.01303v1`), Section 4, together with the
uniqueness remark for `G`-collections (Remark 2.10), the reproducing-kernel `L^p(μ)` form of the
projections `π_i` (Remark 2.12), and concrete instantiations on the `n`-torus `Fin n → Circle` and
`Matrix.unitaryGroup (Fin 2) ℂ`.

## Main declarations

- `Papers.arxiv_2206_01303.LpSpace.eq_topologicalClosure_directSumSubspaceLp_two`,
  `Papers.arxiv_2206_01303.ContinuousFn.eq_topologicalClosure_directSumSubspaceC`,
  `Papers.arxiv_2206_01303.LpSpace.eq_topologicalClosure_directSumSubspaceLp`
  (and their existential forms): **Theorem 4.2 (Theorem 5.1 of Hokamp, `arXiv:2110.12060`)** —
  every closed `G`-invariant subspace `Y` of `C(X, ℂ)` or `Lp ℂ p μ` (`1 ≤ p < ∞`) equals
  the closure of `E_Ω` for `Ω = {i ∈ I : π_i Y ≠ 0}` (using
  the `L^1(μ)` reproducing-kernel extension `blockProjLp` of Remark 2.12 in the `L^p(μ)` case).
- `Papers.arxiv_2206_01303.LpSpace` classification theorems
  `eq_weakStarClosure_directSumSubspace_of_isWeakStarClosed_isActionInvariant` and
  `exists_subset_eq_weakStarClosure_directSumSubspace`:
  **Theorem 4.1** — every weak*-closed `G`-invariant subspace `Y`
  of `Lp ℂ ∞ μ` equals `Ē_Ω^*` for `Ω = {i ∈ I : π_i Y ≠ 0}`.
- `Papers.arxiv_2206_01303.LpSpace.unique_block_of_isGCollection`: uniqueness of the `G`-minimal
  blocks of a `G`-collection (Remark 2.10).
- `Papers.arxiv_2206_01303.ContinuousFn.isGCollection_torusCharSpan`,
  `Papers.arxiv_2206_01303.LpSpace.torusHardySubspace_eq_weakStarClosure_directSumSubspace`,
  `Papers.arxiv_2206_01303.ContinuousFn.not_isGCollection_of_mem_unitaryTwoColSpace_e0`,
  `Papers.arxiv_2206_01303.ContinuousFn.not_exists_isGCollection_unitaryTwo`:
  concrete `G`-collection and weak*-invariant Hardy-space classification on `Fin n → Circle`, and
  nonexistence of a `G`-collection on `Matrix.unitaryGroup (Fin 2) ℂ`.

## Source correspondence

- Remark 2.10 (`main.tex:230-232`): `LpSpace.unique_block_of_isGCollection`,
  `ContinuousFn.not_isGCollection_of_mem_unitaryTwoColSpace_e0`, and
  `ContinuousFn.not_exists_isGCollection_unitaryTwo`, alongside `exists_isPreGCollection` and
  `ContinuousFn.not_unique_isPreGCollection_unitaryTwo` in `PeterWeylPreG.lean`.
- Theorem 4.2 (`main.tex:350-354`, Theorem 5.1 of Hokamp, `arXiv:2110.12060`):
  `LpSpace.eq_topologicalClosure_directSumSubspaceLp_two`,
  `ContinuousFn.eq_topologicalClosure_directSumSubspaceC`,
  `ContinuousFn.exists_subset_eq_topologicalClosure_directSumSubspaceC`,
  `LpSpace.eq_topologicalClosure_directSumSubspaceLp`,
  `LpSpace.exists_subset_eq_topologicalClosure_directSumSubspaceLp`.
- Theorem 4.1 (`main.tex:344-346`, proof `main.tex:368-372`):
  `LpSpace.eq_weakStarClosure_directSumSubspace_of_isWeakStarClosed_isActionInvariant`,
  `LpSpace.exists_subset_eq_weakStarClosure_directSumSubspace`.
- Section 1 & Section 2 examples (`main.tex:95-104`, `181-187`, `230-232`):
  `ContinuousFn.isGCollection_torusCharSpan`,
  `LpSpace.torusHardySubspace_eq_weakStarClosure_directSumSubspace`.

## Formalization Notes

- Remark 2.10 states that a pre-`G`-collection lacking at most condition `(*)` exists by the
  Peter–Weyl theorem and is "necessarily unique". While existence holds in full generality
  (`exists_isPreGCollection`) and uniqueness holds whenever condition `(*)` is satisfied
  (`LpSpace.unique_block_of_isGCollection`), uniqueness fails for general pre-`G`-collections
  without `(*)`: `ContinuousFn.not_unique_isPreGCollection_unitaryTwo` (in `PeterWeylPreG.lean`)
  exhibits two pre-`G`-collections on `Matrix.unitaryGroup (Fin 2) ℂ` with distinct ranges, and
  `ContinuousFn.not_exists_isGCollection_unitaryTwo` shows no `G`-collection exists on `U(2)`.
- In `LpSpace.eq_topologicalClosure_directSumSubspaceLp`, the constructive subset
  `Ω = {i : I | ∃ f ∈ Y, blockProjLp μ H hH.toIsPreGCollection p i f ≠ 0}` uses the
  `L^1(μ)`-extended reproducing-kernel projection `blockProjLp` of Remark 2.12 directly on
  `f ∈ Y ⊆ Lp ℂ p μ`.
-/

public section

namespace Papers.arxiv_2206_01303

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace Topology

/-! ### Stabilizer-group averaging and one-dimensional stabilizer projections -/

private theorem integrable_of_compact_cont' {α E : Type*} [TopologicalSpace α]
    [CompactSpace α] [MeasurableSpace α] [OpensMeasurableSpace α] [NormedAddCommGroup E]
    (ν : Measure α) [IsFiniteMeasureOnCompacts ν] {f : α → E} (hf : Continuous f) :
    Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem exists_dual_eq_zero_on_of_notMem_closure' {E : Type*} [NormedAddCommGroup E]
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

private theorem integral_mem_of_isClosed_submodule' {α E : Type*} [MeasurableSpace α]
    {ν : Measure α} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {Y : Submodule ℂ E} (hY : IsClosed (Y : Set E)) {F : α → E} (hF : Integrable F ν)
    (hmem : ∀ a, F a ∈ Y) : ∫ a, F a ∂ν ∈ Y := by
  rw [← (SetLike.ext' hY.closure_eq : Y.topologicalClosure = Y)]
  by_contra hnot
  obtain ⟨ℓ, hℓ0, hℓ1⟩ := exists_dual_eq_zero_on_of_notMem_closure' Y hnot
  have hcomm : ∫ a, ℓ (F a) ∂ν = ℓ (∫ a, F a ∂ν) := ContinuousLinearMap.integral_comp_comm ℓ hF
  simp_rw [fun a ↦ hℓ0 (F a) (Y.le_topologicalClosure (hmem a))] at hcomm
  rw [integral_zero, hℓ1] at hcomm
  exact zero_ne_one hcomm

section StabilizerClosed

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [T2Space X]
  [MulAction G X] [ContinuousSMul G X]

private theorem isClosed_stabilizer (x₀ : X) :
    IsClosed (MulAction.stabilizer G x₀ : Set G) := by
  have heq : (MulAction.stabilizer G x₀ : Set G) =
      (fun α : G ↦ α • x₀) ⁻¹' ({x₀} : Set X) := by
    ext α; simp [MulAction.mem_stabilizer_iff]
  rw [heq]
  exact isClosed_singleton.preimage (continuous_id.smul continuous_const)

end StabilizerClosed

section StabilizerAveraging

variable (G : Type*) {X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]

private noncomputable def stabilizerAvgC (x₀ : X) : C(X, ℂ) →L[ℂ] C(X, ℂ) := by
  let K := MulAction.stabilizer G x₀
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isClosed_stabilizer x₀).isCompact
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  have hint : ∀ u : C(X, ℂ),
      Integrable (fun γ : K ↦ ContinuousFn.precompSMul (G := G) (𝕜 := ℂ) (γ : G) u)
        (TauCeti.haarProb K) := fun u ↦
    integrable_of_compact_cont' (TauCeti.haarProb K)
      ((ContinuousFn.continuous_precompSMul (G := G) u).comp continuous_subtype_val)
  exact LinearMap.mkContinuous
    { toFun := fun u ↦
        ∫ γ : K, ContinuousFn.precompSMul (G := G) (𝕜 := ℂ) (γ : G) u ∂TauCeti.haarProb K
      map_add' := fun u v ↦ by
        simp only [map_add]
        exact integral_add (hint u) (hint v)
      map_smul' := fun c u ↦ by
        simp only [map_smul, RingHom.id_apply]
        exact integral_smul c
          (fun γ : K ↦ ContinuousFn.precompSMul (G := G) (𝕜 := ℂ) (γ : G) u) }
    1
    (fun u ↦ by
      rw [one_mul]
      refine (norm_integral_le_integral_norm _).trans ((integral_mono
        (hint u).norm (integrable_const ‖u‖) fun γ ↦ ?_).trans_eq (by simp))
      exact le_of_eq ((ContinuousFn.precompSMul (G := G) (𝕜 := ℂ) (γ : G)).norm_map u))

omit [MeasurableSpace X] [BorelSpace X] in
private lemma integrable_stabilizer_precompSMulC (x₀ : X) (u : C(X, ℂ)) :
    let K := MulAction.stabilizer G x₀
    have : CompactSpace K := isCompact_iff_compactSpace.mp (isClosed_stabilizer x₀).isCompact
    let _ : MeasurableSpace K := borel K
    have _ : BorelSpace K := ⟨rfl⟩
    Integrable (fun γ : K ↦ ContinuousFn.precompSMul (G := G) (𝕜 := ℂ) (γ : G) u)
      (TauCeti.haarProb K) := by
  let K := MulAction.stabilizer G x₀
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isClosed_stabilizer x₀).isCompact
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  exact integrable_of_compact_cont' (TauCeti.haarProb K)
    ((ContinuousFn.continuous_precompSMul (G := G) u).comp continuous_subtype_val)

omit [MeasurableSpace X] [BorelSpace X] in
private theorem stabilizerAvgC_apply (x₀ : X) (u : C(X, ℂ)) (x : X) :
    stabilizerAvgC G x₀ u x =
      let K := MulAction.stabilizer G x₀
      have : CompactSpace K := isCompact_iff_compactSpace.mp (isClosed_stabilizer x₀).isCompact
      let _ : MeasurableSpace K := borel K
      have _ : BorelSpace K := ⟨rfl⟩
      ∫ γ : K, u ((γ : G) • x) ∂TauCeti.haarProb K := by
  let _ : MeasurableSpace (MulAction.stabilizer G x₀) := borel _
  simpa [stabilizerAvgC] using
    (ContinuousLinearMap.integral_comp_comm (ContinuousMap.evalCLM ℂ x)
      (integrable_stabilizer_precompSMulC G x₀ u)).symm

omit [MeasurableSpace X] [BorelSpace X] in
private theorem stabilizerAvgC_apply_self (x₀ : X) (u : C(X, ℂ)) :
    stabilizerAvgC G x₀ u x₀ = u x₀ := by
  let K := MulAction.stabilizer G x₀
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isClosed_stabilizer x₀).isCompact
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  rw [stabilizerAvgC_apply]
  have hconst : ∀ γ : K, u ((γ : G) • x₀) = u x₀ := fun γ ↦ by
    rw [MulAction.mem_stabilizer_iff.mp γ.2]
  simp_rw [hconst, integral_const, Measure.real]
  simp

omit [MeasurableSpace X] [BorelSpace X] in
private theorem stabilizerAvgC_mem_stabilizerInvariantSubspace (x₀ : X) (u : C(X, ℂ)) :
    stabilizerAvgC G x₀ u ∈ ContinuousFn.stabilizerInvariantSubspace G x₀ := by
  let K := MulAction.stabilizer G x₀
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isClosed_stabilizer x₀).isCompact
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  rw [ContinuousFn.mem_stabilizerInvariantSubspace_iff]
  intro α hα
  ext x
  rw [ContinuousFn.precompSMul_apply, stabilizerAvgC_apply, stabilizerAvgC_apply]
  dsimp only
  let δ : K := ⟨α, MulAction.mem_stabilizer_iff.mpr hα⟩
  have hmp := (measurePreserving_mul_right (TauCeti.haarProb K) δ).integral_comp
    (Homeomorph.mulRight δ).measurableEmbedding (fun γ : K ↦ u ((γ : G) • x))
  refine hmp.symm.trans (integral_congr_ae (Eventually.of_forall fun γ ↦ ?_))
  simp only [Subgroup.coe_mul, mul_smul, δ]

omit [MeasurableSpace X] [BorelSpace X] in
private theorem stabilizerAvgC_mem_of_isClosed {W : Submodule ℂ C(X, ℂ)}
    (hW_closed : IsClosed (W : Set C(X, ℂ))) (hW_inv : ContinuousFn.IsActionInvariant G W)
    (x₀ : X) {u : C(X, ℂ)} (hu : u ∈ W) :
    stabilizerAvgC G x₀ u ∈ W := by
  let _ : MeasurableSpace (MulAction.stabilizer G x₀) := borel _
  exact integral_mem_of_isClosed_submodule' hW_closed
    (integrable_stabilizer_precompSMulC G x₀ u) (fun γ ↦ hW_inv hu (γ : G))

private noncomputable def stabilizerAvgL2 (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular]
    [SMulInvariantMeasure G X μ] (x₀ : X) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := by
  let K := MulAction.stabilizer G x₀
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isClosed_stabilizer x₀).isCompact
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  have hint : ∀ g : Lp ℂ 2 μ,
      Integrable (fun γ : K ↦ LpSpace.precompSMul (G := G) (𝕜 := ℂ) 2 μ (γ : G) g)
        (TauCeti.haarProb K) := fun g ↦
    integrable_of_compact_cont' (TauCeti.haarProb K)
      ((LpSpace.continuous_precompSMul (G := G) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ g).comp
        continuous_subtype_val)
  exact LinearMap.mkContinuous
    { toFun := fun g ↦
        ∫ γ : K, LpSpace.precompSMul (G := G) (𝕜 := ℂ) 2 μ (γ : G) g ∂TauCeti.haarProb K
      map_add' := fun g₁ g₂ ↦ by
        simp only [map_add]
        exact integral_add (hint g₁) (hint g₂)
      map_smul' := fun c g ↦ by
        simp only [map_smul, RingHom.id_apply]
        exact integral_smul c
          (fun γ : K ↦ LpSpace.precompSMul (G := G) (𝕜 := ℂ) 2 μ (γ : G) g) }
    1
    (fun g ↦ by
      rw [one_mul]
      refine (norm_integral_le_integral_norm _).trans ((integral_mono
        (hint g).norm (integrable_const ‖g‖) fun γ ↦ ?_).trans_eq (by simp))
      exact le_of_eq (LpSpace.norm_precompSMul (G := G) (𝕜 := ℂ) 2 μ (γ : G) g))

private theorem stabilizerAvgL2_toLp (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular]
    [SMulInvariantMeasure G X μ] (x₀ : X) (u : C(X, ℂ)) :
    stabilizerAvgL2 G μ x₀ (ContinuousMap.toLp 2 μ ℂ u) =
      ContinuousMap.toLp 2 μ ℂ (stabilizerAvgC G x₀ u) := by
  let K := MulAction.stabilizer G x₀
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isClosed_stabilizer x₀).isCompact
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  have hint := integrable_stabilizer_precompSMulC G x₀ u
  change ∫ γ : K, LpSpace.precompSMul (G := G) (𝕜 := ℂ) 2 μ (γ : G) (ContinuousMap.toLp 2 μ ℂ u)
      ∂TauCeti.haarProb K =
    ContinuousMap.toLp 2 μ ℂ
      (∫ γ : K, ContinuousFn.precompSMul (G := G) (𝕜 := ℂ) (γ : G) u ∂TauCeti.haarProb K)
  rw [← ContinuousLinearMap.integral_comp_comm (ContinuousMap.toLp 2 μ ℂ) hint]
  refine integral_congr_ae (Eventually.of_forall fun γ ↦ ?_)
  exact (LpSpace.toLp_precompSMul (G := G) (𝕜 := ℂ) 2 μ (γ : G) u).symm

private theorem stabilizerAvgL2_mem_of_isClosed (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular]
    [SMulInvariantMeasure G X μ] {Y : Submodule ℂ (Lp ℂ 2 μ)}
    (hY_closed : IsClosed (Y : Set (Lp ℂ 2 μ))) (hY_inv : LpSpace.IsActionInvariant G Y)
    (x₀ : X) {g : Lp ℂ 2 μ} (hg : g ∈ Y) :
    stabilizerAvgL2 G μ x₀ g ∈ Y := by
  let K := MulAction.stabilizer G x₀
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isClosed_stabilizer x₀).isCompact
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  have hint : Integrable (fun γ : K ↦ LpSpace.precompSMul (G := G) (𝕜 := ℂ) 2 μ (γ : G) g)
      (TauCeti.haarProb K) :=
    integrable_of_compact_cont' (TauCeti.haarProb K)
      ((LpSpace.continuous_precompSMul (G := G) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ g).comp
        continuous_subtype_val)
  exact integral_mem_of_isClosed_submodule' hY_closed hint (fun γ ↦ hY_inv hg (γ : G))

private theorem blockProj_stabilizerAvgL2 {I : Type*} (μ : Measure X) [IsFiniteMeasure μ]
    [μ.Regular] [SMulInvariantMeasure G X μ] (H : I → Submodule ℂ C(X, ℂ)) {k : I}
    (hinv : ContinuousFn.IsActionInvariant G (H k)) (x₀ : X) (g : Lp ℂ 2 μ) :
    LpSpace.blockProj μ H k (stabilizerAvgL2 G μ x₀ g) =
      stabilizerAvgL2 G μ x₀ (LpSpace.blockProj μ H k g) := by
  let K := MulAction.stabilizer G x₀
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isClosed_stabilizer x₀).isCompact
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  have hint : Integrable (fun γ : K ↦ LpSpace.precompSMul (G := G) (𝕜 := ℂ) 2 μ (γ : G) g)
      (TauCeti.haarProb K) :=
    integrable_of_compact_cont' (TauCeti.haarProb K)
      ((LpSpace.continuous_precompSMul (G := G) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ g).comp
        continuous_subtype_val)
  change LpSpace.blockProj μ H k
      (∫ γ : K, LpSpace.precompSMul (G := G) (𝕜 := ℂ) 2 μ (γ : G) g ∂TauCeti.haarProb K) =
    ∫ γ : K, LpSpace.precompSMul (G := G) (𝕜 := ℂ) 2 μ (γ : G) (LpSpace.blockProj μ H k g)
      ∂TauCeti.haarProb K
  rw [← ContinuousLinearMap.integral_comp_comm (LpSpace.blockProj μ H k) hint]
  refine integral_congr_ae (Eventually.of_forall fun γ ↦ ?_)
  exact LpSpace.blockProj_precompSMul (G := G) μ H hinv (γ : G) g

private theorem inner_stabilizerAvgL2_left (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular]
    [SMulInvariantMeasure G X μ] (x₀ : X) (g f : Lp ℂ 2 μ) :
    ⟪stabilizerAvgL2 G μ x₀ g, f⟫_ℂ = ⟪g, stabilizerAvgL2 G μ x₀ f⟫_ℂ := by
  let K := MulAction.stabilizer G x₀
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isClosed_stabilizer x₀).isCompact
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  have hint_g : Integrable (fun γ : K ↦ LpSpace.precompSMul (G := G) (𝕜 := ℂ) 2 μ (γ : G) g)
      (TauCeti.haarProb K) :=
    integrable_of_compact_cont' (TauCeti.haarProb K)
      ((LpSpace.continuous_precompSMul (G := G) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ g).comp
        continuous_subtype_val)
  have hint_f : Integrable (fun γ : K ↦ LpSpace.precompSMul (G := G) (𝕜 := ℂ) 2 μ (γ : G) f)
      (TauCeti.haarProb K) :=
    integrable_of_compact_cont' (TauCeti.haarProb K)
      ((LpSpace.continuous_precompSMul (G := G) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ f).comp
        continuous_subtype_val)
  have h1 : ⟪stabilizerAvgL2 G μ x₀ g, f⟫_ℂ =
      starRingEnd ℂ (∫ γ : K, ⟪f, LpSpace.precompSMul (G := G) (𝕜 := ℂ) 2 μ (γ : G) g⟫_ℂ
        ∂TauCeti.haarProb K) := by
    rw [← inner_conj_symm (𝕜 := ℂ) (stabilizerAvgL2 G μ x₀ g) f]
    congr 1
    exact (ContinuousLinearMap.integral_comp_comm (innerSL ℂ f) hint_g).symm
  have h2 : ⟪g, stabilizerAvgL2 G μ x₀ f⟫_ℂ =
      ∫ γ : K, ⟪g, LpSpace.precompSMul (G := G) (𝕜 := ℂ) 2 μ (γ : G) f⟫_ℂ ∂TauCeti.haarProb K :=
    (ContinuousLinearMap.integral_comp_comm (innerSL ℂ g) hint_f).symm
  rw [h1, h2]
  have hconj : starRingEnd ℂ (∫ γ : K, ⟪f, LpSpace.precompSMul (G := G) (𝕜 := ℂ) 2 μ (γ : G) g⟫_ℂ
      ∂TauCeti.haarProb K) =
      ∫ γ : K, ⟪LpSpace.precompSMul (G := G) (𝕜 := ℂ) 2 μ (γ : G) g, f⟫_ℂ ∂TauCeti.haarProb K := by
    have hcomm := (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
      ((innerSL ℂ f).integrable_comp hint_g)).symm
    refine hcomm.trans (integral_congr_ae (Eventually.of_forall fun γ ↦ ?_))
    exact inner_conj_symm (𝕜 := ℂ) _ f
  rw [hconj]
  have hinv_int := (MeasureTheory.Measure.measurePreserving_inv (TauCeti.haarProb K)).integral_comp
    (Homeomorph.inv K).measurableEmbedding
    (fun γ : K ↦ ⟪g, LpSpace.precompSMul (G := G) (𝕜 := ℂ) 2 μ (γ : G) f⟫_ℂ)
  refine Eq.trans ?_ hinv_int
  refine integral_congr_ae (Eventually.of_forall fun γ ↦ ?_)
  dsimp only [Homeomorph.inv_apply, Subgroup.coe_inv]
  simpa using (LpSpace.inner_precompSMul_right (G := G) μ (γ : G)⁻¹ g f).symm

end StabilizerAveraging

/-! ### Normalized stabilizer-invariant basis vectors `e_k ∈ H_k ∩ H(x₀)` -/

section NormalizedStabilizerVector

variable {G X I : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
  [MulAction.IsPretransitive G X] {μ : Measure X} [IsProbabilityMeasure μ] [μ.Regular]
  [SMulInvariantMeasure G X μ] {H : I → Submodule ℂ C(X, ℂ)}

private theorem exists_normalized_stabilizerInvariant_mem (hH : IsGCollection G μ H)
    (x₀ : X) (k : I) :
    ∃ e : C(X, ℂ),
      e ∈ H k ∧
      e ∈ ContinuousFn.stabilizerInvariantSubspace G x₀ ∧
      e x₀ = 1 ∧
      (∀ α : G,
        stabilizerAvgC G x₀ (ContinuousFn.precompSMul (G := G) (𝕜 := ℂ) α e) =
          (e (α • x₀)) • e) ∧
      (∀ g : Lp ℂ 2 μ,
        stabilizerAvgL2 G μ x₀ (LpSpace.blockProj μ H k g) ∈
          Submodule.span ℂ {ContinuousMap.toLp 2 μ ℂ e}) := by
  have hdim : Module.finrank ℂ ↥(H k ⊓ ContinuousFn.stabilizerInvariantSubspace G x₀) = 1 :=
    hH.finrank_inf_stabilizerInvariantSubspace x₀ k
  have : Nontrivial ↥(H k ⊓ ContinuousFn.stabilizerInvariantSubspace G x₀) :=
    Module.nontrivial_of_finrank_eq_succ hdim
  have : FiniteDimensional ℂ ↥(H k ⊓ ContinuousFn.stabilizerInvariantSubspace G x₀) :=
    FiniteDimensional.of_finrank_eq_succ hdim
  obtain ⟨⟨u₀, hu₀_mem⟩, hu₀_ne⟩ :=
    exists_ne (0 : ↥(H k ⊓ ContinuousFn.stabilizerInvariantSubspace G x₀))
  have hu₀_ne' : u₀ ≠ 0 := fun h ↦ hu₀_ne (Subtype.ext h)
  have hspan_u₀ :
      Submodule.span ℂ {(⟨u₀, hu₀_mem⟩ :
        ↥(H k ⊓ ContinuousFn.stabilizerInvariantSubspace G x₀))} = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hu₀_ne).trans hdim.symm)
  have havg_span_u₀ : ∀ w ∈ H k, stabilizerAvgC G x₀ w ∈ Submodule.span ℂ {u₀} := by
    intro w hw
    have hmem_inf : stabilizerAvgC G x₀ w ∈ H k ⊓ ContinuousFn.stabilizerInvariantSubspace G x₀ :=
      ⟨stabilizerAvgC_mem_of_isClosed G (hH.toIsPreGCollection.isClosed k)
        (hH.toIsPreGCollection.isActionInvariant k) x₀ hw,
       stabilizerAvgC_mem_stabilizerInvariantSubspace G x₀ w⟩
    have htop_mem :
        (⟨stabilizerAvgC G x₀ w, hmem_inf⟩ :
          ↥(H k ⊓ ContinuousFn.stabilizerInvariantSubspace G x₀)) ∈
        Submodule.span ℂ {(⟨u₀, hu₀_mem⟩ :
          ↥(H k ⊓ ContinuousFn.stabilizerInvariantSubspace G x₀))} := by
      rw [hspan_u₀]; trivial
    rcases Submodule.mem_span_singleton.mp htop_mem with ⟨c, hc⟩
    exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩
  have hu₀_x₀_ne : u₀ x₀ ≠ 0 := by
    intro hx₀
    apply hu₀_ne'
    ext x
    obtain ⟨α, rfl⟩ := MulAction.exists_smul_eq G x₀ x
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (havg_span_u₀ (ContinuousFn.precompSMul (G := G) (𝕜 := ℂ) α u₀)
        (hH.toIsPreGCollection.isActionInvariant k hu₀_mem.1 α))
    have hev := DFunLike.congr_fun hc x₀
    rw [stabilizerAvgC_apply_self, ContinuousFn.precompSMul_apply, ContinuousMap.smul_apply,
      smul_eq_mul, hx₀, mul_zero] at hev
    exact hev.symm
  let e : C(X, ℂ) := (u₀ x₀)⁻¹ • u₀
  have he_mem_H : e ∈ H k := (H k).smul_mem _ hu₀_mem.1
  have he_mem_stab : e ∈ ContinuousFn.stabilizerInvariantSubspace G x₀ :=
    (ContinuousFn.stabilizerInvariantSubspace G x₀).smul_mem _ hu₀_mem.2
  have he_x₀ : e x₀ = 1 := by simp [e, inv_mul_cancel₀ hu₀_x₀_ne]
  have hspan_e : Submodule.span ℂ {u₀} = Submodule.span ℂ {e} := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem]
      have hu_eq : u₀ = (u₀ x₀) • e := by simp [e, smul_smul, mul_inv_cancel₀ hu₀_x₀_ne]
      rw [hu_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e))
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u₀))
  have havg_span_e : ∀ w ∈ H k, stabilizerAvgC G x₀ w ∈ Submodule.span ℂ {e} := fun w hw ↦ by
    rw [← hspan_e]; exact havg_span_u₀ w hw
  have havg_precomp : ∀ α : G,
      stabilizerAvgC G x₀ (ContinuousFn.precompSMul (G := G) (𝕜 := ℂ) α e) =
        (e (α • x₀)) • e := by
    intro α
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (havg_span_e (ContinuousFn.precompSMul (G := G) (𝕜 := ℂ) α e)
        (hH.toIsPreGCollection.isActionInvariant k he_mem_H α))
    have hev := DFunLike.congr_fun hc x₀
    rw [stabilizerAvgC_apply_self, ContinuousFn.precompSMul_apply, ContinuousMap.smul_apply,
      smul_eq_mul, he_x₀, mul_one] at hev
    rw [← hc, hev]
  refine ⟨e, he_mem_H, he_mem_stab, he_x₀, havg_precomp, fun g ↦ ?_⟩
  let S_L2 : Submodule ℂ (Lp ℂ 2 μ) := Submodule.span ℂ {ContinuousMap.toLp 2 μ ℂ e}
  have hS_closed : IsClosed (S_L2 : Set (Lp ℂ 2 μ)) := S_L2.isClosed_of_finiteDimensional
  have hpre : LpSpace.blockSubspaceL2 μ H k ≤
      S_L2.comap (stabilizerAvgL2 G μ x₀).toLinearMap := by
    rw [LpSpace.blockSubspaceL2_def, ← SetLike.coe_subset_coe, Submodule.topologicalClosure_coe]
    refine closure_minimal ?_ (hS_closed.preimage (stabilizerAvgL2 G μ x₀).continuous)
    rintro _ ⟨w, hw, rfl⟩
    change stabilizerAvgL2 G μ x₀ (ContinuousMap.toLp 2 μ ℂ w) ∈ S_L2
    rw [stabilizerAvgL2_toLp]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (havg_span_e w hw)
    rw [← hc, map_smul]
    exact S_L2.smul_mem c (Submodule.subset_span (Set.mem_singleton _))
  exact hpre (LpSpace.blockProj_mem μ H k g)

end NormalizedStabilizerVector

/-! ### Theorem 4.2 (Theorem 5.1 of Hokamp, `arXiv:2110.12060`) and Theorem 4.1 -/

namespace LpSpace

section ClassificationTheorems

variable {G X I : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
  [MulAction.IsPretransitive G X] {μ : Measure X} [IsProbabilityMeasure μ] [μ.Regular]
  [SMulInvariantMeasure G X μ] {H : I → Submodule ℂ C(X, ℂ)}

/-- **Theorem 4.2 (Theorem 5.1 of Hokamp, `arXiv:2110.12060`, `L^2(μ)` case)**:
for any `G`-collection `H` and any norm-closed `G`-invariant subspace `Y ≤ Lp ℂ 2 μ`, `Y` equals
the `L^2(μ)`-closure of `directSumSubspaceLp μ 2 H Ω` for `Ω = {i : I | ∃ f ∈ Y, π_i f ≠ 0}`. -/
theorem eq_topologicalClosure_directSumSubspaceLp_two (hH : IsGCollection G μ H)
    {Y : Submodule ℂ (Lp ℂ 2 μ)} (hY_closed : IsClosed (Y : Set (Lp ℂ 2 μ)))
    (hY_inv : IsActionInvariant G Y) :
    Y = (directSumSubspaceLp μ 2 H
      {i : I | ∃ f ∈ Y, blockProj μ H i f ≠ 0}).topologicalClosure := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let Ω : Set I := {i : I | ∃ f ∈ Y, blockProj μ H i f ≠ 0}
  refine le_antisymm ?_ ?_
  · intro f hfY
    rw [mem_topologicalClosure_directSumSubspaceLp_two_iff hH.toIsPreGCollection Ω]
    intro i hi
    by_contra hne
    exact hi ⟨f, hfY, hne⟩
  · rw [← SetLike.coe_subset_coe, Submodule.topologicalClosure_coe]
    refine closure_minimal ?_ hY_closed
    change ((directSumSubspaceLp μ 2 H Ω : Submodule ℂ (Lp ℂ 2 μ)) : Set (Lp ℂ 2 μ)) ⊆
      (Y : Set (Lp ℂ 2 μ))
    rw [SetLike.coe_subset_coe, directSumSubspaceLp_def, Submodule.map_le_iff_le_comap,
      ContinuousFn.directSumSubspaceC_def]
    refine iSup₂_le fun i hiΩ ↦ ?_
    rcases hiΩ with ⟨f, hfY, hproj_ne⟩
    have hXne : Nonempty X := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      exact IsProbabilityMeasure.ne_zero μ (Measure.eq_zero_of_isEmpty μ)
    let x₀ : X := Classical.arbitrary X
    choose e he using fun k : I ↦ exists_normalized_stabilizerInvariant_mem hH x₀ k
    have he_H : ∀ k : I, e k ∈ H k := fun k ↦ (he k).1
    have he_stab : ∀ k : I, e k ∈ ContinuousFn.stabilizerInvariantSubspace G x₀ :=
      fun k ↦ (he k).2.1
    have he_x₀ : ∀ k : I, e k x₀ = 1 := fun k ↦ (he k).2.2.1
    have he_precomp : ∀ (k : I) (α : G),
        stabilizerAvgC G x₀ (ContinuousFn.precompSMul (G := G) (𝕜 := ℂ) α (e k)) =
          ((e k) (α • x₀)) • e k := fun k ↦ (he k).2.2.2.1
    have hproj_avg : ∀ (k : I) (g : Lp ℂ 2 μ),
        stabilizerAvgL2 G μ x₀ (blockProj μ H k g) ∈
          Submodule.span ℂ {ContinuousMap.toLp 2 μ ℂ (e k)} := fun k ↦ (he k).2.2.2.2
    -- Step 1: Find `α₀ : G` such that `stabilizerAvgL2 G μ x₀ (precompSMul 2 μ α₀ (π_i f)) ≠ 0`.
    have hex_α₀ : ∃ α₀ : G,
        stabilizerAvgL2 G μ x₀ (precompSMul (G := G) (𝕜 := ℂ) 2 μ α₀ (blockProj μ H i f)) ≠ 0 := by
      by_contra hall0
      push Not at hall0
      have horth_orb : ∀ β : G,
          ⟪blockProj μ H i f,
            ContinuousMap.toLp 2 μ ℂ
              (ContinuousFn.precompSMul (G := G) (𝕜 := ℂ) β (e i))⟫_ℂ = 0 := by
        intro β
        have hstab_ei : stabilizerAvgL2 G μ x₀ (ContinuousMap.toLp 2 μ ℂ (e i)) =
            ContinuousMap.toLp 2 μ ℂ (e i) := by
          rw [stabilizerAvgL2_toLp]
          congr 1
          have h1 := he_precomp i 1
          simpa only [ContinuousFn.precompSMul_one, one_smul, he_x₀ i] using h1
        calc
          ⟪blockProj μ H i f,
              ContinuousMap.toLp 2 μ ℂ
                (ContinuousFn.precompSMul (G := G) (𝕜 := ℂ) β (e i))⟫_ℂ
              = ⟪blockProj μ H i f,
                  precompSMul (G := G) (𝕜 := ℂ) 2 μ β (ContinuousMap.toLp 2 μ ℂ (e i))⟫_ℂ := by
            rw [toLp_precompSMul]
          _ = ⟪precompSMul (G := G) (𝕜 := ℂ) 2 μ β⁻¹ (blockProj μ H i f),
                ContinuousMap.toLp 2 μ ℂ (e i)⟫_ℂ :=
            inner_precompSMul_right (G := G) μ β _ _
          _ = ⟪precompSMul (G := G) (𝕜 := ℂ) 2 μ β⁻¹ (blockProj μ H i f),
                stabilizerAvgL2 G μ x₀ (ContinuousMap.toLp 2 μ ℂ (e i))⟫_ℂ := by
            rw [hstab_ei]
          _ = ⟪stabilizerAvgL2 G μ x₀
                (precompSMul (G := G) (𝕜 := ℂ) 2 μ β⁻¹ (blockProj μ H i f)),
                ContinuousMap.toLp 2 μ ℂ (e i)⟫_ℂ :=
            (inner_stabilizerAvgL2_left G μ x₀ _ _).symm
          _ = 0 := by rw [hall0 β⁻¹, inner_zero_left]
      let W₀ : Submodule ℂ C(X, ℂ) :=
        Submodule.span ℂ
          (Set.range fun β : G ↦ ContinuousFn.precompSMul (G := G) (𝕜 := ℂ) β (e i))
      have hW₀_le : W₀ ≤ H i := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨β, rfl⟩
        exact hH.toIsPreGCollection.isActionInvariant i (he_H i) β
      have hW₀_inv : ContinuousFn.IsActionInvariant G W₀ := by
        rw [ContinuousFn.isActionInvariant_iff]
        intro u hu γ
        induction hu using Submodule.span_induction with
        | mem _ hmem =>
          rcases hmem with ⟨β, rfl⟩
          rw [← ContinuousFn.precompSMul_mul]
          exact Submodule.subset_span ⟨β * γ, rfl⟩
        | zero => simp
        | add u v _ _ hu hv => rw [map_add]; exact W₀.add_mem hu hv
        | smul c u _ hu => rw [map_smul]; exact W₀.smul_mem c hu
      have hW₀_ne : W₀ ≠ ⊥ := by
        intro hbot
        have he_in : e i ∈ W₀ := by
          simpa using (Submodule.subset_span ⟨(1 : G), rfl⟩ :
            ContinuousFn.precompSMul (G := G) (𝕜 := ℂ) (1 : G) (e i) ∈ W₀)
        rw [hbot, Submodule.mem_bot] at he_in
        have := DFunLike.congr_fun he_in x₀
        rw [he_x₀, ContinuousMap.zero_apply] at this
        exact one_ne_zero this
      have hW₀_eq : W₀ = H i :=
        ((hH.toIsPreGCollection.isActionMinimal i).eq_bot_or_eq_of_le
          hW₀_le hW₀_inv).resolve_left hW₀_ne
      have horth_Hi : ∀ v ∈ H i, ⟪blockProj μ H i f, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ = 0 := by
        intro v hv
        rw [← hW₀_eq] at hv
        induction hv using Submodule.span_induction with
        | mem _ hmem => rcases hmem with ⟨β, rfl⟩; exact horth_orb β
        | zero => simp
        | add u v _ _ hu hv => rw [map_add, inner_add_right, hu, hv, add_zero]
        | smul c u _ hu => rw [map_smul, inner_smul_right, hu, mul_zero]
      have horth_block : ∀ w ∈ blockSubspaceL2 μ H i, ⟪blockProj μ H i f, w⟫_ℂ = 0 := by
        intro w hw
        have hcl_sub : (blockSubspaceL2 μ H i : Set (Lp ℂ 2 μ)) ⊆
            {z : Lp ℂ 2 μ | ⟪blockProj μ H i f, z⟫_ℂ = 0} := by
          rw [blockSubspaceL2_def, Submodule.topologicalClosure_coe]
          refine closure_minimal ?_
            (isClosed_eq (innerSL ℂ (blockProj μ H i f)).continuous continuous_const)
          rintro _ ⟨v, hv, rfl⟩
          exact horth_Hi v hv
        exact hcl_sub hw
      have hself0 := horth_block (blockProj μ H i f) (blockProj_mem μ H i f)
      rw [inner_self_eq_zero] at hself0
      exact hproj_ne hself0
    obtain ⟨α₀, hα₀⟩ := hex_α₀
    -- Step 2: Set `f₀ := stabilizerAvgL2 G μ x₀ (precompSMul 2 μ α₀ f) ∈ Y`.
    let f₀ : Lp ℂ 2 μ := stabilizerAvgL2 G μ x₀ (precompSMul (G := G) (𝕜 := ℂ) 2 μ α₀ f)
    have hf₀_mem : f₀ ∈ Y :=
      stabilizerAvgL2_mem_of_isClosed G μ hY_closed hY_inv x₀ (hY_inv hfY α₀)
    have hproj_f₀_span : ∀ k : I,
        ∃ c : ℂ, blockProj μ H k f₀ = c • ContinuousMap.toLp 2 μ ℂ (e k) := by
      intro k
      have hmem : blockProj μ H k f₀ ∈ Submodule.span ℂ {ContinuousMap.toLp 2 μ ℂ (e k)} := by
        dsimp only [f₀]
        rw [blockProj_stabilizerAvgL2 G μ H (hH.toIsPreGCollection.isActionInvariant k)]
        exact hproj_avg k _
      rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
      exact ⟨c, hc.symm⟩
    choose c hc using hproj_f₀_span
    have hci_ne : c i ≠ 0 := by
      intro hci0
      apply hα₀
      have heq : stabilizerAvgL2 G μ x₀
          (precompSMul (G := G) (𝕜 := ℂ) 2 μ α₀ (blockProj μ H i f)) =
          blockProj μ H i f₀ := by
        dsimp only [f₀]
        rw [blockProj_stabilizerAvgL2 G μ H (hH.toIsPreGCollection.isActionInvariant i),
          blockProj_precompSMul (G := G) μ H (hH.toIsPreGCollection.isActionInvariant i)]
      rw [heq, hc i, hci0, zero_smul]
    -- Step 3: Integrate `conj (e_i (α • x₀)) • stabilizerAvgL2 G μ x₀ (precompSMul 2 μ α f₀)`
    -- over `G` against `TauCeti.haarProb G` to isolate the `i`-th block.
    let F : G → Lp ℂ 2 μ := fun α ↦
      starRingEnd ℂ ((e i) (α • x₀)) •
        stabilizerAvgL2 G μ x₀ (precompSMul (G := G) (𝕜 := ℂ) 2 μ α f₀)
    have hF_cont : Continuous F := by
      have h1 : Continuous (fun α : G ↦ starRingEnd ℂ ((e i) (α • x₀))) :=
        Complex.continuous_conj.comp
          ((e i).continuous.comp (continuous_id.smul continuous_const))
      have h2 : Continuous (fun α : G ↦
          stabilizerAvgL2 G μ x₀ (precompSMul (G := G) (𝕜 := ℂ) 2 μ α f₀)) :=
        (stabilizerAvgL2 G μ x₀).continuous.comp
          (continuous_precompSMul (G := G) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ f₀)
      exact h1.smul h2
    have hF_int : Integrable F (TauCeti.haarProb G) :=
      integrable_of_compact_cont' (TauCeti.haarProb G) hF_cont
    let gi : Lp ℂ 2 μ := ∫ α : G, F α ∂TauCeti.haarProb G
    have hgi_mem : gi ∈ Y :=
      integral_mem_of_isClosed_submodule' hY_closed hF_int fun α ↦
        Y.smul_mem _ (stabilizerAvgL2_mem_of_isClosed G μ hY_closed hY_inv x₀ (hY_inv hf₀_mem α))
    have hproj_gi : ∀ k : I, blockProj μ H k gi =
        (c k * ∫ x : X, (e k) x * starRingEnd ℂ ((e i) x) ∂μ) •
          ContinuousMap.toLp 2 μ ℂ (e k) := by
      intro k
      change blockProj μ H k (∫ α : G, F α ∂TauCeti.haarProb G) = _
      rw [← ContinuousLinearMap.integral_comp_comm (blockProj μ H k) hF_int]
      have hterm : ∀ α : G, blockProj μ H k (F α) =
          (c k * ((e k) (α • x₀) * starRingEnd ℂ ((e i) (α • x₀)))) •
            ContinuousMap.toLp 2 μ ℂ (e k) := by
        intro α
        dsimp only [F]
        rw [(blockProj μ H k).map_smul,
          blockProj_stabilizerAvgL2 G μ H (hH.toIsPreGCollection.isActionInvariant k),
          blockProj_precompSMul (G := G) μ H (hH.toIsPreGCollection.isActionInvariant k),
          hc k, (precompSMul (G := G) (𝕜 := ℂ) 2 μ α).map_smul,
          (stabilizerAvgL2 G μ x₀).map_smul, ← toLp_precompSMul,
          stabilizerAvgL2_toLp, he_precomp k α, (ContinuousMap.toLp 2 μ ℂ).map_smul,
          smul_smul, smul_smul]
        congr 1; ring
      simp_rw [hterm, integral_smul_const, integral_const_mul]
      congr 2
      let φ : C(X, ℂ) := ⟨fun x ↦ (e k) x * starRingEnd ℂ ((e i) x),
        (e k).continuous.mul (Complex.continuous_conj.comp (e i).continuous)⟩
      exact (integral_eq_integral_haarProb_orbit_complex (G := G) μ φ x₀).symm
    have hgi_eq : gi = (c i * ∫ x : X, (e i) x * starRingEnd ℂ ((e i) x) ∂μ) •
        ContinuousMap.toLp 2 μ ℂ (e i) := by
      rw [← tsum_blockProj hH.toIsPreGCollection gi, tsum_eq_single i]
      · exact hproj_gi i
      · intro k hki
        rw [hproj_gi k, hH.toIsPreGCollection.orthogonal_integral hki (he_H k) (he_H i),
          mul_zero, zero_smul]
    -- Step 4: Conclude `toLp 2 μ ℂ (e i) ∈ Y`, hence `H i ≤ Y.comap (toLp 2 μ ℂ)` by minimality.
    have hint_pos : ∫ x : X, (e i) x * starRingEnd ℂ ((e i) x) ∂μ ≠ 0 := by
      have hint_sq : Integrable (fun x : X ↦ ‖(e i) x‖ ^ 2) μ :=
        integrable_of_compact_cont' μ (((e i).continuous.norm).pow 2)
      have hsq : ∫ x : X, (e i) x * starRingEnd ℂ ((e i) x) ∂μ =
          ((∫ x : X, ‖(e i) x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
        have hof : ∫ x : X, ((‖(e i) x‖ ^ 2 : ℝ) : ℂ) ∂μ =
            ((∫ x : X, ‖(e i) x‖ ^ 2 ∂μ : ℝ) : ℂ) :=
          (RCLike.ofRealCLM (K := ℂ)).integral_comp_comm hint_sq
        rw [← hof]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsq, Complex.ofReal_ne_zero]
      have : μ.IsOpenPosMeasure := isOpenPosMeasure_of_regular_smulInvariantMeasure G μ
      refine ((integral_pos_iff_support_of_nonneg (fun x ↦ sq_nonneg ‖(e i) x‖) hint_sq).mpr
        ?_).ne'
      exact IsOpen.measure_pos μ (((e i).continuous.norm).pow 2).isOpen_support
        ⟨x₀, by simp [he_x₀]⟩
    have hei_mem_Y : ContinuousMap.toLp 2 μ ℂ (e i) ∈ Y := by
      have hscal_ne : c i * ∫ x : X, (e i) x * starRingEnd ℂ ((e i) x) ∂μ ≠ 0 :=
        mul_ne_zero hci_ne hint_pos
      have hsmul := Y.smul_mem
        (c i * ∫ x : X, (e i) x * starRingEnd ℂ ((e i) x) ∂μ)⁻¹ hgi_mem
      rw [hgi_eq, smul_smul, inv_mul_cancel₀ hscal_ne, one_smul] at hsmul
      exact hsmul
    let W : Submodule ℂ C(X, ℂ) := Y.comap (ContinuousMap.toLp 2 μ ℂ).toLinearMap
    have hW_inv : ContinuousFn.IsActionInvariant G W := by
      rw [ContinuousFn.isActionInvariant_iff]
      intro u hu α
      rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, toLp_precompSMul]
      exact hY_inv hu α
    have hinf_le : H i ⊓ W ≤ H i := inf_le_left
    have hinf_inv : ContinuousFn.IsActionInvariant G (H i ⊓ W) :=
      (hH.toIsPreGCollection.isActionInvariant i).inf hW_inv
    have hinf_ne : H i ⊓ W ≠ ⊥ := by
      intro hbot
      have he_in : e i ∈ H i ⊓ W := ⟨he_H i, hei_mem_Y⟩
      rw [hbot, Submodule.mem_bot] at he_in
      have := DFunLike.congr_fun he_in x₀
      rw [he_x₀, ContinuousMap.zero_apply] at this
      exact one_ne_zero this
    have hinf_eq : H i ⊓ W = H i :=
      ((hH.toIsPreGCollection.isActionMinimal i).eq_bot_or_eq_of_le
        hinf_le hinf_inv).resolve_left hinf_ne
    exact inf_eq_left.mp hinf_eq

end ClassificationTheorems

end LpSpace

namespace ContinuousFn

section Theorem42C

variable {G X I : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
  [MulAction.IsPretransitive G X] {μ : Measure X} [IsProbabilityMeasure μ] [μ.Regular]
  [SMulInvariantMeasure G X μ] {H : I → Submodule ℂ C(X, ℂ)}

/-- **Theorem 4.2 (Theorem 5.1 of Hokamp, `arXiv:2110.12060`, `C(X)` case)**:
for any `G`-collection `H` and any uniformly closed `G`-invariant subspace `Y ≤ C(X, ℂ)`, `Y`
equals the uniform closure of `directSumSubspaceC H Ω` for
`Ω = {i : I | ∃ f ∈ Y, π_i (toLp 2 μ ℂ f) ≠ 0}`. -/
theorem eq_topologicalClosure_directSumSubspaceC (hH : IsGCollection G μ H)
    {Y : Submodule ℂ C(X, ℂ)} (hY_closed : IsClosed (Y : Set C(X, ℂ)))
    (hY_inv : IsActionInvariant G Y) :
    Y = (directSumSubspaceC H
      {i : I | ∃ f ∈ Y,
        LpSpace.blockProj μ H i (ContinuousMap.toLp 2 μ ℂ f) ≠ 0}).topologicalClosure := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let Y2 : Submodule ℂ (Lp ℂ 2 μ) :=
    (Y.map (ContinuousMap.toLp 2 μ ℂ).toLinearMap).topologicalClosure
  have hY2_closed : IsClosed (Y2 : Set (Lp ℂ 2 μ)) := Submodule.isClosed_topologicalClosure _
  have hY2_inv : LpSpace.IsActionInvariant G Y2 :=
    (LpSpace.IsActionInvariant.of_map_continuousMap_toLp 2 μ hY_inv).topologicalClosure
  have hY2_eq := LpSpace.eq_topologicalClosure_directSumSubspaceLp_two hH hY2_closed hY2_inv
  let Ω : Set I := {i : I | ∃ f ∈ Y, LpSpace.blockProj μ H i (ContinuousMap.toLp 2 μ ℂ f) ≠ 0}
  let Ω2 : Set I := {i : I | ∃ g ∈ Y2, LpSpace.blockProj μ H i g ≠ 0}
  have hΩ_eq : Ω = Ω2 := by
    ext i
    refine ⟨?_, ?_⟩
    · rintro ⟨f, hfY, hne⟩
      exact ⟨ContinuousMap.toLp 2 μ ℂ f,
        Submodule.le_topologicalClosure _ ⟨f, hfY, rfl⟩, hne⟩
    · rintro ⟨g, hgY2, hne⟩
      by_contra hnot
      have hker : Y2 ≤ LinearMap.ker (LpSpace.blockProj μ H i).toLinearMap := by
        rw [← SetLike.coe_subset_coe, Submodule.topologicalClosure_coe]
        refine closure_minimal ?_ (LpSpace.blockProj μ H i).isClosed_ker
        rintro _ ⟨f, hfY, rfl⟩
        by_contra hne'
        exact hnot ⟨f, hfY, hne'⟩
      exact hne (hker hgY2)
  change Y2 = (LpSpace.directSumSubspaceLp μ 2 H Ω2).topologicalClosure at hY2_eq
  rw [← hΩ_eq] at hY2_eq
  have hY_pull := comap_toLp_two_closure_eq_self μ hY_inv
  have hY_self : Y.topologicalClosure = Y := SetLike.ext' hY_closed.closure_eq
  rw [hY_self] at hY_pull
  have hE_pull := comap_toLp_two_closure_eq_self μ
    (isActionInvariant_directSumSubspaceC H hH.toIsPreGCollection.isActionInvariant Ω)
  change Y = (directSumSubspaceC H Ω).topologicalClosure
  rw [← hY_pull, ← hE_pull]
  change Y2.comap (ContinuousMap.toLp 2 μ ℂ).toLinearMap =
    (LpSpace.directSumSubspaceLp μ 2 H Ω).topologicalClosure.comap
      (ContinuousMap.toLp 2 μ ℂ).toLinearMap
  rw [hY2_eq]

/-- Existential form of Theorem 4.2 for `C(X, ℂ)`: every uniformly closed `G`-invariant subspace
`Y ≤ C(X, ℂ)` is the uniform closure of `directSumSubspaceC H Ω` for some `Ω : Set I`. -/
theorem exists_subset_eq_topologicalClosure_directSumSubspaceC (hH : IsGCollection G μ H)
    {Y : Submodule ℂ C(X, ℂ)} (hY_closed : IsClosed (Y : Set C(X, ℂ)))
    (hY_inv : IsActionInvariant G Y) :
    ∃ Ω : Set I, Y = (directSumSubspaceC H Ω).topologicalClosure :=
  ⟨_, eq_topologicalClosure_directSumSubspaceC hH hY_closed hY_inv⟩

end Theorem42C

end ContinuousFn

namespace LpSpace

section Theorem42LpAndTheorem41

variable {G X I : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
  [MulAction.IsPretransitive G X] {μ : Measure X} [IsProbabilityMeasure μ] [μ.Regular]
  [SMulInvariantMeasure G X μ] {H : I → Submodule ℂ C(X, ℂ)}

/-- **Theorem 4.2 (Theorem 5.1 of Hokamp, `arXiv:2110.12060`, `L^p(μ)` case for
`1 ≤ p < ∞`)**: for any `G`-collection `H` and any norm-closed `G`-invariant subspace
`Y ≤ Lp ℂ p μ`, `Y` equals the `L^p(μ)`-closure of `directSumSubspaceLp μ p H Ω` for
`Ω = {i : I | ∃ f ∈ Y, blockProjLp μ H hH.toIsPreGCollection p i f ≠ 0}`, where `blockProjLp`
is the `L^1(μ)`-extended reproducing-kernel projection of Remark 2.12. -/
theorem eq_topologicalClosure_directSumSubspaceLp (hH : IsGCollection G μ H)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {Y : Submodule ℂ (Lp ℂ p μ)} (hY_closed : IsClosed (Y : Set (Lp ℂ p μ)))
    (hY_inv : IsActionInvariant G Y) :
    Y = (directSumSubspaceLp μ p H
      {i : I | ∃ f ∈ Y,
        blockProjLp (G := G) μ H hH.toIsPreGCollection p i f ≠ 0}).topologicalClosure := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let YC : Submodule ℂ C(X, ℂ) := Y.comap (ContinuousMap.toLp p μ ℂ).toLinearMap
  have hYC_closed : IsClosed (YC : Set C(X, ℂ)) :=
    hY_closed.preimage (ContinuousMap.toLp p μ ℂ).continuous
  have hYC_inv : ContinuousFn.IsActionInvariant G YC := by
    rw [ContinuousFn.isActionInvariant_iff]
    intro u hu α
    rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, toLp_precompSMul]
    exact hY_inv hu α
  have hYC_eq := ContinuousFn.eq_topologicalClosure_directSumSubspaceC hH hYC_closed hYC_inv
  have hdense := topologicalClosure_inter_continuousMap_eq_self (G := G) hp μ hY_closed hY_inv
  let Ω : Set I :=
    {i : I | ∃ f ∈ Y, blockProjLp (G := G) μ H hH.toIsPreGCollection p i f ≠ 0}
  have hΩ_yc : {i : I | ∃ u ∈ YC,
      blockProj μ H i (ContinuousMap.toLp 2 μ ℂ u) ≠ 0} = Ω := by
    ext i
    refine ⟨?_, ?_⟩
    · rintro ⟨u, huYC, hne⟩
      refine ⟨ContinuousMap.toLp p μ ℂ u, huYC, ?_⟩
      exact (blockProjLp_ne_zero_iff_blockProj_toLp_two_ne_zero
        μ H hH.toIsPreGCollection i u).mpr hne
    · rintro ⟨f, hfY, hne⟩
      by_contra hnot
      have hker : YC.map (ContinuousMap.toLp p μ ℂ).toLinearMap ≤
          LinearMap.ker (blockProjLp (G := G) μ H hH.toIsPreGCollection p i).toLinearMap := by
        rintro _ ⟨u, huYC, rfl⟩
        change blockProjLp (G := G) μ H hH.toIsPreGCollection p i
          (ContinuousMap.toLp p μ ℂ u) = 0
        by_contra hne'
        exact hnot ⟨u, huYC, (blockProjLp_ne_zero_iff_blockProj_toLp_two_ne_zero
          μ H hH.toIsPreGCollection i u).mp hne'⟩
      have hker_cl : Y ≤
          LinearMap.ker (blockProjLp (G := G) μ H hH.toIsPreGCollection p i).toLinearMap := by
        rw [← hdense, ← SetLike.coe_subset_coe, Submodule.topologicalClosure_coe]
        exact closure_minimal hker
          (blockProjLp (G := G) μ H hH.toIsPreGCollection p i).isClosed_ker
      exact hne (hker_cl hfY)
  rw [hΩ_yc] at hYC_eq
  have hgoal : (YC.map (ContinuousMap.toLp p μ ℂ).toLinearMap).topologicalClosure =
      (directSumSubspaceLp μ p H Ω).topologicalClosure := by
    rw [hYC_eq]
    apply le_antisymm
    · rw [← SetLike.coe_subset_coe, Submodule.topologicalClosure_coe]
      refine closure_minimal ?_ (directSumSubspaceLp μ p H Ω).isClosed_topologicalClosure
      rintro _ ⟨u, hu, rfl⟩
      exact map_mem_closure (ContinuousMap.toLp p μ ℂ).continuous (SetLike.mem_coe.mpr hu)
        fun v hv ↦ ⟨v, hv, rfl⟩
    · exact Submodule.topologicalClosure_mono
        (Submodule.map_mono (Submodule.le_topologicalClosure _))
  exact hdense.symm.trans hgoal

/-- Existential form of Theorem 4.2 for `Lp ℂ p μ` (`1 ≤ p < ∞`): every norm-closed
`G`-invariant subspace `Y ≤ Lp ℂ p μ` is the `L^p(μ)`-closure of `directSumSubspaceLp μ p H Ω`
for some `Ω : Set I`. -/
theorem exists_subset_eq_topologicalClosure_directSumSubspaceLp (hH : IsGCollection G μ H)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {Y : Submodule ℂ (Lp ℂ p μ)} (hY_closed : IsClosed (Y : Set (Lp ℂ p μ)))
    (hY_inv : IsActionInvariant G Y) :
    ∃ Ω : Set I, Y = (directSumSubspaceLp μ p H Ω).topologicalClosure :=
  ⟨_, eq_topologicalClosure_directSumSubspaceLp hH hp hY_closed hY_inv⟩

/-- **Theorem 4.1 (constructive index-set form)**: for any
`G`-collection `H` and any weak*-closed `G`-invariant subspace `Y ≤ Lp ℂ ∞ μ`, `Y` equals
`weakStarClosureSubmodule (directSumSubspaceLp μ ∞ H Ω)` for
`Ω = {i : I | ∃ f ∈ Y, π_i (inftyToLp ℂ μ 2 f) ≠ 0}`. -/
theorem eq_weakStarClosure_directSumSubspace_of_isWeakStarClosed_isActionInvariant
    (hH : IsGCollection G μ H) {Y : Submodule ℂ (Lp ℂ ∞ μ)}
    (hY_ws : IsWeakStarClosed (Y : Set (Lp ℂ ∞ μ))) (hY_inv : IsActionInvariant G Y) :
    Y = weakStarClosureSubmodule
      (directSumSubspaceLp μ ∞ H
        {i : I | ∃ f ∈ Y, blockProj μ H i (inftyToLp ℂ μ 2 f) ≠ 0}) := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let Y2 : Submodule ℂ (Lp ℂ 2 μ) :=
    (Y.map (inftyToLp ℂ μ 2).toLinearMap).topologicalClosure
  have hY2_closed : IsClosed (Y2 : Set (Lp ℂ 2 μ)) := Submodule.isClosed_topologicalClosure _
  have hY2_inv : IsActionInvariant G Y2 := by
    refine IsActionInvariant.topologicalClosure ?_
    rw [isActionInvariant_iff]
    rintro _ ⟨f, hfY, rfl⟩ α
    rw [ContinuousLinearMap.coe_coe, ← inftyToLp_precompSMul]
    exact ⟨precompSMul (𝕜 := ℂ) ∞ μ α f, hY_inv hfY α, rfl⟩
  have hY2_eq := eq_topologicalClosure_directSumSubspaceLp_two hH hY2_closed hY2_inv
  let Ω : Set I := {i : I | ∃ f ∈ Y, blockProj μ H i (inftyToLp ℂ μ 2 f) ≠ 0}
  let Ω2 : Set I := {i : I | ∃ g ∈ Y2, blockProj μ H i g ≠ 0}
  have hΩ_eq : Ω = Ω2 := by
    ext i
    refine ⟨?_, ?_⟩
    · rintro ⟨f, hfY, hne⟩
      exact ⟨inftyToLp ℂ μ 2 f, Submodule.le_topologicalClosure _ ⟨f, hfY, rfl⟩, hne⟩
    · rintro ⟨g, hgY2, hne⟩
      by_contra hnot
      have hker : Y2 ≤ LinearMap.ker (blockProj μ H i).toLinearMap := by
        rw [← SetLike.coe_subset_coe, Submodule.topologicalClosure_coe]
        refine closure_minimal ?_ (blockProj μ H i).isClosed_ker
        rintro _ ⟨f, hfY, rfl⟩
        by_contra hne'
        exact hnot ⟨f, hfY, hne'⟩
      exact hne (hker hgY2)
  change Y2 = (directSumSubspaceLp μ 2 H Ω2).topologicalClosure at hY2_eq
  rw [← hΩ_eq] at hY2_eq
  change Y = weakStarClosureSubmodule (directSumSubspaceLp μ ∞ H Ω)
  rw [weakStarClosure_directSumSubspace_eq_comap_two hH.toIsPreGCollection Ω, ← hY2_eq]
  exact (hY_inv.isWeakStarClosed_iff_eq_comap_topologicalClosure_two).mp hY_ws

/-- **Theorem 4.1**: if `Y` is a weak*-closed `G`-invariant
subspace of `Lp ℂ ∞ μ`, then `Y = weakStarClosureSubmodule (directSumSubspaceLp μ ∞ H Ω)` for
some `Ω : Set I`. -/
theorem exists_subset_eq_weakStarClosure_directSumSubspace (hH : IsGCollection G μ H)
    {Y : Submodule ℂ (Lp ℂ ∞ μ)} (hY_ws : IsWeakStarClosed (Y : Set (Lp ℂ ∞ μ)))
    (hY_inv : IsActionInvariant G Y) :
    ∃ Ω : Set I, Y = weakStarClosureSubmodule (directSumSubspaceLp μ ∞ H Ω) :=
  ⟨_, eq_weakStarClosure_directSumSubspace_of_isWeakStarClosed_isActionInvariant hH hY_ws hY_inv⟩

/-- **Remark 2.10 (Uniqueness of `G`-collection blocks)**: when a `G`-collection `H` exists on
`C(X, ℂ)`, every nonzero closed `G`-minimal subspace `W ≤ C(X, ℂ)` appears uniquely as `H i` for a
single index `i : I`. -/
theorem unique_block_of_isGCollection (hH : IsGCollection G μ H)
    {W : Submodule ℂ C(X, ℂ)} (hW_closed : IsClosed (W : Set C(X, ℂ)))
    (hW_min : ContinuousFn.IsActionMinimal G W) (hW_ne : W ≠ ⊥) :
    ∃! i : I, H i = W := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let Ω : Set I :=
    {i : I | ∃ f ∈ W, blockProj μ H i (ContinuousMap.toLp 2 μ ℂ f) ≠ 0}
  have hW_eq := ContinuousFn.eq_topologicalClosure_directSumSubspaceC hH hW_closed
    hW_min.isActionInvariant
  have hHi_eq : ∀ i ∈ Ω, H i = W := by
    intro i hiΩ
    have hle : H i ≤ W := by
      rw [hW_eq]
      exact (ContinuousFn.le_directSumSubspaceC H hiΩ).trans
        (Submodule.le_topologicalClosure _)
    have hHi_ne : H i ≠ ⊥ := by
      intro hbot
      rcases hiΩ with ⟨f, _, hne⟩
      have hsub_bot : blockSubspaceL2 μ H i = ⊥ := by
        rw [blockSubspaceL2_def, hbot, Submodule.map_bot]
        exact SetLike.ext' isClosed_singleton.closure_eq
      have hmem := blockProj_mem μ H i (ContinuousMap.toLp 2 μ ℂ f)
      rw [hsub_bot, Submodule.mem_bot] at hmem
      exact hne hmem
    exact (hW_min.eq_bot_or_eq_of_le
      hle (hH.toIsPreGCollection.isActionInvariant i)).resolve_left hHi_ne
  have hΩ_ne : Ω.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hW_bot : W = ⊥ := by
      change W = (ContinuousFn.directSumSubspaceC H Ω).topologicalClosure at hW_eq
      rw [hW_eq, hemp, ContinuousFn.directSumSubspaceC_empty]
      exact SetLike.ext' isClosed_singleton.closure_eq
    exact hW_ne hW_bot
  obtain ⟨i₀, hi₀⟩ := hΩ_ne
  refine ⟨i₀, hHi_eq i₀ hi₀, fun j hj ↦ ?_⟩
  have hjΩ : j ∈ Ω := by
    have hHj_ne : H j ≠ ⊥ := hj ▸ hW_ne
    obtain ⟨f, hfHj, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hHj_ne
    refine ⟨f, hj ▸ hfHj, ?_⟩
    rw [blockProj_toLp_of_mem μ H hfHj]
    intro h0
    have : μ.IsOpenPosMeasure := isOpenPosMeasure_of_regular_smulInvariantMeasure G μ
    exact hf_ne ((ContinuousMap.toLp_injective (p := 2) (μ := μ) (𝕜 := ℂ)) (by simpa using h0))
  by_contra hji₀
  have horth : ∀ f₁ ∈ H j, ∀ f₂ ∈ H i₀,
      ∫ x, f₁ x * starRingEnd ℂ (f₂ x) ∂μ = 0 :=
    fun f₁ hf₁ f₂ hf₂ ↦ hH.toIsPreGCollection.orthogonal_integral hji₀ hf₁ hf₂
  obtain ⟨f, hfW, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
  have h0 := horth f (hj ▸ hfW) f (hHi_eq i₀ hi₀ ▸ hfW)
  have hint_sq : Integrable (fun x : X ↦ ‖f x‖ ^ 2) μ :=
    integrable_of_compact_cont' μ ((f.continuous.norm).pow 2)
  have hsq : ∫ x : X, f x * starRingEnd ℂ (f x) ∂μ = ((∫ x : X, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    have hof : ∫ x : X, ((‖f x‖ ^ 2 : ℝ) : ℂ) ∂μ = ((∫ x : X, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) :=
      (RCLike.ofRealCLM (K := ℂ)).integral_comp_comm hint_sq
    rw [← hof]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsq, Complex.ofReal_eq_zero] at h0
  have : μ.IsOpenPosMeasure := isOpenPosMeasure_of_regular_smulInvariantMeasure G μ
  have hpos : 0 < ∫ x : X, ‖f x‖ ^ 2 ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun x ↦ sq_nonneg ‖f x‖) hint_sq]
    have hex_ne : ∃ x₁ : X, f x₁ ≠ 0 := by
      by_contra hall0
      push Not at hall0
      exact hf_ne (ContinuousMap.ext hall0)
    obtain ⟨x₁, hx₁⟩ := hex_ne
    exact IsOpen.measure_pos μ ((f.continuous.norm).pow 2).isOpen_support ⟨x₁, by simp [hx₁]⟩
  linarith

end Theorem42LpAndTheorem41

end LpSpace

/-! ### Concrete instantiations: `n`-torus Hardy space `H^∞(𝕋^n)` and `U(2)` obstruction -/

namespace ContinuousFn

/-- **Concrete `G`-collection on `Fin n → Circle`**: for any regular translation-invariant Borel
probability measure `μ` on the `n`-torus `Fin n → Circle`, the family of one-dimensional character
subspaces `torusCharSpan : (Fin n → ℤ) → Submodule ℂ C(Fin n → Circle, ℂ)` is a `G`-collection. -/
theorem isGCollection_torusCharSpan {n : ℕ} (μ : Measure (Fin n → Circle))
    [IsProbabilityMeasure μ] [μ.Regular]
    [SMulInvariantMeasure (Fin n → Circle) (Fin n → Circle) μ] :
    IsGCollection (Fin n → Circle) μ (torusCharSpan (n := n)) := by
  have h1 : ∀ k : Fin n → ℤ,
      IsClosed (torusCharSpan k : Set C(Fin n → Circle, ℂ)) ∧
        IsActionMinimal (Fin n → Circle) (torusCharSpan k) :=
    fun k ↦ ⟨isClosed_torusCharSpan k, isActionMinimal_torusCharSpan k⟩
  have h2 : Pairwise fun k l : Fin n → ℤ ↦
      ∀ f₁ ∈ torusCharSpan k, ∀ f₂ ∈ torusCharSpan l,
        ∫ z, f₁ z * starRingEnd ℂ (f₂ z) ∂μ = 0 :=
    fun _ _ hkl ↦ pairwise_orthogonal_torusCharSpan μ hkl
  have h3 : IsHilbertSum ℂ
      (fun k : Fin n → ℤ ↦ ↥((torusCharSpan k).map (ContinuousMap.toLp 2 μ ℂ).toLinearMap))
      (fun k : Fin n → ℤ ↦
        ((torusCharSpan k).map (ContinuousMap.toLp 2 μ ℂ).toLinearMap).subtypeₗᵢ) :=
    isHilbertSum_torusCharSpan μ
  have hstar : ∀ (x : Fin n → Circle) (k : Fin n → ℤ),
      Module.finrank ℂ ↥(torusCharSpan k ⊓ stabilizerInvariantSubspace (Fin n → Circle) x) = 1 :=
    fun x k ↦ finrank_inf_stabilizerInvariantSubspace_torusCharSpan k x
  exact ⟨⟨h1, h2, h3⟩, hstar⟩

/-- **Remark 2.10 (`U(2)` obstruction to property `(*)`)**: on the compact homogeneous space
`X = Matrix.unitaryGroup (Fin 2) ℂ` under left translation by `G = Matrix.unitaryGroup (Fin 2) ℂ`,
no `G`-collection can include the closed `U(2)`-minimal subspace `unitaryTwoColSpace ![1, 0]`,
because `dim_ℂ (unitaryTwoColSpace ![1, 0] ⊓ H(1)) = 2 ≠ 1`. -/
theorem not_isGCollection_of_mem_unitaryTwoColSpace_e0 :
    let : MeasurableSpace (Matrix.unitaryGroup (Fin 2) ℂ) := borel _
    have : BorelSpace (Matrix.unitaryGroup (Fin 2) ℂ) := ⟨rfl⟩
    ∀ (μ : Measure (Matrix.unitaryGroup (Fin 2) ℂ)) [IsFiniteMeasure μ]
      {I : Type*} {H : I → Submodule ℂ C(Matrix.unitaryGroup (Fin 2) ℂ, ℂ)},
      (∃ i : I, H i = unitaryTwoColSpace ![1, 0]) →
      ¬ IsGCollection (Matrix.unitaryGroup (Fin 2) ℂ) μ H := by
  let : MeasurableSpace (Matrix.unitaryGroup (Fin 2) ℂ) := borel _
  have : BorelSpace (Matrix.unitaryGroup (Fin 2) ℂ) := ⟨rfl⟩
  dsimp only
  intro μ _ I H ⟨i, hi⟩ hG
  have h1 := hG.finrank_inf_stabilizerInvariantSubspace
    (1 : Matrix.unitaryGroup (Fin 2) ℂ) i
  rw [hi, finrank_inf_stabilizerInvariantSubspace_unitaryTwoColSpace_e0] at h1
  omega

/-- **Remark 2.10 (Nonexistence of a `G`-collection on `U(2)`)**: for any regular
left-`U(2)`-invariant Borel probability measure `μ` on `Matrix.unitaryGroup (Fin 2) ℂ`, no
`G`-collection exists. -/
theorem not_exists_isGCollection_unitaryTwo :
    let : MeasurableSpace (Matrix.unitaryGroup (Fin 2) ℂ) := borel _
    have : BorelSpace (Matrix.unitaryGroup (Fin 2) ℂ) := ⟨rfl⟩
    ∀ (μ : Measure (Matrix.unitaryGroup (Fin 2) ℂ)) [IsProbabilityMeasure μ] [μ.Regular]
      [SMulInvariantMeasure (Matrix.unitaryGroup (Fin 2) ℂ) (Matrix.unitaryGroup (Fin 2) ℂ) μ]
      {I : Type*} {H : I → Submodule ℂ C(Matrix.unitaryGroup (Fin 2) ℂ, ℂ)},
      ¬ IsGCollection (Matrix.unitaryGroup (Fin 2) ℂ) μ H := by
  let : MeasurableSpace (Matrix.unitaryGroup (Fin 2) ℂ) := borel _
  have : BorelSpace (Matrix.unitaryGroup (Fin 2) ℂ) := ⟨rfl⟩
  dsimp only
  intro μ _ _ _ I H hG
  have hcm := isClosed_and_isActionMinimal_unitaryTwoColSpace_e0
  have hne : unitaryTwoColSpace ![1, 0] ≠ ⊥ := by
    intro hbot
    have h0 : unitaryTwoColEval ![1, 0] ![1, 0] ∈ unitaryTwoColSpace ![1, 0] := ⟨![1, 0], rfl⟩
    rw [hbot, Submodule.mem_bot] at h0
    have h1 := DFunLike.congr_fun h0 1
    simp at h1
  obtain ⟨i, hi, -⟩ :=
    LpSpace.unique_block_of_isGCollection (G := Matrix.unitaryGroup (Fin 2) ℂ) hG hcm.1 hcm.2 hne
  exact not_isGCollection_of_mem_unitaryTwoColSpace_e0 μ ⟨i, hi⟩ hG

end ContinuousFn

namespace LpSpace

/-- **Concrete Instantiation of Theorem 4.1 on `H^∞(𝕋^n)`**: for any regular
translation-invariant Borel probability measure `μ` on `Fin n → Circle`, the weak*-closed
translation-invariant Hardy subspace `torusHardySubspace n μ ≤ Lp ℂ ∞ μ` coincides with the
weak*-closure of the algebraic direct sum of the nonnegative-frequency character subspaces
`torusCharSpan k` (`∀ j, 0 ≤ k j`). -/
theorem torusHardySubspace_eq_weakStarClosure_directSumSubspace {n : ℕ}
    (μ : Measure (Fin n → Circle)) [IsProbabilityMeasure μ] [μ.Regular]
    [SMulInvariantMeasure (Fin n → Circle) (Fin n → Circle) μ] :
    torusHardySubspace n μ =
      weakStarClosureSubmodule
        (directSumSubspaceLp μ ∞ (ContinuousFn.torusCharSpan (n := n))
          {k : Fin n → ℤ | ∀ j : Fin n, 0 ≤ k j}) := by
  let hG := ContinuousFn.isGCollection_torusCharSpan μ
  rw [eq_weakStarClosure_directSumSubspace_of_isWeakStarClosed_isActionInvariant hG
    (isWeakStarClosed_torusHardySubspace n μ) (isActionInvariant_torusHardySubspace n μ)]
  congr 2
  ext k
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hfH, hne⟩
    by_contra hnot
    simp only [Set.mem_ofPred_eq, not_forall, not_le] at hnot
    rcases hnot with ⟨j, hj⟩
    apply hne
    rw [blockProj_eq_zero_iff, Submodule.mem_orthogonal]
    intro w hw
    have hcl_sub : (blockSubspaceL2 μ (ContinuousFn.torusCharSpan (n := n)) k :
        Set (Lp ℂ 2 μ)) ⊆ {z : Lp ℂ 2 μ | ⟪z, inftyToLp ℂ μ 2 f⟫_ℂ = 0} := by
      rw [blockSubspaceL2_def, Submodule.topologicalClosure_coe]
      refine closure_minimal ?_
        (isClosed_eq ((innerSL ℂ (inftyToLp ℂ μ 2 f)).continuous.star.congr fun z ↦ by
          simp [RCLike.star_def]) continuous_const)
      rintro _ ⟨u, hu, rfl⟩
      rw [SetLike.mem_coe, ContinuousFn.mem_torusCharSpan_iff] at hu
      rcases hu with ⟨c, rfl⟩
      dsimp only [Set.mem_ofPred_eq, ContinuousLinearMap.coe_coe]
      rw [L2.inner_def (𝕜 := ℂ)]
      have hae : (fun z ↦ ⟪(ContinuousMap.toLp 2 μ ℂ (c • ContinuousFn.torusChar k) :
            (Fin n → Circle) → ℂ) z, (inftyToLp ℂ μ 2 f : (Fin n → Circle) → ℂ) z⟫_ℂ) =ᵐ[μ]
          fun z ↦ starRingEnd ℂ c * (f z * starRingEnd ℂ (ContinuousFn.torusChar k z)) := by
        filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ
            (c • ContinuousFn.torusChar k),
          coeFn_inftyToLp (p := 2) f] with z hz1 hz2
        rw [hz1, hz2, ContinuousMap.smul_apply, smul_eq_mul, RCLike.inner_apply, map_mul]
        ring
      rw [integral_congr_ae hae, integral_const_mul,
        (mem_torusHardySubspace_iff.mp hfH) k ⟨j, hj⟩, mul_zero]
    exact hcl_sub hw
  · intro hk
    refine ⟨ContinuousMap.toLp ∞ μ ℂ (ContinuousFn.torusChar k),
      (toLp_torusChar_mem_torusHardySubspace_iff μ k).mpr hk, ?_⟩
    have hmem_span : ContinuousFn.torusChar k ∈ ContinuousFn.torusCharSpan k :=
      ContinuousFn.mem_torusCharSpan_iff.mpr ⟨1, one_smul ℂ _⟩
    rw [inftyToLp_toLp_continuousMap (p := 2),
      blockProj_toLp_of_mem μ (ContinuousFn.torusCharSpan (n := n)) hmem_span]
    intro h0
    have : μ.IsOpenPosMeasure :=
      isOpenPosMeasure_of_regular_smulInvariantMeasure (Fin n → Circle) μ
    have hchar0 := (ContinuousMap.toLp_injective (p := 2) (μ := μ) (𝕜 := ℂ))
      (h0.trans (map_zero (ContinuousMap.toLp 2 μ ℂ)).symm)
    have hval := DFunLike.congr_fun hchar0 1
    simp at hval

end LpSpace

end Papers.arxiv_2206_01303
