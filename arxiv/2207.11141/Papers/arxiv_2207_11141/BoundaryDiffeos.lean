module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Celledoni, Helge Glöckner, Jørgen
   Riseth, Alexander Schmeding, "Deep neural networks on diffeomorphism groups for optimal shape
   reparameterization", arXiv:2207.11141 (v2), https://arxiv.org/abs/2207.11141, DOI:
   https://doi.org/10.1007/s10543-023-00989-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11141.BoundaryPerturbation
public import Papers.arxiv_2207_11141.CurveBasis
public import Papers.arxiv_2207_11141.CurveShapeSpace

import TauCeti.Topology.Algebra.Group.Connected
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Connected.PathConnected

/-!
# Identity-Component Generation, 1D Residual Diffeomorphisms, and Unit-Disk Swirl Witness

Identity-component generation for boundary-fixing diffeomorphism groups, canonical isomorphism
$\mathrm{Diff}_\partial([0, 1]) \simeq^* \mathrm{Diff}^+([0, 1])$, deep projected 1D curve
residual neural networks with $L^2$ SRVT / $Q$-transform distance invariance, and a concrete
2D smooth swirl witness on the closed unit disk, proved under standard Lean axioms.

## Main declarations

* `unitLipBallBoundaryFixing`, `isOpen_unitLipBallBoundaryFixing`,
  `unitLipBallBoundaryFixing_subset_connectedComponentOfOne`,
  `closure_unitLipBallBoundaryFixing_eq_connectedComponentOfOne`,
  `subgroupClosure_invKappa_boundaryUnitLipCm_eq_connectedComponent`,
  `subgroupClosure_invKappa_boundaryUnitLip_eq_connectedComponent`.
* `denseInterior_unitIntervalSet`, `boundaryFixingUnitIntervalMulEquivCurveDiffPlus`.
* `curveResidualBoundaryMap`, `curveResidualLayerDiffeo`, `curveProjectedLayerDiffeo`,
  `curveDeepResidualDiffeo`, `curveDeepResidualDiffeo_mem_connectedComponentOfOne`,
  `curveResidualLayerDiffPlus`, `curveProjectedLayerDiffPlus`, `curveDeepResidualDiffPlus`,
  `curveDeepProjectedDiffPlus`, `curveL2Dist_srvt_reparam_deepProjected`,
  `curveL2Dist_curveQTransform_reparam_deepProjected`.
* `unitDisk`, `rot90`, `diskSwirlField`, `isCompact_unitDisk`, `convex_unitDisk`,
  `denseInterior_unitDisk`, `norm_eq_one_of_mem_frontier_unitDisk`, `contDiff_diskSwirlField`,
  `diskSwirlMap`, `diskSwirlMap_mem_boundaryUnitLip`, `diskSwirlMap_ne_zero`, `diskSwirlDiffeo`,
  `diskSwirlDiffeo_ne_one`, `exists_nontrivial_boundaryFixingDiff_unitDisk`.

## Source correspondence

* `main.tex` (`arXiv:2207.11141v2`):
  * Section 2.1 (, eq. (2.2), lines 218–222) and
    Section 2.3 (, eq. (2.9), lines 387–403): orientation-preserving group
    $\mathrm{Diff}^+([0, 1])$, deep residual composition, and SRVT / $Q$-transform invariance.
  * Section 3 (, non-polytopal disk example on line 419; Footnote 1 on
    line 625) and Section 5.1 (, eqs. (5.3)–(5.6), lines 991–1016):
    subgroup generation of the identity component, curve residual diffeomorphism layers, and
    unit-disk witness.

## Formalization notes

None.
-/

public noncomputable section

open Filter Function LocallyConvex Real Set Topology
open scoped ContDiff NNReal

namespace Papers.arxiv_2207_11141

section IdentityComponent
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Elementary boundary-fixing `C^m` diffeomorphisms `φ` satisfying `derivNorm 1 (κ φ) < 1`. -/
def unitLipBallBoundaryFixing (m : ℕ∞) (Ω : Set E) :
    Set (CompactBoundaryFixingDiff m Ω) :=
  {φ | CompactContDiffMap.derivNorm 1 (CompactDiffeomorph.kappa φ.1) < 1}
theorem unitLipBallBoundaryFixing_def (m : ℕ∞) (Ω : Set E) :
    unitLipBallBoundaryFixing m Ω =
      {φ | CompactContDiffMap.derivNorm 1 (CompactDiffeomorph.kappa φ.1) < 1} := by rfl
@[simp, grind =] theorem mem_unitLipBallBoundaryFixing_iff {m : ℕ∞} {Ω : Set E}
    {φ : CompactBoundaryFixingDiff m Ω} :
    φ ∈ unitLipBallBoundaryFixing m Ω ↔
      CompactContDiffMap.derivNorm 1 (CompactDiffeomorph.kappa φ.1) < 1 := by
  rw [unitLipBallBoundaryFixing_def, Set.mem_ofPred_eq]
/-- Identity element `1` belongs to `unitLipBallBoundaryFixing m Ω`. -/
theorem one_mem_unitLipBallBoundaryFixing (m : ℕ∞) (Ω : Set E) :
    (1 : CompactBoundaryFixingDiff m Ω) ∈ unitLipBallBoundaryFixing m Ω := by
  simp [CompactContDiffMap.derivNorm_zero_map]

/-- For `1 ≤ m`, `unitLipBallBoundaryFixing m Ω` is an open neighborhood of `1` in
`CompactBoundaryFixingDiff m Ω`. -/
theorem isOpen_unitLipBallBoundaryFixing {m : ℕ∞} {Ω : Set E}
    (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) (h1m : (1 : ℕ∞) ≤ m) :
    @IsOpen (CompactBoundaryFixingDiff m Ω)
        (@instTopologicalSpaceSubtype _ _ (CompactDiffeomorph.topology hΩ hΩu))
        (unitLipBallBoundaryFixing m Ω) ∧
      unitLipBallBoundaryFixing m Ω ∈
        @nhds (CompactBoundaryFixingDiff m Ω)
          (@instTopologicalSpaceSubtype _ _ (CompactDiffeomorph.topology hΩ hΩu)) 1 :=
  let _ := CompactContDiffMap.topology (m := m) (F := E) hΩ hΩu
  let _ := CompactDiffeomorph.topology (m := m) hΩ hΩu
  have hopen : IsOpen (unitLipBallBoundaryFixing m Ω) :=
    (CompactContDiffMap.isOpen_derivNorm_one_lt_one (F := E) hΩ hΩu h1m).1.preimage
      ((CompactDiffeomorph.continuous_kappa hΩ hΩu).comp continuous_subtype_val)
  ⟨hopen, hopen.mem_nhds (one_mem_unitLipBallBoundaryFixing m Ω)⟩

/-- Straight-line path `t ↦ id + t • κ φ` connects every `φ ∈ unitLipBallBoundaryFixing m Ω`
to `1`, placing `unitLipBallBoundaryFixing m Ω` inside the identity component. -/
theorem unitLipBallBoundaryFixing_subset_connectedComponentOfOne [CompleteSpace E]
    {m : ℕ∞} {Ω : Set E} (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω) (hΩi : (interior Ω).Nonempty)
    (h1m : (1 : ℕ∞) ≤ m) :
    unitLipBallBoundaryFixing m Ω ⊆
      (@Subgroup.connectedComponentOfOne (CompactBoundaryFixingDiff m Ω)
        (@instTopologicalSpaceSubtype _ _
          (CompactDiffeomorph.topology hΩc (uniqueDiffOn_convex hΩv hΩi))) _
        (CompactDiffeomorph.isTopologicalGroup_boundaryFixingSubgroup
          hΩc (uniqueDiffOn_convex hΩv hΩi)) :
        Set (CompactBoundaryFixingDiff m Ω)) := by
  have hΩu := uniqueDiffOn_convex hΩv hΩi
  let _ := CompactContDiffMap.topology (m := m) (F := E) hΩc hΩu
  let _ := CompactDiffeomorph.topology (m := m) hΩc hΩu
  have _ := CompactDiffeomorph.isTopologicalGroup_boundaryFixingSubgroup (m := m) hΩc hΩu
  have _ := CompactContDiffMap.continuousSMul (𝕜 := ℝ) (m := m) (F := E) hΩc hΩu
  have h1m_nat : ((1 : ℕ) : ℕ∞) ≤ m := by simpa using h1m
  intro φ hφ
  set f := CompactDiffeomorph.kappa φ.1
  have hf_bdry : f ∈ CompactContDiffMap.boundaryVanishingSubmodule m Ω E :=
    CompactDiffeomorph.kappa_mem_boundaryVanishing_iff.mpr φ.2
  have hf_norm : CompactContDiffMap.derivNorm 1 f < 1 := mem_unitLipBallBoundaryFixing_iff.mp hφ
  have htf_bdry : ∀ t : unitInterval,
      (t : ℝ) • f ∈ CompactContDiffMap.boundaryVanishingSubmodule m Ω E :=
    fun t ↦ (CompactContDiffMap.boundaryVanishingSubmodule m Ω E).smul_mem (t : ℝ) hf_bdry
  have htf_norm : ∀ t : unitInterval, CompactContDiffMap.derivNorm 1 ((t : ℝ) • f) < 1 := fun t ↦ by
    have hle := CompactContDiffMap.derivNorm_smul_le hΩc hΩu h1m_nat (t : ℝ) f
    have htn : ‖(t : ℝ)‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_nonneg t.2.1]; exact t.2.2
    linarith [mul_le_mul_of_nonneg_right htn (CompactContDiffMap.derivNorm_nonneg 1 f)]
  let γ : unitInterval → CompactBoundaryFixingDiff m Ω := fun t ↦
    ⟨ofBoundaryVanishingDerivNormLtOne hΩc hΩv hΩi h1m (htf_bdry t) (htf_norm t),
      ofBoundaryVanishingDerivNormLtOne_mem_boundaryFixing hΩc hΩv hΩi h1m
        (htf_bdry t) (htf_norm t)⟩
  have hγ_cont : Continuous γ := by
    refine Topology.IsInducing.subtypeVal.continuous_iff.mpr ?_
    rw [(CompactDiffeomorph.isEmbedding_kappa hΩc hΩu).continuous_iff]
    exact (continuous_subtype_val.smul continuous_const).congr fun t ↦
      (kappa_ofBoundaryVanishingDerivNormLtOne hΩc hΩv hΩi h1m (htf_bdry t) (htf_norm t)).symm
  have hγ0 : γ 0 = 1 := Subtype.ext (CompactDiffeomorph.kappa_injective (by simp [γ]))
  have hγ1 : γ 1 = φ := Subtype.ext (CompactDiffeomorph.kappa_injective (by simp [γ, f]))
  exact pathComponent_subset_component (1 : CompactBoundaryFixingDiff m Ω)
    ⟨{ toFun := γ, continuous_toFun := hγ_cont, source' := hγ0, target' := hγ1 }⟩

/-- Subgroup generation of the identity component of `CompactBoundaryFixingDiff m Ω` (`1 ≤ m`)
by `unitLipBallBoundaryFixing m Ω`. -/
theorem closure_unitLipBallBoundaryFixing_eq_connectedComponentOfOne [CompleteSpace E]
    {m : ℕ∞} {Ω : Set E} (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω) (hΩi : (interior Ω).Nonempty)
    (h1m : (1 : ℕ∞) ≤ m) :
    Subgroup.closure (unitLipBallBoundaryFixing m Ω) =
      @Subgroup.connectedComponentOfOne (CompactBoundaryFixingDiff m Ω)
        (@instTopologicalSpaceSubtype _ _
          (CompactDiffeomorph.topology hΩc (uniqueDiffOn_convex hΩv hΩi))) _
        (CompactDiffeomorph.isTopologicalGroup_boundaryFixingSubgroup
          hΩc (uniqueDiffOn_convex hΩv hΩi)) :=
  have hΩu := uniqueDiffOn_convex hΩv hΩi
  let _ := CompactDiffeomorph.topology (m := m) hΩc hΩu
  have _ := CompactDiffeomorph.isTopologicalGroup_boundaryFixingSubgroup (m := m) hΩc hΩu
  Subgroup.closure_eq_connectedComponentOfOne_of_mem_nhds_one_of_subset
    (isOpen_unitLipBallBoundaryFixing hΩc hΩu h1m).2
    (unitLipBallBoundaryFixing_subset_connectedComponentOfOne hΩc hΩv hΩi h1m)

/-- Preimage of `boundaryUnitLipCm m Ω` under `boundaryGlobalChartCm m Ω` equals
`unitLipBallBoundaryFixing m Ω`. -/
theorem preimage_boundaryGlobalChartCm_unitLip_eq (m : ℕ∞) (Ω : Set E) :
    boundaryGlobalChartCm m Ω ⁻¹' boundaryUnitLipCm m Ω = unitLipBallBoundaryFixing m Ω := by
  ext φ; simp [boundaryGlobalChartCm_def]

/-- Subgroup generated by `κ⁻¹(𝒰₁^{C^m}(Ω))` equals the identity component of
$\mathrm{Diff}_\partial^{C^m}(\Omega)$ (`1 ≤ m`). -/
theorem subgroupClosure_invKappa_boundaryUnitLipCm_eq_connectedComponent [CompleteSpace E]
    {m : ℕ∞} {Ω : Set E} (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω) (hΩne : Ω.Nonempty)
    (hΩd : closure (interior Ω) = Ω) (h1m : (1 : ℕ∞) ≤ m) :
    let hΩu := uniqueDiffOn_of_denseInterior hΩc hΩv hΩne hΩd
    Subgroup.closure (boundaryGlobalChartCm m Ω ⁻¹' boundaryUnitLipCm m Ω) =
      @Subgroup.connectedComponentOfOne (CompactBoundaryFixingDiff m Ω)
        (@instTopologicalSpaceSubtype _ _ (CompactDiffeomorph.topology hΩc hΩu)) _
        (CompactDiffeomorph.isTopologicalGroup_boundaryFixingSubgroup hΩc hΩu) := by
  rw [preimage_boundaryGlobalChartCm_unitLip_eq]
  exact closure_unitLipBallBoundaryFixing_eq_connectedComponentOfOne hΩc hΩv
    ((denseInterior_iff_interior_nonempty hΩc hΩv).mp ⟨hΩne, hΩd⟩) h1m

/-- Subgroup generated by `κ⁻¹(𝒰₁(Ω))` equals the identity component of
$\mathrm{Diff}_\partial(\Omega)$. -/
theorem subgroupClosure_invKappa_boundaryUnitLip_eq_connectedComponent [CompleteSpace E]
    {Ω : Set E} (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω) (hΩne : Ω.Nonempty)
    (hΩd : closure (interior Ω) = Ω) :
    let hΩu := uniqueDiffOn_of_denseInterior hΩc hΩv hΩne hΩd
    Subgroup.closure (boundaryGlobalChart Ω ⁻¹' boundaryUnitLip Ω) =
      @Subgroup.connectedComponentOfOne (CompactBoundaryFixingDiff (⊤ : ℕ∞) Ω)
        (@instTopologicalSpaceSubtype _ _ (CompactDiffeomorph.topology hΩc hΩu)) _
        (CompactDiffeomorph.isTopologicalGroup_boundaryFixingSubgroup hΩc hΩu) :=
  subgroupClosure_invKappa_boundaryUnitLipCm_eq_connectedComponent hΩc hΩv hΩne hΩd le_top
end IdentityComponent

section CurveIntervalIso

/-- `unitIntervalSet` is nonempty and equals the closure of its interior. -/
theorem denseInterior_unitIntervalSet :
    unitIntervalSet.Nonempty ∧ closure (interior unitIntervalSet) = unitIntervalSet :=
  (denseInterior_iff_interior_nonempty isCompact_unitIntervalSet convex_unitIntervalSet).mpr
    ⟨1 / 2, by rw [interior_unitIntervalSet]; norm_num⟩

private lemma derivWithin_pos_of_mem_boundaryFixing_unitIntervalSet
    (φ : CompactBoundaryFixingDiff (⊤ : ℕ∞) unitIntervalSet) {x : ℝ} (hx : x ∈ unitIntervalSet) :
    0 < derivWithin φ.1.toCompactContDiffMap.extend unitIntervalSet x := by
  have hΩu := uniqueDiffOn_unitIntervalSet
  let F := φ.1.toCompactContDiffMap.extend
  have hF_cd := φ.1.contDiffOn_extend_toFun
  have hF_maps : MapsTo F unitIntervalSet unitIntervalSet := fun z hz ↦ by
    dsimp only [F]; rw [φ.1.toCompactContDiffMap.extend_apply_of_mem hz]; exact (φ.1 ⟨z, hz⟩).2
  have hGF : EqOn (φ.1⁻¹.toCompactContDiffMap.extend ∘ F) id unitIntervalSet := fun z hz ↦ by
    dsimp only [F, Function.comp_apply, id_eq]
    rw [φ.1.toCompactContDiffMap.extend_apply_of_mem hz,
      CompactDiffeomorph.toCompactContDiffMap_apply, φ.1⁻¹.toCompactContDiffMap.extend_coe,
      CompactDiffeomorph.toCompactContDiffMap_apply, CompactDiffeomorph.inv_apply,
      φ.1.symm_apply_apply]
  have hF_diff : ∀ z ∈ unitIntervalSet,
      HasDerivWithinAt F (derivWithin F unitIntervalSet z) unitIntervalSet z :=
    fun z hz ↦ (hF_cd.differentiableOn (by simp) z hz).hasDerivWithinAt
  have hF_ne : ∀ z ∈ unitIntervalSet, derivWithin F unitIntervalSet z ≠ 0 := fun z hz ↦
    right_ne_zero_of_mul_eq_one (by
      rw [← ((φ.1⁻¹.contDiffOn_extend_toFun.differentiableOn (by simp) (F z)
        (hF_maps hz)).hasDerivWithinAt.comp z (hF_diff z hz) hF_maps).derivWithin (hΩu z hz),
        ((hasDerivWithinAt_id z unitIntervalSet).congr hGF (hGF hz)).derivWithin (hΩu z hz)])
  have hF_bd : ∀ z (hz : z ∈ unitIntervalSet), z ∈ frontier unitIntervalSet → F z = z :=
    fun z hz hfr ↦ by
      dsimp only [F]; rw [φ.1.toCompactContDiffMap.extend_apply_of_mem hz,
        CompactDiffeomorph.toCompactContDiffMap_apply, φ.2 ⟨z, hz⟩ hfr]
  have hF_cd_Icc : ContDiffOn ℝ ∞ F (Icc (0 : ℝ) 1) := by rwa [← unitIntervalSet_def]
  obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope F zero_lt_one hF_cd_Icc.continuousOn fun z hz ↦
    ((hF_diff z (unitIntervalSet_def ▸ Ioo_subset_Icc_self hz)).hasDerivAt
      (unitIntervalSet_def ▸ Icc_mem_nhds hz.1 hz.2)).differentiableAt.differentiableWithinAt
  have hc_dw : derivWithin F unitIntervalSet c = 1 := by
    rw [← ((hF_diff c (unitIntervalSet_def ▸ Ioo_subset_Icc_self hc)).hasDerivAt
      (unitIntervalSet_def ▸ Icc_mem_nhds hc.1 hc.2)).deriv, hc_eq,
      hF_bd 1 one_mem_unitIntervalSet (by rw [frontier_unitIntervalSet]; simp),
      hF_bd 0 zero_mem_unitIntervalSet (by rw [frontier_unitIntervalSet]; simp)]
    norm_num
  by_contra hnot
  rcases convex_unitIntervalSet.isPreconnected.intermediate_value hx
    (unitIntervalSet_def ▸ Ioo_subset_Icc_self hc)
    ((contDiffOn_infty_iff_derivWithin hΩu).mp hF_cd).2.continuousOn
    ⟨le_of_not_gt hnot, by linarith⟩ with ⟨z, hz, hz0⟩
  exact hF_ne z hz hz0

private def boundaryFixingUnitIntervalToCurveDiffPlus
    (φ : CompactBoundaryFixingDiff (⊤ : ℕ∞) unitIntervalSet) : CurveDiffPlus where
  toCompactContDiffMap :=
    CompactContDiffMap.ofContDiffOn φ.1.toCompactContDiffMap.extend φ.1.contDiffOn_extend_toFun
  map_zero := by
    have h0 : (0 : ℝ) ∈ frontier unitIntervalSet := by rw [frontier_unitIntervalSet]; simp
    have hEq := congrArg Subtype.val (φ.2 ⟨0, zero_mem_unitIntervalSet⟩ h0)
    change φ.1.toCompactContDiffMap.extend 0 = 0
    rwa [φ.1.toCompactContDiffMap.extend_apply_of_mem zero_mem_unitIntervalSet,
      CompactDiffeomorph.toCompactContDiffMap_apply]
  map_one := by
    have h1 : (1 : ℝ) ∈ frontier unitIntervalSet := by rw [frontier_unitIntervalSet]; simp
    have hEq := congrArg Subtype.val (φ.2 ⟨1, one_mem_unitIntervalSet⟩ h1)
    change φ.1.toCompactContDiffMap.extend 1 = 1
    rwa [φ.1.toCompactContDiffMap.extend_apply_of_mem one_mem_unitIntervalSet,
      CompactDiffeomorph.toCompactContDiffMap_apply]
  deriv_pos x hx := by
    have hEq : EqOn (CompactContDiffMap.ofContDiffOn φ.1.toCompactContDiffMap.extend
        φ.1.contDiffOn_extend_toFun).extend φ.1.toCompactContDiffMap.extend unitIntervalSet :=
      fun z hz ↦ by rw [CompactContDiffMap.extend_apply_of_mem _ hz]; rfl
    rw [derivWithin_congr hEq (hEq hx)]
    exact derivWithin_pos_of_mem_boundaryFixing_unitIntervalSet φ hx

/-- Canonical group isomorphism `Diff_∂([0, 1]) ≃* CurveDiffPlus`. -/
def boundaryFixingUnitIntervalMulEquivCurveDiffPlus :
    CompactBoundaryFixingDiff (⊤ : ℕ∞) unitIntervalSet ≃* CurveDiffPlus where
  toFun := boundaryFixingUnitIntervalToCurveDiffPlus
  invFun ψ := ⟨ψ.toCompactSmoothDiffeomorph, ψ.toCompactSmoothDiffeomorph_mem_boundaryFixing⟩
  left_inv φ := Subtype.ext (CompactDiffeomorph.ext fun t ↦ Subtype.ext (by
    change (boundaryFixingUnitIntervalToCurveDiffPlus φ).toCompactSmoothDiffeomorph t = (φ.1 t : ℝ)
    rw [CurveDiffPlus.toCompactSmoothDiffeomorph_apply, CurveDiffPlus.coe_eval]
    change φ.1.toCompactContDiffMap.extend t.1 = (φ.1 t : ℝ)
    rw [φ.1.toCompactContDiffMap.extend_coe, CompactDiffeomorph.toCompactContDiffMap_apply]))
  right_inv ψ := CurveDiffPlus.ext fun t ↦ by
    change (boundaryFixingUnitIntervalToCurveDiffPlus
      ⟨ψ.toCompactSmoothDiffeomorph, ψ.toCompactSmoothDiffeomorph_mem_boundaryFixing⟩) t = ψ t
    change ψ.toCompactSmoothDiffeomorph.toCompactContDiffMap.extend t.1 = ψ t
    rw [ψ.toCompactSmoothDiffeomorph.toCompactContDiffMap.extend_apply_of_mem t.2,
      CompactDiffeomorph.toCompactContDiffMap_apply, ψ.toCompactSmoothDiffeomorph_apply,
      ψ.coe_eval]
  map_mul' φ ψ := CurveDiffPlus.ext fun t ↦ by
    change ((φ * ψ).1.toCompactContDiffMap.extend t.1) =
      (boundaryFixingUnitIntervalToCurveDiffPlus φ *
        boundaryFixingUnitIntervalToCurveDiffPlus ψ) t
    rw [(φ * ψ).1.toCompactContDiffMap.extend_coe,
      CompactDiffeomorph.toCompactContDiffMap_apply, CurveDiffPlus.mul_apply]
    change (φ.1 (ψ.1 t) : ℝ) = (φ.1.toCompactContDiffMap.extend
      ((boundaryFixingUnitIntervalToCurveDiffPlus ψ).eval t : ℝ))
    have hψt : (boundaryFixingUnitIntervalToCurveDiffPlus ψ).eval t = ψ.1 t := by
      ext; rw [CurveDiffPlus.coe_eval]
      change ψ.1.toCompactContDiffMap.extend t.1 = (ψ.1 t : ℝ)
      rw [ψ.1.toCompactContDiffMap.extend_coe, CompactDiffeomorph.toCompactContDiffMap_apply]
    rw [hψt, φ.1.toCompactContDiffMap.extend_coe, CompactDiffeomorph.toCompactContDiffMap_apply]

@[simp, grind =] theorem boundaryFixingUnitIntervalMulEquivCurveDiffPlus_apply
    (φ : CompactBoundaryFixingDiff (⊤ : ℕ∞) unitIntervalSet) (t : unitIntervalSet) :
    boundaryFixingUnitIntervalMulEquivCurveDiffPlus φ t = (φ.1 t : ℝ) := by
  change (boundaryFixingUnitIntervalToCurveDiffPlus φ) t = (φ.1 t : ℝ)
  change φ.1.toCompactContDiffMap.extend t.1 = (φ.1 t : ℝ)
  rw [φ.1.toCompactContDiffMap.extend_coe, CompactDiffeomorph.toCompactContDiffMap_apply]
@[simp, grind =] theorem boundaryFixingUnitIntervalMulEquivCurveDiffPlus_eval
    (φ : CompactBoundaryFixingDiff (⊤ : ℕ∞) unitIntervalSet) (t : unitIntervalSet) :
    (boundaryFixingUnitIntervalMulEquivCurveDiffPlus φ).eval t = φ.1 t := by
  ext; rw [CurveDiffPlus.coe_eval, boundaryFixingUnitIntervalMulEquivCurveDiffPlus_apply]
@[simp, grind =] theorem boundaryFixingUnitIntervalMulEquivCurveDiffPlus_symm_apply
    (ψ : CurveDiffPlus) (t : unitIntervalSet) :
    (boundaryFixingUnitIntervalMulEquivCurveDiffPlus.symm ψ).1 t = ψ.eval t := by
  change (⟨ψ.toCompactSmoothDiffeomorph, _⟩ :
    CompactBoundaryFixingDiff (⊤ : ℕ∞) unitIntervalSet).1 t = ψ.eval t
  exact ψ.toCompactSmoothDiffeomorph_apply t
end CurveIntervalIso

section CurveResidualLayers

/-- Truncated 1D Fourier sine residual in `boundaryVanishingSubmodule ⊤ unitIntervalSet ℝ`. -/
def curveResidualBoundaryMap {M : ℕ} (w : Fin M → ℝ) :
    CompactContDiffMap.boundaryVanishingSubmodule (⊤ : ℕ∞) unitIntervalSet ℝ :=
  ⟨curveResidual w, curveResidual_mem_boundaryVanishingSubmodule w⟩
theorem curveResidualBoundaryMap_def {M : ℕ} (w : Fin M → ℝ) :
    curveResidualBoundaryMap w =
      ⟨curveResidual w, curveResidual_mem_boundaryVanishingSubmodule w⟩ := by rfl
@[simp, grind =] theorem curveResidualBoundaryMap_apply {M : ℕ} (w : Fin M → ℝ)
    (t : unitIntervalSet) :
    (curveResidualBoundaryMap w : CompactSmoothMap unitIntervalSet ℝ) t =
      curveResidual w t := by
  rw [curveResidualBoundaryMap_def]

/-- Feasible weights `w ∈ curveFeasibleSet M ε` (`0 < ε`) give `curveResidualBoundaryMap w ∈ 𝒰₁`.
-/
theorem curveResidualBoundaryMap_mem_boundaryUnitLip {M : ℕ} {ε : ℝ} (hε : 0 < ε)
    {w : Fin M → ℝ} (hw : w ∈ curveFeasibleSet M ε) :
    curveResidualBoundaryMap w ∈ boundaryUnitLip unitIntervalSet := by
  rw [mem_boundaryUnitLipCm_iff]
  have h1 := (derivNorm_one_curveResidual_le w).trans (mem_curveFeasibleSet_iff.mp hw)
  change CompactContDiffMap.derivNorm 1 (curveResidualBoundaryMap w).1 < 1
  rw [curveResidualBoundaryMap_def]; linarith

/-- Elementary 1D Fourier residual layer `x ↦ x + curveResidual w x` in
`CompactBoundaryFixingDiff ⊤ unitIntervalSet`. -/
def curveResidualLayerDiffeo {M : ℕ} {ε : ℝ} (hε : 0 < ε) {w : Fin M → ℝ}
    (hw : w ∈ curveFeasibleSet M ε) : CompactBoundaryFixingDiff (⊤ : ℕ∞) unitIntervalSet :=
  boundaryUnitLipInvChart isCompact_unitIntervalSet convex_unitIntervalSet
    denseInterior_unitIntervalSet.1 denseInterior_unitIntervalSet.2
    ⟨curveResidualBoundaryMap w, curveResidualBoundaryMap_mem_boundaryUnitLip hε hw⟩
@[simp, grind =] theorem curveResidualLayerDiffeo_apply {M : ℕ} {ε : ℝ} (hε : 0 < ε)
    {w : Fin M → ℝ} (hw : w ∈ curveFeasibleSet M ε) (t : unitIntervalSet) :
    ((curveResidualLayerDiffeo hε hw).1 t : ℝ) = t.1 + curveResidual w t := by
  exact (boundaryUnitLipInvChartCm_apply isCompact_unitIntervalSet convex_unitIntervalSet
    denseInterior_unitIntervalSet.1 denseInterior_unitIntervalSet.2 le_top _ t).trans
    (by simp [curveResidualBoundaryMap_apply])
@[simp, grind =] theorem boundaryGlobalChart_curveResidualLayerDiffeo {M : ℕ} {ε : ℝ} (hε : 0 < ε)
    {w : Fin M → ℝ} (hw : w ∈ curveFeasibleSet M ε) :
    boundaryGlobalChart unitIntervalSet (curveResidualLayerDiffeo hε hw) =
      curveResidualBoundaryMap w :=
  boundaryGlobalChartCm_invChart isCompact_unitIntervalSet convex_unitIntervalSet
    denseInterior_unitIntervalSet.1 denseInterior_unitIntervalSet.2 le_top _

/-- Projected 1D Fourier residual layer in `CompactBoundaryFixingDiff ⊤ unitIntervalSet`
(`0 < ε ≤ 1`). -/
def curveProjectedLayerDiffeo {M : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (w : Fin M → ℝ) : CompactBoundaryFixingDiff (⊤ : ℕ∞) unitIntervalSet :=
  curveResidualLayerDiffeo hε (curveProject_mem_feasibleSet hε1 w)

/-- $L$-layer deep residual composition in `CompactBoundaryFixingDiff ⊤ unitIntervalSet`. -/
def curveDeepResidualDiffeo {L M : ℕ} {ε : ℝ} (hε : 0 < ε) {W : Fin L → Fin M → ℝ}
    (hW : ∀ ℓ, W ℓ ∈ curveFeasibleSet M ε) :
    CompactBoundaryFixingDiff (⊤ : ℕ∞) unitIntervalSet :=
  (List.ofFn fun ℓ : Fin L ↦ curveResidualLayerDiffeo hε (hW ℓ)).reverse.prod
theorem curveDeepResidualDiffeo_def {L M : ℕ} {ε : ℝ} (hε : 0 < ε) {W : Fin L → Fin M → ℝ}
    (hW : ∀ ℓ, W ℓ ∈ curveFeasibleSet M ε) :
    curveDeepResidualDiffeo hε hW =
      (List.ofFn fun ℓ : Fin L ↦ curveResidualLayerDiffeo hε (hW ℓ)).reverse.prod := by rfl
@[simp, grind =] theorem curveDeepResidualDiffeo_zero {M : ℕ} {ε : ℝ} (hε : 0 < ε)
    {W : Fin 0 → Fin M → ℝ} (hW : ∀ ℓ, W ℓ ∈ curveFeasibleSet M ε) :
    curveDeepResidualDiffeo hε hW = 1 := by
  rw [curveDeepResidualDiffeo_def]; rfl
/-- Layer-by-layer recurrence for `curveDeepResidualDiffeo`. -/
theorem curveDeepResidualDiffeo_succ_apply {L M : ℕ} {ε : ℝ} (hε : 0 < ε)
    {W : Fin (L + 1) → Fin M → ℝ} (hW : ∀ ℓ, W ℓ ∈ curveFeasibleSet M ε)
    (t : unitIntervalSet) :
    ((curveDeepResidualDiffeo hε hW).1 t : ℝ) =
      ((curveDeepResidualDiffeo hε (fun ℓ : Fin L ↦ hW ℓ.castSucc)).1 t : ℝ) +
        curveResidual (W (Fin.last L))
          ((curveDeepResidualDiffeo hε (fun ℓ : Fin L ↦ hW ℓ.castSucc)).1 t) := by
  have hprod : curveDeepResidualDiffeo hε hW =
      curveResidualLayerDiffeo hε (hW (Fin.last L)) *
        curveDeepResidualDiffeo hε (fun ℓ : Fin L ↦ hW ℓ.castSucc) := by
    simp only [curveDeepResidualDiffeo_def, List.ofFn_succ', List.concat_eq_append,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.prod_cons]
  rw [hprod]
  exact curveResidualLayerDiffeo_apply hε (hW (Fin.last L)) _

/-- Every $L$-layer feasible 1D Fourier residual network lies in the identity component of
$\mathrm{Diff}_\partial([0, 1])$. -/
theorem curveDeepResidualDiffeo_mem_connectedComponentOfOne {L M : ℕ} {ε : ℝ} (hε : 0 < ε)
    {W : Fin L → Fin M → ℝ} (hW : ∀ ℓ, W ℓ ∈ curveFeasibleSet M ε) :
    let hΩu := uniqueDiffOn_of_denseInterior isCompact_unitIntervalSet convex_unitIntervalSet
      denseInterior_unitIntervalSet.1 denseInterior_unitIntervalSet.2
    curveDeepResidualDiffeo hε hW ∈
      @Subgroup.connectedComponentOfOne (CompactBoundaryFixingDiff (⊤ : ℕ∞) unitIntervalSet)
        (@instTopologicalSpaceSubtype _ _
          (CompactDiffeomorph.topology isCompact_unitIntervalSet hΩu)) _
        (CompactDiffeomorph.isTopologicalGroup_boundaryFixingSubgroup
          isCompact_unitIntervalSet hΩu) := by
  intro hΩu
  change curveDeepResidualDiffeo hε hW ∈
    (@Subgroup.connectedComponentOfOne (CompactBoundaryFixingDiff (⊤ : ℕ∞) unitIntervalSet)
      (@instTopologicalSpaceSubtype _ _
        (CompactDiffeomorph.topology isCompact_unitIntervalSet hΩu)) _
      (CompactDiffeomorph.isTopologicalGroup_boundaryFixingSubgroup
        isCompact_unitIntervalSet hΩu) :
      Set (CompactBoundaryFixingDiff (⊤ : ℕ∞) unitIntervalSet))
  rw [← subgroupClosure_invKappa_boundaryUnitLip_eq_connectedComponent isCompact_unitIntervalSet
    convex_unitIntervalSet denseInterior_unitIntervalSet.1 denseInterior_unitIntervalSet.2]
  rw [curveDeepResidualDiffeo_def]
  refine Subgroup.list_prod_mem _ fun φ hφ ↦ ?_
  rw [List.mem_reverse, List.mem_ofFn] at hφ; obtain ⟨ℓ, rfl⟩ := hφ
  refine Subgroup.subset_closure ?_
  change boundaryGlobalChart unitIntervalSet (curveResidualLayerDiffeo hε (hW ℓ)) ∈
    boundaryUnitLip unitIntervalSet
  rw [boundaryGlobalChart_curveResidualLayerDiffeo]
  exact curveResidualBoundaryMap_mem_boundaryUnitLip hε (hW ℓ)

/-- Elementary 1D Fourier residual layer in `CurveDiffPlus` (`0 < ε`). -/
def curveResidualLayerDiffPlus {M : ℕ} {ε : ℝ} (hε : 0 < ε) {w : Fin M → ℝ}
    (hw : w ∈ curveFeasibleSet M ε) : CurveDiffPlus :=
  boundaryFixingUnitIntervalMulEquivCurveDiffPlus (curveResidualLayerDiffeo hε hw)
theorem curveResidualLayerDiffPlus_def {M : ℕ} {ε : ℝ} (hε : 0 < ε) {w : Fin M → ℝ}
    (hw : w ∈ curveFeasibleSet M ε) :
    curveResidualLayerDiffPlus hε hw =
      boundaryFixingUnitIntervalMulEquivCurveDiffPlus (curveResidualLayerDiffeo hε hw) := by rfl
@[simp, grind =] theorem curveResidualLayerDiffPlus_apply {M : ℕ} {ε : ℝ} (hε : 0 < ε)
    {w : Fin M → ℝ} (hw : w ∈ curveFeasibleSet M ε) (t : unitIntervalSet) :
    curveResidualLayerDiffPlus hε hw t = t.1 + curveResidual w t := by
  rw [curveResidualLayerDiffPlus_def, boundaryFixingUnitIntervalMulEquivCurveDiffPlus_apply,
    curveResidualLayerDiffeo_apply]

/-- Projected 1D Fourier residual layer in `CurveDiffPlus` (`0 < ε ≤ 1`). -/
def curveProjectedLayerDiffPlus {M : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (w : Fin M → ℝ) : CurveDiffPlus :=
  boundaryFixingUnitIntervalMulEquivCurveDiffPlus (curveProjectedLayerDiffeo hε hε1 w)
theorem curveProjectedLayerDiffPlus_def {M : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (w : Fin M → ℝ) :
    curveProjectedLayerDiffPlus hε hε1 w =
      boundaryFixingUnitIntervalMulEquivCurveDiffPlus (curveProjectedLayerDiffeo hε hε1 w) := by
  rfl
@[simp, grind =] theorem curveProjectedLayerDiffPlus_apply {M : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (w : Fin M → ℝ) (t : unitIntervalSet) :
    curveProjectedLayerDiffPlus hε hε1 w t = t.1 + curveResidual (curveProject M ε w) t := by
  rw [curveProjectedLayerDiffPlus_def, boundaryFixingUnitIntervalMulEquivCurveDiffPlus_apply]
  exact curveResidualLayerDiffeo_apply hε (curveProject_mem_feasibleSet hε1 w) t

/-- Deep $L$-layer residual diffeomorphism in `CurveDiffPlus`. -/
def curveDeepResidualDiffPlus {L M : ℕ} {ε : ℝ} (hε : 0 < ε) {W : Fin L → Fin M → ℝ}
    (hW : ∀ ℓ, W ℓ ∈ curveFeasibleSet M ε) : CurveDiffPlus :=
  (List.ofFn fun ℓ : Fin L ↦ curveResidualLayerDiffPlus hε (hW ℓ)).reverse.prod
theorem curveDeepResidualDiffPlus_def {L M : ℕ} {ε : ℝ} (hε : 0 < ε) {W : Fin L → Fin M → ℝ}
    (hW : ∀ ℓ, W ℓ ∈ curveFeasibleSet M ε) :
    curveDeepResidualDiffPlus hε hW =
      (List.ofFn fun ℓ : Fin L ↦ curveResidualLayerDiffPlus hε (hW ℓ)).reverse.prod := by rfl
/-- `boundaryFixingUnitIntervalMulEquivCurveDiffPlus` sends `curveDeepResidualDiffeo` to
`curveDeepResidualDiffPlus`. -/
theorem boundaryFixingUnitIntervalMulEquivCurveDiffPlus_deepResidual {L M : ℕ} {ε : ℝ}
    (hε : 0 < ε) {W : Fin L → Fin M → ℝ} (hW : ∀ ℓ, W ℓ ∈ curveFeasibleSet M ε) :
    boundaryFixingUnitIntervalMulEquivCurveDiffPlus (curveDeepResidualDiffeo hε hW) =
      curveDeepResidualDiffPlus hε hW := by
  rw [curveDeepResidualDiffeo_def, map_list_prod]
  simp [curveDeepResidualDiffPlus_def, curveResidualLayerDiffPlus_def, List.map_reverse,
    Function.comp_def]
@[simp, grind =] theorem curveDeepResidualDiffPlus_zero {M : ℕ} {ε : ℝ} (hε : 0 < ε)
    {W : Fin 0 → Fin M → ℝ} (hW : ∀ ℓ, W ℓ ∈ curveFeasibleSet M ε) :
    curveDeepResidualDiffPlus hε hW = 1 := by
  rw [curveDeepResidualDiffPlus_def]; rfl
/-- Layer-by-layer residual recurrence for `curveDeepResidualDiffPlus`. -/
theorem curveDeepResidualDiffPlus_succ_apply {L M : ℕ} {ε : ℝ} (hε : 0 < ε)
    {W : Fin (L + 1) → Fin M → ℝ} (hW : ∀ ℓ, W ℓ ∈ curveFeasibleSet M ε)
    (t : unitIntervalSet) :
    curveDeepResidualDiffPlus hε hW t =
      curveDeepResidualDiffPlus hε (fun ℓ : Fin L ↦ hW ℓ.castSucc) t +
        curveResidual (W (Fin.last L))
          ((curveDeepResidualDiffPlus hε (fun ℓ : Fin L ↦ hW ℓ.castSucc)).eval t) := by
  rw [← boundaryFixingUnitIntervalMulEquivCurveDiffPlus_deepResidual hε hW,
    ← boundaryFixingUnitIntervalMulEquivCurveDiffPlus_deepResidual hε
      (fun ℓ : Fin L ↦ hW ℓ.castSucc)]
  simp only [boundaryFixingUnitIntervalMulEquivCurveDiffPlus_apply,
    boundaryFixingUnitIntervalMulEquivCurveDiffPlus_eval]
  exact curveDeepResidualDiffeo_succ_apply hε hW t

/-- Deep $L$-layer projected 1D Fourier residual network in `CurveDiffPlus` (`0 < ε ≤ 1`). -/
def curveDeepProjectedDiffPlus {L M : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (W : Fin L → Fin M → ℝ) : CurveDiffPlus :=
  (List.ofFn fun ℓ : Fin L ↦ curveProjectedLayerDiffPlus hε hε1 (W ℓ)).reverse.prod
theorem curveDeepProjectedDiffPlus_def {L M : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (W : Fin L → Fin M → ℝ) :
    curveDeepProjectedDiffPlus hε hε1 W =
      (List.ofFn fun ℓ : Fin L ↦ curveProjectedLayerDiffPlus hε hε1 (W ℓ)).reverse.prod := by rfl
/-- `curveDeepProjectedDiffPlus` agrees with `curveDeepResidualDiffPlus` on projected weights. -/
theorem curveDeepProjectedDiffPlus_eq_deepResidual {L M : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (W : Fin L → Fin M → ℝ) :
    curveDeepProjectedDiffPlus hε hε1 W =
      curveDeepResidualDiffPlus hε (fun ℓ ↦ curveProject_mem_feasibleSet hε1 (W ℓ)) := by
  rw [curveDeepProjectedDiffPlus_def, curveDeepResidualDiffPlus_def]
  rfl
@[simp, grind =] theorem curveDeepProjectedDiffPlus_zero {M : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (W : Fin 0 → Fin M → ℝ) : curveDeepProjectedDiffPlus hε hε1 W = 1 := by
  rw [curveDeepProjectedDiffPlus_def]; rfl
/-- Layer-by-layer residual recurrence for `curveDeepProjectedDiffPlus`. -/
theorem curveDeepProjectedDiffPlus_succ_apply {L M : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (W : Fin (L + 1) → Fin M → ℝ) (t : unitIntervalSet) :
    curveDeepProjectedDiffPlus hε hε1 W t =
      curveDeepProjectedDiffPlus hε hε1 (fun ℓ : Fin L ↦ W ℓ.castSucc) t +
        curveResidual (curveProject M ε (W (Fin.last L)))
          ((curveDeepProjectedDiffPlus hε hε1 (fun ℓ : Fin L ↦ W ℓ.castSucc)).eval t) := by
  rw [curveDeepProjectedDiffPlus_eq_deepResidual, curveDeepProjectedDiffPlus_eq_deepResidual]
  exact curveDeepResidualDiffPlus_succ_apply hε (fun ℓ ↦ curveProject_mem_feasibleSet hε1 (W ℓ)) t

/-- Invariance of the `L²` SRVT distance under `curveDeepProjectedDiffPlus` (`0 < ε ≤ 1`). -/
theorem curveL2Dist_srvt_reparam_deepProjected {d L M : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (W : Fin L → Fin M → ℝ) (c₁ c₂ : CurveImmersion d) :
    curveL2Dist (srvt (c₁.reparam (curveDeepProjectedDiffPlus hε hε1 W)))
        (srvt (c₂.reparam (curveDeepProjectedDiffPlus hε hε1 W))) =
      curveL2Dist (srvt c₁) (srvt c₂) :=
  curveL2Dist_srvt_reparam c₁ c₂ (curveDeepProjectedDiffPlus hε hε1 W)

/-- Invariance of the `L²` curve $Q$-transform distance under `curveDeepProjectedDiffPlus`
(`0 < ε ≤ 1`). -/
theorem curveL2Dist_curveQTransform_reparam_deepProjected {d L M : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (W : Fin L → Fin M → ℝ) (c₁ c₂ : CurveImmersion d) :
    curveL2Dist (curveQTransform (c₁.reparam (curveDeepProjectedDiffPlus hε hε1 W)))
        (curveQTransform (c₂.reparam (curveDeepProjectedDiffPlus hε hε1 W))) =
      curveL2Dist (curveQTransform c₁) (curveQTransform c₂) :=
  curveL2Dist_curveQTransform_reparam c₁ c₂ (curveDeepProjectedDiffPlus hε hε1 W)
end CurveResidualLayers

section UnitDiskWitness

/-- The closed unit disk $\overline{B}_1(0) \subseteq \mathbb{R}^2$. -/
def unitDisk : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
theorem unitDisk_def :
    unitDisk = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by rfl

/-- Counterclockwise $90^\circ$ rotation `(x, y) ↦ (-y, x)` on `EuclideanSpace ℝ (Fin 2)`. -/
def rot90 : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := WithLp.toLp 2 ![-p 1, p 0]
  invFun p := WithLp.toLp 2 ![p 1, -p 0]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  map_add' p q := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c p := by ext i; fin_cases i <;> simp
  norm_map' p := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; simp [Fin.sum_univ_two, add_comm]
theorem rot90_def (p : EuclideanSpace ℝ (Fin 2)) :
    rot90 p = WithLp.toLp 2 ![-p 1, p 0] := by rfl
@[simp, grind =] theorem rot90_apply (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    rot90 p i = ![-p 1, p 0] i := by rw [rot90_def]

/-- Smooth interior swirl vector field $f(p) = \frac{1}{4}(1 - \|p\|^2)\,\mathrm{rot}_{90}(p)$. -/
def diskSwirlField (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ((1 / 4 : ℝ) * (1 - ‖p‖ ^ 2)) • rot90 p
theorem diskSwirlField_def (p : EuclideanSpace ℝ (Fin 2)) :
    diskSwirlField p = ((1 / 4 : ℝ) * (1 - ‖p‖ ^ 2)) • rot90 p := by rfl

/-- Compactness of `unitDisk`. -/
theorem isCompact_unitDisk : IsCompact unitDisk := isCompact_closedBall _ 1
/-- Convexity of `unitDisk`. -/
theorem convex_unitDisk : Convex ℝ unitDisk := convex_closedBall _ 1
/-- `unitDisk` is nonempty and equals the closure of its interior. -/
theorem denseInterior_unitDisk :
    unitDisk.Nonempty ∧ closure (interior unitDisk) = unitDisk :=
  (denseInterior_iff_interior_nonempty isCompact_unitDisk convex_unitDisk).mpr
    ⟨0, mem_interior.mpr ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Metric.ball_subset_closedBall, Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩⟩

/-- Every point on `frontier unitDisk` has Euclidean norm `1`. -/
theorem norm_eq_one_of_mem_frontier_unitDisk {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ frontier unitDisk) : ‖p‖ = 1 := by
  have hcl : p ∈ unitDisk := by
    have h := hp.1
    change p ∈ closure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) at h
    rwa [Metric.isClosed_closedBall.closure_eq] at h
  have hle : ‖p‖ ≤ 1 := by simpa [unitDisk_def, Metric.mem_closedBall, dist_zero_right] using hcl
  have hnot_lt : ¬ ‖p‖ < 1 := fun hlt ↦ hp.2 <| mem_interior.mpr
    ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.ball_subset_closedBall,
      Metric.isOpen_ball, by simpa [Metric.mem_ball, dist_zero_right] using hlt⟩
  exact le_antisymm hle (not_lt.mp hnot_lt)

/-- Smoothness (`C^∞`) of `diskSwirlField` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_diskSwirlField : ContDiff ℝ (((⊤ : ℕ∞) : ℕ∞ω)) diskSwirlField := by
  have hEq : diskSwirlField = fun p : EuclideanSpace ℝ (Fin 2) ↦
      ((1 / 4 : ℝ) * (1 - inner ℝ p p)) • rot90.toContinuousLinearMap p := by
    ext p i; simp [diskSwirlField_def]
  rw [hEq]
  exact (contDiff_const.mul (contDiff_const.sub (contDiff_id.inner ℝ contDiff_id))).smul
    rot90.toContinuousLinearMap.contDiff

private lemma norm_fderiv_diskSwirlField_le {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ unitDisk) :
    ‖fderiv ℝ diskSwirlField p‖ ≤ 1 / 2 := by
  have hp_le : ‖p‖ ≤ 1 := by simpa [unitDisk_def, Metric.mem_closedBall, dist_zero_right] using hp
  have hnormsq := (hasStrictFDerivAt_norm_sq p).hasFDerivAt
  have hscalar : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ (1 / 4 : ℝ) * (1 - ‖q‖ ^ 2))
      ((1 / 4 : ℝ) • (-((2 : ℕ) • innerSL ℝ p))) p := by
    convert ((hasFDerivAt_const (1 : ℝ) p).sub hnormsq).const_mul (1 / 4 : ℝ) using 1
    ext v; simp
  have hfull : HasFDerivAt diskSwirlField
      (((1 / 4 : ℝ) * (1 - ‖p‖ ^ 2)) • rot90.toContinuousLinearMap +
        ((1 / 4 : ℝ) • (-((2 : ℕ) • innerSL ℝ p))).smulRight (rot90 p)) p :=
    hscalar.smul rot90.toContinuousLinearMap.hasFDerivAt
  rw [hfull.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
  have h1 : 0 ≤ 1 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
  have hcs : |inner ℝ p v| ≤ ‖p‖ * ‖v‖ := abs_real_inner_le_norm p v
  have happly :
      (((1 / 4 : ℝ) * (1 - ‖p‖ ^ 2)) • rot90.toContinuousLinearMap +
        ((1 / 4 : ℝ) • (-((2 : ℕ) • innerSL ℝ p))).smulRight (rot90 p)) v =
      ((1 / 4 : ℝ) * (1 - ‖p‖ ^ 2)) • rot90 v +
        (-((1 / 2 : ℝ) * inner ℝ p v)) • rot90 p := by
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    change ((1 / 4 : ℝ) * (1 - ‖p‖ ^ 2)) • rot90 v +
        ((1 / 4 : ℝ) * (-((2 : ℕ) • inner ℝ p v))) • rot90 p = _
    congr 2; norm_num; ring
  rw [happly]
  calc
    ‖((1 / 4 : ℝ) * (1 - ‖p‖ ^ 2)) • rot90 v + (-((1 / 2 : ℝ) * inner ℝ p v)) • rot90 p‖
        ≤ ‖((1 / 4 : ℝ) * (1 - ‖p‖ ^ 2)) • rot90 v‖ +
          ‖(-((1 / 2 : ℝ) * inner ℝ p v)) • rot90 p‖ := norm_add_le _ _
    _ = (1 / 4 : ℝ) * (1 - ‖p‖ ^ 2) * ‖v‖ + (1 / 2 : ℝ) * |inner ℝ p v| * ‖p‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, rot90.norm_map,
            rot90.norm_map, abs_neg, abs_mul, abs_mul,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
            abs_of_nonneg h1, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    _ ≤ (1 / 4 : ℝ) * (1 - ‖p‖ ^ 2) * ‖v‖ + (1 / 2 : ℝ) * (‖p‖ * ‖v‖) * ‖p‖ := by gcongr
    _ = (1 / 4 : ℝ) * (1 + ‖p‖ ^ 2) * ‖v‖ := by ring
    _ ≤ (1 / 2 : ℝ) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg p]) (norm_nonneg v)

/-- `diskSwirlField` restricted to `unitDisk` in $C^\infty_\partial(\overline{B}_1(0), \R^2)$. -/
def diskSwirlMap :
    CompactContDiffMap.boundaryVanishingSubmodule (⊤ : ℕ∞) unitDisk
      (EuclideanSpace ℝ (Fin 2)) :=
  ⟨CompactContDiffMap.ofContDiff diskSwirlField contDiff_diskSwirlField, fun x hx ↦ by
    change diskSwirlField x.1 = 0
    simp [diskSwirlField_def, norm_eq_one_of_mem_frontier_unitDisk hx]⟩
theorem diskSwirlMap_def :
    diskSwirlMap = ⟨CompactContDiffMap.ofContDiff diskSwirlField contDiff_diskSwirlField,
      fun x hx ↦ by
        change diskSwirlField x.1 = 0
        simp [diskSwirlField_def, norm_eq_one_of_mem_frontier_unitDisk hx]⟩ := by rfl
@[simp, grind =] theorem diskSwirlMap_apply (p : unitDisk) :
    (diskSwirlMap : CompactSmoothMap unitDisk (EuclideanSpace ℝ (Fin 2))) p =
      diskSwirlField p.1 := by
  rw [diskSwirlMap_def]; rfl

/-- `diskSwirlMap` belongs to `boundaryUnitLip unitDisk` (`derivNorm 1 ≤ 1/2 < 1`). -/
theorem diskSwirlMap_mem_boundaryUnitLip : diskSwirlMap ∈ boundaryUnitLip unitDisk := by
  have hΩu := uniqueDiffOn_of_denseInterior isCompact_unitDisk convex_unitDisk
    denseInterior_unitDisk.1 denseInterior_unitDisk.2
  have hle : CompactContDiffMap.derivNorm 1 diskSwirlMap.1 ≤ 1 / 2 := by
    refine CompactContDiffMap.derivNorm_le_of_forall_le diskSwirlMap.1 (by norm_num) fun p hp ↦ ?_
    have hdiff := (contDiff_diskSwirlField.differentiable (by simp)) p
    rw [norm_iteratedFDerivWithin_one _ (hΩu p hp),
      CompactContDiffMap.fderivWithin_extend_eq_of_eqOn (g := diskSwirlField) diskSwirlMap.1
        (fun _ ↦ rfl) hp,
      hdiff.hasFDerivAt.hasFDerivWithinAt.fderivWithin (hΩu p hp)]
    exact norm_fderiv_diskSwirlField_le hp
  rw [mem_boundaryUnitLipCm_iff]; linarith

/-- `diskSwirlMap` is nonzero on `unitDisk`. -/
theorem diskSwirlMap_ne_zero : diskSwirlMap ≠ 0 := by
  intro h0
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 0]
  have hp₀_norm : ‖p₀‖ = 1 / 2 := by rw [EuclideanSpace.norm_eq]; simp [p₀, Fin.sum_univ_two]
  have hp₀_mem : p₀ ∈ unitDisk := by
    rw [unitDisk_def, Metric.mem_closedBall, dist_zero_right, hp₀_norm]; norm_num
  have hval := congrArg (fun f : CompactContDiffMap.boundaryVanishingSubmodule (⊤ : ℕ∞)
    unitDisk (EuclideanSpace ℝ (Fin 2)) ↦ f.1 ⟨p₀, hp₀_mem⟩ 1) h0
  change (diskSwirlField p₀) 1 = 0 at hval
  rw [diskSwirlField_def, PiLp.smul_apply, smul_eq_mul, hp₀_norm] at hval
  change (1 / 4 : ℝ) * (1 - (1 / 2) ^ 2) * (1 / 2) = 0 at hval; norm_num at hval

/-- Nontrivial smooth boundary-fixing swirl diffeomorphism `p ↦ p + diskSwirlField p` of
`unitDisk`. -/
def diskSwirlDiffeo : CompactBoundaryFixingDiff (⊤ : ℕ∞) unitDisk :=
  boundaryUnitLipInvChart isCompact_unitDisk convex_unitDisk denseInterior_unitDisk.1
    denseInterior_unitDisk.2 ⟨diskSwirlMap, diskSwirlMap_mem_boundaryUnitLip⟩
theorem diskSwirlDiffeo_def :
    diskSwirlDiffeo =
      boundaryUnitLipInvChart isCompact_unitDisk convex_unitDisk denseInterior_unitDisk.1
        denseInterior_unitDisk.2 ⟨diskSwirlMap, diskSwirlMap_mem_boundaryUnitLip⟩ := by rfl
@[simp, grind =] theorem diskSwirlDiffeo_apply (p : unitDisk) :
    (diskSwirlDiffeo.1 p : EuclideanSpace ℝ (Fin 2)) = p.1 + diskSwirlField p.1 :=
  (boundaryUnitLipInvChartCm_apply isCompact_unitDisk convex_unitDisk denseInterior_unitDisk.1
    denseInterior_unitDisk.2 le_top ⟨diskSwirlMap, diskSwirlMap_mem_boundaryUnitLip⟩ p).trans
    (by rw [diskSwirlMap_apply])

/-- `diskSwirlDiffeo` is distinct from the identity diffeomorphism `1`. -/
theorem diskSwirlDiffeo_ne_one : diskSwirlDiffeo ≠ 1 := fun h1 ↦ by
  have h := congrArg (boundaryGlobalChart unitDisk) h1
  change boundaryGlobalChartCm (⊤ : ℕ∞) unitDisk diskSwirlDiffeo =
    boundaryGlobalChartCm (⊤ : ℕ∞) unitDisk 1 at h
  rw [boundaryGlobalChartCm_one] at h
  exact diskSwirlMap_ne_zero <| (boundaryGlobalChartCm_invChart isCompact_unitDisk convex_unitDisk
    denseInterior_unitDisk.1 denseInterior_unitDisk.2 le_top
    ⟨diskSwirlMap, diskSwirlMap_mem_boundaryUnitLip⟩).symm.trans h

/-- Existence of a non-identity diffeomorphism in `κ⁻¹(𝒰₁(unitDisk))` on the closed 2D unit disk. -/
theorem exists_nontrivial_boundaryFixingDiff_unitDisk :
    ∃ φ : CompactBoundaryFixingDiff (⊤ : ℕ∞) unitDisk,
      φ ≠ 1 ∧ boundaryGlobalChart unitDisk φ ∈ boundaryUnitLip unitDisk :=
  ⟨diskSwirlDiffeo, diskSwirlDiffeo_ne_one, by
    rw [show boundaryGlobalChart unitDisk diskSwirlDiffeo = diskSwirlMap from
      boundaryGlobalChartCm_invChart isCompact_unitDisk convex_unitDisk
        denseInterior_unitDisk.1 denseInterior_unitDisk.2 le_top
        ⟨diskSwirlMap, diskSwirlMap_mem_boundaryUnitLip⟩]
    exact diskSwirlMap_mem_boundaryUnitLip⟩
end UnitDiskWitness
end Papers.arxiv_2207_11141
