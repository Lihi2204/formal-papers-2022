module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Akshay Kumar and Varun Jindal, "The finest locally convex topology of an extended locally convex
space", arXiv:2208.00389 (v1), https://arxiv.org/abs/2208.00389. Original paper copyright (c) 2022
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Projection
public import Papers.arxiv_2208_00389.Basic

import Mathlib.Analysis.LocallyConvex.BalancedCoreHull
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Extended Locally Convex Spaces, Finite Subspaces, and Salas--Tapia-García Characterization

This module formalizes fundamental extended locally convex spaces (fundamental elcs), extended
locally convex spaces (elcs), extended seminormed spaces (esns), the finite subspace
$X_{\mathrm{fin}} = \bigcap \{Y : Y \text{ open subspace}\}$, the Salas--Tapia-García
three-way equivalence between elcs, esns, and topological additive groups admitting an absolutely
convex neighborhood base at $0$, and Proposition 3.1 generating any elcs topology by the
Minkowski functionals of an absolutely convex neighborhood base of $0$.

## Main declarations

- `IsExtendedSeminormedSpace`, `IsFundamentalExtendedLocallyConvex`, `IsExtendedLocallyConvex`,
  `ExtendedLocallyConvex.finiteSubspace`: core definitions of Section 2.
- `ExtendedSeminorm.isFundamentalExtendedLocallyConvex`: every single extended seminorm induces
  a fundamental elcs topology.
- `isExtendedLocallyConvex_tfae`, `isExtendedLocallyConvex_iff_exists_absConvex_nhds_basis`,
  `isExtendedLocallyConvex_iff_isExtendedSeminormedSpace`: Salas--Tapia-García Theorem 4.3 and
  Proposition 4.7.
- `exists_absConvex_nhds_basis_minkowski`: Proposition 3.1.
- `finiteSubspace_eq_iInf_of_eq_iInf`, `mem_finiteSubspace_iff_forall_continuous_extendedSeminorm`,
  `locallyConvexSpace_finiteSubspace`, `ExtendedNorm.finiteSubspace_eq`,
  `ExtendedNorm.isExtendedLocallyConvex`, `isExtendedLocallyConvex_of_locallyConvexSpace`:
  properties of $X_{\mathrm{fin}}$ and canonical examples of elcs.

## Source correspondence

`reference_file.tex` (`arXiv:2208.00389v1`):
- Section 2 (Definitions 2.2, 2.3, finite subspace $X_{\mathrm{fin}}$, and facts (1)--(3) from
  Salas--Tapia-García): `IsExtendedSeminormedSpace`, `IsFundamentalExtendedLocallyConvex`,
  `IsExtendedLocallyConvex`, `ExtendedLocallyConvex.finiteSubspace`,
  `isExtendedLocallyConvex_tfae`, `finiteSubspace_eq_iInf_of_eq_iInf`,
  `locallyConvexSpace_finiteSubspace`.
- Section 3, Proposition 3.1: `exists_absConvex_nhds_basis_minkowski`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped ComplexOrder ENNReal Pointwise

namespace Papers.arxiv_2208_00389

/-! ### Definitions of esns, fundamental elcs, elcs, and the finite subspace -/

section Definitions

variable (𝕜 : Type*) (X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]

/-- A topological vector space candidate `(X, τ)` is an extended seminormed space (esns) if its
topology is induced by a family of extended seminorms `S : Set (ExtendedSeminorm 𝕜 X)`. -/
def IsExtendedSeminormedSpace [t : TopologicalSpace X] : Prop :=
  ∃ S : Set (ExtendedSeminorm 𝕜 X), t = ⨅ p ∈ S, p.topology

theorem isExtendedSeminormedSpace_def [t : TopologicalSpace X] :
    IsExtendedSeminormedSpace 𝕜 X = ∃ S : Set (ExtendedSeminorm 𝕜 X), t = ⨅ p ∈ S, p.topology :=
  rfl

/-- The finite subspace `X_{fin}` of an elcs `(X, τ)` is the intersection of all open
`𝕜`-subspaces of `X`. -/
def ExtendedLocallyConvex.finiteSubspace [TopologicalSpace X] : Submodule 𝕜 X :=
  sInf {Y : Submodule 𝕜 X | IsOpen (Y : Set X)}

theorem ExtendedLocallyConvex.finiteSubspace_def [TopologicalSpace X] :
    ExtendedLocallyConvex.finiteSubspace 𝕜 X = sInf {Y : Submodule 𝕜 X | IsOpen (Y : Set X)} :=
  rfl

@[simp]
theorem ExtendedLocallyConvex.mem_finiteSubspace [TopologicalSpace X] {x : X} :
    x ∈ ExtendedLocallyConvex.finiteSubspace 𝕜 X ↔
      ∀ Y : Submodule 𝕜 X, IsOpen (Y : Set X) → x ∈ Y := by
  simp [ExtendedLocallyConvex.finiteSubspace, Submodule.mem_sInf]

variable [Module ℝ X] [IsScalarTower ℝ 𝕜 X]

/-- A vector space `X` with topology `τ` is a fundamental extended locally convex space if
`(X, τ)` is a topological additive group admitting a topological direct-sum decomposition
`X = M ⊕ N` where `M` is a locally convex TVS over `𝕜` and `N` is discrete. -/
def IsFundamentalExtendedLocallyConvex [TopologicalSpace X] : Prop :=
  IsTopologicalAddGroup X ∧
    ∃ (M N : Submodule 𝕜 X), IsCompl M N ∧
      (∃ h : (M × N) ≃ₜ X, ∀ p : M × N, h p = (p.1 : X) + (p.2 : X)) ∧
      ContinuousSMul 𝕜 M ∧ LocallyConvexSpace ℝ M ∧ DiscreteTopology N

theorem isFundamentalExtendedLocallyConvex_def [TopologicalSpace X] :
    IsFundamentalExtendedLocallyConvex 𝕜 X =
      (IsTopologicalAddGroup X ∧
        ∃ (M N : Submodule 𝕜 X), IsCompl M N ∧
          (∃ h : (M × N) ≃ₜ X, ∀ p : M × N, h p = (p.1 : X) + (p.2 : X)) ∧
          ContinuousSMul 𝕜 M ∧ LocallyConvexSpace ℝ M ∧ DiscreteTopology N) :=
  rfl

/-- A vector space `X` with topology `τ` is an extended locally convex space (elcs) if it is a
topological additive group whose topology is the supremum (in the open-set order, i.e. `sInf` in
Mathlib's `TopologicalSpace` lattice) of a family of fundamental elcs topologies on `X`. -/
def IsExtendedLocallyConvex [t : TopologicalSpace X] : Prop :=
  IsTopologicalAddGroup X ∧
    ∃ T : Set (TopologicalSpace X),
      (∀ τ ∈ T, @IsFundamentalExtendedLocallyConvex 𝕜 X _ _ _ _ _ τ) ∧ t = sInf T

theorem isExtendedLocallyConvex_def [t : TopologicalSpace X] :
    IsExtendedLocallyConvex 𝕜 X =
      (IsTopologicalAddGroup X ∧
        ∃ T : Set (TopologicalSpace X),
          (∀ τ ∈ T, @IsFundamentalExtendedLocallyConvex 𝕜 X _ _ _ _ _ τ) ∧ t = sInf T) :=
  rfl

end Definitions

/-! ### Characterization and Proposition 3.1 -/

section Characterization

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]

/-- The infimum of topologies induced by a set `S` of extended seminorms is a group topology. -/
theorem isTopologicalAddGroup_iInf_extendedSeminorm (S : Set (ExtendedSeminorm 𝕜 X)) :
    @IsTopologicalAddGroup X (⨅ p ∈ S, p.topology) _ := by
  have heq : (⨅ p ∈ S, p.topology) = sInf ((fun p : ExtendedSeminorm 𝕜 X ↦ p.topology) '' S) := by
    simp [sInf_image]
  rw [heq]
  refine isTopologicalAddGroup_sInf ?_
  rintro τ ⟨p, _, rfl⟩
  exact p.isTopologicalAddGroup

/-- Two group topologies satisfy `τ₁ ≤ τ₂` (meaning `τ₁` is finer) iff `𝓝[τ₁] 0 ≤ 𝓝[τ₂] 0`. -/
theorem topologicalSpace_le_of_nhds_zero {τ₁ τ₂ : TopologicalSpace X}
    (h1 : @IsTopologicalAddGroup X τ₁ _) (h2 : @IsTopologicalAddGroup X τ₂ _)
    (h0 : @nhds X τ₁ 0 ≤ @nhds X τ₂ 0) : τ₁ ≤ τ₂ := by
  rw [← @continuous_id_iff_le X τ₁ τ₂, @continuous_iff_continuousAt X X τ₁ τ₂]
  intro x
  change Tendsto id (@nhds X τ₁ x) (@nhds X τ₂ x)
  have hmap1 : @nhds X τ₁ x = Filter.map (fun y ↦ x + y) (@nhds X τ₁ 0) := by
    let _ : TopologicalSpace X := τ₁
    have _ : IsTopologicalAddGroup X := h1
    simp
  have hmap2 : @nhds X τ₂ x = Filter.map (fun y ↦ x + y) (@nhds X τ₂ 0) := by
    let _ : TopologicalSpace X := τ₂
    have _ : IsTopologicalAddGroup X := h2
    simp
  rw [hmap1, hmap2]
  exact Filter.map_mono h0

variable [Module ℝ X] [IsScalarTower ℝ 𝕜 X]

/-- For a single extended seminorm `p`, `(X, p.topology)` is a fundamental elcs with
`M = p.finiteSubmodule` and any algebraic complement `N`. -/
theorem ExtendedSeminorm.isFundamentalExtendedLocallyConvex (p : ExtendedSeminorm 𝕜 X) :
    @IsFundamentalExtendedLocallyConvex 𝕜 X _ _ _ _ _ p.topology := by
  let _ : TopologicalSpace X := p.topology
  have hadd : IsTopologicalAddGroup X := p.isTopologicalAddGroup
  refine ⟨hadd, ?_⟩
  obtain ⟨N, hMN⟩ := Submodule.exists_isCompl p.finiteSubmodule
  let e := Submodule.prodEquivOfIsCompl p.finiteSubmodule N hMN
  have hM_open : IsOpen (p.finiteSubmodule : Set X) := p.isOpen_finiteSubmodule
  have hN_disc : DiscreteTopology N := by
    rw [discreteTopology_iff_isOpen_singleton_zero]
    have hpre : (Subtype.val : N → X) ⁻¹' (p.finiteSubmodule : Set X) = {(0 : N)} := by
      ext ⟨n, hn⟩
      simp only [mem_preimage, SetLike.mem_coe, mem_singleton_iff, Subtype.ext_iff,
        ZeroMemClass.coe_zero]
      constructor
      · intro hM
        have hmem : n ∈ p.finiteSubmodule ⊓ N := ⟨hM, hn⟩
        rw [hMN.inf_eq_bot] at hmem
        exact hmem
      · intro hn0
        rw [hn0]
        exact p.finiteSubmodule.zero_mem
    rw [← hpre]
    exact hM_open.preimage continuous_subtype_val
  have he_cont : Continuous e := by
    change Continuous (fun q : p.finiteSubmodule × N ↦ (q.1 : X) + (q.2 : X))
    exact (continuous_subtype_val.comp continuous_fst).add
      (continuous_subtype_val.comp continuous_snd)
  have he_symm_eq : ∀ (x y : X) (hyM : y - x ∈ p.finiteSubmodule),
      e.symm y = (⟨(e.symm x).1.1 + (y - x),
        p.finiteSubmodule.add_mem (e.symm x).1.2 hyM⟩, (e.symm x).2) := by
    intro x y hyM
    apply e.injective
    rw [e.apply_symm_apply]
    have hx_eq : (e.symm x).1.1 + (e.symm x).2.1 = x := by
      simpa [e] using e.apply_symm_apply x
    change y = ((e.symm x).1.1 + (y - x)) + (e.symm x).2.1
    calc y = x + (y - x) := (add_sub_cancel x y).symm
      _ = ((e.symm x).1.1 + (e.symm x).2.1) + (y - x) := by rw [hx_eq]
      _ = ((e.symm x).1.1 + (y - x)) + (e.symm x).2.1 := by abel
  have he_symm_cont : Continuous e.symm := by
    rw [continuous_iff_continuousAt]
    intro x
    have hopen_x : IsOpen ((fun y ↦ y - x) ⁻¹' (p.finiteSubmodule : Set X)) :=
      hM_open.preimage (continuous_id.sub continuous_const)
    have hcont1 : ContinuousAt (fun y : X ↦ (e.symm y).1) x := by
      rw [ContinuousAt, nhds_induced, tendsto_comap_iff]
      have hev : ∀ᶠ y in 𝓝 x, ((e.symm y).1 : X) = ((e.symm x).1 : X) + (y - x) := by
        filter_upwards [hopen_x.mem_nhds (by simp)] with y hy
        exact congrArg (fun z : p.finiteSubmodule × N ↦ (z.1 : X)) (he_symm_eq x y hy)
      have hc : Continuous (fun y : X ↦ ((e.symm x).1 : X) + (y - x)) :=
        continuous_const.add (continuous_id.sub continuous_const)
      have htend : Tendsto (fun y : X ↦ ((e.symm x).1 : X) + (y - x)) (𝓝 x)
          (𝓝 ((e.symm x).1 : X)) := by
        simpa [sub_self] using (hc.continuousAt (x := x)).tendsto
      exact htend.congr' (hev.mono fun y hy ↦ hy.symm)
    have hcont2 : ContinuousAt (fun y : X ↦ (e.symm y).2) x := by
      have hev : ∀ᶠ y in 𝓝 x, (e.symm y).2 = (e.symm x).2 := by
        filter_upwards [hopen_x.mem_nhds (by simp)] with y hy
        rw [he_symm_eq x y hy]
      exact tendsto_const_nhds.congr' (hev.mono fun y hy ↦ hy.symm)
    exact hcont1.prodMk hcont2
  have hws := p.withSeminorms_toSeminormOnFinite
  exact ⟨p.finiteSubmodule, N, hMN, ⟨⟨e.toEquiv, he_cont, he_symm_cont⟩, fun _ ↦ rfl⟩,
    hws.continuousSMul, hws.toLocallyConvexSpace, hN_disc⟩

/-- Every fundamental elcs has a neighborhood base at `0` consisting of absolutely convex sets. -/
theorem IsFundamentalExtendedLocallyConvex.hasBasis_absConvex [TopologicalSpace X]
    (hf : IsFundamentalExtendedLocallyConvex 𝕜 X) :
    (𝓝 (0 : X)).HasBasis (fun U : Set X ↦ U ∈ 𝓝 (0 : X) ∧ Balanced 𝕜 U ∧ Convex ℝ U) id := by
  rcases hf with ⟨_, M, N, _, ⟨h, hh⟩, hsmulM, hlcM, hdiscN⟩
  have h0_eq : h (0, 0) = (0 : X) := by rw [hh]; simp
  refine ⟨fun V ↦ ⟨fun hV ↦ ?_, fun ⟨U, ⟨hU, _, _⟩, hUV⟩ ↦ Filter.mem_of_superset hU hUV⟩⟩
  have hpre : h ⁻¹' V ∈ 𝓝 ((0, 0) : M × N) := by
    have hcont := h.continuous.continuousAt (x := ((0, 0) : M × N))
    exact hcont.preimage_mem_nhds (h0_eq.symm ▸ hV)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
  rcases hpre with ⟨A, hA, B, hB, hAB⟩
  have _ : ContinuousSMul 𝕜 M := hsmulM
  have _ : LocallyConvexSpace ℝ M := hlcM
  have _ : ContinuousSMul ℝ M := IsScalarTower.continuousSMul 𝕜
  have _ : LocallyConvexSpace 𝕜 M := by
    rw [locallyConvexSpace_iff_exists_convex_subset]
    intro x U hU
    obtain ⟨S, hS, hSc, hSU⟩ := (locallyConvexSpace_iff_exists_convex_subset ℝ M).mp hlcM x U hU
    exact ⟨S, hS, convex_RCLike_iff_convex_real.mpr hSc, hSU⟩
  obtain ⟨W, ⟨hW_nhds, hW_abs⟩, hWA⟩ := (nhds_hasBasis_absConvex 𝕜 M).mem_iff.mp hA
  let U : Set X := Subtype.val '' W
  refine ⟨U, ⟨?_, ?_, ?_⟩, ?_⟩
  · have hprod_mem : W ×ˢ ({(0 : N)} : Set N) ∈ 𝓝 ((0, 0) : M × N) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod hW_nhds ((isOpen_discrete _).mem_nhds rfl)
    have himg : h '' (W ×ˢ ({(0 : N)} : Set N)) ∈ 𝓝 (0 : X) := by
      rw [← h0_eq]
      exact h.isOpenMap.image_mem_nhds hprod_mem
    have heq : h '' (W ×ˢ ({(0 : N)} : Set N)) = U := by
      ext x
      constructor
      · rintro ⟨⟨m, n⟩, ⟨hm, rfl⟩, rfl⟩
        exact ⟨m, hm, by rw [hh]; simp⟩
      · rintro ⟨m, hm, rfl⟩
        exact ⟨(m, 0), ⟨hm, rfl⟩, by rw [hh]; simp⟩
    rwa [heq] at himg
  · intro a ha y hy
    rcases hy with ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    exact ⟨a • m, hW_abs.1 a ha (smul_mem_smul_set hm), rfl⟩
  · intro x hx y hy a b ha hb hab
    rcases hx with ⟨m₁, hm₁, rfl⟩
    rcases hy with ⟨m₂, hm₂, rfl⟩
    have hconvR : Convex ℝ W := convex_RCLike_iff_convex_real.mp hW_abs.2
    exact ⟨a • m₁ + b • m₂, hconvR hm₁ hm₂ ha hb hab, rfl⟩
  · rintro _ ⟨m, hm, rfl⟩
    have h0B : (0 : N) ∈ B := mem_of_mem_nhds hB
    have hmem : (m, (0 : N)) ∈ h ⁻¹' V := hAB ⟨hWA hm, h0B⟩
    simpa [hh] using hmem

/-- Every elcs has a neighborhood base at `0` consisting of absolutely convex sets. -/
theorem IsExtendedLocallyConvex.hasBasis_absConvex [t : TopologicalSpace X]
    (he : IsExtendedLocallyConvex 𝕜 X) :
    (𝓝 (0 : X)).HasBasis (fun U : Set X ↦ U ∈ 𝓝 (0 : X) ∧ Balanced 𝕜 U ∧ Convex ℝ U) id := by
  rcases he with ⟨_, T, hT, ht⟩
  refine ⟨fun V ↦ ⟨fun hV ↦ ?_, fun ⟨U, ⟨hU, _, _⟩, hUV⟩ ↦ Filter.mem_of_superset hU hUV⟩⟩
  have hV' : V ∈ ⨅ τ : T, @nhds X τ.1 0 := by
    rwa [ht, nhds_sInf, iInf_subtype'] at hV
  rw [Filter.mem_iInf] at hV'
  rcases hV' with ⟨I, hIfin, W, hW, hWV⟩
  have hchoice : ∀ τ : I, ∃ U : Set X,
      U ∈ @nhds X τ.1.1 0 ∧ Balanced 𝕜 U ∧ Convex ℝ U ∧ U ⊆ W τ := by
    intro τ
    have hτ : @IsFundamentalExtendedLocallyConvex 𝕜 X _ _ _ _ _ τ.1.1 := hT τ.1.1 τ.1.2
    obtain ⟨U, ⟨hU1, hU2, hU3⟩, hUW⟩ :=
      (@IsFundamentalExtendedLocallyConvex.hasBasis_absConvex 𝕜 X _ _ _ _ _ τ.1.1 hτ).mem_iff.mp
        (hW τ)
    exact ⟨U, hU1, hU2, hU3, hUW⟩
  choose U hU_nhds hU_bal hU_conv hUW using hchoice
  refine ⟨⋂ τ : I, U τ, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [ht, nhds_sInf, iInf_subtype']
    exact Filter.mem_iInf.mpr ⟨I, hIfin, U, hU_nhds, rfl⟩
  · exact balanced_iInter hU_bal
  · exact convex_iInter hU_conv
  · rw [hWV]
    exact iInter_mono hUW

/-- Three-way characterization of extended locally convex spaces: for a topological additive group
`(X, τ)` over `𝕜 ∈ {ℝ, ℂ}`, being an elcs, being an extended seminormed space, and having an
absolutely convex neighborhood base of `0` are equivalent. -/
theorem isExtendedLocallyConvex_tfae [t : TopologicalSpace X] [IsTopologicalAddGroup X] :
    List.TFAE [
      IsExtendedLocallyConvex 𝕜 X,
      IsExtendedSeminormedSpace 𝕜 X,
      (𝓝 (0 : X)).HasBasis (fun U : Set X ↦ U ∈ 𝓝 (0 : X) ∧ Balanced 𝕜 U ∧ Convex ℝ U) id
    ] := by
  tfae_have 1 → 3 := fun h ↦ h.hasBasis_absConvex
  tfae_have 3 → 2 := by
    intro hbasis
    let S : Set (ExtendedSeminorm 𝕜 X) :=
      {p : ExtendedSeminorm 𝕜 X | ∃ (U : Set X) (h0 : (0 : X) ∈ U)
        (hbal : Balanced 𝕜 U) (hconv : Convex ℝ U),
        U ∈ 𝓝 (0 : X) ∧ p = minkowskiExtendedSeminorm h0 hbal hconv}
    refine ⟨S, ?_⟩
    apply le_antisymm
    · refine le_iInf₂ fun p hp ↦ ?_
      rcases hp with ⟨U, h0, hbal, hconv, hU, rfl⟩
      rw [← (minkowskiExtendedSeminorm h0 hbal hconv).continuous_iff_le_topology inferInstance]
      exact (continuous_minkowskiExtendedSeminorm_iff h0 hbal hconv).mpr hU
    · refine topologicalSpace_le_of_nhds_zero (isTopologicalAddGroup_iInf_extendedSeminorm S)
        inferInstance fun V hV ↦ ?_
      obtain ⟨U, ⟨hU_nhds, hU_bal, hU_conv⟩, hUV⟩ := hbasis.mem_iff.mp hV
      have h0 : (0 : X) ∈ U := mem_of_mem_nhds hU_nhds
      let p := minkowskiExtendedSeminorm h0 hU_bal hU_conv
      have hpS : p ∈ S := ⟨U, h0, hU_bal, hU_conv, hU_nhds, rfl⟩
      have hball_mem : p.ball 0 1 ∈ @nhds X (⨅ q ∈ S, q.topology) 0 := by
        have hle : (⨅ q ∈ S, q.topology) ≤ p.topology := iInf₂_le p hpS
        exact (nhds_mono hle) ((p.hasBasis_nhds_zero).mem_of_mem zero_lt_one)
      exact Filter.mem_of_superset hball_mem
        ((minkowskiExtendedSeminorm_ball_subset h0 hU_bal hU_conv).1.trans hUV)
  tfae_have 2 → 1 := by
    rintro ⟨S, ht⟩
    refine ⟨inferInstance, (fun p : ExtendedSeminorm 𝕜 X ↦ p.topology) '' S, ?_, ?_⟩
    · rintro τ ⟨p, _, rfl⟩
      exact p.isFundamentalExtendedLocallyConvex
    · rw [ht, sInf_image]
  tfae_finish

/-- Equivalence between `IsExtendedLocallyConvex` and having an absolutely convex neighborhood
base of `0`. -/
theorem isExtendedLocallyConvex_iff_exists_absConvex_nhds_basis [TopologicalSpace X]
    [IsTopologicalAddGroup X] :
    IsExtendedLocallyConvex 𝕜 X ↔
      (𝓝 (0 : X)).HasBasis (fun U : Set X ↦ U ∈ 𝓝 (0 : X) ∧ Balanced 𝕜 U ∧ Convex ℝ U) id :=
  (isExtendedLocallyConvex_tfae (𝕜 := 𝕜) (X := X)).out 1 3

/-- Equivalence between `IsExtendedLocallyConvex` and `IsExtendedSeminormedSpace`. -/
theorem isExtendedLocallyConvex_iff_isExtendedSeminormedSpace [TopologicalSpace X]
    [IsTopologicalAddGroup X] :
    IsExtendedLocallyConvex 𝕜 X ↔ IsExtendedSeminormedSpace 𝕜 X :=
  (isExtendedLocallyConvex_tfae (𝕜 := 𝕜) (X := X)).out 1 2

/-- For any elcs `(X, τ)`, there exists a neighborhood base `B` of `0` consisting of absolutely
convex sets such that the collection of Minkowski functionals `{ρ_V : V ∈ B}` generates `τ`. -/
theorem exists_absConvex_nhds_basis_minkowski [t : TopologicalSpace X]
    (he : IsExtendedLocallyConvex 𝕜 X) :
    ∃ (B : Set (Set X)) (hB : ∀ V ∈ B, V ∈ 𝓝 (0 : X) ∧ Balanced 𝕜 V ∧ Convex ℝ V),
      (𝓝 (0 : X)).HasBasis (· ∈ B) id ∧
      t = ⨅ (V : B),
        (minkowskiExtendedSeminorm
          (mem_of_mem_nhds (hB V.1 V.2).1) (hB V.1 V.2).2.1 (hB V.1 V.2).2.2).topology := by
  have hadd : IsTopologicalAddGroup X := he.1
  let B : Set (Set X) := {U : Set X | U ∈ 𝓝 (0 : X) ∧ Balanced 𝕜 U ∧ Convex ℝ U}
  have hB : ∀ V ∈ B, V ∈ 𝓝 (0 : X) ∧ Balanced 𝕜 V ∧ Convex ℝ V := fun _ hV ↦ hV
  refine ⟨B, hB, he.hasBasis_absConvex, ?_⟩
  apply le_antisymm
  · refine le_iInf fun V ↦ ?_
    have h0 := mem_of_mem_nhds (hB V.1 V.2).1
    rw [← (minkowskiExtendedSeminorm h0 (hB V.1 V.2).2.1
      (hB V.1 V.2).2.2).continuous_iff_le_topology hadd]
    exact (continuous_minkowskiExtendedSeminorm_iff h0 (hB V.1 V.2).2.1
      (hB V.1 V.2).2.2).mpr (hB V.1 V.2).1
  · let fam : B → ExtendedSeminorm 𝕜 X := fun V ↦
      minkowskiExtendedSeminorm
        (mem_of_mem_nhds (hB V.1 V.2).1) (hB V.1 V.2).2.1 (hB V.1 V.2).2.2
    have hadd' : @IsTopologicalAddGroup X (⨅ V : B, (fam V).topology) _ := by
      rw [← sInf_range]
      refine isTopologicalAddGroup_sInf ?_
      rintro _ ⟨V, rfl⟩
      exact (fam V).isTopologicalAddGroup
    refine topologicalSpace_le_of_nhds_zero hadd' hadd fun W hW ↦ ?_
    obtain ⟨U, hUB, hUW⟩ := he.hasBasis_absConvex.mem_iff.mp hW
    have hle : (⨅ V : B, (fam V).topology) ≤ (fam ⟨U, hUB⟩).topology :=
      iInf_le (fun V : B ↦ (fam V).topology) ⟨U, hUB⟩
    have hball : (fam ⟨U, hUB⟩).ball 0 1 ∈ @nhds X (⨅ V : B, (fam V).topology) 0 :=
      (nhds_mono hle) (((fam ⟨U, hUB⟩).hasBasis_nhds_zero).mem_of_mem zero_lt_one)
    exact Filter.mem_of_superset hball
      ((minkowskiExtendedSeminorm_ball_subset
        (mem_of_mem_nhds hUB.1) hUB.2.1 hUB.2.2).1.trans hUW)

omit [Module ℝ X] [IsScalarTower ℝ 𝕜 X] in
/-- If a topology `τ` is generated by a family `S` of extended seminorms
(`τ = ⨅ p ∈ S, p.topology`), then `X_{fin} = {x | ∀ p ∈ S, p x < ⊤}`. -/
theorem finiteSubspace_eq_iInf_of_eq_iInf [t : TopologicalSpace X]
    {S : Set (ExtendedSeminorm 𝕜 X)} (ht : t = ⨅ p ∈ S, p.topology) :
    ExtendedLocallyConvex.finiteSubspace 𝕜 X = ⨅ p ∈ S, p.finiteSubmodule := by
  classical
  have _ : IsTopologicalAddGroup X := ht ▸ isTopologicalAddGroup_iInf_extendedSeminorm S
  ext x
  simp only [ExtendedLocallyConvex.mem_finiteSubspace, Submodule.mem_iInf,
    ExtendedSeminorm.mem_finiteSubmodule]
  constructor
  · intro hx p hp
    have hle : t ≤ p.topology := ht ▸ iInf₂_le p hp
    have hopen : @IsOpen X t (p.finiteSubmodule : Set X) := hle _ p.isOpen_finiteSubmodule
    exact hx p.finiteSubmodule hopen
  · intro hx Y hY
    have h0Y : (Y : Set X) ∈ ⨅ p : S, @nhds X p.1.topology 0 := by
      have h0 : (Y : Set X) ∈ @nhds X t 0 := hY.mem_nhds Y.zero_mem
      have ht' : t = ⨅ p : S, p.1.topology := by
        rw [ht, iInf_subtype']
      rwa [ht', nhds_iInf] at h0
    rw [Filter.mem_iInf] at h0Y
    rcases h0Y with ⟨I, hIfin, W, hW, hWY⟩
    have hball_exists : ∀ p : I, ∃ r : ℝ≥0∞, 0 < r ∧ p.1.1.ball 0 r ⊆ W p := fun p ↦
      (p.1.1.hasBasis_nhds_zero).mem_iff.mp (hW p)
    choose r hr_pos hr_sub using hball_exists
    have hscale : ∃ c : ℝ, 0 < c ∧ ∀ p : I, p.1.1 ((c : 𝕜) • x) < r p := by
      let f : I → ℝ := fun p ↦
        let rp := if r p = ⊤ then (1 : ℝ) else (r p).toReal
        ((p.1.1 x).toReal + 1) / rp
      let s_fin : Finset I := hIfin.toFinset.attach.map
        ⟨fun q ↦ ⟨q.1, hIfin.mem_toFinset.mp q.2⟩,
          fun q₁ q₂ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
      have hmem_s : ∀ p : I, p ∈ s_fin := by
        intro p
        rw [Finset.mem_map]
        exact ⟨⟨p.1, hIfin.mem_toFinset.mpr p.2⟩, Finset.mem_attach _ _, rfl⟩
      let M : ℝ := 1 + ∑ p ∈ s_fin, max (f p) 0
      have hM_ge1 : (1 : ℝ) ≤ M := by
        have hsum_nonneg : 0 ≤ ∑ p ∈ s_fin, max (f p) 0 :=
          Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
        linarith
      have hM_ge : ∀ p : I, f p ≤ M := by
        intro p
        have hterm : max (f p) 0 ≤ ∑ q ∈ s_fin, max (f q) 0 :=
          Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) (hmem_s p)
        linarith [le_max_left (f p) 0]
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
      refine ⟨(2 * M)⁻¹, inv_pos.mpr (by positivity), fun p ↦ ?_⟩
      have hpx_lt : p.1.1 x < ⊤ := hx p.1.1 p.1.2
      rw [p.1.1.map_smul_eq_mul, ← ofReal_norm, RCLike.norm_ofReal,
        abs_of_pos (inv_pos.mpr (by positivity))]
      by_cases hr_top : r p = ⊤
      · rw [hr_top]
        exact ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top hpx_lt
      · have hrp_pos : 0 < (r p).toReal := ENNReal.toReal_pos (hr_pos p).ne' hr_top
        have hfp : ((p.1.1 x).toReal + 1) / (r p).toReal ≤ M := by
          have h1 := hM_ge p
          simpa [f, hr_top] using h1
        have hlt_real : (2 * M)⁻¹ * (p.1.1 x).toReal < (r p).toReal := by
          have h2 : (p.1.1 x).toReal + 1 ≤ M * (r p).toReal := (div_le_iff₀ hrp_pos).mp hfp
          have hstep : (p.1.1 x).toReal < (2 * M) * (r p).toReal := by
            nlinarith [ENNReal.toReal_nonneg (a := p.1.1 x)]
          rwa [inv_mul_lt_iff₀ (by positivity)]
        rw [← ENNReal.ofReal_toReal hpx_lt.ne, ← ENNReal.ofReal_toReal hr_top,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity))]
        exact (ENNReal.ofReal_lt_ofReal_iff hrp_pos).mpr hlt_real
    rcases hscale with ⟨c, hc_pos, hc⟩
    have hcx_mem : (c : 𝕜) • x ∈ Y := by
      have hmemI : (c : 𝕜) • x ∈ ⋂ p : I, W p :=
        mem_iInter.mpr fun p ↦ hr_sub p ((ExtendedSeminorm.mem_ball_zero).mpr (hc p))
      rwa [← hWY] at hmemI
    have hc_ne : (c : 𝕜) ≠ 0 := by exact_mod_cast hc_pos.ne'
    have hsm := Y.smul_mem (c : 𝕜)⁻¹ hcx_mem
    rwa [inv_smul_smul₀ hc_ne] at hsm

/-- In an elcs `(X, τ)`, `x ∈ X_{fin}` iff `ρ x < ⊤` for every continuous extended seminorm `ρ`. -/
theorem mem_finiteSubspace_iff_forall_continuous_extendedSeminorm [t : TopologicalSpace X]
    (he : IsExtendedLocallyConvex 𝕜 X) {x : X} :
    x ∈ ExtendedLocallyConvex.finiteSubspace 𝕜 X ↔
      ∀ p : ExtendedSeminorm 𝕜 X, Continuous p → p x < ⊤ := by
  have _ : IsTopologicalAddGroup X := he.1
  obtain ⟨S, ht⟩ := (isExtendedLocallyConvex_iff_isExtendedSeminormedSpace (𝕜 := 𝕜)).mp he
  constructor
  · intro hx p hp
    have hle : t ≤ p.topology := (p.continuous_iff_le_topology inferInstance).mp hp
    have hopen : @IsOpen X t (p.finiteSubmodule : Set X) := hle _ p.isOpen_finiteSubmodule
    exact (ExtendedLocallyConvex.mem_finiteSubspace 𝕜 X).mp hx p.finiteSubmodule hopen
  · intro hx
    rw [finiteSubspace_eq_iInf_of_eq_iInf ht, Submodule.mem_iInf]
    intro p
    rw [Submodule.mem_iInf]
    intro hpS
    have hle : t ≤ p.topology := ht ▸ iInf₂_le p hpS
    exact hx p ((p.continuous_iff_le_topology inferInstance).mpr hle)

omit [Module ℝ X] [IsScalarTower ℝ 𝕜 X] in
/-- For an extended normed space `(X, N)`, the finite subspace `X_{fin}` coincides with
`N.toExtendedSeminorm.finiteSubmodule = {x | N x < ⊤}`. -/
theorem ExtendedNorm.finiteSubspace_eq (N : ExtendedNorm 𝕜 X) :
    @ExtendedLocallyConvex.finiteSubspace 𝕜 X _ _ _ N.topology =
      N.toExtendedSeminorm.finiteSubmodule := by
  have ht : N.topology =
      ⨅ p ∈ ({N.toExtendedSeminorm} : Set (ExtendedSeminorm 𝕜 X)), p.topology := by
    simp [ExtendedNorm.topology_def]
  have h := finiteSubspace_eq_iInf_of_eq_iInf (t := N.topology) ht
  simpa using h

/-- Every extended normed space is a Hausdorff elcs. -/
theorem ExtendedNorm.isExtendedLocallyConvex (N : ExtendedNorm 𝕜 X) :
    @IsExtendedLocallyConvex 𝕜 X _ _ _ _ _ N.topology := by
  let _ : TopologicalSpace X := N.topology
  have _ : IsTopologicalAddGroup X := N.toExtendedSeminorm.isTopologicalAddGroup
  rw [isExtendedLocallyConvex_iff_isExtendedSeminormedSpace]
  exact ⟨{N.toExtendedSeminorm}, by simp [ExtendedNorm.topology_def]⟩

/-- Every locally convex topological vector space over `𝕜` is an elcs. -/
theorem isExtendedLocallyConvex_of_locallyConvexSpace [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X] [LocallyConvexSpace ℝ X] :
    IsExtendedLocallyConvex 𝕜 X := by
  rw [isExtendedLocallyConvex_iff_exists_absConvex_nhds_basis]
  have _ : ContinuousSMul ℝ X := IsScalarTower.continuousSMul 𝕜
  have _ : LocallyConvexSpace 𝕜 X := by
    rw [locallyConvexSpace_iff_exists_convex_subset]
    intro x U hU
    obtain ⟨S, hS, hSc, hSU⟩ :=
      (locallyConvexSpace_iff_exists_convex_subset ℝ X).mp inferInstance x U hU
    exact ⟨S, hS, convex_RCLike_iff_convex_real.mpr hSc, hSU⟩
  refine (nhds_hasBasis_absConvex 𝕜 X).to_hasBasis' ?_ ?_
  · intro U ⟨hU, hbal, hconv⟩
    exact ⟨U, ⟨hU, hbal, convex_RCLike_iff_convex_real.mp hconv⟩, Subset.rfl⟩
  · intro U ⟨hU, _, _⟩
    exact hU

/-- The subspace `(X_{fin}, τ|_{X_{fin}})` of an elcs is a locally convex TVS over `𝕜`. -/
theorem locallyConvexSpace_finiteSubspace [t : TopologicalSpace X]
    (he : IsExtendedLocallyConvex 𝕜 X) :
    ContinuousSMul 𝕜 (ExtendedLocallyConvex.finiteSubspace 𝕜 X) ∧
      LocallyConvexSpace ℝ (ExtendedLocallyConvex.finiteSubspace 𝕜 X) := by
  have _ : IsTopologicalAddGroup X := he.1
  obtain ⟨S, ht⟩ := (isExtendedLocallyConvex_iff_isExtendedSeminormedSpace (𝕜 := 𝕜)).mp he
  have hfin : ExtendedLocallyConvex.finiteSubspace 𝕜 X = ⨅ p ∈ S, p.finiteSubmodule :=
    finiteSubspace_eq_iInf_of_eq_iInf ht
  have hmem_p : ∀ (p : S) (x : ExtendedLocallyConvex.finiteSubspace 𝕜 X),
      (x : X) ∈ p.1.finiteSubmodule := by
    intro p x
    have hx : (x : X) ∈ ⨅ q ∈ S, q.finiteSubmodule := hfin ▸ x.2
    rw [Submodule.mem_iInf] at hx
    have hxp := hx p.1
    rw [Submodule.mem_iInf] at hxp
    exact hxp p.2
  let incl : ∀ p : S, ExtendedLocallyConvex.finiteSubspace 𝕜 X →ₗ[𝕜] p.1.finiteSubmodule :=
    fun p ↦
      { toFun := fun x ↦ ⟨x.1, hmem_p p x⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  let q : S → Seminorm 𝕜 (ExtendedLocallyConvex.finiteSubspace 𝕜 X) := fun p ↦
    p.1.toSeminormOnFinite.comp (incl p)
  have hws : WithSeminorms q := by
    rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
    have hnhds_t : @nhds X t 0 = ⨅ p : S, @nhds X p.1.topology 0 := by
      have ht' : t = ⨅ p : S, p.1.topology := by rw [ht, iInf_subtype']
      rw [ht', nhds_iInf]
    have hsub_nhds : 𝓝 (0 : ExtendedLocallyConvex.finiteSubspace 𝕜 X) =
        ⨅ p : S, Filter.comap (incl p) (@nhds p.1.finiteSubmodule
          (@instTopologicalSpaceSubtype X (· ∈ p.1.finiteSubmodule) p.1.topology) 0) := by
      rw [nhds_induced, ZeroMemClass.coe_zero, hnhds_t, Filter.comap_iInf]
      refine iInf_congr fun p ↦ ?_
      rw [@nhds_induced X p.1.finiteSubmodule p.1.topology Subtype.val 0, Filter.comap_comap]
      rfl
    rw [hsub_nhds]
    refine iInf_congr fun p ↦ ?_
    have hnhds_p : @nhds p.1.finiteSubmodule
        (@instTopologicalSpaceSubtype X (· ∈ p.1.finiteSubmodule) p.1.topology) 0 =
        Filter.comap p.1.toSeminormOnFinite (𝓝 0) := by
      let _ : TopologicalSpace X := p.1.topology
      have _ : IsTopologicalAddGroup X := p.1.isTopologicalAddGroup
      have h1 := (SeminormFamily.withSeminorms_iff_nhds_eq_iInf
        (fun _ : Unit ↦ p.1.toSeminormOnFinite)).mp p.1.withSeminorms_toSeminormOnFinite
      simpa using h1
    rw [hnhds_p, Filter.comap_comap]
    rfl
  exact ⟨hws.continuousSMul, hws.toLocallyConvexSpace⟩

end Characterization

end Papers.arxiv_2208_00389
