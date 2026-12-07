module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John K. Aceti, Jeremy Brazas, "Elements of
   higher homotopy groups undetectable by polyhedral approximation", arXiv:2208.06645 (v2),
   https://arxiv.org/abs/2208.06645, DOI: https://doi.org/10.2140/pjm.2023.322.221. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06645.CechShapeGroup
public import Papers.arxiv_2208_06645.NerveCanonicalMap
public import Papers.arxiv_2208_06645.SimplicialApproximation
public import Papers.arxiv_2208_06645.SpanierDefs
public import Papers.arxiv_2208_06645.StarRefinement
public import TauCeti.Topology.Homotopy.HomotopyGroup.FundamentalGroupAction

import Mathlib.Analysis.Convex.Contractible
import TauCeti.AlgebraicTopology.Sphere.Contractible
import TauCeti.Geometry.Manifold.LocallyContractible
import TauCeti.Topology.Homotopy.HomotopyGroup.Homotopy

/-!
# Higher Spanier Groups, Semilocal Connectedness, and the First Shape-Kernel Inclusion

Structural theory of relative and absolute higher Spanier groups, semilocal `π_n`-triviality and
semilocal `n`-connectedness, and the unconditional inclusion `π_n^{Sp}(X, x₀) ≤ ker(Ψ_n)` from
Section 3 (lines 276–363, excluding ) and Section 4 (line 395) of
Aceti–Brazas (`arXiv:2208.06645v2`), proved under standard Lean axioms:

- Normality (`Subgroup.Normal`) of relative and absolute Spanier groups `π_n^{Sp}(𝒰, x₀)` and
  `π_n^{Sp}(X, x₀)` in `π_n(X, x₀)` for all `n ≥ 1` (combining loop-conjugation invariance at
  `n = 1` with commutativity of higher homotopy groups for `n ≥ 2`).
- Functoriality and basepoint-relative homotopy invariance of `π_n^{Sp}(X, x₀)` on pointed spaces,
  including group isomorphisms induced by pointed homotopy equivalences.
- Basepoint-change invariance of `π_n^{Sp}(𝒰, x₀)` and `π_n^{Sp}(X, x₀)` along paths
  `β : Path x₁ x₀`.
- Equivalence between semilocal `n`-connectedness and semilocal `π_k`-triviality for all
  `0 ≤ k ≤ n`, the implication from $LC^m$ to semilocal `n`-connectedness (`n ≤ m`), and the
  Spanier-group characterization of semilocal `π_n`-triviality and semilocal `n`-connectedness.
- Refinement into the kernel of any pointed canonical nerve map and the
  resulting general inclusion `π_n^{Sp}(X, x₀) ≤ ker(Ψ_n)`.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2208_06645`:

- `instNormalRelSpanierGroup`, `instNormalSpanierGroup`: normality of relative and absolute higher
  Spanier subgroups in `π_n(X, x₀)` for all `n` with `[NeZero n]`.
- `map_spanierGroup_le`, `spanierGroupMap`, `coe_spanierGroupMap_apply`, `spanierGroupMap_id`,
  `spanierGroupMap_comp`, `spanierGroupMap_eq_of_homotopicRel`,
  `spanierGroupMulEquivOfHomotopyRel`: functoriality and pointed homotopy invariance of
  `spanierGroup`.
- `map_relSpanierGroup_pathConjugateEquiv`, `map_spanierGroup_pathConjugateEquiv`,
  `relSpanierGroupBasepointEquiv`, `spanierGroupBasepointEquiv`,
  `relSpanierGroup_eq_bot_iff_of_path`, `spanierGroup_eq_bot_iff_of_path`: basepoint invariance.
- `isSemilocallyNConnectedAt_iff_forall_le`, `isSemilocallyNConnected_iff_forall_le`,
  `IsLCAt.isSemilocallyPiTrivialAt`, `IsLCAt.isSemilocallyNConnectedAt`,
  `IsLC.isSemilocallyPiTrivial`, `IsLC.isSemilocallyNConnected`,
  `not_exists_open_nhds_forall_sphere_to_space_nullhomotopic_circle`: semilocal connectedness,
  implication from $LC^m$, and the circle disproof of the literal `S^k → X` misprint.
- `exists_relSpanierGroup_eq_bot_of_isSemilocallyPiTrivial`,
  `spanierGroup_eq_bot_of_isSemilocallyPiTrivial`,
  `isSemilocallyPiTrivial_iff_exists_relSpanierGroup_eq_bot`,
  `isSemilocallyNConnected_iff_exists_forall_relSpanierGroup_eq_bot`: Spanier-group
  characterizations of semilocal `π_n`-triviality and semilocal `n`-connectedness.
- `exists_refines_relSpanierGroup_le_ker_isCanonicalMap`,
  `exists_refines_relSpanierGroup_le_ker_canonicalHom`,
  `spanierGroup_le_shapeKernel`: open-star pullback refinement and the
  first main inclusion `π_n^{Sp}(X, x₀) ≤ ker(Ψ_n)`.

## Source correspondence

- `Revised_arxiv_Spanier_Group_Manuscript.tex` (`arXiv:2208.06645v2`,
  Section 3, lines 280, 295–305, 325–338, 348–362; Section 4, line 395).

## Formalization Notes

- In Definition 3.7 item 2 (, line 329 of `arXiv:2208.06645v2`), the text prints
  `every map S^k -> X, 0 <= k <= n is null-homotopic in X` rather than
  `every map S^k -> U, 0 <= k <= n is null-homotopic in X` (as confirmed by line 334 and line 395).
  On the unit circle `S¹ = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1` at
  `d₀ = TauCeti.sphereNorthPole 1`, `S¹` is compact, paracompact, Hausdorff, path-connected, and
  `IsLC ⊤ S¹`, and satisfies `IsSemilocallyPiTrivialAt k S¹ d₀` for every `k ≤ 1`, yet
  `not_exists_open_nhds_forall_sphere_to_space_nullhomotopic_circle` shows that no open
  neighborhood `U` of `d₀` makes every map `S^k → S¹` (`k ≤ 1`) null-homotopic in `S¹` because the
  identity map on `S¹` is not null-homotopic.
-/

public section

noncomputable section

open Set TopologicalSpace AbstractSimplicialComplex PreAbstractSimplicialComplex
open scoped Topology Topology.Homotopy unitInterval

universe u v w

namespace Papers.arxiv_2208_06645

/-! ### Normality of relative and absolute Spanier groups (Remark 3.3) -/

section Normality

variable {X : Type u} [TopologicalSpace X]

/-- Conjugating `a : π_ 1 X x₀` by `g : π_ 1 X x₀` equals path-conjugation along `γ.symm` for any
loop `γ : Path x₀ x₀` representing `HomotopyGroup.pi1MulEquivFundamentalGroup g`. -/
theorem conj_eq_pathConjugateEquiv_of_toPath {x₀ : X} {g : π_ 1 X x₀} {γ : Path x₀ x₀}
    (hγ : (HomotopyGroup.pi1MulEquivFundamentalGroup g).toPath = Path.Homotopic.Quotient.mk γ)
    (a : π_ 1 X x₀) :
    g * a * g⁻¹ = pathConjugateEquiv 1 γ.symm a := by
  have hsmul : (HomotopyGroup.pi1MulEquivFundamentalGroup g) • a = g * a * g⁻¹ := by
    apply HomotopyGroup.pi1MulEquivFundamentalGroup.injective
    rw [TauCeti.pi1MulEquivFundamentalGroup_smul, MulAut.conj_apply, map_mul, map_mul, map_inv]
  rw [← hsmul, TauCeti.fundamentalGroup_smul_eq_transport hγ, pathConjugateEquiv_def,
    Path.symm_symm, TauCeti.homotopyGroupMulEquivOfPath_apply]

/-- Relative Spanier groups at `n = 1` are closed under conjugation in `π_ 1 X x₀`. -/
theorem conj_mem_relSpanierGroup_one (𝒰 : OpenCover X) {x₀ : X} {k : π_ 1 X x₀}
    (hk : k ∈ relSpanierGroup 1 𝒰 x₀) (g : π_ 1 X x₀) :
    g * k * g⁻¹ ∈ relSpanierGroup 1 𝒰 x₀ := by
  obtain ⟨γ, hγ⟩ :=
    Path.Homotopic.Quotient.mk_surjective (HomotopyGroup.pi1MulEquivFundamentalGroup g).toPath
  suffices relSpanierGroup 1 𝒰 x₀ ≤
      (relSpanierGroup 1 𝒰 x₀).comap (MulAut.conj g).toMonoidHom from this hk
  conv_lhs => rw [relSpanierGroup_def]
  refine iSup₂_le fun U hU ↦ iSup₂_le fun y₀ hy₀ ↦ iSup_le fun α z hz ↦ ?_
  obtain ⟨a, rfl⟩ := (mem_pathConjSubgroup_iff 1 α U hy₀).mp hz
  rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    conj_eq_pathConjugateEquiv_of_toPath hγ.symm, ← pathConjugateEquiv_trans]
  exact pathConjugateEquiv_mapHom_mem_relSpanierGroup 1 (γ.symm.trans α) hU hy₀ a

/-- Every relative Spanier subgroup `π_n^{Sp}(𝒰, x₀)` (`n ≥ 1`) is normal in `π_n(X, x₀)`. -/
instance instNormalRelSpanierGroup (n : ℕ) [NeZero n] (𝒰 : OpenCover X) (x₀ : X) :
    (relSpanierGroup n 𝒰 x₀).Normal := by
  rcases n with _ | _ | _
  · exact (NeZero.ne 0 rfl).elim
  · exact ⟨fun _ hk g ↦ conj_mem_relSpanierGroup_one 𝒰 hk g⟩
  · exact ⟨fun _ hx g ↦ by rwa [mul_comm, inv_mul_cancel_left]⟩

end Normality

/-- Every absolute Spanier subgroup `π_n^{Sp}(X, x₀)` (`n ≥ 1`) is normal in `π_n(X, x₀)`. -/
instance instNormalSpanierGroup (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X] (x₀ : X) :
    (spanierGroup n X x₀).Normal := by
  rw [spanierGroup_def]
  exact Subgroup.normal_iInf_normal fun _ ↦ inferInstance

/-! ### Functoriality and pointed homotopy invariance (Remark 3.4) -/

section Functoriality

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  {Z : Type w} [TopologicalSpace Z]

/-- Every based continuous map `f : (X, x₀) → (Y, y₀)` sends `π_n^{Sp}(X, x₀)` into
`π_n^{Sp}(Y, y₀)`. -/
theorem map_spanierGroup_le (n : ℕ) [NeZero n] {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) :
    (spanierGroup n X x₀).map (HomotopyGroup.mapHom f hf) ≤ spanierGroup n Y y₀ := by
  rw [Subgroup.map_le_iff_le_comap]
  intro g hg
  rw [Subgroup.mem_comap, mem_spanierGroup_iff]
  exact fun 𝒱 ↦ map_relSpanierGroup_comap_le n f hf 𝒱
    (Subgroup.mem_map_of_mem _ ((mem_spanierGroup_iff n).mp hg (𝒱.comap f)))

/-- The induced group homomorphism `(f_#)|_{π_n^{Sp}(X, x₀)} : π_n^{Sp}(X, x₀) →* π_n^{Sp}(Y, y₀)`
along a based continuous map `f : (X, x₀) → (Y, y₀)`. -/
def spanierGroupMap (n : ℕ) [NeZero n] {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) :
    spanierGroup n X x₀ →* spanierGroup n Y y₀ :=
  ((HomotopyGroup.mapHom (N := Fin n) f hf).comp (spanierGroup n X x₀).subtype).codRestrict
    (spanierGroup n Y y₀) fun a ↦
      map_spanierGroup_le n f hf (Subgroup.mem_map_of_mem _ a.2)

/-- Coercion to `π_n(Y, y₀)` commutes with `spanierGroupMap` and `HomotopyGroup.mapHom`. -/
@[simp]
theorem coe_spanierGroupMap_apply (n : ℕ) [NeZero n] {x₀ : X} {y₀ : Y} (f : C(X, Y))
    (hf : f x₀ = y₀) (a : spanierGroup n X x₀) :
    (spanierGroupMap n f hf a : π_ n Y y₀) = HomotopyGroup.mapHom f hf a := by rfl

/-- The identity based map induces the identity homomorphism on `spanierGroup n X x₀`. -/
@[simp]
theorem spanierGroupMap_id (n : ℕ) [NeZero n] (x₀ : X) :
    spanierGroupMap n (x₀ := x₀) (y₀ := x₀) (ContinuousMap.id X) rfl =
      MonoidHom.id (spanierGroup n X x₀) := by
  ext a
  exact (HomotopyGroup.mapHom_apply (ContinuousMap.id X) rfl a.1).trans
    (HomotopyGroup.map_id_apply a.1)

/-- Composition functoriality of `spanierGroupMap` along composable based continuous maps. -/
theorem spanierGroupMap_comp (n : ℕ) [NeZero n] {x₀ : X} {y₀ : Y} {z₀ : Z}
    (g : C(Y, Z)) (hg : g y₀ = z₀) (f : C(X, Y)) (hf : f x₀ = y₀) :
    (spanierGroupMap n g hg).comp (spanierGroupMap n f hf) =
      spanierGroupMap n (g.comp f) (by simp [hf, hg]) := by
  ext a
  simp only [MonoidHom.coe_comp, Function.comp_apply, coe_spanierGroupMap_apply]
  exact DFunLike.congr_fun (HomotopyGroup.mapHom_comp (N := Fin n) g hg f hf) a.1

/-- Pointwise composition formula for `spanierGroupMap`. -/
@[simp]
theorem spanierGroupMap_comp_apply (n : ℕ) [NeZero n] {x₀ : X} {y₀ : Y} {z₀ : Z}
    (g : C(Y, Z)) (hg : g y₀ = z₀) (f : C(X, Y)) (hf : f x₀ = y₀)
    (a : spanierGroup n X x₀) :
    spanierGroupMap n g hg (spanierGroupMap n f hf a) =
      spanierGroupMap n (g.comp f) (by simp [hf, hg]) a :=
  DFunLike.congr_fun (spanierGroupMap_comp n g hg f hf) a

/-- Based maps that are homotopic relative to `{x₀}` induce identical homomorphisms on
`spanierGroup n X x₀`. -/
theorem spanierGroupMap_eq_of_homotopicRel (n : ℕ) [NeZero n] {x₀ : X} {y₀ : Y} {f g : C(X, Y)}
    (hf : f x₀ = y₀) (hg : g x₀ = y₀) (hfg : f.HomotopicRel g {x₀}) :
    spanierGroupMap n f hf = spanierGroupMap n g hg := by
  ext a
  have heq : HomotopyGroup.mapHom (N := Fin n) f hf = HomotopyGroup.mapHom (N := Fin n) g hg :=
    HomotopyGroup.mapHom_eq_of_homotopicRel hf (mem_singleton x₀) hfg
  exact DFunLike.congr_fun heq a.1

/-- Mutually inverse pointed homotopy equivalences induce inverse group isomorphisms between higher
Spanier groups. -/
def spanierGroupMulEquivOfHomotopyRel (n : ℕ) [NeZero n] {x₀ : X} {y₀ : Y}
    (f : C(X, Y)) (g : C(Y, X)) (hf : f x₀ = y₀) (hg : g y₀ = x₀)
    (hgf : (g.comp f).HomotopicRel (ContinuousMap.id X) {x₀})
    (hfg : (f.comp g).HomotopicRel (ContinuousMap.id Y) {y₀}) :
    spanierGroup n X x₀ ≃* spanierGroup n Y y₀ where
  toFun := spanierGroupMap n f hf
  invFun := spanierGroupMap n g hg
  left_inv a := (spanierGroupMap_comp_apply n g hg f hf a).trans
    ((DFunLike.congr_fun (spanierGroupMap_eq_of_homotopicRel n (by simp [hf, hg])
      (ContinuousMap.id_apply x₀) hgf) a).trans (DFunLike.congr_fun (spanierGroupMap_id n x₀) a))
  right_inv b := (spanierGroupMap_comp_apply n f hf g hg b).trans
    ((DFunLike.congr_fun (spanierGroupMap_eq_of_homotopicRel n (by simp [hf, hg])
      (ContinuousMap.id_apply y₀) hfg) b).trans (DFunLike.congr_fun (spanierGroupMap_id n y₀) b))
  map_mul' := map_mul (spanierGroupMap n f hf)

@[simp]
theorem spanierGroupMulEquivOfHomotopyRel_apply (n : ℕ) [NeZero n] {x₀ : X} {y₀ : Y}
    (f : C(X, Y)) (g : C(Y, X)) (hf : f x₀ = y₀) (hg : g y₀ = x₀)
    (hgf : (g.comp f).HomotopicRel (ContinuousMap.id X) {x₀})
    (hfg : (f.comp g).HomotopicRel (ContinuousMap.id Y) {y₀}) (a : spanierGroup n X x₀) :
    spanierGroupMulEquivOfHomotopyRel n f g hf hg hgf hfg a = spanierGroupMap n f hf a := by rfl

@[simp]
theorem spanierGroupMulEquivOfHomotopyRel_symm_apply (n : ℕ) [NeZero n] {x₀ : X} {y₀ : Y}
    (f : C(X, Y)) (g : C(Y, X)) (hf : f x₀ = y₀) (hg : g y₀ = x₀)
    (hgf : (g.comp f).HomotopicRel (ContinuousMap.id X) {x₀})
    (hfg : (f.comp g).HomotopicRel (ContinuousMap.id Y) {y₀}) (b : spanierGroup n Y y₀) :
    (spanierGroupMulEquivOfHomotopyRel n f g hf hg hgf hfg).symm b =
      spanierGroupMap n g hg b := by rfl

end Functoriality

/-! ### Basepoint invariance (Remark 3.5, ) -/

section BasepointInvariance

variable {X : Type u} [TopologicalSpace X]

/-- Path-conjugation along `β : Path x₁ x₀` carries `[α] * π_n(U)` onto `[β.trans α] * π_n(U)`. -/
theorem map_pathConjSubgroup_pathConjugateEquiv (n : ℕ) [NeZero n] {x₁ x₀ y₀ : X}
    (β : Path x₁ x₀) (α : Path x₀ y₀) (U : Opens X) (hy₀ : y₀ ∈ U) :
    (pathConjSubgroup n α U hy₀).map (pathConjugateEquiv n β).toMonoidHom =
      pathConjSubgroup n (β.trans α) U hy₀ := by
  ext g
  simp only [Subgroup.mem_map, mem_pathConjSubgroup_iff, MulEquiv.coe_toMonoidHom]
  exact ⟨fun ⟨_, ⟨a, ha⟩, hg⟩ ↦ ⟨a, (pathConjugateEquiv_trans n β α _).trans (ha ▸ hg)⟩,
    fun ⟨a, ha⟩ ↦ ⟨_, ⟨a, rfl⟩, (pathConjugateEquiv_trans n β α _).symm.trans ha⟩⟩

private theorem map_relSpanierGroup_pathConjugateEquiv_le (n : ℕ) [NeZero n] (𝒰 : OpenCover X)
    {x₁ x₀ : X} (β : Path x₁ x₀) :
    (relSpanierGroup n 𝒰 x₀).map (pathConjugateEquiv n β).toMonoidHom ≤
      relSpanierGroup n 𝒰 x₁ := by
  rw [Subgroup.map_le_iff_le_comap, relSpanierGroup_def]
  refine iSup₂_le fun U hU ↦ iSup₂_le fun y₀ hy₀ ↦ iSup_le fun α g hg ↦ ?_
  obtain ⟨a, rfl⟩ := (mem_pathConjSubgroup_iff n α U hy₀).mp hg
  rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, ← pathConjugateEquiv_trans]
  exact pathConjugateEquiv_mapHom_mem_relSpanierGroup n (β.trans α) hU hy₀ a

/-- For any path `β : Path x₁ x₀`, the basepoint-change isomorphism `φ_β` maps
`π_n^{Sp}(𝒰, x₀)` onto `π_n^{Sp}(𝒰, x₁)`. -/
theorem map_relSpanierGroup_pathConjugateEquiv (n : ℕ) [NeZero n] (𝒰 : OpenCover X)
    {x₁ x₀ : X} (β : Path x₁ x₀) :
    (relSpanierGroup n 𝒰 x₀).map (pathConjugateEquiv n β).toMonoidHom =
      relSpanierGroup n 𝒰 x₁ := by
  refine le_antisymm (map_relSpanierGroup_pathConjugateEquiv_le n 𝒰 β) fun g hg ↦
    Subgroup.mem_map.mpr ⟨(pathConjugateEquiv n β).symm g, ?_,
      (pathConjugateEquiv n β).apply_symm_apply g⟩
  rw [pathConjugateEquiv_symm]
  exact map_relSpanierGroup_pathConjugateEquiv_le n 𝒰 β.symm (Subgroup.mem_map_of_mem _ hg)

/-- For any path `β : Path x₁ x₀`, the basepoint-change isomorphism `φ_β` maps
`π_n^{Sp}(X, x₀)` onto `π_n^{Sp}(X, x₁)`. -/
theorem map_spanierGroup_pathConjugateEquiv (n : ℕ) [NeZero n] {x₁ x₀ : X} (β : Path x₁ x₀) :
    (spanierGroup n X x₀).map (pathConjugateEquiv n β).toMonoidHom =
      spanierGroup n X x₁ := by
  ext g
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, mem_spanierGroup_iff]
  refine ⟨fun ⟨a, ha, hga⟩ 𝒰 ↦ ?_, fun hg ↦ ⟨(pathConjugateEquiv n β).symm g, fun 𝒰 ↦ ?_,
    (pathConjugateEquiv n β).apply_symm_apply g⟩⟩
  · rw [← hga, ← map_relSpanierGroup_pathConjugateEquiv n 𝒰 β]
    exact Subgroup.mem_map_of_mem _ (ha 𝒰)
  · rw [← map_relSpanierGroup_pathConjugateEquiv n 𝒰 β.symm, ← pathConjugateEquiv_symm]
    exact Subgroup.mem_map_of_mem _ (hg 𝒰)

/-- Basepoint-change group isomorphism `π_n^{Sp}(𝒰, x₀) ≃* π_n^{Sp}(𝒰, x₁)` along a path
`β : Path x₁ x₀`. -/
def relSpanierGroupBasepointEquiv (n : ℕ) [NeZero n] (𝒰 : OpenCover X) {x₁ x₀ : X}
    (β : Path x₁ x₀) : relSpanierGroup n 𝒰 x₀ ≃* relSpanierGroup n 𝒰 x₁ :=
  ((pathConjugateEquiv n β).subgroupMap (relSpanierGroup n 𝒰 x₀)).trans
    (MulEquiv.subgroupCongr (map_relSpanierGroup_pathConjugateEquiv n 𝒰 β))

@[simp]
theorem coe_relSpanierGroupBasepointEquiv_apply (n : ℕ) [NeZero n] (𝒰 : OpenCover X) {x₁ x₀ : X}
    (β : Path x₁ x₀) (a : relSpanierGroup n 𝒰 x₀) :
    (relSpanierGroupBasepointEquiv n 𝒰 β a : π_ n X x₁) = pathConjugateEquiv n β a := by rfl

@[simp]
theorem relSpanierGroupBasepointEquiv_refl (n : ℕ) [NeZero n] (𝒰 : OpenCover X) (x₀ : X) :
    relSpanierGroupBasepointEquiv n 𝒰 (Path.refl x₀) =
      MulEquiv.refl (relSpanierGroup n 𝒰 x₀) := by ext a; simp

@[simp]
theorem relSpanierGroupBasepointEquiv_symm (n : ℕ) [NeZero n] (𝒰 : OpenCover X) {x₁ x₀ : X}
    (β : Path x₁ x₀) :
    (relSpanierGroupBasepointEquiv n 𝒰 β).symm = relSpanierGroupBasepointEquiv n 𝒰 β.symm := by
  ext a
  change ((relSpanierGroupBasepointEquiv n 𝒰 β).symm a : π_ n X x₀) = pathConjugateEquiv n β.symm a
  rw [← pathConjugateEquiv_symm]
  exact (pathConjugateEquiv n β).symm_apply_eq.mpr (Subtype.ext_iff.mp
    ((relSpanierGroupBasepointEquiv n 𝒰 β).apply_symm_apply a)).symm

/-- Basepoint-change group isomorphism `π_n^{Sp}(X, x₀) ≃* π_n^{Sp}(X, x₁)` along a path
`β : Path x₁ x₀`. -/
def spanierGroupBasepointEquiv (n : ℕ) [NeZero n] {x₁ x₀ : X} (β : Path x₁ x₀) :
    spanierGroup n X x₀ ≃* spanierGroup n X x₁ :=
  ((pathConjugateEquiv n β).subgroupMap (spanierGroup n X x₀)).trans
    (MulEquiv.subgroupCongr (map_spanierGroup_pathConjugateEquiv n β))

@[simp]
theorem coe_spanierGroupBasepointEquiv_apply (n : ℕ) [NeZero n] {x₁ x₀ : X} (β : Path x₁ x₀)
    (a : spanierGroup n X x₀) :
    (spanierGroupBasepointEquiv n β a : π_ n X x₁) = pathConjugateEquiv n β a := by rfl

@[simp]
theorem spanierGroupBasepointEquiv_refl (n : ℕ) [NeZero n] (x₀ : X) :
    spanierGroupBasepointEquiv n (Path.refl x₀) = MulEquiv.refl (spanierGroup n X x₀) := by
  ext a; simp

@[simp]
theorem spanierGroupBasepointEquiv_symm (n : ℕ) [NeZero n] {x₁ x₀ : X} (β : Path x₁ x₀) :
    (spanierGroupBasepointEquiv n β).symm = spanierGroupBasepointEquiv n β.symm := by
  ext a
  change ((spanierGroupBasepointEquiv n β).symm a : π_ n X x₀) = pathConjugateEquiv n β.symm a
  rw [← pathConjugateEquiv_symm]
  exact (pathConjugateEquiv n β).symm_apply_eq.mpr (Subtype.ext_iff.mp
    ((spanierGroupBasepointEquiv n β).apply_symm_apply a)).symm

/-- Triviality of `relSpanierGroup n 𝒰 x₀` is invariant along paths in `X`. -/
theorem relSpanierGroup_eq_bot_iff_of_path (n : ℕ) [NeZero n] (𝒰 : OpenCover X) {x₁ x₀ : X}
    (β : Path x₁ x₀) : relSpanierGroup n 𝒰 x₀ = ⊥ ↔ relSpanierGroup n 𝒰 x₁ = ⊥ := by
  rw [← map_relSpanierGroup_pathConjugateEquiv n 𝒰 β]
  exact (Subgroup.map_eq_bot_iff_of_injective _ (pathConjugateEquiv n β).injective).symm

/-- Triviality of `spanierGroup n X x₀` is invariant along paths in `X`. -/
theorem spanierGroup_eq_bot_iff_of_path (n : ℕ) [NeZero n] {x₁ x₀ : X} (β : Path x₁ x₀) :
    spanierGroup n X x₀ = ⊥ ↔ spanierGroup n X x₁ = ⊥ := by
  rw [← map_spanierGroup_pathConjugateEquiv n β]
  exact (Subgroup.map_eq_bot_iff_of_injective _ (pathConjugateEquiv n β).injective).symm

end BasepointInvariance

/-! ### Semilocal connectedness, $LC^m$ implication, and the circle disproof -/

section SemilocalConnectedness

variable {X : Type u} [TopologicalSpace X]

/-- Pointwise semilocal `n`-connectedness is antitone in the dimension bound `n`. -/
theorem IsSemilocallyNConnectedAt.mono {m n : ℕ} {x : X}
    (h : IsSemilocallyNConnectedAt n X x) (hmn : m ≤ n) : IsSemilocallyNConnectedAt m X x := by
  rw [isSemilocallyNConnectedAt_def] at h ⊢
  obtain ⟨U, hxU, hU⟩ := h
  exact ⟨U, hxU, fun k hkm ↦ hU k (hkm.trans hmn)⟩

/-- Global semilocal `n`-connectedness is antitone in the dimension bound `n`. -/
theorem IsSemilocallyNConnected.mono {m n : ℕ} (h : IsSemilocallyNConnected n X) (hmn : m ≤ n) :
    IsSemilocallyNConnected m X := by
  rw [isSemilocallyNConnected_def] at h ⊢
  exact fun x ↦ (h x).mono hmn

/-- A space `X` is semilocally `n`-connected at `x` if and only if `X` is semilocally `π_k`-trivial
at `x` for every `0 ≤ k ≤ n`. -/
theorem isSemilocallyNConnectedAt_iff_forall_le {n : ℕ} {x : X} :
    IsSemilocallyNConnectedAt n X x ↔ ∀ k ≤ n, IsSemilocallyPiTrivialAt k X x := by
  rw [isSemilocallyNConnectedAt_def]
  refine ⟨fun ⟨U, hxU, hU⟩ k hk ↦ ?_, fun h ↦ ?_⟩
  · rw [isSemilocallyPiTrivialAt_def]; exact ⟨U, hxU, hU k hk⟩
  · have hex : ∀ i : Fin (n + 1), ∃ U : Opens X, x ∈ U ∧
        ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (i.1 + 1))) 1, (U : Set X)),
          ((ContinuousMap.subtypeVal (s := (U : Set X))).comp f).Nullhomotopic :=
      fun i ↦ by simpa only [isSemilocallyPiTrivialAt_def] using h i.1 (Nat.lt_succ_iff.mp i.2)
    choose U_fam hxU hU_null using hex
    refine ⟨⟨⋂ i : Fin (n + 1), (U_fam i : Set X), isOpen_iInter_of_finite fun i ↦ (U_fam i).2⟩,
      mem_iInter.mpr hxU, fun k hk f ↦ ?_⟩
    let i : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    exact hU_null i ((ContinuousMap.inclusion (iInter_subset _ i)).comp f)

/-- A space `X` is semilocally `n`-connected if and only if `X` is semilocally `π_k`-trivial for
every `0 ≤ k ≤ n`. -/
theorem isSemilocallyNConnected_iff_forall_le {n : ℕ} :
    IsSemilocallyNConnected n X ↔ ∀ k ≤ n, IsSemilocallyPiTrivial k X := by
  simp only [isSemilocallyNConnected_def, isSemilocallyPiTrivial_def,
    isSemilocallyNConnectedAt_iff_forall_le]
  exact ⟨fun h k hk x ↦ h x k hk, fun h x k hk ↦ h k hk x⟩

/-- The realization `|\Delta_d|` of the standard `d`-simplex is contractible. -/
scoped instance instContractibleSpaceRealizationStandardSimplex (d : ℕ) :
    ContractibleSpace (Realization (standardSimplex d)) := by
  have _ : ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).contractibleSpace
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  exact (realizationTopHomeomorphClosedBall d).contractibleSpace

/-- If `X` is $LC^m$ at `x` and `(k : ℕ∞) ≤ m`, then `X` is semilocally `π_k`-trivial at `x`. -/
theorem IsLCAt.isSemilocallyPiTrivialAt {k : ℕ} {m : ℕ∞} {x : X}
    (h : IsLCAt m X x) (hk : (k : ℕ∞) ≤ m) : IsSemilocallyPiTrivialAt k X x := by
  rw [isSemilocallyPiTrivialAt_def]
  obtain ⟨V, hVo, hxV, -, hext⟩ := isLCAt_iff_isOpen.mp h univ isOpen_univ (mem_univ x)
  let U : Opens X := ⟨V, hVo⟩
  refine ⟨U, hxV, fun f ↦ ?_⟩
  let e := pointedSimplexBoundaryHomeomorphSphere k
  let fX : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, X) :=
    (ContinuousMap.subtypeVal (s := (U : Set X))).comp f
  let fB : C(Realization (standardSuccSimplexBoundary k), X) :=
    fX.comp (e : C(Realization (standardSuccSimplexBoundary k),
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1))
  obtain ⟨g, -, hgf⟩ := hext k hk fB (by rintro _ ⟨z, rfl⟩; exact (f (e z)).2)
  have hg_null : g.Nullhomotopic :=
    (id_nullhomotopic (Realization (standardSimplex (k + 1)))).comp_right g
  have hfB_null : fB.Nullhomotopic := hgf ▸ hg_null.comp_left (realizationContinuousMap le_top)
  have hfX_eq : fX = fB.comp (e.symm :
      C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
        Realization (standardSuccSimplexBoundary k))) := by ext z; simp [fB, e]
  change fX.Nullhomotopic
  rw [hfX_eq]
  exact hfB_null.comp_left _

/-- If `X` is $LC^m$ at `x` and `(n : ℕ∞) ≤ m`, then `X` is semilocally `n`-connected at `x`. -/
theorem IsLCAt.isSemilocallyNConnectedAt {n : ℕ} {m : ℕ∞} {x : X}
    (h : IsLCAt m X x) (hn : (n : ℕ∞) ≤ m) : IsSemilocallyNConnectedAt n X x :=
  isSemilocallyNConnectedAt_iff_forall_le.mpr fun _ hk ↦
    h.isSemilocallyPiTrivialAt ((WithTop.coe_le_coe.mpr hk).trans hn)

/-- Every $LC^m$ space is semilocally `π_k`-trivial for all `(k : ℕ∞) ≤ m`. -/
theorem IsLC.isSemilocallyPiTrivial {k : ℕ} {m : ℕ∞} (h : IsLC m X) (hk : (k : ℕ∞) ≤ m) :
    IsSemilocallyPiTrivial k X := by
  rw [isSemilocallyPiTrivial_def]
  exact fun x ↦ (h.isLCAt x).isSemilocallyPiTrivialAt hk

/-- Every $LC^m$ space is semilocally `n`-connected for all `(n : ℕ∞) ≤ m`. -/
theorem IsLC.isSemilocallyNConnected {n : ℕ} {m : ℕ∞} (h : IsLC m X) (hn : (n : ℕ∞) ≤ m) :
    IsSemilocallyNConnected n X := by
  rw [isSemilocallyNConnected_def]
  exact fun x ↦ (h.isLCAt x).isSemilocallyNConnectedAt hn

/-- Positive-dimensional Euclidean unit spheres `S^{d+1}` are path-connected. -/
scoped instance instPathConnectedSpaceSphereSucc (d : ℕ) :
    PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) := by
  refine pathConnectedSpace_iff_univ.mpr ?_
  rw [← Set.image_univ_of_surjective (TauCeti.cubeToSphere_surjective (n := d + 1))]
  exact isPathConnected_univ.image (TauCeti.cubeToSphere (d + 1)).continuous

/-- Every Euclidean unit sphere `S^d` (`d ≥ 0`) is $LC^\infty$. -/
theorem isLC_top_sphere (d : ℕ) :
    IsLC ⊤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have := (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))).stronglyLocallyContractibleSpace
  have hslc : StronglyLocallyContractibleSpace
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    ChartedSpace.stronglyLocallyContractibleSpace (EuclideanSpace ℝ (Fin d)) _
  exact isLC_top_of_locallyContractibleSpace hslc.locallyContractible

/-- Every Euclidean unit sphere `S^d` is semilocally `n`-connected for every `n : ℕ`. -/
theorem isSemilocallyNConnected_sphere (d n : ℕ) :
    IsSemilocallyNConnected n (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
  (isLC_top_sphere d).isSemilocallyNConnected le_top

/-- The unit circle `S¹` is semilocally `π_k`-trivial at its north pole `d₀` for every `k ≤ 1`. -/
theorem isSemilocallyPiTrivialAt_circle_northPole :
    ∀ k ≤ 1, IsSemilocallyPiTrivialAt k (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (TauCeti.sphereNorthPole 1) := by
  have h := isSemilocallyNConnected_sphere 1 1
  rw [isSemilocallyNConnected_def] at h
  exact isSemilocallyNConnectedAt_iff_forall_le.mp (h (TauCeti.sphereNorthPole 1))

/-- Disproof on `S¹` of the literal misprint `S^k → X` (in place of `S^k → U`) in the definition of
semilocal `n`-connectedness: although `S¹` is compact, paracompact, Hausdorff, path-connected,
$LC^\infty$, and semilocally `π_k`-trivial at `d₀` for all `k ≤ 1`, no open neighborhood `U` of
`d₀` makes every continuous map `S^k → S¹` (`k ≤ 1`) null-homotopic in `S¹`. -/
theorem not_exists_open_nhds_forall_sphere_to_space_nullhomotopic_circle :
    ¬ ∃ U : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      TauCeti.sphereNorthPole 1 ∈ U ∧ ∀ k ≤ 1,
        ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1), f.Nullhomotopic := by
  rintro ⟨_, -, h⟩
  exact TauCeti.not_contractibleSpace_sphere
    ((contractible_iff_id_nullhomotopic _).mpr (h 1 le_rfl (ContinuousMap.id _)))

end SemilocalConnectedness

/-! ### Spanier-group characterization of semilocal triviality (Remark 3.8) -/

section SemilocalCharacterization

variable {X : Type u} [TopologicalSpace X]

/-- If every `n`-sphere map into every member `U ∈ 𝒰` is null-homotopic in `X`, then
`relSpanierGroup n 𝒰 x₀ = ⊥`. -/
theorem relSpanierGroup_eq_bot_of_forall_mem_nullhomotopic (n : ℕ) [NeZero n] (𝒰 : OpenCover X)
    (x₀ : X) (h𝒰 : ∀ U ∈ 𝒰,
      ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, (U : Set X)),
        ((ContinuousMap.subtypeVal (s := (U : Set X))).comp f).Nullhomotopic) :
    relSpanierGroup n 𝒰 x₀ = ⊥ := by
  rw [eq_bot_iff, relSpanierGroup_def]
  refine iSup₂_le fun U hU ↦ iSup₂_le fun y₀ hy₀ ↦ iSup_le fun α g hg ↦ ?_
  obtain ⟨a, rfl⟩ := (mem_pathConjSubgroup_iff n α U hy₀).mp hg
  obtain ⟨p, rfl⟩ := Quotient.exists_rep a
  let subU : C((U : Set X), X) := ContinuousMap.subtypeVal (s := (U : Set X))
  have hsub : subU ⟨y₀, hy₀⟩ = y₀ := rfl
  let c : π_ n (U : Set X) ⟨y₀, hy₀⟩ := ⟦p⟧
  change pathConjugateEquiv n α (HomotopyGroup.mapHom subU hsub c) ∈ ⊥
  have hnull : (GenLoop.toSphere (GenLoop.map subU hsub p)).Nullhomotopic := by
    rw [GenLoop.toSphere_map subU hsub p]; exact h𝒰 U hU (GenLoop.toSphere p)
  have hmap1 : HomotopyGroup.mapHom subU hsub c = 1 :=
    (HomotopyGroup.mapHom_apply subU hsub c).trans ((HomotopyGroup.map_mk subU hsub p).trans
      ((HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere _).mpr hnull))
  rw [hmap1, map_one]
  exact Subgroup.one_mem ⊥

/-- If `X` is semilocally `π_n`-trivial (`n ≥ 1`), then `X` admits an open cover `𝒰` with
`relSpanierGroup n 𝒰 x₀ = ⊥`. -/
theorem exists_relSpanierGroup_eq_bot_of_isSemilocallyPiTrivial (n : ℕ) [NeZero n] (x₀ : X)
    (h : IsSemilocallyPiTrivial n X) : ∃ 𝒰 : OpenCover X, relSpanierGroup n 𝒰 x₀ = ⊥ := by
  rw [isSemilocallyPiTrivial_def] at h
  have hex : ∀ x : X, ∃ U : Opens X, x ∈ U ∧
      ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, (U : Set X)),
        ((ContinuousMap.subtypeVal (s := (U : Set X))).comp f).Nullhomotopic :=
    fun x ↦ by simpa only [isSemilocallyPiTrivialAt_def] using h x
  choose U_fam hxU hU_null using hex
  refine ⟨OpenCover.ofIndexed U_fam fun x ↦ ⟨x, hxU x⟩,
    relSpanierGroup_eq_bot_of_forall_mem_nullhomotopic n _ x₀ fun U hU ↦ ?_⟩
  obtain ⟨x, rfl⟩ := OpenCover.mem_ofIndexed_iff.mp hU
  exact hU_null x

/-- If `X` is semilocally `π_n`-trivial (`n ≥ 1`), then its `n`-th absolute Spanier group is
trivial. -/
theorem spanierGroup_eq_bot_of_isSemilocallyPiTrivial (n : ℕ) [NeZero n] (x₀ : X)
    (h : IsSemilocallyPiTrivial n X) : spanierGroup n X x₀ = ⊥ := by
  obtain ⟨𝒰, h𝒰⟩ := exists_relSpanierGroup_eq_bot_of_isSemilocallyPiTrivial n x₀ h
  exact eq_bot_iff.mpr ((spanierGroup_le_relSpanierGroup n 𝒰 x₀).trans h𝒰.le)

/-- On a path-connected space `X`, if `relSpanierGroup n 𝒰 x₀ = ⊥`, then `X` is semilocally
`π_n`-trivial. -/
theorem isSemilocallyPiTrivial_of_relSpanierGroup_eq_bot (n : ℕ) [NeZero n] [PathConnectedSpace X]
    {𝒰 : OpenCover X} {x₀ : X} (hbot : relSpanierGroup n 𝒰 x₀ = ⊥) :
    IsSemilocallyPiTrivial n X := by
  rw [isSemilocallyPiTrivial_def]
  intro x
  rw [isSemilocallyPiTrivialAt_def]
  obtain ⟨U, hU, hxU⟩ := 𝒰.exists_mem x
  refine ⟨U, hxU, fun f ↦ ?_⟩
  let y₀ : (U : Set X) := f (TauCeti.sphereNorthPole n)
  let α : Path x₀ y₀.1 := (PathConnectedSpace.joined x₀ y₀.1).somePath
  let p : Ω^ (Fin n) (U : Set X) y₀ := (GenLoop.sphereEquiv n (U : Set X) y₀).symm ⟨f, rfl⟩
  have hp_sph : GenLoop.toSphere p = f := (GenLoop.coe_sphereEquiv_apply p).symm.trans
    (congrArg Subtype.val ((GenLoop.sphereEquiv n (U : Set X) y₀).apply_symm_apply ⟨f, rfl⟩))
  let subU : C((U : Set X), X) := ContinuousMap.subtypeVal (s := (U : Set X))
  have hsub : subU ⟨y₀.1, y₀.2⟩ = y₀.1 := rfl
  let a : π_ n (U : Set X) ⟨y₀.1, y₀.2⟩ := ⟦p⟧
  have hmem : pathConjugateEquiv n α (HomotopyGroup.mapHom subU hsub a) ∈ relSpanierGroup n 𝒰 x₀ :=
    pathConjugateEquiv_mapHom_mem_relSpanierGroup n α hU y₀.2 a
  rw [hbot, Subgroup.mem_bot] at hmem
  have hmap1 : HomotopyGroup.mapHom subU hsub a = 1 :=
    (map_eq_one_iff (pathConjugateEquiv n α) (pathConjugateEquiv n α).injective).mp hmem
  let cX : π_ n X y₀.1 := ⟦GenLoop.map subU hsub p⟧
  have hmk1 : cX = 1 := (HomotopyGroup.map_mk subU hsub p).symm.trans
    ((HomotopyGroup.mapHom_apply subU hsub a).symm.trans hmap1)
  have hnull := (HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere _).mp hmk1
  rwa [GenLoop.toSphere_map subU hsub p, hp_sph] at hnull

/-- A path-connected space `X` is semilocally `π_n`-trivial (`n ≥ 1`) if and only if it admits an
open cover `𝒰` with `relSpanierGroup n 𝒰 x₀ = ⊥`. -/
theorem isSemilocallyPiTrivial_iff_exists_relSpanierGroup_eq_bot (n : ℕ) [NeZero n]
    [PathConnectedSpace X] (x₀ : X) :
    IsSemilocallyPiTrivial n X ↔ ∃ 𝒰 : OpenCover X, relSpanierGroup n 𝒰 x₀ = ⊥ :=
  ⟨exists_relSpanierGroup_eq_bot_of_isSemilocallyPiTrivial n x₀,
    fun ⟨_, h𝒰⟩ ↦ isSemilocallyPiTrivial_of_relSpanierGroup_eq_bot n h𝒰⟩

private theorem standardSuccSimplexBoundary_zero_eq_bot' :
    standardSuccSimplexBoundary 0 = (⊥ : AbstractSimplicialComplex (Fin 2)) :=
  toPreAbstractSimplicialComplex_injective <|
    (standardSuccSimplexBoundary_toPreAbstractSimplicialComplex 0).trans
      PreAbstractSimplicialComplex.simplexBoundary_univ_fin_two

private theorem eq_vertex_zero_or_one_of_boundaryZero'
    (z : Realization (standardSuccSimplexBoundary 0)) :
    z = vertex (standardSuccSimplexBoundary 0) 0 ∨
      z = vertex (standardSuccSimplexBoundary 0) 1 := by
  let hle : standardSuccSimplexBoundary 0 ≤ ⊥ := standardSuccSimplexBoundary_zero_eq_bot'.le
  let hge : (⊥ : AbstractSimplicialComplex (Fin 2)) ≤ standardSuccSimplexBoundary 0 :=
    standardSuccSimplexBoundary_zero_eq_bot'.ge
  let i : Fin 2 := realizationBotHomeomorph (realizationMap hle z)
  have hbot : realizationMap hle z = vertex ⊥ i :=
    realizationBotHomeomorph.injective (by simp [i])
  have hcomp := congrArg (realizationMap hge) hbot
  rw [realizationMap_vertex] at hcomp
  have hz : z = vertex (standardSuccSimplexBoundary 0) i := (Subtype.ext (by simp)).trans hcomp
  exact (Fin.exists_fin_two.mp ⟨i, rfl⟩).elim (fun hi ↦ Or.inl (hi ▸ hz)) fun hi ↦ Or.inr (hi ▸ hz)

/-- Every path-connected space is semilocally `π_0`-trivial. -/
theorem isSemilocallyPiTrivial_zero_of_pathConnectedSpace [PathConnectedSpace X] :
    IsSemilocallyPiTrivial 0 X := by
  rw [isSemilocallyPiTrivial_def]; intro x; rw [isSemilocallyPiTrivialAt_def]
  refine ⟨⊤, trivial, fun f ↦ ?_⟩
  let e := pointedSimplexBoundaryHomeomorphSphere 0
  let g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, X) :=
    (ContinuousMap.subtypeVal (s := (⊤ : Set X))).comp f
  let gB : C(Realization (standardSuccSimplexBoundary 0), X) :=
    g.comp (e : C(Realization (standardSuccSimplexBoundary 0),
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1))
  let v₀ := vertex (standardSuccSimplexBoundary 0) 0
  let v₁ := vertex (standardSuccSimplexBoundary 0) 1
  let γ : Path (gB v₀) (gB v₁) := (PathConnectedSpace.joined (gB v₀) (gB v₁)).somePath
  let T : AbstractSimplicialComplex (Fin 2) := ⊤
  let G : C(Realization T, X) :=
    ⟨γ ∘ realizationOneSimplexHomeomorphUnitInterval,
      γ.continuous.comp realizationOneSimplexHomeomorphUnitInterval.continuous⟩
  have hG_ext : G.comp (realizationContinuousMap
      (le_top : standardSuccSimplexBoundary 0 ≤ T)) = gB := by
    ext z
    rcases eq_vertex_zero_or_one_of_boundaryZero' z with rfl | rfl <;> simp [G, T, v₀, v₁]
  let _ : ContractibleSpace (Realization T) := instContractibleSpaceRealizationStandardSimplex 1
  have hG_null : G.Nullhomotopic := (id_nullhomotopic (Realization T)).comp_right G
  have hgB_null : gB.Nullhomotopic := hG_ext ▸ hG_null.comp_left (realizationContinuousMap le_top)
  have hg_eq : g = gB.comp (e.symm :
      C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
        Realization (standardSuccSimplexBoundary 0))) := by ext z; simp [gB, e]
  change g.Nullhomotopic; rw [hg_eq]; exact hgB_null.comp_left _

/-- A path-connected space `X` is semilocally `n`-connected if and only if it admits an open cover
`𝒰` such that `relSpanierGroup k 𝒰 x₀ = ⊥` for all `1 ≤ k ≤ n`. -/
theorem isSemilocallyNConnected_iff_exists_forall_relSpanierGroup_eq_bot {n : ℕ}
    [PathConnectedSpace X] (x₀ : X) :
    IsSemilocallyNConnected n X ↔
      ∃ 𝒰 : OpenCover X, ∀ (k : ℕ) [NeZero k], k ≤ n → relSpanierGroup k 𝒰 x₀ = ⊥ := by
  refine ⟨fun h ↦ ?_, fun ⟨𝒰, h𝒰⟩ ↦ isSemilocallyNConnected_iff_forall_le.mpr fun k hk ↦ ?_⟩
  · rw [isSemilocallyNConnected_def] at h
    have hex : ∀ x : X, ∃ U : Opens X, x ∈ U ∧ ∀ k ≤ n,
        ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, (U : Set X)),
          ((ContinuousMap.subtypeVal (s := (U : Set X))).comp f).Nullhomotopic :=
      fun x ↦ by simpa only [isSemilocallyNConnectedAt_def] using h x
    choose U_fam hxU hU_null using hex
    refine ⟨OpenCover.ofIndexed U_fam fun x ↦ ⟨x, hxU x⟩, fun k _ hk ↦
      relSpanierGroup_eq_bot_of_forall_mem_nullhomotopic k _ x₀ fun U hU ↦ ?_⟩
    obtain ⟨x, rfl⟩ := OpenCover.mem_ofIndexed_iff.mp hU
    exact hU_null x k hk
  · rcases k with _ | d
    · exact isSemilocallyPiTrivial_zero_of_pathConnectedSpace
    · exact isSemilocallyPiTrivial_of_relSpanierGroup_eq_bot (d + 1) (h𝒰 (d + 1) hk)

end SemilocalCharacterization

/-! ### Open-star refinement and first inclusion -/

section FirstInclusion

variable {X : Type u} [TopologicalSpace X] {x₀ : X}

/-- Pulling back the open-star cover of `|N(𝒰)|` along a pointed canonical map `p` yields an open
cover refining `𝒰`. -/
theorem openStarCover_comap_refines_of_isCanonicalMap (𝒰 : PointedOpenCover X x₀)
    {p : C(X, Realization 𝒰.nerve)} (hp : 𝒰.IsCanonicalMap p) :
    ((openStarCover 𝒰.nerve).comap p).Refines 𝒰.toOpenCover := by
  rw [OpenCover.refines_def]
  intro W hW
  obtain ⟨S, hS, rfl⟩ := OpenCover.mem_comap_iff.mp hW
  obtain ⟨v, rfl⟩ := (mem_openStarCover_iff 𝒰.nerve).mp hS
  exact ⟨v.1, v.2.1, (PointedOpenCover.isCanonicalMap_def.mp hp).1 v⟩

/-- The relative Spanier group of `(openStarCover 𝒰.nerve).comap p` lies in `ker(p_#)` for every
pointed canonical map `p`. -/
theorem relSpanierGroup_openStarCover_comap_le_ker_isCanonicalMap (n : ℕ) [NeZero n]
    (𝒰 : PointedOpenCover X x₀) {p : C(X, Realization 𝒰.nerve)} (hp : 𝒰.IsCanonicalMap p) :
    relSpanierGroup n ((openStarCover 𝒰.nerve).comap p) x₀ ≤
      (HomotopyGroup.mapHom p hp.map_basepoint).ker := by
  rw [relSpanierGroup_def]
  refine iSup₂_le fun W hW ↦ iSup₂_le fun y₀ hy₀ ↦ iSup_le fun α g hg ↦ ?_
  obtain ⟨S, hS, rfl⟩ := OpenCover.mem_comap_iff.mp hW
  obtain ⟨v, rfl⟩ := (mem_openStarCover_iff 𝒰.nerve).mp hS
  let V : Opens X := (⟨𝒰.nerve.openStarRealization v, 𝒰.nerve.isOpen_openStarRealization v⟩ :
    Opens (Realization 𝒰.nerve)).comap p
  obtain ⟨a, rfl⟩ := (mem_pathConjSubgroup_iff n α V hy₀).mp hg
  obtain ⟨γ, rfl⟩ := Quotient.exists_rep a
  let c : π_ n (V : Set X) ⟨y₀, hy₀⟩ := ⟦γ⟧
  rw [MonoidHom.mem_ker, mapHom_pathConjugateEquiv]
  let pV : C((V : Set X), Realization 𝒰.nerve) :=
    p.comp (ContinuousMap.subtypeVal (s := (V : Set X)))
  have hpV : pV ⟨y₀, hy₀⟩ = p y₀ := rfl
  have hcomp : HomotopyGroup.mapHom p (rfl : p y₀ = p y₀)
      (HomotopyGroup.mapHom (x := (⟨y₀, hy₀⟩ : (V : Set X))) (y := y₀)
        (ContinuousMap.subtypeVal (s := (V : Set X))) rfl c) = HomotopyGroup.mapHom pV hpV c :=
    DFunLike.congr_fun
      (HomotopyGroup.mapHom_comp (N := Fin n) (x := (⟨y₀, hy₀⟩ : (V : Set X))) (y := y₀)
        (z := p y₀) p rfl (ContinuousMap.subtypeVal (s := (V : Set X))) rfl) c
  rw [hcomp]
  let r₁ : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, Realization 𝒰.nerve) :=
    GenLoop.toSphere (GenLoop.map pV hpV γ)
  let r₂ : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, Realization 𝒰.nerve) :=
    ContinuousMap.const _ (vertex 𝒰.nerve v)
  have hr₁_star : ∀ q, v ∈ (r₁ q).1.support := fun q ↦ by
    refine (𝒰.nerve.mem_openStarRealization_iff_mem_support).mp ?_
    have heq := DFunLike.congr_fun (GenLoop.toSphere_map pV hpV γ) q
    change r₁ q ∈ 𝒰.nerve.openStarRealization v
    rw [heq]; exact (GenLoop.toSphere γ q).2
  have hnull : r₁.Nullhomotopic := ⟨vertex 𝒰.nerve v,
    ⟨compactStraightLineHomotopy r₁ r₂ fun q _ _ ↦
      ⟨(r₁ q).1.support, support_mem 𝒰.nerve (r₁ q), fun b hb ↦ by
        rcases hb with hb₁ | hb₂
        · exact hb₁
        · simp only [r₂, ContinuousMap.const_apply, support_vertex, Finset.mem_singleton] at hb₂
          exact hb₂ ▸ hr₁_star q⟩⟩⟩
  have hmap1 : HomotopyGroup.mapHom pV hpV c = 1 :=
    (HomotopyGroup.mapHom_apply pV hpV c).trans ((HomotopyGroup.map_mk pV hpV γ).trans
      ((HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere _).mpr hnull))
  rw [hmap1, map_one]

/-- For every pointed open cover `𝒰` of `(X, x₀)` and pointed canonical map
`p : C(X, |N(𝒰)|)`, there exists an open cover `𝒱` refining `𝒰` such that
`relSpanierGroup n 𝒱 x₀ ≤ ker(p_#)`. -/
theorem exists_refines_relSpanierGroup_le_ker_isCanonicalMap (n : ℕ) [NeZero n]
    (𝒰 : PointedOpenCover X x₀) {p : C(X, Realization 𝒰.nerve)} (hp : 𝒰.IsCanonicalMap p) :
    ∃ 𝒱 : OpenCover X, 𝒱.Refines 𝒰.toOpenCover ∧
      relSpanierGroup n 𝒱 x₀ ≤ (HomotopyGroup.mapHom p hp.map_basepoint).ker :=
  ⟨(openStarCover 𝒰.nerve).comap p, openStarCover_comap_refines_of_isCanonicalMap 𝒰 hp,
    relSpanierGroup_openStarCover_comap_le_ker_isCanonicalMap n 𝒰 hp⟩

/-- For every normal pointed open cover `𝒰` of `(X, x₀)`, there exists an open cover `𝒱` refining
`𝒰` such that `relSpanierGroup n 𝒱 x₀ ≤ ker(p_{𝒰#})`. -/
theorem exists_refines_relSpanierGroup_le_ker_canonicalHom (n : ℕ) [NeZero n]
    (𝒰 : PointedOpenCover X x₀) (h𝒰 : 𝒰.IsNormal) :
    ∃ 𝒱 : OpenCover X,
      𝒱.Refines 𝒰.toOpenCover ∧ relSpanierGroup n 𝒱 x₀ ≤ (𝒰.canonicalHom h𝒰 n).ker := by
  rw [PointedOpenCover.canonicalHom_def]
  exact exists_refines_relSpanierGroup_le_ker_isCanonicalMap n 𝒰
    h𝒰.isCanonicalMap_chooseCanonicalMap

end FirstInclusion

/-- For every pointed space `(X, x₀)` and every `n ≥ 1`, the `n`-th Spanier group is contained in
the `n`-th shape kernel: `π_n^{Sp}(X, x₀) ≤ ker(Ψ_n)`. -/
theorem spanierGroup_le_shapeKernel (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X]
    (x₀ : X) : spanierGroup n X x₀ ≤ shapeKernel n X x₀ := by
  intro α hα
  refine mem_shapeKernel_iff_forall_normal.mpr fun 𝒰 ↦ ?_
  obtain ⟨𝒱, -, h𝒱_ker⟩ := exists_refines_relSpanierGroup_le_ker_canonicalHom n 𝒰.1 𝒰.2
  exact MonoidHom.mem_ker.mp (h𝒱_ker (spanierGroup_le_relSpanierGroup n 𝒱 x₀ hα))

end Papers.arxiv_2208_06645
