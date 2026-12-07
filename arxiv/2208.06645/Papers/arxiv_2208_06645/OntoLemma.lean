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

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Papers.arxiv_2208_06645.CechShapeGroup
public import Papers.arxiv_2208_06645.IteratedSubdivision
public import Papers.arxiv_2208_06645.NerveCanonicalMap
public import Papers.arxiv_2208_06645.RecursiveExtension
public import Papers.arxiv_2208_06645.SimplicialApproximation
public import Papers.arxiv_2208_06645.SpanierDefs
public import Papers.arxiv_2208_06645.StarRefinement

import all Papers.arxiv_2208_06645.SpanierDefs
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.AlgebraicTopology.Sphere.Contractible
import TauCeti.Topology.Homotopy.HomotopyGroup.Homotopy

/-!
# Nerve-Projection Surjectivity, Higher Hawaiian Earrings, and Direct-Sum Limit Obstructions

Pointwise nerve-projection surjectivity on paracompact Hausdorff $LC^{n-1}$ spaces, the higher
Hawaiian earring spaces $\mathbb{E}_n$, and the direct-sum inverse-limit non-surjectivity
obstruction from Aceti–Brazas (`arXiv:2208.06645v2`):

- For $n \ge 1$, a paracompact Hausdorff $LC^{n-1}$ space $X$, $y \in \check{\pi}_n(X, x_0)$, and
  $(\mathcal{U}, U_0) \in \Lambda$, there exists $g \in \pi_n(X, x_0)$ with
  $p_{\mathcal{U}\#}(g) = \mathrm{proj}_{\mathcal{U}}(y)$
  (`exists_canonicalHom_eq_shapeHomotopyProj`).
- The $n$-dimensional Hawaiian earring space $\mathbb{E}_n \subseteq \mathbb{R}^{n+1}$
  (`HawaiianEarring`), its compactness, path-connectedness for $n \ge 1$, pointed sphere inclusions
  and retractions (`hawaiianEarringIncl`, `hawaiianEarringRetract`), failure of semilocal
  $\pi_n$-triviality at the origin (`not_isSemilocallyPiTrivialAt_hawaiianEarring`), and
  nontriviality of $\pi_n^{\mathrm{Sp}}(\mathcal{U}, \mathbf{o})$ for every open cover
  (`relSpanierGroup_hawaiianEarring_ne_bot`).
- The direct-sum pigeonhole obstruction (`not_exists_finsupp_mapDomain_eq_single`,
  `finite_setOf_eq_of_not_exists_forall_eq`, `directSum_inverseLimit_not_surjective`) and its
  free-group truncation realization (`exists_freeGroup_directSum_inverseLimit_witness`).

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2208_06645`:

- `exists_canonicalHom_eq_shapeHomotopyProj`: pointwise surjectivity of canonical nerve
  homomorphisms onto coordinates of $\check{\pi}_n(X, x_0)$ on paracompact Hausdorff $LC^{n-1}$
  spaces.
- `hawaiianEarringSet`, `zero_mem_hawaiianSphere`, `HawaiianEarring`, `hawaiianEarringOrigin`,
  `isCompact_hawaiianEarringSet`, `hawaiianEarringIncl`, `hawaiianEarringRetract`,
  `not_isSemilocallyPiTrivialAt_hawaiianEarring`, `relSpanierGroup_hawaiianEarring_ne_bot`: the
  $n$-dimensional Hawaiian earring space and its Spanier-group and semilocal $\pi_n$-nontriviality
  properties.
- `finsupp_single_mapDomain_step`, `not_exists_finsupp_mapDomain_eq_single`,
  `finite_setOf_eq_of_not_exists_forall_eq`, `directSum_inverseLimit_not_surjective`,
  `exists_freeGroup_directSum_inverseLimit_witness`: direct-sum projective-limit non-surjectivity
  and its free-group truncation realization.

## Source correspondence

- `Revised_arxiv_Spanier_Group_Manuscript.tex` (`arXiv:2208.06645v2`,
  Section 3, line 365; Section 6, , lines 525–545; Section 7,
  , lines 570–576).

## Formalization Notes

- In  (line 526), `\check{\pi}_1(X, x_0)` and `\pi_n(X, x)` are typographical
  for `\check{\pi}_n(X, x_0)` and `\pi_n(X, x_0)` (lines 530–545, 550).
- In  (line 575), `\sum_{\beta \in \pi_1(X)} n_\beta` and
  `y_j \in \pi_n(X)` are typographical for `\sum_{\beta \in \pi_1(X)} m_\beta` and
  `y_j \in \pi_n(X_j)`.
-/

public section

noncomputable section

open Set Filter TopologicalSpace AbstractSimplicialComplex
open scoped Topology Topology.Homotopy RealInnerProductSpace

universe u v

namespace Papers.arxiv_2208_06645

/-! ### Coordinate-wise nerve-projection surjectivity -/

section OntoLemma

private theorem isPure_standardSuccSimplexBoundary (n : ℕ) :
    (standardSuccSimplexBoundary n).toPreAbstractSimplicialComplex.IsPure n := by
  rw [standardSuccSimplexBoundary_toPreAbstractSimplicialComplex]
  exact PreAbstractSimplicialComplex.isPure_simplexBoundary (by simp)

private theorem isBarycentricStarRefinement_of_refines {X : Type u} [TopologicalSpace X]
    {𝒜 ℬ 𝒞 : OpenCover X} (hAB : 𝒜.IsBarycentricStarRefinement ℬ) (hBC : ℬ.Refines 𝒞) :
    𝒜.IsBarycentricStarRefinement 𝒞 := by
  refine ⟨hAB.refines.trans hBC, fun x ↦ ?_⟩
  obtain ⟨B, hB, hsub⟩ := hAB.exists_star_singleton_subset x
  obtain ⟨C, hC, hBC_sub⟩ := hBC.exists_subset hB
  exact ⟨C, hC, hsub.trans hBC_sub⟩

private theorem refines_last_of_cover_chain {X : Type u} [TopologicalSpace X] {r : ℕ}
    (W : Fin (r + 1) → OpenCover X) (V : Fin r → OpenCover X)
    (hV : ∀ j : Fin r, (V j).IsBarycentricStarRefinement (W j.succ))
    (hW : ∀ j : Fin r, (W j.castSucc).IsNBarycentricStarRefinement (j.1 : ℕ∞) (V j)) :
    ∀ i : Fin (r + 1), (W i).Refines (W (Fin.last r)) := by
  induction r with
  | zero => exact fun i ↦ Fin.eq_zero i ▸ OpenCover.Refines.refl _
  | succ r ih =>
    let W' : Fin (r + 1) → OpenCover X := fun k ↦ W k.castSucc
    let V' : Fin r → OpenCover X := fun k ↦ V k.castSucc
    have hV' : ∀ k : Fin r, (V' k).IsBarycentricStarRefinement (W' k.succ) := fun k ↦ by
      simpa only [W', V', Fin.castSucc_succ] using hV k.castSucc
    have hlast_step : (W (Fin.last r).castSucc).Refines (W (Fin.last (r + 1))) :=
      (hW (Fin.last r)).refines.trans
        (by simpa only [Fin.succ_last] using (hV (Fin.last r)).refines)
    exact Fin.lastCases (OpenCover.Refines.refl _)
      fun k ↦ (ih W' V' hV' (fun k ↦ hW k.castSucc) k).trans hlast_step

private theorem isStarRefinement_of_cover_chain {n : ℕ} [NeZero n] {X : Type u}
    [TopologicalSpace X] {𝒱 𝒲 : OpenCover X}
    (W : Fin (n + 1) → OpenCover X) (V : Fin n → OpenCover X) (hW_last : W (Fin.last n) = 𝒲)
    (hV : ∀ j : Fin n, (V j).IsBarycentricStarRefinement (W j.succ))
    (hW : ∀ j : Fin n, (W j.castSucc).IsNBarycentricStarRefinement (j.1 : ℕ∞) (V j))
    (h𝒱 : 𝒱.IsBarycentricStarRefinement (W 0)) : 𝒱.IsStarRefinement 𝒲 := by
  let j₀ : Fin n := ⟨0, NeZero.pos n⟩
  have hV0_W : (V j₀).Refines 𝒲 :=
    hW_last ▸ (hV j₀).refines.trans (refines_last_of_cover_chain W V hV hW j₀.succ)
  exact h𝒱.isStarRefinement_trans
    (isBarycentricStarRefinement_of_refines (hW j₀).isBarycentricStarRefinement hV0_W)

private theorem exists_star_nerveMap {X : Type u} [TopologicalSpace X]
    {𝒱 𝒲 : OpenCover X} (h : 𝒱.IsStarRefinement 𝒲) :
    ∃ p : 𝒱.NerveVertex → 𝒲.NerveVertex,
      ∀ v : 𝒱.NerveVertex, 𝒱.star (v.1 : Set X) ⊆ ((p v).1 : Set X) := by
  have hex : ∀ v : 𝒱.NerveVertex,
      ∃ w : 𝒲.NerveVertex, 𝒱.star (v.1 : Set X) ⊆ (w.1 : Set X) := fun v ↦ by
    obtain ⟨W, hW, hsub⟩ := h v.2.1
    exact ⟨⟨W, hW, v.2.2.mono ((𝒱.subset_star (v.1 : Set X)).trans hsub)⟩, hsub⟩
  exact ⟨fun v ↦ (hex v).choose, fun v ↦ (hex v).choose_spec⟩

private theorem exists_star_canonical_nerveMap {X : Type u} [TopologicalSpace X] {x₀ : X}
    {𝒰 : PointedOpenCover X x₀} {p_𝒰 : C(X, Realization 𝒰.nerve)} {𝒲 : OpenCover X}
    (hW : 𝒲.IsStarRefinement ((openStarCover 𝒰.nerve).comap p_𝒰)) :
    ∃ q : 𝒲.NerveVertex → 𝒰.toOpenCover.NerveVertex,
      ∀ w : 𝒲.NerveVertex,
        𝒲.star (w.1 : Set X) ⊆ p_𝒰 ⁻¹' 𝒰.nerve.openStarRealization (q w) := by
  have hex : ∀ w : 𝒲.NerveVertex, ∃ u : 𝒰.toOpenCover.NerveVertex,
      𝒲.star (w.1 : Set X) ⊆ p_𝒰 ⁻¹' 𝒰.nerve.openStarRealization u := fun w ↦ by
    obtain ⟨U', hU', hsub⟩ := hW w.2.1
    obtain ⟨S, hS, rfl⟩ := OpenCover.mem_comap_iff.mp hU'
    obtain ⟨u, rfl⟩ := (mem_openStarCover_iff 𝒰.nerve).mp hS
    exact ⟨u, hsub⟩
  exact ⟨fun w ↦ (hex w).choose, fun w ↦ (hex w).choose_spec⟩

private theorem isNerveProjection_comp_starMaps {X : Type u} [TopologicalSpace X] {x₀ : X}
    {𝒱_pt 𝒰 : PointedOpenCover X x₀} {𝒲 : OpenCover X}
    {p_𝒰 : C(X, Realization 𝒰.nerve)} (hp_𝒰 : 𝒰.IsCanonicalMap p_𝒰)
    {p : 𝒱_pt.toOpenCover.NerveVertex → 𝒲.NerveVertex}
    (hp : ∀ v : 𝒱_pt.toOpenCover.NerveVertex,
      𝒱_pt.toOpenCover.star (v.1 : Set X) ⊆ ((p v).1 : Set X))
    {q : 𝒲.NerveVertex → 𝒰.toOpenCover.NerveVertex}
    (hq : ∀ w : 𝒲.NerveVertex,
      𝒲.star (w.1 : Set X) ⊆ p_𝒰 ⁻¹' 𝒰.nerve.openStarRealization (q w)) :
    PointedOpenCover.IsNerveProjection 𝒱_pt 𝒰 (q ∘ p) := by
  have hpre : ∀ v : 𝒱_pt.toOpenCover.NerveVertex,
      (v.1 : Set X) ⊆ p_𝒰 ⁻¹' 𝒰.nerve.openStarRealization (q (p v)) := fun v ↦
    (𝒱_pt.toOpenCover.subset_star (v.1 : Set X)).trans <|
      (hp v).trans <| (𝒲.subset_star ((p v).1 : Set X)).trans (hq (p v))
  have hp_sub := (PointedOpenCover.isCanonicalMap_def.mp hp_𝒰).1
  rw [PointedOpenCover.isNerveProjection_def]
  refine ⟨fun v ↦ (hpre v).trans (hp_sub (q (p v))), ?_⟩
  have hbase_mem : x₀ ∈ (𝒱_pt.baseNerveVertex : Opens X) := by
    rw [PointedOpenCover.coe_baseNerveVertex]; exact 𝒱_pt.basepoint_mem
  have hx₀ : p_𝒰 x₀ ∈ 𝒰.nerve.openStarRealization (q (p 𝒱_pt.baseNerveVertex)) :=
    hpre 𝒱_pt.baseNerveVertex hbase_mem
  rw [hp_𝒰.map_basepoint, PointedOpenCover.baseVertex_def,
    mem_openStarRealization_iff_mem_support, support_vertex, Finset.mem_singleton] at hx₀
  exact hx₀

private abbrev pointedZeroSkeleton {ι : Type*} (K : AbstractSimplicialComplex ι) (v₀ : ι) :
    AbstractSimplicialComplex ι :=
  supSkeleton K (PreAbstractSimplicialComplex.simplex {v₀})
    (PreAbstractSimplicialComplex.simplex_le_iff.mpr fun _ ↦ K.singleton_mem v₀) 0

private theorem pointedZeroSkeleton_le_bot {ι : Type*} (K : AbstractSimplicialComplex ι) (v₀ : ι) :
    pointedZeroSkeleton K v₀ ≤ (⊥ : AbstractSimplicialComplex ι) := by
  intro σ hσ
  rcases mem_supSkeleton_iff.mp hσ with hsimp | ⟨hσK, hcard⟩
  · obtain ⟨hne, hsub⟩ := PreAbstractSimplicialComplex.mem_simplex.mp hsimp
    exact hne.subset_singleton_iff.mp hsub ▸ (⊥ : AbstractSimplicialComplex ι).singleton_mem v₀
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp
      (le_antisymm hcard (Finset.one_le_card.mpr (K.isRelLowerSet_faces.prop_of_mem hσK)))
    exact (⊥ : AbstractSimplicialComplex ι).singleton_mem a

private def zeroSkeletonContinuousMap {ι : Type*} {X : Type u} [TopologicalSpace X]
    (K : AbstractSimplicialComplex ι) (v₀ : ι) (gVert : ι → X) :
    C(Realization (pointedZeroSkeleton K v₀), X) :=
  let hle := pointedZeroSkeleton_le_bot K v₀
  ⟨(fun y ↦ gVert (Classical.choose (vertex_bot_surjective y))) ∘ realizationMap hle,
    continuous_of_discreteTopology.comp (continuous_realizationMap hle)⟩

private theorem zeroSkeletonContinuousMap_vertex {ι : Type*} {X : Type u} [TopologicalSpace X]
    (K : AbstractSimplicialComplex ι) (v₀ a : ι) (gVert : ι → X) :
    zeroSkeletonContinuousMap K v₀ gVert (vertex (pointedZeroSkeleton K v₀) a) = gVert a := by
  let hle := pointedZeroSkeleton_le_bot K v₀
  change gVert (Classical.choose (vertex_bot_surjective (realizationMap hle (vertex _ a)))) =
    gVert a
  rw [realizationMap_vertex]
  exact congrArg gVert (vertex_injective _
    (Classical.choose_spec (vertex_bot_surjective (vertex (⊥ : AbstractSimplicialComplex ι) a))))

private theorem exists_vertex_of_zeroSkeleton {ι : Type*} {X : Type u} [TopologicalSpace X]
    (K : AbstractSimplicialComplex ι) (v₀ : ι) (gVert : ι → X)
    (z : Realization (pointedZeroSkeleton K v₀)) :
    ∃ a : ι, z.1.support = {a} ∧ zeroSkeletonContinuousMap K v₀ gVert z = gVert a := by
  let hle := pointedZeroSkeleton_le_bot K v₀
  let a : ι := Classical.choose (vertex_bot_surjective (realizationMap hle z))
  have ha := Classical.choose_spec (vertex_bot_surjective (realizationMap hle z))
  have hz_eq : z = vertex _ a :=
    realizationMap_injective hle (ha.symm.trans (realizationMap_vertex hle a).symm)
  exact ⟨a, by rw [hz_eq, support_vertex], by rw [hz_eq, zeroSkeletonContinuousMap_vertex]⟩

private theorem isStarApproximation_canonical_comp {ι : Type*} {X : Type u} [TopologicalSpace X]
    {x₀ : X} {K : AbstractSimplicialComplex ι} {n : ℕ}
    (hPure : K.toPreAbstractSimplicialComplex.IsPure n)
    {𝒱 𝒲 : OpenCover X} {𝒰 : PointedOpenCover X x₀} {p_𝒰 : C(X, Realization 𝒰.nerve)}
    {p : 𝒱.NerveVertex → 𝒲.NerveVertex}
    (hp : ∀ v : 𝒱.NerveVertex, 𝒱.star (v.1 : Set X) ⊆ ((p v).1 : Set X))
    {q : 𝒲.NerveVertex → 𝒰.toOpenCover.NerveVertex}
    (hq : ∀ w : 𝒲.NerveVertex,
      𝒲.star (w.1 : Set X) ⊆ p_𝒰 ⁻¹' 𝒰.nerve.openStarRealization (q w))
    {ψ : ι → 𝒱.NerveVertex} {g_m : C(Realization K, X)}
    (hg_vert : ∀ a : ι, g_m (vertex K a) ∈ ((ψ a).1 : Set X))
    (hg_cov : ∀ σ ∈ K, σ.card = n + 1 →
      ∃ W ∈ 𝒲, ∀ z : Realization K, z.1.support ⊆ σ → g_m z ∈ W) :
    IsStarApproximation (p_𝒰.comp g_m) ((q ∘ p) ∘ ψ) := by
  rw [isStarApproximation_iff]
  intro a₀ x hx
  have ha₀_supp : a₀ ∈ x.1.support := (K.mem_openStarRealization_iff_mem_support).mp hx
  obtain ⟨σ, hσK, hx_σ, hσ_card⟩ := hPure.exists_coface (support_mem K x)
  obtain ⟨W_σ, hW_σ, hW_map⟩ := hg_cov σ hσK hσ_card
  have hga₀_W : g_m (vertex K a₀) ∈ W_σ := hW_map (vertex K a₀) (by
    rw [support_vertex]; exact Finset.singleton_subset_iff.mpr (hx_σ ha₀_supp))
  let w₀ : 𝒲.NerveVertex := p (ψ a₀)
  have hga₀_w₀ : g_m (vertex K a₀) ∈ (w₀.1 : Set X) :=
    hp (ψ a₀) (𝒱.subset_star ((ψ a₀).1 : Set X) (hg_vert a₀))
  exact hq w₀ (OpenCover.subset_star_of_mem hW_σ ⟨g_m (vertex K a₀), hga₀_w₀, hga₀_W⟩
    (hW_map x hx_σ))

private abbrev subdivBoundary (n m : ℕ) :=
  iteratedBarycentricSubdivision (standardSuccSimplexBoundary n) m

private theorem homotopicRel_boundary_of_starApproximation {n m : ℕ} {X : Type u}
    [TopologicalSpace X] {x₀ : X} {𝒱_pt 𝒰 : PointedOpenCover X x₀}
    {p_𝒰 : C(X, Realization 𝒰.nerve)} (hp_𝒰 : 𝒰.IsCanonicalMap p_𝒰)
    {F_vert : 𝒱_pt.toOpenCover.NerveVertex → 𝒰.toOpenCover.NerveVertex}
    (hF_proj : PointedOpenCover.IsNerveProjection 𝒱_pt 𝒰 F_vert)
    {f_𝒱 : C(Realization (standardSuccSimplexBoundary n), Realization 𝒱_pt.nerve)}
    (hf_𝒱 : f_𝒱 (standardSuccSimplexBoundaryOrigin n) = 𝒱_pt.baseVertex)
    {ψ : iteratedSubdivisionVertex (standardSuccSimplexBoundary n) m →
      𝒱_pt.toOpenCover.NerveVertex}
    (hψ_approx : IsStarApproximation (f_𝒱.comp
      (iteratedBarycentricSubdivisionHomeomorph (standardSuccSimplexBoundary n) m :
        C(Realization (subdivBoundary n m), Realization (standardSuccSimplexBoundary n)))) ψ)
    {g_m : C(Realization (subdivBoundary n m), X)}
    (hg_m_base : g_m (vertex (subdivBoundary n m)
      (iteratedSingletonVertex (standardSuccSimplexBoundary n) m 0)) = x₀)
    (hF_approx : IsStarApproximation (p_𝒰.comp g_m) (F_vert ∘ ψ)) :
    ContinuousMap.HomotopicRel (p_𝒰.comp (g_m.comp
      ((iteratedBarycentricSubdivisionHomeomorph (standardSuccSimplexBoundary n) m).symm :
        C(Realization (standardSuccSimplexBoundary n), Realization (subdivBoundary n m)))))
      (hF_proj.realizationMap.comp f_𝒱) {standardSuccSimplexBoundaryOrigin n} := by
  classical
  let B := standardSuccSimplexBoundary n
  let K := subdivBoundary n m
  let homeo_m := iteratedBarycentricSubdivisionHomeomorph B m
  let o_m := iteratedSingletonVertex B m 0
  have hpg_base : (p_𝒰.comp g_m) (vertex K o_m) = vertex 𝒰.nerve 𝒰.baseNerveVertex := by
    rw [ContinuousMap.comp_apply, hg_m_base, hp_𝒰.map_basepoint, PointedOpenCover.baseVertex_def]
  have hf_homeo_base : (f_𝒱.comp (homeo_m : C(Realization K, Realization B))) (vertex K o_m) =
      vertex 𝒱_pt.nerve 𝒱_pt.baseNerveVertex := by
    rw [ContinuousMap.comp_apply, ContinuousMap.coe_ofClass,
      iteratedBarycentricSubdivisionHomeomorph_vertex, ← PointedOpenCover.baseVertex_def]
    exact hf_𝒱
  have hmap_eq : hF_approx.simplicialMap.realizationMap =
      hF_proj.realizationMap.comp hψ_approx.simplicialMap.realizationMap :=
    ContinuousMap.ext fun z ↦ Subtype.ext <| by
      rw [ContinuousMap.comp_apply, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
        hF_approx.coe_simplicialMap, hF_proj.realizationMap_val,
        PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
        hψ_approx.coe_simplicialMap, Finsupp.mapDomain_comp]
  let H₁ := hF_approx.homotopyRelVertex hpg_base
  let H₂_raw := (hψ_approx.homotopyRelVertex hf_homeo_base).symm
  let H₂ : (hF_proj.realizationMap.comp hψ_approx.simplicialMap.realizationMap).HomotopyRel
      (hF_proj.realizationMap.comp (f_𝒱.comp (homeo_m : C(Realization K, Realization B))))
      {vertex K o_m} :=
    { toFun := fun tx ↦ hF_proj.realizationMap (H₂_raw tx)
      continuous_toFun := hF_proj.realizationMap.continuous.comp H₂_raw.continuous
      map_zero_left := fun x ↦ congrArg hF_proj.realizationMap (H₂_raw.apply_zero x)
      map_one_left := fun x ↦ congrArg hF_proj.realizationMap (H₂_raw.apply_one x)
      prop' := fun t x hx ↦ congrArg hF_proj.realizationMap (H₂_raw.prop' t x hx) }
  have h₁ : (p_𝒰.comp g_m).HomotopicRel
      (hF_proj.realizationMap.comp hψ_approx.simplicialMap.realizationMap) {vertex K o_m} := by
    rw [← hmap_eq]; exact ⟨H₁⟩
  obtain ⟨H_K⟩ := h₁.trans ⟨H₂⟩
  refine ⟨{
    toFun := fun tz ↦ H_K (tz.1, homeo_m.symm tz.2)
    continuous_toFun :=
      H_K.continuous.comp (continuous_fst.prodMk (homeo_m.symm.continuous.comp continuous_snd))
    map_zero_left := fun z ↦ H_K.apply_zero (homeo_m.symm z)
    map_one_left := fun z ↦ by
      have h1 := H_K.apply_one (homeo_m.symm z); simp [homeo_m] at h1 ⊢
    prop' := fun t z hz ↦ by
      change H_K (t, homeo_m.symm z) = p_𝒰 (g_m (homeo_m.symm z))
      have horig : homeo_m.symm (standardSuccSimplexBoundaryOrigin n) = vertex K o_m :=
        iteratedBarycentricSubdivisionHomeomorph_symm_vertex B m 0
      rw [mem_singleton_iff.mp hz, horig]
      exact H_K.prop' t (vertex K o_m) (mem_singleton _) }⟩

/-- On a paracompact Hausdorff $LC^{n-1}$ space $X$ ($n \ge 1$), every element
$y \in \check{\pi}_n(X, x_0)$ and every normal pointed open cover $(\mathcal{U}, U_0)$ of
$(X, x_0)$ admit an element $g \in \pi_n(X, x_0)$ whose image under $p_{\mathcal{U}\#}$ equals
the $\mathcal{U}$-coordinate projection of $y$. -/
theorem exists_canonicalHom_eq_shapeHomotopyProj (n : ℕ) [NeZero n]
    {X : Type u} [TopologicalSpace X] [ParacompactSpace X] [T2Space X]
    (hLC : IsLC ((n - 1 : ℕ) : ℕ∞) X) (x₀ : X)
    (y : ShapeHomotopyGroup n X x₀) (𝒰 : NormalPointedOpenCover X x₀) :
    ∃ g : π_ n X x₀, 𝒰.1.canonicalHom 𝒰.2 n g = shapeHomotopyProj n 𝒰 y := by
  classical
  let p_𝒰 : C(X, Realization 𝒰.1.nerve) := 𝒰.2.chooseCanonicalMap
  have hp_𝒰 : 𝒰.1.IsCanonicalMap p_𝒰 := 𝒰.2.isCanonicalMap_chooseCanonicalMap
  obtain ⟨𝒲, hW_star⟩ := ((openStarCover 𝒰.1.nerve).comap p_𝒰).exists_isStarRefinement
  obtain ⟨W_chain, V_chain, hW_last, hV_chain, hW_chain⟩ :=
    𝒲.exists_extension_cover_chain n hLC
  obtain ⟨𝒱, h𝒱_bstar⟩ := (W_chain 0).exists_isBarycentricStarRefinement
  have h𝒱_star : 𝒱.IsStarRefinement 𝒲 :=
    isStarRefinement_of_cover_chain W_chain V_chain hW_last hV_chain hW_chain h𝒱_bstar
  obtain ⟨V₀, hV₀, hx₀_V₀⟩ := 𝒱.exists_mem x₀
  let 𝒱_pt : PointedOpenCover X x₀ := ⟨𝒱, V₀, hV₀, hx₀_V₀⟩
  let 𝒱_norm : NormalPointedOpenCover X x₀ := 𝒱_pt.toNormal
  obtain ⟨p_WV, hp_WV⟩ := exists_star_nerveMap h𝒱_star
  obtain ⟨p_UW, hp_UW⟩ := exists_star_canonical_nerveMap hW_star
  have hF_proj : PointedOpenCover.IsNerveProjection 𝒱_pt 𝒰.1 (p_UW ∘ p_WV) :=
    isNerveProjection_comp_starMaps hp_𝒰 hp_WV hp_UW
  have href : 𝒱_norm.1.Refines 𝒰.1 := hF_proj.refines
  obtain ⟨f_𝒱, hf_𝒱, hf_𝒱_eq⟩ := exists_simplexBoundaryMap_of_pi (shapeHomotopyProj n 𝒱_norm y)
  have hf_𝒱_vert : f_𝒱 (vertex (standardSuccSimplexBoundary n) 0) =
      vertex 𝒱_pt.nerve 𝒱_pt.baseNerveVertex := by
    rw [← PointedOpenCover.baseVertex_def]; exact hf_𝒱
  obtain ⟨m, ψ, hψ_base, hψ_approx⟩ := exists_pointed_simplicialApproximation f_𝒱 hf_𝒱_vert
  let B := standardSuccSimplexBoundary n
  let K := iteratedBarycentricSubdivision B m
  let o_m := iteratedSingletonVertex B m 0
  have hPure : K.toPreAbstractSimplicialComplex.IsPure n :=
    isPure_iteratedBarycentricSubdivision B (isPure_standardSuccSimplexBoundary n) m
  let gVert : iteratedSubdivisionVertex B m → X :=
    fun a ↦ if a = o_m then x₀ else Classical.choose (ψ a).2.2
  have hgVert_mem : ∀ a, gVert a ∈ ((ψ a).1 : Set X) := fun a ↦ by
    dsimp only [gVert]; split_ifs with ha
    · subst ha; rw [hψ_base, PointedOpenCover.coe_baseNerveVertex]; exact hx₀_V₀
    · exact Classical.choose_spec (ψ a).2.2
  have hL : PreAbstractSimplicialComplex.simplex {o_m} ≤ K.toPreAbstractSimplicialComplex :=
    PreAbstractSimplicialComplex.simplex_le_iff.mpr fun _ ↦ K.singleton_mem o_m
  let g₀ := zeroSkeletonContinuousMap K o_m gVert
  have hg₀_cov : ∀ σ ∈ K, σ.card = n + 1 → ∃ U₀ ∈ W_chain 0,
      ∀ z : Realization (pointedZeroSkeleton K o_m), z.1.support ⊆ σ → g₀ z ∈ U₀ := by
    intro σ hσK _
    have hface : σ.image ψ ∈ 𝒱.nerve :=
      hψ_approx.coe_simplicialMap ▸ hψ_approx.simplicialMap.map_face hσK
    obtain ⟨-, x_σ, hx_σ⟩ := OpenCover.mem_nerve_iff.mp hface
    rw [mem_iInter₂] at hx_σ
    obtain ⟨U₀, hU₀, hstar_U₀⟩ := h𝒱_bstar.exists_star_singleton_subset x_σ
    refine ⟨U₀, hU₀, fun z hz_σ ↦ ?_⟩
    obtain ⟨a, ha_supp, hgz⟩ := exists_vertex_of_zeroSkeleton K o_m gVert z
    have ha_σ : a ∈ σ := hz_σ (ha_supp ▸ Finset.mem_singleton_self a)
    change zeroSkeletonContinuousMap K o_m gVert z ∈ U₀
    rw [hgz]
    exact hstar_U₀ (OpenCover.mem_star_singleton_iff.mpr
      ⟨(ψ a).1, (ψ a).2.1, hx_σ (ψ a) (Finset.mem_image_of_mem ψ ha_σ), hgVert_mem a⟩)
  obtain ⟨g_m, hg_m_ext, hg_m_cov⟩ :=
    exists_extension_realization_of_isPure hPure hL W_chain V_chain hV_chain hW_chain g₀ hg₀_cov
  have hg_m_vert : ∀ a, g_m (vertex K a) = gVert a := fun a ↦ by
    have h := DFunLike.congr_fun hg_m_ext (vertex (pointedZeroSkeleton K o_m) a)
    simpa only [g₀, ContinuousMap.comp_apply, coe_realizationContinuousMap,
      realizationMap_vertex, zeroSkeletonContinuousMap_vertex] using h
  have hg_m_base : g_m (vertex K o_m) = x₀ := by rw [hg_m_vert]; simp [gVert]
  have hg_m_W : ∀ σ ∈ K, σ.card = n + 1 →
      ∃ W ∈ 𝒲, ∀ z : Realization K, z.1.support ⊆ σ → g_m z ∈ W := hW_last ▸ hg_m_cov
  let homeo_m := iteratedBarycentricSubdivisionHomeomorph B m
  let g_bd : C(Realization B, X) := g_m.comp (homeo_m.symm : C(Realization B, Realization K))
  have hg_bd : g_bd (standardSuccSimplexBoundaryOrigin n) = x₀ := by
    change g_m (homeo_m.symm (vertex B 0)) = x₀
    rw [iteratedBarycentricSubdivisionHomeomorph_symm_vertex]; exact hg_m_base
  refine ⟨⟦genLoopOfSimplexBoundaryMap g_bd hg_bd⟧, ?_⟩
  rw [PointedOpenCover.canonicalHom_def,
    mapHom_mk_genLoopOfSimplexBoundaryMap p_𝒰 hp_𝒰.map_basepoint g_bd hg_bd,
    ← bondingHom_shapeHomotopyProj href y, PointedOpenCover.bondingHom_eq_mapHom href hF_proj,
    ← hf_𝒱_eq,
    mapHom_mk_genLoopOfSimplexBoundaryMap hF_proj.realizationMap hF_proj.realizationMap_baseVertex
      f_𝒱 hf_𝒱]
  exact (mk_genLoopOfSimplexBoundaryMap_eq_iff_homotopicRel _ _ _ _).mpr <|
    homotopicRel_boundary_of_starApproximation hp_𝒰 hF_proj hf_𝒱 hψ_approx hg_m_base
      (isStarApproximation_canonical_comp hPure hp_WV hp_UW
        (fun a ↦ (hg_m_vert a).symm ▸ hgVert_mem a) hg_m_W)

end OntoLemma

/-! ### Higher Hawaiian earring spaces $\mathbb{E}_n$ -/

section HawaiianEarring

private abbrev hawaiianSphere (n j : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  Metric.sphere (EuclideanSpace.single (0 : Fin (n + 1)) ((j + 1 : ℝ)⁻¹)) ((j + 1 : ℝ)⁻¹)

/-- The underlying subset of the $n$-dimensional Hawaiian earring space
$\mathbb{E}_n \subseteq \mathbb{R}^{n+1}$, formed by the origin together with the shrinking
$n$-spheres of radius $(j + 1)^{-1}$ centered at $((j + 1)^{-1}, 0, \dots, 0)$. -/
def hawaiianEarringSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {0} ∪ ⋃ j : ℕ, Metric.sphere
    (EuclideanSpace.single (0 : Fin (n + 1)) ((j + 1 : ℝ)⁻¹)) ((j + 1 : ℝ)⁻¹)

/-- Defining formula for `hawaiianEarringSet`. -/
theorem hawaiianEarringSet_def (n : ℕ) :
    hawaiianEarringSet n = {0} ∪ ⋃ j : ℕ, Metric.sphere
      (EuclideanSpace.single (0 : Fin (n + 1)) ((j + 1 : ℝ)⁻¹)) ((j + 1 : ℝ)⁻¹) := by
  rfl

/-- The origin $0 \in \mathbb{R}^{n+1}$ belongs to every constituent sphere of
`hawaiianEarringSet n`. -/
theorem zero_mem_hawaiianSphere (n j : ℕ) :
    (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      Metric.sphere (EuclideanSpace.single (0 : Fin (n + 1)) ((j + 1 : ℝ)⁻¹)) ((j + 1 : ℝ)⁻¹) := by
  rw [Metric.mem_sphere, dist_zero_left, PiLp.norm_single, Real.norm_of_nonneg (by positivity)]

/-- Because the origin already lies on every constituent sphere, `hawaiianEarringSet n` equals the
pure union of the shrinking $n$-spheres. -/
theorem hawaiianEarringSet_eq_iUnion (n : ℕ) :
    hawaiianEarringSet n = ⋃ j : ℕ, Metric.sphere
      (EuclideanSpace.single (0 : Fin (n + 1)) ((j + 1 : ℝ)⁻¹)) ((j + 1 : ℝ)⁻¹) := by
  rw [hawaiianEarringSet_def, union_eq_right, singleton_subset_iff]
  exact mem_iUnion.mpr ⟨0, zero_mem_hawaiianSphere n 0⟩

/-- The $n$-dimensional Hawaiian earring space $\mathbb{E}_n \subseteq \mathbb{R}^{n+1}$ equipped
with the Euclidean subspace topology. -/
abbrev HawaiianEarring (n : ℕ) : Type := ↥(hawaiianEarringSet n)

/-- The distinguished origin basepoint $\mathbf{o} = 0$ of `HawaiianEarring n`. -/
def hawaiianEarringOrigin (n : ℕ) : HawaiianEarring n := ⟨0, Or.inl (mem_singleton 0)⟩

@[simp]
theorem coe_hawaiianEarringOrigin (n : ℕ) :
    (hawaiianEarringOrigin n : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
  rfl

/-- `HawaiianEarring n` is inhabited by its origin basepoint. -/
instance instInhabitedHawaiianEarring (n : ℕ) : Inhabited (HawaiianEarring n) :=
  ⟨hawaiianEarringOrigin n⟩

private theorem mem_hawaiianSphere_iff_norm_sq {n j : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ hawaiianSphere n j ↔ ((j : ℝ) + 1) * ‖x‖ ^ 2 = 2 * x 0 := by
  let r : ℝ := ((j : ℝ) + 1)⁻¹
  have hr_pos : 0 < r := by positivity
  have hj_ne : (j : ℝ) + 1 ≠ 0 := by positivity
  let c : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (0 : Fin (n + 1)) r
  have hc_norm : ‖c‖ = r := by rw [PiLp.norm_single, Real.norm_of_nonneg hr_pos.le]
  have hinner : ⟪x, c⟫ = r * x 0 := by
    simpa [c] using EuclideanSpace.inner_single_right (0 : Fin (n + 1)) r x
  change dist x c = r ↔ _
  rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) hr_pos.le, norm_sub_sq_real, hc_norm, hinner]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : ‖x‖ ^ 2 = 2 * (r * x 0) := by linarith
    calc ((j : ℝ) + 1) * ‖x‖ ^ 2 = ((j : ℝ) + 1) * r * (2 * x 0) := by rw [h1]; ring
      _ = 2 * x 0 := by simp [r, mul_inv_cancel₀ hj_ne]
  · have h1 : ‖x‖ ^ 2 = r * (2 * x 0) :=
      calc ‖x‖ ^ 2 = r * (((j : ℝ) + 1) * ‖x‖ ^ 2) := by
            simp [r, ← mul_assoc, inv_mul_cancel₀ hj_ne]
        _ = r * (2 * x 0) := by rw [h]
    linarith

private theorem eq_of_mem_hawaiianSphere_of_ne_zero {n j k : ℕ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ≠ 0)
    (hj : x ∈ hawaiianSphere n j) (hk : x ∈ hawaiianSphere n k) : j = k := by
  have hnorm_ne : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  exact Nat.cast_injective <| add_right_cancel <| mul_right_cancel₀ hnorm_ne <|
    (mem_hawaiianSphere_iff_norm_sq.mp hj).trans (mem_hawaiianSphere_iff_norm_sq.mp hk).symm

private theorem norm_le_two_div_of_mem_hawaiianSphere {n j : ℕ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ hawaiianSphere n j) :
    ‖x‖ ≤ 2 / ((j : ℝ) + 1) := by
  let r : ℝ := ((j : ℝ) + 1)⁻¹
  let c : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (0 : Fin (n + 1)) r
  have hdist : ‖x - c‖ = r := by
    simpa [hawaiianSphere, Metric.mem_sphere, dist_eq_norm, c, r] using hx
  have hc_norm : ‖c‖ = r := by rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
  calc ‖x‖ = ‖(x - c) + c‖ := by abel_nf
    _ ≤ ‖x - c‖ + ‖c‖ := norm_add_le _ _
    _ = 2 / ((j : ℝ) + 1) := by rw [hdist, hc_norm]; ring

private theorem isClosed_zero_union_biUnion_hawaiianSphere (n : ℕ) (S : Set ℕ) :
    IsClosed ({(0 : EuclideanSpace ℝ (Fin (n + 1)))} ∪ ⋃ j ∈ S, hawaiianSphere n j) := by
  classical
  let E := EuclideanSpace ℝ (Fin (n + 1))
  rw [← closure_subset_iff_isClosed]
  intro x hx
  by_cases hx0 : x = 0
  · exact Or.inl (mem_singleton_iff.mpr hx0)
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    obtain ⟨M, hM⟩ := exists_nat_gt (4 / ‖x‖)
    let U : Set E := {y : E | ‖x‖ / 2 < ‖y‖}
    have hUo : IsOpen U := isOpen_lt continuous_const continuous_norm
    have hxU : x ∈ U := by change ‖x‖ / 2 < ‖x‖; linarith
    let idx := Finset.filter (· ∈ S) (Finset.range M)
    let F : Set E := {0} ∪ ⋃ j ∈ idx, hawaiianSphere n j
    have hFc : IsClosed F := isClosed_singleton.union <|
      idx.finite_toSet.isClosed_biUnion fun j _ ↦ Metric.isClosed_sphere
    have hsub_F : ({0} ∪ ⋃ j ∈ S, hawaiianSphere n j) ∩ U ⊆ F := by
      rintro y ⟨hy, hyU⟩
      have hy_pos : ‖x‖ / 2 < ‖y‖ := hyU
      rcases hy with hy0 | hyS
      · rw [mem_singleton_iff.mp hy0, norm_zero] at hy_pos; linarith
      · obtain ⟨j, hjS, hyj⟩ := mem_iUnion₂.mp hyS
        have hy_le := norm_le_two_div_of_mem_hawaiianSphere hyj
        have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        have h1 : ((j : ℝ) + 1) * ‖x‖ < 4 := by
          have hmul := (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hj_pos).mp
            (lt_of_lt_of_le hy_pos hy_le)
          linarith
        have h2 : (j : ℝ) + 1 < (M : ℝ) := ((lt_div_iff₀ hx_pos).mpr h1).trans hM
        have hj_lt : j < M := (Nat.cast_lt (α := ℝ)).mp (by linarith : (j : ℝ) < (M : ℝ))
        exact Or.inr <| mem_iUnion₂.mpr
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, hjS⟩, hyj⟩
    have hxF : x ∈ F := hFc.closure_subset <| mem_closure_iff.mpr fun V hVo hxV ↦ by
      obtain ⟨y, hyVU, hy_set⟩ := mem_closure_iff.mp hx (V ∩ U) (hVo.inter hUo) ⟨hxV, hxU⟩
      exact ⟨y, hyVU.1, hsub_F ⟨hy_set, hyVU.2⟩⟩
    exact hxF.elim Or.inl fun hx_fin ↦ by
      obtain ⟨j, hj_mem, hxj⟩ := mem_iUnion₂.mp hx_fin
      exact Or.inr (mem_iUnion₂.mpr ⟨j, (Finset.mem_filter.mp hj_mem).2, hxj⟩)

/-- `hawaiianEarringSet n` is closed in `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem isClosed_hawaiianEarringSet (n : ℕ) : IsClosed (hawaiianEarringSet n) := by
  simpa [hawaiianEarringSet_def, hawaiianSphere] using
    isClosed_zero_union_biUnion_hawaiianSphere n univ

/-- `hawaiianEarringSet n` is bounded in `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem isBounded_hawaiianEarringSet (n : ℕ) : Bornology.IsBounded (hawaiianEarringSet n) := by
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin (n + 1)))) (r := 2)).subset
    fun x hx ↦ ?_
  rw [hawaiianEarringSet_eq_iUnion, mem_iUnion] at hx; obtain ⟨j, hxj⟩ := hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_two_div_of_mem_hawaiianSphere hxj).trans
    (div_le_self (by norm_num) (by linarith [j.cast_nonneg (α := ℝ)]))

/-- `hawaiianEarringSet n` is compact in `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem isCompact_hawaiianEarringSet (n : ℕ) : IsCompact (hawaiianEarringSet n) :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_hawaiianEarringSet n) (isBounded_hawaiianEarringSet n)

/-- `HawaiianEarring n` is a compact topological space. -/
instance instCompactSpaceHawaiianEarring (n : ℕ) : CompactSpace (HawaiianEarring n) :=
  isCompact_iff_compactSpace.mp (isCompact_hawaiianEarringSet n)

private def coordSwapIsometry (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin (n + 1)) (Fin.last n))

private theorem coordSwapIsometry_involutive (n : ℕ) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    coordSwapIsometry n (coordSwapIsometry n v) = v := by
  have hsymm : (coordSwapIsometry n).symm = coordSwapIsometry n := by
    simp [coordSwapIsometry, LinearIsometryEquiv.piLpCongrLeft_symm, Equiv.swap_comm]
  exact (DFunLike.congr_fun hsymm (coordSwapIsometry n v)).symm.trans
    ((coordSwapIsometry n).symm_apply_apply v)

private theorem coordSwapIsometry_single_last (n : ℕ) :
    coordSwapIsometry n (EuclideanSpace.single (Fin.last n) (1 : ℝ)) =
      EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) := by
  rw [coordSwapIsometry, EuclideanSpace.piLpCongrLeft_single, Equiv.swap_apply_right]

private theorem coordSwapIsometry_single_zero (n : ℕ) :
    coordSwapIsometry n (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) =
      EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
  rw [coordSwapIsometry, EuclideanSpace.piLpCongrLeft_single, Equiv.swap_apply_left]

private def hawaiianInclVal (n j : ℕ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  EuclideanSpace.single (0 : Fin (n + 1)) ((j + 1 : ℝ)⁻¹) -
    ((j + 1 : ℝ)⁻¹) • coordSwapIsometry n u.1

private theorem hawaiianInclVal_mem_sphere (n j : ℕ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    hawaiianInclVal n j u ∈ hawaiianSphere n j := by
  have hu : ‖u.1‖ = 1 := by simp
  rw [hawaiianInclVal, hawaiianSphere, Metric.mem_sphere, dist_eq_norm, sub_sub_cancel_left,
    norm_neg, norm_smul, LinearIsometryEquiv.norm_map, hu, mul_one,
    Real.norm_of_nonneg (by positivity)]

/-- Pointed embedding of the unit $n$-sphere `(S^n, sphereNorthPole n)` onto the $j$-th constituent
sphere of `HawaiianEarring n`, sending `TauCeti.sphereNorthPole n` to `hawaiianEarringOrigin n`. -/
def hawaiianEarringIncl (n j : ℕ) :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, HawaiianEarring n) where
  toFun u := ⟨hawaiianInclVal n j u, Or.inr (mem_iUnion.mpr ⟨j, hawaiianInclVal_mem_sphere n j u⟩)⟩
  continuous_toFun :=
    (by unfold hawaiianInclVal; fun_prop : Continuous (hawaiianInclVal n j)).subtype_mk _

private theorem coe_hawaiianEarringIncl_apply (n j : ℕ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (hawaiianEarringIncl n j u : EuclideanSpace ℝ (Fin (n + 1))) =
      EuclideanSpace.single (0 : Fin (n + 1)) ((j + 1 : ℝ)⁻¹) -
        ((j + 1 : ℝ)⁻¹) • coordSwapIsometry n u.1 := rfl

@[simp]
theorem hawaiianEarringIncl_northPole (n j : ℕ) :
    hawaiianEarringIncl n j (TauCeti.sphereNorthPole n) = hawaiianEarringOrigin n := by
  apply Subtype.ext
  rw [coe_hawaiianEarringIncl_apply, coe_hawaiianEarringOrigin, TauCeti.coe_sphereNorthPole,
    coordSwapIsometry_single_last]
  ext i; simp [PiLp.single_apply]

/-- Every point on the image of `hawaiianEarringIncl n j` has Euclidean norm `≤ 2 / (j + 1)`. -/
theorem norm_hawaiianEarringIncl_le (n j : ℕ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ‖(hawaiianEarringIncl n j u : EuclideanSpace ℝ (Fin (n + 1)))‖ ≤ 2 / ((j : ℝ) + 1) :=
  norm_le_two_div_of_mem_hawaiianSphere (hawaiianInclVal_mem_sphere n j u)

private def hawaiianRetractVal (n j : ℕ) (x : HawaiianEarring n) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  @ite _ (x.1 ∈ hawaiianSphere n j) (Classical.propDecidable _)
    (EuclideanSpace.single (Fin.last n) (1 : ℝ) - ((j : ℝ) + 1) • coordSwapIsometry n x.1)
    (EuclideanSpace.single (Fin.last n) (1 : ℝ))

private theorem hawaiianRetractVal_of_mem {n j : ℕ} (x : HawaiianEarring n)
    (hx : x.1 ∈ hawaiianSphere n j) :
    hawaiianRetractVal n j x =
      EuclideanSpace.single (Fin.last n) (1 : ℝ) - ((j : ℝ) + 1) • coordSwapIsometry n x.1 := by
  dsimp only [hawaiianRetractVal]; split_ifs; rfl

private theorem hawaiianRetractVal_of_notMem {n j : ℕ} (x : HawaiianEarring n)
    (hx : x.1 ∉ hawaiianSphere n j) :
    hawaiianRetractVal n j x = EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
  dsimp only [hawaiianRetractVal]; split_ifs; rfl

private theorem hawaiianRetractVal_mem_unitSphere (n j : ℕ) (x : HawaiianEarring n) :
    hawaiianRetractVal n j x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  by_cases hx : x.1 ∈ hawaiianSphere n j
  · rw [hawaiianRetractVal_of_mem x hx]
    have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    let c : EuclideanSpace ℝ (Fin (n + 1)) :=
      EuclideanSpace.single (0 : Fin (n + 1)) ((j + 1 : ℝ)⁻¹)
    have hdist : ‖c - x.1‖ = ((j : ℝ) + 1)⁻¹ := by
      rw [norm_sub_rev]; simpa [hawaiianSphere, Metric.mem_sphere, dist_eq_norm, c] using hx
    have hc_eq : ((j : ℝ) + 1) • coordSwapIsometry n c =
        EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
      have hc_smul : c = ((j + 1 : ℝ)⁻¹) • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) := by
        ext i; simp [c, PiLp.single_apply]
      rw [hc_smul, map_smul, coordSwapIsometry_single_zero, smul_smul,
        mul_inv_cancel₀ hj_pos.ne', one_smul]
    have hlin : EuclideanSpace.single (Fin.last n) (1 : ℝ) -
        ((j : ℝ) + 1) • coordSwapIsometry n x.1 =
        coordSwapIsometry n (((j : ℝ) + 1) • (c - x.1)) := by
      rw [map_smul, map_sub, smul_sub, hc_eq]
    rw [Metric.mem_sphere, dist_zero_right, hlin, LinearIsometryEquiv.norm_map, norm_smul,
      Real.norm_of_nonneg hj_pos.le, hdist, mul_inv_cancel₀ hj_pos.ne']
  · rw [hawaiianRetractVal_of_notMem x hx, Metric.mem_sphere, dist_zero_right,
      PiLp.norm_single, norm_one]

private theorem continuous_hawaiianRetractVal (n j : ℕ) :
    Continuous (hawaiianRetractVal n j) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let f₁ : HawaiianEarring n → E :=
    fun x ↦ EuclideanSpace.single (Fin.last n) (1 : ℝ) - ((j : ℝ) + 1) • coordSwapIsometry n x.1
  let f₂ : HawaiianEarring n → E := fun _ ↦ EuclideanSpace.single (Fin.last n) (1 : ℝ)
  let A : Set (HawaiianEarring n) := {x | x.1 ∈ hawaiianSphere n j}
  let B : Set (HawaiianEarring n) := {x | x.1 ∈ {0} ∪ ⋃ k ∈ ({j}ᶜ : Set ℕ), hawaiianSphere n k}
  have hAc : IsClosed A := Metric.isClosed_sphere.preimage continuous_subtype_val
  have hBc : IsClosed B :=
    (isClosed_zero_union_biUnion_hawaiianSphere n {j}ᶜ).preimage continuous_subtype_val
  have hf₁_cont : Continuous f₁ := by dsimp only [f₁]; fun_prop
  have hf₂_cont : Continuous f₂ := continuous_const
  have hA_eq : ∀ x ∈ A, hawaiianRetractVal n j x = f₁ x :=
    fun x hx ↦ hawaiianRetractVal_of_mem x hx
  have hB_eq : ∀ x ∈ B, hawaiianRetractVal n j x = f₂ x := fun x hx ↦ by
    by_cases hxj : x.1 ∈ hawaiianSphere n j
    · rw [hawaiianRetractVal_of_mem x hxj]
      rcases hx with hx0 | hxk
      · have hx_zero : x.1 = 0 := hx0; simp [f₂, hx_zero]
      · obtain ⟨k, hkj, hxk_mem⟩ := mem_iUnion₂.mp hxk
        by_cases hx0 : x.1 = 0
        · simp [f₂, hx0]
        · exact (hkj (eq_of_mem_hawaiianSphere_of_ne_zero hx0 hxk_mem hxj)).elim
    · exact hawaiianRetractVal_of_notMem x hxj
  have hAB_cov : ∀ x : HawaiianEarring n, x ∈ A ∨ x ∈ B := fun x ↦ by
    rcases x.2 with hx0 | hxk
    · exact Or.inr (Or.inl hx0)
    · obtain ⟨k, hxk_mem⟩ := mem_iUnion.mp hxk
      by_cases hkj : k = j
      · subst hkj; exact Or.inl hxk_mem
      · exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨k, hkj, hxk_mem⟩))
  rw [continuous_iff_isClosed]
  intro F hFc
  have hpre : hawaiianRetractVal n j ⁻¹' F = (A ∩ f₁ ⁻¹' F) ∪ (B ∩ f₂ ⁻¹' F) := by
    ext x; simp only [mem_preimage, mem_union, mem_inter_iff]
    refine ⟨fun hxF ↦ (hAB_cov x).elim (fun hxA ↦ Or.inl ⟨hxA, hA_eq x hxA ▸ hxF⟩)
      (fun hxB ↦ Or.inr ⟨hxB, hB_eq x hxB ▸ hxF⟩), fun h ↦ ?_⟩
    rcases h with ⟨hxA, hxF⟩ | ⟨hxB, hxF⟩
    · rwa [hA_eq x hxA]
    · rwa [hB_eq x hxB]
  rw [hpre]
  exact (hAc.inter (hFc.preimage hf₁_cont)).union (hBc.inter (hFc.preimage hf₂_cont))

/-- Pointed retraction `HawaiianEarring n → S^n` collapsing every $k$-th sphere with $k \ne j$ to
`TauCeti.sphereNorthPole n` and inverting `hawaiianEarringIncl n j` on the $j$-th sphere. -/
def hawaiianEarringRetract (n j : ℕ) :
    C(HawaiianEarring n, Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) where
  toFun x := ⟨hawaiianRetractVal n j x, hawaiianRetractVal_mem_unitSphere n j x⟩
  continuous_toFun := (continuous_hawaiianRetractVal n j).subtype_mk _

@[simp]
theorem hawaiianEarringRetract_origin (n j : ℕ) :
    hawaiianEarringRetract n j (hawaiianEarringOrigin n) = TauCeti.sphereNorthPole n := by
  apply Subtype.ext
  change hawaiianRetractVal n j (hawaiianEarringOrigin n) = _
  rw [hawaiianRetractVal_of_mem (hawaiianEarringOrigin n) (zero_mem_hawaiianSphere n j),
    coe_hawaiianEarringOrigin, map_zero, smul_zero, sub_zero, TauCeti.coe_sphereNorthPole]

/-- `hawaiianEarringRetract n j` is a left inverse to `hawaiianEarringIncl n j`. -/
@[simp]
theorem hawaiianEarringRetract_comp_incl (n j : ℕ) :
    (hawaiianEarringRetract n j).comp (hawaiianEarringIncl n j) =
      ContinuousMap.id (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  ext u : 1; apply Subtype.ext
  have hj_ne : (j : ℝ) + 1 ≠ 0 := by positivity
  change hawaiianRetractVal n j (hawaiianEarringIncl n j u) = u.1
  rw [hawaiianRetractVal_of_mem (hawaiianEarringIncl n j u) (hawaiianInclVal_mem_sphere n j u),
    coe_hawaiianEarringIncl_apply]
  have hc_single : EuclideanSpace.single (0 : Fin (n + 1)) ((j + 1 : ℝ)⁻¹) =
      ((j + 1 : ℝ)⁻¹) • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) := by
    ext i; simp [PiLp.single_apply]
  rw [hc_single, map_sub, map_smul, map_smul, coordSwapIsometry_single_zero,
    coordSwapIsometry_involutive, smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hj_ne,
    one_smul, one_smul, sub_sub_cancel]

@[simp]
theorem hawaiianEarringRetract_incl_apply (n j : ℕ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    hawaiianEarringRetract n j (hawaiianEarringIncl n j u) = u :=
  DFunLike.congr_fun (hawaiianEarringRetract_comp_incl n j) u

private theorem incl_retract_eq_of_mem_hawaiianSphere {n j : ℕ} (x : HawaiianEarring n)
    (hx : x.1 ∈ hawaiianSphere n j) :
    hawaiianEarringIncl n j (hawaiianEarringRetract n j x) = x := by
  have hj_ne : (j : ℝ) + 1 ≠ 0 := by positivity
  apply Subtype.ext; rw [coe_hawaiianEarringIncl_apply]
  change EuclideanSpace.single (0 : Fin (n + 1)) ((j + 1 : ℝ)⁻¹) -
      ((j + 1 : ℝ)⁻¹) • coordSwapIsometry n (hawaiianRetractVal n j x) = x.1
  rw [hawaiianRetractVal_of_mem x hx, map_sub, map_smul, coordSwapIsometry_single_last,
    coordSwapIsometry_involutive, smul_sub, smul_smul, inv_mul_cancel₀ hj_ne, one_smul]
  have hc_single : ((j + 1 : ℝ)⁻¹) • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) =
      EuclideanSpace.single (0 : Fin (n + 1)) ((j + 1 : ℝ)⁻¹) := by
    ext i; simp [PiLp.single_apply]
  rw [hc_single, sub_sub_cancel]

/-- For $n \ge 1$, `HawaiianEarring n` is path-connected. -/
instance instPathConnectedSpaceHawaiianEarring (n : ℕ) [NeZero n] :
    PathConnectedSpace (HawaiianEarring n) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  have hrank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    have := NeZero.pos n; exact_mod_cast (by omega : 1 < n + 1)
  have _ : PathConnectedSpace (Metric.sphere (0 : E) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hrank 0 zero_le_one)
  have hjoined : ∀ x : HawaiianEarring n, Joined (hawaiianEarringOrigin n) x := fun x ↦ by
    let v : E := x.1
    have hv : v ∈ hawaiianEarringSet n := x.2
    rw [hawaiianEarringSet_eq_iUnion, mem_iUnion] at hv
    obtain ⟨j, hxj⟩ := hv
    let γ := PathConnectedSpace.somePath (TauCeti.sphereNorthPole n)
      (hawaiianEarringRetract n j x)
    exact ⟨(γ.map (hawaiianEarringIncl n j).continuous).cast
      (hawaiianEarringIncl_northPole n j).symm (incl_retract_eq_of_mem_hawaiianSphere x hxj).symm⟩
  exact ⟨⟨hawaiianEarringOrigin n⟩, fun x y ↦ (hjoined x).symm.trans (hjoined y)⟩

private theorem exists_incl_mapsTo_of_open_origin {n : ℕ} {U : Opens (HawaiianEarring n)}
    (hx₀ : hawaiianEarringOrigin n ∈ U) :
    ∃ j : ℕ, ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      hawaiianEarringIncl n j u ∈ U := by
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp U.isOpen (hawaiianEarringOrigin n) hx₀
  obtain ⟨j, hj⟩ := exists_nat_gt (2 / r)
  have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hlt_r : 2 / ((j : ℝ) + 1) < r :=
    (div_lt_iff₀ hj_pos).mpr (by linarith [(div_lt_iff₀ hr_pos).mp hj])
  refine ⟨j, fun u ↦ hball ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, coe_hawaiianEarringOrigin, dist_zero_right]
  exact (norm_hawaiianEarringIncl_le n j u).trans_lt hlt_r

/-- The higher Hawaiian earring space `HawaiianEarring n` fails to be semilocally $\pi_n$-trivial
at its origin basepoint `hawaiianEarringOrigin n`. -/
theorem not_isSemilocallyPiTrivialAt_hawaiianEarring (n : ℕ) :
    ¬ IsSemilocallyPiTrivialAt n (HawaiianEarring n) (hawaiianEarringOrigin n) := by
  rw [isSemilocallyPiTrivialAt_def]
  rintro ⟨U, hx₀_U, hnull⟩
  obtain ⟨j, hjU⟩ := exists_incl_mapsTo_of_open_origin hx₀_U
  let S_n := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  let f : C(S_n, (U : Set (HawaiianEarring n))) :=
    ⟨fun u ↦ ⟨hawaiianEarringIncl n j u, hjU u⟩,
      (hawaiianEarringIncl n j).continuous.subtype_mk _⟩
  have hcomp_eq : (ContinuousMap.subtypeVal (s := (U : Set (HawaiianEarring n)))).comp f =
      hawaiianEarringIncl n j := rfl
  obtain ⟨y₀, ⟨H⟩⟩ := hcomp_eq ▸ hnull f
  have hid_null : (ContinuousMap.id S_n).Nullhomotopic := by
    rw [← hawaiianEarringRetract_comp_incl n j]
    exact ⟨hawaiianEarringRetract n j y₀, ⟨{
      toFun := fun tu ↦ hawaiianEarringRetract n j (H tu)
      continuous_toFun := (hawaiianEarringRetract n j).continuous.comp H.continuous
      map_zero_left := fun u ↦ congrArg (hawaiianEarringRetract n j) (H.apply_zero u)
      map_one_left := fun u ↦ congrArg (hawaiianEarringRetract n j) (H.apply_one u) }⟩⟩
  exact TauCeti.not_contractibleSpace_sphere (E := EuclideanSpace ℝ (Fin (n + 1)))
    ((contractible_iff_id_nullhomotopic S_n).mpr hid_null)

/-- `HawaiianEarring n` is not semilocally $\pi_n$-trivial. -/
theorem not_isSemilocallyPiTrivial_hawaiianEarring (n : ℕ) :
    ¬ IsSemilocallyPiTrivial n (HawaiianEarring n) := by
  rw [isSemilocallyPiTrivial_def]
  exact fun h ↦ not_isSemilocallyPiTrivialAt_hawaiianEarring n (h (hawaiianEarringOrigin n))

/-- For $n \ge 1$ and every open cover `𝒰` of `HawaiianEarring n`, the relative Spanier subgroup
$\pi_n^{\mathrm{Sp}}(\mathcal{U}, \mathbf{o})$ is nontrivial. -/
theorem relSpanierGroup_hawaiianEarring_ne_bot (n : ℕ) [NeZero n]
    (𝒰 : OpenCover (HawaiianEarring n)) :
    relSpanierGroup n 𝒰 (hawaiianEarringOrigin n) ≠ ⊥ := by
  let x₀ := hawaiianEarringOrigin n
  let S_n := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  let s₀ := TauCeti.sphereNorthPole n
  obtain ⟨U, hU, hx₀_U⟩ := 𝒰.exists_mem x₀
  obtain ⟨j, hjU⟩ := exists_incl_mapsTo_of_open_origin hx₀_U
  let incl_U : C(S_n, (U : Set (HawaiianEarring n))) :=
    ⟨fun u ↦ ⟨hawaiianEarringIncl n j u, hjU u⟩,
      (hawaiianEarringIncl n j).continuous.subtype_mk _⟩
  have hincl_U_base : incl_U s₀ = ⟨x₀, hx₀_U⟩ := Subtype.ext (hawaiianEarringIncl_northPole n j)
  let p_id : Ω^ (Fin n) S_n s₀ := (GenLoop.sphereEquiv n S_n s₀).symm ⟨ContinuousMap.id S_n, rfl⟩
  let c_id : π_ n S_n s₀ := ⟦p_id⟧
  have hp_id_ne : c_id ≠ 1 := fun h1 ↦ by
    have hnull := (HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere p_id).mp h1
    have hto : GenLoop.toSphere p_id = ContinuousMap.id S_n :=
      (GenLoop.coe_sphereEquiv_apply p_id).symm.trans <|
        congrArg Subtype.val ((GenLoop.sphereEquiv n S_n s₀).apply_symm_apply _)
    rw [hto] at hnull
    exact TauCeti.not_contractibleSpace_sphere (E := EuclideanSpace ℝ (Fin (n + 1)))
      ((contractible_iff_id_nullhomotopic S_n).mpr hnull)
  let subVal := ContinuousMap.subtypeVal (s := (U : Set (HawaiianEarring n)))
  let a_U : π_ n (U : Set (HawaiianEarring n)) ⟨x₀, hx₀_U⟩ :=
    HomotopyGroup.map incl_U hincl_U_base c_id
  let g : π_ n (HawaiianEarring n) x₀ :=
    HomotopyGroup.mapHom (x := (⟨x₀, hx₀_U⟩ : (U : Set (HawaiianEarring n)))) (y := x₀)
      subVal rfl a_U
  have hg_mem : g ∈ relSpanierGroup n 𝒰 x₀ := by
    have hmem := pathConjugateEquiv_mapHom_mem_relSpanierGroup n (Path.refl x₀) hU hx₀_U a_U
    rwa [pathConjugateEquiv_refl, MulEquiv.refl_apply] at hmem
  have hg_eq : g = HomotopyGroup.map (hawaiianEarringIncl n j)
      (hawaiianEarringIncl_northPole n j) c_id :=
    (HomotopyGroup.map_comp_apply subVal
      (rfl : subVal (⟨x₀, hx₀_U⟩ : (U : Set (HawaiianEarring n))) = x₀)
      incl_U hincl_U_base c_id).trans
      (HomotopyGroup.map_congr rfl _ (hawaiianEarringIncl_northPole n j) c_id)
  have hret_g : HomotopyGroup.mapHom (hawaiianEarringRetract n j)
      (hawaiianEarringRetract_origin n j) g = c_id := by
    rw [HomotopyGroup.mapHom_apply, hg_eq]
    exact HomotopyGroup.map_map_of_comp_eq_id (hawaiianEarringRetract n j)
      (hawaiianEarringIncl n j) (hawaiianEarringIncl_northPole n j)
      (hawaiianEarringRetract_origin n j) (hawaiianEarringRetract_comp_incl n j) c_id
  intro hbot
  have hg_one : g = 1 := Subgroup.mem_bot.mp (hbot ▸ hg_mem)
  rw [hg_one, map_one] at hret_g
  exact hp_id_ne hret_g.symm

end HawaiianEarring

/-! ### Direct-sum inverse-limit non-surjectivity -/

section DirectSumLimitObstruction

/-- Along a coherent thread $d_{j+1, j}(x_{j+1}) = x_j$, the basis elements
`Finsupp.single (x j) (1 : ℤ)` form a coherent thread under `Finsupp.mapDomain (dStep j)`. -/
theorem finsupp_single_mapDomain_step {F : ℕ → Type v} (dStep : ∀ j : ℕ, F (j + 1) → F j)
    (x : ∀ j : ℕ, F j) (hx : ∀ j : ℕ, dStep j (x (j + 1)) = x j) (j : ℕ) :
    Finsupp.mapDomain (dStep j) (Finsupp.single (x (j + 1)) (1 : ℤ)) =
      Finsupp.single (x j) (1 : ℤ) := by
  rw [Finsupp.mapDomain_single, hx j]

/-- **Direct-sum pigeonhole obstruction**: if every index $g \in G$ satisfies $d_j(g) = x_j$ for
only finitely many $j \in \mathbb{N}$, then no finite-support sum $m \in \bigoplus_G \mathbb{Z}$
maps to the basis element $e_{x_j}$ at every level $j \in \mathbb{N}$. -/
theorem not_exists_finsupp_mapDomain_eq_single {G : Type u} {F : ℕ → Type v}
    (d : ∀ j : ℕ, G → F j) (x : ∀ j : ℕ, F j)
    (hfin : ∀ g : G, {j : ℕ | d j g = x j}.Finite) :
    ¬ ∃ m : G →₀ ℤ, ∀ j : ℕ, Finsupp.mapDomain (d j) m = Finsupp.single (x j) (1 : ℤ) := by
  classical
  rintro ⟨m, hm⟩
  let S : Set ℕ := ⋃ g ∈ (m.support : Set G), {j : ℕ | d j g = x j}
  have hS_fin : S.Finite := m.support.finite_toSet.biUnion fun g _ ↦ hfin g
  obtain ⟨j₀, hj₀⟩ := hS_fin.infinite_compl.nonempty
  have hmem_supp : x j₀ ∈ (Finsupp.mapDomain (d j₀) m).support := by
    rw [hm j₀]; exact Finsupp.mem_support_iff.mpr (by simp)
  obtain ⟨g, hg_supp, hdg⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem_supp)
  exact hj₀ (mem_iUnion₂.mpr ⟨g, hg_supp, hdg⟩)

/-- For a coherent cone $d_j : G \to F_j$ over $(F_j, d_{j+1, j})$ and a coherent thread
$(x_j)$ outside the image of $g \mapsto (d_j(g))_{j \in \mathbb{N}}$, each $g \in G$ satisfies
$d_j(g) = x_j$ for only finitely many $j \in \mathbb{N}$. -/
theorem finite_setOf_eq_of_not_exists_forall_eq {G : Type u} {F : ℕ → Type v}
    (d : ∀ j : ℕ, G → F j) (dStep : ∀ j : ℕ, F (j + 1) → F j)
    (hd : ∀ (j : ℕ) (g : G), dStep j (d (j + 1) g) = d j g)
    (x : ∀ j : ℕ, F j) (hx : ∀ j : ℕ, dStep j (x (j + 1)) = x j)
    (hnot : ¬ ∃ g : G, ∀ j : ℕ, d j g = x j) (g : G) :
    {j : ℕ | d j g = x j}.Finite := by
  classical
  have hback : ∀ (k m : ℕ), d (k + m) g = x (k + m) → d k g = x k := fun k m ↦ by
    induction m with
    | zero => exact id
    | succ m ih =>
      exact fun h ↦ ih ((hd (k + m) g).symm.trans ((congrArg (dStep (k + m)) h).trans (hx (k + m))))
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, d k₀ g ≠ x k₀ := not_forall.mp fun hall ↦ hnot ⟨g, hall⟩
  refine (Set.finite_lt_nat k₀).subset fun j hj ↦ ?_
  change j < k₀
  by_contra hj_ge
  have hj_eq : k₀ + (j - k₀) = j := by omega
  exact hk₀ (hback k₀ (j - k₀) (hj_eq.symm ▸ hj))

open scoped commutatorElement

/-- **Projective-limit non-surjectivity for direct sums**: given a projective system
$(F_j, d_{j+1, j})_{j \in \mathbb{N}}$ with compatible maps $d_j : G \to F_j$ and a coherent
thread $(x_j)_{j \in \mathbb{N}}$ outside the image of $g \mapsto (d_j(g))_{j \in \mathbb{N}}$,
the maps `Finsupp.mapDomain (d j)` form a compatible cone into $(F_j \to_0 \mathbb{Z})$ and
`(fun j ↦ Finsupp.single (x j) 1)` is a coherent limit thread outside the image of
$G \to_0 \mathbb{Z}$. -/
theorem directSum_inverseLimit_not_surjective {G : Type u} {F : ℕ → Type v}
    (d : ∀ j : ℕ, G → F j) (dStep : ∀ j : ℕ, F (j + 1) → F j)
    (hd : ∀ (j : ℕ) (g : G), dStep j (d (j + 1) g) = d j g)
    (x : ∀ j : ℕ, F j) (hx : ∀ j : ℕ, dStep j (x (j + 1)) = x j)
    (hnot : ¬ ∃ g : G, ∀ j : ℕ, d j g = x j) :
    (∀ (m : G →₀ ℤ) (j : ℕ),
      Finsupp.mapDomain (dStep j) (Finsupp.mapDomain (d (j + 1)) m) =
        Finsupp.mapDomain (d j) m) ∧
    (∀ j : ℕ,
      Finsupp.mapDomain (dStep j) (Finsupp.single (x (j + 1)) (1 : ℤ)) =
        Finsupp.single (x j) (1 : ℤ)) ∧
    ¬ ∃ m : G →₀ ℤ, ∀ j : ℕ, Finsupp.mapDomain (d j) m = Finsupp.single (x j) (1 : ℤ) := by
  refine ⟨fun m j ↦ ?_, finsupp_single_mapDomain_step dStep x hx,
    not_exists_finsupp_mapDomain_eq_single d x
      (finite_setOf_eq_of_not_exists_forall_eq d dStep hd x hx hnot)⟩
  rw [← Finsupp.mapDomain_comp]; congr 1; funext g; exact hd j g

private def freeGroupTruncHom (j : ℕ) : FreeGroup ℕ →* FreeGroup (Fin j) :=
  FreeGroup.lift fun k ↦ if hk : k < j then FreeGroup.of ⟨k, hk⟩ else 1

private def freeGroupDropLastHom (j : ℕ) : FreeGroup (Fin (j + 1)) →* FreeGroup (Fin j) :=
  FreeGroup.lift fun i ↦ if hi : i.1 < j then FreeGroup.of ⟨i.1, hi⟩ else 1

private def freeGroupCommutatorWord : (k : ℕ) → FreeGroup (Fin k)
  | 0 => 1
  | k + 1 =>
    FreeGroup.map Fin.castSucc (freeGroupCommutatorWord k) *
      ⁅FreeGroup.of (0 : Fin (k + 1)), FreeGroup.of (Fin.last k)⁆

private def freeGroupPermTestHom (m : ℕ) : FreeGroup (Fin (m + 2)) →* Equiv.Perm (Fin 3) :=
  FreeGroup.lift fun i ↦
    if i = 0 then Equiv.swap 0 1
    else if i = Fin.last (m + 1) then Equiv.swap 1 2
    else 1

private theorem freeGroupPermTestHom_map_commutatorWord (m : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m + 1),
      freeGroupPermTestHom m
        (FreeGroup.map (Fin.castLE (Nat.le_succ_of_le hk)) (freeGroupCommutatorWord k)) = 1
  | 0, _ => by simp [freeGroupCommutatorWord]
  | k + 1, hk => by
    have hcomp :
        (FreeGroup.map (Fin.castLE (Nat.le_succ_of_le hk))).comp (FreeGroup.map Fin.castSucc) =
          FreeGroup.map (Fin.castLE (Nat.le_succ_of_le (Nat.le_of_succ_le hk))) :=
      FreeGroup.ext_hom _ _ fun i ↦ rfl
    have hpref :
        freeGroupPermTestHom m
          (FreeGroup.map (Fin.castLE (Nat.le_succ_of_le hk))
            (FreeGroup.map Fin.castSucc (freeGroupCommutatorWord k))) = 1 := by
      have happ :
          FreeGroup.map (Fin.castLE (Nat.le_succ_of_le hk))
              (FreeGroup.map Fin.castSucc (freeGroupCommutatorWord k)) =
            FreeGroup.map (Fin.castLE (Nat.le_succ_of_le (Nat.le_of_succ_le hk)))
              (freeGroupCommutatorWord k) :=
        DFunLike.congr_fun hcomp (freeGroupCommutatorWord k)
      rw [happ]
      exact freeGroupPermTestHom_map_commutatorWord m k (Nat.le_of_succ_le hk)
    have hlast_ne :
        Fin.castLE (Nat.le_succ_of_le hk) (Fin.last k) ≠ Fin.last (m + 1) := by
      rw [ne_eq, Fin.ext_iff, Fin.val_castLE, Fin.val_last, Fin.val_last]
      omega
    have hcomm :
        freeGroupPermTestHom m
          (FreeGroup.map (Fin.castLE (Nat.le_succ_of_le hk))
            ⁅FreeGroup.of (0 : Fin (k + 1)), FreeGroup.of (Fin.last k)⁆) = 1 := by
      rw [commutatorElement_def]
      simp only [map_mul, map_inv, FreeGroup.map.of]
      have h0 : Fin.castLE (Nat.le_succ_of_le hk) (0 : Fin (k + 1)) = 0 := rfl
      rw [h0]
      by_cases hk0 : k = 0
      · have heq0 : Fin.castLE (Nat.le_succ_of_le hk) (Fin.last k) = 0 := by
          ext; simp [hk0]
        rw [heq0]
        simp
      · have hne0 : Fin.castLE (Nat.le_succ_of_le hk) (Fin.last k) ≠ 0 := by
          rw [ne_eq, Fin.ext_iff, Fin.val_castLE, Fin.val_last, Fin.val_zero]
          exact hk0
        simp [freeGroupPermTestHom, hne0, hlast_ne]
    rw [freeGroupCommutatorWord, map_mul, map_mul, hpref, hcomm, mul_one]

/-- Non-abelian free-group realization of `directSum_inverseLimit_not_surjective`: truncating
generators $\ge j$ defines compatible homomorphisms `FreeGroup ℕ →* FreeGroup (Fin j)` and bonding
homomorphisms `FreeGroup (Fin (j + 1)) →* FreeGroup (Fin j)` carrying the iterated commutator
thread $x_k = \prod_{r=0}^{k-1} [\beta_0, \beta_r]$ outside the image of `FreeGroup ℕ`, hence met
only finitely often by each element of `FreeGroup ℕ` and outside the image of
`FreeGroup ℕ →₀ ℤ`. -/
theorem exists_freeGroup_directSum_inverseLimit_witness :
    ∃ (d : ∀ j : ℕ, FreeGroup ℕ →* FreeGroup (Fin j))
      (dStep : ∀ j : ℕ, FreeGroup (Fin (j + 1)) →* FreeGroup (Fin j))
      (x : ∀ j : ℕ, FreeGroup (Fin j)),
      (∀ (j : ℕ) (g : FreeGroup ℕ), dStep j (d (j + 1) g) = d j g) ∧
      (∀ j : ℕ, dStep j (x (j + 1)) = x j) ∧
      (¬ ∃ g : FreeGroup ℕ, ∀ j : ℕ, d j g = x j) ∧
      (∀ g : FreeGroup ℕ, {j : ℕ | d j g = x j}.Finite) ∧
      ¬ ∃ m : FreeGroup ℕ →₀ ℤ,
        ∀ j : ℕ, Finsupp.mapDomain (d j) m = Finsupp.single (x j) (1 : ℤ) := by
  have hd : ∀ (j : ℕ) (g : FreeGroup ℕ),
      freeGroupDropLastHom j (freeGroupTruncHom (j + 1) g) = freeGroupTruncHom j g := fun j ↦
    DFunLike.congr_fun <| FreeGroup.ext_hom
      ((freeGroupDropLastHom j).comp (freeGroupTruncHom (j + 1))) (freeGroupTruncHom j) fun k ↦ by
        by_cases hk : k < j
        · have hk1 : k ≤ j := hk.le
          simp [freeGroupTruncHom, freeGroupDropLastHom, hk, hk1]
        · by_cases hk1 : k ≤ j <;> simp [freeGroupTruncHom, freeGroupDropLastHom, hk, hk1]
  have hcast : ∀ (j : ℕ) (w : FreeGroup (Fin j)),
      freeGroupDropLastHom j (FreeGroup.map Fin.castSucc w) = w := fun j ↦
    DFunLike.congr_fun <| FreeGroup.ext_hom
      ((freeGroupDropLastHom j).comp (FreeGroup.map Fin.castSucc)) (MonoidHom.id _) fun i ↦ by
        simp [freeGroupDropLastHom, i.isLt]
  have hx : ∀ k : ℕ,
      freeGroupDropLastHom k (freeGroupCommutatorWord (k + 1)) = freeGroupCommutatorWord k :=
    fun k ↦ by
      rw [freeGroupCommutatorWord, map_mul, hcast k, commutatorElement_def]
      simp [freeGroupDropLastHom]
  have hperm_word : ∀ m : ℕ,
      freeGroupPermTestHom m (freeGroupCommutatorWord (m + 2)) =
        ⁅Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2⁆ := fun m ↦ by
    have hcs : (Fin.castSucc : Fin (m + 1) → Fin (m + 2)) = Fin.castLE (Nat.le_succ (m + 1)) := rfl
    have hpref :
        freeGroupPermTestHom m (FreeGroup.map Fin.castSucc (freeGroupCommutatorWord (m + 1))) =
          1 := by
      rw [hcs]
      exact freeGroupPermTestHom_map_commutatorWord m (m + 1) le_rfl
    have hlast_ne0 : (Fin.last (m + 1) : Fin (m + 2)) ≠ 0 := Fin.last_pos.ne'
    rw [freeGroupCommutatorWord, map_mul, hpref, one_mul, commutatorElement_def]
    simp [freeGroupPermTestHom, hlast_ne0, commutatorElement_def]
  have hex_fix : ∀ g : FreeGroup ℕ,
      ∃ M : ℕ, ∀ m ≥ M,
        (freeGroupPermTestHom m (freeGroupTruncHom (m + 2) g)) (2 : Fin 3) = 2 := fun g ↦
    @FreeGroup.induction_on ℕ
      (fun w ↦ ∃ M : ℕ, ∀ m ≥ M,
        (freeGroupPermTestHom m (freeGroupTruncHom (m + 2) w)) (2 : Fin 3) = 2) g
      ⟨0, fun _ _ ↦ by simp⟩
      (fun k ↦ ⟨k, fun m hm ↦ by
        have hlt : k < m + 2 := by omega
        have htrunc : freeGroupTruncHom (m + 2) (FreeGroup.of k) = FreeGroup.of ⟨k, hlt⟩ := by
          simp [freeGroupTruncHom, hlt]
        rw [htrunc]
        have hne_last : (⟨k, hlt⟩ : Fin (m + 2)) ≠ Fin.last (m + 1) := by
          rw [ne_eq, Fin.ext_iff, Fin.val_last]
          dsimp
          omega
        by_cases hk0 : k = 0
        · subst hk0
          have h0 : (⟨0, hlt⟩ : Fin (m + 2)) = 0 := rfl
          have hp : freeGroupPermTestHom m (FreeGroup.of ⟨0, hlt⟩) = Equiv.swap 0 1 := by
            rw [h0]
            simp [freeGroupPermTestHom]
          rw [hp]
          decide
        · have hne0 : (⟨k, hlt⟩ : Fin (m + 2)) ≠ 0 := by
            rw [ne_eq, Fin.ext_iff, Fin.val_zero]
            exact hk0
          have hp : freeGroupPermTestHom m (FreeGroup.of ⟨k, hlt⟩) = 1 := by
            simp [freeGroupPermTestHom, hne0, hne_last]
          rw [hp]
          rfl⟩)
      (fun u ⟨M, hM⟩ ↦ ⟨M, fun m hm ↦ by
        rw [map_inv, map_inv]
        let σ := freeGroupPermTestHom m (freeGroupTruncHom (m + 2) (FreeGroup.of u))
        exact σ.symm_apply_eq.mpr (hM m hm).symm⟩)
      (fun _ _ ⟨M₁, hM₁⟩ ⟨M₂, hM₂⟩ ↦ ⟨max M₁ M₂, fun m hm ↦ by
        rw [map_mul, map_mul, Equiv.Perm.mul_apply, hM₂ m (le_of_max_le_right hm),
          hM₁ m (le_of_max_le_left hm)]⟩)
  have hnot_mem : ¬ ∃ g : FreeGroup ℕ,
      ∀ j : ℕ, freeGroupTruncHom j g = freeGroupCommutatorWord j := by
    have hne2 : (⁅Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2⁆ : Equiv.Perm (Fin 3)) 2 ≠ 2 := by
      decide
    rintro ⟨g, hg⟩
    obtain ⟨M, hM⟩ := hex_fix g
    have heval := congrArg (fun w ↦ (freeGroupPermTestHom M w) (2 : Fin 3)) (hg (M + 2))
    rw [hM M le_rfl, hperm_word M] at heval
    exact hne2 heval.symm
  have hfin := finite_setOf_eq_of_not_exists_forall_eq (fun j ↦ ⇑(freeGroupTruncHom j))
    (fun j ↦ ⇑(freeGroupDropLastHom j)) hd freeGroupCommutatorWord hx hnot_mem
  exact ⟨freeGroupTruncHom, freeGroupDropLastHom, freeGroupCommutatorWord, hd, hx, hnot_mem, hfin,
    (directSum_inverseLimit_not_surjective (fun j ↦ ⇑(freeGroupTruncHom j))
      (fun j ↦ ⇑(freeGroupDropLastHom j)) hd freeGroupCommutatorWord hx hnot_mem).2.2⟩

end DirectSumLimitObstruction

end Papers.arxiv_2208_06645
end
end
