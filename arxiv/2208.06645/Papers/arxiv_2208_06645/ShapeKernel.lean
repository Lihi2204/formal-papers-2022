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
public import Papers.arxiv_2208_06645.SpanierDefs
public import Papers.arxiv_2208_06645.StarRefinement

import all Papers.arxiv_2208_06645.SpanierDefs
import Papers.arxiv_2208_06645.EmptyRoom
import Papers.arxiv_2208_06645.IteratedSubdivision
import Papers.arxiv_2208_06645.RecursiveExtension
import Papers.arxiv_2208_06645.SimplicialApproximation
import Papers.arxiv_2208_06645.SpanierGroup
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates

/-!
# Equality of Higher Spanier Groups and the Čech Shape Kernel

Second inclusion $\ker(\Psi_n) \le \pi_n^{\mathrm{Sp}}(X, x_0)$ and main equality
$\pi_n^{\mathrm{Sp}}(X, x_0) = \ker(\Psi_n)$ on paracompact Hausdorff $LC^{n-1}$ spaces from
Section 1 and Section 5 of Aceti–Brazas (`arXiv:2208.06645v2`), proved under standard Lean axioms:

- For $n \ge 1$, a paracompact Hausdorff $LC^{n-1}$ space $X$, $x_0 \in X$, and any open cover
  $\mathcal{U}$ of $X$, there exists a normal pointed open cover $(\mathcal{V}, V_0) \in \Lambda$
  such that $\ker(p_{\mathcal{V}\#}) \le \pi_n^{\mathrm{Sp}}(\mathcal{U}, x_0)$
  (`exists_normalCover_canonicalHom_ker_le_relSpanierGroup`), proved via an $n$-step
  barycentric-star cover chain, simplicial approximation of a null-homotopy disk extension on
  $\mathrm{sd}^m \Delta_{n+1}$, recursive skeletal extension across $M[0] \subseteq \cdots
  \subseteq M[n] = (\mathrm{sd}^m \Delta_{n+1})_n$, and the Empty Room Lemma.
- Equality $\pi_n^{\mathrm{Sp}}(X, x_0) = \ker(\Psi_n)$ (`spanierGroup_eq_shapeKernel`) on
  paracompact Hausdorff $LC^{n-1}$ spaces, together with the resulting polyhedral approximation
  characterization of $\pi_n^{\mathrm{Sp}}(X, x_0)$ (`mem_spanierGroup_iff_forall_realization`) and
  the Spanier-group criterion for $\pi_n$-shape injectivity
  (`isPiShapeInjective_iff_spanierGroup_eq_bot`).

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2208_06645`:

- `exists_normalCover_canonicalHom_ker_le_relSpanierGroup`: normal-cover kernel refinement into a
  relative Spanier group.
- `shapeKernel_le_relSpanierGroup`, `shapeKernel_le_spanierGroup`: reverse inclusion
  $\ker(\Psi_n) \le \pi_n^{\mathrm{Sp}}(X, x_0)$ on paracompact Hausdorff $LC^{n-1}$ spaces.
- `spanierGroup_eq_shapeKernel`: equality $\pi_n^{\mathrm{Sp}}(X, x_0) = \ker(\Psi_n)$.
- `mapHom_realization_eq_one_of_mem_spanierGroup`,
  `mem_spanierGroup_iff_forall_realization`: polyhedral approximation characterization of
  $\pi_n^{\mathrm{Sp}}(X, x_0)$.
- `isPiShapeInjective_iff_spanierGroup_eq_bot`: equivalence between $\pi_n$-shape injectivity and
  triviality of $\pi_n^{\mathrm{Sp}}(X, x_0)$ on paracompact Hausdorff $LC^{n-1}$ spaces.

## Source correspondence

- `Revised_arxiv_Spanier_Group_Manuscript.tex` (`arXiv:2208.06645v2`,
  Section 1, , lines 198–202; Section 5, ,
  lines 444–477).

## Formalization Notes

None.
-/

public section

noncomputable section

open Set TopologicalSpace AbstractSimplicialComplex
open scoped Topology Topology.Homotopy

universe u

namespace Papers.arxiv_2208_06645

/-! ### Subdivision boundary transport and initial relative-skeleton extension -/

section SubdivisionHelpers

private abbrev subdivSimplex (n m : ℕ) :
    AbstractSimplicialComplex (iteratedSubdivisionVertex (standardSimplex (n + 1)) m) :=
  iteratedBarycentricSubdivision (standardSimplex (n + 1)) m

private abbrev subdivBoundarySubcomplex (n m : ℕ) :
    PreAbstractSimplicialComplex (iteratedSubdivisionVertex (standardSimplex (n + 1)) m) :=
  iteratedSubdivisionSubcomplex (standardSimplex (n + 1))
    (standardSuccSimplexBoundary n).toPreAbstractSimplicialComplex m

private theorem subdivBoundarySubcomplex_le (n m : ℕ) :
    subdivBoundarySubcomplex n m ≤ (subdivSimplex n m).toPreAbstractSimplicialComplex :=
  iteratedSubdivisionSubcomplex_le (standardSimplex (n + 1))
    (standardSuccSimplexBoundary n).toPreAbstractSimplicialComplex m

private abbrev subdivRelZeroSkeleton (n m : ℕ) :
    AbstractSimplicialComplex (iteratedSubdivisionVertex (standardSimplex (n + 1)) m) :=
  supSkeleton (subdivSimplex n m) (subdivBoundarySubcomplex n m) (subdivBoundarySubcomplex_le n m) 0

private theorem isPure_standardSimplex (d : ℕ) :
    (standardSimplex d).toPreAbstractSimplicialComplex.IsPure d :=
  PreAbstractSimplicialComplex.isPure_iff.mpr fun σ _ ↦
    ⟨Finset.univ, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr Finset.univ_nonempty,
      Finset.subset_univ σ, by simp⟩

private theorem isPure_subdivSimplex (n m : ℕ) :
    (subdivSimplex n m).toPreAbstractSimplicialComplex.IsPure (n + 1) :=
  isPure_iteratedBarycentricSubdivision (standardSimplex (n + 1))
    (isPure_standardSimplex (n + 1)) m

private theorem card_le_of_mem_subdivBoundarySubcomplex (n m : ℕ) :
    ∀ σ ∈ subdivBoundarySubcomplex n m, σ.card ≤ n + 1 := by
  have hB : ∀ τ ∈ (standardSuccSimplexBoundary n).toPreAbstractSimplicialComplex,
      τ.card ≤ n + 1 := fun τ hτ ↦ by
    have hlt := Finset.card_lt_card
      (mem_standardSuccSimplexBoundary_iff.mp (mem_toPreAbstractSimplicialComplex.mp hτ)).2
    have hcard : (Finset.univ : Finset (Fin (n + 2))).card = n + 2 := by simp
    omega
  have hskel := iteratedSubdivisionSubcomplex_le_skeleton (standardSimplex (n + 1)) hB m
  exact fun σ hσ ↦ (mem_skeleton.mp (mem_toPreAbstractSimplicialComplex.mp (hskel hσ))).2

private theorem eq_vertex_of_support_subset_singleton {ι : Type*}
    {A : AbstractSimplicialComplex ι} {v : ι} {z : Realization A}
    (hsub : z.1.support ⊆ {v}) : z = vertex A v := by
  classical
  apply Subtype.ext
  rw [vertex_val]
  ext w
  by_cases hwv : w = v
  · subst hwv
    have hsum := Realization.sum_eq_one A z
    rw [Finsupp.sum_of_support_subset z.1 hsub _ (fun _ _ ↦ rfl), Finset.sum_singleton] at hsum
    simpa using hsum
  · have hnot : w ∉ z.1.support := fun hw ↦ hwv (Finset.mem_singleton.mp (hsub hw))
    simp [hwv, Finsupp.notMem_support_iff.mp hnot]

private def boundaryRangeHomeomorph (n : ℕ) :
    Realization (standardSuccSimplexBoundary n) ≃ₜ
      Set.range (realizationMap
        (le_top : standardSuccSimplexBoundary n ≤ standardSimplex (n + 1))) :=
  (isClosedEmbedding_realizationMap
    (le_top : standardSuccSimplexBoundary n ≤ standardSimplex (n + 1))).isEmbedding.toHomeomorph

private theorem homeomorph_mem_boundary_range {n m : ℕ}
    {x : Realization (subdivSimplex n m)} (hx : x.1.support ∈ subdivBoundarySubcomplex n m) :
    iteratedBarycentricSubdivisionHomeomorph (standardSimplex (n + 1)) m x ∈
      Set.range (realizationMap
        (le_top : standardSuccSimplexBoundary n ≤ standardSimplex (n + 1))) := by
  rw [mem_range_realizationMap]
  exact mem_toPreAbstractSimplicialComplex.mp
    ((mem_iteratedSubdivisionSubcomplex_support_iff (standardSimplex (n + 1))
      (standardSuccSimplexBoundary n).toPreAbstractSimplicialComplex m x).mpr hx)

private theorem relZero_mem_boundary_range {n m : ℕ}
    (z : Realization (subdivRelZeroSkeleton n m))
    (hz : z.1.support ∈ subdivBoundarySubcomplex n m) :
    iteratedBarycentricSubdivisionHomeomorph (standardSimplex (n + 1)) m
      (realizationMap (supSkeleton_le (subdivSimplex n m) (subdivBoundarySubcomplex n m)
        (subdivBoundarySubcomplex_le n m) 0) z) ∈
      Set.range (realizationMap
        (le_top : standardSuccSimplexBoundary n ≤ standardSimplex (n + 1))) :=
  homeomorph_mem_boundary_range (by simpa only [realizationMap_val] using hz)

private def subdivBoundaryZeroMap (n m : ℕ) {X : Type u} [TopologicalSpace X]
    (f : C(Realization (standardSuccSimplexBoundary n), X))
    (ptVert : iteratedSubdivisionVertex (standardSimplex (n + 1)) m → X) :
    C(Realization (subdivRelZeroSkeleton n m), X) := by
  classical
  let K := subdivSimplex n m
  let L := subdivBoundarySubcomplex n m
  let M₀ := subdivRelZeroSkeleton n m
  let hM₀K : M₀ ≤ K := supSkeleton_le K L (subdivBoundarySubcomplex_le n m) 0
  let homeo_m := iteratedBarycentricSubdivisionHomeomorph (standardSimplex (n + 1)) m
  let e_B := boundaryRangeHomeomorph n
  let hne : ∀ z : Realization M₀, z.1.support.Nonempty :=
    fun z ↦ M₀.isRelLowerSet_faces.prop_of_mem (support_mem M₀ z)
  let f₀Fun : Realization M₀ → X := fun z ↦
    if hz : z.1.support ∈ L then
      f (e_B.symm ⟨homeo_m (realizationMap hM₀K z), relZero_mem_boundary_range z hz⟩)
    else
      ptVert (Classical.choose (hne z))
  refine ⟨f₀Fun, continuous_iff_faceInclusion.mpr fun ω ↦ ?_⟩
  by_cases hωL : ω.1 ∈ L
  · have hsupp : ∀ x : StandardSimplex ω.1, (faceInclusion M₀ ω x).1.support ∈ L :=
      fun x ↦ support_faceInclusion_mem
        (le_supSkeleton K L (subdivBoundarySubcomplex_le n m) 0) hωL x
    let g_ω : StandardSimplex ω.1 →
        Set.range (realizationMap
          (le_top : standardSuccSimplexBoundary n ≤ standardSimplex (n + 1))) :=
      fun x ↦ ⟨homeo_m (realizationMap hM₀K (faceInclusion M₀ ω x)),
        relZero_mem_boundary_range (faceInclusion M₀ ω x) (hsupp x)⟩
    have hg_ω_cont : Continuous g_ω :=
      (homeo_m.continuous.comp
        ((continuous_realizationMap hM₀K).comp (continuous_faceInclusion M₀ ω))).subtype_mk _
    have heq : f₀Fun ∘ faceInclusion M₀ ω = fun x ↦ f (e_B.symm (g_ω x)) :=
      funext fun x ↦ by simp only [Function.comp_apply, f₀Fun, hsupp x, ↓reduceDIte, g_ω]
    exact heq ▸ f.continuous.comp (e_B.symm.continuous.comp hg_ω_cont)
  · have hcard : ω.1.card = 1 := by
      rcases mem_supSkeleton_iff.mp ω.2 with hinL | ⟨hωK, hle⟩
      · exact (hωL hinL).elim
      · exact le_antisymm hle (Finset.one_le_card.mpr (K.isRelLowerSet_faces.prop_of_mem hωK))
    obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp hcard
    have heq : f₀Fun ∘ faceInclusion M₀ ω = fun _ ↦ f₀Fun (vertex M₀ a₀) := funext fun x ↦ by
      have hx_sub : (faceInclusion M₀ ω x).1.support ⊆ {a₀} := by
        rw [← ha₀]
        simpa only [faceInclusion_val] using StandardSimplex.support_subset x
      exact congrArg f₀Fun (eq_vertex_of_support_subset_singleton hx_sub)
    exact heq ▸ continuous_const

private theorem map_subdivBoundaryZeroMap_of_mem {n m : ℕ} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(Realization (standardSuccSimplexBoundary n), X)}
    {ptVert : iteratedSubdivisionVertex (standardSimplex (n + 1)) m → X}
    {p : C(X, Y)} {h : C(Realization (standardSimplex (n + 1)), Y)}
    (hh_ext : h.comp (realizationContinuousMap
      (le_top : standardSuccSimplexBoundary n ≤ standardSimplex (n + 1))) = p.comp f)
    {z : Realization (subdivRelZeroSkeleton n m)}
    (hz : z.1.support ∈ subdivBoundarySubcomplex n m) :
    p (subdivBoundaryZeroMap n m f ptVert z) =
      h (iteratedBarycentricSubdivisionHomeomorph (standardSimplex (n + 1)) m
        (realizationMap (supSkeleton_le (subdivSimplex n m) (subdivBoundarySubcomplex n m)
          (subdivBoundarySubcomplex_le n m) 0) z)) := by
  let e_B := boundaryRangeHomeomorph n
  let w : Set.range (realizationMap
      (le_top : standardSuccSimplexBoundary n ≤ standardSimplex (n + 1))) :=
    ⟨iteratedBarycentricSubdivisionHomeomorph (standardSimplex (n + 1)) m
      (realizationMap (supSkeleton_le (subdivSimplex n m) (subdivBoundarySubcomplex n m)
        (subdivBoundarySubcomplex_le n m) 0) z),
      relZero_mem_boundary_range z hz⟩
  have hval : subdivBoundaryZeroMap n m f ptVert z = f (e_B.symm w) := by
    simp [subdivBoundaryZeroMap, hz, e_B, w]
  have hpf := DFunLike.congr_fun hh_ext (e_B.symm w)
  simp only [ContinuousMap.comp_apply, coe_realizationContinuousMap] at hpf
  have heB : realizationMap
      (le_top : standardSuccSimplexBoundary n ≤ standardSimplex (n + 1)) (e_B.symm w) = w.1 :=
    congrArg Subtype.val (e_B.apply_symm_apply w)
  rw [hval, ← hpf, heB]

private theorem exists_mem_support_subdivBoundaryZeroMap_of_notMem {n m : ℕ} {X : Type u}
    [TopologicalSpace X] (f : C(Realization (standardSuccSimplexBoundary n), X))
    (ptVert : iteratedSubdivisionVertex (standardSimplex (n + 1)) m → X)
    {z : Realization (subdivRelZeroSkeleton n m)}
    (hz : z.1.support ∉ subdivBoundarySubcomplex n m) :
    ∃ a ∈ z.1.support, subdivBoundaryZeroMap n m f ptVert z = ptVert a := by
  let M₀ := subdivRelZeroSkeleton n m
  have hne : z.1.support.Nonempty := M₀.isRelLowerSet_faces.prop_of_mem (support_mem M₀ z)
  exact ⟨Classical.choose hne, Classical.choose_spec hne, by simp [subdivBoundaryZeroMap, hz]⟩

private def relZeroRangeHomeomorph (n m : ℕ) :
    Realization (subdivRelZeroSkeleton n m) ≃ₜ
      Set.range (realizationMap (supSkeleton_le (subdivSimplex n m) (subdivBoundarySubcomplex n m)
        (subdivBoundarySubcomplex_le n m) 0)) :=
  (isClosedEmbedding_realizationMap (supSkeleton_le (subdivSimplex n m)
    (subdivBoundarySubcomplex n m) (subdivBoundarySubcomplex_le n m) 0)).isEmbedding.toHomeomorph

private theorem symm_boundary_mem_relZero_range (n m : ℕ)
    (y : Realization (standardSuccSimplexBoundary n)) :
    (iteratedBarycentricSubdivisionHomeomorph (standardSimplex (n + 1)) m).symm
      (realizationMap (le_top : standardSuccSimplexBoundary n ≤ standardSimplex (n + 1)) y) ∈
      Set.range (realizationMap (supSkeleton_le (subdivSimplex n m) (subdivBoundarySubcomplex n m)
        (subdivBoundarySubcomplex_le n m) 0)) := by
  rw [mem_range_realizationMap]
  have hL_mem : ((iteratedBarycentricSubdivisionHomeomorph (standardSimplex (n + 1)) m).symm
      (realizationMap (le_top : standardSuccSimplexBoundary n ≤ standardSimplex (n + 1))
        y)).1.support ∈ subdivBoundarySubcomplex n m := by
    refine (mem_iteratedSubdivisionSubcomplex_support_iff (standardSimplex (n + 1))
      (standardSuccSimplexBoundary n).toPreAbstractSimplicialComplex m _).mp ?_
    rw [(iteratedBarycentricSubdivisionHomeomorph (standardSimplex (n + 1)) m).apply_symm_apply,
      realizationMap_val, mem_toPreAbstractSimplicialComplex]
    exact support_mem (standardSuccSimplexBoundary n) y
  exact le_supSkeleton (subdivSimplex n m) (subdivBoundarySubcomplex n m)
    (subdivBoundarySubcomplex_le n m) 0 hL_mem

private def subdivBoundaryInclusion (n m : ℕ) :
    C(Realization (standardSuccSimplexBoundary n), Realization (subdivRelZeroSkeleton n m)) :=
  let e_M₀ := relZeroRangeHomeomorph n m
  let homeo_m := iteratedBarycentricSubdivisionHomeomorph (standardSimplex (n + 1)) m
  let ι_bd := realizationContinuousMap
    (le_top : standardSuccSimplexBoundary n ≤ standardSimplex (n + 1))
  ⟨fun y ↦ e_M₀.symm ⟨homeo_m.symm (ι_bd y), symm_boundary_mem_relZero_range n m y⟩,
    e_M₀.symm.continuous.comp
      ((homeo_m.symm.continuous.comp ι_bd.continuous).subtype_mk
        (symm_boundary_mem_relZero_range n m))⟩

private theorem realizationMap_subdivBoundaryInclusion (n m : ℕ)
    (y : Realization (standardSuccSimplexBoundary n)) :
    realizationMap (supSkeleton_le (subdivSimplex n m) (subdivBoundarySubcomplex n m)
        (subdivBoundarySubcomplex_le n m) 0) (subdivBoundaryInclusion n m y) =
      (iteratedBarycentricSubdivisionHomeomorph (standardSimplex (n + 1)) m).symm
        (realizationMap (le_top : standardSuccSimplexBoundary n ≤ standardSimplex (n + 1)) y) :=
  congrArg Subtype.val ((relZeroRangeHomeomorph n m).apply_symm_apply _)

private theorem subdivBoundaryInclusion_origin (n m : ℕ) :
    subdivBoundaryInclusion n m (standardSuccSimplexBoundaryOrigin n) =
      vertex (subdivRelZeroSkeleton n m)
        (iteratedSingletonVertex (standardSimplex (n + 1)) m 0) := by
  let hM₀K := supSkeleton_le (subdivSimplex n m) (subdivBoundarySubcomplex n m)
    (subdivBoundarySubcomplex_le n m) 0
  refine realizationMap_injective hM₀K ?_
  change realizationMap hM₀K (subdivBoundaryInclusion n m
      (vertex (standardSuccSimplexBoundary n) 0)) = _
  rw [realizationMap_subdivBoundaryInclusion, realizationMap_vertex,
    iteratedBarycentricSubdivisionHomeomorph_symm_vertex, realizationMap_vertex]

private theorem subdivBoundaryZeroMap_comp_inclusion (n m : ℕ) {X : Type u} [TopologicalSpace X]
    (f : C(Realization (standardSuccSimplexBoundary n), X))
    (ptVert : iteratedSubdivisionVertex (standardSimplex (n + 1)) m → X) :
    (subdivBoundaryZeroMap n m f ptVert).comp (subdivBoundaryInclusion n m) = f := by
  ext y
  let z := subdivBoundaryInclusion n m y
  have hz : z.1.support ∈ subdivBoundarySubcomplex n m := by
    have hsup : (realizationMap (supSkeleton_le (subdivSimplex n m) (subdivBoundarySubcomplex n m)
        (subdivBoundarySubcomplex_le n m) 0) z).1.support = z.1.support := by
      rw [realizationMap_val]
    rw [← hsup, realizationMap_subdivBoundaryInclusion]
    refine (mem_iteratedSubdivisionSubcomplex_support_iff (standardSimplex (n + 1))
      (standardSuccSimplexBoundary n).toPreAbstractSimplicialComplex m _).mp ?_
    rw [(iteratedBarycentricSubdivisionHomeomorph (standardSimplex (n + 1)) m).apply_symm_apply,
      realizationMap_val, mem_toPreAbstractSimplicialComplex]
    exact support_mem (standardSuccSimplexBoundary n) y
  change subdivBoundaryZeroMap n m f ptVert z = f y
  let e_B := boundaryRangeHomeomorph n
  have hval : subdivBoundaryZeroMap n m f ptVert z =
      f (e_B.symm ⟨iteratedBarycentricSubdivisionHomeomorph (standardSimplex (n + 1)) m
        (realizationMap (supSkeleton_le (subdivSimplex n m) (subdivBoundarySubcomplex n m)
          (subdivBoundarySubcomplex_le n m) 0) z),
        relZero_mem_boundary_range z hz⟩) := by
    simp [subdivBoundaryZeroMap, hz, e_B]
  rw [hval]
  congr 1
  apply e_B.injective
  rw [e_B.apply_symm_apply]
  apply Subtype.ext
  change iteratedBarycentricSubdivisionHomeomorph (standardSimplex (n + 1)) m
      (realizationMap (supSkeleton_le (subdivSimplex n m) (subdivBoundarySubcomplex n m)
        (subdivBoundarySubcomplex_le n m) 0) z) =
    realizationMap (le_top : standardSuccSimplexBoundary n ≤ standardSimplex (n + 1)) y
  rw [realizationMap_subdivBoundaryInclusion,
    (iteratedBarycentricSubdivisionHomeomorph (standardSimplex (n + 1)) m).apply_symm_apply]

private theorem mk_genLoopOfSimplexBoundaryMap_congr {n : ℕ} [NeZero n] {X : Type u}
    [TopologicalSpace X] {x₀ : X}
    {f₁ f₂ : C(Realization (standardSuccSimplexBoundary n), X)} (h : f₁ = f₂)
    (hf₁ : f₁ (standardSuccSimplexBoundaryOrigin n) = x₀)
    (hf₂ : f₂ (standardSuccSimplexBoundaryOrigin n) = x₀) :
    (⟦genLoopOfSimplexBoundaryMap f₁ hf₁⟧ : π_ n X x₀) =
      (⟦genLoopOfSimplexBoundaryMap f₂ hf₂⟧ : π_ n X x₀) := by
  subst h
  rfl

end SubdivisionHelpers

/-! ### Normal-cover kernel refinement -/

/-- On a paracompact Hausdorff $LC^{n-1}$ space `X` (`n ≥ 1`), for every basepoint `x₀ : X` and
every open cover `𝒰` of `X`, there exists a normal pointed open cover `𝒱` of `(X, x₀)` whose
canonical nerve homomorphism `p_{𝒱#} : π_n(X, x₀) →* π_n(|N(𝒱)|, [V₀])` has kernel contained in the
relative Spanier group `π_n^{Sp}(𝒰, x₀)`. -/
theorem exists_normalCover_canonicalHom_ker_le_relSpanierGroup (n : ℕ) [NeZero n]
    {X : Type u} [TopologicalSpace X] [ParacompactSpace X] [T2Space X]
    (hLC : IsLC ((n - 1 : ℕ) : ℕ∞) X) (x₀ : X) (𝒰 : OpenCover X) :
    ∃ 𝒱 : NormalPointedOpenCover X x₀,
      (𝒱.1.canonicalHom 𝒱.2 n).ker ≤ relSpanierGroup n 𝒰 x₀ := by
  obtain ⟨W_chain, V_chain, hW_last, hV_chain, hW_chain⟩ := 𝒰.exists_extension_cover_chain n hLC
  obtain ⟨𝒱_cov, h𝒱_bstar⟩ := (W_chain 0).exists_isBarycentricStarRefinement
  obtain ⟨V₀, hV₀, hx₀_V₀⟩ := 𝒱_cov.exists_mem x₀
  let 𝒱_pt : PointedOpenCover X x₀ := ⟨𝒱_cov, V₀, hV₀, hx₀_V₀⟩
  let 𝒱 : NormalPointedOpenCover X x₀ := 𝒱_pt.toNormal
  refine ⟨𝒱, fun g hg ↦ ?_⟩
  let p_𝒱 : C(X, Realization 𝒱.1.nerve) := 𝒱.2.chooseCanonicalMap
  have hp_𝒱 : 𝒱.1.IsCanonicalMap p_𝒱 := 𝒱.2.isCanonicalMap_chooseCanonicalMap
  obtain ⟨f, hf, rfl⟩ := exists_simplexBoundaryMap_of_pi g
  have hker : 𝒱.1.canonicalHom 𝒱.2 n (⟦genLoopOfSimplexBoundaryMap f hf⟧ : π_ n X x₀) = 1 :=
    MonoidHom.mem_ker.mp hg
  rw [PointedOpenCover.canonicalHom_def,
    mapHom_mk_genLoopOfSimplexBoundaryMap p_𝒱 hp_𝒱.map_basepoint f hf] at hker
  have hnull : (p_𝒱.comp f).Nullhomotopic :=
    (mk_genLoopOfSimplexBoundaryMap_eq_one_iff_nullhomotopic (p_𝒱.comp f) _).mp hker
  obtain ⟨h, hh_ext⟩ := exists_standardSimplex_extension_of_nullhomotopic (p_𝒱.comp f) hnull
  obtain ⟨m, ψ, hψ_approx⟩ := exists_simplicialApproximation h
  let K := subdivSimplex n m
  let L := subdivBoundarySubcomplex n m
  let hL := subdivBoundarySubcomplex_le n m
  let M₀ := subdivRelZeroSkeleton n m
  let homeo_m := iteratedBarycentricSubdivisionHomeomorph (standardSimplex (n + 1)) m
  let ptVert : iteratedSubdivisionVertex (standardSimplex (n + 1)) m → X :=
    fun a ↦ Classical.choose (ψ a).2.2
  have hptVert : ∀ a, ptVert a ∈ ((ψ a).1 : Set X) := fun a ↦ Classical.choose_spec (ψ a).2.2
  let f₀ : C(Realization M₀, X) := subdivBoundaryZeroMap n m f ptVert
  have hf₀ : ∀ σ ∈ K, σ.card = n + 2 →
      ∃ U₀ ∈ W_chain 0, ∀ z : Realization M₀, z.1.support ⊆ σ → f₀ z ∈ U₀ := by
    intro σ hσK hσcard
    let b_σ : Realization K :=
      ⟨faceBarycenter K ⟨σ, hσK⟩, mem_realization_iff.mpr ⟨σ, hσK, faceBarycenter_mem K ⟨σ, hσK⟩⟩⟩
    have hb_supp : ∀ a ∈ σ, ψ a ∈ (h (homeo_m b_σ)).1.support := fun a ha ↦ by
      refine hψ_approx.mem_support ((K.mem_openStarRealization_iff_mem_support).mp ?_)
      rw [mem_openStarRealization]
      change 0 < faceBarycenter K ⟨σ, hσK⟩ a
      rw [faceBarycenter_apply]
      simp only [ha, ↓reduceIte]
      have hpos : 0 < σ.card := by omega
      positivity
    obtain ⟨-, x_σ, hx_σ⟩ := OpenCover.mem_nerve_iff.mp (support_mem 𝒱.1.nerve (h (homeo_m b_σ)))
    rw [mem_iInter₂] at hx_σ
    obtain ⟨U₀, hU₀, hstar_U₀⟩ := h𝒱_bstar.exists_star_singleton_subset x_σ
    have hψ_sub_U₀ : ∀ a ∈ σ, ((ψ a).1 : Set X) ⊆ U₀ := fun a ha ↦
      (OpenCover.subset_star_singleton_of_mem (ψ a).2.1 (hx_σ (ψ a) (hb_supp a ha))).trans hstar_U₀
    refine ⟨U₀, hU₀, fun z hzσ ↦ ?_⟩
    by_cases hzL : z.1.support ∈ L
    · have hne : z.1.support.Nonempty := M₀.isRelLowerSet_faces.prop_of_mem (support_mem M₀ z)
      obtain ⟨a, ha⟩ := hne
      refine hψ_sub_U₀ a (hzσ ha) ((PointedOpenCover.isCanonicalMap_def.mp hp_𝒱).1 (ψ a) ?_)
      change p_𝒱 (f₀ z) ∈ 𝒱.1.nerve.openStarRealization (ψ a)
      rw [map_subdivBoundaryZeroMap_of_mem hh_ext hzL]
      refine hψ_approx.mapsTo a ((K.mem_openStarRealization_iff_mem_support).mpr ?_)
      rwa [realizationMap_val]
    · obtain ⟨a, ha, hfa⟩ := exists_mem_support_subdivBoundaryZeroMap_of_notMem f ptVert hzL
      change subdivBoundaryZeroMap n m f ptVert z ∈ U₀
      rw [hfa]
      exact hψ_sub_U₀ a (hzσ ha) (hptVert a)
  obtain ⟨f_n, hf_n_ext, hf_n_cov⟩ := exists_extension_skeleton_of_isPure_succ
    (isPure_subdivSimplex n m) hL (card_le_of_mem_subdivBoundarySubcomplex n m)
    W_chain V_chain hV_chain hW_chain f₀ hf₀
  have hf_n_𝒰 : ∀ σ ∈ K, σ.card = n + 2 →
      ∃ U ∈ 𝒰, ∀ z : Realization (K.skeleton n), z.1.support ⊆ σ → f_n z ∈ U :=
    hW_last ▸ hf_n_cov
  let hM₀_skel : M₀ ≤ K.skeleton n := supSkeleton_le_skeleton_of_card_le K L hL
    (card_le_of_mem_subdivBoundarySubcomplex n m) (Nat.zero_le n)
  let ι_B : C(Realization (standardSuccSimplexBoundary n), Realization (K.skeleton n)) :=
    (realizationContinuousMap hM₀_skel).comp (subdivBoundaryInclusion n m)
  have hι_B : ι_B (standardSuccSimplexBoundaryOrigin n) =
      vertex (K.skeleton n) (iteratedSingletonVertex (standardSimplex (n + 1)) m 0) := by
    change realizationMap hM₀_skel (subdivBoundaryInclusion n m
      (standardSuccSimplexBoundaryOrigin n)) = _
    rw [subdivBoundaryInclusion_origin, realizationMap_vertex]
  have hf_n_comp : f_n.comp ι_B = f := by
    change (f_n.comp (realizationContinuousMap hM₀_skel)).comp (subdivBoundaryInclusion n m) = f
    rw [hf_n_ext]
    exact subdivBoundaryZeroMap_comp_inclusion n m f ptVert
  have hf_n_base : f_n (vertex (K.skeleton n)
      (iteratedSingletonVertex (standardSimplex (n + 1)) m 0)) = x₀ := by
    rw [← hι_B, ← ContinuousMap.comp_apply, hf_n_comp, hf]
  have hmem := mapHom_mem_relSpanierGroup_of_forall_simplex_subset m n 𝒰 f_n hf_n_base hf_n_𝒰
    (⟦genLoopOfSimplexBoundaryMap ι_B hι_B⟧)
  rw [mapHom_mk_genLoopOfSimplexBoundaryMap f_n hf_n_base ι_B hι_B,
    mk_genLoopOfSimplexBoundaryMap_congr hf_n_comp _ hf] at hmem
  exact hmem

/-! ### Equality of Spanier groups and the shape kernel -/

/-- On a paracompact Hausdorff $LC^{n-1}$ space `X` (`n ≥ 1`), the `n`-th shape kernel `ker(Ψ_n)` is
contained in `relSpanierGroup n 𝒰 x₀` for every open cover `𝒰` of `X`. -/
theorem shapeKernel_le_relSpanierGroup (n : ℕ) [NeZero n] {X : Type u}
    [TopologicalSpace X] [ParacompactSpace X] [T2Space X]
    (hLC : IsLC ((n - 1 : ℕ) : ℕ∞) X) (x₀ : X) (𝒰 : OpenCover X) :
    shapeKernel n X x₀ ≤ relSpanierGroup n 𝒰 x₀ := by
  obtain ⟨𝒱, h𝒱⟩ := exists_normalCover_canonicalHom_ker_le_relSpanierGroup n hLC x₀ 𝒰
  intro g hg
  exact h𝒱 (MonoidHom.mem_ker.mpr ((mem_shapeKernel_iff_forall_normal.mp hg) 𝒱))

/-- On a paracompact Hausdorff $LC^{n-1}$ space `X` (`n ≥ 1`), the `n`-th shape kernel `ker(Ψ_n)` is
contained in the `n`-th Spanier group `π_n^{Sp}(X, x₀)`. -/
theorem shapeKernel_le_spanierGroup (n : ℕ) [NeZero n] (X : Type u)
    [TopologicalSpace X] [ParacompactSpace X] [T2Space X]
    (hLC : IsLC ((n - 1 : ℕ) : ℕ∞) X) (x₀ : X) :
    shapeKernel n X x₀ ≤ spanierGroup n X x₀ :=
  fun _ hg ↦ (mem_spanierGroup_iff n).mpr fun 𝒰 ↦ shapeKernel_le_relSpanierGroup n hLC x₀ 𝒰 hg

/-- Equality of the `n`-th Spanier group and the `n`-th Čech shape kernel: for `n ≥ 1` and any
pointed paracompact Hausdorff $LC^{n-1}$ space `(X, x₀)`, `π_n^{Sp}(X, x₀) = ker(Ψ_n)`. -/
theorem spanierGroup_eq_shapeKernel (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X]
    [ParacompactSpace X] [T2Space X] (hLC : IsLC ((n - 1 : ℕ) : ℕ∞) X) (x₀ : X) :
    spanierGroup n X x₀ = shapeKernel n X x₀ :=
  le_antisymm (spanierGroup_le_shapeKernel n X x₀) (shapeKernel_le_spanierGroup n X hLC x₀)

/-! ### Polyhedral approximation characterization and `π_n`-shape injectivity -/

/-- Every element of `spanierGroup n X x₀` maps to `1` under any based continuous map into the weak
realization of any abstract simplicial complex (in any universe). -/
theorem mapHom_realization_eq_one_of_mem_spanierGroup {n : ℕ} [NeZero n] {X : Type u}
    [TopologicalSpace X] {x₀ : X} {g : π_ n X x₀}
    (hg : g ∈ spanierGroup n X x₀) {ι : Type*} (K : AbstractSimplicialComplex ι)
    (k₀ : Realization K) (f : C(X, Realization K)) (hf : f x₀ = k₀) :
    HomotopyGroup.mapHom f hf g = 1 :=
  mapHom_realization_eq_one_of_mem_shapeKernel (spanierGroup_le_shapeKernel n X x₀ hg) K k₀ f hf

/-- Polyhedral approximation characterization of `π_n^{Sp}(X, x₀)`: on a paracompact Hausdorff
$LC^{n-1}$ space (`n ≥ 1`), an element `g ∈ π_n(X, x₀)` belongs to `spanierGroup n X x₀` if and
only if `f_#(g) = 1` for every based continuous map `f : (X, x₀) → (|K|, k₀)` into the weak
realization of an abstract simplicial complex `K`. -/
theorem mem_spanierGroup_iff_forall_realization {n : ℕ} [NeZero n] {X : Type u}
    [TopologicalSpace X] [ParacompactSpace X] [T2Space X]
    (hLC : IsLC ((n - 1 : ℕ) : ℕ∞) X) {x₀ : X} {g : π_ n X x₀} :
    g ∈ spanierGroup n X x₀ ↔
      ∀ {ι : Type u} (K : AbstractSimplicialComplex ι) (k₀ : Realization K)
        (f : C(X, Realization K)) (hf : f x₀ = k₀), HomotopyGroup.mapHom f hf g = 1 := by
  rw [spanierGroup_eq_shapeKernel n X hLC x₀]
  exact mem_shapeKernel_iff_forall_realization

/-- On a paracompact Hausdorff $LC^{n-1}$ space (`n ≥ 1`), `(X, x₀)` is `π_n`-shape injective if
and only if `spanierGroup n X x₀ = ⊥`. -/
theorem isPiShapeInjective_iff_spanierGroup_eq_bot {n : ℕ} [NeZero n] {X : Type u}
    [TopologicalSpace X] [ParacompactSpace X] [T2Space X]
    (hLC : IsLC ((n - 1 : ℕ) : ℕ∞) X) {x₀ : X} :
    IsPiShapeInjective n X x₀ ↔ spanierGroup n X x₀ = ⊥ := by
  rw [isPiShapeInjective_iff_shapeKernel_eq_bot, spanierGroup_eq_shapeKernel n X hLC x₀]

end Papers.arxiv_2208_06645
end
end
