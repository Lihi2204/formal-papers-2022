module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Aguyar Brix, Pete Gautam, "On strong
   shift equivalence for row-finite graphs and C*-algebras", arXiv:2212.05481v1,
   https://arxiv.org/abs/2212.05481, DOI: https://doi.org/10.2140/involve.2024.17.293. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GraphCStarAlgebra.MultiplierCorner
public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Analysis.CStarAlgebra.Action.Basic

/-!
# Corner, Equivariant, and Diagonal Morita Equivalence of $C^*$-Algebras

Formalizes the corner, equivariant, and diagonal-preserving Morita-equivalence notions for
graph and general $C^*$-algebras from `main.tex`
(`arXiv:2212.05481v1`, Section 2, Subsection *Morita equivalence*), modeled on
`NonUnitalCStarAlgebra`, multiplier algebras `𝓜(ℂ, C)`, continuous circle actions
`TauCeti.CStarAction Circle`, and distinguished $*$-subalgebras `NonUnitalStarSubalgebra ℂ`:

1. **Corner Morita equivalence (`AreCornerMoritaEquivalent`)**: existence of a linking
   $C^*$-algebra $C$, complementary full multiplier projections $P_1, P_2 \in M(C)$, and
   $*$-isomorphisms $A_1 \simeq_{\star} P_1 C P_1$ and $A_2 \simeq_{\star} P_2 C P_2$. We prove
   symmetry, $*$-isomorphism transfer, equivalence with Rieffel's strong Morita equivalence
   (`CStarAlgebra.IsMoritaEquivalent`), and invariance of topological simplicity
   (`CStarAlgebra.IsTopologicallySimple`).
2. **Equivariant corner Morita equivalence (`AreEquivariantCornerMoritaEquivalent`)**:
   existence of a circle action $\gamma$ on the linking algebra $C$ intertwined by both corner
   $*$-isomorphisms.
3. **Diagonal-preserving corner Morita equivalence (`AreDiagonalCornerMoritaEquivalent`)**:
   existence of a distinguished $*$-subalgebra $\mathcal{D}(C) \subseteq C$ satisfying
   $\pi_i(\mathcal{D}_i) = P_i \mathcal{D}(C)$, together with the compression equivalence
   `fst_image_eq_compressCLM_image_of_commute` showing that
   $P_i \mathcal{D}(C) = P_i \mathcal{D}(C) P_i$ whenever $P_i$ commutes with $\mathcal{D}(C)$.

## Main declarations

- `AreCornerMoritaEquivalent`, `areCornerMoritaEquivalent_def`,
  `AreCornerMoritaEquivalent.symm`, `AreCornerMoritaEquivalent.of_starAlgEquiv_left`,
  `AreCornerMoritaEquivalent.of_starAlgEquiv_right`,
  `AreCornerMoritaEquivalent.starAlgEquiv_congr_left`,
  `AreCornerMoritaEquivalent.starAlgEquiv_congr_right`,
  `AreCornerMoritaEquivalent.isTopologicallySimple_iff`,
  `isMoritaEquivalent_of_starAlgEquiv_multiplierCorner`,
  `AreCornerMoritaEquivalent.exists_isMoritaEquivalent`,
  `AreCornerMoritaEquivalent.isMoritaEquivalent`.
- `AreEquivariantCornerMoritaEquivalent`, `areEquivariantCornerMoritaEquivalent_def`,
  `AreEquivariantCornerMoritaEquivalent.symm`,
  `AreEquivariantCornerMoritaEquivalent.toAreCornerMoritaEquivalent`,
  `AreEquivariantCornerMoritaEquivalent.of_starAlgEquiv_left`,
  `AreEquivariantCornerMoritaEquivalent.of_starAlgEquiv_right`.
- `AreDiagonalCornerMoritaEquivalent`, `areDiagonalCornerMoritaEquivalent_def`,
  `fst_image_eq_compressCLM_image_of_commute`,
  `compressCLM_image_eq_inter_multiplierCorner`,
  `fst_image_eq_inter_multiplierCorner_of_commute`,
  `AreDiagonalCornerMoritaEquivalent.symm`,
  `AreDiagonalCornerMoritaEquivalent.toAreCornerMoritaEquivalent`,
  `AreDiagonalCornerMoritaEquivalent.of_compressCLM`,
  `AreDiagonalCornerMoritaEquivalent.of_starAlgEquiv_left`,
  `AreDiagonalCornerMoritaEquivalent.of_starAlgEquiv_right`.

## Source correspondence

- `main.tex` (`arXiv:2212.05481v1`,
  Subsection *Morita equivalence*, lines 149–157):
  - Corner Morita equivalence (line 150): `AreCornerMoritaEquivalent`.
  - Equivariant Morita equivalence (lines 151–153): `AreEquivariantCornerMoritaEquivalent`.
  - Diagonal-preserving Morita equivalence (lines 155–156):
    `AreDiagonalCornerMoritaEquivalent`, `fst_image_eq_compressCLM_image_of_commute`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05481

open CStarAlgebra Filter Topology MulOpposite
open scoped CStarAlgebra ComplexOrder ComplexStarModule MultiplierAlgebra

universe u₁ u₂

/-! ### 1. Corner Morita Equivalence via Complementary Full Multiplier Projections -/

section CornerMorita

/-- Two (possibly non-unital) complex $C^*$-algebras $A_1$ and $A_2$ are *corner Morita
equivalent* if there exist a linking $C^*$-algebra $C$, complementary full $*$-projections
$P_1, P_2 \in M(C)$, and $*$-isomorphisms $\pi_1 : A_1 \simeq_{\star} P_1 C P_1$ and
$\pi_2 : A_2 \simeq_{\star} P_2 C P_2$. -/
@[expose] def AreCornerMoritaEquivalent (A₁ : Type u₁) (A₂ : Type u₂)
    [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂] : Prop :=
  ∃ (C : Type (max u₁ u₂)) (_ : NonUnitalCStarAlgebra C) (P₁ P₂ : 𝓜(ℂ, C))
    (hP₁ : P₁.IsFullProjection) (hP₂ : P₂.IsFullProjection),
    DoubleCentralizer.AreComplementaryProjections P₁ P₂ ∧
      Nonempty (A₁ ≃⋆ₐ[ℂ] hP₁.isStarProjection.multiplierCorner) ∧
      Nonempty (A₂ ≃⋆ₐ[ℂ] hP₂.isStarProjection.multiplierCorner)

/-- Definitional unfolding of `AreCornerMoritaEquivalent`. -/
theorem areCornerMoritaEquivalent_def (A₁ : Type u₁) (A₂ : Type u₂)
    [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂] :
    AreCornerMoritaEquivalent A₁ A₂ ↔
      ∃ (C : Type (max u₁ u₂)) (_ : NonUnitalCStarAlgebra C) (P₁ P₂ : 𝓜(ℂ, C))
        (hP₁ : P₁.IsFullProjection) (hP₂ : P₂.IsFullProjection),
        DoubleCentralizer.AreComplementaryProjections P₁ P₂ ∧
          Nonempty (A₁ ≃⋆ₐ[ℂ] hP₁.isStarProjection.multiplierCorner) ∧
          Nonempty (A₂ ≃⋆ₐ[ℂ] hP₂.isStarProjection.multiplierCorner) :=
  Iff.rfl

/-- Symmetry of `AreCornerMoritaEquivalent`. -/
@[symm]
theorem AreCornerMoritaEquivalent.symm {A₁ : Type u₁} {A₂ : Type u₂}
    [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂]
    (h : AreCornerMoritaEquivalent A₁ A₂) : AreCornerMoritaEquivalent A₂ A₁ := by
  rcases h with ⟨C, _, P₁, P₂, hP₁, hP₂, hComp, h₁, h₂⟩
  exact ⟨C, inferInstance, P₂, P₁, hP₂, hP₁, hComp.symm, h₂, h₁⟩

/-- Transfer `AreCornerMoritaEquivalent` along a $*$-isomorphism on the left. -/
theorem AreCornerMoritaEquivalent.of_starAlgEquiv_left {A₁ B₁ : Type u₁} {A₂ : Type u₂}
    [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra B₁] [NonUnitalCStarAlgebra A₂]
    (e : B₁ ≃⋆ₐ[ℂ] A₁) (h : AreCornerMoritaEquivalent A₁ A₂) :
    AreCornerMoritaEquivalent B₁ A₂ := by
  rcases h with ⟨C, _, P₁, P₂, hP₁, hP₂, hComp, ⟨π₁⟩, ⟨π₂⟩⟩
  exact ⟨C, inferInstance, P₁, P₂, hP₁, hP₂, hComp, ⟨e.trans π₁⟩, ⟨π₂⟩⟩

/-- Transfer `AreCornerMoritaEquivalent` along a $*$-isomorphism on the right. -/
theorem AreCornerMoritaEquivalent.of_starAlgEquiv_right {A₁ : Type u₁} {A₂ B₂ : Type u₂}
    [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂] [NonUnitalCStarAlgebra B₂]
    (e : B₂ ≃⋆ₐ[ℂ] A₂) (h : AreCornerMoritaEquivalent A₁ A₂) :
    AreCornerMoritaEquivalent A₁ B₂ := by
  rcases h with ⟨C, _, P₁, P₂, hP₁, hP₂, hComp, ⟨π₁⟩, ⟨π₂⟩⟩
  exact ⟨C, inferInstance, P₁, P₂, hP₁, hP₂, hComp, ⟨π₁⟩, ⟨e.trans π₂⟩⟩

/-- Invariance of `AreCornerMoritaEquivalent` under $*$-isomorphisms on the left. -/
theorem AreCornerMoritaEquivalent.starAlgEquiv_congr_left {A₁ B₁ : Type u₁} {A₂ : Type u₂}
    [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra B₁] [NonUnitalCStarAlgebra A₂]
    (e : A₁ ≃⋆ₐ[ℂ] B₁) :
    AreCornerMoritaEquivalent A₁ A₂ ↔ AreCornerMoritaEquivalent B₁ A₂ :=
  ⟨AreCornerMoritaEquivalent.of_starAlgEquiv_left e.symm,
    AreCornerMoritaEquivalent.of_starAlgEquiv_left e⟩

/-- Invariance of `AreCornerMoritaEquivalent` under $*$-isomorphisms on the right. -/
theorem AreCornerMoritaEquivalent.starAlgEquiv_congr_right {A₁ : Type u₁} {A₂ B₂ : Type u₂}
    [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂] [NonUnitalCStarAlgebra B₂]
    (e : A₂ ≃⋆ₐ[ℂ] B₂) :
    AreCornerMoritaEquivalent A₁ A₂ ↔ AreCornerMoritaEquivalent A₁ B₂ :=
  ⟨AreCornerMoritaEquivalent.of_starAlgEquiv_right e.symm,
    AreCornerMoritaEquivalent.of_starAlgEquiv_right e⟩

/-- **Topological simplicity invariance** under corner Morita equivalence: if $A_1$ and $A_2$ are
corner Morita equivalent, then $A_1$ is topologically simple if and only if $A_2$ is topologically
simple. -/
theorem AreCornerMoritaEquivalent.isTopologicallySimple_iff {A₁ : Type u₁} {A₂ : Type u₂}
    [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂]
    (h : AreCornerMoritaEquivalent A₁ A₂) :
    IsTopologicallySimple A₁ ↔ IsTopologicallySimple A₂ := by
  rcases h with ⟨C, _, P₁, P₂, hP₁, hP₂, _, ⟨π₁⟩, ⟨π₂⟩⟩
  exact π₁.isTopologicallySimple_iff.trans
    (hP₁.isTopologicallySimple_iff.symm.trans
      (hP₂.isTopologicallySimple_iff.trans π₂.isTopologicallySimple_iff.symm))

/-- Any $*$-isomorphism $\pi : A \simeq_{\star} P C P$ onto a full multiplier corner induces
Rieffel's strong Morita equivalence `CStarAlgebra.IsMoritaEquivalent A C`. -/
theorem isMoritaEquivalent_of_starAlgEquiv_multiplierCorner {A : Type u₁} {C : Type u₂}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {P : 𝓜(ℂ, C)} (hP : P.IsFullProjection)
    (π : A ≃⋆ₐ[ℂ] hP.isStarProjection.multiplierCorner) :
    IsMoritaEquivalent A C := by
  have := hP.isStarProjection.isHereditary_multiplierCorner.imprimitivityBimodule
    hP.isFull_multiplierCorner
  exact IsMoritaEquivalent.ofLeftEquiv π
    hP.isStarProjection.isHereditary_multiplierCorner.associatedRightIdeal

/-- Given a corner Morita equivalence between $A_1$ and $A_2$, the linking $C^*$-algebra $C$
(equipped with its spectral order) is strongly Morita equivalent in the sense of Rieffel to both
$A_1$ and $A_2$. -/
theorem AreCornerMoritaEquivalent.exists_isMoritaEquivalent {A₁ : Type u₁} {A₂ : Type u₂}
    [NonUnitalCStarAlgebra A₁] [PartialOrder A₁] [StarOrderedRing A₁]
    [NonUnitalCStarAlgebra A₂] [PartialOrder A₂] [StarOrderedRing A₂]
    (h : AreCornerMoritaEquivalent A₁ A₂) :
    ∃ (C : Type (max u₁ u₂)) (_ : NonUnitalCStarAlgebra C)
      (_ : PartialOrder C) (_ : StarOrderedRing C),
      IsMoritaEquivalent A₁ C ∧ IsMoritaEquivalent A₂ C := by
  rcases h with ⟨C, _, P₁, P₂, hP₁, hP₂, _, ⟨π₁⟩, ⟨π₂⟩⟩
  let _ : PartialOrder C := CStarAlgebra.spectralOrder C
  have _instSO : StarOrderedRing C := CStarAlgebra.spectralOrderedRing C
  exact ⟨C, inferInstance, inferInstance, inferInstance,
    isMoritaEquivalent_of_starAlgEquiv_multiplierCorner hP₁ π₁,
    isMoritaEquivalent_of_starAlgEquiv_multiplierCorner hP₂ π₂⟩

section CornerImprimitivityBimodule

private def cornerBimoduleSubmodule {C : Type*} [NonUnitalCStarAlgebra C]
    (P₁ P₂ : 𝓜(ℂ, C)) : Submodule ℂ C where
  carrier := {c : C | P₁.fst c = c ∧ P₂.snd c = c}
  add_mem' {x y} hx hy := ⟨by rw [map_add, hx.1, hy.1], by rw [map_add, hx.2, hy.2]⟩
  zero_mem' := ⟨map_zero _, map_zero _⟩
  smul_mem' c {x} hx := ⟨by rw [map_smul, hx.1], by rw [map_smul, hx.2]⟩

private lemma isClosed_cornerBimoduleSubmodule {C : Type*} [NonUnitalCStarAlgebra C]
    (P₁ P₂ : 𝓜(ℂ, C)) : IsClosed (cornerBimoduleSubmodule P₁ P₂ : Set C) :=
  (isClosed_eq P₁.fst.continuous continuous_id).inter
    (isClosed_eq P₂.snd.continuous continuous_id)

private lemma coe_fst_snd_eq {C : Type*} [NonUnitalCStarAlgebra C]
    (P₁ P₂ : 𝓜(ℂ, C)) (c : C) :
    ((P₁.fst (P₂.snd c) : C) : 𝓜(ℂ, C)) = P₁ * (c : 𝓜(ℂ, C)) * P₂ := by
  calc ((P₁.fst (P₂.snd c) : C) : 𝓜(ℂ, C))
      = P₁ * ((P₂.snd c : C) : 𝓜(ℂ, C)) :=
        (DoubleCentralizer.mul_coe_eq_coe_fst P₁ (P₂.snd c)).symm
    _ = P₁ * ((c : 𝓜(ℂ, C)) * P₂) := by rw [DoubleCentralizer.coe_mul_eq_coe_snd]
    _ = P₁ * (c : 𝓜(ℂ, C)) * P₂ := (mul_assoc _ _ _).symm

private lemma coe_star_mul_eq_P₁ {C : Type*} [NonUnitalCStarAlgebra C]
    {P₁ P₂ : 𝓜(ℂ, C)} (hP₁ : IsStarProjection P₁) (x : cornerBimoduleSubmodule P₁ P₂) :
    ((star (x : C) : C) : 𝓜(ℂ, C)) = ((star (x : C) : C) : 𝓜(ℂ, C)) * P₁ := by
  have hx : ((x : C) : 𝓜(ℂ, C)) = P₁ * ((x : C) : 𝓜(ℂ, C)) := by
    rw [DoubleCentralizer.mul_coe_eq_coe_fst, x.2.1]
  calc ((star (x : C) : C) : 𝓜(ℂ, C)) = star ((x : C) : 𝓜(ℂ, C)) :=
        DoubleCentralizer.coe_star (𝕜 := ℂ) (x : C)
    _ = star (P₁ * ((x : C) : 𝓜(ℂ, C))) := by rw [← hx]
    _ = star ((x : C) : 𝓜(ℂ, C)) * star P₁ := star_mul _ _
    _ = ((star (x : C) : C) : 𝓜(ℂ, C)) * P₁ := by
        rw [hP₁.isSelfAdjoint.star_eq, ← DoubleCentralizer.coe_star (𝕜 := ℂ) (x : C)]

private lemma coe_star_mul_eq_P₂ {C : Type*} [NonUnitalCStarAlgebra C]
    {P₁ P₂ : 𝓜(ℂ, C)} (hP₂ : IsStarProjection P₂) (x : cornerBimoduleSubmodule P₁ P₂) :
    ((star (x : C) : C) : 𝓜(ℂ, C)) = P₂ * ((star (x : C) : C) : 𝓜(ℂ, C)) := by
  have hx : ((x : C) : 𝓜(ℂ, C)) = ((x : C) : 𝓜(ℂ, C)) * P₂ := by
    rw [DoubleCentralizer.coe_mul_eq_coe_snd, x.2.2]
  calc ((star (x : C) : C) : 𝓜(ℂ, C)) = star ((x : C) : 𝓜(ℂ, C)) :=
        DoubleCentralizer.coe_star (𝕜 := ℂ) (x : C)
    _ = star (((x : C) : 𝓜(ℂ, C)) * P₂) := by rw [← hx]
    _ = star P₂ * star ((x : C) : 𝓜(ℂ, C)) := star_mul _ _
    _ = P₂ * ((star (x : C) : C) : 𝓜(ℂ, C)) := by
        rw [hP₂.isSelfAdjoint.star_eq, ← DoubleCentralizer.coe_star (𝕜 := ℂ) (x : C)]

private lemma dense_span_of_compress_equiv {A C : Type*}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra C]
    {B : NonUnitalStarSubalgebra ℂ C} [IsClosed (B : Set C)]
    (π : A ≃⋆ₐ[ℂ] B) {K : C →L[ℂ] C} {G S : Set C}
    (hK_fix : ∀ b ∈ B, K b = b) (hK_mem : ∀ z : C, K z ∈ B)
    (hK_gen : ∀ z ∈ G, K z ∈ Submodule.span ℂ S)
    (hG_dense : Dense (Submodule.span ℂ G : Set C))
    (hS_sub : S ⊆ B) {T : Submodule ℂ A}
    (hS_T : ∀ s (hs : s ∈ S), π.symm ⟨s, hS_sub hs⟩ ∈ T) :
    T.topologicalClosure = ⊤ := by
  refine Submodule.dense_iff_topologicalClosure_eq_top.mp fun a ↦ ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hmem_cl : ((π a : B) : C) ∈ closure (K '' (Submodule.span ℂ G : Set C)) := by
    rw [← hK_fix ((π a : B) : C) (π a).2]
    exact image_closure_subset_closure_image K.continuous ⟨(π a : B), hG_dense _, rfl⟩
  obtain ⟨w, ⟨z, hz_span, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hmem_cl ε hε
  have hKz_span : K z ∈ Submodule.span ℂ S := by
    refine Submodule.span_induction hK_gen (by simp)
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
      (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hz_span
  have hS_le_B : Submodule.span ℂ S ≤ B.toNonUnitalSubalgebra.toSubmodule :=
    Submodule.span_le.mpr hS_sub
  have hw_T : ∀ c (hc : c ∈ Submodule.span ℂ S), π.symm ⟨c, hS_le_B hc⟩ ∈ T := by
    intro c hc
    refine Submodule.span_induction (fun s hs ↦ hS_T s hs)
      (by change π.symm (0 : B) ∈ T; rw [map_zero]; exact T.zero_mem)
      (fun u v hu hv hTu hTv ↦ by
        change π.symm ((⟨u, hS_le_B hu⟩ : B) + ⟨v, hS_le_B hv⟩) ∈ T
        rw [map_add]; exact T.add_mem hTu hTv)
      (fun r u hu hTu ↦ by
        change π.symm (r • (⟨u, hS_le_B hu⟩ : B)) ∈ T
        rw [map_smul]; exact T.smul_mem r hTu) hc
  refine ⟨π.symm ⟨K z, hK_mem z⟩, hw_T (K z) hKz_span, ?_⟩
  have hπ : dist (π a) (π (π.symm ⟨K z, hK_mem z⟩)) = dist a (π.symm ⟨K z, hK_mem z⟩) :=
    (StarAlgEquiv.isometry π).dist_eq a (π.symm ⟨K z, hK_mem z⟩)
  rw [← hπ, π.apply_symm_apply]
  exact hdist

private lemma mul_star_mem_corner₁ {C : Type*} [NonUnitalCStarAlgebra C]
    {P₁ P₂ : 𝓜(ℂ, C)} (hP₁ : IsStarProjection P₁)
    (x y : cornerBimoduleSubmodule P₁ P₂) :
    (y : C) * star (x : C) ∈ hP₁.multiplierCorner := by
  rw [hP₁.mem_multiplierCorner_iff]
  refine ⟨by rw [P₁.fst_mul, y.2.1], ?_⟩
  apply DoubleCentralizer.coe_injective (𝕜 := ℂ)
  calc (P₁.snd ((y : C) * star (x : C)) : 𝓜(ℂ, C))
      = (((y : C) * star (x : C) : C) : 𝓜(ℂ, C)) * P₁ :=
        (DoubleCentralizer.coe_mul_eq_coe_snd _ P₁).symm
    _ = ((y : C) : 𝓜(ℂ, C)) * (((star (x : C) : C) : 𝓜(ℂ, C)) * P₁) := by
        rw [DoubleCentralizer.coe_mul (𝕜 := ℂ), mul_assoc]
    _ = ((y : C) : 𝓜(ℂ, C)) * ((star (x : C) : C) : 𝓜(ℂ, C)) := by
        rw [← coe_star_mul_eq_P₁ hP₁ x]
    _ = (((y : C) * star (x : C) : C) : 𝓜(ℂ, C)) :=
        (DoubleCentralizer.coe_mul (𝕜 := ℂ) _ _).symm

private lemma star_mul_mem_corner₂ {C : Type*} [NonUnitalCStarAlgebra C]
    {P₁ P₂ : 𝓜(ℂ, C)} (hP₂ : IsStarProjection P₂)
    (x y : cornerBimoduleSubmodule P₁ P₂) :
    star (x : C) * (y : C) ∈ hP₂.multiplierCorner := by
  rw [hP₂.mem_multiplierCorner_iff]
  refine ⟨?_, by rw [P₂.snd_mul, y.2.2]⟩
  apply DoubleCentralizer.coe_injective (𝕜 := ℂ)
  calc (P₂.fst (star (x : C) * (y : C)) : 𝓜(ℂ, C))
      = P₂ * ((star (x : C) * (y : C) : C) : 𝓜(ℂ, C)) :=
        (DoubleCentralizer.mul_coe_eq_coe_fst P₂ _).symm
    _ = (P₂ * ((star (x : C) : C) : 𝓜(ℂ, C))) * ((y : C) : 𝓜(ℂ, C)) := by
        rw [DoubleCentralizer.coe_mul (𝕜 := ℂ), ← mul_assoc]
    _ = ((star (x : C) : C) : 𝓜(ℂ, C)) * ((y : C) : 𝓜(ℂ, C)) := by
        rw [← coe_star_mul_eq_P₂ hP₂ x]
    _ = ((star (x : C) * (y : C) : C) : 𝓜(ℂ, C)) :=
        (DoubleCentralizer.coe_mul (𝕜 := ℂ) _ _).symm

private lemma compress_full_right {A₂ C : Type*}
    [NonUnitalCStarAlgebra A₂] [NonUnitalCStarAlgebra C]
    {P₁ P₂ : 𝓜(ℂ, C)} (hP₁ : P₁.IsFullProjection) (hP₂ : P₂.IsFullProjection)
    (π₂ : A₂ ≃⋆ₐ[ℂ] hP₂.isStarProjection.multiplierCorner)
    {T : Submodule ℂ A₂}
    (hS_T : ∀ x y : cornerBimoduleSubmodule P₁ P₂,
      π₂.symm ⟨star (x : C) * (y : C), star_mul_mem_corner₂ hP₂.isStarProjection x y⟩ ∈ T) :
    T.topologicalClosure = ⊤ := by
  let hp₁ := hP₁.isStarProjection; let hp₂ := hP₂.isStarProjection
  let S : Set C := {c : C | ∃ x y : cornerBimoduleSubmodule P₁ P₂, star (x : C) * (y : C) = c}
  refine dense_span_of_compress_equiv π₂ (K := hp₂.compressCLM)
    (G := {z : C | ∃ u : C, ∃ b₁ ∈ hp₁.multiplierCorner, ∃ v : C, u * b₁ * v = z}) (S := S)
    (fun b hb ↦ hp₂.compressCLM_eq_self_iff.mpr hb) hp₂.compressCLM_mem_multiplierCorner
    (by
      rintro _ ⟨u, b₁, hb₁, v, rfl⟩
      let x₀ : cornerBimoduleSubmodule P₁ P₂ :=
        ⟨P₁.fst (P₂.snd (star u)), hp₁.fst_fst_apply _,
          by rw [← DoubleCentralizer.fst_snd_comm, hp₂.snd_snd_apply]⟩
      let y₀ : cornerBimoduleSubmodule P₁ P₂ :=
        ⟨b₁ * P₁.fst (P₂.snd v),
          by rw [P₁.fst_mul, (hp₁.mem_multiplierCorner_iff.mp hb₁).1],
          by rw [P₂.snd_mul, ← DoubleCentralizer.fst_snd_comm, hp₂.snd_snd_apply]⟩
      refine Submodule.subset_span ⟨x₀, y₀, ?_⟩
      apply DoubleCentralizer.coe_injective (𝕜 := ℂ)
      have hx₀_star : ((star (x₀ : C) : C) : 𝓜(ℂ, C)) = P₂ * (u : 𝓜(ℂ, C)) * P₁ := by
        calc ((star (x₀ : C) : C) : 𝓜(ℂ, C)) = star ((x₀ : C) : 𝓜(ℂ, C)) :=
              DoubleCentralizer.coe_star (𝕜 := ℂ) (x₀ : C)
          _ = star (P₁ * ((star u : C) : 𝓜(ℂ, C)) * P₂) := by rw [coe_fst_snd_eq P₁ P₂ (star u)]
          _ = P₂ * (u : 𝓜(ℂ, C)) * P₁ := by
              simp [star_mul, mul_assoc, hp₂.isSelfAdjoint.star_eq, hp₁.isSelfAdjoint.star_eq]
      have hy₀_coe : ((y₀ : C) : 𝓜(ℂ, C)) = (b₁ : 𝓜(ℂ, C)) * (P₁ * (v : 𝓜(ℂ, C)) * P₂) := by
        change ((b₁ * P₁.fst (P₂.snd v) : C) : 𝓜(ℂ, C)) = _
        rw [DoubleCentralizer.coe_mul (𝕜 := ℂ), coe_fst_snd_eq P₁ P₂ v]
      have hb₁_coe : P₁ * (b₁ : 𝓜(ℂ, C)) * P₁ = (b₁ : 𝓜(ℂ, C)) :=
        hp₁.mem_multiplierCorner_iff_coe.mp hb₁
      rw [DoubleCentralizer.coe_mul (𝕜 := ℂ), hx₀_star, hy₀_coe, hp₂.coe_compressCLM_apply]
      calc (P₂ * (u : 𝓜(ℂ, C)) * P₁) * ((b₁ : 𝓜(ℂ, C)) * (P₁ * (v : 𝓜(ℂ, C)) * P₂))
          = P₂ * (u : 𝓜(ℂ, C)) * (P₁ * (b₁ : 𝓜(ℂ, C)) * P₁) * (v : 𝓜(ℂ, C)) * P₂ := by
            noncomm_ring
        _ = P₂ * ((u * b₁ * v : C) : 𝓜(ℂ, C)) * P₂ := by
            rw [hb₁_coe]; simp only [DoubleCentralizer.coe_mul (𝕜 := ℂ)]; noncomm_ring)
    (NonUnitalStarSubalgebra.isFull_iff_dense_span_mul.mp hP₁.isFull_multiplierCorner)
    (by rintro _ ⟨x, y, rfl⟩; exact star_mul_mem_corner₂ hp₂ x y)
    (by rintro _ ⟨x, y, rfl⟩; exact hS_T x y)

private lemma compress_full_left {A₁ C : Type*}
    [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra C]
    {P₁ P₂ : 𝓜(ℂ, C)} (hP₁ : P₁.IsFullProjection) (hP₂ : P₂.IsFullProjection)
    (π₁ : A₁ ≃⋆ₐ[ℂ] hP₁.isStarProjection.multiplierCorner)
    {T : Submodule ℂ A₁}
    (hS_T : ∀ x y : cornerBimoduleSubmodule P₁ P₂,
      π₁.symm ⟨(y : C) * star (x : C), mul_star_mem_corner₁ hP₁.isStarProjection x y⟩ ∈ T) :
    T.topologicalClosure = ⊤ := by
  let hp₁ := hP₁.isStarProjection; let hp₂ := hP₂.isStarProjection
  let S : Set C := {c : C | ∃ x y : cornerBimoduleSubmodule P₁ P₂, (x : C) * star (y : C) = c}
  refine dense_span_of_compress_equiv π₁ (K := hp₁.compressCLM)
    (G := {z : C | ∃ u : C, ∃ b₂ ∈ hp₂.multiplierCorner, ∃ v : C, u * b₂ * v = z}) (S := S)
    (fun b hb ↦ hp₁.compressCLM_eq_self_iff.mpr hb) hp₁.compressCLM_mem_multiplierCorner
    (by
      rintro _ ⟨u, b₂, hb₂, v, rfl⟩
      let x₀ : cornerBimoduleSubmodule P₁ P₂ :=
        ⟨P₁.fst (P₂.snd u) * b₂,
          by rw [P₁.fst_mul, hp₁.fst_fst_apply],
          by rw [P₂.snd_mul, (hp₂.mem_multiplierCorner_iff.mp hb₂).2]⟩
      let y₀ : cornerBimoduleSubmodule P₁ P₂ :=
        ⟨P₁.fst (P₂.snd (star v)), hp₁.fst_fst_apply _,
          by rw [← DoubleCentralizer.fst_snd_comm, hp₂.snd_snd_apply]⟩
      refine Submodule.subset_span ⟨x₀, y₀, ?_⟩
      apply DoubleCentralizer.coe_injective (𝕜 := ℂ)
      have hx₀_coe : ((x₀ : C) : 𝓜(ℂ, C)) = (P₁ * (u : 𝓜(ℂ, C)) * P₂) * (b₂ : 𝓜(ℂ, C)) := by
        change ((P₁.fst (P₂.snd u) * b₂ : C) : 𝓜(ℂ, C)) = _
        rw [DoubleCentralizer.coe_mul (𝕜 := ℂ), coe_fst_snd_eq P₁ P₂ u]
      have hy₀_star : ((star (y₀ : C) : C) : 𝓜(ℂ, C)) = P₂ * (v : 𝓜(ℂ, C)) * P₁ := by
        calc ((star (y₀ : C) : C) : 𝓜(ℂ, C)) = star ((y₀ : C) : 𝓜(ℂ, C)) :=
              DoubleCentralizer.coe_star (𝕜 := ℂ) (y₀ : C)
          _ = star (P₁ * ((star v : C) : 𝓜(ℂ, C)) * P₂) := by rw [coe_fst_snd_eq P₁ P₂ (star v)]
          _ = P₂ * (v : 𝓜(ℂ, C)) * P₁ := by
              simp [star_mul, mul_assoc, hp₂.isSelfAdjoint.star_eq, hp₁.isSelfAdjoint.star_eq]
      have hb₂_coe : P₂ * (b₂ : 𝓜(ℂ, C)) * P₂ = (b₂ : 𝓜(ℂ, C)) :=
        hp₂.mem_multiplierCorner_iff_coe.mp hb₂
      rw [DoubleCentralizer.coe_mul (𝕜 := ℂ), hx₀_coe, hy₀_star, hp₁.coe_compressCLM_apply]
      calc ((P₁ * (u : 𝓜(ℂ, C)) * P₂) * (b₂ : 𝓜(ℂ, C))) * (P₂ * (v : 𝓜(ℂ, C)) * P₁)
          = P₁ * (u : 𝓜(ℂ, C)) * (P₂ * (b₂ : 𝓜(ℂ, C)) * P₂) * (v : 𝓜(ℂ, C)) * P₁ := by
            noncomm_ring
        _ = P₁ * ((u * b₂ * v : C) : 𝓜(ℂ, C)) * P₁ := by
            rw [hb₂_coe]; simp only [DoubleCentralizer.coe_mul (𝕜 := ℂ)]; noncomm_ring)
    (NonUnitalStarSubalgebra.isFull_iff_dense_span_mul.mp hP₂.isFull_multiplierCorner)
    (by rintro _ ⟨x, y, rfl⟩; exact mul_star_mem_corner₁ hp₁ y x)
    (by rintro _ ⟨x, y, rfl⟩; exact hS_T y x)

end CornerImprimitivityBimodule

/-- Corner Morita equivalence implies Rieffel's strong Morita equivalence
`CStarAlgebra.IsMoritaEquivalent A₁ A₂` directly via the linking $P_1 C P_2$ imprimitivity
bimodule transported along $\pi_1$ and $\pi_2$. -/
theorem AreCornerMoritaEquivalent.isMoritaEquivalent {A₁ : Type u₁} {A₂ : Type u₂}
    [NonUnitalCStarAlgebra A₁] [PartialOrder A₁] [StarOrderedRing A₁]
    [NonUnitalCStarAlgebra A₂] [PartialOrder A₂] [StarOrderedRing A₂]
    (h : AreCornerMoritaEquivalent A₁ A₂) :
    IsMoritaEquivalent A₁ A₂ := by
  rcases h with ⟨C, _, P₁, P₂, hP₁, hP₂, _, ⟨π₁⟩, ⟨π₂⟩⟩
  let _ : PartialOrder C := CStarAlgebra.spectralOrder C
  have _instSO : StarOrderedRing C := CStarAlgebra.spectralOrderedRing C
  let hp₁ := hP₁.isStarProjection; let hp₂ := hP₂.isStarProjection
  let B₁ := hp₁.multiplierCorner; let B₂ := hp₂.multiplierCorner
  let X := cornerBimoduleSubmodule P₁ P₂
  have _instCS : CompleteSpace X := (isClosed_cornerBimoduleSubmodule P₁ P₂).completeSpace_coe
  let smulL : SMul A₁ X := ⟨fun a x ↦ ⟨((π₁ a : B₁) : C) * (x : C),
    by rw [P₁.fst_mul, (hp₁.mem_multiplierCorner_iff.mp (π₁ a).2).1],
    by rw [P₂.snd_mul, x.2.2]⟩⟩
  let towerL : @IsScalarTower ℂ A₁ X _ smulL _ := ⟨fun c a x ↦ Subtype.ext <| by
    change ((π₁ (c • a) : B₁) : C) * (x : C) = c • (((π₁ a : B₁) : C) * (x : C))
    rw [map_smul, B₁.coe_smul, smul_mul_assoc]⟩
  let innerL : Inner A₁ X :=
    ⟨fun x y ↦ π₁.symm ⟨(y : C) * star (x : C), mul_star_mem_corner₁ hp₁ x y⟩⟩
  let modL : @CStarModule A₁ X _ _ _ _ _ _ smulL _ _ :=
    { toInner := innerL
      inner_add_right := fun {x y₁ y₂} ↦ by
        change π₁.symm ⟨((y₁ : C) + (y₂ : C)) * star (x : C), _⟩ =
          π₁.symm ⟨(y₁ : C) * star (x : C), _⟩ + π₁.symm ⟨(y₂ : C) * star (x : C), _⟩
        rw [← map_add]; exact congrArg π₁.symm (Subtype.ext (add_mul _ _ _))
      inner_self_nonneg := fun {x} ↦ by
        change 0 ≤ π₁.symm.toNonUnitalStarAlgHom ⟨(x : C) * star (x : C), _⟩
        rw [← map_zero π₁.symm.toNonUnitalStarAlgHom]
        refine OrderHomClass.mono π₁.symm.toNonUnitalStarAlgHom ?_
        change 0 ≤ (x : C) * star (x : C)
        simpa only [star_star] using star_mul_self_nonneg (star (x : C))
      inner_self := fun {x} ↦ by
        change π₁.symm ⟨(x : C) * star (x : C), _⟩ = 0 ↔ x = 0
        rw [map_eq_zero_iff π₁.symm π₁.symm.injective]
        refine ⟨fun h0 ↦ Subtype.ext <| norm_eq_zero.mp ?_, fun hx ↦ ?_⟩
        · have hn := CStarRing.norm_self_mul_star (x := (x : C))
          have hval : (x : C) * star (x : C) = 0 := congrArg (fun z : B₁ ↦ (z : C)) h0
          rw [hval, norm_zero] at hn; nlinarith [norm_nonneg (x : C)]
        · rw [hx]; exact Subtype.ext (by change (0 : C) * star 0 = 0; simp)
      inner_op_smul_right := fun {a x y} ↦ by
        change π₁.symm ⟨(((π₁ a : B₁) : C) * (y : C)) * star (x : C), _⟩ =
          a * π₁.symm ⟨(y : C) * star (x : C), _⟩
        conv_rhs => rw [← π₁.symm_apply_apply a, ← map_mul]
        exact congrArg π₁.symm (Subtype.ext (mul_assoc _ _ _))
      inner_smul_right_complex := fun {c x y} ↦ by
        change π₁.symm ⟨(c • (y : C)) * star (x : C), _⟩ =
          c • π₁.symm ⟨(y : C) * star (x : C), _⟩
        rw [← map_smul]; exact congrArg π₁.symm (Subtype.ext (smul_mul_assoc _ _ _))
      star_inner := fun x y ↦ by
        change star (π₁.symm ⟨(y : C) * star (x : C), _⟩) =
          π₁.symm ⟨(x : C) * star (y : C), _⟩
        rw [← map_star]; exact congrArg π₁.symm (Subtype.ext (by simp [star_mul]))
      norm_eq_sqrt_norm_inner_self := fun {x} ↦ by
        change ‖(x : C)‖ = √‖π₁.symm ⟨(x : C) * star (x : C), _⟩‖
        rw [(StarAlgEquiv.isometry π₁.symm).norm_map_of_map_zero (map_zero _)]
        change ‖(x : C)‖ = √‖(x : C) * star (x : C)‖
        rw [CStarRing.norm_self_mul_star, Real.sqrt_mul_self (norm_nonneg _)] }
  let smulR : SMul A₂ᵐᵒᵖ X := ⟨fun a x ↦ ⟨(x : C) * ((π₂ (unop a) : B₂) : C),
    by rw [P₁.fst_mul, x.2.1],
    by rw [P₂.snd_mul, (hp₂.mem_multiplierCorner_iff.mp (π₂ (unop a)).2).2]⟩⟩
  let towerR : @IsScalarTower ℂ A₂ᵐᵒᵖ X _ smulR _ := ⟨fun c a x ↦ Subtype.ext <| by
    change (x : C) * ((π₂ (unop (c • a)) : B₂) : C) =
      c • ((x : C) * ((π₂ (unop a) : B₂) : C))
    rw [unop_smul, map_smul, B₂.coe_smul, mul_smul_comm]⟩
  let commLR : @SMulCommClass A₁ A₂ᵐᵒᵖ X smulL smulR := ⟨fun a₁ a₂ x ↦ Subtype.ext
    (mul_assoc ((π₁ a₁ : B₁) : C) (x : C) ((π₂ (unop a₂) : B₂) : C)).symm⟩
  let innerR : Inner A₂ᵐᵒᵖ X :=
    ⟨fun x y ↦ op (π₂.symm ⟨star (x : C) * (y : C), star_mul_mem_corner₂ hp₂ x y⟩)⟩
  let modR : @CStarModule A₂ᵐᵒᵖ X _ _ _ _ _ _ smulR _ _ :=
    { toInner := innerR
      inner_add_right := fun {x y₁ y₂} ↦ by
        change op (π₂.symm ⟨star (x : C) * ((y₁ : C) + (y₂ : C)), _⟩) =
          op (π₂.symm ⟨star (x : C) * (y₁ : C), _⟩) + op (π₂.symm ⟨star (x : C) * (y₂ : C), _⟩)
        rw [← op_add, ← map_add]; exact congrArg op (congrArg π₂.symm (Subtype.ext (mul_add _ _ _)))
      inner_self_nonneg := fun {x} ↦ by
        change 0 ≤ op (π₂.symm.toNonUnitalStarAlgHom ⟨star (x : C) * (x : C), _⟩)
        rw [op_nonneg, ← map_zero π₂.symm.toNonUnitalStarAlgHom]
        exact OrderHomClass.mono π₂.symm.toNonUnitalStarAlgHom (star_mul_self_nonneg (x : C))
      inner_self := fun {x} ↦ by
        change op (π₂.symm ⟨star (x : C) * (x : C), _⟩) = 0 ↔ x = 0
        rw [MulOpposite.op_eq_zero_iff, map_eq_zero_iff π₂.symm π₂.symm.injective]
        refine ⟨fun h0 ↦ Subtype.ext <| norm_eq_zero.mp ?_, fun hx ↦ ?_⟩
        · have hn := CStarRing.norm_star_mul_self (x := (x : C))
          have hval : star (x : C) * (x : C) = 0 := congrArg (fun z : B₂ ↦ (z : C)) h0
          rw [hval, norm_zero] at hn; nlinarith [norm_nonneg (x : C)]
        · rw [hx]; exact Subtype.ext (by change star (0 : C) * 0 = 0; simp)
      inner_op_smul_right := fun {a x y} ↦ by
        change op (π₂.symm ⟨star (x : C) * ((y : C) * ((π₂ (unop a) : B₂) : C)), _⟩) =
          a * op (π₂.symm ⟨star (x : C) * (y : C), _⟩)
        conv_rhs => rw [← op_unop a, ← op_mul, ← π₂.symm_apply_apply (unop a), ← map_mul]
        exact congrArg op (congrArg π₂.symm (Subtype.ext (mul_assoc _ _ _).symm))
      inner_smul_right_complex := fun {c x y} ↦ by
        change op (π₂.symm ⟨star (x : C) * (c • (y : C)), _⟩) =
          c • op (π₂.symm ⟨star (x : C) * (y : C), _⟩)
        rw [← op_smul, ← map_smul]
        exact congrArg op (congrArg π₂.symm (Subtype.ext (mul_smul_comm _ _ _)))
      star_inner := fun x y ↦ by
        change star (op (π₂.symm ⟨star (x : C) * (y : C), _⟩)) =
          op (π₂.symm ⟨star (y : C) * (x : C), _⟩)
        rw [← op_star, ← map_star]
        exact congrArg op (congrArg π₂.symm (Subtype.ext (by simp [star_mul])))
      norm_eq_sqrt_norm_inner_self := fun {x} ↦ by
        change ‖(x : C)‖ = √‖op (π₂.symm ⟨star (x : C) * (x : C), _⟩)‖
        rw [MulOpposite.norm_op,
          (StarAlgEquiv.isometry π₂.symm).norm_map_of_map_zero (map_zero _)]
        change ‖(x : C)‖ = √‖star (x : C) * (x : C)‖
        rw [CStarRing.norm_star_mul_self, Real.sqrt_mul_self (norm_nonneg _)] }
  have himp : @ImprimitivityBimodule A₁ A₂ X _ _ _ _ _ _ _ _ _
      smulL towerL modL smulR towerR commLR modR :=
    @ImprimitivityBimodule.mk A₁ A₂ X _ _ _ _ _ _ _ _ _
      smulL towerL modL smulR towerR commLR modR
      (fun x y z ↦ Subtype.ext <| by
        change ((π₁ (π₁.symm ⟨(x : C) * star (y : C), _⟩) : B₁) : C) * (z : C) =
          (x : C) * ((π₂ (π₂.symm ⟨star (y : C) * (z : C), _⟩) : B₂) : C)
        rw [π₁.apply_symm_apply, π₂.apply_symm_apply]
        exact mul_assoc (x : C) (star (y : C)) (z : C))
      (compress_full_right hP₁ hP₂ π₂ fun x y ↦
        Submodule.subset_span ⟨(x, y), by dsimp only; rw [rightInner_def]; rfl⟩)
      (compress_full_left hP₁ hP₂ π₁ fun x y ↦
        Submodule.subset_span ⟨(y, x), by dsimp only; rw [leftInner_def]; rfl⟩)
  exact @IsMoritaEquivalent.of_imprimitivityBimodule A₁ A₂ _ _ _ _ _ _
    X _ _ _ smulL towerL modL smulR towerR commLR modR himp

end CornerMorita

/-! ### 2. Equivariant Morita Equivalence of Circle Actions -/

section EquivariantMorita

/-- Two circle actions $\alpha_1 : \mathbb{T} \curvearrowright A_1$ and
$\alpha_2 : \mathbb{T} \curvearrowright A_2$ on (possibly non-unital) complex $C^*$-algebras are
*equivariantly corner Morita equivalent* if there exist a linking $C^*$-algebra $C$, complementary
full projections $P_1, P_2 \in M(C)$, a circle action $\gamma : \mathbb{T} \curvearrowright C$,
and $*$-isomorphisms $\pi_i : A_i \simeq_{\star} P_i C P_i$ intertwining $\alpha_i$ with $\gamma$.
-/
@[expose] def AreEquivariantCornerMoritaEquivalent {A₁ : Type u₁} {A₂ : Type u₂}
    [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂]
    (α₁ : TauCeti.CStarAction Circle A₁) (α₂ : TauCeti.CStarAction Circle A₂) : Prop :=
  ∃ (C : Type (max u₁ u₂)) (_ : NonUnitalCStarAlgebra C) (P₁ P₂ : 𝓜(ℂ, C))
    (hP₁ : P₁.IsFullProjection) (hP₂ : P₂.IsFullProjection),
    DoubleCentralizer.AreComplementaryProjections P₁ P₂ ∧
      ∃ (γ : TauCeti.CStarAction Circle C)
        (π₁ : A₁ ≃⋆ₐ[ℂ] hP₁.isStarProjection.multiplierCorner)
        (π₂ : A₂ ≃⋆ₐ[ℂ] hP₂.isStarProjection.multiplierCorner),
        (∀ (z : Circle) (a₁ : A₁), (π₁ (α₁ z a₁) : C) = γ z (π₁ a₁ : C)) ∧
          (∀ (z : Circle) (a₂ : A₂), (π₂ (α₂ z a₂) : C) = γ z (π₂ a₂ : C))

/-- Definitional unfolding of `AreEquivariantCornerMoritaEquivalent`. -/
theorem areEquivariantCornerMoritaEquivalent_def {A₁ : Type u₁} {A₂ : Type u₂}
    [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂]
    (α₁ : TauCeti.CStarAction Circle A₁) (α₂ : TauCeti.CStarAction Circle A₂) :
    AreEquivariantCornerMoritaEquivalent α₁ α₂ ↔
      ∃ (C : Type (max u₁ u₂)) (_ : NonUnitalCStarAlgebra C) (P₁ P₂ : 𝓜(ℂ, C))
        (hP₁ : P₁.IsFullProjection) (hP₂ : P₂.IsFullProjection),
        DoubleCentralizer.AreComplementaryProjections P₁ P₂ ∧
          ∃ (γ : TauCeti.CStarAction Circle C)
            (π₁ : A₁ ≃⋆ₐ[ℂ] hP₁.isStarProjection.multiplierCorner)
            (π₂ : A₂ ≃⋆ₐ[ℂ] hP₂.isStarProjection.multiplierCorner),
            (∀ (z : Circle) (a₁ : A₁), (π₁ (α₁ z a₁) : C) = γ z (π₁ a₁ : C)) ∧
              (∀ (z : Circle) (a₂ : A₂), (π₂ (α₂ z a₂) : C) = γ z (π₂ a₂ : C)) :=
  Iff.rfl

/-- Symmetry of `AreEquivariantCornerMoritaEquivalent`. -/
@[symm]
theorem AreEquivariantCornerMoritaEquivalent.symm {A₁ : Type u₁} {A₂ : Type u₂}
    [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂]
    {α₁ : TauCeti.CStarAction Circle A₁} {α₂ : TauCeti.CStarAction Circle A₂}
    (h : AreEquivariantCornerMoritaEquivalent α₁ α₂) :
    AreEquivariantCornerMoritaEquivalent α₂ α₁ := by
  rcases h with ⟨C, _, P₁, P₂, hP₁, hP₂, hComp, γ, π₁, π₂, hα₁, hα₂⟩
  exact ⟨C, inferInstance, P₂, P₁, hP₂, hP₁, hComp.symm, γ, π₂, π₁, hα₂, hα₁⟩

/-- Forgetting the circle actions reduces equivariant corner Morita equivalence to corner Morita
equivalence. -/
theorem AreEquivariantCornerMoritaEquivalent.toAreCornerMoritaEquivalent
    {A₁ : Type u₁} {A₂ : Type u₂} [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂]
    {α₁ : TauCeti.CStarAction Circle A₁} {α₂ : TauCeti.CStarAction Circle A₂}
    (h : AreEquivariantCornerMoritaEquivalent α₁ α₂) :
    AreCornerMoritaEquivalent A₁ A₂ := by
  rcases h with ⟨C, _, P₁, P₂, hP₁, hP₂, hComp, _, π₁, π₂, _, _⟩
  exact ⟨C, inferInstance, P₁, P₂, hP₁, hP₂, hComp, ⟨π₁⟩, ⟨π₂⟩⟩

/-- Transfer `AreEquivariantCornerMoritaEquivalent` along an equivariant $*$-isomorphism on the
left. -/
theorem AreEquivariantCornerMoritaEquivalent.of_starAlgEquiv_left
    {A₁ B₁ : Type u₁} {A₂ : Type u₂}
    [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra B₁] [NonUnitalCStarAlgebra A₂]
    {α₁ : TauCeti.CStarAction Circle A₁} {β₁ : TauCeti.CStarAction Circle B₁}
    {α₂ : TauCeti.CStarAction Circle A₂}
    (e : B₁ ≃⋆ₐ[ℂ] A₁) (he : ∀ (z : Circle) (b : B₁), e (β₁ z b) = α₁ z (e b))
    (h : AreEquivariantCornerMoritaEquivalent α₁ α₂) :
    AreEquivariantCornerMoritaEquivalent β₁ α₂ := by
  rcases h with ⟨C, _, P₁, P₂, hP₁, hP₂, hComp, γ, π₁, π₂, hα₁, hα₂⟩
  refine ⟨C, inferInstance, P₁, P₂, hP₁, hP₂, hComp, γ, e.trans π₁, π₂, fun z b ↦ ?_, hα₂⟩
  change (π₁ (e (β₁ z b)) : C) = γ z (π₁ (e b) : C)
  rw [he z b, hα₁ z (e b)]

/-- Transfer `AreEquivariantCornerMoritaEquivalent` along an equivariant $*$-isomorphism on the
right. -/
theorem AreEquivariantCornerMoritaEquivalent.of_starAlgEquiv_right
    {A₁ : Type u₁} {A₂ B₂ : Type u₂}
    [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂] [NonUnitalCStarAlgebra B₂]
    {α₁ : TauCeti.CStarAction Circle A₁}
    {α₂ : TauCeti.CStarAction Circle A₂} {β₂ : TauCeti.CStarAction Circle B₂}
    (e : B₂ ≃⋆ₐ[ℂ] A₂) (he : ∀ (z : Circle) (b : B₂), e (β₂ z b) = α₂ z (e b))
    (h : AreEquivariantCornerMoritaEquivalent α₁ α₂) :
    AreEquivariantCornerMoritaEquivalent α₁ β₂ :=
  (h.symm.of_starAlgEquiv_left e he).symm

end EquivariantMorita

/-! ### 3. Diagonal-Preserving Morita Equivalence and Corner Compression -/

section DiagonalMorita

/-- Two pairs $(A_1, \mathcal{D}_1)$ and $(A_2, \mathcal{D}_2)$ of (possibly non-unital) complex
$C^*$-algebras with distinguished $*$-subalgebras $\mathcal{D}_i \subseteq A_i$ are *diagonal
corner Morita equivalent* if there exist a linking $C^*$-algebra $C$, complementary full projections
$P_1, P_2 \in M(C)$, a distinguished $*$-subalgebra $\mathcal{D}(C) \subseteq C$, and
$*$-isomorphisms $\pi_i : A_i \simeq_{\star} P_i C P_i$ satisfying
$\pi_i(\mathcal{D}_i) = P_i \mathcal{D}(C)$. -/
@[expose] def AreDiagonalCornerMoritaEquivalent {A₁ : Type u₁} {A₂ : Type u₂}
    [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂]
    (D₁ : NonUnitalStarSubalgebra ℂ A₁) (D₂ : NonUnitalStarSubalgebra ℂ A₂) : Prop :=
  ∃ (C : Type (max u₁ u₂)) (_ : NonUnitalCStarAlgebra C) (P₁ P₂ : 𝓜(ℂ, C))
    (hP₁ : P₁.IsFullProjection) (hP₂ : P₂.IsFullProjection),
    DoubleCentralizer.AreComplementaryProjections P₁ P₂ ∧
      ∃ (DC : NonUnitalStarSubalgebra ℂ C)
        (π₁ : A₁ ≃⋆ₐ[ℂ] hP₁.isStarProjection.multiplierCorner)
        (π₂ : A₂ ≃⋆ₐ[ℂ] hP₂.isStarProjection.multiplierCorner),
        Subtype.val '' (π₁ '' (D₁ : Set A₁)) = P₁.fst '' (DC : Set C) ∧
          Subtype.val '' (π₂ '' (D₂ : Set A₂)) = P₂.fst '' (DC : Set C)

/-- Definitional unfolding of `AreDiagonalCornerMoritaEquivalent`. -/
theorem areDiagonalCornerMoritaEquivalent_def {A₁ : Type u₁} {A₂ : Type u₂}
    [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂]
    (D₁ : NonUnitalStarSubalgebra ℂ A₁) (D₂ : NonUnitalStarSubalgebra ℂ A₂) :
    AreDiagonalCornerMoritaEquivalent D₁ D₂ ↔
      ∃ (C : Type (max u₁ u₂)) (_ : NonUnitalCStarAlgebra C) (P₁ P₂ : 𝓜(ℂ, C))
        (hP₁ : P₁.IsFullProjection) (hP₂ : P₂.IsFullProjection),
        DoubleCentralizer.AreComplementaryProjections P₁ P₂ ∧
          ∃ (DC : NonUnitalStarSubalgebra ℂ C)
            (π₁ : A₁ ≃⋆ₐ[ℂ] hP₁.isStarProjection.multiplierCorner)
            (π₂ : A₂ ≃⋆ₐ[ℂ] hP₂.isStarProjection.multiplierCorner),
            Subtype.val '' (π₁ '' (D₁ : Set A₁)) = P₁.fst '' (DC : Set C) ∧
              Subtype.val '' (π₂ '' (D₂ : Set A₂)) = P₂.fst '' (DC : Set C) :=
  Iff.rfl

/-- If a $*$-projection $P \in M(C)$ commutes pointwise with a $*$-subalgebra
$\mathcal{D}(C) \subseteq C$ (meaning `P.fst d = P.snd d` for all $d \in \mathcal{D}(C)$), then
the left-multiplied image $P \mathcal{D}(C)$ coincides with the compressed image
$P \mathcal{D}(C) P$ (`hP.compressCLM '' (DC : Set C)`). -/
theorem fst_image_eq_compressCLM_image_of_commute {C : Type*} [NonUnitalCStarAlgebra C]
    {P : 𝓜(ℂ, C)} (hP : IsStarProjection P) {DC : NonUnitalStarSubalgebra ℂ C}
    (hcomm : ∀ d ∈ DC, P.fst d = P.snd d) :
    P.fst '' (DC : Set C) = hP.compressCLM '' (DC : Set C) := by
  refine Set.image_congr fun d hd ↦ ?_
  rw [hP.compressCLM_apply, ← hcomm d hd, hP.fst_fst_apply]

/-- When a $*$-subalgebra $\mathcal{D}(C) \subseteq C$ is invariant under the corner compression
$c \mapsto P c P$ (`hP.compressCLM`), the compressed image $P \mathcal{D}(C) P$ equals the
intersection $\mathcal{D}(C) \cap P C P$. -/
theorem compressCLM_image_eq_inter_multiplierCorner {C : Type*} [NonUnitalCStarAlgebra C]
    {P : 𝓜(ℂ, C)} (hP : IsStarProjection P) {DC : NonUnitalStarSubalgebra ℂ C}
    (hinv : ∀ d ∈ DC, hP.compressCLM d ∈ DC) :
    hP.compressCLM '' (DC : Set C) = (DC : Set C) ∩ (hP.multiplierCorner : Set C) := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨hinv d hd, hP.compressCLM_mem_multiplierCorner d⟩
  · rintro ⟨hxD, hxC⟩
    exact ⟨x, hxD, hP.compressCLM_eq_self_iff.mpr hxC⟩

/-- If $P \in M(C)$ commutes pointwise with $\mathcal{D}(C)$ and preserves $\mathcal{D}(C)$ on the
left (`∀ d ∈ DC, P.fst d ∈ DC`), then $P \mathcal{D}(C) = \mathcal{D}(C) \cap P C P$. -/
theorem fst_image_eq_inter_multiplierCorner_of_commute {C : Type*} [NonUnitalCStarAlgebra C]
    {P : 𝓜(ℂ, C)} (hP : IsStarProjection P) {DC : NonUnitalStarSubalgebra ℂ C}
    (hcomm : ∀ d ∈ DC, P.fst d = P.snd d) (hinv : ∀ d ∈ DC, P.fst d ∈ DC) :
    P.fst '' (DC : Set C) = (DC : Set C) ∩ (hP.multiplierCorner : Set C) := by
  rw [fst_image_eq_compressCLM_image_of_commute hP hcomm]
  refine compressCLM_image_eq_inter_multiplierCorner hP fun d hd ↦ ?_
  rw [hP.compressCLM_apply, ← hcomm d hd, hP.fst_fst_apply]
  exact hinv d hd

/-- Symmetry of `AreDiagonalCornerMoritaEquivalent`. -/
@[symm]
theorem AreDiagonalCornerMoritaEquivalent.symm {A₁ : Type u₁} {A₂ : Type u₂}
    [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂]
    {D₁ : NonUnitalStarSubalgebra ℂ A₁} {D₂ : NonUnitalStarSubalgebra ℂ A₂}
    (h : AreDiagonalCornerMoritaEquivalent D₁ D₂) :
    AreDiagonalCornerMoritaEquivalent D₂ D₁ := by
  rcases h with ⟨C, _, P₁, P₂, hP₁, hP₂, hComp, DC, π₁, π₂, hD₁, hD₂⟩
  exact ⟨C, inferInstance, P₂, P₁, hP₂, hP₁, hComp.symm, DC, π₂, π₁, hD₂, hD₁⟩

/-- Forgetting the distinguished subalgebras reduces diagonal corner Morita equivalence to corner
Morita equivalence. -/
theorem AreDiagonalCornerMoritaEquivalent.toAreCornerMoritaEquivalent
    {A₁ : Type u₁} {A₂ : Type u₂} [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂]
    {D₁ : NonUnitalStarSubalgebra ℂ A₁} {D₂ : NonUnitalStarSubalgebra ℂ A₂}
    (h : AreDiagonalCornerMoritaEquivalent D₁ D₂) :
    AreCornerMoritaEquivalent A₁ A₂ := by
  rcases h with ⟨C, _, P₁, P₂, hP₁, hP₂, hComp, _, π₁, π₂, _, _⟩
  exact ⟨C, inferInstance, P₁, P₂, hP₁, hP₂, hComp, ⟨π₁⟩, ⟨π₂⟩⟩

/-- Construct `AreDiagonalCornerMoritaEquivalent` from compression equalities
$\pi_i(\mathcal{D}_i) = P_i \mathcal{D}(C) P_i$ whenever $P_1, P_2$ commute pointwise with
$\mathcal{D}(C)$. -/
theorem AreDiagonalCornerMoritaEquivalent.of_compressCLM
    {A₁ : Type u₁} {A₂ : Type u₂} [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂]
    {D₁ : NonUnitalStarSubalgebra ℂ A₁} {D₂ : NonUnitalStarSubalgebra ℂ A₂}
    (C : Type (max u₁ u₂)) [NonUnitalCStarAlgebra C]
    (P₁ P₂ : 𝓜(ℂ, C)) (hP₁ : P₁.IsFullProjection) (hP₂ : P₂.IsFullProjection)
    (hComp : DoubleCentralizer.AreComplementaryProjections P₁ P₂)
    (DC : NonUnitalStarSubalgebra ℂ C)
    (π₁ : A₁ ≃⋆ₐ[ℂ] hP₁.isStarProjection.multiplierCorner)
    (π₂ : A₂ ≃⋆ₐ[ℂ] hP₂.isStarProjection.multiplierCorner)
    (hcomm₁ : ∀ d ∈ DC, P₁.fst d = P₁.snd d)
    (hcomm₂ : ∀ d ∈ DC, P₂.fst d = P₂.snd d)
    (hD₁ : Subtype.val '' (π₁ '' (D₁ : Set A₁)) =
      hP₁.isStarProjection.compressCLM '' (DC : Set C))
    (hD₂ : Subtype.val '' (π₂ '' (D₂ : Set A₂)) =
      hP₂.isStarProjection.compressCLM '' (DC : Set C)) :
    AreDiagonalCornerMoritaEquivalent D₁ D₂ :=
  ⟨C, inferInstance, P₁, P₂, hP₁, hP₂, hComp, DC, π₁, π₂,
    hD₁.trans (fst_image_eq_compressCLM_image_of_commute hP₁.isStarProjection hcomm₁).symm,
    hD₂.trans (fst_image_eq_compressCLM_image_of_commute hP₂.isStarProjection hcomm₂).symm⟩

/-- Transfer `AreDiagonalCornerMoritaEquivalent` along a diagonal-preserving $*$-isomorphism on the
left. -/
theorem AreDiagonalCornerMoritaEquivalent.of_starAlgEquiv_left
    {A₁ B₁ : Type u₁} {A₂ : Type u₂}
    [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra B₁] [NonUnitalCStarAlgebra A₂]
    {D₁ : NonUnitalStarSubalgebra ℂ A₁} {D₁' : NonUnitalStarSubalgebra ℂ B₁}
    {D₂ : NonUnitalStarSubalgebra ℂ A₂}
    (e : B₁ ≃⋆ₐ[ℂ] A₁) (he : D₁'.map e.toNonUnitalStarAlgHom = D₁)
    (h : AreDiagonalCornerMoritaEquivalent D₁ D₂) :
    AreDiagonalCornerMoritaEquivalent D₁' D₂ := by
  rcases h with ⟨C, _, P₁, P₂, hP₁, hP₂, hComp, DC, π₁, π₂, hD₁, hD₂⟩
  refine ⟨C, inferInstance, P₁, P₂, hP₁, hP₂, hComp, DC, e.trans π₁, π₂, ?_, hD₂⟩
  have he_set : e '' (D₁' : Set B₁) = (D₁ : Set A₁) := by
    simpa [NonUnitalStarSubalgebra.coe_map] using congrArg SetLike.coe he
  rw [show (e.trans π₁) '' (D₁' : Set B₁) = π₁ '' (e '' (D₁' : Set B₁)) from
    (Set.image_image π₁ e (D₁' : Set B₁)).symm, he_set, hD₁]

/-- Transfer `AreDiagonalCornerMoritaEquivalent` along a diagonal-preserving $*$-isomorphism on the
right. -/
theorem AreDiagonalCornerMoritaEquivalent.of_starAlgEquiv_right
    {A₁ : Type u₁} {A₂ B₂ : Type u₂}
    [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂] [NonUnitalCStarAlgebra B₂]
    {D₁ : NonUnitalStarSubalgebra ℂ A₁}
    {D₂ : NonUnitalStarSubalgebra ℂ A₂} {D₂' : NonUnitalStarSubalgebra ℂ B₂}
    (e : B₂ ≃⋆ₐ[ℂ] A₂) (he : D₂'.map e.toNonUnitalStarAlgHom = D₂)
    (h : AreDiagonalCornerMoritaEquivalent D₁ D₂) :
    AreDiagonalCornerMoritaEquivalent D₁ D₂' :=
  (h.symm.of_starAlgEquiv_left e he).symm

end DiagonalMorita

end Papers.arxiv_2212_05481
