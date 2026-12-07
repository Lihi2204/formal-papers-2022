module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Richard Evan Schwartz, "Trisecting the 9-vertex complex projective plane", arXiv:2205.00595 (v4),
https://arxiv.org/abs/2205.00595v4. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2205_00595.RealCase

/-!
# Sequential Stellar Subdivision and Homeomorphisms to $\mathbb{R}\mathbb{P}^2$

Continuation of the formalization of Section 2 ("The Real Case") of Richard Evan Schwartz,
*Trisecting the $9$-vertex complex projective plane* (`arXiv:2205.00595v4`, lines 297–324):
* Sequential stellar subdivision equivalence `rp2SixSubdiv_eq_stellarSubdivision` and
  `S`-equivariant homeomorphism `rp2SubdivToOrig : |rp2SixSubdiv| ≃ₜ |RP²₆|`.
* Cone-by-cone piecewise-affine homeomorphism `rp2SubdivHomeoRealProjective : |rp2SixSubdiv| ≃ₜ RP²`
  sending `|B_j|` onto `β_j` and conjugating `S` to `Σ`, and `rp2SixHomeoRealProjective`.
-/

@[expose] public section
namespace Papers.arxiv_2205_00595.RealCase
open Metric Set Function Topology Finset TauCeti TauCeti.RealProjectiveSpace
open scoped LinearAlgebra.Projectivization
noncomputable section

/-! ### 4. Sequential Stellar Subdivision and Homeomorphisms to `RP²` -/
section RealizationHomeomorphisms
theorem stellarSubdivision_ofFacetsFinset {ι : Type*} [DecidableEq ι]
    (F : Finset (Finset ι)) (P : Finset ι) (v : ι) (hP : P.Nonempty) (hf : ∀ f ∈ F, v ∉ f) :
    (CP2Nine.ofFacetsFinset F).stellarSubdivision P v =
      CP2Nine.ofFacetsFinset (F.biUnion fun f ↦
        if P ⊆ f then P.image fun a ↦ insert v (f.erase a) else {f}) := by
  refine SetLike.ext fun τ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_stellarSubdivision_iff, CP2Nine.mem_ofFacetsFinset_iff,
    CP2Nine.mem_ofFacetsFinset_iff, CP2Nine.mem_ofFacetsFinset_iff]
  simp only [Finset.mem_biUnion]
  constructor
  · rintro (⟨hvτ, ⟨hτ, f, hfF, hτf⟩, hPτ⟩ | ⟨hvτ, hPτ, ⟨_, f, hfF, hτPf⟩⟩)
    · by_cases hPf : P ⊆ f
      · obtain ⟨a, haP, haτ⟩ := Finset.not_subset.1 hPτ
        exact ⟨hτ, insert v (f.erase a),
          ⟨f, hfF, by simp only [hPf, ↓reduceIte, Finset.mem_image]; exact ⟨a, haP, rfl⟩⟩,
          (Finset.subset_erase.2 ⟨hτf, haτ⟩).trans (Finset.subset_insert _ _)⟩
      · exact ⟨hτ, f, ⟨f, hfF, by simp only [hPf, ↓reduceIte, Finset.mem_singleton]⟩, hτf⟩
    · obtain ⟨a, haP, haτ⟩ := Finset.not_subset.1 hPτ
      have hPf : P ⊆ f := Finset.subset_union_right.trans hτPf
      refine ⟨⟨v, hvτ⟩, insert v (f.erase a),
        ⟨f, hfF, by simp only [hPf, ↓reduceIte, Finset.mem_image]; exact ⟨a, haP, rfl⟩⟩,
        fun x hx ↦ ?_⟩
      by_cases hxv : x = v
      · subst hxv; exact Finset.mem_insert_self _ _
      · have hxer : x ∈ τ.erase v := Finset.mem_erase.2 ⟨hxv, hx⟩
        exact Finset.mem_insert_of_mem (Finset.mem_erase.2
          ⟨fun h ↦ haτ (h ▸ hxer), hτPf (Finset.mem_union.2 (Or.inl hxer))⟩)
  · rintro ⟨hτ, g, ⟨f, hfF, hg⟩, hτg⟩
    by_cases hPf : P ⊆ f
    · simp only [hPf, ↓reduceIte, Finset.mem_image] at hg; obtain ⟨a, haP, rfl⟩ := hg
      have ha_n : a ∉ τ := fun haτ ↦ by
        rcases Finset.mem_insert.1 (hτg haτ) with hav | haf
        · exact hf f hfF (hav ▸ hPf haP)
        · exact (Finset.mem_erase.1 haf).1 rfl
      by_cases hvτ : v ∈ τ
      · right; refine ⟨hvτ, fun hs ↦ ha_n (Finset.mem_erase.1 (hs haP)).2,
          ⟨hP.mono Finset.subset_union_right, f, hfF, Finset.union_subset (fun x hx ↦ ?_) hPf⟩⟩
        rcases Finset.mem_insert.1 (hτg (Finset.mem_erase.1 hx).2) with h | h
        · exact absurd h (Finset.mem_erase.1 hx).1
        · exact (Finset.mem_erase.1 h).2
      · left; refine ⟨hvτ, ⟨hτ, f, hfF, fun x hx ↦ ?_⟩, fun hs ↦ ha_n (hs haP)⟩
        rcases Finset.mem_insert.1 (hτg hx) with rfl | hxf
        · exact absurd hx hvτ
        · exact (Finset.mem_erase.1 hxf).2
    · simp only [hPf, ↓reduceIte, Finset.mem_singleton] at hg; subst hg
      left; exact ⟨fun hv ↦ hf g hfF (hτg hv), ⟨hτ, g, hfF, hτg⟩, fun hs ↦ hPf (hs.trans hτg)⟩
/-- Abbreviation for pre-abstract simplicial complexes on `RP2SubdivVertex`. -/
abbrev SubdivComplex := PreAbstractSimplicialComplex RP2SubdivVertex
/-- Original `RP²₆` embedded in `RP2SubdivVertex` via `RP2SubdivVertex.orig`. -/
def rp2SubdivBase : SubdivComplex := rp2Six.toPreAbstractSimplicialComplex.map .orig
/-- Step 1 of the sequential stellar subdivision: star `{1, 2, 3}` at `[123]`. -/
def rp2SubdivStep1 : SubdivComplex :=
  rp2SubdivBase.stellarSubdivision {.orig 0, .orig 1, .orig 2} .center123
/-- Step 2 of the sequential stellar subdivision: star `{1, 2}` at `[12]`. -/
def rp2SubdivStep2 : SubdivComplex := rp2SubdivStep1.stellarSubdivision {.orig 0, .orig 1} .mid12
/-- Step 3 of the sequential stellar subdivision: star `{1, 3}` at `[13]`. -/
def rp2SubdivStep3 : SubdivComplex := rp2SubdivStep2.stellarSubdivision {.orig 0, .orig 2} .mid13
/-- Step 4 of the sequential stellar subdivision: star `{2, 3}` at `[23]`. -/
def rp2SubdivStep4 : SubdivComplex := rp2SubdivStep3.stellarSubdivision {.orig 1, .orig 2} .mid23
/-- Facet list produced by starring a simplex `P` at a fresh vertex `v`. -/
def starFacets (F : Finset (Finset RP2SubdivVertex))
    (P : Finset RP2SubdivVertex) (v : RP2SubdivVertex) : Finset (Finset RP2SubdivVertex) :=
  F.biUnion fun f ↦ if P ⊆ f then P.image fun a ↦ insert v (f.erase a) else {f}
/-- Facet list of `RP²₆` embedded into `RP2SubdivVertex`. -/
def rp2BaseFacets : Finset (Finset RP2SubdivVertex) :=
  rp2SixFacets.image (Finset.image RP2SubdivVertex.orig)
/-- Facet list after starring `{1, 2, 3}` at `[123]`. -/
def rp2Step1Facets := starFacets rp2BaseFacets {.orig 0, .orig 1, .orig 2} .center123
/-- Facet list after starring `{1, 2}` at `[12]`. -/
def rp2Step2Facets := starFacets rp2Step1Facets {.orig 0, .orig 1} .mid12
/-- Facet list after starring `{1, 3}` at `[13]`. -/
def rp2Step3Facets := starFacets rp2Step2Facets {.orig 0, .orig 2} .mid13
/-- Facet list after starring `{2, 3}` at `[23]`. -/
def rp2Step4Facets := starFacets rp2Step3Facets {.orig 1, .orig 2} .mid23
private abbrev o := RP2SubdivVertex.orig
private lemma rp2BaseFacets_eq : rp2BaseFacets =
    { {o 0, o 1, o 2}, {o 0, o 1, o 5}, {o 1, o 2, o 3}, {o 2, o 0, o 4}, {o 0, o 3, o 5},
      {o 1, o 4, o 3}, {o 2, o 5, o 4}, {o 0, o 3, o 4}, {o 1, o 4, o 5},
      {o 2, o 5, o 3} } := by
  dsimp only [rp2BaseFacets, o]; rw [rp2SixFacets_def]; decide
private lemma rp2Step1Facets_eq : rp2Step1Facets =
    { {o 0, o 1, .center123}, {o 0, o 2, .center123}, {o 1, o 2, .center123}, {o 0, o 1, o 5},
      {o 1, o 2, o 3}, {o 2, o 0, o 4}, {o 0, o 3, o 5}, {o 1, o 4, o 3}, {o 2, o 5, o 4},
      {o 0, o 3, o 4}, {o 1, o 4, o 5}, {o 2, o 5, o 3} } := by
  rw [rp2Step1Facets, rp2BaseFacets_eq, starFacets]; decide
private lemma rp2Step2Facets_eq : rp2Step2Facets =
    { {o 0, .mid12, .center123}, {o 1, .mid12, .center123}, {o 0, o 2, .center123},
      {o 1, o 2, .center123}, {o 0, .mid12, o 5}, {o 1, .mid12, o 5}, {o 1, o 2, o 3},
      {o 2, o 0, o 4}, {o 0, o 3, o 5}, {o 1, o 4, o 3}, {o 2, o 5, o 4}, {o 0, o 3, o 4},
      {o 1, o 4, o 5}, {o 2, o 5, o 3} } := by
  rw [rp2Step2Facets, rp2Step1Facets_eq, starFacets]; decide
private lemma rp2Step3Facets_eq : rp2Step3Facets =
    { {o 0, .mid12, .center123}, {o 1, .mid12, .center123}, {o 0, .mid13, .center123},
      {o 2, .mid13, .center123}, {o 1, o 2, .center123}, {o 0, .mid12, o 5}, {o 1, .mid12, o 5},
      {o 1, o 2, o 3}, {o 0, .mid13, o 4}, {o 2, .mid13, o 4}, {o 0, o 3, o 5}, {o 1, o 4, o 3},
      {o 2, o 5, o 4}, {o 0, o 3, o 4}, {o 1, o 4, o 5}, {o 2, o 5, o 3} } := by
  rw [rp2Step3Facets, rp2Step2Facets_eq, starFacets]; decide
private lemma rp2Step4Facets_eq : rp2Step4Facets = rp2SixSubdivFacets := by
  rw [rp2Step4Facets, rp2Step3Facets_eq, starFacets, rp2SixSubdivFacets_def]; decide
private lemma rp2Base_fresh : ∀ f ∈ rp2BaseFacets, (.center123 : RP2SubdivVertex) ∉ f := by
  rw [rp2BaseFacets_eq]; intro f hf; fin_cases hf <;> decide
private lemma rp2Step1_fresh : ∀ f ∈ rp2Step1Facets, (.mid12 : RP2SubdivVertex) ∉ f := by
  rw [rp2Step1Facets_eq]; intro f hf; fin_cases hf <;> decide
private lemma rp2Step2_fresh : ∀ f ∈ rp2Step2Facets, (.mid13 : RP2SubdivVertex) ∉ f := by
  rw [rp2Step2Facets_eq]; intro f hf; fin_cases hf <;> decide
private lemma rp2Step3_fresh : ∀ f ∈ rp2Step3Facets, (.mid23 : RP2SubdivVertex) ∉ f := by
  rw [rp2Step3Facets_eq]; intro f hf; fin_cases hf <;> decide
lemma rp2SubdivBase_eq : rp2SubdivBase = CP2Nine.ofFacetsFinset rp2BaseFacets := by
  rw [rp2SubdivBase, rp2Six_def, CP2Nine.map_ofFacetsFinset]; rfl
lemma rp2SubdivStep1_eq : rp2SubdivStep1 = CP2Nine.ofFacetsFinset rp2Step1Facets := by
  rw [rp2SubdivStep1, rp2SubdivBase_eq]
  exact stellarSubdivision_ofFacetsFinset _ _ _ (Finset.insert_nonempty _ _) rp2Base_fresh
lemma rp2SubdivStep2_eq : rp2SubdivStep2 = CP2Nine.ofFacetsFinset rp2Step2Facets := by
  rw [rp2SubdivStep2, rp2SubdivStep1_eq]
  exact stellarSubdivision_ofFacetsFinset _ _ _ (Finset.insert_nonempty _ _) rp2Step1_fresh
lemma rp2SubdivStep3_eq : rp2SubdivStep3 = CP2Nine.ofFacetsFinset rp2Step3Facets := by
  rw [rp2SubdivStep3, rp2SubdivStep2_eq]
  exact stellarSubdivision_ofFacetsFinset _ _ _ (Finset.insert_nonempty _ _) rp2Step2_fresh
lemma rp2SubdivStep4_eq : rp2SubdivStep4 = CP2Nine.ofFacetsFinset rp2Step4Facets := by
  rw [rp2SubdivStep4, rp2SubdivStep3_eq]
  exact stellarSubdivision_ofFacetsFinset _ _ _ (Finset.insert_nonempty _ _) rp2Step3_fresh
theorem rp2SixSubdiv_eq_stellarSubdivision :
    rp2SixSubdiv.toPreAbstractSimplicialComplex = rp2SubdivStep4 := by
  rw [rp2SixSubdiv_def, rp2SubdivStep4_eq, rp2Step4Facets_eq]
lemma rp2Step_mem_and_fresh :
    ({.orig 0, .orig 1, .orig 2} : Finset RP2SubdivVertex) ∈ rp2SubdivBase ∧
      ({.center123} : Finset RP2SubdivVertex) ∉ rp2SubdivBase ∧
      ({.orig 0, .orig 1} : Finset RP2SubdivVertex) ∈ rp2SubdivStep1 ∧
      ({.mid12} : Finset RP2SubdivVertex) ∉ rp2SubdivStep1 ∧
      ({.orig 0, .orig 2} : Finset RP2SubdivVertex) ∈ rp2SubdivStep2 ∧
      ({.mid13} : Finset RP2SubdivVertex) ∉ rp2SubdivStep2 ∧
      ({.orig 1, .orig 2} : Finset RP2SubdivVertex) ∈ rp2SubdivStep3 ∧
      ({.mid23} : Finset RP2SubdivVertex) ∉ rp2SubdivStep3 := by
  rw [rp2SubdivBase_eq, rp2SubdivStep1_eq, rp2SubdivStep2_eq, rp2SubdivStep3_eq]
  have hfresh {F : Finset (Finset RP2SubdivVertex)} {v : RP2SubdivVertex}
      (h : ∀ g ∈ F, v ∉ g) : ({v} : Finset RP2SubdivVertex) ∉ CP2Nine.ofFacetsFinset F :=
    fun ⟨_, f, hf, hs⟩ ↦ h f hf (Finset.singleton_subset_iff.1 hs)
  refine ⟨⟨Finset.insert_nonempty _ _, {.orig 0, .orig 1, .orig 2}, by decide, Finset.Subset.rfl⟩,
    hfresh rp2Base_fresh,
    ⟨Finset.insert_nonempty _ _, {.orig 0, .orig 1, .center123}, by decide, by decide⟩,
    hfresh rp2Step1_fresh,
    ⟨Finset.insert_nonempty _ _, {.orig 0, .orig 2, .center123}, by decide, by decide⟩,
    hfresh rp2Step2_fresh,
    ⟨Finset.insert_nonempty _ _, {.orig 1, .orig 2, .center123}, by decide, by decide⟩,
    hfresh rp2Step3_fresh⟩
/-- Realization of the full simplex on `RP2SubdivVertex`. -/
abbrev TopSubdivReal :=
  AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex RP2SubdivVertex)
/-- Realization of a subcomplex `K` on `RP2SubdivVertex` inside `TopSubdivReal`. -/
abbrev SubdivReal (K : SubdivComplex) := {x : TopSubdivReal // x.1.support ∈ K}
/-- Stellar subdivision homeomorphism `SubdivReal (K.stellarSubdivision P v) ≃ₜ SubdivReal K`. -/
def starHomeo {K : SubdivComplex} {P : Finset RP2SubdivVertex} {v : RP2SubdivVertex}
    (hP : P ∈ K) (hv : ({v} : Finset RP2SubdivVertex) ∉ K) :
    SubdivReal (K.stellarSubdivision P v) ≃ₜ SubdivReal K :=
  (PreAbstractSimplicialComplex.exists_homeomorph_stellarSubdivision
    hP hv (PreAbstractSimplicialComplex.le_top _) (PreAbstractSimplicialComplex.le_top _)).choose
private lemma starHomeo_val {K : SubdivComplex} {P : Finset RP2SubdivVertex} {v : RP2SubdivVertex}
    (hP : P ∈ K) (hv : ({v} : Finset RP2SubdivVertex) ∉ K)
    (x : SubdivReal (K.stellarSubdivision P v)) :
    (starHomeo hP hv x).1.1 = Finset.stellarSubdivisionLinearMap P v x.1.1 :=
  (PreAbstractSimplicialComplex.exists_homeomorph_stellarSubdivision hP hv
    (PreAbstractSimplicialComplex.le_top _) (PreAbstractSimplicialComplex.le_top _)).choose_spec x
/-- Relabeling homeomorphism from `|RP²₆|` to `SubdivReal rp2SubdivBase`. -/
def rp2SubdivEBase : AbstractSimplicialComplex.Realization rp2Six ≃ₜ SubdivReal rp2SubdivBase :=
  rp2Six.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    ⟨RP2SubdivVertex.orig, orig_injective⟩ (by unfold rp2SubdivBase; rfl) rfl
    (PreAbstractSimplicialComplex.le_top _)
/-- Stellar subdivision homeomorphism from step 1 to the base complex. -/
def rp2Star1 : SubdivReal rp2SubdivStep1 ≃ₜ SubdivReal rp2SubdivBase :=
  starHomeo rp2Step_mem_and_fresh.1 rp2Step_mem_and_fresh.2.1
/-- Stellar subdivision homeomorphism from step 2 to step 1. -/
def rp2Star2 : SubdivReal rp2SubdivStep2 ≃ₜ SubdivReal rp2SubdivStep1 :=
  starHomeo rp2Step_mem_and_fresh.2.2.1 rp2Step_mem_and_fresh.2.2.2.1
/-- Stellar subdivision homeomorphism from step 3 to step 2. -/
def rp2Star3 : SubdivReal rp2SubdivStep3 ≃ₜ SubdivReal rp2SubdivStep2 :=
  starHomeo rp2Step_mem_and_fresh.2.2.2.2.1 rp2Step_mem_and_fresh.2.2.2.2.2.1
/-- Stellar subdivision homeomorphism from step 4 to step 3. -/
def rp2Star4 : SubdivReal rp2SubdivStep4 ≃ₜ SubdivReal rp2SubdivStep3 :=
  starHomeo rp2Step_mem_and_fresh.2.2.2.2.2.2.1 rp2Step_mem_and_fresh.2.2.2.2.2.2.2
private lemma rp2Star1_val (x : SubdivReal rp2SubdivStep1) : (rp2Star1 x).1.1 =
    Finset.stellarSubdivisionLinearMap {.orig 0, .orig 1, .orig 2} .center123 x.1.1 :=
  starHomeo_val _ _ x
private lemma rp2Star2_val (x : SubdivReal rp2SubdivStep2) : (rp2Star2 x).1.1 =
    Finset.stellarSubdivisionLinearMap {.orig 0, .orig 1} .mid12 x.1.1 := starHomeo_val _ _ x
private lemma rp2Star3_val (x : SubdivReal rp2SubdivStep3) : (rp2Star3 x).1.1 =
    Finset.stellarSubdivisionLinearMap {.orig 0, .orig 2} .mid13 x.1.1 := starHomeo_val _ _ x
private lemma rp2Star4_val (x : SubdivReal rp2SubdivStep4) : (rp2Star4 x).1.1 =
    Finset.stellarSubdivisionLinearMap {.orig 1, .orig 2} .mid23 x.1.1 := starHomeo_val _ _ x
/-- Explicit `S`-equivariant homeomorphism `|rp2SixSubdiv| ≃ₜ |RP²₆|` via `4`-step sequential
stellar subdivision. -/
def rp2SubdivToOrig : AbstractSimplicialComplex.Realization rp2SixSubdiv ≃ₜ
    AbstractSimplicialComplex.Realization rp2Six :=
  let e0 : AbstractSimplicialComplex.Realization rp2SixSubdiv ≃ₜ SubdivReal rp2SubdivStep4 :=
    rp2SixSubdiv.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
      (Function.Embedding.refl RP2SubdivVertex)
      (by rw [← rp2SixSubdiv_eq_stellarSubdivision]; exact PreAbstractSimplicialComplex.map_id)
      rfl (by
        rw [← rp2SixSubdiv_eq_stellarSubdivision]; exact PreAbstractSimplicialComplex.le_top _)
  e0.trans (rp2Star4.trans (rp2Star3.trans (rp2Star2.trans (rp2Star1.trans rp2SubdivEBase.symm))))
theorem rp2SubdivToOrig_apply_coord
    (x : AbstractSimplicialComplex.Realization rp2SixSubdiv) (i : Fin 6) :
    (rp2SubdivToOrig x : Fin 6 →₀ ℝ) i = x.1 (.orig i) +
      (if i = 0 ∨ i = 1 then x.1 .mid12 / 2 else 0) +
      (if i = 0 ∨ i = 2 then x.1 .mid13 / 2 else 0) +
      (if i = 1 ∨ i = 2 then x.1 .mid23 / 2 else 0) +
      (if i = 0 ∨ i = 1 ∨ i = 2 then x.1 .center123 / 3 else 0) := by
  dsimp only [rp2SubdivToOrig]
  simp only [Homeomorph.trans_apply, rp2SubdivEBase,
    PreAbstractSimplicialComplex.realizationRelabelingHomeomorph_symm_val,
    Finsupp.comapDomain_apply, rp2Star1_val, rp2Star2_val, rp2Star3_val, rp2Star4_val,
    PreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val,
    Function.Embedding.coe_refl, Finsupp.mapDomain_id]
  have hc123 : ({.orig 0, .orig 1, .orig 2} : Finset RP2SubdivVertex).card = 3 := by decide
  have hc12 : ({.orig 0, .orig 1} : Finset RP2SubdivVertex).card = 2 := by decide
  have hc13 : ({.orig 0, .orig 2} : Finset RP2SubdivVertex).card = 2 := by decide
  have hc23 : ({.orig 1, .orig 2} : Finset RP2SubdivVertex).card = 2 := by decide
  simp only [Finset.stellarSubdivisionLinearMap_apply, hc123, hc12, hc13, hc23,
    Finset.mem_insert, Finset.mem_singleton]
  norm_num; fin_cases i <;> simp <;> ring
theorem rp2SubdivToOrig_rp2SubdivRealS
    (x : AbstractSimplicialComplex.Realization rp2SixSubdiv) :
    rp2SubdivToOrig (rp2SubdivRealS x) = rp2RealS (rp2SubdivToOrig x) := by
  apply Subtype.ext; ext i; rw [rp2SubdivToOrig_apply_coord, rp2SubdivRealS_val, rp2RealS_val]
  have hS6 : ∀ j : Fin 6, Finsupp.mapDomain rp2PermS (rp2SubdivToOrig x).1 j =
      (rp2SubdivToOrig x).1 (rp2PermS.symm j) :=
    fun j ↦ Finsupp.mapDomain_equiv_apply (f := rp2PermS) _ j
  have hS10 : ∀ v : RP2SubdivVertex, Finsupp.mapDomain rp2SubdivPermS x.1 v =
      x.1 (rp2SubdivPermS.symm v) := fun v ↦ Finsupp.mapDomain_equiv_apply (f := rp2SubdivPermS) _ v
  rw [hS6, rp2SubdivToOrig_apply_coord, hS10, hS10, hS10, hS10, hS10]
  fin_cases i <;> simp <;> ring
/-- Homogeneous coordinates assigned to vertices of `RP2SubdivVertex` on cone `B₀`. -/
def chartVec0 : RP2SubdivVertex → Fin 3 → ℝ
  | .orig 0 => ![1, 0, 0] | .center123 => ![1, 1, 1] | .mid12 => ![1, 1, 0]
  | .orig 5 => ![1, 1, -1] | .orig 3 => ![1, -1, -1] | .orig 4 => ![1, -1, 1]
  | .mid13 => ![1, 0, 1] | _ => ![1, 0, 0]
/-- Homogeneous coordinates assigned to vertices of `RP2SubdivVertex` on cone `B_j`. -/
def chartVec (j : Fin 3) (v : RP2SubdivVertex) : Fin 3 → ℝ :=
  match j with
  | 0 => chartVec0 v
  | 1 => fun i ↦ chartVec0 (rp2SubdivPermS.symm v) (i - 1)
  | 2 => fun i ↦ chartVec0 (rp2SubdivPermS v) (i + 1)
/-- Barycentric affine map on `|rp2SixSubdiv|` into `ℝ³` for chart `j`. -/
def affineChartMap (j : Fin 3)
    (x : AbstractSimplicialComplex.Realization rp2SixSubdiv) : Fin 3 → ℝ :=
  fun i ↦ ∑ v : RP2SubdivVertex, x.1 v * chartVec j v i
lemma affineChartMap_self_eq_one (j : Fin 3)
    (x : AbstractSimplicialComplex.Realization rp2SixSubdiv) : affineChartMap j x j = 1 := by
  have h1 : ∀ v : RP2SubdivVertex, chartVec j v j = 1 := fun v ↦ by
    fin_cases j <;> cases v with | orig i => fin_cases i <;> rfl | _ => rfl
  simp only [affineChartMap, h1, mul_one]
  simpa [Finsupp.sum_fintype] using
    AbstractSimplicialComplex.Realization.sum_eq_one rp2SixSubdiv x
lemma affineChartMap_ne_zero (j : Fin 3)
    (x : AbstractSimplicialComplex.Realization rp2SixSubdiv) : affineChartMap j x ≠ 0 := fun h ↦ by
  have hj := congrFun h j; rw [affineChartMap_self_eq_one] at hj; exact one_ne_zero hj
lemma affineChartMap_mem_betaReal (j : Fin 3)
    (x : AbstractSimplicialComplex.Realization rp2SixSubdiv) :
    rp2OfVec (affineChartMap j x) (affineChartMap_ne_zero j x) ∈ betaReal j := by
  rw [rp2OfVec_mem_betaReal_iff, affineChartMap_self_eq_one, abs_one]; intro k
  have hbound : ∀ v : RP2SubdivVertex, |chartVec j v k| ≤ 1 := fun v ↦ by
    fin_cases j <;> fin_cases k <;> cases v with
      | orig i => fin_cases i <;> norm_num [chartVec, chartVec0]
      | _ => norm_num [chartVec, chartVec0]
  have hnonneg := AbstractSimplicialComplex.Realization.nonneg rp2SixSubdiv x
  have hsum : ∑ v : RP2SubdivVertex, x.1 v = 1 := by
    simpa [Finsupp.sum_fintype] using
      AbstractSimplicialComplex.Realization.sum_eq_one rp2SixSubdiv x
  calc |∑ v : RP2SubdivVertex, x.1 v * chartVec j v k|
      ≤ ∑ v : RP2SubdivVertex, |x.1 v * chartVec j v k| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ v : RP2SubdivVertex, x.1 v * |chartVec j v k| :=
        Finset.sum_congr rfl fun v _ ↦ by rw [abs_mul, abs_of_nonneg (hnonneg v)]
    _ ≤ ∑ v : RP2SubdivVertex, x.1 v * 1 :=
        Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hbound v) (hnonneg v)
    _ = 1 := by simp [hsum]
/-- Chart map sending `|B_j|` into `β_j ⊆ RP²`. -/
def chartConeMap (j : Fin 3) (x : rp2BSet j) : betaReal j :=
  ⟨rp2OfVec (affineChartMap j x.1) (affineChartMap_ne_zero j x.1),
    affineChartMap_mem_betaReal j x.1⟩
private def invSquare0 (u v : ℝ) (w : RP2SubdivVertex) : ℝ :=
  if w = .orig 0 then 1 - max |u| |v| else if w = .center123 then max 0 (min u v)
  else if w = .mid12 then max 0 (u - |v|) else if w = .mid13 then max 0 (v - |u|)
  else if w = .orig 5 then if 0 ≤ u + v then max 0 (-v) else max 0 ((u - v) / 2)
  else if w = .orig 3 then max 0 ((-u - v) / 2)
  else if w = .orig 4 then if 0 ≤ u + v then max 0 (-u) else max 0 ((v - u) / 2) else 0
private def sector0 : Fin 6 → RP2SubdivVertex × RP2SubdivVertex
  | 0 => (.center123, .mid12) | 1 => (.mid12, .orig 5) | 2 => (.orig 5, .orig 3)
  | 3 => (.orig 3, .orig 4) | 4 => (.orig 4, .mid13) | 5 => (.mid13, .center123)
private lemma invSquare0_orig_ge3 (u v : ℝ) (i : Fin 6) (hi : 3 ≤ i.1) :
    invSquare0 u v (.orig i) =
      if i = 3 then max 0 ((-u - v) / 2)
      else if i = 4 then (if 0 ≤ u + v then max 0 (-u) else max 0 ((v - u) / 2))
      else if i = 5 then (if 0 ≤ u + v then max 0 (-v) else max 0 ((u - v) / 2))
      else 0 := by
  fin_cases i <;> simp_all [invSquare0, RP2SubdivVertex.orig.injEq]
private lemma invSquare0_s0 {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = 1)
    (w : RP2SubdivVertex) : (if w = .orig 0 then a else if w = .center123 then b else
      if w = .mid12 then c else 0) = invSquare0 (b + c) b w := by
  cases w with
  | orig i =>
    fin_cases i
    · dsimp only [invSquare0]; simp only [Fin.zero_eta, ↓reduceIte]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg hb, max_eq_left (by linarith)]; linarith
    · rfl
    · rfl
    · rw [invSquare0_orig_ge3 _ _ _ (by decide)]
      simp only [RP2SubdivVertex.orig.injEq, reduceCtorEq, Fin.reduceFinMk,
        Fin.reduceEq, ↓reduceIte]
      exact (max_eq_left (by linarith)).symm
    · rw [invSquare0_orig_ge3 _ _ _ (by decide)]
      simp only [RP2SubdivVertex.orig.injEq, reduceCtorEq, Fin.reduceFinMk, Fin.reduceEq,
        ↓reduceIte, show 0 ≤ b + c + b by linarith, max_eq_left (show -(b + c) ≤ 0 by linarith)]
    · rw [invSquare0_orig_ge3 _ _ _ (by decide)]
      simp only [RP2SubdivVertex.orig.injEq, reduceCtorEq, Fin.reduceFinMk, Fin.reduceEq,
        ↓reduceIte, show 0 ≤ b + c + b by linarith, max_eq_left (show -b ≤ 0 by linarith)]
  | mid12 =>
    dsimp only [invSquare0]; simp only [reduceCtorEq, ↓reduceIte]
    rw [abs_of_nonneg hb, max_eq_right (by linarith)]; ring
  | mid23 => rfl
  | mid13 =>
    dsimp only [invSquare0]; simp only [reduceCtorEq, ↓reduceIte]
    rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]
  | center123 =>
    dsimp only [invSquare0]; simp only [reduceCtorEq, ↓reduceIte]
    rw [min_eq_right (by linarith), max_eq_right hb]
private lemma invSquare0_s1 {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = 1)
    (w : RP2SubdivVertex) : (if w = .orig 0 then a else if w = .mid12 then b else
      if w = .orig 5 then c else 0) = invSquare0 (b + c) (-c) w := by
  cases w with
  | orig i =>
    fin_cases i
    · dsimp only [invSquare0]; simp only [Fin.zero_eta, ↓reduceIte]
      rw [abs_of_nonneg (by linarith), abs_neg, abs_of_nonneg hc, max_eq_left (by linarith)]
      linarith
    · rfl
    · rfl
    · rw [invSquare0_orig_ge3 _ _ _ (by decide)]
      simp only [RP2SubdivVertex.orig.injEq, reduceCtorEq, Fin.reduceFinMk,
        Fin.reduceEq, ↓reduceIte]
      exact (max_eq_left (by linarith)).symm
    · rw [invSquare0_orig_ge3 _ _ _ (by decide)]
      simp only [RP2SubdivVertex.orig.injEq, reduceCtorEq, Fin.reduceFinMk, Fin.reduceEq,
        ↓reduceIte, show 0 ≤ b + c + -c by linarith, max_eq_left (show -(b + c) ≤ 0 by linarith)]
    · rw [invSquare0_orig_ge3 _ _ _ (by decide)]
      simp only [RP2SubdivVertex.orig.injEq, reduceCtorEq, Fin.reduceFinMk, Fin.reduceEq,
        ↓reduceIte, show 0 ≤ b + c + -c by linarith, neg_neg, max_eq_right hc]
  | mid12 =>
    dsimp only [invSquare0]; simp only [reduceCtorEq, ↓reduceIte]
    rw [abs_neg, abs_of_nonneg hc, max_eq_right (by linarith)]; ring
  | mid23 => rfl
  | mid13 =>
    dsimp only [invSquare0]; simp only [reduceCtorEq, ↓reduceIte]
    rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]
  | center123 =>
    dsimp only [invSquare0]; simp only [reduceCtorEq, ↓reduceIte]
    exact (max_eq_left (min_le_of_right_le (by linarith))).symm
private lemma invSquare0_s2 {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = 1)
    (w : RP2SubdivVertex) : (if w = .orig 0 then a else if w = .orig 5 then b else
      if w = .orig 3 then c else 0) = invSquare0 (b - c) (-(b + c)) w := by
  cases w with
  | orig i =>
    fin_cases i
    · dsimp only [invSquare0]; simp only [Fin.zero_eta, ↓reduceIte]
      have habs : |b - c| ≤ |-(b + c)| := by
        rw [abs_neg, abs_of_nonneg (show 0 ≤ b + c by linarith)]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      rw [max_eq_right habs, abs_neg, abs_of_nonneg (show 0 ≤ b + c by linarith)]; linarith
    · rfl
    · rfl
    · rw [invSquare0_orig_ge3 _ _ _ (by decide)]
      simp only [RP2SubdivVertex.orig.injEq, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
      rw [max_eq_right (by linarith)]; ring
    · rw [invSquare0_orig_ge3 _ _ _ (by decide)]
      simp only [RP2SubdivVertex.orig.injEq, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
      by_cases h0 : 0 ≤ b - c + -(b + c)
      · simp only [h0, ↓reduceIte, max_eq_left (show -(b - c) ≤ 0 by linarith)]
      · simp only [h0, ↓reduceIte, max_eq_left (show (-(b + c) - (b - c)) / 2 ≤ 0 by linarith)]
    · rw [invSquare0_orig_ge3 _ _ _ (by decide)]
      simp only [RP2SubdivVertex.orig.injEq, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
      by_cases h0 : 0 ≤ b - c + -(b + c)
      · simp only [h0, ↓reduceIte, neg_neg, max_eq_right (show 0 ≤ b + c by linarith)]; linarith
      · simp only [h0, ↓reduceIte]; rw [max_eq_right (by linarith)]; ring
  | mid12 =>
    dsimp only [invSquare0]; simp only [reduceCtorEq, ↓reduceIte]
    rw [abs_neg, abs_of_nonneg (by linarith), max_eq_left (by linarith)]
  | mid23 => rfl
  | mid13 =>
    dsimp only [invSquare0]; simp only [reduceCtorEq, ↓reduceIte]
    have := abs_nonneg (b - c); exact (max_eq_left (by linarith)).symm
  | center123 =>
    dsimp only [invSquare0]; simp only [reduceCtorEq, ↓reduceIte]
    exact (max_eq_left (min_le_of_right_le (by linarith))).symm
private lemma invSquare0_s3 {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = 1)
    (w : RP2SubdivVertex) : (if w = .orig 0 then a else if w = .orig 3 then b else
      if w = .orig 4 then c else 0) = invSquare0 (-(b + c)) (-b + c) w := by
  cases w with
  | orig i =>
    fin_cases i
    · dsimp only [invSquare0]; simp only [Fin.zero_eta, ↓reduceIte]
      have habs : |-b + c| ≤ |-(b + c)| := by
        rw [abs_neg, abs_of_nonneg (show 0 ≤ b + c by linarith)]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      rw [max_eq_left habs, abs_neg, abs_of_nonneg (show 0 ≤ b + c by linarith)]; linarith
    · rfl
    · rfl
    · rw [invSquare0_orig_ge3 _ _ _ (by decide)]
      simp only [RP2SubdivVertex.orig.injEq, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
      rw [max_eq_right (by linarith)]; ring
    · rw [invSquare0_orig_ge3 _ _ _ (by decide)]
      simp only [RP2SubdivVertex.orig.injEq, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
      by_cases h0 : 0 ≤ -(b + c) + (-b + c)
      · simp only [h0, ↓reduceIte, neg_neg, max_eq_right (show 0 ≤ b + c by linarith)]; linarith
      · simp only [h0, ↓reduceIte]; rw [max_eq_right (by linarith)]; ring
    · rw [invSquare0_orig_ge3 _ _ _ (by decide)]
      simp only [RP2SubdivVertex.orig.injEq, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
      by_cases h0 : 0 ≤ -(b + c) + (-b + c)
      · simp only [h0, ↓reduceIte, max_eq_left (show -(-b + c) ≤ 0 by linarith)]
      · simp only [h0, ↓reduceIte, max_eq_left (show (-(b + c) - (-b + c)) / 2 ≤ 0 by linarith)]
  | mid12 =>
    dsimp only [invSquare0]; simp only [reduceCtorEq, ↓reduceIte]
    have := abs_nonneg (-b + c); exact (max_eq_left (by linarith)).symm
  | mid23 => rfl
  | mid13 =>
    dsimp only [invSquare0]; simp only [reduceCtorEq, ↓reduceIte]
    rw [abs_neg, abs_of_nonneg (by linarith), max_eq_left (by linarith)]
  | center123 =>
    dsimp only [invSquare0]; simp only [reduceCtorEq, ↓reduceIte]
    exact (max_eq_left (min_le_of_left_le (by linarith))).symm
private lemma invSquare0_s4 {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = 1)
    (w : RP2SubdivVertex) : (if w = .orig 0 then a else if w = .orig 4 then b else
      if w = .mid13 then c else 0) = invSquare0 (-b) (b + c) w := by
  cases w with
  | orig i =>
    fin_cases i
    · dsimp only [invSquare0]; simp only [Fin.zero_eta, ↓reduceIte]
      rw [abs_neg, abs_of_nonneg hb, abs_of_nonneg (by linarith), max_eq_right (by linarith)]
      linarith
    · rfl
    · rfl
    · rw [invSquare0_orig_ge3 _ _ _ (by decide)]
      simp only [RP2SubdivVertex.orig.injEq, reduceCtorEq, Fin.reduceFinMk,
        Fin.reduceEq, ↓reduceIte]
      exact (max_eq_left (by linarith)).symm
    · rw [invSquare0_orig_ge3 _ _ _ (by decide)]
      simp only [RP2SubdivVertex.orig.injEq, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
        show 0 ≤ -b + (b + c) by linarith, neg_neg, max_eq_right hb]
    · rw [invSquare0_orig_ge3 _ _ _ (by decide)]
      simp only [RP2SubdivVertex.orig.injEq, reduceCtorEq, Fin.reduceFinMk, Fin.reduceEq,
        ↓reduceIte, show 0 ≤ -b + (b + c) by linarith, max_eq_left (show -(b + c) ≤ 0 by linarith)]
  | mid12 =>
    dsimp only [invSquare0]; simp only [reduceCtorEq, ↓reduceIte]
    rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]
  | mid23 => rfl
  | mid13 =>
    dsimp only [invSquare0]; simp only [reduceCtorEq, ↓reduceIte]
    rw [abs_neg, abs_of_nonneg hb, max_eq_right (by linarith)]; ring
  | center123 =>
    dsimp only [invSquare0]; simp only [reduceCtorEq, ↓reduceIte]
    exact (max_eq_left (min_le_of_left_le (by linarith))).symm
private lemma invSquare0_s5 {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = 1)
    (w : RP2SubdivVertex) : (if w = .orig 0 then a else if w = .mid13 then b else
      if w = .center123 then c else 0) = invSquare0 c (b + c) w := by
  cases w with
  | orig i =>
    fin_cases i
    · dsimp only [invSquare0]; simp only [Fin.zero_eta, ↓reduceIte]
      rw [abs_of_nonneg hc, abs_of_nonneg (by linarith), max_eq_right (by linarith)]; linarith
    · rfl
    · rfl
    · rw [invSquare0_orig_ge3 _ _ _ (by decide)]
      simp only [RP2SubdivVertex.orig.injEq, reduceCtorEq, Fin.reduceFinMk,
        Fin.reduceEq, ↓reduceIte]
      exact (max_eq_left (by linarith)).symm
    · rw [invSquare0_orig_ge3 _ _ _ (by decide)]
      simp only [RP2SubdivVertex.orig.injEq, reduceCtorEq, Fin.reduceFinMk, Fin.reduceEq,
        ↓reduceIte, show 0 ≤ c + (b + c) by linarith, max_eq_left (show -c ≤ 0 by linarith)]
    · rw [invSquare0_orig_ge3 _ _ _ (by decide)]
      simp only [RP2SubdivVertex.orig.injEq, reduceCtorEq, Fin.reduceFinMk, Fin.reduceEq,
        ↓reduceIte, show 0 ≤ c + (b + c) by linarith, max_eq_left (show -(b + c) ≤ 0 by linarith)]
  | mid12 =>
    dsimp only [invSquare0]; simp only [reduceCtorEq, ↓reduceIte]
    rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]
  | mid23 => rfl
  | mid13 =>
    dsimp only [invSquare0]; simp only [reduceCtorEq, ↓reduceIte]
    rw [abs_of_nonneg hc, max_eq_right (by linarith)]; ring
  | center123 =>
    dsimp only [invSquare0]; simp only [reduceCtorEq, ↓reduceIte]
    rw [min_eq_left (by linarith), max_eq_right hc]
private lemma invSquare0_sector (s : Fin 6) (a b c : ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = 1) (w : RP2SubdivVertex) :
    (if w = .orig 0 then a else if w = (sector0 s).1 then b else if w = (sector0 s).2 then c
      else 0) =
      invSquare0 (b * chartVec0 (sector0 s).1 1 + c * chartVec0 (sector0 s).2 1)
        (b * chartVec0 (sector0 s).1 2 + c * chartVec0 (sector0 s).2 2) w := by
  have hite (v1 v2 : RP2SubdivVertex) (h1 : (sector0 s).1 = v1) (h2 : (sector0 s).2 = v2) :
      (if w = .orig 0 then a else if w = (sector0 s).1 then b else if w = (sector0 s).2 then c
        else 0) = (if w = .orig 0 then a else if w = v1 then b else if w = v2 then c else 0) := by
    subst h1 h2; rfl
  have hpair (u1 v1 u2 v2 : ℝ) (hu : u1 = u2) (hv : v1 = v2) :
      invSquare0 u1 v1 w = invSquare0 u2 v2 w := by subst hu hv; rfl
  fin_cases s
  · rw [hite _ _ rfl rfl, hpair _ _ (b + c) b (by simp [sector0, chartVec0])
      (by simp [sector0, chartVec0])]; exact invSquare0_s0 hb hc habc w
  · rw [hite _ _ rfl rfl, hpair _ _ (b + c) (-c) (by simp [sector0, chartVec0])
      (by simp [sector0, chartVec0])]; exact invSquare0_s1 hb hc habc w
  · rw [hite _ _ rfl rfl, hpair _ _ (b - c) (-(b + c)) (by simp [sector0, chartVec0]; ring)
      (by simp [sector0, chartVec0]; ring)]; exact invSquare0_s2 hb hc habc w
  · rw [hite _ _ rfl rfl, hpair _ _ (-(b + c)) (-b + c) (by simp [sector0, chartVec0]; ring)
      (by simp [sector0, chartVec0])]; exact invSquare0_s3 hb hc habc w
  · rw [hite _ _ rfl rfl, hpair _ _ (-b) (b + c) (by simp [sector0, chartVec0])
      (by simp [sector0, chartVec0])]; exact invSquare0_s4 hb hc habc w
  · rw [hite _ _ rfl rfl, hpair _ _ c (b + c) (by simp [sector0, chartVec0])
      (by simp [sector0, chartVec0])]; exact invSquare0_s5 hb hc habc w
private lemma eq_invSquare0_of_mem_rp2BSet0 (x : rp2BSet 0) (w : RP2SubdivVertex) :
    x.1.1 w = invSquare0 (affineChartMap 0 x.1 1) (affineChartMap 0 x.1 2) w := by
  have hfacets0 : rp2BFacets 0 =
      Finset.univ.image fun s : Fin 6 ↦ {.orig 0, (sector0 s).1, (sector0 s).2} := by
    rw [rp2BFacets0_eq]; decide
  obtain ⟨_, τ, hτ, hsub⟩ := x.2
  rw [hfacets0, Finset.mem_image] at hτ; obtain ⟨s, -, rfl⟩ := hτ
  have hnonneg := AbstractSimplicialComplex.Realization.nonneg rp2SixSubdiv x.1
  have hne : (.orig 0 : RP2SubdivVertex) ≠ (sector0 s).1 ∧
      (.orig 0 : RP2SubdivVertex) ≠ (sector0 s).2 ∧
      (sector0 s).1 ≠ (sector0 s).2 := by fin_cases s <;> decide
  have hw_eq (z : RP2SubdivVertex) :
      x.1.1 z = if z = .orig 0 then x.1.1 (.orig 0) else if z = (sector0 s).1 then
        x.1.1 (sector0 s).1 else if z = (sector0 s).2 then x.1.1 (sector0 s).2 else 0 := by
    split_ifs with h0 h1 h2
    all_goals first | (subst h0; rfl) | (subst h1; rfl) | (subst h2; rfl) |
      exact Finsupp.notMem_support_iff.1 fun hm ↦ by have := hsub hm; simp [h0, h1, h2] at this
  have hsum_all (g : RP2SubdivVertex → ℝ) :
      ∑ z : RP2SubdivVertex, x.1.1 z * g z = x.1.1 (.orig 0) * g (.orig 0) +
        x.1.1 (sector0 s).1 * g (sector0 s).1 + x.1.1 (sector0 s).2 * g (sector0 s).2 := by
    have h1 : ∑ z : RP2SubdivVertex, x.1.1 z * g z =
        ∑ z ∈ ({.orig 0, (sector0 s).1, (sector0 s).2} : Finset RP2SubdivVertex),
          x.1.1 z * g z := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ ?_
      rw [hw_eq z]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      simp [hz.1, hz.2.1, hz.2.2]
    rw [h1, Finset.sum_insert (by simp [hne.1, hne.2.1]), Finset.sum_insert (by simp [hne.2.2]),
      Finset.sum_singleton]; ring
  have habc : x.1.1 (.orig 0) + x.1.1 (sector0 s).1 + x.1.1 (sector0 s).2 = 1 := by
    have h1 := hsum_all (fun _ ↦ 1)
    have h2 : ∑ z : RP2SubdivVertex, x.1.1 z = 1 := by
      simpa [Finsupp.sum_fintype] using
        AbstractSimplicialComplex.Realization.sum_eq_one rp2SixSubdiv x.1
    simp only [mul_one] at h1; linarith
  have huv1 : affineChartMap 0 x.1 1 = x.1.1 (sector0 s).1 * chartVec0 (sector0 s).1 1 +
      x.1.1 (sector0 s).2 * chartVec0 (sector0 s).2 1 := by
    simp [affineChartMap, hsum_all, chartVec, chartVec0]
  have huv2 : affineChartMap 0 x.1 2 = x.1.1 (sector0 s).1 * chartVec0 (sector0 s).1 2 +
      x.1.1 (sector0 s).2 * chartVec0 (sector0 s).2 2 := by
    simp [affineChartMap, hsum_all, chartVec, chartVec0]
  rw [hw_eq w, huv1, huv2]; exact invSquare0_sector s _ _ _ (hnonneg _) (hnonneg _) habc w
private lemma exists_chartConeMap0_eq_of_sector (q : betaReal 0) (s : Fin 6) (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = 1)
    (hq : q.1 = rp2OfVec ![1,
      b * chartVec0 (sector0 s).1 1 + c * chartVec0 (sector0 s).2 1,
      b * chartVec0 (sector0 s).1 2 + c * chartVec0 (sector0 s).2 2] (cornerVec_ne_zero _ _)) :
    ∃ x : rp2BSet 0, chartConeMap 0 x = q := by
  let τ : Finset RP2SubdivVertex := {.orig 0, (sector0 s).1, (sector0 s).2}
  have hτ : τ ∈ rp2BFacets 0 := by fin_cases s <;> decide
  let f : RP2SubdivVertex →₀ ℝ :=
    Finsupp.single (.orig 0) a + Finsupp.single (sector0 s).1 b + Finsupp.single (sector0 s).2 c
  have hf_nonneg : ∀ w, 0 ≤ f w := fun w ↦ by
    simp only [f, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]; split_ifs <;> linarith
  have hf_sum : f.sum (fun _ r ↦ r) = 1 := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]; exact habc
  have hf_supp : f.support ⊆ τ := fun w hw ↦ by
    simp only [f, Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_apply, τ, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    split_ifs at hw with h0 h1 h2 <;> simp_all
  have hne : f.support.Nonempty := Finsupp.support_nonempty_iff.2 (fun h0 ↦ by simp [h0] at hf_sum)
  have hsum_single (p : RP2SubdivVertex) (r : ℝ) (g : RP2SubdivVertex → ℝ) :
      ∑ z : RP2SubdivVertex, (Finsupp.single p r) z * g z = r * g p := by
    rw [Finset.sum_eq_single p (fun y _ hy ↦ by simp [hy])
      (fun h ↦ absurd (Finset.mem_univ p) h), Finsupp.single_eq_same]
  refine ⟨⟨⟨f, TauCeti.mem_standardGeometricComplex_space_iff.2
    ⟨hf_nonneg, hf_sum, rp2B_le 0 ⟨hne, τ, hτ, hf_supp⟩⟩⟩, ⟨hne, τ, hτ, hf_supp⟩⟩,
    Subtype.ext (hq.symm ▸ by
      dsimp [chartConeMap]; congr 1; ext k; fin_cases k
      · change affineChartMap 0 _ 0 = 1; exact affineChartMap_self_eq_one 0 _
      all_goals simp only [affineChartMap, chartVec, f, Finsupp.coe_add, Pi.add_apply, add_mul,
        Finset.sum_add_distrib, hsum_single]; simp [chartVec0])⟩
private lemma chartConeMap0_bijective : Function.Bijective (chartConeMap 0) := by
  refine ⟨fun x y hxy ↦ ?_, fun q ↦ ?_⟩
  · obtain ⟨c, -, hc⟩ := (rp2OfVec_eq_iff _ _).1 (congrArg Subtype.val hxy)
    have hc1 : c = 1 := by simpa [affineChartMap_self_eq_one] using congrFun hc (0 : Fin 3)
    subst hc1; simp only [one_smul] at hc
    apply Subtype.ext; apply Subtype.ext; ext w
    rw [eq_invSquare0_of_mem_rp2BSet0 x w, eq_invSquare0_of_mem_rp2BSet0 y w,
      (congrFun hc (1 : Fin 3)).symm, (congrFun hc (2 : Fin 3)).symm]
  · set p := (betaRealSquareHomeomorph 0).symm q
    have hq : q.1 = rp2OfVec ![1, p.1.1, p.2.1] (cornerVec_ne_zero p.1.1 p.2.1) :=
      (congrArg Subtype.val ((betaRealSquareHomeomorph 0).apply_symm_apply q)).symm
    rcases p with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    have hu' : |u| ≤ 1 := abs_le.2 hu; have hv' : |v| ≤ 1 := abs_le.2 hv
    have hsec (s : Fin 6) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
        (habc : a + b + c = 1)
        (hu_eq : b * chartVec0 (sector0 s).1 1 + c * chartVec0 (sector0 s).2 1 = u := by
          simp [sector0, chartVec0] <;> ring)
        (hv_eq : b * chartVec0 (sector0 s).1 2 + c * chartVec0 (sector0 s).2 2 = v := by
          simp [sector0, chartVec0] <;> ring) :
        ∃ x : rp2BSet 0, chartConeMap 0 x = q :=
      exists_chartConeMap0_eq_of_sector q s a b c ha hb hc habc
        (hq.trans (by congr 1; ext k; fin_cases k <;> simp [hu_eq, hv_eq]))
    by_cases huv : |v| ≤ |u|
    · by_cases hu0 : 0 ≤ u
      · rw [abs_of_nonneg hu0] at huv hu'; by_cases hv0 : 0 ≤ v
        · rw [abs_of_nonneg hv0] at huv
          exact hsec 0 (1 - u) v (u - v) (by linarith) hv0 (by linarith) (by ring)
        · push Not at hv0; rw [abs_of_neg hv0] at huv hv'
          exact hsec 1 (1 - u) (u + v) (-v) (by linarith) (by linarith) (by linarith) (by ring)
      · push Not at hu0; rw [abs_of_neg hu0] at huv hu'; obtain ⟨huv1, huv2⟩ := abs_le.1 huv
        exact hsec 3 (1 + u) ((-u - v) / 2) ((-u + v) / 2)
          (by linarith) (by linarith) (by linarith) (by ring)
    · push Not at huv; by_cases hv0 : 0 ≤ v
      · rw [abs_of_nonneg hv0] at huv hv'; by_cases hu0 : 0 ≤ u
        · rw [abs_of_nonneg hu0] at huv
          exact hsec 5 (1 - v) (v - u) u (by linarith) (by linarith) hu0 (by ring)
        · push Not at hu0; rw [abs_of_neg hu0] at huv hu'
          exact hsec 4 (1 - v) (-u) (v + u) (by linarith) (by linarith) (by linarith) (by ring)
      · push Not at hv0; rw [abs_of_neg hv0] at huv hv'; obtain ⟨huv1, huv2⟩ := abs_lt.1 huv
        exact hsec 2 (1 + v) ((-v + u) / 2) ((-v - u) / 2)
          (by linarith) (by linarith) (by linarith) (by ring)
private lemma chartConeMap_succ_eq (j : Fin 3) (x : rp2BSet j) :
    (chartConeMap (j + 1) ⟨rp2SubdivRealS x.1,
        (rp2SubdivRealS_image_rp2BSet j) ▸ mem_image_of_mem rp2SubdivRealS x.2⟩ :
      RealProjectiveSpace 2) = sigmaReal (chartConeMap j x) := by
  dsimp [chartConeMap]; rw [sigmaReal_rp2OfVec]
  apply (rp2OfVec_eq_iff _ _).2; refine ⟨1, one_ne_zero, funext fun i ↦ ?_⟩
  simp only [one_smul, affineChartMap, rp2SubdivRealS_val]
  have hsum (f : RP2SubdivVertex → ℝ) :
      ∑ v : RP2SubdivVertex, (Finsupp.mapDomain rp2SubdivPermS x.1.1) v * f v =
        ∑ v : RP2SubdivVertex, x.1.1 v * f (rp2SubdivPermS v) := by
    rw [← Equiv.sum_comp rp2SubdivPermS]
    exact Finset.sum_congr rfl fun v _ ↦ by
      rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_apply_apply]
  have hvec (j i : Fin 3) (v : RP2SubdivVertex) :
      chartVec (j + 1) (rp2SubdivPermS v) i = chartVec j v (i - 1) := by
    dsimp [chartVec, chartVec0]
    fin_cases j <;> fin_cases i <;> cases v with | orig k => fin_cases k <;> rfl | _ => rfl
  rw [hsum]; exact Finset.sum_congr rfl fun v _ ↦ by rw [hvec]
/-- Geometric realization of the subdivided complex `rp2SixSubdiv`. -/
abbrev SubdivSpace := AbstractSimplicialComplex.Realization rp2SixSubdiv
private lemma rp2SubdivRealS_symm_mem_rp2BSet {a : Fin 3} {x : SubdivSpace}
    (hx : x ∈ rp2BSet (a + 1)) : rp2SubdivRealS.symm x ∈ rp2BSet a := by
  obtain ⟨z, hz, heq⟩ := show x ∈ rp2SubdivRealS '' rp2BSet a from
    (rp2SubdivRealS_image_rp2BSet a).symm ▸ hx
  exact (rp2SubdivRealS.symm_apply_eq.2 heq.symm) ▸ hz
private lemma chartConeMap_succ_symm (a : Fin 3) {y : SubdivSpace} (hy : y ∈ rp2BSet (a + 1)) :
    (chartConeMap (a + 1) ⟨y, hy⟩ : RealProjectiveSpace 2) =
      sigmaReal (chartConeMap a ⟨rp2SubdivRealS.symm y, rp2SubdivRealS_symm_mem_rp2BSet hy⟩) := by
  have heq : (⟨rp2SubdivRealS (rp2SubdivRealS.symm y), (rp2SubdivRealS_image_rp2BSet a) ▸
      mem_image_of_mem rp2SubdivRealS (rp2SubdivRealS_symm_mem_rp2BSet hy)⟩ : rp2BSet (a + 1)) =
      ⟨y, hy⟩ := Subtype.ext (rp2SubdivRealS.apply_symm_apply y)
  simpa only [heq] using chartConeMap_succ_eq a
    ⟨rp2SubdivRealS.symm y, rp2SubdivRealS_symm_mem_rp2BSet hy⟩
private lemma chartConeMap_agree {i j : Fin 3} (x : SubdivSpace)
    (hxi : x ∈ rp2BSet i) (hxj : x ∈ rp2BSet j) :
    (chartConeMap i ⟨x, hxi⟩ : RealProjectiveSpace 2) = chartConeMap j ⟨x, hxj⟩ := by
  have hcomb01 : ∀ w ∈ ({.orig 0, .orig 1, .orig 2, .mid13, .mid23} : Finset _),
      ∀ τ₀ ∈ rp2BFacets 0, ∀ τ₁ ∈ rp2BFacets 1, w ∈ τ₀ → w ∈ τ₁ → False := by
    rw [rp2BFacets0_eq, rp2BFacets1_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro w (rfl | rfl | rfl | rfl | rfl) τ₀ (rfl | rfl | rfl | rfl | rfl | rfl)
      τ₁ (rfl | rfl | rfl | rfl | rfl | rfl) hw₀ hw₁ <;> simp at hw₀ hw₁
  have hcomb_A0 : ∀ τ₀ ∈ rp2BFacets 0, ∀ a ∈ ({.center123, .mid12} : Finset _),
      ∀ b ∈ ({.orig 3, .orig 4} : Finset _), a ∈ τ₀ → b ∈ τ₀ → False := by
    rw [rp2BFacets0_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro τ₀ (rfl | rfl | rfl | rfl | rfl | rfl) a (rfl | rfl) b (rfl | rfl) ha hb <;>
      simp at ha hb
  have hcomb_54 : ∀ τ₀ ∈ rp2BFacets 0, (.orig 5 : RP2SubdivVertex) ∈ τ₀ →
      (.orig 4 : RP2SubdivVertex) ∈ τ₀ → False := by
    rw [rp2BFacets0_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro τ₀ (rfl | rfl | rfl | rfl | rfl | rfl) h5 h4 <;> simp at h5 h4
  have hcomb_53 : ∀ τ₁ ∈ rp2BFacets 1, (.orig 5 : RP2SubdivVertex) ∈ τ₁ →
      (.orig 3 : RP2SubdivVertex) ∈ τ₁ → False := by
    rw [rp2BFacets1_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro τ₁ (rfl | rfl | rfl | rfl | rfl | rfl) h5 h3 <;> simp at h5 h3
  have hagree_01 (y : SubdivSpace) (hy0 : y ∈ rp2BSet 0) (hy1 : y ∈ rp2BSet 1) :
      (chartConeMap 0 ⟨y, hy0⟩ : RealProjectiveSpace 2) = chartConeMap 1 ⟨y, hy1⟩ := by
    have hnot : ∀ w ∈ ({.orig 0, .orig 1, .orig 2, .mid13, .mid23} : Finset RP2SubdivVertex),
        y.1 w = 0 := fun w hw ↦ Finsupp.notMem_support_iff.1 fun hmem ↦ by
      obtain ⟨_, τ₀, hτ₀, hs₀⟩ := hy0; obtain ⟨_, τ₁, hτ₁, hs₁⟩ := hy1
      exact hcomb01 w hw τ₀ hτ₀ τ₁ hτ₁ (hs₀ hmem) (hs₁ hmem)
    have hsum5 (g : RP2SubdivVertex → ℝ) :
        ∑ w : RP2SubdivVertex, y.1 w * g w = y.1 .center123 * g .center123 +
          y.1 .mid12 * g .mid12 + y.1 (.orig 5) * g (.orig 5) +
          y.1 (.orig 3) * g (.orig 3) + y.1 (.orig 4) * g (.orig 4) := by
      have hsub : ∑ w : RP2SubdivVertex, y.1 w * g w =
          ∑ w ∈ ({.center123, .mid12, .orig 5, .orig 3, .orig 4} : Finset RP2SubdivVertex),
            y.1 w * g w := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
        have hw' : w ∈ ({.orig 0, .orig 1, .orig 2, .mid13, .mid23} :
            Finset RP2SubdivVertex) := by
          cases w with | orig k => fin_cases k <;> simp_all | _ => simp_all
        rw [hnot w hw', zero_mul]
      rw [hsub, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; ring
    have hsplit : (y.1 (.orig 3) = 0 ∧ y.1 (.orig 4) = 0) ∨
        (y.1 .center123 = 0 ∧ y.1 .mid12 = 0 ∧ y.1 (.orig 5) = 0) := by
      by_cases h34 : y.1 (.orig 3) = 0 ∧ y.1 (.orig 4) = 0
      · exact Or.inl h34
      · right; obtain ⟨_, τ₀, hτ₀, hs₀⟩ := hy0; obtain ⟨_, τ₁, hτ₁, hs₁⟩ := hy1
        obtain ⟨b, hbS, hbτ₀⟩ : ∃ b ∈ ({.orig 3, .orig 4} : Finset RP2SubdivVertex), b ∈ τ₀ := by
          by_cases h3 : y.1 (.orig 3) = 0
          · exact ⟨.orig 4, by simp, hs₀ (Finsupp.mem_support_iff.2 fun h4 ↦ h34 ⟨h3, h4⟩)⟩
          · exact ⟨.orig 3, by simp, hs₀ (Finsupp.mem_support_iff.2 h3)⟩
        have hnA : ∀ a ∈ ({.center123, .mid12} : Finset RP2SubdivVertex), y.1 a = 0 :=
          fun a ha ↦ Finsupp.notMem_support_iff.1 fun hm ↦ hcomb_A0 τ₀ hτ₀ a ha b hbS (hs₀ hm) hbτ₀
        have hn5 : y.1 (.orig 5) = 0 := Finsupp.notMem_support_iff.1 fun hm5 ↦ by
          by_cases h3 : y.1 (.orig 3) = 0
          · exact hcomb_54 τ₀ hτ₀ (hs₀ hm5)
              (hs₀ (Finsupp.mem_support_iff.2 fun h4 ↦ h34 ⟨h3, h4⟩))
          · exact hcomb_53 τ₁ hτ₁ (hs₁ hm5) (hs₁ (Finsupp.mem_support_iff.2 h3))
        exact ⟨hnA .center123 (by simp), hnA .mid12 (by simp), hn5⟩
    dsimp [chartConeMap]; apply (rp2OfVec_eq_iff _ _).2
    rcases hsplit with ⟨h3, h4⟩ | ⟨hc, hm, h5⟩
    · refine ⟨1, one_ne_zero, funext fun k ↦ ?_⟩
      rw [one_smul]; simp only [affineChartMap, hsum5, h3, h4]
      fin_cases k <;> simp [chartVec, chartVec0]
    · refine ⟨-1, by norm_num, funext fun k ↦ ?_⟩
      rw [Pi.smul_apply, smul_eq_mul]; simp only [affineChartMap, hsum5, hc, hm, h5]
      fin_cases k <;> simp [chartVec, chartVec0] <;> linarith
  have hstep {a b : Fin 3} (hab : ∀ y (ha : y ∈ rp2BSet a) (hb : y ∈ rp2BSet b),
      (chartConeMap a ⟨y, ha⟩ : RealProjectiveSpace 2) = chartConeMap b ⟨y, hb⟩)
      (y : SubdivSpace) (ha' : y ∈ rp2BSet (a + 1)) (hb' : y ∈ rp2BSet (b + 1)) :
      (chartConeMap (a + 1) ⟨y, ha'⟩ : RealProjectiveSpace 2) = chartConeMap (b + 1) ⟨y, hb'⟩ := by
    rw [chartConeMap_succ_symm a ha', chartConeMap_succ_symm b hb',
      hab _ (rp2SubdivRealS_symm_mem_rp2BSet ha') (rp2SubdivRealS_symm_mem_rp2BSet hb')]
  have hagree_12 := hstep hagree_01
  have hagree_20 := hstep hagree_12
  revert hxi hxj; fin_cases i <;> fin_cases j <;> intro hxi hxj <;>
    first | rfl | exact hagree_01 x hxi hxj | exact (hagree_01 x hxj hxi).symm |
      exact hagree_12 x hxi hxj | exact (hagree_12 x hxj hxi).symm |
      exact hagree_20 x hxi hxj | exact (hagree_20 x hxj hxi).symm
private lemma mem_rp2BSet_of_split3 {x : rp2BSet 0} {j : Fin 3}
    {a b c : RP2SubdivVertex} {τ₁ τ₂ : Finset RP2SubdivVertex}
    (hτ₁ : τ₁ ∈ rp2BFacets j) (hτ₂ : τ₂ ∈ rp2BFacets j)
    (hsub₁ : ({a, b} : Finset RP2SubdivVertex) ⊆ τ₁)
    (hsub₂ : ({b, c} : Finset RP2SubdivVertex) ⊆ τ₂)
    (hsupp3 : x.1.1.support ⊆ {a, b, c})
    (hexcl : ∀ τ ∈ rp2BFacets 0, a ∈ τ → c ∈ τ → False) : x.1 ∈ rp2BSet j := by
  obtain ⟨hne, τ, hτ, hsub⟩ := x.2
  by_cases ha : a ∈ x.1.1.support
  · refine ⟨hne, τ₁, hτ₁, fun w hw ↦ hsub₁ ?_⟩
    have hw3 := hsupp3 hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw3 ⊢
    rcases hw3 with rfl | rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl, absurd (hsub hw) (hexcl τ hτ (hsub ha))]
  · refine ⟨hne, τ₂, hτ₂, fun w hw ↦ hsub₂ ?_⟩
    have hw3 := hsupp3 hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw3 ⊢
    rcases hw3 with rfl | rfl | rfl
    exacts [absurd hw ha, Or.inl rfl, Or.inr rfl]
private lemma mem_rp2BSet_of_chartConeMap0_mem {x : rp2BSet 0} {j : Fin 3}
    (hj : (chartConeMap 0 x : RealProjectiveSpace 2) ∈ betaReal j) : x.1 ∈ rp2BSet j := by
  have hbound : ∀ k : Fin 3, |affineChartMap 0 x.1 k| ≤ 1 := fun k ↦ by
    have h := (rp2OfVec_mem_betaReal_iff 0 (affineChartMap_ne_zero 0 x.1)).1 (chartConeMap 0 x).2 k
    rwa [affineChartMap_self_eq_one, abs_one] at h
  rcases abs_le.1 (hbound 1) with ⟨hb1_1, hb1_2⟩; rcases abs_le.1 (hbound 2) with ⟨hb2_1, hb2_2⟩
  have hu0 : 0 ≤ |affineChartMap 0 x.1 1| := abs_nonneg _
  have hv0 : 0 ≤ |affineChartMap 0 x.1 2| := abs_nonneg _
  have hu1 : |affineChartMap 0 x.1 1| ≤ 1 := hbound 1
  have hv1 : |affineChartMap 0 x.1 2| ≤ 1 := hbound 2
  have hzero_case {S : Finset RP2SubdivVertex}
      (hS : ∀ w ∉ S, invSquare0 (affineChartMap 0 x.1 1) (affineChartMap 0 x.1 2) w = 0) :
      x.1.1.support ⊆ S := fun w hw ↦ by
    by_contra hmem; rw [Finsupp.mem_support_iff, eq_invSquare0_of_mem_rp2BSet0] at hw
    exact hw (hS w hmem)
  have hzero_of_abs1 :
      ((affineChartMap 0 x.1 1 = 1 → x.1.1.support ⊆ {.center123, .mid12, .orig 5}) ∧
       (affineChartMap 0 x.1 1 = -1 → x.1.1.support ⊆ {.orig 4, .orig 3})) ∧
      ((affineChartMap 0 x.1 2 = 1 → x.1.1.support ⊆ {.center123, .mid13, .orig 4}) ∧
       (affineChartMap 0 x.1 2 = -1 → x.1.1.support ⊆ {.orig 5, .orig 3})) := by
    generalize hu_eq : affineChartMap 0 x.1 1 = u at hb1_1 hb1_2 hu0 hu1 ⊢
    generalize hv_eq : affineChartMap 0 x.1 2 = v at hb2_1 hb2_2 hv0 hv1 ⊢
    refine ⟨⟨fun h ↦ hzero_case fun w hmem ↦ ?_, fun h ↦ hzero_case fun w hmem ↦ ?_⟩,
      ⟨fun h ↦ hzero_case fun w hmem ↦ ?_, fun h ↦ hzero_case fun w hmem ↦ ?_⟩⟩
    · rw [hu_eq, hv_eq, h]; cases w with
      | orig i =>
        fin_cases i
        · simp [invSquare0, max_eq_left hv1]
        · rfl
        · rfl
        · simp [invSquare0]; linarith
        · simp [invSquare0, show 0 ≤ 1 + v by linarith]
        · exfalso; revert hmem; decide
      | mid12 | center123 => exfalso; revert hmem; decide
      | mid23 => rfl
      | mid13 => simp [invSquare0]; linarith
    · rw [hu_eq, hv_eq, h]; cases w with
      | orig i =>
        fin_cases i
        · simp [invSquare0, max_eq_left hv1]
        · rfl
        · rfl
        · exfalso; revert hmem; decide
        · exfalso; revert hmem; decide
        · simp only [invSquare0, RP2SubdivVertex.orig.injEq, reduceCtorEq, Fin.reduceFinMk,
            Fin.reduceEq, ↓reduceIte]
          split_ifs <;> rw [max_eq_left (by linarith)]
      | mid12 => have := abs_nonneg v; simp [invSquare0]; linarith
      | mid23 => rfl
      | mid13 => simp [invSquare0]; linarith
      | center123 => simp [invSquare0]
    · rw [hu_eq, hv_eq, h]; cases w with
      | orig i =>
        fin_cases i
        · simp [invSquare0, max_eq_right hu1]
        · rfl
        · rfl
        · simp [invSquare0]; linarith
        · exfalso; revert hmem; decide
        · simp [invSquare0, show 0 ≤ u + 1 by linarith]
      | mid12 => simp [invSquare0]; linarith
      | mid23 => rfl
      | mid13 | center123 => exfalso; revert hmem; decide
    · rw [hu_eq, hv_eq, h]; cases w with
      | orig i =>
        fin_cases i
        · simp [invSquare0, max_eq_right hu1]
        · rfl
        · rfl
        · exfalso; revert hmem; decide
        · simp only [invSquare0, RP2SubdivVertex.orig.injEq, reduceCtorEq, Fin.reduceFinMk,
            Fin.reduceEq, ↓reduceIte]
          split_ifs <;> rw [max_eq_left (by linarith)]
        · exfalso; revert hmem; decide
      | mid12 => simp [invSquare0]; linarith
      | mid23 => rfl
      | mid13 => have := abs_nonneg u; simp [invSquare0]; linarith
      | center123 => simp [invSquare0]
  match j with
  | 0 => exact x.2
  | 1 =>
    have hu_abs : |affineChartMap 0 x.1 1| = 1 := le_antisymm (hbound 1) <| by
      have h := (rp2OfVec_mem_betaReal_iff 1 (affineChartMap_ne_zero 0 x.1)).1 hj 0
      rwa [affineChartMap_self_eq_one, abs_one] at h
    rcases abs_eq (zero_le_one (α := ℝ)) |>.1 hu_abs with hu | hu
    · exact mem_rp2BSet_of_split3 (j := 1) (a := .center123) (b := .mid12) (c := .orig 5)
        (τ₁ := {.orig 1, .center123, .mid12}) (τ₂ := {.orig 1, .mid12, .orig 5})
        (by rw [rp2BFacets1_eq]; decide) (by rw [rp2BFacets1_eq]; decide) (by simp) (by simp)
        (hzero_of_abs1.1.1 hu) (by
          rw [rp2BFacets0_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro τ (rfl | rfl | rfl | rfl | rfl | rfl) ha hc <;> simp at ha hc)
    · exact ⟨x.2.1, {.orig 1, .orig 4, .orig 3},
        by rw [rp2BFacets1_eq]; decide, (hzero_of_abs1.1.2 hu).trans (by simp)⟩
  | 2 =>
    have hv_abs : |affineChartMap 0 x.1 2| = 1 := le_antisymm (hbound 2) <| by
      have h := (rp2OfVec_mem_betaReal_iff 2 (affineChartMap_ne_zero 0 x.1)).1 hj 0
      rwa [affineChartMap_self_eq_one, abs_one] at h
    rcases abs_eq (zero_le_one (α := ℝ)) |>.1 hv_abs with hv | hv
    · exact mem_rp2BSet_of_split3 (j := 2) (a := .center123) (b := .mid13) (c := .orig 4)
        (τ₁ := {.orig 2, .center123, .mid13}) (τ₂ := {.orig 2, .mid13, .orig 4})
        (by rw [rp2BFacets2_eq]; decide) (by rw [rp2BFacets2_eq]; decide) (by simp) (by simp)
        (hzero_of_abs1.2.1 hv) (by
          rw [rp2BFacets0_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro τ (rfl | rfl | rfl | rfl | rfl | rfl) ha hc <;> simp at ha hc)
    · exact ⟨x.2.1, {.orig 2, .orig 5, .orig 3},
        by rw [rp2BFacets2_eq]; decide, (hzero_of_abs1.2.2 hv).trans (by simp)⟩
private lemma mem_rp2BSet_of_chartConeMap_mem {i j : Fin 3} {x : rp2BSet i}
    (hj : (chartConeMap i x : RealProjectiveSpace 2) ∈ betaReal j) : x.1 ∈ rp2BSet j := by
  have hstep {a : Fin 3} (ha : ∀ {y : rp2BSet a} {k : Fin 3},
      (chartConeMap a y : RealProjectiveSpace 2) ∈ betaReal k → y.1 ∈ rp2BSet k)
      {y : rp2BSet (a + 1)} {k : Fin 3}
      (hk : (chartConeMap (a + 1) y : RealProjectiveSpace 2) ∈ betaReal k) : y.1 ∈ rp2BSet k := by
    have hmem : (chartConeMap a ⟨rp2SubdivRealS.symm y.1,
        rp2SubdivRealS_symm_mem_rp2BSet y.2⟩ : RealProjectiveSpace 2) ∈ betaReal (k - 1) := by
      rw [← sigmaReal_mem_betaReal_iff (k - 1), sub_add_cancel, ← chartConeMap_succ_symm a y.2]
      exact hk
    simpa [rp2SubdivRealS.apply_symm_apply] using
      ((rp2SubdivRealS_image_rp2BSet (k - 1)) ▸ mem_image_of_mem _ (ha hmem) :
        rp2SubdivRealS (rp2SubdivRealS.symm y.1) ∈ rp2BSet ((k - 1) + 1))
  fin_cases i
  · exact mem_rp2BSet_of_chartConeMap0_mem hj
  · exact hstep (a := 0) mem_rp2BSet_of_chartConeMap0_mem hj
  · exact hstep (a := 1) (hstep (a := 0) mem_rp2BSet_of_chartConeMap0_mem) hj
lemma exists_mem_rp2BSet (x : SubdivSpace) : ∃ j : Fin 3, x ∈ rp2BSet j :=
  Set.mem_iUnion.1 (iUnion_rp2BSet ▸ mem_univ x)
lemma exists_mem_betaReal (p : RealProjectiveSpace 2) : ∃ j : Fin 3, p ∈ betaReal j :=
  Set.mem_iUnion.1 (iUnion_betaReal ▸ mem_univ p)
/-- Glued piecewise-affine map `|rp2SixSubdiv| → RP²` matching `chartConeMap j` on each `|B_j|`. -/
def gluedRealizationToRP2 (x : SubdivSpace) : RealProjectiveSpace 2 := by
  classical
  exact if h0 : x ∈ rp2BSet 0 then chartConeMap 0 ⟨x, h0⟩
  else if h1 : x ∈ rp2BSet 1 then chartConeMap 1 ⟨x, h1⟩
  else chartConeMap 2 ⟨x, by obtain ⟨j, hj⟩ := exists_mem_rp2BSet x; fin_cases j <;> simp_all⟩
lemma gluedRealizationToRP2_eq_of_mem {j : Fin 3} {x : SubdivSpace} (hx : x ∈ rp2BSet j) :
    gluedRealizationToRP2 x = chartConeMap j ⟨x, hx⟩ := by
  dsimp [gluedRealizationToRP2]; split_ifs with h0 h1 <;> exact chartConeMap_agree x _ hx
lemma continuous_chartConeMap (j : Fin 3) : Continuous (chartConeMap j) := by
  have hcoord (i : Fin 3) : Continuous fun x : rp2BSet j ↦ affineChartMap j x.1 i := by
    dsimp [affineChartMap]
    refine Finset.induction_on Finset.univ continuous_const fun a s ha ih ↦ ?_
    have hadd : Continuous fun x : rp2BSet j ↦
        x.1.1 a * chartVec j a i + ∑ v ∈ s, x.1.1 v * chartVec j v i :=
      ((((continuous_apply a).comp
        (AbstractSimplicialComplex.continuous_realization_coe rp2SixSubdiv)).comp
        continuous_subtype_val).mul continuous_const).add ih
    simpa only [Finset.sum_insert ha] using hadd
  exact Continuous.subtype_mk ((homeomorphProjectivization 2).symm.continuous.comp
    (Projectivization.continuous_mk (continuous_pi hcoord) _)) _
lemma chartConeMap_surjective (j : Fin 3) : Function.Surjective (chartConeMap j) := by
  have hstep {a : Fin 3} (ha : Function.Surjective (chartConeMap a)) :
      Function.Surjective (chartConeMap (a + 1)) := fun q ↦ by
    obtain ⟨y, hy⟩ := ha ⟨sigmaReal.symm q.1,
      (sigmaReal_mem_betaReal_iff a _).1 ((sigmaReal.apply_symm_apply q.1).symm ▸ q.2)⟩
    exact ⟨⟨rp2SubdivRealS y.1, (rp2SubdivRealS_image_rp2BSet a) ▸ mem_image_of_mem _ y.2⟩,
      Subtype.ext (by rw [chartConeMap_succ_eq a y, hy, sigmaReal.apply_symm_apply])⟩
  fin_cases j
  exacts [chartConeMap0_bijective.2, hstep (a := 0) chartConeMap0_bijective.2,
    hstep (a := 1) (hstep (a := 0) chartConeMap0_bijective.2)]
lemma chartConeMap_injective (j : Fin 3) : Function.Injective (chartConeMap j) := by
  have hstep {a : Fin 3} (ha : Function.Injective (chartConeMap a)) :
      Function.Injective (chartConeMap (a + 1)) := fun x y hxy ↦ by
    have heq' : chartConeMap a ⟨rp2SubdivRealS.symm x.1, rp2SubdivRealS_symm_mem_rp2BSet x.2⟩ =
        chartConeMap a ⟨rp2SubdivRealS.symm y.1, rp2SubdivRealS_symm_mem_rp2BSet y.2⟩ :=
      Subtype.ext (sigmaReal.injective (by
        rw [← chartConeMap_succ_symm a x.2, ← chartConeMap_succ_symm a y.2,
          congrArg Subtype.val hxy]))
    exact Subtype.ext (rp2SubdivRealS.symm.injective (congrArg Subtype.val (ha heq')))
  fin_cases j
  exacts [chartConeMap0_bijective.1, hstep (a := 0) chartConeMap0_bijective.1,
    hstep (a := 1) (hstep (a := 0) chartConeMap0_bijective.1)]
lemma gluedRealizationToRP2_mem_betaReal_iff (j : Fin 3) (x : SubdivSpace) :
    gluedRealizationToRP2 x ∈ betaReal j ↔ x ∈ rp2BSet j := by
  refine ⟨fun hj ↦ ?_, fun hx ↦ gluedRealizationToRP2_eq_of_mem hx ▸ (chartConeMap j ⟨x, hx⟩).2⟩
  obtain ⟨i, hi⟩ := exists_mem_rp2BSet x
  rw [gluedRealizationToRP2_eq_of_mem hi] at hj; exact mem_rp2BSet_of_chartConeMap_mem hj
/-- Explicit homeomorphism `|rp2SixSubdiv| ≃ₜ RP²` mapping `|B_j|` onto `β_j` and
conjugating `S` to `Σ`. -/
def rp2SubdivHomeoRealProjective : SubdivSpace ≃ₜ RealProjectiveSpace 2 := by
  have hcp (j : Fin 3) : ContinuousOn gluedRealizationToRP2 (rp2BSet j) :=
    continuousOn_iff_continuous_domRestrict.2 ((continuous_subtype_val.comp
      (continuous_chartConeMap j)).congr fun x ↦ (gluedRealizationToRP2_eq_of_mem x.2).symm)
  have hcont : Continuous gluedRealizationToRP2 := by
    have hc := ContinuousOn.union_of_isClosed
      (ContinuousOn.union_of_isClosed (hcp 0) (hcp 1) (isClosed_rp2BSet 0) (isClosed_rp2BSet 1))
      (hcp 2) ((isClosed_rp2BSet 0).union (isClosed_rp2BSet 1)) (isClosed_rp2BSet 2)
    rwa [rp2BSet_union_eq_univ, continuousOn_univ] at hc
  refine hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective gluedRealizationToRP2 ⟨?_, ?_⟩)
  · intro x y hxy; obtain ⟨j, hj⟩ := exists_mem_betaReal (gluedRealizationToRP2 x)
    have hxj := (gluedRealizationToRP2_mem_betaReal_iff j x).1 hj
    have hyj := (gluedRealizationToRP2_mem_betaReal_iff j y).1 (hxy ▸ hj)
    exact congrArg Subtype.val (@chartConeMap_injective j ⟨x, hxj⟩ ⟨y, hyj⟩ (Subtype.ext <| by
      rw [← gluedRealizationToRP2_eq_of_mem hxj, ← gluedRealizationToRP2_eq_of_mem hyj, hxy]))
  · intro p; obtain ⟨j, hj⟩ := exists_mem_betaReal p
    obtain ⟨x, hx⟩ := chartConeMap_surjective j ⟨p, hj⟩
    exact ⟨x.1, (gluedRealizationToRP2_eq_of_mem x.2).trans (congrArg Subtype.val hx)⟩
lemma rp2SubdivHomeoRealProjective_apply (x : SubdivSpace) :
    rp2SubdivHomeoRealProjective x = gluedRealizationToRP2 x := rfl
theorem rp2SubdivHomeoRealProjective_apply_of_mem {j : Fin 3} {x : SubdivSpace}
    (hx : x ∈ rp2BSet j) : rp2SubdivHomeoRealProjective x = chartConeMap j ⟨x, hx⟩ :=
  gluedRealizationToRP2_eq_of_mem hx
theorem rp2SubdivHomeoRealProjective_image_rp2BSet (j : Fin 3) :
    rp2SubdivHomeoRealProjective '' rp2BSet j = betaReal j := by
  ext p; rw [rp2SubdivHomeoRealProjective.image_eq_preimage_symm]
  have h := (gluedRealizationToRP2_mem_betaReal_iff j (rp2SubdivHomeoRealProjective.symm p)).symm
  rwa [← rp2SubdivHomeoRealProjective_apply, rp2SubdivHomeoRealProjective.apply_symm_apply] at h
theorem disjoint_interior_rp2BSet {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (interior (rp2BSet i)) (interior (rp2BSet j)) := by
  rw [← Set.disjoint_image_iff rp2SubdivHomeoRealProjective.injective,
    rp2SubdivHomeoRealProjective.image_interior, rp2SubdivHomeoRealProjective.image_interior,
    rp2SubdivHomeoRealProjective_image_rp2BSet, rp2SubdivHomeoRealProjective_image_rp2BSet]
  exact disjoint_interior_betaReal hij
theorem rp2SubdivHomeoRealProjective_rp2SubdivRealS (x : SubdivSpace) :
    rp2SubdivHomeoRealProjective (rp2SubdivRealS x) =
      sigmaReal (rp2SubdivHomeoRealProjective x) := by
  obtain ⟨j, hx⟩ := exists_mem_rp2BSet x
  rw [rp2SubdivHomeoRealProjective_apply_of_mem
    ((rp2SubdivRealS_image_rp2BSet j) ▸ mem_image_of_mem _ hx),
    rp2SubdivHomeoRealProjective_apply_of_mem hx]; exact chartConeMap_succ_eq j ⟨x, hx⟩
/-- Explicit `S`-equivariant homeomorphism `|RP²₆| ≃ₜ RP²`. -/
def rp2SixHomeoRealProjective :
    AbstractSimplicialComplex.Realization rp2Six ≃ₜ RealProjectiveSpace 2 :=
  rp2SubdivToOrig.symm.trans rp2SubdivHomeoRealProjective
theorem rp2SixHomeoRealProjective_rp2RealS (x : AbstractSimplicialComplex.Realization rp2Six) :
    rp2SixHomeoRealProjective (rp2RealS x) = sigmaReal (rp2SixHomeoRealProjective x) := by
  have hcomm : rp2SubdivToOrig.symm (rp2RealS x) = rp2SubdivRealS (rp2SubdivToOrig.symm x) :=
    rp2SubdivToOrig.injective (by simp [rp2SubdivToOrig_rp2SubdivRealS])
  simp only [rp2SixHomeoRealProjective, Homeomorph.trans_apply, hcomm,
    rp2SubdivHomeoRealProjective_rp2SubdivRealS]
end RealizationHomeomorphisms
end
end Papers.arxiv_2205_00595.RealCase
