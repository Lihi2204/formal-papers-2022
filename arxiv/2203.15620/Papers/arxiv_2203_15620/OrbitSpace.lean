module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel W. van Wyk and Dana P. Williams,
"Properties preserved by groupoid equivalence", arXiv:2203.15620 (v1),
https://arxiv.org/abs/2203.15620. Original paper copyright (c) 2022 Daniel W. van Wyk and
Dana P. Williams, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2203_15620.ProperCartan
public import Papers.arxiv_2203_15620.Principal
public import PaperLib.Topology.Hyperspace.Chabauty

/-!
# Orbit Spaces, Minimality, Fell Topology, and the Closed Subgroup Space

This module formalizes the first part of Section 4 (`\label{sec:orbits-isotropy}`,
`main.tex:1020–1210`) of van Wyk and Williams (*Properties preserved by groupoid equivalence*,
`arXiv:2203.15620v1`):

1. **Orbit spaces, minimality, and separation (`\label{prop-orbit-space}`, `\label{cor-minimal}`,
   `\label{cor-tone-orbit-space}`)**:
   `OrbitSpace`, `orbitSpaceHomeomorph`, `nonempty_orbitSpaceHomeomorph_of_equivalence`,
   `IsMinimalGroupoid`, `isMinimalGroupoid_iff_of_equivalence`, and
   `orbitSpace_t0_t1_t2_of_equivalence`.
2. **Fell topology on closed sets and the closed subgroup space $\Sigma_0(G)$
   (`\cite{wil:toolkit}*{\S3.4, Lemma~3.22}`, `\eqref{eq:4a}`)**:
   uses the canonical Chabauty–Fell hyperspace `TopologicalSpace.ChabautyCloseds`, with
   `tendsto_chabautyCloseds_iff_ultrafilter`, `ClosedSubgroupSpace` with its pure Fell subspace
   topology (`ClosedSubgroupSpace.instTopologicalSpace`,
   `ClosedSubgroupSpace.toChabautyCloseds_injective`, `ClosedSubgroupSpace.continuous_obj`,
   `ClosedSubgroupSpace.instTopologicalSpace_eq_induced_toProd`), `isotropyClosedSubgroup`,
   `IsContinuousIsotropyAt`, `blowUp_isotropy_arrowSet_eq`, and
   `TopGroupoidIso.closedSubgroupHomeomorph`.
3. **Abelian isotropy and the orbit equivalence relation (`\label{rem-iso-props}`,
   `main.tex:1023–1030, 1190–1209`)**:
   `HasAbelianIsotropy`, `hasAbelianIsotropy_iff_of_equivalence`, `blowUpAutIso`,
   `HasAbelianIsotropy.blowUp`, `OrbitRel`, and `isClosed_orbitRel_of_t2Space_orbitSpace`.

Blow-up convergence in $\Sigma_0(G[X])$, continuity of isotropy under equivalence, and properness
modulo isotropy are formalized in `Papers.«arxiv-2203.15620».ProperModuloIsotropy`.

## Source correspondence

- `\label{rem-iso-props}`: `Papers.«arxiv-2203.15620».HasAbelianIsotropy`,
  `Papers.«arxiv-2203.15620».hasAbelianIsotropy_iff_of_equivalence`.
- `\label{prop-orbit-space}`: `Papers.«arxiv-2203.15620».OrbitSpace`,
  `Papers.«arxiv-2203.15620».orbitSpaceHomeomorph`,
  `Papers.«arxiv-2203.15620».nonempty_orbitSpaceHomeomorph_of_equivalence`.
- `\label{cor-minimal}`: `Papers.«arxiv-2203.15620».IsMinimalGroupoid`,
  `Papers.«arxiv-2203.15620».isMinimalGroupoid_iff_of_equivalence`.
- `\label{cor-tone-orbit-space}`: `Papers.«arxiv-2203.15620».orbitSpace_t0_t1_t2_of_equivalence`.
- `\cite{wil:toolkit}*{Lemma~3.22}`: `TopologicalSpace.ChabautyCloseds`,
  `Papers.«arxiv-2203.15620».tendsto_chabautyCloseds_iff_ultrafilter`.
- `\eqref{eq:4a}`: `Papers.«arxiv-2203.15620».blowUp_isotropy_arrowSet_eq`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_15620

open CategoryTheory Filter Function Set Topology

section Helpers

private theorem dense_preimage_of_isOpenMap' {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsOpenMap f) {s : Set Y} (hs : Dense s) :
    Dense (f ⁻¹' s) :=
  dense_iff_inter_open.mpr fun U hU ⟨x, hxU⟩ ↦
    let ⟨_, ⟨x', hx'U, rfl⟩, hys⟩ := hs.inter_open_nonempty _ (hf U hU) ⟨f x, x, hxU, rfl⟩
    ⟨x', hx'U, hys⟩

private theorem dense_image_of_surjective' {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf_cont : Continuous f) (hf_surj : Function.Surjective f)
    {s : Set X} (hs : Dense s) : Dense (f '' s) :=
  dense_iff_inter_open.mpr fun V hV ⟨y, hyV⟩ ↦
    let ⟨x, hx⟩ := hf_surj y
    let ⟨x', hx'V, hx's⟩ := hs.inter_open_nonempty _ (hV.preimage hf_cont)
      ⟨x, by rw [Set.mem_preimage, hx]; exact hyV⟩
    ⟨f x', hx'V, x', hx's, rfl⟩

/-- Isotropy group isomorphism `Aut u ≃* Aut (φ.objHomeomorph u)` induced by `φ`. -/
def TopGroupoidIso.autIso {A B : Type*} [Category A] [Category B] [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace (Quiver.Total A)] [TopologicalSpace (Quiver.Total B)]
    (φ : TopGroupoidIso A B) (u : A) : Aut u ≃* Aut (φ.objHomeomorph u) where
  toFun g := Aut.of
    { hom := φ.toFun.map g.asIso.hom, inv := φ.toFun.map g.asIso.inv
      hom_inv_id := by
        change φ.toFun.map g.asIso.hom ≫ φ.toFun.map g.asIso.inv = 𝟙 (φ.toFun.obj u)
        rw [← φ.toFun.map_comp, g.asIso.hom_inv_id, φ.toFun.map_id]
      inv_hom_id := by
        change φ.toFun.map g.asIso.inv ≫ φ.toFun.map g.asIso.hom = 𝟙 (φ.toFun.obj u)
        rw [← φ.toFun.map_comp, g.asIso.inv_hom_id, φ.toFun.map_id] }
  invFun h :=
    let p : φ.invFun.obj (φ.objHomeomorph u) = u := Functor.congr_obj φ.left_inv u
    Aut.of
      { hom := eqToHom p.symm ≫ φ.invFun.map h.asIso.hom ≫ eqToHom p
        inv := eqToHom p.symm ≫ φ.invFun.map h.asIso.inv ≫ eqToHom p
        hom_inv_id := by
          calc (eqToHom p.symm ≫ φ.invFun.map h.asIso.hom ≫ eqToHom p) ≫
                (eqToHom p.symm ≫ φ.invFun.map h.asIso.inv ≫ eqToHom p)
              = eqToHom p.symm ≫ φ.invFun.map h.asIso.hom ≫
                  (eqToHom p ≫ eqToHom p.symm) ≫ φ.invFun.map h.asIso.inv ≫ eqToHom p := by
                simp only [Category.assoc]
            _ = eqToHom p.symm ≫ (φ.invFun.map h.asIso.hom ≫ φ.invFun.map h.asIso.inv) ≫
                  eqToHom p := by
                rw [eqToHom_trans, eqToHom_refl, Category.id_comp,
                  ← Category.assoc (φ.invFun.map h.asIso.hom)]
            _ = 𝟙 u := by rw [← φ.invFun.map_comp, h.asIso.hom_inv_id, φ.invFun.map_id]; simp
        inv_hom_id := by
          calc (eqToHom p.symm ≫ φ.invFun.map h.asIso.inv ≫ eqToHom p) ≫
                (eqToHom p.symm ≫ φ.invFun.map h.asIso.hom ≫ eqToHom p)
              = eqToHom p.symm ≫ φ.invFun.map h.asIso.inv ≫
                  (eqToHom p ≫ eqToHom p.symm) ≫ φ.invFun.map h.asIso.hom ≫ eqToHom p := by
                simp only [Category.assoc]
            _ = eqToHom p.symm ≫ (φ.invFun.map h.asIso.inv ≫ φ.invFun.map h.asIso.hom) ≫
                  eqToHom p := by
                rw [eqToHom_trans, eqToHom_refl, Category.id_comp,
                  ← Category.assoc (φ.invFun.map h.asIso.inv)]
            _ = 𝟙 u := by rw [← φ.invFun.map_comp, h.asIso.inv_hom_id, φ.invFun.map_id]; simp }
  left_inv g := Aut.ext (Iso.ext (by
    change eqToHom (Functor.congr_obj φ.left_inv u).symm ≫
      φ.invFun.map (φ.toFun.map g.asIso.hom) ≫ eqToHom (Functor.congr_obj φ.left_inv u) =
      g.asIso.hom
    have hmap : φ.invFun.map (φ.toFun.map g.asIso.hom) =
        (φ.toFun ⋙ φ.invFun).map g.asIso.hom := rfl
    rw [hmap, Functor.congr_hom φ.left_inv g.asIso.hom]; simp))
  right_inv h := Aut.ext (Iso.ext (by
    change Aut (φ.toFun.obj u) at h
    have map_eqTo : ∀ {a b : A} (q : a = b),
        φ.toFun.map (eqToHom q) = eqToHom (congrArg φ.toFun.obj q) := by rintro _ _ rfl; simp
    have h1 := map_eqTo (Functor.congr_obj φ.left_inv u).symm
    have h2 := map_eqTo (Functor.congr_obj φ.left_inv u)
    have hmap : φ.toFun.map (φ.invFun.map h.asIso.hom) =
        (φ.invFun ⋙ φ.toFun).map h.asIso.hom := rfl
    change φ.toFun.map (eqToHom (Functor.congr_obj φ.left_inv u).symm ≫
      φ.invFun.map h.asIso.hom ≫ eqToHom (Functor.congr_obj φ.left_inv u)) = h.asIso.hom
    rw [Functor.map_comp, Functor.map_comp, h1, h2, hmap,
      Functor.congr_hom φ.right_inv h.asIso.hom]
    simp))
  map_mul' a b := Aut.ext (Iso.ext (φ.toFun.map_comp b.asIso.hom a.asIso.hom))

@[simp]
theorem TopGroupoidIso.autIso_hom {A B : Type*} [Category A] [Category B] [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace (Quiver.Total A)] [TopologicalSpace (Quiver.Total B)]
    (φ : TopGroupoidIso A B) (u : A) (g : Aut u) :
    (φ.autIso u g).asIso.hom = φ.toFun.map g.asIso.hom := rfl

private theorem totalHomeomorph_aut_mk {A B : Type*} [Category A] [Category B]
    [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace (Quiver.Total A)] [TopologicalSpace (Quiver.Total B)]
    (φ : TopGroupoidIso A B) (u : A) (g : Aut u) :
    φ.totalHomeomorph ⟨u, u, g.asIso.hom⟩ =
      ⟨φ.objHomeomorph u, φ.objHomeomorph u, (φ.autIso u g).asIso.hom⟩ := rfl

end Helpers

/-! ### 1. Orbit Spaces, Minimality, and Separation (`main.tex:1032–1086`) -/

/-- The orbit equivalence relation on objects of a groupoid `G`: `u ~ v` if there exists an arrow
`a : Quiver.Total G` with `a.left = u` and `a.right = v` (`main.tex:1032`). -/
def orbitSetoid (G : Type*) [Category G] [IsGroupoid G] : Setoid G where
  r u v := ∃ a : Quiver.Total G, a.left = u ∧ a.right = v
  iseqv :=
    { refl u := ⟨⟨u, u, 𝟙 u⟩, rfl, rfl⟩
      symm := by rintro u v ⟨a, rfl, rfl⟩; exact ⟨⟨a.right, a.left, inv a.hom⟩, rfl, rfl⟩
      trans := by
        rintro u v w ⟨a, rfl, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a.comp b hb.symm, Quiver.Total.comp_left a b hb.symm,
          Quiver.Total.comp_right a b hb.symm⟩ }

/-- Two objects in a groupoid `G` lie in the same orbit if and only if they are isomorphic
(`IsIsomorphic u v`). -/
theorem orbitSetoid_iff_isIsomorphic {G : Type*} [Category G] [IsGroupoid G] (u v : G) :
    orbitSetoid G u v ↔ IsIsomorphic u v :=
  ⟨fun ⟨⟨_, _, f⟩, rfl, rfl⟩ ↦ ⟨asIso f⟩, fun ⟨iso⟩ ↦ ⟨⟨u, v, iso.hom⟩, rfl, rfl⟩⟩

/-- The orbit space `G \ G^{(0)} = G^{(0)} / G` of a groupoid `G`, equipped with the quotient
topology (`main.tex:1032–1034`). -/
abbrev OrbitSpace (G : Type*) [Category G] [IsGroupoid G] : Type _ :=
  Quotient (orbitSetoid G)

/-- **Williams *Tool Kit* Proposition 2.12 (`main.tex:1049`)**: when `G` has open source and range
maps, the canonical orbit quotient map `G → OrbitSpace G` is open. -/
theorem isOpenMap_orbitMk (G : Type*) [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsOpenGroupoid G] :
    IsOpenMap (Quotient.mk (orbitSetoid G)) := by
  intro U hU; rw [isOpen_coinduced]
  have hsat : Quotient.mk (orbitSetoid G) ⁻¹' (Quotient.mk (orbitSetoid G) '' U) =
      Quiver.Total.right '' (Quiver.Total.left ⁻¹' U) := by
    ext v; simp only [Set.mem_preimage, Set.mem_image, Quotient.eq]
    exact ⟨fun ⟨_, huU, a, hal, har⟩ ↦ ⟨a, hal.symm ▸ huU, har⟩,
      fun ⟨a, haU, har⟩ ↦ ⟨a.left, haU, a, rfl, har⟩⟩
  change IsOpen (Quotient.mk (orbitSetoid G) ⁻¹' (Quotient.mk (orbitSetoid G) '' U)); rw [hsat]
  exact (IsOpenGroupoid.isOpenMap_target (G := G)) _
    (hU.preimage TauCeti.IsTopologicalGroupoid.continuous_source)

/-- A groupoid `G` acts *minimally* on its unit space (`main.tex:1058–1059`) if every orbit
`G · u = { v : G | Nonempty (u ⟶ v) }` is dense in `G^{(0)}`. -/
def IsMinimalGroupoid (G : Type*) [Category G] [TopologicalSpace G] : Prop :=
  ∀ u : G, Dense { v : G | Nonempty (u ⟶ v) }

/-- When `G` has open range and source maps, `G` is minimal if and only if every point of
`OrbitSpace G` is dense (`main.tex:1059–1061`). -/
theorem isMinimalGroupoid_iff_dense_singleton_orbitSpace (G : Type*) [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsOpenGroupoid G] :
    IsMinimalGroupoid G ↔ ∀ q : OrbitSpace G, Dense ({q} : Set (OrbitSpace G)) := by
  have horb : ∀ u : G, { v : G | Nonempty (u ⟶ v) } =
      Quotient.mk (orbitSetoid G) ⁻¹' {Quotient.mk (orbitSetoid G) u} := fun u ↦ by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, Quotient.eq]
    exact ⟨fun ⟨f⟩ ↦ ⟨⟨v, u, inv f⟩, rfl, rfl⟩, fun ⟨⟨_, _, f⟩, rfl, rfl⟩ ↦ ⟨inv f⟩⟩
  refine ⟨fun h q ↦ Quotient.inductionOn q fun u ↦ ?_,
    fun h u ↦ by rw [horb u]; exact dense_preimage_of_isOpenMap' (isOpenMap_orbitMk G) (h _)⟩
  have himg := dense_image_of_surjective' (f := Quotient.mk (orbitSetoid G))
    continuous_quotient_mk' Quotient.mk_surjective ((horb u) ▸ h u)
  rwa [Quotient.mk_surjective.image_preimage] at himg

section OrbitEquivalence

variable {G H : Type*} [Category G] [IsGroupoid G] [Category H] [IsGroupoid H]
  [TopologicalSpace G] [TopologicalSpace H]
  [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]

private lemma leftQuotientHomeomorph_symm_anchor {Z : Type*} [TopologicalSpace Z]
    (E : GroupoidEquivalence G H Z) (z : Z) :
    E.leftQuotientHomeomorph.symm (E.left.anchor z) = Quotient.mk E.right.orbitSetoid z :=
  E.leftQuotientHomeomorph.injective (E.leftQuotientHomeomorph.apply_symm_apply _)

private lemma rightQuotientHomeomorph_symm_anchor {Z : Type*} [TopologicalSpace Z]
    (E : GroupoidEquivalence G H Z) (z : Z) :
    E.rightQuotientHomeomorph.symm (E.right.anchor z) = Quotient.mk E.left.orbitSetoid z :=
  E.rightQuotientHomeomorph.injective (E.rightQuotientHomeomorph.apply_symm_apply _)

lemma orbitSpaceHomeomorph_wd_right {Z : Type*} [TopologicalSpace Z]
    (E : GroupoidEquivalence G H Z) (z₁ z₂ : Z) (h : E.right.orbitSetoid z₁ z₂) :
    Quotient.mk (orbitSetoid H) (E.right.anchor z₁) =
      Quotient.mk (orbitSetoid H) (E.right.anchor z₂) := by
  rcases h with ⟨b, hb, rfl⟩
  exact (Quotient.sound (s := orbitSetoid H) ⟨b, (E.right.anchor_smul z₁ b hb).symm, hb.symm⟩).symm

lemma orbitSpaceHomeomorph_wd_left {Z : Type*} [TopologicalSpace Z]
    (E : GroupoidEquivalence G H Z) (z₁ z₂ : Z) (h : E.left.orbitSetoid z₁ z₂) :
    Quotient.mk (orbitSetoid G) (E.left.anchor z₁) =
      Quotient.mk (orbitSetoid G) (E.left.anchor z₂) := by
  rcases h with ⟨a, ha, rfl⟩
  exact (Quotient.sound (s := orbitSetoid G) ⟨a, ha, (E.left.anchor_smul a z₂ ha).symm⟩).symm

/-- **Proposition (`\label{prop-orbit-space}`, `main.tex:1036–1056`, Williams *Tool Kit* Lemma
2.41)**: a `(G, H)`-equivalence `E` induces a canonical homeomorphism
`OrbitSpace G ≃ₜ OrbitSpace H` sending `G · r(z) ↦ s(z) · H`. -/
noncomputable def orbitSpaceHomeomorph {Z : Type*} [TopologicalSpace Z]
    (E : GroupoidEquivalence G H Z) : OrbitSpace G ≃ₜ OrbitSpace H := by
  let qH_Z : Quotient E.right.orbitSetoid → OrbitSpace H :=
    Quotient.lift (fun z : Z ↦ Quotient.mk (orbitSetoid H) (E.right.anchor z))
      (orbitSpaceHomeomorph_wd_right E)
  let fG : G → OrbitSpace H := qH_Z ∘ E.leftQuotientHomeomorph.symm
  have hfG_anc : ∀ z : Z, fG (E.left.anchor z) = Quotient.mk (orbitSetoid H) (E.right.anchor z) :=
    fun z ↦ by
      change qH_Z (E.leftQuotientHomeomorph.symm _) = _
      rw [leftQuotientHomeomorph_symm_anchor]; rfl
  let qG_Z : Quotient E.left.orbitSetoid → OrbitSpace G :=
    Quotient.lift (fun z : Z ↦ Quotient.mk (orbitSetoid G) (E.left.anchor z))
      (orbitSpaceHomeomorph_wd_left E)
  let fH : H → OrbitSpace G := qG_Z ∘ E.rightQuotientHomeomorph.symm
  have hfH_anc : ∀ z : Z, fH (E.right.anchor z) = Quotient.mk (orbitSetoid G) (E.left.anchor z) :=
    fun z ↦ by
      change qG_Z (E.rightQuotientHomeomorph.symm _) = _
      rw [rightQuotientHomeomorph_symm_anchor]; rfl
  refine
    { toFun := Quotient.lift fG fun u₁ u₂ ⟨a, ha₁, ha₂⟩ ↦ by
        obtain ⟨z₁, hz₁⟩ := E.surjective_left_anchor u₁
        rw [← hz₁, ← (E.left.anchor_smul a z₁ (ha₁.trans hz₁.symm)).trans ha₂,
          hfG_anc z₁, hfG_anc (E.left.smul a z₁ (ha₁.trans hz₁.symm))]
        exact congrArg (Quotient.mk (orbitSetoid H))
          (E.right_anchor_left_smul a z₁ (ha₁.trans hz₁.symm)).symm
      invFun := Quotient.lift fH fun v₁ v₂ ⟨b, hb₁, hb₂⟩ ↦ by
        obtain ⟨z₂, hz₂⟩ := E.surjective_right_anchor v₂
        conv_lhs => rw [← (E.right.anchor_smul z₂ b (hz₂.trans hb₂.symm)).trans hb₁]
        conv_rhs => rw [← hz₂]
        rw [hfH_anc (E.right.smul z₂ b (hz₂.trans hb₂.symm)), hfH_anc z₂]
        exact congrArg (Quotient.mk (orbitSetoid G))
          (E.left_anchor_right_smul z₂ b (hz₂.trans hb₂.symm))
      left_inv := fun q ↦ Quotient.inductionOn q fun u ↦ by
        obtain ⟨z, rfl⟩ := E.surjective_left_anchor u
        dsimp only [Quotient.lift_mk]; rw [hfG_anc z]; exact hfH_anc z
      right_inv := fun q ↦ Quotient.inductionOn q fun v ↦ by
        obtain ⟨z, rfl⟩ := E.surjective_right_anchor v
        dsimp only [Quotient.lift_mk]; rw [hfH_anc z]; exact hfG_anc z
      continuous_toFun := (((continuous_quotient_mk'.comp E.right.continuous_anchor).quotient_lift
        _).comp E.leftQuotientHomeomorph.symm.continuous).quotient_lift _
      continuous_invFun := (((continuous_quotient_mk'.comp E.left.continuous_anchor).quotient_lift
        _).comp E.rightQuotientHomeomorph.symm.continuous).quotient_lift _ }

@[simp]
theorem orbitSpaceHomeomorph_apply_mk_left {Z : Type*} [TopologicalSpace Z]
    (E : GroupoidEquivalence G H Z) (z : Z) :
    orbitSpaceHomeomorph E (Quotient.mk (orbitSetoid G) (E.left.anchor z)) =
      Quotient.mk (orbitSetoid H) (E.right.anchor z) := by
  have h1 : orbitSpaceHomeomorph E (Quotient.mk (orbitSetoid G) (E.left.anchor z)) =
      Quotient.lift (fun z' : Z ↦ Quotient.mk (orbitSetoid H) (E.right.anchor z'))
        (orbitSpaceHomeomorph_wd_right E)
        (E.leftQuotientHomeomorph.symm (E.left.anchor z)) := rfl
  rw [h1, leftQuotientHomeomorph_symm_anchor]; rfl

@[simp]
theorem orbitSpaceHomeomorph_symm_apply_mk_right {Z : Type*} [TopologicalSpace Z]
    (E : GroupoidEquivalence G H Z) (z : Z) :
    (orbitSpaceHomeomorph E).symm (Quotient.mk (orbitSetoid H) (E.right.anchor z)) =
      Quotient.mk (orbitSetoid G) (E.left.anchor z) := by
  have h1 : (orbitSpaceHomeomorph E).symm (Quotient.mk (orbitSetoid H) (E.right.anchor z)) =
      Quotient.lift (fun z' : Z ↦ Quotient.mk (orbitSetoid G) (E.left.anchor z'))
        (orbitSpaceHomeomorph_wd_left E)
        (E.rightQuotientHomeomorph.symm (E.right.anchor z)) := rfl
  rw [h1, rightQuotientHomeomorph_symm_anchor]; rfl

/-- Equivalent groupoids have homeomorphic orbit spaces (`\label{prop-orbit-space}`). -/
theorem nonempty_orbitSpaceHomeomorph_of_equivalence (heq : EquivalentGroupoids G H) :
    Nonempty (OrbitSpace G ≃ₜ OrbitSpace H) := by
  obtain ⟨Z, tZ, ⟨E⟩⟩ := heq; exact ⟨orbitSpaceHomeomorph E⟩

/-- Topological groupoid isomorphism induces a homeomorphism on orbit spaces. -/
def TopGroupoidIso.orbitSpaceHomeomorph (φ : TopGroupoidIso G H) :
    OrbitSpace G ≃ₜ OrbitSpace H where
  toFun := Quotient.lift (fun u : G ↦ Quotient.mk (orbitSetoid H) (φ.objHomeomorph u))
    fun _ _ ⟨a, hal, har⟩ ↦ Quotient.sound ⟨φ.totalHomeomorph a,
      (φ.objHomeomorph_left a).symm.trans (congrArg φ.objHomeomorph hal),
      (φ.objHomeomorph_right a).symm.trans (congrArg φ.objHomeomorph har)⟩
  invFun := Quotient.lift (fun v : H ↦ Quotient.mk (orbitSetoid G) (φ.symm.objHomeomorph v))
    fun _ _ ⟨b, hbl, hbr⟩ ↦ Quotient.sound ⟨φ.symm.totalHomeomorph b,
      (φ.symm.objHomeomorph_left b).symm.trans (congrArg φ.symm.objHomeomorph hbl),
      (φ.symm.objHomeomorph_right b).symm.trans (congrArg φ.symm.objHomeomorph hbr)⟩
  left_inv q := Quotient.inductionOn q fun u ↦
    congrArg (Quotient.mk (orbitSetoid G))
      (((φ.symm.objHomeomorph_apply _).trans
        (congrArg φ.invFun.obj (φ.objHomeomorph_apply u))).trans
        (Functor.congr_obj φ.left_inv u))
  right_inv q := Quotient.inductionOn q fun v ↦
    congrArg (Quotient.mk (orbitSetoid H))
      (((φ.objHomeomorph_apply _).trans
        (congrArg φ.toFun.obj (φ.symm.objHomeomorph_apply v))).trans
        (Functor.congr_obj φ.right_inv v))
  continuous_toFun := (continuous_quotient_mk'.comp φ.objHomeomorph.continuous).quotient_lift _
  continuous_invFun :=
    (continuous_quotient_mk'.comp φ.symm.objHomeomorph.continuous).quotient_lift _

private theorem GroupoidEquivalence.isMinimalGroupoid_mp {Z : Type*} [TopologicalSpace Z]
    (E : GroupoidEquivalence G H Z) (hG : IsMinimalGroupoid G) : IsMinimalGroupoid H := by
  intro v; obtain ⟨z₀, rfl⟩ := E.surjective_right_anchor v
  refine (dense_image_of_surjective' E.right.continuous_anchor E.surjective_right_anchor
    (dense_preimage_of_isOpenMap' E.isOpenMap_left_anchor (hG (E.left.anchor z₀)))).mono ?_
  rintro _ ⟨z, ⟨f⟩, rfl⟩
  let a : Quiver.Total G := ⟨E.left.anchor z₀, E.left.anchor z, f⟩
  let z₁ : Z := E.left.smul a z₀ rfl
  obtain ⟨b, hb, hact⟩ := (E.left_anchor_eq_iff z₁ z).mp (E.left.anchor_smul a z₀ rfl)
  exact ⟨eqToHom (hb.symm.trans (E.right_anchor_left_smul a z₀ rfl)).symm ≫ inv b.hom ≫
    eqToHom (hact ▸ (E.right.anchor_smul z₁ b hb).symm)⟩

/-- Minimality transfers across any `(G, H)`-equivalence `E`. -/
theorem GroupoidEquivalence.isMinimalGroupoid_iff [TauCeti.IsTopologicalGroupoid G]
    [TauCeti.IsTopologicalGroupoid H] {Z : Type*} [TopologicalSpace Z]
    (E : GroupoidEquivalence G H Z) : IsMinimalGroupoid G ↔ IsMinimalGroupoid H :=
  ⟨E.isMinimalGroupoid_mp, E.symm.isMinimalGroupoid_mp⟩

/-- **Corollary (`\label{cor-minimal}`, `main.tex:1063–1067`)**: if `G` and `H` are equivalent
groupoids, then `G` acts minimally on `G^{(0)}` if and only if `H` acts minimally on `H^{(0)}`. -/
theorem isMinimalGroupoid_iff_of_equivalence [IsOpenGroupoid G] [IsOpenGroupoid H]
    (heq : EquivalentGroupoids G H) : IsMinimalGroupoid G ↔ IsMinimalGroupoid H := by
  obtain ⟨Z, tZ, ⟨E⟩⟩ := heq; exact E.isMinimalGroupoid_iff

/-- **Corollary (`\label{cor-tone-orbit-space}`, `main.tex:1078–1085`)**: if `G` and `H` are
equivalent groupoids, then `OrbitSpace G` is `T₀` (resp. `T₁`, resp. `T₂`) if and only if
`OrbitSpace H` is `T₀` (resp. `T₁`, resp. `T₂`). -/
theorem orbitSpace_t0_t1_t2_of_equivalence (heq : EquivalentGroupoids G H) :
    (T0Space (OrbitSpace G) ↔ T0Space (OrbitSpace H)) ∧
    (T1Space (OrbitSpace G) ↔ T1Space (OrbitSpace H)) ∧
    (T2Space (OrbitSpace G) ↔ T2Space (OrbitSpace H)) := by
  obtain ⟨e⟩ := nonempty_orbitSpaceHomeomorph_of_equivalence heq
  exact ⟨⟨fun _ ↦ e.symm.isEmbedding.t0Space, fun _ ↦ e.isEmbedding.t0Space⟩,
    ⟨fun _ ↦ e.symm.isEmbedding.t1Space, fun _ ↦ e.isEmbedding.t1Space⟩,
    ⟨fun _ ↦ e.t2Space, fun _ ↦ e.symm.t2Space⟩⟩

end OrbitEquivalence

/-! ### 2. Fell Topology on Closed Sets and the Closed Subgroup Space (`main.tex:1094–1179`) -/

section ChabautyConvergence

private lemma inf_principal_compl_neBot {α : Type*} {ℱ : Filter α} {S : Set α}
    (h : Sᶜ ∉ ℱ) : (ℱ ⊓ Filter.principal S).NeBot :=
  Filter.inf_principal_neBot_iff.mpr fun A hA ↦ by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact h (Filter.mem_of_superset hA fun i hiA hiS ↦
      Set.eq_empty_iff_forall_notMem.mp hemp i ⟨hiA, hiS⟩)

/-- **Williams *Tool Kit* Lemma 3.22 (`main.tex:1124, 1131, 1241`)**: ultrafilter/filter convergence
criterion for the Chabauty–Fell topology on `TopologicalSpace.ChabautyCloseds X` when `X` is
locally compact. -/
theorem tendsto_chabautyCloseds_iff_ultrafilter {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] {ι : Type*} {ℱ : Filter ι}
    (F : ι → TopologicalSpace.ChabautyCloseds X) (F₀ : TopologicalSpace.ChabautyCloseds X) :
    Tendsto F ℱ (𝓝 F₀) ↔
      (∀ (𝒰 : Ultrafilter ι), (𝒰 : Filter ι) ≤ ℱ →
        ∀ (g : ι → X) (x : X), (∀ᶠ i in 𝒰, g i ∈ (F i : Set X)) →
        Tendsto g (𝒰 : Filter ι) (𝓝 x) → x ∈ (F₀ : Set X)) ∧
      (∀ x ∈ (F₀ : Set X), ∀ U : Set X, IsOpen U → x ∈ U →
        ∀ᶠ i in ℱ, ((F i : Set X) ∩ U).Nonempty) := by
  rw [TopologicalSpace.ChabautyCloseds.tendsto_nhds_iff]; constructor
  · rintro ⟨hK_all, hU_all⟩
    refine ⟨fun 𝒰 h𝒰 g x hg_mem hg_lim ↦ ?_, fun x hx U hU hxU ↦ hU_all U hU ⟨x, hx, hxU⟩⟩
    by_contra hxF₀
    obtain ⟨K, ⟨hK_nhds, hK_comp⟩, hK_sub⟩ :=
      (compact_basis_nhds x).mem_iff.mp (F₀.isClosed.isOpen_compl.mem_nhds hxF₀)
    obtain ⟨i, ⟨hgi_F, hgi_K⟩, hdisj_i⟩ := Filter.nonempty_of_mem
      (Filter.inter_mem (Filter.inter_mem hg_mem (hg_lim hK_nhds))
        (h𝒰 (hK_all K hK_comp (Set.disjoint_left.mpr fun y hyF₀ hyK ↦ hK_sub hyK hyF₀))))
    exact Set.disjoint_left.mp hdisj_i hgi_F hgi_K
  · rintro ⟨ha, hb⟩
    refine ⟨fun K hK hdisj ↦ ?_, fun U hU ⟨x, hxF₀, hxU⟩ ↦ hb x hxF₀ U hU hxU⟩; by_contra hnot
    let S : Set ι := { i : ι | ¬ Disjoint (F i : Set X) K }
    have : (ℱ ⊓ Filter.principal S).NeBot :=
      inf_principal_compl_neBot fun hSc ↦ hnot (Filter.mem_of_superset hSc fun i hi ↦ not_not.mp hi)
    obtain ⟨𝒰, h𝒰⟩ := Ultrafilter.exists_le (ℱ ⊓ Filter.principal S)
    have hS_mem : S ∈ (𝒰 : Filter ι) := (h𝒰.trans inf_le_right) (Filter.mem_principal_self S)
    have hex : ∀ i ∈ S, ∃ x : X, x ∈ K ∧ x ∈ (F i : Set X) := fun i hiS ↦ by
      obtain ⟨x, hxF, hxK⟩ := Set.not_disjoint_iff.mp hiS; exact ⟨x, hxK, hxF⟩
    obtain ⟨i₀, hi₀⟩ := Filter.nonempty_of_mem hS_mem; classical
    let g : ι → X := fun i ↦
      if h : i ∈ S then Classical.choose (hex i h) else Classical.choose (hex i₀ hi₀)
    have hg_K : ∀ᶠ i in 𝒰, g i ∈ K := Filter.mem_of_superset hS_mem fun i hi ↦ by
      change g i ∈ K; dsimp only [g]; rw [dite_eq_left hi]
      exact (Classical.choose_spec (hex i hi)).1
    obtain ⟨x, hxK, hx_lim⟩ := hK.ultrafilter_le_nhds (𝒰.map g)
      (Filter.le_principal_iff.mpr (Filter.mem_map.mpr hg_K))
    exact Set.disjoint_left.mp hdisj (ha 𝒰 (h𝒰.trans inf_le_left) g x
      (Filter.mem_of_superset hS_mem fun i hi ↦ by
        change g i ∈ (F i : Set X); dsimp only [g]; rw [dite_eq_left hi]
        exact (Classical.choose_spec (hex i hi)).2) hx_lim) hxK

/-- Universe-polymorphic ultrafilter limit membership along a Chabauty–Fell convergent family. -/
theorem Tendsto.mem_of_chabautyCloseds_ultrafilter {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] {ι κ : Type*} {ℱ : Filter ι}
    {F : ι → TopologicalSpace.ChabautyCloseds X} {F₀ : TopologicalSpace.ChabautyCloseds X}
    (hF : Tendsto F ℱ (𝓝 F₀)) (𝒰 : Ultrafilter κ) {m : κ → ι}
    (hm : Tendsto m (𝒰 : Filter κ) ℱ) {g : κ → X} {x : X}
    (hg_mem : ∀ᶠ k in 𝒰, g k ∈ (F (m k) : Set X))
    (hg_lim : Tendsto g (𝒰 : Filter κ) (𝓝 x)) : x ∈ (F₀ : Set X) :=
  ((tendsto_chabautyCloseds_iff_ultrafilter (F ∘ m) F₀).mp (hF.comp hm)).1 𝒰 le_rfl g x hg_mem
    hg_lim

end ChabautyConvergence

/-- The subset of `Quiver.Total G` corresponding to a subgroup `H ≤ Aut u` at `u : G`. -/
def subgroupArrowSet {G : Type*} [Category G] (u : G) (H : Subgroup (Aut u)) :
    Set (Quiver.Total G) :=
  { a : Quiver.Total G | ∃ h ∈ H, a = ⟨u, u, h.asIso.hom⟩ }

@[simp]
theorem mem_subgroupArrowSet {G : Type*} [Category G] {u : G} {H : Subgroup (Aut u)}
    {a : Quiver.Total G} :
    a ∈ subgroupArrowSet u H ↔ ∃ h ∈ H, a = ⟨u, u, h.asIso.hom⟩ := Iff.rfl

/-- The space $\Sigma_0(G)$ of closed subgroups of a topological groupoid `G` (`main.tex:1094–1097`,
Williams *Tool Kit* §3.4): pairs `(u, H)` where `u ∈ G^{(0)}` and `H ≤ Aut u` has closed arrow set
in `Quiver.Total G`. -/
structure ClosedSubgroupSpace (G : Type*) [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] where
  /-- Base unit `u ∈ G^{(0)}`. -/
  obj : G
  /-- Subgroup `H ≤ Aut u`. -/
  subgroup : Subgroup (Aut obj)
  /-- Closedness of `{ ⟨u, u, h.asIso.hom⟩ | h ∈ H }` in `Quiver.Total G`. -/
  isClosed' : IsClosed (subgroupArrowSet obj subgroup)

namespace ClosedSubgroupSpace

section Basic

variable {G : Type*} [Category G] [IsGroupoid G]
  [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]

/-- Closed set in `TopologicalSpace.ChabautyCloseds (Quiver.Total G)` underlying
`S : ClosedSubgroupSpace G`. -/
def toChabautyCloseds (S : ClosedSubgroupSpace G) :
    TopologicalSpace.ChabautyCloseds (Quiver.Total G) :=
  ⟨⟨subgroupArrowSet S.obj S.subgroup, S.isClosed'⟩⟩

@[simp]
theorem coe_toChabautyCloseds (S : ClosedSubgroupSpace G) :
    (S.toChabautyCloseds : Set (Quiver.Total G)) = subgroupArrowSet S.obj S.subgroup := rfl

@[simp]
theorem mem_toChabautyCloseds {S : ClosedSubgroupSpace G} {a : Quiver.Total G} :
    a ∈ S.toChabautyCloseds ↔ a ∈ subgroupArrowSet S.obj S.subgroup := Iff.rfl

/-- Canonical embedding
`ClosedSubgroupSpace G → G × TopologicalSpace.ChabautyCloseds (Quiver.Total G)`. -/
def toProd (S : ClosedSubgroupSpace G) :
    G × TopologicalSpace.ChabautyCloseds (Quiver.Total G) :=
  (S.obj, S.toChabautyCloseds)

theorem toProd_def (S : ClosedSubgroupSpace G) : S.toProd = (S.obj, S.toChabautyCloseds) := rfl

@[simp]
theorem toProd_fst (S : ClosedSubgroupSpace G) : S.toProd.1 = S.obj := rfl

@[simp]
theorem toProd_snd (S : ClosedSubgroupSpace G) : S.toProd.2 = S.toChabautyCloseds := rfl

theorem toProd_injective : Function.Injective (toProd (G := G)) := by
  rintro ⟨u₁, H₁, hc₁⟩ ⟨u₂, H₂, hc₂⟩ h
  have hu : u₁ = u₂ := (Prod.mk.inj h).1; subst hu
  have hset := congrArg (fun C : TopologicalSpace.ChabautyCloseds (Quiver.Total G) ↦
    (C : Set (Quiver.Total G))) (Prod.mk.inj h).2
  have hsub : H₁ = H₂ := by
    ext k
    have hmem : (⟨u₁, u₁, k.asIso.hom⟩ : Quiver.Total G) ∈ subgroupArrowSet u₁ H₁ ↔
        (⟨u₁, u₁, k.asIso.hom⟩ : Quiver.Total G) ∈ subgroupArrowSet u₁ H₂ :=
      Set.ext_iff.mp hset ⟨u₁, u₁, k.asIso.hom⟩
    simp only [subgroupArrowSet, Set.mem_ofPred_eq, Quiver.Total.mk.injEq,
      heq_eq_eq, true_and] at hmem
    exact ⟨fun hk ↦ let ⟨_, hk', heq⟩ := hmem.mp ⟨k, hk, rfl⟩; Aut.ext (Iso.ext heq) ▸ hk',
      fun hk ↦ let ⟨_, hk', heq⟩ := hmem.mpr ⟨k, hk, rfl⟩; Aut.ext (Iso.ext heq) ▸ hk'⟩
  subst hsub; rfl

/-- Injectivity of the underlying closed-subset map
`toChabautyCloseds : ClosedSubgroupSpace G → TopologicalSpace.ChabautyCloseds (Quiver.Total G)`
(`1 ∈ S.subgroup` determines the base unit `S.obj`). -/
theorem toChabautyCloseds_injective : Function.Injective (toChabautyCloseds (G := G)) := by
  intro S₁ S₂ h
  have hid₁ : (⟨S₁.obj, S₁.obj, 𝟙 S₁.obj⟩ : Quiver.Total G) ∈
      (S₁.toChabautyCloseds : Set (Quiver.Total G)) :=
    ⟨1, S₁.subgroup.one_mem, by simp⟩
  rw [h] at hid₁
  obtain ⟨k, _, hk⟩ := hid₁
  exact toProd_injective (Prod.ext (Quiver.Total.mk.inj hk).1 h)

theorem ext_of_toChabautyCloseds {S₁ S₂ : ClosedSubgroupSpace G}
    (h : (S₁.toChabautyCloseds : Set (Quiver.Total G)) =
      (S₂.toChabautyCloseds : Set (Quiver.Total G))) :
    S₁ = S₂ :=
  toChabautyCloseds_injective (SetLike.coe_injective h)

end Basic

/-- `ClosedSubgroupSpace G` carries the pure Fell subspace topology induced from
`TopologicalSpace.ChabautyCloseds (Quiver.Total G)` (`main.tex:1095–1097`, Williams *Tool Kit*
§3.4). -/
instance instTopologicalSpace (G : Type*) [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] :
    TopologicalSpace (ClosedSubgroupSpace G) :=
  TopologicalSpace.induced toChabautyCloseds inferInstance

/-- `toChabautyCloseds` is a topological embedding into
`TopologicalSpace.ChabautyCloseds (Quiver.Total G)`. -/
theorem isEmbedding_toChabautyCloseds (G : Type*) [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] :
    IsEmbedding (toChabautyCloseds (G := G)) :=
  ⟨⟨rfl⟩, toChabautyCloseds_injective⟩

/-- Continuity of the base-point projection `p_0 = obj : ClosedSubgroupSpace G → G` under the Fell
subspace topology (`main.tex:1232–1233`, Williams *Tool Kit* §3.4). -/
@[fun_prop]
theorem continuous_obj {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    [TauCeti.IsTopologicalGroupoid G] :
    Continuous (ClosedSubgroupSpace.obj : ClosedSubgroupSpace G → G) := by
  rw [continuous_def]
  intro U hU
  let W : Set (TopologicalSpace.ChabautyCloseds (Quiver.Total G)) :=
    TopologicalSpace.ChabautyCloseds.chabautyHit (Quiver.Total.left ⁻¹' U)
  have hW : IsOpen W :=
    TopologicalSpace.ChabautyCloseds.isOpen_chabautyHit
      (hU.preimage TauCeti.IsTopologicalGroupoid.continuous_source)
  have hpre :
      (ClosedSubgroupSpace.obj : ClosedSubgroupSpace G → G) ⁻¹' U = toChabautyCloseds ⁻¹' W := by
    ext S
    simp only [W, Set.mem_preimage, TopologicalSpace.ChabautyCloseds.mem_chabautyHit]
    refine ⟨fun hS ↦ ⟨⟨S.obj, S.obj, 𝟙 S.obj⟩, ⟨1, S.subgroup.one_mem, by simp⟩, hS⟩, ?_⟩
    rintro ⟨a, ⟨k, _, rfl⟩, haU⟩
    exact haU
  rw [hpre]
  exact isOpen_induced hW

/-- For a topological groupoid `G`, the Fell subspace topology on `ClosedSubgroupSpace G` agrees
with the topology induced by
`toProd : ClosedSubgroupSpace G → G × TopologicalSpace.ChabautyCloseds (Quiver.Total G)`. -/
theorem instTopologicalSpace_eq_induced_toProd (G : Type*) [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    [TauCeti.IsTopologicalGroupoid G] :
    instTopologicalSpace G =
      TopologicalSpace.induced (toProd (G := G)) inferInstance := by
  change instTopologicalSpace G =
    TopologicalSpace.induced toProd
      (TopologicalSpace.induced Prod.fst inferInstance ⊓
        TopologicalSpace.induced Prod.snd inferInstance)
  rw [induced_inf, induced_compose, induced_compose]
  exact (inf_of_le_right (continuous_iff_le_induced.mp continuous_obj)).symm

theorem isEmbedding_toProd (G : Type*) [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    [TauCeti.IsTopologicalGroupoid G] :
    IsEmbedding (toProd (G := G)) :=
  ⟨⟨instTopologicalSpace_eq_induced_toProd G⟩, toProd_injective⟩

theorem t2Space (G : Type*) [Category G] [IsGroupoid G] [TopologicalSpace G]
    [TopologicalSpace (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)] :
    T2Space (ClosedSubgroupSpace G) :=
  (isEmbedding_toChabautyCloseds G).t2Space

end ClosedSubgroupSpace

private lemma isClosed_total_diag_fiber {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    [TauCeti.IsTopologicalGroupoid G] [T2Space G] (u : G) :
    IsClosed { a : Quiver.Total G | a.left = u ∧ a.right = u } :=
  (isClosed_eq TauCeti.IsTopologicalGroupoid.continuous_source continuous_const).inter
    (isClosed_eq TauCeti.IsTopologicalGroupoid.continuous_target continuous_const)

/-- The full isotropy group `G(u)` at `u ∈ G^{(0)}` viewed as an element of
`ClosedSubgroupSpace G`. -/
def isotropyClosedSubgroup {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
    [TopologicalSpace (Quiver.Total G)] [TauCeti.IsTopologicalGroupoid G] [T2Space G] (u : G) :
    ClosedSubgroupSpace G where
  obj := u
  subgroup := ⊤
  isClosed' := by
    have heq : subgroupArrowSet u (⊤ : Subgroup (Aut u)) =
        { a : Quiver.Total G | a.left = u ∧ a.right = u } := by
      ext ⟨u', v', f⟩; simp only [subgroupArrowSet, Subgroup.mem_top, true_and, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, h⟩ ↦ ⟨(Quiver.Total.mk.inj h).1, (Quiver.Total.mk.inj h).2.1⟩,
        fun ⟨hl, hr⟩ ↦ by subst u'; subst v'; exact ⟨Aut.of (asIso f), rfl⟩⟩
    rw [heq]; exact isClosed_total_diag_fiber u

@[simp]
theorem isotropyClosedSubgroup_obj {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
    [TopologicalSpace (Quiver.Total G)] [TauCeti.IsTopologicalGroupoid G] [T2Space G] (u : G) :
    (isotropyClosedSubgroup u).obj = u := rfl

@[simp]
theorem isotropyClosedSubgroup_subgroup {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    [TauCeti.IsTopologicalGroupoid G] [T2Space G] (u : G) :
    (isotropyClosedSubgroup u).subgroup = ⊤ := rfl

/-- The isotropy of `G` is *continuous at `u ∈ G^{(0)}`* (`main.tex:1098–1099`) if
`v ↦ G(v)` is continuous at `u` into `ClosedSubgroupSpace G`. -/
def IsContinuousIsotropyAt (G : Type*) [Category G] [IsGroupoid G] [TopologicalSpace G]
    [TopologicalSpace (Quiver.Total G)] [TauCeti.IsTopologicalGroupoid G] [T2Space G]
    (u : G) : Prop :=
  ContinuousAt (fun v : G ↦ isotropyClosedSubgroup v) u

theorem isContinuousIsotropyAt_iff (G : Type*) [Category G] [IsGroupoid G] [TopologicalSpace G]
    [TopologicalSpace (Quiver.Total G)] [TauCeti.IsTopologicalGroupoid G] [T2Space G] (u : G) :
    IsContinuousIsotropyAt G u ↔ ContinuousAt (fun v : G ↦ isotropyClosedSubgroup v) u :=
  Iff.rfl

/-- **Equation (`\eqref{eq:4a}`, `main.tex:1111–1113`)**: the isotropy arrows of a blow-up
`BlowUp G f` at `x` are `{ (x, γ, x) : γ ∈ G(f(x)) }`. -/
theorem blowUp_isotropy_arrowSet_eq {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    [TauCeti.IsTopologicalGroupoid G] [T2Space G]
    {X : Type*} [TopologicalSpace X] [T2Space X] {f : X → G} (hf_cont : Continuous f)
    (x : BlowUp G f) :
    have := InducedCategory.isTopologicalGroupoid_of_continuous hf_cont
    ((isotropyClosedSubgroup x).toChabautyCloseds : Set (Quiver.Total (BlowUp G f))) =
      { a : Quiver.Total (BlowUp G f) | a.left = x ∧ a.right = x ∧
        (⟨f a.left, f a.right, a.hom.hom⟩ : Quiver.Total G) ∈
          ((isotropyClosedSubgroup (f x)).toChabautyCloseds : Set (Quiver.Total G)) } := by
  have := InducedCategory.isTopologicalGroupoid_of_continuous hf_cont
  ext ⟨x₁, x₂, φ⟩
  simp only [ClosedSubgroupSpace.coe_toChabautyCloseds, isotropyClosedSubgroup_obj,
    subgroupArrowSet, Set.mem_ofPred_eq]
  refine ⟨fun ⟨ψ, _, h⟩ ↦ ?_, fun ⟨hl, hr, h, _, hh⟩ ↦ ?_⟩
  · have hx₁ : x₁ = x := (Quiver.Total.mk.inj h).1; have hx₂ : x₂ = x := (Quiver.Total.mk.inj h).2.1
    subst x₁; subst x₂; obtain rfl := eq_of_heq (Quiver.Total.mk.inj h).2.2
    exact ⟨rfl, rfl, ⟨Aut.of
      { hom := ψ.asIso.hom.hom, inv := ψ.asIso.inv.hom
        hom_inv_id := congrArg (@InducedCategory.Hom.hom _ _ _ f _ _) ψ.asIso.hom_inv_id
        inv_hom_id := congrArg (@InducedCategory.Hom.hom _ _ _ f _ _) ψ.asIso.inv_hom_id },
      trivial, rfl⟩⟩
  · subst x₁; subst x₂
    have hφ : φ = InducedCategory.homMk (F := f) h.asIso.hom :=
      InducedCategory.hom_ext (eq_of_heq (Quiver.Total.mk.inj hh).2.2)
    subst hφ
    exact ⟨Aut.of
      { hom := InducedCategory.homMk (F := f) h.asIso.hom
        inv := InducedCategory.homMk (F := f) h.asIso.inv
        hom_inv_id := InducedCategory.hom_ext h.asIso.hom_inv_id
        inv_hom_id := InducedCategory.hom_ext h.asIso.inv_hom_id }, trivial, rfl⟩

section ClosedSubgroup

/-- Closed-image map on `TopologicalSpace.ChabautyCloseds` induced by a homeomorphism. -/
def chabautyClosedImageMap {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (h : A ≃ₜ B)
    (F : TopologicalSpace.ChabautyCloseds A) : TopologicalSpace.ChabautyCloseds B :=
  ⟨⟨h '' (F : Set A), (h.isClosed_image).mpr F.isClosed⟩⟩

open TopologicalSpace (ChabautyCloseds) in
theorem continuous_chabautyClosedImageMap {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (h : A ≃ₜ B) : Continuous (chabautyClosedImageMap h) := by
  rw [ChabautyCloseds.continuous_iff_isUpperSemicontinuous_and_isLowerSemicontinuous,
    ChabautyCloseds.isUpperSemicontinuous_iff, ChabautyCloseds.isLowerSemicontinuous_iff]
  refine ⟨fun K hK ↦ ?_, fun U hU ↦ ?_⟩
  · have heq : chabautyClosedImageMap h ⁻¹' TopologicalSpace.ChabautyCloseds.chabautyMiss K =
        TopologicalSpace.ChabautyCloseds.chabautyMiss (h.symm '' K) := by
      ext F
      simp only [chabautyClosedImageMap, Set.mem_preimage,
        TopologicalSpace.ChabautyCloseds.mem_chabautyMiss,
        TopologicalSpace.ChabautyCloseds.coe_mk, TopologicalSpace.Closeds.coe_mk, Set.disjoint_left]
      exact ⟨fun g x hxF ⟨y, hyK, hyx⟩ ↦ g ⟨x, hxF, hyx ▸ h.apply_symm_apply y⟩ hyK,
        fun g y ⟨x, hxF, hxy⟩ hyK ↦ g hxF ⟨y, hyK, hxy ▸ h.symm_apply_apply x⟩⟩
    rw [heq]
    exact TopologicalSpace.ChabautyCloseds.isOpen_chabautyMiss (hK.image h.symm.continuous)
  · have heq : chabautyClosedImageMap h ⁻¹' TopologicalSpace.ChabautyCloseds.chabautyHit U =
        TopologicalSpace.ChabautyCloseds.chabautyHit (h ⁻¹' U) := by
      ext F
      simp only [chabautyClosedImageMap, Set.mem_preimage,
        TopologicalSpace.ChabautyCloseds.mem_chabautyHit,
        TopologicalSpace.ChabautyCloseds.coe_mk, TopologicalSpace.Closeds.coe_mk, Set.Nonempty]
      exact ⟨fun ⟨y, ⟨x, hxF, hxy⟩, hyU⟩ ↦ ⟨x, hxF, by change h x ∈ U; rw [hxy]; exact hyU⟩,
        fun ⟨x, hxF, hxU⟩ ↦ ⟨h x, ⟨x, hxF, rfl⟩, hxU⟩⟩
    rw [heq]
    exact TopologicalSpace.ChabautyCloseds.isOpen_chabautyHit (hU.preimage h.continuous)

/-- Homeomorphism
`TopologicalSpace.ChabautyCloseds X ≃ₜ TopologicalSpace.ChabautyCloseds Y` induced by `X ≃ₜ Y`. -/
def chabautyClosedsHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) :
    TopologicalSpace.ChabautyCloseds X ≃ₜ TopologicalSpace.ChabautyCloseds Y where
  toFun := chabautyClosedImageMap e
  invFun := chabautyClosedImageMap e.symm
  left_inv F := SetLike.coe_injective (by
    change e.symm '' (e '' (F : Set X)) = F
    rw [← Set.image_comp]; exact (congrArg (· '' _) (funext e.left_inv)).trans (Set.image_id _))
  right_inv E := SetLike.coe_injective (by
    change e '' (e.symm '' (E : Set Y)) = E
    rw [← Set.image_comp]; exact (congrArg (· '' _) (funext e.right_inv)).trans (Set.image_id _))
  continuous_toFun := continuous_chabautyClosedImageMap e
  continuous_invFun := continuous_chabautyClosedImageMap e.symm

@[simp]
theorem mem_chabautyClosedsHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (F : TopologicalSpace.ChabautyCloseds X) (y : Y) :
    y ∈ chabautyClosedsHomeomorph e F ↔ ∃ x ∈ F, e x = y := Iff.rfl

section TwoGroupoids

variable {G H : Type*} [Category G] [IsGroupoid G] [Category H] [IsGroupoid H]
  [TopologicalSpace G] [TopologicalSpace H]
  [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]

/-- Underlying map `ClosedSubgroupSpace G → ClosedSubgroupSpace H` of a `TopGroupoidIso`. -/
def closedSubgroupHomeomorphToFun (φ : TopGroupoidIso G H) (S : ClosedSubgroupSpace G) :
    ClosedSubgroupSpace H where
  obj := φ.objHomeomorph S.obj
  subgroup := Subgroup.map (φ.autIso S.obj).toMonoidHom S.subgroup
  isClosed' := by
    have himg : subgroupArrowSet (φ.objHomeomorph S.obj)
        (Subgroup.map (φ.autIso S.obj).toMonoidHom S.subgroup) =
        φ.totalHomeomorph '' subgroupArrowSet S.obj S.subgroup := by
      ext b; constructor
      · rintro ⟨_, ⟨g, hgH, rfl⟩, rfl⟩
        exact ⟨⟨S.obj, S.obj, g.asIso.hom⟩, ⟨g, hgH, rfl⟩, totalHomeomorph_aut_mk φ S.obj g⟩
      · rintro ⟨_, ⟨g, hgH, rfl⟩, rfl⟩
        exact ⟨φ.autIso S.obj g, ⟨g, hgH, rfl⟩, totalHomeomorph_aut_mk φ S.obj g⟩
    rw [himg]; exact (φ.totalHomeomorph.isClosed_image).mpr S.isClosed'

theorem closedSubgroupHomeomorphToFun_toChabautyCloseds (φ : TopGroupoidIso G H)
    (S : ClosedSubgroupSpace G) :
    (closedSubgroupHomeomorphToFun φ S).toChabautyCloseds =
      chabautyClosedsHomeomorph φ.totalHomeomorph S.toChabautyCloseds := by
  apply SetLike.coe_injective; ext b
  dsimp only [closedSubgroupHomeomorphToFun, ClosedSubgroupSpace.toChabautyCloseds,
    chabautyClosedsHomeomorph, chabautyClosedImageMap]
  simp only [SetLike.mem_coe, TopologicalSpace.ChabautyCloseds.mem_mk,
    TopologicalSpace.Closeds.mem_mk, subgroupArrowSet, Subgroup.mem_map]
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨⟨S.obj, S.obj, g.asIso.hom⟩, ⟨g, hg, rfl⟩, totalHomeomorph_aut_mk φ S.obj g⟩
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨φ.autIso S.obj g, ⟨g, hg, rfl⟩, totalHomeomorph_aut_mk φ S.obj g⟩

theorem continuous_closedSubgroupHomeomorphToFun (φ : TopGroupoidIso G H) :
    Continuous (closedSubgroupHomeomorphToFun φ) := by
  rw [(ClosedSubgroupSpace.isEmbedding_toChabautyCloseds H).continuous_iff]
  exact ((chabautyClosedsHomeomorph φ.totalHomeomorph).continuous.comp
    (ClosedSubgroupSpace.isEmbedding_toChabautyCloseds G).continuous).congr fun S ↦
    (closedSubgroupHomeomorphToFun_toChabautyCloseds φ S).symm

/-- Homeomorphism `ClosedSubgroupSpace G ≃ₜ ClosedSubgroupSpace H` induced by a topological
groupoid isomorphism `φ : TopGroupoidIso G H`. -/
def TopGroupoidIso.closedSubgroupHomeomorph (φ : TopGroupoidIso G H) :
    ClosedSubgroupSpace G ≃ₜ ClosedSubgroupSpace H where
  toFun := closedSubgroupHomeomorphToFun φ
  invFun := closedSubgroupHomeomorphToFun φ.symm
  left_inv S := ClosedSubgroupSpace.toChabautyCloseds_injective
    ((closedSubgroupHomeomorphToFun_toChabautyCloseds φ.symm _).trans
      ((congrArg _ (closedSubgroupHomeomorphToFun_toChabautyCloseds φ S)).trans
        ((chabautyClosedsHomeomorph φ.totalHomeomorph).left_inv S.toChabautyCloseds)))
  right_inv T := ClosedSubgroupSpace.toChabautyCloseds_injective
    ((closedSubgroupHomeomorphToFun_toChabautyCloseds φ _).trans
      ((congrArg _ (closedSubgroupHomeomorphToFun_toChabautyCloseds φ.symm T)).trans
        ((chabautyClosedsHomeomorph φ.totalHomeomorph).right_inv T.toChabautyCloseds)))
  continuous_toFun := continuous_closedSubgroupHomeomorphToFun φ
  continuous_invFun := continuous_closedSubgroupHomeomorphToFun φ.symm

@[simp]
theorem TopGroupoidIso.closedSubgroupHomeomorph_obj (φ : TopGroupoidIso G H)
    (S : ClosedSubgroupSpace G) :
    (φ.closedSubgroupHomeomorph S).obj = φ.objHomeomorph S.obj := rfl

theorem TopGroupoidIso.closedSubgroupHomeomorph_subgroup (φ : TopGroupoidIso G H)
    (S : ClosedSubgroupSpace G) :
    (φ.closedSubgroupHomeomorph S).subgroup =
      Subgroup.map (φ.autIso S.obj).toMonoidHom S.subgroup := rfl

theorem TopGroupoidIso.closedSubgroupHomeomorph_isotropy [TauCeti.IsTopologicalGroupoid G]
    [TauCeti.IsTopologicalGroupoid H] [T2Space G] [T2Space H]
    (φ : TopGroupoidIso G H) (u : G) :
    φ.closedSubgroupHomeomorph (isotropyClosedSubgroup u) =
      isotropyClosedSubgroup (φ.objHomeomorph u) := by
  apply ClosedSubgroupSpace.ext_of_toChabautyCloseds
  change subgroupArrowSet (φ.objHomeomorph u) (Subgroup.map (φ.autIso u).toMonoidHom ⊤) =
    subgroupArrowSet (φ.objHomeomorph u) ⊤
  rw [Subgroup.map_top_of_surjective _ (φ.autIso u).surjective]

private theorem TopGroupoidIso.isContinuousIsotropyAt_mp [TauCeti.IsTopologicalGroupoid G]
    [TauCeti.IsTopologicalGroupoid H] [T2Space G] [T2Space H]
    (φ : TopGroupoidIso G H) (w : G) (hw : IsContinuousIsotropyAt G w) :
    IsContinuousIsotropyAt H (φ.objHomeomorph w) := by
  have hcomp : (fun v : H ↦ isotropyClosedSubgroup v) ∘ ⇑φ.objHomeomorph =
      ⇑φ.closedSubgroupHomeomorph ∘ (fun u : G ↦ isotropyClosedSubgroup u) :=
    funext fun u ↦ (φ.closedSubgroupHomeomorph_isotropy u).symm
  have h1 : Tendsto ((fun v : H ↦ isotropyClosedSubgroup v) ∘ ⇑φ.objHomeomorph) (𝓝 w)
      (𝓝 (isotropyClosedSubgroup (φ.objHomeomorph w))) := by
    rw [hcomp, ← φ.closedSubgroupHomeomorph_isotropy w]
    exact (φ.closedSubgroupHomeomorph.continuous.tendsto _).comp hw
  have hsymm := φ.objHomeomorph.symm.continuous.tendsto (φ.objHomeomorph w)
  rw [φ.objHomeomorph.symm_apply_apply] at hsymm
  exact (h1.comp hsymm).congr fun v ↦ by
    simp only [Function.comp_apply, φ.objHomeomorph.apply_symm_apply]

/-- Topological groupoid isomorphism preserves continuity of isotropy at `w`. -/
theorem TopGroupoidIso.isContinuousIsotropyAt_iff [TauCeti.IsTopologicalGroupoid G]
    [TauCeti.IsTopologicalGroupoid H] [T2Space G] [T2Space H]
    (φ : TopGroupoidIso G H) (w : G) :
    IsContinuousIsotropyAt G w ↔ IsContinuousIsotropyAt H (φ.objHomeomorph w) := by
  refine ⟨φ.isContinuousIsotropyAt_mp w, fun hφw ↦ ?_⟩
  have h := φ.symm.isContinuousIsotropyAt_mp (φ.objHomeomorph w) hφw
  have hw : φ.symm.objHomeomorph (φ.objHomeomorph w) = w :=
    ((φ.symm.objHomeomorph_apply _).trans (congrArg φ.invFun.obj (φ.objHomeomorph_apply w))).trans
      (Functor.congr_obj φ.left_inv w)
  rwa [hw] at h

end TwoGroupoids

end ClosedSubgroup

/-! ### 3. Abelian Isotropy and the Orbit Equivalence Relation (`main.tex:1023–1030, 1190–1209`) -/

/-- A groupoid `G` has *abelian isotropy* (`main.tex:1026–1028, 1207`) if every isotropy group
`Aut u` is commutative. -/
def HasAbelianIsotropy (G : Type*) [Category G] : Prop :=
  ∀ u : G, Std.Commutative (α := Aut u) (· * ·)

section AbelianIso

variable {G H : Type*} [Category G] [IsGroupoid G] [Category H] [IsGroupoid H]
  [TopologicalSpace G] [TopologicalSpace H]
  [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]

private theorem hasAbelianIsotropy_mp_of_equivalence
    (heq : EquivalentGroupoids G H) (hG : HasAbelianIsotropy G) : HasAbelianIsotropy H := by
  obtain ⟨Z, tZ, ⟨E⟩⟩ := heq
  intro v; obtain ⟨z, rfl⟩ := E.surjective_right_anchor v; let e := isotropyGroupIso E z
  exact ⟨fun b₁ b₂ ↦ e.symm.injective (by rw [map_mul, map_mul, (hG _).comm])⟩

/-- **Remark (`\label{rem-iso-props}`, `main.tex:1023–1030, 1207–1209`)**: if `G` and `H` are
equivalent groupoids, then `G` has abelian isotropy if and only if `H` has abelian isotropy. -/
theorem hasAbelianIsotropy_iff_of_equivalence [TauCeti.IsTopologicalGroupoid G]
    [TauCeti.IsTopologicalGroupoid H]
    (heq : EquivalentGroupoids G H) : HasAbelianIsotropy G ↔ HasAbelianIsotropy H :=
  ⟨hasAbelianIsotropy_mp_of_equivalence heq, hasAbelianIsotropy_mp_of_equivalence heq.symm⟩

omit [IsGroupoid G] [IsGroupoid H] in
private theorem TopGroupoidIso.hasAbelianIsotropy_mp
    (φ : TopGroupoidIso G H) (hG : HasAbelianIsotropy G) : HasAbelianIsotropy H := by
  intro v
  have hv : φ.objHomeomorph (φ.symm.objHomeomorph v) = v :=
    ((φ.objHomeomorph_apply _).trans (congrArg φ.toFun.obj (φ.symm.objHomeomorph_apply v))).trans
      (Functor.congr_obj φ.right_inv v)
  generalize hu' : φ.symm.objHomeomorph v = u' at hv ⊢
  subst hv; let e := φ.autIso u'
  exact ⟨fun b₁ b₂ ↦ e.symm.injective (by rw [map_mul, map_mul, (hG _).comm])⟩

omit [IsGroupoid G] [IsGroupoid H] in
/-- Topological groupoid isomorphism preserves `HasAbelianIsotropy`. -/
theorem TopGroupoidIso.hasAbelianIsotropy_iff
    (φ : TopGroupoidIso G H) : HasAbelianIsotropy G ↔ HasAbelianIsotropy H :=
  ⟨φ.hasAbelianIsotropy_mp, φ.symm.hasAbelianIsotropy_mp⟩

end AbelianIso

/-- Canonical group isomorphism `Aut x ≃* Aut (f x)` in a blow-up `BlowUp G f`. -/
def blowUpAutIso {G : Type*} [Category G] {X : Type*} (f : X → G) (x : BlowUp G f) :
    Aut x ≃* Aut (f x) where
  toFun φ := Aut.of
    { hom := φ.asIso.hom.hom, inv := φ.asIso.inv.hom
      hom_inv_id := congrArg InducedCategory.Hom.hom φ.asIso.hom_inv_id
      inv_hom_id := congrArg InducedCategory.Hom.hom φ.asIso.inv_hom_id }
  invFun h := Aut.of
    { hom := InducedCategory.homMk h.asIso.hom, inv := InducedCategory.homMk h.asIso.inv
      hom_inv_id := InducedCategory.hom_ext h.asIso.hom_inv_id
      inv_hom_id := InducedCategory.hom_ext h.asIso.inv_hom_id }
  left_inv _ := Aut.ext (Iso.ext (InducedCategory.hom_ext rfl))
  right_inv _ := Aut.ext (Iso.ext rfl)
  map_mul' _ _ := Aut.ext (Iso.ext rfl)

@[simp]
theorem blowUpAutIso_hom {G : Type*} [Category G] {X : Type*} (f : X → G) (x : BlowUp G f)
    (φ : Aut x) :
    (blowUpAutIso f x φ).asIso.hom = φ.asIso.hom.hom := rfl

@[simp]
theorem blowUpAutIso_symm_hom {G : Type*} [Category G] {X : Type*} (f : X → G) (x : BlowUp G f)
    (h : Aut (f x)) :
    ((blowUpAutIso f x).symm h).asIso.hom = InducedCategory.homMk h.asIso.hom := rfl

/-- Blow-up preserves `HasAbelianIsotropy`. -/
theorem HasAbelianIsotropy.blowUp {G : Type*} [Category G] {X : Type*} (f : X → G)
    (hab : HasAbelianIsotropy G) : HasAbelianIsotropy (BlowUp G f) := fun x ↦
  ⟨fun a₁ a₂ ↦ (blowUpAutIso f x).injective (by rw [map_mul, map_mul, (hab (f x)).comm])⟩

/-- The orbit equivalence relation `R = π(G) ⊆ G^{(0)} × G^{(0)}`, image of
`a ↦ (a.left, a.right)` (`main.tex:1190–1192`). -/
def OrbitRel (G : Type*) [Quiver G] : Set (G × G) :=
  Set.range (fun a : Quiver.Total G ↦ (a.left, a.right))

@[simp]
theorem mem_orbitRel {G : Type*} [Quiver G] {p : G × G} :
    p ∈ OrbitRel G ↔ ∃ a : Quiver.Total G, (a.left, a.right) = p := Iff.rfl

/-- When `OrbitSpace G` is Hausdorff, `OrbitRel G` is closed in `G × G` (`main.tex:1195–1197`). -/
theorem isClosed_orbitRel_of_t2Space_orbitSpace (G : Type*) [Category G] [IsGroupoid G]
    [TopologicalSpace G] [T2Space (OrbitSpace G)] : IsClosed (OrbitRel G) := by
  have heq : OrbitRel G =
      { p : G × G | Quotient.mk (orbitSetoid G) p.1 = Quotient.mk (orbitSetoid G) p.2 } := by
    ext ⟨u, v⟩; simp only [OrbitRel, Set.mem_range, Set.mem_ofPred_eq, Quotient.eq]
    exact ⟨fun ⟨a, h⟩ ↦ ⟨a, (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩,
      fun ⟨a, hal, har⟩ ↦ ⟨a, Prod.ext hal har⟩⟩
  rw [heq]; exact isClosed_eq (continuous_quotient_mk'.comp continuous_fst)
    (continuous_quotient_mk'.comp continuous_snd)

end Papers.arxiv_2203_15620
