module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel W. van Wyk and Dana P. Williams,
"Properties preserved by groupoid equivalence", arXiv:2203.15620 (v1),
https://arxiv.org/abs/2203.15620. Original paper copyright (c) 2022 Daniel W. van Wyk and
Dana P. Williams, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Topology.CategoryTheory.InducedCategory
public import Papers.arxiv_2203_15620.Actions

/-!
# Blow-Up Groupoids and the Blow-Up Isomorphism Criterion

This module formalizes the blow-up groupoid construction (`\eqref{eq:1a}`), the canonical
equivalence between a groupoid `G` and any blow-up `BlowUp G f` along a continuous open surjection
`f : X → G^{(0)}`, balanced-product composition of groupoid equivalences, and Theorem 1.4
(`\label{thm-main-tool}`, Williams *Tool Kit* Theorem 2.52) of van Wyk and Williams (*Properties
preserved by groupoid equivalence*, `arXiv:2203.15620v1`).

## Main declarations

- `Papers.arxiv_2203_15620.BlowUp`, `Papers.arxiv_2203_15620.BlowUp.isOpenGroupoid`,
  `Papers.arxiv_2203_15620.BlowUp.equivalence`: blow-up groupoid `G[X]` along `f : X → G` and
  its canonical `(BlowUp G f, G)`-equivalence (`\eqref{eq:1a}`).
- `Papers.arxiv_2203_15620.GroupoidEquivalence.BalancedQuotient`,
  `Papers.arxiv_2203_15620.GroupoidEquivalence.trans`: composition of equivalences via the
  balanced quotient `(Z₁ *_s Z₂) / K`.
- `Papers.arxiv_2203_15620.equivalentGroupoids_iff_exists_blowUp_iso`: blow-up isomorphism
  criterion (`\label{thm-main-tool}`).
-/

@[expose] public section

namespace Papers.arxiv_2203_15620

open CategoryTheory Filter Function Set Topology

/-! ### 1. Blow-Up Groupoids and Their Equivalence with the Base Groupoid -/

/-- The blow-up groupoid `G[X]` (`\eqref{eq:1a}`) of a groupoid `G` along a continuous open
surjection `f : X → G^{(0)}`, realized canonically as `CategoryTheory.InducedCategory G f`. -/
abbrev BlowUp (G : Type*) {X : Type*} (f : X → G) : Type _ :=
  InducedCategory G f

namespace BlowUp

section Structure

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)] [IsOpenGroupoid G]
  {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]

/-- `BlowUp G f` is a locally compact Hausdorff topological groupoid with open range and source
maps whenever `f : X → G` is a continuous open surjection from a locally compact Hausdorff space. -/
theorem isOpenGroupoid {f : X → G} (hf_cont : Continuous f) (hf_open : IsOpenMap f) :
    IsOpenGroupoid (BlowUp G f) := by
  have := IsOpenGroupoid.locallyCompactSpace_obj (G := G)
  have := IsOpenGroupoid.t2Space_obj (G := G)
  have := IsOpenGroupoid.locallyCompactSpace_total (G := G)
  have := IsOpenGroupoid.t2Space_total (G := G)
  have := InducedCategory.isTopologicalGroupoid_of_continuous hf_cont
  let P := (Prod.map f f).Pullback (fun b : Quiver.Total G ↦ (b.left, b.right))
  have hP_closed : IsClosed
      { r : (X × X) × Quiver.Total G | (f r.1.1, f r.1.2) = (r.2.left, r.2.right) } :=
    isClosed_eq
      (((hf_cont.comp continuous_fst).prodMk (hf_cont.comp continuous_snd)).comp continuous_fst)
      ((TauCeti.IsTopologicalGroupoid.continuous_source.prodMk
        TauCeti.IsTopologicalGroupoid.continuous_target).comp continuous_snd)
  have : LocallyCompactSpace (Quiver.Total (BlowUp G f)) :=
    (InducedCategory.totalHomeomorph f).locallyCompactSpace_iff.mpr
      hP_closed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  refine IsOpenGroupoid.of_isOpenMap_source ?_
  have hcomp :
      (Quiver.Total.left : Quiver.Total (BlowUp G f) → BlowUp G f) =
      ⇑(InducedCategory.objectHomeomorph f).symm ∘
        (fun q : P ↦ q.1.1.1) ∘ ⇑(InducedCategory.totalHomeomorph f) := by
    funext a
    simp [InducedCategory.totalHomeomorph_apply, InducedCategory.objectHomeomorph_symm_apply]
  rw [hcomp]
  refine (InducedCategory.objectHomeomorph f).symm.isOpenMap.comp
    (IsOpenMap.comp ?_ (InducedCategory.totalHomeomorph f).isOpenMap)
  rw [isOpenMap_iff_nhds_le]; intro q U hU
  obtain ⟨W, hW, hWU⟩ := Filter.mem_comap.mp (nhds_induced Subtype.val q ▸ hU)
  obtain ⟨W₁, hW₁, W₂, hW₂, hW₁₂⟩ := mem_nhds_prod_iff.mp hW
  obtain ⟨U₁, hU₁, U₂, hU₂, U₁₂⟩ := mem_nhds_prod_iff.mp hW₁
  have hq1 : f q.1.1.1 = q.1.2.left := congrArg _root_.Prod.fst q.2
  have hq2 : f q.1.1.2 = q.1.2.right := congrArg _root_.Prod.snd q.2
  let V_G : Set (Quiver.Total G) :=
    W₂ ∩ (Quiver.Total.left ⁻¹' (f '' U₁)) ∩ (Quiver.Total.right ⁻¹' (f '' U₂))
  have hV_G : V_G ∈ 𝓝 q.1.2 := by
    refine Filter.inter_mem (Filter.inter_mem hW₂ ?_) ?_
    · exact TauCeti.IsTopologicalGroupoid.continuous_source.continuousAt.preimage_mem_nhds
        (hq1 ▸ hf_open.image_mem_nhds hU₁)
    · exact TauCeti.IsTopologicalGroupoid.continuous_target.continuousAt.preimage_mem_nhds
        (hq2 ▸ hf_open.image_mem_nhds hU₂)
  refine Filter.mem_of_superset (Filter.inter_mem hU₁
    (hf_cont.continuousAt.preimage_mem_nhds
      (hq1 ▸ (IsOpenGroupoid.isOpenMap_source (G := G)).image_mem_nhds hV_G))) ?_
  rintro x₁ ⟨hx₁U₁, b, ⟨⟨hbW₂, hx₁', hx₁'U₁, _⟩, hx₂, hx₂U₂, hbx₂⟩, hbx₁⟩
  exact hWU (a := ⟨((x₁, hx₂), b), Prod.ext hbx₁.symm hbx₂⟩) (hW₁₂ ⟨U₁₂ ⟨hx₁U₁, hx₂U₂⟩, hbW₂⟩)

/-- The canonical `(BlowUp G f, G)`-equivalence space
`Z_f = { (x, b) ∈ X × Quiver.Total G | f x = b.right }`. -/
abbrev EquivSpace (G : Type*) [Quiver G] {X : Type*} (f : X → G) : Type _ :=
  { p : X × Quiver.Total G // f p.1 = p.2.right }

/-- The canonical left action of `BlowUp G f` on `EquivSpace G f` given by
`(x₁, φ, x₂) · (x₂, b) = (x₁, b · φ)`. -/
noncomputable def leftAction {f : X → G} (hf_cont : Continuous f) :
    LeftGroupoidAction (BlowUp G f) (EquivSpace G f) := by
  have := InducedCategory.isTopologicalGroupoid_of_continuous hf_cont
  let hcompat : ∀ q : LeftActionPair (BlowUp G f)
      (fun z : EquivSpace G f ↦ (InducedCategory.objectHomeomorph f).symm z.1.1),
      q.1.2.1.2.right = f q.1.1.left := fun q ↦
    q.1.2.2.symm.trans (congrArg f (q.2.trans
      (InducedCategory.objectHomeomorph_symm_apply f q.1.2.1.1))).symm
  let actL : LeftActionPair (BlowUp G f)
      (fun z : EquivSpace G f ↦ (InducedCategory.objectHomeomorph f).symm z.1.1) →
      EquivSpace G f := fun q ↦
    ⟨(q.1.1.right, q.1.2.1.2.comp
      ⟨f q.1.1.left, f q.1.1.right, q.1.1.hom.hom⟩ (hcompat q)),
      (Quiver.Total.comp_right q.1.2.1.2 ⟨f q.1.1.left, f q.1.1.right, q.1.1.hom.hom⟩ _).symm⟩
  refine
    { anchor := fun z ↦ (InducedCategory.objectHomeomorph f).symm z.1.1
      continuous_anchor :=
        (InducedCategory.objectHomeomorph f).symm.continuous.comp
          (continuous_fst.comp continuous_subtype_val)
      act := actL
      continuous_act := by
        refine continuous_induced_rng.mpr ((InducedCategory.continuous_target.comp
          (continuous_fst.comp continuous_subtype_val)).prodMk ?_)
        let pairMap : LeftActionPair (BlowUp G f)
            (fun z : EquivSpace G f ↦ (InducedCategory.objectHomeomorph f).symm z.1.1) →
            { r : Quiver.Total G × Quiver.Total G // r.1.right = r.2.left } := fun q ↦
          ⟨(q.1.2.1.2, ⟨f q.1.1.left, f q.1.1.right, q.1.1.hom.hom⟩), hcompat q⟩
        have hpair : Continuous pairMap :=
          ((continuous_snd.comp (continuous_subtype_val.comp
            (continuous_snd.comp continuous_subtype_val))).prodMk
            ((InducedCategory.continuous_mapTotal_inducedFunctor f).comp
              (continuous_fst.comp continuous_subtype_val))).subtype_mk _
        exact TauCeti.IsTopologicalGroupoid.continuous_comp.comp hpair
      anchor_act := fun q ↦ InducedCategory.objectHomeomorph_symm_apply f q.1.1.right
      one_act := ?_
      comp_act := ?_ }
  · intro z
    obtain ⟨⟨x, b⟩, hxb⟩ := z
    apply Subtype.ext; refine Prod.ext (by simp [actL]) ?_
    obtain ⟨u, v, g⟩ := b; dsimp only at hxb; subst hxb
    dsimp only [actL]
    apply Quiver.Total.ext
    · exact Quiver.Total.comp_left _ _ _
    · exact (Quiver.Total.comp_right _ _ _).trans
        (congrArg f (InducedCategory.objectHomeomorph_symm_apply f x))
    · rw [Quiver.Total.comp_def, InducedCategory.id_hom, Category.comp_id]
      have h_eq : ∀ (w : G) (p : f x = w), (g ≫ eqToHom p : u ⟶ w) ≍ g := by
        rintro _ rfl; simp only [eqToHom_refl, Category.comp_id, HEq.rfl]
      exact h_eq _ _
  · intro a b z hab haz
    obtain ⟨⟨x, c⟩, hxc⟩ := z
    obtain ⟨x₁, x₂, φ⟩ := a; obtain ⟨x₂', x₃, ψ⟩ := b
    obtain ⟨u, v, g⟩ := c
    dsimp only at hab haz hxc; subst hab; subst haz; subst hxc
    apply Subtype.ext; refine Prod.ext (by simp [actL]) ?_
    dsimp only [actL]
    apply Quiver.Total.ext
    · exact (Quiver.Total.comp_left _ _ _).trans
        ((Quiver.Total.comp_left _ _ _).trans (Quiver.Total.comp_left _ _ _)).symm
    · exact (Quiver.Total.comp_right _ _ _).trans
        ((congrArg f (Quiver.Total.comp_right (C := BlowUp G f) _ _ _)).trans
          (Quiver.Total.comp_right
            (({ left := u, right := f x, hom := g } : Quiver.Total G).comp
              { left := f ((InducedCategory.objectHomeomorph f).symm x), right := f x₂,
                hom := φ.hom }
              (congrArg f (InducedCategory.objectHomeomorph_symm_apply f x)).symm)
            { left := f x₂, right := f x₃, hom := ψ.hom } _).symm)
    · have h1 :
          ({ left := (InducedCategory.objectHomeomorph f).symm x, right := x₂, hom := φ } :
            Quiver.Total (BlowUp G f)).comp { left := x₂, right := x₃, hom := ψ } rfl =
          ⟨(InducedCategory.objectHomeomorph f).symm x, x₃, φ ≫ ψ⟩ := by
        rw [Quiver.Total.comp_def]; simp only [eqToHom_refl, Category.id_comp]
      have h2 :
          ({ left := u, right := f x, hom := g } : Quiver.Total G).comp
            { left := f ((InducedCategory.objectHomeomorph f).symm x), right := f x₂,
              hom := φ.hom }
            (congrArg f (InducedCategory.objectHomeomorph_symm_apply f x)).symm =
          ⟨u, f x₂,
            g ≫ eqToHom (congrArg f (InducedCategory.objectHomeomorph_symm_apply f x)).symm ≫
              φ.hom⟩ := by
        rw [Quiver.Total.comp_def]
      have hcomp : ∀ (α : Quiver.Total (BlowUp G f)) (p : f x = f α.left)
          (β : Quiver.Total G) (q : β.right = f x₂),
          α = ⟨(InducedCategory.objectHomeomorph f).symm x, x₃, φ ≫ ψ⟩ →
          β = ⟨u, f x₂,
            g ≫ eqToHom (congrArg f (InducedCategory.objectHomeomorph_symm_apply f x)).symm ≫
              φ.hom⟩ →
          (({ left := u, right := f x, hom := g } : Quiver.Total G).comp
            { left := f α.left, right := f α.right, hom := α.hom.hom } p).hom ≍
          (β.comp { left := f x₂, right := f x₃, hom := ψ.hom } q).hom := by
        rintro _ _ _ _ rfl rfl
        rw [Quiver.Total.comp_def, Quiver.Total.comp_def]
        simp only [InducedCategory.comp_hom, eqToHom_refl, Category.id_comp, Category.assoc,
          HEq.rfl]
      exact hcomp _ _ _ _ h1 h2

omit [LocallyCompactSpace X] [T2Space X] in
lemma leftAction_anchor {f : X → G} (hf_cont : Continuous f) (z : EquivSpace G f) :
    (leftAction hf_cont).anchor z = (InducedCategory.objectHomeomorph f).symm z.1.1 := rfl

omit [LocallyCompactSpace X] [T2Space X] in
lemma leftAction_act {f : X → G} (hf_cont : Continuous f)
    (q : LeftActionPair (BlowUp G f) (leftAction hf_cont).anchor)
    (h : q.1.2.1.2.right = f q.1.1.left) :
    ((leftAction hf_cont).act q).1 =
      (q.1.1.right, q.1.2.1.2.comp ⟨f q.1.1.left, f q.1.1.right, q.1.1.hom.hom⟩ h) := rfl

omit [LocallyCompactSpace X] [T2Space X] in
/-- The canonical right action of `G` on `EquivSpace G f` given by `(x, b) · g = (x, b · g)`. -/
noncomputable def rightAction (f : X → G) :
    RightGroupoidAction G (EquivSpace G f) := by
  let actR : RightActionPair G (fun z : EquivSpace G f ↦ z.1.2.left) → EquivSpace G f := fun q ↦
    ⟨(q.1.1.1.1, q.1.2.comp q.1.1.1.2 q.2.symm),
      q.1.1.2.trans (Quiver.Total.comp_right q.1.2 q.1.1.1.2 q.2.symm).symm⟩
  refine
    { anchor := fun z ↦ z.1.2.left
      continuous_anchor :=
        TauCeti.IsTopologicalGroupoid.continuous_source.comp
          (continuous_snd.comp continuous_subtype_val)
      act := actR
      continuous_act := by
        refine continuous_induced_rng.mpr ((continuous_fst.comp (continuous_subtype_val.comp
          (continuous_fst.comp continuous_subtype_val))).prodMk ?_)
        let pairMap : RightActionPair G (fun z : EquivSpace G f ↦ z.1.2.left) →
            { r : Quiver.Total G × Quiver.Total G // r.1.right = r.2.left } := fun q ↦
          ⟨(q.1.2, q.1.1.1.2), q.2.symm⟩
        have hpair : Continuous pairMap :=
          ((continuous_snd.comp continuous_subtype_val).prodMk
            (continuous_snd.comp (continuous_subtype_val.comp
              (continuous_fst.comp continuous_subtype_val)))).subtype_mk _
        exact TauCeti.IsTopologicalGroupoid.continuous_comp.comp hpair
      anchor_act := fun q ↦ Quiver.Total.comp_left q.1.2 q.1.1.1.2 q.2.symm
      act_one := fun z ↦ by
        obtain ⟨⟨x, c⟩, hxc⟩ := z
        apply Subtype.ext; refine Prod.ext rfl ?_
        obtain ⟨u, v, g⟩ := c
        dsimp only [actR]; rw [Quiver.Total.comp_def]
        simp only [eqToHom_refl, Category.id_comp]
      act_comp := ?_ }
  · intro z a b hab hzb
    obtain ⟨⟨x, c⟩, hxc⟩ := z
    obtain ⟨u₁, u₂, g₁⟩ := a; obtain ⟨u₂', u₃, g₂⟩ := b
    obtain ⟨v₁, v₂, g₃⟩ := c
    dsimp only at hab hzb; subst hab hzb
    apply Subtype.ext; refine Prod.ext rfl ?_
    dsimp only [actR]; simp only [Quiver.Total.comp_def, eqToHom_refl, Category.id_comp,
      Category.assoc]

omit [LocallyCompactSpace X] [T2Space X] in
lemma rightAction_anchor (f : X → G) (z : EquivSpace G f) :
    (rightAction f).anchor z = z.1.2.left := rfl

omit [LocallyCompactSpace X] [T2Space X] in
lemma rightAction_act (f : X → G)
    (q : RightActionPair G (rightAction f).anchor) (h : q.1.2.right = q.1.1.1.2.left) :
    ((rightAction f).act q).1 = (q.1.1.1.1, q.1.2.comp q.1.1.1.2 h) := rfl

omit [LocallyCompactSpace X] [T2Space X] in
lemma isOpenMap_fst {f : X → G} (hf_cont : Continuous f) :
    IsOpenMap (fun z : EquivSpace G f ↦ z.1.1) := by
  intro U hU
  rw [isOpen_iff_mem_nhds]; rintro _ ⟨⟨⟨x, c⟩, hxc⟩, hzU, rfl⟩
  obtain ⟨W, hW, hWU⟩ := Filter.mem_comap.mp
    ((nhds_induced (Subtype.val : EquivSpace G f → X × Quiver.Total G) ⟨⟨x, c⟩, hxc⟩) ▸
      hU.mem_nhds hzU)
  obtain ⟨W₁, hW₁, W₂, hW₂, hW₁₂⟩ := mem_nhds_prod_iff.mp hW
  refine Filter.mem_of_superset (Filter.inter_mem hW₁
    (hf_cont.continuousAt.preimage_mem_nhds
      (hxc ▸ (IsOpenGroupoid.isOpenMap_target (G := G)).image_mem_nhds hW₂))) ?_
  rintro x' ⟨hx'W₁, b, hbW₂, hbx'⟩
  refine ⟨⟨(x', b), hbx'.symm⟩, ?_, rfl⟩
  exact hWU (hW₁₂ (Set.mk_mem_prod hx'W₁ hbW₂))

end Structure

section TotalHelpers

private lemma total_comp_mk {G : Type*} [Category G] (u v w : G) (f : u ⟶ v) (g : v ⟶ w) :
    ({ left := u, right := v, hom := f } : Quiver.Total G).comp
      { left := v, right := w, hom := g } rfl = ⟨u, w, f ≫ g⟩ := by
  rw [Quiver.Total.comp_def]; simp only [eqToHom_refl, Category.id_comp]

lemma total_comp_inv_left {G : Type*} [Category G] [IsGroupoid G]
    (a b : Quiver.Total G) (h : a.left = b.left) :
    a.comp ((⟨a.right, a.left, inv a.hom⟩ : Quiver.Total G).comp b h)
      (Quiver.Total.comp_left (⟨a.right, a.left, inv a.hom⟩ : Quiver.Total G) b h).symm = b := by
  obtain ⟨u₁, v₁, g₁⟩ := a; obtain ⟨u₂, v₂, g₂⟩ := b
  dsimp only at h; subst u₂
  have hcomp : ∀ (c : Quiver.Total G) (p : v₁ = c.left), c = ⟨v₁, v₂, inv g₁ ≫ g₂⟩ →
      ({ left := u₁, right := v₁, hom := g₁ } : Quiver.Total G).comp c p = ⟨u₁, v₂, g₂⟩ := by
    rintro _ _ rfl
    rw [total_comp_mk, IsIso.hom_inv_id_assoc]
  exact hcomp _ _ (total_comp_mk _ _ _ _ _)

lemma total_comp_inv_left_assoc {G : Type*} [Category G] [IsGroupoid G]
    (a b : Quiver.Total G) (h : a.right = b.left) :
    (⟨a.right, a.left, inv a.hom⟩ : Quiver.Total G).comp (a.comp b h)
      (Quiver.Total.comp_left a b h).symm = b := by
  obtain ⟨u₁, v₁, g₁⟩ := a; obtain ⟨u₂, v₂, g₂⟩ := b
  dsimp only at h; subst u₂
  have hcomp : ∀ (c : Quiver.Total G) (p : u₁ = c.left), c = ⟨u₁, v₂, g₁ ≫ g₂⟩ →
      (⟨v₁, u₁, inv g₁⟩ : Quiver.Total G).comp c p = ⟨v₁, v₂, g₂⟩ := by
    rintro _ _ rfl
    rw [total_comp_mk, IsIso.inv_hom_id_assoc]
  exact hcomp _ _ (total_comp_mk _ _ _ _ _)

lemma total_comp_inv_right {G : Type*} [Category G] [IsGroupoid G]
    (a b : Quiver.Total G) (h : a.right = b.right) :
    (a.comp ⟨b.right, b.left, inv b.hom⟩ h).comp b
      (Quiver.Total.comp_right _ _ _) = a := by
  obtain ⟨u₁, v₁, g₁⟩ := a; obtain ⟨u₂, v₂, g₂⟩ := b
  dsimp only at h; subst v₂
  have hcomp : ∀ (c : Quiver.Total G) (p : c.right = u₂), c = ⟨u₁, u₂, g₁ ≫ inv g₂⟩ →
      c.comp ⟨u₂, v₁, g₂⟩ p = ⟨u₁, v₁, g₁⟩ := by
    rintro _ _ rfl
    rw [total_comp_mk, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  exact hcomp _ _ (total_comp_mk _ _ _ _ _)

lemma total_comp_inv_right_assoc {G : Type*} [Category G] [IsGroupoid G]
    (a b : Quiver.Total G) (h : a.right = b.left) :
    (a.comp b h).comp ⟨b.right, b.left, inv b.hom⟩
      (Quiver.Total.comp_right a b h) = a := by
  obtain ⟨u₁, v₁, g₁⟩ := a; obtain ⟨u₂, v₂, g₂⟩ := b
  dsimp only at h; subst u₂
  have hcomp : ∀ (c : Quiver.Total G) (p : c.right = v₂), c = ⟨u₁, v₂, g₁ ≫ g₂⟩ →
      c.comp ⟨v₂, v₁, inv g₂⟩ p = ⟨u₁, v₁, g₁⟩ := by
    rintro _ _ rfl
    rw [total_comp_mk, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  exact hcomp _ _ (total_comp_mk _ _ _ _ _)

lemma total_comp_induced_homOfEq {G : Type*} [Category G] {X : Type*} (f : X → G)
    (c b : Quiver.Total G) {x y : X} (hl : b.left = f x) (hr : b.right = f y) (hc : c.right = f x) :
    c.comp ⟨f x, f y, (InducedCategory.homMk (F := f) (X := x) (Y := y)
      (Quiver.homOfEq b.hom hl hr)).hom⟩ hc =
      c.comp b (hc.trans hl.symm) := by
  obtain ⟨u₁, v₁, g₁⟩ := c; obtain ⟨u₂, v₂, g₂⟩ := b
  dsimp only at hl hr hc; subst hl hr hc
  rw [Quiver.Total.comp_def, Quiver.Total.comp_def]
  simp only [InducedCategory.homMk_hom, Quiver.homOfEq_rfl, eqToHom_refl, Category.id_comp]

end TotalHelpers

section Equivalence

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)] [IsOpenGroupoid G]
  {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]

/-- Canonical `(BlowUp G f, G)`-equivalence establishing that every blow-up of `G` along a
continuous open surjection `f : X → G` is equivalent to `G`. -/
noncomputable def equivalence {f : X → G} (hf_cont : Continuous f) (hf_open : IsOpenMap f)
    (hf_surj : Function.Surjective f) :
    GroupoidEquivalence (BlowUp G f) G (EquivSpace G f) := by
  have := IsOpenGroupoid.locallyCompactSpace_obj (G := G)
  have := IsOpenGroupoid.t2Space_obj (G := G)
  have := IsOpenGroupoid.locallyCompactSpace_total (G := G)
  have := IsOpenGroupoid.t2Space_total (G := G)
  have := InducedCategory.isTopologicalGroupoid_of_continuous hf_cont
  have := isOpenGroupoid hf_cont hf_open
  have hZ_closed : IsClosed { p : X × Quiver.Total G | f p.1 = p.2.right } :=
    isClosed_eq (hf_cont.comp continuous_fst)
      (TauCeti.IsTopologicalGroupoid.continuous_target.comp continuous_snd)
  let L : LeftGroupoidAction (BlowUp G f) (EquivSpace G f) := leftAction hf_cont
  let R : RightGroupoidAction G (EquivSpace G f) := rightAction f
  have hfst_open := isOpenMap_fst hf_cont
  refine
    { left := L
      right := R
      locallyCompactSpace := hZ_closed.isClosedEmbedding_subtypeVal.locallyCompactSpace
      t2Space := inferInstance
      left_free := fun a z haz hact ↦ by
        rw [LeftGroupoidAction.smul_def] at hact
        obtain ⟨⟨x, c⟩, hxc⟩ := z; obtain ⟨x₁, x₂, φ⟩ := a
        simp only [L, leftAction_anchor] at haz; subst x₁
        have hy : (InducedCategory.objectHomeomorph f).symm x = x :=
          InducedCategory.objectHomeomorph_symm_apply f x
        have hact' := congrArg Subtype.val hact
        dsimp only [L] at hact'
        rw [leftAction_act _ _ (hxc.symm.trans (congrArg f hy).symm)] at hact'
        have hx12 : x₂ = x := (Prod.mk.inj hact').1
        have hcomp := (Prod.mk.inj hact').2
        subst x₂
        obtain ⟨u, v, g⟩ := c; dsimp only at hxc; subst v
        rw [Quiver.Total.comp_def, Quiver.Total.mk.injEq] at hcomp
        have hhom : g ≫ eqToHom (congrArg f hy.symm) ≫ φ.hom = g := eq_of_heq hcomp.2.2
        have hφ : eqToHom (congrArg f hy.symm) ≫ φ.hom = 𝟙 (f x) := by
          calc eqToHom (congrArg f hy.symm) ≫ φ.hom =
                inv g ≫ (g ≫ eqToHom (congrArg f hy.symm) ≫ φ.hom) := by
                rw [IsIso.inv_hom_id_assoc]
            _ = inv g ≫ g := by rw [hhom]
            _ = 𝟙 (f x) := IsIso.inv_hom_id g
        have hφ' : φ.hom = eqToHom (congrArg f hy) := by
          calc φ.hom = eqToHom (congrArg f hy) ≫
                (eqToHom (congrArg f hy.symm) ≫ φ.hom) := by
                rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
            _ = eqToHom (congrArg f hy) ≫ 𝟙 (f x) := by rw [hφ]
            _ = eqToHom (congrArg f hy) := Category.comp_id _
        have hφ_eq : φ = eqToHom hy :=
          InducedCategory.hom_ext (hφ'.trans (InducedCategory.eqToHom_hom hy).symm)
        apply Quiver.Total.ext
        · rfl
        · exact hy.symm
        · rw [hφ_eq]; dsimp only [L, leftAction_anchor]
          exact eqToHom_heq_id_dom (C := BlowUp G f) _ _ hy
      left_proper := by
        rw [LeftGroupoidAction.isProper_iff, isProperMap_iff_ultrafilter]
        refine ⟨?_, fun 𝒰 ⟨z₁, z₂⟩ hlim ↦ ?_⟩
        · exact L.continuous_act.prodMk (continuous_snd.comp continuous_subtype_val)
        · have h1 : Tendsto (fun q : LeftActionPair (BlowUp G f) L.anchor ↦
              q.1.1.right) (𝒰 : Filter _) (𝓝 z₁.1.1) :=
            (continuous_fst.comp continuous_subtype_val).tendsto z₁ |>.comp
              (continuous_fst.tendsto _ |>.comp hlim)
          have h2 : Tendsto (fun q : LeftActionPair (BlowUp G f) L.anchor ↦
              q.1.2) (𝒰 : Filter _) (𝓝 z₂) :=
            continuous_snd.tendsto _ |>.comp hlim
          have hc₁ : Tendsto (fun q : LeftActionPair (BlowUp G f) L.anchor ↦
              (L.act q).1.2) (𝒰 : Filter _) (𝓝 z₁.1.2) :=
            (continuous_snd.comp continuous_subtype_val).tendsto z₁ |>.comp
              (continuous_fst.tendsto _ |>.comp hlim)
          have hc₂ : Tendsto (fun q : LeftActionPair (BlowUp G f) L.anchor ↦
              q.1.2.1.2) (𝒰 : Filter _) (𝓝 z₂.1.2) :=
            (continuous_snd.comp continuous_subtype_val).tendsto z₂ |>.comp h2
          have hleft_eq : z₂.1.2.left = z₁.1.2.left := by
            apply tendsto_nhds_unique
              (TauCeti.IsTopologicalGroupoid.continuous_source.tendsto _ |>.comp hc₂)
            refine (TauCeti.IsTopologicalGroupoid.continuous_source.tendsto _ |>.comp hc₁).congr' ?_
            refine Filter.Eventually.of_forall fun q ↦ ?_
            dsimp only [Function.comp_apply, L]
            rw [leftAction_act]
            · exact Quiver.Total.comp_left _ _ _
            · exact q.1.2.2.symm.trans (congrArg f (q.2.trans
                (InducedCategory.objectHomeomorph_symm_apply f q.1.2.1.1))).symm
          let b₀ : Quiver.Total G :=
            (⟨z₂.1.2.right, z₂.1.2.left, inv z₂.1.2.hom⟩ : Quiver.Total G).comp z₁.1.2 hleft_eq
          have hb₀_l : b₀.left = f z₂.1.1 :=
            (Quiver.Total.comp_left _ _ _).trans z₂.2.symm
          have hb₀_r : b₀.right = f z₁.1.1 :=
            (Quiver.Total.comp_right _ _ _).trans z₁.2.symm
          let a₀ : Quiver.Total (BlowUp G f) :=
            ⟨z₂.1.1, z₁.1.1, InducedCategory.homMk (F := f) (X := z₂.1.1) (Y := z₁.1.1)
              (Quiver.homOfEq b₀.hom hb₀_l hb₀_r)⟩
          let q₀ : LeftActionPair (BlowUp G f) L.anchor :=
            ⟨(a₀, z₂), (InducedCategory.objectHomeomorph_symm_apply f z₂.1.1).symm⟩
          refine ⟨q₀, ?_, ?_⟩
          · refine Prod.ext (Subtype.ext (Prod.ext rfl ?_)) rfl
            dsimp only [L]; rw [leftAction_act _ _ z₂.2.symm]
            dsimp only [q₀, a₀]
            rw [total_comp_induced_homOfEq f z₂.1.2 b₀ hb₀_l hb₀_r z₂.2.symm]
            exact total_comp_inv_left z₂.1.2 z₁.1.2 hleft_eq
          · change Tendsto (fun q ↦ q) (𝒰 : Filter _) (𝓝 q₀)
            rw [tendsto_subtype_rng]
            refine Filter.Tendsto.prodMk_nhds ?_ h2
            let p₀ : (Prod.map f f).Pullback (fun b : Quiver.Total G ↦ (b.left, b.right)) :=
              ⟨((z₂.1.1, z₁.1.1), b₀), Prod.ext hb₀_l.symm hb₀_r.symm⟩
            have ha₀_eq : a₀ = (InducedCategory.totalHomeomorph f).symm p₀ := by
              apply (InducedCategory.totalHomeomorph f).injective
              rw [Homeomorph.apply_symm_apply]
              apply Subtype.ext
              rw [InducedCategory.totalHomeomorph_apply]
              dsimp only [a₀, p₀]
              refine Prod.ext rfl ?_
              dsimp only
              exact Quiver.Total.ext hb₀_l.symm hb₀_r.symm (Quiver.homOfEq_heq _ _ _)
            have hinv_c₂ :=
              TauCeti.IsTopologicalGroupoid.continuous_inverse.tendsto z₂.1.2 |>.comp hc₂
            let pairFn : LeftActionPair (BlowUp G f) L.anchor →
                { r : Quiver.Total G × Quiver.Total G // r.1.right = r.2.left } := fun q ↦
              ⟨(⟨q.1.2.1.2.right, q.1.2.1.2.left, inv q.1.2.1.2.hom⟩, (L.act q).1.2), by
                dsimp only [L]; rw [leftAction_act]
                · exact (Quiver.Total.comp_left _ _ _).symm
                · exact q.1.2.2.symm.trans (congrArg f (q.2.trans
                    (InducedCategory.objectHomeomorph_symm_apply f q.1.2.1.1))).symm⟩
            have hb₀_tendsto :
                Tendsto (fun q : LeftActionPair (BlowUp G f) L.anchor ↦
                  (InducedCategory.totalHomeomorph f q.1.1).1.2) (𝒰 : Filter _) (𝓝 b₀) := by
              refine (TauCeti.IsTopologicalGroupoid.continuous_comp.tendsto
                ⟨(⟨z₂.1.2.right, z₂.1.2.left, inv z₂.1.2.hom⟩, z₁.1.2), hleft_eq⟩).comp
                ((tendsto_subtype_rng (f := pairFn)).mpr (hinv_c₂.prodMk_nhds hc₁)) |>.congr' ?_
              refine Filter.Eventually.of_forall fun q ↦ ?_
              have hq_compat : q.1.2.1.2.right = f q.1.1.left :=
                q.1.2.2.symm.trans (congrArg f (q.2.trans
                  (InducedCategory.objectHomeomorph_symm_apply f q.1.2.1.1))).symm
              have hact_snd :
                  (L.act q).1.2 =
                    q.1.2.1.2.comp ⟨f q.1.1.left, f q.1.1.right, q.1.1.hom.hom⟩ hq_compat :=
                congrArg Prod.snd (leftAction_act hf_cont q hq_compat)
              dsimp only [Function.comp_apply, pairFn]
              rw [InducedCategory.totalHomeomorph_apply]
              have hcomp_eq :
                  (⟨q.1.2.1.2.right, q.1.2.1.2.left, inv q.1.2.1.2.hom⟩ : Quiver.Total G).comp
                    (L.act q).1.2 (Quiver.Total.comp_left _ _ _).symm =
                  (⟨q.1.2.1.2.right, q.1.2.1.2.left, inv q.1.2.1.2.hom⟩ : Quiver.Total G).comp
                    (q.1.2.1.2.comp ⟨f q.1.1.left, f q.1.1.right, q.1.1.hom.hom⟩ hq_compat)
                    (Quiver.Total.comp_left _ _ _).symm := by
                congr 1
              rw [hcomp_eq]
              exact total_comp_inv_left_assoc q.1.2.1.2
                { left := f q.1.1.left, right := f q.1.1.right, hom := q.1.1.hom.hom } hq_compat
            have hleft_x :
                Tendsto (fun q : LeftActionPair (BlowUp G f) L.anchor ↦ q.1.1.left)
                  (𝒰 : Filter _) (𝓝 z₂.1.1) := by
              have h_anc :=
                (InducedCategory.objectHomeomorph f).symm.continuous.tendsto z₂.1.1 |>.comp
                  ((continuous_fst.comp continuous_subtype_val).tendsto z₂ |>.comp h2)
              rw [InducedCategory.objectHomeomorph_symm_apply] at h_anc
              exact h_anc.congr' (Filter.Eventually.of_forall fun q ↦ q.2.symm)
            have hp₀_tendsto :
                Tendsto (fun q : LeftActionPair (BlowUp G f) L.anchor ↦
                  InducedCategory.totalHomeomorph f q.1.1) (𝒰 : Filter _) (𝓝 p₀) := by
              rw [tendsto_subtype_rng]
              exact ((hleft_x.prodMk_nhds h1).prodMk_nhds hb₀_tendsto).congr'
                (Filter.Eventually.of_forall fun q ↦ by
                  dsimp only [Function.comp_apply]
                  rw [InducedCategory.totalHomeomorph_apply])
            rw [ha₀_eq]
            refine (((InducedCategory.totalHomeomorph f).continuous_symm.tendsto p₀).comp
              hp₀_tendsto).congr' ?_
            exact Filter.Eventually.of_forall fun q ↦
              (InducedCategory.totalHomeomorph f).symm_apply_apply q.1.1
      right_free := fun z b hzb hact ↦ by
        rw [RightGroupoidAction.smul_def] at hact
        obtain ⟨⟨x, c⟩, hxc⟩ := z; obtain ⟨u₁, u₂, g⟩ := b
        simp only [R, rightAction_anchor] at hzb; subst u₂
        have hact' := congrArg Subtype.val hact
        dsimp only [R] at hact'
        rw [rightAction_act _ _ rfl] at hact'
        have hc_eq := (Prod.mk.inj hact').2
        obtain ⟨v₁, v₂, g'⟩ := c
        rw [Quiver.Total.comp_def] at hc_eq
        simp only [eqToHom_refl, Category.id_comp, Quiver.Total.mk.injEq] at hc_eq
        have hu12 : u₁ = v₁ := hc_eq.1
        subst u₁
        simp only [heq_eq_eq, true_and] at hc_eq
        have hg : g = 𝟙 v₁ := by
          calc g = (g ≫ g') ≫ inv g' := by rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
            _ = g' ≫ inv g' := by rw [hc_eq]
            _ = 𝟙 v₁ := IsIso.hom_inv_id g'
        subst hg; rfl
      right_proper := by
        rw [RightGroupoidAction.isProper_iff, isProperMap_iff_ultrafilter]
        refine ⟨?_, fun 𝒰 ⟨z₁, z₂⟩ hlim ↦ ?_⟩
        · exact (continuous_fst.comp continuous_subtype_val).prodMk R.continuous_act
        · have h1 : Tendsto (fun q : RightActionPair G R.anchor ↦
              q.1.1) (𝒰 : Filter _) (𝓝 z₁) :=
            continuous_fst.tendsto _ |>.comp hlim
          have h2 : Tendsto (fun q : RightActionPair G R.anchor ↦
              R.act q) (𝒰 : Filter _) (𝓝 z₂) :=
            continuous_snd.tendsto _ |>.comp hlim
          have hc₁ : Tendsto (fun q : RightActionPair G R.anchor ↦
              q.1.1.1.2) (𝒰 : Filter _) (𝓝 z₁.1.2) :=
            (continuous_snd.comp continuous_subtype_val).tendsto z₁ |>.comp h1
          have hc₂ : Tendsto (fun q : RightActionPair G R.anchor ↦
              (R.act q).1.2) (𝒰 : Filter _) (𝓝 z₂.1.2) :=
            (continuous_snd.comp continuous_subtype_val).tendsto z₂ |>.comp h2
          have hx_eq : z₁.1.1 = z₂.1.1 := tendsto_nhds_unique
            ((continuous_fst.comp continuous_subtype_val).tendsto z₁ |>.comp h1)
            (((continuous_fst.comp continuous_subtype_val).tendsto z₂).comp
              (f := fun q : RightActionPair G R.anchor ↦ R.act q) h2)
          have hright_eq : z₂.1.2.right = z₁.1.2.right := by
            apply tendsto_nhds_unique
              (TauCeti.IsTopologicalGroupoid.continuous_target.tendsto _ |>.comp hc₂)
            refine (TauCeti.IsTopologicalGroupoid.continuous_target.tendsto _ |>.comp hc₁).congr' ?_
            refine Filter.Eventually.of_forall fun q ↦ ?_
            dsimp only [Function.comp_apply, R]
            rw [rightAction_act _ _ q.2.symm]
            exact (Quiver.Total.comp_right _ _ _).symm
          let b₀ : Quiver.Total G :=
            z₂.1.2.comp ⟨z₁.1.2.right, z₁.1.2.left, inv z₁.1.2.hom⟩ hright_eq
          have hb₀_r : R.anchor z₁ = b₀.right :=
            (Quiver.Total.comp_right z₂.1.2 ⟨z₁.1.2.right, z₁.1.2.left, inv z₁.1.2.hom⟩
              hright_eq).symm
          let q₀ : RightActionPair G R.anchor := ⟨(z₁, b₀), hb₀_r⟩
          refine ⟨q₀, ?_, ?_⟩
          · refine Prod.ext rfl (Subtype.ext (Prod.ext hx_eq ?_))
            dsimp only [R]; rw [rightAction_act _ _ hb₀_r.symm]
            exact total_comp_inv_right z₂.1.2 z₁.1.2 hright_eq
          · change Tendsto (fun q ↦ q) (𝒰 : Filter _) (𝓝 q₀)
            rw [tendsto_subtype_rng]
            refine h1.prodMk_nhds ?_
            have hinv_c₁ :=
              TauCeti.IsTopologicalGroupoid.continuous_inverse.tendsto z₁.1.2 |>.comp hc₁
            let pairFn : RightActionPair G R.anchor →
                { r : Quiver.Total G × Quiver.Total G // r.1.right = r.2.left } := fun q ↦
              ⟨((R.act q).1.2, ⟨q.1.1.1.2.right, q.1.1.1.2.left, inv q.1.1.1.2.hom⟩), by
                dsimp only [R]; rw [rightAction_act _ _ q.2.symm]
                exact Quiver.Total.comp_right _ _ _⟩
            refine (TauCeti.IsTopologicalGroupoid.continuous_comp.tendsto
              ⟨(z₂.1.2, ⟨z₁.1.2.right, z₁.1.2.left, inv z₁.1.2.hom⟩), hright_eq⟩).comp
              ((tendsto_subtype_rng (f := pairFn)).mpr (hc₂.prodMk_nhds hinv_c₁)) |>.congr' ?_
            refine Filter.Eventually.of_forall fun q ↦ ?_
            have hact_snd : (R.act q).1.2 = q.1.2.comp q.1.1.1.2 q.2.symm :=
              congrArg Prod.snd (rightAction_act f q q.2.symm)
            let invc : Quiver.Total G :=
              ⟨q.1.1.1.2.right, q.1.1.1.2.left, inv q.1.1.1.2.hom⟩
            have hpair_eq :
                (⟨((R.act q).1.2, invc), (pairFn q).2⟩ :
                  { r : Quiver.Total G × Quiver.Total G // r.1.right = r.2.left }) =
                ⟨(q.1.2.comp q.1.1.1.2 q.2.symm, invc), Quiver.Total.comp_right _ _ _⟩ :=
              Subtype.ext (Prod.ext hact_snd rfl)
            dsimp only [Function.comp_apply, pairFn]
            exact (congrArg
              (fun r : { r : Quiver.Total G × Quiver.Total G // r.1.right = r.2.left } ↦
                r.1.1.comp r.1.2 r.2) hpair_eq).trans
              (total_comp_inv_right_assoc q.1.2 q.1.1.1.2 q.2.symm)
      left_anchor_right_smul := fun _ _ _ ↦ rfl
      right_anchor_left_smul := fun _ _ _ ↦ Quiver.Total.comp_left _ _ _
      smul_comm := fun a z b haz hzb ↦ by
        obtain ⟨x₁, x₂, φ⟩ := a; obtain ⟨u₁, u₂, g⟩ := b
        obtain ⟨⟨x, v₁, v₂, g'⟩, hxc⟩ := z
        let a₀ : Quiver.Total (BlowUp G f) := ⟨x₁, x₂, φ⟩
        let b₀ : Quiver.Total G := ⟨u₁, u₂, g⟩
        let c₀ : Quiver.Total G := ⟨v₁, v₂, g'⟩
        let z₀ : EquivSpace G f := ⟨(x, c₀), hxc⟩
        apply Subtype.ext; refine Prod.ext rfl ?_
        have hcompatL : v₂ = f x₁ :=
          hxc.symm.trans (congrArg f (haz.trans
            (InducedCategory.objectHomeomorph_symm_apply f x))).symm
        let d : Quiver.Total G := ⟨f x₁, f x₂, φ.hom⟩
        have h1 : (R.smul (L.smul a₀ z₀ haz) b₀ ((Quiver.Total.comp_left _ _ _).trans hzb)).1.2 =
            b₀.comp (c₀.comp d hcompatL)
              (hzb.symm.trans (Quiver.Total.comp_left c₀ d hcompatL).symm) :=
          congrArg Prod.snd (rightAction_act f
            ⟨(L.smul a₀ z₀ haz, b₀), (Quiver.Total.comp_left _ _ _).trans hzb⟩
            ((Quiver.Total.comp_left _ _ _).trans hzb).symm)
        have h2 : (L.smul a₀ (R.smul z₀ b₀ hzb) (haz.trans rfl)).1.2 =
            (b₀.comp c₀ hzb.symm).comp d
              ((Quiver.Total.comp_right b₀ c₀ hzb.symm).trans hcompatL) :=
          congrArg Prod.snd (leftAction_act hf_cont
            ⟨(a₀, R.smul z₀ b₀ hzb), haz.trans rfl⟩
            ((Quiver.Total.comp_right b₀ c₀ hzb.symm).trans hcompatL))
        rw [h1, h2]
        dsimp only [b₀, c₀, d, R, rightAction_anchor] at hzb ⊢
        clear h1 h2; subst u₂; subst hcompatL
        have hassoc : ∀ (p q : Quiver.Total G) (hp : v₁ = p.left) (hq : q.right = f x₁),
            p = ⟨v₁, f x₂, g' ≫ φ.hom⟩ → q = ⟨u₁, f x₁, g ≫ g'⟩ →
            ({ left := u₁, right := v₁, hom := g } : Quiver.Total G).comp p hp =
              q.comp ⟨f x₁, f x₂, φ.hom⟩ hq := by
          rintro _ _ _ _ rfl rfl
          rw [total_comp_mk, total_comp_mk, Category.assoc]
        exact hassoc _ _ _ _ (total_comp_mk _ _ _ _ _) (total_comp_mk _ _ _ _ _)
      isOpenMap_left_anchor :=
        (InducedCategory.objectHomeomorph f).symm.isOpenMap.comp hfst_open
      bijective_left_quotient := by
        refine ⟨fun q₁ q₂ h ↦ ?_, fun x ↦ ?_⟩
        · induction q₁ using Quotient.inductionOn with | h z₁ =>
          induction q₂ using Quotient.inductionOn with | h z₂ =>
          apply Quotient.sound
          obtain ⟨⟨x₁, c₁⟩, hxc₁⟩ := z₁; obtain ⟨⟨x₂, c₂⟩, hxc₂⟩ := z₂
          have hx : x₁ = x₂ := (InducedCategory.objectHomeomorph f).symm.injective h
          subst x₂
          have hr : c₂.right = c₁.right := hxc₂.symm.trans hxc₁
          let b₀ : Quiver.Total G := c₂.comp ⟨c₁.right, c₁.left, inv c₁.hom⟩ hr
          have hb₀_r : R.anchor ⟨(x₁, c₁), hxc₁⟩ = b₀.right :=
            (Quiver.Total.comp_right c₂ ⟨c₁.right, c₁.left, inv c₁.hom⟩ hr).symm
          refine ⟨b₀, hb₀_r, ?_⟩
          apply Subtype.ext; refine Prod.ext rfl ?_
          dsimp only [R]
          rw [RightGroupoidAction.smul_def, rightAction_act _ _ hb₀_r.symm]
          exact total_comp_inv_right c₂ c₁ hr
        · let y : X := InducedCategory.objectHomeomorph f x
          refine ⟨Quotient.mk _ ⟨(y, ⟨f y, f y, 𝟙 (f y)⟩), rfl⟩, ?_⟩
          exact (InducedCategory.objectHomeomorph f).symm_apply_apply x
      isOpenMap_right_anchor := by
        intro U hU
        rw [isOpen_iff_mem_nhds]; rintro _ ⟨⟨⟨x, c⟩, hxc⟩, hzU, rfl⟩
        obtain ⟨W, hW, hWU⟩ := Filter.mem_comap.mp
          ((nhds_induced (Subtype.val : EquivSpace G f → X × Quiver.Total G) ⟨⟨x, c⟩, hxc⟩) ▸
            hU.mem_nhds hzU)
        obtain ⟨W₁, hW₁, W₂, hW₂, hW₁₂⟩ := mem_nhds_prod_iff.mp hW
        refine Filter.mem_of_superset
          ((IsOpenGroupoid.isOpenMap_source (G := G)).image_mem_nhds
            (Filter.inter_mem hW₂
              (TauCeti.IsTopologicalGroupoid.continuous_target.continuousAt.preimage_mem_nhds
                (hxc.symm ▸ hf_open.image_mem_nhds hW₁)))) ?_
        rintro _ ⟨b, ⟨hbW₂, x', hx'W₁, hx'b⟩, rfl⟩
        refine ⟨⟨(x', b), hx'b⟩, ?_, rfl⟩
        exact hWU (hW₁₂ (Set.mk_mem_prod hx'W₁ hbW₂))
      bijective_right_quotient := by
        refine ⟨fun q₁ q₂ h ↦ ?_, fun u ↦ ?_⟩
        · induction q₁ using Quotient.inductionOn with | h z₁ =>
          induction q₂ using Quotient.inductionOn with | h z₂ =>
          apply Quotient.sound
          obtain ⟨⟨x₁, c₁⟩, hxc₁⟩ := z₁; obtain ⟨⟨x₂, c₂⟩, hxc₂⟩ := z₂
          have hl : c₁.left = c₂.left := h
          let b₀ : Quiver.Total G :=
            (⟨c₂.right, c₂.left, inv c₂.hom⟩ : Quiver.Total G).comp c₁ hl.symm
          have hb₀_l : b₀.left = f x₂ := (Quiver.Total.comp_left _ _ _).trans hxc₂.symm
          have hb₀_r : b₀.right = f x₁ := (Quiver.Total.comp_right _ _ _).trans hxc₁.symm
          let a₀ : Quiver.Total (BlowUp G f) :=
            ⟨x₂, x₁, InducedCategory.homMk (F := f) (X := x₂) (Y := x₁)
              (Quiver.homOfEq b₀.hom hb₀_l hb₀_r)⟩
          have ha₀_l : a₀.left = L.anchor ⟨(x₂, c₂), hxc₂⟩ :=
            (InducedCategory.objectHomeomorph_symm_apply f x₂).symm
          have hcompat₀ : c₂.right = f a₀.left :=
            hxc₂.symm.trans (congrArg f (ha₀_l.trans
              (InducedCategory.objectHomeomorph_symm_apply f x₂))).symm
          refine ⟨a₀, ha₀_l, ?_⟩
          apply Subtype.ext; refine Prod.ext rfl ?_
          dsimp only [L]
          rw [LeftGroupoidAction.smul_def, leftAction_act _ _ hcompat₀]
          dsimp only [a₀]
          rw [total_comp_induced_homOfEq f c₂ b₀ hb₀_l hb₀_r hcompat₀]
          exact total_comp_inv_left c₂ c₁ hl.symm
        · obtain ⟨x, hx⟩ := hf_surj u
          exact ⟨Quotient.mk _ ⟨(x, ⟨u, u, 𝟙 u⟩), hx⟩, rfl⟩ }

end Equivalence

end BlowUp


end Papers.arxiv_2203_15620
