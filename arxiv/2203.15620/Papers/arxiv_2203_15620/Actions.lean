module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel W. van Wyk and Dana P. Williams,
"Properties preserved by groupoid equivalence", arXiv:2203.15620 (v1),
https://arxiv.org/abs/2203.15620. Original paper copyright (c) 2022 Daniel W. van Wyk and
Dana P. Williams, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Topology.CategoryTheory.Basic
public import Mathlib.Topology.Maps.OpenQuotient

/-!
# Topological Groupoid Actions, Equivalence, and Open-Map Inheritance

This module formalizes the standing assumptions (`\label{sec:assumptions}`) and the first part of
Section 1 (`\label{sec:preliminaries}`) of van Wyk and Williams (*Properties preserved by
groupoid equivalence*, `arXiv:2203.15620v1`):

1. **Standing groupoid hypotheses and topological isomorphisms**:
   `Papers.arxiv_2203_15620.IsOpenGroupoid` packages `TauCeti.IsTopologicalGroupoid` together
   with locally compact Hausdorff object and total-arrow spaces and open source and range maps;
   `Papers.arxiv_2203_15620.TopGroupoidIso` formalizes topological groupoid isomorphisms.
2. **Continuous, free, and proper groupoid actions**:
   `Papers.arxiv_2203_15620.LeftGroupoidAction` and
   `Papers.arxiv_2203_15620.RightGroupoidAction` formalize left and right topological groupoid
   actions along continuous moment maps, freeness, properness, and continuity of the translation
   map on orbit pairs.
3. **Groupoid equivalence, symmetry, composition, and open-map inheritance**:
   `Papers.arxiv_2203_15620.GroupoidEquivalence` (`\label{def-equivalence}`) and
   `Papers.arxiv_2203_15620.EquivalentGroupoids`, including symmetry, pullback along topological
   groupoid isomorphisms, balanced-product composition of equivalences, and the Section 1 lemma
   (`Papers.arxiv_2203_15620.isOpenMap_source_of_equivalence`) transferring openness of range
   and source maps across equivalences.

## Main declarations

- `Papers.arxiv_2203_15620.IsOpenGroupoid`, `Papers.arxiv_2203_15620.TopGroupoidIso`:
  locally compact Hausdorff groupoids with open range and source maps, and topological groupoid
  isomorphisms.
- `Papers.arxiv_2203_15620.LeftGroupoidAction`, `Papers.arxiv_2203_15620.RightGroupoidAction`:
  left and right continuous groupoid actions, freeness, properness, and translation maps.
- `Papers.arxiv_2203_15620.GroupoidEquivalence`, `Papers.arxiv_2203_15620.EquivalentGroupoids`,
  `Papers.arxiv_2203_15620.GroupoidEquivalence.pullbackRight`,
  `Papers.arxiv_2203_15620.GroupoidEquivalence.trans`,
  `Papers.arxiv_2203_15620.isOpenMap_source_of_equivalence`: groupoid equivalence, composition,
  and open-map inheritance.

## Source correspondence

- `\label{sec:assumptions}`: `Papers.arxiv_2203_15620.IsOpenGroupoid`,
  `Papers.arxiv_2203_15620.TopGroupoidIso`.
- `\label{def-equivalence}`: `Papers.arxiv_2203_15620.GroupoidEquivalence`,
  `Papers.arxiv_2203_15620.EquivalentGroupoids`.
- Section 1 unnumbered Lemma (lines 447–478):
  `Papers.arxiv_2203_15620.isOpenMap_source_of_equivalence`,
  `Papers.arxiv_2203_15620.isOpenMap_target_of_equivalence`.
-/

@[expose] public section

namespace Papers.arxiv_2203_15620

open CategoryTheory Filter Function Set Topology

/-! ### 1. Standing Assumptions and Topological Groupoid Isomorphisms -/

/-- A locally compact Hausdorff topological groupoid with open source and range (target) maps,
matching the standing assumptions of `arXiv:2203.15620v1`. -/
class IsOpenGroupoid (G : Type*) [Category G] [IsGroupoid G] [TopologicalSpace G]
    [TopologicalSpace (Quiver.Total G)] : Prop extends TauCeti.IsTopologicalGroupoid G where
  /-- The unit space `G` is locally compact. -/
  locallyCompactSpace_obj : LocallyCompactSpace G
  /-- The unit space `G` is Hausdorff. -/
  t2Space_obj : T2Space G
  /-- The total arrow space `Quiver.Total G` is locally compact. -/
  locallyCompactSpace_total : LocallyCompactSpace (Quiver.Total G)
  /-- The total arrow space `Quiver.Total G` is Hausdorff. -/
  t2Space_total : T2Space (Quiver.Total G)
  /-- The source map `Quiver.Total.left : Quiver.Total G → G` is open. -/
  isOpenMap_source : IsOpenMap (Quiver.Total.left : Quiver.Total G → G)
  /-- The range (target) map `Quiver.Total.right : Quiver.Total G → G` is open. -/
  isOpenMap_target : IsOpenMap (Quiver.Total.right : Quiver.Total G → G)

/-- Construct `IsOpenGroupoid G` from `TauCeti.IsTopologicalGroupoid G`, locally compact Hausdorff
total arrows, and an open source map. -/
theorem IsOpenGroupoid.of_isOpenMap_source {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [TauCeti.IsTopologicalGroupoid G]
    [LocallyCompactSpace (Quiver.Total G)] [T2Space (Quiver.Total G)]
    (hs : IsOpenMap (Quiver.Total.left : Quiver.Total G → G)) : IsOpenGroupoid G where
  locallyCompactSpace_obj :=
    (IsTopologicalCategory.isClosedEmbedding_unit (C := G)).locallyCompactSpace
  t2Space_obj := IsTopologicalCategory.t2Space_obj (C := G)
  locallyCompactSpace_total := inferInstance
  t2Space_total := inferInstance
  isOpenMap_source := hs
  isOpenMap_target := (TauCeti.IsTopologicalGroupoid.isOpenMap_source_iff_target G).mp hs

/-- A topological groupoid isomorphism between `G` and `H`: mutually inverse functors that are
continuous on objects and on total arrows. -/
structure TopGroupoidIso (G H : Type*) [Category G] [Category H]
    [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)] where
  /-- Forward functor `G ⥤ H`. -/
  toFun : G ⥤ H
  /-- Inverse functor `H ⥤ G`. -/
  invFun : H ⥤ G
  /-- Left inverse identity `toFun ⋙ invFun = 𝟭 G`. -/
  left_inv : toFun ⋙ invFun = 𝟭 G
  /-- Right inverse identity `invFun ⋙ toFun = 𝟭 H`. -/
  right_inv : invFun ⋙ toFun = 𝟭 H
  /-- Continuity of the forward functor on objects and total arrows. -/
  continuous_toFun : toFun.IsTopologicallyContinuous
  /-- Continuity of the inverse functor on objects and total arrows. -/
  continuous_invFun : invFun.IsTopologicallyContinuous

namespace TopGroupoidIso

section Basic

/-- Reflexivity of topological groupoid isomorphism. -/
def refl (G : Type*) [Category G] [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] :
    TopGroupoidIso G G where
  toFun := 𝟭 G
  invFun := 𝟭 G
  left_inv := Functor.id_comp _
  right_inv := Functor.id_comp _
  continuous_toFun := Functor.isTopologicallyContinuous_id
  continuous_invFun := Functor.isTopologicallyContinuous_id

variable {G H K : Type*} [Category G] [Category H] [Category K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
  [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
  [TopologicalSpace (Quiver.Total K)]

/-- Symmetry of topological groupoid isomorphism. -/
def symm (e : TopGroupoidIso G H) : TopGroupoidIso H G where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv
  continuous_toFun := e.continuous_invFun
  continuous_invFun := e.continuous_toFun

/-- Transitivity of topological groupoid isomorphism. -/
def trans (e₁ : TopGroupoidIso G H) (e₂ : TopGroupoidIso H K) : TopGroupoidIso G K where
  toFun := e₁.toFun ⋙ e₂.toFun
  invFun := e₂.invFun ⋙ e₁.invFun
  left_inv := by
    rw [Functor.assoc, ← Functor.assoc e₂.toFun, e₂.left_inv, Functor.id_comp, e₁.left_inv]
  right_inv := by
    rw [Functor.assoc, ← Functor.assoc e₁.invFun, e₁.right_inv, Functor.id_comp, e₂.right_inv]
  continuous_toFun := e₁.continuous_toFun.comp e₂.continuous_toFun
  continuous_invFun := e₂.continuous_invFun.comp e₁.continuous_invFun

/-- The object-level homeomorphism `G ≃ₜ H` induced by a topological groupoid isomorphism. -/
def objHomeomorph (e : TopGroupoidIso G H) : G ≃ₜ H where
  toFun := e.toFun.obj
  invFun := e.invFun.obj
  left_inv x := Functor.congr_obj e.left_inv x
  right_inv y := Functor.congr_obj e.right_inv y
  continuous_toFun := e.continuous_toFun.continuous_obj
  continuous_invFun := e.continuous_invFun.continuous_obj

/-- The total-arrow homeomorphism `Quiver.Total G ≃ₜ Quiver.Total H` induced by a topological
groupoid isomorphism. -/
def totalHomeomorph (e : TopGroupoidIso G H) : Quiver.Total G ≃ₜ Quiver.Total H where
  toFun := e.toFun.toPrefunctor.mapTotal
  invFun := e.invFun.toPrefunctor.mapTotal
  left_inv a := by
    change (e.toFun ⋙ e.invFun).toPrefunctor.mapTotal a = a
    rw [e.left_inv]; rfl
  right_inv b := by
    change (e.invFun ⋙ e.toFun).toPrefunctor.mapTotal b = b
    rw [e.right_inv]; rfl
  continuous_toFun := e.continuous_toFun.continuous_mapTotal
  continuous_invFun := e.continuous_invFun.continuous_mapTotal

theorem objHomeomorph_apply (e : TopGroupoidIso G H) (u : G) :
    e.objHomeomorph u = e.toFun.obj u := rfl

theorem objHomeomorph_symm_apply (e : TopGroupoidIso G H) (v : H) :
    e.objHomeomorph.symm v = e.invFun.obj v := rfl

theorem totalHomeomorph_apply (e : TopGroupoidIso G H) (a : Quiver.Total G) :
    e.totalHomeomorph a = e.toFun.toPrefunctor.mapTotal a := rfl

theorem totalHomeomorph_symm_apply (e : TopGroupoidIso G H) (b : Quiver.Total H) :
    e.totalHomeomorph.symm b = e.invFun.toPrefunctor.mapTotal b := rfl

@[simp]
theorem objHomeomorph_left (e : TopGroupoidIso G H) (a : Quiver.Total G) :
    e.objHomeomorph a.left = (e.totalHomeomorph a).left := rfl

@[simp]
theorem objHomeomorph_right (e : TopGroupoidIso G H) (a : Quiver.Total G) :
    e.objHomeomorph a.right = (e.totalHomeomorph a).right := rfl

/-- Transfer `IsOpenGroupoid` forward along a topological groupoid isomorphism. -/
theorem isOpenGroupoid_of_iso [IsGroupoid G] [IsGroupoid H] [IsOpenGroupoid G]
    [TauCeti.IsTopologicalGroupoid H] (e : TopGroupoidIso G H) : IsOpenGroupoid H := by
  have := IsOpenGroupoid.locallyCompactSpace_obj (G := G)
  have := IsOpenGroupoid.t2Space_obj (G := G)
  have := IsOpenGroupoid.locallyCompactSpace_total (G := G)
  have := IsOpenGroupoid.t2Space_total (G := G)
  refine
    { locallyCompactSpace_obj := e.objHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
      t2Space_obj := e.objHomeomorph.t2Space
      locallyCompactSpace_total := e.totalHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
      t2Space_total := e.totalHomeomorph.t2Space
      isOpenMap_source := ?_
      isOpenMap_target := ?_ }
  · have hcomp : (Quiver.Total.left : Quiver.Total H → H) =
        ⇑e.objHomeomorph ∘ (Quiver.Total.left : Quiver.Total G → G) ∘
          ⇑e.totalHomeomorph.symm := by
      funext b; simp [objHomeomorph_left]
    rw [hcomp]
    exact e.objHomeomorph.isOpenMap.comp
      ((IsOpenGroupoid.isOpenMap_source (G := G)).comp e.totalHomeomorph.symm.isOpenMap)
  · have hcomp : (Quiver.Total.right : Quiver.Total H → H) =
        ⇑e.objHomeomorph ∘ (Quiver.Total.right : Quiver.Total G → G) ∘
          ⇑e.totalHomeomorph.symm := by
      funext b; simp [objHomeomorph_right]
    rw [hcomp]
    exact e.objHomeomorph.isOpenMap.comp
      ((IsOpenGroupoid.isOpenMap_target (G := G)).comp e.totalHomeomorph.symm.isOpenMap)

/-- Topological groupoid isomorphism preserves `IsOpenGroupoid`. -/
theorem isOpenGroupoid_iff [IsGroupoid G] [IsGroupoid H]
    [TauCeti.IsTopologicalGroupoid G] [TauCeti.IsTopologicalGroupoid H]
    (e : TopGroupoidIso G H) : IsOpenGroupoid G ↔ IsOpenGroupoid H :=
  ⟨fun _ ↦ e.isOpenGroupoid_of_iso, fun _ ↦ e.symm.isOpenGroupoid_of_iso⟩

end Basic

end TopGroupoidIso

/-! ### 2. Continuous Left and Right Groupoid Actions and Translation Maps -/

/-- Composable pairs `(a, p)` for a left groupoid action along `anchor : P → G`, where
`a.left = anchor p` (`s(a) = r_P(p)`). -/
abbrev LeftActionPair (G : Type*) [Quiver G] {P : Type*} (anchor : P → G) : Type _ :=
  { q : Quiver.Total G × P // q.1.left = anchor q.2 }

/-- Composable pairs `(p, b)` for a right groupoid action along `anchor : P → H`, where
`anchor p = b.right` (`s_P(p) = r(b)`). -/
abbrev RightActionPair (H : Type*) [Quiver H] {P : Type*} (anchor : P → H) : Type _ :=
  { q : P × Quiver.Total H // anchor q.1 = q.2.right }

/-- A continuous left action of a topological groupoid `G` on a topological space `P` along a
continuous moment map `anchor : P → G`. -/
structure LeftGroupoidAction (G : Type*) [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    (P : Type*) [TopologicalSpace P] where
  /-- Moment map `r_P : P → G^{(0)}`. -/
  anchor : P → G
  /-- Continuity of the moment map. -/
  continuous_anchor : Continuous anchor
  /-- Action map `(a, p) ↦ a · p` on composable pairs `a.left = anchor p`. -/
  act : LeftActionPair G anchor → P
  /-- Continuity of the action map on the subspace of composable pairs. -/
  continuous_act : Continuous act
  /-- Moment-map compatibility `r_P(a · p) = r(a)`. -/
  anchor_act : ∀ q : LeftActionPair G anchor, anchor (act q) = q.1.1.right
  /-- Unit law `1_{r_P(p)} · p = p`. -/
  one_act : ∀ p : P, act ⟨(⟨anchor p, anchor p, 𝟙 (anchor p)⟩, p), rfl⟩ = p
  /-- Associativity law `(a ≫ b) · p = b · (a · p)` (in categorical order `a` followed by `b`). -/
  comp_act : ∀ (a b : Quiver.Total G) (p : P) (hab : a.right = b.left) (hap : a.left = anchor p),
    act ⟨(a.comp b hab, p), (Quiver.Total.comp_left a b hab).trans hap⟩ =
      act ⟨(b, act ⟨(a, p), hap⟩), hab.symm.trans (anchor_act ⟨(a, p), hap⟩).symm⟩

namespace LeftGroupoidAction

section Basic

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)] {P : Type*} [TopologicalSpace P]
  (A : LeftGroupoidAction G P)

/-- Convenience evaluation `A.smul a p h` for `A.act ⟨(a, p), h⟩`. -/
def smul (a : Quiver.Total G) (p : P) (h : a.left = A.anchor p) : P :=
  A.act ⟨(a, p), h⟩

theorem smul_def (a : Quiver.Total G) (p : P) (h : a.left = A.anchor p) :
    A.smul a p h = A.act ⟨(a, p), h⟩ := rfl

@[simp]
theorem anchor_smul (a : Quiver.Total G) (p : P) (h : a.left = A.anchor p) :
    A.anchor (A.smul a p h) = a.right :=
  A.anchor_act ⟨(a, p), h⟩

/-- Inversion cancels a left groupoid action: `a⁻¹ · (a · p) = p`. -/
theorem inv_smul_smul (a : Quiver.Total G) (p : P) (h : a.left = A.anchor p) :
    A.smul ⟨a.right, a.left, inv a.hom⟩ (A.smul a p h) (A.anchor_smul a p h).symm = p := by
  have hcomp := A.comp_act a ⟨a.right, a.left, inv a.hom⟩ p rfl h
  have hid : a.comp ⟨a.right, a.left, inv a.hom⟩ rfl =
      ⟨A.anchor p, A.anchor p, 𝟙 (A.anchor p)⟩ := by
    obtain ⟨x, y, f⟩ := a; dsimp only at h; subst h; simp [Quiver.Total.comp_def]
  change _ = A.smul ⟨a.right, a.left, inv a.hom⟩ (A.smul a p h) (A.anchor_smul a p h).symm at hcomp
  rw [← hcomp]
  change A.act ⟨(a.comp ⟨a.right, a.left, inv a.hom⟩ rfl, p), _⟩ = p
  simp only [hid]; exact A.one_act p

/-- A left groupoid action is free if `a · p = p` implies `a` is the unit at `anchor p`. -/
def IsFree : Prop :=
  ∀ (a : Quiver.Total G) (p : P) (h : a.left = A.anchor p),
    A.smul a p h = p → a = ⟨A.anchor p, A.anchor p, 𝟙 (A.anchor p)⟩

@[simp]
theorem isFree_iff :
    A.IsFree ↔ ∀ (a : Quiver.Total G) (p : P) (h : a.left = A.anchor p),
      A.smul a p h = p → a = ⟨A.anchor p, A.anchor p, 𝟙 (A.anchor p)⟩ := Iff.rfl

/-- A left groupoid action is proper if `(a, p) ↦ (a · p, p)` is a proper map into `P × P`. -/
def IsProper : Prop :=
  IsProperMap (fun q : LeftActionPair G A.anchor ↦ (A.act q, q.1.2))

@[simp]
theorem isProper_iff :
    A.IsProper ↔ IsProperMap (fun q : LeftActionPair G A.anchor ↦ (A.act q, q.1.2)) := Iff.rfl

/-- The orbit equivalence relation on `P`: `(p, q) ∈ OrbitRel` iff `p = a · q` for some `a`. -/
def orbitSetoid : Setoid P where
  r p q := ∃ (a : Quiver.Total G) (h : a.left = A.anchor q), A.smul a q h = p
  iseqv :=
    { refl p := ⟨⟨A.anchor p, A.anchor p, 𝟙 (A.anchor p)⟩, rfl, A.one_act p⟩
      symm := by
        rintro p q ⟨a, h, rfl⟩
        exact ⟨⟨a.right, a.left, inv a.hom⟩, (A.anchor_smul a q h).symm, A.inv_smul_smul a q h⟩
      trans := by
        rintro p q r ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        have hab : b.right = a.left := (A.anchor_smul b r hb).symm.trans ha.symm
        exact ⟨b.comp a hab, (Quiver.Total.comp_left b a hab).trans hb, A.comp_act b a r hab hb⟩ }

/-- Uniqueness of the translating arrow for a free left action. -/
theorem eq_of_smul_eq (hfree : A.IsFree) {a b : Quiver.Total G} {p : P}
    (ha : a.left = A.anchor p) (hb : b.left = A.anchor p)
    (heq : A.smul a p ha = A.smul b p hb) : a = b := by
  let binv : Quiver.Total G := ⟨b.right, b.left, inv b.hom⟩
  have hab : a.right = binv.left := by
    calc a.right = A.anchor (A.smul a p ha) := (A.anchor_smul a p ha).symm
      _ = A.anchor (A.smul b p hb) := congrArg A.anchor heq
      _ = b.right := A.anchor_smul b p hb
  have hca : (a.comp binv hab).left = A.anchor p :=
    (Quiver.Total.comp_left a binv hab).trans ha
  have hfix : A.smul (a.comp binv hab) p hca = p := by
    calc A.smul (a.comp binv hab) p hca
        = A.smul binv (A.smul a p ha) (hab.symm.trans (A.anchor_smul a p ha).symm) :=
          A.comp_act a binv p hab ha
      _ = A.smul binv (A.smul b p hb) (A.anchor_smul b p hb).symm := by
          change A.act ⟨(binv, A.smul a p ha), _⟩ = A.act ⟨(binv, A.smul b p hb), _⟩
          congr 1; exact Subtype.ext (Prod.ext rfl heq)
      _ = p := A.inv_smul_smul b p hb
  have hunit := hfree (a.comp binv hab) p hca hfix
  obtain ⟨x, y, f⟩ := a; obtain ⟨x', y', g⟩ := b
  clear hca hfix; dsimp only at ha hb; subst ha; subst hb
  have hy : y = y' := hab; subst hy
  simp only [binv, Quiver.Total.comp_def, eqToHom_refl, Category.id_comp,
    Quiver.Total.mk.injEq, heq_eq_eq, true_and] at hunit
  congr 1
  calc f = (f ≫ inv g) ≫ g := by simp
    _ = 𝟙 (A.anchor p) ≫ g := by rw [hunit]
    _ = g := Category.id_comp g

/-- The translation map `τ(p, q)` on orbit pairs `{ (p, q) | p ≈ q }` for a free left action,
characterized by `τ(p, q) · q = p`. -/
noncomputable def trans (pair : { pair : P × P // A.orbitSetoid pair.1 pair.2 }) :
    Quiver.Total G :=
  Classical.choose pair.2

theorem trans_left (pair : { pair : P × P // A.orbitSetoid pair.1 pair.2 }) :
    (A.trans pair).left = A.anchor pair.1.2 :=
  (Classical.choose_spec pair.2).1

theorem trans_smul (pair : { pair : P × P // A.orbitSetoid pair.1 pair.2 }) :
    A.smul (A.trans pair) pair.1.2 (A.trans_left pair) = pair.1.1 :=
  (Classical.choose_spec pair.2).2

theorem trans_unique (hfree : A.IsFree)
    (pair : { pair : P × P // A.orbitSetoid pair.1 pair.2 }) (a : Quiver.Total G)
    (ha : a.left = A.anchor pair.1.2) (hsmul : A.smul a pair.1.2 ha = pair.1.1) :
    a = A.trans pair :=
  A.eq_of_smul_eq hfree ha (A.trans_left pair) (hsmul.trans (A.trans_smul pair).symm)

/-- Continuity of the translation map `τ : R(G, P) → Quiver.Total G` for a free and proper
left groupoid action. -/
theorem continuous_trans (hfree : A.IsFree) (hprop : A.IsProper) :
    Continuous A.trans := by
  let Θ : LeftActionPair G A.anchor → P × P := fun q ↦ (A.act q, q.1.2)
  have hinj : Function.Injective Θ := by
    rintro ⟨⟨a, p⟩, ha⟩ ⟨⟨b, q⟩, hb⟩ h
    simp only [Θ, Prod.mk.injEq] at h
    obtain ⟨hact, rfl⟩ := h
    obtain rfl := A.eq_of_smul_eq hfree ha hb hact
    rfl
  let eΘ : LeftActionPair G A.anchor ≃ Set.range Θ := Equiv.ofInjective Θ hinj
  have hinv_cont : Continuous eΘ.symm := by
    rw [continuous_iff_isClosed]; intro U hU
    have hpre : eΘ.symm ⁻¹' U = Subtype.val ⁻¹' (Θ '' U) := by
      ext ⟨y, hy⟩
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · intro hmem
        exact ⟨eΘ.symm ⟨y, hy⟩, hmem, congrArg Subtype.val (eΘ.apply_symm_apply ⟨y, hy⟩)⟩
      · rintro ⟨q, hqU, rfl⟩
        have hq : eΘ.symm (eΘ q) ∈ U := by simpa only [Equiv.symm_apply_apply] using hqU
        exact hq
    rw [hpre]
    exact (hprop.isClosedMap U hU).preimage continuous_subtype_val
  let incl : { pair : P × P // A.orbitSetoid pair.1 pair.2 } → Set.range Θ := fun pair ↦
    ⟨pair.1, ⟨⟨(A.trans pair, pair.1.2), A.trans_left pair⟩,
      Prod.ext (A.trans_smul pair) rfl⟩⟩
  have hincl : Continuous incl := continuous_induced_rng.mpr continuous_subtype_val
  have hcomp : A.trans = (fun q : LeftActionPair G A.anchor ↦ q.1.1) ∘ eΘ.symm ∘ incl := by
    funext pair
    let q := eΘ.symm (incl pair)
    have hq : Θ q = (incl pair).1 := congrArg Subtype.val (eΘ.apply_symm_apply (incl pair))
    change A.trans pair = q.1.1
    refine (A.trans_unique hfree pair q.1.1 ?_ ?_).symm
    · exact q.2.trans (congrArg A.anchor (Prod.mk.inj hq).2)
    · have hact_eq : A.smul q.1.1 pair.1.2 (q.2.trans (congrArg A.anchor (Prod.mk.inj hq).2)) =
          A.act q := by
        change A.act ⟨(q.1.1, pair.1.2), _⟩ = A.act q
        congr 1; exact Subtype.ext (Prod.ext rfl (Prod.mk.inj hq).2.symm)
      exact hact_eq.trans (Prod.mk.inj hq).1
  rw [hcomp]
  exact (continuous_fst.comp continuous_subtype_val).comp (hinv_cont.comp hincl)

end Basic

end LeftGroupoidAction

/-- A continuous right action of a topological groupoid `H` on a topological space `P` along a
continuous moment map `anchor : P → H`. -/
structure RightGroupoidAction (H : Type*) [Category H] [IsGroupoid H]
    [TopologicalSpace H] [TopologicalSpace (Quiver.Total H)]
    (P : Type*) [TopologicalSpace P] where
  /-- Moment map `s_P : P → H^{(0)}`. -/
  anchor : P → H
  /-- Continuity of the moment map. -/
  continuous_anchor : Continuous anchor
  /-- Action map `(p, b) ↦ p · b` on composable pairs `anchor p = b.right`. -/
  act : RightActionPair H anchor → P
  /-- Continuity of the action map on the subspace of composable pairs. -/
  continuous_act : Continuous act
  /-- Moment-map compatibility `s_P(p · b) = s(b)`. -/
  anchor_act : ∀ q : RightActionPair H anchor, anchor (act q) = q.1.2.left
  /-- Unit law `p · 1_{s_P(p)} = p`. -/
  act_one : ∀ p : P, act ⟨(p, ⟨anchor p, anchor p, 𝟙 (anchor p)⟩), rfl⟩ = p
  /-- Associativity law `p · (a ≫ b) = (p · b) · a` (in categorical order `a` followed by `b`). -/
  act_comp : ∀ (p : P) (a b : Quiver.Total H) (hab : a.right = b.left) (hpb : anchor p = b.right),
    act ⟨(p, a.comp b hab), hpb.trans (Quiver.Total.comp_right a b hab).symm⟩ =
      act ⟨(act ⟨(p, b), hpb⟩, a), (anchor_act ⟨(p, b), hpb⟩).trans hab.symm⟩

namespace RightGroupoidAction

section Basic

variable {H : Type*} [Category H] [IsGroupoid H] [TopologicalSpace H]
  [TopologicalSpace (Quiver.Total H)] {P : Type*} [TopologicalSpace P]
  (B : RightGroupoidAction H P)

/-- Convenience evaluation `B.smul p b h` for `B.act ⟨(p, b), h⟩`. -/
def smul (p : P) (b : Quiver.Total H) (h : B.anchor p = b.right) : P :=
  B.act ⟨(p, b), h⟩

theorem smul_def (p : P) (b : Quiver.Total H) (h : B.anchor p = b.right) :
    B.smul p b h = B.act ⟨(p, b), h⟩ := rfl

@[simp]
theorem anchor_smul (p : P) (b : Quiver.Total H) (h : B.anchor p = b.right) :
    B.anchor (B.smul p b h) = b.left :=
  B.anchor_act ⟨(p, b), h⟩

/-- Inversion cancels a right groupoid action: `(p · b) · b⁻¹ = p`. -/
theorem smul_inv_smul (p : P) (b : Quiver.Total H) (h : B.anchor p = b.right) :
    B.smul (B.smul p b h) ⟨b.right, b.left, inv b.hom⟩ (B.anchor_smul p b h) = p := by
  have hcomp := B.act_comp p ⟨b.right, b.left, inv b.hom⟩ b rfl h
  have hid : (⟨b.right, b.left, inv b.hom⟩ : Quiver.Total H).comp b rfl =
      ⟨B.anchor p, B.anchor p, 𝟙 (B.anchor p)⟩ := by
    obtain ⟨x, y, f⟩ := b; dsimp only at h; subst h; simp [Quiver.Total.comp_def]
  change _ = B.smul (B.smul p b h) ⟨b.right, b.left, inv b.hom⟩ (B.anchor_smul p b h) at hcomp
  rw [← hcomp]
  change B.act ⟨(p, (⟨b.right, b.left, inv b.hom⟩ : Quiver.Total H).comp b rfl), _⟩ = p
  simp only [hid]; exact B.act_one p

/-- A right groupoid action is free if `p · b = p` implies `b` is the unit at `anchor p`. -/
def IsFree : Prop :=
  ∀ (p : P) (b : Quiver.Total H) (h : B.anchor p = b.right),
    B.smul p b h = p → b = ⟨B.anchor p, B.anchor p, 𝟙 (B.anchor p)⟩

@[simp]
theorem isFree_iff :
    B.IsFree ↔ ∀ (p : P) (b : Quiver.Total H) (h : B.anchor p = b.right),
      B.smul p b h = p → b = ⟨B.anchor p, B.anchor p, 𝟙 (B.anchor p)⟩ := Iff.rfl

/-- A right groupoid action is proper if `(p, b) ↦ (p, p · b)` is a proper map into `P × P`. -/
def IsProper : Prop :=
  IsProperMap (fun q : RightActionPair H B.anchor ↦ (q.1.1, B.act q))

@[simp]
theorem isProper_iff :
    B.IsProper ↔ IsProperMap (fun q : RightActionPair H B.anchor ↦ (q.1.1, B.act q)) := Iff.rfl

/-- The orbit equivalence relation on `P`: `(p, q) ∈ OrbitRel` iff `q = p · b` for some `b`. -/
def orbitSetoid : Setoid P where
  r p q := ∃ (b : Quiver.Total H) (h : B.anchor p = b.right), B.smul p b h = q
  iseqv :=
    { refl p := ⟨⟨B.anchor p, B.anchor p, 𝟙 (B.anchor p)⟩, rfl, B.act_one p⟩
      symm := by
        rintro p q ⟨b, h, rfl⟩
        exact ⟨⟨b.right, b.left, inv b.hom⟩, B.anchor_smul p b h, B.smul_inv_smul p b h⟩
      trans := by
        rintro p q r ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        have hba : b.right = a.left := hb.symm.trans (B.anchor_smul p a ha)
        exact ⟨b.comp a hba, ha.trans (Quiver.Total.comp_right b a hba).symm,
          B.act_comp p b a hba ha⟩ }

/-- Uniqueness of the translating arrow for a free right action. -/
theorem eq_of_smul_eq (hfree : B.IsFree) {p : P} {a b : Quiver.Total H}
    (ha : B.anchor p = a.right) (hb : B.anchor p = b.right)
    (heq : B.smul p a ha = B.smul p b hb) : a = b := by
  let ainv : Quiver.Total H := ⟨a.right, a.left, inv a.hom⟩
  have hba : ainv.right = b.left := by
    calc ainv.right = a.left := rfl
      _ = B.anchor (B.smul p a ha) := (B.anchor_smul p a ha).symm
      _ = B.anchor (B.smul p b hb) := congrArg B.anchor heq
      _ = b.left := B.anchor_smul p b hb
  have hcb : B.anchor p = (ainv.comp b hba).right :=
    hb.trans (Quiver.Total.comp_right ainv b hba).symm
  have hfix : B.smul p (ainv.comp b hba) hcb = p := by
    calc B.smul p (ainv.comp b hba) hcb
        = B.smul (B.smul p b hb) ainv ((B.anchor_smul p b hb).trans hba.symm) :=
          B.act_comp p ainv b hba hb
      _ = B.smul (B.smul p a ha) ainv (B.anchor_smul p a ha) := by
          change B.act ⟨(B.smul p b hb, ainv), _⟩ = B.act ⟨(B.smul p a ha, ainv), _⟩
          congr 1; exact Subtype.ext (Prod.ext heq.symm rfl)
      _ = p := B.smul_inv_smul p a ha
  have hunit := hfree p (ainv.comp b hba) hcb hfix
  obtain ⟨x, y, f⟩ := a; obtain ⟨x', y', g⟩ := b
  clear hcb hfix; dsimp only at ha hb; subst ha; subst hb
  have hx : x = x' := hba; subst hx
  simp only [ainv, Quiver.Total.comp_def, eqToHom_refl, Category.id_comp,
    Quiver.Total.mk.injEq, heq_eq_eq, true_and] at hunit
  congr 1
  calc f = f ≫ 𝟙 (B.anchor p) := (Category.comp_id f).symm
    _ = f ≫ (inv f ≫ g) := by rw [← hunit]
    _ = (f ≫ inv f) ≫ g := (Category.assoc f (inv f) g).symm
    _ = 𝟙 x ≫ g := by rw [IsIso.hom_inv_id]
    _ = g := Category.id_comp g

/-- The translation map `τ_H(p, q)` on orbit pairs `{ (p, q) | p ≈ q }` for a free right action,
characterized by `p · τ_H(p, q) = q`. -/
noncomputable def trans (pair : { pair : P × P // B.orbitSetoid pair.1 pair.2 }) :
    Quiver.Total H :=
  Classical.choose pair.2

theorem trans_right (pair : { pair : P × P // B.orbitSetoid pair.1 pair.2 }) :
    B.anchor pair.1.1 = (B.trans pair).right :=
  (Classical.choose_spec pair.2).1

theorem trans_smul (pair : { pair : P × P // B.orbitSetoid pair.1 pair.2 }) :
    B.smul pair.1.1 (B.trans pair) (B.trans_right pair) = pair.1.2 :=
  (Classical.choose_spec pair.2).2

theorem trans_unique (hfree : B.IsFree)
    (pair : { pair : P × P // B.orbitSetoid pair.1 pair.2 }) (b : Quiver.Total H)
    (hb : B.anchor pair.1.1 = b.right) (hsmul : B.smul pair.1.1 b hb = pair.1.2) :
    b = B.trans pair :=
  B.eq_of_smul_eq hfree hb (B.trans_right pair) (hsmul.trans (B.trans_smul pair).symm)

/-- Continuity of the translation map `τ_H : R(H, P) → Quiver.Total H` for a free and proper
right groupoid action. -/
theorem continuous_trans (hfree : B.IsFree) (hprop : B.IsProper) :
    Continuous B.trans := by
  let Θ : RightActionPair H B.anchor → P × P := fun q ↦ (q.1.1, B.act q)
  have hinj : Function.Injective Θ := by
    rintro ⟨⟨p, a⟩, ha⟩ ⟨⟨q, b⟩, hb⟩ h
    simp only [Θ, Prod.mk.injEq] at h
    obtain ⟨rfl, hact⟩ := h
    obtain rfl := B.eq_of_smul_eq hfree ha hb hact
    rfl
  let eΘ : RightActionPair H B.anchor ≃ Set.range Θ := Equiv.ofInjective Θ hinj
  have hinv_cont : Continuous eΘ.symm := by
    rw [continuous_iff_isClosed]; intro U hU
    have hpre : eΘ.symm ⁻¹' U = Subtype.val ⁻¹' (Θ '' U) := by
      ext ⟨y, hy⟩
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · intro hmem
        exact ⟨eΘ.symm ⟨y, hy⟩, hmem, congrArg Subtype.val (eΘ.apply_symm_apply ⟨y, hy⟩)⟩
      · rintro ⟨q, hqU, rfl⟩
        have hq : eΘ.symm (eΘ q) ∈ U := by simpa only [Equiv.symm_apply_apply] using hqU
        exact hq
    rw [hpre]
    exact (hprop.isClosedMap U hU).preimage continuous_subtype_val
  let incl : { pair : P × P // B.orbitSetoid pair.1 pair.2 } → Set.range Θ := fun pair ↦
    ⟨pair.1, ⟨⟨(pair.1.1, B.trans pair), B.trans_right pair⟩,
      Prod.ext rfl (B.trans_smul pair)⟩⟩
  have hincl : Continuous incl := continuous_induced_rng.mpr continuous_subtype_val
  have hcomp : B.trans = (fun q : RightActionPair H B.anchor ↦ q.1.2) ∘ eΘ.symm ∘ incl := by
    funext pair
    let q := eΘ.symm (incl pair)
    have hq : Θ q = (incl pair).1 := congrArg Subtype.val (eΘ.apply_symm_apply (incl pair))
    change B.trans pair = q.1.2
    refine (B.trans_unique hfree pair q.1.2 ?_ ?_).symm
    · exact (congrArg B.anchor (Prod.mk.inj hq).1.symm).trans q.2
    · have hact_eq : B.smul pair.1.1 q.1.2
          ((congrArg B.anchor (Prod.mk.inj hq).1.symm).trans q.2) = B.act q := by
        change B.act ⟨(pair.1.1, q.1.2), _⟩ = B.act q
        congr 1; exact Subtype.ext (Prod.ext (Prod.mk.inj hq).1.symm rfl)
      exact hact_eq.trans (Prod.mk.inj hq).2
  rw [hcomp]
  exact (continuous_snd.comp continuous_subtype_val).comp (hinv_cont.comp hincl)

end Basic

end RightGroupoidAction

/-! ### 3. Groupoid Equivalence and Open-Map Inheritance -/

/-- A `(G, H)`-equivalence `Z` (`\label{def-equivalence}`): a locally compact Hausdorff space
equipped with commuting free and proper left `G`- and right `H`-actions whose open moment maps
induce homeomorphisms `Z / H ≃ₜ G` and `G \ Z ≃ₜ H`. -/
structure GroupoidEquivalence (G : Type*) (H : Type*) [Category G] [IsGroupoid G]
    [Category H] [IsGroupoid H] [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    (Z : Type*) [TopologicalSpace Z] where
  /-- Left `G`-action on `Z`. -/
  left : LeftGroupoidAction G Z
  /-- Right `H`-action on `Z`. -/
  right : RightGroupoidAction H Z
  /-- `Z` is locally compact. -/
  locallyCompactSpace : LocallyCompactSpace Z
  /-- `Z` is Hausdorff. -/
  t2Space : T2Space Z
  /-- (E1) The left `G`-action is free. -/
  left_free : left.IsFree
  /-- (E1) The left `G`-action is proper. -/
  left_proper : left.IsProper
  /-- (E2) The right `H`-action is free. -/
  right_free : right.IsFree
  /-- (E2) The right `H`-action is proper. -/
  right_proper : right.IsProper
  /-- (E3) The left moment map is invariant under the right `H`-action. -/
  left_anchor_right_smul : ∀ (z : Z) (b : Quiver.Total H) (h : right.anchor z = b.right),
    left.anchor (right.smul z b h) = left.anchor z
  /-- (E3) The right moment map is invariant under the left `G`-action. -/
  right_anchor_left_smul : ∀ (a : Quiver.Total G) (z : Z) (h : a.left = left.anchor z),
    right.anchor (left.smul a z h) = right.anchor z
  /-- (E3) The left `G`-action and right `H`-action commute: `(a · z) · b = a · (z · b)`. -/
  smul_comm : ∀ (a : Quiver.Total G) (z : Z) (b : Quiver.Total H)
    (haz : a.left = left.anchor z) (hzb : right.anchor z = b.right),
    right.smul (left.smul a z haz) b ((right_anchor_left_smul a z haz).trans hzb) =
      left.smul a (right.smul z b hzb) (haz.trans (left_anchor_right_smul z b hzb).symm)
  /-- (E4) The left moment map `r_Z : Z → G` is open. -/
  isOpenMap_left_anchor : IsOpenMap left.anchor
  /-- (E4) `r_Z` induces a bijection `Z / H → G` (which is automatically a homeomorphism since
  `r_Z` is continuous and open). -/
  bijective_left_quotient :
    Function.Bijective (Quotient.lift left.anchor fun x _ ⟨b, h, hact⟩ ↦
      hact ▸ (left_anchor_right_smul x b h).symm : Quotient right.orbitSetoid → G)
  /-- (E5) The right moment map `s_Z : Z → H` is open. -/
  isOpenMap_right_anchor : IsOpenMap right.anchor
  /-- (E5) `s_Z` induces a bijection `G \ Z → H` (which is automatically a homeomorphism since
  `s_Z` is continuous and open). -/
  bijective_right_quotient :
    Function.Bijective (Quotient.lift right.anchor fun _ y ⟨a, h, hact⟩ ↦
      hact ▸ right_anchor_left_smul a y h : Quotient left.orbitSetoid → H)

namespace GroupoidEquivalence

section Properties

variable {G H : Type*} [Category G] [IsGroupoid G] [Category H] [IsGroupoid H]
  [TopologicalSpace G] [TopologicalSpace H]
  [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
  {Z : Type*} [TopologicalSpace Z] (E : GroupoidEquivalence G H Z)

/-- Construct a homeomorphism from a continuous open bijection. -/
noncomputable def homeomorphOfBijectiveOpen {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β] (f : α → β)
    (hbij : Function.Bijective f) (hcont : Continuous f) (hopen : IsOpenMap f) :
    α ≃ₜ β :=
  let e := Equiv.ofBijective f hbij
  { toEquiv := e
    continuous_toFun := hcont
    continuous_invFun := by
      rw [isOpenMap_iff_nhds_le] at hopen
      rw [continuous_iff_continuousAt]; intro b
      rw [ContinuousAt, ← e.apply_symm_apply b]
      intro U hU
      have hU' : U ∈ 𝓝 (e.symm b) := by
        change U ∈ 𝓝 (e.symm (e (e.symm b))) at hU
        rwa [e.symm_apply_apply] at hU
      have hmem : e '' U ∈ Filter.map e (𝓝 (e.symm b)) := Filter.image_mem_map hU'
      refine hopen (e.symm b) (Filter.mem_of_superset hmem ?_)
      rintro y ⟨x, hxU, rfl⟩
      change e.symm (e x) ∈ U
      rwa [e.symm_apply_apply] }

/-- The homeomorphism `Z / H ≃ₜ G` induced by `r_Z`. -/
noncomputable def leftQuotientHomeomorph : Quotient E.right.orbitSetoid ≃ₜ G :=
  homeomorphOfBijectiveOpen _ E.bijective_left_quotient
    (E.left.continuous_anchor.quotient_lift _)
    (fun U hU ↦ by
      have himg : (Quotient.lift E.left.anchor fun x _ ⟨b, h, hact⟩ ↦
          hact ▸ (E.left_anchor_right_smul x b h).symm : Quotient E.right.orbitSetoid → G) '' U =
          E.left.anchor '' (Quotient.mk E.right.orbitSetoid ⁻¹' U) := by
        ext g; constructor
        · rintro ⟨q, hqU, rfl⟩
          induction q using Quotient.inductionOn with | h z => exact ⟨z, hqU, rfl⟩
        · rintro ⟨z, hzU, rfl⟩
          exact ⟨Quotient.mk _ z, hzU, rfl⟩
      rw [himg]
      exact E.isOpenMap_left_anchor _ (hU.preimage continuous_quotient_mk'))

/-- The homeomorphism `G \ Z ≃ₜ H` induced by `s_Z`. -/
noncomputable def rightQuotientHomeomorph : Quotient E.left.orbitSetoid ≃ₜ H :=
  homeomorphOfBijectiveOpen _ E.bijective_right_quotient
    (E.right.continuous_anchor.quotient_lift _)
    (fun U hU ↦ by
      have himg : (Quotient.lift E.right.anchor fun _ y ⟨a, h, hact⟩ ↦
          hact ▸ E.right_anchor_left_smul a y h : Quotient E.left.orbitSetoid → H) '' U =
          E.right.anchor '' (Quotient.mk E.left.orbitSetoid ⁻¹' U) := by
        ext h; constructor
        · rintro ⟨q, hqU, rfl⟩
          induction q using Quotient.inductionOn with | h z => exact ⟨z, hqU, rfl⟩
        · rintro ⟨z, hzU, rfl⟩
          exact ⟨Quotient.mk _ z, hzU, rfl⟩
      rw [himg]
      exact E.isOpenMap_right_anchor _ (hU.preimage continuous_quotient_mk'))

/-- Two points in `Z` have the same left moment `r_Z(z) = r_Z(w)` iff they lie in the same
right `H`-orbit. -/
theorem left_anchor_eq_iff (z w : Z) :
    E.left.anchor z = E.left.anchor w ↔ E.right.orbitSetoid z w := by
  rw [← @Quotient.eq _ E.right.orbitSetoid]
  exact E.bijective_left_quotient.injective.eq_iff
    (a := Quotient.mk E.right.orbitSetoid z)
    (b := Quotient.mk E.right.orbitSetoid w)

/-- Two points in `Z` have the same right moment `s_Z(z) = s_Z(w)` iff they lie in the same
left `G`-orbit. -/
theorem right_anchor_eq_iff (z w : Z) :
    E.right.anchor z = E.right.anchor w ↔ E.left.orbitSetoid z w := by
  rw [← @Quotient.eq _ E.left.orbitSetoid]
  exact E.bijective_right_quotient.injective.eq_iff
    (a := Quotient.mk E.left.orbitSetoid z)
    (b := Quotient.mk E.left.orbitSetoid w)

/-- Surjectivity of the left moment map `r_Z : Z → G`. -/
theorem surjective_left_anchor : Function.Surjective E.left.anchor := fun u ↦ by
  obtain ⟨q, hq⟩ := E.bijective_left_quotient.surjective u
  induction q using Quotient.inductionOn with | h z => exact ⟨z, hq⟩

/-- Surjectivity of the right moment map `s_Z : Z → H`. -/
theorem surjective_right_anchor : Function.Surjective E.right.anchor := fun v ↦ by
  obtain ⟨q, hq⟩ := E.bijective_right_quotient.surjective v
  induction q using Quotient.inductionOn with | h z => exact ⟨z, hq⟩

private theorem inv_comp_total {C : Type*} [Category C] [IsGroupoid C]
    (a b : Quiver.Total C) (hab : a.right = b.left) :
    (⟨(a.comp b hab).right, (a.comp b hab).left, inv (a.comp b hab).hom⟩ : Quiver.Total C) =
      (⟨b.right, b.left, inv b.hom⟩ : Quiver.Total C).comp
        ⟨a.right, a.left, inv a.hom⟩ hab.symm := by
  obtain ⟨x, y, f⟩ := a; obtain ⟨y', w, g⟩ := b
  dsimp only at hab; subst hab
  have h1 : ({ left := x, right := y, hom := f } : Quiver.Total C).comp
      { left := y, right := w, hom := g } rfl =
      { left := x, right := w, hom := f ≫ g } := by
    simp [Quiver.Total.comp_def]
  have h2 : ({ left := w, right := y, hom := inv g } : Quiver.Total C).comp
      { left := y, right := x, hom := inv f } rfl =
      { left := w, right := x, hom := inv g ≫ inv f } := by
    simp [Quiver.Total.comp_def]
  rw [h1, h2]
  simp [IsIso.inv_comp]

/-- Opposite `(H, G)`-equivalence obtained by exchanging left and right actions via groupoid
inversion. -/
noncomputable def symm [TauCeti.IsTopologicalGroupoid G] [TauCeti.IsTopologicalGroupoid H] :
    GroupoidEquivalence H G Z where
  left :=
    { anchor := E.right.anchor
      continuous_anchor := E.right.continuous_anchor
      act := fun q ↦ E.right.smul q.1.2 ⟨q.1.1.right, q.1.1.left, inv q.1.1.hom⟩ q.2.symm
      continuous_act := E.right.continuous_act.comp
        (((continuous_snd.comp continuous_subtype_val).prodMk
          (TauCeti.IsTopologicalGroupoid.continuous_inverse.comp
            (continuous_fst.comp continuous_subtype_val))).subtype_mk _)
      anchor_act := fun q ↦ E.right.anchor_smul _ _ _
      one_act := fun z ↦ by
        have h1 : (⟨E.right.anchor z, E.right.anchor z, inv (𝟙 (E.right.anchor z))⟩ :
            Quiver.Total H) = ⟨E.right.anchor z, E.right.anchor z, 𝟙 (E.right.anchor z)⟩ := by
          simp
        change E.right.smul z
          ⟨E.right.anchor z, E.right.anchor z, inv (𝟙 (E.right.anchor z))⟩ rfl = z
        simp only [h1]; exact E.right.act_one z
      comp_act := fun a b z hab haz ↦ by
        have h1 : E.right.anchor z =
            (⟨(a.comp b hab).right, (a.comp b hab).left, inv (a.comp b hab).hom⟩ :
              Quiver.Total H).right :=
          haz.symm.trans (Quiver.Total.comp_left a b hab).symm
        change E.right.smul z
            ⟨(a.comp b hab).right, (a.comp b hab).left, inv (a.comp b hab).hom⟩ h1 =
          E.right.smul (E.right.smul z ⟨a.right, a.left, inv a.hom⟩ haz.symm)
            ⟨b.right, b.left, inv b.hom⟩ _
        simp only [inv_comp_total]
        exact E.right.act_comp z ⟨b.right, b.left, inv b.hom⟩ ⟨a.right, a.left, inv a.hom⟩
          hab.symm haz.symm }
  right :=
    { anchor := E.left.anchor
      continuous_anchor := E.left.continuous_anchor
      act := fun q ↦ E.left.smul ⟨q.1.2.right, q.1.2.left, inv q.1.2.hom⟩ q.1.1 q.2.symm
      continuous_act := E.left.continuous_act.comp
        (((TauCeti.IsTopologicalGroupoid.continuous_inverse.comp
            (continuous_snd.comp continuous_subtype_val)).prodMk
          (continuous_fst.comp continuous_subtype_val)).subtype_mk _)
      anchor_act := fun q ↦ E.left.anchor_smul _ _ _
      act_one := fun z ↦ by
        have h1 : (⟨E.left.anchor z, E.left.anchor z, inv (𝟙 (E.left.anchor z))⟩ :
            Quiver.Total G) = ⟨E.left.anchor z, E.left.anchor z, 𝟙 (E.left.anchor z)⟩ := by
          simp
        change E.left.smul
          ⟨E.left.anchor z, E.left.anchor z, inv (𝟙 (E.left.anchor z))⟩ z rfl = z
        simp only [h1]; exact E.left.one_act z
      act_comp := fun z a b hab hzb ↦ by
        have h1 :
            (⟨(a.comp b hab).right, (a.comp b hab).left, inv (a.comp b hab).hom⟩ :
              Quiver.Total G).left = E.left.anchor z :=
          (Quiver.Total.comp_right a b hab).trans hzb.symm
        change E.left.smul
            ⟨(a.comp b hab).right, (a.comp b hab).left, inv (a.comp b hab).hom⟩ z h1 =
          E.left.smul ⟨a.right, a.left, inv a.hom⟩
            (E.left.smul ⟨b.right, b.left, inv b.hom⟩ z hzb.symm) _
        simp only [inv_comp_total]
        exact E.left.comp_act ⟨b.right, b.left, inv b.hom⟩ ⟨a.right, a.left, inv a.hom⟩ z
          hab.symm hzb.symm }
  locallyCompactSpace := E.locallyCompactSpace
  t2Space := E.t2Space
  left_free := fun a z haz hact ↦ by
    have hunit := E.right_free z ⟨a.right, a.left, inv a.hom⟩ haz.symm hact
    obtain ⟨x, y, f⟩ := a; dsimp only at haz; subst haz
    simp only [Quiver.Total.mk.injEq, true_and] at hunit ⊢
    obtain ⟨rfl, hinv⟩ := hunit
    refine ⟨rfl, heq_of_eq ?_⟩
    rw [heq_iff_eq] at hinv
    exact IsIso.inv_eq_inv.mp (hinv.trans IsIso.inv_id.symm)
  left_proper := by
    let swapHomeo : LeftActionPair H E.right.anchor ≃ₜ RightActionPair H E.right.anchor :=
      { toFun := fun q ↦ ⟨(q.1.2, ⟨q.1.1.right, q.1.1.left, inv q.1.1.hom⟩), q.2.symm⟩
        invFun := fun q ↦ ⟨(⟨q.1.2.right, q.1.2.left, inv q.1.2.hom⟩, q.1.1), q.2.symm⟩
        left_inv := fun ⟨⟨⟨x, y, f⟩, z⟩, h⟩ ↦ by dsimp at h; subst h; simp
        right_inv := fun ⟨⟨z, ⟨x, y, f⟩⟩, h⟩ ↦ by dsimp at h; subst h; simp
        continuous_toFun := ((continuous_snd.comp continuous_subtype_val).prodMk
          (TauCeti.IsTopologicalGroupoid.continuous_inverse.comp
            (continuous_fst.comp continuous_subtype_val))).subtype_mk _
        continuous_invFun := ((TauCeti.IsTopologicalGroupoid.continuous_inverse.comp
          (continuous_snd.comp continuous_subtype_val)).prodMk
          (continuous_fst.comp continuous_subtype_val)).subtype_mk _ }
    have hcomp :
        (fun q : LeftActionPair H E.right.anchor ↦
          (E.right.smul q.1.2 ⟨q.1.1.right, q.1.1.left, inv q.1.1.hom⟩ q.2.symm, q.1.2)) =
        ⇑(Homeomorph.prodComm Z Z) ∘
          (fun q : RightActionPair H E.right.anchor ↦ (q.1.1, E.right.act q)) ∘ ⇑swapHomeo := rfl
    change IsProperMap _
    rw [hcomp]
    exact (Homeomorph.prodComm Z Z).isProperMap.comp (E.right_proper.comp swapHomeo.isProperMap)
  right_free := fun z b hzb hact ↦ by
    have hunit := E.left_free ⟨b.right, b.left, inv b.hom⟩ z hzb.symm hact
    obtain ⟨x, y, f⟩ := b; dsimp only at hzb; subst hzb
    simp only [Quiver.Total.mk.injEq, true_and] at hunit ⊢
    obtain ⟨rfl, hinv⟩ := hunit
    refine ⟨rfl, heq_of_eq ?_⟩
    rw [heq_iff_eq] at hinv
    exact IsIso.inv_eq_inv.mp (hinv.trans IsIso.inv_id.symm)
  right_proper := by
    let swapHomeo : RightActionPair G E.left.anchor ≃ₜ LeftActionPair G E.left.anchor :=
      { toFun := fun q ↦ ⟨(⟨q.1.2.right, q.1.2.left, inv q.1.2.hom⟩, q.1.1), q.2.symm⟩
        invFun := fun q ↦ ⟨(q.1.2, ⟨q.1.1.right, q.1.1.left, inv q.1.1.hom⟩), q.2.symm⟩
        left_inv := fun ⟨⟨z, ⟨x, y, f⟩⟩, h⟩ ↦ by dsimp at h; subst h; simp
        right_inv := fun ⟨⟨⟨x, y, f⟩, z⟩, h⟩ ↦ by dsimp at h; subst h; simp
        continuous_toFun := ((TauCeti.IsTopologicalGroupoid.continuous_inverse.comp
          (continuous_snd.comp continuous_subtype_val)).prodMk
          (continuous_fst.comp continuous_subtype_val)).subtype_mk _
        continuous_invFun := ((continuous_snd.comp continuous_subtype_val).prodMk
          (TauCeti.IsTopologicalGroupoid.continuous_inverse.comp
            (continuous_fst.comp continuous_subtype_val))).subtype_mk _ }
    have hcomp :
        (fun q : RightActionPair G E.left.anchor ↦
          (q.1.1, E.left.smul ⟨q.1.2.right, q.1.2.left, inv q.1.2.hom⟩ q.1.1 q.2.symm)) =
        ⇑(Homeomorph.prodComm Z Z) ∘
          (fun q : LeftActionPair G E.left.anchor ↦ (E.left.act q, q.1.2)) ∘ ⇑swapHomeo := rfl
    change IsProperMap _
    rw [hcomp]
    exact (Homeomorph.prodComm Z Z).isProperMap.comp (E.left_proper.comp swapHomeo.isProperMap)
  left_anchor_right_smul := fun z a h ↦ E.right_anchor_left_smul _ z h.symm
  right_anchor_left_smul := fun b z h ↦ E.left_anchor_right_smul z _ h.symm
  smul_comm := fun b z a hbz hza ↦ (E.smul_comm _ z _ hza.symm hbz.symm).symm
  isOpenMap_left_anchor := E.isOpenMap_right_anchor
  bijective_left_quotient := by
    refine ⟨fun q₁ q₂ h ↦ ?_, fun v ↦ ?_⟩
    · induction q₁ using Quotient.inductionOn with | h z₁ =>
      induction q₂ using Quotient.inductionOn with | h z₂ =>
      exact Quotient.sound (by
        obtain ⟨a, ha, hact⟩ := (E.right_anchor_eq_iff z₂ z₁).mp h.symm
        refine ⟨⟨a.right, a.left, inv a.hom⟩, ha.symm, ?_⟩
        change E.left.smul { left := a.left, right := a.right, hom := inv (inv a.hom) } z₁ _ = z₂
        simp only [IsIso.inv_inv]; exact hact)
    · obtain ⟨z, hz⟩ := E.surjective_right_anchor v
      exact ⟨Quotient.mk _ z, hz⟩
  isOpenMap_right_anchor := E.isOpenMap_left_anchor
  bijective_right_quotient := by
    refine ⟨fun q₁ q₂ h ↦ ?_, fun u ↦ ?_⟩
    · induction q₁ using Quotient.inductionOn with | h z₁ =>
      induction q₂ using Quotient.inductionOn with | h z₂ =>
      exact Quotient.sound (by
        obtain ⟨b, hb, hact⟩ := (E.left_anchor_eq_iff z₂ z₁).mp h.symm
        refine ⟨⟨b.right, b.left, inv b.hom⟩, hb.symm, ?_⟩
        change E.right.smul z₂ { left := b.left, right := b.right, hom := inv (inv b.hom) } _ = z₁
        simp only [IsIso.inv_inv]; exact hact)
    · obtain ⟨z, hz⟩ := E.surjective_left_anchor u
      exact ⟨Quotient.mk _ z, hz⟩

end Properties

/-- Pull back the right groupoid action of a `(G, K)`-equivalence along a topological groupoid
isomorphism `φ : K ≅ K'` to obtain a `(G, K')`-equivalence on the same space `Z`. -/
def pullbackRight {G K K' : Type*} [Category G] [IsGroupoid G]
    [Category K] [IsGroupoid K] [Category K'] [IsGroupoid K']
    [TopologicalSpace G] [TopologicalSpace K] [TopologicalSpace K']
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total K)]
    [TopologicalSpace (Quiver.Total K')]
    [TauCeti.IsTopologicalGroupoid G] [TauCeti.IsTopologicalGroupoid K]
    [TauCeti.IsTopologicalGroupoid K']
    {Z : Type*} [TopologicalSpace Z]
    (E : GroupoidEquivalence G K Z) (φ : TopGroupoidIso K K') :
    GroupoidEquivalence G K' Z :=
  let R : RightGroupoidAction K' Z :=
    { anchor := fun z ↦ φ.toFun.obj (E.right.anchor z)
      continuous_anchor := φ.continuous_toFun.continuous_obj.comp E.right.continuous_anchor
      act := fun q ↦ E.right.smul q.1.1 (φ.symm.totalHomeomorph q.1.2)
        (by
          have hq2 : φ.toFun.obj (E.right.anchor q.1.1) = q.1.2.right := q.2
          apply φ.objHomeomorph.injective
          change φ.toFun.obj (E.right.anchor q.1.1) =
            φ.toFun.obj (φ.symm.totalHomeomorph q.1.2).right
          rw [hq2, ← φ.symm.objHomeomorph_right]
          exact (Functor.congr_obj φ.right_inv q.1.2.right).symm)
      continuous_act := E.right.continuous_act.comp
        (((continuous_fst.comp continuous_subtype_val).prodMk
          (φ.symm.totalHomeomorph.continuous.comp
            (continuous_snd.comp continuous_subtype_val))).subtype_mk _)
      anchor_act := fun q ↦ by
        change φ.toFun.obj (E.right.anchor (E.right.smul q.1.1 (φ.symm.totalHomeomorph q.1.2) _)) =
          q.1.2.left
        rw [E.right.anchor_smul, ← φ.symm.objHomeomorph_left]
        exact Functor.congr_obj φ.right_inv q.1.2.left
      act_one := fun z ↦ by
        have hφ1 : φ.symm.totalHomeomorph
            ⟨φ.toFun.obj (E.right.anchor z), φ.toFun.obj (E.right.anchor z),
              𝟙 (φ.toFun.obj (E.right.anchor z))⟩ =
            ⟨E.right.anchor z, E.right.anchor z, 𝟙 (E.right.anchor z)⟩ := by
          have hobj : φ.invFun.obj (φ.toFun.obj (E.right.anchor z)) = E.right.anchor z :=
            Functor.congr_obj φ.left_inv (E.right.anchor z)
          change (⟨φ.invFun.obj (φ.toFun.obj (E.right.anchor z)),
            φ.invFun.obj (φ.toFun.obj (E.right.anchor z)),
            φ.invFun.map (𝟙 (φ.toFun.obj (E.right.anchor z)))⟩ : Quiver.Total K) =
            ⟨E.right.anchor z, E.right.anchor z, 𝟙 (E.right.anchor z)⟩
          rw [φ.invFun.map_id, hobj]
        change E.right.smul z (φ.symm.totalHomeomorph _) _ = z
        simp only [hφ1]; exact E.right.act_one z
      act_comp := fun z a b hab hzb ↦ by
        have hcomp_map : φ.symm.totalHomeomorph (a.comp b hab) =
            (φ.symm.totalHomeomorph a).comp (φ.symm.totalHomeomorph b)
              (by rw [← φ.symm.objHomeomorph_right, ← φ.symm.objHomeomorph_left, hab]) := by
          obtain ⟨y₁, y₂, ψ₁⟩ := a; obtain ⟨y₂', y₃, ψ₂⟩ := b
          dsimp only at hab; subst hab
          have h1 : ({ left := y₁, right := y₂, hom := ψ₁ } : Quiver.Total K').comp
              { left := y₂, right := y₃, hom := ψ₂ } rfl =
              { left := y₁, right := y₃, hom := ψ₁ ≫ ψ₂ } := by
            simp [Quiver.Total.comp_def]
          rw [h1]
          change (⟨φ.invFun.obj y₁, φ.invFun.obj y₃, φ.invFun.map (ψ₁ ≫ ψ₂)⟩ : Quiver.Total K) =
            (⟨φ.invFun.obj y₁, φ.invFun.obj y₂, φ.invFun.map ψ₁⟩ : Quiver.Total K).comp
              ⟨φ.invFun.obj y₂, φ.invFun.obj y₃, φ.invFun.map ψ₂⟩ rfl
          simp [Quiver.Total.comp_def]
        change E.right.smul z (φ.symm.totalHomeomorph (a.comp b hab)) _ =
          E.right.smul (E.right.smul z (φ.symm.totalHomeomorph b) _) (φ.symm.totalHomeomorph a) _
        simp only [hcomp_map]; exact E.right.act_comp z _ _ _ _ }
  { left := E.left
    right := R
    locallyCompactSpace := E.locallyCompactSpace
    t2Space := E.t2Space
    left_free := E.left_free
    left_proper := E.left_proper
    right_free := fun z b hzb hact ↦ by
      have hunit := E.right_free z (φ.symm.totalHomeomorph b) _ hact
      apply φ.symm.totalHomeomorph.injective
      rw [hunit]
      symm
      have hobj : φ.invFun.obj (φ.toFun.obj (E.right.anchor z)) = E.right.anchor z :=
        Functor.congr_obj φ.left_inv (E.right.anchor z)
      change (⟨φ.invFun.obj (φ.toFun.obj (E.right.anchor z)),
        φ.invFun.obj (φ.toFun.obj (E.right.anchor z)),
        φ.invFun.map (𝟙 (φ.toFun.obj (E.right.anchor z)))⟩ : Quiver.Total K) =
        ⟨E.right.anchor z, E.right.anchor z, 𝟙 (E.right.anchor z)⟩
      rw [φ.invFun.map_id, hobj]
    right_proper := by
      let pairHomeo : RightActionPair K' R.anchor ≃ₜ RightActionPair K E.right.anchor :=
        { toFun := fun q ↦ ⟨(q.1.1, φ.symm.totalHomeomorph q.1.2), by
            have hq2 : φ.toFun.obj (E.right.anchor q.1.1) = q.1.2.right := q.2
            apply φ.objHomeomorph.injective
            change φ.toFun.obj (E.right.anchor q.1.1) =
              φ.toFun.obj (φ.symm.totalHomeomorph q.1.2).right
            rw [hq2, ← φ.symm.objHomeomorph_right]
            exact (Functor.congr_obj φ.right_inv q.1.2.right).symm⟩
          invFun := fun q ↦ ⟨(q.1.1, φ.totalHomeomorph q.1.2), by
            change φ.toFun.obj (E.right.anchor q.1.1) = (φ.totalHomeomorph q.1.2).right
            rw [← φ.objHomeomorph_right]
            exact congrArg φ.toFun.obj q.2⟩
          left_inv := fun ⟨⟨z, b⟩, hb⟩ ↦
            Subtype.ext (Prod.ext rfl (φ.totalHomeomorph.apply_symm_apply b))
          right_inv := fun ⟨⟨z, b⟩, hb⟩ ↦
            Subtype.ext (Prod.ext rfl (φ.totalHomeomorph.symm_apply_apply b))
          continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
            (φ.symm.totalHomeomorph.continuous.comp
              (continuous_snd.comp continuous_subtype_val))).subtype_mk _
          continuous_invFun := ((continuous_fst.comp continuous_subtype_val).prodMk
            (φ.totalHomeomorph.continuous.comp
              (continuous_snd.comp continuous_subtype_val))).subtype_mk _ }
      exact E.right_proper.comp pairHomeo.isProperMap
    left_anchor_right_smul := fun z b hzb ↦ E.left_anchor_right_smul z _ _
    right_anchor_left_smul := fun a z haz ↦
      congrArg φ.toFun.obj (E.right_anchor_left_smul a z haz)
    smul_comm := fun a z b haz hzb ↦ E.smul_comm a z _ haz _
    isOpenMap_left_anchor := E.isOpenMap_left_anchor
    bijective_left_quotient := by
      refine ⟨fun q₁ q₂ h ↦ ?_, fun u ↦ ?_⟩
      · induction q₁ using Quotient.inductionOn with | h z₁ =>
        induction q₂ using Quotient.inductionOn with | h z₂ =>
        apply Quotient.sound
        obtain ⟨b, hb, hact⟩ := (E.left_anchor_eq_iff z₁ z₂).mp h
        refine ⟨φ.totalHomeomorph b, ?_, ?_⟩
        · rw [← φ.objHomeomorph_right]; exact congrArg φ.toFun.obj hb
        · change E.right.smul z₁ (φ.symm.totalHomeomorph (φ.totalHomeomorph b)) _ = z₂
          have hinv : φ.symm.totalHomeomorph (φ.totalHomeomorph b) = b :=
            φ.totalHomeomorph.left_inv b
          simp only [hinv]; exact hact
      · obtain ⟨z, hz⟩ := E.surjective_left_anchor u
        exact ⟨Quotient.mk _ z, hz⟩
    isOpenMap_right_anchor := φ.objHomeomorph.isOpenMap.comp E.isOpenMap_right_anchor
    bijective_right_quotient := by
      refine ⟨fun q₁ q₂ h ↦ ?_, fun v ↦ ?_⟩
      · induction q₁ using Quotient.inductionOn with | h z₁ =>
        induction q₂ using Quotient.inductionOn with | h z₂ =>
        exact E.bijective_right_quotient.1 (φ.objHomeomorph.injective h)
      · obtain ⟨q, hq⟩ := E.bijective_right_quotient.2 (φ.symm.objHomeomorph v)
        refine ⟨q, ?_⟩
        induction q using Quotient.inductionOn with | h z =>
        change φ.toFun.obj (E.right.anchor z) = v
        have hq' : E.right.anchor z = φ.invFun.obj v := hq
        rw [hq']
        exact Functor.congr_obj φ.right_inv v }

end GroupoidEquivalence

/-- Two topological groupoids `G : Type u` and `H : Type v` are equivalent if there exists a
`(G, H)`-equivalence `Z : Type (max u v uG uH)`. -/
def EquivalentGroupoids.{u, v, uG, uH} (G : Type u) (H : Type v)
    [Category.{uG, u} G] [IsGroupoid G]
    [Category.{uH, v} H] [IsGroupoid H] [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)] : Prop :=
  ∃ (Z : Type (max u v uG uH)) (_ : TopologicalSpace Z), Nonempty (GroupoidEquivalence G H Z)

/-- Symmetry of `EquivalentGroupoids`. -/
theorem EquivalentGroupoids.symm.{u, v, uG, uH} {G : Type u} {H : Type v}
    [Category.{uG, u} G] [IsGroupoid G]
    [Category.{uH, v} H] [IsGroupoid H] [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    [TauCeti.IsTopologicalGroupoid G] [TauCeti.IsTopologicalGroupoid H]
    (h : EquivalentGroupoids G H) : EquivalentGroupoids H G := by
  obtain ⟨Z, tZ, ⟨E⟩⟩ := h
  exact ⟨Z, tZ, ⟨GroupoidEquivalence.symm E⟩⟩

/-- **Open-map transfer along groupoid equivalence** (Section 1 unnumbered Lemma, lines 447–478):
if `Z` is a `(G, H)`-equivalence between topological groupoids and `H` has open range and source
maps, then the source map of `G` is open. -/
theorem isOpenMap_source_of_equivalence {G H : Type*} [Category G] [IsGroupoid G]
    [Category H] [IsGroupoid H] [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    [TauCeti.IsTopologicalGroupoid H]
    (hsH : IsOpenMap (Quiver.Total.left : Quiver.Total H → H))
    {Z : Type*} [TopologicalSpace Z] (E : GroupoidEquivalence G H Z) :
    IsOpenMap (Quiver.Total.left : Quiver.Total G → G) := by
  have := E.t2Space
  rw [isOpenMap_iff_nhds_le]; intro a V hV
  let U : Set (Quiver.Total G) := Quiver.Total.left ⁻¹' V
  have hU : U ∈ 𝓝 a := hV
  by_contra hnot
  have hne_V : ∀ W ∈ 𝓝 a.left, (W ∩ Vᶜ).Nonempty := fun W hW ↦ by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hnot (Filter.mem_of_superset hW fun u hu ↦ by
      by_contra huV; exact Set.eq_empty_iff_forall_notMem.mp hemp u ⟨hu, huV⟩)
  let ℱ₀ : Filter G := 𝓝 a.left ⊓ Filter.principal Vᶜ
  have : ℱ₀.NeBot := Filter.inf_principal_neBot_iff.mpr hne_V
  obtain ⟨𝒰, h𝒰⟩ := Ultrafilter.exists_le ℱ₀
  have hu_lim : Tendsto id (𝒰 : Filter G) (𝓝 a.left) := h𝒰.trans inf_le_left
  obtain ⟨z, hz⟩ := E.surjective_left_anchor a.right
  let ainv : Quiver.Total G := ⟨a.right, a.left, inv a.hom⟩
  let z₀ : Z := E.left.smul ainv z hz.symm
  have hz₀ : E.left.anchor z₀ = a.left := E.left.anchor_smul ainv z hz.symm
  let q_lim : Tendsto (fun u ↦ E.leftQuotientHomeomorph.symm u) (𝒰 : Filter G)
      (𝓝 (E.leftQuotientHomeomorph.symm a.left)) :=
    (E.leftQuotientHomeomorph.symm.continuous.tendsto a.left).comp hu_lim
  have hq_z₀ : E.leftQuotientHomeomorph.symm a.left = Quotient.mk _ z₀ := by
    apply E.leftQuotientHomeomorph.injective
    simp only [Homeomorph.apply_symm_apply]; exact hz₀.symm
  rw [hq_z₀] at q_lim
  have hquot_open : IsOpenMap (Quotient.mk E.right.orbitSetoid) := by
    intro W hW
    rw [isOpen_coinduced, isOpen_iff_mem_nhds]
    intro w ⟨v, hvW, hv_rel⟩
    obtain ⟨b, hb, hact⟩ := Quotient.exact hv_rel
    let S : Set Z := { w' | ∃ c : Quiver.Total H, ∃ h : E.right.anchor w' = c.right,
      E.right.smul w' c h ∈ W }
    have hS_open : IsOpen S := by
      rw [isOpen_iff_mem_nhds]; intro w' ⟨c, hc, hw'W⟩
      let q₀ : RightActionPair H E.right.anchor := ⟨(w', c), hc⟩
      have hpre : E.right.act ⁻¹' W ∈ 𝓝 q₀ :=
        E.right.continuous_act.continuousAt.preimage_mem_nhds (hW.mem_nhds hw'W)
      rw [nhds_induced] at hpre
      obtain ⟨U₁₂, hU₁₂, hU₁₂_sub⟩ := Filter.mem_comap.mp hpre
      obtain ⟨O₁, hO₁, O₂, hO₂, hO₁₂⟩ := mem_nhds_prod_iff.mp hU₁₂
      have htH : IsOpenMap (Quiver.Total.right : Quiver.Total H → H) :=
        (TauCeti.IsTopologicalGroupoid.isOpenMap_source_iff_target H).mp hsH
      refine Filter.mem_of_superset (Filter.inter_mem hO₁
        (E.right.continuous_anchor.continuousAt.preimage_mem_nhds
          (hc ▸ htH.image_mem_nhds hO₂))) ?_
      rintro y ⟨hyO₁, d, hdO₂, hdy⟩
      exact ⟨d, hdy.symm, hU₁₂_sub (hO₁₂ (Set.mk_mem_prod hyO₁ hdO₂))⟩
    have hwS : w ∈ S := by
      subst hact
      exact ⟨⟨b.right, b.left, inv b.hom⟩, E.right.anchor_smul v b hb,
        by rw [E.right.smul_inv_smul]; exact hvW⟩
    refine Filter.mem_of_superset (hS_open.mem_nhds hwS) ?_
    rintro w' ⟨c, hc, hw'W⟩
    exact ⟨E.right.smul w' c hc, hw'W,
      @Quotient.sound Z E.right.orbitSetoid _ _
        ⟨⟨c.right, c.left, inv c.hom⟩, E.right.anchor_smul w' c hc,
          E.right.smul_inv_smul w' c hc⟩⟩
  have hnhds_le : 𝓝 (Quotient.mk E.right.orbitSetoid z₀) ≤
      Filter.map (Quotient.mk E.right.orbitSetoid) (𝓝 z₀) :=
    isOpenMap_iff_nhds_le.mp hquot_open z₀
  let 𝒢₀ : Filter Z :=
    𝓝 z₀ ⊓ Filter.comap (Quotient.mk E.right.orbitSetoid)
      (Filter.map E.leftQuotientHomeomorph.symm 𝒰)
  have : 𝒢₀.NeBot := by
    rw [Filter.neBot_iff]; intro hemp
    obtain ⟨A, hAW, B, hBV, hAB⟩ := Filter.inf_eq_bot_iff.mp hemp
    obtain ⟨S₂, hS₂U, hS₂B⟩ := Filter.mem_comap.mp hBV
    have h1 : Quotient.mk E.right.orbitSetoid '' A ∈
        Filter.map E.leftQuotientHomeomorph.symm 𝒰 := q_lim (hnhds_le (Filter.image_mem_map hAW))
    obtain ⟨q, ⟨w, hwA, rfl⟩, hqS₂⟩ :=
      Filter.NeBot.nonempty_of_mem inferInstance (Filter.inter_mem h1 hS₂U)
    have hmem : w ∈ A ∩ B := ⟨hwA, hS₂B hqS₂⟩
    rw [hAB] at hmem; exact hmem
  obtain ⟨𝒱, h𝒱⟩ := Ultrafilter.exists_le 𝒢₀
  have hz_lim : Tendsto id (𝒱 : Filter Z) (𝓝 z₀) := h𝒱.trans inf_le_left
  have hq_eq : Filter.map (Quotient.mk E.right.orbitSetoid) 𝒱 =
      Filter.map E.leftQuotientHomeomorph.symm 𝒰 :=
    Ultrafilter.unique (𝒰.map E.leftQuotientHomeomorph.symm)
      (Filter.map_le_iff_le_comap.mpr (h𝒱.trans inf_le_right))
  have hrz_eq : E.right.anchor z₀ = E.right.anchor z :=
    E.right_anchor_left_smul ainv z hz.symm
  have hright_lim : Tendsto E.right.anchor (𝒱 : Filter Z) (𝓝 (E.right.anchor z)) :=
    hrz_eq ▸ (E.right.continuous_anchor.tendsto z₀).comp hz_lim
  let 𝒲₀ : Filter Z := 𝓝 z ⊓ Filter.comap E.right.anchor (Filter.map E.right.anchor 𝒱)
  have : 𝒲₀.NeBot := by
    rw [Filter.neBot_iff]; intro hemp
    obtain ⟨A, hAW, B, hBV, hAB⟩ := Filter.inf_eq_bot_iff.mp hemp
    obtain ⟨S₂, hS₂V, hS₂B⟩ := Filter.mem_comap.mp hBV
    have h1 : E.right.anchor '' A ∈ Filter.map E.right.anchor 𝒱 :=
      hright_lim (isOpenMap_iff_nhds_le.mp E.isOpenMap_right_anchor z (Filter.image_mem_map hAW))
    have h1_ne : (Filter.map E.right.anchor (𝒱 : Filter Z)).NeBot := inferInstance
    obtain ⟨u, ⟨w, hwA, rfl⟩, huS₂⟩ :=
      Filter.NeBot.nonempty_of_mem h1_ne (Filter.inter_mem h1 hS₂V)
    have hmem : w ∈ A ∩ B := ⟨hwA, hS₂B huS₂⟩
    rw [hAB] at hmem; exact hmem
  obtain ⟨𝒲, h𝒲⟩ := Ultrafilter.exists_le 𝒲₀
  have hw_lim : Tendsto id (𝒲 : Filter Z) (𝓝 z) := h𝒲.trans inf_le_left
  have hs_eq : Filter.map E.right.anchor 𝒲 = Filter.map E.right.anchor 𝒱 :=
    Ultrafilter.unique (𝒱.map E.right.anchor)
      (Filter.map_le_iff_le_comap.mpr (h𝒲.trans inf_le_right))
  let FP := { p : Z × Z // E.right.anchor p.1 = E.right.anchor p.2 }
  let ℱ_fp : Filter FP :=
    Filter.comap (fun p : FP ↦ p.1.1) 𝒲 ⊓ Filter.comap (fun p : FP ↦ p.1.2) 𝒱
  have : ℱ_fp.NeBot := by
    rw [Filter.neBot_iff]; intro hemp
    obtain ⟨A, hAW, B, hBV, hAB⟩ := Filter.inf_eq_bot_iff.mp hemp
    obtain ⟨S₁, hS₁W, hS₁A⟩ := Filter.mem_comap.mp hAW
    obtain ⟨S₂, hS₂V, hS₂B⟩ := Filter.mem_comap.mp hBV
    have h1 : E.right.anchor '' S₁ ∈ Filter.map E.right.anchor 𝒲 := Filter.image_mem_map hS₁W
    have h2 : E.right.anchor '' S₂ ∈ Filter.map E.right.anchor 𝒱 := Filter.image_mem_map hS₂V
    rw [hs_eq] at h1
    obtain ⟨u, ⟨w, hwS₁, rfl⟩, ⟨v, hvS₂, hvw⟩⟩ :=
      Filter.NeBot.nonempty_of_mem inferInstance (Filter.inter_mem h1 h2)
    have hmem : (⟨(w, v), hvw.symm⟩ : FP) ∈ A ∩ B := ⟨hS₁A hwS₁, hS₂B hvS₂⟩
    rw [hAB] at hmem; exact hmem
  obtain ⟨𝒰_fp, h𝒰_fp⟩ := Ultrafilter.exists_le ℱ_fp
  have hp1 : Tendsto (fun p : FP ↦ p.1.1) (𝒰_fp : Filter FP) (𝓝 z) :=
    hw_lim.comp (Filter.tendsto_comap.mono_left (h𝒰_fp.trans inf_le_left))
  have hp2 : Tendsto (fun p : FP ↦ p.1.2) (𝒰_fp : Filter FP) (𝓝 z₀) :=
    hz_lim.comp (Filter.tendsto_comap.mono_left (h𝒰_fp.trans inf_le_right))
  let toOrb : FP → { pair : Z × Z // E.left.orbitSetoid pair.1 pair.2 } := fun p ↦
    ⟨p.1, (E.right_anchor_eq_iff p.1.1 p.1.2).mp p.2⟩
  have htoOrb : Continuous toOrb := continuous_induced_rng.mpr continuous_subtype_val
  let γ : FP → Quiver.Total G := fun p ↦ E.left.trans (toOrb p)
  have hγ_cont : Continuous γ :=
    (E.left.continuous_trans E.left_free E.left_proper).comp htoOrb
  have hγ_lim : Tendsto γ (𝒰_fp : Filter FP) (𝓝 a) := by
    have hlim0 : Tendsto γ (𝒰_fp : Filter FP) (𝓝 (E.left.trans ⟨(z, z₀),
        (E.right_anchor_eq_iff z z₀).mp hrz_eq.symm⟩)) :=
      ((E.left.continuous_trans E.left_free E.left_proper).tendsto _).comp
        (tendsto_subtype_rng.mpr (hp1.prodMk_nhds hp2))
    have hγ₀ : E.left.trans ⟨(z, z₀), (E.right_anchor_eq_iff z z₀).mp hrz_eq.symm⟩ = a := by
      apply (E.left.trans_unique E.left_free _ a hz₀.symm _).symm
      have hcomp := E.left.comp_act ainv a z rfl hz.symm
      have hid : ainv.comp a rfl = ⟨E.left.anchor z, E.left.anchor z, 𝟙 (E.left.anchor z)⟩ := by
        obtain ⟨x, y, f⟩ := a; dsimp only at hz; subst hz; simp [ainv, Quiver.Total.comp_def]
      change E.left.act ⟨(a, E.left.act ⟨(ainv, z), hz.symm⟩), _⟩ = z
      rw [← hcomp]; simp only [hid]; exact E.left.one_act z
    rwa [hγ₀] at hlim0
  have hγU : U ∈ Filter.map γ 𝒰_fp := hγ_lim hU
  have hleftV : V ∈ Filter.map (Quiver.Total.left ∘ γ) 𝒰_fp := hγU
  have hleft_eq : (Quiver.Total.left : Quiver.Total G → G) ∘ γ =
      E.left.anchor ∘ (fun p : FP ↦ p.1.2) := by
    funext p; exact E.left.trans_left (toOrb p)
  rw [hleft_eq, ← Filter.map_map] at hleftV
  have hp2_eq : Filter.map (fun p : FP ↦ p.1.2) 𝒰_fp = 𝒱 :=
    Ultrafilter.unique 𝒱
      (Filter.map_le_iff_le_comap.mpr (h𝒰_fp.trans inf_le_right))
  rw [hp2_eq] at hleftV
  have hanc_eq : Filter.map E.left.anchor 𝒱 = 𝒰 := by
    have : E.left.anchor = E.leftQuotientHomeomorph ∘ Quotient.mk E.right.orbitSetoid := by
      funext w; rfl
    rw [this, ← Filter.map_map, hq_eq, Filter.map_map]
    have hcomp_id : ⇑E.leftQuotientHomeomorph ∘ ⇑E.leftQuotientHomeomorph.symm = id := by
      funext u; exact E.leftQuotientHomeomorph.apply_symm_apply u
    rw [hcomp_id, Filter.map_id]
  rw [hanc_eq] at hleftV
  exact Filter.empty_notMem (𝒰 : Filter G) (by
    have hVc : Vᶜ ∈ (𝒰 : Filter G) := h𝒰 (Filter.mem_inf_of_right (Filter.mem_principal_self Vᶜ))
    have := Filter.inter_mem hleftV hVc
    rwa [Set.inter_compl_self] at this)

/-- If `Z` is a `(G, H)`-equivalence between topological groupoids and `H` has open range and
source maps, then the range (target) map of `G` is open. -/
theorem isOpenMap_target_of_equivalence {G H : Type*} [Category G] [IsGroupoid G]
    [Category H] [IsGroupoid H] [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    [TauCeti.IsTopologicalGroupoid G] [TauCeti.IsTopologicalGroupoid H]
    (hsH : IsOpenMap (Quiver.Total.left : Quiver.Total H → H))
    {Z : Type*} [TopologicalSpace Z] (E : GroupoidEquivalence G H Z) :
    IsOpenMap (Quiver.Total.right : Quiver.Total G → G) :=
  (TauCeti.IsTopologicalGroupoid.isOpenMap_source_iff_target G).mp
    (isOpenMap_source_of_equivalence hsH E)

/-- **Section 1 Lemma (`main.tex:447–451`)**: if `G` and `H` are equivalent locally compact
Hausdorff topological groupoids and `H` has open range and source maps, then `G` also has open
range and source maps (`IsOpenGroupoid G`). -/
theorem isOpenGroupoid_of_equivalence {G H : Type*} [Category G] [IsGroupoid G]
    [Category H] [IsGroupoid H] [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    [TauCeti.IsTopologicalGroupoid G] [LocallyCompactSpace (Quiver.Total G)]
    [T2Space (Quiver.Total G)] [IsOpenGroupoid H]
    (heq : EquivalentGroupoids G H) : IsOpenGroupoid G := by
  obtain ⟨Z, tZ, ⟨E⟩⟩ := heq
  exact IsOpenGroupoid.of_isOpenMap_source
    (isOpenMap_source_of_equivalence (IsOpenGroupoid.isOpenMap_source (G := H)) E)

end Papers.arxiv_2203_15620
