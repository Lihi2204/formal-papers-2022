module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel W. van Wyk and Dana P. Williams,
"Properties preserved by groupoid equivalence", arXiv:2203.15620 (v1),
https://arxiv.org/abs/2203.15620. Original paper copyright (c) 2022 Daniel W. van Wyk and
Dana P. Williams, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2203_15620.Actions
public import Mathlib.Analysis.Complex.Circle

/-!
# Groupoid Twists and Circle-Action Quotient Groupoids

This module formalizes the first part of Section 6 (`\label{sec:t-groupoids}`,
`main.tex:1374–1421`) of van Wyk and Williams (*Properties preserved by groupoid equivalence*,
`arXiv:2203.15620v1`):

1. **Groupoid twists (`\eqref{eq:50}`–`\eqref{eq:51}`)**: `GroupoidTwist G E` formalizes central
   circle groupoid extensions `G^{(0)} × 𝕋 → E → G`, together with the induced free continuous left
   `Circle`-action `GroupoidTwist.totalSMul` on `Quiver.Total E`, characterization of `j`-fibers as
   `Circle`-orbits (`GroupoidTwist.mapTotal_eq_iff`), and pullback along topological groupoid
   isomorphisms (`GroupoidTwist.pullbackOfIso`).
2. **Circle-action quotient groupoids (`\label{lem-muhwil}`)**: `CompatibleCircleAction E` and
   `CircleGroupoidQuotient E` construct the locally compact Hausdorff open quotient groupoid
   `𝕋 \ E` (`CircleGroupoidQuotient.instIsOpenGroupoid`, `CircleGroupoidQuotient.isOpenGroupoid`)
   and realize `E` as a groupoid twist over `CircleGroupoidQuotient E`
   (`GroupoidTwist.ofFreeCircleAction`).

Twist equivalences and quotient groupoid equivalences are formalized in
`Papers.arxiv_2203_15620.TwistEquivalence`, and the imprimitivity twist construction is
formalized in `Papers.arxiv_2203_15620.ImprimitivityTwist`.

## Main declarations

- `Papers.arxiv_2203_15620.GroupoidTwist`, `Papers.arxiv_2203_15620.GroupoidTwist.totalSMul`,
  `Papers.arxiv_2203_15620.GroupoidTwist.pullbackOfIso`: central groupoid extensions by `Circle`,
  induced principal `Circle`-action on total arrows, and isomorphism pullback.
- `Papers.arxiv_2203_15620.CompatibleCircleAction`,
  `Papers.arxiv_2203_15620.CircleGroupoidQuotient`,
  `Papers.arxiv_2203_15620.CircleGroupoidQuotient.instIsOpenGroupoid`,
  `Papers.arxiv_2203_15620.GroupoidTwist.ofFreeCircleAction`: free compatible `Circle`-actions on
  groupoids and their orbit quotient twists.

## Source correspondence

- `\eqref{eq:50}`–`\eqref{eq:51}` (`main.tex:1380–1399`):
  `Papers.arxiv_2203_15620.GroupoidTwist`, `Papers.arxiv_2203_15620.GroupoidTwist.totalSMul`.
- `\label{lem-muhwil}` (`main.tex:1405–1420`):
  `Papers.arxiv_2203_15620.CompatibleCircleAction`,
  `Papers.arxiv_2203_15620.CircleGroupoidQuotient`,
  `Papers.arxiv_2203_15620.CircleGroupoidQuotient.isOpenGroupoid`,
  `Papers.arxiv_2203_15620.GroupoidTwist.ofFreeCircleAction`.
-/

@[expose] public section

namespace Papers.arxiv_2203_15620

open CategoryTheory Filter Function Set Topology

/-! ### 1. Total-Arrow and Topological Quotient Helpers -/

section Helpers

private lemma total_id_comp {C : Type*} [Category C] (a : Quiver.Total C) :
    (⟨a.left, a.left, 𝟙 a.left⟩ : Quiver.Total C).comp a rfl = a := by
  rcases a with ⟨x, y, f⟩; rw [Quiver.Total.comp_def]; simp

private lemma total_comp_id {C : Type*} [Category C] (a : Quiver.Total C) :
    a.comp ⟨a.right, a.right, 𝟙 a.right⟩ rfl = a := by
  rcases a with ⟨x, y, f⟩; rw [Quiver.Total.comp_def]; simp

private lemma total_comp_assoc {C : Type*} [Category C] (a b c : Quiver.Total C)
    (hab : a.right = b.left) (hbc : b.right = c.left) :
    (a.comp b hab).comp c ((Quiver.Total.comp_right a b hab).trans hbc) =
      a.comp (b.comp c hbc) (hab.trans (Quiver.Total.comp_left b c hbc).symm) := by
  rcases a with ⟨x, y, f⟩; rcases b with ⟨y', z, g⟩; rcases c with ⟨z', w, h⟩
  dsimp only at hab hbc; subst hab hbc
  simp only [Quiver.Total.comp_def, eqToHom_refl, Category.id_comp, Category.assoc]

/-- Product of two open quotient maps restricts to an open quotient map between compatible fibered
subtypes. -/
theorem isOpenQuotientMap_fiberPair {A B C D : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D] {f₁ : A → C} {f₂ : B → D}
    (hf₁ : IsOpenQuotientMap f₁) (hf₂ : IsOpenQuotientMap f₂)
    {p₁ : A → B → Prop} {p₂ : C → D → Prop}
    (hiff : ∀ a b, p₁ a b ↔ p₂ (f₁ a) (f₂ b)) :
    IsOpenQuotientMap (fun q : { q : A × B // p₁ q.1 q.2 } ↦
      (⟨(f₁ q.1.1, f₂ q.1.2), (hiff q.1.1 q.1.2).mp q.2⟩ : { q : C × D // p₂ q.1 q.2 })) := by
  refine ⟨fun ⟨⟨c, d⟩, hcd⟩ ↦ ?_,
    ((hf₁.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (hf₂.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _,
    fun U hU ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := hf₁.surjective c
    obtain ⟨b, rfl⟩ := hf₂.surjective d
    exact ⟨⟨(a, b), (hiff a b).mpr hcd⟩, rfl⟩
  · rw [isOpen_iff_mem_nhds]
    rintro ⟨⟨c, d⟩, hcd⟩ ⟨⟨⟨a, b⟩, hab⟩, haU, hmk⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg Subtype.val hmk)
    obtain ⟨W, hW, hWU⟩ := Filter.mem_comap.mp
      (nhds_induced (Subtype.val : { q : A × B // p₁ q.1 q.2 } → _) ⟨(a, b), hab⟩ ▸
        (hU.mem_nhds haU))
    obtain ⟨W₁, hW₁, W₂, hW₂, hW₁₂⟩ := mem_nhds_prod_iff.mp hW
    rw [nhds_induced, nhds_prod_eq]
    refine Filter.mem_of_superset (Filter.preimage_mem_comap
      (Filter.prod_mem_prod (hf₁.isOpenMap.image_mem_nhds hW₁)
        (hf₂.isOpenMap.image_mem_nhds hW₂))) ?_
    rintro ⟨⟨c', d'⟩, hcd'⟩ ⟨⟨a', ha'W₁, rfl⟩, ⟨b', hb'W₂, rfl⟩⟩
    exact ⟨⟨(a', b'), (hiff a' b').mpr hcd'⟩, hWU (hW₁₂ ⟨ha'W₁, hb'W₂⟩), rfl⟩

/-- For a continuous action of `Circle` on `X`, the orbit projection is an open quotient map. -/
theorem circleOrbit_isOpenQuotientMap {X : Type*} [TopologicalSpace X]
    [MulAction Circle X] [ContinuousSMul Circle X] :
    IsOpenQuotientMap (Quotient.mk (MulAction.orbitRel Circle X)) := by
  refine ⟨Quotient.mk_surjective, continuous_quotient_mk', fun U hU ↦ ?_⟩
  let s := MulAction.orbitRel Circle X
  change IsOpen ((Quotient.mk s) ⁻¹' (Quotient.mk s '' U))
  have hpre : (Quotient.mk s) ⁻¹' (Quotient.mk s '' U) =
      ⋃ t : Circle, (fun x : X ↦ t⁻¹ • x) ⁻¹' U := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Quotient.eq, s, MulAction.orbitRel_apply,
      MulAction.mem_orbit_iff, Set.mem_iUnion]
    exact ⟨fun ⟨y, hyU, t, hty⟩ ↦ ⟨t⁻¹, by simpa only [inv_inv, hty] using hyU⟩,
      fun ⟨t, htx⟩ ↦ ⟨t⁻¹ • x, htx, t⁻¹, rfl⟩⟩
  rw [hpre]
  exact isOpen_iUnion fun t ↦ hU.preimage (continuous_const_smul t⁻¹)

private theorem circleOrbit_isClosed_graph {X : Type*} [TopologicalSpace X] [T2Space X]
    [MulAction Circle X] [ContinuousSMul Circle X] :
    IsClosed { p : X × X | MulAction.orbitRel Circle X p.1 p.2 } := by
  let Φ : Circle × X → X × X := fun q ↦ (q.1 • q.2, q.2)
  have hΦ_prop : IsProperMap Φ := by
    rw [isProperMap_iff_ultrafilter]
    refine ⟨continuous_smul.prodMk continuous_snd, ?_⟩
    rintro 𝒰 ⟨x₁, x₂⟩ hlim
    have hx₁ : Tendsto (fun q : Circle × X ↦ q.1 • q.2) (𝒰 : Filter _) (𝓝 x₁) :=
      continuous_fst.tendsto (x₁, x₂) |>.comp hlim
    have hx₂ : Tendsto (fun q : Circle × X ↦ q.2) (𝒰 : Filter _) (𝓝 x₂) :=
      continuous_snd.tendsto (x₁, x₂) |>.comp hlim
    obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.ultrafilter_le_nhds
      (𝒰.map Prod.fst) (Filter.le_principal_iff.mpr Filter.univ_mem)
    have ht₀' : Tendsto (fun q : Circle × X ↦ q.1) (𝒰 : Filter _) (𝓝 t₀) := ht₀
    refine ⟨(t₀, x₂), ?_, ht₀'.prodMk_nhds hx₂⟩
    exact Prod.ext (tendsto_nhds_unique ((continuous_smul.tendsto (t₀, x₂)).comp
      (ht₀'.prodMk_nhds hx₂)) hx₁) rfl
  have hrange : Set.range Φ = { p : X × X | MulAction.orbitRel Circle X p.1 p.2 } := by
    ext ⟨x₁, x₂⟩
    simp only [Set.mem_range, Prod.exists, Φ, Prod.mk.injEq, Set.mem_ofPred_eq,
      MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    exact ⟨fun ⟨t, x, htx, hx⟩ ↦ ⟨t, hx ▸ htx⟩, fun ⟨t, htx⟩ ↦ ⟨t, x₂, htx, rfl⟩⟩
  rw [← hrange]
  exact hΦ_prop.isClosedMap.isClosed_range

/-- Orbit quotient of a Hausdorff space by a continuous `Circle`-action is Hausdorff. -/
theorem circleOrbit_t2Space {X : Type*} [TopologicalSpace X] [T2Space X]
    [MulAction Circle X] [ContinuousSMul Circle X] :
    T2Space (Quotient (MulAction.orbitRel Circle X)) := by
  let s := MulAction.orbitRel Circle X
  have hpre : Prod.map (Quotient.mk s) (Quotient.mk s) ⁻¹'
      Set.diagonal (Quotient s) = { p : X × X | s p.1 p.2 } :=
    Set.ext fun ⟨_, _⟩ ↦ Quotient.eq
  have hdiag : IsClosed (Set.diagonal (Quotient s)) :=
    ((circleOrbit_isOpenQuotientMap (X := X)).prodMap
      (circleOrbit_isOpenQuotientMap (X := X))).isQuotientMap.isClosed_preimage.mp
      (hpre.symm ▸ circleOrbit_isClosed_graph)
  exact ⟨fun {q₁ q₂} hne ↦ by
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ :=
      isOpen_prod_iff.mp hdiag.isOpen_compl q₁ q₂ hne
    exact ⟨U, V, hU, hV, hxU, hyV, Set.disjoint_left.mpr fun z hzU hzV ↦
      hUV (Set.mk_mem_prod hzU hzV) rfl⟩⟩

/-- Orbit quotient of a locally compact Hausdorff space by a continuous `Circle`-action is locally
compact. -/
theorem circleOrbit_locallyCompactSpace {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [MulAction Circle X] [ContinuousSMul Circle X] :
    LocallyCompactSpace (Quotient (MulAction.orbitRel Circle X)) := by
  let s := MulAction.orbitRel Circle X
  refine ⟨fun q N hN ↦ ?_⟩
  induction q using Quotient.inductionOn with | h x =>
  obtain ⟨K, _, hK_mem⟩ := exists_compact_mem_nhds x
  obtain ⟨L, ⟨hL_mem, hL_comp⟩, hL_sub⟩ := (compact_basis_nhds x).mem_iff.mp
    (Filter.inter_mem hK_mem ((continuous_quotient_mk'.tendsto x) hN))
  exact ⟨Quotient.mk s '' L,
    (circleOrbit_isOpenQuotientMap (X := X)).isOpenMap.image_mem_nhds hL_mem,
    Set.image_subset_iff.mpr fun y hy ↦ (hL_sub hy).2, hL_comp.image continuous_quotient_mk'⟩

end Helpers

/-! ### 2. Groupoid Twists (`\eqref{eq:50}`–`\eqref{eq:51}`) -/

/-- A groupoid twist `E` over `G` (`\eqref{eq:50}`–`\eqref{eq:51}`, `main.tex:1379–1399`): a
central groupoid extension `G^{(0)} × 𝕋 → E → G` given by a topological embedding `ι` onto the
kernel of an open continuous surjection `j : E ⥤ G` restricting to a homeomorphism on unit
spaces, such that `ι(s(e), t) ≫ e = e ≫ ι(r(e), t)` for all `e ∈ E` and `t ∈ 𝕋`. -/
structure GroupoidTwist (G : Type*) (E : Type*)
    [Category G] [IsGroupoid G] [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    [Category E] [IsGroupoid E] [TopologicalSpace E] [TopologicalSpace (Quiver.Total E)] where
  /-- Inclusion `ι : G^{(0)} × 𝕋 → E^{(1)}` of the central circle bundle. -/
  ι : G × Circle → Quiver.Total E
  /-- Projection functor `j : E ⥤ G`. -/
  j : E ⥤ G
  /-- Continuity of `j` on objects and total arrows. -/
  continuous_j : j.IsTopologicallyContinuous
  /-- Homeomorphism `E^{(0)} ≃ₜ G^{(0)}` induced by `j`. -/
  jObjHomeomorph : E ≃ₜ G
  /-- `jObjHomeomorph` agrees with `j.obj`. -/
  jObjHomeomorph_apply : ∀ x : E, jObjHomeomorph x = j.obj x
  /-- Openness of `j` on total arrows. -/
  isOpenMap_j_mapTotal : IsOpenMap j.toPrefunctor.mapTotal
  /-- Surjectivity of `j` on total arrows. -/
  surjective_j_mapTotal : Function.Surjective j.toPrefunctor.mapTotal
  /-- `ι` is a topological embedding onto the kernel of `j`. -/
  isEmbedding_ι : Topology.IsEmbedding ι
  /-- Exactness `\eqref{eq:50}`: the image of `ι` equals the kernel `{ e ∈ E | j(e) ∈ G^{(0)} }`. -/
  range_ι : Set.range ι = { e : Quiver.Total E |
    ∃ h : (j.toPrefunctor.mapTotal e).left = (j.toPrefunctor.mapTotal e).right,
      (j.toPrefunctor.mapTotal e).hom = eqToHom h }
  /-- Source of `ι (u, t)` is the object of `E` over `u`. -/
  ι_left : ∀ (u : G) (t : Circle), (ι (u, t)).left = jObjHomeomorph.symm u
  /-- Target of `ι (u, t)` is the object of `E` over `u`. -/
  ι_right : ∀ (u : G) (t : Circle), (ι (u, t)).right = jObjHomeomorph.symm u
  /-- Unit law `ι (u, 1) = 1_u`. -/
  ι_one : ∀ u : G,
    ι (u, 1) = ⟨jObjHomeomorph.symm u, jObjHomeomorph.symm u, 𝟙 (jObjHomeomorph.symm u)⟩
  /-- Multiplicativity `ι (u, t₁ * t₂) = ι (u, t₁) ≫ ι (u, t₂)`. -/
  ι_mul : ∀ (u : G) (t₁ t₂ : Circle),
    ι (u, t₁ * t₂) = (ι (u, t₁)).comp (ι (u, t₂))
      ((ι_right u t₁).trans (ι_left u t₂).symm)
  /-- Centrality `\eqref{eq:51}`: `ι(s(e), t) ≫ e = e ≫ ι(r(e), t)`. -/
  central : ∀ (e : Quiver.Total E) (t : Circle),
    (ι (j.obj e.left, t)).comp e
      ((ι_right (j.obj e.left) t).trans
        ((congrArg jObjHomeomorph.symm (jObjHomeomorph_apply e.left).symm).trans
          (jObjHomeomorph.symm_apply_apply e.left))) =
    e.comp (ι (j.obj e.right, t))
      (((congrArg jObjHomeomorph.symm (jObjHomeomorph_apply e.right).symm).trans
        (jObjHomeomorph.symm_apply_apply e.right)).symm.trans (ι_left (j.obj e.right) t).symm)

namespace GroupoidTwist

section Basic

variable {G E : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)] [Category E] [IsGroupoid E]
  [TopologicalSpace E] [TopologicalSpace (Quiver.Total E)] (T : GroupoidTwist G E)

/-- `T.j.obj` is injective on unit spaces. -/
theorem j_obj_injective {x y : E} (h : T.j.obj x = T.j.obj y) : x = y :=
  T.jObjHomeomorph.injective
    ((T.jObjHomeomorph_apply x).trans (h.trans (T.jObjHomeomorph_apply y).symm))

@[simp]
theorem jObjHomeomorph_symm_j_obj (x : E) : T.jObjHomeomorph.symm (T.j.obj x) = x := by
  rw [← T.jObjHomeomorph_apply x]; exact T.jObjHomeomorph.symm_apply_apply x

@[simp]
theorem ι_left_j_obj (x : E) (t : Circle) : (T.ι (T.j.obj x, t)).left = x :=
  (T.ι_left (T.j.obj x) t).trans (T.jObjHomeomorph_symm_j_obj x)

@[simp]
theorem ι_right_j_obj (x : E) (t : Circle) : (T.ι (T.j.obj x, t)).right = x :=
  (T.ι_right (T.j.obj x) t).trans (T.jObjHomeomorph_symm_j_obj x)

@[simp]
theorem ι_j_obj_one (x : E) : T.ι (T.j.obj x, 1) = ⟨x, x, 𝟙 x⟩ := by
  rw [T.ι_one]
  generalize h : T.jObjHomeomorph.symm (T.j.obj x) = y
  have hy : y = x := h.symm.trans (T.jObjHomeomorph_symm_j_obj x)
  subst hy; rfl

/-- Inversion of central circle elements satisfies `(ι (u, t))⁻¹ = ι (u, t⁻¹)`. -/
theorem ι_inv_eq (u : G) (t : Circle) :
    (⟨(T.ι (u, t)).right, (T.ι (u, t)).left, inv (T.ι (u, t)).hom⟩ : Quiver.Total E) =
      T.ι (u, t⁻¹) := by
  have h1 : (T.ι (u, t)).comp (T.ι (u, t⁻¹)) ((T.ι_right u t).trans (T.ι_left u t⁻¹).symm) =
      ⟨T.jObjHomeomorph.symm u, T.jObjHomeomorph.symm u, 𝟙 (T.jObjHomeomorph.symm u)⟩ :=
    (T.ι_mul u t t⁻¹).symm.trans (by rw [mul_inv_cancel, T.ι_one])
  have h2 : (⟨(T.ι (u, t)).right, (T.ι (u, t)).left, inv (T.ι (u, t)).hom⟩ : Quiver.Total E).comp
        ((T.ι (u, t)).comp (T.ι (u, t⁻¹)) ((T.ι_right u t).trans (T.ι_left u t⁻¹).symm))
        (Quiver.Total.comp_left _ _ _).symm =
      (⟨(T.ι (u, t)).right, (T.ι (u, t)).left, inv (T.ι (u, t)).hom⟩ : Quiver.Total E).comp
        ⟨T.jObjHomeomorph.symm u, T.jObjHomeomorph.symm u, 𝟙 (T.jObjHomeomorph.symm u)⟩
        (T.ι_left u t) :=
    Quiver.Total.comp_congr rfl h1 _ _
  rw [Quiver.Total.inv_comp_comp] at h2
  obtain ⟨x, y, f, hk⟩ : ∃ x y f, T.ι (u, t) = ⟨x, y, f⟩ := ⟨_, _, _, rfl⟩
  have hx : x = T.jObjHomeomorph.symm u :=
    (congrArg Quiver.Total.left hk).symm.trans (T.ι_left u t)
  have hy : y = T.jObjHomeomorph.symm u :=
    (congrArg Quiver.Total.right hk).symm.trans (T.ι_right u t)
  subst hx hy
  have hinv_k : (⟨(T.ι (u, t)).right, (T.ι (u, t)).left, inv (T.ι (u, t)).hom⟩ :
      Quiver.Total E) = ⟨T.jObjHomeomorph.symm u, T.jObjHomeomorph.symm u, inv f⟩ :=
    congrArg (fun k : Quiver.Total E ↦ (⟨k.right, k.left, inv k.hom⟩ : Quiver.Total E)) hk
  exact (h2.trans ((Quiver.Total.comp_congr hinv_k rfl (T.ι_left u t) rfl).trans
    ((total_comp_id _).trans hinv_k.symm))).symm

/-- Left `Circle`-action on `Quiver.Total E` induced by a twist:
`t • e = e ≫ ι(r(e), t) = ι(s(e), t) ≫ e` (`main.tex:1398`). -/
def totalSMul (t : Circle) (e : Quiver.Total E) : Quiver.Total E :=
  e.comp (T.ι (T.j.obj e.right, t)) (T.ι_left_j_obj e.right t).symm

theorem totalSMul_def (t : Circle) (e : Quiver.Total E) :
    T.totalSMul t e = e.comp (T.ι (T.j.obj e.right, t)) (T.ι_left_j_obj e.right t).symm := rfl

/-- Centrality rewrite `T.totalSMul t e = ι(s(e), t) ≫ e`. -/
theorem totalSMul_eq_left_comp (t : Circle) (e : Quiver.Total E) :
    T.totalSMul t e = (T.ι (T.j.obj e.left, t)).comp e (T.ι_right_j_obj e.left t) :=
  (T.central e t).symm

@[simp]
theorem totalSMul_left (t : Circle) (e : Quiver.Total E) : (T.totalSMul t e).left = e.left :=
  Quiver.Total.comp_left _ _ _

@[simp]
theorem totalSMul_right (t : Circle) (e : Quiver.Total E) : (T.totalSMul t e).right = e.right :=
  (Quiver.Total.comp_right _ _ _).trans (T.ι_right_j_obj e.right t)

@[simp]
theorem one_totalSMul (e : Quiver.Total E) : T.totalSMul 1 e = e :=
  (Quiver.Total.comp_congr rfl (T.ι_j_obj_one e.right) _ rfl).trans (total_comp_id e)

/-- Multiplicativity of the induced `Circle`-action on `Quiver.Total E`. -/
theorem mul_totalSMul (t₁ t₂ : Circle) (e : Quiver.Total E) :
    T.totalSMul (t₁ * t₂) e = T.totalSMul t₁ (T.totalSMul t₂ e) := by
  rw [mul_comm t₁ t₂]
  have hstep1 := Quiver.Total.comp_congr (rfl : e = e) (T.ι_mul (T.j.obj e.right) t₂ t₁)
    (T.ι_left_j_obj e.right (t₂ * t₁)).symm
    ((T.ι_left_j_obj e.right t₂).symm.trans (Quiver.Total.comp_left _ _ _).symm)
  have hstep2 := (total_comp_assoc e (T.ι (T.j.obj e.right, t₂)) (T.ι (T.j.obj e.right, t₁))
    (T.ι_left_j_obj e.right t₂).symm ((T.ι_right _ t₂).trans (T.ι_left _ t₁).symm)).symm
  refine hstep1.trans (hstep2.trans ?_)
  exact Quiver.Total.comp_congr
    (rfl : e.comp (T.ι (T.j.obj e.right, t₂)) (T.ι_left_j_obj e.right t₂).symm = _)
    (congrArg (fun x ↦ T.ι (T.j.obj x, t₁)) (T.totalSMul_right t₂ e).symm) _ _

/-- Continuity of the induced `Circle`-action `(t, e) ↦ T.totalSMul t e`. -/
theorem continuous_totalSMul [TauCeti.IsTopologicalGroupoid E] :
    Continuous (fun p : Circle × Quiver.Total E ↦ T.totalSMul p.1 p.2) := by
  let pairFn : Circle × Quiver.Total E →
      { q : Quiver.Total E × Quiver.Total E // q.1.right = q.2.left } := fun p ↦
    ⟨(p.2, T.ι (T.j.obj p.2.right, p.1)), (T.ι_left_j_obj p.2.right p.1).symm⟩
  have hpair : Continuous pairFn :=
    (continuous_snd.prodMk (T.isEmbedding_ι.continuous.comp
      ((T.continuous_j.continuous_obj.comp
        (TauCeti.IsTopologicalGroupoid.continuous_target.comp continuous_snd)).prodMk
        continuous_fst))).subtype_mk _
  exact TauCeti.IsTopologicalGroupoid.continuous_comp.comp hpair

/-- Freeness of the induced `Circle`-action on `Quiver.Total E`. -/
theorem totalSMul_free {t : Circle} {e : Quiver.Total E} (h : T.totalSMul t e = e) :
    t = 1 := by
  have hl : e.left = (T.totalSMul t e).left := (congrArg Quiver.Total.left h).symm
  have hinv : (⟨e.right, e.left, inv e.hom⟩ : Quiver.Total E).comp (T.totalSMul t e) hl =
      (⟨e.right, e.left, inv e.hom⟩ : Quiver.Total E).comp e rfl :=
    Quiver.Total.comp_congr rfl h hl rfl
  have hid : (⟨e.right, e.left, inv e.hom⟩ : Quiver.Total E).comp e rfl =
      ⟨e.right, e.right, 𝟙 e.right⟩ := by
    rcases e with ⟨x, y, f⟩; rw [Quiver.Total.comp_def]; simp
  rw [hid] at hinv
  have h1 : T.ι (T.j.obj e.right, t) = ⟨e.right, e.right, 𝟙 e.right⟩ :=
    (Quiver.Total.inv_comp_comp e (T.ι (T.j.obj e.right, t))
      (T.ι_left_j_obj e.right t).symm hl).symm.trans hinv
  exact congrArg Prod.snd (T.isEmbedding_ι.injective (h1.trans (T.ι_j_obj_one e.right).symm))

/-- Compatibility of `T.totalSMul` with groupoid composition. -/
theorem totalSMul_comp (t₁ t₂ : Circle) (e₁ e₂ : Quiver.Total E) (h : e₁.right = e₂.left) :
    (T.totalSMul t₁ e₁).comp (T.totalSMul t₂ e₂)
      ((T.totalSMul_right t₁ e₁).trans (h.trans (T.totalSMul_left t₂ e₂).symm)) =
    T.totalSMul (t₁ * t₂) (e₁.comp e₂ h) := by
  have hs1 := Quiver.Total.comp_congr
    (Quiver.Total.comp_congr rfl (congrArg (fun x ↦ T.ι (T.j.obj x, t₁)) h)
      (T.ι_left_j_obj e₁.right t₁).symm (h.trans (T.ι_left_j_obj e₂.left t₁).symm))
    (T.totalSMul_eq_left_comp t₂ e₂)
    ((T.totalSMul_right t₁ e₁).trans (h.trans (T.totalSMul_left t₂ e₂).symm))
    ((Quiver.Total.comp_right _ _ _).trans
      ((T.ι_right_j_obj e₂.left t₁).trans
        ((T.ι_left_j_obj e₂.left t₂).symm.trans (Quiver.Total.comp_left _ _ _).symm)))
  have hs2 := (total_comp_assoc (T.ι (T.j.obj e₂.left, t₁)) (T.ι (T.j.obj e₂.left, t₂)) e₂
    ((T.ι_right _ t₁).trans (T.ι_left _ t₂).symm) (T.ι_right_j_obj e₂.left t₂)).symm
  have hs3_eq : ((T.ι (T.j.obj e₂.left, t₁)).comp (T.ι (T.j.obj e₂.left, t₂))
      ((T.ι_right _ t₁).trans (T.ι_left _ t₂).symm)).comp e₂
      ((Quiver.Total.comp_right _ _ _).trans (T.ι_right_j_obj e₂.left t₂)) =
      (T.ι (T.j.obj e₂.left, t₁ * t₂)).comp e₂ (T.ι_right_j_obj e₂.left (t₁ * t₂)) :=
    Quiver.Total.comp_congr (T.ι_mul _ t₁ t₂).symm rfl _ _
  have hs3 : ((T.ι (T.j.obj e₂.left, t₁)).comp (T.ι (T.j.obj e₂.left, t₂)) _).comp e₂ _ =
      e₂.comp (T.ι (T.j.obj e₂.right, t₁ * t₂)) (T.ι_left_j_obj e₂.right (t₁ * t₂)).symm :=
    hs3_eq.trans (T.totalSMul_eq_left_comp (t₁ * t₂) e₂).symm
  refine hs1.trans ((total_comp_assoc _ _ _ _ _).trans
    ((Quiver.Total.comp_congr (rfl : e₁ = e₁) (hs2.trans hs3)
      (h.trans ((T.ι_left_j_obj e₂.left t₁).symm.trans (Quiver.Total.comp_left _ _ _).symm))
      (h.trans (Quiver.Total.comp_left _ _ _).symm)).trans ?_))
  exact (total_comp_assoc e₁ e₂ (T.ι (T.j.obj e₂.right, t₁ * t₂)) h
    (T.ι_left_j_obj e₂.right (t₁ * t₂)).symm).symm.trans
    (Quiver.Total.comp_congr rfl
      (congrArg (fun x ↦ T.ι (T.j.obj x, t₁ * t₂)) (Quiver.Total.comp_right e₁ e₂ h).symm) _ _)

/-- `j` maps `T.totalSMul t e` to the same arrow in `G` as `e`. -/
@[simp]
theorem mapTotal_totalSMul (t : Circle) (e : Quiver.Total E) :
    T.j.toPrefunctor.mapTotal (T.totalSMul t e) = T.j.toPrefunctor.mapTotal e := by
  dsimp only [totalSMul]
  rcases e with ⟨x, y, f⟩
  have hmem : T.ι (T.j.obj y, t) ∈ Set.range T.ι := ⟨_, rfl⟩
  rw [T.range_ι] at hmem
  obtain ⟨w, hhom⟩ := hmem
  obtain ⟨u, v, g, hk⟩ : ∃ u v g, T.ι (T.j.obj y, t) = ⟨u, v, g⟩ := ⟨_, _, _, rfl⟩
  have hu : u = y := (congrArg Quiver.Total.left hk).symm.trans (T.ι_left_j_obj y t)
  have hv : v = y := (congrArg Quiver.Total.right hk).symm.trans (T.ι_right_j_obj y t)
  subst u v
  have hcomp : ({ left := x, right := y, hom := f } : Quiver.Total E).comp
      (T.ι (T.j.obj y, t)) (T.ι_left_j_obj y t).symm = ⟨x, y, f ≫ g⟩ := by
    refine (Quiver.Total.comp_congr
      (rfl : ({ left := x, right := y, hom := f } : Quiver.Total E) = _) hk _ rfl).trans ?_
    rw [Quiver.Total.comp_def]; simp
  rw [hcomp]
  have hjg : T.j.map g = 𝟙 (T.j.obj y) := by
    have hh : (T.j.toPrefunctor.mapTotal (T.ι (T.j.obj y, t))).hom ≍
        (T.j.toPrefunctor.mapTotal ⟨y, y, g⟩).hom :=
      (Quiver.Total.mk.inj (congrArg T.j.toPrefunctor.mapTotal hk)).2.2
    exact eq_of_heq (hh.symm.trans (by
      rw [hhom]
      exact (eqToHom_heq_id_dom (C := G) _ _ w).trans (by
        dsimp only [Prefunctor.mapTotal, Functor.toPrefunctor_obj]
        rw [congrArg T.j.obj (T.ι_left_j_obj y t)])))
  simp [Prefunctor.mapTotal, hjg]

/-- Two arrows in `E` have the same image under `j` iff they lie in the same `Circle`-orbit. -/
theorem mapTotal_eq_iff (e₁ e₂ : Quiver.Total E) :
    T.j.toPrefunctor.mapTotal e₁ = T.j.toPrefunctor.mapTotal e₂ ↔
      ∃ t : Circle, T.totalSMul t e₁ = e₂ := by
  refine ⟨fun heq ↦ ?_, fun ⟨t, ht⟩ ↦ ht ▸ (T.mapTotal_totalSMul t e₁).symm⟩
  have hl : e₁.left = e₂.left := T.j_obj_injective (congrArg Quiver.Total.left heq)
  have hr : e₁.right = e₂.right := T.j_obj_injective (congrArg Quiver.Total.right heq)
  let einv : Quiver.Total E := ⟨e₁.right, e₁.left, inv e₁.hom⟩
  let k : Quiver.Total E := einv.comp e₂ hl
  have hk_ker : k ∈ Set.range T.ι := by
    rw [T.range_ι]
    rcases e₁ with ⟨x₁, y₁, f₁⟩; rcases e₂ with ⟨x₂, y₂, f₂⟩
    dsimp only at hl hr heq; subst hl hr
    have hf : T.j.map f₁ = T.j.map f₂ := eq_of_heq (Quiver.Total.mk.inj heq).2.2
    have hk_eq : k = ⟨y₁, y₁, inv f₁ ≫ f₂⟩ := by
      dsimp only [k, einv]; rw [Quiver.Total.comp_def]; simp
    rw [hk_eq]
    exact ⟨rfl, by simp [Prefunctor.mapTotal, T.j.map_inv, hf]; rfl⟩
  obtain ⟨⟨u, t⟩, hut⟩ := hk_ker
  have hu : u = T.j.obj e₁.right := T.jObjHomeomorph.symm.injective
    ((T.ι_left u t).symm.trans (((congrArg Quiver.Total.left hut).trans
      (Quiver.Total.comp_left einv e₂ hl)).trans (T.jObjHomeomorph_symm_j_obj e₁.right).symm))
  subst hu
  exact ⟨t, (Quiver.Total.comp_congr (rfl : e₁ = e₁) hut
      (T.ι_left_j_obj e₁.right t).symm (Quiver.Total.comp_left einv e₂ hl).symm).trans
    (Quiver.Total.comp_inv_comp e₁ e₂ hl (Quiver.Total.comp_left einv e₂ hl).symm)⟩

/-- Pull back a groupoid twist `T : GroupoidTwist G A` along a topological groupoid isomorphism
`φ : TopGroupoidIso A E`. -/
def pullbackOfIso {A : Type*} [Category A] [IsGroupoid A] [TopologicalSpace A]
    [TopologicalSpace (Quiver.Total A)] (T : GroupoidTwist G A) (φ : TopGroupoidIso A E) :
    GroupoidTwist G E :=
  have hcomp_map : ∀ (p q : Quiver.Total A) (hpq : p.right = q.left),
      φ.totalHomeomorph (p.comp q hpq) =
        (φ.totalHomeomorph p).comp (φ.totalHomeomorph q)
          (by rw [← φ.objHomeomorph_right, ← φ.objHomeomorph_left, hpq]) := by
    rintro ⟨x₁, y₁, f₁⟩ ⟨y₂, z₂, f₂⟩ hpq; dsimp only at hpq; subst hpq
    rw [Quiver.Total.comp_def, φ.totalHomeomorph_apply]
    refine Eq.trans ?_ (Quiver.Total.comp_congr (φ.totalHomeomorph_apply _).symm
      (φ.totalHomeomorph_apply _).symm rfl _)
    simp [Quiver.Total.comp_def, Prefunctor.mapTotal]
  { ι := fun q ↦ φ.totalHomeomorph (T.ι q)
    j := φ.invFun ⋙ T.j
    continuous_j := φ.continuous_invFun.comp T.continuous_j
    jObjHomeomorph := φ.objHomeomorph.symm.trans T.jObjHomeomorph
    jObjHomeomorph_apply := fun x ↦ T.jObjHomeomorph_apply (φ.invFun.obj x)
    isOpenMap_j_mapTotal := T.isOpenMap_j_mapTotal.comp φ.symm.totalHomeomorph.isOpenMap
    surjective_j_mapTotal := T.surjective_j_mapTotal.comp φ.symm.totalHomeomorph.surjective
    isEmbedding_ι := φ.totalHomeomorph.isEmbedding.comp T.isEmbedding_ι
    range_ι := by
      ext e; simp only [Set.mem_range, Set.mem_ofPred_eq]
      refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun h ↦ ?_⟩
      · have hmem : T.ι q ∈ Set.range T.ι := ⟨q, rfl⟩
        rw [T.range_ι] at hmem
        have hmap : (φ.invFun ⋙ T.j).toPrefunctor.mapTotal e =
            T.j.toPrefunctor.mapTotal (T.ι q) := by
          rw [← hq]; exact congrArg T.j.toPrefunctor.mapTotal (φ.totalHomeomorph.left_inv (T.ι q))
        rwa [hmap]
      · obtain ⟨q, hq⟩ : φ.symm.totalHomeomorph e ∈ Set.range T.ι := by rw [T.range_ι]; exact h
        exact ⟨q, (congrArg φ.totalHomeomorph hq).trans (φ.totalHomeomorph.apply_symm_apply e)⟩
    ι_left := fun u t ↦ by
      change (φ.totalHomeomorph (T.ι (u, t))).left = φ.objHomeomorph (T.jObjHomeomorph.symm u)
      rw [← φ.objHomeomorph_left, T.ι_left]
    ι_right := fun u t ↦ by
      change (φ.totalHomeomorph (T.ι (u, t))).right = φ.objHomeomorph (T.jObjHomeomorph.symm u)
      rw [← φ.objHomeomorph_right, T.ι_right]
    ι_one := fun u ↦ by
      rw [T.ι_one, φ.totalHomeomorph_apply]
      change (⟨φ.toFun.obj _, φ.toFun.obj _, φ.toFun.map (𝟙 _)⟩ : Quiver.Total E) = _
      rw [φ.toFun.map_id]; rfl
    ι_mul := fun u t₁ t₂ ↦ (congrArg φ.totalHomeomorph (T.ι_mul u t₁ t₂)).trans (hcomp_map _ _ _)
    central := fun e t ↦ by
      have hinv := φ.totalHomeomorph.apply_symm_apply e
      have hc := congrArg φ.totalHomeomorph (T.central (φ.symm.totalHomeomorph e) t)
      rw [hcomp_map, hcomp_map] at hc
      exact (Quiver.Total.comp_congr rfl hinv.symm _ _).trans
        (hc.trans (Quiver.Total.comp_congr hinv rfl _ _)) }

@[simp]
theorem pullbackOfIso_ι {A : Type*} [Category A] [IsGroupoid A] [TopologicalSpace A]
    [TopologicalSpace (Quiver.Total A)] (T : GroupoidTwist G A) (φ : TopGroupoidIso A E)
    (q : G × Circle) :
    (T.pullbackOfIso φ).ι q = φ.totalHomeomorph (T.ι q) := rfl

@[simp]
theorem pullbackOfIso_j_obj {A : Type*} [Category A] [IsGroupoid A] [TopologicalSpace A]
    [TopologicalSpace (Quiver.Total A)] (T : GroupoidTwist G A) (φ : TopGroupoidIso A E)
    (x : E) :
    (T.pullbackOfIso φ).j.obj x = T.j.obj (φ.invFun.obj x) := rfl

@[simp]
theorem pullbackOfIso_jObjHomeomorph {A : Type*} [Category A] [IsGroupoid A] [TopologicalSpace A]
    [TopologicalSpace (Quiver.Total A)] (T : GroupoidTwist G A) (φ : TopGroupoidIso A E) :
    (T.pullbackOfIso φ).jObjHomeomorph = φ.objHomeomorph.symm.trans T.jObjHomeomorph := rfl

end Basic

end GroupoidTwist

/-! ### 3. Circle-Action Quotient Groupoids (`\label{lem-muhwil}`, `main.tex:1405–1420`) -/

/-- Compatibility of a left `Circle`-action on `Quiver.Total E` with endpoints and groupoid
composition (`\label{lem-muhwil}`, `main.tex:1406–1408`). -/
class CompatibleCircleAction (E : Type*) [Category E] [TopologicalSpace (Quiver.Total E)]
    [MulAction Circle (Quiver.Total E)] : Prop where
  /-- Continuity of `(t, e) ↦ t • e`. -/
  continuous_smul : ContinuousSMul Circle (Quiver.Total E)
  /-- Freeness of the `Circle`-action on arrows. -/
  free : ∀ (t : Circle) (e : Quiver.Total E), t • e = e → t = 1
  /-- Source invariance `s(t • e) = s(e)`. -/
  smul_left : ∀ (t : Circle) (e : Quiver.Total E), (t • e).left = e.left
  /-- Target invariance `r(t • e) = r(e)`. -/
  smul_right : ∀ (t : Circle) (e : Quiver.Total E), (t • e).right = e.right
  /-- Multiplicativity `(t • e) ≫ (t' • f) = (t * t') • (e ≫ f)`. -/
  smul_comp : ∀ (t t' : Circle) (e f : Quiver.Total E) (h : e.right = f.left),
    (t • e).comp (t' • f)
      ((smul_right t e).trans (h.trans (smul_left t' f).symm)) =
    (t * t') • (e.comp f h)

/-- The orbit quotient groupoid `𝕋 \ E` (`\label{lem-muhwil}`, `main.tex:1408–1412`), having the
same object space `E` and arrow space `Quotient (MulAction.orbitRel Circle (Quiver.Total E))`. -/
def CircleGroupoidQuotient (E : Type*) : Type _ := E

namespace CircleGroupoidQuotient

/-- Underlying object in `E` of an object in `CircleGroupoidQuotient E`. -/
def toObj {E : Type*} (x : CircleGroupoidQuotient E) : E := x

/-- Object in `CircleGroupoidQuotient E` corresponding to an object in `E`. -/
def ofObj {E : Type*} (x : E) : CircleGroupoidQuotient E := x

@[simp]
theorem toObj_ofObj {E : Type*} (x : E) : (ofObj x).toObj = x := rfl

@[simp]
theorem ofObj_toObj {E : Type*} (u : CircleGroupoidQuotient E) : ofObj u.toObj = u := rfl

/-- Unit-space topology on `CircleGroupoidQuotient E`, inherited from `E`. -/
instance instTopologicalSpace {E : Type*} [TopologicalSpace E] :
    TopologicalSpace (CircleGroupoidQuotient E) :=
  ‹TopologicalSpace E›

/-- Canonical homeomorphism identifying the unit space of `CircleGroupoidQuotient E` with `E`. -/
def objHomeomorph (E : Type*) [TopologicalSpace E] : CircleGroupoidQuotient E ≃ₜ E :=
  Homeomorph.refl E

@[simp]
theorem objHomeomorph_apply {E : Type*} [TopologicalSpace E] (u : CircleGroupoidQuotient E) :
    objHomeomorph E u = u.toObj := rfl

@[simp]
theorem objHomeomorph_symm_apply {E : Type*} [TopologicalSpace E] (x : E) :
    (objHomeomorph E).symm x = ofObj x := rfl

section Construction

variable {E : Type*} [Category E] [IsGroupoid E] [TopologicalSpace E]
  [TopologicalSpace (Quiver.Total E)] [MulAction Circle (Quiver.Total E)]
  [CompatibleCircleAction E]

/-- Left `Circle`-action on a fixed hom-set `x ⟶ y` in `E`. -/
def homSMul {x y : E} (t : Circle) (f : x ⟶ y) : x ⟶ y :=
  eqToHom (CompatibleCircleAction.smul_left t (⟨x, y, f⟩ : Quiver.Total E)).symm ≫
    (t • (⟨x, y, f⟩ : Quiver.Total E)).hom ≫
    eqToHom (CompatibleCircleAction.smul_right t (⟨x, y, f⟩ : Quiver.Total E))

omit [IsGroupoid E] [TopologicalSpace E] in
theorem total_homSMul {x y : E} (t : Circle) (f : x ⟶ y) :
    (⟨x, y, homSMul t f⟩ : Quiver.Total E) = t • (⟨x, y, f⟩ : Quiver.Total E) := by
  obtain ⟨u, v, g, hta⟩ : ∃ u v g, t • (⟨x, y, f⟩ : Quiver.Total E) = ⟨u, v, g⟩ := ⟨_, _, _, rfl⟩
  have hl : u = x :=
    (congrArg Quiver.Total.left hta).symm.trans (CompatibleCircleAction.smul_left t _)
  have hr : v = y :=
    (congrArg Quiver.Total.right hta).symm.trans (CompatibleCircleAction.smul_right t _)
  subst hl hr; rw [hta]
  refine Quiver.Total.ext rfl rfl ?_
  dsimp only [homSMul]
  exact (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans (Quiver.Total.mk.inj hta).2.2)

/-- Orbit equivalence relation on `x ⟶ y` induced by `homSMul`. -/
def homSetoid (x y : E) : Setoid (x ⟶ y) where
  r f g := ∃ t : Circle, homSMul t f = g
  iseqv :=
    { refl f := ⟨1, by
        have h := total_homSMul (1 : Circle) f; rw [one_smul] at h
        exact eq_of_heq (Quiver.Total.mk.inj h).2.2⟩
      symm := by
        rintro f g ⟨t, rfl⟩
        refine ⟨t⁻¹, eq_of_heq (Quiver.Total.mk.inj ?_).2.2⟩
        rw [total_homSMul, total_homSMul, inv_smul_smul]
      trans := by
        rintro f g h ⟨t₁, rfl⟩ ⟨t₂, rfl⟩
        refine ⟨t₂ * t₁, eq_of_heq (Quiver.Total.mk.inj ?_).2.2⟩
        rw [total_homSMul, total_homSMul, total_homSMul, mul_smul] }

omit [IsGroupoid E] [TopologicalSpace E] in
private lemma homSMul_comp {x y z : E} (t₁ t₂ : Circle) (f : x ⟶ y) (g : y ⟶ z) :
    homSMul t₁ f ≫ homSMul t₂ g = homSMul (t₁ * t₂) (f ≫ g) := by
  have h1 : (⟨x, z, homSMul t₁ f ≫ homSMul t₂ g⟩ : Quiver.Total E) =
      (⟨x, y, homSMul t₁ f⟩ : Quiver.Total E).comp ⟨y, z, homSMul t₂ g⟩ rfl := by
    rw [Quiver.Total.comp_def]; simp
  have h2 : (⟨x, z, homSMul (t₁ * t₂) (f ≫ g)⟩ : Quiver.Total E) =
      (t₁ * t₂) • ((⟨x, y, f⟩ : Quiver.Total E).comp ⟨y, z, g⟩ rfl) := by
    rw [total_homSMul, Quiver.Total.comp_def]; simp
  have h3 : (⟨x, y, homSMul t₁ f⟩ : Quiver.Total E).comp ⟨y, z, homSMul t₂ g⟩ rfl =
      (t₁ * t₂) • ((⟨x, y, f⟩ : Quiver.Total E).comp ⟨y, z, g⟩ rfl) :=
    (Quiver.Total.comp_congr (total_homSMul t₁ f) (total_homSMul t₂ g) rfl
      ((CompatibleCircleAction.smul_right t₁ (⟨x, y, f⟩ : Quiver.Total E)).trans
        (CompatibleCircleAction.smul_left t₂ (⟨y, z, g⟩ : Quiver.Total E)).symm)).trans
      (CompatibleCircleAction.smul_comp t₁ t₂ ⟨x, y, f⟩ ⟨y, z, g⟩ rfl)
  exact eq_of_heq (Quiver.Total.mk.inj (h1.trans (h3.trans h2.symm))).2.2

/-- Category structure on `CircleGroupoidQuotient E` via `Circle`-orbits of morphisms. -/
instance instCategory : Category (CircleGroupoidQuotient E) where
  Hom x y := Quotient (homSetoid (toObj x) (toObj y))
  id x := Quotient.mk _ (𝟙 (toObj x))
  comp := Quotient.lift₂ (fun f g ↦ Quotient.mk _ (f ≫ g)) fun _ _ _ _ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ ↦ by
    subst ht₁ ht₂; rw [homSMul_comp]; exact Quotient.sound ⟨t₁ * t₂, rfl⟩
  id_comp f := Quotient.inductionOn f fun _ ↦ congrArg (Quotient.mk _) (Category.id_comp _)
  comp_id f := Quotient.inductionOn f fun _ ↦ congrArg (Quotient.mk _) (Category.comp_id _)
  assoc f g h := Quotient.inductionOn₃ f g h fun _ _ _ ↦
    congrArg (Quotient.mk _) (Category.assoc _ _ _)

/-- Groupoid structure on `CircleGroupoidQuotient E` with `j(e)⁻¹ = j(e⁻¹)`. -/
instance instIsGroupoid : IsGroupoid (CircleGroupoidQuotient E) where
  all_isIso {x y} (f : Quotient (homSetoid (toObj x) (toObj y))) :=
    Quotient.inductionOn f fun φ ↦
      ⟨⟨(Quotient.mk (homSetoid (toObj y) (toObj x)) (inv φ) : y ⟶ x),
        congrArg (Quotient.mk _) (IsIso.hom_inv_id φ),
        congrArg (Quotient.mk _) (IsIso.inv_hom_id φ)⟩⟩

/-- Canonical equivalence between `Quiver.Total (CircleGroupoidQuotient E)` and the orbit space
`Quotient (MulAction.orbitRel Circle (Quiver.Total E))`. -/
noncomputable def totalEquiv :
    Quiver.Total (CircleGroupoidQuotient E) ≃
      Quotient (MulAction.orbitRel Circle (Quiver.Total E)) where
  toFun a := Quotient.liftOn (a.hom : Quotient (homSetoid (toObj a.left) (toObj a.right)))
    (fun f ↦ Quotient.mk (MulAction.orbitRel Circle (Quiver.Total E))
      ⟨toObj a.left, toObj a.right, f⟩)
    fun f g ⟨t, htf⟩ ↦ Quotient.sound ⟨t⁻¹, by
      dsimp only; rw [← htf, total_homSMul, inv_smul_smul]⟩
  invFun q := Quotient.liftOn q
    (fun e ↦ (⟨e.left, e.right, Quotient.mk (homSetoid e.left e.right) e.hom⟩ :
      Quiver.Total (CircleGroupoidQuotient E)))
    fun e₁ e₂ ⟨t, hte⟩ ↦ by
      have h1 : e₂.left = e₁.left :=
        (CompatibleCircleAction.smul_left t e₂).symm.trans (congrArg Quiver.Total.left hte)
      have h2 : e₂.right = e₁.right :=
        (CompatibleCircleAction.smul_right t e₂).symm.trans (congrArg Quiver.Total.right hte)
      rcases e₁ with ⟨x₁, y₁, f₁⟩; rcases e₂ with ⟨x₂, y₂, f₂⟩
      dsimp only at h1 h2; subst h1 h2
      have hhom : homSMul t f₂ = f₁ :=
        eq_of_heq (Quiver.Total.mk.inj ((total_homSMul t f₂).trans hte)).2.2
      let x₂' : CircleGroupoidQuotient E := x₂
      let y₂' : CircleGroupoidQuotient E := y₂
      have hq : (Quotient.mk (homSetoid x₂ y₂) f₁ : x₂' ⟶ y₂') =
          Quotient.mk (homSetoid x₂ y₂) f₂ :=
        ((Quotient.sound (s := homSetoid x₂ y₂) ⟨t, hhom⟩ :
          Quotient.mk (homSetoid x₂ y₂) f₂ = Quotient.mk (homSetoid x₂ y₂) f₁)).symm
      exact congrArg
        (fun h : x₂' ⟶ y₂' ↦ (⟨x₂', y₂', h⟩ : Quiver.Total (CircleGroupoidQuotient E))) hq
  left_inv := fun ⟨x, y, f⟩ ↦ Quotient.inductionOn f fun _ ↦ rfl
  right_inv q := Quotient.inductionOn q fun _ ↦ rfl

/-- Quotient topology on total arrows of `CircleGroupoidQuotient E`. -/
noncomputable instance instTopologicalSpaceTotal :
    TopologicalSpace (Quiver.Total (CircleGroupoidQuotient E)) :=
  TopologicalSpace.induced totalEquiv inferInstance

/-- Canonical homeomorphism `Quiver.Total (CircleGroupoidQuotient E) ≃ₜ 𝕋 \ E`. -/
noncomputable def totalHomeomorph :
    Quiver.Total (CircleGroupoidQuotient E) ≃ₜ
      Quotient (MulAction.orbitRel Circle (Quiver.Total E)) :=
  totalEquiv.toHomeomorphOfIsInducing ⟨rfl⟩

/-- Canonical quotient functor `j : E ⥤ CircleGroupoidQuotient E`. -/
def quotientFunctor : E ⥤ CircleGroupoidQuotient E where
  obj x := ofObj x
  map f := Quotient.mk _ f
  map_id _ := rfl
  map_comp _ _ := rfl

omit [IsGroupoid E] [TopologicalSpace E] in
@[simp]
theorem quotientFunctor_obj (x : E) : (quotientFunctor (E := E)).obj x = ofObj x := rfl

omit [IsGroupoid E] [TopologicalSpace E] in
theorem totalHomeomorph_mapTotal (e : Quiver.Total E) :
    totalHomeomorph (quotientFunctor.toPrefunctor.mapTotal e) =
      Quotient.mk (MulAction.orbitRel Circle (Quiver.Total E)) e := by
  rcases e with ⟨x, y, f⟩; rfl

omit [IsGroupoid E] [TopologicalSpace E] in
theorem isOpenQuotientMap_quotientFunctor_mapTotal :
    IsOpenQuotientMap (quotientFunctor (E := E)).toPrefunctor.mapTotal := by
  have := CompatibleCircleAction.continuous_smul (E := E)
  have hcomp : (quotientFunctor (E := E)).toPrefunctor.mapTotal =
      ⇑(totalHomeomorph (E := E)).symm ∘
        Quotient.mk (MulAction.orbitRel Circle (Quiver.Total E)) := by
    funext e; apply (totalHomeomorph (E := E)).injective; simp [totalHomeomorph_mapTotal]
  rw [hcomp]
  exact (totalHomeomorph (E := E)).symm.isOpenQuotientMap.comp
    (circleOrbit_isOpenQuotientMap (X := Quiver.Total E))

/-- **Circle-orbit quotient open groupoid (`\label{lem-muhwil}`, `main.tex:1405–1420`)**: for an
`IsOpenGroupoid E` equipped with a compatible free continuous `Circle`-action,
`CircleGroupoidQuotient E` is an `IsOpenGroupoid`. -/
instance instIsOpenGroupoid [IsOpenGroupoid E] :
    IsOpenGroupoid (CircleGroupoidQuotient E) := by
  have := IsOpenGroupoid.locallyCompactSpace_obj (G := E)
  have := IsOpenGroupoid.t2Space_obj (G := E)
  have := IsOpenGroupoid.locallyCompactSpace_total (G := E)
  have := IsOpenGroupoid.t2Space_total (G := E)
  have := CompatibleCircleAction.continuous_smul (E := E)
  have hj_oqm := isOpenQuotientMap_quotientFunctor_mapTotal (E := E)
  have ht2 : T2Space (Quiver.Total (CircleGroupoidQuotient E)) :=
    have := circleOrbit_t2Space (X := Quiver.Total E); totalHomeomorph.symm.t2Space
  have hlc : LocallyCompactSpace (Quiver.Total (CircleGroupoidQuotient E)) :=
    have := circleOrbit_locallyCompactSpace (X := Quiver.Total E)
    totalHomeomorph.isClosedEmbedding.locallyCompactSpace
  have hs_cont : Continuous
      (Quiver.Total.left : Quiver.Total (CircleGroupoidQuotient E) → CircleGroupoidQuotient E) :=
    hj_oqm.isQuotientMap.continuous_iff.mpr
      (TauCeti.IsTopologicalGroupoid.continuous_source (C := E))
  have ht_cont : Continuous
      (Quiver.Total.right : Quiver.Total (CircleGroupoidQuotient E) → CircleGroupoidQuotient E) :=
    hj_oqm.isQuotientMap.continuous_iff.mpr
      (TauCeti.IsTopologicalGroupoid.continuous_target (C := E))
  have hu_cont : Continuous (fun x : CircleGroupoidQuotient E ↦
      (⟨x, x, 𝟙 x⟩ : Quiver.Total (CircleGroupoidQuotient E))) :=
    hj_oqm.continuous.comp (TauCeti.IsTopologicalGroupoid.continuous_unit (C := E))
  have hinv_cont : Continuous (fun a : Quiver.Total (CircleGroupoidQuotient E) ↦
      (⟨a.right, a.left, inv a.hom⟩ : Quiver.Total (CircleGroupoidQuotient E))) := by
    refine hj_oqm.isQuotientMap.continuous_iff.mpr ?_
    have hcomm : (fun a : Quiver.Total (CircleGroupoidQuotient E) ↦
          (⟨a.right, a.left, inv a.hom⟩ : Quiver.Total (CircleGroupoidQuotient E))) ∘
        quotientFunctor.toPrefunctor.mapTotal =
        quotientFunctor.toPrefunctor.mapTotal ∘
          (fun e : Quiver.Total E ↦ (⟨e.right, e.left, inv e.hom⟩ : Quiver.Total E)) := by
      funext ⟨x, y, f⟩; refine Quiver.Total.ext rfl rfl (heq_of_eq ?_)
      exact IsIso.inv_eq_of_hom_inv_id (congrArg (Quotient.mk _) (IsIso.hom_inv_id f))
    rw [hcomm]; exact hj_oqm.continuous.comp TauCeti.IsTopologicalGroupoid.continuous_inverse
  have hcomp_cont : Continuous (fun p :
      { p : Quiver.Total (CircleGroupoidQuotient E) ×
        Quiver.Total (CircleGroupoidQuotient E) // p.1.right = p.2.left } ↦
      p.1.1.comp p.1.2 p.2) := by
    have hproj_oqm := isOpenQuotientMap_fiberPair hj_oqm hj_oqm
      (p₁ := fun e₁ e₂ : Quiver.Total E ↦ e₁.right = e₂.left)
      (p₂ := fun a₁ a₂ : Quiver.Total (CircleGroupoidQuotient E) ↦ a₁.right = a₂.left)
      (fun _ _ ↦ Iff.rfl)
    refine hproj_oqm.isQuotientMap.continuous_iff.mpr ?_
    have hcomm : (fun p : { p : Quiver.Total (CircleGroupoidQuotient E) ×
        Quiver.Total (CircleGroupoidQuotient E) // p.1.right = p.2.left } ↦
        p.1.1.comp p.1.2 p.2) ∘
        (fun q : { q : Quiver.Total E × Quiver.Total E // q.1.right = q.2.left } ↦
          ⟨(quotientFunctor.toPrefunctor.mapTotal q.1.1,
            quotientFunctor.toPrefunctor.mapTotal q.1.2), q.2⟩) =
        quotientFunctor.toPrefunctor.mapTotal ∘
          (fun p : { p : Quiver.Total E × Quiver.Total E // p.1.right = p.2.left } ↦
            p.1.1.comp p.1.2 p.2) := by
      funext ⟨⟨⟨x₁, y₁, f₁⟩, ⟨y₂, z₂, f₂⟩⟩, h⟩
      dsimp only at h; subst h; dsimp only [Function.comp_apply]
      rw [Quiver.Total.comp_def, Quiver.Total.comp_def]
      exact Quiver.Total.ext rfl rfl (by simp only [eqToHom_refl]; exact HEq.rfl)
    rw [hcomm]; exact hj_oqm.continuous.comp TauCeti.IsTopologicalGroupoid.continuous_comp
  have hs_open : IsOpenMap
      (Quiver.Total.left : Quiver.Total (CircleGroupoidQuotient E) → CircleGroupoidQuotient E) := by
    intro U hU
    have himg : (Quiver.Total.left : Quiver.Total (CircleGroupoidQuotient E) →
        CircleGroupoidQuotient E) '' U =
        (Quiver.Total.left : Quiver.Total E → E) ''
          (quotientFunctor.toPrefunctor.mapTotal ⁻¹' U) := by
      ext x; simp only [Set.mem_image]
      refine ⟨?_, fun ⟨e, heU, hxe⟩ ↦ ⟨quotientFunctor.toPrefunctor.mapTotal e, heU, hxe⟩⟩
      rintro ⟨a, haU, rfl⟩
      obtain ⟨e, rfl⟩ := hj_oqm.surjective a
      exact ⟨e, haU, rfl⟩
    rw [himg]
    exact (IsOpenGroupoid.isOpenMap_source (G := E)) _ (hU.preimage hj_oqm.continuous)
  have : TauCeti.IsTopologicalGroupoid (CircleGroupoidQuotient E) :=
    ⟨hs_cont, ht_cont, hu_cont, hinv_cont, hcomp_cont⟩
  exact IsOpenGroupoid.of_isOpenMap_source hs_open

/-- Named theorem alias for `CircleGroupoidQuotient.instIsOpenGroupoid` (`\label{lem-muhwil}`). -/
theorem isOpenGroupoid [IsOpenGroupoid E] : IsOpenGroupoid (CircleGroupoidQuotient E) :=
  inferInstance

end Construction

end CircleGroupoidQuotient

/-- **Twist from a free compatible `Circle`-action (`\label{lem-muhwil}`, `main.tex:1405–1420`)**:
if `Circle` acts freely, continuously, and compatibly on an `IsOpenGroupoid E`, then `E` is a
`GroupoidTwist` over `CircleGroupoidQuotient E` with `ι(u, t) = t • ⟨u, u, 𝟙 u⟩`. -/
def GroupoidTwist.ofFreeCircleAction (E : Type*) [Category E] [IsGroupoid E]
    [TopologicalSpace E] [TopologicalSpace (Quiver.Total E)] [IsOpenGroupoid E]
    [MulAction Circle (Quiver.Total E)] [CompatibleCircleAction E] :
    GroupoidTwist (CircleGroupoidQuotient E) E :=
  have := IsOpenGroupoid.locallyCompactSpace_obj (G := E)
  have := IsOpenGroupoid.t2Space_obj (G := E)
  have := IsOpenGroupoid.locallyCompactSpace_total (G := E)
  have := IsOpenGroupoid.t2Space_total (G := E)
  have := CompatibleCircleAction.continuous_smul (E := E)
  have hj_oqm := CircleGroupoidQuotient.isOpenQuotientMap_quotientFunctor_mapTotal (E := E)
  let ιMap : CircleGroupoidQuotient E × Circle → Quiver.Total E := fun q ↦
    q.2 • (⟨CircleGroupoidQuotient.toObj q.1, CircleGroupoidQuotient.toObj q.1,
      𝟙 (CircleGroupoidQuotient.toObj q.1)⟩ : Quiver.Total E)
  have hι_cont : Continuous ιMap :=
    continuous_snd.smul (TauCeti.IsTopologicalGroupoid.continuous_unit.comp continuous_fst)
  have hι_inj : Function.Injective ιMap := by
    rintro ⟨u₁, t₁⟩ ⟨u₂, t₂⟩ h
    have hu : CircleGroupoidQuotient.toObj u₁ = CircleGroupoidQuotient.toObj u₂ :=
      (CompatibleCircleAction.smul_left t₁ _).symm.trans
        ((congrArg Quiver.Total.left h).trans (CompatibleCircleAction.smul_left t₂ _))
    have hu' : u₁ = u₂ := hu
    subst hu'
    have h1 : (t₂⁻¹ * t₁) • (⟨CircleGroupoidQuotient.toObj u₁, CircleGroupoidQuotient.toObj u₁,
        𝟙 (CircleGroupoidQuotient.toObj u₁)⟩ : Quiver.Total E) =
        ⟨CircleGroupoidQuotient.toObj u₁, CircleGroupoidQuotient.toObj u₁,
          𝟙 (CircleGroupoidQuotient.toObj u₁)⟩ := by
      rw [mul_smul]; exact (congrArg (t₂⁻¹ • ·) h).trans (inv_smul_smul t₂ _)
    exact Prod.ext rfl (inv_mul_eq_one.mp (CompatibleCircleAction.free _ _ h1)).symm
  have hι_prop : IsProperMap ιMap := by
    rw [isProperMap_iff_ultrafilter]
    refine ⟨hι_cont, fun 𝒰 e₀ hlim ↦ ?_⟩
    have hu_lim : Tendsto (fun q : CircleGroupoidQuotient E × Circle ↦ q.1)
        (𝒰 : Filter _) (𝓝 (CircleGroupoidQuotient.ofObj e₀.left)) :=
      ((TauCeti.IsTopologicalGroupoid.continuous_source.tendsto e₀).comp hlim).congr'
        (Eventually.of_forall fun q ↦ CompatibleCircleAction.smul_left q.2
          (⟨CircleGroupoidQuotient.toObj q.1, CircleGroupoidQuotient.toObj q.1,
            𝟙 (CircleGroupoidQuotient.toObj q.1)⟩ : Quiver.Total E))
    obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.ultrafilter_le_nhds
      (𝒰.map Prod.snd) (Filter.le_principal_iff.mpr Filter.univ_mem)
    refine ⟨(CircleGroupoidQuotient.ofObj e₀.left, t₀), ?_, hu_lim.prodMk_nhds ht₀⟩
    exact tendsto_nhds_unique
      ((hι_cont.tendsto (CircleGroupoidQuotient.ofObj e₀.left, t₀)).comp
        (hu_lim.prodMk_nhds ht₀)) hlim
  { ι := ιMap
    j := CircleGroupoidQuotient.quotientFunctor
    continuous_j := ⟨continuous_id, hj_oqm.continuous⟩
    jObjHomeomorph := (CircleGroupoidQuotient.objHomeomorph E).symm
    jObjHomeomorph_apply := fun _ ↦ rfl
    isOpenMap_j_mapTotal := hj_oqm.isOpenMap
    surjective_j_mapTotal := hj_oqm.surjective
    isEmbedding_ι :=
      (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hι_cont hι_inj
        hι_prop.isClosedMap).isEmbedding
    range_ι := by
      ext e; simp only [Set.mem_range, Prod.exists, Set.mem_ofPred_eq, ιMap]
      refine ⟨?_, fun ⟨hlr, hhom⟩ ↦ ?_⟩
      · rintro ⟨u, t, rfl⟩
        let e₀ : Quiver.Total E :=
          ⟨CircleGroupoidQuotient.toObj u, CircleGroupoidQuotient.toObj u,
            𝟙 (CircleGroupoidQuotient.toObj u)⟩
        have hq : CircleGroupoidQuotient.quotientFunctor.toPrefunctor.mapTotal (t • e₀) =
            CircleGroupoidQuotient.quotientFunctor.toPrefunctor.mapTotal e₀ := by
          apply (CircleGroupoidQuotient.totalHomeomorph (E := E)).injective
          simp only [CircleGroupoidQuotient.totalHomeomorph_mapTotal]
          exact Quotient.sound ⟨t, rfl⟩
        rw [hq]
        exact ⟨rfl, rfl⟩
      · have hq : CircleGroupoidQuotient.quotientFunctor.toPrefunctor.mapTotal e =
            CircleGroupoidQuotient.quotientFunctor.toPrefunctor.mapTotal
              ⟨e.left, e.left, 𝟙 e.left⟩ :=
          Quiver.Total.ext rfl hlr.symm
            ((heq_of_eq hhom).trans (eqToHom_heq_id_dom (C := CircleGroupoidQuotient E) _ _ hlr))
        obtain ⟨t, ht⟩ := Quotient.exact (congrArg CircleGroupoidQuotient.totalHomeomorph hq)
        exact ⟨CircleGroupoidQuotient.ofObj e.left, t, ht⟩
    ι_left := fun u t ↦ CompatibleCircleAction.smul_left t _
    ι_right := fun u t ↦ CompatibleCircleAction.smul_right t _
    ι_one := fun u ↦ one_smul Circle _
    ι_mul := fun u t₁ t₂ ↦ by
      dsimp only [ιMap]
      have h1 := CompatibleCircleAction.smul_comp t₁ t₂
        (⟨CircleGroupoidQuotient.toObj u, CircleGroupoidQuotient.toObj u,
          𝟙 (CircleGroupoidQuotient.toObj u)⟩ : Quiver.Total E)
        ⟨CircleGroupoidQuotient.toObj u, CircleGroupoidQuotient.toObj u,
          𝟙 (CircleGroupoidQuotient.toObj u)⟩ rfl
      have hid : (⟨CircleGroupoidQuotient.toObj u, CircleGroupoidQuotient.toObj u,
          𝟙 (CircleGroupoidQuotient.toObj u)⟩ : Quiver.Total E).comp
          ⟨CircleGroupoidQuotient.toObj u, CircleGroupoidQuotient.toObj u,
            𝟙 (CircleGroupoidQuotient.toObj u)⟩ rfl =
          ⟨CircleGroupoidQuotient.toObj u, CircleGroupoidQuotient.toObj u,
            𝟙 (CircleGroupoidQuotient.toObj u)⟩ := by
        rw [Quiver.Total.comp_def]; simp
      rw [hid] at h1; exact h1.symm
    central := fun e t ↦ by
      dsimp only [ιMap, CircleGroupoidQuotient.quotientFunctor, CircleGroupoidQuotient.toObj,
        CircleGroupoidQuotient.ofObj]
      let idL : Quiver.Total E := ⟨e.left, e.left, 𝟙 e.left⟩
      let idR : Quiver.Total E := ⟨e.right, e.right, 𝟙 e.right⟩
      have h1 := CompatibleCircleAction.smul_comp t 1 idL e rfl
      have h2 := CompatibleCircleAction.smul_comp 1 t e idR rfl
      have h1' : (t • idL).comp e (CompatibleCircleAction.smul_right t idL) = t • e := by
        refine (Quiver.Total.comp_congr rfl (one_smul Circle e).symm _
          ((CompatibleCircleAction.smul_right t idL).trans
            (CompatibleCircleAction.smul_left 1 e).symm)).trans ?_
        rw [h1, mul_one, total_id_comp]
      have h2' : e.comp (t • idR) (CompatibleCircleAction.smul_left t idR).symm = t • e := by
        refine (Quiver.Total.comp_congr (one_smul Circle e).symm rfl _
          ((CompatibleCircleAction.smul_right 1 e).trans
            (CompatibleCircleAction.smul_left t idR).symm)).trans ?_
        rw [h2, one_mul, total_comp_id]
      exact h1'.trans h2'.symm }

@[simp]
theorem GroupoidTwist.ofFreeCircleAction_ι (E : Type*) [Category E] [IsGroupoid E]
    [TopologicalSpace E] [TopologicalSpace (Quiver.Total E)] [IsOpenGroupoid E]
    [MulAction Circle (Quiver.Total E)] [CompatibleCircleAction E]
    (u : CircleGroupoidQuotient E) (t : Circle) :
    (GroupoidTwist.ofFreeCircleAction E).ι (u, t) =
      t • (⟨u.toObj, u.toObj, 𝟙 u.toObj⟩ : Quiver.Total E) := rfl

@[simp]
theorem GroupoidTwist.ofFreeCircleAction_j (E : Type*) [Category E] [IsGroupoid E]
    [TopologicalSpace E] [TopologicalSpace (Quiver.Total E)] [IsOpenGroupoid E]
    [MulAction Circle (Quiver.Total E)] [CompatibleCircleAction E] :
    (GroupoidTwist.ofFreeCircleAction E).j = CircleGroupoidQuotient.quotientFunctor := rfl

end Papers.arxiv_2203_15620
