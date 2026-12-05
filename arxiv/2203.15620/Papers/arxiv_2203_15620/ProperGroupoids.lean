module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel W. van Wyk and Dana P. Williams,
"Properties preserved by groupoid equivalence", arXiv:2203.15620 (v1),
https://arxiv.org/abs/2203.15620. Original paper copyright (c) 2022 Daniel W. van Wyk and
Dana P. Williams, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2203_15620.EquivalenceComposition
public import TauCeti.Topology.CategoryTheory.Groupoid.Constructions

/-!
# Proper Groupoids and Action Groupoids

This module formalizes Section 2.1 (`\label{sec:prop-cart-group}`, `main.tex:515–605`) of van Wyk
and Williams (*Properties preserved by groupoid equivalence*, `arXiv:2203.15620v1`):

1. **Proper groupoids and blow-up invariance**: `Papers.arxiv_2203_15620.IsProperGroupoid`
   (properness of `G` acting on its unit space), ultrafilter/filter convergence characterizations
   (`Papers.arxiv_2203_15620.isProperGroupoid_iff_ultrafilter`, `\label{lem-seq-proper}`), and
   blow-up invariance (`Papers.arxiv_2203_15620.isProperGroupoid_iff_blowUp`,
   `\label{lem-proper-blow}`).
2. **Action groupoids (`\label{ex-action-version}`)**: both group action groupoids
   (`CategoryTheory.ActionCategory G P`: `Papers.arxiv_2203_15620.actionGroupoid_isOpenGroupoid`,
   `Papers.arxiv_2203_15620.actionGroupoid_isProperGroupoid`) and general left groupoid action
   groupoids `G ⋉ P` (`Papers.arxiv_2203_15620.LeftGroupoidAction.ActionGroupoid`,
   `Papers.arxiv_2203_15620.LeftGroupoidAction.ActionGroupoid.isOpenGroupoid`,
   `Papers.arxiv_2203_15620.LeftGroupoidAction.ActionGroupoid.isProperGroupoid_iff`), including
   Footnote 3 (`main.tex:527–530`) that `G ⋉ P` has open range and source maps even when the
   moment map is not open.

Cartan actions, Cartan groupoids, isotropy group isomorphisms, and principal groupoids are
formalized in `Papers.arxiv_2203_15620.ProperCartan`.

## Source correspondence

- `\label{ex-action-version}`: `Papers.arxiv_2203_15620.LeftGroupoidAction.ActionGroupoid`,
  `Papers.arxiv_2203_15620.LeftGroupoidAction.ActionGroupoid.isOpenGroupoid`,
  `Papers.arxiv_2203_15620.LeftGroupoidAction.ActionGroupoid.isProperGroupoid_iff`,
  `Papers.arxiv_2203_15620.actionGroupoid_isOpenGroupoid`,
  `Papers.arxiv_2203_15620.actionGroupoid_isProperGroupoid`.
- `\label{lem-seq-proper}`: `Papers.arxiv_2203_15620.isProperGroupoid_iff_ultrafilter`,
  `Papers.arxiv_2203_15620.isProperGroupoid_iff_clusterPt`.
- `\label{lem-proper-blow}`: `Papers.arxiv_2203_15620.isProperGroupoid_iff_blowUp`.
-/

@[expose] public section

namespace Papers.arxiv_2203_15620

open CategoryTheory Filter Function Set Topology

/-! ### 1. Proper Groupoids, Ultrafilter Criterion, and Blow-Up Invariance -/

/-- The canonical left action of a topological groupoid `G` on its unit space `G` via source
anchor `id` and range action `a · u = a.right`. -/
def LeftGroupoidAction.self (G : Type*) [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    [TauCeti.IsTopologicalGroupoid G] : LeftGroupoidAction G G where
  anchor := id
  continuous_anchor := continuous_id
  act q := q.1.1.right
  continuous_act :=
    TauCeti.IsTopologicalGroupoid.continuous_target.comp
      (continuous_fst.comp continuous_subtype_val)
  anchor_act _ := rfl
  one_act _ := rfl
  comp_act a b _ hab _ := Quiver.Total.comp_right a b hab

@[simp]
theorem LeftGroupoidAction.self_anchor {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    [TauCeti.IsTopologicalGroupoid G] (u : G) :
    (LeftGroupoidAction.self G).anchor u = u := rfl

@[simp]
theorem LeftGroupoidAction.self_smul {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    [TauCeti.IsTopologicalGroupoid G] (a : Quiver.Total G) (u : G)
    (h : a.left = (LeftGroupoidAction.self G).anchor u) :
    (LeftGroupoidAction.self G).smul a u h = a.right := rfl

/-- A topological groupoid `G` is proper (`main.tex:518`) if it acts properly on its unit space,
equivalently if the source-target anchor map `a ↦ (a.left, a.right)` is proper. -/
def IsProperGroupoid (G : Type*) [Category G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] : Prop :=
  IsProperMap (fun a : Quiver.Total G ↦ (a.left, a.right))

theorem isProperGroupoid_iff (G : Type*) [Category G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] :
    IsProperGroupoid G ↔ IsProperMap (fun a : Quiver.Total G ↦ (a.left, a.right)) := Iff.rfl

/-- Equivalence between `IsProperGroupoid G` and `CategoryTheory.IsProperCategory G`. -/
theorem isProperGroupoid_iff_isProperCategory (G : Type*) [Category G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] :
    IsProperGroupoid G ↔ CategoryTheory.IsProperCategory G :=
  (isProperCategory_iff G).symm

/-- `IsProperGroupoid G` is equivalent to properness of the canonical left action of `G` on its
unit space. -/
theorem isProperGroupoid_iff_self_isProper (G : Type*) [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    [TauCeti.IsTopologicalGroupoid G] :
    IsProperGroupoid G ↔ (LeftGroupoidAction.self G).IsProper := by
  let e : Quiver.Total G ≃ₜ LeftActionPair G (LeftGroupoidAction.self G).anchor :=
    { toFun := fun a ↦ ⟨(a, a.left), rfl⟩
      invFun := fun q ↦ q.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨a, u⟩, h⟩ ↦ Subtype.ext (Prod.ext rfl h)
      continuous_toFun :=
        (continuous_id.prodMk TauCeti.IsTopologicalGroupoid.continuous_source).subtype_mk _
      continuous_invFun := continuous_fst.comp continuous_subtype_val }
  have hcomp :
      (fun q : LeftActionPair G (LeftGroupoidAction.self G).anchor ↦
        ((LeftGroupoidAction.self G).act q, q.1.2)) ∘ ⇑e =
      ⇑(Homeomorph.prodComm G G) ∘ (fun a : Quiver.Total G ↦ (a.left, a.right)) := rfl
  dsimp only [IsProperGroupoid]
  constructor
  · intro h
    change IsProperMap
      (fun q : LeftActionPair G (LeftGroupoidAction.self G).anchor ↦
        ((LeftGroupoidAction.self G).act q, q.1.2))
    have h1 : IsProperMap
        ((fun q : LeftActionPair G (LeftGroupoidAction.self G).anchor ↦
          ((LeftGroupoidAction.self G).act q, q.1.2)) ∘ ⇑e) := by
      rw [hcomp]
      exact (Homeomorph.prodComm G G).isProperMap.comp h
    have h2 :
        (fun q : LeftActionPair G (LeftGroupoidAction.self G).anchor ↦
          ((LeftGroupoidAction.self G).act q, q.1.2)) =
        (((fun q : LeftActionPair G (LeftGroupoidAction.self G).anchor ↦
          ((LeftGroupoidAction.self G).act q, q.1.2)) ∘ ⇑e) ∘ ⇑e.symm) := by
      funext x; simp
    rw [h2]
    exact h1.comp e.symm.isProperMap
  · intro h
    have h1 : IsProperMap
        (⇑(Homeomorph.prodComm G G) ∘ (fun a : Quiver.Total G ↦ (a.left, a.right))) := by
      rw [← hcomp]
      exact h.comp e.isProperMap
    have h2 : (fun a : Quiver.Total G ↦ (a.left, a.right)) =
        (⇑(Homeomorph.prodComm G G).symm ∘
          (⇑(Homeomorph.prodComm G G) ∘ (fun a : Quiver.Total G ↦ (a.left, a.right)))) := by
      funext x; simp
    rw [h2]
    exact (Homeomorph.prodComm G G).symm.isProperMap.comp h1

/-- **Ultrafilter characterization of proper groupoids (`\label{lem-seq-proper}`, `main.tex:559`)**:
`G` is proper if and only if every ultrafilter `𝒰` on `Quiver.Total G` whose endpoints converge to
`(u, v)` converges to some arrow `a₀` with `(a₀.left, a₀.right) = (u, v)`. -/
theorem isProperGroupoid_iff_ultrafilter {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    [TauCeti.IsTopologicalGroupoid G] :
    IsProperGroupoid G ↔
      ∀ (𝒰 : Ultrafilter (Quiver.Total G)) (u v : G),
        Tendsto (fun a : Quiver.Total G ↦ (a.left, a.right)) ↑𝒰 (𝓝 (u, v)) →
        ∃ a₀ : Quiver.Total G,
          (a₀.left, a₀.right) = (u, v) ∧ (𝒰 : Filter (Quiver.Total G)) ≤ 𝓝 a₀ := by
  dsimp only [IsProperGroupoid]
  rw [isProperMap_iff_ultrafilter]
  have hcont : Continuous (fun a : Quiver.Total G ↦ (a.left, a.right)) :=
    TauCeti.IsTopologicalGroupoid.continuous_source.prodMk
      TauCeti.IsTopologicalGroupoid.continuous_target
  exact ⟨fun ⟨_, h⟩ 𝒰 u v hlim ↦ h hlim,
    fun h ↦ ⟨hcont, fun {𝒰} ⟨u, v⟩ hlim ↦ h 𝒰 u v hlim⟩⟩

/-- Filter cluster-point characterization of proper groupoids (`\label{lem-seq-proper}`). -/
theorem isProperGroupoid_iff_clusterPt {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    [TauCeti.IsTopologicalGroupoid G] :
    IsProperGroupoid G ↔
      ∀ (ℱ : Filter (Quiver.Total G)) [NeBot ℱ] (u v : G),
        ClusterPt (u, v) (Filter.map (fun a : Quiver.Total G ↦ (a.left, a.right)) ℱ) →
        ∃ a₀ : Quiver.Total G, (a₀.left, a₀.right) = (u, v) ∧ ClusterPt a₀ ℱ := by
  dsimp only [IsProperGroupoid]
  rw [isProperMap_iff_clusterPt]
  have hcont : Continuous (fun a : Quiver.Total G ↦ (a.left, a.right)) :=
    TauCeti.IsTopologicalGroupoid.continuous_source.prodMk
      TauCeti.IsTopologicalGroupoid.continuous_target
  exact ⟨fun ⟨_, h⟩ ℱ _ u v hcl ↦ h hcl,
    fun h ↦ ⟨hcont, fun {ℱ} ⟨u, v⟩ hcl ↦ by
      have : NeBot ℱ := (Filter.map_neBot_iff _).mp (hcl.neBot.mono inf_le_right)
      exact h ℱ u v hcl⟩⟩

/-- Filter convergence characterization of proper groupoids (`\label{lem-seq-proper}`). -/
theorem IsProperGroupoid.exists_clusterPt_of_tendsto {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    [TauCeti.IsTopologicalGroupoid G] (hprop : IsProperGroupoid G)
    {ℱ : Filter (Quiver.Total G)} [NeBot ℱ] {u v : G}
    (hlim : Tendsto (fun a : Quiver.Total G ↦ (a.left, a.right)) ℱ (𝓝 (u, v))) :
    ∃ a₀ : Quiver.Total G, (a₀.left, a₀.right) = (u, v) ∧ ClusterPt a₀ ℱ := by
  have hcl : ClusterPt (u, v) (Filter.map (fun a : Quiver.Total G ↦ (a.left, a.right)) ℱ) := by
    rw [ClusterPt, inf_of_le_right hlim]
    exact Filter.map_neBot
  exact (isProperGroupoid_iff_clusterPt.mp hprop) ℱ u v hcl

/-- Forward direction of Lemma 2.4 (`\label{lem-proper-blow}`, cf. Remark 2.5 `main.tex:600–604`):
pulling back a proper groupoid along any continuous map `f : X → G` yields a proper blow-up. -/
theorem IsProperGroupoid.blowUp {G : Type*} [Category G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    {X : Type*} [TopologicalSpace X] {f : X → G} (hf_cont : Continuous f)
    (hprop : IsProperGroupoid G) : IsProperGroupoid (BlowUp G f) :=
  InducedCategory.isProperMap_source_target hf_cont hprop

/-- **Properness invariance under blow-ups (`\label{lem-proper-blow}`, `main.tex:570`)**:
if `f : X → G` is a continuous open surjection from a locally compact Hausdorff space `X`, then
`G` is proper if and only if `BlowUp G f` is proper. -/
theorem isProperGroupoid_iff_blowUp {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsOpenGroupoid G]
    {X : Type*} [TopologicalSpace X]
    {f : X → G} (hf_cont : Continuous f) (hf_open : IsOpenMap f)
    (hf_surj : Function.Surjective f) :
    IsProperGroupoid G ↔ IsProperGroupoid (BlowUp G f) := by
  have := InducedCategory.isTopologicalGroupoid_of_continuous hf_cont
  refine ⟨fun h ↦ h.blowUp hf_cont, fun hGX ↦ ?_⟩
  rw [isProperGroupoid_iff_ultrafilter] at hGX ⊢
  intro 𝒰 u v hlim
  have hlim_l : Tendsto (Quiver.Total.left : Quiver.Total G → G) ↑𝒰 (𝓝 u) :=
    (continuous_fst.tendsto (u, v)).comp hlim
  have hlim_r : Tendsto (Quiver.Total.right : Quiver.Total G → G) ↑𝒰 (𝓝 v) :=
    (continuous_snd.tendsto (u, v)).comp hlim
  obtain ⟨x₀, hx₀⟩ := hf_surj u
  obtain ⟨y₀, hy₀⟩ := hf_surj v
  let P := (Prod.map f f).Pullback (fun b : Quiver.Total G ↦ (b.left, b.right))
  let ℱ_P : Filter P :=
    Filter.comap (fun r : P ↦ r.1.1.1) (𝓝 x₀) ⊓
      Filter.comap (fun r : P ↦ r.1.1.2) (𝓝 y₀) ⊓
      Filter.comap (fun r : P ↦ r.1.2) ↑𝒰
  have : ℱ_P.NeBot := by
    rw [Filter.neBot_iff]; intro hemp
    obtain ⟨A₁₂, hA₁₂, C, hC, hA₁₂C⟩ := Filter.inf_eq_bot_iff.mp hemp
    obtain ⟨A₁, hA₁, A₂, hA₂, rfl⟩ := Filter.mem_inf_iff.mp hA₁₂
    obtain ⟨U₁, hU₁, hU₁A₁⟩ := Filter.mem_comap.mp hA₁
    obtain ⟨U₂, hU₂, hU₂A₂⟩ := Filter.mem_comap.mp hA₂
    obtain ⟨B, hB, hBC⟩ := Filter.mem_comap.mp hC
    have hmem₁ : Quiver.Total.left ⁻¹' (f '' U₁) ∈ (𝒰 : Filter (Quiver.Total G)) :=
      hlim_l (hx₀ ▸ hf_open.image_mem_nhds hU₁)
    have hmem₂ : Quiver.Total.right ⁻¹' (f '' U₂) ∈ (𝒰 : Filter (Quiver.Total G)) :=
      hlim_r (hy₀ ▸ hf_open.image_mem_nhds hU₂)
    obtain ⟨b, ⟨hbB, x, hxU₁, hfx⟩, y, hyU₂, hfy⟩ :=
      Filter.NeBot.nonempty_of_mem inferInstance
        (Filter.inter_mem (Filter.inter_mem hB hmem₁) hmem₂)
    let r : P := ⟨((x, y), b), Prod.ext hfx hfy⟩
    have hr : r ∈ (A₁ ∩ A₂) ∩ C := ⟨⟨hU₁A₁ hxU₁, hU₂A₂ hyU₂⟩, hBC hbB⟩
    rw [hA₁₂C] at hr; exact hr
  obtain ⟨𝒱, h𝒱⟩ := Ultrafilter.exists_le ℱ_P
  let 𝒲 : Ultrafilter (Quiver.Total (BlowUp G f)) :=
    𝒱.map (InducedCategory.totalHomeomorph f).symm
  have hx_lim : Tendsto (fun r : P ↦ r.1.1.1) (𝒱 : Filter P) (𝓝 x₀) :=
    Filter.tendsto_comap.mono_left (h𝒱.trans (inf_le_left.trans inf_le_left))
  have hy_lim : Tendsto (fun r : P ↦ r.1.1.2) (𝒱 : Filter P) (𝓝 y₀) :=
    Filter.tendsto_comap.mono_left (h𝒱.trans (inf_le_left.trans inf_le_right))
  have hb_eq : Filter.map (fun r : P ↦ r.1.2) 𝒱 = 𝒰 :=
    Ultrafilter.unique 𝒰 (Filter.map_le_iff_le_comap.mpr (h𝒱.trans inf_le_right))
  have hW_lim :
      Tendsto (fun a : Quiver.Total (BlowUp G f) ↦ (a.left, a.right))
        (𝒲 : Filter (Quiver.Total (BlowUp G f)))
        (𝓝 ((InducedCategory.objectHomeomorph f).symm x₀,
          (InducedCategory.objectHomeomorph f).symm y₀)) := by
    rw [Ultrafilter.coe_map]
    have hfn :
        (fun a : Quiver.Total (BlowUp G f) ↦ (a.left, a.right)) ∘
          ⇑(InducedCategory.totalHomeomorph f).symm =
        fun r : P ↦
          ((InducedCategory.objectHomeomorph f).symm r.1.1.1,
            (InducedCategory.objectHomeomorph f).symm r.1.1.2) := by
      funext r; simp [InducedCategory.totalHomeomorph_symm_apply]
    change Tendsto
      ((fun a : Quiver.Total (BlowUp G f) ↦ (a.left, a.right)) ∘
        ⇑(InducedCategory.totalHomeomorph f).symm) ↑𝒱 _
    rw [hfn]
    exact (((InducedCategory.objectHomeomorph f).symm.continuous.tendsto x₀).comp hx_lim
      |>.prodMk_nhds
        (((InducedCategory.objectHomeomorph f).symm.continuous.tendsto y₀).comp hy_lim))
  obtain ⟨a₀, ha₀_lr, ha₀_le⟩ :=
    hGX 𝒲 ((InducedCategory.objectHomeomorph f).symm x₀)
      ((InducedCategory.objectHomeomorph f).symm y₀) hW_lim
  let π_G : Quiver.Total (BlowUp G f) → Quiver.Total G :=
    (CategoryTheory.inducedFunctor f).toPrefunctor.mapTotal
  have hπ_comp : π_G ∘ ⇑(InducedCategory.totalHomeomorph f).symm = fun r : P ↦ r.1.2 := by
    funext r
    simp only [Function.comp_apply, π_G, InducedCategory.totalHomeomorph_symm_apply]
    exact Quiver.Total.mk_homOfEq r.1.2 (congrArg _root_.Prod.fst r.2).symm
      (congrArg _root_.Prod.snd r.2).symm
  refine ⟨π_G a₀, ?_, ?_⟩
  · have hl : (π_G a₀).left = u :=
      (congrArg f (congrArg _root_.Prod.fst ha₀_lr)).trans
        ((congrArg f (InducedCategory.objectHomeomorph_symm_apply f x₀)).trans hx₀)
    have hr : (π_G a₀).right = v :=
      (congrArg f (congrArg _root_.Prod.snd ha₀_lr)).trans
        ((congrArg f (InducedCategory.objectHomeomorph_symm_apply f y₀)).trans hy₀)
    exact Prod.ext hl hr
  · have hmap_eq : (𝒰 : Filter (Quiver.Total G)) = Filter.map π_G ↑𝒲 := by
      rw [Ultrafilter.coe_map, Filter.map_map, hπ_comp]
      exact hb_eq.symm
    rw [hmap_eq]
    exact (Filter.map_mono ha₀_le).trans
      (InducedCategory.continuous_mapTotal_inducedFunctor f).continuousAt

/-! ### 2. Action Groupoids (`\label{ex-action-version}`) -/

/-- **Action groupoids have open source and range (`\label{ex-action-version}`, `main.tex:522`)**:
for any continuous left action of a locally compact Hausdorff topological group `G` on a locally
compact Hausdorff space `P`, `CategoryTheory.ActionCategory G P` satisfies `IsOpenGroupoid`. -/
theorem actionGroupoid_isOpenGroupoid (G P : Type*) [Group G] [MulAction G P]
    [TopologicalSpace G] [TopologicalSpace P] [IsTopologicalGroup G] [ContinuousSMul G P]
    [LocallyCompactSpace G] [T2Space G] [LocallyCompactSpace P] [T2Space P] :
    IsOpenGroupoid (ActionCategory G P) := by
  have : LocallyCompactSpace (Quiver.Total (ActionCategory G P)) :=
    (TauCeti.ActionGroupoid.arrowHomeomorph G P).locallyCompactSpace_iff.mpr inferInstance
  refine IsOpenGroupoid.of_isOpenMap_source ?_
  have hcomp :
      (Quiver.Total.left : Quiver.Total (ActionCategory G P) → ActionCategory G P) =
      ⇑(TauCeti.ActionGroupoid.objectHomeomorph G P).symm ∘ _root_.Prod.snd ∘
        ⇑(TauCeti.ActionGroupoid.arrowHomeomorph G P) := by
    funext a
    apply (TauCeti.ActionGroupoid.objectHomeomorph G P).injective
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply,
      TauCeti.ActionGroupoid.objectHomeomorph_apply, TauCeti.ActionGroupoid.arrowHomeomorph_apply]
  rw [hcomp]
  exact (TauCeti.ActionGroupoid.objectHomeomorph G P).symm.isOpenMap.comp
    (isOpenMap_snd.comp (TauCeti.ActionGroupoid.arrowHomeomorph G P).isOpenMap)

/-- `ActionCategory G P` is a proper groupoid if and only if the action of `G` on `P` is proper. -/
theorem isProperGroupoid_actionCategory_iff (G P : Type*) [Group G] [MulAction G P]
    [TopologicalSpace G] [TopologicalSpace P] :
    IsProperGroupoid (ActionCategory G P) ↔ ProperSMul G P :=
  TauCeti.ActionGroupoid.isProperMap_source_target_iff G P

/-- **Action groupoids of proper group actions (`\label{ex-action-version}`, `main.tex:522`)**:
for a continuous proper left action (`ProperSMul G P`, `ContinuousSMul G P`) of a locally compact
Hausdorff topological group `G` on a locally compact Hausdorff space `P`,
`CategoryTheory.ActionCategory G P` is a proper groupoid. -/
theorem actionGroupoid_isProperGroupoid (G P : Type*) [Group G] [MulAction G P]
    [TopologicalSpace G] [TopologicalSpace P] [ProperSMul G P] :
    IsProperGroupoid (ActionCategory G P) :=
  (isProperGroupoid_actionCategory_iff G P).mpr inferInstance

/-- The general groupoid action groupoid `G ⋉ P` (`\label{ex-action-version}`, `main.tex:524`,
Williams *Tool Kit* Definition 2.5) associated to a continuous left groupoid action
`L : LeftGroupoidAction G P`, with unit space `P` and arrows `(p, γ, q)` where `s(γ) = r_P(q)`
and `p = γ · q` (ordered categorically from source `q` to range `p`). -/
@[ext]
structure LeftGroupoidAction.ActionGroupoid {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    {P : Type*} [TopologicalSpace P] (L : LeftGroupoidAction G P) where
  /-- Underlying point in `P`. -/
  val : P

namespace LeftGroupoidAction.ActionGroupoid

section GeneralActionGroupoid

variable {G : Type*} [Category G] [IsGroupoid G]
  [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
  {P : Type*} [TopologicalSpace P] (L : LeftGroupoidAction G P)

/-- Morphisms from `q` to `p` in `L.ActionGroupoid`: arrows `γ` of `G` with `s(γ) = r_P(q)` and
`γ · q = p` (`main.tex:524`). -/
@[ext]
structure Hom (q p : L.ActionGroupoid) where
  /-- Underlying arrow in `Quiver.Total G`. -/
  arrow : Quiver.Total G
  /-- Source compatibility `s(γ) = r_P(q)`. -/
  source_eq : arrow.left = L.anchor q.val
  /-- Action relation `γ · q = p`. -/
  smul_eq : L.smul arrow q.val source_eq = p.val

instance instCategory : Category L.ActionGroupoid where
  Hom := Hom L
  id q := ⟨⟨L.anchor q.val, L.anchor q.val, 𝟙 (L.anchor q.val)⟩, rfl, L.one_act q.val⟩
  comp {q p m} f g :=
    have hab : f.arrow.right = g.arrow.left :=
      (L.anchor_smul f.arrow q.val f.source_eq).symm.trans
        ((congrArg L.anchor f.smul_eq).trans g.source_eq.symm)
    ⟨f.arrow.comp g.arrow hab, (Quiver.Total.comp_left f.arrow g.arrow hab).trans f.source_eq, by
      rw [LeftGroupoidAction.smul_def, L.comp_act f.arrow g.arrow q.val hab f.source_eq]
      refine (?_ : L.act _ = L.act ⟨(g.arrow, p.val), g.source_eq⟩).trans g.smul_eq
      congr 1; exact Subtype.ext (Prod.ext rfl f.smul_eq)⟩
  id_comp {q p} f := Hom.ext (by
    rcases f with ⟨⟨u, v, φ⟩, hsrc, _⟩
    dsimp only at hsrc ⊢
    subst hsrc; simp [Quiver.Total.comp_def])
  comp_id {q p} f := Hom.ext (by
    rcases f with ⟨⟨u, v, φ⟩, hsrc, hsmul⟩
    have hv : v = L.anchor p.val :=
      (L.anchor_smul ⟨u, v, φ⟩ q.val hsrc).symm.trans (congrArg L.anchor hsmul)
    dsimp only at hv ⊢
    subst hv; simp [Quiver.Total.comp_def])
  assoc {q p m n} f g h := Hom.ext (by
    rcases f with ⟨⟨u₁, u₂, φ₁⟩, hsrc₁, hsmul₁⟩
    rcases g with ⟨⟨v₁, v₂, φ₂⟩, hsrc₂, hsmul₂⟩
    rcases h with ⟨⟨w₁, w₂, φ₃⟩, hsrc₃, _⟩
    have hab : u₂ = v₁ :=
      (L.anchor_smul ⟨u₁, u₂, φ₁⟩ q.val hsrc₁).symm.trans
        ((congrArg L.anchor hsmul₁).trans hsrc₂.symm)
    have hbc : v₂ = w₁ :=
      (L.anchor_smul ⟨v₁, v₂, φ₂⟩ p.val hsrc₂).symm.trans
        ((congrArg L.anchor hsmul₂).trans hsrc₃.symm)
    dsimp only at hab hbc ⊢
    subst hab; subst hbc
    simp [Quiver.Total.comp_def])

@[simp]
theorem id_arrow (q : L.ActionGroupoid) :
    (𝟙 q : q ⟶ q).arrow = ⟨L.anchor q.val, L.anchor q.val, 𝟙 (L.anchor q.val)⟩ := rfl

@[simp]
theorem comp_arrow {q p m : L.ActionGroupoid} (f : q ⟶ p) (g : p ⟶ m) :
    (f ≫ g).arrow = f.arrow.comp g.arrow
      ((L.anchor_smul f.arrow q.val f.source_eq).symm.trans
        ((congrArg L.anchor f.smul_eq).trans g.source_eq.symm)) := rfl

/-- Explicit inverse morphism in `L.ActionGroupoid`. -/
noncomputable def homInv {q p : L.ActionGroupoid} (f : q ⟶ p) : p ⟶ q :=
  ⟨⟨f.arrow.right, f.arrow.left, CategoryTheory.inv f.arrow.hom⟩,
    (L.anchor_smul f.arrow q.val f.source_eq).symm.trans (congrArg L.anchor f.smul_eq), by
    refine (?_ : L.act _ = L.act
      ⟨(⟨f.arrow.right, f.arrow.left, CategoryTheory.inv f.arrow.hom⟩,
        L.smul f.arrow q.val f.source_eq),
        (L.anchor_smul f.arrow q.val f.source_eq).symm⟩).trans
      (L.inv_smul_smul f.arrow q.val f.source_eq)
    congr 1; exact Subtype.ext (Prod.ext rfl f.smul_eq.symm)⟩

private theorem hom_comp_homInv {q p : L.ActionGroupoid} (f : q ⟶ p) :
    f ≫ homInv L f = 𝟙 q := Hom.ext (by
  rw [comp_arrow, id_arrow]
  rcases f with ⟨⟨u, v, φ⟩, hsrc, _⟩
  dsimp only [homInv] at hsrc ⊢
  subst hsrc
  simp)

private theorem homInv_comp_hom {q p : L.ActionGroupoid} (f : q ⟶ p) :
    homInv L f ≫ f = 𝟙 p := Hom.ext (by
  rw [comp_arrow, id_arrow]
  rcases f with ⟨⟨u, v, φ⟩, hsrc, hsmul⟩
  have hp : v = L.anchor p.val :=
    (L.anchor_smul ⟨u, v, φ⟩ q.val hsrc).symm.trans (congrArg L.anchor hsmul)
  dsimp only [homInv] at hp ⊢
  subst hp
  simp)

instance instIsGroupoid : IsGroupoid L.ActionGroupoid where
  all_isIso {_ _} f := ⟨⟨homInv L f, hom_comp_homInv L f, homInv_comp_hom L f⟩⟩

/-- Canonical bijection between arrows of `L.ActionGroupoid` and composable pairs
`LeftActionPair G L.anchor`. -/
def toPair : Quiver.Total L.ActionGroupoid ≃ LeftActionPair G L.anchor where
  toFun a := ⟨(a.hom.arrow, a.left.val), a.hom.source_eq⟩
  invFun r := ⟨⟨r.1.2⟩, ⟨L.act r⟩, ⟨r.1.1, r.2, rfl⟩⟩
  left_inv := fun ⟨⟨q⟩, ⟨p⟩, ⟨a, ha, hp⟩⟩ ↦ by
    rw [LeftGroupoidAction.smul_def] at hp; subst hp; rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl

instance instTopologicalSpace : TopologicalSpace L.ActionGroupoid :=
  TopologicalSpace.induced ActionGroupoid.val ‹TopologicalSpace P›

instance instTopologicalSpaceTotal : TopologicalSpace (Quiver.Total L.ActionGroupoid) :=
  TopologicalSpace.induced (toPair L) inferInstance

/-- Homeomorphism `L.ActionGroupoid ≃ₜ P` identifying the unit space of `G ⋉ P` with `P`. -/
def objectHomeomorph : L.ActionGroupoid ≃ₜ P where
  toFun x := x.val
  invFun p := ⟨p⟩
  left_inv := fun ⟨_⟩ ↦ rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp]
theorem objectHomeomorph_apply (x : L.ActionGroupoid) : objectHomeomorph L x = x.val := rfl

@[simp]
theorem objectHomeomorph_symm_apply (p : P) : (objectHomeomorph L).symm p = ⟨p⟩ := rfl

/-- Homeomorphism `Quiver.Total L.ActionGroupoid ≃ₜ LeftActionPair G L.anchor`. -/
def totalHomeomorph : Quiver.Total L.ActionGroupoid ≃ₜ LeftActionPair G L.anchor where
  toEquiv := toPair L
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp]
theorem totalHomeomorph_apply (a : Quiver.Total L.ActionGroupoid) :
    totalHomeomorph L a = ⟨(a.hom.arrow, a.left.val), a.hom.source_eq⟩ := rfl

@[simp]
theorem totalHomeomorph_symm_apply (r : LeftActionPair G L.anchor) :
    (totalHomeomorph L).symm r = ⟨⟨r.1.2⟩, ⟨L.act r⟩, ⟨r.1.1, r.2, rfl⟩⟩ := rfl

/-- The triple inclusion `(p, γ, q)` into `P × Quiver.Total G × P` (`main.tex:524`) is a
topological embedding, confirming that `Quiver.Total L.ActionGroupoid` carries the relative
product topology of `P × G × P`. -/
theorem isEmbedding_toTriple :
    IsEmbedding (fun a : Quiver.Total L.ActionGroupoid ↦
      (a.right.val, a.hom.arrow, a.left.val)) := by
  have hcont : Continuous (fun a : Quiver.Total L.ActionGroupoid ↦
      (a.right.val, a.hom.arrow, a.left.val)) := by
    have h1 : (fun a : Quiver.Total L.ActionGroupoid ↦ a.right.val) =
        L.act ∘ ⇑(totalHomeomorph L) := by
      funext a; exact a.hom.smul_eq.symm
    exact (h1 ▸ L.continuous_act.comp (totalHomeomorph L).continuous).prodMk
      (((continuous_fst.comp continuous_subtype_val).comp (totalHomeomorph L).continuous).prodMk
        ((continuous_snd.comp continuous_subtype_val).comp (totalHomeomorph L).continuous))
  exact IsEmbedding.of_comp hcont (continuous_snd : Continuous
      (Prod.snd : P × Quiver.Total G × P → Quiver.Total G × P))
    (IsEmbedding.subtypeVal.comp (totalHomeomorph L).isEmbedding)

instance instT2Space [T2Space P] : T2Space L.ActionGroupoid :=
  (objectHomeomorph L).symm.t2Space

instance instT2SpaceTotal [T2Space (Quiver.Total G)] [T2Space P] :
    T2Space (Quiver.Total L.ActionGroupoid) :=
  (totalHomeomorph L).symm.t2Space

instance instIsTopologicalGroupoid [TauCeti.IsTopologicalGroupoid G] :
    TauCeti.IsTopologicalGroupoid L.ActionGroupoid where
  continuous_source := continuous_induced_rng.mpr
    ((continuous_snd.comp continuous_subtype_val).comp (totalHomeomorph L).continuous)
  continuous_target := continuous_induced_rng.mpr (by
    refine (L.continuous_act.comp (totalHomeomorph L).continuous).congr fun a ↦ ?_
    exact a.hom.smul_eq)
  continuous_unit := continuous_induced_rng.mpr
    (((TauCeti.IsTopologicalGroupoid.continuous_unit.comp
      (L.continuous_anchor.comp (objectHomeomorph L).continuous)).prodMk
      (objectHomeomorph L).continuous).subtype_mk _)
  continuous_inverse := continuous_induced_rng.mpr (by
    refine (((TauCeti.IsTopologicalGroupoid.continuous_inverse.comp
      ((continuous_fst.comp continuous_subtype_val).comp (totalHomeomorph L).continuous)).prodMk
      (L.continuous_act.comp (totalHomeomorph L).continuous)).subtype_mk fun a ↦
        (L.anchor_act (totalHomeomorph L a)).symm).congr fun a ↦ ?_
    apply Subtype.ext; refine Prod.ext ?_ a.hom.smul_eq
    have hinv : CategoryTheory.inv a.hom = homInv L a.hom :=
      IsIso.inv_eq_of_hom_inv_id (hom_comp_homInv L a.hom)
    exact (congrArg Hom.arrow hinv).symm)
  continuous_comp := continuous_induced_rng.mpr (by
    let C := { p : Quiver.Total L.ActionGroupoid × Quiver.Total L.ActionGroupoid //
      p.1.right = p.2.left }
    let toCompG : C → { r : Quiver.Total G × Quiver.Total G // r.1.right = r.2.left } :=
      fun p ↦ ⟨(p.1.1.hom.arrow, p.1.2.hom.arrow),
        (L.anchor_smul p.1.1.hom.arrow p.1.1.left.val p.1.1.hom.source_eq).symm.trans
          ((congrArg L.anchor (p.1.1.hom.smul_eq.trans (congrArg ActionGroupoid.val p.2))).trans
            p.1.2.hom.source_eq.symm)⟩
    have htoCompG : Continuous toCompG :=
      (((continuous_fst.comp continuous_subtype_val).comp
        ((totalHomeomorph L).continuous.comp
          (continuous_fst.comp continuous_subtype_val))).prodMk
        ((continuous_fst.comp continuous_subtype_val).comp
          ((totalHomeomorph L).continuous.comp
            (continuous_snd.comp continuous_subtype_val)))).subtype_mk _
    refine (((TauCeti.IsTopologicalGroupoid.continuous_comp.comp htoCompG).prodMk
      ((continuous_snd.comp continuous_subtype_val).comp
        ((totalHomeomorph L).continuous.comp
          (continuous_fst.comp continuous_subtype_val)))).subtype_mk fun p ↦
        (Quiver.Total.comp_left p.1.1.hom.arrow p.1.2.hom.arrow (toCompG p).2).trans
          p.1.1.hom.source_eq).congr fun p ↦ ?_
    obtain ⟨⟨⟨q₁, p₁, f⟩, ⟨p₂, m₂, g⟩⟩, hp⟩ := p
    dsimp only at hp; subst hp
    apply Subtype.ext
    simp [toCompG, toPair, totalHomeomorph, Quiver.Total.comp_def, comp_arrow])

/-- **Footnote 3 of Example 2.1 (`\label{ex-action-version}`, `main.tex:527–530`)**:
when `G` is an open locally compact Hausdorff groupoid and `P` is locally compact Hausdorff,
the action groupoid `L.ActionGroupoid` (`G ⋉ P`) has open range and source maps and satisfies
`IsOpenGroupoid` *even when the moment map `L.anchor` is not open*. -/
theorem isOpenGroupoid [IsOpenGroupoid G] [LocallyCompactSpace P] [T2Space P] :
    IsOpenGroupoid L.ActionGroupoid := by
  have := IsOpenGroupoid.t2Space_obj (G := G)
  have := IsOpenGroupoid.locallyCompactSpace_total (G := G)
  have := IsOpenGroupoid.t2Space_total (G := G)
  have hS_closed : IsClosed { q : Quiver.Total G × P | q.1.left = L.anchor q.2 } :=
    isClosed_eq (TauCeti.IsTopologicalGroupoid.continuous_source.comp continuous_fst)
      (L.continuous_anchor.comp continuous_snd)
  have : LocallyCompactSpace (LeftActionPair G L.anchor) :=
    hS_closed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : LocallyCompactSpace (Quiver.Total L.ActionGroupoid) :=
    (totalHomeomorph L).isClosedEmbedding.locallyCompactSpace
  refine IsOpenGroupoid.of_isOpenMap_source ?_
  have hsnd_open : IsOpenMap (fun r : LeftActionPair G L.anchor ↦ r.1.2) := by
    intro W hW
    obtain ⟨W₀, hW₀_open, rfl⟩ := isOpen_induced_iff.mp hW
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨⟨⟨a, q⟩, ha⟩, haW₀, rfl⟩
    obtain ⟨U, V, hU_open, hV_open, haU, hqV, hUV⟩ :=
      isOpen_prod_iff.mp hW₀_open a q haW₀
    refine ⟨V ∩ L.anchor ⁻¹' (Quiver.Total.left '' U),
      fun p' ⟨hp'V, a', ha'U, ha'⟩ ↦
        ⟨⟨(a', p'), ha'⟩, hUV (Set.mk_mem_prod ha'U hp'V), rfl⟩,
      hV_open.inter
        (((IsOpenGroupoid.isOpenMap_source (G := G)) U hU_open).preimage L.continuous_anchor),
      ⟨hqV, a, haU, ha⟩⟩
  have hcomp :
      (Quiver.Total.left : Quiver.Total L.ActionGroupoid → L.ActionGroupoid) =
      ⇑(objectHomeomorph L).symm ∘ (fun r : LeftActionPair G L.anchor ↦ r.1.2) ∘
        ⇑(totalHomeomorph L) := rfl
  rw [hcomp]
  exact (objectHomeomorph L).symm.isOpenMap.comp (hsnd_open.comp (totalHomeomorph L).isOpenMap)

/-- **Example 2.1 (`\label{ex-action-version}`, `main.tex:522–531`)**: for any left groupoid
action `L : LeftGroupoidAction G P`, the action groupoid `L.ActionGroupoid` (`G ⋉ P`) is proper
if and only if `L` is a proper action. -/
theorem isProperGroupoid_iff :
    IsProperGroupoid L.ActionGroupoid ↔ L.IsProper := by
  let eObj := (objectHomeomorph L).prodCongr (objectHomeomorph L)
  have hcomp :
      (fun q : LeftActionPair G L.anchor ↦ (L.act q, q.1.2)) ∘ ⇑(totalHomeomorph L) =
      ⇑(Homeomorph.prodComm P P) ∘ ⇑eObj ∘
        (fun a : Quiver.Total L.ActionGroupoid ↦ (a.left, a.right)) := by
    funext a
    exact Prod.ext a.hom.smul_eq rfl
  dsimp only [IsProperGroupoid]
  rw [LeftGroupoidAction.isProper_iff]
  constructor
  · intro h
    have h1 : IsProperMap
        (((fun q : LeftActionPair G L.anchor ↦ (L.act q, q.1.2)) ∘ ⇑(totalHomeomorph L)) ∘
          ⇑(totalHomeomorph L).symm) := by
      rw [hcomp]
      exact ((Homeomorph.prodComm P P).isProperMap.comp (eObj.isProperMap.comp h)).comp
        (totalHomeomorph L).symm.isProperMap
    have h2 : (fun q : LeftActionPair G L.anchor ↦ (L.act q, q.1.2)) =
        (((fun q : LeftActionPair G L.anchor ↦ (L.act q, q.1.2)) ∘ ⇑(totalHomeomorph L)) ∘
          ⇑(totalHomeomorph L).symm) := by
      funext q; simp
    rwa [← h2] at h1
  · intro h
    have h1 : IsProperMap
        (⇑eObj.symm ∘ ⇑(Homeomorph.prodComm P P).symm ∘
          ((fun q : LeftActionPair G L.anchor ↦ (L.act q, q.1.2)) ∘ ⇑(totalHomeomorph L))) :=
      eObj.symm.isProperMap.comp
        ((Homeomorph.prodComm P P).symm.isProperMap.comp (h.comp (totalHomeomorph L).isProperMap))
    rw [hcomp] at h1
    have h2 : (fun a : Quiver.Total L.ActionGroupoid ↦ (a.left, a.right)) =
        (⇑eObj.symm ∘ ⇑(Homeomorph.prodComm P P).symm ∘
          (⇑(Homeomorph.prodComm P P) ∘ ⇑eObj ∘
            (fun a : Quiver.Total L.ActionGroupoid ↦ (a.left, a.right)))) := by
      funext a
      exact Prod.ext ((objectHomeomorph L).symm_apply_apply a.left).symm
        ((objectHomeomorph L).symm_apply_apply a.right).symm
    rwa [← h2] at h1

end GeneralActionGroupoid

end LeftGroupoidAction.ActionGroupoid

end Papers.arxiv_2203_15620
