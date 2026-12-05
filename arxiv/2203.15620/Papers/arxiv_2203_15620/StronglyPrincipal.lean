module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel W. van Wyk and Dana P. Williams,
"Properties preserved by groupoid equivalence", arXiv:2203.15620 (v1),
https://arxiv.org/abs/2203.15620. Original paper copyright (c) 2022 Daniel W. van Wyk and
Dana P. Williams, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2203_15620.Principal

/-!
# Discrete Triviality and Strongly Principal Groupoids

This module formalizes Section 3.4 (`main.tex:898–1018`) of van Wyk and Williams (*Properties
preserved by groupoid equivalence*, `arXiv:2203.15620v1`):

1. **Renault's discrete triviality of isotropy (`main.tex:898–985`)**:
   `IsDiscretelyTrivialAt`, equivalence with trivial isotropy in Hausdorff étale groupoids
   (`IsEtaleGroupoid.isDiscretelyTrivialAt_iff_subsingleton`), blow-up invariance
   (`isDiscretelyTrivialAt_blowUp_iff`, `\label{lem-discretely-trivial}`), permanence under
   `(G, H)`-equivalence (`isDiscretelyTrivialAt_iff_of_equivalence`,
   `\label{prop-discretely-trivial}`), and equivalence to trivial isotropy for groupoids
   equivalent to étale groupoids (`isDiscretelyTrivialAt_iff_subsingleton_of_equivalent_etale`,
   `\label{cor-discretely-trivial}`).
2. **Strongly topologically and strongly essentially principal groupoids (`main.tex:987–1018`)**:
   `IsStronglyTopologicallyPrincipal`, `IsStronglyEssentiallyPrincipal`
   (`\label{def-str-top-ess-prim}`), coincidence with ordinary principality when equivalent to an
   étale groupoid, blow-up invariance, and permanence under groupoid equivalence
   (`strongly_topologically_and_essentially_principal_of_equivalence`,
   `\label{thm-str-top-ess-prin}`).

## Main declarations

- `Papers.«arxiv-2203.15620».IsDiscretelyTrivialAt`,
  `Papers.«arxiv-2203.15620».IsEtaleGroupoid.isDiscretelyTrivialAt_iff_subsingleton`,
  `Papers.«arxiv-2203.15620».isDiscretelyTrivialAt_blowUp_iff`,
  `Papers.«arxiv-2203.15620».isDiscretelyTrivialAt_iff_of_equivalence`,
  `Papers.«arxiv-2203.15620».isDiscretelyTrivialAt_iff_subsingleton_of_equivalent_etale`.
- `Papers.«arxiv-2203.15620».IsStronglyTopologicallyPrincipal`,
  `Papers.«arxiv-2203.15620».IsStronglyEssentiallyPrincipal`,
  `Papers.«arxiv-2203.15620».strongly_topologically_and_essentially_principal_of_equivalence`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_15620

open CategoryTheory Filter Function Set Topology

section TopologyHelpers

private theorem dense_preimage_of_isOpenMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsOpenMap f) {s : Set Y} (hs : Dense s) : Dense (f ⁻¹' s) :=
  dense_iff_inter_open.mpr fun U hU ⟨x, hxU⟩ ↦
    let ⟨_, ⟨x', hx'U, rfl⟩, hys⟩ := hs.inter_open_nonempty _ (hf U hU) ⟨f x, x, hxU, rfl⟩
    ⟨x', hx'U, hys⟩

private theorem dense_image_of_surjective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf_cont : Continuous f) (hf_surj : Function.Surjective f) {s : Set X}
    (hs : Dense s) : Dense (f '' s) :=
  dense_iff_inter_open.mpr fun V hV ⟨y, hyV⟩ ↦
    let ⟨x, hx⟩ := hf_surj y
    let ⟨x', hx'V, hx's⟩ := hs.inter_open_nonempty _ (hV.preimage hf_cont)
      ⟨x, by rw [Set.mem_preimage, hx]; exact hyV⟩
    ⟨f x', hx'V, x', hx's, rfl⟩

private theorem isOpenMap_restrictPreimage {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsOpenMap f) (F : Set Y) :
    IsOpenMap (F.restrictPreimage f) := by
  intro U hU
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hU
  rw [isOpen_induced_iff]
  refine ⟨f '' W, hf W hW, ?_⟩
  ext ⟨y, hy⟩
  simp only [Set.mem_preimage, Set.mem_image, Subtype.exists, Set.restrictPreimage]
  exact ⟨fun ⟨w, hwW, hfw⟩ ↦ ⟨w, hfw ▸ hy, hwW, Subtype.ext hfw⟩,
    fun ⟨w, _, hwW, h⟩ ↦ ⟨w, hwW, congrArg Subtype.val h⟩⟩

private def restrictObjHomeomorph {A B : Type*} [Category A] [Category B]
    [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace (Quiver.Total A)] [TopologicalSpace (Quiver.Total B)]
    (φ : TopGroupoidIso A B) (F : Set B) : (φ.objHomeomorph ⁻¹' F) ≃ₜ F where
  toFun u := ⟨φ.objHomeomorph u.1, u.2⟩
  invFun v := ⟨φ.objHomeomorph.symm v.1, by simp [v.2]⟩
  left_inv u := Subtype.ext (φ.objHomeomorph.symm_apply_apply u.1)
  right_inv v := Subtype.ext (φ.objHomeomorph.apply_symm_apply v.1)
  continuous_toFun := (φ.objHomeomorph.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (φ.objHomeomorph.symm.continuous.comp continuous_subtype_val).subtype_mk
      (fun v ↦ by simp [v.2])

private theorem topGroupoidIso_isEssentially_of {A B : Type*} [Category A] [Category B]
    [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace (Quiver.Total A)] [TopologicalSpace (Quiver.Total B)]
    (PA : A → Prop) (PB : B → Prop) (φ : TopGroupoidIso A B)
    (hP : ∀ u : A, PA u ↔ PB (φ.objHomeomorph u))
    (hA : ∀ F : Set A, IsClosed F → IsInvariantSubset A F → Dense { u : F | PA u.1 }) :
    ∀ F : Set B, IsClosed F → IsInvariantSubset B F → Dense { v : F | PB v.1 } := by
  intro F hF_closed hF_inv
  let ψ := restrictObjHomeomorph φ F
  have hpre : ψ.symm ⁻¹' { u : φ.objHomeomorph ⁻¹' F | PA u.1 } = { v : F | PB v.1 } := by
    ext v
    have h1 := hP (φ.objHomeomorph.symm v.1)
    change PA (φ.objHomeomorph.symm v.1) ↔ PB v.1
    rw [h1, φ.objHomeomorph.apply_symm_apply]
  rw [← hpre]
  exact dense_preimage_of_isOpenMap ψ.symm.isOpenMap
    (hA _ (hF_closed.preimage φ.objHomeomorph.continuous)
      (IsInvariantSubset.preimage_objHomeomorph φ hF_inv))

end TopologyHelpers

/-! ### 1. Discrete Triviality of Isotropy (`main.tex:898–985`) -/

/-- Renault's discrete triviality (`\cite{ren:jot91}`, `main.tex:898–901`): the isotropy of `G`
is *discretely trivial at `v ∈ G^{(0)}`* if for every compact set `K ⊆ Quiver.Total G`, there is
a neighborhood `V` of `v` such that `K ∩ G(u) ⊆ {u}` for all `u ∈ V`. -/
def IsDiscretelyTrivialAt (G : Type*) [Category G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] (v : G) : Prop :=
  ∀ K : Set (Quiver.Total G), IsCompact K →
    ∃ V ∈ 𝓝 v, ∀ u ∈ V, ∀ a ∈ K, a.left = u → a.right = u → a = ⟨u, u, 𝟙 u⟩

/-- If the isotropy of `G` is discretely trivial at `v`, then `G(v) = {v}` (`main.tex:901–905`). -/
theorem IsDiscretelyTrivialAt.subsingleton_hom {G : Type*} [Category G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] {v : G}
    (hv : IsDiscretelyTrivialAt G v) : Subsingleton (v ⟶ v) := by
  refine ⟨fun f g ↦ ?_⟩
  have hid : ∀ k : v ⟶ v, (⟨v, v, k⟩ : Quiver.Total G) = ⟨v, v, 𝟙 v⟩ := fun k ↦ by
    obtain ⟨V, hV, hspec⟩ := hv {⟨v, v, k⟩} isCompact_singleton
    exact hspec v (mem_of_mem_nhds hV) ⟨v, v, k⟩ (Set.mem_singleton _) rfl rfl
  exact (eq_of_heq (Quiver.Total.mk.inj (hid f)).2.2).trans
    (eq_of_heq (Quiver.Total.mk.inj (hid g)).2.2).symm

/-- **Williams *Tool Kit* Lemma 11.19(c) (`main.tex:905–906`)**: in a Hausdorff étale
groupoid `G`, the isotropy at `v` is discretely trivial if and only if `G(v) = {v}`. -/
theorem IsEtaleGroupoid.isDiscretelyTrivialAt_iff_subsingleton {G : Type*} [Category G]
    [IsGroupoid G] [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    [TauCeti.IsTopologicalGroupoid G] [T2Space (Quiver.Total G)]
    (het : IsEtaleGroupoid G) (v : G) :
    IsDiscretelyTrivialAt G v ↔ Subsingleton (v ⟶ v) := by
  refine ⟨IsDiscretelyTrivialAt.subsingleton_hom, fun hv K hK ↦ ?_⟩
  have := IsTopologicalCategory.t2Space_obj (C := G)
  let R := Set.range fun u : G ↦ (⟨u, u, 𝟙 u⟩ : Quiver.Total G)
  have hR_open : IsOpen R :=
    TauCeti.isOpen_range_unit TauCeti.IsTopologicalGroupoid.continuous_unit
      het.isLocalHomeomorph_source
  let I : Set (Quiver.Total G) := K ∩ Rᶜ ∩ { a : Quiver.Total G | a.left = a.right }
  have hI_comp : IsCompact I :=
    (hK.diff hR_open).inter_right
      (isClosed_eq TauCeti.IsTopologicalGroupoid.continuous_source
        TauCeti.IsTopologicalGroupoid.continuous_target)
  let F : Set G := Quiver.Total.left '' I
  have hF_closed : IsClosed F :=
    (hI_comp.image TauCeti.IsTopologicalGroupoid.continuous_source).isClosed
  have hv_not_F : v ∉ F := by
    rintro ⟨⟨u₁, u₂, g⟩, ⟨⟨_, hnotR⟩, hlr⟩, hlv⟩
    simp only [Set.mem_ofPred_eq] at hlr hlv
    subst u₁
    subst u₂
    have hg : g = 𝟙 v := @Subsingleton.elim _ hv g (𝟙 v)
    exact hnotR ⟨v, by simp [hg]⟩
  refine ⟨Fᶜ, hF_closed.isOpen_compl.mem_nhds hv_not_F, fun u hu a ha hal har ↦ ?_⟩
  by_contra haR
  have ha_notR : a ∈ Rᶜ := by
    rintro ⟨u', hu'⟩
    have hu'u : u' = u := (congrArg Quiver.Total.left hu').trans hal
    subst hu'u
    exact haR hu'.symm
  exact hu ⟨a, ⟨⟨ha, ha_notR⟩, hal.trans har.symm⟩, hal⟩

private theorem topGroupoidIso_isDiscretelyTrivialAt_of {A B : Type*} [Category A] [Category B]
    [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace (Quiver.Total A)] [TopologicalSpace (Quiver.Total B)]
    (φ : TopGroupoidIso A B) (w : A) (hw : IsDiscretelyTrivialAt A w) :
    IsDiscretelyTrivialAt B (φ.objHomeomorph w) := by
  intro K hK
  obtain ⟨V, hV, hspec⟩ := hw (φ.symm.totalHomeomorph '' K)
    (hK.image φ.symm.totalHomeomorph.continuous)
  refine ⟨φ.objHomeomorph '' V, φ.objHomeomorph.isOpenMap.image_mem_nhds hV,
    fun u hu b hb hbl hbr ↦ ?_⟩
  obtain ⟨u', hu', rfl⟩ := hu
  have hb' : φ.symm.totalHomeomorph b ∈ φ.symm.totalHomeomorph '' K := ⟨b, hb, rfl⟩
  have hb'l : (φ.symm.totalHomeomorph b).left = u' := by
    apply φ.objHomeomorph.injective
    rw [← φ.symm.objHomeomorph_left, hbl]
    exact Functor.congr_obj φ.right_inv (φ.objHomeomorph u')
  have hb'r : (φ.symm.totalHomeomorph b).right = u' := by
    apply φ.objHomeomorph.injective
    rw [← φ.symm.objHomeomorph_right, hbr]
    exact Functor.congr_obj φ.right_inv (φ.objHomeomorph u')
  have heq := hspec u' hu' (φ.symm.totalHomeomorph b) hb' hb'l hb'r
  have heq' : φ.totalHomeomorph (φ.totalHomeomorph.symm b) =
      φ.totalHomeomorph ⟨u', u', 𝟙 u'⟩ := congrArg φ.totalHomeomorph heq
  rw [φ.totalHomeomorph.apply_symm_apply] at heq'
  apply Quiver.Total.ext hbl hbr
  refine (Quiver.Total.mk.inj heq').2.2.trans ?_
  exact heq_of_eq (φ.toFun.map_id u')

/-- Topological groupoid isomorphism preserves discrete triviality of isotropy. -/
theorem TopGroupoidIso.isDiscretelyTrivialAt_iff {G H : Type*} [Category G] [Category H]
    [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    (e : TopGroupoidIso G H) (v : G) :
    IsDiscretelyTrivialAt G v ↔ IsDiscretelyTrivialAt H (e.objHomeomorph v) :=
  ⟨fun hv ↦ topGroupoidIso_isDiscretelyTrivialAt_of e v hv, fun hv ↦ by
    have h1 := topGroupoidIso_isDiscretelyTrivialAt_of e.symm (e.objHomeomorph v) hv
    have hv' : e.symm.objHomeomorph (e.objHomeomorph v) = v := Functor.congr_obj e.left_inv v
    rwa [hv'] at h1⟩

/-- **Lemma (`\label{lem-discretely-trivial}`, `main.tex:924–957`)**: if `f : X → G^{(0)}` is a
continuous, open map (in particular a continuous, open surjection), then the isotropy of `G[X]` is
discretely trivial at `y ∈ X` if and only if the isotropy of `G` is discretely trivial at
`f(y)`. -/
theorem isDiscretelyTrivialAt_blowUp_iff {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsOpenGroupoid G]
    {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    {f : X → G} (hf_cont : Continuous f) (hf_open : IsOpenMap f) (y : BlowUp G f) :
    IsDiscretelyTrivialAt (BlowUp G f) y ↔ IsDiscretelyTrivialAt G (f y) := by
  have := IsOpenGroupoid.locallyCompactSpace_obj (G := G)
  have := IsOpenGroupoid.t2Space_obj (G := G)
  have := IsOpenGroupoid.locallyCompactSpace_total (G := G)
  have := IsOpenGroupoid.t2Space_total (G := G)
  have := InducedCategory.isTopologicalGroupoid_of_continuous hf_cont
  have := BlowUp.isOpenGroupoid (G := G) hf_cont hf_open
  have := IsOpenGroupoid.locallyCompactSpace_total (G := BlowUp G f)
  refine ⟨fun hy ↦ ?_, fun hfy C hC ↦ ?_⟩
  · by_contra hnot
    unfold IsDiscretelyTrivialAt at hnot
    push Not at hnot
    obtain ⟨K, hK_comp, hK_bad⟩ := hnot
    let S : Set (Quiver.Total G) :=
      { b ∈ K | b.left = b.right ∧ b ≠ ⟨b.left, b.left, 𝟙 b.left⟩ }
    let ℱ₀ : Filter (Quiver.Total G) :=
      Filter.principal S ⊓ Filter.comap Quiver.Total.left (𝓝 (f y))
    have hℱ₀_ne : ℱ₀.NeBot := by
      rw [Filter.neBot_iff]; intro hemp
      have hbot : (∅ : Set (Quiver.Total G)) ∈ ℱ₀ := hemp.symm ▸ Filter.mem_bot
      obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_inf_iff.mp hbot
      obtain ⟨V, hV, hVB⟩ := Filter.mem_comap.mp hB
      obtain ⟨u, huV, b, hbK, hbl, hbr, hbne⟩ := hK_bad V hV
      have hbS : b ∈ S := ⟨hbK, hbl.trans hbr.symm, fun h ↦ hbne (by rwa [hbl] at h)⟩
      have hmem : b ∈ (∅ : Set (Quiver.Total G)) := by
        rw [hAB]; refine ⟨hA hbS, hVB ?_⟩; change b.left ∈ V; rwa [hbl]
      exact hmem
    obtain ⟨𝒰, h𝒰⟩ := Ultrafilter.exists_le ℱ₀
    have hS_mem : S ∈ (𝒰 : Filter (Quiver.Total G)) :=
      (h𝒰.trans inf_le_left) (Filter.mem_principal_self S)
    obtain ⟨b₀, _, hb₀_lim⟩ := hK_comp.ultrafilter_le_nhds 𝒰
      (Filter.le_principal_iff.mpr (Filter.mem_of_superset hS_mem fun _ hb ↦ hb.1))
    let srcG : Quiver.Total G → G := Quiver.Total.left
    have hl_lim : Tendsto srcG (𝒰 : Filter (Quiver.Total G)) (𝓝 (f y)) :=
      Filter.tendsto_comap.mono_left (h𝒰.trans inf_le_right)
    have hb₀_l : b₀.left = f y := tendsto_nhds_unique
      ((TauCeti.IsTopologicalGroupoid.continuous_source.tendsto b₀).comp hb₀_lim) hl_lim
    have hb₀_r : b₀.right = f y := tendsto_nhds_unique
      (((TauCeti.IsTopologicalGroupoid.continuous_target.tendsto b₀).comp hb₀_lim).congr'
        (Filter.mem_of_superset hS_mem fun _ hb ↦ hb.2.1.symm)) hl_lim
    let 𝒢₀ : Filter X := 𝓝 (y : X) ⊓ Filter.comap f (Filter.map srcG 𝒰)
    have h𝒢₀_ne : 𝒢₀.NeBot := by
      rw [Filter.neBot_iff]; intro hemp
      have hbot : (∅ : Set X) ∈ 𝒢₀ := hemp.symm ▸ Filter.mem_bot
      obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_inf_iff.mp hbot
      obtain ⟨U, hU, hUB⟩ := Filter.mem_comap.mp hB
      have h1 : f '' A ∈ Filter.map srcG 𝒰 :=
        hl_lim (isOpenMap_iff_nhds_le.mp hf_open y (Filter.image_mem_map hA))
      have : (Filter.map srcG 𝒰).NeBot := Filter.map_neBot
      obtain ⟨_, ⟨x, hxA, rfl⟩, hxU⟩ := Filter.nonempty_of_mem (Filter.inter_mem h1 hU)
      have hmem : x ∈ (∅ : Set X) := by rw [hAB]; exact ⟨hxA, hUB hxU⟩
      exact hmem
    obtain ⟨𝒱, h𝒱⟩ := Ultrafilter.exists_le 𝒢₀
    have hv_lim : Tendsto id (𝒱 : Filter X) (𝓝 (y : X)) := h𝒱.trans inf_le_left
    have hv_eq : Filter.map f 𝒱 = Filter.map srcG 𝒰 :=
      Ultrafilter.unique (𝒰.map srcG) (Filter.map_le_iff_le_comap.mpr (h𝒱.trans inf_le_right))
    let FP := { p : X × Quiver.Total G // f p.1 = p.2.left }
    let 𝒲₀ : Filter FP :=
      Filter.comap (fun p : FP ↦ p.1.1) 𝒱 ⊓ Filter.comap (fun p : FP ↦ p.1.2) 𝒰
    have h𝒲₀_ne : 𝒲₀.NeBot := by
      rw [Filter.neBot_iff]; intro hemp
      have hbot : (∅ : Set FP) ∈ 𝒲₀ := hemp.symm ▸ Filter.mem_bot
      obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_inf_iff.mp hbot
      obtain ⟨S₁, hS₁V, hS₁A⟩ := Filter.mem_comap.mp hA
      obtain ⟨S₂, hS₂U, hS₂B⟩ := Filter.mem_comap.mp hB
      have h1 : f '' S₁ ∈ Filter.map f 𝒱 := Filter.image_mem_map hS₁V
      have h2 : srcG '' S₂ ∈ Filter.map srcG 𝒰 := Filter.image_mem_map hS₂U
      rw [hv_eq] at h1
      have : (Filter.map srcG 𝒰).NeBot := Filter.map_neBot
      obtain ⟨_, ⟨x, hxS₁, rfl⟩, ⟨b, hbS₂, hbx⟩⟩ := Filter.nonempty_of_mem (Filter.inter_mem h1 h2)
      have hmem : (⟨(x, b), hbx.symm⟩ : FP) ∈ (∅ : Set FP) := by
        rw [hAB]; exact ⟨hS₁A hxS₁, hS₂B hbS₂⟩
      exact hmem
    obtain ⟨𝒲, h𝒲⟩ := Ultrafilter.exists_le 𝒲₀
    have hw_x : Tendsto (fun p : FP ↦ p.1.1) (𝒲 : Filter FP) (𝓝 (y : X)) :=
      hv_lim.comp (Filter.tendsto_comap.mono_left (h𝒲.trans inf_le_left))
    have hw_u : Filter.map (fun p : FP ↦ p.1.2) 𝒲 = 𝒰 :=
      Ultrafilter.unique 𝒰 (Filter.map_le_iff_le_comap.mpr (h𝒲.trans inf_le_right))
    have hw_b : Tendsto (fun p : FP ↦ p.1.2) (𝒲 : Filter FP) (𝓝 b₀) :=
      (Filter.tendsto_comap.mono_left (h𝒲.trans inf_le_right)).mono_right hb₀_lim
    let FP_S := { p : FP // p.1.2 ∈ S }
    have hFPS_mem : { p : FP | p.1.2 ∈ S } ∈ (𝒲 : Filter FP) := by
      rw [← hw_u] at hS_mem; exact hS_mem
    let 𝒬 : Filter FP_S := Filter.comap Subtype.val 𝒲
    have h𝒬_ne : 𝒬.NeBot := Filter.comap_neBot fun T hT ↦ by
      obtain ⟨p, hpT, hpS⟩ := Filter.nonempty_of_mem (Filter.inter_mem hT hFPS_mem)
      exact ⟨⟨p, hpS⟩, hpT⟩
    let FP_eq := { p : FP // p.1.2.left = p.1.2.right }
    let σ' : FP_eq → Quiver.Total (BlowUp G f) := fun q ↦
      ⟨q.1.1.1, q.1.1.1, InducedCategory.homMk
        (Quiver.homOfEq q.1.1.2.hom q.1.2.symm (q.1.2.trans q.2).symm)⟩
    let p₀ : FP_eq := ⟨⟨(y, b₀), hb₀_l.symm⟩, hb₀_l.trans hb₀_r.symm⟩
    let σ₀ : Quiver.Total (BlowUp G f) := σ' p₀
    have hσ'_cont : Continuous σ' := by
      rw [InducedCategory.continuous_total_iff (f := f)]
      refine ⟨continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val),
        continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val), ?_⟩
      refine (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).congr
        fun q ↦ ?_
      have hl : q.1.1.2.left = ((inducedFunctor f).toPrefunctor.mapTotal (σ' q)).left :=
        q.1.2.symm
      have hr : q.1.1.2.right = ((inducedFunctor f).toPrefunctor.mapTotal (σ' q)).right :=
        (q.1.2.trans q.2).symm
      exact Quiver.Total.ext hl hr (Quiver.homOfEq_heq _ _ _).symm
    let ι : FP_S → FP_eq := fun q ↦ ⟨q.1, q.2.2.1⟩
    let σ : FP_S → Quiver.Total (BlowUp G f) := σ' ∘ ι
    have hι_lim : Tendsto ι 𝒬 (𝓝 p₀) :=
      tendsto_subtype_rng.mpr (tendsto_subtype_rng.mpr
        ((hw_x.comp Filter.tendsto_comap).prodMk_nhds (hw_b.comp Filter.tendsto_comap)))
    have hσ_lim : Tendsto σ 𝒬 (𝓝 σ₀) := (hσ'_cont.tendsto p₀).comp hι_lim
    obtain ⟨C, hC_comp, hC_nhds⟩ := exists_compact_mem_nhds σ₀
    obtain ⟨V', hV', hspec⟩ := hy C hC_comp
    have hx_ev : ∀ᶠ q : FP_S in 𝒬, (q.1.1.1 : BlowUp G f) ∈ V' :=
      (hw_x.comp Filter.tendsto_comap) hV'
    have hσ_ev : ∀ᶠ q : FP_S in 𝒬, σ q ∈ C := hσ_lim hC_nhds
    obtain ⟨q, hqV', hqC⟩ := Filter.nonempty_of_mem (Filter.inter_mem hx_ev hσ_ev)
    let u_b : BlowUp G f := (InducedCategory.objectHomeomorph f).symm q.1.1.1
    have hu_b : (u_b : X) = q.1.1.1 := InducedCategory.objectHomeomorph_symm_apply f q.1.1.1
    have hqV'_b : u_b ∈ V' := by rw [hu_b]; exact hqV'
    have hσ_id : σ q = ⟨u_b, u_b, 𝟙 u_b⟩ :=
      hspec u_b hqV'_b (σ q) hqC hu_b.symm hu_b.symm
    have hhom_id : (σ q).hom ≍ (𝟙 u_b : u_b ⟶ u_b) :=
      (Quiver.Total.mk.inj hσ_id).2.2
    have hhom_id' :
        Quiver.homOfEq q.1.1.2.hom q.1.2.symm (q.1.2.trans q.2.2.1).symm = 𝟙 (f q.1.1.1) := by
      have hid_heq : (𝟙 u_b : u_b ⟶ u_b).hom ≍ (𝟙 (f q.1.1.1) : f q.1.1.1 ⟶ f q.1.1.1) := by
        have hfu : f u_b = f q.1.1.1 := congrArg f hu_b
        change (𝟙 (f u_b) : f u_b ⟶ f u_b) ≍ (𝟙 (f q.1.1.1) : f q.1.1.1 ⟶ f q.1.1.1)
        rw [hfu]
      have hproj : ∀ {x₁ x₂ : BlowUp G f} (_ : x₁ = x₂) (φ₁ : x₁ ⟶ x₁) (φ₂ : x₂ ⟶ x₂),
          φ₁ ≍ φ₂ → φ₁.hom ≍ φ₂.hom := by
        rintro _ _ rfl φ₁ φ₂ hφ; obtain rfl := eq_of_heq hφ; exact HEq.rfl
      exact eq_of_heq ((hproj hu_b.symm (σ q).hom (𝟙 u_b) hhom_id).trans hid_heq)
    clear hx_ev hσ_ev hqV' hqC hqV'_b hσ_id hhom_id hu_b u_b
    rcases q with ⟨⟨⟨x, ⟨u₁, u₂, g⟩⟩, hfx⟩, _, hlr, hnot_id⟩
    dsimp only at hfx hlr hhom_id'
    subst u₂
    refine hnot_id (Quiver.Total.ext rfl rfl ?_)
    have h1 : g ≍ Quiver.homOfEq g hfx.symm hfx.symm := (Quiver.homOfEq_heq _ _ _).symm
    refine h1.trans ?_
    rw [hhom_id']
    have h2 : ∀ (u w : G) (huw : u = w), (𝟙 u : u ⟶ u) ≍ (𝟙 w : w ⟶ w) :=
      fun u w huw ↦ by cases huw; exact HEq.rfl
    exact h2 (f x) u₁ hfx
  · let cphi : Quiver.Total (BlowUp G f) → Quiver.Total G :=
      (inducedFunctor f).toPrefunctor.mapTotal
    obtain ⟨V, hV, hspec⟩ := hfy (cphi '' C)
      (hC.image (InducedCategory.continuous_mapTotal_inducedFunctor f))
    refine ⟨f ⁻¹' V, hf_cont.continuousAt.preimage_mem_nhds hV, fun x hx a ha hal har ↦ ?_⟩
    have hcphi := hspec (f x) hx (cphi a) ⟨a, ha, rfl⟩ (congrArg f hal) (congrArg f har)
    obtain ⟨x₁, x₂, φ⟩ := a
    dsimp only at hal har
    subst x₁
    subst x₂
    have hhom : φ.hom = 𝟙 (f x) := eq_of_heq (Quiver.Total.mk.inj hcphi).2.2
    have hφ : φ = 𝟙 (x : BlowUp G f) := InducedCategory.hom_ext hhom
    subst hφ
    rfl

/-- Private helper constructing the canonical topological groupoid isomorphism
`BlowUp G E.left.anchor ≃ₜ BlowUp H E.right.anchor` (`\eqref{eq:2}`, `main.tex:964–968`)
associated to a `(G, H)`-equivalence `E` on `Z`, sending `z` to `z`. -/
private noncomputable def groupoidEquivalenceBlowUpIso
    {G : Type*} {H : Type*} [Category G] [IsGroupoid G] [Category H] [IsGroupoid H]
    [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    [IsOpenGroupoid G] [IsOpenGroupoid H]
    {Z : Type*} [TopologicalSpace Z] (E : GroupoidEquivalence G H Z) :
    TopGroupoidIso (BlowUp G E.left.anchor) (BlowUp H E.right.anchor) := by
  have := IsOpenGroupoid.locallyCompactSpace_obj (G := G)
  have := IsOpenGroupoid.t2Space_obj (G := G)
  have := IsOpenGroupoid.locallyCompactSpace_total (G := G)
  have := IsOpenGroupoid.t2Space_total (G := G)
  have := IsOpenGroupoid.locallyCompactSpace_obj (G := H)
  have := IsOpenGroupoid.t2Space_obj (G := H)
  have := IsOpenGroupoid.locallyCompactSpace_total (G := H)
  have := IsOpenGroupoid.t2Space_total (G := H)
  have := E.locallyCompactSpace; have := E.t2Space
  have := InducedCategory.isTopologicalGroupoid_of_continuous E.left.continuous_anchor
  have := InducedCategory.isTopologicalGroupoid_of_continuous E.right.continuous_anchor
  let fwdPair : ∀ {z w : Z}, (E.left.anchor z ⟶ E.left.anchor w) →
      { pair : Z × Z // E.right.orbitSetoid pair.1 pair.2 } := fun {z w} γhom ↦
    ⟨(w, E.left.smul ⟨E.left.anchor z, E.left.anchor w, γhom⟩ z rfl),
      (E.left_anchor_eq_iff w _).mp
        (E.left.anchor_smul ⟨E.left.anchor z, E.left.anchor w, γhom⟩ z rfl).symm⟩
  have hfwd_l : ∀ {z w : Z} (γhom : E.left.anchor z ⟶ E.left.anchor w),
      (E.right.trans (fwdPair γhom)).left = E.right.anchor z := fun {z w} γhom ↦
    (E.right.anchor_smul w _ (E.right.trans_right (fwdPair γhom))).symm.trans
      ((congrArg E.right.anchor (E.right.trans_smul (fwdPair γhom))).trans
        (E.right_anchor_left_smul ⟨E.left.anchor z, E.left.anchor w, γhom⟩ z rfl))
  let fwdMap : ∀ {z w : Z}, (E.left.anchor z ⟶ E.left.anchor w) →
      (E.right.anchor z ⟶ E.right.anchor w) := fun {z w} γhom ↦
    Quiver.homOfEq (E.right.trans (fwdPair γhom)).hom (hfwd_l γhom)
      (E.right.trans_right (fwdPair γhom)).symm
  let bwdPair : ∀ {z w : Z}, (E.right.anchor z ⟶ E.right.anchor w) →
      { pair : Z × Z // E.left.orbitSetoid pair.1 pair.2 } := fun {z w} ηhom ↦
    ⟨(E.right.smul w ⟨E.right.anchor z, E.right.anchor w, ηhom⟩ rfl, z),
      (E.right_anchor_eq_iff _ z).mp
        (E.right.anchor_smul w ⟨E.right.anchor z, E.right.anchor w, ηhom⟩ rfl)⟩
  have hbwd_r : ∀ {z w : Z} (ηhom : E.right.anchor z ⟶ E.right.anchor w),
      (E.left.trans (bwdPair ηhom)).right = E.left.anchor w := fun {z w} ηhom ↦
    (E.left.anchor_smul _ z (E.left.trans_left (bwdPair ηhom))).symm.trans
      ((congrArg E.left.anchor (E.left.trans_smul (bwdPair ηhom))).trans
        (E.left_anchor_right_smul w ⟨E.right.anchor z, E.right.anchor w, ηhom⟩ rfl))
  let bwdMap : ∀ {z w : Z}, (E.right.anchor z ⟶ E.right.anchor w) →
      (E.left.anchor z ⟶ E.left.anchor w) := fun {z w} ηhom ↦
    Quiver.homOfEq (E.left.trans (bwdPair ηhom)).hom (E.left.trans_left (bwdPair ηhom))
      (hbwd_r ηhom)
  have hfwd_spec : ∀ {z w : Z} (γhom : E.left.anchor z ⟶ E.left.anchor w),
      E.right.smul w ⟨E.right.anchor z, E.right.anchor w, fwdMap γhom⟩ rfl =
        E.left.smul ⟨E.left.anchor z, E.left.anchor w, γhom⟩ z rfl := fun {z w} γhom ↦ by
    have heq : (⟨E.right.anchor z, E.right.anchor w, fwdMap γhom⟩ : Quiver.Total H) =
        E.right.trans (fwdPair γhom) :=
      Quiver.Total.ext (hfwd_l γhom).symm (E.right.trans_right (fwdPair γhom))
        (Quiver.homOfEq_heq (hfwd_l γhom) (E.right.trans_right (fwdPair γhom)).symm _)
    exact (by congr 1 : E.right.smul w ⟨E.right.anchor z, E.right.anchor w, fwdMap γhom⟩ rfl =
      E.right.smul w (E.right.trans (fwdPair γhom)) (E.right.trans_right (fwdPair γhom))).trans
        (E.right.trans_smul (fwdPair γhom))
  have hbwd_spec : ∀ {z w : Z} (ηhom : E.right.anchor z ⟶ E.right.anchor w),
      E.left.smul ⟨E.left.anchor z, E.left.anchor w, bwdMap ηhom⟩ z rfl =
        E.right.smul w ⟨E.right.anchor z, E.right.anchor w, ηhom⟩ rfl := fun {z w} ηhom ↦ by
    have heq : (⟨E.left.anchor z, E.left.anchor w, bwdMap ηhom⟩ : Quiver.Total G) =
        E.left.trans (bwdPair ηhom) :=
      Quiver.Total.ext (E.left.trans_left (bwdPair ηhom)).symm (hbwd_r ηhom).symm
        (Quiver.homOfEq_heq (E.left.trans_left (bwdPair ηhom)) (hbwd_r ηhom) _)
    exact (by congr 1 : E.left.smul ⟨E.left.anchor z, E.left.anchor w, bwdMap ηhom⟩ z rfl =
      E.left.smul (E.left.trans (bwdPair ηhom)) z (E.left.trans_left (bwdPair ηhom))).trans
        (E.left.trans_smul (bwdPair ηhom))
  have hfwd_unique : ∀ {z w : Z} (γhom : E.left.anchor z ⟶ E.left.anchor w)
      (ηhom : E.right.anchor z ⟶ E.right.anchor w),
      E.right.smul w ⟨E.right.anchor z, E.right.anchor w, ηhom⟩ rfl =
        E.left.smul ⟨E.left.anchor z, E.left.anchor w, γhom⟩ z rfl → fwdMap γhom = ηhom :=
    fun {z w} γhom ηhom hsmul ↦
      eq_of_heq (Quiver.Total.mk.inj
        (E.right.eq_of_smul_eq E.right_free rfl rfl ((hfwd_spec γhom).trans hsmul.symm))).2.2
  have hbwd_unique : ∀ {z w : Z} (ηhom : E.right.anchor z ⟶ E.right.anchor w)
      (γhom : E.left.anchor z ⟶ E.left.anchor w),
      E.left.smul ⟨E.left.anchor z, E.left.anchor w, γhom⟩ z rfl =
        E.right.smul w ⟨E.right.anchor z, E.right.anchor w, ηhom⟩ rfl → bwdMap ηhom = γhom :=
    fun {z w} ηhom γhom hsmul ↦
      eq_of_heq (Quiver.Total.mk.inj
        (E.left.eq_of_smul_eq E.left_free rfl rfl ((hbwd_spec ηhom).trans hsmul.symm))).2.2
  let objF : BlowUp G E.left.anchor → BlowUp H E.right.anchor := fun z ↦
    (InducedCategory.objectHomeomorph E.right.anchor).symm
      (InducedCategory.objectHomeomorph E.left.anchor z)
  let objFinv : BlowUp H E.right.anchor → BlowUp G E.left.anchor := fun z ↦
    (InducedCategory.objectHomeomorph E.left.anchor).symm
      (InducedCategory.objectHomeomorph E.right.anchor z)
  have hobjF_val : ∀ z : BlowUp G E.left.anchor, (objF z : Z) = (z : Z) := fun z ↦
    (InducedCategory.objectHomeomorph_symm_apply _ _).trans
      (InducedCategory.objectHomeomorph_apply _ _)
  have hobjFinv_val : ∀ z : BlowUp H E.right.anchor, (objFinv z : Z) = (z : Z) := fun z ↦
    (InducedCategory.objectHomeomorph_symm_apply _ _).trans
      (InducedCategory.objectHomeomorph_apply _ _)
  have hobjF_anc : ∀ z : BlowUp G E.left.anchor, E.right.anchor (objF z) = E.right.anchor z :=
    fun z ↦ congrArg E.right.anchor (hobjF_val z)
  have hobjFinv_anc : ∀ z : BlowUp H E.right.anchor, E.left.anchor (objFinv z) = E.left.anchor z :=
    fun z ↦ congrArg E.left.anchor (hobjFinv_val z)
  have hobjFinv_F : ∀ z : BlowUp G E.left.anchor, objFinv (objF z) = z := fun z ↦ by
    dsimp only [objFinv, objF]
    rw [InducedCategory.objectHomeomorph_symm_apply, InducedCategory.objectHomeomorph_apply,
      InducedCategory.objectHomeomorph_symm_apply, InducedCategory.objectHomeomorph_apply]
  have hobjF_Finv : ∀ z : BlowUp H E.right.anchor, objF (objFinv z) = z := fun z ↦ by
    dsimp only [objF, objFinv]
    rw [InducedCategory.objectHomeomorph_symm_apply, InducedCategory.objectHomeomorph_apply,
      InducedCategory.objectHomeomorph_symm_apply, InducedCategory.objectHomeomorph_apply]
  have homEq_idH : ∀ {a b : H} (h : a = b), Quiver.homOfEq (𝟙 a) h h = 𝟙 b := by
    rintro _ _ rfl; rfl
  have homEq_compH : ∀ {a b c a' b' c' : H} (f : a ⟶ b) (g : b ⟶ c)
      (ha : a = a') (hb : b = b') (hc : c = c'),
      Quiver.homOfEq (f ≫ g) ha hc = Quiver.homOfEq f ha hb ≫ Quiver.homOfEq g hb hc := by
    rintro _ _ _ _ _ _ _ _ rfl rfl rfl; rfl
  have homEq_idG : ∀ {a b : G} (h : a = b), Quiver.homOfEq (𝟙 a) h h = 𝟙 b := by
    rintro _ _ rfl; rfl
  have homEq_compG : ∀ {a b c a' b' c' : G} (f : a ⟶ b) (g : b ⟶ c)
      (ha : a = a') (hb : b = b') (hc : c = c'),
      Quiver.homOfEq (f ≫ g) ha hc = Quiver.homOfEq f ha hb ≫ Quiver.homOfEq g hb hc := by
    rintro _ _ _ _ _ _ _ _ rfl rfl rfl; rfl
  let F : BlowUp G E.left.anchor ⥤ BlowUp H E.right.anchor :=
    { obj := objF
      map := fun {z w} γ ↦ InducedCategory.homMk
        (Quiver.homOfEq (fwdMap γ.hom) (hobjF_anc z).symm (hobjF_anc w).symm)
      map_id := fun z ↦ InducedCategory.hom_ext (by
        have hid : fwdMap (𝟙 (E.left.anchor z)) = 𝟙 (E.right.anchor z) :=
          hfwd_unique (𝟙 _) (𝟙 _) ((E.right.act_one z).trans (E.left.one_act z).symm)
        simp only [InducedCategory.homMk_hom, InducedCategory.id_hom, hid]
        exact homEq_idH (hobjF_anc z).symm)
      map_comp := fun {z₁ z₂ z₃} γ₁ γ₂ ↦ InducedCategory.hom_ext (by
        simp only [InducedCategory.homMk_hom, InducedCategory.comp_hom]
        have hcomp : fwdMap (γ₁.hom ≫ γ₂.hom) = fwdMap γ₁.hom ≫ fwdMap γ₂.hom := by
          refine hfwd_unique (γ₁ ≫ γ₂).hom (fwdMap γ₁.hom ≫ fwdMap γ₂.hom) ?_
          let g₁ : Quiver.Total G := ⟨E.left.anchor z₁, E.left.anchor z₂, γ₁.hom⟩
          let g₂ : Quiver.Total G := ⟨E.left.anchor z₂, E.left.anchor z₃, γ₂.hom⟩
          let h₁ : Quiver.Total H := ⟨E.right.anchor z₁, E.right.anchor z₂, fwdMap γ₁.hom⟩
          let h₂ : Quiver.Total H := ⟨E.right.anchor z₂, E.right.anchor z₃, fwdMap γ₂.hom⟩
          calc E.right.smul z₃ ⟨E.right.anchor z₁, E.right.anchor z₃,
                  fwdMap γ₁.hom ≫ fwdMap γ₂.hom⟩ rfl
              = E.right.smul z₃ (h₁.comp h₂ rfl) (Quiver.Total.comp_right h₁ h₂ rfl).symm := by
                  congr 1; simp only [Quiver.Total.comp_def, eqToHom_refl, Category.id_comp]; rfl
            _ = E.right.smul (E.right.smul z₃ h₂ rfl) h₁ (E.right.anchor_smul z₃ h₂ rfl) :=
                  E.right.act_comp z₃ h₁ h₂ rfl rfl
            _ = E.right.smul (E.left.smul g₂ z₂ rfl) h₁
                  ((E.right_anchor_left_smul g₂ z₂ rfl).trans rfl) := by
                  congr 1; exact hfwd_spec γ₂.hom
            _ = E.left.smul g₂ (E.right.smul z₂ h₁ rfl)
                  (E.left_anchor_right_smul z₂ h₁ rfl).symm := E.smul_comm g₂ z₂ h₁ rfl rfl
            _ = E.left.smul g₂ (E.left.smul g₁ z₁ rfl) (E.left.anchor_smul g₁ z₁ rfl).symm := by
                  congr 1; exact hfwd_spec γ₁.hom
            _ = E.left.smul (g₁.comp g₂ rfl) z₁ (Quiver.Total.comp_left g₁ g₂ rfl) :=
                  (E.left.comp_act g₁ g₂ z₁ rfl rfl).symm
            _ = E.left.smul ⟨E.left.anchor z₁, E.left.anchor z₃, (γ₁ ≫ γ₂).hom⟩ z₁ rfl := by
                  congr 1; simp only [Quiver.Total.comp_def, eqToHom_refl, Category.id_comp]; rfl
        rw [hcomp]
        exact homEq_compH _ _ (hobjF_anc z₁).symm (hobjF_anc z₂).symm (hobjF_anc z₃).symm) }
  let Finv : BlowUp H E.right.anchor ⥤ BlowUp G E.left.anchor :=
    { obj := objFinv
      map := fun {z w} η ↦ InducedCategory.homMk
        (Quiver.homOfEq (bwdMap η.hom) (hobjFinv_anc z).symm (hobjFinv_anc w).symm)
      map_id := fun z ↦ InducedCategory.hom_ext (by
        have hid : bwdMap (𝟙 (E.right.anchor z)) = 𝟙 (E.left.anchor z) :=
          hbwd_unique (𝟙 _) (𝟙 _) ((E.left.one_act z).trans (E.right.act_one z).symm)
        simp only [InducedCategory.homMk_hom, InducedCategory.id_hom, hid]
        exact homEq_idG (hobjFinv_anc z).symm)
      map_comp := fun {z₁ z₂ z₃} η₁ η₂ ↦ InducedCategory.hom_ext (by
        simp only [InducedCategory.homMk_hom, InducedCategory.comp_hom]
        have hcomp : bwdMap (η₁.hom ≫ η₂.hom) = bwdMap η₁.hom ≫ bwdMap η₂.hom := by
          refine hbwd_unique (η₁ ≫ η₂).hom (bwdMap η₁.hom ≫ bwdMap η₂.hom) ?_
          let h₁ : Quiver.Total H := ⟨E.right.anchor z₁, E.right.anchor z₂, η₁.hom⟩
          let h₂ : Quiver.Total H := ⟨E.right.anchor z₂, E.right.anchor z₃, η₂.hom⟩
          let g₁ : Quiver.Total G := ⟨E.left.anchor z₁, E.left.anchor z₂, bwdMap η₁.hom⟩
          let g₂ : Quiver.Total G := ⟨E.left.anchor z₂, E.left.anchor z₃, bwdMap η₂.hom⟩
          calc E.left.smul ⟨E.left.anchor z₁, E.left.anchor z₃,
                  bwdMap η₁.hom ≫ bwdMap η₂.hom⟩ z₁ rfl
              = E.left.smul (g₁.comp g₂ rfl) z₁ (Quiver.Total.comp_left g₁ g₂ rfl) := by
                  congr 1; simp only [Quiver.Total.comp_def, eqToHom_refl, Category.id_comp]; rfl
            _ = E.left.smul g₂ (E.left.smul g₁ z₁ rfl) (E.left.anchor_smul g₁ z₁ rfl).symm :=
                  E.left.comp_act g₁ g₂ z₁ rfl rfl
            _ = E.left.smul g₂ (E.right.smul z₂ h₁ rfl)
                  (E.left_anchor_right_smul z₂ h₁ rfl).symm := by
                  congr 1; exact hbwd_spec η₁.hom
            _ = E.right.smul (E.left.smul g₂ z₂ rfl) h₁
                  ((E.right_anchor_left_smul g₂ z₂ rfl).trans rfl) :=
                  (E.smul_comm g₂ z₂ h₁ rfl rfl).symm
            _ = E.right.smul (E.right.smul z₃ h₂ rfl) h₁
                  (E.right.anchor_smul z₃ h₂ rfl) := by congr 1; exact hbwd_spec η₂.hom
            _ = E.right.smul z₃ (h₁.comp h₂ rfl) (Quiver.Total.comp_right h₁ h₂ rfl).symm :=
                  (E.right.act_comp z₃ h₁ h₂ rfl rfl).symm
            _ = E.right.smul z₃ ⟨E.right.anchor z₁, E.right.anchor z₃, (η₁ ≫ η₂).hom⟩ rfl := by
                  congr 1; simp only [Quiver.Total.comp_def, eqToHom_refl, Category.id_comp]; rfl
        rw [hcomp]
        exact homEq_compG _ _ (hobjFinv_anc z₁).symm
          (hobjFinv_anc z₂).symm (hobjFinv_anc z₃).symm) }
  have hobjF_cont : Continuous objF :=
    (InducedCategory.objectHomeomorph E.right.anchor).symm.continuous.comp
      (InducedCategory.objectHomeomorph E.left.anchor).continuous
  have hobjFinv_cont : Continuous objFinv :=
    (InducedCategory.objectHomeomorph E.left.anchor).symm.continuous.comp
      (InducedCategory.objectHomeomorph E.right.anchor).continuous
  have hbwd_heq : ∀ {fz fw z w : Z} (_ : fz = z) (_ : fw = w)
      {g : E.right.anchor fz ⟶ E.right.anchor fw} {g' : E.right.anchor z ⟶ E.right.anchor w},
      g ≍ g' → bwdMap (z := fz) (w := fw) g ≍ bwdMap (z := z) (w := w) g' := by
    rintro _ _ _ _ rfl rfl g g' hg; obtain rfl := eq_of_heq hg; exact HEq.rfl
  have hfwd_heq : ∀ {fz fw z w : Z} (_ : fz = z) (_ : fw = w)
      {g : E.left.anchor fz ⟶ E.left.anchor fw} {g' : E.left.anchor z ⟶ E.left.anchor w},
      g ≍ g' → fwdMap (z := fz) (w := fw) g ≍ fwdMap (z := z) (w := w) g' := by
    rintro _ _ _ _ rfl rfl g g' hg; obtain rfl := eq_of_heq hg; exact HEq.rfl
  refine
    { toFun := F
      invFun := Finv
      left_inv := CategoryTheory.Functor.ext hobjFinv_F (fun {z w} γ ↦ InducedCategory.hom_ext (by
        simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
          F, Finv, InducedCategory.homMk_hom]
        have h1 : bwdMap (fwdMap γ.hom) = γ.hom :=
          hbwd_unique (fwdMap γ.hom) γ.hom (hfwd_spec γ.hom).symm
        have hrhs : ∀ (z' w' : BlowUp G E.left.anchor) (hz : z' = z) (hw : w' = w),
            (eqToHom hz ≫ γ ≫ eqToHom hw.symm).hom ≍ γ.hom := by
          rintro _ _ rfl rfl; simp only [eqToHom_refl, Category.id_comp, Category.comp_id, HEq.rfl]
        exact eq_of_heq ((Quiver.homOfEq_heq _ _ _).trans
          ((hbwd_heq (hobjF_val z) (hobjF_val w)
            (Quiver.homOfEq_heq (hobjF_anc z).symm (hobjF_anc w).symm (fwdMap γ.hom))).trans
            ((heq_of_eq h1).trans (hrhs _ _ (hobjFinv_F z) (hobjFinv_F w)).symm)))))
      right_inv := CategoryTheory.Functor.ext hobjF_Finv (fun {z w} η ↦ InducedCategory.hom_ext (by
        simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
          F, Finv, InducedCategory.homMk_hom]
        have h1 : fwdMap (bwdMap η.hom) = η.hom :=
          hfwd_unique (bwdMap η.hom) η.hom (hbwd_spec η.hom).symm
        have hrhs : ∀ (z' w' : BlowUp H E.right.anchor) (hz : z' = z) (hw : w' = w),
            (eqToHom hz ≫ η ≫ eqToHom hw.symm).hom ≍ η.hom := by
          rintro _ _ rfl rfl; simp only [eqToHom_refl, Category.id_comp, Category.comp_id, HEq.rfl]
        exact eq_of_heq ((Quiver.homOfEq_heq _ _ _).trans
          ((hfwd_heq (hobjFinv_val z) (hobjFinv_val w)
            (Quiver.homOfEq_heq (hobjFinv_anc z).symm (hobjFinv_anc w).symm (bwdMap η.hom))).trans
            ((heq_of_eq h1).trans (hrhs _ _ (hobjF_Finv z) (hobjF_Finv w)).symm)))))
      continuous_toFun := by
        rw [Functor.isTopologicallyContinuous_iff_continuous_mapTotal,
          InducedCategory.continuous_total_iff]
        refine ⟨hobjF_cont.comp InducedCategory.continuous_source,
          hobjF_cont.comp InducedCategory.continuous_target, ?_⟩
        let toOrb : Quiver.Total (BlowUp G E.left.anchor) →
            { pair : Z × Z // E.right.orbitSetoid pair.1 pair.2 } := fun a ↦
          let γa : Quiver.Total G := ⟨E.left.anchor a.left, E.left.anchor a.right, a.hom.hom⟩
          ⟨(a.right, E.left.smul γa a.left rfl),
            (E.left_anchor_eq_iff a.right _).mp (E.left.anchor_smul γa a.left rfl).symm⟩
        have htoOrb : Continuous toOrb :=
          continuous_induced_rng.mpr (Continuous.prodMk InducedCategory.continuous_target
            (E.left.continuous_act.comp
              (((InducedCategory.continuous_mapTotal_inducedFunctor E.left.anchor).prodMk
                InducedCategory.continuous_source).subtype_mk _)))
        refine ((E.right.continuous_trans E.right_free E.right_proper).comp htoOrb).congr fun a ↦ ?_
        apply Quiver.Total.ext
        · exact (hfwd_l a.hom.hom).trans (hobjF_anc a.left).symm
        · exact (E.right.trans_right (fwdPair a.hom.hom)).symm.trans (hobjF_anc a.right).symm
        · exact ((Quiver.homOfEq_heq _ _ _).trans (Quiver.homOfEq_heq _ _ _)).symm
      continuous_invFun := by
        rw [Functor.isTopologicallyContinuous_iff_continuous_mapTotal,
          InducedCategory.continuous_total_iff]
        refine ⟨hobjFinv_cont.comp InducedCategory.continuous_source,
          hobjFinv_cont.comp InducedCategory.continuous_target, ?_⟩
        let toOrb : Quiver.Total (BlowUp H E.right.anchor) →
            { pair : Z × Z // E.left.orbitSetoid pair.1 pair.2 } := fun b ↦
          let ηb : Quiver.Total H := ⟨E.right.anchor b.left, E.right.anchor b.right, b.hom.hom⟩
          ⟨(E.right.smul b.right ηb rfl, b.left),
            (E.right_anchor_eq_iff _ b.left).mp (E.right.anchor_smul b.right ηb rfl)⟩
        have htoOrb : Continuous toOrb :=
          continuous_induced_rng.mpr (Continuous.prodMk
            (E.right.continuous_act.comp
              ((InducedCategory.continuous_target.prodMk
                (InducedCategory.continuous_mapTotal_inducedFunctor E.right.anchor)).subtype_mk _))
            InducedCategory.continuous_source)
        refine ((E.left.continuous_trans E.left_free E.left_proper).comp htoOrb).congr fun b ↦ ?_
        apply Quiver.Total.ext
        · exact (E.left.trans_left (bwdPair b.hom.hom)).trans (hobjFinv_anc b.left).symm
        · exact (hbwd_r b.hom.hom).trans (hobjFinv_anc b.right).symm
        · exact ((Quiver.homOfEq_heq _ _ _).trans (Quiver.homOfEq_heq _ _ _)).symm }

private theorem groupoidEquivalenceBlowUpIso_obj_val
    {G : Type*} {H : Type*} [Category G] [IsGroupoid G] [Category H] [IsGroupoid H]
    [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    [IsOpenGroupoid G] [IsOpenGroupoid H]
    {Z : Type*} [TopologicalSpace Z] (E : GroupoidEquivalence G H Z)
    (w : BlowUp G E.left.anchor) :
    ((groupoidEquivalenceBlowUpIso E).toFun.obj w : Z) = (w : Z) :=
  (InducedCategory.objectHomeomorph_symm_apply E.right.anchor
    (InducedCategory.objectHomeomorph E.left.anchor w)).trans
    (InducedCategory.objectHomeomorph_apply E.left.anchor w)

/-- **Proposition (`\label{prop-discretely-trivial}`, `main.tex:912–973`)**: if `Z` is a
`(G, H)`-equivalence, then the isotropy of `G` is discretely trivial at `r(z)` if and only if
the isotropy of `H` is discretely trivial at `s(z)`. -/
theorem isDiscretelyTrivialAt_iff_of_equivalence
    {G : Type*} {H : Type*} [Category G] [IsGroupoid G] [Category H] [IsGroupoid H]
    [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    [IsOpenGroupoid G] [IsOpenGroupoid H]
    {Z : Type*} [TopologicalSpace Z] (E : GroupoidEquivalence G H Z) (z : Z) :
    IsDiscretelyTrivialAt G (E.left.anchor z) ↔ IsDiscretelyTrivialAt H (E.right.anchor z) := by
  have := E.locallyCompactSpace; have := E.t2Space
  let φ := groupoidEquivalenceBlowUpIso E
  let zG : BlowUp G E.left.anchor := (InducedCategory.objectHomeomorph E.left.anchor).symm z
  have hzG : E.left.anchor zG = E.left.anchor z :=
    congrArg E.left.anchor (InducedCategory.objectHomeomorph_symm_apply E.left.anchor z)
  have hφzG : E.right.anchor (φ.objHomeomorph zG) = E.right.anchor z :=
    congrArg E.right.anchor ((groupoidEquivalenceBlowUpIso_obj_val E zG).trans
      (InducedCategory.objectHomeomorph_symm_apply E.left.anchor z))
  rw [← hzG, ← hφzG]
  exact (isDiscretelyTrivialAt_blowUp_iff E.left.continuous_anchor E.isOpenMap_left_anchor zG)
    |>.symm.trans ((φ.isDiscretelyTrivialAt_iff zG).trans
      (isDiscretelyTrivialAt_blowUp_iff E.right.continuous_anchor E.isOpenMap_right_anchor
        (φ.objHomeomorph zG)))

/-- **Corollary (`\label{cor-discretely-trivial}`, `main.tex:980–985`)**: if `G` and `H` are
equivalent groupoids such that `H` is étale, then the isotropy of `G` is discretely trivial at
`u ∈ G^{(0)}` if and only if `G(u) = {u}`. -/
theorem isDiscretelyTrivialAt_iff_subsingleton_of_equivalent_etale
    {G : Type*} {H : Type*} [Category G] [IsGroupoid G] [Category H] [IsGroupoid H]
    [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    [IsOpenGroupoid G] [IsOpenGroupoid H]
    (heq : EquivalentGroupoids G H) (hetH : IsEtaleGroupoid H) (u : G) :
    IsDiscretelyTrivialAt G u ↔ Subsingleton (u ⟶ u) := by
  have := IsOpenGroupoid.t2Space_total (G := H)
  refine ⟨IsDiscretelyTrivialAt.subsingleton_hom, fun hu ↦ ?_⟩
  obtain ⟨Z, tZ, ⟨E⟩⟩ := heq
  obtain ⟨z, rfl⟩ := E.surjective_left_anchor u
  rw [isDiscretelyTrivialAt_iff_of_equivalence E z, hetH.isDiscretelyTrivialAt_iff_subsingleton]
  have := E.locallyCompactSpace; have := E.t2Space
  let φ := groupoidEquivalenceBlowUpIso E
  let zG : BlowUp G E.left.anchor := (InducedCategory.objectHomeomorph E.left.anchor).symm z
  have hzG : E.left.anchor zG = E.left.anchor z :=
    congrArg E.left.anchor (InducedCategory.objectHomeomorph_symm_apply E.left.anchor z)
  have hφzG : E.right.anchor (φ.toFun.obj zG) = E.right.anchor z :=
    congrArg E.right.anchor ((groupoidEquivalenceBlowUpIso_obj_val E zG).trans
      (InducedCategory.objectHomeomorph_symm_apply E.left.anchor z))
  rw [← hφzG]
  exact (BlowUp.subsingleton_hom_iff E.right.anchor (φ.toFun.obj zG)).mp
    ((φ.homEquivSelf zG).subsingleton_congr.mp
      ((BlowUp.subsingleton_hom_iff E.left.anchor zG).mpr (hzG ▸ hu)))

/-! ### 2. Strongly Principal Groupoids (`main.tex:987–1018`) -/

/-- A groupoid `G` is *strongly topologically principal* (`\label{def-str-top-ess-prim}`,
`main.tex:987–989`) if the set of points with discretely trivial isotropy is dense in `G^{(0)}`. -/
def IsStronglyTopologicallyPrincipal (G : Type*) [Category G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] : Prop :=
  Dense { u : G | IsDiscretelyTrivialAt G u }

/-- A groupoid `G` is *strongly essentially principal* (`\label{def-str-top-ess-prim}`,
`main.tex:990–992`) if the points with discretely trivial isotropy are dense in every closed
`G`-invariant subset of `G^{(0)}`. -/
def IsStronglyEssentiallyPrincipal (G : Type*) [Category G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] : Prop :=
  ∀ F : Set G, IsClosed F → IsInvariantSubset G F → Dense { u : F | IsDiscretelyTrivialAt G u.1 }

/-- Every strongly essentially principal groupoid is strongly topologically principal. -/
theorem IsStronglyEssentiallyPrincipal.isStronglyTopologicallyPrincipal
    {G : Type*} [Category G] [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    (h : IsStronglyEssentiallyPrincipal G) : IsStronglyTopologicallyPrincipal G := by
  have hpre : (Homeomorph.Set.univ G).symm ⁻¹'
      { u : (Set.univ : Set G) | IsDiscretelyTrivialAt G u.1 } =
      { u : G | IsDiscretelyTrivialAt G u } := by ext u; rfl
  rw [IsStronglyTopologicallyPrincipal, ← hpre]
  exact dense_preimage_of_isOpenMap (Homeomorph.Set.univ G).symm.isOpenMap
    (h Set.univ isClosed_univ (IsInvariantSubset.univ G))

/-- Every strongly topologically principal groupoid is topologically principal. -/
theorem IsStronglyTopologicallyPrincipal.isTopologicallyPrincipal
    {G : Type*} [Category G] [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    (h : IsStronglyTopologicallyPrincipal G) : IsTopologicallyPrincipal G :=
  h.mono fun _ ↦ IsDiscretelyTrivialAt.subsingleton_hom

/-- Every strongly essentially principal groupoid is essentially principal. -/
theorem IsStronglyEssentiallyPrincipal.isEssentiallyPrincipal
    {G : Type*} [Category G] [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    (h : IsStronglyEssentiallyPrincipal G) : IsEssentiallyPrincipal G :=
  fun F hF_closed hF_inv ↦ (h F hF_closed hF_inv).mono fun _ ↦
    IsDiscretelyTrivialAt.subsingleton_hom

/-- **Remark (`main.tex:995–1002`)**: if `G` is equivalent to an étale groupoid `H`, then `G` is
strongly topologically principal if and only if `G` is topologically principal. -/
theorem isStronglyTopologicallyPrincipal_iff_isTopologicallyPrincipal_of_equivalent_etale
    {G : Type*} {H : Type*} [Category G] [IsGroupoid G] [Category H] [IsGroupoid H]
    [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    [IsOpenGroupoid G] [IsOpenGroupoid H]
    (heq : EquivalentGroupoids G H) (hetH : IsEtaleGroupoid H) :
    IsStronglyTopologicallyPrincipal G ↔ IsTopologicallyPrincipal G := by
  have heq_set : { u : G | IsDiscretelyTrivialAt G u } = { u : G | Subsingleton (u ⟶ u) } := by
    ext u; exact isDiscretelyTrivialAt_iff_subsingleton_of_equivalent_etale heq hetH u
  rw [IsStronglyTopologicallyPrincipal, isTopologicallyPrincipal_iff, heq_set]

/-- **Remark (`main.tex:995–1002`)**: if `G` is equivalent to an étale groupoid `H`, then `G` is
strongly essentially principal if and only if `G` is essentially principal. -/
theorem isStronglyEssentiallyPrincipal_iff_isEssentiallyPrincipal_of_equivalent_etale
    {G : Type*} {H : Type*} [Category G] [IsGroupoid G] [Category H] [IsGroupoid H]
    [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    [IsOpenGroupoid G] [IsOpenGroupoid H]
    (heq : EquivalentGroupoids G H) (hetH : IsEtaleGroupoid H) :
    IsStronglyEssentiallyPrincipal G ↔ IsEssentiallyPrincipal G := by
  refine ⟨IsStronglyEssentiallyPrincipal.isEssentiallyPrincipal, fun h F hF_closed hF_inv ↦ ?_⟩
  have heq_set : { u : F | IsDiscretelyTrivialAt G u.1 } =
      { u : F | Subsingleton (u.1 ⟶ u.1) } := by
    ext u; exact isDiscretelyTrivialAt_iff_subsingleton_of_equivalent_etale heq hetH u.1
  rw [heq_set]; exact h F hF_closed hF_inv

/-- Topological groupoid isomorphism preserves `IsStronglyTopologicallyPrincipal`. -/
theorem TopGroupoidIso.isStronglyTopologicallyPrincipal_iff {G H : Type*} [Category G] [Category H]
    [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    (e : TopGroupoidIso G H) :
    IsStronglyTopologicallyPrincipal G ↔ IsStronglyTopologicallyPrincipal H := by
  have hpre : e.objHomeomorph ⁻¹' { v : H | IsDiscretelyTrivialAt H v } =
      { u : G | IsDiscretelyTrivialAt G u } := by
    ext u; exact (e.isDiscretelyTrivialAt_iff u).symm
  refine ⟨fun hG ↦ ?_, fun hH ↦ ?_⟩
  · have himg := dense_image_of_surjective e.objHomeomorph.continuous e.objHomeomorph.surjective hG
    rwa [← hpre, e.objHomeomorph.surjective.image_preimage] at himg
  · rw [IsStronglyTopologicallyPrincipal, ← hpre]
    exact dense_preimage_of_isOpenMap e.objHomeomorph.isOpenMap hH

/-- Topological groupoid isomorphism preserves `IsStronglyEssentiallyPrincipal`. -/
theorem TopGroupoidIso.isStronglyEssentiallyPrincipal_iff {G H : Type*} [Category G] [Category H]
    [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    (e : TopGroupoidIso G H) :
    IsStronglyEssentiallyPrincipal G ↔ IsStronglyEssentiallyPrincipal H :=
  ⟨topGroupoidIso_isEssentially_of (IsDiscretelyTrivialAt G) (IsDiscretelyTrivialAt H)
      e e.isDiscretelyTrivialAt_iff,
    topGroupoidIso_isEssentially_of (IsDiscretelyTrivialAt H) (IsDiscretelyTrivialAt G)
      e.symm e.symm.isDiscretelyTrivialAt_iff⟩

/-- Blow-up invariance of `IsStronglyTopologicallyPrincipal` (`main.tex:1004–1007`). -/
theorem isStronglyTopologicallyPrincipal_iff_blowUp {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsOpenGroupoid G]
    {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    {f : X → G} (hf_cont : Continuous f) (hf_open : IsOpenMap f) (hf_surj : Function.Surjective f) :
    IsStronglyTopologicallyPrincipal G ↔ IsStronglyTopologicallyPrincipal (BlowUp G f) := by
  have hpre : f ⁻¹' { u : G | IsDiscretelyTrivialAt G u } =
      { x : BlowUp G f | IsDiscretelyTrivialAt (BlowUp G f) x } := by
    ext x; exact (isDiscretelyTrivialAt_blowUp_iff hf_cont hf_open x).symm
  refine ⟨fun hG ↦ ?_, fun hGX ↦ ?_⟩
  · rw [IsStronglyTopologicallyPrincipal, ← hpre]
    exact dense_preimage_of_isOpenMap hf_open hG
  · have himg := dense_image_of_surjective hf_cont hf_surj hGX
    rwa [← hpre, hf_surj.image_preimage] at himg

/-- Blow-up invariance of `IsStronglyEssentiallyPrincipal` (`main.tex:1004–1007`). -/
theorem isStronglyEssentiallyPrincipal_iff_blowUp {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsOpenGroupoid G]
    {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    {f : X → G} (hf_cont : Continuous f) (hf_open : IsOpenMap f) (hf_surj : Function.Surjective f) :
    IsStronglyEssentiallyPrincipal G ↔ IsStronglyEssentiallyPrincipal (BlowUp G f) := by
  have hpre_res : ∀ F : Set G, (F.restrictPreimage f) ⁻¹' { u : F | IsDiscretelyTrivialAt G u.1 } =
      { x : (f ⁻¹' F : Set (BlowUp G f)) | IsDiscretelyTrivialAt (BlowUp G f) x.1 } := by
    intro F; ext x; exact (isDiscretelyTrivialAt_blowUp_iff hf_cont hf_open x.1).symm
  refine ⟨fun hG C hC_closed hC_inv ↦ ?_, fun hGX F hF_closed hF_inv ↦ ?_⟩
  · let F : Set G := f '' C
    have hCF : f ⁻¹' F = C := IsInvariantSubset.preimage_image_blowUp f hC_inv
    have hF_closed : IsClosed F :=
      (hf_open.isQuotientMap hf_cont hf_surj).isClosed_preimage.mp (hCF.symm ▸ hC_closed)
    have hpre : ((F.restrictPreimage f) ∘ Homeomorph.setCongr hCF.symm) ⁻¹'
        { u : F | IsDiscretelyTrivialAt G u.1 } =
        { x : C | IsDiscretelyTrivialAt (BlowUp G f) x.1 } := by
      ext x; exact (isDiscretelyTrivialAt_blowUp_iff hf_cont hf_open x.1).symm
    rw [← hpre]
    exact dense_preimage_of_isOpenMap
      ((isOpenMap_restrictPreimage hf_open F).comp (Homeomorph.setCongr hCF.symm).isOpenMap)
      (hG F hF_closed (IsInvariantSubset.image_blowUp hf_surj hC_inv))
  · have hres_surj : Function.Surjective (F.restrictPreimage f) := hf_surj.restrictPreimage F
    have himg := dense_image_of_surjective hf_cont.restrictPreimage hres_surj
      (hGX (f ⁻¹' F) (hF_closed.preimage hf_cont) (IsInvariantSubset.preimage_blowUp f hF_inv))
    rwa [← hpre_res F, hres_surj.image_preimage] at himg

/-- **Theorem (`\label{thm-str-top-ess-prin}`, `main.tex:1009–1018`)**: if `G` and `H` are
equivalent groupoids, then:
1. `G` is strongly topologically principal if and only if `H` is strongly topologically
   principal; and
2. `G` is strongly essentially principal if and only if `H` is strongly essentially principal. -/
theorem strongly_topologically_and_essentially_principal_of_equivalence
    {G : Type*} {H : Type*} [Category G] [IsGroupoid G] [Category H] [IsGroupoid H]
    [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    [IsOpenGroupoid G] [IsOpenGroupoid H]
    (h : EquivalentGroupoids G H) :
    (IsStronglyTopologicallyPrincipal G ↔ IsStronglyTopologicallyPrincipal H) ∧
      (IsStronglyEssentiallyPrincipal G ↔ IsStronglyEssentiallyPrincipal H) := by
  obtain ⟨X, Y, tX, tY, lcX, t2X, lcY, t2Y, f, g, hf_cont, hf_open, hf_surj,
    hg_cont, hg_open, hg_surj, ⟨φ⟩⟩ := equivalentGroupoids_iff_exists_blowUp_iso.mp h
  exact ⟨(isStronglyTopologicallyPrincipal_iff_blowUp hf_cont hf_open hf_surj).trans
      (φ.isStronglyTopologicallyPrincipal_iff.trans
        (isStronglyTopologicallyPrincipal_iff_blowUp hg_cont hg_open hg_surj).symm),
    (isStronglyEssentiallyPrincipal_iff_blowUp hf_cont hf_open hf_surj).trans
      (φ.isStronglyEssentiallyPrincipal_iff.trans
        (isStronglyEssentiallyPrincipal_iff_blowUp hg_cont hg_open hg_surj).symm)⟩

end Papers.arxiv_2203_15620
