module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel W. van Wyk and Dana P. Williams,
"Properties preserved by groupoid equivalence", arXiv:2203.15620 (v1),
https://arxiv.org/abs/2203.15620. Original paper copyright (c) 2022 Daniel W. van Wyk and
Dana P. Williams, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2203_15620.ProperGroupoids

/-!
# Cartan Groupoids, Isotropy Group Isomorphisms, and Principal Groupoids

This module formalizes Sections 2.2–2.4 (`\label{sec:prop-cart-group}`, `main.tex:533–733`) of
van Wyk and Williams (*Properties preserved by groupoid equivalence*, `arXiv:2203.15620v1`),
re-exporting proper groupoids and action groupoids from `ProperGroupoids`:

1. **Cartan actions, Cartan groupoids, and permanence under equivalence**:
   `Papers.arxiv_2203_15620.IsCartanAction`,
   `Papers.arxiv_2203_15620.isCartanAction_iff_compact_inter` (`\label{lem-cartan-criterion}`),
   `Papers.arxiv_2203_15620.IsCartanGroupoid`,
   `Papers.arxiv_2203_15620.LeftGroupoidAction.ActionGroupoid.isCartanGroupoid_iff`,
   `Papers.arxiv_2203_15620.IsProperGroupoid.isCartanGroupoid`,
   `Papers.arxiv_2203_15620.isCartanGroupoid_iff_blowUp` (`\label{lem-cartan-blow}`), and
   `Papers.arxiv_2203_15620.proper_and_cartan_of_equivalence` (`\label{thm-proper+cartan}`).
2. **Free Cartan actions, isotropy groups, and principal groupoids**:
   `Papers.arxiv_2203_15620.isCartanAction_iff_continuous_trans` (continuity of the translation
   map on free Cartan spaces), `Papers.arxiv_2203_15620.isotropyGroupIso` and
   `Papers.arxiv_2203_15620.isotropyGroupHomeomorph` (`\label{prop-iso-iso}`),
   `Papers.arxiv_2203_15620.IsPrincipalGroupoid`,
   `Papers.arxiv_2203_15620.principal_cartan_of_equivalence` (`\label{cor-free-cartan-equi}`),
   and `Papers.arxiv_2203_15620.blowUp_trans_eq` (`\eqref{eq:5}`).

## Source correspondence

- `\label{thm-proper+cartan}`: `Papers.arxiv_2203_15620.proper_and_cartan_of_equivalence`.
- `\label{lem-cartan-criterion}`: `Papers.arxiv_2203_15620.isCartanAction_iff_compact_inter`.
- `\label{lem-cartan-blow}`: `Papers.arxiv_2203_15620.isCartanGroupoid_iff_blowUp`.
- Section 2 Lemma (lines 675–681):
  `Papers.arxiv_2203_15620.isCartanAction_iff_continuous_trans`.
- `\label{prop-iso-iso}`: `Papers.arxiv_2203_15620.isotropyGroupIso`,
  `Papers.arxiv_2203_15620.isotropyGroupHomeomorph`.
- `\label{cor-free-cartan-equi}`: `Papers.arxiv_2203_15620.principal_cartan_of_equivalence`.
- `\eqref{eq:5}`: `Papers.arxiv_2203_15620.blowUp_trans_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2203_15620

open CategoryTheory Filter Function Set Topology

private lemma total_comp_mk {G : Type*} [Category G] (u v w : G) (f : u ⟶ v) (g : v ⟶ w) :
    ({ left := u, right := v, hom := f } : Quiver.Total G).comp
      { left := v, right := w, hom := g } rfl = ⟨u, w, f ≫ g⟩ := by
  rw [Quiver.Total.comp_def]; simp only [eqToHom_refl, Category.id_comp]

/-! ### 1. Cartan Actions, Cartan Groupoids, and Equivalence Permanence -/

/-- A left `G`-space `P` (`L : LeftGroupoidAction G P`) is Cartan (`main.tex:534`,
Williams *Tool Kit* Definition 2.22) if every point `p : P` has a compact neighborhood `K`
such that `Θ⁻¹(K × K)` is compact, where `Θ(a, p') = (a · p', p')`. -/
def LeftGroupoidAction.IsCartan {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    {P : Type*} [TopologicalSpace P] (L : LeftGroupoidAction G P) : Prop :=
  ∀ p : P, ∃ K ∈ 𝓝 p, IsCompact K ∧
    IsCompact ((fun q : LeftActionPair G L.anchor ↦ (L.act q, q.1.2)) ⁻¹' (K ×ˢ K))

/-- Abbreviation for `LeftGroupoidAction.IsCartan`. -/
abbrev IsCartanAction {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    {P : Type*} [TopologicalSpace P] (L : LeftGroupoidAction G P) : Prop :=
  L.IsCartan

/-- The set `P(K₁, K₂) = { a ∈ Quiver.Total G | (a · K₂) ∩ K₁ ≠ ∅ }` (`\eqref{eq:2a}`,
`main.tex:613`). -/
def LeftGroupoidAction.interArrows {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    {P : Type*} [TopologicalSpace P] (L : LeftGroupoidAction G P)
    (K₁ K₂ : Set P) : Set (Quiver.Total G) :=
  { a : Quiver.Total G | ∃ (p' : P) (ha : a.left = L.anchor p'), p' ∈ K₂ ∧ L.smul a p' ha ∈ K₁ }

/-- **Cartan action intersection criterion (`\label{lem-cartan-criterion}`, `main.tex:608`)**:
a left `G`-space `P` is Cartan if and only if every `p ∈ P` has a compact neighborhood `K` such
that `P(K, K) = { a | ∃ (ha : a.left = L.anchor p') (hp' : p' ∈ K), L.smul a p' ha ∈ K }` is
compact in `Quiver.Total G`. -/
theorem isCartanAction_iff_compact_inter {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    [TauCeti.IsTopologicalGroupoid G] [T2Space G]
    {P : Type*} [TopologicalSpace P] [T2Space P] (L : LeftGroupoidAction G P) :
    IsCartanAction L ↔
      ∀ p : P, ∃ K ∈ 𝓝 p, IsCompact K ∧ IsCompact (L.interArrows K K) := by
  let Θ : LeftActionPair G L.anchor → P × P := fun q ↦ (L.act q, q.1.2)
  have himg : ∀ K : Set P,
      L.interArrows K K = (fun q : LeftActionPair G L.anchor ↦ q.1.1) '' (Θ ⁻¹' (K ×ˢ K)) := by
    intro K; ext a; constructor
    · rintro ⟨p', ha, hp'K, hactK⟩
      exact ⟨⟨(a, p'), ha⟩, ⟨hactK, hp'K⟩, rfl⟩
    · rintro ⟨⟨⟨a', p'⟩, ha⟩, ⟨hactK, hp'K⟩, rfl⟩
      exact ⟨p', ha, hp'K, hactK⟩
  constructor
  · intro h p
    obtain ⟨K, hK_nhds, hK_comp, hΘ_comp⟩ := h p
    refine ⟨K, hK_nhds, hK_comp, ?_⟩
    rw [himg K]
    exact hΘ_comp.image (continuous_fst.comp continuous_subtype_val)
  · intro h p
    obtain ⟨K, hK_nhds, hK_comp, hP_comp⟩ := h p
    refine ⟨K, hK_nhds, hK_comp, ?_⟩
    have hS_closed : IsClosed { q : Quiver.Total G × P | q.1.left = L.anchor q.2 } :=
      isClosed_eq (TauCeti.IsTopologicalGroupoid.continuous_source.comp continuous_fst)
        (L.continuous_anchor.comp continuous_snd)
    have hpre_comp :
        IsCompact ((Subtype.val : LeftActionPair G L.anchor → Quiver.Total G × P) ⁻¹'
          (L.interArrows K K ×ˢ K)) :=
      hS_closed.isClosedEmbedding_subtypeVal.isCompact_preimage (hP_comp.prod hK_comp)
    have hΘ_closed : IsClosed (Θ ⁻¹' (K ×ˢ K)) :=
      (hK_comp.isClosed.prod hK_comp.isClosed).preimage
        (L.continuous_act.prodMk (continuous_snd.comp continuous_subtype_val))
    have hsub :
        Θ ⁻¹' (K ×ˢ K) =
          ((Subtype.val : LeftActionPair G L.anchor → Quiver.Total G × P) ⁻¹'
            (L.interArrows K K ×ˢ K)) ∩ (Θ ⁻¹' (K ×ˢ K)) := by
      ext ⟨⟨a, p'⟩, ha⟩
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_inter_iff, Θ]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨⟨p', ha, h2, h1⟩, h2⟩, ⟨h1, h2⟩⟩, fun h ↦ h.2⟩
    rw [hsub]
    exact hpre_comp.inter_right hΘ_closed

/-- Every proper left groupoid action on a locally compact space is Cartan (`main.tex:540–541`). -/
theorem LeftGroupoidAction.IsProper.isCartan {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    {P : Type*} [TopologicalSpace P] [LocallyCompactSpace P]
    {L : LeftGroupoidAction G P} (hprop : L.IsProper) : IsCartanAction L := by
  intro p
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds p
  exact ⟨K, hK_nhds, hK_comp, hprop.isCompact_preimage (hK_comp.prod hK_comp)⟩

/-- A groupoid `G` is Cartan (`main.tex:537–538`) if its unit space is a Cartan `G`-space under
the canonical left action `LeftGroupoidAction.self G`. -/
def IsCartanGroupoid (G : Type*) [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    [TauCeti.IsTopologicalGroupoid G] : Prop :=
  (LeftGroupoidAction.self G).IsCartan

/-- Explicit neighborhood-intersection characterization of `IsCartanGroupoid` (`\eqref{eq:6}`,
`main.tex:629`). -/
theorem isCartanGroupoid_iff_compact_inter {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    [TauCeti.IsTopologicalGroupoid G] [T2Space G] :
    IsCartanGroupoid G ↔
      ∀ u : G, ∃ K ∈ 𝓝 u, IsCompact K ∧
        IsCompact { a : Quiver.Total G | a.left ∈ K ∧ a.right ∈ K } := by
  change IsCartanAction (LeftGroupoidAction.self G) ↔ _
  rw [isCartanAction_iff_compact_inter]
  have heq : ∀ K : Set G,
      (LeftGroupoidAction.self G).interArrows K K =
        { a : Quiver.Total G | a.left ∈ K ∧ a.right ∈ K } := by
    intro K; ext a; constructor
    · rintro ⟨p', ha, hp', hsmul⟩
      have h1 : a.left = p' := ha
      subst h1
      exact ⟨hp', hsmul⟩
    · rintro ⟨hl, hr⟩
      exact ⟨a.left, rfl, hl, hr⟩
  simp only [heq]

/-- **Cartan action groupoids (`main.tex:538–540`)**: for a continuous left groupoid action
`L : LeftGroupoidAction G P` on a Hausdorff space `P`, the action groupoid `L.ActionGroupoid`
(`G ⋉ P`) is a Cartan groupoid if and only if `P` is a Cartan `G`-space. -/
theorem LeftGroupoidAction.ActionGroupoid.isCartanGroupoid_iff
    {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    [TauCeti.IsTopologicalGroupoid G] {P : Type*} [TopologicalSpace P] [T2Space P]
    (L : LeftGroupoidAction G P) :
    IsCartanGroupoid L.ActionGroupoid ↔ IsCartanAction L := by
  rw [isCartanGroupoid_iff_compact_inter]
  constructor
  · intro h p
    obtain ⟨K₀, hK₀_nhds, hK₀_comp, hS_comp⟩ :=
      h ((LeftGroupoidAction.ActionGroupoid.objectHomeomorph L).symm p)
    let K : Set P := LeftGroupoidAction.ActionGroupoid.objectHomeomorph L '' K₀
    have hK_nhds : K ∈ 𝓝 p := by
      have h1 :=
        (LeftGroupoidAction.ActionGroupoid.objectHomeomorph L).isOpenMap.image_mem_nhds hK₀_nhds
      rwa [(LeftGroupoidAction.ActionGroupoid.objectHomeomorph L).apply_symm_apply p] at h1
    refine ⟨K, hK_nhds,
      hK₀_comp.image (LeftGroupoidAction.ActionGroupoid.objectHomeomorph L).continuous, ?_⟩
    have himg :
        (fun q : LeftActionPair G L.anchor ↦ (L.act q, q.1.2)) ⁻¹' (K ×ˢ K) =
          LeftGroupoidAction.ActionGroupoid.totalHomeomorph L ''
            { a : Quiver.Total L.ActionGroupoid | a.left ∈ K₀ ∧ a.right ∈ K₀ } := by
      ext q; constructor
      · rintro ⟨⟨x₁, hx₁, hqx₁⟩, ⟨x₂, hx₂, hqx₂⟩⟩
        rw [LeftGroupoidAction.ActionGroupoid.objectHomeomorph_apply] at hqx₁ hqx₂
        refine ⟨(LeftGroupoidAction.ActionGroupoid.totalHomeomorph L).symm q, ⟨?_, ?_⟩,
          (LeftGroupoidAction.ActionGroupoid.totalHomeomorph L).apply_symm_apply q⟩
        · rw [LeftGroupoidAction.ActionGroupoid.totalHomeomorph_symm_apply]
          exact ActionGroupoid.ext hqx₂.symm ▸ hx₂
        · rw [LeftGroupoidAction.ActionGroupoid.totalHomeomorph_symm_apply]
          exact ActionGroupoid.ext hqx₁.symm ▸ hx₁
      · rintro ⟨a, ⟨hl, hr⟩, rfl⟩
        refine ⟨⟨a.right, hr, ?_⟩, ⟨a.left, hl, ?_⟩⟩
        · rw [LeftGroupoidAction.ActionGroupoid.objectHomeomorph_apply,
            LeftGroupoidAction.ActionGroupoid.totalHomeomorph_apply]
          exact a.hom.smul_eq.symm
        · simp
    rw [himg]
    exact hS_comp.image (LeftGroupoidAction.ActionGroupoid.totalHomeomorph L).continuous
  · intro h x
    obtain ⟨K, hK_nhds, hK_comp, hΘ_comp⟩ :=
      h (LeftGroupoidAction.ActionGroupoid.objectHomeomorph L x)
    let K₀ : Set L.ActionGroupoid :=
      (LeftGroupoidAction.ActionGroupoid.objectHomeomorph L).symm '' K
    have hK₀_nhds : K₀ ∈ 𝓝 x := by
      have h1 :=
        (LeftGroupoidAction.ActionGroupoid.objectHomeomorph L).symm.isOpenMap.image_mem_nhds
          hK_nhds
      rwa [(LeftGroupoidAction.ActionGroupoid.objectHomeomorph L).symm_apply_apply x] at h1
    refine ⟨K₀, hK₀_nhds,
      hK_comp.image (LeftGroupoidAction.ActionGroupoid.objectHomeomorph L).symm.continuous, ?_⟩
    have himg :
        { a : Quiver.Total L.ActionGroupoid | a.left ∈ K₀ ∧ a.right ∈ K₀ } =
          (LeftGroupoidAction.ActionGroupoid.totalHomeomorph L).symm ''
            ((fun q : LeftActionPair G L.anchor ↦ (L.act q, q.1.2)) ⁻¹' (K ×ˢ K)) := by
      ext a; constructor
      · rintro ⟨⟨p₁, hp₁, hl⟩, ⟨p₂, hp₂, hr⟩⟩
        rw [LeftGroupoidAction.ActionGroupoid.objectHomeomorph_symm_apply] at hl hr
        refine ⟨LeftGroupoidAction.ActionGroupoid.totalHomeomorph L a, ⟨?_, ?_⟩,
          (LeftGroupoidAction.ActionGroupoid.totalHomeomorph L).symm_apply_apply a⟩
        · rw [LeftGroupoidAction.ActionGroupoid.totalHomeomorph_apply]
          dsimp only
          rw [← LeftGroupoidAction.smul_def, a.hom.smul_eq, ← hr]
          exact hp₂
        · rw [LeftGroupoidAction.ActionGroupoid.totalHomeomorph_apply]
          dsimp only
          rw [← hl]
          exact hp₁
      · rintro ⟨q, ⟨hactK, hqK⟩, rfl⟩
        rw [LeftGroupoidAction.ActionGroupoid.totalHomeomorph_symm_apply]
        exact ⟨⟨q.1.2, hqK, by simp⟩, ⟨L.act q, hactK, by simp⟩⟩
    rw [himg]
    exact hΘ_comp.image (LeftGroupoidAction.ActionGroupoid.totalHomeomorph L).symm.continuous

/-- Every proper locally compact topological groupoid is Cartan (`main.tex:540–541`). -/
theorem IsProperGroupoid.isCartanGroupoid {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    [TauCeti.IsTopologicalGroupoid G] [LocallyCompactSpace G]
    (hprop : IsProperGroupoid G) : IsCartanGroupoid G :=
  ((isProperGroupoid_iff_self_isProper G).mp hprop).isCartan

/-- **Cartan invariance under blow-ups (`\label{lem-cartan-blow}`, `main.tex:618`)**:
if `f : X → G` is a continuous open surjection from a locally compact Hausdorff space `X`, then
`G` is Cartan if and only if `BlowUp G f` is Cartan. -/
theorem isCartanGroupoid_iff_blowUp {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsOpenGroupoid G]
    {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    {f : X → G} (hf_cont : Continuous f) (hf_open : IsOpenMap f)
    (hf_surj : Function.Surjective f) :
    IsCartanGroupoid G ↔
      @IsCartanGroupoid (BlowUp G f) _ _ _ _
        (InducedCategory.isTopologicalGroupoid_of_continuous hf_cont) := by
  have := InducedCategory.isTopologicalGroupoid_of_continuous hf_cont
  have := IsOpenGroupoid.locallyCompactSpace_obj (G := G)
  have := IsOpenGroupoid.t2Space_obj (G := G)
  have := IsOpenGroupoid.locallyCompactSpace_total (G := G)
  have := IsOpenGroupoid.t2Space_total (G := G)
  have := BlowUp.isOpenGroupoid (G := G) hf_cont hf_open
  rw [isCartanGroupoid_iff_compact_inter, isCartanGroupoid_iff_compact_inter]
  constructor
  · intro hG x₀
    let x : X := InducedCategory.objectHomeomorph f x₀
    obtain ⟨K, hK_nhds, hK_comp, hSG_comp⟩ := hG (f x)
    have hK_cov : ∀ y : f ⁻¹' K, ∃ Ky ∈ 𝓝 (y : X), IsCompact Ky := fun y ↦ by
      obtain ⟨Ky, hKy_comp, hKy_nhds⟩ := exists_compact_mem_nhds (y : X)
      exact ⟨Ky, hKy_nhds, hKy_comp⟩
    choose Ky hKy_nhds hKy_comp using hK_cov
    have hsub_cov : K ⊆ ⋃ y : f ⁻¹' K, f '' interior (Ky y) := by
      intro w hwK
      obtain ⟨y, rfl⟩ := hf_surj w
      exact Set.mem_iUnion.mpr ⟨⟨y, hwK⟩, y, mem_interior_iff_mem_nhds.mpr (hKy_nhds ⟨y, hwK⟩), rfl⟩
    obtain ⟨s, hs⟩ := hK_comp.elim_finite_subcover (fun y : f ⁻¹' K ↦ f '' interior (Ky y))
      (fun y ↦ hf_open _ isOpen_interior) hsub_cov
    obtain ⟨Kx, hKx_comp, hKx_nhds⟩ := exists_compact_mem_nhds x
    let C : Set X := (⋃ y ∈ s, Ky y) ∪ Kx
    have hC_comp : IsCompact C :=
      (s.finite_toSet.isCompact_biUnion fun y _ ↦ hKy_comp y).union hKx_comp
    have hC_nhds : C ∈ 𝓝 x := Filter.mem_of_superset hKx_nhds Set.subset_union_right
    let K' : Set X := (f ⁻¹' K) ∩ C
    have hK'_nhds : K' ∈ 𝓝 x :=
      Filter.inter_mem (hf_cont.continuousAt.preimage_mem_nhds hK_nhds) hC_nhds
    have hK'_comp : IsCompact K' := hC_comp.inter_left (hK_comp.isClosed.preimage hf_cont)
    let K'_ind : Set (BlowUp G f) := (InducedCategory.objectHomeomorph f).symm '' K'
    have hK'_ind_nhds : K'_ind ∈ 𝓝 x₀ := by
      have h1 := (InducedCategory.objectHomeomorph f).symm.isOpenMap.image_mem_nhds hK'_nhds
      rwa [(InducedCategory.objectHomeomorph f).symm_apply_apply x₀] at h1
    refine ⟨K'_ind, hK'_ind_nhds,
      hK'_comp.image (InducedCategory.objectHomeomorph f).symm.continuous, ?_⟩
    let P := (Prod.map f f).Pullback (fun b : Quiver.Total G ↦ (b.left, b.right))
    let S_G : Set (Quiver.Total G) := { b : Quiver.Total G | b.left ∈ K ∧ b.right ∈ K }
    let S' : Set (Quiver.Total (BlowUp G f)) :=
      { a : Quiver.Total (BlowUp G f) | a.left ∈ K'_ind ∧ a.right ∈ K'_ind }
    have hP_closed : IsClosed
        { r : (X × X) × Quiver.Total G | (f r.1.1, f r.1.2) = (r.2.left, r.2.right) } :=
      isClosed_eq
        (((hf_cont.comp continuous_fst).prodMk (hf_cont.comp continuous_snd)).comp continuous_fst)
        ((TauCeti.IsTopologicalGroupoid.continuous_source.prodMk
          TauCeti.IsTopologicalGroupoid.continuous_target).comp continuous_snd)
    have hpre_comp : IsCompact ((Subtype.val : P → (X × X) × Quiver.Total G) ⁻¹'
        ((K' ×ˢ K') ×ˢ S_G)) :=
      hP_closed.isClosedEmbedding_subtypeVal.isCompact_preimage
        ((hK'_comp.prod hK'_comp).prod hSG_comp)
    have himg : InducedCategory.totalHomeomorph f '' S' =
        (Subtype.val : P → (X × X) × Quiver.Total G) ⁻¹' ((K' ×ˢ K') ×ˢ S_G) := by
      ext r; constructor
      · rintro ⟨a, ⟨⟨x₁, hx₁, hax₁⟩, ⟨x₂, hx₂, hax₂⟩⟩, rfl⟩
        have hx₁' : (a.left : X) = x₁ := by
          have h := congrArg (InducedCategory.objectHomeomorph f) hax₁.symm
          rw [InducedCategory.objectHomeomorph_apply,
            (InducedCategory.objectHomeomorph f).apply_symm_apply] at h
          exact h
        have hx₂' : (a.right : X) = x₂ := by
          have h := congrArg (InducedCategory.objectHomeomorph f) hax₂.symm
          rw [InducedCategory.objectHomeomorph_apply,
            (InducedCategory.objectHomeomorph f).apply_symm_apply] at h
          exact h
        simp only [Set.mem_preimage, Set.mem_prod, InducedCategory.totalHomeomorph_apply, S_G,
          Set.mem_ofPred_eq, hx₁', hx₂']
        exact ⟨⟨hx₁, hx₂⟩, ⟨hx₁.1, hx₂.1⟩⟩
      · rintro ⟨⟨hx₁, hx₂⟩, ⟨hlK, hrK⟩⟩
        refine ⟨(InducedCategory.totalHomeomorph f).symm r, ⟨?_, ?_⟩,
          (InducedCategory.totalHomeomorph f).apply_symm_apply r⟩
        · refine ⟨r.1.1.1, hx₁, ?_⟩
          simp [InducedCategory.totalHomeomorph_symm_apply,
            InducedCategory.objectHomeomorph_symm_apply]
        · refine ⟨r.1.1.2, hx₂, ?_⟩
          simp [InducedCategory.totalHomeomorph_symm_apply,
            InducedCategory.objectHomeomorph_symm_apply]
    refine ((InducedCategory.totalHomeomorph f).isCompact_image).mp ?_
    rw [himg]
    exact hpre_comp
  · intro hGX u
    obtain ⟨x, hx⟩ := hf_surj u
    obtain ⟨K'_ind, hK'_ind_nhds, hK'_ind_comp, hS'_comp⟩ :=
      hGX ((InducedCategory.objectHomeomorph f).symm x)
    let K' : Set X := InducedCategory.objectHomeomorph f '' K'_ind
    have hK'_nhds : K' ∈ 𝓝 x := by
      have h1 := (InducedCategory.objectHomeomorph f).isOpenMap.image_mem_nhds hK'_ind_nhds
      rwa [(InducedCategory.objectHomeomorph f).apply_symm_apply x] at h1
    have hK'_comp : IsCompact K' :=
      hK'_ind_comp.image (InducedCategory.objectHomeomorph f).continuous
    let K : Set G := f '' K'
    have hK_nhds : K ∈ 𝓝 u := by
      have h1 := hf_open.image_mem_nhds hK'_nhds
      rwa [hx] at h1
    refine ⟨K, hK_nhds, hK'_comp.image hf_cont, ?_⟩
    let π_G : Quiver.Total (BlowUp G f) → Quiver.Total G :=
      (CategoryTheory.inducedFunctor f).toPrefunctor.mapTotal
    let S' : Set (Quiver.Total (BlowUp G f)) :=
      { a : Quiver.Total (BlowUp G f) | a.left ∈ K'_ind ∧ a.right ∈ K'_ind }
    have himg : { b : Quiver.Total G | b.left ∈ K ∧ b.right ∈ K } = π_G '' S' := by
      ext b; constructor
      · rintro ⟨⟨x₁, ⟨z₁, hz₁, hzx₁⟩, hfx₁⟩, ⟨x₂, ⟨z₂, hz₂, hzx₂⟩, hfx₂⟩⟩
        rw [InducedCategory.objectHomeomorph_apply] at hzx₁ hzx₂
        subst hzx₁; subst hzx₂
        let a : Quiver.Total (BlowUp G f) :=
          ⟨z₁, z₂, InducedCategory.homMk (F := f) (X := z₁) (Y := z₂)
            (Quiver.homOfEq b.hom hfx₁.symm hfx₂.symm)⟩
        refine ⟨a, ⟨hz₁, hz₂⟩, ?_⟩
        simp only [π_G, a, Prefunctor.mapTotal, Functor.toPrefunctor_obj, inducedFunctor_obj,
          Functor.toPrefunctor_map, inducedFunctor_map, InducedCategory.homMk_hom]
        exact Quiver.Total.mk_homOfEq b hfx₁.symm hfx₂.symm
      · rintro ⟨a, ⟨ha_l, ha_r⟩, rfl⟩
        refine ⟨⟨a.left, ⟨a.left, ha_l, InducedCategory.objectHomeomorph_apply f a.left⟩, rfl⟩,
          ⟨a.right, ⟨a.right, ha_r, InducedCategory.objectHomeomorph_apply f a.right⟩, rfl⟩⟩
    rw [himg]
    exact hS'_comp.image (InducedCategory.continuous_mapTotal_inducedFunctor f)

/-! ### 4. Preservation under Isomorphism and Equivalence (`\label{thm-proper+cartan}`) -/

/-- Topological groupoid isomorphism preserves `IsProperGroupoid`. -/
theorem TopGroupoidIso.isProperGroupoid_iff {G H : Type*} [Category G]
    [Category H] [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    (φ : TopGroupoidIso G H) :
    IsProperGroupoid G ↔ IsProperGroupoid H := by
  have hcomp :
      (fun b : Quiver.Total H ↦ (b.left, b.right)) ∘ ⇑φ.totalHomeomorph =
      ⇑(φ.objHomeomorph.prodCongr φ.objHomeomorph) ∘
        (fun a : Quiver.Total G ↦ (a.left, a.right)) := rfl
  rw [Papers.arxiv_2203_15620.isProperGroupoid_iff G,
    Papers.arxiv_2203_15620.isProperGroupoid_iff H]
  constructor
  · intro h
    have h1 : IsProperMap
        (⇑(φ.objHomeomorph.prodCongr φ.objHomeomorph) ∘
          (fun a : Quiver.Total G ↦ (a.left, a.right))) :=
      (φ.objHomeomorph.prodCongr φ.objHomeomorph).isProperMap.comp h
    rw [← hcomp] at h1
    have h2 : (fun b : Quiver.Total H ↦ (b.left, b.right)) =
        (((fun b : Quiver.Total H ↦ (b.left, b.right)) ∘ ⇑φ.totalHomeomorph) ∘
          ⇑φ.totalHomeomorph.symm) := by
      funext b; simp
    rw [h2]
    exact h1.comp φ.totalHomeomorph.symm.isProperMap
  · intro h
    have h1 : IsProperMap
        (⇑(φ.objHomeomorph.prodCongr φ.objHomeomorph) ∘
          (fun a : Quiver.Total G ↦ (a.left, a.right))) := by
      rw [← hcomp]
      exact h.comp φ.totalHomeomorph.isProperMap
    have h2 : (fun a : Quiver.Total G ↦ (a.left, a.right)) =
        (⇑(φ.objHomeomorph.prodCongr φ.objHomeomorph).symm ∘
          (⇑(φ.objHomeomorph.prodCongr φ.objHomeomorph) ∘
            (fun a : Quiver.Total G ↦ (a.left, a.right)))) := by
      funext a
      exact Prod.ext (φ.objHomeomorph.symm_apply_apply a.left).symm
        (φ.objHomeomorph.symm_apply_apply a.right).symm
    rw [h2]
    exact (φ.objHomeomorph.prodCongr φ.objHomeomorph).symm.isProperMap.comp h1

/-- Forward preservation of `IsCartanGroupoid` along a topological groupoid isomorphism. -/
theorem TopGroupoidIso.isCartanGroupoid_of_iso {G H : Type*} [Category G] [IsGroupoid G]
    [Category H] [IsGroupoid H] [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    [TauCeti.IsTopologicalGroupoid G] [TauCeti.IsTopologicalGroupoid H]
    [T2Space G] [T2Space H] (φ : TopGroupoidIso G H)
    (hG : IsCartanGroupoid G) : IsCartanGroupoid H := by
  rw [isCartanGroupoid_iff_compact_inter] at hG ⊢
  intro v
  obtain ⟨K, hK_nhds, hK_comp, hS_comp⟩ := hG (φ.symm.objHomeomorph v)
  have hv : φ.objHomeomorph (φ.symm.objHomeomorph v) = v := Functor.congr_obj φ.right_inv v
  have hK_img_nhds : φ.objHomeomorph '' K ∈ 𝓝 v := by
    have h1 := φ.objHomeomorph.isOpenMap.image_mem_nhds hK_nhds
    rwa [hv] at h1
  refine ⟨φ.objHomeomorph '' K, hK_img_nhds, hK_comp.image φ.objHomeomorph.continuous, ?_⟩
  have himg : { b : Quiver.Total H | b.left ∈ φ.objHomeomorph '' K ∧
        b.right ∈ φ.objHomeomorph '' K } =
      φ.totalHomeomorph '' { a : Quiver.Total G | a.left ∈ K ∧ a.right ∈ K } := by
    ext b; constructor
    · rintro ⟨⟨u₁, hu₁, hbu₁⟩, ⟨u₂, hu₂, hbu₂⟩⟩
      refine ⟨φ.symm.totalHomeomorph b, ⟨?_, ?_⟩, φ.totalHomeomorph.apply_symm_apply b⟩
      · rw [← φ.symm.objHomeomorph_left, ← hbu₁]
        exact (φ.objHomeomorph.symm_apply_apply u₁).symm ▸ hu₁
      · rw [← φ.symm.objHomeomorph_right, ← hbu₂]
        exact (φ.objHomeomorph.symm_apply_apply u₂).symm ▸ hu₂
    · rintro ⟨a, ⟨ha_l, ha_r⟩, rfl⟩
      exact ⟨⟨a.left, ha_l, rfl⟩, ⟨a.right, ha_r, rfl⟩⟩
  rw [himg]
  exact hS_comp.image φ.totalHomeomorph.continuous

/-- Topological groupoid isomorphism preserves `IsCartanGroupoid`. -/
theorem TopGroupoidIso.isCartanGroupoid_iff {G H : Type*} [Category G] [IsGroupoid G]
    [Category H] [IsGroupoid H] [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    [TauCeti.IsTopologicalGroupoid G] [TauCeti.IsTopologicalGroupoid H]
    [T2Space G] [T2Space H] (φ : TopGroupoidIso G H) :
    IsCartanGroupoid G ↔ IsCartanGroupoid H :=
  ⟨fun h ↦ φ.isCartanGroupoid_of_iso h, fun h ↦ φ.symm.isCartanGroupoid_of_iso h⟩

/-- **Permanence of properness and Cartan property (`\label{thm-proper+cartan}`, `main.tex:546`)**:
if `G` and `H` are equivalent locally compact Hausdorff groupoids with open range and source maps,
then `G` is proper if and only if `H` is proper, and `G` is Cartan if and only if `H` is Cartan. -/
theorem proper_and_cartan_of_equivalence {G : Type*} {H : Type*}
    [Category G] [IsGroupoid G] [Category H] [IsGroupoid H]
    [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    [IsOpenGroupoid G] [IsOpenGroupoid H]
    (heq : EquivalentGroupoids G H) :
    (IsProperGroupoid G ↔ IsProperGroupoid H) ∧ (IsCartanGroupoid G ↔ IsCartanGroupoid H) := by
  have := IsOpenGroupoid.t2Space_obj (G := G)
  have := IsOpenGroupoid.t2Space_obj (G := H)
  obtain ⟨X, Y, tX, tY, lcX, t2X, lcY, t2Y, f, g, hf_cont, hf_open, hf_surj,
    hg_cont, hg_open, hg_surj, ⟨φ⟩⟩ := equivalentGroupoids_iff_exists_blowUp_iso.mp heq
  have := InducedCategory.isTopologicalGroupoid_of_continuous hf_cont
  have := InducedCategory.isTopologicalGroupoid_of_continuous hg_cont
  have := BlowUp.isOpenGroupoid (G := G) hf_cont hf_open
  have := BlowUp.isOpenGroupoid (G := H) hg_cont hg_open
  have := IsOpenGroupoid.t2Space_obj (G := BlowUp G f)
  have := IsOpenGroupoid.t2Space_obj (G := BlowUp H g)
  refine ⟨?_, ?_⟩
  · exact (isProperGroupoid_iff_blowUp hf_cont hf_open hf_surj).trans
      (φ.isProperGroupoid_iff.trans (isProperGroupoid_iff_blowUp hg_cont hg_open hg_surj).symm)
  · exact (isCartanGroupoid_iff_blowUp hf_cont hf_open hf_surj).trans
      (φ.isCartanGroupoid_iff.trans (isCartanGroupoid_iff_blowUp hg_cont hg_open hg_surj).symm)

/-! ### 5. Free Cartan Spaces and Continuity of the Translation Map -/

/-- **Characterization of free Cartan actions (Section 2 Lemma, `main.tex:675–681`, Williams
*Tool Kit* Proposition 2.24)**: a free left `G`-space `P` (`L : LeftGroupoidAction G P`) is
Cartan if and only if its translation map `L.trans : R(G, P) → Quiver.Total G` is continuous. -/
theorem isCartanAction_iff_continuous_trans {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsOpenGroupoid G]
    {P : Type*} [TopologicalSpace P] [LocallyCompactSpace P] [T2Space P]
    (L : LeftGroupoidAction G P) (hfree : L.IsFree) :
    IsCartanAction L ↔ Continuous L.trans := by
  have := IsOpenGroupoid.t2Space_obj (G := G)
  have := IsOpenGroupoid.locallyCompactSpace_total (G := G)
  have := IsOpenGroupoid.t2Space_total (G := G)
  let R := { pair : P × P // L.orbitSetoid pair.1 pair.2 }
  let Θ : LeftActionPair G L.anchor → P × P := fun q ↦ (L.act q, q.1.2)
  let eΘ : LeftActionPair G L.anchor ≃ R :=
    { toFun := fun q ↦ ⟨Θ q, ⟨q.1.1, q.2, rfl⟩⟩
      invFun := fun pair ↦ ⟨(L.trans pair, pair.1.2), L.trans_left pair⟩
      left_inv := fun q ↦ by
        apply Subtype.ext; refine Prod.ext ?_ rfl
        exact (L.trans_unique hfree _ q.1.1 q.2 rfl).symm
      right_inv := fun pair ↦ Subtype.ext (Prod.ext (L.trans_smul pair) rfl) }
  have heΘ_cont : Continuous eΘ :=
    continuous_induced_rng.mpr
      (L.continuous_act.prodMk (continuous_snd.comp continuous_subtype_val))
  constructor
  · intro hcartan
    have hinv_cont : Continuous eΘ.symm := by
      rw [continuous_iff_continuousAt]
      rintro ⟨⟨p₁, p₂⟩, horb⟩
      let pair₀ : R := ⟨(p₁, p₂), horb⟩
      obtain ⟨K₁, hK₁_nhds, hK₁_comp, _⟩ := hcartan p₁
      obtain ⟨K₂, hK₂_nhds, hK₂_comp, hΘ₂_comp⟩ := hcartan p₂
      let a₀ : Quiver.Total G := L.trans pair₀
      have ha₀_l : a₀.left = L.anchor p₂ := L.trans_left pair₀
      have ha₀_smul : L.smul a₀ p₂ ha₀_l = p₁ := L.trans_smul pair₀
      let b₀ : Quiver.Total G := ⟨a₀.right, a₀.left, inv a₀.hom⟩
      have hb₀_l : b₀.left = L.anchor p₁ :=
        ((congrArg L.anchor ha₀_smul).symm.trans (L.anchor_smul a₀ p₂ ha₀_l)).symm
      have hb₀_smul : L.smul b₀ p₁ hb₀_l = p₂ := by
        have hact_eq : L.smul b₀ p₁ hb₀_l =
            L.smul b₀ (L.smul a₀ p₂ ha₀_l) (L.anchor_smul a₀ p₂ ha₀_l).symm := by
          change L.act ⟨(b₀, p₁), hb₀_l⟩ = L.act ⟨(b₀, L.smul a₀ p₂ ha₀_l), _⟩
          congr 1; exact Subtype.ext (Prod.ext rfl ha₀_smul.symm)
        exact hact_eq.trans (L.inv_smul_smul a₀ p₂ ha₀_l)
      have hK₂_act : K₂ ∈ 𝓝 (L.act ⟨(b₀, p₁), hb₀_l⟩) := by
        change K₂ ∈ 𝓝 (L.smul b₀ p₁ hb₀_l)
        rw [hb₀_smul]
        exact hK₂_nhds
      have hpre_K₂ : L.act ⁻¹' K₂ ∈ 𝓝 (⟨(b₀, p₁), hb₀_l⟩ : LeftActionPair G L.anchor) :=
        L.continuous_act.continuousAt.preimage_mem_nhds hK₂_act
      rw [nhds_induced] at hpre_K₂
      obtain ⟨W, hW, hWK₂⟩ := Filter.mem_comap.mp hpre_K₂
      obtain ⟨W_G, hW_G, W_P, hW_P, hW_prod⟩ := mem_nhds_prod_iff.mp hW
      obtain ⟨K_G, ⟨hK_G_nhds, hK_G_comp⟩, hK_G_sub⟩ :=
        (compact_basis_nhds b₀).mem_iff.mp hW_G
      have hV_nhds : Quiver.Total.left '' interior K_G ∈ 𝓝 (L.anchor p₁) :=
        hb₀_l ▸ (IsOpenGroupoid.isOpenMap_source (G := G)).image_mem_nhds
          (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hK_G_nhds))
      have hU₁_nhds : K₁ ∩ W_P ∩ (L.anchor ⁻¹' (Quiver.Total.left '' interior K_G)) ∈ 𝓝 p₁ :=
        Filter.inter_mem (Filter.inter_mem hK₁_nhds hW_P)
          (L.continuous_anchor.continuousAt.preimage_mem_nhds hV_nhds)
      obtain ⟨K₁', ⟨hK₁'_nhds, hK₁'_comp⟩, hK₁'_sub⟩ :=
        (compact_basis_nhds p₁).mem_iff.mp hU₁_nhds
      let C₂ : Set (LeftActionPair G L.anchor) := Θ ⁻¹' (K₂ ×ˢ K₂)
      let M : Set (LeftActionPair G L.anchor) := Θ ⁻¹' (K₁' ×ˢ K₂)
      let DomR := { r : C₂ × K_G // r.1.1.1.1.right = r.2.1.right }
      let Ψ : DomR → LeftActionPair G L.anchor := fun r ↦
        let c : Quiver.Total G := r.1.1.1.1.1
        let p' : P := r.1.1.1.1.2
        let b : Quiver.Total G := r.1.2.1
        let binv : Quiver.Total G := ⟨b.right, b.left, inv b.hom⟩
        ⟨(c.comp binv r.2, p'), (Quiver.Total.comp_left c binv r.2).trans r.1.1.1.2⟩
      have hc_cont : Continuous (fun r : DomR ↦ r.1.1.1.1.1) :=
        continuous_fst.comp (continuous_subtype_val.comp
          (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)))
      have hp'_cont : Continuous (fun r : DomR ↦ r.1.1.1.1.2) :=
        continuous_snd.comp (continuous_subtype_val.comp
          (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)))
      have hb_cont : Continuous (fun r : DomR ↦ r.1.2.1) :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
      have hΨ_cont : Continuous Ψ := by
        refine continuous_induced_rng.mpr (Continuous.prodMk ?_ hp'_cont)
        let pairFn : DomR → { p : Quiver.Total G × Quiver.Total G // p.1.right = p.2.left } :=
          fun r ↦ ⟨(r.1.1.1.1.1, ⟨r.1.2.1.right, r.1.2.1.left, inv r.1.2.1.hom⟩), r.2⟩
        have hpairFn : Continuous pairFn :=
          (hc_cont.prodMk
            (TauCeti.IsTopologicalGroupoid.continuous_inverse.comp hb_cont)).subtype_mk _
        exact TauCeti.IsTopologicalGroupoid.continuous_comp.comp hpairFn
      have hDom_closed : IsClosed
          { r : C₂ × K_G | r.1.1.1.1.right = r.2.1.right } :=
        isClosed_eq
          (TauCeti.IsTopologicalGroupoid.continuous_target.comp
            (continuous_fst.comp (continuous_subtype_val.comp
              (continuous_subtype_val.comp continuous_fst))))
          (TauCeti.IsTopologicalGroupoid.continuous_target.comp
            (continuous_subtype_val.comp continuous_snd))
      have hC₂_univ : IsCompact (Set.univ : Set C₂) := isCompact_iff_isCompact_univ.mp hΘ₂_comp
      have hKG_univ : IsCompact (Set.univ : Set K_G) := isCompact_iff_isCompact_univ.mp hK_G_comp
      have hProd_univ : IsCompact (Set.univ : Set (C₂ × K_G)) :=
        Set.univ_prod_univ ▸ hC₂_univ.prod hKG_univ
      have hDom_univ : IsCompact (Set.univ : Set DomR) := by
        have h1 := hDom_closed.isClosedEmbedding_subtypeVal.isCompact_preimage hProd_univ
        rwa [Set.preimage_univ] at h1
      have hRange_comp : IsCompact (Set.range Ψ) :=
        Set.image_univ ▸ (hDom_univ.image hΨ_cont)
      have hM_sub : M ⊆ Set.range Ψ := by
        rintro ⟨⟨a, p'⟩, ha⟩ ⟨hyK₁', hp'K₂⟩
        have hy_anc : L.anchor (L.smul a p' ha) ∈ Quiver.Total.left '' interior K_G :=
          (hK₁'_sub hyK₁').2
        obtain ⟨b, hb_int, hbl⟩ := hy_anc
        have hb_KG : b ∈ K_G := interior_subset hb_int
        have hb_l : b.left = L.anchor (L.smul a p' ha) := hbl
        have hby_K₂ : L.smul b (L.smul a p' ha) hb_l ∈ K₂ :=
          hWK₂ (hW_prod (Set.mk_mem_prod (hK_G_sub hb_KG) (hK₁'_sub hyK₁').1.2))
        have hab : a.right = b.left := (L.anchor_smul a p' ha).symm.trans hb_l.symm
        let c : Quiver.Total G := a.comp b hab
        have hc_l : c.left = L.anchor p' := (Quiver.Total.comp_left a b hab).trans ha
        have hc_smul : L.smul c p' hc_l ∈ K₂ := by
          have hcomp := L.comp_act a b p' hab ha
          change L.smul c p' hc_l = L.smul b (L.smul a p' ha) hb_l at hcomp
          rwa [hcomp]
        refine ⟨⟨(⟨⟨(c, p'), hc_l⟩, ⟨hc_smul, hp'K₂⟩⟩, ⟨b, hb_KG⟩),
          Quiver.Total.comp_right a b hab⟩, ?_⟩
        apply Subtype.ext; refine Prod.ext ?_ rfl
        exact BlowUp.total_comp_inv_right_assoc a b hab
      have hM_closed : IsClosed M :=
        (hK₁'_comp.isClosed.prod hK₂_comp.isClosed).preimage
          (L.continuous_act.prodMk (continuous_snd.comp continuous_subtype_val))
      have hM_comp : IsCompact M :=
        hRange_comp.of_isClosed_subset hM_closed hM_sub
      have hN_nhds : (Subtype.val : R → P × P) ⁻¹' (K₁' ×ˢ K₂) ∈ 𝓝 pair₀ :=
        continuous_subtype_val.continuousAt.preimage_mem_nhds (prod_mem_nhds hK₁'_nhds hK₂_nhds)
      have hN_eq : eΘ '' M = (Subtype.val : R → P × P) ⁻¹' (K₁' ×ˢ K₂) := by
        ext pair; constructor
        · rintro ⟨q, hqM, rfl⟩; exact hqM
        · intro hpair
          refine ⟨eΘ.symm pair, ?_, eΘ.apply_symm_apply pair⟩
          have hval : (eΘ (eΘ.symm pair)).1 = pair.1 :=
            congrArg Subtype.val (eΘ.apply_symm_apply pair)
          change (eΘ (eΘ.symm pair)).1 ∈ K₁' ×ˢ K₂
          rw [hval]
          exact hpair
      let res : M → (Subtype.val : R → P × P) ⁻¹' (K₁' ×ˢ K₂) := fun q ↦
        ⟨eΘ q.1, hN_eq ▸ ⟨q.1, q.2, rfl⟩⟩
      have hres_cont : Continuous res :=
        continuous_induced_rng.mpr (heΘ_cont.comp continuous_subtype_val)
      have hres_bij : Function.Bijective res := by
        refine ⟨fun q₁ q₂ h ↦ Subtype.ext (eΘ.injective (congrArg Subtype.val h)), ?_⟩
        rintro ⟨pair, hpair⟩
        obtain ⟨q, hqM, hq_eq⟩ := hN_eq.symm ▸ hpair
        exact ⟨⟨q, hqM⟩, Subtype.ext hq_eq⟩
      let hhomeo : M ≃ₜ (Subtype.val : R → P × P) ⁻¹' (K₁' ×ˢ K₂) :=
        { toEquiv := Equiv.ofBijective res hres_bij
          continuous_toFun := hres_cont
          continuous_invFun := by
            rw [continuous_iff_isClosed]; intro F hF
            have hF_comp : IsCompact F :=
              (isCompact_iff_isCompact_univ.mp hM_comp).of_isClosed_subset hF (Set.subset_univ F)
            have himg_eq : (Equiv.ofBijective res hres_bij).symm ⁻¹' F = res '' F := by
              ext y; constructor
              · intro hy; exact ⟨(Equiv.ofBijective res hres_bij).symm y, hy,
                  (Equiv.ofBijective res hres_bij).apply_symm_apply y⟩
              · rintro ⟨x, hxF, rfl⟩
                change (Equiv.ofBijective res hres_bij).symm
                  (Equiv.ofBijective res hres_bij x) ∈ F
                simpa only [Equiv.symm_apply_apply] using hxF
            change IsClosed ((Equiv.ofBijective res hres_bij).symm ⁻¹' F)
            rw [himg_eq]
            exact (hF_comp.image hres_cont).isClosed }
      have hcont_on : ContinuousOn eΘ.symm ((Subtype.val : R → P × P) ⁻¹' (K₁' ×ˢ K₂)) := by
        have hcomp :
            ((Subtype.val : R → P × P) ⁻¹' (K₁' ×ˢ K₂)).domRestrict eΘ.symm =
            Subtype.val ∘ ⇑hhomeo.symm := by
          funext ⟨pair, hpair⟩
          apply eΘ.injective
          have h1 : (hhomeo (hhomeo.symm ⟨pair, hpair⟩)).1 = pair :=
            congrArg Subtype.val (hhomeo.apply_symm_apply ⟨pair, hpair⟩)
          exact (eΘ.apply_symm_apply pair).trans h1.symm
        rw [continuousOn_iff_continuous_domRestrict, hcomp]
        exact continuous_subtype_val.comp hhomeo.symm.continuous
      exact (hcont_on pair₀ (mem_of_mem_nhds hN_nhds)).continuousAt hN_nhds
    exact (continuous_fst.comp continuous_subtype_val).comp hinv_cont
  · intro htrans p
    let u : G := L.anchor p
    let eu : Quiver.Total G := ⟨u, u, 𝟙 u⟩
    obtain ⟨C, hC_comp, hC_nhds⟩ := exists_compact_mem_nhds eu
    let pair_pp : R := ⟨(p, p), (L.orbitSetoid).refl p⟩
    have htrans_pp : L.trans pair_pp = eu :=
      (L.trans_unique hfree pair_pp eu rfl (L.one_act p)).symm
    have hpre_C : L.trans ⁻¹' C ∈ 𝓝 pair_pp :=
      htrans.continuousAt.preimage_mem_nhds (htrans_pp ▸ hC_nhds)
    rw [nhds_induced] at hpre_C
    obtain ⟨W, hW, hWC⟩ := Filter.mem_comap.mp hpre_C
    obtain ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩ := mem_nhds_prod_iff.mp hW
    obtain ⟨K, ⟨hK_nhds, hK_comp⟩, hK_sub⟩ :=
      (compact_basis_nhds p).mem_iff.mp (Filter.inter_mem hU₁ hU₂)
    refine ⟨K, hK_nhds, hK_comp, ?_⟩
    have hS_closed : IsClosed { q : Quiver.Total G × P | q.1.left = L.anchor q.2 } :=
      isClosed_eq (TauCeti.IsTopologicalGroupoid.continuous_source.comp continuous_fst)
        (L.continuous_anchor.comp continuous_snd)
    have hCK_comp :
        IsCompact ((Subtype.val : LeftActionPair G L.anchor → Quiver.Total G × P) ⁻¹' (C ×ˢ K)) :=
      hS_closed.isClosedEmbedding_subtypeVal.isCompact_preimage (hC_comp.prod hK_comp)
    have hΘ_closed : IsClosed (Θ ⁻¹' (K ×ˢ K)) :=
      (hK_comp.isClosed.prod hK_comp.isClosed).preimage
        (L.continuous_act.prodMk (continuous_snd.comp continuous_subtype_val))
    have hsub : Θ ⁻¹' (K ×ˢ K) ⊆
        (Subtype.val : LeftActionPair G L.anchor → Quiver.Total G × P) ⁻¹' (C ×ˢ K) := by
      rintro ⟨⟨a, p'⟩, ha⟩ ⟨hactK, hp'K⟩
      have horb : L.orbitSetoid (L.smul a p' ha) p' := ⟨a, ha, rfl⟩
      have ha_eq : a = L.trans ⟨(L.smul a p' ha, p'), horb⟩ :=
        L.trans_unique hfree ⟨(L.smul a p' ha, p'), horb⟩ a ha rfl
      have ha_mem : a ∈ C :=
        ha_eq ▸ hWC (hU₁₂ (Set.mk_mem_prod (hK_sub hactK).1 (hK_sub hp'K).2))
      exact ⟨ha_mem, hp'K⟩
    exact hCK_comp.of_isClosed_subset hΘ_closed hsub

/-! ### 6. Isomorphism of Isotropy Groups (`\label{prop-iso-iso}`) -/

/-- The subspace topology on the isotropy group `Aut u` induced by the canonical inclusion
`g ↦ ⟨u, u, g.asIso.hom⟩ : Aut u → Quiver.Total G`. -/
@[instance_reducible]
def autTopologicalSpace {G : Type*} [Category G] [TopologicalSpace (Quiver.Total G)] (u : G) :
    TopologicalSpace (Aut u) :=
  TopologicalSpace.induced (fun g : Aut u ↦ (⟨u, u, g.asIso.hom⟩ : Quiver.Total G)) inferInstance

/-- **Isomorphism of isotropy groups (`\label{prop-iso-iso}`, `main.tex:688`, Williams *Tool Kit*
Ex 2.3.7)**: for any `(G, H)`-equivalence `Z` and `z : Z`, the isotropy groups
`Aut (E.left.anchor z)` and `Aut (E.right.anchor z)` are isomorphic via `g ↦ τ_H(z, g · z)` and
`h ↦ τ_G(z · h, z)`. -/
noncomputable def isotropyGroupIso {G H : Type*} [Category G] [IsGroupoid G]
    [Category H] [IsGroupoid H] [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    {Z : Type*} [TopologicalSpace Z] (E : GroupoidEquivalence G H Z) (z : Z) :
    Aut (E.left.anchor z) ≃* Aut (E.right.anchor z) :=
  let u := E.left.anchor z
  let v := E.right.anchor z
  let fwdPair : Aut u → { pair : Z × Z // E.right.orbitSetoid pair.1 pair.2 } := fun g ↦
    ⟨(z, E.left.smul ⟨u, u, g.asIso.hom⟩ z rfl),
      (E.left_anchor_eq_iff z _).mp (E.left.anchor_smul ⟨u, u, g.asIso.hom⟩ z rfl).symm⟩
  let bwdPair : Aut v → { pair : Z × Z // E.left.orbitSetoid pair.1 pair.2 } := fun h ↦
    ⟨(E.right.smul z ⟨v, v, h.asIso.hom⟩ rfl, z),
      (E.right_anchor_eq_iff _ z).mp (E.right.anchor_smul z ⟨v, v, h.asIso.hom⟩ rfl)⟩
  let toFun : Aut u → Aut v := fun g ↦
    let b := E.right.trans (fwdPair g)
    have hbl : b.left = v := (E.right.anchor_smul z b (E.right.trans_right (fwdPair g))).symm.trans
      ((congrArg E.right.anchor (E.right.trans_smul (fwdPair g))).trans
        (E.right_anchor_left_smul ⟨u, u, g.asIso.hom⟩ z rfl))
    have hbr : b.right = v := (E.right.trans_right (fwdPair g)).symm
    Aut.of (asIso (Quiver.homOfEq b.hom hbl hbr))
  let invFun : Aut v → Aut u := fun h ↦
    let a := E.left.trans (bwdPair h)
    have hal : a.left = u := E.left.trans_left (bwdPair h)
    have har : a.right = u := (E.left.anchor_smul a z hal).symm.trans
      ((congrArg E.left.anchor (E.left.trans_smul (bwdPair h))).trans
        (E.left_anchor_right_smul z ⟨v, v, h.asIso.hom⟩ rfl))
    Aut.of (asIso (Quiver.homOfEq a.hom hal har))
  have hto_spec : ∀ g : Aut u,
      E.right.smul z ⟨v, v, (toFun g).asIso.hom⟩ rfl = E.left.smul ⟨u, u, g.asIso.hom⟩ z rfl := by
    intro g
    let b := E.right.trans (fwdPair g)
    have hbl : b.left = v := (E.right.anchor_smul z b (E.right.trans_right (fwdPair g))).symm.trans
      ((congrArg E.right.anchor (E.right.trans_smul (fwdPair g))).trans
        (E.right_anchor_left_smul ⟨u, u, g.asIso.hom⟩ z rfl))
    have hbr : b.right = v := (E.right.trans_right (fwdPair g)).symm
    have htot : (⟨v, v, (toFun g).asIso.hom⟩ : Quiver.Total H) = E.right.trans (fwdPair g) := by
      dsimp only [toFun]
      simp only [asIso_hom]
      exact Quiver.Total.mk_homOfEq b hbl hbr
    have hact_eq : E.right.smul z ⟨v, v, (toFun g).asIso.hom⟩ rfl =
        E.right.smul z (E.right.trans (fwdPair g)) (E.right.trans_right (fwdPair g)) := by
      change E.right.act ⟨(z, ⟨v, v, (toFun g).asIso.hom⟩), rfl⟩ =
        E.right.act ⟨(z, E.right.trans (fwdPair g)), E.right.trans_right (fwdPair g)⟩
      congr 1; exact Subtype.ext (Prod.ext rfl htot)
    exact hact_eq.trans (E.right.trans_smul (fwdPair g))
  have hinv_spec : ∀ h : Aut v,
      E.left.smul ⟨u, u, (invFun h).asIso.hom⟩ z rfl = E.right.smul z ⟨v, v, h.asIso.hom⟩ rfl := by
    intro h
    let a := E.left.trans (bwdPair h)
    have hal : a.left = u := E.left.trans_left (bwdPair h)
    have har : a.right = u := (E.left.anchor_smul a z hal).symm.trans
      ((congrArg E.left.anchor (E.left.trans_smul (bwdPair h))).trans
        (E.left_anchor_right_smul z ⟨v, v, h.asIso.hom⟩ rfl))
    have htot : (⟨u, u, (invFun h).asIso.hom⟩ : Quiver.Total G) = E.left.trans (bwdPair h) := by
      dsimp only [invFun]
      simp only [asIso_hom]
      exact Quiver.Total.mk_homOfEq a hal har
    have hact_eq : E.left.smul ⟨u, u, (invFun h).asIso.hom⟩ z rfl =
        E.left.smul (E.left.trans (bwdPair h)) z (E.left.trans_left (bwdPair h)) := by
      change E.left.act ⟨(⟨u, u, (invFun h).asIso.hom⟩, z), rfl⟩ =
        E.left.act ⟨(E.left.trans (bwdPair h), z), E.left.trans_left (bwdPair h)⟩
      congr 1; exact Subtype.ext (Prod.ext htot rfl)
    exact hact_eq.trans (E.left.trans_smul (bwdPair h))
  have hto_unique : ∀ (g : Aut u) (h : Aut v),
      E.right.smul z ⟨v, v, h.asIso.hom⟩ rfl = E.left.smul ⟨u, u, g.asIso.hom⟩ z rfl →
      toFun g = h := by
    intro g h hsmul
    have heq := E.right.eq_of_smul_eq E.right_free rfl rfl (hsmul.trans (hto_spec g).symm)
    simp only [Quiver.Total.mk.injEq, heq_eq_eq, true_and] at heq
    exact Aut.ext (Iso.ext heq.symm)
  { toFun := toFun
    invFun := invFun
    left_inv := fun g ↦ by
      apply Aut.ext; apply Iso.ext
      have heq := E.left.eq_of_smul_eq E.left_free rfl rfl
        ((hinv_spec (toFun g)).trans (hto_spec g))
      simp only [Quiver.Total.mk.injEq, heq_eq_eq, true_and] at heq
      exact heq
    right_inv := fun h ↦ hto_unique (invFun h) h (hinv_spec h).symm
    map_mul' := fun g₁ g₂ ↦ by
      refine hto_unique (g₁ * g₂) (toFun g₁ * toFun g₂) ?_
      let a₁ : Quiver.Total G := ⟨u, u, g₁.asIso.hom⟩
      let a₂ : Quiver.Total G := ⟨u, u, g₂.asIso.hom⟩
      let b₁ : Quiver.Total H := ⟨v, v, (toFun g₁).asIso.hom⟩
      let b₂ : Quiver.Total H := ⟨v, v, (toFun g₂).asIso.hom⟩
      have hcomp_R : (⟨v, v, (toFun g₁ * toFun g₂).asIso.hom⟩ : Quiver.Total H) =
          b₂.comp b₁ rfl := by
        rw [total_comp_mk, Aut.mul_asIso, Iso.trans_hom]
      have hcomp_L : (⟨u, u, (g₁ * g₂).asIso.hom⟩ : Quiver.Total G) = a₂.comp a₁ rfl := by
        rw [total_comp_mk, Aut.mul_asIso, Iso.trans_hom]
      have hR1 : E.right.smul z ⟨v, v, (toFun g₁ * toFun g₂).asIso.hom⟩ rfl =
          E.right.smul z (b₂.comp b₁ rfl) (Quiver.Total.comp_right b₂ b₁ rfl).symm := by
        change E.right.act ⟨(z, ⟨v, v, (toFun g₁ * toFun g₂).asIso.hom⟩), rfl⟩ =
          E.right.act ⟨(z, b₂.comp b₁ rfl), (Quiver.Total.comp_right b₂ b₁ rfl).symm⟩
        congr 1; exact Subtype.ext (Prod.ext rfl hcomp_R)
      have hR2 : E.right.smul (E.right.smul z b₁ rfl) b₂ (E.right.anchor_smul z b₁ rfl) =
          E.right.smul (E.left.smul a₁ z rfl) b₂ (E.right_anchor_left_smul a₁ z rfl) := by
        change E.right.act ⟨(E.right.smul z b₁ rfl, b₂), E.right.anchor_smul z b₁ rfl⟩ =
          E.right.act ⟨(E.left.smul a₁ z rfl, b₂), E.right_anchor_left_smul a₁ z rfl⟩
        congr 1; exact Subtype.ext (Prod.ext (hto_spec g₁) rfl)
      have hL1 : E.left.smul a₁ (E.right.smul z b₂ rfl)
            (E.left_anchor_right_smul z b₂ rfl).symm =
          E.left.smul a₁ (E.left.smul a₂ z rfl) (E.left.anchor_smul a₂ z rfl).symm := by
        change E.left.act ⟨(a₁, E.right.smul z b₂ rfl),
            (E.left_anchor_right_smul z b₂ rfl).symm⟩ =
          E.left.act ⟨(a₁, E.left.smul a₂ z rfl), (E.left.anchor_smul a₂ z rfl).symm⟩
        congr 1; exact Subtype.ext (Prod.ext rfl (hto_spec g₂))
      have hL2 : E.left.smul (a₂.comp a₁ rfl) z ((Quiver.Total.comp_left a₂ a₁ rfl).trans rfl) =
          E.left.smul ⟨u, u, (g₁ * g₂).asIso.hom⟩ z rfl := by
        change E.left.act ⟨(a₂.comp a₁ rfl, z), (Quiver.Total.comp_left a₂ a₁ rfl).trans rfl⟩ =
          E.left.act ⟨(⟨u, u, (g₁ * g₂).asIso.hom⟩, z), rfl⟩
        congr 1; exact Subtype.ext (Prod.ext hcomp_L.symm rfl)
      calc E.right.smul z ⟨v, v, (toFun g₁ * toFun g₂).asIso.hom⟩ rfl
          = E.right.smul z (b₂.comp b₁ rfl) (Quiver.Total.comp_right b₂ b₁ rfl).symm := hR1
        _ = E.right.smul (E.right.smul z b₁ rfl) b₂ (E.right.anchor_smul z b₁ rfl) :=
              E.right.act_comp z b₂ b₁ rfl rfl
        _ = E.right.smul (E.left.smul a₁ z rfl) b₂ (E.right_anchor_left_smul a₁ z rfl) := hR2
        _ = E.left.smul a₁ (E.right.smul z b₂ rfl)
              (E.left_anchor_right_smul z b₂ rfl).symm :=
              E.smul_comm a₁ z b₂ rfl rfl
        _ = E.left.smul a₁ (E.left.smul a₂ z rfl) (E.left.anchor_smul a₂ z rfl).symm := hL1
        _ = E.left.smul (a₂.comp a₁ rfl) z ((Quiver.Total.comp_left a₂ a₁ rfl).trans rfl) :=
              (E.left.comp_act a₂ a₁ z rfl rfl).symm
        _ = E.left.smul ⟨u, u, (g₁ * g₂).asIso.hom⟩ z rfl := hL2 }

section IsotropyHomeomorph

attribute [local instance] autTopologicalSpace

/-- Homeomorphism of isotropy groups (`\label{prop-iso-iso}`, `main.tex:697, 702`) when `Aut u`
carries the subspace topology `autTopologicalSpace u` induced from `Quiver.Total`. -/
noncomputable def isotropyGroupHomeomorph {G H : Type*} [Category G] [IsGroupoid G]
    [Category H] [IsGroupoid H] [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    {Z : Type*} [TopologicalSpace Z] (E : GroupoidEquivalence G H Z) (z : Z) :
    Aut (E.left.anchor z) ≃ₜ Aut (E.right.anchor z) := by
  let u := E.left.anchor z
  let v := E.right.anchor z
  let fwdPair : Aut u → { pair : Z × Z // E.right.orbitSetoid pair.1 pair.2 } := fun g ↦
    ⟨(z, E.left.smul ⟨u, u, g.asIso.hom⟩ z rfl),
      (E.left_anchor_eq_iff z _).mp (E.left.anchor_smul ⟨u, u, g.asIso.hom⟩ z rfl).symm⟩
  let bwdPair : Aut v → { pair : Z × Z // E.left.orbitSetoid pair.1 pair.2 } := fun h ↦
    ⟨(E.right.smul z ⟨v, v, h.asIso.hom⟩ rfl, z),
      (E.right_anchor_eq_iff _ z).mp (E.right.anchor_smul z ⟨v, v, h.asIso.hom⟩ rfl)⟩
  have hfwd_cont : Continuous fwdPair :=
    continuous_induced_rng.mpr (continuous_const.prodMk
      (E.left.continuous_act.comp
        ((continuous_induced_dom.prodMk continuous_const).subtype_mk _)))
  have hbwd_cont : Continuous bwdPair :=
    continuous_induced_rng.mpr ((E.right.continuous_act.comp
      ((continuous_const.prodMk continuous_induced_dom).subtype_mk _)).prodMk continuous_const)
  refine
    { toEquiv := (isotropyGroupIso E z).toEquiv
      continuous_toFun := continuous_induced_rng.mpr
        (((E.right.continuous_trans E.right_free E.right_proper).comp hfwd_cont).congr fun g ↦ by
          let b := E.right.trans (fwdPair g)
          have hbl : b.left = v :=
            (E.right.anchor_smul z b (E.right.trans_right (fwdPair g))).symm.trans
              ((congrArg E.right.anchor (E.right.trans_smul (fwdPair g))).trans
                (E.right_anchor_left_smul ⟨u, u, g.asIso.hom⟩ z rfl))
          have hbr : b.right = v := (E.right.trans_right (fwdPair g)).symm
          change b = ⟨v, v, Quiver.homOfEq b.hom hbl hbr⟩
          exact (Quiver.Total.mk_homOfEq b hbl hbr).symm)
      continuous_invFun := continuous_induced_rng.mpr
        (((E.left.continuous_trans E.left_free E.left_proper).comp hbwd_cont).congr fun h ↦ by
          let a := E.left.trans (bwdPair h)
          have hal : a.left = u := E.left.trans_left (bwdPair h)
          have har : a.right = u := (E.left.anchor_smul a z hal).symm.trans
            ((congrArg E.left.anchor (E.left.trans_smul (bwdPair h))).trans
              (E.left_anchor_right_smul z ⟨v, v, h.asIso.hom⟩ rfl))
          change a = ⟨u, u, Quiver.homOfEq a.hom hal har⟩
          exact (Quiver.Total.mk_homOfEq a hal har).symm) }

end IsotropyHomeomorph

/-! ### 7. Principal Groupoids, Corollary 2.10, and Blow-Up Translation Formula -/

/-- A groupoid `G` is principal (`main.tex:707`) if the action of `G` on its unit space is free,
equivalently if every isotropy arrow `u ⟶ u` equals `𝟙 u`. -/
def IsPrincipalGroupoid (G : Type*) [Category G] : Prop :=
  ∀ (u : G) (f : u ⟶ u), f = 𝟙 u

/-- `IsPrincipalGroupoid G` is equivalent to freeness of `LeftGroupoidAction.self G`. -/
theorem isPrincipalGroupoid_iff_self_isFree (G : Type*) [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    [TauCeti.IsTopologicalGroupoid G] :
    IsPrincipalGroupoid G ↔ (LeftGroupoidAction.self G).IsFree := by
  constructor
  · intro h a w hu hact
    obtain ⟨u, v, f⟩ := a
    dsimp only [LeftGroupoidAction.self_anchor, LeftGroupoidAction.self_smul] at hu hact
    subst u; subst v
    rw [h w f]
    simp [LeftGroupoidAction.self_anchor]
  · intro h u f
    have hunit := h ⟨u, u, f⟩ u rfl rfl
    simp only [LeftGroupoidAction.self_anchor, Quiver.Total.mk.injEq, heq_eq_eq, true_and] at hunit
    exact hunit

/-- Groupoid equivalence preserves principal groupoids (`main.tex:708–709`), following directly
from Proposition 2.9 (`isotropyGroupIso`). -/
theorem isPrincipalGroupoid_of_equivalence {G H : Type*} [Category G] [IsGroupoid G]
    [Category H] [IsGroupoid H] [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    {Z : Type*} [TopologicalSpace Z] (E : GroupoidEquivalence G H Z)
    (hH : IsPrincipalGroupoid H) : IsPrincipalGroupoid G := by
  intro u f
  obtain ⟨z, rfl⟩ := E.surjective_left_anchor u
  let φ := isotropyGroupIso E z
  have h1 : φ (Aut.of (asIso f)) = 1 :=
    Aut.ext (Iso.ext ((hH (E.right.anchor z) (φ (Aut.of (asIso f))).asIso.hom).trans
      (by simp)))
  have h2 : Aut.of (asIso f) = 1 := φ.injective (h1.trans (map_one φ).symm)
  have h3 := congrArg (fun g : Aut (E.left.anchor z) ↦ g.asIso.hom) h2
  simpa using h3

/-- Equivalence of principal property across `EquivalentGroupoids`. -/
theorem isPrincipalGroupoid_iff_of_equivalence {G : Type*} {H : Type*}
    [Category G] [IsGroupoid G] [Category H] [IsGroupoid H]
    [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    [TauCeti.IsTopologicalGroupoid G] [TauCeti.IsTopologicalGroupoid H]
    (heq : EquivalentGroupoids G H) :
    IsPrincipalGroupoid G ↔ IsPrincipalGroupoid H := by
  constructor
  · intro hG
    obtain ⟨Z, tZ, ⟨E⟩⟩ := heq.symm
    exact isPrincipalGroupoid_of_equivalence E hG
  · intro hH
    obtain ⟨Z, tZ, ⟨E⟩⟩ := heq
    exact isPrincipalGroupoid_of_equivalence E hH

/-- **Corollary 2.10 (`\label{cor-free-cartan-equi}`, `main.tex:715`)**:
if `G` and `H` are equivalent locally compact Hausdorff groupoids with open range and source maps,
then `H` is a principal Cartan groupoid if and only if `G` is a principal Cartan groupoid. -/
theorem principal_cartan_of_equivalence {G : Type*} {H : Type*}
    [Category G] [IsGroupoid G] [Category H] [IsGroupoid H]
    [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    [IsOpenGroupoid G] [IsOpenGroupoid H]
    (heq : EquivalentGroupoids G H) :
    (IsPrincipalGroupoid H ∧ IsCartanGroupoid H) ↔
      (IsPrincipalGroupoid G ∧ IsCartanGroupoid G) := by
  have hprin := isPrincipalGroupoid_iff_of_equivalence heq
  have hcart := (proper_and_cartan_of_equivalence heq).2
  exact ⟨fun ⟨hH1, hH2⟩ ↦ ⟨hprin.mpr hH1, hcart.mpr hH2⟩,
    fun ⟨hG1, hG2⟩ ↦ ⟨hprin.mp hG1, hcart.mp hG2⟩⟩

/-- Any blow-up `BlowUp G f` of a principal groupoid `G` is principal (`main.tex:724`). -/
theorem IsPrincipalGroupoid.blowUp {G : Type*} [Category G] {X : Type*} (f : X → G)
    (hprin : IsPrincipalGroupoid G) : IsPrincipalGroupoid (BlowUp G f) := fun x φ ↦
  InducedCategory.hom_ext (hprin (f x) φ.hom)

/-- **Translation-map formula on blow-up unit spaces (`\eqref{eq:5}`, `main.tex:726`)**:
for a principal groupoid `G` and continuous `f : X → G`, the unit-space translation maps of
`BlowUp G f` and `G` satisfy `τ_{G[X]}(x, y) = (y, x, τ_G(f(x), f(y)))` (sending `y` to `x`). -/
theorem blowUp_trans_eq {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    [TauCeti.IsTopologicalGroupoid G]
    {X : Type*} [TopologicalSpace X] {f : X → G} (hf_cont : Continuous f)
    (hprin : IsPrincipalGroupoid G) :
    let selfGX :=
      @LeftGroupoidAction.self (BlowUp G f) _ _ _ _
        (InducedCategory.isTopologicalGroupoid_of_continuous hf_cont)
    ∀ (pair : { pair : BlowUp G f × BlowUp G f //
      selfGX.orbitSetoid pair.1 pair.2 }),
    have horbG : (LeftGroupoidAction.self G).orbitSetoid (f pair.1.1) (f pair.1.2) :=
      let ⟨a, ha, hact⟩ := pair.2
      ⟨⟨f a.left, f a.right, a.hom.hom⟩, congrArg f ha, congrArg f hact⟩
    let τG := (LeftGroupoidAction.self G).trans ⟨(f pair.1.1, f pair.1.2), horbG⟩
    selfGX.trans pair =
      ⟨pair.1.2, pair.1.1,
        InducedCategory.homMk (F := f) (X := pair.1.2) (Y := pair.1.1)
          (Quiver.homOfEq τG.hom
            ((LeftGroupoidAction.self G).trans_left _)
            ((LeftGroupoidAction.self G).trans_smul _))⟩ := by
  have := InducedCategory.isTopologicalGroupoid_of_continuous hf_cont
  intro selfGX pair
  have horbG : (LeftGroupoidAction.self G).orbitSetoid (f pair.1.1) (f pair.1.2) :=
    let ⟨a, ha, hact⟩ := pair.2
    ⟨⟨f a.left, f a.right, a.hom.hom⟩, congrArg f ha, congrArg f hact⟩
  let τG := (LeftGroupoidAction.self G).trans ⟨(f pair.1.1, f pair.1.2), horbG⟩
  let a₀ : Quiver.Total (BlowUp G f) :=
    ⟨pair.1.2, pair.1.1,
      InducedCategory.homMk (F := f) (X := pair.1.2) (Y := pair.1.1)
        (Quiver.homOfEq τG.hom
          ((LeftGroupoidAction.self G).trans_left _)
          ((LeftGroupoidAction.self G).trans_smul _))⟩
  have hfree : selfGX.IsFree :=
    (isPrincipalGroupoid_iff_self_isFree (BlowUp G f)).mp (hprin.blowUp f)
  exact (selfGX.trans_unique hfree pair a₀ rfl rfl).symm

end Papers.arxiv_2203_15620
