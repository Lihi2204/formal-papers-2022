module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Tamás Király, Tamás
   Schwarcz, Yutaro Yamaguchi, Yu Yokoi, "Hypergraph characterization of split matroids",
   arXiv:2202.04371, https://arxiv.org/abs/2202.04371, DOI:
   https://doi.org/10.1016/j.jcta.2022.105697. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04371.ConnectedExcludedMinorModels

/-!
# Connected Excluded Minors for Split Matroids ($S_1, S_2, S_3, S_4$)

This module completes the classification of connected excluded minors for the class of split
matroids in Section 5.1 (, Theorem 12) of Bérczi, Király, Schwarcz, Yamaguchi, and
Yokoi, *"Hypergraph characterization of split matroids"* (`arXiv:2202.04371`):

- **Unique contracted-loop structure**: any proper minor `M ／ X` of a connected excluded minor `M`
  containing `excludedMinorElem` with `X.Nonempty` has a unique loop and is disconnected, forcing
  both `X.ncard = 1` and (by duality) `Y.ncard = 1` when `(M ／ X) ＼ Y ≅ excludedMinorElem`.
- **Complete connected excluded-minor classification (Theorem 12)**:
  `connected_excludedMinor_isHyperplaneSplitMatroid_iff` and
  `connected_excludedMinor_isSplitMatroid_iff` prove that a finite connected matroid `M` is a
  minor-minimal non-split matroid if and only if `M` is isomorphic to `splitExclMinorS1`,
  `splitExclMinorS2`, `splitExclMinorS3`, or `splitExclMinorS4`.

## Main declarations

- `connected_excludedMinor_isHyperplaneSplitMatroid_iff`: Theorem 12 (`split.tex` lines 384–456)
  stated using `IsHyperplaneSplitMatroid`.
- `connected_excludedMinor_isSplitMatroid_iff`: Theorem 12 (`split.tex` lines 384–456) stated
  using `IsSplitMatroid`.

## Source correspondence

In `split.tex`:
- Lines 384–456 (, Theorem 12):
  `connected_excludedMinor_isHyperplaneSplitMatroid_iff`,
  `connected_excludedMinor_isSplitMatroid_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_04371

open Set Function Matroid

section ConnectedExcludedMinorsTheorem

variable {α : Type*}

private lemma iso_ncard_eq_local {γ δ : Type*} {A : Matroid γ} {B : Matroid δ} (e : A.Iso B) :
    A.E.ncard = B.E.ncard :=
  ncard_congr (fun x hx ↦ (e.toEquiv ⟨x, hx⟩).1) (fun x hx ↦ (e.toEquiv ⟨x, hx⟩).2)
    (fun _ _ _ _ h ↦ Subtype.mk.inj (e.toEquiv.injective (Subtype.ext h)))
    (fun y hy ↦ ⟨(e.toEquiv.symm ⟨y, hy⟩).1, (e.toEquiv.symm ⟨y, hy⟩).2,
      congr_arg Subtype.val (e.toEquiv.apply_symm_apply ⟨y, hy⟩)⟩)

private lemma exists_two_of_one_lt_ncard {S : Set α} (hS : S.Finite) (h : 1 < S.ncard) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y := by
  obtain ⟨x, hx⟩ := nonempty_of_ncard_ne_zero (by omega : S.ncard ≠ 0)
  have h1 : (S \ {x}).ncard + 1 = S.ncard := by
    have h' := ncard_sdiff_add_ncard_of_subset (singleton_subset_iff.mpr hx) hS
    rwa [ncard_singleton] at h'
  obtain ⟨y, hy⟩ := nonempty_of_ncard_ne_zero (by omega : (S \ {x}).ncard ≠ 0)
  exact ⟨x, hx, y, hy.1, Ne.symm hy.2⟩

private lemma iso_image_singleton_val {γ δ : Type*} {A : Matroid γ} {B : Matroid δ}
    (e : A.Iso B) {x : γ} (hx : x ∈ A.E) :
    e.image {x} = {(e.toEquiv ⟨x, hx⟩ : δ)} := by
  rw [Iso.image_def]
  ext y
  simp only [mem_image, mem_preimage, mem_singleton_iff, Subtype.exists]
  exact ⟨fun ⟨_, _, ⟨_, _, rfl, hab⟩, rfl⟩ ↦ congr_arg Subtype.val hab.symm,
    fun h ↦ h ▸ ⟨_, (e.toEquiv ⟨x, hx⟩).2, ⟨x, hx, rfl, rfl⟩, rfl⟩⟩

private lemma iso_indep_singleton_iff {γ δ : Type*} {A : Matroid γ} {B : Matroid δ}
    (e : A.Iso B) {y : δ} (hy : y ∈ B.E) :
    A.Indep {(e.toEquiv.symm ⟨y, hy⟩ : γ)} ↔ B.Indep {y} := by
  have h1 : e.symm.image {y} = {(e.toEquiv.symm ⟨y, hy⟩ : γ)} := by
    simpa [Iso.symm_toEquiv] using iso_image_singleton_val e.symm hy
  rw [← h1, e.symm.indep_image_iff (singleton_subset_iff.mpr hy)]

private lemma iso_isLoop_of {γ δ : Type*} {A : Matroid γ} {B : Matroid δ}
    (e : A.Iso B) {y : δ} (hy : y ∈ B.E) (hlp : B.IsLoop y) :
    A.IsLoop (e.toEquiv.symm ⟨y, hy⟩ : γ) := by
  rw [← singleton_not_indep (e.toEquiv.symm ⟨y, hy⟩).2, iso_indep_singleton_iff e hy]
  exact (singleton_not_indep hy).mpr hlp

private lemma iso_isColoop_of {γ δ : Type*} {A : Matroid γ} {B : Matroid δ}
    (e : A.Iso B) {y : δ} (hy : y ∈ B.E) (hcol : B.IsColoop y) :
    A.IsColoop (e.toEquiv.symm ⟨y, hy⟩ : γ) := by
  have h1 : A✶.IsLoop (e.dual.toEquiv.symm ⟨y, by rw [dual_ground]; exact hy⟩ : γ) :=
    iso_isLoop_of e.dual (by rw [dual_ground]; exact hy) (dual_isLoop_iff_isColoop.mpr hcol)
  exact dual_isLoop_iff_isColoop.mp h1

private lemma excludedMinorElem_isLoop_inl_inl :
    excludedMinorElem.IsLoop (Sum.inl (Sum.inl (0 : Fin 1))) := by
  rw [← singleton_not_indep (by rw [excludedMinorElem_ground]; exact mem_univ _),
    excludedMinorElem_def, sum_indep_iff, sum_indep_iff, unif_indep_iff]
  intro h
  have h1 := h.1.1
  have hsub : Sum.inl ⁻¹' (Sum.inl ⁻¹' ({Sum.inl (Sum.inl (0 : Fin 1))} :
      Set ((Fin 1 ⊕ Fin 2) ⊕ Fin 1))) = {0} := by
    ext x; fin_cases x; simp
  rw [hsub, encard_singleton] at h1
  norm_num at h1

private lemma excludedMinorElem_indep_inl_inr (i : Fin 2) :
    excludedMinorElem.Indep {Sum.inl (Sum.inr i)} := by
  rw [excludedMinorElem_def, sum_indep_iff, sum_indep_iff, unif_indep_iff, unif_indep_iff,
    unif_indep_iff]
  have h1 : Sum.inl ⁻¹' (Sum.inl ⁻¹' ({Sum.inl (Sum.inr i)} :
      Set ((Fin 1 ⊕ Fin 2) ⊕ Fin 1))) = ∅ := by ext x; simp
  have h2 : Sum.inr ⁻¹' (Sum.inl ⁻¹' ({Sum.inl (Sum.inr i)} :
      Set ((Fin 1 ⊕ Fin 2) ⊕ Fin 1))) = {i} := by
    ext x; simp [Sum.inl.injEq, Sum.inr.injEq]
  have h3 : Sum.inr ⁻¹' ({Sum.inl (Sum.inr i)} :
      Set ((Fin 1 ⊕ Fin 2) ⊕ Fin 1)) = ∅ := by ext x; simp
  rw [h1, h2, h3]
  simp

private lemma excludedMinorElem_isColoop_inr :
    excludedMinorElem.IsColoop (Sum.inr (0 : Fin 1)) := by
  rw [← dual_isLoop_iff_isColoop, ← singleton_not_indep (by simp), excludedMinorElem_def,
    sum_dual, sum_dual, unif_dual_eq (by omega), unif_dual_eq (by omega),
    unif_dual_eq (by omega), sum_indep_iff, sum_indep_iff, unif_indep_iff, unif_indep_iff,
    unif_indep_iff]
  intro h
  have hsub : Sum.inr ⁻¹' ({Sum.inr (0 : Fin 1)} : Set ((Fin 1 ⊕ Fin 2) ⊕ Fin 1)) = {0} := by
    ext x; fin_cases x; simp
  have h1 := h.2
  rw [hsub, encard_singleton] at h1
  norm_num at h1

private lemma restrict_union_sum_isIso_local {M : Matroid α} {C₁ C₂ : Set α}
    (hC₁sep : M.IsSeparator C₁) (hC₂ : C₂ ⊆ M.E) (hdisj : Disjoint C₁ C₂) :
    ((M ↾ C₁).sum (M ↾ C₂)).IsIso (M ↾ (C₁ ∪ C₂)) := by
  classical
  let e : ((M ↾ C₁).sum (M ↾ C₂)).E ≃ (M ↾ (C₁ ∪ C₂)).E :=
    { toFun := fun z ↦
        ⟨Sum.elim Subtype.val Subtype.val
          (match z with
          | ⟨Sum.inl a, hz⟩ => Sum.inl ⟨a, by
              rcases (by simpa [sum_ground, restrict_ground_eq] using hz :
                (Sum.inl a : α ⊕ α) ∈ Sum.inl '' C₁ ∪ Sum.inr '' C₂) with
                ⟨_, ha, h⟩ | ⟨_, _, h⟩
              · exact Sum.inl.inj h ▸ ha
              · cases h⟩
          | ⟨Sum.inr b, hz⟩ => Sum.inr ⟨b, by
              rcases (by simpa [sum_ground, restrict_ground_eq] using hz :
                (Sum.inr b : α ⊕ α) ∈ Sum.inl '' C₁ ∪ Sum.inr '' C₂) with
                ⟨_, _, h⟩ | ⟨_, hb, h⟩
              · cases h
              · exact Sum.inr.inj h ▸ hb⟩),
          by
            rw [restrict_ground_eq]
            rcases z with ⟨a | b, hz⟩
            · rcases (by simpa [sum_ground, restrict_ground_eq] using hz :
                (Sum.inl a : α ⊕ α) ∈ Sum.inl '' C₁ ∪ Sum.inr '' C₂) with
                ⟨_, ha, h⟩ | ⟨_, _, h⟩
              · exact Or.inl (Sum.inl.inj h ▸ ha)
              · cases h
            · rcases (by simpa [sum_ground, restrict_ground_eq] using hz :
                (Sum.inr b : α ⊕ α) ∈ Sum.inl '' C₁ ∪ Sum.inr '' C₂) with
                ⟨_, _, h⟩ | ⟨_, hb, h⟩
              · cases h
              · exact Or.inr (Sum.inr.inj h ▸ hb)⟩
      invFun := fun x ↦
        if hx : x.1 ∈ C₁ then
          ⟨Sum.inl x.1, by rw [sum_ground, restrict_ground_eq]; exact Or.inl ⟨x.1, hx, rfl⟩⟩
        else
          ⟨Sum.inr x.1, by
            rw [sum_ground, restrict_ground_eq]
            have hx2 : x.1 ∈ C₂ := ((by simpa [restrict_ground_eq] using x.2 :
              x.1 ∈ C₁ ∪ C₂)).resolve_left hx
            exact Or.inr ⟨x.1, hx2, rfl⟩⟩
      left_inv := fun z ↦ by
        rcases z with ⟨a | b, hz⟩
        · have ha : a ∈ C₁ := by
            rcases (by simpa [sum_ground, restrict_ground_eq] using hz :
              (Sum.inl a : α ⊕ α) ∈ Sum.inl '' C₁ ∪ Sum.inr '' C₂) with
              ⟨_, ha, h⟩ | ⟨_, _, h⟩
            · exact Sum.inl.inj h ▸ ha
            · cases h
          simp [ha]
        · have hb : b ∈ C₂ := by
            rcases (by simpa [sum_ground, restrict_ground_eq] using hz :
              (Sum.inr b : α ⊕ α) ∈ Sum.inl '' C₁ ∪ Sum.inr '' C₂) with
              ⟨_, _, h⟩ | ⟨_, hb, h⟩
            · cases h
            · exact Sum.inr.inj h ▸ hb
          have hb1 : b ∉ C₁ := hdisj.notMem_of_mem_right hb
          simp [hb1]
      right_inv := fun x ↦ Subtype.ext (by by_cases hx : x.1 ∈ C₁ <;> simp [hx]) }
  refine ⟨Iso.ofForallIndep e fun I ↦ ?_⟩
  let J : Set α := (↑) '' (e '' I)
  have hJsub : J ⊆ C₁ ∪ C₂ := by rintro _ ⟨y, _, rfl⟩; simpa [restrict_ground_eq] using y.2
  have hJE : J ⊆ M.E := hJsub.trans (union_subset hC₁sep.subset_ground hC₂)
  have hJ1 : J ∩ C₁ = Sum.inl ⁻¹' ((↑) '' I : Set (α ⊕ α)) := by
    ext a; constructor
    · rintro ⟨⟨⟨a', _⟩, hzI, rfl⟩, ha1⟩
      rcases hzI with ⟨⟨u | v, hu⟩, huI, heq⟩
      · have hua : u = a' := congr_arg Subtype.val heq
        subst hua; exact ⟨⟨Sum.inl u, hu⟩, huI, rfl⟩
      · have hva : v = a' := congr_arg Subtype.val heq
        subst hva
        have hv2 : v ∈ C₂ := by
          rcases (by simpa [sum_ground, restrict_ground_eq] using hu :
            (Sum.inr v : α ⊕ α) ∈ Sum.inl '' C₁ ∪ Sum.inr '' C₂) with
            ⟨_, _, h⟩ | ⟨_, hb, h⟩
          · cases h
          · exact Sum.inr.inj h ▸ hb
        exact False.elim (hdisj.notMem_of_mem_left ha1 hv2)
    · rintro ⟨⟨u | v, hu⟩, huI, h⟩
      · cases h
        have ha1 : a ∈ C₁ := by
          rcases (by simpa [sum_ground, restrict_ground_eq] using hu :
            (Sum.inl a : α ⊕ α) ∈ Sum.inl '' C₁ ∪ Sum.inr '' C₂) with
            ⟨_, ha, h'⟩ | ⟨_, _, h'⟩
          · exact Sum.inl.inj h' ▸ ha
          · cases h'
        exact ⟨⟨e ⟨Sum.inl a, hu⟩, ⟨⟨Sum.inl a, hu⟩, huI, rfl⟩, rfl⟩, ha1⟩
      · cases h
  have hJ2 : J \ C₁ = Sum.inr ⁻¹' ((↑) '' I : Set (α ⊕ α)) := by
    ext b; constructor
    · rintro ⟨⟨⟨b', _⟩, hzI, rfl⟩, hb1⟩
      rcases hzI with ⟨⟨u | v, hu⟩, huI, heq⟩
      · have hub : u = b' := congr_arg Subtype.val heq
        subst hub
        have hu1 : u ∈ C₁ := by
          rcases (by simpa [sum_ground, restrict_ground_eq] using hu :
            (Sum.inl u : α ⊕ α) ∈ Sum.inl '' C₁ ∪ Sum.inr '' C₂) with
            ⟨_, ha, h'⟩ | ⟨_, _, h'⟩
          · exact Sum.inl.inj h' ▸ ha
          · cases h'
        exact False.elim (hb1 hu1)
      · have hvb : v = b' := congr_arg Subtype.val heq
        subst hvb; exact ⟨⟨Sum.inr v, hu⟩, huI, rfl⟩
    · rintro ⟨⟨u | v, hu⟩, huI, h⟩
      · cases h
      · cases h
        have hb2 : b ∈ C₂ := by
          rcases (by simpa [sum_ground, restrict_ground_eq] using hu :
            (Sum.inr b : α ⊕ α) ∈ Sum.inl '' C₁ ∪ Sum.inr '' C₂) with
            ⟨_, _, h'⟩ | ⟨_, hb, h'⟩
          · cases h'
          · exact Sum.inr.inj h' ▸ hb
        exact ⟨⟨e ⟨Sum.inr b, hu⟩, ⟨⟨Sum.inr b, hu⟩, huI, rfl⟩, rfl⟩,
          hdisj.notMem_of_mem_right hb2⟩
  have h1sub : Sum.inl ⁻¹' ((↑) '' I : Set (α ⊕ α)) ⊆ C₁ := by rw [← hJ1]; exact inter_subset_right
  have h2sub : Sum.inr ⁻¹' ((↑) '' I : Set (α ⊕ α)) ⊆ C₂ := by
    rw [← hJ2]; rintro x ⟨hxJ, hx1⟩; exact (hJsub hxJ).resolve_left hx1
  rw [sum_indep_iff, restrict_indep_iff, restrict_indep_iff, restrict_indep_iff,
    and_iff_left h1sub, and_iff_left h2sub, and_iff_left hJsub, ← hJ1, ← hJ2, hC₁sep.2 hJE]

private lemma connectedComponents_disjoint_of_ne {N : Matroid α} [N.Finite] {C₁ C₂ : Set α}
    (hC₁ : C₁ ∈ N.connectedComponents) (hC₂ : C₂ ∈ N.connectedComponents) (hne : C₁ ≠ C₂) :
    Disjoint C₁ C₂ := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  obtain ⟨e₁, _, rfl⟩ := mem_connectedComponents_iff.mp hC₁
  obtain ⟨e₂, _, rfl⟩ := mem_connectedComponents_iff.mp hC₂
  apply hne
  ext w
  exact ⟨fun hw ↦ ⟨hw.1, hz2.2.trans (hz1.2.symm.trans hw.2)⟩,
    fun hw ↦ ⟨hw.1, hz1.2.trans (hz2.2.symm.trans hw.2)⟩⟩

private lemma wheelTwo_hasIsoMinor_unif_one_two : wheelTwo.HasIsoMinor (unif 1 2) := by
  have h2 : (((unif 0 1).sum (unif 1 2)) ＼ ({Sum.inl (0 : Fin 1)} : Set (Fin 1 ⊕ Fin 2))).IsIso
      (unif 1 2) := by
    let f : (((unif 0 1).sum (unif 1 2)) ＼ ({Sum.inl (0 : Fin 1)} : Set (Fin 1 ⊕ Fin 2))).E ≃
        (unif 1 2).E :=
      { toFun := fun x ↦ match x with
          | ⟨Sum.inl a, hx⟩ =>
              False.elim (by rw [delete_ground] at hx; exact hx.2 (by fin_cases a; rfl))
          | ⟨Sum.inr b, _⟩ => ⟨b, mem_univ _⟩
        invFun := fun ⟨b, _⟩ ↦ ⟨Sum.inr b, by simp [delete_ground]⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          rcases x with a | b
          · rw [delete_ground] at hx; exact False.elim (hx.2 (by fin_cases a; rfl))
          · rfl
        right_inv := fun ⟨b, _⟩ ↦ rfl }
    refine ⟨Iso.ofForallIndep f fun I ↦ ?_⟩
    have hdisj : Disjoint ((↑) '' I : Set (Fin 1 ⊕ Fin 2)) {Sum.inl 0} :=
      disjoint_singleton_right.mpr fun ⟨⟨x, hx⟩, _, h⟩ ↦ hx.2 h
    have hinl : Sum.inl ⁻¹' ((↑) '' I : Set (Fin 1 ⊕ Fin 2)) = ∅ := by
      ext a; fin_cases a; simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false]
      rintro ⟨⟨x, hx⟩, _, h⟩
      exact hx.2 h
    have hinr : Sum.inr ⁻¹' ((↑) '' I : Set (Fin 1 ⊕ Fin 2)) =
        ((↑) '' (f '' I) : Set (Fin 2)) := by
      ext b; constructor
      · rintro ⟨⟨x, hx⟩, hxI, h⟩
        rcases x with a | b'
        · fin_cases a; exact False.elim (hx.2 rfl)
        · have hb : b' = b := Sum.inr.inj h
          subst hb
          exact ⟨f ⟨Sum.inr b', hx⟩, ⟨⟨Sum.inr b', hx⟩, hxI, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨x, hx⟩, hxI, rfl⟩, h⟩
        rcases x with a | b'
        · fin_cases a; exact False.elim (hx.2 rfl)
        · have hb : b' = b := h
          subst hb
          exact ⟨⟨Sum.inr b', hx⟩, hxI, rfl⟩
    rw [delete_indep_iff, sum_indep_iff, and_iff_left hdisj, hinl, hinr, unif_indep_iff,
      unif_indep_iff]
    simp
  have hdel : ((unif 0 1).sum (unif 1 2)) ＼ ({Sum.inl (0 : Fin 1)} : Set (Fin 1 ⊕ Fin 2)) ≤m
      (unif 0 1).sum (unif 1 2) := by
    have h1 := contract_delete_isMinor ((unif 0 1).sum (unif 1 2)) ∅ {Sum.inl (0 : Fin 1)}
    rwa [contract_empty] at h1
  exact wheelTwo_hasIsoMinor_u01_u12.trans (hdel.hasIsoMinor.trans h2.hasIsoMinor)

private lemma loopless_coloopless_component_hasIsoMinor_unif_one_two
    {N : Matroid α} [N.Finite] (hN_ll : N.Loopless) (hN_cl : N✶.Loopless)
    {C : Set α} (hC : C ∈ N.connectedComponents) :
    (N ↾ C).HasIsoMinor (unif 1 2) := by
  have hCsep : N.IsSeparator C := isSeparator_of_mem_connectedComponents hC
  have _ : (N ↾ C).Nonempty := ⟨by
    obtain ⟨c₀, hc₀⟩ := nonempty_of_mem_connectedComponents hC
    rw [restrict_ground_eq]; exact ⟨c₀, hc₀⟩⟩
  have _ : (N ↾ C).Loopless := loopless_iff_forall_not_isLoop.mpr fun e he hlp ↦ by
    rw [restrict_ground_eq] at he
    have hlpN : N.IsLoop e := by
      rw [← singleton_not_indep (hCsep.subset_ground he)]
      intro hind
      exact (singleton_not_indep (by rw [restrict_ground_eq]; exact he)).mpr hlp
        (restrict_indep_iff.mpr ⟨hind, singleton_subset_iff.mpr he⟩)
    exact (loopless_iff_forall_not_isLoop.mp hN_ll) e (hCsep.subset_ground he) hlpN
  have _ : (N ↾ C)✶.Loopless := loopless_iff_forall_not_isLoop.mpr fun e he hlp ↦ by
    rw [dual_ground, restrict_ground_eq] at he
    rw [dual_isLoop_iff_isColoop, isColoop_iff_notMem_closure_compl
      (by rw [restrict_ground_eq]; exact he)] at hlp
    have hcolN : N.IsColoop e := by
      rw [isColoop_iff_notMem_closure_compl (hCsep.subset_ground he)]
      intro hccl
      obtain ⟨I, hI⟩ := N.exists_isBasis (N.E \ {e})
      have hcclI : e ∈ N.closure I := (N.closure_subset_closure_of_subset_closure
        (fun z hz ↦ hI.subset_closure hz)) hccl
      have hdepI : ¬ N.Indep (insert e I) := fun hind ↦
        ((hI.indep.insert_indep_iff_of_notMem fun h ↦ (hI.subset h).2 rfl).mp hind).2 hcclI
      have hsep_ins :=
        hCsep.2 (insert_subset (hCsep.subset_ground he) (hI.subset.trans sdiff_subset))
      have hint_eq : insert e I ∩ C = insert e (I ∩ C) := by
        ext z; simp only [mem_inter_iff, mem_insert_iff]
        exact ⟨fun ⟨h, hz⟩ ↦ h.elim Or.inl fun hI' ↦ Or.inr ⟨hI', hz⟩,
          fun h ↦ h.elim (fun hEq ↦ ⟨Or.inl hEq, hEq ▸ he⟩) fun ⟨hI', hz⟩ ↦ ⟨Or.inr hI', hz⟩⟩
      have hsdiff_eq : insert e I \ C = I \ C := by
        ext z; simp only [mem_sdiff, mem_insert_iff]
        exact ⟨fun ⟨h, hz⟩ ↦ ⟨h.resolve_left fun hEq ↦ hz (hEq ▸ he), hz⟩,
          fun ⟨hI', hz⟩ ↦ ⟨Or.inr hI', hz⟩⟩
      rw [hint_eq, hsdiff_eq] at hsep_ins
      have hC_not_ind : ¬ (N ↾ C).Indep (insert e (I ∩ C)) := by
        rw [restrict_indep_iff, and_iff_left (insert_subset he inter_subset_right)]
        intro hCind
        exact hdepI (hsep_ins.mpr ⟨hCind, ((hCsep.2 (hI.subset.trans sdiff_subset)).mp hI.indep).2⟩)
      have hC_ind : (N ↾ C).Indep (I ∩ C) :=
        restrict_indep_iff.mpr ⟨((hCsep.2 (hI.subset.trans sdiff_subset)).mp hI.indep).1,
          inter_subset_right⟩
      have he_not_mem : e ∉ I ∩ C := fun h ↦ (hI.subset h.1).2 rfl
      have he_cl_C : e ∈ (N ↾ C).closure (I ∩ C) := by
        by_contra hnotcl
        exact hC_not_ind ((hC_ind.insert_indep_iff_of_notMem he_not_mem).mpr
          ⟨by rw [restrict_ground_eq]; exact he, hnotcl⟩)
      apply hlp
      refine (N ↾ C).closure_subset_closure ?_ he_cl_C
      rw [restrict_ground_eq]
      rintro z ⟨hzI, hzC⟩
      exact ⟨hzC, (hI.subset hzI).2⟩
    exact (loopless_iff_forall_not_isLoop.mp hN_cl) e
      (by rw [dual_ground]; exact hCsep.subset_ground he) (dual_isLoop_iff_isColoop.mpr hcolN)
  exact hasIsoMinor_unif_one_two_of_loopless_coloopless (N ↾ C)

private lemma contract_nonempty_subset_unique_loop {N : Matroid α} [N.Finite]
    (hN_cl : N✶.Loopless) (hN_disc : ¬ N.Connected) (hN_not_es : ¬ IsElementarySplit N)
    (hN_nearly : ∀ e ∈ N.E, IsElementarySplit (N ／ {e}) ∨ IsElementarySplit (N ＼ {e})) :
    ∃! l ∈ N.E, N.IsLoop l := by
  let Lset := {l ∈ N.E | N.IsLoop l}
  have hL_not0 : Lset ≠ ∅ := by
    intro hL0
    have hN_ll : N.Loopless := loopless_iff_forall_not_isLoop.mpr fun e he hlp ↦ by
      have : e ∈ Lset := ⟨he, hlp⟩; rw [hL0] at this; exact this
    have hcomp_u12 : ∀ C ∈ N.connectedComponents, (N ↾ C).HasIsoMinor (unif 1 2) :=
      fun C hC ↦ loopless_coloopless_component_hasIsoMinor_unif_one_two hN_ll hN_cl hC
    by_cases hall_u : ∀ C ∈ N.connectedComponents, IsUniform (N ↾ C)
    · have hne_E : N.E.Nonempty := by
        by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
        have hU : IsUniform N := isUniform_of_rank_eq_zero (by rw [← rk_ground, hemp, rk_empty])
        exact hN_not_es ((isUniform_def N).mp hU ▸ isElementarySplit_unifOn N.ground_finite N.rank)
      obtain ⟨e₁, he₁⟩ := hne_E
      let C₁ := {f ∈ N.E | N.CircuitRel e₁ f}
      have hC₁ : C₁ ∈ N.connectedComponents := mem_connectedComponents_iff.mpr ⟨e₁, he₁, rfl⟩
      have hC₁sep : N.IsSeparator C₁ := isSeparator_of_mem_connectedComponents hC₁
      have hC₁neE : C₁ ≠ N.E := by
        intro hEq
        have hC₁conn : (N ↾ C₁).Connected := restrict_connected_of_mem_connectedComponents hC₁
        rw [hEq, restrict_ground_eq_self] at hC₁conn
        exact hN_disc hC₁conn
      obtain ⟨e₂, he₂E, he₂C₁⟩ :=
        exists_of_ssubset (ssubset_of_subset_of_ne hC₁sep.subset_ground hC₁neE)
      let C₂ := {f ∈ N.E | N.CircuitRel e₂ f}
      have hC₂ : C₂ ∈ N.connectedComponents := mem_connectedComponents_iff.mpr ⟨e₂, he₂E, rfl⟩
      have hC₂sep : N.IsSeparator C₂ := isSeparator_of_mem_connectedComponents hC₂
      have hC₁₂ : C₁ ≠ C₂ := fun hEq ↦ he₂C₁ (hEq ▸ ⟨he₂E, circuitRel_refl he₂E⟩)
      have hdisj12 : Disjoint C₁ C₂ := connectedComponents_disjoint_of_ne hC₁ hC₂ hC₁₂
      have hC₁₂neE : C₁ ∪ C₂ ≠ N.E := by
        intro hEq
        apply hN_not_es
        have _ : (N ↾ C₁).Finite := ⟨(N.set_finite C₁ hC₁sep.subset_ground).to_subtype⟩
        have _ : (N ↾ (N.E \ C₁)).Finite := ⟨N.ground_finite.sdiff.to_subtype⟩
        have hdiff : N.E \ C₁ = C₂ := by
          rw [← hEq]; exact union_sdiff_cancel_left hdisj12.inter_eq.subset
        exact isElementarySplit_of_isSeparator_isUniform hC₁sep (hall_u C₁ hC₁)
          (hdiff ▸ hall_u C₂ hC₂)
      obtain ⟨e₃, he₃E, he₃C₁₂⟩ := exists_of_ssubset
        (ssubset_of_subset_of_ne (union_subset hC₁sep.subset_ground hC₂sep.subset_ground) hC₁₂neE)
      let C₃ := {f ∈ N.E | N.CircuitRel e₃ f}
      have hC₃ : C₃ ∈ N.connectedComponents := mem_connectedComponents_iff.mpr ⟨e₃, he₃E, rfl⟩
      have hC₃sep : N.IsSeparator C₃ := isSeparator_of_mem_connectedComponents hC₃
      have hC₁₃ : C₁ ≠ C₃ := fun hEq ↦ he₃C₁₂ (Or.inl (hEq ▸ ⟨he₃E, circuitRel_refl he₃E⟩))
      have hC₂₃ : C₂ ≠ C₃ := fun hEq ↦ he₃C₁₂ (Or.inr (hEq ▸ ⟨he₃E, circuitRel_refl he₃E⟩))
      have hdisj13 : Disjoint C₁ C₃ := connectedComponents_disjoint_of_ne hC₁ hC₃ hC₁₃
      have hdisj23 : Disjoint C₂ C₃ := connectedComponents_disjoint_of_ne hC₂ hC₃ hC₂₃
      have hsep12_in : (N ↾ ((C₁ ∪ C₂) ∪ C₃)).IsSeparator (C₁ ∪ C₂) :=
        ⟨by rw [restrict_ground_eq]; exact subset_union_left, fun I hIE ↦ by
          rw [restrict_ground_eq] at hIE
          have hIE' : I ⊆ N.E := hIE.trans (union_subset
            (union_subset hC₁sep.subset_ground hC₂sep.subset_ground) hC₃sep.subset_ground)
          have hsep12 : N.IsSeparator (C₁ ∪ C₂) := hC₁sep.union hC₂sep
          rw [restrict_indep_iff, restrict_indep_iff, restrict_indep_iff,
            and_iff_left hIE, and_iff_left (inter_subset_left.trans hIE),
            and_iff_left (sdiff_subset.trans hIE), hsep12.2 hIE']⟩
      have hiso12 : ((N ↾ C₁).sum (N ↾ C₂)).IsIso (N ↾ (C₁ ∪ C₂)) :=
        restrict_union_sum_isIso_local hC₁sep hC₂sep.subset_ground hdisj12
      have hiso123 : (((N ↾ C₁).sum (N ↾ C₂)).sum (N ↾ C₃)).IsIso (N ↾ ((C₁ ∪ C₂) ∪ C₃)) := by
        have hstep := restrict_union_sum_isIso_local hsep12_in
          (by rw [restrict_ground_eq]; exact subset_union_right)
          (Disjoint.union_left hdisj13 hdisj23)
        rw [restrict_restrict_eq _ subset_union_left,
          restrict_restrict_eq _ subset_union_right,
          restrict_restrict_eq _ Subset.rfl] at hstep
        obtain ⟨ea⟩ := hiso12; obtain ⟨eb⟩ := hstep
        exact ⟨(iso_sum ea (Iso.refl (N ↾ C₃))).trans eb⟩
      have hmin123 : N ↾ ((C₁ ∪ C₂) ∪ C₃) ≤m N := by
        have h1 := contract_delete_isMinor N ∅ (N.E \ ((C₁ ∪ C₂) ∪ C₃))
        rwa [contract_empty, delete_eq_restrict, sdiff_sdiff_cancel_left
          (union_subset (union_subset hC₁sep.subset_ground hC₂sep.subset_ground)
            hC₃sep.subset_ground)] at h1
      have hhas3 : N.HasIsoMinor (((unif 1 2).sum (unif 1 2)).sum (unif 1 2)) :=
        hmin123.hasIsoMinor.trans (hiso123.symm.hasIsoMinor.trans
          (hasIsoMinor_sum (hasIsoMinor_sum (hcomp_u12 C₁ hC₁) (hcomp_u12 C₂ hC₂))
            (hcomp_u12 C₃ hC₃)))
      exact not_nearly_isElementarySplit_three_unif_one_two
        (isNearly_isElementarySplit_of_hasIsoMinor hN_nearly hhas3)
    · push Not at hall_u
      obtain ⟨C₁, hC₁, hn₁⟩ := hall_u
      have hC₁sep : N.IsSeparator C₁ := isSeparator_of_mem_connectedComponents hC₁
      have _ : (N ↾ C₁).Finite := ⟨(N.set_finite C₁ hC₁sep.subset_ground).to_subtype⟩
      have _ : (N ↾ C₁).Connected := restrict_connected_of_mem_connectedComponents hC₁
      have hC₁neE : C₁ ≠ N.E := by
        intro hEq
        have hC₁conn : (N ↾ C₁).Connected := restrict_connected_of_mem_connectedComponents hC₁
        rw [hEq, restrict_ground_eq_self] at hC₁conn
        exact hN_disc hC₁conn
      obtain ⟨e₂, he₂E, he₂C₁⟩ :=
        exists_of_ssubset (ssubset_of_subset_of_ne hC₁sep.subset_ground hC₁neE)
      let C₂ := {f ∈ N.E | N.CircuitRel e₂ f}
      have hC₂ : C₂ ∈ N.connectedComponents := mem_connectedComponents_iff.mpr ⟨e₂, he₂E, rfl⟩
      have hC₂sep : N.IsSeparator C₂ := isSeparator_of_mem_connectedComponents hC₂
      have hC₁₂ : C₁ ≠ C₂ := fun hEq ↦ he₂C₁ (hEq ▸ ⟨he₂E, circuitRel_refl he₂E⟩)
      have hdisj12 : Disjoint C₁ C₂ := connectedComponents_disjoint_of_ne hC₁ hC₂ hC₁₂
      have hiso12 : ((N ↾ C₁).sum (N ↾ C₂)).IsIso (N ↾ (C₁ ∪ C₂)) :=
        restrict_union_sum_isIso_local hC₁sep hC₂sep.subset_ground hdisj12
      have hmin12 : N ↾ (C₁ ∪ C₂) ≤m N := by
        have h1 := contract_delete_isMinor N ∅ (N.E \ (C₁ ∪ C₂))
        rwa [contract_empty, delete_eq_restrict, sdiff_sdiff_cancel_left
          (union_subset hC₁sep.subset_ground hC₂sep.subset_ground)] at h1
      have hhas_wu : N.HasIsoMinor (wheelTwo.sum (unif 1 2)) :=
        hmin12.hasIsoMinor.trans (hiso12.symm.hasIsoMinor.trans
          (hasIsoMinor_sum (connected_hasIsoMinor_wheelTwo_of_not_isUniform hn₁)
            (hcomp_u12 C₂ hC₂)))
      exact not_nearly_isElementarySplit_wheelTwo_sum_unif_one_two
        (isNearly_isElementarySplit_of_hasIsoMinor hN_nearly hhas_wu)
  have hL_le1 : Lset.ncard ≤ 1 := by
    by_contra hgt1
    obtain ⟨l₀, hl₀, l₁, hl₁, hl₀₁⟩ := exists_two_of_one_lt_ncard
      (N.set_finite Lset fun x hx ↦ hx.1) (by omega)
    have hloop_sep : ∀ S : Set α, S ⊆ Lset → N.IsSeparator S := fun S hS ↦
      ⟨fun x hx ↦ (hS hx).1, fun I hIE ↦ by
        refine ⟨fun hI ↦ ⟨hI.subset inter_subset_left, hI.subset sdiff_subset⟩, fun ⟨hI1, hI2⟩ ↦ ?_⟩
        have hI1_0 : I ∩ S = ∅ := by
          ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
          rintro ⟨hxI, hxS⟩
          exact (singleton_not_indep (hS hxS).1).mpr (hS hxS).2
            (hI1.subset (singleton_subset_iff.mpr ⟨hxI, hxS⟩))
        have hIsdiff : I \ S = I := sdiff_eq_left.mpr (disjoint_iff_inter_eq_empty.mpr hI1_0)
        rwa [hIsdiff] at hI2⟩
    have hpair_sub : ({l₀, l₁} : Set α) ⊆ Lset := insert_subset hl₀ (singleton_subset_iff.mpr hl₁)
    have hpair_sep : N.IsSeparator {l₀, l₁} := hloop_sep _ hpair_sub
    have hLset_sep : N.IsSeparator Lset := hloop_sep Lset Subset.rfl
    have hpair_iso : (N ↾ ({l₀, l₁} : Set α)).IsIso (unif 0 2) := by
      classical
      let f : (N ↾ ({l₀, l₁} : Set α)).E ≃ (unif 0 2).E :=
        { toFun := fun ⟨x, _⟩ ↦
            if x = l₀ then ⟨0, mem_univ _⟩ else ⟨1, mem_univ _⟩
          invFun := fun i ↦ if i.1 = 0 then ⟨l₀, by simp⟩ else ⟨l₁, by simp⟩
          left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
            simp only [restrict_ground_eq, mem_insert_iff, mem_singleton_iff] at hx
            rcases hx with rfl | rfl
            · simp
            · simp [hl₀₁.symm])
          right_inv := fun ⟨i, _⟩ ↦ Subtype.ext (by fin_cases i <;> simp [hl₀₁.symm]) }
      refine ⟨Iso.ofForallIndep f fun I ↦ ?_⟩
      have hIsub : Subtype.val '' I ⊆ ({l₀, l₁} : Set α) := by
        rintro _ ⟨x, _, rfl⟩; simpa [restrict_ground_eq] using x.2
      rw [restrict_indep_iff, unif_indep_iff, and_iff_left hIsub]
      constructor
      · intro hI
        have hI0 : I = ∅ := by
          ext x; simp only [mem_empty_iff_false, iff_false]; intro hxI
          have hx_mem : x.1 ∈ ({l₀, l₁} : Set α) := by simpa [restrict_ground_eq] using x.2
          have hlp : N.IsLoop x.1 := (hpair_sub hx_mem).2
          exact (singleton_not_indep (hpair_sub hx_mem).1).mpr hlp
            (hI.subset (singleton_subset_iff.mpr ⟨x, hxI, rfl⟩))
        rw [hI0, image_empty, image_empty, encard_empty]
        exact le_rfl
      · intro hcard0
        have hI0 : I = ∅ := by
          rw [Nat.cast_zero, nonpos_iff_eq_zero, encard_eq_zero] at hcard0
          exact image_eq_empty.mp (image_eq_empty.mp hcard0)
        rw [hI0, image_empty]
        exact N.empty_indep
    let R := N.E \ Lset
    have hR_ll : (N ↾ R).Loopless := loopless_iff_forall_not_isLoop.mpr fun e he hlp ↦ by
      rw [restrict_ground_eq] at he
      have hlpN : N.IsLoop e := by
        rw [← singleton_dep, dep_iff, singleton_subset_iff, and_iff_left he.1]
        intro hind
        exact (singleton_not_indep (by rw [restrict_ground_eq]; exact he)).mpr hlp
          (restrict_indep_iff.mpr ⟨hind, singleton_subset_iff.mpr he⟩)
      exact he.2 ⟨he.1, hlpN⟩
    have hR_cl : (N ↾ R)✶.Loopless := loopless_iff_forall_not_isLoop.mpr fun e he hlp ↦ by
      rw [dual_ground, restrict_ground_eq] at he
      rw [dual_isLoop_iff_isColoop, isColoop_iff_notMem_closure_compl
        (by rw [restrict_ground_eq]; exact he)] at hlp
      have hcolN : N.IsColoop e := by
        rw [isColoop_iff_notMem_closure_compl he.1]
        intro hccl
        obtain ⟨I, hI⟩ := N.exists_isBasis (N.E \ {e})
        have hcclI : e ∈ N.closure I := (N.closure_subset_closure_of_subset_closure
          (fun z hz ↦ hI.subset_closure hz)) hccl
        have hdepI : ¬ N.Indep (insert e I) := fun hind ↦
          ((hI.indep.insert_indep_iff_of_notMem fun h ↦ (hI.subset h).2 rfl).mp hind).2 hcclI
        have hsep_ins := hLset_sep.2 (insert_subset he.1 (hI.subset.trans sdiff_subset))
        have hint_eq : insert e I ∩ Lset = I ∩ Lset := by
          ext z; simp only [mem_inter_iff, mem_insert_iff]
          exact ⟨fun ⟨h, hz⟩ ↦ ⟨h.resolve_left fun hEq ↦ he.2 (hEq ▸ hz), hz⟩,
            fun ⟨h, hz⟩ ↦ ⟨Or.inr h, hz⟩⟩
        have hsdiff_eq : insert e I \ Lset = insert e (I \ Lset) := by
          ext z; simp only [mem_sdiff, mem_insert_iff]
          exact ⟨fun ⟨h, hz⟩ ↦ h.elim Or.inl fun hI' ↦ Or.inr ⟨hI', hz⟩,
            fun h ↦ h.elim (fun hEq ↦ ⟨Or.inl hEq, hEq ▸ he.2⟩)
              fun ⟨hI', hz⟩ ↦ ⟨Or.inr hI', hz⟩⟩
        rw [hint_eq, hsdiff_eq] at hsep_ins
        have hR_sub : insert e (I \ Lset) ⊆ R :=
          insert_subset he (sdiff_subset_sdiff_left (hI.subset.trans sdiff_subset))
        have hR_not_ind : ¬ (N ↾ R).Indep (insert e (I \ Lset)) := by
          rw [restrict_indep_iff, and_iff_left hR_sub]
          intro hRind
          exact hdepI (hsep_ins.mpr
            ⟨(hLset_sep.2 (hI.subset.trans sdiff_subset)).mp hI.indep |>.1, hRind⟩)
        have hR_ind : (N ↾ R).Indep (I \ Lset) := by
          rw [restrict_indep_iff,
            and_iff_left (sdiff_subset_sdiff_left (hI.subset.trans sdiff_subset))]
          exact ((hLset_sep.2 (hI.subset.trans sdiff_subset)).mp hI.indep).2
        have he_cl_R : e ∈ (N ↾ R).closure (I \ Lset) := by
          by_contra hnotcl
          exact hR_not_ind ((hR_ind.insert_indep_iff_of_notMem fun h ↦
            (hI.subset h.1).2 rfl).mpr ⟨by rw [restrict_ground_eq]; exact he, hnotcl⟩)
        apply hlp
        refine (N ↾ R).closure_subset_closure ?_ he_cl_R
        rw [restrict_ground_eq]
        rintro z ⟨hzI, hzL⟩
        exact ⟨⟨(hI.subset hzI).1, hzL⟩, (hI.subset hzI).2⟩
      exact (loopless_iff_forall_not_isLoop.mp hN_cl) e (by rw [dual_ground]; exact he.1)
        (dual_isLoop_iff_isColoop.mpr hcolN)
    have _ : (N ↾ R).Finite := ⟨N.ground_finite.sdiff.to_subtype⟩
    by_cases hR_nu : ∃ C₁ ∈ (N ↾ R).connectedComponents, ¬ IsUniform ((N ↾ R) ↾ C₁)
    · obtain ⟨C₁, hC₁, hn₁⟩ := hR_nu
      have hC₁sepR : (N ↾ R).IsSeparator C₁ := isSeparator_of_mem_connectedComponents hC₁
      have hC₁R : C₁ ⊆ R := by simpa [restrict_ground_eq] using hC₁sepR.subset_ground
      have hdisj : Disjoint ({l₀, l₁} : Set α) C₁ :=
        (disjoint_sdiff_right (s := Lset) (t := N.E)).mono hpair_sub hC₁R
      have _ : (N ↾ C₁).Finite := ⟨(N.set_finite C₁ (hC₁R.trans sdiff_subset)).to_subtype⟩
      have _ : ((N ↾ R) ↾ C₁).Connected := restrict_connected_of_mem_connectedComponents hC₁
      rw [restrict_restrict_eq _ hC₁R] at ‹((N ↾ R) ↾ C₁).Connected› hn₁
      have hiso_u0w : ((N ↾ ({l₀, l₁} : Set α)).sum (N ↾ C₁)).IsIso (N ↾ ({l₀, l₁} ∪ C₁)) :=
        restrict_union_sum_isIso_local hpair_sep (hC₁R.trans sdiff_subset) hdisj
      have hmin : N ↾ ({l₀, l₁} ∪ C₁) ≤m N := by
        have h1 := contract_delete_isMinor N ∅ (N.E \ ({l₀, l₁} ∪ C₁))
        rwa [contract_empty, delete_eq_restrict, sdiff_sdiff_cancel_left
          (union_subset (hpair_sub.trans fun x hx ↦ hx.1) (hC₁R.trans sdiff_subset))] at h1
      have hhas : N.HasIsoMinor ((unif 0 2).sum wheelTwo) :=
        hmin.hasIsoMinor.trans (hiso_u0w.symm.hasIsoMinor.trans
          (hasIsoMinor_sum hpair_iso.hasIsoMinor
            (connected_hasIsoMinor_wheelTwo_of_not_isUniform hn₁)))
      exact not_nearly_isElementarySplit_unif_zero_two_sum_wheelTwo
        (isNearly_isElementarySplit_of_hasIsoMinor hN_nearly hhas)
    · push Not at hR_nu
      by_cases hR_sub : Subsingleton (N ↾ R).connectedComponents
      · have hR_unif : IsUniform (N ↾ R) := by
          by_cases hR0 : R = ∅
          · exact isUniform_of_rank_eq_zero (by rw [← rk_ground, restrict_ground_eq, hR0]; simp)
          · obtain ⟨r₀, hr₀⟩ := nonempty_iff_ne_empty.mpr hR0
            let C₀ := {f ∈ (N ↾ R).E | (N ↾ R).CircuitRel r₀ f}
            have hC₀ : C₀ ∈ (N ↾ R).connectedComponents :=
              mem_connectedComponents_iff.mpr ⟨r₀, by rwa [restrict_ground_eq], rfl⟩
            have hC₀eq : C₀ = R := by
              dsimp only [C₀]
              ext z; rw [restrict_ground_eq]; refine ⟨fun hz ↦ hz.1, fun hz ↦ ?_⟩
              let Cz := {f ∈ (N ↾ R).E | (N ↾ R).CircuitRel z f}
              have hCz : Cz ∈ (N ↾ R).connectedComponents :=
                mem_connectedComponents_iff.mpr ⟨z, by rwa [restrict_ground_eq], rfl⟩
              have hEq : (⟨Cz, hCz⟩ : (N ↾ R).connectedComponents) = ⟨C₀, hC₀⟩ := hR_sub.elim _ _
              have hmem : z ∈ C₀ := (Subtype.mk.inj hEq) ▸ ⟨by rwa [restrict_ground_eq],
                circuitRel_refl (by rwa [restrict_ground_eq])⟩
              exact hmem
            have hu := hR_nu C₀ hC₀
            rwa [hC₀eq, restrict_restrict_eq _ Subset.rfl] at hu
        have _ : (N ↾ Lset).Finite := ⟨(N.set_finite Lset fun x hx ↦ hx.1).to_subtype⟩
        have hL_unif : IsUniform (N ↾ Lset) := isUniform_of_rank_eq_zero (by
          obtain ⟨B, hB⟩ := (N ↾ Lset).exists_isBase
          have hB_emp : B = ∅ := eq_empty_iff_forall_notMem.mpr fun x hxB ↦ by
            have hxL : x ∈ Lset := (restrict_ground_eq (M := N) (R := Lset)) ▸ hB.subset_ground hxB
            exact (singleton_not_indep hxL.1).mpr hxL.2
              (restrict_indep_iff.mp (hB.indep.subset (singleton_subset_iff.mpr hxB))).1
          rw [← hB.ncard_eq_rank, hB_emp, ncard_empty])
        exact hN_not_es (isElementarySplit_of_isSeparator_isUniform hLset_sep hL_unif hR_unif)
      · obtain ⟨⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩, hne12⟩ :=
          nontrivial_iff.mp (not_subsingleton_iff_nontrivial.mp hR_sub)
        have hC₁₂ : C₁ ≠ C₂ := fun hEq ↦ hne12 (Subtype.ext hEq)
        have hdisj12 : Disjoint C₁ C₂ := connectedComponents_disjoint_of_ne hC₁ hC₂ hC₁₂
        have hC₁R : C₁ ⊆ R := by
          simpa [restrict_ground_eq] using
            (isSeparator_of_mem_connectedComponents hC₁).subset_ground
        have hC₂R : C₂ ⊆ R := by
          simpa [restrict_ground_eq] using
            (isSeparator_of_mem_connectedComponents hC₂).subset_ground
        have hdisj01 : Disjoint ({l₀, l₁} : Set α) C₁ :=
          (disjoint_sdiff_right (s := Lset) (t := N.E)).mono hpair_sub hC₁R
        have hdisj02 : Disjoint ({l₀, l₁} : Set α) C₂ :=
          (disjoint_sdiff_right (s := Lset) (t := N.E)).mono hpair_sub hC₂R
        have _ : (N ↾ C₁).Finite := ⟨(N.set_finite C₁ (hC₁R.trans sdiff_subset)).to_subtype⟩
        have _ : (N ↾ C₂).Finite := ⟨(N.set_finite C₂ (hC₂R.trans sdiff_subset)).to_subtype⟩
        have h1_u12 : (N ↾ C₁).HasIsoMinor (unif 1 2) := by
          have h := loopless_coloopless_component_hasIsoMinor_unif_one_two hR_ll hR_cl hC₁
          rwa [restrict_restrict_eq _ hC₁R] at h
        have h2_u12 : (N ↾ C₂).HasIsoMinor (unif 1 2) := by
          have h := loopless_coloopless_component_hasIsoMinor_unif_one_two hR_ll hR_cl hC₂
          rwa [restrict_restrict_eq _ hC₂R] at h
        have hC₁sepN : N.IsSeparator C₁ := ⟨hC₁R.trans sdiff_subset, fun I hIE ↦ by
          have h1 := hLset_sep.2 hIE
          have hsub_R : I \ Lset ⊆ (N ↾ R).E := by
            rw [restrict_ground_eq]; exact sdiff_subset_sdiff_left hIE
          have h2 := (isSeparator_of_mem_connectedComponents hC₁).2 hsub_R
          rw [restrict_indep_iff, restrict_indep_iff, restrict_indep_iff,
            and_iff_left (sdiff_subset_sdiff_left hIE),
            and_iff_left (inter_subset_left.trans (sdiff_subset_sdiff_left hIE)),
            and_iff_left (sdiff_subset.trans (sdiff_subset_sdiff_left hIE))] at h2
          have hint1 : (I \ Lset) ∩ C₁ = I ∩ C₁ := by
            ext z; simp only [mem_inter_iff, mem_sdiff]
            exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, (hC₁R h.2).2⟩, h.2⟩⟩
          have hsdiff1 : (I \ Lset) \ C₁ = (I \ C₁) \ Lset := by
            rw [Set.sdiff_sdiff, Set.sdiff_sdiff, Set.union_comm]
          have hsdiff2 : (I \ C₁) ∩ Lset = I ∩ Lset := by
            ext z; simp only [mem_inter_iff, mem_sdiff]
            exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, fun hz1 ↦ (hC₁R hz1).2 h.2⟩, h.2⟩⟩
          rw [hint1, hsdiff1] at h2
          have h3 := hLset_sep.2 (show I \ C₁ ⊆ N.E from sdiff_subset.trans hIE)
          rw [hsdiff2] at h3
          exact ⟨fun hI ↦ let ⟨hL, hR⟩ := h1.mp hI; let ⟨hC, hLC⟩ := h2.mp hR
              ⟨hC, h3.mpr ⟨hL, hLC⟩⟩,
            fun ⟨hC, hD⟩ ↦ let ⟨hL, hLC⟩ := h3.mp hD; h1.mpr ⟨hL, h2.mpr ⟨hC, hLC⟩⟩⟩⟩
        have hsep01 : (N ↾ (({l₀, l₁} ∪ C₁) ∪ C₂)).IsSeparator ({l₀, l₁} ∪ C₁) :=
          ⟨by rw [restrict_ground_eq]; exact subset_union_left, fun I hIE ↦ by
            rw [restrict_ground_eq] at hIE
            have hIE' : I ⊆ N.E := hIE.trans (union_subset
              (union_subset (hpair_sub.trans fun x hx ↦ hx.1) (hC₁R.trans sdiff_subset))
              (hC₂R.trans sdiff_subset))
            rw [restrict_indep_iff, restrict_indep_iff, restrict_indep_iff,
              and_iff_left hIE, and_iff_left (inter_subset_left.trans hIE),
              and_iff_left (sdiff_subset.trans hIE), (hpair_sep.union hC₁sepN).2 hIE']⟩
        have hiso01 : ((N ↾ ({l₀, l₁} : Set α)).sum (N ↾ C₁)).IsIso (N ↾ ({l₀, l₁} ∪ C₁)) :=
          restrict_union_sum_isIso_local hpair_sep (hC₁R.trans sdiff_subset) hdisj01
        have hiso012 :
            (((N ↾ ({l₀, l₁} : Set α)).sum (N ↾ C₁)).sum (N ↾ C₂)).IsIso
              (N ↾ (({l₀, l₁} ∪ C₁) ∪ C₂)) := by
          have hstep := restrict_union_sum_isIso_local hsep01
            (by rw [restrict_ground_eq]; exact subset_union_right)
            (Disjoint.union_left hdisj02 hdisj12)
          rw [restrict_restrict_eq _ subset_union_left,
            restrict_restrict_eq _ subset_union_right,
            restrict_restrict_eq _ Subset.rfl] at hstep
          obtain ⟨ea⟩ := hiso01; obtain ⟨eb⟩ := hstep
          exact ⟨(iso_sum ea (Iso.refl (N ↾ C₂))).trans eb⟩
        have hmin012 : N ↾ (({l₀, l₁} ∪ C₁) ∪ C₂) ≤m N := by
          have h1 := contract_delete_isMinor N ∅ (N.E \ (({l₀, l₁} ∪ C₁) ∪ C₂))
          rwa [contract_empty, delete_eq_restrict, sdiff_sdiff_cancel_left
            (union_subset (union_subset (hpair_sub.trans fun x hx ↦ hx.1)
              (hC₁R.trans sdiff_subset)) (hC₂R.trans sdiff_subset))] at h1
        have hhas : N.HasIsoMinor (((unif 0 2).sum (unif 1 2)).sum (unif 1 2)) :=
          hmin012.hasIsoMinor.trans (hiso012.symm.hasIsoMinor.trans
            (hasIsoMinor_sum (hasIsoMinor_sum hpair_iso.hasIsoMinor h1_u12) h2_u12))
        exact not_nearly_isElementarySplit_unif_zero_two_sum_two_unif_one_two
          (isNearly_isElementarySplit_of_hasIsoMinor hN_nearly
            (hhas.trans (IsIso.hasIsoMinor ⟨sumAssocIso (unif 0 2) (unif 1 2) (unif 1 2)⟩)))
  have hLcard1 : Lset.ncard = 1 := by
    have hpos := (ncard_pos (N.set_finite Lset fun x hx ↦ hx.1)).mpr
      (nonempty_iff_ne_empty.mpr hL_not0)
    omega
  obtain ⟨l, hLeq⟩ := ncard_eq_one.mp hLcard1
  have hl_mem : l ∈ Lset := hLeq ▸ mem_singleton l
  refine ⟨l, ⟨hl_mem.1, hl_mem.2⟩, fun l' ⟨hl'E, hl'lp⟩ ↦ ?_⟩
  have hl'_mem : l' ∈ Lset := ⟨hl'E, hl'lp⟩
  rw [hLeq, mem_singleton_iff] at hl'_mem
  exact hl'_mem

private lemma contract_ncard_eq_one_of_excludedMinor {M : Matroid α} [M.Finite] [M.Connected]
    (h6 : 6 ≤ M.E.ncard) (_hnot : ¬ IsHyperplaneSplitMatroid M)
    (hprop : ∀ N : Matroid α, N ≤m M → N ≠ M → IsHyperplaneSplitMatroid N)
    {X Y : Set α} (hXE : X ⊆ M.E) (_hYE : Y ⊆ M.E) (_hXY : Disjoint X Y)
    (hIso : ((M ／ X) ＼ Y).IsIso excludedMinorElem) : X.ncard = 1 := by
  have hM_ll : M.Loopless := by
    rw [loopless_iff_forall_not_isLoop]; intro e _ hloop
    rw [hloop.eq_singleton_of_connected, ncard_singleton] at h6; omega
  have hM_cl : M✶.Loopless := by
    rw [loopless_iff_forall_not_isLoop]; intro e _ hcol
    rw [dual_isLoop_iff_isColoop] at hcol
    rw [hcol.eq_singleton_of_connected, ncard_singleton] at h6; omega
  have hnearly_M : ∀ e ∈ M.E, IsElementarySplit (M ／ {e}) ∨ IsElementarySplit (M ＼ {e}) := by
    intro e heE
    have hce : (M ／ {e}).Connected ∨ (M ＼ {e}).Connected :=
      connected_contractElem_or_deleteElem_connected heE
    rcases hce with hc | hd
    · left
      have _ : (M ／ {e}).Finite := ⟨M.ground_finite.sdiff.to_subtype⟩
      have hmin : M ／ {e} ≤m M := by
        have h1 := contract_delete_isMinor M {e} ∅; rwa [delete_empty] at h1
      have hne : M ／ {e} ≠ M := fun hEq ↦ by
        have he' : e ∈ (M ／ {e}).E := hEq.symm ▸ heE
        rw [contract_ground] at he'
        exact he'.2 rfl
      exact (isSplitMatroid_iff_isElementarySplit_of_connected (M ／ {e})).mp
        ((isHyperplaneSplitMatroid_iff_isSplitMatroid_of_connected (M ／ {e})).mp
          (hprop (M ／ {e}) hmin hne))
    · right
      have _ : (M ＼ {e}).Finite := ⟨M.ground_finite.sdiff.to_subtype⟩
      have hmin : M ＼ {e} ≤m M := by
        have h1 := contract_delete_isMinor M ∅ {e}; rwa [contract_empty] at h1
      have hne : M ＼ {e} ≠ M := fun hEq ↦ by
        have he' : e ∈ (M ＼ {e}).E := hEq.symm ▸ heE
        rw [delete_ground] at he'
        exact he'.2 rfl
      exact (isSplitMatroid_iff_isElementarySplit_of_connected (M ＼ {e})).mp
        ((isHyperplaneSplitMatroid_iff_isSplitMatroid_of_connected (M ＼ {e})).mp
          (hprop (M ＼ {e}) hmin hne))
  have hX_unique_loop : ∀ {X' : Set α}, X' ⊆ X → X'.Nonempty →
      ∃! l ∈ (M ／ X').E, (M ／ X').IsLoop l := by
    intro X' hX'X hX'ne
    have _ : (M ／ X').Finite := ⟨M.ground_finite.sdiff.to_subtype⟩
    have hX'E : X' ⊆ M.E := hX'X.trans hXE
    have hN_min : M ／ X' ≤m M := by
      have h1 := contract_delete_isMinor M X' ∅; rwa [delete_empty] at h1
    have hN_ne : M ／ X' ≠ M := fun hEq ↦ by
      obtain ⟨x₀, hx₀⟩ := hX'ne
      have hx' : x₀ ∈ (M ／ X').E := hEq.symm ▸ hX'E hx₀
      rw [contract_ground] at hx'
      exact hx'.2 hx₀
    have hN_split : IsHyperplaneSplitMatroid (M ／ X') := hprop (M ／ X') hN_min hN_ne
    have hN_has : (M ／ X').HasIsoMinor excludedMinorElem := by
      have hEq_cd : ((M ／ X') ／ (X \ X')) ＼ Y = (M ／ X) ＼ Y := by
        have hun : X' ∪ (X \ X') = X := by
          ext z; simp only [mem_union, mem_sdiff]
          exact ⟨fun h ↦ h.elim (fun hz ↦ hX'X hz) And.left,
            fun hz ↦ (em (z ∈ X')).elim Or.inl (fun hn ↦ Or.inr ⟨hz, hn⟩)⟩
        rw [contract_contract, hun]
      exact (hEq_cd ▸ contract_delete_isMinor (M ／ X') (X \ X') Y).hasIsoMinor.trans
        hIso.hasIsoMinor
    have hN_not_es : ¬ IsElementarySplit (M ／ X') := fun hes ↦ by
      have h12 : IsElementarySplit (M ／ X') ↔ ¬ (M ／ X').HasIsoMinor excludedMinorElem :=
        (elementarySplit_four_equiv (M ／ X')).out 1 2
      exact h12.mp hes hN_has
    have hN_disc : ¬ (M ／ X').Connected := fun hconn ↦
      hN_not_es ((isSplitMatroid_iff_isElementarySplit_of_connected (M ／ X')).mp
        ((isHyperplaneSplitMatroid_iff_isSplitMatroid_of_connected (M ／ X')).mp hN_split))
    have hN_nearly : ∀ e ∈ (M ／ X').E,
        IsElementarySplit ((M ／ X') ／ {e}) ∨ IsElementarySplit ((M ／ X') ＼ {e}) :=
      isNearly_isElementarySplit_of_hasIsoMinor hnearly_M hN_min.hasIsoMinor
    have hN_cl : (M ／ X')✶.Loopless := by
      rw [dual_contract, loopless_iff_forall_not_isLoop]
      intro e _ hlp; rw [delete_isLoop_iff] at hlp
      exact (loopless_iff_forall_not_isLoop.mp hM_cl) e hlp.1.mem_ground hlp.1
    exact contract_nonempty_subset_unique_loop hN_cl hN_disc hN_not_es hN_nearly
  have hXne : X.Nonempty := by
    by_contra hX0
    rw [not_nonempty_iff_eq_empty] at hX0
    rw [hX0, contract_empty] at hIso
    obtain ⟨φ⟩ := hIso
    have hlp_del := iso_isLoop_of φ (by rw [excludedMinorElem_ground]; exact mem_univ _)
      excludedMinorElem_isLoop_inl_inl
    rw [delete_isLoop_iff] at hlp_del
    exact (loopless_iff_forall_not_isLoop.mp hM_ll) _ hlp_del.1.mem_ground hlp_del.1
  have hXfin : X.Finite := M.ground_finite.subset hXE
  have hXle1 : X.ncard ≤ 1 := by
    by_contra hgt1
    obtain ⟨x₁, hx₁X, x₂, hx₂X, hx₁₂⟩ := exists_two_of_one_lt_ncard hXfin (by omega)
    obtain ⟨l₁, ⟨hl₁E, hl₁lp⟩, hl₁_uniq⟩ :=
      hX_unique_loop (singleton_subset_iff.mpr hx₁X) ⟨x₁, rfl⟩
    obtain ⟨l₂, ⟨hl₂E, hl₂lp⟩, hl₂_uniq⟩ :=
      hX_unique_loop (singleton_subset_iff.mpr hx₂X) ⟨x₂, rfl⟩
    obtain ⟨l₁₂, ⟨_, hl₁₂lp⟩, hl₁₂_uniq⟩ :=
      hX_unique_loop (pair_subset hx₁X hx₂X) ⟨x₁, Or.inl rfl⟩
    have hl₁E' : l₁ ∈ M.E := by rw [contract_ground] at hl₁E; exact hl₁E.1
    have hl₂E' : l₂ ∈ M.E := by rw [contract_ground] at hl₂E; exact hl₂E.1
    rw [contract_isLoop_iff_mem_closure] at hl₁lp hl₂lp hl₁₂lp
    have hl₁₂E' : l₁₂ ∈ M.E := M.closure_subset_ground _ hl₁₂lp.1
    have hl₁_nl : M.IsNonloop l₁ := (loopless_iff_forall_isNonloop.mp hM_ll) l₁ hl₁E'
    have hl₁_ne_x₂ : l₁ ≠ x₂ := by
      intro hEq
      have hcl_sub : M.closure {x₁, x₂} ⊆ M.closure {x₁} := by
        refine M.closure_subset_closure_of_subset_closure ?_
        rintro z (hz | hz)
        · rw [hz]; exact M.subset_closure {x₁} (singleton_subset_iff.mpr (hXE hx₁X)) rfl
        · rw [hz]; exact hEq ▸ hl₁lp.1
      have hl₁₂_1 : (M ／ {x₁}).IsLoop l₁₂ := by
        rw [contract_isLoop_iff_mem_closure]
        exact ⟨hcl_sub hl₁₂lp.1, fun h ↦ hl₁₂lp.2 (Or.inl h)⟩
      have hl₁₂_eq := hl₁_uniq l₁₂ ⟨⟨hl₁₂E', fun h ↦ hl₁₂lp.2 (Or.inl h)⟩, hl₁₂_1⟩
      exact hl₁₂lp.2 (hl₁₂_eq ▸ hEq ▸ Or.inr rfl)
    have hl₂_ne_x₁ : l₂ ≠ x₁ := by
      intro hEq
      have hcl_sub : M.closure {x₁, x₂} ⊆ M.closure {x₂} := by
        refine M.closure_subset_closure_of_subset_closure ?_
        rintro z (hz | hz)
        · rw [hz]; exact hEq ▸ hl₂lp.1
        · rw [hz]; exact M.subset_closure {x₂} (singleton_subset_iff.mpr (hXE hx₂X)) rfl
      have hl₁₂_2 : (M ／ {x₂}).IsLoop l₁₂ := by
        rw [contract_isLoop_iff_mem_closure]
        exact ⟨hcl_sub hl₁₂lp.1, fun h ↦ hl₁₂lp.2 (Or.inr h)⟩
      have hl₁₂_eq := hl₂_uniq l₁₂ ⟨⟨hl₁₂E', fun h ↦ hl₁₂lp.2 (Or.inr h)⟩, hl₁₂_2⟩
      exact hl₁₂lp.2 (hl₁₂_eq ▸ hEq ▸ Or.inl rfl)
    have hl₁_ne_l₂ : l₁ ≠ l₂ := by
      intro hEq
      have hcl_eq₁ : M.closure {l₁} = M.closure {x₁} := hl₁_nl.closure_eq_of_mem_closure hl₁lp.1
      have hcl_eq₂ : M.closure {l₁} = M.closure {x₂} :=
        hl₁_nl.closure_eq_of_mem_closure (hEq ▸ hl₂lp.1)
      have hx₂_cl₁ : x₂ ∈ M.closure {x₁} := by
        rw [← hcl_eq₁, hcl_eq₂]
        exact M.subset_closure {x₂} (singleton_subset_iff.mpr (hXE hx₂X)) rfl
      have hx₂_lp₁ : (M ／ {x₁}).IsLoop x₂ :=
        contract_isLoop_iff_mem_closure.mpr ⟨hx₂_cl₁, fun h ↦ hx₁₂ h.symm⟩
      have hx₂_eq := hl₁_uniq x₂ ⟨⟨hXE hx₂X, fun h ↦ hx₁₂ h.symm⟩, hx₂_lp₁⟩
      exact hl₁_ne_x₂ hx₂_eq.symm
    have hcl_sub1 : M.closure {x₁} ⊆ M.closure {x₁, x₂} :=
      M.closure_subset_closure (singleton_subset_iff.mpr (Or.inl rfl))
    have hcl_sub2 : M.closure {x₂} ⊆ M.closure {x₁, x₂} :=
      M.closure_subset_closure (singleton_subset_iff.mpr (Or.inr rfl))
    have hl₁_mem12 : l₁ ∈ (M ／ {x₁, x₂}).E ∧ (M ／ {x₁, x₂}).IsLoop l₁ := by
      have hnot : l₁ ∉ ({x₁, x₂} : Set α) := by
        rintro (h | h)
        · exact hl₁lp.2 h
        · exact hl₁_ne_x₂ h
      exact ⟨⟨hl₁E', hnot⟩, contract_isLoop_iff_mem_closure.mpr ⟨hcl_sub1 hl₁lp.1, hnot⟩⟩
    have hl₂_mem12 : l₂ ∈ (M ／ {x₁, x₂}).E ∧ (M ／ {x₁, x₂}).IsLoop l₂ := by
      have hnot : l₂ ∉ ({x₁, x₂} : Set α) := by
        rintro (h | h)
        · exact hl₂_ne_x₁ h
        · exact hl₂lp.2 h
      exact ⟨⟨hl₂E', hnot⟩, contract_isLoop_iff_mem_closure.mpr ⟨hcl_sub2 hl₂lp.1, hnot⟩⟩
    exact hl₁_ne_l₂ ((hl₁₂_uniq l₁ hl₁_mem12).trans (hl₁₂_uniq l₂ hl₂_mem12).symm)
  have hpos : 1 ≤ X.ncard := (ncard_pos hXfin).mpr hXne
  omega

private lemma fin6_fun_inj {β : Type*} {x₀ x₁ x₂ x₃ x₄ x₅ : β}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h03 : x₀ ≠ x₃) (h04 : x₀ ≠ x₄) (h05 : x₀ ≠ x₅)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄) (h15 : x₁ ≠ x₅)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h25 : x₂ ≠ x₅)
    (h34 : x₃ ≠ x₄) (h35 : x₃ ≠ x₅) (h45 : x₄ ≠ x₅) :
    Function.Injective (fun i : Fin 6 ↦ match i with
      | 0 => x₀ | 1 => x₁ | 2 => x₂ | 3 => x₃ | 4 => x₄ | 5 => x₅) := by
  intro i j hEq
  fin_cases i <;> fin_cases j <;> dsimp only at hEq <;> first
    | rfl
    | exact absurd hEq h01 | exact absurd hEq h02 | exact absurd hEq h03
    | exact absurd hEq h04 | exact absurd hEq h05 | exact absurd hEq h12
    | exact absurd hEq h13 | exact absurd hEq h14 | exact absurd hEq h15
    | exact absurd hEq h23 | exact absurd hEq h24 | exact absurd hEq h25
    | exact absurd hEq h34 | exact absurd hEq h35 | exact absurd hEq h45
    | exact absurd hEq.symm h01 | exact absurd hEq.symm h02 | exact absurd hEq.symm h03
    | exact absurd hEq.symm h04 | exact absurd hEq.symm h05 | exact absurd hEq.symm h12
    | exact absurd hEq.symm h13 | exact absurd hEq.symm h14 | exact absurd hEq.symm h15
    | exact absurd hEq.symm h23 | exact absurd hEq.symm h24 | exact absurd hEq.symm h25
    | exact absurd hEq.symm h34 | exact absurd hEq.symm h35 | exact absurd hEq.symm h45

private lemma iso_S2_S3_S4_of_indep_cd {M : Matroid α} [M.Finite]
    (g : Fin 6 ≃ M.E) {a b c d e f : α}
    (hg0 : (g 0).1 = a) (hg1 : (g 1).1 = b) (hg2 : (g 2).1 = c)
    (hg3 : (g 3).1 = d) (hg4 : (g 4).1 = e) (hg5 : (g 5).1 = f)
    (hrank3 : M.rank = 3) (hnl : ∀ x ∈ M.E, M.IsNonloop x)
    (h1_sing : ∀ i : Fin 6, M.Indep {(g i).1})
    (h01 : ¬ M.Indep {a, b}) (h02 : M.Indep {a, c}) (h03 : M.Indep {a, d})
    (h12 : M.Indep {b, c}) (h13 : M.Indep {b, d}) (h23 : M.Indep {c, d})
    (h45 : M.Indep {e, f}) (hrk0123 : M.rk {a, b, c, d} = 2)
    (h4cl : e ∉ M.closure {a, b, c, d}) (h5cl : f ∉ M.closure {a, b, c, d})
    (hca : c ≠ a) (hda : d ≠ a) (hcd : c ≠ d)
    {F : Set α} (hrk_FG_le1 : M.rk (F ∩ ({a, b, c, d} : Set α)) ≤ 1)
    (htri_iff : ∀ x ∈ ({a, b, c, d} : Set α), M.Indep {x, e, f} ↔ x ∉ F)
    (ha_iff_b : a ∈ F ↔ b ∈ F) :
    M.IsIso splitExclMinorS1 ∨ M.IsIso splitExclMinorS2 ∨
      M.IsIso splitExclMinorS3 ∨ M.IsIso splitExclMinorS4 := by
  have h_at_most_one : ∀ {x y : α},
      x ∈ ({a, b, c, d} : Set α) → y ∈ ({a, b, c, d} : Set α) →
      x ≠ y → M.Indep {x, y} → x ∈ F → y ∉ F := by
    intro x y hxG hyG hxy hind hxF hyF
    have hsub : ({x, y} : Set α) ⊆ F ∩ {a, b, c, d} := by
      rintro z (hz | hz)
      · rw [hz]; exact ⟨hxF, hxG⟩
      · rw [hz]; exact ⟨hyF, hyG⟩
    have hle := M.rk_mono hsub
    rw [hind.rk_eq_ncard, ncard_pair hxy] at hle
    omega
  by_cases haF : a ∈ F
  · have hbF : b ∈ F := ha_iff_b.mp haF
    have hcF : c ∉ F :=
      h_at_most_one (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) hca.symm h02 haF
    have hdF : d ∉ F :=
      h_at_most_one (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) hda.symm h03 haF
    exact Or.inr (Or.inl (iso_splitExclMinorS2_of_frame g hrank3 h1_sing
      (by rw [hg0, hg1]; exact h01) (by rw [hg0, hg2]; exact h02)
      (by rw [hg0, hg3]; exact h03) (by rw [hg1, hg2]; exact h12)
      (by rw [hg1, hg3]; exact h13) (by rw [hg2, hg3]; exact h23)
      (by rw [hg4, hg5]; exact h45) (by rw [hg0, hg1, hg2, hg3]; exact hrk0123)
      (by rw [hg0, hg1, hg2, hg3, hg4]; exact h4cl)
      (by rw [hg0, hg1, hg2, hg3, hg5]; exact h5cl)
      (by rw [hg0, hg4, hg5, htri_iff a (Or.inl rfl)]; exact not_not.mpr haF)
      (by rw [hg1, hg4, hg5, htri_iff b (Or.inr (Or.inl rfl))]; exact not_not.mpr hbF)
      (by rw [hg2, hg4, hg5]; exact (htri_iff c (Or.inr (Or.inr (Or.inl rfl)))).mpr hcF)
      (by rw [hg3, hg4, hg5]; exact (htri_iff d (Or.inr (Or.inr (Or.inr rfl)))).mpr hdF)))
  · by_cases hcF : c ∈ F
    · have hbF : b ∉ F := fun h ↦ haF (ha_iff_b.mpr h)
      have hdF : d ∉ F := h_at_most_one (Or.inr (Or.inr (Or.inl rfl)))
        (Or.inr (Or.inr (Or.inr rfl))) hcd h23 hcF
      exact Or.inr (Or.inr (Or.inl (iso_splitExclMinorS3_of_frame g hrank3 h1_sing
        (by rw [hg0, hg1]; exact h01) (by rw [hg0, hg2]; exact h02)
        (by rw [hg0, hg3]; exact h03) (by rw [hg1, hg2]; exact h12)
        (by rw [hg1, hg3]; exact h13) (by rw [hg2, hg3]; exact h23)
        (by rw [hg4, hg5]; exact h45) (by rw [hg0, hg1, hg2, hg3]; exact hrk0123)
        (by rw [hg0, hg1, hg2, hg3, hg4]; exact h4cl)
        (by rw [hg0, hg1, hg2, hg3, hg5]; exact h5cl)
        (by rw [hg0, hg4, hg5]; exact (htri_iff a (Or.inl rfl)).mpr haF)
        (by rw [hg1, hg4, hg5]; exact (htri_iff b (Or.inr (Or.inl rfl))).mpr hbF)
        (by rw [hg2, hg4, hg5, htri_iff c (Or.inr (Or.inr (Or.inl rfl)))];
              exact not_not.mpr hcF)
        (by rw [hg3, hg4, hg5]; exact (htri_iff d (Or.inr (Or.inr (Or.inr rfl)))).mpr hdF))))
    · by_cases hdF : d ∈ F
      · have hbF : b ∉ F := fun h ↦ haF (ha_iff_b.mpr h)
        let g' : Fin 6 ≃ M.E := (Equiv.swap (2 : Fin 6) 3).trans g
        have hg'0 : (g' 0).1 = a := hg0
        have hg'1 : (g' 1).1 = b := hg1
        have hg'2 : (g' 2).1 = d := hg3
        have hg'3 : (g' 3).1 = c := hg2
        have hg'4 : (g' 4).1 = e := hg4
        have hg'5 : (g' 5).1 = f := hg5
        have hset_swap : ({a, b, d, c} : Set α) = {a, b, c, d} := by
          ext w; simp only [mem_insert_iff, mem_singleton_iff]; tauto
        exact Or.inr (Or.inr (Or.inl (iso_splitExclMinorS3_of_frame g' hrank3
          (fun i ↦ indep_singleton.mpr (hnl (g' i).1 (g' i).2))
          (by rw [hg'0, hg'1]; exact h01) (by rw [hg'0, hg'2]; exact h03)
          (by rw [hg'0, hg'3]; exact h02) (by rw [hg'1, hg'2]; exact h13)
          (by rw [hg'1, hg'3]; exact h12) (by rw [hg'2, hg'3, pair_comm]; exact h23)
          (by rw [hg'4, hg'5]; exact h45) (by rw [hg'0, hg'1, hg'2, hg'3, hset_swap]; exact hrk0123)
          (by rw [hg'0, hg'1, hg'2, hg'3, hg'4, hset_swap]; exact h4cl)
          (by rw [hg'0, hg'1, hg'2, hg'3, hg'5, hset_swap]; exact h5cl)
          (by rw [hg'0, hg'4, hg'5]; exact (htri_iff a (Or.inl rfl)).mpr haF)
          (by rw [hg'1, hg'4, hg'5]; exact (htri_iff b (Or.inr (Or.inl rfl))).mpr hbF)
          (by rw [hg'2, hg'4, hg'5, htri_iff d (Or.inr (Or.inr (Or.inr rfl)))];
                exact not_not.mpr hdF)
          (by rw [hg'3, hg'4, hg'5]
              exact (htri_iff c (Or.inr (Or.inr (Or.inl rfl)))).mpr hcF))))
      · have hbF : b ∉ F := fun h ↦ haF (ha_iff_b.mpr h)
        exact Or.inr (Or.inr (Or.inr (iso_splitExclMinorS4_of_frame g hrank3 h1_sing
          (by rw [hg0, hg1]; exact h01) (by rw [hg0, hg2]; exact h02)
          (by rw [hg0, hg3]; exact h03) (by rw [hg1, hg2]; exact h12)
          (by rw [hg1, hg3]; exact h13) (by rw [hg2, hg3]; exact h23)
          (by rw [hg4, hg5]; exact h45) (by rw [hg0, hg1, hg2, hg3]; exact hrk0123)
          (by rw [hg0, hg1, hg2, hg3, hg4]; exact h4cl)
          (by rw [hg0, hg1, hg2, hg3, hg5]; exact h5cl)
          (by rw [hg0, hg4, hg5]; exact (htri_iff a (Or.inl rfl)).mpr haF)
          (by rw [hg1, hg4, hg5]; exact (htri_iff b (Or.inr (Or.inl rfl))).mpr hbF)
          (by rw [hg2, hg4, hg5]; exact (htri_iff c (Or.inr (Or.inr (Or.inl rfl)))).mpr hcF)
          (by rw [hg3, hg4, hg5]; exact (htri_iff d (Or.inr (Or.inr (Or.inr rfl)))).mpr hdF))))

private lemma iso_S1_of_not_indep_cd {M : Matroid α} [M.Finite] [M.Connected]
    (g : Fin 6 ≃ M.E) {a b c d e f : α}
    (hg0 : (g 0).1 = a) (hg1 : (g 1).1 = b) (hg2 : (g 2).1 = c)
    (hg3 : (g 3).1 = d) (hg4 : (g 4).1 = e) (hg5 : (g 5).1 = f)
    (haE : a ∈ M.E) (hbE : b ∈ M.E) (hcE : c ∈ M.E)
    (hdE : d ∈ M.E) (heE : e ∈ M.E) (hfE : f ∈ M.E)
    (hae : a ≠ e) (hbe : b ≠ e) (hce : c ≠ e) (hde : d ≠ e)
    (hfa : f ≠ a) (hbf : b ≠ f) (hcf : c ≠ f) (hdf : d ≠ f)
    (hbc : b ≠ c) (hbd : b ≠ d) (hca : c ≠ a) (hda : d ≠ a) (hcd : c ≠ d)
    (hE_eq : M.E = {a, b, c, d, e, f})
    (hrank3 : M.rank = 3) (hnl : ∀ x ∈ M.E, M.IsNonloop x)
    (h1_sing : ∀ i : Fin 6, M.Indep {(g i).1})
    (hcl_ab : M.closure {a} = M.closure {b})
    (h01 : ¬ M.Indep {a, b}) (h02 : M.Indep {a, c}) (h03 : M.Indep {a, d})
    (h12 : M.Indep {b, c}) (h13 : M.Indep {b, d}) (h23 : ¬ M.Indep {c, d})
    (h45 : M.Indep {e, f}) (hrk0123 : M.rk {a, b, c, d} = 2)
    (h4cl : e ∉ M.closure {a, b, c, d}) (h5cl : f ∉ M.closure {a, b, c, d})
    (hrk_F : M.rk (M.closure {e, f}) = 2)
    (htri_iff : ∀ x ∈ ({a, b, c, d} : Set α), M.Indep {x, e, f} ↔ x ∉ M.closure {e, f})
    (ha_iff_b : a ∈ M.closure {e, f} ↔ b ∈ M.closure {e, f}) :
    M.IsIso splitExclMinorS1 := by
  let F := M.closure {e, f}
  have hcl_cd : M.closure {c} = M.closure {d} := by
    have hd_cl_c : d ∈ M.closure {c} := by
      rw [pair_comm] at h23
      by_contra hnotcl
      exact h23 (((hnl c hcE).indep.insert_indep_iff_of_notMem hcd.symm).mpr ⟨hdE, hnotcl⟩)
    exact ((hnl d hdE).closure_eq_of_mem_closure hd_cl_c).symm
  have hcl_sub_F : ∀ {x y : α}, y ∈ M.E → M.closure {x} = M.closure {y} → x ∈ F → y ∈ F := by
    intro x y hyE hxy hxF
    have h1 : M.closure {x} ⊆ M.closure F :=
      M.closure_subset_closure (singleton_subset_iff.mpr hxF)
    rw [M.closure_closure, hxy] at h1
    exact h1 (M.subset_closure {y} (singleton_subset_iff.mpr hyE) rfl)
  have hc_iff_d : c ∈ F ↔ d ∈ F :=
    ⟨hcl_sub_F hdE hcl_cd, hcl_sub_F hcE hcl_cd.symm⟩
  have hef_sub : ({e, f} : Set α) ⊆ M.E := insert_subset heE (singleton_subset_iff.mpr hfE)
  have haF : a ∉ F := by
    intro ha_in
    have hb_in : b ∈ F := ha_iff_b.mp ha_in
    have hsub : ({a, b, e, f} : Set α) ⊆ F := by
      rintro x (hx | hx | hx | hx) <;> rw [hx]
      · exact ha_in
      · exact hb_in
      · exact M.subset_closure {e, f} hef_sub (Or.inl rfl)
      · exact M.subset_closure {e, f} hef_sub (Or.inr rfl)
    have hcompl : M.E \ {c, d} = {a, b, e, f} := by
      rw [hE_eq]; ext x; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]; constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hne⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact False.elim (hne (Or.inl rfl))
        · exact False.elim (hne (Or.inr rfl))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨Or.inl rfl, fun h ↦ h.elim hca.symm hda.symm⟩
        · exact ⟨Or.inr (Or.inl rfl), fun h ↦ h.elim hbc hbd⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
            fun h ↦ h.elim hce.symm hde.symm⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
            fun h ↦ h.elim hcf.symm hdf.symm⟩
    have hrk_cd : M.rk {c, d} = 1 := by
      have hd_cl_c : d ∈ M.closure {c} := by
        rw [hcl_cd]; exact M.subset_closure {d} (singleton_subset_iff.mpr hdE) rfl
      have h1 := (mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) hdE).mp hd_cl_c
      rw [pair_comm, h1, (hnl c hcE).indep.rk_eq_ncard, ncard_singleton]
    have hrk_compl : M.rk (M.E \ {c, d}) ≤ 2 := by
      rw [hcompl]; exact (M.rk_mono hsub).trans hrk_F.le
    have hsep : M.IsSeparator {c, d} := by
      rw [isSeparator_iff_rk_add_rk_compl_eq_rank]
      refine ⟨insert_subset hcE (singleton_subset_iff.mpr hdE), ?_⟩
      have hle := M.rank_le_rk_add_rk_compl {c, d}
      rw [hrk_cd, hrank3] at hle ⊢
      omega
    rcases ‹M.Connected›.eq_empty_or_eq_ground_of_isSeparator hsep with h0 | hgr
    · have : c ∈ (∅ : Set α) := h0 ▸ Or.inl rfl
      exact this
    · have : a ∈ ({c, d} : Set α) := hgr ▸ haE
      rcases this with h | h
      · exact hca h.symm
      · exact hda h.symm
  have hcF : c ∉ F := by
    intro hc_in
    have hd_in : d ∈ F := hc_iff_d.mp hc_in
    have hsub : ({c, d, e, f} : Set α) ⊆ F := by
      rintro x (hx | hx | hx | hx) <;> rw [hx]
      · exact hc_in
      · exact hd_in
      · exact M.subset_closure {e, f} hef_sub (Or.inl rfl)
      · exact M.subset_closure {e, f} hef_sub (Or.inr rfl)
    have hcompl : M.E \ {a, b} = {c, d, e, f} := by
      rw [hE_eq]; ext x; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]; constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hne⟩
        · exact False.elim (hne (Or.inl rfl))
        · exact False.elim (hne (Or.inr rfl))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), fun h ↦ h.elim hca hbc.symm⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), fun h ↦ h.elim hda hbd.symm⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
            fun h ↦ h.elim hae.symm hbe.symm⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
            fun h ↦ h.elim hfa hbf.symm⟩
    have hrk_ab : M.rk {a, b} = 1 := by
      have hb_cl_a : b ∈ M.closure {a} := by
        rw [hcl_ab]; exact M.subset_closure {b} (singleton_subset_iff.mpr hbE) rfl
      have h1 := (mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) hbE).mp hb_cl_a
      rw [pair_comm, h1, (hnl a haE).indep.rk_eq_ncard, ncard_singleton]
    have hrk_compl : M.rk (M.E \ {a, b}) ≤ 2 := by
      rw [hcompl]; exact (M.rk_mono hsub).trans hrk_F.le
    have hsep : M.IsSeparator {a, b} := by
      rw [isSeparator_iff_rk_add_rk_compl_eq_rank]
      refine ⟨insert_subset haE (singleton_subset_iff.mpr hbE), ?_⟩
      have hle := M.rank_le_rk_add_rk_compl {a, b}
      rw [hrk_ab, hrank3] at hle ⊢
      omega
    rcases ‹M.Connected›.eq_empty_or_eq_ground_of_isSeparator hsep with h0 | hgr
    · have : a ∈ (∅ : Set α) := h0 ▸ Or.inl rfl
      exact this
    · have : c ∈ ({a, b} : Set α) := hgr ▸ hcE
      rcases this with h | h
      · exact hca h
      · exact hbc h.symm
  have hbF : b ∉ F := fun h ↦ haF (ha_iff_b.mpr h)
  have hdF : d ∉ F := fun h ↦ hcF (hc_iff_d.mpr h)
  exact iso_splitExclMinorS1_of_frame g hrank3 h1_sing
    (by rw [hg0, hg1]; exact h01) (by rw [hg0, hg2]; exact h02)
    (by rw [hg0, hg3]; exact h03) (by rw [hg1, hg2]; exact h12)
    (by rw [hg1, hg3]; exact h13) (by rw [hg2, hg3]; exact h23)
    (by rw [hg4, hg5]; exact h45) (by rw [hg0, hg1, hg2, hg3]; exact hrk0123)
    (by rw [hg0, hg1, hg2, hg3, hg4]; exact h4cl)
    (by rw [hg0, hg1, hg2, hg3, hg5]; exact h5cl)
    (by rw [hg0, hg4, hg5]; exact (htri_iff a (Or.inl rfl)).mpr haF)
    (by rw [hg1, hg4, hg5]; exact (htri_iff b (Or.inr (Or.inl rfl))).mpr hbF)
    (by rw [hg2, hg4, hg5]; exact (htri_iff c (Or.inr (Or.inr (Or.inl rfl)))).mpr hcF)
    (by rw [hg3, hg4, hg5]; exact (htri_iff d (Or.inr (Or.inr (Or.inr rfl)))).mpr hdF)

private lemma connected_excludedMinor_forward {M : Matroid α} [M.Finite] [M.Connected]
    (hnot : ¬ IsHyperplaneSplitMatroid M)
    (hprop : ∀ N : Matroid α, N ≤m M → N ≠ M → IsHyperplaneSplitMatroid N) :
    M.IsIso splitExclMinorS1 ∨ M.IsIso splitExclMinorS2 ∨
      M.IsIso splitExclMinorS3 ∨ M.IsIso splitExclMinorS4 := by
  have h6 : 6 ≤ M.E.ncard := by
    by_contra hlt; exact hnot (isHyperplaneSplitMatroid_of_ncard_le_five (by omega))
  have hnot_es : ¬ IsElementarySplit M := fun hes ↦
    hnot ((isHyperplaneSplitMatroid_iff_isSplitMatroid_of_connected M).mpr
      ((isSplitMatroid_iff_isElementarySplit_of_connected M).mpr hes))
  have hhas : M.HasIsoMinor excludedMinorElem := by
    by_contra hno
    exact hnot_es (isElementarySplit_of_not_hasIsoMinor_excludedMinorElem hno)
  obtain ⟨M', hM'M, hIso⟩ := hasIsoMinor_iff.mp hhas
  obtain ⟨X, Y, hXE, hYE, hXY, rfl⟩ := hM'M.exists_eq_contract_delete_disjoint
  have hX1 : X.ncard = 1 :=
    contract_ncard_eq_one_of_excludedMinor h6 hnot hprop hXE hYE hXY hIso
  have hY1 : Y.ncard = 1 := by
    have _ : M✶.Connected := Connected.dual ‹M.Connected›
    have h6_dual : 6 ≤ M✶.E.ncard := by rw [dual_ground]; exact h6
    have hnot_dual : ¬ IsHyperplaneSplitMatroid M✶ :=
      (isHyperplaneSplitMatroid_dual_iff M).not.mpr hnot
    have hprop_dual : ∀ N : Matroid α, N ≤m M✶ → N ≠ M✶ → IsHyperplaneSplitMatroid N := by
      intro N hNM hne
      have _ : N.Finite := ⟨M✶.ground_finite.subset hNM.subset⟩
      have hN_min : N✶ ≤m M := by
        obtain ⟨C, D, _, _, hCD, rfl⟩ := hNM.exists_eq_contract_delete_disjoint
        rw [dual_contract_delete, dual_dual, ← contract_delete_comm _ hCD.symm]
        exact contract_delete_isMinor M D C
      have hN_ne : N✶ ≠ M := fun hEq ↦ hne (by rw [← hEq, dual_dual])
      exact (isHyperplaneSplitMatroid_dual_iff N).mp (hprop N✶ hN_min hN_ne)
    have hIso_dual : ((M✶ ／ Y) ＼ X).IsIso excludedMinorElem := by
      have h1 : ((M ／ X ＼ Y)✶).IsIso excludedMinorElem✶ := by
        obtain ⟨φ⟩ := hIso; exact ⟨φ.dual⟩
      rw [dual_contract_delete, ← contract_delete_comm M✶ hXY.symm] at h1
      exact h1.trans excludedMinorElem_dual_isIso
    exact contract_ncard_eq_one_of_excludedMinor h6_dual hnot_dual hprop_dual
      (by rw [dual_ground]; exact hYE) (by rw [dual_ground]; exact hXE) hXY.symm hIso_dual
  obtain ⟨a, rfl⟩ := ncard_eq_one.mp hX1
  obtain ⟨e, rfl⟩ := ncard_eq_one.mp hY1
  have haE : a ∈ M.E := hXE rfl
  have heE : e ∈ M.E := hYE rfl
  have hae : a ≠ e := disjoint_singleton.mp hXY
  obtain ⟨φ⟩ := hIso
  let p : (Fin 1 ⊕ Fin 2) ⊕ Fin 1 → α := fun y ↦
    (φ.toEquiv.symm ⟨y, by rw [excludedMinorElem_ground]; exact mem_univ _⟩ : α)
  let b := p (Sum.inl (Sum.inl 0))
  let c := p (Sum.inl (Sum.inr 0))
  let d := p (Sum.inl (Sum.inr 1))
  let f := p (Sum.inr 0)
  have hp_mem : ∀ y, p y ∈ (M.E \ {a}) \ {e} := fun y ↦ by
    have h : p y ∈ ((M ／ {a}) ＼ {e}).E :=
      (φ.toEquiv.symm ⟨y, by rw [excludedMinorElem_ground]; exact mem_univ _⟩).2
    rwa [delete_ground, contract_ground] at h
  have hbE : b ∈ M.E := (hp_mem _).1.1
  have hcE : c ∈ M.E := (hp_mem _).1.1
  have hdE : d ∈ M.E := (hp_mem _).1.1
  have hfE : f ∈ M.E := (hp_mem _).1.1
  have hp_inj : Function.Injective p := fun y₁ y₂ hEq ↦
    congr_arg Subtype.val (φ.toEquiv.symm.injective (Subtype.ext hEq))
  have hba : b ≠ a := (hp_mem _).1.2
  have hca : c ≠ a := (hp_mem _).1.2
  have hda : d ≠ a := (hp_mem _).1.2
  have hfa : f ≠ a := (hp_mem _).1.2
  have hbe : b ≠ e := (hp_mem _).2
  have hce : c ≠ e := (hp_mem _).2
  have hde : d ≠ e := (hp_mem _).2
  have hfe : f ≠ e := (hp_mem _).2
  have hbc : b ≠ c := hp_inj.ne (by decide)
  have hbd : b ≠ d := hp_inj.ne (by decide)
  have hbf : b ≠ f := hp_inj.ne (by decide)
  have hcd : c ≠ d := hp_inj.ne (by decide)
  have hcf : c ≠ f := hp_inj.ne (by decide)
  have hdf : d ≠ f := hp_inj.ne (by decide)
  have hcard6 : M.E.ncard = 6 := by
    have hdel_card : ((M ／ {a}) ＼ {e}).E.ncard = 4 := by
      rw [iso_ncard_eq_local φ, excludedMinorElem_ncard_ground]
    rw [delete_ground, contract_ground] at hdel_card
    have he_mem : e ∈ M.E \ {a} := ⟨heE, hae.symm⟩
    have h1 := ncard_sdiff_add_ncard_of_subset (singleton_subset_iff.mpr he_mem)
      M.ground_finite.sdiff
    have h2 := ncard_sdiff_add_ncard_of_subset (singleton_subset_iff.mpr haE) M.ground_finite
    rw [ncard_singleton] at h1 h2
    omega
  have hM_ll : M.Loopless := by
    rw [loopless_iff_forall_not_isLoop]; intro x _ hloop
    rw [hloop.eq_singleton_of_connected, ncard_singleton] at h6; omega
  have hM_cl : M✶.Loopless := by
    rw [loopless_iff_forall_not_isLoop]; intro x _ hcol
    rw [dual_isLoop_iff_isColoop] at hcol
    rw [hcol.eq_singleton_of_connected, ncard_singleton] at h6; omega
  have hnl : ∀ x ∈ M.E, M.IsNonloop x := loopless_iff_forall_isNonloop.mp hM_ll
  have hnl_dual : ∀ x ∈ M.E, M✶.IsNonloop x := fun x hx ↦
    (loopless_iff_forall_isNonloop.mp hM_cl) x (by rw [dual_ground]; exact hx)
  have hnco : ∀ x ∈ M.E, ¬ M.IsColoop x := fun x hx hcol ↦
    (hnl_dual x hx).not_isLoop (dual_isLoop_iff_isColoop.mpr hcol)
  have hrank3 : M.rank = 3 := by
    have hcr := (hnl a haE).contractElem_rank_add_one_eq
    have he_nco : ¬ (M ／ {a}).IsColoop e := fun hcol ↦
      hnco e heE ((contract_isColoop_iff).mp hcol).1
    have hdr := deleteElem_rank_eq_of_not_isColoop he_nco
    rw [φ.rank_eq, excludedMinorElem_rank] at hdr
    omega
  let gFun : Fin 6 → M.E
    | 0 => ⟨a, haE⟩ | 1 => ⟨b, hbE⟩ | 2 => ⟨c, hcE⟩
    | 3 => ⟨d, hdE⟩ | 4 => ⟨e, heE⟩ | 5 => ⟨f, hfE⟩
  have hg_inj : Function.Injective gFun :=
    let mkNe {x y : α} {hx : x ∈ M.E} {hy : y ∈ M.E} (h : x ≠ y) :
        (⟨x, hx⟩ : M.E) ≠ ⟨y, hy⟩ := fun heq ↦ h (congr_arg Subtype.val heq)
    fin6_fun_inj
      (mkNe hba.symm) (mkNe hca.symm) (mkNe hda.symm) (mkNe hae) (mkNe hfa.symm)
      (mkNe hbc) (mkNe hbd) (mkNe hbe) (mkNe hbf)
      (mkNe hcd) (mkNe hce) (mkNe hcf) (mkNe hde) (mkNe hdf) (mkNe hfe.symm)
  let _ : Fintype M.E := M.ground_finite.fintype
  have hcard_fin : Fintype.card M.E = 6 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hcard6]
  have hg_bij : Function.Bijective gFun :=
    (Fintype.bijective_iff_injective_and_card gFun).mpr
      ⟨hg_inj, by rw [Fintype.card_fin, hcard_fin]⟩
  let g : Fin 6 ≃ M.E := Equiv.ofBijective gFun hg_bij
  have hg0 : (g 0).1 = a := rfl
  have hg1 : (g 1).1 = b := rfl
  have hg2 : (g 2).1 = c := rfl
  have hg3 : (g 3).1 = d := rfl
  have hg4 : (g 4).1 = e := rfl
  have hg5 : (g 5).1 = f := rfl
  have hE_eq : M.E = {a, b, c, d, e, f} := by
    ext x; constructor
    · intro hx
      obtain ⟨i, hi⟩ := g.surjective ⟨x, hx⟩
      have hv : (g i).1 = x := congr_arg Subtype.val hi
      fin_cases i <;> dsimp [g, gFun] at hv <;> subst hv <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> assumption
  have h1_sing : ∀ i : Fin 6, M.Indep {(g i).1} := fun i ↦
    indep_singleton.mpr (hnl (g i).1 (g i).2)
  have hlp_b : (M ／ {a}).IsLoop b := by
    have hlp := iso_isLoop_of φ (by rw [excludedMinorElem_ground]; exact mem_univ _)
      excludedMinorElem_isLoop_inl_inl
    exact (delete_isLoop_iff.mp hlp).1
  have hcl_ab : M.closure {a} = M.closure {b} :=
    ((hnl b hbE).closure_eq_of_mem_closure (contract_isLoop_iff_mem_closure.mp hlp_b).1).symm
  have h01 : ¬ M.Indep {a, b} := fun hind ↦ by
    have h1 : (M ／ {a}).Indep {b} := ((hnl a haE).contractElem_indep_iff).mpr
      ⟨hba.symm, by rwa [← union_singleton, union_comm] at hind⟩
    exact (singleton_not_indep (by rw [contract_ground]; exact ⟨hbE, hba⟩)).mpr hlp_b h1
  have hind_c_min : ((M ／ {a}) ＼ {e}).Indep {c} := by
    rw [iso_indep_singleton_iff φ (by rw [excludedMinorElem_ground]; exact mem_univ _)]
    exact excludedMinorElem_indep_inl_inr 0
  have hind_d_min : ((M ／ {a}) ＼ {e}).Indep {d} := by
    rw [iso_indep_singleton_iff φ (by rw [excludedMinorElem_ground]; exact mem_univ _)]
    exact excludedMinorElem_indep_inl_inr 1
  have h02 : M.Indep {a, c} :=
    (((hnl a haE).contractElem_indep_iff).mp (delete_indep_iff.mp hind_c_min).1).2
  have h03 : M.Indep {a, d} :=
    (((hnl a haE).contractElem_indep_iff).mp (delete_indep_iff.mp hind_d_min).1).2
  have h12 : M.Indep {b, c} := by
    have hc_notcl : c ∉ M.closure {a} := by
      rw [pair_comm] at h02
      exact (((hnl a haE).indep.insert_indep_iff_of_notMem hca).mp h02).2
    rw [hcl_ab] at hc_notcl
    rw [pair_comm]
    exact ((hnl b hbE).indep.insert_indep_iff_of_notMem hbc.symm).mpr ⟨hcE, hc_notcl⟩
  have h13 : M.Indep {b, d} := by
    have hd_notcl : d ∉ M.closure {a} := by
      rw [pair_comm] at h03
      exact (((hnl a haE).indep.insert_indep_iff_of_notMem hda).mp h03).2
    rw [hcl_ab] at hd_notcl
    rw [pair_comm]
    exact ((hnl b hbE).indep.insert_indep_iff_of_notMem hbd.symm).mpr ⟨hdE, hd_notcl⟩
  have hcol_del_e : (M ＼ {e}).IsColoop f := by
    have hcol : ((M ／ {a}) ＼ {e}).IsColoop f :=
      iso_isColoop_of φ (by rw [excludedMinorElem_ground]; exact mem_univ _)
        excludedMinorElem_isColoop_inr
    rw [contract_delete_comm M (disjoint_singleton.mpr hae)] at hcol
    exact ((contract_isColoop_iff).mp hcol).1
  have hf_cl_dual : f ∈ M✶.closure {e} := by
    have hlp : (M✶ ／ {e}).IsLoop f := by
      rw [← dual_delete, dual_isLoop_iff_isColoop]; exact hcol_del_e
    exact (contract_isLoop_iff_mem_closure.mp hlp).1
  have he_cl_dual : e ∈ M✶.closure {f} := (hnl_dual f hfE).mem_closure_singleton hf_cl_dual
  have hcol_del_f : (M ＼ {f}).IsColoop e := by
    rw [← dual_isLoop_iff_isColoop, dual_delete, contract_isLoop_iff_mem_closure]
    exact ⟨he_cl_dual, hfe.symm⟩
  have hrk_ef_dual : M✶.rk {e, f} = 1 := by
    have h1 : M✶.rk (insert f {e}) = M✶.rk {e} :=
      (mem_closure_iff_rk_insert_eq (M✶.isRkFinite_set _)
        (by rw [dual_ground]; exact hfE)).mp hf_cl_dual
    rw [pair_comm, h1, (hnl_dual e heE).indep.rk_eq_ncard, ncard_singleton]
  have hE_sdiff_ef : M.E \ {e, f} = {a, b, c, d} := by
    rw [hE_eq]; ext x; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]; constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hne⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact False.elim (hne (Or.inl rfl))
      · exact False.elim (hne (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, fun h ↦ h.elim hae hfa.symm⟩
      · exact ⟨Or.inr (Or.inl rfl), fun h ↦ h.elim hbe hbf⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), fun h ↦ h.elim hce hcf⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), fun h ↦ h.elim hde hdf⟩
  have hrk0123 : M.rk {a, b, c, d} = 2 := by
    have hdual := M.dual_rk_add_rank (insert_subset heE (singleton_subset_iff.mpr hfE))
    rw [hE_sdiff_ef, hrk_ef_dual, hrank3, ncard_pair hfe.symm] at hdual
    omega
  have hE_sdiff_e_f : (M.E \ {e}) \ {f} = {a, b, c, d} := by
    rw [Set.sdiff_sdiff, singleton_union, hE_sdiff_ef]
  have hE_sdiff_f_e : (M.E \ {f}) \ {e} = {a, b, c, d} := by
    rw [Set.sdiff_sdiff, singleton_union, pair_comm f e, hE_sdiff_ef]
  have h5cl : f ∉ M.closure {a, b, c, d} := by
    have h := (delete_isColoop_iff M {e}).mp hcol_del_e
    rw [hE_sdiff_e_f] at h
    exact h.1
  have h4cl : e ∉ M.closure {a, b, c, d} := by
    have h := (delete_isColoop_iff M {f}).mp hcol_del_f
    rw [hE_sdiff_f_e] at h
    exact h.1
  have h45 : M.Indep {e, f} := by
    by_contra hnot45
    have hf_cl_e : f ∈ M.closure {e} := by
      rw [pair_comm] at hnot45; by_contra hnotcl
      exact hnot45 (((hnl e heE).indep.insert_indep_iff_of_notMem hfe).mpr ⟨hfE, hnotcl⟩)
    have hrk45 : M.rk {e, f} = 1 := by
      have h1 := (mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) hfE).mp hf_cl_e
      rw [pair_comm, h1, (hnl e heE).indep.rk_eq_ncard, ncard_singleton]
    have hcompl : M.E \ {a, b, c, d} = {e, f} := by
      rw [← hE_sdiff_ef,
        sdiff_sdiff_cancel_left (insert_subset heE (singleton_subset_iff.mpr hfE))]
    have hsep : M.IsSeparator {a, b, c, d} := by
      rw [isSeparator_iff_rk_add_rk_compl_eq_rank]
      refine ⟨by rw [hE_eq]; intro x hx; rcases hx with rfl | rfl | rfl | rfl <;> simp, ?_⟩
      rw [hcompl, hrk0123, hrk45, hrank3]
    rcases ‹M.Connected›.eq_empty_or_eq_ground_of_isSeparator hsep with h0 | hgr
    · have : a ∈ (∅ : Set α) := h0 ▸ Or.inl rfl; exact this
    · have : e ∈ ({a, b, c, d} : Set α) := hgr ▸ heE
      rcases this with h | h | h | h
      · exact hae h.symm
      · exact hbe h.symm
      · exact hce h.symm
      · exact hde h.symm
  let F : Set α := M.closure {e, f}
  let G : Set α := {a, b, c, d}
  have hrk_F : M.rk F = 2 := by rw [rk_closure_eq, h45.rk_eq_ncard, ncard_pair hfe.symm]
  have hFG_eq : F ∪ G = M.E := by
    refine Subset.antisymm (union_subset (M.closure_subset_ground _)
      (by rw [hE_eq]; rintro x (rfl | rfl | rfl | rfl) <;> simp)) ?_
    have hef_sub : ({e, f} : Set α) ⊆ M.E := insert_subset heE (singleton_subset_iff.mpr hfE)
    rw [hE_eq]
    rintro x (hx | hx | hx | hx | hx | hx) <;> rw [hx]
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · exact Or.inl (M.subset_closure {e, f} hef_sub (Or.inl rfl))
    · exact Or.inl (M.subset_closure {e, f} hef_sub (Or.inr rfl))
  have hrk_FG_le1 : M.rk (F ∩ G) ≤ 1 := by
    have hsub := M.rk_submod F G
    rw [hFG_eq, rk_ground, hrk_F, hrk0123, hrank3] at hsub; omega
  have htri_iff : ∀ x ∈ G, M.Indep {x, e, f} ↔ x ∉ F := fun x hxG ↦ by
    have hxE : x ∈ M.E := by rcases hxG with rfl | rfl | rfl | rfl <;> assumption
    have hx_not : x ∉ ({e, f} : Set α) := by
      rcases hxG with rfl | rfl | rfl | rfl <;>
        simp only [mem_insert_iff, mem_singleton_iff, not_or]
      · exact ⟨hae, hfa.symm⟩
      · exact ⟨hbe, hbf⟩
      · exact ⟨hce, hcf⟩
      · exact ⟨hde, hdf⟩
    exact (h45.insert_indep_iff_of_notMem hx_not).trans (and_iff_right hxE)
  have hcl_sub_F : ∀ {x y : α}, y ∈ M.E → M.closure {x} = M.closure {y} → x ∈ F → y ∈ F := by
    intro x y hyE hxy hxF
    have h1 : M.closure {x} ⊆ M.closure F :=
      M.closure_subset_closure (singleton_subset_iff.mpr hxF)
    rw [M.closure_closure, hxy] at h1
    exact h1 (M.subset_closure {y} (singleton_subset_iff.mpr hyE) rfl)
  have ha_iff_b : a ∈ F ↔ b ∈ F := ⟨hcl_sub_F hbE hcl_ab, hcl_sub_F haE hcl_ab.symm⟩
  by_cases h23 : M.Indep {c, d}
  · exact iso_S2_S3_S4_of_indep_cd g hg0 hg1 hg2 hg3 hg4 hg5 hrank3 hnl h1_sing
      h01 h02 h03 h12 h13 h23 h45 hrk0123 h4cl h5cl hca hda hcd hrk_FG_le1 htri_iff ha_iff_b
  · exact Or.inl (iso_S1_of_not_indep_cd g hg0 hg1 hg2 hg3 hg4 hg5
      haE hbE hcE hdE heE hfE hae hbe hce hde hfa hbf hcf hdf hbc hbd hca hda hcd hE_eq
      hrank3 hnl h1_sing hcl_ab h01 h02 h03 h12 h13 h23 h45 hrk0123 h4cl h5cl hrk_F
      htri_iff ha_iff_b)

/-- **Theorem 12 (, Split-Matroid Excluded-Minor Classification)**:
a finite connected matroid `M` is a minor-minimal non-split matroid if and only if `M` is
isomorphic to one of the four rank-`3` matroids $S_1, S_2, S_3, S_4$ on `6` elements. -/
theorem connected_excludedMinor_isHyperplaneSplitMatroid_iff {M : Matroid α} [M.Finite]
    [M.Connected] :
    (¬ IsHyperplaneSplitMatroid M ∧
        ∀ N : Matroid α, N ≤m M → N ≠ M → IsHyperplaneSplitMatroid N) ↔
      M.IsIso splitExclMinorS1 ∨ M.IsIso splitExclMinorS2 ∨
        M.IsIso splitExclMinorS3 ∨ M.IsIso splitExclMinorS4 := by
  refine ⟨fun ⟨hnot, hprop⟩ ↦ connected_excludedMinor_forward hnot hprop, ?_⟩
  rintro (h1 | h2 | h3 | h4)
  · have _ : splitExclMinorS1.Connected := splitExclMinorS1_connected
    exact excludedMinor_backward_of_six_connected not_isHyperplaneSplitMatroid_splitExclMinorS1
      (by rw [splitExclMinorS1_ground, ncard_univ, Nat.card_fin]) h1
  · have _ : splitExclMinorS2.Connected := splitExclMinorS2_connected
    exact excludedMinor_backward_of_six_connected not_isHyperplaneSplitMatroid_splitExclMinorS2
      (by rw [splitExclMinorS2_ground, ncard_univ, Nat.card_fin]) h2
  · have _ : splitExclMinorS3.Connected := splitExclMinorS3_connected
    exact excludedMinor_backward_of_six_connected not_isHyperplaneSplitMatroid_splitExclMinorS3
      (by rw [splitExclMinorS3_ground, ncard_univ, Nat.card_fin]) h3
  · have _ : splitExclMinorS4.Connected := splitExclMinorS4_connected
    exact excludedMinor_backward_of_six_connected not_isHyperplaneSplitMatroid_splitExclMinorS4
      (by rw [splitExclMinorS4_ground, ncard_univ, Nat.card_fin]) h4

/-- **Theorem 12 (, `IsSplitMatroid` Form)**: a finite connected matroid `M`
is a minor-minimal non-split matroid if and only if `M` is isomorphic to $S_1, S_2, S_3$, or
$S_4$. -/
theorem connected_excludedMinor_isSplitMatroid_iff {M : Matroid α} [M.Finite] [M.Connected] :
    (¬ IsSplitMatroid M ∧
        ∀ N : Matroid α, N ≤m M → N ≠ M → IsSplitMatroid N) ↔
      M.IsIso splitExclMinorS1 ∨ M.IsIso splitExclMinorS2 ∨
        M.IsIso splitExclMinorS3 ∨ M.IsIso splitExclMinorS4 := by
  simp_rw [← isHyperplaneSplitMatroid_iff_isSplitMatroid]
  exact connected_excludedMinor_isHyperplaneSplitMatroid_iff

end ConnectedExcludedMinorsTheorem

end Papers.arxiv_2202_04371
