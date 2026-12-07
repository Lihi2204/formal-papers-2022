module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carmelo A. Finocchiaro, Amartya Goswami,
   Dario Spirito, "Distinguished classes of ideal spaces and their topological properties",
   arXiv:2209.12960, https://arxiv.org/abs/2209.12960, DOI:
   https://doi.org/10.1080/00927872.2022.2141767. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Spectral.Basic

/-!
# Topological Preliminaries on Specialization Orders, Sobriety, and Spectral Spaces

This module formalizes the general topological preliminaries used in the study of ideal spaces
endowed with the coarse lower topology:

- Specialization-order upper bounds for chains in nonempty quasi-compact `T₀` spaces
  (`Papers.arxiv_2209_12960.exists_specializes_upperBound_of_isChain` and
  `Papers.arxiv_2209_12960.exists_specializes_upperBound_of_isChain_of_nonempty`).
- Lower-directed specialization subsets (`Papers.arxiv_2209_12960.IsSpecLowerDirected`) and
  specialization greatest lower bounds (`Papers.arxiv_2209_12960.IsSpecGLB`), irreducibility
  and existence of infima in quasi-sober spaces, and preservation of specialization infima in
  sober subspaces of sober `T₀` and spectral spaces
  (`Papers.arxiv_2209_12960.mem_of_isSpecGLB_of_quasiSober`,
  `Papers.arxiv_2209_12960.spectralSpace_mem_of_isSpecGLB_of_quasiSober`,
  `Papers.arxiv_2209_12960.spectralSpace_exists_isSpecGLB_mem_of_quasiSober`, and the chain
  specialization).
- Sobriety of indexed disjoint unions (`Papers.arxiv_2209_12960.quasiSober_sigma`).

## Main declarations

- `Papers.arxiv_2209_12960.exists_specializes_upperBound_of_isChain`
- `Papers.arxiv_2209_12960.exists_specializes_upperBound_of_isChain_of_nonempty`
- `Papers.arxiv_2209_12960.IsSpecLowerDirected`, `Papers.arxiv_2209_12960.IsSpecGLB`
- `Papers.arxiv_2209_12960.IsSpecLowerDirected.isIrreducible`
- `Papers.arxiv_2209_12960.IsSpecLowerDirected.exists_isSpecGLB`
- `Papers.arxiv_2209_12960.mem_of_isSpecGLB_of_quasiSober`
- `Papers.arxiv_2209_12960.spectralSpace_mem_of_isSpecGLB_of_quasiSober`
- `Papers.arxiv_2209_12960.spectralSpace_exists_isSpecGLB_mem_of_quasiSober`
- `Papers.arxiv_2209_12960.spectralSpace_mem_of_isSpecGLB_of_isChain_of_quasiSober`
- `Papers.arxiv_2209_12960.quasiSober_sigma`

## Source correspondence

- `ideal_spectral_spaces.tex` (`arXiv:2209.12960v2`, Section 2 and
  Section 3):
  - Lemma `\label{upper-bound}`:
    `Papers.arxiv_2209_12960.exists_specializes_upperBound_of_isChain`,
    `Papers.arxiv_2209_12960.exists_specializes_upperBound_of_isChain_of_nonempty`
  - Proposition `\label{inf-sober-1}` and following Remark:
    `Papers.arxiv_2209_12960.IsSpecLowerDirected.exists_isSpecGLB`,
    `Papers.arxiv_2209_12960.spectralSpace_mem_of_isSpecGLB_of_quasiSober`,
    `Papers.arxiv_2209_12960.spectralSpace_exists_isSpecGLB_mem_of_quasiSober`,
    `Papers.arxiv_2209_12960.spectralSpace_mem_of_isSpecGLB_of_isChain_of_quasiSober`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_12960

open Set TopologicalSpace Topology

section ChainUpperBound

variable {X : Type*} [TopologicalSpace X]

private lemma exists_max_of_isChain_finset {C : Set X} (hC : IsChain (· ⤳ ·) C) :
    ∀ f : Finset X, (f : Set X) ⊆ C → f.Nonempty → ∃ m ∈ f, ∀ c ∈ f, c ⤳ m := by
  classical
  intro f
  induction f using Finset.induction with
  | empty => simp
  | @insert a f _ ih =>
    intro hsub _
    have haf : a ∈ C := hsub (Finset.mem_insert_self a f)
    have hfsub : (f : Set X) ⊆ C := fun x hx ↦ hsub (Finset.mem_insert_of_mem hx)
    by_cases hfe : f.Nonempty
    · obtain ⟨m, hm, hm_max⟩ := ih hfsub hfe
      have hmC : m ∈ C := hfsub hm
      by_cases ham : a = m
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun c hc ↦ ?_⟩
        rcases Finset.mem_insert.mp hc with rfl | hcf
        · exact ham ▸ specializes_rfl
        · exact hm_max c hcf
      · rcases hC haf hmC ham with ha_m | hm_a
        · refine ⟨m, Finset.mem_insert_of_mem hm, fun c hc ↦ ?_⟩
          rcases Finset.mem_insert.mp hc with rfl | hcf
          · exact ha_m
          · exact hm_max c hcf
        · refine ⟨a, Finset.mem_insert_self a f, fun c hc ↦ ?_⟩
          rcases Finset.mem_insert.mp hc with rfl | hcf
          · exact specializes_rfl
          · exact (hm_max c hcf).trans hm_a
    · rw [Finset.not_nonempty_iff_eq_empty] at hfe
      subst hfe
      exact ⟨a, Finset.mem_insert_self a ∅, fun c hc ↦ by
        rw [Finset.mem_singleton.mp hc]⟩

/-- In a nonempty quasi-compact topological space, every chain in the specialization preorder has
an upper bound. -/
theorem exists_specializes_upperBound_of_isChain [CompactSpace X] [Nonempty X]
    {C : Set X} (hC : IsChain (· ⤳ ·) C) : ∃ z : X, ∀ c ∈ C, c ⤳ z := by
  let 𝒢 : Set (Set X) := (fun c : X ↦ closure ({c} : Set X)) '' C
  have hclosed : ∀ t ∈ 𝒢, IsClosed t := by
    rintro _ ⟨c, _, rfl⟩
    exact isClosed_closure
  have hfip : ∀ t ⊆ 𝒢, t.Finite → (⋂₀ t).Nonempty := by
    intro t ht htf
    classical
    let f : Finset (Set X) := htf.toFinset
    by_cases hfe : f.Nonempty
    · have hsub : ∀ s ∈ f, ∃ c ∈ C, closure ({c} : Set X) = s := fun s hs ↦
        ht (htf.mem_toFinset.mp hs)
      choose c hcC hc_eq using fun s (hs : s ∈ f) ↦ hsub s hs
      let g : Finset X := f.attach.image fun s ↦ c s.1 s.2
      have hg_sub : (g : Set X) ⊆ C := by
        rintro _ hx
        rw [Finset.mem_coe, Finset.mem_image] at hx
        obtain ⟨s, _, rfl⟩ := hx
        exact hcC s.1 s.2
      have hg_ne : g.Nonempty := by
        obtain ⟨s, hs⟩ := hfe
        exact ⟨c s hs, Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_attach _ _, rfl⟩⟩
      obtain ⟨m, _, hm_max⟩ := exists_max_of_isChain_finset hC g hg_sub hg_ne
      refine ⟨m, fun s hs ↦ ?_⟩
      have hsf : s ∈ f := htf.mem_toFinset.mpr hs
      have hcm : c s hsf ⤳ m :=
        hm_max _ (Finset.mem_image.mpr ⟨⟨s, hsf⟩, Finset.mem_attach _ _, rfl⟩)
      rw [← hc_eq s hsf]
      exact hcm.mem_closure
    · rw [Finset.not_nonempty_iff_eq_empty] at hfe
      have ht_empty : t = ∅ := by
        rw [← htf.coe_toFinset]
        simp [f, hfe]
      subst ht_empty
      simp
  obtain ⟨z, hz⟩ := CompactSpace.nonempty_sInter hclosed hfip
  exact ⟨z, fun c hc ↦ specializes_iff_mem_closure.mpr (hz _ ⟨c, hc, rfl⟩)⟩

/-- In a quasi-compact topological space, every nonempty chain in the specialization preorder has
an upper bound. -/
theorem exists_specializes_upperBound_of_isChain_of_nonempty [CompactSpace X]
    {C : Set X} (hCne : C.Nonempty) (hC : IsChain (· ⤳ ·) C) :
    ∃ z : X, ∀ c ∈ C, c ⤳ z :=
  have : Nonempty X := ⟨hCne.some⟩
  exists_specializes_upperBound_of_isChain hC

end ChainUpperBound

section SpecializationInfima

variable {X : Type*} [TopologicalSpace X]

/-- A subset `Z : Set X` is lower directed in the specialization preorder if it is nonempty and
any two elements of `Z` admit a common specialization predecessor in `Z`. -/
def IsSpecLowerDirected (Z : Set X) : Prop :=
  Z.Nonempty ∧ ∀ a ∈ Z, ∀ b ∈ Z, ∃ c ∈ Z, c ⤳ a ∧ c ⤳ b

/-- Definitional expansion of `IsSpecLowerDirected`. -/
theorem isSpecLowerDirected_def (Z : Set X) :
    IsSpecLowerDirected Z = (Z.Nonempty ∧ ∀ a ∈ Z, ∀ b ∈ Z, ∃ c ∈ Z, c ⤳ a ∧ c ⤳ b) :=
  rfl

/-- Characterization of `IsSpecLowerDirected`. -/
@[simp, grind =]
theorem isSpecLowerDirected_iff {Z : Set X} :
    IsSpecLowerDirected Z ↔ Z.Nonempty ∧ ∀ a ∈ Z, ∀ b ∈ Z, ∃ c ∈ Z, c ⤳ a ∧ c ⤳ b :=
  Iff.rfl

/-- Any nonempty chain in the specialization preorder is lower directed in the specialization
preorder. -/
theorem isSpecLowerDirected_of_isChain {Z : Set X} (hZne : Z.Nonempty)
    (hZ : IsChain (· ⤳ ·) Z) : IsSpecLowerDirected Z := by
  refine ⟨hZne, fun a ha b hb ↦ ?_⟩
  by_cases hab : a = b
  · exact ⟨a, ha, specializes_rfl, hab ▸ specializes_rfl⟩
  · rcases hZ ha hb hab with hab_sp | hba_sp
    · exact ⟨a, ha, specializes_rfl, hab_sp⟩
    · exact ⟨b, hb, hba_sp, specializes_rfl⟩

/-- `z : X` is a greatest lower bound (infimum) of `Z : Set X` in the specialization preorder if
`z ⤳ w` for all `w ∈ Z` and `u ⤳ z` for every lower bound `u` of `Z`. -/
def IsSpecGLB (Z : Set X) (z : X) : Prop :=
  (∀ w ∈ Z, z ⤳ w) ∧ ∀ u : X, (∀ w ∈ Z, u ⤳ w) → u ⤳ z

/-- Definitional expansion of `IsSpecGLB`. -/
theorem isSpecGLB_def (Z : Set X) (z : X) :
    IsSpecGLB Z z = ((∀ w ∈ Z, z ⤳ w) ∧ ∀ u : X, (∀ w ∈ Z, u ⤳ w) → u ⤳ z) :=
  rfl

/-- Characterization of `IsSpecGLB`. -/
@[simp, grind =]
theorem isSpecGLB_iff {Z : Set X} {z : X} :
    IsSpecGLB Z z ↔ (∀ w ∈ Z, z ⤳ w) ∧ ∀ u : X, (∀ w ∈ Z, u ⤳ w) → u ⤳ z :=
  Iff.rfl

/-- Two specialization greatest lower bounds of the same set in a `T₀` space coincide. -/
theorem IsSpecGLB.unique [T0Space X] {Z : Set X} {z₁ z₂ : X}
    (h₁ : IsSpecGLB Z z₁) (h₂ : IsSpecGLB Z z₂) : z₁ = z₂ :=
  ((h₁.2 z₂ h₂.1).antisymm (h₂.2 z₁ h₁.1)).eq.symm

/-- Every nonempty lower-directed subset in the specialization preorder is irreducible. -/
theorem IsSpecLowerDirected.isIrreducible {Z : Set X} (hZ : IsSpecLowerDirected Z) :
    IsIrreducible Z := by
  refine ⟨hZ.1, fun U V hUo hVo ⟨a, haZ, haU⟩ ⟨b, hbZ, hbV⟩ ↦ ?_⟩
  obtain ⟨c, hcZ, hca, hcb⟩ := hZ.2 a haZ b hbZ
  exact ⟨c, hcZ, hca.mem_open hUo haU, hcb.mem_open hVo hbV⟩

/-- In a quasi-sober space, every nonempty lower-directed subset in the specialization preorder
admits an infimum (a generic point of `closure Z`). -/
theorem IsSpecLowerDirected.exists_isSpecGLB [QuasiSober X] {Z : Set X}
    (hZ : IsSpecLowerDirected Z) : ∃ z : X, IsSpecGLB Z z := by
  have hcl_irr : IsIrreducible (closure Z) := hZ.isIrreducible.closure
  obtain ⟨z, hz⟩ := QuasiSober.sober hcl_irr isClosed_closure
  refine ⟨z, fun w hw ↦ ?_, fun u hu ↦ ?_⟩
  · exact specializes_iff_mem_closure.mpr (hz.def ▸ subset_closure hw)
  · have hZsub : Z ⊆ closure ({u} : Set X) := fun w hw ↦ (hu w hw).mem_closure
    have hcl_sub : closure Z ⊆ closure ({u} : Set X) := closure_minimal hZsub isClosed_closure
    exact specializes_iff_mem_closure.mpr (hcl_sub hz.mem)

/-- In a quasi-sober `T₀` space `X`, if `Z ⊆ Y ⊆ X` is lower directed in the specialization order
and `Y` is quasi-sober in the subspace topology, then any specialization infimum of `Z` in `X`
belongs to `Y`. -/
theorem mem_of_isSpecGLB_of_quasiSober [QuasiSober X] [T0Space X] {Y Z : Set X}
    (hZY : Z ⊆ Y) (hZ : IsSpecLowerDirected Z) (hY : QuasiSober Y) {z : X}
    (hz : IsSpecGLB Z z) : z ∈ Y := by
  let : QuasiSober Y := hY
  have hY_emb : IsEmbedding ((↑) : Y → X) := IsEmbedding.subtypeVal
  let Y' : Set Y := ((↑) : Y → X) ⁻¹' (closure ({z} : Set X))
  have hY'_cl : IsClosed Y' := isClosed_closure.preimage continuous_subtype_val
  let Z' : Set Y := ((↑) : Y → X) ⁻¹' Z
  have hZ'_dir : IsSpecLowerDirected Z' := by
    obtain ⟨w₀, hw₀⟩ := hZ.1
    refine ⟨⟨⟨w₀, hZY hw₀⟩, hw₀⟩, fun a ha b hb ↦ ?_⟩
    obtain ⟨c, hcZ, hca, hcb⟩ := hZ.2 a.1 ha b.1 hb
    exact ⟨⟨c, hZY hcZ⟩, hcZ,
      (subtype_specializes_iff ⟨c, hZY hcZ⟩ a).mpr hca,
      (subtype_specializes_iff ⟨c, hZY hcZ⟩ b).mpr hcb⟩
  have hZ'_sub_Y' : Z' ⊆ Y' := fun w hw ↦ (hz.1 w.1 hw).mem_closure
  have hz_clZ : z ∈ closure Z := by
    obtain ⟨z₀, hz₀⟩ := QuasiSober.sober hZ.isIrreducible.closure isClosed_closure
    have hz₀_glb : IsSpecGLB Z z₀ := ⟨
      fun w hw ↦ specializes_iff_mem_closure.mpr (hz₀.def ▸ subset_closure hw),
      fun u hu ↦ specializes_iff_mem_closure.mpr
        (closure_minimal (fun w hw ↦ (hu w hw).mem_closure) isClosed_closure hz₀.mem)⟩
    rw [hz.unique hz₀_glb]
    exact hz₀.mem
  have hY'_sub_cl : Y' ⊆ closure Z' := by
    intro y hy
    have hy_clZ : (y : X) ∈ closure Z :=
      closure_minimal (Set.singleton_subset_iff.mpr hz_clZ) isClosed_closure hy
    have himg : ((↑) : Y → X) '' Z' = Z := by
      ext x
      simp only [mem_image, Subtype.exists, mem_preimage, exists_and_right, exists_eq_right, Z']
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hZY hx, hx⟩⟩
    rw [hY_emb.isInducing.closure_eq_preimage_closure_image, mem_preimage, himg]
    exact hy_clZ
  have hY'_irr : IsIrreducible Y' := by
    refine ⟨⟨⟨hZ.1.some, hZY hZ.1.some_mem⟩, hZ'_sub_Y' hZ.1.some_mem⟩, ?_⟩
    intro U V hUo hVo ⟨a, haY', haU⟩ ⟨b, hbY', hbV⟩
    obtain ⟨a', ha'U, ha'Z'⟩ := mem_closure_iff.mp (hY'_sub_cl haY') U hUo haU
    obtain ⟨b', hb'V, hb'Z'⟩ := mem_closure_iff.mp (hY'_sub_cl hbY') V hVo hbV
    obtain ⟨c, hcZ', hcUV⟩ :=
      hZ'_dir.isIrreducible.isPreirreducible U V hUo hVo ⟨a', ha'Z', ha'U⟩ ⟨b', hb'Z', hb'V⟩
    exact ⟨c, hZ'_sub_Y' hcZ', hcUV⟩
  obtain ⟨z', hz'⟩ := QuasiSober.sober hY'_irr hY'_cl
  have hz'_mem : (z' : X) ∈ closure ({z} : Set X) := hz'.mem
  have hz_sp_z' : z ⤳ (z' : X) := specializes_iff_mem_closure.mpr hz'_mem
  have hz'_lb : ∀ w ∈ Z, (z' : X) ⤳ w := by
    intro w hw
    have hw_Y' : (⟨w, hZY hw⟩ : Y) ∈ Y' := hZ'_sub_Y' hw
    have hw_cl : (⟨w, hZY hw⟩ : Y) ∈ closure ({z'} : Set Y) := hz'.def ▸ hw_Y'
    exact (subtype_specializes_iff z' ⟨w, hZY hw⟩).mp (specializes_iff_mem_closure.mpr hw_cl)
  have hz'_sp_z : (z' : X) ⤳ z := hz.2 (z' : X) hz'_lb
  have hz_eq : z = (z' : X) := (hz_sp_z'.antisymm hz'_sp_z).eq
  exact hz_eq ▸ z'.2

end SpecializationInfima

section SigmaSobriety

/-- An indexed disjoint union (sigma type) of quasi-sober spaces is quasi-sober. -/
theorem quasiSober_sigma {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, QuasiSober (X i)] : QuasiSober (Σ i, X i) := by
  refine ⟨fun {S} hSirr hScl ↦ ?_⟩
  obtain ⟨⟨i₀, x₀⟩, hx₀S⟩ := hSirr.nonempty
  have hS_sub : S ⊆ Set.range (Sigma.mk i₀) := by
    by_contra hnot
    rw [Set.not_subset] at hnot
    obtain ⟨⟨j, y⟩, hjyS, hj_ne⟩ := hnot
    have hU₁ : IsOpen (Set.range (Sigma.mk i₀ : X i₀ → Σ i, X i)) := isOpen_range_sigmaMk
    have hU₂ : IsOpen (Set.range (Sigma.mk i₀ : X i₀ → Σ i, X i))ᶜ := by
      rw [isOpen_sigma_iff]
      intro i
      by_cases hi : i = i₀
      · subst hi
        convert isOpen_empty (X := X i) using 1
        ext x
        simp
      · convert isOpen_univ (X := X i) using 1
        ext x
        simp only [mem_preimage, mem_compl_iff, mem_range, mem_univ, iff_true, not_exists]
        intro w hw
        exact hi (Sigma.mk.inj_iff.mp hw).1.symm
    obtain ⟨⟨k, w⟩, _, hw1, hw2⟩ :=
      hSirr.isPreirreducible _ _ hU₁ hU₂ ⟨⟨i₀, x₀⟩, hx₀S, x₀, rfl⟩ ⟨⟨j, y⟩, hjyS, hj_ne⟩
    exact hw2 hw1
  let S₀ : Set (X i₀) := Sigma.mk i₀ ⁻¹' S
  have hS₀_cl : IsClosed S₀ := hScl.preimage continuous_sigmaMk
  have hS₀_irr : IsIrreducible S₀ := by
    refine ⟨⟨x₀, hx₀S⟩, fun U V hUo hVo ⟨a, haS, haU⟩ ⟨b, hbS, hbV⟩ ↦ ?_⟩
    have himg_open : ∀ W : Set (X i₀), IsOpen W → IsOpen (Sigma.mk i₀ '' W) := by
      intro W hW
      rw [isOpen_sigma_iff]
      intro i
      by_cases hi : i = i₀
      · subst hi
        convert hW using 1
        ext x
        simp
      · convert isOpen_empty (X := X i) using 1
        ext x
        simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists, not_and]
        intro w _ hwx
        exact hi (Sigma.mk.inj_iff.mp hwx).1.symm
    obtain ⟨z, hzS, ⟨a', ha'U, ha'z⟩, ⟨b', hb'V, hb'z⟩⟩ :=
      hSirr.isPreirreducible _ _ (himg_open U hUo) (himg_open V hVo)
        ⟨⟨i₀, a⟩, haS, a, haU, rfl⟩ ⟨⟨i₀, b⟩, hbS, b, hbV, rfl⟩
    subst ha'z
    have hab : a' = b' := sigma_mk_injective hb'z.symm
    subst hab
    exact ⟨a', hzS, ha'U, hb'V⟩
  obtain ⟨g, hg⟩ := QuasiSober.sober hS₀_irr hS₀_cl
  refine ⟨⟨i₀, g⟩, ?_⟩
  rw [isGenericPoint_def]
  have himg : Sigma.mk i₀ '' S₀ = S := by
    ext ⟨k, z⟩
    simp only [mem_image, mem_preimage, Sigma.mk.inj_iff, S₀]
    constructor
    · rintro ⟨w, hw, rfl, hzw⟩
      cases hzw
      exact hw
    · intro hkz
      obtain ⟨w, hw⟩ := hS_sub hkz
      rcases hw with ⟨rfl, rfl⟩
      exact ⟨w, hkz, rfl, HEq.rfl⟩
  have hcl : closure ({⟨i₀, g⟩} : Set (Σ i, X i)) = Sigma.mk i₀ '' closure ({g} : Set (X i₀)) := by
    have himg_cl : IsClosed (Sigma.mk i₀ '' closure ({g} : Set (X i₀))) := by
      rw [isClosed_sigma_iff]
      intro i
      by_cases hi : i = i₀
      · subst hi
        convert isClosed_closure (s := ({g} : Set (X i))) using 1
        ext x
        simp
      · convert isClosed_empty (X := X i) using 1
        ext x
        simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists, not_and]
        intro y _ hxy
        exact hi (Sigma.mk.inj_iff.mp hxy).1.symm
    refine Subset.antisymm (closure_minimal ?_ himg_cl) ?_
    · exact Set.singleton_subset_iff.mpr ⟨g, subset_closure rfl, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      have hpre : Sigma.mk i₀ ⁻¹' ({⟨i₀, g⟩} : Set (Σ i, X i)) = {g} := by
        ext x
        simp
      rw [← hpre] at hy
      exact continuous_sigmaMk.closure_preimage_subset _ hy
  rw [hcl, hg.def, himg]

end SigmaSobriety

section SpectralSpaceInfima

/-- In a spectral space `X`, if `Z ⊆ Y ⊆ X` is nonempty and lower directed in the specialization
order and `Y` is sober, then any specialization infimum `z` of `Z` in `X` belongs to `Y`. -/
theorem spectralSpace_mem_of_isSpecGLB_of_quasiSober {X : Type*} [TopologicalSpace X]
    [SpectralSpace X] {Y Z : Set X} (hZY : Z ⊆ Y) (hZ : IsSpecLowerDirected Z)
    (hY : QuasiSober Y) {z : X} (hz : IsSpecGLB Z z) : z ∈ Y :=
  mem_of_isSpecGLB_of_quasiSober hZY hZ hY hz

/-- In a spectral space `X`, if `Z ⊆ Y ⊆ X` is nonempty and lower directed in the specialization
order and `Y` is sober, then `Z` has an infimum in `X` belonging to `Y`. -/
theorem spectralSpace_exists_isSpecGLB_mem_of_quasiSober {X : Type*} [TopologicalSpace X]
    [SpectralSpace X] {Y Z : Set X} (hZY : Z ⊆ Y) (hZ : IsSpecLowerDirected Z)
    (hY : QuasiSober Y) :
    ∃ z ∈ Y, IsSpecGLB Z z := by
  obtain ⟨z, hz⟩ := hZ.exists_isSpecGLB
  exact ⟨z, spectralSpace_mem_of_isSpecGLB_of_quasiSober hZY hZ hY hz, hz⟩

/-- Chain specialization: in a spectral space `X`, if `Z ⊆ Y ⊆ X` is a nonempty chain in the
specialization order and `Y` is sober, then any specialization infimum of `Z` in `X` belongs to
`Y`. -/
theorem spectralSpace_mem_of_isSpecGLB_of_isChain_of_quasiSober {X : Type*} [TopologicalSpace X]
    [SpectralSpace X] {Y Z : Set X} (hZY : Z ⊆ Y) (hZne : Z.Nonempty)
    (hZ : IsChain (· ⤳ ·) Z) (hY : QuasiSober Y) {z : X} (hz : IsSpecGLB Z z) : z ∈ Y :=
  spectralSpace_mem_of_isSpecGLB_of_quasiSober hZY (isSpecLowerDirected_of_isChain hZne hZ) hY hz

end SpectralSpaceInfima

end Papers.arxiv_2209_12960
