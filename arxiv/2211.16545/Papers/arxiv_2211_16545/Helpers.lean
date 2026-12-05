module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Dow, Klaas Pieter Hart, Jan van Mill,
   and Hans Vermeer, "Some realcompact spaces", arXiv:2211.16545,
   https://arxiv.org/abs/2211.16545. Original paper copyright (c) 2022-2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Constructions.BaireRealcompact
public import PaperLib.Topology.Compactification.Basic
public import PaperLib.Topology.Compactness.Pseudocompact
public import PaperLib.Topology.ContinuousMap.CEmbedded
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Papers.arxiv_2211_16545.Defs

/-!
# Shared Topological, Ordinal, and Zero-Set Ultrafilter Helpers (`arXiv:2211.16545`)

Shared topological, Stone--Čech, zero-set ultrafilter, $\omega_1$ ordinal, and plank lemmas
used across the plank and counterexample modules of Dow--Hart--van Mill--Vermeer, *Some
realcompact spaces* (`arXiv:2211.16545`).
-/

public section

namespace Papers.arxiv_2211_16545

open Cardinal Filter Function Set Topology TopologicalSpace
open scoped BoundedContinuousFunction OnePoint

/-! ### 1. Stone--Čech and one-point compactification helpers -/

/-- Every coerced point in `OnePoint D` of a discrete space `D` is clopen. -/
theorem isClopen_singleton_coe_onePoint {D : Type*} [TopologicalSpace D] [DiscreteTopology D]
    (d : D) : IsClopen ({(d : OnePoint D)} : Set (OnePoint D)) :=
  ⟨isClosed_singleton, by
    rw [← image_singleton, OnePoint.isOpen_image_coe]
    exact isOpen_discrete _⟩

/-- Every embedded singleton `{stoneCechUnit d}` of a discrete space `D` is clopen in
`StoneCech D`. -/
theorem isClopen_singleton_stoneCechUnit_of_discrete {D : Type*} [TopologicalSpace D]
    [DiscreteTopology D] (d : D) :
    IsClopen ({stoneCechUnit d} : Set (StoneCech D)) := by
  have hcl : IsClopen (closure (stoneCechUnit '' ({d} : Set D))) :=
    isClopen_closure_stoneCechUnit_of_isClopen (isClopen_discrete {d})
  rwa [image_singleton, isClosed_singleton.closure_eq] at hcl

/-- The range of `stoneCechUnit` for a discrete space `D` is open in `StoneCech D`. -/
theorem isOpen_range_stoneCechUnit_of_discrete {D : Type*} [TopologicalSpace D]
    [DiscreteTopology D] :
    IsOpen (Set.range (stoneCechUnit : D → StoneCech D)) := by
  have heq : Set.range (stoneCechUnit : D → StoneCech D) = ⋃ d : D, {stoneCechUnit d} := by
    ext x
    simp [eq_comm]
  rw [heq]
  exact isOpen_iUnion fun d ↦ (isClopen_singleton_stoneCechUnit_of_discrete d).isOpen

/-- The Stone--Čech remainder `(Set.range stoneCechUnit)ᶜ` of a discrete space `D` is closed. -/
theorem isClosed_compl_range_stoneCechUnit_of_discrete {D : Type*} [TopologicalSpace D]
    [DiscreteTopology D] :
    IsClosed (Set.range (stoneCechUnit : D → StoneCech D))ᶜ :=
  isOpen_range_stoneCechUnit_of_discrete.isClosed_compl

/-- For any infinite subset `s` of a discrete space `D`, the Stone--Čech closure
`closure (stoneCechUnit '' s)` meets the remainder `(Set.range stoneCechUnit)ᶜ`. -/
theorem exists_mem_closure_stoneCechUnit_notMem_range {D : Type*} [TopologicalSpace D]
    [DiscreteTopology D] {s : Set D} (hs : s.Infinite) :
    ∃ x ∈ closure (stoneCechUnit '' s), x ∉ Set.range (stoneCechUnit : D → StoneCech D) := by
  by_contra hno
  push Not at hno
  have hcov : closure (stoneCechUnit '' s) ⊆ ⋃ d : D, ({stoneCechUnit d} : Set (StoneCech D)) := by
    intro x hx
    obtain ⟨d, hd⟩ := hno x hx
    exact mem_iUnion.mpr ⟨d, hd.symm⟩
  obtain ⟨t, ht⟩ := isClosed_closure.isCompact.elim_finite_subcover
    (fun d : D ↦ ({stoneCechUnit d} : Set (StoneCech D)))
    (fun d ↦ (isClopen_singleton_stoneCechUnit_of_discrete d).isOpen) hcov
  refine hs (t.finite_toSet.subset fun a ha ↦ ?_)
  have hmem := ht (subset_closure (mem_image_of_mem stoneCechUnit ha))
  simp only [mem_iUnion, mem_singleton_iff, exists_prop] at hmem
  obtain ⟨d, hdt, had⟩ := hmem
  rwa [isEmbedding_stoneCechUnit.injective had]

/-- For a discrete space `D`, `stoneCechUnit : D → StoneCech D` is a Hausdorff
compactification. -/
theorem isHausdorffCompactification_stoneCechUnit_of_discrete {D : Type*}
    [TopologicalSpace D] [DiscreteTopology D] :
    IsHausdorffCompactification (stoneCechUnit : D → StoneCech D) :=
  isHausdorffCompactification_iff.mpr
    ⟨inferInstance, inferInstance,
      { isEmbedding_stoneCechUnit with dense := denseRange_stoneCechUnit }⟩

/-! ### 2. Zero-set ultrafilter and realcompactness helpers -/

/-- A Tychonoff space `X` is realcompact if and only if every zero-set ultrafilter on `X` with
the countable intersection property is fixed. -/
theorem isRealcompactSpace_iff_zeroSetUltrafilter {X : Type*} [TopologicalSpace X]
    [T35Space X] :
    IsRealcompactSpace X ↔
      ∀ 𝒰 : Set (Set X), IsSetUltrafilter (zeroSets X) 𝒰 →
        HasCountableIntersectionProperty 𝒰 → IsFixedSetFilter 𝒰 := by
  rw [MeasureTheory.isRealcompactSpace_iff_hasNoFreeCIPSetUltrafilter_zeroSets,
    hasNoFreeCIPSetUltrafilter_iff]
  exact forall₃_congr fun _ _ _ ↦ not_isFreeSetFilter_iff_isFixedSetFilter

/-- In a zero-set ultrafilter `𝒰`, if `A ∪ B ∈ 𝒰` for zero sets `A, B`, then `A ∈ 𝒰` or
`B ∈ 𝒰`. -/
theorem mem_or_mem_of_union_mem_zeroSetUltrafilter {X : Type*} [TopologicalSpace X]
    {𝒰 : Set (Set X)} (h𝒰 : IsSetUltrafilter (zeroSets X) 𝒰) {A B : Set X}
    (hA : A ∈ zeroSets X) (hB : B ∈ zeroSets X) (hAB : A ∪ B ∈ 𝒰) :
    A ∈ 𝒰 ∨ B ∈ 𝒰 := by
  by_contra! hnot
  rcases hnot with ⟨hnotA, hnotB⟩
  have hcrit := (isSetUltrafilter_iff_forall_inter_nonempty
    (fun _ h1 _ h2 ↦ inter_mem_zeroSets h1 h2) h𝒰.1.1).mp h𝒰
  have hexA : ∃ W₁ ∈ 𝒰, ¬ (A ∩ W₁).Nonempty := by
    by_contra! hall
    exact hnotA (hcrit A hA hall)
  have hexB : ∃ W₂ ∈ 𝒰, ¬ (B ∩ W₂).Nonempty := by
    by_contra! hall
    exact hnotB (hcrit B hB hall)
  obtain ⟨W₁, hW₁, hdisj₁⟩ := hexA
  obtain ⟨W₂, hW₂, hdisj₂⟩ := hexB
  have hW₁₂ : W₁ ∩ W₂ ∈ 𝒰 :=
    h𝒰.1.inter_mem (fun _ h1 _ h2 ↦ inter_mem_zeroSets h1 h2) hW₁ hW₂
  obtain ⟨x, hxAB, hxW₁, hxW₂⟩ := h𝒰.1.1.inter_nonempty hAB hW₁₂
  rcases hxAB with hxA | hxB
  · exact hdisj₁ ⟨x, hxA, hxW₁⟩
  · exact hdisj₂ ⟨x, hxB, hxW₂⟩

/-- Every clopen set or its complement belongs to any zero-set ultrafilter. -/
theorem mem_or_compl_mem_of_isClopen_zeroSetUltrafilter {X : Type*} [TopologicalSpace X]
    {𝒰 : Set (Set X)} (h𝒰 : IsSetUltrafilter (zeroSets X) 𝒰) {K : Set X} (hK : IsClopen K) :
    K ∈ 𝒰 ∨ Kᶜ ∈ 𝒰 := by
  by_cases hmem : K ∈ 𝒰
  · exact Or.inl hmem
  · right
    have hfilt : IsSetFilter (zeroSets X) 𝒰 := (isSetUltrafilter_iff.mp h𝒰).1
    have hbase : IsSetFilterBase (zeroSets X) 𝒰 := (isSetFilter_iff.mp hfilt).1
    have hcrit := (isSetUltrafilter_iff_forall_inter_nonempty
      (fun _ hA _ hB ↦ inter_mem_zeroSets hA hB) hbase).mp h𝒰
    have hnot : ¬ ∀ A ∈ 𝒰, (K ∩ A).Nonempty := fun hall ↦
      hmem (hcrit K (mem_zeroSets_of_isClopen hK) hall)
    push Not at hnot
    obtain ⟨A, hA, hKA⟩ := hnot
    refine (isSetFilter_iff.mp hfilt).2 A hA Kᶜ (mem_zeroSets_of_isClopen hK.compl) ?_
    intro x hxA hxK
    exact Set.eq_empty_iff_forall_notMem.mp hKA x ⟨hxK, hxA⟩

/-- If `Set.univ` is covered by countably many zero sets `S n`, then any zero-set ultrafilter
with the countable intersection property contains some `S n`. -/
theorem exists_mem_of_iUnion_eq_univ_zeroSetUltrafilter {X : Type*} [TopologicalSpace X]
    {𝒰 : Set (Set X)} (h𝒰 : IsSetUltrafilter (zeroSets X) 𝒰)
    (hcip : HasCountableIntersectionProperty 𝒰) {S : ℕ → Set X}
    (hS : ∀ n, S n ∈ zeroSets X) (hcov : (⋃ n, S n) = Set.univ) :
    ∃ n, S n ∈ 𝒰 := by
  by_contra! hnone
  have hcrit := (isSetUltrafilter_iff_forall_inter_nonempty
    (fun _ h1 _ h2 ↦ inter_mem_zeroSets h1 h2) h𝒰.1.1).mp h𝒰
  have hexW : ∀ n, ∃ W ∈ 𝒰, ¬ (S n ∩ W).Nonempty := fun n ↦ by
    by_contra! hall
    exact hnone n (hcrit (S n) (hS n) hall)
  choose W hW hdisj using hexW
  obtain ⟨x, hx⟩ := hcip W hW
  have hx_univ : x ∈ ⋃ n, S n := hcov.symm ▸ Set.mem_univ x
  obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx_univ
  exact hdisj n ⟨x, hxn, Set.mem_iInter.mp hx n⟩

/-- If a member `W` of a zero-set ultrafilter `𝒰` with the countable intersection property is
covered by countably many zero sets `F n`, then `F n ∈ 𝒰` for some `n`. -/
theorem exists_mem_of_subset_iUnion_zeroSetUltrafilter {X : Type*} [TopologicalSpace X]
    {𝒰 : Set (Set X)} (h𝒰 : IsSetUltrafilter (zeroSets X) 𝒰)
    (hcip : HasCountableIntersectionProperty 𝒰) {W : Set X} (hW : W ∈ 𝒰)
    {F : ℕ → Set X} (hFz : ∀ n, F n ∈ zeroSets X) (hsub : W ⊆ ⋃ n, F n) :
    ∃ n, F n ∈ 𝒰 := by
  by_contra hnone
  push Not at hnone
  have hcrit := (isSetUltrafilter_iff_forall_inter_nonempty
    (fun _ hA _ hB ↦ inter_mem_zeroSets hA hB) h𝒰.1.1).mp h𝒰
  have hdisj : ∀ n, ∃ A ∈ 𝒰, ¬ (F n ∩ A).Nonempty := fun n ↦ by
    by_contra hall
    push Not at hall
    exact hnone n (hcrit (F n) (hFz n) hall)
  choose A hA_mem hA_empty using hdisj
  obtain ⟨p, hp⟩ := hasCountableIntersectionProperty_iff.mp hcip
    (fun | 0 => W | n + 1 => A n) fun | 0 => hW | n + 1 => hA_mem n
  have hpW : p ∈ W := Set.mem_iInter.mp hp 0
  obtain ⟨n, hpn⟩ := Set.mem_iUnion.mp (hsub hpW)
  exact hA_empty n ⟨p, hpn, Set.mem_iInter.mp hp (n + 1)⟩

/-- Any `𝒮`-ultrafilter containing a singleton `{x}` is fixed. -/
theorem isFixedSetFilter_of_singleton_mem {X : Type*} {𝒮 𝒰 : Set (Set X)}
    (h𝒰 : IsSetUltrafilter 𝒮 𝒰) {x : X} (hx : ({x} : Set X) ∈ 𝒰) :
    IsFixedSetFilter 𝒰 := by
  refine isFixedSetFilter_iff.mpr ⟨x, fun Z hZ ↦ ?_⟩
  obtain ⟨y, hyZ, hyx⟩ := h𝒰.1.1.inter_nonempty hZ hx
  rwa [Set.mem_singleton_iff.mp hyx] at hyZ

/-- Any family `𝒰` with the countable intersection property that contains a countable member `Z₀`
has nonempty total intersection `⋂₀ 𝒰`. -/
theorem nonempty_sInter_of_countable_mem_cip {X : Type*} {𝒰 : Set (Set X)}
    (hcip : HasCountableIntersectionProperty 𝒰) {Z₀ : Set X} (hZ₀ : Z₀ ∈ 𝒰)
    (hcnt : Z₀.Countable) : (⋂₀ 𝒰).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hZ₀_ne : Z₀.Nonempty := by
    obtain ⟨x, hx⟩ := hcip (fun _ ↦ Z₀) (fun _ ↦ hZ₀)
    exact ⟨x, Set.mem_iInter.mp hx 0⟩
  obtain ⟨e, he⟩ := hcnt.exists_surjective hZ₀_ne
  have hexW : ∀ n : ℕ, ∃ W ∈ 𝒰, (e n).1 ∉ W := fun n ↦ by
    have hnot : (e n).1 ∉ ⋂₀ 𝒰 := by simp [hemp]
    simpa [Set.mem_sInter] using hnot
  choose W hW hnotW using hexW
  obtain ⟨q, hq⟩ := hcip (fun k ↦ Nat.casesOn k Z₀ W) (by rintro (_ | n); exacts [hZ₀, hW n])
  have hqZ₀ : q ∈ Z₀ := Set.mem_iInter.mp hq 0
  obtain ⟨n, hn⟩ := he ⟨q, hqZ₀⟩
  have hqWn : q ∈ W n := Set.mem_iInter.mp hq (n + 1)
  exact hnotW n (congrArg Subtype.val hn ▸ hqWn)

/-- Any zero-set ultrafilter `𝒰` containing a compact member `K` has nonempty total intersection
`⋂₀ 𝒰`. -/
theorem nonempty_sInter_of_isCompact_mem_zeroSetUltrafilter {X : Type*}
    [TopologicalSpace X] {𝒰 : Set (Set X)} (h𝒰 : IsSetUltrafilter (zeroSets X) 𝒰)
    {K : Set X} (hK_mem : K ∈ 𝒰) (hK : IsCompact K) : (⋂₀ 𝒰).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hdisj : Disjoint K (⋂ Z : 𝒰, Z.1) := by
    rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
    rintro x ⟨_, hx⟩
    have hx_sInter : x ∈ ⋂₀ 𝒰 := fun Z hZ ↦ Set.mem_iInter.mp hx ⟨Z, hZ⟩
    rw [hemp] at hx_sInter
    exact hx_sInter
  obtain ⟨F, hF⟩ := hK.elim_finite_subfamily_closed (fun Z : 𝒰 ↦ Z.1)
    (fun Z ↦ isClosed_of_mem_zeroSets (h𝒰.1.1.2.1 Z.2)) hdisj
  have hF_mem : (⋂ Z ∈ F, Z.1) ∈ 𝒰 :=
    h𝒰.1.biInter_mem (fun _ h1 _ h2 ↦ inter_mem_zeroSets h1 h2)
      (mem_zeroSets_of_isClopen isClopen_univ) fun Z _ ↦ Z.2
  obtain ⟨x, hxK, hxF⟩ := h𝒰.1.1.inter_nonempty hK_mem hF_mem
  exact Set.disjoint_left.mp hF hxK hxF

/-- The union of two disjoint closed discrete subspaces is discrete in the subspace topology. -/
theorem discreteTopology_union_of_isClosed_disjoint {Y : Type*} [TopologicalSpace Y]
    {A B : Set Y} [DiscreteTopology A] [DiscreteTopology B] (hAc : IsClosed A) (hBc : IsClosed B)
    (hAB : Disjoint A B) : DiscreteTopology ↥(A ∪ B) := by
  have hiso : ∀ {S T : Set Y} [DiscreteTopology S], IsClosed T → Disjoint S T →
      ∀ (z : Y) (hzS : z ∈ S) (hz : z ∈ S ∪ T),
        IsOpen ({(⟨z, hz⟩ : ↥(S ∪ T))} : Set ↥(S ∪ T)) := by
    intro S T _ hTc hST z hzS hz
    let zS : S := ⟨z, hzS⟩
    obtain ⟨U, hUo, hU_eq⟩ := isOpen_induced_iff.mp (isOpen_discrete ({zS} : Set S))
    refine isOpen_induced_iff.mpr ⟨U ∩ Tᶜ, hUo.inter hTc.isOpen_compl, Set.ext fun ⟨w, hw⟩ ↦ ?_⟩
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff,
      Subtype.ext_iff]
    refine ⟨fun ⟨hwU, hw_notT⟩ ↦ ?_, fun hzw ↦ ?_⟩
    · have hmem : (⟨w, hw.resolve_right hw_notT⟩ : S) ∈ Subtype.val ⁻¹' U := hwU
      exact congrArg Subtype.val (hU_eq ▸ hmem)
    · rw [hzw]
      have hmem : zS ∈ ({zS} : Set S) := rfl
      exact ⟨by rwa [← hU_eq] at hmem, fun hzT ↦ Set.disjoint_left.mp hST hzS hzT⟩
  rw [discreteTopology_iff_isOpen_singleton]
  rintro ⟨z, hz⟩
  rcases hz with hzA | hzB
  · exact hiso hBc hAB z hzA (Or.inl hzA)
  · let e : ↥(A ∪ B) ≃ₜ ↥(B ∪ A) := Homeomorph.setCongr (Set.union_comm A B)
    have hopen := hiso hAc hAB.symm z hzB (Or.inl hzB)
    have hpre : e ⁻¹' ({(⟨z, Or.inl hzB⟩ : ↥(B ∪ A))} : Set _) = {⟨z, Or.inr hzB⟩} := by
      ext ⟨w, hw⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
      rfl
    exact hpre ▸ hopen.preimage e.continuous

/-! ### 3. Ordinal and cardinality helpers on `DiscreteOmega1` -/

namespace DiscreteOmega1

/-- Underlying ordinal in `Ordinal.{0}` corresponding to `α : DiscreteOmega1`. -/
@[expose] noncomputable def toOrd (α : DiscreteOmega1) : Ordinal.{0} :=
  (Ordinal.ToType.mk.symm (WithTopology.ofTopology α)).1

/-- Definitional unfolding of `DiscreteOmega1.toOrd`. -/
theorem toOrd_def (α : DiscreteOmega1) :
    α.toOrd = (Ordinal.ToType.mk.symm (WithTopology.ofTopology α)).1 := rfl

/-- Every `α : DiscreteOmega1` has ordinal strictly below $\omega_1$. -/
theorem toOrd_lt (α : DiscreteOmega1) : α.toOrd < (Cardinal.aleph 1 : Cardinal.{0}).ord :=
  (Ordinal.ToType.mk.symm (WithTopology.ofTopology α)).2

/-- `DiscreteOmega1.toOrd` is injective. -/
theorem toOrd_injective : Injective toOrd := fun _ _ h ↦
  (WithTopology.equiv _ ⊥).injective (Ordinal.ToType.mk.symm.injective (Subtype.ext h))

/-- Equality of elements of `DiscreteOmega1` reduces to equality of their ordinals. -/
@[simp, grind =] theorem toOrd_inj {α β : DiscreteOmega1} : α.toOrd = β.toOrd ↔ α = β :=
  toOrd_injective.eq_iff

/-- Canonical element of `DiscreteOmega1` corresponding to an ordinal `x < ω₁`. -/
@[expose] noncomputable def ofOrd (x : Ordinal.{0})
    (hx : x < (Cardinal.aleph 1 : Cardinal.{0}).ord) : DiscreteOmega1 :=
  WithTopology.toTopology ⊥ (Ordinal.ToType.mk ⟨x, hx⟩)

/-- Definitional unfolding of `DiscreteOmega1.ofOrd`. -/
theorem ofOrd_def (x : Ordinal.{0}) (hx : x < (Cardinal.aleph 1 : Cardinal.{0}).ord) :
    ofOrd x hx = WithTopology.toTopology ⊥ (Ordinal.ToType.mk ⟨x, hx⟩) := rfl

/-- `DiscreteOmega1.toOrd` is a left inverse to `DiscreteOmega1.ofOrd`. -/
@[simp, grind =] theorem toOrd_ofOrd (x : Ordinal.{0})
    (hx : x < (Cardinal.aleph 1 : Cardinal.{0}).ord) :
    (ofOrd x hx).toOrd = x := by
  change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨x, hx⟩)).1 = x
  rw [OrderIso.symm_apply_apply]

/-- Ordinal successor $\alpha + 1$ in `DiscreteOmega1`. -/
@[expose] noncomputable def succ (α : DiscreteOmega1) : DiscreteOmega1 :=
  ofOrd (α.toOrd + 1)
    ((Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).add_one_lt α.toOrd_lt)

/-- Definitional unfolding of `DiscreteOmega1.succ`. -/
theorem succ_def (α : DiscreteOmega1) :
    α.succ = ofOrd (α.toOrd + 1)
      ((Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).add_one_lt α.toOrd_lt) := rfl

/-- The ordinal of `α.succ` is `α.toOrd + 1`. -/
@[simp, grind =] theorem toOrd_succ (α : DiscreteOmega1) : α.succ.toOrd = α.toOrd + 1 :=
  toOrd_ofOrd _ _

/-- Every natural number $n$ embeds below $\omega_1 = \mathrm{ord}(\aleph_1)$. -/
theorem natCast_lt_aleph_one_ord (n : ℕ) :
    (n : Ordinal.{0}) < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
  rw [Cardinal.lt_ord, Ordinal.card_nat]
  exact Cardinal.natCast_lt_aleph0.trans Cardinal.aleph0_lt_aleph_one

/-- Canonical embedding of finite ordinals $\omega_0 = \mathbb{N}$ into `DiscreteOmega1`. -/
@[expose] noncomputable def ofNat (n : ℕ) : DiscreteOmega1 :=
  ofOrd (n : Ordinal.{0}) (natCast_lt_aleph_one_ord n)

/-- Definitional unfolding of `DiscreteOmega1.ofNat`. -/
theorem ofNat_def (n : ℕ) :
    ofNat n = ofOrd (n : Ordinal.{0}) (natCast_lt_aleph_one_ord n) := rfl

/-- The ordinal of `DiscreteOmega1.ofNat n` is `(n : Ordinal.{0})`. -/
@[simp, grind =] theorem toOrd_ofNat (n : ℕ) : (ofNat n).toOrd = (n : Ordinal.{0}) :=
  toOrd_ofOrd _ _

/-- `DiscreteOmega1.ofNat` is injective. -/
theorem ofNat_injective : Injective ofNat := fun _ _ h ↦ by
  have h' := congrArg toOrd h
  simp only [toOrd_ofNat, Nat.cast_inj] at h'
  exact h'

/-- Equality of `DiscreteOmega1.ofNat` values reduces to equality of natural numbers. -/
@[simp, grind =] theorem ofNat_inj {m n : ℕ} : ofNat m = ofNat n ↔ m = n :=
  ofNat_injective.eq_iff

/-- Characteristic function $\beta \mapsto (\beta \bmod 2)$ of the odd ordinals in
`DiscreteOmega1`, taking values in $\{0, 1\} \subseteq \mathbb{R}$. -/
@[expose] noncomputable def modTwo (β : DiscreteOmega1) : ℝ :=
  Set.indicator {γ : DiscreteOmega1 | γ.toOrd % 2 = 1} 1 β

/-- Definitional unfolding of `DiscreteOmega1.modTwo`. -/
theorem modTwo_def (β : DiscreteOmega1) :
    modTwo β = Set.indicator {γ : DiscreteOmega1 | γ.toOrd % 2 = 1} 1 β := rfl

/-- `DiscreteOmega1.modTwo` takes values in `[0, 1]`. -/
theorem modTwo_mem_Icc (β : DiscreteOmega1) : modTwo β ∈ Set.Icc (0 : ℝ) 1 := by
  rw [modTwo_def]; by_cases h : β.toOrd % 2 = 1 <;> simp [h]

/-- Ordinal parity alternates between every $\alpha \in \omega_1$ and $\alpha + 1$. -/
theorem modTwo_succ_ne (α : DiscreteOmega1) : modTwo α.succ ≠ modTwo α := by
  have hmod_lt : α.toOrd % 2 < 2 := Ordinal.mod_lt α.toOrd two_ne_zero
  have hdiv : 2 * (α.toOrd / 2) + α.toOrd % 2 = α.toOrd := Ordinal.div_add_mod α.toOrd 2
  have h12 : (1 : Ordinal.{0}) < 2 := by norm_num
  by_cases h1 : α.toOrd % 2 = 1
  · have hsucc_mod : α.succ.toOrd % 2 = 0 := by
      rw [toOrd_succ, ← hdiv, h1, add_assoc, show (1 : Ordinal.{0}) + 1 = 2 by norm_num,
        Ordinal.mul_add_mod_self, Ordinal.mod_self]
    have hnot1 : α.succ.toOrd % 2 ≠ 1 := by rw [hsucc_mod]; exact zero_ne_one
    rw [modTwo_def, modTwo_def, Set.indicator_of_notMem hnot1, Set.indicator_of_mem h1]
    exact zero_ne_one
  · have h0 : α.toOrd % 2 = 0 := by
      have hle1 : α.toOrd % 2 ≤ 1 := by
        rw [← Order.lt_succ_iff, Order.succ_eq_add_one,
          show (1 : Ordinal.{0}) + 1 = 2 by norm_num]; exact hmod_lt
      have hle0 : α.toOrd % 2 ≤ 0 := by
        rw [← Order.lt_succ_iff, Order.succ_eq_add_one, zero_add]
        exact lt_of_le_of_ne hle1 h1
      exact le_antisymm hle0 zero_le
    have hsucc_mod : α.succ.toOrd % 2 = 1 := by
      rw [toOrd_succ, ← hdiv, h0, add_zero, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt h12]
    rw [modTwo_def, modTwo_def, Set.indicator_of_mem hsucc_mod, Set.indicator_of_notMem h1]
    exact one_ne_zero

/-- The cardinality of `DiscreteOmega1` is $\aleph_1$. -/
theorem card : #DiscreteOmega1 = ℵ₁ :=
  (Cardinal.mk_congr (WithTopology.equiv _ ⊥)).trans (Cardinal.mk_ord_toType ℵ₁)

/-- `DiscreteOmega1` is uncountable. -/
theorem uncountable : Uncountable DiscreteOmega1 := by
  rw [← Cardinal.aleph0_lt_mk_iff, card]
  exact Cardinal.aleph0_lt_aleph_one

/-- `DiscreteOmega1` is infinite. -/
theorem infinite : Infinite DiscreteOmega1 := by
  have : Uncountable DiscreteOmega1 := uncountable
  infer_instance

end DiscreteOmega1

/-- Scoped linear order on `DiscreteOmega1` induced by `toOrd`. -/
noncomputable scoped instance DiscreteOmega1.instLinearOrder :
    LinearOrder DiscreteOmega1 :=
  LinearOrder.lift' DiscreteOmega1.toOrd DiscreteOmega1.toOrd_injective

/-- Scoped bottom element `0` on `DiscreteOmega1`. -/
noncomputable scoped instance DiscreteOmega1.instOrderBot :
    OrderBot DiscreteOmega1 where
  bot := DiscreteOmega1.ofOrd 0 (by rw [Cardinal.ord_aleph]; exact Ordinal.omega_pos 1)
  bot_le α := by
    change (DiscreteOmega1.ofOrd 0 _).toOrd ≤ α.toOrd
    rw [DiscreteOmega1.toOrd_ofOrd]
    exact zero_le

namespace DiscreteOmega1

/-- Order comparison on `DiscreteOmega1` agrees with `toOrd`. -/
@[simp, grind =] theorem toOrd_le_toOrd {α β : DiscreteOmega1} : α.toOrd ≤ β.toOrd ↔ α ≤ β :=
  Iff.rfl

/-- Strict order comparison on `DiscreteOmega1` agrees with `toOrd`. -/
@[simp, grind =] theorem toOrd_lt_toOrd {α β : DiscreteOmega1} : α.toOrd < β.toOrd ↔ α < β :=
  Iff.rfl

/-- Every element of `DiscreteOmega1` is strictly below its successor. -/
theorem lt_succ (α : DiscreteOmega1) : α < α.succ := by
  rw [← toOrd_lt_toOrd, toOrd_succ]; exact Order.lt_succ α.toOrd

/-- Every element of `DiscreteOmega1` is less than or equal to its successor. -/
theorem le_succ (α : DiscreteOmega1) : α ≤ α.succ := (lt_succ α).le

/-- Every strict initial segment `{β : DiscreteOmega1 | β < α}` is countable. -/
theorem countable_Iio (α : DiscreteOmega1) : (Set.Iio α).Countable := by
  let a := WithTopology.ofTopology α
  have heq : Set.Iio α = WithTopology.toTopology ⊥ '' Set.Iio a := by
    ext β
    simp only [Set.mem_Iio, Set.mem_image, ← toOrd_lt_toOrd, toOrd_def]
    refine ⟨fun h ↦ ⟨WithTopology.ofTopology β, ?_, rfl⟩, ?_⟩
    · exact Ordinal.ToType.mk.symm.lt_iff_lt.mp h
    · rintro ⟨x, hx, rfl⟩
      exact Ordinal.ToType.mk.symm.lt_iff_lt.mpr hx
  have hcnt : (Set.Iio a).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, ← Cardinal.lt_aleph_one_iff]
    let e : Set.Iio a ≃ (Ordinal.ToType.mk.symm a).1.ToType :=
      { toFun := fun x ↦ Ordinal.ToType.mk
          ⟨(Ordinal.ToType.mk.symm x.1).1, Ordinal.ToType.mk.symm.lt_iff_lt.mpr x.2⟩
        invFun := fun y ↦
          let hy : (Ordinal.ToType.mk.symm y).1 < (Cardinal.aleph 1 : Cardinal.{0}).ord :=
            lt_trans (Ordinal.ToType.mk.symm y).2 (Ordinal.ToType.mk.symm a).2
          ⟨Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm y).1, hy⟩, by
            have hlt : Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm y).1, hy⟩ <
                Ordinal.ToType.mk (Ordinal.ToType.mk.symm a) :=
              Ordinal.ToType.mk.lt_iff_lt.mpr (Ordinal.ToType.mk.symm y).2
            simpa using hlt⟩
        left_inv := fun x ↦ Subtype.ext (by simp)
        right_inv := fun y ↦ by simp }
    rw [Cardinal.mk_congr e, Cardinal.mk_toType, ← Cardinal.lt_ord]
    exact (Ordinal.ToType.mk.symm a).2
  exact heq ▸ hcnt.image _

/-- Every closed initial segment `{β : DiscreteOmega1 | β ≤ α}` is countable. -/
theorem countable_Iic (α : DiscreteOmega1) : (Set.Iic α).Countable := by
  have heq : Set.Iic α = insert α (Set.Iio α) := by ext β; simp [le_iff_eq_or_lt, eq_comm]
  exact heq ▸ (countable_Iio α).insert α

/-- Every countable subset of `DiscreteOmega1` has a strict upper bound in `DiscreteOmega1`. -/
theorem exists_forall_lt_of_countable {S : Set DiscreteOmega1} (hS : S.Countable) :
    ∃ α : DiscreteOmega1, ∀ β ∈ S, β < α := by
  have : Countable S := hS.to_subtype
  let b : Ordinal.{0} := ⨆ x : S, x.1.toOrd
  have hb_lt : b < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
    rw [Cardinal.ord_aleph]
    exact Ordinal.iSup_lt_omega_one fun x ↦ Cardinal.ord_aleph 1 ▸ x.1.toOrd_lt
  have hsucc : b + 1 < (Cardinal.aleph 1 : Cardinal.{0}).ord :=
    (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).add_one_lt hb_lt
  refine ⟨ofOrd (b + 1) hsucc, fun β hβ ↦ ?_⟩
  rw [← toOrd_lt_toOrd, toOrd_ofOrd]
  exact lt_of_le_of_lt (le_ciSup Ordinal.bddAbove_of_small (⟨β, hβ⟩ : S)) (Order.lt_succ b)

end DiscreteOmega1

/-! ### 4. General plank helpers -/

section PlankHelpers

/-- General plank non-separation criterion: if countable neighborhood intersections at `x_inf`
contain points other than `x_inf`, and `seq n → y_inf` with `seq n ≠ y_inf`, then the top and
right edges of `(X × Y) \ {(x_inf, y_inf)}` do not have separated neighborhoods. -/
theorem not_separatedNhds_of_plank {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x_inf : X} {y_inf : Y}
    (hX : ∀ A : ℕ → Set X, (∀ n, A n ∈ 𝓝 x_inf) → ∃ x ≠ x_inf, ∀ n, x ∈ A n)
    {seq : ℕ → Y} (hseq_ne : ∀ n, seq n ≠ y_inf) (hseq_tend : Tendsto seq atTop (𝓝 y_inf))
    {T R : Set {p : X × Y // p ≠ (x_inf, y_inf)}}
    (hT : ∀ (x : X) (hx : x ≠ x_inf),
      (⟨(x, y_inf), fun h ↦ hx (Prod.mk.inj h).1⟩ : {p // p ≠ _}) ∈ T)
    (hR : ∀ n, (⟨(x_inf, seq n), fun h ↦ hseq_ne n (Prod.mk.inj h).2⟩ : {p // p ≠ _}) ∈ R) :
    ¬ SeparatedNhds T R := by
  rintro ⟨U, V, hUo, hVo, hTU, hRV, hdisj⟩
  have hnhds : ∀ n : ℕ, ∃ A ∈ 𝓝 x_inf, ∃ B ∈ 𝓝 (seq n),
      ∀ p : {p : X × Y // p ≠ (x_inf, y_inf)}, p.1.1 ∈ A → p.1.2 ∈ B → p ∈ V := fun n ↦ by
    have hV_nhds : V ∈ 𝓝 ⟨(x_inf, seq n), fun h ↦ hseq_ne n (Prod.mk.inj h).2⟩ :=
      hVo.mem_nhds (hRV (hR n))
    rw [nhds_subtype_eq_comap, mem_comap] at hV_nhds; obtain ⟨W, hW, hWV⟩ := hV_nhds
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hW; obtain ⟨A, hA, B, hB, hAB⟩ := hW
    exact ⟨A, hA, B, hB, fun p hpA hpB ↦ hWV (hAB ⟨hpA, hpB⟩)⟩
  choose A hA B hB hAB using hnhds; obtain ⟨x, hx_ne, hxA⟩ := hX A hA
  let p_seq : ℕ → {p : X × Y // p ≠ (x_inf, y_inf)} :=
    fun n ↦ ⟨(x, seq n), fun h ↦ hx_ne (Prod.mk.inj h).1⟩
  have htend : Tendsto p_seq atTop (𝓝 ⟨(x, y_inf), fun h ↦ hx_ne (Prod.mk.inj h).1⟩) :=
    tendsto_subtype_rng.mpr (tendsto_const_nhds.prodMk_nhds hseq_tend)
  obtain ⟨N, hN⟩ := (tendsto_atTop'.mp htend) U (hUo.mem_nhds (hTU (hT x hx_ne)))
  exact Set.disjoint_left.mp hdisj (hN N le_rfl) (hAB N (p_seq N) (hxA N) (mem_of_mem_nhds (hB N)))

/-- Two disjoint closed sets without separated neighborhoods witness non-normality. -/
theorem not_normalSpace_of_not_separatedNhds {Z : Type*} [TopologicalSpace Z]
    {A B : Set Z} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hsep : ¬ SeparatedNhds A B) : ¬ NormalSpace Z := fun _ ↦
  let ⟨U, V, hUo, hVo, hAU, hBV, hd⟩ := normal_separation hA hB hAB
  hsep ⟨U, V, hUo, hVo, hAU, hBV, hd⟩

/-- If `A` and `B` are disjoint closed sets without separated neighborhoods, then `A ∪ B` is
not $C^*$-embedded in `Z`. -/
theorem not_isCStarEmbedded_union_of_not_separatedNhds {Z : Type*} [TopologicalSpace Z]
    {A B : Set Z} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hsep : ¬ SeparatedNhds A B) : ¬ IsCStarEmbedded (A ∪ B) := by
  intro hcs; let S := ↥(A ∪ B); let A' : Set S := (Subtype.val : S → Z) ⁻¹' A
  have hA'_compl : A'ᶜ = (Subtype.val : S → Z) ⁻¹' B :=
    Set.ext fun ⟨_, hz⟩ ↦ ⟨fun hnA ↦ hz.resolve_left hnA, fun hzB hzA ↦
      Set.disjoint_left.mp hAB hzA hzB⟩
  have hA'_clopen : IsClopen A' := ⟨hA.preimage continuous_subtype_val,
    isClosed_compl_iff.mp (hA'_compl ▸ hB.preimage continuous_subtype_val)⟩
  let f : S →ᵇ ℝ :=
    { toFun := A'ᶜ.indicator 1
      continuous_toFun := hA'_clopen.compl.continuous_indicator continuous_const
      map_bounded' := ⟨1, fun x y ↦ by
        by_cases hx : x ∈ A'ᶜ <;> by_cases hy : y ∈ A'ᶜ <;> simp [hx, hy]⟩ }
  obtain ⟨g, hg⟩ := hcs f
  refine hsep ⟨{z | g z < 1 / 2}, {z | 1 / 2 < g z},
    isOpen_lt g.continuous continuous_const, isOpen_lt continuous_const g.continuous,
    fun z hzA ↦ ?_, fun z hzB ↦ ?_, Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_⟩
  · have hval : g z = 0 := by simpa [f, A', hzA] using DFunLike.congr_fun hg ⟨z, Or.inl hzA⟩
    change g z < 1 / 2; linarith
  · have hz_notA : z ∉ A := Set.disjoint_right.mp hAB hzB
    have hval : g z = 1 := by simpa [f, A', hz_notA] using DFunLike.congr_fun hg ⟨z, Or.inr hzB⟩
    change 1 / 2 < g z; linarith
  · change g z < 1 / 2 at hz₁; change 1 / 2 < g z at hz₂; linarith

/-- Every clopen subset of a topological space is $C$-embedded. -/
theorem isCEmbedded_of_isClopen {Z : Type*} [TopologicalSpace Z] {K : Set Z}
    (hK : IsClopen K) : IsCEmbedded K := by
  classical
  intro f; let g : Z → ℝ := fun z ↦ if hz : z ∈ K then f ⟨z, hz⟩ else 0
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun z ↦ by
    by_cases hz : z ∈ K
    · exact (continuousOn_iff_continuous_domRestrict.mpr <|
        f.continuous.congr fun x ↦ by simp [g, x.2]).continuousAt (hK.isOpen.mem_nhds hz)
    · refine (continuousAt_const : ContinuousAt (fun _ : Z ↦ (0 : ℝ)) z).congr ?_
      filter_upwards [hK.compl.isOpen.mem_nhds hz] with y hy
      change 0 = if h : y ∈ K then f ⟨y, h⟩ else 0
      exact (dite_eq_right_iff.mpr fun h ↦ False.elim (hy h)).symm
  exact ⟨⟨g, hg_cont⟩, fun ⟨z, hz⟩ ↦ by simp [g, hz]⟩

/-- Diagonal sequences `(e₁ n, e₂ n)` of isolated points in a subtype `{p : X × Y // PPred p}`
whose second coordinates avoid `Set.range e₂` on points isolated in the first coordinate form
clopen closed copies of $\mathbb{N}$. -/
theorem isClopen_and_copyOfNat_plankDiag {X Y : Type*}
    [TopologicalSpace X] [T1Space X] [TopologicalSpace Y] [T1Space Y]
    {PPred : X × Y → Prop} {e₁ : ℕ → X} {e₂ : ℕ → Y}
    (he₁_inj : Injective e₁) (he₂_inj : Injective e₂)
    (he₁_open : ∀ n, IsOpen {e₁ n}) (he₂_open : ∀ n, IsOpen {e₂ n})
    (hmem : ∀ n, PPred (e₁ n, e₂ n))
    (hcover : ∀ p : {p : X × Y // PPred p}, p.1.2 ∉ Set.range e₂ →
      ∃ U : Set X, IsOpen U ∧ p.1.1 ∈ U ∧ ∀ n, e₁ n ∈ U → p.1.1 = e₁ n) :
    let D : Set {p : X × Y // PPred p} := Set.range fun n : ℕ ↦ ⟨(e₁ n, e₂ n), hmem n⟩
    IsClopen D ∧ IsClosedCopyOfNat D := by
  intro D
  have hcell_open : ∀ n : ℕ, IsOpen ({(⟨(e₁ n, e₂ n), hmem n⟩ : {p // PPred p})} : Set _) :=
    fun n ↦ by
      have heq : ({(⟨(e₁ n, e₂ n), hmem n⟩ : {p // PPred p})} : Set _) =
          Subtype.val ⁻¹' ({e₁ n} ×ˢ {e₂ n}) := by ext ⟨⟨_, _⟩, _⟩; simp [Subtype.ext_iff]
      rw [heq]; exact ((he₁_open n).prod (he₂_open n)).preimage continuous_subtype_val
  have hopen : IsOpen D :=
    (show D = ⋃ n : ℕ, {⟨(e₁ n, e₂ n), hmem n⟩} by ext; simp [D]) ▸ isOpen_iUnion hcell_open
  have hclosed : IsClosed D := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; intro p hp
    by_cases hp2 : p.1.2 ∈ Set.range e₂
    · obtain ⟨m, hm⟩ := hp2
      refine ⟨Subtype.val ⁻¹' ({e₁ m}ᶜ ×ˢ {e₂ m}),
        by rintro _ ⟨h1, h2⟩ ⟨n, rfl⟩; exact h1 (congrArg e₁ (he₂_inj h2)),
        (isClosed_singleton.isOpen_compl.prod (he₂_open m)).preimage continuous_subtype_val,
        ⟨fun h1 ↦ hp ⟨m, Subtype.ext (Prod.ext h1.symm hm)⟩, hm.symm⟩⟩
    · obtain ⟨U, hUo, hpU, hU_eq⟩ := hcover p hp2
      by_cases hrange : p.1.1 ∈ Set.range e₁
      · obtain ⟨m, hm⟩ := hrange
        refine ⟨Subtype.val ⁻¹' (U ×ˢ {e₂ m}ᶜ), by
          rintro _ ⟨h1, h2⟩ ⟨n, rfl⟩
          exact h2 (congrArg e₂ (he₁_inj ((hU_eq n h1).symm.trans hm.symm))),
          (hUo.prod isClosed_singleton.isOpen_compl).preimage continuous_subtype_val,
          ⟨hpU, fun he ↦ hp2 ⟨m, he.symm⟩⟩⟩
      · refine ⟨Subtype.val ⁻¹' (U ×ˢ Set.univ),
          by rintro _ ⟨h1, -⟩ ⟨n, rfl⟩; exact hrange ⟨n, (hU_eq n h1).symm⟩,
          (hUo.prod isOpen_univ).preimage continuous_subtype_val, ⟨hpU, trivial⟩⟩
  refine ⟨⟨hclosed, hopen⟩, isClosedCopyOfNat_iff_isClosed_discrete_countable_infinite.mpr
    ⟨hclosed, discreteTopology_iff_isOpen_singleton.mpr fun ⟨_, n, rfl⟩ ↦
      isOpen_induced_iff.mpr ⟨{⟨(e₁ n, e₂ n), hmem n⟩}, hcell_open n,
        by ext ⟨_, _⟩; simp [Subtype.ext_iff]⟩,
      Set.countable_range _,
      Set.infinite_range_of_injective fun m n h ↦ he₂_inj (Prod.mk.inj (Subtype.ext_iff.mp h)).2⟩⟩

/-- Natural numbers converge to `∞` in `OnePoint ℕ`. -/
theorem tendsto_coe_onePoint_nat :
    Tendsto (fun n : ℕ ↦ (n : OnePoint ℕ)) atTop (𝓝 (∞ : OnePoint ℕ)) :=
  (OnePoint.continuous_iff_from_nat (id : OnePoint ℕ → OnePoint ℕ)).mp continuous_id

/-- Any countable family of neighborhoods of `∞` in `OnePoint DiscreteOmega1` has a common
point distinct from `∞`. -/
theorem exists_ne_mem_iInter_nhds_onePoint_omega1
    (A : ℕ → Set (OnePoint DiscreteOmega1)) (hA : ∀ n, A n ∈ 𝓝 (∞ : OnePoint DiscreteOmega1)) :
    ∃ x : OnePoint DiscreteOmega1, x ≠ ∞ ∧ ∀ n, x ∈ A n := by
  have hcnt : ∀ n, {α : DiscreteOmega1 | (α : OnePoint DiscreteOmega1) ∉ A n}.Countable :=
    fun n ↦ by
      obtain ⟨U, hUA, hUo, hinfU⟩ := mem_nhds_iff.mp (hA n)
      have hsub : {α : DiscreteOmega1 | (α : OnePoint DiscreteOmega1) ∉ A n} ⊆
          ((↑) ⁻¹' U : Set DiscreteOmega1)ᶜ := fun α hα hαU ↦ hα (hUA hαU)
      exact (((OnePoint.isOpen_iff_of_mem hinfU).mp hUo).2).finite_of_discrete.countable.mono hsub
  obtain ⟨α, hα⟩ := DiscreteOmega1.exists_forall_lt_of_countable (Set.countable_iUnion hcnt)
  refine ⟨α, OnePoint.coe_ne_infty α, fun n ↦ ?_⟩
  by_contra hnot; exact lt_irrefl α (hα α (Set.mem_iUnion.mpr ⟨n, hnot⟩))

/-- Any countable family of neighborhoods of `OnePointLindelof.infty` in
`OnePointLindelof DiscreteOmega1` has a common point distinct from `OnePointLindelof.infty`. -/
theorem exists_ne_mem_iInter_nhds_onePointLindelof_omega1
    (A : ℕ → Set (OnePointLindelof DiscreteOmega1))
    (hA : ∀ n, A n ∈ 𝓝 (OnePointLindelof.infty : OnePointLindelof DiscreteOmega1)) :
    ∃ x : OnePointLindelof DiscreteOmega1, x ≠ OnePointLindelof.infty ∧ ∀ n, x ∈ A n := by
  have hcnt : ∀ n, {α : DiscreteOmega1 | OnePointLindelof.some α ∉ A n}.Countable := fun n ↦ by
    obtain ⟨U, hUA, hUo, hinfU⟩ := mem_nhds_iff.mp (hA n)
    have hsub : {α : DiscreteOmega1 | OnePointLindelof.some α ∉ A n} ⊆
        {α : DiscreteOmega1 | OnePointLindelof.some α ∉ U} := fun α hα hαU ↦ hα (hUA hαU)
    exact ((OnePointLindelof.isOpen_iff.mp hUo) hinfU).mono hsub
  obtain ⟨α, hα⟩ := DiscreteOmega1.exists_forall_lt_of_countable (Set.countable_iUnion hcnt)
  refine ⟨OnePointLindelof.some α, OnePointLindelof.some_ne_infty α, fun n ↦ ?_⟩
  by_contra hnot; exact lt_irrefl α (hα α (Set.mem_iUnion.mpr ⟨n, hnot⟩))

/-- Every continuous real-valued function on `OnePoint DiscreteOmega1` differs from `g ∞` at
only countably many ordinals. -/
theorem countable_ne_infty_of_continuous_onePoint (g : OnePoint DiscreteOmega1 → ℝ)
    (hg : Continuous g) : {α : DiscreteOmega1 | g α ≠ g ∞}.Countable := by
  have heq : {α : DiscreteOmega1 | g α ≠ g ∞} =
      ⋃ k : ℕ, {α : DiscreteOmega1 |
        (α : OnePoint DiscreteOmega1) ∉ g ⁻¹' Metric.ball (g ∞) (1 / ((k : ℝ) + 1))} := by
    ext α; simp only [mem_ofPred_eq, mem_iUnion, mem_preimage, Metric.mem_ball, not_lt]
    refine ⟨fun hne ↦ let ⟨k, hk⟩ := exists_nat_one_div_lt (dist_pos.mpr hne); ⟨k, hk.le⟩,
      fun ⟨k, hk⟩ heq_g ↦ ?_⟩
    rw [heq_g, dist_self] at hk; exact (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)).not_ge hk
  rw [heq]; refine Set.countable_iUnion fun k ↦ ?_
  have hUo : IsOpen (g ⁻¹' Metric.ball (g ∞) (1 / ((k : ℝ) + 1))) := Metric.isOpen_ball.preimage hg
  have hinf : ∞ ∈ g ⁻¹' Metric.ball (g ∞) (1 / ((k : ℝ) + 1)) := by
    rw [mem_preimage, Metric.mem_ball, dist_self]; positivity
  exact (((OnePoint.isOpen_iff_of_mem hinf).mp hUo).2).finite_of_discrete.countable

/-- A topological space containing a closed copy `R` of $\mathbb{N}$ whose closed copies of
$\mathbb{N}$ are never $C$-embedded cannot be realcompact. -/
theorem not_isRealcompactSpace_of_closedCopyOfNat {Z : Type*} [TopologicalSpace Z]
    {R : Set Z} (hR : IsClosedCopyOfNat R)
    (hno : ∀ N ⊆ R, IsClosedCopyOfNat N → ¬ IsCEmbedded N) : ¬ IsRealcompactSpace Z :=
  fun hreal ↦ by
    obtain ⟨hRc, ⟨e⟩⟩ := isClosedCopyOfNat_iff.mp hR
    have hncomp : ¬ IsCompact (closure R) := by
      rw [hRc.closure_eq, isCompact_iff_compactSpace]
      exact fun _ ↦ Set.infinite_univ e.compactSpace.isCompact_univ.finite_of_discrete
    obtain ⟨N, hNR, hNcopy, hNC⟩ :=
      exists_isClosedCopyOfNat_isCEmbedded_subset_of_not_isCompact_closure hreal hncomp
    exact hno N hNR hNcopy hNC

/-- A real sequence taking value `0` along an injective subsequence and `1` along another
injective subsequence cannot converge. -/
theorem not_tendsto_of_alternating_subseq {u : ℕ → ℝ} {r : ℝ} (hlim : Tendsto u atTop (𝓝 r))
    {s₀ s₁ : ℕ → ℕ} (hs₀ : Injective s₀) (hs₁ : Injective s₁)
    (h0 : ∀ k, u (s₀ k) = 0) (h1 : ∀ k, u (s₁ k) = 1) : False := by
  have ht0 : Tendsto s₀ atTop atTop := by
    simpa only [Nat.cofinite_eq_atTop] using hs₀.tendsto_cofinite
  have ht1 : Tendsto s₁ atTop atTop := by
    simpa only [Nat.cofinite_eq_atTop] using hs₁.tendsto_cofinite
  have hl0 : Tendsto (fun k ↦ u (s₀ k)) atTop (𝓝 0) := tendsto_const_nhds.congr fun k ↦ (h0 k).symm
  have hl1 : Tendsto (fun k ↦ u (s₁ k)) atTop (𝓝 1) := tendsto_const_nhds.congr fun k ↦ (h1 k).symm
  exact zero_ne_one
    ((tendsto_nhds_unique hl0 (hlim.comp ht0)).trans (tendsto_nhds_unique (hlim.comp ht1) hl1))

/-- A deleted corner plank `(X × Y) \ {(x_inf, y_inf)}` in $T_1$ spaces whose top and right
edges do not have separated neighborhoods is not normal. -/
theorem not_normalSpace_corner_plank {X Y : Type*} [TopologicalSpace X] [T1Space X]
    [TopologicalSpace Y] [T1Space Y] {x_inf : X} {y_inf : Y}
    {T R : Set {p : X × Y // p ≠ (x_inf, y_inf)}}
    (hT : ∀ p, p ∈ T ↔ p.1.1 ≠ x_inf ∧ p.1.2 = y_inf)
    (hR : ∀ p, p ∈ R ↔ p.1.1 = x_inf ∧ p.1.2 ≠ y_inf)
    (hsep : ¬ SeparatedNhds T R) : ¬ NormalSpace {p : X × Y // p ≠ (x_inf, y_inf)} := by
  have hT_eq : T = (fun p : {p : X × Y // p ≠ (x_inf, y_inf)} ↦ p.1.2) ⁻¹' {y_inf} :=
    Set.ext fun p ↦ (hT p).trans ⟨fun h ↦ h.2, fun h ↦ ⟨fun h1 ↦ p.2 (Prod.ext h1 h), h⟩⟩
  have hR_eq : R = (fun p : {p : X × Y // p ≠ (x_inf, y_inf)} ↦ p.1.1) ⁻¹' {x_inf} :=
    Set.ext fun p ↦ (hR p).trans ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun h2 ↦ p.2 (Prod.ext h h2)⟩⟩
  exact not_normalSpace_of_not_separatedNhds
    (hT_eq ▸ isClosed_singleton.preimage (continuous_snd.comp continuous_subtype_val))
    (hR_eq ▸ isClosed_singleton.preimage (continuous_fst.comp continuous_subtype_val))
    (Set.disjoint_left.mpr fun p h₁ h₂ ↦ ((hT p).mp h₁).1 ((hR p).mp h₂).1) hsep

/-- Homeomorphism between a subspace `S ⊆ P` and a discrete index space `D` isolated by open
coordinate fibers. -/
noncomputable def discreteEdgeHomeomorph {P Z D : Type*} [TopologicalSpace P]
    [TopologicalSpace Z] [TopologicalSpace D] [DiscreteTopology D] {S : Set P}
    (proj : P → Z) (hproj : Continuous proj) (emb : D → Z) (hemb_inj : Injective emb)
    (hemb_open : ∀ d, IsOpen {emb d}) (mkS : D → S) (hmk_proj : ∀ d, proj (mkS d).1 = emb d)
    (hsurj : ∀ p : S, ∃ d : D, emb d = proj p.1 ∧ mkS d = p) : S ≃ₜ D := by
  have : DiscreteTopology S := discreteTopology_iff_isOpen_singleton.mpr fun p ↦ by
    obtain ⟨d, hd, hmk⟩ := hsurj p
    refine isOpen_induced_iff.mpr ⟨proj ⁻¹' {emb d}, (hemb_open d).preimage hproj,
      Set.ext fun q ↦ ?_⟩
    simp only [mem_preimage, mem_singleton_iff]
    refine ⟨fun hq ↦ ?_, fun hq ↦ by rw [hq, hd]⟩
    obtain ⟨d', hd', hmk'⟩ := hsurj q
    exact hmk'.symm.trans ((congrArg mkS (hemb_inj (hd'.trans hq))).trans hmk)
  exact Equiv.toHomeomorphOfDiscrete
    { toFun := fun p ↦ (hsurj p).choose, invFun := mkS
      left_inv := fun p ↦ (hsurj p).choose_spec.2
      right_inv := fun d ↦ hemb_inj ((hsurj (mkS d)).choose_spec.1.trans (hmk_proj d)) }

end PlankHelpers

end Papers.arxiv_2211_16545
