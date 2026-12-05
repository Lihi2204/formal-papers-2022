module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chungan Ji, Dasheng Wei, "On the number of
   certain Galois extensions of local fields", arXiv:2207.06575,
   https://arxiv.org/abs/2207.06575. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06575.GroupSubgroups
public import Papers.arxiv_2207_06575.Notation

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Galois Closure Fiber Counting for Degree-3 and Degree-4 Extensions

This module formalizes the Galois-closure fiber counting argument of Section 2 (Lemma 3) in
Chungan Ji and Dasheng Wei, "On the number of certain Galois extensions of local fields"
(`arXiv:2207.06575v1`).

For any finite subextension `L` of `SeparableClosure F / F` of degree `n > 0`, its Galois closure
`K = normalClosure F L (SeparableClosure F)` is finite Galois over `F` and its Galois group
`Gal(K / F)` embeds as a transitive permutation group of degree `n` acting on the cosets of the
core-free index-`n` subgroup `Gal(K / L)`. When `n = 3` or `n = 4`, classifying transitive subgroups
of `S₃` and `S₄` places `K` into a disjoint union of `Ab(n)` and `M(G)` classes, and the fiber
over each `K` bijects with the set `coreFreeSubgroupsOfIndex Gal(K / F) n`.

## Main declarations

* `Papers.«arxiv-2207.06575».ncard_fiber_normalClosure_eq`: for any finite Galois subextension
  `K / F` inside `SeparableClosure F` and any `n : ℕ`, the set of degree-`n` subextensions `L`
  with Galois closure `K` has cardinality `(coreFreeSubgroupsOfIndex Gal(K / F) n).ncard`.
* `Papers.«arxiv-2207.06575».normalClosure_mem_three_of_mem_extensionSet`,
  `Papers.«arxiv-2207.06575».surjOn_normalClosure_extensionSet_three`: every degree-`3`
  extension of `F` has Galois closure in `Ab(3) ∪ M(S₃)`, and `normalClosure` maps `M(3)`
  surjectively onto `Ab(3) ∪ M(S₃)`.
* `Papers.«arxiv-2207.06575».normalClosure_mem_four_of_mem_extensionSet`,
  `Papers.«arxiv-2207.06575».surjOn_normalClosure_extensionSet_four`: every degree-`4`
  extension of `F` has Galois closure in `Ab(4) ∪ M(D₈) ∪ M(A₄) ∪ M(S₄)`, and `normalClosure`
  maps `M(4)` surjectively onto `Ab(4) ∪ M(D₈) ∪ M(A₄) ∪ M(S₄)`.
* `Papers.«arxiv-2207.06575».ncard_fiber_normalClosure_abelian`,
  `Papers.«arxiv-2207.06575».ncard_fiber_normalClosure_permThree`,
  `Papers.«arxiv-2207.06575».ncard_fiber_normalClosure_dihedralFour`,
  `Papers.«arxiv-2207.06575».ncard_fiber_normalClosure_alternatingFour`,
  `Papers.«arxiv-2207.06575».ncard_fiber_normalClosure_permFour`: exact fiber cardinalities `1`,
  `3`, `4`, `4`, `4` over `Ab(n)`, `M(S₃)`, `M(D₈)`, `M(A₄)`, `M(S₄)`.
* `Papers.«arxiv-2207.06575».extensionSet_three_card_eq`,
  `Papers.«arxiv-2207.06575».extensionSet_three_card_eq_of_padic`:
  `|M(3)| = |Ab(3)| + 3 ν(F, S₃)`.
* `Papers.«arxiv-2207.06575».extensionSet_four_card_eq`,
  `Papers.«arxiv-2207.06575».extensionSet_four_card_eq_of_padic`:
  `|M(4)| = |Ab(4)| + 4 ν(F, D₈) + 4 ν(F, A₄) + 4 ν(F, S₄)`.

## Source correspondence

* `main.tex`, Section 2 (`main.tex:164-184`, Lemma 3):
  - `surjOn_normalClosure_extensionSet_three`, `surjOn_normalClosure_extensionSet_four`
  - `ncard_fiber_normalClosure_abelian`, `ncard_fiber_normalClosure_permThree`,
    `ncard_fiber_normalClosure_dihedralFour`, `ncard_fiber_normalClosure_alternatingFour`,
    `ncard_fiber_normalClosure_permFour`
  - `extensionSet_three_card_eq`, `extensionSet_three_card_eq_of_padic`
  - `extensionSet_four_card_eq`, `extensionSet_four_card_eq_of_padic`
-/

public section

namespace Papers.arxiv_2207_06575

open ValuativeRel TauCeti IntermediateField

/-! ### 1. Galois closure embedding into `S_n` and fiber bijection -/

section FiberAndEmbedding

private lemma finite_galois_of_finiteDimensional {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [IsGalois F K] : Finite Gal(K/F) :=
  Nat.finite_of_card_ne_zero (by rw [IsGalois.card_aut_eq_finrank]; exact Module.finrank_pos.ne')

private lemma normalClosure_finiteDimensional_and_isGalois {F : Type*} [Field F] {n : ℕ}
    (hn : 0 < n) {L : IntermediateField F (SeparableClosure F)} (hL : L ∈ extensionSet F n) :
    FiniteDimensional F (normalClosure F L (SeparableClosure F)) ∧
      IsGalois F (normalClosure F L (SeparableClosure F)) := by
  have hfinL : FiniteDimensional F L :=
    Module.finite_of_finrank_pos (hn.trans_eq (mem_extensionSet_iff.mp hL).symm)
  exact isGalois_normalClosure L

private lemma nonempty_transitive_perm_subgroup_of_extensionSet {F : Type*} [Field F] {n : ℕ}
    (hn : 0 < n) {L : IntermediateField F (SeparableClosure F)} (hL : L ∈ extensionSet F n) :
    ∃ (G : Subgroup (Equiv.Perm (Fin n))),
      MulAction.IsPretransitive G (Fin n) ∧
        Nonempty (Gal(normalClosure F L (SeparableClosure F)/F) ≃* G) := by
  let K := normalClosure F L (SeparableClosure F)
  obtain ⟨hfinK, hgalK⟩ := normalClosure_finiteDimensional_and_isGalois hn hL
  have hfinGal : Finite Gal(K/F) := finite_galois_of_finiteDimensional
  let hLK : L ≤ K := le_normalClosure L
  let L_K : IntermediateField F K := restrict hLK
  let H : Subgroup Gal(K/F) := L_K.fixingSubgroup
  have hidx : H.index = n := by
    have h1 : Module.finrank F L_K = H.index := finrank_eq_fixingSubgroup_index K L_K
    have h2 : Module.finrank F L_K = Module.finrank F L :=
      (restrictAlgEquiv hLK).toLinearEquiv.finrank_eq.symm
    rw [← h1, h2, mem_extensionSet_iff.mp hL]
  have hcore : H.normalCore = ⊥ :=
    (normalClosure_eq_iff_normalCore_eq_bot hLK).mp rfl
  have hcard_quot : Nat.card (Gal(K/F) ⧸ H) = n := by
    rw [← Subgroup.index_eq_card, hidx]
  let e : (Gal(K/F) ⧸ H) ≃ Fin n := Finite.equivFinOfCardEq hcard_quot
  let φ₀ : Gal(K/F) →* Equiv.Perm (Gal(K/F) ⧸ H) := MulAction.toPermHom Gal(K/F) (Gal(K/F) ⧸ H)
  let ePerm : Equiv.Perm (Gal(K/F) ⧸ H) ≃* Equiv.Perm (Fin n) := Equiv.permCongrHom e
  let φ : Gal(K/F) →* Equiv.Perm (Fin n) := ePerm.toMonoidHom.comp φ₀
  have hinj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro g hg
    rw [MonoidHom.mem_ker] at hg
    have hφ₀ : φ₀ g = 1 := ePerm.injective (by simpa [φ] using hg)
    have hgker : g ∈ φ₀.ker := hφ₀
    rwa [← Subgroup.normalCore_eq_ker, hcore] at hgker
  refine ⟨φ.range, ⟨fun x y ↦ ?_⟩, ⟨MonoidHom.ofInjective hinj⟩⟩
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq Gal(K/F) (e.symm x) (e.symm y)
  refine ⟨⟨φ g, g, rfl⟩, ?_⟩
  change e (g • e.symm x) = y
  rw [hg, e.apply_symm_apply]

private lemma isAbelianGalois_of_isMulCommutative {F K : Type*} [Field F] [Field K] [Algebra F K]
    [IsGalois F K] (hcomm : IsMulCommutative Gal(K/F)) : IsAbelianGalois F K :=
  ⟨⟩

/-- For any finite Galois subextension `K` of `SeparableClosure F / F`, the fiber of
`normalClosure F · (SeparableClosure F)` over `K` inside `extensionSet F n` has the same
cardinality as `coreFreeSubgroupsOfIndex Gal(K / F) n`. -/
theorem ncard_fiber_normalClosure_eq {F : Type*} [Field F]
    (K : IntermediateField F (SeparableClosure F)) [FiniteDimensional F K] [IsGalois F K]
    (n : ℕ) :
    {L ∈ extensionSet F n | normalClosure F L (SeparableClosure F) = K}.ncard =
      (coreFreeSubgroupsOfIndex Gal(K/F) n).ncard := by
  refine Set.ncard_congr
    (fun L hL ↦ (restrict (le_of_le_of_eq (le_normalClosure L) hL.2) :
      IntermediateField F K).fixingSubgroup)
    ?_ ?_ ?_
  · rintro L ⟨hLn, hLKeq⟩
    have hLK : L ≤ K := hLKeq ▸ le_normalClosure L
    have hidx : (restrict hLK).fixingSubgroup.index = n := by
      rw [← finrank_eq_fixingSubgroup_index K (restrict hLK),
        (restrictAlgEquiv hLK).toLinearEquiv.finrank_eq.symm, mem_extensionSet_iff.mp hLn]
    have hcore : (restrict hLK).fixingSubgroup.normalCore = ⊥ :=
      (normalClosure_eq_iff_normalCore_eq_bot hLK).mp hLKeq
    exact ⟨hidx, hcore⟩
  · rintro L₁ L₂ ⟨_, hL₁⟩ ⟨_, hL₂⟩ hsub
    have hle₁ : L₁ ≤ K := hL₁ ▸ le_normalClosure L₁
    have hle₂ : L₂ ≤ K := hL₂ ▸ le_normalClosure L₂
    have hfix := congrArg fixedField hsub
    rw [IsGalois.fixedField_fixingSubgroup, IsGalois.fixedField_fixingSubgroup] at hfix
    have hlift := congrArg (lift (F := K)) hfix
    simpa only [lift_restrict] using hlift
  · rintro H ⟨hidx, hcore⟩
    let L_K := fixedField H
    let L := lift L_K
    have hLK : L ≤ K := lift_le L_K
    have hL_K_eq : restrict hLK = L_K := by
      apply lift_injective K
      exact lift_restrict hLK
    have hfix_L : (restrict hLK).fixingSubgroup = H := by
      rw [hL_K_eq, fixingSubgroup_fixedField]
    have hdeg : L ∈ extensionSet F n := by
      rw [mem_extensionSet_iff, (liftAlgEquiv L_K).toLinearEquiv.finrank_eq.symm,
        finrank_eq_fixingSubgroup_index K L_K, fixingSubgroup_fixedField, hidx]
    have hnorm : normalClosure F L (SeparableClosure F) = K :=
      (normalClosure_eq_iff_normalCore_eq_bot hLK).mpr (by rw [hfix_L, hcore])
    exact ⟨L, ⟨hdeg, hnorm⟩, hfix_L⟩

end FiberAndEmbedding

/-! ### 2. Classification of Galois closures for degrees 3 and 4 -/

section ClosureClassification

/-- Every degree-`3` subextension of `SeparableClosure F / F` has Galois closure belonging to
`Ab(3) ∪ M(S₃)`. -/
theorem normalClosure_mem_three_of_mem_extensionSet {F : Type*} [Field F]
    {L : IntermediateField F (SeparableClosure F)} (hL : L ∈ extensionSet F 3) :
    normalClosure F L (SeparableClosure F) ∈
      abelianExtensionSet F 3 ∪ galoisExtensionSet F (Equiv.Perm (Fin 3)) := by
  let K := normalClosure F L (SeparableClosure F)
  obtain ⟨hfinK, hgalK⟩ := normalClosure_finiteDimensional_and_isGalois (by decide) hL
  obtain ⟨G, _, ⟨eG⟩⟩ := nonempty_transitive_perm_subgroup_of_extensionSet (by decide) hL
  rcases transitive_perm_three_cases G with ⟨hcommG, hcardG, _⟩ | ⟨⟨eS3⟩, _⟩
  · left
    have hcommK : IsMulCommutative Gal(K/F) :=
      ⟨⟨fun x y ↦ eG.injective (by simpa [map_mul] using hcommG.is_comm.comm (eG x) (eG y))⟩⟩
    have hdegK : Module.finrank F K = 3 := by
      rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr eG.toEquiv, hcardG]
    exact ⟨hdegK, isAbelianGalois_of_isMulCommutative hcommK⟩
  · right
    exact ⟨hgalK, ⟨eG.trans eS3⟩⟩

/-- Every degree-`4` subextension of `SeparableClosure F / F` has Galois closure belonging to
`Ab(4) ∪ M(D₈) ∪ M(A₄) ∪ M(S₄)`. -/
theorem normalClosure_mem_four_of_mem_extensionSet {F : Type*} [Field F]
    {L : IntermediateField F (SeparableClosure F)} (hL : L ∈ extensionSet F 4) :
    normalClosure F L (SeparableClosure F) ∈
      abelianExtensionSet F 4 ∪ galoisExtensionSet F (DihedralGroup 4) ∪
        galoisExtensionSet F (alternatingGroup (Fin 4)) ∪
        galoisExtensionSet F (Equiv.Perm (Fin 4)) := by
  let K := normalClosure F L (SeparableClosure F)
  obtain ⟨hfinK, hgalK⟩ := normalClosure_finiteDimensional_and_isGalois (by decide) hL
  obtain ⟨G, _, ⟨eG⟩⟩ := nonempty_transitive_perm_subgroup_of_extensionSet (by decide) hL
  rcases transitive_perm_four_cases G with
    ⟨hcommG, hcardG, _⟩ | ⟨⟨eD8⟩, _⟩ | ⟨⟨eA4⟩, _⟩ | ⟨⟨eS4⟩, _⟩
  · left; left; left
    have hcommK : IsMulCommutative Gal(K/F) :=
      ⟨⟨fun x y ↦ eG.injective (by simpa [map_mul] using hcommG.is_comm.comm (eG x) (eG y))⟩⟩
    have hdegK : Module.finrank F K = 4 := by
      rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr eG.toEquiv, hcardG]
    exact ⟨hdegK, isAbelianGalois_of_isMulCommutative hcommK⟩
  · left; left; right
    exact ⟨hgalK, ⟨eG.trans eD8⟩⟩
  · left; right
    exact ⟨hgalK, ⟨eG.trans eA4⟩⟩
  · right
    exact ⟨hgalK, ⟨eG.trans eS4⟩⟩

end ClosureClassification

/-! ### 3. Disjointness and fiber summation lemmas -/

section DisjointnessAndFibers

private lemma disjoint_abelian_galois {F : Type*} [Field F] {G : Type*} [Group G] (n : ℕ)
    (hnot : ¬ IsMulCommutative G) :
    Disjoint (abelianExtensionSet F n) (galoisExtensionSet F G) := by
  rw [Set.disjoint_left]
  rintro K ⟨_, hab⟩ ⟨_, ⟨e⟩⟩
  have _ : IsAbelianGalois F K := hab
  have hcommK : IsMulCommutative Gal(K/F) := inferInstance
  have hcommG : IsMulCommutative G :=
    ⟨⟨fun a b ↦ by
      simpa [map_mul] using congrArg e (hcommK.is_comm.comm (e.symm a) (e.symm b))⟩⟩
  exact hnot hcommG

private lemma disjoint_galois_of_not_mulEquiv {F : Type*} [Field F] {G H : Type*} [Group G]
    [Group H] (hnot : ¬ Nonempty (G ≃* H)) :
    Disjoint (galoisExtensionSet F G) (galoisExtensionSet F H) := by
  rw [Set.disjoint_left]
  rintro K ⟨_, ⟨e1⟩⟩ ⟨_, ⟨e2⟩⟩
  exact hnot ⟨e1.symm.trans e2⟩

private lemma set_ncard_eq_sum_fiberwise {α β : Type*} {s : Set α} {t : Set β}
    (hs : s.Finite) (ht : t.Finite) (f : α → β) (hf : ∀ a ∈ s, f a ∈ t) :
    s.ncard = ∑ b ∈ ht.toFinset, {a ∈ s | f a = b}.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card s hs]
  have hmaps : ∀ a ∈ hs.toFinset, f a ∈ ht.toFinset := fun a ha ↦
    (ht.mem_toFinset).mpr (hf a ((hs.mem_toFinset).mp ha))
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hfib_fin : {a ∈ s | f a = b}.Finite := hs.subset fun _ hx ↦ hx.1
  rw [Set.ncard_eq_toFinset_card _ hfib_fin]
  congr 1
  ext a
  simp [hs.mem_toFinset, hfib_fin.mem_toFinset]

/-- For any degree-`n` abelian Galois subextension `K ∈ abelianExtensionSet F n` with `0 < n`, the
fiber of `normalClosure F · (SeparableClosure F)` over `K` inside `extensionSet F n` has
cardinality `1`. -/
theorem ncard_fiber_normalClosure_abelian {F : Type*} [Field F] {n : ℕ} (hn : 0 < n)
    {K : IntermediateField F (SeparableClosure F)} (hK : K ∈ abelianExtensionSet F n) :
    {L ∈ extensionSet F n | normalClosure F L (SeparableClosure F) = K}.ncard = 1 := by
  obtain ⟨hdeg, hab⟩ := hK
  have _ : IsAbelianGalois F K := hab
  have _ : FiniteDimensional F K := Module.finite_of_finrank_pos (hn.trans_eq hdeg.symm)
  have _ : Finite Gal(K/F) := finite_galois_of_finiteDimensional
  have hcard : Nat.card Gal(K/F) = n := by rw [IsGalois.card_aut_eq_finrank, hdeg]
  rw [ncard_fiber_normalClosure_eq K n, ncard_coreFreeSubgroupsOfIndex_of_card_eq hcard]

private lemma subset_image_normalClosure_abelian {F : Type*} [Field F] (n : ℕ) :
    abelianExtensionSet F n ⊆
      (fun (L : IntermediateField F (SeparableClosure F)) ↦
        normalClosure F L (SeparableClosure F)) '' extensionSet F n := by
  rintro K ⟨hdeg, hab⟩
  have _ : IsAbelianGalois F K := hab
  exact ⟨K, hdeg, le_antisymm (normalClosure_le_of_le le_rfl) (le_normalClosure K)⟩

private lemma subset_image_normalClosure_of_ncard_ne_zero {F : Type*} [Field F]
    {G : Type*} [Group G] [Finite G] {n c : ℕ} (hc : c ≠ 0)
    (hcard : ∀ K : IntermediateField F (SeparableClosure F),
      K ∈ galoisExtensionSet F G → (coreFreeSubgroupsOfIndex Gal(K/F) n).ncard = c) :
    galoisExtensionSet F G ⊆
      (fun (L : IntermediateField F (SeparableClosure F)) ↦
        normalClosure F L (SeparableClosure F)) '' extensionSet F n := by
  intro K hK
  have _ : FiniteDimensional F K := finiteDimensional_of_mem_galoisExtensionSet hK
  have _ : IsGalois F K := hK.1
  have hne : (coreFreeSubgroupsOfIndex Gal(K/F) n).Nonempty :=
    Set.nonempty_of_ncard_ne_zero ((hcard K hK).symm ▸ hc)
  obtain ⟨H, hidx, hcore⟩ := hne
  let L_K := fixedField H
  let L := lift L_K
  have hLK : L ≤ K := lift_le L_K
  have hL_K_eq : restrict hLK = L_K := lift_injective K (lift_restrict hLK)
  have hfix_L : (restrict hLK).fixingSubgroup = H := by
    rw [hL_K_eq, fixingSubgroup_fixedField]
  have hdeg : L ∈ extensionSet F n := by
    rw [mem_extensionSet_iff, (liftAlgEquiv L_K).toLinearEquiv.finrank_eq.symm,
      finrank_eq_fixingSubgroup_index K L_K, fixingSubgroup_fixedField, hidx]
  have hnorm : normalClosure F L (SeparableClosure F) = K :=
    (normalClosure_eq_iff_normalCore_eq_bot hLK).mpr (by rw [hfix_L, hcore])
  exact ⟨L, hdeg, hnorm⟩

private lemma ncard_fiber_of_mem_galoisExtensionSet {F : Type*} [Field F]
    {G : Type*} [Group G] [Finite G] {n c : ℕ}
    (hcard : ∀ (K : IntermediateField F (SeparableClosure F)),
      K ∈ galoisExtensionSet F G → (coreFreeSubgroupsOfIndex Gal(K/F) n).ncard = c)
    {K : IntermediateField F (SeparableClosure F)} (hK : K ∈ galoisExtensionSet F G) :
    {L ∈ extensionSet F n | normalClosure F L (SeparableClosure F) = K}.ncard = c := by
  have _ : FiniteDimensional F K := finiteDimensional_of_mem_galoisExtensionSet hK
  have _ : IsGalois F K := hK.1
  rw [ncard_fiber_normalClosure_eq K n, hcard K hK]

private lemma sum_ncard_fiber_const {F : Type*} [Field F] {G : Type*} [Group G] [Finite G]
    {n c : ℕ} (hfin : (galoisExtensionSet F G).Finite)
    (hcard : ∀ (K : IntermediateField F (SeparableClosure F)),
      K ∈ galoisExtensionSet F G → (coreFreeSubgroupsOfIndex Gal(K/F) n).ncard = c) :
    ∑ K ∈ hfin.toFinset,
        {L ∈ extensionSet F n | normalClosure F L (SeparableClosure F) = K}.ncard =
      c * galoisExtensionCount F G := by
  calc
    ∑ K ∈ hfin.toFinset,
          {L ∈ extensionSet F n | normalClosure F L (SeparableClosure F) = K}.ncard =
        ∑ _K ∈ hfin.toFinset, c := by
      refine Finset.sum_congr rfl fun K hK ↦ ?_
      exact ncard_fiber_of_mem_galoisExtensionSet hcard ((hfin.mem_toFinset).mp hK)
    _ = c * hfin.toFinset.card := by simp [mul_comm]
    _ = c * galoisExtensionCount F G := by
      rw [galoisExtensionCount_def, Set.ncard_eq_toFinset_card _ hfin]

end DisjointnessAndFibers

/-! ### 4. Main counting identities -/

section MainCounting

private lemma card_coreFree_permThree {F : Type*} [Field F]
    (K : IntermediateField F (SeparableClosure F))
    (hK : K ∈ galoisExtensionSet F (Equiv.Perm (Fin 3))) :
    (coreFreeSubgroupsOfIndex Gal(K/F) 3).ncard = 3 := by
  obtain ⟨_, ⟨e⟩⟩ := hK
  exact ncard_coreFreeSubgroupsOfIndex_of_mulEquiv_perm_three e

private lemma card_coreFree_dihedralFour {F : Type*} [Field F]
    (K : IntermediateField F (SeparableClosure F))
    (hK : K ∈ galoisExtensionSet F (DihedralGroup 4)) :
    (coreFreeSubgroupsOfIndex Gal(K/F) 4).ncard = 4 := by
  obtain ⟨_, ⟨e⟩⟩ := hK
  exact ncard_coreFreeSubgroupsOfIndex_of_mulEquiv_dihedralFour e

private lemma card_coreFree_alternatingFour {F : Type*} [Field F]
    (K : IntermediateField F (SeparableClosure F))
    (hK : K ∈ galoisExtensionSet F (alternatingGroup (Fin 4))) :
    (coreFreeSubgroupsOfIndex Gal(K/F) 4).ncard = 4 := by
  obtain ⟨_, ⟨e⟩⟩ := hK
  exact ncard_coreFreeSubgroupsOfIndex_of_mulEquiv_alternatingFour e

private lemma card_coreFree_permFour {F : Type*} [Field F]
    (K : IntermediateField F (SeparableClosure F))
    (hK : K ∈ galoisExtensionSet F (Equiv.Perm (Fin 4))) :
    (coreFreeSubgroupsOfIndex Gal(K/F) 4).ncard = 4 := by
  obtain ⟨_, ⟨e⟩⟩ := hK
  exact ncard_coreFreeSubgroupsOfIndex_of_mulEquiv_permFour e

/-- For any `S₃`-Galois subextension `K ∈ galoisExtensionSet F (Equiv.Perm (Fin 3))`, the fiber of
`normalClosure F · (SeparableClosure F)` over `K` inside `extensionSet F 3` has cardinality `3`. -/
theorem ncard_fiber_normalClosure_permThree {F : Type*} [Field F]
    {K : IntermediateField F (SeparableClosure F)}
    (hK : K ∈ galoisExtensionSet F (Equiv.Perm (Fin 3))) :
    {L ∈ extensionSet F 3 | normalClosure F L (SeparableClosure F) = K}.ncard = 3 :=
  ncard_fiber_of_mem_galoisExtensionSet card_coreFree_permThree hK

/-- For any `D₈`-Galois subextension `K ∈ galoisExtensionSet F (DihedralGroup 4)`, the fiber of
`normalClosure F · (SeparableClosure F)` over `K` inside `extensionSet F 4` has cardinality `4`. -/
theorem ncard_fiber_normalClosure_dihedralFour {F : Type*} [Field F]
    {K : IntermediateField F (SeparableClosure F)}
    (hK : K ∈ galoisExtensionSet F (DihedralGroup 4)) :
    {L ∈ extensionSet F 4 | normalClosure F L (SeparableClosure F) = K}.ncard = 4 :=
  ncard_fiber_of_mem_galoisExtensionSet card_coreFree_dihedralFour hK

/-- For any `A₄`-Galois subextension `K ∈ galoisExtensionSet F (alternatingGroup (Fin 4))`, the
fiber of `normalClosure F · (SeparableClosure F)` over `K` inside `extensionSet F 4` has
cardinality `4`. -/
theorem ncard_fiber_normalClosure_alternatingFour {F : Type*} [Field F]
    {K : IntermediateField F (SeparableClosure F)}
    (hK : K ∈ galoisExtensionSet F (alternatingGroup (Fin 4))) :
    {L ∈ extensionSet F 4 | normalClosure F L (SeparableClosure F) = K}.ncard = 4 :=
  ncard_fiber_of_mem_galoisExtensionSet card_coreFree_alternatingFour hK

/-- For any `S₄`-Galois subextension `K ∈ galoisExtensionSet F (Equiv.Perm (Fin 4))`, the fiber of
`normalClosure F · (SeparableClosure F)` over `K` inside `extensionSet F 4` has cardinality `4`. -/
theorem ncard_fiber_normalClosure_permFour {F : Type*} [Field F]
    {K : IntermediateField F (SeparableClosure F)}
    (hK : K ∈ galoisExtensionSet F (Equiv.Perm (Fin 4))) :
    {L ∈ extensionSet F 4 | normalClosure F L (SeparableClosure F) = K}.ncard = 4 :=
  ncard_fiber_of_mem_galoisExtensionSet card_coreFree_permFour hK

/-- Taking Galois closures maps `extensionSet F 3` surjectively onto
`abelianExtensionSet F 3 ∪ galoisExtensionSet F (Equiv.Perm (Fin 3))`. -/
theorem surjOn_normalClosure_extensionSet_three (F : Type*) [Field F] :
    Set.SurjOn
      (fun L : IntermediateField F (SeparableClosure F) ↦ normalClosure F L (SeparableClosure F))
      (extensionSet F 3)
      (abelianExtensionSet F 3 ∪ galoisExtensionSet F (Equiv.Perm (Fin 3))) :=
  Set.union_subset (subset_image_normalClosure_abelian 3)
    (subset_image_normalClosure_of_ncard_ne_zero (by decide) card_coreFree_permThree)

/-- Taking Galois closures maps `extensionSet F 4` surjectively onto
`abelianExtensionSet F 4 ∪ galoisExtensionSet F (DihedralGroup 4) ∪
galoisExtensionSet F (alternatingGroup (Fin 4)) ∪ galoisExtensionSet F (Equiv.Perm (Fin 4))`. -/
theorem surjOn_normalClosure_extensionSet_four (F : Type*) [Field F] :
    Set.SurjOn
      (fun L : IntermediateField F (SeparableClosure F) ↦ normalClosure F L (SeparableClosure F))
      (extensionSet F 4)
      (abelianExtensionSet F 4 ∪ galoisExtensionSet F (DihedralGroup 4) ∪
        galoisExtensionSet F (alternatingGroup (Fin 4)) ∪
        galoisExtensionSet F (Equiv.Perm (Fin 4))) :=
  Set.union_subset
    (Set.union_subset
      (Set.union_subset (subset_image_normalClosure_abelian 4)
        (subset_image_normalClosure_of_ncard_ne_zero (by decide) card_coreFree_dihedralFour))
      (subset_image_normalClosure_of_ncard_ne_zero (by decide) card_coreFree_alternatingFour))
    (subset_image_normalClosure_of_ncard_ne_zero (by decide) card_coreFree_permFour)

/-- Degree-3 Galois closure counting identity: for a nonarchimedean local field `F` with
`(3 : F) ≠ 0`, `|M(3)| = |Ab(3)| + 3 * ν(F, S₃)`. -/
theorem extensionSet_three_card_eq
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (h3 : (3 : F) ≠ 0) :
    (extensionSet F 3).ncard =
      (abelianExtensionSet F 3).ncard + 3 * galoisExtensionCount F (Equiv.Perm (Fin 3)) := by
  classical
  have hfin_ext : (extensionSet F 3).Finite := finite_extensionSet F (by decide) h3
  have hfin_ab : (abelianExtensionSet F 3).Finite := finite_abelianExtensionSet F (by decide) h3
  have hfin_S3 : (galoisExtensionSet F (Equiv.Perm (Fin 3))).Finite :=
    (hfin_ext.image _).subset
      (subset_image_normalClosure_of_ncard_ne_zero (by decide) card_coreFree_permThree)
  let T := abelianExtensionSet F 3 ∪ galoisExtensionSet F (Equiv.Perm (Fin 3))
  have hfin_T : T.Finite := hfin_ab.union hfin_S3
  have hsum := set_ncard_eq_sum_fiberwise hfin_ext hfin_T
    (fun L ↦ normalClosure F L (SeparableClosure F))
    (fun _ hL ↦ normalClosure_mem_three_of_mem_extensionSet hL)
  have hdisj : Disjoint hfin_ab.toFinset hfin_S3.toFinset := by
    rw [Finset.disjoint_left]
    intro K h1 h2
    rw [Set.Finite.mem_toFinset] at h1 h2
    exact Set.disjoint_left.mp
      (disjoint_abelian_galois 3 not_isMulCommutative_permThree) h1 h2
  have htoFinset : hfin_T.toFinset = hfin_ab.toFinset ∪ hfin_S3.toFinset := by
    ext K
    simp [T]
  rw [hsum, htoFinset, Finset.sum_union hdisj]
  have hsum_ab :
      ∑ K ∈ hfin_ab.toFinset,
          {L ∈ extensionSet F 3 | normalClosure F L (SeparableClosure F) = K}.ncard =
        (abelianExtensionSet F 3).ncard := by
    calc
      ∑ K ∈ hfin_ab.toFinset,
            {L ∈ extensionSet F 3 | normalClosure F L (SeparableClosure F) = K}.ncard =
          ∑ _K ∈ hfin_ab.toFinset, 1 := by
        refine Finset.sum_congr rfl fun K hK ↦ ?_
        exact ncard_fiber_normalClosure_abelian (by decide) ((hfin_ab.mem_toFinset).mp hK)
      _ = hfin_ab.toFinset.card := by simp
      _ = (abelianExtensionSet F 3).ncard := (Set.ncard_eq_toFinset_card _ hfin_ab).symm
  rw [hsum_ab, sum_ncard_fiber_const hfin_S3 card_coreFree_permThree]

/-- Degree-3 Galois closure counting identity (`p`-adic case): for any finite extension
`F / ℚ_[p]`, `|M(3)| = |Ab(3)| + 3 * ν(F, S₃)`. -/
theorem extensionSet_three_card_eq_of_padic
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (p : ℕ) [Fact p.Prime] [FinitePadicExtension F p] :
    (extensionSet F 3).ncard =
      (abelianExtensionSet F 3).ncard + 3 * galoisExtensionCount F (Equiv.Perm (Fin 3)) := by
  have _ : CharZero F := FinitePadicExtension.charZero F p
  exact extensionSet_three_card_eq F (by norm_num)

/-- Degree-4 Galois closure counting identity: for a nonarchimedean local field `F` with
`(4 : F) ≠ 0`, `|M(4)| = |Ab(4)| + 4 * ν(F, D₈) + 4 * ν(F, A₄) + 4 * ν(F, S₄)`. -/
theorem extensionSet_four_card_eq
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (h4 : (4 : F) ≠ 0) :
    (extensionSet F 4).ncard =
      (abelianExtensionSet F 4).ncard +
        4 * galoisExtensionCount F (DihedralGroup 4) +
        4 * galoisExtensionCount F (alternatingGroup (Fin 4)) +
        4 * galoisExtensionCount F (Equiv.Perm (Fin 4)) := by
  classical
  have hfin_ext : (extensionSet F 4).Finite := finite_extensionSet F (by decide) h4
  have hfin_ab : (abelianExtensionSet F 4).Finite := finite_abelianExtensionSet F (by decide) h4
  have hfin_D8 : (galoisExtensionSet F (DihedralGroup 4)).Finite :=
    (hfin_ext.image _).subset
      (subset_image_normalClosure_of_ncard_ne_zero (by decide) card_coreFree_dihedralFour)
  have hfin_A4 : (galoisExtensionSet F (alternatingGroup (Fin 4))).Finite :=
    (hfin_ext.image _).subset
      (subset_image_normalClosure_of_ncard_ne_zero (by decide) card_coreFree_alternatingFour)
  have hfin_S4 : (galoisExtensionSet F (Equiv.Perm (Fin 4))).Finite :=
    (hfin_ext.image _).subset
      (subset_image_normalClosure_of_ncard_ne_zero (by decide) card_coreFree_permFour)
  let T12 := abelianExtensionSet F 4 ∪ galoisExtensionSet F (DihedralGroup 4)
  let T123 := T12 ∪ galoisExtensionSet F (alternatingGroup (Fin 4))
  let T := T123 ∪ galoisExtensionSet F (Equiv.Perm (Fin 4))
  have hfin_12 : T12.Finite := hfin_ab.union hfin_D8
  have hfin_123 : T123.Finite := hfin_12.union hfin_A4
  have hfin_T : T.Finite := hfin_123.union hfin_S4
  have hsum := set_ncard_eq_sum_fiberwise hfin_ext hfin_T
    (fun L ↦ normalClosure F L (SeparableClosure F))
    (fun _ hL ↦ normalClosure_mem_four_of_mem_extensionSet hL)
  have hdisj_ab_D8 : Disjoint (abelianExtensionSet F 4) (galoisExtensionSet F (DihedralGroup 4)) :=
    disjoint_abelian_galois 4 not_isMulCommutative_dihedralFour
  have hdisj_ab_A4 :
      Disjoint (abelianExtensionSet F 4) (galoisExtensionSet F (alternatingGroup (Fin 4))) :=
    disjoint_abelian_galois 4 not_isMulCommutative_alternatingFour
  have hdisj_ab_S4 :
      Disjoint (abelianExtensionSet F 4) (galoisExtensionSet F (Equiv.Perm (Fin 4))) :=
    disjoint_abelian_galois 4 not_isMulCommutative_permFour
  have hdisj_D8_A4 :
      Disjoint (galoisExtensionSet F (DihedralGroup 4))
        (galoisExtensionSet F (alternatingGroup (Fin 4))) :=
    disjoint_galois_of_not_mulEquiv not_nonempty_mulEquiv_dihedralFour_alternatingFour
  have hdisj_D8_S4 :
      Disjoint (galoisExtensionSet F (DihedralGroup 4))
        (galoisExtensionSet F (Equiv.Perm (Fin 4))) :=
    disjoint_galois_of_not_mulEquiv not_nonempty_mulEquiv_dihedralFour_permFour
  have hdisj_A4_S4 :
      Disjoint (galoisExtensionSet F (alternatingGroup (Fin 4)))
        (galoisExtensionSet F (Equiv.Perm (Fin 4))) :=
    disjoint_galois_of_not_mulEquiv not_nonempty_mulEquiv_alternatingFour_permFour
  have hdisj1 : Disjoint hfin_ab.toFinset hfin_D8.toFinset := by
    rw [Finset.disjoint_left]
    intro K h1 h2
    exact Set.disjoint_left.mp hdisj_ab_D8
      ((hfin_ab.mem_toFinset).mp h1) ((hfin_D8.mem_toFinset).mp h2)
  have hdisj2 : Disjoint hfin_12.toFinset hfin_A4.toFinset := by
    rw [Finset.disjoint_left]
    intro K h1 h2
    have h1' : K ∈ T12 := (hfin_12.mem_toFinset).mp h1
    have h2' : K ∈ galoisExtensionSet F (alternatingGroup (Fin 4)) := (hfin_A4.mem_toFinset).mp h2
    rcases h1' with hK | hK
    · exact Set.disjoint_left.mp hdisj_ab_A4 hK h2'
    · exact Set.disjoint_left.mp hdisj_D8_A4 hK h2'
  have hdisj3 : Disjoint hfin_123.toFinset hfin_S4.toFinset := by
    rw [Finset.disjoint_left]
    intro K h1 h2
    have h1' : K ∈ T123 := (hfin_123.mem_toFinset).mp h1
    have h2' : K ∈ galoisExtensionSet F (Equiv.Perm (Fin 4)) := (hfin_S4.mem_toFinset).mp h2
    rcases h1' with (hK | hK) | hK
    · exact Set.disjoint_left.mp hdisj_ab_S4 hK h2'
    · exact Set.disjoint_left.mp hdisj_D8_S4 hK h2'
    · exact Set.disjoint_left.mp hdisj_A4_S4 hK h2'
  have htf12 : hfin_12.toFinset = hfin_ab.toFinset ∪ hfin_D8.toFinset := by
    ext K; simp [T12]
  have htf123 : hfin_123.toFinset = hfin_12.toFinset ∪ hfin_A4.toFinset := by
    ext K; simp [T123]
  have htf : hfin_T.toFinset = hfin_123.toFinset ∪ hfin_S4.toFinset := by
    ext K; simp [T]
  rw [hsum, htf, Finset.sum_union hdisj3, htf123, Finset.sum_union hdisj2,
    htf12, Finset.sum_union hdisj1]
  have hsum_ab :
      ∑ K ∈ hfin_ab.toFinset,
          {L ∈ extensionSet F 4 | normalClosure F L (SeparableClosure F) = K}.ncard =
        (abelianExtensionSet F 4).ncard := by
    calc
      ∑ K ∈ hfin_ab.toFinset,
            {L ∈ extensionSet F 4 | normalClosure F L (SeparableClosure F) = K}.ncard =
          ∑ _K ∈ hfin_ab.toFinset, 1 := by
        refine Finset.sum_congr rfl fun K hK ↦ ?_
        exact ncard_fiber_normalClosure_abelian (by decide) ((hfin_ab.mem_toFinset).mp hK)
      _ = hfin_ab.toFinset.card := by simp
      _ = (abelianExtensionSet F 4).ncard := (Set.ncard_eq_toFinset_card _ hfin_ab).symm
  rw [hsum_ab, sum_ncard_fiber_const hfin_D8 card_coreFree_dihedralFour,
    sum_ncard_fiber_const hfin_A4 card_coreFree_alternatingFour,
    sum_ncard_fiber_const hfin_S4 card_coreFree_permFour]

/-- Degree-4 Galois closure counting identity (`p`-adic case): for any finite extension
`F / ℚ_[p]`, `|M(4)| = |Ab(4)| + 4 * ν(F, D₈) + 4 * ν(F, A₄) + 4 * ν(F, S₄)`. -/
theorem extensionSet_four_card_eq_of_padic
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (p : ℕ) [Fact p.Prime] [FinitePadicExtension F p] :
    (extensionSet F 4).ncard =
      (abelianExtensionSet F 4).ncard +
        4 * galoisExtensionCount F (DihedralGroup 4) +
        4 * galoisExtensionCount F (alternatingGroup (Fin 4)) +
        4 * galoisExtensionCount F (Equiv.Perm (Fin 4)) := by
  have _ : CharZero F := FinitePadicExtension.charZero F p
  exact extensionSet_four_card_eq F (by norm_num)

end MainCounting

end Papers.arxiv_2207_06575
