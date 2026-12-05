module

/-
Source paper attribution (adapted work):
- Title: Filters and ideals in pseudocomplemented posets
- Authors: Ivan Chajda and Helmut Länger
- Source: arXiv:2202.03166 (v1), https://arxiv.org/abs/2202.03166
- Copyright: Copyright © 2022 Ivan Chajda and Helmut Länger (retained under CC BY 4.0)
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided without warranties of any kind per Section 5 of CC BY 4.0.
- Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the source
  preprint.
- Non-endorsement: Nothing in this adaptation implies endorsement by the original authors or
  licensors.
-/

public import Papers.arxiv_2202_03166.PseudocomplementedPoset

/-!
# The `*`-Condition, Ultrafilters, and `*`-Ideal Separation in Pseudocomplemented Posets

This module formalizes the theory of ideals and filters satisfying the `*`-condition
(`IsStarPartition`), their relationship with dense elements and poset ultrafilters
(`PFilter.IsMaximal`), and the Separation Theorem for `*`-ideals from `arXiv:2202.03166v1`
(lines 502–596) under standard Lean axioms, building on
`Papers.arxiv_2202_03166.PseudocomplementedPoset`:

1. **The `*`-condition and dense elements**: exclusion of simultaneous membership of `a` and `aᶜ`
   in ideals disjoint from `denseSet P` and in proper filters, characterizations of prime ideals
   satisfying the `*`-condition as those disjoint from `denseSet P`, and sufficient and necessary
   dense-element conditions for proper and prime filters satisfying the `*`-condition.
2. **The `*`-condition and ultrafilters**: proof that every filter satisfying the `*`-condition is
   proper and maximal (`PFilter.IsMaximal`), the outside lower-cone directedness condition
   `PFilter.IsLowerConeDirectedOutside` under which ultrafilters satisfy the `*`-condition,
   automatic satisfaction of `PFilter.IsLowerConeDirectedOutside` in meet-semilattices, the
   resulting equivalence between the `*`-condition and maximality on pseudocomplemented
   meet-semilattices, and maximality of prime filters containing all dense elements.
3. **Prime structure and complement identity for `*`-condition filters**: proof that for any proper
   filter `F` satisfying the `*`-condition, `complPreimage (F : Set P) = (F : Set P)ᶜ`, `F` is
   prime and contains `denseSet P`, and `PFilter.starIdeal F` is a `*`-ideal with carrier
   `(F : Set P)ᶜ`, together with repaired dense-element characterizations of filters satisfying the
   `*`-condition and a concrete counterexample on `Bool × Bool` refuting the unprimed converse.
4. **Separation Theorem for `*`-ideals**: extension of any ideal `I` disjoint from a filter `F`
   satisfying the `*`-condition to a `*`-ideal `J` (`J := PFilter.starIdeal F`) containing `I` and
   disjoint from `F`.

## Main declarations

- `Papers.arxiv_2202_03166.Ideal.notMem_or_compl_notMem_of_disjoint_denseSet`,
  `Papers.arxiv_2202_03166.PFilter.IsProper.notMem_or_compl_notMem`,
  `Papers.arxiv_2202_03166.Ideal.IsPrime.isStarPartition_of_disjoint_denseSet`,
  `Papers.arxiv_2202_03166.PFilter.IsPrime.isStarPartition_of_denseSet_subset`,
  `Papers.arxiv_2202_03166.Ideal.disjoint_denseSet_of_isStarPartition`,
  `Papers.arxiv_2202_03166.PFilter.IsProper.denseSet_subset_of_isStarPartition`,
  `Papers.arxiv_2202_03166.PFilter.isProper_of_isStarPartition`,
  `Papers.arxiv_2202_03166.Ideal.IsPrime.isStarPartition_iff_disjoint_denseSet`: interaction of
  `IsStarPartition` with `denseSet P` for ideals and filters.
- `Papers.arxiv_2202_03166.PFilter.IsLowerConeDirectedOutside`,
  `Papers.arxiv_2202_03166.PFilter.IsProper.isMaximal_of_isStarPartition`,
  `Papers.arxiv_2202_03166.PFilter.isMaximal_of_isStarPartition`,
  `Papers.arxiv_2202_03166.PFilter.IsMaximal.isStarPartition_of_isLowerConeDirectedOutside`,
  `Papers.arxiv_2202_03166.PFilter.isStarPartition_of_isMaximal`: relations between the
  `*`-condition and poset ultrafilters.
- `Papers.arxiv_2202_03166.PFilter.isLowerConeDirectedOutside_of_semilatticeInf`,
  `Papers.arxiv_2202_03166.PFilter.IsProper.isStarPartition_iff_isMaximal_of_semilatticeInf`,
  `Papers.arxiv_2202_03166.PFilter.isStarPartition_iff_isMaximal_of_semilatticeInf`,
  `Papers.arxiv_2202_03166.PFilter.IsPrime.isMaximal_of_denseSet_subset`: meet-semilattice
  specialization and maximality of prime filters containing `denseSet P`.
- `Papers.arxiv_2202_03166.PFilter.IsProper.complPreimage_eq_compl_of_isStarPartition`,
  `Papers.arxiv_2202_03166.PFilter.IsProper.coe_starIdeal_eq_compl_of_isStarPartition`,
  `Papers.arxiv_2202_03166.PFilter.IsProper.isPrime_of_isStarPartition`,
  `PFilter.IsProper.isPrime_and_denseSet_subset_and_starIdeal_eq_compl_of_isStarPartition`:
  complement-preimage identity and primality for proper filters satisfying the `*`-condition.
- `Papers.arxiv_2202_03166.PFilter.IsPrime.isStarPartition_iff_denseSet_subset`,
  `Papers.arxiv_2202_03166.PFilter.IsProper.isStarPartition_iff_isPrime_and_denseSet_subset`,
  `Papers.arxiv_2202_03166.exists_proper_pfilter_denseSet_subset_not_isStarPartition`: repaired
  characterizations of filters satisfying the `*`-condition and counterexample on `Bool × Bool` to
  the unprimed converse.
- `Papers.arxiv_2202_03166.Ideal.exists_isStarIdeal_le_disjoint`: Separation Theorem for
  `*`-ideals.

## Source correspondence

From `arXiv:2202.03166v1` (`main.tex`, lines 502–596):

- Theorem 19 (`\label{th3}`, lines 502–524): `Ideal.notMem_or_compl_notMem_of_disjoint_denseSet`,
  `PFilter.IsProper.notMem_or_compl_notMem`,
  `Ideal.IsPrime.isStarPartition_of_disjoint_denseSet`,
  `PFilter.IsPrime.isStarPartition_of_denseSet_subset`,
  `Ideal.disjoint_denseSet_of_isStarPartition`,
  `PFilter.IsProper.denseSet_subset_of_isStarPartition`,
  `PFilter.isProper_of_isStarPartition`.
- Corollary 20 (`\label{cor6}`, lines 526–532):
  `Ideal.IsPrime.isStarPartition_iff_disjoint_denseSet`.
- Theorem 21 (`\label{th2}`, lines 536–556): `PFilter.IsLowerConeDirectedOutside`,
  `PFilter.isLowerConeDirectedOutside_def`, `PFilter.isLowerConeDirectedOutside_iff`,
  `PFilter.IsProper.isMaximal_of_isStarPartition`, `PFilter.isMaximal_of_isStarPartition`,
  `PFilter.isStarPartition_of_isMaximal`,
  `PFilter.IsMaximal.isStarPartition_of_isLowerConeDirectedOutside`.
- Remark 22 (lines 558–560): `PFilter.isLowerConeDirectedOutside_of_semilatticeInf`,
  `PFilter.IsProper.isStarPartition_iff_isMaximal_of_semilatticeInf`,
  `PFilter.isStarPartition_iff_isMaximal_of_semilatticeInf`.
- Corollary 23 (lines 562–568): `PFilter.IsPrime.isMaximal_of_denseSet_subset`.
- Lemma 24 (`\label{lem6}`, lines 574–580):
  `PFilter.IsProper.complPreimage_eq_compl_of_isStarPartition`,
  `PFilter.IsProper.coe_starIdeal_eq_compl_of_isStarPartition`,
  `PFilter.IsProper.isPrime_of_isStarPartition`,
  `PFilter.IsProper.isPrime_and_denseSet_subset_and_starIdeal_eq_compl_of_isStarPartition`.
- Corollary 25 (lines 582–588): `PFilter.IsPrime.isStarPartition_iff_denseSet_subset`,
  `PFilter.IsProper.isStarPartition_iff_isPrime_and_denseSet_subset`,
  `exists_proper_pfilter_denseSet_subset_not_isStarPartition`.
- Corollary 26 (`\label{cor4}`, lines 590–596, Separation Theorem for `*`-ideals):
  `Ideal.exists_isStarIdeal_le_disjoint`.
-/

@[expose] public section

namespace Papers.arxiv_2202_03166

/-! ### The `*`-Condition and Dense Elements -/

section StarPartitionDenseGeneral

/-- In an ordered type with bottom and `Compl`, every ideal satisfying the `*`-condition
(`IsStarPartition`) is disjoint from `denseSet P`. -/
theorem Ideal.disjoint_denseSet_of_isStarPartition {P : Type*} [LE P] [OrderBot P] [Compl P]
    {I : Order.Ideal P} (hS : IsStarPartition (I : Set P)) : Disjoint (I : Set P) (denseSet P) := by
  rw [Set.disjoint_left]
  intro a haI haDense
  rw [mem_denseSet, isDenseElem_iff] at haDense
  obtain ⟨x, hx⟩ := I.nonempty
  have hbotI : (⊥ : P) ∈ (I : Set P) := I.lower bot_le hx
  have hacI : aᶜ ∈ (I : Set P) := haDense.symm ▸ hbotI
  exact ((isStarPartition_iff_mem_iff_compl_notMem.mp hS a).mp haI) hacI

/-- In a preorder with bottom and `Compl`, every proper filter satisfying the `*`-condition
(`IsStarPartition`) contains `denseSet P`. -/
theorem PFilter.IsProper.denseSet_subset_of_isStarPartition
    {P : Type*} [Preorder P] [OrderBot P] [Compl P] {F : Order.PFilter P}
    (hF : F.IsProper) (hS : IsStarPartition (F : Set P)) : denseSet P ⊆ (F : Set P) := by
  intro a haDense
  rw [mem_denseSet, isDenseElem_iff] at haDense
  have hbotNotMem : (⊥ : P) ∉ (F : Set P) := Order.PFilter.isProper_iff_bot_notMem.mp hF
  have hacNotMem : aᶜ ∉ (F : Set P) := haDense.symm ▸ hbotNotMem
  exact (isStarPartition_iff_mem_iff_compl_notMem.mp hS a).mpr hacNotMem

end StarPartitionDenseGeneral

section StarConditionAndDense

variable {P : Type*} [PartialOrder P] [OrderBot P] [Compl P] [IsPseudocomplementedPoset P]

/-- If an ideal `I` of a pseudocomplemented poset is disjoint from `denseSet P`, then for every
`a : P`, at least one of `a` and `aᶜ` does not belong to `I`. -/
theorem Ideal.notMem_or_compl_notMem_of_disjoint_denseSet {I : Order.Ideal P}
    (hI : Disjoint (I : Set P) (denseSet P)) (a : P) : a ∉ I ∨ aᶜ ∉ I := by
  by_contra! h
  obtain ⟨b, hbI, hab, hacb⟩ := I.directed a h.1 aᶜ h.2
  have hbCone : bᶜ ∈ lowerCone aᶜ aᶜᶜ := mem_lowerCone.mpr ⟨compl_anti hab, compl_anti hacb⟩
  rw [lowerCone_self_compl, Set.mem_singleton_iff] at hbCone
  have hbDense : b ∈ denseSet P := by
    rw [mem_denseSet, isDenseElem_iff]
    exact hbCone
  exact Set.disjoint_left.mp hI hbI hbDense

/-- If `F` is a proper filter of a pseudocomplemented poset, then for every `a : P`, at least one
of `a` and `aᶜ` does not belong to `F`. -/
theorem PFilter.IsProper.notMem_or_compl_notMem {F : Order.PFilter P}
    (hF : F.IsProper) (a : P) : a ∉ F ∨ aᶜ ∉ F := by
  by_contra! h
  have hacPre : a ∈ complPreimage (F : Set P) := mem_complPreimage.mpr h.2
  exact Set.disjoint_left.mp (PFilter.IsProper.disjoint_complPreimage hF) h.1 hacPre

/-- Every prime ideal of a pseudocomplemented poset disjoint from `denseSet P` satisfies the
`*`-condition (`IsStarPartition`). -/
theorem Ideal.IsPrime.isStarPartition_of_disjoint_denseSet {I : Order.Ideal P}
    (hP : I.IsPrime) (hD : Disjoint (I : Set P) (denseSet P)) : IsStarPartition (I : Set P) := by
  rw [isStarPartition_iff_mem_iff_compl_notMem]
  intro a
  simp only [SetLike.mem_coe]
  refine ⟨fun ha ↦ ?_, fun hac ↦ ?_⟩
  · rcases Ideal.notMem_or_compl_notMem_of_disjoint_denseSet hD a with ha' | hac'
    · exact (ha' ha).elim
    · exact hac'
  · by_contra ha
    let F := Order.Ideal.primeComplEquiv P ⟨I, hP⟩
    have haF : a ∈ F.1 := by
      rw [← SetLike.mem_coe, Order.Ideal.coe_primeComplEquiv_apply]
      exact ha
    have hacF : aᶜ ∈ F.1 := by
      rw [← SetLike.mem_coe, Order.Ideal.coe_primeComplEquiv_apply]
      exact hac
    rcases PFilter.IsProper.notMem_or_compl_notMem F.2.isProper a with haF' | hacF'
    · exact haF' haF
    · exact hacF' hacF

/-- Every prime filter of a pseudocomplemented poset containing `denseSet P` satisfies the
`*`-condition (`IsStarPartition`). -/
theorem PFilter.IsPrime.isStarPartition_of_denseSet_subset {F : Order.PFilter P}
    (hP : F.IsPrime) (hD : denseSet P ⊆ (F : Set P)) : IsStarPartition (F : Set P) := by
  let I := (Order.Ideal.primeComplEquiv P).symm ⟨F, hP⟩
  have hDisj : Disjoint (I.1 : Set P) (denseSet P) := by
    rw [Order.Ideal.coe_primeComplEquiv_symm_apply, Set.disjoint_left]
    intro x hxNotF hxDense
    exact hxNotF (hD hxDense)
  exact (PFilter.isStarPartition_compl_iff hP).mp
    (Ideal.IsPrime.isStarPartition_of_disjoint_denseSet I.2 hDisj)

/-- Every filter of a pseudocomplemented poset satisfying the `*`-condition (`IsStarPartition`) is
proper (`Order.PFilter.IsProper`). -/
theorem PFilter.isProper_of_isStarPartition {F : Order.PFilter P}
    (hS : IsStarPartition (F : Set P)) : F.IsProper := by
  rw [Order.PFilter.isProper_iff_bot_notMem]
  have htop : topElem P ∈ (F : Set P) := PFilter.topElem_mem F
  have hnot : (topElem P)ᶜ ∉ (F : Set P) :=
    (isStarPartition_iff_mem_iff_compl_notMem.mp hS (topElem P)).mp htop
  rwa [topElem_compl] at hnot

/-- A prime ideal of a pseudocomplemented poset satisfies the `*`-condition (`IsStarPartition`) if
and only if it is disjoint from `denseSet P`. -/
theorem Ideal.IsPrime.isStarPartition_iff_disjoint_denseSet {I : Order.Ideal P}
    (hI : I.IsPrime) : IsStarPartition (I : Set P) ↔ Disjoint (I : Set P) (denseSet P) :=
  ⟨Ideal.disjoint_denseSet_of_isStarPartition,
   Ideal.IsPrime.isStarPartition_of_disjoint_denseSet hI⟩

end StarConditionAndDense

/-! ### Lower-Cone Directedness Outside a Filter and Ultrafilter Characterizations -/

section LowerConeDirectedOutside

variable {P : Type*} [Preorder P]

/-- Outside lower-cone directedness for a filter `F : Order.PFilter P`: for every `a ∉ F`,
`f₁, f₂ ∈ F`, and `a₁, a₂ : P` with `lowerCone a f₁ ⊆ Set.Iic a₁` and
`lowerCone a f₂ ⊆ Set.Iic a₂`, there exist `f₃ ∈ F` and `a₃ ∈ lowerCone a₁ a₂` such that
`lowerCone a f₃ ⊆ Set.Iic a₃`. -/
def PFilter.IsLowerConeDirectedOutside (F : Order.PFilter P) : Prop :=
  ∀ a ∉ F, ∀ f₁ ∈ F, ∀ f₂ ∈ F, ∀ a₁ a₂ : P,
    lowerCone a f₁ ⊆ Set.Iic a₁ → lowerCone a f₂ ⊆ Set.Iic a₂ →
      ∃ f₃ ∈ F, ∃ a₃ ∈ lowerCone a₁ a₂, lowerCone a f₃ ⊆ Set.Iic a₃

/-- Definitional unfolding of `PFilter.IsLowerConeDirectedOutside`. -/
lemma PFilter.isLowerConeDirectedOutside_def (F : Order.PFilter P) :
    PFilter.IsLowerConeDirectedOutside F ↔
      ∀ a ∉ F, ∀ f₁ ∈ F, ∀ f₂ ∈ F, ∀ a₁ a₂ : P,
        lowerCone a f₁ ⊆ Set.Iic a₁ → lowerCone a f₂ ⊆ Set.Iic a₂ →
          ∃ f₃ ∈ F, ∃ a₃ ∈ lowerCone a₁ a₂, lowerCone a f₃ ⊆ Set.Iic a₃ :=
  Iff.rfl

/-- Characterization of `PFilter.IsLowerConeDirectedOutside`. -/
@[grind =]
lemma PFilter.isLowerConeDirectedOutside_iff {F : Order.PFilter P} :
    PFilter.IsLowerConeDirectedOutside F ↔
      ∀ a ∉ F, ∀ f₁ ∈ F, ∀ f₂ ∈ F, ∀ a₁ a₂ : P,
        lowerCone a f₁ ⊆ Set.Iic a₁ → lowerCone a f₂ ⊆ Set.Iic a₂ →
          ∃ f₃ ∈ F, ∃ a₃ ∈ lowerCone a₁ a₂, lowerCone a f₃ ⊆ Set.Iic a₃ :=
  Iff.rfl

end LowerConeDirectedOutside

section UltrafiltersAndStarCondition

variable {P : Type*} [PartialOrder P] [OrderBot P] [Compl P] [IsPseudocomplementedPoset P]

/-- Every proper filter of a pseudocomplemented poset satisfying the `*`-condition
(`IsStarPartition`) is an ultrafilter (`PFilter.IsMaximal`). -/
theorem PFilter.IsProper.isMaximal_of_isStarPartition {F : Order.PFilter P}
    (hF : F.IsProper) (hS : IsStarPartition (F : Set P)) : PFilter.IsMaximal F := by
  rw [PFilter.isMaximal_iff]
  refine ⟨hF, fun G hFG ↦ ?_⟩
  obtain ⟨a, haG, haF⟩ := Set.exists_of_ssubset hFG
  have hacF : aᶜ ∈ (F : Set P) := by
    by_contra hacNotF
    exact haF ((isStarPartition_iff_mem_iff_compl_notMem.mp hS a).mpr hacNotF)
  have hacG : aᶜ ∈ G := hFG.le hacF
  obtain ⟨z, hzG, hza, hzac⟩ := G.directed a haG aᶜ hacG
  have hzCone : z ∈ lowerCone a aᶜ := mem_lowerCone.mpr ⟨hza, hzac⟩
  rw [lowerCone_self_compl, Set.mem_singleton_iff] at hzCone
  subst hzCone
  exact Set.eq_univ_of_forall fun x ↦ G.mem_of_le bot_le hzG

/-- Every filter of a pseudocomplemented poset satisfying the `*`-condition (`IsStarPartition`) is
an ultrafilter (`PFilter.IsMaximal`). -/
theorem PFilter.isMaximal_of_isStarPartition {F : Order.PFilter P}
    (hS : IsStarPartition (F : Set P)) : PFilter.IsMaximal F :=
  PFilter.IsProper.isMaximal_of_isStarPartition (PFilter.isProper_of_isStarPartition hS) hS

/-- If `F` is an ultrafilter (`PFilter.IsMaximal`) of a pseudocomplemented poset satisfying the
outside lower-cone directedness condition for elements outside `F`, then `F` satisfies the
`*`-condition (`IsStarPartition`). -/
theorem PFilter.isStarPartition_of_isMaximal {F : Order.PFilter P}
    (hmax : PFilter.IsMaximal F)
    (hdir : ∀ a ∉ F, ∀ f₁ ∈ F, ∀ f₂ ∈ F, ∀ a₁ a₂ : P,
      lowerCone a f₁ ⊆ Set.Iic a₁ → lowerCone a f₂ ⊆ Set.Iic a₂ →
        ∃ f₃ ∈ F, ∃ a₃ ∈ lowerCone a₁ a₂, lowerCone a f₃ ⊆ Set.Iic a₃) :
    IsStarPartition (F : Set P) := by
  obtain ⟨hF, hmax_prop⟩ := PFilter.isMaximal_iff.mp hmax
  rw [isStarPartition_iff_mem_iff_compl_notMem]
  intro a
  simp only [SetLike.mem_coe]
  refine ⟨fun ha ↦ ?_, fun hacNotF ↦ ?_⟩
  · rcases PFilter.IsProper.notMem_or_compl_notMem hF a with ha' | hac'
    · exact (ha' ha).elim
    · exact hac'
  · by_contra haNotF
    let S : Set P := {x : P | ∃ f ∈ F, lowerCone a f ⊆ Set.Iic x}
    have haS : a ∈ S :=
      ⟨topElem P, PFilter.topElem_mem F, fun z hz ↦ (mem_lowerCone.mp hz).1⟩
    have hFS : (F : Set P) ⊆ S :=
      fun x hx ↦ ⟨x, hx, fun z hz ↦ (mem_lowerCone.mp hz).2⟩
    have hIsFilt : Order.IsPFilter S := by
      rw [isPFilter_iff_lowerCone_and_Ici]
      refine ⟨⟨a, haS⟩, ?_, ?_⟩
      · rintro a₁ ⟨f₁, hf₁, hsub₁⟩ a₂ ⟨f₂, hf₂, hsub₂⟩
        obtain ⟨f₃, hf₃, a₃, ha₃, hsub₃⟩ := hdir a haNotF f₁ hf₁ f₂ hf₂ a₁ a₂ hsub₁ hsub₂
        exact ⟨a₃, ha₃, f₃, hf₃, hsub₃⟩
      · rintro x ⟨f, hf, hsub⟩ y hxy
        exact ⟨f, hf, hsub.trans (Set.Iic_subset_Iic.mpr hxy)⟩
    let G : Order.PFilter P := hIsFilt.toPFilter
    have hcoeG : (G : Set P) = S := rfl
    have hle : F ≤ G := by
      rw [← SetLike.coe_subset_coe, hcoeG]
      exact hFS
    have haG : a ∈ G := by
      rw [← SetLike.mem_coe, hcoeG]
      exact haS
    have hlt : F < G := lt_of_le_of_ne hle fun hEq ↦ haNotF (hEq ▸ haG)
    have huniv : (G : Set P) = Set.univ := hmax_prop hlt
    have hbotS : (⊥ : P) ∈ S := by
      rw [← hcoeG, huniv]
      trivial
    obtain ⟨f, hfF, hfBot⟩ := hbotS
    have hConeBot : lowerCone a f = {⊥} := by
      refine Set.Subset.antisymm (fun z hz ↦ ?_)
        (Set.singleton_subset_iff.mpr (bot_mem_lowerCone a f))
      exact Set.mem_singleton_iff.mpr (le_bot_iff.mp (hfBot hz))
    have hfa : f ≤ aᶜ := le_compl_iff_lowerCone_eq_singleton_bot.mpr hConeBot
    exact hacNotF (F.mem_of_le hfa hfF)

/-- Named-predicate form of `PFilter.isStarPartition_of_isMaximal`: every ultrafilter satisfying
`PFilter.IsLowerConeDirectedOutside` on a pseudocomplemented poset satisfies the `*`-condition
(`IsStarPartition`). -/
theorem PFilter.IsMaximal.isStarPartition_of_isLowerConeDirectedOutside {F : Order.PFilter P}
    (hmax : PFilter.IsMaximal F) (hdir : PFilter.IsLowerConeDirectedOutside F) :
    IsStarPartition (F : Set P) :=
  PFilter.isStarPartition_of_isMaximal hmax (PFilter.isLowerConeDirectedOutside_iff.mp hdir)

/-- Every prime filter of a pseudocomplemented poset containing `denseSet P` is an ultrafilter
(`PFilter.IsMaximal`). -/
theorem PFilter.IsPrime.isMaximal_of_denseSet_subset {F : Order.PFilter P}
    (hP : F.IsPrime) (hD : denseSet P ⊆ (F : Set P)) : PFilter.IsMaximal F :=
  PFilter.IsProper.isMaximal_of_isStarPartition hP.isProper
    (PFilter.IsPrime.isStarPartition_of_denseSet_subset hP hD)

end UltrafiltersAndStarCondition

section SemilatticeInf

/-- On a meet-semilattice `P`, every filter `F : Order.PFilter P` satisfies
`PFilter.IsLowerConeDirectedOutside`, witnessed by `f₁ ⊓ f₂` and `a₁ ⊓ a₂`. -/
theorem PFilter.isLowerConeDirectedOutside_of_semilatticeInf {P : Type*} [SemilatticeInf P]
    (F : Order.PFilter P) : PFilter.IsLowerConeDirectedOutside F := by
  rw [PFilter.isLowerConeDirectedOutside_iff]
  rintro a - f₁ hf₁ f₂ hf₂ a₁ a₂ h₁ h₂
  refine ⟨f₁ ⊓ f₂, F.inf_mem hf₁ hf₂, a₁ ⊓ a₂, mem_lowerCone.mpr ⟨inf_le_left, inf_le_right⟩, ?_⟩
  intro z hz
  obtain ⟨hza, hzf⟩ := mem_lowerCone.mp hz
  exact le_inf (h₁ (mem_lowerCone.mpr ⟨hza, hzf.trans inf_le_left⟩))
    (h₂ (mem_lowerCone.mpr ⟨hza, hzf.trans inf_le_right⟩))

/-- On a pseudocomplemented meet-semilattice, a proper filter `F` satisfies the `*`-condition
(`IsStarPartition`) if and only if `F` is an ultrafilter (`PFilter.IsMaximal`). -/
theorem PFilter.IsProper.isStarPartition_iff_isMaximal_of_semilatticeInf
    {P : Type*} [SemilatticeInf P] [OrderBot P] [Compl P] [IsPseudocomplementedPoset P]
    {F : Order.PFilter P} (hF : F.IsProper) :
    IsStarPartition (F : Set P) ↔ PFilter.IsMaximal F :=
  ⟨PFilter.IsProper.isMaximal_of_isStarPartition hF, fun hmax ↦
    hmax.isStarPartition_of_isLowerConeDirectedOutside
      (PFilter.isLowerConeDirectedOutside_of_semilatticeInf F)⟩

/-- On a pseudocomplemented meet-semilattice, a filter `F` satisfies the `*`-condition
(`IsStarPartition`) if and only if `F` is an ultrafilter (`PFilter.IsMaximal`). -/
theorem PFilter.isStarPartition_iff_isMaximal_of_semilatticeInf
    {P : Type*} [SemilatticeInf P] [OrderBot P] [Compl P] [IsPseudocomplementedPoset P]
    {F : Order.PFilter P} :
    IsStarPartition (F : Set P) ↔ PFilter.IsMaximal F :=
  ⟨PFilter.isMaximal_of_isStarPartition, fun hmax ↦
    hmax.isStarPartition_of_isLowerConeDirectedOutside
      (PFilter.isLowerConeDirectedOutside_of_semilatticeInf F)⟩

end SemilatticeInf

/-! ### Prime Structure, Complement Preimage, and Separation for `*`-Ideals -/

section StarIdealSeparation

variable {P : Type*} [PartialOrder P] [OrderBot P] [Compl P] [IsPseudocomplementedPoset P]

/-- For a proper filter `F` of a pseudocomplemented poset satisfying the `*`-condition
(`IsStarPartition`), the complement preimage `complPreimage (F : Set P)` equals the set complement
`(F : Set P)ᶜ`. -/
theorem PFilter.IsProper.complPreimage_eq_compl_of_isStarPartition {F : Order.PFilter P}
    (hF : F.IsProper) (hS : IsStarPartition (F : Set P)) :
    complPreimage (F : Set P) = (F : Set P)ᶜ := by
  refine Set.Subset.antisymm (PFilter.IsProper.disjoint_complPreimage hF).subset_compl_left
    fun x hx ↦ ?_
  rw [mem_complPreimage]
  by_contra hxc
  exact hx ((isStarPartition_iff_mem_iff_compl_notMem.mp hS x).mpr hxc)

/-- For a proper filter `F` of a pseudocomplemented poset satisfying the `*`-condition
(`IsStarPartition`), the carrier of `PFilter.starIdeal F` equals `(F : Set P)ᶜ`. -/
theorem PFilter.IsProper.coe_starIdeal_eq_compl_of_isStarPartition {F : Order.PFilter P}
    (hF : F.IsProper) (hS : IsStarPartition (F : Set P)) :
    (PFilter.starIdeal F : Set P) = (F : Set P)ᶜ := by
  rw [PFilter.coe_starIdeal]
  exact PFilter.IsProper.complPreimage_eq_compl_of_isStarPartition hF hS

/-- Every proper filter of a pseudocomplemented poset satisfying the `*`-condition
(`IsStarPartition`) is a prime filter (`Order.PFilter.IsPrime`). -/
theorem PFilter.IsProper.isPrime_of_isStarPartition {F : Order.PFilter P}
    (hF : F.IsProper) (hS : IsStarPartition (F : Set P)) : F.IsPrime := by
  rw [Order.PFilter.isPrime_iff,
    ← PFilter.IsProper.complPreimage_eq_compl_of_isStarPartition hF hS]
  exact isIdeal_complPreimage_pfilter F

/-- If `F` is a proper filter of a pseudocomplemented poset satisfying the `*`-condition
(`IsStarPartition`), then `F` is prime, `denseSet P ⊆ (F : Set P)`, `PFilter.starIdeal F` is a
`*`-ideal, and `complPreimage (F : Set P) = (F : Set P)ᶜ`. -/
theorem PFilter.IsProper.isPrime_and_denseSet_subset_and_starIdeal_eq_compl_of_isStarPartition
    {F : Order.PFilter P} (hF : F.IsProper) (hS : IsStarPartition (F : Set P)) :
    F.IsPrime ∧
      denseSet P ⊆ (F : Set P) ∧
      Ideal.IsStarIdeal (PFilter.starIdeal F) ∧
      complPreimage (F : Set P) = (F : Set P)ᶜ :=
  ⟨PFilter.IsProper.isPrime_of_isStarPartition hF hS,
   PFilter.IsProper.denseSet_subset_of_isStarPartition hF hS,
   PFilter.isStarIdeal_starIdeal F,
   PFilter.IsProper.complPreimage_eq_compl_of_isStarPartition hF hS⟩

/-- A prime filter of a pseudocomplemented poset satisfies the `*`-condition (`IsStarPartition`) if
and only if it contains `denseSet P`. -/
theorem PFilter.IsPrime.isStarPartition_iff_denseSet_subset {F : Order.PFilter P}
    (hP : F.IsPrime) : IsStarPartition (F : Set P) ↔ denseSet P ⊆ (F : Set P) :=
  ⟨PFilter.IsProper.denseSet_subset_of_isStarPartition hP.isProper,
   PFilter.IsPrime.isStarPartition_of_denseSet_subset hP⟩

/-- A proper filter of a pseudocomplemented poset satisfies the `*`-condition (`IsStarPartition`)
if and only if it is prime and contains `denseSet P`. -/
theorem PFilter.IsProper.isStarPartition_iff_isPrime_and_denseSet_subset {F : Order.PFilter P}
    (hF : F.IsProper) : IsStarPartition (F : Set P) ↔ F.IsPrime ∧ denseSet P ⊆ (F : Set P) :=
  ⟨fun hS ↦ ⟨PFilter.IsProper.isPrime_of_isStarPartition hF hS,
     PFilter.IsProper.denseSet_subset_of_isStarPartition hF hS⟩,
   fun ⟨hP, hD⟩ ↦ PFilter.IsPrime.isStarPartition_of_denseSet_subset hP hD⟩

/-- Separation theorem for `*`-ideals: if `I` is an ideal and `F` is a filter of a
pseudocomplemented poset satisfying the `*`-condition (`IsStarPartition`) and disjoint from `I`,
then there exists a `*`-ideal `J` extending `I` and disjoint from `F`. -/
theorem Ideal.exists_isStarIdeal_le_disjoint {I : Order.Ideal P} {F : Order.PFilter P}
    (hS : IsStarPartition (F : Set P)) (hIF : Disjoint (I : Set P) (F : Set P)) :
    ∃ J : Order.Ideal P, Ideal.IsStarIdeal J ∧ I ≤ J ∧ Disjoint (J : Set P) (F : Set P) := by
  have hF : F.IsProper := PFilter.isProper_of_isStarPartition hS
  refine ⟨PFilter.starIdeal F, PFilter.isStarIdeal_starIdeal F, ?_, ?_⟩
  · rw [← Order.Ideal.coe_subset_coe,
      PFilter.IsProper.coe_starIdeal_eq_compl_of_isStarPartition hF hS]
    exact hIF.subset_compl_right
  · rw [PFilter.IsProper.coe_starIdeal_eq_compl_of_isStarPartition hF hS]
    exact disjoint_compl_left

end StarIdealSeparation

/-! ### Counterexample to the Unprimed Dense-Subset Converse -/

/-- On the four-element Boolean poset `Bool × Bool` (a pseudocomplemented poset via its Boolean
algebra structure), the principal filter `Order.PFilter.principal (true, true)` is proper and
contains `denseSet (Bool × Bool)`, yet does not satisfy `IsStarPartition` because neither
`(true, false)` nor `(true, false)ᶜ = (false, true)` belongs to it. -/
theorem exists_proper_pfilter_denseSet_subset_not_isStarPartition :
    ∃ (F : Order.PFilter (Bool × Bool)),
      F.IsProper ∧
        denseSet (Bool × Bool) ⊆ (F : Set (Bool × Bool)) ∧
        ¬ IsStarPartition (F : Set (Bool × Bool)) := by
  refine ⟨Order.PFilter.principal (true, true),
    Order.PFilter.isProper_of_notMem (x := (false, false)) (by simp [Order.PFilter.mem_principal]),
    ?_, ?_⟩
  · rintro ⟨b₁, b₂⟩ hx
    rw [mem_denseSet, isDenseElem_iff] at hx
    rw [SetLike.mem_coe, Order.PFilter.mem_principal]
    cases b₁ <;> cases b₂
    · exact absurd (congr_arg Prod.fst hx) (by decide)
    · exact absurd (congr_arg Prod.fst hx) (by decide)
    · exact absurd (congr_arg Prod.snd hx) (by decide)
    · exact le_rfl
  · intro hS
    have hiff := isStarPartition_iff_mem_iff_compl_notMem.mp hS (true, false)
    have hnot₁ : (true, false) ∉ (Order.PFilter.principal (true, true) : Set (Bool × Bool)) := by
      rw [SetLike.mem_coe, Order.PFilter.mem_principal]
      decide
    have hnot₂ : (true, false)ᶜ ∉ (Order.PFilter.principal (true, true) : Set (Bool × Bool)) := by
      rw [SetLike.mem_coe, Order.PFilter.mem_principal]
      decide
    exact hnot₁ (hiff.mpr hnot₂)

end Papers.arxiv_2202_03166
