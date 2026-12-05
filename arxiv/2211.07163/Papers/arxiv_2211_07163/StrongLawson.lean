module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinglong Song, Jinbo Yang, "Strongly
   Continuous Domains", arXiv:2211.07163, https://arxiv.org/abs/2211.07163, DOI:
   https://doi.org/10.46298/entics.10312. Original paper copyright (c) 2022 Y. Song, J. Yang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07163.StrongTopologies

/-!
# Strong Lawson Topology, Strongly Scott-Continuous Maps, and Retract Permanence

This module formalizes the second half of Section 4 of Yinglong Song and Jinbo Yang, *Strongly
Continuous Domains* (`arXiv:2211.07163`):

1. **Strong Lawson topology**: comparison with the Lawson topology, compactness and $T_1$
   separation on complete semilattices, Hausdorff ($T_2$) separation on strongly continuous posets,
   and compact Hausdorffness on strongly continuous complete semilattices.
2. **Strongly Scott-continuous functions**: monotonicity, general implication chain
   $(4) \Rightarrow (3) \Rightarrow (2) \Leftrightarrow (1)$ between basis-preimage and
   cone-intersection preservation conditions, and the four-way equivalence on directed-complete
   join-semilattices for binary-join-preserving maps.
3. **Retract permanence**: preservation of both directed-completeness (`Order.IsDirectedComplete`)
   and strong continuity (`IsStronglyContinuous`) under topological retracts of strong Scott
   spaces.

## Main declarations

- `Papers.arxiv_2211_07163.lawson_le_strongLawson`,
  `Papers.arxiv_2211_07163.IsStrongLawson.compactSpace_of_isCompleteSemilattice`,
  `Papers.arxiv_2211_07163.IsStrongLawson.instT1Space`,
  `Papers.arxiv_2211_07163.IsStrongLawson.compact_and_t1_of_isCompleteSemilattice`,
  `Papers.arxiv_2211_07163.IsStrongLawson.t2Space`,
  `Papers.arxiv_2211_07163.IsStrongLawson.compact_and_t2_of_isCompleteSemilattice`,
  `Papers.arxiv_2211_07163.WithStrongLawson.compact_and_t2_of_isCompleteSemilattice`.
- `Papers.arxiv_2211_07163.StronglyScottContinuous.monotone`,
  `Papers.arxiv_2211_07163.stronglyScottContinuous_iff_preimage_isStronglyScottOpen`,
  `Papers.arxiv_2211_07163.stronglyScottContinuous_of_preimage_isStronglyScottOpen`,
  `Papers.arxiv_2211_07163.preimage_isStronglyScottOpen_of_upperClosure_image_biInter`,
  `Papers.arxiv_2211_07163.stronglyScottContinuous_tfae_of_semilatticeSup`.
- `Papers.arxiv_2211_07163.isDirectedComplete_of_withStrongScott_retract`,
  `Papers.arxiv_2211_07163.IsStronglyContinuous.of_retract`,
  `Papers.arxiv_2211_07163.isDirectedComplete_and_isStronglyContinuous_of_retract`.

## Source correspondence

Formalized from Section 4 of `Strongly_continuous_domains.tex`
(`arXiv:2211.07163`):

- `\label{lem4.12}` (lines 417--418):
  `Topology.IsLawson.compact_and_t1_of_isCompleteSemilattice`
  (`PaperLib.Topology.Order.CompleteSemilattice`).
- `\label{the4.13}` (lines 420--424): `IsStrongLawson.compactSpace_of_isCompleteSemilattice`,
  `IsStrongLawson.instT1Space`, `IsStrongLawson.compact_and_t1_of_isCompleteSemilattice`.
- `\label{the4.14}` (lines 426--430) and Corollary on compact Hausdorff strong Lawson spaces
  (lines 433--438): `IsStrongLawson.t2Space`,
  `IsStrongLawson.compact_and_t2_of_isCompleteSemilattice`,
  `WithStrongLawson.compact_and_t2_of_isCompleteSemilattice`.
- Proposition on strongly Scott-continuous maps (lines 443--457):
  `stronglyScottContinuous_iff_preimage_isStronglyScottOpen`,
  `stronglyScottContinuous_of_preimage_isStronglyScottOpen`,
  `preimage_isStronglyScottOpen_of_upperClosure_image_biInter`,
  `stronglyScottContinuous_tfae_of_semilatticeSup`.
- Proposition on strong-Scott retracts (lines 460--466):
  `isDirectedComplete_of_withStrongScott_retract`, `IsStronglyContinuous.of_retract`,
  `isDirectedComplete_and_isStronglyContinuous_of_retract`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2211_07163

open Order Topology Set Filter TopologicalSpace
open scoped Topology

/-! ### 1. Strong Lawson Compactness and Separation -/

/-- The Lawson topology is finer than the strong Lawson topology. -/
theorem lawson_le_strongLawson (L : Type*) [Preorder L] : lawson L ≤ strongLawson L :=
  inf_le_inf_left (lower L) (scott_le_strongScott L)

private lemma isClosed_Iic_strongScott {L : Type*} [Preorder L] (x : L) :
    IsClosed[strongScott L] (Iic x) :=
  let _ : TopologicalSpace L := strongScott L
  have _ : IsStrongScott L := ⟨rfl⟩
  isClosed_Iic

private lemma isClosed_Ici_lower {L : Type*} [Preorder L] (x : L) :
    IsClosed[lower L] (Ici x) :=
  let _ : TopologicalSpace L := lower L
  have _ : IsLower L := ⟨rfl⟩
  isClosed_Ici

namespace IsStrongLawson

/-- The topology of an `IsStrongLawson L` space equals `strongLawson L`. -/
theorem topology_eq (L : Type*) [Preorder L] [TopologicalSpace L] [IsStrongLawson L] :
    ‹TopologicalSpace L› = strongLawson L :=
  topology_eq_strongLawson

section Preorder

variable {L : Type*} [Preorder L] [TopologicalSpace L] [IsStrongLawson L]

/-- Canonical homeomorphism between `WithStrongLawson L` and any `IsStrongLawson L` space. -/
def withStrongLawsonHomeomorph : WithStrongLawson L ≃ₜ L :=
  WithStrongLawson.ofStrongLawson.toHomeomorphOfIsInducing ⟨topology_eq L ▸ induced_id.symm⟩

/-- Every lower-open set is open in an `IsStrongLawson L` space. -/
theorem isOpen_of_isOpen_lower {U : Set L} (hU : IsOpen[lower L] U) : IsOpen U :=
  topology_eq L ▸ strongLawson_le_lower L U hU

/-- Every lower-closed set is closed in an `IsStrongLawson L` space. -/
theorem isClosed_of_isClosed_lower {F : Set L} (hF : IsClosed[lower L] F) : IsClosed F :=
  (@isOpen_compl_iff L F _).mp (isOpen_of_isOpen_lower hF.isOpen_compl)

/-- Every strong-Scott open set is open in an `IsStrongLawson L` space. -/
theorem isOpen_of_isOpen_strongScott {U : Set L} (hU : IsOpen[strongScott L] U) : IsOpen U :=
  topology_eq L ▸ strongLawson_le_strongScott L U hU

/-- Every strong-Scott closed set is closed in an `IsStrongLawson L` space. -/
theorem isClosed_of_isClosed_strongScott {F : Set L} (hF : IsClosed[strongScott L] F) :
    IsClosed F :=
  (@isOpen_compl_iff L F _).mp (isOpen_of_isOpen_strongScott hF.isOpen_compl)

end Preorder

section CompactAndSeparation

/-- Every complete semilattice equipped with the strong Lawson topology is compact. -/
theorem compactSpace_of_isCompleteSemilattice (L : Type*) [PartialOrder L]
    [IsCompleteSemilattice L] [TopologicalSpace L] [IsStrongLawson L] : CompactSpace L := by
  have _ : CompactSpace (WithLawson L) := WithLawson.compactSpace_of_isCompleteSemilattice L
  have hf_cont : Continuous (WithLawson.ofLawson : WithLawson L → L) :=
    continuous_def.mpr fun U hU ↦ lawson_le_strongLawson L U (topology_eq L ▸ hU)
  exact Function.Surjective.compactSpace hf_cont WithLawson.ofLawson.surjective

/-- The strong Lawson topology on any partial order is $T_1$. -/
instance (priority := 90) instT1Space {L : Type*} [PartialOrder L] [TopologicalSpace L]
    [IsStrongLawson L] : T1Space L where
  t1 x := by
    rw [← Icc_self, ← Iic_inter_Ici]
    exact (isClosed_of_isClosed_strongScott (isClosed_Iic_strongScott x)).inter
      (isClosed_of_isClosed_lower (isClosed_Ici_lower x))

/-- Every complete semilattice equipped with the strong Lawson topology is compact and $T_1$. -/
theorem compact_and_t1_of_isCompleteSemilattice (L : Type*) [PartialOrder L]
    [IsCompleteSemilattice L] [TopologicalSpace L] [IsStrongLawson L] :
    CompactSpace L ∧ T1Space L :=
  ⟨compactSpace_of_isCompleteSemilattice L, inferInstance⟩

private lemma exists_disjoint_strongLawson_opens_of_not_le {L : Type*} [Preorder L]
    [IsStronglyContinuous L] [TopologicalSpace L] [IsStrongLawson L] {a b : L}
    (hab : ¬ a ≤ b) : ∃ U V : Set L, IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ b ∈ V ∧ Disjoint U V := by
  have hlub := (isStronglyContinuous_iff_strongWayBelow.mp ‹_› a).2.2.1
  have hex : ∃ u : L, StrongWayBelow u a ∧ ¬ u ≤ b := by
    by_contra! hall
    exact hab (hlub.2 fun u hu ↦ hall u (mem_strongWayBelowIic_iff.mp hu))
  obtain ⟨u, hua, hub⟩ := hex
  exact ⟨strongWayBelowIoi u, (Ici u)ᶜ,
    isOpen_of_isOpen_strongScott (IsStronglyContinuous.isOpen_strongWayBelowIoi u),
    isOpen_of_isOpen_lower (isClosed_Ici_lower u).isOpen_compl,
    mem_strongWayBelowIoi_iff.mpr hua, hub,
    disjoint_left.mpr fun _ hzu hzb ↦ hzb (mem_strongWayBelowIoi_iff.mp hzu).le⟩

/-- Every strongly continuous partial order equipped with the strong Lawson topology is Hausdorff
(`T2Space`). -/
theorem t2Space (L : Type*) [PartialOrder L] [IsStronglyContinuous L]
    [TopologicalSpace L] [IsStrongLawson L] : T2Space L := by
  refine ⟨fun {x y} hxy ↦ ?_⟩
  by_cases hle : x ≤ y
  · have hyx : ¬ y ≤ x := fun hyx ↦ hxy (le_antisymm hle hyx)
    obtain ⟨V, U, hV, hU, hyV, hxU, hdisj⟩ := exists_disjoint_strongLawson_opens_of_not_le hyx
    exact ⟨U, V, hU, hV, hxU, hyV, hdisj.symm⟩
  · exact exists_disjoint_strongLawson_opens_of_not_le hle

/-- Every strongly continuous complete semilattice equipped with the strong Lawson topology is
compact and Hausdorff. -/
theorem compact_and_t2_of_isCompleteSemilattice (L : Type*) [PartialOrder L]
    [IsCompleteSemilattice L] [IsStronglyContinuous L]
    [TopologicalSpace L] [IsStrongLawson L] : CompactSpace L ∧ T2Space L :=
  ⟨compactSpace_of_isCompleteSemilattice L, t2Space L⟩

end CompactAndSeparation

end IsStrongLawson

namespace WithStrongLawson

/-- Every complete semilattice equipped with `WithStrongLawson` is compact. -/
instance instCompactSpaceOfIsCompleteSemilattice {L : Type*} [PartialOrder L]
    [IsCompleteSemilattice L] : CompactSpace (WithStrongLawson L) :=
  IsStrongLawson.compactSpace_of_isCompleteSemilattice (WithStrongLawson L)

/-- `WithStrongLawson L` is $T_1$ for every partial order `L`. -/
instance instT1Space {L : Type*} [PartialOrder L] : T1Space (WithStrongLawson L) :=
  IsStrongLawson.instT1Space

/-- Every strongly continuous partial order equipped with `WithStrongLawson` is Hausdorff
(`T2Space`). -/
instance instT2Space {L : Type*} [PartialOrder L] [IsStronglyContinuous L] :
    T2Space (WithStrongLawson L) :=
  IsStrongLawson.t2Space (WithStrongLawson L)

/-- Every strongly continuous complete semilattice equipped with `WithStrongLawson` is compact and
Hausdorff. -/
theorem compact_and_t2_of_isCompleteSemilattice (L : Type*) [PartialOrder L]
    [IsCompleteSemilattice L] [IsStronglyContinuous L] :
    CompactSpace (WithStrongLawson L) ∧ T2Space (WithStrongLawson L) :=
  IsStrongLawson.compact_and_t2_of_isCompleteSemilattice (WithStrongLawson L)

end WithStrongLawson

/-! ### 2. Strongly Scott-Continuous Functions -/

section StronglyScottContinuous

/-- Every continuous map between strong Scott spaces is monotone. -/
theorem monotone_of_continuous_withStrongScott {P Q : Type*} [Preorder P] [Preorder Q]
    {f : WithStrongScott P → WithStrongScott Q} (hf : Continuous f) : Monotone f := by
  intro x y hxy
  have hmem : x ∈ closure ({y} : Set (WithStrongScott P)) := by
    rw [IsStrongScott.closure_singleton, mem_Iic]
    exact hxy
  have himg : f x ∈ closure ({f y} : Set (WithStrongScott Q)) := by
    have hsub := image_closure_subset_closure_image hf (s := ({y} : Set (WithStrongScott P)))
    simpa only [image_singleton] using hsub (mem_image_of_mem f hmem)
  rwa [IsStrongScott.closure_singleton, mem_Iic] at himg

/-- Every strongly Scott-continuous function `f : P → Q` is monotone. -/
theorem StronglyScottContinuous.monotone {P Q : Type*} [Preorder P] [Preorder Q] {f : P → Q}
    (hf : StronglyScottContinuous f) : Monotone f :=
  fun _ _ hxy ↦ WithStrongScott.toStrongScott_le_toStrongScott.mp
    (monotone_of_continuous_withStrongScott (stronglyScottContinuous_iff.mp hf)
      (WithStrongScott.toStrongScott_le_toStrongScott.mpr hxy))

/-- A function `f : P → Q` is strongly Scott-continuous if and only if the preimage of every
strongly Scott open subset of `Q` is open in `strongScott P`. -/
theorem stronglyScottContinuous_iff_preimage_isStronglyScottOpen
    {P Q : Type*} [Preorder P] [Preorder Q] {f : P → Q} :
    StronglyScottContinuous f ↔
      ∀ U : Set Q, IsStronglyScottOpen U → IsOpen[strongScott P] (f ⁻¹' U) := by
  rw [stronglyScottContinuous_iff]
  constructor
  · intro hf U hU
    have hUo : IsOpen (WithStrongScott.ofStrongScott ⁻¹' U) :=
      WithStrongScott.isOpen_preimage_ofStrongScott.mpr
        (isOpen_strongScott_of_isStronglyScottOpen hU)
    exact WithStrongScott.isOpen_preimage_ofStrongScott.mp (hUo.preimage hf)
  · intro hf
    rw [continuous_def]
    intro S hS
    obtain ⟨ℬ, hℬ, hSeq⟩ :=
      (@IsTopologicalBasis.open_iff_eq_sUnion Q (strongScott Q) _
        isTopologicalBasis_isStronglyScottOpen _).mp (WithStrongScott.isOpen_def.mp hS)
    have hpre : (fun x : WithStrongScott P ↦
        WithStrongScott.toStrongScott (f (WithStrongScott.ofStrongScott x))) ⁻¹' S =
        WithStrongScott.ofStrongScott ⁻¹' (⋃ U ∈ ℬ, f ⁻¹' U) := by
      ext x
      simp only [mem_preimage, mem_iUnion]
      refine ⟨fun hx ↦ ?_, fun ⟨U, hUℬ, hfxU⟩ ↦ ?_⟩
      · have hfx : f (WithStrongScott.ofStrongScott x) ∈ WithStrongScott.toStrongScott ⁻¹' S := hx
        rw [hSeq] at hfx; obtain ⟨U, hUℬ, hfxU⟩ := mem_sUnion.mp hfx; exact ⟨U, hUℬ, hfxU⟩
      · change f (WithStrongScott.ofStrongScott x) ∈ WithStrongScott.toStrongScott ⁻¹' S
        rw [hSeq]; exact mem_sUnion.mpr ⟨U, hUℬ, hfxU⟩
    rw [hpre, WithStrongScott.isOpen_preimage_ofStrongScott]
    exact @isOpen_biUnion _ _ (strongScott P) _ _ fun U hU ↦ hf U (hℬ hU)

/-- If preimages under `f : P → Q` of strongly Scott open sets are strongly Scott open, then `f` is
strongly Scott-continuous. -/
theorem stronglyScottContinuous_of_preimage_isStronglyScottOpen
    {P Q : Type*} [Preorder P] [Preorder Q] {f : P → Q}
    (hf : ∀ U : Set Q, IsStronglyScottOpen U → IsStronglyScottOpen (f ⁻¹' U)) :
    StronglyScottContinuous f :=
  stronglyScottContinuous_iff_preimage_isStronglyScottOpen.mpr fun U hU ↦
    isOpen_strongScott_of_isStronglyScottOpen (hf U hU)

private lemma monotone_of_upperClosure_image_biInter {P Q : Type*} [Preorder P] [Preorder Q]
    {f : P → Q}
    (hf : ∀ ⦃D : Set P⦄, D.Nonempty → DirectedOn (· ≤ ·) D → ∀ x : P,
      (upperClosure (f '' ((⋂ d ∈ D, Ici d) ∩ Ici x)) : Set Q) =
        (⋂ d ∈ D, Ici (f d)) ∩ Ici (f x)) :
    Monotone f := by
  intro x y hxy
  have heq := hf (singleton_nonempty y) (directedOn_singleton y) x
  have hy_mem : y ∈ (⋂ d ∈ ({y} : Set P), Ici d) ∩ Ici x :=
    ⟨mem_iInter₂.mpr fun _ hd ↦ mem_Ici.mpr (mem_singleton_iff.mp hd).le, hxy⟩
  have hfy : f y ∈ (upperClosure (f '' ((⋂ d ∈ ({y} : Set P), Ici d) ∩ Ici x)) : Set Q) :=
    subset_upperClosure (mem_image_of_mem f hy_mem)
  rw [heq] at hfy
  exact hfy.2

/-- If `f : P → Q` satisfies `↑f((⋂ d ∈ D, ↑d) ∩ ↑x) = (⋂ d ∈ D, ↑f(d)) ∩ ↑f(x)` for every
nonempty directed `D ⊆ P` and `x : P`, then `f` pulls back strongly Scott open sets to strongly
Scott open sets. -/
theorem preimage_isStronglyScottOpen_of_upperClosure_image_biInter
    {P Q : Type*} [Preorder P] [Preorder Q] {f : P → Q}
    (hf : ∀ ⦃D : Set P⦄, D.Nonempty → DirectedOn (· ≤ ·) D → ∀ x : P,
      (upperClosure (f '' ((⋂ d ∈ D, Ici d) ∩ Ici x)) : Set Q) =
        (⋂ d ∈ D, Ici (f d)) ∩ Ici (f x)) :
    ∀ U : Set Q, IsStronglyScottOpen U → IsStronglyScottOpen (f ⁻¹' U) := by
  have hmono : Monotone f := monotone_of_upperClosure_image_biInter hf
  intro U hU
  rw [isStronglyScottOpen_iff] at hU ⊢
  refine ⟨hU.1.preimage hmono, fun D hDne hDdir x hsub ↦ ?_⟩
  have hup : (upperClosure (f '' ((⋂ d ∈ D, Ici d) ∩ Ici x)) : Set Q) ⊆ U := by
    intro q hq
    obtain ⟨q₀, hq₀, hle⟩ := mem_upperClosure.mp hq
    exact hU.1 hle ((image_subset_iff.mpr hsub) hq₀)
  rw [hf hDne hDdir x] at hup
  have hsub' : (⋂ q ∈ f '' D, Ici q) ∩ Ici (f x) ⊆ U := by rwa [biInter_image]
  obtain ⟨_, ⟨d, hdD, rfl⟩, hdU⟩ :=
    hU.2 (hDne.image f) (directedOn_image.mpr (hDdir.mono fun _ _ h ↦ hmono h)) (f x) hsub'
  exact ⟨d, hdD, fun y ⟨hdy, hxy⟩ ↦ hdU ⟨hmono hdy, hmono hxy⟩⟩

private lemma continuous_withScott_of_semilatticeSup {P Q : Type*} [SemilatticeSup P]
    [SemilatticeSup Q] [IsDirectedComplete P] [IsDirectedComplete Q] {f : P → Q}
    (hcont : StronglyScottContinuous f) :
    Continuous (fun p : WithScott P ↦ WithScott.toScott (f (WithScott.ofScott p))) := by
  rw [stronglyScottContinuous_iff] at hcont
  rw [continuous_def]
  intro S hS
  change IsOpen[scott Q univ] (WithScott.toScott ⁻¹' S) at hS
  rw [← strongScott_eq_scott_of_semilatticeSup Q] at hS
  have hpreOpen : IsOpen[strongScott P] (f ⁻¹' (WithScott.toScott ⁻¹' S)) :=
    WithStrongScott.isOpen_preimage_ofStrongScott.mp
      ((WithStrongScott.isOpen_preimage_ofStrongScott.mpr hS).preimage hcont)
  rw [strongScott_eq_scott_of_semilatticeSup P] at hpreOpen
  exact hpreOpen

private lemma biInter_Ici_inter_Ici_eq_Ici_sup {α : Type*} [SemilatticeSup α] {S : Set α} {u x : α}
    (hu : IsLUB S u) : (⋂ s ∈ S, Ici s) ∩ Ici x = Ici (u ⊔ x) := by
  ext y
  simp only [mem_inter_iff, mem_iInter, mem_Ici, sup_le_iff]
  exact ⟨fun ⟨hyS, hyx⟩ ↦ ⟨hu.2 hyS, hyx⟩, fun ⟨huy, hyx⟩ ↦ ⟨fun s hs ↦ (hu.1 hs).trans huy, hyx⟩⟩

/-- **Characterization of Strongly Scott-Continuous Sup-Homomorphisms**: for a map `f : P → Q`
between directed-complete join-semilattices preserving binary joins, four conditions are
equivalent. -/
theorem stronglyScottContinuous_tfae_of_semilatticeSup
    {P Q : Type*} [SemilatticeSup P] [SemilatticeSup Q]
    [IsDirectedComplete P] [IsDirectedComplete Q]
    {f : P → Q} (hf : ∀ a b : P, f (a ⊔ b) = f a ⊔ f b) :
    List.TFAE
      [StronglyScottContinuous f,
       ∀ U : Set Q, IsStronglyScottOpen U → IsOpen[strongScott P] (f ⁻¹' U),
       ∀ U : Set Q, IsStronglyScottOpen U → IsStronglyScottOpen (f ⁻¹' U),
       ∀ ⦃D : Set P⦄, D.Nonempty → DirectedOn (· ≤ ·) D → ∀ x : P,
         (upperClosure (f '' ((⋂ d ∈ D, Ici d) ∩ Ici x)) : Set Q) =
           (⋂ d ∈ D, Ici (f d)) ∩ Ici (f x)] := by
  tfae_have 1 ↔ 2 := stronglyScottContinuous_iff_preimage_isStronglyScottOpen
  tfae_have 3 → 2 := fun h U hU ↦ isOpen_strongScott_of_isStronglyScottOpen (h U hU)
  tfae_have 4 → 3 := preimage_isStronglyScottOpen_of_upperClosure_image_biInter
  tfae_have 1 → 4 := fun hcont D hDne hDdir x ↦ by
    have hcontScott := continuous_withScott_of_semilatticeSup hcont
    have hsc : ScottContinuous (fun p : WithScott P ↦
        WithScott.toScott (f (WithScott.ofScott p))) :=
      scottContinuousOn_univ.mp
        ((IsScott.scottContinuousOn_iff_continuous (α := WithScott P) (β := WithScott Q)
          (D := univ) fun _ _ _ ↦ mem_univ _).mpr hcontScott)
    have hmono : Monotone f := hcont.monotone
    let u : P := directedSup D hDne hDdir
    have hu : IsLUB D u := isLUB_directedSup hDne hDdir
    have hulub' := hsc hDne hDdir hu
    have hulub : IsLUB (f '' D) (f u) :=
      ⟨by rintro _ ⟨d, hdD, rfl⟩; exact hulub'.1 (mem_image_of_mem _ hdD),
        fun _ hb ↦ hulub'.2 fun _ ⟨d, hdD, hdq⟩ ↦ hdq ▸ hb (mem_image_of_mem f hdD)⟩
    have hR_eq : (⋂ d ∈ D, Ici (f d)) ∩ Ici (f x) = Ici (f u ⊔ f x) := by
      rw [← biInter_image (f := f) (s := D) (g := fun q ↦ Ici q)]
      exact biInter_Ici_inter_Ici_eq_Ici_sup hulub
    rw [biInter_Ici_inter_Ici_eq_Ici_sup hu, hR_eq, ← hf u x]
    ext z
    simp only [SetLike.mem_coe, mem_upperClosure, mem_image, mem_Ici]
    exact ⟨fun ⟨_, ⟨_, hy, rfl⟩, hqz⟩ ↦ (hmono hy).trans hqz,
      fun hz ↦ ⟨f (u ⊔ x), ⟨u ⊔ x, le_rfl, rfl⟩, hz⟩⟩
  tfae_finish

end StronglyScottContinuous

/-! ### 3. Retract Permanence of Strongly Continuous Domains -/

section Retracts

/-- **Retract Permanence of Directed-Completeness under Strong Scott Continuity**: if
`WithStrongScott Q` is a topological retract of `WithStrongScott P` and `P` is directed-complete,
then `Q` is directed-complete. -/
theorem isDirectedComplete_of_withStrongScott_retract {P Q : Type*} [Preorder P] [Preorder Q]
    [IsDirectedComplete P]
    {f : WithStrongScott P → WithStrongScott Q}
    {g : WithStrongScott Q → WithStrongScott P}
    (hf : Continuous f) (hg : Continuous g) (hfg : Function.LeftInverse f g) :
    IsDirectedComplete Q where
  exists_isLUB D hDne hDdir := by
    have hf_mono : Monotone f := monotone_of_continuous_withStrongScott hf
    have hg_mono : Monotone g := monotone_of_continuous_withStrongScott hg
    let D' : Set (WithStrongScott P) := g '' (WithStrongScott.toStrongScott '' D)
    have hD'ne : D'.Nonempty := (hDne.image _).image _
    have hD'dir : DirectedOn (· ≤ ·) D' := by
      rintro _ ⟨_, ⟨y₁, hy₁, rfl⟩, rfl⟩ _ ⟨_, ⟨y₂, hy₂, rfl⟩, rfl⟩
      obtain ⟨y₃, hy₃, hy₁₃, hy₂₃⟩ := hDdir y₁ hy₁ y₂ hy₂
      refine ⟨g (WithStrongScott.toStrongScott y₃),
        ⟨WithStrongScott.toStrongScott y₃, ⟨y₃, hy₃, rfl⟩, rfl⟩,
        hg_mono (WithStrongScott.toStrongScott_le_toStrongScott.mpr hy₁₃),
        hg_mono (WithStrongScott.toStrongScott_le_toStrongScott.mpr hy₂₃)⟩
    let u : WithStrongScott P := directedSup D' hD'ne hD'dir
    have hulub : IsLUB D' u := isLUB_directedSup hD'ne hD'dir
    refine ⟨WithStrongScott.ofStrongScott (f u), fun d hd ↦ ?_, fun b hb ↦ ?_⟩
    · have hgu : g (WithStrongScott.toStrongScott d) ≤ u :=
        hulub.1 ⟨WithStrongScott.toStrongScott d, ⟨d, hd, rfl⟩, rfl⟩
      have hfu : f (g (WithStrongScott.toStrongScott d)) ≤ f u := hf_mono hgu
      rw [hfg (WithStrongScott.toStrongScott d)] at hfu
      exact WithStrongScott.ofStrongScott_le_ofStrongScott.mpr hfu
    · let F : Set (WithStrongScott P) := f ⁻¹' Iic (WithStrongScott.toStrongScott b)
      have hFcl : IsClosed F := isClosed_Iic.preimage hf
      have hFscott : IsClosed[scott (WithStrongScott P) univ] F :=
        IsStrongScott.isClosed_scott_of_isClosed hFcl
      have hFdir : DirSupClosed F := by
        let tS : TopologicalSpace (WithStrongScott P) := scott (WithStrongScott P) univ
        have _ : @IsScott (WithStrongScott P) univ _ tS := ⟨rfl⟩
        exact @IsScott.dirSupClosed_of_isClosed (WithStrongScott P) _ tS F ‹_› hFscott
      have hD'sub : D' ⊆ F := by
        rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩
        change f (g (WithStrongScott.toStrongScott d)) ≤ WithStrongScott.toStrongScott b
        rw [hfg (WithStrongScott.toStrongScott d)]
        exact WithStrongScott.toStrongScott_le_toStrongScott.mpr (hb hd)
      have huF : u ∈ F := hFdir hD'sub hD'ne hD'dir hulub
      exact WithStrongScott.ofStrongScott_le_ofStrongScott.mpr huF

/-- **Retract Permanence of Strong Continuity**: if `WithStrongScott Q` is a topological retract of
`WithStrongScott P` and `P` is strongly continuous, then `Q` is strongly continuous. -/
theorem IsStronglyContinuous.of_retract {P Q : Type*} [Preorder P] [Preorder Q]
    [IsStronglyContinuous P]
    {f : WithStrongScott P → WithStrongScott Q}
    {g : WithStrongScott Q → WithStrongScott P}
    (hf : Continuous f) (hg : Continuous g) (hfg : Function.LeftInverse f g) :
    IsStronglyContinuous Q := by
  exact isStronglyContinuous_iff.mpr ((isStronglyContinuous_iff.mp ‹_›).of_retract hf hg hfg)

/-- **Retract Permanence of Strongly Continuous Domains**: any strong-Scott retract `Q` of a
strongly continuous domain `P` (`IsDirectedComplete P` and `IsStronglyContinuous P`) is itself a
strongly continuous domain (`IsDirectedComplete Q` and `IsStronglyContinuous Q`). -/
theorem isDirectedComplete_and_isStronglyContinuous_of_retract {P Q : Type*}
    [Preorder P] [Preorder Q] [IsDirectedComplete P] [IsStronglyContinuous P]
    {f : WithStrongScott P → WithStrongScott Q}
    {g : WithStrongScott Q → WithStrongScott P}
    (hf : Continuous f) (hg : Continuous g) (hfg : Function.LeftInverse f g) :
    IsDirectedComplete Q ∧ IsStronglyContinuous Q :=
  ⟨isDirectedComplete_of_withStrongScott_retract hf hg hfg,
    IsStronglyContinuous.of_retract hf hg hfg⟩

end Retracts

end Papers.arxiv_2211_07163
