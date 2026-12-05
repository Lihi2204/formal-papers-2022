module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Jardón Santos, "A note on infinite
   partitions of free products of Boolean algebras", arXiv:2202.13451,
   https://arxiv.org/abs/2202.13451. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.BooleanAlgebra.ProductInvariants
public import PaperLib.SetTheory.Cardinal.ContinuumInvariants

/-!
# Preliminaries on Boolean Algebras, Free Products, and Cardinal Invariants

This module formalizes the Section 1 preliminaries, canonical embeddings, errata analyses, and
intended-domain witnesses for Mario Jardón Santos, *A note on infinite partitions of free products
of Boolean algebras*, `arXiv:2202.13451` (`main.tex`), building on
the reusable Layer 3 Boolean-algebra and continuum-invariant libraries in
`PaperLib.Order.BooleanAlgebra` and `PaperLib.SetTheory.Cardinal.ContinuumInvariants`:

1. **Complement centeredness of infinite partitions**: for every infinite partition `P` of a
   Boolean algebra `B`, the elementwise complement family `compl '' P` is centered, admits no
   pseudointersection, and preserves cardinality (`isCenteredFamily_compl_of_isPartition`).
2. **Existence, uniqueness, and nontriviality sharpness of free products**: two nontrivial Boolean
   algebras `A` and `B` admit a free product unique up to order isomorphism
   (`exists_unique_freeProduct`), whereas the trivial algebra `PUnit` paired with `Bool` admits no
   abstract free product (`not_exists_isFreeProduct_punit_bool`).
3. **Induced partitions in free products**: every partition of `A` (or `B`) embeds along
   `FreeProduct.inlHom` (or `FreeProduct.inrHom`) as a partition of `FreeProduct A B` when the
   complementary factor is nontrivial (`isPartition_inlHom_image`, `isPartition_inrHom_image`),
   yielding the pointwise partition upper bound `partitionNumber_freeProduct_le_of_isPartition`.
4. **Rothberger gaps from uncountable partition numbers**: whenever `ℵ₁ ≤ partitionNumber B`,
   splitting any infinite partition `P` into a countably infinite subfamily `𝒜 ⊆ P` and its
   complement `P \ 𝒜` produces a Rothberger gap (`isRothbergerGap_of_isPartition_sdiff`).
5. **Errata formalization and refutation**:
   - *Erratum 1 (unguarded homogeneity)*: omitting `x ≠ ⊥` (`IsHomogeneousUnguarded`) makes every
     nontrivial Boolean algebra—including $\mathcal{P}(\omega)/\mathrm{fin}$—fail homogeneity
     (`not_isHomogeneousUnguarded_of_nontrivial`, `not_isHomogeneousUnguarded_pomegaFin`).
   - *Erratum 2 (unguarded Rothberger gaps)*: omitting `ℬ.Nonempty` (`IsRothbergerGapUnguarded`)
     makes `(𝒜, ∅)` a gap in every infinite Boolean algebra
     (`exists_isRothbergerGapUnguarded_empty_right`), collapsing
     `rothbergerGapNumberUnguarded B = 0` (`rothbergerGapNumberUnguarded_eq_zero`) and refuting the
     identity with `Cardinal.boundingNumber` on $\mathcal{P}(\omega)/\mathrm{fin}$
     (`rothbergerGapNumberUnguarded_pomegaFin_ne_boundingNumber`), whereas the guarded predicate
     excludes `∅` (`not_isRothbergerGap_empty_right`).
6. **Intended-domain joint witness**: `pomegaFin_preliminaries_witness` verifies that
   `(Order.Ideal.finiteIdeal ℕ).BooleanQuotient` ($\mathcal{P}(\omega)/\mathrm{fin}$) simultaneously
   satisfies infiniteness, atomlessness, homogeneity, Rothberger-gap existence, and all Section 1
   cardinal-invariant identities and inequalities.

## Main declarations

- `BooleanAlgebra.isCenteredFamily_compl_of_isPartition`: complements of an infinite partition form
  a centered family without pseudointersection of equal cardinality.
- `BooleanAlgebra.exists_unique_freeProduct`,
  `BooleanAlgebra.not_exists_isFreeProduct_punit_bool`: existence and uniqueness of free products
  of nontrivial Boolean algebras, and sharpness of `[Nontrivial]`.
- `BooleanAlgebra.isPartition_inlHom_image`, `BooleanAlgebra.isPartition_inrHom_image`,
  `BooleanAlgebra.partitionNumber_freeProduct_le_of_isPartition`: canonical embedding of factor
  partitions into `FreeProduct A B`.
- `BooleanAlgebra.isRothbergerGap_of_isPartition_sdiff`: explicit Rothberger gap `(𝒜, P \ 𝒜)`
  associated with a countable subset `𝒜` of an infinite partition `P` when
  `ℵ₁ ≤ partitionNumber B`.
- `BooleanAlgebra.IsHomogeneousUnguarded`,
  `BooleanAlgebra.not_isHomogeneousUnguarded_of_nontrivial`,
  `BooleanAlgebra.not_isHomogeneousUnguarded_pomegaFin`: unguarded homogeneity erratum and its
  refutation on nontrivial Boolean algebras and $\mathcal{P}(\omega)/\mathrm{fin}$.
- `BooleanAlgebra.IsRothbergerGapUnguarded`, `BooleanAlgebra.rothbergerGapNumberUnguarded`,
  `BooleanAlgebra.exists_isRothbergerGapUnguarded_empty_right`,
  `BooleanAlgebra.rothbergerGapNumberUnguarded_eq_zero`,
  `BooleanAlgebra.rothbergerGapNumberUnguarded_pomegaFin_ne_boundingNumber`,
  `BooleanAlgebra.not_isRothbergerGap_empty_right`: unguarded Rothberger-gap erratum and collapse to
  zero versus the corrected nonempty-right-side guard.
- `BooleanAlgebra.pomegaFin_preliminaries_witness`: joint intended-domain non-vacuity witness on
  `(Order.Ideal.finiteIdeal ℕ).BooleanQuotient`.

## Source correspondence

- `main.tex` (Section 1, lines 35–80):
  - Definitions of disjoint family, partition, centered family, pseudointersection, $\mathfrak{a}$,
    and $\mathfrak{p}$ (lines 37–39): `BooleanAlgebra.IsDisjointFamily`,
    `BooleanAlgebra.IsPartition`, `BooleanAlgebra.IsCenteredFamily`,
    `BooleanAlgebra.IsPseudointersection`, `BooleanAlgebra.HasPseudointersection`,
    `BooleanAlgebra.partitionNumber`, `BooleanAlgebra.pseudointersectionNumber`.
  - Complements of an infinite partition and $\mathfrak{p}(A) \le \mathfrak{a}(A)$ (line 41):
    `BooleanAlgebra.isCenteredFamily_compl_of_isPartition`,
    `BooleanAlgebra.pseudointersectionNumber_le_partitionNumber`.
  - Free product characterization, existence, and uniqueness (lines 43–45):
    `BooleanAlgebra.IsFreeProduct`, `BooleanAlgebra.FreeProduct`,
    `BooleanAlgebra.exists_unique_freeProduct`,
    `BooleanAlgebra.not_exists_isFreeProduct_punit_bool`.
  - Pseudointersection free-product identity and induced partitions (line 47):
    `BooleanAlgebra.pseudointersectionNumber_freeProduct_eq_min`,
    `BooleanAlgebra.isPartition_inlHom_image`, `BooleanAlgebra.isPartition_inrHom_image`,
    `BooleanAlgebra.partitionNumber_freeProduct_le_of_isPartition`,
    `BooleanAlgebra.partitionNumber_freeProduct_le_min`.
  - `pregunta_monk` (lines 49–52): `BooleanAlgebra.MonkFreeProductPartitionProblem`.
  - `cota1` and counterexample constraints (lines 56–62):
    `BooleanAlgebra.jardon_partitionNumber_freeProduct_lower_bound`,
    `BooleanAlgebra.partitionNumber_eq_aleph0_iff_pseudointersectionNumber_eq_aleph0`,
    `BooleanAlgebra.monk_freeProduct_counterexample_bounds`.
  - Homogeneous Boolean algebras and $\mathcal{P}(\omega)/\mathrm{fin}$ (lines 64–68):
    `BooleanAlgebra.IsHomogeneous`, `BooleanAlgebra.isHomogeneous_pomegaFin`,
    `BooleanAlgebra.IsHomogeneousUnguarded`,
    `BooleanAlgebra.not_isHomogeneousUnguarded_of_nontrivial`,
    `BooleanAlgebra.not_isHomogeneousUnguarded_pomegaFin`.
  - Atomless Boolean algebras, splitting families, and $\mathfrak{s}(A)$ (lines 70–72):
    `IsAtomless`, `BooleanAlgebra.IsSplittingFamily`, `BooleanAlgebra.splittingNumber`.
  - Rothberger gaps and $\mathfrak{b}(A)$ (lines 75–77): `BooleanAlgebra.IsRothbergerGap`,
    `BooleanAlgebra.HasRothbergerGap`, `BooleanAlgebra.rothbergerGapNumber`,
    `BooleanAlgebra.IsRothbergerGapUnguarded`, `BooleanAlgebra.rothbergerGapNumberUnguarded`,
    `BooleanAlgebra.rothbergerGapNumberUnguarded_eq_zero`,
    `BooleanAlgebra.not_isRothbergerGap_empty_right`.
  - $\mathfrak{p}(A) \le \mathfrak{s}(A)$ and partition-split Rothberger gaps yielding
    $\mathfrak{b}(A) \le \mathfrak{a}(A)$ (line 79):
    `BooleanAlgebra.pseudointersectionNumber_le_splittingNumber`,
    `BooleanAlgebra.isRothbergerGap_of_isPartition_sdiff`,
    `BooleanAlgebra.hasRothbergerGap_of_aleph_one_le_partitionNumber`,
    `BooleanAlgebra.rothbergerGapNumber_le_partitionNumber`.

## Formalization notes

1. **Unguarded homogeneity (`main.tex` lines 64–66)**: the informal definition quantifies over all
   $x \in A$ rather than $x \in A^+$ ($x \neq \bot$). At $x = \bot$, the principal interval
   `Set.Iic (⊥ : B)` is a subsingleton, so `IsHomogeneousUnguarded B` is false for every nontrivial
   Boolean algebra (`not_isHomogeneousUnguarded_of_nontrivial`), contradicting the paper's immediate
   example $\mathcal{P}(\omega)/\mathrm{fin}$ (`not_isHomogeneousUnguarded_pomegaFin`). Layer 3's
   `BooleanAlgebra.IsHomogeneous` supplies the standard `a ≠ ⊥` guard.
2. **Unguarded Rothberger gaps (`main.tex` lines 75–77)**: the informal definition omits
   $\mathcal{B} \neq \emptyset$ (`ℬ.Nonempty`). Without this guard (`IsRothbergerGapUnguarded`),
   every infinite Boolean algebra admits a gap `(𝒜, ∅)` obtained by adjoining `⊤` to a countably
   infinite subset of `B \ {⊥}` (`exists_isRothbergerGapUnguarded_empty_right`), collapsing
   `rothbergerGapNumberUnguarded B = 0` (`rothbergerGapNumberUnguarded_eq_zero`) and contradicting
   $\mathfrak{b}(\mathcal{P}(\omega)/\mathrm{fin}) = \mathfrak{b} \ge \aleph_1$
   (`rothbergerGapNumberUnguarded_pomegaFin_ne_boundingNumber`). Layer 3's
   `BooleanAlgebra.IsRothbergerGap` includes `ℬ.Nonempty` (`not_isRothbergerGap_empty_right`).
-/

@[expose] public section

universe u

open scoped Cardinal

namespace Papers.arxiv_2202_13451

namespace BooleanAlgebra

open _root_.BooleanAlgebra

/-! ### Complements of infinite partitions -/

section PartitionComplements

/-- For every infinite partition `P` of a Boolean algebra `B`, the elementwise complement family
`compl '' P` is a centered family with no pseudointersection satisfying `#(compl '' P) = #P`. -/
theorem isCenteredFamily_compl_of_isPartition {B : Type u} [BooleanAlgebra B] {P : Set B}
    (hP : IsPartition P) (hPinf : P.Infinite) :
    IsCenteredFamily (compl '' P) ∧ ¬ HasPseudointersection (compl '' P) ∧
      #(compl '' P) = #P := by
  obtain ⟨hPdisjFam, hPcover⟩ := (isPartition_iff P).mp hP
  obtain ⟨hPbot, hPdisj⟩ := (isDisjointFamily_iff P).mp hPdisjFam
  refine ⟨(isCenteredFamily_iff (compl '' P)).mpr ⟨?_, ?_⟩, ?_,
    Cardinal.mk_image_eq compl_injective⟩
  · rintro ⟨a, haP, ha0⟩
    have hat : a = ⊤ := compl_eq_bot.mp ha0
    obtain ⟨b, hbP, hba⟩ := (hPinf.sdiff (Set.finite_singleton a)).nonempty
    have hdisj : Disjoint a b := hPdisj haP hbP (fun heq ↦ hba (heq ▸ Set.mem_singleton a))
    rw [hat, top_disjoint] at hdisj
    exact hPbot (hdisj ▸ hbP)
  · intro G hGF _ hinf
    classical
    choose pre hpreP hpreEq using fun x : G ↦ hGF x.2
    have hfin_pre : (Set.range pre).Finite := Set.finite_range pre
    obtain ⟨p, hpP, hp_not⟩ := (hPinf.sdiff hfin_pre).nonempty
    have hp_le : p ≤ G.inf id := Finset.le_inf fun x hx ↦ by
      have hne : p ≠ pre ⟨x, hx⟩ := fun heq ↦ hp_not ⟨⟨x, hx⟩, heq.symm⟩
      have hdisj : Disjoint p (pre ⟨x, hx⟩) := hPdisj hpP (hpreP ⟨x, hx⟩) hne
      have hx_eq : (pre ⟨x, hx⟩)ᶜ = x := hpreEq ⟨x, hx⟩
      change p ≤ x
      rw [← hx_eq, le_compl_iff_disjoint_right]
      exact hdisj
    rw [hinf, le_bot_iff] at hp_le
    exact hPbot (hp_le ▸ hpP)
  · rw [hasPseudointersection_iff]
    rintro ⟨x, hx⟩
    obtain ⟨hx0, hxa⟩ := (isPseudointersection_iff (compl '' P) x).mp hx
    obtain ⟨p, hpP, hdisj⟩ := hPcover x hx0
    exact hdisj (le_compl_iff_disjoint_left.mp (hxa pᶜ ⟨p, hpP, rfl⟩))

end PartitionComplements

/-! ### Free product existence, uniqueness, and induced partitions -/

section FreeProductPreliminaries

/-- Existence and uniqueness up to order isomorphism of the free product of two nontrivial Boolean
algebras `A` and `B`. -/
theorem exists_unique_freeProduct {A B : Type u} [BooleanAlgebra A] [BooleanAlgebra B]
    [Nontrivial A] [Nontrivial B] :
    (∃ (C : Type u) (_ : BooleanAlgebra C) (ι₁ : BoundedLatticeHom A C)
      (ι₂ : BoundedLatticeHom B C), IsFreeProduct ι₁ ι₂) ∧
      ∀ (C₁ C₂ : Type u) [BooleanAlgebra C₁] [BooleanAlgebra C₂]
        (ι₁₁ : BoundedLatticeHom A C₁) (ι₁₂ : BoundedLatticeHom B C₁)
        (ι₂₁ : BoundedLatticeHom A C₂) (ι₂₂ : BoundedLatticeHom B C₂),
        IsFreeProduct ι₁₁ ι₁₂ → IsFreeProduct ι₂₁ ι₂₂ → Nonempty (C₁ ≃o C₂) :=
  ⟨⟨FreeProduct A B, inferInstance, FreeProduct.inlHom, FreeProduct.inrHom,
      FreeProduct.isFreeProduct⟩,
    fun _ _ _ _ _ _ _ _ h₁ h₂ ↦
      ⟨h₁.orderIsoFreeProduct.trans h₂.orderIsoFreeProduct.symm⟩⟩

/-- Sharpness of `[Nontrivial]` in `exists_unique_freeProduct`: there is no Boolean algebra `C`
admitting injective bounded lattice homomorphisms from both `PUnit` and `Bool`, because `⊥ = ⊤` in
`PUnit` forces `⊥ = ⊤` in `C`. -/
theorem not_exists_isFreeProduct_punit_bool :
    ¬ ∃ (C : Type) (_ : BooleanAlgebra C) (ι₁ : BoundedLatticeHom PUnit C)
      (ι₂ : BoundedLatticeHom Bool C), IsFreeProduct ι₁ ι₂ := by
  rintro ⟨C, _, ι₁, ι₂, h⟩
  obtain ⟨_, hinj₂, _, _⟩ := (isFreeProduct_def ι₁ ι₂).mp h
  have hbot_top : (⊥ : C) = ⊤ := by
    rw [← map_bot ι₁, Subsingleton.elim (⊥ : PUnit) ⊤, map_top]
  have hbool : (⊥ : Bool) = ⊤ := hinj₂ (by rw [map_bot, map_top, hbot_top])
  exact bot_ne_top hbool

/-- Every partition `P` of `A` embeds via `FreeProduct.inlHom` as a partition of `FreeProduct A B`
whenever `B` is nontrivial. -/
theorem isPartition_inlHom_image {A B : Type u} [BooleanAlgebra A] [BooleanAlgebra B]
    [Nontrivial B] {P : Set A} (hP : IsPartition P) :
    IsPartition (FreeProduct.inlHom (B := B) '' P) := by
  have hinj : Function.Injective (FreeProduct.inlHom (A := A) (B := B)) :=
    FreeProduct.inlHom_injective
  obtain ⟨hPdisjFam, hPcover⟩ := (isPartition_iff P).mp hP
  obtain ⟨hPbot, hPdisj⟩ := (isDisjointFamily_iff P).mp hPdisjFam
  rw [isPartition_iff, isDisjointFamily_iff]
  refine ⟨⟨?_, ?_⟩, fun c hc ↦ ?_⟩
  · rintro ⟨a, haP, ha0⟩
    exact hPbot ((hinj (ha0.trans (map_bot FreeProduct.inlHom).symm)) ▸ haP)
  · rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩ hne
    have hdisj : Disjoint a₁ a₂ := hPdisj ha₁ ha₂ fun heq ↦ hne (congrArg _ heq)
    exact disjoint_iff.mpr (by rw [← map_inf, disjoint_iff.mp hdisj, map_bot])
  · obtain ⟨u, v, hu, hv, hle⟩ := FreeProduct.exists_rect_le_of_ne_bot hc
    obtain ⟨a, haP, hau⟩ := hPcover u hu
    refine ⟨FreeProduct.inlHom a, ⟨a, haP, rfl⟩, fun hdisj ↦ hau (disjoint_iff.mpr ?_)⟩
    have hrect_le : FreeProduct.rect (a ⊓ u) v ≤ FreeProduct.inlHom a ⊓ c := by
      rw [FreeProduct.rect_def, map_inf, inf_assoc, ← FreeProduct.rect_def]
      exact le_inf inf_le_left (inf_le_right.trans hle)
    rw [disjoint_iff.mp hdisj, le_bot_iff, FreeProduct.rect_eq_bot_iff] at hrect_le
    exact hrect_le.resolve_right hv

/-- Every partition `P` of `B` embeds via `FreeProduct.inrHom` as a partition of `FreeProduct A B`
whenever `A` is nontrivial. -/
theorem isPartition_inrHom_image {A B : Type u} [BooleanAlgebra A] [BooleanAlgebra B]
    [Nontrivial A] {P : Set B} (hP : IsPartition P) :
    IsPartition (FreeProduct.inrHom (A := A) '' P) := by
  have himg : (FreeProduct.comm (A := B) (B := A)) '' (FreeProduct.inlHom (B := A) '' P) =
      FreeProduct.inrHom (A := A) '' P := by
    rw [Set.image_image]
    exact Set.image_congr fun b _ ↦ FreeProduct.comm_inl b
  rw [← himg, OrderIso.isPartition_image]
  exact isPartition_inlHom_image hP

/-- Every infinite partition `P` of `A` bounds `partitionNumber (FreeProduct A B) ≤ #P` whenever
`B` is nontrivial. -/
theorem partitionNumber_freeProduct_le_of_isPartition {A B : Type u} [BooleanAlgebra A]
    [BooleanAlgebra B] [Nontrivial B] {P : Set A} (hP : IsPartition P) (hPinf : P.Infinite) :
    partitionNumber (FreeProduct A B) ≤ #P := by
  have hinj : Function.Injective (FreeProduct.inlHom (A := A) (B := B)) :=
    FreeProduct.inlHom_injective
  have hQ : IsPartition (FreeProduct.inlHom (B := B) '' P) := isPartition_inlHom_image hP
  have hQinf : (FreeProduct.inlHom (B := B) '' P).Infinite := hPinf.image hinj.injOn
  exact (partitionNumber_le_of_isPartition hQ hQinf).trans_eq (Cardinal.mk_image_eq hinj)

end FreeProductPreliminaries

/-! ### Rothberger gaps from infinite partitions -/

section PartitionRothbergerGaps

/-- In a Boolean algebra `B` satisfying `ℵ₁ ≤ partitionNumber B`, splitting any infinite partition
`P` into a countably infinite subset `𝒜 ⊆ P` (`#𝒜 = ℵ₀`) and its complement `P \ 𝒜` produces a
Rothberger gap `(𝒜, P \ 𝒜)`. -/
theorem isRothbergerGap_of_isPartition_sdiff {B : Type u} [BooleanAlgebra B]
    (hB : ℵ₁ ≤ partitionNumber B) {P : Set B} (hP : IsPartition P) (hPinf : P.Infinite)
    {𝒜 : Set B} (h𝒜sub : 𝒜 ⊆ P) (h𝒜card : #𝒜 = ℵ₀) :
    IsRothbergerGap 𝒜 (P \ 𝒜) := by
  obtain ⟨hPdisjFam, hPcover⟩ := (isPartition_iff P).mp hP
  obtain ⟨hPbot, hPdisj⟩ := (isDisjointFamily_iff P).mp hPdisjFam
  have hℬ_ne : (P \ 𝒜).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hPcard : #P ≤ ℵ₀ := (Cardinal.mk_le_mk_of_subset hemp).trans_eq h𝒜card
    have hlt : partitionNumber B < ℵ₁ :=
      Cardinal.lt_aleph_one_iff.mpr ((partitionNumber_le_of_isPartition hP hPinf).trans hPcard)
    exact hlt.not_ge hB
  rw [isRothbergerGap_iff]
  refine ⟨fun h0 ↦ hPbot (h𝒜sub h0), fun h0 ↦ hPbot h0.1, h𝒜card, hℬ_ne, ?_, ?_⟩
  · intro a ha b hb
    exact hPdisj (h𝒜sub ha) hb.1 (fun heq ↦ hb.2 (heq ▸ ha))
  · rintro ⟨c, hc0, hca, hcb⟩
    let Q : Set B := insert c 𝒜
    have hQ_disj : IsDisjointFamily Q := (isDisjointFamily_iff Q).mpr ⟨?_, ?_⟩
    · have hQ_part : IsPartition Q := (isPartition_iff Q).mpr ⟨hQ_disj, fun x hx0 ↦ ?_⟩
      · have hQ_inf : Q.Infinite :=
          (Cardinal.aleph0_le_mk_set.mp h𝒜card.ge).mono (Set.subset_insert _ _)
        have hQ_card : #Q ≤ ℵ₀ := by
          calc
            #Q ≤ #𝒜 + 1 := Cardinal.mk_insert_le
            _ = ℵ₀ + 1 := by rw [h𝒜card]
            _ = ℵ₀ := Cardinal.add_one_eq le_rfl
        have hlt : partitionNumber B < ℵ₁ :=
          Cardinal.lt_aleph_one_iff.mpr
            ((partitionNumber_le_of_isPartition hQ_part hQ_inf).trans hQ_card)
        exact hlt.not_ge hB
      · obtain ⟨p, hpP, hpx⟩ := hPcover x hx0
        by_cases hp𝒜 : p ∈ 𝒜
        · exact ⟨p, Set.mem_insert_of_mem _ hp𝒜, hpx⟩
        · exact ⟨c, Set.mem_insert _ _, fun hdisj ↦ hpx (hdisj.mono_left (hcb p ⟨hpP, hp𝒜⟩))⟩
    · change ⊥ ∉ insert c 𝒜
      rw [Set.mem_insert_iff, not_or]
      exact ⟨hc0.symm, fun h0 ↦ hPbot (h𝒜sub h0)⟩
    · rw [Set.pairwise_insert_of_symm]
      exact ⟨hPdisj.mono h𝒜sub, fun a ha _ ↦ (hca a ha).symm⟩

end PartitionRothbergerGaps

/-! ### Erratum 1: unguarded homogeneity -/

section ErratumHomogeneity

/-- Literal unguarded homogeneity predicate requiring `Set.Iic x ≃o B` for *every* `x : B`
(including `x = ⊥`, omitting the `x ≠ ⊥` guard of `BooleanAlgebra.IsHomogeneous`). -/
def IsHomogeneousUnguarded (B : Type*) [BooleanAlgebra B] : Prop :=
  ∀ x : B, Nonempty (Set.Iic x ≃o B)

/-- Definitional formula for `BooleanAlgebra.IsHomogeneousUnguarded`. -/
theorem isHomogeneousUnguarded_def (B : Type*) [BooleanAlgebra B] :
    IsHomogeneousUnguarded B = ∀ x : B, Nonempty (Set.Iic x ≃o B) := rfl

@[simp, grind =]
theorem isHomogeneousUnguarded_iff (B : Type*) [BooleanAlgebra B] :
    IsHomogeneousUnguarded B ↔ ∀ x : B, Nonempty (Set.Iic x ≃o B) := Iff.rfl

/-- No nontrivial Boolean algebra satisfies `IsHomogeneousUnguarded`, because `Set.Iic (⊥ : B)` is
a subsingleton and therefore cannot be order-isomorphic to a nontrivial `B`. -/
theorem not_isHomogeneousUnguarded_of_nontrivial {B : Type*} [BooleanAlgebra B] [Nontrivial B] :
    ¬ IsHomogeneousUnguarded B := by
  intro h
  obtain ⟨e⟩ := (isHomogeneousUnguarded_iff B).mp h ⊥
  have hsub : Subsingleton (Set.Iic (⊥ : B)) :=
    ⟨fun x y ↦ Subtype.ext ((le_bot_iff.mp x.2).trans (le_bot_iff.mp y.2).symm)⟩
  exact bot_ne_top (e.symm.injective (Subsingleton.elim (e.symm ⊥) (e.symm ⊤)))

/-- In particular, $\mathcal{P}(\omega)/\mathrm{fin}$ fails `IsHomogeneousUnguarded`, confirming
that the `x ≠ ⊥` guard in `BooleanAlgebra.IsHomogeneous` is essential. -/
theorem not_isHomogeneousUnguarded_pomegaFin :
    ¬ IsHomogeneousUnguarded (Order.Ideal.finiteIdeal ℕ).BooleanQuotient :=
  not_isHomogeneousUnguarded_of_nontrivial

end ErratumHomogeneity

/-! ### Erratum 2: unguarded Rothberger gaps -/

section ErratumRothbergerGap

/-- Literal unguarded Rothberger-gap predicate omitting `ℬ.Nonempty` from
`BooleanAlgebra.IsRothbergerGap`. -/
def IsRothbergerGapUnguarded {B : Type u} [BooleanAlgebra B] (𝒜 ℬ : Set B) : Prop :=
  (⊥ ∉ 𝒜) ∧ (⊥ ∉ ℬ) ∧ #𝒜 = ℵ₀ ∧
    (∀ a ∈ 𝒜, ∀ b ∈ ℬ, Disjoint a b) ∧
    ¬ ∃ c : B, c ≠ ⊥ ∧ (∀ a ∈ 𝒜, Disjoint a c) ∧ ∀ b ∈ ℬ, b ≤ c

/-- Definitional formula for `BooleanAlgebra.IsRothbergerGapUnguarded`. -/
theorem isRothbergerGapUnguarded_def {B : Type u} [BooleanAlgebra B] (𝒜 ℬ : Set B) :
    IsRothbergerGapUnguarded 𝒜 ℬ =
      ((⊥ ∉ 𝒜) ∧ (⊥ ∉ ℬ) ∧ #𝒜 = ℵ₀ ∧
        (∀ a ∈ 𝒜, ∀ b ∈ ℬ, Disjoint a b) ∧
        ¬ ∃ c : B, c ≠ ⊥ ∧ (∀ a ∈ 𝒜, Disjoint a c) ∧ ∀ b ∈ ℬ, b ≤ c) := rfl

@[simp, grind =]
theorem isRothbergerGapUnguarded_iff {B : Type u} [BooleanAlgebra B] (𝒜 ℬ : Set B) :
    IsRothbergerGapUnguarded 𝒜 ℬ ↔
      (⊥ ∉ 𝒜) ∧ (⊥ ∉ ℬ) ∧ #𝒜 = ℵ₀ ∧
        (∀ a ∈ 𝒜, ∀ b ∈ ℬ, Disjoint a b) ∧
        ¬ ∃ c : B, c ≠ ⊥ ∧ (∀ a ∈ 𝒜, Disjoint a c) ∧ ∀ b ∈ ℬ, b ≤ c := Iff.rfl

/-- Unguarded Rothberger gap number taking the infimum of `#ℬ` over `IsRothbergerGapUnguarded`. -/
noncomputable def rothbergerGapNumberUnguarded (B : Type u) [BooleanAlgebra B] : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∃ 𝒜 ℬ : Set B, IsRothbergerGapUnguarded 𝒜 ℬ ∧ #ℬ = κ}

/-- Definitional formula for `BooleanAlgebra.rothbergerGapNumberUnguarded`. -/
theorem rothbergerGapNumberUnguarded_def (B : Type u) [BooleanAlgebra B] :
    rothbergerGapNumberUnguarded B =
      sInf {κ : Cardinal.{u} | ∃ 𝒜 ℬ : Set B, IsRothbergerGapUnguarded 𝒜 ℬ ∧ #ℬ = κ} := rfl

/-- Every infinite Boolean algebra `B` admits an unguarded Rothberger gap `(𝒜, ∅)` obtained by
adjoining `⊤` to a countably infinite subset of `B \ {⊥}`. -/
theorem exists_isRothbergerGapUnguarded_empty_right {B : Type u} [BooleanAlgebra B] [Infinite B] :
    ∃ 𝒜 : Set B, IsRothbergerGapUnguarded 𝒜 (∅ : Set B) := by
  let U : Set B := Set.univ \ {⊥}
  have hU_inf : U.Infinite := Set.infinite_univ.sdiff (Set.finite_singleton ⊥)
  let f : ℕ ↪ U := hU_inf.natEmbedding
  let S : Set B := Set.range fun n : ℕ ↦ (f n).1
  have hS_bot : ⊥ ∉ S := by
    rintro ⟨n, hn⟩
    exact (f n).2.2 hn
  have hS_inj : Function.Injective fun n : ℕ ↦ (f n).1 :=
    Subtype.val_injective.comp f.injective
  have hS_card : #S = ℵ₀ := by
    have hlift := Cardinal.mk_range_eq_of_injective hS_inj
    have h1 : Cardinal.lift.{0} #S = ℵ₀ := by
      simpa only [Cardinal.mk_denumerable ℕ, Cardinal.lift_aleph0] using hlift
    simpa only [Cardinal.lift_eq_aleph0] using h1
  let 𝒜 : Set B := insert ⊤ S
  have h𝒜_bot : ⊥ ∉ 𝒜 := by
    change ⊥ ∉ insert ⊤ S
    rw [Set.mem_insert_iff, not_or]
    exact ⟨bot_ne_top, hS_bot⟩
  have h𝒜_card : #𝒜 = ℵ₀ := by
    refine le_antisymm ?_ ?_
    · calc
        #𝒜 ≤ #S + 1 := Cardinal.mk_insert_le
        _ = ℵ₀ + 1 := by rw [hS_card]
        _ = ℵ₀ := Cardinal.add_one_eq le_rfl
    · exact hS_card.symm.trans_le (Cardinal.mk_le_mk_of_subset (Set.subset_insert ⊤ S))
  refine ⟨𝒜, (isRothbergerGapUnguarded_iff 𝒜 ∅).mpr
    ⟨h𝒜_bot, Set.notMem_empty ⊥, h𝒜_card, fun _ _ _ hb ↦ False.elim hb, ?_⟩⟩
  rintro ⟨c, hc0, hca, -⟩
  exact hc0 (top_disjoint.mp (hca ⊤ (Set.mem_insert ⊤ S)))

/-- Because `(𝒜, ∅)` satisfies `IsRothbergerGapUnguarded` in every infinite Boolean algebra `B`,
the unguarded invariant `rothbergerGapNumberUnguarded B` collapses to `0`. -/
theorem rothbergerGapNumberUnguarded_eq_zero {B : Type u} [BooleanAlgebra B] [Infinite B] :
    rothbergerGapNumberUnguarded B = 0 := by
  obtain ⟨𝒜, h𝒜⟩ := exists_isRothbergerGapUnguarded_empty_right (B := B)
  rw [rothbergerGapNumberUnguarded_def]
  exact le_bot_iff.mp (csInf_le' ⟨𝒜, ∅, h𝒜, Cardinal.mk_eq_zero _⟩)

/-- On $\mathcal{P}(\omega)/\mathrm{fin}$, `rothbergerGapNumberUnguarded` equals `0` and therefore
differs from `Cardinal.boundingNumber` ($\aleph_1 \le \mathfrak{b}$), demonstrating the necessity of
`ℬ.Nonempty` in `BooleanAlgebra.IsRothbergerGap`. -/
theorem rothbergerGapNumberUnguarded_pomegaFin_ne_boundingNumber :
    rothbergerGapNumberUnguarded (Order.Ideal.finiteIdeal ℕ).BooleanQuotient ≠
      Cardinal.boundingNumber := by
  have hinf : Infinite (Order.Ideal.finiteIdeal ℕ).BooleanQuotient := infinite_pomegaFin
  rw [rothbergerGapNumberUnguarded_eq_zero]
  exact ((Cardinal.aleph_pos 1).trans_le Cardinal.aleph_one_le_boundingNumber).ne

/-- With the guarded predicate `BooleanAlgebra.IsRothbergerGap`, no pair `(𝒜, ∅)` is a Rothberger
gap. -/
theorem not_isRothbergerGap_empty_right {B : Type u} [BooleanAlgebra B] (𝒜 : Set B) :
    ¬ IsRothbergerGap 𝒜 (∅ : Set B) := fun h ↦
  Set.not_nonempty_empty ((isRothbergerGap_iff 𝒜 ∅).mp h).2.2.2.1

end ErratumRothbergerGap

/-! ### Intended-domain joint non-vacuity witness -/

section IntendedDomainWitness

/-- Intended-domain joint non-vacuity witness: the quotient Boolean algebra
`(Order.Ideal.finiteIdeal ℕ).BooleanQuotient` ($\mathcal{P}(\omega)/\mathrm{fin}$) simultaneously
satisfies infiniteness, atomlessness, homogeneity, Rothberger-gap existence, the classical
identities $\mathfrak{b}(\mathcal{P}(\omega)/\mathrm{fin}) = \mathfrak{b}$,
$\mathfrak{s}(\mathcal{P}(\omega)/\mathrm{fin}) = \mathfrak{s}$, and
$\mathfrak{a}(\mathcal{P}(\omega)/\mathrm{fin}) = \mathfrak{a}$, and the inequalities
$\aleph_1 \le \mathfrak{p}(\mathcal{P}(\omega)/\mathrm{fin}) \le
\mathfrak{s}(\mathcal{P}(\omega)/\mathrm{fin})$ and
$\mathfrak{b}(\mathcal{P}(\omega)/\mathrm{fin}) \le
\mathfrak{a}(\mathcal{P}(\omega)/\mathrm{fin})$. -/
theorem pomegaFin_preliminaries_witness :
    Infinite (Order.Ideal.finiteIdeal ℕ).BooleanQuotient ∧
      IsAtomless (Order.Ideal.finiteIdeal ℕ).BooleanQuotient ∧
      IsHomogeneous (Order.Ideal.finiteIdeal ℕ).BooleanQuotient ∧
      ℵ₁ ≤ pseudointersectionNumber (Order.Ideal.finiteIdeal ℕ).BooleanQuotient ∧
      pseudointersectionNumber (Order.Ideal.finiteIdeal ℕ).BooleanQuotient ≤
        splittingNumber (Order.Ideal.finiteIdeal ℕ).BooleanQuotient ∧
      HasRothbergerGap (Order.Ideal.finiteIdeal ℕ).BooleanQuotient ∧
      rothbergerGapNumber (Order.Ideal.finiteIdeal ℕ).BooleanQuotient =
        Cardinal.boundingNumber ∧
      splittingNumber (Order.Ideal.finiteIdeal ℕ).BooleanQuotient =
        Cardinal.splittingNumber ∧
      partitionNumber (Order.Ideal.finiteIdeal ℕ).BooleanQuotient =
        Cardinal.almostDisjointnessNumber ∧
      rothbergerGapNumber (Order.Ideal.finiteIdeal ℕ).BooleanQuotient ≤
        partitionNumber (Order.Ideal.finiteIdeal ℕ).BooleanQuotient := by
  have hatomless : IsAtomless (Order.Ideal.finiteIdeal ℕ).BooleanQuotient := isAtomless_pomegaFin
  have ha_ge : ℵ₁ ≤ partitionNumber (Order.Ideal.finiteIdeal ℕ).BooleanQuotient :=
    partitionNumber_pomegaFin_eq.symm ▸ Cardinal.aleph_one_le_almostDisjointnessNumber
  exact ⟨infinite_pomegaFin, hatomless, isHomogeneous_pomegaFin,
    aleph_one_le_pseudointersectionNumber_pomegaFin,
    pseudointersectionNumber_le_splittingNumber,
    hasRothbergerGap_pomegaFin,
    rothbergerGapNumber_pomegaFin_eq,
    splittingNumber_pomegaFin_eq,
    partitionNumber_pomegaFin_eq,
    rothbergerGapNumber_le_partitionNumber ha_ge⟩

end IntendedDomainWitness

end BooleanAlgebra

end Papers.arxiv_2202_13451
