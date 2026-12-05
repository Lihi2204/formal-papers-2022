module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guojun Wu, Luoshan Xu, "Representations of
   Domains via CF-approximation Spaces", arXiv:2211.17099, https://arxiv.org/abs/2211.17099,
   DOI: https://doi.org/10.46298/entics.10420. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_17099.DomainPosets

/-!
# Abstract Bases and Round Ideal Completions

This module formalizes fully transitive relations, abstract bases, round ideals, and canonical order
isomorphisms between continuous domains and round ideal completions in Section 2 (*Preliminaries*,
lines 210–252) of Wu and Xu, *Representations of Domains via CF-approximation Spaces*
(`arXiv:2211.17099v2`), proved under standard Lean axioms.

## Main declarations

- `IsFullyTransitive`, `AbstractBasis`, `AbstractBasis.lowerCone`: fully transitive relations,
  abstract bases, and lower cones.
- `IsRoundIdeal`, `RoundIdeal`, `AbstractBasis.principalRoundIdeal`,
  `RoundIdeal.instIsDirectedComplete`, `RoundIdeal.instIsContinuousPreorder`,
  `RoundIdeal.isContinuousDomain`: round ideals and continuous-domain structure of $RI(B)$.
- `IsDomainBasis.toAbstractBasis`, `IsDomainBasis.roundIdealOrderIso`, `wayBelowAbstractBasis`,
  `roundIdealWayBelowOrderIso`: induced abstract bases on domain bases and continuous domains, and
  canonical order isomorphisms $RI(B, \ll) \simeq_o P$ and $RI(P, \ll) \simeq_o P$.

## Source correspondence

Cites `Wu-Xu-repDomain-final.tex`, Section 2 (lines 210–252):

- Lines 210–241 and `\label{cy-gbase-idl}` (Definitions 2.4–2.5 and Proposition 2.6, line 249):
  `IsFullyTransitive`, `isFullyTransitive_def`, `isFullyTransitive_iff`,
  `IsFullyTransitive.trans`, `IsFullyTransitive.exists_rel_left`,
  `IsFullyTransitive.exists_between`, `IsFullyTransitive.exists_between_pair`, `AbstractBasis`,
  `AbstractBasis.trans`, `AbstractBasis.exists_rel_left`, `AbstractBasis.exists_between`,
  `AbstractBasis.exists_between_pair`, `AbstractBasis.lowerCone`, `AbstractBasis.lowerCone_def`,
  `AbstractBasis.mem_lowerCone_iff`, `IsRoundIdeal`, `isRoundIdeal_def`, `isRoundIdeal_iff`,
  `AbstractBasis.isRoundIdeal_lowerCone`, `RoundIdeal`, `RoundIdeal.le_iff_subset`,
  `RoundIdeal.coe_mk`, `RoundIdeal.mem_mk`, `RoundIdeal.nonempty`, `RoundIdeal.lower`,
  `RoundIdeal.directed_rel`, `AbstractBasis.principalRoundIdeal`,
  `AbstractBasis.mem_principalRoundIdeal_iff`, `RoundIdeal.instIsDirectedComplete`,
  `RoundIdeal.mem_iff_exists_mem_of_isLUB`, `RoundIdeal.wayBelow_principalRoundIdeal_of_mem`,
  `RoundIdeal.instIsContinuousPreorder`, `RoundIdeal.isContinuousDomain`,
  `RoundIdeal.orderIsoOfRelEquiv`, `IsDomainBasis.isFullyTransitive_wayBelow`,
  `IsDomainBasis.toAbstractBasis`, `IsDomainBasis.roundIdealOrderIso`, `wayBelowAbstractBasis`,
  `wayBelowAbstractBasis_rel`, `roundIdealWayBelowOrderIso`.
-/

@[expose] public section

universe u v

open Set

namespace Papers.arxiv_2211_17099

/-- A binary relation `r` on `B` is *fully transitive* if it is transitive and satisfies strong
interpolation for every finite subset `F ⊆ B`. -/
def IsFullyTransitive {B : Type*} (r : B → B → Prop) : Prop :=
  Transitive r ∧
    ∀ ⦃F : Set B⦄ ⦃z : B⦄, F.Finite → (∀ t ∈ F, r t z) → ∃ y : B, r y z ∧ ∀ t ∈ F, r t y
/-- Unfolding equation for `IsFullyTransitive`. -/
theorem isFullyTransitive_def {B : Type*} (r : B → B → Prop) :
    IsFullyTransitive r = (Transitive r ∧ ∀ ⦃F : Set B⦄ ⦃z : B⦄, F.Finite →
      (∀ t ∈ F, r t z) → ∃ y : B, r y z ∧ ∀ t ∈ F, r t y) := rfl
/-- Characterization of `IsFullyTransitive`. -/
@[grind =] theorem isFullyTransitive_iff {B : Type*} {r : B → B → Prop} :
    IsFullyTransitive r ↔ Transitive r ∧ ∀ ⦃F : Set B⦄ ⦃z : B⦄, F.Finite →
      (∀ t ∈ F, r t z) → ∃ y : B, r y z ∧ ∀ t ∈ F, r t y := Iff.rfl

/-- Transitivity of a fully transitive relation. -/
theorem IsFullyTransitive.trans {B : Type*} {r : B → B → Prop} (hr : IsFullyTransitive r)
    {x y z : B} (hxy : r x y) (hyz : r y z) : r x z := hr.1 hxy hyz
/-- Strong interpolation applied to `∅`: every `z : B` admits `y : B` with `r y z`. -/
theorem IsFullyTransitive.exists_rel_left {B : Type*} {r : B → B → Prop}
    (hr : IsFullyTransitive r) (z : B) : ∃ y : B, r y z :=
  let ⟨y, hyz, _⟩ := hr.2 finite_empty fun _ h ↦ False.elim h; ⟨y, hyz⟩
/-- Unary interpolation for a fully transitive relation. -/
theorem IsFullyTransitive.exists_between {B : Type*} {r : B → B → Prop}
    (hr : IsFullyTransitive r) {x z : B} (hxz : r x z) : ∃ y : B, r x y ∧ r y z :=
  let ⟨y, hyz, hxy⟩ := hr.2 (finite_singleton x) fun _ ht ↦ mem_singleton_iff.mp ht ▸ hxz
  ⟨y, hxy x (mem_singleton x), hyz⟩
/-- Binary interpolation for a fully transitive relation. -/
theorem IsFullyTransitive.exists_between_pair {B : Type*} {r : B → B → Prop}
    (hr : IsFullyTransitive r) {x₁ x₂ z : B} (h₁ : r x₁ z) (h₂ : r x₂ z) :
    ∃ y : B, r y z ∧ r x₁ y ∧ r x₂ y := by
  obtain ⟨y, hyz, hxy⟩ := hr.2 ((finite_singleton x₂).insert x₁) fun t ht ↦
    (mem_insert_iff.mp ht).elim (fun h ↦ h ▸ h₁) (fun h ↦ mem_singleton_iff.mp h ▸ h₂)
  exact ⟨y, hyz, hxy x₁ (mem_insert x₁ {x₂}), hxy x₂ (mem_insert_of_mem x₁ (mem_singleton x₂))⟩

/-- An *abstract basis* on a type `B` is a binary relation `rel : B → B → Prop` that is fully
transitive. -/
@[ext]
structure AbstractBasis (B : Type u) where
  /-- The underlying binary relation $\prec$ on `B`. -/
  rel : B → B → Prop
  /-- Proof that `rel` is fully transitive. -/
  isFullyTransitive : IsFullyTransitive rel

namespace AbstractBasis
variable {B : Type u} (A : AbstractBasis B)

/-- Transitivity of `A.rel`. -/
theorem trans {x y z : B} (hxy : A.rel x y) (hyz : A.rel y z) : A.rel x z :=
  A.isFullyTransitive.trans hxy hyz
/-- Every `z : B` admits `y : B` with `A.rel y z`. -/
theorem exists_rel_left (z : B) : ∃ y : B, A.rel y z := A.isFullyTransitive.exists_rel_left z
/-- Unary interpolation in an abstract basis. -/
theorem exists_between {x z : B} (hxz : A.rel x z) : ∃ y : B, A.rel x y ∧ A.rel y z :=
  A.isFullyTransitive.exists_between hxz
/-- Binary interpolation in an abstract basis. -/
theorem exists_between_pair {x₁ x₂ z : B} (h₁ : A.rel x₁ z) (h₂ : A.rel x₂ z) :
    ∃ y : B, A.rel y z ∧ A.rel x₁ y ∧ A.rel x₂ y :=
  A.isFullyTransitive.exists_between_pair h₁ h₂
/-- The lower $\prec$-cone $\{x \in B \mid x \prec b\}$ of an element `b : B`. -/
def lowerCone (b : B) : Set B := {x : B | A.rel x b}
/-- Unfolding equation for `AbstractBasis.lowerCone`. -/
theorem lowerCone_def (b : B) : A.lowerCone b = {x : B | A.rel x b} := rfl
/-- Membership in `AbstractBasis.lowerCone`. -/
@[simp, grind =] theorem mem_lowerCone_iff {b x : B} : x ∈ A.lowerCone b ↔ A.rel x b := Iff.rfl

end AbstractBasis

/-- A subset `I` of an abstract basis `(B, ≺)` is a *round ideal* if `I` is nonempty, downward
closed with respect to `≺`, and upward-directed with respect to `≺`. -/
def IsRoundIdeal {B : Type*} (A : AbstractBasis B) (I : Set B) : Prop :=
  I.Nonempty ∧ (∀ ⦃x y : B⦄, y ∈ I → A.rel x y → x ∈ I) ∧
    (∀ ⦃x y : B⦄, x ∈ I → y ∈ I → ∃ z ∈ I, A.rel x z ∧ A.rel y z)
/-- Unfolding equation for `IsRoundIdeal`. -/
theorem isRoundIdeal_def {B : Type*} (A : AbstractBasis B) (I : Set B) :
    IsRoundIdeal A I = (I.Nonempty ∧ (∀ ⦃x y : B⦄, y ∈ I → A.rel x y → x ∈ I) ∧
      (∀ ⦃x y : B⦄, x ∈ I → y ∈ I → ∃ z ∈ I, A.rel x z ∧ A.rel y z)) := rfl
/-- Characterization of `IsRoundIdeal`. -/
@[grind =] theorem isRoundIdeal_iff {B : Type*} {A : AbstractBasis B} {I : Set B} :
    IsRoundIdeal A I ↔ I.Nonempty ∧ (∀ ⦃x y : B⦄, y ∈ I → A.rel x y → x ∈ I) ∧
      (∀ ⦃x y : B⦄, x ∈ I → y ∈ I → ∃ z ∈ I, A.rel x z ∧ A.rel y z) := Iff.rfl
/-- In any abstract basis `A`, every lower cone `A.lowerCone b` is a round ideal. -/
theorem AbstractBasis.isRoundIdeal_lowerCone {B : Type*} (A : AbstractBasis B) (b : B) :
    IsRoundIdeal A (A.lowerCone b) :=
  ⟨A.exists_rel_left b, fun _ _ hyb hxy ↦ A.trans hxy hyb,
    fun _ _ hxb hyb ↦ A.exists_between_pair hxb hyb⟩

/-- The *round ideal completion* $RI(B)$ of an abstract basis `A` on `B`, ordered by inclusion. -/
@[ext]
structure RoundIdeal {B : Type u} (A : AbstractBasis B) where
  /-- The underlying subset of `B`. -/
  carrier : Set B
  /-- Proof that `carrier` is a round ideal of `A`. -/
  isRoundIdeal : IsRoundIdeal A carrier

namespace RoundIdeal
variable {B : Type u} {A : AbstractBasis B}

/-- `SetLike` instance viewing `RoundIdeal A` as subsets of `B`. -/
instance instSetLike : SetLike (RoundIdeal A) B where
  coe := RoundIdeal.carrier
  coe_injective _ _ h := by exact RoundIdeal.ext h

/-- Partial order on `RoundIdeal A` given by set-theoretic inclusion. -/
instance instPartialOrder : PartialOrder (RoundIdeal A) :=
  PartialOrder.lift (SetLike.coe : RoundIdeal A → Set B) SetLike.coe_injective

/-- Order on `RoundIdeal A` is set-theoretic inclusion. -/
@[simp, grind =] theorem le_iff_subset {I₁ I₂ : RoundIdeal A} :
    I₁ ≤ I₂ ↔ (I₁ : Set B) ⊆ I₂ := Iff.rfl
/-- Coercion of a constructed `RoundIdeal`. -/
@[simp] theorem coe_mk (s : Set B) (hs : IsRoundIdeal A s) :
    ((⟨s, hs⟩ : RoundIdeal A) : Set B) = s := rfl
/-- Membership in a constructed `RoundIdeal`. -/
@[simp, grind =] theorem mem_mk {s : Set B} {hs : IsRoundIdeal A s} {x : B} :
    x ∈ (⟨s, hs⟩ : RoundIdeal A) ↔ x ∈ s := Iff.rfl
/-- Every round ideal is nonempty. -/
theorem nonempty (I : RoundIdeal A) : (I : Set B).Nonempty := I.isRoundIdeal.1
/-- Downward closure of a round ideal under `A.rel`. -/
theorem lower (I : RoundIdeal A) {x y : B} (hy : y ∈ I) (hxy : A.rel x y) : x ∈ I :=
  I.isRoundIdeal.2.1 hy hxy
/-- Directedness of a round ideal under `A.rel`. -/
theorem directed_rel (I : RoundIdeal A) {x y : B} (hx : x ∈ I) (hy : y ∈ I) :
    ∃ z ∈ I, A.rel x z ∧ A.rel y z := I.isRoundIdeal.2.2 hx hy

end RoundIdeal

/-- The principal round ideal $\Downarrow b = \{x \in B \mid x \prec b\}$ generated by `b : B`. -/
def AbstractBasis.principalRoundIdeal {B : Type u} (A : AbstractBasis B) (b : B) : RoundIdeal A :=
  ⟨A.lowerCone b, A.isRoundIdeal_lowerCone b⟩
/-- Membership in `A.principalRoundIdeal b`. -/
@[simp, grind =]
theorem AbstractBasis.mem_principalRoundIdeal_iff {B : Type u} (A : AbstractBasis B) {b x : B} :
    x ∈ A.principalRoundIdeal b ↔ A.rel x b := Iff.rfl

namespace RoundIdeal
variable {B : Type u} {A : AbstractBasis B}

private lemma isRoundIdeal_biUnion_of_directedOn {𝒟 : Set (RoundIdeal A)} (hne : 𝒟.Nonempty)
    (hdir : DirectedOn (· ≤ ·) 𝒟) : IsRoundIdeal A (⋃ I ∈ 𝒟, (I : Set B)) := by
  refine ⟨?_, fun _ _ hy hxy ↦ ?_, fun _ _ hx hy ↦ ?_⟩
  · obtain ⟨I₀, hI₀⟩ := hne; obtain ⟨x, hx⟩ := I₀.nonempty; exact ⟨x, mem_iUnion₂.mpr ⟨I₀, hI₀, hx⟩⟩
  · obtain ⟨I, hI, hyI⟩ := mem_iUnion₂.mp hy; exact mem_iUnion₂.mpr ⟨I, hI, I.lower hyI hxy⟩
  · obtain ⟨I₁, hI₁, hx₁⟩ := mem_iUnion₂.mp hx; obtain ⟨I₂, hI₂, hy₂⟩ := mem_iUnion₂.mp hy
    obtain ⟨I, hI, h₁, h₂⟩ := hdir I₁ hI₁ I₂ hI₂
    obtain ⟨z, hzI, hxz, hyz⟩ := I.directed_rel (h₁ hx₁) (h₂ hy₂)
    exact ⟨z, mem_iUnion₂.mpr ⟨I, hI, hzI⟩, hxz, hyz⟩

/-- For any abstract basis `A`, `RoundIdeal A` is directed-complete under set-theoretic union. -/
instance instIsDirectedComplete : Order.IsDirectedComplete (RoundIdeal A) where
  exists_isLUB 𝒟 hne hdir :=
    ⟨⟨⋃ I ∈ 𝒟, (I : Set B), isRoundIdeal_biUnion_of_directedOn hne hdir⟩,
      fun I hI _ hx ↦ mem_iUnion₂.mpr ⟨I, hI, hx⟩,
      fun _ hJ _ hx ↦ let ⟨_, hI, hxI⟩ := mem_iUnion₂.mp hx; hJ hI hxI⟩

/-- Membership in the least upper bound of a nonempty directed family of round ideals. -/
theorem mem_iff_exists_mem_of_isLUB {𝒟 : Set (RoundIdeal A)} {J : RoundIdeal A}
    (hne : 𝒟.Nonempty) (hdir : DirectedOn (· ≤ ·) 𝒟) (hlub : IsLUB 𝒟 J) (x : B) :
    x ∈ J ↔ ∃ I ∈ 𝒟, x ∈ I := by
  let U : RoundIdeal A := ⟨⋃ I ∈ 𝒟, (I : Set B), isRoundIdeal_biUnion_of_directedOn hne hdir⟩
  have hUlub : IsLUB 𝒟 U := ⟨fun I hI _ hx ↦ mem_iUnion₂.mpr ⟨I, hI, hx⟩,
    fun _ hK _ hx ↦ let ⟨_, hI, hxI⟩ := mem_iUnion₂.mp hx; hK hI hxI⟩
  rw [hlub.unique hUlub]
  change x ∈ ⋃ I ∈ 𝒟, (I : Set B) ↔ ∃ I ∈ 𝒟, x ∈ I
  simp only [mem_iUnion, exists_prop, SetLike.mem_coe]

/-- Whenever `b ∈ I`, `A.principalRoundIdeal b` is way below `I` in `RoundIdeal A`. -/
theorem wayBelow_principalRoundIdeal_of_mem {I : RoundIdeal A} {b : B} (hb : b ∈ I) :
    Order.WayBelow (A.principalRoundIdeal b) I := fun _ _ hne hdir hlub hIJ ↦
  let ⟨K, hK𝒟, hbK⟩ := (mem_iff_exists_mem_of_isLUB hne hdir hlub b).mp (hIJ hb)
  ⟨K, hK𝒟, fun _ hxb ↦ K.lower hbK hxb⟩

/-- For any abstract basis `A`, `RoundIdeal A` is a continuous poset. -/
instance instIsContinuousPreorder : Order.IsContinuousPreorder (RoundIdeal A) := by
  refine Order.isContinuousPreorder_of_exists_directed_subset_wayBelow fun I ↦ ?_
  let D : Set (RoundIdeal A) := {A.principalRoundIdeal b | b ∈ I}
  have hne : D.Nonempty := let ⟨b, hb⟩ := I.nonempty; ⟨A.principalRoundIdeal b, b, hb, rfl⟩
  have hdir : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨b₁, hb₁, rfl⟩ _ ⟨b₂, hb₂, rfl⟩
    obtain ⟨c, hc, hb₁c, hb₂c⟩ := I.directed_rel hb₁ hb₂
    exact ⟨A.principalRoundIdeal c, ⟨c, hc, rfl⟩,
      fun _ hxb₁ ↦ A.trans hxb₁ hb₁c, fun _ hxb₂ ↦ A.trans hxb₂ hb₂c⟩
  refine ⟨D, hne, hdir, ?_, ⟨?_, fun _ hM x hxI ↦ ?_⟩⟩
  · rintro _ ⟨b, hb, rfl⟩; exact wayBelow_principalRoundIdeal_of_mem hb
  · rintro _ ⟨b, hb, rfl⟩ _ hxb; exact I.lower hb hxb
  · obtain ⟨b, hbI, hxb, _⟩ := I.directed_rel hxI hxI; exact hM ⟨b, hbI, rfl⟩ hxb

/-- For any abstract basis `A`, `RoundIdeal A` is a continuous domain. -/
theorem isContinuousDomain (A : AbstractBasis B) : IsContinuousDomain (RoundIdeal A) :=
  ⟨inferInstance, inferInstance⟩

/-- Equivalence of underlying types and relations induces an order isomorphism of round ideals. -/
def orderIsoOfRelEquiv {B₁ : Type u} {B₂ : Type v} {A₁ : AbstractBasis B₁}
    {A₂ : AbstractBasis B₂} (e : B₁ ≃ B₂) (he : ∀ x y : B₁, A₁.rel x y ↔ A₂.rel (e x) (e y)) :
    RoundIdeal A₁ ≃o RoundIdeal A₂ where
  toFun I :=
    { carrier := e '' (I : Set B₁)
      isRoundIdeal := by
        refine ⟨I.nonempty.image e, ?_, ?_⟩
        · rintro _ _ ⟨y, hy, rfl⟩ hxy
          refine ⟨e.symm _, I.lower hy ?_, e.apply_symm_apply _⟩; rwa [he, e.apply_symm_apply]
        · rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
          obtain ⟨z, hz, hxz, hyz⟩ := I.directed_rel hx hy
          exact ⟨e z, ⟨z, hz, rfl⟩, (he x z).mp hxz, (he y z).mp hyz⟩ }
  invFun J :=
    { carrier := e.symm '' (J : Set B₂)
      isRoundIdeal := by
        refine ⟨J.nonempty.image e.symm, ?_, ?_⟩
        · rintro _ _ ⟨y, hy, rfl⟩ hxy
          refine ⟨e _, J.lower hy ?_, e.symm_apply_apply _⟩
          have hrel := (he _ (e.symm y)).mp hxy; rwa [e.apply_symm_apply] at hrel
        · rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
          obtain ⟨z, hz, hxz, hyz⟩ := J.directed_rel hx hy
          refine ⟨e.symm z, ⟨z, hz, rfl⟩, ?_, ?_⟩ <;>
            rw [he, e.apply_symm_apply, e.apply_symm_apply] <;> assumption }
  left_inv _ := SetLike.ext fun _ ↦ by simp
  right_inv _ := SetLike.ext fun _ ↦ by simp
  map_rel_iff' := by
    intro I₁ I₂; simp only [Equiv.coe_fn_mk, le_iff_subset, coe_mk, image_subset_iff]
    exact ⟨fun h x hx ↦ let ⟨_, hz, hze⟩ := h hx; e.injective hze ▸ hz,
      fun h x hx ↦ ⟨x, h hx, rfl⟩⟩

end RoundIdeal

/-- If `B` is a basis for a poset `P`, then the restriction of `Order.WayBelow` to `↥B` is fully
transitive. -/
theorem IsDomainBasis.isFullyTransitive_wayBelow {P : Type*} [PartialOrder P] {B : Set P}
    (hB : IsDomainBasis B) :
    IsFullyTransitive (fun x y : ↥B ↦ Order.WayBelow (x : P) (y : P)) := by
  have _ : Order.IsContinuousPreorder P :=
    isContinuousPreorder_iff_exists_isDomainBasis.mpr ⟨B, hB⟩
  refine ⟨fun _ _ _ hxy hyz ↦ wayBelow_trans hxy hyz, fun F z hF hFz ↦ ?_⟩
  refine Set.Finite.induction_on
    (motive := fun (s : Set ↥B) _ ↦ (∀ t ∈ s, Order.WayBelow (t : P) (z : P)) →
      ∃ y : ↥B, Order.WayBelow (y : P) (z : P) ∧ ∀ t ∈ s, Order.WayBelow (t : P) (y : P))
    F hF (fun _ ↦ ?_) (fun _ _ ih hFz' ↦ ?_) hFz
  · obtain ⟨y, hyB, hyz⟩ := hB.nonempty_inter_wayBelowLower (z : P)
    exact ⟨⟨y, hyB⟩, hyz, fun _ ht ↦ False.elim ht⟩
  · obtain ⟨y₁, hy₁z, hsy₁⟩ := ih fun t ht ↦ hFz' t (mem_insert_of_mem _ ht)
    obtain ⟨w, haw, hwz⟩ := (hFz' _ (mem_insert _ _)).exists_between
    obtain ⟨y₂, hy₂mem, hwy₂⟩ := hwz (z : P) (hB.nonempty_inter_wayBelowLower z.1)
      (hB.directedOn_inter_wayBelowLower z.1) (hB.isLUB_inter_wayBelowLower z.1) le_rfl
    obtain ⟨y, hymem, hy₁y, hy₂y⟩ := hB.directedOn_inter_wayBelowLower z.1
      y₁.1 ⟨y₁.2, hy₁z⟩ y₂ hy₂mem
    exact ⟨⟨y, hymem.1⟩, hymem.2, fun t ht ↦ (mem_insert_iff.mp ht).elim
      (fun h ↦ h ▸ haw.mono le_rfl (hwy₂.trans hy₂y))
      (fun h ↦ (hsy₁ t h).mono le_rfl hy₁y)⟩

/-- The abstract basis `(↥B, ≪)` induced by a basis `B` of a poset `P`. -/
def IsDomainBasis.toAbstractBasis {P : Type*} [PartialOrder P] {B : Set P}
    (hB : IsDomainBasis B) : AbstractBasis ↥B where
  rel x y := Order.WayBelow (x : P) (y : P)
  isFullyTransitive := hB.isFullyTransitive_wayBelow

/-- If `B` is a basis of a continuous domain `P`, then `RoundIdeal hB.toAbstractBasis ≃o P`. -/
noncomputable def IsDomainBasis.roundIdealOrderIso {P : Type*} [PartialOrder P]
    [Order.IsDirectedComplete P] {B : Set P} (hB : IsDomainBasis B) :
    RoundIdeal hB.toAbstractBasis ≃o P := by
  have _ : Order.IsContinuousPreorder P :=
    isContinuousPreorder_iff_exists_isDomainBasis.mpr ⟨B, hB⟩
  have hne : ∀ I : RoundIdeal hB.toAbstractBasis, (Subtype.val '' (I : Set ↥B)).Nonempty :=
    fun I ↦ I.nonempty.image Subtype.val
  have hdir : ∀ I : RoundIdeal hB.toAbstractBasis,
      DirectedOn (· ≤ ·) (Subtype.val '' (I : Set ↥B)) := by
    intro I
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hxz, hyz⟩ := I.directed_rel hx hy
    exact ⟨z.1, ⟨z, hz, rfl⟩, hxz.le_of_preorder, hyz.le_of_preorder⟩
  let toP : RoundIdeal hB.toAbstractBasis → P := fun I ↦
    Order.directedSup (Subtype.val '' (I : Set ↥B)) (hne I) (hdir I)
  let fromP : P → RoundIdeal hB.toAbstractBasis := fun a ↦
    { carrier := {x : ↥B | Order.WayBelow (x : P) a}
      isRoundIdeal := by
        refine ⟨?_, fun _ _ hy hxy ↦ wayBelow_trans hxy hy, fun x₁ x₂ hx₁ hx₂ ↦ ?_⟩
        · obtain ⟨d, hdB, hda⟩ := hB.nonempty_inter_wayBelowLower a; exact ⟨⟨d, hdB⟩, hda⟩
        · obtain ⟨w₁, hxw₁, hw₁a⟩ := hx₁.exists_between
          obtain ⟨w₂, hxw₂, hw₂a⟩ := hx₂.exists_between
          obtain ⟨d₁, hd₁mem, hw₁d₁⟩ := hw₁a a (hB.nonempty_inter_wayBelowLower a)
            (hB.directedOn_inter_wayBelowLower a) (hB.isLUB_inter_wayBelowLower a) le_rfl
          obtain ⟨d₂, hd₂mem, hw₂d₂⟩ := hw₂a a (hB.nonempty_inter_wayBelowLower a)
            (hB.directedOn_inter_wayBelowLower a) (hB.isLUB_inter_wayBelowLower a) le_rfl
          obtain ⟨d, hdmem, hd₁d, hd₂d⟩ :=
            hB.directedOn_inter_wayBelowLower a d₁ hd₁mem d₂ hd₂mem
          exact ⟨⟨d, hdmem.1⟩, hdmem.2,
            hxw₁.mono le_rfl (hw₁d₁.trans hd₁d), hxw₂.mono le_rfl (hw₂d₂.trans hd₂d)⟩ }
  refine { toFun := toP, invFun := fromP, left_inv := ?_, right_inv := ?_, map_rel_iff' := ?_ }
  · intro I
    have hlub := Order.isLUB_directedSup (hne I) (hdir I)
    refine SetLike.ext fun x ↦ ⟨fun hxu ↦ ?_, fun hxI ↦ ?_⟩
    · obtain ⟨w, hxw, hwu⟩ := hxu.exists_between
      obtain ⟨_, ⟨z, hzI, rfl⟩, hwz⟩ := hwu (toP I) (hne I) (hdir I) hlub le_rfl
      exact I.lower hzI (hxw.mono le_rfl hwz)
    · obtain ⟨z, hzI, hxz, _⟩ := I.directed_rel hxI hxI
      exact hxz.mono le_rfl (hlub.1 ⟨z, hzI, rfl⟩)
  · intro a
    have himg : Subtype.val '' ((fromP a : RoundIdeal hB.toAbstractBasis) : Set ↥B) =
        B ∩ wayBelowLower a := Set.ext fun y ↦
      ⟨by rintro ⟨⟨x, hxB⟩, hxa, rfl⟩; exact ⟨hxB, hxa⟩, fun ⟨hyB, hya⟩ ↦ ⟨⟨y, hyB⟩, hya, rfl⟩⟩
    have hlub₂ := hB.isLUB_inter_wayBelowLower a
    rw [← himg] at hlub₂
    exact (Order.isLUB_directedSup (hne (fromP a)) (hdir (fromP a))).unique hlub₂
  · intro I₁ I₂
    refine ⟨fun hle x hx₁ ↦ ?_, fun hsub ↦ ?_⟩
    · obtain ⟨z, hz₁, hxz, _⟩ := I₁.directed_rel hx₁ hx₁
      have hz_le := ((Order.isLUB_directedSup (hne I₁) (hdir I₁)).1 ⟨z, hz₁, rfl⟩).trans hle
      obtain ⟨w, hxw, hwu⟩ := (hxz.mono le_rfl hz_le).exists_between
      obtain ⟨_, ⟨y, hy₂, rfl⟩, hwy⟩ := hwu (toP I₂) (hne I₂) (hdir I₂)
        (Order.isLUB_directedSup (hne I₂) (hdir I₂)) le_rfl
      exact I₂.lower hy₂ (hxw.mono le_rfl hwy)
    · refine (Order.isLUB_directedSup (hne I₁) (hdir I₁)).2 ?_
      rintro _ ⟨x, hx₁, rfl⟩
      exact (Order.isLUB_directedSup (hne I₂) (hdir I₂)).1 ⟨x, hsub hx₁, rfl⟩

/-- For any continuous poset `P`, `(P, ≪)` is an abstract basis (`wayBelowAbstractBasis P`). -/
def wayBelowAbstractBasis (P : Type*) [PartialOrder P] [Order.IsContinuousPreorder P] :
    AbstractBasis P where
  rel := Order.WayBelow
  isFullyTransitive := by
    refine ⟨transitive_wayBelow P, fun F z hF hFz ↦ ?_⟩
    obtain ⟨y, hyz, hFy⟩ := (isDomainBasis_univ (P := P)).isFullyTransitive_wayBelow.2
      (hF.image fun x : P ↦ (⟨x, trivial⟩ : ↥(Set.univ : Set P))) (z := ⟨z, trivial⟩)
      (by rintro ⟨t, _⟩ ⟨x, hxF, hxt⟩; exact Subtype.ext_iff.mp hxt.symm ▸ hFz x hxF)
    exact ⟨y.1, hyz, fun t htF ↦ hFy ⟨t, trivial⟩ ⟨t, htF, rfl⟩⟩

/-- The underlying relation of `wayBelowAbstractBasis P` is `Order.WayBelow`. -/
@[simp] theorem wayBelowAbstractBasis_rel (P : Type*) [PartialOrder P]
    [Order.IsContinuousPreorder P] :
    (wayBelowAbstractBasis P).rel = (Order.WayBelow : P → P → Prop) := rfl

/-- For any continuous domain `P`, `RoundIdeal (wayBelowAbstractBasis P) ≃o P`. -/
noncomputable def roundIdealWayBelowOrderIso (P : Type*) [PartialOrder P]
    [Order.IsDirectedComplete P] [Order.IsContinuousPreorder P] :
    RoundIdeal (wayBelowAbstractBasis P) ≃o P :=
  (RoundIdeal.orderIsoOfRelEquiv (Equiv.Set.univ P).symm (fun _ _ ↦ Iff.rfl)).trans
    (isDomainBasis_univ (P := P)).roundIdealOrderIso

end Papers.arxiv_2211_17099
