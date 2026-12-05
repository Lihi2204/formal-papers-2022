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

public import PaperLib.Order.Domain.Algebraic
public import PaperLib.Order.Domain.AuxiliaryRelation
public import PaperLib.Order.Domain.ChainContinuous

/-!
# Domain-Theoretic Poset Classes, Way-Below Interpolation, and Domain Bases

This module formalizes the poset, semilattice, complete-lattice, continuous/algebraic domain, and
domain-basis prerequisites in Section 2 (*Preliminaries*, lines 140–209) of Wu and Xu,
*Representations of Domains via CF-approximation Spaces* (`arXiv:2211.17099v2`), proved under
standard Lean axioms.

## Main declarations

- `exists_mem_of_finite_subset_directedOn`, `exists_mem_of_finite_subset_sUnion_directedOn`:
  finite-subset upper bounds in nonempty directed posets and inclusion-directed set families.
- `IsConsistent`, `HasBinaryInf`, `HasBinarySup`, `HasBotElem`, `HasTopElem`,
  `IsCompleteLatticePoset`, `IsCusl`, `IsBcPoset`, `IsSubsemilattice`, `wayBelowLower`,
  `compactElements`, `IsContinuousDomain`, `IsAlgebraicDomain`, `IsContinuousSemilattice`,
  `IsContinuousSupSemilattice`, `IsContinuousLattice`, `IsBcDomain`, `IsArithmeticSemilattice`:
  poset and domain-theoretic predicates with Mathlib typeclass bridges and `OrderIso` invariance.
- `Reflexive`, `Transitive`, `wayBelow_le`, `wayBelow_of_le_of_wayBelow_of_le`, `wayBelow_trans`,
  `transitive_wayBelow`, `exists_wayBelow_between`: unbundled relation predicates (`Std.Refl` and
  `IsTrans` bridges) and basic properties of `Order.WayBelow`.
- `IsDomainBasis`, `isDomainBasis_iff_orderIsDomainBasis`,
  `isContinuousPreorder_iff_exists_isDomainBasis`,
  `isAlgebraicPreorder_iff_isDomainBasis_compactElements`: domain bases, equivalence with
  `Order.IsDomainBasis`, and basis characterizations of continuous and algebraic preorders.

## Source correspondence

Cites `Wu-Xu-repDomain-final.tex`, Section 2 (lines 140–209):

- Lines 146–165: `exists_mem_of_finite_subset_directedOn`,
  `exists_mem_of_finite_subset_sUnion_directedOn`, `IsConsistent`, `isConsistent_def`,
  `isConsistent_iff`, `isConsistent_image_iff_of_orderIso`, `HasBinaryInf`, `hasBinaryInf_def`,
  `hasBinaryInf_iff`, `HasBinaryInf.of_semilatticeInf`, `HasBinaryInf.toSemilatticeInf`,
  `hasBinaryInf_iff_of_orderIso`, `HasBinarySup`, `hasBinarySup_def`, `hasBinarySup_iff`,
  `HasBinarySup.of_semilatticeSup`, `HasBinarySup.toSemilatticeSup`,
  `hasBinarySup_iff_of_orderIso`, `HasBotElem`, `hasBotElem_def`, `hasBotElem_iff`,
  `HasBotElem.of_orderBot`, `HasBotElem.toOrderBot`, `hasBotElem_iff_of_orderIso`, `HasTopElem`,
  `hasTopElem_def`, `hasTopElem_iff`, `HasTopElem.of_orderTop`, `HasTopElem.toOrderTop`,
  `hasTopElem_iff_of_orderIso`, `IsCompleteLatticePoset`, `isCompleteLatticePoset_def`,
  `isCompleteLatticePoset_iff`, `isCompleteLatticePoset_iff_forall_exists_isGLB`,
  `IsCompleteLatticePoset.of_completeLattice`, `IsCompleteLatticePoset.toCompleteLattice`,
  `isCompleteLatticePoset_iff_of_orderIso`, `IsCusl`, `isCusl_def`, `isCusl_iff`,
  `isCusl_iff_of_orderIso`, `IsBcPoset`, `isBcPoset_def`, `isBcPoset_iff`, `IsBcPoset.isCusl`,
  `IsBcPoset.of_isCompleteLatticePoset`, `isBcPoset_iff_of_orderIso`, `IsSubsemilattice`,
  `isSubsemilattice_def`, `isSubsemilattice_iff`, `isSubsemilattice_iff_inf_mem`,
  `isSubsemilattice_image_iff_of_orderIso`, `wayBelowLower`, `wayBelowLower_def`,
  `mem_wayBelowLower_iff`, `wayBelow_iff_of_orderIso`, `image_wayBelowLower_orderIso`,
  `compactElements`, `compactElements_def`, `mem_compactElements_iff`,
  `image_compactElements_orderIso`, `isContinuousPreorder_iff_of_orderIso`, `IsContinuousDomain`,
  `isContinuousDomain_def`, `isContinuousDomain_iff`, `isContinuousDomain_iff_of_orderIso`,
  `IsAlgebraicDomain`, `isAlgebraicDomain_def`, `isAlgebraicDomain_iff`,
  `IsAlgebraicDomain.isContinuousDomain`, `isAlgebraicDomain_iff_of_orderIso`,
  `IsContinuousSemilattice`, `isContinuousSemilattice_def`, `isContinuousSemilattice_iff`,
  `isContinuousSemilattice_iff_of_orderIso`, `IsContinuousSupSemilattice`,
  `isContinuousSupSemilattice_def`, `isContinuousSupSemilattice_iff`,
  `isContinuousSupSemilattice_iff_of_orderIso`, `IsContinuousLattice`, `isContinuousLattice_def`,
  `isContinuousLattice_iff`, `isContinuousLattice_iff_of_orderIso`, `IsBcDomain`,
  `isBcDomain_def`, `isBcDomain_iff`, `isBcDomain_iff_of_orderIso`, `IsArithmeticSemilattice`,
  `isArithmeticSemilattice_def`, `isArithmeticSemilattice_iff`,
  `isArithmeticSemilattice_iff_of_orderIso`.
- `\label{lm-way-rel}` (Lemma 2.1, line 167) and lines 200–209: `Reflexive`, `reflexive_def`,
  `reflexive_iff`, `reflexive_iff_stdRefl`, `Transitive`, `transitive_def`, `transitive_iff`,
  `transitive_iff_isTrans`, `wayBelow_le`, `wayBelow_of_le_of_wayBelow_of_le`, `wayBelow_trans`,
  `transitive_wayBelow`.
- `\label{pn-int}` (Lemma 2.2, line 172): `exists_wayBelow_between`.
- `\label{base}` (Definition 2.3, lines 189–198): `IsDomainBasis`, `isDomainBasis_def`,
  `isDomainBasis_iff`, `IsDomainBasis.nonempty_inter_wayBelowLower`,
  `IsDomainBasis.directedOn_inter_wayBelowLower`, `IsDomainBasis.isLUB_inter_wayBelowLower`,
  `isDomainBasis_iff_inter_wayBelowLower`, `isDomainBasis_iff_orderIsDomainBasis`,
  `isDomainBasis_univ`, `isContinuousPreorder_iff_exists_isDomainBasis`,
  `isAlgebraicPreorder_iff_isDomainBasis_compactElements`.
-/

@[expose] public section

universe u v

open Set

namespace Papers.arxiv_2211_17099

/-! ### Finite Subsets in Directed Posets and Set Families -/

/-- If `D` is a nonempty upward-directed subset of a preorder `P` and every element of a finite
set `K` is bounded above by some member of `D`, then a single member of `D` bounds all of `K`. -/
theorem exists_mem_of_finite_subset_directedOn {P : Type*} [Preorder P] {D K : Set P}
    (hDne : D.Nonempty) (hDdir : DirectedOn (· ≤ ·) D) (hK : K.Finite)
    (hsub : ∀ k ∈ K, ∃ d ∈ D, k ≤ d) : ∃ d ∈ D, ∀ k ∈ K, k ≤ d := by
  refine Set.Finite.induction_on (motive := fun s _ ↦ (∀ k ∈ s, ∃ d ∈ D, k ≤ d) →
      ∃ d ∈ D, ∀ k ∈ s, k ≤ d) K hK (fun _ ↦ ?_) (fun _ _ ih hsub' ↦ ?_) hsub
  · obtain ⟨d, hd⟩ := hDne; exact ⟨d, hd, fun _ hk ↦ False.elim hk⟩
  · obtain ⟨d₁, hd₁D, had₁⟩ := hsub' _ (mem_insert _ _)
    obtain ⟨d₂, hd₂D, hsd₂⟩ := ih fun k hk ↦ hsub' k (mem_insert_of_mem _ hk)
    obtain ⟨d, hdD, hd₁d, hd₂d⟩ := hDdir d₁ hd₁D d₂ hd₂D
    exact ⟨d, hdD, fun k hk ↦ (mem_insert_iff.mp hk).elim (fun h ↦ h ▸ had₁.trans hd₁d)
      (fun h ↦ (hsd₂ k h).trans hd₂d)⟩

/-- If `𝒟` is a nonempty inclusion-directed family of subsets of `U` and a finite subset `K` is
contained in `⋃₀ 𝒟`, then `K ⊆ E` for some single member `E ∈ 𝒟`. -/
theorem exists_mem_of_finite_subset_sUnion_directedOn {U : Type*} {𝒟 : Set (Set U)} {K : Set U}
    (h𝒟ne : 𝒟.Nonempty) (h𝒟dir : DirectedOn (· ⊆ ·) 𝒟) (hK : K.Finite) (hsub : K ⊆ ⋃₀ 𝒟) :
    ∃ E ∈ 𝒟, K ⊆ E := by
  refine Set.Finite.induction_on (motive := fun s _ ↦ s ⊆ ⋃₀ 𝒟 → ∃ E ∈ 𝒟, s ⊆ E) K hK
    (fun _ ↦ ?_) (fun _ _ ih hsub' ↦ ?_) hsub
  · obtain ⟨E, hE⟩ := h𝒟ne; exact ⟨E, hE, empty_subset E⟩
  · obtain ⟨E₁, hE₁, hxE₁⟩ := mem_sUnion.mp (hsub' (mem_insert _ _))
    obtain ⟨E₂, hE₂, hsE₂⟩ := ih ((subset_insert _ _).trans hsub')
    obtain ⟨E, hE, hE₁E, hE₂E⟩ := h𝒟dir E₁ hE₁ E₂ hE₂
    exact ⟨E, hE, insert_subset (hE₁E hxE₁) (hsE₂.trans hE₂E)⟩

/-! ### Poset, Semilattice, Complete Lattice, and Domain-Theoretic Notions -/

/-- A subset `C` of a preorder `L` is *consistent* if `C` has an upper bound in `L`. -/
def IsConsistent {L : Type*} [Preorder L] (C : Set L) : Prop := BddAbove C
/-- Unfolding equation for `IsConsistent`. -/
theorem isConsistent_def {L : Type*} [Preorder L] (C : Set L) : IsConsistent C = BddAbove C := rfl
/-- Characterization of `IsConsistent` as `BddAbove`. -/
@[simp, grind =] theorem isConsistent_iff {L : Type*} [Preorder L] {C : Set L} :
    IsConsistent C ↔ BddAbove C := Iff.rfl
/-- Consistency of subsets is invariant under order isomorphism. -/
theorem isConsistent_image_iff_of_orderIso {P Q : Type*} [Preorder P] [Preorder Q]
    (e : P ≃o Q) (C : Set P) : IsConsistent (e '' C) ↔ IsConsistent C := e.bddAbove_image

/-- A preorder `L` has *binary infima* (a *semilattice* when `L` is a poset) if every pair of
elements has a greatest lower bound in `L`. -/
def HasBinaryInf (L : Type*) [Preorder L] : Prop := ∀ x y : L, ∃ m : L, IsGLB {x, y} m
/-- Unfolding equation for `HasBinaryInf`. -/
theorem hasBinaryInf_def (L : Type*) [Preorder L] :
    HasBinaryInf L = (∀ x y : L, ∃ m : L, IsGLB {x, y} m) := rfl
/-- Characterization of `HasBinaryInf`. -/
@[grind =] theorem hasBinaryInf_iff {L : Type*} [Preorder L] :
    HasBinaryInf L ↔ ∀ x y : L, ∃ m : L, IsGLB {x, y} m := Iff.rfl
/-- Every Mathlib `SemilatticeInf` satisfies `HasBinaryInf`. -/
theorem HasBinaryInf.of_semilatticeInf {L : Type*} [SemilatticeInf L] : HasBinaryInf L :=
  fun x y ↦ ⟨x ⊓ y, isGLB_pair⟩

/-- Construct a `SemilatticeInf` structure on a partial order from `HasBinaryInf`, preserving the
underlying `PartialOrder` definitionally. -/
@[instance_reducible]
noncomputable def HasBinaryInf.toSemilatticeInf {L : Type*} [PartialOrder L]
    (h : HasBinaryInf L) : SemilatticeInf L where
  inf x y := (h x y).choose
  inf_le_left x y := by exact (h x y).choose_spec.1 (mem_insert x {y})
  inf_le_right x y := by exact (h x y).choose_spec.1 (mem_insert_of_mem x (mem_singleton y))
  le_inf x y z hxy hxz := by
    refine (h y z).choose_spec.2 fun w hw ↦ ?_
    exact (mem_insert_iff.mp hw).elim (fun h' ↦ h' ▸ hxy) (fun h' ↦ mem_singleton_iff.mp h' ▸ hxz)

private lemma hasBinaryInf_of_orderIso {P Q : Type*} [Preorder P] [Preorder Q]
    (h : HasBinaryInf P) (e : P ≃o Q) : HasBinaryInf Q := fun x y ↦ by
  obtain ⟨m, hm⟩ := h (e.symm x) (e.symm y)
  have himg : e '' {e.symm x, e.symm y} = {x, y} := by simp
  exact ⟨e m, himg ▸ e.isGLB_image'.mpr hm⟩

/-- `HasBinaryInf` is invariant under order isomorphism. -/
theorem hasBinaryInf_iff_of_orderIso {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q) :
    HasBinaryInf P ↔ HasBinaryInf Q :=
  ⟨fun h ↦ hasBinaryInf_of_orderIso h e, fun h ↦ hasBinaryInf_of_orderIso h e.symm⟩

/-- A preorder `L` has *binary suprema* (a *sup-semilattice* when `L` is a poset) if every pair of
elements has a least upper bound in `L`. -/
def HasBinarySup (L : Type*) [Preorder L] : Prop := ∀ x y : L, ∃ j : L, IsLUB {x, y} j
/-- Unfolding equation for `HasBinarySup`. -/
theorem hasBinarySup_def (L : Type*) [Preorder L] :
    HasBinarySup L = (∀ x y : L, ∃ j : L, IsLUB {x, y} j) := rfl
/-- Characterization of `HasBinarySup`. -/
@[grind =] theorem hasBinarySup_iff {L : Type*} [Preorder L] :
    HasBinarySup L ↔ ∀ x y : L, ∃ j : L, IsLUB {x, y} j := Iff.rfl
/-- Every Mathlib `SemilatticeSup` satisfies `HasBinarySup`. -/
theorem HasBinarySup.of_semilatticeSup {L : Type*} [SemilatticeSup L] : HasBinarySup L :=
  fun x y ↦ ⟨x ⊔ y, isLUB_pair⟩

/-- Construct a `SemilatticeSup` structure on a partial order from `HasBinarySup`, preserving the
underlying `PartialOrder` definitionally. -/
@[instance_reducible]
noncomputable def HasBinarySup.toSemilatticeSup {L : Type*} [PartialOrder L]
    (h : HasBinarySup L) : SemilatticeSup L where
  sup x y := (h x y).choose
  le_sup_left x y := by exact (h x y).choose_spec.1 (mem_insert x {y})
  le_sup_right x y := by exact (h x y).choose_spec.1 (mem_insert_of_mem x (mem_singleton y))
  sup_le x y z hxz hyz := by
    refine (h x y).choose_spec.2 fun w hw ↦ ?_
    exact (mem_insert_iff.mp hw).elim (fun h' ↦ h' ▸ hxz) (fun h' ↦ mem_singleton_iff.mp h' ▸ hyz)

private lemma hasBinarySup_of_orderIso {P Q : Type*} [Preorder P] [Preorder Q]
    (h : HasBinarySup P) (e : P ≃o Q) : HasBinarySup Q := fun x y ↦ by
  obtain ⟨j, hj⟩ := h (e.symm x) (e.symm y)
  have himg : e '' {e.symm x, e.symm y} = {x, y} := by simp
  exact ⟨e j, himg ▸ e.isLUB_image'.mpr hj⟩

/-- `HasBinarySup` is invariant under order isomorphism. -/
theorem hasBinarySup_iff_of_orderIso {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q) :
    HasBinarySup P ↔ HasBinarySup Q :=
  ⟨fun h ↦ hasBinarySup_of_orderIso h e, fun h ↦ hasBinarySup_of_orderIso h e.symm⟩

/-- A preorder `L` has a *bottom element* if there exists `b : L` with `IsBot b`. -/
def HasBotElem (L : Type*) [Preorder L] : Prop := ∃ b : L, IsBot b
/-- Unfolding equation for `HasBotElem`. -/
theorem hasBotElem_def (L : Type*) [Preorder L] : HasBotElem L = (∃ b : L, IsBot b) := rfl
/-- Characterization of `HasBotElem`. -/
@[grind =] theorem hasBotElem_iff {L : Type*} [Preorder L] :
    HasBotElem L ↔ ∃ b : L, IsBot b := Iff.rfl
/-- Every `OrderBot` preorder satisfies `HasBotElem`. -/
theorem HasBotElem.of_orderBot {L : Type*} [Preorder L] [OrderBot L] : HasBotElem L :=
  ⟨⊥, isBot_bot⟩
/-- Construct an `OrderBot` instance from `HasBotElem`. -/
@[instance_reducible]
noncomputable def HasBotElem.toOrderBot {L : Type*} [Preorder L] (h : HasBotElem L) :
    OrderBot L := { bot := h.choose, bot_le := by exact h.choose_spec }
/-- `HasBotElem` is invariant under order isomorphism. -/
theorem hasBotElem_iff_of_orderIso {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q) :
    HasBotElem P ↔ HasBotElem Q :=
  ⟨fun ⟨b, hb⟩ ↦ ⟨e b, fun q ↦ e.le_symm_apply.mp (hb (e.symm q))⟩,
    fun ⟨b, hb⟩ ↦ ⟨e.symm b, fun p ↦ e.symm.le_symm_apply.mp (hb (e p))⟩⟩

/-- A preorder `L` has a *top element* if there exists `t : L` with `IsTop t`. -/
def HasTopElem (L : Type*) [Preorder L] : Prop := ∃ t : L, IsTop t
/-- Unfolding equation for `HasTopElem`. -/
theorem hasTopElem_def (L : Type*) [Preorder L] : HasTopElem L = (∃ t : L, IsTop t) := rfl
/-- Characterization of `HasTopElem`. -/
@[grind =] theorem hasTopElem_iff {L : Type*} [Preorder L] :
    HasTopElem L ↔ ∃ t : L, IsTop t := Iff.rfl
/-- Every `OrderTop` preorder satisfies `HasTopElem`. -/
theorem HasTopElem.of_orderTop {L : Type*} [Preorder L] [OrderTop L] : HasTopElem L :=
  ⟨⊤, isTop_top⟩
/-- Construct an `OrderTop` instance from `HasTopElem`. -/
@[instance_reducible]
noncomputable def HasTopElem.toOrderTop {L : Type*} [Preorder L] (h : HasTopElem L) :
    OrderTop L := { top := h.choose, le_top := by exact h.choose_spec }
/-- `HasTopElem` is invariant under order isomorphism. -/
theorem hasTopElem_iff_of_orderIso {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q) :
    HasTopElem P ↔ HasTopElem Q :=
  ⟨fun ⟨t, ht⟩ ↦ ⟨e t, fun q ↦ e.symm_apply_le.mp (ht (e.symm q))⟩,
    fun ⟨t, ht⟩ ↦ ⟨e.symm t, fun p ↦ e.symm.symm_apply_le.mp (ht (e p))⟩⟩

/-- A poset `L` is a *complete lattice* as an ordered set if every subset `A : Set L` has a least
upper bound in `L`. -/
def IsCompleteLatticePoset (L : Type*) [Preorder L] : Prop := ∀ A : Set L, ∃ u : L, IsLUB A u
/-- Unfolding equation for `IsCompleteLatticePoset`. -/
theorem isCompleteLatticePoset_def (L : Type*) [Preorder L] :
    IsCompleteLatticePoset L = (∀ A : Set L, ∃ u : L, IsLUB A u) := rfl
/-- Characterization of `IsCompleteLatticePoset`. -/
@[grind =] theorem isCompleteLatticePoset_iff {L : Type*} [Preorder L] :
    IsCompleteLatticePoset L ↔ ∀ A : Set L, ∃ u : L, IsLUB A u := Iff.rfl

/-- Every subset of a poset `L` has a least upper bound if and only if every subset of `L` has a
greatest lower bound. -/
theorem isCompleteLatticePoset_iff_forall_exists_isGLB {L : Type*} [PartialOrder L] :
    IsCompleteLatticePoset L ↔ ∀ A : Set L, ∃ m : L, IsGLB A m :=
  ⟨fun h A ↦ let ⟨m, hm⟩ := h (lowerBounds A); ⟨m, isLUB_lowerBounds.mp hm⟩,
    fun h A ↦ let ⟨u, hu⟩ := h (upperBounds A); ⟨u, isGLB_upperBounds.mp hu⟩⟩

/-- Every Mathlib `CompleteLattice` satisfies `IsCompleteLatticePoset`. -/
theorem IsCompleteLatticePoset.of_completeLattice {L : Type*} [CompleteLattice L] :
    IsCompleteLatticePoset L := fun A ↦ ⟨sSup A, isLUB_sSup A⟩

/-- Construct a `CompleteLattice` structure on a partial order from `IsCompleteLatticePoset`,
preserving the underlying `PartialOrder` definitionally. -/
@[instance_reducible]
noncomputable def IsCompleteLatticePoset.toCompleteLattice {L : Type*} [PartialOrder L]
    (h : IsCompleteLatticePoset L) : CompleteLattice L :=
  let _ : SupSet L := ⟨fun s ↦ (h s).choose⟩
  completeLatticeOfSup L fun s ↦ (h s).choose_spec

private lemma isCompleteLatticePoset_of_orderIso {P Q : Type*} [Preorder P] [Preorder Q]
    (h : IsCompleteLatticePoset P) (e : P ≃o Q) : IsCompleteLatticePoset Q := fun A ↦ by
  obtain ⟨u, hu⟩ := h (e.symm '' A)
  have himg : e '' (e.symm '' A) = A := by ext; simp
  exact ⟨e u, himg ▸ e.isLUB_image'.mpr hu⟩

/-- `IsCompleteLatticePoset` is invariant under order isomorphism. -/
theorem isCompleteLatticePoset_iff_of_orderIso {P Q : Type*} [Preorder P] [Preorder Q]
    (e : P ≃o Q) : IsCompleteLatticePoset P ↔ IsCompleteLatticePoset Q :=
  ⟨fun h ↦ isCompleteLatticePoset_of_orderIso h e,
    fun h ↦ isCompleteLatticePoset_of_orderIso h e.symm⟩

/-- A preorder `L` is a *conditionally upper-semilattice* (*cusl*) if every finite consistent
subset of `L` admits a least upper bound in `L`. -/
def IsCusl (L : Type*) [Preorder L] : Prop :=
  ∀ ⦃A : Set L⦄, A.Finite → BddAbove A → ∃ u : L, IsLUB A u
/-- Unfolding equation for `IsCusl`. -/
theorem isCusl_def (L : Type*) [Preorder L] :
    IsCusl L = (∀ ⦃A : Set L⦄, A.Finite → BddAbove A → ∃ u : L, IsLUB A u) := rfl
/-- Characterization of `IsCusl`. -/
@[grind =] theorem isCusl_iff {L : Type*} [Preorder L] :
    IsCusl L ↔ ∀ ⦃A : Set L⦄, A.Finite → BddAbove A → ∃ u : L, IsLUB A u := Iff.rfl

private lemma isCusl_of_orderIso {P Q : Type*} [Preorder P] [Preorder Q] (h : IsCusl P)
    (e : P ≃o Q) : IsCusl Q := fun A hAfin hAbdd ↦ by
  obtain ⟨u, hu⟩ := h (hAfin.image e.symm) (e.symm.bddAbove_image.mpr hAbdd)
  have himg : e '' (e.symm '' A) = A := by ext; simp
  exact ⟨e u, himg ▸ e.isLUB_image'.mpr hu⟩

/-- `IsCusl` is invariant under order isomorphism. -/
theorem isCusl_iff_of_orderIso {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q) :
    IsCusl P ↔ IsCusl Q :=
  ⟨fun h ↦ isCusl_of_orderIso h e, fun h ↦ isCusl_of_orderIso h e.symm⟩

/-- A preorder `L` is a *bounded-complete poset* (*bc-poset*) if every consistent subset `B` of `L`
admits a least upper bound in `L`. -/
def IsBcPoset (L : Type*) [Preorder L] : Prop := ∀ ⦃B : Set L⦄, BddAbove B → ∃ u : L, IsLUB B u
/-- Unfolding equation for `IsBcPoset`. -/
theorem isBcPoset_def (L : Type*) [Preorder L] :
    IsBcPoset L = (∀ ⦃B : Set L⦄, BddAbove B → ∃ u : L, IsLUB B u) := rfl
/-- Characterization of `IsBcPoset`. -/
@[grind =] theorem isBcPoset_iff {L : Type*} [Preorder L] :
    IsBcPoset L ↔ ∀ ⦃B : Set L⦄, BddAbove B → ∃ u : L, IsLUB B u := Iff.rfl
/-- Every bounded-complete poset is a cusl. -/
theorem IsBcPoset.isCusl {L : Type*} [Preorder L] (h : IsBcPoset L) : IsCusl L :=
  fun _ _ hBdd ↦ h hBdd
/-- Every complete lattice poset is a bounded-complete poset. -/
theorem IsBcPoset.of_isCompleteLatticePoset {L : Type*} [Preorder L]
    (h : IsCompleteLatticePoset L) : IsBcPoset L := fun B _ ↦ h B

private lemma isBcPoset_of_orderIso {P Q : Type*} [Preorder P] [Preorder Q] (h : IsBcPoset P)
    (e : P ≃o Q) : IsBcPoset Q := fun B hBbdd ↦ by
  obtain ⟨u, hu⟩ := h (e.symm.bddAbove_image.mpr hBbdd)
  have himg : e '' (e.symm '' B) = B := by ext; simp
  exact ⟨e u, himg ▸ e.isLUB_image'.mpr hu⟩

/-- `IsBcPoset` is invariant under order isomorphism. -/
theorem isBcPoset_iff_of_orderIso {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q) :
    IsBcPoset P ↔ IsBcPoset Q :=
  ⟨fun h ↦ isBcPoset_of_orderIso h e, fun h ↦ isBcPoset_of_orderIso h e.symm⟩

/-- A subset `K` of a poset `L` is a *subsemilattice* of `L` if `K` is closed under existing
binary greatest lower bounds in `L`. -/
def IsSubsemilattice {L : Type*} [PartialOrder L] (K : Set L) : Prop :=
  ∀ ⦃x y : L⦄, x ∈ K → y ∈ K → ∀ ⦃m : L⦄, IsGLB {x, y} m → m ∈ K
/-- Unfolding equation for `IsSubsemilattice`. -/
theorem isSubsemilattice_def {L : Type*} [PartialOrder L] (K : Set L) :
    IsSubsemilattice K = (∀ ⦃x y : L⦄, x ∈ K → y ∈ K → ∀ ⦃m : L⦄, IsGLB {x, y} m → m ∈ K) := rfl
/-- Characterization of `IsSubsemilattice`. -/
@[grind =] theorem isSubsemilattice_iff {L : Type*} [PartialOrder L] {K : Set L} :
    IsSubsemilattice K ↔ ∀ ⦃x y : L⦄, x ∈ K → y ∈ K → ∀ ⦃m : L⦄, IsGLB {x, y} m → m ∈ K := Iff.rfl
/-- In a `SemilatticeInf`, `IsSubsemilattice K` holds if and only if `K` is closed under `⊓`. -/
theorem isSubsemilattice_iff_inf_mem {L : Type*} [SemilatticeInf L] {K : Set L} :
    IsSubsemilattice K ↔ ∀ ⦃x y : L⦄, x ∈ K → y ∈ K → x ⊓ y ∈ K :=
  ⟨fun h _ _ hx hy ↦ h hx hy isGLB_pair, fun h _ _ hx hy _ hm ↦ hm.unique isGLB_pair ▸ h hx hy⟩

/-- `IsSubsemilattice` is invariant under order isomorphism. -/
theorem isSubsemilattice_image_iff_of_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (K : Set P) : IsSubsemilattice (e '' K) ↔ IsSubsemilattice K := by
  refine ⟨fun h x y hx hy m hm ↦ ?_, ?_⟩
  · have himg : e '' {x, y} = {e x, e y} := by simp
    obtain ⟨z, hzK, hze⟩ := h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (himg ▸ e.isGLB_image'.mpr hm)
    exact (e.injective hze) ▸ hzK
  · rintro h _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ m hm
    have himg : e.symm '' {e x, e y} = {x, y} := by simp
    exact ⟨e.symm m, h hx hy (himg ▸ e.symm.isGLB_image'.mpr hm), e.apply_symm_apply m⟩

/-- The *way-below lower set* $\{y \in P \mid y \ll x\}$ of an element `x` in a preorder `P`. -/
def wayBelowLower {P : Type*} [Preorder P] (x : P) : Set P := {y : P | Order.WayBelow y x}
/-- Unfolding equation for `wayBelowLower`. -/
theorem wayBelowLower_def {P : Type*} [Preorder P] (x : P) :
    wayBelowLower x = {y : P | Order.WayBelow y x} := rfl
/-- Membership in `wayBelowLower x`. -/
@[simp, grind =] theorem mem_wayBelowLower_iff {P : Type*} [Preorder P] {x y : P} :
    y ∈ wayBelowLower x ↔ Order.WayBelow y x := Iff.rfl

private lemma orderIso_wayBelow_map {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q)
    {x y : P} (h : Order.WayBelow x y) : Order.WayBelow (e x) (e y) := by
  intro D u hDne hDdir hDlub hyu
  obtain ⟨_, ⟨d, hdD, rfl⟩, hxd⟩ := h (e.symm u) (hDne.image e.symm)
    (directedOn_image.mpr (hDdir.mono fun _ _ hab ↦ e.symm.monotone hab))
    (e.symm.isLUB_image'.mpr hDlub) (e.le_symm_apply.mpr hyu)
  exact ⟨d, hdD, e.le_symm_apply.mp hxd⟩

/-- Order isomorphisms preserve and reflect `Order.WayBelow`. -/
theorem wayBelow_iff_of_orderIso {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q)
    {x y : P} : Order.WayBelow (e x) (e y) ↔ Order.WayBelow x y :=
  ⟨fun h ↦ by simpa using orderIso_wayBelow_map e.symm h, orderIso_wayBelow_map e⟩

/-- Image of `wayBelowLower x` under an order isomorphism. -/
theorem image_wayBelowLower_orderIso {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q)
    (x : P) : e '' wayBelowLower x = wayBelowLower (e x) := by
  ext q; refine ⟨?_, fun hq ↦ ⟨e.symm q, ?_, e.apply_symm_apply q⟩⟩
  · rintro ⟨y, hy, rfl⟩; exact (wayBelow_iff_of_orderIso e).mpr hy
  · rwa [mem_wayBelowLower_iff, ← wayBelow_iff_of_orderIso e, e.apply_symm_apply]

/-- The set $K(P) = \{x \in P \mid x \ll x\}$ of *compact elements* of a preorder `P`. -/
def compactElements (P : Type*) [Preorder P] : Set P := {x : P | Order.WayBelow x x}
/-- Unfolding equation for `compactElements`. -/
theorem compactElements_def (P : Type*) [Preorder P] :
    compactElements P = {x : P | Order.WayBelow x x} := rfl
/-- Membership in `compactElements P` is equivalent to `IsCompactElement x`. -/
@[simp, grind =] theorem mem_compactElements_iff {P : Type*} [Preorder P] {x : P} :
    x ∈ compactElements P ↔ IsCompactElement x := Order.wayBelow_self_iff_isCompactElement

/-- Image of `compactElements P` under an order isomorphism. -/
theorem image_compactElements_orderIso {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q) :
    e '' compactElements P = compactElements Q := by
  ext q
  refine ⟨?_, fun hq ↦ ⟨e.symm q, (wayBelow_iff_of_orderIso e.symm).mpr hq, e.apply_symm_apply q⟩⟩
  rintro ⟨x, hx, rfl⟩; exact (wayBelow_iff_of_orderIso e).mpr hx

private lemma orderIso_isContinuousPreorder {P Q : Type*} [Preorder P] [Preorder Q]
    [Order.IsContinuousPreorder P] (e : P ≃o Q) : Order.IsContinuousPreorder Q := by
  obtain ⟨hne, hdir, hlub⟩ := (Order.isContinuousPreorder_iff (P := P)).mp ‹_›
  rw [Order.isContinuousPreorder_iff]
  refine ⟨fun b ↦ ?_, fun b ↦ ?_, fun b ↦ ?_⟩
  · change (wayBelowLower b).Nonempty
    rw [← e.apply_symm_apply b, ← image_wayBelowLower_orderIso e]
    exact (hne (e.symm b)).image e
  · change DirectedOn (· ≤ ·) (wayBelowLower b)
    rw [← e.apply_symm_apply b, ← image_wayBelowLower_orderIso e]
    exact directedOn_image.mpr ((hdir (e.symm b)).mono fun _ _ h ↦ e.monotone h)
  · change IsLUB (wayBelowLower b) b
    conv_rhs => rw [← e.apply_symm_apply b]
    have hset : wayBelowLower b = e '' wayBelowLower (e.symm b) := by
      rw [image_wayBelowLower_orderIso, e.apply_symm_apply]
    exact hset ▸ e.isLUB_image'.mpr (hlub (e.symm b))

/-- Continuity of preorders is invariant under order isomorphism. -/
theorem isContinuousPreorder_iff_of_orderIso {P Q : Type*} [Preorder P] [Preorder Q]
    (e : P ≃o Q) : Order.IsContinuousPreorder P ↔ Order.IsContinuousPreorder Q :=
  ⟨fun _ ↦ orderIso_isContinuousPreorder e, fun _ ↦ orderIso_isContinuousPreorder e.symm⟩

section DomainHierarchy

/-- A poset `P` is a *continuous domain* if it is a directed-complete continuous poset. -/
def IsContinuousDomain (P : Type*) [PartialOrder P] : Prop :=
  Order.IsDirectedComplete P ∧ Order.IsContinuousPreorder P
/-- Unfolding equation for `IsContinuousDomain`. -/
theorem isContinuousDomain_def (P : Type*) [PartialOrder P] :
    IsContinuousDomain P = (Order.IsDirectedComplete P ∧ Order.IsContinuousPreorder P) := rfl
/-- Characterization of `IsContinuousDomain`. -/
@[grind =] theorem isContinuousDomain_iff {P : Type*} [PartialOrder P] :
    IsContinuousDomain P ↔ Order.IsDirectedComplete P ∧ Order.IsContinuousPreorder P := Iff.rfl
/-- `IsContinuousDomain` is invariant under order isomorphism. -/
theorem isContinuousDomain_iff_of_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) : IsContinuousDomain P ↔ IsContinuousDomain Q :=
  and_congr (Order.isDirectedComplete_iff_of_orderIso e) (isContinuousPreorder_iff_of_orderIso e)

/-- A poset `P` is an *algebraic domain* if it is a directed-complete algebraic poset. -/
def IsAlgebraicDomain (P : Type*) [PartialOrder P] : Prop :=
  Order.IsDirectedComplete P ∧ Order.IsAlgebraicPreorder P
/-- Unfolding equation for `IsAlgebraicDomain`. -/
theorem isAlgebraicDomain_def (P : Type*) [PartialOrder P] :
    IsAlgebraicDomain P = (Order.IsDirectedComplete P ∧ Order.IsAlgebraicPreorder P) := rfl
/-- Characterization of `IsAlgebraicDomain`. -/
@[grind =] theorem isAlgebraicDomain_iff {P : Type*} [PartialOrder P] :
    IsAlgebraicDomain P ↔ Order.IsDirectedComplete P ∧ Order.IsAlgebraicPreorder P := Iff.rfl
/-- Every algebraic domain is a continuous domain. -/
theorem IsAlgebraicDomain.isContinuousDomain {P : Type*} [PartialOrder P]
    (h : IsAlgebraicDomain P) : IsContinuousDomain P :=
  ⟨h.1, @Order.IsAlgebraicPreorder.isContinuousPreorder P _ h.2⟩
/-- `IsAlgebraicDomain` is invariant under order isomorphism. -/
theorem isAlgebraicDomain_iff_of_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) : IsAlgebraicDomain P ↔ IsAlgebraicDomain Q :=
  and_congr (Order.isDirectedComplete_iff_of_orderIso e)
    (Order.isAlgebraicPreorder_iff_of_orderIso e)

/-- A poset `P` is a *continuous semilattice* if it is a continuous domain with binary infima. -/
def IsContinuousSemilattice (P : Type*) [PartialOrder P] : Prop :=
  IsContinuousDomain P ∧ HasBinaryInf P
/-- Unfolding equation for `IsContinuousSemilattice`. -/
theorem isContinuousSemilattice_def (P : Type*) [PartialOrder P] :
    IsContinuousSemilattice P = (IsContinuousDomain P ∧ HasBinaryInf P) := rfl
/-- Characterization of `IsContinuousSemilattice`. -/
@[grind =] theorem isContinuousSemilattice_iff {P : Type*} [PartialOrder P] :
    IsContinuousSemilattice P ↔ IsContinuousDomain P ∧ HasBinaryInf P := Iff.rfl
/-- `IsContinuousSemilattice` is invariant under order isomorphism. -/
theorem isContinuousSemilattice_iff_of_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) : IsContinuousSemilattice P ↔ IsContinuousSemilattice Q :=
  and_congr (isContinuousDomain_iff_of_orderIso e) (hasBinaryInf_iff_of_orderIso e)

/-- A poset `P` is a *continuous sup-semilattice* if it is a continuous domain with binary
suprema. -/
def IsContinuousSupSemilattice (P : Type*) [PartialOrder P] : Prop :=
  IsContinuousDomain P ∧ HasBinarySup P
/-- Unfolding equation for `IsContinuousSupSemilattice`. -/
theorem isContinuousSupSemilattice_def (P : Type*) [PartialOrder P] :
    IsContinuousSupSemilattice P = (IsContinuousDomain P ∧ HasBinarySup P) := rfl
/-- Characterization of `IsContinuousSupSemilattice`. -/
@[grind =] theorem isContinuousSupSemilattice_iff {P : Type*} [PartialOrder P] :
    IsContinuousSupSemilattice P ↔ IsContinuousDomain P ∧ HasBinarySup P := Iff.rfl
/-- `IsContinuousSupSemilattice` is invariant under order isomorphism. -/
theorem isContinuousSupSemilattice_iff_of_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) : IsContinuousSupSemilattice P ↔ IsContinuousSupSemilattice Q :=
  and_congr (isContinuousDomain_iff_of_orderIso e) (hasBinarySup_iff_of_orderIso e)

/-- A poset `P` is a *continuous lattice* if it is a continuous domain in which every subset has a
least upper bound. -/
def IsContinuousLattice (P : Type*) [PartialOrder P] : Prop :=
  IsContinuousDomain P ∧ IsCompleteLatticePoset P
/-- Unfolding equation for `IsContinuousLattice`. -/
theorem isContinuousLattice_def (P : Type*) [PartialOrder P] :
    IsContinuousLattice P = (IsContinuousDomain P ∧ IsCompleteLatticePoset P) := rfl
/-- Characterization of `IsContinuousLattice`. -/
@[grind =] theorem isContinuousLattice_iff {P : Type*} [PartialOrder P] :
    IsContinuousLattice P ↔ IsContinuousDomain P ∧ IsCompleteLatticePoset P := Iff.rfl
/-- `IsContinuousLattice` is invariant under order isomorphism. -/
theorem isContinuousLattice_iff_of_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) : IsContinuousLattice P ↔ IsContinuousLattice Q :=
  and_congr (isContinuousDomain_iff_of_orderIso e) (isCompleteLatticePoset_iff_of_orderIso e)

/-- A poset `P` is a *bc-domain* if it is both a bounded-complete poset and a continuous domain. -/
def IsBcDomain (P : Type*) [PartialOrder P] : Prop := IsBcPoset P ∧ IsContinuousDomain P
/-- Unfolding equation for `IsBcDomain`. -/
theorem isBcDomain_def (P : Type*) [PartialOrder P] :
    IsBcDomain P = (IsBcPoset P ∧ IsContinuousDomain P) := rfl
/-- Characterization of `IsBcDomain`. -/
@[grind =] theorem isBcDomain_iff {P : Type*} [PartialOrder P] :
    IsBcDomain P ↔ IsBcPoset P ∧ IsContinuousDomain P := Iff.rfl
/-- `IsBcDomain` is invariant under order isomorphism. -/
theorem isBcDomain_iff_of_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) : IsBcDomain P ↔ IsBcDomain Q :=
  and_congr (isBcPoset_iff_of_orderIso e) (isContinuousDomain_iff_of_orderIso e)

/-- A poset `L` is an *arithmetic semilattice* if it is an algebraic domain with binary infima
whose compact elements form a subsemilattice of `L`. -/
def IsArithmeticSemilattice (L : Type*) [PartialOrder L] : Prop :=
  IsAlgebraicDomain L ∧ HasBinaryInf L ∧ IsSubsemilattice (compactElements L)
/-- Unfolding equation for `IsArithmeticSemilattice`. -/
theorem isArithmeticSemilattice_def (L : Type*) [PartialOrder L] :
    IsArithmeticSemilattice L =
      (IsAlgebraicDomain L ∧ HasBinaryInf L ∧ IsSubsemilattice (compactElements L)) := rfl
/-- Characterization of `IsArithmeticSemilattice`. -/
@[grind =] theorem isArithmeticSemilattice_iff {L : Type*} [PartialOrder L] :
    IsArithmeticSemilattice L ↔
      IsAlgebraicDomain L ∧ HasBinaryInf L ∧ IsSubsemilattice (compactElements L) := Iff.rfl
/-- `IsArithmeticSemilattice` is invariant under order isomorphism. -/
theorem isArithmeticSemilattice_iff_of_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) : IsArithmeticSemilattice P ↔ IsArithmeticSemilattice Q := by
  refine and_congr (isAlgebraicDomain_iff_of_orderIso e)
    (and_congr (hasBinaryInf_iff_of_orderIso e) ?_)
  rw [← image_compactElements_orderIso e, isSubsemilattice_image_iff_of_orderIso]

end DomainHierarchy

/-! ### Unbundled Relation Predicates, Way-Below Lemmas, and Domain Bases -/

/-- A binary relation `R` on `U` is *reflexive* if `R x x` holds for every `x : U`. -/
def Reflexive {U : Type*} (R : U → U → Prop) : Prop := ∀ x : U, R x x
/-- Unfolding equation for `Reflexive`. -/
theorem reflexive_def {U : Type*} (R : U → U → Prop) : Reflexive R = (∀ x : U, R x x) := rfl
/-- Characterization of `Reflexive`. -/
@[grind =] theorem reflexive_iff {U : Type*} {R : U → U → Prop} :
    Reflexive R ↔ ∀ x : U, R x x := Iff.rfl
/-- Bridge between `Reflexive` and `Std.Refl`. -/
theorem reflexive_iff_stdRefl {U : Type*} {R : U → U → Prop} : Reflexive R ↔ Std.Refl R :=
  ⟨fun h ↦ ⟨h⟩, fun h ↦ h.refl⟩

/-- A binary relation `R` on `U` is *transitive* if `R x y` and `R y z` imply `R x z`. -/
def Transitive {U : Type*} (R : U → U → Prop) : Prop := ∀ ⦃x y z : U⦄, R x y → R y z → R x z
/-- Unfolding equation for `Transitive`. -/
theorem transitive_def {U : Type*} (R : U → U → Prop) :
    Transitive R = (∀ ⦃x y z : U⦄, R x y → R y z → R x z) := rfl
/-- Characterization of `Transitive`. -/
@[grind =] theorem transitive_iff {U : Type*} {R : U → U → Prop} :
    Transitive R ↔ ∀ ⦃x y z : U⦄, R x y → R y z → R x z := Iff.rfl
/-- Bridge between `Transitive` and `IsTrans`. -/
theorem transitive_iff_isTrans {U : Type*} {R : U → U → Prop} : Transitive R ↔ IsTrans U R :=
  ⟨fun h ↦ ⟨fun x y z ↦ @h x y z⟩, fun h _ _ _ ↦ h.trans _ _ _⟩

/-- If `x` is way below `y`, then `x ≤ y`. -/
theorem wayBelow_le {P : Type*} [Preorder P] {x y : P} (h : Order.WayBelow x y) : x ≤ y :=
  h.le_of_preorder
/-- Monotonicity of `Order.WayBelow` with respect to `≤` on both sides. -/
theorem wayBelow_of_le_of_wayBelow_of_le {P : Type*} [Preorder P] {u x y z : P} (hux : u ≤ x)
    (hxy : Order.WayBelow x y) (hyz : y ≤ z) : Order.WayBelow u z := hxy.mono hux hyz
/-- Transitivity of `Order.WayBelow` on any preorder. -/
theorem wayBelow_trans {P : Type*} [Preorder P] {x y z : P} (hxy : Order.WayBelow x y)
    (hyz : Order.WayBelow y z) : Order.WayBelow x z := hyz.mono hxy.le_of_preorder le_rfl
/-- `Order.WayBelow` is a transitive binary relation on any preorder `P`. -/
theorem transitive_wayBelow (P : Type*) [Preorder P] :
    Transitive (Order.WayBelow : P → P → Prop) := fun _ _ _ ↦ wayBelow_trans
/-- Interpolation property of `Order.WayBelow` in a continuous poset. -/
theorem exists_wayBelow_between {P : Type*} [PartialOrder P] [Order.IsContinuousPreorder P]
    {x z : P} (hxz : Order.WayBelow x z) : ∃ y : P, Order.WayBelow x y ∧ Order.WayBelow y z :=
  hxz.exists_between

/-- A subset `B` of a preorder `P` is a *basis* for `P` if for every `a : P` there exists a
nonempty upward-directed subset `D ⊆ B ∩ wayBelowLower a` with least upper bound `a` in `P`. -/
def IsDomainBasis {P : Type*} [Preorder P] (B : Set P) : Prop :=
  ∀ a : P, ∃ D : Set P, D.Nonempty ∧ DirectedOn (· ≤ ·) D ∧
    D ⊆ B ∩ wayBelowLower a ∧ IsLUB D a
/-- Unfolding equation for `IsDomainBasis`. -/
theorem isDomainBasis_def {P : Type*} [Preorder P] (B : Set P) :
    IsDomainBasis B = (∀ a : P, ∃ D : Set P, D.Nonempty ∧ DirectedOn (· ≤ ·) D ∧
      D ⊆ B ∩ wayBelowLower a ∧ IsLUB D a) := rfl
/-- Characterization of `IsDomainBasis`. -/
@[grind =] theorem isDomainBasis_iff {P : Type*} [Preorder P] {B : Set P} :
    IsDomainBasis B ↔ ∀ a : P, ∃ D : Set P, D.Nonempty ∧ DirectedOn (· ≤ ·) D ∧
      D ⊆ B ∩ wayBelowLower a ∧ IsLUB D a := Iff.rfl

/-- For any basis `B` of `P` and `a : P`, `B ∩ wayBelowLower a` is nonempty. -/
theorem IsDomainBasis.nonempty_inter_wayBelowLower {P : Type*} [Preorder P] {B : Set P}
    (hB : IsDomainBasis B) (a : P) : (B ∩ wayBelowLower a).Nonempty :=
  let ⟨_, ⟨d, hd⟩, _, hsub, _⟩ := hB a; ⟨d, hsub hd⟩

/-- For any basis `B` of `P` and `a : P`, `B ∩ wayBelowLower a` is upward-directed. -/
theorem IsDomainBasis.directedOn_inter_wayBelowLower {P : Type*} [Preorder P] {B : Set P}
    (hB : IsDomainBasis B) (a : P) : DirectedOn (· ≤ ·) (B ∩ wayBelowLower a) := by
  obtain ⟨D, hne, hdir, hsub, hlub⟩ := hB a
  intro x₁ hx₁ x₂ hx₂
  obtain ⟨d₁, hd₁, hx₁d₁⟩ := hx₁.2 a hne hdir hlub le_rfl
  obtain ⟨d₂, hd₂, hx₂d₂⟩ := hx₂.2 a hne hdir hlub le_rfl
  obtain ⟨d, hd, hd₁d, hd₂d⟩ := hdir d₁ hd₁ d₂ hd₂
  exact ⟨d, hsub hd, hx₁d₁.trans hd₁d, hx₂d₂.trans hd₂d⟩

/-- For any basis `B` of `P` and `a : P`, `a` is a least upper bound of `B ∩ wayBelowLower a`. -/
theorem IsDomainBasis.isLUB_inter_wayBelowLower {P : Type*} [Preorder P] {B : Set P}
    (hB : IsDomainBasis B) (a : P) : IsLUB (B ∩ wayBelowLower a) a :=
  let ⟨_, _, _, hsub, hlub⟩ := hB a
  ⟨fun _ hx ↦ hx.2.le_of_preorder, fun _ hb ↦ hlub.2 fun _ hd ↦ hb (hsub hd)⟩

/-- Equivalent characterization of `IsDomainBasis B` directly in terms of `B ∩ wayBelowLower a`. -/
theorem isDomainBasis_iff_inter_wayBelowLower {P : Type*} [Preorder P] {B : Set P} :
    IsDomainBasis B ↔ ∀ a : P, (B ∩ wayBelowLower a).Nonempty ∧
      DirectedOn (· ≤ ·) (B ∩ wayBelowLower a) ∧ IsLUB (B ∩ wayBelowLower a) a :=
  ⟨fun hB a ↦ ⟨hB.nonempty_inter_wayBelowLower a, hB.directedOn_inter_wayBelowLower a,
      hB.isLUB_inter_wayBelowLower a⟩,
    fun h a ↦ ⟨B ∩ wayBelowLower a, (h a).1, (h a).2.1, Subset.rfl, (h a).2.2⟩⟩

/-- Equivalence between `IsDomainBasis B` and `Order.IsDomainBasis B`. -/
theorem isDomainBasis_iff_orderIsDomainBasis {P : Type*} [Preorder P] {B : Set P} :
    IsDomainBasis B ↔ Order.IsDomainBasis B :=
  isDomainBasis_iff_inter_wayBelowLower.trans Order.isDomainBasis_iff.symm

/-- `Set.univ` is a basis of any continuous preorder `P`. -/
theorem isDomainBasis_univ {P : Type*} [Preorder P] [Order.IsContinuousPreorder P] :
    IsDomainBasis (Set.univ : Set P) :=
  fun a ↦ ⟨wayBelowLower a, Order.IsContinuousPreorder.nonempty_wayBelow a,
    Order.IsContinuousPreorder.directedOn_wayBelow a,
    fun _ hx ↦ ⟨trivial, hx⟩, Order.IsContinuousPreorder.isLUB_wayBelow a⟩

/-- A poset `P` is continuous if and only if `P` admits a basis. -/
theorem isContinuousPreorder_iff_exists_isDomainBasis {P : Type*} [PartialOrder P] :
    Order.IsContinuousPreorder P ↔ ∃ B : Set P, IsDomainBasis B :=
  ⟨fun _ ↦ ⟨Set.univ, isDomainBasis_univ⟩, fun ⟨_, hB⟩ ↦
    Order.isContinuousPreorder_of_exists_directed_subset_wayBelow fun a ↦
      let ⟨D, hne, hdir, hsub, hlub⟩ := hB a
      ⟨D, hne, hdir, hsub.trans inter_subset_right, hlub⟩⟩

/-- A preorder `P` is algebraic if and only if its set `compactElements P` of compact elements is a
basis for `P`. -/
theorem isAlgebraicPreorder_iff_isDomainBasis_compactElements {P : Type*} [Preorder P] :
    Order.IsAlgebraicPreorder P ↔ IsDomainBasis (compactElements P) := by
  rw [Order.isAlgebraicPreorder_iff_wayBelow_self, isDomainBasis_iff_inter_wayBelowLower]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ a ↦ ⟨h₁ a, h₂ a, h₃ a⟩,
    fun h ↦ ⟨fun a ↦ (h a).1, fun a ↦ (h a).2.1, fun a ↦ (h a).2.2⟩⟩

end Papers.arxiv_2211_17099
