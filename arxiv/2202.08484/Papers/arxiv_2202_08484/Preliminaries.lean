module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susmita Mallick, "Interior ideal in regular
   and intra regular semigroup", arXiv:2202.08484, https://arxiv.org/abs/2202.08484. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.GreenRelations
public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import PaperLib.GroupTheory.Semigroup.ReesMatrix
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Preliminaries on Semigroup Ideals, Interior Ideals, and Regularity

Section 1 of Susmita Mallick, *"Interior ideal in regular and intra regular semigroup"*
(`arXiv:2202.08484v1`), formalized under standard Lean axioms.

Following the paper's conventions, every subsemigroup, one-sided ideal, two-sided ideal,
bi-ideal, quasi-ideal, and interior ideal is required to be non-empty. Both bundled `@[ext]`
structures (equipped with `SetLike`, `PartialOrder`, and `MulMemClass`) and parallel set-level
predicates are provided and bridged cleanly to `PaperLib.GroupTheory.Semigroup`.

## Main declarations

- Pointwise set helpers: `mem_mul_univ_iff`, `mem_univ_mul_iff`,
  `mem_univ_mul_singleton_mul_univ_iff`, `mem_singleton_mul_univ_mul_singleton_iff`,
  `mem_univ_mul_singleton_iff`, `mem_mul_singleton_univ_iff`.
- Set-level predicates: `IsNonemptySubsemigroupSet`, `IsLeftIdeal`, `IsRightIdeal`, `IsIdeal`,
  `IsBiIdealSet`, `IsQuasiIdealSet`, `IsInteriorIdealSet`.
- Bundled structures: `NonemptySubsemigroup`, `LeftIdeal`, `RightIdeal`, `TwoSidedIdealOf`,
  `BiIdeal`, `QuasiIdeal`, `InteriorIdeal`.
- Semigroup classes and principal ideals: `IsIntraRegular`, `IsDuo`, `principalLeftIdeal`,
  `principalRightIdeal`, `principalTwoSidedIdeal`, `sandwichInteriorIdeal`,
  `principalInteriorIdeal`.
- Spectral predicates on interior ideals: `InteriorIdeal.IsSemiprime`,
  `InteriorIdeal.IsCompletelySemiprime`, `InteriorIdeal.IsPrime`,
  `InteriorIdeal.IsStronglyPrime`, `InteriorIdeal.IsIrreducible`,
  `InteriorIdeal.IsStronglyIrreducible`, with `InteriorIdeal.IsPrime.isStronglyPrime`.
- Core Section 1 characterizations and witnesses: `TwoSidedIdealOf.toInteriorIdeal`, `Ex12Elem`,
  `ex12PaperMul_not_assoc`, `Ex12Semigroup`, `Ex15Elem`,
  `isRegular_iff_rightIdeal_inter_leftIdeal_eq_mul`,
  `isRegular_iff_forall_quasiIdeal_mul_univ_mul_eq`,
  `isRegular_iff_forall_biIdeal_mul_univ_mul_eq`, `BiIdeal.toQuasiIdealOfIsRegular`,
  `ZeroTwoSemigroup`, `BiIdeal.toTwoSidedIdealOfIsRegularIsDuo`.

## Source correspondence

- `main.tex`:
  - Section 1 preliminaries (lines 105–127): non-empty ideal hierarchy, regularity,
    intra-regularity, duo semigroups, and principal ideals.
  - Lemma 1.1: `TwoSidedIdealOf.toInteriorIdeal`, `IsIdeal.isInteriorIdealSet`.
  - Example 1.2 (lines 136–161): `ex12PaperMul_not_assoc` and repaired `Ex12Semigroup`.
  - Definitions 1.3–1.4 (lines 173–194): `InteriorIdeal.IsSemiprime`,
    `InteriorIdeal.IsCompletelySemiprime`, `InteriorIdeal.IsPrime`,
    `InteriorIdeal.IsStronglyPrime`, `InteriorIdeal.IsIrreducible`,
    `InteriorIdeal.IsStronglyIrreducible`.
  - Remark and Example 1.5 (lines 196–226): `InteriorIdeal.IsStronglyPrime.isPrime`,
    `InteriorIdeal.IsPrime.isSemiprime`, `InteriorIdeal.IsPrime.isStronglyPrime`, `Ex15Elem`.
  - Lemma 1.6: `isRegular_iff_rightIdeal_inter_leftIdeal_eq_mul`.
  - Lemma 1.7: `isRegular_iff_forall_quasiIdeal_mul_univ_mul_eq`.
  - Lemma 1.8: `isRegular_iff_forall_biIdeal_mul_univ_mul_eq`.
  - Lemma 1.9: `RightIdeal.toQuasiIdeal`, `LeftIdeal.toQuasiIdeal`.
  - Theorem 1.10: `BiIdeal.toQuasiIdealOfIsRegular`, `QuasiIdeal.toBiIdeal`,
    `isBiIdealSet_iff_isQuasiIdealSet_of_isRegular`, and `ZeroTwoSemigroup`.
  - Theorem 1.11: `BiIdeal.toTwoSidedIdealOfIsRegularIsDuo`.

## Formalization Notes

- Example 1.2 (lines 141–153): the printed $4 \times 4$ table (`ex12PaperMul`) fails
  associativity, since $(a \cdot a) \cdot b = c \ne b = a \cdot (a \cdot b)$
  (`ex12PaperMul_not_assoc`). We also formalize the repaired associative semigroup `Ex12Semigroup`
  on which $\{b, d\}$ and $\{c, d\}$ are interior ideals but neither left nor right ideals.
- Remark after Definition 1.4 (line 198): the remark asserts that a prime interior ideal is not
  necessarily strongly prime, whereas `InteriorIdeal.IsPrime.isStronglyPrime` proves that every
  prime interior ideal in any semigroup is strongly prime.
- Theorem 1.10 (lines 251–255): the clause "and conversely" refers to the unconditional fact
  that every quasi-ideal of a semigroup is a bi-ideal (`QuasiIdeal.toBiIdeal`), rather than
  claiming that coincidence of bi-ideals and quasi-ideals implies regularity (which fails on
  `ZeroTwoSemigroup`).
-/

@[expose] public section

namespace Papers.arxiv_2202_08484

open scoped Pointwise

/-! ### 1. Pointwise Set Multiplication Helpers -/

section PointwiseHelpers
variable {S : Type*} [Semigroup S]

/-- Membership in $A S = A \cdot \mathrm{univ}$. -/
theorem mem_mul_univ_iff {A : Set S} {y : S} :
    y ∈ A * Set.univ ↔ ∃ a ∈ A, ∃ s : S, a * s = y := by
  simp only [Set.mem_mul, Set.mem_univ, true_and]

/-- Membership in $S A = \mathrm{univ} \cdot A$. -/
theorem mem_univ_mul_iff {A : Set S} {y : S} :
    y ∈ Set.univ * A ↔ ∃ s : S, ∃ a ∈ A, s * a = y := by
  simp only [Set.mem_mul, Set.mem_univ, true_and]

/-- Membership in $A S B = A \cdot \mathrm{univ} \cdot B$. -/
theorem mem_mul_univ_mul_iff {A B : Set S} {y : S} :
    y ∈ A * Set.univ * B ↔ ∃ a ∈ A, ∃ s : S, ∃ b ∈ B, a * s * b = y :=
  ⟨fun ⟨_, hw, b, hb, h⟩ ↦ let ⟨a, ha, s, hs⟩ := mem_mul_univ_iff.mp hw; ⟨a, ha, s, b, hb, hs ▸ h⟩,
   fun ⟨a, ha, s, b, hb, h⟩ ↦ ⟨a * s, Set.mul_mem_mul ha trivial, b, hb, h⟩⟩

/-- Membership in $S A S = \mathrm{univ} \cdot A \cdot \mathrm{univ}$. -/
theorem mem_univ_mul_mul_univ_iff {A : Set S} {y : S} :
    y ∈ Set.univ * A * Set.univ ↔ ∃ s₁ : S, ∃ a ∈ A, ∃ s₂ : S, s₁ * a * s₂ = y :=
  ⟨fun ⟨_, hw, s₂, _, h⟩ ↦ let ⟨s₁, a, ha, hs⟩ := mem_univ_mul_iff.mp hw; ⟨s₁, a, ha, s₂, hs ▸ h⟩,
   fun ⟨s₁, a, ha, s₂, h⟩ ↦ ⟨s₁ * a, Set.mul_mem_mul trivial ha, s₂, trivial, h⟩⟩

/-- Inclusion $A S \subseteq B$ in elementwise form. -/
theorem mul_univ_subset_iff {A B : Set S} :
    A * Set.univ ⊆ B ↔ ∀ ⦃a : S⦄, a ∈ A → ∀ s : S, a * s ∈ B :=
  ⟨fun h _ ha s ↦ h (Set.mul_mem_mul ha (Set.mem_univ s)),
   fun h _ hx ↦ let ⟨_, ha, s, hs⟩ := mem_mul_univ_iff.mp hx; hs ▸ h ha s⟩

/-- Inclusion $S A \subseteq B$ in elementwise form. -/
theorem univ_mul_subset_iff {A B : Set S} :
    Set.univ * A ⊆ B ↔ ∀ (s : S) ⦃a : S⦄, a ∈ A → s * a ∈ B :=
  ⟨fun h s _ ha ↦ h (Set.mul_mem_mul (Set.mem_univ s) ha),
   fun h _ hx ↦ let ⟨s, _, ha, hs⟩ := mem_univ_mul_iff.mp hx; hs ▸ h s ha⟩

/-- Inclusion $A S B \subseteq C$ in elementwise form. -/
theorem mul_univ_mul_subset_iff {A B C : Set S} :
    A * Set.univ * B ⊆ C ↔ ∀ ⦃a : S⦄, a ∈ A → ∀ s : S, ∀ ⦃b : S⦄, b ∈ B → a * s * b ∈ C :=
  ⟨fun h a ha s b hb ↦ h (mem_mul_univ_mul_iff.mpr ⟨a, ha, s, b, hb, rfl⟩),
   fun h _ hx ↦ let ⟨_, ha, s, _, hb, hs⟩ := mem_mul_univ_mul_iff.mp hx; hs ▸ h ha s hb⟩

/-- Inclusion $S A S \subseteq B$ in elementwise form. -/
theorem univ_mul_mul_univ_subset_iff {A B : Set S} :
    Set.univ * A * Set.univ ⊆ B ↔ ∀ (s₁ : S) ⦃a : S⦄, a ∈ A → ∀ s₂ : S, s₁ * a * s₂ ∈ B :=
  ⟨fun h s₁ a ha s₂ ↦ h (mem_univ_mul_mul_univ_iff.mpr ⟨s₁, a, ha, s₂, rfl⟩),
   fun h _ hx ↦ let ⟨s₁, _, ha, s₂, hs⟩ := mem_univ_mul_mul_univ_iff.mp hx; hs ▸ h s₁ ha s₂⟩

/-- Membership in $S \{a\} S$. -/
theorem mem_univ_mul_singleton_mul_univ_iff {a y : S} :
    y ∈ Set.univ * ({a} : Set S) * Set.univ ↔ ∃ s₁ s₂ : S, s₁ * a * s₂ = y := by
  simp only [mem_univ_mul_mul_univ_iff, Set.mem_singleton_iff, exists_eq_left]

/-- Membership in $\{a\} S \{a\}$. -/
theorem mem_singleton_mul_univ_mul_singleton_iff {a y : S} :
    y ∈ ({a} : Set S) * Set.univ * ({a} : Set S) ↔ ∃ s : S, a * s * a = y := by
  simp only [mem_mul_univ_mul_iff, Set.mem_singleton_iff, exists_eq_left]

/-- Membership in $S \{a\}$. -/
theorem mem_univ_mul_singleton_iff {a y : S} :
    y ∈ Set.univ * ({a} : Set S) ↔ ∃ s : S, s * a = y := by
  simp only [mem_univ_mul_iff, Set.mem_singleton_iff, exists_eq_left]

/-- Membership in $\{a\} S$. -/
theorem mem_mul_singleton_univ_iff {a y : S} :
    y ∈ ({a} : Set S) * Set.univ ↔ ∃ s : S, a * s = y := by
  simp only [mem_mul_univ_iff, Set.mem_singleton_iff, exists_eq_left]

end PointwiseHelpers

/-! ### 2. Set-Level Subsemigroup and Ideal Predicates -/

section SetPredicates
variable {S : Type*} [Semigroup S]

/-- A subset $A \subseteq S$ is a *non-empty subsemigroup* if $A \ne \emptyset$ and
$A A \subseteq A$. -/
def IsNonemptySubsemigroupSet (A : Set S) : Prop := A.Nonempty ∧ A * A ⊆ A
lemma isNonemptySubsemigroupSet_def (A : Set S) :
    IsNonemptySubsemigroupSet A = (A.Nonempty ∧ A * A ⊆ A) := rfl
@[simp, grind =] theorem isNonemptySubsemigroupSet_iff {A : Set S} :
    IsNonemptySubsemigroupSet A ↔ A.Nonempty ∧ A * A ⊆ A := Iff.rfl
/-- Elementwise characterization of `IsNonemptySubsemigroupSet`. -/
theorem isNonemptySubsemigroupSet_iff_forall {A : Set S} :
    IsNonemptySubsemigroupSet A ↔ A.Nonempty ∧ ∀ ⦃a b : S⦄, a ∈ A → b ∈ A → a * b ∈ A :=
  ⟨fun ⟨hne, h⟩ ↦ ⟨hne, fun _ _ ha hb ↦ h (Set.mul_mem_mul ha hb)⟩,
   fun ⟨hne, h⟩ ↦ ⟨hne, Set.mul_subset_iff.mpr fun _ ha _ hb ↦ h ha hb⟩⟩
/-- Conversion from `IsNonemptySubsemigroupSet` to `Subsemigroup S`. -/
def IsNonemptySubsemigroupSet.toSubsemigroup {A : Set S} (hA : IsNonemptySubsemigroupSet A) :
    Subsemigroup S where
  carrier := A
  mul_mem' ha hb := (isNonemptySubsemigroupSet_iff_forall.mp hA).2 ha hb

/-- A subset $L \subseteq S$ is a *left ideal* if $L \ne \emptyset$ and $S L \subseteq L$. -/
def IsLeftIdeal (L : Set S) : Prop := L.Nonempty ∧ Set.univ * L ⊆ L
lemma isLeftIdeal_def (L : Set S) : IsLeftIdeal L = (L.Nonempty ∧ Set.univ * L ⊆ L) := rfl
@[simp, grind =] theorem isLeftIdeal_iff {L : Set S} :
    IsLeftIdeal L ↔ L.Nonempty ∧ Set.univ * L ⊆ L := Iff.rfl
theorem isLeftIdeal_iff_nonempty_isLeftIdealSet {L : Set S} :
    IsLeftIdeal L ↔ L.Nonempty ∧ Semigroup.IsLeftIdealSet L := by
  simp only [isLeftIdeal_iff, univ_mul_subset_iff, Semigroup.isLeftIdealSet_iff]
theorem IsLeftIdeal.isNonemptySubsemigroupSet {L : Set S} (hL : IsLeftIdeal L) :
    IsNonemptySubsemigroupSet L :=
  ⟨hL.1, (Set.mul_subset_mul_right (Set.subset_univ L)).trans hL.2⟩

/-- A subset $R \subseteq S$ is a *right ideal* if $R \ne \emptyset$ and $R S \subseteq R$. -/
def IsRightIdeal (R : Set S) : Prop := R.Nonempty ∧ R * Set.univ ⊆ R
lemma isRightIdeal_def (R : Set S) : IsRightIdeal R = (R.Nonempty ∧ R * Set.univ ⊆ R) := rfl
@[simp, grind =] theorem isRightIdeal_iff {R : Set S} :
    IsRightIdeal R ↔ R.Nonempty ∧ R * Set.univ ⊆ R := Iff.rfl
theorem isRightIdeal_iff_nonempty_isRightIdealSet {R : Set S} :
    IsRightIdeal R ↔ R.Nonempty ∧ Semigroup.IsRightIdealSet R := by
  simp only [isRightIdeal_iff, mul_univ_subset_iff, Semigroup.isRightIdealSet_iff]
  exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne, fun x s hx ↦ h hx s⟩, fun ⟨hne, h⟩ ↦ ⟨hne, fun _ hx s ↦ h _ s hx⟩⟩
theorem IsRightIdeal.isNonemptySubsemigroupSet {R : Set S} (hR : IsRightIdeal R) :
    IsNonemptySubsemigroupSet R :=
  ⟨hR.1, (Set.mul_subset_mul_left (Set.subset_univ R)).trans hR.2⟩

/-- A subset $I \subseteq S$ is a (two-sided) *ideal* if $I \ne \emptyset$, $S I \subseteq I$,
and $I S \subseteq I$. -/
def IsIdeal (I : Set S) : Prop := I.Nonempty ∧ Set.univ * I ⊆ I ∧ I * Set.univ ⊆ I
lemma isIdeal_def (I : Set S) :
    IsIdeal I = (I.Nonempty ∧ Set.univ * I ⊆ I ∧ I * Set.univ ⊆ I) := rfl
@[simp, grind =] theorem isIdeal_iff {I : Set S} :
    IsIdeal I ↔ I.Nonempty ∧ Set.univ * I ⊆ I ∧ I * Set.univ ⊆ I := Iff.rfl
theorem isIdeal_iff_isLeftIdeal_and_isRightIdeal {I : Set S} :
    IsIdeal I ↔ IsLeftIdeal I ∧ IsRightIdeal I :=
  ⟨fun ⟨hne, hl, hr⟩ ↦ ⟨⟨hne, hl⟩, ⟨hne, hr⟩⟩, fun ⟨⟨hne, hl⟩, ⟨_, hr⟩⟩ ↦ ⟨hne, hl, hr⟩⟩
theorem isIdeal_iff_nonempty_isTwoSidedIdeal {I : Set S} :
    IsIdeal I ↔ I.Nonempty ∧ Semigroup.IsTwoSidedIdeal I := by
  rw [isIdeal_iff_isLeftIdeal_and_isRightIdeal, isLeftIdeal_iff_nonempty_isLeftIdealSet,
    isRightIdeal_iff_nonempty_isRightIdealSet, Semigroup.isTwoSidedIdeal_iff]
  exact ⟨fun ⟨⟨hne, hl⟩, ⟨_, hr⟩⟩ ↦ ⟨hne, hl, hr⟩, fun ⟨hne, hl, hr⟩ ↦ ⟨⟨hne, hl⟩, ⟨hne, hr⟩⟩⟩
theorem IsIdeal.isLeftIdeal {I : Set S} (hI : IsIdeal I) : IsLeftIdeal I := ⟨hI.1, hI.2.1⟩
theorem IsIdeal.isRightIdeal {I : Set S} (hI : IsIdeal I) : IsRightIdeal I := ⟨hI.1, hI.2.2⟩
theorem IsIdeal.isNonemptySubsemigroupSet {I : Set S} (hI : IsIdeal I) :
    IsNonemptySubsemigroupSet I := hI.isLeftIdeal.isNonemptySubsemigroupSet

/-- A subset $B \subseteq S$ is a *bi-ideal* if it is a non-empty subsemigroup with
$B S B \subseteq B$. -/
def IsBiIdealSet (B : Set S) : Prop := IsNonemptySubsemigroupSet B ∧ B * Set.univ * B ⊆ B
lemma isBiIdealSet_def (B : Set S) :
    IsBiIdealSet B = (IsNonemptySubsemigroupSet B ∧ B * Set.univ * B ⊆ B) := rfl
@[simp, grind =] theorem isBiIdealSet_iff {B : Set S} :
    IsBiIdealSet B ↔ IsNonemptySubsemigroupSet B ∧ B * Set.univ * B ⊆ B := Iff.rfl
theorem isBiIdealSet_iff_nonempty {B : Set S} :
    IsBiIdealSet B ↔ B.Nonempty ∧ B * B ⊆ B ∧ B * Set.univ * B ⊆ B :=
  ⟨fun ⟨⟨hne, hmul⟩, hbi⟩ ↦ ⟨hne, hmul, hbi⟩, fun ⟨hne, hmul, hbi⟩ ↦ ⟨⟨hne, hmul⟩, hbi⟩⟩
theorem isBiIdealSet_iff_forall {B : Set S} :
    IsBiIdealSet B ↔ B.Nonempty ∧ (∀ ⦃a b : S⦄, a ∈ B → b ∈ B → a * b ∈ B) ∧
      (∀ ⦃b₁ : S⦄, b₁ ∈ B → ∀ s : S, ∀ ⦃b₂ : S⦄, b₂ ∈ B → b₁ * s * b₂ ∈ B) := by
  rw [isBiIdealSet_iff, isNonemptySubsemigroupSet_iff_forall, mul_univ_mul_subset_iff]
  exact and_assoc

/-- A subset $Q \subseteq S$ is a *quasi-ideal* if it is a non-empty subsemigroup with
$Q S \cap S Q \subseteq Q$. -/
def IsQuasiIdealSet (Q : Set S) : Prop :=
  IsNonemptySubsemigroupSet Q ∧ (Q * Set.univ) ∩ (Set.univ * Q) ⊆ Q
lemma isQuasiIdealSet_def (Q : Set S) :
    IsQuasiIdealSet Q = (IsNonemptySubsemigroupSet Q ∧ (Q * Set.univ) ∩ (Set.univ * Q) ⊆ Q) := rfl
@[simp, grind =] theorem isQuasiIdealSet_iff {Q : Set S} :
    IsQuasiIdealSet Q ↔ IsNonemptySubsemigroupSet Q ∧ (Q * Set.univ) ∩ (Set.univ * Q) ⊆ Q :=
  Iff.rfl
theorem mul_subset_of_mul_univ_inter_univ_mul_subset {Q : Set S}
    (hQ : (Q * Set.univ) ∩ (Set.univ * Q) ⊆ Q) : Q * Q ⊆ Q :=
  (Set.subset_inter (Set.mul_subset_mul_left (Set.subset_univ Q))
    (Set.mul_subset_mul_right (Set.subset_univ Q))).trans hQ
theorem isQuasiIdealSet_iff_nonempty_inter_subset {Q : Set S} :
    IsQuasiIdealSet Q ↔ Q.Nonempty ∧ (Q * Set.univ) ∩ (Set.univ * Q) ⊆ Q :=
  ⟨fun h ↦ ⟨h.1.1, h.2⟩,
   fun ⟨hne, hsub⟩ ↦ ⟨⟨hne, mul_subset_of_mul_univ_inter_univ_mul_subset hsub⟩, hsub⟩⟩
theorem IsQuasiIdealSet.isBiIdealSet {Q : Set S} (hQ : IsQuasiIdealSet Q) : IsBiIdealSet Q := by
  refine ⟨hQ.1, Set.Subset.trans (Set.subset_inter ?_ ?_) hQ.2⟩
  · rw [mul_assoc]; exact Set.mul_subset_mul_left (Set.subset_univ (Set.univ * Q))
  · exact Set.mul_subset_mul_right (Set.subset_univ (Q * Set.univ))
theorem IsLeftIdeal.isQuasiIdealSet {L : Set S} (hL : IsLeftIdeal L) : IsQuasiIdealSet L :=
  ⟨hL.isNonemptySubsemigroupSet, Set.inter_subset_right.trans hL.2⟩
theorem IsRightIdeal.isQuasiIdealSet {R : Set S} (hR : IsRightIdeal R) : IsQuasiIdealSet R :=
  ⟨hR.isNonemptySubsemigroupSet, Set.inter_subset_left.trans hR.2⟩

/-- A subset $I \subseteq S$ is an *interior ideal* if it is a non-empty subsemigroup with
$S I S \subseteq I$. -/
def IsInteriorIdealSet (I : Set S) : Prop :=
  IsNonemptySubsemigroupSet I ∧ Set.univ * I * Set.univ ⊆ I
lemma isInteriorIdealSet_def (I : Set S) :
    IsInteriorIdealSet I = (IsNonemptySubsemigroupSet I ∧ Set.univ * I * Set.univ ⊆ I) := rfl
@[simp, grind =] theorem isInteriorIdealSet_iff {I : Set S} :
    IsInteriorIdealSet I ↔ IsNonemptySubsemigroupSet I ∧ Set.univ * I * Set.univ ⊆ I := Iff.rfl
theorem isInteriorIdealSet_iff_nonempty {I : Set S} :
    IsInteriorIdealSet I ↔ I.Nonempty ∧ I * I ⊆ I ∧ Set.univ * I * Set.univ ⊆ I :=
  ⟨fun ⟨⟨hne, hmul⟩, hint⟩ ↦ ⟨hne, hmul, hint⟩, fun ⟨hne, hmul, hint⟩ ↦ ⟨⟨hne, hmul⟩, hint⟩⟩
theorem isInteriorIdealSet_iff_forall {I : Set S} :
    IsInteriorIdealSet I ↔ I.Nonempty ∧ (∀ ⦃a b : S⦄, a ∈ I → b ∈ I → a * b ∈ I) ∧
      (∀ (s₁ : S) ⦃x : S⦄, x ∈ I → ∀ s₂ : S, s₁ * x * s₂ ∈ I) := by
  rw [isInteriorIdealSet_iff, isNonemptySubsemigroupSet_iff_forall, univ_mul_mul_univ_subset_iff]
  exact and_assoc
/-- Every two-sided ideal of a semigroup satisfies `IsInteriorIdealSet`. -/
theorem IsIdeal.isInteriorIdealSet {I : Set S} (hI : IsIdeal I) : IsInteriorIdealSet I :=
  ⟨hI.isNonemptySubsemigroupSet, (Set.mul_subset_mul_right hI.2.1).trans hI.2.2⟩
theorem isInteriorIdealSet_of_isTwoSidedIdeal {I : Set S} (hI : Semigroup.IsTwoSidedIdeal I)
    (hne : I.Nonempty) : IsInteriorIdealSet I :=
  (isIdeal_iff_nonempty_isTwoSidedIdeal.mpr ⟨hne, hI⟩).isInteriorIdealSet
end SetPredicates

/-! ### 3. Bundled Structures for Subsemigroups and Ideals -/

/-- A bundled non-empty subsemigroup of a semigroup $S$. -/
@[ext] structure NonemptySubsemigroup (S : Type*) [Semigroup S] where
  /-- Carrier set. -/ carrier : Set S
  /-- Non-emptiness witness. -/ nonempty' : carrier.Nonempty
  /-- Multiplicative closure. -/ mul_mem' : ∀ ⦃a b : S⦄, a ∈ carrier → b ∈ carrier → a * b ∈ carrier

namespace NonemptySubsemigroup
variable {S : Type*} [Semigroup S]
instance instSetLike : SetLike (NonemptySubsemigroup S) S :=
  ⟨carrier, fun a b h ↦ by cases a; cases b; congr⟩
instance instPartialOrder : PartialOrder (NonemptySubsemigroup S) :=
  .ofSetLike (NonemptySubsemigroup S)
instance instMulMemClass : MulMemClass (NonemptySubsemigroup S) S :=
  ⟨fun {_ _ _} ha hb ↦ NonemptySubsemigroup.mul_mem' _ ha hb⟩
instance instNonemptyCoe (T : NonemptySubsemigroup S) : Nonempty T := T.nonempty'.to_subtype
/-- Builds a `NonemptySubsemigroup` from a set satisfying `IsNonemptySubsemigroupSet`. -/
def ofSet (A : Set S) (hA : IsNonemptySubsemigroupSet A) : NonemptySubsemigroup S :=
  ⟨A, hA.1, (isNonemptySubsemigroupSet_iff_forall.mp hA).2⟩
@[simp, norm_cast] theorem coe_ofSet (A : Set S) (hA : IsNonemptySubsemigroupSet A) :
    (ofSet A hA : Set S) = A := rfl
@[simp, grind =] theorem mem_ofSet {A : Set S} (hA : IsNonemptySubsemigroupSet A) {x : S} :
    x ∈ ofSet A hA ↔ x ∈ A := Iff.rfl
theorem nonempty (T : NonemptySubsemigroup S) : (T : Set S).Nonempty := T.nonempty'
theorem isNonemptySubsemigroupSet (T : NonemptySubsemigroup S) :
    IsNonemptySubsemigroupSet (T : Set S) :=
  isNonemptySubsemigroupSet_iff_forall.mpr ⟨T.nonempty, fun _ _ ha hb ↦ mul_mem ha hb⟩
/-- Underlying Mathlib `Subsemigroup S`. -/
def toSubsemigroup (T : NonemptySubsemigroup S) : Subsemigroup S := ⟨T, fun ha hb ↦ mul_mem ha hb⟩
@[simp] theorem coe_toSubsemigroup (T : NonemptySubsemigroup S) :
    (T.toSubsemigroup : Set S) = T := rfl
/-- Builds a `NonemptySubsemigroup` from a `Subsemigroup` and a non-emptiness witness. -/
def ofSubsemigroup (T : Subsemigroup S) (hne : (T : Set S).Nonempty) : NonemptySubsemigroup S :=
  ⟨T, hne, fun {_ _} ha hb ↦ T.mul_mem' ha hb⟩
/-- Whole semigroup `Set.univ` as a `NonemptySubsemigroup`. -/
def univOfNonempty (hne : (Set.univ : Set S).Nonempty) : NonemptySubsemigroup S :=
  ⟨Set.univ, hne, fun _ _ _ _ ↦ trivial⟩
@[simp, norm_cast] theorem coe_univOfNonempty (hne : (Set.univ : Set S).Nonempty) :
    (univOfNonempty hne : Set S) = Set.univ := rfl
instance instTop [Nonempty S] : Top (NonemptySubsemigroup S) := ⟨univOfNonempty Set.univ_nonempty⟩
@[simp] theorem mem_top [Nonempty S] (x : S) : x ∈ (⊤ : NonemptySubsemigroup S) := trivial
@[simp, norm_cast] theorem coe_top [Nonempty S] :
    ((⊤ : NonemptySubsemigroup S) : Set S) = Set.univ := rfl
end NonemptySubsemigroup

/-- A bundled non-empty left ideal of a semigroup $S$. -/
@[ext] structure LeftIdeal (S : Type*) [Semigroup S] where
  /-- Carrier set. -/ carrier : Set S
  /-- Non-emptiness witness. -/ nonempty' : carrier.Nonempty
  /-- Left absorption. -/ mul_left_mem' : ∀ (s : S) ⦃x : S⦄, x ∈ carrier → s * x ∈ carrier

namespace LeftIdeal
variable {S : Type*} [Semigroup S]
instance instSetLike : SetLike (LeftIdeal S) S := ⟨carrier, fun a b h ↦ by cases a; cases b; congr⟩
instance instPartialOrder : PartialOrder (LeftIdeal S) := .ofSetLike (LeftIdeal S)
instance instMulMemClass : MulMemClass (LeftIdeal S) S := ⟨fun {L a _} _ hb ↦ L.mul_left_mem' a hb⟩
instance instNonemptyCoe (L : LeftIdeal S) : Nonempty L := L.nonempty'.to_subtype
/-- Builds a `LeftIdeal` from a set satisfying `IsLeftIdeal`. -/
def ofSet (L : Set S) (hL : IsLeftIdeal L) : LeftIdeal S :=
  ⟨L, hL.1, fun s {_} hx ↦ univ_mul_subset_iff.mp hL.2 s hx⟩
@[simp, norm_cast] theorem coe_ofSet (L : Set S) (hL : IsLeftIdeal L) :
    (ofSet L hL : Set S) = L := rfl
@[simp, grind =] theorem mem_ofSet {L : Set S} (hL : IsLeftIdeal L) {x : S} :
    x ∈ ofSet L hL ↔ x ∈ L := Iff.rfl
theorem nonempty (L : LeftIdeal S) : (L : Set S).Nonempty := L.nonempty'
theorem mul_left_mem (L : LeftIdeal S) (s : S) {x : S} (hx : x ∈ L) : s * x ∈ L :=
  L.mul_left_mem' s hx
theorem univ_mul_subset (L : LeftIdeal S) : Set.univ * (L : Set S) ⊆ (L : Set S) :=
  univ_mul_subset_iff.mpr fun s _ hx ↦ L.mul_left_mem s hx
theorem isLeftIdeal (L : LeftIdeal S) : IsLeftIdeal (L : Set S) := ⟨L.nonempty, L.univ_mul_subset⟩
theorem isLeftIdealSet (L : LeftIdeal S) : Semigroup.IsLeftIdealSet (L : Set S) :=
  fun s _ hx ↦ L.mul_left_mem s hx
/-- Underlying `NonemptySubsemigroup`. -/
def toNonemptySubsemigroup (L : LeftIdeal S) : NonemptySubsemigroup S :=
  NonemptySubsemigroup.ofSet L L.isLeftIdeal.isNonemptySubsemigroupSet
@[simp] theorem coe_toNonemptySubsemigroup (L : LeftIdeal S) :
    (L.toNonemptySubsemigroup : Set S) = L := rfl
/-- Whole semigroup `Set.univ` as a `LeftIdeal`. -/
def univOfNonempty (hne : (Set.univ : Set S).Nonempty) : LeftIdeal S :=
  ⟨Set.univ, hne, fun _ _ _ ↦ trivial⟩
@[simp, norm_cast] theorem coe_univOfNonempty (hne : (Set.univ : Set S).Nonempty) :
    (univOfNonempty hne : Set S) = Set.univ := rfl
instance instTop [Nonempty S] : Top (LeftIdeal S) := ⟨univOfNonempty Set.univ_nonempty⟩
@[simp] theorem mem_top [Nonempty S] (x : S) : x ∈ (⊤ : LeftIdeal S) := trivial
@[simp, norm_cast] theorem coe_top [Nonempty S] : ((⊤ : LeftIdeal S) : Set S) = Set.univ := rfl
end LeftIdeal

/-- A bundled non-empty right ideal of a semigroup $S$. -/
@[ext] structure RightIdeal (S : Type*) [Semigroup S] where
  /-- Carrier set. -/ carrier : Set S
  /-- Non-emptiness witness. -/ nonempty' : carrier.Nonempty
  /-- Right absorption. -/ mul_right_mem' : ∀ ⦃x : S⦄ (s : S), x ∈ carrier → x * s ∈ carrier

namespace RightIdeal
variable {S : Type*} [Semigroup S]
instance instSetLike : SetLike (RightIdeal S) S := ⟨carrier, fun a b h ↦ by cases a; cases b; congr⟩
instance instPartialOrder : PartialOrder (RightIdeal S) := .ofSetLike (RightIdeal S)
instance instMulMemClass : MulMemClass (RightIdeal S) S :=
  ⟨fun {R _ b} ha _ ↦ R.mul_right_mem' b ha⟩
instance instNonemptyCoe (R : RightIdeal S) : Nonempty R := R.nonempty'.to_subtype
/-- Builds a `RightIdeal` from a set satisfying `IsRightIdeal`. -/
def ofSet (R : Set S) (hR : IsRightIdeal R) : RightIdeal S :=
  ⟨R, hR.1, fun {_} s hx ↦ mul_univ_subset_iff.mp hR.2 hx s⟩
@[simp, norm_cast] theorem coe_ofSet (R : Set S) (hR : IsRightIdeal R) :
    (ofSet R hR : Set S) = R := rfl
@[simp, grind =] theorem mem_ofSet {R : Set S} (hR : IsRightIdeal R) {x : S} :
    x ∈ ofSet R hR ↔ x ∈ R := Iff.rfl
theorem nonempty (R : RightIdeal S) : (R : Set S).Nonempty := R.nonempty'
theorem mul_right_mem (R : RightIdeal S) {x : S} (hx : x ∈ R) (s : S) : x * s ∈ R :=
  R.mul_right_mem' s hx
theorem mul_univ_subset (R : RightIdeal S) : (R : Set S) * Set.univ ⊆ (R : Set S) :=
  mul_univ_subset_iff.mpr fun _ hx s ↦ R.mul_right_mem hx s
theorem isRightIdeal (R : RightIdeal S) : IsRightIdeal (R : Set S) :=
  ⟨R.nonempty, R.mul_univ_subset⟩
theorem isRightIdealSet (R : RightIdeal S) : Semigroup.IsRightIdealSet (R : Set S) :=
  fun _ s hx ↦ R.mul_right_mem hx s
/-- Underlying `NonemptySubsemigroup`. -/
def toNonemptySubsemigroup (R : RightIdeal S) : NonemptySubsemigroup S :=
  NonemptySubsemigroup.ofSet R R.isRightIdeal.isNonemptySubsemigroupSet
@[simp] theorem coe_toNonemptySubsemigroup (R : RightIdeal S) :
    (R.toNonemptySubsemigroup : Set S) = R := rfl
/-- Whole semigroup `Set.univ` as a `RightIdeal`. -/
def univOfNonempty (hne : (Set.univ : Set S).Nonempty) : RightIdeal S :=
  ⟨Set.univ, hne, fun _ _ _ ↦ trivial⟩
@[simp, norm_cast] theorem coe_univOfNonempty (hne : (Set.univ : Set S).Nonempty) :
    (univOfNonempty hne : Set S) = Set.univ := rfl
instance instTop [Nonempty S] : Top (RightIdeal S) := ⟨univOfNonempty Set.univ_nonempty⟩
@[simp] theorem mem_top [Nonempty S] (x : S) : x ∈ (⊤ : RightIdeal S) := trivial
@[simp, norm_cast] theorem coe_top [Nonempty S] : ((⊤ : RightIdeal S) : Set S) = Set.univ := rfl
end RightIdeal

/-- A bundled non-empty two-sided ideal of a semigroup $S$. -/
@[ext] structure TwoSidedIdealOf (S : Type*) [Semigroup S] where
  /-- Carrier set. -/ carrier : Set S
  /-- Non-emptiness witness. -/ nonempty' : carrier.Nonempty
  /-- Left absorption. -/ mul_left_mem' : ∀ (s : S) ⦃x : S⦄, x ∈ carrier → s * x ∈ carrier
  /-- Right absorption. -/ mul_right_mem' : ∀ ⦃x : S⦄ (s : S), x ∈ carrier → x * s ∈ carrier

namespace TwoSidedIdealOf
variable {S : Type*} [Semigroup S]
instance instSetLike : SetLike (TwoSidedIdealOf S) S :=
  ⟨carrier, fun a b h ↦ by cases a; cases b; congr⟩
instance instPartialOrder : PartialOrder (TwoSidedIdealOf S) := .ofSetLike (TwoSidedIdealOf S)
instance instMulMemClass : MulMemClass (TwoSidedIdealOf S) S :=
  ⟨fun {I a _} _ hb ↦ I.mul_left_mem' a hb⟩
instance instNonemptyCoe (I : TwoSidedIdealOf S) : Nonempty I := I.nonempty'.to_subtype
/-- Builds a `TwoSidedIdealOf` from a set satisfying `IsIdeal`. -/
def ofSet (I : Set S) (hI : IsIdeal I) : TwoSidedIdealOf S :=
  ⟨I, hI.1, fun s {_} hx ↦ univ_mul_subset_iff.mp hI.2.1 s hx,
    fun {_} s hx ↦ mul_univ_subset_iff.mp hI.2.2 hx s⟩
@[simp, norm_cast] theorem coe_ofSet (I : Set S) (hI : IsIdeal I) : (ofSet I hI : Set S) = I := rfl
@[simp, grind =] theorem mem_ofSet {I : Set S} (hI : IsIdeal I) {x : S} :
    x ∈ ofSet I hI ↔ x ∈ I := Iff.rfl
theorem nonempty (I : TwoSidedIdealOf S) : (I : Set S).Nonempty := I.nonempty'
theorem mul_left_mem (I : TwoSidedIdealOf S) (s : S) {x : S} (hx : x ∈ I) : s * x ∈ I :=
  I.mul_left_mem' s hx
theorem mul_right_mem (I : TwoSidedIdealOf S) {x : S} (hx : x ∈ I) (s : S) : x * s ∈ I :=
  I.mul_right_mem' s hx
theorem univ_mul_subset (I : TwoSidedIdealOf S) : Set.univ * (I : Set S) ⊆ (I : Set S) :=
  univ_mul_subset_iff.mpr fun s _ hx ↦ I.mul_left_mem s hx
theorem mul_univ_subset (I : TwoSidedIdealOf S) : (I : Set S) * Set.univ ⊆ (I : Set S) :=
  mul_univ_subset_iff.mpr fun _ hx s ↦ I.mul_right_mem hx s
theorem isIdeal (I : TwoSidedIdealOf S) : IsIdeal (I : Set S) :=
  ⟨I.nonempty, I.univ_mul_subset, I.mul_univ_subset⟩
theorem isTwoSidedIdeal (I : TwoSidedIdealOf S) : Semigroup.IsTwoSidedIdeal (I : Set S) :=
  ⟨fun s _ hx ↦ I.mul_left_mem s hx, fun _ s hx ↦ I.mul_right_mem hx s⟩
/-- Underlying `LeftIdeal`. -/
def toLeftIdeal (I : TwoSidedIdealOf S) : LeftIdeal S := ⟨I, I.nonempty, I.mul_left_mem'⟩
@[simp] theorem coe_toLeftIdeal (I : TwoSidedIdealOf S) : (I.toLeftIdeal : Set S) = I := rfl
/-- Underlying `RightIdeal`. -/
def toRightIdeal (I : TwoSidedIdealOf S) : RightIdeal S := ⟨I, I.nonempty, I.mul_right_mem'⟩
@[simp] theorem coe_toRightIdeal (I : TwoSidedIdealOf S) : (I.toRightIdeal : Set S) = I := rfl
/-- Coercion to `Semigroup.TwoSidedIdeal`. -/
def toSemigroupTwoSidedIdeal (I : TwoSidedIdealOf S) : Semigroup.TwoSidedIdeal S :=
  Semigroup.TwoSidedIdeal.ofSet I I.isTwoSidedIdeal
@[simp] theorem coe_toSemigroupTwoSidedIdeal (I : TwoSidedIdealOf S) :
    (I.toSemigroupTwoSidedIdeal : Set S) = I := rfl
/-- Underlying `NonemptySubsemigroup`. -/
def toNonemptySubsemigroup (I : TwoSidedIdealOf S) : NonemptySubsemigroup S :=
  I.toLeftIdeal.toNonemptySubsemigroup
@[simp] theorem coe_toNonemptySubsemigroup (I : TwoSidedIdealOf S) :
    (I.toNonemptySubsemigroup : Set S) = I := rfl
/-- Whole semigroup `Set.univ` as a `TwoSidedIdealOf`. -/
def univOfNonempty (hne : (Set.univ : Set S).Nonempty) : TwoSidedIdealOf S :=
  ⟨Set.univ, hne, fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩
@[simp, norm_cast] theorem coe_univOfNonempty (hne : (Set.univ : Set S).Nonempty) :
    (univOfNonempty hne : Set S) = Set.univ := rfl
instance instTop [Nonempty S] : Top (TwoSidedIdealOf S) := ⟨univOfNonempty Set.univ_nonempty⟩
@[simp] theorem mem_top [Nonempty S] (x : S) : x ∈ (⊤ : TwoSidedIdealOf S) := trivial
@[simp, norm_cast] theorem coe_top [Nonempty S] :
    ((⊤ : TwoSidedIdealOf S) : Set S) = Set.univ := rfl
end TwoSidedIdealOf

/-- A bundled non-empty bi-ideal of a semigroup $S$. -/
@[ext] structure BiIdeal (S : Type*) [Semigroup S] where
  /-- Carrier set. -/ carrier : Set S
  /-- Non-emptiness witness. -/ nonempty' : carrier.Nonempty
  /-- Multiplicative closure. -/ mul_mem' : ∀ ⦃a b : S⦄, a ∈ carrier → b ∈ carrier → a * b ∈ carrier
  /-- Bi-ideal absorption. -/
  bi_mem' : ∀ ⦃b₁ : S⦄ (s : S) ⦃b₂ : S⦄, b₁ ∈ carrier → b₂ ∈ carrier → b₁ * s * b₂ ∈ carrier

namespace BiIdeal
variable {S : Type*} [Semigroup S]
instance instSetLike : SetLike (BiIdeal S) S := ⟨carrier, fun a b h ↦ by cases a; cases b; congr⟩
instance instPartialOrder : PartialOrder (BiIdeal S) := .ofSetLike (BiIdeal S)
instance instMulMemClass : MulMemClass (BiIdeal S) S := ⟨fun {B _ _} ha hb ↦ B.mul_mem' ha hb⟩
instance instNonemptyCoe (B : BiIdeal S) : Nonempty B := B.nonempty'.to_subtype
/-- Builds a `BiIdeal` from a set satisfying `IsBiIdealSet`. -/
def ofSet (B : Set S) (hB : IsBiIdealSet B) : BiIdeal S :=
  ⟨B, hB.1.1, (isBiIdealSet_iff_forall.mp hB).2.1,
    fun {_} s {_} hb₁ hb₂ ↦ (isBiIdealSet_iff_forall.mp hB).2.2 hb₁ s hb₂⟩
@[simp, norm_cast] theorem coe_ofSet (B : Set S) (hB : IsBiIdealSet B) :
    (ofSet B hB : Set S) = B := rfl
@[simp, grind =] theorem mem_ofSet {B : Set S} (hB : IsBiIdealSet B) {x : S} :
    x ∈ ofSet B hB ↔ x ∈ B := Iff.rfl
theorem nonempty (B : BiIdeal S) : (B : Set S).Nonempty := B.nonempty'
theorem bi_mem (B : BiIdeal S) {b₁ : S} (s : S) {b₂ : S} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) :
    b₁ * s * b₂ ∈ B := B.bi_mem' s hb₁ hb₂
theorem mul_univ_mul_subset (B : BiIdeal S) : (B : Set S) * Set.univ * (B : Set S) ⊆ (B : Set S) :=
  mul_univ_mul_subset_iff.mpr fun _ hb₁ s _ hb₂ ↦ B.bi_mem s hb₁ hb₂
theorem isBiIdealSet (B : BiIdeal S) : IsBiIdealSet (B : Set S) :=
  isBiIdealSet_iff_forall.mpr ⟨B.nonempty, fun _ _ ha hb ↦ mul_mem ha hb,
    fun _ hb₁ s _ hb₂ ↦ B.bi_mem s hb₁ hb₂⟩
/-- Underlying `NonemptySubsemigroup`. -/
def toNonemptySubsemigroup (B : BiIdeal S) : NonemptySubsemigroup S :=
  NonemptySubsemigroup.ofSet B B.isBiIdealSet.1
@[simp] theorem coe_toNonemptySubsemigroup (B : BiIdeal S) :
    (B.toNonemptySubsemigroup : Set S) = B := rfl
/-- Whole semigroup `Set.univ` as a `BiIdeal`. -/
def univOfNonempty (hne : (Set.univ : Set S).Nonempty) : BiIdeal S :=
  ⟨Set.univ, hne, fun _ _ _ _ ↦ trivial, fun _ _ _ _ _ ↦ trivial⟩
@[simp, norm_cast] theorem coe_univOfNonempty (hne : (Set.univ : Set S).Nonempty) :
    (univOfNonempty hne : Set S) = Set.univ := rfl
instance instTop [Nonempty S] : Top (BiIdeal S) := ⟨univOfNonempty Set.univ_nonempty⟩
@[simp] theorem mem_top [Nonempty S] (x : S) : x ∈ (⊤ : BiIdeal S) := trivial
@[simp, norm_cast] theorem coe_top [Nonempty S] : ((⊤ : BiIdeal S) : Set S) = Set.univ := rfl
end BiIdeal

/-- A bundled non-empty quasi-ideal of a semigroup $S$. -/
@[ext] structure QuasiIdeal (S : Type*) [Semigroup S] where
  /-- Carrier set. -/ carrier : Set S
  /-- Non-emptiness witness. -/ nonempty' : carrier.Nonempty
  /-- Multiplicative closure. -/ mul_mem' : ∀ ⦃a b : S⦄, a ∈ carrier → b ∈ carrier → a * b ∈ carrier
  /-- Quasi-ideal absorption. -/
  quasi_mem' : ∀ ⦃x : S⦄, x ∈ (carrier * Set.univ) ∩ (Set.univ * carrier) → x ∈ carrier

namespace QuasiIdeal
variable {S : Type*} [Semigroup S]
instance instSetLike : SetLike (QuasiIdeal S) S := ⟨carrier, fun a b h ↦ by cases a; cases b; congr⟩
instance instPartialOrder : PartialOrder (QuasiIdeal S) := .ofSetLike (QuasiIdeal S)
instance instMulMemClass : MulMemClass (QuasiIdeal S) S := ⟨fun {Q _ _} ha hb ↦ Q.mul_mem' ha hb⟩
instance instNonemptyCoe (Q : QuasiIdeal S) : Nonempty Q := Q.nonempty'.to_subtype
/-- Builds a `QuasiIdeal` from non-emptiness and $Q S \cap S Q \subseteq Q$. -/
def mkOfInter (carrier : Set S) (nonempty' : carrier.Nonempty)
    (quasi_mem' : (carrier * Set.univ) ∩ (Set.univ * carrier) ⊆ carrier) : QuasiIdeal S :=
  ⟨carrier, nonempty', fun {_ _} ha hb ↦
    mul_subset_of_mul_univ_inter_univ_mul_subset quasi_mem' (Set.mul_mem_mul ha hb),
    fun {_} hx ↦ quasi_mem' hx⟩
/-- Builds a `QuasiIdeal` from a set satisfying `IsQuasiIdealSet`. -/
def ofSet (Q : Set S) (hQ : IsQuasiIdealSet Q) : QuasiIdeal S := mkOfInter Q hQ.1.1 hQ.2
@[simp, norm_cast] theorem coe_ofSet (Q : Set S) (hQ : IsQuasiIdealSet Q) :
    (ofSet Q hQ : Set S) = Q := rfl
@[simp, grind =] theorem mem_ofSet {Q : Set S} (hQ : IsQuasiIdealSet Q) {x : S} :
    x ∈ ofSet Q hQ ↔ x ∈ Q := Iff.rfl
theorem nonempty (Q : QuasiIdeal S) : (Q : Set S).Nonempty := Q.nonempty'
theorem quasi_mem (Q : QuasiIdeal S) {x : S}
    (hx : x ∈ ((Q : Set S) * Set.univ) ∩ (Set.univ * (Q : Set S))) : x ∈ Q := Q.quasi_mem' hx
theorem mul_univ_inter_univ_mul_subset (Q : QuasiIdeal S) :
    ((Q : Set S) * Set.univ) ∩ (Set.univ * (Q : Set S)) ⊆ (Q : Set S) := fun _ hx ↦ Q.quasi_mem hx
theorem isQuasiIdealSet (Q : QuasiIdeal S) : IsQuasiIdealSet (Q : Set S) :=
  isQuasiIdealSet_iff_nonempty_inter_subset.mpr ⟨Q.nonempty, Q.mul_univ_inter_univ_mul_subset⟩
/-- Underlying `NonemptySubsemigroup`. -/
def toNonemptySubsemigroup (Q : QuasiIdeal S) : NonemptySubsemigroup S :=
  NonemptySubsemigroup.ofSet Q Q.isQuasiIdealSet.1
@[simp] theorem coe_toNonemptySubsemigroup (Q : QuasiIdeal S) :
    (Q.toNonemptySubsemigroup : Set S) = Q := rfl
/-- Whole semigroup `Set.univ` as a `QuasiIdeal`. -/
def univOfNonempty (hne : (Set.univ : Set S).Nonempty) : QuasiIdeal S :=
  mkOfInter Set.univ hne (fun _ _ ↦ trivial)
@[simp, norm_cast] theorem coe_univOfNonempty (hne : (Set.univ : Set S).Nonempty) :
    (univOfNonempty hne : Set S) = Set.univ := rfl
instance instTop [Nonempty S] : Top (QuasiIdeal S) := ⟨univOfNonempty Set.univ_nonempty⟩
@[simp] theorem mem_top [Nonempty S] (x : S) : x ∈ (⊤ : QuasiIdeal S) := trivial
@[simp, norm_cast] theorem coe_top [Nonempty S] : ((⊤ : QuasiIdeal S) : Set S) = Set.univ := rfl
end QuasiIdeal

/-- A bundled non-empty interior ideal of a semigroup $S$. -/
@[ext] structure InteriorIdeal (S : Type*) [Semigroup S] where
  /-- Carrier set. -/ carrier : Set S
  /-- Non-emptiness witness. -/ nonempty' : carrier.Nonempty
  /-- Multiplicative closure. -/ mul_mem' : ∀ ⦃a b : S⦄, a ∈ carrier → b ∈ carrier → a * b ∈ carrier
  /-- Interior absorption. -/
  interior_mem' : ∀ (s₁ : S) ⦃x : S⦄ (s₂ : S), x ∈ carrier → s₁ * x * s₂ ∈ carrier

namespace InteriorIdeal
variable {S : Type*} [Semigroup S]
instance instSetLike : SetLike (InteriorIdeal S) S :=
  ⟨carrier, fun a b h ↦ by cases a; cases b; congr⟩
instance instPartialOrder : PartialOrder (InteriorIdeal S) := .ofSetLike (InteriorIdeal S)
instance instMulMemClass : MulMemClass (InteriorIdeal S) S :=
  ⟨fun {I _ _} ha hb ↦ I.mul_mem' ha hb⟩
instance instNonemptyCoe (I : InteriorIdeal S) : Nonempty I := I.nonempty'.to_subtype
/-- Builds an `InteriorIdeal` from a set satisfying `IsInteriorIdealSet`. -/
def ofSet (I : Set S) (hI : IsInteriorIdealSet I) : InteriorIdeal S :=
  ⟨I, hI.1.1, (isInteriorIdealSet_iff_forall.mp hI).2.1,
    fun s₁ {_} s₂ hx ↦ (isInteriorIdealSet_iff_forall.mp hI).2.2 s₁ hx s₂⟩
@[simp, norm_cast] theorem coe_ofSet (I : Set S) (hI : IsInteriorIdealSet I) :
    (ofSet I hI : Set S) = I := rfl
@[simp, grind =] theorem mem_ofSet {I : Set S} (hI : IsInteriorIdealSet I) {x : S} :
    x ∈ ofSet I hI ↔ x ∈ I := Iff.rfl
theorem nonempty (I : InteriorIdeal S) : (I : Set S).Nonempty := I.nonempty'
theorem interior_mem (I : InteriorIdeal S) (s₁ : S) {x : S} (s₂ : S) (hx : x ∈ I) :
    s₁ * x * s₂ ∈ I := I.interior_mem' s₁ s₂ hx
theorem univ_mul_mul_univ_subset (I : InteriorIdeal S) :
    Set.univ * (I : Set S) * Set.univ ⊆ (I : Set S) :=
  univ_mul_mul_univ_subset_iff.mpr fun s₁ _ hx s₂ ↦ I.interior_mem s₁ s₂ hx
theorem isInteriorIdealSet (I : InteriorIdeal S) : IsInteriorIdealSet (I : Set S) :=
  isInteriorIdealSet_iff_forall.mpr ⟨I.nonempty, fun _ _ ha hb ↦ mul_mem ha hb,
    fun s₁ _ hx s₂ ↦ I.interior_mem s₁ s₂ hx⟩
/-- Underlying `NonemptySubsemigroup`. -/
def toNonemptySubsemigroup (I : InteriorIdeal S) : NonemptySubsemigroup S :=
  NonemptySubsemigroup.ofSet I I.isInteriorIdealSet.1
@[simp] theorem coe_toNonemptySubsemigroup (I : InteriorIdeal S) :
    (I.toNonemptySubsemigroup : Set S) = I := rfl
/-- Whole semigroup `Set.univ` as an `InteriorIdeal`. -/
def univOfNonempty (hne : (Set.univ : Set S).Nonempty) : InteriorIdeal S :=
  ⟨Set.univ, hne, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩
@[simp, norm_cast] theorem coe_univOfNonempty (hne : (Set.univ : Set S).Nonempty) :
    (univOfNonempty hne : Set S) = Set.univ := rfl
instance instTop [Nonempty S] : Top (InteriorIdeal S) := ⟨univOfNonempty Set.univ_nonempty⟩
@[simp] theorem mem_top [Nonempty S] (x : S) : x ∈ (⊤ : InteriorIdeal S) := trivial
@[simp, norm_cast] theorem coe_top [Nonempty S] :
    ((⊤ : InteriorIdeal S) : Set S) = Set.univ := rfl

/-- Any two interior ideals $I_1, I_2$ of $S$ have non-empty intersection. -/
theorem inter_nonempty (I₁ I₂ : InteriorIdeal S) : ((I₁ : Set S) ∩ (I₂ : Set S)).Nonempty := by
  obtain ⟨a, ha⟩ := I₁.nonempty
  obtain ⟨b, hb⟩ := I₂.nonempty
  refine ⟨(b * b) * a * (b * a), SetLike.mem_coe.mpr (I₁.interior_mem (b * b) (b * a) ha), ?_⟩
  exact SetLike.mem_coe.mpr (by simpa only [mul_assoc] using I₂.interior_mem (b * b * a) a hb)

/-- Binary intersection of two interior ideals of $S$. -/
def inter (I₁ I₂ : InteriorIdeal S) : InteriorIdeal S where
  carrier := (I₁ : Set S) ∩ (I₂ : Set S)
  nonempty' := inter_nonempty I₁ I₂
  mul_mem' {_ _} ha hb := ⟨mul_mem ha.1 hb.1, mul_mem ha.2 hb.2⟩
  interior_mem' s₁ {_} s₂ hx := ⟨I₁.interior_mem s₁ s₂ hx.1, I₂.interior_mem s₁ s₂ hx.2⟩
@[simp, norm_cast] theorem coe_inter (I₁ I₂ : InteriorIdeal S) :
    (inter I₁ I₂ : Set S) = (I₁ : Set S) ∩ (I₂ : Set S) := rfl
@[simp, grind =] theorem mem_inter {I₁ I₂ : InteriorIdeal S} {x : S} :
    x ∈ inter I₁ I₂ ↔ x ∈ I₁ ∧ x ∈ I₂ := Iff.rfl

/-- The sandwich interior ideal $S A S$ generated by a non-empty subset $A \subseteq S$. -/
def sandwichSet {A : Set S} (hA : A.Nonempty) : InteriorIdeal S where
  carrier := Set.univ * A * Set.univ
  nonempty' := let ⟨a, ha⟩ := hA; ⟨a * a * a, mem_univ_mul_mul_univ_iff.mpr ⟨a, a, ha, a, rfl⟩⟩
  mul_mem' {_ _} hx hy := by
    obtain ⟨s₁, a₁, ha₁, s₂, rfl⟩ := mem_univ_mul_mul_univ_iff.mp hx
    obtain ⟨t₁, a₂, ha₂, t₂, rfl⟩ := mem_univ_mul_mul_univ_iff.mp hy
    exact mem_univ_mul_mul_univ_iff.mpr
      ⟨s₁, a₁, ha₁, s₂ * (t₁ * a₂ * t₂), by simp only [mul_assoc]⟩
  interior_mem' u {_} v hx := by
    obtain ⟨s₁, a, ha, s₂, rfl⟩ := mem_univ_mul_mul_univ_iff.mp hx
    exact mem_univ_mul_mul_univ_iff.mpr ⟨u * s₁, a, ha, s₂ * v, by simp only [mul_assoc]⟩
@[simp, norm_cast] theorem coe_sandwichSet {A : Set S} (hA : A.Nonempty) :
    (sandwichSet hA : Set S) = Set.univ * A * Set.univ := rfl
@[simp, grind =] theorem mem_sandwichSet {A : Set S} (hA : A.Nonempty) {x : S} :
    x ∈ sandwichSet hA ↔ ∃ s₁ : S, ∃ a ∈ A, ∃ s₂ : S, s₁ * a * s₂ = x :=
  mem_univ_mul_mul_univ_iff
end InteriorIdeal

section Conversions
variable {S : Type*} [Semigroup S]
/-- Intersection $R \cap L$ as a `QuasiIdeal`. -/
def RightIdeal.interLeft (R : RightIdeal S) (L : LeftIdeal S) : QuasiIdeal S :=
  QuasiIdeal.mkOfInter ((R : Set S) ∩ (L : Set S))
    (let ⟨r, hr⟩ := R.nonempty; let ⟨l, hl⟩ := L.nonempty
     ⟨r * l, R.mul_right_mem hr l, L.mul_left_mem r hl⟩)
    (fun _ ⟨hxR, hxL⟩ ↦ by
      obtain ⟨w, hw, s, rfl⟩ := mem_mul_univ_iff.mp hxR
      obtain ⟨t, u, hu, hEq⟩ := mem_univ_mul_iff.mp hxL
      exact ⟨R.mul_right_mem hw.1 s, hEq ▸ L.mul_left_mem t hu.2⟩)
@[simp, norm_cast] theorem RightIdeal.coe_interLeft (R : RightIdeal S) (L : LeftIdeal S) :
    (R.interLeft L : Set S) = (R : Set S) ∩ (L : Set S) := rfl
/-- Coercion from `TwoSidedIdealOf` to `QuasiIdeal`. -/
def TwoSidedIdealOf.toQuasiIdeal (I : TwoSidedIdealOf S) : QuasiIdeal S :=
  QuasiIdeal.ofSet I I.isIdeal.isLeftIdeal.isQuasiIdealSet
@[simp] theorem TwoSidedIdealOf.coe_toQuasiIdeal (I : TwoSidedIdealOf S) :
    (I.toQuasiIdeal : Set S) = I := rfl
/-- Coercion from `TwoSidedIdealOf` to `BiIdeal`. -/
def TwoSidedIdealOf.toBiIdeal (I : TwoSidedIdealOf S) : BiIdeal S :=
  BiIdeal.ofSet I I.isIdeal.isLeftIdeal.isQuasiIdealSet.isBiIdealSet
@[simp] theorem TwoSidedIdealOf.coe_toBiIdeal (I : TwoSidedIdealOf S) :
    (I.toBiIdeal : Set S) = I := rfl
end Conversions

/-! ### 4. Semigroup Classes and Principal Ideals -/

section SemigroupClasses

/-- A semigroup $S$ is *intra-regular* if $a \in S a^2 S$ for every $a \in S$. -/
def IsIntraRegular (S : Type*) [Semigroup S] : Prop :=
  ∀ a : S, ∃ x y : S, a = x * (a * a) * y
lemma isIntraRegular_def (S : Type*) [Semigroup S] :
    IsIntraRegular S = ∀ a : S, ∃ x y : S, a = x * (a * a) * y := rfl
@[simp, grind =] theorem isIntraRegular_iff {S : Type*} [Semigroup S] :
    IsIntraRegular S ↔ ∀ a : S, ∃ x y : S, a = x * (a * a) * y := Iff.rfl

/-- A semigroup $S$ is a *duo* semigroup if every one-sided ideal of $S$ is two-sided. -/
def IsDuo (S : Type*) [Semigroup S] : Prop :=
  (∀ L : LeftIdeal S, Semigroup.IsRightIdealSet (L : Set S)) ∧
    (∀ R : RightIdeal S, Semigroup.IsLeftIdealSet (R : Set S))
lemma isDuo_def (S : Type*) [Semigroup S] :
    IsDuo S = ((∀ L : LeftIdeal S, Semigroup.IsRightIdealSet (L : Set S)) ∧
      (∀ R : RightIdeal S, Semigroup.IsLeftIdealSet (R : Set S))) := rfl
@[simp, grind =] theorem isDuo_iff {S : Type*} [Semigroup S] :
    IsDuo S ↔ (∀ L : LeftIdeal S, Semigroup.IsRightIdealSet (L : Set S)) ∧
      (∀ R : RightIdeal S, Semigroup.IsLeftIdealSet (R : Set S)) := Iff.rfl

variable {S : Type*} [Semigroup S]

/-- Characterization of `Semigroup.IsRegular` via $a = a x a$. -/
theorem isRegular_iff_exists_mul_mul_eq :
    Semigroup.IsRegular S ↔ ∀ a : S, ∃ x : S, a = a * x * a :=
  ⟨fun h a ↦ let ⟨x, hx⟩ := h a; ⟨x, hx.eq.symm⟩, fun h a ↦ let ⟨x, hx⟩ := h a; ⟨x, hx.symm⟩⟩

/-- Pointwise set characterization of `Semigroup.IsRegular`: $a \in a S a$ for all $a \in S$. -/
theorem isRegular_iff_mem_mul_univ_mul :
    Semigroup.IsRegular S ↔ ∀ a : S, a ∈ ({a} : Set S) * Set.univ * ({a} : Set S) := by
  simp only [isRegular_iff_exists_mul_mul_eq, mem_singleton_mul_univ_mul_singleton_iff]
  exact forall_congr' fun _ ↦ exists_congr fun _ ↦ eq_comm

/-- Pointwise set characterization of `IsIntraRegular`: $a \in S \{a^2\} S$ for all $a \in S$. -/
theorem isIntraRegular_iff_mem_univ_mul_sq_mul_univ :
    IsIntraRegular S ↔ ∀ a : S, a ∈ Set.univ * ({a * a} : Set S) * Set.univ := by
  simp only [isIntraRegular_iff, mem_univ_mul_singleton_mul_univ_iff]
  exact forall_congr' fun _ ↦ exists₂_congr fun _ _ ↦ eq_comm

/-- Pointwise set characterization of `IsIntraRegular`: $a \in S \{a\} \{a\} S$. -/
theorem isIntraRegular_iff_mem_univ_mul_mul_mul_univ :
    IsIntraRegular S ↔ ∀ a : S, a ∈ Set.univ * ({a} * {a} : Set S) * Set.univ := by
  simpa only [Set.singleton_mul_singleton] using isIntraRegular_iff_mem_univ_mul_sq_mul_univ

/-- Characterization of `IsDuo` in terms of `IsLeftIdeal`, `IsRightIdeal`, and `IsIdeal`. -/
theorem isDuo_iff_isIdeal :
    IsDuo S ↔ (∀ L : Set S, IsLeftIdeal L → IsIdeal L) ∧
      (∀ R : Set S, IsRightIdeal R → IsIdeal R) := by
  refine ⟨fun ⟨hl, hr⟩ ↦ ⟨fun L hL ↦ ?_, fun R hR ↦ ?_⟩, fun ⟨hl, hr⟩ ↦ ⟨fun L ↦ ?_, fun R ↦ ?_⟩⟩
  · exact isIdeal_iff_nonempty_isTwoSidedIdeal.mpr
      ⟨hL.1, (isLeftIdeal_iff_nonempty_isLeftIdealSet.mp hL).2, hl (LeftIdeal.ofSet L hL)⟩
  · exact isIdeal_iff_nonempty_isTwoSidedIdeal.mpr
      ⟨hR.1, hr (RightIdeal.ofSet R hR), (isRightIdeal_iff_nonempty_isRightIdealSet.mp hR).2⟩
  · exact (isIdeal_iff_nonempty_isTwoSidedIdeal.mp (hl L L.isLeftIdeal)).2.2
  · exact (isIdeal_iff_nonempty_isTwoSidedIdeal.mp (hr R R.isRightIdeal)).2.1

/-- Characterization of `IsDuo` using `Semigroup.IsLeftIdealSet`, `Semigroup.IsRightIdealSet`,
and `Semigroup.IsTwoSidedIdeal`. -/
theorem isDuo_iff_semigroup_ideals :
    IsDuo S ↔ (∀ L : Set S, Semigroup.IsLeftIdealSet L → Semigroup.IsTwoSidedIdeal L) ∧
      (∀ R : Set S, Semigroup.IsRightIdealSet R → Semigroup.IsTwoSidedIdeal R) := by
  rw [isDuo_iff_isIdeal]
  refine ⟨fun ⟨hl, hr⟩ ↦ ⟨fun L hL ↦ ?_, fun R hR ↦ ?_⟩,
    fun ⟨hl, hr⟩ ↦ ⟨fun L hL ↦ ?_, fun R hR ↦ ?_⟩⟩
  · rcases L.eq_empty_or_nonempty with rfl | hne
    · exact Semigroup.isTwoSidedIdeal_empty
    · exact (isIdeal_iff_nonempty_isTwoSidedIdeal.mp
        (hl L (isLeftIdeal_iff_nonempty_isLeftIdealSet.mpr ⟨hne, hL⟩))).2
  · rcases R.eq_empty_or_nonempty with rfl | hne
    · exact Semigroup.isTwoSidedIdeal_empty
    · exact (isIdeal_iff_nonempty_isTwoSidedIdeal.mp
        (hr R (isRightIdeal_iff_nonempty_isRightIdealSet.mpr ⟨hne, hR⟩))).2
  · exact isIdeal_iff_nonempty_isTwoSidedIdeal.mpr
      ⟨hL.1, hl L (isLeftIdeal_iff_nonempty_isLeftIdealSet.mp hL).2⟩
  · exact isIdeal_iff_nonempty_isTwoSidedIdeal.mpr
      ⟨hR.1, hr R (isRightIdeal_iff_nonempty_isRightIdealSet.mp hR).2⟩
end SemigroupClasses

section PrincipalIdeals
variable {S : Type*} [Semigroup S]

/-- The principal left ideal $L(a) = S a \cup \{a\}$ generated by $a \in S$. -/
def principalLeftIdeal (a : S) : LeftIdeal S where
  carrier := Set.univ * ({a} : Set S) ∪ {a}
  nonempty' := ⟨a, Or.inr rfl⟩
  mul_left_mem' s {_} hx := Or.inl <| by
    rcases hx with hx | rfl
    · obtain ⟨t, rfl⟩ := mem_univ_mul_singleton_iff.mp hx
      exact mem_univ_mul_singleton_iff.mpr ⟨s * t, mul_assoc s t a⟩
    · exact mem_univ_mul_singleton_iff.mpr ⟨s, rfl⟩
@[simp, norm_cast] theorem coe_principalLeftIdeal (a : S) :
    (principalLeftIdeal a : Set S) = Set.univ * ({a} : Set S) ∪ {a} := rfl
theorem mem_principalLeftIdeal {a x : S} :
    x ∈ principalLeftIdeal a ↔ x = a ∨ ∃ s : S, s * a = x := by
  change x ∈ Set.univ * ({a} : Set S) ∪ {a} ↔ _
  rw [Set.mem_union, Set.mem_singleton_iff, mem_univ_mul_singleton_iff, or_comm]
theorem self_mem_principalLeftIdeal (a : S) : a ∈ principalLeftIdeal a :=
  mem_principalLeftIdeal.mpr (Or.inl rfl)
theorem coe_principalLeftIdeal_eq_leftPrincipalIdeal (a : S) :
    (principalLeftIdeal a : Set S) = Semigroup.leftPrincipalIdeal a := by
  ext x; rw [SetLike.mem_coe, mem_principalLeftIdeal, Semigroup.mem_leftPrincipalIdeal_iff,
    Semigroup.greenLLE_iff]
  refine ⟨?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · rintro (rfl | ⟨s, rfl⟩); exacts [⟨1, one_mul _⟩, ⟨s, (WithOne.coe_mul s a).symm⟩]
  · cases u with
    | one => rw [one_mul, WithOne.coe_inj] at hu; exact Or.inl hu.symm
    | coe s => rw [← WithOne.coe_mul, WithOne.coe_inj] at hu; exact Or.inr ⟨s, hu⟩
theorem principalLeftIdeal_le_iff {a : S} {L : LeftIdeal S} :
    principalLeftIdeal a ≤ L ↔ a ∈ L := by
  refine ⟨fun h ↦ h (self_mem_principalLeftIdeal a), fun ha x hx ↦ ?_⟩
  rcases mem_principalLeftIdeal.mp hx with rfl | ⟨s, rfl⟩; exacts [ha, L.mul_left_mem s ha]

/-- The principal right ideal $R(a) = a S \cup \{a\}$ generated by $a \in S$. -/
def principalRightIdeal (a : S) : RightIdeal S where
  carrier := ({a} : Set S) * Set.univ ∪ {a}
  nonempty' := ⟨a, Or.inr rfl⟩
  mul_right_mem' {_} s hx := Or.inl <| by
    rcases hx with hx | rfl
    · obtain ⟨t, rfl⟩ := mem_mul_singleton_univ_iff.mp hx
      exact mem_mul_singleton_univ_iff.mpr ⟨t * s, (mul_assoc a t s).symm⟩
    · exact mem_mul_singleton_univ_iff.mpr ⟨s, rfl⟩
@[simp, norm_cast] theorem coe_principalRightIdeal (a : S) :
    (principalRightIdeal a : Set S) = ({a} : Set S) * Set.univ ∪ {a} := rfl
theorem mem_principalRightIdeal {a x : S} :
    x ∈ principalRightIdeal a ↔ x = a ∨ ∃ s : S, a * s = x := by
  change x ∈ ({a} : Set S) * Set.univ ∪ {a} ↔ _
  rw [Set.mem_union, Set.mem_singleton_iff, mem_mul_singleton_univ_iff, or_comm]
theorem self_mem_principalRightIdeal (a : S) : a ∈ principalRightIdeal a :=
  mem_principalRightIdeal.mpr (Or.inl rfl)
theorem coe_principalRightIdeal_eq_rightPrincipalIdeal (a : S) :
    (principalRightIdeal a : Set S) = Semigroup.rightPrincipalIdeal a := by
  ext x; rw [SetLike.mem_coe, mem_principalRightIdeal, Semigroup.mem_rightPrincipalIdeal_iff,
    Semigroup.greenRLE_iff]
  refine ⟨?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · rintro (rfl | ⟨s, rfl⟩); exacts [⟨1, mul_one _⟩, ⟨s, (WithOne.coe_mul a s).symm⟩]
  · cases u with
    | one => rw [mul_one, WithOne.coe_inj] at hu; exact Or.inl hu.symm
    | coe s => rw [← WithOne.coe_mul, WithOne.coe_inj] at hu; exact Or.inr ⟨s, hu⟩
theorem principalRightIdeal_le_iff {a : S} {R : RightIdeal S} :
    principalRightIdeal a ≤ R ↔ a ∈ R := by
  refine ⟨fun h ↦ h (self_mem_principalRightIdeal a), fun ha x hx ↦ ?_⟩
  rcases mem_principalRightIdeal.mp hx with rfl | ⟨s, rfl⟩; exacts [ha, R.mul_right_mem ha s]

/-- The principal two-sided ideal $I(a) = \{a\} \cup S a \cup a S \cup S a S$. -/
def principalTwoSidedIdeal (a : S) : TwoSidedIdealOf S where
  carrier := ({a} : Set S) ∪ Set.univ * {a} ∪ {a} * Set.univ ∪ Set.univ * {a} * Set.univ
  nonempty' := ⟨a, Or.inl (Or.inl (Or.inl rfl))⟩
  mul_left_mem' s {_} hx := by
    rcases hx with ((hxa | hx) | hx) | hx
    · rw [Set.mem_singleton_iff.mp hxa]
      exact Or.inl (Or.inl (Or.inr (mem_univ_mul_singleton_iff.mpr ⟨s, rfl⟩)))
    · obtain ⟨t, rfl⟩ := mem_univ_mul_singleton_iff.mp hx
      exact Or.inl (Or.inl (Or.inr (mem_univ_mul_singleton_iff.mpr ⟨s * t, mul_assoc s t a⟩)))
    · obtain ⟨t, rfl⟩ := mem_mul_singleton_univ_iff.mp hx
      exact Or.inr (mem_univ_mul_singleton_mul_univ_iff.mpr ⟨s, t, mul_assoc s a t⟩)
    · obtain ⟨u, v, rfl⟩ := mem_univ_mul_singleton_mul_univ_iff.mp hx
      exact Or.inr (mem_univ_mul_singleton_mul_univ_iff.mpr ⟨s * u, v, by simp only [mul_assoc]⟩)
  mul_right_mem' {_} s hx := by
    rcases hx with ((hxa | hx) | hx) | hx
    · rw [Set.mem_singleton_iff.mp hxa]
      exact Or.inl (Or.inr (mem_mul_singleton_univ_iff.mpr ⟨s, rfl⟩))
    · obtain ⟨t, rfl⟩ := mem_univ_mul_singleton_iff.mp hx
      exact Or.inr (mem_univ_mul_singleton_mul_univ_iff.mpr ⟨t, s, rfl⟩)
    · obtain ⟨t, rfl⟩ := mem_mul_singleton_univ_iff.mp hx
      exact Or.inl (Or.inr (mem_mul_singleton_univ_iff.mpr ⟨t * s, (mul_assoc a t s).symm⟩))
    · obtain ⟨u, v, rfl⟩ := mem_univ_mul_singleton_mul_univ_iff.mp hx
      exact Or.inr (mem_univ_mul_singleton_mul_univ_iff.mpr ⟨u, v * s, by simp only [mul_assoc]⟩)
@[simp, norm_cast] theorem coe_principalTwoSidedIdeal (a : S) :
    (principalTwoSidedIdeal a : Set S) =
      ({a} : Set S) ∪ Set.univ * {a} ∪ {a} * Set.univ ∪ Set.univ * {a} * Set.univ := rfl
theorem mem_principalTwoSidedIdeal {a x : S} :
    x ∈ principalTwoSidedIdeal a ↔
      x = a ∨ (∃ s : S, s * a = x) ∨ (∃ s : S, a * s = x) ∨ ∃ s₁ s₂ : S, s₁ * a * s₂ = x := by
  change x ∈ ({a} : Set S) ∪ Set.univ * {a} ∪ {a} * Set.univ ∪ Set.univ * {a} * Set.univ ↔ _
  simp only [Set.mem_union, Set.mem_singleton_iff, mem_univ_mul_singleton_iff,
    mem_mul_singleton_univ_iff, mem_univ_mul_singleton_mul_univ_iff, or_assoc]
theorem self_mem_principalTwoSidedIdeal (a : S) : a ∈ principalTwoSidedIdeal a :=
  mem_principalTwoSidedIdeal.mpr (Or.inl rfl)
theorem coe_principalTwoSidedIdeal_eq_twoSidedPrincipalIdeal (a : S) :
    (principalTwoSidedIdeal a : Set S) = Semigroup.twoSidedPrincipalIdeal a := by
  ext x; rw [SetLike.mem_coe, mem_principalTwoSidedIdeal,
    Semigroup.mem_twoSidedPrincipalIdeal_iff, Semigroup.greenJLE_iff]
  refine ⟨?_, fun ⟨u, v, huv⟩ ↦ ?_⟩
  · rintro (rfl | ⟨s, rfl⟩ | ⟨s, rfl⟩ | ⟨s₁, s₂, rfl⟩)
    · exact ⟨1, 1, by rw [one_mul, mul_one]⟩
    · exact ⟨s, 1, by rw [mul_one, ← WithOne.coe_mul]⟩
    · exact ⟨1, s, by rw [one_mul, ← WithOne.coe_mul]⟩
    · exact ⟨s₁, s₂, by rw [← WithOne.coe_mul, ← WithOne.coe_mul]⟩
  · cases u <;> cases v <;> simp only [one_mul, mul_one, ← WithOne.coe_mul, WithOne.coe_inj] at huv
    exacts [Or.inl huv.symm, Or.inr (Or.inr (Or.inl ⟨_, huv⟩)), Or.inr (Or.inl ⟨_, huv⟩),
      Or.inr (Or.inr (Or.inr ⟨_, _, huv⟩))]
theorem principalTwoSidedIdeal_le_iff {a : S} {I : TwoSidedIdealOf S} :
    principalTwoSidedIdeal a ≤ I ↔ a ∈ I := by
  refine ⟨fun h ↦ h (self_mem_principalTwoSidedIdeal a), fun ha x hx ↦ ?_⟩
  rcases mem_principalTwoSidedIdeal.mp hx with rfl | ⟨s, rfl⟩ | ⟨s, rfl⟩ | ⟨s₁, s₂, rfl⟩
  exacts [ha, I.mul_left_mem s ha, I.mul_right_mem ha s, I.mul_right_mem (I.mul_left_mem s₁ ha) s₂]

/-- The sandwich interior ideal $S a S$ associated with $a \in S$. -/
def sandwichInteriorIdeal (a : S) : InteriorIdeal S :=
  InteriorIdeal.sandwichSet (Set.singleton_nonempty a)
@[simp, norm_cast] theorem coe_sandwichInteriorIdeal (a : S) :
    (sandwichInteriorIdeal a : Set S) = Set.univ * ({a} : Set S) * Set.univ := rfl
theorem mem_sandwichInteriorIdeal {a x : S} :
    x ∈ sandwichInteriorIdeal a ↔ ∃ s₁ s₂ : S, s₁ * a * s₂ = x :=
  mem_univ_mul_singleton_mul_univ_iff
theorem sandwichInteriorIdeal_le_of_mem {a : S} {I : InteriorIdeal S} (ha : a ∈ I) :
    sandwichInteriorIdeal a ≤ I := fun _ hx ↦ by
  obtain ⟨s₁, s₂, rfl⟩ := mem_sandwichInteriorIdeal.mp hx; exact I.interior_mem s₁ s₂ ha

/-- The principal interior ideal $\mathrm{IN}(a) = \{a\} \cup \{a^2\} \cup S a S$. -/
def principalInteriorIdeal (a : S) : InteriorIdeal S where
  carrier := ({a} : Set S) ∪ {a * a} ∪ Set.univ * {a} * Set.univ
  nonempty' := ⟨a, Or.inl (Or.inl rfl)⟩
  mul_mem' {x y} hx hy := by
    rcases hx with (hxa | hxa) | hx
    · rw [Set.mem_singleton_iff.mp hxa]
      rcases hy with (hya | hya) | hy
      · exact Or.inl (Or.inr (by rw [Set.mem_singleton_iff.mp hya]; rfl))
      · rw [Set.mem_singleton_iff.mp hya]
        exact Or.inr (mem_univ_mul_singleton_mul_univ_iff.mpr ⟨a, a, mul_assoc a a a⟩)
      · obtain ⟨t₁, t₂, rfl⟩ := mem_univ_mul_singleton_mul_univ_iff.mp hy
        exact Or.inr (mem_univ_mul_singleton_mul_univ_iff.mpr
          ⟨a * t₁, t₂, by simp only [mul_assoc]⟩)
    · rw [Set.mem_singleton_iff.mp hxa]
      rcases hy with (hya | hya) | hy
      · rw [Set.mem_singleton_iff.mp hya]
        exact Or.inr (mem_univ_mul_singleton_mul_univ_iff.mpr ⟨a, a, rfl⟩)
      · rw [Set.mem_singleton_iff.mp hya]
        exact Or.inr (mem_univ_mul_singleton_mul_univ_iff.mpr
          ⟨a, a * a, by simp only [mul_assoc]⟩)
      · obtain ⟨t₁, t₂, rfl⟩ := mem_univ_mul_singleton_mul_univ_iff.mp hy
        exact Or.inr (mem_univ_mul_singleton_mul_univ_iff.mpr
          ⟨a * a * t₁, t₂, by simp only [mul_assoc]⟩)
    · obtain ⟨s₁, s₂, rfl⟩ := mem_univ_mul_singleton_mul_univ_iff.mp hx
      exact Or.inr (mem_univ_mul_singleton_mul_univ_iff.mpr
        ⟨s₁, s₂ * y, (mul_assoc (s₁ * a) s₂ y).symm⟩)
  interior_mem' s₁ {x} s₂ hx := Or.inr <| by
    rcases hx with (hxa | hxa) | hx
    · rw [Set.mem_singleton_iff.mp hxa]
      exact mem_univ_mul_singleton_mul_univ_iff.mpr ⟨s₁, s₂, rfl⟩
    · rw [Set.mem_singleton_iff.mp hxa]
      exact mem_univ_mul_singleton_mul_univ_iff.mpr ⟨s₁ * a, s₂, by simp only [mul_assoc]⟩
    · obtain ⟨u, v, rfl⟩ := mem_univ_mul_singleton_mul_univ_iff.mp hx
      exact mem_univ_mul_singleton_mul_univ_iff.mpr ⟨s₁ * u, v * s₂, by simp only [mul_assoc]⟩
@[simp, norm_cast] theorem coe_principalInteriorIdeal (a : S) :
    (principalInteriorIdeal a : Set S) = ({a} : Set S) ∪ {a * a} ∪ Set.univ * {a} * Set.univ := rfl
theorem mem_principalInteriorIdeal {a x : S} :
    x ∈ principalInteriorIdeal a ↔ x = a ∨ x = a * a ∨ ∃ s₁ s₂ : S, s₁ * a * s₂ = x := by
  change x ∈ ({a} : Set S) ∪ {a * a} ∪ Set.univ * {a} * Set.univ ↔ _
  simp only [Set.mem_union, Set.mem_singleton_iff, mem_univ_mul_singleton_mul_univ_iff, or_assoc]
theorem self_mem_principalInteriorIdeal (a : S) : a ∈ principalInteriorIdeal a :=
  mem_principalInteriorIdeal.mpr (Or.inl rfl)
theorem mul_self_mem_principalInteriorIdeal (a : S) : a * a ∈ principalInteriorIdeal a :=
  mem_principalInteriorIdeal.mpr (Or.inr (Or.inl rfl))
theorem sandwichInteriorIdeal_le_principalInteriorIdeal (a : S) :
    sandwichInteriorIdeal a ≤ principalInteriorIdeal a := fun _ hx ↦
  mem_principalInteriorIdeal.mpr (Or.inr (Or.inr (mem_sandwichInteriorIdeal.mp hx)))
theorem principalInteriorIdeal_le_iff {a : S} {I : InteriorIdeal S} :
    principalInteriorIdeal a ≤ I ↔ a ∈ I := by
  refine ⟨fun h ↦ h (self_mem_principalInteriorIdeal a), fun ha x hx ↦ ?_⟩
  rcases mem_principalInteriorIdeal.mp hx with rfl | rfl | ⟨s₁, s₂, rfl⟩
  exacts [ha, mul_mem ha ha, I.interior_mem s₁ s₂ ha]
theorem principalInteriorIdeal_le_principalTwoSidedIdeal (a : S) :
    (principalInteriorIdeal a : Set S) ⊆ principalTwoSidedIdeal a := fun _ hx ↦ by
  rcases mem_principalInteriorIdeal.mp hx with hxa | hxa2 | ⟨s₁, s₂, hxs⟩
  · rw [hxa]; exact self_mem_principalTwoSidedIdeal a
  · rw [hxa2]; exact mul_mem (self_mem_principalTwoSidedIdeal a) (self_mem_principalTwoSidedIdeal a)
  · rw [← hxs]; exact mem_principalTwoSidedIdeal.mpr (Or.inr (Or.inr (Or.inr ⟨s₁, s₂, rfl⟩)))
end PrincipalIdeals

/-! ### 5. Two-Sided Ideals as Interior Ideals and Four-Element Witness -/

section Lemma1AndExample2

/-- Every two-sided ideal of a semigroup is an interior ideal. -/
def TwoSidedIdealOf.toInteriorIdeal {S : Type*} [Semigroup S] (I : TwoSidedIdealOf S) :
    InteriorIdeal S :=
  InteriorIdeal.ofSet I I.isIdeal.isInteriorIdealSet

@[simp] theorem TwoSidedIdealOf.coe_toInteriorIdeal {S : Type*} [Semigroup S]
    (I : TwoSidedIdealOf S) : (I.toInteriorIdeal : Set S) = I := rfl

@[simp, grind =] theorem TwoSidedIdealOf.mem_toInteriorIdeal {S : Type*} [Semigroup S]
    (I : TwoSidedIdealOf S) {x : S} : x ∈ I.toInteriorIdeal ↔ x ∈ I := Iff.rfl

/-- Four-element carrier $\{a, b, c, d\}$ for the counterexample illustrating that interior ideals
need not be one-sided or two-sided ideals. -/
inductive Ex12Elem : Type | a | b | c | d deriving DecidableEq

/-- Exact binary operation printed in the source table for the four-element counterexample. -/
def ex12PaperMul : Ex12Elem → Ex12Elem → Ex12Elem
  | .a, .a => .a | .a, .b => .c | .a, .c => .b | .b, .a => .c | .c, .a => .b | _, _ => .d

/-- The printed four-element multiplication table `ex12PaperMul` is not associative:
$(a \cdot a) \cdot b = c \ne b = a \cdot (a \cdot b)$. -/
theorem ex12PaperMul_not_assoc :
    ex12PaperMul (ex12PaperMul .a .a) .b ≠ ex12PaperMul .a (ex12PaperMul .a .b) := by
  decide

/-- Repaired four-element semigroup $\{a, b, c, d\}$ on which $\{b, d\}$ and $\{c, d\}$ are
interior ideals that are neither left nor right ideals. -/
inductive Ex12Semigroup : Type | a | b | c | d deriving DecidableEq

namespace Ex12Semigroup
instance instNonempty : Nonempty Ex12Semigroup := ⟨.a⟩

/-- Associative multiplication ($b \cdot c = a$, $c \cdot b = a$, all other products $d$). -/
def mul : Ex12Semigroup → Ex12Semigroup → Ex12Semigroup
  | .b, .c => .a | .c, .b => .a | _, _ => .d

instance instSemigroup : Semigroup Ex12Semigroup where
  mul := mul
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl

/-- The interior ideal $\{b, d\}$ of `Ex12Semigroup`. -/
def interiorBD : InteriorIdeal Ex12Semigroup where
  carrier := {.b, .d}
  nonempty' := ⟨.b, Or.inl rfl⟩
  mul_mem' {x y} hx hy := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> exact Or.inr rfl
  interior_mem' s₁ {x} s₂ hx := by
    cases s₁ <;> rcases hx with rfl | rfl <;> cases s₂ <;> exact Or.inr rfl

/-- The interior ideal $\{c, d\}$ of `Ex12Semigroup`. -/
def interiorCD : InteriorIdeal Ex12Semigroup where
  carrier := {.c, .d}
  nonempty' := ⟨.c, Or.inl rfl⟩
  mul_mem' {x y} hx hy := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> exact Or.inr rfl
  interior_mem' s₁ {x} s₂ hx := by
    cases s₁ <;> rcases hx with rfl | rfl <;> cases s₂ <;> exact Or.inr rfl

/-- $\{b, d\}$ is not a left ideal of `Ex12Semigroup`. -/
theorem interiorBD_not_isLeftIdeal : ¬ IsLeftIdeal (interiorBD : Set Ex12Semigroup) := by
  intro h
  have ha : (.c * .b : Ex12Semigroup) ∈ interiorBD :=
    (isLeftIdeal_iff_nonempty_isLeftIdealSet.mp h).2 .c .b (Or.inl rfl)
  rcases ha with h' | h' <;> exact Ex12Semigroup.noConfusion h'

/-- $\{b, d\}$ is not a right ideal of `Ex12Semigroup`. -/
theorem interiorBD_not_isRightIdeal : ¬ IsRightIdeal (interiorBD : Set Ex12Semigroup) := by
  intro h
  have ha : (.b * .c : Ex12Semigroup) ∈ interiorBD :=
    (isRightIdeal_iff_nonempty_isRightIdealSet.mp h).2 .b .c (Or.inl rfl)
  rcases ha with h' | h' <;> exact Ex12Semigroup.noConfusion h'

/-- $\{c, d\}$ is not a left ideal of `Ex12Semigroup`. -/
theorem interiorCD_not_isLeftIdeal : ¬ IsLeftIdeal (interiorCD : Set Ex12Semigroup) := by
  intro h
  have ha : (.b * .c : Ex12Semigroup) ∈ interiorCD :=
    (isLeftIdeal_iff_nonempty_isLeftIdealSet.mp h).2 .b .c (Or.inl rfl)
  rcases ha with h' | h' <;> exact Ex12Semigroup.noConfusion h'

/-- $\{c, d\}$ is not a right ideal of `Ex12Semigroup`. -/
theorem interiorCD_not_isRightIdeal : ¬ IsRightIdeal (interiorCD : Set Ex12Semigroup) := by
  intro h
  have ha : (.c * .b : Ex12Semigroup) ∈ interiorCD :=
    (isRightIdeal_iff_nonempty_isRightIdealSet.mp h).2 .c .b (Or.inl rfl)
  rcases ha with h' | h' <;> exact Ex12Semigroup.noConfusion h'

end Ex12Semigroup
end Lemma1AndExample2

/-! ### 6. Spectral Predicates on Interior Ideals and Three-Element Witness -/

namespace InteriorIdeal

section SpectralDefs
variable {S : Type*} [Semigroup S]

/-- An interior ideal $I$ is *semiprime* if $A^2 \subseteq I \implies A \le I$. -/
def IsSemiprime (I : InteriorIdeal S) : Prop :=
  ∀ A : InteriorIdeal S, (A : Set S) * (A : Set S) ⊆ I → A ≤ I
lemma isSemiprime_def (I : InteriorIdeal S) :
    IsSemiprime I = ∀ A : InteriorIdeal S, (A : Set S) * (A : Set S) ⊆ I → A ≤ I := rfl
@[simp, grind =] theorem isSemiprime_iff {I : InteriorIdeal S} :
    IsSemiprime I ↔ ∀ A : InteriorIdeal S, (A : Set S) * (A : Set S) ⊆ I → A ≤ I := Iff.rfl

/-- An interior ideal $I$ is *completely semiprime* if $a^2 \in I \implies a \in I$. -/
def IsCompletelySemiprime (I : InteriorIdeal S) : Prop := ∀ a : S, a * a ∈ I → a ∈ I
lemma isCompletelySemiprime_def (I : InteriorIdeal S) :
    IsCompletelySemiprime I = ∀ a : S, a * a ∈ I → a ∈ I := rfl
@[simp, grind =] theorem isCompletelySemiprime_iff {I : InteriorIdeal S} :
    IsCompletelySemiprime I ↔ ∀ a : S, a * a ∈ I → a ∈ I := Iff.rfl

/-- An interior ideal $I$ is *prime* if $I_1 I_2 \subseteq I \implies I_1 \le I \lor I_2 \le I$. -/
def IsPrime (I : InteriorIdeal S) : Prop :=
  ∀ I₁ I₂ : InteriorIdeal S, (I₁ : Set S) * (I₂ : Set S) ⊆ I → I₁ ≤ I ∨ I₂ ≤ I
lemma isPrime_def (I : InteriorIdeal S) :
    IsPrime I = ∀ I₁ I₂ : InteriorIdeal S, (I₁ : Set S) * (I₂ : Set S) ⊆ I → I₁ ≤ I ∨ I₂ ≤ I :=
  rfl
@[simp, grind =] theorem isPrime_iff {I : InteriorIdeal S} :
    IsPrime I ↔ ∀ I₁ I₂ : InteriorIdeal S, (I₁ : Set S) * (I₂ : Set S) ⊆ I → I₁ ≤ I ∨ I₂ ≤ I :=
  Iff.rfl

/-- An interior ideal $I$ is *strongly prime* if $(I_1 I_2) \cap (I_2 I_1) \subseteq I \implies
I_1 \le I \lor I_2 \le I$. -/
def IsStronglyPrime (I : InteriorIdeal S) : Prop :=
  ∀ I₁ I₂ : InteriorIdeal S,
    ((I₁ : Set S) * (I₂ : Set S)) ∩ ((I₂ : Set S) * (I₁ : Set S)) ⊆ I → I₁ ≤ I ∨ I₂ ≤ I
lemma isStronglyPrime_def (I : InteriorIdeal S) :
    IsStronglyPrime I = ∀ I₁ I₂ : InteriorIdeal S,
      ((I₁ : Set S) * (I₂ : Set S)) ∩ ((I₂ : Set S) * (I₁ : Set S)) ⊆ I → I₁ ≤ I ∨ I₂ ≤ I :=
  rfl
@[simp, grind =] theorem isStronglyPrime_iff {I : InteriorIdeal S} :
    IsStronglyPrime I ↔ ∀ I₁ I₂ : InteriorIdeal S,
      ((I₁ : Set S) * (I₂ : Set S)) ∩ ((I₂ : Set S) * (I₁ : Set S)) ⊆ I → I₁ ≤ I ∨ I₂ ≤ I :=
  Iff.rfl

/-- An interior ideal $I$ is *irreducible* if $I_1 \cap I_2 = I \implies I_1 = I \lor I_2 = I$. -/
def IsIrreducible (I : InteriorIdeal S) : Prop :=
  ∀ I₁ I₂ : InteriorIdeal S, (I₁ : Set S) ∩ (I₂ : Set S) = I → I₁ = I ∨ I₂ = I
lemma isIrreducible_def (I : InteriorIdeal S) :
    IsIrreducible I =
      ∀ I₁ I₂ : InteriorIdeal S, (I₁ : Set S) ∩ (I₂ : Set S) = I → I₁ = I ∨ I₂ = I := rfl
@[simp, grind =] theorem isIrreducible_iff {I : InteriorIdeal S} :
    IsIrreducible I ↔
      ∀ I₁ I₂ : InteriorIdeal S, (I₁ : Set S) ∩ (I₂ : Set S) = I → I₁ = I ∨ I₂ = I := Iff.rfl

/-- An interior ideal $I$ is *strongly irreducible* if $I_1 \cap I_2 \subseteq I \implies
I_1 \le I \lor I_2 \le I$. -/
def IsStronglyIrreducible (I : InteriorIdeal S) : Prop :=
  ∀ I₁ I₂ : InteriorIdeal S, (I₁ : Set S) ∩ (I₂ : Set S) ⊆ I → I₁ ≤ I ∨ I₂ ≤ I
lemma isStronglyIrreducible_def (I : InteriorIdeal S) :
    IsStronglyIrreducible I =
      ∀ I₁ I₂ : InteriorIdeal S, (I₁ : Set S) ∩ (I₂ : Set S) ⊆ I → I₁ ≤ I ∨ I₂ ≤ I := rfl
@[simp, grind =] theorem isStronglyIrreducible_iff {I : InteriorIdeal S} :
    IsStronglyIrreducible I ↔
      ∀ I₁ I₂ : InteriorIdeal S, (I₁ : Set S) ∩ (I₂ : Set S) ⊆ I → I₁ ≤ I ∨ I₂ ≤ I := Iff.rfl
end SpectralDefs

section SpectralHierarchy
variable {S : Type*} [Semigroup S]

/-- Every strongly prime interior ideal is prime. -/
theorem IsStronglyPrime.isPrime {I : InteriorIdeal S} (hI : I.IsStronglyPrime) : I.IsPrime :=
  fun I₁ I₂ hsub ↦ hI I₁ I₂ (Set.inter_subset_left.trans hsub)
/-- Every prime interior ideal is semiprime. -/
theorem IsPrime.isSemiprime {I : InteriorIdeal S} (hI : I.IsPrime) : I.IsSemiprime :=
  fun A hA ↦ (hI A A hA).elim id id
/-- Every completely semiprime interior ideal is semiprime. -/
theorem IsCompletelySemiprime.isSemiprime {I : InteriorIdeal S} (hI : I.IsCompletelySemiprime) :
    I.IsSemiprime := fun _ hA a ha ↦ hI a (hA (Set.mul_mem_mul ha ha))
/-- Every strongly irreducible interior ideal is irreducible. -/
theorem IsStronglyIrreducible.isIrreducible {I : InteriorIdeal S} (hI : I.IsStronglyIrreducible) :
    I.IsIrreducible := fun I₁ I₂ hEq ↦ by
  rcases hI I₁ I₂ hEq.subset with h₁ | h₂
  · exact Or.inl (le_antisymm h₁ (hEq.symm.subset.trans Set.inter_subset_left))
  · exact Or.inr (le_antisymm h₂ (hEq.symm.subset.trans Set.inter_subset_right))

private lemma sandwichSet_mul_sandwichSet_subset_inter (A B : InteriorIdeal S) :
    (sandwichSet A.nonempty : Set S) * (sandwichSet B.nonempty : Set S) ⊆
      (A : Set S) ∩ (B : Set S) := fun _ hz ↦ by
  obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hz
  obtain ⟨s₁, a, ha, s₂, rfl⟩ := (mem_sandwichSet A.nonempty).mp hx
  obtain ⟨t₁, b, hb, t₂, rfl⟩ := (mem_sandwichSet B.nonempty).mp hy
  exact ⟨SetLike.mem_coe.mpr
      (by simpa only [mul_assoc] using A.interior_mem s₁ (s₂ * t₁ * b * t₂) ha),
    SetLike.mem_coe.mpr
      (by simpa only [mul_assoc] using B.interior_mem (s₁ * a * s₂ * t₁) t₂ hb)⟩

private lemma le_of_sandwichSet_le_of_isSemiprime {I A : InteriorIdeal S}
    (hI : I.IsSemiprime) (hSA : sandwichSet A.nonempty ≤ I) : A ≤ I := by
  let C : Set S := (A : Set S) * (A : Set S) ∪ Set.univ * (A : Set S) * Set.univ
  have hmul : C * C ⊆ sandwichSet A.nonempty := fun _ hz ↦ by
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hz
    rcases hx with hx | hx
    · obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := Set.mem_mul.mp hx
      rcases hy with hy | hy
      · obtain ⟨a₃, ha₃, a₄, ha₄, rfl⟩ := Set.mem_mul.mp hy
        exact (mem_sandwichSet A.nonempty).mpr ⟨a₁ * a₂, a₃, ha₃, a₄, by simp only [mul_assoc]⟩
      · obtain ⟨t₁, a₃, ha₃, t₂, rfl⟩ := mem_univ_mul_mul_univ_iff.mp hy
        exact (mem_sandwichSet A.nonempty).mpr
          ⟨a₁ * a₂ * t₁, a₃, ha₃, t₂, by simp only [mul_assoc]⟩
    · obtain ⟨s₁, a₁, ha₁, s₂, rfl⟩ := mem_univ_mul_mul_univ_iff.mp hx
      exact (mem_sandwichSet A.nonempty).mpr ⟨s₁, a₁, ha₁, s₂ * y, (mul_assoc ..).symm⟩
  let X : InteriorIdeal S :=
    { carrier := C
      nonempty' := let ⟨a, ha⟩ := A.nonempty; ⟨a * a, Or.inl (Set.mul_mem_mul ha ha)⟩
      mul_mem' := fun {_ _} hx hy ↦ Or.inr (hmul (Set.mul_mem_mul hx hy))
      interior_mem' := fun u {x} v hx ↦ Or.inr <| by
        rcases hx with hx | hx
        · obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := Set.mem_mul.mp hx
          exact mem_univ_mul_mul_univ_iff.mpr ⟨u, a₁, ha₁, a₂ * v, by simp only [mul_assoc]⟩
        · obtain ⟨s₁, a, ha, s₂, rfl⟩ := mem_univ_mul_mul_univ_iff.mp hx
          exact mem_univ_mul_mul_univ_iff.mpr ⟨u * s₁, a, ha, s₂ * v, by simp only [mul_assoc]⟩ }
  exact hI A fun _ hz ↦ (hI X (hmul.trans hSA)) (Or.inl hz)

/-- In every semigroup $S$, every prime interior ideal is strongly prime. -/
theorem IsPrime.isStronglyPrime {I : InteriorIdeal S} (hI : I.IsPrime) : I.IsStronglyPrime := by
  intro I₁ I₂ hsub
  have hC : (inter I₁ I₂ : Set S) * (inter I₁ I₂ : Set S) ⊆ I :=
    (Set.subset_inter (Set.mul_subset_mul Set.inter_subset_left Set.inter_subset_right)
      (Set.mul_subset_mul Set.inter_subset_right Set.inter_subset_left)).trans hsub
  have hSS : (sandwichSet I₁.nonempty : Set S) * (sandwichSet I₂.nonempty : Set S) ⊆ I :=
    (sandwichSet_mul_sandwichSet_subset_inter I₁ I₂).trans (hI.isSemiprime (inter I₁ I₂) hC)
  rcases hI (sandwichSet I₁.nonempty) (sandwichSet I₂.nonempty) hSS with h₁ | h₂
  · exact Or.inl (le_of_sandwichSet_le_of_isSemiprime hI.isSemiprime h₁)
  · exact Or.inr (le_of_sandwichSet_le_of_isSemiprime hI.isSemiprime h₂)

/-- An interior ideal of any semigroup is prime if and only if it is strongly prime. -/
theorem isPrime_iff_isStronglyPrime {I : InteriorIdeal S} : I.IsPrime ↔ I.IsStronglyPrime :=
  ⟨IsPrime.isStronglyPrime, IsStronglyPrime.isPrime⟩
end SpectralHierarchy
end InteriorIdeal

section Example5
/-- Three-element semigroup $\{a, b, c\}$ with zero $a$ and orthogonal idempotents $b, c$. -/
inductive Ex15Elem : Type | a | b | c deriving DecidableEq

namespace Ex15Elem
instance instNonempty : Nonempty Ex15Elem := ⟨.a⟩
/-- Semigroup multiplication on `Ex15Elem` with zero $a$ and idempotents $b, c$. -/
def mul : Ex15Elem → Ex15Elem → Ex15Elem
  | .b, .b => .b | .c, .c => .c | _, _ => .a
instance instSemigroup : Semigroup Ex15Elem where
  mul := mul
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl

/-- The interior ideal $\{a\}$ of `Ex15Elem`. -/
def idealA : InteriorIdeal Ex15Elem where
  carrier := {.a}; nonempty' := ⟨.a, rfl⟩
  mul_mem' {x y} hx hy := by cases hx; cases hy; rfl
  interior_mem' s₁ {x} s₂ hx := by cases hx; cases s₁ <;> cases s₂ <;> rfl

/-- The interior ideal $\{a, b\}$ of `Ex15Elem`. -/
def idealAB : InteriorIdeal Ex15Elem where
  carrier := {.a, .b}; nonempty' := ⟨.a, Or.inl rfl⟩
  mul_mem' {x y} hx hy := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> exact (by decide)
  interior_mem' s₁ {x} s₂ hx := by
    cases s₁ <;> rcases hx with rfl | rfl <;> cases s₂ <;> exact (by decide)

/-- The interior ideal $\{a, c\}$ of `Ex15Elem`. -/
def idealAC : InteriorIdeal Ex15Elem where
  carrier := {.a, .c}; nonempty' := ⟨.a, Or.inl rfl⟩
  mul_mem' {x y} hx hy := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> exact (by decide)
  interior_mem' s₁ {x} s₂ hx := by
    cases s₁ <;> rcases hx with rfl | rfl <;> cases s₂ <;> exact (by decide)

/-- The top interior ideal $\{a, b, c\}$ of `Ex15Elem`. -/
def idealABC : InteriorIdeal Ex15Elem := ⊤

/-- Classification of all interior ideals of `Ex15Elem`. -/
theorem interiorIdeal_eq_cases (I : InteriorIdeal Ex15Elem) :
    I = idealA ∨ I = idealAB ∨ I = idealAC ∨ I = idealABC := by
  have ha : Ex15Elem.a ∈ I := by
    obtain ⟨x, hx⟩ := I.nonempty
    have hax : (.a * x * .a : Ex15Elem) ∈ I := I.interior_mem .a .a hx
    have heq : (.a * x * .a : Ex15Elem) = .a := by cases x <;> rfl
    rwa [heq] at hax
  by_cases hb : Ex15Elem.b ∈ I
  · by_cases hc : Ex15Elem.c ∈ I
    · refine Or.inr (Or.inr (Or.inr ?_))
      ext x; cases x <;> [exact ⟨fun _ ↦ trivial, fun _ ↦ ha⟩;
        exact ⟨fun _ ↦ trivial, fun _ ↦ hb⟩; exact ⟨fun _ ↦ trivial, fun _ ↦ hc⟩]
    · refine Or.inr (Or.inl ?_)
      ext x; cases x <;> [exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ha⟩;
        exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ hb⟩;
        exact ⟨fun h ↦ (hc h).elim, by rintro (h | h) <;> exact Ex15Elem.noConfusion h⟩]
  · by_cases hc : Ex15Elem.c ∈ I
    · refine Or.inr (Or.inr (Or.inl ?_))
      ext x; cases x <;> [exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ha⟩;
        exact ⟨fun h ↦ (hb h).elim, by rintro (h | h) <;> exact Ex15Elem.noConfusion h⟩;
        exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ hc⟩]
    · refine Or.inl ?_
      ext x; cases x <;> [exact ⟨fun _ ↦ rfl, fun _ ↦ ha⟩;
        exact ⟨fun h ↦ (hb h).elim, fun h ↦ Ex15Elem.noConfusion h⟩;
        exact ⟨fun h ↦ (hc h).elim, fun h ↦ Ex15Elem.noConfusion h⟩]

/-- The top interior ideal `{a, b, c}` is strongly prime. -/
theorem idealABC_isStronglyPrime : idealABC.IsStronglyPrime := fun _ _ _ ↦
  Or.inl fun _ _ ↦ trivial
/-- The zero interior ideal `{a}` is completely semiprime. -/
theorem idealA_isCompletelySemiprime : idealA.IsCompletelySemiprime := fun x hx ↦ by
  cases x <;> first | rfl | exact hx
/-- The zero interior ideal `{a}` is semiprime. -/
theorem idealA_isSemiprime : idealA.IsSemiprime := idealA_isCompletelySemiprime.isSemiprime
/-- The zero interior ideal `{a}` is not prime. -/
theorem idealA_not_isPrime : ¬ idealA.IsPrime := by
  intro h
  have hmul : (idealAB : Set Ex15Elem) * (idealAC : Set Ex15Elem) ⊆ idealA := by
    intro _ hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hz
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rfl
  rcases h idealAB idealAC hmul with h1 | h2
  · exact Ex15Elem.noConfusion (h1 (Or.inr rfl))
  · exact Ex15Elem.noConfusion (h2 (Or.inr rfl))
/-- The zero interior ideal `{a}` is not strongly prime. -/
theorem idealA_not_isStronglyPrime : ¬ idealA.IsStronglyPrime :=
  fun h ↦ idealA_not_isPrime h.isPrime
end Ex15Elem
end Example5

/-! ### 7. Regularity Characterizations via Ideals, Quasi-Ideals, and Bi-Ideals -/

section RegularityCharacterizations
variable {S : Type*} [Semigroup S]

/-- A semigroup $S$ is regular if and only if $R \cap L = R L$ for every right ideal $R$ and
left ideal $L$ of $S$. -/
theorem isRegular_iff_rightIdeal_inter_leftIdeal_eq_mul :
    Semigroup.IsRegular S ↔
      ∀ (R : RightIdeal S) (L : LeftIdeal S),
        (R : Set S) ∩ (L : Set S) = (R : Set S) * (L : Set S) := by
  refine ⟨fun hS R L ↦ Set.Subset.antisymm ?_ ?_, fun h a ↦ ?_⟩
  · intro a ⟨haR, haL⟩
    obtain ⟨x, hx⟩ := hS a
    exact Set.mem_mul.mpr ⟨a * x, R.mul_right_mem haR x, a, haL, hx.eq⟩
  · intro _ hz
    obtain ⟨r, hr, l, hl, rfl⟩ := Set.mem_mul.mp hz
    exact ⟨R.mul_right_mem hr l, L.mul_left_mem r hl⟩
  · have ha : a ∈ (principalRightIdeal a : Set S) * (principalLeftIdeal a : Set S) := by
      rw [← h (principalRightIdeal a) (principalLeftIdeal a)]
      exact ⟨self_mem_principalRightIdeal a, self_mem_principalLeftIdeal a⟩
    obtain ⟨r, hr, l, hl, hrl⟩ := Set.mem_mul.mp ha
    rcases mem_principalRightIdeal.mp hr with hreq | ⟨s, hs⟩ <;>
      rcases mem_principalLeftIdeal.mp hl with hleq | ⟨t, ht⟩
    · have ha2 : a * a = a := calc
        a * a = r * l := by rw [hreq, hleq]
        _ = a := hrl
      exact ⟨a, by change a * a * a = a; rw [ha2, ha2]⟩
    · exact ⟨t, by
        change a * t * a = a
        calc a * t * a = a * (t * a) := mul_assoc a t a
          _ = r * l := by rw [hreq, ht]
          _ = a := hrl⟩
    · exact ⟨s, by
        change a * s * a = a
        calc a * s * a = r * l := by rw [hs, hleq]
          _ = a := hrl⟩
    · exact ⟨s * t, by
        change a * (s * t) * a = a
        calc a * (s * t) * a = (a * s) * (t * a) := by simp only [mul_assoc]
          _ = r * l := by rw [hs, ht]
          _ = a := hrl⟩

/-- A semigroup $S$ is regular if and only if $Q S Q = Q$ for every quasi-ideal $Q$ of $S$. -/
theorem isRegular_iff_forall_quasiIdeal_mul_univ_mul_eq :
    Semigroup.IsRegular S ↔
      ∀ Q : QuasiIdeal S, (Q : Set S) * Set.univ * (Q : Set S) = (Q : Set S) := by
  refine ⟨fun hS Q ↦ Set.Subset.antisymm ?_ ?_, fun h ↦ ?_⟩
  · refine Set.Subset.trans (Set.subset_inter ?_ ?_) Q.mul_univ_inter_univ_mul_subset
    · rw [mul_assoc]; exact Set.mul_subset_mul_left (Set.subset_univ (Set.univ * (Q : Set S)))
    · exact Set.mul_subset_mul_right (Set.subset_univ ((Q : Set S) * Set.univ))
  · intro q hq; obtain ⟨x, hx⟩ := hS q; exact mem_mul_univ_mul_iff.mpr ⟨q, hq, x, q, hq, hx.eq⟩
  · refine isRegular_iff_rightIdeal_inter_leftIdeal_eq_mul.mpr fun R L ↦ Set.Subset.antisymm ?_ ?_
    · have hQ : (R.interLeft L : Set S) =
          (R.interLeft L : Set S) * Set.univ * (R.interLeft L : Set S) := (h (R.interLeft L)).symm
      refine Set.Subset.trans (le_of_eq hQ) fun _ hx ↦ ?_
      obtain ⟨w₁, hw₁, s, w₂, hw₂, rfl⟩ := mem_mul_univ_mul_iff.mp hx
      exact Set.mul_mem_mul (R.mul_right_mem hw₁.1 s) hw₂.2
    · intro _ hz; obtain ⟨r, hr, l, hl, rfl⟩ := Set.mem_mul.mp hz
      exact ⟨R.mul_right_mem hr l, L.mul_left_mem r hl⟩

/-- A semigroup $S$ is regular if and only if $B S B = B$ for every bi-ideal $B$ of $S$. -/
theorem isRegular_iff_forall_biIdeal_mul_univ_mul_eq :
    Semigroup.IsRegular S ↔
      ∀ B : BiIdeal S, (B : Set S) * Set.univ * (B : Set S) = (B : Set S) := by
  refine ⟨fun hS B ↦ Set.Subset.antisymm B.mul_univ_mul_subset ?_, fun h ↦ ?_⟩
  · intro b hb; obtain ⟨x, hx⟩ := hS b; exact mem_mul_univ_mul_iff.mpr ⟨b, hb, x, b, hb, hx.eq⟩
  · exact isRegular_iff_forall_quasiIdeal_mul_univ_mul_eq.mpr fun Q ↦
      h (BiIdeal.ofSet Q Q.isQuasiIdealSet.isBiIdealSet)

/-- Every right ideal of a semigroup $S$ is a quasi-ideal of $S$. -/
def RightIdeal.toQuasiIdeal (R : RightIdeal S) : QuasiIdeal S :=
  QuasiIdeal.ofSet R R.isRightIdeal.isQuasiIdealSet
@[simp] theorem RightIdeal.coe_toQuasiIdeal (R : RightIdeal S) :
    (R.toQuasiIdeal : Set S) = R := rfl

/-- Every left ideal of a semigroup $S$ is a quasi-ideal of $S$. -/
def LeftIdeal.toQuasiIdeal (L : LeftIdeal S) : QuasiIdeal S :=
  QuasiIdeal.ofSet L L.isLeftIdeal.isQuasiIdealSet
@[simp] theorem LeftIdeal.coe_toQuasiIdeal (L : LeftIdeal S) :
    (L.toQuasiIdeal : Set S) = L := rfl

/-- Every quasi-ideal of any semigroup $S$ is a bi-ideal of $S$. -/
def QuasiIdeal.toBiIdeal (Q : QuasiIdeal S) : BiIdeal S :=
  BiIdeal.ofSet Q Q.isQuasiIdealSet.isBiIdealSet
@[simp] theorem QuasiIdeal.coe_toBiIdeal (Q : QuasiIdeal S) : (Q.toBiIdeal : Set S) = Q := rfl

/-- In a regular semigroup $S$, every bi-ideal is a quasi-ideal. -/
def BiIdeal.toQuasiIdealOfIsRegular (hS : Semigroup.IsRegular S) (B : BiIdeal S) : QuasiIdeal S :=
  QuasiIdeal.mkOfInter B B.nonempty fun x ⟨hxL, hxR⟩ ↦ by
    obtain ⟨b₁, hb₁, s₁, rfl⟩ := mem_mul_univ_iff.mp hxL
    obtain ⟨s₂, b₂, hb₂, hEq⟩ := mem_univ_mul_iff.mp hxR
    obtain ⟨y, hy⟩ := hS (b₁ * s₁)
    have hx : b₁ * s₁ = b₁ * (s₁ * y * s₂) * b₂ := by
      calc b₁ * s₁ = (b₁ * s₁) * y * (b₁ * s₁) := hy.eq.symm
        _ = (b₁ * s₁) * y * (s₂ * b₂) := by rw [hEq]
        _ = b₁ * (s₁ * y * s₂) * b₂ := by simp only [mul_assoc]
    rw [hx]; exact B.bi_mem (s₁ * y * s₂) hb₁ hb₂

@[simp] theorem BiIdeal.coe_toQuasiIdealOfIsRegular (hS : Semigroup.IsRegular S)
    (B : BiIdeal S) : (B.toQuasiIdealOfIsRegular hS : Set S) = B := rfl

/-- In a regular semigroup $S$, a subset is a bi-ideal if and only if it is a quasi-ideal. -/
theorem isBiIdealSet_iff_isQuasiIdealSet_of_isRegular (hS : Semigroup.IsRegular S) (A : Set S) :
    IsBiIdealSet A ↔ IsQuasiIdealSet A :=
  ⟨fun hA ↦ ((BiIdeal.ofSet A hA).toQuasiIdealOfIsRegular hS).isQuasiIdealSet,
    IsQuasiIdealSet.isBiIdealSet⟩

/-- Two-element zero semigroup $\{0, 1\}$ with $x \cdot y = 0$ for all $x, y$. -/
inductive ZeroTwoSemigroup : Type | zero | one deriving DecidableEq

namespace ZeroTwoSemigroup
instance instNonempty : Nonempty ZeroTwoSemigroup := ⟨.zero⟩
instance instSemigroup : Semigroup ZeroTwoSemigroup where
  mul _ _ := .zero
  mul_assoc _ _ _ := rfl

/-- `ZeroTwoSemigroup` is not regular, since `1 * x * 1 = 0 ≠ 1`. -/
theorem not_isRegular : ¬ Semigroup.IsRegular ZeroTwoSemigroup := by
  intro h; obtain ⟨x, hx⟩ := h .one; exact ZeroTwoSemigroup.noConfusion hx

/-- Every non-empty subsemigroup of `ZeroTwoSemigroup` is a two-sided ideal. -/
theorem isIdeal_of_isNonemptySubsemigroupSet {A : Set ZeroTwoSemigroup}
    (hA : IsNonemptySubsemigroupSet A) : IsIdeal A := by
  obtain ⟨x, hx⟩ := hA.1
  have hxx : x * x ∈ A := hA.2 (Set.mul_mem_mul hx hx)
  have heq : x * x = .zero := rfl
  have hzero : ZeroTwoSemigroup.zero ∈ A := heq ▸ hxx
  exact ⟨⟨x, hx⟩, univ_mul_subset_iff.mpr fun _ _ _ ↦ hzero,
    mul_univ_subset_iff.mpr fun _ _ _ ↦ hzero⟩

/-- Every bi-ideal of `ZeroTwoSemigroup` is a quasi-ideal, even though `ZeroTwoSemigroup` is not
regular. -/
theorem biIdeal_isQuasiIdealSet (B : BiIdeal ZeroTwoSemigroup) :
    IsQuasiIdealSet (B : Set ZeroTwoSemigroup) :=
  (isIdeal_of_isNonemptySubsemigroupSet B.isBiIdealSet.1).isLeftIdeal.isQuasiIdealSet
end ZeroTwoSemigroup

/-- If $S$ is regular and duo, then every bi-ideal of $S$ is a two-sided ideal of $S$. -/
def BiIdeal.toTwoSidedIdealOfIsRegularIsDuo (hReg : Semigroup.IsRegular S) (hDuo : IsDuo S)
    (B : BiIdeal S) : TwoSidedIdealOf S where
  carrier := B
  nonempty' := B.nonempty
  mul_left_mem' s {b} hb := by
    obtain ⟨x, hx⟩ := hReg b
    have hsb : s * b ∈ principalRightIdeal b :=
      hDuo.2 (principalRightIdeal b) s b (self_mem_principalRightIdeal b)
    rcases mem_principalRightIdeal.mp hsb with heq | ⟨u, hu⟩
    · rw [heq]; exact hb
    · have hmul : s * b = b * (u * x) * b := by
        calc s * b = s * (b * x * b) := by rw [hx.eq]
          _ = (s * b) * (x * b) := by simp only [mul_assoc]
          _ = (b * u) * (x * b) := by rw [← hu]
          _ = b * (u * x) * b := by simp only [mul_assoc]
      rw [hmul]; exact B.bi_mem (u * x) hb hb
  mul_right_mem' {b} s hb := by
    obtain ⟨x, hx⟩ := hReg b
    have hbs : b * s ∈ principalLeftIdeal b :=
      hDuo.1 (principalLeftIdeal b) b s (self_mem_principalLeftIdeal b)
    rcases mem_principalLeftIdeal.mp hbs with heq | ⟨v, hv⟩
    · rw [heq]; exact hb
    · have hmul : b * s = b * (x * v) * b := by
        calc b * s = (b * x * b) * s := by rw [hx.eq]
          _ = (b * x) * (b * s) := by simp only [mul_assoc]
          _ = (b * x) * (v * b) := by rw [← hv]
          _ = b * (x * v) * b := by simp only [mul_assoc]
      rw [hmul]; exact B.bi_mem (x * v) hb hb

@[simp] theorem BiIdeal.coe_toTwoSidedIdealOfIsRegularIsDuo
    (hReg : Semigroup.IsRegular S) (hDuo : IsDuo S) (B : BiIdeal S) :
    (B.toTwoSidedIdealOfIsRegularIsDuo hReg hDuo : Set S) = B := rfl

/-- In a regular duo semigroup, every bi-ideal set is a two-sided ideal. -/
theorem IsBiIdealSet.isIdeal_of_isRegular_isDuo (hReg : Semigroup.IsRegular S) (hDuo : IsDuo S)
    {B : Set S} (hB : IsBiIdealSet B) : IsIdeal B :=
  ((BiIdeal.ofSet B hB).toTwoSidedIdealOfIsRegularIsDuo hReg hDuo).isIdeal

end RegularityCharacterizations
end Papers.arxiv_2202_08484
