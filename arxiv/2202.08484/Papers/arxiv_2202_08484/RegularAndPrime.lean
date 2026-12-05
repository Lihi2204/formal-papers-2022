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

public import Papers.arxiv_2202_08484.Preliminaries
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Data.List.TFAE

import Mathlib.Order.Zorn
import Mathlib.Tactic.TFAE

/-!
# Interior Ideals in Regular, Intra-Regular, and Simple Semigroups

Section 2 (Part A) of Susmita Mallick, *"Interior ideal in regular and intra regular semigroup"*
(`arXiv:2202.08484v1`), formalized under standard Lean axioms.

## Main declarations

- Closure under arbitrary non-empty intersections and subsemigroup restriction:
  `InteriorIdeal.iInter`, `InteriorIdeal.sInter`, `isInteriorIdealSet_iInter`,
  `isInteriorIdealSet_sInter`, `InteriorIdeal.restrictSubsemigroup`,
  `InteriorIdeal.restrictNonemptySubsemigroup`.
- Regular and intra-regular ideal coincidences and characterizations:
  `IsRegular.univ_mul_interiorIdeal_mul_univ_eq`, `IsRegular.interiorIdeal_eq_sandwichSet`,
  `isRegular_tfae_quasi_bi_interior`, `isRegular_tfae_left_right_interior`,
  `isIdeal_iff_isInteriorIdealSet_of_isRegular`, `InteriorIdeal.toTwoSidedIdealOfIsRegular`,
  `IsIntraRegular.univ_mul_interiorIdeal_mul_univ_eq`,
  `InteriorIdeal.toTwoSidedIdealOfIsIntraRegular`,
  `isIdeal_iff_isInteriorIdealSet_of_isIntraRegular`,
  `IsIntraRegular.interiorIdeal_isSemiprime`,
  `isIntraRegular_iff_forall_interiorIdeal_isCompletelySemiprime`,
  `BiIdeal.toInteriorIdealOfIsRegularIsDuo`, `QuasiIdeal.toInteriorIdealOfIsRegularIsDuo`.
- Interior-simple and $0$-interior-simple semigroups:
  `IsInteriorSimple`, `isInteriorSimple_tfae`, `IsZeroInteriorSimple`,
  `isZeroInteriorSimple_iff_forall_ne_zero_principalInteriorIdeal_eq_top`,
  `isZeroInteriorSimple_and_sq_ne_zero_iff_forall_ne_zero_sandwich_eq_top`,
  `ZeroTwoSemigroup.isZeroInteriorSimple`, `ZeroTwoSemigroup.not_forall_ne_zero_sandwich_eq_top`.
- Spectral and lattice structure of interior ideals:
  `InteriorIdeal.IsStronglyIrreducible.isStronglyPrime`,
  `InteriorIdeal.exists_isIrreducible_le_notMem`, `isRegular_interiorIdeal_idempotent_tfae`,
  `interiorIdeal_total_tfae`.

## Source correspondence

- `main.tex` (Section 2, lines 263–748):
  - Theorem 2.1 (lines 266–282): `InteriorIdeal.iInter`, `InteriorIdeal.sInter`,
    `isInteriorIdealSet_iInter`, `isInteriorIdealSet_sInter`.
  - Theorem 2.2 (lines 286–296): `InteriorIdeal.restrictSubsemigroup`,
    `InteriorIdeal.restrictNonemptySubsemigroup`, `InteriorIdeal.image_val_restrictSubsemigroup`,
    `InteriorIdeal.image_val_restrictNonemptySubsemigroup`.
  - Theorem 2.3 (, lines 299–309):
    `IsRegular.univ_mul_interiorIdeal_mul_univ_eq`, `IsRegular.interiorIdeal_eq_sandwichSet`.
  - Theorem 2.4 (lines 311–362): `isRegular_tfae_quasi_bi_interior` and component equivalences.
  - Theorem 2.5 (lines 366–419): `isRegular_tfae_left_right_interior` and component equivalences.
  - Theorem 2.6 (, lines 423–437):
    `isIdeal_iff_isInteriorIdealSet_of_isRegular`, `InteriorIdeal.toTwoSidedIdealOfIsRegular`.
  - Corollary 2.7 (lines 438–441): `IsIntraRegular.univ_mul_interiorIdeal_mul_univ_eq`,
    `InteriorIdeal.toTwoSidedIdealOfIsIntraRegular`,
    `isIdeal_iff_isInteriorIdealSet_of_isIntraRegular`.
  - Theorem 2.8 (lines 443–454): `IsIntraRegular.interiorIdeal_isSemiprime` (which holds
    without requiring properness).
  - Theorem 2.9 (lines 456–476): `isIntraRegular_iff_forall_interiorIdeal_isCompletelySemiprime`.
  - Theorem 2.10 (lines 479–506): `BiIdeal.toInteriorIdealOfIsRegularIsDuo`,
    `IsBiIdealSet.isInteriorIdealSet_of_isRegular_isDuo`,
    `QuasiIdeal.toInteriorIdealOfIsRegularIsDuo`,
    `IsQuasiIdealSet.isInteriorIdealSet_of_isRegular_isDuo`.
  - Definition 2.11 & Theorem 2.12 (lines 510–554): `IsInteriorSimple`, `isInteriorSimple_tfae`,
    `IsZeroInteriorSimple`,
    `isZeroInteriorSimple_iff_forall_ne_zero_principalInteriorIdeal_eq_top`,
    `isZeroInteriorSimple_and_sq_ne_zero_iff_forall_ne_zero_sandwich_eq_top`,
    `ZeroTwoSemigroup.isZeroInteriorSimple`, `ZeroTwoSemigroup.not_forall_ne_zero_sandwich_eq_top`.
  - Theorem 2.13 (lines 561–574): `InteriorIdeal.IsStronglyIrreducible.isStronglyPrime`.
  - Theorem 2.14 (, lines 580–598): `InteriorIdeal.exists_isIrreducible_le_notMem`.
  - Theorem 2.15 (lines 606–686): `isRegular_interiorIdeal_idempotent_tfae` and component
    equivalences.
  - Theorem 2.16 (lines 700–747): `interiorIdeal_total_tfae` and component equivalences.

## Formalization Notes

- Theorem 2.4 (`(2) \Rightarrow (3)`, line 346): the proof cites Lemma 1.1 (,
  that every two-sided ideal is an interior ideal) to derive the interior-ideal condition `(3)`
  from the two-sided-ideal condition `(2)`. That citation goes in the opposite direction, since an
  interior ideal need not be a two-sided ideal in an arbitrary semigroup. The implication
  `(2) \Rightarrow (3)` holds nonetheless via `(2) \Rightarrow (1) \Rightarrow (3)`.
- Theorem 2.12 (`(1) \Rightarrow (2)`, lines 518–538): when the parenthetical `(0 \ne)` reading is
  applied to a semigroup with zero (`IsZeroInteriorSimple`), `(1) \leftrightarrow (3)` holds
  unconditionally, whereas `(1) \Rightarrow (2)` fails on the two-element null semigroup
  `ZeroTwoSemigroup` (which is $0$-interior-simple while $S \cdot 1 \cdot S = \{0\} \ne S$) and
  requires the additional hypothesis $S^2 \ne \{0\}$.
-/

@[expose] public section

namespace Papers.arxiv_2202_08484

open scoped Pointwise

/-! ### 1. Intersections and Subsemigroup Restrictions of Interior Ideals -/

section InterAndRestrict
variable {S : Type*} [Semigroup S]

namespace InteriorIdeal

/-- Arbitrary intersection of a family of interior ideals (when non-empty) is an interior ideal. -/
def iInter {ι : Type*} (A : ι → InteriorIdeal S)
    (hne : (⋂ i, (A i : Set S)).Nonempty) : InteriorIdeal S where
  carrier := ⋂ i, (A i : Set S)
  nonempty' := hne
  mul_mem' {_ _} hx hy :=
    Set.mem_iInter.mpr fun i ↦ mul_mem (Set.mem_iInter.mp hx i) (Set.mem_iInter.mp hy i)
  interior_mem' s₁ {_} s₂ hx :=
    Set.mem_iInter.mpr fun i ↦ (A i).interior_mem s₁ s₂ (Set.mem_iInter.mp hx i)

@[simp, norm_cast] theorem coe_iInter {ι : Type*} (A : ι → InteriorIdeal S)
    (hne : (⋂ i, (A i : Set S)).Nonempty) :
    (iInter A hne : Set S) = ⋂ i, (A i : Set S) := rfl

@[simp, grind =] theorem mem_iInter {ι : Type*} {A : ι → InteriorIdeal S}
    {hne : (⋂ i, (A i : Set S)).Nonempty} {x : S} :
    x ∈ iInter A hne ↔ ∀ i, x ∈ A i :=
  Set.mem_iInter

/-- Every member of an indexed family contains `iInter`. -/
theorem iInter_le {ι : Type*} (A : ι → InteriorIdeal S)
    (hne : (⋂ i, (A i : Set S)).Nonempty) (i : ι) :
    iInter A hne ≤ A i := fun _ hx ↦ mem_iInter.mp hx i

/-- An interior ideal contained in every member of a family is contained in `iInter`. -/
theorem le_iInter {ι : Type*} {B : InteriorIdeal S} {A : ι → InteriorIdeal S}
    (hne : (⋂ i, (A i : Set S)).Nonempty) (h : ∀ i, B ≤ A i) :
    B ≤ iInter A hne := fun _ hx ↦ mem_iInter.mpr fun i ↦ h i hx

/-- Intersection of a set of interior ideals (when non-empty) is an interior ideal. -/
def sInter (𝒞 : Set (InteriorIdeal S))
    (hne : (⋂ I ∈ 𝒞, (I : Set S)).Nonempty) : InteriorIdeal S where
  carrier := ⋂ I ∈ 𝒞, (I : Set S)
  nonempty' := hne
  mul_mem' {_ _} hx hy :=
    Set.mem_iInter₂.mpr fun I hI ↦ mul_mem (Set.mem_iInter₂.mp hx I hI) (Set.mem_iInter₂.mp hy I hI)
  interior_mem' s₁ {_} s₂ hx :=
    Set.mem_iInter₂.mpr fun I hI ↦ I.interior_mem s₁ s₂ (Set.mem_iInter₂.mp hx I hI)

@[simp, norm_cast] theorem coe_sInter (𝒞 : Set (InteriorIdeal S))
    (hne : (⋂ I ∈ 𝒞, (I : Set S)).Nonempty) :
    (sInter 𝒞 hne : Set S) = ⋂ I ∈ 𝒞, (I : Set S) := rfl

@[simp, grind =] theorem mem_sInter {𝒞 : Set (InteriorIdeal S)}
    {hne : (⋂ I ∈ 𝒞, (I : Set S)).Nonempty} {x : S} :
    x ∈ sInter 𝒞 hne ↔ ∀ I ∈ 𝒞, x ∈ I :=
  Set.mem_iInter₂

/-- Every member of `𝒞` contains `sInter 𝒞 hne`. -/
theorem sInter_le {𝒞 : Set (InteriorIdeal S)}
    (hne : (⋂ I ∈ 𝒞, (I : Set S)).Nonempty) {I : InteriorIdeal S} (hI : I ∈ 𝒞) :
    sInter 𝒞 hne ≤ I := fun _ hx ↦ mem_sInter.mp hx I hI

/-- An interior ideal contained in every member of `𝒞` is contained in `sInter 𝒞 hne`. -/
theorem le_sInter {B : InteriorIdeal S} {𝒞 : Set (InteriorIdeal S)}
    (hne : (⋂ I ∈ 𝒞, (I : Set S)).Nonempty) (h : ∀ I ∈ 𝒞, B ≤ I) :
    B ≤ sInter 𝒞 hne := fun _ hx ↦ mem_sInter.mpr fun I hI ↦ h I hI hx

end InteriorIdeal

/-- Set-level closure of interior ideals under arbitrary non-empty indexed intersections. -/
theorem isInteriorIdealSet_iInter {ι : Type*} {A : ι → Set S}
    (hA : ∀ i, IsInteriorIdealSet (A i)) (hne : (⋂ i, A i).Nonempty) :
    IsInteriorIdealSet (⋂ i, A i) := by
  refine isInteriorIdealSet_iff_forall.mpr ⟨hne, ?_, ?_⟩
  · intro a b ha hb
    refine Set.mem_iInter.mpr fun i ↦ ?_
    exact (isInteriorIdealSet_iff_forall.mp (hA i)).2.1
      (Set.mem_iInter.mp ha i) (Set.mem_iInter.mp hb i)
  · intro s₁ x hx s₂
    refine Set.mem_iInter.mpr fun i ↦ ?_
    exact (isInteriorIdealSet_iff_forall.mp (hA i)).2.2 s₁ (Set.mem_iInter.mp hx i) s₂

/-- Set-level closure of interior ideals under arbitrary non-empty set intersections. -/
theorem isInteriorIdealSet_sInter {𝒞 : Set (Set S)}
    (h𝒞 : ∀ A ∈ 𝒞, IsInteriorIdealSet A) (hne : (⋂₀ 𝒞).Nonempty) :
    IsInteriorIdealSet (⋂₀ 𝒞) := by
  refine isInteriorIdealSet_iff_forall.mpr ⟨hne, ?_, ?_⟩
  · intro a b ha hb A hA
    exact (isInteriorIdealSet_iff_forall.mp (h𝒞 A hA)).2.1 (ha A hA) (hb A hA)
  · intro s₁ x hx s₂ A hA
    exact (isInteriorIdealSet_iff_forall.mp (h𝒞 A hA)).2.2 s₁ (hx A hA) s₂

namespace InteriorIdeal

/-- Restriction of an interior ideal `I` of `S` to a subsemigroup `T` (when `I ∩ T` is non-empty)
is an interior ideal of `T`. -/
def restrictSubsemigroup (I : InteriorIdeal S) (T : Subsemigroup S)
    (hne : ((I : Set S) ∩ (T : Set S)).Nonempty) : InteriorIdeal T where
  carrier := Subtype.val ⁻¹' (I : Set S)
  nonempty' := let ⟨x, hxI, hxT⟩ := hne; ⟨⟨x, hxT⟩, hxI⟩
  mul_mem' {a b} ha hb := by
    change (a : S) * (b : S) ∈ I
    exact mul_mem ha hb
  interior_mem' s₁ {x} s₂ hx := by
    change (s₁ : S) * (x : S) * (s₂ : S) ∈ I
    exact I.interior_mem (s₁ : S) (s₂ : S) hx

@[simp, norm_cast] theorem coe_restrictSubsemigroup (I : InteriorIdeal S) (T : Subsemigroup S)
    (hne : ((I : Set S) ∩ (T : Set S)).Nonempty) :
    (I.restrictSubsemigroup T hne : Set T) = Subtype.val ⁻¹' (I : Set S) := rfl

@[simp, grind =] theorem mem_restrictSubsemigroup {I : InteriorIdeal S} {T : Subsemigroup S}
    {hne : ((I : Set S) ∩ (T : Set S)).Nonempty} {x : T} :
    x ∈ I.restrictSubsemigroup T hne ↔ (x : S) ∈ I :=
  Iff.rfl

/-- The image of `I.restrictSubsemigroup T hne` in `S` equals `I ∩ T`. -/
theorem image_val_restrictSubsemigroup (I : InteriorIdeal S) (T : Subsemigroup S)
    (hne : ((I : Set S) ∩ (T : Set S)).Nonempty) :
    Subtype.val '' (I.restrictSubsemigroup T hne : Set T) = (I : Set S) ∩ (T : Set S) := by
  ext x
  exact ⟨fun ⟨t, ht, htx⟩ ↦ htx ▸ ⟨ht, t.2⟩, fun ⟨hxI, hxT⟩ ↦ ⟨⟨x, hxT⟩, hxI, rfl⟩⟩

/-- Restriction of an interior ideal `I` of `S` to a `NonemptySubsemigroup` `T` (when `I ∩ T` is
non-empty) is an interior ideal of `T`. -/
def restrictNonemptySubsemigroup (I : InteriorIdeal S) (T : NonemptySubsemigroup S)
    (hne : ((I : Set S) ∩ (T : Set S)).Nonempty) : InteriorIdeal T where
  carrier := Subtype.val ⁻¹' (I : Set S)
  nonempty' := let ⟨x, hxI, hxT⟩ := hne; ⟨⟨x, hxT⟩, hxI⟩
  mul_mem' {a b} ha hb := by
    change (a : S) * (b : S) ∈ I
    exact mul_mem ha hb
  interior_mem' s₁ {x} s₂ hx := by
    change (s₁ : S) * (x : S) * (s₂ : S) ∈ I
    exact I.interior_mem (s₁ : S) (s₂ : S) hx

@[simp, norm_cast] theorem coe_restrictNonemptySubsemigroup (I : InteriorIdeal S)
    (T : NonemptySubsemigroup S) (hne : ((I : Set S) ∩ (T : Set S)).Nonempty) :
    (I.restrictNonemptySubsemigroup T hne : Set T) = Subtype.val ⁻¹' (I : Set S) := rfl

@[simp, grind =] theorem mem_restrictNonemptySubsemigroup {I : InteriorIdeal S}
    {T : NonemptySubsemigroup S} {hne : ((I : Set S) ∩ (T : Set S)).Nonempty} {x : T} :
    x ∈ I.restrictNonemptySubsemigroup T hne ↔ (x : S) ∈ I :=
  Iff.rfl

/-- The image of `I.restrictNonemptySubsemigroup T hne` in `S` equals `I ∩ T`. -/
theorem image_val_restrictNonemptySubsemigroup (I : InteriorIdeal S)
    (T : NonemptySubsemigroup S) (hne : ((I : Set S) ∩ (T : Set S)).Nonempty) :
    Subtype.val '' (I.restrictNonemptySubsemigroup T hne : Set T) =
      (I : Set S) ∩ (T : Set S) := by
  ext x
  exact ⟨fun ⟨t, ht, htx⟩ ↦ htx ▸ ⟨ht, t.2⟩, fun ⟨hxI, hxT⟩ ↦ ⟨⟨x, hxT⟩, hxI, rfl⟩⟩

end InteriorIdeal
end InterAndRestrict

/-! ### 2. Regular Semigroups and Ideal / Interior-Ideal Characterizations -/

section RegularCharacterizations
variable {S : Type*} [Semigroup S]

private lemma quasi_mul_set_mul_quasi_subset (Q : QuasiIdeal S) (A : Set S) :
    (Q : Set S) * A * (Q : Set S) ⊆ (Q : Set S) := by
  refine Set.Subset.trans ?_ Q.mul_univ_inter_univ_mul_subset
  refine Set.subset_inter ?_ ?_
  · rw [mul_assoc]
    exact Set.mul_subset_mul_left (Set.subset_univ _)
  · exact Set.mul_subset_mul_right
      ((Set.mul_subset_mul_left (Set.subset_univ A)).trans (Set.subset_univ _))

private lemma bi_mul_set_mul_bi_subset (B : BiIdeal S) (A : Set S) :
    (B : Set S) * A * (B : Set S) ⊆ (B : Set S) :=
  (Set.mul_subset_mul_right (Set.mul_subset_mul_left (Set.subset_univ A))).trans
    B.mul_univ_mul_subset

private lemma mul_interior_mul_subset (A : Set S) (I : InteriorIdeal S) (B : Set S) :
    A * (I : Set S) * B ⊆ (I : Set S) :=
  (Set.mul_subset_mul (Set.mul_subset_mul_right (Set.subset_univ A)) (Set.subset_univ B)).trans
    I.univ_mul_mul_univ_subset

/-- In a regular semigroup $S$, every interior ideal $I$ satisfies $S I S = I$. -/
theorem IsRegular.univ_mul_interiorIdeal_mul_univ_eq (hS : Semigroup.IsRegular S)
    (I : InteriorIdeal S) :
    Set.univ * (I : Set S) * Set.univ = (I : Set S) := by
  refine Set.Subset.antisymm I.univ_mul_mul_univ_subset fun a ha ↦ ?_
  obtain ⟨x, hx⟩ := hS a
  refine mem_univ_mul_mul_univ_iff.mpr ⟨a * x, a, ha, x * a, ?_⟩
  calc
    (a * x) * a * (x * a) = (a * x * a) * (x * a) := rfl
    _ = a * (x * a) := by rw [hx.eq]
    _ = a * x * a := (mul_assoc a x a).symm
    _ = a := hx.eq

/-- In a regular semigroup $S$, every interior ideal equals the sandwich interior ideal generated by
itself. -/
theorem IsRegular.interiorIdeal_eq_sandwichSet (hS : Semigroup.IsRegular S)
    (I : InteriorIdeal S) :
    I = InteriorIdeal.sandwichSet I.nonempty :=
  SetLike.coe_injective (IsRegular.univ_mul_interiorIdeal_mul_univ_eq hS I).symm

/-- Equivalences characterizing regularity of $S$ via intersections and products with quasi-ideals,
bi-ideals, two-sided ideals, and interior ideals. -/
theorem isRegular_tfae_quasi_bi_interior :
    List.TFAE [
      Semigroup.IsRegular S,
      ∀ (Q : QuasiIdeal S) (J : TwoSidedIdealOf S),
        (Q : Set S) ∩ (J : Set S) = (Q : Set S) * (J : Set S) * (Q : Set S),
      ∀ (Q : QuasiIdeal S) (I : InteriorIdeal S),
        (Q : Set S) ∩ (I : Set S) = (Q : Set S) * (I : Set S) * (Q : Set S),
      ∀ (I : InteriorIdeal S) (B : BiIdeal S),
        (I : Set S) ∩ (B : Set S) = (B : Set S) * (I : Set S) * (B : Set S)
    ] := by
  tfae_have 1 → 2 := fun hS Q J ↦ by
    refine Set.Subset.antisymm (fun z ⟨hzQ, hzJ⟩ ↦ ?_)
      (Set.subset_inter (quasi_mul_set_mul_quasi_subset Q J)
        (mul_interior_mul_subset Q J.toInteriorIdeal Q))
    obtain ⟨x, hx⟩ := hS z
    refine Set.mem_mul.mpr
      ⟨z * (x * z * x), Set.mem_mul.mpr ⟨z, hzQ, x * z * x, ?_, rfl⟩, z, hzQ, ?_⟩
    · exact J.mul_right_mem (J.mul_left_mem x hzJ) x
    · calc
        z * (x * z * x) * z = (z * x * z) * (x * z) := by simp only [mul_assoc]
        _ = z * (x * z) := by rw [hx.eq]
        _ = z * x * z := (mul_assoc z x z).symm
        _ = z := hx.eq
  tfae_have 2 → 1 := fun h ↦ by
    refine isRegular_iff_forall_quasiIdeal_mul_univ_mul_eq.mpr fun Q ↦ ?_
    obtain ⟨q, _⟩ := Q.nonempty
    let J := TwoSidedIdealOf.univOfNonempty ⟨q, trivial⟩
    have hQJ := h Q J
    have h1 : (Q : Set S) ∩ (J : Set S) = (Q : Set S) := Set.inter_univ _
    have h2 : (Q : Set S) * (J : Set S) * (Q : Set S) = (Q : Set S) * Set.univ * (Q : Set S) :=
      rfl
    rw [← h2, ← hQJ, h1]
  tfae_have 1 → 3 := fun hS Q I ↦ by
    refine Set.Subset.antisymm (fun z ⟨hzQ, hzI⟩ ↦ ?_)
      (Set.subset_inter (quasi_mul_set_mul_quasi_subset Q I) (mul_interior_mul_subset Q I Q))
    obtain ⟨x, hx⟩ := hS z
    refine Set.mem_mul.mpr
      ⟨z * (x * z * x), Set.mem_mul.mpr ⟨z, hzQ, x * z * x, I.interior_mem x x hzI, rfl⟩,
        z, hzQ, ?_⟩
    calc
      z * (x * z * x) * z = (z * x * z) * (x * z) := by simp only [mul_assoc]
      _ = z * (x * z) := by rw [hx.eq]
      _ = z * x * z := (mul_assoc z x z).symm
      _ = z := hx.eq
  tfae_have 3 → 1 := fun h ↦ by
    refine isRegular_iff_forall_quasiIdeal_mul_univ_mul_eq.mpr fun Q ↦ ?_
    obtain ⟨q, _⟩ := Q.nonempty
    let I := InteriorIdeal.univOfNonempty ⟨q, trivial⟩
    have hQI := h Q I
    have h1 : (Q : Set S) ∩ (I : Set S) = (Q : Set S) := Set.inter_univ _
    have h2 : (Q : Set S) * (I : Set S) * (Q : Set S) = (Q : Set S) * Set.univ * (Q : Set S) :=
      rfl
    rw [← h2, ← hQI, h1]
  tfae_have 1 → 4 := fun hS I B ↦ by
    refine Set.Subset.antisymm (fun a ⟨haI, haB⟩ ↦ ?_)
      (Set.subset_inter (mul_interior_mul_subset B I B) (bi_mul_set_mul_bi_subset B I))
    obtain ⟨x, hx⟩ := hS a
    refine Set.mem_mul.mpr
      ⟨a * (x * a * x), Set.mem_mul.mpr ⟨a, haB, x * a * x, I.interior_mem x x haI, rfl⟩,
        a, haB, ?_⟩
    calc
      a * (x * a * x) * a = (a * x * a) * (x * a) := by simp only [mul_assoc]
      _ = a * (x * a) := by rw [hx.eq]
      _ = a * x * a := (mul_assoc a x a).symm
      _ = a := hx.eq
  tfae_have 4 → 1 := fun h ↦ by
    refine isRegular_iff_forall_biIdeal_mul_univ_mul_eq.mpr fun B ↦ ?_
    obtain ⟨b, _⟩ := B.nonempty
    let I := InteriorIdeal.univOfNonempty ⟨b, trivial⟩
    have hIB := h I B
    have h1 : (I : Set S) ∩ (B : Set S) = (B : Set S) := Set.univ_inter _
    have h2 : (B : Set S) * (I : Set S) * (B : Set S) = (B : Set S) * Set.univ * (B : Set S) :=
      rfl
    rw [← h2, ← hIB, h1]
  tfae_finish

/-- $S$ is regular if and only if $Q \cap J = Q J Q$ for every quasi-ideal $Q$ and two-sided ideal
$J$ of $S$. -/
theorem isRegular_iff_forall_quasiIdeal_inter_twoSidedIdeal_eq_mul :
    Semigroup.IsRegular S ↔
      ∀ (Q : QuasiIdeal S) (J : TwoSidedIdealOf S),
        (Q : Set S) ∩ (J : Set S) = (Q : Set S) * (J : Set S) * (Q : Set S) :=
  isRegular_tfae_quasi_bi_interior.out 1 2

/-- $S$ is regular if and only if $Q \cap I = Q I Q$ for every quasi-ideal $Q$ and interior ideal
$I$ of $S$. -/
theorem isRegular_iff_forall_quasiIdeal_inter_interiorIdeal_eq_mul :
    Semigroup.IsRegular S ↔
      ∀ (Q : QuasiIdeal S) (I : InteriorIdeal S),
        (Q : Set S) ∩ (I : Set S) = (Q : Set S) * (I : Set S) * (Q : Set S) :=
  isRegular_tfae_quasi_bi_interior.out 1 3

/-- $S$ is regular if and only if $I \cap B = B I B$ for every interior ideal $I$ and bi-ideal $B$
of $S$. -/
theorem isRegular_iff_forall_interiorIdeal_inter_biIdeal_eq_mul :
    Semigroup.IsRegular S ↔
      ∀ (I : InteriorIdeal S) (B : BiIdeal S),
        (I : Set S) ∩ (B : Set S) = (B : Set S) * (I : Set S) * (B : Set S) :=
  isRegular_tfae_quasi_bi_interior.out 1 4

/-- Equivalences characterizing regularity of $S$ via triple intersections and products with
bi-ideals, quasi-ideals, interior ideals, and one-sided ideals. -/
theorem isRegular_tfae_left_right_interior :
    List.TFAE [
      Semigroup.IsRegular S,
      ∀ (B : BiIdeal S) (I : InteriorIdeal S) (L : LeftIdeal S),
        (B : Set S) ∩ (I : Set S) ∩ (L : Set S) ⊆ (B : Set S) * (I : Set S) * (L : Set S),
      ∀ (Q : QuasiIdeal S) (I : InteriorIdeal S) (L : LeftIdeal S),
        (Q : Set S) ∩ (I : Set S) ∩ (L : Set S) ⊆ (Q : Set S) * (I : Set S) * (L : Set S),
      ∀ (B : BiIdeal S) (I : InteriorIdeal S) (R : RightIdeal S),
        (B : Set S) ∩ (I : Set S) ∩ (R : Set S) ⊆ (R : Set S) * (I : Set S) * (B : Set S),
      ∀ (Q : QuasiIdeal S) (I : InteriorIdeal S) (R : RightIdeal S),
        (Q : Set S) ∩ (I : Set S) ∩ (R : Set S) ⊆ (R : Set S) * (I : Set S) * (Q : Set S)
    ] := by
  tfae_have 1 → 2 := fun hS B I L a ⟨⟨haB, haI⟩, haL⟩ ↦ by
    obtain ⟨x, hx⟩ := hS a
    refine Set.mem_mul.mpr
      ⟨a * (x * a * x), Set.mem_mul.mpr ⟨a, haB, x * a * x, I.interior_mem x x haI, rfl⟩,
        a, haL, ?_⟩
    calc
      a * (x * a * x) * a = (a * x * a) * (x * a) := by simp only [mul_assoc]
      _ = a * (x * a) := by rw [hx.eq]
      _ = a * x * a := (mul_assoc a x a).symm
      _ = a := hx.eq
  tfae_have 2 → 3 := fun h Q I L ↦ h Q.toBiIdeal I L
  tfae_have 3 → 1 := fun h ↦ by
    refine isRegular_iff_rightIdeal_inter_leftIdeal_eq_mul.mpr fun R L ↦ Set.Subset.antisymm ?_ ?_
    · obtain ⟨r, _⟩ := R.nonempty
      let I := InteriorIdeal.univOfNonempty ⟨r, trivial⟩
      have hsub := h R.toQuasiIdeal I L
      intro x ⟨hxR, hxL⟩
      have hx' : x ∈ (R.toQuasiIdeal : Set S) * (I : Set S) * (L : Set S) :=
        hsub ⟨⟨hxR, trivial⟩, hxL⟩
      have hmul : (R.toQuasiIdeal : Set S) * (I : Set S) * (L : Set S) ⊆
          (R : Set S) * (L : Set S) := by
        change (R : Set S) * Set.univ * (L : Set S) ⊆ (R : Set S) * (L : Set S)
        exact Set.mul_subset_mul_right R.mul_univ_subset
      exact hmul hx'
    · intro _ hz
      obtain ⟨r, hr, l, hl, rfl⟩ := Set.mem_mul.mp hz
      exact ⟨R.mul_right_mem hr l, L.mul_left_mem r hl⟩
  tfae_have 1 → 4 := fun hS B I R a ⟨⟨haB, haI⟩, haR⟩ ↦ by
    obtain ⟨x, hx⟩ := hS a
    refine Set.mem_mul.mpr
      ⟨a * (x * a * x), Set.mem_mul.mpr ⟨a, haR, x * a * x, I.interior_mem x x haI, rfl⟩,
        a, haB, ?_⟩
    calc
      a * (x * a * x) * a = (a * x * a) * (x * a) := by simp only [mul_assoc]
      _ = a * (x * a) := by rw [hx.eq]
      _ = a * x * a := (mul_assoc a x a).symm
      _ = a := hx.eq
  tfae_have 4 → 5 := fun h Q I R ↦ h Q.toBiIdeal I R
  tfae_have 5 → 1 := fun h ↦ by
    refine isRegular_iff_rightIdeal_inter_leftIdeal_eq_mul.mpr fun R L ↦ Set.Subset.antisymm ?_ ?_
    · obtain ⟨l, _⟩ := L.nonempty
      let I := InteriorIdeal.univOfNonempty ⟨l, trivial⟩
      have hsub := h L.toQuasiIdeal I R
      intro x ⟨hxR, hxL⟩
      have hx' : x ∈ (R : Set S) * (I : Set S) * (L.toQuasiIdeal : Set S) :=
        hsub ⟨⟨hxL, trivial⟩, hxR⟩
      have hmul : (R : Set S) * (I : Set S) * (L.toQuasiIdeal : Set S) ⊆
          (R : Set S) * (L : Set S) := by
        change (R : Set S) * Set.univ * (L : Set S) ⊆ (R : Set S) * (L : Set S)
        exact Set.mul_subset_mul_right R.mul_univ_subset
      exact hmul hx'
    · intro _ hz
      obtain ⟨r, hr, l, hl, rfl⟩ := Set.mem_mul.mp hz
      exact ⟨R.mul_right_mem hr l, L.mul_left_mem r hl⟩
  tfae_finish

/-- $S$ is regular if and only if $B \cap I \cap L \subseteq B I L$ for every bi-ideal $B$,
interior ideal $I$, and left ideal $L$ of $S$. -/
theorem isRegular_iff_forall_biIdeal_inter_interiorIdeal_inter_leftIdeal_subset :
    Semigroup.IsRegular S ↔
      ∀ (B : BiIdeal S) (I : InteriorIdeal S) (L : LeftIdeal S),
        (B : Set S) ∩ (I : Set S) ∩ (L : Set S) ⊆ (B : Set S) * (I : Set S) * (L : Set S) :=
  isRegular_tfae_left_right_interior.out 1 2

/-- $S$ is regular if and only if $Q \cap I \cap L \subseteq Q I L$ for every quasi-ideal $Q$,
interior ideal $I$, and left ideal $L$ of $S$. -/
theorem isRegular_iff_forall_quasiIdeal_inter_interiorIdeal_inter_leftIdeal_subset :
    Semigroup.IsRegular S ↔
      ∀ (Q : QuasiIdeal S) (I : InteriorIdeal S) (L : LeftIdeal S),
        (Q : Set S) ∩ (I : Set S) ∩ (L : Set S) ⊆ (Q : Set S) * (I : Set S) * (L : Set S) :=
  isRegular_tfae_left_right_interior.out 1 3

/-- $S$ is regular if and only if $B \cap I \cap R \subseteq R I B$ for every bi-ideal $B$,
interior ideal $I$, and right ideal $R$ of $S$. -/
theorem isRegular_iff_forall_biIdeal_inter_interiorIdeal_inter_rightIdeal_subset :
    Semigroup.IsRegular S ↔
      ∀ (B : BiIdeal S) (I : InteriorIdeal S) (R : RightIdeal S),
        (B : Set S) ∩ (I : Set S) ∩ (R : Set S) ⊆ (R : Set S) * (I : Set S) * (B : Set S) :=
  isRegular_tfae_left_right_interior.out 1 4

/-- $S$ is regular if and only if $Q \cap I \cap R \subseteq R I Q$ for every quasi-ideal $Q$,
interior ideal $I$, and right ideal $R$ of $S$. -/
theorem isRegular_iff_forall_quasiIdeal_inter_interiorIdeal_inter_rightIdeal_subset :
    Semigroup.IsRegular S ↔
      ∀ (Q : QuasiIdeal S) (I : InteriorIdeal S) (R : RightIdeal S),
        (Q : Set S) ∩ (I : Set S) ∩ (R : Set S) ⊆ (R : Set S) * (I : Set S) * (Q : Set S) :=
  isRegular_tfae_left_right_interior.out 1 5

/-- In a regular semigroup $S$, every interior ideal is a two-sided ideal. -/
def InteriorIdeal.toTwoSidedIdealOfIsRegular (hS : Semigroup.IsRegular S)
    (I : InteriorIdeal S) : TwoSidedIdealOf S where
  carrier := I
  nonempty' := I.nonempty
  mul_left_mem' s {x} hx := by
    obtain ⟨y, hy⟩ := hS x
    have hEq : s * x * (y * x) = s * x := by
      rw [mul_assoc, ← mul_assoc x y x, hy.eq]
    rw [← hEq]
    exact I.interior_mem s (y * x) hx
  mul_right_mem' {x} s hx := by
    obtain ⟨y, hy⟩ := hS x
    have hEq : (x * y) * x * s = x * s := by rw [hy.eq]
    rw [← hEq]
    exact I.interior_mem (x * y) s hx

@[simp] theorem InteriorIdeal.coe_toTwoSidedIdealOfIsRegular (hS : Semigroup.IsRegular S)
    (I : InteriorIdeal S) : (I.toTwoSidedIdealOfIsRegular hS : Set S) = I := rfl

@[simp, grind =] theorem InteriorIdeal.mem_toTwoSidedIdealOfIsRegular (hS : Semigroup.IsRegular S)
    (I : InteriorIdeal S) {x : S} : x ∈ I.toTwoSidedIdealOfIsRegular hS ↔ x ∈ I := Iff.rfl

/-- In a regular semigroup $S$, a non-empty subset is a two-sided ideal if and only if it is an
interior ideal. -/
theorem isIdeal_iff_isInteriorIdealSet_of_isRegular (hS : Semigroup.IsRegular S) (I : Set S) :
    IsIdeal I ↔ IsInteriorIdealSet I :=
  ⟨IsIdeal.isInteriorIdealSet, fun hI ↦
    ((InteriorIdeal.ofSet I hI).toTwoSidedIdealOfIsRegular hS).isIdeal⟩

end RegularCharacterizations

/-! ### 3. Intra-Regular Semigroups and Regular Duo Semigroups -/

section IntraRegularAndDuo
variable {S : Type*} [Semigroup S]

/-- In an intra-regular semigroup $S$, every interior ideal $I$ satisfies $S I S = I$. -/
theorem IsIntraRegular.univ_mul_interiorIdeal_mul_univ_eq (hS : IsIntraRegular S)
    (I : InteriorIdeal S) :
    Set.univ * (I : Set S) * Set.univ = (I : Set S) := by
  refine Set.Subset.antisymm I.univ_mul_mul_univ_subset fun a ha ↦ ?_
  obtain ⟨x, y, hxy⟩ := hS a
  refine mem_univ_mul_mul_univ_iff.mpr ⟨x * a, a, ha, y, ?_⟩
  calc
    (x * a) * a * y = x * (a * a) * y := by simp only [mul_assoc]
    _ = a := hxy.symm

/-- In an intra-regular semigroup $S$, every interior ideal equals its generated sandwich ideal. -/
theorem IsIntraRegular.interiorIdeal_eq_sandwichSet (hS : IsIntraRegular S)
    (I : InteriorIdeal S) :
    I = InteriorIdeal.sandwichSet I.nonempty :=
  SetLike.coe_injective (IsIntraRegular.univ_mul_interiorIdeal_mul_univ_eq hS I).symm

/-- In an intra-regular semigroup $S$, every interior ideal is a two-sided ideal. -/
def InteriorIdeal.toTwoSidedIdealOfIsIntraRegular (hS : IsIntraRegular S)
    (I : InteriorIdeal S) : TwoSidedIdealOf S where
  carrier := I
  nonempty' := I.nonempty
  mul_left_mem' s {x} hx := by
    obtain ⟨u, v, huv⟩ := hS x
    have hEq : (s * u) * x * (x * v) = s * x := by
      calc
        (s * u) * x * (x * v) = s * (u * (x * x) * v) := by simp only [mul_assoc]
        _ = s * x := by rw [← huv]
    rw [← hEq]
    exact I.interior_mem (s * u) (x * v) hx
  mul_right_mem' {x} s hx := by
    obtain ⟨u, v, huv⟩ := hS x
    have hEq : (u * x) * x * (v * s) = x * s := by
      calc
        (u * x) * x * (v * s) = (u * (x * x) * v) * s := by simp only [mul_assoc]
        _ = x * s := by rw [← huv]
    rw [← hEq]
    exact I.interior_mem (u * x) (v * s) hx

@[simp] theorem InteriorIdeal.coe_toTwoSidedIdealOfIsIntraRegular (hS : IsIntraRegular S)
    (I : InteriorIdeal S) : (I.toTwoSidedIdealOfIsIntraRegular hS : Set S) = I := rfl

@[simp, grind =] theorem InteriorIdeal.mem_toTwoSidedIdealOfIsIntraRegular
    (hS : IsIntraRegular S) (I : InteriorIdeal S) {x : S} :
    x ∈ I.toTwoSidedIdealOfIsIntraRegular hS ↔ x ∈ I := Iff.rfl

/-- In an intra-regular semigroup $S$, a non-empty subset is a two-sided ideal if and only if it is
an interior ideal. -/
theorem isIdeal_iff_isInteriorIdealSet_of_isIntraRegular (hS : IsIntraRegular S) (I : Set S) :
    IsIdeal I ↔ IsInteriorIdealSet I :=
  ⟨IsIdeal.isInteriorIdealSet, fun hI ↦
    ((InteriorIdeal.ofSet I hI).toTwoSidedIdealOfIsIntraRegular hS).isIdeal⟩

/-- In an intra-regular semigroup $S$, every interior ideal is semiprime. -/
theorem IsIntraRegular.interiorIdeal_isSemiprime (hS : IsIntraRegular S)
    (P : InteriorIdeal S) : P.IsSemiprime := by
  intro A hA a ha
  obtain ⟨x, y, hxy⟩ := hS a
  rw [hxy]
  exact P.interior_mem x y (hA (Set.mul_mem_mul ha ha))

/-- A semigroup $S$ is intra-regular if and only if every interior ideal of $S$ is completely
semiprime. -/
theorem isIntraRegular_iff_forall_interiorIdeal_isCompletelySemiprime :
    IsIntraRegular S ↔ ∀ I : InteriorIdeal S, I.IsCompletelySemiprime := by
  refine ⟨fun hS I a ha2 ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨x, y, hxy⟩ := hS a
    rw [hxy]
    exact I.interior_mem x y ha2
  · let I := sandwichInteriorIdeal (a * a)
    have ha4 : (a * a) * (a * a) ∈ I :=
      mem_sandwichInteriorIdeal.mpr ⟨a, a, by simp only [mul_assoc]⟩
    have ha2 : a * a ∈ I := h I (a * a) ha4
    obtain ⟨x, y, hxy⟩ := mem_sandwichInteriorIdeal.mp (h I a ha2)
    exact ⟨x, y, hxy.symm⟩

/-- In a regular duo semigroup $S$, every bi-ideal is an interior ideal. -/
def BiIdeal.toInteriorIdealOfIsRegularIsDuo (hReg : Semigroup.IsRegular S) (hDuo : IsDuo S)
    (B : BiIdeal S) : InteriorIdeal S :=
  (B.toTwoSidedIdealOfIsRegularIsDuo hReg hDuo).toInteriorIdeal

@[simp] theorem BiIdeal.coe_toInteriorIdealOfIsRegularIsDuo (hReg : Semigroup.IsRegular S)
    (hDuo : IsDuo S) (B : BiIdeal S) :
    (B.toInteriorIdealOfIsRegularIsDuo hReg hDuo : Set S) = B := rfl

@[simp, grind =] theorem BiIdeal.mem_toInteriorIdealOfIsRegularIsDuo (hReg : Semigroup.IsRegular S)
    (hDuo : IsDuo S) (B : BiIdeal S) {x : S} :
    x ∈ B.toInteriorIdealOfIsRegularIsDuo hReg hDuo ↔ x ∈ B := Iff.rfl

/-- Set-level statement that in a regular duo semigroup, every bi-ideal is an interior ideal. -/
theorem IsBiIdealSet.isInteriorIdealSet_of_isRegular_isDuo (hReg : Semigroup.IsRegular S)
    (hDuo : IsDuo S) {B : Set S} (hB : IsBiIdealSet B) : IsInteriorIdealSet B :=
  ((BiIdeal.ofSet B hB).toInteriorIdealOfIsRegularIsDuo hReg hDuo).isInteriorIdealSet

/-- In a regular duo semigroup $S$, every quasi-ideal is an interior ideal. -/
def QuasiIdeal.toInteriorIdealOfIsRegularIsDuo (hReg : Semigroup.IsRegular S) (hDuo : IsDuo S)
    (Q : QuasiIdeal S) : InteriorIdeal S :=
  Q.toBiIdeal.toInteriorIdealOfIsRegularIsDuo hReg hDuo

@[simp] theorem QuasiIdeal.coe_toInteriorIdealOfIsRegularIsDuo (hReg : Semigroup.IsRegular S)
    (hDuo : IsDuo S) (Q : QuasiIdeal S) :
    (Q.toInteriorIdealOfIsRegularIsDuo hReg hDuo : Set S) = Q := rfl

@[simp, grind =] theorem QuasiIdeal.mem_toInteriorIdealOfIsRegularIsDuo
    (hReg : Semigroup.IsRegular S) (hDuo : IsDuo S) (Q : QuasiIdeal S) {x : S} :
    x ∈ Q.toInteriorIdealOfIsRegularIsDuo hReg hDuo ↔ x ∈ Q := Iff.rfl

/-- Set-level statement that in a regular duo semigroup, every quasi-ideal is an interior ideal. -/
theorem IsQuasiIdealSet.isInteriorIdealSet_of_isRegular_isDuo (hReg : Semigroup.IsRegular S)
    (hDuo : IsDuo S) {Q : Set S} (hQ : IsQuasiIdealSet Q) : IsInteriorIdealSet Q :=
  ((QuasiIdeal.ofSet Q hQ).toInteriorIdealOfIsRegularIsDuo hReg hDuo).isInteriorIdealSet

end IntraRegularAndDuo

/-! ### 4. Interior-Simple and 0-Interior-Simple Semigroups -/

section InteriorSimple

/-- A semigroup $S$ is *interior-simple* if it has no proper interior ideal, i.e., every interior
ideal of $S$ equals $S$. -/
def IsInteriorSimple (S : Type*) [Semigroup S] : Prop :=
  ∀ I : InteriorIdeal S, (I : Set S) = Set.univ

lemma isInteriorSimple_def (S : Type*) [Semigroup S] :
    IsInteriorSimple S = ∀ I : InteriorIdeal S, (I : Set S) = Set.univ := rfl

@[simp, grind =] theorem isInteriorSimple_iff {S : Type*} [Semigroup S] :
    IsInteriorSimple S ↔ ∀ I : InteriorIdeal S, (I : Set S) = Set.univ := Iff.rfl

section UnpointedSimple
variable {S : Type*} [Semigroup S]

/-- Equivalences characterizing interior-simple semigroups via sandwich ideals $S a S$ and
principal interior ideals $\mathrm{IN}(a)$. -/
theorem isInteriorSimple_tfae :
    List.TFAE [
      IsInteriorSimple S,
      ∀ a : S, Set.univ * ({a} : Set S) * Set.univ = Set.univ,
      ∀ a : S, (principalInteriorIdeal a : Set S) = Set.univ
    ] := by
  tfae_have 1 → 2 := fun h a ↦ by
    simpa only [coe_sandwichInteriorIdeal] using h (sandwichInteriorIdeal a)
  tfae_have 2 → 3 := fun h a ↦ by
    refine Set.eq_univ_of_univ_subset ?_
    rw [← h a]
    exact sandwichInteriorIdeal_le_principalInteriorIdeal a
  tfae_have 3 → 1 := fun h I ↦ by
    obtain ⟨a, ha⟩ := I.nonempty
    refine Set.eq_univ_of_univ_subset ?_
    rw [← h a]
    exact principalInteriorIdeal_le_iff.mpr ha
  tfae_finish

/-- $S$ is interior-simple if and only if $S a S = S$ for every $a \in S$. -/
theorem isInteriorSimple_iff_forall_univ_mul_singleton_mul_univ_eq_univ :
    IsInteriorSimple S ↔ ∀ a : S, Set.univ * ({a} : Set S) * Set.univ = Set.univ :=
  isInteriorSimple_tfae.out 1 2

/-- $S$ is interior-simple if and only if $\mathrm{IN}(a) = S$ for every $a \in S$. -/
theorem isInteriorSimple_iff_forall_principalInteriorIdeal_eq_univ :
    IsInteriorSimple S ↔ ∀ a : S, (principalInteriorIdeal a : Set S) = Set.univ :=
  isInteriorSimple_tfae.out 1 3

/-- Every group is interior-simple. -/
theorem Group.isInteriorSimple {G : Type*} [Group G] : IsInteriorSimple G := fun I ↦ by
  obtain ⟨a, ha⟩ := I.nonempty
  refine Set.eq_univ_iff_forall.mpr fun g ↦ ?_
  have hEq : (g * a⁻¹) * a * (1 : G) = g := by simp only [mul_assoc, inv_mul_cancel, mul_one]
  rw [← hEq]
  exact I.interior_mem (g * a⁻¹) 1 ha

end UnpointedSimple

/-- A semigroup with zero $S$ is *$0$-interior-simple* if it is non-trivial and has no interior
ideals other than $\{0\}$ and $S$. -/
def IsZeroInteriorSimple (S : Type*) [SemigroupWithZero S] : Prop :=
  Nontrivial S ∧ ∀ I : InteriorIdeal S, (I : Set S) ≠ {0} → (I : Set S) = Set.univ

lemma isZeroInteriorSimple_def (S : Type*) [SemigroupWithZero S] :
    IsZeroInteriorSimple S =
      (Nontrivial S ∧ ∀ I : InteriorIdeal S, (I : Set S) ≠ {0} → (I : Set S) = Set.univ) := rfl

@[simp, grind =] theorem isZeroInteriorSimple_iff {S : Type*} [SemigroupWithZero S] :
    IsZeroInteriorSimple S ↔
      Nontrivial S ∧ ∀ I : InteriorIdeal S, (I : Set S) ≠ {0} → (I : Set S) = Set.univ :=
  Iff.rfl

section ZeroSimple
variable {S : Type*} [SemigroupWithZero S]

/-- A semigroup with zero $S$ is $0$-interior-simple if and only if $S$ is non-trivial and
$\mathrm{IN}(a) = S$ for every non-zero $a \in S$. -/
theorem isZeroInteriorSimple_iff_forall_ne_zero_principalInteriorIdeal_eq_top :
    IsZeroInteriorSimple S ↔
      Nontrivial S ∧ ∀ a : S, a ≠ 0 → (principalInteriorIdeal a : Set S) = Set.univ := by
  refine ⟨fun ⟨hnt, h⟩ ↦ ⟨hnt, fun a ha ↦ h (principalInteriorIdeal a) fun h0 ↦ ha ?_⟩,
    fun ⟨hnt, h⟩ ↦ ⟨hnt, fun I hne ↦ ?_⟩⟩
  · have hmem : a ∈ ({0} : Set S) := h0 ▸ self_mem_principalInteriorIdeal a
    exact Set.mem_singleton_iff.mp hmem
  · have hex : ∃ a ∈ I, a ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hne
      ext x
      refine ⟨fun hx ↦ hnone x hx, fun hx ↦ ?_⟩
      obtain ⟨y, hy⟩ := I.nonempty
      have hy0 : y = 0 := hnone y hy
      rw [Set.mem_singleton_iff.mp hx, ← hy0]
      exact hy
    obtain ⟨a, haI, ha0⟩ := hex
    refine Set.eq_univ_of_univ_subset ?_
    rw [← h a ha0]
    exact principalInteriorIdeal_le_iff.mpr haI

/-- A semigroup with zero $S$ is $0$-interior-simple with $S^2 \ne \{0\}$ if and only if $S$ is
non-trivial and $S a S = S$ for every non-zero $a \in S$. -/
theorem isZeroInteriorSimple_and_sq_ne_zero_iff_forall_ne_zero_sandwich_eq_top :
    (IsZeroInteriorSimple S ∧ Set.univ * Set.univ ≠ ({0} : Set S)) ↔
      Nontrivial S ∧ ∀ a : S, a ≠ 0 → Set.univ * ({a} : Set S) * Set.univ = Set.univ := by
  refine ⟨fun ⟨⟨hnt, h⟩, hsq⟩ ↦ ⟨hnt, fun a ha ↦ ?_⟩, fun ⟨hnt, h⟩ ↦ ⟨⟨hnt, fun I hne ↦ ?_⟩, ?_⟩⟩
  · have hS2 : (Set.univ * Set.univ : Set S) = Set.univ := by
      let S2 : InteriorIdeal S :=
        { carrier := Set.univ * Set.univ
          nonempty' := ⟨0 * 0, Set.mul_mem_mul trivial trivial⟩
          mul_mem' := fun {_ _} hx hy ↦ by
            obtain ⟨x₁, _, x₂, _, rfl⟩ := Set.mem_mul.mp hx
            obtain ⟨y₁, _, y₂, _, rfl⟩ := Set.mem_mul.mp hy
            exact Set.mem_mul.mpr ⟨x₁ * x₂ * y₁, trivial, y₂, trivial, by simp only [mul_assoc]⟩
          interior_mem' := fun s₁ {_} s₂ hx ↦ by
            obtain ⟨x₁, _, x₂, _, rfl⟩ := Set.mem_mul.mp hx
            exact Set.mem_mul.mpr ⟨s₁ * x₁, trivial, x₂ * s₂, trivial, by simp only [mul_assoc]⟩ }
      exact h S2 hsq
    have hsnd_ne : (sandwichInteriorIdeal a : Set S) ≠ {0} := by
      intro h0
      let J : InteriorIdeal S :=
        { carrier := {x : S | ∀ s₁ s₂ : S, s₁ * x * s₂ = 0}
          nonempty' := ⟨0, fun s₁ s₂ ↦ by simp only [mul_zero, zero_mul]⟩
          mul_mem' := fun {x y} hx hy s₁ s₂ ↦ by
            have hEq : s₁ * (x * y) * s₂ = s₁ * x * (y * s₂) := by simp only [mul_assoc]
            rw [hEq]
            exact hx s₁ (y * s₂)
          interior_mem' := fun u {x} v hx s₁ s₂ ↦ by
            have hEq : s₁ * (u * x * v) * s₂ = (s₁ * u) * x * (v * s₂) := by
              simp only [mul_assoc]
            rw [hEq]
            exact hx (s₁ * u) (v * s₂) }
      have haJ : a ∈ J := fun s₁ s₂ ↦ by
        have hmem : s₁ * a * s₂ ∈ ({0} : Set S) := by
          rw [← h0, SetLike.mem_coe, mem_sandwichInteriorIdeal]
          exact ⟨s₁, s₂, rfl⟩
        exact Set.mem_singleton_iff.mp hmem
      have hJne : (J : Set S) ≠ {0} := fun hJ0 ↦
        ha (Set.mem_singleton_iff.mp (hJ0 ▸ haJ))
      have hJuniv : (J : Set S) = Set.univ := h J hJne
      have hzero : ∀ z : S, z = 0 := fun z ↦ by
        obtain ⟨x, _, y, _, hxy⟩ := Set.mem_mul.mp (hS2 ▸ Set.mem_univ z)
        obtain ⟨u, _, v, _, huv⟩ := Set.mem_mul.mp (hS2 ▸ Set.mem_univ x)
        have hvJ : v ∈ J := SetLike.mem_coe.mp (hJuniv ▸ Set.mem_univ v)
        have hmul0 : u * v * y = 0 := hvJ u y
        rw [← hxy, ← huv]
        exact hmul0
      obtain ⟨p, q, hpq⟩ := hnt.exists_pair_ne
      exact hpq ((hzero p).trans (hzero q).symm)
    simpa only [coe_sandwichInteriorIdeal] using h (sandwichInteriorIdeal a) hsnd_ne
  · have hex : ∃ a ∈ I, a ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hne
      ext x
      refine ⟨fun hx ↦ hnone x hx, fun hx ↦ ?_⟩
      obtain ⟨y, hy⟩ := I.nonempty
      rw [Set.mem_singleton_iff.mp hx, ← hnone y hy]
      exact hy
    obtain ⟨a, haI, ha0⟩ := hex
    refine Set.eq_univ_of_univ_subset ?_
    rw [← h a ha0]
    exact (sandwichInteriorIdeal_le_of_mem haI : sandwichInteriorIdeal a ≤ I)
  · obtain ⟨a, ha0⟩ := exists_ne (0 : S)
    have haMem : a ∈ Set.univ * ({a} : Set S) * Set.univ := (h a ha0).symm ▸ Set.mem_univ a
    obtain ⟨s₁, s₂, hs⟩ := mem_univ_mul_singleton_mul_univ_iff.mp haMem
    intro h0
    have hmem : a ∈ ({0} : Set S) := by
      rw [← h0, ← hs]
      exact Set.mem_mul.mpr ⟨s₁ * a, trivial, s₂, trivial, rfl⟩
    exact ha0 (Set.mem_singleton_iff.mp hmem)

end ZeroSimple

namespace ZeroTwoSemigroup

instance instZero : Zero ZeroTwoSemigroup := ⟨.zero⟩

instance instSemigroupWithZero : SemigroupWithZero ZeroTwoSemigroup :=
  { ZeroTwoSemigroup.instSemigroup with
    zero_mul := fun _ ↦ rfl
    mul_zero := fun _ ↦ rfl }

/-- `ZeroTwoSemigroup` is $0$-interior-simple. -/
theorem isZeroInteriorSimple : IsZeroInteriorSimple ZeroTwoSemigroup := by
  refine ⟨⟨⟨.zero, .one, ZeroTwoSemigroup.noConfusion⟩⟩, fun I hne ↦ ?_⟩
  obtain ⟨x, hx⟩ := I.nonempty
  have hzero : (0 : ZeroTwoSemigroup) ∈ I := by
    have hxx : x * x ∈ I := mul_mem hx hx
    have heq : x * x = 0 := rfl
    exact heq ▸ hxx
  have hone : ZeroTwoSemigroup.one ∈ I := by
    by_contra hno
    apply hne
    ext y
    cases y
    · exact ⟨fun _ ↦ rfl, fun _ ↦ hzero⟩
    · exact ⟨fun h ↦ (hno h).elim, fun h ↦ ZeroTwoSemigroup.noConfusion h⟩
  ext y
  cases y
  · exact ⟨fun _ ↦ trivial, fun _ ↦ hzero⟩
  · exact ⟨fun _ ↦ trivial, fun _ ↦ hone⟩

/-- On `ZeroTwoSemigroup`, $S \cdot 1 \cdot S = \{0\} \ne S$, witnessing that $(1) \Rightarrow (2)$
in the $0$-interior-simple characterization requires $S^2 \ne \{0\}$. -/
theorem not_forall_ne_zero_sandwich_eq_top :
    ¬ ∀ a : ZeroTwoSemigroup, a ≠ 0 →
        Set.univ * ({a} : Set ZeroTwoSemigroup) * Set.univ = Set.univ := by
  intro h
  have hone : (ZeroTwoSemigroup.one : ZeroTwoSemigroup) ≠ 0 := ZeroTwoSemigroup.noConfusion
  have hmem : ZeroTwoSemigroup.one ∈
      Set.univ * ({ZeroTwoSemigroup.one} : Set ZeroTwoSemigroup) * Set.univ :=
    (h .one hone).symm ▸ Set.mem_univ _
  obtain ⟨s₁, s₂, hs⟩ := mem_univ_mul_singleton_mul_univ_iff.mp hmem
  have h0 : s₁ * ZeroTwoSemigroup.one * s₂ = .zero := rfl
  exact ZeroTwoSemigroup.noConfusion (h0.symm.trans hs)

end ZeroTwoSemigroup
end InteriorSimple

/-! ### 5. Spectral Properties and Total Ordering of Interior Ideals -/

section SpectralAndOrder
variable {S : Type*} [Semigroup S]

namespace InteriorIdeal

/-- Every strongly irreducible semiprime interior ideal of a semigroup $S$ is strongly prime. -/
theorem IsStronglyIrreducible.isStronglyPrime {I : InteriorIdeal S}
    (h1 : I.IsStronglyIrreducible) (h2 : I.IsSemiprime) : I.IsStronglyPrime := by
  intro I₁ I₂ hsub
  have hmul : (inter I₁ I₂ : Set S) * (inter I₁ I₂ : Set S) ⊆ I :=
    (Set.subset_inter (Set.mul_subset_mul Set.inter_subset_left Set.inter_subset_right)
      (Set.mul_subset_mul Set.inter_subset_right Set.inter_subset_left)).trans hsub
  exact h1 I₁ I₂ (h2 (inter I₁ I₂) hmul)

/-- Separation theorem: if $I$ is an interior ideal and $a \notin I$, there exists an irreducible
interior ideal $B \ge I$ with $a \notin B$. -/
theorem exists_isIrreducible_le_notMem {I : InteriorIdeal S} {a : S} (ha : a ∉ I) :
    ∃ B : InteriorIdeal S, B.IsIrreducible ∧ I ≤ B ∧ a ∉ B := by
  let 𝒜 : Set (InteriorIdeal S) := {J | a ∉ J}
  have hchain : ∀ c ⊆ 𝒜, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ 𝒜, ∀ z ∈ c, z ≤ ub := by
    intro c hc𝒜 hchain y hy
    let ub : InteriorIdeal S :=
      { carrier := ⋃ J ∈ c, (J : Set S)
        nonempty' := let ⟨w, hw⟩ := y.nonempty; ⟨w, Set.mem_biUnion hy hw⟩
        mul_mem' := fun {u v} hu hv ↦ by
          obtain ⟨J₁, hJ₁, hu₁⟩ := Set.mem_iUnion₂.mp hu
          obtain ⟨J₂, hJ₂, hv₂⟩ := Set.mem_iUnion₂.mp hv
          rcases hchain.total hJ₁ hJ₂ with h12 | h21
          · exact Set.mem_biUnion hJ₂ (mul_mem (h12 hu₁) hv₂)
          · exact Set.mem_biUnion hJ₁ (mul_mem hu₁ (h21 hv₂))
        interior_mem' := fun s₁ {u} s₂ hu ↦ by
          obtain ⟨J, hJ, huJ⟩ := Set.mem_iUnion₂.mp hu
          exact Set.mem_biUnion hJ (J.interior_mem s₁ s₂ huJ) }
    refine ⟨ub, fun haub ↦ ?_, fun z hz x hx ↦ Set.mem_biUnion hz hx⟩
    obtain ⟨J, hJ, haJ⟩ := Set.mem_iUnion₂.mp haub
    exact hc𝒜 hJ haJ
  obtain ⟨B, hIB, hBa, hmax⟩ := zorn_le_nonempty₀ 𝒜 hchain I ha
  refine ⟨B, fun C D hCD ↦ ?_, hIB, hBa⟩
  have hBC : B ≤ C := hCD.symm.subset.trans Set.inter_subset_left
  have hBD : B ≤ D := hCD.symm.subset.trans Set.inter_subset_right
  by_cases haC : a ∈ C
  · by_cases haD : a ∈ D
    · exact (hBa (hCD.subset ⟨haC, haD⟩)).elim
    · exact Or.inr (le_antisymm (hmax haD hBD) hBD)
  · exact Or.inl (le_antisymm (hmax haC hBC) hBC)

end InteriorIdeal

private def mulInteriorOfIsRegular (hS : Semigroup.IsRegular S) (I₁ I₂ : InteriorIdeal S) :
    InteriorIdeal S where
  carrier := (I₁ : Set S) * (I₂ : Set S)
  nonempty' := let ⟨x, hx⟩ := I₁.nonempty; let ⟨y, hy⟩ := I₂.nonempty
    ⟨x * y, Set.mul_mem_mul hx hy⟩
  mul_mem' {_ _} hx hy := by
    obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := Set.mem_mul.mp hx
    obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := Set.mem_mul.mp hy
    have hb : b₁ * a₂ * b₂ ∈ I₂ :=
      (I₂.toTwoSidedIdealOfIsRegular hS).mul_left_mem (b₁ * a₂) hb₂
    exact Set.mem_mul.mpr ⟨a₁, ha₁, b₁ * a₂ * b₂, hb, by simp only [mul_assoc]⟩
  interior_mem' s₁ {_} s₂ hx := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hx
    exact Set.mem_mul.mpr
      ⟨s₁ * a, (I₁.toTwoSidedIdealOfIsRegular hS).mul_left_mem s₁ ha,
        b * s₂, (I₂.toTwoSidedIdealOfIsRegular hS).mul_right_mem hb s₂, by simp only [mul_assoc]⟩

/-- Equivalences in a regular semigroup $S$ relating idempotency of interior ideals, commutativity
of intersections and products, semiprimeness, and irreducible-semiprime decompositions. -/
theorem isRegular_interiorIdeal_idempotent_tfae (hS : Semigroup.IsRegular S) :
    List.TFAE [
      ∀ I : InteriorIdeal S, (I : Set S) * (I : Set S) = (I : Set S),
      ∀ I₁ I₂ : InteriorIdeal S,
        (I₁ : Set S) ∩ (I₂ : Set S) = ((I₁ : Set S) * (I₂ : Set S)) ∩ ((I₂ : Set S) * (I₁ : Set S)),
      ∀ I : InteriorIdeal S, I.IsSemiprime,
      ∀ I : InteriorIdeal S, (I : Set S) ≠ Set.univ →
        (I : Set S) =
          ⋂ J ∈ {J : InteriorIdeal S | J.IsIrreducible ∧ J.IsSemiprime ∧ I ≤ J}, (J : Set S)
    ] := by
  tfae_have 1 → 2 := fun h1 I₁ I₂ ↦ by
    refine Set.Subset.antisymm ?_ ?_
    · calc
        (I₁ : Set S) ∩ (I₂ : Set S) = (InteriorIdeal.inter I₁ I₂ : Set S) := rfl
        _ = (InteriorIdeal.inter I₁ I₂ : Set S) * (InteriorIdeal.inter I₁ I₂ : Set S) :=
          (h1 (InteriorIdeal.inter I₁ I₂)).symm
        _ ⊆ ((I₁ : Set S) * (I₂ : Set S)) ∩ ((I₂ : Set S) * (I₁ : Set S)) :=
          Set.subset_inter
            (Set.mul_subset_mul Set.inter_subset_left Set.inter_subset_right)
            (Set.mul_subset_mul Set.inter_subset_right Set.inter_subset_left)
    · let K := (mulInteriorOfIsRegular hS I₁ I₂).inter (mulInteriorOfIsRegular hS I₂ I₁)
      have hKmul : (K : Set S) = (K : Set S) * (K : Set S) := (h1 K).symm
      refine Set.Subset.trans (le_of_eq hKmul) (Set.subset_inter ?_ ?_)
      · intro _ hz
        obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hz
        obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := Set.mem_mul.mp hx.2
        obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := Set.mem_mul.mp hy.1
        have hmem : (a₁ * b₁) * (a₂ * b₂) = a₁ * (b₁ * a₂) * b₂ := by simp only [mul_assoc]
        exact I₁.univ_mul_mul_univ_subset
          (hmem ▸ mem_univ_mul_mul_univ_iff.mpr ⟨a₁, b₁ * a₂, mul_mem hb₁ ha₂, b₂, rfl⟩)
      · intro _ hz
        obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hz
        obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := Set.mem_mul.mp hx.1
        obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := Set.mem_mul.mp hy.2
        have hmem : (a₁ * b₁) * (a₂ * b₂) = a₁ * (b₁ * a₂) * b₂ := by simp only [mul_assoc]
        exact I₂.univ_mul_mul_univ_subset
          (hmem ▸ mem_univ_mul_mul_univ_iff.mpr ⟨a₁, b₁ * a₂, mul_mem hb₁ ha₂, b₂, rfl⟩)
  tfae_have 2 → 3 := fun h2 I A hA ↦ by
    have hAA : (A : Set S) = (A : Set S) * (A : Set S) := by
      simpa only [Set.inter_self] using h2 A A
    intro x hx
    exact hA (hAA ▸ hx)
  tfae_have 3 → 4 := fun h3 I _ ↦ by
    refine Set.Subset.antisymm (Set.subset_iInter₂ fun J ⟨_, _, hIJ⟩ ↦ hIJ) fun a ha ↦ ?_
    by_contra haI
    obtain ⟨B, hBirr, hIB, haB⟩ := InteriorIdeal.exists_isIrreducible_le_notMem haI
    exact haB (Set.mem_iInter₂.mp ha B ⟨hBirr, h3 B, hIB⟩)
  tfae_have 4 → 1 := fun h4 I ↦ by
    refine Set.Subset.antisymm (Set.mul_subset_iff.mpr fun _ ha _ hb ↦ mul_mem ha hb) ?_
    by_cases hI2 : (I : Set S) * (I : Set S) = Set.univ
    · rw [hI2]
      exact Set.subset_univ _
    · let I2 := mulInteriorOfIsRegular hS I I
      have hI2eq : (I2 : Set S) =
          ⋂ J ∈ {J : InteriorIdeal S | J.IsIrreducible ∧ J.IsSemiprime ∧ I2 ≤ J},
            (J : Set S) := h4 I2 hI2
      change (I : Set S) ⊆ (I2 : Set S)
      rw [hI2eq]
      exact Set.subset_iInter₂ fun J ⟨_, hJsemi, hI2J⟩ ↦ hJsemi I hI2J
  tfae_finish

/-- In a regular semigroup $S$, every interior ideal is idempotent. -/
theorem IsRegular.interiorIdeal_mul_self_eq (hS : Semigroup.IsRegular S) (I : InteriorIdeal S) :
    (I : Set S) * (I : Set S) = (I : Set S) := by
  refine Set.Subset.antisymm (Set.mul_subset_iff.mpr fun _ ha _ hb ↦ mul_mem ha hb) fun a ha ↦ ?_
  obtain ⟨x, hx⟩ := hS a
  exact Set.mem_mul.mpr
    ⟨a * x, (I.toTwoSidedIdealOfIsRegular hS).mul_right_mem ha x, a, ha, hx.eq⟩

/-- In a regular semigroup $S$, universal idempotency of interior ideals is equivalent to
$I_1 \cap I_2 = (I_1 I_2) \cap (I_2 I_1)$ for all interior ideals $I_1, I_2$. -/
theorem forall_interiorIdeal_mul_self_eq_iff_inter_eq_mul_of_isRegular
    (hS : Semigroup.IsRegular S) :
    (∀ I : InteriorIdeal S, (I : Set S) * (I : Set S) = (I : Set S)) ↔
      ∀ I₁ I₂ : InteriorIdeal S,
        (I₁ : Set S) ∩ (I₂ : Set S) =
          ((I₁ : Set S) * (I₂ : Set S)) ∩ ((I₂ : Set S) * (I₁ : Set S)) :=
  (isRegular_interiorIdeal_idempotent_tfae hS).out 1 2

/-- In a regular semigroup $S$, universal idempotency of interior ideals is equivalent to every
interior ideal being semiprime. -/
theorem forall_interiorIdeal_mul_self_eq_iff_isSemiprime_of_isRegular (hS : Semigroup.IsRegular S) :
    (∀ I : InteriorIdeal S, (I : Set S) * (I : Set S) = (I : Set S)) ↔
      ∀ I : InteriorIdeal S, I.IsSemiprime :=
  (isRegular_interiorIdeal_idempotent_tfae hS).out 1 3

/-- In a regular semigroup $S$, universal idempotency of interior ideals is equivalent to every
proper interior ideal being the intersection of irreducible semiprime interior ideals containing
it. -/
theorem forall_interiorIdeal_mul_self_eq_iff_eq_biInter_irreducible_semiprime_of_isRegular
    (hS : Semigroup.IsRegular S) :
    (∀ I : InteriorIdeal S, (I : Set S) * (I : Set S) = (I : Set S)) ↔
      ∀ I : InteriorIdeal S, (I : Set S) ≠ Set.univ →
        (I : Set S) =
          ⋂ J ∈ {J : InteriorIdeal S | J.IsIrreducible ∧ J.IsSemiprime ∧ I ≤ J}, (J : Set S) :=
  (isRegular_interiorIdeal_idempotent_tfae hS).out 1 4

/-- Equivalences characterizing semigroups whose interior ideals are totally ordered under
inclusion. -/
theorem interiorIdeal_total_tfae :
    List.TFAE [
      ∀ I₁ I₂ : InteriorIdeal S, I₁ ≤ I₂ ∨ I₂ ≤ I₁,
      ∀ I : InteriorIdeal S, I.IsStronglyIrreducible,
      ∀ I : InteriorIdeal S, I.IsIrreducible
    ] := by
  tfae_have 1 → 2 := fun h I I₁ I₂ hsub ↦ by
    rcases h I₁ I₂ with h₁₂ | h₂₁
    · exact Or.inl (fun _ hx ↦ hsub ⟨hx, h₁₂ hx⟩)
    · exact Or.inr (fun _ hx ↦ hsub ⟨h₂₁ hx, hx⟩)
  tfae_have 2 → 3 := fun h I ↦ (h I).isIrreducible
  tfae_have 3 → 1 := fun h I₁ I₂ ↦ by
    let I := InteriorIdeal.inter I₁ I₂
    rcases h I I₁ I₂ rfl with h₁ | h₂
    · exact Or.inl (fun x hx ↦ (h₁ ▸ hx).2)
    · exact Or.inr (fun x hx ↦ (h₂ ▸ hx).1)
  tfae_finish

/-- The interior ideals of $S$ are totally ordered under inclusion if and only if every interior
ideal is strongly irreducible. -/
theorem interiorIdeal_total_iff_forall_isStronglyIrreducible :
    (∀ I₁ I₂ : InteriorIdeal S, I₁ ≤ I₂ ∨ I₂ ≤ I₁) ↔
      ∀ I : InteriorIdeal S, I.IsStronglyIrreducible :=
  interiorIdeal_total_tfae.out 1 2

/-- The interior ideals of $S$ are totally ordered under inclusion if and only if every interior
ideal is irreducible. -/
theorem interiorIdeal_total_iff_forall_isIrreducible :
    (∀ I₁ I₂ : InteriorIdeal S, I₁ ≤ I₂ ∨ I₂ ≤ I₁) ↔
      ∀ I : InteriorIdeal S, I.IsIrreducible :=
  interiorIdeal_total_tfae.out 1 3

/-- Every interior ideal of $S$ is strongly irreducible if and only if every interior ideal of $S$
is irreducible. -/
theorem forall_isStronglyIrreducible_iff_forall_isIrreducible :
    (∀ I : InteriorIdeal S, I.IsStronglyIrreducible) ↔
      ∀ I : InteriorIdeal S, I.IsIrreducible :=
  interiorIdeal_total_tfae.out 2 3

end SpectralAndOrder

end Papers.arxiv_2202_08484
