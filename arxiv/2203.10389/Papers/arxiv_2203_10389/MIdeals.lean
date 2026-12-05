module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susmita Mallick, "On m-quasi-ideals in
   m-regular ordered semigroups", arXiv:2203.10389v1, https://arxiv.org/abs/2203.10389. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.OrderedSemigroup.IdealHierarchy
public import Mathlib.Data.Fintype.Lattice

/-!
# Section 1–2: Preliminaries and `m`-Left / `m`-Right / `m`-Two-Sided Ideals

Formalization of Sections 1 and 2 of Susmita Mallick, *"On m-quasi-ideals in m-regular ordered
semigroups"* (`arXiv:2203.10389v1`):
- Downward-closure calculus (`lem_1_1_subset`, `lem_1_1_idem`, `lem_1_1_mono`,
  `lem_1_1_inter_subset`, `lem_1_1_union`, `lem_1_1_mul_subset`, `lem_1_1_mul_idem`).
- Generalized `m`-left ideals (`IsMLeftIdeal`), `m`-right ideals (`IsMRightIdeal`), and
  `m`-two-sided ideals (`IsMTwoSidedIdeal`), hierarchy and monotonicity
  (`isLeftSemigroupIdeal_isMLeftIdeal`, `IsMLeftIdeal.of_le`, `isMLeftIdeal_iInter`,
  `isMLeftIdeal_iInter_fin`).
- Generated `m`-left and `m`-right ideals (`mLeftIdealGen`, `mRightIdealGen`), explicit formula
  `(K)_{m-l} = downClosure (K ∪ A^m * K)` for subsemigroups `K`, principal `m`-left/right ideals,
  and containment inside classical generated ideals.
- `m`-left-simple and `m`-right-simple ordered semigroups (`IsMLeftSimple`, `IsMRightSimple`) and
  their principal characterizations `A = downClosure (A^m * {x})` and
  `A = downClosure ({x} * A^m)`.

## Source correspondence

- `main.tex` (`arXiv:2203.10389v1`, Section 1–2):
  - Lemma 1.1: `lem_1_1_subset`, `lem_1_1_idem`, `lem_1_1_mono`,
    `lem_1_1_inter_subset`, `lem_1_1_union`, `lem_1_1_mul_subset`, `lem_1_1_mul_idem`.
  - Definition 2.1: `IsMLeftIdeal`, `IsMRightIdeal`, `IsMTwoSidedIdeal`.
  - Proposition 2.2: `isLeftSemigroupIdeal_isMLeftIdeal`,
    `isRightSemigroupIdeal_isMRightIdeal`, `isSemigroupIdeal_isMTwoSidedIdeal`,
    `IsMLeftIdeal.of_le`, `IsMRightIdeal.of_le`, `IsMTwoSidedIdeal.of_le`,
    `isMLeftIdeal_iInter`, `isMRightIdeal_iInter`, `isMTwoSidedIdeal_iInter`,
    `isMLeftIdeal_iInter_fin`, `isMRightIdeal_iInter_fin`.
  - Theorem 2.4: `mLeftIdealGen_eq`, `mRightIdealGen_eq`.
  - Corollary 2.5 & Definition 2.6: `mLeftIdealGen_singleton_eq`, `mRightIdealGen_singleton_eq`,
    `IsPrincipalMLeftIdeal`, `IsPrincipalMRightIdeal`.
  - Theorem 2.7: `mLeftIdealGen_subset_leftIdealGen`, `mLeftIdealGen_singleton_subset_leftIdealGen`.
  - Definition 2.8, Lemma 2.9 & Corollary 2.10: `IsMLeftSimple`, `IsMRightSimple`,
    `isMLeftSimple_iff`, `isMRightSimple_iff`, `isLeftSimple_iff_principal`,
    `isRightSimple_iff_principal`.
-/

public section

namespace Papers.arxiv_2203_10389

open PaperLib.OrderedSemigroup
open scoped Pointwise

/-! ### Section 1: Downward-Closure Calculus (Lemma 1.1) -/

section PreliminariesOrder

variable {A : Type*} [Preorder A]

/-- Part (1) of Lemma 1.1: every subset `X ⊆ A` is contained in its downward closure. -/
theorem lem_1_1_subset (X : Set A) : X ⊆ downClosure X :=
  subset_downClosure X

/-- Part (2) of Lemma 1.1: downward closure is idempotent. -/
theorem lem_1_1_idem (X : Set A) : downClosure (downClosure X) = downClosure X :=
  downClosure_idem X

/-- Part (3) of Lemma 1.1: downward closure is inclusion-monotone. -/
theorem lem_1_1_mono {X Y : Set A} (hXY : X ⊆ Y) : downClosure X ⊆ downClosure Y :=
  downClosure_mono hXY

/-- Part (4) of Lemma 1.1: downward closure of an intersection lies in the intersection of
downward closures. -/
theorem lem_1_1_inter_subset (X Y : Set A) :
    downClosure (X ∩ Y) ⊆ downClosure X ∩ downClosure Y :=
  downClosure_inter_subset_inter X Y

/-- Part (5) of Lemma 1.1: downward closure distributes over binary union. -/
theorem lem_1_1_union (X Y : Set A) : downClosure (X ∪ Y) = downClosure X ∪ downClosure Y :=
  downClosure_union X Y

end PreliminariesOrder

section PreliminariesMul

variable {A : Type*} [Semigroup A] [Preorder A] [MulLeftMono A] [MulRightMono A]

/-- Part (6) of Lemma 1.1: `(X] * (Y] ⊆ (X * Y]`. -/
theorem lem_1_1_mul_subset (X Y : Set A) :
    downClosure X * downClosure Y ⊆ downClosure (X * Y) :=
  downClosure_mul_downClosure_subset X Y

/-- Part (7) of Lemma 1.1: `((X] * (Y]] = (X * Y]`. -/
theorem lem_1_1_mul_idem (X Y : Set A) :
    downClosure (downClosure X * downClosure Y) = downClosure (X * Y) :=
  downClosure_downClosure_mul_downClosure X Y

end PreliminariesMul

/-! ### Section 2: `m`-Left, `m`-Right, and `m`-Two-Sided Ideals -/

section MIdealDefs

variable {A : Type*} [Semigroup A] [Preorder A]

/-- A subsemigroup `L ⊆ A` is an `m`-left ideal of `A` if `A^m * L ⊆ L` and `IsLowerSet L`. -/
@[expose] def IsMLeftIdeal (m : ℕ) (L : Set A) : Prop :=
  IsSubsemigroupSet L ∧ IsLowerSet L ∧ setPow (Set.univ : Set A) m * L ⊆ L

/-- Definitional formula for `IsMLeftIdeal`. -/
theorem isMLeftIdeal_def (m : ℕ) (L : Set A) :
    IsMLeftIdeal m L = (IsSubsemigroupSet L ∧ IsLowerSet L ∧ setPow (Set.univ : Set A) m * L ⊆ L) :=
  rfl

@[simp, grind =] theorem isMLeftIdeal_iff {m : ℕ} {L : Set A} :
    IsMLeftIdeal m L ↔ IsSubsemigroupSet L ∧ IsLowerSet L ∧ setPow (Set.univ : Set A) m * L ⊆ L :=
  Iff.rfl

theorem IsMLeftIdeal.isSubsemigroupSet {m : ℕ} {L : Set A} (hL : IsMLeftIdeal m L) :
    IsSubsemigroupSet L := hL.1

theorem IsMLeftIdeal.nonempty {m : ℕ} {L : Set A} (hL : IsMLeftIdeal m L) :
    L.Nonempty := hL.1.nonempty

theorem IsMLeftIdeal.isLowerSet {m : ℕ} {L : Set A} (hL : IsMLeftIdeal m L) :
    IsLowerSet L := hL.2.1

theorem IsMLeftIdeal.mul_subset {m : ℕ} {L : Set A} (hL : IsMLeftIdeal m L) :
    setPow (Set.univ : Set A) m * L ⊆ L := hL.2.2

/-- Every `m`-left ideal equals its downward closure. -/
theorem IsMLeftIdeal.downClosure_eq {m : ℕ} {L : Set A} (hL : IsMLeftIdeal m L) :
    downClosure L = L := hL.isLowerSet.downClosure_eq

/-- A subsemigroup `R ⊆ A` is an `m`-right ideal of `A` if `R * A^m ⊆ R` and `IsLowerSet R`. -/
@[expose] def IsMRightIdeal (m : ℕ) (R : Set A) : Prop :=
  IsSubsemigroupSet R ∧ IsLowerSet R ∧ R * setPow (Set.univ : Set A) m ⊆ R

/-- Definitional formula for `IsMRightIdeal`. -/
theorem isMRightIdeal_def (m : ℕ) (R : Set A) :
    IsMRightIdeal m R =
      (IsSubsemigroupSet R ∧ IsLowerSet R ∧ R * setPow (Set.univ : Set A) m ⊆ R) := rfl

@[simp, grind =] theorem isMRightIdeal_iff {m : ℕ} {R : Set A} :
    IsMRightIdeal m R ↔
      IsSubsemigroupSet R ∧ IsLowerSet R ∧ R * setPow (Set.univ : Set A) m ⊆ R := Iff.rfl

theorem IsMRightIdeal.isSubsemigroupSet {m : ℕ} {R : Set A} (hR : IsMRightIdeal m R) :
    IsSubsemigroupSet R := hR.1

theorem IsMRightIdeal.nonempty {m : ℕ} {R : Set A} (hR : IsMRightIdeal m R) :
    R.Nonempty := hR.1.nonempty

theorem IsMRightIdeal.isLowerSet {m : ℕ} {R : Set A} (hR : IsMRightIdeal m R) :
    IsLowerSet R := hR.2.1

theorem IsMRightIdeal.mul_subset {m : ℕ} {R : Set A} (hR : IsMRightIdeal m R) :
    R * setPow (Set.univ : Set A) m ⊆ R := hR.2.2

/-- Every `m`-right ideal equals its downward closure. -/
theorem IsMRightIdeal.downClosure_eq {m : ℕ} {R : Set A} (hR : IsMRightIdeal m R) :
    downClosure R = R := hR.isLowerSet.downClosure_eq

/-- A subset `I ⊆ A` is an `m`-two-sided ideal (or `m`-ideal) of `A` if it is both an `m`-left
ideal and an `m`-right ideal of `A`. -/
@[expose] def IsMTwoSidedIdeal (m : ℕ) (I : Set A) : Prop :=
  IsMLeftIdeal m I ∧ IsMRightIdeal m I

/-- Definitional formula for `IsMTwoSidedIdeal`. -/
theorem isMTwoSidedIdeal_def (m : ℕ) (I : Set A) :
    IsMTwoSidedIdeal m I = (IsMLeftIdeal m I ∧ IsMRightIdeal m I) := rfl

@[simp, grind =] theorem isMTwoSidedIdeal_iff {m : ℕ} {I : Set A} :
    IsMTwoSidedIdeal m I ↔ IsMLeftIdeal m I ∧ IsMRightIdeal m I := Iff.rfl

theorem IsMTwoSidedIdeal.isMLeftIdeal {m : ℕ} {I : Set A} (hI : IsMTwoSidedIdeal m I) :
    IsMLeftIdeal m I := hI.1

theorem IsMTwoSidedIdeal.isMRightIdeal {m : ℕ} {I : Set A} (hI : IsMTwoSidedIdeal m I) :
    IsMRightIdeal m I := hI.2

theorem IsMTwoSidedIdeal.isSubsemigroupSet {m : ℕ} {I : Set A} (hI : IsMTwoSidedIdeal m I) :
    IsSubsemigroupSet I := hI.1.isSubsemigroupSet

theorem IsMTwoSidedIdeal.nonempty {m : ℕ} {I : Set A} (hI : IsMTwoSidedIdeal m I) :
    I.Nonempty := hI.1.nonempty

theorem IsMTwoSidedIdeal.isLowerSet {m : ℕ} {I : Set A} (hI : IsMTwoSidedIdeal m I) :
    IsLowerSet I := hI.1.isLowerSet

/-- Every `m`-two-sided ideal equals its downward closure. -/
theorem IsMTwoSidedIdeal.downClosure_eq {m : ℕ} {I : Set A} (hI : IsMTwoSidedIdeal m I) :
    downClosure I = I := hI.isLowerSet.downClosure_eq

/-- In a nonempty ordered semigroup `A`, `Set.univ` is an `m`-two-sided ideal for any `m : ℕ`. -/
theorem isMTwoSidedIdeal_univ [Nonempty A] (m : ℕ) : IsMTwoSidedIdeal m (Set.univ : Set A) :=
  ⟨⟨isSubsemigroupSet_univ, isLowerSet_univ, Set.subset_univ _⟩,
   ⟨isSubsemigroupSet_univ, isLowerSet_univ, Set.subset_univ _⟩⟩

/-- Every classical left semigroup ideal is an `m`-left ideal for every `1 ≤ m`. -/
theorem isLeftSemigroupIdeal_isMLeftIdeal {L : Set A} (hL : IsLeftSemigroupIdeal L) {m : ℕ}
    (hm : 1 ≤ m) : IsMLeftIdeal m L :=
  ⟨isLeftSemigroupIdeal_isSubsemigroupSet hL, isLeftSemigroupIdeal_isLowerSet hL,
    (Set.mul_subset_mul_right (setPow_univ_anti le_rfl hm)).trans
      (isLeftSemigroupIdeal_mul_subset hL)⟩

/-- Every classical right semigroup ideal is an `m`-right ideal for every `1 ≤ m`. -/
theorem isRightSemigroupIdeal_isMRightIdeal {R : Set A} (hR : IsRightSemigroupIdeal R) {m : ℕ}
    (hm : 1 ≤ m) : IsMRightIdeal m R :=
  ⟨isRightSemigroupIdeal_isSubsemigroupSet hR, isRightSemigroupIdeal_isLowerSet hR,
    (Set.mul_subset_mul_left (setPow_univ_anti le_rfl hm)).trans
      (isRightSemigroupIdeal_mul_subset hR)⟩

/-- Every classical two-sided semigroup ideal is an `m`-two-sided ideal for every `1 ≤ m`. -/
theorem isSemigroupIdeal_isMTwoSidedIdeal {I : Set A} (hI : IsSemigroupIdeal I) {m : ℕ}
    (hm : 1 ≤ m) : IsMTwoSidedIdeal m I :=
  ⟨isLeftSemigroupIdeal_isMLeftIdeal (isSemigroupIdeal_isLeftSemigroupIdeal hI) hm,
   isRightSemigroupIdeal_isMRightIdeal (isSemigroupIdeal_isRightSemigroupIdeal hI) hm⟩

/-- Every `m`-left ideal is an `n`-left ideal for all `1 ≤ m ≤ n`. -/
theorem IsMLeftIdeal.of_le {m n : ℕ} {L : Set A} (hL : IsMLeftIdeal m L)
    (hm : 1 ≤ m) (hmn : m ≤ n) : IsMLeftIdeal n L :=
  ⟨hL.isSubsemigroupSet, hL.isLowerSet,
    (Set.mul_subset_mul_right (setPow_univ_anti hm hmn)).trans hL.mul_subset⟩

/-- Every `m`-right ideal is an `n`-right ideal for all `1 ≤ m ≤ n`. -/
theorem IsMRightIdeal.of_le {m n : ℕ} {R : Set A} (hR : IsMRightIdeal m R)
    (hm : 1 ≤ m) (hmn : m ≤ n) : IsMRightIdeal n R :=
  ⟨hR.isSubsemigroupSet, hR.isLowerSet,
    (Set.mul_subset_mul_left (setPow_univ_anti hm hmn)).trans hR.mul_subset⟩

/-- Every `m`-two-sided ideal is an `n`-two-sided ideal for all `1 ≤ m ≤ n`. -/
theorem IsMTwoSidedIdeal.of_le {m n : ℕ} {I : Set A} (hI : IsMTwoSidedIdeal m I)
    (hm : 1 ≤ m) (hmn : m ≤ n) : IsMTwoSidedIdeal n I :=
  ⟨hI.1.of_le hm hmn, hI.2.of_le hm hmn⟩

/-- Any nonempty intersection of `m`-left ideals is an `m`-left ideal. -/
theorem isMLeftIdeal_iInter {ι : Sort*} {m : ℕ} {L : ι → Set A}
    (hL : ∀ i, IsMLeftIdeal m (L i)) (hne : (⋂ i, L i).Nonempty) :
    IsMLeftIdeal m (⋂ i, L i) :=
  ⟨isSubsemigroupSet_iInter (fun i ↦ (hL i).isSubsemigroupSet) hne,
    isLowerSet_iInter fun i ↦ (hL i).isLowerSet,
    Set.mul_subset_iff.mpr fun _ ha _ hy ↦ Set.mem_iInter.mpr fun i ↦
      (hL i).mul_subset (Set.mul_mem_mul ha (Set.mem_iInter.mp hy i))⟩

/-- Any nonempty intersection of `m`-right ideals is an `m`-right ideal. -/
theorem isMRightIdeal_iInter {ι : Sort*} {m : ℕ} {R : ι → Set A}
    (hR : ∀ i, IsMRightIdeal m (R i)) (hne : (⋂ i, R i).Nonempty) :
    IsMRightIdeal m (⋂ i, R i) :=
  ⟨isSubsemigroupSet_iInter (fun i ↦ (hR i).isSubsemigroupSet) hne,
    isLowerSet_iInter fun i ↦ (hR i).isLowerSet,
    Set.mul_subset_iff.mpr fun _ hy _ ha ↦ Set.mem_iInter.mpr fun i ↦
      (hR i).mul_subset (Set.mul_mem_mul (Set.mem_iInter.mp hy i) ha)⟩

/-- Any nonempty intersection of `m`-two-sided ideals is an `m`-two-sided ideal. -/
theorem isMTwoSidedIdeal_iInter {ι : Sort*} {m : ℕ} {I : ι → Set A}
    (hI : ∀ i, IsMTwoSidedIdeal m (I i)) (hne : (⋂ i, I i).Nonempty) :
    IsMTwoSidedIdeal m (⋂ i, I i) :=
  ⟨isMLeftIdeal_iInter (fun i ↦ (hI i).1) hne, isMRightIdeal_iInter (fun i ↦ (hI i).2) hne⟩

/-- Any nonempty finite family of `m_i`-left ideals (`1 ≤ m_i`) intersects in a
`Finset.univ.sup m`-left ideal with `1 ≤ Finset.univ.sup m`. -/
theorem isMLeftIdeal_iInter_fin {ι : Type*} [Fintype ι] [Nonempty ι] {m : ι → ℕ}
    {L : ι → Set A} (hm : ∀ i, 1 ≤ m i) (hL : ∀ i, IsMLeftIdeal (m i) (L i))
    (hne : (⋂ i, L i).Nonempty) :
    1 ≤ Finset.univ.sup m ∧ IsMLeftIdeal (Finset.univ.sup m) (⋂ i, L i) :=
  ⟨(hm (Classical.arbitrary ι)).trans (Finset.le_sup (f := m) (Finset.mem_univ _)),
    isMLeftIdeal_iInter
      (fun i ↦ (hL i).of_le (hm i) (Finset.le_sup (f := m) (Finset.mem_univ i))) hne⟩

/-- Any nonempty finite family of `m_i`-right ideals (`1 ≤ m_i`) intersects in a
`Finset.univ.sup m`-right ideal with `1 ≤ Finset.univ.sup m`. -/
theorem isMRightIdeal_iInter_fin {ι : Type*} [Fintype ι] [Nonempty ι] {m : ι → ℕ}
    {R : ι → Set A} (hm : ∀ i, 1 ≤ m i) (hR : ∀ i, IsMRightIdeal (m i) (R i))
    (hne : (⋂ i, R i).Nonempty) :
    1 ≤ Finset.univ.sup m ∧ IsMRightIdeal (Finset.univ.sup m) (⋂ i, R i) :=
  ⟨(hm (Classical.arbitrary ι)).trans (Finset.le_sup (f := m) (Finset.mem_univ _)),
    isMRightIdeal_iInter
      (fun i ↦ (hR i).of_le (hm i) (Finset.le_sup (f := m) (Finset.mem_univ i))) hne⟩

end MIdealDefs

/-! ### Generated `m`-Left and `m`-Right Ideals (Theorem 2.4 – Theorem 2.7) -/

section GeneratedMIdeals

variable {A : Type*} [Semigroup A] [Preorder A]

/-- The `m`-left ideal of `A` generated by a subset `X ⊆ A`. -/
@[expose] def mLeftIdealGen (m : ℕ) (X : Set A) : Set A :=
  ⋂₀ {L : Set A | IsMLeftIdeal m L ∧ X ⊆ L}

/-- Definitional formula for `mLeftIdealGen`. -/
theorem mLeftIdealGen_def (m : ℕ) (X : Set A) :
    mLeftIdealGen m X = ⋂₀ {L : Set A | IsMLeftIdeal m L ∧ X ⊆ L} := rfl

/-- Every subset `X ⊆ A` is contained in `mLeftIdealGen m X`. -/
theorem subset_mLeftIdealGen (m : ℕ) (X : Set A) : X ⊆ mLeftIdealGen m X :=
  fun _ hx _ hL ↦ hL.2 hx

/-- Minimality of `mLeftIdealGen m X` among `m`-left ideals containing `X`. -/
theorem mLeftIdealGen_minimal {m : ℕ} {X L : Set A} (hL : IsMLeftIdeal m L) (hXL : X ⊆ L) :
    mLeftIdealGen m X ⊆ L :=
  Set.sInter_subset_of_mem ⟨hL, hXL⟩

/-- For any nonempty subset `X ⊆ A`, `mLeftIdealGen m X` is an `m`-left ideal of `A`. -/
theorem isMLeftIdeal_mLeftIdealGen {m : ℕ} {X : Set A} (hX : X.Nonempty) :
    IsMLeftIdeal m (mLeftIdealGen m X) := by
  have hsub : IsSubsemigroupSet (mLeftIdealGen m X) := by
    refine ⟨hX.mono (subset_mLeftIdealGen m X), Set.mul_subset_iff.mpr fun _ hx _ hy L hL ↦ ?_⟩
    exact hL.1.isSubsemigroupSet.mul_mem (hx L hL) (hy L hL)
  refine ⟨hsub, isLowerSet_sInter fun _ hL ↦ hL.1.isLowerSet, ?_⟩
  refine Set.mul_subset_iff.mpr fun _ ha _ hy L hL ↦ ?_
  exact hL.1.mul_subset (Set.mul_mem_mul ha (hy L hL))

/-- The `m`-right ideal of `A` generated by a subset `X ⊆ A`. -/
@[expose] def mRightIdealGen (m : ℕ) (X : Set A) : Set A :=
  ⋂₀ {R : Set A | IsMRightIdeal m R ∧ X ⊆ R}

/-- Definitional formula for `mRightIdealGen`. -/
theorem mRightIdealGen_def (m : ℕ) (X : Set A) :
    mRightIdealGen m X = ⋂₀ {R : Set A | IsMRightIdeal m R ∧ X ⊆ R} := rfl

/-- Every subset `X ⊆ A` is contained in `mRightIdealGen m X`. -/
theorem subset_mRightIdealGen (m : ℕ) (X : Set A) : X ⊆ mRightIdealGen m X :=
  fun _ hx _ hR ↦ hR.2 hx

/-- Minimality of `mRightIdealGen m X` among `m`-right ideals containing `X`. -/
theorem mRightIdealGen_minimal {m : ℕ} {X R : Set A} (hR : IsMRightIdeal m R) (hXR : X ⊆ R) :
    mRightIdealGen m X ⊆ R :=
  Set.sInter_subset_of_mem ⟨hR, hXR⟩

/-- For any nonempty subset `X ⊆ A`, `mRightIdealGen m X` is an `m`-right ideal of `A`. -/
theorem isMRightIdeal_mRightIdealGen {m : ℕ} {X : Set A} (hX : X.Nonempty) :
    IsMRightIdeal m (mRightIdealGen m X) := by
  have hsub : IsSubsemigroupSet (mRightIdealGen m X) := by
    refine ⟨hX.mono (subset_mRightIdealGen m X), Set.mul_subset_iff.mpr fun _ hx _ hy R hR ↦ ?_⟩
    exact hR.1.isSubsemigroupSet.mul_mem (hx R hR) (hy R hR)
  refine ⟨hsub, isLowerSet_sInter fun _ hR ↦ hR.1.isLowerSet, ?_⟩
  refine Set.mul_subset_iff.mpr fun _ hy _ ha R hR ↦ ?_
  exact hR.1.mul_subset (Set.mul_mem_mul (hy R hR) ha)

/-- An `m`-left ideal `L ⊆ A` is principal if `L = mLeftIdealGen m {x}` for some `x : A`. -/
@[expose] def IsPrincipalMLeftIdeal (m : ℕ) (L : Set A) : Prop :=
  ∃ x : A, L = mLeftIdealGen m {x}

/-- An `m`-right ideal `R ⊆ A` is principal if `R = mRightIdealGen m {x}` for some `x : A`. -/
@[expose] def IsPrincipalMRightIdeal (m : ℕ) (R : Set A) : Prop :=
  ∃ x : A, R = mRightIdealGen m {x}

/-- Theorem 2.7(1): for any `1 ≤ m` and `X ⊆ A`, `mLeftIdealGen m X ⊆ leftIdealGen X`. -/
theorem mLeftIdealGen_subset_leftIdealGen {m : ℕ} (hm : 1 ≤ m) (X : Set A) :
    mLeftIdealGen m X ⊆ leftIdealGen X :=
  fun _ hx L hL ↦ hx L ⟨isLeftSemigroupIdeal_isMLeftIdeal hL.1 hm, hL.2⟩

/-- Theorem 2.7(2): for any `1 ≤ m` and `a : A`, `mLeftIdealGen m {a} ⊆ leftIdealGen {a}`. -/
theorem mLeftIdealGen_singleton_subset_leftIdealGen {m : ℕ} (hm : 1 ≤ m) (a : A) :
    mLeftIdealGen m {a} ⊆ leftIdealGen {a} :=
  mLeftIdealGen_subset_leftIdealGen hm {a}

end GeneratedMIdeals

section GeneratedMIdealsMono

variable {A : Type*} [Semigroup A] [Preorder A] [MulLeftMono A] [MulRightMono A]

/-- Theorem 2.4(1): for any subsemigroup subset `K ⊆ A` and `1 ≤ m`,
`mLeftIdealGen m K = downClosure (K ∪ A^m * K)`. -/
theorem mLeftIdealGen_eq {m : ℕ} (hm : 1 ≤ m) {K : Set A} (hK : IsSubsemigroupSet K) :
    mLeftIdealGen m K = downClosure (K ∪ setPow (Set.univ : Set A) m * K) := by
  set U := K ∪ setPow (Set.univ : Set A) m * K
  have hmul_sub : downClosure U * downClosure U ⊆ downClosure U := by
    refine (downClosure_mul_downClosure_subset U U).trans (downClosure_mono ?_)
    rintro _ ⟨x, hx, y, hy, rfl⟩
    dsimp only
    rcases hx with hxK | ⟨u, hu, k₁, hk₁, rfl⟩ <;> rcases hy with hyK | ⟨v, hv, k₂, hk₂, rfl⟩
    · exact Or.inl (hK.mul_mem hxK hyK)
    · refine Or.inr ?_
      dsimp only
      rw [← mul_assoc]
      have hxu : x * v ∈ setPow (Set.univ : Set A) (m + 1) := by
        rw [setPow_succ' Set.univ hm]; exact Set.mul_mem_mul (Set.mem_univ x) hv
      exact Set.mul_mem_mul (setPow_univ_anti hm (Nat.le_succ m) hxu) hk₂
    · refine Or.inr ?_
      dsimp only
      rw [mul_assoc]
      exact Set.mul_mem_mul hu (hK.mul_mem hk₁ hyK)
    · refine Or.inr ?_
      dsimp only
      have h1 : (u * k₁) * (v * k₂) = ((u * k₁) * v) * k₂ := by simp only [mul_assoc]
      rw [h1]
      have hukv : (u * k₁) * v ∈ setPow (Set.univ : Set A) (m + 1 + m) := by
        rw [setPow_add Set.univ (Nat.le_add_left 1 m) hm, setPow_succ Set.univ hm]
        exact Set.mul_mem_mul (Set.mul_mem_mul hu (Set.mem_univ k₁)) hv
      exact Set.mul_mem_mul (setPow_univ_anti hm (by omega) hukv) hk₂
  have hleft_sub : setPow (Set.univ : Set A) m * downClosure U ⊆ downClosure U := by
    have h1 : setPow (Set.univ : Set A) m * downClosure U ⊆
        downClosure (setPow (Set.univ : Set A) m) * downClosure U :=
      Set.mul_subset_mul_right (subset_downClosure _)
    refine h1.trans ((downClosure_mul_downClosure_subset (setPow Set.univ m) U).trans
      (downClosure_mono ?_))
    rintro _ ⟨u, hu, y, hy, rfl⟩
    dsimp only
    refine Or.inr ?_
    rcases hy with hyK | ⟨v, hv, k, hkK, rfl⟩
    · exact Set.mul_mem_mul hu hyK
    · dsimp only
      rw [← mul_assoc]
      have huv : u * v ∈ setPow (Set.univ : Set A) (m + m) := by
        rw [setPow_add Set.univ hm hm]; exact Set.mul_mem_mul hu hv
      exact Set.mul_mem_mul (setPow_univ_anti hm (by omega) huv) hkK
  have hM : IsMLeftIdeal m (downClosure U) :=
    ⟨⟨hK.nonempty.mono (Set.subset_union_left.trans (subset_downClosure _)), hmul_sub⟩,
      isLowerSet_downClosure _, hleft_sub⟩
  refine Set.Subset.antisymm
    (mLeftIdealGen_minimal hM (Set.subset_union_left.trans (subset_downClosure _)))
    fun z hz L hL ↦ ?_
  refine (downClosure_subset_iff hL.1.isLowerSet).mpr (Set.union_subset hL.2 ?_) hz
  exact (Set.mul_subset_mul_left hL.2).trans hL.1.mul_subset

/-- Theorem 2.4(2): for any subsemigroup subset `K ⊆ A` and `1 ≤ m`,
`mRightIdealGen m K = downClosure (K ∪ K * A^m)`. -/
theorem mRightIdealGen_eq {m : ℕ} (hm : 1 ≤ m) {K : Set A} (hK : IsSubsemigroupSet K) :
    mRightIdealGen m K = downClosure (K ∪ K * setPow (Set.univ : Set A) m) := by
  set U := K ∪ K * setPow (Set.univ : Set A) m
  have hmul_sub : downClosure U * downClosure U ⊆ downClosure U := by
    refine (downClosure_mul_downClosure_subset U U).trans (downClosure_mono ?_)
    rintro _ ⟨x, hx, y, hy, rfl⟩
    dsimp only
    rcases hx with hxK | ⟨k₁, hk₁, u, hu, rfl⟩ <;> rcases hy with hyK | ⟨k₂, hk₂, v, hv, rfl⟩
    · exact Or.inl (hK.mul_mem hxK hyK)
    · refine Or.inr ?_
      dsimp only
      rw [← mul_assoc]
      exact Set.mul_mem_mul (hK.mul_mem hxK hk₂) hv
    · refine Or.inr ?_
      dsimp only
      rw [mul_assoc]
      have huy : u * y ∈ setPow (Set.univ : Set A) (m + 1) := by
        rw [setPow_succ Set.univ hm]; exact Set.mul_mem_mul hu (Set.mem_univ y)
      exact Set.mul_mem_mul hk₁ (setPow_univ_anti hm (Nat.le_succ m) huy)
    · refine Or.inr ?_
      dsimp only
      have h1 : (k₁ * u) * (k₂ * v) = k₁ * ((u * k₂) * v) := by simp only [mul_assoc]
      rw [h1]
      have hukv : (u * k₂) * v ∈ setPow (Set.univ : Set A) (m + 1 + m) := by
        rw [setPow_add Set.univ (Nat.le_add_left 1 m) hm, setPow_succ Set.univ hm]
        exact Set.mul_mem_mul (Set.mul_mem_mul hu (Set.mem_univ k₂)) hv
      exact Set.mul_mem_mul hk₁ (setPow_univ_anti hm (by omega) hukv)
  have hright_sub : downClosure U * setPow (Set.univ : Set A) m ⊆ downClosure U := by
    have h1 : downClosure U * setPow (Set.univ : Set A) m ⊆
        downClosure U * downClosure (setPow (Set.univ : Set A) m) :=
      Set.mul_subset_mul_left (subset_downClosure _)
    refine h1.trans ((downClosure_mul_downClosure_subset U (setPow Set.univ m)).trans
      (downClosure_mono ?_))
    rintro _ ⟨x, hx, v, hv, rfl⟩
    dsimp only
    refine Or.inr ?_
    rcases hx with hxK | ⟨k, hkK, u, hu, rfl⟩
    · exact Set.mul_mem_mul hxK hv
    · dsimp only
      rw [mul_assoc]
      have huv : u * v ∈ setPow (Set.univ : Set A) (m + m) := by
        rw [setPow_add Set.univ hm hm]; exact Set.mul_mem_mul hu hv
      exact Set.mul_mem_mul hkK (setPow_univ_anti hm (by omega) huv)
  have hM : IsMRightIdeal m (downClosure U) :=
    ⟨⟨hK.nonempty.mono (Set.subset_union_left.trans (subset_downClosure _)), hmul_sub⟩,
      isLowerSet_downClosure _, hright_sub⟩
  refine Set.Subset.antisymm
    (mRightIdealGen_minimal hM (Set.subset_union_left.trans (subset_downClosure _)))
    fun z hz R hR ↦ ?_
  refine (downClosure_subset_iff hR.1.isLowerSet).mpr (Set.union_subset hR.2 ?_) hz
  exact (Set.mul_subset_mul_right hR.2).trans hR.1.mul_subset

/-- Corollary 2.5(1) (for `m ≥ 1`): the `m`-left ideal generated by `x : A` equals
`downClosure (K ∪ A^m * K)` where `K = Subsemigroup.closure {x}`. -/
theorem mLeftIdealGen_singleton_eq {m : ℕ} (hm : 1 ≤ m) (x : A) :
    mLeftIdealGen m {x} =
      downClosure ((Subsemigroup.closure ({x} : Set A) : Set A) ∪
        setPow (Set.univ : Set A) m * (Subsemigroup.closure ({x} : Set A) : Set A)) := by
  have heq :
      mLeftIdealGen m {x} = mLeftIdealGen m (Subsemigroup.closure ({x} : Set A) : Set A) := by
    refine Set.Subset.antisymm (fun z hz L hL ↦ hz L ⟨hL.1, ?_⟩) (fun z hz L hL ↦ hz L ⟨hL.1, ?_⟩)
    · exact (Set.singleton_subset_iff.mpr
        (Subsemigroup.mem_closure_of_mem (Set.mem_singleton x))).trans hL.2
    · exact Subsemigroup.closure_le (S := hL.1.isSubsemigroupSet.toSubsemigroup).mpr hL.2
  rw [heq, mLeftIdealGen_eq hm (isSubsemigroupSet_closure_singleton x)]

/-- Corollary 2.5(2) (for `m ≥ 1`): the `m`-right ideal generated by `x : A` equals
`downClosure (K ∪ K * A^m)` where `K = Subsemigroup.closure {x}`. -/
theorem mRightIdealGen_singleton_eq {m : ℕ} (hm : 1 ≤ m) (x : A) :
    mRightIdealGen m {x} =
      downClosure ((Subsemigroup.closure ({x} : Set A) : Set A) ∪
        (Subsemigroup.closure ({x} : Set A) : Set A) * setPow (Set.univ : Set A) m) := by
  have heq :
      mRightIdealGen m {x} = mRightIdealGen m (Subsemigroup.closure ({x} : Set A) : Set A) := by
    refine Set.Subset.antisymm (fun z hz R hR ↦ hz R ⟨hR.1, ?_⟩) (fun z hz R hR ↦ hz R ⟨hR.1, ?_⟩)
    · exact (Set.singleton_subset_iff.mpr
        (Subsemigroup.mem_closure_of_mem (Set.mem_singleton x))).trans hR.2
    · exact Subsemigroup.closure_le (S := hR.1.isSubsemigroupSet.toSubsemigroup).mpr hR.2
  rw [heq, mRightIdealGen_eq hm (isSubsemigroupSet_closure_singleton x)]

end GeneratedMIdealsMono

/-! ### `m`-Left-Simple and `m`-Right-Simple Ordered Semigroups (Definition 2.8 – Corollary 2.10) -/

section MSimple

/-- Definition 2.8(1): an ordered semigroup `A` is `m`-left-simple if every `m`-left ideal of `A`
equals `Set.univ`. -/
@[expose] def IsMLeftSimple (m : ℕ) (A : Type*) [Semigroup A] [Preorder A] : Prop :=
  ∀ L : Set A, IsMLeftIdeal m L → L = Set.univ

/-- Definitional formula for `IsMLeftSimple`. -/
theorem isMLeftSimple_def (m : ℕ) (A : Type*) [Semigroup A] [Preorder A] :
    IsMLeftSimple m A = ∀ L : Set A, IsMLeftIdeal m L → L = Set.univ := rfl

/-- Definition 2.8(2): an ordered semigroup `A` is `m`-right-simple if every `m`-right ideal of `A`
equals `Set.univ`. -/
@[expose] def IsMRightSimple (m : ℕ) (A : Type*) [Semigroup A] [Preorder A] : Prop :=
  ∀ R : Set A, IsMRightIdeal m R → R = Set.univ

/-- Definitional formula for `IsMRightSimple`. -/
theorem isMRightSimple_def (m : ℕ) (A : Type*) [Semigroup A] [Preorder A] :
    IsMRightSimple m A = ∀ R : Set A, IsMRightIdeal m R → R = Set.univ := rfl

end MSimple

section MSimpleChar

variable {A : Type*} [Semigroup A] [Preorder A] [MulLeftMono A] [MulRightMono A]

/-- Lemma 2.9(1): for `1 ≤ m`, `A` is `m`-left-simple if and only if `A = downClosure (A^m * {x})`
for every `x : A`. -/
theorem isMLeftSimple_iff {m : ℕ} (hm : 1 ≤ m) :
    IsMLeftSimple m A ↔
      ∀ x : A, (Set.univ : Set A) = downClosure (setPow (Set.univ : Set A) m * {x}) := by
  constructor
  · intro h x
    set L : Set A := downClosure (setPow (Set.univ : Set A) m * {x})
    have hne : L.Nonempty := by
      refine ⟨elemPow x m * x, subset_downClosure _ ?_⟩
      exact Set.mul_mem_mul (elemPow_mem_setPow (Set.mem_univ x) hm) (Set.mem_singleton x)
    have hLmul : L * L ⊆ L := by
      refine (downClosure_mul_downClosure_subset _ _).trans (downClosure_mono ?_)
      rintro _ ⟨_, ⟨u, hu, _, h1x, rfl⟩, _, ⟨v, hv, _, h2x, rfl⟩, rfl⟩
      dsimp only
      rw [Set.mem_singleton_iff.mp h1x, Set.mem_singleton_iff.mp h2x]
      have h1 : (u * x) * (v * x) = ((u * x) * v) * x := by simp only [mul_assoc]
      rw [h1]
      have huxv : (u * x) * v ∈ setPow (Set.univ : Set A) (m + 1 + m) := by
        rw [setPow_add Set.univ (Nat.le_add_left 1 m) hm, setPow_succ Set.univ hm]
        exact Set.mul_mem_mul (Set.mul_mem_mul hu (Set.mem_univ x)) hv
      exact Set.mul_mem_mul (setPow_univ_anti hm (by omega) huxv) (Set.mem_singleton x)
    have hAmL : setPow (Set.univ : Set A) m * L ⊆ L := by
      have hsub1 : setPow (Set.univ : Set A) m * L ⊆
          downClosure (setPow (Set.univ : Set A) m) *
            downClosure (setPow (Set.univ : Set A) m * {x}) :=
        Set.mul_subset_mul_right (subset_downClosure _)
      refine hsub1.trans ((downClosure_mul_downClosure_subset _ _).trans (downClosure_mono ?_))
      rintro _ ⟨u, hu, _, ⟨v, hv, _, h2x, rfl⟩, rfl⟩
      dsimp only
      rw [Set.mem_singleton_iff.mp h2x, ← mul_assoc]
      have huv : u * v ∈ setPow (Set.univ : Set A) (m + m) := by
        rw [setPow_add Set.univ hm hm]; exact Set.mul_mem_mul hu hv
      exact Set.mul_mem_mul (setPow_univ_anti hm (by omega) huv) (Set.mem_singleton x)
    exact (h L ⟨⟨hne, hLmul⟩, isLowerSet_downClosure _, hAmL⟩).symm
  · intro hx L hL
    obtain ⟨x, hxL⟩ := hL.nonempty
    refine Set.eq_univ_of_univ_subset ?_
    rw [hx x]
    exact (downClosure_subset_iff hL.isLowerSet).mpr
      ((Set.mul_subset_mul_left (Set.singleton_subset_iff.mpr hxL)).trans hL.mul_subset)

/-- Lemma 2.9(2): for `1 ≤ m`, `A` is `m`-right-simple if and only if
`A = downClosure ({x} * A^m)` for every `x : A`. -/
theorem isMRightSimple_iff {m : ℕ} (hm : 1 ≤ m) :
    IsMRightSimple m A ↔
      ∀ x : A, (Set.univ : Set A) = downClosure ({x} * setPow (Set.univ : Set A) m) := by
  constructor
  · intro h x
    set R : Set A := downClosure ({x} * setPow (Set.univ : Set A) m)
    have hne : R.Nonempty := by
      refine ⟨x * elemPow x m, subset_downClosure _ ?_⟩
      exact Set.mul_mem_mul (Set.mem_singleton x) (elemPow_mem_setPow (Set.mem_univ x) hm)
    have hRmul : R * R ⊆ R := by
      refine (downClosure_mul_downClosure_subset _ _).trans (downClosure_mono ?_)
      rintro _ ⟨_, ⟨_, h1x, u, hu, rfl⟩, _, ⟨_, h2x, v, hv, rfl⟩, rfl⟩
      dsimp only
      rw [Set.mem_singleton_iff.mp h1x, Set.mem_singleton_iff.mp h2x]
      have h1 : (x * u) * (x * v) = x * ((u * x) * v) := by simp only [mul_assoc]
      rw [h1]
      have huxv : (u * x) * v ∈ setPow (Set.univ : Set A) (m + 1 + m) := by
        rw [setPow_add Set.univ (Nat.le_add_left 1 m) hm, setPow_succ Set.univ hm]
        exact Set.mul_mem_mul (Set.mul_mem_mul hu (Set.mem_univ x)) hv
      exact Set.mul_mem_mul (Set.mem_singleton x) (setPow_univ_anti hm (by omega) huxv)
    have hRAm : R * setPow (Set.univ : Set A) m ⊆ R := by
      have hsub1 : R * setPow (Set.univ : Set A) m ⊆
          downClosure ({x} * setPow (Set.univ : Set A) m) *
            downClosure (setPow (Set.univ : Set A) m) :=
        Set.mul_subset_mul_left (subset_downClosure _)
      refine hsub1.trans ((downClosure_mul_downClosure_subset _ _).trans (downClosure_mono ?_))
      rintro _ ⟨_, ⟨_, h1x, u, hu, rfl⟩, v, hv, rfl⟩
      dsimp only
      rw [Set.mem_singleton_iff.mp h1x, mul_assoc]
      have huv : u * v ∈ setPow (Set.univ : Set A) (m + m) := by
        rw [setPow_add Set.univ hm hm]; exact Set.mul_mem_mul hu hv
      exact Set.mul_mem_mul (Set.mem_singleton x) (setPow_univ_anti hm (by omega) huv)
    exact (h R ⟨⟨hne, hRmul⟩, isLowerSet_downClosure _, hRAm⟩).symm
  · intro hx R hR
    obtain ⟨x, hxR⟩ := hR.nonempty
    refine Set.eq_univ_of_univ_subset ?_
    rw [hx x]
    exact (downClosure_subset_iff hR.isLowerSet).mpr
      ((Set.mul_subset_mul_right (Set.singleton_subset_iff.mpr hxR)).trans hR.mul_subset)

omit [MulRightMono A] in
/-- Corollary 2.10(1): `A` is left-simple if and only if `A = downClosure (A * {s})` for all `s`.
-/
theorem isLeftSimple_iff_principal :
    IsLeftSimple A ↔
      ∀ s : A, (Set.univ : Set A) = downClosure ((Set.univ : Set A) * {s}) :=
  isLeftSimple_iff

omit [MulLeftMono A] in
/-- Corollary 2.10(2): `A` is right-simple if and only if `A = downClosure ({s} * A)` for all `s`.
-/
theorem isRightSimple_iff_principal :
    IsRightSimple A ↔
      ∀ s : A, (Set.univ : Set A) = downClosure ({s} * (Set.univ : Set A)) :=
  isRightSimple_iff

end MSimpleChar

end Papers.arxiv_2203_10389
