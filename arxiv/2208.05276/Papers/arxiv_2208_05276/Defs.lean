module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Susmita Mallick,
"On m-bi-interior ideals of an ordered semigroup", arXiv:2208.05276 (v1),
https://arxiv.org/abs/2208.05276. Original paper copyright (c) 2022 Susmita Mallick,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import Mathlib.Order.UpperLower.Closure

/-!
# Definitions and Lower-Closure Calculus for $m$-Bi-Interior Ideals of Ordered Semigroups

This module formalizes the foundational definitions, set-power helpers, and lower-closure calculus
from Susmita Mallick, *"On $m$-bi-interior ideals of an ordered semigroup"*, `arXiv:2208.05276v1`.

An ordered semigroup $(S, \cdot, \le)$ is represented on canonical algebraic and order typeclasses
`[Semigroup S] [PartialOrder S] [MulLeftMono S] [MulRightMono S]`, positive set powers $S^m$
($m \in \mathbb{N}_+$) are represented via `Semigroup.setMulPow (Set.univ : Set S) m`, and the
lower closure $(A] = \{t \in S \mid \exists a \in A,\; t \le a\}$ is represented directly as
`(lowerClosure A : Set S)`.

## Main declarations

- Semigroup ideals, subsemigroup subsets, and set powers (`Papers.arxiv_2208_05276`):
  - `Papers.arxiv_2208_05276.IsBiInteriorIdeal`: bi-interior ideals of a plain semigroup.
  - `Papers.arxiv_2208_05276.IsSubsemigroupSet`,
    `Papers.arxiv_2208_05276.IsSubsemigroupSet.toSubsemigroup`,
    `Papers.arxiv_2208_05276.isSubsemigroupSet_coe_subsemigroup_iff`: nonempty multiplicatively
    closed subsets and their correspondence with bundled `Subsemigroup`s.
  - `Papers.arxiv_2208_05276.setMulPow_add_eq_mul`,
    `Papers.arxiv_2208_05276.setMulPow_univ_nonempty`,
    `Papers.arxiv_2208_05276.setMulPow_univ_anti_of_le`,
    `Papers.arxiv_2208_05276.mul_setMulPow_univ_subset`,
    `Papers.arxiv_2208_05276.setMulPow_univ_mul_subset`: pointwise multiplication and absorption
    properties of $S^m$.
- Lower-closure calculus on posets and ordered semigroups (`Papers.arxiv_2208_05276`):
  - `Papers.arxiv_2208_05276.isLowerSet_iff_coe_lowerClosure_eq`
  - `Papers.arxiv_2208_05276.subset_coe_lowerClosure`
  - `Papers.arxiv_2208_05276.coe_lowerClosure_idem`
  - `Papers.arxiv_2208_05276.coe_lowerClosure_mono`
  - `Papers.arxiv_2208_05276.coe_lowerClosure_inter_subset`
  - `Papers.arxiv_2208_05276.coe_lowerClosure_union`
  - `Papers.arxiv_2208_05276.coe_lowerClosure_mul_subset`
  - `Papers.arxiv_2208_05276.coe_lowerClosure_mul_lowerClosure`
  - `Papers.arxiv_2208_05276.coe_lowerClosure_mul_left`,
    `Papers.arxiv_2208_05276.coe_lowerClosure_mul_right`,
    `Papers.arxiv_2208_05276.coe_lowerClosure_mul3_subset`
- $m$-Ideals, $m$-simplicity, $m$-regularity, and $m$-bi-interior ideals
  (`Papers.arxiv_2208_05276`):
  - `Papers.arxiv_2208_05276.IsMLeftIdeal`, `Papers.arxiv_2208_05276.IsMRightIdeal`,
    `Papers.arxiv_2208_05276.IsMIdeal`
  - `Papers.arxiv_2208_05276.IsMLeftSimple`, `Papers.arxiv_2208_05276.IsMRightSimple`,
    `Papers.arxiv_2208_05276.IsMSimple`
  - `Papers.arxiv_2208_05276.IsMBiIdeal`, `Papers.arxiv_2208_05276.IsMInteriorIdeal`,
    `Papers.arxiv_2208_05276.IsMQuasiIdeal`
  - `Papers.arxiv_2208_05276.IsMRegularElem`, `Papers.arxiv_2208_05276.IsMRegular`,
    `Papers.arxiv_2208_05276.isMRegularElem_iff_mem_lowerClosure`,
    `Papers.arxiv_2208_05276.isMRegular_iff_forall_mem_lowerClosure`
  - `Papers.arxiv_2208_05276.IsMBiInteriorIdeal`,
    `Papers.arxiv_2208_05276.IsMBiInteriorSimple`

## Source correspondence

- `main.tex` (`arXiv:2208.05276v1`):
  - Definition 1.1 (lines 83–86): `Papers.arxiv_2208_05276.IsBiInteriorIdeal`
  - Definition 1.2 (lines 88–94): `Papers.arxiv_2208_05276.IsMLeftIdeal`,
    `Papers.arxiv_2208_05276.IsMRightIdeal`, `Papers.arxiv_2208_05276.IsMIdeal`
  - Definition 1.3 (lines 96–102): `Papers.arxiv_2208_05276.IsMLeftSimple`,
    `Papers.arxiv_2208_05276.IsMRightSimple`, `Papers.arxiv_2208_05276.IsMSimple`
  - Definition 1.4 (lines 104–109): `Papers.arxiv_2208_05276.IsMBiIdeal`
  - Definition 1.5 (lines 112–116): `Papers.arxiv_2208_05276.IsMInteriorIdeal`
  - Definition 1.6 (lines 118–122): `Papers.arxiv_2208_05276.IsMQuasiIdeal`
  - Definition 1.7 (lines 126–131): `Papers.arxiv_2208_05276.IsMRegularElem`,
    `Papers.arxiv_2208_05276.IsMRegular`,
    `Papers.arxiv_2208_05276.isMRegularElem_iff_mem_lowerClosure`,
    `Papers.arxiv_2208_05276.isMRegular_iff_forall_mem_lowerClosure`
  - Lemma 1.8 (`\label{AB}`, lines 152–165):
    - (1) `Papers.arxiv_2208_05276.subset_coe_lowerClosure`
    - (2) `Papers.arxiv_2208_05276.coe_lowerClosure_idem`
    - (3) `Papers.arxiv_2208_05276.coe_lowerClosure_mono`
    - (4) `Papers.arxiv_2208_05276.coe_lowerClosure_inter_subset`
    - (5) `Papers.arxiv_2208_05276.coe_lowerClosure_union`
    - (6) `Papers.arxiv_2208_05276.coe_lowerClosure_mul_subset`
    - (7) `Papers.arxiv_2208_05276.coe_lowerClosure_mul_lowerClosure`
  - Definition 2.1 (lines 190–194): `Papers.arxiv_2208_05276.IsMBiInteriorIdeal`
  - Definition 2.2 (lines 197–201): `Papers.arxiv_2208_05276.IsMBiInteriorSimple`

## Formalization Notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2208_05276

open Semigroup (isTwoSidedIdeal_setMulPow_univ ppow ppow_add ppow_mem_setMulPow ppow_one
  ppow_succ setMulPow setMulPow_add)

/-! ### 1. Bi-Interior Ideals, Subsemigroup Subsets, and Set Powers in Semigroups -/

section BiInteriorIdeal

variable {S : Type*} [Semigroup S]

/-- A subset $B$ of a semigroup $S$ is a *bi-interior ideal* if $B$ is nonempty and
$(B S B) \cap (S B S) \subseteq B$. -/
@[expose] def IsBiInteriorIdeal (B : Set S) : Prop :=
  B.Nonempty ∧
    (B * (Set.univ : Set S) * B) ∩ ((Set.univ : Set S) * B * (Set.univ : Set S)) ⊆ B

lemma isBiInteriorIdeal_def (B : Set S) :
    IsBiInteriorIdeal B =
      (B.Nonempty ∧
        (B * (Set.univ : Set S) * B) ∩ ((Set.univ : Set S) * B * (Set.univ : Set S)) ⊆ B) := rfl

@[simp, grind =]
theorem isBiInteriorIdeal_iff {B : Set S} :
    IsBiInteriorIdeal B ↔
      B.Nonempty ∧
        (B * (Set.univ : Set S) * B) ∩ ((Set.univ : Set S) * B * (Set.univ : Set S)) ⊆ B :=
  Iff.rfl

/-- Every bi-interior ideal of $S$ is nonempty. -/
theorem IsBiInteriorIdeal.nonempty {B : Set S} (hB : IsBiInteriorIdeal B) : B.Nonempty := hB.1

/-- A bi-interior ideal $B$ satisfies $(B S B) \cap (S B S) \subseteq B$. -/
theorem IsBiInteriorIdeal.inter_subset {B : Set S} (hB : IsBiInteriorIdeal B) :
    (B * (Set.univ : Set S) * B) ∩ ((Set.univ : Set S) * B * (Set.univ : Set S)) ⊆ B := hB.2

/-- In a nonempty semigroup $S$, `Set.univ` is a bi-interior ideal. -/
theorem isBiInteriorIdeal_univ [Nonempty S] : IsBiInteriorIdeal (Set.univ : Set S) :=
  ⟨Set.univ_nonempty, Set.subset_univ _⟩

end BiInteriorIdeal

section SubsemigroupSetMul

variable {S : Type*} [Mul S]

/-- A subset $T \subseteq S$ of a magma $S$ is a *nonempty subsemigroup subset* if $T$ is nonempty
and closed under pointwise multiplication ($T \cdot T \subseteq T$). -/
@[expose] def IsSubsemigroupSet (T : Set S) : Prop := T.Nonempty ∧ T * T ⊆ T

lemma isSubsemigroupSet_def (T : Set S) :
    IsSubsemigroupSet T = (T.Nonempty ∧ T * T ⊆ T) := rfl

@[simp, grind =]
theorem isSubsemigroupSet_iff {T : Set S} :
    IsSubsemigroupSet T ↔ T.Nonempty ∧ T * T ⊆ T := Iff.rfl

/-- Every `IsSubsemigroupSet` subset is nonempty. -/
theorem IsSubsemigroupSet.nonempty {T : Set S} (hT : IsSubsemigroupSet T) : T.Nonempty := hT.1

/-- Every `IsSubsemigroupSet` subset $T$ satisfies $T \cdot T \subseteq T$. -/
theorem IsSubsemigroupSet.mul_subset {T : Set S} (hT : IsSubsemigroupSet T) : T * T ⊆ T := hT.2

/-- Closure of `IsSubsemigroupSet` under binary products. -/
theorem IsSubsemigroupSet.mul_mem {T : Set S} (hT : IsSubsemigroupSet T) {a b : S}
    (ha : a ∈ T) (hb : b ∈ T) : a * b ∈ T :=
  hT.2 (Set.mul_mem_mul ha hb)

/-- A nonempty intersection of two `IsSubsemigroupSet` subsets is an `IsSubsemigroupSet`. -/
theorem IsSubsemigroupSet.inter {T₁ T₂ : Set S} (hT₁ : IsSubsemigroupSet T₁)
    (hT₂ : IsSubsemigroupSet T₂) (hne : (T₁ ∩ T₂).Nonempty) :
    IsSubsemigroupSet (T₁ ∩ T₂) :=
  ⟨hne, fun _ hx ↦
    ⟨hT₁.mul_subset (Set.mul_subset_mul Set.inter_subset_left Set.inter_subset_left hx),
     hT₂.mul_subset (Set.mul_subset_mul Set.inter_subset_right Set.inter_subset_right hx)⟩⟩

/-- When $S$ is nonempty, `Set.univ` is an `IsSubsemigroupSet`. -/
theorem isSubsemigroupSet_univ [Nonempty S] : IsSubsemigroupSet (Set.univ : Set S) :=
  ⟨Set.univ_nonempty, Set.subset_univ _⟩

end SubsemigroupSetMul

section SubsemigroupSetAndSetMulPow

variable {S : Type*} [Semigroup S]

/-- Positive semigroup powers of elements in an `IsSubsemigroupSet` remain in the subset. -/
theorem IsSubsemigroupSet.ppow_mem {T : Set S} (hT : IsSubsemigroupSet T) {a : S} (ha : a ∈ T)
    (n : ℕ+) : ppow a n ∈ T :=
  PNat.recOn n ha fun k ih ↦ by rw [ppow_succ]; exact hT.mul_mem ih ha

/-- Bundled `Subsemigroup S` associated to a subset satisfying `IsSubsemigroupSet`. -/
@[expose] def IsSubsemigroupSet.toSubsemigroup {T : Set S} (hT : IsSubsemigroupSet T) :
    Subsemigroup S where
  carrier := T
  mul_mem' ha hb := hT.mul_mem ha hb

lemma IsSubsemigroupSet.toSubsemigroup_def {T : Set S} (hT : IsSubsemigroupSet T) :
    hT.toSubsemigroup = ⟨T, fun ha hb ↦ hT.mul_mem ha hb⟩ := rfl

@[simp, grind =]
theorem IsSubsemigroupSet.coe_toSubsemigroup {T : Set S} (hT : IsSubsemigroupSet T) :
    (hT.toSubsemigroup : Set S) = T := rfl

@[simp, grind =]
theorem IsSubsemigroupSet.mem_toSubsemigroup_iff {T : Set S} {hT : IsSubsemigroupSet T} {x : S} :
    x ∈ hT.toSubsemigroup ↔ x ∈ T := Iff.rfl

theorem isSubsemigroupSet_coe_subsemigroup_iff (H : Subsemigroup S) :
    IsSubsemigroupSet (H : Set S) ↔ (H : Set S).Nonempty :=
  ⟨IsSubsemigroupSet.nonempty, fun hne ↦
    ⟨hne, by rintro _ ⟨a, ha, b, hb, rfl⟩; exact H.mul_mem ha hb⟩⟩

/-- Pointwise multiplication law $V^{m + n} = V^m \cdot V^n$ for positive set powers. -/
theorem setMulPow_add_eq_mul (V : Set S) (m n : ℕ+) :
    setMulPow V (m + n) = setMulPow V m * setMulPow V n := by
  ext z
  rw [setMulPow_add, Set.mem_ofPred_eq, Set.mem_mul]

/-- In a nonempty semigroup $S$, every positive set power $S^m$ is nonempty. -/
theorem setMulPow_univ_nonempty [Nonempty S] (m : ℕ+) :
    (setMulPow (Set.univ : Set S) m).Nonempty :=
  let ⟨a⟩ := ‹Nonempty S›
  ⟨ppow a m, ppow_mem_setMulPow (Set.mem_univ a) m⟩

/-- Left multiplication of $S^m$ by any subset $A \subseteq S$ is contained in $S^m$. -/
theorem mul_setMulPow_univ_subset (A : Set S) (m : ℕ+) :
    A * setMulPow (Set.univ : Set S) m ⊆ setMulPow (Set.univ : Set S) m := by
  rintro _ ⟨a, _, b, hb, rfl⟩
  exact (isTwoSidedIdeal_setMulPow_univ m).mul_left a hb

/-- Right multiplication of $S^m$ by any subset $A \subseteq S$ is contained in $S^m$. -/
theorem setMulPow_univ_mul_subset (A : Set S) (m : ℕ+) :
    setMulPow (Set.univ : Set S) m * A ⊆ setMulPow (Set.univ : Set S) m := by
  rintro _ ⟨a, ha, b, _, rfl⟩
  exact (isTwoSidedIdeal_setMulPow_univ m).mul_right ha b

/-- Antitonicity of $S^m$ in the exponent: $m \le n \implies S^n \subseteq S^m$. -/
theorem setMulPow_univ_anti_of_le {m n : ℕ+} (h : m ≤ n) :
    setMulPow (Set.univ : Set S) n ⊆ setMulPow (Set.univ : Set S) m := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact Set.Subset.rfl
  · have hlt' : (m : ℕ) < (n : ℕ) := hlt
    let d : ℕ+ := ⟨(n : ℕ) - (m : ℕ), Nat.sub_pos_of_lt hlt'⟩
    have hmd : m + d = n := PNat.eq (by rw [PNat.add_coe, PNat.mk_coe]; omega)
    rw [← hmd, setMulPow_add_eq_mul]
    exact setMulPow_univ_mul_subset _ m

/-- In a nonempty semigroup $S$, every set power $S^m$ is a nonempty subsemigroup subset. -/
theorem isSubsemigroupSet_setMulPow_univ [Nonempty S] (m : ℕ+) :
    IsSubsemigroupSet (setMulPow (Set.univ : Set S) m) :=
  ⟨setMulPow_univ_nonempty m, setMulPow_univ_mul_subset _ m⟩

end SubsemigroupSetAndSetMulPow

/-! ### 2. Lower-Closure Calculus on Posets and Ordered Semigroups -/

section LowerClosureOrder

variable {S : Type*} [PartialOrder S]

/-- A subset $A$ of a partially ordered set $S$ is a lower set if and only if $(A] = A$. -/
theorem isLowerSet_iff_coe_lowerClosure_eq {A : Set S} :
    IsLowerSet A ↔ (lowerClosure A : Set S) = A :=
  lowerClosure_eq.symm

/-- Every subset $A$ of a partially ordered set $S$ satisfies $A \subseteq (A]$. -/
theorem subset_coe_lowerClosure (A : Set S) : A ⊆ (lowerClosure A : Set S) :=
  subset_lowerClosure

/-- Idempotence of the lower-closure operator: $((A]] = (A]$. -/
theorem coe_lowerClosure_idem (A : Set S) :
    (lowerClosure (lowerClosure A : Set S) : Set S) = (lowerClosure A : Set S) :=
  congrArg SetLike.coe (LowerSet.lowerClosure (lowerClosure A))

/-- Monotonicity of the lower-closure operator: $A \subseteq B \implies (A] \subseteq (B]$. -/
theorem coe_lowerClosure_mono {A B : Set S} (h : A ⊆ B) :
    (lowerClosure A : Set S) ⊆ (lowerClosure B : Set S) :=
  LowerSet.coe_subset_coe.mpr (lowerClosure_mono h)

/-- Submultiplicativity under intersection: $(A \cap B] \subseteq (A] \cap (B]$. -/
theorem coe_lowerClosure_inter_subset (A B : Set S) :
    (lowerClosure (A ∩ B) : Set S) ⊆ (lowerClosure A : Set S) ∩ (lowerClosure B : Set S) :=
  Set.subset_inter (coe_lowerClosure_mono Set.inter_subset_left)
    (coe_lowerClosure_mono Set.inter_subset_right)

/-- Distributivity of lower closure over binary union: $(A \cup B] = (A] \cup (B]$. -/
theorem coe_lowerClosure_union (A B : Set S) :
    (lowerClosure (A ∪ B) : Set S) = (lowerClosure A : Set S) ∪ (lowerClosure B : Set S) := by
  rw [lowerClosure_union, LowerSet.coe_sup]

end LowerClosureOrder

section LowerClosureMul

variable {S : Type*} [Semigroup S] [PartialOrder S] [MulLeftMono S] [MulRightMono S]

/-- In an ordered semigroup $S$, the pointwise product of lower closures satisfies
$(A] (B] \subseteq (A B]$. -/
theorem coe_lowerClosure_mul_subset (A B : Set S) :
    (lowerClosure A : Set S) * (lowerClosure B : Set S) ⊆ (lowerClosure (A * B) : Set S) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  rcases mem_lowerClosure.mp hx with ⟨a, ha, hxa⟩
  rcases mem_lowerClosure.mp hy with ⟨b, hb, hyb⟩
  exact mem_lowerClosure.mpr
    ⟨a * b, Set.mul_mem_mul ha hb, (mul_le_mul_left hxa y).trans (mul_le_mul_right hyb a)⟩

/-- In an ordered semigroup $S$, $((A] (B]] = (A B]$ for all $A, B \subseteq S$. -/
theorem coe_lowerClosure_mul_lowerClosure (A B : Set S) :
    (lowerClosure ((lowerClosure A : Set S) * (lowerClosure B : Set S)) : Set S) =
      (lowerClosure (A * B) : Set S) :=
  Set.Subset.antisymm
    (lowerClosure_min (coe_lowerClosure_mul_subset A B) (lowerClosure (A * B)).lower)
    (coe_lowerClosure_mono
      (Set.mul_subset_mul (subset_coe_lowerClosure A) (subset_coe_lowerClosure B)))

/-- Left lower-closure absorption under a lower closure: $((A] B] = (A B]$. -/
theorem coe_lowerClosure_mul_left (A B : Set S) :
    (lowerClosure ((lowerClosure A : Set S) * B) : Set S) = (lowerClosure (A * B) : Set S) :=
  Set.Subset.antisymm
    ((coe_lowerClosure_mono
        (Set.mul_subset_mul Set.Subset.rfl (subset_coe_lowerClosure B))).trans
      (coe_lowerClosure_mul_lowerClosure A B).subset)
    (coe_lowerClosure_mono (Set.mul_subset_mul (subset_coe_lowerClosure A) Set.Subset.rfl))

/-- Right lower-closure absorption under a lower closure: $(A (B]] = (A B]$. -/
theorem coe_lowerClosure_mul_right (A B : Set S) :
    (lowerClosure (A * (lowerClosure B : Set S)) : Set S) = (lowerClosure (A * B) : Set S) :=
  Set.Subset.antisymm
    ((coe_lowerClosure_mono
        (Set.mul_subset_mul (subset_coe_lowerClosure A) Set.Subset.rfl)).trans
      (coe_lowerClosure_mul_lowerClosure A B).subset)
    (coe_lowerClosure_mono (Set.mul_subset_mul Set.Subset.rfl (subset_coe_lowerClosure B)))

/-- Three-factor product inclusion for lower closures: $(A] (B] (C] \subseteq (A B C]$. -/
theorem coe_lowerClosure_mul3_subset (A B C : Set S) :
    (lowerClosure A : Set S) * (lowerClosure B : Set S) * (lowerClosure C : Set S) ⊆
      (lowerClosure (A * B * C) : Set S) :=
  (Set.mul_subset_mul (coe_lowerClosure_mul_subset A B) Set.Subset.rfl).trans
    (coe_lowerClosure_mul_subset (A * B) C)

end LowerClosureMul

/-! ### 3. $m$-Ideals, $m$-Simplicity, $m$-Regularity, and $m$-Bi-Interior Ideals -/

section SubsetPredicates

variable {S : Type*} [Semigroup S] [PartialOrder S]

/-- A subset $L \subseteq S$ is an *$m$-left ideal* ($m \in \mathbb{N}_+$) if $L$ is a nonempty
subsemigroup subset satisfying $S^m L \subseteq L$ and $(L] = L$. -/
@[expose] def IsMLeftIdeal (m : ℕ+) (L : Set S) : Prop :=
  IsSubsemigroupSet L ∧
    Semigroup.setMulPow (Set.univ : Set S) m * L ⊆ L ∧
    (lowerClosure L : Set S) = L

lemma isMLeftIdeal_def (m : ℕ+) (L : Set S) :
    IsMLeftIdeal m L =
      (IsSubsemigroupSet L ∧
        Semigroup.setMulPow (Set.univ : Set S) m * L ⊆ L ∧
        (lowerClosure L : Set S) = L) := rfl

@[simp, grind =]
theorem isMLeftIdeal_iff {m : ℕ+} {L : Set S} :
    IsMLeftIdeal m L ↔
      IsSubsemigroupSet L ∧
        Semigroup.setMulPow (Set.univ : Set S) m * L ⊆ L ∧
        (lowerClosure L : Set S) = L := Iff.rfl

theorem IsMLeftIdeal.isSubsemigroupSet {m : ℕ+} {L : Set S} (hL : IsMLeftIdeal m L) :
    IsSubsemigroupSet L := hL.1

theorem IsMLeftIdeal.nonempty {m : ℕ+} {L : Set S} (hL : IsMLeftIdeal m L) : L.Nonempty :=
  hL.1.nonempty

theorem IsMLeftIdeal.mul_subset {m : ℕ+} {L : Set S} (hL : IsMLeftIdeal m L) :
    Semigroup.setMulPow (Set.univ : Set S) m * L ⊆ L := hL.2.1

theorem IsMLeftIdeal.lowerClosure_eq {m : ℕ+} {L : Set S} (hL : IsMLeftIdeal m L) :
    (lowerClosure L : Set S) = L := hL.2.2

theorem IsMLeftIdeal.isLowerSet {m : ℕ+} {L : Set S} (hL : IsMLeftIdeal m L) : IsLowerSet L :=
  isLowerSet_iff_coe_lowerClosure_eq.mpr hL.lowerClosure_eq

theorem IsMLeftIdeal.mem_of_le {m : ℕ+} {L : Set S} (hL : IsMLeftIdeal m L) {a b : S}
    (ha : a ∈ L) (hba : b ≤ a) : b ∈ L :=
  hL.isLowerSet hba ha

/-- When $S$ is nonempty, `Set.univ` is an $m$-left ideal for every $m \in \mathbb{N}_+$. -/
theorem isMLeftIdeal_univ [Nonempty S] (m : ℕ+) : IsMLeftIdeal m (Set.univ : Set S) :=
  ⟨isSubsemigroupSet_univ, Set.subset_univ _, isLowerSet_univ.lowerClosure⟩

/-- A subset $R \subseteq S$ is an *$m$-right ideal* ($m \in \mathbb{N}_+$) if $R$ is a nonempty
subsemigroup subset satisfying $R S^m \subseteq R$ and $(R] = R$. -/
@[expose] def IsMRightIdeal (m : ℕ+) (R : Set S) : Prop :=
  IsSubsemigroupSet R ∧
    R * Semigroup.setMulPow (Set.univ : Set S) m ⊆ R ∧
    (lowerClosure R : Set S) = R

lemma isMRightIdeal_def (m : ℕ+) (R : Set S) :
    IsMRightIdeal m R =
      (IsSubsemigroupSet R ∧
        R * Semigroup.setMulPow (Set.univ : Set S) m ⊆ R ∧
        (lowerClosure R : Set S) = R) := rfl

@[simp, grind =]
theorem isMRightIdeal_iff {m : ℕ+} {R : Set S} :
    IsMRightIdeal m R ↔
      IsSubsemigroupSet R ∧
        R * Semigroup.setMulPow (Set.univ : Set S) m ⊆ R ∧
        (lowerClosure R : Set S) = R := Iff.rfl

theorem IsMRightIdeal.isSubsemigroupSet {m : ℕ+} {R : Set S} (hR : IsMRightIdeal m R) :
    IsSubsemigroupSet R := hR.1

theorem IsMRightIdeal.nonempty {m : ℕ+} {R : Set S} (hR : IsMRightIdeal m R) : R.Nonempty :=
  hR.1.nonempty

theorem IsMRightIdeal.mul_subset {m : ℕ+} {R : Set S} (hR : IsMRightIdeal m R) :
    R * Semigroup.setMulPow (Set.univ : Set S) m ⊆ R := hR.2.1

theorem IsMRightIdeal.lowerClosure_eq {m : ℕ+} {R : Set S} (hR : IsMRightIdeal m R) :
    (lowerClosure R : Set S) = R := hR.2.2

theorem IsMRightIdeal.isLowerSet {m : ℕ+} {R : Set S} (hR : IsMRightIdeal m R) : IsLowerSet R :=
  isLowerSet_iff_coe_lowerClosure_eq.mpr hR.lowerClosure_eq

theorem IsMRightIdeal.mem_of_le {m : ℕ+} {R : Set S} (hR : IsMRightIdeal m R) {a b : S}
    (ha : a ∈ R) (hba : b ≤ a) : b ∈ R :=
  hR.isLowerSet hba ha

/-- When $S$ is nonempty, `Set.univ` is an $m$-right ideal for every $m \in \mathbb{N}_+$. -/
theorem isMRightIdeal_univ [Nonempty S] (m : ℕ+) : IsMRightIdeal m (Set.univ : Set S) :=
  ⟨isSubsemigroupSet_univ, Set.subset_univ _, isLowerSet_univ.lowerClosure⟩

/-- A subset $I \subseteq S$ is an *$m$-ideal* ($m$-two-sided ideal) if it is both an $m$-left
ideal and an $m$-right ideal of $S$. -/
@[expose] def IsMIdeal (m : ℕ+) (I : Set S) : Prop :=
  IsMLeftIdeal m I ∧ IsMRightIdeal m I

lemma isMIdeal_def (m : ℕ+) (I : Set S) :
    IsMIdeal m I = (IsMLeftIdeal m I ∧ IsMRightIdeal m I) := rfl

@[simp, grind =]
theorem isMIdeal_iff {m : ℕ+} {I : Set S} :
    IsMIdeal m I ↔ IsMLeftIdeal m I ∧ IsMRightIdeal m I := Iff.rfl

theorem IsMIdeal.isMLeftIdeal {m : ℕ+} {I : Set S} (hI : IsMIdeal m I) : IsMLeftIdeal m I := hI.1

theorem IsMIdeal.isMRightIdeal {m : ℕ+} {I : Set S} (hI : IsMIdeal m I) : IsMRightIdeal m I := hI.2

theorem IsMIdeal.isSubsemigroupSet {m : ℕ+} {I : Set S} (hI : IsMIdeal m I) :
    IsSubsemigroupSet I := hI.1.isSubsemigroupSet

theorem IsMIdeal.nonempty {m : ℕ+} {I : Set S} (hI : IsMIdeal m I) : I.Nonempty := hI.1.nonempty

theorem IsMIdeal.left_mul_subset {m : ℕ+} {I : Set S} (hI : IsMIdeal m I) :
    Semigroup.setMulPow (Set.univ : Set S) m * I ⊆ I := hI.1.mul_subset

theorem IsMIdeal.right_mul_subset {m : ℕ+} {I : Set S} (hI : IsMIdeal m I) :
    I * Semigroup.setMulPow (Set.univ : Set S) m ⊆ I := hI.2.mul_subset

theorem IsMIdeal.lowerClosure_eq {m : ℕ+} {I : Set S} (hI : IsMIdeal m I) :
    (lowerClosure I : Set S) = I := hI.1.lowerClosure_eq

theorem IsMIdeal.isLowerSet {m : ℕ+} {I : Set S} (hI : IsMIdeal m I) : IsLowerSet I :=
  hI.1.isLowerSet

theorem IsMIdeal.mem_of_le {m : ℕ+} {I : Set S} (hI : IsMIdeal m I) {a b : S}
    (ha : a ∈ I) (hba : b ≤ a) : b ∈ I :=
  hI.1.mem_of_le ha hba

/-- When $S$ is nonempty, `Set.univ` is an $m$-ideal for every $m \in \mathbb{N}_+$. -/
theorem isMIdeal_univ [Nonempty S] (m : ℕ+) : IsMIdeal m (Set.univ : Set S) :=
  ⟨isMLeftIdeal_univ m, isMRightIdeal_univ m⟩

/-- A subset $B \subseteq S$ is an *$m$-bi-ideal* ($m \in \mathbb{N}_+$) if $B$ is a nonempty
subsemigroup subset satisfying $B S^m B \subseteq B$ and $(B] = B$. -/
@[expose] def IsMBiIdeal (m : ℕ+) (B : Set S) : Prop :=
  IsSubsemigroupSet B ∧
    B * Semigroup.setMulPow (Set.univ : Set S) m * B ⊆ B ∧
    (lowerClosure B : Set S) = B

lemma isMBiIdeal_def (m : ℕ+) (B : Set S) :
    IsMBiIdeal m B =
      (IsSubsemigroupSet B ∧
        B * Semigroup.setMulPow (Set.univ : Set S) m * B ⊆ B ∧
        (lowerClosure B : Set S) = B) := rfl

@[simp, grind =]
theorem isMBiIdeal_iff {m : ℕ+} {B : Set S} :
    IsMBiIdeal m B ↔
      IsSubsemigroupSet B ∧
        B * Semigroup.setMulPow (Set.univ : Set S) m * B ⊆ B ∧
        (lowerClosure B : Set S) = B := Iff.rfl

theorem IsMBiIdeal.isSubsemigroupSet {m : ℕ+} {B : Set S} (hB : IsMBiIdeal m B) :
    IsSubsemigroupSet B := hB.1

theorem IsMBiIdeal.nonempty {m : ℕ+} {B : Set S} (hB : IsMBiIdeal m B) : B.Nonempty :=
  hB.1.nonempty

theorem IsMBiIdeal.mul_subset {m : ℕ+} {B : Set S} (hB : IsMBiIdeal m B) :
    B * Semigroup.setMulPow (Set.univ : Set S) m * B ⊆ B := hB.2.1

theorem IsMBiIdeal.lowerClosure_eq {m : ℕ+} {B : Set S} (hB : IsMBiIdeal m B) :
    (lowerClosure B : Set S) = B := hB.2.2

theorem IsMBiIdeal.isLowerSet {m : ℕ+} {B : Set S} (hB : IsMBiIdeal m B) : IsLowerSet B :=
  isLowerSet_iff_coe_lowerClosure_eq.mpr hB.lowerClosure_eq

theorem IsMBiIdeal.mem_of_le {m : ℕ+} {B : Set S} (hB : IsMBiIdeal m B) {a b : S}
    (ha : a ∈ B) (hba : b ≤ a) : b ∈ B :=
  hB.isLowerSet hba ha

/-- When $S$ is nonempty, `Set.univ` is an $m$-bi-ideal for every $m \in \mathbb{N}_+$. -/
theorem isMBiIdeal_univ [Nonempty S] (m : ℕ+) : IsMBiIdeal m (Set.univ : Set S) :=
  ⟨isSubsemigroupSet_univ, Set.subset_univ _, isLowerSet_univ.lowerClosure⟩

/-- A subset $I \subseteq S$ is an *$m$-interior ideal* ($m \in \mathbb{N}_+$) if $I$ is a nonempty
subsemigroup subset satisfying $S^m I S^m \subseteq I$ and $(I] = I$. -/
@[expose] def IsMInteriorIdeal (m : ℕ+) (I : Set S) : Prop :=
  IsSubsemigroupSet I ∧
    Semigroup.setMulPow (Set.univ : Set S) m * I * Semigroup.setMulPow (Set.univ : Set S) m ⊆ I ∧
    (lowerClosure I : Set S) = I

lemma isMInteriorIdeal_def (m : ℕ+) (I : Set S) :
    IsMInteriorIdeal m I =
      (IsSubsemigroupSet I ∧
        Semigroup.setMulPow (Set.univ : Set S) m * I *
          Semigroup.setMulPow (Set.univ : Set S) m ⊆ I ∧
        (lowerClosure I : Set S) = I) := rfl

@[simp, grind =]
theorem isMInteriorIdeal_iff {m : ℕ+} {I : Set S} :
    IsMInteriorIdeal m I ↔
      IsSubsemigroupSet I ∧
        Semigroup.setMulPow (Set.univ : Set S) m * I *
          Semigroup.setMulPow (Set.univ : Set S) m ⊆ I ∧
        (lowerClosure I : Set S) = I := Iff.rfl

theorem IsMInteriorIdeal.isSubsemigroupSet {m : ℕ+} {I : Set S} (hI : IsMInteriorIdeal m I) :
    IsSubsemigroupSet I := hI.1

theorem IsMInteriorIdeal.nonempty {m : ℕ+} {I : Set S} (hI : IsMInteriorIdeal m I) : I.Nonempty :=
  hI.1.nonempty

theorem IsMInteriorIdeal.mul_subset {m : ℕ+} {I : Set S} (hI : IsMInteriorIdeal m I) :
    Semigroup.setMulPow (Set.univ : Set S) m * I * Semigroup.setMulPow (Set.univ : Set S) m ⊆ I :=
  hI.2.1

theorem IsMInteriorIdeal.lowerClosure_eq {m : ℕ+} {I : Set S} (hI : IsMInteriorIdeal m I) :
    (lowerClosure I : Set S) = I := hI.2.2

theorem IsMInteriorIdeal.isLowerSet {m : ℕ+} {I : Set S} (hI : IsMInteriorIdeal m I) :
    IsLowerSet I :=
  isLowerSet_iff_coe_lowerClosure_eq.mpr hI.lowerClosure_eq

theorem IsMInteriorIdeal.mem_of_le {m : ℕ+} {I : Set S} (hI : IsMInteriorIdeal m I) {a b : S}
    (ha : a ∈ I) (hba : b ≤ a) : b ∈ I :=
  hI.isLowerSet hba ha

/-- When $S$ is nonempty, `Set.univ` is an $m$-interior ideal for every $m \in \mathbb{N}_+$. -/
theorem isMInteriorIdeal_univ [Nonempty S] (m : ℕ+) : IsMInteriorIdeal m (Set.univ : Set S) :=
  ⟨isSubsemigroupSet_univ, Set.subset_univ _, isLowerSet_univ.lowerClosure⟩

/-- A subset $Q \subseteq S$ is an *$m$-quasi-ideal* ($m \in \mathbb{N}_+$) if $Q$ is a nonempty
subsemigroup subset satisfying $(S^m Q] \cap (Q S^m] \subseteq Q$ and $(Q] = Q$. -/
@[expose] def IsMQuasiIdeal (m : ℕ+) (Q : Set S) : Prop :=
  IsSubsemigroupSet Q ∧
    (lowerClosure (Semigroup.setMulPow (Set.univ : Set S) m * Q) : Set S) ∩
      (lowerClosure (Q * Semigroup.setMulPow (Set.univ : Set S) m) : Set S) ⊆ Q ∧
    (lowerClosure Q : Set S) = Q

lemma isMQuasiIdeal_def (m : ℕ+) (Q : Set S) :
    IsMQuasiIdeal m Q =
      (IsSubsemigroupSet Q ∧
        (lowerClosure (Semigroup.setMulPow (Set.univ : Set S) m * Q) : Set S) ∩
          (lowerClosure (Q * Semigroup.setMulPow (Set.univ : Set S) m) : Set S) ⊆ Q ∧
        (lowerClosure Q : Set S) = Q) := rfl

@[simp, grind =]
theorem isMQuasiIdeal_iff {m : ℕ+} {Q : Set S} :
    IsMQuasiIdeal m Q ↔
      IsSubsemigroupSet Q ∧
        (lowerClosure (Semigroup.setMulPow (Set.univ : Set S) m * Q) : Set S) ∩
          (lowerClosure (Q * Semigroup.setMulPow (Set.univ : Set S) m) : Set S) ⊆ Q ∧
        (lowerClosure Q : Set S) = Q := Iff.rfl

theorem IsMQuasiIdeal.isSubsemigroupSet {m : ℕ+} {Q : Set S} (hQ : IsMQuasiIdeal m Q) :
    IsSubsemigroupSet Q := hQ.1

theorem IsMQuasiIdeal.nonempty {m : ℕ+} {Q : Set S} (hQ : IsMQuasiIdeal m Q) : Q.Nonempty :=
  hQ.1.nonempty

theorem IsMQuasiIdeal.inter_subset {m : ℕ+} {Q : Set S} (hQ : IsMQuasiIdeal m Q) :
    (lowerClosure (Semigroup.setMulPow (Set.univ : Set S) m * Q) : Set S) ∩
      (lowerClosure (Q * Semigroup.setMulPow (Set.univ : Set S) m) : Set S) ⊆ Q :=
  hQ.2.1

theorem IsMQuasiIdeal.lowerClosure_eq {m : ℕ+} {Q : Set S} (hQ : IsMQuasiIdeal m Q) :
    (lowerClosure Q : Set S) = Q := hQ.2.2

theorem IsMQuasiIdeal.isLowerSet {m : ℕ+} {Q : Set S} (hQ : IsMQuasiIdeal m Q) : IsLowerSet Q :=
  isLowerSet_iff_coe_lowerClosure_eq.mpr hQ.lowerClosure_eq

theorem IsMQuasiIdeal.mem_of_le {m : ℕ+} {Q : Set S} (hQ : IsMQuasiIdeal m Q) {a b : S}
    (ha : a ∈ Q) (hba : b ≤ a) : b ∈ Q :=
  hQ.isLowerSet hba ha

/-- When $S$ is nonempty, `Set.univ` is an $m$-quasi-ideal for every $m \in \mathbb{N}_+$. -/
theorem isMQuasiIdeal_univ [Nonempty S] (m : ℕ+) : IsMQuasiIdeal m (Set.univ : Set S) :=
  ⟨isSubsemigroupSet_univ, Set.subset_univ _, isLowerSet_univ.lowerClosure⟩

/-- An element $a \in S$ is *$m$-regular* ($m \in \mathbb{N}_+$) if $a \le a x a$ for some
$x \in S^m$. -/
@[expose] def IsMRegularElem (m : ℕ+) (a : S) : Prop :=
  ∃ x ∈ Semigroup.setMulPow (Set.univ : Set S) m, a ≤ a * x * a

lemma isMRegularElem_def (m : ℕ+) (a : S) :
    IsMRegularElem m a = (∃ x ∈ Semigroup.setMulPow (Set.univ : Set S) m, a ≤ a * x * a) := rfl

@[simp, grind =]
theorem isMRegularElem_iff {m : ℕ+} {a : S} :
    IsMRegularElem m a ↔ ∃ x ∈ Semigroup.setMulPow (Set.univ : Set S) m, a ≤ a * x * a := Iff.rfl

/-- An element $a \in S$ is $m$-regular if and only if $a \in (\{a\} S^m \{a\}]$. -/
theorem isMRegularElem_iff_mem_lowerClosure (m : ℕ+) (a : S) :
    IsMRegularElem m a ↔
      a ∈ (lowerClosure ({a} * Semigroup.setMulPow (Set.univ : Set S) m * {a}) : Set S) := by
  rw [isMRegularElem_iff, SetLike.mem_coe, mem_lowerClosure]
  refine ⟨fun ⟨x, hx, hle⟩ ↦ ⟨a * x * a, Set.mul_mem_mul (Set.mul_mem_mul rfl hx) rfl, hle⟩, ?_⟩
  rintro ⟨_, ⟨w, ⟨u, rfl, x, hx, rfl⟩, v, rfl, rfl⟩, hle⟩
  exact ⟨x, hx, hle⟩

/-- A nonempty subset $B \subseteq S$ is an *$m$-bi-interior ideal* ($m \in \mathbb{N}_+$) if
$(B S^m B] \cap (S^m B S^m] \subseteq B$ and $(B] = B$. -/
@[expose] def IsMBiInteriorIdeal (m : ℕ+) (B : Set S) : Prop :=
  B.Nonempty ∧
    (lowerClosure (B * Semigroup.setMulPow (Set.univ : Set S) m * B) : Set S) ∩
      (lowerClosure
        (Semigroup.setMulPow (Set.univ : Set S) m * B *
          Semigroup.setMulPow (Set.univ : Set S) m) : Set S) ⊆ B ∧
    (lowerClosure B : Set S) = B

lemma isMBiInteriorIdeal_def (m : ℕ+) (B : Set S) :
    IsMBiInteriorIdeal m B =
      (B.Nonempty ∧
        (lowerClosure (B * Semigroup.setMulPow (Set.univ : Set S) m * B) : Set S) ∩
          (lowerClosure
            (Semigroup.setMulPow (Set.univ : Set S) m * B *
              Semigroup.setMulPow (Set.univ : Set S) m) : Set S) ⊆ B ∧
        (lowerClosure B : Set S) = B) := rfl

@[simp, grind =]
theorem isMBiInteriorIdeal_iff {m : ℕ+} {B : Set S} :
    IsMBiInteriorIdeal m B ↔
      B.Nonempty ∧
        (lowerClosure (B * Semigroup.setMulPow (Set.univ : Set S) m * B) : Set S) ∩
          (lowerClosure
            (Semigroup.setMulPow (Set.univ : Set S) m * B *
              Semigroup.setMulPow (Set.univ : Set S) m) : Set S) ⊆ B ∧
        (lowerClosure B : Set S) = B := Iff.rfl

theorem IsMBiInteriorIdeal.nonempty {m : ℕ+} {B : Set S} (hB : IsMBiInteriorIdeal m B) :
    B.Nonempty := hB.1

theorem IsMBiInteriorIdeal.inter_subset {m : ℕ+} {B : Set S} (hB : IsMBiInteriorIdeal m B) :
    (lowerClosure (B * Semigroup.setMulPow (Set.univ : Set S) m * B) : Set S) ∩
      (lowerClosure
        (Semigroup.setMulPow (Set.univ : Set S) m * B *
          Semigroup.setMulPow (Set.univ : Set S) m) : Set S) ⊆ B :=
  hB.2.1

theorem IsMBiInteriorIdeal.lowerClosure_eq {m : ℕ+} {B : Set S} (hB : IsMBiInteriorIdeal m B) :
    (lowerClosure B : Set S) = B := hB.2.2

theorem IsMBiInteriorIdeal.isLowerSet {m : ℕ+} {B : Set S} (hB : IsMBiInteriorIdeal m B) :
    IsLowerSet B :=
  isLowerSet_iff_coe_lowerClosure_eq.mpr hB.lowerClosure_eq

theorem IsMBiInteriorIdeal.mem_of_le {m : ℕ+} {B : Set S} (hB : IsMBiInteriorIdeal m B) {a b : S}
    (ha : a ∈ B) (hba : b ≤ a) : b ∈ B :=
  hB.isLowerSet hba ha

/-- When $S$ is nonempty, `Set.univ` is an $m$-bi-interior ideal for every $m \in \mathbb{N}_+$. -/
theorem isMBiInteriorIdeal_univ [Nonempty S] (m : ℕ+) :
    IsMBiInteriorIdeal m (Set.univ : Set S) :=
  ⟨Set.univ_nonempty, Set.subset_univ _, isLowerSet_univ.lowerClosure⟩

end SubsetPredicates

section CarrierPredicates

/-- A partially ordered semigroup $S$ is *$m$-left-simple* ($m \in \mathbb{N}_+$) if every
$m$-left ideal of $S$ equals `Set.univ`. -/
@[expose] def IsMLeftSimple (S : Type*) [Semigroup S] [PartialOrder S] (m : ℕ+) : Prop :=
  ∀ ⦃L : Set S⦄, IsMLeftIdeal m L → L = Set.univ

lemma isMLeftSimple_def (S : Type*) [Semigroup S] [PartialOrder S] (m : ℕ+) :
    IsMLeftSimple S m = (∀ ⦃L : Set S⦄, IsMLeftIdeal m L → L = Set.univ) := rfl

@[simp, grind =]
theorem isMLeftSimple_iff {S : Type*} [Semigroup S] [PartialOrder S] {m : ℕ+} :
    IsMLeftSimple S m ↔ ∀ ⦃L : Set S⦄, IsMLeftIdeal m L → L = Set.univ := Iff.rfl

theorem IsMLeftSimple.eq_univ {S : Type*} [Semigroup S] [PartialOrder S] {m : ℕ+}
    (hS : IsMLeftSimple S m) {L : Set S} (hL : IsMLeftIdeal m L) : L = Set.univ :=
  hS hL

/-- $S$ is $m$-left-simple if and only if $S$ has no proper $m$-left ideal. -/
theorem isMLeftSimple_iff_not_exists_ssubset {S : Type*} [Semigroup S] [PartialOrder S] {m : ℕ+} :
    IsMLeftSimple S m ↔ ¬ ∃ L : Set S, IsMLeftIdeal m L ∧ L ⊂ Set.univ := by
  simp only [isMLeftSimple_iff, Set.ssubset_univ_iff]
  push Not
  rfl

/-- A partially ordered semigroup $S$ is *$m$-right-simple* ($m \in \mathbb{N}_+$) if every
$m$-right ideal of $S$ equals `Set.univ`. -/
@[expose] def IsMRightSimple (S : Type*) [Semigroup S] [PartialOrder S] (m : ℕ+) : Prop :=
  ∀ ⦃R : Set S⦄, IsMRightIdeal m R → R = Set.univ

lemma isMRightSimple_def (S : Type*) [Semigroup S] [PartialOrder S] (m : ℕ+) :
    IsMRightSimple S m = (∀ ⦃R : Set S⦄, IsMRightIdeal m R → R = Set.univ) := rfl

@[simp, grind =]
theorem isMRightSimple_iff {S : Type*} [Semigroup S] [PartialOrder S] {m : ℕ+} :
    IsMRightSimple S m ↔ ∀ ⦃R : Set S⦄, IsMRightIdeal m R → R = Set.univ := Iff.rfl

theorem IsMRightSimple.eq_univ {S : Type*} [Semigroup S] [PartialOrder S] {m : ℕ+}
    (hS : IsMRightSimple S m) {R : Set S} (hR : IsMRightIdeal m R) : R = Set.univ :=
  hS hR

/-- $S$ is $m$-right-simple if and only if $S$ has no proper $m$-right ideal. -/
theorem isMRightSimple_iff_not_exists_ssubset {S : Type*} [Semigroup S] [PartialOrder S] {m : ℕ+} :
    IsMRightSimple S m ↔ ¬ ∃ R : Set S, IsMRightIdeal m R ∧ R ⊂ Set.univ := by
  simp only [isMRightSimple_iff, Set.ssubset_univ_iff]
  push Not
  rfl

/-- A partially ordered semigroup $S$ is *$m$-simple* ($m \in \mathbb{N}_+$) if it is both
$m$-left-simple and $m$-right-simple. -/
@[expose] def IsMSimple (S : Type*) [Semigroup S] [PartialOrder S] (m : ℕ+) : Prop :=
  IsMLeftSimple S m ∧ IsMRightSimple S m

lemma isMSimple_def (S : Type*) [Semigroup S] [PartialOrder S] (m : ℕ+) :
    IsMSimple S m = (IsMLeftSimple S m ∧ IsMRightSimple S m) := rfl

@[simp, grind =]
theorem isMSimple_iff {S : Type*} [Semigroup S] [PartialOrder S] {m : ℕ+} :
    IsMSimple S m ↔ IsMLeftSimple S m ∧ IsMRightSimple S m := Iff.rfl

theorem IsMSimple.isMLeftSimple {S : Type*} [Semigroup S] [PartialOrder S] {m : ℕ+}
    (hS : IsMSimple S m) : IsMLeftSimple S m := hS.1

theorem IsMSimple.isMRightSimple {S : Type*} [Semigroup S] [PartialOrder S] {m : ℕ+}
    (hS : IsMSimple S m) : IsMRightSimple S m := hS.2

theorem IsMSimple.eq_univ_of_isMIdeal {S : Type*} [Semigroup S] [PartialOrder S] {m : ℕ+}
    (hS : IsMSimple S m) {I : Set S} (hI : IsMIdeal m I) : I = Set.univ :=
  hS.1 hI.1

/-- A partially ordered semigroup $S$ is *$m$-regular* ($m \in \mathbb{N}_+$) if every element of
$S$ is $m$-regular. -/
@[expose] def IsMRegular (S : Type*) [Semigroup S] [PartialOrder S] (m : ℕ+) : Prop :=
  ∀ a : S, IsMRegularElem m a

lemma isMRegular_def (S : Type*) [Semigroup S] [PartialOrder S] (m : ℕ+) :
    IsMRegular S m = ∀ a : S, IsMRegularElem m a := rfl

@[simp, grind =]
theorem isMRegular_iff {S : Type*} [Semigroup S] [PartialOrder S] {m : ℕ+} :
    IsMRegular S m ↔ ∀ a : S, IsMRegularElem m a := Iff.rfl

theorem IsMRegular.isMRegularElem {S : Type*} [Semigroup S] [PartialOrder S] {m : ℕ+}
    (hS : IsMRegular S m) (a : S) : IsMRegularElem m a := hS a

/-- $S$ is $m$-regular if and only if $a \in (\{a\} S^m \{a\}]$ for every $a \in S$. -/
theorem isMRegular_iff_forall_mem_lowerClosure (S : Type*) [Semigroup S] [PartialOrder S]
    (m : ℕ+) :
    IsMRegular S m ↔
      ∀ a : S, a ∈ (lowerClosure ({a} * Semigroup.setMulPow (Set.univ : Set S) m * {a}) : Set S) :=
  forall_congr' fun a ↦ isMRegularElem_iff_mem_lowerClosure m a

/-- In an $m$-regular partially ordered semigroup $S$, every subset $A \subseteq S$ satisfies
$A \subseteq (A S^m A]$. -/
theorem IsMRegular.subset_coe_lowerClosure_mul {S : Type*} [Semigroup S] [PartialOrder S]
    {m : ℕ+} (hS : IsMRegular S m) (A : Set S) :
    A ⊆ (lowerClosure (A * Semigroup.setMulPow (Set.univ : Set S) m * A) : Set S) := by
  intro a ha
  obtain ⟨x, hx, hle⟩ := hS a
  exact mem_lowerClosure.mpr ⟨a * x * a, Set.mul_mem_mul (Set.mul_mem_mul ha hx) ha, hle⟩

/-- A partially ordered semigroup $S$ is *$m$-bi-interior-simple* ($m \in \mathbb{N}_+$) if every
$m$-bi-interior ideal of $S$ equals `Set.univ`. -/
@[expose] def IsMBiInteriorSimple (S : Type*) [Semigroup S] [PartialOrder S] (m : ℕ+) : Prop :=
  ∀ ⦃B : Set S⦄, IsMBiInteriorIdeal m B → B = Set.univ

lemma isMBiInteriorSimple_def (S : Type*) [Semigroup S] [PartialOrder S] (m : ℕ+) :
    IsMBiInteriorSimple S m = (∀ ⦃B : Set S⦄, IsMBiInteriorIdeal m B → B = Set.univ) := rfl

@[simp, grind =]
theorem isMBiInteriorSimple_iff {S : Type*} [Semigroup S] [PartialOrder S] {m : ℕ+} :
    IsMBiInteriorSimple S m ↔ ∀ ⦃B : Set S⦄, IsMBiInteriorIdeal m B → B = Set.univ := Iff.rfl

theorem IsMBiInteriorSimple.eq_univ {S : Type*} [Semigroup S] [PartialOrder S] {m : ℕ+}
    (hS : IsMBiInteriorSimple S m) {B : Set S} (hB : IsMBiInteriorIdeal m B) : B = Set.univ :=
  hS hB

/-- $S$ is $m$-bi-interior-simple if and only if $S$ has no proper $m$-bi-interior ideal. -/
theorem isMBiInteriorSimple_iff_not_exists_ssubset {S : Type*} [Semigroup S] [PartialOrder S]
    {m : ℕ+} :
    IsMBiInteriorSimple S m ↔ ¬ ∃ B : Set S, IsMBiInteriorIdeal m B ∧ B ⊂ Set.univ := by
  simp only [isMBiInteriorSimple_iff, Set.ssubset_univ_iff]
  push Not
  rfl

end CarrierPredicates

end Papers.arxiv_2208_05276
