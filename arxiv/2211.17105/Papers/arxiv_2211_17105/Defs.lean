module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shudi Liang, Xue-ping Wang, "Constructing
   2-uninorms on bounded lattices by using additive generators", arXiv:2211.17105,
   https://arxiv.org/abs/2211.17105. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Operations
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Comparable
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Order.Bounds.Basic

/-!
# Preliminaries: Bounded-Lattice Aggregation Operators, Pseudo-Inverses, and Summands

This module formalizes Section 2 (Preliminaries) of Shudi Liang and Xue-ping Wang,
"Constructing 2-uninorms on bounded lattices by using additive generators" (`arXiv:2211.17105v1`),
under standard Lean axioms.

## Main declarations

- **Comparability and incomparability sets**: `AreComparable` and `incompSet` ($I_a$) on partially
  ordered sets, together with membership, symmetry, and equivalence lemmas against `IncompRel`.
- **Bounded-lattice aggregation operators**: characteristic predicates `IsLatticeTNorm`,
  `IsLatticeSNorm`, `IsUninorm`, `IsNullnorm`, `IsUniNullnorm`, `IsNullUninorm`, and
  `IsTwoUninorm`, along with `_def`/`_iff` unfolding lemmas, structural projections, and the
  special-case reductions of 2-uninorms (`IsTwoUninorm.isUniNullnorm`,
  `IsTwoUninorm.isNullUninorm`, `IsTwoUninorm.isUninorm_of_eq_top`,
  `IsTwoUninorm.isUninorm_of_eq_bot`, `IsTwoUninorm.isNullnorm`).
- **Pseudo-inverses on bounded lattices**: `incPseudoInv` (for monotone functions) and
  `decPseudoInv` (for antitone functions) mapping into an arbitrary bounded lattice `L`, together
  with exact range inversion, boundary clamping, greatest-lower-bound / least-upper-bound
  characterizations, comparability-conditional monotonicity/antitonicity, and negation duality.
- **Summands in extended reals**: `IsStrictSummand` (strict inequality $a b > 0$) and `IsSummand`
  (non-strict inequality $a b \ge 0$), together with reflexivity on nonzero elements, positivity of
  $x a$, closure under same-sign addition, and negation invariance.

## Source correspondence

From `main.tex` (`arXiv:2211.17105v1`, Section `\label{sec2}`):
- Order comparability and $I_a$: `AreComparable`, `incompSet`.
- `\label{def1}`: `IsLatticeTNorm`, `IsLatticeSNorm`.
- `\label{def2.2}`: `IsUninorm`, `isLatticeTNorm_iff_isUninorm_top`,
  `isLatticeSNorm_iff_isUninorm_bot`.
- `\label{def2.3}`: `IsNullnorm`, `isLatticeTNorm_iff_isNullnorm_bot`,
  `isLatticeSNorm_iff_isNullnorm_top`.
- `\label{def-1}` and `\label{def-2}`: `incPseudoInv`, `decPseudoInv`.
- Summands and `\label{ex-1}`: `IsStrictSummand`, `IsSummand`, `not_isSummand_zero`,
  `isSummand_self`, `IsSummand.mul_pos`.
- `\label{def2.6}`: `IsUniNullnorm`, `IsNullUninorm`.
- `\label{def2.7}`: `IsTwoUninorm`.
- `\label{remar2.2}`: `IsTwoUninorm.isUniNullnorm`, `IsTwoUninorm.isNullUninorm`,
  `IsTwoUninorm.isUninorm_of_eq_top`, `IsTwoUninorm.isUninorm_of_eq_bot`,
  `IsTwoUninorm.isNullnorm`.

## Formalization Notes

- **Summand strict-positivity condition (`arXiv:2211.17105v1`, Section 2, Definition 2.5 and
  Remark `\label{ex-1}`)**: Definition 2.5 literally requires $a b > 0$ in `∃ b ∈ A, x = a + b ∧
  0 < a * b` (`IsStrictSummand`), yet Remark `\label{ex-1}` states that every nonzero $x \in A$
  is a summand of itself (and Section 3 invokes this fact). For any nonzero real $x \in A$ with
  $0 \in A$, the unique $b \in \overline{\mathbb{R}}$ satisfying $x = x + b$ is $b = 0$, giving
  $x \cdot b = 0 \not> 0$ (`not_isStrictSummand_self_coe`). Weakening $a b > 0$ to $a b \ge 0$
  (`IsSummand`) makes `isSummand_self` true for all nonzero $x \in A$ while preserving
  `IsSummand.mul_pos` ($x a > 0$).
-/

@[expose] public section

namespace Papers.arxiv_2211_17105

/-! ### Comparability and incomparability sets -/

section Comparability

variable {L : Type*}

/-- Two elements `x` and `y` in an ordered type are comparable if `x ≤ y` or `y ≤ x`. -/
def AreComparable [LE L] (x y : L) : Prop :=
  x ≤ y ∨ y ≤ x

/-- Definitional equality for `AreComparable`. -/
lemma areComparable_def [LE L] (x y : L) :
    AreComparable x y = (x ≤ y ∨ y ≤ x) := rfl

/-- Characterization of `AreComparable`. -/
@[simp, grind =]
lemma areComparable_iff [LE L] {x y : L} :
    AreComparable x y ↔ x ≤ y ∨ y ≤ x := Iff.rfl

/-- Two elements are comparable if and only if they are not incomparable. -/
lemma areComparable_iff_not_incompRel [LE L] {x y : L} :
    AreComparable x y ↔ ¬ IncompRel (· ≤ ·) x y := by
  rw [areComparable_iff, IncompRel, not_and_or, not_not, not_not]

/-- Two elements are not comparable if and only if `IncompRel (· ≤ ·)` holds. -/
lemma not_areComparable_iff_incompRel [LE L] {x y : L} :
    ¬ AreComparable x y ↔ IncompRel (· ≤ ·) x y := by
  rw [areComparable_iff_not_incompRel, not_not]

/-- Comparability is reflexive in a preorder. -/
lemma AreComparable.refl [Preorder L] (x : L) : AreComparable x x :=
  Or.inl le_rfl

/-- Comparability is symmetric. -/
lemma AreComparable.symm [LE L] {x y : L} (h : AreComparable x y) : AreComparable y x :=
  Or.symm h

/-- Symmetry equivalence for `AreComparable`. -/
lemma areComparable_comm [LE L] {x y : L} : AreComparable x y ↔ AreComparable y x :=
  or_comm

/-- Comparability holds when `x ≤ y`. -/
lemma AreComparable.of_le [LE L] {x y : L} (h : x ≤ y) : AreComparable x y :=
  Or.inl h

/-- Comparability holds when `y ≤ x`. -/
lemma AreComparable.of_ge [LE L] {x y : L} (h : y ≤ x) : AreComparable x y :=
  Or.inr h

/-- In a linear order, any two elements are comparable. -/
lemma areComparable_of_linear [LinearOrder L] (x y : L) : AreComparable x y :=
  le_total x y

/-- The bottom element is comparable with every element on the left. -/
lemma areComparable_bot_left [LE L] [OrderBot L] (x : L) : AreComparable (⊥ : L) x :=
  Or.inl bot_le

/-- The bottom element is comparable with every element on the right. -/
lemma areComparable_bot_right [LE L] [OrderBot L] (x : L) : AreComparable x (⊥ : L) :=
  Or.inr bot_le

/-- The top element is comparable with every element on the left. -/
lemma areComparable_top_left [LE L] [OrderTop L] (x : L) : AreComparable (⊤ : L) x :=
  Or.inr le_top

/-- The top element is comparable with every element on the right. -/
lemma areComparable_top_right [LE L] [OrderTop L] (x : L) : AreComparable x (⊤ : L) :=
  Or.inl le_top

/-- The set $I_a = \{x \in L : x \parallel a\}$ of elements incomparable with `a`. -/
def incompSet [LE L] (a : L) : Set L :=
  {x : L | IncompRel (· ≤ ·) x a}

/-- Definitional equality for `incompSet`. -/
lemma incompSet_def [LE L] (a : L) :
    incompSet a = {x : L | IncompRel (· ≤ ·) x a} := rfl

/-- Membership characterization for `incompSet`. -/
@[simp, grind =]
lemma mem_incompSet_iff [LE L] {a x : L} :
    x ∈ incompSet a ↔ IncompRel (· ≤ ·) x a := Iff.rfl

/-- An element belongs to `incompSet a` iff it is not comparable with `a`. -/
lemma mem_incompSet_iff_not_areComparable [LE L] {a x : L} :
    x ∈ incompSet a ↔ ¬ AreComparable x a :=
  not_areComparable_iff_incompRel.symm

/-- An element does not belong to `incompSet a` iff it is comparable with `a`. -/
lemma not_mem_incompSet_iff_areComparable [LE L] {a x : L} :
    x ∉ incompSet a ↔ AreComparable x a := by
  rw [mem_incompSet_iff_not_areComparable, not_not]

/-- Membership in `incompSet` is symmetric. -/
lemma mem_incompSet_comm [LE L] {a x : L} :
    x ∈ incompSet a ↔ a ∈ incompSet x := by
  simp only [mem_incompSet_iff, incompRel_comm]

/-- No element is incomparable with itself. -/
lemma not_mem_incompSet_self [Preorder L] (a : L) : a ∉ incompSet a :=
  fun h ↦ h.1 le_rfl

/-- If `x ≤ a`, then `x ∉ incompSet a`. -/
lemma not_mem_incompSet_of_le [LE L] {a x : L} (h : x ≤ a) : x ∉ incompSet a :=
  fun hx ↦ hx.1 h

/-- If `a ≤ x`, then `x ∉ incompSet a`. -/
lemma not_mem_incompSet_of_ge [LE L] {a x : L} (h : a ≤ x) : x ∉ incompSet a :=
  fun hx ↦ hx.2 h

/-- The bottom element never belongs to `incompSet a`. -/
lemma not_mem_incompSet_bot [LE L] [OrderBot L] (a : L) : (⊥ : L) ∉ incompSet a :=
  not_mem_incompSet_of_le bot_le

/-- The top element never belongs to `incompSet a`. -/
lemma not_mem_incompSet_top [LE L] [OrderTop L] (a : L) : (⊤ : L) ∉ incompSet a :=
  not_mem_incompSet_of_ge le_top

end Comparability

/-! ### Bounded-lattice aggregation operators -/

section AggregationOperators

variable {L : Type*} [Lattice L]

/-- A binary operation `T` on a bounded lattice `L` is a t-norm if it is commutative,
associative, monotone in both arguments, and satisfies `T x ⊤ = x` for all `x : L`. -/
def IsLatticeTNorm [BoundedOrder L] (T : L → L → L) : Prop :=
  (∀ x y, T x y = T y x) ∧
  (∀ x y z, T (T x y) z = T x (T y z)) ∧
  (∀ x₁ x₂ y₁ y₂, x₁ ≤ x₂ → y₁ ≤ y₂ → T x₁ y₁ ≤ T x₂ y₂) ∧
  (∀ x, T x ⊤ = x)

/-- Definitional equality for `IsLatticeTNorm`. -/
lemma isLatticeTNorm_def [BoundedOrder L] (T : L → L → L) :
    IsLatticeTNorm T =
      ((∀ x y, T x y = T y x) ∧
      (∀ x y z, T (T x y) z = T x (T y z)) ∧
      (∀ x₁ x₂ y₁ y₂, x₁ ≤ x₂ → y₁ ≤ y₂ → T x₁ y₁ ≤ T x₂ y₂) ∧
      (∀ x, T x ⊤ = x)) := rfl

/-- Characterization of `IsLatticeTNorm`. -/
@[simp, grind =]
lemma isLatticeTNorm_iff [BoundedOrder L] {T : L → L → L} :
    IsLatticeTNorm T ↔
      (∀ x y, T x y = T y x) ∧
      (∀ x y z, T (T x y) z = T x (T y z)) ∧
      (∀ x₁ x₂ y₁ y₂, x₁ ≤ x₂ → y₁ ≤ y₂ → T x₁ y₁ ≤ T x₂ y₂) ∧
      (∀ x, T x ⊤ = x) := Iff.rfl

/-- Commutativity of a lattice t-norm. -/
lemma IsLatticeTNorm.comm [BoundedOrder L] {T : L → L → L} (h : IsLatticeTNorm T) (x y : L) :
    T x y = T y x :=
  h.1 x y

/-- Associativity of a lattice t-norm. -/
lemma IsLatticeTNorm.assoc [BoundedOrder L] {T : L → L → L} (h : IsLatticeTNorm T) (x y z : L) :
    T (T x y) z = T x (T y z) :=
  h.2.1 x y z

/-- Joint monotonicity of a lattice t-norm. -/
lemma IsLatticeTNorm.mono [BoundedOrder L] {T : L → L → L} (h : IsLatticeTNorm T)
    {x₁ x₂ y₁ y₂ : L} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : T x₁ y₁ ≤ T x₂ y₂ :=
  h.2.2.1 x₁ x₂ y₁ y₂ hx hy

/-- Left monotonicity of a lattice t-norm. -/
lemma IsLatticeTNorm.mono_left [BoundedOrder L] {T : L → L → L} (h : IsLatticeTNorm T)
    {x₁ x₂ : L} (hx : x₁ ≤ x₂) (y : L) : T x₁ y ≤ T x₂ y :=
  h.mono hx le_rfl

/-- Right monotonicity of a lattice t-norm. -/
lemma IsLatticeTNorm.mono_right [BoundedOrder L] {T : L → L → L} (h : IsLatticeTNorm T)
    (x : L) {y₁ y₂ : L} (hy : y₁ ≤ y₂) : T x y₁ ≤ T x y₂ :=
  h.mono le_rfl hy

/-- Right neutral element `⊤` of a lattice t-norm. -/
lemma IsLatticeTNorm.top_right [BoundedOrder L] {T : L → L → L} (h : IsLatticeTNorm T) (x : L) :
    T x ⊤ = x :=
  h.2.2.2 x

/-- Left neutral element `⊤` of a lattice t-norm. -/
lemma IsLatticeTNorm.top_left [BoundedOrder L] {T : L → L → L} (h : IsLatticeTNorm T) (x : L) :
    T ⊤ x = x := by
  rw [h.comm, h.top_right]

/-- A lattice t-norm satisfies `T x y ≤ x`. -/
lemma IsLatticeTNorm.le_left [BoundedOrder L] {T : L → L → L} (h : IsLatticeTNorm T) (x y : L) :
    T x y ≤ x := by
  calc
    T x y ≤ T x ⊤ := h.mono_right x le_top
    _ = x := h.top_right x

/-- A lattice t-norm satisfies `T x y ≤ y`. -/
lemma IsLatticeTNorm.le_right [BoundedOrder L] {T : L → L → L} (h : IsLatticeTNorm T) (x y : L) :
    T x y ≤ y := by
  rw [h.comm]
  exact h.le_left y x

/-- Right absorbing element `⊥` of a lattice t-norm. -/
lemma IsLatticeTNorm.bot_right [BoundedOrder L] {T : L → L → L} (h : IsLatticeTNorm T) (x : L) :
    T x ⊥ = ⊥ :=
  le_bot_iff.mp (h.le_right x ⊥)

/-- Left absorbing element `⊥` of a lattice t-norm. -/
lemma IsLatticeTNorm.bot_left [BoundedOrder L] {T : L → L → L} (h : IsLatticeTNorm T) (x : L) :
    T ⊥ x = ⊥ :=
  le_bot_iff.mp (h.le_left ⊥ x)

/-- A binary operation `S` on a bounded lattice `L` is a t-conorm (s-norm) if it is commutative,
associative, monotone in both arguments, and satisfies `S x ⊥ = x` for all `x : L`. -/
def IsLatticeSNorm [BoundedOrder L] (S : L → L → L) : Prop :=
  (∀ x y, S x y = S y x) ∧
  (∀ x y z, S (S x y) z = S x (S y z)) ∧
  (∀ x₁ x₂ y₁ y₂, x₁ ≤ x₂ → y₁ ≤ y₂ → S x₁ y₁ ≤ S x₂ y₂) ∧
  (∀ x, S x ⊥ = x)

/-- Definitional equality for `IsLatticeSNorm`. -/
lemma isLatticeSNorm_def [BoundedOrder L] (S : L → L → L) :
    IsLatticeSNorm S =
      ((∀ x y, S x y = S y x) ∧
      (∀ x y z, S (S x y) z = S x (S y z)) ∧
      (∀ x₁ x₂ y₁ y₂, x₁ ≤ x₂ → y₁ ≤ y₂ → S x₁ y₁ ≤ S x₂ y₂) ∧
      (∀ x, S x ⊥ = x)) := rfl

/-- Characterization of `IsLatticeSNorm`. -/
@[simp, grind =]
lemma isLatticeSNorm_iff [BoundedOrder L] {S : L → L → L} :
    IsLatticeSNorm S ↔
      (∀ x y, S x y = S y x) ∧
      (∀ x y z, S (S x y) z = S x (S y z)) ∧
      (∀ x₁ x₂ y₁ y₂, x₁ ≤ x₂ → y₁ ≤ y₂ → S x₁ y₁ ≤ S x₂ y₂) ∧
      (∀ x, S x ⊥ = x) := Iff.rfl

/-- Commutativity of a lattice t-conorm. -/
lemma IsLatticeSNorm.comm [BoundedOrder L] {S : L → L → L} (h : IsLatticeSNorm S) (x y : L) :
    S x y = S y x :=
  h.1 x y

/-- Associativity of a lattice t-conorm. -/
lemma IsLatticeSNorm.assoc [BoundedOrder L] {S : L → L → L} (h : IsLatticeSNorm S) (x y z : L) :
    S (S x y) z = S x (S y z) :=
  h.2.1 x y z

/-- Joint monotonicity of a lattice t-conorm. -/
lemma IsLatticeSNorm.mono [BoundedOrder L] {S : L → L → L} (h : IsLatticeSNorm S)
    {x₁ x₂ y₁ y₂ : L} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : S x₁ y₁ ≤ S x₂ y₂ :=
  h.2.2.1 x₁ x₂ y₁ y₂ hx hy

/-- Left monotonicity of a lattice t-conorm. -/
lemma IsLatticeSNorm.mono_left [BoundedOrder L] {S : L → L → L} (h : IsLatticeSNorm S)
    {x₁ x₂ : L} (hx : x₁ ≤ x₂) (y : L) : S x₁ y ≤ S x₂ y :=
  h.mono hx le_rfl

/-- Right monotonicity of a lattice t-conorm. -/
lemma IsLatticeSNorm.mono_right [BoundedOrder L] {S : L → L → L} (h : IsLatticeSNorm S)
    (x : L) {y₁ y₂ : L} (hy : y₁ ≤ y₂) : S x y₁ ≤ S x y₂ :=
  h.mono le_rfl hy

/-- Right neutral element `⊥` of a lattice t-conorm. -/
lemma IsLatticeSNorm.bot_right [BoundedOrder L] {S : L → L → L} (h : IsLatticeSNorm S) (x : L) :
    S x ⊥ = x :=
  h.2.2.2 x

/-- Left neutral element `⊥` of a lattice t-conorm. -/
lemma IsLatticeSNorm.bot_left [BoundedOrder L] {S : L → L → L} (h : IsLatticeSNorm S) (x : L) :
    S ⊥ x = x := by
  rw [h.comm, h.bot_right]

/-- A lattice t-conorm satisfies `x ≤ S x y`. -/
lemma IsLatticeSNorm.left_le [BoundedOrder L] {S : L → L → L} (h : IsLatticeSNorm S) (x y : L) :
    x ≤ S x y := by
  calc
    x = S x ⊥ := (h.bot_right x).symm
    _ ≤ S x y := h.mono_right x bot_le

/-- A lattice t-conorm satisfies `y ≤ S x y`. -/
lemma IsLatticeSNorm.right_le [BoundedOrder L] {S : L → L → L} (h : IsLatticeSNorm S) (x y : L) :
    y ≤ S x y := by
  rw [h.comm]
  exact h.left_le y x

/-- Right absorbing element `⊤` of a lattice t-conorm. -/
lemma IsLatticeSNorm.top_right [BoundedOrder L] {S : L → L → L} (h : IsLatticeSNorm S) (x : L) :
    S x ⊤ = ⊤ :=
  top_le_iff.mp (h.right_le x ⊤)

/-- Left absorbing element `⊤` of a lattice t-conorm. -/
lemma IsLatticeSNorm.top_left [BoundedOrder L] {S : L → L → L} (h : IsLatticeSNorm S) (x : L) :
    S ⊤ x = ⊤ :=
  top_le_iff.mp (h.left_le ⊤ x)

/-- A binary operation `U` on a lattice `L` is a uninorm with neutral element `e : L` if it is
commutative, associative, monotone in both arguments, and satisfies `U e x = x` for all `x : L`. -/
def IsUninorm (U : L → L → L) (e : L) : Prop :=
  (∀ x y, U x y = U y x) ∧
  (∀ x y z, U (U x y) z = U x (U y z)) ∧
  (∀ x₁ x₂ y₁ y₂, x₁ ≤ x₂ → y₁ ≤ y₂ → U x₁ y₁ ≤ U x₂ y₂) ∧
  (∀ x, U e x = x)

/-- Definitional equality for `IsUninorm`. -/
lemma isUninorm_def (U : L → L → L) (e : L) :
    IsUninorm U e =
      ((∀ x y, U x y = U y x) ∧
      (∀ x y z, U (U x y) z = U x (U y z)) ∧
      (∀ x₁ x₂ y₁ y₂, x₁ ≤ x₂ → y₁ ≤ y₂ → U x₁ y₁ ≤ U x₂ y₂) ∧
      (∀ x, U e x = x)) := rfl

/-- Characterization of `IsUninorm`. -/
@[simp, grind =]
lemma isUninorm_iff {U : L → L → L} {e : L} :
    IsUninorm U e ↔
      (∀ x y, U x y = U y x) ∧
      (∀ x y z, U (U x y) z = U x (U y z)) ∧
      (∀ x₁ x₂ y₁ y₂, x₁ ≤ x₂ → y₁ ≤ y₂ → U x₁ y₁ ≤ U x₂ y₂) ∧
      (∀ x, U e x = x) := Iff.rfl

/-- Commutativity of a uninorm. -/
lemma IsUninorm.comm {U : L → L → L} {e : L} (h : IsUninorm U e) (x y : L) :
    U x y = U y x :=
  h.1 x y

/-- Associativity of a uninorm. -/
lemma IsUninorm.assoc {U : L → L → L} {e : L} (h : IsUninorm U e) (x y z : L) :
    U (U x y) z = U x (U y z) :=
  h.2.1 x y z

/-- Joint monotonicity of a uninorm. -/
lemma IsUninorm.mono {U : L → L → L} {e : L} (h : IsUninorm U e)
    {x₁ x₂ y₁ y₂ : L} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : U x₁ y₁ ≤ U x₂ y₂ :=
  h.2.2.1 x₁ x₂ y₁ y₂ hx hy

/-- Left monotonicity of a uninorm. -/
lemma IsUninorm.mono_left {U : L → L → L} {e : L} (h : IsUninorm U e)
    {x₁ x₂ : L} (hx : x₁ ≤ x₂) (y : L) : U x₁ y ≤ U x₂ y :=
  h.mono hx le_rfl

/-- Right monotonicity of a uninorm. -/
lemma IsUninorm.mono_right {U : L → L → L} {e : L} (h : IsUninorm U e)
    (x : L) {y₁ y₂ : L} (hy : y₁ ≤ y₂) : U x y₁ ≤ U x y₂ :=
  h.mono le_rfl hy

/-- Left neutral element property of a uninorm. -/
lemma IsUninorm.neutral_left {U : L → L → L} {e : L} (h : IsUninorm U e) (x : L) :
    U e x = x :=
  h.2.2.2 x

/-- Right neutral element property of a uninorm. -/
lemma IsUninorm.neutral_right {U : L → L → L} {e : L} (h : IsUninorm U e) (x : L) :
    U x e = x := by
  rw [h.comm, h.neutral_left]

/-- A binary operation on a bounded lattice is a t-norm iff it is a uninorm with neutral
element `⊤`. -/
lemma isLatticeTNorm_iff_isUninorm_top [BoundedOrder L] {T : L → L → L} :
    IsLatticeTNorm T ↔ IsUninorm T ⊤ := by
  constructor
  · intro h
    exact ⟨h.comm, h.assoc, fun _ _ _ _ hx hy ↦ h.mono hx hy, h.top_left⟩
  · intro h
    exact ⟨h.comm, h.assoc, fun _ _ _ _ hx hy ↦ h.mono hx hy, h.neutral_right⟩

/-- A binary operation on a bounded lattice is a t-conorm iff it is a uninorm with neutral
element `⊥`. -/
lemma isLatticeSNorm_iff_isUninorm_bot [BoundedOrder L] {S : L → L → L} :
    IsLatticeSNorm S ↔ IsUninorm S ⊥ := by
  constructor
  · intro h
    exact ⟨h.comm, h.assoc, fun _ _ _ _ hx hy ↦ h.mono hx hy, h.bot_left⟩
  · intro h
    exact ⟨h.comm, h.assoc, fun _ _ _ _ hx hy ↦ h.mono hx hy, h.neutral_right⟩

/-- A binary operation `V` on a bounded lattice `L` is a nullnorm with zero element `a : L` if
it is commutative, associative, monotone in both arguments, and satisfies `V x ⊥ = x` on
`Set.Icc ⊥ a` and `V x ⊤ = x` on `Set.Icc a ⊤`. -/
def IsNullnorm [BoundedOrder L] (V : L → L → L) (a : L) : Prop :=
  (∀ x y, V x y = V y x) ∧
  (∀ x y z, V (V x y) z = V x (V y z)) ∧
  (∀ x₁ x₂ y₁ y₂, x₁ ≤ x₂ → y₁ ≤ y₂ → V x₁ y₁ ≤ V x₂ y₂) ∧
  (∀ x ∈ Set.Icc (⊥ : L) a, V x ⊥ = x) ∧
  (∀ x ∈ Set.Icc a ⊤, V x ⊤ = x)

/-- Definitional equality for `IsNullnorm`. -/
lemma isNullnorm_def [BoundedOrder L] (V : L → L → L) (a : L) :
    IsNullnorm V a =
      ((∀ x y, V x y = V y x) ∧
      (∀ x y z, V (V x y) z = V x (V y z)) ∧
      (∀ x₁ x₂ y₁ y₂, x₁ ≤ x₂ → y₁ ≤ y₂ → V x₁ y₁ ≤ V x₂ y₂) ∧
      (∀ x ∈ Set.Icc (⊥ : L) a, V x ⊥ = x) ∧
      (∀ x ∈ Set.Icc a ⊤, V x ⊤ = x)) := rfl

/-- Characterization of `IsNullnorm`. -/
@[simp, grind =]
lemma isNullnorm_iff [BoundedOrder L] {V : L → L → L} {a : L} :
    IsNullnorm V a ↔
      (∀ x y, V x y = V y x) ∧
      (∀ x y z, V (V x y) z = V x (V y z)) ∧
      (∀ x₁ x₂ y₁ y₂, x₁ ≤ x₂ → y₁ ≤ y₂ → V x₁ y₁ ≤ V x₂ y₂) ∧
      (∀ x ∈ Set.Icc (⊥ : L) a, V x ⊥ = x) ∧
      (∀ x ∈ Set.Icc a ⊤, V x ⊤ = x) := Iff.rfl

/-- Commutativity of a nullnorm. -/
lemma IsNullnorm.comm [BoundedOrder L] {V : L → L → L} {a : L} (h : IsNullnorm V a) (x y : L) :
    V x y = V y x :=
  h.1 x y

/-- Associativity of a nullnorm. -/
lemma IsNullnorm.assoc [BoundedOrder L] {V : L → L → L} {a : L} (h : IsNullnorm V a)
    (x y z : L) : V (V x y) z = V x (V y z) :=
  h.2.1 x y z

/-- Joint monotonicity of a nullnorm. -/
lemma IsNullnorm.mono [BoundedOrder L] {V : L → L → L} {a : L} (h : IsNullnorm V a)
    {x₁ x₂ y₁ y₂ : L} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : V x₁ y₁ ≤ V x₂ y₂ :=
  h.2.2.1 x₁ x₂ y₁ y₂ hx hy

/-- Left monotonicity of a nullnorm. -/
lemma IsNullnorm.mono_left [BoundedOrder L] {V : L → L → L} {a : L} (h : IsNullnorm V a)
    {x₁ x₂ : L} (hx : x₁ ≤ x₂) (y : L) : V x₁ y ≤ V x₂ y :=
  h.mono hx le_rfl

/-- Right monotonicity of a nullnorm. -/
lemma IsNullnorm.mono_right [BoundedOrder L] {V : L → L → L} {a : L} (h : IsNullnorm V a)
    (x : L) {y₁ y₂ : L} (hy : y₁ ≤ y₂) : V x y₁ ≤ V x y₂ :=
  h.mono le_rfl hy

/-- Bottom acts as right identity on `[⊥, a]` for a nullnorm. -/
lemma IsNullnorm.bot_right_of_mem [BoundedOrder L] {V : L → L → L} {a : L} (h : IsNullnorm V a)
    {x : L} (hx : x ∈ Set.Icc (⊥ : L) a) : V x ⊥ = x :=
  h.2.2.2.1 x hx

/-- Bottom acts as left identity on `[⊥, a]` for a nullnorm. -/
lemma IsNullnorm.bot_left_of_mem [BoundedOrder L] {V : L → L → L} {a : L} (h : IsNullnorm V a)
    {x : L} (hx : x ∈ Set.Icc (⊥ : L) a) : V ⊥ x = x := by
  rw [h.comm, h.bot_right_of_mem hx]

/-- Top acts as right identity on `[a, ⊤]` for a nullnorm. -/
lemma IsNullnorm.top_right_of_mem [BoundedOrder L] {V : L → L → L} {a : L} (h : IsNullnorm V a)
    {x : L} (hx : x ∈ Set.Icc a ⊤) : V x ⊤ = x :=
  h.2.2.2.2 x hx

/-- Top acts as left identity on `[a, ⊤]` for a nullnorm. -/
lemma IsNullnorm.top_left_of_mem [BoundedOrder L] {V : L → L → L} {a : L} (h : IsNullnorm V a)
    {x : L} (hx : x ∈ Set.Icc a ⊤) : V ⊤ x = x := by
  rw [h.comm, h.top_right_of_mem hx]

/-- The element `a` is a left absorbing element for a nullnorm `V` with zero element `a`. -/
lemma IsNullnorm.absorbing_left [BoundedOrder L] {V : L → L → L} {a : L} (h : IsNullnorm V a)
    (x : L) : V a x = a := by
  apply le_antisymm
  · calc
      V a x ≤ V a ⊤ := h.mono_right a le_top
      _ = a := h.top_right_of_mem ⟨le_rfl, le_top⟩
  · calc
      a = V a ⊥ := (h.bot_right_of_mem ⟨bot_le, le_rfl⟩).symm
      _ ≤ V a x := h.mono_right a bot_le

/-- The element `a` is a right absorbing element for a nullnorm `V` with zero element `a`. -/
lemma IsNullnorm.absorbing_right [BoundedOrder L] {V : L → L → L} {a : L} (h : IsNullnorm V a)
    (x : L) : V x a = a := by
  rw [h.comm, h.absorbing_left]

/-- A binary operation on a bounded lattice is a t-norm iff it is a nullnorm with zero
element `⊥`. -/
lemma isLatticeTNorm_iff_isNullnorm_bot [BoundedOrder L] {T : L → L → L} :
    IsLatticeTNorm T ↔ IsNullnorm T ⊥ := by
  constructor
  · intro h
    refine ⟨h.comm, h.assoc, fun _ _ _ _ hx hy ↦ h.mono hx hy, ?_, ?_⟩
    · intro x hx
      have hxb : x = ⊥ := le_antisymm hx.2 hx.1
      simpa [hxb] using h.bot_right ⊥
    · intro x _
      exact h.top_right x
  · intro h
    refine ⟨h.comm, h.assoc, fun _ _ _ _ hx hy ↦ h.mono hx hy, ?_⟩
    intro x
    exact h.top_right_of_mem ⟨bot_le, le_top⟩

/-- A binary operation on a bounded lattice is a t-conorm iff it is a nullnorm with zero
element `⊤`. -/
lemma isLatticeSNorm_iff_isNullnorm_top [BoundedOrder L] {S : L → L → L} :
    IsLatticeSNorm S ↔ IsNullnorm S ⊤ := by
  constructor
  · intro h
    refine ⟨h.comm, h.assoc, fun _ _ _ _ hx hy ↦ h.mono hx hy, ?_, ?_⟩
    · intro x _
      exact h.bot_right x
    · intro x hx
      have hxt : x = ⊤ := le_antisymm hx.2 hx.1
      simpa [hxt] using h.top_right ⊤
  · intro h
    refine ⟨h.comm, h.assoc, fun _ _ _ _ hx hy ↦ h.mono hx hy, ?_⟩
    intro x
    exact h.bot_right_of_mem ⟨bot_le, le_top⟩

/-- A binary operation `F` on a bounded lattice `L` is a uni-nullnorm with parameters `e < a`
if it is commutative, associative, monotone in both arguments, satisfies `F e x = x` on
`Set.Icc ⊥ a`, and satisfies `F x ⊤ = x` on `Set.Icc a ⊤`. -/
def IsUniNullnorm [BoundedOrder L] (F : L → L → L) (e a : L) : Prop :=
  e < a ∧
  (∀ x y, F x y = F y x) ∧
  (∀ x y z, F (F x y) z = F x (F y z)) ∧
  (∀ x₁ x₂ y₁ y₂, x₁ ≤ x₂ → y₁ ≤ y₂ → F x₁ y₁ ≤ F x₂ y₂) ∧
  (∀ x ∈ Set.Icc (⊥ : L) a, F e x = x) ∧
  (∀ x ∈ Set.Icc a ⊤, F x ⊤ = x)

/-- Definitional equality for `IsUniNullnorm`. -/
lemma isUniNullnorm_def [BoundedOrder L] (F : L → L → L) (e a : L) :
    IsUniNullnorm F e a =
      (e < a ∧
      (∀ x y, F x y = F y x) ∧
      (∀ x y z, F (F x y) z = F x (F y z)) ∧
      (∀ x₁ x₂ y₁ y₂, x₁ ≤ x₂ → y₁ ≤ y₂ → F x₁ y₁ ≤ F x₂ y₂) ∧
      (∀ x ∈ Set.Icc (⊥ : L) a, F e x = x) ∧
      (∀ x ∈ Set.Icc a ⊤, F x ⊤ = x)) := rfl

/-- Characterization of `IsUniNullnorm`. -/
@[simp, grind =]
lemma isUniNullnorm_iff [BoundedOrder L] {F : L → L → L} {e a : L} :
    IsUniNullnorm F e a ↔
      e < a ∧
      (∀ x y, F x y = F y x) ∧
      (∀ x y z, F (F x y) z = F x (F y z)) ∧
      (∀ x₁ x₂ y₁ y₂, x₁ ≤ x₂ → y₁ ≤ y₂ → F x₁ y₁ ≤ F x₂ y₂) ∧
      (∀ x ∈ Set.Icc (⊥ : L) a, F e x = x) ∧
      (∀ x ∈ Set.Icc a ⊤, F x ⊤ = x) := Iff.rfl

/-- Strict order condition `e < a` for a uni-nullnorm. -/
lemma IsUniNullnorm.lt [BoundedOrder L] {F : L → L → L} {e a : L}
    (h : IsUniNullnorm F e a) : e < a :=
  h.1

/-- Commutativity of a uni-nullnorm. -/
lemma IsUniNullnorm.comm [BoundedOrder L] {F : L → L → L} {e a : L}
    (h : IsUniNullnorm F e a) (x y : L) : F x y = F y x :=
  h.2.1 x y

/-- Associativity of a uni-nullnorm. -/
lemma IsUniNullnorm.assoc [BoundedOrder L] {F : L → L → L} {e a : L}
    (h : IsUniNullnorm F e a) (x y z : L) : F (F x y) z = F x (F y z) :=
  h.2.2.1 x y z

/-- Joint monotonicity of a uni-nullnorm. -/
lemma IsUniNullnorm.mono [BoundedOrder L] {F : L → L → L} {e a : L}
    (h : IsUniNullnorm F e a) {x₁ x₂ y₁ y₂ : L} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    F x₁ y₁ ≤ F x₂ y₂ :=
  h.2.2.2.1 x₁ x₂ y₁ y₂ hx hy

/-- Left monotonicity of a uni-nullnorm. -/
lemma IsUniNullnorm.mono_left [BoundedOrder L] {F : L → L → L} {e a : L}
    (h : IsUniNullnorm F e a) {x₁ x₂ : L} (hx : x₁ ≤ x₂) (y : L) : F x₁ y ≤ F x₂ y :=
  h.mono hx le_rfl

/-- Right monotonicity of a uni-nullnorm. -/
lemma IsUniNullnorm.mono_right [BoundedOrder L] {F : L → L → L} {e a : L}
    (h : IsUniNullnorm F e a) (x : L) {y₁ y₂ : L} (hy : y₁ ≤ y₂) : F x y₁ ≤ F x y₂ :=
  h.mono le_rfl hy

/-- Left neutral element property of a uni-nullnorm on `[⊥, a]`. -/
lemma IsUniNullnorm.neutral_left_of_mem [BoundedOrder L] {F : L → L → L} {e a : L}
    (h : IsUniNullnorm F e a) {x : L} (hx : x ∈ Set.Icc (⊥ : L) a) : F e x = x :=
  h.2.2.2.2.1 x hx

/-- Right neutral element property of a uni-nullnorm on `[⊥, a]`. -/
lemma IsUniNullnorm.neutral_right_of_mem [BoundedOrder L] {F : L → L → L} {e a : L}
    (h : IsUniNullnorm F e a) {x : L} (hx : x ∈ Set.Icc (⊥ : L) a) : F x e = x := by
  rw [h.comm, h.neutral_left_of_mem hx]

/-- Top acts as right identity on `[a, ⊤]` for a uni-nullnorm. -/
lemma IsUniNullnorm.top_right_of_mem [BoundedOrder L] {F : L → L → L} {e a : L}
    (h : IsUniNullnorm F e a) {x : L} (hx : x ∈ Set.Icc a ⊤) : F x ⊤ = x :=
  h.2.2.2.2.2 x hx

/-- Top acts as left identity on `[a, ⊤]` for a uni-nullnorm. -/
lemma IsUniNullnorm.top_left_of_mem [BoundedOrder L] {F : L → L → L} {e a : L}
    (h : IsUniNullnorm F e a) {x : L} (hx : x ∈ Set.Icc a ⊤) : F ⊤ x = x := by
  rw [h.comm, h.top_right_of_mem hx]

/-- A binary operation `F` on a bounded lattice `L` is a null-uninorm with parameters `a < e`
if it is commutative, associative, monotone in both arguments, satisfies `F ⊥ x = x` on
`Set.Icc ⊥ a`, and satisfies `F e x = x` on `Set.Icc a ⊤`. -/
def IsNullUninorm [BoundedOrder L] (F : L → L → L) (a e : L) : Prop :=
  a < e ∧
  (∀ x y, F x y = F y x) ∧
  (∀ x y z, F (F x y) z = F x (F y z)) ∧
  (∀ x₁ x₂ y₁ y₂, x₁ ≤ x₂ → y₁ ≤ y₂ → F x₁ y₁ ≤ F x₂ y₂) ∧
  (∀ x ∈ Set.Icc (⊥ : L) a, F ⊥ x = x) ∧
  (∀ x ∈ Set.Icc a ⊤, F e x = x)

/-- Definitional equality for `IsNullUninorm`. -/
lemma isNullUninorm_def [BoundedOrder L] (F : L → L → L) (a e : L) :
    IsNullUninorm F a e =
      (a < e ∧
      (∀ x y, F x y = F y x) ∧
      (∀ x y z, F (F x y) z = F x (F y z)) ∧
      (∀ x₁ x₂ y₁ y₂, x₁ ≤ x₂ → y₁ ≤ y₂ → F x₁ y₁ ≤ F x₂ y₂) ∧
      (∀ x ∈ Set.Icc (⊥ : L) a, F ⊥ x = x) ∧
      (∀ x ∈ Set.Icc a ⊤, F e x = x)) := rfl

/-- Characterization of `IsNullUninorm`. -/
@[simp, grind =]
lemma isNullUninorm_iff [BoundedOrder L] {F : L → L → L} {a e : L} :
    IsNullUninorm F a e ↔
      a < e ∧
      (∀ x y, F x y = F y x) ∧
      (∀ x y z, F (F x y) z = F x (F y z)) ∧
      (∀ x₁ x₂ y₁ y₂, x₁ ≤ x₂ → y₁ ≤ y₂ → F x₁ y₁ ≤ F x₂ y₂) ∧
      (∀ x ∈ Set.Icc (⊥ : L) a, F ⊥ x = x) ∧
      (∀ x ∈ Set.Icc a ⊤, F e x = x) := Iff.rfl

/-- Strict order condition `a < e` for a null-uninorm. -/
lemma IsNullUninorm.lt [BoundedOrder L] {F : L → L → L} {a e : L}
    (h : IsNullUninorm F a e) : a < e :=
  h.1

/-- Commutativity of a null-uninorm. -/
lemma IsNullUninorm.comm [BoundedOrder L] {F : L → L → L} {a e : L}
    (h : IsNullUninorm F a e) (x y : L) : F x y = F y x :=
  h.2.1 x y

/-- Associativity of a null-uninorm. -/
lemma IsNullUninorm.assoc [BoundedOrder L] {F : L → L → L} {a e : L}
    (h : IsNullUninorm F a e) (x y z : L) : F (F x y) z = F x (F y z) :=
  h.2.2.1 x y z

/-- Joint monotonicity of a null-uninorm. -/
lemma IsNullUninorm.mono [BoundedOrder L] {F : L → L → L} {a e : L}
    (h : IsNullUninorm F a e) {x₁ x₂ y₁ y₂ : L} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    F x₁ y₁ ≤ F x₂ y₂ :=
  h.2.2.2.1 x₁ x₂ y₁ y₂ hx hy

/-- Left monotonicity of a null-uninorm. -/
lemma IsNullUninorm.mono_left [BoundedOrder L] {F : L → L → L} {a e : L}
    (h : IsNullUninorm F a e) {x₁ x₂ : L} (hx : x₁ ≤ x₂) (y : L) : F x₁ y ≤ F x₂ y :=
  h.mono hx le_rfl

/-- Right monotonicity of a null-uninorm. -/
lemma IsNullUninorm.mono_right [BoundedOrder L] {F : L → L → L} {a e : L}
    (h : IsNullUninorm F a e) (x : L) {y₁ y₂ : L} (hy : y₁ ≤ y₂) : F x y₁ ≤ F x y₂ :=
  h.mono le_rfl hy

/-- Bottom acts as left identity on `[⊥, a]` for a null-uninorm. -/
lemma IsNullUninorm.bot_left_of_mem [BoundedOrder L] {F : L → L → L} {a e : L}
    (h : IsNullUninorm F a e) {x : L} (hx : x ∈ Set.Icc (⊥ : L) a) : F ⊥ x = x :=
  h.2.2.2.2.1 x hx

/-- Bottom acts as right identity on `[⊥, a]` for a null-uninorm. -/
lemma IsNullUninorm.bot_right_of_mem [BoundedOrder L] {F : L → L → L} {a e : L}
    (h : IsNullUninorm F a e) {x : L} (hx : x ∈ Set.Icc (⊥ : L) a) : F x ⊥ = x := by
  rw [h.comm, h.bot_left_of_mem hx]

/-- Left neutral element property of a null-uninorm on `[a, ⊤]`. -/
lemma IsNullUninorm.neutral_left_of_mem [BoundedOrder L] {F : L → L → L} {a e : L}
    (h : IsNullUninorm F a e) {x : L} (hx : x ∈ Set.Icc a ⊤) : F e x = x :=
  h.2.2.2.2.2 x hx

/-- Right neutral element property of a null-uninorm on `[a, ⊤]`. -/
lemma IsNullUninorm.neutral_right_of_mem [BoundedOrder L] {F : L → L → L} {a e : L}
    (h : IsNullUninorm F a e) {x : L} (hx : x ∈ Set.Icc a ⊤) : F x e = x := by
  rw [h.comm, h.neutral_left_of_mem hx]

/-- A binary operation `U` on a lattice `L` is a 2-uninorm with parameters `e₁ ≤ a ≤ e₂` if it
is commutative, associative, monotone in both arguments, satisfies `U e₁ x = x` for all `x ≤ a`,
and satisfies `U e₂ x = x` for all `x ≥ a`. -/
def IsTwoUninorm (U : L → L → L) (e₁ a e₂ : L) : Prop :=
  e₁ ≤ a ∧ a ≤ e₂ ∧
  (∀ x y, U x y = U y x) ∧
  (∀ x y z, U (U x y) z = U x (U y z)) ∧
  (∀ x₁ x₂ y₁ y₂, x₁ ≤ x₂ → y₁ ≤ y₂ → U x₁ y₁ ≤ U x₂ y₂) ∧
  (∀ x ≤ a, U e₁ x = x) ∧
  (∀ x ≥ a, U e₂ x = x)

/-- Definitional equality for `IsTwoUninorm`. -/
lemma isTwoUninorm_def (U : L → L → L) (e₁ a e₂ : L) :
    IsTwoUninorm U e₁ a e₂ =
      (e₁ ≤ a ∧ a ≤ e₂ ∧
      (∀ x y, U x y = U y x) ∧
      (∀ x y z, U (U x y) z = U x (U y z)) ∧
      (∀ x₁ x₂ y₁ y₂, x₁ ≤ x₂ → y₁ ≤ y₂ → U x₁ y₁ ≤ U x₂ y₂) ∧
      (∀ x ≤ a, U e₁ x = x) ∧
      (∀ x ≥ a, U e₂ x = x)) := rfl

/-- Characterization of `IsTwoUninorm`. -/
@[simp, grind =]
lemma isTwoUninorm_iff {U : L → L → L} {e₁ a e₂ : L} :
    IsTwoUninorm U e₁ a e₂ ↔
      e₁ ≤ a ∧ a ≤ e₂ ∧
      (∀ x y, U x y = U y x) ∧
      (∀ x y z, U (U x y) z = U x (U y z)) ∧
      (∀ x₁ x₂ y₁ y₂, x₁ ≤ x₂ → y₁ ≤ y₂ → U x₁ y₁ ≤ U x₂ y₂) ∧
      (∀ x ≤ a, U e₁ x = x) ∧
      (∀ x ≥ a, U e₂ x = x) := Iff.rfl

/-- Parameter ordering `e₁ ≤ a` of a 2-uninorm. -/
lemma IsTwoUninorm.e₁_le_a {U : L → L → L} {e₁ a e₂ : L} (h : IsTwoUninorm U e₁ a e₂) :
    e₁ ≤ a :=
  h.1

/-- Parameter ordering `a ≤ e₂` of a 2-uninorm. -/
lemma IsTwoUninorm.a_le_e₂ {U : L → L → L} {e₁ a e₂ : L} (h : IsTwoUninorm U e₁ a e₂) :
    a ≤ e₂ :=
  h.2.1

/-- Commutativity of a 2-uninorm. -/
lemma IsTwoUninorm.comm {U : L → L → L} {e₁ a e₂ : L} (h : IsTwoUninorm U e₁ a e₂)
    (x y : L) : U x y = U y x :=
  h.2.2.1 x y

/-- Associativity of a 2-uninorm. -/
lemma IsTwoUninorm.assoc {U : L → L → L} {e₁ a e₂ : L} (h : IsTwoUninorm U e₁ a e₂)
    (x y z : L) : U (U x y) z = U x (U y z) :=
  h.2.2.2.1 x y z

/-- Joint monotonicity of a 2-uninorm. -/
lemma IsTwoUninorm.mono {U : L → L → L} {e₁ a e₂ : L} (h : IsTwoUninorm U e₁ a e₂)
    {x₁ x₂ y₁ y₂ : L} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : U x₁ y₁ ≤ U x₂ y₂ :=
  h.2.2.2.2.1 x₁ x₂ y₁ y₂ hx hy

/-- Left monotonicity of a 2-uninorm. -/
lemma IsTwoUninorm.mono_left {U : L → L → L} {e₁ a e₂ : L} (h : IsTwoUninorm U e₁ a e₂)
    {x₁ x₂ : L} (hx : x₁ ≤ x₂) (y : L) : U x₁ y ≤ U x₂ y :=
  h.mono hx le_rfl

/-- Right monotonicity of a 2-uninorm. -/
lemma IsTwoUninorm.mono_right {U : L → L → L} {e₁ a e₂ : L} (h : IsTwoUninorm U e₁ a e₂)
    (x : L) {y₁ y₂ : L} (hy : y₁ ≤ y₂) : U x y₁ ≤ U x y₂ :=
  h.mono le_rfl hy

/-- Left neutral element property of a 2-uninorm below `a`. -/
lemma IsTwoUninorm.neutral_left_of_le {U : L → L → L} {e₁ a e₂ : L}
    (h : IsTwoUninorm U e₁ a e₂) {x : L} (hx : x ≤ a) : U e₁ x = x :=
  h.2.2.2.2.2.1 x hx

/-- Right neutral element property of a 2-uninorm below `a`. -/
lemma IsTwoUninorm.neutral_right_of_le {U : L → L → L} {e₁ a e₂ : L}
    (h : IsTwoUninorm U e₁ a e₂) {x : L} (hx : x ≤ a) : U x e₁ = x := by
  rw [h.comm, h.neutral_left_of_le hx]

/-- Left neutral element property of a 2-uninorm above `a`. -/
lemma IsTwoUninorm.neutral_left_of_ge {U : L → L → L} {e₁ a e₂ : L}
    (h : IsTwoUninorm U e₁ a e₂) {x : L} (hx : a ≤ x) : U e₂ x = x :=
  h.2.2.2.2.2.2 x hx

/-- Right neutral element property of a 2-uninorm above `a`. -/
lemma IsTwoUninorm.neutral_right_of_ge {U : L → L → L} {e₁ a e₂ : L}
    (h : IsTwoUninorm U e₁ a e₂) {x : L} (hx : a ≤ x) : U x e₂ = x := by
  rw [h.comm, h.neutral_left_of_ge hx]

/-- A 2-uninorm with `e₂ = ⊤` and `e₁ < a` is a uni-nullnorm. -/
lemma IsTwoUninorm.isUniNullnorm [BoundedOrder L] {U : L → L → L} {e₁ a e₂ : L}
    (h : IsTwoUninorm U e₁ a e₂) (he₂ : e₂ = ⊤) (hlt : e₁ < a) :
    IsUniNullnorm U e₁ a := by
  refine ⟨hlt, h.comm, h.assoc, fun _ _ _ _ hx hy ↦ h.mono hx hy, ?_, ?_⟩
  · intro x hx
    exact h.neutral_left_of_le hx.2
  · intro x hx
    rw [← he₂]
    exact h.neutral_right_of_ge hx.1

/-- A 2-uninorm with `e₁ = ⊥` and `a < e₂` is a null-uninorm. -/
lemma IsTwoUninorm.isNullUninorm [BoundedOrder L] {U : L → L → L} {e₁ a e₂ : L}
    (h : IsTwoUninorm U e₁ a e₂) (he₁ : e₁ = ⊥) (hlt : a < e₂) :
    IsNullUninorm U a e₂ := by
  refine ⟨hlt, h.comm, h.assoc, fun _ _ _ _ hx hy ↦ h.mono hx hy, ?_, ?_⟩
  · intro x hx
    rw [← he₁]
    exact h.neutral_left_of_le hx.2
  · intro x hx
    exact h.neutral_left_of_ge hx.1

/-- A 2-uninorm with `a = ⊤` is a uninorm with neutral element `e₁`. -/
lemma IsTwoUninorm.isUninorm_of_eq_top [BoundedOrder L] {U : L → L → L} {e₁ a e₂ : L}
    (h : IsTwoUninorm U e₁ a e₂) (ha : a = ⊤) :
    IsUninorm U e₁ := by
  refine ⟨h.comm, h.assoc, fun _ _ _ _ hx hy ↦ h.mono hx hy, ?_⟩
  intro x
  exact h.neutral_left_of_le (ha ▸ le_top)

/-- A 2-uninorm with `a = ⊥` is a uninorm with neutral element `e₂`. -/
lemma IsTwoUninorm.isUninorm_of_eq_bot [BoundedOrder L] {U : L → L → L} {e₁ a e₂ : L}
    (h : IsTwoUninorm U e₁ a e₂) (ha : a = ⊥) :
    IsUninorm U e₂ := by
  refine ⟨h.comm, h.assoc, fun _ _ _ _ hx hy ↦ h.mono hx hy, ?_⟩
  intro x
  exact h.neutral_left_of_ge (ha ▸ bot_le)

/-- A 2-uninorm with `e₁ = ⊥` and `e₂ = ⊤` is a nullnorm with zero element `a`. -/
lemma IsTwoUninorm.isNullnorm [BoundedOrder L] {U : L → L → L} {e₁ a e₂ : L}
    (h : IsTwoUninorm U e₁ a e₂) (he₁ : e₁ = ⊥) (he₂ : e₂ = ⊤) :
    IsNullnorm U a := by
  refine ⟨h.comm, h.assoc, fun _ _ _ _ hx hy ↦ h.mono hx hy, ?_, ?_⟩
  · intro x hx
    rw [← he₁]
    exact h.neutral_right_of_le hx.2
  · intro x hx
    rw [← he₂]
    exact h.neutral_right_of_ge hx.1

end AggregationOperators

/-! ### Pseudo-inverses on bounded lattices -/

section PseudoInverses

section PartialOrderHelpers

variable {L : Type*} [Lattice L]

/-- If `f` is injective and monotone and `x₁, x₂` are comparable with `f x₁ ≤ f x₂`, then
`x₁ ≤ x₂`. -/
lemma le_of_apply_le_of_areComparable {f : L → EReal}
    (hf_inj : Function.Injective f) (hf_mono : Monotone f)
    {x₁ x₂ : L} (hcomp : AreComparable x₁ x₂) (hle : f x₁ ≤ f x₂) :
    x₁ ≤ x₂ := by
  rcases hcomp with h | h
  · exact h
  · exact (hf_inj (le_antisymm hle (hf_mono h))).le

/-- If `f` is injective and antitone and `x₁, x₂` are comparable with `f x₂ ≤ f x₁`, then
`x₁ ≤ x₂`. -/
lemma le_of_apply_le_of_areComparable_antitone {f : L → EReal}
    (hf_inj : Function.Injective f) (hf_anti : Antitone f)
    {x₁ x₂ : L} (hcomp : AreComparable x₁ x₂) (hle : f x₂ ≤ f x₁) :
    x₁ ≤ x₂ := by
  rcases hcomp with h | h
  · exact h
  · exact (hf_inj (le_antisymm (hf_anti h) hle)).le

end PartialOrderHelpers

section BoundedLatticePseudoInverses

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- The pseudo-inverse of an increasing function `f : L → EReal` on a bounded lattice `L`. -/
noncomputable def incPseudoInv (f : L → EReal) (y : EReal) : L := by
  classical
  exact if h : ∃ x : L, f x = y then h.choose
    else if ∀ x : L, y < f x then ⊥
    else if ∀ x : L, f x ≤ y then ⊤
    else if hg : ∃ z : L, IsGLB {x : L | y < f x} z then hg.choose
    else ⊥

/-- The pseudo-inverse of a decreasing function `f : L → EReal` on a bounded lattice `L`. -/
noncomputable def decPseudoInv (f : L → EReal) (y : EReal) : L := by
  classical
  exact if h : ∃ x : L, f x = y then h.choose
    else if ∀ x : L, f x ≤ y then ⊥
    else if ∀ x : L, y < f x then ⊤
    else if hl : ∃ z : L, IsLUB {x : L | y < f x} z then hl.choose
    else ⊥

/-- On `Set.range f`, `incPseudoInv f` is a left inverse of any injective `f`. -/
@[simp]
lemma incPseudoInv_apply {f : L → EReal} (hf : Function.Injective f) (x : L) :
    incPseudoInv f (f x) = x := by
  classical
  unfold incPseudoInv
  have h : ∃ z : L, f z = f x := ⟨x, rfl⟩
  rw [dite_eq_left h]
  exact hf h.choose_spec

/-- On `Set.range f`, `incPseudoInv f` is a right inverse of `f`. -/
lemma apply_incPseudoInv {f : L → EReal} {y : EReal} (hy : y ∈ Set.range f) :
    f (incPseudoInv f y) = y := by
  classical
  unfold incPseudoInv
  have h : ∃ z : L, f z = y := hy
  rw [dite_eq_left h]
  exact h.choose_spec

/-- Below `f ⊥`, the increasing pseudo-inverse of a monotone function evaluates to `⊥`. -/
lemma incPseudoInv_of_lt_bot {f : L → EReal} (hf : Monotone f) {y : EReal} (hy : y < f ⊥) :
    incPseudoInv f y = ⊥ := by
  classical
  unfold incPseudoInv
  have h1 : ¬ ∃ x : L, f x = y := by
    rintro ⟨x, rfl⟩
    exact hy.not_ge (hf bot_le)
  have h2 : ∀ x : L, y < f x := fun x ↦ lt_of_lt_of_le hy (hf bot_le)
  rw [dite_eq_right h1, ite_eq_left h2]

/-- Above `f ⊤`, the increasing pseudo-inverse of a monotone function evaluates to `⊤`. -/
lemma incPseudoInv_of_top_lt {f : L → EReal} (hf : Monotone f) {y : EReal} (hy : f ⊤ < y) :
    incPseudoInv f y = ⊤ := by
  classical
  unfold incPseudoInv
  have h1 : ¬ ∃ x : L, f x = y := by
    rintro ⟨x, rfl⟩
    exact hy.not_ge (hf le_top)
  have h2 : ¬ ∀ x : L, y < f x := fun h ↦ hy.not_gt (h ⊤)
  have h3 : ∀ x : L, f x ≤ y := fun x ↦ (hf le_top).trans hy.le
  rw [dite_eq_right h1, ite_eq_right h2, ite_eq_left h3]

/-- Off the range of `f`, if `{x : L | y < f x}` has a greatest lower bound `z`, then
`incPseudoInv f y = z`. -/
lemma incPseudoInv_eq_of_isGLB {f : L → EReal} {y : EReal} {z : L}
    (hy : y ∉ Set.range f) (hz : IsGLB {x : L | y < f x} z) :
    incPseudoInv f y = z := by
  classical
  unfold incPseudoInv
  have h1 : ¬ ∃ x : L, f x = y := hy
  rw [dite_eq_right h1]
  by_cases h2 : ∀ x : L, y < f x
  · rw [ite_eq_left h2]
    exact le_antisymm bot_le (hz.1 (h2 ⊥))
  · rw [ite_eq_right h2]
    by_cases h3 : ∀ x : L, f x ≤ y
    · rw [ite_eq_left h3]
      have htop : (⊤ : L) ∈ lowerBounds {x : L | y < f x} := fun x hx ↦
        False.elim ((h3 x).not_gt hx)
      exact (le_antisymm le_top (hz.2 htop)).symm
    · rw [ite_eq_right h3]
      have hg : ∃ w : L, IsGLB {x : L | y < f x} w := ⟨z, hz⟩
      rw [dite_eq_left hg]
      exact hg.choose_spec.unique hz

/-- Conditional monotonicity of `incPseudoInv` on `Set.range f ∪ Set.Iio (f ⊥) ∪ Set.Ioi (f ⊤)`
when preimages of pairs in `Set.range f` are comparable. -/
lemma incPseudoInv_mono_of_areComparable {f : L → EReal}
    (hf_inj : Function.Injective f) (hf_mono : Monotone f)
    {y₁ y₂ : EReal}
    (hy₁ : y₁ ∈ Set.range f ∪ Set.Iio (f ⊥) ∪ Set.Ioi (f ⊤))
    (hy₂ : y₂ ∈ Set.range f ∪ Set.Iio (f ⊥) ∪ Set.Ioi (f ⊤))
    (hcomp : y₁ ∈ Set.range f → y₂ ∈ Set.range f →
      AreComparable (incPseudoInv f y₁) (incPseudoInv f y₂))
    (hle : y₁ ≤ y₂) :
    incPseudoInv f y₁ ≤ incPseudoInv f y₂ := by
  rcases hy₁ with (h1r | h1b) | h1t
  · rcases hy₂ with (h2r | h2b) | h2t
    · obtain ⟨x₁, rfl⟩ := h1r
      obtain ⟨x₂, rfl⟩ := h2r
      have hc := hcomp ⟨x₁, rfl⟩ ⟨x₂, rfl⟩
      rw [incPseudoInv_apply hf_inj x₁, incPseudoInv_apply hf_inj x₂] at hc ⊢
      exact le_of_apply_le_of_areComparable hf_inj hf_mono hc hle
    · obtain ⟨x₁, rfl⟩ := h1r
      exfalso
      exact h2b.not_ge ((hf_mono bot_le).trans hle)
    · rw [incPseudoInv_of_top_lt hf_mono h2t]
      exact le_top
  · rw [incPseudoInv_of_lt_bot hf_mono h1b]
    exact bot_le
  · have h2t : f ⊤ < y₂ := lt_of_lt_of_le h1t hle
    rw [incPseudoInv_of_top_lt hf_mono h2t]
    exact le_top

/-- Conditional monotonicity of `incPseudoInv` on `Set.range f ∪ Set.Iio (f ⊥)` when preimages
of pairs in `Set.range f` are comparable. -/
lemma incPseudoInv_mono_of_mem_range_or_lt_bot {f : L → EReal}
    (hf_inj : Function.Injective f) (hf_mono : Monotone f)
    {y₁ y₂ : EReal}
    (hy₁ : y₁ ∈ Set.range f ∪ Set.Iio (f ⊥))
    (hy₂ : y₂ ∈ Set.range f ∪ Set.Iio (f ⊥))
    (hcomp : y₁ ∈ Set.range f → y₂ ∈ Set.range f →
      AreComparable (incPseudoInv f y₁) (incPseudoInv f y₂))
    (hle : y₁ ≤ y₂) :
    incPseudoInv f y₁ ≤ incPseudoInv f y₂ :=
  incPseudoInv_mono_of_areComparable hf_inj hf_mono (Or.inl hy₁) (Or.inl hy₂) hcomp hle

/-- On `Set.range f`, `decPseudoInv f` is a left inverse of any injective `f`. -/
@[simp]
lemma decPseudoInv_apply {f : L → EReal} (hf : Function.Injective f) (x : L) :
    decPseudoInv f (f x) = x := by
  classical
  unfold decPseudoInv
  have h : ∃ z : L, f z = f x := ⟨x, rfl⟩
  rw [dite_eq_left h]
  exact hf h.choose_spec

/-- On `Set.range f`, `decPseudoInv f` is a right inverse of `f`. -/
lemma apply_decPseudoInv {f : L → EReal} {y : EReal} (hy : y ∈ Set.range f) :
    f (decPseudoInv f y) = y := by
  classical
  unfold decPseudoInv
  have h : ∃ z : L, f z = y := hy
  rw [dite_eq_left h]
  exact h.choose_spec

/-- Above `f ⊥`, the decreasing pseudo-inverse of an antitone function evaluates to `⊥`. -/
lemma decPseudoInv_of_bot_lt {f : L → EReal} (hf : Antitone f) {y : EReal} (hy : f ⊥ < y) :
    decPseudoInv f y = ⊥ := by
  classical
  unfold decPseudoInv
  have h1 : ¬ ∃ x : L, f x = y := by
    rintro ⟨x, rfl⟩
    exact hy.not_ge (hf bot_le)
  have h2 : ∀ x : L, f x ≤ y := fun x ↦ (hf bot_le).trans hy.le
  rw [dite_eq_right h1, ite_eq_left h2]

/-- Below `f ⊤`, the decreasing pseudo-inverse of an antitone function evaluates to `⊤`. -/
lemma decPseudoInv_of_lt_top {f : L → EReal} (hf : Antitone f) {y : EReal} (hy : y < f ⊤) :
    decPseudoInv f y = ⊤ := by
  classical
  unfold decPseudoInv
  have h1 : ¬ ∃ x : L, f x = y := by
    rintro ⟨x, rfl⟩
    exact hy.not_ge (hf le_top)
  have h2 : ¬ ∀ x : L, f x ≤ y := fun h ↦ hy.not_ge (h ⊤)
  have h3 : ∀ x : L, y < f x := fun x ↦ lt_of_lt_of_le hy (hf le_top)
  rw [dite_eq_right h1, ite_eq_right h2, ite_eq_left h3]

/-- Off the range of `f`, if `{x : L | y < f x}` has a least upper bound `z`, then
`decPseudoInv f y = z`. -/
lemma decPseudoInv_eq_of_isLUB {f : L → EReal} {y : EReal} {z : L}
    (hy : y ∉ Set.range f) (hz : IsLUB {x : L | y < f x} z) :
    decPseudoInv f y = z := by
  classical
  unfold decPseudoInv
  have h1 : ¬ ∃ x : L, f x = y := hy
  rw [dite_eq_right h1]
  by_cases h2 : ∀ x : L, f x ≤ y
  · rw [ite_eq_left h2]
    have hbot : (⊥ : L) ∈ upperBounds {x : L | y < f x} := fun x hx ↦
      False.elim ((h2 x).not_gt hx)
    exact (le_antisymm (hz.2 hbot) bot_le).symm
  · rw [ite_eq_right h2]
    by_cases h3 : ∀ x : L, y < f x
    · rw [ite_eq_left h3]
      exact (le_antisymm le_top (hz.1 (h3 ⊤))).symm
    · rw [ite_eq_right h3]
      have hl : ∃ w : L, IsLUB {x : L | y < f x} w := ⟨z, hz⟩
      rw [dite_eq_left hl]
      exact hl.choose_spec.unique hz

/-- Exact duality between `decPseudoInv` of an injective antitone function and `incPseudoInv` of
its negation on `Set.range f ∪ Set.Ioi (f ⊥) ∪ Set.Iio (f ⊤)`. -/
lemma decPseudoInv_eq_incPseudoInv_neg {f : L → EReal}
    (hf_inj : Function.Injective f) (hf_anti : Antitone f) {y : EReal}
    (hy : y ∈ Set.range f ∪ Set.Ioi (f ⊥) ∪ Set.Iio (f ⊤)) :
    decPseudoInv f y = incPseudoInv (fun x ↦ -f x) (-y) := by
  have hneg_inj : Function.Injective (fun x ↦ -f x) :=
    neg_injective.comp hf_inj
  have hneg_mono : Monotone (fun x ↦ -f x) :=
    fun _ _ h ↦ EReal.neg_le_neg_iff.mpr (hf_anti h)
  rcases hy with (⟨x, rfl⟩ | hy_bot) | hy_top
  · rw [decPseudoInv_apply hf_inj x, incPseudoInv_apply hneg_inj x]
  · rw [decPseudoInv_of_bot_lt hf_anti hy_bot]
    rw [incPseudoInv_of_lt_bot hneg_mono (EReal.neg_lt_neg_iff.mpr hy_bot)]
  · rw [decPseudoInv_of_lt_top hf_anti hy_top]
    rw [incPseudoInv_of_top_lt hneg_mono (EReal.neg_lt_neg_iff.mpr hy_top)]

/-- Exact duality between `incPseudoInv` of an injective monotone function and `decPseudoInv` of
its negation on `Set.range f ∪ Set.Iio (f ⊥) ∪ Set.Ioi (f ⊤)`. -/
lemma incPseudoInv_eq_decPseudoInv_neg {f : L → EReal}
    (hf_inj : Function.Injective f) (hf_mono : Monotone f) {y : EReal}
    (hy : y ∈ Set.range f ∪ Set.Iio (f ⊥) ∪ Set.Ioi (f ⊤)) :
    incPseudoInv f y = decPseudoInv (fun x ↦ -f x) (-y) := by
  have hneg_inj : Function.Injective (fun x ↦ -f x) :=
    neg_injective.comp hf_inj
  have hneg_anti : Antitone (fun x ↦ -f x) :=
    fun _ _ h ↦ EReal.neg_le_neg_iff.mpr (hf_mono h)
  rcases hy with (⟨x, rfl⟩ | hy_bot) | hy_top
  · rw [incPseudoInv_apply hf_inj x, decPseudoInv_apply hneg_inj x]
  · rw [incPseudoInv_of_lt_bot hf_mono hy_bot]
    rw [decPseudoInv_of_bot_lt hneg_anti (EReal.neg_lt_neg_iff.mpr hy_bot)]
  · rw [incPseudoInv_of_top_lt hf_mono hy_top]
    rw [decPseudoInv_of_lt_top hneg_anti (EReal.neg_lt_neg_iff.mpr hy_top)]

/-- Conditional antitonicity of `decPseudoInv` on `Set.range f ∪ Set.Ioi (f ⊥) ∪ Set.Iio (f ⊤)`
when preimages of pairs in `Set.range f` are comparable. -/
lemma decPseudoInv_anti_of_areComparable {f : L → EReal}
    (hf_inj : Function.Injective f) (hf_anti : Antitone f)
    {y₁ y₂ : EReal}
    (hy₁ : y₁ ∈ Set.range f ∪ Set.Ioi (f ⊥) ∪ Set.Iio (f ⊤))
    (hy₂ : y₂ ∈ Set.range f ∪ Set.Ioi (f ⊥) ∪ Set.Iio (f ⊤))
    (hcomp : y₁ ∈ Set.range f → y₂ ∈ Set.range f →
      AreComparable (decPseudoInv f y₁) (decPseudoInv f y₂))
    (hle : y₁ ≤ y₂) :
    decPseudoInv f y₂ ≤ decPseudoInv f y₁ := by
  rcases hy₂ with (h2r | h2b) | h2t
  · rcases hy₁ with (h1r | h1b) | h1t
    · obtain ⟨x₁, rfl⟩ := h1r
      obtain ⟨x₂, rfl⟩ := h2r
      have hc := hcomp ⟨x₁, rfl⟩ ⟨x₂, rfl⟩
      rw [decPseudoInv_apply hf_inj x₁, decPseudoInv_apply hf_inj x₂] at hc ⊢
      exact le_of_apply_le_of_areComparable_antitone hf_inj hf_anti hc.symm hle
    · obtain ⟨x₂, rfl⟩ := h2r
      exfalso
      exact h1b.not_ge (hle.trans (hf_anti bot_le))
    · rw [decPseudoInv_of_lt_top hf_anti h1t]
      exact le_top
  · rw [decPseudoInv_of_bot_lt hf_anti h2b]
    exact bot_le
  · have h1t : y₁ < f ⊤ := lt_of_le_of_lt hle h2t
    rw [decPseudoInv_of_lt_top hf_anti h1t]
    exact le_top

/-- Conditional antitonicity of `decPseudoInv` on `Set.range f ∪ Set.Ioi (f ⊥)` when preimages
of pairs in `Set.range f` are comparable. -/
lemma decPseudoInv_anti_of_mem_range_or_bot_lt {f : L → EReal}
    (hf_inj : Function.Injective f) (hf_anti : Antitone f)
    {y₁ y₂ : EReal}
    (hy₁ : y₁ ∈ Set.range f ∪ Set.Ioi (f ⊥))
    (hy₂ : y₂ ∈ Set.range f ∪ Set.Ioi (f ⊥))
    (hcomp : y₁ ∈ Set.range f → y₂ ∈ Set.range f →
      AreComparable (decPseudoInv f y₁) (decPseudoInv f y₂))
    (hle : y₁ ≤ y₂) :
    decPseudoInv f y₂ ≤ decPseudoInv f y₁ :=
  decPseudoInv_anti_of_areComparable hf_inj hf_anti (Or.inl hy₁) (Or.inl hy₂) hcomp hle

end BoundedLatticePseudoInverses

section LinearPseudoInverses

variable {L : Type*} [LinearOrder L] [BoundedOrder L]

/-- Unconditional monotonicity of `incPseudoInv` on `Set.range f ∪ Set.Iio (f ⊥) ∪ Set.Ioi (f ⊤)`
when `L` is linearly ordered. -/
lemma incPseudoInv_mono_of_mem_range_or_lt_bot_of_linear {f : L → EReal}
    (hf_inj : Function.Injective f) (hf_mono : Monotone f)
    {y₁ y₂ : EReal}
    (hy₁ : y₁ ∈ Set.range f ∪ Set.Iio (f ⊥) ∪ Set.Ioi (f ⊤))
    (hy₂ : y₂ ∈ Set.range f ∪ Set.Iio (f ⊥) ∪ Set.Ioi (f ⊤))
    (hle : y₁ ≤ y₂) :
    incPseudoInv f y₁ ≤ incPseudoInv f y₂ :=
  incPseudoInv_mono_of_areComparable hf_inj hf_mono hy₁ hy₂
    (fun _ _ ↦ areComparable_of_linear _ _) hle

/-- Unconditional antitonicity of `decPseudoInv` on `Set.range f ∪ Set.Ioi (f ⊥) ∪ Set.Iio (f ⊤)`
when `L` is linearly ordered. -/
lemma decPseudoInv_anti_of_mem_range_or_bot_lt_of_linear {f : L → EReal}
    (hf_inj : Function.Injective f) (hf_anti : Antitone f)
    {y₁ y₂ : EReal}
    (hy₁ : y₁ ∈ Set.range f ∪ Set.Ioi (f ⊥) ∪ Set.Iio (f ⊤))
    (hy₂ : y₂ ∈ Set.range f ∪ Set.Ioi (f ⊥) ∪ Set.Iio (f ⊤))
    (hle : y₁ ≤ y₂) :
    decPseudoInv f y₂ ≤ decPseudoInv f y₁ :=
  decPseudoInv_anti_of_areComparable hf_inj hf_anti hy₁ hy₂
    (fun _ _ ↦ areComparable_of_linear _ _) hle

end LinearPseudoInverses

end PseudoInverses

/-! ### Summands in extended reals -/

section Summands

/-- Strict summand predicate matching the literal strict inequality `0 < a * b` for a summand `a`
of `x` in `A : Set EReal`. -/
def IsStrictSummand (A : Set EReal) (x a : EReal) : Prop :=
  x ∈ A ∧ a ∈ A ∧ x ≠ 0 ∧ a ≠ 0 ∧ ∃ b ∈ A, x = a + b ∧ 0 < a * b

/-- Definitional equality for `IsStrictSummand`. -/
lemma isStrictSummand_def (A : Set EReal) (x a : EReal) :
    IsStrictSummand A x a =
      (x ∈ A ∧ a ∈ A ∧ x ≠ 0 ∧ a ≠ 0 ∧ ∃ b ∈ A, x = a + b ∧ 0 < a * b) := rfl

/-- Characterization of `IsStrictSummand`. -/
@[simp, grind =]
lemma isStrictSummand_iff {A : Set EReal} {x a : EReal} :
    IsStrictSummand A x a ↔
      x ∈ A ∧ a ∈ A ∧ x ≠ 0 ∧ a ≠ 0 ∧ ∃ b ∈ A, x = a + b ∧ 0 < a * b := Iff.rfl

/-- Intended summand predicate (`0 ≤ a * b`) for a summand `a` of `x` in `A : Set EReal`, so
that every nonzero `x ∈ A` is a summand of itself whenever `0 ∈ A`. -/
def IsSummand (A : Set EReal) (x a : EReal) : Prop :=
  x ∈ A ∧ a ∈ A ∧ x ≠ 0 ∧ a ≠ 0 ∧ ∃ b ∈ A, x = a + b ∧ 0 ≤ a * b

/-- Definitional equality for `IsSummand`. -/
lemma isSummand_def (A : Set EReal) (x a : EReal) :
    IsSummand A x a =
      (x ∈ A ∧ a ∈ A ∧ x ≠ 0 ∧ a ≠ 0 ∧ ∃ b ∈ A, x = a + b ∧ 0 ≤ a * b) := rfl

/-- Characterization of `IsSummand`. -/
@[simp, grind =]
lemma isSummand_iff {A : Set EReal} {x a : EReal} :
    IsSummand A x a ↔
      x ∈ A ∧ a ∈ A ∧ x ≠ 0 ∧ a ≠ 0 ∧ ∃ b ∈ A, x = a + b ∧ 0 ≤ a * b := Iff.rfl

/-- Every strict summand is a summand. -/
lemma IsStrictSummand.isSummand {A : Set EReal} {x a : EReal} (h : IsStrictSummand A x a) :
    IsSummand A x a :=
  let ⟨hx, ha, hx0, ha0, b, hb, hadd, hmul⟩ := h
  ⟨hx, ha, hx0, ha0, b, hb, hadd, hmul.le⟩

/-- Zero has no strict summands. -/
lemma not_isStrictSummand_zero (A : Set EReal) (a : EReal) : ¬ IsStrictSummand A 0 a :=
  fun h ↦ h.2.2.1 rfl

/-- Zero has no summands. -/
lemma not_isSummand_zero (A : Set EReal) (a : EReal) : ¬ IsSummand A 0 a :=
  fun h ↦ h.2.2.1 rfl

/-- Zero cannot be a summand. -/
lemma not_isSummand_of_zero_right (A : Set EReal) (x : EReal) : ¬ IsSummand A x 0 :=
  fun h ↦ h.2.2.2.1 rfl

/-- If `0 ∈ A`, every nonzero element `x ∈ A` is a summand of itself. -/
lemma isSummand_self {A : Set EReal} (h0 : (0 : EReal) ∈ A) {x : EReal}
    (hx : x ∈ A) (hx0 : x ≠ 0) : IsSummand A x x :=
  ⟨hx, hx, hx0, hx0, 0, h0, (add_zero x).symm, by simp⟩

/-- Counterexample showing that no finite real number is a strict summand of itself. -/
lemma not_isStrictSummand_self_coe (A : Set EReal) (x : ℝ) :
    ¬ IsStrictSummand A (x : EReal) (x : EReal) := by
  rintro ⟨_, _, _, _, b, _, hadd, hmul⟩
  cases b with
  | bot => simp at hadd
  | top => simp at hadd
  | coe r =>
    have hEq : x = x + r := by
      have : ((x : EReal)) = ((x + r : ℝ) : EReal) := by
        simpa [EReal.coe_add] using hadd
      exact EReal.coe_eq_coe_iff.mp this
    have hr : r = 0 := by linarith
    simp [hr] at hmul

/-- Each summand `a` of `x` satisfies `0 < x * a`. -/
lemma IsSummand.mul_pos {A : Set EReal} {x a : EReal} (h : IsSummand A x a) : 0 < x * a := by
  obtain ⟨_, _, _, ha0, b, _, rfl, hmul⟩ := h
  rcases EReal.mul_nonneg_iff.mp hmul with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have ha_pos : 0 < a := lt_of_le_of_ne ha ha0.symm
    have hsum_pos : 0 < a + b := by
      calc
        (0 : EReal) < a := ha_pos
        _ = a + 0 := (add_zero a).symm
        _ ≤ a + b := add_le_add le_rfl hb
    exact EReal.mul_pos hsum_pos ha_pos
  · have ha_neg : a < 0 := lt_of_le_of_ne ha ha0
    have hsum_neg : a + b < 0 := by
      calc
        a + b ≤ a + 0 := add_le_add le_rfl hb
        _ = a := add_zero a
        _ < 0 := ha_neg
    exact EReal.mul_pos_iff.mpr (Or.inr ⟨hsum_neg, ha_neg⟩)

/-- Each strict summand `a` of `x` satisfies `0 < x * a`. -/
lemma IsStrictSummand.mul_pos {A : Set EReal} {x a : EReal} (h : IsStrictSummand A x a) :
    0 < x * a :=
  h.isSummand.mul_pos

/-- For positive `x, y ∈ A` with `x + y ∈ A`, `y` is a summand of `x + y` in `A`. -/
lemma IsSummand.add_right {A : Set EReal} {x y : EReal}
    (hxA : x ∈ A) (hyA : y ∈ A) (hxyA : x + y ∈ A) (hx : 0 < x) (hy : 0 < y) :
    IsSummand A (x + y) y := by
  have hsum : 0 < x + y := by
    calc
      (0 : EReal) < x := hx
      _ = x + 0 := (add_zero x).symm
      _ ≤ x + y := add_le_add le_rfl hy.le
  exact ⟨hxyA, hyA, hsum.ne', hy.ne', x, hxA, add_comm x y, (EReal.mul_pos hy hx).le⟩

/-- For negative `x, y ∈ A` with `x + y ∈ A`, `y` is a summand of `x + y` in `A`. -/
lemma IsSummand.add_right_of_neg {A : Set EReal} {x y : EReal}
    (hxA : x ∈ A) (hyA : y ∈ A) (hxyA : x + y ∈ A) (hx : x < 0) (hy : y < 0) :
    IsSummand A (x + y) y := by
  have hsum : x + y < 0 := by
    calc
      x + y ≤ x + 0 := add_le_add le_rfl hy.le
      _ = x := add_zero x
      _ < 0 := hx
  exact ⟨hxyA, hyA, hsum.ne, hy.ne, x, hxA, add_comm x y,
    (EReal.mul_pos_iff.mpr (Or.inr ⟨hy, hx⟩)).le⟩

/-- For positive `x, y ∈ A` with `x + y ∈ A`, `x` is a summand of `x + y` in `A`. -/
lemma IsSummand.add_left {A : Set EReal} {x y : EReal}
    (hxA : x ∈ A) (hyA : y ∈ A) (hxyA : x + y ∈ A) (hx : 0 < x) (hy : 0 < y) :
    IsSummand A (x + y) x :=
  add_comm x y ▸ IsSummand.add_right hyA hxA (add_comm x y ▸ hxyA) hy hx

/-- For negative `x, y ∈ A` with `x + y ∈ A`, `x` is a summand of `x + y` in `A`. -/
lemma IsSummand.add_left_of_neg {A : Set EReal} {x y : EReal}
    (hxA : x ∈ A) (hyA : y ∈ A) (hxyA : x + y ∈ A) (hx : x < 0) (hy : y < 0) :
    IsSummand A (x + y) x :=
  add_comm x y ▸ IsSummand.add_right_of_neg hyA hxA (add_comm x y ▸ hxyA) hy hx

/-- For `0 ≤ x` and `0 < y` with `x, y, x + y ∈ A`, `y` is a summand of `x + y` in `A`. -/
lemma IsSummand.add_right_of_nonneg {A : Set EReal} {x y : EReal}
    (hxA : x ∈ A) (hyA : y ∈ A) (hxyA : x + y ∈ A) (hx : 0 ≤ x) (hy : 0 < y) :
    IsSummand A (x + y) y := by
  have hsum : 0 < x + y := by
    calc
      (0 : EReal) < y := hy
      _ = 0 + y := (zero_add y).symm
      _ ≤ x + y := add_le_add hx le_rfl
  exact ⟨hxyA, hyA, hsum.ne', hy.ne', x, hxA, add_comm x y, EReal.mul_nonneg hy.le hx⟩

/-- For `x ≤ 0` and `y < 0` with `x, y, x + y ∈ A`, `y` is a summand of `x + y` in `A`. -/
lemma IsSummand.add_right_of_nonpos {A : Set EReal} {x y : EReal}
    (hxA : x ∈ A) (hyA : y ∈ A) (hxyA : x + y ∈ A) (hx : x ≤ 0) (hy : y < 0) :
    IsSummand A (x + y) y := by
  have hsum : x + y < 0 := by
    calc
      x + y ≤ 0 + y := add_le_add hx le_rfl
      _ = y := zero_add y
      _ < 0 := hy
  exact ⟨hxyA, hyA, hsum.ne, hy.ne, x, hxA, add_comm x y,
    EReal.mul_nonneg_iff.mpr (Or.inr ⟨hy.le, hx⟩)⟩

private lemma ereal_neg_add_of_mul_nonneg {a b : EReal} (hmul : 0 ≤ a * b) :
    -(a + b) = -a + -b := by
  have h1 : a ≠ ⊥ ∨ b ≠ ⊤ := by
    by_cases ha : a = ⊥
    · right
      rintro rfl
      simp [ha] at hmul
    · exact Or.inl ha
  have h2 : a ≠ ⊤ ∨ b ≠ ⊥ := by
    by_cases ha : a = ⊤
    · right
      rintro rfl
      simp [ha] at hmul
    · exact Or.inl ha
  rw [EReal.neg_add h1 h2, sub_eq_add_neg]

/-- Negation preserves summands in `EReal`. -/
lemma IsSummand.neg {A : Set EReal} {x a : EReal} (h : IsSummand A x a) :
    IsSummand (Neg.neg '' A) (-x) (-a) := by
  obtain ⟨hxA, haA, hx0, ha0, b, hbA, hadd, hmul⟩ := h
  refine ⟨⟨x, hxA, rfl⟩, ⟨a, haA, rfl⟩,
    mt EReal.neg_eq_zero_iff.mp hx0, mt EReal.neg_eq_zero_iff.mp ha0,
    -b, ⟨b, hbA, rfl⟩, ?_, ?_⟩
  · rw [hadd, ereal_neg_add_of_mul_nonneg hmul]
  · simpa [neg_mul, mul_neg] using hmul

/-- Negation equivalence for `IsSummand`. -/
lemma isSummand_neg_iff {A : Set EReal} {x a : EReal} :
    IsSummand (Neg.neg '' A) (-x) (-a) ↔ IsSummand A x a := by
  constructor
  · intro h
    simpa [Set.image_image] using h.neg
  · exact IsSummand.neg

/-- Negation preserves strict summands in `EReal`. -/
lemma IsStrictSummand.neg {A : Set EReal} {x a : EReal} (h : IsStrictSummand A x a) :
    IsStrictSummand (Neg.neg '' A) (-x) (-a) := by
  obtain ⟨hxA, haA, hx0, ha0, b, hbA, hadd, hmul⟩ := h
  refine ⟨⟨x, hxA, rfl⟩, ⟨a, haA, rfl⟩,
    mt EReal.neg_eq_zero_iff.mp hx0, mt EReal.neg_eq_zero_iff.mp ha0,
    -b, ⟨b, hbA, rfl⟩, ?_, ?_⟩
  · rw [hadd, ereal_neg_add_of_mul_nonneg hmul.le]
  · simpa [neg_mul, mul_neg] using hmul

/-- Negation equivalence for `IsStrictSummand`. -/
lemma isStrictSummand_neg_iff {A : Set EReal} {x a : EReal} :
    IsStrictSummand (Neg.neg '' A) (-x) (-a) ↔ IsStrictSummand A x a := by
  constructor
  · intro h
    simpa [Set.image_image] using h.neg
  · exact IsStrictSummand.neg

end Summands

end Papers.arxiv_2211_17105
