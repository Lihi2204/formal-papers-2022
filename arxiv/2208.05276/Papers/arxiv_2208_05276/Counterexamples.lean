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

public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2208_05276.Defs

/-!
# Counterexamples, Separation Witnesses, and Intended-Domain Non-Vacuity Witnesses

This module constructs concrete non-commutative, non-discretely-ordered semigroups accompanying
the formalization of Susmita Mallick, *"On $m$-bi-interior ideals of an ordered semigroup"*,
`arXiv:2208.05276v1`.

Four algebraic-order carriers are constructed in `Papers.arxiv_2208_05276`:

1. **`Papers.arxiv_2208_05276.LeftZeroOrd3`** (`|S| = 3`, valid for all $m \in \mathbb{N}_+$):
   a 3-element left-zero semigroup on `Fin 3` with partial order $0 < 1$ and $2$ incomparable.
   It is non-commutative, non-discretely ordered, and $m$-regular for every $m \in \mathbb{N}_+$,
   while $T = \{0, 1\}$ is an $m$-right ideal and $B = \{2\}$ is an $m$-bi-interior ideal (and
   $m$-right ideal) with $B \cap T = \emptyset$, refuting the unguarded intersection claim when
   $(B \cap T) \neq \emptyset$ is omitted.
2. **`Papers.arxiv_2208_05276.UpperTriPath6`** (`|S| = 6`):
   the 6-element subsemigroup $\{0, b = E_{01} + E_{23}, s = E_{12}, bs = E_{02}, sb = E_{13},
   bsb = E_{03}\}$ of strictly upper-triangular $4 \times 4$ matrices over $\mathbb{N}$, ordered by
   $0 \le x$ for all $x$ with distinct nonzero matrices incomparable. The subsemigroup subset
   $B = \{0, b\}$ is a $1$-interior ideal and $1$-bi-interior ideal ($S B S = \{0\} \subseteq B$)
   that fails to be a $1$-bi-ideal ($b s b = \mathit{bsb} \notin B$), while `UpperTriPath6` is
   neither $1$-regular nor $1$-simple.
3. **`Papers.arxiv_2208_05276.RegularBand12`** (`|S| = 12`, valid for all $m \in \mathbb{N}_+$):
   the 12-element ordered band isomorphic to
   `LeftZeroOrd3 × Semigroup.RightZeroSemigroup (Fin 2) × AndBool`, witnessing that a
   non-commutative ordered semigroup without two-sided identity and with non-discrete partial order
   can be $m$-regular while simultaneously admitting proper nonempty $m$-right, $m$-left, two-sided
   $m$-ideals, and a proper $m$-bi-interior ideal $B = R \cap L$ that is neither an $m$-left ideal
   nor an $m$-right ideal, with $(B \cap I \cap L)$ nonempty.
4. **`Papers.arxiv_2208_05276.SimpleNonAbelianOrd`**
   (infinite, valid for all $m \in \mathbb{N}_+$): the infinite non-abelian ordered group on
   $\mathrm{Perm}(\mathrm{Fin}\;3) \times \mathrm{Multiplicative}\;\mathbb{Z}$ with fiberwise
   integer order, simultaneously $m$-simple, $m$-bi-interior-simple, and $m$-regular for every
   $m \in \mathbb{N}_+$.

## Main declarations

- Proposition 2.3(9) empty-intersection counterexample:
  - `Papers.arxiv_2208_05276.LeftZeroOrd3`
  - `Papers.arxiv_2208_05276.not_isMBiInteriorIdeal_inter_leftZeroOrd3`
  - `Papers.arxiv_2208_05276.not_forall_isMBiInteriorIdeal_inter_isMRightIdeal`
- Separation of $m$-bi-interior ideals from $m$-bi-ideals:
  - `Papers.arxiv_2208_05276.upperTriPath6Mat`, `Papers.arxiv_2208_05276.UpperTriPath6`
  - `Papers.arxiv_2208_05276.isMBiInteriorIdeal_not_isMBiIdeal_upperTriPath6`
  - `Papers.arxiv_2208_05276.exists_isMBiInteriorIdeal_not_isMBiIdeal`
- Joint intended-domain witness for $m$-regular main theorems:
  - `Papers.arxiv_2208_05276.AndBool`, `Papers.arxiv_2208_05276.RegularBand12`
  - `Papers.arxiv_2208_05276.intendedDomain_isMRegular_regularBand12`
  - `Papers.arxiv_2208_05276.exists_intendedDomain_isMRegular_witness`
- Joint intended-domain witness for $m$-simple and $m$-bi-interior-simple main theorems:
  - `Papers.arxiv_2208_05276.SimpleNonAbelianOrd`
  - `Papers.arxiv_2208_05276.intendedDomain_isMSimple_simpleNonAbelianOrd`
  - `Papers.arxiv_2208_05276.exists_intendedDomain_isMSimple_witness`

## Source correspondence

- `main.tex` (`arXiv:2208.05276v1`):
  - Proposition 2.3(9) (`\label{L}`, lines 237–239, 312–318):
    `Papers.arxiv_2208_05276.LeftZeroOrd3`,
    `Papers.arxiv_2208_05276.not_isMBiInteriorIdeal_inter_leftZeroOrd3`,
    `Papers.arxiv_2208_05276.not_forall_isMBiInteriorIdeal_inter_isMRightIdeal`
  - Separation remark preceding Theorem 2.4 (lines 324–325) and hypothesis sharpness for
    Theorems 1.10, 2.4, and 2.10:
    `Papers.arxiv_2208_05276.UpperTriPath6`,
    `Papers.arxiv_2208_05276.isMBiInteriorIdeal_not_isMBiIdeal_upperTriPath6`,
    `Papers.arxiv_2208_05276.exists_isMBiInteriorIdeal_not_isMBiIdeal`
  - Intended-domain non-vacuity for Lemma 1.9 and Theorems 1.10,
    2.7, 2.8, 2.9, and 2.10:
    `Papers.arxiv_2208_05276.RegularBand12`,
    `Papers.arxiv_2208_05276.intendedDomain_isMRegular_regularBand12`,
    `Papers.arxiv_2208_05276.exists_intendedDomain_isMRegular_witness`
  - Intended-domain non-vacuity for Theorems 2.4 and 2.6:
    `Papers.arxiv_2208_05276.SimpleNonAbelianOrd`,
    `Papers.arxiv_2208_05276.intendedDomain_isMSimple_simpleNonAbelianOrd`,
    `Papers.arxiv_2208_05276.exists_intendedDomain_isMSimple_witness`

## Formalization Notes

- Proposition 2.3(9) (`\label{L}`, lines 237–239) states that if $T$ is an $m$-right ideal and $B$
  is an $m$-bi-interior ideal of an ordered semigroup $S$, then $B \cap T$ is an $m$-bi-interior
  ideal of $S$, omitting the nonemptiness condition $(B \cap T) \neq \emptyset$ that was explicitly
  included in Proposition 2.3(3) (line 216). In `LeftZeroOrd3` (`x * y = x`, $0 < 1$), $T = \{0,
  1\}$ is an $m$-right ideal and $B = \{2\}$ is an $m$-bi-interior ideal for every $m \in
  \mathbb{N}_+$, whereas $B \cap T = \emptyset$ is not nonempty and therefore not an
  $m$-bi-interior ideal (`Papers.arxiv_2208_05276.not_isMBiInteriorIdeal_inter_leftZeroOrd3`,
  `Papers.arxiv_2208_05276.not_forall_isMBiInteriorIdeal_inter_isMRightIdeal`).
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2208_05276

/-! ### Private Helpers on Ordered Bands and Ordered Groups -/

section PrivateHelpers

private lemma ppow_eq_self_of_idempotent {S : Type*} [Semigroup S] {x : S} (hx : x * x = x)
    (m : ℕ+) : Semigroup.ppow x m = x :=
  PNat.recOn m (Semigroup.ppow_one x) fun k ih ↦ by
    rw [Semigroup.ppow_succ, ih, hx]

private lemma mem_setMulPow_univ_of_idempotent {S : Type*} [Semigroup S] {x : S} (hx : x * x = x)
    (m : ℕ+) : x ∈ Semigroup.setMulPow (Set.univ : Set S) m := by
  have hmem := Semigroup.ppow_mem_setMulPow (Set.mem_univ x) m
  rwa [ppow_eq_self_of_idempotent hx m] at hmem

private lemma isMRegular_of_forall_mul_self {S : Type*} [Semigroup S] [PartialOrder S]
    (hband : ∀ x : S, x * x = x) (m : ℕ+) : IsMRegular S m := by
  rw [isMRegular_iff]
  intro a
  rw [isMRegularElem_iff]
  refine ⟨a, mem_setMulPow_univ_of_idempotent (hband a) m, ?_⟩
  rw [hband a, hband a]

private lemma setMulPow_univ_eq_univ_of_group {G : Type*} [Group G] (m : ℕ+) :
    Semigroup.setMulPow (Set.univ : Set G) m = Set.univ := by
  ext g
  simp only [Set.mem_univ, iff_true]
  have h1 : (1 : G) ∈ Semigroup.setMulPow (Set.univ : Set G) m :=
    mem_setMulPow_univ_of_idempotent (mul_one (1 : G)) m
  have hg1 := (Semigroup.isTwoSidedIdeal_setMulPow_univ m).mul_left g h1
  rwa [mul_one] at hg1

end PrivateHelpers

/-! ### 1. Discrepancy Counterexample `LeftZeroOrd3` for All $m \in \mathbb{N}_+$ -/

/-- The 3-element ordered left-zero semigroup on `Fin 3` with multiplication `x * y = x` and
partial order $0 < 1$ ($2$ incomparable with $0$ and $1$). -/
@[ext]
structure LeftZeroOrd3 where
  /-- Underlying index in `Fin 3`. -/
  val : Fin 3
  deriving DecidableEq

namespace LeftZeroOrd3

/-- Canonical bijection between `LeftZeroOrd3` and `Fin 3`. -/
@[expose] def equiv : LeftZeroOrd3 ≃ Fin 3 where
  toFun := val
  invFun := mk
  left_inv := fun ⟨_⟩ ↦ rfl
  right_inv _ := rfl

lemma equiv_def : equiv = ⟨val, mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩ := rfl
@[simp, grind =] theorem equiv_apply (x : LeftZeroOrd3) : equiv x = x.val := rfl
@[simp, grind =] theorem equiv_symm_apply (i : Fin 3) : equiv.symm i = ⟨i⟩ := rfl

/-- Finite enumeration of `LeftZeroOrd3` via `Fin 3`. -/
instance instFintype : Fintype LeftZeroOrd3 := Fintype.ofEquiv (Fin 3) equiv.symm

/-- Left-zero semigroup structure `x * y = x` on `LeftZeroOrd3`. -/
instance instSemigroup : Semigroup LeftZeroOrd3 where
  mul x _ := x
  mul_assoc _ _ _ := rfl

@[simp, grind =] theorem mul_eq (x y : LeftZeroOrd3) : x * y = x := rfl

/-- Partial order on `LeftZeroOrd3` with a single strict comparison `⟨0⟩ < ⟨1⟩` and `⟨2⟩`
incomparable. -/
instance instPartialOrder : PartialOrder LeftZeroOrd3 where
  le x y := x = y ∨ (x.val = 0 ∧ y.val = 1)
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hxy hyz :=
    hxy.elim (fun e ↦ e ▸ hyz) fun ⟨hx0, hy1⟩ ↦
      hyz.elim (fun e ↦ Or.inr ⟨hx0, e ▸ hy1⟩) fun ⟨hy0, _⟩ ↦
        absurd (hy0.symm.trans hy1) (by decide)
  le_antisymm _ _ hxy hyx :=
    hxy.elim id fun ⟨_, hy1⟩ ↦
      hyx.elim Eq.symm fun ⟨hy0, _⟩ ↦
        absurd (hy0.symm.trans hy1) (by decide)

@[simp, grind =] theorem le_iff (x y : LeftZeroOrd3) :
    x ≤ y ↔ x = y ∨ (x.val = 0 ∧ y.val = 1) := Iff.rfl

/-- Left multiplication in `LeftZeroOrd3` is monotone (`a * b₁ = a ≤ a = a * b₂`). -/
instance instMulLeftMono : MulLeftMono LeftZeroOrd3 :=
  ⟨fun _ _ _ _ ↦ le_rfl⟩

/-- Right multiplication in `LeftZeroOrd3` is monotone (`b₁ * a = b₁ ≤ b₂ = b₂ * a`). -/
instance instMulRightMono : MulRightMono LeftZeroOrd3 :=
  ⟨fun _ _ _ h ↦ h⟩

/-- `LeftZeroOrd3` is inhabited by `⟨0⟩`. -/
instance instNonempty : Nonempty LeftZeroOrd3 := ⟨⟨0⟩⟩

/-- `LeftZeroOrd3` has at least two distinct elements (`⟨0⟩ ≠ ⟨1⟩`). -/
instance instNontrivial : Nontrivial LeftZeroOrd3 :=
  ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩

/-- `LeftZeroOrd3` is non-commutative. -/
theorem exists_mul_ne_comm : ∃ x y : LeftZeroOrd3, x * y ≠ y * x :=
  ⟨⟨0⟩, ⟨1⟩, by decide⟩

/-- The partial order on `LeftZeroOrd3` is non-discrete (`⟨0⟩ < ⟨1⟩`). -/
theorem exists_lt : ∃ x y : LeftZeroOrd3, x < y :=
  ⟨⟨0⟩, ⟨1⟩, lt_iff_le_not_ge.mpr ⟨Or.inr ⟨rfl, rfl⟩, by simp⟩⟩

/-- `LeftZeroOrd3` is $m$-regular for every $m \in \mathbb{N}_+$. -/
theorem isMRegular (m : ℕ+) : IsMRegular LeftZeroOrd3 m :=
  isMRegular_of_forall_mul_self (fun _ ↦ rfl) m

private lemma isLowerSet_zero_or_one :
    IsLowerSet {x : LeftZeroOrd3 | x.val = 0 ∨ x.val = 1} := by
  intro a b hba ha
  rcases le_iff b a |>.mp hba with rfl | ⟨hb0, _⟩
  · exact ha
  · exact Or.inl hb0

private lemma isLowerSet_eq_two :
    IsLowerSet {x : LeftZeroOrd3 | x.val = 2} := by
  intro a b hba ha
  rcases le_iff b a |>.mp hba with rfl | ⟨_, ha1⟩
  · exact ha
  · exact absurd (ha1.symm.trans ha) (by decide)

/-- The subset `{x | x.val = 0 ∨ x.val = 1}` is an $m$-right ideal of `LeftZeroOrd3` for every
$m \in \mathbb{N}_+$. -/
theorem isMRightIdeal_zero_or_one (m : ℕ+) :
    IsMRightIdeal m {x : LeftZeroOrd3 | x.val = 0 ∨ x.val = 1} := by
  rw [isMRightIdeal_iff, isSubsemigroupSet_iff, ← isLowerSet_iff_coe_lowerClosure_eq]
  exact ⟨⟨⟨⟨0⟩, Or.inl rfl⟩, by rintro _ ⟨a, ha, _, _, rfl⟩; exact ha⟩,
    by rintro _ ⟨a, ha, _, _, rfl⟩; exact ha, isLowerSet_zero_or_one⟩

/-- The singleton subset `{x | x.val = 2}` is an $m$-right ideal of `LeftZeroOrd3` for every
$m \in \mathbb{N}_+$. -/
theorem isMRightIdeal_eq_two (m : ℕ+) :
    IsMRightIdeal m {x : LeftZeroOrd3 | x.val = 2} := by
  rw [isMRightIdeal_iff, isSubsemigroupSet_iff, ← isLowerSet_iff_coe_lowerClosure_eq]
  exact ⟨⟨⟨⟨2⟩, rfl⟩, by rintro _ ⟨a, ha, _, _, rfl⟩; exact ha⟩,
    by rintro _ ⟨a, ha, _, _, rfl⟩; exact ha, isLowerSet_eq_two⟩

/-- The singleton subset `{x | x.val = 2}` is an $m$-bi-interior ideal of `LeftZeroOrd3` for every
$m \in \mathbb{N}_+$. -/
theorem isMBiInteriorIdeal_eq_two (m : ℕ+) :
    IsMBiInteriorIdeal m {x : LeftZeroOrd3 | x.val = 2} := by
  have hlow : (lowerClosure {x : LeftZeroOrd3 | x.val = 2} : Set LeftZeroOrd3) =
      {x : LeftZeroOrd3 | x.val = 2} :=
    isLowerSet_iff_coe_lowerClosure_eq.mp isLowerSet_eq_two
  rw [isMBiInteriorIdeal_iff]
  refine ⟨⟨⟨2⟩, rfl⟩, ?_, hlow⟩
  have hsub : {x : LeftZeroOrd3 | x.val = 2} *
      Semigroup.setMulPow (Set.univ : Set LeftZeroOrd3) m *
      {x : LeftZeroOrd3 | x.val = 2} ⊆ {x : LeftZeroOrd3 | x.val = 2} := by
    rintro _ ⟨_, ⟨a, ha, _, _, rfl⟩, _, _, rfl⟩; exact ha
  exact Set.inter_subset_left.trans ((coe_lowerClosure_mono hsub).trans hlow.subset)

end LeftZeroOrd3

/-- Concrete counterexample on `LeftZeroOrd3` for every $m \in \mathbb{N}_+$: `LeftZeroOrd3` is
non-commutative, non-discretely ordered, and $m$-regular, $T = \{0, 1\}$ is an $m$-right ideal,
and $B = \{2\}$ is both an $m$-right ideal and an $m$-bi-interior ideal, yet $B \cap T = \emptyset$
is not an $m$-bi-interior ideal. -/
theorem not_isMBiInteriorIdeal_inter_leftZeroOrd3 (m : ℕ+) :
    (∃ x y : LeftZeroOrd3, x * y ≠ y * x) ∧ (∃ x y : LeftZeroOrd3, x < y) ∧
      IsMRegular LeftZeroOrd3 m ∧
      IsMRightIdeal m {x : LeftZeroOrd3 | x.val = 0 ∨ x.val = 1} ∧
      IsMRightIdeal m {x : LeftZeroOrd3 | x.val = 2} ∧
      IsMBiInteriorIdeal m {x : LeftZeroOrd3 | x.val = 2} ∧
      ({x : LeftZeroOrd3 | x.val = 2} ∩
        {x : LeftZeroOrd3 | x.val = 0 ∨ x.val = 1} : Set LeftZeroOrd3) = ∅ ∧
      ¬ IsMBiInteriorIdeal m
        ({x : LeftZeroOrd3 | x.val = 2} ∩ {x : LeftZeroOrd3 | x.val = 0 ∨ x.val = 1}) := by
  have hinter : ({x : LeftZeroOrd3 | x.val = 2} ∩
      {x : LeftZeroOrd3 | x.val = 0 ∨ x.val = 1} : Set LeftZeroOrd3) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h2, h0 | h1⟩ <;> [exact absurd (h2.symm.trans h0) (by decide);
      exact absurd (h2.symm.trans h1) (by decide)]
  refine ⟨LeftZeroOrd3.exists_mul_ne_comm, LeftZeroOrd3.exists_lt, LeftZeroOrd3.isMRegular m,
    LeftZeroOrd3.isMRightIdeal_zero_or_one m, LeftZeroOrd3.isMRightIdeal_eq_two m,
    LeftZeroOrd3.isMBiInteriorIdeal_eq_two m, hinter, fun hB ↦ ?_⟩
  rw [hinter] at hB
  exact Set.not_nonempty_empty hB.nonempty

/-- For every $m \in \mathbb{N}_+$, it is not true for all ordered semigroups $S$, $m$-right ideals
$T$, and $m$-bi-interior ideals $B$ that $B \cap T$ is an $m$-bi-interior ideal without assuming
$(B \cap T)$ is nonempty. -/
theorem not_forall_isMBiInteriorIdeal_inter_isMRightIdeal (m : ℕ+) :
    ¬ ∀ (S : Type) [Semigroup S] [PartialOrder S] [MulLeftMono S] [MulRightMono S]
        [Nonempty S] (T B : Set S),
      IsMRightIdeal m T → IsMBiInteriorIdeal m B → IsMBiInteriorIdeal m (B ∩ T) := by
  intro hall
  have hc := not_isMBiInteriorIdeal_inter_leftZeroOrd3 m
  exact hc.2.2.2.2.2.2.2 (hall LeftZeroOrd3
    {x : LeftZeroOrd3 | x.val = 0 ∨ x.val = 1} {x : LeftZeroOrd3 | x.val = 2}
    hc.2.2.2.1 hc.2.2.2.2.2.1)

/-! ### 2. Separation of `IsMBiInteriorIdeal` from `IsMBiIdeal` (`UpperTriPath6`) -/

/-- Indexed basis of the 6-element strictly upper-triangular $4 \times 4$ matrix subsemigroup
$\{0, E_{01} + E_{23}, E_{12}, E_{02}, E_{13}, E_{03}\}$ over $\mathbb{N}$. -/
@[expose] def upperTriPath6Mat : Fin 6 → Matrix (Fin 4) (Fin 4) ℕ
  | 0 => 0
  | 1 => Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then 1 else 0
  | 2 => Matrix.of fun i j ↦ if i = 1 ∧ j = 2 then 1 else 0
  | 3 => Matrix.of fun i j ↦ if i = 0 ∧ j = 2 then 1 else 0
  | 4 => Matrix.of fun i j ↦ if i = 1 ∧ j = 3 then 1 else 0
  | 5 => Matrix.of fun i j ↦ if i = 0 ∧ j = 3 then 1 else 0

lemma upperTriPath6Mat_def (k : Fin 6) :
    upperTriPath6Mat k = match k with
      | 0 => 0
      | 1 => Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then 1 else 0
      | 2 => Matrix.of fun i j ↦ if i = 1 ∧ j = 2 then 1 else 0
      | 3 => Matrix.of fun i j ↦ if i = 0 ∧ j = 2 then 1 else 0
      | 4 => Matrix.of fun i j ↦ if i = 1 ∧ j = 3 then 1 else 0
      | 5 => Matrix.of fun i j ↦ if i = 0 ∧ j = 3 then 1 else 0 := rfl

@[simp, grind =]
theorem upperTriPath6Mat_zero : upperTriPath6Mat 0 = 0 := rfl

private def upperTriPath6MulIdx : Fin 6 → Fin 6 → Fin 6
  | 1, 2 => 3
  | 2, 1 => 4
  | 1, 4 => 5
  | 3, 1 => 5
  | _, _ => 0

private lemma upperTriPath6Mat_mul (a b : Fin 6) :
    upperTriPath6Mat a * upperTriPath6Mat b = upperTriPath6Mat (upperTriPath6MulIdx a b) := by
  revert a b
  decide

private lemma upperTriPath6Mat_injective : Function.Injective upperTriPath6Mat := by
  have hcheck : ∀ x y : Fin 6, upperTriPath6Mat x = upperTriPath6Mat y → x = y := by decide
  exact fun a b hab ↦ hcheck a b hab

/-- The 6-element ordered semigroup of strictly upper-triangular $4 \times 4$ matrices
$\{0, b = E_{01} + E_{23}, s = E_{12}, bs = E_{02}, sb = E_{13}, bsb = E_{03}\}$ over $\mathbb{N}$,
ordered with $0$ as minimum element and distinct nonzero elements incomparable. -/
@[ext]
structure UpperTriPath6 where
  /-- Underlying $4 \times 4$ matrix over $\mathbb{N}$. -/
  mat : Matrix (Fin 4) (Fin 4) ℕ
  /-- Membership witness in the 6-element subsemigroup `{upperTriPath6Mat k | k : Fin 6}`. -/
  mem_range : ∃ k : Fin 6, upperTriPath6Mat k = mat

namespace UpperTriPath6

/-- Decidable equality on `UpperTriPath6` inherited from the underlying $4 \times 4$ matrix. -/
instance instDecidableEq : DecidableEq UpperTriPath6 :=
  fun x y ↦ decidable_of_iff (x.mat = y.mat) UpperTriPath6.ext_iff.symm

/-- Canonical constructor embedding `Fin 6` into `UpperTriPath6` via `upperTriPath6Mat`. -/
@[expose] def ofIdx (k : Fin 6) : UpperTriPath6 := ⟨upperTriPath6Mat k, k, rfl⟩

lemma ofIdx_def (k : Fin 6) : ofIdx k = ⟨upperTriPath6Mat k, k, rfl⟩ := rfl
@[simp, grind =] theorem ofIdx_mat (k : Fin 6) : (ofIdx k).mat = upperTriPath6Mat k := rfl

@[simp, grind =] theorem ofIdx_inj {i j : Fin 6} : ofIdx i = ofIdx j ↔ i = j :=
  ⟨fun h ↦ upperTriPath6Mat_injective (congrArg mat h), fun h ↦ h ▸ rfl⟩

/-- Absorbing zero element `0` of `UpperTriPath6`. -/
instance instZero : Zero UpperTriPath6 := ⟨ofIdx 0⟩

@[simp, grind =] theorem zero_mat : (0 : UpperTriPath6).mat = 0 := rfl

/-- Generator $b = E_{01} + E_{23}$ of `UpperTriPath6`. -/
@[expose] def b : UpperTriPath6 := ofIdx 1
lemma b_def : b = ofIdx 1 := rfl

/-- Generator $s = E_{12}$ of `UpperTriPath6`. -/
@[expose] def s : UpperTriPath6 := ofIdx 2
lemma s_def : s = ofIdx 2 := rfl

/-- Product element $bs = E_{02}$ of `UpperTriPath6`. -/
@[expose] def bs : UpperTriPath6 := ofIdx 3
lemma bs_def : bs = ofIdx 3 := rfl

/-- Product element $sb = E_{13}$ of `UpperTriPath6`. -/
@[expose] def sb : UpperTriPath6 := ofIdx 4
lemma sb_def : sb = ofIdx 4 := rfl

/-- Triple product element $bsb = E_{03}$ of `UpperTriPath6`. -/
@[expose] def bsb : UpperTriPath6 := ofIdx 5
lemma bsb_def : bsb = ofIdx 5 := rfl

/-- Finite enumeration of `UpperTriPath6` as the image of `Fin 6` under `ofIdx`. -/
instance instFintype : Fintype UpperTriPath6 where
  elems := Finset.univ.map ⟨ofIdx, fun _ _ h ↦ ofIdx_inj.mp h⟩
  complete x := by
    obtain ⟨k, hk⟩ := x.mem_range
    rw [Finset.mem_map]
    exact ⟨k, Finset.mem_univ k, UpperTriPath6.ext hk⟩

/-- Semigroup structure on `UpperTriPath6` induced by matrix multiplication in
`Matrix (Fin 4) (Fin 4) ℕ`. -/
instance instSemigroup : Semigroup UpperTriPath6 where
  mul x y :=
    ⟨x.mat * y.mat, by
      obtain ⟨i, hi⟩ := x.mem_range
      obtain ⟨j, hj⟩ := y.mem_range
      rw [← hi, ← hj, upperTriPath6Mat_mul]
      exact ⟨upperTriPath6MulIdx i j, rfl⟩⟩
  mul_assoc x y z := UpperTriPath6.ext (mul_assoc x.mat y.mat z.mat)

@[simp, grind =]
theorem mul_mat (x y : UpperTriPath6) : (x * y).mat = x.mat * y.mat := rfl

private lemma ofIdx_mul_ofIdx (i j : Fin 6) :
    ofIdx i * ofIdx j = ofIdx (upperTriPath6MulIdx i j) :=
  UpperTriPath6.ext (upperTriPath6Mat_mul i j)

@[simp, grind =]
theorem zero_mul_eq (x : UpperTriPath6) : (0 : UpperTriPath6) * x = 0 :=
  UpperTriPath6.ext (Matrix.zero_mul x.mat)

@[simp, grind =]
theorem mul_zero_eq (x : UpperTriPath6) : x * (0 : UpperTriPath6) = 0 :=
  UpperTriPath6.ext (Matrix.mul_zero x.mat)

/-- Partial order on `UpperTriPath6` with `0` as minimum element and distinct nonzero matrices
incomparable (`x ≤ y ↔ x = 0 ∨ x = y`). -/
instance instPartialOrder : PartialOrder UpperTriPath6 where
  le x y := x = 0 ∨ x = y
  le_refl _ := Or.inr rfl
  le_trans _ _ _ hxy hyz := hxy.elim Or.inl fun e ↦ e ▸ hyz
  le_antisymm _ _ hxy hyx :=
    hxy.elim (fun hx0 ↦ hyx.elim (fun hy0 ↦ hx0.trans hy0.symm) Eq.symm) id

@[simp, grind =]
theorem le_iff (x y : UpperTriPath6) : x ≤ y ↔ x = 0 ∨ x = y := Iff.rfl

/-- Left multiplication in `UpperTriPath6` preserves the flat-zero partial order since `0` is a
right zero of left multiplication (`a * 0 = 0`). -/
instance instMulLeftMono : MulLeftMono UpperTriPath6 :=
  ⟨fun a _ _ h ↦ h.elim (fun hb0 ↦ Or.inl (hb0 ▸ mul_zero_eq a)) fun e ↦ Or.inr (congrArg _ e)⟩

/-- Right multiplication in `UpperTriPath6` preserves the flat-zero partial order since `0` is a
left zero of right multiplication (`0 * a = 0`). -/
instance instMulRightMono : MulRightMono UpperTriPath6 :=
  ⟨fun a _ _ h ↦
    h.elim (fun hb0 ↦ Or.inl (hb0 ▸ zero_mul_eq a)) fun e ↦ Or.inr (congrArg (· * a) e)⟩

/-- `UpperTriPath6` is inhabited by `0`. -/
instance instNonempty : Nonempty UpperTriPath6 := ⟨0⟩

/-- `UpperTriPath6` is nontrivial (`0 ≠ b`). -/
instance instNontrivial : Nontrivial UpperTriPath6 :=
  ⟨⟨0, b, fun h ↦ absurd (ofIdx_inj.mp h) (by decide)⟩⟩

private lemma isLowerSet_of_zero_mem {A : Set UpperTriPath6} (h0 : (0 : UpperTriPath6) ∈ A) :
    IsLowerSet A := by
  intro x y hyx hx
  rcases le_iff y x |>.mp hyx with rfl | rfl
  · exact h0
  · exact hx

private lemma mul_b_mul_eq_zero (x z : UpperTriPath6) : x * b * z = 0 := by
  obtain ⟨i, hi⟩ := x.mem_range
  obtain ⟨k, hk⟩ := z.mem_range
  have hx : x = ofIdx i := UpperTriPath6.ext hi.symm
  have hz : z = ofIdx k := UpperTriPath6.ext hk.symm
  rw [hx, hz, b_def, ofIdx_mul_ofIdx, ofIdx_mul_ofIdx]
  have hidx : ∀ u w : Fin 6, upperTriPath6MulIdx (upperTriPath6MulIdx u 1) w = 0 := by decide
  rw [hidx i k]
  rfl

private lemma bsb_mul_eq_zero (x : UpperTriPath6) : bsb * x = 0 := by
  obtain ⟨i, hi⟩ := x.mem_range
  have hx : x = ofIdx i := UpperTriPath6.ext hi.symm
  rw [hx, bsb_def, ofIdx_mul_ofIdx]
  have hidx : ∀ u : Fin 6, upperTriPath6MulIdx 5 u = 0 := by decide
  rw [hidx i]
  rfl

end UpperTriPath6

/-- Concrete separation on `UpperTriPath6`: the carrier is non-commutative (`b * s ≠ s * b`) and
non-discretely ordered (`0 < b`), `{0, b}` is a subsemigroup subset, a $1$-interior ideal, and a
$1$-bi-interior ideal, yet `{0, b}` is not a $1$-bi-ideal and `UpperTriPath6` is neither
$1$-regular nor $1$-simple. -/
theorem isMBiInteriorIdeal_not_isMBiIdeal_upperTriPath6 :
    UpperTriPath6.b * UpperTriPath6.s ≠ UpperTriPath6.s * UpperTriPath6.b ∧
      (0 : UpperTriPath6) < UpperTriPath6.b ∧
      IsSubsemigroupSet ({0, UpperTriPath6.b} : Set UpperTriPath6) ∧
      IsMInteriorIdeal 1 ({0, UpperTriPath6.b} : Set UpperTriPath6) ∧
      IsMBiInteriorIdeal 1 ({0, UpperTriPath6.b} : Set UpperTriPath6) ∧
      ¬ IsMBiIdeal 1 ({0, UpperTriPath6.b} : Set UpperTriPath6) ∧
      ¬ IsMRegular UpperTriPath6 1 ∧
      ¬ IsMSimple UpperTriPath6 1 := by
  let B : Set UpperTriPath6 := {0, UpperTriPath6.b}
  have h0B : (0 : UpperTriPath6) ∈ B := Set.mem_insert 0 _
  have hbB : UpperTriPath6.b ∈ B := Set.mem_insert_of_mem 0 rfl
  have hne : B.Nonempty := ⟨0, h0B⟩
  have hlow : (lowerClosure B : Set UpperTriPath6) = B :=
    isLowerSet_iff_coe_lowerClosure_eq.mp (UpperTriPath6.isLowerSet_of_zero_mem h0B)
  have hbb : UpperTriPath6.b * UpperTriPath6.b = 0 := by
    rw [UpperTriPath6.b_def, UpperTriPath6.ofIdx_mul_ofIdx]; rfl
  have hsub : IsSubsemigroupSet B := by
    rw [isSubsemigroupSet_iff]
    refine ⟨hne, fun w hw ↦ ?_⟩
    rcases Set.mem_mul.mp hw with ⟨x, hx, y, hy, rfl⟩
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · rw [UpperTriPath6.zero_mul_eq]; exact h0B
    · rw [Set.mem_singleton_iff.mp hx']
      rcases Set.mem_insert_iff.mp hy with rfl | hy'
      · rw [UpperTriPath6.mul_zero_eq]; exact h0B
      · rw [Set.mem_singleton_iff.mp hy', hbb]; exact h0B
  have hsbs : Semigroup.setMulPow (Set.univ : Set UpperTriPath6) 1 * B *
      Semigroup.setMulPow (Set.univ : Set UpperTriPath6) 1 ⊆ B := by
    rw [Semigroup.setMulPow_one]; intro w hw
    rcases Set.mem_mul.mp hw with ⟨u, hu, z, _, rfl⟩
    rcases Set.mem_mul.mp hu with ⟨x, _, y, hy, rfl⟩
    rcases Set.mem_insert_iff.mp hy with rfl | hy'
    · rw [UpperTriPath6.mul_zero_eq, UpperTriPath6.zero_mul_eq]; exact h0B
    · rw [Set.mem_singleton_iff.mp hy', UpperTriPath6.mul_b_mul_eq_zero]; exact h0B
  have hint : IsMInteriorIdeal 1 B := isMInteriorIdeal_iff.mpr ⟨hsub, hsbs, hlow⟩
  have hbiInt : IsMBiInteriorIdeal 1 B := isMBiInteriorIdeal_iff.mpr
    ⟨hne, Set.inter_subset_right.trans ((coe_lowerClosure_mono hsbs).trans hlow.subset), hlow⟩
  refine ⟨?_, ?_, hsub, hint, hbiInt, ?_, ?_, ?_⟩
  · rw [UpperTriPath6.b_def, UpperTriPath6.s_def, UpperTriPath6.ofIdx_mul_ofIdx,
      UpperTriPath6.ofIdx_mul_ofIdx]
    exact fun h ↦ absurd (UpperTriPath6.ofIdx_inj.mp h) (by decide)
  · rw [lt_iff_le_not_ge, UpperTriPath6.le_iff, UpperTriPath6.le_iff]
    exact ⟨Or.inl rfl, fun h ↦ h.elim
      (fun hb0 ↦ absurd (UpperTriPath6.ofIdx_inj.mp hb0) (by decide))
      fun hb0 ↦ absurd (UpperTriPath6.ofIdx_inj.mp hb0) (by decide)⟩
  · intro hbi
    have hm : UpperTriPath6.b * UpperTriPath6.s * UpperTriPath6.b ∈ B :=
      hbi.mul_subset (Set.mul_mem_mul (Set.mul_mem_mul hbB
        (by rw [Semigroup.setMulPow_one]; exact Set.mem_univ _)) hbB)
    have hbsb : UpperTriPath6.b * UpperTriPath6.s * UpperTriPath6.b = UpperTriPath6.bsb := by
      rw [UpperTriPath6.b_def, UpperTriPath6.s_def, UpperTriPath6.bsb_def,
        UpperTriPath6.ofIdx_mul_ofIdx, UpperTriPath6.ofIdx_mul_ofIdx]; rfl
    rw [hbsb] at hm
    rcases Set.mem_insert_iff.mp hm with h0 | hb'
    · exact absurd (UpperTriPath6.ofIdx_inj.mp h0) (by decide)
    · exact absurd (UpperTriPath6.ofIdx_inj.mp (Set.mem_singleton_iff.mp hb')) (by decide)
  · intro hreg
    obtain ⟨x, _, hle⟩ := isMRegularElem_iff.mp (isMRegular_iff.mp hreg UpperTriPath6.bsb)
    rw [UpperTriPath6.bsb_mul_eq_zero, UpperTriPath6.zero_mul_eq, UpperTriPath6.le_iff] at hle
    rcases hle with h0 | h0 <;> exact absurd (UpperTriPath6.ofIdx_inj.mp h0) (by decide)
  · intro hsimp
    have hZ : IsMLeftIdeal 1 ({0} : Set UpperTriPath6) := by
      rw [isMLeftIdeal_iff, isSubsemigroupSet_iff, ← isLowerSet_iff_coe_lowerClosure_eq]
      exact ⟨⟨⟨0, rfl⟩, by rintro _ ⟨_, rfl, _, rfl, rfl⟩; exact UpperTriPath6.zero_mul_eq 0⟩,
        by rintro _ ⟨x, _, _, rfl, rfl⟩; exact UpperTriPath6.mul_zero_eq x,
        UpperTriPath6.isLowerSet_of_zero_mem rfl⟩
    have hb0 : UpperTriPath6.b ∈ ({0} : Set UpperTriPath6) :=
      (isMSimple_iff.mp hsimp).1.eq_univ hZ ▸ Set.mem_univ _
    exact absurd (UpperTriPath6.ofIdx_inj.mp (Set.mem_singleton_iff.mp hb0)) (by decide)

/-- Existence of a non-commutative, non-discretely-ordered semigroup admitting a subsemigroup
subset $B$ that is a $1$-interior ideal and $1$-bi-interior ideal, yet not a $1$-bi-ideal (with the
ambient semigroup neither $1$-regular nor $1$-simple). -/
theorem exists_isMBiInteriorIdeal_not_isMBiIdeal :
    ∃ (S : Type) (_ : Semigroup S) (_ : PartialOrder S) (_ : MulLeftMono S)
      (_ : MulRightMono S) (_ : Nonempty S) (B : Set S),
      (∃ x y : S, x * y ≠ y * x) ∧ (∃ x y : S, x < y) ∧
        IsSubsemigroupSet B ∧ IsMInteriorIdeal 1 B ∧
        IsMBiInteriorIdeal 1 B ∧ ¬ IsMBiIdeal 1 B ∧
        ¬ IsMRegular S 1 ∧ ¬ IsMSimple S 1 := by
  have h := isMBiInteriorIdeal_not_isMBiIdeal_upperTriPath6
  exact ⟨UpperTriPath6, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    {0, UpperTriPath6.b}, ⟨UpperTriPath6.b, UpperTriPath6.s, h.1⟩, ⟨0, UpperTriPath6.b, h.2.1⟩,
    h.2.2⟩

/-! ### 3. Joint Intended-Domain Non-Vacuity Witness `RegularBand12` for All $m \in \mathbb{N}_+$ -/

/-- Wrapper around `Bool` equipped with logical-and multiplication `&&` and standard order
`false ≤ true`, forming a 2-element commutative ordered band. -/
@[ext]
structure AndBool where
  /-- Underlying Boolean value. -/
  val : Bool
  deriving DecidableEq

namespace AndBool

/-- Canonical bijection between `AndBool` and `Bool`. -/
@[expose] def equiv : AndBool ≃ Bool where
  toFun := val
  invFun := mk
  left_inv := fun ⟨_⟩ ↦ rfl
  right_inv _ := rfl

lemma equiv_def : equiv = ⟨val, mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩ := rfl
@[simp, grind =] theorem equiv_apply (x : AndBool) : equiv x = x.val := rfl
@[simp, grind =] theorem equiv_symm_apply (b : Bool) : equiv.symm b = ⟨b⟩ := rfl

/-- Finite enumeration of `AndBool` via `Bool`. -/
instance instFintype : Fintype AndBool := Fintype.ofEquiv Bool equiv.symm

/-- Semigroup structure on `AndBool` via Boolean conjunction `&&`. -/
instance instSemigroup : Semigroup AndBool where
  mul x y := ⟨x.val && y.val⟩
  mul_assoc x y z := AndBool.ext (Bool.and_assoc x.val y.val z.val)

@[simp, grind =] theorem mul_val (x y : AndBool) : (x * y).val = (x.val && y.val) := rfl

/-- Partial order `false ≤ true` on `AndBool` inherited from `Bool`. -/
instance instPartialOrder : PartialOrder AndBool where
  le x y := x.val ≤ y.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ hxy hyx := AndBool.ext (le_antisymm hxy hyx)

@[simp, grind =] theorem le_iff (x y : AndBool) : x ≤ y ↔ x.val ≤ y.val := Iff.rfl

/-- Left multiplication by `&&` on `AndBool` is monotone. -/
instance instMulLeftMono : MulLeftMono AndBool :=
  ⟨fun ⟨a⟩ ⟨b₁⟩ ⟨b₂⟩ h ↦ by revert a b₁ b₂ h; decide⟩

/-- Right multiplication by `&&` on `AndBool` is monotone. -/
instance instMulRightMono : MulRightMono AndBool :=
  ⟨fun ⟨a⟩ ⟨b₁⟩ ⟨b₂⟩ h ↦ by revert a b₁ b₂ h; decide⟩

/-- `AndBool` is inhabited by `⟨false⟩`. -/
instance instNonempty : Nonempty AndBool := ⟨⟨false⟩⟩

/-- `AndBool` is nontrivial (`⟨false⟩ ≠ ⟨true⟩`). -/
instance instNontrivial : Nontrivial AndBool := ⟨⟨⟨false⟩, ⟨true⟩, by decide⟩⟩

end AndBool

/-- The 12-element ordered band isomorphic to
`LeftZeroOrd3 × Semigroup.RightZeroSemigroup (Fin 2) × AndBool`, ordered coordinatewise with
`0 ≤ 1` on `Fin 2`. -/
@[ext]
structure RegularBand12 where
  /-- Left-zero 3-element ordered factor. -/
  fst : LeftZeroOrd3
  /-- Right-zero 2-element factor. -/
  snd : Semigroup.RightZeroSemigroup (Fin 2)
  /-- Commutative 2-element Boolean-conjunction factor. -/
  trd : AndBool
  deriving DecidableEq

namespace RegularBand12

/-- Coordinatewise semigroup structure on `RegularBand12`. -/
instance instSemigroup : Semigroup RegularBand12 where
  mul p q := ⟨p.fst * q.fst, p.snd * q.snd, p.trd * q.trd⟩
  mul_assoc p q r := RegularBand12.ext (mul_assoc p.fst q.fst r.fst)
    (mul_assoc p.snd q.snd r.snd) (mul_assoc p.trd q.trd r.trd)

@[simp, grind =] theorem mul_fst (p q : RegularBand12) : (p * q).fst = p.fst := rfl
@[simp, grind =] theorem mul_snd (p q : RegularBand12) : (p * q).snd = q.snd := rfl
@[simp, grind =] theorem mul_trd (p q : RegularBand12) : (p * q).trd = p.trd * q.trd := rfl

/-- Multiplicative isomorphism between `RegularBand12` and
`LeftZeroOrd3 × Semigroup.RightZeroSemigroup (Fin 2) × AndBool`. -/
@[expose] def mulEquivProd :
    RegularBand12 ≃* LeftZeroOrd3 × Semigroup.RightZeroSemigroup (Fin 2) × AndBool where
  toFun p := (p.fst, p.snd, p.trd)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _⟩ ↦ rfl
  map_mul' _ _ := rfl

lemma mulEquivProd_def :
    mulEquivProd =
      ⟨⟨fun p ↦ (p.fst, p.snd, p.trd), fun p ↦ ⟨p.1, p.2.1, p.2.2⟩,
        fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩, fun _ _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem mulEquivProd_apply (p : RegularBand12) :
    mulEquivProd p = (p.fst, p.snd, p.trd) := rfl

@[simp, grind =] theorem mulEquivProd_symm_apply
    (p : LeftZeroOrd3 × Semigroup.RightZeroSemigroup (Fin 2) × AndBool) :
    mulEquivProd.symm p = ⟨p.1, p.2.1, p.2.2⟩ := rfl

/-- Bijection between `RegularBand12` and `Fin 3 × Fin 2 × Bool`. -/
@[expose] def equivFinProd : RegularBand12 ≃ Fin 3 × Fin 2 × Bool where
  toFun p := (p.fst.val, p.snd.val, p.trd.val)
  invFun p := ⟨⟨p.1⟩, ⟨p.2.1⟩, ⟨p.2.2⟩⟩
  left_inv := fun ⟨⟨_⟩, ⟨_⟩, ⟨_⟩⟩ ↦ rfl
  right_inv := fun ⟨_, _, _⟩ ↦ rfl

lemma equivFinProd_def :
    equivFinProd =
      ⟨fun p ↦ (p.fst.val, p.snd.val, p.trd.val), fun p ↦ ⟨⟨p.1⟩, ⟨p.2.1⟩, ⟨p.2.2⟩⟩,
        fun ⟨⟨_⟩, ⟨_⟩, ⟨_⟩⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩ := rfl

@[simp, grind =] theorem equivFinProd_apply (p : RegularBand12) :
    equivFinProd p = (p.fst.val, p.snd.val, p.trd.val) := rfl

@[simp, grind =] theorem equivFinProd_symm_apply (p : Fin 3 × Fin 2 × Bool) :
    equivFinProd.symm p = ⟨⟨p.1⟩, ⟨p.2.1⟩, ⟨p.2.2⟩⟩ := rfl

/-- Finite enumeration of `RegularBand12` (`|RegularBand12| = 12`). -/
instance instFintype : Fintype RegularBand12 :=
  Fintype.ofEquiv (Fin 3 × Fin 2 × Bool) equivFinProd.symm

/-- Coordinatewise partial order on `RegularBand12`. -/
instance instPartialOrder : PartialOrder RegularBand12 where
  le p q := p.fst ≤ q.fst ∧ p.snd.val ≤ q.snd.val ∧ p.trd ≤ q.trd
  le_refl _ := ⟨le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ h1 h2 := ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩
  le_antisymm _ _ h1 h2 :=
    RegularBand12.ext (le_antisymm h1.1 h2.1)
      (Semigroup.RightZeroSemigroup.ext (le_antisymm h1.2.1 h2.2.1))
      (le_antisymm h1.2.2 h2.2.2)

@[simp, grind =]
theorem le_iff (p q : RegularBand12) :
    p ≤ q ↔ p.fst ≤ q.fst ∧ p.snd.val ≤ q.snd.val ∧ p.trd ≤ q.trd := Iff.rfl

/-- Left multiplication in `RegularBand12` is coordinatewise monotone. -/
instance instMulLeftMono : MulLeftMono RegularBand12 :=
  ⟨fun p _ _ h ↦ ⟨le_rfl, h.2.1, mul_le_mul_right h.2.2 p.trd⟩⟩

/-- Right multiplication in `RegularBand12` is coordinatewise monotone. -/
instance instMulRightMono : MulRightMono RegularBand12 :=
  ⟨fun q _ _ h ↦ ⟨h.1, le_rfl, mul_le_mul_left h.2.2 q.trd⟩⟩

/-- `RegularBand12` is inhabited. -/
instance instNonempty : Nonempty RegularBand12 :=
  ⟨⟨⟨0⟩, ⟨0⟩, ⟨false⟩⟩⟩

/-- `RegularBand12` is nontrivial. -/
instance instNontrivial : Nontrivial RegularBand12 :=
  ⟨⟨⟨⟨0⟩, ⟨0⟩, ⟨false⟩⟩, ⟨⟨1⟩, ⟨0⟩, ⟨false⟩⟩, by decide⟩⟩

/-- `RegularBand12` has cardinality `12`. -/
theorem card_eq : Fintype.card RegularBand12 = 12 := by
  rw [Fintype.card_congr equivFinProd]
  decide

private lemma mul_self_eq (p : RegularBand12) : p * p = p :=
  RegularBand12.ext rfl rfl (AndBool.ext (Bool.and_self p.trd.val))

end RegularBand12

/-- Concrete intended-domain properties on `RegularBand12` for every $m \in \mathbb{N}_+$:
`RegularBand12` is a 12-element non-commutative, non-discretely-ordered $m$-regular semigroup
without two-sided identity that simultaneously admits proper nonempty $m$-right ideal $R$,
$m$-left ideal $L$, two-sided $m$-ideal $I$, and $m$-bi-interior ideal $B = R \cap L$ (neither an
$m$-left ideal nor an $m$-right ideal) with $(B \cap I \cap L)$ nonempty. -/
theorem intendedDomain_isMRegular_regularBand12 (m : ℕ+) :
    Fintype.card RegularBand12 = 12 ∧
      (∃ x y : RegularBand12, x * y ≠ y * x) ∧
      (¬ ∃ e : RegularBand12, ∀ x : RegularBand12, e * x = x ∧ x * e = x) ∧
      (∃ x y : RegularBand12, x < y) ∧
      IsMRegular RegularBand12 m ∧
      ∃ R L I B : Set RegularBand12,
        B = R ∩ L ∧
          IsMRightIdeal m R ∧ R ≠ ∅ ∧ R ≠ Set.univ ∧
          IsMLeftIdeal m L ∧ L ≠ ∅ ∧ L ≠ Set.univ ∧
          IsMIdeal m I ∧ I ≠ ∅ ∧ I ≠ Set.univ ∧
          IsMBiInteriorIdeal m B ∧ B ≠ ∅ ∧ B ≠ Set.univ ∧
          ¬ IsMLeftIdeal m B ∧ ¬ IsMRightIdeal m B ∧
          (B ∩ I ∩ L).Nonempty := by
  let p0 : RegularBand12 := ⟨⟨0⟩, ⟨0⟩, ⟨false⟩⟩
  let p1 : RegularBand12 := ⟨⟨1⟩, ⟨0⟩, ⟨false⟩⟩
  let p2 : RegularBand12 := ⟨⟨2⟩, ⟨0⟩, ⟨false⟩⟩
  let q1 : RegularBand12 := ⟨⟨0⟩, ⟨1⟩, ⟨false⟩⟩
  let t1 : RegularBand12 := ⟨⟨0⟩, ⟨0⟩, ⟨true⟩⟩
  let R : Set RegularBand12 := {p | p.fst.val = 0 ∨ p.fst.val = 1}
  let L : Set RegularBand12 := {p | p.snd.val = 0}
  let I : Set RegularBand12 := {p | p.trd.val = false}
  let B : Set RegularBand12 := R ∩ L
  have hR_low : IsLowerSet R := fun a b hba ha ↦
    LeftZeroOrd3.isLowerSet_zero_or_one hba.1 ha
  have hL_low : IsLowerSet L := fun a b hba ha ↦ by
    have hle : b.snd.val ≤ a.snd.val := hba.2.1
    rw [show a.snd.val = 0 from ha] at hle
    exact le_antisymm hle (Fin.zero_le _)
  have hI_low : IsLowerSet I := fun a b hba ha ↦ by
    have hle : b.trd.val ≤ a.trd.val := hba.2.2
    rw [show a.trd.val = false from ha] at hle
    exact Bool.eq_false_of_ne_true fun ht ↦ by rw [ht] at hle; exact absurd hle (by decide)
  have hR : IsMRightIdeal m R := by
    rw [isMRightIdeal_iff, isSubsemigroupSet_iff, ← isLowerSet_iff_coe_lowerClosure_eq]
    exact ⟨⟨⟨p0, Or.inl rfl⟩, by rintro _ ⟨a, ha, _, _, rfl⟩; exact ha⟩,
      by rintro _ ⟨a, ha, _, _, rfl⟩; exact ha, hR_low⟩
  have hL : IsMLeftIdeal m L := by
    rw [isMLeftIdeal_iff, isSubsemigroupSet_iff, ← isLowerSet_iff_coe_lowerClosure_eq]
    exact ⟨⟨⟨p0, rfl⟩, by rintro _ ⟨_, _, b, hb, rfl⟩; exact hb⟩,
      by rintro _ ⟨_, _, b, hb, rfl⟩; exact hb, hL_low⟩
  have hI : IsMIdeal m I := by
    rw [isMIdeal_iff, isMLeftIdeal_iff, isMRightIdeal_iff, isSubsemigroupSet_iff,
      ← isLowerSet_iff_coe_lowerClosure_eq]
    refine ⟨⟨⟨⟨p0, rfl⟩, ?_⟩, ?_, hI_low⟩, ⟨⟨p0, rfl⟩, ?_⟩, ?_, hI_low⟩
    · rintro _ ⟨a, _, b, hb, rfl⟩; change (a.trd.val && b.trd.val) = false; rw [hb, Bool.and_false]
    · rintro _ ⟨a, _, b, hb, rfl⟩; change (a.trd.val && b.trd.val) = false; rw [hb, Bool.and_false]
    · rintro _ ⟨a, ha, b, _, rfl⟩; change (a.trd.val && b.trd.val) = false; rw [ha, Bool.false_and]
    · rintro _ ⟨a, ha, b, _, rfl⟩; change (a.trd.val && b.trd.val) = false; rw [ha, Bool.false_and]
  have hB_low : (lowerClosure B : Set RegularBand12) = B :=
    isLowerSet_iff_coe_lowerClosure_eq.mp (hR_low.inter hL_low)
  have hB : IsMBiInteriorIdeal m B := by
    rw [isMBiInteriorIdeal_iff]
    have hsub : B * Semigroup.setMulPow (Set.univ : Set RegularBand12) m * B ⊆ B := by
      rintro _ ⟨_, ⟨u, hu, _, _, rfl⟩, v, hv, rfl⟩; exact ⟨hu.1, hv.2⟩
    exact ⟨⟨p0, Or.inl rfl, rfl⟩,
      Set.inter_subset_left.trans ((coe_lowerClosure_mono hsub).trans hB_low.subset), hB_low⟩
  refine ⟨RegularBand12.card_eq, ⟨p0, p1, by decide⟩, ?_, ?_,
    isMRegular_of_forall_mul_self RegularBand12.mul_self_eq m, R, L, I, B, rfl,
    hR, Set.nonempty_iff_ne_empty.mp ⟨p0, Or.inl rfl⟩, ?_,
    hL, Set.nonempty_iff_ne_empty.mp ⟨p0, rfl⟩, ?_,
    hI, Set.nonempty_iff_ne_empty.mp ⟨p0, rfl⟩, ?_,
    hB, Set.nonempty_iff_ne_empty.mp ⟨p0, Or.inl rfl, rfl⟩, ?_,
    ?_, ?_, ⟨p0, ⟨⟨Or.inl rfl, rfl⟩, rfl⟩, rfl⟩⟩
  · rintro ⟨e, he⟩
    have h01 := (congrArg RegularBand12.fst (he p0).1).symm.trans
      (congrArg RegularBand12.fst (he p1).1)
    exact absurd h01 (by decide)
  · refine ⟨p0, p1, lt_iff_le_not_ge.mpr ⟨⟨Or.inr ⟨rfl, rfl⟩, le_rfl, le_rfl⟩, ?_⟩⟩
    rw [RegularBand12.le_iff, LeftZeroOrd3.le_iff]
    rintro ⟨h10 | ⟨h10, _⟩, _⟩ <;> exact absurd h10 (by decide)
  · intro huniv; rcases (huniv ▸ Set.mem_univ p2 : p2 ∈ R) with h | h <;> exact absurd h (by decide)
  · intro huniv; exact absurd (huniv ▸ Set.mem_univ q1 : q1 ∈ L) (by decide)
  · intro huniv; exact absurd (huniv ▸ Set.mem_univ t1 : t1 ∈ I) (by decide)
  · intro huniv
    rcases (huniv ▸ Set.mem_univ p2 : p2 ∈ B).1 with h | h <;> exact absurd h (by decide)
  · intro hBL
    have hp2_pow := mem_setMulPow_univ_of_idempotent (RegularBand12.mul_self_eq p2) m
    have hp0B : p0 ∈ B := ⟨Or.inl rfl, rfl⟩
    rcases (hBL.mul_subset (Set.mul_mem_mul hp2_pow hp0B)).1 with h | h <;>
      exact absurd h (by decide)
  · intro hBR
    have hq1_pow := mem_setMulPow_univ_of_idempotent (RegularBand12.mul_self_eq q1) m
    have hp0B : p0 ∈ B := ⟨Or.inl rfl, rfl⟩
    exact absurd (hBR.mul_subset (Set.mul_mem_mul hp0B hq1_pow)).2 (by decide)

/-- Existential intended-domain non-vacuity witness for $m$-regular ordered semigroup theorems
across every $m \in \mathbb{N}_+$. -/
theorem exists_intendedDomain_isMRegular_witness (m : ℕ+) :
    ∃ (S : Type) (_ : Semigroup S) (_ : PartialOrder S) (_ : MulLeftMono S)
      (_ : MulRightMono S) (_ : Fintype S) (R L I B : Set S),
      Fintype.card S = 12 ∧ (∃ x y : S, x * y ≠ y * x) ∧
        (¬ ∃ e : S, ∀ x : S, e * x = x ∧ x * e = x) ∧ (∃ x y : S, x < y) ∧
        IsMRegular S m ∧ B = R ∩ L ∧
        IsMRightIdeal m R ∧ R ≠ ∅ ∧ R ≠ Set.univ ∧
        IsMLeftIdeal m L ∧ L ≠ ∅ ∧ L ≠ Set.univ ∧
        IsMIdeal m I ∧ I ≠ ∅ ∧ I ≠ Set.univ ∧
        IsMBiInteriorIdeal m B ∧ B ≠ ∅ ∧ B ≠ Set.univ ∧
        ¬ IsMLeftIdeal m B ∧ ¬ IsMRightIdeal m B ∧ (B ∩ I ∩ L).Nonempty := by
  obtain ⟨hcard, hnc, hne_id, hlt, hreg, R, L, I, B, hrest⟩ :=
    intendedDomain_isMRegular_regularBand12 m
  exact ⟨RegularBand12, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    R, L, I, B, hcard, hnc, hne_id, hlt, hreg, hrest⟩

/-! ### 4. Joint Intended-Domain Witness `SimpleNonAbelianOrd` for All $m \in \mathbb{N}_+$ -/

/-- The infinite non-abelian ordered group on `Equiv.Perm (Fin 3) × Multiplicative ℤ` equipped with
direct-product group multiplication and fiberwise partial order
`p ≤ q ↔ p.fst = q.fst ∧ Multiplicative.toAdd p.snd ≤ Multiplicative.toAdd q.snd`. -/
@[ext]
structure SimpleNonAbelianOrd where
  /-- Permutation coordinate in $S_3 = \mathrm{Perm}(\mathrm{Fin}\;3)$. -/
  fst : Equiv.Perm (Fin 3)
  /-- Multiplicatively written integer translation coordinate. -/
  snd : Multiplicative ℤ
  deriving DecidableEq

namespace SimpleNonAbelianOrd

/-- Direct-product group structure on `SimpleNonAbelianOrd` (yielding `Semigroup` as well). -/
instance instGroup : Group SimpleNonAbelianOrd where
  mul p q := ⟨p.fst * q.fst, p.snd * q.snd⟩
  one := ⟨1, 1⟩
  inv p := ⟨p.fst⁻¹, p.snd⁻¹⟩
  mul_assoc p q r := SimpleNonAbelianOrd.ext (mul_assoc p.fst q.fst r.fst)
    (mul_assoc p.snd q.snd r.snd)
  one_mul p := SimpleNonAbelianOrd.ext (one_mul p.fst) (one_mul p.snd)
  mul_one p := SimpleNonAbelianOrd.ext (mul_one p.fst) (mul_one p.snd)
  inv_mul_cancel p := SimpleNonAbelianOrd.ext (inv_mul_cancel p.fst) (inv_mul_cancel p.snd)

@[simp, grind =] theorem mul_fst (p q : SimpleNonAbelianOrd) : (p * q).fst = p.fst * q.fst := rfl
@[simp, grind =] theorem mul_snd (p q : SimpleNonAbelianOrd) : (p * q).snd = p.snd * q.snd := rfl
@[simp, grind =] theorem one_fst : (1 : SimpleNonAbelianOrd).fst = 1 := rfl
@[simp, grind =] theorem one_snd : (1 : SimpleNonAbelianOrd).snd = 1 := rfl
@[simp, grind =] theorem inv_fst (p : SimpleNonAbelianOrd) : p⁻¹.fst = p.fst⁻¹ := rfl
@[simp, grind =] theorem inv_snd (p : SimpleNonAbelianOrd) : p⁻¹.snd = p.snd⁻¹ := rfl

/-- Multiplicative isomorphism between `SimpleNonAbelianOrd` and
`Equiv.Perm (Fin 3) × Multiplicative ℤ`. -/
@[expose] def mulEquivProd : SimpleNonAbelianOrd ≃* Equiv.Perm (Fin 3) × Multiplicative ℤ where
  toFun p := (p.fst, p.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl
  map_mul' _ _ := rfl

lemma mulEquivProd_def :
    mulEquivProd =
      ⟨⟨fun p ↦ (p.fst, p.snd), fun p ↦ ⟨p.1, p.2⟩,
        fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩, fun _ _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem mulEquivProd_apply (p : SimpleNonAbelianOrd) :
    mulEquivProd p = (p.fst, p.snd) := rfl

@[simp, grind =] theorem mulEquivProd_symm_apply (p : Equiv.Perm (Fin 3) × Multiplicative ℤ) :
    mulEquivProd.symm p = ⟨p.1, p.2⟩ := rfl

/-- Fiberwise partial order on `SimpleNonAbelianOrd`: `p ≤ q` iff `p.fst = q.fst` and
`Multiplicative.toAdd p.snd ≤ Multiplicative.toAdd q.snd`. -/
instance instPartialOrder : PartialOrder SimpleNonAbelianOrd where
  le p q := p.fst = q.fst ∧ Multiplicative.toAdd p.snd ≤ Multiplicative.toAdd q.snd
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h1 h2 := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  le_antisymm _ _ h1 h2 :=
    SimpleNonAbelianOrd.ext h1.1 (Multiplicative.toAdd.injective (le_antisymm h1.2 h2.2))

@[simp, grind =]
theorem le_iff (p q : SimpleNonAbelianOrd) :
    p ≤ q ↔ p.fst = q.fst ∧ Multiplicative.toAdd p.snd ≤ Multiplicative.toAdd q.snd := Iff.rfl

/-- Left multiplication in `SimpleNonAbelianOrd` is monotone. -/
instance instMulLeftMono : MulLeftMono SimpleNonAbelianOrd :=
  ⟨fun a b₁ b₂ h ↦ ⟨congrArg (a.fst * ·) h.1, by
    change Multiplicative.toAdd a.snd + Multiplicative.toAdd b₁.snd ≤
      Multiplicative.toAdd a.snd + Multiplicative.toAdd b₂.snd
    exact Int.add_le_add_left h.2 _⟩⟩

/-- Right multiplication in `SimpleNonAbelianOrd` is monotone. -/
instance instMulRightMono : MulRightMono SimpleNonAbelianOrd :=
  ⟨fun a b₁ b₂ h ↦ ⟨congrArg (· * a.fst) h.1, by
    change Multiplicative.toAdd b₁.snd + Multiplicative.toAdd a.snd ≤
      Multiplicative.toAdd b₂.snd + Multiplicative.toAdd a.snd
    exact Int.add_le_add_right h.2 _⟩⟩

/-- `SimpleNonAbelianOrd` is infinite via the integer translation fiber over `1`. -/
instance instInfinite : Infinite SimpleNonAbelianOrd :=
  Infinite.of_injective (fun n : ℤ ↦ (⟨1, Multiplicative.ofAdd n⟩ : SimpleNonAbelianOrd))
    fun _ _ h ↦ Multiplicative.ofAdd.injective (congrArg snd h)

end SimpleNonAbelianOrd

/-- Concrete intended-domain properties on `SimpleNonAbelianOrd` for every $m \in \mathbb{N}_+$:
`SimpleNonAbelianOrd` is infinite, non-commutative, non-discretely ordered, $m$-simple,
$m$-bi-interior-simple, and $m$-regular. -/
theorem intendedDomain_isMSimple_simpleNonAbelianOrd (m : ℕ+) :
    (∃ x y : SimpleNonAbelianOrd, x * y ≠ y * x) ∧ (∃ x y : SimpleNonAbelianOrd, x < y) ∧
      IsMSimple SimpleNonAbelianOrd m ∧ IsMBiInteriorSimple SimpleNonAbelianOrd m ∧
      IsMRegular SimpleNonAbelianOrd m := by
  have hpow : Semigroup.setMulPow (Set.univ : Set SimpleNonAbelianOrd) m = Set.univ :=
    setMulPow_univ_eq_univ_of_group m
  have mem_pow (g : SimpleNonAbelianOrd) :
      g ∈ Semigroup.setMulPow (Set.univ : Set SimpleNonAbelianOrd) m := by simp [hpow]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨Equiv.swap 0 1, 1⟩, ⟨Equiv.swap 1 2, 1⟩, fun h ↦ ?_⟩
    have hperm := Equiv.Perm.ext_iff.mp (congrArg SimpleNonAbelianOrd.fst h) 0
    simp only [SimpleNonAbelianOrd.mul_fst, Equiv.Perm.mul_apply] at hperm
    exact absurd hperm (by decide)
  · refine ⟨⟨1, Multiplicative.ofAdd 0⟩, ⟨1, Multiplicative.ofAdd 1⟩, lt_iff_le_not_ge.mpr ?_⟩
    rw [SimpleNonAbelianOrd.le_iff, SimpleNonAbelianOrd.le_iff]; simp
  · rw [isMSimple_iff, isMLeftSimple_iff, isMRightSimple_iff]
    refine ⟨fun L hL ↦ ?_, fun R hR ↦ ?_⟩
    · obtain ⟨a, ha⟩ := hL.nonempty
      ext y; simp only [Set.mem_univ, iff_true]
      simpa [inv_mul_cancel_right] using hL.mul_subset (Set.mul_mem_mul (mem_pow (y * a⁻¹)) ha)
    · obtain ⟨a, ha⟩ := hR.nonempty
      ext y; simp only [Set.mem_univ, iff_true]
      simpa [mul_inv_cancel_left] using hR.mul_subset (Set.mul_mem_mul ha (mem_pow (a⁻¹ * y)))
  · rw [isMBiInteriorSimple_iff]
    intro B hB; obtain ⟨a, ha⟩ := hB.nonempty
    ext y; simp only [Set.mem_univ, iff_true]
    have h1 : y ∈ (lowerClosure (B *
        Semigroup.setMulPow (Set.univ : Set SimpleNonAbelianOrd) m * B) :
        Set SimpleNonAbelianOrd) := by
      apply subset_coe_lowerClosure
      have hy : a * (a⁻¹ * y * a⁻¹) * a = y := by
        rw [← mul_assoc a, mul_inv_cancel_left, inv_mul_cancel_right]
      exact hy ▸ Set.mul_mem_mul (Set.mul_mem_mul ha (mem_pow (a⁻¹ * y * a⁻¹))) ha
    have h2 : y ∈ (lowerClosure (Semigroup.setMulPow (Set.univ : Set SimpleNonAbelianOrd) m * B *
        Semigroup.setMulPow (Set.univ : Set SimpleNonAbelianOrd) m) :
        Set SimpleNonAbelianOrd) := by
      apply subset_coe_lowerClosure
      have hy : y * a⁻¹ * a * 1 = y := by rw [inv_mul_cancel_right, mul_one]
      exact hy ▸ Set.mul_mem_mul (Set.mul_mem_mul (mem_pow (y * a⁻¹)) ha) (mem_pow 1)
    exact hB.inter_subset ⟨h1, h2⟩
  · rw [isMRegular_iff]
    intro a; rw [isMRegularElem_iff]
    exact ⟨a⁻¹, mem_pow a⁻¹, by rw [mul_inv_cancel, one_mul]⟩

/-- Existential intended-domain non-vacuity witness for $m$-simple and $m$-bi-interior-simple
ordered semigroup theorems across every $m \in \mathbb{N}_+$. -/
theorem exists_intendedDomain_isMSimple_witness (m : ℕ+) :
    ∃ (S : Type) (_ : Semigroup S) (_ : PartialOrder S) (_ : MulLeftMono S)
      (_ : MulRightMono S) (_ : Infinite S),
      (∃ x y : S, x * y ≠ y * x) ∧ (∃ x y : S, x < y) ∧
        IsMSimple S m ∧ IsMBiInteriorSimple S m ∧ IsMRegular S m := by
  have h := intendedDomain_isMSimple_simpleNonAbelianOrd m
  exact ⟨SimpleNonAbelianOrd, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, h⟩

end Papers.arxiv_2208_05276
