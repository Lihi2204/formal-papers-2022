module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.CategoryTheory.Category.Pointed
public import Mathlib.Data.PNat.Basic
public import Mathlib.GroupTheory.GroupAction.Defs

import Mathlib.Data.Nat.Factorization.Basic

/-!
# Monoid Factorizations and Descent 1-Cocycles

This module formalizes Section 2 (through the subgroup factorization classification) of
Zsolt Adam Balogh and Tamar Mesablishvili, *Some Results on Factorization of Monoids*
(`arXiv:2203.02422v1`). It introduces monoid factorizations $(A, B)$ of a monoid $M$, their
projection maps $l$ and $r$, left and right descent 1-cocycles, the unit-group action and descent
cohomology set $\mathscr{D}_l(M, A)$, two characterizations of monoid factorizations, the
bijection $\mathcal{D}_l(M, L) \simeq \mathrm{FAC}(L/M)$ for a subgroup $L \le U(M)$, and the
worked examples on $\mathbb{N}$, $\mathbb{N}_0$, and $\mathbb{Z}$.

## Main declarations

- `Papers.arxiv_2203_02422.IsFactorization`, `Papers.arxiv_2203_02422.IsProperFactorization`,
  `Papers.arxiv_2203_02422.IsFactorizable`, `Papers.arxiv_2203_02422.facSet`,
  `Papers.arxiv_2203_02422.facOver`, `Papers.arxiv_2203_02422.facSetEquivSigma`,
  `Papers.arxiv_2203_02422.facOverPointed`: factorization predicates and sets.
- `Papers.arxiv_2203_02422.leftFactor`, `Papers.arxiv_2203_02422.rightFactor`,
  `Papers.arxiv_2203_02422.mapKer`: factorization projections $l_A^B$, $r_A^B$, and kernels.
- `Papers.arxiv_2203_02422.LeftDescentCocycle`, `Papers.arxiv_2203_02422.RightDescentCocycle`,
  `Papers.arxiv_2203_02422.leftDescentCocycle`, `Papers.arxiv_2203_02422.rightDescentCocycle`,
  `Papers.arxiv_2203_02422.instMulActionUnitsLeftDescentCocycle`,
  `Papers.arxiv_2203_02422.leftDescentCohomologySetoid`,
  `Papers.arxiv_2203_02422.LeftDescentCohomology`: descent 1-cocycles, the $U(A)$-action, and
  descent cohomology $\mathscr{D}_l(M, A)$.
- `Papers.arxiv_2203_02422.isFactorization_iff_exists_left_right`,
  `Papers.arxiv_2203_02422.kernelPair`,
  `Papers.arxiv_2203_02422.isFactorization_iff_kernelPair`: characterizations of factorizations.
- `Papers.arxiv_2203_02422.LeftDescentCocycle.kerSubmonoid`,
  `Papers.arxiv_2203_02422.LeftDescentCocycle.kerSubgroup`,
  `Papers.arxiv_2203_02422.isFactorization_ofUnits_of_leftDescentCocycle`,
  `Papers.arxiv_2203_02422.LeftDescentCocycle.dagger`,
  `Papers.arxiv_2203_02422.leftDescentCocycleEquivFacOver`: cocycle kernels and subgroup
  factorizations.
- `Papers.arxiv_2203_02422.isFactorization_oddPNat_powTwoPNat`,
  `Papers.arxiv_2203_02422.facOver_nonnegIntSubmonoid_eq_empty`,
  `Papers.arxiv_2203_02422.facOver_evenNatSubmonoid_eq_empty`,
  `Papers.arxiv_2203_02422.not_isFactorization_nonposInt_nonnegInt`: worked examples.

## Source correspondence

- Section 2 (`2.1`–`2.17`):
  - Definitions & sets (2.1): `IsFactorization`, `IsProperFactorization`, `IsFactorizable`,
    `facSet`, `facOver`, `facSetEquivSigma`, `facOverPointed`.
  - Example 2.2: `oddPNatSubmonoid`, `powTwoPNatSubmonoid`,
    `isFactorization_oddPNat_powTwoPNat`, `isProperFactorization_oddPNat_powTwoPNat`.
  - Proposition 2.3: `IsFactorization.mem_left_of_mul_mem`,
    `IsFactorization.mem_right_of_mul_mem`.
  - Example 2.4: `nonnegIntSubmonoid`, `facOver_nonnegIntSubmonoid_eq_empty`.
  - Proposition 2.5 & Equation (2.1): `mapKer`, `mapKer_leftFactor`, `mapKer_rightFactor`.
  - Propositions 2.6 & 2.7: `leftFactor_self`, `leftFactor_mul_left`, `leftFactor_mul_right`,
    `rightFactor_self`, `rightFactor_mul_right`, `rightFactor_mul_left`.
  - Example 2.8: `evenNatSubmonoid`, `evenNatSubmonoid_mem_of_mul_mem`,
    `facOver_evenNatSubmonoid_eq_empty`.
  - Propositions 2.9 & 2.10: `instSMulUnitsLeftDescentCocycle`,
    `leftDescentCocycle_smul_bijective`, `instMulActionUnitsLeftDescentCocycle`,
    `leftDescentCohomologySetoid`, `leftDescentCohomologySetoid_iff`, `LeftDescentCohomology`.
  - Example 2.11: `nonposIntSubmonoid`, `nonposIntSubmonoid_inf_nonnegIntSubmonoid`,
    `nonposIntSubmonoid_mul_nonnegIntSubmonoid`, `not_isFactorization_nonposInt_nonnegInt`.
  - Theorem 2.12: `isFactorization_iff_exists_left_right`.
  - Theorem 2.13: `kernelPair`, `isFactorization_iff_kernelPair`.
  - Proposition 2.14: `LeftDescentCocycle.kerSubmonoid`, `LeftDescentCocycle.kerSubgroup`.
  - Theorem 2.15: `isFactorization_ofUnits_of_leftDescentCocycle`,
    `nonempty_facOver_ofUnits_iff`.
  - Remark 2.16: `LeftDescentCocycle.dagger`, `LeftDescentCocycle.dagger_eq_rightFactor`.
  - Theorem 2.17: `leftDescentCocycleEquivFacOver`.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2203_02422

section Basic

variable {M : Type*} [Monoid M]

/-- A pair `(A, B)` of submonoids of `M` is a monoid factorization of `M` if the multiplication map
`A × B → M`, `(a, b) ↦ a * b`, is bijective. -/
def IsFactorization (A B : Submonoid M) : Prop :=
  Function.Bijective (fun p : A × B ↦ (p.1 : M) * (p.2 : M))

/-- Characterization of `IsFactorization` in terms of bijectivity of multiplication. -/
theorem isFactorization_iff {A B : Submonoid M} :
    IsFactorization A B ↔ Function.Bijective (fun p : A × B ↦ (p.1 : M) * (p.2 : M)) := Iff.rfl

/-- `(A, B)` is a monoid factorization of `M` iff every element of `M` is uniquely `a * b`. -/
theorem isFactorization_iff_existsUnique {A B : Submonoid M} :
    IsFactorization A B ↔ ∀ m : M, ∃! p : A × B, (p.1 : M) * (p.2 : M) = m :=
  Function.bijective_iff_existsUnique _

/-- If `(A, B)` is a factorization of `M`, then the pointwise product `A * B` equals `Set.univ`. -/
theorem IsFactorization.mul_eq_univ {A B : Submonoid M} (h : IsFactorization A B) :
    (A : Set M) * (B : Set M) = Set.univ := by
  ext m
  simp only [Set.mem_univ, iff_true, Set.mem_mul, SetLike.mem_coe]
  obtain ⟨⟨a, b⟩, hab⟩ := h.2 m
  exact ⟨a.1, a.2, b.1, b.2, hab⟩

/-- If `(A, B)` is a factorization of `M`, then `A ⊓ B = ⊥`. -/
theorem IsFactorization.inf_eq_bot {A B : Submonoid M} (h : IsFactorization A B) :
    A ⊓ B = ⊥ := by
  ext x
  simp only [Submonoid.mem_inf, Submonoid.mem_bot]
  refine ⟨fun ⟨hxA, hxB⟩ ↦ ?_, fun h1 ↦ h1 ▸ ⟨A.one_mem, B.one_mem⟩⟩
  have heq : ((⟨x, hxA⟩, (1 : B)) : A × B) = ((1 : A), ⟨x, hxB⟩) := h.1 (by simp)
  exact congrArg (fun p : A × B ↦ (p.1 : M)) heq

/-- In a monoid factorization `(A, B)`, `A = ⊤` if and only if `B = ⊥`. -/
theorem IsFactorization.eq_top_iff_eq_bot {A B : Submonoid M} (h : IsFactorization A B) :
    A = ⊤ ↔ B = ⊥ := by
  refine ⟨fun hA ↦ by rw [← h.inf_eq_bot, hA, top_inf_eq], fun hB ↦ ?_⟩
  ext m
  simp only [Submonoid.mem_top, iff_true]
  obtain ⟨⟨a, b⟩, hab⟩ := h.2 m
  change (a : M) * (b : M) = m at hab
  have hb : (b : M) = 1 := Submonoid.mem_bot.mp (hB ▸ b.2)
  rw [← hab, hb, mul_one]
  exact a.2

/-- In a monoid factorization `(A, B)`, `A = ⊥` if and only if `B = ⊤`. -/
theorem IsFactorization.eq_bot_iff_eq_top {A B : Submonoid M} (h : IsFactorization A B) :
    A = ⊥ ↔ B = ⊤ := by
  refine ⟨fun hA ↦ ?_, fun hB ↦ by rw [← h.inf_eq_bot, hB, inf_top_eq]⟩
  ext m
  simp only [Submonoid.mem_top, iff_true]
  obtain ⟨⟨a, b⟩, hab⟩ := h.2 m
  change (a : M) * (b : M) = m at hab
  have ha : (a : M) = 1 := Submonoid.mem_bot.mp (hA ▸ a.2)
  rw [← hab, ha, one_mul]
  exact b.2

/-- In a monoid factorization `(A, B)`, `A` is proper if and only if `B` is nontrivial. -/
theorem IsFactorization.ne_top_iff_ne_bot {A B : Submonoid M} (h : IsFactorization A B) :
    A ≠ ⊤ ↔ B ≠ ⊥ := h.eq_top_iff_eq_bot.not

/-- In a monoid factorization `(A, B)`, `A` is nontrivial if and only if `B` is proper. -/
theorem IsFactorization.ne_bot_iff_ne_top {A B : Submonoid M} (h : IsFactorization A B) :
    A ≠ ⊥ ↔ B ≠ ⊤ := h.eq_bot_iff_eq_top.not

/-- In a monoid factorization `(A, B)`, `A` is nontrivial and proper iff `B` is. -/
theorem IsFactorization.nontrivial_ne_top_iff {A B : Submonoid M} (h : IsFactorization A B) :
    (A ≠ ⊥ ∧ A ≠ ⊤) ↔ (B ≠ ⊥ ∧ B ≠ ⊤) := by
  rw [h.ne_bot_iff_ne_top, h.ne_top_iff_ne_bot, and_comm]

/-- A proper factorization of `M` is a factorization `(A, B)` with `A ≠ ⊤` and `B ≠ ⊤`. -/
def IsProperFactorization (A B : Submonoid M) : Prop :=
  IsFactorization A B ∧ A ≠ ⊤ ∧ B ≠ ⊤

/-- Definitional characterization of `IsProperFactorization`. -/
theorem isProperFactorization_iff {A B : Submonoid M} :
    IsProperFactorization A B ↔ IsFactorization A B ∧ A ≠ ⊤ ∧ B ≠ ⊤ := Iff.rfl

/-- A factorization `(A, B)` is proper if and only if `A` is nontrivial and proper. -/
theorem IsFactorization.isProperFactorization_iff_left {A B : Submonoid M}
    (h : IsFactorization A B) : IsProperFactorization A B ↔ A ≠ ⊥ ∧ A ≠ ⊤ := by
  simp only [isProperFactorization_iff, h, true_and, ← h.ne_bot_iff_ne_top, and_comm]

/-- A factorization `(A, B)` is proper if and only if `B` is nontrivial and proper. -/
theorem IsFactorization.isProperFactorization_iff_right {A B : Submonoid M}
    (h : IsFactorization A B) : IsProperFactorization A B ↔ B ≠ ⊥ ∧ B ≠ ⊤ := by
  simp only [isProperFactorization_iff, h, true_and, h.ne_top_iff_ne_bot]

/-- For a fixed submonoid `A` of `M`, the set `FAC(A / M)` of submonoids `B` such that `(A, B)`
is a factorization of `M`. -/
def facOver (A : Submonoid M) : Set (Submonoid M) := { B | IsFactorization A B }

@[simp]
theorem mem_facOver_iff {A B : Submonoid M} : B ∈ facOver A ↔ IsFactorization A B := Iff.rfl

/-- Given a factorization `(A, B)` of `M`, view `facOver A` as a pointed type with point `B`. -/
def facOverPointed {A B : Submonoid M} (hAB : IsFactorization A B) : Pointed :=
  Pointed.of (⟨B, hAB⟩ : facOver A)

@[simp]
theorem facOverPointed_point {A B : Submonoid M} (hAB : IsFactorization A B) :
    (facOverPointed hAB).point = (⟨B, hAB⟩ : facOver A) := rfl

end Basic

section ExplicitMonoid

variable (M : Type*) [Monoid M]

/-- The trivial factorization `(⊤, ⊥)` of any monoid `M`. -/
theorem isFactorization_top_bot : IsFactorization (⊤ : Submonoid M) ⊥ := by
  refine ⟨fun p q hpq ↦ ?_, fun m ↦ ⟨(⟨m, trivial⟩, 1), by simp⟩⟩
  have hp2 : (p.2 : M) = 1 := Submonoid.mem_bot.mp p.2.2
  have hq2 : (q.2 : M) = 1 := Submonoid.mem_bot.mp q.2.2
  have h1 : (p.1 : M) = (q.1 : M) := by simpa [hp2, hq2] using hpq
  exact Prod.ext (Subtype.ext h1) (Subtype.ext (hp2.trans hq2.symm))

/-- The trivial factorization `(⊥, ⊤)` of any monoid `M`. -/
theorem isFactorization_bot_top : IsFactorization (⊥ : Submonoid M) ⊤ := by
  refine ⟨fun p q hpq ↦ ?_, fun m ↦ ⟨(1, ⟨m, trivial⟩), by simp⟩⟩
  have hp1 : (p.1 : M) = 1 := Submonoid.mem_bot.mp p.1.2
  have hq1 : (q.1 : M) = 1 := Submonoid.mem_bot.mp q.1.2
  have h2 : (p.2 : M) = (q.2 : M) := by simpa [hp1, hq1] using hpq
  exact Prod.ext (Subtype.ext (hp1.trans hq1.symm)) (Subtype.ext h2)

/-- A monoid `M` is factorizable if it admits a proper factorization. -/
def IsFactorizable : Prop := ∃ A B : Submonoid M, IsProperFactorization A B

variable {M} in
/-- Definitional characterization of `IsFactorizable`. -/
theorem isFactorizable_iff :
    IsFactorizable M ↔ ∃ A B : Submonoid M, IsProperFactorization A B := Iff.rfl

/-- The set `FAC(M)` of all factorizations `(A, B)` of a monoid `M`. -/
def facSet : Set (Submonoid M × Submonoid M) := { p | IsFactorization p.1 p.2 }

variable {M} in
@[simp]
theorem mem_facSet_iff {p : Submonoid M × Submonoid M} :
    p ∈ facSet M ↔ IsFactorization p.1 p.2 := Iff.rfl

/-- The trivial pair `(⊤, ⊥)` belongs to `facSet M`. -/
theorem top_bot_mem_facSet :
    ((⊤ : Submonoid M), (⊥ : Submonoid M)) ∈ facSet M := isFactorization_top_bot M

/-- The decomposition of `FAC(M)` as the disjoint union `Σ A, FAC(A / M)`. -/
def facSetEquivSigma : facSet M ≃ Σ A : Submonoid M, facOver A where
  toFun p := ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
  invFun s := ⟨(s.1, s.2.1), s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {M} in
@[simp]
theorem facSetEquivSigma_apply (p : facSet M) :
    facSetEquivSigma M p = ⟨p.1.1, ⟨p.1.2, p.2⟩⟩ := rfl

variable {M} in
@[simp]
theorem facSetEquivSigma_symm_apply (s : Σ A : Submonoid M, facOver A) :
    (facSetEquivSigma M).symm s = ⟨(s.1, s.2.1), s.2.2⟩ := rfl

end ExplicitMonoid

section MapKer

/-- The set-theoretic kernel `{ m | f m = 1 }` of a map `f : M → A` into a type with `1`. -/
def mapKer {M A : Type*} [One A] (f : M → A) : Set M := { m | f m = 1 }

@[simp]
theorem mem_mapKer_iff {M A : Type*} [One A] {f : M → A} {m : M} :
    m ∈ mapKer f ↔ f m = 1 := Iff.rfl

end MapKer

section Projections

variable {M : Type*} [Monoid M] {A B : Submonoid M}

/-- The bijection `A × B ≃ M` induced by a monoid factorization `(A, B)`. -/
noncomputable def equivOfIsFactorization (h : IsFactorization A B) : A × B ≃ M :=
  Equiv.ofBijective _ h

@[simp]
theorem equivOfIsFactorization_apply (h : IsFactorization A B) (p : A × B) :
    equivOfIsFactorization h p = (p.1 : M) * (p.2 : M) := rfl

/-- The first projection `l : M → A` of a monoid factorization `(A, B)`. -/
noncomputable def leftFactor (h : IsFactorization A B) (m : M) : A :=
  ((equivOfIsFactorization h).symm m).1

/-- The second projection `r : M → B` of a monoid factorization `(A, B)`. -/
noncomputable def rightFactor (h : IsFactorization A B) (m : M) : B :=
  ((equivOfIsFactorization h).symm m).2

/-- The inverse of `equivOfIsFactorization h` pairs `leftFactor h` and `rightFactor h`. -/
theorem equivOfIsFactorization_symm_apply (h : IsFactorization A B) (m : M) :
    (equivOfIsFactorization h).symm m = (leftFactor h m, rightFactor h m) := rfl

@[simp]
theorem leftFactor_mul_rightFactor (h : IsFactorization A B) (m : M) :
    (leftFactor h m : M) * (rightFactor h m : M) = m :=
  (equivOfIsFactorization h).apply_symm_apply m

@[simp]
theorem leftFactor_mul_apply (h : IsFactorization A B) (a : A) (b : B) :
    leftFactor h ((a : M) * (b : M)) = a :=
  congrArg Prod.fst ((equivOfIsFactorization h).symm_apply_apply (a, b))

@[simp]
theorem rightFactor_mul_apply (h : IsFactorization A B) (a : A) (b : B) :
    rightFactor h ((a : M) * (b : M)) = b :=
  congrArg Prod.snd ((equivOfIsFactorization h).symm_apply_apply (a, b))

/-- Characterization of `leftFactor h m = a` in terms of existence of a right factor. -/
theorem leftFactor_eq_iff (h : IsFactorization A B) {m : M} {a : A} :
    leftFactor h m = a ↔ ∃ b : B, (a : M) * (b : M) = m :=
  ⟨fun ha ↦ ⟨rightFactor h m, ha ▸ leftFactor_mul_rightFactor h m⟩,
    fun ⟨b, hb⟩ ↦ hb ▸ leftFactor_mul_apply h a b⟩

/-- Characterization of `rightFactor h m = b` in terms of existence of a left factor. -/
theorem rightFactor_eq_iff (h : IsFactorization A B) {m : M} {b : B} :
    rightFactor h m = b ↔ ∃ a : A, (a : M) * (b : M) = m :=
  ⟨fun hb ↦ ⟨leftFactor h m, hb ▸ leftFactor_mul_rightFactor h m⟩,
    fun ⟨a, ha⟩ ↦ ha ▸ rightFactor_mul_apply h a b⟩

@[simp]
theorem leftFactor_one (h : IsFactorization A B) : leftFactor h 1 = 1 := by
  simpa using leftFactor_mul_apply h (1 : A) (1 : B)

@[simp]
theorem rightFactor_one (h : IsFactorization A B) : rightFactor h 1 = 1 := by
  simpa using rightFactor_mul_apply h (1 : A) (1 : B)

/-- If `(A, B)` is a monoid factorization of `M`, `a ∈ A`, and `a * m ∈ A`, then `m ∈ A`. -/
theorem IsFactorization.mem_left_of_mul_mem (h : IsFactorization A B) {a m : M}
    (ha : a ∈ A) (ham : a * m ∈ A) : m ∈ A := by
  have heq : (⟨a, ha⟩ * leftFactor h m, rightFactor h m) = (⟨a * m, ham⟩, (1 : B)) := by
    apply h.1
    change (a * (leftFactor h m : M)) * (rightFactor h m : M) = (a * m) * 1
    rw [mul_assoc, leftFactor_mul_rightFactor, mul_one]
  have hb : (rightFactor h m : M) = 1 := congrArg (fun p : A × B ↦ (p.2 : M)) heq
  have hm : (leftFactor h m : M) = m := by simpa [hb] using leftFactor_mul_rightFactor h m
  exact hm ▸ (leftFactor h m).2

/-- If `(A, B)` is a monoid factorization of `M`, `b ∈ B`, and `m * b ∈ B`, then `m ∈ B`. -/
theorem IsFactorization.mem_right_of_mul_mem (h : IsFactorization A B) {b m : M}
    (hb : b ∈ B) (hmb : m * b ∈ B) : m ∈ B := by
  have heq : (leftFactor h m, rightFactor h m * ⟨b, hb⟩) = ((1 : A), ⟨m * b, hmb⟩) := by
    apply h.1
    change (leftFactor h m : M) * ((rightFactor h m : M) * b) = 1 * (m * b)
    rw [← mul_assoc, leftFactor_mul_rightFactor, one_mul]
  have ha : (leftFactor h m : M) = 1 := congrArg (fun p : A × B ↦ (p.1 : M)) heq
  have hm : (rightFactor h m : M) = m := by simpa [ha] using leftFactor_mul_rightFactor h m
  exact hm ▸ (rightFactor h m).2

/-- The kernel of `leftFactor h` is the second factor `B`. -/
theorem mapKer_leftFactor (h : IsFactorization A B) :
    mapKer (leftFactor h) = (B : Set M) := by
  ext m
  simp only [mem_mapKer_iff, SetLike.mem_coe]
  refine ⟨fun hm ↦ ?_, fun hm ↦ by simpa using leftFactor_mul_apply h (1 : A) ⟨m, hm⟩⟩
  have hmul := leftFactor_mul_rightFactor h m
  rw [hm, OneMemClass.coe_one, one_mul] at hmul
  exact hmul ▸ (rightFactor h m).2

/-- The kernel of `rightFactor h` is the first factor `A`. -/
theorem mapKer_rightFactor (h : IsFactorization A B) :
    mapKer (rightFactor h) = (A : Set M) := by
  ext m
  simp only [mem_mapKer_iff, SetLike.mem_coe]
  refine ⟨fun hm ↦ ?_, fun hm ↦ by simpa using rightFactor_mul_apply h ⟨m, hm⟩ (1 : B)⟩
  have hmul := leftFactor_mul_rightFactor h m
  rw [hm, OneMemClass.coe_one, mul_one] at hmul
  exact hmul ▸ (leftFactor h m).2

@[simp]
theorem leftFactor_self (h : IsFactorization A B) (a : A) : leftFactor h (a : M) = a := by
  simpa using leftFactor_mul_apply h a (1 : B)

/-- Left equivariance (L2) of `leftFactor h` under left multiplication by elements of `A`. -/
theorem leftFactor_mul_left (h : IsFactorization A B) (a : A) (m : M) :
    leftFactor h ((a : M) * m) = a * leftFactor h m := by
  have hmul : ((a * leftFactor h m : A) : M) * (rightFactor h m : M) = (a : M) * m := by
    simp [mul_assoc]
  rw [← hmul, leftFactor_mul_apply]

/-- Shared product decomposition used for the cocycle identities `(L3)` and `(R3)`. -/
private lemma mul_eq_left_right_decomp (h : IsFactorization A B) (m₁ m₂ : M) :
    ((leftFactor h m₁ * leftFactor h ((rightFactor h m₁ : M) * (leftFactor h m₂ : M)) : A) : M) *
      ((rightFactor h ((rightFactor h m₁ : M) * (leftFactor h m₂ : M)) * rightFactor h m₂ : B) :
        M) = m₁ * m₂ := by
  simp only [Submonoid.coe_mul, mul_assoc, ← mul_assoc (leftFactor h (_ * _) : M),
    leftFactor_mul_rightFactor]
  rw [← mul_assoc (leftFactor h m₁ : M), leftFactor_mul_rightFactor]

/-- Descent cocycle identity (L3) for `leftFactor h`. -/
theorem leftFactor_mul_right (h : IsFactorization A B) (m₁ m₂ : M) :
    leftFactor h (m₁ * m₂) = leftFactor h (m₁ * (leftFactor h m₂ : M)) := by
  have h2 :
      ((leftFactor h m₁ * leftFactor h ((rightFactor h m₁ : M) * (leftFactor h m₂ : M)) : A) : M) *
        (rightFactor h ((rightFactor h m₁ : M) * (leftFactor h m₂ : M)) : M) =
      m₁ * (leftFactor h m₂ : M) := by
    simp only [Submonoid.coe_mul, mul_assoc, leftFactor_mul_rightFactor]
    rw [← mul_assoc (leftFactor h m₁ : M), leftFactor_mul_rightFactor]
  rw [← mul_eq_left_right_decomp h m₁ m₂, leftFactor_mul_apply, ← h2, leftFactor_mul_apply]

@[simp]
theorem rightFactor_self (h : IsFactorization A B) (b : B) : rightFactor h (b : M) = b := by
  simpa using rightFactor_mul_apply h (1 : A) b

/-- Right equivariance (R2) of `rightFactor h` under right multiplication by elements of `B`. -/
theorem rightFactor_mul_right (h : IsFactorization A B) (m : M) (b : B) :
    rightFactor h (m * (b : M)) = rightFactor h m * b := by
  have hmul : (leftFactor h m : M) * ((rightFactor h m * b : B) : M) = m * (b : M) := by
    simp [← mul_assoc]
  rw [← hmul, rightFactor_mul_apply]

/-- Descent cocycle identity (R3) for `rightFactor h`. -/
theorem rightFactor_mul_left (h : IsFactorization A B) (m₁ m₂ : M) :
    rightFactor h (m₁ * m₂) = rightFactor h ((rightFactor h m₁ : M) * m₂) := by
  have h2 :
      (leftFactor h ((rightFactor h m₁ : M) * (leftFactor h m₂ : M)) : M) *
        ((rightFactor h ((rightFactor h m₁ : M) * (leftFactor h m₂ : M)) * rightFactor h m₂ : B) :
          M) = (rightFactor h m₁ : M) * m₂ := by
    simp only [Submonoid.coe_mul, ← mul_assoc (leftFactor h (_ * _) : M),
      leftFactor_mul_rightFactor]
    rw [mul_assoc, leftFactor_mul_rightFactor]
  rw [← mul_eq_left_right_decomp h m₁ m₂, rightFactor_mul_apply, ← h2, rightFactor_mul_apply]

end Projections

section DescentCocycles

variable {M : Type*} [Monoid M]

/-- A left descent 1-cocycle for `A ≤ M` is a map `q : M → A` satisfying
`(L1)` `q a = a`, `(L2)` `q (a * m) = a * q m`, and `(L3)` `q (m₁ * m₂) = q (m₁ * q m₂)`. -/
structure LeftDescentCocycle (A : Submonoid M) where
  /-- The underlying map `M → A`. -/
  toFun : M → A
  /-- Retraction property on `A` (L1). -/
  map_self' : ∀ a : A, toFun a = a
  /-- Left `A`-equivariance (L2). -/
  map_mul_left' : ∀ (a : A) (m : M), toFun ((a : M) * m) = a * toFun m
  /-- Left descent cocycle condition (L3). -/
  map_mul_right' : ∀ m₁ m₂ : M, toFun (m₁ * m₂) = toFun (m₁ * (toFun m₂ : M))

/-- A right descent 1-cocycle for `B ≤ M` is a map `q : M → B` satisfying
`(R1)` `q b = b`, `(R2)` `q (m * b) = q m * b`, and `(R3)` `q (m₁ * m₂) = q (q m₁ * m₂)`. -/
structure RightDescentCocycle (B : Submonoid M) where
  /-- The underlying map `M → B`. -/
  toFun : M → B
  /-- Retraction property on `B` (R1). -/
  map_self' : ∀ b : B, toFun b = b
  /-- Right `B`-equivariance (R2). -/
  map_mul_right' : ∀ (m : M) (b : B), toFun (m * (b : M)) = toFun m * b
  /-- Right descent cocycle condition (R3). -/
  map_mul_left' : ∀ m₁ m₂ : M, toFun (m₁ * m₂) = toFun ((toFun m₁ : M) * m₂)

namespace LeftDescentCocycle

variable {A : Submonoid M}

/-- `FunLike` instance viewing a `LeftDescentCocycle A` as a function `M → A`. -/
instance instFunLike : FunLike (LeftDescentCocycle A) M A where
  coe q := q.toFun
  coe_injective p q h := by cases p; cases q; congr

@[ext]
theorem ext {p q : LeftDescentCocycle A} (h : ∀ m : M, p m = q m) : p = q := DFunLike.ext p q h

@[simp]
theorem coe_mk (f : M → A) (h1 h2 h3) : (LeftDescentCocycle.mk f h1 h2 h3 : M → A) = f := rfl

@[simp]
theorem map_self (q : LeftDescentCocycle A) (a : A) : q (a : M) = a := q.map_self' a

@[simp]
theorem map_one (q : LeftDescentCocycle A) : q 1 = 1 := by simpa using q.map_self (1 : A)

@[simp]
theorem map_mul_left (q : LeftDescentCocycle A) (a : A) (m : M) :
    q ((a : M) * m) = a * q m := q.map_mul_left' a m

/-- Descent cocycle identity `(L3)` for a left descent 1-cocycle. -/
theorem map_mul_right (q : LeftDescentCocycle A) (m₁ m₂ : M) :
    q (m₁ * m₂) = q (m₁ * (q m₂ : M)) := q.map_mul_right' m₁ m₂

end LeftDescentCocycle

namespace RightDescentCocycle

variable {B : Submonoid M}

/-- `FunLike` instance viewing a `RightDescentCocycle B` as a function `M → B`. -/
instance instFunLike : FunLike (RightDescentCocycle B) M B where
  coe q := q.toFun
  coe_injective p q h := by cases p; cases q; congr

@[ext]
theorem ext {p q : RightDescentCocycle B} (h : ∀ m : M, p m = q m) : p = q := DFunLike.ext p q h

@[simp]
theorem coe_mk (f : M → B) (h1 h2 h3) : (RightDescentCocycle.mk f h1 h2 h3 : M → B) = f := rfl

@[simp]
theorem map_self (q : RightDescentCocycle B) (b : B) : q (b : M) = b := q.map_self' b

@[simp]
theorem map_one (q : RightDescentCocycle B) : q 1 = 1 := by simpa using q.map_self (1 : B)

@[simp]
theorem map_mul_right (q : RightDescentCocycle B) (m : M) (b : B) :
    q (m * (b : M)) = q m * b := q.map_mul_right' m b

/-- Descent cocycle identity `(R3)` for a right descent 1-cocycle. -/
theorem map_mul_left (q : RightDescentCocycle B) (m₁ m₂ : M) :
    q (m₁ * m₂) = q ((q m₁ : M) * m₂) := q.map_mul_left' m₁ m₂

end RightDescentCocycle

/-- The left descent 1-cocycle `l : M → A` associated to a monoid factorization `(A, B)`. -/
noncomputable def leftDescentCocycle {A B : Submonoid M} (h : IsFactorization A B) :
    LeftDescentCocycle A where
  toFun := leftFactor h
  map_self' := leftFactor_self h
  map_mul_left' := leftFactor_mul_left h
  map_mul_right' := leftFactor_mul_right h

@[simp]
theorem leftDescentCocycle_apply {A B : Submonoid M} (h : IsFactorization A B) (m : M) :
    leftDescentCocycle h m = leftFactor h m := rfl

/-- The right descent 1-cocycle `r : M → B` associated to a monoid factorization `(A, B)`. -/
noncomputable def rightDescentCocycle {A B : Submonoid M} (h : IsFactorization A B) :
    RightDescentCocycle B where
  toFun := rightFactor h
  map_self' := rightFactor_self h
  map_mul_right' := rightFactor_mul_right h
  map_mul_left' := rightFactor_mul_left h

@[simp]
theorem rightDescentCocycle_apply {A B : Submonoid M} (h : IsFactorization A B) (m : M) :
    rightDescentCocycle h m = rightFactor h m := rfl

/-- Scalar action of `Aˣ` on `LeftDescentCocycle A` given by `(u • q) m = q (m * u) * u⁻¹`. -/
instance instSMulUnitsLeftDescentCocycle {A : Submonoid M} :
    SMul Aˣ (LeftDescentCocycle A) where
  smul u q :=
    { toFun := fun m ↦ q (m * ((u : A) : M)) * ((u⁻¹ : Aˣ) : A)
      map_self' := fun a ↦ by
        have hmul : (a : M) * ((u : A) : M) = ((a * (u : A) : A) : M) := rfl
        rw [hmul, q.map_self, mul_assoc, Units.mul_inv, mul_one]
      map_mul_left' := fun a m ↦ by rw [mul_assoc, q.map_mul_left, mul_assoc]
      map_mul_right' := fun m₁ m₂ ↦ by
        have h2 :
            ((q (m₂ * ((u : A) : M)) * ((u⁻¹ : Aˣ) : A) : A) : M) * ((u : A) : M) =
              (q (m₂ * ((u : A) : M)) : M) := by
          have : (q (m₂ * ((u : A) : M)) * ((u⁻¹ : Aˣ) : A)) * (u : A) =
              q (m₂ * ((u : A) : M)) := by rw [mul_assoc, Units.inv_mul, mul_one]
          exact congrArg Subtype.val this
        rw [mul_assoc m₁ m₂ ((u : A) : M), q.map_mul_right, mul_assoc, h2] }

@[simp]
theorem leftDescentCocycle_smul_apply {A : Submonoid M} (u : Aˣ) (q : LeftDescentCocycle A)
    (m : M) : (u • q) m = q (m * ((u : A) : M)) * ((u⁻¹ : Aˣ) : A) := rfl

/-- The action `(u, q) ↦ u • q` makes `LeftDescentCocycle A` a left `Aˣ`-set. -/
instance instMulActionUnitsLeftDescentCocycle {A : Submonoid M} :
    MulAction Aˣ (LeftDescentCocycle A) where
  one_smul q := LeftDescentCocycle.ext fun m ↦ by simp
  mul_smul u₁ u₂ q := LeftDescentCocycle.ext fun m ↦ by
    change q (m * (((u₁ * u₂ : Aˣ) : A) : M)) * (((u₁ * u₂)⁻¹ : Aˣ) : A) =
      q (m * ((u₁ : A) : M) * ((u₂ : A) : M)) * ((u₂⁻¹ : Aˣ) : A) * ((u₁⁻¹ : Aˣ) : A)
    rw [Units.val_mul, Submonoid.coe_mul, mul_inv_rev, Units.val_mul, ← mul_assoc, ← mul_assoc]

/-- Each unit `u : Aˣ` induces a bijection `q ↦ u • q` on `LeftDescentCocycle A`. -/
theorem leftDescentCocycle_smul_bijective {A : Submonoid M} (u : Aˣ) :
    Function.Bijective (fun q : LeftDescentCocycle A ↦ u • q) :=
  MulAction.bijective u

/-- The orbit equivalence relation of the `Aˣ`-action on `LeftDescentCocycle A`. -/
def leftDescentCohomologySetoid (A : Submonoid M) : Setoid (LeftDescentCocycle A) :=
  MulAction.orbitRel Aˣ (LeftDescentCocycle A)

/-- Two left descent 1-cocycles `q` and `q'` are equivalent iff there exists `u : Aˣ` such that
`q m * u = q' (m * u)` for all `m : M`. -/
theorem leftDescentCohomologySetoid_iff {A : Submonoid M} {q q' : LeftDescentCocycle A} :
    (leftDescentCohomologySetoid A).r q q' ↔
      ∃ u : Aˣ, ∀ m : M, q m * (u : A) = q' (m * ((u : A) : M)) := by
  change q ∈ MulAction.orbit Aˣ q' ↔ _
  simp only [MulAction.mem_orbit_iff, LeftDescentCocycle.ext_iff, leftDescentCocycle_smul_apply]
  refine exists_congr fun u ↦ forall_congr' fun m ↦ ?_
  exact ⟨fun h ↦ by rw [← h, mul_assoc, Units.inv_mul u, mul_one],
    fun h ↦ by rw [← h, mul_assoc, Units.mul_inv u, mul_one]⟩

/-- The left first descent cohomology set `D_l(M, A)`, defined as the quotient of
`LeftDescentCocycle A` by the action of `Aˣ`. -/
def LeftDescentCohomology (A : Submonoid M) : Type _ :=
  Quotient (leftDescentCohomologySetoid A)

/-- Given a factorization `(A, B)` of `M`, view `LeftDescentCohomology A` as a pointed type with
base point the class of `leftDescentCocycle h`. -/
noncomputable def leftDescentCohomologyPointed {A B : Submonoid M} (h : IsFactorization A B) :
    Pointed :=
  Pointed.of (Quotient.mk (leftDescentCohomologySetoid A) (leftDescentCocycle h) :
    LeftDescentCohomology A)

end DescentCocycles

section CommDescentCocycle

/-- When `M` is commutative, every left descent 1-cocycle `q : M → A` is multiplicative. -/
theorem LeftDescentCocycle.map_mul_of_comm {M : Type*} [CommMonoid M] {A : Submonoid M}
    (q : LeftDescentCocycle A) (m₁ m₂ : M) : q (m₁ * m₂) = q m₁ * q m₂ := by
  rw [q.map_mul_right, mul_comm m₁ (q m₂ : M), q.map_mul_left, mul_comm]

end CommDescentCocycle

section Characterizations

variable {M : Type*} [Monoid M]

/-- First characterization of monoid factorizations: `(A, B)` is a factorization of `M` iff
`A * B = M` and there exist left `A`-equivariant `l : M → A` with kernel `B` and right
`B`-equivariant `r : M → B` with kernel `A`. -/
theorem isFactorization_iff_exists_left_right {A B : Submonoid M} :
    IsFactorization A B ↔
      ((A : Set M) * (B : Set M) = Set.univ) ∧
      (∃ l : M → A, (∀ (a : A) (m : M), l ((a : M) * m) = a * l m) ∧ mapKer l = (B : Set M)) ∧
      (∃ r : M → B, (∀ (m : M) (b : B), r (m * (b : M)) = r m * b) ∧ mapKer r = (A : Set M)) := by
  constructor
  · intro h
    exact ⟨h.mul_eq_univ,
      ⟨leftFactor h, leftFactor_mul_left h, mapKer_leftFactor h⟩,
      ⟨rightFactor h, rightFactor_mul_right h, mapKer_rightFactor h⟩⟩
  · rintro ⟨hAB, ⟨l, hl_mul, hl_ker⟩, ⟨r, hr_mul, hr_ker⟩⟩
    constructor
    · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hmul
      change (a₁ : M) * (b₁ : M) = (a₂ : M) * (b₂ : M) at hmul
      have hb₁ : l (b₁ : M) = 1 := (Set.ext_iff.mp hl_ker (b₁ : M)).mpr b₁.2
      have hb₂ : l (b₂ : M) = 1 := (Set.ext_iff.mp hl_ker (b₂ : M)).mpr b₂.2
      have ha₁ : r (a₁ : M) = 1 := (Set.ext_iff.mp hr_ker (a₁ : M)).mpr a₁.2
      have ha₂ : r (a₂ : M) = 1 := (Set.ext_iff.mp hr_ker (a₂ : M)).mpr a₂.2
      have ha : a₁ = a₂ := by
        calc a₁ = a₁ * l (b₁ : M) := by rw [hb₁, mul_one]
          _ = l ((a₁ : M) * (b₁ : M)) := (hl_mul a₁ b₁).symm
          _ = l ((a₂ : M) * (b₂ : M)) := by rw [hmul]
          _ = a₂ * l (b₂ : M) := hl_mul a₂ b₂
          _ = a₂ := by rw [hb₂, mul_one]
      have hb : b₁ = b₂ := by
        calc b₁ = r (a₁ : M) * b₁ := by rw [ha₁, one_mul]
          _ = r ((a₁ : M) * (b₁ : M)) := (hr_mul a₁ b₁).symm
          _ = r ((a₂ : M) * (b₂ : M)) := by rw [hmul]
          _ = r (a₂ : M) * b₂ := hr_mul a₂ b₂
          _ = b₂ := by rw [ha₂, one_mul]
      exact Prod.ext ha hb
    · intro m
      obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_mul.mp (hAB ▸ Set.mem_univ m)
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩

/-- The kernel pair `K[f] = {(x₁, x₂) | f x₁ = f x₂}` of a map `f : X → Y`. -/
def kernelPair {X Y : Type*} (f : X → Y) : Set (X × X) := { p | f p.1 = f p.2 }

@[simp]
theorem mem_kernelPair_iff {X Y : Type*} {f : X → Y} {p : X × X} :
    p ∈ kernelPair f ↔ f p.1 = f p.2 := Iff.rfl

/-- Second characterization of monoid factorizations: `(A, B)` is a factorization of `M` iff
there exist left `A`-equivariant `l : M → A` and right `B`-equivariant `r : M → B` vanishing on
`B` and `A` respectively whose kernel pairs intersect to the diagonal. -/
theorem isFactorization_iff_kernelPair {A B : Submonoid M} :
    IsFactorization A B ↔
      ∃ (l : M → A) (r : M → B),
        (∀ (a : A) (m : M), l ((a : M) * m) = a * l m) ∧
        (∀ (m : M) (b : B), r (m * (b : M)) = r m * b) ∧
        (∀ a : A, r a = 1) ∧
        (∀ b : B, l b = 1) ∧
        kernelPair l ∩ kernelPair r = kernelPair (id : M → M) := by
  constructor
  · intro h
    refine ⟨leftFactor h, rightFactor h, leftFactor_mul_left h, rightFactor_mul_right h,
      fun a ↦ (Set.ext_iff.mp (mapKer_rightFactor h) (a : M)).mpr a.2,
      fun b ↦ (Set.ext_iff.mp (mapKer_leftFactor h) (b : M)).mpr b.2, ?_⟩
    ext ⟨m₁, m₂⟩
    simp only [Set.mem_inter_iff, mem_kernelPair_iff, id_eq]
    refine ⟨fun ⟨hl, hr⟩ ↦ ?_, fun hm ↦ hm ▸ ⟨rfl, rfl⟩⟩
    rw [← leftFactor_mul_rightFactor h m₁, hl, hr, leftFactor_mul_rightFactor]
  · rintro ⟨l, r, hl_mul, hr_mul, hrA, hlB, hker⟩
    have hrecon : ∀ m : M, (l m : M) * (r m : M) = m := fun m ↦ by
      have hpair : ((l m : M) * (r m : M), m) ∈ kernelPair l ∩ kernelPair r :=
        ⟨by change l ((l m : M) * (r m : M)) = l m; rw [hl_mul, hlB, mul_one],
          by change r ((l m : M) * (r m : M)) = r m; rw [hr_mul, hrA, one_mul]⟩
      rw [hker] at hpair
      exact hpair
    rw [isFactorization_iff_exists_left_right]
    refine ⟨?_, ⟨l, hl_mul, ?_⟩, ⟨r, hr_mul, ?_⟩⟩
    · ext m
      simp only [Set.mem_univ, iff_true, Set.mem_mul, SetLike.mem_coe]
      exact ⟨(l m : M), (l m).2, (r m : M), (r m).2, hrecon m⟩
    · ext m
      simp only [mem_mapKer_iff, SetLike.mem_coe]
      refine ⟨fun hlm ↦ ?_, fun hm ↦ hlB ⟨m, hm⟩⟩
      have hm := hrecon m
      rw [hlm, OneMemClass.coe_one, one_mul] at hm
      exact hm ▸ (r m).2
    · ext m
      simp only [mem_mapKer_iff, SetLike.mem_coe]
      refine ⟨fun hrm ↦ ?_, fun hm ↦ hrA ⟨m, hm⟩⟩
      have hm := hrecon m
      rw [hrm, OneMemClass.coe_one, mul_one] at hm
      exact hm ▸ (l m).2

end Characterizations

section SubgroupFactorizations

variable {M : Type*} [Monoid M]

namespace LeftDescentCocycle

/-- The kernel `mapKer q` of a left descent 1-cocycle `q : LeftDescentCocycle A`, bundled as a
submonoid of `M`. -/
def kerSubmonoid {A : Submonoid M} (q : LeftDescentCocycle A) : Submonoid M where
  carrier := mapKer q
  one_mem' := q.map_one
  mul_mem' {m₁ m₂} hm₁ hm₂ := by
    change q (m₁ * m₂) = 1
    rw [q.map_mul_right, hm₂, OneMemClass.coe_one, mul_one]
    exact hm₁

@[simp]
theorem coe_kerSubmonoid {A : Submonoid M} (q : LeftDescentCocycle A) :
    (q.kerSubmonoid : Set M) = mapKer q := rfl

@[simp]
theorem mem_kerSubmonoid_iff {A : Submonoid M} (q : LeftDescentCocycle A) {m : M} :
    m ∈ q.kerSubmonoid ↔ q m = 1 := Iff.rfl

/-- For a subgroup `L` of `Mˣ` and `q : LeftDescentCocycle L.ofUnits`, the map
`q† : M → q.kerSubmonoid` sending `m` to `q(m)⁻¹ * m`. -/
noncomputable def dagger {L : Subgroup Mˣ} (q : LeftDescentCocycle L.ofUnits) (m : M) :
    q.kerSubmonoid :=
  ⟨(((Subgroup.isUnit_of_mem_ofUnits L (q m).2).unit⁻¹ : Mˣ) : M) * m, by
    set u : Mˣ := (Subgroup.isUnit_of_mem_ofUnits L (q m).2).unit
    have huL : u ∈ L := Subgroup.unit_mem_of_mem_ofUnits L (q m).2
    have huinv_mem : ((u⁻¹ : Mˣ) : M) ∈ L.ofUnits :=
      Subgroup.mem_ofUnits L (L.inv_mem huL) rfl
    have hu_eq : (u : M) = (q m : M) := (Subgroup.isUnit_of_mem_ofUnits L (q m).2).unit_spec
    change q (((u⁻¹ : Mˣ) : M) * m) = 1
    rw [q.map_mul_left ⟨((u⁻¹ : Mˣ) : M), huinv_mem⟩ m]
    apply Subtype.ext
    change ((u⁻¹ : Mˣ) : M) * (q m : M) = 1
    rw [← hu_eq]
    exact u.inv_mul⟩

theorem coe_dagger {L : Subgroup Mˣ} (q : LeftDescentCocycle L.ofUnits) (m : M) :
    (q.dagger m : M) = (((Subgroup.isUnit_of_mem_ofUnits L (q m).2).unit⁻¹ : Mˣ) : M) * m := rfl

@[simp]
theorem mul_dagger {L : Subgroup Mˣ} (q : LeftDescentCocycle L.ofUnits) (m : M) :
    (q m : M) * (q.dagger m : M) = m := by
  rw [coe_dagger]
  set u : Mˣ := (Subgroup.isUnit_of_mem_ofUnits L (q m).2).unit
  have hu_eq : (u : M) = (q m : M) := (Subgroup.isUnit_of_mem_ofUnits L (q m).2).unit_spec
  rw [← hu_eq, ← mul_assoc, u.mul_inv, one_mul]

end LeftDescentCocycle

/-- If `L` is a subgroup of `Mˣ` and `q : LeftDescentCocycle L.ofUnits`, then
`(L.ofUnits, q.kerSubmonoid)` is a monoid factorization of `M`. -/
theorem isFactorization_ofUnits_of_leftDescentCocycle (L : Subgroup Mˣ)
    (q : LeftDescentCocycle L.ofUnits) : IsFactorization L.ofUnits q.kerSubmonoid := by
  constructor
  · rintro ⟨a₁, k₁⟩ ⟨a₂, k₂⟩ hmul
    change (a₁ : M) * (k₁ : M) = (a₂ : M) * (k₂ : M) at hmul
    have ha : a₁ = a₂ := by
      calc a₁ = a₁ * q (k₁ : M) := by rw [k₁.2, mul_one]
        _ = q ((a₁ : M) * (k₁ : M)) := (q.map_mul_left a₁ k₁).symm
        _ = q ((a₂ : M) * (k₂ : M)) := by rw [hmul]
        _ = a₂ * q (k₂ : M) := q.map_mul_left a₂ k₂
        _ = a₂ := by rw [k₂.2, mul_one]
    subst ha
    have hu : IsUnit (a₁ : M) := Subgroup.isUnit_of_mem_ofUnits L a₁.2
    exact Prod.ext rfl (Subtype.ext (hu.mul_left_cancel hmul))
  · intro m
    exact ⟨(q m, q.dagger m), q.mul_dagger m⟩

/-- A subgroup `L` of `Mˣ` is the first factor of a monoid factorization of `M` iff
`LeftDescentCocycle L.ofUnits` is nonempty. -/
theorem nonempty_facOver_ofUnits_iff (L : Subgroup Mˣ) :
    (facOver L.ofUnits).Nonempty ↔ Nonempty (LeftDescentCocycle L.ofUnits) :=
  ⟨fun ⟨_, hB⟩ ↦ ⟨leftDescentCocycle hB⟩,
    fun ⟨q⟩ ↦ ⟨q.kerSubmonoid, isFactorization_ofUnits_of_leftDescentCocycle L q⟩⟩

/-- `q.dagger` coincides with `rightFactor` of `(L.ofUnits, q.kerSubmonoid)`. -/
theorem LeftDescentCocycle.dagger_eq_rightFactor {L : Subgroup Mˣ}
    (q : LeftDescentCocycle L.ofUnits) :
    q.dagger = rightFactor (isFactorization_ofUnits_of_leftDescentCocycle L q) := by
  funext m
  have h := rightFactor_mul_apply (isFactorization_ofUnits_of_leftDescentCocycle L q)
    (q m) (q.dagger m)
  rw [q.mul_dagger] at h
  exact h.symm

/-- For a subgroup `L` of `Mˣ`, `q ↦ q.kerSubmonoid` defines a bijection
`LeftDescentCocycle L.ofUnits ≃ facOver L.ofUnits`, with inverse `B ↦ l_L^B`. -/
noncomputable def leftDescentCocycleEquivFacOver (L : Subgroup Mˣ) :
    LeftDescentCocycle L.ofUnits ≃ facOver L.ofUnits where
  toFun q := ⟨q.kerSubmonoid, isFactorization_ofUnits_of_leftDescentCocycle L q⟩
  invFun B := leftDescentCocycle B.2
  left_inv q := LeftDescentCocycle.ext fun m ↦ by
    have h := leftFactor_mul_apply (isFactorization_ofUnits_of_leftDescentCocycle L q)
      (q m) (q.dagger m)
    rwa [q.mul_dagger] at h
  right_inv B := Subtype.ext (SetLike.coe_injective (mapKer_leftFactor B.2))

@[simp]
theorem leftDescentCocycleEquivFacOver_apply (L : Subgroup Mˣ)
    (q : LeftDescentCocycle L.ofUnits) :
    (leftDescentCocycleEquivFacOver L q : Submonoid M) = q.kerSubmonoid := rfl

@[simp]
theorem leftDescentCocycleEquivFacOver_symm_apply (L : Subgroup Mˣ) (B : facOver L.ofUnits) :
    (leftDescentCocycleEquivFacOver L).symm B = leftDescentCocycle B.2 := rfl

end SubgroupFactorizations

section GroupKer

variable {G : Type*} [Group G]

/-- When `G` is a group, the kernel `mapKer q` of `q : LeftDescentCocycle A` is a subgroup. -/
def LeftDescentCocycle.kerSubgroup {A : Submonoid G} (q : LeftDescentCocycle A) :
    Subgroup G where
  toSubmonoid := q.kerSubmonoid
  inv_mem' {g} hg := by
    change q g⁻¹ = 1
    have h1 : q (g⁻¹ * g) = 1 := by simp
    rw [q.map_mul_right, hg, OneMemClass.coe_one, mul_one] at h1
    exact h1

@[simp]
theorem LeftDescentCocycle.coe_kerSubgroup {A : Submonoid G} (q : LeftDescentCocycle A) :
    (q.kerSubgroup : Set G) = mapKer q := rfl

@[simp]
theorem LeftDescentCocycle.mem_kerSubgroup_iff {A : Submonoid G} (q : LeftDescentCocycle A)
    {g : G} : g ∈ q.kerSubgroup ↔ q g = 1 := Iff.rfl

end GroupKer

section Examples

/-- The submonoid of odd positive natural numbers under multiplication. -/
def oddPNatSubmonoid : Submonoid ℕ+ where
  carrier := { n : ℕ+ | Odd (n : ℕ) }
  one_mem' := odd_one
  mul_mem' ha hb := by
    change Odd ((_ : ℕ+) : ℕ)
    rw [PNat.mul_coe]
    exact ha.mul hb

@[simp]
theorem mem_oddPNatSubmonoid_iff {n : ℕ+} : n ∈ oddPNatSubmonoid ↔ Odd (n : ℕ) := Iff.rfl

/-- The cyclic submonoid of powers of `2` in `ℕ+` under multiplication. -/
def powTwoPNatSubmonoid : Submonoid ℕ+ where
  carrier := { n : ℕ+ | ∃ i : ℕ, (n : ℕ) = 2 ^ i }
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro a b ⟨i, hi⟩ ⟨j, hj⟩
    exact ⟨i + j, by rw [PNat.mul_coe, hi, hj, pow_add]⟩

@[simp]
theorem mem_powTwoPNatSubmonoid_iff {n : ℕ+} :
    n ∈ powTwoPNatSubmonoid ↔ ∃ i : ℕ, (n : ℕ) = 2 ^ i := Iff.rfl

private lemma eq_of_odd_mul_pow_two_of_le {a₁ a₂ i₁ i₂ : ℕ} (ha₁ : Odd a₁)
    (h : a₁ * 2 ^ i₁ = a₂ * 2 ^ i₂) (hle : i₁ ≤ i₂) : i₁ = i₂ ∧ a₁ = a₂ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [pow_add, ← mul_assoc] at h
  have hpos : 0 < 2 ^ i₁ := Nat.pow_pos (by decide)
  have hc : a₁ = a₂ * 2 ^ k := by
    have : a₁ * 2 ^ i₁ = (a₂ * 2 ^ k) * 2 ^ i₁ := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using h
    exact Nat.eq_of_mul_eq_mul_right hpos this
  have hk : k = 0 := by
    by_contra hk0
    have h2 : 2 ∣ 2 ^ k := dvd_pow_self 2 hk0
    rcases ha₁ with ⟨m, hm⟩
    rcases hc ▸ dvd_mul_of_dvd_right h2 a₂ with ⟨r, hr⟩
    omega
  subst hk
  simp only [pow_zero, mul_one] at hc
  exact ⟨rfl, hc⟩

/-- The multiplicative monoid `ℕ+` is factorized by its submonoids of odd numbers and powers
of `2`. -/
theorem isFactorization_oddPNat_powTwoPNat :
    IsFactorization oddPNatSubmonoid powTwoPNatSubmonoid := by
  constructor
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hmul
    rcases b₁.2 with ⟨i₁, hi₁⟩
    rcases b₂.2 with ⟨i₂, hi₂⟩
    have hnat : (a₁.1 : ℕ) * 2 ^ i₁ = (a₂.1 : ℕ) * 2 ^ i₂ := by
      have := congrArg PNat.val hmul
      simpa [PNat.mul_coe, hi₁, hi₂] using this
    rcases le_total i₁ i₂ with hle | hle
    · obtain ⟨hi, ha⟩ := eq_of_odd_mul_pow_two_of_le a₁.2 hnat hle
      exact Prod.ext (Subtype.ext (PNat.eq ha)) (Subtype.ext (PNat.eq (by rw [hi₁, hi₂, hi])))
    · obtain ⟨hi, ha⟩ := eq_of_odd_mul_pow_two_of_le a₂.2 hnat.symm hle
      exact Prod.ext (Subtype.ext (PNat.eq ha.symm))
        (Subtype.ext (PNat.eq (by rw [hi₁, hi₂, hi])))
  · intro n
    have hn0 : (n : ℕ) ≠ 0 := n.ne_zero
    set k := (n : ℕ).factorization 2
    set o := ordCompl[2] (n : ℕ)
    have ho_pos : 0 < o := Nat.ordCompl_pos 2 hn0
    have hndvd : ¬ 2 ∣ o := Nat.not_dvd_ordCompl Nat.prime_two hn0
    have ho_odd : Odd o := Nat.odd_iff.mpr (by omega)
    have hpow_pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
    refine ⟨(⟨⟨o, ho_pos⟩, ho_odd⟩, ⟨⟨2 ^ k, hpow_pos⟩, ⟨k, rfl⟩⟩), PNat.eq ?_⟩
    change o * 2 ^ k = (n : ℕ)
    rw [mul_comm]
    exact Nat.ordProj_mul_ordCompl_eq_self (n : ℕ) 2

/-- The factorization of `ℕ+` into odd numbers and powers of `2` is proper. -/
theorem isProperFactorization_oddPNat_powTwoPNat :
    IsProperFactorization oddPNatSubmonoid powTwoPNatSubmonoid := by
  refine ⟨isFactorization_oddPNat_powTwoPNat, ?_, ?_⟩
  · intro htop
    have h2 : (⟨2, by decide⟩ : ℕ+) ∈ oddPNatSubmonoid := htop ▸ trivial
    rcases h2 with ⟨k, hk⟩
    change 2 = 2 * k + 1 at hk
    omega
  · intro htop
    have h3 : (⟨3, by decide⟩ : ℕ+) ∈ powTwoPNatSubmonoid := htop ▸ trivial
    rcases h3 with ⟨i, hi⟩
    change 3 = 2 ^ i at hi
    cases i with
    | zero => simp at hi
    | succ j =>
      have : 2 ∣ 3 := ⟨2 ^ j, by simpa [pow_succ'] using hi⟩
      omega

/-- The submonoid of non-negative integers inside `Multiplicative ℤ`. -/
def nonnegIntSubmonoid : Submonoid (Multiplicative ℤ) where
  carrier := { x | 0 ≤ Multiplicative.toAdd x }
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change 0 ≤ Multiplicative.toAdd (a * b)
    rw [toAdd_mul]
    exact add_nonneg ha hb

@[simp]
theorem mem_nonnegIntSubmonoid_iff {x : Multiplicative ℤ} :
    x ∈ nonnegIntSubmonoid ↔ 0 ≤ Multiplicative.toAdd x := Iff.rfl

/-- `ℕ₀` cannot appear as the first factor of any monoid factorization of `(ℤ, +, 0)`. -/
theorem facOver_nonnegIntSubmonoid_eq_empty : facOver nonnegIntSubmonoid = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun B hB ↦ ?_
  have h10 : Multiplicative.ofAdd (10 : ℤ) ∈ nonnegIntSubmonoid := by simp
  have hsum :
      Multiplicative.ofAdd (10 : ℤ) * Multiplicative.ofAdd (-5 : ℤ) ∈ nonnegIntSubmonoid := by
    rw [← ofAdd_add]
    simp
  have hneg : Multiplicative.ofAdd (-5 : ℤ) ∈ nonnegIntSubmonoid :=
    hB.mem_left_of_mul_mem h10 hsum
  rw [mem_nonnegIntSubmonoid_iff, toAdd_ofAdd] at hneg
  omega

/-- The submonoid of non-negative even integers inside `Multiplicative ℕ`. -/
def evenNatSubmonoid : Submonoid (Multiplicative ℕ) where
  carrier := { x | Even (Multiplicative.toAdd x) }
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change Even (Multiplicative.toAdd (a * b))
    rw [toAdd_mul]
    exact ha.add hb

@[simp]
theorem mem_evenNatSubmonoid_iff {x : Multiplicative ℕ} :
    x ∈ evenNatSubmonoid ↔ Even (Multiplicative.toAdd x) := Iff.rfl

/-- `2ℕ₀` satisfies the cancellation-membership property: if `a` and `a * m` are even, then `m`
is even. -/
theorem evenNatSubmonoid_mem_of_mul_mem {a m : Multiplicative ℕ}
    (ha : a ∈ evenNatSubmonoid) (ham : a * m ∈ evenNatSubmonoid) :
    m ∈ evenNatSubmonoid := by
  rw [mem_evenNatSubmonoid_iff] at ha ham ⊢
  rw [toAdd_mul] at ham
  rcases ha with ⟨j, hj⟩
  rcases ham with ⟨k, hk⟩
  exact ⟨k - j, by omega⟩

/-- Although `2ℕ₀` satisfies the cancellation-membership necessary condition in `(ℕ₀, +, 0)`, it
cannot appear as the first factor of any factorization of `(ℕ₀, +, 0)`. -/
theorem facOver_evenNatSubmonoid_eq_empty : facOver evenNatSubmonoid = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun B hB ↦ ?_
  let q := leftDescentCocycle hB
  let x₁ : Multiplicative ℕ := Multiplicative.ofAdd 1
  let x₂ : Multiplicative ℕ := Multiplicative.ofAdd 2
  have hx₂ : x₂ ∈ evenNatSubmonoid := ⟨1, rfl⟩
  have hmul : x₂ = x₁ * x₁ := ofAdd_add 1 1
  have hq₂ : q x₂ = ⟨x₂, hx₂⟩ := q.map_self ⟨x₂, hx₂⟩
  have hq_mul : q x₂ = q x₁ * q x₁ := by rw [hmul, q.map_mul_of_comm]
  have hval : (2 : ℕ) = Multiplicative.toAdd (q x₁ : Multiplicative ℕ) +
      Multiplicative.toAdd (q x₁ : Multiplicative ℕ) := by
    have h := congrArg (fun a : evenNatSubmonoid ↦ Multiplicative.toAdd (a : Multiplicative ℕ))
      (hq₂.symm.trans hq_mul)
    simpa [x₂] using h
  rcases (q x₁).2 with ⟨r, hr⟩
  omega

/-- The submonoid of non-positive integers inside `Multiplicative ℤ`. -/
def nonposIntSubmonoid : Submonoid (Multiplicative ℤ) where
  carrier := { x | Multiplicative.toAdd x ≤ 0 }
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change Multiplicative.toAdd (a * b) ≤ 0
    rw [toAdd_mul]
    exact add_nonpos ha hb

@[simp]
theorem mem_nonposIntSubmonoid_iff {x : Multiplicative ℤ} :
    x ∈ nonposIntSubmonoid ↔ Multiplicative.toAdd x ≤ 0 := Iff.rfl

/-- The submonoids `-ℕ₀` and `ℕ₀` of `(ℤ, +, 0)` have trivial intersection. -/
theorem nonposIntSubmonoid_inf_nonnegIntSubmonoid :
    nonposIntSubmonoid ⊓ nonnegIntSubmonoid = ⊥ := by
  ext x
  simp only [Submonoid.mem_inf, mem_nonposIntSubmonoid_iff, mem_nonnegIntSubmonoid_iff,
    Submonoid.mem_bot]
  constructor
  · rintro ⟨h1, h2⟩
    exact Multiplicative.toAdd.injective (by simpa using le_antisymm h1 h2)
  · rintro rfl
    simp

/-- Every integer is a sum of a non-positive integer and a non-negative integer. -/
theorem nonposIntSubmonoid_mul_nonnegIntSubmonoid :
    (nonposIntSubmonoid : Set (Multiplicative ℤ)) * (nonnegIntSubmonoid : Set (Multiplicative ℤ)) =
      Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true, Set.mem_mul, SetLike.mem_coe, mem_nonposIntSubmonoid_iff,
    mem_nonnegIntSubmonoid_iff]
  rcases le_total (Multiplicative.toAdd x) 0 with hx | hx
  · exact ⟨x, hx, 1, by simp, mul_one x⟩
  · exact ⟨1, by simp, x, hx, one_mul x⟩

/-- Although `-ℕ₀ ∩ ℕ₀ = {0}` and `(-ℕ₀) + ℕ₀ = ℤ`, the pair `(-ℕ₀, ℕ₀)` is not a factorization
of `(ℤ, +, 0)`. -/
theorem not_isFactorization_nonposInt_nonnegInt :
    ¬ IsFactorization nonposIntSubmonoid nonnegIntSubmonoid := by
  intro h
  let p₁ : nonposIntSubmonoid × nonnegIntSubmonoid :=
    (⟨Multiplicative.ofAdd (-7 : ℤ), by simp⟩, ⟨Multiplicative.ofAdd (5 : ℤ), by simp⟩)
  let p₂ : nonposIntSubmonoid × nonnegIntSubmonoid :=
    (⟨Multiplicative.ofAdd (-3 : ℤ), by simp⟩, ⟨Multiplicative.ofAdd (1 : ℤ), by simp⟩)
  have heq : p₁ = p₂ := by
    apply h.1
    change Multiplicative.ofAdd (-7 : ℤ) * Multiplicative.ofAdd (5 : ℤ) =
      Multiplicative.ofAdd (-3 : ℤ) * Multiplicative.ofAdd (1 : ℤ)
    rw [← ofAdd_add, ← ofAdd_add]
    rfl
  have h1 : (-7 : ℤ) = -3 :=
    congrArg (fun p : nonposIntSubmonoid × nonnegIntSubmonoid ↦
      Multiplicative.toAdd (p.1 : Multiplicative ℤ)) heq
  omega

end Examples

end Papers.arxiv_2203_02422
