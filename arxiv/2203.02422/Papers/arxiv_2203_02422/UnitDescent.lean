module

public import Mathlib.CategoryTheory.Action
public import Mathlib.CategoryTheory.Category.Pointed
public import Mathlib.CategoryTheory.ConnectedComponents
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.SetTheory.Cardinal.Basic
public import Papers.arxiv_2203_02422.Factorization
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Basic
public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Map

/-!
# Unit-Valued Descent 1-Cocycles, Action Groupoids, and Conical Monoids

This module formalizes the second half of Section 2 (unit-valued descent 1-cocycles,
$A$-conjugation, and the action groupoid isomorphism) and the conical-monoid applications in
Section 4 of Zsolt Adam Balogh and Tamar Mesablishvili, *Some Results on Factorization of Monoids*
(`arXiv:2203.02422v1`).

Given a monoid factorization $(A, B)$ of $M$, a left descent 1-cocycle $q : M \to A$ is
unit-valued on $B$ if $q(B) \subseteq U(A)$. The assignment $q \mapsto \mathrm{Ker}(q)$ yields a
$U(A)$-equivariant pointed bijection $\mathcal{D}_l^{u,B}(M, A) \simeq \mathrm{FAC}(A / M)$, an
isomorphism of action groupoids
$\mathcal{D}_l^{u,B}(M, A) /\!/ U(A) \cong \mathrm{FAC}(A / M) /\!/ U(A)$ in `Grpd`, and a
bijection $\mathscr{D}_l^{u,B}(M, A) \simeq \pi_0(\mathrm{FAC}(A / M) /\!/ U(A))$. When $A$ is
conical ($U(A) = \{1_A\}$), complements of $A$ are unique, so $|\mathrm{FAC}(A / M)| \le 1$.

## Main declarations

- `Papers.arxiv_2203_02422.unitDescentCocycleSet`,
  `Papers.arxiv_2203_02422.unitDescentCocyclePointed`,
  `Papers.arxiv_2203_02422.unitDescentCohomologySetoid`,
  `Papers.arxiv_2203_02422.UnitDescentCohomology`,
  `Papers.arxiv_2203_02422.unitDescentCohomologyPointed`: $\mathcal{D}_l^{u,B}(M, A)$ and
  $\mathscr{D}_l^{u,B}(M, A)$.
- `Papers.arxiv_2203_02422.isFactorization_kerSubmonoid_of_mem_unitDescentCocycleSet`,
  `Papers.arxiv_2203_02422.leftDescentCocycle_mem_unitDescentCocycleSet_of_isFactorization`,
  `Papers.arxiv_2203_02422.unitDescentCocycleEquivFacOver`,
  `Papers.arxiv_2203_02422.unitDescentCocyclePointedIsoFacOver`: pointed bijection
  $\mathcal{D}_l^{u,B}(M, A) \simeq \mathrm{FAC}(A / M)$.
- `Papers.arxiv_2203_02422.conjugateSubmonoid`, `Papers.arxiv_2203_02422.IsAConjugate`,
  `Papers.arxiv_2203_02422.isFactorization_conjugateSubmonoid`,
  `Papers.arxiv_2203_02422.instMulActionUnitsFacOver`,
  `Papers.arxiv_2203_02422.isAConjugate_iff_isMConjugate_of_isFactorization`,
  `Papers.arxiv_2203_02422.leftDescentCohomologySetoid_iff_isAConjugate`,
  `Papers.arxiv_2203_02422.leftDescentCohomologySetoid_iff_isConjugate`: $A$-conjugation, the
  $U(A)$-action on $\mathrm{FAC}(A / M)$, and cocycle equivalence versus conjugacy.
- `Papers.arxiv_2203_02422.smul_mem_unitDescentCocycleSet`,
  `Papers.arxiv_2203_02422.unitDescentSubMulAction`,
  `Papers.arxiv_2203_02422.unitDescentGroupoidIso`,
  `Papers.arxiv_2203_02422.unitDescentCohomologyEquivConnectedComponents`,
  `Papers.arxiv_2203_02422.unitDescentCohomologyEquivIsomorphismClasses`,
  `Papers.arxiv_2203_02422.unitDescentCohomologyPointedIsoConnectedComponents`: action groupoid
  isomorphism and $\pi_0$ bijection.
- `Papers.arxiv_2203_02422.IsConical`, `Papers.arxiv_2203_02422.isConical_multiplicative_nat`,
  `Papers.arxiv_2203_02422.ProjectiveIsoMonoid`,
  `Papers.arxiv_2203_02422.isConical_multiplicative_projectiveIsoMonoid`,
  `Papers.arxiv_2203_02422.subsingleton_facOver_of_isConical`,
  `Papers.arxiv_2203_02422.cardinal_facOver_le_one_of_isConical`,
  `Papers.arxiv_2203_02422.facOver_eq_singleton_of_isConical`: conical monoids, $K(R)$, and
  uniqueness of complements.

## Source correspondence

- Section 2 (`2.18`–`2.22`):
  - Unit-valued descent cocycles & cohomology: `unitDescentCocycleSet`,
    `unitDescentCocyclePointed`, `unitDescentCohomologySetoid`, `UnitDescentCohomology`,
    `unitDescentCohomologyIncl`, `unitDescentCohomologyPointed`.
  - Theorem 2.18: `isFactorization_kerSubmonoid_of_mem_unitDescentCocycleSet`,
    `leftDescentCocycle_mem_unitDescentCocycleSet_of_isFactorization`,
    `unitDescentCocycleEquivFacOver`, `unitDescentCocyclePointedIsoFacOver`.
  - $A$-conjugation & Lemma 2.19: `conjugateSubmonoid`, `IsAConjugate`,
    `isFactorization_conjugateSubmonoid`, `isFactorization_of_isAConjugate`,
    `instMulActionUnitsFacOver`.
  - Proposition 2.20: `isAConjugate_iff_isMConjugate_of_isFactorization`,
    `leftDescentCohomologySetoid_iff_isAConjugate`,
    `leftDescentCohomologySetoid_iff_isConjugate`.
  - Proposition 2.21: `smul_mem_unitDescentCocycleSet`, `unitDescentSubMulAction`.
  - Theorem 2.22: `unitDescentGroupoidIso`, `unitDescentCohomologyEquivConnectedComponents`,
    `unitDescentCohomologyEquivIsomorphismClasses`,
    `unitDescentCohomologyPointedIsoConnectedComponents`.
- Section 4 (`4.1`–`4.3`):
  - Definition & Example 4.1: `IsConical`, `isConical_multiplicative_nat`,
    `ProjectiveIsoMonoid`, `isConical_multiplicative_projectiveIsoMonoid`.
  - Theorem 4.2 & Corollary 4.3: `unitDescentCocycleSet_eq_singleton_of_isConical`,
    `subsingleton_facOver_of_isConical`, `cardinal_facOver_le_one_of_isConical`,
    `facOver_eq_singleton_of_isConical`.
-/

@[expose] public section

open CategoryTheory

namespace Papers.arxiv_2203_02422

section UnitDescent

variable {M : Type*} [Monoid M]

/-- For submonoids `A` and `B` of `M`, the subset `D_l^{u,B}(M, A)` of `LeftDescentCocycle A`
consisting of left descent 1-cocycles taking unit values on `B`. -/
def unitDescentCocycleSet (A B : Submonoid M) : Set (LeftDescentCocycle A) :=
  { q | ∀ b : B, IsUnit (q b) }

@[simp]
theorem mem_unitDescentCocycleSet_iff {A B : Submonoid M} {q : LeftDescentCocycle A} :
    q ∈ unitDescentCocycleSet A B ↔ ∀ b : B, IsUnit (q b) := Iff.rfl

/-- The left descent 1-cocycle `l_A^B` of a factorization `(A, B)` maps `B` to `1`, hence belongs
to `unitDescentCocycleSet A B`. -/
theorem leftDescentCocycle_mem_unitDescentCocycleSet {A B : Submonoid M}
    (hAB : IsFactorization A B) :
    leftDescentCocycle hAB ∈ unitDescentCocycleSet A B := by
  intro b
  have hb : leftFactor hAB (b : M) = 1 := by simpa using leftFactor_mul_apply hAB (1 : A) b
  rw [leftDescentCocycle_apply, hb]
  exact isUnit_one

/-- Given a factorization `(A, B)` of `M`, view `unitDescentCocycleSet A B` as a pointed type
with base point `leftDescentCocycle hAB`. -/
noncomputable def unitDescentCocyclePointed {A B : Submonoid M}
    (hAB : IsFactorization A B) : Pointed :=
  Pointed.of (⟨leftDescentCocycle hAB, leftDescentCocycle_mem_unitDescentCocycleSet hAB⟩ :
    unitDescentCocycleSet A B)

@[simp]
theorem unitDescentCocyclePointed_point {A B : Submonoid M} (hAB : IsFactorization A B) :
    (unitDescentCocyclePointed hAB).point =
      (⟨leftDescentCocycle hAB, leftDescentCocycle_mem_unitDescentCocycleSet hAB⟩ :
        unitDescentCocycleSet A B) := rfl

/-- The restriction of the descent cohomology equivalence relation to
`unitDescentCocycleSet A B`. -/
def unitDescentCohomologySetoid (A B : Submonoid M) : Setoid (unitDescentCocycleSet A B) :=
  Setoid.comap Subtype.val (leftDescentCohomologySetoid A)

/-- Two elements of `unitDescentCocycleSet A B` are equivalent in `unitDescentCohomologySetoid`
if and only if their underlying left descent 1-cocycles are equivalent under `Aˣ`. -/
theorem unitDescentCohomologySetoid_iff {A B : Submonoid M} {q₁ q₂ : unitDescentCocycleSet A B} :
    (unitDescentCohomologySetoid A B).r q₁ q₂ ↔ (leftDescentCohomologySetoid A).r q₁.1 q₂.1 :=
  Iff.rfl

/-- The set `D_l^{u,B}(M, A)` of equivalence classes of unit-valued left descent 1-cocycles in
`unitDescentCocycleSet A B`. -/
def UnitDescentCohomology (A B : Submonoid M) : Type _ :=
  Quotient (unitDescentCohomologySetoid A B)

/-- The canonical map from `UnitDescentCohomology A B` to `LeftDescentCohomology A`. -/
def unitDescentCohomologyIncl (A B : Submonoid M) :
    UnitDescentCohomology A B → LeftDescentCohomology A :=
  Quotient.map Subtype.val fun _ _ h ↦ h

@[simp]
theorem unitDescentCohomologyIncl_mk {A B : Submonoid M} (q : unitDescentCocycleSet A B) :
    unitDescentCohomologyIncl A B (Quotient.mk (unitDescentCohomologySetoid A B) q) =
      Quotient.mk (leftDescentCohomologySetoid A) q.1 := rfl

/-- `UnitDescentCohomology A B` embeds injectively into `LeftDescentCohomology A`. -/
theorem unitDescentCohomologyIncl_injective (A B : Submonoid M) :
    Function.Injective (unitDescentCohomologyIncl A B) := fun x y ↦
  Quotient.inductionOn₂ x y fun q₁ q₂ hxy ↦ by
    rw [unitDescentCohomologyIncl_mk, unitDescentCohomologyIncl_mk] at hxy
    have hr : (leftDescentCohomologySetoid A).r q₁.1 q₂.1 := Quotient.exact hxy
    exact Quotient.sound hr

/-- Given a factorization `(A, B)` of `M`, view `UnitDescentCohomology A B` as a pointed type with
base point the class of `leftDescentCocycle hAB`. -/
noncomputable def unitDescentCohomologyPointed {A B : Submonoid M}
    (hAB : IsFactorization A B) : Pointed :=
  Pointed.of (Quotient.mk (unitDescentCohomologySetoid A B)
    ⟨leftDescentCocycle hAB, leftDescentCocycle_mem_unitDescentCocycleSet hAB⟩ :
      UnitDescentCohomology A B)

@[simp]
theorem unitDescentCohomologyPointed_point {A B : Submonoid M} (hAB : IsFactorization A B) :
    (unitDescentCohomologyPointed hAB).point =
      Quotient.mk (unitDescentCohomologySetoid A B)
        ⟨leftDescentCocycle hAB, leftDescentCocycle_mem_unitDescentCocycleSet hAB⟩ := rfl

/-- If `(A, q.kerSubmonoid)` is a factorization of `M`, then its associated left descent 1-cocycle
coincides with `q`. -/
theorem leftDescentCocycle_kerSubmonoid {A : Submonoid M} {q : LeftDescentCocycle A}
    (hq : IsFactorization A q.kerSubmonoid) :
    leftDescentCocycle hq = q :=
  LeftDescentCocycle.ext fun m ↦ by
    have hk : q (rightFactor hq m : M) = 1 := (rightFactor hq m).2
    calc leftDescentCocycle hq m = leftFactor hq m * q (rightFactor hq m : M) := by
          rw [hk, mul_one]; rfl
      _ = q ((leftFactor hq m : M) * (rightFactor hq m : M)) := (q.map_mul_left _ _).symm
      _ = q m := by rw [leftFactor_mul_rightFactor]

/-- For a factorization `(A, B)` of `M`, if `q ∈ unitDescentCocycleSet A B`, then
`(A, q.kerSubmonoid)` is a monoid factorization of `M`. -/
theorem isFactorization_kerSubmonoid_of_mem_unitDescentCocycleSet {A B : Submonoid M}
    (hAB : IsFactorization A B) {q : LeftDescentCocycle A}
    (hq : q ∈ unitDescentCocycleSet A B) :
    IsFactorization A q.kerSubmonoid := by
  have hker_rel : ∀ k : q.kerSubmonoid,
      leftFactor hAB (k : M) * q (rightFactor hAB (k : M) : M) = 1 := fun k ↦ by
    rw [← q.map_mul_left, leftFactor_mul_rightFactor]
    exact k.2
  constructor
  · rintro ⟨a₁, k₁⟩ ⟨a₂, k₂⟩ hmul
    change (a₁ : M) * (k₁ : M) = (a₂ : M) * (k₂ : M) at hmul
    have ha : a₁ = a₂ := by
      calc a₁ = q ((a₁ : M) * (k₁ : M)) := by rw [q.map_mul_left, k₁.2, mul_one]
        _ = q ((a₂ : M) * (k₂ : M)) := by rw [hmul]
        _ = a₂ := by rw [q.map_mul_left, k₂.2, mul_one]
    subst ha
    have hAB_eq : (a₁ * leftFactor hAB (k₁ : M), rightFactor hAB (k₁ : M)) =
        (a₁ * leftFactor hAB (k₂ : M), rightFactor hAB (k₂ : M)) := by
      apply hAB.1
      change ((a₁ * leftFactor hAB (k₁ : M) : A) : M) * (rightFactor hAB (k₁ : M) : M) =
        ((a₁ * leftFactor hAB (k₂ : M) : A) : M) * (rightFactor hAB (k₂ : M) : M)
      simp only [Submonoid.coe_mul, mul_assoc, leftFactor_mul_rightFactor]
      exact hmul
    have hr : rightFactor hAB (k₁ : M) = rightFactor hAB (k₂ : M) := (Prod.mk.inj hAB_eq).2
    have hl : leftFactor hAB (k₁ : M) = leftFactor hAB (k₂ : M) := by
      apply (hq (rightFactor hAB (k₁ : M))).mul_right_cancel
      rw [hker_rel k₁, hr, hker_rel k₂]
    exact Prod.ext rfl (Subtype.ext <| by
      rw [← leftFactor_mul_rightFactor hAB (k₁ : M), hl, hr, leftFactor_mul_rightFactor])
  · intro m
    set b : B := rightFactor hAB m
    set u : Aˣ := (hq b).unit
    have hu : (u : A) = q (b : M) := (hq b).unit_spec
    let g : Mˣ := Units.map A.subtype u
    have hk_mem : ((g⁻¹ : Mˣ) : M) * (b : M) ∈ q.kerSubmonoid := by
      change q ((((u⁻¹ : Aˣ) : A) : M) * (b : M)) = 1
      rw [q.map_mul_left (u⁻¹ : Aˣ) (b : M), ← hu, Units.inv_mul]
    refine ⟨(q m, ⟨((g⁻¹ : Mˣ) : M) * (b : M), hk_mem⟩), ?_⟩
    have hqm : q m = leftFactor hAB m * (u : A) := by
      rw [hu, ← q.map_mul_left, leftFactor_mul_rightFactor]
    change (q m : M) * (((g⁻¹ : Mˣ) : M) * (b : M)) = m
    rw [hqm, Submonoid.coe_mul, mul_assoc, ← mul_assoc ((u : A) : M)]
    change (leftFactor hAB m : M) * ((g : M) * ((g⁻¹ : Mˣ) : M) * (b : M)) = m
    rw [g.mul_inv, one_mul, leftFactor_mul_rightFactor]

/-- For factorizations `(A, B)` and `(A, C)` of `M`, the left descent 1-cocycle `l_A^C` takes unit
values on `B`, hence lies in `unitDescentCocycleSet A B`. -/
theorem leftDescentCocycle_mem_unitDescentCocycleSet_of_isFactorization {A B C : Submonoid M}
    (hAB : IsFactorization A B) (hAC : IsFactorization A C) :
    leftDescentCocycle hAC ∈ unitDescentCocycleSet A B := by
  intro b
  set a₁ : A := leftFactor hAC (b : M); set c : C := rightFactor hAC (b : M)
  set a₂ : A := leftFactor hAB (c : M); set b' : B := rightFactor hAB (c : M)
  have h1 : (a₁ * a₂, b') = ((1 : A), b) := hAB.1 (by
    change ((a₁ * a₂ : A) : M) * (b' : M) = ((1 : A) : M) * (b : M)
    rw [Submonoid.coe_mul, mul_assoc, leftFactor_mul_rightFactor hAB (c : M),
      leftFactor_mul_rightFactor hAC (b : M), OneMemClass.coe_one, one_mul])
  have h2 : (a₂ * a₁, c) = ((1 : A), c) := hAC.1 (by
    change ((a₂ * a₁ : A) : M) * (c : M) = ((1 : A) : M) * (c : M)
    rw [Submonoid.coe_mul, mul_assoc, leftFactor_mul_rightFactor hAC (b : M),
      ← (Prod.mk.inj h1).2, leftFactor_mul_rightFactor hAB (c : M),
      OneMemClass.coe_one, one_mul])
  exact ⟨⟨a₁, a₂, congrArg Prod.fst h1, congrArg Prod.fst h2⟩, rfl⟩

/-- Given a factorization `(A, B)` of `M`, a left descent 1-cocycle `q : LeftDescentCocycle A`
belongs to `unitDescentCocycleSet A B` if and only if `(A, q.kerSubmonoid)` is a factorization
of `M`. -/
theorem mem_unitDescentCocycleSet_iff_isFactorization_kerSubmonoid {A B : Submonoid M}
    (hAB : IsFactorization A B) {q : LeftDescentCocycle A} :
    q ∈ unitDescentCocycleSet A B ↔ IsFactorization A q.kerSubmonoid :=
  ⟨isFactorization_kerSubmonoid_of_mem_unitDescentCocycleSet hAB, fun hq ↦ by
    rw [← leftDescentCocycle_kerSubmonoid hq]
    exact leftDescentCocycle_mem_unitDescentCocycleSet_of_isFactorization hAB hq⟩

/-- For a monoid factorization `(A, B)` of `M`, the map `q ↦ q.kerSubmonoid` defines a bijection
`unitDescentCocycleSet A B ≃ facOver A`, with inverse `C ↦ l_A^C`. -/
noncomputable def unitDescentCocycleEquivFacOver {A B : Submonoid M}
    (hAB : IsFactorization A B) :
    unitDescentCocycleSet A B ≃ facOver A where
  toFun q := ⟨q.1.kerSubmonoid, isFactorization_kerSubmonoid_of_mem_unitDescentCocycleSet hAB q.2⟩
  invFun C := ⟨leftDescentCocycle C.2,
    leftDescentCocycle_mem_unitDescentCocycleSet_of_isFactorization hAB C.2⟩
  left_inv _ := Subtype.ext (leftDescentCocycle_kerSubmonoid _)
  right_inv C := Subtype.ext (SetLike.coe_injective (mapKer_leftFactor C.2))

@[simp]
theorem unitDescentCocycleEquivFacOver_apply {A B : Submonoid M} (hAB : IsFactorization A B)
    (q : unitDescentCocycleSet A B) :
    (unitDescentCocycleEquivFacOver hAB q : Submonoid M) = q.1.kerSubmonoid := rfl

@[simp]
theorem unitDescentCocycleEquivFacOver_symm_apply {A B : Submonoid M} (hAB : IsFactorization A B)
    (C : facOver A) :
    ((unitDescentCocycleEquivFacOver hAB).symm C : LeftDescentCocycle A) =
      leftDescentCocycle C.2 := rfl

/-- The bijection `unitDescentCocycleEquivFacOver hAB` sends the base point `l_A^B` to `B`. -/
@[simp]
theorem unitDescentCocycleEquivFacOver_basepoint {A B : Submonoid M} (hAB : IsFactorization A B) :
    unitDescentCocycleEquivFacOver hAB
      ⟨leftDescentCocycle hAB, leftDescentCocycle_mem_unitDescentCocycleSet hAB⟩ =
        ⟨B, hAB⟩ :=
  Subtype.ext (SetLike.coe_injective (mapKer_leftFactor hAB))

/-- For a monoid factorization `(A, B)` of `M`, the map `q ↦ q.kerSubmonoid` yields an isomorphism
of pointed types `unitDescentCocyclePointed hAB ≅ facOverPointed hAB`. -/
noncomputable def unitDescentCocyclePointedIsoFacOver {A B : Submonoid M}
    (hAB : IsFactorization A B) :
    unitDescentCocyclePointed hAB ≅ facOverPointed hAB :=
  Pointed.Iso.mk (unitDescentCocycleEquivFacOver hAB)
    (unitDescentCocycleEquivFacOver_basepoint hAB)

@[simp]
theorem unitDescentCocyclePointedIsoFacOver_hom_toFun {A B : Submonoid M}
    (hAB : IsFactorization A B) :
    (unitDescentCocyclePointedIsoFacOver hAB).hom.toFun = unitDescentCocycleEquivFacOver hAB := rfl

@[simp]
theorem unitDescentCocyclePointedIsoFacOver_inv_toFun {A B : Submonoid M}
    (hAB : IsFactorization A B) :
    (unitDescentCocyclePointedIsoFacOver hAB).inv.toFun =
      (unitDescentCocycleEquivFacOver hAB).symm := rfl

end UnitDescent

section ConjugationAndGroupoids

variable {M : Type*} [Monoid M]

/-- The conjugate `u B u⁻¹` of a submonoid `B ≤ M` by a unit `u : Aˣ` of a submonoid `A ≤ M`. -/
def conjugateSubmonoid {A : Submonoid M} (u : Aˣ) (B : Submonoid M) : Submonoid M where
  carrier := { m | ∃ b ∈ B, m = ((u : A) : M) * b * (((u⁻¹ : Aˣ) : A) : M) }
  one_mem' := ⟨1, B.one_mem, by rw [mul_one]; exact (congrArg Subtype.val u.mul_inv).symm⟩
  mul_mem' := by
    rintro m₁ m₂ ⟨b₁, hb₁, rfl⟩ ⟨b₂, hb₂, rfl⟩
    let g : Mˣ := Units.map A.subtype u
    exact ⟨b₁ * b₂, B.mul_mem hb₁ hb₂, by
      change (g : M) * b₁ * ((g⁻¹ : Mˣ) : M) * ((g : M) * b₂ * ((g⁻¹ : Mˣ) : M)) =
        (g : M) * (b₁ * b₂) * ((g⁻¹ : Mˣ) : M)
      simp only [mul_assoc, Units.inv_mul_cancel_left]⟩

/-- An element `m` belongs to `conjugateSubmonoid u B` iff `u⁻¹ * m * u ∈ B`. -/
@[simp]
theorem mem_conjugateSubmonoid_iff {A : Submonoid M} (u : Aˣ) {B : Submonoid M} {m : M} :
    m ∈ conjugateSubmonoid u B ↔ (((u⁻¹ : Aˣ) : A) : M) * m * ((u : A) : M) ∈ B := by
  let g : Mˣ := Units.map A.subtype u
  change (∃ b ∈ B, m = (g : M) * b * ((g⁻¹ : Mˣ) : M)) ↔ ((g⁻¹ : Mˣ) : M) * m * (g : M) ∈ B
  constructor
  · rintro ⟨b, hb, rfl⟩
    simpa only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one] using hb
  · intro hm
    exact ⟨((g⁻¹ : Mˣ) : M) * m * (g : M), hm, by
      simp only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]⟩

/-- The underlying carrier of `conjugateSubmonoid u B` is the image of `B` under conjugation by
`u`. -/
theorem coe_conjugateSubmonoid {A : Submonoid M} (u : Aˣ) (B : Submonoid M) :
    (conjugateSubmonoid u B : Set M) =
      (fun b ↦ ((u : A) : M) * b * (((u⁻¹ : Aˣ) : A) : M)) '' (B : Set M) := by
  ext m
  simp only [SetLike.mem_coe, Set.mem_image]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm

@[simp]
theorem conjugateSubmonoid_one {A : Submonoid M} (B : Submonoid M) :
    conjugateSubmonoid (1 : Aˣ) B = B := by
  ext m
  simp

/-- Conjugating a submonoid by `u₁ * u₂` coincides with conjugating first by `u₂` and then by
`u₁`. -/
theorem conjugateSubmonoid_mul {A : Submonoid M} (u₁ u₂ : Aˣ) (B : Submonoid M) :
    conjugateSubmonoid (u₁ * u₂) B = conjugateSubmonoid u₁ (conjugateSubmonoid u₂ B) := by
  ext m
  simp only [mem_conjugateSubmonoid_iff, mul_inv_rev, Units.val_mul, Submonoid.coe_mul, mul_assoc]

/-- Two subsets `X` and `Y` of `M` are `A`-conjugate if `X = u Y u⁻¹` for some `u : Aˣ`. -/
def IsAConjugate (A : Submonoid M) (X Y : Set M) : Prop :=
  ∃ u : Aˣ, X = (fun y ↦ ((u : A) : M) * y * (((u⁻¹ : Aˣ) : A) : M)) '' Y

/-- Definitional characterization of `IsAConjugate`. -/
theorem isAConjugate_iff {A : Submonoid M} {X Y : Set M} :
    IsAConjugate A X Y ↔
      ∃ u : Aˣ, X = (fun y ↦ ((u : A) : M) * y * (((u⁻¹ : Aˣ) : A) : M)) '' Y := Iff.rfl

/-- Every subset of `M` is `A`-conjugate to itself. -/
theorem isAConjugate_refl (A : Submonoid M) (X : Set M) : IsAConjugate A X X :=
  ⟨1, by simp⟩

/-- `A`-conjugacy of subsets is symmetric. -/
theorem isAConjugate_symm {A : Submonoid M} {X Y : Set M} (h : IsAConjugate A X Y) :
    IsAConjugate A Y X := by
  rcases h with ⟨u, rfl⟩
  let g : Mˣ := Units.map A.subtype u
  refine ⟨u⁻¹, ?_⟩
  rw [← Set.image_comp]
  have hcomp : (fun y ↦ (((u⁻¹ : Aˣ) : A) : M) * y * ((u : A) : M)) ∘
      (fun y ↦ ((u : A) : M) * y * (((u⁻¹ : Aˣ) : A) : M)) = id := funext fun y ↦ by
    change ((g⁻¹ : Mˣ) : M) * ((g : M) * y * ((g⁻¹ : Mˣ) : M)) * (g : M) = y
    simp only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
  simp only [inv_inv, hcomp, Set.image_id]

/-- `A`-conjugacy of subsets is transitive. -/
theorem isAConjugate_trans {A : Submonoid M} {X Y Z : Set M}
    (hXY : IsAConjugate A X Y) (hYZ : IsAConjugate A Y Z) :
    IsAConjugate A X Z := by
  rcases hXY with ⟨u₁, rfl⟩
  rcases hYZ with ⟨u₂, rfl⟩
  refine ⟨u₁ * u₂, ?_⟩
  rw [← Set.image_comp]
  congr 1
  funext z
  simp only [Function.comp_apply, mul_inv_rev, Units.val_mul, Submonoid.coe_mul, mul_assoc]

/-- Two submonoids `B₁` and `B₂` of `M` are `A`-conjugate iff `B₁ = conjugateSubmonoid u B₂` for
some `u : Aˣ`. -/
theorem isAConjugate_coe_iff_exists_conjugateSubmonoid {A B₁ B₂ : Submonoid M} :
    IsAConjugate A (B₁ : Set M) (B₂ : Set M) ↔ ∃ u : Aˣ, B₁ = conjugateSubmonoid u B₂ :=
  exists_congr fun u ↦ by rw [← coe_conjugateSubmonoid u B₂, SetLike.coe_set_eq]

/-- If `(A, B)` is a monoid factorization of `M` and `u : Aˣ`, then `(A, conjugateSubmonoid u B)`
is also a monoid factorization of `M`. -/
theorem isFactorization_conjugateSubmonoid {A B : Submonoid M} (hAB : IsFactorization A B)
    (u : Aˣ) : IsFactorization A (conjugateSubmonoid u B) := by
  let g : Mˣ := Units.map A.subtype u
  constructor
  · rintro ⟨a₁, b₁'⟩ ⟨a₂, b₂'⟩ hmul
    change (a₁ : M) * (b₁' : M) = (a₂ : M) * (b₂' : M) at hmul
    let b₁ : B := ⟨_, (mem_conjugateSubmonoid_iff u).mp b₁'.2⟩
    let b₂ : B := ⟨_, (mem_conjugateSubmonoid_iff u).mp b₂'.2⟩
    have hAB_eq : (a₁ * (u : A), b₁) = (a₂ * (u : A), b₂) := by
      apply hAB.1
      change (a₁ : M) * (g : M) * (((g⁻¹ : Mˣ) : M) * (b₁' : M) * (g : M)) =
        (a₂ : M) * (g : M) * (((g⁻¹ : Mˣ) : M) * (b₂' : M) * (g : M))
      simp only [mul_assoc, Units.mul_inv_cancel_left]
      rw [← mul_assoc, ← mul_assoc, hmul]
    have ha : a₁ = a₂ := u.isUnit.mul_right_cancel (congrArg Prod.fst hAB_eq)
    have hb : (b₁' : M) = (b₂' : M) := by
      have hb' : ((g⁻¹ : Mˣ) : M) * (b₁' : M) * (g : M) = ((g⁻¹ : Mˣ) : M) * (b₂' : M) * (g : M) :=
        congrArg (fun p : A × B ↦ (p.2 : M)) hAB_eq
      exact g.isUnit.mul_right_cancel (g⁻¹.isUnit.mul_left_cancel (by simpa [mul_assoc] using hb'))
    exact Prod.ext ha (Subtype.ext hb)
  · intro m
    set a₁ : A := leftFactor hAB (m * (g : M))
    set b : B := rightFactor hAB (m * (g : M))
    refine ⟨(a₁ * ((u⁻¹ : Aˣ) : A), ⟨(g : M) * (b : M) * ((g⁻¹ : Mˣ) : M), ⟨b, b.2, rfl⟩⟩), ?_⟩
    change (a₁ : M) * ((g⁻¹ : Mˣ) : M) * ((g : M) * (b : M) * ((g⁻¹ : Mˣ) : M)) = m
    calc (a₁ : M) * ((g⁻¹ : Mˣ) : M) * ((g : M) * (b : M) * ((g⁻¹ : Mˣ) : M))
        = ((a₁ : M) * (b : M)) * ((g⁻¹ : Mˣ) : M) := by
          simp only [mul_assoc, Units.inv_mul_cancel_left]
      _ = m * (g : M) * ((g⁻¹ : Mˣ) : M) := by rw [leftFactor_mul_rightFactor]
      _ = m := by rw [mul_assoc, g.mul_inv, mul_one]

/-- If `(A, B)` is a monoid factorization of `M` and `B'` is an `A`-conjugate submonoid of `B`,
then `(A, B')` is also a monoid factorization of `M`. -/
theorem isFactorization_of_isAConjugate {A B B' : Submonoid M} (hAB : IsFactorization A B)
    (hconj : IsAConjugate A (B' : Set M) (B : Set M)) : IsFactorization A B' := by
  obtain ⟨u, rfl⟩ := isAConjugate_coe_iff_exists_conjugateSubmonoid.mp hconj
  exact isFactorization_conjugateSubmonoid hAB u

/-- Scalar conjugation action of `Aˣ` on `facOver A` given by `u • B = u B u⁻¹`. -/
instance instSMulUnitsFacOver {A : Submonoid M} : SMul Aˣ (facOver A) where
  smul u B := ⟨conjugateSubmonoid u B.1, isFactorization_conjugateSubmonoid B.2 u⟩

@[simp]
theorem coe_smul_facOver {A : Submonoid M} (u : Aˣ) (B : facOver A) :
    ((u • B : facOver A) : Submonoid M) = conjugateSubmonoid u B.1 := rfl

/-- Conjugation by `Aˣ` defines a left group action on `facOver A`. -/
instance instMulActionUnitsFacOver {A : Submonoid M} : MulAction Aˣ (facOver A) where
  one_smul B := Subtype.ext (conjugateSubmonoid_one B.1)
  mul_smul u₁ u₂ B := Subtype.ext (conjugateSubmonoid_mul u₁ u₂ B.1)

/-- For any left descent 1-cocycle `q : LeftDescentCocycle A` and any unit `u : Aˣ`, the kernel
of `u • q` is the `u`-conjugate of `q.kerSubmonoid`. -/
theorem kerSubmonoid_smul {A : Submonoid M} (u : Aˣ) (q : LeftDescentCocycle A) :
    (u • q).kerSubmonoid = conjugateSubmonoid u q.kerSubmonoid := by
  ext m
  rw [LeftDescentCocycle.mem_kerSubmonoid_iff, leftDescentCocycle_smul_apply,
    mem_conjugateSubmonoid_iff, LeftDescentCocycle.mem_kerSubmonoid_iff, mul_assoc,
    q.map_mul_left (u⁻¹ : Aˣ)]
  exact ⟨fun h ↦ by
      have h1 : q (m * ((u : A) : M)) = (u : A) := by
        simpa [mul_assoc] using congrArg (· * (u : A)) h
      rw [h1, Units.inv_mul],
    fun h ↦ by
      have h1 : q (m * ((u : A) : M)) = (u : A) := by
        simpa [mul_assoc] using congrArg ((u : A) * ·) h
      rw [h1, Units.mul_inv]⟩

/-- Given a factorization `(A, B)` of `M`, the left action of `Aˣ` on `LeftDescentCocycle A`
preserves `unitDescentCocycleSet A B`. -/
theorem smul_mem_unitDescentCocycleSet {A B : Submonoid M} (hAB : IsFactorization A B) (u : Aˣ)
    {q : LeftDescentCocycle A} (hq : q ∈ unitDescentCocycleSet A B) :
    u • q ∈ unitDescentCocycleSet A B := by
  rw [mem_unitDescentCocycleSet_iff_isFactorization_kerSubmonoid hAB] at hq ⊢
  rw [kerSubmonoid_smul]
  exact isFactorization_conjugateSubmonoid hq u

/-- Given a factorization `(A, B)` of `M`, `unitDescentCocycleSet A B` packaged as a `SubMulAction`
for the left action of `Aˣ` on `LeftDescentCocycle A`. -/
def unitDescentSubMulAction {A B : Submonoid M} (hAB : IsFactorization A B) :
    SubMulAction Aˣ (LeftDescentCocycle A) where
  carrier := unitDescentCocycleSet A B
  smul_mem' u _ hq := smul_mem_unitDescentCocycleSet hAB u hq

@[simp]
theorem coe_unitDescentSubMulAction {A B : Submonoid M} (hAB : IsFactorization A B) :
    (unitDescentSubMulAction hAB : Set (LeftDescentCocycle A)) = unitDescentCocycleSet A B := rfl

@[simp]
theorem mem_unitDescentSubMulAction_iff {A B : Submonoid M} (hAB : IsFactorization A B)
    {q : LeftDescentCocycle A} :
    q ∈ unitDescentSubMulAction hAB ↔ q ∈ unitDescentCocycleSet A B := Iff.rfl

/-- Two complements `B₁, B₂ ∈ facOver A` are conjugate in `M` (by a unit of `M`) if and only if
they are `A`-conjugate (by a unit of `A`). -/
theorem isAConjugate_iff_isMConjugate_of_isFactorization {A B₁ B₂ : Submonoid M}
    (h₁ : IsFactorization A B₁) (h₂ : IsFactorization A B₂) :
    IsAConjugate A (B₂ : Set M) (B₁ : Set M) ↔
      ∃ g : Mˣ, (B₂ : Set M) = (fun y ↦ (g : M) * y * ((g⁻¹ : Mˣ) : M)) '' (B₁ : Set M) := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨Units.map A.subtype u, by
      simpa only [Units.coe_map, MonoidHom.coe_ofClass, Submonoid.coe_subtype, Units.coe_map_inv]
        using hu⟩
  · rintro ⟨g, hB⟩
    set a₁ : A := leftFactor h₁ (g : M); set b₁ : B₁ := rightFactor h₁ (g : M)
    set a' : A := leftFactor h₂ ((g⁻¹ : Mˣ) : M); set b₂ : B₂ := rightFactor h₂ ((g⁻¹ : Mˣ) : M)
    have hb₂_mem : (b₂ : M) ∈ (B₂ : Set M) := b₂.2
    rw [hB] at hb₂_mem
    obtain ⟨b₁'m, hb₁'m, hb₂_eq⟩ := hb₂_mem
    dsimp only at hb₂_eq
    let b₁' : B₁ := ⟨b₁'m, hb₁'m⟩
    have hagb : (a' : M) * (g : M) * (b₁' : M) = 1 := by
      calc (a' : M) * (g : M) * (b₁' : M)
          = (a' : M) * ((g : M) * (b₁' : M) * ((g⁻¹ : Mˣ) : M)) * (g : M) := by
            simp only [mul_assoc, Units.inv_mul, mul_one]
        _ = 1 := by rw [hb₂_eq, leftFactor_mul_rightFactor h₂, g.inv_mul]
    have h1_pair : (a' * a₁, b₁ * b₁') = ((1 : A), (1 : B₁)) := h₁.1 (by
      change ((a' * a₁ : A) : M) * ((b₁ * b₁' : B₁) : M) = ((1 : A) : M) * ((1 : B₁) : M)
      rw [Submonoid.coe_mul, Submonoid.coe_mul, mul_assoc, ← mul_assoc (a₁ : M),
        leftFactor_mul_rightFactor h₁, ← mul_assoc, hagb, OneMemClass.coe_one, OneMemClass.coe_one,
        mul_one])
    have hb₁b₁'_M : (b₁ : M) * (b₁' : M) = 1 := congrArg Subtype.val (congrArg Prod.snd h1_pair)
    have h2_pair : (a₁ * a', b₂) = ((1 : A), b₂) := h₂.1 (by
      change ((a₁ * a' : A) : M) * (b₂ : M) = ((1 : A) : M) * (b₂ : M)
      calc ((a₁ * a' : A) : M) * (b₂ : M) = (a₁ : M) * ((g⁻¹ : Mˣ) : M) := by
            rw [Submonoid.coe_mul, mul_assoc, leftFactor_mul_rightFactor h₂]
        _ = (a₁ : M) * ((b₁ : M) * (b₁' : M)) * ((g⁻¹ : Mˣ) : M) := by rw [hb₁b₁'_M, mul_one]
        _ = ((1 : A) : M) * (b₂ : M) := by
            rw [← mul_assoc (a₁ : M), leftFactor_mul_rightFactor h₁, hb₂_eq, OneMemClass.coe_one,
              one_mul])
    have ha₁a'_M : (a₁ : M) * (a' : M) = 1 := congrArg Subtype.val (congrArg Prod.fst h2_pair)
    have hgb₁' : (g : M) * (b₁' : M) = (a₁ : M) := by
      calc (g : M) * (b₁' : M) = (a₁ : M) * ((a' : M) * (g : M) * (b₁' : M)) := by
            simp only [← mul_assoc, ha₁a'_M, one_mul]
        _ = (a₁ : M) := by rw [hagb, mul_one]
    have hginv : ((g⁻¹ : Mˣ) : M) = (b₁' : M) * (a' : M) := g.isUnit.mul_left_cancel (by
      rw [g.mul_inv, ← mul_assoc, hgb₁', ha₁a'_M])
    have hg_eq : (g : M) = (a₁ : M) * (b₁ : M) := (leftFactor_mul_rightFactor h₁ (g : M)).symm
    refine ⟨⟨a₁, a', congrArg Prod.fst h2_pair, congrArg Prod.fst h1_pair⟩, ?_⟩
    rw [hB]; ext m; simp only [Set.mem_image, SetLike.mem_coe]
    exact ⟨fun ⟨y, hy, hmy⟩ ↦ ⟨(b₁ : M) * y * (b₁' : M), B₁.mul_mem (B₁.mul_mem b₁.2 hy) b₁'.2,
        by change (a₁ : M) * ((b₁ : M) * y * (b₁' : M)) * (a' : M) = m
           rw [← hmy, hg_eq, hginv]; simp only [mul_assoc]⟩,
      fun ⟨y, hy, hmy⟩ ↦ ⟨(b₁' : M) * y * (b₁ : M), B₁.mul_mem (B₁.mul_mem b₁'.2 hy) b₁.2, by
        rw [← hmy, hg_eq, hginv]
        change (a₁ : M) * (b₁ : M) * ((b₁' : M) * y * (b₁ : M)) * ((b₁' : M) * (a' : M)) =
          (a₁ : M) * y * (a' : M)
        simp only [mul_assoc, ← mul_assoc (b₁ : M) (b₁' : M), hb₁b₁'_M, one_mul]⟩⟩

/-- Two unit-valued descent 1-cocycles in `unitDescentCocycleSet A B` are equivalent under `Aˣ`
if and only if their kernels are `A`-conjugate in `M`. -/
theorem leftDescentCohomologySetoid_iff_isAConjugate {A B : Submonoid M}
    (hAB : IsFactorization A B) {q₁ q₂ : LeftDescentCocycle A}
    (hq₁ : q₁ ∈ unitDescentCocycleSet A B) (hq₂ : q₂ ∈ unitDescentCocycleSet A B) :
    (leftDescentCohomologySetoid A).r q₁ q₂ ↔
      IsAConjugate A (q₁.kerSubmonoid : Set M) (q₂.kerSubmonoid : Set M) := by
  rw [isAConjugate_coe_iff_exists_conjugateSubmonoid]
  change q₁ ∈ MulAction.orbit Aˣ q₂ ↔ _
  simp only [MulAction.mem_orbit_iff]
  refine exists_congr fun u ↦ ⟨fun h ↦ h ▸ kerSubmonoid_smul u q₂, fun hker ↦ ?_⟩
  have hsmul : u • q₂ ∈ unitDescentCocycleSet A B := smul_mem_unitDescentCocycleSet hAB u hq₂
  have heq : unitDescentCocycleEquivFacOver hAB ⟨u • q₂, hsmul⟩ =
      unitDescentCocycleEquivFacOver hAB ⟨q₁, hq₁⟩ :=
    Subtype.ext (by change (u • q₂).kerSubmonoid = q₁.kerSubmonoid; rw [kerSubmonoid_smul, hker])
  exact congrArg Subtype.val ((unitDescentCocycleEquivFacOver hAB).injective heq)

/-- Two unit-valued descent 1-cocycles in `unitDescentCocycleSet A B` are equivalent under `Aˣ`
if and only if their kernels are conjugate in `M` by a unit of `M`. -/
theorem leftDescentCohomologySetoid_iff_isConjugate {A B : Submonoid M}
    (hAB : IsFactorization A B) {q₁ q₂ : LeftDescentCocycle A}
    (hq₁ : q₁ ∈ unitDescentCocycleSet A B) (hq₂ : q₂ ∈ unitDescentCocycleSet A B) :
    (leftDescentCohomologySetoid A).r q₁ q₂ ↔
      ∃ g : Mˣ, (q₁.kerSubmonoid : Set M) =
        (fun y ↦ (g : M) * y * ((g⁻¹ : Mˣ) : M)) '' (q₂.kerSubmonoid : Set M) :=
  (leftDescentCohomologySetoid_iff_isAConjugate hAB hq₁ hq₂).trans
    (isAConjugate_iff_isMConjugate_of_isFactorization
      (isFactorization_kerSubmonoid_of_mem_unitDescentCocycleSet hAB hq₂)
      (isFactorization_kerSubmonoid_of_mem_unitDescentCocycleSet hAB hq₁))

/-- The `Aˣ`-equivariant forward map `q ↦ q.kerSubmonoid` from `unitDescentSubMulAction hAB` to
`facOver A`. -/
noncomputable def unitDescentToFacOverHom {A B : Submonoid M} (hAB : IsFactorization A B) :
    unitDescentSubMulAction hAB →[Aˣ] facOver A where
  toFun q := ⟨q.1.kerSubmonoid, isFactorization_kerSubmonoid_of_mem_unitDescentCocycleSet hAB q.2⟩
  map_smul' u q := Subtype.ext (kerSubmonoid_smul u q.1)

@[simp]
theorem unitDescentToFacOverHom_apply {A B : Submonoid M} (hAB : IsFactorization A B)
    (q : unitDescentSubMulAction hAB) :
    (unitDescentToFacOverHom hAB q : Submonoid M) = q.1.kerSubmonoid := rfl

/-- The `Aˣ`-equivariant inverse map `C ↦ l_A^C` from `facOver A` to
`unitDescentSubMulAction hAB`. -/
noncomputable def facOverToUnitDescentHom {A B : Submonoid M} (hAB : IsFactorization A B) :
    facOver A →[Aˣ] unitDescentSubMulAction hAB where
  toFun C := ⟨leftDescentCocycle C.2,
    leftDescentCocycle_mem_unitDescentCocycleSet_of_isFactorization hAB C.2⟩
  map_smul' u C := by
    apply Subtype.ext
    have h1 : (leftDescentCocycle (u • C).2).kerSubmonoid = conjugateSubmonoid u C.1 :=
      SetLike.coe_injective (mapKer_leftFactor (u • C).2)
    have h2 : (u • leftDescentCocycle C.2).kerSubmonoid = conjugateSubmonoid u C.1 := by
      rw [kerSubmonoid_smul]
      congr 1
      exact SetLike.coe_injective (mapKer_leftFactor C.2)
    have heq : unitDescentCocycleEquivFacOver hAB
        ⟨leftDescentCocycle (u • C).2,
          leftDescentCocycle_mem_unitDescentCocycleSet_of_isFactorization hAB (u • C).2⟩ =
        unitDescentCocycleEquivFacOver hAB
          ⟨u • leftDescentCocycle C.2, smul_mem_unitDescentCocycleSet hAB u
            (leftDescentCocycle_mem_unitDescentCocycleSet_of_isFactorization hAB C.2)⟩ :=
      Subtype.ext (h1.trans h2.symm)
    exact congrArg Subtype.val ((unitDescentCocycleEquivFacOver hAB).injective heq)

@[simp]
theorem facOverToUnitDescentHom_apply {A B : Submonoid M} (hAB : IsFactorization A B)
    (C : facOver A) :
    (facOverToUnitDescentHom hAB C : LeftDescentCocycle A) = leftDescentCocycle C.2 := rfl

/-- For a monoid factorization `(A, B)` of `M`, the map `q ↦ q.kerSubmonoid` induces an
isomorphism of action groupoids in `Grpd`. -/
noncomputable def unitDescentGroupoidIso {A B : Submonoid M} (hAB : IsFactorization A B) :
    Grpd.of (ActionCategory Aˣ (unitDescentSubMulAction hAB)) ≅
      Grpd.of (ActionCategory Aˣ (facOver A)) where
  hom := ActionCategory.map (MonoidHom.id Aˣ) (unitDescentToFacOverHom hAB)
  inv := ActionCategory.map (MonoidHom.id Aˣ) (facOverToUnitDescentHom hAB)
  hom_inv_id := by
    change ActionCategory.map (MonoidHom.id Aˣ) (unitDescentToFacOverHom hAB) ⋙
      ActionCategory.map (MonoidHom.id Aˣ) (facOverToUnitDescentHom hAB) = 𝟭 _
    rw [ActionCategory.map_comp (φ := MonoidHom.id Aˣ) (χ := MonoidHom.id Aˣ),
      show (facOverToUnitDescentHom hAB).comp (unitDescentToFacOverHom hAB) = MulActionHom.id Aˣ
        from by ext _ : 2; exact leftDescentCocycle_kerSubmonoid _,
      ActionCategory.map_id]
  inv_hom_id := by
    change ActionCategory.map (MonoidHom.id Aˣ) (facOverToUnitDescentHom hAB) ⋙
      ActionCategory.map (MonoidHom.id Aˣ) (unitDescentToFacOverHom hAB) = 𝟭 _
    rw [ActionCategory.map_comp (φ := MonoidHom.id Aˣ) (χ := MonoidHom.id Aˣ),
      show (unitDescentToFacOverHom hAB).comp (facOverToUnitDescentHom hAB) = MulActionHom.id Aˣ
        from by ext C : 2; exact SetLike.coe_injective (mapKer_leftFactor C.2),
      ActionCategory.map_id]

@[simp]
theorem unitDescentGroupoidIso_hom_obj {A B : Submonoid M} (hAB : IsFactorization A B)
    (q : unitDescentSubMulAction hAB) :
    (unitDescentGroupoidIso hAB).hom.obj
      (ActionCategory.objEquiv Aˣ (unitDescentSubMulAction hAB) q) =
        ActionCategory.objEquiv Aˣ (facOver A) (unitDescentToFacOverHom hAB q) :=
  ActionCategory.map_obj _ _ _

@[simp]
theorem unitDescentGroupoidIso_inv_obj {A B : Submonoid M} (hAB : IsFactorization A B)
    (C : facOver A) :
    (unitDescentGroupoidIso hAB).inv.obj (ActionCategory.objEquiv Aˣ (facOver A) C) =
      ActionCategory.objEquiv Aˣ (unitDescentSubMulAction hAB)
        (facOverToUnitDescentHom hAB C) :=
  ActionCategory.map_obj _ _ _

@[simp]
theorem unitDescentGroupoidIso_hom_map_hom {A B : Submonoid M} (hAB : IsFactorization A B)
    {x y : ActionCategory Aˣ (unitDescentSubMulAction hAB)} (f : x ⟶ y) :
    ((unitDescentGroupoidIso hAB).hom.map f).hom = f.hom :=
  ActionCategory.map_map_hom _ _ f

@[simp]
theorem unitDescentGroupoidIso_inv_map_hom {A B : Submonoid M} (hAB : IsFactorization A B)
    {x y : ActionCategory Aˣ (facOver A)} (f : x ⟶ y) :
    ((unitDescentGroupoidIso hAB).inv.map f).hom = f.hom :=
  ActionCategory.map_map_hom _ _ f

/-- For a monoid factorization `(A, B)` of `M`, the action groupoid isomorphism induces a bijection
between `UnitDescentCohomology A B` and the isomorphism classes of `ActionCategory Aˣ (facOver A)`.
-/
noncomputable def unitDescentCohomologyEquivIsomorphismClasses {A B : Submonoid M}
    (hAB : IsFactorization A B) :
    UnitDescentCohomology A B ≃ Quotient (isIsomorphicSetoid (ActionCategory Aˣ (facOver A))) :=
  Quotient.congr
    ((unitDescentCocycleEquivFacOver hAB).trans (ActionCategory.objEquiv Aˣ (facOver A)))
    fun q₁ q₂ ↦ by
      change (leftDescentCohomologySetoid A).r q₁.1 q₂.1 ↔
        IsIsomorphic
          (ActionCategory.objEquiv Aˣ (facOver A) (unitDescentCocycleEquivFacOver hAB q₁))
          (ActionCategory.objEquiv Aˣ (facOver A) (unitDescentCocycleEquivFacOver hAB q₂))
      rw [ActionCategory.isIsomorphic_iff_orbitRel,
        leftDescentCohomologySetoid_iff_isAConjugate hAB q₁.2 q₂.2,
        isAConjugate_coe_iff_exists_conjugateSubmonoid]
      change (∃ u : Aˣ, q₁.1.kerSubmonoid = conjugateSubmonoid u q₂.1.kerSubmonoid) ↔
        unitDescentCocycleEquivFacOver hAB q₁ ∈
          MulAction.orbit Aˣ (unitDescentCocycleEquivFacOver hAB q₂)
      simp only [MulAction.mem_orbit_iff, Subtype.ext_iff, coe_smul_facOver,
        unitDescentCocycleEquivFacOver_apply, eq_comm]

@[simp]
theorem unitDescentCohomologyEquivIsomorphismClasses_mk {A B : Submonoid M}
    (hAB : IsFactorization A B) (q : unitDescentCocycleSet A B) :
    unitDescentCohomologyEquivIsomorphismClasses hAB
        (Quotient.mk (unitDescentCohomologySetoid A B) q) =
      Quotient.mk (isIsomorphicSetoid (ActionCategory Aˣ (facOver A)))
        (ActionCategory.objEquiv Aˣ (facOver A) (unitDescentCocycleEquivFacOver hAB q)) := rfl

/-- For a monoid factorization `(A, B)` of `M`, the action groupoid isomorphism induces a bijection
between `UnitDescentCohomology A B` and the connected components
`ConnectedComponents (ActionCategory Aˣ (facOver A))`. -/
noncomputable def unitDescentCohomologyEquivConnectedComponents {A B : Submonoid M}
    (hAB : IsFactorization A B) :
    UnitDescentCohomology A B ≃ ConnectedComponents (ActionCategory Aˣ (facOver A)) :=
  (unitDescentCohomologyEquivIsomorphismClasses hAB).trans
    (Quotient.congr (Equiv.refl _) fun X Y ↦ by
      change IsIsomorphic X Y ↔ Zigzag X Y
      refine ⟨fun ⟨e⟩ ↦ Zigzag.of_hom e.hom, fun h ↦ ?_⟩
      induction h with
      | refl => exact ⟨Iso.refl _⟩
      | tail _ hzag ih =>
        rcases ih with ⟨e₁⟩
        rcases hzag with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
        · exact ⟨e₁.trans ((Groupoid.isoEquivHom _ _).symm f)⟩
        · exact ⟨e₁.trans ((Groupoid.isoEquivHom _ _).symm (Groupoid.inv f))⟩)

@[simp]
theorem unitDescentCohomologyEquivConnectedComponents_mk {A B : Submonoid M}
    (hAB : IsFactorization A B) (q : unitDescentCocycleSet A B) :
    unitDescentCohomologyEquivConnectedComponents hAB
        (Quotient.mk (unitDescentCohomologySetoid A B) q) =
      ConnectedComponents.mk
        (ActionCategory.objEquiv Aˣ (facOver A) (unitDescentCocycleEquivFacOver hAB q)) := rfl

/-- The bijection `unitDescentCohomologyEquivConnectedComponents hAB` agrees on classes with the
map on `ConnectedComponents` induced by `(unitDescentGroupoidIso hAB).hom`. -/
theorem unitDescentCohomologyEquivConnectedComponents_eq_mapConnectedComponents {A B : Submonoid M}
    (hAB : IsFactorization A B) (q : unitDescentSubMulAction hAB) :
    unitDescentCohomologyEquivConnectedComponents hAB
        (Quotient.mk (unitDescentCohomologySetoid A B)
          ⟨q.1, (mem_unitDescentSubMulAction_iff hAB).mp q.2⟩) =
      Functor.mapConnectedComponents
        ((unitDescentGroupoidIso hAB).hom :
          ActionCategory Aˣ (unitDescentSubMulAction hAB) ⥤ ActionCategory Aˣ (facOver A))
        (ConnectedComponents.mk (ActionCategory.objEquiv Aˣ (unitDescentSubMulAction hAB) q)) :=
  (congrArg ConnectedComponents.mk (unitDescentGroupoidIso_hom_obj hAB q)).symm

/-- Given a factorization `(A, B)` of `M`, view
`ConnectedComponents (ActionCategory Aˣ (facOver A))` as a pointed type with base point the
component of `B`. -/
noncomputable def facOverConnectedComponentsPointed {A B : Submonoid M}
    (hAB : IsFactorization A B) : Pointed :=
  Pointed.of (ConnectedComponents.mk (ActionCategory.objEquiv Aˣ (facOver A) ⟨B, hAB⟩))

@[simp]
theorem facOverConnectedComponentsPointed_point {A B : Submonoid M} (hAB : IsFactorization A B) :
    (facOverConnectedComponentsPointed hAB).point =
      ConnectedComponents.mk (ActionCategory.objEquiv Aˣ (facOver A) ⟨B, hAB⟩) := rfl

/-- For a monoid factorization `(A, B)` of `M`, `unitDescentCohomologyEquivConnectedComponents hAB`
is an isomorphism of pointed types. -/
noncomputable def unitDescentCohomologyPointedIsoConnectedComponents {A B : Submonoid M}
    (hAB : IsFactorization A B) :
    unitDescentCohomologyPointed hAB ≅ facOverConnectedComponentsPointed hAB :=
  Pointed.Iso.mk (unitDescentCohomologyEquivConnectedComponents hAB) (by
    change ConnectedComponents.mk (ActionCategory.objEquiv Aˣ (facOver A)
      (unitDescentCocycleEquivFacOver hAB
        ⟨leftDescentCocycle hAB, leftDescentCocycle_mem_unitDescentCocycleSet hAB⟩)) = _
    rw [unitDescentCocycleEquivFacOver_basepoint]
    rfl)

@[simp]
theorem unitDescentCohomologyPointedIsoConnectedComponents_hom_toFun {A B : Submonoid M}
    (hAB : IsFactorization A B) :
    (unitDescentCohomologyPointedIsoConnectedComponents hAB).hom.toFun =
      unitDescentCohomologyEquivConnectedComponents hAB := rfl

@[simp]
theorem unitDescentCohomologyPointedIsoConnectedComponents_inv_toFun {A B : Submonoid M}
    (hAB : IsFactorization A B) :
    (unitDescentCohomologyPointedIsoConnectedComponents hAB).inv.toFun =
      (unitDescentCohomologyEquivConnectedComponents hAB).symm := rfl

end ConjugationAndGroupoids

section Conical

/-- A monoid `A` is *conical* if `1` is its only invertible element, i.e. `Aˣ` is a
subsingleton. -/
def IsConical (A : Type*) [Monoid A] : Prop := Subsingleton Aˣ

/-- `A` is conical iff every unit of `A` equals `1`. -/
theorem isConical_iff_units_eq_one {A : Type*} [Monoid A] :
    IsConical A ↔ ∀ u : Aˣ, u = 1 :=
  ⟨fun h u ↦ @Subsingleton.elim _ h u 1, fun h ↦ ⟨fun u v ↦ (h u).trans (h v).symm⟩⟩

/-- `A` is conical iff every invertible element of `A` equals `1`. -/
theorem isConical_iff {A : Type*} [Monoid A] : IsConical A ↔ ∀ a : A, IsUnit a → a = 1 :=
  isConical_iff_units_eq_one.trans
    ⟨fun h a ⟨u, hu⟩ ↦ by rw [← hu, h u, Units.val_one], fun h u ↦ Units.ext (h u u.isUnit)⟩

/-- In a conical monoid, any invertible element equals `1`. -/
theorem IsConical.eq_one_of_isUnit {A : Type*} [Monoid A] (hA : IsConical A) {a : A}
    (ha : IsUnit a) : a = 1 := isConical_iff.mp hA a ha

/-- Conicality is invariant under monoid isomorphisms. -/
theorem isConical_iff_of_mulEquiv {A B : Type*} [Monoid A] [Monoid B] (e : A ≃* B) :
    IsConical A ↔ IsConical B :=
  ⟨fun h ↦ @Equiv.subsingleton _ _ (Units.mapEquiv e).toEquiv.symm h,
    fun h ↦ @Equiv.subsingleton _ _ (Units.mapEquiv e).toEquiv h⟩

/-- The additive monoid of natural numbers `(ℕ, +, 0)` (viewed multiplicatively via
`Multiplicative ℕ`) is conical. -/
theorem isConical_multiplicative_nat : IsConical (Multiplicative ℕ) :=
  isConical_iff.mpr fun _ ⟨u, hu⟩ ↦ by
    have h : Multiplicative.toAdd (u : Multiplicative ℕ) +
        Multiplicative.toAdd (((u⁻¹ : (Multiplicative ℕ)ˣ) : Multiplicative ℕ)) = 0 := by
      rw [← toAdd_mul, Units.mul_inv, toAdd_one]
    exact hu ▸ Multiplicative.toAdd.injective (by simp only [toAdd_one]; omega)

section ProjectiveIsoMonoid

open CategoryTheory.Limits

universe u

variable (R : Type u) [Ring R]

/-- The monoid `K(R)` of isomorphism classes of finitely generated projective left `R`-modules
under direct sum. -/
def ProjectiveIsoMonoid : Type (u + 1) :=
  Quotient (isIsomorphicSetoid (TauCeti.finiteProjectiveModules R).FullSubcategory)

variable {R}

/-- The isomorphism class `[P] ∈ K(R)` of a finitely generated projective left `R`-module `P`. -/
def ProjectiveIsoMonoid.mk (P : (TauCeti.finiteProjectiveModules R).FullSubcategory) :
    ProjectiveIsoMonoid R :=
  Quotient.mk (isIsomorphicSetoid (TauCeti.finiteProjectiveModules R).FullSubcategory) P

/-- Two finitely generated projective left `R`-modules represent the same class in `K(R)` if and
only if they are isomorphic in `ModuleCat R`. -/
theorem ProjectiveIsoMonoid.mk_eq_mk_iff
    {P Q : (TauCeti.finiteProjectiveModules R).FullSubcategory} :
    ProjectiveIsoMonoid.mk P = ProjectiveIsoMonoid.mk Q ↔ Nonempty (P.obj ≅ Q.obj) :=
  Quotient.eq.trans
    ⟨fun ⟨e⟩ ↦ ⟨(TauCeti.finiteProjectiveModules R).ι.mapIso e⟩,
      fun ⟨e⟩ ↦ ⟨ObjectProperty.isoMk _ e⟩⟩

/-- The zero element `[0]` of `K(R)`, represented by the trivial module `PUnit`. -/
instance instZeroProjectiveIsoMonoid : Zero (ProjectiveIsoMonoid R) where
  zero := ProjectiveIsoMonoid.mk
    ⟨ModuleCat.of R PUnit,
      (TauCeti.finiteProjectiveModules_iff).mpr ⟨inferInstance, inferInstance⟩⟩

/-- Direct-sum addition `[M] + [M'] = [M ⊕ M']` on `K(R)`. -/
noncomputable instance instAddProjectiveIsoMonoid : Add (ProjectiveIsoMonoid R) where
  add := Quotient.map₂
    (fun P Q : (TauCeti.finiteProjectiveModules R).FullSubcategory ↦
      ⟨P.obj ⊞ Q.obj,
        (TauCeti.finiteProjectiveModules R).prop_biprod_of_isClosedUnderBinaryProducts P.2 Q.2⟩)
    fun _ _ ⟨e₁⟩ _ _ ⟨e₂⟩ ↦
      ⟨ObjectProperty.isoMk _
        (biprod.mapIso ((TauCeti.finiteProjectiveModules R).ι.mapIso e₁)
          ((TauCeti.finiteProjectiveModules R).ι.mapIso e₂))⟩

/-- The commutative additive monoid structure on `K(R)` with unit `[0]` and operation
`[M] + [M'] = [M ⊕ M']`. -/
noncomputable instance instAddCommMonoidProjectiveIsoMonoid :
    AddCommMonoid (ProjectiveIsoMonoid R) where
  add_assoc x y z := Quotient.inductionOn₃ x y z fun P Q S ↦
    ProjectiveIsoMonoid.mk_eq_mk_iff.mpr ⟨biprod.associator P.obj Q.obj S.obj⟩
  zero_add x := Quotient.inductionOn x fun P ↦
    ProjectiveIsoMonoid.mk_eq_mk_iff.mpr
      ⟨(isoZeroBiprod (Y := P.obj)
        (ModuleCat.isZero_of_subsingleton (ModuleCat.of R PUnit))).symm⟩
  add_zero x := Quotient.inductionOn x fun P ↦
    ProjectiveIsoMonoid.mk_eq_mk_iff.mpr
      ⟨(isoBiprodZero (X := P.obj)
        (ModuleCat.isZero_of_subsingleton (ModuleCat.of R PUnit))).symm⟩
  add_comm x y := Quotient.inductionOn₂ x y fun P Q ↦
    ProjectiveIsoMonoid.mk_eq_mk_iff.mpr ⟨biprod.braiding P.obj Q.obj⟩
  nsmul := nsmulRec

/-- Addition of classes in `K(R)` is represented by the biproduct in `ModuleCat R`. -/
@[simp]
theorem ProjectiveIsoMonoid.mk_add_mk
    (P Q : (TauCeti.finiteProjectiveModules R).FullSubcategory) :
    ProjectiveIsoMonoid.mk P + ProjectiveIsoMonoid.mk Q =
      ProjectiveIsoMonoid.mk
        ⟨P.obj ⊞ Q.obj,
          (TauCeti.finiteProjectiveModules R).prop_biprod_of_isClosedUnderBinaryProducts P.2 Q.2⟩ :=
  rfl

/-- The zero element of `K(R)` is the isomorphism class of the trivial module `PUnit`. -/
theorem ProjectiveIsoMonoid.zero_eq :
    (0 : ProjectiveIsoMonoid R) =
      ProjectiveIsoMonoid.mk ⟨ModuleCat.of R PUnit,
        (TauCeti.finiteProjectiveModules_iff).mpr ⟨inferInstance, inferInstance⟩⟩ := rfl

/-- If `[M] + [M'] = [0]` in `K(R)`, then `[M] = [0]`. -/
theorem ProjectiveIsoMonoid.eq_zero_of_add_eq_zero {x y : ProjectiveIsoMonoid R}
    (h : x + y = 0) : x = 0 :=
  Quotient.inductionOn₂ x y (fun P Q h ↦ by
    obtain ⟨e⟩ := ProjectiveIsoMonoid.mk_eq_mk_iff.mp h
    have h0 : IsZero (ModuleCat.of R PUnit) := ModuleCat.isZero_of_subsingleton _
    have hP : IsZero P.obj := ((biprod_isZero_iff P.obj Q.obj).mp (h0.of_iso e)).1
    exact ProjectiveIsoMonoid.mk_eq_mk_iff.mpr ⟨hP.iso h0⟩) h

/-- For any nontrivial ring `R`, the monoid `K(R)` is nontrivial, witnessed by `[R] ≠ [0]`. -/
theorem ProjectiveIsoMonoid.nontrivial_of_nontrivial [Nontrivial R] :
    Nontrivial (ProjectiveIsoMonoid R) := by
  let P : (TauCeti.finiteProjectiveModules R).FullSubcategory :=
    ⟨ModuleCat.of R R, (TauCeti.finiteProjectiveModules_iff).mpr ⟨inferInstance, inferInstance⟩⟩
  refine ⟨ProjectiveIsoMonoid.mk P, 0, fun h ↦ ?_⟩
  obtain ⟨e⟩ := ProjectiveIsoMonoid.mk_eq_mk_iff.mp h
  have hR : IsZero (ModuleCat.of R R) :=
    (ModuleCat.isZero_of_subsingleton (ModuleCat.of R PUnit)).of_iso e
  have hsub : Subsingleton (ModuleCat.of R R) := ModuleCat.subsingleton_of_isZero hR
  exact one_ne_zero (Subsingleton.elim (1 : R) 0)

variable (R)

/-- For any ring `R`, the commutative monoid `K(R)` of isomorphism classes of finitely generated
projective left `R`-modules (viewed multiplicatively) is conical. -/
theorem isConical_multiplicative_projectiveIsoMonoid :
    IsConical (Multiplicative (ProjectiveIsoMonoid R)) :=
  isConical_iff.mpr fun _ ⟨u, hu⟩ ↦ by
    have h : Multiplicative.toAdd (u : Multiplicative (ProjectiveIsoMonoid R)) +
        Multiplicative.toAdd (((u⁻¹ : (Multiplicative (ProjectiveIsoMonoid R))ˣ) :
          Multiplicative (ProjectiveIsoMonoid R))) = 0 := by
      rw [← toAdd_mul, Units.mul_inv, toAdd_one]
    exact hu ▸ Multiplicative.toAdd.injective
      (by simpa using ProjectiveIsoMonoid.eq_zero_of_add_eq_zero h)

end ProjectiveIsoMonoid

section ConicalFactorization

variable {M : Type*} [Monoid M]

/-- If `(A, B)` is a monoid factorization of `M` and `A` is conical, then `l_A^B` is the unique
element of `unitDescentCocycleSet A B`. -/
theorem unitDescentCocycleSet_eq_singleton_of_isConical {A B : Submonoid M}
    (hAB : IsFactorization A B) (hA : IsConical A) :
    unitDescentCocycleSet A B = {leftDescentCocycle hAB} := by
  ext q
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hq ↦ LeftDescentCocycle.ext fun m ↦ ?_,
    fun h ↦ h ▸ leftDescentCocycle_mem_unitDescentCocycleSet hAB⟩
  have hrb : q (rightFactor hAB m : M) = 1 := hA.eq_one_of_isUnit (hq (rightFactor hAB m))
  calc q m = q ((leftFactor hAB m : M) * (rightFactor hAB m : M)) := by
        rw [leftFactor_mul_rightFactor]
    _ = leftFactor hAB m * q (rightFactor hAB m : M) := q.map_mul_left _ _
    _ = leftDescentCocycle hAB m := by rw [hrb, mul_one]; rfl

/-- If `A` is a conical submonoid of `M`, then `facOver A` contains at most one element. -/
theorem subsingleton_facOver_of_isConical {A : Submonoid M} (hA : IsConical A) :
    (facOver A).Subsingleton := fun B₁ hB₁ B₂ hB₂ ↦ by
  have hmem : leftDescentCocycle hB₂ ∈ unitDescentCocycleSet A B₁ :=
    leftDescentCocycle_mem_unitDescentCocycleSet_of_isFactorization hB₁ hB₂
  rw [unitDescentCocycleSet_eq_singleton_of_isConical hB₁ hA, Set.mem_singleton_iff] at hmem
  exact SetLike.coe_injective <| by
    rw [← mapKer_leftFactor hB₁, ← mapKer_leftFactor hB₂]
    exact congrArg (fun q : LeftDescentCocycle A ↦ (q.kerSubmonoid : Set M)) hmem.symm

/-- If `A` is a conical submonoid of `M`, then `|FAC(A / M)| ≤ 1`. -/
theorem cardinal_facOver_le_one_of_isConical {A : Submonoid M} (hA : IsConical A) :
    Cardinal.mk (facOver A) ≤ 1 :=
  (subsingleton_facOver_of_isConical hA).cardinalMk_le_one

/-- If `(A, B)` is a monoid factorization of `M` with `A` conical, then `B` is the unique element
of `facOver A`. -/
theorem facOver_eq_singleton_of_isConical {A B : Submonoid M} (hAB : IsFactorization A B)
    (hA : IsConical A) : facOver A = {B} := by
  ext C
  simp only [mem_facOver_iff, Set.mem_singleton_iff]
  exact ⟨fun hAC ↦ subsingleton_facOver_of_isConical hA hAC hAB, fun h ↦ h ▸ hAB⟩

end ConicalFactorization

end Conical

end Papers.arxiv_2203_02422
