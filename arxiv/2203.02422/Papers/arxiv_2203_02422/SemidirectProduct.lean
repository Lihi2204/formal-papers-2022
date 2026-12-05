module

public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.CategoryTheory.Category.Pointed

/-!
# Semidirect Products and Non-Abelian Cohomology of Monoids

This module develops left monoid actions on monoids, non-abelian monoid cohomology (`H⁰`, `Z¹`,
`H¹`) with its unit-group action, semidirect products of monoids `MonoidSemidirect φ`, the
bijection between `1`-cocycles (resp. `H¹`) and (equivalence classes of) sections of the canonical
projection `projRight`, and inner-action applications induced by conjugation via a unit-valued
homomorphism `κ : B →* A`.

## Main declarations

* `Papers.arxiv_2203_02422.endOpHom`, `Papers.arxiv_2203_02422.endUnitsHom`: Opposite action on
  `Aᵐᵒᵖ` and restriction of `φ : B →* Monoid.End A` to the group of units `Aˣ`.
* `Papers.arxiv_2203_02422.cohomologyZero`, `Papers.arxiv_2203_02422.OneCocycle`,
  `Papers.arxiv_2203_02422.OneCocycle.trivial`, `Papers.arxiv_2203_02422.oneCocyclePointed`,
  `Papers.arxiv_2203_02422.Cohomologous`, `Papers.arxiv_2203_02422.oneCocycleSetoid`,
  `Papers.arxiv_2203_02422.NonAbelianH1`, `Papers.arxiv_2203_02422.nonAbelianH1Pointed`,
  `Papers.arxiv_2203_02422.oneCocycleUnitsEquiv`, `Papers.arxiv_2203_02422.oneCocycleUnitsOpEquiv`:
  Zeroth cohomology submonoid $\mathbf{H}^0_\varphi(B, A)$, `1`-cocycles
  $\mathcal{Z}^1_\varphi(B, A)$ with the left `Aˣ`-action, cohomologous equivalence, first
  non-abelian cohomology $\mathbf{H}^1_\varphi(B, A)$, and unit-valued / opposite cocycle
  identifications.
* `Papers.arxiv_2203_02422.MonoidSemidirect`, `Papers.arxiv_2203_02422.MonoidSemidirect.inl`,
  `Papers.arxiv_2203_02422.MonoidSemidirect.inr`,
  `Papers.arxiv_2203_02422.MonoidSemidirect.projLeft`,
  `Papers.arxiv_2203_02422.MonoidSemidirect.projRight`,
  `Papers.arxiv_2203_02422.MonoidSemidirect.inlRange`,
  `Papers.arxiv_2203_02422.MonoidSemidirect.inrRange`,
  `Papers.arxiv_2203_02422.MonoidSemidirect.inlEquivRange`,
  `Papers.arxiv_2203_02422.MonoidSemidirect.inrEquivRange`: Semidirect product of monoids
  $A\varphi B$ with canonical embeddings, projections, and factor submonoids.
* `Papers.arxiv_2203_02422.RightSection`, `Papers.arxiv_2203_02422.RightSectionEquiv`,
  `Papers.arxiv_2203_02422.rightSectionSetoid`, `Papers.arxiv_2203_02422.RightSectionQuotient`,
  `Papers.arxiv_2203_02422.oneCocycleEquivRightSection`,
  `Papers.arxiv_2203_02422.nonAbelianH1EquivRightSectionQuotient`: Sections of `projRight`,
  conjugation equivalence, and bijections with `OneCocycle φ` and `NonAbelianH1 φ`.
* `Papers.arxiv_2203_02422.innerAction`, `Papers.arxiv_2203_02422.semidirectInnerMulEquiv`,
  `Papers.arxiv_2203_02422.convMul`, `Papers.arxiv_2203_02422.oneCocycleInnerEquivMonoidHom`,
  `Papers.arxiv_2203_02422.oneCocycleInnerPointedIso`, `Papers.arxiv_2203_02422.MonoidHomConj`,
  `Papers.arxiv_2203_02422.monoidHomConjSetoid`, `Papers.arxiv_2203_02422.MonoidHomConjQuotient`,
  `Papers.arxiv_2203_02422.nonAbelianH1InnerEquivMonoidHomConj`,
  `Papers.arxiv_2203_02422.nonAbelianH1InnerPointedIso`: Inner action defined by a unit-valued
  homomorphism `κ : B →* A`, semidirect-product trivialization, and pointed isomorphisms with
  `B →* A` and its conjugation quotient.

## Source correspondence

* Section 3 (Remark 3.1): `endOpHom`, `endUnitsHom`, `cohomologyZero`, `OneCocycle`, `Cohomologous`,
  `NonAbelianH1`, `MonoidSemidirect`, `oneCocycleUnitsEquiv`, `oneCocycleUnitsOpEquiv`.
* Section 3 (Proposition 3.7): `oneCocycleEquivRightSection`,
  `oneCocycleEquivRightSection_cohomologous_iff`, `nonAbelianH1EquivRightSectionQuotient`.
* Section 4 (Theorems 4.4 and 4.5): `innerAction`, `semidirectInnerMulEquiv`,
  `oneCocycleInnerEquivMonoidHom`, `oneCocycleInnerPointedIso`,
  `nonAbelianH1InnerEquivMonoidHomConj`, `nonAbelianH1InnerPointedIso`.
-/

@[expose] public section

open CategoryTheory

namespace Papers.arxiv_2203_02422

/-! ### Left monoid actions, opposite actions, and restriction to units -/

section Actions

variable {B A : Type*} [Monoid B] [Monoid A]

/-- Given a left action `φ : B →* Monoid.End A` of a monoid `B` on a monoid `A`, the induced left
action on the opposite monoid `Aᵐᵒᵖ` defined by `b ⋆ op a = op (φ b a)`. -/
def endOpHom (φ : B →* Monoid.End A) : B →* Monoid.End Aᵐᵒᵖ where
  toFun b :=
    { toFun := fun x ↦ MulOpposite.op (φ b x.unop)
      map_one' := by simp
      map_mul' := fun x y ↦ by simp }
  map_one' := MonoidHom.ext fun x ↦ by
    change MulOpposite.op (φ 1 x.unop) = x
    simp
  map_mul' b₁ b₂ := MonoidHom.ext fun x ↦ by
    change MulOpposite.op (φ (b₁ * b₂) x.unop) =
      MulOpposite.op (φ b₁ (MulOpposite.op (φ b₂ x.unop)).unop)
    simp

@[simp]
theorem endOpHom_apply (φ : B →* Monoid.End A) (b : B) (a : Aᵐᵒᵖ) :
    endOpHom φ b a = MulOpposite.op (φ b a.unop) := rfl

/-- Given a left action `φ : B →* Monoid.End A` of a monoid `B` on a monoid `A`, the induced left
action on the group of units `Aˣ` obtained by restricting each endomorphism `φ b` to units. -/
def endUnitsHom (φ : B →* Monoid.End A) : B →* Monoid.End Aˣ where
  toFun b := Units.map (φ b : A →* A)
  map_one' := MonoidHom.ext fun u ↦ Units.ext (by change φ 1 (u : A) = u; simp)
  map_mul' b₁ b₂ := MonoidHom.ext fun u ↦ Units.ext (by
    change φ (b₁ * b₂) (u : A) = φ b₁ (φ b₂ (u : A))
    simp)

@[simp]
theorem coe_endUnitsHom_apply (φ : B →* Monoid.End A) (b : B) (u : Aˣ) :
    (endUnitsHom φ b u : A) = φ b u := rfl

@[simp]
theorem coe_endUnitsHom_inv_apply (φ : B →* Monoid.End A) (b : B) (u : Aˣ) :
    (((endUnitsHom φ b u)⁻¹ : Aˣ) : A) = φ b ((u⁻¹ : Aˣ) : A) := by
  rw [← map_inv, coe_endUnitsHom_apply]

end Actions

/-! ### Non-abelian monoid cohomology `H⁰`, `Z¹`, and `H¹` -/

section Cohomology

variable {B A : Type*} [Monoid B] [Monoid A]

/-- The zeroth cohomology submonoid of a monoid `B` acting on a monoid `A` via
`φ : B →* Monoid.End A`, consisting of all `B`-fixed elements of `A`. -/
def cohomologyZero (φ : B →* Monoid.End A) : Submonoid A where
  carrier := { a : A | ∀ b : B, φ b a = a }
  mul_mem' {a₁ a₂} h₁ h₂ b := by simp [h₁ b, h₂ b]
  one_mem' b := by simp

@[simp]
theorem mem_cohomologyZero_iff (φ : B →* Monoid.End A) (a : A) :
    a ∈ cohomologyZero φ ↔ ∀ b : B, φ b a = a := Iff.rfl

/-- A `1`-cocycle of a monoid `B` with coefficients in a monoid `A` equipped with a left action
`φ : B →* Monoid.End A` is a map `χ : B → A` satisfying `χ 1 = 1` and
`χ (b₁ * b₂) = χ b₁ * φ b₁ (χ b₂)` for all `b₁, b₂ : B`. -/
structure OneCocycle (φ : B →* Monoid.End A) where
  /-- The underlying map `B → A`. -/
  toFun : B → A
  /-- Normalization `χ 1 = 1`. -/
  map_one' : toFun 1 = 1
  /-- The `1`-cocycle identity `χ (b₁ * b₂) = χ b₁ * φ b₁ (χ b₂)`. -/
  map_mul' : ∀ b₁ b₂ : B, toFun (b₁ * b₂) = toFun b₁ * φ b₁ (toFun b₂)

namespace OneCocycle

variable {φ : B →* Monoid.End A}

/-- Coercion of a `1`-cocycle to its underlying function `B → A`. -/
instance : FunLike (OneCocycle φ) B A where
  coe := OneCocycle.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {χ₁ χ₂ : OneCocycle φ} (h : ∀ b : B, χ₁ b = χ₂ b) : χ₁ = χ₂ :=
  DFunLike.ext χ₁ χ₂ h

@[simp]
theorem coe_mk (f : B → A) (h₁ : f 1 = 1) (h₂ : ∀ b₁ b₂ : B, f (b₁ * b₂) = f b₁ * φ b₁ (f b₂)) :
    ⇑(OneCocycle.mk (φ := φ) f h₁ h₂) = f := rfl

@[simp]
theorem map_one (χ : OneCocycle φ) : χ 1 = 1 := χ.map_one'

@[simp]
theorem map_mul (χ : OneCocycle φ) (b₁ b₂ : B) : χ (b₁ * b₂) = χ b₁ * φ b₁ (χ b₂) :=
  χ.map_mul' b₁ b₂

/-- The unit (trivial) `1`-cocycle sending every `b : B` to `1 : A`. -/
def trivial (φ : B →* Monoid.End A) : OneCocycle φ where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := by simp

@[simp]
theorem trivial_apply (φ : B →* Monoid.End A) (b : B) : trivial φ b = 1 := rfl

/-- The distinguished `1` element of `OneCocycle φ` is the unit `1`-cocycle `OneCocycle.trivial`. -/
instance : One (OneCocycle φ) where
  one := trivial φ

@[simp]
theorem one_eq_trivial : (1 : OneCocycle φ) = trivial φ := rfl

@[simp]
theorem one_apply (b : B) : (1 : OneCocycle φ) b = 1 := rfl

/-- `OneCocycle φ` is inhabited by the unit `1`-cocycle. -/
instance : Inhabited (OneCocycle φ) := ⟨trivial φ⟩

end OneCocycle

/-- The pointed type of `1`-cocycles of `B` with coefficients in `A`, distinguished at the unit
`1`-cocycle `OneCocycle.trivial φ`. -/
def oneCocyclePointed (φ : B →* Monoid.End A) : Pointed :=
  Pointed.of (OneCocycle.trivial φ)

/-- Left action of the group of units `Aˣ` on `OneCocycle φ` given by
`(u • χ) b = (u : A) * χ b * (((Units.map (φ b) u)⁻¹ : Aˣ) : A)`. -/
instance instMulActionUnitsOneCocycle (φ : B →* Monoid.End A) :
    MulAction Aˣ (OneCocycle φ) where
  smul u χ :=
    { toFun := fun b ↦ (u : A) * χ b * (((Units.map (φ b : A →* A) u)⁻¹ : Aˣ) : A)
      map_one' := by
        have h : Units.map (φ (1 : B) : A →* A) u = u :=
          Units.ext (by change φ 1 (u : A) = u; simp)
        rw [OneCocycle.map_one, mul_one, h, Units.mul_inv]
      map_mul' := fun b₁ b₂ ↦ by
        have hmul :
            (Units.map (φ (b₁ * b₂) : A →* A) u)⁻¹ =
              Units.map (φ b₁ : A →* A) (Units.map (φ b₂ : A →* A) u)⁻¹ := by
          apply Units.ext
          rw [← map_inv, ← map_inv]
          change φ (b₁ * b₂) ((u⁻¹ : Aˣ) : A) = φ b₁ (φ b₂ ((u⁻¹ : Aˣ) : A))
          simp
        have hcancel :
            (((Units.map (φ b₁ : A →* A) u)⁻¹ : Aˣ) : A) * φ b₁ (u : A) = 1 :=
          congrArg Units.val (inv_mul_cancel (Units.map (φ b₁ : A →* A) u))
        have hmap :
            ((Units.map (φ b₁ : A →* A) (Units.map (φ b₂ : A →* A) u)⁻¹ : Aˣ) : A) =
              φ b₁ (((Units.map (φ b₂ : A →* A) u)⁻¹ : Aˣ) : A) := rfl
        rw [OneCocycle.map_mul, hmul, hmap]
        calc
          (u : A) * (χ b₁ * φ b₁ (χ b₂)) *
              φ b₁ (((Units.map (φ b₂ : A →* A) u)⁻¹ : Aˣ) : A)
              = (u : A) * χ b₁ * (1 * φ b₁ (χ b₂)) *
                  φ b₁ (((Units.map (φ b₂ : A →* A) u)⁻¹ : Aˣ) : A) := by
                simp [mul_assoc]
          _ = (u : A) * χ b₁ * ((((Units.map (φ b₁ : A →* A) u)⁻¹ : Aˣ) : A) * φ b₁ (u : A) *
                  φ b₁ (χ b₂)) * φ b₁ (((Units.map (φ b₂ : A →* A) u)⁻¹ : Aˣ) : A) := by
                rw [hcancel]
          _ = (u : A) * χ b₁ * (((Units.map (φ b₁ : A →* A) u)⁻¹ : Aˣ) : A) *
                φ b₁ ((u : A) * χ b₂ * (((Units.map (φ b₂ : A →* A) u)⁻¹ : Aˣ) : A)) := by
                simp [mul_assoc] }
  one_smul χ := OneCocycle.ext fun b ↦ by
    change (1 : A) * χ b * (((Units.map (φ b : A →* A) 1)⁻¹ : Aˣ) : A) = χ b
    simp
  mul_smul u v χ := OneCocycle.ext fun b ↦ by
    change ((u * v : Aˣ) : A) * χ b * (((Units.map (φ b : A →* A) (u * v))⁻¹ : Aˣ) : A) =
      (u : A) * ((v : A) * χ b * (((Units.map (φ b : A →* A) v)⁻¹ : Aˣ) : A)) *
        (((Units.map (φ b : A →* A) u)⁻¹ : Aˣ) : A)
    simp [map_mul, mul_inv_rev, mul_assoc]

@[simp]
theorem oneCocycle_smul_apply {φ : B →* Monoid.End A} (u : Aˣ) (χ : OneCocycle φ) (b : B) :
    (u • χ) b = (u : A) * χ b * (((Units.map (φ b : A →* A) u)⁻¹ : Aˣ) : A) := rfl

/-- Two `1`-cocycles `χ` and `χ'` are cohomologous if there exists a unit `a₀ : Aˣ` such that
`χ b * φ b a₀ = a₀ * χ' b` for all `b : B`. -/
def Cohomologous {φ : B →* Monoid.End A} (χ χ' : OneCocycle φ) : Prop :=
  ∃ a₀ : Aˣ, ∀ b : B, χ b * φ b (a₀ : A) = (a₀ : A) * χ' b

/-- Two `1`-cocycles are cohomologous if and only if they lie in the same `Aˣ`-orbit. -/
theorem cohomologous_iff_exists_smul {φ : B →* Monoid.End A} (χ χ' : OneCocycle φ) :
    Cohomologous χ χ' ↔ ∃ u : Aˣ, u • χ' = χ := by
  constructor
  · rintro ⟨a₀, ha₀⟩
    refine ⟨a₀, OneCocycle.ext fun b ↦ ?_⟩
    rw [oneCocycle_smul_apply, ← ha₀ b, mul_assoc]
    have hmul : φ b (a₀ : A) * (((Units.map (φ b : A →* A) a₀)⁻¹ : Aˣ) : A) = 1 :=
      congrArg Units.val (mul_inv_cancel (Units.map (φ b : A →* A) a₀))
    rw [hmul, mul_one]
  · rintro ⟨u, hu⟩
    refine ⟨u, fun b ↦ ?_⟩
    have hb : (u : A) * χ' b * (((Units.map (φ b : A →* A) u)⁻¹ : Aˣ) : A) = χ b := by
      simpa [oneCocycle_smul_apply] using congrArg (fun f : OneCocycle φ ↦ f b) hu
    rw [← hb, mul_assoc]
    have hmul : (((Units.map (φ b : A →* A) u)⁻¹ : Aˣ) : A) * φ b (u : A) = 1 :=
      congrArg Units.val (inv_mul_cancel (Units.map (φ b : A →* A) u))
    rw [hmul, mul_one]

/-- The cohomologous relation on `OneCocycle φ` is an equivalence relation. -/
theorem cohomologous_equivalence (φ : B →* Monoid.End A) :
    Equivalence (Cohomologous (φ := φ)) where
  refl χ := ⟨1, fun b ↦ by simp⟩
  symm := by
    intro χ χ' h
    rw [cohomologous_iff_exists_smul] at h ⊢
    rcases h with ⟨u, rfl⟩
    exact ⟨u⁻¹, inv_smul_smul u χ'⟩
  trans := by
    intro χ₁ χ₂ χ₃ h₁₂ h₂₃
    rw [cohomologous_iff_exists_smul] at h₁₂ h₂₃ ⊢
    rcases h₁₂ with ⟨u, rfl⟩
    rcases h₂₃ with ⟨v, rfl⟩
    exact ⟨u * v, mul_smul u v χ₃⟩

/-- The setoid on `OneCocycle φ` defined by the cohomologous equivalence relation. -/
def oneCocycleSetoid (φ : B →* Monoid.End A) : Setoid (OneCocycle φ) where
  r := Cohomologous
  iseqv := cohomologous_equivalence φ

/-- The first non-abelian cohomology type $\mathbf{H}^1_\varphi(B, A)$ of `B` with coefficients in
`A`, defined as the quotient of `OneCocycle φ` by `Cohomologous`. -/
def NonAbelianH1 (φ : B →* Monoid.End A) : Type _ :=
  Quotient (oneCocycleSetoid φ)

/-- The pointed first non-abelian cohomology type $\mathbf{H}^1_\varphi(B, A)$, distinguished at
the class of the unit `1`-cocycle `OneCocycle.trivial φ`. -/
def nonAbelianH1Pointed (φ : B →* Monoid.End A) : Pointed :=
  Pointed.of (Quotient.mk (oneCocycleSetoid φ) (OneCocycle.trivial φ))

/-- `NonAbelianH1 φ` is inhabited by the class of the unit `1`-cocycle. -/
instance instInhabitedNonAbelianH1 (φ : B →* Monoid.End A) : Inhabited (NonAbelianH1 φ) :=
  ⟨Quotient.mk (oneCocycleSetoid φ) (OneCocycle.trivial φ)⟩

/-- Left action of `Aˣ` on unit-valued `1`-cocycles `OneCocycle (endUnitsHom φ)` given by
`(u • χ) b = u * χ b * (endUnitsHom φ b u)⁻¹`. -/
instance instMulActionUnitsOneCocycleUnits (φ : B →* Monoid.End A) :
    MulAction Aˣ (OneCocycle (endUnitsHom φ)) where
  smul u χ :=
    { toFun := fun b ↦ u * χ b * (endUnitsHom φ b u)⁻¹
      map_one' := by simp
      map_mul' := fun b₁ b₂ ↦ by simp [map_mul, mul_assoc] }
  one_smul χ := OneCocycle.ext fun b ↦ by
    change (1 : Aˣ) * χ b * (endUnitsHom φ b 1)⁻¹ = χ b
    simp
  mul_smul u v χ := OneCocycle.ext fun b ↦ by
    change u * v * χ b * (endUnitsHom φ b (u * v))⁻¹ =
      u * (v * χ b * (endUnitsHom φ b v)⁻¹) * (endUnitsHom φ b u)⁻¹
    simp [map_mul, mul_inv_rev, mul_assoc]

@[simp]
theorem oneCocycleUnits_smul_apply {φ : B →* Monoid.End A} (u : Aˣ)
    (χ : OneCocycle (endUnitsHom φ)) (b : B) :
    (u • χ) b = u * χ b * (endUnitsHom φ b u)⁻¹ := rfl

/-- Two unit-valued `1`-cocycles in `OneCocycle (endUnitsHom φ)` are cohomologous if and only if
they lie in the same `Aˣ`-orbit under `instMulActionUnitsOneCocycleUnits`. -/
theorem cohomologous_endUnitsHom_iff_exists_smul {φ : B →* Monoid.End A}
    (χ χ' : OneCocycle (endUnitsHom φ)) :
    Cohomologous χ χ' ↔ ∃ u : Aˣ, u • χ' = χ := by
  rw [cohomologous_iff_exists_smul]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨(u : Aˣ), OneCocycle.ext fun b ↦ ?_⟩
    have hval : (((Units.map (endUnitsHom φ b : Aˣ →* Aˣ) u)⁻¹ : (Aˣ)ˣ) : Aˣ) =
        (endUnitsHom φ b (u : Aˣ))⁻¹ := by
      rw [← map_inv]
      change endUnitsHom φ b ((u⁻¹ : (Aˣ)ˣ) : Aˣ) = (endUnitsHom φ b (u : Aˣ))⁻¹
      rw [Units.val_inv_eq_inv_val, map_inv]
    have hb := congrArg (fun f : OneCocycle (endUnitsHom φ) ↦ f b) hu
    rw [oneCocycle_smul_apply, hval] at hb
    exact hb
  · rintro ⟨u, hu⟩
    refine ⟨toUnits u, OneCocycle.ext fun b ↦ ?_⟩
    have hval : (((Units.map (endUnitsHom φ b : Aˣ →* Aˣ) (toUnits u))⁻¹ : (Aˣ)ˣ) : Aˣ) =
        (endUnitsHom φ b u)⁻¹ := by
      rw [← map_inv]
      change endUnitsHom φ b (((toUnits u)⁻¹ : (Aˣ)ˣ) : Aˣ) = (endUnitsHom φ b u)⁻¹
      rw [Units.val_inv_eq_inv_val]
      exact map_inv (endUnitsHom φ b) u
    have hb := congrArg (fun f : OneCocycle (endUnitsHom φ) ↦ f b) hu
    rw [oneCocycleUnits_smul_apply] at hb
    rw [oneCocycle_smul_apply, hval]
    exact hb

/-- Equivalence identifying `OneCocycle (endUnitsHom φ)` with the subtype of `1`-cocycles in
`OneCocycle φ` taking values in the units of `A`. -/
noncomputable def oneCocycleUnitsEquiv (φ : B →* Monoid.End A) :
    OneCocycle (endUnitsHom φ) ≃ { χ : OneCocycle φ // ∀ b : B, IsUnit (χ b) } where
  toFun χ :=
    ⟨{ toFun := fun b ↦ (χ b : A)
       map_one' := by simp
       map_mul' := fun b₁ b₂ ↦ by simp }, fun b ↦ (χ b).isUnit⟩
  invFun χ :=
    { toFun := fun b ↦ (χ.2 b).unit
      map_one' := Units.ext (by simp)
      map_mul' := fun b₁ b₂ ↦ Units.ext (by simp) }
  left_inv χ := OneCocycle.ext fun b ↦ Units.ext (by simp)
  right_inv χ := Subtype.ext (OneCocycle.ext fun b ↦ by simp)

@[simp]
theorem oneCocycleUnitsEquiv_apply_val (φ : B →* Monoid.End A)
    (χ : OneCocycle (endUnitsHom φ)) (b : B) :
    (oneCocycleUnitsEquiv φ χ).1 b = (χ b : A) := rfl

@[simp]
theorem coe_oneCocycleUnitsEquiv_symm_apply (φ : B →* Monoid.End A)
    (χ : { χ : OneCocycle φ // ∀ b : B, IsUnit (χ b) }) (b : B) :
    ((oneCocycleUnitsEquiv φ).symm χ b : A) = χ.1 b :=
  (χ.2 b).unit_spec

/-- Inversion bijection between unit-valued `1`-cocycles for `φ` and unit-valued `1`-cocycles for
the opposite action `endOpHom φ`, sending `χ` to `b ↦ Units.opEquiv.symm (op (χ b)⁻¹)`. -/
def oneCocycleUnitsOpEquiv (φ : B →* Monoid.End A) :
    OneCocycle (endUnitsHom φ) ≃ OneCocycle (endUnitsHom (endOpHom φ)) where
  toFun χ :=
    { toFun := fun b ↦ Units.opEquiv.symm (MulOpposite.op (χ b)⁻¹)
      map_one' := Units.ext (by simp)
      map_mul' := fun b₁ b₂ ↦ Units.ext <| by
        have hinv : (χ (b₁ * b₂))⁻¹ = (endUnitsHom φ b₁ (χ b₂))⁻¹ * (χ b₁)⁻¹ := by
          rw [OneCocycle.map_mul, mul_inv_rev]
        change (Units.opEquiv.symm (MulOpposite.op (χ (b₁ * b₂))⁻¹) : Aᵐᵒᵖ) =
          (Units.opEquiv.symm (MulOpposite.op (χ b₁)⁻¹) : Aᵐᵒᵖ) *
            (endUnitsHom (endOpHom φ) b₁ (Units.opEquiv.symm (MulOpposite.op (χ b₂)⁻¹)) : Aᵐᵒᵖ)
        rw [Units.coe_opEquiv_symm, Units.coe_opEquiv_symm, coe_endUnitsHom_apply,
          Units.coe_opEquiv_symm, endOpHom_apply]
        simp only [MulOpposite.unop_op]
        rw [← MulOpposite.op_mul, hinv, Units.val_mul, coe_endUnitsHom_inv_apply] }
  invFun χ :=
    { toFun := fun b ↦ ((Units.opEquiv (χ b)).unop)⁻¹
      map_one' := Units.ext (by simp)
      map_mul' := fun b₁ b₂ ↦ Units.ext <| by
        have hmul : (Units.opEquiv (χ (b₁ * b₂))).unop =
            endUnitsHom φ b₁ (Units.opEquiv (χ b₂)).unop * (Units.opEquiv (χ b₁)).unop := by
          apply Units.ext
          change ((Units.opEquiv (χ (b₁ * b₂))).unop : A) =
            (endUnitsHom φ b₁ (Units.opEquiv (χ b₂)).unop : A) *
              ((Units.opEquiv (χ b₁)).unop : A)
          rw [Units.coe_unop_opEquiv, OneCocycle.map_mul, Units.val_mul,
            MulOpposite.unop_mul, coe_endUnitsHom_apply, coe_endUnitsHom_apply,
            endOpHom_apply, MulOpposite.unop_op, Units.coe_unop_opEquiv,
            Units.coe_unop_opEquiv]
        rw [hmul, mul_inv_rev, map_inv, Units.val_mul] }
  left_inv χ := OneCocycle.ext fun b ↦ by simp
  right_inv χ := OneCocycle.ext fun b ↦ Units.ext (by simp)

@[simp]
theorem coe_oneCocycleUnitsOpEquiv_apply (φ : B →* Monoid.End A)
    (χ : OneCocycle (endUnitsHom φ)) (b : B) :
    (oneCocycleUnitsOpEquiv φ χ b : Aᵐᵒᵖ) = MulOpposite.op (((χ b)⁻¹ : Aˣ) : A) := rfl

@[simp]
theorem oneCocycleUnitsOpEquiv_symm_apply (φ : B →* Monoid.End A)
    (χ : OneCocycle (endUnitsHom (endOpHom φ))) (b : B) :
    (oneCocycleUnitsOpEquiv φ).symm χ b = ((Units.opEquiv (χ b)).unop)⁻¹ := rfl

end Cohomology

/-! ### Semidirect product of monoids -/

/-- The semidirect product of monoids `A` and `B` with respect to a left action
`φ : B →* Monoid.End A`. Its underlying type is the product `A × B` with identity `⟨1, 1⟩` and
multiplication `⟨a₁, b₁⟩ * ⟨a₂, b₂⟩ = ⟨a₁ * φ b₁ a₂, b₁ * b₂⟩`. -/
@[ext]
structure MonoidSemidirect {A B : Type*} [Monoid A] [Monoid B] (φ : B →* Monoid.End A) where
  /-- The first component in `A`. -/
  left : A
  /-- The second component in `B`. -/
  right : B

namespace MonoidSemidirect

variable {A B : Type*} [Monoid A] [Monoid B] {φ : B →* Monoid.End A}

/-- Identity element `⟨1, 1⟩` of `MonoidSemidirect φ`. -/
instance : One (MonoidSemidirect φ) where
  one := ⟨1, 1⟩

/-- Semidirect multiplication on `MonoidSemidirect φ`. -/
instance : Mul (MonoidSemidirect φ) where
  mul x y := ⟨x.left * φ x.right y.left, x.right * y.right⟩

@[simp]
theorem one_left : (1 : MonoidSemidirect φ).left = 1 := rfl

@[simp]
theorem one_right : (1 : MonoidSemidirect φ).right = 1 := rfl

@[simp]
theorem mul_left (x y : MonoidSemidirect φ) : (x * y).left = x.left * φ x.right y.left := rfl

@[simp]
theorem mul_right (x y : MonoidSemidirect φ) : (x * y).right = x.right * y.right := rfl

/-- Monoid structure on the semidirect product `MonoidSemidirect φ`. -/
instance : Monoid (MonoidSemidirect φ) where
  mul_assoc x y z := by ext <;> simp [mul_assoc]
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp

/-- `MonoidSemidirect φ` is inhabited by `1 = ⟨1, 1⟩`. -/
instance : Inhabited (MonoidSemidirect φ) := ⟨1⟩

/-- The canonical embedding `A →* MonoidSemidirect φ` sending `a` to `⟨a, 1⟩`. -/
def inl : A →* MonoidSemidirect φ where
  toFun a := ⟨a, 1⟩
  map_one' := rfl
  map_mul' a₁ a₂ := by ext <;> simp

@[simp]
theorem inl_left (a : A) : (inl (φ := φ) a).left = a := rfl

@[simp]
theorem inl_right (a : A) : (inl (φ := φ) a).right = 1 := rfl

/-- The canonical embedding `inl : A →* MonoidSemidirect φ` is injective. -/
theorem inl_injective : Function.Injective (inl (φ := φ)) := fun _ _ h ↦
  congrArg MonoidSemidirect.left h

/-- The canonical embedding `B →* MonoidSemidirect φ` sending `b` to `⟨1, b⟩`. -/
def inr : B →* MonoidSemidirect φ where
  toFun b := ⟨1, b⟩
  map_one' := rfl
  map_mul' b₁ b₂ := by ext <;> simp

@[simp]
theorem inr_left (b : B) : (inr (φ := φ) b).left = 1 := rfl

@[simp]
theorem inr_right (b : B) : (inr (φ := φ) b).right = b := rfl

/-- The canonical embedding `inr : B →* MonoidSemidirect φ` is injective. -/
theorem inr_injective : Function.Injective (inr (φ := φ)) := fun _ _ h ↦
  congrArg MonoidSemidirect.right h

/-- The left projection `MonoidSemidirect φ → A` sending `⟨a, b⟩` to `a`. -/
def projLeft (φ : B →* Monoid.End A) : MonoidSemidirect φ → A :=
  MonoidSemidirect.left

@[simp]
theorem projLeft_apply (x : MonoidSemidirect φ) : projLeft φ x = x.left := rfl

/-- The right projection homomorphism `MonoidSemidirect φ →* B` sending `⟨a, b⟩` to `b`. -/
def projRight (φ : B →* Monoid.End A) : MonoidSemidirect φ →* B where
  toFun := MonoidSemidirect.right
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem projRight_apply (x : MonoidSemidirect φ) : projRight φ x = x.right := rfl

theorem mk_eq_inl_mul_inr (a : A) (b : B) :
    (⟨a, b⟩ : MonoidSemidirect φ) = inl a * inr b := by
  ext <;> simp

@[simp]
theorem inl_left_mul_inr_right (x : MonoidSemidirect φ) :
    inl x.left * inr x.right = x := by
  ext <;> simp

@[simp]
theorem projRight_comp_inl : (projRight φ).comp (inl (φ := φ)) = 1 := by
  ext a; simp

@[simp]
theorem projRight_comp_inr : (projRight φ).comp (inr (φ := φ)) = MonoidHom.id B := by
  ext b; simp

@[simp]
theorem inr_mul_inl (b : B) (a : A) :
    inr (φ := φ) b * inl a = inl (φ b a) * inr b := by
  ext <;> simp

/-- The image submonoid of `inl : A →* MonoidSemidirect φ`. -/
def inlRange (φ : B →* Monoid.End A) : Submonoid (MonoidSemidirect φ) :=
  MonoidHom.mrange (inl (φ := φ))

/-- The image submonoid of `inr : B →* MonoidSemidirect φ`. -/
def inrRange (φ : B →* Monoid.End A) : Submonoid (MonoidSemidirect φ) :=
  MonoidHom.mrange (inr (φ := φ))

@[simp]
theorem mem_inlRange_iff (x : MonoidSemidirect φ) :
    x ∈ inlRange φ ↔ x.right = 1 := by
  constructor
  · rintro ⟨a, rfl⟩; rfl
  · intro hx; exact ⟨x.left, MonoidSemidirect.ext rfl hx.symm⟩

@[simp]
theorem mem_inrRange_iff (x : MonoidSemidirect φ) :
    x ∈ inrRange φ ↔ x.left = 1 := by
  constructor
  · rintro ⟨b, rfl⟩; rfl
  · intro hx; exact ⟨x.right, MonoidSemidirect.ext hx.symm rfl⟩

/-- The monoid isomorphism `A ≃* inlRange φ` induced by the injective embedding `inl`. -/
def inlEquivRange (φ : B →* Monoid.End A) : A ≃* inlRange φ where
  toFun a := ⟨inl a, a, rfl⟩
  invFun x := x.1.left
  left_inv _ := rfl
  right_inv x := Subtype.ext <| MonoidSemidirect.ext rfl ((mem_inlRange_iff x.1).mp x.2).symm
  map_mul' a₁ a₂ := Subtype.ext (map_mul (inl (φ := φ)) a₁ a₂)

/-- The monoid isomorphism `B ≃* inrRange φ` induced by the injective embedding `inr`. -/
def inrEquivRange (φ : B →* Monoid.End A) : B ≃* inrRange φ where
  toFun b := ⟨inr b, b, rfl⟩
  invFun x := x.1.right
  left_inv _ := rfl
  right_inv x := Subtype.ext <| MonoidSemidirect.ext ((mem_inrRange_iff x.1).mp x.2).symm rfl
  map_mul' b₁ b₂ := Subtype.ext (map_mul (inr (φ := φ)) b₁ b₂)

@[simp]
theorem coe_inlEquivRange_apply (a : A) : (inlEquivRange φ a : MonoidSemidirect φ) = inl a := rfl

@[simp]
theorem coe_inrEquivRange_apply (b : B) : (inrEquivRange φ b : MonoidSemidirect φ) = inr b := rfl

@[simp]
theorem inlEquivRange_symm_apply (x : inlRange φ) : (inlEquivRange φ).symm x = x.1.left := rfl

@[simp]
theorem inrEquivRange_symm_apply (x : inrRange φ) : (inrEquivRange φ).symm x = x.1.right := rfl

end MonoidSemidirect

/-! ### Sections of `projRight` and bijection with `1`-cocycles -/

section Sections

variable {A B : Type*} [Monoid A] [Monoid B]

/-- The type of monoid-homomorphism sections of the right projection
`MonoidSemidirect.projRight φ : MonoidSemidirect φ →* B`. -/
abbrev RightSection (φ : B →* Monoid.End A) :=
  { f : B →* MonoidSemidirect φ // (MonoidSemidirect.projRight φ).comp f = MonoidHom.id B }

/-- Two sections `f, g : RightSection φ` are equivalent if they differ by conjugation by an
invertible element of `A` embedded via `MonoidSemidirect.inl`. -/
def RightSectionEquiv {φ : B →* Monoid.End A} (f g : RightSection φ) : Prop :=
  ∃ a₀ : Aˣ, ∀ b : B,
    MonoidSemidirect.inl (φ := φ) (a₀ : A) * f.1 b *
      MonoidSemidirect.inl (φ := φ) ((a₀⁻¹ : Aˣ) : A) = g.1 b

/-- Conjugation equivalence of sections of `projRight φ` is an equivalence relation. -/
theorem rightSectionEquiv_equivalence (φ : B →* Monoid.End A) :
    Equivalence (RightSectionEquiv (φ := φ)) where
  refl f := ⟨1, fun b ↦ by simp⟩
  symm := by
    rintro f g ⟨a₀, ha₀⟩
    refine ⟨a₀⁻¹, fun b ↦ ?_⟩
    rw [← ha₀ b, inv_inv]
    calc
      MonoidSemidirect.inl (φ := φ) ((a₀⁻¹ : Aˣ) : A) *
          (MonoidSemidirect.inl (φ := φ) (a₀ : A) * f.1 b *
            MonoidSemidirect.inl (φ := φ) ((a₀⁻¹ : Aˣ) : A)) *
          MonoidSemidirect.inl (φ := φ) (a₀ : A)
          = (MonoidSemidirect.inl (φ := φ) ((a₀⁻¹ : Aˣ) : A) *
              MonoidSemidirect.inl (φ := φ) (a₀ : A)) * f.1 b *
            (MonoidSemidirect.inl (φ := φ) ((a₀⁻¹ : Aˣ) : A) *
              MonoidSemidirect.inl (φ := φ) (a₀ : A)) := by simp [mul_assoc]
      _ = f.1 b := by simp [← map_mul]
  trans := by
    rintro f g h ⟨a₀, ha₀⟩ ⟨a₁, ha₁⟩
    refine ⟨a₁ * a₀, fun b ↦ ?_⟩
    rw [← ha₁ b, ← ha₀ b]
    simp [map_mul, mul_assoc]

/-- The setoid on `RightSection φ` defined by `RightSectionEquiv`. -/
def rightSectionSetoid (φ : B →* Monoid.End A) : Setoid (RightSection φ) where
  r := RightSectionEquiv
  iseqv := rightSectionEquiv_equivalence φ

/-- The quotient of `RightSection φ` by conjugation equivalence `RightSectionEquiv`. -/
def RightSectionQuotient (φ : B →* Monoid.End A) : Type _ :=
  Quotient (rightSectionSetoid φ)

/-- The canonical section `inr` of `MonoidSemidirect.projRight φ`. -/
def canonicalRightSection (φ : B →* Monoid.End A) : RightSection φ :=
  ⟨MonoidSemidirect.inr, MonoidSemidirect.projRight_comp_inr⟩

/-- Bijection between `1`-cocycles `OneCocycle φ` and sections of the right projection
`MonoidSemidirect.projRight φ`, sending `χ` to `b ↦ ⟨χ b, b⟩` with inverse
`f ↦ (b ↦ (f b).left)`. -/
def oneCocycleEquivRightSection (φ : B →* Monoid.End A) :
    OneCocycle φ ≃ RightSection φ where
  toFun χ :=
    ⟨{ toFun := fun b ↦ ⟨χ b, b⟩
       map_one' := by ext <;> simp
       map_mul' := fun b₁ b₂ ↦ by ext <;> simp }, MonoidHom.ext fun _ ↦ rfl⟩
  invFun f :=
    { toFun := fun b ↦ (f.1 b).left
      map_one' := by simp
      map_mul' := fun b₁ b₂ ↦ by
        have hright : (f.1 b₁).right = b₁ := by simpa using DFunLike.congr_fun f.2 b₁
        simp [hright] }
  left_inv _ := OneCocycle.ext fun _ ↦ rfl
  right_inv f := Subtype.ext <| MonoidHom.ext fun b ↦ by
    have hright : (f.1 b).right = b := by simpa using DFunLike.congr_fun f.2 b
    exact MonoidSemidirect.ext rfl hright.symm

@[simp]
theorem oneCocycleEquivRightSection_apply (φ : B →* Monoid.End A) (χ : OneCocycle φ) (b : B) :
    (oneCocycleEquivRightSection φ χ).1 b = ⟨χ b, b⟩ := rfl

@[simp]
theorem oneCocycleEquivRightSection_symm_apply (φ : B →* Monoid.End A) (f : RightSection φ)
    (b : B) :
    (oneCocycleEquivRightSection φ).symm f b = (f.1 b).left := rfl

@[simp]
theorem oneCocycleEquivRightSection_trivial (φ : B →* Monoid.End A) :
    oneCocycleEquivRightSection φ (OneCocycle.trivial φ) = canonicalRightSection φ :=
  Subtype.ext <| MonoidHom.ext fun _ ↦ rfl

/-- Two `1`-cocycles are cohomologous if and only if the corresponding sections of `projRight φ`
are equivalent by conjugation with a unit of `A`. -/
theorem oneCocycleEquivRightSection_cohomologous_iff {φ : B →* Monoid.End A}
    (χ χ' : OneCocycle φ) :
    Cohomologous χ χ' ↔
      RightSectionEquiv (oneCocycleEquivRightSection φ χ)
        (oneCocycleEquivRightSection φ χ') := by
  constructor
  · rintro ⟨a₀, ha₀⟩
    refine ⟨a₀⁻¹, fun b ↦ ?_⟩
    ext
    · simp only [MonoidSemidirect.mul_left, MonoidSemidirect.mul_right,
        MonoidSemidirect.inl_left, MonoidSemidirect.inl_right,
        oneCocycleEquivRightSection_apply, map_one, Monoid.End.coe_one, id_eq, one_mul, inv_inv]
      rw [mul_assoc, ha₀ b, ← mul_assoc]
      simp
    · simp
  · rintro ⟨a₀, ha₀⟩
    refine ⟨a₀⁻¹, fun b ↦ ?_⟩
    have hleft := congrArg MonoidSemidirect.left (ha₀ b)
    simp only [MonoidSemidirect.mul_left, MonoidSemidirect.mul_right,
      MonoidSemidirect.inl_left, MonoidSemidirect.inl_right,
      oneCocycleEquivRightSection_apply, map_one, Monoid.End.coe_one, id_eq, one_mul] at hleft
    calc
      χ b * φ b ((a₀⁻¹ : Aˣ) : A) =
          ((a₀⁻¹ : Aˣ) : A) * ((a₀ : A) * χ b * φ b ((a₀⁻¹ : Aˣ) : A)) := by
        simp [mul_assoc]
      _ = ((a₀⁻¹ : Aˣ) : A) * χ' b := by rw [hleft]

/-- Bijection between the first non-abelian cohomology `NonAbelianH1 φ` and equivalence classes of
sections of `projRight φ`, preserving distinguished base points. -/
def nonAbelianH1EquivRightSectionQuotient (φ : B →* Monoid.End A) :
    NonAbelianH1 φ ≃ RightSectionQuotient φ :=
  Quotient.congr (oneCocycleEquivRightSection φ) fun χ χ' ↦
    oneCocycleEquivRightSection_cohomologous_iff χ χ'

@[simp]
theorem nonAbelianH1EquivRightSectionQuotient_mk (φ : B →* Monoid.End A) (χ : OneCocycle φ) :
    nonAbelianH1EquivRightSectionQuotient φ (Quotient.mk (oneCocycleSetoid φ) χ) =
      Quotient.mk (rightSectionSetoid φ) (oneCocycleEquivRightSection φ χ) := rfl

theorem nonAbelianH1EquivRightSectionQuotient_trivial (φ : B →* Monoid.End A) :
    nonAbelianH1EquivRightSectionQuotient φ
        (Quotient.mk (oneCocycleSetoid φ) (OneCocycle.trivial φ)) =
      Quotient.mk (rightSectionSetoid φ) (canonicalRightSection φ) := by
  rw [nonAbelianH1EquivRightSectionQuotient_mk, oneCocycleEquivRightSection_trivial]

/-- Pointed isomorphism between `nonAbelianH1Pointed φ` and the quotient of sections of
`projRight φ` pointed at the class of `canonicalRightSection φ`. -/
def nonAbelianH1RightSectionPointedIso (φ : B →* Monoid.End A) :
    nonAbelianH1Pointed φ ≅
      Pointed.of (Quotient.mk (rightSectionSetoid φ) (canonicalRightSection φ)) :=
  Pointed.Iso.mk (nonAbelianH1EquivRightSectionQuotient φ)
    (nonAbelianH1EquivRightSectionQuotient_trivial φ)

end Sections

/-! ### Inner actions defined by unit-valued homomorphisms -/

/-- Pointwise (convolution) product of two functions `B → A` defined by
`convMul χ κ b = χ b * κ b`. -/
def convMul {A B : Type*} [Mul A] (χ : B → A) (κ : B → A) (b : B) : A :=
  χ b * κ b

@[simp]
theorem convMul_apply {A B : Type*} [Mul A] (χ κ : B → A) (b : B) :
    convMul χ κ b = χ b * κ b := rfl

section InnerAction

variable {A B : Type*} [Monoid A] [Monoid B]

private lemma isUnit_mul_unit_inv {a : A} (h : IsUnit a) :
    a * ((h.unit⁻¹ : Aˣ) : A) = 1 := by
  simp

private lemma isUnit_unit_inv_mul {a : A} (h : IsUnit a) :
    ((h.unit⁻¹ : Aˣ) : A) * a = 1 := by
  simp

/-- The left action `B →* Monoid.End A` defined by a monoid homomorphism `κ : B →* A` whose image
lies in the units of `A`, given by
`innerAction κ hκ b a = κ b * a * (((hκ b).unit⁻¹ : Aˣ) : A)`. -/
noncomputable def innerAction (κ : B →* A) (hκ : ∀ b : B, IsUnit (κ b)) : B →* Monoid.End A where
  toFun b :=
    { toFun := fun a ↦ κ b * a * (((hκ b).unit⁻¹ : Aˣ) : A)
      map_one' := by rw [mul_one]; exact isUnit_mul_unit_inv (hκ b)
      map_mul' := fun a₁ a₂ ↦ by
        let u := (hκ b).unit
        have hu : (u : A) = κ b := (hκ b).unit_spec
        change κ b * (a₁ * a₂) * ((u⁻¹ : Aˣ) : A) =
          κ b * a₁ * ((u⁻¹ : Aˣ) : A) * (κ b * a₂ * ((u⁻¹ : Aˣ) : A))
        rw [← hu]
        simp [mul_assoc] }
  map_one' := MonoidHom.ext fun a ↦ by
    have hu : (hκ 1).unit = 1 := Units.ext (by simp)
    change κ 1 * a * (((hκ 1).unit⁻¹ : Aˣ) : A) = a
    rw [hu]
    simp
  map_mul' b₁ b₂ := MonoidHom.ext fun a ↦ by
    have hu : (hκ (b₁ * b₂)).unit = (hκ b₁).unit * (hκ b₂).unit := Units.ext (by simp)
    change κ (b₁ * b₂) * a * (((hκ (b₁ * b₂)).unit⁻¹ : Aˣ) : A) =
      κ b₁ * (κ b₂ * a * (((hκ b₂).unit⁻¹ : Aˣ) : A)) * (((hκ b₁).unit⁻¹ : Aˣ) : A)
    rw [hu, mul_inv_rev, Units.val_mul, map_mul]
    simp [mul_assoc]

@[simp]
theorem innerAction_apply (κ : B →* A) (hκ : ∀ b : B, IsUnit (κ b)) (b : B) (a : A) :
    innerAction κ hκ b a = κ b * a * (((hκ b).unit⁻¹ : Aˣ) : A) := rfl

/-- Monoid isomorphism `MonoidSemidirect (innerAction κ hκ) ≃* A × B` sending `⟨a, b⟩` to
`(a * κ b, b)` with inverse `(a, b) ↦ ⟨a * (((hκ b).unit⁻¹ : Aˣ) : A), b⟩`. -/
noncomputable def semidirectInnerMulEquiv (κ : B →* A) (hκ : ∀ b : B, IsUnit (κ b)) :
    MonoidSemidirect (innerAction κ hκ) ≃* A × B where
  toFun x := (x.left * κ x.right, x.right)
  invFun p := ⟨p.1 * (((hκ p.2).unit⁻¹ : Aˣ) : A), p.2⟩
  left_inv x := MonoidSemidirect.ext
    (by change x.left * κ x.right * (((hκ x.right).unit⁻¹ : Aˣ) : A) = x.left
        rw [mul_assoc, isUnit_mul_unit_inv (hκ x.right), mul_one]) rfl
  right_inv p := Prod.ext
    (by change p.1 * (((hκ p.2).unit⁻¹ : Aˣ) : A) * κ p.2 = p.1
        rw [mul_assoc, isUnit_unit_inv_mul (hκ p.2), mul_one]) rfl
  map_mul' x y := Prod.ext (by
    let u := (hκ x.right).unit
    have hu : (u : A) = κ x.right := (hκ x.right).unit_spec
    change x.left * (κ x.right * y.left * ((u⁻¹ : Aˣ) : A)) * κ (x.right * y.right) =
      x.left * κ x.right * (y.left * κ y.right)
    rw [map_mul, ← hu]
    simp [mul_assoc]) rfl

@[simp]
theorem semidirectInnerMulEquiv_apply (κ : B →* A) (hκ : ∀ b : B, IsUnit (κ b))
    (x : MonoidSemidirect (innerAction κ hκ)) :
    semidirectInnerMulEquiv κ hκ x = (x.left * κ x.right, x.right) := rfl

@[simp]
theorem semidirectInnerMulEquiv_symm_apply (κ : B →* A) (hκ : ∀ b : B, IsUnit (κ b)) (p : A × B) :
    (semidirectInnerMulEquiv κ hκ).symm p =
      ⟨p.1 * (((hκ p.2).unit⁻¹ : Aˣ) : A), p.2⟩ := rfl

/-- Bijection between `1`-cocycles for the inner action `innerAction κ hκ` and monoid homomorphisms
`B →* A`, sending `χ` to the convolution product `b ↦ χ b * κ b`. -/
noncomputable def oneCocycleInnerEquivMonoidHom (κ : B →* A) (hκ : ∀ b : B, IsUnit (κ b)) :
    OneCocycle (innerAction κ hκ) ≃ (B →* A) where
  toFun χ :=
    { toFun := convMul χ κ
      map_one' := by simp
      map_mul' := fun b₁ b₂ ↦ by
        let u := (hκ b₁).unit
        have hu : (u : A) = κ b₁ := (hκ b₁).unit_spec
        change χ (b₁ * b₂) * κ (b₁ * b₂) = (χ b₁ * κ b₁) * (χ b₂ * κ b₂)
        rw [OneCocycle.map_mul, innerAction_apply, map_mul]
        change χ b₁ * (κ b₁ * χ b₂ * ((u⁻¹ : Aˣ) : A)) * (κ b₁ * κ b₂) =
          χ b₁ * κ b₁ * (χ b₂ * κ b₂)
        rw [← hu]
        simp [mul_assoc] }
  invFun f :=
    { toFun := fun b ↦ f b * (((hκ b).unit⁻¹ : Aˣ) : A)
      map_one' := by
        have hu : (hκ 1).unit = 1 := Units.ext (by simp)
        rw [map_one, hu]
        simp
      map_mul' := fun b₁ b₂ ↦ by
        have hu : (hκ (b₁ * b₂)).unit = (hκ b₁).unit * (hκ b₂).unit := Units.ext (by simp)
        let u₁ := (hκ b₁).unit
        have hu₁ : (u₁ : A) = κ b₁ := (hκ b₁).unit_spec
        rw [hu, mul_inv_rev, Units.val_mul, map_mul, innerAction_apply]
        change f b₁ * f b₂ * ((((hκ b₂).unit⁻¹ : Aˣ) : A) * ((u₁⁻¹ : Aˣ) : A)) =
          f b₁ * ((u₁⁻¹ : Aˣ) : A) *
            (κ b₁ * (f b₂ * (((hκ b₂).unit⁻¹ : Aˣ) : A)) * ((u₁⁻¹ : Aˣ) : A))
        rw [← hu₁]
        simp [mul_assoc] }
  left_inv χ := OneCocycle.ext fun b ↦ by
    change χ b * κ b * (((hκ b).unit⁻¹ : Aˣ) : A) = χ b
    rw [mul_assoc, isUnit_mul_unit_inv (hκ b), mul_one]
  right_inv f := MonoidHom.ext fun b ↦ by
    change f b * (((hκ b).unit⁻¹ : Aˣ) : A) * κ b = f b
    rw [mul_assoc, isUnit_unit_inv_mul (hκ b), mul_one]

@[simp]
theorem oneCocycleInnerEquivMonoidHom_apply (κ : B →* A) (hκ : ∀ b : B, IsUnit (κ b))
    (χ : OneCocycle (innerAction κ hκ)) (b : B) :
    oneCocycleInnerEquivMonoidHom κ hκ χ b = χ b * κ b := rfl

@[simp]
theorem oneCocycleInnerEquivMonoidHom_symm_apply (κ : B →* A) (hκ : ∀ b : B, IsUnit (κ b))
    (f : B →* A) (b : B) :
    (oneCocycleInnerEquivMonoidHom κ hκ).symm f b = f b * (((hκ b).unit⁻¹ : Aˣ) : A) := rfl

/-- The bijection `oneCocycleInnerEquivMonoidHom κ hκ` sends the trivial `1`-cocycle to `κ`. -/
@[simp]
theorem oneCocycleInnerEquivMonoidHom_trivial (κ : B →* A) (hκ : ∀ b : B, IsUnit (κ b)) :
    oneCocycleInnerEquivMonoidHom κ hκ (OneCocycle.trivial (innerAction κ hκ)) = κ := by
  ext b; simp

/-- Pointed isomorphism between `Pointed.of (OneCocycle.trivial (innerAction κ hκ))` and
`Pointed.of κ` induced by convolution with `κ`. -/
noncomputable def oneCocycleInnerPointedIso (κ : B →* A) (hκ : ∀ b : B, IsUnit (κ b)) :
    Pointed.of (OneCocycle.trivial (innerAction κ hκ)) ≅ Pointed.of κ :=
  Pointed.Iso.mk (oneCocycleInnerEquivMonoidHom κ hκ)
    (oneCocycleInnerEquivMonoidHom_trivial κ hκ)

end InnerAction

section MonoidHomConjQuotient

/-- Conjugation equivalence relation on monoid homomorphisms `B →* A`: `f` and `g` are conjugate
if there exists a unit `u : Aˣ` such that `g b = u * f b * u⁻¹` for all `b : B`. -/
def MonoidHomConj {B A : Type*} [Monoid B] [Monoid A] (f g : B →* A) : Prop :=
  ∃ u : Aˣ, ∀ b : B, g b = (u : A) * f b * ((u⁻¹ : Aˣ) : A)

/-- Conjugation equivalence on `B →* A` is an equivalence relation. -/
theorem monoidHomConj_equivalence (B A : Type*) [Monoid B] [Monoid A] :
    Equivalence (MonoidHomConj (B := B) (A := A)) where
  refl f := ⟨1, fun b ↦ by simp⟩
  symm := by
    rintro f g ⟨u, hu⟩
    refine ⟨u⁻¹, fun b ↦ ?_⟩
    rw [hu b]
    simp [mul_assoc]
  trans := by
    rintro f g h ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨v * u, fun b ↦ ?_⟩
    rw [hv b, hu b]
    simp [mul_assoc]

/-- The setoid on `B →* A` defined by conjugation by units of `A`. -/
def monoidHomConjSetoid (B A : Type*) [Monoid B] [Monoid A] : Setoid (B →* A) where
  r := MonoidHomConj
  iseqv := monoidHomConj_equivalence B A

/-- The quotient of monoid homomorphisms `B →* A` by conjugation by units of `A`. -/
def MonoidHomConjQuotient (B A : Type*) [Monoid B] [Monoid A] : Type _ :=
  Quotient (monoidHomConjSetoid B A)

end MonoidHomConjQuotient

section InnerActionH1

variable {A B : Type*} [Monoid A] [Monoid B]

/-- Two `1`-cocycles for the inner action `innerAction κ hκ` are cohomologous if and only if their
convolution products with `κ` are conjugate by a unit of `A`. -/
theorem cohomologous_innerAction_iff (κ : B →* A) (hκ : ∀ b : B, IsUnit (κ b))
    (χ χ' : OneCocycle (innerAction κ hκ)) :
    Cohomologous χ χ' ↔
      MonoidHomConj (oneCocycleInnerEquivMonoidHom κ hκ χ)
        (oneCocycleInnerEquivMonoidHom κ hκ χ') := by
  constructor
  · rintro ⟨a₀, ha₀⟩
    refine ⟨a₀⁻¹, fun b ↦ ?_⟩
    have hb : χ b * (κ b * (a₀ : A) * (((hκ b).unit⁻¹ : Aˣ) : A)) = (a₀ : A) * χ' b := ha₀ b
    have hχ' : χ' b = ((a₀⁻¹ : Aˣ) : A) * χ b * κ b * (a₀ : A) * (((hκ b).unit⁻¹ : Aˣ) : A) := by
      calc
        χ' b = ((a₀⁻¹ : Aˣ) : A) * ((a₀ : A) * χ' b) := by simp
        _ = ((a₀⁻¹ : Aˣ) : A) * (χ b * (κ b * (a₀ : A) * (((hκ b).unit⁻¹ : Aˣ) : A))) := by
              rw [← hb]
        _ = ((a₀⁻¹ : Aˣ) : A) * χ b * κ b * (a₀ : A) * (((hκ b).unit⁻¹ : Aˣ) : A) := by
              simp [mul_assoc]
    change χ' b * κ b = ((a₀⁻¹ : Aˣ) : A) * (χ b * κ b) * (a₀ : A)
    rw [hχ', mul_assoc, isUnit_unit_inv_mul (hκ b), mul_one]
    simp [mul_assoc]
  · rintro ⟨u, hu⟩
    refine ⟨u⁻¹, fun b ↦ ?_⟩
    have hb : χ' b * κ b = (u : A) * (χ b * κ b) * ((u⁻¹ : Aˣ) : A) := hu b
    rw [innerAction_apply]
    calc
      χ b * (κ b * ((u⁻¹ : Aˣ) : A) * (((hκ b).unit⁻¹ : Aˣ) : A))
          = ((u⁻¹ : Aˣ) : A) * ((u : A) * (χ b * κ b) * ((u⁻¹ : Aˣ) : A)) *
              (((hκ b).unit⁻¹ : Aˣ) : A) := by simp [mul_assoc]
      _ = ((u⁻¹ : Aˣ) : A) * (χ' b * κ b) * (((hκ b).unit⁻¹ : Aˣ) : A) := by rw [← hb]
      _ = ((u⁻¹ : Aˣ) : A) * χ' b * (κ b * (((hκ b).unit⁻¹ : Aˣ) : A)) := by simp [mul_assoc]
      _ = ((u⁻¹ : Aˣ) : A) * χ' b := by rw [isUnit_mul_unit_inv (hκ b), mul_one]

/-- Bijection between `NonAbelianH1 (innerAction κ hκ)` and `MonoidHomConjQuotient B A` sending
`[χ]` to `[χ * κ]`. -/
noncomputable def nonAbelianH1InnerEquivMonoidHomConj (κ : B →* A) (hκ : ∀ b : B, IsUnit (κ b)) :
    NonAbelianH1 (innerAction κ hκ) ≃ MonoidHomConjQuotient B A :=
  Quotient.congr (oneCocycleInnerEquivMonoidHom κ hκ) fun χ χ' ↦
    cohomologous_innerAction_iff κ hκ χ χ'

@[simp]
theorem nonAbelianH1InnerEquivMonoidHomConj_mk (κ : B →* A) (hκ : ∀ b : B, IsUnit (κ b))
    (χ : OneCocycle (innerAction κ hκ)) :
    nonAbelianH1InnerEquivMonoidHomConj κ hκ
        (Quotient.mk (oneCocycleSetoid (innerAction κ hκ)) χ) =
      Quotient.mk (monoidHomConjSetoid B A) (oneCocycleInnerEquivMonoidHom κ hκ χ) := rfl

theorem nonAbelianH1InnerEquivMonoidHomConj_trivial (κ : B →* A) (hκ : ∀ b : B, IsUnit (κ b)) :
    nonAbelianH1InnerEquivMonoidHomConj κ hκ
        (Quotient.mk (oneCocycleSetoid (innerAction κ hκ))
          (OneCocycle.trivial (innerAction κ hκ))) =
      Quotient.mk (monoidHomConjSetoid B A) κ := by
  rw [nonAbelianH1InnerEquivMonoidHomConj_mk, oneCocycleInnerEquivMonoidHom_trivial]

/-- Pointed isomorphism between `nonAbelianH1Pointed (innerAction κ hκ)` and
`MonoidHomConjQuotient B A` pointed at the class of `κ`. -/
noncomputable def nonAbelianH1InnerPointedIso (κ : B →* A) (hκ : ∀ b : B, IsUnit (κ b)) :
    nonAbelianH1Pointed (innerAction κ hκ) ≅
      Pointed.of (Quotient.mk (monoidHomConjSetoid B A) κ) :=
  Pointed.Iso.mk (nonAbelianH1InnerEquivMonoidHomConj κ hκ)
    (nonAbelianH1InnerEquivMonoidHomConj_trivial κ hκ)

end InnerActionH1

end Papers.arxiv_2203_02422
