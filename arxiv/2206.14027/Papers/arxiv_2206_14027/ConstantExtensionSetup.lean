/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anwesh Ray, "Remarks on Catalan's equation
   over function fields", arXiv:2206.14027 (v1), https://arxiv.org/abs/2206.14027v1, DOI:
   https://doi.org/10.1016/j.ffa.2023.102271. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Algebraic
public import TauCeti.FieldTheory.FunctionField.HolomorphyRing.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic

import TauCeti.FieldTheory.FunctionField.ConstantExtension.Fibre
import TauCeti.FieldTheory.FunctionField.ConstantExtension.FiniteDescent
import TauCeti.FieldTheory.FunctionField.ConstantExtension.IntegralBasis
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Tower

/-!
# Ambient Constant Closure Extension and Infinite-Place Valuation

This module formalizes Section 2 of Anwesh Ray, *Remarks on Catalan's equation over function
fields* (`arXiv:2206.14027`, lines 232–256), building the compositum `F' = F · \bar{\kappa}` of
a global function field `F / \kappa` with the algebraic closure `\bar{\kappa}` of `\kappa` inside
an algebraic closure of `F`, together with the unique infinite place `P'_\infty` above a rational
place `P_\infty`, the ring of integers `A = \mathcal{O}_F · \bar{\kappa}`, and the pole-order
function `d = -\mathrm{ord}_{P'_\infty}`.

## Main declarations

* `Papers.arxiv_2206_14027.ringOfIntegers`: `\mathcal{O}_F`, functions in `F` with no poles
  outside `{P_\infty}`.
* `Papers.arxiv_2206_14027.constClosure`, `Papers.arxiv_2206_14027.constExtField`: the
  algebraic closure `\bar{\kappa}` of `\kappa` and the compositum `F' = F · \bar{\kappa}`.
* `Papers.arxiv_2206_14027.infPlaceExt`: the unique place `P'_\infty` of `F' / \bar{\kappa}`
  lying over the degree-one place `P_\infty`.
* `Papers.arxiv_2206_14027.extRingOfIntegers`: the compositum ring
  `A = \mathcal{O}_F · \bar{\kappa}` inside `F'`, identified with the holomorphy ring of
  `{P'_\infty}ᶜ` via `Papers.arxiv_2206_14027.extRingOfIntegers_eq_holomorphyRing`.
* `Papers.arxiv_2206_14027.infPoleOrder`,
  `Papers.arxiv_2206_14027.infPoleOrder_eq_zero_iff_mem_range_algebraMap`,
  `Papers.arxiv_2206_14027.infPoleOrder_mul`,
  `Papers.arxiv_2206_14027.infPoleOrder_add_eq_left_of_lt`,
  `Papers.arxiv_2206_14027.infPoleOrder_nonneg_and_pos_iff`: Section 2, Lemma 1.
* `Papers.arxiv_2206_14027.mem_range_algebraMap_of_add_pow_sub_pow_eq`: Section 2, Lemma 2.

## Source correspondence

* `main.tex` (Section 2, lines 232–256):
  `\mathcal{O}_F`, `F'`, `A`, `P'_\infty`, `d`, `\label{lemma 2}`.

## Formalization Notes

None in Section 2.
-/

public section

noncomputable section

open Polynomial TauCeti TauCeti.Place
open scoped IntermediateField

namespace Papers.arxiv_2206_14027

section RingOfIntegers

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The ring of integers `\mathcal{O}_F` attached to a distinguished place `P_inf` of `F / k`:
the holomorphy ring of functions regular at every place `Q ≠ P_inf`. -/
def ringOfIntegers (P_inf : Place k F) : Subalgebra k F :=
  holomorphyRing ({P_inf}ᶜ : Set (Place k F))

/-- Definitional formula for `ringOfIntegers`. -/
theorem ringOfIntegers_def (P_inf : Place k F) :
    ringOfIntegers P_inf = holomorphyRing ({P_inf}ᶜ : Set (Place k F)) :=
  (rfl)

/-- A function belongs to `ringOfIntegers P_inf` iff it lies in `Q.integers` for all `Q ≠ P_inf`. -/
@[simp, grind =]
theorem mem_ringOfIntegers_iff {P_inf : Place k F} {f : F} :
    f ∈ ringOfIntegers P_inf ↔ ∀ Q : Place k F, Q ≠ P_inf → f ∈ Q.integers := by
  simp [ringOfIntegers_def]

/-- Additive valuation form of membership in `ringOfIntegers P_inf`. -/
theorem mem_ringOfIntegers_iff_forall_ord_nonneg {P_inf : Place k F} {f : F} :
    f ∈ ringOfIntegers P_inf ↔ ∀ Q : Place k F, Q ≠ P_inf → 0 ≤ Q.ord f := by
  rw [ringOfIntegers_def, mem_holomorphyRing_iff_forall_ord_nonneg]
  rfl

end RingOfIntegers

section ConstantClosureCompositum

variable (k F : Type*) [Field k] [Field F] [Algebra k F]

/-- The algebraic closure `\bar{\kappa}` of `k` inside `AlgebraicClosure F`. -/
def constClosure : IntermediateField k (AlgebraicClosure F) :=
  algebraicClosure k (AlgebraicClosure F)

/-- Definitional formula for `constClosure`. -/
theorem constClosure_def :
    constClosure k F = algebraicClosure k (AlgebraicClosure F) :=
  (rfl)

/-- The compositum `F' = F · \bar{\kappa}` inside `AlgebraicClosure F`. -/
def constExtField : IntermediateField F (AlgebraicClosure F) :=
  constantCompositum F (constClosure k F) (AlgebraicClosure F)

/-- Definitional formula for `constExtField`. -/
theorem constExtField_def :
    constExtField k F = constantCompositum F (constClosure k F) (AlgebraicClosure F) :=
  (rfl)

/-- The algebraic closure `\bar{\kappa}` of `k` in `AlgebraicClosure F` is algebraically closed. -/
scoped instance instIsAlgClosedConstClosure : IsAlgClosed (constClosure k F) := by
  rw [constClosure_def]
  exact IsAlgClosure.isAlgClosed k

/-- Every element of `constClosure k F` is algebraic over `k`. -/
scoped instance instIsAlgebraicConstClosure : Algebra.IsAlgebraic k (constClosure k F) := by
  rw [constClosure_def]
  infer_instance

/-- Canonical `\bar{\kappa}`-algebra structure on the compositum `F' = F · \bar{\kappa}`. -/
scoped instance instAlgebraConstClosureConstExtField :
    Algebra (constClosure k F) (constExtField k F) :=
  ((algebraMap (constClosure k F) (AlgebraicClosure F)).codRestrict
    (constExtField k F).toSubfield fun c ↦ by
      rw [constExtField_def]
      exact algebraMap_mem_constantCompositum F (constClosure k F) (AlgebraicClosure F) c).toAlgebra

/-- Scalar tower `k → \bar{\kappa} → F'`. -/
scoped instance instIsScalarTowerBaseConstClosureConstExtField :
    IsScalarTower k (constClosure k F) (constExtField k F) :=
  .of_algebraMap_eq fun _ ↦ rfl

/-- Scalar tower `\bar{\kappa} → F' → \overline{F}`. -/
scoped instance instIsScalarTowerConstClosureConstExtFieldOmega :
    IsScalarTower (constClosure k F) (constExtField k F) (AlgebraicClosure F) :=
  .of_algebraMap_eq fun _ ↦ rfl

variable {k F}

/-- The compositum `F' = F · \bar{\kappa}` is generated over `F` by `\bar{\kappa}`. -/
theorem constantCompositum_constClosure_constExtField_eq_top :
    constantCompositum F (constClosure k F) (constExtField k F) = ⊤ :=
  (constantCompositum_eq_top_iff F (constClosure k F) (AlgebraicClosure F)
    (constExtField k F)).mpr (constExtField_def k F).symm

/-- `constExtField k F` is an algebraic extension of `F`. -/
theorem isAlgebraic_constExtField : Algebra.IsAlgebraic F (constExtField k F) :=
  isAlgebraic_of_constantCompositum_eq_top (k := k)
    (constantCompositum_constClosure_constExtField_eq_top)

/-- `constExtField k F` is an algebraic function field over `\bar{\kappa}`. -/
theorem isFunctionField_constExtField (hF : IsFunctionField k F) :
    IsFunctionField (constClosure k F) (constExtField k F) :=
  hF.of_constantCompositum_eq_top (constantCompositum_constClosure_constExtField_eq_top)

/-- `constClosure k F` is exact in `constExtField k F` since `\bar{\kappa}` is algebraically
closed. -/
theorem isIntegrallyClosedIn_constClosure_constExtField :
    IsIntegrallyClosedIn (constClosure k F) (constExtField k F) :=
  isIntegrallyClosedIn_of_isAlgClosed

end ConstantClosureCompositum

section InfinitePlaceAndRingA

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private lemma existsUnique_place_over_infty (hF : IsFunctionField k F)
    {P_inf : Place k F} (hP_inf : P_inf.degree = 1) :
    ∃! P' : Place (constClosure k F) (constExtField k F), P'.restrict k F = P_inf :=
  let _ : Algebra.IsIntegral F (constExtField k F) := isAlgebraic_constExtField.isIntegral
  Place.existsUnique_restrict_eq_of_degree_eq_one_of_constantCompositum_eq_top hF
    (constantCompositum_constClosure_constExtField_eq_top) hP_inf

/-- The unique place `P'_\infty` of `F' = F · \bar{\kappa}` lying over a degree-one place
`P_\infty` of `F / k`. -/
def infPlaceExt (hF : IsFunctionField k F) {P_inf : Place k F} (hP_inf : P_inf.degree = 1) :
    Place (constClosure k F) (constExtField k F) :=
  (existsUnique_place_over_infty hF hP_inf).exists.choose

/-- `infPlaceExt` restricts to `P_inf` on `F / k`. -/
@[simp]
theorem restrict_infPlaceExt (hF : IsFunctionField k F) {P_inf : Place k F}
    (hP_inf : P_inf.degree = 1) :
    (infPlaceExt hF hP_inf).restrict k F = P_inf :=
  (existsUnique_place_over_infty hF hP_inf).exists.choose_spec

/-- Any place of `F' / \bar{\kappa}` restricting to `P_inf` equals `infPlaceExt`. -/
theorem eq_infPlaceExt_of_restrict_eq (hF : IsFunctionField k F) {P_inf : Place k F}
    (hP_inf : P_inf.degree = 1) {Q' : Place (constClosure k F) (constExtField k F)}
    (hQ' : Q'.restrict k F = P_inf) :
    Q' = infPlaceExt hF hP_inf :=
  (existsUnique_place_over_infty hF hP_inf).unique hQ' (restrict_infPlaceExt hF hP_inf)

/-- A place `Q'` of `F' / \bar{\kappa}` differs from `P'_\infty` iff its restriction to `F / k`
differs from `P_\infty`. -/
theorem ne_infPlaceExt_iff_restrict_ne (hF : IsFunctionField k F) {P_inf : Place k F}
    (hP_inf : P_inf.degree = 1) (Q' : Place (constClosure k F) (constExtField k F)) :
    Q' ≠ infPlaceExt hF hP_inf ↔ Q'.restrict k F ≠ P_inf :=
  ⟨fun hne hrestrict ↦ hne (eq_infPlaceExt_of_restrict_eq hF hP_inf hrestrict),
    fun hrestrict heq ↦ hrestrict (heq ▸ restrict_infPlaceExt hF hP_inf)⟩

variable (k F)

/-- The compositum ring `A = \mathcal{O}_F · \bar{\kappa}` inside `F' = F · \bar{\kappa}`,
generated over `\bar{\kappa}` by the image of `\mathcal{O}_F`. -/
def extRingOfIntegers (P_inf : Place k F) :
    Subalgebra (constClosure k F) (constExtField k F) :=
  Algebra.adjoin (constClosure k F)
    (algebraMap F (constExtField k F) '' (ringOfIntegers P_inf : Set F))

/-- Definitional formula for `extRingOfIntegers`. -/
theorem extRingOfIntegers_def (P_inf : Place k F) :
    extRingOfIntegers k F P_inf = Algebra.adjoin (constClosure k F)
      (algebraMap F (constExtField k F) '' (ringOfIntegers P_inf : Set F)) :=
  (rfl)

variable {k F}

/-- The image of `\mathcal{O}_F` in `F'` lies inside `A = \mathcal{O}_F · \bar{\kappa}`. -/
theorem algebraMap_mem_extRingOfIntegers {P_inf : Place k F} {f : F}
    (hf : f ∈ ringOfIntegers P_inf) :
    algebraMap F (constExtField k F) f ∈ extRingOfIntegers k F P_inf := by
  rw [extRingOfIntegers_def]
  exact Algebra.subset_adjoin ⟨f, hf, rfl⟩

/-- Identification of the compositum ring `A = \mathcal{O}_F · \bar{\kappa}` with the holomorphy
ring of functions regular away from `P'_\infty` when `k` is finite and `P_\infty` has degree one. -/
theorem extRingOfIntegers_eq_holomorphyRing [Finite k] (hF : IsFunctionField k F)
    {P_inf : Place k F} (hP_inf : P_inf.degree = 1) :
    extRingOfIntegers k F P_inf = holomorphyRing ({infPlaceExt hF hP_inf}ᶜ) := by
  apply le_antisymm
  · rw [extRingOfIntegers_def, Algebra.adjoin_le_iff]
    rintro _ ⟨f, hf, rfl⟩
    rw [SetLike.mem_coe, mem_holomorphyRing_iff]
    intro Q' hQ'
    have hrestrict : Q'.restrict k F ≠ P_inf :=
      (ne_infPlaceExt_iff_restrict_ne hF hP_inf Q').mp hQ'
    exact (mem_integers_restrict_iff k F Q' f).mp ((mem_ringOfIntegers_iff.mp hf) _ hrestrict)
  · intro z hz
    classical
    obtain ⟨L, hLfin, hzL⟩ := exists_finiteDimensional_constantSubfield_of_mem_constantCompositum
      (k := k) (k' := constClosure k F) (F := F) (F' := constExtField k F) (x := z)
      (by
        rw [constantCompositum_constClosure_constExtField_eq_top]
        exact IntermediateField.mem_top)
    let _ : FiniteDimensional k L := hLfin
    let E := constantCompositum F L (constExtField k F)
    let _ : Algebra L E := constantCompositumAlgebra F L (constExtField k F)
    have : IsScalarTower L E (constExtField k F) :=
      isScalarTower_constantCompositum F L (constExtField k F)
    have : IsScalarTower k L E :=
      isScalarTower_base_constantCompositum k F L (constExtField k F)
    have : Algebra.IsSeparable k L := inferInstance
    let _ : Algebra.IsAlgebraic F (constExtField k F) := isAlgebraic_constExtField
    have : Algebra.IsAlgebraic L (constClosure k F) :=
      Algebra.IsAlgebraic.tower_top (K := k) L
    have : Algebra.IsAlgebraic E (constExtField k F) :=
      Algebra.IsAlgebraic.tower_top (K := F) E
    have hE_top : constantCompositum F L E = ⊤ :=
      (constantCompositum_eq_top_iff F L (constExtField k F) E).mpr rfl
    have : FiniteDimensional F E := finiteDimensional_of_constantCompositum_eq_top (k := k) hE_top
    have : Algebra.IsIntegral L (constClosure k F) := Algebra.IsAlgebraic.isIntegral
    have : Algebra.IsIntegral E (constExtField k F) := Algebra.IsAlgebraic.isIntegral
    have hE_ff : IsFunctionField L E := hF.of_constantCompositum_eq_top hE_top
    have hF'_ff : IsFunctionField (constClosure k F) (constExtField k F) :=
      isFunctionField_constExtField hF
    have hex : IsIntegrallyClosedIn k F := P_inf.isIntegrallyClosedIn_of_degree_eq_one hP_inf
    let b := Module.finBasis k L
    let z_E : E := ⟨z, hzL⟩
    have hz_int : ∀ Q : Place k F, Q ≠ P_inf → IsIntegral Q.integers z_E := by
      intro Q hQP
      refine (Place.isIntegral_iff_forall_restrict_eq_mem_integers hE_ff Q).mpr fun R hRQ ↦ ?_
      obtain ⟨Q', hQ'R⟩ :=
        Place.restrict_surjective (k := L) (F := E) hF'_ff R
      dsimp only at hQ'R
      have hQ'ne : Q' ≠ infPlaceExt hF hP_inf := by
        rw [ne_infPlaceExt_iff_restrict_ne hF hP_inf]
        intro hQ'P
        apply hQP
        have h1 : (Q'.restrict L E).restrict k F = Q'.restrict k F := Place.restrict_restrict Q'
        rw [hQ'R, hRQ] at h1
        exact h1.trans hQ'P
      have hzQ' : z ∈ Q'.integers := mem_holomorphyRing_iff.mp hz Q' hQ'ne
      rw [← hQ'R]
      exact (mem_integers_restrict_iff L E Q' z_E).mpr hzQ'
    let B := constantBasis hex hE_top b
    have hc_mem : ∀ i, B.repr z_E i ∈ ringOfIntegers P_inf := by
      intro i
      rw [mem_ringOfIntegers_iff]
      intro Q hQP
      exact ((Place.isIntegralBasis_constantBasis hex hE_top b Q).isIntegral_iff_repr_mem.mp
        (hz_int Q hQP)) i
    have hz_eq : z = ∑ i, algebraMap (constClosure k F) (constExtField k F) (b i) *
        algebraMap F (constExtField k F) (B.repr z_E i) := by
      have hsum : z_E = ∑ i, B.repr z_E i • B i := (B.sum_repr z_E).symm
      have hcoe := congrArg (algebraMap E (constExtField k F)) hsum
      simp only [map_sum, Algebra.smul_def, map_mul, B, constantBasis_apply] at hcoe
      refine hcoe.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      have h1 : algebraMap E (constExtField k F) (algebraMap F E (B.repr z_E i)) =
          algebraMap F (constExtField k F) (B.repr z_E i) := rfl
      have h2 : algebraMap E (constExtField k F) (algebraMap L E (b i)) =
          algebraMap (constClosure k F) (constExtField k F) (b i : constClosure k F) := by
        rw [← IsScalarTower.algebraMap_apply L E (constExtField k F)]
        rfl
      rw [h1, h2, mul_comm]
    rw [hz_eq]
    refine sum_mem fun i _ ↦ mul_mem (algebraMap_mem _ (b i : constClosure k F)) ?_
    exact algebraMap_mem_extRingOfIntegers (hc_mem i)

/-- When `\kappa` is finite and `P_\infty` has degree one, membership in
`A = \mathcal{O}_F · \bar{\kappa}` is equivalent to having nonnegative order at every place
`Q' ≠ P'_\infty`. -/
theorem mem_extRingOfIntegers_iff_forall_ord_nonneg [Finite k] (hF : IsFunctionField k F)
    {P_inf : Place k F} (hP_inf : P_inf.degree = 1) {z : constExtField k F} :
    z ∈ extRingOfIntegers k F P_inf ↔
      ∀ Q' : Place (constClosure k F) (constExtField k F),
        Q' ≠ infPlaceExt hF hP_inf → 0 ≤ Q'.ord z := by
  rw [extRingOfIntegers_eq_holomorphyRing hF hP_inf, mem_holomorphyRing_iff_forall_ord_nonneg]
  simp

end InfinitePlaceAndRingA

section PoleOrderAndLemmas

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The order of the pole `d(g) = -\mathrm{ord}_{P'_\infty}(g)` at the unique infinite place
`P'_\infty` of `F' = F · \bar{\kappa}`. -/
def infPoleOrder (hF : IsFunctionField k F) {P_inf : Place k F} (hP_inf : P_inf.degree = 1)
    (g : constExtField k F) : ℤ :=
  -(infPlaceExt hF hP_inf).ord g

/-- Definitional formula for `infPoleOrder`. -/
theorem infPoleOrder_def (hF : IsFunctionField k F) {P_inf : Place k F}
    (hP_inf : P_inf.degree = 1) (g : constExtField k F) :
    infPoleOrder hF hP_inf g = -(infPlaceExt hF hP_inf).ord g :=
  (rfl)

/-- When `\kappa` is finite and `P_\infty` has degree one, for a nonzero element `g` of
`A = \mathcal{O}_F · \bar{\kappa}`, the pole order `d(g)` at `P'_\infty` vanishes if and only if
`g` belongs to `\bar{\kappa}`. -/
theorem infPoleOrder_eq_zero_iff_mem_range_algebraMap [Finite k] (hF : IsFunctionField k F)
    {P_inf : Place k F} (hP_inf : P_inf.degree = 1) {g : constExtField k F}
    (hgA : g ∈ extRingOfIntegers k F P_inf) (hg0 : g ≠ 0) :
    infPoleOrder hF hP_inf g = 0 ↔
      g ∈ Set.range (algebraMap (constClosure k F) (constExtField k F)) := by
  have hF'_ff : IsFunctionField (constClosure k F) (constExtField k F) :=
    isFunctionField_constExtField hF
  rw [infPoleOrder_def, neg_eq_zero]
  constructor
  · intro hord
    have hall : ∀ Q' : Place (constClosure k F) (constExtField k F), g ∈ Q'.integers := by
      intro Q'
      by_cases hQ' : Q' = infPlaceExt hF hP_inf
      · rw [hQ']
        exact (infPlaceExt hF hP_inf).mem_integers_iff_ord_nonneg.mpr hord.ge
      · exact Q'.mem_integers_iff_ord_nonneg.mpr
          ((mem_extRingOfIntegers_iff_forall_ord_nonneg hF hP_inf).mp hgA Q' hQ')
    have hmem : g ∈ holomorphyRing (Set.univ :
        Set (Place (constClosure k F) (constExtField k F))) :=
      mem_holomorphyRing_iff.mpr fun Q' _ ↦ hall Q'
    rw [holomorphyRing_univ hF'_ff, IntermediateField.mem_toSubalgebra,
      algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mpr
        isIntegrallyClosedIn_constClosure_constExtField,
      IntermediateField.mem_bot] at hmem
    exact hmem
  · rintro ⟨c, rfl⟩
    rcases eq_or_ne c 0 with rfl | _
    · exact absurd (map_zero _) hg0
    · have hc : IsAlgebraic (constClosure k F)
          (algebraMap (constClosure k F) (constExtField k F) c) :=
        isAlgebraic_algebraMap c
      exact (infPlaceExt hF hP_inf).ord_eq_zero_of_isAlgebraic hc

/-- For nonzero elements `f` and `g` of `F' = F · \bar{\kappa}`, the pole order at `P'_\infty`
is additive under multiplication: `d(f * g) = d(f) + d(g)`. -/
theorem infPoleOrder_mul (hF : IsFunctionField k F) {P_inf : Place k F}
    (hP_inf : P_inf.degree = 1) {f g : constExtField k F} (hf0 : f ≠ 0) (hg0 : g ≠ 0) :
    infPoleOrder hF hP_inf (f * g) = infPoleOrder hF hP_inf f + infPoleOrder hF hP_inf g := by
  simp only [infPoleOrder_def, (infPlaceExt hF hP_inf).ord_mul hf0 hg0, neg_add]

/-- Strict ultrametric property for `infPoleOrder`: if `d(f) < d(g)` for nonzero `f` and `g`,
then `g + f ≠ 0` and `d(g + f) = d(g)`. -/
theorem infPoleOrder_add_eq_left_of_lt (hF : IsFunctionField k F) {P_inf : Place k F}
    (hP_inf : P_inf.degree = 1) {f g : constExtField k F} (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (hlt : infPoleOrder hF hP_inf f < infPoleOrder hF hP_inf g) :
    g + f ≠ 0 ∧ infPoleOrder hF hP_inf (g + f) = infPoleOrder hF hP_inf g := by
  have hord : (infPlaceExt hF hP_inf).ord g < (infPlaceExt hF hP_inf).ord f := by
    simp only [infPoleOrder_def] at hlt
    omega
  have hne : g + f ≠ 0 := by
    intro hsum
    have hfg : f = -g := eq_neg_of_add_eq_zero_right hsum
    rw [hfg, Place.ord_neg] at hord
    exact lt_irrefl _ hord
  refine ⟨hne, ?_⟩
  rw [infPoleOrder_def, infPoleOrder_def,
    Place.ord_add_eq_min_of_ord_ne (infPlaceExt hF hP_inf) hg0 hf0 hord.ne]
  simp only [min_eq_left hord.le]

/-- When `\kappa` is finite and `P_\infty` has degree one, every nonzero element `f` of
`A = \mathcal{O}_F · \bar{\kappa}` satisfies `0 ≤ d(f)`, and `0 < d(f)` holds if and only if
`f ∉ \bar{\kappa}`. -/
theorem infPoleOrder_nonneg_and_pos_iff [Finite k] (hF : IsFunctionField k F)
    {P_inf : Place k F} (hP_inf : P_inf.degree = 1) {f : constExtField k F}
    (hfA : f ∈ extRingOfIntegers k F P_inf) (hf0 : f ≠ 0) :
    0 ≤ infPoleOrder hF hP_inf f ∧
      (0 < infPoleOrder hF hP_inf f ↔
        f ∉ Set.range (algebraMap (constClosure k F) (constExtField k F))) := by
  classical
  have hF'_ff : IsFunctionField (constClosure k F) (constExtField k F) :=
    isFunctionField_constExtField hF
  let D := Divisor.principal hF'_ff (Units.mk0 f hf0)
  have hdeg0 : Divisor.degree D = 0 := Divisor.degree_principal hF'_ff (Units.mk0 f hf0)
  have hsum : ∑ Q' ∈ D.support, D.coeff Q' * (Q'.degree : ℤ) = 0 := by
    simpa [Divisor.degree_eq_sum_support, TauCeti.AlgebraicGeometry.WeilDivisor.coeff] using hdeg0
  have hnonneg_terms : ∀ Q' ∈ D.support, Q' ≠ infPlaceExt hF hP_inf →
      0 ≤ D.coeff Q' * (Q'.degree : ℤ) := by
    intro Q' _ hQ'
    have hQ'ord : 0 ≤ D.coeff Q' := by
      rw [Divisor.coeff_principal, Units.val_mk0]
      exact (mem_extRingOfIntegers_iff_forall_ord_nonneg hF hP_inf).mp hfA Q' hQ'
    exact mul_nonneg hQ'ord (Int.natCast_nonneg Q'.degree)
  have hinf_le : D.coeff (infPlaceExt hF hP_inf) *
      ((infPlaceExt hF hP_inf).degree : ℤ) ≤ 0 := by
    by_cases hmem : infPlaceExt hF hP_inf ∈ D.support
    · have hrest : 0 ≤ ∑ Q' ∈ D.support.erase (infPlaceExt hF hP_inf),
          D.coeff Q' * (Q'.degree : ℤ) :=
        Finset.sum_nonneg fun Q' hQ' ↦
          hnonneg_terms Q' (Finset.mem_of_mem_erase hQ') (Finset.ne_of_mem_erase hQ')
      have hsplit := Finset.add_sum_erase D.support (fun Q' ↦ D.coeff Q' * (Q'.degree : ℤ)) hmem
      rw [hsum] at hsplit
      linarith
    · have hcoeff0 : D.coeff (infPlaceExt hF hP_inf) = 0 := by
        change D (infPlaceExt hF hP_inf) = 0
        exact Finsupp.notMem_support_iff.mp hmem
      simp [hcoeff0]
  have hdeg_pos : 0 < ((infPlaceExt hF hP_inf).degree : ℤ) := by
    exact_mod_cast (infPlaceExt hF hP_inf).one_le_degree_of_isFunctionField hF'_ff
  have hord_le : (infPlaceExt hF hP_inf).ord f ≤ 0 := by
    have hc := nonpos_of_mul_nonpos_left hinf_le hdeg_pos
    simpa [D, Divisor.coeff_principal] using hc
  have hnonneg : 0 ≤ infPoleOrder hF hP_inf f := by
    rw [infPoleOrder_def]
    omega
  refine ⟨hnonneg, ?_⟩
  rw [← infPoleOrder_eq_zero_iff_mem_range_algebraMap hF hP_inf hfA hf0]
  omega

/-- Over a field of characteristic `ℓ`, for any prime `p ≠ ℓ` and nonzero constant
`c₁ ∈ \bar{\kappa}`, any solution `Y ∈ F'` to `(Y + c₁)^p - Y^p = c₂` with `c₂ ∈ \bar{\kappa}`
already belongs to `\bar{\kappa}`. -/
theorem mem_range_algebraMap_of_add_pow_sub_pow_eq {ℓ p : ℕ} [CharP k ℓ] (hp : p.Prime)
    (hpℓ : p ≠ ℓ) {Y : constExtField k F} {c₁ c₂ : constClosure k F} (hc₁ : c₁ ≠ 0)
    (heq : (Y + algebraMap (constClosure k F) (constExtField k F) c₁) ^ p - Y ^ p =
      algebraMap (constClosure k F) (constExtField k F) c₂) :
    Y ∈ Set.range (algebraMap (constClosure k F) (constExtField k F)) := by
  let poly : Polynomial (constClosure k F) :=
    (Polynomial.X + Polynomial.C c₁) ^ p - Polynomial.X ^ p - Polynomial.C c₂
  have hpoly_aeval : Polynomial.aeval Y poly = 0 := by
    simp only [poly, map_sub, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    rw [heq, sub_self]
  have hp2 : 2 ≤ p := hp.two_le
  have hchar : CharP (constClosure k F) ℓ :=
    charP_of_injective_algebraMap (algebraMap k (constClosure k F)).injective ℓ
  have hp_ne : (p : constClosure k F) ≠ 0 := by
    intro h0
    rw [CharP.cast_eq_zero_iff (constClosure k F) ℓ] at h0
    rcases CharP.char_is_prime_or_zero (constClosure k F) ℓ with hℓp | rfl
    · exact hpℓ ((Nat.Prime.dvd_iff_eq hp hℓp.ne_one).mp h0)
    · simp only [Nat.zero_dvd] at h0
      exact hp.ne_zero h0
  have hcoeff : poly.coeff (p - 1) = (p : constClosure k F) * c₁ := by
    have hX1 : ((Polynomial.X + Polynomial.C c₁) ^ p).coeff (p - 1) =
        (p : constClosure k F) * c₁ := by
      rw [Polynomial.coeff_X_add_C_pow]
      have hp1 : p - (p - 1) = 1 := by omega
      have hc_eq : (p.choose (p - 1) : constClosure k F) = (p : constClosure k F) := by
        rw [Nat.choose_symm (by omega), Nat.choose_one_right]
      rw [hp1, pow_one, hc_eq, mul_comm]
    have hX2 : (Polynomial.X ^ p : Polynomial (constClosure k F)).coeff (p - 1) = 0 := by
      rw [Polynomial.coeff_X_pow]
      split_ifs with hcond
      · omega
      · rfl
    have hC2 : (Polynomial.C c₂ : Polynomial (constClosure k F)).coeff (p - 1) = 0 := by
      rw [Polynomial.coeff_C]
      split_ifs with hcond
      · omega
      · rfl
    simp only [poly, Polynomial.coeff_sub, hX1, hX2, hC2, sub_zero]
  have hpoly_ne : poly ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hcoeff
    exact mul_ne_zero hp_ne hc₁ hcoeff.symm
  have halg : IsAlgebraic (constClosure k F) Y := ⟨poly, hpoly_ne, hpoly_aeval⟩
  exact isAlgebraic_iff_mem_range_algebraMap_constClosure.mp halg
where
  isAlgebraic_iff_mem_range_algebraMap_constClosure :
      IsAlgebraic (constClosure k F) Y ↔
        Y ∈ Set.range (algebraMap (constClosure k F) (constExtField k F)) := by
    have h := (isIntegrallyClosedIn_iff_forall_isAlgebraic.mp
      (isIntegrallyClosedIn_constClosure_constExtField (k := k) (F := F))) Y
    exact ⟨h, fun ⟨c, hc⟩ ↦ hc ▸ isAlgebraic_algebraMap c⟩

/-- An element `x : F` maps into `\bar{\kappa}` inside `F'` if and only if `x` already lies in
`k`. -/
theorem algebraMap_mem_range_iff (hF : IsFunctionField k F) {P_inf : Place k F}
    (hP_inf : P_inf.degree = 1) {x : F} :
    algebraMap F (constExtField k F) x ∈
        Set.range (algebraMap (constClosure k F) (constExtField k F)) ↔
      x ∈ Set.range (algebraMap k F) :=
  let _ : Algebra.IsAlgebraic F (constExtField k F) := isAlgebraic_constExtField
  hF.algebraMap_mem_range_algebraMap_iff (isFunctionField_constExtField hF)
    (P_inf.isIntegrallyClosedIn_of_degree_eq_one hP_inf)

end PoleOrderAndLemmas

end Papers.arxiv_2206_14027
