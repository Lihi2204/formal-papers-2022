module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Oyem, Temitope Gbolahan Jaiyeola,
   "Parastrophes and Cosets of Soft Quasigroups", arXiv:2207.06582,
   https://arxiv.org/abs/2207.06582. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2207_06582.Parastrophes

/-!
# Cosets, Quotients, Orders, and Means of Soft Quasigroups

Formalization of the coset, quotient, order, and mean results in Section 3.2 of Oyem and
Jaiyéọlá (`arXiv:2207.06582`):
- Left and right coset families of a distributive soft quasigroup are families of distributive soft
  quasigroups (`lem3_2_cosetFamily_distributive`).
- Isomorphism and normality preservation for left and right coset families of distributive and
  normal distributive soft quasigroups (`thm3_4_cosetFamily_iso_and_normal`).
- Left and right quotients of a normal soft quasigroup (`quotientOfNormal`,
  `softLeftQuotient`, `softRightQuotient`), proof that for a normal distributive soft quasigroup
  each quotient is a distributive quasigroup in canonical bijection with the corresponding coset
  family (`thm3_5_normal_distributive_quotient`), and an explicit counterexample over `AffineGF4`
  showing that such quotients need not be commutative (`thm3_5_not_necessarily_commutative`).
- Parastrophe invariance of the order, distinct-subquasigroup order, arithmetic mean, and
  geometric mean of a finite soft quasigroup across all five parastrophes
  (`thm3_6_parastrophe_order_and_means`), as well as the arithmetic-geometric mean inequality and
  its invariance across parastrophes (`rem3_4_parastrophe_am_gm_ineq`).

## Main declarations

- `Papers.arxiv_2207_06582.lem3_2_cosetFamily_distributive`:
  Lemma 3.3: `(F_Q^ρ, A)` and `(F_Q^λ, A)` are families of distributive soft
  quasigroups.
- `Papers.arxiv_2207_06582.thm3_4_cosetFamily_iso_and_normal`:
  Theorem 3.4: `(F, A)_Q ≅ (_x F^λ, A)_Q ≅ (F_x^ρ, A)_Q` and normality of coset
  families when `(F, A)_Q` is normal.
- `Papers.arxiv_2207_06582.quotientOfNormal`,
  `Papers.arxiv_2207_06582.softLeftQuotient`,
  `Papers.arxiv_2207_06582.softRightQuotient`,
  `Papers.arxiv_2207_06582.thm3_5_normal_distributive_quotient`:
  repaired quotient theorem for normal distributive soft quasigroups.
- `Papers.arxiv_2207_06582.thm3_5_not_necessarily_commutative`:
  counterexample over `Quasigroup.AffineGF4` showing `Q / F(a)` need not be commutative.
- `Papers.arxiv_2207_06582.softOrder`,
  `Papers.arxiv_2207_06582.softDistinctOrder`,
  `Papers.arxiv_2207_06582.softArithmeticMean`,
  `Papers.arxiv_2207_06582.softGeometricMean`,
  `Papers.arxiv_2207_06582.thm3_6_parastrophe_order_and_means`,
  `Papers.arxiv_2207_06582.rem3_4_parastrophe_am_gm_ineq`:
  Theorem 3.6 and Remark 3.3: equality of order, arithmetic mean, and geometric
  mean across all six parastrophes, and AM-GM inequality invariance across parastrophes.

## Source correspondence

`main.tex` (`arXiv:2207.06582`, submitted 2022-07-13):
- Section 3.2, Lemma 3.3 (lines 753–758): `lem3_2_cosetFamily_distributive`.
- Section 3.2, Theorem 3.4 (lines 767–785): `thm3_4_cosetFamily_iso_and_normal`.
- Section 3.2, Definition & Theorem 3.5 (lines 787–802): `quotientOfNormal`, `softLeftQuotient`,
  `softRightQuotient`, `thm3_5_normal_distributive_quotient`, `thm3_5_not_necessarily_commutative`.
- Section 3.2, Definitions, Theorem 3.6, & Remark 3.3 (lines 804–839):
  `softOrder`, `softDistinctOrder`, `softArithmeticMean`, `softGeometricMean`,
  `thm3_6_parastrophe_order_and_means`, `rem3_4_parastrophe_am_gm_ineq`.
-/

public section

namespace Papers.arxiv_2207_06582

open Quasigroup

/-! ### Coset Families of Distributive and Normal Soft Quasigroups -/

section CosetFamilies

/-- **Lemma 3.3**: Let `(F, A)_Q` be a distributive soft quasigroup. Then both
`(F_Q^ρ, A) = {(F_x^ρ, A)_Q}_{x ∈ Q}` and `(F_Q^λ, A) = {(_x F^λ, A)_Q}_{x ∈ Q}` are families of
distributive soft quasigroups. -/
theorem lem3_2_cosetFamily_distributive {Q : Type*} [Quasigroup Q] {E : Type*}
    {F : ParamSoftSet Q E} (hF : IsDistributiveSoftQuasigroup Q F) :
    (∀ x : Q, IsDistributiveSoftQuasigroup Q (rightCosetFamily F x)) ∧
    (∀ x : Q, IsDistributiveSoftQuasigroup Q (leftCosetFamily F x)) := by
  obtain ⟨hQ, hSq⟩ := isDistributiveSoftQuasigroup_iff.mp hF
  rw [isSoftQuasigroup_iff] at hSq
  refine ⟨fun x ↦ isDistributiveSoftQuasigroup_iff.mpr
      ⟨hQ, isSoftQuasigroup_iff.mpr fun a ha ↦ ?_⟩,
    fun x ↦ isDistributiveSoftQuasigroup_iff.mpr
      ⟨hQ, isSoftQuasigroup_iff.mpr fun a ha ↦ ?_⟩⟩
  · rw [rightCosetFamily_apply, rightCosetSoftSet_params] at ha
    rw [rightCosetFamily_apply, rightCosetSoftSet_apply]
    exact hQ.isSubquasigroup_rightCoset (hSq a ha) x
  · rw [leftCosetFamily_apply, leftCosetSoftSet_params] at ha
    rw [leftCosetFamily_apply, leftCosetSoftSet_apply]
    exact hQ.isSubquasigroup_leftCoset (hSq a ha) x

/-- **Lemma 3.3**: alias for `lem3_2_cosetFamily_distributive` matching the
printed numbering Lemma 3.3. -/
abbrev lem3_3_cosetFamily_distributive := @lem3_2_cosetFamily_distributive

/-- **Theorem 3.4**: Let `(F, A)_Q` be a distributive soft quasigroup. Then:
1. `(F, A)_Q ≅ (_x F^λ, A)_Q ≅ (F_x^ρ, A)_Q` for any fixed `x ∈ Q`, and
   `(F_Q^ρ, A) ≅ (F_Q^λ, A)` parameterwise.
2. If `(F, A)_Q` is a normal soft quasigroup, then `(F_Q^ρ, A)` and `(F_Q^λ, A)` are isomorphic
   families of normal soft quasigroups. -/
theorem thm3_4_cosetFamily_iso_and_normal {Q : Type*} [Quasigroup Q] {E : Type*}
    {F : ParamSoftSet Q E} (hF : IsDistributiveSoftQuasigroup Q F) :
    (∀ x : Q,
      IsSoftQuasigroupIso Q F (leftCosetSoftSet F x) ∧
      IsSoftQuasigroupIso Q F (rightCosetSoftSet F x) ∧
      IsSoftQuasigroupIso Q (rightCosetFamily F x) (leftCosetFamily F x)) ∧
    (IsNormalSoftQuasigroup Q F →
      ∀ x : Q,
        IsNormalSoftQuasigroup Q (rightCosetFamily F x) ∧
        IsNormalSoftQuasigroup Q (leftCosetFamily F x) ∧
        IsSoftQuasigroupIso Q (rightCosetFamily F x) (leftCosetFamily F x)) := by
  obtain ⟨hQ, hSq⟩ := isDistributiveSoftQuasigroup_iff.mp hF
  rw [isSoftQuasigroup_iff] at hSq
  have hIsoL : ∀ x : Q, IsSoftQuasigroupIso Q F (leftCosetSoftSet F x) := fun x ↦
    isSoftQuasigroupIso_iff.mpr ⟨(leftCosetSoftSet_params F x).symm, fun a ha ↦ by
      rw [leftCosetSoftSet_apply]
      exact ⟨hSq a ha, hQ.isSubquasigroup_leftCoset (hSq a ha) x,
        ⟨hQ.leftCosetMulEquiv (hSq a ha) x⟩⟩⟩
  have hIsoR : ∀ x : Q, IsSoftQuasigroupIso Q F (rightCosetSoftSet F x) := fun x ↦
    isSoftQuasigroupIso_iff.mpr ⟨(rightCosetSoftSet_params F x).symm, fun a ha ↦ by
      rw [rightCosetSoftSet_apply]
      exact ⟨hSq a ha, hQ.isSubquasigroup_rightCoset (hSq a ha) x,
        ⟨hQ.rightCosetMulEquiv (hSq a ha) x⟩⟩⟩
  have hIsoRL : ∀ x : Q, IsSoftQuasigroupIso Q (rightCosetFamily F x) (leftCosetFamily F x) := by
    intro x
    rw [rightCosetFamily_apply, leftCosetFamily_apply]
    exact (hIsoR x).symm.trans (hIsoL x)
  refine ⟨fun x ↦ ⟨hIsoL x, hIsoR x, hIsoRL x⟩, fun hNorm x ↦ ?_⟩
  obtain ⟨_, hNormSub⟩ := isNormalSoftQuasigroup_iff.mp hNorm
  refine ⟨isNormalSoftQuasigroup_iff.mpr
      ⟨(isDistributiveSoftQuasigroup_iff.mp ((lem3_2_cosetFamily_distributive hF).1 x)).2,
       fun a ha ↦ by
         rw [rightCosetFamily_apply, rightCosetSoftSet_params] at ha
         rw [rightCosetFamily_apply, rightCosetSoftSet_apply]
         exact hQ.isNormalSubquasigroup_rightCoset (hNormSub a ha) x⟩,
    isNormalSoftQuasigroup_iff.mpr
      ⟨(isDistributiveSoftQuasigroup_iff.mp ((lem3_2_cosetFamily_distributive hF).2 x)).2,
       fun a ha ↦ by
         rw [leftCosetFamily_apply, leftCosetSoftSet_params] at ha
         rw [leftCosetFamily_apply, leftCosetSoftSet_apply]
         exact hQ.isNormalSubquasigroup_leftCoset (hNormSub a ha) x⟩,
    hIsoRL x⟩

/-- **Theorem 3.4** (family isomorphism form): for a distributive soft quasigroup
`(F, A)_Q`, the right and left coset families `(F_Q^ρ, A)` and `(F_Q^λ, A)` are isomorphic as
indexed families (`IsSoftQuasigroupFamilyIso`), and `(F_x^ρ, A)_Q ≅ (_y F^λ, A)_Q` for all
`x, y : Q`. -/
theorem thm3_4_cosetFamily_familyIso {Q : Type*} [Quasigroup Q] {E : Type*}
    {F : ParamSoftSet Q E} (hF : IsDistributiveSoftQuasigroup Q F) :
    IsSoftQuasigroupFamilyIso Q (rightCosetFamily F) (leftCosetFamily F) ∧
    ∀ x y : Q, IsSoftQuasigroupIso Q (rightCosetFamily F x) (leftCosetFamily F y) := by
  have hPart := (thm3_4_cosetFamily_iso_and_normal hF).1
  refine ⟨isSoftQuasigroupFamilyIso_iff.mpr ⟨Equiv.refl Q, fun x ↦ (hPart x).2.2⟩, fun x y ↦ ?_⟩
  rw [rightCosetFamily_apply, leftCosetFamily_apply]
  exact (hPart x).2.1.symm.trans (hPart y).1

end CosetFamilies

/-! ### Left and Right Quotients of Normal Distributive Soft Quasigroups -/

section Quotients

/-- Chosen normal congruence witnessing `Quasigroup.IsNormalSubquasigroup Q H`. -/
noncomputable def normalCongruenceOf {Q : Type*} [Quasigroup Q] {H : Set Q}
    (hH : Quasigroup.IsNormalSubquasigroup Q H) : Q → Q → Prop :=
  hH.2.choose

/-- Proof that `normalCongruenceOf hH` is a normal congruence on `Q`. -/
theorem isNormalCongruence_normalCongruenceOf {Q : Type*} [Quasigroup Q] {H : Set Q}
    (hH : Quasigroup.IsNormalSubquasigroup Q H) :
    Quasigroup.IsNormalCongruence (normalCongruenceOf hH) :=
  hH.2.choose_spec.1

/-- Representative element `e ∈ Q` such that `H = {x | normalCongruenceOf hH x e}`. -/
noncomputable def normalRepOf {Q : Type*} [Quasigroup Q] {H : Set Q}
    (hH : Quasigroup.IsNormalSubquasigroup Q H) : Q :=
  hH.2.choose_spec.2.choose

/-- Characterization of `H` as an equivalence class of `normalCongruenceOf hH`. -/
theorem normalClass_eq {Q : Type*} [Quasigroup Q] {H : Set Q}
    (hH : Quasigroup.IsNormalSubquasigroup Q H) :
    H = {x : Q | normalCongruenceOf hH x (normalRepOf hH)} :=
  hH.2.choose_spec.2.choose_spec

/-- Uniqueness of the normal congruence witnessing a normal subquasigroup `H ◁ Q`: any normal
congruence `r` having `H = {x | r x e}` for some `e : Q` coincides with `normalCongruenceOf hH`. -/
theorem normalCongruenceOf_eq {Q : Type*} [Quasigroup Q] {H : Set Q}
    (hH : Quasigroup.IsNormalSubquasigroup Q H) {r : Q → Q → Prop}
    (hr : Quasigroup.IsNormalCongruence r) {e : Q} (hHe : H = {x : Q | r x e}) :
    normalCongruenceOf hH = r := by
  let e₀ : Q := normalRepOf hH
  let r₀ : Q → Q → Prop := normalCongruenceOf hH
  have hr₀ : Quasigroup.IsNormalCongruence r₀ := isNormalCongruence_normalCongruenceOf hH
  have hHe₀ : H = {x : Q | r₀ x e₀} := normalClass_eq hH
  have he₀_mem : e₀ ∈ H := by
    rw [hHe₀]
    exact hr₀.1.refl e₀
  have he₀e : r e₀ e := by
    rw [hHe] at he₀_mem
    exact he₀_mem
  ext a b
  let y : Q := Quasigroup.ldiv b e₀
  have hby : b * y = e₀ := Quasigroup.mul_ldiv_cancel b e₀
  constructor
  · intro hab
    have hay : r₀ (a * y) e₀ := by
      rw [← hby]
      exact hr₀.2.2.2 hab (hr₀.1.refl y)
    have hay_mem : a * y ∈ H := by
      rw [hHe₀]
      exact hay
    have hay_r : r (a * y) e := by
      rw [hHe] at hay_mem
      exact hay_mem
    have hby_r : r (b * y) e := by
      rw [hby]
      exact he₀e
    exact hr.2.2.1 (c := y) (hr.1.trans hay_r (hr.1.symm hby_r))
  · intro hab
    have hay_r : r (a * y) e := by
      have h1 : r (a * y) (b * y) := hr.2.2.2 hab (hr.1.refl y)
      rw [hby] at h1
      exact hr.1.trans h1 he₀e
    have hay_mem : a * y ∈ H := by
      rw [hHe]
      exact hay_r
    have hay_r₀ : r₀ (a * y) e₀ := by
      have hmem := hay_mem
      rw [hHe₀] at hmem
      exact hmem
    have hay_r₀' : r₀ (a * y) (b * y) := by
      rw [hby]
      exact hay_r₀
    exact hr₀.2.2.1 (c := y) hay_r₀'

/-- The quotient quasigroup `Q / H` associated to a normal subquasigroup `H ◁ Q`. -/
@[expose] noncomputable def quotientOfNormal {Q : Type*} [Quasigroup Q] {H : Set Q}
    (hH : Quasigroup.IsNormalSubquasigroup Q H) : Type _ :=
  Quasigroup.Quotient (isNormalCongruence_normalCongruenceOf hH)

/-- Definitional unfolding of `quotientOfNormal`. -/
theorem quotientOfNormal_def {Q : Type*} [Quasigroup Q] {H : Set Q}
    (hH : Quasigroup.IsNormalSubquasigroup Q H) :
    quotientOfNormal hH = Quasigroup.Quotient (isNormalCongruence_normalCongruenceOf hH) := rfl

/-- Canonical `Quasigroup` instance on `quotientOfNormal hH`. -/
noncomputable instance instQuasigroupQuotientOfNormal {Q : Type*} [Quasigroup Q] {H : Set Q}
    (hH : Quasigroup.IsNormalSubquasigroup Q H) : Quasigroup (quotientOfNormal hH) :=
  Quasigroup.Quotient.instQuasigroup (isNormalCongruence_normalCongruenceOf hH)

/-- When `Q` is distributive, `quotientOfNormal hH` is a distributive quasigroup. -/
theorem isDistributive_quotientOfNormal {Q : Type*} [Quasigroup Q]
    (hQ : Quasigroup.IsDistributive Q) {H : Set Q} (hH : Quasigroup.IsNormalSubquasigroup Q H) :
    Quasigroup.IsDistributive (quotientOfNormal hH) :=
  hQ.isDistributive_quotient (isNormalCongruence_normalCongruenceOf hH)

/-- Canonical bijection between `quotientOfNormal hH` and the set of left cosets
`{x * H | x ∈ Q}`. -/
noncomputable def equivLeftCosetsOfNormal {Q : Type*} [Quasigroup Q] {H : Set Q}
    (hH : Quasigroup.IsNormalSubquasigroup Q H) :
    quotientOfNormal hH ≃ Set.range (fun x : Q ↦ Quasigroup.leftCoset x H) :=
  Quasigroup.Quotient.equivLeftCosets (isNormalCongruence_normalCongruenceOf hH) (normalClass_eq hH)

/-- Canonical bijection between `quotientOfNormal hH` and the set of right cosets
`{H * x | x ∈ Q}`. -/
noncomputable def equivRightCosetsOfNormal {Q : Type*} [Quasigroup Q] {H : Set Q}
    (hH : Quasigroup.IsNormalSubquasigroup Q H) :
    quotientOfNormal hH ≃ Set.range (fun x : Q ↦ Quasigroup.rightCoset H x) :=
  Quasigroup.Quotient.equivRightCosets (isNormalCongruence_normalCongruenceOf hH)
    (normalClass_eq hH)

/-- Carrier of the left coset quotient `{x * H | x ∈ Q}` of `Q` by a subset `H`. -/
@[expose] def LeftCosetQuotient {Q : Type*} [Quasigroup Q] (H : Set Q) : Type _ :=
  Set.range (fun x : Q ↦ Quasigroup.leftCoset x H)

/-- Definitional unfolding of `LeftCosetQuotient`. -/
theorem LeftCosetQuotient_def {Q : Type*} [Quasigroup Q] (H : Set Q) :
    LeftCosetQuotient H = Set.range (fun x : Q ↦ Quasigroup.leftCoset x H) := rfl

/-- Carrier of the right coset quotient `{H * x | x ∈ Q}` of `Q` by a subset `H`. -/
@[expose] def RightCosetQuotient {Q : Type*} [Quasigroup Q] (H : Set Q) : Type _ :=
  Set.range (fun x : Q ↦ Quasigroup.rightCoset H x)

/-- Definitional unfolding of `RightCosetQuotient`. -/
theorem RightCosetQuotient_def {Q : Type*} [Quasigroup Q] (H : Set Q) :
    RightCosetQuotient H = Set.range (fun x : Q ↦ Quasigroup.rightCoset H x) := rfl

/-- Transport a `Quasigroup` structure along an equivalence `e : α ≃ β`. -/
@[instance_reducible]
noncomputable def quasigroupTransportOfEquiv {α β : Type*} [Quasigroup α] (e : α ≃ β) :
    Quasigroup β where
  mul x y := e (e.symm x * e.symm y)
  ldiv x y := e (Quasigroup.ldiv (e.symm x) (e.symm y))
  rdiv x y := e (Quasigroup.rdiv (e.symm x) (e.symm y))
  mul_ldiv_cancel x y := by
    change e (e.symm x * e.symm (e (Quasigroup.ldiv (e.symm x) (e.symm y)))) = y
    rw [Equiv.symm_apply_apply, Quasigroup.mul_ldiv_cancel, Equiv.apply_symm_apply]
  ldiv_mul_cancel x y := by
    change e (Quasigroup.ldiv (e.symm x) (e.symm (e (e.symm x * e.symm y)))) = y
    rw [Equiv.symm_apply_apply, Quasigroup.ldiv_mul_cancel, Equiv.apply_symm_apply]
  rdiv_mul_cancel x y := by
    change e (e.symm (e (Quasigroup.rdiv (e.symm x) (e.symm y))) * e.symm y) = x
    rw [Equiv.symm_apply_apply, Quasigroup.rdiv_mul_cancel, Equiv.apply_symm_apply]
  mul_rdiv_cancel x y := by
    change e (Quasigroup.rdiv (e.symm (e (e.symm x * e.symm y))) (e.symm y)) = x
    rw [Equiv.symm_apply_apply, Quasigroup.mul_rdiv_cancel, Equiv.apply_symm_apply]

private theorem isDistributive_transportOfEquiv {α β : Type*} [Quasigroup α]
    (hα : Quasigroup.IsDistributive α) (e : α ≃ β) :
    @Quasigroup.IsDistributive β (@Quasigroup.toMul β (quasigroupTransportOfEquiv e)) := by
  let _ : Quasigroup β := quasigroupTransportOfEquiv e
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · change e (e.symm x * e.symm (e (e.symm y * e.symm z))) =
      e (e.symm (e (e.symm x * e.symm y)) * e.symm (e (e.symm x * e.symm z)))
    simp only [Equiv.symm_apply_apply, hα.1 (e.symm x) (e.symm y) (e.symm z)]
  · change e (e.symm (e (e.symm y * e.symm z)) * e.symm x) =
      e (e.symm (e (e.symm y * e.symm x)) * e.symm (e (e.symm z * e.symm x)))
    simp only [Equiv.symm_apply_apply, hα.2 (e.symm x) (e.symm y) (e.symm z)]

/-- Canonical `Quasigroup` structure on `LeftCosetQuotient H` transported along
`equivLeftCosetsOfNormal hH`. -/
@[instance_reducible]
noncomputable def instQuasigroupLeftCosetQuotient {Q : Type*} [Quasigroup Q] {H : Set Q}
    (hH : Quasigroup.IsNormalSubquasigroup Q H) : Quasigroup (LeftCosetQuotient H) :=
  quasigroupTransportOfEquiv
    (equivLeftCosetsOfNormal hH : quotientOfNormal hH ≃ LeftCosetQuotient H)

/-- Canonical `Quasigroup` structure on `RightCosetQuotient H` transported along
`equivRightCosetsOfNormal hH`. -/
@[instance_reducible]
noncomputable def instQuasigroupRightCosetQuotient {Q : Type*} [Quasigroup Q] {H : Set Q}
    (hH : Quasigroup.IsNormalSubquasigroup Q H) : Quasigroup (RightCosetQuotient H) :=
  quasigroupTransportOfEquiv
    (equivRightCosetsOfNormal hH : quotientOfNormal hH ≃ RightCosetQuotient H)

/-- When `Q` is distributive and `H ◁ Q`, `LeftCosetQuotient H` is a distributive quasigroup. -/
theorem isDistributive_leftCosetQuotient {Q : Type*} [Quasigroup Q]
    (hQ : Quasigroup.IsDistributive Q) {H : Set Q} (hH : Quasigroup.IsNormalSubquasigroup Q H) :
    @Quasigroup.IsDistributive (LeftCosetQuotient H)
      (@Quasigroup.toMul (LeftCosetQuotient H) (instQuasigroupLeftCosetQuotient hH)) :=
  isDistributive_transportOfEquiv (β := LeftCosetQuotient H)
    (isDistributive_quotientOfNormal hQ hH) (equivLeftCosetsOfNormal hH)

/-- When `Q` is distributive and `H ◁ Q`, `RightCosetQuotient H` is a distributive quasigroup. -/
theorem isDistributive_rightCosetQuotient {Q : Type*} [Quasigroup Q]
    (hQ : Quasigroup.IsDistributive Q) {H : Set Q} (hH : Quasigroup.IsNormalSubquasigroup Q H) :
    @Quasigroup.IsDistributive (RightCosetQuotient H)
      (@Quasigroup.toMul (RightCosetQuotient H) (instQuasigroupRightCosetQuotient hH)) :=
  isDistributive_transportOfEquiv (β := RightCosetQuotient H)
    (isDistributive_quotientOfNormal hQ hH) (equivRightCosetsOfNormal hH)

/-- **Theorem 2.10 (Repaired)**: If `H ◁ Q` is a normal subquasigroup of a
distributive quasigroup `Q`, then the quotient quasigroup `Q / H` is a distributive quasigroup. -/
theorem thm2_10_normal_distributive_quotient {Q : Type*} [Quasigroup Q]
    (hQ : Quasigroup.IsDistributive Q) {H : Set Q} (hH : Quasigroup.IsNormalSubquasigroup Q H) :
    Quasigroup.IsDistributive (quotientOfNormal hH) :=
  isDistributive_quotientOfNormal hQ hH

/-- **Disproof of commutativity in Theorem 2.10**: over `Quasigroup.AffineGF4`,
the singleton `H = {⟨0, 0⟩}` is a normal subquasigroup with distributive quotient
`quotientOfNormal hH`, yet multiplication in `quotientOfNormal hH` is not commutative. -/
theorem thm2_10_not_necessarily_commutative :
    ∃ (H : Set Quasigroup.AffineGF4) (hH : Quasigroup.IsNormalSubquasigroup Quasigroup.AffineGF4 H),
      Quasigroup.IsDistributive (quotientOfNormal hH) ∧
      ¬ ∀ u v : quotientOfNormal hH, u * v = v * u := by
  let e0 : Quasigroup.AffineGF4 := ⟨0, 0⟩
  have hSub :
      Quasigroup.IsSubquasigroup Quasigroup.AffineGF4 ({e0} : Set Quasigroup.AffineGF4) := by
    refine ⟨⟨e0, rfl⟩, ?_, ?_, ?_⟩
    · rintro _ _ rfl rfl; decide
    · rintro _ _ rfl rfl; decide
    · rintro _ _ rfl rfl; decide
  have hEqCong : Quasigroup.IsNormalCongruence (fun x y : Quasigroup.AffineGF4 ↦ x = y) :=
    ⟨⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩,
     fun {_ _ _} h ↦ Quasigroup.mul_left_cancel h,
     fun {_ _ _} h ↦ Quasigroup.mul_right_cancel h,
     fun {_ _ _ _} hab hcd ↦ hab ▸ hcd ▸ rfl⟩
  have hNorm :
      Quasigroup.IsNormalSubquasigroup Quasigroup.AffineGF4 ({e0} : Set Quasigroup.AffineGF4) :=
    ⟨hSub, (· = ·), hEqCong, e0, by ext x; simp⟩
  have hDist : Quasigroup.IsDistributive (quotientOfNormal hNorm) :=
    thm2_10_normal_distributive_quotient Quasigroup.AffineGF4.isDistributive hNorm
  have hNotComm : ¬ ∀ u v : quotientOfNormal hNorm, u * v = v * u := by
    intro hComm
    have hrEq : normalCongruenceOf hNorm = (· = ·) :=
      normalCongruenceOf_eq hNorm hEqCong (e := e0) (by ext x; simp)
    let x0 : Quasigroup.AffineGF4 := ⟨1, 0⟩
    let y0 : Quasigroup.AffineGF4 := ⟨0, 1⟩
    let hr := isNormalCongruence_normalCongruenceOf hNorm
    have hq : Quasigroup.Quotient.mk hr (x0 * y0) = Quasigroup.Quotient.mk hr (y0 * x0) :=
      hComm (Quasigroup.Quotient.mk hr x0) (Quasigroup.Quotient.mk hr y0)
    have hrel : normalCongruenceOf hNorm (x0 * y0) (y0 * x0) :=
      Quasigroup.Quotient.exact hr hq
    rw [hrEq] at hrel
    exact absurd hrel (by decide)
  exact ⟨{e0}, hNorm, hDist, hNotComm⟩

/-- **Definition 3.8 (Left quotient of a normal soft quasigroup)**: the family
`{Q / F(a)}_{a ∈ A}` indexed by active parameters `a ∈ A`. -/
noncomputable abbrev softLeftQuotient {Q : Type*} [Quasigroup Q] {E : Type*}
    (F : ParamSoftSet Q E) (hF : IsNormalSoftQuasigroup Q F) (a : F.params) : Type _ :=
  quotientOfNormal ((isNormalSoftQuasigroup_iff.mp hF).2 a.1 a.2)

/-- **Definition 3.8 (Right quotient of a normal soft quasigroup)**: the family
`{Q \ F(a)}_{a ∈ A}` indexed by active parameters `a ∈ A`. -/
noncomputable abbrev softRightQuotient {Q : Type*} [Quasigroup Q] {E : Type*}
    (F : ParamSoftSet Q E) (hF : IsNormalSoftQuasigroup Q F) (a : F.params) : Type _ :=
  quotientOfNormal ((isNormalSoftQuasigroup_iff.mp hF).2 a.1 a.2)

/-- **Theorem 3.5 (Repaired)**: Let `(F, A)_Q` be a normal and distributive soft quasigroup.
Then:
1. For every `a ∈ A`, the left quotient `Q / F(a)` is a distributive quasigroup and stands in
   canonical bijection with the left coset family `{(_x F^λ)(a) | x ∈ Q}` at parameter `a`.
2. For every `a ∈ A`, the right quotient `Q \ F(a)` is a distributive quasigroup and stands in
   canonical bijection with the right coset family `{(F_x^ρ)(a) | x ∈ Q}` at parameter `a`.
(Note: the quotient quasigroups need not be commutative; see
`thm3_5_not_necessarily_commutative`.) -/
theorem thm3_5_normal_distributive_quotient {Q : Type*} [Quasigroup Q] {E : Type*}
    {F : ParamSoftSet Q E} (hDist : IsDistributiveSoftQuasigroup Q F)
    (hNorm : IsNormalSoftQuasigroup Q F) :
    (∀ a : F.params,
      Quasigroup.IsDistributive (softLeftQuotient F hNorm a) ∧
      Nonempty (softLeftQuotient F hNorm a ≃
        Set.range (fun x : Q ↦ leftCosetFamily F x a.1))) ∧
    (∀ a : F.params,
      Quasigroup.IsDistributive (softRightQuotient F hNorm a) ∧
      Nonempty (softRightQuotient F hNorm a ≃
        Set.range (fun x : Q ↦ rightCosetFamily F x a.1))) := by
  have hQ : Quasigroup.IsDistributive Q := (isDistributiveSoftQuasigroup_iff.mp hDist).1
  have hNormSub := (isNormalSoftQuasigroup_iff.mp hNorm).2
  refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
  · simp only [leftCosetFamily_apply, leftCosetSoftSet_apply]
    exact ⟨isDistributive_quotientOfNormal hQ (hNormSub a.1 a.2),
      ⟨equivLeftCosetsOfNormal (hNormSub a.1 a.2)⟩⟩
  · simp only [rightCosetFamily_apply, rightCosetSoftSet_apply]
    exact ⟨isDistributive_quotientOfNormal hQ (hNormSub a.1 a.2),
      ⟨equivRightCosetsOfNormal (hNormSub a.1 a.2)⟩⟩

/-- **Counterexample to commutativity in Theorem 2.10 and Section 3 Theorem**: over the 4-element
non-commutative distributive quasigroup `Q = Quasigroup.AffineGF4`, the constant singleton soft set
`F(()) = {⟨0, 0⟩}` on `A = Set.univ : Set PUnit` is a normal and distributive soft quasigroup,
yet neither `softLeftQuotient F hNorm ⟨(), trivial⟩` nor
`softRightQuotient F hNorm ⟨(), trivial⟩` is commutative. -/
theorem thm3_5_not_necessarily_commutative :
    ∃ (F : ParamSoftSet Quasigroup.AffineGF4 PUnit.{1}),
      IsDistributiveSoftQuasigroup Quasigroup.AffineGF4 F ∧
      ∃ (hNorm : IsNormalSoftQuasigroup Quasigroup.AffineGF4 F)
        (a : F.params),
        (¬ ∀ u v : softLeftQuotient F hNorm a, u * v = v * u) ∧
        (¬ ∀ u v : softRightQuotient F hNorm a, u * v = v * u) := by
  obtain ⟨H, hH, _, hNotComm⟩ := thm2_10_not_necessarily_commutative
  let F : ParamSoftSet Quasigroup.AffineGF4 PUnit.{1} := ⟨⟨fun _ ↦ H⟩, Set.univ⟩
  have hSq : IsSoftQuasigroup Quasigroup.AffineGF4 F :=
    isSoftQuasigroup_iff.mpr fun _ _ ↦ hH.1
  have hDist : IsDistributiveSoftQuasigroup Quasigroup.AffineGF4 F :=
    isDistributiveSoftQuasigroup_iff.mpr ⟨Quasigroup.AffineGF4.isDistributive, hSq⟩
  have hNorm : IsNormalSoftQuasigroup Quasigroup.AffineGF4 F :=
    isNormalSoftQuasigroup_iff.mpr ⟨hSq, fun _ _ ↦ hH⟩
  let a : F.params := ⟨(), trivial⟩
  exact ⟨F, hDist, hNorm, a, hNotComm, hNotComm⟩

/-- **Counterexample to commutativity in Section 3 Theorem (proper parameter subset)**: over
`Q = Quasigroup.AffineGF4` with parameter universe `Bool` and proper non-null parameter domain
`F.params = {true}`, `(F, A)_Q` is a normal distributive soft quasigroup whose left and right
quotients at `true` fail commutativity. -/
theorem thm3_5_not_necessarily_commutative_proper_params :
    ∃ (F : ParamSoftSet Quasigroup.AffineGF4 Bool),
      F.params ≠ Set.univ ∧ F.IsNonNull ∧
      IsDistributiveSoftQuasigroup Quasigroup.AffineGF4 F ∧
      ∃ (hNorm : IsNormalSoftQuasigroup Quasigroup.AffineGF4 F) (a : F.params),
        (¬ ∀ u v : softLeftQuotient F hNorm a, u * v = v * u) ∧
        (¬ ∀ u v : softRightQuotient F hNorm a, u * v = v * u) := by
  obtain ⟨H, hH, _, hNotComm⟩ := thm2_10_not_necessarily_commutative
  let F : ParamSoftSet Quasigroup.AffineGF4 Bool := ⟨⟨fun _ ↦ H⟩, {true}⟩
  have hProper : F.params ≠ Set.univ := by
    intro hUniv
    have hFalse : false ∈ F.params := by
      rw [hUniv]
      trivial
    exact Bool.false_ne_true hFalse
  have hSq : IsSoftQuasigroup Quasigroup.AffineGF4 F :=
    isSoftQuasigroup_iff.mpr fun _ _ ↦ hH.1
  have hDist : IsDistributiveSoftQuasigroup Quasigroup.AffineGF4 F :=
    isDistributiveSoftQuasigroup_iff.mpr ⟨Quasigroup.AffineGF4.isDistributive, hSq⟩
  have hNorm : IsNormalSoftQuasigroup Quasigroup.AffineGF4 F :=
    isNormalSoftQuasigroup_iff.mpr ⟨hSq, fun _ _ ↦ hH⟩
  let a : F.params := ⟨true, rfl⟩
  exact ⟨F, hProper, hSq.isNonNull, hDist, hNorm, a, hNotComm, hNotComm⟩

end Quotients

/-! ### Order, Arithmetic Mean, and Geometric Mean of Finite Soft Quasigroups -/

section OrderAndMeans

/-- **Definition 3.9 (Order of a finite soft quasigroup)**: `|(F, A)|_{(Q, ·)} = ∑_{a ∈ A} |F(a)|`
summed over the finite active parameter set `A`. -/
@[expose] noncomputable def softOrder {Q E : Type*} (F : ParamSoftSet Q E) (A : Finset E) : ℕ :=
  ∑ a ∈ A, Nat.card (F a)

/-- Definitional unfolding of `softOrder`. -/
theorem softOrder_def {Q E : Type*} (F : ParamSoftSet Q E) (A : Finset E) :
    softOrder F A = ∑ a ∈ A, Nat.card (F a) := rfl

/-- **Definition 3.9 (Distinct-subquasigroup order)**: sum of cardinalities over distinct
subquasigroup images `{F(a) | a ∈ A}`. -/
@[expose] noncomputable def softDistinctOrder {Q E : Type*} [DecidableEq (Set Q)]
    (F : ParamSoftSet Q E) (A : Finset E) : ℕ :=
  (A.image (fun a ↦ F a)).sum (fun H ↦ Nat.card H)

/-- Definitional unfolding of `softDistinctOrder`. -/
theorem softDistinctOrder_def {Q E : Type*} [DecidableEq (Set Q)]
    (F : ParamSoftSet Q E) (A : Finset E) :
    softDistinctOrder F A = (A.image (fun a ↦ F a)).sum (fun H ↦ Nat.card H) := rfl

/-- **Definition 3.9 (Proper distinct-subquasigroup order)**: sum of cardinalities over distinct
proper subquasigroups `{F(a) | a ∈ A, F(a) ≠ Q}`. -/
@[expose] noncomputable def softProperDistinctOrder {Q E : Type*} [DecidableEq (Set Q)]
    (F : ParamSoftSet Q E) (A : Finset E) : ℕ :=
  ((A.image (fun a ↦ F a)).filter (fun H ↦ H ≠ Set.univ)).sum (fun H ↦ Nat.card H)

/-- Definitional unfolding of `softProperDistinctOrder`. -/
theorem softProperDistinctOrder_def {Q E : Type*} [DecidableEq (Set Q)]
    (F : ParamSoftSet Q E) (A : Finset E) :
    softProperDistinctOrder F A =
      ((A.image (fun a ↦ F a)).filter (fun H ↦ H ≠ Set.univ)).sum (fun H ↦ Nat.card H) := rfl

/-- **Definition 3.10 (Arithmetic mean of a finite soft quasigroup)**:
`𝒜ℳ(F, A)_{(Q, ·)} = (1 / |A|) ∑_{a ∈ A} |F(a)|`. -/
@[expose] noncomputable def softArithmeticMean {Q E : Type*} (F : ParamSoftSet Q E)
    (A : Finset E) : ℝ :=
  (softOrder F A : ℝ) / (A.card : ℝ)

/-- Definitional unfolding of `softArithmeticMean`. -/
theorem softArithmeticMean_def {Q E : Type*} (F : ParamSoftSet Q E) (A : Finset E) :
    softArithmeticMean F A = (softOrder F A : ℝ) / (A.card : ℝ) := rfl

/-- **Definition 3.10 (Geometric mean of a finite soft quasigroup)**:
`𝒢ℳ(F, A)_{(Q, ·)} = (∏_{a ∈ A} |F(a)|)^{1 / |A|}`. -/
@[expose] noncomputable def softGeometricMean {Q E : Type*} (F : ParamSoftSet Q E)
    (A : Finset E) : ℝ :=
  (∏ a ∈ A, (Nat.card (F a) : ℝ)) ^ ((A.card : ℝ)⁻¹)

/-- Definitional unfolding of `softGeometricMean`. -/
theorem softGeometricMean_def {Q E : Type*} (F : ParamSoftSet Q E) (A : Finset E) :
    softGeometricMean F A = (∏ a ∈ A, (Nat.card (F a) : ℝ)) ^ ((A.card : ℝ)⁻¹) := rfl

private theorem natCard_parastropheLdiv_apply {Q E : Type*} (F : ParamSoftSet Q E) (a : E) :
    Nat.card (parastropheLdiv F a) = Nat.card (F a) :=
  Nat.card_image_of_injective (fun _ _ h ↦ congrArg Quasigroup.ParastropheLdiv.val h) (F a)

private theorem natCard_parastropheRdiv_apply {Q E : Type*} (F : ParamSoftSet Q E) (a : E) :
    Nat.card (parastropheRdiv F a) = Nat.card (F a) :=
  Nat.card_image_of_injective (fun _ _ h ↦ congrArg Quasigroup.ParastropheRdiv.val h) (F a)

private theorem natCard_parastropheOp_apply {Q E : Type*} (F : ParamSoftSet Q E) (a : E) :
    Nat.card (parastropheOp F a) = Nat.card (F a) :=
  Nat.card_image_of_injective (fun _ _ h ↦ congrArg Quasigroup.ParastropheOp.val h) (F a)

private theorem natCard_parastropheOpRdiv_apply {Q E : Type*} (F : ParamSoftSet Q E) (a : E) :
    Nat.card (parastropheOpRdiv F a) = Nat.card (F a) :=
  Nat.card_image_of_injective (fun _ _ h ↦ congrArg Quasigroup.ParastropheOpRdiv.val h) (F a)

private theorem natCard_parastropheOpLdiv_apply {Q E : Type*} (F : ParamSoftSet Q E) (a : E) :
    Nat.card (parastropheOpLdiv F a) = Nat.card (F a) :=
  Nat.card_image_of_injective (fun _ _ h ↦ congrArg Quasigroup.ParastropheOpLdiv.val h) (F a)

private theorem sum_image_card_eq_of_injective {Q Q' E : Type*}
    [DecidableEq (Set Q)] [DecidableEq (Set Q')] (e : Q ≃ Q') (F : ParamSoftSet Q E)
    (A : Finset E) :
    ((A.image (fun a ↦ e '' F a)).sum (fun K ↦ Nat.card K)) =
      (A.image (fun a ↦ F a)).sum (fun H ↦ Nat.card H) := by
  have hComp : A.image (fun a ↦ e '' F a) = (A.image (fun a ↦ F a)).image (fun H ↦ e '' H) := by
    rw [Finset.image_image]
    rfl
  rw [hComp, Finset.sum_image (fun H₁ _ H₂ _ h ↦ (e.image_eq_iff_eq H₁ H₂).mp h)]
  exact Finset.sum_congr rfl fun H _ ↦ Nat.card_image_of_injective e.injective H

private theorem sum_filter_ne_univ_image_card_eq {Q Q' E : Type*}
    [DecidableEq (Set Q)] [DecidableEq (Set Q')] (e : Q ≃ Q') (F : ParamSoftSet Q E)
    (A : Finset E) :
    (((A.image (fun a ↦ e '' F a)).filter (fun K ↦ K ≠ Set.univ)).sum (fun K ↦ Nat.card K)) =
      ((A.image (fun a ↦ F a)).filter (fun H ↦ H ≠ Set.univ)).sum (fun H ↦ Nat.card H) := by
  have hComp : A.image (fun a ↦ e '' F a) = (A.image (fun a ↦ F a)).image (fun H ↦ e '' H) := by
    rw [Finset.image_image]
    rfl
  have hUniv : ∀ H : Set Q, (e '' H ≠ Set.univ) ↔ (H ≠ Set.univ) := by
    intro H
    rw [← Set.image_univ_of_surjective e.surjective]
    exact not_congr (e.image_eq_iff_eq H Set.univ)
  rw [hComp, Finset.filter_image]
  have hFilt :
      ((A.image (fun a ↦ F a)).filter (fun H ↦ e '' H ≠ Set.univ)).image (fun H ↦ e '' H) =
      ((A.image (fun a ↦ F a)).filter (fun H ↦ H ≠ Set.univ)).image (fun H ↦ e '' H) := by
    congr 1
    ext H
    simp only [Finset.mem_filter, hUniv]
  rw [hFilt, Finset.sum_image (fun H₁ _ H₂ _ h ↦ (e.image_eq_iff_eq H₁ H₂).mp h)]
  exact Finset.sum_congr rfl fun H _ ↦ Nat.card_image_of_injective e.injective H

/-- Invariance of `softDistinctOrder` across the five parastrophes of `(F, A)`. -/
theorem parastrophe_distinctOrder_eq {Q E : Type*}
    [DecidableEq (Set Q)] [DecidableEq (Set (Quasigroup.ParastropheOp Q))]
    [DecidableEq (Set (Quasigroup.ParastropheLdiv Q))]
    [DecidableEq (Set (Quasigroup.ParastropheRdiv Q))]
    [DecidableEq (Set (Quasigroup.ParastropheOpLdiv Q))]
    [DecidableEq (Set (Quasigroup.ParastropheOpRdiv Q))]
    (F : ParamSoftSet Q E) (A : Finset E) :
    softDistinctOrder (parastropheOp F) A = softDistinctOrder F A ∧
    softDistinctOrder (parastropheLdiv F) A = softDistinctOrder F A ∧
    softDistinctOrder (parastropheRdiv F) A = softDistinctOrder F A ∧
    softDistinctOrder (parastropheOpLdiv F) A = softDistinctOrder F A ∧
    softDistinctOrder (parastropheOpRdiv F) A = softDistinctOrder F A :=
  ⟨sum_image_card_eq_of_injective (Quasigroup.equivParastropheOp Q) F A,
   sum_image_card_eq_of_injective (Quasigroup.equivParastropheLdiv Q) F A,
   sum_image_card_eq_of_injective (Quasigroup.equivParastropheRdiv Q) F A,
   sum_image_card_eq_of_injective (Quasigroup.equivParastropheOpLdiv Q) F A,
   sum_image_card_eq_of_injective (Quasigroup.equivParastropheOpRdiv Q) F A⟩

/-- Invariance of `softProperDistinctOrder` across the five parastrophes of `(F, A)`. -/
theorem parastrophe_properDistinctOrder_eq {Q E : Type*}
    [DecidableEq (Set Q)] [DecidableEq (Set (Quasigroup.ParastropheOp Q))]
    [DecidableEq (Set (Quasigroup.ParastropheLdiv Q))]
    [DecidableEq (Set (Quasigroup.ParastropheRdiv Q))]
    [DecidableEq (Set (Quasigroup.ParastropheOpLdiv Q))]
    [DecidableEq (Set (Quasigroup.ParastropheOpRdiv Q))]
    (F : ParamSoftSet Q E) (A : Finset E) :
    softProperDistinctOrder (parastropheOp F) A = softProperDistinctOrder F A ∧
    softProperDistinctOrder (parastropheLdiv F) A = softProperDistinctOrder F A ∧
    softProperDistinctOrder (parastropheRdiv F) A = softProperDistinctOrder F A ∧
    softProperDistinctOrder (parastropheOpLdiv F) A = softProperDistinctOrder F A ∧
    softProperDistinctOrder (parastropheOpRdiv F) A = softProperDistinctOrder F A :=
  ⟨sum_filter_ne_univ_image_card_eq (Quasigroup.equivParastropheOp Q) F A,
   sum_filter_ne_univ_image_card_eq (Quasigroup.equivParastropheLdiv Q) F A,
   sum_filter_ne_univ_image_card_eq (Quasigroup.equivParastropheRdiv Q) F A,
   sum_filter_ne_univ_image_card_eq (Quasigroup.equivParastropheOpLdiv Q) F A,
   sum_filter_ne_univ_image_card_eq (Quasigroup.equivParastropheOpRdiv Q) F A⟩

/-- Order, arithmetic mean, and geometric mean invariance across the five parastrophe maps
for any parameterized soft set `(F, A)` over a type `Q`. -/
theorem parastrophe_order_and_means_eq {Q E : Type*}
    (F : ParamSoftSet Q E) (A : Finset E) :
    (softOrder (parastropheOp F) A = softOrder F A ∧
     softOrder (parastropheLdiv F) A = softOrder F A ∧
     softOrder (parastropheRdiv F) A = softOrder F A ∧
     softOrder (parastropheOpLdiv F) A = softOrder F A ∧
     softOrder (parastropheOpRdiv F) A = softOrder F A) ∧
    (softArithmeticMean (parastropheOp F) A = softArithmeticMean F A ∧
     softArithmeticMean (parastropheLdiv F) A = softArithmeticMean F A ∧
     softArithmeticMean (parastropheRdiv F) A = softArithmeticMean F A ∧
     softArithmeticMean (parastropheOpLdiv F) A = softArithmeticMean F A ∧
     softArithmeticMean (parastropheOpRdiv F) A = softArithmeticMean F A) ∧
    (softGeometricMean (parastropheOp F) A = softGeometricMean F A ∧
     softGeometricMean (parastropheLdiv F) A = softGeometricMean F A ∧
     softGeometricMean (parastropheRdiv F) A = softGeometricMean F A ∧
     softGeometricMean (parastropheOpLdiv F) A = softGeometricMean F A ∧
     softGeometricMean (parastropheOpRdiv F) A = softGeometricMean F A) := by
  have hoOp : softOrder (parastropheOp F) A = softOrder F A :=
    Finset.sum_congr rfl fun a _ ↦ natCard_parastropheOp_apply F a
  have hoL : softOrder (parastropheLdiv F) A = softOrder F A :=
    Finset.sum_congr rfl fun a _ ↦ natCard_parastropheLdiv_apply F a
  have hoR : softOrder (parastropheRdiv F) A = softOrder F A :=
    Finset.sum_congr rfl fun a _ ↦ natCard_parastropheRdiv_apply F a
  have hoOL : softOrder (parastropheOpLdiv F) A = softOrder F A :=
    Finset.sum_congr rfl fun a _ ↦ natCard_parastropheOpLdiv_apply F a
  have hoOR : softOrder (parastropheOpRdiv F) A = softOrder F A :=
    Finset.sum_congr rfl fun a _ ↦ natCard_parastropheOpRdiv_apply F a
  refine ⟨⟨hoOp, hoL, hoR, hoOL, hoOR⟩,
    ⟨by rw [softArithmeticMean_def, softArithmeticMean_def, hoOp],
     by rw [softArithmeticMean_def, softArithmeticMean_def, hoL],
     by rw [softArithmeticMean_def, softArithmeticMean_def, hoR],
     by rw [softArithmeticMean_def, softArithmeticMean_def, hoOL],
     by rw [softArithmeticMean_def, softArithmeticMean_def, hoOR]⟩,
    ⟨by rw [softGeometricMean_def, softGeometricMean_def]; congr 1
        exact Finset.prod_congr rfl fun a _ ↦ congrArg Nat.cast (natCard_parastropheOp_apply F a),
     by rw [softGeometricMean_def, softGeometricMean_def]; congr 1
        exact Finset.prod_congr rfl fun a _ ↦ congrArg Nat.cast (natCard_parastropheLdiv_apply F a),
     by rw [softGeometricMean_def, softGeometricMean_def]; congr 1
        exact Finset.prod_congr rfl fun a _ ↦ congrArg Nat.cast (natCard_parastropheRdiv_apply F a),
     by rw [softGeometricMean_def, softGeometricMean_def]; congr 1
        exact Finset.prod_congr rfl fun a _ ↦
          congrArg Nat.cast (natCard_parastropheOpLdiv_apply F a),
     by rw [softGeometricMean_def, softGeometricMean_def]; congr 1
        exact Finset.prod_congr rfl fun a _ ↦
          congrArg Nat.cast (natCard_parastropheOpRdiv_apply F a)⟩⟩

/-- **Theorem 3.6**: For any soft quasigroup `(F, A)_{(Q, ⋆)}` with finite
parameter set `A`, each of the five parastrophes is a soft quasigroup and has the same order
`|(F, A)|`, arithmetic mean `𝒜ℳ(F, A)`, and geometric mean `𝒢ℳ(F, A)` as `(F, A)_{(Q, ⋆)}`. -/
theorem thm3_6_parastrophe_order_and_means {Q : Type*} [Quasigroup Q] {E : Type*}
    {F : ParamSoftSet Q E} (hF : IsSoftQuasigroup Q F) (A : Finset E) :
    (IsSoftQuasigroup (Quasigroup.ParastropheOp Q) (parastropheOp F) ∧
     IsSoftQuasigroup (Quasigroup.ParastropheLdiv Q) (parastropheLdiv F) ∧
     IsSoftQuasigroup (Quasigroup.ParastropheRdiv Q) (parastropheRdiv F) ∧
     IsSoftQuasigroup (Quasigroup.ParastropheOpLdiv Q) (parastropheOpLdiv F) ∧
     IsSoftQuasigroup (Quasigroup.ParastropheOpRdiv Q) (parastropheOpRdiv F)) ∧
    (softOrder (parastropheOp F) A = softOrder F A ∧
     softOrder (parastropheLdiv F) A = softOrder F A ∧
     softOrder (parastropheRdiv F) A = softOrder F A ∧
     softOrder (parastropheOpLdiv F) A = softOrder F A ∧
     softOrder (parastropheOpRdiv F) A = softOrder F A) ∧
    (softArithmeticMean (parastropheOp F) A = softArithmeticMean F A ∧
     softArithmeticMean (parastropheLdiv F) A = softArithmeticMean F A ∧
     softArithmeticMean (parastropheRdiv F) A = softArithmeticMean F A ∧
     softArithmeticMean (parastropheOpLdiv F) A = softArithmeticMean F A ∧
     softArithmeticMean (parastropheOpRdiv F) A = softArithmeticMean F A) ∧
    (softGeometricMean (parastropheOp F) A = softGeometricMean F A ∧
     softGeometricMean (parastropheLdiv F) A = softGeometricMean F A ∧
     softGeometricMean (parastropheRdiv F) A = softGeometricMean F A ∧
     softGeometricMean (parastropheOpLdiv F) A = softGeometricMean F A ∧
     softGeometricMean (parastropheOpRdiv F) A = softGeometricMean F A) :=
  ⟨⟨isSoftQuasigroup_parastropheOp_iff.mpr hF,
    isSoftQuasigroup_parastropheLdiv_iff.mpr hF,
    isSoftQuasigroup_parastropheRdiv_iff.mpr hF,
    isSoftQuasigroup_parastropheOpLdiv_iff.mpr hF,
    isSoftQuasigroup_parastropheOpRdiv_iff.mpr hF⟩,
   parastrophe_order_and_means_eq F A⟩

/-- **Theorem 3.6** (full finite soft quasigroup form): for a soft quasigroup
`(F, A)_{(Q, ⋆)}` over a finite quasigroup `Q` whose active parameter domain `F.params` is
enumerated by `A : Finset E`, each of the five parastrophes is a soft quasigroup over a finite
quasigroup and preserves `softOrder`, `softDistinctOrder`, `softProperDistinctOrder`,
`softArithmeticMean`, and `softGeometricMean` (and `A` also enumerates `(parastrophe* F).params`).
-/
theorem thm3_6_finite_parastrophe_order_and_means {Q : Type*} [Quasigroup Q] [Finite Q]
    {E : Type*} {F : ParamSoftSet Q E} (hF : IsSoftQuasigroup Q F) :
    ∀ A : Finset E, (A : Set E) = F.params →
      ((Finite (Quasigroup.ParastropheOp Q) ∧
        Finite (Quasigroup.ParastropheLdiv Q) ∧
        Finite (Quasigroup.ParastropheRdiv Q) ∧
        Finite (Quasigroup.ParastropheOpLdiv Q) ∧
        Finite (Quasigroup.ParastropheOpRdiv Q)) ∧
       ((A : Set E) = (parastropheOp F).params ∧
        (A : Set E) = (parastropheLdiv F).params ∧
        (A : Set E) = (parastropheRdiv F).params ∧
        (A : Set E) = (parastropheOpLdiv F).params ∧
        (A : Set E) = (parastropheOpRdiv F).params)) ∧
      (IsSoftQuasigroup (Quasigroup.ParastropheOp Q) (parastropheOp F) ∧
       IsSoftQuasigroup (Quasigroup.ParastropheLdiv Q) (parastropheLdiv F) ∧
       IsSoftQuasigroup (Quasigroup.ParastropheRdiv Q) (parastropheRdiv F) ∧
       IsSoftQuasigroup (Quasigroup.ParastropheOpLdiv Q) (parastropheOpLdiv F) ∧
       IsSoftQuasigroup (Quasigroup.ParastropheOpRdiv Q) (parastropheOpRdiv F)) ∧
      (softOrder (parastropheOp F) A = softOrder F A ∧
       softOrder (parastropheLdiv F) A = softOrder F A ∧
       softOrder (parastropheRdiv F) A = softOrder F A ∧
       softOrder (parastropheOpLdiv F) A = softOrder F A ∧
       softOrder (parastropheOpRdiv F) A = softOrder F A) ∧
      (let _ := Classical.propDecidable
       softDistinctOrder (parastropheOp F) A = softDistinctOrder F A ∧
       softDistinctOrder (parastropheLdiv F) A = softDistinctOrder F A ∧
       softDistinctOrder (parastropheRdiv F) A = softDistinctOrder F A ∧
       softDistinctOrder (parastropheOpLdiv F) A = softDistinctOrder F A ∧
       softDistinctOrder (parastropheOpRdiv F) A = softDistinctOrder F A) ∧
      (let _ := Classical.propDecidable
       softProperDistinctOrder (parastropheOp F) A = softProperDistinctOrder F A ∧
       softProperDistinctOrder (parastropheLdiv F) A = softProperDistinctOrder F A ∧
       softProperDistinctOrder (parastropheRdiv F) A = softProperDistinctOrder F A ∧
       softProperDistinctOrder (parastropheOpLdiv F) A = softProperDistinctOrder F A ∧
       softProperDistinctOrder (parastropheOpRdiv F) A = softProperDistinctOrder F A) ∧
      (softArithmeticMean (parastropheOp F) A = softArithmeticMean F A ∧
       softArithmeticMean (parastropheLdiv F) A = softArithmeticMean F A ∧
       softArithmeticMean (parastropheRdiv F) A = softArithmeticMean F A ∧
       softArithmeticMean (parastropheOpLdiv F) A = softArithmeticMean F A ∧
       softArithmeticMean (parastropheOpRdiv F) A = softArithmeticMean F A) ∧
      (softGeometricMean (parastropheOp F) A = softGeometricMean F A ∧
       softGeometricMean (parastropheLdiv F) A = softGeometricMean F A ∧
       softGeometricMean (parastropheRdiv F) A = softGeometricMean F A ∧
       softGeometricMean (parastropheOpLdiv F) A = softGeometricMean F A ∧
       softGeometricMean (parastropheOpRdiv F) A = softGeometricMean F A) := by
  classical
  intro A hA
  have hFin :
      Finite (Quasigroup.ParastropheOp Q) ∧
      Finite (Quasigroup.ParastropheLdiv Q) ∧
      Finite (Quasigroup.ParastropheRdiv Q) ∧
      Finite (Quasigroup.ParastropheOpLdiv Q) ∧
      Finite (Quasigroup.ParastropheOpRdiv Q) :=
    ⟨Finite.of_equiv Q (Quasigroup.equivParastropheOp Q),
     Finite.of_equiv Q (Quasigroup.equivParastropheLdiv Q),
     Finite.of_equiv Q (Quasigroup.equivParastropheRdiv Q),
     Finite.of_equiv Q (Quasigroup.equivParastropheOpLdiv Q),
     Finite.of_equiv Q (Quasigroup.equivParastropheOpRdiv Q)⟩
  have hParams :
      (A : Set E) = (parastropheOp F).params ∧
      (A : Set E) = (parastropheLdiv F).params ∧
      (A : Set E) = (parastropheRdiv F).params ∧
      (A : Set E) = (parastropheOpLdiv F).params ∧
      (A : Set E) = (parastropheOpRdiv F).params := by
    simpa only [parastropheOp_params, parastropheLdiv_params, parastropheRdiv_params,
      parastropheOpLdiv_params, parastropheOpRdiv_params] using ⟨hA, hA, hA, hA, hA⟩
  obtain ⟨hSoft, hOrd, hAM, hGM⟩ := thm3_6_parastrophe_order_and_means hF A
  exact ⟨⟨hFin, hParams⟩, hSoft, hOrd,
    parastrophe_distinctOrder_eq F A, parastrophe_properDistinctOrder_eq F A, hAM, hGM⟩

/-- Arithmetic-geometric mean inequality `𝒢ℳ(F, A) ≤ 𝒜ℳ(F, A)` for a non-empty finite parameter
set `A` and its invariance across `(F, A)` and all five of its parastrophes. -/
theorem rem3_4_parastrophe_am_gm_ineq {Q E : Type*} (F : ParamSoftSet Q E)
    {A : Finset E} (hA : A.Nonempty) :
    softGeometricMean F A ≤ softArithmeticMean F A ∧
    softGeometricMean (parastropheOp F) A ≤ softArithmeticMean (parastropheOp F) A ∧
    softGeometricMean (parastropheLdiv F) A ≤ softArithmeticMean (parastropheLdiv F) A ∧
    softGeometricMean (parastropheRdiv F) A ≤ softArithmeticMean (parastropheRdiv F) A ∧
    softGeometricMean (parastropheOpLdiv F) A ≤ softArithmeticMean (parastropheOpLdiv F) A ∧
    softGeometricMean (parastropheOpRdiv F) A ≤ softArithmeticMean (parastropheOpRdiv F) A := by
  have hBase : softGeometricMean F A ≤ softArithmeticMean F A := by
    rw [softGeometricMean_def, softArithmeticMean_def, softOrder_def]
    have hCardPos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
    have hIneq := Real.geom_mean_le_arith_mean A (fun _ ↦ (1 : ℝ))
      (fun a ↦ (Nat.card (F a) : ℝ)) (fun _ _ ↦ zero_le_one)
      (by simpa using hCardPos) (fun _ _ ↦ Nat.cast_nonneg _)
    simpa [Nat.cast_sum] using hIneq
  obtain ⟨_, ⟨hAMOp, hAML, hAMR, hAMOL, hAMOR⟩, ⟨hGMOp, hGML, hGMR, hGMOL, hGMOR⟩⟩ :=
    parastrophe_order_and_means_eq F A
  refine ⟨hBase, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hGMOp, hAMOp]; exact hBase
  · rw [hGML, hAML]; exact hBase
  · rw [hGMR, hAMR]; exact hBase
  · rw [hGMOL, hAMOL]; exact hBase
  · rw [hGMOR, hAMOR]; exact hBase

end OrderAndMeans

end Papers.arxiv_2207_06582
