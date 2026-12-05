module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilia Pirashvili, "Elliptic groups and rings",
   arXiv:2201.05553 (source dated 2022-01-14), https://arxiv.org/abs/2201.05553. Original paper
   copyright (c) 2022 Ilia Pirashvili, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Projectivization.Collinear
public import «Papers».arxiv_2201_05553.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Elliptic Groups from Elliptic Curves and Finite-Field Examples

Formalization of the geometric elliptic-curve motivation in Sections 2 and 5 of Ilia Pirashvili,
*Elliptic groups and rings* (`arXiv:2201.05553`):

1. **General Weierstrass curves (`WeierstrassCurve.Projective.Point`)**: equips the nonsingular
   projective points `W.Point` of any Weierstrass curve `W` over a field `F` with the chord-tangent
   elliptic group operation `P ⋆ Q = -(P + Q)`, verifies projective collinearity of
   `{P, Q, P ⋆ Q}` in `ℙ F (Fin 3 → F)`, and identifies `W.Point ≃ₑ _0 W.Point`.
2. **Elliptic curves over `𝔽₇` (Examples `\label{exa}` and `\label{85}`)**:
   - `E2Curve`: `Y² = X³ + 2` (`W : WeierstrassCurve (ZMod 7)`), shown elliptic (`Δ ≠ 0`) with
     exactly `9` points, flex point `0`, and `E2Curve.Point ≃ₑ _0 (ℤ/3ℤ)²`.
   - `E1CurvePoint`: the smooth projective plane cubic `X³ + 2Y³ - 3Z³ = 0` in
     `ℙ (ZMod 7) (Fin 3 → ZMod 7)` with its geometric secant-and-tangent line intersection law `⋆`,
     shown to have `9` points, no flex points (`¬ ∃ P, P ⋆ P = P`), `(1, 1) ⋆ (1, 1) = (2, 4)`,
     `E1CurvePoint ≃ₑ _{(1,0)} (ℤ/3ℤ)²`, and `IsEmpty (E1CurvePoint ≃ₑ E2Curve.Point)`.

## Main declarations

- `EllipticGroup.Weierstrass.chordTangentOp`,
  `EllipticGroup.Weierstrass.instEllipticGroup`,
  `EllipticGroup.Weierstrass.zero_op_zero`,
  `EllipticGroup.Weierstrass.toProjectivization`,
  `EllipticGroup.Weierstrass.isCollinear_chordTangentOp`,
  `EllipticGroup.Weierstrass.equivShiftZero`.
- `EllipticGroup.E2Curve`, `EllipticGroup.E2Curve.instIsElliptic`,
  `EllipticGroup.E2Curve.card_point_eq_nine`,
  `EllipticGroup.E2Curve.zero_chordTangent_self`,
  `EllipticGroup.E2Curve.pointEquivShiftZero`.
- `EllipticGroup.IsOnE1Cubic`, `EllipticGroup.E1CurvePoint`,
  `EllipticGroup.E1CurvePoint.instEllipticGroup`,
  `EllipticGroup.E1CurvePoint.isCollinear_op`,
  `EllipticGroup.E1CurvePoint.card_eq_nine`,
  `EllipticGroup.E1CurvePoint.no_flex`,
  `EllipticGroup.E1CurvePoint.base_op_base`,
  `EllipticGroup.E1CurvePoint.equivShiftOneZero`,
  `EllipticGroup.E1CurvePoint.isEmpty_equiv_e2`.

## Source correspondence

- Section 2, Example (chord-tangent law on `Ec(K)`):
  `EllipticGroup.Weierstrass.instEllipticGroup`,
  `EllipticGroup.Weierstrass.isCollinear_chordTangentOp`.
- Section 2, Example `\label{exa}` and Section 5, Example `\label{85}`:
  `EllipticGroup.E2Curve.pointEquivShiftZero`, `EllipticGroup.E1CurvePoint.equivShiftOneZero`,
  `EllipticGroup.E1CurvePoint.no_flex`, `EllipticGroup.E1CurvePoint.isEmpty_equiv_e2`.
-/

@[expose] public section

namespace Papers.arxiv_2201_05553

open scoped EllipticGroup LinearAlgebra.Projectivization

namespace EllipticGroup.Weierstrass

open _root_.WeierstrassCurve _root_.WeierstrassCurve.Projective
open _root_.WeierstrassCurve.Projective.Point

section GeneralWeierstrass

variable {F : Type*} [Field F] {W : _root_.WeierstrassCurve.Projective F}

/-- The chord-tangent elliptic group operation `P ⋆ Q := -(P + Q)` on nonsingular projective
points of a Weierstrass curve `W` over a field `F`. -/
noncomputable def chordTangentOp (P Q : W.Point) : W.Point :=
  -(P + Q)

/-- Definitional unfolding of `chordTangentOp`. -/
theorem chordTangentOp_def (P Q : W.Point) : chordTangentOp P Q = -(P + Q) := rfl

/-- **Section 2 (Example)**: The nonsingular projective points of any Weierstrass curve over a
field form an elliptic group under the chord-tangent law `P ⋆ Q = -(P + Q)`. -/
noncomputable instance instEllipticGroup : EllipticGroup W.Point where
  op := chordTangentOp
  op_comm P Q := by simp [chordTangentOp_def, add_comm]
  op_op_left P Q := by
    simp only [chordTangentOp_def, neg_add_rev, neg_neg]
    abel
  op_entropic P Q R S := by
    simp only [chordTangentOp_def, neg_add_rev, neg_neg]
    abel

@[simp, grind =]
theorem op_eq_neg_add (P Q : W.Point) : P ⋆ Q = -(P + Q) := rfl

/-- Collinearity relation in the Mordell–Weil group: `P + Q + (P ⋆ Q) = 0`. -/
private theorem add_add_op_eq_zero (P Q : W.Point) : P + Q + (P ⋆ Q) = 0 := by
  simp [op_eq_neg_add]

/-- The point at infinity `0 : W.Point` is a flex point (`0 ⋆ 0 = 0`). -/
theorem zero_op_zero : (0 : W.Point) ⋆ 0 = 0 := by
  simp [op_eq_neg_add]

/-- Isomorphism between `W.Point` (as an elliptic group) and `Shift (0 : W.Point)`. -/
def equivShiftZero (W : _root_.WeierstrassCurve.Projective F) :
    W.Point ≃ₑ EllipticGroup.Shift (0 : W.Point) where
  toFun P := ⟨P⟩
  invFun P := P.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_op' P Q := EllipticGroup.Shift.ext <| by
    simp only [op_eq_neg_add, EllipticGroup.Shift.op_val, zero_sub]
    abel

@[simp, grind =]
theorem equivShiftZero_apply (P : W.Point) : (equivShiftZero W P).val = P := rfl

theorem vec_100_ne_zero : (![1, 0, 0] : Fin 3 → F) ≠ 0 :=
  fun h ↦ one_ne_zero (congrFun h 0)

theorem vec_010_ne_zero : (![0, 1, 0] : Fin 3 → F) ≠ 0 :=
  fun h ↦ one_ne_zero (congrFun h 1)

theorem vec_xy1_ne_zero (x y : F) : (![x, y, 1] : Fin 3 → F) ≠ 0 :=
  fun h ↦ one_ne_zero (congrFun h 2)

/-- Lift a `PointClass F` into `ℙ F (Fin 3 → F)` (for nonzero representatives). -/
noncomputable def pointClassToProj (P : PointClass F) : ℙ F (Fin 3 → F) := by
  classical
  exact Quotient.lift
    (fun v : Fin 3 → F ↦
      if hv : v = 0 then Projectivization.mk F ![1, 0, 0] vec_100_ne_zero
      else Projectivization.mk F v hv)
    (by
      intro v w ⟨u, hu⟩
      have hv_eq : v = (u : F) • w := hu.symm
      subst hv_eq
      have hu0 : (u : F) ≠ 0 := u.ne_zero
      by_cases hw : w = 0
      · have huv : ((u : F) • w : Fin 3 → F) = 0 := by rw [hw, smul_zero]
        simp [hw]
      · have huv : ((u : F) • w : Fin 3 → F) ≠ 0 := smul_ne_zero hu0 hw
        simp only [huv, hw, dite_false]
        rw [Projectivization.mk_eq_mk_iff']
        exact ⟨(u : F), rfl⟩)
    P

private theorem pointClassToProj_mk {v : Fin 3 → F} (hv : v ≠ 0) :
    pointClassToProj (⟦v⟧ : PointClass F) = Projectivization.mk F v hv := by
  classical
  change (if h : v = 0 then _ else Projectivization.mk F v h) = _
  simp [hv]

/-- Embed a nonsingular projective point `P : W.Point` into `ℙ F (Fin 3 → F)`. -/
noncomputable def toProjectivization (P : W.Point) : ℙ F (Fin 3 → F) :=
  pointClassToProj P.point

@[simp]
theorem toProjectivization_zero :
    toProjectivization (0 : W.Point) =
      Projectivization.mk F ![0, 1, 0] vec_010_ne_zero := by
  change pointClassToProj (⟦![0, 1, 0]⟧ : PointClass F) = _
  exact pointClassToProj_mk vec_010_ne_zero

@[simp]
theorem toProjectivization_fromAffine_some {x y : F} (h : W.toAffine.Nonsingular x y) :
    toProjectivization (fromAffine (Affine.Point.some _ _ h)) =
      Projectivization.mk F ![x, y, 1] (vec_xy1_ne_zero x y) := by
  change pointClassToProj (⟦![x, y, 1]⟧ : PointClass F) = _
  exact pointClassToProj_mk (vec_xy1_ne_zero x y)

private theorem toProjectivization_toAffine_eq (P : W.Point) :
    toProjectivization P =
      toProjectivization (fromAffine P.toAffineLift) := by
  classical
  have hL := (toAffineAddEquiv W).left_inv P
  exact congrArg toProjectivization hL.symm

private theorem span_two_finrank_le_two {K : Type*} [Field K] (u v : Fin 3 → K) :
    Module.finrank K (Submodule.span K ({u, v} : Set (Fin 3 → K))) ≤ 2 := by
  classical
  refine (finrank_span_le_card ({u, v} : Set (Fin 3 → K))).trans ?_
  rw [Set.toFinset_card]
  refine (Fintype.card_le_of_injective
    (fun x : ↑({u, v} : Set (Fin 3 → K)) ↦ if x.1 = u then (0 : Fin 2) else 1)
    (fun a b h ↦ Subtype.ext ?_)).trans (by simp)
  rcases a with ⟨a, rfl | rfl⟩ <;> rcases b with ⟨b, rfl | rfl⟩ <;> simp_all

private theorem span_two_isCollinear (u v : Fin 3 → F) (S : Set (ℙ F (Fin 3 → F)))
    (hS : ∀ p ∈ S, p ∈ (Submodule.span F {u, v}).projectivization) :
    Projectivization.IsCollinear S := by
  classical
  refine ⟨(Submodule.span F {u, v}).projectivization, ?_, ?_, hS⟩
  · rw [Projectivization.Subspace.submodule.apply_symm_apply]
    exact Module.Finite.span_of_finite _ (Set.toFinite _)
  · rw [Projectivization.Subspace.submodule.apply_symm_apply]
    exact span_two_finrank_le_two u v

private theorem mk_mem_span_two {u v w : Fin 3 → F} (hw : w ≠ 0)
    (hmem : w ∈ Submodule.span F {u, v}) :
    Projectivization.mk F w hw ∈ ((Submodule.span F {u, v}).projectivization :
      Projectivization.Subspace F (Fin 3 → F)) :=
  (Submodule.mk_mem_projectivization_iff _ hw).mpr hmem

private theorem collinear_vertical (x y : F) (hy : W.toAffine.Nonsingular x y) :
    Projectivization.IsCollinear
      {toProjectivization (fromAffine (Affine.Point.some _ _ hy)),
       toProjectivization (fromAffine (Affine.Point.some _ _
         ((Affine.nonsingular_neg x y).mpr hy))),
       toProjectivization (0 : W.Point)} := by
  let u : Fin 3 → F := ![x, y, 1]
  let v : Fin 3 → F := ![0, 1, 0]
  refine span_two_isCollinear u v _ ?_
  intro p hp
  rcases hp with rfl | rfl | rfl
  · rw [toProjectivization_fromAffine_some]
    exact mk_mem_span_two _ (Submodule.subset_span (by simp [u]))
  · rw [toProjectivization_fromAffine_some]
    have hvec : ![x, W.toAffine.negY x y, (1 : F)] = u + (W.toAffine.negY x y - y) • v := by
      ext i; fin_cases i <;> simp [u, v]
    refine mk_mem_span_two _ ?_
    rw [hvec]
    exact Submodule.add_mem _ (Submodule.subset_span (by simp [u]))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [v])))
  · rw [toProjectivization_zero]
    exact mk_mem_span_two _ (Submodule.subset_span (by simp [v]))

/-- Geometric collinearity of the chord-tangent law: for any `P Q : W.Point`, the three points
`P`, `Q`, and `P ⋆ Q` are collinear in `ℙ F (Fin 3 → F)`. -/
theorem isCollinear_chordTangentOp (P Q : W.Point) :
    Projectivization.IsCollinear
      {toProjectivization P, toProjectivization Q, toProjectivization (P ⋆ Q)} := by
  classical
  let e := toAffineAddEquiv W
  have he : ∀ R : W.Point, toProjectivization R = toProjectivization (fromAffine (e R)) :=
    fun R ↦ toProjectivization_toAffine_eq R
  rw [he P, he Q, he (P ⋆ Q)]
  have hop : e (P ⋆ Q) = -(e P + e Q) := by
    rw [op_eq_neg_add, map_neg, map_add]
  rw [hop]
  rcases hP : e P with _ | ⟨x₁, y₁, h₁⟩
  · change Projectivization.IsCollinear
      {toProjectivization (fromAffine (0 : W.toAffine.Point)),
       toProjectivization (fromAffine (e Q)),
       toProjectivization (fromAffine (-(0 + e Q)))}
    have hpair :
        ({toProjectivization (fromAffine (0 : W.toAffine.Point)),
          toProjectivization (fromAffine (e Q)),
          toProjectivization (fromAffine (-(0 + e Q)))} : Set (ℙ F (Fin 3 → F))) =
        {toProjectivization (fromAffine (e Q)),
         toProjectivization (fromAffine (-(e Q))),
         toProjectivization (0 : W.Point)} := by
      ext p; simp only [zero_add, fromAffine_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [hpair]
    rcases e Q with _ | ⟨x₂, y₂, h₂⟩
    · refine Projectivization.isCollinear_subsingleton _ ?_
      intro a ha b hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rfl
    · simp only [Affine.Point.neg_some]
      exact collinear_vertical x₂ y₂ h₂
  · rcases hQ : e Q with _ | ⟨x₂, y₂, h₂⟩
    · change Projectivization.IsCollinear
        {toProjectivization (fromAffine (Affine.Point.some x₁ y₁ h₁)),
         toProjectivization (fromAffine (0 : W.toAffine.Point)),
         toProjectivization (fromAffine (-(Affine.Point.some x₁ y₁ h₁ + 0)))}
      have hpair :
          ({toProjectivization (fromAffine (Affine.Point.some x₁ y₁ h₁)),
            toProjectivization (fromAffine (0 : W.toAffine.Point)),
            toProjectivization (fromAffine (-(Affine.Point.some x₁ y₁ h₁ + 0)))} :
              Set (ℙ F (Fin 3 → F))) =
          {toProjectivization (fromAffine (Affine.Point.some x₁ y₁ h₁)),
           toProjectivization (fromAffine (Affine.Point.some x₁ (W.toAffine.negY x₁ y₁)
             ((Affine.nonsingular_neg x₁ y₁).mpr h₁))),
           toProjectivization (0 : W.Point)} := by
        ext p; simp [fromAffine_zero, Affine.Point.neg_some]
        tauto
      rw [hpair]
      exact collinear_vertical x₁ y₁ h₁
    · by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
      · have hzero : -(Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂) = 0 := by
          rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2, neg_zero]
        have hy₂ : y₂ = W.toAffine.negY x₁ y₁ := by
          rw [hxy.1, hxy.2, Affine.negY_negY]
        have hcol := collinear_vertical x₁ y₁ h₁
        have hset :
            ({toProjectivization (fromAffine (Affine.Point.some x₁ y₁ h₁)),
              toProjectivization (fromAffine (Affine.Point.some x₂ y₂ h₂)),
              toProjectivization (fromAffine (-(Affine.Point.some x₁ y₁ h₁ +
                Affine.Point.some x₂ y₂ h₂)))} :
                Set (ℙ F (Fin 3 → F))) =
            {toProjectivization (fromAffine (Affine.Point.some x₁ y₁ h₁)),
             toProjectivization (fromAffine (Affine.Point.some x₁ (W.toAffine.negY x₁ y₁)
               ((Affine.nonsingular_neg x₁ y₁).mpr h₁))),
             toProjectivization (0 : W.Point)} := by
          rw [hzero, fromAffine_zero]
          ext p
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, toProjectivization_fromAffine_some,
            toProjectivization_zero]
          obtain ⟨rfl, _⟩ := hxy
          subst hy₂
          tauto
        rw [hset]
        exact hcol
      · rw [Affine.Point.add_some hxy, Affine.Point.neg_some]
        let ℓ := W.toAffine.slope x₁ x₂ y₁ y₂
        let x₃ := W.toAffine.addX x₁ x₂ ℓ
        let y₃ := W.toAffine.negY x₃ (W.toAffine.addY x₁ x₂ y₁ ℓ)
        let u : Fin 3 → F := ![x₁, y₁, 1]
        let dir : Fin 3 → F := ![1, ℓ, 0]
        refine span_two_isCollinear u dir _ ?_
        have hy₂_eq : y₂ = y₁ + (x₂ - x₁) * ℓ := by
          by_cases hx : x₁ = x₂
          · subst hx
            have hy_ne : y₁ ≠ W.toAffine.negY x₁ y₂ := fun h ↦ hxy ⟨rfl, h⟩
            have hy_eq := Affine.Y_eq_of_Y_ne h₁.left h₂.left rfl hy_ne
            rw [hy_eq, sub_self, zero_mul, add_zero]
          · simp only [ℓ, Affine.slope_of_X_ne hx]
            have hx' : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
            field_simp [hx']
            ring
        have hy₃_eq : y₃ = y₁ + (x₃ - x₁) * ℓ := by
          simp only [y₃, x₃, ℓ, Affine.negY, Affine.addY, Affine.negAddY]
          ring
        intro p hp
        rcases hp with rfl | rfl | rfl
        · rw [toProjectivization_fromAffine_some]
          exact mk_mem_span_two _ (Submodule.subset_span (by simp [u]))
        · rw [toProjectivization_fromAffine_some]
          have hvec2 : ![x₂, y₂, 1] = u + (x₂ - x₁) • dir := by
            simp [u, dir, hy₂_eq, add_sub_cancel]
          refine mk_mem_span_two _ ?_
          rw [hvec2]
          exact Submodule.add_mem _ (Submodule.subset_span (by simp [u]))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [dir])))
        · rw [toProjectivization_fromAffine_some]
          have hvec3 : ![x₃, y₃, 1] = u + (x₃ - x₁) • dir := by
            simp [u, dir, hy₃_eq]
          refine mk_mem_span_two _ ?_
          rw [hvec3]
          exact Submodule.add_mem _ (Submodule.subset_span (by simp [u]))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [dir])))

end GeneralWeierstrass

end EllipticGroup.Weierstrass

namespace EllipticGroup

open _root_.WeierstrassCurve

/-- Scoped primality witness `Nat.Prime 7` for finite-field curve examples over `𝔽₇`. -/
scoped instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### Example `\label{exa}` / `\label{85}`: `E₂ : Y² = X³ + 2` over `𝔽₇` -/

/-- The Weierstrass curve `E₂ : Y² = X³ + 2` over `𝔽₇` (`ZMod 7`). -/
def E2Curve : WeierstrassCurve (ZMod 7) where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := 0
  a₆ := 2

theorem E2Curve.delta_eq : E2Curve.Δ = 1 := by
  decide

instance E2Curve.instIsElliptic : E2Curve.IsElliptic :=
  ⟨by rw [E2Curve.delta_eq]; exact isUnit_one⟩

lemma e2_nonsingular (x y : ZMod 7) (heq : y ^ 2 = x ^ 3 + 2) (hy : 2 * y ≠ 0) :
    E2Curve.toAffine.Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
  refine ⟨?_, Or.inr ?_⟩
  · simpa [E2Curve, sub_eq_zero] using heq
  · simpa [E2Curve] using hy

/-- Generator `(0, 3)` of order `3` on the affine curve `E₂ : Y² = X³ + 2` over `𝔽₇`. -/
def e2GenP : E2Curve.toAffine.Point :=
  WeierstrassCurve.Affine.Point.some 0 3 (e2_nonsingular 0 3 (by decide) (by decide))

/-- Generator `(3, 1)` of order `3` on the affine curve `E₂ : Y² = X³ + 2` over `𝔽₇`. -/
def e2GenQ : E2Curve.toAffine.Point :=
  WeierstrassCurve.Affine.Point.some 3 1 (e2_nonsingular 3 1 (by decide) (by decide))

/-- Enumeration map `(ℤ/3ℤ)² → E₂(𝔽₇)` sending `(a, b)` to `a • (0, 3) + b • (3, 1)`. -/
def e2PointOfZMod3Pair (p : ZMod 3 × ZMod 3) : E2Curve.toAffine.Point :=
  p.1.val • e2GenP + p.2.val • e2GenQ

private theorem e2_some_eq {x₁ y₁ x₂ y₂ : ZMod 7}
    {h₁ : E2Curve.toAffine.Nonsingular x₁ y₁}
    {h₂ : E2Curve.toAffine.Nonsingular x₂ y₂}
    (hx : x₁ = x₂) (hy : y₁ = y₂) :
    WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ =
      WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ := by
  subst hx; subst hy; rfl

private theorem e2_slope_0033 : E2Curve.toAffine.slope 0 0 3 3 = 0 := by
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl (by decide)]
  simp only [WeierstrassCurve.Affine.negY, E2Curve]
  rw [div_eq_iff (by decide)]
  decide

private theorem e2_slope_3311 : E2Curve.toAffine.slope 3 3 1 1 = 3 := by
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl (by decide)]
  simp only [WeierstrassCurve.Affine.negY, E2Curve]
  rw [div_eq_iff (by decide)]
  decide

private theorem e2_slope_0331 : E2Curve.toAffine.slope 0 3 3 1 = 4 := by
  rw [WeierstrassCurve.Affine.slope_of_X_ne (by decide)]
  rw [div_eq_iff (by decide)]
  decide

private theorem e2_slope_0336 : E2Curve.toAffine.slope 0 3 3 6 = 1 := by
  rw [WeierstrassCurve.Affine.slope_of_X_ne (by decide)]
  rw [div_eq_iff (by decide)]
  decide

private theorem e2_slope_0341 : E2Curve.toAffine.slope 0 3 4 1 = 6 := by
  rw [WeierstrassCurve.Affine.slope_of_X_ne (by decide)]
  rw [div_eq_iff (by decide)]
  decide

private theorem e2_eval_p2_q0 :
    WeierstrassCurve.Affine.Point.some 0 4 (e2_nonsingular 0 4 (by decide) (by decide)) =
      2 • e2GenP := by
  symm
  rw [two_nsmul]
  unfold e2GenP
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne (by decide)]
  refine e2_some_eq ?_ ?_
  · simp only [WeierstrassCurve.Affine.addX]
    rw [e2_slope_0033]
    simp only [E2Curve]
    decide
  · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY]
    rw [e2_slope_0033]
    simp only [E2Curve]
    decide

private theorem three_nsmul_e2GenP : 3 • e2GenP = 0 := by
  have h2 : e2GenP + e2GenP =
      WeierstrassCurve.Affine.Point.some 0 4 (e2_nonsingular 0 4 (by decide) (by decide)) := by
    rw [← two_nsmul]; exact e2_eval_p2_q0.symm
  have h3 : (e2GenP + e2GenP) + e2GenP = 0 := by
    rw [h2]
    exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by decide)
  simpa [succ_nsmul] using h3

private theorem e2_eval_p0_q2 :
    WeierstrassCurve.Affine.Point.some 3 6 (e2_nonsingular 3 6 (by decide) (by decide)) =
      2 • e2GenQ := by
  symm
  rw [two_nsmul]
  unfold e2GenQ
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne (by decide)]
  refine e2_some_eq ?_ ?_
  · simp only [WeierstrassCurve.Affine.addX]
    rw [e2_slope_3311]
    simp only [E2Curve]
    decide
  · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY]
    rw [e2_slope_3311]
    simp only [E2Curve]
    decide

private theorem three_nsmul_e2GenQ : 3 • e2GenQ = 0 := by
  have h2 : e2GenQ + e2GenQ =
      WeierstrassCurve.Affine.Point.some 3 6 (e2_nonsingular 3 6 (by decide) (by decide)) := by
    rw [← two_nsmul]; exact e2_eval_p0_q2.symm
  have h3 : (e2GenQ + e2GenQ) + e2GenQ = 0 := by
    rw [h2]
    exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by decide)
  simpa [succ_nsmul] using h3

private theorem e2_eval_p1_q1 :
    WeierstrassCurve.Affine.Point.some 6 1 (e2_nonsingular 6 1 (by decide) (by decide)) =
      e2GenP + e2GenQ := by
  symm
  unfold e2GenP e2GenQ
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne (by decide)]
  refine e2_some_eq ?_ ?_
  · simp only [WeierstrassCurve.Affine.addX]
    rw [e2_slope_0331]
    simp only [E2Curve]
    decide
  · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY]
    rw [e2_slope_0331]
    simp only [E2Curve]
    decide

private theorem e2_eval_p1_q2 :
    WeierstrassCurve.Affine.Point.some 5 6 (e2_nonsingular 5 6 (by decide) (by decide)) =
      e2GenP + 2 • e2GenQ := by
  symm
  rw [← e2_eval_p0_q2]
  unfold e2GenP
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne (by decide)]
  refine e2_some_eq ?_ ?_
  · simp only [WeierstrassCurve.Affine.addX]
    rw [e2_slope_0336]
    simp only [E2Curve]
    decide
  · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY]
    rw [e2_slope_0336]
    simp only [E2Curve]
    decide

private theorem e2_eval_p2_q1 :
    WeierstrassCurve.Affine.Point.some 5 1 (e2_nonsingular 5 1 (by decide) (by decide)) =
      2 • e2GenP + e2GenQ := by
  symm
  rw [← e2_eval_p2_q0]
  unfold e2GenQ
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne (by decide)]
  refine e2_some_eq ?_ ?_
  · simp only [WeierstrassCurve.Affine.addX]
    rw [e2_slope_0341]
    simp only [E2Curve]
    decide
  · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY]
    rw [e2_slope_0341]
    simp only [E2Curve]
    decide

private theorem e2_eval_p2_q2 :
    WeierstrassCurve.Affine.Point.some 6 6 (e2_nonsingular 6 6 (by decide) (by decide)) =
      2 • e2GenP + 2 • e2GenQ := by
  have hneg : -(e2GenP + e2GenQ) = 2 • e2GenP + 2 • e2GenQ := by
    have hsum : (e2GenP + e2GenQ) + (2 • e2GenP + 2 • e2GenQ) = 0 := by
      calc (e2GenP + e2GenQ) + (2 • e2GenP + 2 • e2GenQ)
        _ = (e2GenP + 2 • e2GenP) + (e2GenQ + 2 • e2GenQ) := by abel
        _ = 3 • e2GenP + 3 • e2GenQ := by simp [succ_nsmul, add_comm]
        _ = 0 := by rw [three_nsmul_e2GenP, three_nsmul_e2GenQ, add_zero]
    exact (eq_neg_of_add_eq_zero_right hsum).symm
  rw [← hneg, ← e2_eval_p1_q1, WeierstrassCurve.Affine.Point.neg_some]
  refine e2_some_eq ?_ ?_ <;> decide

private theorem zmod3_val_add_nsmul {G : Type*} [AddCommGroup G] (g : G) (hg : 3 • g = 0)
    (a b : ZMod 3) : (a + b).val • g = a.val • g + b.val • g := by
  rw [ZMod.val_add]
  have hq := Nat.div_add_mod (a.val + b.val) 3
  conv_rhs =>
    rw [← add_nsmul, ← hq, add_nsmul, mul_nsmul, hg, smul_zero, zero_add]

/-- Explicit group homomorphism `(ℤ/3ℤ)² →+ E₂(𝔽₇)` sending `(1,0) ↦ (0,3)` and `(0,1) ↦ (3,1)`. -/
def E2Curve.zmod3SqToAffine : ZMod 3 × ZMod 3 →+ E2Curve.toAffine.Point where
  toFun := e2PointOfZMod3Pair
  map_zero' := by simp [e2PointOfZMod3Pair]
  map_add' x y := by
    simp only [e2PointOfZMod3Pair, Prod.fst_add, Prod.snd_add,
      zmod3_val_add_nsmul e2GenP three_nsmul_e2GenP,
      zmod3_val_add_nsmul e2GenQ three_nsmul_e2GenQ]
    abel

private theorem e2_pair_00 : e2PointOfZMod3Pair (0, 0) = 0 := by
  rw [e2PointOfZMod3Pair, ZMod.val_zero, zero_smul, zero_smul, zero_add]

private theorem e2_pair_10 : e2PointOfZMod3Pair (1, 0) = e2GenP := by
  rw [e2PointOfZMod3Pair, show (1 : ZMod 3).val = 1 from rfl, ZMod.val_zero,
    one_smul, zero_smul, add_zero]

private theorem e2_pair_20 :
    e2PointOfZMod3Pair (2, 0) =
      WeierstrassCurve.Affine.Point.some 0 4 (e2_nonsingular 0 4 (by decide) (by decide)) := by
  rw [e2PointOfZMod3Pair, show (2 : ZMod 3).val = 2 from rfl, ZMod.val_zero,
    zero_smul, add_zero, ← e2_eval_p2_q0]

private theorem e2_pair_01 : e2PointOfZMod3Pair (0, 1) = e2GenQ := by
  rw [e2PointOfZMod3Pair, ZMod.val_zero, show (1 : ZMod 3).val = 1 from rfl,
    zero_smul, one_smul, zero_add]

private theorem e2_pair_02 :
    e2PointOfZMod3Pair (0, 2) =
      WeierstrassCurve.Affine.Point.some 3 6 (e2_nonsingular 3 6 (by decide) (by decide)) := by
  rw [e2PointOfZMod3Pair, ZMod.val_zero, show (2 : ZMod 3).val = 2 from rfl,
    zero_smul, zero_add, ← e2_eval_p0_q2]

private theorem e2_pair_11 :
    e2PointOfZMod3Pair (1, 1) =
      WeierstrassCurve.Affine.Point.some 6 1 (e2_nonsingular 6 1 (by decide) (by decide)) := by
  rw [e2PointOfZMod3Pair, show (1 : ZMod 3).val = 1 from rfl, one_smul, one_smul, ← e2_eval_p1_q1]

private theorem e2_pair_12 :
    e2PointOfZMod3Pair (1, 2) =
      WeierstrassCurve.Affine.Point.some 5 6 (e2_nonsingular 5 6 (by decide) (by decide)) := by
  rw [e2PointOfZMod3Pair, show (1 : ZMod 3).val = 1 from rfl, show (2 : ZMod 3).val = 2 from rfl,
    one_smul, ← e2_eval_p1_q2]

private theorem e2_pair_21 :
    e2PointOfZMod3Pair (2, 1) =
      WeierstrassCurve.Affine.Point.some 5 1 (e2_nonsingular 5 1 (by decide) (by decide)) := by
  rw [e2PointOfZMod3Pair, show (2 : ZMod 3).val = 2 from rfl, show (1 : ZMod 3).val = 1 from rfl,
    one_smul, ← e2_eval_p2_q1]

private theorem e2_pair_22 :
    e2PointOfZMod3Pair (2, 2) =
      WeierstrassCurve.Affine.Point.some 6 6 (e2_nonsingular 6 6 (by decide) (by decide)) := by
  rw [e2PointOfZMod3Pair, show (2 : ZMod 3).val = 2 from rfl, ← e2_eval_p2_q2]

theorem e2_affine_point_cases (P : E2Curve.toAffine.Point) :
    P ∈ Set.range e2PointOfZMod3Pair := by
  rcases P with _ | ⟨x, y, hns⟩
  · exact ⟨(0, 0), e2_pair_00⟩
  · have heq : y ^ 2 = x ^ 3 + 2 := by
      have h := hns.left
      simpa [WeierstrassCurve.Affine.equation_iff, E2Curve, sub_eq_zero] using h
    have hall : ∀ x y : ZMod 7, y ^ 2 = x ^ 3 + 2 →
        (x = 0 ∧ y = 3) ∨ (x = 0 ∧ y = 4) ∨ (x = 3 ∧ y = 1) ∨ (x = 3 ∧ y = 6) ∨
        (x = 5 ∧ y = 1) ∨ (x = 5 ∧ y = 6) ∨ (x = 6 ∧ y = 1) ∨ (x = 6 ∧ y = 6) := by
      decide
    rcases hall x y heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(1, 0), e2_pair_10⟩
    · exact ⟨(2, 0), e2_pair_20⟩
    · exact ⟨(0, 1), e2_pair_01⟩
    · exact ⟨(0, 2), e2_pair_02⟩
    · exact ⟨(2, 1), e2_pair_21⟩
    · exact ⟨(1, 2), e2_pair_12⟩
    · exact ⟨(1, 1), e2_pair_11⟩
    · exact ⟨(2, 2), e2_pair_22⟩

private def e2AffineCoords : E2Curve.toAffine.Point → ZMod 7 × ZMod 7
  | 0 => (0, 0)
  | .some x y _ => (x, y)

private theorem zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x; decide

theorem e2PointOfZMod3Pair_injective : Function.Injective e2PointOfZMod3Pair := by
  intro p q hpq
  have hval : ∀ r : ZMod 3 × ZMod 3, e2AffineCoords (e2PointOfZMod3Pair r) =
      match r with
      | (0, 0) => (0, 0)
      | (1, 0) => (0, 3)
      | (2, 0) => (0, 4)
      | (0, 1) => (3, 1)
      | (0, 2) => (3, 6)
      | (2, 1) => (5, 1)
      | (1, 2) => (5, 6)
      | (1, 1) => (6, 1)
      | (2, 2) => (6, 6) := by
    rintro ⟨a, b⟩
    rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases b with rfl | rfl | rfl
    · rw [e2_pair_00]; rfl
    · rw [e2_pair_01]; rfl
    · rw [e2_pair_02]; rfl
    · rw [e2_pair_10]; rfl
    · rw [e2_pair_11]; rfl
    · rw [e2_pair_12]; rfl
    · rw [e2_pair_20]; rfl
    · rw [e2_pair_21]; rfl
    · rw [e2_pair_22]; rfl
  have hc := congrArg e2AffineCoords hpq
  rw [hval p, hval q] at hc
  rcases p with ⟨p₀, p₁⟩
  rcases q with ⟨q₀, q₁⟩
  rcases zmod3_cases p₀ with rfl | rfl | rfl <;>
    rcases zmod3_cases p₁ with rfl | rfl | rfl <;>
    rcases zmod3_cases q₀ with rfl | rfl | rfl <;>
    rcases zmod3_cases q₁ with rfl | rfl | rfl <;>
    first | rfl | exact absurd hc (by decide)

/-- Group isomorphism `(ℤ/3ℤ)² ≃+ E₂(𝔽₇)` (projective points). -/
noncomputable def E2Curve.zmod3SqAddEquivPoint :
    ZMod 3 × ZMod 3 ≃+ E2Curve.toProjective.Point :=
  (AddEquiv.ofBijective E2Curve.zmod3SqToAffine
    ⟨e2PointOfZMod3Pair_injective, e2_affine_point_cases⟩).trans
    (WeierstrassCurve.Projective.Point.toAffineAddEquiv E2Curve.toProjective).symm

/-- `E₂(𝔽₇)` has cardinality `9`. -/
theorem E2Curve.card_point_eq_nine : Nat.card E2Curve.toProjective.Point = 9 := by
  rw [← Nat.card_congr E2Curve.zmod3SqAddEquivPoint.toEquiv, Nat.card_eq_fintype_card]
  decide

/-- The point at infinity `0 : E₂(𝔽₇)` is a flex point. -/
theorem E2Curve.zero_chordTangent_self :
    (0 : E2Curve.toProjective.Point) ⋆ 0 = 0 :=
  Weierstrass.zero_op_zero

/-- **Example `\label{exa}` / `\label{85}`**: `E₂(𝔽₇)` is isomorphic as an elliptic group to
`_0 (ℤ/3ℤ)²`. -/
noncomputable def E2Curve.pointEquivShiftZero :
    E2Curve.toProjective.Point ≃ₑ Shift (0 : ZMod 3 × ZMod 3) where
  toFun P := ⟨E2Curve.zmod3SqAddEquivPoint.symm P⟩
  invFun x := E2Curve.zmod3SqAddEquivPoint x.val
  left_inv P := E2Curve.zmod3SqAddEquivPoint.apply_symm_apply P
  right_inv x := Shift.ext (E2Curve.zmod3SqAddEquivPoint.symm_apply_apply x.val)
  map_op' P Q := Shift.ext <| by
    simp only [Weierstrass.op_eq_neg_add, map_neg, map_add,
      Shift.op_val, zero_sub]
    abel

/-! ### Example `\label{exa}` / `\label{85}`: `E₁ : X³ + 2Y³ - 3Z³ = 0` over `𝔽₇` -/

/-- The homogeneous cubic form `F(X, Y, Z) = X³ + 2Y³ - 3Z³` defining `E₁`. -/
def e1CubicForm {K : Type*} [CommRing K] (v : Fin 3 → K) : K :=
  v 0 ^ 3 + 2 * v 1 ^ 3 - 3 * v 2 ^ 3

/-- The polarized bilinear form `B₁(u, w) = u₀² w₀ + 2 u₁² w₁ - 3 u₂² w₂`
(satisfying `3 B₁(u, w) = ∇F(u)·w`). -/
def e1Polar {K : Type*} [CommRing K] (u w : Fin 3 → K) : K :=
  u 0 ^ 2 * w 0 + 2 * u 1 ^ 2 * w 1 - 3 * u 2 ^ 2 * w 2

theorem e1CubicForm_smul {K : Type*} [CommRing K] (t : K) (v : Fin 3 → K) :
    e1CubicForm (t • v) = t ^ 3 * e1CubicForm v := by
  simp only [e1CubicForm, Pi.smul_apply, smul_eq_mul]
  ring

theorem e1CubicForm_add_smul {K : Type*} [CommRing K] (t s : K) (u w : Fin 3 → K) :
    e1CubicForm (t • u + s • w) =
      t ^ 3 * e1CubicForm u + 3 * t ^ 2 * s * e1Polar u w +
        3 * t * s ^ 2 * e1Polar w u + s ^ 3 * e1CubicForm w := by
  simp only [e1CubicForm, e1Polar, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Predicate asserting that a projective point `P : ℙ (ZMod 7) (Fin 3 → ZMod 7)` lies on the
cubic curve `E₁ : X³ + 2Y³ - 3Z³ = 0`. -/
def IsOnE1Cubic (P : ℙ (ZMod 7) (Fin 3 → ZMod 7)) : Prop :=
  Projectivization.lift (fun v : {v : Fin 3 → ZMod 7 // v ≠ 0} ↦ e1CubicForm v.1 = 0)
    (by
      intro a b t h
      have h' : (a : Fin 3 → ZMod 7) = t • (b : Fin 3 → ZMod 7) := h
      have ht : t ≠ 0 := by
        intro ht0
        rw [ht0, zero_smul] at h'
        exact a.2 h'
      rw [h', e1CubicForm_smul, mul_eq_zero, or_iff_right (pow_ne_zero 3 ht)])
    P

@[simp]
theorem isOnE1Cubic_mk {v : Fin 3 → ZMod 7} (hv : v ≠ 0) :
    IsOnE1Cubic (Projectivization.mk (ZMod 7) v hv) ↔ e1CubicForm v = 0 := Iff.rfl

/-- Type of `𝔽₇`-points of the smooth projective cubic curve `E₁ : X³ + 2Y³ - 3Z³ = 0`. -/
@[ext]
structure E1CurvePoint where
  /-- Underlying point in `ℙ (ZMod 7) (Fin 3 → ZMod 7)`. -/
  point : ℙ (ZMod 7) (Fin 3 → ZMod 7)
  /-- Proof that `point` satisfies `X³ + 2Y³ - 3Z³ = 0`. -/
  onCurve : IsOnE1Cubic point

/-- Construct an `E1CurvePoint` from a nonzero representative on `E₁`. -/
def E1CurvePoint.mk' (v : Fin 3 → ZMod 7) (hv : v ≠ 0) (hon : e1CubicForm v = 0) :
    E1CurvePoint where
  point := Projectivization.mk (ZMod 7) v hv
  onCurve := (isOnE1Cubic_mk hv).mpr hon

/-- Homogeneous secant-line third-intersection representative for distinct points `[u] ≠ [w]` on
`E₁`: `B₁(w, u) • u - B₁(u, w) • w`. -/
def e1SecantVec {K : Type*} [CommRing K] (u w : Fin 3 → K) : Fin 3 → K :=
  e1Polar w u • u - e1Polar u w • w

/-- Homogeneous tangent-line third-intersection representative for `[u]` on `E₁`. -/
def e1TangentVec {K : Type*} [CommRing K] (u : Fin 3 → K) : Fin 3 → K
  | 0 => u 0 * (2 * u 1 ^ 3 + 3 * u 2 ^ 3)
  | 1 => -u 1 * (u 0 ^ 3 + 3 * u 2 ^ 3)
  | 2 => u 2 * (u 0 ^ 3 - 2 * u 1 ^ 3)

theorem e1SecantVec_smul {K : Type*} [CommRing K] (α β : K) (u w : Fin 3 → K) :
    e1SecantVec (α • u) (β • w) = (α * β) ^ 2 • e1SecantVec u w := by
  ext i
  fin_cases i <;>
    simp only [e1SecantVec, e1Polar, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue] <;>
    ring

theorem e1TangentVec_smul {K : Type*} [CommRing K] (α : K) (u : Fin 3 → K) :
    e1TangentVec (α • u) = α ^ 4 • e1TangentVec u := by
  ext i
  fin_cases i <;>
    simp only [e1TangentVec, Pi.smul_apply, smul_eq_mul, Fin.isValue] <;>
    ring

theorem e1Polar_tangentVec {K : Type*} [CommRing K] (u : Fin 3 → K) :
    e1Polar u (e1TangentVec u) = 0 := by
  simp only [e1Polar, e1TangentVec]
  ring

theorem e1CubicForm_tangentVec {K : Type*} [CommRing K] (u : Fin 3 → K) (hu : e1CubicForm u = 0) :
    e1CubicForm (e1TangentVec u) = 0 := by
  have h : u 0 ^ 3 + 2 * u 1 ^ 3 - 3 * u 2 ^ 3 = 0 := hu
  have hid : e1CubicForm (e1TangentVec u) =
      (u 0 ^ 3 + 2 * u 1 ^ 3 - 3 * u 2 ^ 3) *
        (- (u 0 ^ 3 - 2 * u 1 ^ 3) * (2 * u 1 ^ 3 + 3 * u 2 ^ 3) * (u 0 ^ 3 + 3 * u 2 ^ 3)) := by
    simp only [e1CubicForm, e1TangentVec]
    ring
  rw [hid, h, zero_mul]

theorem e1CubicForm_secantVec {K : Type*} [CommRing K] (u w : Fin 3 → K)
    (hu : e1CubicForm u = 0) (hw : e1CubicForm w = 0) :
    e1CubicForm (e1SecantVec u w) = 0 := by
  have h := e1CubicForm_add_smul (e1Polar w u) (-e1Polar u w) u w
  have hsec : e1SecantVec u w = e1Polar w u • u + (-e1Polar u w) • w := by
    ext i; simp [e1SecantVec, sub_eq_add_neg]
  rw [← hsec] at h
  rw [h, hu, hw]
  ring

private theorem e1_z_ne_zero {v : Fin 3 → ZMod 7} (hv : v ≠ 0) (hon : e1CubicForm v = 0) :
    v 2 ≠ 0 := by
  intro hz
  have hxy : v 0 ^ 3 + 2 * v 1 ^ 3 = 0 := by
    simpa [e1CubicForm, hz] using hon
  have h00 : ∀ x y : ZMod 7, x ^ 3 + 2 * y ^ 3 = 0 → x = 0 ∧ y = 0 := by decide
  obtain ⟨hx, hy⟩ := h00 (v 0) (v 1) hxy
  apply hv
  ext i
  fin_cases i <;> assumption

/-- Affine `(x, y)` coordinates of the `9` points of `E₁(𝔽₇)`. -/
def e1AffineCoords : Fin 9 → ZMod 7 × ZMod 7
  | 0 => (1, 1)
  | 1 => (2, 4)
  | 2 => (4, 2)
  | 3 => (1, 2)
  | 4 => (4, 1)
  | 5 => (2, 1)
  | 6 => (1, 4)
  | 7 => (2, 2)
  | 8 => (4, 4)

/-- Proof that each of the `9` coordinate pairs satisfies `x³ + 2y³ - 3 = 0`. -/
theorem e1AffineCoords_on (k : Fin 9) :
    e1CubicForm ![(e1AffineCoords k).1, (e1AffineCoords k).2, 1] = 0 := by
  fin_cases k <;> decide

private theorem e1AffineCoords_mem (x y : ZMod 7) (h : x ^ 3 + 2 * y ^ 3 - 3 = 0) :
    ∃ k : Fin 9, e1AffineCoords k = (x, y) := by
  have hcases : (x = 1 ∧ y = 1) ∨ (x = 2 ∧ y = 4) ∨ (x = 4 ∧ y = 2) ∨
      (x = 1 ∧ y = 2) ∨ (x = 4 ∧ y = 1) ∨ (x = 2 ∧ y = 1) ∨
      (x = 1 ∧ y = 4) ∨ (x = 2 ∧ y = 2) ∨ (x = 4 ∧ y = 4) := by
    revert x y h; decide
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨6, rfl⟩
  · exact ⟨7, rfl⟩
  · exact ⟨8, rfl⟩

/-- Homogeneous coordinate vector `![x, y, 1]` for the `k`-th point of `E₁(𝔽₇)`. -/
def e1Vec9 (k : Fin 9) : Fin 3 → ZMod 7 :=
  ![(e1AffineCoords k).1, (e1AffineCoords k).2, 1]

private theorem e1TangentVec_e1Vec9_ne_zero (k : Fin 9) :
    e1TangentVec (e1Vec9 k) ≠ 0 := by
  fin_cases k <;> decide

private theorem e1SecantVec_e1Vec9_ne_zero (j k : Fin 9) (hjk : j ≠ k) :
    e1SecantVec (e1Vec9 j) (e1Vec9 k) ≠ 0 := by
  fin_cases j <;> fin_cases k <;> first | exact absurd rfl hjk | decide

private theorem exists_e1Vec9_smul {v : Fin 3 → ZMod 7} (hv : v ≠ 0) (hon : e1CubicForm v = 0) :
    ∃ (c : ZMod 7) (k : Fin 9), c ≠ 0 ∧ v = c • e1Vec9 k := by
  have hz : v 2 ≠ 0 := e1_z_ne_zero hv hon
  have heq : (v 0 / v 2) ^ 3 + 2 * (v 1 / v 2) ^ 3 - 3 = 0 := by
    have hdiv : e1CubicForm ((v 2)⁻¹ • v) = 0 := by
      rw [e1CubicForm_smul, hon, mul_zero]
    simpa [e1CubicForm, div_eq_mul_inv, mul_comm, hz] using hdiv
  obtain ⟨k, hk⟩ := e1AffineCoords_mem (v 0 / v 2) (v 1 / v 2) heq
  refine ⟨v 2, k, hz, ?_⟩
  ext i
  fin_cases i
  · simp [e1Vec9, hk, mul_div_cancel₀ _ hz]
  · simp [e1Vec9, hk, mul_div_cancel₀ _ hz]
  · simp [e1Vec9]

/-- Nonvanishing of the tangent-line third-intersection representative on `E₁(𝔽₇)`. -/
theorem e1TangentVec_ne_zero {v : Fin 3 → ZMod 7} (hv : v ≠ 0) (hon : e1CubicForm v = 0) :
    e1TangentVec v ≠ 0 := by
  obtain ⟨c, k, hc, rfl⟩ := exists_e1Vec9_smul hv hon
  rw [e1TangentVec_smul]
  exact smul_ne_zero (pow_ne_zero 4 hc) (e1TangentVec_e1Vec9_ne_zero k)

/-- Nonvanishing of the secant-line third-intersection representative on `E₁(𝔽₇)`. -/
theorem e1SecantVec_ne_zero {u w : Fin 3 → ZMod 7} (hu : u ≠ 0) (hw : w ≠ 0)
    (huon : e1CubicForm u = 0) (hwon : e1CubicForm w = 0)
    (hne : Projectivization.mk (ZMod 7) u hu ≠ Projectivization.mk (ZMod 7) w hw) :
    e1SecantVec u w ≠ 0 := by
  obtain ⟨c₁, j, hc₁, rfl⟩ := exists_e1Vec9_smul hu huon
  obtain ⟨c₂, k, hc₂, rfl⟩ := exists_e1Vec9_smul hw hwon
  have hjk : j ≠ k := by
    rintro rfl
    apply hne
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨c₁ / c₂, ?_⟩
    rw [smul_smul, div_mul_cancel₀ _ hc₂]
  rw [e1SecantVec_smul]
  exact smul_ne_zero (pow_ne_zero 2 (mul_ne_zero hc₁ hc₂)) (e1SecantVec_e1Vec9_ne_zero j k hjk)

/-- Tangent-line third intersection point for `P ∈ E₁(𝔽₇)`. -/
noncomputable def e1TangentProj (P : E1CurvePoint) : E1CurvePoint :=
  let v := P.point.rep
  let hv := P.point.rep_ne_zero
  have hon : e1CubicForm v = 0 := by
    have hP := P.onCurve
    rw [← Projectivization.mk_rep P.point, isOnE1Cubic_mk] at hP
    exact hP
  E1CurvePoint.mk' (e1TangentVec v) (e1TangentVec_ne_zero hv hon) (e1CubicForm_tangentVec v hon)

private theorem e1TangentProj_mk {v : Fin 3 → ZMod 7} (hv : v ≠ 0) (hon : e1CubicForm v = 0) :
    e1TangentProj (E1CurvePoint.mk' v hv hon) =
      E1CurvePoint.mk' (e1TangentVec v) (e1TangentVec_ne_zero hv hon)
        (e1CubicForm_tangentVec v hon) := by
  ext1
  change Projectivization.mk (ZMod 7) (e1TangentVec _) _ =
    Projectivization.mk (ZMod 7) (e1TangentVec v) _
  rw [Projectivization.mk_eq_mk_iff']
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod 7) v hv
  refine ⟨(a : ZMod 7) ^ 4, ?_⟩
  rw [← e1TangentVec_smul]
  have ha' : (a : ZMod 7) • v = (E1CurvePoint.mk' v hv hon).point.rep := ha
  rw [ha']

/-- Secant-line third intersection point for distinct `P ≠ Q` in `E₁(𝔽₇)`. -/
noncomputable def e1SecantProj (P Q : E1CurvePoint) (hne : P ≠ Q) : E1CurvePoint :=
  let u := P.point.rep
  let w := Q.point.rep
  let hu := P.point.rep_ne_zero
  let hw := Q.point.rep_ne_zero
  have huon : e1CubicForm u = 0 := by
    have h := P.onCurve; rw [← Projectivization.mk_rep P.point, isOnE1Cubic_mk] at h; exact h
  have hwon : e1CubicForm w = 0 := by
    have h := Q.onCurve; rw [← Projectivization.mk_rep Q.point, isOnE1Cubic_mk] at h; exact h
  have hne' : Projectivization.mk (ZMod 7) u hu ≠ Projectivization.mk (ZMod 7) w hw := by
    rw [Projectivization.mk_rep, Projectivization.mk_rep]
    exact fun h ↦ hne (E1CurvePoint.ext h)
  E1CurvePoint.mk' (e1SecantVec u w) (e1SecantVec_ne_zero hu hw huon hwon hne')
    (e1CubicForm_secantVec u w huon hwon)

private theorem e1SecantProj_mk {u w : Fin 3 → ZMod 7} (hu : u ≠ 0) (hw : w ≠ 0)
    (huon : e1CubicForm u = 0) (hwon : e1CubicForm w = 0)
    (hne : E1CurvePoint.mk' u hu huon ≠ E1CurvePoint.mk' w hw hwon) :
    e1SecantProj (E1CurvePoint.mk' u hu huon) (E1CurvePoint.mk' w hw hwon) hne =
      E1CurvePoint.mk' (e1SecantVec u w)
        (e1SecantVec_ne_zero hu hw huon hwon (fun h ↦ hne (E1CurvePoint.ext h)))
        (e1CubicForm_secantVec u w huon hwon) := by
  ext1
  change Projectivization.mk (ZMod 7) (e1SecantVec _ _) _ =
    Projectivization.mk (ZMod 7) (e1SecantVec u w) _
  rw [Projectivization.mk_eq_mk_iff']
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod 7) u hu
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod 7) w hw
  refine ⟨((a : ZMod 7) * (b : ZMod 7)) ^ 2, ?_⟩
  rw [← e1SecantVec_smul]
  have ha' : (a : ZMod 7) • u = (E1CurvePoint.mk' u hu huon).point.rep := ha
  have hb' : (b : ZMod 7) • w = (E1CurvePoint.mk' w hw hwon).point.rep := hb
  rw [ha', hb']

/-- Chord-tangent binary operation on `E₁(𝔽₇)`: intersects the tangent line at `P` if `P = Q`,
or the secant line `span {P, Q}` if `P ≠ Q`, with `E₁`. -/
noncomputable def E1CurvePoint.op (P Q : E1CurvePoint) : E1CurvePoint := by
  classical
  exact if h : P = Q then e1TangentProj P else e1SecantProj P Q h

/-- Collinearity of `{P, Q, P ⋆ Q}` in `ℙ (ZMod 7) (Fin 3 → ZMod 7)`. -/
theorem E1CurvePoint.isCollinear_op (P Q : E1CurvePoint) :
    Projectivization.IsCollinear {P.point, Q.point, (E1CurvePoint.op P Q).point} := by
  classical
  by_cases h : P = Q
  · subst h
    have hop : E1CurvePoint.op P P = e1TangentProj P := by
      rw [E1CurvePoint.op]
      exact dite_eq_left rfl
    rw [hop]
    refine ⟨(Submodule.span (ZMod 7) {P.point.rep, e1TangentVec P.point.rep}).projectivization,
      ?_, ?_, ?_⟩
    · rw [Projectivization.Subspace.submodule.apply_symm_apply]
      exact Module.Finite.span_of_finite _ (Set.toFinite _)
    · rw [Projectivization.Subspace.submodule.apply_symm_apply]
      exact Weierstrass.span_two_finrank_le_two _ _
    · intro p hp
      rcases hp with rfl | rfl | rfl
      · have hmem : Projectivization.mk (ZMod 7) P.point.rep P.point.rep_ne_zero ∈
            (Submodule.span (ZMod 7) {P.point.rep, e1TangentVec P.point.rep}).projectivization :=
          (Submodule.mk_mem_projectivization_iff _ _).mpr (Submodule.subset_span (by simp))
        rwa [Projectivization.mk_rep] at hmem
      · have hmem : Projectivization.mk (ZMod 7) P.point.rep P.point.rep_ne_zero ∈
            (Submodule.span (ZMod 7) {P.point.rep, e1TangentVec P.point.rep}).projectivization :=
          (Submodule.mk_mem_projectivization_iff _ _).mpr (Submodule.subset_span (by simp))
        rwa [Projectivization.mk_rep] at hmem
      · change Projectivization.mk (ZMod 7) (e1TangentVec P.point.rep) _ ∈
          (Submodule.span (ZMod 7) {P.point.rep, e1TangentVec P.point.rep}).projectivization
        refine (Submodule.mk_mem_projectivization_iff _ _).mpr (Submodule.subset_span ?_)
        simp
  · have hop : E1CurvePoint.op P Q = e1SecantProj P Q h := by
      rw [E1CurvePoint.op]
      exact dite_eq_right h
    rw [hop]
    refine ⟨(Submodule.span (ZMod 7) {P.point.rep, Q.point.rep}).projectivization,
      ?_, ?_, ?_⟩
    · rw [Projectivization.Subspace.submodule.apply_symm_apply]
      exact Module.Finite.span_of_finite _ (Set.toFinite _)
    · rw [Projectivization.Subspace.submodule.apply_symm_apply]
      exact Weierstrass.span_two_finrank_le_two _ _
    · intro p hp
      rcases hp with rfl | rfl | rfl
      · have hmem : Projectivization.mk (ZMod 7) P.point.rep P.point.rep_ne_zero ∈
            (Submodule.span (ZMod 7) {P.point.rep, Q.point.rep}).projectivization :=
          (Submodule.mk_mem_projectivization_iff _ _).mpr (Submodule.subset_span (by simp))
        rwa [Projectivization.mk_rep] at hmem
      · have hmem : Projectivization.mk (ZMod 7) Q.point.rep Q.point.rep_ne_zero ∈
            (Submodule.span (ZMod 7) {P.point.rep, Q.point.rep}).projectivization :=
          (Submodule.mk_mem_projectivization_iff _ _).mpr (Submodule.subset_span (by simp))
        rwa [Projectivization.mk_rep] at hmem
      · change Projectivization.mk (ZMod 7) (e1SecantVec P.point.rep Q.point.rep) _ ∈
          (Submodule.span (ZMod 7) {P.point.rep, Q.point.rep}).projectivization
        exact (Submodule.mk_mem_projectivization_iff _ _).mpr <| Submodule.sub_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- The base point `𝒪 = [1 : 1 : 1] ∈ E₁(𝔽₇)`. -/
def E1CurvePoint.base : E1CurvePoint :=
  E1CurvePoint.mk' ![1, 1, 1] (by decide) (by decide)

/-- Helper bijection identifying `(ZMod 3)^2` with `Fin 9` for `E1CurvePoint`. -/
def e1FinIndexOfPair : ZMod 3 × ZMod 3 → Fin 9
  | (0, 0) => 0
  | (1, 0) => 1
  | (2, 0) => 2
  | (0, 1) => 3
  | (0, 2) => 4
  | (1, 1) => 5
  | (1, 2) => 6
  | (2, 2) => 7
  | (2, 1) => 8

/-- Inverse helper identifying `Fin 9` with `(ZMod 3)^2`. -/
def e1PairOfFinIndex : Fin 9 → ZMod 3 × ZMod 3
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (2, 0)
  | 3 => (0, 1)
  | 4 => (0, 2)
  | 5 => (1, 1)
  | 6 => (1, 2)
  | 7 => (2, 2)
  | 8 => (2, 1)

/-- Canonical `E₁(𝔽₇)` point corresponding to index `k : Fin 9`. -/
def e1PointOfFin (k : Fin 9) : E1CurvePoint :=
  E1CurvePoint.mk' (e1Vec9 k) (by fin_cases k <;> decide) (e1AffineCoords_on k)

/-- Explicit chart `Shift (1, 0) → E1CurvePoint`. -/
def e1Chart (p : Shift ((1, 0) : ZMod 3 × ZMod 3)) : E1CurvePoint :=
  e1PointOfFin (e1FinIndexOfPair p.val)

private theorem e1PointOfFin_injective : Function.Injective e1PointOfFin := by
  intro j k h
  have hp := congrArg E1CurvePoint.point h
  simp only [e1PointOfFin, E1CurvePoint.mk', Projectivization.mk_eq_mk_iff'] at hp
  rcases hp with ⟨c, hc⟩
  have hc2 : c = 1 := by
    have := congrFun hc 2
    simpa [e1Vec9] using this
  subst hc2
  have hc0 : (e1AffineCoords j).1 = (e1AffineCoords k).1 := by
    simpa [e1Vec9] using (congrFun hc 0).symm
  have hc1 : (e1AffineCoords j).2 = (e1AffineCoords k).2 := by
    simpa [e1Vec9] using (congrFun hc 1).symm
  fin_cases j <;> fin_cases k <;>
    first
    | rfl
    | exact absurd hc0 (by decide)
    | exact absurd hc1 (by decide)

private theorem e1PointOfFin_surjective : Function.Surjective e1PointOfFin := by
  intro P
  have hon : e1CubicForm P.point.rep = 0 := by
    have h := P.onCurve; rw [← Projectivization.mk_rep P.point, isOnE1Cubic_mk] at h; exact h
  obtain ⟨c, k, hc, hrep⟩ := exists_e1Vec9_smul P.point.rep_ne_zero hon
  refine ⟨k, E1CurvePoint.ext ?_⟩
  rw [← Projectivization.mk_rep P.point]
  change Projectivization.mk (ZMod 7) (e1Vec9 k) _ =
    Projectivization.mk (ZMod 7) P.point.rep P.point.rep_ne_zero
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨c⁻¹, by rw [hrep, inv_smul_smul₀ hc]⟩

private theorem pair_of_e1Fin (p : ZMod 3 × ZMod 3) :
    e1PairOfFinIndex (e1FinIndexOfPair p) = p := by
  rcases p with ⟨a₀, a₁⟩
  fin_cases a₀ <;> fin_cases a₁ <;> rfl

/-- Bijectivity of the chart `e1Chart : Shift (1, 0) → E1CurvePoint`. -/
theorem e1Chart_bijective : Function.Bijective e1Chart := by
  have heq : Function.Bijective (fun p : Shift ((1, 0) : ZMod 3 × ZMod 3) ↦
      e1FinIndexOfPair p.val) := by
    refine ⟨fun a b h ↦ ?_, fun k ↦ ⟨⟨e1PairOfFinIndex k⟩, by fin_cases k <;> rfl⟩⟩
    have ha : a.val = e1PairOfFinIndex (e1FinIndexOfPair a.val) := (pair_of_e1Fin a.val).symm
    have hb : b.val = e1PairOfFinIndex (e1FinIndexOfPair b.val) := (pair_of_e1Fin b.val).symm
    exact Shift.ext (ha.trans (congrArg e1PairOfFinIndex h |>.trans hb.symm))
  exact ⟨e1PointOfFin_injective.comp heq.injective, e1PointOfFin_surjective.comp heq.surjective⟩

private theorem e1PointOfFin_op_eq_tangent (k : Fin 9) :
    E1CurvePoint.op (e1PointOfFin k) (e1PointOfFin k) =
      E1CurvePoint.mk' (e1TangentVec (e1Vec9 k))
        (e1TangentVec_ne_zero (by fin_cases k <;> decide) (e1AffineCoords_on k))
        (e1CubicForm_tangentVec _ (e1AffineCoords_on k)) := by
  classical
  have hop : E1CurvePoint.op (e1PointOfFin k) (e1PointOfFin k) =
      e1TangentProj (e1PointOfFin k) := by
    rw [E1CurvePoint.op]
    exact dite_eq_left rfl
  rw [hop]
  exact e1TangentProj_mk (v := e1Vec9 k) (by fin_cases k <;> decide) (e1AffineCoords_on k)

private theorem e1PointOfFin_op_eq_secant {j k : Fin 9} (hjk : j ≠ k) :
    E1CurvePoint.op (e1PointOfFin j) (e1PointOfFin k) =
      E1CurvePoint.mk' (e1SecantVec (e1Vec9 j) (e1Vec9 k))
        (e1SecantVec_ne_zero (by fin_cases j <;> decide) (by fin_cases k <;> decide)
          (e1AffineCoords_on j) (e1AffineCoords_on k)
          (fun h ↦ hjk (e1PointOfFin_injective (E1CurvePoint.ext h))))
        (e1CubicForm_secantVec _ _ (e1AffineCoords_on j) (e1AffineCoords_on k)) := by
  classical
  have hne : e1PointOfFin j ≠ e1PointOfFin k := fun h ↦ hjk (e1PointOfFin_injective h)
  have hop : E1CurvePoint.op (e1PointOfFin j) (e1PointOfFin k) =
      e1SecantProj (e1PointOfFin j) (e1PointOfFin k) hne := by
    rw [E1CurvePoint.op]
    exact dite_eq_right hne
  rw [hop]
  exact e1SecantProj_mk (u := e1Vec9 j) (w := e1Vec9 k)
    (by fin_cases j <;> decide) (by fin_cases k <;> decide)
    (e1AffineCoords_on j) (e1AffineCoords_on k) hne

private theorem e1Point_eq_iff_collinear_zmod7 {u w : Fin 3 → ZMod 7}
    (hu : u ≠ 0) (hw : w ≠ 0) (hw2 : w 2 ≠ 0) :
    Projectivization.mk (ZMod 7) u hu = Projectivization.mk (ZMod 7) w hw ↔
      u 0 * w 2 = w 0 * u 2 ∧ u 1 * w 2 = w 1 * u 2 := by
  rw [Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨c, hc⟩
    have hc0 := congrFun hc 0
    have hc1 := congrFun hc 1
    have hc2 := congrFun hc 2
    simp only [Pi.smul_apply, smul_eq_mul] at hc0 hc1 hc2
    rw [← hc0, ← hc1, ← hc2]
    exact ⟨by ring, by ring⟩
  · rintro ⟨h0, h1⟩
    refine ⟨u 2 / w 2, ?_⟩
    ext i
    fin_cases i
    · simp only [Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue]
      rw [div_mul_eq_mul_div, mul_comm (u 2) (w 0), ← h0, mul_div_cancel_right₀ _ hw2]
    · simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
      rw [div_mul_eq_mul_div, mul_comm (u 2) (w 1), ← h1, mul_div_cancel_right₀ _ hw2]
    · simp only [Pi.smul_apply, smul_eq_mul, Fin.reduceFinMk, Fin.isValue]
      rw [div_mul_cancel₀ _ hw2]

private def e1VecOpCheck (a b : ZMod 3 × ZMod 3) : Bool :=
  let j := e1FinIndexOfPair a
  let k := e1FinIndexOfPair b
  let m := e1FinIndexOfPair ((1, 0) - a - b)
  let w := if j = k then e1TangentVec (e1Vec9 j) else e1SecantVec (e1Vec9 j) (e1Vec9 k)
  decide (w 2 ≠ 0 ∧ e1Vec9 m 0 * w 2 = w 0 * e1Vec9 m 2 ∧
    e1Vec9 m 1 * w 2 = w 1 * e1Vec9 m 2)

private theorem e1VecOpCheck_all : ∀ a b : ZMod 3 × ZMod 3, e1VecOpCheck a b = true := by
  decide

/-- `e1Chart` intertwines the elliptic shift law on `Shift (1, 0)` with the projective
chord-tangent intersection `E1CurvePoint.op`. -/
theorem e1Chart_op (a b : Shift ((1, 0) : ZMod 3 × ZMod 3)) :
    e1Chart (a ⋆ b) = E1CurvePoint.op (e1Chart a) (e1Chart b) := by
  have hchk := e1VecOpCheck_all a.val b.val
  dsimp only [e1VecOpCheck] at hchk
  set j := e1FinIndexOfPair a.val
  set k := e1FinIndexOfPair b.val
  set m := e1FinIndexOfPair ((1, 0) - a.val - b.val)
  change e1PointOfFin m = E1CurvePoint.op (e1PointOfFin j) (e1PointOfFin k)
  by_cases hjk : j = k
  · rw [ite_eq_left hjk] at hchk
    simp only [decide_eq_true_eq] at hchk
    rw [hjk, e1PointOfFin_op_eq_tangent]
    rw [hjk] at hchk
    ext1
    change Projectivization.mk (ZMod 7) (e1Vec9 m) _ =
      Projectivization.mk (ZMod 7) (e1TangentVec (e1Vec9 k)) _
    exact (e1Point_eq_iff_collinear_zmod7 _ _ hchk.1).mpr hchk.2
  · rw [ite_eq_right hjk] at hchk
    simp only [decide_eq_true_eq] at hchk
    rw [e1PointOfFin_op_eq_secant hjk]
    ext1
    change Projectivization.mk (ZMod 7) (e1Vec9 m) _ =
      Projectivization.mk (ZMod 7) (e1SecantVec (e1Vec9 j) (e1Vec9 k)) _
    exact (e1Point_eq_iff_collinear_zmod7 _ _ hchk.1).mpr hchk.2

/-- **Section 2 / Section 5**: The projective cubic `E₁(𝔽₇)` forms an elliptic group under its
geometric chord-tangent intersection law `E1CurvePoint.op`. -/
noncomputable instance E1CurvePoint.instEllipticGroup : EllipticGroup E1CurvePoint where
  op := E1CurvePoint.op
  op_comm P Q := by
    obtain ⟨a, rfl⟩ := e1Chart_bijective.surjective P
    obtain ⟨b, rfl⟩ := e1Chart_bijective.surjective Q
    rw [← e1Chart_op, ← e1Chart_op, op_comm]
  op_op_left P Q := by
    obtain ⟨a, rfl⟩ := e1Chart_bijective.surjective P
    obtain ⟨b, rfl⟩ := e1Chart_bijective.surjective Q
    rw [← e1Chart_op, ← e1Chart_op, op_op_left]
  op_entropic P Q R S := by
    obtain ⟨a, rfl⟩ := e1Chart_bijective.surjective P
    obtain ⟨b, rfl⟩ := e1Chart_bijective.surjective Q
    obtain ⟨c, rfl⟩ := e1Chart_bijective.surjective R
    obtain ⟨d, rfl⟩ := e1Chart_bijective.surjective S
    simp only [← e1Chart_op, op_entropic]

/-- **Example `\label{85}`**: `E₁(𝔽₇)` is isomorphic as an elliptic group to `_{(1,0)}(ℤ/3ℤ)²`. -/
noncomputable def E1CurvePoint.equivShiftOneZero :
    E1CurvePoint ≃ₑ Shift ((1, 0) : ZMod 3 × ZMod 3) :=
  (Equiv.ofBijective ⟨e1Chart, e1Chart_op⟩ e1Chart_bijective).symm

/-- `E₁(𝔽₇)` has cardinality `9`. -/
theorem E1CurvePoint.card_eq_nine : Nat.card E1CurvePoint = 9 := by
  let _instFin : Fintype (Shift ((1, 0) : ZMod 3 × ZMod 3)) :=
    Fintype.ofEquiv _ (Shift.equiv _)
  rw [Nat.card_congr E1CurvePoint.equivShiftOneZero.toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_congr (Shift.equiv _).symm]
  decide

/-- Transport `AssocAdd` across an equality of base points `c₁ = c₂`. -/
def assocAddCongrBase {S : Type*} [EllipticGroup S] {c₁ c₂ : S} (h : c₁ = c₂) :
    AssocAdd S c₁ ≃+ AssocAdd S c₂ where
  toFun x := ⟨x.val⟩
  invFun y := ⟨y.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' x y := AssocAdd.ext (by simp [AssocAdd.val_add, assocAdd_def, h])

/-- The associated abelian group `(E₁(𝔽₇), +_𝒪)` is isomorphic to `(ℤ/3ℤ)²`. -/
noncomputable def E1CurvePoint.assocAddBaseEquiv :
    AssocAdd E1CurvePoint E1CurvePoint.base ≃+ ZMod 3 × ZMod 3 :=
  have hbase : E1CurvePoint.equivShiftOneZero E1CurvePoint.base = ⟨(0, 0)⟩ := by
    apply (E1CurvePoint.equivShiftOneZero.symm).injective
    rw [E1CurvePoint.equivShiftOneZero.symm_apply_apply]
    rfl
  ((E1CurvePoint.equivShiftOneZero.toAddEquiv E1CurvePoint.base).trans
    (assocAddCongrBase hbase)).trans
    (Shift.assocAddEquiv ((1, 0) : ZMod 3 × ZMod 3) (0, 0)).symm

/-- `𝒪 ⋆ 𝒪 = [2 : 4 : 1]` on `E₁(𝔽₇)` (matching Example `\label{85}`). -/
theorem E1CurvePoint.base_op_base :
    E1CurvePoint.base ⋆ E1CurvePoint.base =
      E1CurvePoint.mk' ![2, 4, 1] (by decide) (by decide) := by
  have h0 : E1CurvePoint.base = e1Chart ⟨(0, 0)⟩ := rfl
  have h1 : E1CurvePoint.mk' ![2, 4, 1] (by decide) (by decide) = e1Chart ⟨(1, 0)⟩ := rfl
  rw [h0, h1]
  change E1CurvePoint.op (e1Chart ⟨(0, 0)⟩) (e1Chart ⟨(0, 0)⟩) = e1Chart ⟨(1, 0)⟩
  rw [← e1Chart_op]
  rfl

/-- **Example `\label{exa}`**: `E₁(𝔽₇)` has no flex point (`¬ ∃ P, P ⋆ P = P`). -/
theorem E1CurvePoint.no_flex : ¬ ∃ P : E1CurvePoint, P ⋆ P = P := by
  rintro ⟨P, hP⟩
  have hQ := congrArg E1CurvePoint.equivShiftOneZero hP
  rw [E1CurvePoint.equivShiftOneZero.map_op] at hQ
  have hval := congrArg Shift.val hQ
  simp only [Shift.op_val] at hval
  have hfst := congrArg Prod.fst hval
  change (1 - (E1CurvePoint.equivShiftOneZero P).val.1 -
    (E1CurvePoint.equivShiftOneZero P).val.1) = (E1CurvePoint.equivShiftOneZero P).val.1 at hfst
  have hne : ∀ x : ZMod 3, 1 - x - x ≠ x := by decide
  exact hne _ hfst

/-- **Example `\label{exa}` / `\label{85}`**: `E₁(𝔽₇)` and `E₂(𝔽₇)` are not isomorphic as
elliptic groups, even though their associated abelian groups are both isomorphic to `(ℤ/3ℤ)²`. -/
theorem E1CurvePoint.isEmpty_equiv_e2 :
    IsEmpty (E1CurvePoint ≃ₑ E2Curve.toProjective.Point) := by
  refine ⟨fun e ↦ E1CurvePoint.no_flex ?_⟩
  refine ⟨e.symm 0, e.injective ?_⟩
  rw [e.map_op, e.apply_symm_apply, Weierstrass.zero_op_zero]

end EllipticGroup

end Papers.arxiv_2201_05553
