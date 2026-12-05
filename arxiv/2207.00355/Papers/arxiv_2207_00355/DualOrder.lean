module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayed Kossentini,
   "Radix form in Hyperbolic and Dual numbers", arXiv:2207.00355 (v1),
   https://arxiv.org/abs/2207.00355. Original paper copyright (c) 2022
   Sayed Kossentini, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import PaperLib.Algebra.DualNumber.Basic
public import PaperLib.Algebra.VectorLattice.FAlgebra
public import PaperLib.Analysis.Normed.BanachLattice.LatticeAlgebra
public import Mathlib.Data.EReal.Basic

/-!
# Wickstead Planar Cones, Real Dual Units, and Riesz Algebra Orderings

This module formalizes the planar-cone and order-algebraic foundations for the real dual numbers
`ℝ[ε]` (`DualNumber ℝ`) from Sayed Kossentini, *Radix form in Hyperbolic and Dual numbers*
(`arXiv:2207.00355v1`, Section 1 equation (1.1) and Subsection 2.2), proved under standard Lean
axioms:

1. **Wickstead planar cones (`planarCone`)**: extended-real slope cones
   `P_α^β = {(x, y) ∈ ℝ² | 0 ≤ x ∧ α x ≤ y ≤ β x}` defined cleanly without `±∞ * 0` conventions,
   with `@[simp, grind =]` specializations to finite bounds, `(a, ⊤)`, `(⊥, b)`, `(0, ⊤)`, and
   `(⊥, 0)`, convex-cone closure, and collapse when `β < α`.
2. **Real dual units and inverses**: unit criteria `IsUnit z ↔ normMonoidHom ℝ z ≠ 0 ↔ z.fst ≠ 0`,
   explicit inverse `z⁻¹ = inl z.fst⁻¹ - (z.snd / z.fst ^ 2) • ε`, agreement with `Ring.inverse`,
   and compatibility with `DualNumber.conj`.
3. **Wickstead Riesz algebra cones (`ConePosDual`, `ConeNegDual`) and conjugation isomorphism**:
   Archimedean Riesz-space structures for `P_α^∞` and `P_{-∞}^β`, positive-cone multiplication
   closure and `BanachLattice.IsVectorLatticeAlgebra` characterizations for `0 ≤ α` and `β ≤ 0`
   with sharpness counterexamples when `α < 0` or `0 < β`, and the simultaneous `ℝ`-algebra and
   order isomorphism `(ℝ[ε], P_0^∞) ≃ (ℝ[ε], P_{-∞}^0)` induced by `DualNumber.conj`
   (`conjPosNegIso`, `conjPosNegOrderIso`).

## Main declarations

- `Papers.arxiv_2207_00355.Dual.planarConeLower`,
  `Papers.arxiv_2207_00355.Dual.planarConeUpper`,
  `Papers.arxiv_2207_00355.Dual.planarCone`,
  `Papers.arxiv_2207_00355.Dual.mem_planarCone_coe_coe`,
  `Papers.arxiv_2207_00355.Dual.mem_planarCone_coe_top`,
  `Papers.arxiv_2207_00355.Dual.mem_planarCone_bot_coe`,
  `Papers.arxiv_2207_00355.Dual.mem_planarCone_zero_top`,
  `Papers.arxiv_2207_00355.Dual.mem_planarCone_bot_zero`.
- `Papers.arxiv_2207_00355.Dual.isUnit_real_iff_norm_ne_zero`,
  `Papers.arxiv_2207_00355.Dual.isUnit_real_iff_fst_ne_zero`,
  `Papers.arxiv_2207_00355.Dual.inv_eq_norm_inv_smul_conj`,
  `Papers.arxiv_2207_00355.Dual.inv_eq_sub_eps`,
  `Papers.arxiv_2207_00355.Dual.ringInverse_eq_inv`,
  `Papers.arxiv_2207_00355.Dual.conj_inv_real`.
- `Papers.arxiv_2207_00355.Dual.ConePosDual`,
  `Papers.arxiv_2207_00355.Dual.ConePosDual.isVectorLatticeAlgebra_iff`,
  `Papers.arxiv_2207_00355.Dual.ConePosDual.instIsVectorLatticeAlgebraZero`,
  `Papers.arxiv_2207_00355.Dual.ConeNegDual`,
  `Papers.arxiv_2207_00355.Dual.ConeNegDual.isVectorLatticeAlgebra_iff`,
  `Papers.arxiv_2207_00355.Dual.ConeNegDual.instIsVectorLatticeAlgebraZero`,
  `Papers.arxiv_2207_00355.Dual.conjPosNegIso`,
  `Papers.arxiv_2207_00355.Dual.conjPosNegOrderIso`.

## Source correspondence

- Equation (1.1) (, Section 1): `planarConeLower`, `planarConeUpper`, `planarCone`,
  `mem_planarCone_coe_coe`, `mem_planarCone_coe_top`, `mem_planarCone_bot_coe`,
  `mem_planarCone_zero_top`, `mem_planarCone_bot_zero`, `add_mem_planarCone`,
  `smul_mem_planarCone`, `fst_eq_zero_of_mem_planarCone_of_lt`.
- Subsection 2.2 (units, explicit inverses, Wickstead Riesz algebra cones on `𝔸`, and conjugation
  isomorphism): `isUnit_real_iff_norm_ne_zero`, `isUnit_real_iff_fst_ne_zero`,
  `inv_eq_norm_inv_smul_conj`, `inv_eq_sub_eps`, `ringInverse_eq_inv`, `conj_inv_real`,
  `ConePosDual`, `ConeNegDual`, `ConePosDual.mul_nonneg_of_nonneg`,
  `ConePosDual.exists_nonneg_mul_not_nonneg_of_neg`, `ConePosDual.isVectorLatticeAlgebra_iff`,
  `ConePosDual.instIsVectorLatticeAlgebraZero`, `ConeNegDual.mul_nonneg_of_nonpos`,
  `ConeNegDual.exists_nonneg_mul_not_nonneg_of_pos`, `ConeNegDual.isVectorLatticeAlgebra_iff`,
  `ConeNegDual.instIsVectorLatticeAlgebraZero`, `conjPosNegIso`, `conjPosNegOrderIso`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_00355.Dual

open TrivSqZeroExt DualNumber

/-! ### 1. Wickstead planar cones -/

/-- Lower slope condition `α * p.1 ≤ p.2` for Wickstead's planar cones in `ℝ × ℝ`, with `⊥`
imposing no lower bound and `⊤` unsatisfiable. -/
def planarConeLower (α : EReal) (p : ℝ × ℝ) : Prop :=
  match α with
  | ⊥ => True
  | (a : ℝ) => a * p.1 ≤ p.2
  | ⊤ => False

/-- Definitional unfolding of `planarConeLower`. -/
theorem planarConeLower_def (α : EReal) (p : ℝ × ℝ) :
    planarConeLower α p =
      match α with | ⊥ => True | (a : ℝ) => a * p.1 ≤ p.2 | ⊤ => False := rfl

@[simp, grind =] theorem planarConeLower_bot (p : ℝ × ℝ) : planarConeLower ⊥ p ↔ True := Iff.rfl

@[simp, grind =] theorem planarConeLower_coe (a : ℝ) (p : ℝ × ℝ) :
    planarConeLower a p ↔ a * p.1 ≤ p.2 := Iff.rfl

@[simp, grind =] theorem planarConeLower_zero (p : ℝ × ℝ) : planarConeLower 0 p ↔ 0 ≤ p.2 := by
  rw [← EReal.coe_zero, planarConeLower_coe, zero_mul]

@[simp, grind =] theorem planarConeLower_top (p : ℝ × ℝ) : planarConeLower ⊤ p ↔ False := Iff.rfl

/-- Upper slope condition `p.2 ≤ β * p.1` for Wickstead's planar cones in `ℝ × ℝ`, with `⊤`
imposing no upper bound and `⊥` unsatisfiable. -/
def planarConeUpper (β : EReal) (p : ℝ × ℝ) : Prop :=
  match β with
  | ⊤ => True
  | (b : ℝ) => p.2 ≤ b * p.1
  | ⊥ => False

/-- Definitional unfolding of `planarConeUpper`. -/
theorem planarConeUpper_def (β : EReal) (p : ℝ × ℝ) :
    planarConeUpper β p =
      match β with | ⊤ => True | (b : ℝ) => p.2 ≤ b * p.1 | ⊥ => False := rfl

@[simp, grind =] theorem planarConeUpper_top (p : ℝ × ℝ) : planarConeUpper ⊤ p ↔ True := Iff.rfl

@[simp, grind =] theorem planarConeUpper_coe (b : ℝ) (p : ℝ × ℝ) :
    planarConeUpper b p ↔ p.2 ≤ b * p.1 := Iff.rfl

@[simp, grind =] theorem planarConeUpper_zero (p : ℝ × ℝ) : planarConeUpper 0 p ↔ p.2 ≤ 0 := by
  rw [← EReal.coe_zero, planarConeUpper_coe, zero_mul]

@[simp, grind =] theorem planarConeUpper_bot (p : ℝ × ℝ) : planarConeUpper ⊥ p ↔ False := Iff.rfl

/-- Wickstead's planar cone `{p : ℝ × ℝ | 0 ≤ p.1 ∧ planarConeLower α p ∧ planarConeUpper β p}`
for extended-real slope bounds `α, β : EReal`. -/
def planarCone (α β : EReal) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ planarConeLower α p ∧ planarConeUpper β p}

/-- Explicit set-builder formula for `planarCone`. -/
theorem planarCone_def (α β : EReal) :
    planarCone α β = {p : ℝ × ℝ | 0 ≤ p.1 ∧ planarConeLower α p ∧ planarConeUpper β p} := rfl

/-- General membership criterion for `planarCone`. -/
theorem mem_planarCone_iff (α β : EReal) (p : ℝ × ℝ) :
    p ∈ planarCone α β ↔ 0 ≤ p.1 ∧ planarConeLower α p ∧ planarConeUpper β p := Iff.rfl

/-- Membership in `planarCone a b` for finite real slopes `a, b : ℝ`. -/
@[simp, grind =] theorem mem_planarCone_coe_coe (a b : ℝ) (p : ℝ × ℝ) :
    p ∈ planarCone a b ↔ 0 ≤ p.1 ∧ a * p.1 ≤ p.2 ∧ p.2 ≤ b * p.1 := Iff.rfl

/-- Membership in `planarCone a ⊤` for a finite lower slope `a : ℝ` and unbounded upper slope. -/
@[simp, grind =] theorem mem_planarCone_coe_top (a : ℝ) (p : ℝ × ℝ) :
    p ∈ planarCone a ⊤ ↔ 0 ≤ p.1 ∧ a * p.1 ≤ p.2 := by simp [planarCone]

/-- Membership in `planarCone ⊥ b` for unbounded lower slope and a finite upper slope `b : ℝ`. -/
@[simp, grind =] theorem mem_planarCone_bot_coe (b : ℝ) (p : ℝ × ℝ) :
    p ∈ planarCone ⊥ b ↔ 0 ≤ p.1 ∧ p.2 ≤ b * p.1 := by simp [planarCone]

/-- Membership in the first-quadrant cone `planarCone 0 ⊤`. -/
@[simp, grind =] theorem mem_planarCone_zero_top (p : ℝ × ℝ) :
    p ∈ planarCone 0 ⊤ ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 := by simp [planarCone]

/-- Membership in the fourth-quadrant cone `planarCone ⊥ 0`. -/
@[simp, grind =] theorem mem_planarCone_bot_zero (p : ℝ × ℝ) :
    p ∈ planarCone ⊥ 0 ↔ 0 ≤ p.1 ∧ p.2 ≤ 0 := by simp [planarCone]

/-- Every `planarCone α β` is closed under addition. -/
theorem add_mem_planarCone {α β : EReal} {p q : ℝ × ℝ}
    (hp : p ∈ planarCone α β) (hq : q ∈ planarCone α β) : p + q ∈ planarCone α β := by
  rw [mem_planarCone_iff] at hp hq ⊢
  refine ⟨add_nonneg hp.1 hq.1, ?_, ?_⟩
  · cases α using EReal.rec with
    | bot => trivial
    | coe a => rw [planarConeLower_coe] at hp hq ⊢; change a * (p.1 + q.1) ≤ p.2 + q.2; linarith
    | top => exact hp.2.1
  · cases β using EReal.rec with
    | bot => exact hp.2.2
    | coe b => rw [planarConeUpper_coe] at hp hq ⊢; change p.2 + q.2 ≤ b * (p.1 + q.1); linarith
    | top => trivial

/-- Every `planarCone α β` is closed under nonnegative real scalar multiplication. -/
theorem smul_mem_planarCone {α β : EReal} {c : ℝ} (hc : 0 ≤ c) {p : ℝ × ℝ}
    (hp : p ∈ planarCone α β) : c • p ∈ planarCone α β := by
  rw [mem_planarCone_iff] at hp ⊢
  refine ⟨mul_nonneg hc hp.1, ?_, ?_⟩
  · cases α using EReal.rec with
    | bot => trivial
    | coe a =>
      rw [planarConeLower_coe] at hp ⊢; change a * (c * p.1) ≤ c * p.2
      linarith [mul_le_mul_of_nonneg_left hp.2.1 hc]
    | top => exact hp.2.1
  · cases β using EReal.rec with
    | bot => exact hp.2.2
    | coe b =>
      rw [planarConeUpper_coe] at hp ⊢; change c * p.2 ≤ b * (c * p.1)
      linarith [mul_le_mul_of_nonneg_left hp.2.2 hc]
    | top => trivial

/-- When the slope bounds are inverted (`β < α`), no point with positive first coordinate belongs
to `planarCone α β`. -/
theorem fst_eq_zero_of_mem_planarCone_of_lt {α β : EReal} (hβα : β < α) {p : ℝ × ℝ}
    (hp : p ∈ planarCone α β) : p.1 = 0 := by
  rw [mem_planarCone_iff] at hp
  cases α using EReal.rec with
  | bot => exact (not_lt_bot hβα).elim
  | top => exact hp.2.1.elim
  | coe a =>
    cases β using EReal.rec with
    | bot => exact hp.2.2.elim
    | top => exact (not_top_lt hβα).elim
    | coe b =>
      rw [planarConeLower_coe, planarConeUpper_coe] at hp
      have hba : b < a := EReal.coe_lt_coe_iff.mp hβα
      by_contra hne
      linarith [hp.2.1, hp.2.2, mul_lt_mul_of_pos_right hba (lt_of_le_of_ne hp.1 (Ne.symm hne))]

/-! ### 2. Real dual units, inverses, and Wickstead Riesz algebra cones -/

/-- A real dual number `z : DualNumber ℝ` is a unit if and only if `z.fst ≠ 0`. -/
@[scoped simp, scoped grind =]
theorem isUnit_real_iff_fst_ne_zero (z : DualNumber ℝ) : IsUnit z ↔ z.fst ≠ 0 := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]

/-- A real dual number `z : DualNumber ℝ` is a unit if and only if its algebraic norm
`DualNumber.normMonoidHom ℝ z = z.fst ^ 2` is nonzero. -/
theorem isUnit_real_iff_norm_ne_zero (z : DualNumber ℝ) :
    IsUnit z ↔ DualNumber.normMonoidHom ℝ z ≠ 0 := by
  rw [isUnit_real_iff_fst_ne_zero, normMonoidHom_apply]
  exact not_iff_not.mpr sq_eq_zero_iff.symm

/-- Norm-conjugate formula for the inverse of `z : DualNumber ℝ` with `z.fst ≠ 0`:
`z⁻¹ = (normMonoidHom ℝ z)⁻¹ • conj z`. -/
theorem inv_eq_norm_inv_smul_conj {z : DualNumber ℝ} (hz : z.fst ≠ 0) :
    z⁻¹ = (DualNumber.normMonoidHom ℝ z)⁻¹ • DualNumber.conj z := by
  ext
  · simp only [fst_inv, normMonoidHom_apply, fst_smul, fst_conj, smul_eq_mul]
    rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ hz, mul_one]
  · simp only [snd_inv, normMonoidHom_apply, snd_smul, snd_conj, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, smul_eq_mul]
    ring

/-- Explicit coordinate formula for the inverse of `z : DualNumber ℝ` with `z.fst ≠ 0`:
`z⁻¹ = inl z.fst⁻¹ - (z.snd / z.fst ^ 2) • ε`. -/
theorem inv_eq_sub_eps {z : DualNumber ℝ} (hz : z.fst ≠ 0) :
    z⁻¹ = TrivSqZeroExt.inl z.fst⁻¹ - (z.snd / z.fst ^ 2) • DualNumber.eps := by
  rw [inv_eq_norm_inv_smul_conj hz]
  ext
  · simp only [normMonoidHom_apply, fst_smul, fst_conj, smul_eq_mul, fst_sub, fst_inl, fst_eps,
      mul_zero, sub_zero]
    rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ hz, mul_one]
  · simp only [normMonoidHom_apply, snd_smul, snd_conj, smul_eq_mul, snd_sub, snd_inl, snd_eps,
      mul_one, zero_sub]
    ring

/-- On `DualNumber ℝ`, `Ring.inverse` agrees with the totalized inverse `z⁻¹` everywhere. -/
@[scoped simp, scoped grind =]
theorem ringInverse_eq_inv (z : DualNumber ℝ) : Ring.inverse z = z⁻¹ := by
  by_cases hz : z.fst = 0
  · rw [Ring.inverse_non_unit _ (by simp [hz])]; ext <;> simp [hz]
  · let u : (DualNumber ℝ)ˣ := Units.mkOfMulEqOne z z⁻¹ (TrivSqZeroExt.mul_inv_cancel hz)
    have hu : (u : DualNumber ℝ) = z := rfl
    have hui : (↑u⁻¹ : DualNumber ℝ) = z⁻¹ := rfl
    conv_lhs => rw [← hu]
    rw [Ring.inverse_unit, hui]

/-- Dual conjugation commutes with inversion on `DualNumber ℝ`. -/
@[scoped simp, scoped grind =]
theorem conj_inv_real (z : DualNumber ℝ) : DualNumber.conj z⁻¹ = (DualNumber.conj z)⁻¹ := by
  ext <;> simp

/-- Type synonym for `DualNumber ℝ` equipped with the Riesz-space lattice ordering whose positive
cone is Wickstead's upper-unbounded cone `P_α^∞ = {x + ε y | 0 ≤ x ∧ α * x ≤ y}`. -/
def ConePosDual : ℝ → Type := fun _ ↦ DualNumber ℝ

namespace ConePosDual

/-- Underlying `CommRing` structure on `ConePosDual α`. -/
instance instCommRing (α : ℝ) : CommRing (ConePosDual α) :=
  inferInstanceAs (CommRing (DualNumber ℝ))

/-- Underlying `ℝ`-algebra structure on `ConePosDual α`. -/
instance instAlgebra (α : ℝ) : Algebra ℝ (ConePosDual α) :=
  inferInstanceAs (Algebra ℝ (DualNumber ℝ))

/-- Scalar-tower compatibility for `ℝ` acting on `ConePosDual α`. -/
instance instIsScalarTower (α : ℝ) : IsScalarTower ℝ (ConePosDual α) (ConePosDual α) :=
  inferInstanceAs (IsScalarTower ℝ (DualNumber ℝ) (DualNumber ℝ))

/-- Commutativity of `ℝ`-scalar action with multiplication on `ConePosDual α`. -/
instance instSMulCommClass (α : ℝ) : SMulCommClass ℝ (ConePosDual α) (ConePosDual α) :=
  inferInstanceAs (SMulCommClass ℝ (DualNumber ℝ) (DualNumber ℝ))

/-- Canonical `ℝ`-algebra identification `DualNumber ℝ ≃ₐ[ℝ] ConePosDual α`. -/
def ofDualNumber (α : ℝ) : DualNumber ℝ ≃ₐ[ℝ] ConePosDual α := AlgEquiv.refl

/-- Coordinate shear `z ↦ (z.fst, z.snd - α * z.fst)` identifying `ConePosDual α` linearly with
`ℝ × ℝ` so that `P_α^∞` maps onto the standard positive quadrant `ℝ≥0 × ℝ≥0`. -/
noncomputable def coordLinearEquiv (α : ℝ) : ConePosDual α ≃ₗ[ℝ] ℝ × ℝ where
  toFun z :=
    (((ofDualNumber α).symm z).fst,
      ((ofDualNumber α).symm z).snd - α * ((ofDualNumber α).symm z).fst)
  invFun p := ofDualNumber α (inl p.1 + inr (p.2 + α * p.1))
  left_inv z := (ofDualNumber α).symm.injective (by ext <;> simp)
  right_inv p := by ext <;> simp
  map_add' z w := by
    ext
    · simp only [map_add, fst_add, Prod.fst_add]
    · simp only [map_add, fst_add, snd_add, Prod.snd_add]; ring
  map_smul' r z := by
    ext
    · simp only [map_smul, fst_smul, smul_eq_mul, RingHom.id_apply, Prod.smul_fst]
    · simp only [map_smul, fst_smul, snd_smul, smul_eq_mul, RingHom.id_apply, Prod.smul_snd]; ring

@[simp, grind =] theorem coordLinearEquiv_ofDualNumber (α : ℝ) (z : DualNumber ℝ) :
    coordLinearEquiv α (ofDualNumber α z) = (z.fst, z.snd - α * z.fst) := by
  ext <;> simp [coordLinearEquiv]

@[simp, grind =] theorem coordLinearEquiv_symm_apply (α : ℝ) (p : ℝ × ℝ) :
    (coordLinearEquiv α).symm p = ofDualNumber α (inl p.1 + inr (p.2 + α * p.1)) := rfl

/-- Explicit term-mode `Lattice` structure on `ConePosDual α` pulled back from `ℝ × ℝ` along the
coordinate shear `(x, y) ↦ (x, y - α * x)`. -/
noncomputable instance instLattice (α : ℝ) : Lattice (ConePosDual α) :=
  { PartialOrder.lift (coordLinearEquiv α) (coordLinearEquiv α).injective with
    sup := fun x y ↦ (coordLinearEquiv α).symm (coordLinearEquiv α x ⊔ coordLinearEquiv α y)
    inf := fun x y ↦ (coordLinearEquiv α).symm (coordLinearEquiv α x ⊓ coordLinearEquiv α y)
    le_sup_left := fun x y ↦ by
      change coordLinearEquiv α x ≤ coordLinearEquiv α ((coordLinearEquiv α).symm _)
      rw [LinearEquiv.apply_symm_apply]; exact le_sup_left
    le_sup_right := fun x y ↦ by
      change coordLinearEquiv α y ≤ coordLinearEquiv α ((coordLinearEquiv α).symm _)
      rw [LinearEquiv.apply_symm_apply]; exact le_sup_right
    sup_le := fun x y z h1 h2 ↦ by
      change coordLinearEquiv α ((coordLinearEquiv α).symm _) ≤ coordLinearEquiv α z
      rw [LinearEquiv.apply_symm_apply]; exact sup_le h1 h2
    inf_le_left := fun x y ↦ by
      change coordLinearEquiv α ((coordLinearEquiv α).symm _) ≤ coordLinearEquiv α x
      rw [LinearEquiv.apply_symm_apply]; exact inf_le_left
    inf_le_right := fun x y ↦ by
      change coordLinearEquiv α ((coordLinearEquiv α).symm _) ≤ coordLinearEquiv α y
      rw [LinearEquiv.apply_symm_apply]; exact inf_le_right
    le_inf := fun x y z h1 h2 ↦ by
      change coordLinearEquiv α x ≤ coordLinearEquiv α ((coordLinearEquiv α).symm _)
      rw [LinearEquiv.apply_symm_apply]; exact le_inf h1 h2 }

/-- Order isomorphism `ConePosDual α ≃o ℝ × ℝ` given by `(x, y) ↦ (x, y - α * x)`. -/
noncomputable def coordOrderIso (α : ℝ) : ConePosDual α ≃o ℝ × ℝ where
  toEquiv := (coordLinearEquiv α).toEquiv
  map_rel_iff' := Iff.rfl

@[grind =] theorem le_iff (α : ℝ) (u v : ConePosDual α) :
    u ≤ v ↔ coordLinearEquiv α u ≤ coordLinearEquiv α v := Iff.rfl

/-- Characterization of the positive cone `0 ≤ ofDualNumber α z` in `ConePosDual α`. -/
@[simp, grind =] theorem nonneg_ofDualNumber_iff (α : ℝ) (z : DualNumber ℝ) :
    0 ≤ ofDualNumber α z ↔ 0 ≤ z.fst ∧ α * z.fst ≤ z.snd := by
  simp [le_iff, Prod.le_def, sub_nonneg]

/-- Membership in the positive cone of `ConePosDual α` coincides with membership of `(z.fst, z.snd)`
in `planarCone α ⊤`. -/
theorem nonneg_ofDualNumber_iff_mem_planarCone (α : ℝ) (z : DualNumber ℝ) :
    0 ≤ ofDualNumber α z ↔ (z.fst, z.snd) ∈ planarCone α ⊤ := by simp

/-- Translation monotonicity on `ConePosDual α`. -/
instance instIsOrderedAddMonoid (α : ℝ) : IsOrderedAddMonoid (ConePosDual α) where
  add_le_add_left u v huv w := by
    rw [le_iff] at huv ⊢; rw [map_add, map_add]; exact add_le_add_left huv (coordLinearEquiv α w)

/-- Nonnegative real scalar multiplication is monotone on `ConePosDual α`. -/
instance instPosSMulMono (α : ℝ) : PosSMulMono ℝ (ConePosDual α) where
  smul_le_smul_of_nonneg_left r hr u v huv := by
    rw [le_iff] at huv ⊢; rw [map_smul, map_smul]; exact smul_le_smul_of_nonneg_left huv hr

/-- `ConePosDual α` is an Archimedean lattice-ordered abelian group for every `α : ℝ`. -/
instance instIsArchimedeanLatticeGroup (α : ℝ) : IsArchimedeanLatticeGroup (ConePosDual α) where
  eq_zero_of_forall_nsmul_le u v hu hv h := (coordLinearEquiv α).injective <| by
    rw [map_zero]
    exact IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le
      (by simpa only [le_iff, map_zero] using hu) (by simpa only [le_iff, map_zero] using hv)
      fun n ↦ by simpa only [le_iff, map_nsmul] using h n

/-- At `α = 0`, `1` belongs to the positive cone `P_0^∞`. -/
instance instZeroLEOneClassZero : ZeroLEOneClass (ConePosDual 0) where
  zero_le_one := by rw [← map_one (ofDualNumber 0), nonneg_ofDualNumber_iff]; simp

/-- For `0 ≤ α`, the positive cone `P_α^∞` of `ConePosDual α` is closed under multiplication. -/
theorem mul_nonneg_of_nonneg {α : ℝ} (hα : 0 ≤ α) {u v : ConePosDual α}
    (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ u * v := by
  set z₁ : DualNumber ℝ := (ofDualNumber α).symm u
  set z₂ : DualNumber ℝ := (ofDualNumber α).symm v
  have hu' : 0 ≤ z₁.fst ∧ α * z₁.fst ≤ z₁.snd :=
    (nonneg_ofDualNumber_iff α z₁).mp (by simpa [z₁] using hu)
  have hv' : 0 ≤ z₂.fst ∧ α * z₂.fst ≤ z₂.snd :=
    (nonneg_ofDualNumber_iff α z₂).mp (by simpa [z₂] using hv)
  have huv : u * v = ofDualNumber α (z₁ * z₂) := by simp [z₁, z₂, map_mul]
  rw [huv, nonneg_ofDualNumber_iff]
  refine ⟨mul_nonneg hu'.1 hv'.1, ?_⟩
  simp only [fst_mul, DualNumber.snd_mul]
  linarith [mul_le_mul_of_nonneg_left hv'.2 hu'.1, mul_le_mul_of_nonneg_right hu'.2 hv'.1,
    mul_nonneg hα (mul_nonneg hu'.1 hv'.1)]

/-- Sharpness of `0 ≤ α`: for `α < 0`, `P_α^∞` is not closed under multiplication, witnessed by
`(1 + α • ε) ^ 2 = 1 + (2 * α) • ε`. -/
theorem exists_nonneg_mul_not_nonneg_of_neg {α : ℝ} (hα : α < 0) :
    ∃ u : ConePosDual α, 0 ≤ u ∧ ¬ 0 ≤ u * u := by
  refine ⟨ofDualNumber α (1 + α • DualNumber.eps), by rw [nonneg_ofDualNumber_iff]; simp, ?_⟩
  rw [← map_mul, nonneg_ofDualNumber_iff]
  simp only [fst_mul, fst_add, fst_one, fst_smul, fst_eps, smul_eq_mul, mul_zero, add_zero,
    mul_one, DualNumber.snd_mul, snd_add, snd_one, snd_smul, snd_eps, zero_add, one_mul]
  intro h; linarith [h.2]

/-- `ConePosDual α` is a vector lattice algebra (Riesz algebra) if and only if `0 ≤ α`. -/
theorem isVectorLatticeAlgebra_iff (α : ℝ) :
    BanachLattice.IsVectorLatticeAlgebra (ConePosDual α) ↔ 0 ≤ α := by
  rw [BanachLattice.isVectorLatticeAlgebra_iff]
  refine ⟨fun h ↦ not_lt.mp fun hlt ↦ ?_, fun hα _ _ hu hv ↦ mul_nonneg_of_nonneg hα hu hv⟩
  obtain ⟨u, hu, hnot⟩ := exists_nonneg_mul_not_nonneg_of_neg hlt
  exact hnot (h hu hu)

/-- `ConePosDual 0` is a vector lattice algebra (Riesz algebra). -/
instance instIsVectorLatticeAlgebraZero :
    BanachLattice.IsVectorLatticeAlgebra (ConePosDual 0) :=
  (isVectorLatticeAlgebra_iff 0).mpr le_rfl

end ConePosDual

/-- Type synonym for `DualNumber ℝ` equipped with the Riesz-space lattice ordering whose positive
cone is Wickstead's lower-unbounded cone `P_{-∞}^β = {x + ε y | 0 ≤ x ∧ y ≤ β * x}`. -/
def ConeNegDual : ℝ → Type := fun _ ↦ DualNumber ℝ

namespace ConeNegDual

/-- Underlying `CommRing` structure on `ConeNegDual β`. -/
instance instCommRing (β : ℝ) : CommRing (ConeNegDual β) :=
  inferInstanceAs (CommRing (DualNumber ℝ))

/-- Underlying `ℝ`-algebra structure on `ConeNegDual β`. -/
instance instAlgebra (β : ℝ) : Algebra ℝ (ConeNegDual β) :=
  inferInstanceAs (Algebra ℝ (DualNumber ℝ))

/-- Scalar-tower compatibility for `ℝ` acting on `ConeNegDual β`. -/
instance instIsScalarTower (β : ℝ) : IsScalarTower ℝ (ConeNegDual β) (ConeNegDual β) :=
  inferInstanceAs (IsScalarTower ℝ (DualNumber ℝ) (DualNumber ℝ))

/-- Commutativity of `ℝ`-scalar action with multiplication on `ConeNegDual β`. -/
instance instSMulCommClass (β : ℝ) : SMulCommClass ℝ (ConeNegDual β) (ConeNegDual β) :=
  inferInstanceAs (SMulCommClass ℝ (DualNumber ℝ) (DualNumber ℝ))

/-- Canonical `ℝ`-algebra identification `DualNumber ℝ ≃ₐ[ℝ] ConeNegDual β`. -/
def ofDualNumber (β : ℝ) : DualNumber ℝ ≃ₐ[ℝ] ConeNegDual β := AlgEquiv.refl

/-- Coordinate reflection-shear `z ↦ (z.fst, β * z.fst - z.snd)` identifying `ConeNegDual β`
linearly with `ℝ × ℝ` so that `P_{-∞}^β` maps onto `ℝ≥0 × ℝ≥0`. -/
noncomputable def coordLinearEquiv (β : ℝ) : ConeNegDual β ≃ₗ[ℝ] ℝ × ℝ where
  toFun z :=
    (((ofDualNumber β).symm z).fst,
      β * ((ofDualNumber β).symm z).fst - ((ofDualNumber β).symm z).snd)
  invFun p := ofDualNumber β (inl p.1 + inr (β * p.1 - p.2))
  left_inv z := (ofDualNumber β).symm.injective (by ext <;> simp)
  right_inv p := by ext <;> simp
  map_add' z w := by
    ext
    · simp only [map_add, fst_add, Prod.fst_add]
    · simp only [map_add, fst_add, snd_add, Prod.snd_add]; ring
  map_smul' r z := by
    ext
    · simp only [map_smul, fst_smul, smul_eq_mul, RingHom.id_apply, Prod.smul_fst]
    · simp only [map_smul, fst_smul, snd_smul, smul_eq_mul, RingHom.id_apply, Prod.smul_snd]; ring

@[simp, grind =] theorem coordLinearEquiv_ofDualNumber (β : ℝ) (z : DualNumber ℝ) :
    coordLinearEquiv β (ofDualNumber β z) = (z.fst, β * z.fst - z.snd) := by
  ext <;> simp [coordLinearEquiv]

@[simp, grind =] theorem coordLinearEquiv_symm_apply (β : ℝ) (p : ℝ × ℝ) :
    (coordLinearEquiv β).symm p = ofDualNumber β (inl p.1 + inr (β * p.1 - p.2)) := rfl

/-- Explicit term-mode `Lattice` structure on `ConeNegDual β` pulled back from `ℝ × ℝ` along
`(x, y) ↦ (x, β * x - y)`. -/
noncomputable instance instLattice (β : ℝ) : Lattice (ConeNegDual β) :=
  { PartialOrder.lift (coordLinearEquiv β) (coordLinearEquiv β).injective with
    sup := fun x y ↦ (coordLinearEquiv β).symm (coordLinearEquiv β x ⊔ coordLinearEquiv β y)
    inf := fun x y ↦ (coordLinearEquiv β).symm (coordLinearEquiv β x ⊓ coordLinearEquiv β y)
    le_sup_left := fun x y ↦ by
      change coordLinearEquiv β x ≤ coordLinearEquiv β ((coordLinearEquiv β).symm _)
      rw [LinearEquiv.apply_symm_apply]; exact le_sup_left
    le_sup_right := fun x y ↦ by
      change coordLinearEquiv β y ≤ coordLinearEquiv β ((coordLinearEquiv β).symm _)
      rw [LinearEquiv.apply_symm_apply]; exact le_sup_right
    sup_le := fun x y z h1 h2 ↦ by
      change coordLinearEquiv β ((coordLinearEquiv β).symm _) ≤ coordLinearEquiv β z
      rw [LinearEquiv.apply_symm_apply]; exact sup_le h1 h2
    inf_le_left := fun x y ↦ by
      change coordLinearEquiv β ((coordLinearEquiv β).symm _) ≤ coordLinearEquiv β x
      rw [LinearEquiv.apply_symm_apply]; exact inf_le_left
    inf_le_right := fun x y ↦ by
      change coordLinearEquiv β ((coordLinearEquiv β).symm _) ≤ coordLinearEquiv β y
      rw [LinearEquiv.apply_symm_apply]; exact inf_le_right
    le_inf := fun x y z h1 h2 ↦ by
      change coordLinearEquiv β x ≤ coordLinearEquiv β ((coordLinearEquiv β).symm _)
      rw [LinearEquiv.apply_symm_apply]; exact le_inf h1 h2 }

/-- Order isomorphism `ConeNegDual β ≃o ℝ × ℝ` given by `(x, y) ↦ (x, β * x - y)`. -/
noncomputable def coordOrderIso (β : ℝ) : ConeNegDual β ≃o ℝ × ℝ where
  toEquiv := (coordLinearEquiv β).toEquiv
  map_rel_iff' := Iff.rfl

@[grind =] theorem le_iff (β : ℝ) (u v : ConeNegDual β) :
    u ≤ v ↔ coordLinearEquiv β u ≤ coordLinearEquiv β v := Iff.rfl

/-- Characterization of the positive cone `0 ≤ ofDualNumber β z` in `ConeNegDual β`. -/
@[simp, grind =] theorem nonneg_ofDualNumber_iff (β : ℝ) (z : DualNumber ℝ) :
    0 ≤ ofDualNumber β z ↔ 0 ≤ z.fst ∧ z.snd ≤ β * z.fst := by
  simp [le_iff, Prod.le_def, sub_nonneg]

/-- Membership in the positive cone of `ConeNegDual β` coincides with membership of `(z.fst, z.snd)`
in `planarCone ⊥ β`. -/
theorem nonneg_ofDualNumber_iff_mem_planarCone (β : ℝ) (z : DualNumber ℝ) :
    0 ≤ ofDualNumber β z ↔ (z.fst, z.snd) ∈ planarCone ⊥ β := by simp

/-- Translation monotonicity on `ConeNegDual β`. -/
instance instIsOrderedAddMonoid (β : ℝ) : IsOrderedAddMonoid (ConeNegDual β) where
  add_le_add_left u v huv w := by
    rw [le_iff] at huv ⊢; rw [map_add, map_add]; exact add_le_add_left huv (coordLinearEquiv β w)

/-- Nonnegative real scalar multiplication is monotone on `ConeNegDual β`. -/
instance instPosSMulMono (β : ℝ) : PosSMulMono ℝ (ConeNegDual β) where
  smul_le_smul_of_nonneg_left r hr u v huv := by
    rw [le_iff] at huv ⊢; rw [map_smul, map_smul]; exact smul_le_smul_of_nonneg_left huv hr

/-- `ConeNegDual β` is an Archimedean lattice-ordered abelian group for every `β : ℝ`. -/
instance instIsArchimedeanLatticeGroup (β : ℝ) : IsArchimedeanLatticeGroup (ConeNegDual β) where
  eq_zero_of_forall_nsmul_le u v hu hv h := (coordLinearEquiv β).injective <| by
    rw [map_zero]
    exact IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le
      (by simpa only [le_iff, map_zero] using hu) (by simpa only [le_iff, map_zero] using hv)
      fun n ↦ by simpa only [le_iff, map_nsmul] using h n

/-- At `β = 0`, `1` belongs to the positive cone `P_{-∞}^0`. -/
instance instZeroLEOneClassZero : ZeroLEOneClass (ConeNegDual 0) where
  zero_le_one := by rw [← map_one (ofDualNumber 0), nonneg_ofDualNumber_iff]; simp

/-- For `β ≤ 0`, the positive cone `P_{-∞}^β` of `ConeNegDual β` is closed under multiplication. -/
theorem mul_nonneg_of_nonpos {β : ℝ} (hβ : β ≤ 0) {u v : ConeNegDual β}
    (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ u * v := by
  set z₁ : DualNumber ℝ := (ofDualNumber β).symm u
  set z₂ : DualNumber ℝ := (ofDualNumber β).symm v
  have hu' : 0 ≤ z₁.fst ∧ z₁.snd ≤ β * z₁.fst :=
    (nonneg_ofDualNumber_iff β z₁).mp (by simpa [z₁] using hu)
  have hv' : 0 ≤ z₂.fst ∧ z₂.snd ≤ β * z₂.fst :=
    (nonneg_ofDualNumber_iff β z₂).mp (by simpa [z₂] using hv)
  have huv : u * v = ofDualNumber β (z₁ * z₂) := by simp [z₁, z₂, map_mul]
  rw [huv, nonneg_ofDualNumber_iff]
  refine ⟨mul_nonneg hu'.1 hv'.1, ?_⟩
  simp only [fst_mul, DualNumber.snd_mul]
  linarith [mul_le_mul_of_nonneg_left hv'.2 hu'.1, mul_le_mul_of_nonneg_right hu'.2 hv'.1,
    mul_nonpos_of_nonpos_of_nonneg hβ (mul_nonneg hu'.1 hv'.1)]

/-- Sharpness of `β ≤ 0`: for `0 < β`, `P_{-∞}^β` is not closed under multiplication, witnessed by
`(1 + β • ε) ^ 2 = 1 + (2 * β) • ε`. -/
theorem exists_nonneg_mul_not_nonneg_of_pos {β : ℝ} (hβ : 0 < β) :
    ∃ u : ConeNegDual β, 0 ≤ u ∧ ¬ 0 ≤ u * u := by
  refine ⟨ofDualNumber β (1 + β • DualNumber.eps), by rw [nonneg_ofDualNumber_iff]; simp, ?_⟩
  rw [← map_mul, nonneg_ofDualNumber_iff]
  simp only [fst_mul, fst_add, fst_one, fst_smul, fst_eps, smul_eq_mul, mul_zero, add_zero,
    mul_one, DualNumber.snd_mul, snd_add, snd_one, snd_smul, snd_eps, zero_add, one_mul]
  intro h; linarith [h.2]

/-- `ConeNegDual β` is a vector lattice algebra (Riesz algebra) if and only if `β ≤ 0`. -/
theorem isVectorLatticeAlgebra_iff (β : ℝ) :
    BanachLattice.IsVectorLatticeAlgebra (ConeNegDual β) ↔ β ≤ 0 := by
  rw [BanachLattice.isVectorLatticeAlgebra_iff]
  refine ⟨fun h ↦ not_lt.mp fun hlt ↦ ?_, fun hβ _ _ hu hv ↦ mul_nonneg_of_nonpos hβ hu hv⟩
  obtain ⟨u, hu, hnot⟩ := exists_nonneg_mul_not_nonneg_of_pos hlt
  exact hnot (h hu hu)

/-- `ConeNegDual 0` is a vector lattice algebra (Riesz algebra). -/
instance instIsVectorLatticeAlgebraZero :
    BanachLattice.IsVectorLatticeAlgebra (ConeNegDual 0) :=
  (isVectorLatticeAlgebra_iff 0).mpr le_rfl

end ConeNegDual

/-- `ℝ`-algebra isomorphism `ConePosDual 0 ≃ₐ[ℝ] ConeNegDual 0` induced by dual conjugation
`x + ε y ↦ x - ε y`. -/
def conjPosNegIso : ConePosDual 0 ≃ₐ[ℝ] ConeNegDual 0 :=
  (ConePosDual.ofDualNumber 0).symm.trans
    ((DualNumber.conjAlgEquiv ℝ ℝ).trans (ConeNegDual.ofDualNumber 0))

@[simp, grind =] theorem conjPosNegIso_ofDualNumber (z : DualNumber ℝ) :
    conjPosNegIso (ConePosDual.ofDualNumber 0 z) =
      ConeNegDual.ofDualNumber 0 (DualNumber.conj z) := by simp [conjPosNegIso]

@[simp, grind =] theorem conjPosNegIso_symm_ofDualNumber (z : DualNumber ℝ) :
    conjPosNegIso.symm (ConeNegDual.ofDualNumber 0 z) =
      ConePosDual.ofDualNumber 0 (DualNumber.conj z) := by simp [conjPosNegIso]

/-- Order isomorphism `ConePosDual 0 ≃o ConeNegDual 0` induced by dual conjugation, sharing the
same underlying bijection as `conjPosNegIso` between `(ℝ[ε], P_0^∞)` and `(ℝ[ε], P_{-∞}^0)`. -/
def conjPosNegOrderIso : ConePosDual 0 ≃o ConeNegDual 0 where
  toEquiv := conjPosNegIso.toEquiv
  map_rel_iff' {u v} := by
    set z₁ : DualNumber ℝ := (ConePosDual.ofDualNumber 0).symm u
    set z₂ : DualNumber ℝ := (ConePosDual.ofDualNumber 0).symm v
    have hu : u = ConePosDual.ofDualNumber 0 z₁ := by simp [z₁]
    have hv : v = ConePosDual.ofDualNumber 0 z₂ := by simp [z₂]
    rw [hu, hv]; simp [ConePosDual.le_iff, ConeNegDual.le_iff, Prod.le_def]

@[simp, grind =] theorem coe_conjPosNegOrderIso :
    (conjPosNegOrderIso : ConePosDual 0 → ConeNegDual 0) = conjPosNegIso := rfl

end Papers.arxiv_2207_00355.Dual
