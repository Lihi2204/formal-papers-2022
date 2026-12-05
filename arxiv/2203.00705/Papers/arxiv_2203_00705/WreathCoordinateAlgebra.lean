module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andy R. Magid, "The Complete Picard Vessiot
   Closure", arXiv:2203.00705 (arXiv:2203.00705v1), https://arxiv.org/abs/2203.00705. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2203_00705.IteratedLogSubfields
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Algebra.Group.Subgroup.MulOpposite

import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.CharZero.Infinite

/-!
# Wreath-Product Differential Galois Group and Proaffine Coordinate Algebra

Formalization of the wreath-product differential Galois group isomorphism $G(E/F)^{\mathrm{op}}
\simeq \mathrm{Map}(C, C) \rtimes C$ for $E = F(y, \{z_a \mid a \in C\})$ over $F = C(t)$, the
non-LPV theorem for $E/F$ (containing no Picard--Vessiot subfield over $F$ containing $z_0$), the
fixed-field collapse of the proper Zariski-closed shift subgroup `{(0, b) | b ∈ C}`, and the
proaffine coordinate ring $C[\{X_c \mid c \in C\}, Y]$ with left-translation polynomiality and
right-translation non-morphism over $\mathbb{C}$ via `Complex.exp`, formalized in Lean with standard
axioms.

## Main declarations

- `Papers.«arxiv-2203.00705».IteratedLogWreathGroup`, `Papers.«arxiv-2203.00705».mkWreath`,
  `Papers.«arxiv-2203.00705».diffGalIteratedLogEquiv`: regular wreath product
  $\mathrm{Map}(C, C) \rtimes C$ and differential Galois group isomorphism.
- `Papers.«arxiv-2203.00705».not_exists_isPicardVessiotSubfield_mem_iteratedLog`: non-LPV
  theorem showing $E$ contains no PV subfield containing $z_0$ over $F$.
- `Papers.«arxiv-2203.00705».shiftSubgroup`,
  `Papers.«arxiv-2203.00705».diffFixedField_shiftSubgroup_eq_bot`: proper shift subgroup and its
  fixed-field collapse to `⊥`.
- `Papers.«arxiv-2203.00705».evalWreathCoord`,
  `Papers.«arxiv-2203.00705».evalWreathCoord_injective`,
  `Papers.«arxiv-2203.00705».evalWreathCoord_left_trans`,
  `Papers.«arxiv-2203.00705».evalWreathCoord_right_trans_exp`,
  `Papers.«arxiv-2203.00705».complex_exp_not_mem_range_evalWreathCoord`: proaffine coordinate
  ring, left-translation polynomiality, and right-translation non-polynomiality over `ℂ`.

## Source correspondence

Corresponds to Andy R. Magid, *The Complete Picard Vessiot Closure* (`arXiv:2203.00705v1`),
Section 4 (`\label{S:example}`, lines 306--385), together with the shift-subgroup fixed-field
collapse witness for the semi-Galois correspondence.

## Formalization notes

None.
-/

@[expose] public section

open scoped IntermediateField MvPolynomial

namespace Papers.arxiv_2203_00705

attribute [local instance 2000] Ring.toIntAlgebra

/-! ### Part 1: Wreath-product Galois group `Map(C, C) ⋊ C`, non-LPVness, and shift subgroup -/

section WreathGaloisGroup

/-- Additive automorphism action of `C` on `C → C`: `(a • f)(x) = f(x + a)` (with `AddAut`
composition as `+` and identity as `0`). -/
def shiftAddAutHom (C : Type*) [AddCommGroup C] :
    C →+ AddAut (C → C) where
  toFun a :=
    { toFun := fun f x => f (x + a)
      invFun := fun f x => f (x - a)
      left_inv := fun f => by ext x; simp
      right_inv := fun f => by ext x; simp
      map_add' := fun _ _ => rfl }
  map_zero' := by
    apply AddEquiv.ext; intro f; ext x
    change f (x + 0) = f x
    rw [add_zero]
  map_add' a b := by
    apply AddEquiv.ext; intro f; ext x
    rw [AddAut.add_apply]
    change f (x + (a + b)) = f (x + a + b)
    rw [add_assoc]

/-- Evaluation of `shiftAddAutHom C a f` at `x`. -/
@[simp, grind =]
theorem shiftAddAutHom_apply {C : Type*} [AddCommGroup C] (a : C) (f : C → C) (x : C) :
    shiftAddAutHom C a f x = f (x + a) := rfl

/-- Group-homomorphism version of the shift action on `Multiplicative (C → C)`. -/
def shiftMulAutHom (C : Type*) [AddCommGroup C] :
    Multiplicative C →* MulAut (Multiplicative (C → C)) :=
  (MulAutMultiplicative (C → C)).symm.toMonoidHom.comp (shiftAddAutHom C).toMultiplicative

/-- Regular wreath-product group `Map(C, C) ⋊ C` (`Multiplicative (C → C) ⋊* Multiplicative C`)
realized via `SemidirectProduct`. -/
abbrev IteratedLogWreathGroup (C : Type*) [AddCommGroup C] :=
  SemidirectProduct (Multiplicative (C → C)) (Multiplicative C) (shiftMulAutHom C)

/-- Construct an element `(f, b)` of `IteratedLogWreathGroup C` from `f : C → C` and `b : C`. -/
def mkWreath {C : Type*} [AddCommGroup C] (f : C → C) (b : C) :
    IteratedLogWreathGroup C :=
  ⟨Multiplicative.ofAdd f, Multiplicative.ofAdd b⟩

/-- Left coordinate (`C → C`) of an element of `IteratedLogWreathGroup C`. -/
def wreathMap {C : Type*} [AddCommGroup C] (g : IteratedLogWreathGroup C) : C → C :=
  Multiplicative.toAdd g.left

/-- Right coordinate (`C`) of an element of `IteratedLogWreathGroup C`. -/
def wreathShift {C : Type*} [AddCommGroup C] (g : IteratedLogWreathGroup C) : C :=
  Multiplicative.toAdd g.right

@[simp, grind =]
theorem wreathMap_mkWreath {C : Type*} [AddCommGroup C] (f : C → C) (b : C) :
    wreathMap (mkWreath f b) = f := rfl

@[simp, grind =]
theorem wreathShift_mkWreath {C : Type*} [AddCommGroup C] (f : C → C) (b : C) :
    wreathShift (mkWreath f b) = b := rfl

@[ext]
theorem wreath_ext {C : Type*} [AddCommGroup C] {g₁ g₂ : IteratedLogWreathGroup C}
    (h1 : wreathMap g₁ = wreathMap g₂) (h2 : wreathShift g₁ = wreathShift g₂) : g₁ = g₂ := by
  cases g₁; cases g₂; congr 1

/-- Identity element of `IteratedLogWreathGroup C` as `(0, 0)`. -/
theorem mkWreath_one {C : Type*} [AddCommGroup C] :
    (1 : IteratedLogWreathGroup C) = mkWreath 0 0 := rfl

/-- Explicit semidirect multiplication formula `(f₁, b₁) * (f₂, b₂) = (x ↦ f₁ x + f₂ (x + b₁),
b₁ + b₂)`. -/
@[simp, grind =]
theorem mkWreath_mul {C : Type*} [AddCommGroup C] (f₁ f₂ : C → C) (b₁ b₂ : C) :
    mkWreath f₁ b₁ * mkWreath f₂ b₂ = mkWreath (fun x => f₁ x + f₂ (x + b₁)) (b₁ + b₂) := by
  apply wreath_ext
  · ext x
    change wreathMap (mkWreath f₁ b₁) x +
      (shiftMulAutHom C (Multiplicative.ofAdd b₁) (Multiplicative.ofAdd f₂)).toAdd x =
      f₁ x + f₂ (x + b₁)
    change f₁ x + shiftAddAutHom C b₁ f₂ x = f₁ x + f₂ (x + b₁)
    rw [shiftAddAutHom_apply]
  · rfl

@[simp, grind =]
theorem mkWreath_inv {C : Type*} [AddCommGroup C] (f : C → C) (b : C) :
    (mkWreath f b)⁻¹ = mkWreath (fun x => -f (x - b)) (-b) := by
  apply mul_left_cancel (a := mkWreath f b)
  rw [mul_inv_cancel, mkWreath_one, mkWreath_mul]
  ext x <;> simp [sub_eq_add_neg, add_assoc]

/-- Action of an automorphism `σ ∈ G(E/F)` on `y` and each `z a` produces additive shift
constants `b ∈ C` and `c ∈ C` with `σ(y) = y + b` and `σ(z a) = z (a + b) + c`. -/
lemma diffGal_log_iterated_action {C Ω : Type*} [Field C] [CharZero C] [Field Ω]
    [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_nnc : Derivation.HasNoNewConstants (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    {z : C → Ω}
    (hz : ∀ a : C, D_Ω (z a) =
      ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
        algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    (hE_diff : (iteratedLogSubfield C y z).IsDifferentialIntermediateField D_Ω)
    (σ : Derivation.diffGal (RatFunc C) hE_diff.restrictDerivation) :
    (∃ b : C, ((σ : iteratedLogSubfield C y z ≃ₐ[RatFunc C] iteratedLogSubfield C y z)
        ⟨y, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inl rfl)⟩ : Ω) =
      y + algebraMap (RatFunc C) Ω (RatFunc.C b)) ∧
    (∀ b : C,
      ((σ : iteratedLogSubfield C y z ≃ₐ[RatFunc C] iteratedLogSubfield C y z)
        ⟨y, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inl rfl)⟩ : Ω) =
      y + algebraMap (RatFunc C) Ω (RatFunc.C b) →
      ∀ a : C, ∃ c : C,
        ((σ : iteratedLogSubfield C y z ≃ₐ[RatFunc C] iteratedLogSubfield C y z)
          ⟨z a, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inr ⟨a, rfl⟩)⟩ : Ω) =
        z (a + b) + algebraMap (RatFunc C) Ω (RatFunc.C c)) := by
  let E := iteratedLogSubfield C y z
  let yE : E := ⟨y, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inl rfl)⟩
  let zE : C → E := fun a =>
    ⟨z a, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inr ⟨a, rfl⟩)⟩
  have hσ_y_der : D_Ω (((σ : E ≃ₐ[RatFunc C] E) yE : E) : Ω) = D_Ω y := by
    have h1 : (hE_diff.restrictDerivation ((σ : E ≃ₐ[RatFunc C] E) yE) : Ω) =
        (((σ : E ≃ₐ[RatFunc C] E) (hE_diff.restrictDerivation yE) : E) : Ω) :=
      congrArg Subtype.val (σ.2 yE).symm
    change D_Ω (((σ : E ≃ₐ[RatFunc C] E) yE : E) : Ω) = _ at h1
    rw [h1]
    have hy_alg : hE_diff.restrictDerivation yE =
        algebraMap (RatFunc C) E (RatFunc.X : RatFunc C)⁻¹ := by
      apply Subtype.ext
      change D_Ω y = (algebraMap (RatFunc C) E (RatFunc.X : RatFunc C)⁻¹ : Ω)
      rw [hy]
      change (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹ =
        algebraMap (RatFunc C) Ω (RatFunc.X : RatFunc C)⁻¹
      rw [map_inv₀]
    rw [hy_alg, (σ : E ≃ₐ[RatFunc C] E).commutes]
    change algebraMap (RatFunc C) Ω (RatFunc.X : RatFunc C)⁻¹ = D_Ω y
    rw [map_inv₀, hy]
  have hy_const : (((σ : E ≃ₐ[RatFunc C] E) yE : E) : Ω) - y ∈ D_Ω.constantSubring := by
    rw [Derivation.mem_constantSubring_iff, map_sub, hσ_y_der, sub_self]
  obtain ⟨b_rf, hb_rf, hb_rf_eq⟩ := h_nnc _ hy_const
  obtain ⟨b, rfl⟩ := mem_constantSubfield_ratFuncDeriv_iff.mp hb_rf
  refine ⟨⟨b, by linear_combination -hb_rf_eq⟩, fun b' hb' a => ?_⟩
  have hσ_z_der : D_Ω (((σ : E ≃ₐ[RatFunc C] E) (zE a) : E) : Ω) = D_Ω (z (a + b')) := by
    have h1 : (hE_diff.restrictDerivation ((σ : E ≃ₐ[RatFunc C] E) (zE a)) : Ω) =
        (((σ : E ≃ₐ[RatFunc C] E) (hE_diff.restrictDerivation (zE a)) : E) : Ω) :=
      congrArg Subtype.val (σ.2 (zE a)).symm
    change D_Ω (((σ : E ≃ₐ[RatFunc C] E) (zE a) : E) : Ω) = _ at h1
    rw [h1]
    have hza_alg : hE_diff.restrictDerivation (zE a) =
        ((yE + algebraMap (RatFunc C) E (RatFunc.C a)) *
          algebraMap (RatFunc C) E RatFunc.X)⁻¹ := by
      apply Subtype.ext
      change D_Ω (z a) = ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
        algebraMap (RatFunc C) Ω RatFunc.X)⁻¹
      exact hz a
    rw [hza_alg, map_inv₀, map_mul, map_add, (σ : E ≃ₐ[RatFunc C] E).commutes,
      (σ : E ≃ₐ[RatFunc C] E).commutes]
    change (((((σ : E ≃ₐ[RatFunc C] E) yE : E) : Ω) +
        algebraMap (RatFunc C) Ω (RatFunc.C a)) * algebraMap (RatFunc C) Ω RatFunc.X)⁻¹ =
      D_Ω (z (a + b'))
    rw [hb', hz (a + b'), map_add, map_add]
    ring_nf
  have hz_const : (((σ : E ≃ₐ[RatFunc C] E) (zE a) : E) : Ω) - z (a + b') ∈
      D_Ω.constantSubring := by
    rw [Derivation.mem_constantSubring_iff, map_sub, hσ_z_der, sub_self]
  obtain ⟨c_rf, hc_rf, hc_rf_eq⟩ := h_nnc _ hz_const
  obtain ⟨c, rfl⟩ := mem_constantSubfield_ratFuncDeriv_iff.mp hc_rf
  exact ⟨c, by linear_combination -hc_rf_eq⟩

/-- Canonical `(RatFunc C)`-algebra isomorphism from the rational function field
`FractionRing (MvPolynomial (Option C) (RatFunc C))` onto `iteratedLogSubfield C y z`. -/
noncomputable def iteratedLogFractionEquiv {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (RatFunc C) Ω] {y : Ω} {z : C → Ω}
    (h_indep : AlgebraicIndependent (RatFunc C) (fun o : Option C => o.elim y z)) :
    FractionRing (MvPolynomial (Option C) (RatFunc C)) ≃ₐ[RatFunc C]
      iteratedLogSubfield C y z :=
  let eqRange :
      IntermediateField.adjoin (RatFunc C) (Set.range (fun o : Option C => o.elim y z)) ≃ₐ[
        RatFunc C] iteratedLogSubfield C y z :=
    IntermediateField.equivOfEq (by
      have hset : Set.range (fun o : Option C => o.elim y z) = {y} ∪ Set.range z := by
        ext w
        simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range, Option.exists]
        exact ⟨fun h => h.elim (fun h1 => Or.inl h1.symm) (fun ⟨a, ha⟩ => Or.inr ⟨a, ha⟩),
          fun h => h.elim (fun h1 => Or.inl h1.symm) (fun ⟨a, ha⟩ => Or.inr ⟨a, ha⟩)⟩
      rw [hset]
      rfl)
  h_indep.aevalEquivField.trans eqRange

/-- Image of the coordinate indeterminate `MvPolynomial.X o` under `iteratedLogFractionEquiv`. -/
lemma iteratedLogFractionEquiv_gen {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (RatFunc C) Ω] {y : Ω} {z : C → Ω}
    (h_indep : AlgebraicIndependent (RatFunc C) (fun o : Option C => o.elim y z))
    (o : Option C) :
    (iteratedLogFractionEquiv h_indep
      (algebraMap (MvPolynomial (Option C) (RatFunc C))
        (FractionRing (MvPolynomial (Option C) (RatFunc C)))
        (MvPolynomial.X o)) : Ω) = o.elim y z := by
  change (h_indep.aevalEquivField (algebraMap _ _ (MvPolynomial.X o)) : Ω) = o.elim y z
  rw [h_indep.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X]

/-- Surjectivity builder for `G(E/F)`: for any `f : C → C` and `b : C`, constructs a differential
`F`-automorphism of `E = iteratedLogSubfield C y z` sending `y ↦ y + b` and
`z a ↦ z (a + b) + f a`. -/
lemma exists_diffGal_of_wreath {C Ω : Type*} [Field C] [CharZero C] [Field Ω]
    [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    {z : C → Ω}
    (hz : ∀ a : C, D_Ω (z a) =
      ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
        algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    (hE_diff : (iteratedLogSubfield C y z).IsDifferentialIntermediateField D_Ω)
    (h_indep : AlgebraicIndependent (RatFunc C) (fun o : Option C => o.elim y z))
    (f : C → C) (b : C) :
    ∃ σ : Derivation.diffGal (RatFunc C) hE_diff.restrictDerivation,
      (((σ : iteratedLogSubfield C y z ≃ₐ[RatFunc C] iteratedLogSubfield C y z)
        ⟨y, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inl rfl)⟩ : Ω) =
        y + algebraMap (RatFunc C) Ω (RatFunc.C b)) ∧
      (∀ a : C, ((σ : iteratedLogSubfield C y z ≃ₐ[RatFunc C] iteratedLogSubfield C y z)
        ⟨z a, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inr ⟨a, rfl⟩)⟩ : Ω) =
        z (a + b) + algebraMap (RatFunc C) Ω (RatFunc.C (f a))) := by
  classical
  let F := RatFunc C
  let E := iteratedLogSubfield C y z
  let ι := Option C
  let e : FractionRing (MvPolynomial ι F) ≃ₐ[F] E := iteratedLogFractionEquiv h_indep
  have he_gen := iteratedLogFractionEquiv_gen h_indep
  let mkPolyMap : (C → C) → C → MvPolynomial ι F →ₐ[F] MvPolynomial ι F := fun f₀ b₀ =>
    MvPolynomial.aeval fun o => o.elim
      (MvPolynomial.X none + MvPolynomial.C (RatFunc.C b₀))
      (fun a => MvPolynomial.X (some (a + b₀)) + MvPolynomial.C (RatFunc.C (f₀ a)))
  let mkPolyEquiv : (C → C) → C → MvPolynomial ι F ≃ₐ[F] MvPolynomial ι F := fun f₀ b₀ =>
    AlgEquiv.ofAlgHom (mkPolyMap f₀ b₀)
      (mkPolyMap (fun a => -f₀ (a - b₀)) (-b₀))
      (MvPolynomial.algHom_ext fun o => by
        rcases o with _ | a <;>
          simp [mkPolyMap, sub_eq_add_neg, add_assoc, MvPolynomial.C_neg])
      (MvPolynomial.algHom_ext fun o => by
        rcases o with _ | a <;>
          simp [mkPolyMap, sub_eq_add_neg, add_assoc, MvPolynomial.C_neg])
  let ψ := mkPolyEquiv f b
  let g₁ : MvPolynomial ι F →ₐ[F] FractionRing (MvPolynomial ι F) :=
    (IsScalarTower.toAlgHom F (MvPolynomial ι F)
      (FractionRing (MvPolynomial ι F))).comp ψ.toAlgHom
  have hg₁ : Function.Injective g₁ :=
    (IsFractionRing.injective (MvPolynomial ι F)
      (FractionRing (MvPolynomial ι F))).comp ψ.injective
  let g₂ : MvPolynomial ι F →ₐ[F] FractionRing (MvPolynomial ι F) :=
    (IsScalarTower.toAlgHom F (MvPolynomial ι F)
      (FractionRing (MvPolynomial ι F))).comp ψ.symm.toAlgHom
  have hg₂ : Function.Injective g₂ :=
    (IsFractionRing.injective (MvPolynomial ι F)
      (FractionRing (MvPolynomial ι F))).comp ψ.symm.injective
  let φ₁ : FractionRing (MvPolynomial ι F) →ₐ[F] FractionRing (MvPolynomial ι F) :=
    IsFractionRing.liftAlgHom (K := FractionRing (MvPolynomial ι F)) (g := g₁) hg₁
  let φ₂ : FractionRing (MvPolynomial ι F) →ₐ[F] FractionRing (MvPolynomial ι F) :=
    IsFractionRing.liftAlgHom (K := FractionRing (MvPolynomial ι F)) (g := g₂) hg₂
  let fracEquiv : FractionRing (MvPolynomial ι F) ≃ₐ[F] FractionRing (MvPolynomial ι F) :=
    AlgEquiv.ofAlgHom φ₁ φ₂
      (AlgHom.toRingHom_injective (IsFractionRing.ringHom_ext (A := MvPolynomial ι F) fun p => by
        change φ₁ (φ₂ (algebraMap (MvPolynomial ι F) _ p)) = algebraMap (MvPolynomial ι F) _ p
        have h1 : φ₂ (algebraMap (MvPolynomial ι F) _ p) =
            algebraMap (MvPolynomial ι F) _ (ψ.symm p) :=
          IsFractionRing.lift_algebraMap hg₂ p
        have h2 : φ₁ (algebraMap (MvPolynomial ι F) _ (ψ.symm p)) =
            algebraMap (MvPolynomial ι F) _ (ψ (ψ.symm p)) :=
          IsFractionRing.lift_algebraMap hg₁ (ψ.symm p)
        rw [h1, h2, ψ.apply_symm_apply]))
      (AlgHom.toRingHom_injective (IsFractionRing.ringHom_ext (A := MvPolynomial ι F) fun p => by
        change φ₂ (φ₁ (algebraMap (MvPolynomial ι F) _ p)) = algebraMap (MvPolynomial ι F) _ p
        have h1 : φ₁ (algebraMap (MvPolynomial ι F) _ p) =
            algebraMap (MvPolynomial ι F) _ (ψ p) :=
          IsFractionRing.lift_algebraMap hg₁ p
        have h2 : φ₂ (algebraMap (MvPolynomial ι F) _ (ψ p)) =
            algebraMap (MvPolynomial ι F) _ (ψ.symm (ψ p)) :=
          IsFractionRing.lift_algebraMap hg₂ (ψ p)
        rw [h1, h2, ψ.symm_apply_apply]))
  let σ₀ : E ≃ₐ[F] E := e.symm.trans (fracEquiv.trans e)
  have hσ₀_y : (σ₀ ⟨y, IntermediateField.subset_adjoin F _ (Or.inl rfl)⟩ : Ω) =
      y + algebraMap F Ω (RatFunc.C b) := by
    have hy_pre : e (algebraMap (MvPolynomial ι F) _ (MvPolynomial.X none)) =
        ⟨y, IntermediateField.subset_adjoin F _ (Or.inl rfl)⟩ :=
      Subtype.ext (he_gen none)
    rw [← hy_pre]
    simp only [σ₀, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
    have hfrac : fracEquiv (algebraMap (MvPolynomial ι F) _ (MvPolynomial.X none)) =
        algebraMap (MvPolynomial ι F) _ (MvPolynomial.X none + MvPolynomial.C (RatFunc.C b)) := by
      change φ₁ (algebraMap (MvPolynomial ι F) _ (MvPolynomial.X none)) = _
      rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
      simp [g₁, ψ, mkPolyEquiv, mkPolyMap]
    rw [hfrac, map_add, map_add, E.coe_add, he_gen none]
    have hC : algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F))
        (MvPolynomial.C (RatFunc.C b)) = algebraMap F _ (RatFunc.C b) := by
      change algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F))
        (algebraMap F (MvPolynomial ι F) (RatFunc.C b)) = _
      rw [← IsScalarTower.algebraMap_apply]
    rw [hC, e.commutes]
    rfl
  have hσ₀_z : ∀ a : C, (σ₀ ⟨z a, IntermediateField.subset_adjoin F _ (Or.inr ⟨a, rfl⟩)⟩ : Ω) =
      z (a + b) + algebraMap F Ω (RatFunc.C (f a)) := fun a => by
    have hza_pre : e (algebraMap (MvPolynomial ι F) _ (MvPolynomial.X (some a))) =
        ⟨z a, IntermediateField.subset_adjoin F _ (Or.inr ⟨a, rfl⟩)⟩ :=
      Subtype.ext (he_gen (some a))
    rw [← hza_pre]
    simp only [σ₀, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
    have hfrac : fracEquiv (algebraMap (MvPolynomial ι F) _ (MvPolynomial.X (some a))) =
        algebraMap (MvPolynomial ι F) _
          (MvPolynomial.X (some (a + b)) + MvPolynomial.C (RatFunc.C (f a))) := by
      change φ₁ (algebraMap (MvPolynomial ι F) _ (MvPolynomial.X (some a))) = _
      rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
      simp [g₁, ψ, mkPolyEquiv, mkPolyMap]
    rw [hfrac, map_add, map_add, E.coe_add, he_gen (some (a + b))]
    have hC : algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F))
        (MvPolynomial.C (RatFunc.C (f a))) = algebraMap F _ (RatFunc.C (f a)) := by
      change algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F))
        (algebraMap F (MvPolynomial ι F) (RatFunc.C (f a))) = _
      rw [← IsScalarTower.algebraMap_apply]
    rw [hC, e.commutes]
    rfl
  let D_E := hE_diff.restrictDerivation
  have hD_E_ext : IsDiffExtension (ratFuncDeriv C) D_E :=
    isDiffExtension_restrictDerivation_left h_ext hE_diff
  have hdiff : ∀ w : E, D_E (σ₀ w) = σ₀ (D_E w) := by
    let D' : Derivation ℤ E E :=
      { toFun := fun w => σ₀.symm (D_E (σ₀ w))
        map_add' := fun u v => by simp
        map_smul' := fun n u => by simp
        map_one_eq_zero' := by simp
        leibniz' := fun u v => by simp [D_E.leibniz, smul_eq_mul] }
    have h_eq : D' = D_E := by
      have h_gen : ∀ o : ι, D' (e (algebraMap (MvPolynomial ι F)
            (FractionRing (MvPolynomial ι F)) (MvPolynomial.X o))) =
          D_E (e (algebraMap (MvPolynomial ι F)
            (FractionRing (MvPolynomial ι F)) (MvPolynomial.X o))) := fun o => by
        apply Subtype.ext
        change ((σ₀.symm (D_E (σ₀ (e (algebraMap (MvPolynomial ι F)
            (FractionRing (MvPolynomial ι F)) (MvPolynomial.X o))))) : E) : Ω) =
          D_Ω ((e (algebraMap (MvPolynomial ι F)
            (FractionRing (MvPolynomial ι F)) (MvPolynomial.X o)) : E) : Ω)
        rw [he_gen o]
        rcases o with _ | a
        · have hy_mem : e (algebraMap _ _ (MvPolynomial.X none)) =
              ⟨y, IntermediateField.subset_adjoin F _ (Or.inl rfl)⟩ :=
            Subtype.ext (he_gen none)
          rw [hy_mem]
          have hD_σy : D_E (σ₀ ⟨y, IntermediateField.subset_adjoin F _ (Or.inl rfl)⟩) =
              algebraMap F E (RatFunc.X : F)⁻¹ := by
            apply Subtype.ext
            change D_Ω ((σ₀ ⟨y, IntermediateField.subset_adjoin F _ (Or.inl rfl)⟩ : E) : Ω) =
              algebraMap F Ω (RatFunc.X : F)⁻¹
            rw [hσ₀_y, map_add, h_ext, ratFuncDeriv_C, map_zero, add_zero, hy, map_inv₀]
          rw [hD_σy, σ₀.symm.commutes]
          change algebraMap F Ω (RatFunc.X : F)⁻¹ = D_Ω y
          rw [map_inv₀, hy]
        · have hza_mem : e (algebraMap _ _ (MvPolynomial.X (some a))) =
              ⟨z a, IntermediateField.subset_adjoin F _ (Or.inr ⟨a, rfl⟩)⟩ :=
            Subtype.ext (he_gen (some a))
          rw [hza_mem]
          have hD_σza : D_E (σ₀ ⟨z a, IntermediateField.subset_adjoin F _ (Or.inr ⟨a, rfl⟩)⟩) =
              ((⟨y, IntermediateField.subset_adjoin F _ (Or.inl rfl)⟩ +
                algebraMap F E (RatFunc.C (a + b))) *
                algebraMap F E RatFunc.X)⁻¹ := by
            apply Subtype.ext
            change D_Ω ((σ₀ ⟨z a, IntermediateField.subset_adjoin F _ (Or.inr ⟨a, rfl⟩)⟩ : E) : Ω) =
              ((y + algebraMap F Ω (RatFunc.C (a + b))) * algebraMap F Ω RatFunc.X)⁻¹
            rw [hσ₀_z a, map_add, h_ext, ratFuncDeriv_C, map_zero, add_zero, hz (a + b)]
          rw [hD_σza, map_inv₀, map_mul, map_add, σ₀.symm.commutes, σ₀.symm.commutes]
          have hσ_symm_y : ((σ₀.symm (⟨y, IntermediateField.subset_adjoin F _ (Or.inl rfl)⟩ +
              algebraMap F E (RatFunc.C b)) : E) : Ω) = y := by
            have h1 : σ₀ ⟨y, IntermediateField.subset_adjoin F _ (Or.inl rfl)⟩ =
                ⟨y, IntermediateField.subset_adjoin F _ (Or.inl rfl)⟩ +
                  algebraMap F E (RatFunc.C b) := Subtype.ext hσ₀_y
            rw [← h1, σ₀.symm_apply_apply]
          have hσ_symm_y' : ((σ₀.symm ⟨y, IntermediateField.subset_adjoin F _ (Or.inl rfl)⟩ : E) :
              Ω) = y - algebraMap F Ω (RatFunc.C b) := by
            have h1 : σ₀.symm (⟨y, IntermediateField.subset_adjoin F _ (Or.inl rfl)⟩ +
                algebraMap F E (RatFunc.C b)) =
                σ₀.symm ⟨y, IntermediateField.subset_adjoin F _ (Or.inl rfl)⟩ +
                  algebraMap F E (RatFunc.C b) := by
              rw [map_add, σ₀.symm.commutes]
            have h2 := congrArg (fun u : E => (u : Ω)) h1
            rw [hσ_symm_y] at h2
            change y = ((σ₀.symm ⟨y, IntermediateField.subset_adjoin F _ (Or.inl rfl)⟩ : E) : Ω) +
              algebraMap F Ω (RatFunc.C b) at h2
            linear_combination -h2
          change ((((σ₀.symm ⟨y, IntermediateField.subset_adjoin F _ (Or.inl rfl)⟩ : E) : Ω) +
              algebraMap F Ω (RatFunc.C (a + b))) * algebraMap F Ω RatFunc.X)⁻¹ = D_Ω (z a)
          have hC_add : RatFunc.C (a + b) = RatFunc.C a + RatFunc.C b := map_add RatFunc.C a b
          rw [hσ_symm_y', hz a, hC_add, map_add]
          congr 1
          ring
      have h_subring : ∀ r : MvPolynomial ι F,
          D' (e (algebraMap _ _ r)) = D_E (e (algebraMap _ _ r)) := by
        intro r
        induction r using MvPolynomial.induction_on with
        | C k =>
          change D' (e (algebraMap F _ k)) = D_E (e (algebraMap F _ k))
          have hk : e (algebraMap F _ k) = algebraMap F E k := e.commutes k
          rw [hk]
          have hD'F : D' (algebraMap F E k) = algebraMap F E (ratFuncDeriv C k) := by
            change σ₀.symm (D_E (σ₀ (algebraMap F E k))) = _
            rw [σ₀.commutes, hD_E_ext, σ₀.symm.commutes]
          rw [hD'F, hD_E_ext]
        | add p q hp hq =>
          rw [map_add, map_add, D'.map_add, D_E.map_add, hp, hq]
        | mul_X p o hp =>
          rw [map_mul, map_mul, D'.leibniz, D_E.leibniz, smul_eq_mul, smul_eq_mul,
            smul_eq_mul, smul_eq_mul, hp, h_gen o]
      have h_frac : ∀ q : FractionRing (MvPolynomial ι F), D' (e q) = D_E (e q) := by
        intro q
        induction q using Localization.induction_on with
        | H ab =>
          rcases ab with ⟨a, b⟩
          have hb0 : algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F))
              (b : MvPolynomial ι F) ≠ 0 :=
            IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
          have heb0 : e (algebraMap _ _ (b : MvPolynomial ι F)) ≠ 0 :=
            (map_ne_zero_iff e e.injective).mpr hb0
          have hprod : e (Localization.mk a b) * e (algebraMap _ _ (b : MvPolynomial ι F)) =
              e (algebraMap _ _ a) := by
            rw [← map_mul]
            congr 1
            rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div, div_mul_cancel₀ _ hb0]
          have hD'_eq := congrArg D' hprod
          have hD_E_eq := congrArg D_E hprod
          rw [D'.leibniz, smul_eq_mul, smul_eq_mul, h_subring a, h_subring b] at hD'_eq
          rw [D_E.leibniz, smul_eq_mul, smul_eq_mul] at hD_E_eq
          have hdiff0 : e (algebraMap _ _ (b : MvPolynomial ι F)) *
              (D' (e (Localization.mk a b)) - D_E (e (Localization.mk a b))) = 0 := by
            linear_combination hD'_eq - hD_E_eq
          exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff0).resolve_left heb0)
      ext w
      simpa using h_frac (e.symm w)
    intro w
    have h1 := congrArg σ₀ (DFunLike.congr_fun h_eq w)
    change σ₀ (σ₀.symm (D_E (σ₀ w))) = σ₀ (D_E w) at h1
    rw [σ₀.apply_symm_apply] at h1
    exact h1
  exact ⟨⟨σ₀, fun w => (hdiff w).symm⟩, hσ₀_y, hσ₀_z⟩

/-- Canonical group isomorphism between `G(E/F)ᵐᵒᵖ` (matching Magid's right-action composition
`(σ τ)(x) = τ(σ(x))`) and `IteratedLogWreathGroup C = Map(C, C) ⋊ C`. -/
noncomputable def diffGalIteratedLogEquiv {C Ω : Type*} [Field C] [CharZero C] [Field Ω]
    [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    (h_nnc : Derivation.HasNoNewConstants (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    {z : C → Ω}
    (hz : ∀ a : C, D_Ω (z a) =
      ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
        algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    (hE_diff : (iteratedLogSubfield C y z).IsDifferentialIntermediateField D_Ω) :
    (Derivation.diffGal (RatFunc C) hE_diff.restrictDerivation)ᵐᵒᵖ ≃*
      IteratedLogWreathGroup C := by
  classical
  let E := iteratedLogSubfield C y z
  let h_indep : AlgebraicIndependent (RatFunc C) (fun o : Option C => o.elim y z) :=
    algebraicIndependent_log_iterated h_ext h_nnc hy hz
  let b_of : Derivation.diffGal (RatFunc C) hE_diff.restrictDerivation → C := fun σ =>
    (diffGal_log_iterated_action h_nnc hy hz hE_diff σ).1.choose
  have hb_spec : ∀ σ : Derivation.diffGal (RatFunc C) hE_diff.restrictDerivation,
      ((σ : E ≃ₐ[RatFunc C] E)
        ⟨y, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inl rfl)⟩ : Ω) =
      y + algebraMap (RatFunc C) Ω (RatFunc.C (b_of σ)) := fun σ =>
    (diffGal_log_iterated_action h_nnc hy hz hE_diff σ).1.choose_spec
  let c_of : Derivation.diffGal (RatFunc C) hE_diff.restrictDerivation → C → C := fun σ a =>
    ((diffGal_log_iterated_action h_nnc hy hz hE_diff σ).2 (b_of σ) (hb_spec σ) a).choose
  have hc_spec : ∀ (σ : Derivation.diffGal (RatFunc C) hE_diff.restrictDerivation) (a : C),
      ((σ : E ≃ₐ[RatFunc C] E)
        ⟨z a, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inr ⟨a, rfl⟩)⟩ : Ω) =
      z (a + b_of σ) + algebraMap (RatFunc C) Ω (RatFunc.C (c_of σ a)) := fun σ a =>
    ((diffGal_log_iterated_action h_nnc hy hz hE_diff σ).2 (b_of σ) (hb_spec σ) a).choose_spec
  let toFun : (Derivation.diffGal (RatFunc C) hE_diff.restrictDerivation)ᵐᵒᵖ →
      IteratedLogWreathGroup C := fun σop =>
    mkWreath (c_of σop.unop) (b_of σop.unop)
  have h_inj : Function.Injective toFun := by
    intro σ₁op σ₂op h12
    have hc_eq : c_of σ₁op.unop = c_of σ₂op.unop := congrArg wreathMap h12
    have hb_eq : b_of σ₁op.unop = b_of σ₂op.unop := congrArg wreathShift h12
    apply MulOpposite.unop_injective
    apply Subtype.ext
    apply AlgEquiv.coe_toAlgHom_injective
    let Sgen : Set Ω := {y} ∪ Set.range z
    have hE_eq : E = IntermediateField.adjoin (RatFunc C) Sgen := rfl
    apply IntermediateField.algHom_ext_of_eq_adjoin (RatFunc C) hE_eq
    intro u hu
    rcases hu with rfl | ⟨a, rfl⟩
    · exact Subtype.ext ((hb_spec σ₁op.unop).trans
        (by rw [hb_eq]; exact (hb_spec σ₂op.unop).symm))
    · exact Subtype.ext ((hc_spec σ₁op.unop a).trans
        (by rw [hb_eq, hc_eq]; exact (hc_spec σ₂op.unop a).symm))
  have h_surj : Function.Surjective toFun := by
    intro g
    obtain ⟨σ, hσy, hσz⟩ := exists_diffGal_of_wreath h_ext hy hz hE_diff h_indep
      (wreathMap g) (wreathShift g)
    refine ⟨MulOpposite.op σ, ?_⟩
    apply wreath_ext
    · ext a
      have h1 : algebraMap (RatFunc C) Ω (RatFunc.C (c_of σ a)) =
          algebraMap (RatFunc C) Ω (RatFunc.C (wreathMap g a)) := by
        have h_c := hc_spec σ a
        have hb_same : b_of σ = wreathShift g := by
          have h_b := hb_spec σ
          rw [hσy] at h_b
          have hC : algebraMap (RatFunc C) Ω (RatFunc.C (b_of σ)) =
              algebraMap (RatFunc C) Ω (RatFunc.C (wreathShift g)) := by
            linear_combination -h_b
          exact RatFunc.C_injective ((algebraMap (RatFunc C) Ω).injective hC)
        rw [hσz a, ← hb_same] at h_c
        linear_combination -h_c
      exact RatFunc.C_injective ((algebraMap (RatFunc C) Ω).injective h1)
    · have h1 : algebraMap (RatFunc C) Ω (RatFunc.C (b_of σ)) =
          algebraMap (RatFunc C) Ω (RatFunc.C (wreathShift g)) := by
        have h_b := hb_spec σ
        rw [hσy] at h_b
        linear_combination -h_b
      exact RatFunc.C_injective ((algebraMap (RatFunc C) Ω).injective h1)
  have h_mul : ∀ σop τop : (Derivation.diffGal (RatFunc C) hE_diff.restrictDerivation)ᵐᵒᵖ,
      toFun (σop * τop) = toFun σop * toFun τop := by
    intro σop τop
    rcases σop with ⟨σ⟩; rcases τop with ⟨τ⟩
    change mkWreath (c_of (τ * σ)) (b_of (τ * σ)) =
      mkWreath (c_of σ) (b_of σ) * mkWreath (c_of τ) (b_of τ)
    rw [mkWreath_mul]
    have h_b_mul : b_of (τ * σ) = b_of σ + b_of τ := by
      have h1 : ((τ : E ≃ₐ[RatFunc C] E) ((σ : E ≃ₐ[RatFunc C] E)
          ⟨y, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inl rfl)⟩) : Ω) =
          y + algebraMap (RatFunc C) Ω (RatFunc.C (b_of (τ * σ))) := hb_spec (τ * σ)
      have hσ_sub : (σ : E ≃ₐ[RatFunc C] E)
          ⟨y, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inl rfl)⟩ =
          ⟨y, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inl rfl)⟩ +
            algebraMap (RatFunc C) E (RatFunc.C (b_of σ)) := Subtype.ext (hb_spec σ)
      rw [hσ_sub, map_add, (τ : E ≃ₐ[RatFunc C] E).commutes, E.coe_add, hb_spec τ] at h1
      change y + algebraMap (RatFunc C) Ω (RatFunc.C (b_of τ)) +
          ((algebraMap (RatFunc C) E (RatFunc.C (b_of σ)) : E) : Ω) =
        y + algebraMap (RatFunc C) Ω (RatFunc.C (b_of (τ * σ))) at h1
      change y + algebraMap (RatFunc C) Ω (RatFunc.C (b_of τ)) +
          algebraMap (RatFunc C) Ω (RatFunc.C (b_of σ)) =
        y + algebraMap (RatFunc C) Ω (RatFunc.C (b_of (τ * σ))) at h1
      have hC : algebraMap (RatFunc C) Ω (RatFunc.C (b_of (τ * σ))) =
          algebraMap (RatFunc C) Ω (RatFunc.C (b_of σ + b_of τ)) := by
        rw [map_add, map_add]
        linear_combination -h1
      exact RatFunc.C_injective ((algebraMap (RatFunc C) Ω).injective hC)
    refine wreath_ext ?_ h_b_mul
    ext a
    have h1 : ((τ : E ≃ₐ[RatFunc C] E) ((σ : E ≃ₐ[RatFunc C] E)
        ⟨z a, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inr ⟨a, rfl⟩)⟩) : Ω) =
        z (a + b_of (τ * σ)) + algebraMap (RatFunc C) Ω (RatFunc.C (c_of (τ * σ) a)) :=
      hc_spec (τ * σ) a
    have hσ_sub : (σ : E ≃ₐ[RatFunc C] E)
        ⟨z a, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inr ⟨a, rfl⟩)⟩ =
        ⟨z (a + b_of σ), IntermediateField.subset_adjoin (RatFunc C) _
            (Or.inr ⟨a + b_of σ, rfl⟩)⟩ +
          algebraMap (RatFunc C) E (RatFunc.C (c_of σ a)) := Subtype.ext (hc_spec σ a)
    rw [hσ_sub, map_add, (τ : E ≃ₐ[RatFunc C] E).commutes, E.coe_add, hc_spec τ (a + b_of σ),
      h_b_mul, ← add_assoc] at h1
    change z (a + b_of σ + b_of τ) + algebraMap (RatFunc C) Ω (RatFunc.C (c_of τ (a + b_of σ))) +
        ((algebraMap (RatFunc C) E (RatFunc.C (c_of σ a)) : E) : Ω) =
      z (a + b_of σ + b_of τ) + algebraMap (RatFunc C) Ω (RatFunc.C (c_of (τ * σ) a)) at h1
    change z (a + b_of σ + b_of τ) + algebraMap (RatFunc C) Ω (RatFunc.C (c_of τ (a + b_of σ))) +
        algebraMap (RatFunc C) Ω (RatFunc.C (c_of σ a)) =
      z (a + b_of σ + b_of τ) + algebraMap (RatFunc C) Ω (RatFunc.C (c_of (τ * σ) a)) at h1
    have hC : algebraMap (RatFunc C) Ω (RatFunc.C (c_of (τ * σ) a)) =
        algebraMap (RatFunc C) Ω (RatFunc.C (c_of σ a + c_of τ (a + b_of σ))) := by
      rw [map_add, map_add]
      linear_combination -h1
    exact RatFunc.C_injective ((algebraMap (RatFunc C) Ω).injective hC)
  exact MulEquiv.ofBijective
    ({ toFun := toFun
       map_one' := mul_left_cancel (a := toFun 1) (by rw [← h_mul 1 1, mul_one, mul_one])
       map_mul' := h_mul } :
      (Derivation.diffGal (RatFunc C) hE_diff.restrictDerivation)ᵐᵒᵖ →* IteratedLogWreathGroup C)
    ⟨h_inj, h_surj⟩

/-- Characterization of `diffGalIteratedLogEquiv (MulOpposite.op σ)` when `σ` shifts `y` by `b`
and shifts `z a` to `z (a + b) + f a`. -/
lemma diffGalIteratedLogEquiv_op_eq_mkWreath {C Ω : Type*} [Field C] [CharZero C] [Field Ω]
    [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    (h_nnc : Derivation.HasNoNewConstants (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    {z : C → Ω}
    (hz : ∀ a : C, D_Ω (z a) =
      ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
        algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    (hE_diff : (iteratedLogSubfield C y z).IsDifferentialIntermediateField D_Ω)
    (σ : Derivation.diffGal (RatFunc C) hE_diff.restrictDerivation)
    (f : C → C) (b : C)
    (hσy : ((σ : iteratedLogSubfield C y z ≃ₐ[RatFunc C] iteratedLogSubfield C y z)
      ⟨y, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inl rfl)⟩ : Ω) =
      y + algebraMap (RatFunc C) Ω (RatFunc.C b))
    (hσz : ∀ a : C,
      ((σ : iteratedLogSubfield C y z ≃ₐ[RatFunc C] iteratedLogSubfield C y z)
        ⟨z a, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inr ⟨a, rfl⟩)⟩ : Ω) =
      z (a + b) + algebraMap (RatFunc C) Ω (RatFunc.C (f a))) :
    diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff (MulOpposite.op σ) = mkWreath f b := by
  classical
  let E := iteratedLogSubfield C y z
  let b_of := (diffGal_log_iterated_action h_nnc hy hz hE_diff σ).1.choose
  have hb_spec : ((σ : E ≃ₐ[RatFunc C] E)
      ⟨y, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inl rfl)⟩ : Ω) =
      y + algebraMap (RatFunc C) Ω (RatFunc.C b_of) :=
    (diffGal_log_iterated_action h_nnc hy hz hE_diff σ).1.choose_spec
  have hb_eq : b_of = b := by
    rw [hσy] at hb_spec
    have hC : algebraMap (RatFunc C) Ω (RatFunc.C b_of) =
        algebraMap (RatFunc C) Ω (RatFunc.C b) := by linear_combination -hb_spec
    exact RatFunc.C_injective ((algebraMap (RatFunc C) Ω).injective hC)
  apply wreath_ext
  · ext a
    change (((diffGal_log_iterated_action h_nnc hy hz hE_diff σ).2 b_of hb_spec a).choose) = f a
    have h1 := ((diffGal_log_iterated_action h_nnc hy hz hE_diff σ).2 b_of hb_spec a).choose_spec
    have hza := hσz a
    rw [← hb_eq] at hza
    have h2 : z (a + b_of) + algebraMap (RatFunc C) Ω (RatFunc.C (f a)) =
        z (a + b_of) + algebraMap (RatFunc C) Ω (RatFunc.C
          ((diffGal_log_iterated_action h_nnc hy hz hE_diff σ).2 b_of hb_spec a).choose) :=
      hza.symm.trans h1
    have hC : algebraMap (RatFunc C) Ω (RatFunc.C
          ((diffGal_log_iterated_action h_nnc hy hz hE_diff σ).2 b_of hb_spec a).choose) =
        algebraMap (RatFunc C) Ω (RatFunc.C (f a)) := by linear_combination -h2
    exact RatFunc.C_injective ((algebraMap (RatFunc C) Ω).injective hC)
  · exact hb_eq

/-- **Non-LPV theorem for `E = F(y, {z_a | a ∈ C})`**: the extension `E` over `F = RatFunc C`
contains no Picard--Vessiot subfield containing `z₀` (so `E` is NOT a locally Picard--Vessiot /
infinite Picard--Vessiot extension of `F`). -/
theorem not_exists_isPicardVessiotSubfield_mem_iteratedLog {C Ω : Type*} [Field C] [CharZero C]
    [Field Ω] [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    (h_nnc : Derivation.HasNoNewConstants (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    {z : C → Ω}
    (hz : ∀ a : C, D_Ω (z a) =
      ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
        algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    (hE_diff : (iteratedLogSubfield C y z).IsDifferentialIntermediateField D_Ω) :
    ¬∃ M : IntermediateField (RatFunc C) Ω, M ≤ iteratedLogSubfield C y z ∧
      IsPicardVessiotSubfield (ratFuncDeriv C) D_Ω M ∧ z 0 ∈ M := by
  classical
  rintro ⟨M, hME, hM_pv, hz0_M⟩
  let E := iteratedLogSubfield C y z
  let h_indep : AlgebraicIndependent (RatFunc C) (fun o : Option C => o.elim y z) :=
    algebraicIndependent_log_iterated h_ext h_nnc hy hz
  obtain ⟨_, bot_le, _, hM_diff, hM_pv_ext⟩ := hM_pv
  let _ : Algebra (⊥ : IntermediateField (RatFunc C) Ω) M :=
    (IntermediateField.inclusion bot_le).toRingHom.toAlgebra
  have _ : IsScalarTower (RatFunc C) (⊥ : IntermediateField (RatFunc C) Ω) M :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hz_in_M : ∀ a : C, z a ∈ M := fun a => by
    obtain ⟨σ, _, hσz⟩ := exists_diffGal_of_wreath h_ext hy hz hE_diff h_indep 0 a
    let ιM : M →ₐ[(⊥ : IntermediateField (RatFunc C) Ω)] Ω :=
      { M.val with commutes' := fun _ => rfl }
    let τM : M →ₐ[(⊥ : IntermediateField (RatFunc C) Ω)] Ω :=
      { toFun := fun u => ((σ : E ≃ₐ[RatFunc C] E) ⟨u.1, hME u.2⟩ : Ω)
        map_one' := congrArg Subtype.val (map_one (σ : E ≃ₐ[RatFunc C] E))
        map_mul' := fun u v => congrArg Subtype.val (map_mul (σ : E ≃ₐ[RatFunc C] E)
          ⟨u.1, hME u.2⟩ ⟨v.1, hME v.2⟩)
        map_zero' := congrArg Subtype.val (map_zero (σ : E ≃ₐ[RatFunc C] E))
        map_add' := fun u v => congrArg Subtype.val (map_add (σ : E ≃ₐ[RatFunc C] E)
          ⟨u.1, hME u.2⟩ ⟨v.1, hME v.2⟩)
        commutes' := fun k => by
          obtain ⟨f, hf⟩ := IntermediateField.mem_bot.mp k.2
          have hk_val : ((algebraMap (⊥ : IntermediateField (RatFunc C) Ω) M k : M) : Ω) =
              algebraMap (RatFunc C) Ω f := hf.symm
          have hk : (⟨(algebraMap (⊥ : IntermediateField (RatFunc C) Ω) M k : M).1,
              hME (algebraMap (⊥ : IntermediateField (RatFunc C) Ω) M k).2⟩ : E) =
              algebraMap (RatFunc C) E f := Subtype.ext hk_val
          change ((σ : E ≃ₐ[RatFunc C] E) ⟨_, _⟩ : Ω) = (k : Ω)
          rw [hk, (σ : E ≃ₐ[RatFunc C] E).commutes]
          exact hf }
    have hι_diff : Derivation.IsDifferentialAlgHom hM_diff.restrictDerivation D_Ω ιM :=
      fun _ => rfl
    have hτ_diff : Derivation.IsDifferentialAlgHom hM_diff.restrictDerivation D_Ω τM := fun u =>
      congrArg Subtype.val (σ.2 ⟨u.1, hME u.2⟩)
    have h_bot_nnc : Derivation.HasNoNewConstants
        (IntermediateField.isDifferentialIntermediateField_bot h_ext).restrictDerivation D_Ω :=
      (hasNoNewConstants_of_tower
        (isDiffExtension_restrictDerivation_left h_ext
          (IntermediateField.isDifferentialIntermediateField_bot h_ext))
        (isDiffExtension_restrictDerivation_right
          (IntermediateField.isDifferentialIntermediateField_bot h_ext)) h_nnc).2
    have h_range_eq := diffEmbedding_fieldRange_eq_of_isPicardVessiotExt hM_pv_ext h_bot_nnc
      hι_diff hτ_diff
    have hz0_τ : τM ⟨z 0, hz0_M⟩ ∈ τM.fieldRange := ⟨⟨z 0, hz0_M⟩, rfl⟩
    rw [← h_range_eq] at hz0_τ
    obtain ⟨w, hw⟩ := hz0_τ
    have hza : z a = w.1 := by
      have h1 := hσz 0
      change ((σ : E ≃ₐ[RatFunc C] E) ⟨z 0, _⟩ : Ω) =
        z (0 + a) + algebraMap (RatFunc C) Ω (RatFunc.C ((0 : C → C) 0)) at h1
      rw [zero_add, Pi.zero_apply, map_zero, map_zero, add_zero] at h1
      exact h1.symm.trans hw.symm
    exact hza ▸ w.2
  have hz_indep : AlgebraicIndependent (RatFunc C) (fun a : C => (⟨z a, hz_in_M a⟩ : M)) := by
    refine AlgebraicIndependent.of_comp M.val ?_
    exact h_indep.comp some fun _ _ h => Option.some_injective C h
  have hM_fg : (⊤ : IntermediateField (RatFunc C) M).FG := by
    obtain ⟨S, hS⟩ := IsPicardVessiotExt.fg hM_pv_ext
    refine ⟨S, eq_top_iff.mpr fun x _ => ?_⟩
    have hx : x ∈ IntermediateField.adjoin (⊥ : IntermediateField (RatFunc C) Ω) (S : Set M) :=
      hS ▸ IntermediateField.mem_top
    let subM : IntermediateField (⊥ : IntermediateField (RatFunc C) Ω) M :=
      { (IntermediateField.adjoin (RatFunc C) (S : Set M)).toSubfield with
        algebraMap_mem' := fun k => by
          obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp k.2
          have h1 : algebraMap (⊥ : IntermediateField (RatFunc C) Ω) M k =
              algebraMap (RatFunc C) M r := Subtype.ext hr.symm
          rw [h1]
          exact (IntermediateField.adjoin (RatFunc C) (S : Set M)).algebraMap_mem r }
    have hle : IntermediateField.adjoin (⊥ : IntermediateField (RatFunc C) Ω) (S : Set M) ≤ subM :=
      IntermediateField.adjoin_le_iff.mpr fun s hs =>
        IntermediateField.subset_adjoin (RatFunc C) _ hs
    exact hle hx
  have : Algebra.EssFiniteType (RatFunc C) M :=
    IntermediateField.fg_top_iff.mp hM_fg
  have : Finite C := finite_of_algebraicIndependent hz_indep
  exact not_finite C

/-- The shift subgroup `{(0, b) | b ∈ C}` of `IteratedLogWreathGroup C`, corresponding to
Zariski-closed `{X_c = 0 | c ∈ C}` inside `G(E/F)ᵐᵒᵖ`. -/
def shiftSubgroup (C : Type*) [AddCommGroup C] :
    Subgroup (IteratedLogWreathGroup C) where
  carrier := {g | wreathMap g = 0}
  mul_mem' {g₁ g₂} h1 h2 := by
    rcases g₁ with ⟨f₁, b₁⟩
    rcases g₂ with ⟨f₂, b₂⟩
    have h1' : Multiplicative.toAdd f₁ = 0 := h1
    have h2' : Multiplicative.toAdd f₂ = 0 := h2
    change wreathMap (mkWreath (Multiplicative.toAdd f₁) (Multiplicative.toAdd b₁) *
      mkWreath (Multiplicative.toAdd f₂) (Multiplicative.toAdd b₂)) = 0
    rw [mkWreath_mul, wreathMap_mkWreath, h1', h2']
    ext x; simp
  one_mem' := rfl
  inv_mem' {g} hg := by
    rcases g with ⟨f, b⟩
    have hg' : Multiplicative.toAdd f = 0 := hg
    change wreathMap (mkWreath (Multiplicative.toAdd f) (Multiplicative.toAdd b))⁻¹ = 0
    rw [mkWreath_inv, wreathMap_mkWreath, hg']
    ext x; simp

@[simp, grind =]
theorem mem_shiftSubgroup_iff {C : Type*} [AddCommGroup C] {g : IteratedLogWreathGroup C} :
    g ∈ shiftSubgroup C ↔ wreathMap g = 0 := Iff.rfl

/-- When `C` is nontrivial, `shiftSubgroup C` is a proper subgroup of `IteratedLogWreathGroup C`. -/
theorem shiftSubgroup_ne_top {C : Type*} [AddCommGroup C] [Nontrivial C] :
    shiftSubgroup C ≠ ⊤ := by
  intro h
  obtain ⟨c, hc⟩ := exists_ne (0 : C)
  have hmem : mkWreath (fun _ => c) 0 ∈ shiftSubgroup C := h.symm ▸ Subgroup.mem_top _
  exact hc (congrFun (mem_shiftSubgroup_iff.mp hmem) 0)

/-- Pullback of `shiftSubgroup C` to `Derivation.diffGal (RatFunc C) hE_diff.restrictDerivation`
along `MulOpposite.op` and `diffGalIteratedLogEquiv`. -/
def shiftDiffGalSubgroup {C Ω : Type*} [Field C] [CharZero C] [Field Ω] [Algebra (RatFunc C) Ω]
    {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    (h_nnc : Derivation.HasNoNewConstants (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    {z : C → Ω}
    (hz : ∀ a : C, D_Ω (z a) =
      ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
        algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    (hE_diff : (iteratedLogSubfield C y z).IsDifferentialIntermediateField D_Ω) :
    Subgroup (Derivation.diffGal (RatFunc C) hE_diff.restrictDerivation) where
  carrier := {σ | diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff (MulOpposite.op σ) ∈
    shiftSubgroup C}
  one_mem' := by
    change (diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff) 1 ∈ shiftSubgroup C
    rw [map_one]
    exact (shiftSubgroup C).one_mem
  mul_mem' {σ₁ σ₂} h1 h2 := by
    change (diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff)
        (MulOpposite.op σ₂ * MulOpposite.op σ₁) ∈ shiftSubgroup C
    rw [map_mul]
    exact (shiftSubgroup C).mul_mem h2 h1
  inv_mem' {σ} h := by
    change (diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff) (MulOpposite.op σ)⁻¹ ∈
      shiftSubgroup C
    rw [map_inv]
    exact (shiftSubgroup C).inv_mem h

/-- **Shift-subgroup fixed-field collapse**: the fixed field of `shiftDiffGalSubgroup`
(the pullback of `shiftSubgroup C = {(0, b) | b ∈ C}`) inside `E = F(y, {z_a | a ∈ C})`
collapses to `⊥ = RatFunc C`, even though `shiftSubgroup C` is a proper Zariski-closed subgroup. -/
theorem diffFixedField_shiftSubgroup_eq_bot {C Ω : Type*} [Field C] [CharZero C]
    [Field Ω] [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    (h_nnc : Derivation.HasNoNewConstants (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    {z : C → Ω}
    (hz : ∀ a : C, D_Ω (z a) =
      ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
        algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    (hE_diff : (iteratedLogSubfield C y z).IsDifferentialIntermediateField D_Ω) :
    diffFixedField (shiftDiffGalSubgroup h_ext h_nnc hy hz hE_diff) = ⊥ := by
  classical
  let E := iteratedLogSubfield C y z
  let F := RatFunc C
  let h_indep : AlgebraicIndependent F (fun o : Option C => o.elim y z) :=
    algebraicIndependent_log_iterated h_ext h_nnc hy hz
  let e : FractionRing (MvPolynomial (Option C) F) ≃ₐ[F] E := iteratedLogFractionEquiv h_indep
  have he_gen := iteratedLogFractionEquiv_gen h_indep
  rw [eq_bot_iff]
  intro w hw
  rw [mem_diffFixedField_iff] at hw
  obtain ⟨p, q, hq, hq_eq⟩ := IsFractionRing.div_surjective
    (A := MvPolynomial (Option C) F) (e.symm w)
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have he_pq : w = e (algebraMap _ _ p) / e (algebraMap _ _ q) := by
    have h1 := congrArg e hq_eq
    rw [e.apply_symm_apply, map_div₀] at h1
    exact h1.symm
  have hpoly_tr : ∀ b : C,
      (MvPolynomial.aeval (fun o : Option C => o.elim
        (MvPolynomial.X none + MvPolynomial.C (RatFunc.C b))
        (fun a => MvPolynomial.X (some (a + b)))) :
          MvPolynomial (Option C) F →ₐ[F] MvPolynomial (Option C) F) p * q =
      p * (MvPolynomial.aeval (fun o : Option C => o.elim
        (MvPolynomial.X none + MvPolynomial.C (RatFunc.C b))
        (fun a => MvPolynomial.X (some (a + b)))) :
          MvPolynomial (Option C) F →ₐ[F] MvPolynomial (Option C) F) q := by
    intro b
    obtain ⟨σ, hσy, hσz⟩ := exists_diffGal_of_wreath h_ext hy hz hE_diff h_indep 0 b
    have hσ_mem : σ ∈ shiftDiffGalSubgroup h_ext h_nnc hy hz hE_diff := by
      change diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff (MulOpposite.op σ) ∈
        shiftSubgroup C
      rw [diffGalIteratedLogEquiv_op_eq_mkWreath h_ext h_nnc hy hz hE_diff σ 0 b hσy hσz,
        mem_shiftSubgroup_iff, wreathMap_mkWreath]
    have hfix : (σ : E ≃ₐ[RatFunc C] E) w = w := hw σ hσ_mem
    let tr : MvPolynomial (Option C) F →ₐ[F] MvPolynomial (Option C) F :=
      MvPolynomial.aeval fun o => o.elim
        (MvPolynomial.X none + MvPolynomial.C (RatFunc.C b))
        (fun a => MvPolynomial.X (some (a + b)))
    have hσ_poly : ∀ r : MvPolynomial (Option C) F,
        (σ : E ≃ₐ[RatFunc C] E) (e (algebraMap _ _ r)) = e (algebraMap _ _ (tr r)) := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C k =>
        rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes, ← IsScalarTower.algebraMap_apply,
          e.commutes, (σ : E ≃ₐ[RatFunc C] E).commutes]
      | add r₁ r₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | mul_X r₁ o h₁ =>
        simp only [map_mul, h₁]; congr 1; apply Subtype.ext
        rcases o with _ | a
        · have he_none : e (algebraMap _ _ (MvPolynomial.X none)) =
              ⟨y, IntermediateField.subset_adjoin F _ (Or.inl rfl)⟩ := Subtype.ext (he_gen none)
          rw [he_none, hσy]
          simp only [tr, MvPolynomial.aeval_X, Option.elim_none, map_add, E.coe_add]
          have hC : algebraMap (MvPolynomial (Option C) F)
              (FractionRing (MvPolynomial (Option C) F)) (MvPolynomial.C (RatFunc.C b)) =
              algebraMap F _ (RatFunc.C b) := by
            change algebraMap (MvPolynomial (Option C) F) _
              (algebraMap F (MvPolynomial (Option C) F) (RatFunc.C b)) = _
            rw [← IsScalarTower.algebraMap_apply]
          rw [hC, e.commutes, he_gen none]; rfl
        · have he_some : e (algebraMap _ _ (MvPolynomial.X (some a))) =
              ⟨z a, IntermediateField.subset_adjoin F _ (Or.inr ⟨a, rfl⟩)⟩ :=
            Subtype.ext (he_gen (some a))
          rw [he_some, hσz a, Pi.zero_apply, map_zero, map_zero, add_zero]
          simp only [tr, MvPolynomial.aeval_X, Option.elim_some]
          exact (he_gen (some (a + b))).symm
    have he_tr : e (algebraMap _ _ (tr p)) / e (algebraMap _ _ (tr q)) =
        e (algebraMap _ _ p) / e (algebraMap _ _ q) := by
      rw [← hσ_poly p, ← hσ_poly q, ← map_div₀, ← he_pq, hfix, he_pq]
    have htr_q0 : tr q ≠ 0 := by
      intro h0
      let trInv : MvPolynomial (Option C) F →ₐ[F] MvPolynomial (Option C) F :=
        MvPolynomial.aeval fun o => o.elim
          (MvPolynomial.X none - MvPolynomial.C (RatFunc.C b))
          (fun a => MvPolynomial.X (some (a - b)))
      have h_id : ∀ u : MvPolynomial (Option C) F, trInv (tr u) = u := fun u => by
        induction u using MvPolynomial.induction_on with
        | C k => simp [tr, trInv]
        | add q₁ q₂ h₁ h₂ => simp only [map_add]; rw [h₁, h₂]
        | mul_X q₁ o h₁ =>
          simp only [map_mul]; rw [h₁]; congr 1
          rcases o with _ | a <;> simp [tr, trInv, sub_add_cancel, add_sub_cancel_right]
      have h_idq := h_id q
      rw [h0, map_zero] at h_idq
      exact hq0 h_idq.symm
    have he_q0 : e (algebraMap _ _ q) ≠ 0 :=
      (map_ne_zero_iff e e.injective).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hq0)
    have he_trq0 : e (algebraMap _ _ (tr q)) ≠ 0 :=
      (map_ne_zero_iff e e.injective).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr htr_q0)
    have hmul_e := (div_eq_div_iff he_trq0 he_q0).mp he_tr
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul] at hmul_e
    exact IsFractionRing.injective (MvPolynomial (Option C) F)
      (FractionRing (MvPolynomial (Option C) F)) (e.injective hmul_e)
  let vars : Finset (Option C) := p.vars ∪ q.vars
  let S : Finset C := vars.biUnion fun o => o.elim ∅ singleton
  let bad : Finset C := S.biUnion fun c₁ => S.image fun c₂ => c₁ - c₂
  obtain ⟨b₀, hb₀_bad⟩ := Infinite.exists_notMem_finset bad
  have hdisj : ∀ a ∈ S, a + b₀ ∉ S := fun a ha hmem =>
    hb₀_bad (Finset.mem_biUnion.mpr ⟨a + b₀, hmem, Finset.mem_image.mpr ⟨a, ha, by ring⟩⟩)
  let tr₀ : MvPolynomial (Option C) F →ₐ[F] MvPolynomial (Option C) F :=
    MvPolynomial.aeval fun o => o.elim
      (MvPolynomial.X none + MvPolynomial.C (RatFunc.C b₀))
      (fun a => MvPolynomial.X (some (a + b₀)))
  have htr₀_q0 : tr₀ q ≠ 0 := by
    intro h0
    let trInv : MvPolynomial (Option C) F →ₐ[F] MvPolynomial (Option C) F :=
      MvPolynomial.aeval fun o => o.elim
        (MvPolynomial.X none - MvPolynomial.C (RatFunc.C b₀))
        (fun a => MvPolynomial.X (some (a - b₀)))
    have h_id : ∀ u : MvPolynomial (Option C) F, trInv (tr₀ u) = u := fun u => by
      induction u using MvPolynomial.induction_on with
      | C k => simp [tr₀, trInv]
      | add q₁ q₂ h₁ h₂ => simp only [map_add]; rw [h₁, h₂]
      | mul_X q₁ o h₁ =>
        simp only [map_mul]; rw [h₁]; congr 1
        rcases o with _ | a <;> simp [tr₀, trInv, sub_add_cancel, add_sub_cancel_right]
    have h_idq := h_id q
    rw [h0, map_zero] at h_idq
    exact hq0 h_idq.symm
  have h_ex_v : ∃ v : Option C → F, MvPolynomial.eval v (tr₀ q) ≠ 0 := by
    by_contra h_all
    push Not at h_all
    exact htr₀_q0 (MvPolynomial.funext fun v => by rw [h_all v, map_zero])
  obtain ⟨v₀, hv₀⟩ := h_ex_v
  let ψ : MvPolynomial (Option C) F →ₐ[F] MvPolynomial (Option C) F :=
    MvPolynomial.aeval fun o : Option C => match o with
      | none => MvPolynomial.X none
      | some d => if d ∈ S then MvPolynomial.X (some d) else MvPolynomial.C (v₀ (some d))
  have hψ_fix : ∀ r : MvPolynomial (Option C) F, r.vars ⊆ vars → ψ r = r := by
    intro r hr
    refine MvPolynomial.hom_congr_vars
      (f₁ := ψ.toRingHom) (f₂ := RingHom.id (MvPolynomial (Option C) F)) ?_ ?_ rfl
    · ext k; simp [ψ]
    · intro o ho _
      have ho_vars : o ∈ vars := hr ho
      rcases o with _ | c
      · simp [ψ]
      · have hcS : c ∈ S := Finset.mem_biUnion.mpr ⟨some c, ho_vars, Finset.mem_singleton_self c⟩
        simp [ψ, hcS]
  have hψ_p : ψ p = p := hψ_fix p Finset.subset_union_left
  have hψ_q : ψ q = q := hψ_fix q Finset.subset_union_right
  let toPoly : MvPolynomial (Option C) F →ₐ[F] Polynomial F :=
    MvPolynomial.aeval fun o : Option C => o.elim Polynomial.X (fun d => Polynomial.C (v₀ (some d)))
  have htoPoly_tr₀_q : toPoly (tr₀ q) ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (v₀ none)) h0
    rw [Polynomial.eval_zero] at hev
    have h_eval_eq : Polynomial.eval (v₀ none) (toPoly (tr₀ q)) = MvPolynomial.eval v₀ (tr₀ q) := by
      dsimp only [toPoly]
      induction (tr₀ q) using MvPolynomial.induction_on with
      | C k => simp
      | add r₁ r₂ h₁ h₂ => simp [h₁, h₂]
      | mul_X r₁ o h₁ =>
        simp only [map_mul, Polynomial.eval_mul] at h₁ ⊢
        rw [h₁]; rcases o with _ | d <;> simp
    rw [h_eval_eq] at hev
    exact hv₀ hev
  let P₁ : Polynomial F := toPoly (tr₀ p)
  let Q₁ : Polynomial F := toPoly (tr₀ q)
  let polyLift : Polynomial F →ₐ[F] MvPolynomial (Option C) F :=
    Polynomial.aeval (MvPolynomial.X (none : Option C))
  have hψ_tr₀ : ∀ r : MvPolynomial (Option C) F, r.vars ⊆ vars →
      ψ (tr₀ r) = polyLift (toPoly (tr₀ r)) := by
    intro r hr
    refine MvPolynomial.hom_congr_vars
      (f₁ := (ψ.comp tr₀).toRingHom) (f₂ := ((polyLift.comp toPoly).comp tr₀).toRingHom)
      ?_ ?_ rfl
    · ext k; simp [polyLift, toPoly, tr₀, ψ]
    · intro o ho _
      have ho_vars : o ∈ vars := hr ho
      rcases o with _ | c
      · simp [tr₀, ψ, toPoly, polyLift, Polynomial.C_eq_algebraMap]
      · have hcS : c ∈ S := Finset.mem_biUnion.mpr ⟨some c, ho_vars, Finset.mem_singleton_self c⟩
        have hcb : c + b₀ ∉ S := hdisj c hcS
        simp [tr₀, ψ, toPoly, polyLift, hcb, Polynomial.C_eq_algebraMap]
  have hcross_PQ : polyLift P₁ * q = p * polyLift Q₁ := by
    have h1 := congrArg ψ (hpoly_tr b₀)
    rw [map_mul, map_mul, hψ_p, hψ_q,
      hψ_tr₀ p Finset.subset_union_left, hψ_tr₀ q Finset.subset_union_right] at h1
    exact h1
  have hback_id : ∀ R : Polynomial F,
      (MvPolynomial.aeval (fun o : Option C =>
        o.elim (Polynomial.X : Polynomial F) (fun _ => 0)) :
        MvPolynomial (Option C) F →ₐ[F] Polynomial F) (polyLift R) = R := fun R => by
    induction R using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [ha, hb]
    | monomial n k =>
      simp [polyLift, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_eq_algebraMap]
  have hpolyQ_ne : polyLift Q₁ ≠ 0 := fun h0 => by
    have h3 := congrArg (MvPolynomial.aeval (fun o : Option C =>
      o.elim (Polynomial.X : Polynomial F) (fun _ => 0))) h0
    rw [hback_id Q₁, map_zero] at h3
    exact htoPoly_tr₀_q h3
  have he_Q0 : e (algebraMap _ _ (polyLift Q₁)) ≠ 0 :=
    (map_ne_zero_iff e e.injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hpolyQ_ne)
  have hPQ_ratio_eq : w = e (algebraMap _ _ (polyLift P₁)) / e (algebraMap _ _ (polyLift Q₁)) := by
    have he_q0 : e (algebraMap _ _ q) ≠ 0 :=
      (map_ne_zero_iff e e.injective).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hq0)
    rw [he_pq]
    refine (div_eq_div_iff he_q0 he_Q0).mpr ?_
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, hcross_PQ, mul_comm p]
  have hPQ_shift : ∀ b : C,
      P₁.comp (Polynomial.X + Polynomial.C (RatFunc.C b)) * Q₁ =
        P₁ * Q₁.comp (Polynomial.X + Polynomial.C (RatFunc.C b)) := by
    intro b
    let tr_b : MvPolynomial (Option C) F →ₐ[F] MvPolynomial (Option C) F :=
      MvPolynomial.aeval fun o => o.elim
        (MvPolynomial.X none + MvPolynomial.C (RatFunc.C b))
        (fun a => MvPolynomial.X (some (a + b)))
    have h_tr_poly : ∀ R : Polynomial F,
        tr_b (polyLift R) = polyLift (R.comp (Polynomial.X + Polynomial.C (RatFunc.C b))) := by
      intro R
      induction R using Polynomial.induction_on' with
      | add R₁ R₂ h₁ h₂ => simp [map_add, h₁, h₂, Polynomial.add_comp]
      | monomial n k => simp [polyLift, ← Polynomial.C_mul_X_pow_eq_monomial, tr_b]
    obtain ⟨σ, hσy, hσz⟩ := exists_diffGal_of_wreath h_ext hy hz hE_diff h_indep 0 b
    have hσ_mem : σ ∈ shiftDiffGalSubgroup h_ext h_nnc hy hz hE_diff := by
      change diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff (MulOpposite.op σ) ∈
        shiftSubgroup C
      rw [diffGalIteratedLogEquiv_op_eq_mkWreath h_ext h_nnc hy hz hE_diff σ 0 b hσy hσz,
        mem_shiftSubgroup_iff, wreathMap_mkWreath]
    have hfix : (σ : E ≃ₐ[RatFunc C] E) w = w := hw σ hσ_mem
    have hσ_poly : ∀ r : MvPolynomial (Option C) F,
        (σ : E ≃ₐ[RatFunc C] E) (e (algebraMap _ _ r)) = e (algebraMap _ _ (tr_b r)) := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C k =>
        rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes, ← IsScalarTower.algebraMap_apply,
          e.commutes, (σ : E ≃ₐ[RatFunc C] E).commutes]
      | add r₁ r₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | mul_X r₁ o h₁ =>
        simp only [map_mul, h₁]; congr 1; apply Subtype.ext
        rcases o with _ | a
        · have he_none : e (algebraMap _ _ (MvPolynomial.X none)) =
              ⟨y, IntermediateField.subset_adjoin F _ (Or.inl rfl)⟩ := Subtype.ext (he_gen none)
          rw [he_none, hσy]
          simp only [tr_b, MvPolynomial.aeval_X, Option.elim_none, map_add, E.coe_add]
          have hC : algebraMap (MvPolynomial (Option C) F)
              (FractionRing (MvPolynomial (Option C) F)) (MvPolynomial.C (RatFunc.C b)) =
              algebraMap F _ (RatFunc.C b) := by
            change algebraMap (MvPolynomial (Option C) F) _
              (algebraMap F (MvPolynomial (Option C) F) (RatFunc.C b)) = _
            rw [← IsScalarTower.algebraMap_apply]
          rw [hC, e.commutes, he_gen none]; rfl
        · have he_some : e (algebraMap _ _ (MvPolynomial.X (some a))) =
              ⟨z a, IntermediateField.subset_adjoin F _ (Or.inr ⟨a, rfl⟩)⟩ :=
            Subtype.ext (he_gen (some a))
          rw [he_some, hσz a, Pi.zero_apply, map_zero, map_zero, add_zero]
          simp only [tr_b, MvPolynomial.aeval_X, Option.elim_some]
          exact (he_gen (some (a + b))).symm
    have hσ_PQ : e (algebraMap _ _ (tr_b (polyLift P₁))) / e (algebraMap _ _ (tr_b (polyLift Q₁))) =
        e (algebraMap _ _ (polyLift P₁)) / e (algebraMap _ _ (polyLift Q₁)) := by
      rw [← hσ_poly (polyLift P₁), ← hσ_poly (polyLift Q₁), ← map_div₀, ← hPQ_ratio_eq, hfix]
    have htr_Q0 : e (algebraMap _ _ (tr_b (polyLift Q₁))) ≠ 0 := by
      rw [← hσ_poly (polyLift Q₁)]
      exact (map_ne_zero_iff (σ : E ≃ₐ[RatFunc C] E) (σ : E ≃ₐ[RatFunc C] E).injective).mpr he_Q0
    have hmul_mv : tr_b (polyLift P₁) * polyLift Q₁ = polyLift P₁ * tr_b (polyLift Q₁) := by
      have hm := (div_eq_div_iff htr_Q0 he_Q0).mp hσ_PQ
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul] at hm
      exact IsFractionRing.injective (MvPolynomial (Option C) F)
        (FractionRing (MvPolynomial (Option C) F)) (e.injective hm)
    rw [h_tr_poly P₁, h_tr_poly Q₁, ← map_mul, ← map_mul] at hmul_mv
    have hm := congrArg (MvPolynomial.aeval (fun o : Option C =>
      o.elim (Polynomial.X : Polynomial F) (fun _ => 0))) hmul_mv
    rwa [hback_id, hback_id] at hm
  have h_ex_r0 : ∃ r₀ : F, Q₁.eval r₀ ≠ 0 := by
    by_contra h_all
    push Not at h_all
    exact htoPoly_tr₀_q (Polynomial.eq_zero_of_infinite_isRoot Q₁ (Set.infinite_univ.mono fun x _ =>
      by simpa [Polynomial.IsRoot] using h_all x))
  obtain ⟨r₀, hr₀⟩ := h_ex_r0
  let c : F := P₁.eval r₀ / Q₁.eval r₀
  have hPQ_const : P₁ = Polynomial.C c * Q₁ := by
    rw [← sub_eq_zero]
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hinf : Set.Infinite
        {x : F | ∃ b : C, x = r₀ + RatFunc.C b ∧ Q₁.eval (r₀ + RatFunc.C b) ≠ 0} := by
      let badQ : Finset C :=
        (Q₁.comp (Polynomial.C r₀ + Polynomial.X)).roots.toFinset.preimage
          RatFunc.C RatFunc.C_injective.injOn
      have h_sub : Set.range (fun b : {b : C // b ∉ badQ} => r₀ + RatFunc.C b.1) ⊆
          {x : F | ∃ b : C, x = r₀ + RatFunc.C b ∧ Q₁.eval (r₀ + RatFunc.C b) ≠ 0} := by
        rintro _ ⟨⟨b, hb⟩, rfl⟩
        refine ⟨b, rfl, fun h0 => hb ?_⟩
        rw [Finset.mem_preimage, Multiset.mem_toFinset, Polynomial.mem_roots']
        refine ⟨fun hc0 => hr₀ ?_, ?_⟩
        · have h1 := congrArg (Polynomial.eval (RatFunc.C 0)) hc0
          simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C,
            Polynomial.eval_X, map_zero, add_zero, Polynomial.eval_zero] at h1
          exact h1
        · simpa [Polynomial.IsRoot] using h0
      have h_inf_sub : Set.Infinite {b : C | b ∉ badQ} := by
        rw [show {b : C | b ∉ badQ} = Set.univ \ badQ from by ext b; simp]
        exact Set.Infinite.sdiff Set.infinite_univ badQ.finite_toSet
      have : Infinite {b : C // b ∉ badQ} := h_inf_sub.to_subtype
      have h_inj : Function.Injective (fun b : {b : C // b ∉ badQ} => r₀ + RatFunc.C b.1) :=
        fun ⟨b₁, _⟩ ⟨b₂, _⟩ h => Subtype.ext (RatFunc.C_injective (add_left_cancel h))
      exact (Set.infinite_range_of_injective h_inj).mono h_sub
    refine hinf.mono ?_
    rintro x ⟨b, rfl, hQb⟩
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C]
    have hcomp := congrArg (Polynomial.eval r₀) (hPQ_shift b)
    simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C] at hcomp
    have hdiv : P₁.eval (r₀ + RatFunc.C b) / Q₁.eval (r₀ + RatFunc.C b) = c :=
      (div_eq_div_iff hQb hr₀).mpr hcomp
    have hc_eq := (div_eq_iff hQb).mp hdiv
    linear_combination hc_eq
  rw [hPQ_ratio_eq, hPQ_const]
  have he_C : e (algebraMap _ _ (polyLift (Polynomial.C c))) = algebraMap F E c := by
    rw [Polynomial.aeval_C]
    exact e.commutes c
  have : e (algebraMap _ _ (polyLift (Polynomial.C c * Q₁))) /
      e (algebraMap _ _ (polyLift Q₁)) = algebraMap F E c := by
    rw [map_mul, map_mul, map_mul, mul_div_cancel_right₀ _ he_Q0, he_C]
  rw [this]
  exact IntermediateField.mem_bot.mpr ⟨c, rfl⟩

end WreathGaloisGroup

/-! ### Part 2: Proaffine coordinate algebra `C[{X_c | c ∈ C}, Y]` and translation morphisms -/

section ProaffineCoordinateAlgebra

/-- Right multiplication on `IteratedLogWreathGroup C`: `wreathRightMul h g = g * h`. -/
noncomputable def wreathRightMul {C : Type*} [AddCommGroup C] (h g : IteratedLogWreathGroup C) :
    IteratedLogWreathGroup C :=
  g * h

/-- Left multiplication on `IteratedLogWreathGroup C`: `wreathLeftMul h g = h * g`. -/
noncomputable def wreathLeftMul {C : Type*} [AddCommGroup C] (h g : IteratedLogWreathGroup C) :
    IteratedLogWreathGroup C :=
  h * g

/-- Evaluation homomorphism from the proaffine coordinate ring `MvPolynomial (Option C) C`
(where `none` is the shift coordinate `Y` and `some c` is `X_c`) to functions
`IteratedLogWreathGroup C → C`, sending `X_c ↦ ((f, b) ↦ f c)` and `Y ↦ ((f, b) ↦ b)`. -/
noncomputable def evalWreathCoord {C : Type*} [CommRing C] :
    MvPolynomial (Option C) C →ₐ[C] (IteratedLogWreathGroup C → C) :=
  MvPolynomial.aeval fun o => o.elim wreathShift (fun c g => wreathMap g c)

@[simp, grind =]
theorem evalWreathCoord_X_none {C : Type*} [CommRing C] (g : IteratedLogWreathGroup C) :
    evalWreathCoord (MvPolynomial.X (none : Option C)) g = wreathShift g := by
  simp [evalWreathCoord]

@[simp, grind =]
theorem evalWreathCoord_X_some {C : Type*} [CommRing C] (c : C) (g : IteratedLogWreathGroup C) :
    evalWreathCoord (MvPolynomial.X (some c : Option C)) g = wreathMap g c := by
  simp [evalWreathCoord]

/-- **Injectivity of `evalWreathCoord` over characteristic-zero fields** (no polynomial relations
among `{X_c | c ∈ C} ∪ {Y}` on `Map(C, C) ⋊ C`). -/
theorem evalWreathCoord_injective {C : Type*} [Field C] [CharZero C] :
    Function.Injective (evalWreathCoord (C := C)) := by
  intro p q hpq
  by_contra hne
  let d := p - q
  have hd0 : d ≠ 0 := sub_ne_zero.mpr hne
  have h_ex : ∃ v : Option C → C, MvPolynomial.eval v d ≠ 0 := by
    by_contra h_all
    push Not at h_all
    exact hd0 (MvPolynomial.funext fun v => by rw [h_all v, map_zero])
  obtain ⟨v, hv⟩ := h_ex
  let g : IteratedLogWreathGroup C := mkWreath (fun c => v (some c)) (v none)
  have hdv : MvPolynomial.eval v d = evalWreathCoord d g := by
    have hfun : v = fun o : Option C => evalWreathCoord (MvPolynomial.X o) g := by
      ext o; rcases o with _ | c <;> simp [g]
    rw [hfun]
    induction d using MvPolynomial.induction_on with
    | C k => simp
    | add a b ha hb => simp [ha, hb]
    | mul_X a o ha => simp [ha]
  have h0 : evalWreathCoord d g = 0 := by
    change evalWreathCoord (p - q) g = 0
    rw [map_sub, Pi.sub_apply, hpq, sub_self]
  exact hv (hdv.trans h0)

/-- **Left translation formula for `X_c`** (`X_c · (f, a) = f(c) + X_{c + a}`):
`((f, a) ⋆ (g, b)) ↦ X_c((f, a) * (g, b)) = f(c) + g(c + a)`. -/
theorem evalWreathCoord_left_trans_X_some {C : Type*} [CommRing C] (c : C)
    (f : C → C) (a : C) :
    (fun h => evalWreathCoord (MvPolynomial.X (some c : Option C)) (mkWreath f a * h)) =
      evalWreathCoord (MvPolynomial.C (f c) + MvPolynomial.X (some (c + a) : Option C)) := by
  ext h
  rcases h with ⟨g_left, b_right⟩
  rw [evalWreathCoord_X_some, map_add, Pi.add_apply, evalWreathCoord_X_some]
  have hmul : mkWreath f a * (⟨g_left, b_right⟩ : IteratedLogWreathGroup C) =
      mkWreath (fun x => f x + Multiplicative.toAdd g_left (x + a))
        (a + Multiplicative.toAdd b_right) := by
    change mkWreath f a * mkWreath (Multiplicative.toAdd g_left)
      (Multiplicative.toAdd b_right) = _
    exact mkWreath_mul _ _ _ _
  rw [hmul, wreathMap_mkWreath]
  have hC : evalWreathCoord (MvPolynomial.C (f c)) ⟨g_left, b_right⟩ = f c := by
    simp [evalWreathCoord]
  have hw : wreathMap (⟨g_left, b_right⟩ : IteratedLogWreathGroup C) (c + a) =
      Multiplicative.toAdd g_left (c + a) := rfl
  rw [hC, hw]

/-- **Left translation formula for `Y`** (`Y · (f, a) = a + Y`):
`((f, a) ⋆ (g, b)) ↦ Y((f, a) * (g, b)) = a + b`. -/
theorem evalWreathCoord_left_trans_X_none {C : Type*} [CommRing C] (f : C → C) (a : C) :
    (fun h => evalWreathCoord (MvPolynomial.X (none : Option C)) (mkWreath f a * h)) =
      evalWreathCoord (MvPolynomial.C a + MvPolynomial.X (none : Option C)) := by
  ext h
  rcases h with ⟨g_left, b_right⟩
  rw [evalWreathCoord_X_none, map_add, Pi.add_apply, evalWreathCoord_X_none]
  have hmul : mkWreath f a * (⟨g_left, b_right⟩ : IteratedLogWreathGroup C) =
      mkWreath (fun x => f x + Multiplicative.toAdd g_left (x + a))
        (a + Multiplicative.toAdd b_right) := by
    change mkWreath f a * mkWreath (Multiplicative.toAdd g_left)
      (Multiplicative.toAdd b_right) = _
    exact mkWreath_mul _ _ _ _
  rw [hmul, wreathShift_mkWreath]
  have hC : evalWreathCoord (MvPolynomial.C a) ⟨g_left, b_right⟩ = a := by
    simp [evalWreathCoord]
  have hw : wreathShift (⟨g_left, b_right⟩ : IteratedLogWreathGroup C) =
      Multiplicative.toAdd b_right := rfl
  rw [hC, hw]

/-- **Left translation preserves the coordinate ring** (every left translate of a coordinate
polynomial `P ∈ C[{X_c}, Y]` is again represented by an explicit coordinate polynomial). -/
theorem evalWreathCoord_left_trans {C : Type*} [CommRing C] (f : C → C) (a : C)
    (P : MvPolynomial (Option C) C) :
    ∃ Q : MvPolynomial (Option C) C,
      (fun h => evalWreathCoord P (mkWreath f a * h)) = evalWreathCoord Q := by
  induction P using MvPolynomial.induction_on with
  | C k =>
    refine ⟨MvPolynomial.C k, ?_⟩
    ext h; simp
  | add p q hp hq =>
    obtain ⟨Qp, hQp⟩ := hp
    obtain ⟨Qq, hQq⟩ := hq
    refine ⟨Qp + Qq, ?_⟩
    ext h
    simp only [map_add, Pi.add_apply]
    exact congrArg₂ (· + ·) (congrFun hQp h) (congrFun hQq h)
  | mul_X p o hp =>
    obtain ⟨Qp, hQp⟩ := hp
    rcases o with _ | c
    · refine ⟨Qp * (MvPolynomial.C a + MvPolynomial.X none), ?_⟩
      ext h
      simp only [map_mul, Pi.mul_apply]
      rw [← congrFun hQp h, ← congrFun (evalWreathCoord_left_trans_X_none f a) h]
    · refine ⟨Qp * (MvPolynomial.C (f c) + MvPolynomial.X (some (c + a))), ?_⟩
      ext h
      simp only [map_mul, Pi.mul_apply]
      rw [← congrFun hQp h, ← congrFun (evalWreathCoord_left_trans_X_some c f a) h]

/-- **Right translation formula for `X_0` over `ℂ`**: evaluating `(g, b) · X_0 - X_0`
with `(g, b) = (Complex.exp, 0)` at `(f, a)` gives `Complex.exp a`. -/
theorem evalWreathCoord_right_trans_exp {f : ℂ → ℂ} {a : ℂ} :
    evalWreathCoord (MvPolynomial.X (some (0 : ℂ) : Option ℂ))
        (mkWreath f a * mkWreath Complex.exp 0) -
      evalWreathCoord (MvPolynomial.X (some (0 : ℂ) : Option ℂ)) (mkWreath f a) =
      Complex.exp a := by
  rw [mkWreath_mul, evalWreathCoord_X_some, wreathMap_mkWreath, evalWreathCoord_X_some,
    wreathMap_mkWreath, zero_add, add_sub_cancel_left]

/-- **Non-polynomiality of right translation by `(Complex.exp, 0)`**: the function
`(f, a) ↦ Complex.exp a` on `IteratedLogWreathGroup ℂ` does NOT lie in the coordinate ring
`C[{X_c | c ∈ ℂ}, Y]` (proving that right translation is not a proaffine morphism, hence
`G(E/F)` is a left algebraic group but not a proalgebraic group). -/
theorem complex_exp_not_mem_range_evalWreathCoord :
    (fun g : IteratedLogWreathGroup ℂ => Complex.exp (wreathShift g)) ∉
      Set.range (evalWreathCoord (C := ℂ)) := by
  rintro ⟨P, hP⟩
  let q : Polynomial ℂ :=
    MvPolynomial.eval₂ Polynomial.C (fun o : Option ℂ => o.elim Polynomial.X 0) P
  have hq_eval : ∀ a : ℂ, q.eval a = Complex.exp a := fun a => by
    have h1 := congrFun hP (mkWreath 0 a)
    change evalWreathCoord P (mkWreath 0 a) = Complex.exp (wreathShift (mkWreath 0 a)) at h1
    rw [wreathShift_mkWreath] at h1
    rw [← h1]
    clear h1 hP
    induction P using MvPolynomial.induction_on with
    | C k => simp [q]
    | add u v hu hv => simp [q, hu, hv]
    | mul_X u o hu =>
      rcases o with _ | c
      · dsimp only [q]
        rw [map_mul, MvPolynomial.eval₂_mul, Polynomial.eval_mul, MvPolynomial.eval₂_X,
          Option.elim_none, Polynomial.eval_X, Pi.mul_apply, hu, evalWreathCoord_X_none,
          wreathShift_mkWreath]
      · simp [q] at hu ⊢
  have hq_2pi : ∀ k : ℕ, q.eval ((2 * Real.pi * k : ℝ) * Complex.I) = 1 := fun k => by
    rw [hq_eval]
    have h_eq : ((2 * Real.pi * k : ℝ) * Complex.I : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [h_eq, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have h_sub_inf : Set.Infinite {a : ℂ | (q - Polynomial.C 1).eval a = 0} := by
    refine Set.Infinite.mono (s := Set.range fun k : ℕ => ((2 * Real.pi * k : ℝ) * Complex.I : ℂ))
      ?_ ?_
    · rintro _ ⟨k, rfl⟩
      simp only [Set.mem_ofPred_eq, Polynomial.eval_sub, Polynomial.eval_C, hq_2pi k, sub_self]
    · refine Set.infinite_range_of_injective fun k₁ k₂ hk => ?_
      have h1 := congrArg Complex.im hk
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero] at h1
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      exact Nat.cast_injective (mul_left_cancel₀ hpi h1)
  have hq1 : q = Polynomial.C 1 := by
    by_contra hne
    have hfin := ((q - Polynomial.C 1).roots.toFinset).finite_toSet
    have hsub : {a : ℂ | (q - Polynomial.C 1).eval a = 0} ⊆
        ((q - Polynomial.C 1).roots.toFinset : Set ℂ) := fun a ha => by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (sub_ne_zero.mpr hne)]
      exact ha
    exact h_sub_inf (hfin.subset hsub)
  have hexp1 : Complex.exp 1 = 1 := by
    have := hq_eval 1
    rw [hq1, Polynomial.eval_C] at this
    exact this.symm
  have hexp1_real : Real.exp 1 = 1 := by
    have := congrArg Complex.re hexp1
    have h1 : (Complex.exp 1).re = Real.exp 1 := by
      simpa using Complex.exp_ofReal_re 1
    rw [h1] at this
    exact this.trans Complex.one_re
  exact ne_of_gt (Real.one_lt_exp_iff.mpr one_pos) hexp1_real

end ProaffineCoordinateAlgebra

end Papers.arxiv_2203_00705
