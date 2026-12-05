module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bibhash Mondal, Ripan Saha, "Cohomology of
   modified Rota-Baxter Leibniz algebra of weight $\lambda$", arXiv:2211.07944,
   https://arxiv.org/abs/2211.07944. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.Leibniz.Bimodule

import Mathlib.Tactic.Module

/-!
# Modified Rota–Baxter Operators on Left Leibniz Algebras and Induced Structures

This module formalizes Sections 2 and 3 of Bibhash Mondal and Ripan Saha, *"Cohomology of
modified Rota-Baxter Leibniz algebra of weight $\lambda$"* (`arXiv:2211.07944`): Rota–Baxter and
modified Rota–Baxter operators of weight `lam` on left Leibniz algebras, their affine and sign
correspondences, morphisms and equivalences of modified Rota–Baxter Leibniz algebras,
representations (bimodules) and the adjoint representation, and the induced modified Rota–Baxter
Leibniz algebra `(𝔤, [·, ·]_T, T)` and induced representation `(V, l_V', r_V', T_V)`.

## Main declarations

- `Papers.arxiv_2211_07944.IsLeibnizRotaBaxterOp`: Rota–Baxter operator of weight `lam` on a left
  Leibniz algebra.
- `Papers.arxiv_2211_07944.IsModifiedRotaBaxterOp`: modified Rota–Baxter operator of weight `lam`
  on a left Leibniz algebra.
- `Papers.arxiv_2211_07944.isModifiedRotaBaxterOp_neg_smul_id_sub_two_smul`,
  `Papers.arxiv_2211_07944.isModifiedRotaBaxterOp_neg_iff`: affine correspondence between
  Rota–Baxter operators of weight `lam` and modified Rota–Baxter operators of weight `-lam ^ 2`,
  and sign invariance `T ↔ -T`.
- `Papers.arxiv_2211_07944.MRBLeibnizHom`, `Papers.arxiv_2211_07944.MRBLeibnizEquiv`: bundled
  morphisms and equivalences of modified Rota–Baxter Leibniz algebras of weight `lam`.
- `Papers.arxiv_2211_07944.IsMRBLeibnizBimodule`,
  `Papers.arxiv_2211_07944.adjoint_isMRBLeibnizBimodule`: representations of modified
  Rota–Baxter Leibniz algebras and the adjoint representation.
- `Papers.arxiv_2211_07944.InducedMRBLeibniz`,
  `Papers.arxiv_2211_07944.InducedMRBLeibniz.instLeftLeibnizAlgebra`,
  `Papers.arxiv_2211_07944.InducedMRBLeibniz.instIsModifiedRotaBaxterOp`: induced modified
  Rota–Baxter Leibniz algebra structure `[a, b]_T = [a, T b] + [T a, b]`.
- `Papers.arxiv_2211_07944.inducedLeibnizBimodule`,
  `Papers.arxiv_2211_07944.inducedLeibnizBimodule_isMRBLeibnizBimodule`: induced representation
  `(V, l_V', r_V', T_V)` of the induced modified Rota–Baxter Leibniz algebra.

## Source correspondence

- `main.tex`, Section 2 (`\label{sec2}`):
  * Definitions 2.4–2.6 & 2.8: `IsLeibnizRotaBaxterOp`, `IsModifiedRotaBaxterOp`,
    `isModifiedRotaBaxterOp_zero_iff`.
  * Remark 2.9(a)–(b): `isModifiedRotaBaxterOp_neg_smul_id_sub_two_smul`,
    `isModifiedRotaBaxterOp_neg_iff`.
  * Definition 2.10: `MRBLeibnizHom`, `MRBLeibnizEquiv`.
  * Definition 2.11 & adjoint representation: `IsMRBLeibnizBimodule`,
    `adjoint_isMRBLeibnizBimodule`.
- `main.tex`, Section 3 (`\label{sec3}`):
  * Theorem 3.1(a)–(b): `InducedMRBLeibniz`, `InducedMRBLeibniz.instLeftLeibnizRing`,
    `InducedMRBLeibniz.instLeftLeibnizAlgebra`, `InducedMRBLeibniz.inducedOp`,
    `InducedMRBLeibniz.instIsModifiedRotaBaxterOp`.
  * Theorem 3.2: `inducedLeibnizBimodule`, `inducedLeibnizBimodule_isMRBLeibnizBimodule`.

## Non-vacuity

- Concretely instantiated in `Papers/arxiv-2211.07944/Examples.lean` on the two-dimensional
  non-Lie Leibniz algebra `DemirLeibniz2` with operator `demirMRBOperator` of weight `-1`.
-/

@[expose] public section

namespace Papers.arxiv_2211_07944

universe u v w z

/-! ### Rota–Baxter and modified Rota–Baxter operators on left Leibniz algebras -/

section Operators

/-- A `K`-linear endomorphism `T` of a left Leibniz `K`-algebra `𝔤` is a Rota–Baxter operator of
weight `lam : K` if `⁅T a, T b⁆ = T (⁅a, T b⁆ + ⁅T a, b⁆) + lam • T ⁅a, b⁆` for all `a, b : 𝔤`. -/
class IsLeibnizRotaBaxterOp {K : Type u} {𝔤 : Type v} [CommRing K] [LeftLeibnizRing 𝔤]
    [LeftLeibnizAlgebra K 𝔤] (lam : K) (T : 𝔤 →ₗ[K] 𝔤) : Prop where
  /-- The Leibniz Rota–Baxter identity of weight `lam`. -/
  map_lie_rotaBaxter (a b : 𝔤) :
    ⁅T a, T b⁆ = T (⁅a, T b⁆ + ⁅T a, b⁆) + lam • T ⁅a, b⁆

/-- Characterizing identity for `IsLeibnizRotaBaxterOp`. -/
theorem isLeibnizRotaBaxterOp_def {K : Type u} {𝔤 : Type v} [CommRing K] [LeftLeibnizRing 𝔤]
    [LeftLeibnizAlgebra K 𝔤] (lam : K) (T : 𝔤 →ₗ[K] 𝔤) :
    IsLeibnizRotaBaxterOp lam T ↔
      ∀ a b : 𝔤, ⁅T a, T b⁆ = T (⁅a, T b⁆ + ⁅T a, b⁆) + lam • T ⁅a, b⁆ :=
  ⟨fun h ↦ h.map_lie_rotaBaxter, fun h ↦ ⟨h⟩⟩

/-- Simplification lemma for `IsLeibnizRotaBaxterOp`. -/
@[simp, grind =] theorem isLeibnizRotaBaxterOp_iff {K : Type u} {𝔤 : Type v} [CommRing K]
    [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤] {lam : K} {T : 𝔤 →ₗ[K] 𝔤} :
    IsLeibnizRotaBaxterOp lam T ↔
      ∀ a b : 𝔤, ⁅T a, T b⁆ = T (⁅a, T b⁆ + ⁅T a, b⁆) + lam • T ⁅a, b⁆ :=
  isLeibnizRotaBaxterOp_def lam T

/-- A `K`-linear endomorphism `T` of a left Leibniz `K`-algebra `𝔤` is a modified Rota–Baxter
operator of weight `lam : K` if `⁅T a, T b⁆ = T (⁅a, T b⁆ + ⁅T a, b⁆) + lam • ⁅a, b⁆` for all
`a, b : 𝔤`. -/
class IsModifiedRotaBaxterOp {K : Type u} {𝔤 : Type v} [CommRing K] [LeftLeibnizRing 𝔤]
    [LeftLeibnizAlgebra K 𝔤] (lam : K) (T : 𝔤 →ₗ[K] 𝔤) : Prop where
  /-- The modified Leibniz Rota–Baxter identity of weight `lam`. -/
  map_lie_mrb (a b : 𝔤) :
    ⁅T a, T b⁆ = T (⁅a, T b⁆ + ⁅T a, b⁆) + lam • ⁅a, b⁆

/-- Characterizing identity for `IsModifiedRotaBaxterOp`. -/
theorem isModifiedRotaBaxterOp_def {K : Type u} {𝔤 : Type v} [CommRing K] [LeftLeibnizRing 𝔤]
    [LeftLeibnizAlgebra K 𝔤] (lam : K) (T : 𝔤 →ₗ[K] 𝔤) :
    IsModifiedRotaBaxterOp lam T ↔
      ∀ a b : 𝔤, ⁅T a, T b⁆ = T (⁅a, T b⁆ + ⁅T a, b⁆) + lam • ⁅a, b⁆ :=
  ⟨fun h ↦ h.map_lie_mrb, fun h ↦ ⟨h⟩⟩

/-- Simplification lemma for `IsModifiedRotaBaxterOp`. -/
@[simp, grind =] theorem isModifiedRotaBaxterOp_iff {K : Type u} {𝔤 : Type v} [CommRing K]
    [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤] {lam : K} {T : 𝔤 →ₗ[K] 𝔤} :
    IsModifiedRotaBaxterOp lam T ↔
      ∀ a b : 𝔤, ⁅T a, T b⁆ = T (⁅a, T b⁆ + ⁅T a, b⁆) + lam • ⁅a, b⁆ :=
  isModifiedRotaBaxterOp_def lam T

/-- A modified Rota–Baxter operator of weight `0` is the same as a Rota–Baxter operator of
weight `0`. -/
theorem isModifiedRotaBaxterOp_zero_iff {K : Type u} {𝔤 : Type v} [CommRing K]
    [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤] (T : 𝔤 →ₗ[K] 𝔤) :
    IsModifiedRotaBaxterOp (0 : K) T ↔ IsLeibnizRotaBaxterOp (0 : K) T := by
  simp

/-- The zero `K`-linear endomorphism on any left Leibniz `K`-algebra is a Rota–Baxter operator of
arbitrary weight `lam`. -/
instance instIsLeibnizRotaBaxterOpZero {K : Type u} {𝔤 : Type v} [CommRing K]
    [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤] (lam : K) :
    IsLeibnizRotaBaxterOp lam (0 : 𝔤 →ₗ[K] 𝔤) where
  map_lie_rotaBaxter _ _ := by simp

/-- Remark 2.9(b): `T` is a modified Rota–Baxter operator of weight `lam` if and only if `-T` is
a modified Rota–Baxter operator of weight `lam`. -/
theorem isModifiedRotaBaxterOp_neg_iff {K : Type u} {𝔤 : Type v} [CommRing K]
    [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤] (lam : K) (T : 𝔤 →ₗ[K] 𝔤) :
    IsModifiedRotaBaxterOp lam (-T) ↔ IsModifiedRotaBaxterOp lam T := by
  simp only [isModifiedRotaBaxterOp_iff, LinearMap.neg_apply, LeftLeibnizRing.neg_lie,
    LeftLeibnizRing.lie_neg, neg_neg, map_neg, map_add]

/-- Remark 2.9(a): over a characteristic-zero field `K`, `T` is a Rota–Baxter operator of weight
`lam` if and only if `S = -lam • Id - 2 • T` is a modified Rota–Baxter operator of weight
`-lam ^ 2`. -/
theorem isModifiedRotaBaxterOp_neg_smul_id_sub_two_smul {K : Type u} {𝔤 : Type v}
    [Field K] [CharZero K] [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤]
    (lam : K) (T : 𝔤 →ₗ[K] 𝔤) :
    IsLeibnizRotaBaxterOp lam T ↔
      IsModifiedRotaBaxterOp (-lam ^ 2) (-lam • LinearMap.id - (2 : K) • T) := by
  simp only [isLeibnizRotaBaxterOp_iff, isModifiedRotaBaxterOp_iff]
  refine ⟨fun h a b ↦ ?_, fun h a b ↦ ?_⟩
  · have hT := h a b
    have h22 : (2 : K) * 2 = 4 := by norm_num
    simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      LinearMap.id_apply, LeftLeibnizRing.sub_lie, LeftLeibnizRing.lie_sub,
      LeftLeibnizRing.neg_lie, LeftLeibnizRing.lie_neg, LeftLeibnizAlgebra.smul_lie,
      LeftLeibnizAlgebra.lie_smul, map_sub, map_neg, map_add, map_smul, smul_sub,
      neg_smul, smul_smul, sq, h22]
    rw [hT]
    simp only [map_add, smul_add, smul_neg, neg_sub, smul_smul]
    module
  · have hS := h a b
    have h22 : (2 : K) * 2 = 4 := by norm_num
    simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      LinearMap.id_apply, LeftLeibnizRing.sub_lie, LeftLeibnizRing.lie_sub,
      LeftLeibnizRing.neg_lie, LeftLeibnizRing.lie_neg, LeftLeibnizAlgebra.smul_lie,
      LeftLeibnizAlgebra.lie_smul, map_sub, map_neg, map_add, map_smul, smul_sub,
      neg_smul, smul_smul, sq, h22] at hS
    have h4 : (4 : K) • ⁅T a, T b⁆ =
        (4 : K) • (T (⁅a, T b⁆ + ⁅T a, b⁆) + lam • T ⁅a, b⁆) := by
      have hdiff := sub_eq_zero.mpr hS
      have h4diff : (4 : K) • ⁅T a, T b⁆ -
          (4 : K) • (T (⁅a, T b⁆ + ⁅T a, b⁆) + lam • T ⁅a, b⁆) = 0 := by
        rw [← hdiff]
        simp only [map_add, smul_add, smul_neg, neg_sub, smul_smul]
        module
      exact sub_eq_zero.mp h4diff
    have h4ne : (4 : K) ≠ 0 := by norm_num
    simpa [smul_smul, inv_mul_cancel₀ h4ne] using congrArg ((4 : K)⁻¹ • ·) h4

end Operators

/-! ### Morphisms and equivalences of modified Rota–Baxter Leibniz algebras -/

section Morphisms

/-- A morphism of modified Rota–Baxter Leibniz algebras of weight `lam` from `(𝔤₁, T₁)` to
`(𝔤₂, T₂)` is a left Leibniz algebra homomorphism `φ` satisfying `T₂ ∘ φ = φ ∘ T₁`. -/
structure MRBLeibnizHom {K : Type u} {𝔤₁ : Type v} {𝔤₂ : Type w} [CommRing K]
    [LeftLeibnizRing 𝔤₁] [LeftLeibnizAlgebra K 𝔤₁]
    [LeftLeibnizRing 𝔤₂] [LeftLeibnizAlgebra K 𝔤₂]
    (lam : K) (T₁ : 𝔤₁ →ₗ[K] 𝔤₁) (T₂ : 𝔤₂ →ₗ[K] 𝔤₂) extends LeibnizHom K 𝔤₁ 𝔤₂ where
  /-- Commutation of the homomorphism with the modified Rota–Baxter operators. -/
  map_op' : ∀ x : 𝔤₁, T₂ (toFun x) = toFun (T₁ x)

namespace MRBLeibnizHom

section Basic

variable {K : Type u} {𝔤₁ : Type v} {𝔤₂ : Type w} {𝔤₃ : Type z} [CommRing K]
variable [LeftLeibnizRing 𝔤₁] [LeftLeibnizAlgebra K 𝔤₁]
variable [LeftLeibnizRing 𝔤₂] [LeftLeibnizAlgebra K 𝔤₂]
variable [LeftLeibnizRing 𝔤₃] [LeftLeibnizAlgebra K 𝔤₃]
variable {lam : K} {T₁ : 𝔤₁ →ₗ[K] 𝔤₁} {T₂ : 𝔤₂ →ₗ[K] 𝔤₂} {T₃ : 𝔤₃ →ₗ[K] 𝔤₃}

/-- Coercion from `MRBLeibnizHom` to `LeibnizHom`. -/
instance instCoeToLeibnizHom :
    CoeOut (MRBLeibnizHom lam T₁ T₂) (LeibnizHom K 𝔤₁ 𝔤₂) :=
  ⟨MRBLeibnizHom.toLeibnizHom⟩

/-- `FunLike` instance on `MRBLeibnizHom`. -/
instance instFunLike : FunLike (MRBLeibnizHom lam T₁ T₂) 𝔤₁ 𝔤₂ where
  coe f := f.toFun
  coe_injective f g h := by
    cases f; cases g; congr
    exact DFunLike.coe_injective h

/-- `LinearMapClass` instance on `MRBLeibnizHom`. -/
instance instLinearMapClass : LinearMapClass (MRBLeibnizHom lam T₁ T₂) K 𝔤₁ 𝔤₂ where
  map_add f x y := f.toLeibnizHom.map_add x y
  map_smulₛₗ f r x := f.toLeibnizHom.map_smul r x

/-- Underlying function agrees with coercion. -/
@[simp] theorem toFun_eq_coe (f : MRBLeibnizHom lam T₁ T₂) : f.toFun = ⇑f := rfl

/-- Coercing through `LeibnizHom` gives the same function. -/
@[simp] theorem coe_toLeibnizHom (f : MRBLeibnizHom lam T₁ T₂) :
    ⇑(f : LeibnizHom K 𝔤₁ 𝔤₂) = f := rfl

/-- A morphism preserves left Leibniz brackets. -/
@[simp] theorem map_lie (f : MRBLeibnizHom lam T₁ T₂) (x y : 𝔤₁) : f ⁅x, y⁆ = ⁅f x, f y⁆ :=
  f.map_lie' x y

/-- A morphism intertwines `T₁` and `T₂`. -/
@[simp] theorem map_op (f : MRBLeibnizHom lam T₁ T₂) (x : 𝔤₁) : T₂ (f x) = f (T₁ x) :=
  f.map_op' x

/-- Extensionality for `MRBLeibnizHom`. -/
@[ext] theorem ext {f g : MRBLeibnizHom lam T₁ T₂} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Identity morphism of modified Rota–Baxter Leibniz algebras. -/
def id (lam : K) (T₁ : 𝔤₁ →ₗ[K] 𝔤₁) : MRBLeibnizHom lam T₁ T₁ where
  toLeibnizHom := LeibnizHom.id
  map_op' _ := rfl

/-- Evaluation of the identity morphism. -/
@[simp] theorem id_apply (x : 𝔤₁) : (id lam T₁) x = x := rfl

/-- Composition of morphisms of modified Rota–Baxter Leibniz algebras. -/
def comp (g : MRBLeibnizHom lam T₂ T₃) (f : MRBLeibnizHom lam T₁ T₂) :
    MRBLeibnizHom lam T₁ T₃ where
  toLeibnizHom := g.toLeibnizHom.comp f.toLeibnizHom
  map_op' x := by
    have hf : T₂ (f x) = f (T₁ x) := f.map_op x
    have hg : T₃ (g (f x)) = g (T₂ (f x)) := g.map_op (f x)
    exact hg.trans (congrArg g hf)

/-- Evaluation of composed morphisms. -/
@[simp] theorem comp_apply (g : MRBLeibnizHom lam T₂ T₃) (f : MRBLeibnizHom lam T₁ T₂)
    (x : 𝔤₁) : (g.comp f) x = g (f x) := rfl

end Basic

end MRBLeibnizHom

/-- An isomorphism of modified Rota–Baxter Leibniz algebras of weight `lam` from `(𝔤₁, T₁)` to
`(𝔤₂, T₂)` is a left Leibniz algebra isomorphism `ξ` satisfying `T₂ ∘ ξ = ξ ∘ T₁`. -/
structure MRBLeibnizEquiv {K : Type u} {𝔤₁ : Type v} {𝔤₂ : Type w} [CommRing K]
    [LeftLeibnizRing 𝔤₁] [LeftLeibnizAlgebra K 𝔤₁]
    [LeftLeibnizRing 𝔤₂] [LeftLeibnizAlgebra K 𝔤₂]
    (lam : K) (T₁ : 𝔤₁ →ₗ[K] 𝔤₁) (T₂ : 𝔤₂ →ₗ[K] 𝔤₂) extends LeibnizEquiv K 𝔤₁ 𝔤₂ where
  /-- Commutation of the isomorphism with the modified Rota–Baxter operators. -/
  map_op' : ∀ x : 𝔤₁, T₂ (toFun x) = toFun (T₁ x)

namespace MRBLeibnizEquiv

section Basic

variable {K : Type u} {𝔤₁ : Type v} {𝔤₂ : Type w} {𝔤₃ : Type z} [CommRing K]
variable [LeftLeibnizRing 𝔤₁] [LeftLeibnizAlgebra K 𝔤₁]
variable [LeftLeibnizRing 𝔤₂] [LeftLeibnizAlgebra K 𝔤₂]
variable [LeftLeibnizRing 𝔤₃] [LeftLeibnizAlgebra K 𝔤₃]
variable {lam : K} {T₁ : 𝔤₁ →ₗ[K] 𝔤₁} {T₂ : 𝔤₂ →ₗ[K] 𝔤₂} {T₃ : 𝔤₃ →ₗ[K] 𝔤₃}

/-- `EquivLike` instance on `MRBLeibnizEquiv`. -/
instance instEquivLike : EquivLike (MRBLeibnizEquiv lam T₁ T₂) 𝔤₁ 𝔤₂ where
  coe f := f.toFun
  inv f := f.invFun
  left_inv f := f.left_inv
  right_inv f := f.right_inv
  coe_injective' f g h₁ h₂ := by
    cases f; cases g; congr
    exact DFunLike.coe_injective h₁

/-- `LinearMapClass` instance on `MRBLeibnizEquiv`. -/
instance instLinearMapClass : LinearMapClass (MRBLeibnizEquiv lam T₁ T₂) K 𝔤₁ 𝔤₂ where
  map_add f x y := f.toLeibnizEquiv.map_add x y
  map_smulₛₗ f r x := f.toLeibnizEquiv.map_smul r x

/-- An equivalence preserves left Leibniz brackets. -/
@[simp] theorem map_lie (f : MRBLeibnizEquiv lam T₁ T₂) (x y : 𝔤₁) : f ⁅x, y⁆ = ⁅f x, f y⁆ :=
  f.map_lie' x y

/-- An equivalence intertwines `T₁` and `T₂`. -/
@[simp] theorem map_op (f : MRBLeibnizEquiv lam T₁ T₂) (x : 𝔤₁) : T₂ (f x) = f (T₁ x) :=
  f.map_op' x

/-- Left inverse cancellation for `MRBLeibnizEquiv`. -/
@[simp] theorem symm_apply_apply (f : MRBLeibnizEquiv lam T₁ T₂) (x : 𝔤₁) :
    f.symm (f x) = x := f.left_inv x

/-- Right inverse cancellation for `MRBLeibnizEquiv`. -/
@[simp] theorem apply_symm_apply (f : MRBLeibnizEquiv lam T₁ T₂) (y : 𝔤₂) :
    f (f.symm y) = y := f.right_inv y

/-- Extensionality for `MRBLeibnizEquiv`. -/
@[ext] theorem ext {f g : MRBLeibnizEquiv lam T₁ T₂} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Forgetful conversion from `MRBLeibnizEquiv` to `MRBLeibnizHom`. -/
def toMRBLeibnizHom (f : MRBLeibnizEquiv lam T₁ T₂) : MRBLeibnizHom lam T₁ T₂ where
  toLeibnizHom := f.toLeibnizEquiv.toLeibnizHom
  map_op' := f.map_op'

/-- Coercion to `MRBLeibnizHom` agrees with `f`. -/
@[simp] theorem toMRBLeibnizHom_apply (f : MRBLeibnizEquiv lam T₁ T₂) (x : 𝔤₁) :
    f.toMRBLeibnizHom x = f x := rfl

/-- Reflexivity isomorphism of modified Rota–Baxter Leibniz algebras. -/
def refl (lam : K) (T₁ : 𝔤₁ →ₗ[K] 𝔤₁) : MRBLeibnizEquiv lam T₁ T₁ where
  toLeibnizEquiv := LeibnizEquiv.refl
  map_op' _ := rfl

/-- Inverse of an isomorphism of modified Rota–Baxter Leibniz algebras. -/
def symm (f : MRBLeibnizEquiv lam T₁ T₂) : MRBLeibnizEquiv lam T₂ T₁ where
  toLeibnizEquiv := f.toLeibnizEquiv.symm
  map_op' y := by
    apply f.toLeibnizEquiv.injective
    have h1 : f.toLeibnizEquiv (f.toLeibnizEquiv.symm (T₂ y)) = T₂ y :=
      f.toLeibnizEquiv.apply_symm_apply (T₂ y)
    have h2 : f.toLeibnizEquiv (f.toLeibnizEquiv.symm y) = y :=
      f.toLeibnizEquiv.apply_symm_apply y
    have h3 : T₂ (f.toLeibnizEquiv (f.toLeibnizEquiv.symm y)) =
        f.toLeibnizEquiv (T₁ (f.toLeibnizEquiv.symm y)) :=
      f.map_op' (f.toLeibnizEquiv.symm y)
    change f.toLeibnizEquiv (T₁ (f.toLeibnizEquiv.symm y)) =
      f.toLeibnizEquiv (f.toLeibnizEquiv.symm (T₂ y))
    rw [h1, ← h3, h2]

/-- Transitivity of isomorphisms of modified Rota–Baxter Leibniz algebras. -/
def trans (f : MRBLeibnizEquiv lam T₁ T₂) (g : MRBLeibnizEquiv lam T₂ T₃) :
    MRBLeibnizEquiv lam T₁ T₃ where
  toLeibnizEquiv := f.toLeibnizEquiv.trans g.toLeibnizEquiv
  map_op' x := by
    have hf : T₂ (f x) = f (T₁ x) := f.map_op x
    have hg : T₃ (g (f x)) = g (T₂ (f x)) := g.map_op (f x)
    exact hg.trans (congrArg g hf)

end Basic

end MRBLeibnizEquiv

end Morphisms

/-! ### Representations of modified Rota–Baxter Leibniz algebras -/

section Representations

/-- A representation of a modified Rota–Baxter Leibniz algebra `(𝔤, [·, ·], T)` of weight `lam`
on a Leibniz bimodule `(V, l_V, r_V)` consists of a `K`-linear endomorphism `TV : V →ₗ[K] V`
satisfying the two modified Rota–Baxter module identities. -/
class IsMRBLeibnizBimodule {K : Type u} {𝔤 : Type v} {V : Type w} [CommRing K]
    [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤] [AddCommGroup V] [Module K V]
    (lam : K) (T : 𝔤 →ₗ[K] 𝔤) (B : LeibnizBimodule K 𝔤 V) (TV : V →ₗ[K] V) : Prop where
  /-- Left action modified Rota–Baxter compatibility. -/
  lact_op (a : 𝔤) (v : V) :
    B.lact (T a) (TV v) = TV (B.lact (T a) v + B.lact a (TV v)) + lam • B.lact a v
  /-- Right action modified Rota–Baxter compatibility. -/
  ract_op (a : 𝔤) (v : V) :
    B.ract (TV v) (T a) = TV (B.ract (TV v) a + B.ract v (T a)) + lam • B.ract v a

/-- Adjoint representation `(𝔤, l_𝔤, r_𝔤, T)` of a modified Rota–Baxter Leibniz algebra
`(𝔤, [·, ·], T)` of weight `lam`. -/
instance adjoint_isMRBLeibnizBimodule {K : Type u} {𝔤 : Type v} [CommRing K]
    [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤]
    (lam : K) (T : 𝔤 →ₗ[K] 𝔤) [hT : IsModifiedRotaBaxterOp lam T] :
    IsMRBLeibnizBimodule lam T (LeibnizBimodule.adjoint K 𝔤) T where
  lact_op a v := by
    simp only [LeibnizBimodule.adjoint_lact_apply]
    rw [hT.map_lie_mrb a v, add_comm ⁅T a, v⁆ ⁅a, T v⁆]
  ract_op a v := by
    simp only [LeibnizBimodule.adjoint_ract_apply]
    rw [hT.map_lie_mrb v a, add_comm ⁅v, T a⁆ ⁅T v, a⁆]

end Representations

/-! ### Induced modified Rota–Baxter Leibniz algebra and representation (Section 3) -/

section InducedStructure

/-- Type synonym equipping `𝔤` with the induced bracket `[a, b]_T = [a, T b] + [T a, b]`
determined by a modified Rota–Baxter operator `T` of weight `lam`. -/
def InducedMRBLeibniz {K : Type u} {𝔤 : Type v} [CommRing K]
    [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤] (_lam : K) (_T : 𝔤 →ₗ[K] 𝔤) : Type v :=
  𝔤

namespace InducedMRBLeibniz

/-- Canonical equivalence between `𝔤` and `InducedMRBLeibniz lam T`. -/
def ofInduced {K : Type u} {𝔤 : Type v} [CommRing K]
    [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤]
    (lam : K) (T : 𝔤 →ₗ[K] 𝔤) : 𝔤 ≃ InducedMRBLeibniz lam T :=
  Equiv.refl 𝔤

/-- Definitional unfolding of `InducedMRBLeibniz.ofInduced`. -/
theorem ofInduced_def {K : Type u} {𝔤 : Type v} [CommRing K]
    [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤]
    (lam : K) (T : 𝔤 →ₗ[K] 𝔤) :
    ofInduced lam T = Equiv.refl 𝔤 := rfl

section Algebra

variable {K : Type u} {𝔤 : Type v} [CommRing K] [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤]
variable {lam : K} {T : 𝔤 →ₗ[K] 𝔤}

/-- Additive group structure on `InducedMRBLeibniz lam T` inherited from `𝔤`. -/
instance instAddCommGroup : AddCommGroup (InducedMRBLeibniz lam T) :=
  inferInstanceAs (AddCommGroup 𝔤)

/-- `K`-module structure on `InducedMRBLeibniz lam T` inherited from `𝔤`. -/
instance instModule : Module K (InducedMRBLeibniz lam T) :=
  inferInstanceAs (Module K 𝔤)

/-- `(ofInduced lam T).symm` preserves `0`. -/
@[simp, grind =] theorem symm_zero : (ofInduced lam T).symm 0 = 0 := rfl

/-- `(ofInduced lam T).symm` preserves addition. -/
@[simp, grind =] theorem symm_add (x y : InducedMRBLeibniz lam T) :
    (ofInduced lam T).symm (x + y) = (ofInduced lam T).symm x + (ofInduced lam T).symm y := rfl

/-- `(ofInduced lam T).symm` preserves scalar multiplication. -/
@[simp, grind =] theorem symm_smul (r : K) (x : InducedMRBLeibniz lam T) :
    (ofInduced lam T).symm (r • x) = r • (ofInduced lam T).symm x := rfl

/-- The induced bracket `[a, b]_T = [a, T b] + [T a, b]` on `InducedMRBLeibniz lam T`. -/
instance instBracket : Bracket (InducedMRBLeibniz lam T) (InducedMRBLeibniz lam T) where
  bracket x y := ofInduced lam T
    (⁅(ofInduced lam T).symm x, T ((ofInduced lam T).symm y)⁆ +
      ⁅T ((ofInduced lam T).symm x), (ofInduced lam T).symm y⁆)

/-- Evaluation of the induced bracket under `(ofInduced lam T).symm`. -/
@[simp, grind =] theorem symm_lie (x y : InducedMRBLeibniz lam T) :
    (ofInduced lam T).symm ⁅x, y⁆ =
      ⁅(ofInduced lam T).symm x, T ((ofInduced lam T).symm y)⁆ +
        ⁅T ((ofInduced lam T).symm x), (ofInduced lam T).symm y⁆ := rfl

/-- Theorem 3.1(a): when `T` is a modified Rota–Baxter operator of weight `lam`,
`(𝔤, [·, ·]_T)` is a left Leibniz ring. -/
instance instLeftLeibnizRing [hT : IsModifiedRotaBaxterOp lam T] :
    LeftLeibnizRing (InducedMRBLeibniz lam T) where
  add_lie x y z := (ofInduced lam T).symm.injective <| by
    rw [symm_lie, symm_add, symm_add, symm_lie, symm_lie]
    simp only [map_add, LeftLeibnizRing.add_lie]
    abel
  lie_add x y z := (ofInduced lam T).symm.injective <| by
    rw [symm_lie, symm_add, symm_add, symm_lie, symm_lie]
    simp only [map_add, LeftLeibnizRing.lie_add]
    abel
  leibniz_lie x y z := (ofInduced lam T).symm.injective <| by
    let a := (ofInduced lam T).symm x
    let b := (ofInduced lam T).symm y
    let c := (ofInduced lam T).symm z
    have hbc : T (⁅b, T c⁆ + ⁅T b, c⁆) = ⁅T b, T c⁆ - lam • ⁅b, c⁆ :=
      eq_sub_of_add_eq (hT.map_lie_mrb b c).symm
    have hab : T (⁅a, T b⁆ + ⁅T a, b⁆) = ⁅T a, T b⁆ - lam • ⁅a, b⁆ :=
      eq_sub_of_add_eq (hT.map_lie_mrb a b).symm
    have hac : T (⁅a, T c⁆ + ⁅T a, c⁆) = ⁅T a, T c⁆ - lam • ⁅a, c⁆ :=
      eq_sub_of_add_eq (hT.map_lie_mrb a c).symm
    change ⁅a, T (⁅b, T c⁆ + ⁅T b, c⁆)⁆ + ⁅T a, ⁅b, T c⁆ + ⁅T b, c⁆⁆ =
      (⁅⁅a, T b⁆ + ⁅T a, b⁆, T c⁆ + ⁅T (⁅a, T b⁆ + ⁅T a, b⁆), c⁆) +
        (⁅b, T (⁅a, T c⁆ + ⁅T a, c⁆)⁆ + ⁅T b, ⁅a, T c⁆ + ⁅T a, c⁆⁆)
    rw [hbc, hab, hac]
    simp only [LeftLeibnizRing.lie_sub, LeftLeibnizRing.sub_lie, LeftLeibnizRing.lie_add,
      LeftLeibnizRing.add_lie, LeftLeibnizAlgebra.lie_smul, LeftLeibnizAlgebra.smul_lie]
    rw [LeftLeibnizRing.leibniz_lie a (T b) (T c), LeftLeibnizRing.leibniz_lie (T a) b (T c),
      LeftLeibnizRing.leibniz_lie (T a) (T b) c, LeftLeibnizRing.leibniz_lie a b c]
    simp only [smul_add]
    abel

/-- Theorem 3.1(a): `(𝔤, [·, ·]_T)` is a left Leibniz `K`-algebra. -/
instance instLeftLeibnizAlgebra [IsModifiedRotaBaxterOp lam T] :
    LeftLeibnizAlgebra K (InducedMRBLeibniz lam T) where
  smul_lie r x y := (ofInduced lam T).symm.injective <| by
    simp only [symm_lie, symm_smul, map_smul, LeftLeibnizAlgebra.smul_lie, smul_add]
  lie_smul r x y := (ofInduced lam T).symm.injective <| by
    simp only [symm_lie, symm_smul, map_smul, LeftLeibnizAlgebra.lie_smul, smul_add]

variable (lam T) in
/-- The linear operator `T` transported to `InducedMRBLeibniz lam T`. -/
def inducedOp : InducedMRBLeibniz lam T →ₗ[K] InducedMRBLeibniz lam T := T

/-- Evaluating `inducedOp` under `(ofInduced lam T).symm` applies `T`. -/
@[simp, grind =] theorem symm_inducedOp (x : InducedMRBLeibniz lam T) :
    (ofInduced lam T).symm (inducedOp lam T x) = T ((ofInduced lam T).symm x) := rfl

/-- Theorem 3.1(b): `T` is a modified Rota–Baxter operator of weight `lam` on
`(𝔤, [·, ·]_T)`. -/
instance instIsModifiedRotaBaxterOp [hT : IsModifiedRotaBaxterOp lam T] :
    IsModifiedRotaBaxterOp lam (inducedOp lam T) where
  map_lie_mrb x y := (ofInduced lam T).symm.injective <| by
    let a := (ofInduced lam T).symm x
    let b := (ofInduced lam T).symm y
    simp only [symm_lie, symm_inducedOp, symm_add, symm_smul]
    change ⁅T a, T (T b)⁆ + ⁅T (T a), T b⁆ =
      T (⁅a, T (T b)⁆ + ⁅T a, T b⁆ + (⁅T a, T b⁆ + ⁅T (T a), b⁆)) +
        lam • (⁅a, T b⁆ + ⁅T a, b⁆)
    rw [hT.map_lie_mrb a (T b), hT.map_lie_mrb (T a) b]
    simp only [map_add, smul_add]
    abel

end Algebra

end InducedMRBLeibniz

/-- Theorem 3.2: given a representation `(V, l_V, r_V, T_V)` of a modified Rota–Baxter Leibniz
algebra `(𝔤, [·, ·], T)` of weight `lam`, the deformed actions
`l_V'(a, v) = l_V(T a, v) - T_V(l_V(a, v))` and `r_V'(v, a) = r_V(v, T a) - T_V(r_V(v, a))`
equip `V` with a Leibniz bimodule structure over `(𝔤, [·, ·]_T)`. -/
def inducedLeibnizBimodule {K : Type u} {𝔤 : Type v} {V : Type w} [CommRing K]
    [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤] [AddCommGroup V] [Module K V]
    (lam : K) (T : 𝔤 →ₗ[K] 𝔤) [hT : IsModifiedRotaBaxterOp lam T]
    (B : LeibnizBimodule K 𝔤 V) (TV : V →ₗ[K] V) [hTV : IsMRBLeibnizBimodule lam T B TV] :
    LeibnizBimodule K (InducedMRBLeibniz lam T) V where
  lact := LinearMap.mk₂ K
    (fun x v ↦
      B.lact (T ((InducedMRBLeibniz.ofInduced lam T).symm x)) v -
        TV (B.lact ((InducedMRBLeibniz.ofInduced lam T).symm x) v))
    (fun _ _ _ ↦ by
      simp only [InducedMRBLeibniz.symm_add, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by
      simp only [InducedMRBLeibniz.symm_smul, map_smul, LinearMap.smul_apply, smul_sub])
    (fun _ _ _ ↦ by simp only [map_add]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, smul_sub])
  ract := LinearMap.mk₂ K
    (fun v x ↦
      B.ract v (T ((InducedMRBLeibniz.ofInduced lam T).symm x)) -
        TV (B.ract v ((InducedMRBLeibniz.ofInduced lam T).symm x)))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_sub])
    (fun _ _ _ ↦ by
      simp only [InducedMRBLeibniz.symm_add, map_add]; abel)
    (fun _ _ _ ↦ by
      simp only [InducedMRBLeibniz.symm_smul, map_smul, smul_sub])
  lact_lact x y v := by
    simp only [LinearMap.mk₂_apply, InducedMRBLeibniz.symm_lie]
    generalize (InducedMRBLeibniz.ofInduced lam T).symm x = a
    generalize (InducedMRBLeibniz.ofInduced lam T).symm y = b
    have hTab : T (⁅a, T b⁆ + ⁅T a, b⁆) = ⁅T a, T b⁆ - lam • ⁅a, b⁆ :=
      eq_sub_of_add_eq (hT.map_lie_mrb a b).symm
    have h1 := hTV.lact_op a (B.lact b v)
    have h2 := hTV.lact_op b (B.lact a v)
    have hl1 := B.lact_lact (T a) (T b) v
    have hl2 := B.lact_lact (T a) b v
    have hl3 := B.lact_lact a (T b) v
    rw [hTab]
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply]
    rw [h1, h2, hl1, hl2, hl3, B.lact_lact a b v]
    simp only [map_add, smul_add]
    abel
  lact_ract x y v := by
    simp only [LinearMap.mk₂_apply, InducedMRBLeibniz.symm_lie]
    generalize (InducedMRBLeibniz.ofInduced lam T).symm x = a
    generalize (InducedMRBLeibniz.ofInduced lam T).symm y = b
    have hTab : T (⁅a, T b⁆ + ⁅T a, b⁆) = ⁅T a, T b⁆ - lam • ⁅a, b⁆ :=
      eq_sub_of_add_eq (hT.map_lie_mrb a b).symm
    have h1 := hTV.lact_op a (B.ract v b)
    have h2 := hTV.ract_op b (B.lact a v)
    have hlr1 := B.lact_ract (T a) (T b) v
    have hlr2 := B.lact_ract (T a) b v
    have hlr3 := B.lact_ract a (T b) v
    rw [hTab]
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply]
    rw [h1, h2, hlr1, hlr2, hlr3, B.lact_ract a b v]
    simp only [map_add, smul_add]
    abel
  ract_lie x y v := by
    simp only [LinearMap.mk₂_apply, InducedMRBLeibniz.symm_lie]
    generalize (InducedMRBLeibniz.ofInduced lam T).symm x = a
    generalize (InducedMRBLeibniz.ofInduced lam T).symm y = b
    have hTab : T (⁅a, T b⁆ + ⁅T a, b⁆) = ⁅T a, T b⁆ - lam • ⁅a, b⁆ :=
      eq_sub_of_add_eq (hT.map_lie_mrb a b).symm
    have h1 := hTV.ract_op b (B.ract v a)
    have h2 := hTV.lact_op a (B.ract v b)
    have hrl1 := B.ract_lie (T a) (T b) v
    have hrl2 := B.ract_lie (T a) b v
    have hrl3 := B.ract_lie a (T b) v
    rw [hTab]
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply]
    rw [h1, h2, hrl1, hrl2, hrl3, B.ract_lie a b v]
    simp only [map_add, smul_add]
    abel

/-- Evaluation formula for the left action of `inducedLeibnizBimodule`. -/
@[simp] theorem inducedLeibnizBimodule_lact_apply {K : Type u} {𝔤 : Type v} {V : Type w}
    [CommRing K] [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤] [AddCommGroup V] [Module K V]
    (lam : K) (T : 𝔤 →ₗ[K] 𝔤) [IsModifiedRotaBaxterOp lam T]
    (B : LeibnizBimodule K 𝔤 V) (TV : V →ₗ[K] V) [IsMRBLeibnizBimodule lam T B TV]
    (x : InducedMRBLeibniz lam T) (v : V) :
    (inducedLeibnizBimodule lam T B TV).lact x v =
      B.lact (T ((InducedMRBLeibniz.ofInduced lam T).symm x)) v -
        TV (B.lact ((InducedMRBLeibniz.ofInduced lam T).symm x) v) := rfl

/-- Evaluation formula for the right action of `inducedLeibnizBimodule`. -/
@[simp] theorem inducedLeibnizBimodule_ract_apply {K : Type u} {𝔤 : Type v} {V : Type w}
    [CommRing K] [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤] [AddCommGroup V] [Module K V]
    (lam : K) (T : 𝔤 →ₗ[K] 𝔤) [IsModifiedRotaBaxterOp lam T]
    (B : LeibnizBimodule K 𝔤 V) (TV : V →ₗ[K] V) [IsMRBLeibnizBimodule lam T B TV]
    (v : V) (x : InducedMRBLeibniz lam T) :
    (inducedLeibnizBimodule lam T B TV).ract v x =
      B.ract v (T ((InducedMRBLeibniz.ofInduced lam T).symm x)) -
        TV (B.ract v ((InducedMRBLeibniz.ofInduced lam T).symm x)) := rfl

/-- Theorem 3.2: `(V, l_V', r_V', T_V)` is a representation of the induced modified Rota–Baxter
Leibniz algebra `(𝔤, [·, ·]_T, T)` of weight `lam`. -/
instance inducedLeibnizBimodule_isMRBLeibnizBimodule {K : Type u} {𝔤 : Type v} {V : Type w}
    [CommRing K] [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤] [AddCommGroup V] [Module K V]
    (lam : K) (T : 𝔤 →ₗ[K] 𝔤) [IsModifiedRotaBaxterOp lam T]
    (B : LeibnizBimodule K 𝔤 V) (TV : V →ₗ[K] V) [hTV : IsMRBLeibnizBimodule lam T B TV] :
    IsMRBLeibnizBimodule lam (InducedMRBLeibniz.inducedOp lam T)
      (inducedLeibnizBimodule lam T B TV) TV where
  lact_op x v := by
    simp only [inducedLeibnizBimodule_lact_apply, InducedMRBLeibniz.symm_inducedOp]
    generalize (InducedMRBLeibniz.ofInduced lam T).symm x = a
    have h1 := hTV.lact_op (T a) v
    have h2 := hTV.lact_op a v
    calc
      B.lact (T (T a)) (TV v) - TV (B.lact (T a) (TV v)) =
          TV (B.lact (T (T a)) v + B.lact (T a) (TV v)) + lam • B.lact (T a) v -
            TV (TV (B.lact (T a) v + B.lact a (TV v)) + lam • B.lact a v) := by
        rw [h1, h2]
      _ = TV (B.lact (T (T a)) v - TV (B.lact (T a) v) +
            (B.lact (T a) (TV v) - TV (B.lact a (TV v)))) +
          lam • (B.lact (T a) v - TV (B.lact a v)) := by
        simp only [map_add, map_sub, map_smul, smul_sub]
        abel
  ract_op x v := by
    simp only [inducedLeibnizBimodule_ract_apply, InducedMRBLeibniz.symm_inducedOp]
    generalize (InducedMRBLeibniz.ofInduced lam T).symm x = a
    have h1 := hTV.ract_op (T a) v
    have h2 := hTV.ract_op a v
    calc
      B.ract (TV v) (T (T a)) - TV (B.ract (TV v) (T a)) =
          TV (B.ract (TV v) (T a) + B.ract v (T (T a))) + lam • B.ract v (T a) -
            TV (TV (B.ract (TV v) a + B.ract v (T a)) + lam • B.ract v a) := by
        rw [h1, h2]
      _ = TV (B.ract (TV v) (T a) - TV (B.ract (TV v) a) +
            (B.ract v (T (T a)) - TV (B.ract v (T a)))) +
          lam • (B.ract v (T a) - TV (B.ract v a)) := by
        simp only [map_add, map_sub, map_smul, smul_sub]
        abel

end InducedStructure

end Papers.arxiv_2211_07944
