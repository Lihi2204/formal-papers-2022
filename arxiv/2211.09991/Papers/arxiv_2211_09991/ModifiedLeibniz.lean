module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizheng Li, Dingguo Wang, "Cohomology and
   Deformation theory of Modified Rota-Baxter Leibniz algebras", arXiv:2211.09991v1,
   https://arxiv.org/abs/2211.09991v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.Leibniz.Basic
public import PaperLib.Algebra.NonAssociative.Leibniz.Bimodule
public import PaperLib.Algebra.NonAssociative.Leibniz.Cohomology
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Modified Rota–Baxter Leibniz Algebras and Their Representations

This module formalizes Section 2 of Li and Wang (`arXiv:2211.09991`), introducing modified
Rota–Baxter operators of weight `λ` on left Leibniz algebras, morphisms and isomorphisms, the
correspondence with Rota–Baxter Leibniz algebras via `2T + λ id`, representations of modified
Rota–Baxter Leibniz algebras, semidirect products, and the induced twisted Leibniz algebra
structure `(L_K, [·, ·]_K, K)` and representation `(V, ρ_K^L, ρ_K^R, K_V)`.

## Main declarations

- `IsModifiedRotaBaxterOp`, `ModifiedRotaBaxterHom`, `ModifiedRotaBaxterEquiv`: modified
  Rota–Baxter operators of weight `wt` on a left Leibniz algebra and their morphisms.
- `IsRotaBaxterLeibnizOp`, `isModifiedRotaBaxterOp_two_mul_add_smul_id_iff`: Rota–Baxter
  operators of weight `wt` on a left Leibniz algebra and the equivalence with modified Rota–Baxter
  operators `2 • T + wt • id` of weight `-wt ^ 2` in characteristic zero.
- `ModifiedRotaBaxterRep`, `ModifiedRotaBaxterRep.regular`, `RotaBaxterRep`,
  `RotaBaxterRep.toModified`: representations of modified Rota–Baxter and Rota–Baxter Leibniz
  algebras and their correspondence.
- `ModifiedRotaBaxterRep.semidirectOp`,
  `ModifiedRotaBaxterRep.semidirect_isModifiedRotaBaxterOp`: semidirect product modified
  Rota–Baxter Leibniz algebra on `L × V`.
- `TwistedLeibniz`, `TwistedLeibniz.op`, `TwistedLeibniz.isModifiedRotaBaxterOp`,
  `ModifiedRotaBaxterRep.twisted`: induced twisted left Leibniz algebra `(L_K, [·, ·]_K, K)` and
  its representation `(V, ρ_K^L, ρ_K^R, K_V)`.

## Source correspondence

- Section 2, Definition 2.1: `IsModifiedRotaBaxterOp`.
- Section 2, Definition 2.3: `ModifiedRotaBaxterHom`, `ModifiedRotaBaxterEquiv`.
- Section 2, Lemma 2.4: `isModifiedRotaBaxterOp_two_mul_add_smul_id_iff`.
- Section 2, Definition 2.5: `ModifiedRotaBaxterRep`.
- Section 2, Example 2.6: `ModifiedRotaBaxterRep.regular`.
- Section 2, Definition 2.7 and Proposition 2.8: `RotaBaxterRep`, `RotaBaxterRep.toModified`.
- Section 2, Proposition 2.9: `ModifiedRotaBaxterRep.semidirect_isModifiedRotaBaxterOp`.
- Section 2, Proposition 2.10: `TwistedLeibniz`, `TwistedLeibniz.instLeftLeibnizRing`,
  `TwistedLeibniz.instLeftLeibnizAlgebra`, `TwistedLeibniz.isModifiedRotaBaxterOp`.
- Section 2, Theorem 2.11: `ModifiedRotaBaxterRep.twisted`.
-/

@[expose] public section

namespace Papers.arxiv_2211_09991

universe u v w u₁ v₁ w₁

/-! ### Modified Rota–Baxter Leibniz algebras and morphisms -/

section Operators

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- An `R`-linear endomorphism `K : L →ₗ[R] L` of a left Leibniz algebra `L` is a modified
Rota–Baxter operator of weight `wt : R` if
`⁅K x, K y⁆ = K (⁅K x, y⁆ + ⁅x, K y⁆) + wt • ⁅x, y⁆` for all `x, y : L`. -/
def IsModifiedRotaBaxterOp (wt : R) (K : L →ₗ[R] L) : Prop :=
  ∀ x y : L, ⁅K x, K y⁆ = K (⁅K x, y⁆ + ⁅x, K y⁆) + wt • ⁅x, y⁆

/-- Definitional equality unfolding `IsModifiedRotaBaxterOp`. -/
theorem isModifiedRotaBaxterOp_def (wt : R) (K : L →ₗ[R] L) :
    IsModifiedRotaBaxterOp wt K =
      ∀ x y : L, ⁅K x, K y⁆ = K (⁅K x, y⁆ + ⁅x, K y⁆) + wt • ⁅x, y⁆ :=
  rfl

/-- Characterization of `IsModifiedRotaBaxterOp wt K`. -/
@[simp, grind =] theorem isModifiedRotaBaxterOp_iff {wt : R} {K : L →ₗ[R] L} :
    IsModifiedRotaBaxterOp wt K ↔
      ∀ x y : L, ⁅K x, K y⁆ = K (⁅K x, y⁆ + ⁅x, K y⁆) + wt • ⁅x, y⁆ :=
  Iff.rfl

/-- An `R`-linear endomorphism `T : L →ₗ[R] L` of a left Leibniz algebra `L` is a Rota–Baxter
operator of weight `wt : R` if
`⁅T x, T y⁆ = T (⁅T x, y⁆ + ⁅x, T y⁆ + wt • ⁅x, y⁆)` for all `x, y : L`. -/
def IsRotaBaxterLeibnizOp (wt : R) (T : L →ₗ[R] L) : Prop :=
  ∀ x y : L, ⁅T x, T y⁆ = T (⁅T x, y⁆ + ⁅x, T y⁆ + wt • ⁅x, y⁆)

/-- Definitional equality unfolding `IsRotaBaxterLeibnizOp`. -/
theorem isRotaBaxterLeibnizOp_def (wt : R) (T : L →ₗ[R] L) :
    IsRotaBaxterLeibnizOp wt T =
      ∀ x y : L, ⁅T x, T y⁆ = T (⁅T x, y⁆ + ⁅x, T y⁆ + wt • ⁅x, y⁆) :=
  rfl

/-- Characterization of `IsRotaBaxterLeibnizOp wt T`. -/
@[simp, grind =] theorem isRotaBaxterLeibnizOp_iff {wt : R} {T : L →ₗ[R] L} :
    IsRotaBaxterLeibnizOp wt T ↔
      ∀ x y : L, ⁅T x, T y⁆ = T (⁅T x, y⁆ + ⁅x, T y⁆ + wt • ⁅x, y⁆) :=
  Iff.rfl

/-- Algebraic defect identity relating `2 • T + wt • id` to the Rota–Baxter operator `T` of
weight `wt`: the modified Rota–Baxter defect of `2 • T + wt • id` at weight `-wt ^ 2` equals `4`
times the Rota–Baxter defect of `T` at weight `wt`. -/
theorem two_mul_add_smul_id_defect (wt : R) (T : L →ₗ[R] L) (x y : L) :
    let K : L →ₗ[R] L := (2 : R) • T + wt • LinearMap.id
    ⁅K x, K y⁆ - (K (⁅K x, y⁆ + ⁅x, K y⁆) + (-wt ^ 2) • ⁅x, y⁆) =
      (4 : R) • (⁅T x, T y⁆ - T (⁅T x, y⁆ + ⁅x, T y⁆ + wt • ⁅x, y⁆)) := by
  dsimp only
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, LeftLeibnizAlgebra.smul_lie,
    LeftLeibnizAlgebra.lie_smul, map_add, map_smul]
  module

/-- If `T` is a Rota–Baxter operator of weight `wt` on `L`, then `2 • T + wt • id` is a modified
Rota–Baxter operator of weight `-wt ^ 2`. -/
theorem isModifiedRotaBaxterOp_two_mul_add_smul_id {wt : R} {T : L →ₗ[R] L}
    (hT : IsRotaBaxterLeibnizOp wt T) :
    IsModifiedRotaBaxterOp (-wt ^ 2) ((2 : R) • T + wt • LinearMap.id) := by
  intro x y
  have h := two_mul_add_smul_id_defect wt T x y
  dsimp only at h
  rw [hT x y, sub_self, smul_zero, sub_eq_zero] at h
  exact h

/-- Over a commutative domain of characteristic zero, `T` is a Rota–Baxter operator of weight
`wt` on `L` if and only if `2 • T + wt • id` is a modified Rota–Baxter operator of weight
`-wt ^ 2` (assuming `L` is torsion-free over `R`, e.g., a vector space over a field of
characteristic zero). -/
theorem isModifiedRotaBaxterOp_two_mul_add_smul_id_iff [IsDomain R] [CharZero R]
    [Module.IsTorsionFree R L] (wt : R) (T : L →ₗ[R] L) :
    IsModifiedRotaBaxterOp (-wt ^ 2) ((2 : R) • T + wt • LinearMap.id) ↔
      IsRotaBaxterLeibnizOp wt T := by
  refine ⟨fun hK x y ↦ ?_, isModifiedRotaBaxterOp_two_mul_add_smul_id⟩
  have h := two_mul_add_smul_id_defect wt T x y
  dsimp only at h
  rw [hK x y, sub_self] at h
  have h4 : (4 : R) ≠ 0 := by norm_num
  exact sub_eq_zero.mp ((smul_eq_zero_iff_right h4).mp h.symm)

end Operators

/-! ### Morphisms and equivalences of modified Rota–Baxter Leibniz algebras -/

section Morphisms

/-- A morphism of modified Rota–Baxter Leibniz algebras from `(L₁, K₁)` to `(L₂, K₂)` is a left
Leibniz algebra homomorphism `φ : LeibnizHom R L₁ L₂` commuting with the operators:
`φ ∘ K₁ = K₂ ∘ φ`. -/
@[ext]
structure ModifiedRotaBaxterHom (R : Type u) {L₁ : Type v} {L₂ : Type w} [CommRing R]
    [LeftLeibnizRing L₁] [LeftLeibnizAlgebra R L₁]
    [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂]
    (K₁ : L₁ →ₗ[R] L₁) (K₂ : L₂ →ₗ[R] L₂) extends LeibnizHom R L₁ L₂ where
  /-- Commutation of the homomorphism with the modified Rota–Baxter operators. -/
  map_op' : ∀ x : L₁, toFun (K₁ x) = K₂ (toFun x)

namespace ModifiedRotaBaxterHom

variable {R : Type u} {L₁ : Type v} {L₂ : Type w} {L₃ : Type w₁} [CommRing R]
variable [LeftLeibnizRing L₁] [LeftLeibnizAlgebra R L₁]
variable [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂]
variable [LeftLeibnizRing L₃] [LeftLeibnizAlgebra R L₃]
variable {K₁ : L₁ →ₗ[R] L₁} {K₂ : L₂ →ₗ[R] L₂} {K₃ : L₃ →ₗ[R] L₃}

instance instFunLike : FunLike (ModifiedRotaBaxterHom R K₁ K₂) L₁ L₂ where
  coe f := f.toFun
  coe_injective f g h := by
    cases f; cases g; congr
    exact LeibnizHom.ext (congrFun h)

/-- Underlying function equality for `ModifiedRotaBaxterHom`. -/
@[simp] theorem toFun_eq_coe (f : ModifiedRotaBaxterHom R K₁ K₂) : f.toFun = ⇑f := rfl

/-- Coercion to `LeibnizHom` preserves pointwise evaluation. -/
@[simp] theorem coe_toLeibnizHom (f : ModifiedRotaBaxterHom R K₁ K₂) :
    ⇑f.toLeibnizHom = f := rfl

/-- A morphism preserves left Leibniz brackets. -/
@[simp] theorem map_lie (f : ModifiedRotaBaxterHom R K₁ K₂) (x y : L₁) :
    f ⁅x, y⁆ = ⁅f x, f y⁆ :=
  f.toLeibnizHom.map_lie x y

/-- A morphism intertwines `K₁` and `K₂`. -/
@[simp] theorem map_op (f : ModifiedRotaBaxterHom R K₁ K₂) (x : L₁) :
    f (K₁ x) = K₂ (f x) :=
  f.map_op' x

/-- Identity morphism on `(L₁, K₁)`. -/
def id (K₁ : L₁ →ₗ[R] L₁) : ModifiedRotaBaxterHom R K₁ K₁ where
  toLeibnizHom := LeibnizHom.id
  map_op' _ := rfl

/-- Evaluation of `ModifiedRotaBaxterHom.id`. -/
@[simp] theorem id_apply (K₁ : L₁ →ₗ[R] L₁) (x : L₁) : id K₁ x = x := rfl

/-- Composition of morphisms of modified Rota–Baxter Leibniz algebras. -/
def comp (g : ModifiedRotaBaxterHom R K₂ K₃) (f : ModifiedRotaBaxterHom R K₁ K₂) :
    ModifiedRotaBaxterHom R K₁ K₃ where
  toLeibnizHom := g.toLeibnizHom.comp f.toLeibnizHom
  map_op' x := by
    change g (f (K₁ x)) = K₃ (g (f x))
    rw [f.map_op, g.map_op]

/-- Evaluation of `ModifiedRotaBaxterHom.comp`. -/
@[simp] theorem comp_apply (g : ModifiedRotaBaxterHom R K₂ K₃) (f : ModifiedRotaBaxterHom R K₁ K₂)
    (x : L₁) : g.comp f x = g (f x) := rfl

end ModifiedRotaBaxterHom

/-- An isomorphism of modified Rota–Baxter Leibniz algebras from `(L₁, K₁)` to `(L₂, K₂)` is a
`LeibnizEquiv R L₁ L₂` intertwining `K₁` and `K₂`. -/
@[ext]
structure ModifiedRotaBaxterEquiv (R : Type u) {L₁ : Type v} {L₂ : Type w} [CommRing R]
    [LeftLeibnizRing L₁] [LeftLeibnizAlgebra R L₁]
    [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂]
    (K₁ : L₁ →ₗ[R] L₁) (K₂ : L₂ →ₗ[R] L₂) extends LeibnizEquiv R L₁ L₂ where
  /-- Commutation of the equivalence with the modified Rota–Baxter operators. -/
  map_op' : ∀ x : L₁, toFun (K₁ x) = K₂ (toFun x)

namespace ModifiedRotaBaxterEquiv

variable {R : Type u} {L₁ : Type v} {L₂ : Type w} [CommRing R]
variable [LeftLeibnizRing L₁] [LeftLeibnizAlgebra R L₁]
variable [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂]
variable {K₁ : L₁ →ₗ[R] L₁} {K₂ : L₂ →ₗ[R] L₂}

instance instEquivLike : EquivLike (ModifiedRotaBaxterEquiv R K₁ K₂) L₁ L₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr
    exact LeibnizEquiv.ext (congrFun h₁)

/-- Underlying function equality for `ModifiedRotaBaxterEquiv`. -/
@[simp] theorem toFun_eq_coe (e : ModifiedRotaBaxterEquiv R K₁ K₂) : e.toFun = ⇑e := rfl

/-- Coercion to `LeibnizEquiv` preserves pointwise evaluation. -/
@[simp] theorem coe_toLeibnizEquiv (e : ModifiedRotaBaxterEquiv R K₁ K₂) :
    ⇑e.toLeibnizEquiv = e := rfl

/-- View a `ModifiedRotaBaxterEquiv` as a `ModifiedRotaBaxterHom`. -/
def toModifiedRotaBaxterHom (e : ModifiedRotaBaxterEquiv R K₁ K₂) :
    ModifiedRotaBaxterHom R K₁ K₂ where
  toLeibnizHom := e.toLeibnizEquiv.toLeibnizHom
  map_op' := e.map_op'

/-- Coercion of `toModifiedRotaBaxterHom` agrees with `⇑e`. -/
@[simp] theorem coe_toModifiedRotaBaxterHom (e : ModifiedRotaBaxterEquiv R K₁ K₂) :
    ⇑e.toModifiedRotaBaxterHom = e := rfl

/-- An equivalence preserves left Leibniz brackets. -/
@[simp] theorem map_lie (e : ModifiedRotaBaxterEquiv R K₁ K₂) (x y : L₁) :
    e ⁅x, y⁆ = ⁅e x, e y⁆ :=
  e.toLeibnizEquiv.map_lie x y

/-- An equivalence intertwines `K₁` and `K₂`. -/
@[simp] theorem map_op (e : ModifiedRotaBaxterEquiv R K₁ K₂) (x : L₁) :
    e (K₁ x) = K₂ (e x) :=
  e.map_op' x

/-- Identity equivalence on `(L₁, K₁)`. -/
def refl (K₁ : L₁ →ₗ[R] L₁) : ModifiedRotaBaxterEquiv R K₁ K₁ where
  toLeibnizEquiv := LeibnizEquiv.refl
  map_op' _ := rfl

/-- Evaluation of `ModifiedRotaBaxterEquiv.refl`. -/
@[simp] theorem refl_apply (K₁ : L₁ →ₗ[R] L₁) (x : L₁) : refl K₁ x = x := rfl

/-- Inverse equivalence of a `ModifiedRotaBaxterEquiv`. -/
def symm (e : ModifiedRotaBaxterEquiv R K₁ K₂) : ModifiedRotaBaxterEquiv R K₂ K₁ where
  toLeibnizEquiv := e.toLeibnizEquiv.symm
  map_op' y := e.toLeibnizEquiv.injective <| by
    have hy : e (e.toLeibnizEquiv.symm y) = y := e.toLeibnizEquiv.apply_symm_apply y
    have hKy : e (e.toLeibnizEquiv.symm (K₂ y)) = K₂ y :=
      e.toLeibnizEquiv.apply_symm_apply (K₂ y)
    change e (e.toLeibnizEquiv.symm (K₂ y)) = e (K₁ (e.toLeibnizEquiv.symm y))
    rw [hKy, e.map_op, hy]

/-- Left-inverse cancellation for `ModifiedRotaBaxterEquiv`. -/
@[simp] theorem symm_apply_apply (e : ModifiedRotaBaxterEquiv R K₁ K₂) (x : L₁) :
    e.symm (e x) = x :=
  e.toLeibnizEquiv.symm_apply_apply x

/-- Right-inverse cancellation for `ModifiedRotaBaxterEquiv`. -/
@[simp] theorem apply_symm_apply (e : ModifiedRotaBaxterEquiv R K₁ K₂) (y : L₂) :
    e (e.symm y) = y :=
  e.toLeibnizEquiv.apply_symm_apply y

end ModifiedRotaBaxterEquiv

end Morphisms

/-! ### Representations and semidirect products -/

section Representations

/-- A representation of a modified Rota–Baxter Leibniz algebra `(L, K)` of weight `wt : R`
consists of a `LeibnizBimodule R L V` together with an `R`-linear map `opV : V →ₗ[R] V`
satisfying the left and right modified Rota–Baxter compatibility identities. -/
@[ext]
structure ModifiedRotaBaxterRep (R : Type u) {L : Type v} (V : Type w) [CommRing R]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]
    (wt : R) (K : L →ₗ[R] L) extends LeibnizBimodule R L V where
  /-- Linear operator `K_V : V →ₗ[R] V` on the representation space. -/
  opV : V →ₗ[R] V
  /-- Left modified Rota–Baxter representation identity. -/
  lact_op : ∀ (x : L) (v : V),
    lact (K x) (opV v) = opV (lact (K x) v + lact x (opV v)) + wt • lact x v
  /-- Right modified Rota–Baxter representation identity. -/
  ract_op : ∀ (x : L) (v : V),
    ract (opV v) (K x) = opV (ract (opV v) x + ract v (K x)) + wt • ract v x

/-- A representation of a Rota–Baxter Leibniz algebra `(L, T)` of weight `wt : R` consists of a
`LeibnizBimodule R L V` together with an `R`-linear map `opV : V →ₗ[R] V` satisfying the left
and right Rota–Baxter module identities. -/
@[ext]
structure RotaBaxterRep (R : Type u) {L : Type v} (V : Type w) [CommRing R]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]
    (wt : R) (T : L →ₗ[R] L) extends LeibnizBimodule R L V where
  /-- Linear operator `T_V : V →ₗ[R] V` on the representation space. -/
  opV : V →ₗ[R] V
  /-- Left Rota–Baxter representation identity. -/
  lact_op : ∀ (x : L) (v : V),
    lact (T x) (opV v) = opV (lact (T x) v + lact x (opV v) + wt • lact x v)
  /-- Right Rota–Baxter representation identity. -/
  ract_op : ∀ (x : L) (v : V),
    ract (opV v) (T x) = opV (ract (opV v) x + ract v (T x) + wt • ract v x)

namespace ModifiedRotaBaxterRep

/-- Every modified Rota–Baxter Leibniz algebra `(L, K)` of weight `wt` is a representation of
itself via the adjoint Leibniz bimodule and `K` itself. -/
def regular (R : Type u) (L : Type v) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    {wt : R} {K : L →ₗ[R] L} (hK : IsModifiedRotaBaxterOp wt K) :
    ModifiedRotaBaxterRep R L wt K where
  toLeibnizBimodule := LeibnizBimodule.adjoint R L
  opV := K
  lact_op x y := hK x y
  ract_op x y := hK y x

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]

/-- The left action of the regular representation is the left Leibniz bracket. -/
@[simp] theorem regular_lact_apply {wt : R} {K : L →ₗ[R] L} (hK : IsModifiedRotaBaxterOp wt K)
    (x y : L) : (regular R L hK).lact x y = ⁅x, y⁆ := rfl

/-- The right action of the regular representation is the left Leibniz bracket. -/
@[simp] theorem regular_ract_apply {wt : R} {K : L →ₗ[R] L} (hK : IsModifiedRotaBaxterOp wt K)
    (x y : L) : (regular R L hK).ract x y = ⁅x, y⁆ := rfl

/-- The operator on the regular representation is `K`. -/
@[simp] theorem regular_opV {wt : R} {K : L →ₗ[R] L} (hK : IsModifiedRotaBaxterOp wt K) :
    (regular R L hK).opV = K := rfl

/-- Zero `2`-cocycle in `LinearMap.ker rep.toLeibnizBimodule.d2` for the semidirect product. -/
def semidirectZeroCocycle {wt : R} {K : L →ₗ[R] L} (rep : ModifiedRotaBaxterRep R V wt K) :
    LinearMap.ker rep.toLeibnizBimodule.d2 :=
  ⟨0, by simp⟩

/-- Direct-sum operator `K × rep.opV` on the semidirect product
`rep.toLeibnizBimodule.CocycleExt rep.semidirectZeroCocycle`. -/
def semidirectOp {wt : R} {K : L →ₗ[R] L} (rep : ModifiedRotaBaxterRep R V wt K) :
    rep.toLeibnizBimodule.CocycleExt rep.semidirectZeroCocycle →ₗ[R]
      rep.toLeibnizBimodule.CocycleExt rep.semidirectZeroCocycle where
  toFun u := (K u.1, rep.opV u.2)
  map_add' u v := Prod.ext (map_add K u.1 v.1) (map_add rep.opV u.2 v.2)
  map_smul' r u := Prod.ext (map_smul K r u.1) (map_smul rep.opV r u.2)

/-- Evaluation of `semidirectOp`. -/
@[simp] theorem semidirectOp_apply {wt : R} {K : L →ₗ[R] L} (rep : ModifiedRotaBaxterRep R V wt K)
    (u : rep.toLeibnizBimodule.CocycleExt rep.semidirectZeroCocycle) :
    rep.semidirectOp u = (K u.1, rep.opV u.2) := rfl

/-- Semidirect product: for a modified Rota–Baxter Leibniz algebra `(L, K)` of weight `wt` and a
representation `rep` on `V`, `K × rep.opV` is a modified Rota–Baxter operator of weight `wt` on
the semidirect product Leibniz algebra `L × V`. -/
theorem semidirect_isModifiedRotaBaxterOp {wt : R} {K : L →ₗ[R] L}
    (hK : IsModifiedRotaBaxterOp wt K) (rep : ModifiedRotaBaxterRep R V wt K) :
    IsModifiedRotaBaxterOp wt rep.semidirectOp := by
  intro a b
  apply Prod.ext
  · exact hK a.1 b.1
  · have hbr : ∀ u v : rep.toLeibnizBimodule.CocycleExt rep.semidirectZeroCocycle,
        (⁅u, v⁆).2 = rep.lact u.1 v.2 + rep.ract u.2 v.1 := fun _ _ ↦ add_zero _
    have h1 := rep.lact_op a.1 b.2
    have h2 := rep.ract_op b.1 a.2
    change (⁅rep.semidirectOp a, rep.semidirectOp b⁆).2 =
      rep.opV (⁅rep.semidirectOp a, b⁆.2 + ⁅a, rep.semidirectOp b⁆.2) + wt • ⁅a, b⁆.2
    rw [hbr, hbr, hbr, hbr, semidirectOp_apply, semidirectOp_apply, h1, h2]
    simp only [map_add, smul_add]
    abel_nf

end ModifiedRotaBaxterRep

namespace RotaBaxterRep

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]

/-- Every representation `(V, ρ^L, ρ^R, T_V)` of a Rota–Baxter Leibniz algebra `(L, T)` of weight
`wt` induces a representation `(V, ρ^L, ρ^R, 2 • T_V + wt • id)` of `(L, 2 • T + wt • id)` of
weight `-wt ^ 2`. -/
def toModified {wt : R} {T : L →ₗ[R] L} (rep : RotaBaxterRep R V wt T) :
    ModifiedRotaBaxterRep R V (-wt ^ 2) ((2 : R) • T + wt • LinearMap.id) where
  toLeibnizBimodule := rep.toLeibnizBimodule
  opV := (2 : R) • rep.opV + wt • LinearMap.id
  lact_op x v := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_add, map_smul, rep.lact_op x v]
    module
  ract_op x v := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_add, map_smul, rep.ract_op x v]
    module

end RotaBaxterRep

end Representations

/-! ### Twisted Leibniz algebra `(L_K, [·, ·]_K, K)` and induced representation -/

section Twisted

/-- Type synonym equipping `L` with the twisted bracket `⁅x, y⁆_K = ⁅K x, y⁆ + ⁅x, K y⁆`
determined by a modified Rota–Baxter operator `K : L →ₗ[R] L` of weight `wt`. -/
def TwistedLeibniz {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra R L] {wt : R} {K : L →ₗ[R] L}
    (_hK : IsModifiedRotaBaxterOp wt K) : Type v := L

namespace TwistedLeibniz

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
variable {wt : R} {K : L →ₗ[R] L} (hK : IsModifiedRotaBaxterOp wt K)

/-- Canonical equivalence from `L` to `TwistedLeibniz hK`. -/
def ofTwisted : L ≃ TwistedLeibniz hK := Equiv.refl L

/-- Canonical equivalence from `TwistedLeibniz hK` to `L`. -/
def toTwisted : TwistedLeibniz hK ≃ L := Equiv.refl L

instance instAddCommGroup : AddCommGroup (TwistedLeibniz hK) := inferInstanceAs (AddCommGroup L)

instance instModule : Module R (TwistedLeibniz hK) := inferInstanceAs (Module R L)

/-- Unwrapping `toTwisted hK (x + y)` in `L`. -/
@[simp] theorem toTwisted_add (x y : TwistedLeibniz hK) :
    toTwisted hK (x + y) = toTwisted hK x + toTwisted hK y := rfl

/-- Unwrapping `toTwisted hK (r • x)` in `L`. -/
@[simp] theorem toTwisted_smul (r : R) (x : TwistedLeibniz hK) :
    toTwisted hK (r • x) = r • toTwisted hK x := rfl

/-- The twisted bracket `⁅x, y⁆_K = ⁅K x, y⁆ + ⁅x, K y⁆` on `TwistedLeibniz hK`. -/
instance instBracket : Bracket (TwistedLeibniz hK) (TwistedLeibniz hK) where
  bracket x y := ofTwisted hK (⁅K (toTwisted hK x), toTwisted hK y⁆ +
    ⁅toTwisted hK x, K (toTwisted hK y)⁆)

/-- Definitional formula for the twisted bracket on `TwistedLeibniz hK`. -/
theorem bracket_def (x y : TwistedLeibniz hK) :
    ⁅x, y⁆ = ofTwisted hK (⁅K (toTwisted hK x), toTwisted hK y⁆ +
      ⁅toTwisted hK x, K (toTwisted hK y)⁆) :=
  rfl

/-- Unwrapping `toTwisted hK ⁅x, y⁆` in `L`. -/
@[simp] theorem toTwisted_bracket (x y : TwistedLeibniz hK) :
    toTwisted hK ⁅x, y⁆ = ⁅K (toTwisted hK x), toTwisted hK y⁆ +
      ⁅toTwisted hK x, K (toTwisted hK y)⁆ :=
  rfl

/-- Proposition 2.10 (i): `(L, [·, ·]_K)` is a left Leibniz ring whenever `K` is a modified
Rota–Baxter operator of weight `wt` on `L`. -/
instance instLeftLeibnizRing : LeftLeibnizRing (TwistedLeibniz hK) where
  add_lie x y z := by
    change ofTwisted hK (⁅K (toTwisted hK x + toTwisted hK y), toTwisted hK z⁆ +
        ⁅toTwisted hK x + toTwisted hK y, K (toTwisted hK z)⁆) =
      ofTwisted hK ((⁅K (toTwisted hK x), toTwisted hK z⁆ +
          ⁅toTwisted hK x, K (toTwisted hK z)⁆) +
        (⁅K (toTwisted hK y), toTwisted hK z⁆ + ⁅toTwisted hK y, K (toTwisted hK z)⁆))
    simp only [map_add, LeftLeibnizRing.add_lie]
    abel_nf
  lie_add x y z := by
    change ofTwisted hK (⁅K (toTwisted hK x), toTwisted hK y + toTwisted hK z⁆ +
        ⁅toTwisted hK x, K (toTwisted hK y + toTwisted hK z)⁆) =
      ofTwisted hK ((⁅K (toTwisted hK x), toTwisted hK y⁆ +
          ⁅toTwisted hK x, K (toTwisted hK y)⁆) +
        (⁅K (toTwisted hK x), toTwisted hK z⁆ + ⁅toTwisted hK x, K (toTwisted hK z)⁆))
    simp only [map_add, LeftLeibnizRing.lie_add]
    abel_nf
  leibniz_lie x y z := by
    change ofTwisted hK (⁅K (toTwisted hK x), ⁅K (toTwisted hK y), toTwisted hK z⁆ +
          ⁅toTwisted hK y, K (toTwisted hK z)⁆⁆ +
        ⁅toTwisted hK x, K (⁅K (toTwisted hK y), toTwisted hK z⁆ +
          ⁅toTwisted hK y, K (toTwisted hK z)⁆)⁆) =
      ofTwisted hK ((⁅K (⁅K (toTwisted hK x), toTwisted hK y⁆ +
            ⁅toTwisted hK x, K (toTwisted hK y)⁆), toTwisted hK z⁆ +
          ⁅⁅K (toTwisted hK x), toTwisted hK y⁆ + ⁅toTwisted hK x, K (toTwisted hK y)⁆,
            K (toTwisted hK z)⁆) +
        (⁅K (toTwisted hK y), ⁅K (toTwisted hK x), toTwisted hK z⁆ +
            ⁅toTwisted hK x, K (toTwisted hK z)⁆⁆ +
          ⁅toTwisted hK y, K (⁅K (toTwisted hK x), toTwisted hK z⁆ +
            ⁅toTwisted hK x, K (toTwisted hK z)⁆)⁆))
    have hyz : K (⁅K (toTwisted hK y), toTwisted hK z⁆ + ⁅toTwisted hK y, K (toTwisted hK z)⁆) =
        ⁅K (toTwisted hK y), K (toTwisted hK z)⁆ - wt • ⁅toTwisted hK y, toTwisted hK z⁆ :=
      eq_sub_of_add_eq (hK (toTwisted hK y) (toTwisted hK z)).symm
    have hxz : K (⁅K (toTwisted hK x), toTwisted hK z⁆ + ⁅toTwisted hK x, K (toTwisted hK z)⁆) =
        ⁅K (toTwisted hK x), K (toTwisted hK z)⁆ - wt • ⁅toTwisted hK x, toTwisted hK z⁆ :=
      eq_sub_of_add_eq (hK (toTwisted hK x) (toTwisted hK z)).symm
    have hxy : K (⁅K (toTwisted hK x), toTwisted hK y⁆ + ⁅toTwisted hK x, K (toTwisted hK y)⁆) =
        ⁅K (toTwisted hK x), K (toTwisted hK y)⁆ - wt • ⁅toTwisted hK x, toTwisted hK y⁆ :=
      eq_sub_of_add_eq (hK (toTwisted hK x) (toTwisted hK y)).symm
    have l1 := leibniz_lie (K (toTwisted hK x)) (K (toTwisted hK y)) (toTwisted hK z)
    have l2 := leibniz_lie (K (toTwisted hK x)) (toTwisted hK y) (K (toTwisted hK z))
    have l3 := leibniz_lie (toTwisted hK x) (K (toTwisted hK y)) (K (toTwisted hK z))
    have l4 := leibniz_lie (toTwisted hK x) (toTwisted hK y) (toTwisted hK z)
    rw [hyz, hxz, hxy]
    simp only [LeftLeibnizRing.lie_add, LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_sub,
      LeftLeibnizRing.sub_lie, LeftLeibnizAlgebra.lie_smul, LeftLeibnizAlgebra.smul_lie]
    rw [l1, l2, l3, l4]
    simp only [smul_add]
    abel_nf

/-- Proposition 2.10 (i): `(L, [·, ·]_K)` is a left Leibniz `R`-algebra whenever `K` is a modified
Rota–Baxter operator of weight `wt` on `L`. -/
instance instLeftLeibnizAlgebra : LeftLeibnizAlgebra R (TwistedLeibniz hK) where
  smul_lie r x y := by
    change ofTwisted hK (⁅K (r • toTwisted hK x), toTwisted hK y⁆ +
        ⁅r • toTwisted hK x, K (toTwisted hK y)⁆) =
      ofTwisted hK (r • (⁅K (toTwisted hK x), toTwisted hK y⁆ +
        ⁅toTwisted hK x, K (toTwisted hK y)⁆))
    simp only [map_smul, LeftLeibnizAlgebra.smul_lie, smul_add]
  lie_smul r x y := by
    change ofTwisted hK (⁅K (toTwisted hK x), r • toTwisted hK y⁆ +
        ⁅toTwisted hK x, K (r • toTwisted hK y)⁆) =
      ofTwisted hK (r • (⁅K (toTwisted hK x), toTwisted hK y⁆ +
        ⁅toTwisted hK x, K (toTwisted hK y)⁆))
    simp only [map_smul, LeftLeibnizAlgebra.lie_smul, smul_add]

/-- View `K : L →ₗ[R] L` as an `R`-linear endomorphism of `TwistedLeibniz hK`. -/
def op : TwistedLeibniz hK →ₗ[R] TwistedLeibniz hK where
  toFun x := ofTwisted hK (K (toTwisted hK x))
  map_add' x y := map_add K (toTwisted hK x) (toTwisted hK y)
  map_smul' r x := map_smul K r (toTwisted hK x)

/-- Evaluation of `TwistedLeibniz.op`. -/
@[simp] theorem op_apply (x : TwistedLeibniz hK) :
    op hK x = ofTwisted hK (K (toTwisted hK x)) :=
  rfl

/-- Proposition 2.10 (ii): `(L_K, [·, ·]_K, K)` is again a modified Rota–Baxter Leibniz algebra
of weight `wt`. -/
theorem isModifiedRotaBaxterOp : IsModifiedRotaBaxterOp wt (op hK) := by
  intro x y
  let x' := toTwisted hK x; let y' := toTwisted hK y
  change ofTwisted hK (⁅K (K x'), K y'⁆ + ⁅K x', K (K y')⁆) =
    ofTwisted hK (K ((⁅K (K x'), y'⁆ + ⁅K x', K y'⁆) + (⁅K x', K y'⁆ + ⁅x', K (K y')⁆)) +
      wt • (⁅K x', y'⁆ + ⁅x', K y'⁆))
  rw [hK (K x') y', hK x' (K y')]
  simp only [map_add, smul_add]
  abel_nf

end TwistedLeibniz

namespace ModifiedRotaBaxterRep

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]

/-- Theorem 2.11: Given a representation `(V, ρ^L, ρ^R, K_V)` of a modified Rota–Baxter Leibniz
algebra `(L, K)` of weight `wt`, the twisted actions
`ρ_K^L(x) v = ρ^L(K x) v - K_V (ρ^L(x) v)` and `ρ_K^R(x) v = ρ^R(K x) v - K_V (ρ^R(x) v)`
endow `(V, ρ_K^L, ρ_K^R, K_V)` with the structure of a representation of `(L_K, [·, ·]_K, K)` of
weight `wt`. -/
def twisted {wt : R} {K : L →ₗ[R] L} (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) :
    ModifiedRotaBaxterRep R (L := TwistedLeibniz hK) V wt (TwistedLeibniz.op hK) where
  lact :=
    { toFun := fun x ↦ rep.lact (K (TwistedLeibniz.toTwisted hK x)) -
        rep.opV.comp (rep.lact (TwistedLeibniz.toTwisted hK x))
      map_add' := fun x y ↦ LinearMap.ext fun v ↦ by
        simp only [TwistedLeibniz.toTwisted_add, map_add, LinearMap.sub_apply,
          LinearMap.comp_apply, LinearMap.add_apply]
        abel_nf
      map_smul' := fun r x ↦ LinearMap.ext fun v ↦ by
        simp only [TwistedLeibniz.toTwisted_smul, map_smul, LinearMap.sub_apply,
          LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply, smul_sub] }
  ract :=
    LinearMap.flip
      { toFun := fun x ↦ rep.ract.flip (K (TwistedLeibniz.toTwisted hK x)) -
          rep.opV.comp (rep.ract.flip (TwistedLeibniz.toTwisted hK x))
        map_add' := fun x y ↦ LinearMap.ext fun v ↦ by
          simp only [TwistedLeibniz.toTwisted_add, map_add, LinearMap.sub_apply,
            LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.add_apply]
          abel_nf
        map_smul' := fun r x ↦ LinearMap.ext fun v ↦ by
          simp only [TwistedLeibniz.toTwisted_smul, map_smul, LinearMap.sub_apply,
            LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.smul_apply,
            RingHom.id_apply, smul_sub] }
  lact_lact x y v := by
    let x' := TwistedLeibniz.toTwisted hK x; let y' := TwistedLeibniz.toTwisted hK y
    change rep.lact (K x') (rep.lact (K y') v - rep.opV (rep.lact y' v)) -
        rep.opV (rep.lact x' (rep.lact (K y') v - rep.opV (rep.lact y' v))) =
      (rep.lact (K (⁅K x', y'⁆ + ⁅x', K y'⁆)) v -
          rep.opV (rep.lact (⁅K x', y'⁆ + ⁅x', K y'⁆) v)) +
        (rep.lact (K y') (rep.lact (K x') v - rep.opV (rep.lact x' v)) -
          rep.opV (rep.lact y' (rep.lact (K x') v - rep.opV (rep.lact x' v))))
    have hKxy : K (⁅K x', y'⁆ + ⁅x', K y'⁆) = ⁅K x', K y'⁆ - wt • ⁅x', y'⁆ :=
      eq_sub_of_add_eq (hK x' y').symm
    rw [hKxy]
    have h1 := rep.lact_op x' (rep.lact y' v)
    have h2 := rep.lact_op y' (rep.lact x' v)
    have h3 := rep.lact_lact (K x') (K y') v
    have h4 := rep.lact_lact (K x') y' v
    have h5 := rep.lact_lact x' (K y') v
    have h6 := rep.lact_lact x' y' v
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply] at h1 h2 h3 h4 h5 h6 ⊢
    rw [h1, h3, h4, h5]
    simp only [map_add]
    rw [h2, h6]
    simp only [smul_add]
    abel_nf
  lact_ract x y v := by
    let x' := TwistedLeibniz.toTwisted hK x; let y' := TwistedLeibniz.toTwisted hK y
    change rep.lact (K x') (rep.ract v (K y') - rep.opV (rep.ract v y')) -
        rep.opV (rep.lact x' (rep.ract v (K y') - rep.opV (rep.ract v y'))) =
      (rep.ract (rep.lact (K x') v - rep.opV (rep.lact x' v)) (K y') -
          rep.opV (rep.ract (rep.lact (K x') v - rep.opV (rep.lact x' v)) y')) +
        (rep.ract v (K (⁅K x', y'⁆ + ⁅x', K y'⁆)) -
          rep.opV (rep.ract v (⁅K x', y'⁆ + ⁅x', K y'⁆)))
    have hKxy : K (⁅K x', y'⁆ + ⁅x', K y'⁆) = ⁅K x', K y'⁆ - wt • ⁅x', y'⁆ :=
      eq_sub_of_add_eq (hK x' y').symm
    rw [hKxy]
    have h1 := rep.lact_op x' (rep.ract v y')
    have h2 := rep.ract_op y' (rep.lact x' v)
    have h3 := rep.lact_ract (K x') (K y') v
    have h4 := rep.lact_ract (K x') y' v
    have h5 := rep.lact_ract x' (K y') v
    have h6 := rep.lact_ract x' y' v
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply] at h1 h2 h3 h4 h5 h6 ⊢
    rw [h1, h3, h4, h5]
    simp only [map_add]
    rw [h2, h6]
    simp only [smul_add]
    abel_nf
  ract_lie x y v := by
    let x' := TwistedLeibniz.toTwisted hK x; let y' := TwistedLeibniz.toTwisted hK y
    change rep.ract v (K (⁅K x', y'⁆ + ⁅x', K y'⁆)) -
        rep.opV (rep.ract v (⁅K x', y'⁆ + ⁅x', K y'⁆)) =
      (rep.ract (rep.ract v (K x') - rep.opV (rep.ract v x')) (K y') -
          rep.opV (rep.ract (rep.ract v (K x') - rep.opV (rep.ract v x')) y')) +
        (rep.lact (K x') (rep.ract v (K y') - rep.opV (rep.ract v y')) -
          rep.opV (rep.lact x' (rep.ract v (K y') - rep.opV (rep.ract v y'))))
    have hKxy : K (⁅K x', y'⁆ + ⁅x', K y'⁆) = ⁅K x', K y'⁆ - wt • ⁅x', y'⁆ :=
      eq_sub_of_add_eq (hK x' y').symm
    rw [hKxy]
    have h1 := rep.ract_op y' (rep.ract v x')
    have h2 := rep.lact_op x' (rep.ract v y')
    have h3 := rep.ract_lie (K x') (K y') v
    have h4 := rep.ract_lie (K x') y' v
    have h5 := rep.ract_lie x' (K y') v
    have h6 := rep.ract_lie x' y' v
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply] at h1 h2 h3 h4 h5 h6 ⊢
    rw [h1, h3, h4, h5]
    simp only [map_add]
    rw [h2, h6]
    simp only [smul_add]
    abel_nf
  opV := rep.opV
  lact_op x v := by
    let x' := TwistedLeibniz.toTwisted hK x
    change rep.lact (K (K x')) (rep.opV v) - rep.opV (rep.lact (K x') (rep.opV v)) =
      rep.opV ((rep.lact (K (K x')) v - rep.opV (rep.lact (K x') v)) +
        (rep.lact (K x') (rep.opV v) - rep.opV (rep.lact x' (rep.opV v)))) +
      wt • (rep.lact (K x') v - rep.opV (rep.lact x' v))
    rw [rep.lact_op (K x') v, rep.lact_op x' v]
    simp only [map_add, map_sub, map_smul, smul_sub]
    abel_nf
  ract_op x v := by
    let x' := TwistedLeibniz.toTwisted hK x
    change rep.ract (rep.opV v) (K (K x')) - rep.opV (rep.ract (rep.opV v) (K x')) =
      rep.opV ((rep.ract (rep.opV v) (K x') - rep.opV (rep.ract (rep.opV v) x')) +
        (rep.ract v (K (K x')) - rep.opV (rep.ract v (K x')))) +
      wt • (rep.ract v (K x') - rep.opV (rep.ract v x'))
    rw [rep.ract_op (K x') v, rep.ract_op x' v]
    simp only [map_add, map_sub, map_smul, smul_sub]
    abel_nf

/-- Evaluation formula for the twisted left action `ρ_K^L`. -/
@[simp] theorem twisted_lact_apply {wt : R} {K : L →ₗ[R] L} (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) (x : TwistedLeibniz hK) (v : V) :
    (rep.twisted hK).lact x v =
      rep.lact (K (TwistedLeibniz.toTwisted hK x)) v -
        rep.opV (rep.lact (TwistedLeibniz.toTwisted hK x) v) :=
  rfl

/-- Evaluation formula for the twisted right action `ρ_K^R`. -/
@[simp] theorem twisted_ract_apply {wt : R} {K : L →ₗ[R] L} (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) (v : V) (x : TwistedLeibniz hK) :
    (rep.twisted hK).ract v x =
      rep.ract v (K (TwistedLeibniz.toTwisted hK x)) -
        rep.opV (rep.ract v (TwistedLeibniz.toTwisted hK x)) :=
  rfl

/-- The representation operator on `rep.twisted hK` is `rep.opV`. -/
@[simp] theorem twisted_opV {wt : R} {K : L →ₗ[R] L} (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) :
    (rep.twisted hK).opV = rep.opV :=
  rfl

end ModifiedRotaBaxterRep

end Twisted

end Papers.arxiv_2211_09991
