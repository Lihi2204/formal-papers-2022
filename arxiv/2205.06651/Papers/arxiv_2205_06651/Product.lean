module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, "Univalent typoids",
   arXiv:2205.06651v1, https://arxiv.org/abs/2205.06651. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06651.Basic

/-!
# Product Typoids

This module formalizes the product construction on 1-typoids (setoids) and 2-typoids
from Iosif Petrakis, *Univalent typoids* (`arXiv:2205.06651v1`), together with the product
path conversions `eqPair` / `pairEq` and the canonical strict 1-associate on a product
typoid, all under standard Lean axioms in the Hofmann--Streicher groupoid model
(`CategoryTheory.groupoidProd`).

## Main declarations

- `Setoid₁.prod`: the product 1-typoid `𝒮₁ × 𝒮₂` on `A × B`.
- `prodT`, `prodUpsilon`, `prodUpsilon_prodT_fst`, `prodUpsilon_prodT_snd`,
  `prodUpsilon_prodT_fst_cong`, `prodUpsilon_prodT_snd_cong`: pairing and unpairing of
  product equivalences (Proposition 3.1).
- `Setoid₁.fstSetoidFun`, `Setoid₁.sndSetoidFun`: coordinate projections as setoid
  functions (Corollary 3.2).
- `Typoid.prod`: the product typoid `𝒜 × ℬ` on `A × B` (Proposition 3.3).
- `Typoid.fstTypoidFun`, `Typoid.sndTypoidFun`, `Typoid.fstTypoidFun_isStrict`,
  `Typoid.sndTypoidFun_isStrict`: coordinate projections as strict typoid functions
  (Corollary 3.4).
- `Typoid.prodT_eta_cong`: eta congruence `T(z, w, e₁, e₂) ≅ e` (Corollary 3.5).
- `Typoid.prodT_cong`: congruence of `T` in both arguments (Corollary 3.6).
- `eqPair`, `pairEq`: path pairing and unpairing on `A × B`, with identity, inversion,
  and composition laws.
- `Typoid.prodIdtoEqv`, `Typoid.prodIdtoEqv_isStrict`: strict 1-associate of `id_{A × B}`
  on `𝒜 × ℬ` built from strict 1-associates on `𝒜` and `ℬ` (Lemma 4.6).

## Source correspondence

- `main.tex` (`arXiv:2205.06651v1`), Section 3 (Propositions 3.1,
  3.3; Corollaries 3.2, 3.4--3.6) and Section 4 (`epair`, `paire`, Lemma 4.6).
-/

@[expose] public section

namespace Papers.arxiv_2205_06651

open CategoryTheory

universe u₁ v₁ w₁ w₁' u₂ v₂ w₂ w₂'

/-! ### Product 1-typoid and projections (Proposition 3.1, Corollary 3.2) -/

namespace Setoid₁

variable {A : Type u₁} [Groupoid.{v₁} A] {B : Type u₂} [Groupoid.{v₂} B]
variable (𝒮₁ : Setoid₁.{u₁, v₁, w₁} A) (𝒮₂ : Setoid₁.{u₂, v₂, w₂} B)

/-- The product 1-typoid (setoid) `𝒮₁ × 𝒮₂` on the product groupoid `A × B`, with
`(x, y) ≃_{𝒮₁ × 𝒮₂} (x', y') := (x ≃_{𝒮₁} x') × (y ≃_{𝒮₂} y')`. -/
@[implicit_reducible]
def prod : Setoid₁.{max u₁ u₂, max v₁ v₂, max w₁ w₂} (A × B) where
  eqvRel :=
    { obj := fun zw ↦ 𝒮₁.Rel zw.1.1 zw.2.1 × 𝒮₂.Rel zw.1.2 zw.2.2
      map := fun pq ↦
        TypeCat.ofHom fun e ↦
          (𝒮₁.transport pq.1.1 pq.2.1 e.1, 𝒮₂.transport pq.1.2 pq.2.2 e.2)
      map_id := fun _ ↦ by
        ext e
        · exact 𝒮₁.transport_id e.1
        · exact 𝒮₂.transport_id e.2
      map_comp := fun _ _ ↦ by
        ext e
        · exact 𝒮₁.transport_comp _ _ _ _ e.1
        · exact 𝒮₂.transport_comp _ _ _ _ e.2 }
  eqv z := (𝒮₁.eqv z.1, 𝒮₂.eqv z.2)
  eqv_nat p := Prod.ext (𝒮₁.transport_eqv p.1) (𝒮₂.transport_eqv p.2)
  comp e₁ e₂ := (𝒮₁.comp e₁.1 e₂.1, 𝒮₂.comp e₁.2 e₂.2)
  comp_nat p q r e₁ e₂ :=
    Prod.ext (𝒮₁.transport_comp_rel p.1 q.1 r.1 e₁.1 e₂.1)
      (𝒮₂.transport_comp_rel p.2 q.2 r.2 e₁.2 e₂.2)
  inv e := (𝒮₁.inv e.1, 𝒮₂.inv e.2)
  inv_nat p q e :=
    Prod.ext (𝒮₁.transport_inv p.1 q.1 e.1) (𝒮₂.transport_inv p.2 q.2 e.2)

/-- Simplification of the equivalence type on a product 1-typoid. -/
@[simp]
theorem prod_rel (z w : A × B) :
    (𝒮₁.prod 𝒮₂).Rel z w = (𝒮₁.Rel z.1 w.1 × 𝒮₂.Rel z.2 w.2) :=
  rfl

/-- Simplification of reflexivity on a product 1-typoid. -/
@[simp]
theorem prod_eqv (z : A × B) :
    (𝒮₁.prod 𝒮₂).eqv z = (𝒮₁.eqv z.1, 𝒮₂.eqv z.2) :=
  rfl

/-- Simplification of composition on a product 1-typoid. -/
@[simp]
theorem prod_comp {z w u : A × B} (e : (𝒮₁.prod 𝒮₂).Rel z w)
    (d : (𝒮₁.prod 𝒮₂).Rel w u) :
    (𝒮₁.prod 𝒮₂).comp e d = (𝒮₁.comp e.1 d.1, 𝒮₂.comp e.2 d.2) :=
  rfl

/-- Simplification of inversion on a product 1-typoid. -/
@[simp]
theorem prod_inv {z w : A × B} (e : (𝒮₁.prod 𝒮₂).Rel z w) :
    (𝒮₁.prod 𝒮₂).inv e = (𝒮₁.inv e.1, 𝒮₂.inv e.2) :=
  rfl

/-- Simplification of transport on a product 1-typoid. -/
@[simp]
theorem prod_transport {z z' w w' : A × B} (p : z ⟶ z') (q : w ⟶ w')
    (e : (𝒮₁.prod 𝒮₂).Rel z w) :
    (𝒮₁.prod 𝒮₂).transport p q e =
      (𝒮₁.transport p.1 q.1 e.1, 𝒮₂.transport p.2 q.2 e.2) :=
  rfl

end Setoid₁

section ProjMaps

variable {A : Type u₁} [Groupoid.{v₁} A] {B : Type u₂} [Groupoid.{v₂} B]
variable {𝒮₁ : Setoid₁.{u₁, v₁, w₁} A} {𝒮₂ : Setoid₁.{u₂, v₂, w₂} B}

/-- The pairing map `T(z, w, e₁, e₂) : z ≃_{𝒮₁ × 𝒮₂} w` on a product 1-typoid. -/
def prodT (z w : A × B) (e₁ : 𝒮₁.Rel z.1 w.1) (e₂ : 𝒮₂.Rel z.2 w.2) :
    (𝒮₁.prod 𝒮₂).Rel z w :=
  (e₁, e₂)

/-- Definitional characterization of `prodT`. -/
theorem prodT_def (z w : A × B) (e₁ : 𝒮₁.Rel z.1 w.1) (e₂ : 𝒮₂.Rel z.2 w.2) :
    prodT z w e₁ e₂ = (e₁, e₂) :=
  rfl

/-- The unpairing map `Υ(z, w, e) : (z.1 ≃_{𝒮₁} w.1) × (z.2 ≃_{𝒮₂} w.2)` on a product
1-typoid. -/
def prodUpsilon (z w : A × B) (e : (𝒮₁.prod 𝒮₂).Rel z w) :
    𝒮₁.Rel z.1 w.1 × 𝒮₂.Rel z.2 w.2 :=
  e

/-- Definitional characterization of `prodUpsilon`. -/
theorem prodUpsilon_def (z w : A × B) (e : (𝒮₁.prod 𝒮₂).Rel z w) :
    prodUpsilon z w e = e :=
  rfl

/-- First projection cancellation for `prodUpsilon` and `prodT` on setoids:
`(Υ(z, w, T(z, w, e₁, e₂))).1 = e₁`. -/
@[simp]
theorem prodUpsilon_prodT_fst (z w : A × B) (e₁ : 𝒮₁.Rel z.1 w.1)
    (e₂ : 𝒮₂.Rel z.2 w.2) :
    (prodUpsilon z w (prodT z w e₁ e₂)).1 = e₁ :=
  rfl

/-- Second projection cancellation for `prodUpsilon` and `prodT` on setoids:
`(Υ(z, w, T(z, w, e₁, e₂))).2 = e₂`. -/
@[simp]
theorem prodUpsilon_prodT_snd (z w : A × B) (e₁ : 𝒮₁.Rel z.1 w.1)
    (e₂ : 𝒮₂.Rel z.2 w.2) :
    (prodUpsilon z w (prodT z w e₁ e₂)).2 = e₂ :=
  rfl

/-- Eta identity for `prodT` and `prodUpsilon` on setoids:
`T(z, w, (Υ(z, w, e)).1, (Υ(z, w, e)).2) = e`. -/
@[simp]
theorem prodT_prodUpsilon (z w : A × B) (e : (𝒮₁.prod 𝒮₂).Rel z w) :
    prodT z w (prodUpsilon z w e).1 (prodUpsilon z w e).2 = e :=
  rfl

/-- First projection cancellation up to `≅_𝒜` for `prodUpsilon` and `prodT` on typoids:
`(Υ(z, w, T(z, w, e₁, e₂))).1 ≅_𝒜 e₁`. -/
def prodUpsilon_prodT_fst_cong (𝒜 : Typoid.{u₁, v₁, w₁, w₁'} A)
    (ℬ : Typoid.{u₂, v₂, w₂, w₂'} B) (z w : A × B)
    (e₁ : 𝒜.Rel z.1 w.1) (e₂ : ℬ.Rel z.2 w.2) :
    𝒜.Cong (prodUpsilon (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) z w
      (prodT (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) z w e₁ e₂)).1 e₁ :=
  𝒜.congRefl e₁

/-- Second projection cancellation up to `≅_ℬ` for `prodUpsilon` and `prodT` on typoids:
`(Υ(z, w, T(z, w, e₁, e₂))).2 ≅_ℬ e₂`. -/
def prodUpsilon_prodT_snd_cong (𝒜 : Typoid.{u₁, v₁, w₁, w₁'} A)
    (ℬ : Typoid.{u₂, v₂, w₂, w₂'} B) (z w : A × B)
    (e₁ : 𝒜.Rel z.1 w.1) (e₂ : ℬ.Rel z.2 w.2) :
    ℬ.Cong (prodUpsilon (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) z w
      (prodT (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) z w e₁ e₂)).2 e₂ :=
  ℬ.congRefl e₂

end ProjMaps

namespace Setoid₁

variable {A : Type u₁} [Groupoid.{v₁} A] {B : Type u₂} [Groupoid.{v₂} B]
variable (𝒮₁ : Setoid₁.{u₁, v₁, w₁} A) (𝒮₂ : Setoid₁.{u₂, v₂, w₂} B)

/-- The first projection `pr₁ : A × B ⥤ A` is a setoid function `𝒮₁ × 𝒮₂ → 𝒮₁` with
1-associate `Φ_{pr₁}(z, w, e) := (Υ(z, w, e)).1`. -/
def fstSetoidFun : SetoidFun (𝒮₁.prod 𝒮₂) 𝒮₁ (CategoryTheory.Prod.fst A B) where
  phi z w e := (prodUpsilon z w e).1
  phi_nat _ _ _ := rfl

/-- Evaluation of the 1-associate of `Setoid₁.fstSetoidFun`. -/
@[simp]
theorem fstSetoidFun_phi (z w : A × B) (e : (𝒮₁.prod 𝒮₂).Rel z w) :
    (𝒮₁.fstSetoidFun 𝒮₂).phi z w e = (prodUpsilon z w e).1 :=
  rfl

/-- The second projection `pr₂ : A × B ⥤ B` is a setoid function `𝒮₁ × 𝒮₂ → 𝒮₂` with
1-associate `Φ_{pr₂}(z, w, e) := (Υ(z, w, e)).2`. -/
def sndSetoidFun : SetoidFun (𝒮₁.prod 𝒮₂) 𝒮₂ (CategoryTheory.Prod.snd A B) where
  phi z w e := (prodUpsilon z w e).2
  phi_nat _ _ _ := rfl

/-- Evaluation of the 1-associate of `Setoid₁.sndSetoidFun`. -/
@[simp]
theorem sndSetoidFun_phi (z w : A × B) (e : (𝒮₁.prod 𝒮₂).Rel z w) :
    (𝒮₁.sndSetoidFun 𝒮₂).phi z w e = (prodUpsilon z w e).2 :=
  rfl

end Setoid₁

/-! ### Product typoid and corollaries (Proposition 3.3, Corollaries 3.4--3.6) -/

namespace Typoid

variable {A : Type u₁} [Groupoid.{v₁} A] {B : Type u₂} [Groupoid.{v₂} B]
variable (𝒜 : Typoid.{u₁, v₁, w₁, w₁'} A) (ℬ : Typoid.{u₂, v₂, w₂, w₂'} B)

/-- The product typoid `𝒜 × ℬ` on `A × B`, extending the product 1-typoid with pointwise
2-level equivalence `(e₁ ≅_𝒜 e₁') × (e₂ ≅_ℬ e₂')`. -/
@[implicit_reducible]
def prod : Typoid.{max u₁ u₂, max v₁ v₂, max w₁ w₂, max w₁' w₂'} (A × B) where
  eqvRel := (𝒜.toSetoid₁.prod ℬ.toSetoid₁).eqvRel
  eqv z := prodT (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) z z (𝒜.eqv z.1) (ℬ.eqv z.2)
  eqv_nat p := (𝒜.toSetoid₁.prod ℬ.toSetoid₁).eqv_nat p
  comp {z w u} e d :=
    prodT (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) z u
      (𝒜.comp (prodUpsilon (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) z w e).1
        (prodUpsilon (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) w u d).1)
      (ℬ.comp (prodUpsilon (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) z w e).2
        (prodUpsilon (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) w u d).2)
  comp_nat p q r e d := (𝒜.toSetoid₁.prod ℬ.toSetoid₁).comp_nat p q r e d
  inv {z w} e :=
    prodT (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) w z
      (𝒜.inv (prodUpsilon (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) z w e).1)
      (ℬ.inv (prodUpsilon (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) z w e).2)
  inv_nat p q e := (𝒜.toSetoid₁.prod ℬ.toSetoid₁).inv_nat p q e
  Cong {z w} e e' :=
    𝒜.Cong (prodUpsilon (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) z w e).1
        (prodUpsilon (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) z w e').1 ×
      ℬ.Cong (prodUpsilon (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) z w e).2
        (prodUpsilon (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) z w e').2
  congMap p q i := (𝒜.congMap p.1 q.1 i.1, ℬ.congMap p.2 q.2 i.2)
  congMap_id {z w e d} i := by
    have aux : ∀ {α₁ α₂ : Type w₁'} {β₁ β₂ : Type w₂'}
        (hα : α₁ = α₂) (hβ : β₁ = β₂) {a₁ : α₁} {a₂ : α₂} {b₁ : β₁} {b₂ : β₂},
        HEq a₁ a₂ → HEq b₁ b₂ → HEq (a₁, b₁) (a₂, b₂) := by
      intro α₁ α₂ β₁ β₂ hα hβ a₁ a₂ b₁ b₂ ha hb
      subst hα hβ
      cases eq_of_heq ha
      cases eq_of_heq hb
      rfl
    exact aux
      (congrArg₂ 𝒜.Cong (𝒜.toSetoid₁.transport_id e.1) (𝒜.toSetoid₁.transport_id d.1))
      (congrArg₂ ℬ.Cong (ℬ.toSetoid₁.transport_id e.2) (ℬ.toSetoid₁.transport_id d.2))
      (𝒜.congMap_id i.1) (ℬ.congMap_id i.2)
  congMap_comp {z z' z'' w w' w'' e d} p₁ p₂ q₁ q₂ i := by
    have aux : ∀ {α₁ α₂ : Type w₁'} {β₁ β₂ : Type w₂'}
        (hα : α₁ = α₂) (hβ : β₁ = β₂) {a₁ : α₁} {a₂ : α₂} {b₁ : β₁} {b₂ : β₂},
        HEq a₁ a₂ → HEq b₁ b₂ → HEq (a₁, b₁) (a₂, b₂) := by
      intro α₁ α₂ β₁ β₂ hα hβ a₁ a₂ b₁ b₂ ha hb
      subst hα hβ
      cases eq_of_heq ha
      cases eq_of_heq hb
      rfl
    exact aux
      (congrArg₂ 𝒜.Cong
        (𝒜.toSetoid₁.transport_comp p₁.1 p₂.1 q₁.1 q₂.1 e.1)
        (𝒜.toSetoid₁.transport_comp p₁.1 p₂.1 q₁.1 q₂.1 d.1))
      (congrArg₂ ℬ.Cong
        (ℬ.toSetoid₁.transport_comp p₁.2 p₂.2 q₁.2 q₂.2 e.2)
        (ℬ.toSetoid₁.transport_comp p₁.2 p₂.2 q₁.2 q₂.2 d.2))
      (𝒜.congMap_comp p₁.1 p₂.1 q₁.1 q₂.1 i.1)
      (ℬ.congMap_comp p₁.2 p₂.2 q₁.2 q₂.2 i.2)
  congRefl e := (𝒜.congRefl e.1, ℬ.congRefl e.2)
  congSymm i := (𝒜.congSymm i.1, ℬ.congSymm i.2)
  congTrans i j := (𝒜.congTrans i.1 j.1, ℬ.congTrans i.2 j.2)
  leftUnit e := (𝒜.leftUnit e.1, ℬ.leftUnit e.2)
  rightUnit e := (𝒜.rightUnit e.1, ℬ.rightUnit e.2)
  rightInv e := (𝒜.rightInv e.1, ℬ.rightInv e.2)
  leftInv e := (𝒜.leftInv e.1, ℬ.leftInv e.2)
  assoc e₁ e₂ e₃ := (𝒜.assoc e₁.1 e₂.1 e₃.1, ℬ.assoc e₁.2 e₂.2 e₃.2)
  compCong i j := (𝒜.compCong i.1 j.1, ℬ.compCong i.2 j.2)

/-- Simplification of the equivalence type on a product typoid. -/
@[simp]
theorem prod_rel (z w : A × B) :
    (𝒜.prod ℬ).Rel z w = (𝒜.Rel z.1 w.1 × ℬ.Rel z.2 w.2) :=
  rfl

/-- Simplification of reflexivity on a product typoid. -/
@[simp]
theorem prod_eqv (z : A × B) :
    (𝒜.prod ℬ).eqv z = (𝒜.eqv z.1, ℬ.eqv z.2) :=
  rfl

/-- Simplification of composition on a product typoid. -/
@[simp]
theorem prod_comp {z w u : A × B} (e : (𝒜.prod ℬ).Rel z w) (d : (𝒜.prod ℬ).Rel w u) :
    (𝒜.prod ℬ).comp e d = (𝒜.comp e.1 d.1, ℬ.comp e.2 d.2) :=
  rfl

/-- Simplification of inversion on a product typoid. -/
@[simp]
theorem prod_inv {z w : A × B} (e : (𝒜.prod ℬ).Rel z w) :
    (𝒜.prod ℬ).inv e = (𝒜.inv e.1, ℬ.inv e.2) :=
  rfl

/-- Simplification of 2-level congruence on a product typoid. -/
@[simp]
theorem prod_cong {z w : A × B} (e d : (𝒜.prod ℬ).Rel z w) :
    (𝒜.prod ℬ).Cong e d = (𝒜.Cong e.1 d.1 × ℬ.Cong e.2 d.2) :=
  rfl

/-- Simplification of transport on a product typoid. -/
@[simp]
theorem prod_transport {z z' w w' : A × B} (p : z ⟶ z') (q : w ⟶ w')
    (e : (𝒜.prod ℬ).Rel z w) :
    (𝒜.prod ℬ).transport p q e =
      (𝒜.transport p.1 q.1 e.1, ℬ.transport p.2 q.2 e.2) :=
  rfl

/-- Reflexivity on `𝒜 × ℬ` written via `prodT`: `eqv_z = T(z, z, eqv_{z.1}, eqv_{z.2})`. -/
theorem prod_eqv_eq_prodT (z : A × B) :
    (𝒜.prod ℬ).eqv z = prodT z z (𝒜.eqv z.1) (ℬ.eqv z.2) :=
  rfl

/-- Composition on `𝒜 × ℬ` written via `prodT` and `prodUpsilon`. -/
theorem prod_comp_eq_prodT {z w u : A × B}
    (e : (𝒜.prod ℬ).Rel z w) (d : (𝒜.prod ℬ).Rel w u) :
    (𝒜.prod ℬ).comp e d =
      prodT z u (𝒜.comp (prodUpsilon z w e).1 (prodUpsilon w u d).1)
        (ℬ.comp (prodUpsilon z w e).2 (prodUpsilon w u d).2) :=
  rfl

/-- Inversion on `𝒜 × ℬ` written via `prodT` and `prodUpsilon`. -/
theorem prod_inv_eq_prodT {z w : A × B} (e : (𝒜.prod ℬ).Rel z w) :
    (𝒜.prod ℬ).inv e =
      prodT w z (𝒜.inv (prodUpsilon z w e).1) (ℬ.inv (prodUpsilon z w e).2) :=
  rfl

/-- The first projection `pr₁ : A × B ⥤ A` is a typoid function `𝒜 × ℬ → 𝒜`. -/
def fstTypoidFun : TypoidFun (𝒜.prod ℬ) 𝒜 (CategoryTheory.Prod.fst A B) where
  toSetoidFun := 𝒜.toSetoid₁.fstSetoidFun ℬ.toSetoid₁
  phi₂ i := i.1
  mapEqv z := prodUpsilon_prodT_fst_cong 𝒜 ℬ z z (𝒜.eqv z.1) (ℬ.eqv z.2)
  mapComp {z w u} e d :=
    prodUpsilon_prodT_fst_cong 𝒜 ℬ z u
      (𝒜.comp (prodUpsilon z w e).1 (prodUpsilon w u d).1)
      (ℬ.comp (prodUpsilon z w e).2 (prodUpsilon w u d).2)

/-- Evaluation of the 1-associate of `Typoid.fstTypoidFun`. -/
@[simp]
theorem fstTypoidFun_phi (z w : A × B) (e : (𝒜.prod ℬ).Rel z w) :
    (𝒜.fstTypoidFun ℬ).phi z w e = (prodUpsilon z w e).1 :=
  rfl

/-- Evaluation of the 2-associate of `Typoid.fstTypoidFun`. -/
@[simp]
theorem fstTypoidFun_phi₂ {z w : A × B} {e d : (𝒜.prod ℬ).Rel z w}
    (i : (𝒜.prod ℬ).Cong e d) :
    (𝒜.fstTypoidFun ℬ).phi₂ i = i.1 :=
  rfl

/-- The first projection `Typoid.fstTypoidFun` is a strict typoid function. -/
theorem fstTypoidFun_isStrict : (𝒜.fstTypoidFun ℬ).IsStrict :=
  fun _ ↦ rfl

/-- The second projection `pr₂ : A × B ⥤ B` is a typoid function `𝒜 × ℬ → ℬ`. -/
def sndTypoidFun : TypoidFun (𝒜.prod ℬ) ℬ (CategoryTheory.Prod.snd A B) where
  toSetoidFun := 𝒜.toSetoid₁.sndSetoidFun ℬ.toSetoid₁
  phi₂ i := i.2
  mapEqv z := prodUpsilon_prodT_snd_cong 𝒜 ℬ z z (𝒜.eqv z.1) (ℬ.eqv z.2)
  mapComp {z w u} e d :=
    prodUpsilon_prodT_snd_cong 𝒜 ℬ z u
      (𝒜.comp (prodUpsilon z w e).1 (prodUpsilon w u d).1)
      (ℬ.comp (prodUpsilon z w e).2 (prodUpsilon w u d).2)

/-- Evaluation of the 1-associate of `Typoid.sndTypoidFun`. -/
@[simp]
theorem sndTypoidFun_phi (z w : A × B) (e : (𝒜.prod ℬ).Rel z w) :
    (𝒜.sndTypoidFun ℬ).phi z w e = (prodUpsilon z w e).2 :=
  rfl

/-- Evaluation of the 2-associate of `Typoid.sndTypoidFun`. -/
@[simp]
theorem sndTypoidFun_phi₂ {z w : A × B} {e d : (𝒜.prod ℬ).Rel z w}
    (i : (𝒜.prod ℬ).Cong e d) :
    (𝒜.sndTypoidFun ℬ).phi₂ i = i.2 :=
  rfl

/-- The second projection `Typoid.sndTypoidFun` is a strict typoid function. -/
theorem sndTypoidFun_isStrict : (𝒜.sndTypoidFun ℬ).IsStrict :=
  fun _ ↦ rfl

/-- Eta congruence for `prodT`: `T(z, w, e₁, e₂) ≅_{𝒜 × ℬ} e`. -/
def prodT_eta_cong (z w : A × B) (e : (𝒜.prod ℬ).Rel z w) :
    (𝒜.prod ℬ).Cong
      (prodT z w (prodUpsilon z w e).1 (prodUpsilon z w e).2) e :=
  (prodUpsilon_prodT_fst_cong 𝒜 ℬ z w (prodUpsilon z w e).1 (prodUpsilon z w e).2,
   prodUpsilon_prodT_snd_cong 𝒜 ℬ z w (prodUpsilon z w e).1 (prodUpsilon z w e).2)

/-- Congruence of `prodT` in both arguments: if `e₁ ≅_𝒜 d₁` and `e₂ ≅_ℬ d₂`, then
`T(z, w, e₁, e₂) ≅_{𝒜 × ℬ} T(z, w, d₁, d₂)`. -/
def prodT_cong {z w : A × B} {e₁ d₁ : 𝒜.Rel z.1 w.1} {e₂ d₂ : ℬ.Rel z.2 w.2}
    (i₁ : 𝒜.Cong e₁ d₁) (i₂ : ℬ.Cong e₂ d₂) :
    (𝒜.prod ℬ).Cong (prodT z w e₁ e₂) (prodT z w d₁ d₂) :=
  (i₁, i₂)

end Typoid

/-! ### Product path conversions and strict `idtoEqv` on `𝒜 × ℬ` (Lemma 4.6) -/

section ProdPaths

variable {A : Type u₁} [Groupoid.{v₁} A] {B : Type u₂} [Groupoid.{v₂} B]

/-- The path unpairing map `=pair` sending a path `p : z ⟶ w` in `A × B` to the pair of
component paths `(z.1 ⟶ w.1) × (z.2 ⟶ w.2)`. -/
def eqPair {z w : A × B} (p : z ⟶ w) : (z.1 ⟶ w.1) × (z.2 ⟶ w.2) :=
  (p.1, p.2)

/-- The path pairing map `pair=` sending a pair of component paths
`(z.1 ⟶ w.1) × (z.2 ⟶ w.2)` to a path `z ⟶ w` in `A × B`. -/
def pairEq {z w : A × B} (p : (z.1 ⟶ w.1) × (z.2 ⟶ w.2)) : z ⟶ w :=
  p

/-- `eqPair` sends the identity path to the pair of identity paths. -/
@[simp]
theorem eqPair_id (z : A × B) : eqPair (𝟙 z) = (𝟙 z.1, 𝟙 z.2) :=
  rfl

/-- `pairEq` sends the pair of identity paths to the identity path. -/
@[simp]
theorem pairEq_id (z : A × B) : pairEq (𝟙 z.1, 𝟙 z.2) = 𝟙 z :=
  rfl

/-- `pairEq` is a left inverse to `eqPair`. -/
@[simp]
theorem pairEq_eqPair {z w : A × B} (p : z ⟶ w) : pairEq (eqPair p) = p :=
  rfl

/-- `eqPair` is a left inverse to `pairEq`. -/
@[simp]
theorem eqPair_pairEq {z w : A × B} (p : (z.1 ⟶ w.1) × (z.2 ⟶ w.2)) :
    eqPair (pairEq p) = p :=
  rfl

/-- `eqPair` preserves path composition componentwise. -/
theorem eqPair_comp {z w u : A × B} (p : z ⟶ w) (q : w ⟶ u) :
    eqPair (p ≫ q) = ((eqPair p).1 ≫ (eqPair q).1, (eqPair p).2 ≫ (eqPair q).2) :=
  rfl

/-- `pairEq` preserves path composition componentwise. -/
@[simp]
theorem pairEq_comp {z w u : A × B} (p₁ : z.1 ⟶ w.1) (p₂ : z.2 ⟶ w.2)
    (q₁ : w.1 ⟶ u.1) (q₂ : w.2 ⟶ u.2) :
    pairEq (p₁ ≫ q₁, p₂ ≫ q₂) = pairEq (p₁, p₂) ≫ pairEq (q₁, q₂) :=
  rfl

/-- `eqPair` preserves path inversion componentwise. -/
theorem eqPair_inv {z w : A × B} (p : z ⟶ w) :
    eqPair (Groupoid.inv p) = (Groupoid.inv (eqPair p).1, Groupoid.inv (eqPair p).2) :=
  rfl

/-- `pairEq` preserves path inversion componentwise. -/
theorem pairEq_inv {z w : A × B} (p₁ : z.1 ⟶ w.1) (p₂ : z.2 ⟶ w.2) :
    pairEq (Groupoid.inv p₁, Groupoid.inv p₂) = Groupoid.inv (pairEq (p₁, p₂)) :=
  rfl

end ProdPaths

namespace Typoid

variable {A : Type u₁} [Groupoid.{v₁} A] {B : Type u₂} [Groupoid.{v₂} B]
variable (𝒜 : Typoid.{u₁, v₁, w₁, w₁'} A) (ℬ : Typoid.{u₂, v₂, w₂, w₂'} B)

/-- Given strict 1-associates `idtoEqvA` and `idtoEqvB` of `id_A` and `id_B`, constructs
the product typoid function `(𝒜 × ℬ)₀ → 𝒜 × ℬ` over `id_{A × B}` with
`Φ(z, w, p) := T(z, w, idtoEqvA(z.1, w.1, p₁), idtoEqvB(z.2, w.2, p₂))`. -/
def prodIdtoEqv
    (idtoEqvA : TypoidFun (Typoid.eq A) 𝒜 (𝟭 A)) (hA : idtoEqvA.IsStrict)
    (idtoEqvB : TypoidFun (Typoid.eq B) ℬ (𝟭 B)) (hB : idtoEqvB.IsStrict) :
    TypoidFun (Typoid.eq (A × B)) (𝒜.prod ℬ) (𝟭 (A × B)) where
  phi z w p :=
    prodT z w (idtoEqvA.phi z.1 w.1 (eqPair p).1) (idtoEqvB.phi z.2 w.2 (eqPair p).2)
  phi_nat {z z' w w'} r s p :=
    Prod.ext
      (idtoEqvA.phi_nat r.1 s.1 (eqPair p).1)
      (idtoEqvB.phi_nat r.2 s.2 (eqPair p).2)
  phi₂ {z w p q} i :=
    𝒜.prodT_cong ℬ
      (idtoEqvA.phi₂ ⟨congrArg (fun t ↦ (eqPair t).1) i.down⟩)
      (idtoEqvB.phi₂ ⟨congrArg (fun t ↦ (eqPair t).2) i.down⟩)
  mapEqv z := by
    have h :
        prodT (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) z z
            (idtoEqvA.phi z.1 z.1 (eqPair (𝟙 z)).1)
            (idtoEqvB.phi z.2 z.2 (eqPair (𝟙 z)).2) =
          (𝒜.prod ℬ).eqv z :=
      Prod.ext (hA z.1) (hB z.2)
    rw [eq_eqv, h]
    exact (𝒜.prod ℬ).congRefl _
  mapComp {z w u} p q :=
    𝒜.prodT_cong ℬ
      (idtoEqvA.mapComp (eqPair p).1 (eqPair q).1)
      (idtoEqvB.mapComp (eqPair p).2 (eqPair q).2)

/-- Evaluation of the 1-associate of `Typoid.prodIdtoEqv`. -/
@[simp]
theorem prodIdtoEqv_phi
    (idtoEqvA : TypoidFun (Typoid.eq A) 𝒜 (𝟭 A)) (hA : idtoEqvA.IsStrict)
    (idtoEqvB : TypoidFun (Typoid.eq B) ℬ (𝟭 B)) (hB : idtoEqvB.IsStrict)
    (z w : A × B) (p : z ⟶ w) :
    (Typoid.prodIdtoEqv 𝒜 ℬ idtoEqvA hA idtoEqvB hB).phi z w p =
      prodT z w (idtoEqvA.phi z.1 w.1 (eqPair p).1)
        (idtoEqvB.phi z.2 w.2 (eqPair p).2) :=
  rfl

/-- `Typoid.prodIdtoEqv` is a strict typoid function whenever `idtoEqvA` and `idtoEqvB`
are strict. -/
theorem prodIdtoEqv_isStrict
    (idtoEqvA : TypoidFun (Typoid.eq A) 𝒜 (𝟭 A)) (hA : idtoEqvA.IsStrict)
    (idtoEqvB : TypoidFun (Typoid.eq B) ℬ (𝟭 B)) (hB : idtoEqvB.IsStrict) :
    (Typoid.prodIdtoEqv 𝒜 ℬ idtoEqvA hA idtoEqvB hB).IsStrict :=
  fun z ↦ Prod.ext (hA z.1) (hB z.2)

/-- `Typoid.prodIdtoEqv` agrees pointwise on its 1-associate with `(𝒜.prod ℬ).idtoEqv`. -/
theorem prodIdtoEqv_phi_eq_idtoEqv
    (idtoEqvA : TypoidFun (Typoid.eq A) 𝒜 (𝟭 A)) (hA : idtoEqvA.IsStrict)
    (idtoEqvB : TypoidFun (Typoid.eq B) ℬ (𝟭 B)) (hB : idtoEqvB.IsStrict)
    (z w : A × B) (p : z ⟶ w) :
    (Typoid.prodIdtoEqv 𝒜 ℬ idtoEqvA hA idtoEqvB hB).phi z w p =
      (𝒜.prod ℬ).idtoEqv.phi z w p :=
  (𝒜.prod ℬ).strict_idtoEqv_phi_eq
    (Typoid.prodIdtoEqv 𝒜 ℬ idtoEqvA hA idtoEqvB hB)
    (Typoid.prodIdtoEqv_isStrict 𝒜 ℬ idtoEqvA hA idtoEqvB hB) z w p

end Typoid

end Papers.arxiv_2205_06651
