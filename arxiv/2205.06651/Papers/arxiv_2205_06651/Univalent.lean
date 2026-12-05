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
# Univalent Typoids

This module formalizes the core theory of univalent typoids from Section 4 ("Univalent typoids")
of Iosif Petrakis, *Univalent typoids* (`arXiv:2205.06651v1`), inside the Hofmann--Streicher
groupoid model (`CategoryTheory.Groupoid`).

A typoid `𝒜` on a groupoid `A` is *univalent* when a strict 1-associate `IdtoEqv_𝒜` of
`id_A : 𝒜₀ → 𝒜` admits a 2-respecting quasi-inverse `Ua_𝒜 : (x ≃_𝒜 y) → (x ⟶ y)` satisfying
`Ua_𝒜(IdtoEqv_𝒜(p)) = p` and `IdtoEqv_𝒜(Ua_𝒜(e)) ≅_𝒜 e`.

## Main declarations

- `IsUnivalent`, `IsUnivalent.IsStrict`: univalent and strictly univalent typoids
  (Definition 4.1).
- `IsUnivalent.idtoEqv_phi_eq`, `IsUnivalent.ua_nat`: agreement of `IdtoEqv_𝒜` with the
  canonical `Typoid.idtoEqv` and naturality of `Ua_𝒜` with respect to groupoid paths.
- `Typoid.eqIsUnivalent`, `Typoid.eqIsUnivalent_isStrict`: the equality typoid `𝒜₀` is strictly
  univalent.
- `IsUnivalent.ua_eqv`, `IsUnivalent.ua_comp`, `IsUnivalent.uaTypoidFun`: for a univalent
  typoid `𝒜`, `id_A : 𝒜 → 𝒜₀` is a typoid function with associates `Ua_𝒜` and `Ua_𝒜²`
  (Proposition 4.2).
- `IsUnivalent.typoidFunOfFunctorWith`, `IsUnivalent.typoidFunOfFunctor`,
  `IsUnivalent.typoidFunOfFunctorWith_isStrict`, `IsUnivalent.typoidFunOfFunctor_isStrict`:
  every functor out of a univalent typoid is a typoid function, and strictly so when the domain
  is strictly univalent (Theorem 4.3).
- `IsUnivalent.ua_phi_idtoEqv`: commutativity of `Ua_ℬ ∘ Φ_f ∘ IdtoEqv_𝒜 = ap_f` when `ℬ` is
  univalent (Proposition 4.4).
- `IsUnivalent.ua_phi_eq_map_ua`, `IsUnivalent.ua_typoidFunOfFunctor_eq_map_ua`: commutativity
  of `Ua_ℬ ∘ Φ_f = ap_f ∘ Ua_𝒜` when both `𝒜` and `ℬ` are univalent (Corollary 4.5).

## Source correspondence

- `main.tex` (`arXiv:2205.06651v1`), Section 4 (first half):
  Definition 4.1, the equality typoid example, Propositions 4.2, 4.4, Theorem 4.3, Corollary 4.5.
-/

@[expose] public section

namespace Papers.arxiv_2205_06651

open CategoryTheory

universe u v w w' u₁ v₁ w₁ w₁' u₂ v₂ w₂ w₂'

/-- A univalence structure on a typoid `𝒜` over a groupoid `A`, corresponding to Definition 4.1 of
`arXiv:2205.06651v1`. It equips `𝒜` with a strict 1-associate `IdtoEqv_𝒜` of `id_A : 𝒜₀ → 𝒜` and
a 2-respecting quasi-inverse `Ua_𝒜 : (x ≃_𝒜 y) → (x ⟶ y)`. -/
structure IsUnivalent {A : Type u} [Groupoid.{v} A]
    (𝒜 : Typoid.{u, v, w, w'} A) : Type (max u v w w') where
  /-- The strict 1-associate `IdtoEqv_𝒜` of `id_A : 𝒜₀ → 𝒜`. -/
  idtoEqv : TypoidFun (Typoid.eq A) 𝒜 (𝟭 A)
  /-- Strictness of `IdtoEqv_𝒜`. -/
  idtoEqv_strict : idtoEqv.IsStrict
  /-- The univalence map `Ua_𝒜 : (x ≃_𝒜 y) → (x ⟶ y)`. -/
  ua : ∀ (x y : A), 𝒜.Rel x y → (x ⟶ y)
  /-- The 2-associate `Ua_𝒜² : (e ≅_𝒜 d) → Ua_𝒜 e = Ua_𝒜 d`. -/
  ua₂ : ∀ {x y : A} {e d : 𝒜.Rel x y}, 𝒜.Cong e d → ua x y e = ua x y d
  /-- Left inverse law: `Ua_𝒜(x, y, IdtoEqv_𝒜(x, y, p)) = p`. -/
  ua_idtoEqv : ∀ (x y : A) (p : x ⟶ y), ua x y (idtoEqv.phi x y p) = p
  /-- Right inverse law: `IdtoEqv_𝒜(x, y, Ua_𝒜(x, y, e)) ≅_𝒜 e`. -/
  idtoEqv_ua : ∀ (x y : A) (e : 𝒜.Rel x y),
    𝒜.Cong (idtoEqv.phi x y (ua x y e)) e

namespace IsUnivalent

section Single

variable {A : Type u} [Groupoid.{v} A] {𝒜 : Typoid.{u, v, w, w'} A}

/-- Strict univalence of a typoid (Definition 4.1): `Ua_𝒜(x, x, eqv_x) = refl_x`.
In the Hofmann--Streicher 1-groupoid model, 1-paths `x ⟶ y` form Hom-sets, so propositional and
judgmental equality at level 2 both interpret as `=` and `IsStrict` is already inhabited via
`IsUnivalent.ua_eqv`; we retain it explicitly to preserve the exact signature of Theorem 4.3
(ii). -/
def IsStrict (h : IsUnivalent 𝒜) : Prop :=
  ∀ x : A, h.ua x x (𝒜.eqv x) = 𝟙 x

/-- Definitional unfolding of `IsUnivalent.IsStrict`. -/
theorem isStrict_def (h : IsUnivalent 𝒜) :
    h.IsStrict ↔ ∀ x : A, h.ua x x (𝒜.eqv x) = 𝟙 x :=
  Iff.rfl

/-- Uniqueness of the strict 1-associate `IdtoEqv_𝒜` (footnote to Definition 4.1): it agrees
pointwise with the canonical `Typoid.idtoEqv`. -/
theorem idtoEqv_phi_eq (h : IsUnivalent 𝒜) (x y : A) (p : x ⟶ y) :
    h.idtoEqv.phi x y p = 𝒜.idtoEqv.phi x y p :=
  𝒜.strict_idtoEqv_phi_eq h.idtoEqv h.idtoEqv_strict x y p

/-- Naturality of `Ua_𝒜` with respect to transport along groupoid paths `(p, q)` in `A × A`. -/
theorem ua_nat (h : IsUnivalent 𝒜) {x x' y y' : A}
    (p : x ⟶ x') (q : y ⟶ y') (e : 𝒜.Rel x y) :
    h.ua x' y' (𝒜.transport p q e) = Groupoid.inv p ≫ h.ua x y e ≫ q := by
  have h1 : 𝒜.Cong (𝒜.transport p q (h.idtoEqv.phi x y (h.ua x y e)))
      (𝒜.transport p q e) :=
    𝒜.congMap p q (h.idtoEqv_ua x y e)
  have hnat := h.idtoEqv.phi_nat p q (h.ua x y e)
  simp only [Typoid.eq_transport, Functor.id_map, Functor.id_obj] at hnat
  rw [← hnat] at h1
  have h2 := h.ua₂ h1
  rw [h.ua_idtoEqv] at h2
  exact h2.symm

/-- Proposition 4.2 (reflexivity part): `Ua_𝒜(x, x, eqv_x) = 𝟙 x`. -/
theorem ua_eqv (h : IsUnivalent 𝒜) (x : A) :
    h.ua x x (𝒜.eqv x) = 𝟙 x := by
  have hs : h.idtoEqv.phi x x (𝟙 x) = 𝒜.eqv x := h.idtoEqv_strict x
  rw [← hs]
  exact h.ua_idtoEqv x x (𝟙 x)

/-- Proposition 4.2 (composition part): `Ua_𝒜(e₁ * e₂) = Ua_𝒜(e₁) ≫ Ua_𝒜(e₂)`. -/
theorem ua_comp (h : IsUnivalent 𝒜) {x y z : A}
    (e₁ : 𝒜.Rel x y) (e₂ : 𝒜.Rel y z) :
    h.ua x z (𝒜.comp e₁ e₂) = h.ua x y e₁ ≫ h.ua y z e₂ := by
  have h1 : 𝒜.Cong
      (𝒜.comp (h.idtoEqv.phi x y (h.ua x y e₁)) (h.idtoEqv.phi y z (h.ua y z e₂)))
      (𝒜.comp e₁ e₂) :=
    𝒜.compCong (h.idtoEqv_ua x y e₁) (h.idtoEqv_ua y z e₂)
  have h2 : 𝒜.Cong
      (h.idtoEqv.phi x z (h.ua x y e₁ ≫ h.ua y z e₂))
      (𝒜.comp (h.idtoEqv.phi x y (h.ua x y e₁)) (h.idtoEqv.phi y z (h.ua y z e₂))) :=
    h.idtoEqv.mapComp (h.ua x y e₁) (h.ua y z e₂)
  have h3 : 𝒜.Cong (𝒜.comp e₁ e₂)
      (h.idtoEqv.phi x z (h.ua x y e₁ ≫ h.ua y z e₂)) :=
    𝒜.congSymm (𝒜.congTrans h2 h1)
  have h4 := h.ua₂ h3
  rw [h.ua_idtoEqv] at h4
  exact h4

/-- Proposition 4.2: if `𝒜` is a univalent typoid, then the identity functor
`id_A : A ⥤ A` is a typoid function `𝒜 → 𝒜₀` with 1-associate `Ua_𝒜` and 2-associate `Ua_𝒜²`. -/
def uaTypoidFun (h : IsUnivalent 𝒜) : TypoidFun 𝒜 (Typoid.eq A) (𝟭 A) where
  phi := h.ua
  phi_nat := h.ua_nat
  phi₂ i := ⟨h.ua₂ i⟩
  mapEqv x := ⟨h.ua_eqv x⟩
  mapComp e₁ e₂ := ⟨h.ua_comp e₁ e₂⟩

/-- Evaluation of the 1-associate of `uaTypoidFun`. -/
@[simp]
theorem uaTypoidFun_phi (h : IsUnivalent 𝒜) (x y : A) (e : 𝒜.Rel x y) :
    h.uaTypoidFun.phi x y e = h.ua x y e :=
  rfl

/-- Evaluation of the 2-associate of `uaTypoidFun`. -/
@[simp]
theorem uaTypoidFun_phi₂ (h : IsUnivalent 𝒜) {x y : A} {e d : 𝒜.Rel x y}
    (i : 𝒜.Cong e d) :
    h.uaTypoidFun.phi₂ i = ⟨h.ua₂ i⟩ :=
  rfl

/-- Strictness of `uaTypoidFun` coincides definitionally with strict univalence of `𝒜`. -/
theorem uaTypoidFun_isStrict_iff (h : IsUnivalent 𝒜) :
    h.uaTypoidFun.IsStrict ↔ h.IsStrict :=
  Iff.rfl

/-- Preservation of inverses by `Ua_𝒜`, deduced from Proposition 4.2 and Proposition 2.7. -/
theorem ua_inv (h : IsUnivalent 𝒜) {x y : A} (e : 𝒜.Rel x y) :
    h.ua y x (𝒜.inv e) = Groupoid.inv (h.ua x y e) :=
  (h.uaTypoidFun.map_inv_cong e).down

end Single

end IsUnivalent

namespace Typoid

/-- The equality typoid `𝒜₀` on any groupoid `A` is univalent, with
`IdtoEqv_{𝒜₀}(x, y, p) = p = Ua_{𝒜₀}(x, y, p)`. -/
def eqIsUnivalent (A : Type u) [Groupoid.{v} A] : IsUnivalent (Typoid.eq A) where
  idtoEqv := TypoidFun.ofEqFun (𝟭 A)
  idtoEqv_strict := TypoidFun.ofEqFun_isStrict (𝟭 A)
  ua _ _ p := p
  ua₂ i := i.down
  ua_idtoEqv _ _ _ := rfl
  idtoEqv_ua _ _ _ := ⟨rfl⟩

/-- Evaluation of `IdtoEqv` on the equality typoid `𝒜₀`. -/
@[simp]
theorem eqIsUnivalent_idtoEqv_phi (A : Type u) [Groupoid.{v} A]
    (x y : A) (p : x ⟶ y) :
    (Typoid.eqIsUnivalent A).idtoEqv.phi x y p = p :=
  rfl

/-- Evaluation of `Ua` on the equality typoid `𝒜₀`. -/
@[simp]
theorem eqIsUnivalent_ua (A : Type u) [Groupoid.{v} A]
    (x y : A) (p : x ⟶ y) :
    (Typoid.eqIsUnivalent A).ua x y p = p :=
  rfl

/-- The equality typoid `𝒜₀` is strictly univalent. -/
theorem eqIsUnivalent_isStrict (A : Type u) [Groupoid.{v} A] :
    (Typoid.eqIsUnivalent A).IsStrict :=
  fun _ ↦ rfl

end Typoid

namespace IsUnivalent

section FunctorMaps

variable {A : Type u₁} [Groupoid.{v₁} A] {B : Type u₂} [Groupoid.{v₂} B]
variable {𝒜 : Typoid.{u₁, v₁, w₁, w₁'} A} {ℬ : Typoid.{u₂, v₂, w₂, w₂'} B}

/-- Theorem 4.3 (i), parameterized by an arbitrary strict 1-associate `idtoEqvB` of
`id_B : ℬ₀ → ℬ`: if `𝒜` is univalent, then any functor `f : A ⥤ B` becomes a typoid function
`𝒜 → ℬ` via `Φ_f(x, y, e) := idtoEqvB(f(x), f(y), ap_f(Ua_𝒜(x, y, e)))`. -/
def typoidFunOfFunctorWith (hA : IsUnivalent 𝒜) (ℬ : Typoid.{u₂, v₂, w₂, w₂'} B)
    (idtoEqvB : TypoidFun (Typoid.eq B) ℬ (𝟭 B)) (hB : idtoEqvB.IsStrict)
    (f : A ⥤ B) : TypoidFun 𝒜 ℬ f where
  phi x y e := idtoEqvB.phi (f.obj x) (f.obj y) (f.map (hA.ua x y e))
  phi_nat {x x' y y'} p q e := by
    rw [hA.ua_nat p q e, Functor.map_comp, Functor.map_comp,
      Groupoid.inv_eq_inv, Functor.map_inv]
    have hnat := idtoEqvB.phi_nat (f.map p) (f.map q) (f.map (hA.ua x y e))
    simpa only [Typoid.eq_transport, Groupoid.inv_eq_inv, Functor.id_map,
      Functor.id_obj] using hnat
  phi₂ i := idtoEqvB.phi₂ ⟨congrArg f.map (hA.ua₂ i)⟩
  mapEqv x := by
    have r : hA.ua x x (𝒜.eqv x) = 𝟙 x := hA.ua_eqv x
    have r' : f.map (hA.ua x x (𝒜.eqv x)) = 𝟙 (f.obj x) := by
      rw [r, f.map_id]
    have hcong : ℬ.Cong
        (idtoEqvB.phi (f.obj x) (f.obj x) (f.map (hA.ua x x (𝒜.eqv x))))
        (idtoEqvB.phi (f.obj x) (f.obj x) (𝟙 (f.obj x))) :=
      idtoEqvB.phi₂ ⟨r'⟩
    have hs : idtoEqvB.phi (f.obj x) (f.obj x) (𝟙 (f.obj x)) = ℬ.eqv (f.obj x) :=
      hB (f.obj x)
    rw [hs] at hcong
    exact hcong
  mapComp {x y z} e₁ e₂ := by
    have h1 : f.map (hA.ua x z (𝒜.comp e₁ e₂)) =
        f.map (hA.ua x y e₁ ≫ hA.ua y z e₂) :=
      congrArg f.map (hA.ua_comp e₁ e₂)
    have h2 : f.map (hA.ua x y e₁ ≫ hA.ua y z e₂) =
        f.map (hA.ua x y e₁) ≫ f.map (hA.ua y z e₂) :=
      f.map_comp (hA.ua x y e₁) (hA.ua y z e₂)
    exact ℬ.congTrans (idtoEqvB.phi₂ ⟨h1⟩)
      (ℬ.congTrans (idtoEqvB.phi₂ ⟨h2⟩)
        (idtoEqvB.mapComp (f.map (hA.ua x y e₁)) (f.map (hA.ua y z e₂))))

/-- Evaluation of the 1-associate of `typoidFunOfFunctorWith`. -/
@[simp]
theorem typoidFunOfFunctorWith_phi (hA : IsUnivalent 𝒜)
    (ℬ : Typoid.{u₂, v₂, w₂, w₂'} B)
    (idtoEqvB : TypoidFun (Typoid.eq B) ℬ (𝟭 B)) (hB : idtoEqvB.IsStrict)
    (f : A ⥤ B) (x y : A) (e : 𝒜.Rel x y) :
    (hA.typoidFunOfFunctorWith ℬ idtoEqvB hB f).phi x y e =
      idtoEqvB.phi (f.obj x) (f.obj y) (f.map (hA.ua x y e)) :=
  rfl

/-- Evaluation of the 2-associate of `typoidFunOfFunctorWith`. -/
@[simp]
theorem typoidFunOfFunctorWith_phi₂ (hA : IsUnivalent 𝒜)
    (ℬ : Typoid.{u₂, v₂, w₂, w₂'} B)
    (idtoEqvB : TypoidFun (Typoid.eq B) ℬ (𝟭 B)) (hB : idtoEqvB.IsStrict)
    (f : A ⥤ B) {x y : A} {e d : 𝒜.Rel x y} (i : 𝒜.Cong e d) :
    (hA.typoidFunOfFunctorWith ℬ idtoEqvB hB f).phi₂ i =
      idtoEqvB.phi₂ ⟨congrArg f.map (hA.ua₂ i)⟩ :=
  rfl

/-- Theorem 4.3 (i): canonical specialization of `typoidFunOfFunctorWith` using
`ℬ.idtoEqv`. Every functor `f : A ⥤ B` from a univalent typoid `𝒜` to any typoid `ℬ` is a
typoid function. -/
def typoidFunOfFunctor (hA : IsUnivalent 𝒜) (ℬ : Typoid.{u₂, v₂, w₂, w₂'} B)
    (f : A ⥤ B) : TypoidFun 𝒜 ℬ f :=
  hA.typoidFunOfFunctorWith ℬ ℬ.idtoEqv ℬ.idtoEqv_isStrict f

/-- Evaluation of the 1-associate of `typoidFunOfFunctor`. -/
@[simp]
theorem typoidFunOfFunctor_phi (hA : IsUnivalent 𝒜)
    (ℬ : Typoid.{u₂, v₂, w₂, w₂'} B) (f : A ⥤ B) (x y : A) (e : 𝒜.Rel x y) :
    (hA.typoidFunOfFunctor ℬ f).phi x y e =
      ℬ.idtoEqv.phi (f.obj x) (f.obj y) (f.map (hA.ua x y e)) :=
  rfl

/-- Evaluation of the 2-associate of `typoidFunOfFunctor`. -/
@[simp]
theorem typoidFunOfFunctor_phi₂ (hA : IsUnivalent 𝒜)
    (ℬ : Typoid.{u₂, v₂, w₂, w₂'} B) (f : A ⥤ B) {x y : A} {e d : 𝒜.Rel x y}
    (i : 𝒜.Cong e d) :
    (hA.typoidFunOfFunctor ℬ f).phi₂ i =
      ℬ.idtoEqv.phi₂ ⟨congrArg f.map (hA.ua₂ i)⟩ :=
  rfl

/-- Theorem 4.3 (ii), parameterized version: if `𝒜` is strictly univalent, then the
typoid function `typoidFunOfFunctorWith` induced by any functor `f : A ⥤ B` is strict. -/
theorem typoidFunOfFunctorWith_isStrict (hA : IsUnivalent 𝒜) (hStrict : hA.IsStrict)
    (ℬ : Typoid.{u₂, v₂, w₂, w₂'} B)
    (idtoEqvB : TypoidFun (Typoid.eq B) ℬ (𝟭 B)) (hB : idtoEqvB.IsStrict)
    (f : A ⥤ B) :
    (hA.typoidFunOfFunctorWith ℬ idtoEqvB hB f).IsStrict := by
  intro x
  change idtoEqvB.phi (f.obj x) (f.obj x) (f.map (hA.ua x x (𝒜.eqv x))) =
    ℬ.eqv (f.obj x)
  rw [hStrict x, f.map_id]
  exact hB (f.obj x)

/-- Theorem 4.3 (ii): if `𝒜` is strictly univalent, then `typoidFunOfFunctor` is a
strict typoid function. -/
theorem typoidFunOfFunctor_isStrict (hA : IsUnivalent 𝒜) (hStrict : hA.IsStrict)
    (ℬ : Typoid.{u₂, v₂, w₂, w₂'} B) (f : A ⥤ B) :
    (hA.typoidFunOfFunctor ℬ f).IsStrict :=
  hA.typoidFunOfFunctorWith_isStrict hStrict ℬ ℬ.idtoEqv ℬ.idtoEqv_isStrict f

/-- Proposition 4.4: for any typoid function `F : 𝒜 → ℬ` over `f : A ⥤ B`, any strict
1-associate `idtoEqvA` of `id_A : 𝒜₀ → 𝒜`, and a univalent codomain `ℬ`, we have
`Ua_ℬ(f(x), f(y), Φ_f(x, y, IdtoEqv_𝒜(x, y, p))) = ap_f(p)`. -/
theorem ua_phi_idtoEqv {f : A ⥤ B} (F : TypoidFun 𝒜 ℬ f)
    (idtoEqvA : TypoidFun (Typoid.eq A) 𝒜 (𝟭 A)) (hA : idtoEqvA.IsStrict)
    (hB : IsUnivalent ℬ) (x y : A) (p : x ⟶ y) :
    hB.ua (f.obj x) (f.obj y) (F.phi x y (idtoEqvA.phi x y p)) = f.map p := by
  have hBase : hB.ua (f.obj x) (f.obj x) (F.phi x x (𝒜.eqv x)) = 𝟙 (f.obj x) :=
    (hB.ua₂ (F.mapEqv x)).trans (hB.ua_eqv (f.obj x))
  have hid : idtoEqvA.phi x y p = 𝒜.transport (𝟙 x) p (𝒜.eqv x) :=
    𝒜.strict_idtoEqv_phi_eq idtoEqvA hA x y p
  rw [hid, F.phi_nat (𝟙 x) p (𝒜.eqv x), hB.ua_nat (f.map (𝟙 x)) (f.map p),
    hBase, f.map_id]
  simp only [Groupoid.inv_eq_inv, IsIso.inv_id, Category.id_comp]

/-- Corollary 4.5 (general form): for any typoid function `F : 𝒜 → ℬ` between univalent
typoids `𝒜` and `ℬ`, we have `Ua_ℬ(f(x), f(y), Φ_f(x, y, e)) = ap_f(Ua_𝒜(x, y, e))`. -/
theorem ua_phi_eq_map_ua {f : A ⥤ B} (F : TypoidFun 𝒜 ℬ f)
    (hA : IsUnivalent 𝒜) (hB : IsUnivalent ℬ) (x y : A) (e : 𝒜.Rel x y) :
    hB.ua (f.obj x) (f.obj y) (F.phi x y e) = f.map (hA.ua x y e) := by
  have hcong : ℬ.Cong (F.phi x y (hA.idtoEqv.phi x y (hA.ua x y e))) (F.phi x y e) :=
    F.phi₂ (hA.idtoEqv_ua x y e)
  have heq :
      hB.ua (f.obj x) (f.obj y) (F.phi x y (hA.idtoEqv.phi x y (hA.ua x y e))) =
        hB.ua (f.obj x) (f.obj y) (F.phi x y e) :=
    hB.ua₂ hcong
  rw [← heq]
  exact ua_phi_idtoEqv F hA.idtoEqv hA.idtoEqv_strict hB x y (hA.ua x y e)

/-- Corollary 4.5 (parameterized form): for any functor `f : A ⥤ B` between univalent
typoids equipped with the 1-associate from Theorem 4.3 relative to any strict `idtoEqvB`, the
univalence square `Ua_ℬ ∘ Φ_f = ap_f ∘ Ua_𝒜` commutes. -/
theorem ua_typoidFunOfFunctorWith_eq_map_ua (hA : IsUnivalent 𝒜) (hB : IsUnivalent ℬ)
    (idtoEqvB : TypoidFun (Typoid.eq B) ℬ (𝟭 B)) (hStrictB : idtoEqvB.IsStrict)
    (f : A ⥤ B) (x y : A) (e : 𝒜.Rel x y) :
    hB.ua (f.obj x) (f.obj y) ((hA.typoidFunOfFunctorWith ℬ idtoEqvB hStrictB f).phi x y e) =
      f.map (hA.ua x y e) :=
  ua_phi_eq_map_ua (hA.typoidFunOfFunctorWith ℬ idtoEqvB hStrictB f) hA hB x y e

/-- Corollary 4.5: for any functor `f : A ⥤ B` between univalent typoids `𝒜` and `ℬ`
equipped with its canonical 1-associate from Theorem 4.3, the univalence square commutes:
`Ua_ℬ(f(x), f(y), Φ_f(x, y, e)) = ap_f(Ua_𝒜(x, y, e))`. -/
theorem ua_typoidFunOfFunctor_eq_map_ua (hA : IsUnivalent 𝒜) (hB : IsUnivalent ℬ)
    (f : A ⥤ B) (x y : A) (e : 𝒜.Rel x y) :
    hB.ua (f.obj x) (f.obj y) ((hA.typoidFunOfFunctor ℬ f).phi x y e) =
      f.map (hA.ua x y e) :=
  ua_phi_eq_map_ua (hA.typoidFunOfFunctor ℬ f) hA hB x y e

end FunctorMaps

end IsUnivalent

end Papers.arxiv_2205_06651
