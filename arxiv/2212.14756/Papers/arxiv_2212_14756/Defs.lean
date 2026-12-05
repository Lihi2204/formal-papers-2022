module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Almiñana, G. Pelaitay, W. Zuluaga, "On
   Heyting algebras with negative tense operators", arXiv:2212.14756,
   https://arxiv.org/abs/2212.14756. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.NonClassical.EsakiaDuality
public import Mathlib.Order.Category.HeytAlg

/-!
# Negative Tense Heyting Algebras: Definitions, Examples, and Basic Properties

This module formalizes Section 2 of *On Heyting algebras with negative tense operators*
(`arXiv:2212.14756v1`) on top of Mathlib's `HeytingAlgebra`, `HeytingHom`, `HeytAlg`,
`Order.Ideal`, and `Order.PFilter`.

## Main declarations

- `TenseHeytingAlgebra`, `TenseHeytingAlgebra.ofGalois`: Heyting algebras endowed with four
  negative tense operators `tenseG`, `tenseH`, `tenseF`, `tenseP` satisfying axioms (T1)–(T8),
  together with the equivalent Galois-pair axiomatization (GN-algebras).
- `TenseHeytingAlgebra.tenseG_anti`, `TenseHeytingAlgebra.tenseH_anti`,
  `TenseHeytingAlgebra.tenseF_anti`, `TenseHeytingAlgebra.tenseP_anti`,
  `TenseHeytingAlgebra.tenseG_le_iff_tenseH_le`, `TenseHeytingAlgebra.le_tenseP_iff_le_tenseF`,
  `TenseHeytingAlgebra.tenseH_himp_himp_le`, `TenseHeytingAlgebra.tenseG_himp_himp_le`,
  `TenseHeytingAlgebra.le_tenseF_inf_tenseP`, `TenseHeytingAlgebra.le_tenseP_inf_tenseF`:
  derived properties (T9)–(T14).
- `TenseHeytingHom`, `TenseHeytingHomClass`, `TenseHeytingEquiv`, `TenseHeytingCat`:
  homomorphisms, isomorphisms, and the concrete category of tense H-algebras.
- `extremeTenseHeytingAlgebra`, `relTenseHeytingAlgebra`, `Fig1`, `Fig1.instTenseHeytingAlgebra`:
  the extreme example, the relational complex algebra on `Set X`, and the 6-element non-Boolean
  witness (`Fig1`) separating `tenseF` / `tenseP` from `fun x ↦ (tenseG xᶜ)ᶜ` /
  `fun x ↦ (tenseH xᶜ)ᶜ`.
- `preimage_tenseF_isIdeal`, `preimage_tenseP_isIdeal`,
  `compl_preimage_tenseG_isPFilter`, `compl_preimage_tenseH_isPFilter`: filter/ideal preimage
  lemmas.

## Source correspondence

- `25_10_19.tex`, Section 2 (`\label{s2}`):
  - `\label{d1}`: `TenseHeytingAlgebra`
  - `\label{l1}`: `tenseG_anti`, `tenseH_anti`, `tenseF_anti`, `tenseP_anti`,
    `tenseG_le_iff_tenseH_le`, `le_tenseP_iff_le_tenseF`, `tenseH_himp_himp_le`,
    `tenseG_himp_himp_le`, `le_tenseF_inf_tenseP`, `le_tenseP_inf_tenseF`
  - GN-algebra remark: `TenseHeytingAlgebra.ofGalois`
  - Extreme example: `extremeTenseHeytingAlgebra`
  - Relational example (`\label{g,h,f,p}`): `relG`, `relH`, `relF`, `relP`,
    `relTenseHeytingAlgebra`
  - Six-element witness (`\label{ej2}`, `\label{Fig1}`, and remark): `Fig1`,
    `Fig1.instHeytingAlgebra`, `Fig1.instTenseHeytingAlgebra`, `Fig1.not_em`,
    `Fig1.tenseF_b_ne_compl_tenseG_compl`, `Fig1.tenseP_b_ne_compl_tenseH_compl`
  - `\label{lemma2}`: `preimage_tenseF_isIdeal`, `preimage_tenseP_isIdeal`,
    `compl_preimage_tenseG_isPFilter`, `compl_preimage_tenseH_isPFilter`

-/

public section

namespace Papers.arxiv_2212_14756

open CategoryTheory

universe u

/-! ### Tense H-algebras (Definition `\label{d1}`) -/

/-- A negative tense Heyting algebra (tense H-algebra) is a Heyting algebra `A` equipped with
four unary operations `tenseG`, `tenseH`, `tenseF`, and `tenseP` satisfying axioms (T1)–(T8). -/
class TenseHeytingAlgebra (A : Type*) extends HeytingAlgebra A where
  /-- Future-like negative existential operator $g$. -/
  tenseG : A → A
  /-- Past-like negative existential operator $h$. -/
  tenseH : A → A
  /-- Future-like negative universal operator $f$. -/
  tenseF : A → A
  /-- Past-like negative universal operator $p$. -/
  tenseP : A → A
  /-- Axiom (T1a): $g(1) = 0$. -/
  tenseG_top : tenseG ⊤ = ⊥
  /-- Axiom (T1b): $h(1) = 0$. -/
  tenseH_top : tenseH ⊤ = ⊥
  /-- Axiom (T2a): $f(0) = 1$. -/
  tenseF_bot : tenseF ⊥ = ⊤
  /-- Axiom (T2b): $p(0) = 1$. -/
  tenseP_bot : tenseP ⊥ = ⊤
  /-- Axiom (T3a): $g(x \wedge y) = g(x) \vee g(y)$. -/
  tenseG_inf (x y : A) : tenseG (x ⊓ y) = tenseG x ⊔ tenseG y
  /-- Axiom (T3b): $h(x \wedge y) = h(x) \vee h(y)$. -/
  tenseH_inf (x y : A) : tenseH (x ⊓ y) = tenseH x ⊔ tenseH y
  /-- Axiom (T4a): $f(x \vee y) = f(x) \wedge f(y)$. -/
  tenseF_sup (x y : A) : tenseF (x ⊔ y) = tenseF x ⊓ tenseF y
  /-- Axiom (T4b): $p(x \vee y) = p(x) \wedge p(y)$. -/
  tenseP_sup (x y : A) : tenseP (x ⊔ y) = tenseP x ⊓ tenseP y
  /-- Axiom (T5a): $g(h(x)) \leq x$. -/
  tenseG_tenseH_le (x : A) : tenseG (tenseH x) ≤ x
  /-- Axiom (T5b): $h(g(x)) \leq x$. -/
  tenseH_tenseG_le (x : A) : tenseH (tenseG x) ≤ x
  /-- Axiom (T6a): $x \leq p(f(x))$. -/
  le_tenseP_tenseF (x : A) : x ≤ tenseP (tenseF x)
  /-- Axiom (T6b): $x \leq f(p(x))$. -/
  le_tenseF_tenseP (x : A) : x ≤ tenseF (tenseP x)
  /-- Axiom (T7a): $g(x) \wedge f(y) \leq g(x \vee y)$. -/
  tenseG_inf_tenseF_le_tenseG_sup (x y : A) : tenseG x ⊓ tenseF y ≤ tenseG (x ⊔ y)
  /-- Axiom (T7b): $h(x) \wedge p(y) \leq h(x \vee y)$. -/
  tenseH_inf_tenseP_le_tenseH_sup (x y : A) : tenseH x ⊓ tenseP y ≤ tenseH (x ⊔ y)
  /-- Axiom (T8a): $f(x \wedge y) \leq f(x) \vee g(y)$. -/
  tenseF_inf_le_tenseF_sup_tenseG (x y : A) : tenseF (x ⊓ y) ≤ tenseF x ⊔ tenseG y
  /-- Axiom (T8b): $p(x \wedge y) \leq p(x) \vee h(y)$. -/
  tenseP_inf_le_tenseP_sup_tenseH (x y : A) : tenseP (x ⊓ y) ≤ tenseP x ⊔ tenseH y

namespace TenseHeytingAlgebra

attribute [simp] tenseG_top tenseH_top tenseF_bot tenseP_bot

section BasicProperties

variable {A : Type*} [TenseHeytingAlgebra A]

/-- Property (T9a): $g$ is antitone. -/
theorem tenseG_anti : Antitone (tenseG : A → A) := fun x y hxy ↦ by
  have h : tenseG x = tenseG x ⊔ tenseG y := by
    rw [← tenseG_inf, inf_eq_left.mpr hxy]
  exact le_sup_right.trans_eq h.symm

/-- Property (T9b): $h$ is antitone. -/
theorem tenseH_anti : Antitone (tenseH : A → A) := fun x y hxy ↦ by
  have h : tenseH x = tenseH x ⊔ tenseH y := by
    rw [← tenseH_inf, inf_eq_left.mpr hxy]
  exact le_sup_right.trans_eq h.symm

/-- Property (T10a): $f$ is antitone. -/
theorem tenseF_anti : Antitone (tenseF : A → A) := fun x y hxy ↦ by
  have h : tenseF y = tenseF x ⊓ tenseF y := by
    rw [← tenseF_sup, sup_eq_right.mpr hxy]
  exact h.trans_le inf_le_left

/-- Property (T10b): $p$ is antitone. -/
theorem tenseP_anti : Antitone (tenseP : A → A) := fun x y hxy ↦ by
  have h : tenseP y = tenseP x ⊓ tenseP y := by
    rw [← tenseP_sup, sup_eq_right.mpr hxy]
  exact h.trans_le inf_le_left

/-- Property (T11): $g(x) \leq y \iff h(y) \leq x$. -/
theorem tenseG_le_iff_tenseH_le {x y : A} : tenseG x ≤ y ↔ tenseH y ≤ x :=
  ⟨fun h ↦ (tenseH_anti h).trans (tenseH_tenseG_le x),
   fun h ↦ (tenseG_anti h).trans (tenseG_tenseH_le y)⟩

/-- Property (T12): $x \leq p(y) \iff y \leq f(x)$. -/
theorem le_tenseP_iff_le_tenseF {x y : A} : x ≤ tenseP y ↔ y ≤ tenseF x :=
  ⟨fun h ↦ (le_tenseF_tenseP y).trans (tenseF_anti h),
   fun h ↦ (le_tenseP_tenseF x).trans (tenseP_anti h)⟩

/-- Property (T13a): $h((g(x) \to y) \to y) \leq x$. -/
theorem tenseH_himp_himp_le (x y : A) : tenseH ((tenseG x ⇨ y) ⇨ y) ≤ x :=
  tenseG_le_iff_tenseH_le.mp <| le_himp_iff.mpr inf_himp_le

/-- Property (T13b): $g((h(x) \to y) \to y) \leq x$. -/
theorem tenseG_himp_himp_le (x y : A) : tenseG ((tenseH x ⇨ y) ⇨ y) ≤ x :=
  tenseG_le_iff_tenseH_le.mpr <| le_himp_iff.mpr inf_himp_le

/-- Property (T14a): $y \leq f(x \wedge p(y))$. -/
theorem le_tenseF_inf_tenseP (x y : A) : y ≤ tenseF (x ⊓ tenseP y) :=
  le_tenseP_iff_le_tenseF.mp inf_le_right

/-- Property (T14b): $y \leq p(x \wedge f(y))$. -/
theorem le_tenseP_inf_tenseF (x y : A) : y ≤ tenseP (x ⊓ tenseF y) :=
  le_tenseP_iff_le_tenseF.mpr inf_le_right

end BasicProperties

/-- Construct a `TenseHeytingAlgebra` from the GN-algebra Galois-pair axiomatization. -/
@[instance_reducible]
def ofGalois {A : Type*} [HeytingAlgebra A] (g h f p : A → A)
    (gh_galois : ∀ x y : A, g x ≤ y ↔ h y ≤ x)
    (pf_galois : ∀ x y : A, x ≤ p y ↔ y ≤ f x)
    (t7a : ∀ x y : A, g x ⊓ f y ≤ g (x ⊔ y))
    (t7b : ∀ x y : A, h x ⊓ p y ≤ h (x ⊔ y))
    (t8a : ∀ x y : A, f (x ⊓ y) ≤ f x ⊔ g y)
    (t8b : ∀ x y : A, p (x ⊓ y) ≤ p x ⊔ h y) : TenseHeytingAlgebra A :=
  have g_anti : Antitone g := fun a b hab ↦
    (gh_galois b (g a)).mpr (((gh_galois a (g a)).mp le_rfl).trans hab)
  have h_anti : Antitone h := fun a b hab ↦
    (gh_galois (h a) b).mp (((gh_galois (h a) a).mpr le_rfl).trans hab)
  have f_anti : Antitone f := fun a b hab ↦
    (pf_galois a (f b)).mp (hab.trans ((pf_galois b (f b)).mpr le_rfl))
  have p_anti : Antitone p := fun a b hab ↦
    (pf_galois (p b) a).mpr (hab.trans ((pf_galois (p b) b).mp le_rfl))
  { tenseG := g
    tenseH := h
    tenseF := f
    tenseP := p
    tenseG_top := le_bot_iff.mp ((gh_galois ⊤ ⊥).mpr le_top)
    tenseH_top := le_bot_iff.mp ((gh_galois ⊥ ⊤).mp le_top)
    tenseF_bot := top_le_iff.mp ((pf_galois ⊥ ⊤).mp bot_le)
    tenseP_bot := top_le_iff.mp ((pf_galois ⊤ ⊥).mpr bot_le)
    tenseG_inf x y := le_antisymm
      ((gh_galois (x ⊓ y) (g x ⊔ g y)).mpr <|
        le_inf ((gh_galois x (g x ⊔ g y)).mp le_sup_left)
          ((gh_galois y (g x ⊔ g y)).mp le_sup_right))
      (sup_le (g_anti inf_le_left) (g_anti inf_le_right))
    tenseH_inf x y := le_antisymm
      ((gh_galois (h x ⊔ h y) (x ⊓ y)).mp <|
        le_inf ((gh_galois (h x ⊔ h y) x).mpr le_sup_left)
          ((gh_galois (h x ⊔ h y) y).mpr le_sup_right))
      (sup_le (h_anti inf_le_left) (h_anti inf_le_right))
    tenseF_sup x y := le_antisymm
      (le_inf (f_anti le_sup_left) (f_anti le_sup_right))
      ((pf_galois (x ⊔ y) (f x ⊓ f y)).mp <|
        sup_le ((pf_galois x (f x ⊓ f y)).mpr inf_le_left)
          ((pf_galois y (f x ⊓ f y)).mpr inf_le_right))
    tenseP_sup x y := le_antisymm
      (le_inf (p_anti le_sup_left) (p_anti le_sup_right))
      ((pf_galois (p x ⊓ p y) (x ⊔ y)).mpr <|
        sup_le ((pf_galois (p x ⊓ p y) x).mp inf_le_left)
          ((pf_galois (p x ⊓ p y) y).mp inf_le_right))
    tenseG_tenseH_le x := (gh_galois (h x) x).mpr le_rfl
    tenseH_tenseG_le x := (gh_galois x (g x)).mp le_rfl
    le_tenseP_tenseF x := (pf_galois x (f x)).mpr le_rfl
    le_tenseF_tenseP x := (pf_galois (p x) x).mp le_rfl
    tenseG_inf_tenseF_le_tenseG_sup := t7a
    tenseH_inf_tenseP_le_tenseH_sup := t7b
    tenseF_inf_le_tenseF_sup_tenseG := t8a
    tenseP_inf_le_tenseP_sup_tenseH := t8b }

@[simp] lemma ofGalois_tenseG {A : Type*} [HeytingAlgebra A] (g h f p : A → A)
    (gh : ∀ x y, g x ≤ y ↔ h y ≤ x) (pf : ∀ x y, x ≤ p y ↔ y ≤ f x)
    (t7a : ∀ x y, g x ⊓ f y ≤ g (x ⊔ y)) (t7b : ∀ x y, h x ⊓ p y ≤ h (x ⊔ y))
    (t8a : ∀ x y, f (x ⊓ y) ≤ f x ⊔ g y) (t8b : ∀ x y, p (x ⊓ y) ≤ p x ⊔ h y) :
    @tenseG A (ofGalois g h f p gh pf t7a t7b t8a t8b) = g := by unfold ofGalois; rfl

@[simp] lemma ofGalois_tenseH {A : Type*} [HeytingAlgebra A] (g h f p : A → A)
    (gh : ∀ x y, g x ≤ y ↔ h y ≤ x) (pf : ∀ x y, x ≤ p y ↔ y ≤ f x)
    (t7a : ∀ x y, g x ⊓ f y ≤ g (x ⊔ y)) (t7b : ∀ x y, h x ⊓ p y ≤ h (x ⊔ y))
    (t8a : ∀ x y, f (x ⊓ y) ≤ f x ⊔ g y) (t8b : ∀ x y, p (x ⊓ y) ≤ p x ⊔ h y) :
    @tenseH A (ofGalois g h f p gh pf t7a t7b t8a t8b) = h := by unfold ofGalois; rfl

@[simp] lemma ofGalois_tenseF {A : Type*} [HeytingAlgebra A] (g h f p : A → A)
    (gh : ∀ x y, g x ≤ y ↔ h y ≤ x) (pf : ∀ x y, x ≤ p y ↔ y ≤ f x)
    (t7a : ∀ x y, g x ⊓ f y ≤ g (x ⊔ y)) (t7b : ∀ x y, h x ⊓ p y ≤ h (x ⊔ y))
    (t8a : ∀ x y, f (x ⊓ y) ≤ f x ⊔ g y) (t8b : ∀ x y, p (x ⊓ y) ≤ p x ⊔ h y) :
    @tenseF A (ofGalois g h f p gh pf t7a t7b t8a t8b) = f := by unfold ofGalois; rfl

@[simp] lemma ofGalois_tenseP {A : Type*} [HeytingAlgebra A] (g h f p : A → A)
    (gh : ∀ x y, g x ≤ y ↔ h y ≤ x) (pf : ∀ x y, x ≤ p y ↔ y ≤ f x)
    (t7a : ∀ x y, g x ⊓ f y ≤ g (x ⊔ y)) (t7b : ∀ x y, h x ⊓ p y ≤ h (x ⊔ y))
    (t8a : ∀ x y, f (x ⊓ y) ≤ f x ⊔ g y) (t8b : ∀ x y, p (x ⊓ y) ≤ p x ⊔ h y) :
    @tenseP A (ofGalois g h f p gh pf t7a t7b t8a t8b) = p := by unfold ofGalois; rfl

end TenseHeytingAlgebra

/-! ### Homomorphisms, isomorphisms, and category `TenseHeytingCat` -/

/-- Typeclass for homomorphisms of tense H-algebras preserving all four negative tense
operators in addition to the Heyting algebra structure. -/
class TenseHeytingHomClass (F A B : Type*) [TenseHeytingAlgebra A] [TenseHeytingAlgebra B]
    [FunLike F A B] : Prop extends HeytingHomClass F A B where
  /-- Preservation of `tenseG`. -/
  map_tenseG (k : F) (a : A) :
    k (TenseHeytingAlgebra.tenseG a) = TenseHeytingAlgebra.tenseG (k a)
  /-- Preservation of `tenseH`. -/
  map_tenseH (k : F) (a : A) :
    k (TenseHeytingAlgebra.tenseH a) = TenseHeytingAlgebra.tenseH (k a)
  /-- Preservation of `tenseF`. -/
  map_tenseF (k : F) (a : A) :
    k (TenseHeytingAlgebra.tenseF a) = TenseHeytingAlgebra.tenseF (k a)
  /-- Preservation of `tenseP`. -/
  map_tenseP (k : F) (a : A) :
    k (TenseHeytingAlgebra.tenseP a) = TenseHeytingAlgebra.tenseP (k a)

/-- Bundled homomorphism between tense H-algebras. -/
structure TenseHeytingHom (A B : Type*) [TenseHeytingAlgebra A] [TenseHeytingAlgebra B]
    extends HeytingHom A B where
  /-- Preservation of `tenseG`. -/
  map_tenseG' (a : A) :
    toFun (TenseHeytingAlgebra.tenseG a) = TenseHeytingAlgebra.tenseG (toFun a)
  /-- Preservation of `tenseH`. -/
  map_tenseH' (a : A) :
    toFun (TenseHeytingAlgebra.tenseH a) = TenseHeytingAlgebra.tenseH (toFun a)
  /-- Preservation of `tenseF`. -/
  map_tenseF' (a : A) :
    toFun (TenseHeytingAlgebra.tenseF a) = TenseHeytingAlgebra.tenseF (toFun a)
  /-- Preservation of `tenseP`. -/
  map_tenseP' (a : A) :
    toFun (TenseHeytingAlgebra.tenseP a) = TenseHeytingAlgebra.tenseP (toFun a)

namespace TenseHeytingHom

section Basic

variable {A B C D : Type*} [TenseHeytingAlgebra A] [TenseHeytingAlgebra B]
  [TenseHeytingAlgebra C] [TenseHeytingAlgebra D]

/-- Function-like coercion for `TenseHeytingHom`. -/
instance instFunLike : FunLike (TenseHeytingHom A B) A B where
  coe k := k.toFun
  coe_injective k₁ k₂ h := by
    cases k₁; cases k₂; congr; exact DFunLike.coe_injective h

/-- `TenseHeytingHomClass` instance for `TenseHeytingHom`. -/
instance instTenseHeytingHomClass :
    TenseHeytingHomClass (TenseHeytingHom A B) A B where
  map_sup k := k.toHeytingHom.map_sup'
  map_inf k := k.toHeytingHom.map_inf'
  map_bot k := k.toHeytingHom.map_bot'
  map_himp k := k.toHeytingHom.map_himp'
  map_tenseG k := k.map_tenseG'
  map_tenseH k := k.map_tenseH'
  map_tenseF k := k.map_tenseF'
  map_tenseP k := k.map_tenseP'

/-- Two tense H-homomorphisms are equal iff they agree pointwise. -/
@[ext] theorem ext {k₁ k₂ : TenseHeytingHom A B} (h : ∀ a, k₁ a = k₂ a) : k₁ = k₂ :=
  DFunLike.ext k₁ k₂ h

@[simp, grind =] lemma coe_toHeytingHom (k : TenseHeytingHom A B) :
    ⇑k.toHeytingHom = k := by rfl
@[simp, grind =] lemma map_tenseG (k : TenseHeytingHom A B) (a : A) :
    k (TenseHeytingAlgebra.tenseG a) = TenseHeytingAlgebra.tenseG (k a) := k.map_tenseG' a
@[simp, grind =] lemma map_tenseH (k : TenseHeytingHom A B) (a : A) :
    k (TenseHeytingAlgebra.tenseH a) = TenseHeytingAlgebra.tenseH (k a) := k.map_tenseH' a
@[simp, grind =] lemma map_tenseF (k : TenseHeytingHom A B) (a : A) :
    k (TenseHeytingAlgebra.tenseF a) = TenseHeytingAlgebra.tenseF (k a) := k.map_tenseF' a
@[simp, grind =] lemma map_tenseP (k : TenseHeytingHom A B) (a : A) :
    k (TenseHeytingAlgebra.tenseP a) = TenseHeytingAlgebra.tenseP (k a) := k.map_tenseP' a

variable (A) in
/-- Identity tense H-homomorphism. -/
@[expose] def id : TenseHeytingHom A A where
  toHeytingHom := HeytingHom.id A
  map_tenseG' _ := rfl
  map_tenseH' _ := rfl
  map_tenseF' _ := rfl
  map_tenseP' _ := rfl

/-- `Inhabited` instance for `TenseHeytingHom A A`. -/
instance instInhabited : Inhabited (TenseHeytingHom A A) := ⟨id A⟩

@[simp, grind =] lemma coe_id : ⇑(id A) = _root_.id := rfl
@[simp, grind =] lemma id_apply (a : A) : id A a = a := rfl
@[simp, grind =] lemma toHeytingHom_id : (id A).toHeytingHom = HeytingHom.id A := rfl

/-- Composition of tense H-homomorphisms. -/
@[expose] def comp (g : TenseHeytingHom B C) (f : TenseHeytingHom A B) :
    TenseHeytingHom A C where
  toHeytingHom := g.toHeytingHom.comp f.toHeytingHom
  map_tenseG' a := by
    have hc : ∀ x, (g.toHeytingHom.comp f.toHeytingHom).toFun x = g (f x) := fun _ ↦ rfl
    rw [hc, hc, f.map_tenseG, g.map_tenseG]
  map_tenseH' a := by
    have hc : ∀ x, (g.toHeytingHom.comp f.toHeytingHom).toFun x = g (f x) := fun _ ↦ rfl
    rw [hc, hc, f.map_tenseH, g.map_tenseH]
  map_tenseF' a := by
    have hc : ∀ x, (g.toHeytingHom.comp f.toHeytingHom).toFun x = g (f x) := fun _ ↦ rfl
    rw [hc, hc, f.map_tenseF, g.map_tenseF]
  map_tenseP' a := by
    have hc : ∀ x, (g.toHeytingHom.comp f.toHeytingHom).toFun x = g (f x) := fun _ ↦ rfl
    rw [hc, hc, f.map_tenseP, g.map_tenseP]

@[simp, grind =] lemma coe_comp (g : TenseHeytingHom B C) (f : TenseHeytingHom A B) :
    ⇑(g.comp f) = g ∘ f := rfl
@[simp, grind =] lemma comp_apply (g : TenseHeytingHom B C) (f : TenseHeytingHom A B) (a : A) :
    g.comp f a = g (f a) := rfl
@[simp, grind =] lemma toHeytingHom_comp (g : TenseHeytingHom B C) (f : TenseHeytingHom A B) :
    (g.comp f).toHeytingHom = g.toHeytingHom.comp f.toHeytingHom := rfl
@[simp] lemma comp_assoc (h : TenseHeytingHom C D) (g : TenseHeytingHom B C)
    (f : TenseHeytingHom A B) : (h.comp g).comp f = h.comp (g.comp f) := rfl
@[simp] lemma comp_id (f : TenseHeytingHom A B) : f.comp (id A) = f := ext fun _ ↦ rfl
@[simp] lemma id_comp (f : TenseHeytingHom A B) : (id B).comp f = f := ext fun _ ↦ rfl

end Basic

end TenseHeytingHom

/-- Bundled isomorphism of tense H-algebras. -/
structure TenseHeytingEquiv (A B : Type*) [TenseHeytingAlgebra A] [TenseHeytingAlgebra B]
    extends A ≃o B where
  /-- Preservation of `tenseG`. -/
  map_tenseG' (a : A) :
    toFun (TenseHeytingAlgebra.tenseG a) = TenseHeytingAlgebra.tenseG (toFun a)
  /-- Preservation of `tenseH`. -/
  map_tenseH' (a : A) :
    toFun (TenseHeytingAlgebra.tenseH a) = TenseHeytingAlgebra.tenseH (toFun a)
  /-- Preservation of `tenseF`. -/
  map_tenseF' (a : A) :
    toFun (TenseHeytingAlgebra.tenseF a) = TenseHeytingAlgebra.tenseF (toFun a)
  /-- Preservation of `tenseP`. -/
  map_tenseP' (a : A) :
    toFun (TenseHeytingAlgebra.tenseP a) = TenseHeytingAlgebra.tenseP (toFun a)

namespace TenseHeytingEquiv

section Basic

variable {A B C : Type*} [TenseHeytingAlgebra A] [TenseHeytingAlgebra B] [TenseHeytingAlgebra C]

/-- Underlying order isomorphism of a `TenseHeytingEquiv`. -/
@[expose] def toOrderIso (e : TenseHeytingEquiv A B) : A ≃o B := e.toRelIso

/-- `EquivLike` instance for `TenseHeytingEquiv`. -/
instance instEquivLike : EquivLike (TenseHeytingEquiv A B) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr; exact RelIso.ext (congrFun h₁)

/-- `OrderIsoClass` instance for `TenseHeytingEquiv`. -/
instance instOrderIsoClass : OrderIsoClass (TenseHeytingEquiv A B) A B where
  map_le_map_iff e _ _ := e.map_rel_iff'

/-- `TenseHeytingHomClass` instance for `TenseHeytingEquiv`. -/
instance instTenseHeytingHomClass :
    TenseHeytingHomClass (TenseHeytingEquiv A B) A B where
  map_tenseG e := e.map_tenseG'
  map_tenseH e := e.map_tenseH'
  map_tenseF e := e.map_tenseF'
  map_tenseP e := e.map_tenseP'

/-- Two tense H-isomorphisms are equal iff they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : TenseHeytingEquiv A B} (h : ∀ a, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] lemma toOrderIso_apply (e : TenseHeytingEquiv A B) (a : A) :
    e.toOrderIso a = e a := rfl
@[simp, grind =] lemma map_tenseG (e : TenseHeytingEquiv A B) (a : A) :
    e (TenseHeytingAlgebra.tenseG a) = TenseHeytingAlgebra.tenseG (e a) := e.map_tenseG' a
@[simp, grind =] lemma map_tenseH (e : TenseHeytingEquiv A B) (a : A) :
    e (TenseHeytingAlgebra.tenseH a) = TenseHeytingAlgebra.tenseH (e a) := e.map_tenseH' a
@[simp, grind =] lemma map_tenseF (e : TenseHeytingEquiv A B) (a : A) :
    e (TenseHeytingAlgebra.tenseF a) = TenseHeytingAlgebra.tenseF (e a) := e.map_tenseF' a
@[simp, grind =] lemma map_tenseP (e : TenseHeytingEquiv A B) (a : A) :
    e (TenseHeytingAlgebra.tenseP a) = TenseHeytingAlgebra.tenseP (e a) := e.map_tenseP' a

/-- Underlying `TenseHeytingHom` of a `TenseHeytingEquiv`. -/
@[expose] def toTenseHeytingHom (e : TenseHeytingEquiv A B) : TenseHeytingHom A B where
  toFun := e
  map_sup' := map_sup e
  map_inf' := map_inf e
  map_bot' := map_bot e
  map_himp' := map_himp e
  map_tenseG' := e.map_tenseG'
  map_tenseH' := e.map_tenseH'
  map_tenseF' := e.map_tenseF'
  map_tenseP' := e.map_tenseP'

@[simp, grind =] lemma toTenseHeytingHom_apply (e : TenseHeytingEquiv A B) (a : A) :
    e.toTenseHeytingHom a = e a := rfl

variable (A) in
/-- Identity isomorphism of tense H-algebras. -/
@[expose] def refl : TenseHeytingEquiv A A where
  toRelIso := OrderIso.refl A
  map_tenseG' _ := rfl
  map_tenseH' _ := rfl
  map_tenseF' _ := rfl
  map_tenseP' _ := rfl

@[simp, grind =] lemma refl_apply (a : A) : refl A a = a := rfl

/-- Inverse isomorphism of tense H-algebras. -/
@[expose] def symm (e : TenseHeytingEquiv A B) : TenseHeytingEquiv B A where
  toRelIso := e.toRelIso.symm
  map_tenseG' b := by
    apply EquivLike.injective e
    have h1 : ∀ y : B, e (e.toRelIso.symm y) = y := e.right_inv
    have h2 : ∀ x : A, e (TenseHeytingAlgebra.tenseG x) = TenseHeytingAlgebra.tenseG (e x) :=
      e.map_tenseG
    change e (e.toRelIso.symm (TenseHeytingAlgebra.tenseG b)) =
      e (TenseHeytingAlgebra.tenseG (e.toRelIso.symm b))
    rw [h1, h2, h1]
  map_tenseH' b := by
    apply EquivLike.injective e
    have h1 : ∀ y : B, e (e.toRelIso.symm y) = y := e.right_inv
    have h2 : ∀ x : A, e (TenseHeytingAlgebra.tenseH x) = TenseHeytingAlgebra.tenseH (e x) :=
      e.map_tenseH
    change e (e.toRelIso.symm (TenseHeytingAlgebra.tenseH b)) =
      e (TenseHeytingAlgebra.tenseH (e.toRelIso.symm b))
    rw [h1, h2, h1]
  map_tenseF' b := by
    apply EquivLike.injective e
    have h1 : ∀ y : B, e (e.toRelIso.symm y) = y := e.right_inv
    have h2 : ∀ x : A, e (TenseHeytingAlgebra.tenseF x) = TenseHeytingAlgebra.tenseF (e x) :=
      e.map_tenseF
    change e (e.toRelIso.symm (TenseHeytingAlgebra.tenseF b)) =
      e (TenseHeytingAlgebra.tenseF (e.toRelIso.symm b))
    rw [h1, h2, h1]
  map_tenseP' b := by
    apply EquivLike.injective e
    have h1 : ∀ y : B, e (e.toRelIso.symm y) = y := e.right_inv
    have h2 : ∀ x : A, e (TenseHeytingAlgebra.tenseP x) = TenseHeytingAlgebra.tenseP (e x) :=
      e.map_tenseP
    change e (e.toRelIso.symm (TenseHeytingAlgebra.tenseP b)) =
      e (TenseHeytingAlgebra.tenseP (e.toRelIso.symm b))
    rw [h1, h2, h1]

@[simp, grind =] lemma symm_apply_apply (e : TenseHeytingEquiv A B) (a : A) :
    e.symm (e a) = a := e.left_inv a
@[simp, grind =] lemma apply_symm_apply (e : TenseHeytingEquiv A B) (b : B) :
    e (e.symm b) = b := e.right_inv b
@[simp, grind =] lemma symm_comp_toTenseHeytingHom (e : TenseHeytingEquiv A B) :
    e.symm.toTenseHeytingHom.comp e.toTenseHeytingHom = TenseHeytingHom.id A :=
  TenseHeytingHom.ext fun a ↦ e.symm_apply_apply a
@[simp, grind =] lemma toTenseHeytingHom_comp_symm (e : TenseHeytingEquiv A B) :
    e.toTenseHeytingHom.comp e.symm.toTenseHeytingHom = TenseHeytingHom.id B :=
  TenseHeytingHom.ext fun b ↦ e.apply_symm_apply b

/-- Composition of tense H-algebra isomorphisms. -/
@[expose] def trans (e₁ : TenseHeytingEquiv A B) (e₂ : TenseHeytingEquiv B C) :
    TenseHeytingEquiv A C where
  toRelIso := e₁.toRelIso.trans e₂.toRelIso
  map_tenseG' a := by
    have hc : ∀ x, (e₁.toRelIso.trans e₂.toRelIso).toFun x = e₂ (e₁ x) := fun _ ↦ rfl
    rw [hc, hc, e₁.map_tenseG, e₂.map_tenseG]
  map_tenseH' a := by
    have hc : ∀ x, (e₁.toRelIso.trans e₂.toRelIso).toFun x = e₂ (e₁ x) := fun _ ↦ rfl
    rw [hc, hc, e₁.map_tenseH, e₂.map_tenseH]
  map_tenseF' a := by
    have hc : ∀ x, (e₁.toRelIso.trans e₂.toRelIso).toFun x = e₂ (e₁ x) := fun _ ↦ rfl
    rw [hc, hc, e₁.map_tenseF, e₂.map_tenseF]
  map_tenseP' a := by
    have hc : ∀ x, (e₁.toRelIso.trans e₂.toRelIso).toFun x = e₂ (e₁ x) := fun _ ↦ rfl
    rw [hc, hc, e₁.map_tenseP, e₂.map_tenseP]

@[simp, grind =] lemma trans_apply (e₁ : TenseHeytingEquiv A B) (e₂ : TenseHeytingEquiv B C)
    (a : A) : (e₁.trans e₂) a = e₂ (e₁ a) := rfl

/-- Construct a `TenseHeytingEquiv` from a bijective `TenseHeytingHom`. -/
@[expose] noncomputable def ofBijective (k : TenseHeytingHom A B) (hk : Function.Bijective k) :
    TenseHeytingEquiv A B where
  toEquiv := Equiv.ofBijective k hk
  map_rel_iff' {a b} := by
    refine ⟨fun h ↦ ?_, fun h ↦ OrderHomClass.mono k h⟩
    change k a ≤ k b at h
    rw [← inf_eq_left]
    apply hk.1
    rw [map_inf, inf_eq_left.mpr h]
  map_tenseG' := k.map_tenseG
  map_tenseH' := k.map_tenseH
  map_tenseF' := k.map_tenseF
  map_tenseP' := k.map_tenseP

@[simp, grind =] lemma ofBijective_apply (k : TenseHeytingHom A B) (hk : Function.Bijective k)
    (a : A) : ofBijective k hk a = k a := rfl

end Basic

end TenseHeytingEquiv

/-- Bundled category `TenseHeytingCat` ($\mathbf{tHA}$) of tense H-algebras and their
homomorphisms. -/
structure TenseHeytingCat : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Tense H-algebra structure on `carrier`. -/
  [str : TenseHeytingAlgebra carrier]

namespace TenseHeytingCat

/-- Coercion from an object of `TenseHeytingCat` to its carrier type. -/
instance instCoeSort : CoeSort TenseHeytingCat.{u} (Type u) :=
  ⟨TenseHeytingCat.carrier⟩

attribute [coe] TenseHeytingCat.carrier

/-- `TenseHeytingAlgebra` instance on the carrier of an object in `TenseHeytingCat`. -/
instance instTenseHeytingAlgebra (A : TenseHeytingCat.{u}) : TenseHeytingAlgebra A := A.str

/-- Package a type with a `TenseHeytingAlgebra` instance as an object of `TenseHeytingCat`. -/
abbrev of (A : Type u) [TenseHeytingAlgebra A] : TenseHeytingCat.{u} := ⟨A⟩

lemma coe_of (A : Type u) [TenseHeytingAlgebra A] : (of A : Type u) = A := rfl

/-- Morphisms in `TenseHeytingCat`. -/
@[ext] structure Hom (A B : TenseHeytingCat.{u}) : Type u where
  /-- Underlying bundled tense H-homomorphism. -/
  hom' : TenseHeytingHom A B

/-- `Category` instance on `TenseHeytingCat`. -/
instance instCategory : Category TenseHeytingCat.{u} where
  Hom A B := Hom A B
  id A := ⟨TenseHeytingHom.id A⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

/-- `ConcreteCategory` instance on `TenseHeytingCat`. -/
instance instConcreteCategory :
    ConcreteCategory TenseHeytingCat.{u} (TenseHeytingHom · ·) where
  hom := Hom.hom'
  ofHom := Hom.mk

/-- Extract the underlying `TenseHeytingHom` from a morphism in `TenseHeytingCat`. -/
abbrev Hom.hom {A B : TenseHeytingCat.{u}} (f : Hom A B) : TenseHeytingHom A B :=
  ConcreteCategory.hom (C := TenseHeytingCat.{u}) f

/-- Lift a `TenseHeytingHom` to a morphism in `TenseHeytingCat`. -/
abbrev ofHom {A B : Type u} [TenseHeytingAlgebra A] [TenseHeytingAlgebra B]
    (f : TenseHeytingHom A B) : of A ⟶ of B :=
  ConcreteCategory.ofHom (C := TenseHeytingCat.{u}) f

lemma hom_ofHom {A B : Type u} [TenseHeytingAlgebra A] [TenseHeytingAlgebra B]
    (f : TenseHeytingHom A B) : (ofHom f).hom = f := rfl
lemma ofHom_apply {A B : Type u} [TenseHeytingAlgebra A] [TenseHeytingAlgebra B]
    (f : TenseHeytingHom A B) (a : A) : (ofHom f) a = f a := rfl
/-- Two morphisms in `TenseHeytingCat` are equal iff they agree pointwise. -/
@[ext] lemma ext {A B : TenseHeytingCat.{u}} {f g : A ⟶ B} (h : ∀ a : A, f a = g a) : f = g :=
  ConcreteCategory.hom_ext _ _ h
lemma hom_ext {A B : TenseHeytingCat.{u}} {f g : A ⟶ B} (h : f.hom = g.hom) : f = g := Hom.ext h
lemma hom_id {A : TenseHeytingCat.{u}} : (𝟙 A : A ⟶ A).hom = TenseHeytingHom.id A := rfl
lemma hom_comp {A B C : TenseHeytingCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl
lemma ofHom_id {A : Type u} [TenseHeytingAlgebra A] :
    ofHom (TenseHeytingHom.id A) = 𝟙 (of A) := rfl
lemma ofHom_comp {A B C : Type u} [TenseHeytingAlgebra A] [TenseHeytingAlgebra B]
    [TenseHeytingAlgebra C] (f : TenseHeytingHom A B) (g : TenseHeytingHom B C) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl
lemma ofHom_hom {A B : TenseHeytingCat.{u}} (f : A ⟶ B) : ofHom (Hom.hom f) = f := rfl

/-- Underlying `HeytAlg` object forgetting the negative tense operators. -/
@[expose] def toHeytAlg (A : TenseHeytingCat.{u}) : HeytAlg.{u} := HeytAlg.of A

/-- Construct an isomorphism in `TenseHeytingCat` from a `TenseHeytingEquiv`. -/
@[expose] def Iso.mk {A B : TenseHeytingCat.{u}} (e : TenseHeytingEquiv A B) : A ≅ B where
  hom := ofHom e.toTenseHeytingHom
  inv := ofHom e.symm.toTenseHeytingHom
  hom_inv_id := hom_ext e.symm_comp_toTenseHeytingHom
  inv_hom_id := hom_ext e.toTenseHeytingHom_comp_symm

@[simp] lemma Iso.mk_hom {A B : TenseHeytingCat.{u}} (e : TenseHeytingEquiv A B) :
    (Iso.mk e).hom = ofHom e.toTenseHeytingHom := rfl
@[simp] lemma Iso.mk_inv {A B : TenseHeytingCat.{u}} (e : TenseHeytingEquiv A B) :
    (Iso.mk e).inv = ofHom e.symm.toTenseHeytingHom := rfl

/-- Extract a `TenseHeytingEquiv` from an isomorphism in `TenseHeytingCat`. -/
noncomputable def Iso.toTenseHeytingEquiv {A B : TenseHeytingCat.{u}} (e : A ≅ B) :
    TenseHeytingEquiv A B :=
  TenseHeytingEquiv.ofBijective e.hom.hom
    ⟨fun x y hxy ↦ by
      have h' : (e.hom ≫ e.inv) x = (e.hom ≫ e.inv) y := congrArg (fun z ↦ e.inv z) hxy
      simpa using h',
     fun y ↦ ⟨e.inv y, by simp⟩⟩

@[simp, grind =] lemma Iso.toTenseHeytingEquiv_apply {A B : TenseHeytingCat.{u}} (e : A ≅ B)
    (a : A) : Iso.toTenseHeytingEquiv e a = e.hom a := by
  unfold Iso.toTenseHeytingEquiv
  rfl

end TenseHeytingCat

/-! ### Extreme example -/

section ExtremeExample

/-- On any Heyting algebra `A`, the extreme negative tense operators set `g = h` sending `⊤` to
`⊥` and all other elements to `⊤`, and `f = p` sending `⊥` to `⊤` and all other elements to `⊥`. -/
@[instance_reducible]
noncomputable def extremeTenseHeytingAlgebra (A : Type*) [HeytingAlgebra A] :
    TenseHeytingAlgebra A := by
  classical
  exact
    { toHeytingAlgebra := inferInstance
      tenseG := fun x ↦ if x = ⊤ then ⊥ else ⊤
      tenseH := fun x ↦ if x = ⊤ then ⊥ else ⊤
      tenseF := fun x ↦ if x = ⊥ then ⊤ else ⊥
      tenseP := fun x ↦ if x = ⊥ then ⊤ else ⊥
      tenseG_top := by simp
      tenseH_top := by simp
      tenseF_bot := by simp
      tenseP_bot := by simp
      tenseG_inf := fun x y ↦ by
        by_cases hx : x = ⊤ <;> by_cases hy : y = ⊤ <;> simp [hx, hy]
      tenseH_inf := fun x y ↦ by
        by_cases hx : x = ⊤ <;> by_cases hy : y = ⊤ <;> simp [hx, hy]
      tenseF_sup := fun x y ↦ by
        by_cases hx : x = ⊥ <;> by_cases hy : y = ⊥ <;> simp [hx, hy]
      tenseP_sup := fun x y ↦ by
        by_cases hx : x = ⊥ <;> by_cases hy : y = ⊥ <;> simp [hx, hy]
      tenseG_tenseH_le := fun x ↦ by
        by_cases hx : x = ⊤
        · subst hx; simp
        · simp [hx]
      tenseH_tenseG_le := fun x ↦ by
        by_cases hx : x = ⊤
        · subst hx; simp
        · simp [hx]
      le_tenseP_tenseF := fun x ↦ by
        by_cases hx : x = ⊥
        · subst hx; simp
        · simp [hx]
      le_tenseF_tenseP := fun x ↦ by
        by_cases hx : x = ⊥
        · subst hx; simp
        · simp [hx]
      tenseG_inf_tenseF_le_tenseG_sup := fun x y ↦ by
        by_cases hx : x = ⊤ <;> by_cases hy : y = ⊥ <;> simp [hx, hy]
      tenseH_inf_tenseP_le_tenseH_sup := fun x y ↦ by
        by_cases hx : x = ⊤ <;> by_cases hy : y = ⊥ <;> simp [hx, hy]
      tenseF_inf_le_tenseF_sup_tenseG := fun x y ↦ by
        by_cases hx : x = ⊥ <;> by_cases hy : y = ⊤ <;> simp [hx, hy]
      tenseP_inf_le_tenseP_sup_tenseH := fun x y ↦ by
        by_cases hx : x = ⊥ <;> by_cases hy : y = ⊤ <;> simp [hx, hy] }

@[simp, grind =] lemma extremeTenseHeytingAlgebra_tenseG {A : Type*} [HeytingAlgebra A] (x : A) :
    @TenseHeytingAlgebra.tenseG A (extremeTenseHeytingAlgebra A) x =
      @ite A (x = ⊤) (Classical.propDecidable _) ⊥ ⊤ := by
  classical unfold extremeTenseHeytingAlgebra; rfl

@[simp, grind =] lemma extremeTenseHeytingAlgebra_tenseH {A : Type*} [HeytingAlgebra A] (x : A) :
    @TenseHeytingAlgebra.tenseH A (extremeTenseHeytingAlgebra A) x =
      @ite A (x = ⊤) (Classical.propDecidable _) ⊥ ⊤ := by
  classical unfold extremeTenseHeytingAlgebra; rfl

@[simp, grind =] lemma extremeTenseHeytingAlgebra_tenseF {A : Type*} [HeytingAlgebra A] (x : A) :
    @TenseHeytingAlgebra.tenseF A (extremeTenseHeytingAlgebra A) x =
      @ite A (x = ⊥) (Classical.propDecidable _) ⊤ ⊥ := by
  classical unfold extremeTenseHeytingAlgebra; rfl

@[simp, grind =] lemma extremeTenseHeytingAlgebra_tenseP {A : Type*} [HeytingAlgebra A] (x : A) :
    @TenseHeytingAlgebra.tenseP A (extremeTenseHeytingAlgebra A) x =
      @ite A (x = ⊥) (Classical.propDecidable _) ⊤ ⊥ := by
  classical unfold extremeTenseHeytingAlgebra; rfl

@[simp] lemma extremeTenseHeytingAlgebra_toHeytingAlgebra (A : Type*)
    [inst : HeytingAlgebra A] :
    (extremeTenseHeytingAlgebra A).toHeytingAlgebra = inst := by
  unfold extremeTenseHeytingAlgebra; rfl

end ExtremeExample

/-! ### Relational complex algebra on `Set X` (`\label{g,h,f,p}`) -/

section RelationalAlgebra

/-- Future negative existential operator $g_R(U) = \{x \in X \mid R(x) \cap (X \setminus U) \neq
\emptyset\}$. -/
def relG {X : Type*} (R : X → X → Prop) (U : Set X) : Set X :=
  {x : X | ∃ y : X, R x y ∧ y ∉ U}

/-- Past negative existential operator $h_R(U) = \{x \in X \mid R^{-1}(x) \cap (X \setminus U)
\neq \emptyset\}$. -/
def relH {X : Type*} (R : X → X → Prop) (U : Set X) : Set X :=
  {x : X | ∃ y : X, R y x ∧ y ∉ U}

/-- Future negative universal operator $f_R(U) = \{x \in X \mid R(x) \subseteq X \setminus U\}$. -/
def relF {X : Type*} (R : X → X → Prop) (U : Set X) : Set X :=
  {x : X | ∀ y : X, R x y → y ∉ U}

/-- Past negative universal operator $p_R(U) = \{x \in X \mid R^{-1}(x) \subseteq X \setminus
U\}$. -/
def relP {X : Type*} (R : X → X → Prop) (U : Set X) : Set X :=
  {x : X | ∀ y : X, R y x → y ∉ U}

lemma relG_def {X : Type*} (R : X → X → Prop) (U : Set X) :
    relG R U = {x : X | ∃ y : X, R x y ∧ y ∉ U} := by rw [relG]
lemma relH_def {X : Type*} (R : X → X → Prop) (U : Set X) :
    relH R U = {x : X | ∃ y : X, R y x ∧ y ∉ U} := by rw [relH]
lemma relF_def {X : Type*} (R : X → X → Prop) (U : Set X) :
    relF R U = {x : X | ∀ y : X, R x y → y ∉ U} := by rw [relF]
lemma relP_def {X : Type*} (R : X → X → Prop) (U : Set X) :
    relP R U = {x : X | ∀ y : X, R y x → y ∉ U} := by rw [relP]

@[simp, grind =] lemma mem_relG_iff {X : Type*} {R : X → X → Prop} {U : Set X} {x : X} :
    x ∈ relG R U ↔ ∃ y : X, R x y ∧ y ∉ U := by rw [relG]; rfl
@[simp, grind =] lemma mem_relH_iff {X : Type*} {R : X → X → Prop} {U : Set X} {x : X} :
    x ∈ relH R U ↔ ∃ y : X, R y x ∧ y ∉ U := by rw [relH]; rfl
@[simp, grind =] lemma mem_relF_iff {X : Type*} {R : X → X → Prop} {U : Set X} {x : X} :
    x ∈ relF R U ↔ ∀ y : X, R x y → y ∉ U := by rw [relF]; rfl
@[simp, grind =] lemma mem_relP_iff {X : Type*} {R : X → X → Prop} {U : Set X} {x : X} :
    x ∈ relP R U ↔ ∀ y : X, R y x → y ∉ U := by rw [relP]; rfl

/-- Complex negative tense Heyting algebra on `Set X` induced by a binary relation `R`. -/
@[instance_reducible]
def relTenseHeytingAlgebra {X : Type*} (R : X → X → Prop) : TenseHeytingAlgebra (Set X) where
  tenseG := relG R
  tenseH := relH R
  tenseF := relF R
  tenseP := relP R
  tenseG_top := by ext x; simp
  tenseH_top := by ext x; simp
  tenseF_bot := by ext x; simp
  tenseP_bot := by ext x; simp
  tenseG_inf U V := by
    ext x
    simp only [mem_relG_iff, Set.mem_inter_iff, Set.mem_union]
    exact ⟨fun ⟨y, hxy, hy⟩ ↦ by
      by_cases hyU : y ∈ U
      · exact Or.inr ⟨y, hxy, fun hyV ↦ hy ⟨hyU, hyV⟩⟩
      · exact Or.inl ⟨y, hxy, hyU⟩,
      fun h ↦ h.elim (fun ⟨y, hxy, hyU⟩ ↦ ⟨y, hxy, fun hmem ↦ hyU hmem.1⟩)
        (fun ⟨y, hxy, hyV⟩ ↦ ⟨y, hxy, fun hmem ↦ hyV hmem.2⟩)⟩
  tenseH_inf U V := by
    ext x
    simp only [mem_relH_iff, Set.mem_inter_iff, Set.mem_union]
    exact ⟨fun ⟨y, hyx, hy⟩ ↦ by
      by_cases hyU : y ∈ U
      · exact Or.inr ⟨y, hyx, fun hyV ↦ hy ⟨hyU, hyV⟩⟩
      · exact Or.inl ⟨y, hyx, hyU⟩,
      fun h ↦ h.elim (fun ⟨y, hyx, hyU⟩ ↦ ⟨y, hyx, fun hmem ↦ hyU hmem.1⟩)
        (fun ⟨y, hyx, hyV⟩ ↦ ⟨y, hyx, fun hmem ↦ hyV hmem.2⟩)⟩
  tenseF_sup U V := by
    ext x
    simp only [mem_relF_iff, Set.mem_union, not_or, Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨fun y hxy hyU ↦ (h y hxy).1 hyU, fun y hxy hyV ↦ (h y hxy).2 hyV⟩,
      fun h y hxy ↦ ⟨h.1 y hxy, h.2 y hxy⟩⟩
  tenseP_sup U V := by
    ext x
    simp only [mem_relP_iff, Set.mem_union, not_or, Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨fun y hyx hyU ↦ (h y hyx).1 hyU, fun y hyx hyV ↦ (h y hyx).2 hyV⟩,
      fun h y hyx ↦ ⟨h.1 y hyx, h.2 y hyx⟩⟩
  tenseG_tenseH_le U x hx := by
    obtain ⟨y, hxy, hy⟩ := hx
    by_contra hxU
    exact hy ⟨x, hxy, hxU⟩
  tenseH_tenseG_le U x hx := by
    obtain ⟨y, hyx, hy⟩ := hx
    by_contra hxU
    exact hy ⟨x, hyx, hxU⟩
  le_tenseP_tenseF U x hx y hyx hF := hF x hyx hx
  le_tenseF_tenseP U x hx y hxy hP := hP x hxy hx
  tenseG_inf_tenseF_le_tenseG_sup U V x hx := by
    obtain ⟨⟨y, hxy, hyU⟩, hyF⟩ := hx
    exact ⟨y, hxy, fun hmem ↦ hmem.elim hyU (hyF y hxy)⟩
  tenseH_inf_tenseP_le_tenseH_sup U V x hx := by
    obtain ⟨⟨y, hyx, hyU⟩, hyP⟩ := hx
    exact ⟨y, hyx, fun hmem ↦ hmem.elim hyU (hyP y hyx)⟩
  tenseF_inf_le_tenseF_sup_tenseG U V x hx := by
    by_cases hU : ∀ y, R x y → y ∉ U
    · exact Or.inl hU
    · obtain ⟨y, hxy, hyU⟩ : ∃ y, R x y ∧ y ∈ U := by
        by_contra hno
        exact hU fun y hxy hyU ↦ hno ⟨y, hxy, hyU⟩
      refine Or.inr ⟨y, hxy, fun hyV ↦ hx y hxy ⟨hyU, hyV⟩⟩
  tenseP_inf_le_tenseP_sup_tenseH U V x hx := by
    by_cases hU : ∀ y, R y x → y ∉ U
    · exact Or.inl hU
    · obtain ⟨y, hyx, hyU⟩ : ∃ y, R y x ∧ y ∈ U := by
        by_contra hno
        exact hU fun y hyx hyU ↦ hno ⟨y, hyx, hyU⟩
      refine Or.inr ⟨y, hyx, fun hyV ↦ hx y hyx ⟨hyU, hyV⟩⟩

@[simp] lemma relTenseHeytingAlgebra_tenseG {X : Type*} (R : X → X → Prop)
    (U : Set X) :
    @TenseHeytingAlgebra.tenseG (Set X) (relTenseHeytingAlgebra R) U = relG R U := by
  unfold relTenseHeytingAlgebra; rfl

@[simp] lemma relTenseHeytingAlgebra_tenseH {X : Type*} (R : X → X → Prop)
    (U : Set X) :
    @TenseHeytingAlgebra.tenseH (Set X) (relTenseHeytingAlgebra R) U = relH R U := by
  unfold relTenseHeytingAlgebra; rfl

@[simp] lemma relTenseHeytingAlgebra_tenseF {X : Type*} (R : X → X → Prop)
    (U : Set X) :
    @TenseHeytingAlgebra.tenseF (Set X) (relTenseHeytingAlgebra R) U = relF R U := by
  unfold relTenseHeytingAlgebra; rfl

@[simp] lemma relTenseHeytingAlgebra_tenseP {X : Type*} (R : X → X → Prop)
    (U : Set X) :
    @TenseHeytingAlgebra.tenseP (Set X) (relTenseHeytingAlgebra R) U = relP R U := by
  unfold relTenseHeytingAlgebra; rfl

@[simp] lemma relTenseHeytingAlgebra_toHeytingAlgebra {X : Type*} (R : X → X → Prop) :
    (relTenseHeytingAlgebra R).toHeytingAlgebra = inferInstanceAs (HeytingAlgebra (Set X)) := by
  unfold relTenseHeytingAlgebra; rfl

end RelationalAlgebra

/-! ### Non-Boolean 6-element witness (`\label{ej2}`, Figure `\ref{Fig1}`, and Remark) -/

/-- Six-element non-Boolean Heyting poset (`0, a, b, c, d, 1`). -/
inductive Fig1 : Type
  | zero | a | b | c | d | one
  deriving DecidableEq

namespace Fig1

/-- Explicit Hasse order on `Fig1`: `0 < a < c < 1`, `0 < b < c < 1`, `b < d < 1`. -/
def le (x y : Fig1) : Bool :=
  match x, y with
  | zero, _ => true
  | _, one => true
  | a, a | a, c => true
  | b, b | b, c | b, d => true
  | c, c => true
  | d, d => true
  | _, _ => false

/-- Ordering relation on `Fig1`. -/
instance instLE : LE Fig1 := ⟨fun x y ↦ le x y = true⟩

/-- Decidability of the ordering on `Fig1`. -/
instance instDecidableLE (x y : Fig1) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (le x y = true))

/-- Finiteness witness on `Fig1`. -/
instance instFintype : Fintype Fig1 where
  elems := {zero, a, b, c, d, one}
  complete x := by cases x <;> decide

/-- Nontriviality of `Fig1`. -/
instance instNontrivial : Nontrivial Fig1 := ⟨⟨zero, one, by decide⟩⟩

/-- Binary join on `Fig1`. -/
def supOp (x y : Fig1) : Fig1 :=
  match x, y with
  | zero, z | z, zero => z
  | one, _ | _, one => one
  | a, a => a
  | a, b | b, a | a, c | c, a | b, c | c, b | c, c => c
  | b, b => b
  | b, d | d, b | d, d => d
  | a, d | d, a | c, d | d, c => one

/-- Binary meet on `Fig1`. -/
def infOp (x y : Fig1) : Fig1 :=
  match x, y with
  | one, z | z, one => z
  | zero, _ | _, zero => zero
  | a, a | a, c | c, a => a
  | b, b | b, c | c, b | b, d | d, b | c, d | d, c => b
  | c, c => c
  | d, d => d
  | a, b | b, a | a, d | d, a => zero

/-- Relative pseudocomplement on `Fig1`. -/
def himpOp (x y : Fig1) : Fig1 :=
  match x, y with
  | zero, _ => one
  | _, one => one
  | a, zero => d
  | b, zero => a
  | c, zero => zero
  | d, zero => a
  | one, z => z
  | a, a | a, c => one
  | a, b => d
  | a, d => d
  | b, a => a
  | b, b | b, c | b, d => one
  | c, a => a
  | c, b => d
  | c, c => one
  | c, d => d
  | d, a => a
  | d, b => c
  | d, c => c
  | d, d => one

/-- Heyting algebra structure on the 6-element poset `Fig1`. -/
instance instHeytingAlgebra : HeytingAlgebra Fig1 where
  sup := supOp
  inf := infOp
  himp := himpOp
  compl x := himpOp x zero
  top := one
  bot := zero
  le_refl x := by cases x <;> decide
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide
  le_top x := by cases x <;> decide
  bot_le x := by cases x <;> decide
  le_himp_iff x y z := by cases x <;> cases y <;> cases z <;> decide
  himp_bot x := by cases x <;> decide

/-- Negative tense operator `g` on `Fig1`. -/
def gTab : Fig1 → Fig1 | zero => d | a => d | b => d | c => b | d => d | one => zero
/-- Negative tense operator `h` on `Fig1`. -/
def hTab : Fig1 → Fig1 | zero => one | a => one | b => c | c => c | d => zero | one => zero
/-- Negative tense operator `f` on `Fig1`. -/
def fTab : Fig1 → Fig1 | zero => one | a => a | b => c | c => a | d => a | one => a
/-- Negative tense operator `p` on `Fig1`. -/
def pTab : Fig1 → Fig1 | zero => one | a => one | b => b | c => b | d => zero | one => zero

/-- Tense H-algebra structure on `Fig1`. -/
instance instTenseHeytingAlgebra : TenseHeytingAlgebra Fig1 where
  tenseG := gTab
  tenseH := hTab
  tenseF := fTab
  tenseP := pTab
  tenseG_top := by decide
  tenseH_top := by decide
  tenseF_bot := by decide
  tenseP_bot := by decide
  tenseG_inf x y := by cases x <;> cases y <;> decide
  tenseH_inf x y := by cases x <;> cases y <;> decide
  tenseF_sup x y := by cases x <;> cases y <;> decide
  tenseP_sup x y := by cases x <;> cases y <;> decide
  tenseG_tenseH_le x := by cases x <;> decide
  tenseH_tenseG_le x := by cases x <;> decide
  le_tenseP_tenseF x := by cases x <;> decide
  le_tenseF_tenseP x := by cases x <;> decide
  tenseG_inf_tenseF_le_tenseG_sup x y := by cases x <;> cases y <;> decide
  tenseH_inf_tenseP_le_tenseH_sup x y := by cases x <;> cases y <;> decide
  tenseF_inf_le_tenseF_sup_tenseG x y := by cases x <;> cases y <;> decide
  tenseP_inf_le_tenseP_sup_tenseH x y := by cases x <;> cases y <;> decide

@[simp] lemma instTenseHeytingAlgebra_toHeytingAlgebra :
    Fig1.instTenseHeytingAlgebra.toHeytingAlgebra = Fig1.instHeytingAlgebra := by
  unfold instTenseHeytingAlgebra; rfl

/-- `Fig1` is not Boolean: `b ⊔ bᶜ = c ≠ ⊤`. -/
theorem not_em : b ⊔ bᶜ ≠ ⊤ := by decide

/-- In `Fig1`, `(tenseG bᶜ)ᶜ = a` and `a ≠ tenseF b`. -/
theorem tenseF_b_ne_compl_tenseG_compl :
    (TenseHeytingAlgebra.tenseG (bᶜ))ᶜ = a ∧ a ≠ TenseHeytingAlgebra.tenseF b := by
  decide

/-- In `Fig1`, `(tenseH bᶜ)ᶜ = 0` and `0 ≠ tenseP b`. -/
theorem tenseP_b_ne_compl_tenseH_compl :
    (TenseHeytingAlgebra.tenseH (bᶜ))ᶜ = zero ∧ zero ≠ TenseHeytingAlgebra.tenseP b := by
  decide

end Fig1

/-! ### Preimage ideals and filters (Lemma `\label{lemma2}`) -/

section PreimageFiltersIdeals

variable {A : Type*} [TenseHeytingAlgebra A]

/-- If `S` is a filter of `A`, then `tenseF ⁻¹' S` is an order ideal of `A`. -/
theorem preimage_tenseF_isIdeal (S : Order.PFilter A) :
    Order.IsIdeal (TenseHeytingAlgebra.tenseF ⁻¹' (S : Set A)) where
  IsLowerSet _ _ hxy hx := S.mem_of_le (TenseHeytingAlgebra.tenseF_anti hxy) hx
  Nonempty := ⟨⊥, by simp [S.top_mem]⟩
  Directed x hx y hy := ⟨x ⊔ y, by
    change TenseHeytingAlgebra.tenseF (x ⊔ y) ∈ S
    rw [TenseHeytingAlgebra.tenseF_sup]
    exact S.inf_mem hx hy, le_sup_left, le_sup_right⟩

/-- If `S` is a filter of `A`, then `tenseP ⁻¹' S` is an order ideal of `A`. -/
theorem preimage_tenseP_isIdeal (S : Order.PFilter A) :
    Order.IsIdeal (TenseHeytingAlgebra.tenseP ⁻¹' (S : Set A)) where
  IsLowerSet _ _ hxy hx := S.mem_of_le (TenseHeytingAlgebra.tenseP_anti hxy) hx
  Nonempty := ⟨⊥, by simp [S.top_mem]⟩
  Directed x hx y hy := ⟨x ⊔ y, by
    change TenseHeytingAlgebra.tenseP (x ⊔ y) ∈ S
    rw [TenseHeytingAlgebra.tenseP_sup]
    exact S.inf_mem hx hy, le_sup_left, le_sup_right⟩

/-- Bundled `Order.Ideal` for `tenseF ⁻¹' S` when `S` is a filter. -/
def preimageTenseFIdeal (S : Order.PFilter A) : Order.Ideal A :=
  (preimage_tenseF_isIdeal S).toIdeal

/-- Bundled `Order.Ideal` for `tenseP ⁻¹' S` when `S` is a filter. -/
def preimageTensePIdeal (S : Order.PFilter A) : Order.Ideal A :=
  (preimage_tenseP_isIdeal S).toIdeal

@[simp, grind =] lemma mem_preimageTenseFIdeal_iff {S : Order.PFilter A} {a : A} :
    a ∈ preimageTenseFIdeal S ↔ TenseHeytingAlgebra.tenseF a ∈ S := by
  rw [preimageTenseFIdeal]; rfl

@[simp, grind =] lemma mem_preimageTensePIdeal_iff {S : Order.PFilter A} {a : A} :
    a ∈ preimageTensePIdeal S ↔ TenseHeytingAlgebra.tenseP a ∈ S := by
  rw [preimageTensePIdeal]; rfl

/-- If `S` is a prime filter of `A`, then `(tenseG ⁻¹' S)ᶜ` is a filter of `A`. -/
theorem compl_preimage_tenseG_isPFilter (S : Order.PFilter A) [S.IsPrime] :
    Order.IsPFilter (TenseHeytingAlgebra.tenseG ⁻¹' (S : Set A))ᶜ :=
  Order.IsPFilter.of_def
    ⟨⊤, by simp [Order.PFilter.bot_notMem S]⟩
    (fun x hx y hy ↦ ⟨x ⊓ y, fun hinf ↦ by
      change TenseHeytingAlgebra.tenseG (x ⊓ y) ∈ S at hinf
      rw [TenseHeytingAlgebra.tenseG_inf, Order.PFilter.sup_mem_iff] at hinf
      exact hinf.elim hx hy, inf_le_left, inf_le_right⟩)
    (fun hxy hx hmem ↦ hx (S.mem_of_le (TenseHeytingAlgebra.tenseG_anti hxy) hmem))

/-- If `S` is a prime filter of `A`, then `(tenseH ⁻¹' S)ᶜ` is a filter of `A`. -/
theorem compl_preimage_tenseH_isPFilter (S : Order.PFilter A) [S.IsPrime] :
    Order.IsPFilter (TenseHeytingAlgebra.tenseH ⁻¹' (S : Set A))ᶜ :=
  Order.IsPFilter.of_def
    ⟨⊤, by simp [Order.PFilter.bot_notMem S]⟩
    (fun x hx y hy ↦ ⟨x ⊓ y, fun hinf ↦ by
      change TenseHeytingAlgebra.tenseH (x ⊓ y) ∈ S at hinf
      rw [TenseHeytingAlgebra.tenseH_inf, Order.PFilter.sup_mem_iff] at hinf
      exact hinf.elim hx hy, inf_le_left, inf_le_right⟩)
    (fun hxy hx hmem ↦ hx (S.mem_of_le (TenseHeytingAlgebra.tenseH_anti hxy) hmem))

/-- Bundled `Order.PFilter` for `(tenseG ⁻¹' S)ᶜ` when `S` is a prime filter. -/
def complPreimageTenseGPFilter (S : Order.PFilter A) [S.IsPrime] : Order.PFilter A :=
  (compl_preimage_tenseG_isPFilter S).toPFilter

/-- Bundled `Order.PFilter` for `(tenseH ⁻¹' S)ᶜ` when `S` is a prime filter. -/
def complPreimageTenseHPFilter (S : Order.PFilter A) [S.IsPrime] : Order.PFilter A :=
  (compl_preimage_tenseH_isPFilter S).toPFilter

@[simp, grind =] lemma mem_complPreimageTenseGPFilter_iff {S : Order.PFilter A} [S.IsPrime]
    {a : A} : a ∈ complPreimageTenseGPFilter S ↔ TenseHeytingAlgebra.tenseG a ∉ S := by
  rw [complPreimageTenseGPFilter]; rfl

@[simp, grind =] lemma mem_complPreimageTenseHPFilter_iff {S : Order.PFilter A} [S.IsPrime]
    {a : A} : a ∈ complPreimageTenseHPFilter S ↔ TenseHeytingAlgebra.tenseH a ∉ S := by
  rw [complPreimageTenseHPFilter]; rfl

end PreimageFiltersIdeals

end Papers.arxiv_2212_14756
