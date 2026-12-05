module

/- Source paper attribution (adapted work):
   Adapted from: Huarong Zhang and Dongsheng Zhao, "The Sheaf Representation of Residuated
   Lattices", arXiv:2211.15922 (v2), https://arxiv.org/abs/2211.15922 (ENTICS Vol. 2, 2023,
   entics:10399, https://doi.org/10.46298/entics.10399). Copyright (c) 2022-2023 H. Zhang,
   D. Zhao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source paper;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Logic.Substructural.ResiduatedIdeal.Basic
public import PaperLib.Order.Frame.Regular
public import Mathlib.Order.CompactlyGenerated.Basic

/-!
# Bounded Commutative Residuated Lattices, Filters, and Quotient Residuated Lattices

This module formalizes the algebraic foundations of bounded commutative residuated lattices, their
morphisms and isomorphisms, deductive filters, the complete lattice of filters, directed unions and
compactness of principal filters, and quotient residuated lattices `L / F`.

It reuses the canonical upstream class `BoundedCommResiduatedLattice` (and its instances on `PUnit`,
`Bool`, products, `MVAlgebra.AsResiduatedLattice`, `BLAlgebra`, `HeytingAlgebra`, and
`BooleanAlgebra`) from `PaperLib.Logic.ResiduatedIdeal.Basic` and the canonical way-below
relation `Order.WayBelow` from `PaperLib.Order.Frame.Regular`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2211_15922`:

- Residuation calculus helpers (`mul_le_iff_le_himp_right`, `mul_eq_one_iff`, `himp_top`,
  `le_himp`, `himp_mul_himp_le`, `himp_mono`, `himp_mul_himp_le_mul_himp_mul`,
  `himp_mul_himp_le_inf_himp_inf`, `himp_mul_himp_le_sup_himp_sup`,
  `himp_mul_himp_le_himp_himp`, `biresid_eq_one_iff`, `sup_mul_sup_le`, `pow_mono`, `sup_pow_le`)
  and paper-local Heyting wrapper `HeytingAsRL`.
- `ResiduatedLatticeHom`, `ResiduatedLatticeEquiv`: bundled morphisms and isomorphisms of bounded
  commutative residuated lattices.
- `IsResiduatedFilter`, `isResiduatedFilter_of_one_mem_and_mp`,
  `isResiduatedFilter_iff_one_mem_and_mp`: set-level filter predicate and its characterization via
  `1 ∈ F` and detachment.
- `ResiduatedFilter`, `ResiduatedFilter.span`, `ResiduatedFilter.principal`,
  `ResiduatedFilter.IsProper`, `ResiduatedFilter.wayBelow_principal_self`,
  `ResiduatedFilter.isCompactElement_principal`, `ResiduatedFilter.principal_inf_principal`,
  `ResiduatedFilter.mem_span_insert_iff`: bundled filters, complete lattice structure, directed
  unions, compactness of principal filters via `Order.WayBelow`, principal filter intersection, and
  element adjunction formula.
- `ResiduatedFilter.conRel`, `ResiduatedFilter.setoid`, `ResiduatedFilter.Quotient`,
  `ResiduatedFilter.Quotient.instBoundedCommResiduatedLattice`,
  `ResiduatedFilter.Quotient.mkHom`, `exists_nonidempotent_and_proper_filter_quotient`: filter
  congruence `≡_F`, quotient residuated lattice `L / F`, canonical quotient morphism, and concrete
  non-idempotent proper filter quotient witness.

## Source correspondence

Corresponds to
`The_sheaf_representations_of_residuated_lattices.tex`:

- Definition 2.1: upstream `BoundedCommResiduatedLattice`,
  `Papers.arxiv_2211_15922.mul_le_iff_le_himp_right`, canonical instances on products,
  MV-algebras, BL-algebras, and `Papers.arxiv_2211_15922.HeytingAsRL`.
- Definition 2.2: `Papers.arxiv_2211_15922.IsResiduatedFilter`,
  `Papers.arxiv_2211_15922.ResiduatedFilter`.
- Theorem 2.3: `Papers.arxiv_2211_15922.isResiduatedFilter_of_one_mem_and_mp`,
  `Papers.arxiv_2211_15922.isResiduatedFilter_iff_one_mem_and_mp`.
- Remark 2.4: `Papers.arxiv_2211_15922.ResiduatedFilter.IsProper`,
  `Papers.arxiv_2211_15922.ResiduatedFilter.span`,
  `Papers.arxiv_2211_15922.ResiduatedFilter.principal`,
  `Papers.arxiv_2211_15922.ResiduatedFilter.conRel`,
  `Papers.arxiv_2211_15922.ResiduatedFilter.Quotient`.
- Remark 2.5: `Papers.arxiv_2211_15922.ResiduatedFilter.isResiduatedFilter_iUnion_of_directed`,
  `Papers.arxiv_2211_15922.ResiduatedFilter.coe_iSup_of_directed`,
  `Papers.arxiv_2211_15922.ResiduatedFilter.isResiduatedFilter_sUnion_of_directedOn`,
  `Papers.arxiv_2211_15922.ResiduatedFilter.coe_sSup_of_directedOn`,
  upstream `Order.WayBelow`,
  `Papers.arxiv_2211_15922.ResiduatedFilter.wayBelow_principal_self`,
  `Papers.arxiv_2211_15922.ResiduatedFilter.isCompactElement_principal`.
- Lemma 2.6: `Papers.arxiv_2211_15922.ResiduatedFilter.Quotient.instBoundedCommResiduatedLattice`,
  `Papers.arxiv_2211_15922.ResiduatedFilter.Quotient.mkHom`.
- Remark 2.7: `Papers.arxiv_2211_15922.sup_mul_sup_le`,
  `Papers.arxiv_2211_15922.sup_pow_le`,
  `Papers.arxiv_2211_15922.ResiduatedFilter.principal_inf_principal`,
  `Papers.arxiv_2211_15922.ResiduatedFilter.coe_principal_inter_principal`.
- Definition 3.5: `Papers.arxiv_2211_15922.ResiduatedLatticeHom`,
  `Papers.arxiv_2211_15922.ResiduatedLatticeEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_15922

open PaperLib
open BoundedCommResiduatedLattice

/-! ### Section 1: Residuation Calculus and Heyting Wrapper -/

section Calculus
variable {L : Type*} [BoundedCommResiduatedLattice L]

/-- Right-hand residuation equivalence `x * y ≤ z ↔ x ≤ y ⇨ z`. -/
theorem mul_le_iff_le_himp_right {x y z : L} : x * y ≤ z ↔ x ≤ y ⇨ z := by
  rw [mul_comm, CommResiduatedLattice.mul_le_iff_le_himp]

/-- A product equals `1` if and only if both factors equal `1`. -/
theorem mul_eq_one_iff {x y : L} : x * y = 1 ↔ x = 1 ∧ y = 1 :=
  ⟨fun h ↦ ⟨one_le_iff.mp (h ▸ mul_le_left x y), one_le_iff.mp (h ▸ mul_le_right x y)⟩,
    fun ⟨hx, hy⟩ ↦ by rw [hx, hy, one_mul]⟩

/-- Residual implication into `⊤` equals `1`. -/
theorem himp_top (x : L) : x ⇨ ⊤ = 1 := himp_eq_one_iff.mpr le_top

/-- Every element lies below residual implication from any antecedent: `y ≤ x ⇨ y`. -/
theorem le_himp (x y : L) : y ≤ x ⇨ y :=
  CommResiduatedLattice.mul_le_iff_le_himp.mp (mul_le_right x y)

/-- Internal syllogism inequality `(x ⇨ y) * (y ⇨ z) ≤ x ⇨ z`. -/
theorem himp_mul_himp_le (x y z : L) : (x ⇨ y) * (y ⇨ z) ≤ x ⇨ z :=
  ResiduatedLattice.ldiv_mul_ldiv_le x y z

/-- Residual implication is antitone in its first argument and monotone in its second argument. -/
theorem himp_mono {a b c d : L} (hab : b ≤ a) (hcd : c ≤ d) : a ⇨ c ≤ b ⇨ d :=
  (himp_anti_left hab c).trans (himp_mono_right b hcd)

/-- Compatibility of residual implication with multiplication:
`(w ⇨ x) * (y ⇨ z) ≤ (w * y) ⇨ (x * z)`. -/
theorem himp_mul_himp_le_mul_himp_mul (w x y z : L) :
    (w ⇨ x) * (y ⇨ z) ≤ (w * y) ⇨ (x * z) := by
  rw [← CommResiduatedLattice.mul_le_iff_le_himp]
  calc
    w * y * ((w ⇨ x) * (y ⇨ z)) = (w * (w ⇨ x)) * (y * (y ⇨ z)) := by
      rw [mul_assoc w y _, ← mul_assoc y (w ⇨ x) _, mul_comm y (w ⇨ x),
        mul_assoc (w ⇨ x) y _, ← mul_assoc]
    _ ≤ x * z := ResiduatedLattice.mul_mono (CommResiduatedLattice.mul_himp_le w x)
        (CommResiduatedLattice.mul_himp_le y z)

/-- Compatibility of residual implication with binary meets:
`(w ⇨ x) * (y ⇨ z) ≤ (w ⊓ y) ⇨ (x ⊓ z)`. -/
theorem himp_mul_himp_le_inf_himp_inf (w x y z : L) :
    (w ⇨ x) * (y ⇨ z) ≤ (w ⊓ y) ⇨ (x ⊓ z) := by
  rw [← CommResiduatedLattice.mul_le_iff_le_himp]
  exact le_inf
    ((ResiduatedLattice.mul_mono inf_le_left (mul_le_left _ _)).trans
      (CommResiduatedLattice.mul_himp_le w x))
    ((ResiduatedLattice.mul_mono inf_le_right (mul_le_right _ _)).trans
      (CommResiduatedLattice.mul_himp_le y z))

/-- Compatibility of residual implication with binary joins:
`(w ⇨ x) * (y ⇨ z) ≤ (w ⊔ y) ⇨ (x ⊔ z)`. -/
theorem himp_mul_himp_le_sup_himp_sup (w x y z : L) :
    (w ⇨ x) * (y ⇨ z) ≤ (w ⊔ y) ⇨ (x ⊔ z) := by
  rw [← CommResiduatedLattice.mul_le_iff_le_himp, ResiduatedLattice.sup_mul]
  exact sup_le
    ((ResiduatedLattice.mul_mono le_rfl (mul_le_left _ _)).trans
      ((CommResiduatedLattice.mul_himp_le w x).trans le_sup_left))
    ((ResiduatedLattice.mul_mono le_rfl (mul_le_right _ _)).trans
      ((CommResiduatedLattice.mul_himp_le y z).trans le_sup_right))

/-- Compatibility of residual implication with nested implications:
`(x ⇨ w) * (y ⇨ z) ≤ (w ⇨ y) ⇨ (x ⇨ z)`. -/
theorem himp_mul_himp_le_himp_himp (w x y z : L) :
    (x ⇨ w) * (y ⇨ z) ≤ (w ⇨ y) ⇨ (x ⇨ z) := by
  rw [← CommResiduatedLattice.mul_le_iff_le_himp, ← mul_assoc, mul_comm (w ⇨ y) (x ⇨ w)]
  exact (ResiduatedLattice.mul_mono (himp_mul_himp_le x w y) le_rfl).trans (himp_mul_himp_le x y z)

/-- Multiplicative bi-residuation `(x ⇨ y) * (y ⇨ x)` equals `1` if and only if `x = y`. -/
theorem biresid_eq_one_iff {x y : L} : (x ⇨ y) * (y ⇨ x) = 1 ↔ x = y := by
  rw [mul_eq_one_iff, himp_eq_one_iff, himp_eq_one_iff, le_antisymm_iff]

/-- Join-multiplication subdistributivity `(x ⊔ y) * (x ⊔ z) ≤ x ⊔ y * z` in any bounded
commutative residuated lattice. -/
theorem sup_mul_sup_le (x y z : L) : (x ⊔ y) * (x ⊔ z) ≤ x ⊔ y * z := by
  rw [ResiduatedLattice.sup_mul]
  refine sup_le ((mul_le_left x (x ⊔ z)).trans le_sup_left) ?_
  rw [ResiduatedLattice.mul_sup]
  exact sup_le ((mul_le_right y x).trans le_sup_left) le_sup_right

/-- Monoid powers are order-preserving on the base: `a ≤ b` implies `a ^ n ≤ b ^ n`. -/
theorem pow_mono {a b : L} (h : a ≤ b) : ∀ n : ℕ, a ^ n ≤ b ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ, pow_succ]; exact ResiduatedLattice.mul_mono (pow_mono h n) h

/-- Join-power inequality `(x ⊔ y) ^ n ≤ x ⊔ y ^ n` for all `n : ℕ`. -/
theorem sup_pow_le (x y : L) : ∀ n : ℕ, (x ⊔ y) ^ n ≤ x ⊔ y ^ n
  | 0 => by rw [pow_zero, pow_zero]; exact le_sup_right
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact (ResiduatedLattice.mul_mono (sup_pow_le x y n) le_rfl).trans (sup_mul_sup_le x (y ^ n) y)

end Calculus

/-- Type wrapper equipping a Heyting algebra `H` with its canonical `BoundedCommResiduatedLattice`
structure `HeytingAlgebra.toBoundedCommResiduatedLattice H`, avoiding multiplication clashes with
other algebraic instances on `H` (such as `CommRing` on `Fin 3`). -/
def HeytingAsRL (H : Type*) : Type _ := H

namespace HeytingAsRL
/-- Canonical equivalence from `H` to `HeytingAsRL H`. -/
def toRL {H : Type*} : H ≃ HeytingAsRL H := Equiv.refl H
/-- Canonical equivalence from `HeytingAsRL H` to `H`. -/
def ofRL {H : Type*} : HeytingAsRL H ≃ H := Equiv.refl H

/-- Round-trip identity `toRL (ofRL x) = x`. -/
@[simp, grind =] theorem toRL_ofRL {H : Type*} (x : HeytingAsRL H) : toRL (ofRL x) = x := rfl
/-- Round-trip identity `ofRL (toRL x) = x`. -/
@[simp, grind =] theorem ofRL_toRL {H : Type*} (x : H) : ofRL (toRL x) = x := rfl

/-- `HeytingAsRL H` inherits nontriviality from `H`. -/
instance instNontrivial {H : Type*} [Nontrivial H] : Nontrivial (HeytingAsRL H) :=
  let ⟨x, y, hxy⟩ := exists_pair_ne H
  ⟨toRL x, toRL y, toRL.injective.ne hxy⟩

section Instances
variable {H : Type*} [HeytingAlgebra H]

/-- Canonical bounded commutative residuated lattice structure on `HeytingAsRL H` inherited from
`HeytingAlgebra.toBoundedCommResiduatedLattice H`. -/
instance instBoundedCommResiduatedLattice : BoundedCommResiduatedLattice (HeytingAsRL H) :=
  HeytingAlgebra.toBoundedCommResiduatedLattice H

/-- Order comparison on unwrapped elements agrees with `HeytingAsRL H`. -/
@[simp, grind =] theorem ofRL_le_iff {x y : HeytingAsRL H} : ofRL x ≤ ofRL y ↔ x ≤ y := Iff.rfl
/-- Unwrapping `⊥` in `HeytingAsRL H` gives `⊥`. -/
@[simp, grind =] theorem ofRL_bot : ofRL (⊥ : HeytingAsRL H) = ⊥ := rfl
/-- Unwrapping `1` in `HeytingAsRL H` gives `⊤`. -/
@[simp, grind =] theorem ofRL_one : ofRL (1 : HeytingAsRL H) = ⊤ := rfl
/-- Unwrapping `⊔` in `HeytingAsRL H` gives `⊔`. -/
@[simp, grind =] theorem ofRL_sup (x y : HeytingAsRL H) : ofRL (x ⊔ y) = ofRL x ⊔ ofRL y := rfl
/-- Unwrapping `⊓` in `HeytingAsRL H` gives `⊓`. -/
@[simp, grind =] theorem ofRL_inf (x y : HeytingAsRL H) : ofRL (x ⊓ y) = ofRL x ⊓ ofRL y := rfl
/-- Unwrapping `*` in `HeytingAsRL H` gives `⊓`. -/
@[simp, grind =] theorem ofRL_mul (x y : HeytingAsRL H) : ofRL (x * y) = ofRL x ⊓ ofRL y := rfl
/-- Unwrapping `⇨` in `HeytingAsRL H` gives `⇨`. -/
@[simp, grind =] theorem ofRL_himp (x y : HeytingAsRL H) : ofRL (x ⇨ y) = ofRL x ⇨ ofRL y := rfl
/-- Multiplication in `HeytingAsRL H` coincides with lattice meet `⊓`. -/
theorem mul_eq_inf (x y : HeytingAsRL H) : x * y = x ⊓ y := rfl
end Instances
end HeytingAsRL

/-! ### Section 2: Residuated Lattice Morphisms and Isomorphisms -/

/-- A morphism `h : L → L'` between bounded commutative residuated lattices preserving `⊓`, `⊔`,
`*`, `⇨`, `⊥`, and `1`. -/
structure ResiduatedLatticeHom (L L' : Type*)
    [BoundedCommResiduatedLattice L] [BoundedCommResiduatedLattice L'] where
  /-- Underlying function of a residuated lattice morphism. -/
  toFun : L → L'
  /-- Preservation of binary meets `⊓`. -/
  map_inf' : ∀ a b : L, toFun (a ⊓ b) = toFun a ⊓ toFun b
  /-- Preservation of binary joins `⊔`. -/
  map_sup' : ∀ a b : L, toFun (a ⊔ b) = toFun a ⊔ toFun b
  /-- Preservation of monoidal multiplication `*`. -/
  map_mul' : ∀ a b : L, toFun (a * b) = toFun a * toFun b
  /-- Preservation of residual implication `⇨`. -/
  map_himp' : ∀ a b : L, toFun (a ⇨ b) = toFun a ⇨ toFun b
  /-- Preservation of the least element `⊥`. -/
  map_bot' : toFun ⊥ = ⊥
  /-- Preservation of the multiplicative identity `1`. -/
  map_one' : toFun 1 = 1

namespace ResiduatedLatticeHom
section Basic
variable {L L' L'' L''' : Type*} [BoundedCommResiduatedLattice L]
  [BoundedCommResiduatedLattice L'] [BoundedCommResiduatedLattice L'']
  [BoundedCommResiduatedLattice L''']

/-- Function coercion for bundled residuated lattice morphisms. -/
instance instFunLike : FunLike (ResiduatedLatticeHom L L') L L' where
  coe h := h.toFun
  coe_injective | ⟨_, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _⟩, rfl => rfl

/-- Extensionality for residuated lattice morphisms. -/
@[ext] theorem ext {f g : ResiduatedLatticeHom L L'} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h
/-- Coercion of `f` agrees with `f.toFun`. -/
@[simp] theorem toFun_eq_coe (f : ResiduatedLatticeHom L L') : f.toFun = f := rfl
/-- Coercion of a constructed `ResiduatedLatticeHom` recovers its underlying function. -/
@[simp] theorem coe_mk (f : L → L') (h₁ h₂ h₃ h₄ h₅ h₆) :
    ⇑(⟨f, h₁, h₂, h₃, h₄, h₅, h₆⟩ : ResiduatedLatticeHom L L') = f := rfl
/-- Residuated lattice morphisms preserve binary meets `⊓`. -/
@[simp, grind =] theorem map_inf (f : ResiduatedLatticeHom L L') (a b : L) :
    f (a ⊓ b) = f a ⊓ f b := f.map_inf' a b
/-- Residuated lattice morphisms preserve binary joins `⊔`. -/
@[simp, grind =] theorem map_sup (f : ResiduatedLatticeHom L L') (a b : L) :
    f (a ⊔ b) = f a ⊔ f b := f.map_sup' a b
/-- Residuated lattice morphisms preserve monoidal multiplication `*`. -/
@[simp, grind =] theorem map_mul (f : ResiduatedLatticeHom L L') (a b : L) :
    f (a * b) = f a * f b := f.map_mul' a b
/-- Residuated lattice morphisms preserve residual implication `⇨`. -/
@[simp, grind =] theorem map_himp (f : ResiduatedLatticeHom L L') (a b : L) :
    f (a ⇨ b) = f a ⇨ f b := f.map_himp' a b
/-- Residuated lattice morphisms preserve the bottom element `⊥`. -/
@[simp, grind =] theorem map_bot (f : ResiduatedLatticeHom L L') : f ⊥ = ⊥ := f.map_bot'
/-- Residuated lattice morphisms preserve the monoidal unit `1`. -/
@[simp, grind =] theorem map_one (f : ResiduatedLatticeHom L L') : f 1 = 1 := f.map_one'
/-- Residuated lattice morphisms preserve the greatest element `⊤`. -/
@[simp, grind =] theorem map_top (f : ResiduatedLatticeHom L L') : f ⊤ = ⊤ := by
  rw [← BoundedCommResiduatedLattice.one_eq_top, f.map_one,
    BoundedCommResiduatedLattice.one_eq_top]
/-- Residuated lattice morphisms preserve natural-number powers `a ^ n`. -/
@[simp, grind =] theorem map_pow (f : ResiduatedLatticeHom L L') (a : L) :
    ∀ n : ℕ, f (a ^ n) = f a ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ, pow_succ, f.map_mul, map_pow f a n]
/-- Residuated lattice morphisms preserve products of lists. -/
@[simp, grind =] theorem map_listProd (f : ResiduatedLatticeHom L L') :
    ∀ l : List L, f l.prod = (l.map f).prod
  | [] => by simp
  | a :: l => by simp [map_listProd f l]
/-- Every residuated lattice morphism is monotone with respect to `≤`. -/
theorem monotone (f : ResiduatedLatticeHom L L') : Monotone f := fun a b hab ↦ by
  rw [← BoundedCommResiduatedLattice.himp_eq_one_iff, ← f.map_himp,
    BoundedCommResiduatedLattice.himp_eq_one_iff.mpr hab, f.map_one]

variable (L) in
/-- Identity residuated lattice morphism on `L`. -/
protected def id : ResiduatedLatticeHom L L :=
  ⟨_root_.id, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl, rfl⟩
/-- Definitional unfolding of `ResiduatedLatticeHom.id L`. -/
theorem id_def :
    ResiduatedLatticeHom.id L =
      ⟨_root_.id, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl, rfl⟩ := rfl
/-- `ResiduatedLatticeHom L L` is inhabited by `ResiduatedLatticeHom.id L`. -/
instance instInhabited : Inhabited (ResiduatedLatticeHom L L) := ⟨ResiduatedLatticeHom.id L⟩
/-- Coercion of `ResiduatedLatticeHom.id L` is the identity function. -/
@[simp, grind =] theorem coe_id : ⇑(ResiduatedLatticeHom.id L) = _root_.id := rfl
/-- Evaluation of `ResiduatedLatticeHom.id L` at `a`. -/
@[simp, grind =] theorem id_apply (a : L) : ResiduatedLatticeHom.id L a = a := rfl

/-- Composition `g.comp f` of residuated lattice morphisms. -/
def comp (g : ResiduatedLatticeHom L' L'') (f : ResiduatedLatticeHom L L') :
    ResiduatedLatticeHom L L'' where
  toFun a := g (f a)
  map_inf' a b := by rw [f.map_inf, g.map_inf]
  map_sup' a b := by rw [f.map_sup, g.map_sup]
  map_mul' a b := by rw [f.map_mul, g.map_mul]
  map_himp' a b := by rw [f.map_himp, g.map_himp]
  map_bot' := by rw [f.map_bot, g.map_bot]
  map_one' := by rw [f.map_one, g.map_one]

/-- Definitional unfolding of `g.comp f`. -/
theorem comp_def (g : ResiduatedLatticeHom L' L'') (f : ResiduatedLatticeHom L L') :
    g.comp f = ⟨fun a ↦ g (f a), fun a b ↦ by rw [f.map_inf, g.map_inf],
      fun a b ↦ by rw [f.map_sup, g.map_sup], fun a b ↦ by rw [f.map_mul, g.map_mul],
      fun a b ↦ by rw [f.map_himp, g.map_himp], by rw [f.map_bot, g.map_bot],
      by rw [f.map_one, g.map_one]⟩ := rfl
/-- Coercion of `g.comp f` is function composition `g ∘ f`. -/
@[simp, grind =] theorem coe_comp (g : ResiduatedLatticeHom L' L'')
    (f : ResiduatedLatticeHom L L') : ⇑(g.comp f) = g ∘ f := rfl
/-- Evaluation of `g.comp f` at `a`. -/
@[simp, grind =] theorem comp_apply (g : ResiduatedLatticeHom L' L'')
    (f : ResiduatedLatticeHom L L') (a : L) : (g.comp f) a = g (f a) := rfl
/-- Associativity of composition of residuated lattice morphisms. -/
@[simp, grind =] theorem comp_assoc (h : ResiduatedLatticeHom L'' L''')
    (g : ResiduatedLatticeHom L' L'') (f : ResiduatedLatticeHom L L') :
    (h.comp g).comp f = h.comp (g.comp f) := rfl
/-- Right identity law for composition of residuated lattice morphisms. -/
@[simp, grind =] theorem comp_id (f : ResiduatedLatticeHom L L') :
    f.comp (ResiduatedLatticeHom.id L) = f := rfl
/-- Left identity law for composition of residuated lattice morphisms. -/
@[simp, grind =] theorem id_comp (f : ResiduatedLatticeHom L L') :
    (ResiduatedLatticeHom.id L').comp f = f := rfl

/-- Coordinate projection `(∀ j, M j) → M i` of an indexed direct product as a residuated lattice
morphism. -/
def proj {ι : Type*} (M : ι → Type*) [∀ j, BoundedCommResiduatedLattice (M j)] (i : ι) :
    ResiduatedLatticeHom (∀ j, M j) (M i) :=
  ⟨fun f ↦ f i, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl, rfl⟩
/-- Evaluation of `ResiduatedLatticeHom.proj M i` at `f`. -/
@[simp, grind =] theorem proj_apply {ι : Type*} {M : ι → Type*}
    [∀ j, BoundedCommResiduatedLattice (M j)] (i : ι) (f : ∀ j, M j) : proj M i f = f i := rfl

/-- Universal indexed pairing morphism `L → ∀ i, M i` induced by a family of residuated lattice
morphisms. -/
def pi {ι : Type*} {M : ι → Type*} [∀ j, BoundedCommResiduatedLattice (M j)]
    (f : ∀ i, ResiduatedLatticeHom L (M i)) : ResiduatedLatticeHom L (∀ i, M i) where
  toFun a i := f i a
  map_inf' a b := funext fun i ↦ (f i).map_inf a b
  map_sup' a b := funext fun i ↦ (f i).map_sup a b
  map_mul' a b := funext fun i ↦ (f i).map_mul a b
  map_himp' a b := funext fun i ↦ (f i).map_himp a b
  map_bot' := funext fun i ↦ (f i).map_bot
  map_one' := funext fun i ↦ (f i).map_one
/-- Evaluation of `ResiduatedLatticeHom.pi f` at `a` and index `i`. -/
@[simp, grind =] theorem pi_apply {ι : Type*} {M : ι → Type*}
    [∀ j, BoundedCommResiduatedLattice (M j)] (f : ∀ i, ResiduatedLatticeHom L (M i))
    (a : L) (i : ι) : pi f a i = f i a := rfl
end Basic
end ResiduatedLatticeHom

/-- A bundled isomorphism `e : L ≃ L'` between bounded commutative residuated lattices preserving
`⊓`, `⊔`, `*`, `⇨`, `⊥`, and `1`. -/
structure ResiduatedLatticeEquiv (L L' : Type*)
    [BoundedCommResiduatedLattice L] [BoundedCommResiduatedLattice L']
    extends L ≃ L', ResiduatedLatticeHom L L'

/-- Underlying equivalence `L ≃ L'` of a `ResiduatedLatticeEquiv`. -/
add_decl_doc ResiduatedLatticeEquiv.toEquiv
/-- Underlying `ResiduatedLatticeHom L L'` of a `ResiduatedLatticeEquiv`. -/
add_decl_doc ResiduatedLatticeEquiv.toResiduatedLatticeHom

namespace ResiduatedLatticeEquiv
variable {L L' L'' : Type*} [BoundedCommResiduatedLattice L]
  [BoundedCommResiduatedLattice L'] [BoundedCommResiduatedLattice L'']

/-- Equivalence-like coercion for bundled residuated lattice isomorphisms. -/
instance instEquivLike : EquivLike (ResiduatedLatticeEquiv L L') L L' where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective'
    | ⟨⟨_, _, _, _⟩, _, _, _, _, _, _⟩, ⟨⟨_, _, _, _⟩, _, _, _, _, _, _⟩, rfl, rfl => rfl

/-- Extensionality for residuated lattice isomorphisms. -/
@[ext] theorem ext {e₁ e₂ : ResiduatedLatticeEquiv L L'} (h : ∀ a, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
/-- Coercion of `e.toEquiv` agrees with coercion of `e`. -/
@[simp, grind =] theorem coe_toEquiv (e : ResiduatedLatticeEquiv L L') : ⇑e.toEquiv = ⇑e := rfl
/-- Coercion of `e.toResiduatedLatticeHom` agrees with coercion of `e`. -/
@[simp, grind =] theorem coe_toResiduatedLatticeHom (e : ResiduatedLatticeEquiv L L') :
    ⇑e.toResiduatedLatticeHom = ⇑e := rfl
/-- Residuated lattice isomorphisms preserve binary meets `⊓`. -/
@[simp, grind =] theorem map_inf (e : ResiduatedLatticeEquiv L L') (a b : L) :
    e (a ⊓ b) = e a ⊓ e b := e.toResiduatedLatticeHom.map_inf a b
/-- Residuated lattice isomorphisms preserve binary joins `⊔`. -/
@[simp, grind =] theorem map_sup (e : ResiduatedLatticeEquiv L L') (a b : L) :
    e (a ⊔ b) = e a ⊔ e b := e.toResiduatedLatticeHom.map_sup a b
/-- Residuated lattice isomorphisms preserve monoidal multiplication `*`. -/
@[simp, grind =] theorem map_mul (e : ResiduatedLatticeEquiv L L') (a b : L) :
    e (a * b) = e a * e b := e.toResiduatedLatticeHom.map_mul a b
/-- Residuated lattice isomorphisms preserve residual implication `⇨`. -/
@[simp, grind =] theorem map_himp (e : ResiduatedLatticeEquiv L L') (a b : L) :
    e (a ⇨ b) = e a ⇨ e b := e.toResiduatedLatticeHom.map_himp a b
/-- Residuated lattice isomorphisms preserve the least element `⊥`. -/
@[simp, grind =] theorem map_bot (e : ResiduatedLatticeEquiv L L') :
    e ⊥ = ⊥ := e.toResiduatedLatticeHom.map_bot
/-- Residuated lattice isomorphisms preserve the multiplicative unit `1`. -/
@[simp, grind =] theorem map_one (e : ResiduatedLatticeEquiv L L') :
    e 1 = 1 := e.toResiduatedLatticeHom.map_one
/-- Residuated lattice isomorphisms preserve the greatest element `⊤`. -/
@[simp, grind =] theorem map_top (e : ResiduatedLatticeEquiv L L') :
    e ⊤ = ⊤ := e.toResiduatedLatticeHom.map_top
/-- Every residuated lattice isomorphism reflects and preserves the lattice order. -/
@[simp, grind =] theorem map_le_map_iff (e : ResiduatedLatticeEquiv L L') {a b : L} :
    e a ≤ e b ↔ a ≤ b := by
  rw [← BoundedCommResiduatedLattice.himp_eq_one_iff,
    ← BoundedCommResiduatedLattice.himp_eq_one_iff, ← e.map_himp, ← e.map_one]
  exact (EquivLike.injective e).eq_iff

/-- Underlying order isomorphism `L ≃o L'` of a `ResiduatedLatticeEquiv`. -/
def toOrderIso (e : ResiduatedLatticeEquiv L L') : L ≃o L' where
  toEquiv := e.toEquiv
  map_rel_iff' := e.map_le_map_iff

variable (L) in
/-- Identity residuated lattice isomorphism on `L`. -/
def refl : ResiduatedLatticeEquiv L L where
  toEquiv := Equiv.refl L
  __ := ResiduatedLatticeHom.id L
/-- Evaluation of `ResiduatedLatticeEquiv.refl L` at `a`. -/
@[simp, grind =] theorem refl_apply (a : L) : refl L a = a := rfl
/-- Underlying morphism of `ResiduatedLatticeEquiv.refl L` is `ResiduatedLatticeHom.id L`. -/
@[simp, grind =] theorem toResiduatedLatticeHom_refl :
    (refl L).toResiduatedLatticeHom = ResiduatedLatticeHom.id L := rfl

/-- Inverse of a residuated lattice isomorphism. -/
def symm (e : ResiduatedLatticeEquiv L L') : ResiduatedLatticeEquiv L' L where
  toEquiv := e.toEquiv.symm
  map_inf' a b := (EquivLike.injective e) <| by
    change e (e.toEquiv.symm (a ⊓ b)) = e (e.toEquiv.symm a ⊓ e.toEquiv.symm b)
    rw [e.map_inf]
    exact (e.right_inv (a ⊓ b)).trans (congrArg₂ (· ⊓ ·) (e.right_inv a) (e.right_inv b)).symm
  map_sup' a b := (EquivLike.injective e) <| by
    change e (e.toEquiv.symm (a ⊔ b)) = e (e.toEquiv.symm a ⊔ e.toEquiv.symm b)
    rw [e.map_sup]
    exact (e.right_inv (a ⊔ b)).trans (congrArg₂ (· ⊔ ·) (e.right_inv a) (e.right_inv b)).symm
  map_mul' a b := (EquivLike.injective e) <| by
    change e (e.toEquiv.symm (a * b)) = e (e.toEquiv.symm a * e.toEquiv.symm b)
    rw [e.map_mul]
    exact (e.right_inv (a * b)).trans (congrArg₂ (· * ·) (e.right_inv a) (e.right_inv b)).symm
  map_himp' a b := (EquivLike.injective e) <| by
    change e (e.toEquiv.symm (a ⇨ b)) = e (e.toEquiv.symm a ⇨ e.toEquiv.symm b)
    rw [e.map_himp]
    exact (e.right_inv (a ⇨ b)).trans (congrArg₂ (· ⇨ ·) (e.right_inv a) (e.right_inv b)).symm
  map_bot' := (EquivLike.injective e) ((e.right_inv ⊥).trans e.map_bot.symm)
  map_one' := (EquivLike.injective e) ((e.right_inv 1).trans e.map_one.symm)

/-- Inversion of residuated lattice isomorphisms is involutive. -/
@[simp, grind =] theorem symm_symm (e : ResiduatedLatticeEquiv L L') : e.symm.symm = e := by
  ext; rfl
/-- Left inverse identity `e.symm (e a) = a`. -/
@[simp, grind =] theorem symm_apply_apply (e : ResiduatedLatticeEquiv L L') (a : L) :
    e.symm (e a) = a := e.left_inv a
/-- Right inverse identity `e (e.symm b) = b`. -/
@[simp, grind =] theorem apply_symm_apply (e : ResiduatedLatticeEquiv L L') (b : L') :
    e (e.symm b) = b := e.right_inv b

/-- Transitive composition `e₁.trans e₂` of residuated lattice isomorphisms. -/
def trans (e₁ : ResiduatedLatticeEquiv L L') (e₂ : ResiduatedLatticeEquiv L' L'') :
    ResiduatedLatticeEquiv L L'' where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  __ := e₂.toResiduatedLatticeHom.comp e₁.toResiduatedLatticeHom
/-- Evaluation of `e₁.trans e₂` at `a`. -/
@[simp, grind =] theorem trans_apply (e₁ : ResiduatedLatticeEquiv L L')
    (e₂ : ResiduatedLatticeEquiv L' L'') (a : L) : e₁.trans e₂ a = e₂ (e₁ a) := rfl
/-- Underlying morphism of `e₁.trans e₂` is the composite of the underlying morphisms. -/
@[simp, grind =] theorem toResiduatedLatticeHom_trans (e₁ : ResiduatedLatticeEquiv L L')
    (e₂ : ResiduatedLatticeEquiv L' L'') :
    (e₁.trans e₂).toResiduatedLatticeHom =
      e₂.toResiduatedLatticeHom.comp e₁.toResiduatedLatticeHom := rfl
/-- Composing `e.symm.toResiduatedLatticeHom` with `e.toResiduatedLatticeHom` gives `id`. -/
@[simp, grind =] theorem symm_comp_toResiduatedLatticeHom (e : ResiduatedLatticeEquiv L L') :
    e.symm.toResiduatedLatticeHom.comp e.toResiduatedLatticeHom = ResiduatedLatticeHom.id L := by
  ext a; exact e.symm_apply_apply a
/-- Composing `e.toResiduatedLatticeHom` with `e.symm.toResiduatedLatticeHom` gives `id`. -/
@[simp, grind =] theorem toResiduatedLatticeHom_comp_symm (e : ResiduatedLatticeEquiv L L') :
    e.toResiduatedLatticeHom.comp e.symm.toResiduatedLatticeHom = ResiduatedLatticeHom.id L' := by
  ext b; exact e.apply_symm_apply b

/-- Construct a `ResiduatedLatticeEquiv` from a bijective `ResiduatedLatticeHom`. -/
noncomputable def ofBijective (f : ResiduatedLatticeHom L L') (hf : Function.Bijective f) :
    ResiduatedLatticeEquiv L L' where
  toEquiv := Equiv.ofBijective f hf
  __ := f
/-- Evaluation of `ofBijective f hf` at `a` equals `f a`. -/
@[simp, grind =] theorem ofBijective_apply (f : ResiduatedLatticeHom L L')
    (hf : Function.Bijective f) (a : L) : ofBijective f hf a = f a := rfl
/-- Underlying morphism of `ofBijective f hf` is `f`. -/
@[simp, grind =] theorem toResiduatedLatticeHom_ofBijective (f : ResiduatedLatticeHom L L')
    (hf : Function.Bijective f) : (ofBijective f hf).toResiduatedLatticeHom = f := rfl
end ResiduatedLatticeEquiv

/-! ### Section 3: Filters, Complete Lattice of Filters, Directed Unions, and Principal Filters -/

section FilterPredicate
variable {L : Type*} [BoundedCommResiduatedLattice L]

/-- A subset `F` of a bounded commutative residuated lattice `L` is a filter if `F` is nonempty,
upward closed with respect to `≤`, and closed under monoidal multiplication `*`. -/
def IsResiduatedFilter (F : Set L) : Prop :=
  F.Nonempty ∧ (∀ ⦃x y : L⦄, x ∈ F → x ≤ y → y ∈ F) ∧ ∀ ⦃x y : L⦄, x ∈ F → y ∈ F → x * y ∈ F
/-- Definitional unfolding of `IsResiduatedFilter`. -/
theorem isResiduatedFilter_def (F : Set L) :
    IsResiduatedFilter F = (F.Nonempty ∧ (∀ ⦃x y : L⦄, x ∈ F → x ≤ y → y ∈ F) ∧
      ∀ ⦃x y : L⦄, x ∈ F → y ∈ F → x * y ∈ F) := rfl
/-- Unfolding equivalence for `IsResiduatedFilter`. -/
@[simp, grind =] theorem isResiduatedFilter_iff {F : Set L} :
    IsResiduatedFilter F ↔ F.Nonempty ∧ (∀ ⦃x y : L⦄, x ∈ F → x ≤ y → y ∈ F) ∧
      ∀ ⦃x y : L⦄, x ∈ F → y ∈ F → x * y ∈ F := Iff.rfl

/-- A nonempty subset `F` of a bounded commutative residuated lattice `L` is a filter if `1 ∈ F`
and `x ∈ F`, `x ⇨ y ∈ F` imply `y ∈ F`. -/
theorem isResiduatedFilter_of_one_mem_and_mp {F : Set L} (hF : F.Nonempty) (h1 : (1 : L) ∈ F)
    (hmp : ∀ ⦃x y : L⦄, x ∈ F → x ⇨ y ∈ F → y ∈ F) : IsResiduatedFilter F := by
  refine ⟨hF, fun {x y} hx hxy ↦ ?_, fun {x y} hx hy ↦ ?_⟩
  · exact hmp hx ((himp_eq_one_iff.mpr hxy).symm ▸ h1)
  · have hyx : y ⇨ (x ⇨ (x * y)) = 1 :=
      himp_eq_one_iff.mpr (CommResiduatedLattice.le_himp_mul x y)
    exact hmp hx (hmp hy (hyx.symm ▸ h1))

/-- A subset `F` of `L` is a filter if and only if `1 ∈ F` and `F` is closed under modus ponens
(`x ∈ F` and `x ⇨ y ∈ F` imply `y ∈ F`). -/
theorem isResiduatedFilter_iff_one_mem_and_mp {F : Set L} :
    IsResiduatedFilter F ↔ (1 : L) ∈ F ∧ ∀ ⦃x y : L⦄, x ∈ F → x ⇨ y ∈ F → y ∈ F where
  mp := by
    rintro ⟨⟨a, ha⟩, hup, hmul⟩
    exact ⟨hup ha (le_one a), fun {x y} hx hxy ↦
      hup (hmul hx hxy) (CommResiduatedLattice.mul_himp_le x y)⟩
  mpr := fun ⟨h1, hmp⟩ ↦ isResiduatedFilter_of_one_mem_and_mp ⟨1, h1⟩ h1 hmp
end FilterPredicate

/-- A bundled filter of a bounded commutative residuated lattice `L`: an upward-closed subset
containing `1` and closed under `*`. -/
structure ResiduatedFilter (L : Type*) [BoundedCommResiduatedLattice L] where
  /-- The underlying set of elements of the filter. -/
  carrier : Set L
  /-- The multiplicative identity `1` belongs to the filter. -/
  one_mem' : (1 : L) ∈ carrier
  /-- Upward closure: if `x ∈ carrier` and `x ≤ y`, then `y ∈ carrier`. -/
  mem_of_le' : ∀ ⦃x y : L⦄, x ∈ carrier → x ≤ y → y ∈ carrier
  /-- Multiplicative closure: if `x ∈ carrier` and `y ∈ carrier`, then `x * y ∈ carrier`. -/
  mul_mem' : ∀ ⦃x y : L⦄, x ∈ carrier → y ∈ carrier → x * y ∈ carrier

namespace ResiduatedFilter
section Basic
variable {L : Type*} [BoundedCommResiduatedLattice L]

/-- Coercion of a filter to its underlying set `Set L`. -/
instance instSetLike : SetLike (ResiduatedFilter L) L where
  coe F := F.carrier
  coe_injective | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl => rfl

/-- Filters of `L` are partially ordered by set inclusion `F ≤ G ↔ (F : Set L) ⊆ G`. -/
instance instPartialOrder : PartialOrder (ResiduatedFilter L) :=
  PartialOrder.lift SetLike.coe SetLike.coe_injective
/-- Order on `ResiduatedFilter L` is inclusion of underlying sets. -/
theorem le_def {F G : ResiduatedFilter L} : F ≤ G ↔ (F : Set L) ⊆ G := Iff.rfl
/-- Two filters are equal if and only if they have the same elements. -/
@[ext] theorem ext {F G : ResiduatedFilter L} (h : ∀ x, x ∈ F ↔ x ∈ G) : F = G := SetLike.ext h
/-- Membership in `F.carrier` coincides with membership in `F`. -/
@[simp] theorem mem_carrier {F : ResiduatedFilter L} {x : L} : x ∈ F.carrier ↔ x ∈ F := Iff.rfl
/-- Membership in a constructed filter coincides with membership in its carrier. -/
@[simp] theorem mem_mk {s : Set L} {h₁ h₂ h₃} {x : L} :
    x ∈ (⟨s, h₁, h₂, h₃⟩ : ResiduatedFilter L) ↔ x ∈ s := Iff.rfl
/-- Every filter contains `1`. -/
@[simp] theorem one_mem (F : ResiduatedFilter L) : (1 : L) ∈ F := F.one_mem'
/-- Every filter contains `⊤`. -/
@[simp] theorem top_mem (F : ResiduatedFilter L) : (⊤ : L) ∈ F := one_eq_top (L := L) ▸ F.one_mem
/-- Upward closure of a filter: `x ∈ F` and `x ≤ y` imply `y ∈ F`. -/
theorem mem_of_le (F : ResiduatedFilter L) {x y : L} (hx : x ∈ F) (hxy : x ≤ y) : y ∈ F :=
  F.mem_of_le' hx hxy
/-- Multiplicative closure of a filter: `x ∈ F` and `y ∈ F` imply `x * y ∈ F`. -/
theorem mul_mem (F : ResiduatedFilter L) {x y : L} (hx : x ∈ F) (hy : y ∈ F) : x * y ∈ F :=
  F.mul_mem' hx hy
/-- Every bundled filter satisfies `IsResiduatedFilter`. -/
theorem isResiduatedFilter (F : ResiduatedFilter L) : IsResiduatedFilter (F : Set L) :=
  ⟨⟨1, F.one_mem⟩, F.mem_of_le', F.mul_mem'⟩

/-- Construct a bundled `ResiduatedFilter L` from a set `s : Set L` satisfying
`IsResiduatedFilter s`. -/
def ofIsResiduatedFilter {s : Set L} (hs : IsResiduatedFilter s) : ResiduatedFilter L where
  carrier := s
  one_mem' := (isResiduatedFilter_iff_one_mem_and_mp.mp hs).1
  mem_of_le' := hs.2.1
  mul_mem' := hs.2.2
/-- Definitional unfolding of `ResiduatedFilter.ofIsResiduatedFilter`. -/
theorem ofIsResiduatedFilter_def {s : Set L} (hs : IsResiduatedFilter s) :
    ofIsResiduatedFilter hs =
      ⟨s, (isResiduatedFilter_iff_one_mem_and_mp.mp hs).1, hs.2.1, hs.2.2⟩ := rfl
/-- Underlying set of `ResiduatedFilter.ofIsResiduatedFilter hs` is `s`. -/
@[simp, grind =] theorem coe_ofIsResiduatedFilter {s : Set L} (hs : IsResiduatedFilter s) :
    ((ofIsResiduatedFilter hs : ResiduatedFilter L) : Set L) = s := rfl
/-- Membership in `ResiduatedFilter.ofIsResiduatedFilter hs` coincides with membership in `s`. -/
@[simp, grind =] theorem mem_ofIsResiduatedFilter {s : Set L} (hs : IsResiduatedFilter s) {x : L} :
    x ∈ ofIsResiduatedFilter hs ↔ x ∈ s := Iff.rfl
/-- Filters are closed under binary lattice meets `⊓`. -/
theorem inf_mem (F : ResiduatedFilter L) {x y : L} (hx : x ∈ F) (hy : y ∈ F) : x ⊓ y ∈ F :=
  F.mem_of_le (F.mul_mem hx hy) (mul_le_inf x y)
/-- A binary meet `x ⊓ y` belongs to `F` if and only if both `x ∈ F` and `y ∈ F`. -/
theorem inf_mem_iff {F : ResiduatedFilter L} {x y : L} : x ⊓ y ∈ F ↔ x ∈ F ∧ y ∈ F :=
  ⟨fun h ↦ ⟨F.mem_of_le h inf_le_left, F.mem_of_le h inf_le_right⟩,
    fun ⟨hx, hy⟩ ↦ F.inf_mem hx hy⟩
/-- A product `x * y` belongs to `F` if and only if both `x ∈ F` and `y ∈ F`. -/
theorem mul_mem_iff {F : ResiduatedFilter L} {x y : L} : x * y ∈ F ↔ x ∈ F ∧ y ∈ F :=
  ⟨fun h ↦ ⟨F.mem_of_le h (mul_le_left x y), F.mem_of_le h (mul_le_right x y)⟩,
    fun ⟨hx, hy⟩ ↦ F.mul_mem hx hy⟩
/-- Filters are closed under natural-number powers `x ^ n`. -/
theorem pow_mem (F : ResiduatedFilter L) {x : L} (hx : x ∈ F) : ∀ n : ℕ, x ^ n ∈ F
  | 0 => by rw [pow_zero]; exact F.one_mem
  | n + 1 => by rw [pow_succ]; exact F.mul_mem (F.pow_mem hx n) hx
/-- Filters are closed under products of finite lists of elements of `F`. -/
theorem listProd_mem (F : ResiduatedFilter L) : ∀ {l : List L}, (∀ a ∈ l, a ∈ F) → l.prod ∈ F
  | [], _ => by rw [List.prod_nil]; exact F.one_mem
  | a :: l, hl => by
    rw [List.prod_cons]
    exact F.mul_mem (hl a List.mem_cons_self)
      (F.listProd_mem fun b hb ↦ hl b (List.mem_cons_of_mem a hb))
/-- Detachment (modus ponens) for bundled filters: `x ∈ F` and `x ⇨ y ∈ F` imply `y ∈ F`. -/
theorem mem_of_himp_mem (F : ResiduatedFilter L) {x y : L} (hx : x ∈ F) (hxy : x ⇨ y ∈ F) :
    y ∈ F :=
  F.mem_of_le (F.mul_mem hx hxy) (CommResiduatedLattice.mul_himp_le x y)
/-- Bi-residual membership characterization `(x ⇨ y) * (y ⇨ x) ∈ F ↔ x ⇨ y ∈ F ∧ y ⇨ x ∈ F`. -/
@[grind =] theorem biresid_mem_iff {F : ResiduatedFilter L} {x y : L} :
    (x ⇨ y) * (y ⇨ x) ∈ F ↔ x ⇨ y ∈ F ∧ y ⇨ x ∈ F := mul_mem_iff
end Basic

section SpanAndCompleteLattice
variable {L : Type*} [BoundedCommResiduatedLattice L]

/-- The filter `⟨X⟩` generated by a subset `X ⊆ L`, consisting of all elements above a finite
list product of elements of `X`. -/
def span (X : Set L) : ResiduatedFilter L where
  carrier := {z : L | ∃ l : List L, (∀ a ∈ l, a ∈ X) ∧ l.prod ≤ z}
  one_mem' := ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), le_rfl⟩
  mem_of_le' := fun {_ _} ⟨l, hl, hp⟩ hxy ↦ ⟨l, hl, hp.trans hxy⟩
  mul_mem' := fun {_ _} ⟨l₁, hl₁, hp₁⟩ ⟨l₂, hl₂, hp₂⟩ ↦
    ⟨l₁ ++ l₂, fun a ha ↦ (List.mem_append.mp ha).elim (hl₁ a) (hl₂ a),
      by rw [List.prod_append]; exact ResiduatedLattice.mul_mono hp₁ hp₂⟩

/-- Underlying set of `ResiduatedFilter.span X`. -/
theorem coe_span (X : Set L) :
    ((span X : ResiduatedFilter L) : Set L) =
      {z : L | ∃ l : List L, (∀ a ∈ l, a ∈ X) ∧ l.prod ≤ z} := rfl
/-- Characterization of membership in the generated filter `ResiduatedFilter.span X`. -/
@[simp, grind =] theorem mem_span_iff {X : Set L} {z : L} :
    z ∈ span X ↔ ∃ l : List L, (∀ a ∈ l, a ∈ X) ∧ l.prod ≤ z := Iff.rfl
/-- Every generating set `X` is contained in `ResiduatedFilter.span X`. -/
theorem subset_span (X : Set L) : X ⊆ span X := fun x hx ↦
  ⟨[x], fun a ha ↦ (List.mem_singleton.mp ha) ▸ hx, by simp⟩
/-- Universal property of `ResiduatedFilter.span`: `span X ≤ F` if and only if `X ⊆ F`. -/
@[simp, grind =] theorem span_le {X : Set L} {F : ResiduatedFilter L} : span X ≤ F ↔ X ⊆ F where
  mp h := (subset_span X).trans h
  mpr := fun hX _ ⟨_, hl, hp⟩ ↦ F.mem_of_le (F.listProd_mem fun a ha ↦ hX (hl a ha)) hp
/-- `ResiduatedFilter.span` is monotone with respect to set inclusion. -/
theorem span_mono {X Y : Set L} (h : X ⊆ Y) : span X ≤ span Y :=
  span_le.mpr (h.trans (subset_span Y))
/-- Spanning the underlying set of a filter `F` recovers `F`. -/
@[simp, grind =] theorem span_coe (F : ResiduatedFilter L) : span (F : Set L) = F :=
  le_antisymm (span_le.mpr Set.Subset.rfl) (subset_span (F : Set L))

/-- `ResiduatedFilter.span` and `SetLike.coe` form a Galois insertion between `Set L` and
`ResiduatedFilter L`. -/
def giSpan : GaloisInsertion (span (L := L)) SetLike.coe where
  choice X hX :=
    { carrier := X
      one_mem' := hX (span X).one_mem
      mem_of_le' := fun {_ _} hx hxy ↦ hX ((span X).mem_of_le (subset_span X hx) hxy)
      mul_mem' := fun {_ _} hx hy ↦
        hX ((span X).mul_mem (subset_span X hx) (subset_span X hy)) }
  gc _ _ := span_le
  le_l_u F := subset_span (F : Set L)
  choice_eq X hX := SetLike.coe_injective (Set.Subset.antisymm hX (subset_span X)).symm

/-- Complete lattice structure on `ResiduatedFilter L`, with `⊥ = {1}`, `⊤ = Set.univ`,
intersections as infima, and generated filters of unions as suprema. -/
instance instCompleteLattice : CompleteLattice (ResiduatedFilter L) where
  sup F G := span ((F : Set L) ∪ G)
  le_sup_left _ _ := Set.subset_union_left.trans (subset_span _)
  le_sup_right _ _ := Set.subset_union_right.trans (subset_span _)
  sup_le _ _ _ h₁ h₂ := span_le.mpr (Set.union_subset h₁ h₂)
  inf F G :=
    { carrier := (F : Set L) ∩ G
      one_mem' := ⟨F.one_mem, G.one_mem⟩
      mem_of_le' := fun {_ _} hx hxy ↦ ⟨F.mem_of_le hx.1 hxy, G.mem_of_le hx.2 hxy⟩
      mul_mem' := fun {_ _} hx hy ↦ ⟨F.mul_mem hx.1 hy.1, G.mul_mem hx.2 hy.2⟩ }
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  sSup S := span (⋃ F ∈ S, (F : Set L))
  isLUB_sSup _ :=
    ⟨fun _ hFS ↦ (Set.subset_biUnion_of_mem hFS).trans (subset_span _),
     fun _ hS ↦ span_le.mpr (Set.iUnion₂_subset hS)⟩
  sInf S :=
    { carrier := ⋂ F ∈ S, (F : Set L)
      one_mem' := Set.mem_iInter₂.mpr fun F _ ↦ F.one_mem
      mem_of_le' := fun {_ _} hx hxy ↦
        Set.mem_iInter₂.mpr fun F hFS ↦ F.mem_of_le (Set.mem_iInter₂.mp hx F hFS) hxy
      mul_mem' := fun {_ _} hx hy ↦
        Set.mem_iInter₂.mpr fun F hFS ↦
          F.mul_mem (Set.mem_iInter₂.mp hx F hFS) (Set.mem_iInter₂.mp hy F hFS) }
  isGLB_sInf _ :=
    ⟨fun _ hFS ↦ Set.biInter_subset_of_mem hFS, fun _ hS ↦ Set.subset_iInter₂ hS⟩
  top := ⟨Set.univ, trivial, fun {_ _} _ _ ↦ trivial, fun {_ _} _ _ ↦ trivial⟩
  le_top _ := Set.subset_univ _
  bot :=
    { carrier := {1}
      one_mem' := rfl
      mem_of_le' := fun {_ _} hx hxy ↦ one_le_iff.mp (hx ▸ hxy)
      mul_mem' := fun {_ _} hx hy ↦ by
        rw [Set.mem_singleton_iff] at hx hy ⊢; rw [hx, hy, one_mul] }
  bot_le F := Set.singleton_subset_iff.mpr F.one_mem

/-- `ResiduatedFilter L` is inhabited by the least filter `⊥ = {1}`. -/
instance instInhabited : Inhabited (ResiduatedFilter L) := ⟨⊥⟩
/-- Underlying set of the least filter `⊥` is `{1}`. -/
@[simp, grind =] theorem coe_bot : ((⊥ : ResiduatedFilter L) : Set L) = {1} := rfl
/-- Membership in the least filter `⊥` holds if and only if `x = 1`. -/
@[simp, grind =] theorem mem_bot {x : L} : x ∈ (⊥ : ResiduatedFilter L) ↔ x = 1 := Iff.rfl
/-- Underlying set of the improper filter `⊤` is `Set.univ`. -/
@[simp, grind =] theorem coe_top : ((⊤ : ResiduatedFilter L) : Set L) = Set.univ := rfl
/-- Every element belongs to `⊤ : ResiduatedFilter L`. -/
@[simp] theorem mem_top (x : L) : x ∈ (⊤ : ResiduatedFilter L) := trivial
/-- Underlying set of `F ⊓ G` is `(F : Set L) ∩ G`. -/
@[simp, grind =] theorem coe_inf (F G : ResiduatedFilter L) :
    ((F ⊓ G : ResiduatedFilter L) : Set L) = (F : Set L) ∩ G := rfl
/-- Membership in `F ⊓ G` is conjunction of memberships. -/
@[simp, grind =] theorem mem_inf {F G : ResiduatedFilter L} {x : L} :
    x ∈ F ⊓ G ↔ x ∈ F ∧ x ∈ G := Iff.rfl
/-- Underlying set of `sInf S` is `⋂ F ∈ S, (F : Set L)`. -/
@[simp, grind =] theorem coe_sInf (S : Set (ResiduatedFilter L)) :
    ((sInf S : ResiduatedFilter L) : Set L) = ⋂ F ∈ S, (F : Set L) := rfl
/-- Underlying set of an indexed infimum `⨅ i, F i` is `⋂ i, (F i : Set L)`. -/
@[simp, grind =] theorem coe_iInf {ι : Sort*} (F : ι → ResiduatedFilter L) :
    ((⨅ i, F i : ResiduatedFilter L) : Set L) = ⋂ i, (F i : Set L) := by
  ext x; simp [iInf, sInf]
/-- Binary supremum `F ⊔ G` equals `ResiduatedFilter.span ((F : Set L) ∪ G)`. -/
theorem sup_eq_span (F G : ResiduatedFilter L) : F ⊔ G = span ((F : Set L) ∪ G) := rfl
/-- Supremum `sSup S` equals `ResiduatedFilter.span (⋃ F ∈ S, (F : Set L))`. -/
theorem sSup_eq_span (S : Set (ResiduatedFilter L)) :
    sSup S = span (⋃ F ∈ S, (F : Set L)) := rfl
/-- Indexed supremum `⨆ i, F i` equals `ResiduatedFilter.span (⋃ i, (F i : Set L))`. -/
theorem iSup_eq_span {ι : Sort*} (F : ι → ResiduatedFilter L) :
    ⨆ i, F i = span (⋃ i, (F i : Set L)) :=
  le_antisymm
    (iSup_le fun i ↦ (Set.subset_iUnion (fun j ↦ (F j : Set L)) i).trans (subset_span _))
    (span_le.mpr (Set.iUnion_subset fun i ↦ le_iSup F i))
/-- The generated filter `ResiduatedFilter.span X` is the infimum of all filters containing `X`. -/
theorem span_eq_sInf (X : Set L) : span X = sInf {F : ResiduatedFilter L | X ⊆ F} :=
  le_antisymm (le_sInf fun _ hXF ↦ span_le.mpr hXF) (sInf_le (subset_span X))
/-- Spanning an empty set yields the least filter `⊥`. -/
@[simp, grind =] theorem span_empty : span (∅ : Set L) = ⊥ :=
  le_bot_iff.mp (span_le.mpr (Set.empty_subset _))
/-- Spanning a union of two sets yields the join of their generated filters. -/
theorem span_union (X Y : Set L) : span (X ∪ Y) = span X ⊔ span Y := (giSpan (L := L)).gc.l_sup
end SpanAndCompleteLattice

section ProperAndPrincipal
variable {L : Type*} [BoundedCommResiduatedLattice L]

/-- A filter `F` is proper if its underlying set is not all of `L`. -/
def IsProper (F : ResiduatedFilter L) : Prop := (F : Set L) ≠ Set.univ
/-- Definitional unfolding of `ResiduatedFilter.IsProper`. -/
theorem isProper_def (F : ResiduatedFilter L) : F.IsProper = ((F : Set L) ≠ Set.univ) := rfl
/-- A filter `F` is proper if and only if `F ≠ ⊤`. -/
@[simp, grind =] theorem isProper_iff_ne_top {F : ResiduatedFilter L} : F.IsProper ↔ F ≠ ⊤ := by
  rw [isProper_def, ← coe_top, ne_eq, SetLike.coe_set_eq]
/-- A filter `F` is proper if and only if `(⊥ : L) ∉ F`. -/
theorem isProper_iff_bot_notMem {F : ResiduatedFilter L} : F.IsProper ↔ (⊥ : L) ∉ F where
  mp hprop hbot := hprop (Set.eq_univ_of_forall fun _ ↦ F.mem_of_le hbot bot_le)
  mpr hbot huniv := hbot (by
    have hmem : (⊥ : L) ∈ (F : Set L) := huniv ▸ Set.mem_univ ⊥
    exact hmem)

/-- The principal filter `⟨a⟩ = ResiduatedFilter.span {a}` generated by an element `a : L`. -/
def principal (a : L) : ResiduatedFilter L := span {a}
/-- Definitional unfolding of `ResiduatedFilter.principal a` as `ResiduatedFilter.span {a}`. -/
theorem principal_def (a : L) : principal a = span {a} := rfl

private lemma listProd_eq_pow_of_forall_eq (a : L) :
    ∀ {l : List L}, (∀ b ∈ l, b = a) → l.prod = a ^ l.length
  | [], _ => by simp
  | b :: l, hl => by
    rw [List.prod_cons, List.length_cons, pow_succ', hl b List.mem_cons_self,
      listProd_eq_pow_of_forall_eq a (fun c hc ↦ hl c (List.mem_cons_of_mem b hc))]

/-- Membership in `ResiduatedFilter.principal a`: `x ∈ ⟨a⟩` if and only if `a ^ n ≤ x` for some
`n : ℕ`. -/
@[grind =] theorem mem_principal_iff {a x : L} : x ∈ principal a ↔ ∃ n : ℕ, a ^ n ≤ x where
  mp := by
    rintro ⟨l, hl, hp⟩
    exact ⟨l.length,
      (listProd_eq_pow_of_forall_eq a fun b hb ↦ Set.mem_singleton_iff.mp (hl b hb)) ▸ hp⟩
  mpr := fun ⟨n, hn⟩ ↦
    ⟨List.replicate n a, fun _ hb ↦ Set.mem_singleton_iff.mpr (List.eq_of_mem_replicate hb),
      by rwa [List.prod_replicate]⟩

/-- Every element `a` belongs to its own principal filter `ResiduatedFilter.principal a`. -/
@[simp] theorem mem_principal_self (a : L) : a ∈ principal a :=
  mem_principal_iff.mpr ⟨1, by rw [pow_one]⟩
/-- Universal property of principal filters: `ResiduatedFilter.principal a ≤ F ↔ a ∈ F`. -/
@[simp, grind =] theorem principal_le_iff {a : L} {F : ResiduatedFilter L} :
    principal a ≤ F ↔ a ∈ F := by
  rw [principal_def, span_le, Set.singleton_subset_iff, SetLike.mem_coe]
/-- The principal filter generated by `1` is the least filter `⊥`. -/
@[simp, grind =] theorem principal_one : principal (1 : L) = ⊥ :=
  le_bot_iff.mp (principal_le_iff.mpr (⊥ : ResiduatedFilter L).one_mem)
/-- The principal filter generated by `⊥` is the improper filter `⊤`. -/
@[simp, grind =] theorem principal_bot : principal (⊥ : L) = ⊤ :=
  top_le_iff.mp fun _ _ ↦ mem_principal_iff.mpr ⟨1, by rw [pow_one]; exact bot_le⟩
end ProperAndPrincipal

section DirectedAndWayBelow
variable {L : Type*} [BoundedCommResiduatedLattice L]

/-- The union of a nonempty directed family of filters of `L` is a filter. -/
theorem isResiduatedFilter_iUnion_of_directed {ι : Sort*} [Nonempty ι]
    {F : ι → ResiduatedFilter L} (hdir : Directed (· ≤ ·) F) :
    IsResiduatedFilter (⋃ i, (F i : Set L)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨⟨1, Set.mem_iUnion.mpr ⟨i₀, (F i₀).one_mem⟩⟩, ?_, ?_⟩
  · intro x y hx hxy
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨i, (F i).mem_of_le hxi hxy⟩
  · intro x y hx hy
    obtain ⟨i₁, hxi₁⟩ := Set.mem_iUnion.mp hx
    obtain ⟨i₂, hyi₂⟩ := Set.mem_iUnion.mp hy
    obtain ⟨k, hk₁, hk₂⟩ := hdir i₁ i₂
    exact Set.mem_iUnion.mpr ⟨k, (F k).mul_mem (hk₁ hxi₁) (hk₂ hyi₂)⟩

/-- Underlying set of the supremum of a nonempty directed family of filters is their set union. -/
theorem coe_iSup_of_directed {ι : Sort*} [Nonempty ι] {F : ι → ResiduatedFilter L}
    (hdir : Directed (· ≤ ·) F) :
    ((⨆ i, F i : ResiduatedFilter L) : Set L) = ⋃ i, (F i : Set L) := by
  have hEq :
      (⨆ i, F i : ResiduatedFilter L) =
        ofIsResiduatedFilter (isResiduatedFilter_iUnion_of_directed hdir) := by
    refine le_antisymm (iSup_le fun i x hx ↦ Set.mem_iUnion.mpr ⟨i, hx⟩) fun x hx ↦ ?_
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
    exact le_iSup F i hxi
  rw [hEq, coe_ofIsResiduatedFilter]

/-- The union of a nonempty directed set of filters of `L` is a filter. -/
theorem isResiduatedFilter_sUnion_of_directedOn {D : Set (ResiduatedFilter L)} (hne : D.Nonempty)
    (hdir : DirectedOn (· ≤ ·) D) : IsResiduatedFilter (⋃ F ∈ D, (F : Set L)) := by
  have : Nonempty D := hne.to_subtype
  simpa only [Set.biUnion_eq_iUnion] using
    isResiduatedFilter_iUnion_of_directed (F := fun H : D ↦ H.1) hdir.directed_val

/-- Underlying set of `sSup D` for a nonempty directed set `D` of filters is `⋃ F ∈ D, F`. -/
theorem coe_sSup_of_directedOn {D : Set (ResiduatedFilter L)} (hne : D.Nonempty)
    (hdir : DirectedOn (· ≤ ·) D) :
    ((sSup D : ResiduatedFilter L) : Set L) = ⋃ F ∈ D, (F : Set L) := by
  have : Nonempty D := hne.to_subtype
  rw [sSup_eq_iSup', coe_iSup_of_directed hdir.directed_val, Set.biUnion_eq_iUnion]

/-- Every principal filter `⟨x⟩` is way-below itself (`⟨x⟩ ≪ ⟨x⟩`) in `ResiduatedFilter L`. -/
theorem wayBelow_principal_self (x : L) : Order.WayBelow (principal x) (principal x) := by
  rw [Order.wayBelow_iff_sSup]
  intro D hne hdir hx
  have hxmem : x ∈ ((sSup D : ResiduatedFilter L) : Set L) := principal_le_iff.mp hx
  rw [coe_sSup_of_directedOn hne hdir, Set.mem_iUnion₂] at hxmem
  obtain ⟨H, hHD, hxH⟩ := hxmem
  exact ⟨H, hHD, principal_le_iff.mpr hxH⟩

/-- Every principal filter `ResiduatedFilter.principal x` is a compact element of
`ResiduatedFilter L`. -/
theorem isCompactElement_principal (x : L) : IsCompactElement (principal x) :=
  Order.wayBelow_self_iff_isCompactElement.mp (wayBelow_principal_self x)
end DirectedAndWayBelow

section PrincipalInterAndSpanInsert
variable {L : Type*} [BoundedCommResiduatedLattice L]

/-- The meet of two principal filters equals the principal filter of their join:
`⟨x⟩ ⊓ ⟨y⟩ = ⟨x ⊔ y⟩`. -/
@[simp, grind =] theorem principal_inf_principal (x y : L) :
    principal x ⊓ principal y = principal (x ⊔ y) := by
  refine le_antisymm ?_ (le_inf
    (principal_le_iff.mpr ((principal x).mem_of_le (mem_principal_self x) le_sup_left))
    (principal_le_iff.mpr ((principal y).mem_of_le (mem_principal_self y) le_sup_right)))
  intro z hz
  obtain ⟨hzx, hzy⟩ := mem_inf.mp hz
  obtain ⟨m, hm⟩ := mem_principal_iff.mp hzx
  obtain ⟨n, hn⟩ := mem_principal_iff.mp hzy
  refine mem_principal_iff.mpr ⟨n * m, ?_⟩
  calc
    (x ⊔ y) ^ (n * m) = ((x ⊔ y) ^ n) ^ m := pow_mul (x ⊔ y) n m
    _ ≤ (x ⊔ y ^ n) ^ m := pow_mono (sup_pow_le x y n) m
    _ = (y ^ n ⊔ x) ^ m := by rw [sup_comm]
    _ ≤ y ^ n ⊔ x ^ m := sup_pow_le (y ^ n) x m
    _ ≤ z := sup_le hn hm

/-- Set-level intersection identity `(⟨x⟩ : Set L) ∩ ⟨y⟩ = ⟨x ⊔ y⟩`. -/
theorem coe_principal_inter_principal (x y : L) :
    (principal x : Set L) ∩ principal y = principal (x ⊔ y) := by
  rw [← coe_inf, principal_inf_principal]

private lemma exists_mul_pow_le_listProd {F : ResiduatedFilter L} {a : L} :
    ∀ {l : List L}, (∀ b ∈ l, b ∈ insert a (F : Set L)) →
      ∃ f ∈ F, ∃ n : ℕ, f * a ^ n ≤ l.prod
  | [], _ => ⟨1, F.one_mem, 0, by simp⟩
  | b :: l, hl => by
    obtain ⟨f, hf, n, hfn⟩ :=
      exists_mul_pow_le_listProd fun c hc ↦ hl c (List.mem_cons_of_mem b hc)
    rcases Set.mem_insert_iff.mp (hl b List.mem_cons_self) with rfl | hbF
    · refine ⟨f, hf, n + 1, ?_⟩
      calc
        f * b ^ (n + 1) = b * (f * b ^ n) := by
          rw [pow_succ, ← mul_assoc, mul_comm (f * b ^ n) b]
        _ ≤ b * l.prod := ResiduatedLattice.mul_mono le_rfl hfn
        _ = (b :: l).prod := List.prod_cons.symm
    · refine ⟨b * f, F.mul_mem hbF hf, n, ?_⟩
      calc
        b * f * a ^ n = b * (f * a ^ n) := mul_assoc b f (a ^ n)
        _ ≤ b * l.prod := ResiduatedLattice.mul_mono le_rfl hfn
        _ = (b :: l).prod := List.prod_cons.symm

/-- Adjoining a single element `a` to a filter `F`: `z ∈ ResiduatedFilter.span (insert a F)` if and
only if `f * a ^ n ≤ z` for some `f ∈ F` and `n : ℕ`. -/
theorem mem_span_insert_iff {F : ResiduatedFilter L} {a z : L} :
    z ∈ span (insert a (F : Set L)) ↔ ∃ f ∈ F, ∃ n : ℕ, f * a ^ n ≤ z where
  mp := by
    rintro ⟨_, hl, hp⟩
    obtain ⟨f, hf, n, hfn⟩ := exists_mul_pow_le_listProd hl
    exact ⟨f, hf, n, hfn.trans hp⟩
  mpr := by
    rintro ⟨f, hf, n, hfn⟩
    have hf_mem : f ∈ span (insert a (F : Set L)) := subset_span _ (Set.mem_insert_of_mem a hf)
    have ha_mem : a ∈ span (insert a (F : Set L)) := subset_span _ (Set.mem_insert a (F : Set L))
    exact (span (insert a (F : Set L))).mem_of_le
      ((span (insert a (F : Set L))).mul_mem hf_mem
        ((span (insert a (F : Set L))).pow_mem ha_mem n)) hfn
end PrincipalInterAndSpanInsert

/-! ### Section 4: Filter Congruence and Quotient Residuated Lattices `L / F` -/

section Quotient
variable {L : Type*} [BoundedCommResiduatedLattice L]

/-- Congruence relation `x ≡_F y` associated to a filter `F : ResiduatedFilter L`, defined by
`(x ⇨ y) * (y ⇨ x) ∈ F`. -/
def conRel (F : ResiduatedFilter L) (x y : L) : Prop := (x ⇨ y) * (y ⇨ x) ∈ F
/-- Definitional unfolding of `ResiduatedFilter.conRel`. -/
theorem conRel_def (F : ResiduatedFilter L) (x y : L) :
    F.conRel x y = ((x ⇨ y) * (y ⇨ x) ∈ F) := rfl
/-- `F.conRel x y` holds if and only if both `x ⇨ y ∈ F` and `y ⇨ x ∈ F`. -/
@[simp, grind =] theorem conRel_iff {F : ResiduatedFilter L} {x y : L} :
    F.conRel x y ↔ x ⇨ y ∈ F ∧ y ⇨ x ∈ F := biresid_mem_iff
/-- Reflexivity of `F.conRel`. -/
theorem conRel_refl (F : ResiduatedFilter L) (x : L) : F.conRel x x :=
  conRel_iff.mpr ⟨(himp_self x).symm ▸ F.one_mem, (himp_self x).symm ▸ F.one_mem⟩
/-- Symmetry of `F.conRel`. -/
theorem conRel_symm {F : ResiduatedFilter L} {x y : L} (h : F.conRel x y) : F.conRel y x :=
  conRel_iff.mpr (conRel_iff.mp h).symm

/-- Transitivity of `F.conRel`. -/
theorem conRel_trans {F : ResiduatedFilter L} {x y z : L} (hxy : F.conRel x y)
    (hyz : F.conRel y z) : F.conRel x z := by
  obtain ⟨hxy₁, hxy₂⟩ := conRel_iff.mp hxy; obtain ⟨hyz₁, hyz₂⟩ := conRel_iff.mp hyz
  exact conRel_iff.mpr
    ⟨F.mem_of_le (F.mul_mem hxy₁ hyz₁) (himp_mul_himp_le x y z),
     F.mem_of_le (F.mul_mem hyz₂ hxy₂) (himp_mul_himp_le z y x)⟩

/-- Compatibility of `F.conRel` with binary meets `⊓`. -/
theorem conRel_inf {F : ResiduatedFilter L} {w x y z : L} (hwx : F.conRel w x)
    (hyz : F.conRel y z) : F.conRel (w ⊓ y) (x ⊓ z) := by
  obtain ⟨hwx₁, hwx₂⟩ := conRel_iff.mp hwx; obtain ⟨hyz₁, hyz₂⟩ := conRel_iff.mp hyz
  exact conRel_iff.mpr
    ⟨F.mem_of_le (F.mul_mem hwx₁ hyz₁) (himp_mul_himp_le_inf_himp_inf w x y z),
     F.mem_of_le (F.mul_mem hwx₂ hyz₂) (himp_mul_himp_le_inf_himp_inf x w z y)⟩

/-- Compatibility of `F.conRel` with binary joins `⊔`. -/
theorem conRel_sup {F : ResiduatedFilter L} {w x y z : L} (hwx : F.conRel w x)
    (hyz : F.conRel y z) : F.conRel (w ⊔ y) (x ⊔ z) := by
  obtain ⟨hwx₁, hwx₂⟩ := conRel_iff.mp hwx; obtain ⟨hyz₁, hyz₂⟩ := conRel_iff.mp hyz
  exact conRel_iff.mpr
    ⟨F.mem_of_le (F.mul_mem hwx₁ hyz₁) (himp_mul_himp_le_sup_himp_sup w x y z),
     F.mem_of_le (F.mul_mem hwx₂ hyz₂) (himp_mul_himp_le_sup_himp_sup x w z y)⟩

/-- Compatibility of `F.conRel` with monoidal multiplication `*`. -/
theorem conRel_mul {F : ResiduatedFilter L} {w x y z : L} (hwx : F.conRel w x)
    (hyz : F.conRel y z) : F.conRel (w * y) (x * z) := by
  obtain ⟨hwx₁, hwx₂⟩ := conRel_iff.mp hwx; obtain ⟨hyz₁, hyz₂⟩ := conRel_iff.mp hyz
  exact conRel_iff.mpr
    ⟨F.mem_of_le (F.mul_mem hwx₁ hyz₁) (himp_mul_himp_le_mul_himp_mul w x y z),
     F.mem_of_le (F.mul_mem hwx₂ hyz₂) (himp_mul_himp_le_mul_himp_mul x w z y)⟩

/-- Compatibility of `F.conRel` with residual implication `⇨`. -/
theorem conRel_himp {F : ResiduatedFilter L} {w x y z : L} (hwx : F.conRel w x)
    (hyz : F.conRel y z) : F.conRel (w ⇨ y) (x ⇨ z) := by
  obtain ⟨hwx₁, hwx₂⟩ := conRel_iff.mp hwx; obtain ⟨hyz₁, hyz₂⟩ := conRel_iff.mp hyz
  exact conRel_iff.mpr
    ⟨F.mem_of_le (F.mul_mem hwx₂ hyz₁) (himp_mul_himp_le_himp_himp w x y z),
     F.mem_of_le (F.mul_mem hwx₁ hyz₂) (himp_mul_himp_le_himp_himp x w z y)⟩

/-- Filter congruence respects membership of residual implications in `F`. -/
theorem conRel_himp_mem_iff {F : ResiduatedFilter L} {x₁ y₁ x₂ y₂ : L}
    (hx : F.conRel x₁ x₂) (hy : F.conRel y₁ y₂) : x₁ ⇨ y₁ ∈ F ↔ x₂ ⇨ y₂ ∈ F := by
  obtain ⟨hx₁₂, hx₂₁⟩ := conRel_iff.mp hx; obtain ⟨hy₁₂, hy₂₁⟩ := conRel_iff.mp hy
  exact
    ⟨fun h ↦ F.mem_of_le (F.mul_mem (F.mul_mem hx₂₁ h) hy₁₂)
      ((ResiduatedLattice.mul_mono (himp_mul_himp_le x₂ x₁ y₁) le_rfl).trans
        (himp_mul_himp_le x₂ y₁ y₂)),
     fun h ↦ F.mem_of_le (F.mul_mem (F.mul_mem hx₁₂ h) hy₂₁)
      ((ResiduatedLattice.mul_mono (himp_mul_himp_le x₁ x₂ y₂) le_rfl).trans
        (himp_mul_himp_le x₁ y₂ y₁))⟩

/-- `Setoid L` induced by a filter `F : ResiduatedFilter L` via `F.conRel`. -/
def setoid (F : ResiduatedFilter L) : Setoid L where
  r := F.conRel
  iseqv := ⟨F.conRel_refl, fun h ↦ conRel_symm h, fun h₁ h₂ ↦ conRel_trans h₁ h₂⟩
/-- Equivalence relation of `F.setoid` is `F.conRel`. -/
theorem setoid_r_iff (F : ResiduatedFilter L) {x y : L} : (F.setoid).r x y ↔ F.conRel x y := Iff.rfl

/-- Quotient carrier `L / F` of congruence classes of `L` modulo a filter `F`. -/
def Quotient (F : ResiduatedFilter L) : Type _ := _root_.Quotient F.setoid

namespace Quotient
/-- Canonical quotient map `x ↦ x / F` from `L` to `F.Quotient`. -/
def mk (F : ResiduatedFilter L) (x : L) : F.Quotient := _root_.Quotient.mk F.setoid x
/-- Definitional unfolding of `ResiduatedFilter.Quotient.mk`. -/
theorem mk_def (F : ResiduatedFilter L) (x : L) : mk F x = _root_.Quotient.mk F.setoid x := rfl
/-- Unary quotient induction principle on `F.Quotient`. -/
theorem ind {F : ResiduatedFilter L} {motive : F.Quotient → Prop}
    (h : ∀ x : L, motive (mk F x)) (q : F.Quotient) : motive q :=
  _root_.Quotient.inductionOn q h
/-- Binary quotient induction principle on `F.Quotient`. -/
theorem ind₂ {F : ResiduatedFilter L} {motive : F.Quotient → F.Quotient → Prop}
    (h : ∀ x y : L, motive (mk F x) (mk F y)) (q₁ q₂ : F.Quotient) : motive q₁ q₂ :=
  _root_.Quotient.inductionOn₂ q₁ q₂ h

/-- Two congruence classes `mk F x` and `mk F y` are equal if and only if
`(x ⇨ y) * (y ⇨ x) ∈ F`. -/
@[simp, grind =] theorem mk_eq_mk_iff {F : ResiduatedFilter L} {x y : L} :
    mk F x = mk F y ↔ (x ⇨ y) * (y ⇨ x) ∈ F := _root_.Quotient.eq

/-- Monoidal multiplication `(x / F) * (y / F) = (x * y) / F` on `F.Quotient`. -/
instance instMul (F : ResiduatedFilter L) : Mul F.Quotient where
  mul := _root_.Quotient.map₂ (· * ·) fun _ _ h₁ _ _ h₂ ↦ conRel_mul h₁ h₂
/-- Residual implication `(x / F) ⇨ (y / F) = (x ⇨ y) / F` on `F.Quotient`. -/
instance instHImp (F : ResiduatedFilter L) : HImp F.Quotient where
  himp := _root_.Quotient.map₂ (· ⇨ ·) fun _ _ h₁ _ _ h₂ ↦ conRel_himp h₁ h₂
/-- Least element `⊥ = ⊥ / F` of `F.Quotient`. -/
instance instBot (F : ResiduatedFilter L) : Bot F.Quotient := ⟨mk F ⊥⟩
/-- Greatest element `⊤ = ⊤ / F` of `F.Quotient`. -/
instance instTop (F : ResiduatedFilter L) : Top F.Quotient := ⟨mk F ⊤⟩
/-- Multiplicative unit `1 = 1 / F` of `F.Quotient`. -/
instance instOne (F : ResiduatedFilter L) : One F.Quotient := ⟨mk F 1⟩
/-- `F.Quotient` is inhabited by `1`. -/
instance instInhabited (F : ResiduatedFilter L) : Inhabited F.Quotient := ⟨1⟩
/-- Order relation `(x / F) ≤ (y / F) ↔ x ⇨ y ∈ F` on `F.Quotient`. -/
instance instLE (F : ResiduatedFilter L) : LE F.Quotient where
  le := _root_.Quotient.lift₂ (fun x y ↦ x ⇨ y ∈ F)
    fun _ _ _ _ hx hy ↦ propext (conRel_himp_mem_iff hx hy)

/-- The quotient `F.Quotient` (`L / F`) of a bounded commutative residuated lattice `L` by a filter
`F` is a bounded commutative residuated lattice. -/
instance instBoundedCommResiduatedLattice (F : ResiduatedFilter L) :
    BoundedCommResiduatedLattice F.Quotient where
  sup := _root_.Quotient.map₂ (· ⊔ ·) fun _ _ h₁ _ _ h₂ ↦ conRel_sup h₁ h₂
  inf := _root_.Quotient.map₂ (· ⊓ ·) fun _ _ h₁ _ _ h₂ ↦ conRel_inf h₁ h₂
  le_refl := _root_.Quotient.ind fun x ↦ show x ⇨ x ∈ F from (himp_self x).symm ▸ F.one_mem
  le_trans := _root_.Quotient.ind₂ fun x y ↦ _root_.Quotient.ind fun z hxy hyz ↦
    F.mem_of_le (F.mul_mem hxy hyz) (himp_mul_himp_le x y z)
  le_antisymm := _root_.Quotient.ind₂ fun _ _ hxy hyx ↦ mk_eq_mk_iff.mpr (F.mul_mem hxy hyx)
  le_sup_left := _root_.Quotient.ind₂ fun x y ↦
    show x ⇨ (x ⊔ y) ∈ F from (himp_eq_one_iff.mpr (le_sup_left : x ≤ x ⊔ y)).symm ▸ F.one_mem
  le_sup_right := _root_.Quotient.ind₂ fun x y ↦
    show y ⇨ (x ⊔ y) ∈ F from (himp_eq_one_iff.mpr (le_sup_right : y ≤ x ⊔ y)).symm ▸ F.one_mem
  sup_le := _root_.Quotient.ind₂ fun x y ↦ _root_.Quotient.ind fun z hxz hyz ↦ by
    change (x ⊔ y) ⇨ z ∈ F
    rw [← CommResiduatedLattice.ldiv_eq_himp, ResiduatedLattice.sup_ldiv,
      CommResiduatedLattice.ldiv_eq_himp, CommResiduatedLattice.ldiv_eq_himp]
    exact F.inf_mem hxz hyz
  inf_le_left := _root_.Quotient.ind₂ fun x y ↦
    show (x ⊓ y) ⇨ x ∈ F from (himp_eq_one_iff.mpr (inf_le_left : x ⊓ y ≤ x)).symm ▸ F.one_mem
  inf_le_right := _root_.Quotient.ind₂ fun x y ↦
    show (x ⊓ y) ⇨ y ∈ F from (himp_eq_one_iff.mpr (inf_le_right : x ⊓ y ≤ y)).symm ▸ F.one_mem
  le_inf := _root_.Quotient.ind₂ fun z x ↦ _root_.Quotient.ind fun y hzx hzy ↦ by
    change z ⇨ (x ⊓ y) ∈ F
    rw [← CommResiduatedLattice.ldiv_eq_himp, ResiduatedLattice.ldiv_inf,
      CommResiduatedLattice.ldiv_eq_himp, CommResiduatedLattice.ldiv_eq_himp]
    exact F.inf_mem hzx hzy
  mul_assoc := _root_.Quotient.ind₂ fun x y ↦ _root_.Quotient.ind fun z ↦
    congrArg (mk F) (mul_assoc x y z)
  one_mul := _root_.Quotient.ind fun x ↦ congrArg (mk F) (one_mul x)
  mul_one := _root_.Quotient.ind fun x ↦ congrArg (mk F) (mul_one x)
  mul_comm := _root_.Quotient.ind₂ fun x y ↦ congrArg (mk F) (mul_comm x y)
  mul_le_iff_le_himp {q₁ q₂ q₃} := by
    induction q₁, q₂ using _root_.Quotient.inductionOn₂ with | _ x y =>
    induction q₃ using _root_.Quotient.inductionOn with | _ z =>
    change (x * y) ⇨ z ∈ F ↔ y ⇨ (x ⇨ z) ∈ F
    rw [← CommResiduatedLattice.ldiv_eq_himp, ← ResiduatedLattice.ldiv_ldiv,
      CommResiduatedLattice.ldiv_eq_himp, CommResiduatedLattice.ldiv_eq_himp]
  le_top := _root_.Quotient.ind fun x ↦ show x ⇨ ⊤ ∈ F from (himp_top x).symm ▸ F.one_mem
  bot_le := _root_.Quotient.ind fun x ↦ show ⊥ ⇨ x ∈ F from (bot_himp x).symm ▸ F.one_mem
  one_eq_top := congrArg (mk F) (one_eq_top (L := L))

/-- Quotient projection preserves binary meets `⊓`. -/
@[simp, grind =] theorem mk_inf (F : ResiduatedFilter L) (x y : L) :
    mk F (x ⊓ y) = mk F x ⊓ mk F y := rfl
/-- Quotient projection preserves binary joins `⊔`. -/
@[simp, grind =] theorem mk_sup (F : ResiduatedFilter L) (x y : L) :
    mk F (x ⊔ y) = mk F x ⊔ mk F y := rfl
/-- Quotient projection preserves monoidal multiplication `*`. -/
@[simp, grind =] theorem mk_mul (F : ResiduatedFilter L) (x y : L) :
    mk F (x * y) = mk F x * mk F y := rfl
/-- Quotient projection preserves residual implication `⇨`. -/
@[simp, grind =] theorem mk_himp (F : ResiduatedFilter L) (x y : L) :
    mk F (x ⇨ y) = mk F x ⇨ mk F y := rfl
/-- Quotient projection sends `⊥` to `⊥`. -/
@[simp, grind =] theorem mk_bot (F : ResiduatedFilter L) : mk F ⊥ = ⊥ := rfl
/-- Quotient projection sends `1` to `1`. -/
@[simp, grind =] theorem mk_one (F : ResiduatedFilter L) : mk F 1 = 1 := rfl
/-- Quotient projection sends `⊤` to `⊤`. -/
@[simp, grind =] theorem mk_top (F : ResiduatedFilter L) : mk F ⊤ = ⊤ := rfl
/-- Order characterization in `F.Quotient`: `mk F x ≤ mk F y` if and only if `x ⇨ y ∈ F`. -/
@[simp, grind =] theorem mk_le_mk_iff {F : ResiduatedFilter L} {x y : L} :
    mk F x ≤ mk F y ↔ x ⇨ y ∈ F := Iff.rfl
/-- An equivalence class `mk F x` equals `1` in `F.Quotient` if and only if `x ∈ F`. -/
@[simp, grind =] theorem mk_eq_one_iff {F : ResiduatedFilter L} {x : L} :
    mk F x = 1 ↔ x ∈ F := by
  change mk F x = mk F 1 ↔ x ∈ F
  rw [mk_eq_mk_iff, himp_one, one_mul, CommResiduatedLattice.one_himp]

/-- Canonical surjective residuated lattice morphism `L → L / F` sending `x ↦ mk F x`. -/
def mkHom (F : ResiduatedFilter L) : ResiduatedLatticeHom L F.Quotient :=
  ⟨mk F, mk_inf F, mk_sup F, mk_mul F, mk_himp F, mk_bot F, mk_one F⟩
/-- Definitional unfolding of `ResiduatedFilter.Quotient.mkHom`. -/
theorem mkHom_def (F : ResiduatedFilter L) :
    mkHom F = ⟨mk F, mk_inf F, mk_sup F, mk_mul F, mk_himp F, mk_bot F, mk_one F⟩ := rfl
/-- Coercion of `mkHom F` equals `mk F`. -/
@[simp, grind =] theorem coe_mkHom (F : ResiduatedFilter L) : ⇑(mkHom F) = mk F := rfl
/-- Evaluation of `mkHom F` at `x` equals `mk F x`. -/
@[simp, grind =] theorem mkHom_apply (F : ResiduatedFilter L) (x : L) : mkHom F x = mk F x := rfl
/-- The canonical quotient morphism `mkHom F : L → F.Quotient` is surjective. -/
theorem mkHom_surjective (F : ResiduatedFilter L) : Function.Surjective (mkHom F) := by
  intro q
  induction q using ind with | _ x => exact ⟨x, rfl⟩

/-- The quotient residuated lattice `F.Quotient` is nontrivial if and only if `F` is a proper
filter. -/
@[simp, grind =] theorem nontrivial_iff_isProper {F : ResiduatedFilter L} :
    Nontrivial F.Quotient ↔ F.IsProper := by
  rw [isProper_iff_bot_notMem]
  refine ⟨?_, fun hbot ↦ ⟨⊥, 1, fun h ↦ hbot (mk_eq_one_iff.mp h)⟩⟩
  rintro ⟨q₁, q₂, hne⟩ hbot
  induction q₁, q₂ using ind₂ with | _ _ _ =>
  exact hne (mk_eq_mk_iff.mpr (F.mem_of_le hbot bot_le))

/-- Descend a residuated lattice morphism `f : L → L'` sending every element of `F` to `1` to a
morphism `F.Quotient → L'`. -/
def descHom {L' : Type*} [BoundedCommResiduatedLattice L'] (F : ResiduatedFilter L)
    (f : ResiduatedLatticeHom L L') (hf : ∀ x ∈ F, f x = 1) :
    ResiduatedLatticeHom F.Quotient L' where
  toFun := _root_.Quotient.lift f fun x y hxy ↦ by
    obtain ⟨h₁, h₂⟩ := conRel_iff.mp hxy
    exact le_antisymm
      (BoundedCommResiduatedLattice.himp_eq_one_iff.mp (f.map_himp x y ▸ hf _ h₁))
      (BoundedCommResiduatedLattice.himp_eq_one_iff.mp (f.map_himp y x ▸ hf _ h₂))
  map_inf' := ind₂ fun x y ↦ by rw [← mk_inf]; exact f.map_inf x y
  map_sup' := ind₂ fun x y ↦ by rw [← mk_sup]; exact f.map_sup x y
  map_mul' := ind₂ fun x y ↦ by rw [← mk_mul]; exact f.map_mul x y
  map_himp' := ind₂ fun x y ↦ by rw [← mk_himp]; exact f.map_himp x y
  map_bot' := by rw [← mk_bot]; exact f.map_bot
  map_one' := by rw [← mk_one]; exact f.map_one

/-- Evaluation of `descHom F f hf` on `mk F x` equals `f x`. -/
@[simp, grind =] theorem descHom_mk {L' : Type*} [BoundedCommResiduatedLattice L']
    (F : ResiduatedFilter L) (f : ResiduatedLatticeHom L L') (hf : ∀ x ∈ F, f x = 1) (x : L) :
    descHom F f hf (mk F x) = f x := rfl
/-- Composing `descHom F f hf` with `mkHom F` recovers `f`. -/
@[simp, grind =] theorem descHom_comp_mkHom {L' : Type*} [BoundedCommResiduatedLattice L']
    (F : ResiduatedFilter L) (f : ResiduatedLatticeHom L L') (hf : ∀ x ∈ F, f x = 1) :
    (descHom F f hf).comp (mkHom F) = f := by ext x; rfl
end Quotient
end Quotient
end ResiduatedFilter

/-! ### Section 5: Non-Idempotent Benchmark and Proper Filter Quotient Witness -/

section Benchmarks
open scoped MVAlgebra

private lemma fst_pow_one_left {L M : Type*}
    [BoundedCommResiduatedLattice L] [BoundedCommResiduatedLattice M] (m : M) :
    ∀ n : ℕ, (((1 : L), m) ^ n).1 = 1
  | 0 => by rw [pow_zero]; rfl
  | n + 1 => by rw [pow_succ, Prod.fst_mul, fst_pow_one_left m n, one_mul]

/-- Concrete witness of a bounded commutative residuated lattice with non-idempotent multiplication
(`x * x ≠ x`), a strictly intermediate proper principal filter `⊥ < F < ⊤`, and a nontrivial
quotient residuated lattice `F.Quotient`, while `(⊤ : ResiduatedFilter L)` is not proper. -/
theorem exists_nonidempotent_and_proper_filter_quotient :
    ∃ (L : Type) (_ : BoundedCommResiduatedLattice L),
      (∃ x : L, x * x ≠ x) ∧ ¬ (⊤ : ResiduatedFilter L).IsProper ∧
      ∃ F : ResiduatedFilter L, ⊥ < F ∧ F < ⊤ ∧ F.IsProper ∧ Nontrivial F.Quotient := by
  refine ⟨Bool × MVAlgebra.AsResiduatedLattice (Set.Icc (0 : ℤ) 2), inferInstance, ?_, by simp, ?_⟩
  · let m₁ : Set.Icc (0 : ℤ) 2 := ⟨1, by decide, by decide⟩
    refine ⟨(1, MVAlgebra.toAsResiduatedLattice m₁), fun h ↦ ?_⟩
    have hm : ((MVAlgebra.ofAsResiduatedLattice
        ((MVAlgebra.toAsResiduatedLattice m₁ :
            MVAlgebra.AsResiduatedLattice (Set.Icc (0 : ℤ) 2)) *
          MVAlgebra.toAsResiduatedLattice m₁) : Set.Icc (0 : ℤ) 2) : ℤ) = 1 :=
      congrArg (fun p ↦ ((MVAlgebra.ofAsResiduatedLattice p.2 : Set.Icc (0 : ℤ) 2) : ℤ)) h
    rw [MVAlgebra.ofAsResiduatedLattice_mul, MVAlgebra.ofAsResiduatedLattice_toAsResiduatedLattice,
      coe_mvMul_icc] at hm
    change ((1 : ℤ) + 1 - 2) ⊔ 0 = 1 at hm
    omega
  · let a : Bool × MVAlgebra.AsResiduatedLattice (Set.Icc (0 : ℤ) 2) := (1, ⊥)
    have hprop : (ResiduatedFilter.principal a).IsProper := by
      rw [ResiduatedFilter.isProper_iff_bot_notMem, ResiduatedFilter.mem_principal_iff]
      rintro ⟨n, hn⟩
      have h1 : (a ^ n).1 ≤ (⊥ : Bool) := hn.1
      rw [fst_pow_one_left] at h1
      have htf : true ≤ false := h1
      exact absurd htf (by decide)
    have hne_bot : ResiduatedFilter.principal a ≠ ⊥ := fun hbot ↦ by
      have ha : a ∈ (⊥ : ResiduatedFilter _) := hbot ▸ ResiduatedFilter.mem_principal_self a
      have ha1 : a = 1 := ResiduatedFilter.mem_bot.mp ha
      have h02 : ((MVAlgebra.ofAsResiduatedLattice a.2 : Set.Icc (0 : ℤ) 2) : ℤ) =
          ((MVAlgebra.ofAsResiduatedLattice (1 : MVAlgebra.AsResiduatedLattice
            (Set.Icc (0 : ℤ) 2)) : Set.Icc (0 : ℤ) 2) : ℤ) :=
        congrArg (fun p ↦ ((MVAlgebra.ofAsResiduatedLattice p.2 : Set.Icc (0 : ℤ) 2) : ℤ)) ha1
      rw [show a.2 = ⊥ from rfl, MVAlgebra.ofAsResiduatedLattice_bot,
        MVAlgebra.ofAsResiduatedLattice_one, coe_mvZero_icc, coe_mvOne_icc] at h02
      change (0 : ℤ) = 2 at h02
      omega
    exact ⟨ResiduatedFilter.principal a, bot_le.lt_of_ne' hne_bot,
      lt_top_iff_ne_top.mpr (ResiduatedFilter.isProper_iff_ne_top.mp hprop),
      hprop, ResiduatedFilter.Quotient.nontrivial_iff_isProper.mpr hprop⟩

end Benchmarks
end Papers.arxiv_2211_15922
