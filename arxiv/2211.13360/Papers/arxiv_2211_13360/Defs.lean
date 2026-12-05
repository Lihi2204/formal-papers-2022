module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Lopes, Manpreet Singh, "Constructing
   an infinite family of quandles from a quandle", arXiv:2211.13360,
   https://arxiv.org/abs/2211.13360. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quandle.Category
public import PaperLib.Algebra.Quandle.Iteration
public import Mathlib.Basic.Complex.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Bruhat
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NormalForm

import Mathlib.Tactic.Group
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CenterFinTwo

/-! # Shared Definitions for `arXiv:2211.13360` -/

public section

open CategoryTheory
open scoped Quandles

namespace Papers.arxiv_2211_13360

universe u

/-- Abbreviation recalling the category `Quandle.QuandleCat` of quandles. -/
abbrev QuandleCat := Quandle.QuandleCat

namespace QuandleCat
/-- Object constructor for `QuandleCat`. -/
abbrev of (Q : Type u) [Quandle Q] : QuandleCat.{u} := Quandle.QuandleCat.of Q
/-- Bundled morphisms in `QuandleCat` wrapping `ShelfHom`. -/
abbrev Hom := Quandle.QuandleCat.Hom
/-- Morphism constructor for `QuandleCat`. -/
abbrev ofHom {X Y : Type u} [Quandle X] [Quandle Y] (f : X →◃ Y) : of X ⟶ of Y :=
  Quandle.QuandleCat.ofHom f
/-- Construct an isomorphism in `QuandleCat` from a `ShelfEquiv`. -/
@[expose] def isoOfEquiv {X Y : QuandleCat.{u}} (e : X ≃◃ Y) : X ≅ Y :=
  ShelfEquiv.toQuandleCatIso e
@[simp, grind =] theorem id_hom_apply (X : QuandleCat.{u}) (x : X) : (𝟙 X : X ⟶ X).hom x = x := rfl
@[simp, grind =] theorem comp_hom_apply {X Y Z : QuandleCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : X) : (f ≫ g).hom x = g.hom (f.hom x) := rfl
@[simp, grind =] theorem isoOfEquiv_hom {X Y : QuandleCat.{u}} (e : X ≃◃ Y) :
    (isoOfEquiv e).hom.hom = e.toShelfHom := rfl
@[simp, grind =] theorem isoOfEquiv_inv {X Y : QuandleCat.{u}} (e : X ≃◃ Y) :
    (isoOfEquiv e).inv.hom = e.symm.toShelfHom := rfl
end QuandleCat

/-- Three-element quandle on `Fin 3` witnessing non-injectivity of `η : Q → As(Q)`. -/
@[ext] structure ThreeElementNonInjectiveAs where
  /-- Wraps a residue class in `Fin 3`. -/ ofFin ::
  /-- Extracts the underlying `Fin 3` index. -/ val : Fin 3
  deriving DecidableEq

namespace ThreeElementNonInjectiveAs
/-- Underlying operation on `Fin 3`: `0` swaps `1` and `2`, while `1` and `2` act trivially. -/
@[expose] def actFin3 : Fin 3 → Fin 3 → Fin 3
  | 0, 0 => 0 | 0, 1 => 2 | 0, 2 => 1 | 1, y => y | 2, y => y
/-- Canonical `Quandle` instance on `ThreeElementNonInjectiveAs`. -/
instance instQuandle : Quandle ThreeElementNonInjectiveAs where
  act x y := ofFin (actFin3 x.val y.val)
  invAct x y := ofFin (actFin3 x.val y.val)
  self_distrib {x y z} := ThreeElementNonInjectiveAs.ext <|
    (by decide : ∀ a b c : Fin 3,
      actFin3 a (actFin3 b c) = actFin3 (actFin3 a b) (actFin3 a c)) x.val y.val z.val
  left_inv x y := ThreeElementNonInjectiveAs.ext <|
    (by decide : ∀ a b : Fin 3, actFin3 a (actFin3 a b) = b) x.val y.val
  right_inv x y := ThreeElementNonInjectiveAs.ext <|
    (by decide : ∀ a b : Fin 3, actFin3 a (actFin3 a b) = b) x.val y.val
  fix {x} := ThreeElementNonInjectiveAs.ext <|
    (by decide : ∀ a : Fin 3, actFin3 a a = a) x.val
@[simp, grind =] theorem act_eq (x y : ThreeElementNonInjectiveAs) :
    x ◃ y = ofFin (actFin3 x.val y.val) := by rfl
end ThreeElementNonInjectiveAs

/-- Formal syntax tree of quandle expressions built from generators `Q` using `◃` and `◃⁻¹`. -/
inductive QuandleExpr (Q : Type*) where
  /-- An atomic generator `q : Q`. -/ | atom (q : Q)
  /-- Forward product `e₂ ◃ e₁` (corresponding to `e₁ * e₂`). -/ | act (e₁ e₂ : QuandleExpr Q)
  /-- Inverse product `e₂ ◃⁻¹ e₁` (corresponding to `e₁ *⁻¹ e₂`). -/
  | invAct (e₁ e₂ : QuandleExpr Q)

namespace QuandleExpr
/-- Evaluation of a `QuandleExpr Q` in a quandle `Q`. -/
def eval {Q : Type*} [Quandle Q] : QuandleExpr Q → Q
  | atom q => q
  | act e₁ e₂ => eval e₂ ◃ eval e₁
  | invAct e₁ e₂ => eval e₂ ◃⁻¹ eval e₁
@[simp, grind =] theorem eval_atom {Q : Type*} [Quandle Q] (q : Q) : (atom q).eval = q := by rfl
@[simp, grind =] theorem eval_act {Q : Type*} [Quandle Q] (e₁ e₂ : QuandleExpr Q) :
    (act e₁ e₂).eval = e₂.eval ◃ e₁.eval := by rfl
@[simp, grind =] theorem eval_invAct {Q : Type*} [Quandle Q] (e₁ e₂ : QuandleExpr Q) :
    (invAct e₁ e₂).eval = e₂.eval ◃⁻¹ e₁.eval := by rfl
end QuandleExpr

/-- Canonical left-associated word predicate on a base `a₀ : Q` and signed list `l`. -/
def IsCanonicalLeftWord {Q : Type*} (a₀ : Q) (l : List (ℤ × Q)) : Prop :=
  (∀ p ∈ l, p.1 = 1 ∨ p.1 = -1) ∧
  (match l with | [] => True | (_, a₁) :: _ => a₀ ≠ a₁) ∧
  l.IsChain (fun p q ↦ p.2 = q.2 → p.1 = q.1)
theorem isCanonicalLeftWord_def {Q : Type*} (a₀ : Q) (l : List (ℤ × Q)) :
    IsCanonicalLeftWord a₀ l =
      ((∀ p ∈ l, p.1 = 1 ∨ p.1 = -1) ∧
        (match l with | [] => True | (_, a₁) :: _ => a₀ ≠ a₁) ∧
        l.IsChain (fun p q ↦ p.2 = q.2 → p.1 = q.1)) := by rfl
/-- A subquandle `P : Subquandle Q` is an $n$-subquandle if `P` itself is an $n$-quandle. -/
def IsNSubquandle (n : ℕ) {Q : Type*} [Quandle Q] (P : Subquandle Q) : Prop :=
  Quandle.IsNQuandle n P
theorem isNSubquandle_def (n : ℕ) {Q : Type*} [Quandle Q] (P : Subquandle Q) :
    IsNSubquandle n P = Quandle.IsNQuandle n P := by rfl

/-- The connected component (`Inn(Q)`-orbit) of `x : Q` viewed as a `Subquandle Q`. -/
def orbitSubquandle {Q : Type*} [Quandle Q] (x : Q) : Subquandle Q where
  carrier := MulAction.orbit (Rack.innerAutSubgroup Q) x
  act_mem' {a _} _ := fun ⟨g, hg⟩ ↦
    hg ▸ ⟨⟨Rack.innerAut a, Rack.innerAut_mem_innerAutSubgroup a⟩ * g, rfl⟩
  invAct_mem' {a _} _ := fun ⟨g, hg⟩ ↦
    hg ▸ ⟨⟨(Rack.innerAut a)⁻¹, Subgroup.inv_mem _ (Rack.innerAut_mem_innerAutSubgroup a)⟩ * g, rfl⟩
theorem orbitSubquandle_def {Q : Type*} [Quandle Q] (x : Q) :
    (orbitSubquandle x : Set Q) = MulAction.orbit (Rack.innerAutSubgroup Q) x := by rfl
@[simp, grind =] theorem mem_orbitSubquandle {Q : Type*} [Quandle Q] {x y : Q} :
    y ∈ orbitSubquandle x ↔ y ∈ MulAction.orbit (Rack.innerAutSubgroup Q) x := Iff.rfl
@[simp] theorem coe_orbitSubquandle {Q : Type*} [Quandle Q] (x : Q) :
    (orbitSubquandle x : Set Q) = MulAction.orbit (Rack.innerAutSubgroup Q) x := by rfl
theorem self_mem_orbitSubquandle {Q : Type*} [Quandle Q] (x : Q) : x ∈ orbitSubquandle x :=
  MulAction.mem_orbit_self x
/-- The set of connected components (`Inn`-orbit subquandles) of `Q` that are `k`-quandles. -/
def nQuandleComponents (k : ℕ) (Q : Type*) [Quandle Q] : Set (Subquandle Q) :=
  {C : Subquandle Q | C ∈ Set.range orbitSubquandle ∧ Quandle.IsNQuandle k C}
theorem nQuandleComponents_def (k : ℕ) (Q : Type*) [Quandle Q] :
    nQuandleComponents k Q = {C | C ∈ Set.range orbitSubquandle ∧ Quandle.IsNQuandle k C} := by rfl
@[simp, grind =] theorem mem_nQuandleComponents {k : ℕ} {Q : Type*} [Quandle Q]
    {C : Subquandle Q} :
    C ∈ nQuandleComponents k Q ↔ C ∈ Set.range orbitSubquandle ∧ Quandle.IsNQuandle k C := Iff.rfl
/-- The set of connected components (`Inn`-orbit subquandles) of `Q` that are trivial. -/
def trivialComponents (Q : Type*) [Quandle Q] : Set (Subquandle Q) :=
  {C : Subquandle Q | C ∈ Set.range orbitSubquandle ∧ Shelf.IsTrivial C}
theorem trivialComponents_def (Q : Type*) [Quandle Q] :
    trivialComponents Q = {C | C ∈ Set.range orbitSubquandle ∧ Shelf.IsTrivial C} := by rfl
@[simp, grind =] theorem mem_trivialComponents {Q : Type*} [Quandle Q] {C : Subquandle Q} :
    C ∈ trivialComponents Q ↔ C ∈ Set.range orbitSubquandle ∧ Shelf.IsTrivial C := Iff.rfl

section GroupConjugacy
variable {G : Type*} [Group G]
/-- The group conjugacy class `{x : ConjN m G | IsConj x.val g}` as a `Subquandle`. -/
def conjClassSubquandle (m : ℤ) (g : G) : Subquandle (Quandle.ConjN m G) where
  carrier := {x : Quandle.ConjN m G | IsConj x.val g}
  act_mem' {x _} _ hy := (isConj_iff.mpr ⟨x.val ^ m, by simp [zpow_neg]⟩).symm.trans hy
  invAct_mem' {x _} _ hy := (isConj_iff.mpr ⟨x.val ^ (-m), by simp⟩).symm.trans hy
theorem conjClassSubquandle_def (m : ℤ) (g : G) :
    (conjClassSubquandle m g : Set (Quandle.ConjN m G)) =
      {x : Quandle.ConjN m G | IsConj x.val g} := by rfl
@[simp, grind =] theorem mem_conjClassSubquandle {m : ℤ} {g : G} {x : Quandle.ConjN m G} :
    x ∈ conjClassSubquandle m g ↔ IsConj x.val g := Iff.rfl
theorem self_mem_conjClassSubquandle (m : ℤ) (g : G) :
    Quandle.ConjN.ofVal g ∈ conjClassSubquandle m g := IsConj.refl g
instance instNonemptyConjClassSubquandle (m : ℤ) (g : G) :
    Nonempty (conjClassSubquandle m g) :=
  ⟨⟨Quandle.ConjN.ofVal g, self_mem_conjClassSubquandle m g⟩⟩
/-- Conjugacy class of `g : G` as a subquandle of `Quandle.ConjN (-1) G`. -/
def conjClass (g : G) : Subquandle (Quandle.ConjN (-1) G) := conjClassSubquandle (-1) g
theorem conjClass_def (g : G) : conjClass g = conjClassSubquandle (-1) g := by rfl
@[simp, grind =] theorem mem_conjClass_iff {g : G} {x : Quandle.ConjN (-1) G} :
    x ∈ conjClass g ↔ IsConj x.val g := Iff.rfl
theorem mem_conjClass_self (g : G) : Quandle.ConjN.ofVal g ∈ conjClass g :=
  self_mem_conjClassSubquandle (-1) g
instance instNonemptyConjClass (g : G) : Nonempty (conjClass g) :=
  ⟨⟨Quandle.ConjN.ofVal g, mem_conjClass_self g⟩⟩
/-- Conjugacy class of `g : G` as a subquandle of `Quandle.Conj G`. -/
def conjClassConj (g : G) : Subquandle (Quandle.Conj G) where
  carrier := {x : Quandle.Conj G | IsConj (x : G) g}
  act_mem' {x y} _ hy := by
    change IsConj ((x : G) * (y : G) * (x : G)⁻¹) g
    exact (isConj_iff.mpr ⟨(x : G)⁻¹, by group⟩).trans hy
  invAct_mem' {x y} _ hy := by
    change IsConj ((x ◃⁻¹ y : Quandle.Conj G) : G) g
    rw [Quandle.conj_invAct_eq]
    exact (isConj_iff.mpr ⟨(x : G), by group⟩).trans hy
theorem conjClassConj_def (g : G) :
    (conjClassConj g : Set (Quandle.Conj G)) = {x : Quandle.Conj G | IsConj (x : G) g} := by rfl
@[simp, grind =] theorem mem_conjClassConj_iff {g : G} {x : Quandle.Conj G} :
    x ∈ conjClassConj g ↔ IsConj (x : G) g := Iff.rfl
end GroupConjugacy

/-- Invertible lower-triangular `2 × 2` complex matrix with diagonal entries `a, d : ℂˣ`. -/
def lowerTriGL (a d : ℂˣ) (c : ℂ) : GL (Fin 2) ℂ :=
  TauCeti.GL2WeylElement ℂ * TauCeti.GL2Borel.mk d a c * TauCeti.GL2WeylElement ℂ
theorem lowerTriGL_def (a d : ℂˣ) (c : ℂ) :
    lowerTriGL a d c =
      TauCeti.GL2WeylElement ℂ * TauCeti.GL2Borel.mk d a c * TauCeti.GL2WeylElement ℂ := by rfl
/-- The diagonal conjugacy-class subquandle $M_{a, b}$ in `Quandle.ConjN m (GL (Fin 2) ℂ)`. -/
def glDiagSubquandle (m : ℤ) (a b : ℂˣ) : Subquandle (Quandle.ConjN m (GL (Fin 2) ℂ)) :=
  conjClassSubquandle m (TauCeti.diagGL ![a, b])
theorem glDiagSubquandle_def (m : ℤ) (a b : ℂˣ) :
    glDiagSubquandle m a b = conjClassSubquandle m (TauCeti.diagGL ![a, b]) := by rfl
@[simp, grind =] theorem mem_glDiagSubquandle {m : ℤ} {a b : ℂˣ}
    {x : Quandle.ConjN m (GL (Fin 2) ℂ)} :
    x ∈ glDiagSubquandle m a b ↔ IsConj x.val (TauCeti.diagGL ![a, b]) := Iff.rfl
/-- The Jordan conjugacy-class subquandle $M_a$ in `Quandle.ConjN m (GL (Fin 2) ℂ)`. -/
def glJordanSubquandle (m : ℤ) (a : ℂˣ) : Subquandle (Quandle.ConjN m (GL (Fin 2) ℂ)) :=
  conjClassSubquandle m (TauCeti.jordanGL a (1 : ℂ))
theorem glJordanSubquandle_def (m : ℤ) (a : ℂˣ) :
    glJordanSubquandle m a = conjClassSubquandle m (TauCeti.jordanGL a (1 : ℂ)) := by rfl
@[simp, grind =] theorem mem_glJordanSubquandle {m : ℤ} {a : ℂˣ}
    {x : Quandle.ConjN m (GL (Fin 2) ℂ)} :
    x ∈ glJordanSubquandle m a ↔ IsConj x.val (TauCeti.jordanGL a (1 : ℂ)) := Iff.rfl
/-- The singleton scalar subquandle $\{a I\}$ in `Quandle.ConjN m (GL (Fin 2) ℂ)`. -/
def glScalarSubquandle (m : ℤ) (a : ℂˣ) : Subquandle (Quandle.ConjN m (GL (Fin 2) ℂ)) :=
  conjClassSubquandle m (Matrix.GeneralLinearGroup.scalar (Fin 2) a)
theorem glScalarSubquandle_def (m : ℤ) (a : ℂˣ) :
    glScalarSubquandle m a =
      conjClassSubquandle m (Matrix.GeneralLinearGroup.scalar (Fin 2) a) := by rfl
@[simp, grind =] theorem mem_glScalarSubquandle {m : ℤ} {a : ℂˣ}
    {x : Quandle.ConjN m (GL (Fin 2) ℂ)} :
    x ∈ glScalarSubquandle m a ↔ x.val = Matrix.GeneralLinearGroup.scalar (Fin 2) a :=
  ⟨fun h ↦ (TauCeti.eq_of_mem_range_scalar_of_isConj ⟨(a : ℂ), rfl⟩ h.symm).symm,
    fun h ↦ by change IsConj x.val _; rw [h]⟩
/-- Conjugacy class $M_{\mu_1, \mu_2}$ of `TauCeti.diagGL ![μ₁, μ₂]` in `ConjN (-1)`. -/
def diagClass (μ₁ μ₂ : ℂˣ) : Subquandle (Quandle.ConjN (-1) (GL (Fin 2) ℂ)) :=
  glDiagSubquandle (-1) μ₁ μ₂
theorem diagClass_def (μ₁ μ₂ : ℂˣ) : diagClass μ₁ μ₂ = glDiagSubquandle (-1) μ₁ μ₂ := by rfl
@[simp, grind =] theorem mem_diagClass_iff {μ₁ μ₂ : ℂˣ} {x : Quandle.ConjN (-1) (GL (Fin 2) ℂ)} :
    x ∈ diagClass μ₁ μ₂ ↔ IsConj x.val (TauCeti.diagGL ![μ₁, μ₂]) := Iff.rfl
theorem mem_diagClass_self (μ₁ μ₂ : ℂˣ) :
    Quandle.ConjN.ofVal (TauCeti.diagGL ![μ₁, μ₂]) ∈ diagClass μ₁ μ₂ := IsConj.refl _
instance instNonemptyDiagClass (μ₁ μ₂ : ℂˣ) : Nonempty (diagClass μ₁ μ₂) :=
  ⟨⟨Quandle.ConjN.ofVal (TauCeti.diagGL ![μ₁, μ₂]), mem_diagClass_self μ₁ μ₂⟩⟩
/-- Conjugacy class $M_\mu$ of `TauCeti.jordanGL μ 1` in `ConjN (-1)`. -/
def jordanClass (μ : ℂˣ) : Subquandle (Quandle.ConjN (-1) (GL (Fin 2) ℂ)) :=
  glJordanSubquandle (-1) μ
theorem jordanClass_def (μ : ℂˣ) : jordanClass μ = glJordanSubquandle (-1) μ := by rfl
@[simp, grind =] theorem mem_jordanClass_iff {μ : ℂˣ} {x : Quandle.ConjN (-1) (GL (Fin 2) ℂ)} :
    x ∈ jordanClass μ ↔ IsConj x.val (TauCeti.jordanGL μ 1) := Iff.rfl
theorem mem_jordanClass_self (μ : ℂˣ) :
    Quandle.ConjN.ofVal (TauCeti.jordanGL μ 1) ∈ jordanClass μ := IsConj.refl _
instance instNonemptyJordanClass (μ : ℂˣ) : Nonempty (jordanClass μ) :=
  ⟨⟨Quandle.ConjN.ofVal (TauCeti.jordanGL μ 1), mem_jordanClass_self μ⟩⟩

end Papers.arxiv_2211_13360
