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

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2211_13360.GL2Classes

import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Iterated Quandle Operations, Functors, and Enveloping Maps (Section 3)

Formalization of Section 3 (,
`document.tex`, lines 319--392) of Pedro Lopes and Manpreet Singh,
*Constructing an infinite family of quandles from a quandle* (`arXiv:2211.13360`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

We prove directly from the quandle axioms that iterating the quandle operation $n$ times yields a
quandle $\mathcal{Q}_n(Q)$ (`iter_isQuandle`), establish type preservation and periodicity for
finite-type quandles (`iter_type_eq_top_of_type_eq_top`, `isTrivial_iter_of_type_eq`,
`iterEquivAddOfTypeEq`), recall the concrete category `QuandleCat` and its iteration, conjugation,
and core functors from `PaperLib.Algebra.Quandle.Category` together with the natural
isomorphisms $\mathrm{Conj}_n \cong \boldsymbol{\mathcal{Q}_n} \circ \mathrm{Conj}$ in both
left- and right-conjugation conventions (`conjNFunctorIso`, `conjNegNFunctorIso`), and construct
the induced enveloping-group and inner-automorphism homomorphisms in both conventions.
-/

public section

open CategoryTheory
open scoped Quandles

namespace Papers.arxiv_2211_13360

universe u

/-! ### Iterated Quandle Axioms and Type Behavior -/

/-- For every `n : ℕ`, the $n$-times iterated operation `a *_n b = R_b^n(a)` on
`Quandle.Iter (n : ℤ) Q` satisfies axioms **Q1**, **Q2**, and **Q3**, proved explicitly via
recursive application of **Q3**. -/
theorem iter_isQuandle {Q : Type*} [Quandle Q] (n : ℕ) :
    (∀ x : Quandle.Iter (n : ℤ) Q, x ◃ x = x) ∧
    (∀ x y : Quandle.Iter (n : ℤ) Q, ∃! z : Quandle.Iter (n : ℤ) Q, x = y ◃ z) ∧
    (∀ x y z : Quandle.Iter (n : ℤ) Q, z ◃ (y ◃ x) = (z ◃ y) ◃ (z ◃ x)) := by
  have hfix_pow : ∀ (k : ℕ) (a : Q), (Rack.innerAut a ^ k) a = a := by
    intro k a
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', ShelfEquiv.mul_apply, Rack.innerAut_apply, ih, Quandle.fix]
  have hQ1 : ∀ x : Quandle.Iter (n : ℤ) Q, x ◃ x = x := fun x ↦ Quandle.Iter.ext <| by
    rw [Quandle.Iter.act_eq, Quandle.Iter.val_ofVal, zpow_natCast]
    exact hfix_pow n x.val
  have hQ2 : ∀ x y : Quandle.Iter (n : ℤ) Q, ∃! z : Quandle.Iter (n : ℤ) Q, x = y ◃ z := by
    intro x y
    refine ⟨Quandle.Iter.ofVal ((Rack.innerAut y.val ^ (-(n : ℤ))) x.val),
      Quandle.Iter.ext ?_, fun z hz ↦ Quandle.Iter.ext ?_⟩
    · rw [Quandle.Iter.act_eq, Quandle.Iter.val_ofVal, Quandle.Iter.val_ofVal,
        ← ShelfEquiv.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, ShelfEquiv.one_apply]
    · have hval := congrArg Quandle.Iter.val hz
      rw [Quandle.Iter.act_eq, Quandle.Iter.val_ofVal] at hval
      rw [Quandle.Iter.val_ofVal, hval, ← ShelfEquiv.mul_apply, ← zpow_add, neg_add_cancel,
        zpow_zero, ShelfEquiv.one_apply]
  have hdist_step : ∀ (k : ℕ) (a b c : Q),
      c ◃ ((Rack.innerAut b ^ k) a) = (Rack.innerAut (c ◃ b) ^ k) (c ◃ a) := by
    intro k a b c
    induction k generalizing a with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', ShelfEquiv.mul_apply, ShelfEquiv.mul_apply,
        Rack.innerAut_apply, Rack.innerAut_apply, Shelf.self_distrib, ih]
  have hdist_pow : ∀ (k : ℕ) (a b c : Q),
      (Rack.innerAut c ^ k) ((Rack.innerAut b ^ n) a) =
        (Rack.innerAut ((Rack.innerAut c ^ k) b) ^ n) ((Rack.innerAut c ^ k) a) := by
    intro k a b c
    induction k generalizing a b with
    | zero => rfl
    | succ k ih =>
      simp only [pow_succ', ShelfEquiv.mul_apply, Rack.innerAut_apply]
      rw [ih a b, hdist_step n]
  refine ⟨hQ1, hQ2, fun x y z ↦ Quandle.Iter.ext ?_⟩
  simp only [Quandle.Iter.act_eq, Quandle.Iter.val_ofVal, zpow_natCast]
  exact hdist_pow n x.val y.val z.val

/-- If `Quandle.type Q = ⊤` ($\infty$) and $n > 0$, then
`Quandle.type (Quandle.Iter (n : ℤ) Q) = ⊤`. -/
theorem iter_type_eq_top_of_type_eq_top {Q : Type*} [Quandle Q] (hQ : Quandle.type Q = ⊤)
    {n : ℕ} (hn : 0 < n) : Quandle.type (Quandle.Iter (n : ℤ) Q) = ⊤ :=
  Quandle.Iter.type_eq_top_of_type_eq_top hQ (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hn))

/-- If `Q` has finite type `n` (`Quandle.type Q = (n : ℕ∞)`), then $\mathcal{Q}_n(Q)$ is a trivial
quandle. -/
theorem isTrivial_iter_of_type_eq {Q : Type*} [Quandle Q] {n : ℕ}
    (hQ : Quandle.type Q = (n : ℕ∞)) : Shelf.IsTrivial (Quandle.Iter (n : ℤ) Q) :=
  Quandle.isNQuandle_iff_isTrivial_iter.mp (Quandle.type_eq_coe_iff.mp hQ).2.1

/-- If `Q` has finite type `n` (`Quandle.type Q = (n : ℕ∞)`), then
$\mathcal{Q}_{m + n}(Q) \cong \mathcal{Q}_m(Q)$ for every `m : ℤ`. -/
def iterEquivAddOfTypeEq {Q : Type*} [Quandle Q] {n : ℕ}
    (hQ : Quandle.type Q = (n : ℕ∞)) (m : ℤ) :
    Quandle.Iter (m + n) Q ≃◃ Quandle.Iter m Q :=
  Quandle.Iter.equivAddOfIsNQuandle (Quandle.type_eq_coe_iff.mp hQ).2.1 m

/-- Forward evaluation of `iterEquivAddOfTypeEq`. -/
@[simp, grind =] theorem iterEquivAddOfTypeEq_apply {Q : Type*} [Quandle Q] {n : ℕ}
    (hQ : Quandle.type Q = (n : ℕ∞)) (m : ℤ) (x : Quandle.Iter (m + n) Q) :
    iterEquivAddOfTypeEq hQ m x = Quandle.Iter.ofVal x.val := by rfl

/-- Inverse evaluation of `iterEquivAddOfTypeEq`. -/
@[simp, grind =] theorem iterEquivAddOfTypeEq_symm_apply {Q : Type*} [Quandle Q] {n : ℕ}
    (hQ : Quandle.type Q = (n : ℕ∞)) (m : ℤ) (y : Quandle.Iter m Q) :
    (iterEquivAddOfTypeEq hQ m).symm y = Quandle.Iter.ofVal y.val := by rfl

/-! ### Functors on `QuandleCat` and Natural Isomorphisms -/

/-- The iteration endofunctor $\boldsymbol{\mathcal{Q}_n} : \mathbf{Qnd} \to \mathbf{Qnd}$
sending each quandle `Q` to `Quandle.Iter n Q`. -/
@[expose] def iterFunctor (n : ℤ) : QuandleCat.{u} ⥤ QuandleCat.{u} :=
  Quandle.QuandleCat.iterFunctor n

/-- Object action of `iterFunctor n`. -/
@[simp, grind =] theorem iterFunctor_obj (n : ℤ) (Q : QuandleCat.{u}) :
    (iterFunctor n).obj Q = QuandleCat.of (Quandle.Iter n Q) := by rfl

/-- Morphism action of `iterFunctor n`. -/
@[simp, grind =] theorem iterFunctor_map_hom (n : ℤ) {P Q : QuandleCat.{u}} (f : P ⟶ Q)
    (x : Quandle.Iter n P) :
    ((iterFunctor n).map f).hom x = Quandle.Iter.ofVal (f.hom x.val) := by rfl

/-- Left-conjugation functor $\mathrm{Conj}^{\mathrm{L}} : \mathbf{Grp} \to \mathbf{Qnd}$
($x \triangleright y = x y x^{-1}$). -/
@[expose] def conjFunctor : GrpCat.{u} ⥤ QuandleCat.{u} :=
  Quandle.QuandleCat.conjFunctor

/-- Object action of `conjFunctor`. -/
@[simp, grind =] theorem conjFunctor_obj (G : GrpCat.{u}) :
    conjFunctor.obj G = QuandleCat.of (Quandle.Conj G) := by rfl

/-- Left $n$-conjugation functor $\mathrm{Conj}_n^{\mathrm{L}} : \mathbf{Grp} \to \mathbf{Qnd}$
($x \triangleright y = x^n y x^{-n}$). -/
@[expose] def conjNFunctor (n : ℤ) : GrpCat.{u} ⥤ QuandleCat.{u} :=
  Quandle.QuandleCat.conjNFunctor n

/-- Object action of `conjNFunctor n`. -/
@[simp, grind =] theorem conjNFunctor_obj (n : ℤ) (G : GrpCat.{u}) :
    (conjNFunctor n).obj G = QuandleCat.of (Quandle.ConjN n G) := by rfl

/-- Paper-convention right-conjugation functor $\mathrm{Conj} : \mathbf{Grp} \to \mathbf{Qnd}$
sending $G$ to `Quandle.ConjN (-1) G` ($y \triangleright x = y^{-1} x y$). -/
@[expose] def conjNegFunctor : GrpCat.{u} ⥤ QuandleCat.{u} :=
  conjNFunctor (-1)

/-- Object action of `conjNegFunctor`. -/
@[simp, grind =] theorem conjNegFunctor_obj (G : GrpCat.{u}) :
    conjNegFunctor.obj G = QuandleCat.of (Quandle.ConjN (-1) G) := by rfl

/-- Paper-convention right $n$-conjugation functor
$\mathrm{Conj}_n : \mathbf{Grp} \to \mathbf{Qnd}$ sending $G$ to `Quandle.ConjN (-n) G`
($y \triangleright x = y^{-n} x y^n$). -/
@[expose] def conjNegNFunctor (n : ℤ) : GrpCat.{u} ⥤ QuandleCat.{u} :=
  conjNFunctor (-n)

/-- Object action of `conjNegNFunctor n`. -/
@[simp, grind =] theorem conjNegNFunctor_obj (n : ℤ) (G : GrpCat.{u}) :
    (conjNegNFunctor n).obj G = QuandleCat.of (Quandle.ConjN (-n) G) := by rfl

/-- Core quandle functor $\mathrm{Core} : \mathbf{Grp} \to \mathbf{Qnd}$
($y \triangleright x = y x^{-1} y$). -/
@[expose] def coreFunctor : GrpCat.{u} ⥤ QuandleCat.{u} :=
  Quandle.QuandleCat.coreFunctor

/-- Object action of `coreFunctor`. -/
@[simp, grind =] theorem coreFunctor_obj (G : GrpCat.{u}) :
    coreFunctor.obj G = QuandleCat.of (Quandle.Core G) := by rfl

/-- Natural isomorphism
$\mathrm{Conj}_n^{\mathrm{L}} \cong \boldsymbol{\mathcal{Q}_n} \circ \mathrm{Conj}^{\mathrm{L}}$
of functors $\mathbf{Grp} \to \mathbf{Qnd}$. -/
def conjNFunctorIso (n : ℤ) : conjNFunctor.{u} n ≅ conjFunctor.{u} ⋙ iterFunctor.{u} n :=
  Quandle.QuandleCat.conjNFunctorIso n

/-- Componentwise evaluation of `(conjNFunctorIso n).hom.app G`. -/
theorem conjNFunctorIso_hom_app (n : ℤ) (G : GrpCat.{u}) (x : Quandle.ConjN n G) :
    ((conjNFunctorIso n).hom.app G).hom x = Quandle.Iter.ofVal (x.val : Quandle.Conj G) := by rfl

/-- Componentwise evaluation of `(conjNFunctorIso n).inv.app G`. -/
theorem conjNFunctorIso_inv_app (n : ℤ) (G : GrpCat.{u})
    (x : Quandle.Iter n (Quandle.Conj G)) :
    ((conjNFunctorIso n).inv.app G).hom x = Quandle.ConjN.ofVal (x.val : G) := by rfl

/-- In the paper's right-conjugation convention, natural isomorphism
$\mathrm{Conj}_n \cong \boldsymbol{\mathcal{Q}_n} \circ \mathrm{Conj}$ of functors
$\mathbf{Grp} \to \mathbf{Qnd}$. -/
def conjNegNFunctorIso (n : ℤ) :
    conjNegNFunctor.{u} n ≅ conjNegFunctor.{u} ⋙ iterFunctor.{u} n :=
  NatIso.ofComponents
    (fun G ↦ QuandleCat.isoOfEquiv (conjNIterEquiv n G).symm)
    (fun {G H} f ↦ Quandle.QuandleCat.hom_ext <| DFunLike.ext _ _ fun x ↦ by
      let y : Quandle.ConjN (-n) G := x
      change (conjNIterEquiv n H).symm (Quandle.ConjN.ofVal (f.hom y.val)) =
        Quandle.Iter.ofVal (Quandle.ConjN.map (-1) f.hom ((conjNIterEquiv n G).symm y).val)
      rw [conjNIterEquiv_symm_apply, conjNIterEquiv_symm_apply]
      rfl)

/-- Componentwise evaluation of `(conjNegNFunctorIso n).hom.app G`. -/
theorem conjNegNFunctorIso_hom_app (n : ℤ) (G : GrpCat.{u}) (x : Quandle.ConjN (-n) G) :
    ((conjNegNFunctorIso n).hom.app G).hom x =
      Quandle.Iter.ofVal (Quandle.ConjN.ofVal x.val) :=
  conjNIterEquiv_symm_apply x

/-- Componentwise evaluation of `(conjNegNFunctorIso n).inv.app G`. -/
theorem conjNegNFunctorIso_inv_app (n : ℤ) (G : GrpCat.{u})
    (x : Quandle.Iter n (Quandle.ConjN (-1) G)) :
    ((conjNegNFunctorIso n).inv.app G).hom x = Quandle.ConjN.ofVal x.val.val :=
  conjNIterEquiv_apply x

/-! ### Associated Group and Inner Automorphism Maps (Left-Conjugation Convention) -/

/-- Applying $\mathcal{Q}_n$ to the natural homomorphism
$\eta : Q \to \mathrm{Conj}(\mathrm{As}(Q))$ yields the quandle homomorphism
`Quandle.Iter n Q →◃ Quandle.ConjN n (Rack.EnvelGroup Q)` sending `x` to `toEnvelGroup Q x`. -/
def iterEnvelNaturalHom (n : ℤ) (Q : Type u) [Quandle Q] :
    Quandle.Iter n Q →◃ Quandle.ConjN n (Rack.EnvelGroup Q) :=
  (Quandle.Iter.conjEquivConjN n (Rack.EnvelGroup Q)).toShelfHom.comp
    (Quandle.Iter.map n (Rack.toEnvelGroup Q))

/-- Evaluation of `iterEnvelNaturalHom`. -/
@[simp, grind =] theorem iterEnvelNaturalHom_apply (n : ℤ) (Q : Type u) [Quandle Q]
    (x : Quandle.Iter n Q) :
    iterEnvelNaturalHom n Q x = Quandle.ConjN.ofVal (Rack.toEnvelGroup Q x.val) := by rfl

/-- The natural quandle homomorphism $\sigma : Q \to \mathrm{Conj}(\mathrm{Inn}(Q))$ sending
`x` to `Rack.innerAut x`. -/
def innerAutSubgroupHom (Q : Type u) [Quandle Q] :
    Q →◃ Quandle.Conj (Rack.innerAutSubgroup Q) where
  toFun x := (⟨Rack.innerAut x, Rack.innerAut_mem_innerAutSubgroup x⟩ : Rack.innerAutSubgroup Q)
  map_act' {x y} := Subtype.ext (Rack.conj_innerAut (Rack.innerAut x) y).symm

/-- Evaluation of `innerAutSubgroupHom`. -/
@[simp, grind =] theorem innerAutSubgroupHom_apply (Q : Type u) [Quandle Q] (x : Q) :
    ((innerAutSubgroupHom Q x : Rack.innerAutSubgroup Q) : Q ≃◃ Q) = Rack.innerAut x := by rfl

/-- Applying $\mathcal{Q}_n$ to $\sigma : Q \to \mathrm{Conj}(\mathrm{Inn}(Q))$ yields the quandle
homomorphism `Quandle.Iter n Q →◃ Quandle.ConjN n (Rack.innerAutSubgroup Q)` sending `x` to
`⟨Rack.innerAut x, _⟩`. -/
def iterInnerAutNaturalHom (n : ℤ) (Q : Type u) [Quandle Q] :
    Quandle.Iter n Q →◃ Quandle.ConjN n (Rack.innerAutSubgroup Q) :=
  (Quandle.Iter.conjEquivConjN n (Rack.innerAutSubgroup Q)).toShelfHom.comp
    (Quandle.Iter.map n (innerAutSubgroupHom Q))

/-- Evaluation of `iterInnerAutNaturalHom`. -/
@[simp, grind =] theorem iterInnerAutNaturalHom_apply (n : ℤ) (Q : Type u) [Quandle Q]
    (x : Quandle.Iter n Q) :
    iterInnerAutNaturalHom n Q x =
      Quandle.ConjN.ofVal ⟨Rack.innerAut x.val, Rack.innerAut_mem_innerAutSubgroup x.val⟩ := by
  rfl

/-- The group homomorphism $\psi : \mathrm{As}(\mathcal{Q}_n(Q)) \to \mathrm{As}(Q)$ sending each
generator `e_q` to `e_q^n`, constructed from the universal property of `Rack.EnvelGroup` by
verifying the defining relation $(e_q^n e_p e_q^{-n})^n = e_q^n e_p^n e_q^{-n}$. -/
def iterEnvelGroupHom (n : ℤ) (Q : Type u) [Quandle Q] :
    Rack.EnvelGroup (Quandle.Iter n Q) →* Rack.EnvelGroup Q :=
  Rack.toEnvelGroup.map
    { toFun := fun x ↦ (Rack.toEnvelGroup Q x.val ^ n : Rack.EnvelGroup Q)
      map_act' := fun {q p} ↦ by
        change Rack.toEnvelGroup Q ((Rack.innerAut q.val ^ n) p.val) ^ n =
          (Rack.toEnvelGroup Q q.val ^ n) * (Rack.toEnvelGroup Q p.val ^ n) *
            (Rack.toEnvelGroup Q q.val ^ n)⁻¹
        rw [Rack.toEnvelGroup_zpow_innerAut, conj_zpow] }

/-- Generator action of `iterEnvelGroupHom`. -/
@[simp, grind =] theorem iterEnvelGroupHom_toEnvelGroup (n : ℤ) (Q : Type u) [Quandle Q]
    (x : Quandle.Iter n Q) :
    iterEnvelGroupHom n Q (Rack.toEnvelGroup (Quandle.Iter n Q) x) =
      Rack.toEnvelGroup Q x.val ^ n :=
  Rack.toEnvelGroup.map_toEnvelGroup _ x

/-- The quandle homomorphism $\eta_n : \mathcal{Q}_n(Q) \to \mathrm{Conj}(\mathrm{As}(Q))$ sending
`x` to `e_x^n`, obtained by composing
$\eta : \mathcal{Q}_n(Q) \to \mathrm{Conj}(\mathrm{As}(\mathcal{Q}_n(Q)))$ with
$\mathrm{Conj}(\psi)$. -/
def iterToEnvelConjHom (n : ℤ) (Q : Type u) [Quandle Q] :
    Quandle.Iter n Q →◃ Quandle.Conj (Rack.EnvelGroup Q) :=
  (Quandle.Conj.map (iterEnvelGroupHom n Q)).comp (Rack.toEnvelGroup (Quandle.Iter n Q))

/-- Evaluation of `iterToEnvelConjHom`. -/
@[simp, grind =] theorem iterToEnvelConjHom_apply (n : ℤ) (Q : Type u) [Quandle Q]
    (x : Quandle.Iter n Q) :
    (iterToEnvelConjHom n Q x : Rack.EnvelGroup Q) = Rack.toEnvelGroup Q x.val ^ n :=
  iterEnvelGroupHom_toEnvelGroup n Q x

/-- The canonical group homomorphism $\mathrm{As}(Q) \to \mathrm{Inn}(Q)$ sending each generator
`e_x` to `Rack.innerAut x`. -/
def envelToInnerAut (Q : Type u) [Quandle Q] :
    Rack.EnvelGroup Q →* Rack.innerAutSubgroup Q :=
  Rack.toEnvelGroup.map (innerAutSubgroupHom Q)

/-- Generator action of `envelToInnerAut`. -/
@[simp, grind =] theorem envelToInnerAut_toEnvelGroup (Q : Type u) [Quandle Q] (x : Q) :
    (envelToInnerAut Q (Rack.toEnvelGroup Q x) : Q ≃◃ Q) = Rack.innerAut x :=
  congrArg Subtype.val (Rack.toEnvelGroup.map_toEnvelGroup (innerAutSubgroupHom Q) x)

/-- The canonical homomorphism `envelToInnerAut Q : As(Q) →* Inn(Q)` is surjective. -/
theorem surjective_envelToInnerAut (Q : Type u) [Quandle Q] :
    Function.Surjective (envelToInnerAut Q) := by
  rintro ⟨g, hg⟩
  have hmem : ∀ u, u ∈ Rack.innerAutSubgroup Q →
      ∃ w : Rack.EnvelGroup Q, (envelToInnerAut Q w : Q ≃◃ Q) = u := by
    intro u hu
    rw [Rack.innerAutSubgroup_def] at hu
    induction hu using Subgroup.closure_induction with
    | mem v hv =>
      obtain ⟨x, rfl⟩ := hv
      exact ⟨Rack.toEnvelGroup Q x, envelToInnerAut_toEnvelGroup Q x⟩
    | one => exact ⟨1, by simp⟩
    | mul _ _ _ _ ihu ihv =>
      obtain ⟨w₁, hw₁⟩ := ihu; obtain ⟨w₂, hw₂⟩ := ihv
      exact ⟨w₁ * w₂, by simp [hw₁, hw₂]⟩
    | inv _ _ ihu =>
      obtain ⟨w, hw⟩ := ihu
      exact ⟨w⁻¹, by simp [hw]⟩
  obtain ⟨w, hw⟩ := hmem g hg
  exact ⟨w, Subtype.ext hw⟩

/-- The quandle homomorphism $\sigma_n : \mathcal{Q}_n(Q) \to \mathrm{Conj}(\mathrm{Inn}(Q))$
sending `x` to `⟨Rack.innerAut x, _⟩ ^ n`, obtained by composing `iterToEnvelConjHom n Q` with
`Quandle.Conj.map (envelToInnerAut Q)`. -/
def iterToInnerAutConjHom (n : ℤ) (Q : Type u) [Quandle Q] :
    Quandle.Iter n Q →◃ Quandle.Conj (Rack.innerAutSubgroup Q) :=
  (Quandle.Conj.map (envelToInnerAut Q)).comp (iterToEnvelConjHom n Q)

/-- Evaluation of `iterToInnerAutConjHom`. -/
@[simp, grind =] theorem iterToInnerAutConjHom_apply (n : ℤ) (Q : Type u) [Quandle Q]
    (x : Quandle.Iter n Q) :
    (iterToInnerAutConjHom n Q x : Rack.innerAutSubgroup Q) =
      ⟨Rack.innerAut x.val, Rack.innerAut_mem_innerAutSubgroup x.val⟩ ^ n := by
  change envelToInnerAut Q (iterToEnvelConjHom n Q x) = _
  rw [iterToEnvelConjHom_apply, map_zpow]
  exact congrArg (· ^ n) (Subtype.ext (envelToInnerAut_toEnvelGroup Q x.val))

/-! ### Right-Conjugation `MulOpposite` Companions and Composition-Order Note -/

private lemma conjN_neg_op_act {n : ℤ} {G : Type*} [Group G] (a b : G) :
    (Quandle.ConjN.ofVal (MulOpposite.op a) : Quandle.ConjN (-n) Gᵐᵒᵖ) ◃
      Quandle.ConjN.ofVal (MulOpposite.op b) =
      Quandle.ConjN.ofVal (MulOpposite.op (a ^ n * b * a ^ (-n))) := by
  apply Quandle.ConjN.ext
  rw [Quandle.ConjN.act_eq, Quandle.ConjN.val_ofVal, Quandle.ConjN.val_ofVal,
    Quandle.ConjN.val_ofVal, neg_neg, ← MulOpposite.op_zpow, ← MulOpposite.op_zpow,
    ← MulOpposite.op_mul, ← MulOpposite.op_mul, mul_assoc]

/-- Right-conjugation `MulOpposite` companion of `iterEnvelNaturalHom`:
`x ↦ MulOpposite.op (Rack.toEnvelGroup Q x.val)` into
`Quandle.ConjN (-n) ((Rack.EnvelGroup Q)ᵐᵒᵖ)`. -/
def iterEnvelNaturalNegHom (n : ℤ) (Q : Type u) [Quandle Q] :
    Quandle.Iter n Q →◃ Quandle.ConjN (-n) ((Rack.EnvelGroup Q)ᵐᵒᵖ) where
  toFun x := Quandle.ConjN.ofVal (MulOpposite.op (Rack.toEnvelGroup Q x.val))
  map_act' {x y} := by
    rw [conjN_neg_op_act]
    congr 2
    simp only [Quandle.Iter.act_eq, Quandle.Iter.val_ofVal, zpow_neg]
    exact Rack.toEnvelGroup_zpow_innerAut x.val y.val n

/-- Evaluation of `iterEnvelNaturalNegHom`. -/
@[simp, grind =] theorem iterEnvelNaturalNegHom_apply (n : ℤ) (Q : Type u) [Quandle Q]
    (x : Quandle.Iter n Q) :
    iterEnvelNaturalNegHom n Q x =
      Quandle.ConjN.ofVal (MulOpposite.op (Rack.toEnvelGroup Q x.val)) := by rfl

/-- Right-conjugation `MulOpposite` companion of `innerAutSubgroupHom`:
`x ↦ MulOpposite.op ⟨Rack.innerAut x, Rack.innerAut_mem_innerAutSubgroup x⟩` into
`Quandle.ConjN (-1) ((Rack.innerAutSubgroup Q)ᵐᵒᵖ)`. -/
def innerAutSubgroupNegHom (Q : Type u) [Quandle Q] :
    Q →◃ Quandle.ConjN (-1) ((Rack.innerAutSubgroup Q)ᵐᵒᵖ) where
  toFun x :=
    Quandle.ConjN.ofVal
      (MulOpposite.op ⟨Rack.innerAut x, Rack.innerAut_mem_innerAutSubgroup x⟩)
  map_act' {x y} := by
    rw [conjN_neg_op_act]
    congr 2; ext1
    simpa using (Rack.conj_innerAut (Rack.innerAut x) y).symm

/-- Evaluation of `innerAutSubgroupNegHom`. -/
@[simp, grind =] theorem innerAutSubgroupNegHom_apply (Q : Type u) [Quandle Q] (x : Q) :
    innerAutSubgroupNegHom Q x =
      Quandle.ConjN.ofVal
        (MulOpposite.op ⟨Rack.innerAut x, Rack.innerAut_mem_innerAutSubgroup x⟩) := by rfl

/-- Right-conjugation `MulOpposite` companion of `iterInnerAutNaturalHom`:
`x ↦ MulOpposite.op ⟨Rack.innerAut x.val, Rack.innerAut_mem_innerAutSubgroup x.val⟩` into
`Quandle.ConjN (-n) ((Rack.innerAutSubgroup Q)ᵐᵒᵖ)`. -/
def iterInnerAutNaturalNegHom (n : ℤ) (Q : Type u) [Quandle Q] :
    Quandle.Iter n Q →◃ Quandle.ConjN (-n) ((Rack.innerAutSubgroup Q)ᵐᵒᵖ) where
  toFun x :=
    Quandle.ConjN.ofVal
      (MulOpposite.op ⟨Rack.innerAut x.val, Rack.innerAut_mem_innerAutSubgroup x.val⟩)
  map_act' {x y} := by
    rw [conjN_neg_op_act]
    congr 2; ext1
    simpa [conj_zpow] using (Rack.conj_innerAut (Rack.innerAut x.val ^ n) y.val).symm

/-- Evaluation of `iterInnerAutNaturalNegHom`. -/
@[simp, grind =] theorem iterInnerAutNaturalNegHom_apply (n : ℤ) (Q : Type u) [Quandle Q]
    (x : Quandle.Iter n Q) :
    iterInnerAutNaturalNegHom n Q x =
      Quandle.ConjN.ofVal
        (MulOpposite.op ⟨Rack.innerAut x.val, Rack.innerAut_mem_innerAutSubgroup x.val⟩) := by
  rfl

/-- Right-conjugation `MulOpposite` companion of `iterToEnvelConjHom`:
`x ↦ MulOpposite.op (Rack.toEnvelGroup Q x.val ^ n)` into
`Quandle.ConjN (-1) ((Rack.EnvelGroup Q)ᵐᵒᵖ)`. -/
def iterToEnvelConjNegHom (n : ℤ) (Q : Type u) [Quandle Q] :
    Quandle.Iter n Q →◃ Quandle.ConjN (-1) ((Rack.EnvelGroup Q)ᵐᵒᵖ) where
  toFun x := Quandle.ConjN.ofVal (MulOpposite.op (Rack.toEnvelGroup Q x.val ^ n))
  map_act' {x y} := by
    rw [conjN_neg_op_act]
    congr 2
    simp only [zpow_one, zpow_neg_one, Quandle.Iter.act_eq, Quandle.Iter.val_ofVal,
      Rack.toEnvelGroup_zpow_innerAut, conj_zpow]

/-- Evaluation of `iterToEnvelConjNegHom`. -/
@[simp, grind =] theorem iterToEnvelConjNegHom_apply (n : ℤ) (Q : Type u) [Quandle Q]
    (x : Quandle.Iter n Q) :
    iterToEnvelConjNegHom n Q x =
      Quandle.ConjN.ofVal (MulOpposite.op (Rack.toEnvelGroup Q x.val ^ n)) := by rfl

/-- Opposite-group homomorphism `(Rack.EnvelGroup Q)ᵐᵒᵖ →* (Rack.innerAutSubgroup Q)ᵐᵒᵖ` induced by
`envelToInnerAut Q`. -/
def envelToInnerAutOp (Q : Type u) [Quandle Q] :
    (Rack.EnvelGroup Q)ᵐᵒᵖ →* (Rack.innerAutSubgroup Q)ᵐᵒᵖ :=
  MonoidHom.op (envelToInnerAut Q)

/-- Generator action of `envelToInnerAutOp`. -/
@[simp, grind =] theorem envelToInnerAutOp_toEnvelGroup (Q : Type u) [Quandle Q] (x : Q) :
    envelToInnerAutOp Q (MulOpposite.op (Rack.toEnvelGroup Q x)) =
      MulOpposite.op ⟨Rack.innerAut x, Rack.innerAut_mem_innerAutSubgroup x⟩ :=
  congrArg MulOpposite.op (Subtype.ext (envelToInnerAut_toEnvelGroup Q x))

/-- The opposite-group homomorphism `envelToInnerAutOp Q` is surjective. -/
theorem surjective_envelToInnerAutOp (Q : Type u) [Quandle Q] :
    Function.Surjective (envelToInnerAutOp Q) := by
  rintro ⟨y⟩
  obtain ⟨w, hw⟩ := surjective_envelToInnerAut Q y
  exact ⟨MulOpposite.op w, congrArg MulOpposite.op hw⟩

/-- Right-conjugation `MulOpposite` companion of `iterToInnerAutConjHom`:
`x ↦ MulOpposite.op (⟨Rack.innerAut x.val, Rack.innerAut_mem_innerAutSubgroup x.val⟩ ^ n)` into
`Quandle.ConjN (-1) ((Rack.innerAutSubgroup Q)ᵐᵒᵖ)`. -/
def iterToInnerAutConjNegHom (n : ℤ) (Q : Type u) [Quandle Q] :
    Quandle.Iter n Q →◃ Quandle.ConjN (-1) ((Rack.innerAutSubgroup Q)ᵐᵒᵖ) :=
  (Quandle.ConjN.map (-1) (envelToInnerAutOp Q)).comp (iterToEnvelConjNegHom n Q)

/-- Evaluation of `iterToInnerAutConjNegHom`. -/
@[simp, grind =] theorem iterToInnerAutConjNegHom_apply (n : ℤ) (Q : Type u) [Quandle Q]
    (x : Quandle.Iter n Q) :
    iterToInnerAutConjNegHom n Q x =
      Quandle.ConjN.ofVal
        (MulOpposite.op
          (⟨Rack.innerAut x.val, Rack.innerAut_mem_innerAutSubgroup x.val⟩ ^ n)) := by
  change Quandle.ConjN.ofVal
    (envelToInnerAutOp Q (MulOpposite.op (Rack.toEnvelGroup Q x.val ^ n))) = _
  rw [MulOpposite.op_zpow, map_zpow, envelToInnerAutOp_toEnvelGroup, ← MulOpposite.op_zpow]

/-- Composition-order note: under right conjugation `Quandle.ConjN (-1)` combined with standard
left-applied function composition on `Inn(Q)`, the map `x ↦ Rack.innerAut x` is not a quandle
homomorphism on `Quandle.Conj (Equiv.Perm (Fin 3))` (whereas `x ↦ Rack.innerAut x` is a quandle
homomorphism into left conjugation `Quandle.Conj (Inn(Q))`, and
`x ↦ MulOpposite.op (Rack.innerAut x)` is a homomorphism into
`Quandle.ConjN (-1) ((Inn(Q))ᵐᵒᵖ)`). -/
theorem not_innerAut_hom_conjNNegOne_perm_fin3 :
    ¬ ∀ x y : Quandle.Conj (Equiv.Perm (Fin 3)),
        Quandle.ConjN.ofVal (n := -1) (Rack.innerAut (x ◃ y)) =
          Quandle.ConjN.ofVal (n := -1) (Rack.innerAut x) ◃
            Quandle.ConjN.ofVal (n := -1) (Rack.innerAut y) := by
  intro h
  let a : Quandle.Conj (Equiv.Perm (Fin 3)) := Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2
  let b : Quandle.Conj (Equiv.Perm (Fin 3)) := Equiv.swap (0 : Fin 3) 1
  let c : Quandle.Conj (Equiv.Perm (Fin 3)) := Equiv.swap (0 : Fin 3) 2
  have hab := congrArg (fun u ↦ (u.val : _ → _) c) (h a b)
  simp only [Quandle.ConjN.act_eq, Quandle.ConjN.val_ofVal, zpow_neg_one, neg_neg, zpow_one,
    ShelfEquiv.mul_apply, Rack.innerAut_apply, Rack.innerAut_inv_apply] at hab
  have h1 : (a ◃ b) ◃ c =
      (((a : Equiv.Perm (Fin 3)) * (b : Equiv.Perm (Fin 3)) * (a : Equiv.Perm (Fin 3))⁻¹) *
        (c : Equiv.Perm (Fin 3)) *
        ((a : Equiv.Perm (Fin 3)) * (b : Equiv.Perm (Fin 3)) * (a : Equiv.Perm (Fin 3))⁻¹)⁻¹ :
        Equiv.Perm (Fin 3)) := by simp only [Quandle.conj_act_eq_conj]
  have h2 : a ◃⁻¹ (b ◃ (a ◃ c)) =
      ((a : Equiv.Perm (Fin 3))⁻¹ *
        ((b : Equiv.Perm (Fin 3)) *
          ((a : Equiv.Perm (Fin 3)) * (c : Equiv.Perm (Fin 3)) * (a : Equiv.Perm (Fin 3))⁻¹) *
          (b : Equiv.Perm (Fin 3))⁻¹) *
        (a : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3)) := by
    simp only [Quandle.conj_invAct_eq, Quandle.conj_act_eq_conj]
  rw [h1, h2] at hab
  exact absurd hab (by decide)

end Papers.arxiv_2211_13360

end
