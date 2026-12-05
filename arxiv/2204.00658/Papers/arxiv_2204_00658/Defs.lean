module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Caruso, Agnès David, Ariane Mézard,
   "Can we dream of a 1-adic Langlands correspondence?", arXiv:2204.00658,
   https://arxiv.org/abs/2204.00658. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.Data.PFun
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.TypeStar

/-!
# Core Definitions for $\mathbb{F}_1$- and $\mathbb{F}_{1^n}$-Vector Spaces

This module establishes the foundational mathematical definitions from Section 2 and
Appendix A.1--A.2 of Xavier Caruso, Agnès David, and Ariane Mézard, *Can we dream of a
1-adic Langlands correspondence?* (`arXiv:2204.00658`).

## Main declarations

- `nat_sub_one_mul_qInt`: natural-number telescoping identity $(q - 1) [n]_q = q^n - 1$ for
  $q \ge 1$, stated on the canonical $q$-integer `QAnalogue.qInt`.
- `SymF1Two` and `SymF1TwoTuple`: the characteristic-one symmetric powers
  $\mathrm{Sym}^k \mathbb{F}_1^2$ and $\mathrm{Sym}^{\underline{k}} \mathbb{F}_1^2$ with
  canonical actions of $\mathfrak{S}_2$ and $\mathfrak{S}_2^f$.
- `VectF1`: the category $\mathbb{F}_1\text{-}\mathbf{Vect}$ of sets and partially defined
  functions (`PFun`), with standard objects `stdSpace`, isomorphism classification
  `vectF1_isoEquiv`, and automorphism-group identification `vectF1_autMulEquiv`.
- `VectF1Pow`: the category $\mathbb{F}_{1^n}\text{-}\mathbf{Vect}$ of sets and $n$-tuples
  of partially defined functions, with `scalarExt`, `aRes`, `mRes`, `prodRes`, and Frobenius
  shifts `aResFrob` and `mResFrob`.

## Source correspondence

- `dream-arxiv.tex` (`arXiv:2204.00658`):
  Section 2 (`sec:f1`, `eq:cardGLdFq`, lines 872--883 and 993--1005),
  Appendix A.1 (`app:f1-review`, lines 1087--1125),
  Appendix A.2 (`app:f1-galois`, `def:F1nev`, lines 1228--1276).

## Formalization notes

None in this definitions module; see `Papers/arxiv_2204_00658/README.md` (`## Formalization Notes`)
for technical clarifications and counterexamples proved in the theorem modules.
-/

public section

namespace Papers.arxiv_2204_00658

open CategoryTheory

universe u

/-! ### Natural-number identity for $q$-integers -/

/-- Natural-number identity $(q - 1) [n]_q = q^n - 1$ for $q \ge 1$. -/
theorem nat_sub_one_mul_qInt {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    (q - 1) * QAnalogue.qInt q n = q ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [QAnalogue.qInt_succ, mul_add, ih, pow_succ']
    have h1 : 1 ≤ q ^ n := Nat.one_le_pow n q hq
    have h2 : q ^ n ≤ q * q ^ n := Nat.le_mul_of_pos_left _ hq
    have h3 : (q - 1) * q ^ n = q * q ^ n - q ^ n := by
      rw [Nat.sub_mul, one_mul]
    rw [h3]
    omega

/-! ### Symmetric powers $\mathrm{Sym}^k \mathbb{F}_1^2$ -/

/-- The characteristic-one symmetric power $\mathrm{Sym}^k \mathbb{F}_1^2$, modeled as
degree-$k$ bivariate monomials $X^{a} Y^{b}$ with $a + b = k$. -/
@[ext]
structure SymF1Two (k : ℕ) : Type where
  /-- Exponent pair $(a, b) \in \mathbb{N}^2$ representing $X^a Y^b$. -/
  exp : Fin 2 → ℕ
  /-- Total degree equals $k$. -/
  sum_eq : exp 0 + exp 1 = k

namespace SymF1Two

/-- Construct a monomial $X^a Y^b \in \mathrm{Sym}^{a+b} \mathbb{F}_1^2$. -/
def mkPair {k : ℕ} (a b : ℕ) (h : a + b = k) : SymF1Two k :=
  ⟨fun i ↦ if i = 0 then a else b, h⟩

@[simp]
theorem mkPair_exp_zero {k : ℕ} (a b : ℕ) (h : a + b = k) :
    (mkPair a b h).exp 0 = a := by
  rfl

@[simp]
theorem mkPair_exp_one {k : ℕ} (a b : ℕ) (h : a + b = k) :
    (mkPair a b h).exp 1 = b := by
  rfl

instance instSMulPerm (k : ℕ) : SMul (Equiv.Perm (Fin 2)) (SymF1Two k) where
  smul σ m :=
    ⟨fun i ↦ m.exp (σ⁻¹ i), by
      have h : (∑ i : Fin 2, m.exp (σ⁻¹ i)) = ∑ i : Fin 2, m.exp i :=
        Equiv.sum_comp σ⁻¹ m.exp
      simpa [Fin.sum_univ_two] using h.trans m.sum_eq⟩

@[simp]
theorem smul_exp {k : ℕ} (σ : Equiv.Perm (Fin 2)) (m : SymF1Two k) (i : Fin 2) :
    (σ • m).exp i = m.exp (σ⁻¹ i) := by
  rfl

instance instMulActionPerm (k : ℕ) : MulAction (Equiv.Perm (Fin 2)) (SymF1Two k) where
  one_smul m := by ext i; simp
  mul_smul σ τ m := by ext i; simp [Equiv.Perm.mul_apply]

end SymF1Two

/-- The Cartesian product $\mathrm{Sym}^{\underline{k}} \mathbb{F}_1^2 =
\prod_{i=0}^{f-1} \mathrm{Sym}^{k_i} \mathbb{F}_1^2$ equipped with the componentwise action of
$\mathrm{GL}_2(\mathbb{F}_{1^f}) = \mathfrak{S}_2^f$. -/
abbrev SymF1TwoTuple {f : ℕ} (k : Fin f → ℕ) : Type :=
  ∀ i : Fin f, SymF1Two (k i)

/-! ### The category $\mathbb{F}_1\text{-}\mathbf{Vect}$ -/

/-- Objects of the category $\mathbb{F}_1\text{-}\mathbf{Vect}$: sets (types in universe `u`). -/
@[ext]
structure VectF1 : Type (u + 1) where
  /-- The underlying set of an $\mathbb{F}_1$-vector space. -/
  carrier : Type u

namespace VectF1

/-- Wrap a type as an object of `VectF1`. -/
abbrev of (X : Type u) : VectF1.{u} := ⟨X⟩

/-- Morphisms in $\mathbb{F}_1\text{-}\mathbf{Vect}$: partially defined functions. -/
@[ext]
structure Hom (V W : VectF1.{u}) : Type u where
  /-- The underlying partially defined function (`PFun`). -/
  toFun : V.carrier →. W.carrier

/-- Identity morphism in `VectF1`. -/
@[expose]
def Hom.id (V : VectF1.{u}) : Hom V V := ⟨PFun.id V.carrier⟩

/-- Composition of morphisms in `VectF1` (in categorical order `f ≫ g`). -/
@[expose]
def Hom.comp {U V W : VectF1.{u}} (f : Hom U V) (g : Hom V W) : Hom U W :=
  ⟨g.toFun.comp f.toFun⟩

instance instLargeCategory : LargeCategory VectF1.{u} where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp f := Hom.ext (PFun.comp_id f.toFun)
  comp_id f := Hom.ext (PFun.id_comp f.toFun)
  assoc f g h := Hom.ext (PFun.comp_assoc h.toFun g.toFun f.toFun).symm

/-- Extensionality for categorical morphisms in `VectF1`. -/
@[ext]
theorem hom_ext {V W : VectF1.{u}} {f g : V ⟶ W} (h : f.toFun = g.toFun) : f = g :=
  Hom.ext h

@[simp]
theorem id_toFun (V : VectF1.{u}) : (𝟙 V : V ⟶ V).toFun = PFun.id V.carrier := rfl

@[simp]
theorem comp_toFun {U V W : VectF1.{u}} (f : U ⟶ V) (g : V ⟶ W) :
    (f ≫ g).toFun = g.toFun.comp f.toFun := rfl

/-- The standard $d$-dimensional $\mathbb{F}_1$-vector space $\mathbb{F}_1^d = \{1, \dots, d\}$. -/
abbrev stdSpace (d : ℕ) : VectF1.{0} := of (Fin d)

/-- Direct sum (disjoint union) in $\mathbb{F}_1\text{-}\mathbf{Vect}$. -/
abbrev oplus (V W : VectF1.{u}) : VectF1.{u} := of (V.carrier ⊕ W.carrier)

/-- Tensor product (Cartesian product) in $\mathbb{F}_1\text{-}\mathbf{Vect}$. -/
abbrev otimes (V W : VectF1.{u}) : VectF1.{u} := of (V.carrier × W.carrier)

/-- Lift a total function to a morphism in `VectF1`. -/
def ofFun {V W : VectF1.{u}} (f : V.carrier → W.carrier) : V ⟶ W :=
  ⟨PFun.lift f⟩

@[simp]
theorem ofFun_toFun {V W : VectF1.{u}} (f : V.carrier → W.carrier) :
    (ofFun f).toFun = PFun.lift f := by
  rfl

end VectF1

private theorem pfun_comp_lift {α β γ : Type*} (f : β → γ) (g : α → β) :
    (PFun.lift f).comp (PFun.lift g) = PFun.lift (f ∘ g) := by
  funext x
  exact Part.bind_some (g x) (fun y ↦ Part.some (f y))

private theorem vectF1_iso_bind {V W : VectF1.{u}} (e : V ≅ W) (x : V.carrier) :
    (e.hom.toFun x).bind (fun y ↦ e.inv.toFun y) = Part.some x := by
  have hcomp := congrFun (congrArg VectF1.Hom.toFun e.hom_inv_id) x
  simp only [VectF1.comp_toFun, VectF1.id_toFun] at hcomp
  exact hcomp

private theorem vectF1_iso_hom_dom {V W : VectF1.{u}} (e : V ≅ W) (x : V.carrier) :
    (e.hom.toFun x).Dom := by
  have hx : x ∈ (e.hom.toFun x).bind (fun y ↦ e.inv.toFun y) :=
    vectF1_iso_bind e x ▸ Part.mem_some x
  rcases Part.mem_bind_iff.mp hx with ⟨y, hy, _⟩
  exact Part.dom_iff_mem.mpr ⟨y, hy⟩

private theorem vectF1_iso_left_inv {V W : VectF1.{u}} (e : V ≅ W) (x : V.carrier) :
    (e.inv.toFun ((e.hom.toFun x).get (vectF1_iso_hom_dom e x))).get
      (vectF1_iso_hom_dom e.symm _) = x := by
  have h1 := vectF1_iso_bind e x
  have heq1 : e.hom.toFun x = Part.some ((e.hom.toFun x).get (vectF1_iso_hom_dom e x)) :=
    Part.eq_some_iff.mpr (Part.get_mem _)
  have heq2 : e.inv.toFun ((e.hom.toFun x).get (vectF1_iso_hom_dom e x)) =
      Part.some ((e.inv.toFun ((e.hom.toFun x).get (vectF1_iso_hom_dom e x))).get
        (vectF1_iso_hom_dom e.symm _)) :=
    Part.eq_some_iff.mpr (Part.get_mem _)
  rw [heq1, Part.bind_some, heq2] at h1
  exact Part.some_inj.mp h1

/-- Isomorphisms in $\mathbb{F}_1\text{-}\mathbf{Vect}$ correspond bijectively to total
bijections between the underlying sets. -/
def vectF1_isoEquiv (V W : VectF1.{u}) : (V ≅ W) ≃ (V.carrier ≃ W.carrier) where
  toFun e :=
    { toFun := fun x ↦ (e.hom.toFun x).get (vectF1_iso_hom_dom e x)
      invFun := fun y ↦ (e.inv.toFun y).get (vectF1_iso_hom_dom e.symm y)
      left_inv := vectF1_iso_left_inv e
      right_inv := vectF1_iso_left_inv e.symm }
  invFun σ :=
    { hom := VectF1.ofFun σ
      inv := VectF1.ofFun σ.symm
      hom_inv_id := VectF1.hom_ext <| by
        rw [VectF1.comp_toFun, VectF1.ofFun_toFun, VectF1.ofFun_toFun, pfun_comp_lift,
          VectF1.id_toFun]
        exact congrArg PFun.lift (funext σ.symm_apply_apply)
      inv_hom_id := VectF1.hom_ext <| by
        rw [VectF1.comp_toFun, VectF1.ofFun_toFun, VectF1.ofFun_toFun, pfun_comp_lift,
          VectF1.id_toFun]
        exact congrArg PFun.lift (funext σ.apply_symm_apply) }
  left_inv e := Iso.ext <| VectF1.hom_ext <| funext fun x ↦ by
    dsimp only
    rw [VectF1.ofFun_toFun]
    exact (Part.eq_some_iff.mpr (Part.get_mem (vectF1_iso_hom_dom e x))).symm
  right_inv σ := Equiv.ext fun x ↦ by
    simp only [Equiv.coe_fn_mk]
    exact Part.get_eq_of_mem (by rw [VectF1.ofFun_toFun]; exact Part.mem_some (σ x)) _

/-- The forward morphism of the isomorphism induced by a bijection in `VectF1`. -/
@[simp]
theorem vectF1_isoEquiv_symm_hom {V W : VectF1.{u}} (σ : V.carrier ≃ W.carrier) :
    ((vectF1_isoEquiv V W).symm σ).hom = VectF1.ofFun σ := by
  rfl

/-- The inverse morphism of the isomorphism induced by a bijection in `VectF1`. -/
@[simp]
theorem vectF1_isoEquiv_symm_inv {V W : VectF1.{u}} (σ : V.carrier ≃ W.carrier) :
    ((vectF1_isoEquiv V W).symm σ).inv = VectF1.ofFun σ.symm := by
  rfl

/-- Forward morphism evaluation of an isomorphism in `VectF1` via `vectF1_isoEquiv`. -/
theorem vectF1_isoEquiv_hom_toFun {V W : VectF1.{u}} (e : V ≅ W) (x : V.carrier) :
    e.hom.toFun x = Part.some (vectF1_isoEquiv V W e x) :=
  Part.eq_some_iff.mpr (Part.get_mem (vectF1_iso_hom_dom e x))

/-- The automorphism group of an object $V$ in $\mathbb{F}_1\text{-}\mathbf{Vect}$ is
isomorphic to the permutation group of its underlying set. -/
def vectF1_autMulEquiv (V : VectF1.{u}) : CategoryTheory.Aut V ≃* Equiv.Perm V.carrier :=
  ({ toEquiv := (Aut.isoEquiv.trans (vectF1_isoEquiv V V)).symm
     map_mul' := fun σ τ ↦ Aut.ext <| Iso.ext <| VectF1.hom_ext <| by
       simp only [Equiv.toFun_as_coe, Equiv.symm_trans_apply, Aut.mul_asIso, Iso.trans_hom,
         VectF1.comp_toFun]
       change ((vectF1_isoEquiv V V).symm (σ * τ)).hom.toFun =
         (((vectF1_isoEquiv V V).symm σ).hom.toFun).comp (((vectF1_isoEquiv V V).symm τ).hom.toFun)
       simp only [vectF1_isoEquiv_symm_hom, VectF1.ofFun_toFun, pfun_comp_lift]
       rfl } :
      Equiv.Perm V.carrier ≃* CategoryTheory.Aut V).symm

/-- The forward morphism of the automorphism induced by a permutation in `VectF1`. -/
@[simp]
theorem vectF1_autMulEquiv_symm_hom {V : VectF1.{u}} (σ : Equiv.Perm V.carrier) :
    ((vectF1_autMulEquiv V).symm σ).asIso.hom = VectF1.ofFun σ := by
  rfl

/-- The inverse morphism of the automorphism induced by a permutation in `VectF1`. -/
@[simp]
theorem vectF1_autMulEquiv_symm_inv {V : VectF1.{u}} (σ : Equiv.Perm V.carrier) :
    ((vectF1_autMulEquiv V).symm σ).asIso.inv = VectF1.ofFun σ.symm := by
  rfl

/-- Forward morphism evaluation of a categorical automorphism in `VectF1`. -/
theorem vectF1_autMulEquiv_hom_toFun {V : VectF1.{u}} (e : CategoryTheory.Aut V) (x : V.carrier) :
    e.asIso.hom.toFun x = Part.some (vectF1_autMulEquiv V e x) :=
  vectF1_isoEquiv_hom_toFun e.asIso x

/-- Inverse morphism evaluation of a categorical automorphism in `VectF1`. -/
theorem vectF1_autMulEquiv_inv_toFun {V : VectF1.{u}} (e : CategoryTheory.Aut V) (x : V.carrier) :
    e.asIso.inv.toFun x = Part.some ((vectF1_autMulEquiv V e).symm x) :=
  vectF1_isoEquiv_hom_toFun e.asIso.symm x

/-! ### The category $\mathbb{F}_{1^n}\text{-}\mathbf{Vect}$ (Definition A.1) -/

/-- Objects of the category $\mathbb{F}_{1^n}\text{-}\mathbf{Vect}$: sets (types in universe `u`),
for a positive integer $n$. -/
@[ext]
structure VectF1Pow (n : ℕ) [NeZero n] : Type (u + 1) where
  /-- The underlying set of an $\mathbb{F}_{1^n}$-vector space. -/
  carrier : Type u

namespace VectF1Pow

/-- Wrap a type as an object of `VectF1Pow n`. -/
abbrev of (n : ℕ) [NeZero n] (X : Type u) : VectF1Pow.{u} n := ⟨X⟩

/-- Morphisms in $\mathbb{F}_{1^n}\text{-}\mathbf{Vect}$: $n$-tuples of partially defined
functions, indexed by $\mathbb{Z}/n\mathbb{Z}$. -/
@[ext]
structure Hom {n : ℕ} [NeZero n] (V W : VectF1Pow.{u} n) : Type u where
  /-- The $i$-th component partial function for $i \in \mathbb{Z}/n\mathbb{Z}$. -/
  component : ZMod n → (V.carrier →. W.carrier)

/-- Identity morphism in `VectF1Pow n`. -/
@[expose]
def Hom.id {n : ℕ} [NeZero n] (V : VectF1Pow.{u} n) : Hom V V :=
  ⟨fun _ ↦ PFun.id V.carrier⟩

/-- Componentwise composition of morphisms in `VectF1Pow n`. -/
@[expose]
def Hom.comp {n : ℕ} [NeZero n] {U V W : VectF1Pow.{u} n}
    (f : Hom U V) (g : Hom V W) : Hom U W :=
  ⟨fun i ↦ (g.component i).comp (f.component i)⟩

instance instLargeCategory (n : ℕ) [NeZero n] : LargeCategory (VectF1Pow.{u} n) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp f := Hom.ext (funext fun i ↦ PFun.comp_id (f.component i))
  comp_id f := Hom.ext (funext fun i ↦ PFun.id_comp (f.component i))
  assoc f g h := Hom.ext (funext fun i ↦ (PFun.comp_assoc (h.component i) (g.component i)
    (f.component i)).symm)

/-- Extensionality for categorical morphisms in `VectF1Pow n`. -/
@[ext]
theorem hom_ext {n : ℕ} [NeZero n] {V W : VectF1Pow.{u} n} {f g : V ⟶ W}
    (h : f.component = g.component) : f = g :=
  Hom.ext h

@[simp]
theorem id_component {n : ℕ} [NeZero n] (V : VectF1Pow.{u} n) (i : ZMod n) :
    (𝟙 V : V ⟶ V).component i = PFun.id V.carrier := rfl

@[simp]
theorem comp_component {n : ℕ} [NeZero n] {U V W : VectF1Pow.{u} n}
    (f : U ⟶ V) (g : V ⟶ W) (i : ZMod n) :
    (f ≫ g).component i = (g.component i).comp (f.component i) := rfl

/-- The standard $d$-dimensional $\mathbb{F}_{1^n}$-vector space $(\mathbb{F}_{1^n})^d$. -/
abbrev stdSpace (n d : ℕ) [NeZero n] : VectF1Pow.{0} n := of n (Fin d)

end VectF1Pow

/-! ### Scalar extension and restrictions between $\mathbb{F}_1$ and $\mathbb{F}_{1^n}$ -/

/-- Scalar extension functor $\mathbb{F}_{1^n} \otimes_{\mathbb{F}_1} - :
\mathbb{F}_1\text{-}\mathbf{Vect} \to \mathbb{F}_{1^n}\text{-}\mathbf{Vect}$, sending $V \mapsto V$
and $f \mapsto (f, \dots, f)$. -/
@[expose]
def scalarExt (n : ℕ) [NeZero n] : VectF1.{u} ⥤ VectF1Pow.{u} n where
  obj V := VectF1Pow.of n V.carrier
  map f := ⟨fun _ ↦ f.toFun⟩
  map_id _ := VectF1Pow.hom_ext rfl
  map_comp _ _ := VectF1Pow.hom_ext rfl

@[simp]
theorem scalarExt_obj_carrier (n : ℕ) [NeZero n] (V : VectF1.{u}) :
    ((scalarExt n).obj V).carrier = V.carrier := rfl

@[simp]
theorem scalarExt_map_component (n : ℕ) [NeZero n] {V W : VectF1.{u}} (f : V ⟶ W) (i : ZMod n) :
    ((scalarExt n).map f).component i = f.toFun := rfl

/-- Additive scalar restriction functor $\mathrm{aRes}_{\mathbb{F}_{1^n}/\mathbb{F}_1} :
\mathbb{F}_{1^n}\text{-}\mathbf{Vect} \to \mathbb{F}_1\text{-}\mathbf{Vect}$, sending
$V \mapsto \mathbb{Z}/n\mathbb{Z} \times V$. -/
@[expose]
def aRes (n : ℕ) [NeZero n] : VectF1Pow.{u} n ⥤ VectF1.{u} where
  obj V := VectF1.of (ZMod n × V.carrier)
  map f := ⟨fun p ↦ (f.component p.1 p.2).map (fun y ↦ (p.1, y))⟩
  map_id V := VectF1.hom_ext <| PFun.ext fun ⟨i, x⟩ ⟨j, y⟩ ↦ by
    simp
  map_comp f g := VectF1.hom_ext <| PFun.ext fun ⟨i, x⟩ ⟨j, y⟩ ↦ by
    have hL : (j, y) ∈ ((g.component i).comp (f.component i) x).map (fun w ↦ (i, w)) ↔
        ∃ w, (∃ z ∈ f.component i x, w ∈ g.component i z) ∧ (i, w) = (j, y) := by
      simp only [Part.mem_map_iff]
      exact ⟨fun ⟨w, hw, heq⟩ ↦ ⟨w, Part.mem_bind_iff.mp hw, heq⟩,
        fun ⟨w, hw, heq⟩ ↦ ⟨w, Part.mem_bind_iff.mpr hw, heq⟩⟩
    have hR : (j, y) ∈ PFun.comp
          (fun p : ZMod n × _ ↦ (g.component p.1 p.2).map (fun w ↦ (p.1, w)))
          (fun p : ZMod n × _ ↦ (f.component p.1 p.2).map (fun z ↦ (p.1, z))) (i, x) ↔
        ∃ p : ZMod n × _, (∃ z ∈ f.component i x, (i, z) = p) ∧
          (∃ w ∈ g.component p.1 p.2, (p.1, w) = (j, y)) := by
      refine (Part.mem_bind_iff (f := (f.component i x).map (fun z ↦ (i, z)))
        (g := fun p : ZMod n × _ ↦ (g.component p.1 p.2).map (fun w ↦ (p.1, w)))).trans ?_
      simp only [Part.mem_map_iff]
    refine hL.trans (Iff.trans ?_ hR.symm)
    constructor
    · rintro ⟨w, ⟨z, hxz, hzw⟩, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨(i, z), ⟨z, hxz, rfl⟩, w, hzw, rfl⟩
    · rintro ⟨⟨k, z⟩, ⟨z', hxz', hk⟩, w, hzw, hkw⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkw
      exact ⟨w, ⟨z', hxz', hzw⟩, rfl⟩

@[simp]
theorem aRes_obj_carrier (n : ℕ) [NeZero n] (V : VectF1Pow.{u} n) :
    ((aRes n).obj V).carrier = (ZMod n × V.carrier) := rfl

@[simp]
theorem aRes_map_toFun (n : ℕ) [NeZero n] {V W : VectF1Pow.{u} n}
    (f : V ⟶ W) (p : ZMod n × V.carrier) :
    ((aRes n).map f).toFun p = (f.component p.1 p.2).map (fun y ↦ (p.1, y)) := rfl

/-- Frobenius permutation on $\mathrm{aRes}_{\mathbb{F}_{1^n}/\mathbb{F}_1}(V) =
\mathbb{Z}/n\mathbb{Z} \times V$, acting by $(i, x) \mapsto (i + 1, x)$. -/
def aResFrob (n : ℕ) [NeZero n] (V : VectF1Pow.{u} n) :
    Equiv.Perm (ZMod n × V.carrier) where
  toFun p := (p.1 + 1, p.2)
  invFun p := (p.1 - 1, p.2)
  left_inv := fun ⟨i, x⟩ ↦ by simp
  right_inv := fun ⟨i, x⟩ ↦ by simp

@[simp]
theorem aResFrob_apply (n : ℕ) [NeZero n] (V : VectF1Pow.{u} n) (p : ZMod n × V.carrier) :
    aResFrob n V p = (p.1 + 1, p.2) := by
  rfl

@[simp]
theorem aResFrob_symm_apply (n : ℕ) [NeZero n] (V : VectF1Pow.{u} n) (p : ZMod n × V.carrier) :
    (aResFrob n V).symm p = (p.1 - 1, p.2) := by
  rfl

/-- Multiplicative scalar restriction functor $\mathrm{mRes}_{\mathbb{F}_{1^n}/\mathbb{F}_1} :
\mathbb{F}_{1^n}\text{-}\mathbf{Vect} \to \mathbb{F}_1\text{-}\mathbf{Vect}$, sending
$V \mapsto V^{\otimes n} \simeq (\mathbb{Z}/n\mathbb{Z} \to V)$. -/
@[expose]
def mRes (n : ℕ) [NeZero n] : VectF1Pow.{u} n ⥤ VectF1.{u} where
  obj V := VectF1.of (ZMod n → V.carrier)
  map f := ⟨fun x ↦
    ⟨∀ i : ZMod n, (f.component i (x i)).Dom,
      fun h i ↦ (f.component i (x i)).get (h i)⟩⟩
  map_id V := VectF1.hom_ext <| PFun.ext fun x y ↦ by
    simp only [VectF1Pow.id_component, PFun.id_apply, VectF1.id_toFun, Part.mem_mk_iff,
      Part.mem_some_iff]
    constructor
    · rintro ⟨_, rfl⟩
      rfl
    · rintro rfl
      exact ⟨fun _ ↦ trivial, rfl⟩
  map_comp f g := VectF1.hom_ext <| PFun.ext fun x z ↦ by
    have hR : z ∈ PFun.comp
        (fun y : ZMod n → _ ↦ (⟨∀ i, (g.component i (y i)).Dom,
          fun h i ↦ (g.component i (y i)).get (h i)⟩ : Part _))
        (fun x : ZMod n → _ ↦ (⟨∀ i, (f.component i (x i)).Dom,
          fun h i ↦ (f.component i (x i)).get (h i)⟩ : Part _)) x ↔
        ∃ y : ZMod n → _, (∃ hy : ∀ i, (f.component i (x i)).Dom,
          (fun i ↦ (f.component i (x i)).get (hy i)) = y) ∧
        (∃ hz : ∀ i, (g.component i (y i)).Dom,
          (fun i ↦ (g.component i (y i)).get (hz i)) = z) :=
      Part.mem_bind_iff
    refine Iff.trans Part.mem_mk_iff (Iff.trans ?_ hR.symm)
    constructor
    · rintro ⟨h, rfl⟩
      have h1 : ∀ i, (f.component i (x i)).Dom := fun i ↦ (h i).1
      have h2 : ∀ i, (g.component i ((f.component i (x i)).get (h1 i))).Dom := fun i ↦ (h i).2
      refine ⟨fun i ↦ (f.component i (x i)).get (h1 i), ⟨h1, rfl⟩, ⟨h2, rfl⟩⟩
    · rintro ⟨y, ⟨hy1, rfl⟩, ⟨hz1, rfl⟩⟩
      exact ⟨fun i ↦ ⟨hy1 i, hz1 i⟩, rfl⟩

@[simp]
theorem mRes_obj_carrier (n : ℕ) [NeZero n] (V : VectF1Pow.{u} n) :
    ((mRes n).obj V).carrier = (ZMod n → V.carrier) := rfl

@[simp]
theorem mem_mRes_map_toFun (n : ℕ) [NeZero n] {V W : VectF1Pow.{u} n}
    (f : V ⟶ W) (x : ZMod n → V.carrier) (y : ZMod n → W.carrier) :
    y ∈ ((mRes n).map f).toFun x ↔ ∀ i : ZMod n, y i ∈ f.component i (x i) := by
  change (∃ h : ∀ i, (f.component i (x i)).Dom,
    (fun i ↦ (f.component i (x i)).get (h i)) = y) ↔ ∀ i, y i ∈ f.component i (x i)
  constructor
  · rintro ⟨h, rfl⟩ i
    exact Part.get_mem (h i)
  · intro h
    refine ⟨fun i ↦ Part.dom_iff_mem.mpr ⟨y i, h i⟩, ?_⟩
    funext i
    exact Part.get_eq_of_mem (h i) _

/-- Frobenius permutation on $\mathrm{mRes}_{\mathbb{F}_{1^n}/\mathbb{F}_1}(V) =
(\mathbb{Z}/n\mathbb{Z} \to V)$, acting by $(x_i)_{i} \mapsto (x_{i+1})_{i}$. -/
def mResFrob (n : ℕ) [NeZero n] (V : VectF1Pow.{u} n) :
    Equiv.Perm (ZMod n → V.carrier) where
  toFun x i := x (i + 1)
  invFun x i := x (i - 1)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

@[simp]
theorem mResFrob_apply (n : ℕ) [NeZero n] (V : VectF1Pow.{u} n)
    (x : ZMod n → V.carrier) (i : ZMod n) :
    mResFrob n V x i = x (i + 1) := by
  rfl

@[simp]
theorem mResFrob_symm_apply (n : ℕ) [NeZero n] (V : VectF1Pow.{u} n)
    (x : ZMod n → V.carrier) (i : ZMod n) :
    (mResFrob n V).symm x i = x (i - 1) := by
  rfl

/-- The categorical product restriction functor $\mathrm{prodRes}_{\mathbb{F}_{1^n}/\mathbb{F}_1} :
\mathbb{F}_{1^n}\text{-}\mathbf{Vect} \to \mathbb{F}_1\text{-}\mathbf{Vect}$, sending $V$ to
non-everywhere-undefined tuples $t : \mathbb{Z}/n\mathbb{Z} \to \mathrm{Part}\, V$. This is the
genuine right adjoint to `scalarExt n` in $\mathbb{F}_1\text{-}\mathbf{Vect}$. -/
@[expose]
def prodRes (n : ℕ) [NeZero n] : VectF1Pow.{u} n ⥤ VectF1.{u} where
  obj V := VectF1.of { t : ZMod n → Part V.carrier // ∃ i : ZMod n, (t i).Dom }
  map f := ⟨fun t ↦
    ⟨∃ i : ZMod n, ((t.1 i).bind (f.component i)).Dom,
      fun h ↦ ⟨fun i ↦ (t.1 i).bind (f.component i), h⟩⟩⟩
  map_id V := VectF1.hom_ext <| PFun.ext fun t s ↦ by
    have hbind : ∀ i, (t.1 i).bind (PFun.id V.carrier) = t.1 i := fun i ↦
      Part.ext_iff.mpr fun a ↦ by simp [PFun.id]
    simp only [VectF1Pow.id_component, VectF1.id_toFun, PFun.id_apply, hbind,
      Part.mem_mk_iff, Part.mem_some_iff]
    constructor
    · rintro ⟨_, rfl⟩; rfl
    · rintro rfl; exact ⟨s.2, rfl⟩
  map_comp f g := VectF1.hom_ext <| PFun.ext fun t s ↦ by
    have hR : s ∈ PFun.comp
        (fun u : { u : ZMod n → Part _ // ∃ i, (u i).Dom } ↦
          (⟨∃ i, ((u.1 i).bind (g.component i)).Dom,
            fun h ↦ ⟨fun i ↦ (u.1 i).bind (g.component i), h⟩⟩ : Part _))
        (fun t : { t : ZMod n → Part _ // ∃ i, (t i).Dom } ↦
          (⟨∃ i, ((t.1 i).bind (f.component i)).Dom,
            fun h ↦ ⟨fun i ↦ (t.1 i).bind (f.component i), h⟩⟩ : Part _)) t ↔
        ∃ u : { u : ZMod n → Part _ // ∃ i, (u i).Dom },
          (∃ hu : ∃ i, ((t.1 i).bind (f.component i)).Dom,
            (⟨fun i ↦ (t.1 i).bind (f.component i), hu⟩ :
              { u : ZMod n → Part _ // ∃ i, (u i).Dom }) = u) ∧
          (∃ hs : ∃ i, ((u.1 i).bind (g.component i)).Dom,
            (⟨fun i ↦ (u.1 i).bind (g.component i), hs⟩ :
              { u : ZMod n → Part _ // ∃ i, (u i).Dom }) = s) :=
      Part.mem_bind_iff
    refine Iff.trans Part.mem_mk_iff (Iff.trans ?_ hR.symm)
    constructor
    · rintro ⟨h, rfl⟩
      have h' : ∃ i, ((t.1 i).bind (f.component i)).Dom := by
        rcases h with ⟨i, hi⟩
        have hi' : (((t.1 i).bind (f.component i)).bind (g.component i)).Dom := by
          simpa [PFun.Part.bind_comp] using hi
        exact ⟨i, hi'.1⟩
      refine ⟨⟨fun i ↦ (t.1 i).bind (f.component i), h'⟩, ⟨h', rfl⟩, ?_, ?_⟩
      · rcases h with ⟨i, hi⟩
        exact ⟨i, by simpa [PFun.Part.bind_comp] using hi⟩
      · apply Subtype.ext
        funext i
        exact (PFun.Part.bind_comp (g.component i) (f.component i) (t.1 i)).symm
    · rintro ⟨u, ⟨hu, rfl⟩, ⟨hs, rfl⟩⟩
      refine ⟨?_, ?_⟩
      · rcases hs with ⟨i, hi⟩
        exact ⟨i, by simpa [PFun.Part.bind_comp] using hi⟩
      · apply Subtype.ext
        funext i
        exact PFun.Part.bind_comp (g.component i) (f.component i) (t.1 i)

@[simp]
theorem prodRes_obj_carrier (n : ℕ) [NeZero n] (V : VectF1Pow.{u} n) :
    ((prodRes n).obj V).carrier = { t : ZMod n → Part V.carrier // ∃ i : ZMod n, (t i).Dom } :=
  rfl

@[simp]
theorem mem_prodRes_map_toFun (n : ℕ) [NeZero n] {V W : VectF1Pow.{u} n}
    (f : V ⟶ W) (t : ((prodRes n).obj V).carrier) (s : ((prodRes n).obj W).carrier) :
    s ∈ ((prodRes n).map f).toFun t ↔
      ∀ i : ZMod n, (t.1 i).bind (f.component i) = s.1 i := by
  change (∃ h : ∃ i, ((t.1 i).bind (f.component i)).Dom,
      (⟨fun i ↦ (t.1 i).bind (f.component i), h⟩ : ((prodRes n).obj W).carrier) = s) ↔
    ∀ i, (t.1 i).bind (f.component i) = s.1 i
  constructor
  · rintro ⟨_, rfl⟩ _
    rfl
  · intro h
    have hdom : ∃ i, ((t.1 i).bind (f.component i)).Dom := by
      rcases s.2 with ⟨i, hi⟩
      exact ⟨i, by simpa [h i] using hi⟩
    refine ⟨hdom, Subtype.ext (funext h)⟩

/-- Unconditional non-degenerate witness for `SymF1Two 2`: three pairwise distinct monomials
$X^2$, $XY$, and $Y^2$ (proving non-degeneracy and cardinality $\ge 3$). -/
theorem symF1Two_nonvacuity :
    ∃ a b c : SymF1Two 2,
      a = SymF1Two.mkPair 2 0 rfl ∧
      b = SymF1Two.mkPair 1 1 rfl ∧
      c = SymF1Two.mkPair 0 2 rfl ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨SymF1Two.mkPair 2 0 rfl, SymF1Two.mkPair 1 1 rfl, SymF1Two.mkPair 0 2 rfl,
    rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun m : SymF1Two 2 ↦ m.exp 0) h
    simp at h0
  · intro h
    have h0 := congrArg (fun m : SymF1Two 2 ↦ m.exp 0) h
    simp at h0
  · intro h
    have h0 := congrArg (fun m : SymF1Two 2 ↦ m.exp 0) h
    simp at h0

/-- Unconditional non-degenerate witness for `VectF1` and `vectF1_autMulEquiv`:
`VectF1.stdSpace 3` has automorphism group of cardinality $6$ with non-commuting
automorphisms. -/
theorem vectF1_nonvacuity :
    ∃ V : VectF1.{0},
      V = VectF1.stdSpace 3 ∧
      Nat.card (CategoryTheory.Aut V) = 6 ∧
      ∃ f g : CategoryTheory.Aut V, f * g ≠ g * f := by
  refine ⟨VectF1.stdSpace 3, rfl, ?_, ?_⟩
  · rw [Nat.card_congr (vectF1_autMulEquiv (VectF1.stdSpace 3)).toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rfl
  · let e := vectF1_autMulEquiv (VectF1.stdSpace 3)
    refine ⟨e.symm (Equiv.swap 0 1), e.symm (Equiv.swap 1 2), fun h ↦ ?_⟩
    have hperm := congrArg e h
    simp only [map_mul, MulEquiv.apply_symm_apply] at hperm
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) hperm
    revert h0
    decide

end Papers.arxiv_2204_00658
