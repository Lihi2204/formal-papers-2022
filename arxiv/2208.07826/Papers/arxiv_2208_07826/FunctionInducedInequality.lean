module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, "Sets completely separated
   by functions in Bishop Set Theory", arXiv:2208.07826, https://arxiv.org/abs/2208.07826.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07826.SetsWithInequality

/-!
# Equalities and Inequalities Induced by Functions

This module formalizes Section 3 of Iosif Petrakis, *Sets completely
separated by functions in Bishop Set Theory* (`arXiv:2208.07826`): extensional subsets of
real-valued (and `Y`-valued) functions, the induced canonical equality `=_{(X, F)}` and
inequality `\neq_{(X, F)}`, properties of function-induced
inequalities, monotonicity under subset inclusion, the
extensional empty subset `\emptyset_{(X, F)}`, and canonical examples (`\{\mathrm{id}_\mathbb{R}\}`,
metric distance functions `U_0(Z)`, and non-separating constant functions `\mathrm{Const}(X)`).

## Main declarations

- `ExtFunSet`, `RealFunSet`, `ExtFunSet.closure`, `ExtFunSet.singleton`, `RealFunSet.ofSet`:
  extensional subsets of `\mathbb{F}(X, Y)` and `\mathbb{F}(X)`.
- `inducedEq`, `inducedSetoid`, `bishopSetInducedBy`, `inducedNe`, `IneqSet.inducedBy`,
  `IneqSet.inducedByInduced`, `ExtFunSet.IsSeparating`, `IneqSet.HasInducedIneq`:
  function-induced equality, inequality, tightness / point separation, and equivalence.
- `inducedEq_of_rel`, `rel_iff_inducedEq_of_isSeparating`, `inducedByInduced_isTight`,
  `inducedBy_isApartness`, `isApartness_of_hasInducedIneq`,
  `isTight_inducedBy_iff_isSeparating`, `inducedNe_imp_ne_of_stronglyExtensional`: all seven
  parts of .
- `inducedEq_anti`, `inducedNe_mono`, `ExtFunSet.IsSeparating.mono`, `extEmptySubset_mono`:
  monotonicity laws of .
- `RealFunSet.idSingleton_isSeparating`, `RealFunSet.distSet_hasInducedIneq`,
  `RealFunSet.distSet_isSeparating`, `RealFunSet.not_constSet_isSeparating_of_exists`:
  canonical separating and non-separating examples (`main.tex:1709-1720`).

## Source correspondence

-  (`main.tex:1606-1641`): `inducedEq`, `inducedNe`, `IneqSet.inducedBy`,
  `ExtFunSet.IsSeparating`, `IneqSet.HasInducedIneq`.
-  (`main.tex:1653-1686`): `inducedEq_of_rel` (`(i)`),
  `rel_iff_inducedEq_of_isSeparating` (`(ii)`), `inducedByInduced_isTight` (`(iii)`),
  `inducedBy_isApartness` (`(iv)`), `isApartness_of_hasInducedIneq` (`(v)`),
  `isTight_inducedBy_iff_isSeparating` (`(vi)`),
  `inducedNe_imp_ne_of_stronglyExtensional` (`(vii)`).
- `main.tex:1699-1720`: `extEmptySubset`, `RealFunSet.idSingleton_isSeparating`,
  `RealFunSet.distSet`, `RealFunSet.distSet_hasInducedIneq`, `RealFunSet.constSet`,
  `RealFunSet.not_constSet_isSeparating_of_exists`.
-  (`main.tex:1725-1735`): `inducedEq_anti` (`(i)`), `inducedNe_mono` (`(ii)`),
  `ExtFunSet.IsSeparating.mono` (`(iii)`), `extEmptySubset_mono` (`(iv)`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_07826

open PaperLib.Topology

universe u v w

/-! ### 1. Extensional subsets of function spaces (`main.tex:1594-1602`) -/

/-- An extensional subset `F ⊆ \mathbb{F}(X, Y)`: a subset closed under pointwise equivalence
`f ≈ g` (`main.tex:1595-1602`). -/
@[ext]
structure ExtFunSet (X : BishopSet.{u}) (Y : BishopSet.{v}) : Type (max u v) where
  /-- The underlying set of functions `BishopFun X Y`. -/
  carrier : Set (BishopFun X Y)
  /-- Extensionality: `f ∈ carrier → f ≈ g → g ∈ carrier`. -/
  ext' : ∀ ⦃f g : BishopFun X Y⦄, f ∈ carrier → f ≈ g → g ∈ carrier

/-- Coercion and extensionality of `ExtFunSet` as a `SetLike` subset of `BishopFun X Y`. -/
instance {X : BishopSet.{u}} {Y : BishopSet.{v}} :
    SetLike (ExtFunSet X Y) (BishopFun X Y) where
  coe := ExtFunSet.carrier
  coe_injective f g h := by cases f; cases g; congr

/-- An extensional subset of real-valued functions `\mathbb{F}(X)`. -/
abbrev RealFunSet (X : BishopSet.{u}) : Type u := ExtFunSet X BishopSet.real

namespace ExtFunSet

section Basic

variable {X : BishopSet.{u}} {Y : BishopSet.{v}}

@[simp]
lemma mem_coe {F : ExtFunSet X Y} {f : BishopFun X Y} : f ∈ F.carrier ↔ f ∈ F := Iff.rfl

lemma mem_of_rel {F : ExtFunSet X Y} {f g : BishopFun X Y} (hf : f ∈ F) (hfg : f ≈ g) :
    g ∈ F :=
  F.ext' hf hfg

/-- Pointwise closure of an arbitrary set `S ⊆ \mathbb{F}(X, Y)` into an `ExtFunSet`. -/
def closure (S : Set (BishopFun X Y)) : ExtFunSet X Y where
  carrier := {g | ∃ f ∈ S, f ≈ g}
  ext' _ _ := fun ⟨f, hfS, hfg⟩ hgh ↦ ⟨f, hfS, Setoid.trans hfg hgh⟩

@[simp]
lemma mem_closure {S : Set (BishopFun X Y)} {g : BishopFun X Y} :
    g ∈ closure S ↔ ∃ f ∈ S, f ≈ g := Iff.rfl

lemma subset_closure (S : Set (BishopFun X Y)) : S ⊆ (closure S).carrier :=
  fun f hf ↦ ⟨f, hf, Setoid.refl f⟩

/-- Singleton extensional subset `{f} := {g ∈ \mathbb{F}(X, Y) | g ≈ f}`. -/
def singleton (f : BishopFun X Y) : ExtFunSet X Y := closure {f}

@[simp]
lemma mem_singleton {f g : BishopFun X Y} : g ∈ singleton f ↔ f ≈ g := by
  simp [singleton]

/-- The full extensional set `\mathbb{F}(X, Y)`. -/
def univ (X : BishopSet.{u}) (Y : BishopSet.{v}) : ExtFunSet X Y where
  carrier := Set.univ
  ext' _ _ _ _ := Set.mem_univ _

@[simp]
lemma mem_univ (f : BishopFun X Y) : f ∈ univ X Y := Set.mem_univ f

/-- Union of two extensional subsets `F ∪ G`. -/
def union (F G : ExtFunSet X Y) : ExtFunSet X Y where
  carrier := F.carrier ∪ G.carrier
  ext' _ _ h hfg := h.elim (fun hf ↦ Or.inl (F.mem_of_rel hf hfg))
    (fun hg ↦ Or.inr (G.mem_of_rel hg hfg))

@[simp]
lemma mem_union {F G : ExtFunSet X Y} {f : BishopFun X Y} :
    f ∈ union F G ↔ f ∈ F ∨ f ∈ G := Iff.rfl

/-- Canonical `IneqSet` structure on an extensional subset `F ⊆ \mathbb{F}(X, Y)` when
`Y` carries an inequality. -/
abbrev asIneqSet (X : BishopSet.{u}) (Y : IneqSet.{v})
    (F : ExtFunSet X Y.toBishopSet) : IneqSet.{max u v} :=
  IneqSet.sub (IneqSet.funSet X Y) (Subtype.val : F → BishopFun X Y.toBishopSet)

lemma asIneqSet_rel {X : BishopSet.{u}} {Y : IneqSet.{v}}
    {F : ExtFunSet X Y.toBishopSet} (f g : F) :
    (asIneqSet X Y F).toBishopSet.setoid.r f g ↔ ∀ x : X, f.1 x ≈ g.1 x := Iff.rfl

lemma asIneqSet_ne {X : BishopSet.{u}} {Y : IneqSet.{v}}
    {F : ExtFunSet X Y.toBishopSet} (f g : F) :
    (asIneqSet X Y F).ne f g ↔ ∃ x : X, Y.ne (f.1 x) (g.1 x) := Iff.rfl

end Basic

end ExtFunSet

namespace RealFunSet

/-- Any subset of `\mathbb{F}(X)` is automatically extensional since `=_{\mathbb{R}}` is `=`. -/
def ofSet {X : BishopSet.{u}} (S : Set (BishopFun X BishopSet.real)) : RealFunSet X where
  carrier := S
  ext' _ _ hf hfg := (BishopFun.real_equiv_iff_eq.mp hfg) ▸ hf

@[simp]
lemma mem_ofSet {X : BishopSet.{u}} {S : Set (BishopFun X BishopSet.real)}
    {f : BishopFun X BishopSet.real} : f ∈ ofSet S ↔ f ∈ S := Iff.rfl

end RealFunSet

/-! ### 2. Induced equality and inequality -/

section Induced

variable {X : BishopSet.{u}} {Y : BishopSet.{v}}

/-- The equality `x =_{(X, \Phi)} x'` on `X` induced by `\Phi ⊆ \mathbb{F}(X, Y)`. -/
def inducedEq (X : BishopSet.{u}) (Φ : ExtFunSet X Y) (x x' : X) : Prop :=
  ∀ φ ∈ Φ, φ x ≈ φ x'

lemma inducedEq_def (X : BishopSet.{u}) (Φ : ExtFunSet X Y) (x x' : X) :
    inducedEq X Φ x x' = ∀ φ ∈ Φ, φ x ≈ φ x' := rfl

@[simp]
lemma inducedEq_iff (X : BishopSet.{u}) (Φ : ExtFunSet X Y) (x x' : X) :
    inducedEq X Φ x x' ↔ ∀ φ ∈ Φ, φ x ≈ φ x' := Iff.rfl

/-- `inducedEq X Φ` is an equivalence relation (`Setoid`) on `X`. -/
def inducedSetoid (X : BishopSet.{u}) (Φ : ExtFunSet X Y) : Setoid X where
  r := inducedEq X Φ
  iseqv :=
    ⟨fun _x _ _ ↦ Setoid.refl _,
     fun h φ hφ ↦ Setoid.symm (h φ hφ),
     fun h₁ h₂ φ hφ ↦ Setoid.trans (h₁ φ hφ) (h₂ φ hφ)⟩

/-- The Bishop set `(X, =_{(X, \Phi)})`. -/
abbrev bishopSetInducedBy (X : BishopSet.{u}) (Φ : ExtFunSet X Y) : BishopSet.{u} :=
  BishopSet.mk X (inducedSetoid X Φ)

end Induced

section InducedIneq

/-- The inequality `x \neq_{(X, \Phi)} x'` on `X` induced by `\Phi ⊆ \mathbb{F}(X, Y)`. -/
def inducedNe (X : BishopSet.{u}) {Y : IneqSet.{v}}
    (Φ : ExtFunSet X Y.toBishopSet) (x x' : X) : Prop :=
  ∃ φ ∈ Φ, Y.ne (φ x) (φ x')

lemma inducedNe_def (X : BishopSet.{u}) {Y : IneqSet.{v}}
    (Φ : ExtFunSet X Y.toBishopSet) (x x' : X) :
    inducedNe X Φ x x' = ∃ φ ∈ Φ, Y.ne (φ x) (φ x') := rfl

@[simp]
lemma inducedNe_iff (X : BishopSet.{u}) {Y : IneqSet.{v}}
    (Φ : ExtFunSet X Y.toBishopSet) (x x' : X) :
    inducedNe X Φ x x' ↔ ∃ φ ∈ Φ, Y.ne (φ x) (φ x') := Iff.rfl

/-- `(X, =_X, \neq_{(X, \Phi)})` as an `IneqSet`. -/
abbrev IneqSet.inducedBy (X : BishopSet.{u}) {Y : IneqSet.{v}}
    (Φ : ExtFunSet X Y.toBishopSet) : IneqSet.{u} where
  toBishopSet := X
  neRel := {p | inducedNe X Φ p.1 p.2}
  irrefl' _ _ hxx' hne := by
    rcases hne with ⟨φ, _, hφ⟩
    exact Y.irrefl (φ.map_rel hxx') hφ

@[simp]
lemma IneqSet.inducedBy_ne (X : BishopSet.{u}) {Y : IneqSet.{v}}
    (Φ : ExtFunSet X Y.toBishopSet) (x x' : X) :
    (IneqSet.inducedBy X Φ).ne x x' ↔ inducedNe X Φ x x' := Iff.rfl

/-- `(X, =_{(X, \Phi)}, \neq_{(X, \Phi)})` as an `IneqSet`. -/
abbrev IneqSet.inducedByInduced (X : BishopSet.{u}) {Y : IneqSet.{v}}
    (Φ : ExtFunSet X Y.toBishopSet) : IneqSet.{u} where
  toBishopSet := bishopSetInducedBy X Φ
  neRel := {p | inducedNe X Φ p.1 p.2}
  irrefl' _ _ hxx' hne := by
    rcases hne with ⟨φ, hφ, hne⟩
    exact Y.irrefl (hxx' φ hφ) hne

@[simp]
lemma IneqSet.inducedByInduced_ne (X : BishopSet.{u}) {Y : IneqSet.{v}}
    (Φ : ExtFunSet X Y.toBishopSet) (x x' : X) :
    (IneqSet.inducedByInduced X Φ).ne x x' ↔ inducedNe X Φ x x' := Iff.rfl

/-- Tightness of `\neq_{(X, \Phi)}`: `\Phi` separates points of `X`
when `x =_{(X, \Phi)} x' → x =_X x'`. -/
def ExtFunSet.IsSeparating (X : BishopSet.{u}) {Y : BishopSet.{v}}
    (Φ : ExtFunSet X Y) : Prop :=
  ∀ ⦃x x' : X⦄, inducedEq X Φ x x' → x ≈ x'

@[simp]
lemma ExtFunSet.isSeparating_iff (X : BishopSet.{u}) {Y : BishopSet.{v}}
    (Φ : ExtFunSet X Y) :
    Φ.IsSeparating ↔ ∀ ⦃x x' : X⦄, inducedEq X Φ x x' → x ≈ x' := Iff.rfl

/-- Agreement of `\neq_X` with the function-induced inequality `\neq_{(X, \Phi)}`. -/
def IneqSet.HasInducedIneq (X : IneqSet.{u}) {Y : IneqSet.{v}}
    (Φ : ExtFunSet X.toBishopSet Y.toBishopSet) : Prop :=
  ∀ x x' : X, X.ne x x' ↔ inducedNe X.toBishopSet Φ x x'

@[simp]
lemma IneqSet.hasInducedIneq_iff (X : IneqSet.{u}) {Y : IneqSet.{v}}
    (Φ : ExtFunSet X.toBishopSet Y.toBishopSet) :
    X.HasInducedIneq Φ ↔ ∀ x x' : X, X.ne x x' ↔ inducedNe X.toBishopSet Φ x x' := Iff.rfl

end InducedIneq

/-! ### 3. Remark  and Remark  -/

section Remarks

/-- Remark `(i)`: `x =_X x' → x =_{(X, \Phi)} x'`. -/
theorem inducedEq_of_rel {X : BishopSet.{u}} {Y : BishopSet.{v}}
    (Φ : ExtFunSet X Y) {x x' : X} (h : x ≈ x') : inducedEq X Φ x x' :=
  fun φ _ ↦ φ.map_rel h

/-- Remark `(ii)`: if `\Phi` separates points of `X`, then `=_X` equals
`=_{(X, \Phi)}`. -/
theorem rel_iff_inducedEq_of_isSeparating {X : BishopSet.{u}} {Y : BishopSet.{v}}
    {Φ : ExtFunSet X Y} (hΦ : Φ.IsSeparating) {x x' : X} :
    x ≈ x' ↔ inducedEq X Φ x x' :=
  ⟨inducedEq_of_rel Φ, fun h ↦ hΦ h⟩

/-- Remark `(iii)`: `\neq_{(X, \Phi)}` is tight with respect to `=_{(X, \Phi)}`
whenever `\neq_Y` is tight. -/
theorem inducedByInduced_isTight (X : BishopSet.{u}) {Y : IneqSet.{v}}
    (hY : Y.IsTight) (Φ : ExtFunSet X Y.toBishopSet) :
    (IneqSet.inducedByInduced X Φ).IsTight :=
  fun _ _ hne φ hφ ↦ hY fun hneY ↦ hne ⟨φ, hφ, hneY⟩

/-- Specialization of `(iii)` to real-valued function sets `F ⊆ \mathbb{F}(X)`. -/
theorem inducedByInduced_real_isTight (X : BishopSet.{u}) (F : RealFunSet X) :
    (IneqSet.inducedByInduced X (Y := IneqSet.real) F).IsTight :=
  inducedByInduced_isTight X IneqSet.isTight_real F

/-- Remark `(iv)`: `\neq_{(X, \Phi)}` is an apartness relation whenever `\neq_Y`
is an apartness relation. -/
theorem inducedBy_isApartness (X : BishopSet.{u}) {Y : IneqSet.{v}}
    (hY : Y.IsApartness) (Φ : ExtFunSet X Y.toBishopSet) :
    (IneqSet.inducedBy X Φ).IsApartness := by
  refine ⟨?_, ?_⟩
  · rintro x x' ⟨φ, hφ, hne⟩
    exact ⟨φ, hφ, hY.1 hne⟩
  · rintro x x' ⟨φ, hφ, hne⟩ z
    exact (hY.2 hne (φ z)).imp (fun hz ↦ ⟨φ, hφ, hz⟩) (fun hz ↦ ⟨φ, hφ, hz⟩)

/-- Specialization of `(iv)` to real-valued function sets `F ⊆ \mathbb{F}(X)`. -/
theorem inducedBy_real_isApartness (X : BishopSet.{u}) (F : RealFunSet X) :
    (IneqSet.inducedBy X (Y := IneqSet.real) F).IsApartness :=
  inducedBy_isApartness X IneqSet.isApartness_real F

/-- Remark `(v)`: if `\neq_X` equals `\neq_{(X, \Phi)}`, then `\neq_X` is an
apartness relation (when `\neq_Y` is an apartness). -/
theorem isApartness_of_hasInducedIneq {X : IneqSet.{u}} {Y : IneqSet.{v}}
    (hY : Y.IsApartness) {Φ : ExtFunSet X.toBishopSet Y.toBishopSet}
    (h : X.HasInducedIneq Φ) : X.IsApartness := by
  have hap := inducedBy_isApartness X.toBishopSet hY Φ
  refine ⟨fun x x' hx ↦ (h x' x).mpr (hap.1 ((h x x').mp hx)),
    fun x x' hx z ↦ ?_⟩
  rcases hap.2 ((h x x').mp hx) z with hz | hz
  · exact Or.inl ((h z x).mpr hz)
  · exact Or.inr ((h z x').mpr hz)

/-- Remark `(vi)`: `\neq_{(X, \Phi)}` is tight in the sense of
iff `\Phi` separates points in the sense of  (when `\neq_Y` is tight). -/
theorem isTight_inducedBy_iff_isSeparating (X : BishopSet.{u}) {Y : IneqSet.{v}}
    (hY : Y.IsTight) (Φ : ExtFunSet X Y.toBishopSet) :
    (IneqSet.inducedBy X Φ).IsTight ↔ Φ.IsSeparating := by
  constructor
  · intro ht x x' heq
    apply ht
    rintro ⟨φ, hφ, hne⟩
    exact Y.irrefl (heq φ hφ) hne
  · intro hsep x x' hne
    exact hsep (inducedByInduced_isTight X hY Φ hne)

/-- Specialization of `(vi)` to real-valued function sets `F ⊆ \mathbb{F}(X)`. -/
theorem isTight_inducedBy_real_iff_isSeparating (X : BishopSet.{u}) (F : RealFunSet X) :
    (IneqSet.inducedBy X (Y := IneqSet.real) F).IsTight ↔ F.IsSeparating :=
  isTight_inducedBy_iff_isSeparating X IneqSet.isTight_real F

/-- Remark `(vii)`: if every `\varphi ∈ \Phi` is strongly extensional, then
`x \neq_{(X, \Phi)} x' → x \neq_X x'`. -/
theorem inducedNe_imp_ne_of_stronglyExtensional {X : IneqSet.{u}} {Y : IneqSet.{v}}
    {Φ : ExtFunSet X.toBishopSet Y.toBishopSet}
    (hse : ∀ φ ∈ Φ, IsStronglyExtensional φ) {x x' : X}
    (h : inducedNe X.toBishopSet Φ x x') : X.ne x x' := by
  rcases h with ⟨φ, hφ, hne⟩
  exact hse φ hφ hne

/-- The extensional empty subset `\emptys_{(X, \Phi)} := \{x ∈ X | x \neq_{(X, \Phi)} x\}`
(`main.tex:1699`). -/
def extEmptySubset (X : BishopSet.{u}) {Y : IneqSet.{v}}
    (Φ : ExtFunSet X Y.toBishopSet) : Set X :=
  {x : X | inducedNe X Φ x x}

@[simp]
lemma mem_extEmptySubset {X : BishopSet.{u}} {Y : IneqSet.{v}}
    {Φ : ExtFunSet X Y.toBishopSet} {x : X} :
    x ∈ extEmptySubset X Φ ↔ inducedNe X Φ x x := Iff.rfl

lemma extEmptySubset_eq_empty (X : BishopSet.{u}) {Y : IneqSet.{v}}
    (Φ : ExtFunSet X Y.toBishopSet) : extEmptySubset X Φ = ∅ := by
  ext x
  simp only [mem_extEmptySubset, inducedNe_iff, Set.mem_empty_iff_false, iff_false, not_exists,
    not_and]
  intro φ _
  exact Y.ne_self_false (φ x)

/-- Remark `(i)`: `F ⊆ F' → x =_{(X, F')} x' → x =_{(X, F)} x'`. -/
theorem inducedEq_anti {X : BishopSet.{u}} {Y : BishopSet.{v}}
    {F F' : ExtFunSet X Y} (hsub : F.carrier ⊆ F'.carrier) {x x' : X}
    (h : inducedEq X F' x x') : inducedEq X F x x' :=
  fun φ hφ ↦ h φ (hsub hφ)

/-- Remark `(ii)`: `F ⊆ F' → x \neq_{(X, F)} x' → x \neq_{(X, F')} x'`. -/
theorem inducedNe_mono {X : BishopSet.{u}} {Y : IneqSet.{v}}
    {F F' : ExtFunSet X Y.toBishopSet} (hsub : F.carrier ⊆ F'.carrier) {x x' : X}
    (h : inducedNe X F x x') : inducedNe X F' x x' :=
  let ⟨φ, hφ, hne⟩ := h
  ⟨φ, hsub hφ, hne⟩

/-- Remark `(iii)`: `F ⊆ F' → \neq_{(X, F)} tight → \neq_{(X, F')} tight`. -/
theorem ExtFunSet.IsSeparating.mono {X : BishopSet.{u}} {Y : BishopSet.{v}}
    {F F' : ExtFunSet X Y} (hsub : F.carrier ⊆ F'.carrier) (hF : F.IsSeparating) :
    F'.IsSeparating :=
  fun _ _ h' ↦ hF (inducedEq_anti hsub h')

/-- Remark `(iv)`: `F ⊆ F' → \emptys_{(X, F)} ⊆ \emptys_{(X, F')}`. -/
theorem extEmptySubset_mono {X : BishopSet.{u}} {Y : IneqSet.{v}}
    {F F' : ExtFunSet X Y.toBishopSet} (hsub : F.carrier ⊆ F'.carrier) :
    extEmptySubset X F ⊆ extEmptySubset X F' :=
  fun _ hx ↦ inducedNe_mono hsub hx

end Remarks

/-! ### 4. Canonical examples (`main.tex:1709-1720`) -/

namespace RealFunSet

/-- The singleton `\{\mathrm{id}_{\mathbb{R}}\} ⊆ \mathbb{F}(\mathbb{R})` (`main.tex:1714`). -/
def idSingleton : RealFunSet BishopSet.real :=
  ExtFunSet.singleton (BishopFun.id BishopSet.real)

@[simp]
lemma mem_idSingleton (f : BishopFun BishopSet.real BishopSet.real) :
    f ∈ idSingleton ↔ BishopFun.id BishopSet.real ≈ f := by
  simp [idSingleton]

/-- `\{\mathrm{id}_{\mathbb{R}}\}` separates the points of `\mathbb{R}` (`main.tex:1713-1715`). -/
theorem idSingleton_isSeparating : idSingleton.IsSeparating := by
  intro a b hab
  exact hab (BishopFun.id BishopSet.real) ((mem_idSingleton _).mpr (Setoid.refl _))

/-- The canonical inequality on `\mathbb{R}` equals
`\neq_{(\mathbb{R}, \{\mathrm{id}_{\mathbb{R}}\})}`. -/
theorem real_hasInducedIneq_idSingleton :
    IneqSet.real.HasInducedIneq (Y := IneqSet.real) idSingleton := by
  intro (a : ℝ) (b : ℝ)
  constructor
  · intro hab
    exact ⟨BishopFun.id BishopSet.real, (mem_idSingleton _).mpr (Setoid.refl _), hab⟩
  · rintro ⟨f, hf, hne⟩
    have hrel : BishopFun.id BishopSet.real ≈ f := (mem_idSingleton f).mp hf
    have hfa : f a = a := (hrel a).symm
    have hfb : f b = b := (hrel b).symm
    have hne' : |a - b| > 0 := by
      simpa [hfa, hfb] using (IneqSet.real_ne (f a) (f b)).mp hne
    exact (IneqSet.real_ne a b).mpr hne'

/-- The set `U_0(Z) = \{d_z ∈ \mathbb{F}(Z) | z ∈ Z\}` of distance functions on a
pseudometric space `(Z, d)` (`main.tex:1717`). -/
def distSet (Z : Type u) [PseudoMetricSpace Z] : RealFunSet (bishopSetOfMetric Z) :=
  ofSet {f | ∃ z : Z, ∀ z' : Z, f z' = dist z z'}

@[simp]
lemma mem_distSet {Z : Type u} [PseudoMetricSpace Z]
    (f : BishopFun (bishopSetOfMetric Z) BishopSet.real) :
    f ∈ distSet Z ↔ ∃ z : Z, ∀ z' : Z, f z' = dist z z' := Iff.rfl

private def distFun {Z : Type u} [PseudoMetricSpace Z] (z : Z) :
    BishopFun (bishopSetOfMetric Z) BishopSet.real where
  toFun z' := dist z z'
  map_rel' {a b} hab := by
    have h0 : dist a b = 0 := hab
    have h1 : dist z a ≤ dist z b :=
      (dist_triangle z b a).trans (by rw [dist_comm b a, h0, add_zero])
    have h2 : dist z b ≤ dist z a := (dist_triangle z a b).trans (by rw [h0, add_zero])
    exact le_antisymm h1 h2

/-- `z \neq_{(Z, d)} z' ↔ z \neq_{(Z, U_0(Z))} z'` (`main.tex:1718`). -/
theorem distSet_hasInducedIneq (Z : Type u) [PseudoMetricSpace Z] :
    (IneqSet.ofMetric Z).HasInducedIneq (Y := IneqSet.real) (distSet Z) := by
  intro x y
  constructor
  · intro hxy
    refine ⟨distFun x, ⟨x, fun _ ↦ rfl⟩, ?_⟩
    change |dist x x - dist x y| > 0
    rw [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg]
    exact hxy
  · rintro ⟨f, ⟨z, hz⟩, hne⟩
    have hpos : 0 < |dist z x - dist z y| := by
      simpa [hz x, hz y] using (IneqSet.real_ne (f x) (f y)).mp hne
    have hle : |dist z x - dist z y| ≤ dist x y := by
      rw [abs_sub_le_iff]
      constructor
      · linarith [dist_triangle z y x, dist_comm x y]
      · linarith [dist_triangle z x y]
    exact lt_of_lt_of_le hpos hle

/-- `U_0(Z)` separates the points of `(Z, d)`. -/
theorem distSet_isSeparating (Z : Type u) [PseudoMetricSpace Z] : (distSet Z).IsSeparating :=
  (isTight_inducedBy_real_iff_isSeparating
    (bishopSetOfMetric Z) (distSet Z)).mp
    (fun x y hne ↦ IneqSet.isTight_ofMetric Z fun hxy ↦
      hne ((distSet_hasInducedIneq Z x y).mp hxy))

/-- The extensional set `\mathrm{Const}(X)` of constant real-valued functions on `X`
(`main.tex:1719`). -/
def constSet (X : BishopSet.{u}) : RealFunSet X :=
  ofSet {f | ∃ c : ℝ, ∀ x : X, f x = c}

@[simp]
lemma mem_constSet (X : BishopSet.{u}) (f : BishopFun X BishopSet.real) :
    f ∈ constSet X ↔ ∃ c : ℝ, ∀ x : X, f x = c := Iff.rfl

/-- `\mathrm{Const}(X)` is not separating whenever `X` has two non-equivalent points
(`main.tex:1719-1720`). -/
theorem not_constSet_isSeparating_of_exists {X : BishopSet.{u}}
    (h : ∃ x y : X, ¬ (x ≈ y)) : ¬ (constSet X).IsSeparating := by
  intro hsep
  rcases h with ⟨x, y, hxy⟩
  apply hxy
  apply hsep
  rintro f ⟨c, hc⟩
  change f x = f y
  rw [hc x, hc y]

/-- Concrete witness: `\mathrm{Const}(\mathbb{R})` is not separating. -/
theorem not_constSet_isSeparating_real : ¬ (constSet BishopSet.real).IsSeparating :=
  not_constSet_isSeparating_of_exists (X := BishopSet.real) ⟨(0 : ℝ), (1 : ℝ), zero_ne_one⟩

end RealFunSet

end Papers.arxiv_2208_07826
