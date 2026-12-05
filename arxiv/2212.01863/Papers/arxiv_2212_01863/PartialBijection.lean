module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: V. Manuilov,
"Inverse semigroups of metrics on doubles related to certain subsets",
arXiv:2212.01863 (v1), https://arxiv.org/abs/2212.01863. Original paper
copyright (c) 2022 V. Manuilov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Algebra.GroupWithZero.WithZero
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import PaperLib.GroupTheory.Semigroup.InverseStructure

/-!
# Partial Bijections and Algebraic Infrastructure for `arXiv:2212.01863v1`

This module provides the shared algebraic infrastructure used across the formalization of
V. Manuilov's paper *Inverse semigroups of metrics on doubles related to certain subsets*
(`arXiv:2212.01863v1`):

- `Papers.arxiv_2212_01863.IsZeroAbsorbing`, `Papers.arxiv_2212_01863.IsOneIdentity`:
  diamond-free `Prop` mixins for two-sided absorbing `0` and multiplicative identity `1` on an
  `InverseSemigroup`.
- `Papers.arxiv_2212_01863.PartialBijection`,
  `Papers.arxiv_2212_01863.PartialBijection.mulEquivPartialPermOp`,
  `Papers.arxiv_2212_01863.PartialBijection.mulEquivPartialPermSymm`:
  the symmetric inverse semigroup $\mathrm{PB}(X)$ of partial bijections on $X$ under
  function-composition multiplication $(f * g)(x) = f(g(x))$, bridged to
  `InverseSemigroup.PartialPerm X`, together with `dom`, `ran`, `image`, `partialId`, and
  equivalence transport `congr`.

## Source correspondence

- `arXiv:2212.01863v1` (`main.tex`), Section `\label{semigroup}`
  (lines 159–163): `IsZeroAbsorbing`, `IsOneIdentity`, `PartialBijection`.
-/

@[expose] public section

/-! ### 1. Absorbing Zero and Identity Mixins on Inverse Semigroups -/

/-- Mixin asserting that `0 : S` is a two-sided absorbing element for `*`, avoiding a `Mul`
diamond when combined with `InverseSemigroup S`. -/
class Papers.arxiv_2212_01863.IsZeroAbsorbing (S : Type*) [Mul S] [Zero S] : Prop where
  /-- Left multiplication by `0` absorbs every element. -/
  zero_mul : ∀ a : S, 0 * a = 0
  /-- Right multiplication by `0` absorbs every element. -/
  mul_zero : ∀ a : S, a * 0 = 0

open Papers.arxiv_2212_01863

/-- Every `MulZeroClass` satisfies `IsZeroAbsorbing`. -/
instance Papers.arxiv_2212_01863.instIsZeroAbsorbingOfMulZeroClass
    (S : Type*) [MulZeroClass S] : IsZeroAbsorbing S where
  zero_mul := MulZeroClass.zero_mul
  mul_zero := MulZeroClass.mul_zero

/-- Mixin asserting that `1 : S` is a two-sided multiplicative identity for `*`, avoiding a `Mul`
diamond when combined with `InverseSemigroup S`. -/
class Papers.arxiv_2212_01863.IsOneIdentity (S : Type*) [Mul S] [One S] : Prop where
  /-- Left multiplication by `1` fixes every element. -/
  one_mul : ∀ a : S, 1 * a = a
  /-- Right multiplication by `1` fixes every element. -/
  mul_one : ∀ a : S, a * 1 = a

/-- Every `MulOneClass` satisfies `IsOneIdentity`. -/
instance Papers.arxiv_2212_01863.instIsOneIdentityOfMulOneClass
    (S : Type*) [MulOneClass S] : IsOneIdentity S where
  one_mul := MulOneClass.one_mul
  mul_one := MulOneClass.mul_one

section ZeroOneInverseSemigroup

/-- In any semigroup with a two-sided absorbing zero, `0` is an idempotent. -/
theorem Papers.arxiv_2212_01863.zero_mem_idempotents
    (S : Type*) [Semigroup S] [Zero S] [IsZeroAbsorbing S] :
    (0 : S) ∈ InverseSemigroup.idempotents S :=
  InverseSemigroup.mem_idempotents_iff.mpr (IsZeroAbsorbing.zero_mul 0)

/-- In any inverse semigroup with a two-sided absorbing zero, `star 0 = 0` by uniqueness of the
semigroup inverse of `0`. -/
theorem Papers.arxiv_2212_01863.star_zero_of_isZeroAbsorbing
    (S : Type*) [InverseSemigroup S] [Zero S] [IsZeroAbsorbing S] :
    star (0 : S) = 0 :=
  InverseSemigroup.star_eq_self_of_mem_idempotents (zero_mem_idempotents S)

/-- In any semigroup with a two-sided multiplicative identity `1`, `1` is an idempotent. -/
theorem Papers.arxiv_2212_01863.one_mem_idempotents_of_isOneIdentity
    (S : Type*) [Semigroup S] [One S] [IsOneIdentity S] :
    (1 : S) ∈ InverseSemigroup.idempotents S :=
  InverseSemigroup.mem_idempotents_iff.mpr (IsOneIdentity.one_mul 1)

/-- In any inverse semigroup with a two-sided multiplicative identity `1`, `star 1 = 1`. -/
theorem Papers.arxiv_2212_01863.star_one_of_isOneIdentity
    (S : Type*) [InverseSemigroup S] [One S] [IsOneIdentity S] :
    star (1 : S) = 1 :=
  InverseSemigroup.star_eq_self_of_mem_idempotents (one_mem_idempotents_of_isOneIdentity S)

/-- Every idempotent in an inverse semigroup with multiplicative identity `1` satisfies `e ≤ 1` in
the natural partial order. -/
theorem Papers.arxiv_2212_01863.naturalLE_one_of_mem_idempotents
    {S : Type*} [InverseSemigroup S] [One S] [IsOneIdentity S] {e : S}
    (he : e ∈ InverseSemigroup.idempotents S) :
    InverseSemigroup.NaturalLE e 1 := by
  rw [InverseSemigroup.naturalLE_iff, IsOneIdentity.one_mul,
    InverseSemigroup.star_eq_self_of_mem_idempotents he,
    InverseSemigroup.mem_idempotents_iff.mp he]

end ZeroOneInverseSemigroup

/-! ### 2. Symmetric Inverse Semigroup `PartialBijection X` in Function-Composition Order -/

/-- A partial bijection on a type $X$, wrapping `PEquiv X X` with standard function-composition
multiplication $(f * g)(x) = f(g(x))$ so that left conjugation $s e = f s$ acts in left-action
order. -/
@[ext] structure Papers.arxiv_2212_01863.PartialBijection (X : Type*) where
  /-- The underlying partial equivalence on $X$. -/
  toPEquiv : X ≃. X

section PartialBijectionAPI

variable {X Y : Type*}

/-- Function-composition multiplication `(f * g).toPEquiv = g.toPEquiv.trans f.toPEquiv` on
`PartialBijection X`. -/
instance Papers.arxiv_2212_01863.PartialBijection.instMul : Mul (PartialBijection X) :=
  ⟨fun f g ↦ ⟨g.toPEquiv.trans f.toPEquiv⟩⟩

@[simp, grind =] lemma Papers.arxiv_2212_01863.PartialBijection.toPEquiv_mul
    (f g : PartialBijection X) :
    (f * g).toPEquiv = g.toPEquiv.trans f.toPEquiv := rfl

/-- Total identity bijection `1` on `PartialBijection X`. -/
instance Papers.arxiv_2212_01863.PartialBijection.instOne : One (PartialBijection X) :=
  ⟨⟨PEquiv.refl X⟩⟩

@[simp, grind =] lemma Papers.arxiv_2212_01863.PartialBijection.toPEquiv_one :
    (1 : PartialBijection X).toPEquiv = PEquiv.refl X := rfl

/-- Empty partial bijection `0` on `PartialBijection X`. -/
instance Papers.arxiv_2212_01863.PartialBijection.instZero : Zero (PartialBijection X) :=
  ⟨⟨⊥⟩⟩

@[simp, grind =] lemma Papers.arxiv_2212_01863.PartialBijection.toPEquiv_zero :
    (0 : PartialBijection X).toPEquiv = ⊥ := rfl

/-- Partial inversion `star` on `PartialBijection X` via `PEquiv.symm`. -/
instance Papers.arxiv_2212_01863.PartialBijection.instStar : Star (PartialBijection X) :=
  ⟨fun f ↦ ⟨f.toPEquiv.symm⟩⟩

@[simp, grind =] lemma Papers.arxiv_2212_01863.PartialBijection.toPEquiv_star
    (f : PartialBijection X) :
    (star f).toPEquiv = f.toPEquiv.symm := rfl

/-- `MonoidWithZero` structure on `PartialBijection X` under function composition, empty map `0`,
and total identity `1`. -/
instance Papers.arxiv_2212_01863.PartialBijection.instMonoidWithZero :
    MonoidWithZero (PartialBijection X) where
  mul_assoc f g h :=
    PartialBijection.ext (PEquiv.trans_assoc h.toPEquiv g.toPEquiv f.toPEquiv).symm
  one_mul f := PartialBijection.ext (PEquiv.trans_refl f.toPEquiv)
  mul_one f := PartialBijection.ext (PEquiv.refl_trans f.toPEquiv)
  zero_mul f := PartialBijection.ext (PEquiv.trans_bot f.toPEquiv)
  mul_zero f := PartialBijection.ext (PEquiv.bot_trans f.toPEquiv)

/-- Anti-multiplicative involution `StarMul` on `PartialBijection X`. -/
instance Papers.arxiv_2212_01863.PartialBijection.instStarMul :
    StarMul (PartialBijection X) where
  star_involutive f := PartialBijection.ext (PEquiv.symm_symm f.toPEquiv)
  star_mul f g := PartialBijection.ext (PEquiv.symm_trans_rev g.toPEquiv f.toPEquiv)

/-- Multiplicative equivalence identifying `PartialBijection X` (function-composition order) with
`(InverseSemigroup.PartialPerm X)ᵐᵒᵖ` (opposite of relational-composition order). -/
def Papers.arxiv_2212_01863.PartialBijection.mulEquivPartialPermOp (X : Type*) :
    PartialBijection X ≃* (InverseSemigroup.PartialPerm X)ᵐᵒᵖ where
  toFun f := MulOpposite.op ⟨f.toPEquiv⟩
  invFun g := ⟨(MulOpposite.unop g).toPEquiv⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp] lemma Papers.arxiv_2212_01863.PartialBijection.unop_mulEquivPartialPermOp
    (f : PartialBijection X) :
    (MulOpposite.unop (PartialBijection.mulEquivPartialPermOp X f)).toPEquiv = f.toPEquiv := rfl

/-- Direct multiplicative isomorphism `PartialBijection X ≃* InverseSemigroup.PartialPerm X`
induced by partial inversion `f ↦ ⟨f.toPEquiv.symm⟩`. -/
def Papers.arxiv_2212_01863.PartialBijection.mulEquivPartialPermSymm (X : Type*) :
    PartialBijection X ≃* InverseSemigroup.PartialPerm X where
  toFun f := ⟨f.toPEquiv.symm⟩
  invFun g := ⟨g.toPEquiv.symm⟩
  left_inv f := PartialBijection.ext (PEquiv.symm_symm f.toPEquiv)
  right_inv g := InverseSemigroup.PartialPerm.ext (PEquiv.symm_symm g.toPEquiv)
  map_mul' f g :=
    InverseSemigroup.PartialPerm.ext (PEquiv.symm_trans_rev g.toPEquiv f.toPEquiv)

@[simp] lemma Papers.arxiv_2212_01863.PartialBijection.toPEquiv_mulEquivPartialPermSymm
    (f : PartialBijection X) :
    (PartialBijection.mulEquivPartialPermSymm X f).toPEquiv = f.toPEquiv.symm := rfl

/-- Graph-membership extensionality for `PartialBijection X`. -/
theorem Papers.arxiv_2212_01863.PartialBijection.ext_mem_iff {f g : PartialBijection X}
    (h : ∀ x y : X, y ∈ f.toPEquiv x ↔ y ∈ g.toPEquiv x) : f = g :=
  PartialBijection.ext (PEquiv.ext fun x ↦ Option.ext fun y ↦ h x y)

/-- `InverseSemigroup` structure on `PartialBijection X` transported along
`PartialBijection.mulEquivPartialPermSymm`. -/
instance Papers.arxiv_2212_01863.PartialBijection.instInverseSemigroup :
    InverseSemigroup (PartialBijection X) where
  mul_star_mul_self f := by
    let ψ := PartialBijection.mulEquivPartialPermSymm X
    apply ψ.injective
    have hstar : ψ (star f) = star (ψ f) :=
      InverseSemigroup.PartialPerm.ext (PEquiv.symm_symm f.toPEquiv)
    rw [map_mul, map_mul, hstar]
    exact InverseSemigroup.mul_star_mul_self (ψ f)
  comm_of_idempotent {e g} he hg := by
    let ψ := PartialBijection.mulEquivPartialPermSymm X
    apply ψ.injective
    have he' : ψ e * ψ e = ψ e := by rw [← map_mul, he]
    have hg' : ψ g * ψ g = ψ g := by rw [← map_mul, hg]
    rw [map_mul, map_mul]
    exact InverseSemigroup.comm_of_idempotent he' hg'

/-- The domain $\mathrm{dom}(f) = \{x \in X \mid f(x) \text{ is defined}\}$ of a partial bijection
$f \in \mathrm{PB}(X)$. -/
def Papers.arxiv_2212_01863.PartialBijection.dom (f : PartialBijection X) : Set X :=
  {x : X | (f.toPEquiv x).isSome}

@[simp, grind =] lemma Papers.arxiv_2212_01863.PartialBijection.mem_dom_iff
    {f : PartialBijection X} {x : X} :
    x ∈ f.dom ↔ ∃ y : X, y ∈ f.toPEquiv x := by
  rw [PartialBijection.dom, Set.mem_ofPred_eq, Option.isSome_iff_exists]
  rfl

/-- The range $\mathrm{ran}(f) = \{y \in X \mid f^{-1}(y) \text{ is defined}\}$ of a partial
bijection $f \in \mathrm{PB}(X)$. -/
def Papers.arxiv_2212_01863.PartialBijection.ran (f : PartialBijection X) : Set X :=
  {y : X | (f.toPEquiv.symm y).isSome}

@[simp, grind =] lemma Papers.arxiv_2212_01863.PartialBijection.mem_ran_iff
    {f : PartialBijection X} {y : X} :
    y ∈ f.ran ↔ ∃ x : X, y ∈ f.toPEquiv x := by
  rw [PartialBijection.ran, Set.mem_ofPred_eq, Option.isSome_iff_exists]
  exact exists_congr fun x ↦ by
    change x ∈ f.toPEquiv.symm y ↔ y ∈ f.toPEquiv x
    exact f.toPEquiv.mem_iff_mem

/-- Forward image $f(U) = \{y \in X \mid \exists x \in U,\, y \in f(x)\}$ of a subset
$U \subseteq X$ under a partial bijection $f \in \mathrm{PB}(X)$. -/
def Papers.arxiv_2212_01863.PartialBijection.image
    (f : PartialBijection X) (U : Set X) : Set X :=
  {y : X | ∃ x ∈ U, y ∈ f.toPEquiv x}

@[simp, grind =] lemma Papers.arxiv_2212_01863.PartialBijection.mem_image_iff
    {f : PartialBijection X} {U : Set X} {y : X} :
    y ∈ f.image U ↔ ∃ x ∈ U, y ∈ f.toPEquiv x := Iff.rfl

/-- The partial identity $\mathrm{id}_U \in \mathrm{PB}(X)$ supported on $U \subseteq X$. -/
noncomputable def Papers.arxiv_2212_01863.PartialBijection.partialId
    (U : Set X) : PartialBijection X :=
  ⟨@PEquiv.ofSet X U (Classical.decPred _)⟩

@[grind =] lemma Papers.arxiv_2212_01863.PartialBijection.mem_toPEquiv_partialId_iff
    {U : Set X} {x y : X} :
    y ∈ (PartialBijection.partialId U).toPEquiv x ↔ x ∈ U ∧ x = y := by
  rw [PartialBijection.partialId, @PEquiv.mem_ofSet_iff X U (Classical.decPred _)]
  exact ⟨fun ⟨hyx, hxU⟩ ↦ ⟨hyx ▸ hxU, hyx.symm⟩, fun ⟨hxU, hxy⟩ ↦ ⟨hxy.symm, hxy ▸ hxU⟩⟩

@[simp] lemma Papers.arxiv_2212_01863.PartialBijection.toPEquiv_partialId_eq_some_iff
    {U : Set X} {x y : X} :
    (PartialBijection.partialId U).toPEquiv x = some y ↔ x ∈ U ∧ x = y :=
  Option.mem_def.symm.trans PartialBijection.mem_toPEquiv_partialId_iff

@[simp] lemma Papers.arxiv_2212_01863.PartialBijection.dom_zero :
    (0 : PartialBijection X).dom = ∅ :=
  Set.ext fun x ↦ by simp

@[simp] lemma Papers.arxiv_2212_01863.PartialBijection.ran_zero :
    (0 : PartialBijection X).ran = ∅ :=
  Set.ext fun y ↦ by simp

@[simp] lemma Papers.arxiv_2212_01863.PartialBijection.dom_one :
    (1 : PartialBijection X).dom = Set.univ :=
  Set.ext fun x ↦ by simp [Option.mem_def]

@[simp] lemma Papers.arxiv_2212_01863.PartialBijection.ran_one :
    (1 : PartialBijection X).ran = Set.univ :=
  Set.ext fun y ↦ by simp [Option.mem_def]

@[simp, grind =] lemma Papers.arxiv_2212_01863.PartialBijection.dom_star
    (f : PartialBijection X) : (star f).dom = f.ran :=
  Set.ext fun y ↦ by
    simp only [PartialBijection.mem_dom_iff, PartialBijection.toPEquiv_star,
      PartialBijection.mem_ran_iff]
    exact exists_congr fun x ↦ f.toPEquiv.mem_iff_mem

@[simp, grind =] lemma Papers.arxiv_2212_01863.PartialBijection.ran_star
    (f : PartialBijection X) : (star f).ran = f.dom := by
  rw [← PartialBijection.dom_star, star_star]

@[simp] lemma Papers.arxiv_2212_01863.PartialBijection.image_dom
    (f : PartialBijection X) : f.image f.dom = f.ran :=
  Set.ext fun y ↦
    ⟨fun ⟨x, _, hy⟩ ↦ PartialBijection.mem_ran_iff.mpr ⟨x, hy⟩,
      fun hy ↦ let ⟨x, hx⟩ := PartialBijection.mem_ran_iff.mp hy
        ⟨x, PartialBijection.mem_dom_iff.mpr ⟨y, hx⟩, hx⟩⟩

@[simp] lemma Papers.arxiv_2212_01863.PartialBijection.image_univ
    (f : PartialBijection X) : f.image Set.univ = f.ran :=
  Set.ext fun _ ↦ by simp

lemma Papers.arxiv_2212_01863.PartialBijection.image_subset_ran
    (f : PartialBijection X) (U : Set X) : f.image U ⊆ f.ran :=
  fun _ ⟨x, _, hy⟩ ↦ PartialBijection.mem_ran_iff.mpr ⟨x, hy⟩

lemma Papers.arxiv_2212_01863.PartialBijection.image_union
    (f : PartialBijection X) (U V : Set X) :
    f.image (U ∪ V) = f.image U ∪ f.image V :=
  Set.ext fun _ ↦
    ⟨fun ⟨x, hx, hy⟩ ↦ hx.elim (fun h ↦ Or.inl ⟨x, h, hy⟩) (fun h ↦ Or.inr ⟨x, h, hy⟩),
      fun h ↦ h.elim (fun ⟨x, hx, hy⟩ ↦ ⟨x, Or.inl hx, hy⟩)
        (fun ⟨x, hx, hy⟩ ↦ ⟨x, Or.inr hx, hy⟩)⟩

lemma Papers.arxiv_2212_01863.PartialBijection.eq_zero_iff_dom_eq_empty
    {f : PartialBijection X} : f = 0 ↔ f.dom = ∅ := by
  refine ⟨fun h ↦ h ▸ PartialBijection.dom_zero, fun h ↦ PartialBijection.ext_mem_iff fun x y ↦ ?_⟩
  simp only [PartialBijection.toPEquiv_zero, Option.mem_def, PEquiv.bot_apply, reduceCtorEq,
    iff_false]
  intro hy
  have hx : x ∈ f.dom := PartialBijection.mem_dom_iff.mpr ⟨y, hy⟩
  rw [h] at hx
  exact hx

@[simp, grind =] lemma Papers.arxiv_2212_01863.PartialBijection.dom_partialId (U : Set X) :
    (PartialBijection.partialId U).dom = U :=
  Set.ext fun x ↦ by
    simp only [PartialBijection.mem_dom_iff, PartialBijection.mem_toPEquiv_partialId_iff]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨x, hx, rfl⟩⟩

@[simp, grind =] lemma Papers.arxiv_2212_01863.PartialBijection.ran_partialId (U : Set X) :
    (PartialBijection.partialId U).ran = U :=
  Set.ext fun y ↦ by
    simp only [PartialBijection.mem_ran_iff, PartialBijection.mem_toPEquiv_partialId_iff]
    exact ⟨fun ⟨_, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨y, hy, rfl⟩⟩

/-- The partial identity map `U ↦ PartialBijection.partialId U` is injective. -/
theorem Papers.arxiv_2212_01863.PartialBijection.partialId_injective :
    Function.Injective (PartialBijection.partialId (X := X)) := fun U V h ↦ by
  rw [← PartialBijection.dom_partialId U, ← PartialBijection.dom_partialId V, h]

@[simp, grind =] lemma Papers.arxiv_2212_01863.PartialBijection.partialId_inj {U V : Set X} :
    PartialBijection.partialId U = PartialBijection.partialId V ↔ U = V :=
  PartialBijection.partialId_injective.eq_iff

@[simp] lemma Papers.arxiv_2212_01863.PartialBijection.partialId_empty :
    PartialBijection.partialId (∅ : Set X) = 0 :=
  PartialBijection.eq_zero_iff_dom_eq_empty.mpr (PartialBijection.dom_partialId ∅)

@[simp] lemma Papers.arxiv_2212_01863.PartialBijection.partialId_univ :
    PartialBijection.partialId (Set.univ : Set X) = 1 :=
  PartialBijection.ext_mem_iff fun x y ↦ by
    rw [PartialBijection.mem_toPEquiv_partialId_iff]
    simp [Option.mem_def]

@[simp] lemma Papers.arxiv_2212_01863.PartialBijection.partialId_eq_zero_iff {U : Set X} :
    PartialBijection.partialId U = 0 ↔ U = ∅ := by
  rw [← PartialBijection.partialId_empty, PartialBijection.partialId_inj]

@[simp, grind =] lemma Papers.arxiv_2212_01863.PartialBijection.partialId_mul_partialId
    (U V : Set X) :
    PartialBijection.partialId U * PartialBijection.partialId V =
      PartialBijection.partialId (U ∩ V) :=
  PartialBijection.ext_mem_iff fun x y ↦ by
    simp only [PartialBijection.toPEquiv_mul, PEquiv.mem_trans,
      PartialBijection.mem_toPEquiv_partialId_iff, Set.mem_inter_iff]
    exact ⟨fun ⟨z, ⟨hxV, hxz⟩, hzU, hzy⟩ ↦ ⟨⟨hxz ▸ hzU, hxV⟩, hxz.trans hzy⟩,
      fun ⟨⟨hxU, hxV⟩, hxy⟩ ↦ ⟨x, ⟨hxV, rfl⟩, hxU, hxy⟩⟩

@[simp, grind =] lemma Papers.arxiv_2212_01863.PartialBijection.star_partialId (U : Set X) :
    star (PartialBijection.partialId U) = PartialBijection.partialId U :=
  PartialBijection.ext_mem_iff fun x y ↦ by
    simp only [PartialBijection.toPEquiv_star, PEquiv.mem_iff_mem,
      PartialBijection.mem_toPEquiv_partialId_iff]
    exact ⟨fun ⟨hyU, hyx⟩ ↦ ⟨hyx ▸ hyU, hyx.symm⟩, fun ⟨hxU, hxy⟩ ↦ ⟨hxy ▸ hxU, hxy.symm⟩⟩

/-- Every `PartialBijection.partialId U` is an idempotent in `PartialBijection X`. -/
theorem Papers.arxiv_2212_01863.PartialBijection.partialId_mem_idempotents (U : Set X) :
    PartialBijection.partialId U ∈ InverseSemigroup.idempotents (PartialBijection X) := by
  rw [InverseSemigroup.mem_idempotents_iff, PartialBijection.partialId_mul_partialId,
    Set.inter_self]

/-- In function-composition order on `PartialBijection X`, `star f * f = partialId f.dom`. -/
@[simp, grind =] theorem Papers.arxiv_2212_01863.PartialBijection.star_mul_self_eq_partialId_dom
    (f : PartialBijection X) :
    star f * f = PartialBijection.partialId f.dom :=
  PartialBijection.ext_mem_iff fun x y ↦ by
    simp only [PartialBijection.toPEquiv_mul, PartialBijection.toPEquiv_star, PEquiv.mem_trans,
      PEquiv.mem_iff_mem, PartialBijection.mem_toPEquiv_partialId_iff,
      PartialBijection.mem_dom_iff]
    exact ⟨fun ⟨z, hzx, hzy⟩ ↦ ⟨⟨z, hzx⟩, f.toPEquiv.inj hzx hzy⟩,
      fun ⟨⟨z, hzx⟩, hxy⟩ ↦ ⟨z, hzx, hxy ▸ hzx⟩⟩

/-- In function-composition order on `PartialBijection X`, `f * star f = partialId f.ran`. -/
@[simp, grind =] theorem Papers.arxiv_2212_01863.PartialBijection.mul_star_self_eq_partialId_ran
    (f : PartialBijection X) :
    f * star f = PartialBijection.partialId f.ran := by
  simpa only [star_star, PartialBijection.dom_star] using
    PartialBijection.star_mul_self_eq_partialId_dom (star f)

/-- An element of `PartialBijection X` is idempotent if and only if it equals `partialId` of its
domain. -/
theorem Papers.arxiv_2212_01863.PartialBijection.mem_idempotents_iff_eq_partialId
    {e : PartialBijection X} :
    e ∈ InverseSemigroup.idempotents (PartialBijection X) ↔
      e = PartialBijection.partialId e.dom := by
  refine ⟨fun he ↦ ?_, fun h ↦ h ▸ PartialBijection.partialId_mem_idempotents e.dom⟩
  have h1 : star e * e = e := by
    rw [InverseSemigroup.star_eq_self_of_mem_idempotents he,
      InverseSemigroup.mem_idempotents_iff.mp he]
  exact h1.symm.trans (PartialBijection.star_mul_self_eq_partialId_dom e)

lemma Papers.arxiv_2212_01863.PartialBijection.partialId_mul_star_mul_self_eq_zero_iff
    {U : Set X} {s : PartialBijection X} :
    PartialBijection.partialId U * star s * s = 0 ↔ Disjoint U s.dom := by
  rw [mul_assoc, PartialBijection.star_mul_self_eq_partialId_dom,
    PartialBijection.partialId_mul_partialId, PartialBijection.partialId_eq_zero_iff,
    Set.disjoint_iff_inter_eq_empty]

lemma Papers.arxiv_2212_01863.PartialBijection.partialId_mul_star_mul_self_eq_self_iff
    {U : Set X} {s : PartialBijection X} :
    PartialBijection.partialId U * star s * s = PartialBijection.partialId U ↔ U ⊆ s.dom := by
  rw [mul_assoc, PartialBijection.star_mul_self_eq_partialId_dom,
    PartialBijection.partialId_mul_partialId, PartialBijection.partialId_inj,
    Set.inter_eq_left]

lemma Papers.arxiv_2212_01863.PartialBijection.partialId_mul_self_mul_star_eq_self_iff
    {V : Set X} {s : PartialBijection X} :
    PartialBijection.partialId V * s * star s = PartialBijection.partialId V ↔ V ⊆ s.ran := by
  rw [mul_assoc, PartialBijection.mul_star_self_eq_partialId_ran,
    PartialBijection.partialId_mul_partialId, PartialBijection.partialId_inj,
    Set.inter_eq_left]

lemma Papers.arxiv_2212_01863.PartialBijection.mul_partialId_eq_partialId_mul_iff
    {s : PartialBijection X} {U V : Set X} (hV : V ⊆ s.ran) :
    s * PartialBijection.partialId U = PartialBijection.partialId V * s ↔ s.image U = V := by
  refine ⟨fun hEq ↦ Set.ext fun y ↦ ⟨fun ⟨x, hxU, hy⟩ ↦ ?_, fun hyV ↦ ?_⟩,
    fun hImg ↦ PartialBijection.ext_mem_iff fun x y ↦ ?_⟩
  · have hmem : y ∈ (PartialBijection.partialId V * s).toPEquiv x := by
      rw [← hEq]
      exact (PEquiv.mem_trans _ _ _ _).mpr
        ⟨x, PartialBijection.mem_toPEquiv_partialId_iff.mpr ⟨hxU, rfl⟩, hy⟩
    rcases (PEquiv.mem_trans _ _ _ _).mp hmem with ⟨z, _, hz⟩
    rcases PartialBijection.mem_toPEquiv_partialId_iff.mp hz with ⟨hzV, rfl⟩
    exact hzV
  · obtain ⟨x, hyx⟩ := PartialBijection.mem_ran_iff.mp (hV hyV)
    have hmem : y ∈ (s * PartialBijection.partialId U).toPEquiv x := by
      rw [hEq]
      exact (PEquiv.mem_trans _ _ _ _).mpr
        ⟨y, hyx, PartialBijection.mem_toPEquiv_partialId_iff.mpr ⟨hyV, rfl⟩⟩
    rcases (PEquiv.mem_trans _ _ _ _).mp hmem with ⟨z, hz, hzy⟩
    rcases PartialBijection.mem_toPEquiv_partialId_iff.mp hz with ⟨hxU, rfl⟩
    exact ⟨x, hxU, hzy⟩
  · simp only [PartialBijection.toPEquiv_mul, PEquiv.mem_trans,
      PartialBijection.mem_toPEquiv_partialId_iff]
    refine ⟨fun ⟨z, ⟨hxU, hxz⟩, hzy⟩ ↦ ⟨y, hxz ▸ hzy, ?_, rfl⟩,
      fun ⟨z, hzx, hzV, hzy⟩ ↦ ?_⟩
    · rw [← hImg]
      exact ⟨x, hxU, hxz ▸ hzy⟩
    · subst hzy
      rw [← hImg] at hzV
      rcases hzV with ⟨x', hx'U, hzx'⟩
      obtain rfl : x = x' := s.toPEquiv.inj hzx hzx'
      exact ⟨x, ⟨hx'U, rfl⟩, hzx⟩

lemma Papers.arxiv_2212_01863.PartialBijection.image_star_of_image_eq
    {s : PartialBijection X} {U V : Set X} (hU : U ⊆ s.dom) (hImg : s.image U = V) :
    (star s).image V = U := by
  subst hImg
  refine Set.ext fun x ↦ ⟨fun ⟨y, ⟨x', hx'U, hyx'⟩, hxy⟩ ↦ ?_, fun hxU ↦ ?_⟩
  · have hyx : y ∈ s.toPEquiv x := (PEquiv.mem_iff_mem s.toPEquiv).mp hxy
    exact s.toPEquiv.inj hyx hyx' ▸ hx'U
  · obtain ⟨y, hyx⟩ := PartialBijection.mem_dom_iff.mp (hU hxU)
    exact ⟨y, ⟨x, hxU, hyx⟩, (PEquiv.mem_iff_mem s.toPEquiv).mpr hyx⟩

lemma Papers.arxiv_2212_01863.PartialBijection.dom_mul_partialId
    (s : PartialBijection X) (U : Set X) :
    (s * PartialBijection.partialId U).dom = s.dom ∩ U :=
  Set.ext fun x ↦ by
    simp only [PartialBijection.mem_dom_iff, PartialBijection.toPEquiv_mul, PEquiv.mem_trans,
      PartialBijection.mem_toPEquiv_partialId_iff, Set.mem_inter_iff]
    exact ⟨fun ⟨y, _, ⟨hxU, rfl⟩, hyx⟩ ↦ ⟨⟨y, hyx⟩, hxU⟩,
      fun ⟨⟨y, hyx⟩, hxU⟩ ↦ ⟨y, x, ⟨hxU, rfl⟩, hyx⟩⟩

lemma Papers.arxiv_2212_01863.PartialBijection.ran_mul_partialId
    (s : PartialBijection X) (U : Set X) :
    (s * PartialBijection.partialId U).ran = s.image U :=
  Set.ext fun y ↦ by
    simp only [PartialBijection.mem_ran_iff, PartialBijection.toPEquiv_mul, PEquiv.mem_trans,
      PartialBijection.mem_toPEquiv_partialId_iff, PartialBijection.mem_image_iff]
    exact ⟨fun ⟨x, _, ⟨hxU, rfl⟩, hyx⟩ ↦ ⟨x, hxU, hyx⟩,
      fun ⟨x, hxU, hyx⟩ ↦ ⟨x, x, ⟨hxU, rfl⟩, hyx⟩⟩

/-- Semigroup isomorphism `PartialBijection X ≃* PartialBijection Y` induced by an equivalence
`e : X ≃ Y`. -/
def Papers.arxiv_2212_01863.PartialBijection.congr (e : X ≃ Y) :
    PartialBijection X ≃* PartialBijection Y where
  toFun f := ⟨e.symm.toPEquiv.trans (f.toPEquiv.trans e.toPEquiv)⟩
  invFun g := ⟨e.toPEquiv.trans (g.toPEquiv.trans e.symm.toPEquiv)⟩
  left_inv f := PartialBijection.ext <| by
    dsimp only
    calc e.toPEquiv.trans ((e.symm.toPEquiv.trans (f.toPEquiv.trans e.toPEquiv)).trans
            e.symm.toPEquiv)
        = (e.toPEquiv.trans e.symm.toPEquiv).trans
            ((f.toPEquiv.trans e.toPEquiv).trans e.symm.toPEquiv) := by
          simp only [PEquiv.trans_assoc]
      _ = f.toPEquiv := by
          rw [← Equiv.toPEquiv_trans, Equiv.self_trans_symm, Equiv.toPEquiv_refl,
            PEquiv.refl_trans, PEquiv.trans_assoc, ← Equiv.toPEquiv_trans,
            Equiv.self_trans_symm, Equiv.toPEquiv_refl, PEquiv.trans_refl]
  right_inv g := PartialBijection.ext <| by
    dsimp only
    calc e.symm.toPEquiv.trans ((e.toPEquiv.trans (g.toPEquiv.trans e.symm.toPEquiv)).trans
            e.toPEquiv)
        = (e.symm.toPEquiv.trans e.toPEquiv).trans
            ((g.toPEquiv.trans e.symm.toPEquiv).trans e.toPEquiv) := by
          simp only [PEquiv.trans_assoc]
      _ = g.toPEquiv := by
          rw [← Equiv.toPEquiv_trans, Equiv.symm_trans_self, Equiv.toPEquiv_refl,
            PEquiv.refl_trans, PEquiv.trans_assoc, ← Equiv.toPEquiv_trans,
            Equiv.symm_trans_self, Equiv.toPEquiv_refl, PEquiv.trans_refl]
  map_mul' f g := PartialBijection.ext <| by
    dsimp only
    calc e.symm.toPEquiv.trans ((g.toPEquiv.trans f.toPEquiv).trans e.toPEquiv)
        = e.symm.toPEquiv.trans (g.toPEquiv.trans ((PEquiv.refl X).trans
            (f.toPEquiv.trans e.toPEquiv))) := by rw [PEquiv.refl_trans, PEquiv.trans_assoc]
      _ = e.symm.toPEquiv.trans (g.toPEquiv.trans ((e.toPEquiv.trans e.symm.toPEquiv).trans
            (f.toPEquiv.trans e.toPEquiv))) := by
          rw [← Equiv.toPEquiv_trans, Equiv.self_trans_symm, Equiv.toPEquiv_refl]
      _ = (e.symm.toPEquiv.trans (g.toPEquiv.trans e.toPEquiv)).trans
            (e.symm.toPEquiv.trans (f.toPEquiv.trans e.toPEquiv)) := by
          simp only [PEquiv.trans_assoc]

@[simp] lemma Papers.arxiv_2212_01863.PartialBijection.congr_symm (e : X ≃ Y) :
    (PartialBijection.congr e).symm = PartialBijection.congr e.symm := rfl

@[simp] lemma Papers.arxiv_2212_01863.PartialBijection.congr_zero (e : X ≃ Y) :
    PartialBijection.congr e 0 = 0 :=
  PartialBijection.ext (by simp [PartialBijection.congr])

@[simp] lemma Papers.arxiv_2212_01863.PartialBijection.congr_one (e : X ≃ Y) :
    PartialBijection.congr e 1 = 1 :=
  PartialBijection.ext <| by
    simp [PartialBijection.congr, ← Equiv.toPEquiv_trans]

@[simp] lemma Papers.arxiv_2212_01863.PartialBijection.congr_star
    (e : X ≃ Y) (f : PartialBijection X) :
    PartialBijection.congr e (star f) = star (PartialBijection.congr e f) :=
  InverseSemigroup.map_star (PartialBijection.congr e).toMulHom f

@[simp] lemma Papers.arxiv_2212_01863.PartialBijection.congr_partialId
    (e : X ≃ Y) (U : Set X) :
    PartialBijection.congr e (PartialBijection.partialId U) =
      PartialBijection.partialId (e '' U) :=
  PartialBijection.ext_mem_iff fun y₁ y₂ ↦ by
    change y₂ ∈ (e.symm.toPEquiv.trans ((PartialBijection.partialId U).toPEquiv.trans e.toPEquiv))
        y₁ ↔
      y₂ ∈ (PartialBijection.partialId (e '' U)).toPEquiv y₁
    rw [PEquiv.mem_trans, PartialBijection.mem_toPEquiv_partialId_iff]
    simp only [Option.mem_def, Equiv.toPEquiv_apply, Option.some.injEq, Set.mem_image]
    constructor
    · rintro ⟨x, rfl, hx⟩
      rw [PEquiv.trans_eq_some] at hx
      rcases hx with ⟨a, ha, hae⟩
      rw [← Option.mem_def, PartialBijection.mem_toPEquiv_partialId_iff] at ha
      simp only [Equiv.toPEquiv_apply, Option.some.injEq] at hae
      exact ⟨⟨e.symm y₁, ha.1, e.apply_symm_apply y₁⟩,
        hae.symm.trans (ha.2 ▸ e.apply_symm_apply y₁) |>.symm⟩
    · rintro ⟨⟨x, hxU, rfl⟩, rfl⟩
      refine ⟨x, e.symm_apply_apply x, (PEquiv.mem_trans _ _ _ _).mpr ⟨x, ?_, rfl⟩⟩
      exact PartialBijection.mem_toPEquiv_partialId_iff.mpr ⟨hxU, rfl⟩

end PartialBijectionAPI
