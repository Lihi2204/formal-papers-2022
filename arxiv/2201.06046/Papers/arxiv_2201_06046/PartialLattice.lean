module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Chajda and Helmut Länger, "Extensions and congruences of partial lattices",
arXiv:2201.06046 (v1), https://arxiv.org/abs/2201.06046. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Order.Setoid.Basic

/-!
# Partial Lattices and Partially Lattice-Ordered Sets

This module formalizes Section 2 ("Partial lattices") of Ivan Chajda and Helmut Länger,
*Extensions and congruences of partial lattices* (`arXiv:2201.06046v1`), together with the
partial-algebra morphism notions from Section 1 specialized to partial lattices.

A partial lattice $(L, \vee, \wedge)$ is a carrier equipped with partial binary join and meet
operations satisfying strong idempotence, strong commutativity, strong associativity, and two
existential duality implications relating join absorption to meet absorption. Every partial lattice
satisfies weak absorption, upgrades to a total lattice under strong absorption, and carries a
canonical induced partial order under which it forms a partially lattice-ordered set (satisfying
both the lower bound property and the upper bound property). Conversely, every partially
lattice-ordered set defines a partial lattice via nonempty pairwise suprema and infima, and the two
constructions $\mathbb{P}$ and $\mathbb{L}$ are mutually inverse. A six-element bowtie poset
provides a concrete partially ordered set failing the upper bound property.

## Main declarations

* `PartialLattice`: typeclass for partial lattices with partial binary operations `psup` and `pinf`
  valued in `Option L`.
* `PartialLattice.IsTotalSup`, `PartialLattice.IsTotalInf`: predicates asserting everywhere-defined
  partial join or partial meet.
* `PartialLattice.ofLattice`, `PartialLattice.instOrderDual`: canonical partial lattice structure
  associated to a `Lattice` (kept as an explicit `def` to prevent typeclass diamonds) and the
  order-dual `PartialLattice Lᵒᵈ` swapping `psup` and `pinf`.
* `PartialLatticeHom`, `PartialLatticeHom.IsClosed`, `PartialLatticeIso`,
  `PartialLattice.IsPartialSublattice`: homomorphisms, closed homomorphisms, isomorphisms, and weak
  subalgebras (partial sublattices) of partial lattices.
* `PartialLattice.psup_bind_pinf_self`, `PartialLattice.pinf_bind_psup_self`,
  `PartialLattice.toLatticeOfTotal`, `PartialLattice.toLatticeOfStrongAbsorption`: weak absorption
  and the upgrade to a `Lattice` under total operations or strong absorption.
* `Order.pairLowerBounds`, `Order.pairUpperBounds`, `Order.HasLowerBoundProperty`,
  `Order.HasUpperBoundProperty`, `Order.IsPartiallyLatticeOrdered`: pairwise bound sets, lower and
  upper bound properties, and partially lattice-ordered sets.
* `PartialLattice.LeSup`, `PartialLattice.LeInf`, `PartialLattice.instPartialOrder`: the induced
  partial order on a partial lattice.
* `BowtiePoset`, `BowtiePoset.not_isPartiallyLatticeOrdered`: the six-element poset counterexample
  whose upper bound set $U(a, b) = \{c, d, 1\}$ is nonempty without a least element.
* `PartialLattice.instIsPartiallyLatticeOrdered`,
  `Order.IsPartiallyLatticeOrdered.toPartialLattice`,
  `PartialLattice.toPartialLattice_inducedOrder`,
  `Order.IsPartiallyLatticeOrdered.inducedOrder_toPartialLattice`: the bijective correspondence
  between partial lattices and partially lattice-ordered sets ($\mathbb{L}(\mathbb{P}(\mathbf{L}))
  = \mathbf{L}$ and $\mathbb{P}(\mathbb{L}(\mathbf{P})) = \mathbf{P}$).

## Source correspondence

* Section 1 preliminaries (`main.tex` lines 79–96): homomorphisms, closed homomorphisms,
  isomorphisms, and weak subalgebras specialized to `PartialLatticeHom`,
  `PartialLatticeHom.IsClosed`, `PartialLatticeIso`, and `PartialLattice.IsPartialSublattice`.
* Definition 2.1 (, `main.tex` lines 118–131): `PartialLattice` and
  `PartialLattice.IsPartialSublattice`.
* Lemma 2.2 (, `main.tex` lines 135–153): `PartialLattice.psup_bind_pinf_self`,
  `PartialLattice.pinf_bind_psup_self`, `PartialLattice.isTotal_of_strong_absorption`,
  `PartialLattice.toLatticeOfStrongAbsorption`, and
  `PartialLattice.ofLattice_toLatticeOfStrongAbsorption`.
* Pairwise bounds, lower/upper bound properties, and induced order (`main.tex` lines 155–175):
  `Order.pairLowerBounds`, `Order.pairUpperBounds`, `Order.HasLowerBoundProperty`,
  `Order.HasUpperBoundProperty`, `Order.IsPartiallyLatticeOrdered`, `PartialLattice.LeSup`,
  `PartialLattice.LeInf`, `PartialLattice.leSup_iff_leInf`, and
  `PartialLattice.instPartialOrder`.
* Example 2.3 and Figure 1 (`main.tex` lines 176–211): `BowtiePoset`,
  `BowtiePoset.pairUpperBounds_a_b`, `BowtiePoset.nonempty_pairUpperBounds_a_b`,
  `BowtiePoset.not_exists_isLeast_pairUpperBounds_a_b`, and
  `BowtiePoset.not_isPartiallyLatticeOrdered`.
* Theorem 2.4 (`main.tex` lines 215–270): `PartialLattice.instIsPartiallyLatticeOrdered`,
  `Order.IsPartiallyLatticeOrdered.toPartialLattice`,
  `PartialLattice.toPartialLattice_inducedOrder`, and
  `Order.IsPartiallyLatticeOrdered.inducedOrder_toPartialLattice`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_06046

/-! ### Partial lattices, homomorphisms, isomorphisms, and partial sublattices -/

/-- A partial lattice is a carrier `L` equipped with partial binary join (`psup`) and meet (`pinf`)
operations satisfying strong idempotence, strong commutativity, strong associativity, and the two
duality implications `psup x y = some x → pinf x y = some y` and
`pinf x y = some x → psup x y = some y`. -/
class PartialLattice (L : Type*) where
  /-- Partial binary join $x \vee y$, returning `some c` when defined with value `c` and `none`
  otherwise. -/
  psup : L → L → Option L
  /-- Partial binary meet $x \wedge y$, returning `some d` when defined with value `d` and `none`
  otherwise. -/
  pinf : L → L → Option L
  /-- Strong idempotence of the partial join: $x \vee x$ is always defined and equal to $x$. -/
  psup_idem : ∀ x : L, psup x x = some x
  /-- Strong idempotence of the partial meet: $x \wedge x$ is always defined and equal to $x$. -/
  pinf_idem : ∀ x : L, pinf x x = some x
  /-- Strong commutativity of the partial join: $x \vee y \stackrel{s}{\approx} y \vee x$. -/
  psup_comm : ∀ x y : L, psup x y = psup y x
  /-- Strong commutativity of the partial meet: $x \wedge y \stackrel{s}{\approx} y \wedge x$. -/
  pinf_comm : ∀ x y : L, pinf x y = pinf y x
  /-- Strong associativity of the partial join:
  $(x \vee y) \vee z \stackrel{s}{\approx} x \vee (y \vee z)$. -/
  psup_assoc : ∀ x y z : L, (psup x y).bind (psup · z) = (psup y z).bind (psup x ·)
  /-- Strong associativity of the partial meet:
  $(x \wedge y) \wedge z \stackrel{s}{\approx} x \wedge (y \wedge z)$. -/
  pinf_assoc : ∀ x y z : L, (pinf x y).bind (pinf · z) = (pinf y z).bind (pinf x ·)
  /-- Left join-to-meet duality condition: if $x \vee y$ is defined and equal to $x$, then
  $x \wedge y$ is defined and equal to $y$. -/
  pinf_of_psup_eq_left : ∀ {x y : L}, psup x y = some x → pinf x y = some y
  /-- Left meet-to-join duality condition: if $x \wedge y$ is defined and equal to $x$, then
  $x \vee y$ is defined and equal to $y$. -/
  psup_of_pinf_eq_left : ∀ {x y : L}, pinf x y = some x → psup x y = some y

namespace PartialLattice

/-- Two `PartialLattice` structures on the same carrier are equal when their partial joins and
partial meets agree pointwise. -/
@[ext]
theorem ext {L : Type*} {inst₁ inst₂ : PartialLattice L}
    (hpsup : ∀ x y : L, @psup L inst₁ x y = @psup L inst₂ x y)
    (hpinf : ∀ x y : L, @pinf L inst₁ x y = @pinf L inst₂ x y) :
    inst₁ = inst₂ := by
  cases inst₁; cases inst₂; congr
  · funext x y; exact hpsup x y
  · funext x y; exact hpinf x y

section Basic

variable {L : Type*} [PartialLattice L]

/-- The partial join of an element with itself is `some x`. -/
@[simp, grind =]
theorem psup_self (x : L) : psup x x = some x := psup_idem x

/-- The partial meet of an element with itself is `some x`. -/
@[simp, grind =]
theorem pinf_self (x : L) : pinf x x = some x := pinf_idem x

/-- Right join-to-meet duality: if $x \vee y$ is defined and equal to $y$, then $x \wedge y$ is
defined and equal to $x$. -/
theorem pinf_of_psup_eq_right {x y : L} (h : psup x y = some y) : pinf x y = some x := by
  rw [psup_comm] at h; rw [pinf_comm]; exact pinf_of_psup_eq_left h

/-- Right meet-to-join duality: if $x \wedge y$ is defined and equal to $y$, then $x \vee y$ is
defined and equal to $x$. -/
theorem psup_of_pinf_eq_right {x y : L} (h : pinf x y = some y) : psup x y = some x := by
  rw [pinf_comm] at h; rw [psup_comm]; exact psup_of_pinf_eq_left h

/-- If $x \vee y = c$, then $x \vee c = c$. -/
theorem psup_left_of_psup_eq_some {x y c : L} (h : psup x y = some c) : psup x c = some c := by
  have hassoc := psup_assoc x x y
  rw [psup_self, h] at hassoc
  exact hassoc.symm.trans h

/-- If $x \vee y = c$, then $y \vee c = c$. -/
theorem psup_right_of_psup_eq_some {x y c : L} (h : psup x y = some c) : psup y c = some c :=
  psup_left_of_psup_eq_some ((psup_comm y x).trans h)

/-- If $x \wedge y = c$, then $x \wedge c = c$. -/
theorem pinf_left_of_pinf_eq_some {x y c : L} (h : pinf x y = some c) : pinf x c = some c := by
  have hassoc := pinf_assoc x x y
  rw [pinf_self, h] at hassoc
  exact hassoc.symm.trans h

/-- If $x \wedge y = c$, then $y \wedge c = c$. -/
theorem pinf_right_of_pinf_eq_some {x y c : L} (h : pinf x y = some c) : pinf y c = some c :=
  pinf_left_of_pinf_eq_some ((pinf_comm y x).trans h)

end Basic

section TotalPredicates

/-- Predicate asserting that the partial join on `L` is defined for all pairs of elements. -/
def IsTotalSup (L : Type*) [PartialLattice L] : Prop := ∀ x y : L, (psup x y).isSome

/-- Definitional unfolding of `PartialLattice.IsTotalSup`. -/
theorem isTotalSup_def (L : Type*) [PartialLattice L] :
    IsTotalSup L = ∀ x y : L, (psup x y).isSome := rfl

/-- Characterization of `PartialLattice.IsTotalSup` in terms of pointwise definedness of `psup`. -/
@[simp, grind =]
theorem isTotalSup_iff {L : Type*} [PartialLattice L] :
    IsTotalSup L ↔ ∀ x y : L, (psup x y).isSome := Iff.rfl

/-- Predicate asserting that the partial meet on `L` is defined for all pairs of elements. -/
def IsTotalInf (L : Type*) [PartialLattice L] : Prop := ∀ x y : L, (pinf x y).isSome

/-- Definitional unfolding of `PartialLattice.IsTotalInf`. -/
theorem isTotalInf_def (L : Type*) [PartialLattice L] :
    IsTotalInf L = ∀ x y : L, (pinf x y).isSome := rfl

/-- Characterization of `PartialLattice.IsTotalInf` in terms of pointwise definedness of `pinf`. -/
@[simp, grind =]
theorem isTotalInf_iff {L : Type*} [PartialLattice L] :
    IsTotalInf L ↔ ∀ x y : L, (pinf x y).isSome := Iff.rfl

end TotalPredicates

section OfLattice

/-- View a total `Lattice` as a `PartialLattice` with everywhere-defined join `some (x ⊔ y)` and
meet `some (x ⊓ y)`. Kept as an explicit constructor rather than a global instance to avoid
typeclass diamonds on induced orders. -/
@[instance_reducible]
def ofLattice (L : Type*) [Lattice L] : PartialLattice L where
  psup x y := some (x ⊔ y)
  pinf x y := some (x ⊓ y)
  psup_idem x := congrArg some (sup_idem x)
  pinf_idem x := congrArg some (inf_idem x)
  psup_comm x y := congrArg some (sup_comm x y)
  pinf_comm x y := congrArg some (inf_comm x y)
  psup_assoc x y z := congrArg some (sup_assoc x y z)
  pinf_assoc x y z := congrArg some (inf_assoc x y z)
  pinf_of_psup_eq_left h := by
    injection h with hxy; exact congrArg some (inf_eq_right.mpr (sup_eq_left.mp hxy))
  psup_of_pinf_eq_left h := by
    injection h with hxy; exact congrArg some (sup_eq_right.mpr (inf_eq_left.mp hxy))

/-- Evaluating `psup` in `PartialLattice.ofLattice L` yields `some (x ⊔ y)`. -/
@[simp, grind =]
theorem psup_ofLattice {L : Type*} [Lattice L] (x y : L) :
    @psup L (ofLattice L) x y = some (x ⊔ y) := rfl

/-- Evaluating `pinf` in `PartialLattice.ofLattice L` yields `some (x ⊓ y)`. -/
@[simp, grind =]
theorem pinf_ofLattice {L : Type*} [Lattice L] (x y : L) :
    @pinf L (ofLattice L) x y = some (x ⊓ y) := rfl

/-- The partial join of `PartialLattice.ofLattice L` is total. -/
theorem isTotalSup_ofLattice (L : Type*) [Lattice L] : @IsTotalSup L (ofLattice L) :=
  fun _ _ ↦ rfl

/-- The partial meet of `PartialLattice.ofLattice L` is total. -/
theorem isTotalInf_ofLattice (L : Type*) [Lattice L] : @IsTotalInf L (ofLattice L) :=
  fun _ _ ↦ rfl

end OfLattice

section OrderDual

private lemma option_bind_map_eq {α β γ : Type*} (o : Option α) (f : α → Option β) (g : β → γ) :
    (o.bind fun a ↦ (f a).map g) = (o.bind f).map g := by
  cases o <;> rfl

/-- Order-dual partial lattice structure on `Lᵒᵈ`, swapping partial join and partial meet via
`OrderDual.toDual` and `OrderDual.ofDual`. -/
instance instOrderDual {L : Type*} [PartialLattice L] : PartialLattice Lᵒᵈ where
  psup x y := (pinf (OrderDual.ofDual x) (OrderDual.ofDual y)).map OrderDual.toDual
  pinf x y := (psup (OrderDual.ofDual x) (OrderDual.ofDual y)).map OrderDual.toDual
  psup_idem x := by simp
  pinf_idem x := by simp
  psup_comm x y := congrArg (Option.map OrderDual.toDual)
    (pinf_comm (OrderDual.ofDual x) (OrderDual.ofDual y))
  pinf_comm x y := congrArg (Option.map OrderDual.toDual)
    (psup_comm (OrderDual.ofDual x) (OrderDual.ofDual y))
  psup_assoc x y z := by
    simp only [Option.bind_map, Function.comp_def, OrderDual.ofDual_toDual, option_bind_map_eq,
      pinf_assoc]
  pinf_assoc x y z := by
    simp only [Option.bind_map, Function.comp_def, OrderDual.ofDual_toDual, option_bind_map_eq,
      psup_assoc]
  pinf_of_psup_eq_left {x y} h := by
    rw [Option.map_eq_some_iff] at h ⊢
    rcases h with ⟨w, hw, rfl⟩
    exact ⟨OrderDual.ofDual y, psup_of_pinf_eq_left hw, OrderDual.toDual_ofDual y⟩
  psup_of_pinf_eq_left {x y} h := by
    rw [Option.map_eq_some_iff] at h ⊢
    rcases h with ⟨w, hw, rfl⟩
    exact ⟨OrderDual.ofDual y, pinf_of_psup_eq_left hw, OrderDual.toDual_ofDual y⟩

/-- On `Lᵒᵈ`, the partial join of `toDual x` and `toDual y` maps the partial meet of `x` and `y`. -/
@[simp, grind =]
theorem psup_toDual {L : Type*} [PartialLattice L] (x y : L) :
    psup (OrderDual.toDual x) (OrderDual.toDual y) = (pinf x y).map OrderDual.toDual := rfl

/-- On `Lᵒᵈ`, the partial meet of `toDual x` and `toDual y` maps the partial join of `x` and `y`. -/
@[simp, grind =]
theorem pinf_toDual {L : Type*} [PartialLattice L] (x y : L) :
    pinf (OrderDual.toDual x) (OrderDual.toDual y) = (psup x y).map OrderDual.toDual := rfl

end OrderDual

end PartialLattice

/-- A homomorphism of partial lattices from `L₁` to `L₂`: a map preserving all existing partial
joins and partial meets. -/
structure PartialLatticeHom (L₁ L₂ : Type*) [PartialLattice L₁] [PartialLattice L₂] where
  /-- The underlying function of a partial lattice homomorphism. -/
  toFun : L₁ → L₂
  /-- Whenever $a \vee b = c$ in `L₁`, $h(a) \vee h(b) = h(c)$ in `L₂`. -/
  map_psup' : ∀ {a b c : L₁}, PartialLattice.psup a b = some c →
    PartialLattice.psup (toFun a) (toFun b) = some (toFun c)
  /-- Whenever $a \wedge b = d$ in `L₁`, $h(a) \wedge h(b) = h(d)$ in `L₂`. -/
  map_pinf' : ∀ {a b d : L₁}, PartialLattice.pinf a b = some d →
    PartialLattice.pinf (toFun a) (toFun b) = some (toFun d)

namespace PartialLatticeHom

section Basic

variable {L₁ L₂ L₃ L₄ : Type*} [PartialLattice L₁] [PartialLattice L₂]
  [PartialLattice L₃] [PartialLattice L₄]

/-- `FunLike` instance coercing a `PartialLatticeHom` to its underlying function. -/
instance instFunLike : FunLike (PartialLatticeHom L₁ L₂) L₁ L₂ where
  coe h := h.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Coercing `toFun` equals function coercion on `PartialLatticeHom`. -/
@[simp, grind =]
theorem toFun_eq_coe (h : PartialLatticeHom L₁ L₂) : h.toFun = h := rfl

/-- Applying a constructed `PartialLatticeHom` evaluates its underlying function. -/
@[simp, grind =]
theorem coe_mk (f : L₁ → L₂) (hpsup hpinf) : ⇑(mk f hpsup hpinf) = f := rfl

/-- Two partial lattice homomorphisms are equal iff they agree pointwise. -/
@[ext]
theorem ext {h₁ h₂ : PartialLatticeHom L₁ L₂} (H : ∀ x, h₁ x = h₂ x) : h₁ = h₂ :=
  DFunLike.ext h₁ h₂ H

/-- A partial lattice homomorphism preserves defined partial joins. -/
theorem map_psup (h : PartialLatticeHom L₁ L₂) {a b c : L₁}
    (hab : PartialLattice.psup a b = some c) :
    PartialLattice.psup (h a) (h b) = some (h c) := h.map_psup' hab

/-- A partial lattice homomorphism preserves defined partial meets. -/
theorem map_pinf (h : PartialLatticeHom L₁ L₂) {a b d : L₁}
    (hab : PartialLattice.pinf a b = some d) :
    PartialLattice.pinf (h a) (h b) = some (h d) := h.map_pinf' hab

/-- If $a \vee b$ is defined in the domain of a partial lattice homomorphism `h`, then
$h(a) \vee h(b)$ is defined in the codomain. -/
theorem isSome_psup_map (h : PartialLatticeHom L₁ L₂) {a b : L₁}
    (hab : (PartialLattice.psup a b).isSome) :
    (PartialLattice.psup (h a) (h b)).isSome := by
  rcases Option.isSome_iff_exists.mp hab with ⟨c, hc⟩
  rw [h.map_psup hc]; rfl

/-- If $a \wedge b$ is defined in the domain of a partial lattice homomorphism `h`, then
$h(a) \wedge h(b)$ is defined in the codomain. -/
theorem isSome_pinf_map (h : PartialLatticeHom L₁ L₂) {a b : L₁}
    (hab : (PartialLattice.pinf a b).isSome) :
    (PartialLattice.pinf (h a) (h b)).isSome := by
  rcases Option.isSome_iff_exists.mp hab with ⟨d, hd⟩
  rw [h.map_pinf hd]; rfl

/-- The identity homomorphism on a partial lattice `L`. -/
protected def id (L : Type*) [PartialLattice L] : PartialLatticeHom L L where
  toFun := _root_.id
  map_psup' h := h
  map_pinf' h := h

/-- Coercion of `PartialLatticeHom.id L` is the identity map. -/
@[simp]
theorem coe_id : ⇑(PartialLatticeHom.id L₁) = _root_.id := rfl

/-- Pointwise evaluation of `PartialLatticeHom.id`. -/
@[simp, grind =]
theorem id_apply (x : L₁) : PartialLatticeHom.id L₁ x = x := rfl

/-- Composition of partial lattice homomorphisms. -/
def comp (g : PartialLatticeHom L₂ L₃) (f : PartialLatticeHom L₁ L₂) : PartialLatticeHom L₁ L₃ where
  toFun := g ∘ f
  map_psup' hab := g.map_psup (f.map_psup hab)
  map_pinf' hab := g.map_pinf (f.map_pinf hab)

/-- Coercion of a composite `PartialLatticeHom` is function composition. -/
@[simp]
theorem coe_comp (g : PartialLatticeHom L₂ L₃) (f : PartialLatticeHom L₁ L₂) :
    ⇑(g.comp f) = g ∘ f := rfl

/-- Pointwise evaluation of `PartialLatticeHom.comp`. -/
@[simp, grind =]
theorem comp_apply (g : PartialLatticeHom L₂ L₃) (f : PartialLatticeHom L₁ L₂) (x : L₁) :
    g.comp f x = g (f x) := rfl

/-- Associativity of composition of partial lattice homomorphisms. -/
@[simp]
theorem comp_assoc (h : PartialLatticeHom L₃ L₄) (g : PartialLatticeHom L₂ L₃)
    (f : PartialLatticeHom L₁ L₂) : (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Right identity law for composition of partial lattice homomorphisms. -/
@[simp]
theorem comp_id (f : PartialLatticeHom L₁ L₂) : f.comp (PartialLatticeHom.id L₁) = f := rfl

/-- Left identity law for composition of partial lattice homomorphisms. -/
@[simp]
theorem id_comp (f : PartialLatticeHom L₁ L₂) : (PartialLatticeHom.id L₂).comp f = f := rfl

/-- The kernel equivalence relation $\ker h = \{(x, y) \in L_1^2 \mid h(x) = h(y)\}$ of a partial
lattice homomorphism as a `Setoid`. -/
@[instance_reducible]
def kerSetoid (h : PartialLatticeHom L₁ L₂) : Setoid L₁ := Setoid.ker h

/-- Definitional unfolding of `PartialLatticeHom.kerSetoid`. -/
theorem kerSetoid_def (h : PartialLatticeHom L₁ L₂) : h.kerSetoid = Setoid.ker h := rfl

/-- Two elements are related by `h.kerSetoid` iff `h` maps them to the same element. -/
theorem kerSetoid_rel_iff (h : PartialLatticeHom L₁ L₂) {x y : L₁} :
    h.kerSetoid x y ↔ h x = h y := Iff.rfl

/-- A partial lattice homomorphism `h` is closed if definedness of $h(a) \vee h(b)$ implies
definedness of $a \vee b$, and definedness of $h(a) \wedge h(b)$ implies definedness of
$a \wedge b$. -/
def IsClosed (h : PartialLatticeHom L₁ L₂) : Prop :=
  (∀ a b : L₁, (PartialLattice.psup (h a) (h b)).isSome → (PartialLattice.psup a b).isSome) ∧
    (∀ a b : L₁, (PartialLattice.pinf (h a) (h b)).isSome → (PartialLattice.pinf a b).isSome)

/-- Definitional unfolding of `PartialLatticeHom.IsClosed`. -/
theorem isClosed_def (h : PartialLatticeHom L₁ L₂) :
    h.IsClosed =
      ((∀ a b : L₁, (PartialLattice.psup (h a) (h b)).isSome → (PartialLattice.psup a b).isSome) ∧
        (∀ a b : L₁, (PartialLattice.pinf (h a) (h b)).isSome →
          (PartialLattice.pinf a b).isSome)) := rfl

/-- Characterization of a closed partial lattice homomorphism. -/
@[simp, grind =]
theorem isClosed_iff (h : PartialLatticeHom L₁ L₂) :
    h.IsClosed ↔
      (∀ a b : L₁, (PartialLattice.psup (h a) (h b)).isSome → (PartialLattice.psup a b).isSome) ∧
        (∀ a b : L₁, (PartialLattice.pinf (h a) (h b)).isSome →
          (PartialLattice.pinf a b).isSome) := Iff.rfl

/-- A closed partial lattice homomorphism commutes strongly with `psup` via `Option.map`. -/
theorem IsClosed.psup_apply {h : PartialLatticeHom L₁ L₂} (hh : h.IsClosed) (a b : L₁) :
    PartialLattice.psup (h a) (h b) = (PartialLattice.psup a b).map h := by
  cases hab : PartialLattice.psup a b with
  | none =>
    cases hmap : PartialLattice.psup (h a) (h b) with
    | none => rfl
    | some w =>
      have hisSome : (PartialLattice.psup a b).isSome := hh.1 a b (by simp [hmap])
      simp [hab] at hisSome
  | some c => exact h.map_psup hab

/-- A closed partial lattice homomorphism commutes strongly with `pinf` via `Option.map`. -/
theorem IsClosed.pinf_apply {h : PartialLatticeHom L₁ L₂} (hh : h.IsClosed) (a b : L₁) :
    PartialLattice.pinf (h a) (h b) = (PartialLattice.pinf a b).map h := by
  cases hab : PartialLattice.pinf a b with
  | none =>
    cases hmap : PartialLattice.pinf (h a) (h b) with
    | none => rfl
    | some w =>
      have hisSome : (PartialLattice.pinf a b).isSome := hh.2 a b (by simp [hmap])
      simp [hab] at hisSome
  | some d => exact h.map_pinf hab

/-- The identity partial lattice homomorphism is closed. -/
theorem isClosed_id : (PartialLatticeHom.id L₁).IsClosed := ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩

/-- Composition of closed partial lattice homomorphisms is closed. -/
theorem IsClosed.comp {g : PartialLatticeHom L₂ L₃} {f : PartialLatticeHom L₁ L₂}
    (hg : g.IsClosed) (hf : f.IsClosed) : (g.comp f).IsClosed :=
  ⟨fun a b h ↦ hf.1 a b (hg.1 (f a) (f b) h), fun a b h ↦ hf.2 a b (hg.2 (f a) (f b) h)⟩

end Basic

end PartialLatticeHom

/-- An isomorphism of partial lattices between `L₁` and `L₂`: a bijection that strongly preserves
partial joins and partial meets. -/
structure PartialLatticeIso (L₁ L₂ : Type*) [PartialLattice L₁] [PartialLattice L₂] extends
    L₁ ≃ L₂ where
  /-- Strong preservation of partial joins across the equivalence. -/
  map_psup' : ∀ a b : L₁, PartialLattice.psup (toFun a) (toFun b) =
    (PartialLattice.psup a b).map toFun
  /-- Strong preservation of partial meets across the equivalence. -/
  map_pinf' : ∀ a b : L₁, PartialLattice.pinf (toFun a) (toFun b) =
    (PartialLattice.pinf a b).map toFun

/-- The underlying equivalence of a `PartialLatticeIso`. -/
add_decl_doc PartialLatticeIso.toEquiv

namespace PartialLatticeIso

section Basic

variable {L₁ L₂ L₃ : Type*} [PartialLattice L₁] [PartialLattice L₂] [PartialLattice L₃]

/-- `EquivLike` instance on `PartialLatticeIso L₁ L₂`, providing coercion to functions and
bijection lemmas. -/
instance instEquivLike : EquivLike (PartialLatticeIso L₁ L₂) L₁ L₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by
    cases e₁; cases e₂; congr; exact EquivLike.coe_injective' _ _ h₁ h₂

/-- Coercing `e.toEquiv` as an equivalence agrees with `EquivLike` coercion. -/
@[simp]
theorem toEquiv_eq_coe (e : PartialLatticeIso L₁ L₂) : e.toEquiv = e := rfl

/-- Applying a constructed `PartialLatticeIso` evaluates its underlying equivalence. -/
@[simp, grind =]
theorem coe_mk (e : L₁ ≃ L₂) (hpsup hpinf) : ⇑(mk e hpsup hpinf) = e := rfl

/-- Two partial lattice isomorphisms are equal iff they agree pointwise. -/
@[ext]
theorem ext {e₁ e₂ : PartialLatticeIso L₁ L₂} (H : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ H

/-- A partial lattice isomorphism strongly preserves `psup`. -/
@[simp, grind =]
theorem map_psup (e : PartialLatticeIso L₁ L₂) (a b : L₁) :
    PartialLattice.psup (e a) (e b) = (PartialLattice.psup a b).map e := e.map_psup' a b

/-- A partial lattice isomorphism strongly preserves `pinf`. -/
@[simp, grind =]
theorem map_pinf (e : PartialLatticeIso L₁ L₂) (a b : L₁) :
    PartialLattice.pinf (e a) (e b) = (PartialLattice.pinf a b).map e := e.map_pinf' a b

/-- Forgetful conversion from a `PartialLatticeIso` to a `PartialLatticeHom`. -/
def toPartialLatticeHom (e : PartialLatticeIso L₁ L₂) : PartialLatticeHom L₁ L₂ where
  toFun := e
  map_psup' hab := by simp [hab]
  map_pinf' hab := by simp [hab]

/-- Coercion of `e.toPartialLatticeHom` agrees with `e`. -/
@[simp]
theorem coe_toPartialLatticeHom (e : PartialLatticeIso L₁ L₂) : ⇑e.toPartialLatticeHom = e := rfl

/-- Pointwise evaluation of `e.toPartialLatticeHom`. -/
@[simp, grind =]
theorem toPartialLatticeHom_apply (e : PartialLatticeIso L₁ L₂) (x : L₁) :
    e.toPartialLatticeHom x = e x := rfl

/-- Every partial lattice isomorphism is a closed homomorphism. -/
theorem isClosed_toPartialLatticeHom (e : PartialLatticeIso L₁ L₂) :
    e.toPartialLatticeHom.IsClosed := by
  refine ⟨fun a b h ↦ ?_, fun a b h ↦ ?_⟩ <;> simpa using h

/-- Identity partial lattice isomorphism on `L`. -/
def refl (L : Type*) [PartialLattice L] : PartialLatticeIso L L where
  toEquiv := Equiv.refl L
  map_psup' a b := by simp
  map_pinf' a b := by simp

/-- Pointwise evaluation of `PartialLatticeIso.refl`. -/
@[simp, grind =]
theorem refl_apply (x : L₁) : refl L₁ x = x := rfl

/-- Inverse of a partial lattice isomorphism. -/
def symm (e : PartialLatticeIso L₁ L₂) : PartialLatticeIso L₂ L₁ where
  toEquiv := e.toEquiv.symm
  map_psup' a b := by
    have h := congrArg (Option.map e.toEquiv.symm)
      (e.map_psup (e.toEquiv.symm a) (e.toEquiv.symm b))
    simpa [Option.map_map, Function.comp_def] using h.symm
  map_pinf' a b := by
    have h := congrArg (Option.map e.toEquiv.symm)
      (e.map_pinf (e.toEquiv.symm a) (e.toEquiv.symm b))
    simpa [Option.map_map, Function.comp_def] using h.symm

/-- Applying `e.symm` to `e x` recovers `x`. -/
@[simp, grind =]
theorem symm_apply_apply (e : PartialLatticeIso L₁ L₂) (x : L₁) : e.symm (e x) = x :=
  e.toEquiv.symm_apply_apply x

/-- Applying `e` to `e.symm y` recovers `y`. -/
@[simp, grind =]
theorem apply_symm_apply (e : PartialLatticeIso L₁ L₂) (y : L₂) : e (e.symm y) = y :=
  e.toEquiv.apply_symm_apply y

/-- Double inverse of a `PartialLatticeIso` is the original isomorphism. -/
@[simp, grind =]
theorem symm_symm (e : PartialLatticeIso L₁ L₂) : e.symm.symm = e := rfl

/-- Transitive composition of partial lattice isomorphisms. -/
def trans (e₁ : PartialLatticeIso L₁ L₂) (e₂ : PartialLatticeIso L₂ L₃) :
    PartialLatticeIso L₁ L₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_psup' a b := by simp [Option.map_map, Function.comp_def]
  map_pinf' a b := by simp [Option.map_map, Function.comp_def]

/-- Pointwise evaluation of `PartialLatticeIso.trans`. -/
@[simp, grind =]
theorem trans_apply (e₁ : PartialLatticeIso L₁ L₂) (e₂ : PartialLatticeIso L₂ L₃) (x : L₁) :
    e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- Construct a `PartialLatticeIso` from a bijective closed `PartialLatticeHom`. -/
noncomputable def ofBijectiveClosed (h : PartialLatticeHom L₁ L₂)
    (hbij : Function.Bijective h) (hcl : h.IsClosed) : PartialLatticeIso L₁ L₂ where
  toEquiv := Equiv.ofBijective h hbij
  map_psup' a b := hcl.psup_apply a b
  map_pinf' a b := hcl.pinf_apply a b

/-- Pointwise evaluation of `PartialLatticeIso.ofBijectiveClosed`. -/
@[simp, grind =]
theorem ofBijectiveClosed_apply (h : PartialLatticeHom L₁ L₂)
    (hbij : Function.Bijective h) (hcl : h.IsClosed) (x : L₁) :
    ofBijectiveClosed h hbij hcl x = h x := rfl

end Basic

end PartialLatticeIso

namespace PartialLattice

section Sublattice

/-- A subset `S : Set L` equipped with a `PartialLattice S` structure is a partial sublattice
(weak subalgebra) of `L` if every partial join or partial meet defined in `S` is also defined in
`L` with the same underlying value. -/
def IsPartialSublattice {L : Type*} [PartialLattice L] (S : Set L) [PartialLattice S] : Prop :=
  (∀ {x y z : S}, psup x y = some z → psup (x : L) y = some z.1) ∧
    (∀ {x y z : S}, pinf x y = some z → pinf (x : L) y = some z.1)

/-- Definitional unfolding of `PartialLattice.IsPartialSublattice`. -/
theorem isPartialSublattice_def {L : Type*} [PartialLattice L] (S : Set L) [PartialLattice S] :
    IsPartialSublattice S =
      ((∀ {x y z : S}, psup x y = some z → psup (x : L) y = some z.1) ∧
        (∀ {x y z : S}, pinf x y = some z → pinf (x : L) y = some z.1)) := rfl

/-- Characterization of `PartialLattice.IsPartialSublattice`. -/
@[simp, grind =]
theorem isPartialSublattice_iff {L : Type*} [PartialLattice L] (S : Set L) [PartialLattice S] :
    IsPartialSublattice S ↔
      (∀ {x y z : S}, psup x y = some z → psup (x : L) y = some z.1) ∧
        (∀ {x y z : S}, pinf x y = some z → pinf (x : L) y = some z.1) := Iff.rfl

/-- A `PartialLattice` structure on `S : Set L` makes `S` a partial sublattice of `L` if and only
if the subtype inclusion `Subtype.val : S → L` is a `PartialLatticeHom`. -/
theorem isPartialSublattice_iff_exists_hom {L : Type*} [PartialLattice L] (S : Set L)
    [PartialLattice S] :
    IsPartialSublattice S ↔ ∃ h : PartialLatticeHom S L, (h : S → L) = Subtype.val := by
  refine ⟨fun ⟨hsup, hinf⟩ ↦ ⟨⟨Subtype.val, hsup, hinf⟩, rfl⟩, ?_⟩
  rintro ⟨h, hh⟩
  have happ : ∀ s : S, h s = s.1 := congrFun hh
  exact ⟨fun hab ↦ by simpa only [happ] using h.map_psup hab,
    fun hab ↦ by simpa only [happ] using h.map_pinf hab⟩

end Sublattice

/-! ### Weak absorption, induced partial order, and total lattice upgrade -/

section WeakAbsorption

variable {L : Type*} [PartialLattice L]

/-- Weak absorption law $(x \vee y) \wedge x \stackrel{w}{\approx} x$: whenever $(x \vee y)
\wedge x$ is defined with value $z$, we have $z = x$. -/
theorem psup_bind_pinf_self (x y : L) {z : L} (h : (psup x y).bind (pinf · x) = some z) :
    z = x := by
  rcases Option.bind_eq_some_iff.mp h with ⟨u, hxy, hux⟩
  have hux_sup : psup u x = some u := (psup_comm u x).trans (psup_left_of_psup_eq_some hxy)
  exact Option.some.inj (hux.symm.trans (pinf_of_psup_eq_left hux_sup))

/-- Dual weak absorption law $(x \wedge y) \vee x \stackrel{w}{\approx} x$: whenever $(x \wedge y)
\vee x$ is defined with value $z$, we have $z = x$. -/
theorem pinf_bind_psup_self (x y : L) {z : L} (h : (pinf x y).bind (psup · x) = some z) :
    z = x := by
  rcases Option.bind_eq_some_iff.mp h with ⟨u, hxy, hux⟩
  have hux_inf : pinf u x = some u := (pinf_comm u x).trans (pinf_left_of_pinf_eq_some hxy)
  exact Option.some.inj (hux.symm.trans (psup_of_pinf_eq_left hux_inf))

end WeakAbsorption

section InducedOrder

/-- Join-induced binary relation $x \le_\vee y$ on a partial lattice, holding iff $x \vee y$ is
defined and equal to $y$. -/
def LeSup {L : Type*} [PartialLattice L] (x y : L) : Prop := psup x y = some y

/-- Definitional unfolding of `PartialLattice.LeSup`. -/
theorem leSup_def {L : Type*} [PartialLattice L] (x y : L) :
    LeSup x y = (psup x y = some y) := rfl

/-- Characterization of `PartialLattice.LeSup`. -/
@[simp, grind =]
theorem leSup_iff {L : Type*} [PartialLattice L] {x y : L} :
    LeSup x y ↔ psup x y = some y := Iff.rfl

/-- Meet-induced binary relation $x \le_\wedge y$ on a partial lattice, holding iff $x \wedge y$ is
defined and equal to $x$. -/
def LeInf {L : Type*} [PartialLattice L] (x y : L) : Prop := pinf x y = some x

/-- Definitional unfolding of `PartialLattice.LeInf`. -/
theorem leInf_def {L : Type*} [PartialLattice L] (x y : L) :
    LeInf x y = (pinf x y = some x) := rfl

/-- Characterization of `PartialLattice.LeInf`. -/
@[simp, grind =]
theorem leInf_iff {L : Type*} [PartialLattice L] {x y : L} :
    LeInf x y ↔ pinf x y = some x := Iff.rfl

/-- By the partial-lattice duality conditions, the join-induced relation $x \le_\vee y$ and the
meet-induced relation $x \le_\wedge y$ coincide. -/
theorem leSup_iff_leInf {L : Type*} [PartialLattice L] {x y : L} :
    LeSup x y ↔ LeInf x y := ⟨pinf_of_psup_eq_right, psup_of_pinf_eq_left⟩

/-- Canonical partial order induced by a `PartialLattice`, given by $x \le y \iff x \vee y = y$
(equivalently $x \wedge y = x$). -/
instance instPartialOrder {L : Type*} [PartialLattice L] : PartialOrder L where
  le := LeSup
  le_refl a := psup_self a
  le_trans a b c hab hbc := by
    change psup a b = some b at hab
    change psup b c = some c at hbc
    have hassoc := psup_assoc a b c
    rw [hab, hbc] at hassoc
    exact hassoc.symm.trans hbc
  le_antisymm a b hab hba := by
    change psup a b = some b at hab
    change psup b a = some a at hba
    exact Option.some.inj (hba.symm.trans ((psup_comm b a).trans hab))

/-- In the induced partial order of a partial lattice, $x \le y$ holds iff $x \vee y = y$. -/
theorem le_iff_psup {L : Type*} [PartialLattice L] {x y : L} :
    x ≤ y ↔ psup x y = some y := Iff.rfl

/-- In the induced partial order of a partial lattice, $x \le y$ holds iff $x \wedge y = x$. -/
theorem le_iff_pinf {L : Type*} [PartialLattice L] {x y : L} :
    x ≤ y ↔ pinf x y = some x := leSup_iff_leInf

/-- The partial order induced by `PartialLattice.ofLattice L` equals the original partial order of
`Lattice L`. -/
theorem instPartialOrder_ofLattice {L : Type*} [inst : Lattice L] :
    (@PartialLattice.instPartialOrder L (PartialLattice.ofLattice L)) = inst.toPartialOrder :=
  PartialOrder.ext fun x y ↦ by change some (x ⊔ y) = some y ↔ x ≤ y; simp

end InducedOrder

section StrongAbsorption

variable {L : Type*} [PartialLattice L]

/-- Construct a `Lattice` on `L` from a `PartialLattice L` whose partial join and partial meet are
everywhere defined, sharing the exact same `PartialOrder` instance `PartialLattice.instPartialOrder`
to avoid order diamonds. -/
@[instance_reducible]
def toLatticeOfTotal (hsup : IsTotalSup L) (hinf : IsTotalInf L) : Lattice L where
  toPartialOrder := instPartialOrder
  sup x y := (psup x y).get (hsup x y)
  le_sup_left x y := le_iff_psup.mpr (psup_left_of_psup_eq_some (Option.some_get (hsup x y)).symm)
  le_sup_right x y := le_iff_psup.mpr (psup_right_of_psup_eq_some (Option.some_get (hsup x y)).symm)
  sup_le x y z hxz hyz := by
    rw [le_iff_psup] at hxz hyz ⊢
    have hget : psup x y = some ((psup x y).get (hsup x y)) := (Option.some_get (hsup x y)).symm
    have hassoc := psup_assoc x y z
    rw [hget, hyz] at hassoc
    exact hassoc.trans hxz
  inf x y := (pinf x y).get (hinf x y)
  inf_le_left x y := by
    rw [le_iff_pinf, pinf_comm]
    exact pinf_left_of_pinf_eq_some (Option.some_get (hinf x y)).symm
  inf_le_right x y := by
    rw [le_iff_pinf, pinf_comm]
    exact pinf_right_of_pinf_eq_some (Option.some_get (hinf x y)).symm
  le_inf x y z hxy hxz := by
    rw [le_iff_pinf] at hxy hxz ⊢
    have hget : pinf y z = some ((pinf y z).get (hinf y z)) := (Option.some_get (hinf y z)).symm
    have hassoc := pinf_assoc x y z
    rw [hxy, hget] at hassoc
    exact hassoc.symm.trans hxz

/-- Under total operations, `psup x y` equals `some (x ⊔ y)` for the lattice
`PartialLattice.toLatticeOfTotal hsup hinf`. -/
theorem psup_eq_some_toLatticeOfTotal (hsup : IsTotalSup L) (hinf : IsTotalInf L) (x y : L) :
    psup x y = some (@Max.max L (toLatticeOfTotal hsup hinf).toMax x y) :=
  (Option.some_get (hsup x y)).symm

/-- Under total operations, `pinf x y` equals `some (x ⊓ y)` for the lattice
`PartialLattice.toLatticeOfTotal hsup hinf`. -/
theorem pinf_eq_some_toLatticeOfTotal (hsup : IsTotalSup L) (hinf : IsTotalInf L) (x y : L) :
    pinf x y = some (@Min.min L (toLatticeOfTotal hsup hinf).toMin x y) :=
  (Option.some_get (hinf x y)).symm

/-- Viewing `PartialLattice.toLatticeOfTotal hsup hinf` back as a `PartialLattice` recovers the
original partial lattice structure. -/
theorem ofLattice_toLatticeOfTotal (hsup : IsTotalSup L) (hinf : IsTotalInf L) :
    @PartialLattice.ofLattice L (toLatticeOfTotal hsup hinf) = ‹PartialLattice L› :=
  PartialLattice.ext (fun x y ↦ (psup_eq_some_toLatticeOfTotal hsup hinf x y).symm)
    (fun x y ↦ (pinf_eq_some_toLatticeOfTotal hsup hinf x y).symm)

/-- Strong absorption $(x \vee y) \wedge x \stackrel{s}{\approx} x$ and $(x \wedge y) \vee x
\stackrel{s}{\approx} x$ implies that both `psup` and `pinf` are total operations on `L`. -/
theorem isTotal_of_strong_absorption
    (hsup : ∀ x y : L, (psup x y).bind (pinf · x) = some x)
    (hinf : ∀ x y : L, (pinf x y).bind (psup · x) = some x) :
    IsTotalSup L ∧ IsTotalInf L := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rcases Option.bind_eq_some_iff.mp (hsup x y) with ⟨u, hu, _⟩; rw [hu]; rfl
  · rcases Option.bind_eq_some_iff.mp (hinf x y) with ⟨u, hu, _⟩; rw [hu]; rfl

/-- Upgrade a `PartialLattice L` satisfying both strong absorption identities
$(x \vee y) \wedge x \stackrel{s}{\approx} x$ and $(x \wedge y) \vee x \stackrel{s}{\approx} x$ to
a total `Lattice L`. -/
@[instance_reducible]
def toLatticeOfStrongAbsorption
    (hsup : ∀ x y : L, (psup x y).bind (pinf · x) = some x)
    (hinf : ∀ x y : L, (pinf x y).bind (psup · x) = some x) : Lattice L :=
  toLatticeOfTotal (isTotal_of_strong_absorption hsup hinf).1
    (isTotal_of_strong_absorption hsup hinf).2

/-- Under strong absorption, `psup x y` equals `some (x ⊔ y)` in
`PartialLattice.toLatticeOfStrongAbsorption hsup hinf`. -/
theorem psup_eq_some_toLatticeOfStrongAbsorption
    (hsup : ∀ x y : L, (psup x y).bind (pinf · x) = some x)
    (hinf : ∀ x y : L, (pinf x y).bind (psup · x) = some x) (x y : L) :
    psup x y = some (@Max.max L (toLatticeOfStrongAbsorption hsup hinf).toMax x y) :=
  psup_eq_some_toLatticeOfTotal _ _ x y

/-- Under strong absorption, `pinf x y` equals `some (x ⊓ y)` in
`PartialLattice.toLatticeOfStrongAbsorption hsup hinf`. -/
theorem pinf_eq_some_toLatticeOfStrongAbsorption
    (hsup : ∀ x y : L, (psup x y).bind (pinf · x) = some x)
    (hinf : ∀ x y : L, (pinf x y).bind (psup · x) = some x) (x y : L) :
    pinf x y = some (@Min.min L (toLatticeOfStrongAbsorption hsup hinf).toMin x y) :=
  pinf_eq_some_toLatticeOfTotal _ _ x y

/-- Viewing `PartialLattice.toLatticeOfStrongAbsorption hsup hinf` as a `PartialLattice` via
`PartialLattice.ofLattice` recovers the original `PartialLattice L` instance. -/
theorem ofLattice_toLatticeOfStrongAbsorption
    (hsup : ∀ x y : L, (psup x y).bind (pinf · x) = some x)
    (hinf : ∀ x y : L, (pinf x y).bind (psup · x) = some x) :
    @PartialLattice.ofLattice L (toLatticeOfStrongAbsorption hsup hinf) = ‹PartialLattice L› :=
  ofLattice_toLatticeOfTotal _ _

end StrongAbsorption

end PartialLattice

namespace PartialLatticeHom

/-- Every partial lattice homomorphism is monotone with respect to the induced partial orders. -/
theorem monotone {L₁ L₂ : Type*} [PartialLattice L₁] [PartialLattice L₂]
    (h : PartialLatticeHom L₁ L₂) : Monotone h := fun _ _ hab ↦
  PartialLattice.le_iff_psup.mpr (h.map_psup (PartialLattice.le_iff_psup.mp hab))

end PartialLatticeHom

/-! ### Lower and upper bound properties and partially lattice-ordered sets -/

namespace Order

section PairBounds

variable {P : Type*} [LE P]

/-- The set $L(a, b) = \{x \in P \mid x \le a \wedge x \le b\}$ of common lower bounds of `a` and
`b`. -/
def pairLowerBounds (a b : P) : Set P := {x : P | x ≤ a ∧ x ≤ b}

/-- Definitional unfolding of `Order.pairLowerBounds`. -/
theorem pairLowerBounds_def (a b : P) : pairLowerBounds a b = {x : P | x ≤ a ∧ x ≤ b} := rfl

/-- Membership in `Order.pairLowerBounds a b` holds iff `x ≤ a` and `x ≤ b`. -/
@[simp, grind =]
theorem mem_pairLowerBounds_iff {a b x : P} : x ∈ pairLowerBounds a b ↔ x ≤ a ∧ x ≤ b := Iff.rfl

/-- The set $U(a, b) = \{x \in P \mid a \le x \wedge b \le x\}$ of common upper bounds of `a` and
`b`. -/
def pairUpperBounds (a b : P) : Set P := {x : P | a ≤ x ∧ b ≤ x}

/-- Definitional unfolding of `Order.pairUpperBounds`. -/
theorem pairUpperBounds_def (a b : P) : pairUpperBounds a b = {x : P | a ≤ x ∧ b ≤ x} := rfl

/-- Membership in `Order.pairUpperBounds a b` holds iff `a ≤ x` and `b ≤ x`. -/
@[simp, grind =]
theorem mem_pairUpperBounds_iff {a b x : P} : x ∈ pairUpperBounds a b ↔ a ≤ x ∧ b ≤ x := Iff.rfl

/-- `Order.pairLowerBounds a b` coincides with `lowerBounds {a, b}`. -/
theorem pairLowerBounds_eq_lowerBounds (a b : P) : pairLowerBounds a b = lowerBounds {a, b} := by
  ext x; simp [lowerBounds]

/-- `Order.pairUpperBounds a b` coincides with `upperBounds {a, b}`. -/
theorem pairUpperBounds_eq_upperBounds (a b : P) : pairUpperBounds a b = upperBounds {a, b} := by
  ext x; simp [upperBounds]

/-- Being the greatest element of `Order.pairLowerBounds a b` is equivalent to `IsGLB {a, b} m`. -/
theorem isGreatest_pairLowerBounds_iff_isGLB {a b m : P} :
    IsGreatest (pairLowerBounds a b) m ↔ IsGLB {a, b} m := by
  rw [IsGLB, pairLowerBounds_eq_lowerBounds]

/-- Being the least element of `Order.pairUpperBounds a b` is equivalent to `IsLUB {a, b} m`. -/
theorem isLeast_pairUpperBounds_iff_isLUB {a b m : P} :
    IsLeast (pairUpperBounds a b) m ↔ IsLUB {a, b} m := by
  rw [IsLUB, pairUpperBounds_eq_upperBounds]

end PairBounds

section BoundProperties

/-- A partially ordered set `P` satisfies the lower bound property (LBP) if for every pair of
elements `x, y : P`, the common lower bound set $L(x, y)$ is either empty or has a greatest
element. -/
def HasLowerBoundProperty (P : Type*) [PartialOrder P] : Prop :=
  ∀ x y : P, pairLowerBounds x y = ∅ ∨ ∃ m, IsGreatest (pairLowerBounds x y) m

/-- Definitional unfolding of `Order.HasLowerBoundProperty`. -/
theorem hasLowerBoundProperty_def (P : Type*) [PartialOrder P] :
    HasLowerBoundProperty P =
      ∀ x y : P, pairLowerBounds x y = ∅ ∨ ∃ m, IsGreatest (pairLowerBounds x y) m := rfl

/-- Characterization of `Order.HasLowerBoundProperty`. -/
@[simp, grind =]
theorem hasLowerBoundProperty_iff {P : Type*} [PartialOrder P] :
    HasLowerBoundProperty P ↔
      ∀ x y : P, pairLowerBounds x y = ∅ ∨ ∃ m, IsGreatest (pairLowerBounds x y) m := Iff.rfl

/-- A partially ordered set `P` satisfies the upper bound property (UBP) if for every pair of
elements `x, y : P`, the common upper bound set $U(x, y)$ is either empty or has a least
element. -/
def HasUpperBoundProperty (P : Type*) [PartialOrder P] : Prop :=
  ∀ x y : P, pairUpperBounds x y = ∅ ∨ ∃ m, IsLeast (pairUpperBounds x y) m

/-- Definitional unfolding of `Order.HasUpperBoundProperty`. -/
theorem hasUpperBoundProperty_def (P : Type*) [PartialOrder P] :
    HasUpperBoundProperty P =
      ∀ x y : P, pairUpperBounds x y = ∅ ∨ ∃ m, IsLeast (pairUpperBounds x y) m := rfl

/-- Characterization of `Order.HasUpperBoundProperty`. -/
@[simp, grind =]
theorem hasUpperBoundProperty_iff {P : Type*} [PartialOrder P] :
    HasUpperBoundProperty P ↔
      ∀ x y : P, pairUpperBounds x y = ∅ ∨ ∃ m, IsLeast (pairUpperBounds x y) m := Iff.rfl

/-- A partially lattice-ordered set is a partially ordered set satisfying both the lower bound
property (`HasLowerBoundProperty`) and the upper bound property (`HasUpperBoundProperty`). -/
class IsPartiallyLatticeOrdered (P : Type*) [PartialOrder P] : Prop where
  /-- Every common lower bound set $L(x, y)$ is empty or possesses a greatest element. -/
  hasLBP : HasLowerBoundProperty P
  /-- Every common upper bound set $U(x, y)$ is empty or possesses a least element. -/
  hasUBP : HasUpperBoundProperty P

end BoundProperties

end Order

/-! ### Six-element bowtie poset counterexample -/

/-- Six-element bounded bowtie poset $\{0, a, b, c, d, 1\}$ in which $0$ is below all elements,
$a$ and $b$ are incomparable atoms below both $c$ and $d$, $c$ and $d$ are incomparable coatoms
below $1$, and $U(a, b) = \{c, d, 1\}$ is nonempty without a least element. -/
inductive BowtiePoset : Type
  /-- Bottom element $0$. -/
  | zero : BowtiePoset
  /-- Left lower element $a$. -/
  | a : BowtiePoset
  /-- Right lower element $b$. -/
  | b : BowtiePoset
  /-- Left upper element $c$. -/
  | c : BowtiePoset
  /-- Right upper element $d$. -/
  | d : BowtiePoset
  /-- Top element $1$. -/
  | one : BowtiePoset

namespace BowtiePoset

/-- Boolean decision table for the partial order on `BowtiePoset`. -/
def leBool : BowtiePoset → BowtiePoset → Bool
  | .zero, _ => true
  | .a, .a | .a, .c | .a, .d | .a, .one => true
  | .b, .b | .b, .c | .b, .d | .b, .one => true
  | .c, .c | .c, .one => true
  | .d, .d | .d, .one => true
  | .one, .one => true
  | _, _ => false

/-- Kernel-reducible decidable equality on `BowtiePoset`. -/
instance instDecidableEq : DecidableEq BowtiePoset := fun x y ↦
  if h : (leBool x y && leBool y x) = true then
    isTrue (by cases x <;> cases y <;> simp_all [leBool])
  else
    isFalse (by intro hxy; subst hxy; cases x <;> simp_all [leBool])

/-- Partial order structure on `BowtiePoset` with $0 < a, b < c, d < 1$ and incomparable pairs
$(a, b)$ and $(c, d)$. -/
instance instPartialOrder : PartialOrder BowtiePoset where
  le x y := leBool x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by
    cases x <;> cases y <;> cases z <;> intro hxy hyz <;> first | rfl | contradiction
  le_antisymm x y := by
    cases x <;> cases y <;> intro hxy hyx <;> first | rfl | contradiction

/-- Kernel-reducible decidability of `≤` on `BowtiePoset`. -/
instance instDecidableLE : DecidableRel (· ≤ · : BowtiePoset → BowtiePoset → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- In `BowtiePoset`, the common upper bound set $U(a, b)$ equals $\{c, d, 1\}$. -/
theorem pairUpperBounds_a_b :
    Order.pairUpperBounds BowtiePoset.a BowtiePoset.b =
      {BowtiePoset.c, BowtiePoset.d, BowtiePoset.one} := by
  ext x; cases x <;> simp [Order.pairUpperBounds, LE.le, leBool]

/-- In `BowtiePoset`, the common upper bound set $U(a, b)$ is nonempty. -/
theorem nonempty_pairUpperBounds_a_b :
    (Order.pairUpperBounds BowtiePoset.a BowtiePoset.b).Nonempty := by
  rw [pairUpperBounds_a_b]; exact ⟨.c, by simp⟩

/-- In `BowtiePoset`, the common upper bound set $U(a, b)$ has no least element. -/
theorem not_exists_isLeast_pairUpperBounds_a_b :
    ¬ ∃ m, IsLeast (Order.pairUpperBounds BowtiePoset.a BowtiePoset.b) m := by
  rintro ⟨m, hm_mem, hm_le⟩
  rw [pairUpperBounds_a_b] at hm_mem hm_le
  have hmc : m ≤ .c := hm_le (by simp)
  have hmd : m ≤ .d := hm_le (by simp)
  rcases hm_mem with rfl | rfl | rfl
  · exact absurd hmd (by decide)
  · exact absurd hmc (by decide)
  · exact absurd hmc (by decide)

/-- `BowtiePoset` fails the upper bound property. -/
theorem not_hasUpperBoundProperty : ¬ Order.HasUpperBoundProperty BowtiePoset := by
  intro h
  rcases h .a .b with hemp | hleast
  · exact nonempty_pairUpperBounds_a_b.ne_empty hemp
  · exact not_exists_isLeast_pairUpperBounds_a_b hleast

/-- `BowtiePoset` is not a partially lattice-ordered set. -/
theorem not_isPartiallyLatticeOrdered : ¬ Order.IsPartiallyLatticeOrdered BowtiePoset :=
  fun h ↦ not_hasUpperBoundProperty h.hasUBP

end BowtiePoset

/-! ### Correspondence between partial lattices and partially lattice-ordered sets -/

namespace PartialLattice

section ToPartiallyLatticeOrdered

variable {L : Type*} [PartialLattice L]

/-- In a partial lattice `L`, $a \vee b = c$ holds if and only if $c$ is the least element of the
common upper bound set $U(a, b)$. -/
theorem psup_eq_some_iff_isLeast {a b c : L} :
    psup a b = some c ↔ IsLeast (Order.pairUpperBounds a b) c := by
  constructor
  · intro hab
    refine ⟨⟨le_iff_psup.mpr (psup_left_of_psup_eq_some hab),
      le_iff_psup.mpr (psup_right_of_psup_eq_some hab)⟩, fun x ⟨hax, hbx⟩ ↦ ?_⟩
    rw [le_iff_psup] at hax hbx ⊢
    have hassoc := psup_assoc a b x
    rw [hab, hbx] at hassoc
    exact hassoc.trans hax
  · rintro ⟨⟨hac, hbc⟩, hleast⟩
    rw [le_iff_psup] at hac hbc
    have hassoc := psup_assoc a b c
    rw [hbc] at hassoc
    rcases Option.bind_eq_some_iff.mp (hassoc.trans hac) with ⟨u, hab, huc⟩
    have hu_mem : u ∈ Order.pairUpperBounds a b :=
      ⟨le_iff_psup.mpr (psup_left_of_psup_eq_some hab),
        le_iff_psup.mpr (psup_right_of_psup_eq_some hab)⟩
    exact hab.trans (congrArg some (le_antisymm (le_iff_psup.mpr huc) (hleast hu_mem)))

/-- In a partial lattice `L`, $a \vee b = c$ holds if and only if $c$ is the least upper bound of
$\{a, b\}$. -/
theorem psup_eq_some_iff_isLUB {a b c : L} :
    psup a b = some c ↔ IsLUB {a, b} c := by
  rw [psup_eq_some_iff_isLeast, Order.isLeast_pairUpperBounds_iff_isLUB]

/-- In a partial lattice `L`, $a \wedge b = c$ holds if and only if $c$ is the greatest element of
the common lower bound set $L(a, b)$. -/
theorem pinf_eq_some_iff_isGreatest {a b c : L} :
    pinf a b = some c ↔ IsGreatest (Order.pairLowerBounds a b) c := by
  constructor
  · intro hab
    refine ⟨⟨?_, ?_⟩, fun x ⟨hxa, hxb⟩ ↦ ?_⟩
    · rw [le_iff_pinf, pinf_comm]; exact pinf_left_of_pinf_eq_some hab
    · rw [le_iff_pinf, pinf_comm]; exact pinf_right_of_pinf_eq_some hab
    · rw [le_iff_pinf] at hxa hxb ⊢
      have hassoc := pinf_assoc x a b
      rw [hxa, hab] at hassoc
      exact hassoc.symm.trans hxb
  · rintro ⟨⟨hca, hcb⟩, hgreatest⟩
    rw [le_iff_pinf] at hca hcb
    have hassoc := pinf_assoc c a b
    rw [hca] at hassoc
    rcases Option.bind_eq_some_iff.mp (hassoc.symm.trans hcb) with ⟨u, hab, hcu_inf⟩
    have hu_mem : u ∈ Order.pairLowerBounds a b := by
      simp only [Order.mem_pairLowerBounds_iff, le_iff_pinf]
      exact ⟨(pinf_comm u a).trans (pinf_left_of_pinf_eq_some hab),
        (pinf_comm u b).trans (pinf_right_of_pinf_eq_some hab)⟩
    exact hab.trans (congrArg some (le_antisymm (hgreatest hu_mem) (le_iff_pinf.mpr hcu_inf)))

/-- In a partial lattice `L`, $a \wedge b = c$ holds if and only if $c$ is the greatest lower bound
of $\{a, b\}$. -/
theorem pinf_eq_some_iff_isGLB {a b c : L} :
    pinf a b = some c ↔ IsGLB {a, b} c := by
  rw [pinf_eq_some_iff_isGreatest, Order.isGreatest_pairLowerBounds_iff_isGLB]

/-- In a partial lattice `L`, $a \vee b$ is defined iff $U(a, b)$ is nonempty. -/
theorem psup_isSome_iff_nonempty {a b : L} :
    (psup a b).isSome ↔ (Order.pairUpperBounds a b).Nonempty := by
  rw [Option.isSome_iff_exists]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, (psup_eq_some_iff_isLeast.mp hc).1⟩, fun ⟨x, hax, hbx⟩ ↦ ?_⟩
  rw [le_iff_psup] at hax hbx
  have hassoc := psup_assoc a b x
  rw [hbx] at hassoc
  rcases Option.bind_eq_some_iff.mp (hassoc.trans hax) with ⟨c, hc, _⟩
  exact ⟨c, hc⟩

/-- In a partial lattice `L`, $a \vee b$ is undefined (`none`) iff $U(a, b) = \emptyset$. -/
theorem psup_eq_none_iff_empty {a b : L} :
    psup a b = none ↔ Order.pairUpperBounds a b = ∅ := by
  rw [← Option.not_isSome_iff_eq_none, psup_isSome_iff_nonempty, Set.not_nonempty_iff_eq_empty]

/-- In a partial lattice `L`, $a \wedge b$ is defined iff $L(a, b)$ is nonempty. -/
theorem pinf_isSome_iff_nonempty {a b : L} :
    (pinf a b).isSome ↔ (Order.pairLowerBounds a b).Nonempty := by
  rw [Option.isSome_iff_exists]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, (pinf_eq_some_iff_isGreatest.mp hc).1⟩, fun ⟨x, hxa, hxb⟩ ↦ ?_⟩
  rw [le_iff_pinf] at hxa hxb
  have hassoc := pinf_assoc x a b
  rw [hxa] at hassoc
  rcases Option.bind_eq_some_iff.mp (hassoc.symm.trans hxb) with ⟨c, hc, _⟩
  exact ⟨c, hc⟩

/-- In a partial lattice `L`, $a \wedge b$ is undefined (`none`) iff $L(a, b) = \emptyset$. -/
theorem pinf_eq_none_iff_empty {a b : L} :
    pinf a b = none ↔ Order.pairLowerBounds a b = ∅ := by
  rw [← Option.not_isSome_iff_eq_none, pinf_isSome_iff_nonempty, Set.not_nonempty_iff_eq_empty]

/-- Every partial lattice `L` equipped with its induced partial order is a partially
lattice-ordered set ($\mathbb{P}(\mathbf{L})$). -/
instance instIsPartiallyLatticeOrdered : Order.IsPartiallyLatticeOrdered L where
  hasLBP x y := by
    cases h : pinf x y with
    | none => exact Or.inl (pinf_eq_none_iff_empty.mp h)
    | some m => exact Or.inr ⟨m, pinf_eq_some_iff_isGreatest.mp h⟩
  hasUBP x y := by
    cases h : psup x y with
    | none => exact Or.inl (psup_eq_none_iff_empty.mp h)
    | some m => exact Or.inr ⟨m, psup_eq_some_iff_isLeast.mp h⟩

end ToPartiallyLatticeOrdered

end PartialLattice

namespace Order.IsPartiallyLatticeOrdered

section ToPartialLattice

/-- Partial join operation on a partially lattice-ordered set `P`, returning `some m` where `m` is
the least element of $U(x, y)$ when $U(x, y)$ is nonempty, and `none` otherwise. -/
noncomputable def partialSup {P : Type*} [PartialOrder P] [Order.IsPartiallyLatticeOrdered P]
    (x y : P) : Option P :=
  @dite (Option P) (Order.pairUpperBounds x y).Nonempty (Classical.propDecidable _)
    (fun h ↦ some ((hasUBP (P := P) x y).resolve_left h.ne_empty).choose)
    (fun _ ↦ none)

/-- Definitional unfolding of `Order.IsPartiallyLatticeOrdered.partialSup`. -/
theorem partialSup_def {P : Type*} [PartialOrder P] [Order.IsPartiallyLatticeOrdered P]
    (x y : P) :
    partialSup x y =
      @dite (Option P) (Order.pairUpperBounds x y).Nonempty (Classical.propDecidable _)
        (fun h ↦ some ((hasUBP (P := P) x y).resolve_left h.ne_empty).choose)
        (fun _ ↦ none) := rfl

/-- Partial meet operation on a partially lattice-ordered set `P`, returning `some m` where `m` is
the greatest element of $L(x, y)$ when $L(x, y)$ is nonempty, and `none` otherwise. -/
noncomputable def partialInf {P : Type*} [PartialOrder P] [Order.IsPartiallyLatticeOrdered P]
    (x y : P) : Option P :=
  @dite (Option P) (Order.pairLowerBounds x y).Nonempty (Classical.propDecidable _)
    (fun h ↦ some ((hasLBP (P := P) x y).resolve_left h.ne_empty).choose)
    (fun _ ↦ none)

/-- Definitional unfolding of `Order.IsPartiallyLatticeOrdered.partialInf`. -/
theorem partialInf_def {P : Type*} [PartialOrder P] [Order.IsPartiallyLatticeOrdered P]
    (x y : P) :
    partialInf x y =
      @dite (Option P) (Order.pairLowerBounds x y).Nonempty (Classical.propDecidable _)
        (fun h ↦ some ((hasLBP (P := P) x y).resolve_left h.ne_empty).choose)
        (fun _ ↦ none) := rfl

private lemma option_eq_of_eq_some_iff {α : Type*} {o₁ o₂ : Option α}
    (h : ∀ a : α, o₁ = some a ↔ o₂ = some a) : o₁ = o₂ := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => rfl
    | some b => exact (nomatch (h b).mpr rfl)
  | some a => exact (h a).mp rfl ▸ rfl

/-- Characterization of `Order.IsPartiallyLatticeOrdered.partialSup x y = some c` as the least
element of $U(x, y)$. -/
theorem partialSup_eq_some_iff {P : Type*} [PartialOrder P]
    [Order.IsPartiallyLatticeOrdered P] {x y c : P} :
    partialSup x y = some c ↔ IsLeast (Order.pairUpperBounds x y) c := by
  rw [partialSup_def]
  split_ifs with h
  · simp only [Option.some.injEq]
    have hspec : IsLeast (Order.pairUpperBounds x y)
        ((hasUBP (P := P) x y).resolve_left h.ne_empty).choose :=
      ((hasUBP (P := P) x y).resolve_left h.ne_empty).choose_spec
    exact ⟨fun hc ↦ hc ▸ hspec, fun hc ↦ hspec.unique hc⟩
  · exact ⟨fun hc ↦ (nomatch hc), fun hc ↦ False.elim (h ⟨c, hc.1⟩)⟩

/-- Characterization of `Order.IsPartiallyLatticeOrdered.partialInf x y = some c` as the greatest
element of $L(x, y)$. -/
theorem partialInf_eq_some_iff {P : Type*} [PartialOrder P]
    [Order.IsPartiallyLatticeOrdered P] {x y c : P} :
    partialInf x y = some c ↔ IsGreatest (Order.pairLowerBounds x y) c := by
  rw [partialInf_def]
  split_ifs with h
  · simp only [Option.some.injEq]
    have hspec : IsGreatest (Order.pairLowerBounds x y)
        ((hasLBP (P := P) x y).resolve_left h.ne_empty).choose :=
      ((hasLBP (P := P) x y).resolve_left h.ne_empty).choose_spec
    exact ⟨fun hc ↦ hc ▸ hspec, fun hc ↦ hspec.unique hc⟩
  · exact ⟨fun hc ↦ (nomatch hc), fun hc ↦ False.elim (h ⟨c, hc.1⟩)⟩

private lemma bind_partialSup_eq_some_iff {P : Type*} [PartialOrder P]
    [Order.IsPartiallyLatticeOrdered P] {x y z w : P} :
    (partialSup x y).bind (partialSup · z) = some w ↔
      IsLeast {t : P | x ≤ t ∧ y ≤ t ∧ z ≤ t} w := by
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨u, hxy, huz⟩
    rw [partialSup_eq_some_iff] at hxy huz
    rcases hxy with ⟨⟨hxu, hyu⟩, hu_least⟩
    rcases huz with ⟨⟨huw, hzw⟩, hw_least⟩
    exact ⟨⟨hxu.trans huw, hyu.trans huw, hzw⟩,
      fun t ⟨hxt, hyt, hzt⟩ ↦ hw_least ⟨hu_least ⟨hxt, hyt⟩, hzt⟩⟩
  · rintro ⟨⟨hxw, hyw, hzw⟩, hw_least⟩
    have hne : (Order.pairUpperBounds x y).Nonempty := ⟨w, hxw, hyw⟩
    rcases (hasUBP (P := P) x y).resolve_left hne.ne_empty with ⟨u, hu⟩
    refine ⟨u, partialSup_eq_some_iff.mpr hu, partialSup_eq_some_iff.mpr ?_⟩
    exact ⟨⟨hu.2 ⟨hxw, hyw⟩, hzw⟩,
      fun t ⟨hut, hzt⟩ ↦ hw_least ⟨hu.1.1.trans hut, hu.1.2.trans hut, hzt⟩⟩

private lemma bind_partialInf_eq_some_iff {P : Type*} [PartialOrder P]
    [Order.IsPartiallyLatticeOrdered P] {x y z w : P} :
    (partialInf x y).bind (partialInf · z) = some w ↔
      IsGreatest {t : P | t ≤ x ∧ t ≤ y ∧ t ≤ z} w := by
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨u, hxy, huz⟩
    rw [partialInf_eq_some_iff] at hxy huz
    rcases hxy with ⟨⟨hux, huy⟩, hu_great⟩
    rcases huz with ⟨⟨hwu, hwz⟩, hw_great⟩
    exact ⟨⟨hwu.trans hux, hwu.trans huy, hwz⟩,
      fun t ⟨htx, hty, htz⟩ ↦ hw_great ⟨hu_great ⟨htx, hty⟩, htz⟩⟩
  · rintro ⟨⟨hwx, hwy, hwz⟩, hw_great⟩
    have hne : (Order.pairLowerBounds x y).Nonempty := ⟨w, hwx, hwy⟩
    rcases (hasLBP (P := P) x y).resolve_left hne.ne_empty with ⟨u, hu⟩
    refine ⟨u, partialInf_eq_some_iff.mpr hu, partialInf_eq_some_iff.mpr ?_⟩
    exact ⟨⟨hu.2 ⟨hwx, hwy⟩, hwz⟩,
      fun t ⟨htu, htz⟩ ↦ hw_great ⟨htu.trans hu.1.1, htu.trans hu.1.2, htz⟩⟩

/-- Construct the partial lattice $\mathbb{L}(\mathbf{P})$ associated to a partially
lattice-ordered set `P`, with `psup x y` equal to `some m` when $m$ is the least element of
$U(x, y)$ (if $U(x, y) \ne \emptyset$) and `none` otherwise, and `pinf x y` equal to `some m` when
$m$ is the greatest element of $L(x, y)$ (if $L(x, y) \ne \emptyset$) and `none` otherwise. -/
@[instance_reducible]
noncomputable def toPartialLattice (P : Type*) [PartialOrder P]
    [Order.IsPartiallyLatticeOrdered P] : PartialLattice P where
  psup := partialSup
  pinf := partialInf
  psup_idem x := by exact partialSup_eq_some_iff.mpr ⟨⟨le_rfl, le_rfl⟩, fun _ hz ↦ hz.1⟩
  pinf_idem x := by exact partialInf_eq_some_iff.mpr ⟨⟨le_rfl, le_rfl⟩, fun _ hz ↦ hz.1⟩
  psup_comm x y := by
    apply option_eq_of_eq_some_iff; intro c
    rw [partialSup_eq_some_iff, partialSup_eq_some_iff]
    have hset : Order.pairUpperBounds x y = Order.pairUpperBounds y x := by ext z; exact and_comm
    rw [hset]
  pinf_comm x y := by
    apply option_eq_of_eq_some_iff; intro c
    rw [partialInf_eq_some_iff, partialInf_eq_some_iff]
    have hset : Order.pairLowerBounds x y = Order.pairLowerBounds y x := by ext z; exact and_comm
    rw [hset]
  psup_assoc x y z := by
    have hcomm : ∀ a b : P, partialSup a b = partialSup b a := fun a b ↦
      option_eq_of_eq_some_iff fun c ↦ by
        rw [partialSup_eq_some_iff, partialSup_eq_some_iff]
        have hset : Order.pairUpperBounds a b = Order.pairUpperBounds b a := by
          ext t; exact and_comm
        rw [hset]
    apply option_eq_of_eq_some_iff; intro w
    have hswap : (partialSup y z).bind (partialSup x ·) =
        (partialSup y z).bind (partialSup · x) := by
      congr 1; funext u; exact hcomm x u
    rw [bind_partialSup_eq_some_iff, hswap, bind_partialSup_eq_some_iff]
    have htriple : {t : P | x ≤ t ∧ y ≤ t ∧ z ≤ t} = {t : P | y ≤ t ∧ z ≤ t ∧ x ≤ t} := by
      ext t; simp [and_left_comm, and_comm]
    rw [htriple]
  pinf_assoc x y z := by
    have hcomm : ∀ a b : P, partialInf a b = partialInf b a := fun a b ↦
      option_eq_of_eq_some_iff fun c ↦ by
        rw [partialInf_eq_some_iff, partialInf_eq_some_iff]
        have hset : Order.pairLowerBounds a b = Order.pairLowerBounds b a := by
          ext t; exact and_comm
        rw [hset]
    apply option_eq_of_eq_some_iff; intro w
    have hswap : (partialInf y z).bind (partialInf x ·) =
        (partialInf y z).bind (partialInf · x) := by
      congr 1; funext u; exact hcomm x u
    rw [bind_partialInf_eq_some_iff, hswap, bind_partialInf_eq_some_iff]
    have htriple : {t : P | t ≤ x ∧ t ≤ y ∧ t ≤ z} = {t : P | t ≤ y ∧ t ≤ z ∧ t ≤ x} := by
      ext t; simp [and_left_comm, and_comm]
    rw [htriple]
  pinf_of_psup_eq_left h := by
    exact partialInf_eq_some_iff.mpr ⟨⟨(partialSup_eq_some_iff.mp h).1.2, le_rfl⟩, fun _ ht ↦ ht.2⟩
  psup_of_pinf_eq_left h := by
    exact partialSup_eq_some_iff.mpr ⟨⟨(partialInf_eq_some_iff.mp h).1.2, le_rfl⟩, fun _ ht ↦ ht.2⟩

/-- In $\mathbb{L}(\mathbf{P})$, `psup x y = some c` iff `c` is the least element of $U(x, y)$. -/
theorem psup_toPartialLattice_eq_some_iff {P : Type*} [PartialOrder P]
    [Order.IsPartiallyLatticeOrdered P] {x y c : P} :
    @PartialLattice.psup P (toPartialLattice P) x y = some c ↔
      IsLeast (Order.pairUpperBounds x y) c := by
  exact partialSup_eq_some_iff

/-- In $\mathbb{L}(\mathbf{P})$, `psup x y = none` iff $U(x, y) = \emptyset$. -/
theorem psup_toPartialLattice_eq_none_iff {P : Type*} [PartialOrder P]
    [Order.IsPartiallyLatticeOrdered P] {x y : P} :
    @PartialLattice.psup P (toPartialLattice P) x y = none ↔
      Order.pairUpperBounds x y = ∅ := by
  rw [Option.eq_none_iff_forall_ne_some, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h z hz ↦ ?_, fun h m hm ↦ h m (psup_toPartialLattice_eq_some_iff.mp hm).1⟩
  have hne : (Order.pairUpperBounds x y).Nonempty := ⟨z, hz⟩
  rcases (hasUBP (P := P) x y).resolve_left hne.ne_empty with ⟨m, hm⟩
  exact h m (psup_toPartialLattice_eq_some_iff.mpr hm)

/-- In $\mathbb{L}(\mathbf{P})$, `pinf x y = some c` iff `c` is the greatest element of
$L(x, y)$. -/
theorem pinf_toPartialLattice_eq_some_iff {P : Type*} [PartialOrder P]
    [Order.IsPartiallyLatticeOrdered P] {x y c : P} :
    @PartialLattice.pinf P (toPartialLattice P) x y = some c ↔
      IsGreatest (Order.pairLowerBounds x y) c := by
  exact partialInf_eq_some_iff

/-- In $\mathbb{L}(\mathbf{P})$, `pinf x y = none` iff $L(x, y) = \emptyset$. -/
theorem pinf_toPartialLattice_eq_none_iff {P : Type*} [PartialOrder P]
    [Order.IsPartiallyLatticeOrdered P] {x y : P} :
    @PartialLattice.pinf P (toPartialLattice P) x y = none ↔
      Order.pairLowerBounds x y = ∅ := by
  rw [Option.eq_none_iff_forall_ne_some, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h z hz ↦ ?_, fun h m hm ↦ h m (pinf_toPartialLattice_eq_some_iff.mp hm).1⟩
  have hne : (Order.pairLowerBounds x y).Nonempty := ⟨z, hz⟩
  rcases (hasLBP (P := P) x y).resolve_left hne.ne_empty with ⟨m, hm⟩
  exact h m (pinf_toPartialLattice_eq_some_iff.mpr hm)

end ToPartialLattice

end Order.IsPartiallyLatticeOrdered

namespace PartialLattice

/-- Reconstructing a partial lattice from the induced partially lattice-ordered set recovers the
original partial lattice: $\mathbb{L}(\mathbb{P}(\mathbf{L})) = \mathbf{L}$. -/
theorem toPartialLattice_inducedOrder (L : Type*) (instL : PartialLattice L) :
    @Order.IsPartiallyLatticeOrdered.toPartialLattice L
      (@PartialLattice.instPartialOrder L instL)
      (@PartialLattice.instIsPartiallyLatticeOrdered L instL) = instL := by
  apply PartialLattice.ext
  · intro x y; ext c
    rw [@Order.IsPartiallyLatticeOrdered.psup_toPartialLattice_eq_some_iff L
      (@PartialLattice.instPartialOrder L instL)
      (@PartialLattice.instIsPartiallyLatticeOrdered L instL)]
    exact (@PartialLattice.psup_eq_some_iff_isLeast L instL x y c).symm
  · intro x y; ext c
    rw [@Order.IsPartiallyLatticeOrdered.pinf_toPartialLattice_eq_some_iff L
      (@PartialLattice.instPartialOrder L instL)
      (@PartialLattice.instIsPartiallyLatticeOrdered L instL)]
    exact (@PartialLattice.pinf_eq_some_iff_isGreatest L instL x y c).symm

end PartialLattice

namespace Order.IsPartiallyLatticeOrdered

/-- Taking the induced partial order of $\mathbb{L}(\mathbf{P})$ recovers the original partially
lattice-ordered set: $\mathbb{P}(\mathbb{L}(\mathbf{P})) = \mathbf{P}$. -/
theorem inducedOrder_toPartialLattice (P : Type*) (instP : PartialOrder P)
    (hP : @Order.IsPartiallyLatticeOrdered P instP) :
    @PartialLattice.instPartialOrder P
      (@Order.IsPartiallyLatticeOrdered.toPartialLattice P instP hP) = instP := by
  refine @PartialOrder.ext P
    (@PartialLattice.instPartialOrder P
      (@Order.IsPartiallyLatticeOrdered.toPartialLattice P instP hP)) instP fun x y ↦ ?_
  rw [@PartialLattice.le_iff_psup P
    (@Order.IsPartiallyLatticeOrdered.toPartialLattice P instP hP)]
  rw [@psup_toPartialLattice_eq_some_iff P instP hP]
  exact ⟨fun hy ↦ hy.1.1, fun hxy ↦ ⟨⟨hxy, @le_rfl P instP.toPreorder y⟩, fun _ hz ↦ hz.2⟩⟩

end Order.IsPartiallyLatticeOrdered

end Papers.arxiv_2201_06046
