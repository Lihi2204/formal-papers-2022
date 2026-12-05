module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Chajda and Helmut Länger, "Extensions and congruences of partial lattices",
arXiv:2201.06046 (v1), https://arxiv.org/abs/2201.06046. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.OfMap
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Hom.Lattice
public import Papers.arxiv_2201_06046.PartialLattice
public import Papers.arxiv_2201_06046.PartialSignature

/-!
# Partial-Lattice Signature Bridge and Two-Point Extensions

This module formalizes the partial-algebra signature bridge for partial lattices from Sections 1–2
and the two-point extension construction from Section 3 ("Extensions") of Ivan Chajda and Helmut
Länger, *Extensions and congruences of partial lattices* (`arXiv:2201.06046v1`).

Viewing a partial lattice $(L, \vee, \wedge)$ as a partial algebra of similarity type $(2, 2)$
connects `PartialLattice` morphisms, closed homomorphisms, isomorphisms, partial sublattices,
absorption identities, strong distributivity, and strong modularity directly to the general
partial-algebra framework of `PartialSignature`. Since the one-point extension of a partial
lattice need not be a lattice, the two-point extension $\mathbf{L}^*$ adjoins a new bottom
element $0$ when partial meet is not total and a new top element $1$ when partial join is not
total. The resulting poset $\mathbf{L}^*$ is a lattice containing $\mathbf{L}$ as a partial
sublattice (coinciding with $\mathbf{L}$ when both operations are total), and closed partial
lattice homomorphisms extend to lattice homomorphisms between two-point extensions.

## Main declarations

* `PartialLattice.latticeArity`, `PartialLattice.toOps`: similarity type $(2, 2)$ and partial
  algebra operations (`0 ↦ psup`, `1 ↦ pinf`) on a partial lattice.
* `PartialLattice.homEquivSignatureHom`, `PartialLattice.isClosed_homEquivSignatureHom_iff`,
  `PartialLattice.isoEquivSignatureIso`, `PartialLattice.isWeakSubalgebra_toOps_iff`,
  `PartialLattice.isTotalOps_toOps_iff`: equivalences between `PartialLattice` and
  `PartialSignature` morphisms, closedness, isomorphisms, partial sublattices, and totality.
* `PartialLattice.absorbJoinTerm`, `PartialLattice.absorbMeetTerm`,
  `PartialLattice.not_isRegularIdentity_absorbJoin`,
  `PartialLattice.not_isRegularIdentity_absorbMeet`: first-order absorption terms over `Fin 3`,
  non-regularity of the absorption equations, and their weak/strong satisfaction.
* `PartialLattice.distribLeftTerm`, `PartialLattice.distribRightTerm`,
  `PartialLattice.IsStronglyDistributive`, `PartialLattice.modularLeftTerm`,
  `PartialLattice.modularRightTerm`, `PartialLattice.IsStronglyModular`: strong distributivity and
  strong modularity for partial lattices.
* `TwoPointExt`, `TwoPointExt.instPartialOrder`, `TwoPointExt.instLattice`: the two-point
  extension $\mathbf{L}^*$, its induced order, and its lattice structure.
* `TwoPointExt.psup_eq_some_iff_sup_eq_coe`, `TwoPointExt.pinf_eq_some_iff_inf_eq_coe`,
  `TwoPointExt.sup_coe_coe_of_nonempty`, `TwoPointExt.sup_coe_coe_of_empty`,
  `TwoPointExt.inf_coe_coe_of_nonempty`, `TwoPointExt.inf_coe_coe_of_empty`,
  `TwoPointExt.coeHom`, `TwoPointExt.isPartialSublattice_range_coe`, `TwoPointExt.isoSelf`:
  operational characterizations in $\mathbf{L}^*$, partial sublattice embedding, and
  self-isomorphism when $\mathbf{L}$ is total.
* `TwoPointExt.restrictHom`, `TwoPointExt.extendClosedHom`,
  `TwoPointExt.exists_latticeHom_extending_of_isClosed`: restriction of lattice homomorphisms
  preserving $L_1$ and extension of closed partial lattice homomorphisms to $\mathbf{L}_1^* \to
  \mathbf{L}_2^*$.

## Source correspondence

* Section 1 & Section 2 (`main.tex` lines 79–153):
  - Similarity type $(2, 2)$ and morphism/subalgebra/totality bridge:
    `PartialLattice.latticeArity`, `PartialLattice.toOps`, `PartialLattice.homEquivSignatureHom`,
    `PartialLattice.isClosed_homEquivSignatureHom_iff`, `PartialLattice.isoEquivSignatureIso`,
    `PartialLattice.isWeakSubalgebra_toOps_iff`, `PartialLattice.isTotalOps_toOps_iff`.
  - Non-regularity of absorption identities and Lemma 2.2:
    `PartialLattice.absorbJoinTerm`, `PartialLattice.absorbMeetTerm`,
    `PartialLattice.not_isRegularIdentity_absorbJoin`,
    `PartialLattice.not_isRegularIdentity_absorbMeet`,
    `PartialLattice.absorbJoinTerm_satisfiesWeak`, `PartialLattice.absorbMeetTerm_satisfiesWeak`,
    `PartialLattice.absorbJoinTerm_satisfiesStrong_iff`,
    `PartialLattice.absorbMeetTerm_satisfiesStrong_iff`,
    `PartialLattice.isTotal_of_strong_absorption_terms`.
  - Strong distributivity and strong modularity terms:
    `PartialLattice.distribLeftTerm`, `PartialLattice.distribRightTerm`,
    `PartialLattice.IsStronglyDistributive`, `PartialLattice.modularLeftTerm`,
    `PartialLattice.modularRightTerm`, `PartialLattice.IsStronglyModular`.
* Definition 3.1 (`main.tex` lines 276–296): `TwoPointExt`, `TwoPointExt.instPartialOrder`,
  `TwoPointExt.instFintype`, `TwoPointExt.card_eq_of_total`,
  `TwoPointExt.card_eq_of_totalInf_not_totalSup`, `TwoPointExt.card_eq_of_totalSup_not_totalInf`,
  `TwoPointExt.card_eq_of_not_total`.
* Lemma 3.2 (`main.tex` lines 302–323):
  - Lemma 3.2(i): `TwoPointExt.instLattice`.
  - Lemma 3.2(ii): `TwoPointExt.psup_eq_some_iff_sup_eq_coe`,
    `TwoPointExt.pinf_eq_some_iff_inf_eq_coe`.
  - Lemma 3.2(iii): `TwoPointExt.sup_coe_coe_of_nonempty`, `TwoPointExt.sup_coe_coe_of_empty`,
    `TwoPointExt.inf_coe_coe_of_nonempty`, `TwoPointExt.inf_coe_coe_of_empty`.
  - Partial sublattice inclusion and total collapse (`main.tex` lines 298–299):
    `TwoPointExt.coeHom`, `TwoPointExt.isPartialSublattice_range_coe`, `TwoPointExt.isoSelf`.
* Theorem 3.3 (, `main.tex` lines 327–373):
  - Theorem 3.3(i): `TwoPointExt.restrictHom`, `TwoPointExt.coe_restrictHom`.
  - Theorem 3.3(ii): `TwoPointExt.extendClosedHom`, `TwoPointExt.extendClosedHom_apply_coe`,
    `TwoPointExt.exists_latticeHom_extending_of_isClosed`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_06046

/-! ### 1. Section 1–2 partial-algebra signature bridge for partial lattices -/

namespace PartialLattice

/-- The similarity type `(2, 2)` of partial lattices, indexing partial join by `0` and partial
meet by `1`. -/
abbrev latticeArity (_ : Fin 2) : ℕ := 2

/-- Definitional unfolding of `PartialLattice.latticeArity`. -/
theorem latticeArity_def : latticeArity = fun _ ↦ 2 := rfl

/-- The join operation symbol `0 : Fin 2` has arity `2`. -/
@[simp, grind =]
theorem latticeArity_zero : latticeArity 0 = 2 := rfl

/-- The meet operation symbol `1 : Fin 2` has arity `2`. -/
@[simp, grind =]
theorem latticeArity_one : latticeArity 1 = 2 := rfl

/-- View a `PartialLattice L` as a partial algebra of similarity type `(2, 2)` with operation `0`
given by `psup` and operation `1` given by `pinf`. Kept as an explicit definition rather than a
global instance to avoid typeclass diamonds. -/
@[instance_reducible]
def toOps (L : Type*) [PartialLattice L] : PartialSignature.Ops latticeArity L where
  op i args := match i with
    | ⟨0, _⟩ => psup (args 0) (args 1)
    | ⟨1, _⟩ => pinf (args 0) (args 1)

/-- Evaluating operation symbol `0` in `PartialLattice.toOps L` yields `psup (args 0) (args 1)`. -/
@[simp, grind =]
theorem toOps_op_zero {L : Type*} [PartialLattice L] (args : Fin (latticeArity 0) → L) :
    @PartialSignature.Ops.op _ latticeArity L (toOps L) 0 args = psup (args 0) (args 1) := rfl

/-- Evaluating operation symbol `1` in `PartialLattice.toOps L` yields `pinf (args 0) (args 1)`. -/
@[simp, grind =]
theorem toOps_op_one {L : Type*} [PartialLattice L] (args : Fin (latticeArity 1) → L) :
    @PartialSignature.Ops.op _ latticeArity L (toOps L) 1 args = pinf (args 0) (args 1) := rfl

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

section ExplicitBridge

attribute [local instance] toOps

/-- Canonical equivalence between `PartialLatticeHom L₁ L₂` and partial-algebra homomorphisms
`PartialSignature.Hom latticeArity L₁ L₂` under `PartialLattice.toOps`. -/
def homEquivSignatureHom (L₁ L₂ : Type*) [PartialLattice L₁] [PartialLattice L₂] :
    PartialLatticeHom L₁ L₂ ≃ PartialSignature.Hom latticeArity L₁ L₂ where
  toFun h :=
    { toFun := h
      map_op' := fun {i args a} ha ↦ by
        rcases fin2_cases i with rfl | rfl
        · exact h.map_psup ha
        · exact h.map_pinf ha }
  invFun h :=
    { toFun := h
      map_psup' := fun {a b c} hab ↦ h.map_op (i := 0) (args := ![a, b]) hab
      map_pinf' := fun {a b d} hab ↦ h.map_op (i := 1) (args := ![a, b]) hab }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical equivalence between `PartialLatticeIso L₁ L₂` and partial-algebra isomorphisms
`PartialSignature.Iso latticeArity L₁ L₂` under `PartialLattice.toOps`. -/
def isoEquivSignatureIso (L₁ L₂ : Type*) [PartialLattice L₁] [PartialLattice L₂] :
    PartialLatticeIso L₁ L₂ ≃ PartialSignature.Iso latticeArity L₁ L₂ where
  toFun e :=
    { toEquiv := e.toEquiv
      map_op' := fun i args ↦ by
        rcases fin2_cases i with rfl | rfl
        · exact e.map_psup (args 0) (args 1)
        · exact e.map_pinf (args 0) (args 1) }
  invFun e :=
    { toEquiv := e.toEquiv
      map_psup' := fun a b ↦ e.map_op 0 ![a, b]
      map_pinf' := fun a b ↦ e.map_op 1 ![a, b] }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Under `PartialLattice.toOps`, `L` is a total partial algebra of similarity type `(2, 2)` if
and only if both `psup` and `pinf` are everywhere defined on `L`. -/
theorem isTotalOps_toOps_iff (L : Type*) [PartialLattice L] :
    PartialSignature.IsTotalOps latticeArity L ↔ IsTotalSup L ∧ IsTotalInf L := by
  rw [PartialSignature.isTotalOps_iff, isTotalSup_iff, isTotalInf_iff]
  refine ⟨fun h ↦ ⟨fun x y ↦ h 0 ![x, y], fun x y ↦ h 1 ![x, y]⟩, fun ⟨hs, hi⟩ i args ↦ ?_⟩
  rcases fin2_cases i with rfl | rfl
  · exact hs (args 0) (args 1)
  · exact hi (args 0) (args 1)

end ExplicitBridge

section Bridge

attribute [local instance] toOps

variable {L L₁ L₂ : Type*} [PartialLattice L] [PartialLattice L₁] [PartialLattice L₂]

/-- Evaluating `homEquivSignatureHom L₁ L₂ h` agrees pointwise with `h`. -/
@[simp, grind =]
theorem homEquivSignatureHom_apply (h : PartialLatticeHom L₁ L₂) (x : L₁) :
    homEquivSignatureHom L₁ L₂ h x = h x := rfl

/-- Evaluating `(homEquivSignatureHom L₁ L₂).symm h` agrees pointwise with `h`. -/
@[simp, grind =]
theorem homEquivSignatureHom_symm_apply
    (h : PartialSignature.Hom latticeArity L₁ L₂) (x : L₁) :
    (homEquivSignatureHom L₁ L₂).symm h x = h x := rfl

/-- A partial lattice homomorphism `h` is closed as a partial-algebra homomorphism of type
`(2, 2)` if and only if `h.IsClosed` holds. -/
theorem isClosed_homEquivSignatureHom_iff (h : PartialLatticeHom L₁ L₂) :
    (homEquivSignatureHom L₁ L₂ h).IsClosed ↔ h.IsClosed := by
  rw [PartialSignature.Hom.isClosed_iff, PartialLatticeHom.isClosed_iff]
  refine ⟨fun hcl ↦ ⟨fun a b hab ↦ hcl 0 ![a, b] hab, fun a b hab ↦ hcl 1 ![a, b] hab⟩,
    fun ⟨hsup, hinf⟩ i args hargs ↦ ?_⟩
  rcases fin2_cases i with rfl | rfl
  · exact hsup (args 0) (args 1) hargs
  · exact hinf (args 0) (args 1) hargs

/-- Evaluating `isoEquivSignatureIso L₁ L₂ e` agrees pointwise with `e`. -/
@[simp, grind =]
theorem isoEquivSignatureIso_apply (e : PartialLatticeIso L₁ L₂) (x : L₁) :
    isoEquivSignatureIso L₁ L₂ e x = e x := rfl

/-- Evaluating `(isoEquivSignatureIso L₁ L₂).symm e` agrees pointwise with `e`. -/
@[simp, grind =]
theorem isoEquivSignatureIso_symm_apply
    (e : PartialSignature.Iso latticeArity L₁ L₂) (x : L₁) :
    (isoEquivSignatureIso L₁ L₂).symm e x = e x := rfl

/-- Under `PartialLattice.toOps`, a subset `S : Set L` equipped with `[PartialLattice S]` is a
weak subalgebra of similarity type `(2, 2)` if and only if `S` is a partial sublattice of `L`. -/
theorem isWeakSubalgebra_toOps_iff (S : Set L) [PartialLattice S] :
    PartialSignature.IsWeakSubalgebra latticeArity S ↔ IsPartialSublattice S := by
  rw [PartialSignature.isWeakSubalgebra_iff, isPartialSublattice_iff]
  refine ⟨fun hw ↦ ⟨fun {x y z} h ↦ hw 0 ![x, y] z h, fun {x y z} h ↦ hw 1 ![x, y] z h⟩,
    fun ⟨hsup, hinf⟩ i args a ha ↦ ?_⟩
  rcases fin2_cases i with rfl | rfl
  · exact hsup ha
  · exact hinf ha

end Bridge

/-! ### 2. First-order terms for absorption, strong distributivity, and strong modularity -/

/-- Binary join term `p ∨ q` of similarity type `latticeArity`. -/
def joinTerm {V : Type*} (p q : PartialSignature.Term latticeArity V) :
    PartialSignature.Term latticeArity V :=
  PartialSignature.Term.binApp 0 rfl p q

/-- Binary meet term `p ∧ q` of similarity type `latticeArity`. -/
def meetTerm {V : Type*} (p q : PartialSignature.Term latticeArity V) :
    PartialSignature.Term latticeArity V :=
  PartialSignature.Term.binApp 1 rfl p q

section Terms

attribute [local instance] toOps

@[simp]
private lemma eval_joinTerm {L : Type*} [PartialLattice L] {V : Type*} (ν : V → L)
    (p q : PartialSignature.Term latticeArity V) :
    PartialSignature.Term.eval ν (joinTerm p q) =
      (PartialSignature.Term.eval ν p).bind fun a ↦
        (PartialSignature.Term.eval ν q).bind fun b ↦
          psup a b :=
  PartialSignature.Term.eval_app_eq_bind_of_arity_eq_two (arity := latticeArity) ν 0 rfl ![p, q]

@[simp]
private lemma eval_meetTerm {L : Type*} [PartialLattice L] {V : Type*} (ν : V → L)
    (p q : PartialSignature.Term latticeArity V) :
    PartialSignature.Term.eval ν (meetTerm p q) =
      (PartialSignature.Term.eval ν p).bind fun a ↦
        (PartialSignature.Term.eval ν q).bind fun b ↦
          pinf a b :=
  PartialSignature.Term.eval_app_eq_bind_of_arity_eq_two (arity := latticeArity) ν 1 rfl ![p, q]

@[simp]
private lemma vars_joinTerm {V : Type*} (p q : PartialSignature.Term latticeArity V) :
    (joinTerm p q).vars = p.vars ∪ q.vars :=
  PartialSignature.Term.vars_binApp (arity := latticeArity) 0 rfl p q

@[simp]
private lemma vars_meetTerm {V : Type*} (p q : PartialSignature.Term latticeArity V) :
    (meetTerm p q).vars = p.vars ∪ q.vars :=
  PartialSignature.Term.vars_binApp (arity := latticeArity) 1 rfl p q

/-- The first-order join-absorption term $(x \vee y) \wedge x$ over variables `x = 0, y = 1, z = 2`.
-/
def absorbJoinTerm : PartialSignature.Term latticeArity (Fin 3) :=
  meetTerm (joinTerm (.var 0) (.var 1)) (.var 0)

/-- The first-order meet-absorption term $(x \wedge y) \vee x$ over variables `x = 0, y = 1, z = 2`.
-/
def absorbMeetTerm : PartialSignature.Term latticeArity (Fin 3) :=
  joinTerm (meetTerm (.var 0) (.var 1)) (.var 0)

/-- The join-absorption identity $(x \vee y) \wedge x \approx x$ is not regular because `y = 1`
occurs on the left-hand side but not on the right-hand side. -/
theorem not_isRegularIdentity_absorbJoin :
    ¬ absorbJoinTerm.IsRegularIdentity (.var 0) := by
  rw [PartialSignature.Term.isRegularIdentity_iff]
  intro hvars
  have hmem : (1 : Fin 3) ∈ absorbJoinTerm.vars := by simp [absorbJoinTerm]
  rw [hvars] at hmem
  simp at hmem

/-- The meet-absorption identity $(x \wedge y) \vee x \approx x$ is not regular because `y = 1`
occurs on the left-hand side but not on the right-hand side. -/
theorem not_isRegularIdentity_absorbMeet :
    ¬ absorbMeetTerm.IsRegularIdentity (.var 0) := by
  rw [PartialSignature.Term.isRegularIdentity_iff]
  intro hvars
  have hmem : (1 : Fin 3) ∈ absorbMeetTerm.vars := by simp [absorbMeetTerm]
  rw [hvars] at hmem
  simp at hmem

/-- Every partial lattice satisfies the weak join-absorption identity
$(x \vee y) \wedge x \stackrel{w}{\approx} x$. -/
theorem absorbJoinTerm_satisfiesWeak (L : Type*) [PartialLattice L] :
    PartialSignature.Term.SatisfiesWeak L absorbJoinTerm (.var 0) := by
  rw [PartialSignature.Term.satisfiesWeak_iff]
  intro ν a b ha hb
  simp only [absorbJoinTerm, eval_meetTerm, eval_joinTerm, PartialSignature.Term.eval_var,
    Option.bind_some, Option.some.injEq] at ha hb
  exact (psup_bind_pinf_self (ν 0) (ν 1) ha).trans hb

/-- Every partial lattice satisfies the weak meet-absorption identity
$(x \wedge y) \vee x \stackrel{w}{\approx} x$. -/
theorem absorbMeetTerm_satisfiesWeak (L : Type*) [PartialLattice L] :
    PartialSignature.Term.SatisfiesWeak L absorbMeetTerm (.var 0) := by
  rw [PartialSignature.Term.satisfiesWeak_iff]
  intro ν a b ha hb
  simp only [absorbMeetTerm, eval_joinTerm, eval_meetTerm, PartialSignature.Term.eval_var,
    Option.bind_some, Option.some.injEq] at ha hb
  exact (pinf_bind_psup_self (ν 0) (ν 1) ha).trans hb

end Terms

/-- Satisfaction of the strong join-absorption identity
$(x \vee y) \wedge x \stackrel{s}{\approx} x$ in `L` is equivalent to
`(psup x y).bind (pinf · x) = some x` for all `x, y : L`. -/
theorem absorbJoinTerm_satisfiesStrong_iff (L : Type*) [PartialLattice L] :
    @PartialSignature.Term.SatisfiesStrong (Fin 2) latticeArity (Fin 3) L (toOps L)
      absorbJoinTerm (.var 0) ↔
      ∀ x y : L, (psup x y).bind (pinf · x) = some x := by
  rw [PartialSignature.Term.satisfiesStrong_def]
  exact ⟨fun h x y ↦ by simpa [absorbJoinTerm] using h ![x, y, x],
    fun h ν ↦ by simpa [absorbJoinTerm] using h (ν 0) (ν 1)⟩

/-- Satisfaction of the strong meet-absorption identity
$(x \wedge y) \vee x \stackrel{s}{\approx} x$ in `L` is equivalent to
`(pinf x y).bind (psup · x) = some x` for all `x, y : L`. -/
theorem absorbMeetTerm_satisfiesStrong_iff (L : Type*) [PartialLattice L] :
    @PartialSignature.Term.SatisfiesStrong (Fin 2) latticeArity (Fin 3) L (toOps L)
      absorbMeetTerm (.var 0) ↔
      ∀ x y : L, (pinf x y).bind (psup · x) = some x := by
  rw [PartialSignature.Term.satisfiesStrong_def]
  exact ⟨fun h x y ↦ by simpa [absorbMeetTerm] using h ![x, y, x],
    fun h ν ↦ by simpa [absorbMeetTerm] using h (ν 0) (ν 1)⟩

/-- If a partial lattice satisfies both strong absorption terms `absorbJoinTerm` and
`absorbMeetTerm`, then both `psup` and `pinf` are total operations on `L`. -/
theorem isTotal_of_strong_absorption_terms {L : Type*} [PartialLattice L]
    (hjoin : @PartialSignature.Term.SatisfiesStrong (Fin 2) latticeArity (Fin 3) L (toOps L)
      absorbJoinTerm (.var 0))
    (hmeet : @PartialSignature.Term.SatisfiesStrong (Fin 2) latticeArity (Fin 3) L (toOps L)
      absorbMeetTerm (.var 0)) :
    IsTotalSup L ∧ IsTotalInf L :=
  isTotal_of_strong_absorption ((absorbJoinTerm_satisfiesStrong_iff L).mp hjoin)
    ((absorbMeetTerm_satisfiesStrong_iff L).mp hmeet)

/-- Left-hand distributivity term $x \wedge (y \vee z)$ over `Fin 3` (`x = 0, y = 1, z = 2`). -/
def distribLeftTerm : PartialSignature.Term latticeArity (Fin 3) :=
  meetTerm (.var 0) (joinTerm (.var 1) (.var 2))

/-- Right-hand distributivity term $(x \wedge y) \vee (x \wedge z)$ over `Fin 3`
(`x = 0, y = 1, z = 2`). -/
def distribRightTerm : PartialSignature.Term latticeArity (Fin 3) :=
  joinTerm (meetTerm (.var 0) (.var 1)) (meetTerm (.var 0) (.var 2))

/-- A partial lattice `L` is *strongly distributive* if it satisfies the strong identity
$x \wedge (y \vee z) \stackrel{s}{\approx} (x \wedge y) \vee (x \wedge z)$. -/
def IsStronglyDistributive (L : Type*) [PartialLattice L] : Prop :=
  @PartialSignature.Term.SatisfiesStrong (Fin 2) latticeArity (Fin 3) L (toOps L)
    distribLeftTerm distribRightTerm

/-- Definitional unfolding of `PartialLattice.IsStronglyDistributive`. -/
theorem isStronglyDistributive_def (L : Type*) [PartialLattice L] :
    IsStronglyDistributive L =
      @PartialSignature.Term.SatisfiesStrong (Fin 2) latticeArity (Fin 3) L (toOps L)
        distribLeftTerm distribRightTerm := rfl

/-- Explicit `Option.bind` characterization of `PartialLattice.IsStronglyDistributive`. -/
theorem isStronglyDistributive_iff {L : Type*} [PartialLattice L] :
    IsStronglyDistributive L ↔
      ∀ x y z : L,
        (psup y z).bind (pinf x ·) =
          (pinf x y).bind fun a ↦ (pinf x z).bind fun b ↦ psup a b := by
  rw [isStronglyDistributive_def, PartialSignature.Term.satisfiesStrong_def]
  exact ⟨fun h x y z ↦ by simpa [distribLeftTerm, distribRightTerm] using h ![x, y, z],
    fun h ν ↦ by simpa [distribLeftTerm, distribRightTerm] using h (ν 0) (ν 1) (ν 2)⟩

/-- Left-hand modularity term $(x \wedge z) \vee (y \wedge z)$ over `Fin 3`
(`x = 0, y = 1, z = 2`). -/
def modularLeftTerm : PartialSignature.Term latticeArity (Fin 3) :=
  joinTerm (meetTerm (.var 0) (.var 2)) (meetTerm (.var 1) (.var 2))

/-- Right-hand modularity term $((x \wedge z) \vee y) \wedge z$ over `Fin 3`
(`x = 0, y = 1, z = 2`). -/
def modularRightTerm : PartialSignature.Term latticeArity (Fin 3) :=
  meetTerm (joinTerm (meetTerm (.var 0) (.var 2)) (.var 1)) (.var 2)

/-- A partial lattice `L` is *strongly modular* if it satisfies the strong identity
$(x \wedge z) \vee (y \wedge z) \stackrel{s}{\approx} ((x \wedge z) \vee y) \wedge z$. -/
def IsStronglyModular (L : Type*) [PartialLattice L] : Prop :=
  @PartialSignature.Term.SatisfiesStrong (Fin 2) latticeArity (Fin 3) L (toOps L)
    modularLeftTerm modularRightTerm

/-- Definitional unfolding of `PartialLattice.IsStronglyModular`. -/
theorem isStronglyModular_def (L : Type*) [PartialLattice L] :
    IsStronglyModular L =
      @PartialSignature.Term.SatisfiesStrong (Fin 2) latticeArity (Fin 3) L (toOps L)
        modularLeftTerm modularRightTerm := rfl

/-- Explicit `Option.bind` characterization of `PartialLattice.IsStronglyModular`. -/
theorem isStronglyModular_iff {L : Type*} [PartialLattice L] :
    IsStronglyModular L ↔
      ∀ x y z : L,
        ((pinf x z).bind fun a ↦ (pinf y z).bind fun b ↦ psup a b) =
          ((pinf x z).bind (psup · y)).bind (pinf · z) := by
  rw [isStronglyModular_def, PartialSignature.Term.satisfiesStrong_def]
  exact ⟨fun h x y z ↦ by simpa [modularLeftTerm, modularRightTerm] using h ![x, y, z],
    fun h ν ↦ by simpa [modularLeftTerm, modularRightTerm] using h (ν 0) (ν 1) (ν 2)⟩

end PartialLattice

/-! ### 3. Two-point extension of a partial lattice -/

/-- Carrier of the *two-point extension* $\mathbf{L}^*$ of a partial lattice `L`: includes
canonical copies `coe x` of all elements `x : L`, adjoins a new bottom element `bot h` if and only
if partial meet is not everywhere defined (`¬ PartialLattice.IsTotalInf L`), and adjoins a new top
element `top h` if and only if partial join is not everywhere defined
(`¬ PartialLattice.IsTotalSup L`). -/
inductive TwoPointExt (L : Type*) [PartialLattice L] : Type _
  /-- Canonical embedding of an element `x : L` into the two-point extension. -/
  | coe (x : L) : TwoPointExt L
  /-- New bottom element $0 \notin L$, present precisely when partial meet is not total. -/
  | bot (h : ¬ PartialLattice.IsTotalInf L) : TwoPointExt L
  /-- New top element $1 \notin L$, present precisely when partial join is not total. -/
  | top (h : ¬ PartialLattice.IsTotalSup L) : TwoPointExt L

namespace TwoPointExt

section Basic

variable {L : Type*} [PartialLattice L]

/-- Injectivity of the canonical embedding `TwoPointExt.coe`. -/
theorem coe_inj {x y : L} : (coe x : TwoPointExt L) = coe y ↔ x = y :=
  ⟨fun h ↦ by injection h, congrArg coe⟩

/-- `TwoPointExt.coe` is injective as a function `L → TwoPointExt L`. -/
theorem coe_injective : Function.Injective (coe : L → TwoPointExt L) :=
  fun _ _ h ↦ coe_inj.mp h

/-- Embedded elements `coe x` are distinct from the adjoined bottom element `bot h`. -/
@[simp]
theorem coe_ne_bot (x : L) (h : ¬ PartialLattice.IsTotalInf L) :
    (coe x : TwoPointExt L) ≠ bot h := by
  intro hEq; cases hEq

/-- The adjoined bottom element `bot h` is distinct from embedded elements `coe x`. -/
@[simp]
theorem bot_ne_coe (h : ¬ PartialLattice.IsTotalInf L) (x : L) :
    (bot h : TwoPointExt L) ≠ coe x := by
  intro hEq; cases hEq

/-- Embedded elements `coe x` are distinct from the adjoined top element `top h`. -/
@[simp]
theorem coe_ne_top (x : L) (h : ¬ PartialLattice.IsTotalSup L) :
    (coe x : TwoPointExt L) ≠ top h := by
  intro hEq; cases hEq

/-- The adjoined top element `top h` is distinct from embedded elements `coe x`. -/
@[simp]
theorem top_ne_coe (h : ¬ PartialLattice.IsTotalSup L) (x : L) :
    (top h : TwoPointExt L) ≠ coe x := by
  intro hEq; cases hEq

/-- The adjoined bottom element `bot hinf` is distinct from the adjoined top element `top hsup`. -/
@[simp]
theorem bot_ne_top (hinf : ¬ PartialLattice.IsTotalInf L) (hsup : ¬ PartialLattice.IsTotalSup L) :
    (bot hinf : TwoPointExt L) ≠ top hsup := by
  intro hEq; cases hEq

/-- The adjoined top element `top hsup` is distinct from the adjoined bottom element `bot hinf`. -/
@[simp]
theorem top_ne_bot (hsup : ¬ PartialLattice.IsTotalSup L) (hinf : ¬ PartialLattice.IsTotalInf L) :
    (top hsup : TwoPointExt L) ≠ bot hinf := by
  intro hEq; cases hEq

/-- Decidable equality on `TwoPointExt L` whenever `L` has decidable equality. -/
instance instDecidableEq [DecidableEq L] : DecidableEq (TwoPointExt L)
  | .coe x, .coe y => decidable_of_iff (x = y) coe_inj.symm
  | .coe x, .bot h => isFalse (coe_ne_bot x h)
  | .coe x, .top h => isFalse (coe_ne_top x h)
  | .bot h, .coe x => isFalse (bot_ne_coe h x)
  | .bot _, .bot _ => isTrue rfl
  | .bot h₁, .top h₂ => isFalse (bot_ne_top h₁ h₂)
  | .top h, .coe x => isFalse (top_ne_coe h x)
  | .top h₁, .bot h₂ => isFalse (top_ne_bot h₁ h₂)
  | .top _, .top _ => isTrue rfl

/-- Canonical sum decomposition of `TwoPointExt L` separating `L`, the optional adjoined bottom,
and the optional adjoined top. -/
def equivSum :
    TwoPointExt L ≃
      L ⊕ (PLift (¬ PartialLattice.IsTotalInf L) ⊕ PLift (¬ PartialLattice.IsTotalSup L)) where
  toFun
    | .coe x => Sum.inl x
    | .bot h => Sum.inr (Sum.inl (PLift.up h))
    | .top h => Sum.inr (Sum.inr (PLift.up h))
  invFun
    | Sum.inl x => .coe x
    | Sum.inr (Sum.inl ⟨h⟩) => .bot h
    | Sum.inr (Sum.inr ⟨h⟩) => .top h
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with x | ⟨h⟩ | ⟨h⟩ <;> rfl

/-- `Fintype` instance on `TwoPointExt L` when `L` is finite and totality of `pinf` and `psup`
are decidable. -/
instance instFintype [Fintype L] [Decidable (PartialLattice.IsTotalInf L)]
    [Decidable (PartialLattice.IsTotalSup L)] : Fintype (TwoPointExt L) :=
  let f1 : Fintype (PLift (¬ PartialLattice.IsTotalInf L)) :=
    if h : ¬ PartialLattice.IsTotalInf L then
      { elems := {PLift.up h}, complete := fun ⟨_⟩ ↦ Finset.mem_singleton_self _ }
    else
      { elems := ∅, complete := fun ⟨hp⟩ ↦ (h hp).elim }
  let f2 : Fintype (PLift (¬ PartialLattice.IsTotalSup L)) :=
    if h : ¬ PartialLattice.IsTotalSup L then
      { elems := {PLift.up h}, complete := fun ⟨_⟩ ↦ Finset.mem_singleton_self _ }
    else
      { elems := ∅, complete := fun ⟨hp⟩ ↦ (h hp).elim }
  @Fintype.ofEquiv _ _ (@instFintypeSum _ _ _ (@instFintypeSum _ _ f1 f2)) equivSum.symm

/-- When both `psup` and `pinf` are everywhere defined on a finite partial lattice `L`,
`TwoPointExt L` has the same cardinality as `L`. -/
theorem card_eq_of_total [Fintype L] [Decidable (PartialLattice.IsTotalInf L)]
    [Decidable (PartialLattice.IsTotalSup L)]
    (hsup : PartialLattice.IsTotalSup L) (hinf : PartialLattice.IsTotalInf L) :
    Fintype.card (TwoPointExt L) = Fintype.card L := by
  have h1 : IsEmpty (PLift (¬ PartialLattice.IsTotalInf L)) := ⟨fun x ↦ x.down hinf⟩
  have h2 : IsEmpty (PLift (¬ PartialLattice.IsTotalSup L)) := ⟨fun x ↦ x.down hsup⟩
  rw [Fintype.card_congr equivSum, Fintype.card_sum, Fintype.card_sum,
    @Fintype.card_eq_zero _ _ h1, @Fintype.card_eq_zero _ _ h2]
  simp

/-- When `pinf` is total but `psup` is not total on a finite partial lattice `L`,
`TwoPointExt L` has cardinality `Fintype.card L + 1`. -/
theorem card_eq_of_totalInf_not_totalSup [Fintype L] [Decidable (PartialLattice.IsTotalInf L)]
    [Decidable (PartialLattice.IsTotalSup L)]
    (hinf : PartialLattice.IsTotalInf L) (hsup : ¬ PartialLattice.IsTotalSup L) :
    Fintype.card (TwoPointExt L) = Fintype.card L + 1 := by
  have h1 : IsEmpty (PLift (¬ PartialLattice.IsTotalInf L)) := ⟨fun x ↦ x.down hinf⟩
  have h2 : Fintype.card (PLift (¬ PartialLattice.IsTotalSup L)) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨PLift.up hsup, fun _ ↦ rfl⟩
  rw [Fintype.card_congr equivSum, Fintype.card_sum, Fintype.card_sum,
    @Fintype.card_eq_zero _ _ h1, h2]

/-- When `psup` is total but `pinf` is not total on a finite partial lattice `L`,
`TwoPointExt L` has cardinality `Fintype.card L + 1`. -/
theorem card_eq_of_totalSup_not_totalInf [Fintype L] [Decidable (PartialLattice.IsTotalInf L)]
    [Decidable (PartialLattice.IsTotalSup L)]
    (hsup : PartialLattice.IsTotalSup L) (hinf : ¬ PartialLattice.IsTotalInf L) :
    Fintype.card (TwoPointExt L) = Fintype.card L + 1 := by
  have h1 : Fintype.card (PLift (¬ PartialLattice.IsTotalInf L)) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨PLift.up hinf, fun _ ↦ rfl⟩
  have h2 : IsEmpty (PLift (¬ PartialLattice.IsTotalSup L)) := ⟨fun x ↦ x.down hsup⟩
  rw [Fintype.card_congr equivSum, Fintype.card_sum, Fintype.card_sum,
    h1, @Fintype.card_eq_zero _ _ h2]

/-- When neither `psup` nor `pinf` is everywhere defined on a finite partial lattice `L`,
`TwoPointExt L` has cardinality `Fintype.card L + 2`. -/
theorem card_eq_of_not_total [Fintype L] [Decidable (PartialLattice.IsTotalInf L)]
    [Decidable (PartialLattice.IsTotalSup L)]
    (hinf : ¬ PartialLattice.IsTotalInf L) (hsup : ¬ PartialLattice.IsTotalSup L) :
    Fintype.card (TwoPointExt L) = Fintype.card L + 2 := by
  have h1 : Fintype.card (PLift (¬ PartialLattice.IsTotalInf L)) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨PLift.up hinf, fun _ ↦ rfl⟩
  have h2 : Fintype.card (PLift (¬ PartialLattice.IsTotalSup L)) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨PLift.up hsup, fun _ ↦ rfl⟩
  rw [Fintype.card_congr equivSum, Fintype.card_sum, Fintype.card_sum, h1, h2]

/-! ### 4. Partial order and lattice structure on `TwoPointExt L` -/

/-- Extended partial order relation $\le^*$ on `TwoPointExt L`: `bot _` is below all elements,
`top _` is above all elements, and `coe x ≤ coe y` holds if and only if `x ≤ y` in `L`. -/
def le : TwoPointExt L → TwoPointExt L → Prop
  | .bot _, _ => True
  | _, .top _ => True
  | .coe x, .coe y => x ≤ y
  | _, _ => False

/-- Canonical `PartialOrder` structure on `TwoPointExt L` extending the induced order of `L`. -/
instance instPartialOrder : PartialOrder (TwoPointExt L) where
  le := le
  le_refl a := by cases a <;> simp [le]
  le_trans a b c := by
    cases a <;> cases b <;> cases c <;>
      simp only [le, false_implies, true_implies, implies_true, imp_self]
    exact le_trans
  le_antisymm a b := by
    cases a <;> cases b <;> simp only [le, false_implies, true_implies, coe_inj]
    exact le_antisymm

/-- The adjoined bottom element `bot h` is below every element of `TwoPointExt L`. -/
@[simp]
theorem bot_le (h : ¬ PartialLattice.IsTotalInf L) (x : TwoPointExt L) :
    (bot h : TwoPointExt L) ≤ x := trivial

/-- Every element of `TwoPointExt L` is below the adjoined top element `top h`. -/
@[simp]
theorem le_top (x : TwoPointExt L) (h : ¬ PartialLattice.IsTotalSup L) :
    x ≤ (top h : TwoPointExt L) := by
  cases x <;> trivial

/-- Order comparison on embedded elements `coe x ≤ coe y` coincides with `x ≤ y` in `L`. -/
@[simp, grind =]
theorem coe_le_coe {x y : L} : (coe x : TwoPointExt L) ≤ coe y ↔ x ≤ y := Iff.rfl

/-- Strict order comparison on embedded elements `coe x < coe y` coincides with `x < y` in `L`. -/
@[simp, grind =]
theorem coe_lt_coe {x y : L} : (coe x : TwoPointExt L) < coe y ↔ x < y := Iff.rfl

/-- No embedded element `coe x` is below the adjoined bottom element `bot h`. -/
@[simp]
theorem not_coe_le_bot (x : L) (h : ¬ PartialLattice.IsTotalInf L) :
    ¬ ((coe x : TwoPointExt L) ≤ bot h) := not_false

/-- The adjoined top element `top h` is never below an embedded element `coe x`. -/
@[simp]
theorem not_top_le_coe (h : ¬ PartialLattice.IsTotalSup L) (x : L) :
    ¬ ((top h : TwoPointExt L) ≤ coe x) := not_false

/-- The adjoined top element `top hsup` is never below the adjoined bottom element `bot hinf`. -/
@[simp]
theorem not_top_le_bot (hsup : ¬ PartialLattice.IsTotalSup L)
    (hinf : ¬ PartialLattice.IsTotalInf L) :
    ¬ ((top hsup : TwoPointExt L) ≤ bot hinf) := not_false

/-- When `¬ PartialLattice.IsTotalInf L`, `TwoPointExt L` has a bottom element `bot hinf`. -/
@[instance_reducible]
def orderBotOfNotTotalInf (hinf : ¬ PartialLattice.IsTotalInf L) : OrderBot (TwoPointExt L) where
  bot := bot hinf
  bot_le x := bot_le hinf x

/-- When `¬ PartialLattice.IsTotalSup L`, `TwoPointExt L` has a top element `top hsup`. -/
@[instance_reducible]
def orderTopOfNotTotalSup (hsup : ¬ PartialLattice.IsTotalSup L) : OrderTop (TwoPointExt L) where
  top := top hsup
  le_top x := le_top x hsup

/-- Witness that `psup a b = none` implies `¬ PartialLattice.IsTotalSup L`. -/
theorem not_isTotalSup_of_psup_eq_none {a b : L} (h : PartialLattice.psup a b = none) :
    ¬ PartialLattice.IsTotalSup L := by
  intro htot
  have his := htot a b
  rw [h] at his; cases his

/-- Witness that `pinf a b = none` implies `¬ PartialLattice.IsTotalInf L`. -/
theorem not_isTotalInf_of_pinf_eq_none {a b : L} (h : PartialLattice.pinf a b = none) :
    ¬ PartialLattice.IsTotalInf L := by
  intro htot
  have his := htot a b
  rw [h] at his; cases his

/-- Binary supremum on `TwoPointExt L`: extends `psup a b` by mapping undefined joins to `top _`
and treating `bot _` as identity and `top _` as absorbing. -/
def sup : TwoPointExt L → TwoPointExt L → TwoPointExt L
  | .bot _, y => y
  | x, .bot _ => x
  | .top h, _ => .top h
  | _, .top h => .top h
  | .coe a, .coe b =>
    match h : PartialLattice.psup a b with
    | some c => .coe c
    | none => .top (not_isTotalSup_of_psup_eq_none h)

/-- Binary infimum on `TwoPointExt L`: extends `pinf a b` by mapping undefined meets to `bot _`
and treating `top _` as identity and `bot _` as absorbing. -/
def inf : TwoPointExt L → TwoPointExt L → TwoPointExt L
  | .top _, y => y
  | x, .top _ => x
  | .bot h, _ => .bot h
  | _, .bot h => .bot h
  | .coe a, .coe b =>
    match h : PartialLattice.pinf a b with
    | some d => .coe d
    | none => .bot (not_isTotalInf_of_pinf_eq_none h)

/-- The two-point extension `TwoPointExt L` is a lattice under its extended order. -/
instance instLattice : Lattice (TwoPointExt L) where
  sup := sup
  le_sup_left x y := by
    cases x with
    | bot h => exact bot_le h _
    | top h => cases y <;> exact le_rfl
    | coe a =>
      cases y with
      | bot _ => exact le_rfl
      | top h => exact le_top _ h
      | coe b =>
        dsimp [sup]
        split
        next c hc =>
          exact coe_le_coe.mpr (PartialLattice.le_iff_psup.mpr
            (PartialLattice.psup_left_of_psup_eq_some hc))
        next => exact le_top _ _
  le_sup_right x y := by
    cases y with
    | bot h => exact bot_le h _
    | top h => cases x <;> exact le_rfl
    | coe b =>
      cases x with
      | bot _ => exact le_rfl
      | top h => exact le_top _ h
      | coe a =>
        dsimp [sup]
        split
        next c hc =>
          exact coe_le_coe.mpr (PartialLattice.le_iff_psup.mpr
            (PartialLattice.psup_right_of_psup_eq_some hc))
        next => exact le_top _ _
  sup_le x y z hxz hyz := by
    cases x with
    | bot _ => simpa [sup] using hyz
    | top h =>
      have htop : z = top h := le_antisymm (le_top z h) hxz
      subst htop; exact le_top _ h
    | coe a =>
      cases y with
      | bot _ => simpa [sup] using hxz
      | top h =>
        have htop : z = top h := le_antisymm (le_top z h) hyz
        subst htop; exact le_top _ h
      | coe b =>
        cases z with
        | bot _ => exact (not_coe_le_bot a _ hxz).elim
        | top h => exact le_top _ h
        | coe c =>
          have hne : (Order.pairUpperBounds a b).Nonempty :=
            ⟨c, coe_le_coe.mp hxz, coe_le_coe.mp hyz⟩
          obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp
            (PartialLattice.psup_isSome_iff_nonempty.mpr hne)
          have hleast := PartialLattice.psup_eq_some_iff_isLeast.mp hu
          dsimp [sup]
          split
          next u' hu' =>
            have huEq : u' = u := Option.some.inj (hu'.symm.trans hu)
            subst huEq
            exact coe_le_coe.mpr (hleast.2 ⟨coe_le_coe.mp hxz, coe_le_coe.mp hyz⟩)
          next hnone => rw [hu] at hnone; cases hnone
  inf := inf
  inf_le_left x y := by
    cases x with
    | top h => exact le_top _ h
    | bot h => cases y <;> exact le_rfl
    | coe a =>
      cases y with
      | top _ => exact le_rfl
      | bot h => exact bot_le h _
      | coe b =>
        dsimp [inf]
        split
        next d hd =>
          rw [coe_le_coe, PartialLattice.le_iff_pinf, PartialLattice.pinf_comm]
          exact PartialLattice.pinf_left_of_pinf_eq_some hd
        next => exact bot_le _ _
  inf_le_right x y := by
    cases y with
    | top h => exact le_top _ h
    | bot h => cases x <;> exact le_rfl
    | coe b =>
      cases x with
      | top _ => exact le_rfl
      | bot h => exact bot_le h _
      | coe a =>
        dsimp [inf]
        split
        next d hd =>
          rw [coe_le_coe, PartialLattice.le_iff_pinf, PartialLattice.pinf_comm]
          exact PartialLattice.pinf_right_of_pinf_eq_some hd
        next => exact bot_le _ _
  le_inf x y z hxy hxz := by
    cases y with
    | top _ => simpa [inf] using hxz
    | bot h =>
      have hbot : x = bot h := le_antisymm hxy (bot_le h x)
      subst hbot; exact bot_le h _
    | coe b =>
      cases z with
      | top _ => simpa [inf] using hxy
      | bot h =>
        have hbot : x = bot h := le_antisymm hxz (bot_le h x)
        subst hbot; exact bot_le h _
      | coe c =>
        cases x with
        | top _ => exact (not_top_le_coe _ b hxy).elim
        | bot h => exact bot_le h _
        | coe a =>
          have hne : (Order.pairLowerBounds b c).Nonempty :=
            ⟨a, coe_le_coe.mp hxy, coe_le_coe.mp hxz⟩
          obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp
            (PartialLattice.pinf_isSome_iff_nonempty.mpr hne)
          have hgreat := PartialLattice.pinf_eq_some_iff_isGreatest.mp hu
          dsimp [inf]
          split
          next u' hu' =>
            have huEq : u' = u := Option.some.inj (hu'.symm.trans hu)
            subst huEq
            exact coe_le_coe.mpr (hgreat.2 ⟨coe_le_coe.mp hxy, coe_le_coe.mp hxz⟩)
          next hnone => rw [hu] at hnone; cases hnone

/-- Left absorption of `bot _` under join in `TwoPointExt L`. -/
@[simp, grind =]
theorem sup_bot_left (h : ¬ PartialLattice.IsTotalInf L) (x : TwoPointExt L) :
    (bot h : TwoPointExt L) ⊔ x = x := rfl

/-- Right absorption of `bot _` under join in `TwoPointExt L`. -/
theorem sup_bot_right (x : TwoPointExt L) (h : ¬ PartialLattice.IsTotalInf L) :
    x ⊔ (bot h : TwoPointExt L) = x := by
  cases x <;> rfl

/-- Left dominance of `top _` under join in `TwoPointExt L`. -/
theorem sup_top_left (h : ¬ PartialLattice.IsTotalSup L) (x : TwoPointExt L) :
    (top h : TwoPointExt L) ⊔ x = top h := by
  cases x <;> rfl

/-- Right dominance of `top _` under join in `TwoPointExt L`. -/
theorem sup_top_right (x : TwoPointExt L) (h : ¬ PartialLattice.IsTotalSup L) :
    x ⊔ (top h : TwoPointExt L) = top h := by
  cases x <;> rfl

/-- Left dominance of `bot _` under meet in `TwoPointExt L`. -/
theorem inf_bot_left (h : ¬ PartialLattice.IsTotalInf L) (x : TwoPointExt L) :
    (bot h : TwoPointExt L) ⊓ x = bot h := by
  cases x <;> rfl

/-- Right dominance of `bot _` under meet in `TwoPointExt L`. -/
theorem inf_bot_right (x : TwoPointExt L) (h : ¬ PartialLattice.IsTotalInf L) :
    x ⊓ (bot h : TwoPointExt L) = bot h := by
  cases x <;> rfl

/-- Left absorption of `top _` under meet in `TwoPointExt L`. -/
@[simp, grind =]
theorem inf_top_left (h : ¬ PartialLattice.IsTotalSup L) (x : TwoPointExt L) :
    (top h : TwoPointExt L) ⊓ x = x := rfl

/-- Right absorption of `top _` under meet in `TwoPointExt L`. -/
theorem inf_top_right (x : TwoPointExt L) (h : ¬ PartialLattice.IsTotalSup L) :
    x ⊓ (top h : TwoPointExt L) = x := by
  cases x <;> rfl

/-- When `psup a b = some c`, the join `coe a ⊔ coe b` in `TwoPointExt L` equals `coe c`. -/
@[simp]
theorem sup_coe_coe_of_psup_eq_some {a b c : L} (h : PartialLattice.psup a b = some c) :
    (coe a : TwoPointExt L) ⊔ coe b = coe c := by
  change sup (.coe a) (.coe b) = .coe c
  dsimp [sup]
  split
  next c' hc' => rw [h] at hc'; exact congrArg coe (Option.some.inj hc'.symm)
  next hnone => rw [h] at hnone; cases hnone

/-- When `psup a b = none`, the join `coe a ⊔ coe b` in `TwoPointExt L` equals `top htop`. -/
theorem sup_coe_coe_of_psup_eq_none {a b : L} (h : PartialLattice.psup a b = none)
    (htop : ¬ PartialLattice.IsTotalSup L := not_isTotalSup_of_psup_eq_none h) :
    (coe a : TwoPointExt L) ⊔ coe b = top htop := by
  change sup (.coe a) (.coe b) = .top htop
  dsimp [sup]
  split
  next c hc => rw [h] at hc; cases hc
  next => rfl

/-- When `pinf a b = some d`, the meet `coe a ⊓ coe b` in `TwoPointExt L` equals `coe d`. -/
@[simp]
theorem inf_coe_coe_of_pinf_eq_some {a b d : L} (h : PartialLattice.pinf a b = some d) :
    (coe a : TwoPointExt L) ⊓ coe b = coe d := by
  change inf (.coe a) (.coe b) = .coe d
  dsimp [inf]
  split
  next d' hd' => rw [h] at hd'; exact congrArg coe (Option.some.inj hd'.symm)
  next hnone => rw [h] at hnone; cases hnone

/-- When `pinf a b = none`, the meet `coe a ⊓ coe b` in `TwoPointExt L` equals `bot hbot`. -/
theorem inf_coe_coe_of_pinf_eq_none {a b : L} (h : PartialLattice.pinf a b = none)
    (hbot : ¬ PartialLattice.IsTotalInf L := not_isTotalInf_of_pinf_eq_none h) :
    (coe a : TwoPointExt L) ⊓ coe b = bot hbot := by
  change inf (.coe a) (.coe b) = .bot hbot
  dsimp [inf]
  split
  next d hd => rw [h] at hd; cases hd
  next => rfl

/-- Existence equality $a \vee b \stackrel{e}{=} c$ in `L` holds if and only if
`coe a ⊔ coe b = coe c` in `TwoPointExt L`. -/
theorem psup_eq_some_iff_sup_eq_coe {a b c : L} :
    PartialLattice.psup a b = some c ↔ (coe a : TwoPointExt L) ⊔ coe b = coe c := by
  refine ⟨sup_coe_coe_of_psup_eq_some, fun hsup ↦ ?_⟩
  cases h : PartialLattice.psup a b with
  | some c' => rw [sup_coe_coe_of_psup_eq_some h, coe_inj] at hsup; rw [hsup]
  | none => rw [sup_coe_coe_of_psup_eq_none h] at hsup; exact (top_ne_coe _ _ hsup).elim

/-- Existence equality $a \wedge b \stackrel{e}{=} d$ in `L` holds if and only if
`coe a ⊓ coe b = coe d` in `TwoPointExt L`. -/
theorem pinf_eq_some_iff_inf_eq_coe {a b d : L} :
    PartialLattice.pinf a b = some d ↔ (coe a : TwoPointExt L) ⊓ coe b = coe d := by
  refine ⟨inf_coe_coe_of_pinf_eq_some, fun hinf ↦ ?_⟩
  cases h : PartialLattice.pinf a b with
  | some d' => rw [inf_coe_coe_of_pinf_eq_some h, coe_inj] at hinf; rw [hinf]
  | none => rw [inf_coe_coe_of_pinf_eq_none h] at hinf; exact (bot_ne_coe _ _ hinf).elim

/-- When $U(a, b) \ne \emptyset$ in `L`, `psup a b` is defined with some value `c` and
`coe a ⊔ coe b = coe c` in `TwoPointExt L`. -/
theorem sup_coe_coe_of_nonempty {a b : L} (hne : (Order.pairUpperBounds a b).Nonempty) :
    ∃ c : L, PartialLattice.psup a b = some c ∧ (coe a : TwoPointExt L) ⊔ coe b = coe c := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (PartialLattice.psup_isSome_iff_nonempty.mpr hne)
  exact ⟨c, hc, sup_coe_coe_of_psup_eq_some hc⟩

/-- When $U(a, b) = \emptyset$ in `L`, `coe a ⊔ coe b` equals the adjoined top element in
`TwoPointExt L`. -/
theorem sup_coe_coe_of_empty {a b : L} (hemp : Order.pairUpperBounds a b = ∅)
    (htop : ¬ PartialLattice.IsTotalSup L :=
      not_isTotalSup_of_psup_eq_none (PartialLattice.psup_eq_none_iff_empty.mpr hemp)) :
    (coe a : TwoPointExt L) ⊔ coe b = top htop :=
  sup_coe_coe_of_psup_eq_none (PartialLattice.psup_eq_none_iff_empty.mpr hemp) htop

/-- When $L(a, b) \ne \emptyset$ in `L`, `pinf a b` is defined with some value `d` and
`coe a ⊓ coe b = coe d` in `TwoPointExt L`. -/
theorem inf_coe_coe_of_nonempty {a b : L} (hne : (Order.pairLowerBounds a b).Nonempty) :
    ∃ d : L, PartialLattice.pinf a b = some d ∧ (coe a : TwoPointExt L) ⊓ coe b = coe d := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (PartialLattice.pinf_isSome_iff_nonempty.mpr hne)
  exact ⟨d, hd, inf_coe_coe_of_pinf_eq_some hd⟩

/-- When $L(a, b) = \emptyset$ in `L`, `coe a ⊓ coe b` equals the adjoined bottom element in
`TwoPointExt L`. -/
theorem inf_coe_coe_of_empty {a b : L} (hemp : Order.pairLowerBounds a b = ∅)
    (hbot : ¬ PartialLattice.IsTotalInf L :=
      not_isTotalInf_of_pinf_eq_none (PartialLattice.pinf_eq_none_iff_empty.mpr hemp)) :
    (coe a : TwoPointExt L) ⊓ coe b = bot hbot :=
  inf_coe_coe_of_pinf_eq_none (PartialLattice.pinf_eq_none_iff_empty.mpr hemp) hbot

/-- Canonical partial-lattice homomorphism embedding `L` into `TwoPointExt L` (equipped with
`PartialLattice.ofLattice (TwoPointExt L)`). -/
def coeHom : @PartialLatticeHom L (TwoPointExt L) _ (PartialLattice.ofLattice (TwoPointExt L)) :=
  @PartialLatticeHom.mk L (TwoPointExt L) _ (PartialLattice.ofLattice (TwoPointExt L))
    coe (fun hab ↦ by simp [sup_coe_coe_of_psup_eq_some hab])
    (fun hab ↦ by simp [inf_coe_coe_of_pinf_eq_some hab])

/-- Evaluating `TwoPointExt.coeHom` yields `TwoPointExt.coe`. -/
@[simp, grind =]
theorem coeHom_apply (x : L) : coeHom x = coe x := rfl

/-- Canonical equivalence between `L` and the embedded range `Set.range coe ⊆ TwoPointExt L`. -/
noncomputable def rangeEquiv : L ≃ Set.range (coe : L → TwoPointExt L) :=
  Equiv.ofInjective coe coe_injective

/-- Transported `PartialLattice` structure on the embedded copy `Set.range coe ⊆ TwoPointExt L`. -/
@[instance_reducible]
noncomputable def partialLatticeRangeCoe :
    PartialLattice (Set.range (coe : L → TwoPointExt L)) where
  psup x y := (PartialLattice.psup (rangeEquiv.symm x) (rangeEquiv.symm y)).map rangeEquiv
  pinf x y := (PartialLattice.pinf (rangeEquiv.symm x) (rangeEquiv.symm y)).map rangeEquiv
  psup_idem x := by simp
  pinf_idem x := by simp
  psup_comm x y := congrArg (Option.map rangeEquiv)
    (PartialLattice.psup_comm (rangeEquiv.symm x) (rangeEquiv.symm y))
  pinf_comm x y := congrArg (Option.map rangeEquiv)
    (PartialLattice.pinf_comm (rangeEquiv.symm x) (rangeEquiv.symm y))
  psup_assoc x y z := by
    have hassoc := PartialLattice.psup_assoc (rangeEquiv.symm x) (rangeEquiv.symm y)
      (rangeEquiv.symm z)
    cases hxy : PartialLattice.psup (rangeEquiv.symm x) (rangeEquiv.symm y) <;>
      cases hyz : PartialLattice.psup (rangeEquiv.symm y) (rangeEquiv.symm z) <;>
      simp [hxy, hyz] at hassoc ⊢ <;>
      simp [← hassoc]
  pinf_assoc x y z := by
    have hassoc := PartialLattice.pinf_assoc (rangeEquiv.symm x) (rangeEquiv.symm y)
      (rangeEquiv.symm z)
    cases hxy : PartialLattice.pinf (rangeEquiv.symm x) (rangeEquiv.symm y) <;>
      cases hyz : PartialLattice.pinf (rangeEquiv.symm y) (rangeEquiv.symm z) <;>
      simp [hxy, hyz] at hassoc ⊢ <;>
      simp [← hassoc]
  pinf_of_psup_eq_left {x y} h := by
    rw [Option.map_eq_some_iff] at h ⊢
    rcases h with ⟨w, hw, hwEq⟩
    have hw' : w = rangeEquiv.symm x := rangeEquiv.injective (hwEq.trans
      (rangeEquiv.apply_symm_apply x).symm)
    subst hw'
    exact ⟨rangeEquiv.symm y, PartialLattice.pinf_of_psup_eq_left hw,
      rangeEquiv.apply_symm_apply y⟩
  psup_of_pinf_eq_left {x y} h := by
    rw [Option.map_eq_some_iff] at h ⊢
    rcases h with ⟨w, hw, hwEq⟩
    have hw' : w = rangeEquiv.symm x := rangeEquiv.injective (hwEq.trans
      (rangeEquiv.apply_symm_apply x).symm)
    subst hw'
    exact ⟨rangeEquiv.symm y, PartialLattice.psup_of_pinf_eq_left hw,
      rangeEquiv.apply_symm_apply y⟩

private lemma coe_rangeEquiv_symm (x : Set.range (coe : L → TwoPointExt L)) :
    coe (rangeEquiv.symm x) = x.1 := by
  rcases x with ⟨_, a, rfl⟩
  have hsymm : rangeEquiv.symm ⟨coe a, ⟨a, rfl⟩⟩ = a := rangeEquiv.symm_apply_apply a
  rw [hsymm]

section SublatticeRange

attribute [local instance] partialLatticeRangeCoe

/-- The image `Set.range coe` of `L` inside `TwoPointExt L` is a partial sublattice of
`TwoPointExt L`. -/
theorem isPartialSublattice_range_coe :
    @PartialLattice.IsPartialSublattice (TwoPointExt L)
      (PartialLattice.ofLattice (TwoPointExt L))
      (Set.range (coe : L → TwoPointExt L))
      partialLatticeRangeCoe := by
  refine ⟨fun {x y z} h ↦ ?_, fun {x y z} h ↦ ?_⟩
  · change (PartialLattice.psup (rangeEquiv.symm x) (rangeEquiv.symm y)).map rangeEquiv =
      some z at h
    rw [Option.map_eq_some_iff] at h
    rcases h with ⟨w, hw, hwEq⟩
    have hw' : w = rangeEquiv.symm z := rangeEquiv.injective (hwEq.trans
      (rangeEquiv.apply_symm_apply z).symm)
    subst hw'
    have hsup := sup_coe_coe_of_psup_eq_some hw
    rw [coe_rangeEquiv_symm x, coe_rangeEquiv_symm y, coe_rangeEquiv_symm z] at hsup
    simp [hsup]
  · change (PartialLattice.pinf (rangeEquiv.symm x) (rangeEquiv.symm y)).map rangeEquiv =
      some z at h
    rw [Option.map_eq_some_iff] at h
    rcases h with ⟨w, hw, hwEq⟩
    have hw' : w = rangeEquiv.symm z := rangeEquiv.injective (hwEq.trans
      (rangeEquiv.apply_symm_apply z).symm)
    subst hw'
    have hinf := inf_coe_coe_of_pinf_eq_some hw
    rw [coe_rangeEquiv_symm x, coe_rangeEquiv_symm y, coe_rangeEquiv_symm z] at hinf
    simp [hinf]

end SublatticeRange

/-- When both `psup` and `pinf` are everywhere defined on `L`, `L` is canonically isomorphic as a
partial lattice to `TwoPointExt L`. -/
def isoSelf (hsup : PartialLattice.IsTotalSup L) (hinf : PartialLattice.IsTotalInf L) :
    @PartialLatticeIso L (TwoPointExt L) _ (PartialLattice.ofLattice (TwoPointExt L)) :=
  @PartialLatticeIso.mk L (TwoPointExt L) _ (PartialLattice.ofLattice (TwoPointExt L))
    { toFun := coe
      invFun := fun
        | .coe x => x
        | .bot h => (h hinf).elim
        | .top h => (h hsup).elim
      left_inv := fun _ ↦ rfl
      right_inv := fun
        | .coe _ => rfl
        | .bot h => (h hinf).elim
        | .top h => (h hsup).elim }
    (fun a b ↦ by
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hsup a b)
      simp [hc, sup_coe_coe_of_psup_eq_some hc])
    (fun a b ↦ by
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (hinf a b)
      simp [hd, inf_coe_coe_of_pinf_eq_some hd])

/-- Evaluating `TwoPointExt.isoSelf` applies `TwoPointExt.coe`. -/
@[simp, grind =]
theorem isoSelf_apply (hsup : PartialLattice.IsTotalSup L) (hinf : PartialLattice.IsTotalInf L)
    (x : L) : isoSelf hsup hinf x = coe x := rfl

/-- Evaluating the inverse of `TwoPointExt.isoSelf` on `coe x` yields `x`. -/
@[simp]
theorem isoSelf_symm_apply_coe (hsup : PartialLattice.IsTotalSup L)
    (hinf : PartialLattice.IsTotalInf L) (x : L) :
    @PartialLatticeIso.symm L (TwoPointExt L) _ (PartialLattice.ofLattice (TwoPointExt L))
      (isoSelf hsup hinf) (coe x) = x := rfl

end Basic

/-! ### 5. Homomorphism restriction and extension between two-point extensions -/

section Homomorphisms

variable {L₁ L₂ : Type*} [PartialLattice L₁] [PartialLattice L₂]

/-- Restriction of a lattice homomorphism `hstar : LatticeHom (TwoPointExt L₁) (TwoPointExt L₂)`
mapping `L₁` into `L₂` (`∀ x : L₁, ∃ y : L₂, hstar (coe x) = coe y`) to a partial lattice
homomorphism `PartialLatticeHom L₁ L₂`. -/
noncomputable def restrictHom (hstar : LatticeHom (TwoPointExt L₁) (TwoPointExt L₂))
    (hrange : ∀ x : L₁, ∃ y : L₂, hstar (coe x) = coe y) : PartialLatticeHom L₁ L₂ where
  toFun x := (hrange x).choose
  map_psup' {a b c} hab := by
    apply psup_eq_some_iff_sup_eq_coe.mpr
    rw [(hrange a).choose_spec.symm, (hrange b).choose_spec.symm, (hrange c).choose_spec.symm,
      ← map_sup hstar, sup_coe_coe_of_psup_eq_some hab]
  map_pinf' {a b d} hab := by
    apply pinf_eq_some_iff_inf_eq_coe.mpr
    rw [(hrange a).choose_spec.symm, (hrange b).choose_spec.symm, (hrange d).choose_spec.symm,
      ← map_inf hstar, inf_coe_coe_of_pinf_eq_some hab]

/-- Fundamental defining property of `TwoPointExt.restrictHom`: `coe (restrictHom hstar hrange x)`
equals `hstar (coe x)` for every `x : L₁`. -/
@[simp, grind =]
theorem coe_restrictHom (hstar : LatticeHom (TwoPointExt L₁) (TwoPointExt L₂))
    (hrange : ∀ x : L₁, ∃ y : L₂, hstar (coe x) = coe y) (x : L₁) :
    (coe (restrictHom hstar hrange x) : TwoPointExt L₂) = hstar (coe x) :=
  (hrange x).choose_spec.symm

/-- Any partial lattice homomorphism `h : PartialLatticeHom L₁ L₂` agreeing with `hstar` on
`coe x` coincides with `restrictHom hstar hrange`. -/
theorem eq_restrictHom {hstar : LatticeHom (TwoPointExt L₁) (TwoPointExt L₂)}
    {hrange : ∀ x : L₁, ∃ y : L₂, hstar (coe x) = coe y}
    {h : PartialLatticeHom L₁ L₂} (heq : ∀ x : L₁, (coe (h x) : TwoPointExt L₂) = hstar (coe x)) :
    h = restrictHom hstar hrange :=
  PartialLatticeHom.ext fun x ↦ coe_injective ((heq x).trans (coe_restrictHom hstar hrange x).symm)

/-- If `h : PartialLatticeHom L₁ L₂` is closed and `pinf` is not total on `L₁`, then `pinf` is
not total on `L₂`. -/
theorem not_isTotalInf_codomain_of_isClosed {h : PartialLatticeHom L₁ L₂} (hh : h.IsClosed)
    (hinf : ¬ PartialLattice.IsTotalInf L₁) :
    ¬ PartialLattice.IsTotalInf L₂ :=
  fun htot ↦ hinf fun x y ↦ hh.2 x y (htot (h x) (h y))

/-- If `h : PartialLatticeHom L₁ L₂` is closed and `psup` is not total on `L₁`, then `psup` is
not total on `L₂`. -/
theorem not_isTotalSup_codomain_of_isClosed {h : PartialLatticeHom L₁ L₂} (hh : h.IsClosed)
    (hsup : ¬ PartialLattice.IsTotalSup L₁) :
    ¬ PartialLattice.IsTotalSup L₂ :=
  fun htot ↦ hsup fun x y ↦ hh.1 x y (htot (h x) (h y))

/-- Canonical extension of a closed partial lattice homomorphism `h : PartialLatticeHom L₁ L₂`
(`hh : h.IsClosed`) to a lattice homomorphism `LatticeHom (TwoPointExt L₁) (TwoPointExt L₂)`
sending `coe x ↦ coe (h x)`, `bot _ ↦ bot _`, and `top _ ↦ top _`. -/
def extendClosedHom (h : PartialLatticeHom L₁ L₂) (hh : h.IsClosed) :
    LatticeHom (TwoPointExt L₁) (TwoPointExt L₂) where
  toFun
    | .coe x => .coe (h x)
    | .bot hinf => .bot (not_isTotalInf_codomain_of_isClosed hh hinf)
    | .top hsup => .top (not_isTotalSup_codomain_of_isClosed hh hsup)
  map_sup' x y := by
    cases x <;> cases y <;> try rfl
    rename_i a b
    cases hab : PartialLattice.psup a b with
    | some c =>
      rw [sup_coe_coe_of_psup_eq_some hab, sup_coe_coe_of_psup_eq_some (h.map_psup hab)]
    | none =>
      have hab' : PartialLattice.psup (h a) (h b) = none := by
        rw [hh.psup_apply a b, hab]; rfl
      rw [sup_coe_coe_of_psup_eq_none hab, sup_coe_coe_of_psup_eq_none hab']
  map_inf' x y := by
    cases x <;> cases y <;> try rfl
    rename_i a b
    cases hab : PartialLattice.pinf a b with
    | some d =>
      rw [inf_coe_coe_of_pinf_eq_some hab, inf_coe_coe_of_pinf_eq_some (h.map_pinf hab)]
    | none =>
      have hab' : PartialLattice.pinf (h a) (h b) = none := by
        rw [hh.pinf_apply a b, hab]; rfl
      rw [inf_coe_coe_of_pinf_eq_none hab, inf_coe_coe_of_pinf_eq_none hab']

/-- Evaluating `extendClosedHom h hh` on an embedded element `coe x` yields `coe (h x)`. -/
@[simp, grind =]
theorem extendClosedHom_apply_coe (h : PartialLatticeHom L₁ L₂) (hh : h.IsClosed) (x : L₁) :
    extendClosedHom h hh (coe x) = coe (h x) := rfl

/-- Evaluating `extendClosedHom h hh` on the adjoined bottom `bot hinf` yields `bot _`. -/
@[simp, grind =]
theorem extendClosedHom_apply_bot (h : PartialLatticeHom L₁ L₂) (hh : h.IsClosed)
    (hinf : ¬ PartialLattice.IsTotalInf L₁) :
    extendClosedHom h hh (bot hinf) = bot (not_isTotalInf_codomain_of_isClosed hh hinf) := rfl

/-- Evaluating `extendClosedHom h hh` on the adjoined top `top hsup` yields `top _`. -/
@[simp, grind =]
theorem extendClosedHom_apply_top (h : PartialLatticeHom L₁ L₂) (hh : h.IsClosed)
    (hsup : ¬ PartialLattice.IsTotalSup L₁) :
    extendClosedHom h hh (top hsup) = top (not_isTotalSup_codomain_of_isClosed hh hsup) := rfl

/-- Restricting `extendClosedHom h hh` back to `L₁` recovers `h`. -/
theorem restrictHom_extendClosedHom (h : PartialLatticeHom L₁ L₂) (hh : h.IsClosed) :
    restrictHom (extendClosedHom h hh) (fun x ↦ ⟨h x, rfl⟩) = h :=
  (eq_restrictHom fun _ ↦ rfl).symm

/-- Every closed partial lattice homomorphism `h : PartialLatticeHom L₁ L₂` extends to a lattice
homomorphism `hstar : LatticeHom (TwoPointExt L₁) (TwoPointExt L₂)` satisfying
`hstar (coe x) = coe (h x)` for all `x : L₁`. -/
theorem exists_latticeHom_extending_of_isClosed (h : PartialLatticeHom L₁ L₂) (hh : h.IsClosed) :
    ∃ hstar : LatticeHom (TwoPointExt L₁) (TwoPointExt L₂),
      ∀ x : L₁, hstar (coe x) = coe (h x) :=
  ⟨extendClosedHom h hh, fun _ ↦ rfl⟩

end Homomorphisms

end TwoPointExt

end Papers.arxiv_2201_06046
