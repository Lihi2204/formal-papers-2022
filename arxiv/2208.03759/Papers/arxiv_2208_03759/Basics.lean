module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Chajda and Helmut Länger, "Implication in weakly and dually weakly orthomodular lattices",
arXiv:2208.03759, https://arxiv.org/abs/2208.03759 (DOI: 10.1007/978-3-030-52163-9_4).
Original paper copyright (c) 2022 Ivan Chajda and Helmut Länger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Order.Lattice.WeaklyOrthomodular.Basic

/-!
# Basic Definitions and Order Properties of Weakly Orthomodular Lattices

Transparent recalls of the introductory definitions and elementary boundedness properties from
Ivan Chajda and Helmut Länger, *Implication in weakly and dually weakly orthomodular lattices*
(`arXiv:2208.03759`, `main.tex`), backed by
`PaperLib.Order.WeaklyOrthomodular.Basic` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_03759.IsWeaklyOrthomodular`,
  `Papers.arxiv_2208_03759.IsDuallyWeaklyOrthomodular`,
  `Papers.arxiv_2208_03759.IsWeaklyOrthomodularLattice`,
  `Papers.arxiv_2208_03759.IsDuallyWeaklyOrthomodularLattice`,
  `Papers.arxiv_2208_03759.SatisfiesDoubleNegation`: weakly orthomodular lattices, dually weakly
  orthomodular lattices, and the double negation law.
- `Papers.arxiv_2208_03759.existsUnique_isGreatest_of_isWeaklyOrthomodular`,
  `Papers.arxiv_2208_03759.sup_compl_eq_top_of_isWeaklyOrthomodular`,
  `Papers.arxiv_2208_03759.isGreatest_compl_bot_of_isWeaklyOrthomodular`,
  `Papers.arxiv_2208_03759.compl_bot_of_isWeaklyOrthomodular`,
  `Papers.arxiv_2208_03759.existsUnique_isLeast_of_isDuallyWeaklyOrthomodular`,
  `Papers.arxiv_2208_03759.inf_compl_eq_bot_of_isDuallyWeaklyOrthomodular`,
  `Papers.arxiv_2208_03759.isLeast_compl_top_of_isDuallyWeaklyOrthomodular`,
  `Papers.arxiv_2208_03759.compl_top_of_isDuallyWeaklyOrthomodular`: existence of greatest/least
  elements, join/meet complementation identities, and `0' = 1` / `1' = 0`.
- `Papers.arxiv_2208_03759.exists_boundedOrder_and_isComplementation`: a nonempty lattice with a
  unary operation that is both weakly and dually weakly orthomodular is bounded and has a
  complementation.
- `Papers.arxiv_2208_03759.boolProd_weaklyAndDuallyWeakly_witness`: concrete non-vacuity witness
  on `Bool × Bool`.

## Source correspondence

References `main.tex`:
- Definition (`\label{def1}`, lines 80–82): `IsWeaklyOrthomodular`, `IsDuallyWeaklyOrthomodular`,
  `IsWeaklyOrthomodularLattice`, `IsDuallyWeaklyOrthomodularLattice`, `SatisfiesDoubleNegation`.
- Lemma (`\label{lem3}`, lines 86–88): `existsUnique_isGreatest_of_isWeaklyOrthomodular`,
  `sup_compl_eq_top_of_isWeaklyOrthomodular`, `isGreatest_compl_bot_of_isWeaklyOrthomodular`,
  `compl_bot_of_isWeaklyOrthomodular`, `existsUnique_isLeast_of_isDuallyWeaklyOrthomodular`,
  `inf_compl_eq_bot_of_isDuallyWeaklyOrthomodular`,
  `isLeast_compl_top_of_isDuallyWeaklyOrthomodular`,
  `compl_top_of_isDuallyWeaklyOrthomodular`.
- Remark (line 90): `exists_boundedOrder_and_isComplementation`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_03759

open PaperLib (IsComplementation)

section Definitions

/-- A unary operation `c` on a lattice `L` is *weakly orthomodular* if
$(x \sqcap y) \sqcup (x \sqcap c(x \sqcap y)) = x$ for all $x, y \in L$. -/
abbrev IsWeaklyOrthomodular {L : Type*} [Lattice L] (c : L → L) : Prop :=
  PaperLib.IsWeaklyOrthomodular c

/-- A unary operation `c` on a lattice `L` is *dually weakly orthomodular* if
$(x \sqcup y) \sqcap (x \sqcup c(x \sqcup y)) = x$ for all $x, y \in L$. -/
abbrev IsDuallyWeaklyOrthomodular {L : Type*} [Lattice L] (c : L → L) : Prop :=
  PaperLib.IsDuallyWeaklyOrthomodular c

/-- A lattice `L` equipped with a unary operation `ᶜ` is a *weakly orthomodular lattice* if `ᶜ` is
weakly orthomodular. -/
abbrev IsWeaklyOrthomodularLattice (L : Type*) [Lattice L] [Compl L] : Prop :=
  PaperLib.IsWeaklyOrthomodularLattice L

/-- A lattice `L` equipped with a unary operation `ᶜ` is a *dually weakly orthomodular lattice* if
`ᶜ` is dually weakly orthomodular. -/
abbrev IsDuallyWeaklyOrthomodularLattice (L : Type*) [Lattice L] [Compl L] : Prop :=
  PaperLib.IsDuallyWeaklyOrthomodularLattice L

/-- A unary operation `c` on `L` satisfies the *double negation law* if $c(c(x)) = x$ for all
$x \in L$. -/
abbrev SatisfiesDoubleNegation {L : Type*} (c : L → L) : Prop :=
  Function.Involutive c

end Definitions

section BoundednessProperties

/-- Every nonempty weakly orthomodular lattice has a unique greatest element. -/
theorem existsUnique_isGreatest_of_isWeaklyOrthomodular {L : Type*} [Lattice L] [Nonempty L]
    {c : L → L} (hc : IsWeaklyOrthomodular c) :
    ∃! t : L, ∀ y : L, y ≤ t :=
  hc.existsUnique_isGreatest

/-- Every weakly orthomodular lattice with a greatest element satisfies $x \sqcup c(x) = \top$. -/
theorem sup_compl_eq_top_of_isWeaklyOrthomodular {L : Type*} [Lattice L] [OrderTop L]
    {c : L → L} (hc : IsWeaklyOrthomodular c) (x : L) :
    x ⊔ c x = ⊤ :=
  hc.sup_compl_eq_top x

/-- In a weakly orthomodular lattice with a least element `⊥`, `c ⊥` is the greatest element. -/
theorem isGreatest_compl_bot_of_isWeaklyOrthomodular {L : Type*} [Lattice L] [OrderBot L]
    {c : L → L} (hc : IsWeaklyOrthomodular c) :
    ∀ y : L, y ≤ c ⊥ := by
  intro y
  have h := hc.le_sup_self ⊥ y
  rwa [bot_sup_eq] at h

/-- In a bounded weakly orthomodular lattice, $c(\bot) = \top$. -/
theorem compl_bot_of_isWeaklyOrthomodular {L : Type*} [Lattice L] [BoundedOrder L]
    {c : L → L} (hc : IsWeaklyOrthomodular c) :
    c ⊥ = ⊤ :=
  hc.compl_bot

/-- Every nonempty dually weakly orthomodular lattice has a unique least element. -/
theorem existsUnique_isLeast_of_isDuallyWeaklyOrthomodular {L : Type*} [Lattice L] [Nonempty L]
    {c : L → L} (hc : IsDuallyWeaklyOrthomodular c) :
    ∃! b : L, ∀ y : L, b ≤ y :=
  hc.existsUnique_isLeast

/-- Every dually weakly orthomodular lattice with a least element satisfies
$x \sqcap c(x) = \bot$. -/
theorem inf_compl_eq_bot_of_isDuallyWeaklyOrthomodular {L : Type*} [Lattice L] [OrderBot L]
    {c : L → L} (hc : IsDuallyWeaklyOrthomodular c) (x : L) :
    x ⊓ c x = ⊥ :=
  hc.inf_compl_eq_bot x

/-- In a dually weakly orthomodular lattice with a greatest element `⊤`, `c ⊤` is the least
element. -/
theorem isLeast_compl_top_of_isDuallyWeaklyOrthomodular {L : Type*} [Lattice L] [OrderTop L]
    {c : L → L} (hc : IsDuallyWeaklyOrthomodular c) :
    ∀ y : L, c ⊤ ≤ y := by
  intro y
  have h := hc.inf_self_le ⊤ y
  rwa [top_inf_eq] at h

/-- In a bounded dually weakly orthomodular lattice, $c(\top) = \bot$. -/
theorem compl_top_of_isDuallyWeaklyOrthomodular {L : Type*} [Lattice L] [BoundedOrder L]
    {c : L → L} (hc : IsDuallyWeaklyOrthomodular c) :
    c ⊤ = ⊥ :=
  hc.compl_top

/-- A nonempty lattice whose unary operation is both weakly and dually weakly orthomodular admits a
`BoundedOrder` structure for which the operation is a complementation. -/
theorem exists_boundedOrder_and_isComplementation {L : Type*} [Lattice L] [Nonempty L]
    {c : L → L} (hcw : IsWeaklyOrthomodular c) (hcd : IsDuallyWeaklyOrthomodular c) :
    ∃ _ : BoundedOrder L, IsComplementation c := by
  let _ : Compl L := ⟨c⟩
  have _ : PaperLib.IsWeaklyOrthomodularLattice L :=
    PaperLib.IsWeaklyOrthomodularLattice.ofIsWeaklyOrthomodular hcw
  have _ : PaperLib.IsDuallyWeaklyOrthomodularLattice L :=
    PaperLib.IsDuallyWeaklyOrthomodularLattice.ofIsDuallyWeaklyOrthomodular hcd
  let _ : BoundedOrder L := PaperLib.IsWeaklyOrthomodularLattice.toBoundedOrder (L := L)
  exact ⟨inferInstance, PaperLib.IsWeaklyOrthomodularLattice.isComplementation_compl⟩

end BoundednessProperties

section Witness

/-- Concrete joint non-vacuity witness on the nontrivial bounded lattice `Bool × Bool`:
componentwise Boolean negation is weakly orthomodular, dually weakly orthomodular, involutive, and
a complementation. -/
theorem boolProd_weaklyAndDuallyWeakly_witness :
    IsWeaklyOrthomodular (Compl.compl : Bool × Bool → Bool × Bool) ∧
      IsDuallyWeaklyOrthomodular (Compl.compl : Bool × Bool → Bool × Bool) ∧
      SatisfiesDoubleNegation (Compl.compl : Bool × Bool → Bool × Bool) ∧
      IsComplementation (Compl.compl : Bool × Bool → Bool × Bool) :=
  ⟨PaperLib.IsWeaklyOrthomodularLattice.isWeaklyOrthomodular,
    PaperLib.IsDuallyWeaklyOrthomodularLattice.isDuallyWeaklyOrthomodular,
    compl_involutive,
    PaperLib.IsWeaklyOrthomodularLattice.isComplementation_compl⟩

end Witness

end Papers.arxiv_2208_03759
