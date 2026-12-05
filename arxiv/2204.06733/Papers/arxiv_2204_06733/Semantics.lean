module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oleg Grigoriev and Dmitry Zaitsev, "Cyclic Negations and Four-valuedness", arXiv:2204.06733 (v1)
(https://arxiv.org/abs/2204.06733; EPTCS 358, 2022, pp. 216-226, DOI: 10.4204/EPTCS.358.16).
Original paper copyright (c) 2022 Oleg Grigoriev and Dmitry Zaitsev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Order.Lattice.BelnapBilattice

/-!
# Four-Valued Cyclic Negation Semantics ($4\mathcal{Q}$ and $4\mathcal{LQ}$)

This module formalizes the four-valued algebraic and matrix semantics of $\mathbf{CNL}_4^2$ and
$\mathbf{CNLL}_4^2$ from Oleg Grigoriev and Dmitry Zaitsev, *Cyclic Negations and Four-valuedness*
(`arXiv:2204.06733v1`, EPTCS 358, 2022, pp. 216–226):

1. **Truth values, $\mathcal{D}$/$\mathcal{A}$, cyclic negation, and powerset bridge**:
   `Papers.arxiv_2204_06733.FourVal`
   ($\mathscr{U} = \{\mathbf{T}, \mathbf{TU}, \mathbf{FU}, \mathbf{F}\}$),
   designated set $\mathcal{D} = \{\mathbf{T}, \mathbf{TU}\}$ (`FourVal.IsDesignated`,
   `FourVal.designatedSet`), anti-designated set $\mathcal{A} = \{\mathbf{TU}, \mathbf{F}\}$
   (`FourVal.IsAntiDesignated`, `FourVal.antiDesignatedSet`), the four value characterizations,
   order-4 cyclic negation (`FourVal.cyclicNeg`), and the powerset bijection
   `FourVal.toBasisSet : FourVal ≃ Finset BasisVal`.
2. **Lattice reducts $4\mathcal{Q}$ and $4\mathcal{LQ}$**:
   Explicit operations (`qLE`, `qInf`, `qSup`, `qCompl`, `lqLE`, `lqInf`, `lqSup`), the Boolean
   algebra `Papers.arxiv_2204_06733.FourQ` with
   `FourQ.orderIsoBelnapFour : FourQ ≃o BelnapFour` and
   `FourQ.orderIsoDeMorganDiamond : FourQ ≃o DeMorganDiamond`, and the bounded linear order
   `Papers.arxiv_2204_06733.FourLQ` ($\mathbf{FU} < \mathbf{F} < \mathbf{TU} < \mathbf{T}$) with
   `FourLQ.orderIsoFin4 : FourLQ ≃o Fin 4`.
3. **Propositional syntax, valuations, semantic consequence, and truth-set biconditionals**:
   `Papers.arxiv_2204_06733.Formula`, `Formula.iterNeg`, `Formula.map`, `Formula.bind`,
   `Papers.arxiv_2204_06733.CyclicLogic`, `Formula.evalCNL`, `Formula.evalCNLL`, `Formula.eval`,
   `Formula.SemConseq`, all designated/anti-designated biconditionals for both logics, and concrete
   non-vacuity and mutual separation witnesses.

## Main declarations

- `Papers.arxiv_2204_06733.FourVal`, `Papers.arxiv_2204_06733.FourVal.IsDesignated`,
  `Papers.arxiv_2204_06733.FourVal.designatedSet`,
  `Papers.arxiv_2204_06733.FourVal.IsAntiDesignated`,
  `Papers.arxiv_2204_06733.FourVal.antiDesignatedSet`,
  `Papers.arxiv_2204_06733.FourVal.cyclicNeg`,
  `Papers.arxiv_2204_06733.FourVal.cyclicNeg_four`,
  `Papers.arxiv_2204_06733.FourVal.cyclicNeg_bijective`:
  truth values, $\mathcal{D}$/$\mathcal{A}$, and cyclic negation.
- `Papers.arxiv_2204_06733.BasisVal`, `Papers.arxiv_2204_06733.FourVal.toBasisSet`:
  generalized truth-value powerset equivalence with `Finset BasisVal`.
- `Papers.arxiv_2204_06733.FourQ`, `Papers.arxiv_2204_06733.FourQ.instBooleanAlgebra`,
  `Papers.arxiv_2204_06733.FourQ.orderIsoBelnapFour`,
  `Papers.arxiv_2204_06733.FourQ.orderIsoDeMorganDiamond`,
  `Papers.arxiv_2204_06733.FourLQ`, `Papers.arxiv_2204_06733.FourLQ.instLinearOrder`,
  `Papers.arxiv_2204_06733.FourLQ.orderIsoFin4`: algebraic carriers for $4\mathcal{Q}$ and
  $4\mathcal{LQ}$.
- `Papers.arxiv_2204_06733.Formula`, `Papers.arxiv_2204_06733.Formula.iterNeg`,
  `Papers.arxiv_2204_06733.Formula.map`, `Papers.arxiv_2204_06733.Formula.bind`,
  `Papers.arxiv_2204_06733.CyclicLogic`, `Papers.arxiv_2204_06733.Formula.evalCNL`,
  `Papers.arxiv_2204_06733.Formula.evalCNLL`, `Papers.arxiv_2204_06733.Formula.eval`,
  `Papers.arxiv_2204_06733.Formula.SemConseq`: syntax, matrix valuations, and semantic
  consequence.
- `Papers.arxiv_2204_06733.Formula.evalCNL_neg_isDesignated_iff`,
  `Papers.arxiv_2204_06733.Formula.evalCNL_neg_isAntiDesignated_iff`,
  `Papers.arxiv_2204_06733.Formula.evalCNL_conj_isDesignated_iff`,
  `Papers.arxiv_2204_06733.Formula.evalCNL_conj_isAntiDesignated_iff`,
  `Papers.arxiv_2204_06733.Formula.evalCNL_disj_isDesignated_iff`,
  `Papers.arxiv_2204_06733.Formula.evalCNL_disj_isAntiDesignated_iff`,
  `Papers.arxiv_2204_06733.Formula.evalCNLL_conj_isDesignated_iff`,
  `Papers.arxiv_2204_06733.Formula.evalCNLL_disj_isDesignated_iff`,
  `Papers.arxiv_2204_06733.Formula.evalCNLL_neg_isDesignated_iff`,
  `Papers.arxiv_2204_06733.Formula.evalCNLL_neg_isAntiDesignated_iff`,
  `Papers.arxiv_2204_06733.Formula.evalCNLL_conj_isAntiDesignated_iff`,
  `Papers.arxiv_2204_06733.Formula.evalCNLL_disj_isAntiDesignated_iff`,
  `Papers.arxiv_2204_06733.Formula.exists_cnlSemConseq_not_cnllSemConseq`,
  `Papers.arxiv_2204_06733.Formula.exists_cnllSemConseq_not_cnlSemConseq`:
  truth-set characterizations and mutual separation of $\mathbf{CNL}_4^2$ and $\mathbf{CNLL}_4^2$.

## Source correspondence

From `paper36.tex`:

- Section 2.2 (Four-Valued Matrices, Figure , matrices
  $\mathcal{M}^{\mathbf{CNL}_4^2}$ and $\mathcal{M}^{\mathbf{CNLL}_4^2}$, semantic consequence, and
  powerset over $\{\mathbf{T}, \mathbf{U}\}$): `Papers.arxiv_2204_06733.FourVal`,
  `Papers.arxiv_2204_06733.FourVal.IsDesignated`,
  `Papers.arxiv_2204_06733.FourVal.designatedSet`,
  `Papers.arxiv_2204_06733.FourVal.cyclicNeg`, `Papers.arxiv_2204_06733.BasisVal`,
  `Papers.arxiv_2204_06733.FourVal.toBasisSet`, `Papers.arxiv_2204_06733.FourVal.qLE`,
  `Papers.arxiv_2204_06733.FourVal.qInf`, `Papers.arxiv_2204_06733.FourVal.qSup`,
  `Papers.arxiv_2204_06733.FourVal.qCompl`, `Papers.arxiv_2204_06733.FourVal.lqLE`,
  `Papers.arxiv_2204_06733.FourVal.lqInf`, `Papers.arxiv_2204_06733.FourVal.lqSup`,
  `Papers.arxiv_2204_06733.FourQ`, `Papers.arxiv_2204_06733.FourLQ`,
  `Papers.arxiv_2204_06733.Formula`, `Papers.arxiv_2204_06733.CyclicLogic`,
  `Papers.arxiv_2204_06733.Formula.evalCNL`, `Papers.arxiv_2204_06733.Formula.evalCNLL`,
  `Papers.arxiv_2204_06733.Formula.eval`, `Papers.arxiv_2204_06733.Formula.SemConseq`
- Section 3 (, iterated negation and separating schemata):
  `Papers.arxiv_2204_06733.Formula.iterNeg`,
  `Papers.arxiv_2204_06733.Formula.exists_cnlSemConseq_not_cnllSemConseq`,
  `Papers.arxiv_2204_06733.Formula.exists_cnllSemConseq_not_cnlSemConseq`
- Section 4.3 (anti-designated set $\mathcal{A}$, value characterizations, Lemma ):
  `Papers.arxiv_2204_06733.FourVal.IsAntiDesignated`,
  `Papers.arxiv_2204_06733.FourVal.antiDesignatedSet`,
  `Papers.arxiv_2204_06733.FourVal.eq_t_iff`, `Papers.arxiv_2204_06733.FourVal.eq_tu_iff`,
  `Papers.arxiv_2204_06733.FourVal.eq_f_iff`, `Papers.arxiv_2204_06733.FourVal.eq_fu_iff`,
  `Papers.arxiv_2204_06733.Formula.evalCNL_neg_isDesignated_iff`,
  `Papers.arxiv_2204_06733.Formula.evalCNL_neg_isAntiDesignated_iff`,
  `Papers.arxiv_2204_06733.Formula.evalCNL_conj_isDesignated_iff`,
  `Papers.arxiv_2204_06733.Formula.evalCNL_conj_isAntiDesignated_iff`,
  `Papers.arxiv_2204_06733.Formula.evalCNL_disj_isDesignated_iff`,
  `Papers.arxiv_2204_06733.Formula.evalCNL_disj_isAntiDesignated_iff`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_06733

section TruthValues

/-- The four-element truth-value set $\mathscr{U} = \{\mathbf{T}, \mathbf{TU}, \mathbf{FU},
\mathbf{F}\}$ underlying $\mathcal{M}^{\mathbf{CNL}_4^2}$ and
$\mathcal{M}^{\mathbf{CNLL}_4^2}$. -/
inductive FourVal : Type
  /-- Truth value $\mathbf{T}$. -/
  | t : FourVal
  /-- Truth value $\mathbf{TU}$ (truth with uncertainty). -/
  | tu : FourVal
  /-- Truth value $\mathbf{FU}$ (falsity with uncertainty). -/
  | fu : FourVal
  /-- Truth value $\mathbf{F}$. -/
  | f : FourVal
  deriving DecidableEq, Repr

/-- The two-element semantic basis $\{\mathbf{T}, \mathbf{U}\}$ whose powerset represents the
generalized truth values in `FourVal`. -/
inductive BasisVal : Type
  /-- Basis component $\mathbf{T}$ (Truth). -/
  | truth : BasisVal
  /-- Basis component $\mathbf{U}$ (Uncertainty). -/
  | uncertainty : BasisVal
  deriving DecidableEq, Repr

namespace BasisVal

/-- Finite enumeration of the two semantic basis values. -/
instance instFintype : Fintype BasisVal where
  elems := {.truth, .uncertainty}
  complete x := by cases x <;> simp

/-- Canonical default element `BasisVal.truth` of `BasisVal`. -/
instance instInhabited : Inhabited BasisVal := ⟨.truth⟩

/-- `BasisVal` has two distinct elements ($\mathbf{T} \neq \mathbf{U}$). -/
instance instNontrivial : Nontrivial BasisVal := ⟨⟨.truth, .uncertainty, by decide⟩⟩
end BasisVal

namespace FourVal
/-- Finite enumeration of `FourVal`. -/
instance instFintype : Fintype FourVal where
  elems := {.t, .tu, .fu, .f}
  complete x := by cases x <;> simp

/-- Canonical default element `FourVal.t` of `FourVal`. -/
instance instInhabited : Inhabited FourVal := ⟨.t⟩

/-- `FourVal` has distinct elements ($\mathbf{T} \neq \mathbf{F}$). -/
instance instNontrivial : Nontrivial FourVal := ⟨⟨.t, .f, by decide⟩⟩

/-- Designated truth-value predicate $\mathcal{D} = \{\mathbf{T}, \mathbf{TU}\}$. -/
def IsDesignated (x : FourVal) : Prop := x = .t ∨ x = .tu

/-- Decidability of `FourVal.IsDesignated`. -/
instance instDecidableIsDesignated : DecidablePred IsDesignated :=
  fun x ↦ inferInstanceAs (Decidable (x = .t ∨ x = .tu))

lemma isDesignated_def (x : FourVal) : IsDesignated x ↔ x = .t ∨ x = .tu := Iff.rfl
/-- A truth value $x \in \mathscr{U}$ is designated iff $x = \mathbf{T}$ or $x = \mathbf{TU}$. -/
@[grind =] theorem isDesignated_iff (x : FourVal) : IsDesignated x ↔ x = .t ∨ x = .tu := Iff.rfl

/-- The explicit finite set $\mathcal{D} = \{\mathbf{T}, \mathbf{TU}\}$ of designated values. -/
def designatedSet : Finset FourVal := {.t, .tu}
lemma designatedSet_def : designatedSet = ({.t, .tu} : Finset FourVal) := rfl
@[simp, grind =] theorem mem_designatedSet_iff (x : FourVal) :
    x ∈ designatedSet ↔ x.IsDesignated := by cases x <;> decide
@[simp] lemma isDesignated_t : IsDesignated .t := Or.inl rfl
@[simp] lemma isDesignated_tu : IsDesignated .tu := Or.inr rfl
@[simp] lemma not_isDesignated_fu : ¬IsDesignated .fu := by decide
@[simp] lemma not_isDesignated_f : ¬IsDesignated .f := by decide

/-- Anti-designated truth-value predicate $\mathcal{A} = \{\mathbf{TU}, \mathbf{F}\}$. -/
def IsAntiDesignated (x : FourVal) : Prop := x = .tu ∨ x = .f

/-- Decidability of `FourVal.IsAntiDesignated`. -/
instance instDecidableIsAntiDesignated : DecidablePred IsAntiDesignated :=
  fun x ↦ inferInstanceAs (Decidable (x = .tu ∨ x = .f))

lemma isAntiDesignated_def (x : FourVal) : IsAntiDesignated x ↔ x = .tu ∨ x = .f := Iff.rfl
/-- A truth value $x \in \mathscr{U}$ is anti-designated iff $x = \mathbf{TU}$ or
$x = \mathbf{F}$. -/
@[grind =] theorem isAntiDesignated_iff (x : FourVal) :
    IsAntiDesignated x ↔ x = .tu ∨ x = .f := Iff.rfl

/-- The explicit finite set $\mathcal{A} = \{\mathbf{TU}, \mathbf{F}\}$ of anti-designated
values. -/
def antiDesignatedSet : Finset FourVal := {.tu, .f}
lemma antiDesignatedSet_def : antiDesignatedSet = ({.tu, .f} : Finset FourVal) := rfl
@[simp, grind =] theorem mem_antiDesignatedSet_iff (x : FourVal) :
    x ∈ antiDesignatedSet ↔ x.IsAntiDesignated := by cases x <;> decide
@[simp] lemma not_isAntiDesignated_t : ¬IsAntiDesignated .t := by decide
@[simp] lemma isAntiDesignated_tu : IsAntiDesignated .tu := Or.inl rfl
@[simp] lemma not_isAntiDesignated_fu : ¬IsAntiDesignated .fu := by decide
@[simp] lemma isAntiDesignated_f : IsAntiDesignated .f := Or.inr rfl

/-- $x = \mathbf{T}$ iff $x \in \mathcal{D}$ and $x \notin \mathcal{A}$. -/
theorem eq_t_iff (x : FourVal) : x = .t ↔ x.IsDesignated ∧ ¬x.IsAntiDesignated := by
  cases x <;> decide
/-- $x = \mathbf{TU}$ iff $x \in \mathcal{D}$ and $x \in \mathcal{A}$. -/
theorem eq_tu_iff (x : FourVal) : x = .tu ↔ x.IsDesignated ∧ x.IsAntiDesignated := by
  cases x <;> decide
/-- $x = \mathbf{F}$ iff $x \notin \mathcal{D}$ and $x \in \mathcal{A}$. -/
theorem eq_f_iff (x : FourVal) : x = .f ↔ ¬x.IsDesignated ∧ x.IsAntiDesignated := by
  cases x <;> decide
/-- $x = \mathbf{FU}$ iff $x \notin \mathcal{D}$ and $x \notin \mathcal{A}$. -/
theorem eq_fu_iff (x : FourVal) : x = .fu ↔ ¬x.IsDesignated ∧ ¬x.IsAntiDesignated := by
  cases x <;> decide

/-- Cyclic negation $f_{\sim} = g_{\sim}$ on $\mathscr{U}$:
$\mathbf{T} \mapsto \mathbf{TU} \mapsto \mathbf{F} \mapsto \mathbf{FU} \mapsto \mathbf{T}$. -/
def cyclicNeg : FourVal → FourVal
  | .t => .tu | .tu => .f | .f => .fu | .fu => .t
@[simp, grind =] lemma cyclicNeg_t : cyclicNeg .t = .tu := rfl
@[simp, grind =] lemma cyclicNeg_tu : cyclicNeg .tu = .f := rfl
@[simp, grind =] lemma cyclicNeg_f : cyclicNeg .f = .fu := rfl
@[simp, grind =] lemma cyclicNeg_fu : cyclicNeg .fu = .t := rfl
/-- Fourfold application of `FourVal.cyclicNeg` is the identity on `FourVal`. -/
@[simp, grind =] theorem cyclicNeg_four (x : FourVal) : cyclicNeg^[4] x = x := by cases x <;> rfl
/-- `FourVal.cyclicNeg` is bijective on `FourVal`. -/
theorem cyclicNeg_bijective : Function.Bijective cyclicNeg := by
  refine ⟨fun x y h ↦ ?_, fun y ↦ ⟨cyclicNeg^[3] y, ?_⟩⟩
  · cases x <;> cases y <;> simp_all
  · cases y <;> rfl
@[simp] lemma cyclicNeg_inj {x y : FourVal} : cyclicNeg x = cyclicNeg y ↔ x = y :=
  cyclicNeg_bijective.injective.eq_iff

/-- A singly negated value is designated iff its argument is not anti-designated. -/
@[simp, grind =] theorem isDesignated_cyclicNeg_iff (x : FourVal) :
    IsDesignated (cyclicNeg x) ↔ ¬IsAntiDesignated x := by cases x <;> decide
/-- A singly negated value is anti-designated iff its argument is designated. -/
@[simp, grind =] theorem isAntiDesignated_cyclicNeg_iff (x : FourVal) :
    IsAntiDesignated (cyclicNeg x) ↔ IsDesignated x := by cases x <;> decide
/-- A doubly negated value is designated iff its argument is not designated. -/
@[grind =] theorem isDesignated_cyclicNeg_two_iff (x : FourVal) :
    IsDesignated (cyclicNeg^[2] x) ↔ ¬IsDesignated x := by cases x <;> decide
/-- A doubly negated value is anti-designated iff its argument is not anti-designated. -/
@[grind =] theorem isAntiDesignated_cyclicNeg_two_iff (x : FourVal) :
    IsAntiDesignated (cyclicNeg^[2] x) ↔ ¬IsAntiDesignated x := by cases x <;> decide
/-- A triply negated value is designated iff its argument is anti-designated. -/
@[grind =] theorem isDesignated_cyclicNeg_three_iff (x : FourVal) :
    IsDesignated (cyclicNeg^[3] x) ↔ IsAntiDesignated x := by cases x <;> decide
/-- A triply negated value is anti-designated iff its argument is not designated. -/
@[grind =] theorem isAntiDesignated_cyclicNeg_three_iff (x : FourVal) :
    IsAntiDesignated (cyclicNeg^[3] x) ↔ ¬IsDesignated x := by cases x <;> decide

/-- Mapping from `FourVal` to finite subsets of $\{\mathbf{T}, \mathbf{U}\}$:
$\mathbf{T} \mapsto \{\mathbf{T}\}$, $\mathbf{TU} \mapsto \{\mathbf{T}, \mathbf{U}\}$,
$\mathbf{FU} \mapsto \{\mathbf{U}\}$, $\mathbf{F} \mapsto \varnothing$. -/
def toBasisFinset : FourVal → Finset BasisVal
  | .t => {.truth} | .tu => {.truth, .uncertainty} | .fu => {.uncertainty} | .f => ∅

/-- Inverse map reconstructing a `FourVal` from a finite subset of `BasisVal`. -/
def ofBasisFinset (s : Finset BasisVal) : FourVal :=
  match decide (BasisVal.truth ∈ s), decide (BasisVal.uncertainty ∈ s) with
  | true, false => .t | true, true => .tu | false, true => .fu | false, false => .f

lemma ofBasisFinset_def (s : Finset BasisVal) :
    ofBasisFinset s =
      match decide (BasisVal.truth ∈ s), decide (BasisVal.uncertainty ∈ s) with
      | true, false => .t | true, true => .tu | false, true => .fu | false, false => .f := rfl

/-- Canonical bijection between `FourVal` and `Finset BasisVal` representing generalized truth
values as subsets of $\{\mathbf{T}, \mathbf{U}\}$. -/
def toBasisSet : FourVal ≃ Finset BasisVal where
  toFun := toBasisFinset
  invFun := ofBasisFinset
  left_inv x := by cases x <;> decide
  right_inv s := by
    ext b
    by_cases ht : BasisVal.truth ∈ s <;> by_cases hu : BasisVal.uncertainty ∈ s <;>
      cases b <;> simp [toBasisFinset, ofBasisFinset, ht, hu]

lemma toBasisSet_def :
    toBasisSet =
      { toFun := toBasisFinset, invFun := ofBasisFinset,
        left_inv := toBasisSet.left_inv, right_inv := toBasisSet.right_inv } := rfl

@[simp, grind =] lemma toBasisSet_t : toBasisSet .t = {.truth} := rfl
@[simp, grind =] lemma toBasisSet_tu : toBasisSet .tu = {.truth, .uncertainty} := rfl
@[simp, grind =] lemma toBasisSet_fu : toBasisSet .fu = {.uncertainty} := rfl
@[simp, grind =] lemma toBasisSet_f : toBasisSet .f = ∅ := rfl
@[simp, grind =] lemma toBasisSet_symm_apply (s : Finset BasisVal) :
    toBasisSet.symm s = ofBasisFinset s := rfl

/-- A truth value is designated iff its generalized truth-value set contains `BasisVal.truth`. -/
@[grind =] theorem isDesignated_iff_mem_toBasisSet (x : FourVal) :
    x.IsDesignated ↔ BasisVal.truth ∈ x.toBasisSet := by cases x <;> decide

/-- Partial order $\le_{4\mathcal{Q}}$ of the diamond Boolean lattice $4\mathcal{Q}$
($\mathbf{F} < \mathbf{TU}, \mathbf{FU} < \mathbf{T}$). -/
def qLE (x y : FourVal) : Prop :=
  (x.IsDesignated → y.IsDesignated) ∧ (y.IsAntiDesignated → x.IsAntiDesignated)

lemma qLE_def (x y : FourVal) :
    qLE x y ↔ (x.IsDesignated → y.IsDesignated) ∧ (y.IsAntiDesignated → x.IsAntiDesignated) :=
  Iff.rfl

@[grind =] theorem qLE_iff (x y : FourVal) :
    qLE x y ↔ (x.IsDesignated → y.IsDesignated) ∧ (y.IsAntiDesignated → x.IsAntiDesignated) :=
  Iff.rfl

/-- Decidability of `FourVal.qLE`. -/
instance instDecidableQLE : DecidableRel qLE :=
  fun x y ↦ inferInstanceAs
    (Decidable ((x.IsDesignated → y.IsDesignated) ∧ (y.IsAntiDesignated → x.IsAntiDesignated)))

/-- Meet operation $f_{\wedge}$ in the lattice $4\mathcal{Q}$. -/
def qInf : FourVal → FourVal → FourVal
  | .t, y => y | x, .t => x | .tu, .tu => .tu | .fu, .fu => .fu | _, _ => .f
/-- Join operation $f_{\vee}$ in the lattice $4\mathcal{Q}$. -/
def qSup : FourVal → FourVal → FourVal
  | .f, y => y | x, .f => x | .tu, .tu => .tu | .fu, .fu => .fu | _, _ => .t
/-- Boolean complementation in $4\mathcal{Q}$, agreeing with twofold cyclic negation. -/
def qCompl : FourVal → FourVal
  | .t => .f | .tu => .fu | .fu => .tu | .f => .t
@[simp, grind =] lemma qCompl_t : qCompl .t = .f := rfl
@[simp, grind =] lemma qCompl_tu : qCompl .tu = .fu := rfl
@[simp, grind =] lemma qCompl_fu : qCompl .fu = .tu := rfl
@[simp, grind =] lemma qCompl_f : qCompl .f = .t := rfl
/-- Double cyclic negation coincides with the Boolean complement `FourVal.qCompl`. -/
@[grind =] theorem cyclicNeg_two_eq_qCompl (x : FourVal) : cyclicNeg^[2] x = qCompl x := by
  cases x <;> rfl

/-- A meet in $4\mathcal{Q}$ is designated iff both arguments are designated. -/
@[simp, grind =] theorem isDesignated_qInf_iff (x y : FourVal) :
    IsDesignated (qInf x y) ↔ IsDesignated x ∧ IsDesignated y := by cases x <;> cases y <;> decide
/-- A meet in $4\mathcal{Q}$ is anti-designated iff at least one argument is anti-designated. -/
@[simp, grind =] theorem isAntiDesignated_qInf_iff (x y : FourVal) :
    IsAntiDesignated (qInf x y) ↔ IsAntiDesignated x ∨ IsAntiDesignated y := by
  cases x <;> cases y <;> decide
/-- A join in $4\mathcal{Q}$ is designated iff at least one argument is designated. -/
@[simp, grind =] theorem isDesignated_qSup_iff (x y : FourVal) :
    IsDesignated (qSup x y) ↔ IsDesignated x ∨ IsDesignated y := by cases x <;> cases y <;> decide
/-- A join in $4\mathcal{Q}$ is anti-designated iff both arguments are anti-designated. -/
@[simp, grind =] theorem isAntiDesignated_qSup_iff (x y : FourVal) :
    IsAntiDesignated (qSup x y) ↔ IsAntiDesignated x ∧ IsAntiDesignated y := by
  cases x <;> cases y <;> decide

/-- Rank of a truth value in the linear lattice $4\mathcal{LQ}$
($\mathbf{FU} \mapsto 0 < \mathbf{F} \mapsto 1 < \mathbf{TU} \mapsto 2 < \mathbf{T} \mapsto 3$). -/
def lqRank : FourVal → Fin 4
  | .fu => 0 | .f => 1 | .tu => 2 | .t => 3
@[simp, grind =] lemma lqRank_fu : lqRank .fu = 0 := rfl
@[simp, grind =] lemma lqRank_f : lqRank .f = 1 := rfl
@[simp, grind =] lemma lqRank_tu : lqRank .tu = 2 := rfl
@[simp, grind =] lemma lqRank_t : lqRank .t = 3 := rfl
/-- Inverse of `FourVal.lqRank` recovering a `FourVal` from its position in `Fin 4`. -/
def ofLqRank : Fin 4 → FourVal
  | 0 => .fu | 1 => .f | 2 => .tu | 3 => .t
@[simp, grind =] lemma ofLqRank_lqRank (x : FourVal) : ofLqRank (lqRank x) = x := by
  cases x <;> rfl
@[simp, grind =] lemma lqRank_ofLqRank (i : Fin 4) : lqRank (ofLqRank i) = i := by
  match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
lemma lqRank_injective : Function.Injective lqRank :=
  Function.LeftInverse.injective ofLqRank_lqRank

/-- Linear order $\le_{4\mathcal{LQ}}$ on `FourVal`
($\mathbf{FU} < \mathbf{F} < \mathbf{TU} < \mathbf{T}$). -/
def lqLE (x y : FourVal) : Prop := x.lqRank ≤ y.lqRank

lemma lqLE_def (x y : FourVal) : lqLE x y ↔ x.lqRank ≤ y.lqRank := Iff.rfl
@[grind =] theorem lqLE_iff (x y : FourVal) : lqLE x y ↔ x.lqRank ≤ y.lqRank := Iff.rfl

/-- Decidability of `FourVal.lqLE`. -/
instance instDecidableLqLE : DecidableRel lqLE :=
  fun x y ↦ inferInstanceAs (Decidable (x.lqRank ≤ y.lqRank))

/-- Meet operation $g_{\wedge}$ (minimum) in the linear lattice $4\mathcal{LQ}$. -/
def lqInf (x y : FourVal) : FourVal := if x.lqRank ≤ y.lqRank then x else y
lemma lqInf_def (x y : FourVal) : lqInf x y = if x.lqRank ≤ y.lqRank then x else y := rfl

/-- Join operation $g_{\vee}$ (maximum) in the linear lattice $4\mathcal{LQ}$. -/
def lqSup (x y : FourVal) : FourVal := if x.lqRank ≤ y.lqRank then y else x
lemma lqSup_def (x y : FourVal) : lqSup x y = if x.lqRank ≤ y.lqRank then y else x := rfl

/-- A meet in $4\mathcal{LQ}$ is designated iff both arguments are designated. -/
@[simp, grind =] theorem isDesignated_lqInf_iff (x y : FourVal) :
    IsDesignated (lqInf x y) ↔ IsDesignated x ∧ IsDesignated y := by cases x <;> cases y <;> decide
/-- A join in $4\mathcal{LQ}$ is designated iff at least one argument is designated. -/
@[simp, grind =] theorem isDesignated_lqSup_iff (x y : FourVal) :
    IsDesignated (lqSup x y) ↔ IsDesignated x ∨ IsDesignated y := by cases x <;> cases y <;> decide

/-- Exact characterization of anti-designation for a meet in $4\mathcal{LQ}$:
`lqInf x y ∈ A` iff at least one of $x, y$ is in $\mathcal{A}$ and neither equals $\mathbf{FU}$. -/
@[simp, grind =] theorem isAntiDesignated_lqInf_iff (x y : FourVal) :
    IsAntiDesignated (lqInf x y) ↔
      (IsAntiDesignated x ∨ IsAntiDesignated y) ∧
        (IsDesignated x ∨ IsAntiDesignated x) ∧
        (IsDesignated y ∨ IsAntiDesignated y) := by cases x <;> cases y <;> decide

/-- Exact characterization of anti-designation for a join in $4\mathcal{LQ}$:
`lqSup x y ∈ A` iff at least one of $x, y$ is in $\mathcal{A}$ and neither equals $\mathbf{T}$. -/
@[simp, grind =] theorem isAntiDesignated_lqSup_iff (x y : FourVal) :
    IsAntiDesignated (lqSup x y) ↔
      (IsAntiDesignated x ∨ IsAntiDesignated y) ∧
        (¬IsDesignated x ∨ IsAntiDesignated x) ∧
        (¬IsDesignated y ∨ IsAntiDesignated y) := by cases x <;> cases y <;> decide

/-- Separation witness: $4\mathcal{Q}$ meet differs from $4\mathcal{LQ}$ meet on
$(\mathbf{TU}, \mathbf{FU})$ ($\mathbf{F} \neq \mathbf{FU}$). -/
theorem qInf_tu_fu_ne_lqInf : qInf .tu .fu ≠ lqInf .tu .fu := by decide

/-- Separation witness: $4\mathcal{Q}$ join differs from $4\mathcal{LQ}$ join on
$(\mathbf{TU}, \mathbf{FU})$ ($\mathbf{T} \neq \mathbf{TU}$). -/
theorem qSup_tu_fu_ne_lqSup : qSup .tu .fu ≠ lqSup .tu .fu := by decide

end FourVal

end TruthValues

section LatticeCarriers

/-- Carrier of the four-element Boolean diamond lattice $4\mathcal{Q}$ over `FourVal`
($\mathbf{F} < \mathbf{TU}, \mathbf{FU} < \mathbf{T}$). -/
@[ext]
structure FourQ : Type where
  /-- Underlying four-valued truth value. -/
  val : FourVal
  deriving DecidableEq, Repr

namespace FourQ

/-- Finite enumeration of `FourQ`. -/
instance instFintype : Fintype FourQ where
  elems := {⟨.t⟩, ⟨.tu⟩, ⟨.fu⟩, ⟨.f⟩}
  complete x := by rcases x with ⟨v⟩; cases v <;> simp

/-- Canonical default element `⟨FourVal.t⟩` of `FourQ`. -/
instance instInhabited : Inhabited FourQ := ⟨⟨.t⟩⟩

/-- `FourQ` has at least two distinct elements. -/
instance instNontrivial : Nontrivial FourQ := ⟨⟨⟨.t⟩, ⟨.f⟩, by decide⟩⟩

/-- Underlying bijection between `FourQ` and `FourVal`. -/
def equivFourVal : FourQ ≃ FourVal where
  toFun := FourQ.val
  invFun := FourQ.mk
  left_inv _ := rfl
  right_inv _ := rfl

lemma equivFourVal_def :
    equivFourVal =
      { toFun := FourQ.val, invFun := FourQ.mk,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } := rfl
@[simp, grind =] lemma equivFourVal_apply (x : FourQ) : equivFourVal x = x.val := rfl
@[simp, grind =] lemma equivFourVal_symm_apply (v : FourVal) : equivFourVal.symm v = ⟨v⟩ := rfl

/-- Boolean algebra structure on `FourQ` ($4\mathcal{Q}$) with meet `FourVal.qInf`, join
`FourVal.qSup`, top $\mathbf{T}$, bottom $\mathbf{F}$, and complement `FourVal.qCompl`. -/
instance instBooleanAlgebra : BooleanAlgebra FourQ where
  le x y := x.val.qLE y.val
  le_refl x := by rcases x with ⟨v⟩; cases v <;> decide
  le_trans := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> decide
  le_antisymm := by rintro ⟨a⟩ ⟨b⟩; cases a <;> cases b <;> decide
  sup x y := ⟨x.val.qSup y.val⟩
  le_sup_left := by rintro ⟨a⟩ ⟨b⟩; cases a <;> cases b <;> decide
  le_sup_right := by rintro ⟨a⟩ ⟨b⟩; cases a <;> cases b <;> decide
  sup_le := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> decide
  inf x y := ⟨x.val.qInf y.val⟩
  inf_le_left := by rintro ⟨a⟩ ⟨b⟩; cases a <;> cases b <;> decide
  inf_le_right := by rintro ⟨a⟩ ⟨b⟩; cases a <;> cases b <;> decide
  le_inf := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> decide
  le_sup_inf := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> decide
  top := ⟨.t⟩
  le_top x := by rcases x with ⟨v⟩; cases v <;> decide
  bot := ⟨.f⟩
  bot_le x := by rcases x with ⟨v⟩; cases v <;> decide
  compl x := ⟨x.val.qCompl⟩
  sdiff x y := ⟨x.val.qInf y.val.qCompl⟩
  himp x y := ⟨y.val.qSup x.val.qCompl⟩
  inf_compl_le_bot x := by rcases x with ⟨v⟩; cases v <;> decide
  top_le_sup_compl x := by rcases x with ⟨v⟩; cases v <;> decide
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl

/-- Decidability of the lattice order on `FourQ`. -/
instance instDecidableLE : DecidableRel (· ≤ · : FourQ → FourQ → Prop) :=
  fun x y ↦ FourVal.instDecidableQLE x.val y.val

@[simp, grind =] theorem le_iff (x y : FourQ) : x ≤ y ↔ x.val.qLE y.val := Iff.rfl
@[simp, grind =] theorem inf_val (x y : FourQ) : (x ⊓ y).val = x.val.qInf y.val := rfl
@[simp, grind =] theorem sup_val (x y : FourQ) : (x ⊔ y).val = x.val.qSup y.val := rfl
@[simp, grind =] theorem compl_val (x : FourQ) : xᶜ.val = x.val.qCompl := rfl
@[simp, grind =] theorem top_val : (⊤ : FourQ).val = .t := rfl
@[simp, grind =] theorem bot_val : (⊥ : FourQ).val = .f := rfl

/-- Forward map from `FourQ` to `BelnapFour` ($\mathbf{T} \mapsto \mathbf{t}$,
$\mathbf{TU} \mapsto \mathbf{b}$, $\mathbf{FU} \mapsto \mathbf{n}$,
$\mathbf{F} \mapsto \mathbf{f}$). -/
def toBelnapFour (x : FourQ) : BelnapFour :=
  match x.val with | .t => .t | .tu => .b | .fu => .n | .f => .f

/-- Inverse map from `BelnapFour` to `FourQ`. -/
def ofBelnapFour : BelnapFour → FourQ
  | .t => ⟨.t⟩ | .b => ⟨.tu⟩ | .n => ⟨.fu⟩ | .f => ⟨.f⟩

/-- Canonical order isomorphism $4\mathcal{Q} \simeq_o \mathcal{FOUR}$ between `FourQ` and
`BelnapFour` preserving designated truth values. -/
def orderIsoBelnapFour : FourQ ≃o BelnapFour where
  toFun := toBelnapFour
  invFun := ofBelnapFour
  left_inv x := by rcases x with ⟨v⟩; cases v <;> rfl
  right_inv y := by cases y <;> rfl
  map_rel_iff' := by intro ⟨a⟩ ⟨b⟩; cases a <;> cases b <;> decide

lemma orderIsoBelnapFour_def :
    orderIsoBelnapFour.toEquiv =
      { toFun := toBelnapFour, invFun := ofBelnapFour,
        left_inv := orderIsoBelnapFour.left_inv, right_inv := orderIsoBelnapFour.right_inv } := rfl
@[simp, grind =] theorem orderIsoBelnapFour_apply (x : FourQ) :
    orderIsoBelnapFour x = toBelnapFour x := rfl
@[simp, grind =] theorem orderIsoBelnapFour_symm_apply (y : BelnapFour) :
    orderIsoBelnapFour.symm y = ofBelnapFour y := rfl

/-- `FourQ.orderIsoBelnapFour` preserves and reflects designated truth values. -/
@[grind =] theorem isDesignated_orderIsoBelnapFour_iff (x : FourQ) :
    (orderIsoBelnapFour x).IsDesignated ↔ x.val.IsDesignated := by
  rcases x with ⟨v⟩; cases v <;> decide

/-- Canonical order isomorphism $4\mathcal{Q} \simeq_o \mathcal{L}_2^2$ between `FourQ` and
`DeMorganDiamond`. -/
def orderIsoDeMorganDiamond : FourQ ≃o DeMorganDiamond :=
  orderIsoBelnapFour.trans BelnapFour.orderIsoDeMorganDiamond

lemma orderIsoDeMorganDiamond_def :
    orderIsoDeMorganDiamond = orderIsoBelnapFour.trans BelnapFour.orderIsoDeMorganDiamond := rfl
@[simp, grind =] theorem orderIsoDeMorganDiamond_apply (x : FourQ) :
    orderIsoDeMorganDiamond x = BelnapFour.toDeMorganDiamond (toBelnapFour x) := rfl
@[simp, grind =] theorem orderIsoDeMorganDiamond_symm_apply (d : DeMorganDiamond) :
    orderIsoDeMorganDiamond.symm d = ofBelnapFour (BelnapFour.ofDeMorganDiamond d) := rfl

end FourQ

/-- Carrier of the four-element linear lattice $4\mathcal{LQ}$ over `FourVal`
($\mathbf{FU} < \mathbf{F} < \mathbf{TU} < \mathbf{T}$). -/
@[ext]
structure FourLQ : Type where
  /-- Underlying four-valued truth value. -/
  val : FourVal
  deriving DecidableEq, Repr

namespace FourLQ

/-- Finite enumeration of `FourLQ`. -/
instance instFintype : Fintype FourLQ where
  elems := {⟨.t⟩, ⟨.tu⟩, ⟨.fu⟩, ⟨.f⟩}
  complete x := by rcases x with ⟨v⟩; cases v <;> simp

/-- Canonical default element `⟨FourVal.t⟩` of `FourLQ`. -/
instance instInhabited : Inhabited FourLQ := ⟨⟨.t⟩⟩

/-- `FourLQ` has at least two distinct elements. -/
instance instNontrivial : Nontrivial FourLQ := ⟨⟨⟨.t⟩, ⟨.fu⟩, by decide⟩⟩

/-- Underlying bijection between `FourLQ` and `FourVal`. -/
def equivFourVal : FourLQ ≃ FourVal where
  toFun := FourLQ.val
  invFun := FourLQ.mk
  left_inv _ := rfl
  right_inv _ := rfl

lemma equivFourVal_def :
    equivFourVal =
      { toFun := FourLQ.val, invFun := FourLQ.mk,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } := rfl
@[simp, grind =] lemma equivFourVal_apply (x : FourLQ) : equivFourVal x = x.val := rfl
@[simp, grind =] lemma equivFourVal_symm_apply (v : FourVal) : equivFourVal.symm v = ⟨v⟩ := rfl

/-- Linear order on `FourLQ` ($4\mathcal{LQ}$) with
$\mathbf{FU} < \mathbf{F} < \mathbf{TU} < \mathbf{T}$, meet `FourVal.lqInf`, and join
`FourVal.lqSup`. -/
instance instLinearOrder : LinearOrder FourLQ where
  le x y := x.val.lqLE y.val
  lt x y := x.val.lqRank < y.val.lqRank
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := FourLQ.ext (FourVal.lqRank_injective (le_antisymm h₁ h₂))
  le_total x y := le_total x.val.lqRank y.val.lqRank
  toDecidableLE x y := FourVal.instDecidableLqLE x.val y.val
  toDecidableEq := inferInstance
  toDecidableLT x y := inferInstanceAs (Decidable (x.val.lqRank < y.val.lqRank))
  min x y := ⟨x.val.lqInf y.val⟩
  max x y := ⟨x.val.lqSup y.val⟩
  min_def := by rintro ⟨a⟩ ⟨b⟩; cases a <;> cases b <;> rfl
  max_def := by rintro ⟨a⟩ ⟨b⟩; cases a <;> cases b <;> rfl

/-- Bounded order on `FourLQ` with bottom $\mathbf{FU}$ and top $\mathbf{T}$. -/
instance instBoundedOrder : BoundedOrder FourLQ where
  top := ⟨.t⟩
  bot := ⟨.fu⟩
  le_top x := by rcases x with ⟨v⟩; cases v <;> decide
  bot_le x := by rcases x with ⟨v⟩; cases v <;> decide

@[simp, grind =] theorem le_iff (x y : FourLQ) : x ≤ y ↔ x.val.lqLE y.val := Iff.rfl
@[simp, grind =] theorem inf_val (x y : FourLQ) : (x ⊓ y).val = x.val.lqInf y.val := rfl
@[simp, grind =] theorem sup_val (x y : FourLQ) : (x ⊔ y).val = x.val.lqSup y.val := rfl
@[simp, grind =] theorem top_val : (⊤ : FourLQ).val = .t := rfl
@[simp, grind =] theorem bot_val : (⊥ : FourLQ).val = .fu := rfl

/-- Strict chain ordering $\mathbf{FU} < \mathbf{F} < \mathbf{TU} < \mathbf{T}$ in `FourLQ`. -/
theorem chain_lt : (⟨.fu⟩ : FourLQ) < ⟨.f⟩ ∧ (⟨.f⟩ : FourLQ) < ⟨.tu⟩ ∧ (⟨.tu⟩ : FourLQ) < ⟨.t⟩ :=
  by decide

/-- Canonical order isomorphism $4\mathcal{LQ} \simeq_o \mathrm{Fin}\ 4$ sending
$\mathbf{FU}, \mathbf{F}, \mathbf{TU}, \mathbf{T}$ to $0, 1, 2, 3$. -/
def orderIsoFin4 : FourLQ ≃o Fin 4 where
  toFun x := x.val.lqRank
  invFun i := ⟨FourVal.ofLqRank i⟩
  left_inv x := FourLQ.ext (FourVal.ofLqRank_lqRank x.val)
  right_inv i := FourVal.lqRank_ofLqRank i
  map_rel_iff' := Iff.rfl

lemma orderIsoFin4_def :
    orderIsoFin4.toEquiv =
      { toFun := fun x ↦ x.val.lqRank, invFun := fun i ↦ ⟨FourVal.ofLqRank i⟩,
        left_inv := orderIsoFin4.left_inv, right_inv := orderIsoFin4.right_inv } := rfl
@[simp, grind =] theorem orderIsoFin4_apply (x : FourLQ) : orderIsoFin4 x = x.val.lqRank := rfl
@[simp, grind =] theorem orderIsoFin4_symm_apply (i : Fin 4) :
    orderIsoFin4.symm i = ⟨FourVal.ofLqRank i⟩ := rfl

end FourLQ

end LatticeCarriers

section PropositionalLanguage

/-- Propositional formulas of the language $\mathcal{L}$ over signature $\{\wedge, \vee, {\sim}\}$
with propositional variable type $V$. -/
inductive Formula (V : Type*) : Type _
  /-- Propositional variable $p \in V$. -/
  | var (p : V) : Formula V
  /-- Conjunction $A \wedge B$. -/
  | conj (A B : Formula V) : Formula V
  /-- Disjunction $A \vee B$. -/
  | disj (A B : Formula V) : Formula V
  /-- Cyclic negation ${\sim}A$. -/
  | neg (A : Formula V) : Formula V
  deriving DecidableEq

/-- Selector distinguishing `CyclicLogic.cnl` ($\mathbf{CNL}_4^2$, over $4\mathcal{Q}$) and
`CyclicLogic.cnll` ($\mathbf{CNLL}_4^2$, over $4\mathcal{LQ}$). -/
inductive CyclicLogic : Type
  /-- The diamond-lattice cyclic negation logic $\mathbf{CNL}_4^2$. -/
  | cnl : CyclicLogic
  /-- The linear-lattice cyclic negation logic $\mathbf{CNLL}_4^2$. -/
  | cnll : CyclicLogic
  deriving DecidableEq, Repr

namespace CyclicLogic

/-- Finite enumeration of `CyclicLogic`. -/
instance instFintype : Fintype CyclicLogic where
  elems := {.cnl, .cnll}
  complete L := by cases L <;> simp

/-- Canonical default element `CyclicLogic.cnl` of `CyclicLogic`. -/
instance instInhabited : Inhabited CyclicLogic := ⟨.cnl⟩

/-- `CyclicLogic` has two distinct logics ($\mathbf{CNL}_4^2 \neq \mathbf{CNLL}_4^2$). -/
instance instNontrivial : Nontrivial CyclicLogic := ⟨⟨.cnl, .cnll, by decide⟩⟩

end CyclicLogic

namespace Formula

/-- $n$-fold iterated cyclic negation ${\sim}^n A$ on `Formula V`. -/
def iterNeg {V : Type*} : ℕ → Formula V → Formula V
  | 0, A => A
  | n + 1, A => .neg (iterNeg n A)

@[simp, grind =] lemma iterNeg_zero {V : Type*} (A : Formula V) : iterNeg 0 A = A := rfl
@[simp, grind =] lemma iterNeg_succ {V : Type*} (n : ℕ) (A : Formula V) :
    iterNeg (n + 1) A = .neg (iterNeg n A) := rfl
lemma iterNeg_one {V : Type*} (A : Formula V) : iterNeg 1 A = .neg A := rfl
lemma iterNeg_two {V : Type*} (A : Formula V) : iterNeg 2 A = .neg (.neg A) := rfl
lemma iterNeg_three {V : Type*} (A : Formula V) : iterNeg 3 A = .neg (.neg (.neg A)) := rfl
lemma iterNeg_four {V : Type*} (A : Formula V) : iterNeg 4 A = .neg (.neg (.neg (.neg A))) := rfl

lemma iterNeg_eq_iterate {V : Type*} (n : ℕ) (A : Formula V) :
    iterNeg n A = Formula.neg^[n] A := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterNeg_succ, Function.iterate_succ_apply', ih]

/-- Additivity of iterated negation: ${\sim}^{m + n} A = {\sim}^m ({\sim}^n A)$. -/
@[grind =] theorem iterNeg_add {V : Type*} (m n : ℕ) (A : Formula V) :
    iterNeg (m + n) A = iterNeg m (iterNeg n A) := by
  induction m with
  | zero => simp
  | succ m ih => simp [Nat.succ_add, ih]

/-- Functorial variable renaming on `Formula`. -/
def map {V W : Type*} (f : V → W) : Formula V → Formula W
  | .var p => .var (f p)
  | .conj A B => .conj (map f A) (map f B)
  | .disj A B => .disj (map f A) (map f B)
  | .neg A => .neg (map f A)

@[simp, grind =] lemma map_var {V W : Type*} (f : V → W) (p : V) :
    map f (.var p) = .var (f p) := rfl
@[simp, grind =] lemma map_conj {V W : Type*} (f : V → W) (A B : Formula V) :
    map f (.conj A B) = .conj (map f A) (map f B) := rfl
@[simp, grind =] lemma map_disj {V W : Type*} (f : V → W) (A B : Formula V) :
    map f (.disj A B) = .disj (map f A) (map f B) := rfl
@[simp, grind =] lemma map_neg {V W : Type*} (f : V → W) (A : Formula V) :
    map f (.neg A) = .neg (map f A) := rfl
@[simp, grind =] theorem map_iterNeg {V W : Type*} (f : V → W) (n : ℕ) (A : Formula V) :
    map f (iterNeg n A) = iterNeg n (map f A) := by induction n <;> simp_all
@[simp, grind =] theorem map_id {V : Type*} (A : Formula V) : map id A = A := by
  induction A <;> simp_all
@[simp, grind =] theorem map_map {U V W : Type*} (g : V → W) (f : U → V) (A : Formula U) :
    map g (map f A) = map (g ∘ f) A := by induction A <;> simp_all

/-- Uniform substitution `Formula.bind σ A` replacing each variable $p$ by $\sigma(p)$. -/
def bind {V W : Type*} (σ : V → Formula W) : Formula V → Formula W
  | .var p => σ p
  | .conj A B => .conj (bind σ A) (bind σ B)
  | .disj A B => .disj (bind σ A) (bind σ B)
  | .neg A => .neg (bind σ A)

@[simp, grind =] lemma bind_var {V W : Type*} (σ : V → Formula W) (p : V) :
    bind σ (.var p) = σ p := rfl
@[simp, grind =] lemma bind_conj {V W : Type*} (σ : V → Formula W) (A B : Formula V) :
    bind σ (.conj A B) = .conj (bind σ A) (bind σ B) := rfl
@[simp, grind =] lemma bind_disj {V W : Type*} (σ : V → Formula W) (A B : Formula V) :
    bind σ (.disj A B) = .disj (bind σ A) (bind σ B) := rfl
@[simp, grind =] lemma bind_neg {V W : Type*} (σ : V → Formula W) (A : Formula V) :
    bind σ (.neg A) = .neg (bind σ A) := rfl
@[simp, grind =] theorem bind_iterNeg {V W : Type*} (σ : V → Formula W) (n : ℕ) (A : Formula V) :
    bind σ (iterNeg n A) = iterNeg n (bind σ A) := by induction n <;> simp_all
@[simp, grind =] theorem bind_var_self {V : Type*} (A : Formula V) : bind Formula.var A = A := by
  induction A <;> simp_all
@[simp, grind =] theorem bind_bind {U V W : Type*} (τ : V → Formula W) (σ : U → Formula V)
    (A : Formula U) : bind τ (bind σ A) = bind (fun p ↦ bind τ (σ p)) A := by
  induction A <;> simp_all

/-- Variable renaming `Formula.map` coincides with atomic substitution via `Formula.bind`. -/
theorem map_eq_bind {V W : Type*} (f : V → W) (A : Formula V) :
    map f A = bind (fun p ↦ .var (f p)) A := by induction A <;> simp_all

/-- Homomorphic extension of a valuation $v : V \to \mathscr{U}$ in $\mathcal{M}^{\mathbf{CNL}_4^2}$
(using $4\mathcal{Q}$ meet/join and cyclic negation). -/
def evalCNL {V : Type*} (v : V → FourVal) : Formula V → FourVal
  | .var p => v p
  | .conj A B => (evalCNL v A).qInf (evalCNL v B)
  | .disj A B => (evalCNL v A).qSup (evalCNL v B)
  | .neg A => (evalCNL v A).cyclicNeg

@[simp, grind =] lemma evalCNL_var {V : Type*} (v : V → FourVal) (p : V) :
    evalCNL v (.var p) = v p := rfl
@[simp, grind =] lemma evalCNL_conj {V : Type*} (v : V → FourVal) (A B : Formula V) :
    evalCNL v (.conj A B) = (evalCNL v A).qInf (evalCNL v B) := rfl
@[simp, grind =] lemma evalCNL_disj {V : Type*} (v : V → FourVal) (A B : Formula V) :
    evalCNL v (.disj A B) = (evalCNL v A).qSup (evalCNL v B) := rfl
@[simp, grind =] lemma evalCNL_neg {V : Type*} (v : V → FourVal) (A : Formula V) :
    evalCNL v (.neg A) = (evalCNL v A).cyclicNeg := rfl
@[simp, grind =] theorem evalCNL_iterNeg {V : Type*} (v : V → FourVal) (n : ℕ) (A : Formula V) :
    evalCNL v (iterNeg n A) = FourVal.cyclicNeg^[n] (evalCNL v A) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterNeg_succ, evalCNL_neg, Function.iterate_succ_apply', ih]
@[simp, grind =] theorem evalCNL_map {V W : Type*} (v : W → FourVal) (f : V → W) (A : Formula V) :
    evalCNL v (map f A) = evalCNL (v ∘ f) A := by induction A <;> simp_all
@[simp, grind =] theorem evalCNL_bind {V W : Type*} (v : W → FourVal) (σ : V → Formula W)
    (A : Formula V) : evalCNL v (bind σ A) = evalCNL (fun p ↦ evalCNL v (σ p)) A := by
  induction A <;> simp_all

/-- Homomorphic extension of a valuation $v : V \to \mathscr{U}$ in
$\mathcal{M}^{\mathbf{CNLL}_4^2}$ (using $4\mathcal{LQ}$ meet/join and cyclic negation). -/
def evalCNLL {V : Type*} (v : V → FourVal) : Formula V → FourVal
  | .var p => v p
  | .conj A B => (evalCNLL v A).lqInf (evalCNLL v B)
  | .disj A B => (evalCNLL v A).lqSup (evalCNLL v B)
  | .neg A => (evalCNLL v A).cyclicNeg

@[simp, grind =] lemma evalCNLL_var {V : Type*} (v : V → FourVal) (p : V) :
    evalCNLL v (.var p) = v p := rfl
@[simp, grind =] lemma evalCNLL_conj {V : Type*} (v : V → FourVal) (A B : Formula V) :
    evalCNLL v (.conj A B) = (evalCNLL v A).lqInf (evalCNLL v B) := rfl
@[simp, grind =] lemma evalCNLL_disj {V : Type*} (v : V → FourVal) (A B : Formula V) :
    evalCNLL v (.disj A B) = (evalCNLL v A).lqSup (evalCNLL v B) := rfl
@[simp, grind =] lemma evalCNLL_neg {V : Type*} (v : V → FourVal) (A : Formula V) :
    evalCNLL v (.neg A) = (evalCNLL v A).cyclicNeg := rfl
@[simp, grind =] theorem evalCNLL_iterNeg {V : Type*} (v : V → FourVal) (n : ℕ) (A : Formula V) :
    evalCNLL v (iterNeg n A) = FourVal.cyclicNeg^[n] (evalCNLL v A) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterNeg_succ, evalCNLL_neg, Function.iterate_succ_apply', ih]
@[simp, grind =] theorem evalCNLL_map {V W : Type*} (v : W → FourVal) (f : V → W) (A : Formula V) :
    evalCNLL v (map f A) = evalCNLL (v ∘ f) A := by induction A <;> simp_all
@[simp, grind =] theorem evalCNLL_bind {V W : Type*} (v : W → FourVal) (σ : V → Formula W)
    (A : Formula V) : evalCNLL v (bind σ A) = evalCNLL (fun p ↦ evalCNLL v (σ p)) A := by
  induction A <;> simp_all

/-- Uniform matrix valuation parameterized by `L : CyclicLogic`, dispatching to `Formula.evalCNL`
for `.cnl` and `Formula.evalCNLL` for `.cnll`. -/
def eval {V : Type*} : CyclicLogic → (V → FourVal) → Formula V → FourVal
  | .cnl, v, A => evalCNL v A
  | .cnll, v, A => evalCNLL v A

@[simp, grind =] lemma eval_cnl {V : Type*} (v : V → FourVal) (A : Formula V) :
    eval .cnl v A = evalCNL v A := rfl
@[simp, grind =] lemma eval_cnll {V : Type*} (v : V → FourVal) (A : Formula V) :
    eval .cnll v A = evalCNLL v A := rfl
@[simp, grind =] lemma eval_var {V : Type*} (L : CyclicLogic) (v : V → FourVal) (p : V) :
    eval L v (.var p) = v p := by cases L <;> rfl
@[simp, grind =] lemma eval_neg {V : Type*} (L : CyclicLogic) (v : V → FourVal) (A : Formula V) :
    eval L v (.neg A) = (eval L v A).cyclicNeg := by cases L <;> rfl
@[simp, grind =] theorem eval_iterNeg {V : Type*} (L : CyclicLogic) (v : V → FourVal) (n : ℕ)
    (A : Formula V) : eval L v (iterNeg n A) = FourVal.cyclicNeg^[n] (eval L v A) := by
  cases L <;> simp
@[simp, grind =] theorem eval_map {V W : Type*} (L : CyclicLogic) (v : W → FourVal) (f : V → W)
    (A : Formula V) : eval L v (map f A) = eval L (v ∘ f) A := by cases L <;> simp
@[simp, grind =] theorem eval_bind {V W : Type*} (L : CyclicLogic) (v : W → FourVal)
    (σ : V → Formula W) (A : Formula V) :
    eval L v (bind σ A) = eval L (fun p ↦ eval L v (σ p)) A := by cases L <;> simp

/-- Semantic consequence $A \vDash_L B$ for $L \in \{\mathbf{CNL}_4^2, \mathbf{CNLL}_4^2\}$:
preservation of designated truth values ($\mathcal{D} = \{\mathbf{T}, \mathbf{TU}\}$) across all
valuations $v : V \to \mathscr{U}$. -/
def SemConseq {V : Type*} (L : CyclicLogic) (A B : Formula V) : Prop :=
  ∀ v : V → FourVal, (eval L v A).IsDesignated → (eval L v B).IsDesignated

lemma semConseq_def {V : Type*} (L : CyclicLogic) (A B : Formula V) :
    SemConseq L A B ↔ ∀ v : V → FourVal, (eval L v A).IsDesignated → (eval L v B).IsDesignated :=
  Iff.rfl
@[grind =] theorem semConseq_cnl_iff {V : Type*} (A B : Formula V) :
    SemConseq .cnl A B ↔
      ∀ v : V → FourVal, (evalCNL v A).IsDesignated → (evalCNL v B).IsDesignated := Iff.rfl
@[grind =] theorem semConseq_cnll_iff {V : Type*} (A B : Formula V) :
    SemConseq .cnll A B ↔
      ∀ v : V → FourVal, (evalCNLL v A).IsDesignated → (evalCNLL v B).IsDesignated := Iff.rfl

/-- Reflexivity of semantic consequence: $A \vDash_L A$. -/
theorem SemConseq.refl {V : Type*} (L : CyclicLogic) (A : Formula V) : SemConseq L A A :=
  fun _ h ↦ h
/-- Transitivity (cut) of semantic consequence: $A \vDash_L B$ and $B \vDash_L C$ imply
$A \vDash_L C$. -/
theorem SemConseq.trans {V : Type*} {L : CyclicLogic} {A B C : Formula V}
    (hAB : SemConseq L A B) (hBC : SemConseq L B C) : SemConseq L A C :=
  fun v hA ↦ hBC v (hAB v hA)
/-- Semantic consequence is closed under uniform substitution `Formula.bind`. -/
theorem SemConseq.subst {V W : Type*} {L : CyclicLogic} {A B : Formula V}
    (σ : V → Formula W) (h : SemConseq L A B) : SemConseq L (bind σ A) (bind σ B) := by
  intro v hA; rw [eval_bind] at hA ⊢; exact h (fun p ↦ eval L v (σ p)) hA
/-- Semantic consequence is closed under variable renaming `Formula.map`. -/
theorem SemConseq.map {V W : Type*} {L : CyclicLogic} {A B : Formula V}
    (f : V → W) (h : SemConseq L A B) : SemConseq L (map f A) (map f B) := by
  intro v hA; rw [eval_map] at hA ⊢; exact h (v ∘ f) hA

/-- For any $\mathbf{CNL}_4^2$-valuation $v$, $v({\sim}A) \in \mathcal{D}$ iff
$v(A) \notin \mathcal{A}$. -/
@[grind =] theorem evalCNL_neg_isDesignated_iff {V : Type*} (v : V → FourVal) (A : Formula V) :
    (evalCNL v (.neg A)).IsDesignated ↔ ¬(evalCNL v A).IsAntiDesignated := by simp
/-- For any $\mathbf{CNL}_4^2$-valuation $v$, $v({\sim}A) \in \mathcal{A}$ iff
$v(A) \in \mathcal{D}$. -/
@[grind =] theorem evalCNL_neg_isAntiDesignated_iff {V : Type*} (v : V → FourVal) (A : Formula V) :
    (evalCNL v (.neg A)).IsAntiDesignated ↔ (evalCNL v A).IsDesignated := by simp
/-- For any $\mathbf{CNL}_4^2$-valuation $v$, $v(A \wedge B) \in \mathcal{D}$ iff
$v(A) \in \mathcal{D}$ and $v(B) \in \mathcal{D}$. -/
@[grind =] theorem evalCNL_conj_isDesignated_iff {V : Type*} (v : V → FourVal) (A B : Formula V) :
    (evalCNL v (.conj A B)).IsDesignated ↔
      (evalCNL v A).IsDesignated ∧ (evalCNL v B).IsDesignated := by simp
/-- For any $\mathbf{CNL}_4^2$-valuation $v$, $v(A \wedge B) \in \mathcal{A}$ iff
$v(A) \in \mathcal{A}$ or $v(B) \in \mathcal{A}$. -/
@[grind =] theorem evalCNL_conj_isAntiDesignated_iff {V : Type*} (v : V → FourVal)
    (A B : Formula V) :
    (evalCNL v (.conj A B)).IsAntiDesignated ↔
      (evalCNL v A).IsAntiDesignated ∨ (evalCNL v B).IsAntiDesignated := by simp
/-- For any $\mathbf{CNL}_4^2$-valuation $v$, $v(A \vee B) \in \mathcal{D}$ iff
$v(A) \in \mathcal{D}$ or $v(B) \in \mathcal{D}$. -/
@[grind =] theorem evalCNL_disj_isDesignated_iff {V : Type*} (v : V → FourVal) (A B : Formula V) :
    (evalCNL v (.disj A B)).IsDesignated ↔
      (evalCNL v A).IsDesignated ∨ (evalCNL v B).IsDesignated := by simp
/-- For any $\mathbf{CNL}_4^2$-valuation $v$, $v(A \vee B) \in \mathcal{A}$ iff
$v(A) \in \mathcal{A}$ and $v(B) \in \mathcal{A}$. -/
@[grind =] theorem evalCNL_disj_isAntiDesignated_iff {V : Type*} (v : V → FourVal)
    (A B : Formula V) :
    (evalCNL v (.disj A B)).IsAntiDesignated ↔
      (evalCNL v A).IsAntiDesignated ∧ (evalCNL v B).IsAntiDesignated := by simp

/-- For any $\mathbf{CNLL}_4^2$-valuation $v$, $v(A \wedge B) \in \mathcal{D}$ iff
$v(A) \in \mathcal{D}$ and $v(B) \in \mathcal{D}$. -/
@[grind =] theorem evalCNLL_conj_isDesignated_iff {V : Type*} (v : V → FourVal) (A B : Formula V) :
    (evalCNLL v (.conj A B)).IsDesignated ↔
      (evalCNLL v A).IsDesignated ∧ (evalCNLL v B).IsDesignated := by simp
/-- For any $\mathbf{CNLL}_4^2$-valuation $v$, $v(A \vee B) \in \mathcal{D}$ iff
$v(A) \in \mathcal{D}$ or $v(B) \in \mathcal{D}$. -/
@[grind =] theorem evalCNLL_disj_isDesignated_iff {V : Type*} (v : V → FourVal) (A B : Formula V) :
    (evalCNLL v (.disj A B)).IsDesignated ↔
      (evalCNLL v A).IsDesignated ∨ (evalCNLL v B).IsDesignated := by simp
/-- For any $\mathbf{CNLL}_4^2$-valuation $v$, $v({\sim}A) \in \mathcal{D}$ iff
$v(A) \notin \mathcal{A}$. -/
@[grind =] theorem evalCNLL_neg_isDesignated_iff {V : Type*} (v : V → FourVal) (A : Formula V) :
    (evalCNLL v (.neg A)).IsDesignated ↔ ¬(evalCNLL v A).IsAntiDesignated := by simp
/-- For any $\mathbf{CNLL}_4^2$-valuation $v$, $v({\sim}A) \in \mathcal{A}$ iff
$v(A) \in \mathcal{D}$. -/
@[grind =] theorem evalCNLL_neg_isAntiDesignated_iff {V : Type*} (v : V → FourVal)
    (A : Formula V) :
    (evalCNLL v (.neg A)).IsAntiDesignated ↔ (evalCNLL v A).IsDesignated := by simp
/-- Exact characterization of anti-designation for conjunction in $\mathbf{CNLL}_4^2$:
$v(A \wedge B) \in \mathcal{A}$ iff at least one of $v(A), v(B)$ lies in $\mathcal{A}$ and neither
equals $\mathbf{FU}$. -/
@[grind =] theorem evalCNLL_conj_isAntiDesignated_iff {V : Type*} (v : V → FourVal)
    (A B : Formula V) :
    (evalCNLL v (.conj A B)).IsAntiDesignated ↔
      ((evalCNLL v A).IsAntiDesignated ∨ (evalCNLL v B).IsAntiDesignated) ∧
        ((evalCNLL v A).IsDesignated ∨ (evalCNLL v A).IsAntiDesignated) ∧
        ((evalCNLL v B).IsDesignated ∨ (evalCNLL v B).IsAntiDesignated) := by simp
/-- Exact characterization of anti-designation for disjunction in $\mathbf{CNLL}_4^2$:
$v(A \vee B) \in \mathcal{A}$ iff at least one of $v(A), v(B)$ lies in $\mathcal{A}$ and neither
equals $\mathbf{T}$. -/
@[grind =] theorem evalCNLL_disj_isAntiDesignated_iff {V : Type*} (v : V → FourVal)
    (A B : Formula V) :
    (evalCNLL v (.disj A B)).IsAntiDesignated ↔
      ((evalCNLL v A).IsAntiDesignated ∨ (evalCNLL v B).IsAntiDesignated) ∧
        (¬(evalCNLL v A).IsDesignated ∨ (evalCNLL v A).IsAntiDesignated) ∧
        (¬(evalCNLL v B).IsDesignated ∨ (evalCNLL v B).IsAntiDesignated) := by simp
/-- Uniform designated-value characterization of conjunction across both logics. -/
theorem eval_conj_isDesignated_iff {V : Type*} (L : CyclicLogic) (v : V → FourVal)
    (A B : Formula V) :
    (eval L v (.conj A B)).IsDesignated ↔
      (eval L v A).IsDesignated ∧ (eval L v B).IsDesignated := by cases L <;> simp
/-- Uniform designated-value characterization of disjunction across both logics. -/
theorem eval_disj_isDesignated_iff {V : Type*} (L : CyclicLogic) (v : V → FourVal)
    (A B : Formula V) :
    (eval L v (.disj A B)).IsDesignated ↔
      (eval L v A).IsDesignated ∨ (eval L v B).IsDesignated := by cases L <;> simp

/-- Concrete non-vacuity witness for `Formula.SemConseq` in $\mathbf{CNL}_4^2$:
$p_0 \wedge p_1 \vDash_{\mathbf{CNL}_4^2} p_0$. -/
theorem exists_semConseq_cnl : ∃ A B : Formula (Fin 2), SemConseq .cnl A B :=
  ⟨.conj (.var 0) (.var 1), .var 0, fun v h ↦
    ((evalCNL_conj_isDesignated_iff v (.var 0) (.var 1)).mp h).1⟩

/-- Concrete non-tautology witness for `Formula.SemConseq` in $\mathbf{CNL}_4^2$:
$p_0 \not\vDash_{\mathbf{CNL}_4^2} p_1$. -/
theorem exists_not_semConseq_cnl : ∃ A B : Formula (Fin 2), ¬SemConseq .cnl A B := by
  refine ⟨.var 0, .var 1, fun h ↦ ?_⟩
  have h1 := h (fun i ↦ if i = 0 then .t else .f) (by simp)
  simp at h1

/-- Separation witness showing $\vDash_{\mathbf{CNL}_4^2} \not\subseteq \vDash_{\mathbf{CNLL}_4^2}$:
${\sim}(p_0 \wedge p_1) \vDash_{\mathbf{CNL}_4^2} {\sim}p_0 \wedge {\sim}p_1$, failing in
$\mathbf{CNLL}_4^2$ at $v(p_0) = \mathbf{FU}, v(p_1) = \mathbf{TU}$. -/
theorem exists_cnlSemConseq_not_cnllSemConseq :
    ∃ A B : Formula (Fin 2), SemConseq .cnl A B ∧ ¬SemConseq .cnll A B := by
  refine ⟨.neg (.conj (.var 0) (.var 1)), .conj (.neg (.var 0)) (.neg (.var 1)), ?_, ?_⟩
  · intro v h
    rw [eval_cnl, evalCNL_neg_isDesignated_iff, evalCNL_conj_isAntiDesignated_iff, not_or] at h
    rw [eval_cnl, evalCNL_conj_isDesignated_iff, evalCNL_neg_isDesignated_iff,
      evalCNL_neg_isDesignated_iff]
    exact h
  · intro h
    have h1 := h (fun i ↦ if i = 0 then .fu else .tu) (by decide)
    revert h1; decide

/-- Separation witness showing $\vDash_{\mathbf{CNLL}_4^2} \not\subseteq \vDash_{\mathbf{CNL}_4^2}$:
${\sim}(p_0 \vee p_1) \vDash_{\mathbf{CNLL}_4^2} {\sim}p_0 \vee p_1$, failing in
$\mathbf{CNL}_4^2$ at $v(p_0) = \mathbf{TU}, v(p_1) = \mathbf{FU}$. -/
theorem exists_cnllSemConseq_not_cnlSemConseq :
    ∃ A B : Formula (Fin 2), SemConseq .cnll A B ∧ ¬SemConseq .cnl A B := by
  refine ⟨.neg (.disj (.var 0) (.var 1)), .disj (.neg (.var 0)) (.var 1), ?_, ?_⟩
  · intro v h
    rw [eval_cnll, evalCNLL_neg_isDesignated_iff, evalCNLL_disj_isAntiDesignated_iff] at h
    rw [eval_cnll, evalCNLL_disj_isDesignated_iff, evalCNLL_neg_isDesignated_iff]
    cases hv0 : v 0 <;> cases hv1 : v 1 <;> simp_all
  · intro h
    have h1 := h (fun i ↦ if i = 0 then .tu else .fu) (by decide)
    revert h1; decide

end Formula

end PropositionalLanguage

end Papers.arxiv_2204_06733
