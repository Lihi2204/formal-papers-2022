module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dafa Li, "Simplifying the axiomatization
   for the order affine geometry", arXiv:2205.05162v1, https://arxiv.org/abs/2205.05162v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05162.AxiomsAndRedundancy

/-!
# Natural-Deduction Derivations in Appendices A–E (`arXiv:2205.05162v1`)

Formalization of the clause-by-clause natural-deduction derivations in Appendices A–E of Dafa Li,
*Simplifying the axiomatization for the order affine geometry*: deriving the four disjunctive
clauses `W1`–`W4` of axiom `I.7` from axioms `I.5`, `I.6`, and `ODO` (Appendices A–D), and
deriving axiom `I.6` from axioms `I.7`, `I.8`, and `ODO` (Appendix E), proved under standard Lean
axioms.

## Main declarations

- Symmetry of inopposite direction: `EqOO` (with `eqOO_def` and `eqOO_iff`).
- Appendix A (`I.6` implies `W1`): `w1_of_axiomI6`.
- Appendix B (deriving `W2` from `I.5`, `I.6`, and `ODO`):
  `eqOO_of_not_exists_undir_self_axiomODO`, `eqOO_of_axiomI5_axiomODO`,
  `w2_of_axiomI5_axiomI6_eqOO`, `w2_of_axiomI5_axiomI6_axiomODO`.
- Appendix C (deriving `W3` from `I.5`, `I.6`, and `ODO`): `w3_of_axiomI5_axiomI6_axiomODO`.
- Appendix D (`I.6` implies `W4`): `w4_of_axiomI6`.
- Appendix E (deriving `I.6` from `I.7`, `I.8`, and `ODO`):
  `axiomI6_of_axiomI7_axiomI8_axiomODO`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2205.05162v1`),
Appendices A–E:
- Appendix A: `w1_of_axiomI6`.
- Appendix B, `\label{oo}` (Eq. (24)): `EqOO`, `eqOO_def`, `eqOO_iff`,
  `w2_of_axiomI5_axiomI6_axiomODO`.
- Appendix B.1: `eqOO_of_not_exists_undir_self_axiomODO`, `eqOO_of_axiomI5_axiomODO`.
- Appendix B.2: `w2_of_axiomI5_axiomI6_eqOO`.
- Appendix C: `w3_of_axiomI5_axiomI6_axiomODO`.
- Appendix D: `w4_of_axiomI6`.
- Appendix E: `axiomI6_of_axiomI7_axiomI8_axiomODO`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_05162

open PaperLib.OrderedAffineGeometry

/-! ### Appendix A: Axiom I.6 implies W1 -/

section AppendixA

variable {L : Type*}

/-- Classically, axiom `I.6` implies the first disjunctive clause `W1` of axiom `I.7`. -/
theorem w1_of_axiomI6 {Undir : L → L → Prop} {rev : L → L}
    (hI6 : AxiomI6 Undir) : W1 Undir rev := by
  classical
  rw [w1_iff]
  intro l m n
  by_cases hlm : Undir l m
  · exact Or.inr (Or.inr ((axiomI6_iff.mp hI6) l m hlm n))
  · exact Or.inl hlm

end AppendixA

/-! ### Appendix B: Deriving W2 from axioms I.5, I.6, and ODO -/

section AppendixB

variable {L : Type*}

/-- Symmetry property of inopposite direction: for all lines `x` and `y`, if `x` is unequally
directed with `rev y`, then `y` is unequally directed with `rev x`. -/
def EqOO (Undir : L → L → Prop) (rev : L → L) : Prop :=
  ∀ x y, Undir x (rev y) → Undir y (rev x)

/-- Definitional unfolding of `EqOO`. -/
theorem eqOO_def (Undir : L → L → Prop) (rev : L → L) :
    EqOO Undir rev = ∀ x y, Undir x (rev y) → Undir y (rev x) :=
  (rfl)

/-- Logical unfolding of `EqOO`. -/
@[simp, grind =]
theorem eqOO_iff {Undir : L → L → Prop} {rev : L → L} :
    EqOO Undir rev ↔ ∀ x y, Undir x (rev y) → Undir y (rev x) :=
  Iff.rfl

/-- Classically, if no line is unequally directed with itself (`¬ ∃ x, Undir x x`) and axiom `ODO`
holds, then `EqOO` holds. -/
theorem eqOO_of_not_exists_undir_self_axiomODO {Undir : L → L → Prop} {rev : L → L}
    (hIrr : ¬ ∃ x, Undir x x) (hODO : AxiomODO Undir rev) :
    EqOO Undir rev := by
  classical
  rw [eqOO_iff]
  intro x y hxry
  have hyy : ¬ Undir y y := fun hy ↦ hIrr ⟨y, hy⟩
  by_contra hnyrx
  exact (axiomODO_iff.mp hODO) y x y ⟨hnyrx, hyy⟩ hxry

/-- Classically, axioms `I.5` and `ODO` imply `EqOO`. -/
theorem eqOO_of_axiomI5_axiomODO {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hODO : AxiomODO Undir rev) :
    EqOO Undir rev :=
  eqOO_of_not_exists_undir_self_axiomODO
    (fun ⟨x, hxx⟩ ↦ (axiomI5_iff.mp hI5) x hxx) hODO

/-- Classically, axioms `I.5`, `I.6`, and `EqOO` imply the second disjunctive clause `W2` of
axiom `I.7`. -/
theorem w2_of_axiomI5_axiomI6_eqOO {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hI6 : AxiomI6 Undir) (hOO : EqOO Undir rev) :
    W2 Undir rev := by
  classical
  rw [w2_iff]
  intro l m n
  by_cases hlrm : Undir l (rev m)
  · by_cases hln : Undir l n
    · exact Or.inr (Or.inr (Or.inl hln))
    · have hrmn : Undir (rev m) n := ((axiomI6_iff.mp hI6) l (rev m) hlrm n).resolve_left hln
      have hnrm : Undir n (rev m) :=
        ((axiomI6_iff.mp hI6) (rev m) n hrmn (rev m)).resolve_left ((axiomI5_iff.mp hI5) (rev m))
      exact Or.inr (Or.inr (Or.inr ((eqOO_iff.mp hOO) n m hnrm)))
  · exact Or.inr (Or.inl hlrm)

/-- Classically, axioms `I.5`, `I.6`, and `ODO` imply the second disjunctive clause `W2` of
axiom `I.7`. -/
theorem w2_of_axiomI5_axiomI6_axiomODO {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hI6 : AxiomI6 Undir) (hODO : AxiomODO Undir rev) :
    W2 Undir rev :=
  w2_of_axiomI5_axiomI6_eqOO hI5 hI6 (eqOO_of_axiomI5_axiomODO hI5 hODO)

end AppendixB

/-! ### Appendix C: Deriving W3 from axioms I.5, I.6, and ODO -/

section AppendixC

variable {L : Type*}

/-- Classically, axioms `I.5`, `I.6`, and `ODO` imply the third disjunctive clause `W3` of
axiom `I.7`. -/
theorem w3_of_axiomI5_axiomI6_axiomODO {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hI6 : AxiomI6 Undir) (hODO : AxiomODO Undir rev) :
    W3 Undir rev := by
  classical
  rw [w3_iff]
  intro l m n
  by_cases hlrm : Undir l (rev m)
  · by_cases hlrn : Undir l (rev n)
    · exact Or.inr (Or.inr (Or.inl hlrn))
    · have hrmrn : Undir (rev m) (rev n) :=
        ((axiomI6_iff.mp hI6) l (rev m) hlrm (rev n)).resolve_left hlrn
      have hrnrm : Undir (rev n) (rev m) :=
        ((axiomI6_iff.mp hI6) (rev m) (rev n) hrmrn (rev m)).resolve_left
          ((axiomI5_iff.mp hI5) (rev m))
      have hnnrrn : ¬ Undir n (rev (rev n)) :=
        (axiomODO_iff.mp hODO) l n (rev n) ⟨hlrn, hlrn⟩
      have hnm : Undir n m := by
        by_contra hnnm
        exact (axiomODO_iff.mp hODO) n (rev n) m ⟨hnnrrn, hnnm⟩ hrnrm
      have hmn : Undir m n :=
        ((axiomI6_iff.mp hI6) n m hnm n).resolve_left ((axiomI5_iff.mp hI5) n)
      exact Or.inr (Or.inr (Or.inr hmn))
  · exact Or.inr (Or.inl hlrm)

end AppendixC

/-! ### Appendix D: Axiom I.6 implies W4 -/

section AppendixD

variable {L : Type*}

/-- Classically, axiom `I.6` implies the fourth disjunctive clause `W4` of axiom `I.7`. -/
theorem w4_of_axiomI6 {Undir : L → L → Prop} {rev : L → L}
    (hI6 : AxiomI6 Undir) : W4 Undir rev := by
  classical
  rw [w4_iff]
  intro l m n
  by_cases hlm : Undir l m
  · exact Or.inr (Or.inr ((axiomI6_iff.mp hI6) l m hlm (rev n)))
  · exact Or.inl hlm

end AppendixD

/-! ### Appendix E: Deriving axiom I.6 from axioms I.7, I.8, and ODO -/

section AppendixE

variable {L : Type*}

/-- Classically, axioms `I.7`, `I.8`, and `ODO` imply axiom `I.6`. -/
theorem axiomI6_of_axiomI7_axiomI8_axiomODO {Undir : L → L → Prop} {rev : L → L}
    (hI7 : AxiomI7 Undir rev) (hI8 : AxiomI8 Undir rev) (hODO : AxiomODO Undir rev) :
    AxiomI6 Undir := by
  classical
  rw [axiomI6_iff]
  intro x y hxy z
  by_cases hxz : Undir x z
  · exact Or.inl hxz
  · refine Or.inr ?_
    by_cases hxry : Undir x (rev y)
    · rcases (axiomI7_iff.mp hI7) x y z ⟨hxy, hxry⟩ with ⟨hxz', _⟩ | ⟨hyz, _⟩
      · exact False.elim (hxz hxz')
      · exact hyz
    · have hnyrz : ¬ Undir y (rev z) :=
        (axiomODO_iff.mp hODO) x y z ⟨hxry, hxz⟩
      have hnzrrz : ¬ Undir z (rev (rev z)) :=
        (axiomODO_iff.mp hODO) y z (rev z) ⟨hnyrz, hnyrz⟩
      have hzrrrz : Undir z (rev (rev (rev z))) :=
        ((axiomI8_iff.mp hI8) z (rev (rev z))).resolve_left hnzrrz
      have hzrz : Undir z (rev z) := by
        by_contra hnzrz
        exact (axiomODO_iff.mp hODO) z z (rev (rev z)) ⟨hnzrz, hnzrrz⟩ hzrrrz
      by_contra hnyz
      exact (axiomODO_iff.mp hODO) y z z ⟨hnyrz, hnyz⟩ hzrz

end AppendixE

end Papers.arxiv_2205_05162
