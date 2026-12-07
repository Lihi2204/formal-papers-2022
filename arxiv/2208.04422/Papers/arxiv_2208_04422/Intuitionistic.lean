module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophia Knight, Pavel Naumov, Qi Shi,
   Vigasan Suntharraj, "Truth Set Algebra: A New Way to Prove Undefinability", arXiv:2208.04422
   (v1), https://arxiv.org/abs/2208.04422. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04422.Classical
public import PaperLib.Logic.Intuitionistic.Lindenbaum
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Order.UpperLower.CompleteLattice

import Mathlib.Order.ULift

/-!
# Intuitionistic Propositional Logic and Mutual Connective Undefinability

This module formalizes Section 4 (Intuitionistic Logic) of Sophia Knight, Pavel Naumov, Qi Shi,
and Vigasan Suntharraj, *"Truth Set Algebra: A New Way to Prove Undefinability"*
(`arXiv:2208.04422v2`), proving via truth-set algebra over finite Kripke posets that each of the
four intuitionistic connectives `→`, `¬`, `∨`, and `∧` is undefinable in terms of the remaining
three connectives.

## Main declarations

- Kripke forcing and algebraic bridge: `IntForces`, `IntForces.mono`, `intForces_bind`,
  `toIntFormula`, `eval_toIntFormula_toDual_upperSet`, `intForces_iff_mem_ofDual_eval`.
- Truth sets and semantic equivalence: `intTruthSet`, `upperHimp`, `upperNeg`, `IntSemEquiv`,
  `IntSemEquiv.refl`, `IntSemEquiv.symm`, `IntSemEquiv.trans`, `IntSemEquiv.bind`,
  `IntSemEquiv.toType`.
- Connective-omitting syntactic fragments: `PropFormula₁.UsesNoImp`, `PropFormula₁.UsesNoNeg`,
  `PropFormula₁.UsesNoOr`, `PropFormula₁.UsesNoAnd` and their substitution closure lemmas.
- Finite Kripke countermodel posets: `FiveWorld` (`w < u < v` and `w < s < t`) and `ThreeWorld`
  (`root < left` and `root < right`).
- Undefinability of `→` from `{¬, ∧, ∨}`: `piOr`, `intFamilyOr`, `mem_intFamilyOr_or_and_neg`,
  `mem_intFamilyOr_of_usesNoImp`, `coe_intTruthSet_piOr_imp`, `imp_not_mem_intFamilyOr`,
  `not_intSemEquiv_imp_of_usesNoImp_twoVar`, `not_intSemEquiv_imp_of_usesNoImp`.
- Undefinability of `¬` from `{∧, ∨, →}`: `piNot`, `intFamilyNot`, `mem_intFamilyNot_or_and_imp`,
  `mem_intFamilyNot_of_usesNoNeg`, `coe_intTruthSet_piNot_neg`, `neg_not_mem_intFamilyNot`,
  `not_intSemEquiv_neg_of_usesNoNeg_unit`, `not_intSemEquiv_neg_of_usesNoNeg`.
- Undefinability of `∨` from `{¬, ∧, →}`: `piImp`, `intFamilyImp`, `mem_intFamilyImp_neg_and_imp`,
  `mem_intFamilyImp_of_usesNoOr`, `coe_intTruthSet_piImp_or`, `or_not_mem_intFamilyImp`,
  `not_intSemEquiv_or_of_usesNoOr_twoVar`, `not_intSemEquiv_or_of_usesNoOr`.
- Undefinability of `∧` from `{¬, ∨, →}`: `piImpTwo`, `intFamilyImpTwo`,
  `mem_intFamilyImpTwo_neg_or_imp`, `mem_intFamilyImpTwo_of_usesNoAnd`,
  `coe_intTruthSet_piImpTwo_and`, `and_not_mem_intFamilyImpTwo`,
  `not_intSemEquiv_and_of_usesNoAnd_twoVar`, `not_intSemEquiv_and_of_usesNoAnd`.

## Source correspondence

All anchors refer to `main.tex` (`arXiv:2208.04422v2`):

- Section 4 (`\section{Intuitionistic Logic}`, lines 382–420):
  - Definition 5 (, lines 390–397): Kripke models `(W, ≤, π)`
    represented via `(W : Type u) [PartialOrder W]` and `π : V → UpperSet W`.
  - Definition 6 (, lines 401–410): `IntForces`, `IntForces.mono`,
    `intForces_bind`, `toIntFormula`, `eval_toIntFormula_toDual_upperSet`,
    `intForces_iff_mem_ofDual_eval`.
  - Definition 7 (, lines 413–415): `intTruthSet`, `upperHimp`,
    `upperNeg`.
  - Definition 8 (lines 417–419): `IntSemEquiv`, `IntSemEquiv.bind`, `IntSemEquiv.toType`.
- Subsection 4.1 (`\subsection{Undefinability of $\to$ through $\neg$, $\wedge$, and $\vee$}`,
  lines 423–483) and Figure 5 (, `Images/or.pdf`):
  - Countermodel frame and valuation (lines 425–427): `FiveWorld`, `piOr`, `intFamilyOr`.
  - Lemma 11 (, lines 443–457): `mem_intFamilyOr_or_and_neg`.
  - Lemma 12 (, lines 459–466): `PropFormula₁.UsesNoImp`,
    `mem_intFamilyOr_of_usesNoImp`.
  - Lemma 13 (lines 469–474): `coe_intTruthSet_piOr_imp`, `imp_not_mem_intFamilyOr`.
  - Theorem 4 (lines 480–482): `not_intSemEquiv_imp_of_usesNoImp_twoVar`,
    `not_intSemEquiv_imp_of_usesNoImp`.
- Subsection 4.2 (`\subsection{Undefinability of $\neg$ through $\wedge$, $\vee$, and $\to$}`,
  lines 486–533) and Figure 6 (, `Images/imp-three.pdf`):
  - Countermodel frame and valuation (lines 488–492): `ThreeWorld`, `piNot`, `intFamilyNot`.
  - Lemma 14 (, lines 505–514): `mem_intFamilyNot_or_and_imp`.
  - Lemma 15 (lines 517–519): `PropFormula₁.UsesNoNeg`, `mem_intFamilyNot_of_usesNoNeg`.
  - Lemma 16 (lines 521–526): `coe_intTruthSet_piNot_neg`, `neg_not_mem_intFamilyNot`.
  - Theorem 5 (, lines 530–532):
    `not_intSemEquiv_neg_of_usesNoNeg_unit`, `not_intSemEquiv_neg_of_usesNoNeg`.
- Subsection 4.3 (`\subsection{Undefinability of $\vee$ through $\neg$, $\wedge$, and $\to$}`,
  lines 534–554) and Figure 7 (, `Images/imp.pdf`):
  - Countermodel valuation, closure, and Theorem 6 (, lines 549–553):
    `piImp`, `intFamilyImp`, `mem_intFamilyImp_neg_and_imp`, `PropFormula₁.UsesNoOr`,
    `mem_intFamilyImp_of_usesNoOr`, `coe_intTruthSet_piImp_or`, `or_not_mem_intFamilyImp`,
    `not_intSemEquiv_or_of_usesNoOr_twoVar`, `not_intSemEquiv_or_of_usesNoOr`.
- Subsection 4.4 (`\subsection{Undefinability of $\wedge$ through $\neg$, $\vee$, $\to$}`,
  lines 557–582) and Figure 8 (, `Images/imp-two.pdf`):
  - Countermodel valuation, closure, and Theorem 7 (, lines 574–581):
    `piImpTwo`, `intFamilyImpTwo`, `mem_intFamilyImpTwo_neg_or_imp`, `PropFormula₁.UsesNoAnd`,
    `mem_intFamilyImpTwo_of_usesNoAnd`, `coe_intTruthSet_piImpTwo_and`,
    `and_not_mem_intFamilyImpTwo`, `not_intSemEquiv_and_of_usesNoAnd_twoVar`,
    `not_intSemEquiv_and_of_usesNoAnd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_04422

universe u v w

section KripkeSemantics

/-- Intuitionistic Kripke forcing relation `w ⊩ φ` at world `w : W` in a Kripke model
`(W, ≤, π)` with partially ordered worlds `W` and persistent valuation `π : V → UpperSet W`. -/
def IntForces {V W : Type*} [PartialOrder W] (π : V → UpperSet W) (w : W) :
    PropFormula₁ V → Prop
  | .var p => w ∈ π p
  | .neg φ => ∀ u : W, w ≤ u → ¬ IntForces π u φ
  | .and φ ψ => IntForces π w φ ∧ IntForces π w ψ
  | .or φ ψ => IntForces π w φ ∨ IntForces π w ψ
  | .imp φ ψ => ∀ u : W, w ≤ u → IntForces π u φ → IntForces π u ψ

/-- Definitional unfolding of `IntForces`. -/
lemma intForces_def {V W : Type*} [PartialOrder W]
    (π : V → UpperSet W) (w : W) (φ : PropFormula₁ V) :
    IntForces π w φ = match φ with
      | .var p => w ∈ π p | .neg ψ => ∀ u : W, w ≤ u → ¬ IntForces π u ψ
      | .and ψ χ => IntForces π w ψ ∧ IntForces π w χ
      | .or ψ χ => IntForces π w ψ ∨ IntForces π w χ
      | .imp ψ χ => ∀ u : W, w ≤ u → IntForces π u ψ → IntForces π u χ := by cases φ <;> rfl

/-- Atomic forcing clause: `w` forces `.var p` iff `w ∈ π p`. -/
@[simp, grind =] lemma intForces_var {V W : Type*} [PartialOrder W]
    (π : V → UpperSet W) (w : W) (p : V) : IntForces π w (.var p) ↔ w ∈ π p := Iff.rfl
/-- Negation forcing clause: `w` forces `.neg φ` iff no `u ≥ w` forces `φ`. -/
@[simp, grind =] lemma intForces_neg {V W : Type*} [PartialOrder W]
    (π : V → UpperSet W) (w : W) (φ : PropFormula₁ V) :
    IntForces π w (.neg φ) ↔ ∀ u : W, w ≤ u → ¬ IntForces π u φ := Iff.rfl
/-- Conjunction forcing clause: `w` forces `.and φ ψ` iff `w` forces both `φ` and `ψ`. -/
@[simp, grind =] lemma intForces_and {V W : Type*} [PartialOrder W]
    (π : V → UpperSet W) (w : W) (φ ψ : PropFormula₁ V) :
    IntForces π w (.and φ ψ) ↔ IntForces π w φ ∧ IntForces π w ψ := Iff.rfl
/-- Disjunction forcing clause: `w` forces `.or φ ψ` iff `w` forces `φ` or `w` forces `ψ`. -/
@[simp, grind =] lemma intForces_or {V W : Type*} [PartialOrder W]
    (π : V → UpperSet W) (w : W) (φ ψ : PropFormula₁ V) :
    IntForces π w (.or φ ψ) ↔ IntForces π w φ ∨ IntForces π w ψ := Iff.rfl
/-- Implication forcing clause: `w` forces `.imp φ ψ` iff every `u ≥ w` forcing `φ` forces `ψ`. -/
@[simp, grind =] lemma intForces_imp {V W : Type*} [PartialOrder W]
    (π : V → UpperSet W) (w : W) (φ ψ : PropFormula₁ V) :
    IntForces π w (.imp φ ψ) ↔ ∀ u : W, w ≤ u → IntForces π u φ → IntForces π u ψ := Iff.rfl

/-- Derived verum `topOf p` is forced at every world in every intuitionistic Kripke model. -/
@[simp, grind =] theorem intForces_topOf {V W : Type*} [PartialOrder W]
    (π : V → UpperSet W) (w : W) (p : V) : IntForces π w (topOf p) ↔ True := by
  simp only [topOf_def, intForces_imp, intForces_var, iff_true]; exact fun _ _ h ↦ h
/-- Derived falsum `botOf p` is never forced at any world in any intuitionistic Kripke model. -/
@[simp, grind =] theorem intForces_botOf {V W : Type*} [PartialOrder W]
    (π : V → UpperSet W) (w : W) (p : V) : IntForces π w (botOf p) ↔ False := by
  simp only [botOf_def, intForces_neg, intForces_topOf, not_true, iff_false]
  exact fun h ↦ h w le_rfl

/-- Persistence (monotonicity) of intuitionistic Kripke forcing along `w ≤ u`. -/
theorem IntForces.mono {V W : Type*} [PartialOrder W] {π : V → UpperSet W}
    {φ : PropFormula₁ V} {w u : W} (hwu : w ≤ u) (h : IntForces π w φ) : IntForces π u φ := by
  induction φ generalizing w u with
  | var _ => exact (π _).upper hwu h
  | neg _ _ => exact fun z huz hz ↦ h z (hwu.trans huz) hz
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hwu h.1, ih₂ hwu h.2⟩
  | or _ _ ih₁ ih₂ => exact h.imp (fun h' ↦ ih₁ hwu h') (fun h' ↦ ih₂ hwu h')
  | imp _ _ _ _ => exact fun z huz hz ↦ h z (hwu.trans huz) hz

/-- Intuitionistic truth set `⟦φ⟧ = {w ∈ W | w ⊩ φ}` bundled as an element of `UpperSet W`. -/
def intTruthSet {V W : Type*} [PartialOrder W]
    (π : V → UpperSet W) (φ : PropFormula₁ V) : UpperSet W :=
  ⟨{w | IntForces π w φ}, fun _ _ hwu hw ↦ hw.mono hwu⟩
/-- Definitional unfolding of `intTruthSet`. -/
lemma intTruthSet_def {V W : Type*} [PartialOrder W] (π : V → UpperSet W) (φ : PropFormula₁ V) :
    intTruthSet π φ = ⟨{w | IntForces π w φ}, fun _ _ hwu hw ↦ hw.mono hwu⟩ := rfl
/-- Underlying carrier set of `intTruthSet π φ`. -/
@[simp, grind =] lemma coe_intTruthSet {V W : Type*} [PartialOrder W]
    (π : V → UpperSet W) (φ : PropFormula₁ V) :
    (intTruthSet π φ : Set W) = {w | IntForces π w φ} := rfl
/-- Membership in `intTruthSet π φ` is intuitionistic Kripke forcing `IntForces π w φ`. -/
@[simp, grind =] lemma mem_intTruthSet_iff {V W : Type*} [PartialOrder W]
    (π : V → UpperSet W) (φ : PropFormula₁ V) (w : W) :
    w ∈ intTruthSet π φ ↔ IntForces π w φ := Iff.rfl

/-- Relative implication operation `{w | ∀ u ≥ w, u ∈ A → u ∈ B}` on `UpperSet W`. -/
def upperHimp {W : Type*} [PartialOrder W] (A B : UpperSet W) : UpperSet W :=
  ⟨{w | ∀ u : W, w ≤ u → u ∈ A → u ∈ B}, fun _ _ hwu hw z huz hzA ↦ hw z (hwu.trans huz) hzA⟩
/-- Definitional unfolding of `upperHimp`. -/
lemma upperHimp_def {W : Type*} [PartialOrder W] (A B : UpperSet W) :
    upperHimp A B = ⟨{w | ∀ u : W, w ≤ u → u ∈ A → u ∈ B},
      fun _ _ hwu hw z huz hzA ↦ hw z (hwu.trans huz) hzA⟩ := rfl
/-- Membership characterization for `upperHimp A B`. -/
@[simp, grind =] lemma mem_upperHimp_iff {W : Type*} [PartialOrder W]
    (A B : UpperSet W) (w : W) : w ∈ upperHimp A B ↔ ∀ u : W, w ≤ u → u ∈ A → u ∈ B := Iff.rfl

/-- Pseudocomplement operation `{w | ∀ u ≥ w, u ∉ A}` on `UpperSet W`. -/
def upperNeg {W : Type*} [PartialOrder W] (A : UpperSet W) : UpperSet W :=
  ⟨{w | ∀ u : W, w ≤ u → u ∉ A}, fun _ _ hwu hw z huz hzA ↦ hw z (hwu.trans huz) hzA⟩
/-- Definitional unfolding of `upperNeg`. -/
lemma upperNeg_def {W : Type*} [PartialOrder W] (A : UpperSet W) :
    upperNeg A = ⟨{w | ∀ u : W, w ≤ u → u ∉ A},
      fun _ _ hwu hw z huz hzA ↦ hw z (hwu.trans huz) hzA⟩ := rfl
/-- Membership characterization for `upperNeg A`. -/
@[simp, grind =] lemma mem_upperNeg_iff {W : Type*} [PartialOrder W]
    (A : UpperSet W) (w : W) : w ∈ upperNeg A ↔ ∀ u : W, w ≤ u → u ∉ A := Iff.rfl

/-- Truth set of an atomic variable `.var p` equals `π p`. -/
@[simp, grind =] lemma intTruthSet_var {V W : Type*} [PartialOrder W]
    (π : V → UpperSet W) (p : V) : intTruthSet π (.var p) = π p := rfl
/-- Truth set of negation `.neg φ` equals `upperNeg (intTruthSet π φ)`. -/
@[simp, grind =] theorem intTruthSet_neg {V W : Type*} [PartialOrder W]
    (π : V → UpperSet W) (φ : PropFormula₁ V) :
    intTruthSet π (.neg φ) = upperNeg (intTruthSet π φ) := rfl
/-- Truth set of conjunction `.and φ ψ` is `intTruthSet π φ ⊔ intTruthSet π ψ` in `UpperSet W`. -/
@[simp, grind =] theorem intTruthSet_and {V W : Type*} [PartialOrder W]
    (π : V → UpperSet W) (φ ψ : PropFormula₁ V) :
    intTruthSet π (.and φ ψ) = intTruthSet π φ ⊔ intTruthSet π ψ := rfl
/-- Truth set of disjunction `.or φ ψ` is `intTruthSet π φ ⊓ intTruthSet π ψ` in `UpperSet W`. -/
@[simp, grind =] theorem intTruthSet_or {V W : Type*} [PartialOrder W]
    (π : V → UpperSet W) (φ ψ : PropFormula₁ V) :
    intTruthSet π (.or φ ψ) = intTruthSet π φ ⊓ intTruthSet π ψ := rfl
/-- Truth set of implication `.imp φ ψ` equals `upperHimp (intTruthSet π φ) (intTruthSet π ψ)`. -/
@[simp, grind =] theorem intTruthSet_imp {V W : Type*} [PartialOrder W]
    (π : V → UpperSet W) (φ ψ : PropFormula₁ V) :
    intTruthSet π (.imp φ ψ) = upperHimp (intTruthSet π φ) (intTruthSet π ψ) := rfl
/-- Truth set of `topOf p` is the universal upper set `⊥ : UpperSet W`. -/
@[simp, grind =] theorem intTruthSet_topOf {V W : Type*} [PartialOrder W]
    (π : V → UpperSet W) (p : V) : intTruthSet π (topOf p) = ⊥ := by ext w; simp
/-- Truth set of `botOf p` is the empty upper set `⊤ : UpperSet W`. -/
@[simp, grind =] theorem intTruthSet_botOf {V W : Type*} [PartialOrder W]
    (π : V → UpperSet W) (p : V) : intTruthSet π (botOf p) = ⊤ := by ext w; simp

/-- Forcing a substituted formula `φ.bind σ` under `π` coincides with forcing `φ` under the
induced persistent valuation `fun p ↦ intTruthSet π (σ p)`. -/
@[simp, grind =] theorem intForces_bind {V V' W : Type*} [PartialOrder W]
    (π : V' → UpperSet W) (w : W) (φ : PropFormula₁ V) (σ : V → PropFormula₁ V') :
    IntForces π w (φ.bind σ) ↔ IntForces (fun p ↦ intTruthSet π (σ p)) w φ := by
  induction φ generalizing w with
  | var _ => exact Iff.rfl
  | neg ψ ih => simp only [PropFormula₁.bind_neg, intForces_neg, ih]
  | and ψ χ ihψ ihχ => simp only [PropFormula₁.bind_and, intForces_and, ihψ, ihχ]
  | or ψ χ ihψ ihχ => simp only [PropFormula₁.bind_or, intForces_or, ihψ, ihχ]
  | imp ψ χ ihψ ihχ => simp only [PropFormula₁.bind_imp, intForces_imp, ihψ, ihχ]

/-- Truth set of a substituted formula `φ.bind σ` equals the truth set of `φ` under the induced
valuation `fun p ↦ intTruthSet π (σ p)`. -/
@[simp, grind =] theorem intTruthSet_bind {V V' W : Type*} [PartialOrder W]
    (π : V' → UpperSet W) (φ : PropFormula₁ V) (σ : V → PropFormula₁ V') :
    intTruthSet π (φ.bind σ) = intTruthSet (fun p ↦ intTruthSet π (σ p)) φ := by
  ext w; exact intForces_bind π w φ σ

/-- Translation from `PropFormula₁ V` into `IntFormula V`, mapping `.neg φ` to
`(toIntFormula φ).neg` and `.imp φ ψ` to `(toIntFormula φ).imp (toIntFormula ψ)`. -/
def toIntFormula {V : Type*} : PropFormula₁ V → IntFormula V
  | .var p => .var p | .neg φ => (toIntFormula φ).neg
  | .and φ ψ => (toIntFormula φ).and (toIntFormula ψ)
  | .or φ ψ => (toIntFormula φ).or (toIntFormula ψ)
  | .imp φ ψ => (toIntFormula φ).imp (toIntFormula ψ)

/-- Definitional unfolding of `toIntFormula`. -/
lemma toIntFormula_def {V : Type*} (φ : PropFormula₁ V) :
    toIntFormula φ = match φ with
      | .var p => .var p | .neg ψ => (toIntFormula ψ).neg
      | .and ψ χ => (toIntFormula ψ).and (toIntFormula χ)
      | .or ψ χ => (toIntFormula ψ).or (toIntFormula χ)
      | .imp ψ χ => (toIntFormula ψ).imp (toIntFormula χ) := by cases φ <;> rfl

/-- Translation `toIntFormula` on an atomic variable `.var p`. -/
@[simp, grind =] lemma toIntFormula_var {V : Type*} (p : V) :
    toIntFormula (PropFormula₁.var p) = .var p := rfl
/-- Translation `toIntFormula` on negation `.neg φ`. -/
@[simp, grind =] lemma toIntFormula_neg {V : Type*} (φ : PropFormula₁ V) :
    toIntFormula (PropFormula₁.neg φ) = (toIntFormula φ).neg := rfl
/-- Translation `toIntFormula` on conjunction `.and φ ψ`. -/
@[simp, grind =] lemma toIntFormula_and {V : Type*} (φ ψ : PropFormula₁ V) :
    toIntFormula (PropFormula₁.and φ ψ) = (toIntFormula φ).and (toIntFormula ψ) := rfl
/-- Translation `toIntFormula` on disjunction `.or φ ψ`. -/
@[simp, grind =] lemma toIntFormula_or {V : Type*} (φ ψ : PropFormula₁ V) :
    toIntFormula (PropFormula₁.or φ ψ) = (toIntFormula φ).or (toIntFormula ψ) := rfl
/-- Translation `toIntFormula` on implication `.imp φ ψ`. -/
@[simp, grind =] lemma toIntFormula_imp {V : Type*} (φ ψ : PropFormula₁ V) :
    toIntFormula (PropFormula₁.imp φ ψ) = (toIntFormula φ).imp (toIntFormula ψ) := rfl

private lemma mem_sdiff_upperSet {W : Type*} [PartialOrder W]
    (U V : UpperSet W) (w : W) : w ∈ V \ U ↔ ∀ u : W, w ≤ u → u ∈ U → u ∈ V := by
  refine ⟨fun hw u hwu huU ↦ ?_, fun h ↦ ?_⟩
  · let P : OrderDual (UpperSet W) :=
      OrderDual.toDual ⟨{z : W | w ≤ z}, fun _ _ hab ha ↦ ha.trans hab⟩
    have hP : P ≤ OrderDual.toDual U ⇨ OrderDual.toDual V := fun _ hz ↦ (V \ U).upper hz hw
    exact (le_himp_iff.mp hP) ⟨hwu, huU⟩
  · let P : OrderDual (UpperSet W) :=
      OrderDual.toDual ⟨{z : W | w ≤ z}, fun _ _ hab ha ↦ ha.trans hab⟩
    exact (le_himp_iff.mpr (fun _ hu ↦ h _ hu.1 hu.2) :
      P ≤ OrderDual.toDual U ⇨ OrderDual.toDual V) le_rfl

private lemma mem_hnot_upperSet {W : Type*} [PartialOrder W]
    (U : UpperSet W) (w : W) : w ∈ ￢U ↔ ∀ u : W, w ≤ u → u ∉ U := by
  rw [← top_sdiff']; simpa only [UpperSet.notMem_top, imp_false] using mem_sdiff_upperSet U ⊤ w

/-- Algebraic Heyting evaluation of `toIntFormula φ` in `OrderDual (UpperSet W)` under
`fun p ↦ OrderDual.toDual (π p)` equals `OrderDual.toDual (intTruthSet π φ)`. -/
theorem eval_toIntFormula_toDual_upperSet {V W : Type*} [PartialOrder W]
    (π : V → UpperSet W) (φ : PropFormula₁ V) :
    (toIntFormula φ).eval (fun p ↦ OrderDual.toDual (π p)) =
      OrderDual.toDual (intTruthSet π φ) := by
  induction φ with
  | var _ => rfl
  | neg ψ ih =>
    rw [toIntFormula_neg, IntFormula.eval_neg, ih]; apply OrderDual.ofDual_inj.mp; ext w
    change w ∈ ￢intTruthSet π ψ ↔ _; rw [mem_hnot_upperSet]; rfl
  | and ψ χ ihψ ihχ => rw [toIntFormula_and, IntFormula.eval_and, ihψ, ihχ]; rfl
  | or ψ χ ihψ ihχ => rw [toIntFormula_or, IntFormula.eval_or, ihψ, ihχ]; rfl
  | imp ψ χ ihψ ihχ =>
    rw [toIntFormula_imp, IntFormula.eval_imp, ihψ, ihχ]; apply OrderDual.ofDual_inj.mp; ext w
    change w ∈ intTruthSet π χ \ intTruthSet π ψ ↔ _; rw [mem_sdiff_upperSet]; rfl

/-- Algebraic Heyting evaluation bridge: `IntForces π w φ` holds if and only if `w` belongs to
`OrderDual.ofDual ((toIntFormula φ).eval (fun p ↦ OrderDual.toDual (π p)))`. -/
theorem intForces_iff_mem_ofDual_eval {V W : Type*} [PartialOrder W]
    (π : V → UpperSet W) (φ : PropFormula₁ V) (w : W) :
    IntForces π w φ ↔
      w ∈ (OrderDual.ofDual
        ((toIntFormula φ).eval (fun p ↦ OrderDual.toDual (π p))) : UpperSet W) := by
  rw [eval_toIntFormula_toDual_upperSet, OrderDual.ofDual_toDual, mem_intTruthSet_iff]

/-- Universe-polymorphic intuitionistic semantic equivalence `φ ≡ ψ`: `φ` and `ψ` have
identical truth sets in every intuitionistic Kripke model `(W, ≤, π)` with `W : Type u`. -/
def IntSemEquiv {V : Type v} (φ ψ : PropFormula₁ V) : Prop :=
  ∀ (W : Type u) [PartialOrder W] (π : V → UpperSet W),
    (intTruthSet π φ : Set W) = (intTruthSet π ψ : Set W)

/-- Definitional unfolding of `IntSemEquiv`. -/
lemma intSemEquiv_def {V : Type v} (φ ψ : PropFormula₁ V) :
    IntSemEquiv.{u, v} φ ψ = ∀ (W : Type u) [PartialOrder W] (π : V → UpperSet W),
      (intTruthSet π φ : Set W) = (intTruthSet π ψ : Set W) := rfl

/-- Characterization of `IntSemEquiv` via equality of underlying truth-set carriers. -/
lemma intSemEquiv_iff {V : Type v} {φ ψ : PropFormula₁ V} :
    IntSemEquiv.{u, v} φ ψ ↔ ∀ (W : Type u) [PartialOrder W] (π : V → UpperSet W),
      (intTruthSet π φ : Set W) = (intTruthSet π ψ : Set W) := Iff.rfl

/-- Characterization of `IntSemEquiv` via equality of bundled `UpperSet` truth sets. -/
theorem intSemEquiv_iff_intTruthSet {V : Type v} {φ ψ : PropFormula₁ V} :
    IntSemEquiv.{u, v} φ ψ ↔ ∀ (W : Type u) [PartialOrder W] (π : V → UpperSet W),
      intTruthSet π φ = intTruthSet π ψ :=
  forall₃_congr fun _ _ _ ↦ SetLike.coe_set_eq

/-- Pointwise forcing characterization of `IntSemEquiv`. -/
theorem intSemEquiv_iff_forall_intForces {V : Type v} {φ ψ : PropFormula₁ V} :
    IntSemEquiv.{u, v} φ ψ ↔
      ∀ (W : Type u) [PartialOrder W] (π : V → UpperSet W) (w : W),
        IntForces π w φ ↔ IntForces π w ψ :=
  forall₃_congr fun _ _ _ ↦ Set.ext_iff

/-- Reflexivity of `IntSemEquiv`. -/
@[refl] theorem IntSemEquiv.refl {V : Type v} (φ : PropFormula₁ V) :
    IntSemEquiv.{u, v} φ φ := fun _ _ _ ↦ rfl
/-- Symmetry of `IntSemEquiv`. -/
@[symm] theorem IntSemEquiv.symm {V : Type v} {φ ψ : PropFormula₁ V}
    (h : IntSemEquiv.{u, v} φ ψ) : IntSemEquiv.{u, v} ψ φ := fun W _ π ↦ (h W π).symm
/-- Transitivity of `IntSemEquiv`. -/
@[trans] theorem IntSemEquiv.trans {V : Type v} {φ ψ χ : PropFormula₁ V}
    (h₁ : IntSemEquiv.{u, v} φ ψ) (h₂ : IntSemEquiv.{u, v} ψ χ) :
    IntSemEquiv.{u, v} φ χ := fun W _ π ↦ (h₁ W π).trans (h₂ W π)

/-- Intuitionistic semantic equivalence is preserved under simultaneous variable substitution. -/
theorem IntSemEquiv.bind {V₁ : Type v} {V₂ : Type w} {φ ψ : PropFormula₁ V₁}
    (h : IntSemEquiv.{u, v} φ ψ) (σ : V₁ → PropFormula₁ V₂) :
    IntSemEquiv.{u, w} (φ.bind σ) (ψ.bind σ) := by
  rw [intSemEquiv_iff_intTruthSet] at h ⊢
  intro W _ π; rw [intTruthSet_bind, intTruthSet_bind]; exact h W (fun p ↦ intTruthSet π (σ p))

/-- Lowering `IntSemEquiv.{u, v}` from an arbitrary universe `u` to `Type 0` via `ULift.{u}`. -/
theorem IntSemEquiv.toType {V : Type v} {φ ψ : PropFormula₁ V}
    (h : IntSemEquiv.{u, v} φ ψ) : IntSemEquiv.{0, v} φ ψ := by
  rw [intSemEquiv_iff_forall_intForces] at h ⊢
  intro W _ π w
  let π' : V → UpperSet (ULift.{u} W) := fun p ↦
    ⟨ULift.down ⁻¹' (π p : Set W), (π p).upper.preimage fun _ _ hle ↦ hle⟩
  have hlift : ∀ (x : ULift.{u} W) (χ : PropFormula₁ V),
      IntForces π' x χ ↔ IntForces π x.down χ := by
    intro x χ
    induction χ generalizing x with
    | var p => rfl
    | neg χ ih =>
      simp only [intForces_neg]
      exact ⟨fun hx u hwu hcu ↦ hx (ULift.up u) hwu ((ih (ULift.up u)).mpr hcu),
        fun hx u hwu hcu ↦ hx u.down hwu ((ih u).mp hcu)⟩
    | and χ₁ χ₂ ih₁ ih₂ => simp only [intForces_and, ih₁, ih₂]
    | or χ₁ χ₂ ih₁ ih₂ => simp only [intForces_or, ih₁, ih₂]
    | imp χ₁ χ₂ ih₁ ih₂ =>
      simp only [intForces_imp]
      exact ⟨fun hx u hwu hcu ↦ (ih₂ (ULift.up u)).mp
          (hx (ULift.up u) hwu ((ih₁ (ULift.up u)).mpr hcu)),
        fun hx u hwu hcu ↦ (ih₂ u).mpr (hx u.down hwu ((ih₁ u).mp hcu))⟩
  have h0 := h (ULift.{u} W) π' (ULift.up w); rwa [hlift, hlift] at h0

end KripkeSemantics

section SyntacticFragments

namespace PropFormula₁

/-- Predicate holding when `φ : PropFormula₁ V` uses no implication connective `→`. -/
def UsesNoImp {V : Type*} : PropFormula₁ V → Prop
  | .var _ => True | .neg φ => φ.UsesNoImp
  | .and φ ψ => φ.UsesNoImp ∧ ψ.UsesNoImp | .or φ ψ => φ.UsesNoImp ∧ ψ.UsesNoImp
  | .imp _ _ => False

/-- Definitional unfolding of `PropFormula₁.UsesNoImp`. -/
lemma usesNoImp_def {V : Type*} (φ : PropFormula₁ V) :
    φ.UsesNoImp = match φ with
      | .var _ => True | .neg ψ => ψ.UsesNoImp
      | .and ψ χ => ψ.UsesNoImp ∧ χ.UsesNoImp | .or ψ χ => ψ.UsesNoImp ∧ χ.UsesNoImp
      | .imp _ _ => False := by cases φ <;> rfl
/-- Atomic variables satisfy `UsesNoImp`. -/
@[simp] lemma usesNoImp_var {V : Type*} (p : V) : (var p).UsesNoImp := trivial
/-- `UsesNoImp` on `.neg φ`. -/
@[simp, grind =] lemma usesNoImp_neg {V : Type*} (φ : PropFormula₁ V) :
    (neg φ).UsesNoImp ↔ φ.UsesNoImp := Iff.rfl
/-- `UsesNoImp` on `.and φ ψ`. -/
@[simp, grind =] lemma usesNoImp_and {V : Type*} (φ ψ : PropFormula₁ V) :
    (and φ ψ).UsesNoImp ↔ φ.UsesNoImp ∧ ψ.UsesNoImp := Iff.rfl
/-- `UsesNoImp` on `.or φ ψ`. -/
@[simp, grind =] lemma usesNoImp_or {V : Type*} (φ ψ : PropFormula₁ V) :
    (or φ ψ).UsesNoImp ↔ φ.UsesNoImp ∧ ψ.UsesNoImp := Iff.rfl
/-- Implications never satisfy `UsesNoImp`. -/
@[simp] lemma usesNoImp_imp {V : Type*} (φ ψ : PropFormula₁ V) : ¬ (imp φ ψ).UsesNoImp := id

/-- Substitution preserves `UsesNoImp` when every substituted formula uses no `→`. -/
theorem UsesNoImp.bind {V W : Type*} {φ : PropFormula₁ V}
    (hφ : φ.UsesNoImp) {σ : V → PropFormula₁ W} (hσ : ∀ x, (σ x).UsesNoImp) :
    (φ.bind σ).UsesNoImp := by
  induction φ with
  | var x => exact hσ x | neg _ ih => exact ih hφ
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | or _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩ | imp _ _ => exact False.elim hφ

/-- Predicate holding when `φ : PropFormula₁ V` uses no negation connective `¬`. -/
def UsesNoNeg {V : Type*} : PropFormula₁ V → Prop
  | .var _ => True | .neg _ => False
  | .and φ ψ => φ.UsesNoNeg ∧ ψ.UsesNoNeg | .or φ ψ => φ.UsesNoNeg ∧ ψ.UsesNoNeg
  | .imp φ ψ => φ.UsesNoNeg ∧ ψ.UsesNoNeg

/-- Definitional unfolding of `PropFormula₁.UsesNoNeg`. -/
lemma usesNoNeg_def {V : Type*} (φ : PropFormula₁ V) :
    φ.UsesNoNeg = match φ with
      | .var _ => True | .neg _ => False
      | .and ψ χ => ψ.UsesNoNeg ∧ χ.UsesNoNeg | .or ψ χ => ψ.UsesNoNeg ∧ χ.UsesNoNeg
      | .imp ψ χ => ψ.UsesNoNeg ∧ χ.UsesNoNeg := by cases φ <;> rfl
/-- Atomic variables satisfy `UsesNoNeg`. -/
@[simp] lemma usesNoNeg_var {V : Type*} (p : V) : (var p).UsesNoNeg := trivial
/-- Negations never satisfy `UsesNoNeg`. -/
@[simp] lemma usesNoNeg_neg {V : Type*} (φ : PropFormula₁ V) : ¬ (neg φ).UsesNoNeg := id
/-- `UsesNoNeg` on `.and φ ψ`. -/
@[simp, grind =] lemma usesNoNeg_and {V : Type*} (φ ψ : PropFormula₁ V) :
    (and φ ψ).UsesNoNeg ↔ φ.UsesNoNeg ∧ ψ.UsesNoNeg := Iff.rfl
/-- `UsesNoNeg` on `.or φ ψ`. -/
@[simp, grind =] lemma usesNoNeg_or {V : Type*} (φ ψ : PropFormula₁ V) :
    (or φ ψ).UsesNoNeg ↔ φ.UsesNoNeg ∧ ψ.UsesNoNeg := Iff.rfl
/-- `UsesNoNeg` on `.imp φ ψ`. -/
@[simp, grind =] lemma usesNoNeg_imp {V : Type*} (φ ψ : PropFormula₁ V) :
    (imp φ ψ).UsesNoNeg ↔ φ.UsesNoNeg ∧ ψ.UsesNoNeg := Iff.rfl

/-- Substitution preserves `UsesNoNeg` when every substituted formula uses no `¬`. -/
theorem UsesNoNeg.bind {V W : Type*} {φ : PropFormula₁ V}
    (hφ : φ.UsesNoNeg) {σ : V → PropFormula₁ W} (hσ : ∀ x, (σ x).UsesNoNeg) :
    (φ.bind σ).UsesNoNeg := by
  induction φ with
  | var x => exact hσ x | neg _ => exact False.elim hφ
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | or _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩ | imp _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩

/-- Predicate holding when `φ : PropFormula₁ V` uses no disjunction connective `∨`. -/
def UsesNoOr {V : Type*} : PropFormula₁ V → Prop
  | .var _ => True | .neg φ => φ.UsesNoOr
  | .and φ ψ => φ.UsesNoOr ∧ ψ.UsesNoOr | .or _ _ => False
  | .imp φ ψ => φ.UsesNoOr ∧ ψ.UsesNoOr

/-- Definitional unfolding of `PropFormula₁.UsesNoOr`. -/
lemma usesNoOr_def {V : Type*} (φ : PropFormula₁ V) :
    φ.UsesNoOr = match φ with
      | .var _ => True | .neg ψ => ψ.UsesNoOr
      | .and ψ χ => ψ.UsesNoOr ∧ χ.UsesNoOr | .or _ _ => False
      | .imp ψ χ => ψ.UsesNoOr ∧ χ.UsesNoOr := by cases φ <;> rfl
/-- Atomic variables satisfy `UsesNoOr`. -/
@[simp] lemma usesNoOr_var {V : Type*} (p : V) : (var p).UsesNoOr := trivial
/-- `UsesNoOr` on `.neg φ`. -/
@[simp, grind =] lemma usesNoOr_neg {V : Type*} (φ : PropFormula₁ V) :
    (neg φ).UsesNoOr ↔ φ.UsesNoOr := Iff.rfl
/-- `UsesNoOr` on `.and φ ψ`. -/
@[simp, grind =] lemma usesNoOr_and {V : Type*} (φ ψ : PropFormula₁ V) :
    (and φ ψ).UsesNoOr ↔ φ.UsesNoOr ∧ ψ.UsesNoOr := Iff.rfl
/-- Disjunctions never satisfy `UsesNoOr`. -/
@[simp] lemma usesNoOr_or {V : Type*} (φ ψ : PropFormula₁ V) : ¬ (or φ ψ).UsesNoOr := id
/-- `UsesNoOr` on `.imp φ ψ`. -/
@[simp, grind =] lemma usesNoOr_imp {V : Type*} (φ ψ : PropFormula₁ V) :
    (imp φ ψ).UsesNoOr ↔ φ.UsesNoOr ∧ ψ.UsesNoOr := Iff.rfl

/-- Substitution preserves `UsesNoOr` when every substituted formula uses no `∨`. -/
theorem UsesNoOr.bind {V W : Type*} {φ : PropFormula₁ V}
    (hφ : φ.UsesNoOr) {σ : V → PropFormula₁ W} (hσ : ∀ x, (σ x).UsesNoOr) :
    (φ.bind σ).UsesNoOr := by
  induction φ with
  | var x => exact hσ x | neg _ ih => exact ih hφ
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | or _ _ => exact False.elim hφ | imp _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩

/-- Predicate holding when `φ : PropFormula₁ V` uses no conjunction connective `∧`. -/
def UsesNoAnd {V : Type*} : PropFormula₁ V → Prop
  | .var _ => True | .neg φ => φ.UsesNoAnd
  | .and _ _ => False | .or φ ψ => φ.UsesNoAnd ∧ ψ.UsesNoAnd
  | .imp φ ψ => φ.UsesNoAnd ∧ ψ.UsesNoAnd

/-- Definitional unfolding of `PropFormula₁.UsesNoAnd`. -/
lemma usesNoAnd_def {V : Type*} (φ : PropFormula₁ V) :
    φ.UsesNoAnd = match φ with
      | .var _ => True | .neg ψ => ψ.UsesNoAnd
      | .and _ _ => False | .or ψ χ => ψ.UsesNoAnd ∧ χ.UsesNoAnd
      | .imp ψ χ => ψ.UsesNoAnd ∧ χ.UsesNoAnd := by cases φ <;> rfl
/-- Atomic variables satisfy `UsesNoAnd`. -/
@[simp] lemma usesNoAnd_var {V : Type*} (p : V) : (var p).UsesNoAnd := trivial
/-- `UsesNoAnd` on `.neg φ`. -/
@[simp, grind =] lemma usesNoAnd_neg {V : Type*} (φ : PropFormula₁ V) :
    (neg φ).UsesNoAnd ↔ φ.UsesNoAnd := Iff.rfl
/-- Conjunctions never satisfy `UsesNoAnd`. -/
@[simp] lemma usesNoAnd_and {V : Type*} (φ ψ : PropFormula₁ V) : ¬ (and φ ψ).UsesNoAnd := id
/-- `UsesNoAnd` on `.or φ ψ`. -/
@[simp, grind =] lemma usesNoAnd_or {V : Type*} (φ ψ : PropFormula₁ V) :
    (or φ ψ).UsesNoAnd ↔ φ.UsesNoAnd ∧ ψ.UsesNoAnd := Iff.rfl
/-- `UsesNoAnd` on `.imp φ ψ`. -/
@[simp, grind =] lemma usesNoAnd_imp {V : Type*} (φ ψ : PropFormula₁ V) :
    (imp φ ψ).UsesNoAnd ↔ φ.UsesNoAnd ∧ ψ.UsesNoAnd := Iff.rfl

/-- Substitution preserves `UsesNoAnd` when every substituted formula uses no `∧`. -/
theorem UsesNoAnd.bind {V W : Type*} {φ : PropFormula₁ V}
    (hφ : φ.UsesNoAnd) {σ : V → PropFormula₁ W} (hσ : ∀ x, (σ x).UsesNoAnd) :
    (φ.bind σ).UsesNoAnd := by
  induction φ with
  | var x => exact hσ x | neg _ ih => exact ih hφ
  | and _ _ => exact False.elim hφ
  | or _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩ | imp _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩

end PropFormula₁

private def twoVarSubst {V : Type*} [DecidableEq V] (p q : V) : V → PropFormula₁ TwoVar :=
  fun x ↦ if x = p then .var .p else if x = q then .var .q else .var .p

end SyntacticFragments

section CountermodelFrames

/-- Five-world intuitionistic Kripke frame `{w, u, v, s, t}` with two incomparable upward
chains `w < u < v` and `w < s < t` above the bottom world `w`. -/
inductive FiveWorld : Type where | w | u | v | s | t deriving DecidableEq, Repr

/-- Default world `FiveWorld.w`. -/
instance : Inhabited FiveWorld := ⟨.w⟩
/-- Finite enumeration of `FiveWorld`. -/
instance : Fintype FiveWorld where
  elems := {.w, .u, .v, .s, .t}
  complete x := by cases x <;> simp
/-- `FiveWorld` has cardinality `5`. -/
theorem fintype_card_fiveWorld : Fintype.card FiveWorld = 5 := rfl

/-- Accessibility partial order on `FiveWorld`: `w ≤ x` for all `x`, `u ≤ u, v`, `v ≤ v`,
`s ≤ s, t`, and `t ≤ t`. -/
def FiveWorld.le : FiveWorld → FiveWorld → Prop
  | .w, _ => True | .u, .u | .u, .v => True | .v, .v => True
  | .s, .s | .s, .t => True | .t, .t => True | _, _ => False

/-- Partial order structure on `FiveWorld`. -/
instance : PartialOrder FiveWorld where
  le := FiveWorld.le
  le_refl x := by cases x <;> trivial
  le_trans x y z hxy hyz := by cases x <;> cases y <;> cases z <;> simp_all [FiveWorld.le]
  le_antisymm x y hxy hyx := by
    cases x <;> cases y <;> first | rfl | exact False.elim hxy | exact False.elim hyx

/-- Decidability of `≤` on `FiveWorld`. -/
instance : DecidableRel ((· ≤ ·) : FiveWorld → FiveWorld → Prop) :=
  fun x y ↦ by cases x <;> cases y <;> first | exact isTrue trivial | exact isFalse id

/-- Three-world tree-fork Kripke frame `{root, left, right}` with `root < left` and
`root < right`. -/
inductive ThreeWorld : Type where | root | left | right deriving DecidableEq, Repr

/-- Default world `ThreeWorld.root`. -/
instance : Inhabited ThreeWorld := ⟨.root⟩
/-- Finite enumeration of `ThreeWorld`. -/
instance : Fintype ThreeWorld where
  elems := {.root, .left, .right}
  complete x := by cases x <;> simp
/-- `ThreeWorld` has cardinality `3`. -/
theorem fintype_card_threeWorld : Fintype.card ThreeWorld = 3 := rfl

/-- Accessibility partial order on `ThreeWorld`: `root ≤ x` for all `x`, `left ≤ left`, and
`right ≤ right`. -/
def ThreeWorld.le : ThreeWorld → ThreeWorld → Prop
  | .root, _ => True | .left, .left => True | .right, .right => True | _, _ => False

/-- Partial order structure on `ThreeWorld`. -/
instance : PartialOrder ThreeWorld where
  le := ThreeWorld.le
  le_refl x := by cases x <;> trivial
  le_trans x y z hxy hyz := by cases x <;> cases y <;> cases z <;> simp_all [ThreeWorld.le]
  le_antisymm x y hxy hyx := by
    cases x <;> cases y <;> first | rfl | exact False.elim hxy | exact False.elim hyx

/-- Decidability of `≤` on `ThreeWorld`. -/
instance : DecidableRel ((· ≤ ·) : ThreeWorld → ThreeWorld → Prop) :=
  fun x y ↦ by cases x <;> cases y <;> first | exact isTrue trivial | exact isFalse id

private instance decMemUpperBot {W : Type*} [LE W] (x : W) :
    Decidable (x ∈ (⊥ : UpperSet W)) := isTrue trivial
private instance decMemUpperTop {W : Type*} [LE W] (x : W) :
    Decidable (x ∈ (⊤ : UpperSet W)) := isFalse id
private instance decMemUpperInf {W : Type*} [LE W] (A B : UpperSet W) (x : W)
    [Decidable (x ∈ A)] [Decidable (x ∈ B)] : Decidable (x ∈ A ⊓ B) :=
  inferInstanceAs (Decidable (x ∈ A ∨ x ∈ B))
private instance decMemUpperSup {W : Type*} [LE W] (A B : UpperSet W) (x : W)
    [Decidable (x ∈ A)] [Decidable (x ∈ B)] : Decidable (x ∈ A ⊔ B) :=
  inferInstanceAs (Decidable (x ∈ A ∧ x ∈ B))
private instance decMemUpperNeg {W : Type*} [PartialOrder W] [Fintype W]
    [DecidableRel ((· ≤ ·) : W → W → Prop)] (A : UpperSet W) (x : W)
    [∀ u : W, Decidable (u ∈ A)] : Decidable (x ∈ upperNeg A) :=
  inferInstanceAs (Decidable (∀ u : W, x ≤ u → u ∉ A))
private instance decMemUpperHimp {W : Type*} [PartialOrder W] [Fintype W]
    [DecidableRel ((· ≤ ·) : W → W → Prop)] (A B : UpperSet W) (x : W)
    [∀ u : W, Decidable (u ∈ A)] [∀ u : W, Decidable (u ∈ B)] :
    Decidable (x ∈ upperHimp A B) :=
  inferInstanceAs (Decidable (∀ u : W, x ≤ u → u ∈ A → u ∈ B))

private def decIntForces {V W : Type*} [PartialOrder W] [Fintype W]
    [DecidableRel ((· ≤ ·) : W → W → Prop)] (π : V → UpperSet W)
    [∀ p w, Decidable (w ∈ π p)] (w : W) : (φ : PropFormula₁ V) → Decidable (IntForces π w φ)
  | .var p => inferInstanceAs (Decidable (w ∈ π p))
  | .neg ψ =>
    @Fintype.decidableForallFintype W _ (fun u ↦
      let _ := decIntForces π u ψ
      inferInstanceAs (Decidable (w ≤ u → ¬ IntForces π u ψ))) _
  | .and ψ χ => @instDecidableAnd _ _ (decIntForces π w ψ) (decIntForces π w χ)
  | .or ψ χ => @instDecidableOr _ _ (decIntForces π w ψ) (decIntForces π w χ)
  | .imp ψ χ =>
    @Fintype.decidableForallFintype W _ (fun u ↦
      let _ := decIntForces π u ψ; let _ := decIntForces π u χ
      inferInstanceAs (Decidable (w ≤ u → IntForces π u ψ → IntForces π u χ))) _

private instance instDecidableIntForces {V W : Type*} [PartialOrder W] [Fintype W]
    [DecidableRel ((· ≤ ·) : W → W → Prop)] (π : V → UpperSet W)
    [∀ p w, Decidable (w ∈ π p)] (w : W) (φ : PropFormula₁ V) :
    Decidable (IntForces π w φ) := decIntForces π w φ

private instance decMemIntTruthSet {V W : Type*} [PartialOrder W] [Fintype W]
    [DecidableRel ((· ≤ ·) : W → W → Prop)] (π : V → UpperSet W)
    [∀ p w, Decidable (w ∈ π p)] (φ : PropFormula₁ V) (w : W) :
    Decidable (w ∈ intTruthSet π φ) := decIntForces π w φ

end CountermodelFrames

section UndefinabilityImp

/-- Persistent valuation on `FiveWorld` for implication undefinability: `π(p) = {v, s, t}` and
`π(q) = {v, t}`. -/
def piOr : TwoVar → UpperSet FiveWorld
  | .p => ⟨{x | x = .v ∨ x = .s ∨ x = .t}, fun _ b hab ha ↦ by
      rcases ha with rfl | rfl | rfl <;> cases b <;> first | exact False.elim hab | simp⟩
  | .q => ⟨{x | x = .v ∨ x = .t}, fun _ b hab ha ↦ by
      rcases ha with rfl | rfl <;> cases b <;> first | exact False.elim hab | simp⟩

/-- Membership characterization for `piOr .p`. -/
@[simp, grind =] lemma mem_piOr_p_iff (x : FiveWorld) :
    x ∈ piOr .p ↔ x = .v ∨ x = .s ∨ x = .t := Iff.rfl
/-- Membership characterization for `piOr .q`. -/
@[simp, grind =] lemma mem_piOr_q_iff (x : FiveWorld) :
    x ∈ piOr .q ↔ x = .v ∨ x = .t := Iff.rfl
/-- Carrier set `(piOr .p : Set FiveWorld) = {.v, .s, .t}`. -/
theorem coe_piOr_p : (piOr .p : Set FiveWorld) = {.v, .s, .t} := by ext x; simp
/-- Carrier set `(piOr .q : Set FiveWorld) = {.v, .t}`. -/
theorem coe_piOr_q : (piOr .q : Set FiveWorld) = {.v, .t} := by ext x; simp

private instance decMemPiOr (v : TwoVar) (x : FiveWorld) : Decidable (x ∈ piOr v) := by
  cases v
  · exact inferInstanceAs (Decidable (x = .v ∨ x = .s ∨ x = .t))
  · exact inferInstanceAs (Decidable (x = .v ∨ x = .t))

/-- Four-element truth-set family `{⟦p⟧, ⟦q⟧, ⟦⊤⟧, ⟦⊥⟧}` on `(FiveWorld, piOr)`. -/
def intFamilyOr : Set (UpperSet FiveWorld) :=
  { intTruthSet piOr (.var .p), intTruthSet piOr (.var .q),
    intTruthSet piOr (topOf .p), intTruthSet piOr (botOf .p) }

/-- Definitional unfolding of `intFamilyOr`. -/
lemma intFamilyOr_def : intFamilyOr = { intTruthSet piOr (.var .p),
    intTruthSet piOr (.var .q), intTruthSet piOr (topOf .p), intTruthSet piOr (botOf .p) } := rfl

/-- Membership characterization for `intFamilyOr`. -/
lemma mem_intFamilyOr_iff {S : UpperSet FiveWorld} :
    S ∈ intFamilyOr ↔
      S = intTruthSet piOr (.var .p) ∨ S = intTruthSet piOr (.var .q) ∨
      S = intTruthSet piOr (topOf .p) ∨ S = intTruthSet piOr (botOf .p) := by
  simp only [intFamilyOr, Set.mem_insert_iff, Set.mem_singleton_iff]

private lemma mem_intFamilyOr_of_forall {U : UpperSet FiveWorld}
    (h : (∀ x, x ∈ U ↔ x ∈ piOr .p) ∨ (∀ x, x ∈ U ↔ x ∈ piOr .q) ∨
         (∀ x, x ∈ U ↔ x ∈ (⊥ : UpperSet FiveWorld)) ∨
         (∀ x, x ∈ U ↔ x ∈ (⊤ : UpperSet FiveWorld))) : U ∈ intFamilyOr := by
  rw [mem_intFamilyOr_iff]; simp only [intTruthSet_var, intTruthSet_topOf, intTruthSet_botOf]
  rcases h with h | h | h | h <;> simp [SetLike.ext h]

/-- Closure of `intFamilyOr` under disjunction `∨`, conjunction `∧`, and negation `¬`. -/
theorem mem_intFamilyOr_or_and_neg {φ ψ : PropFormula₁ TwoVar}
    (hφ : intTruthSet piOr φ ∈ intFamilyOr) (hψ : intTruthSet piOr ψ ∈ intFamilyOr) :
    intTruthSet piOr (.or φ ψ) ∈ intFamilyOr ∧
      intTruthSet piOr (.and φ ψ) ∈ intFamilyOr ∧
      intTruthSet piOr (.neg φ) ∈ intFamilyOr := by
  rw [intTruthSet_or, intTruthSet_and, intTruthSet_neg]; rw [mem_intFamilyOr_iff] at hφ hψ
  simp only [intTruthSet_var, intTruthSet_topOf, intTruthSet_botOf] at hφ hψ
  refine ⟨?_, ?_, ?_⟩
  · rcases hφ with hφ | hφ | hφ | hφ <;> rcases hψ with hψ | hψ | hψ | hψ <;>
      · rw [hφ, hψ]; exact mem_intFamilyOr_of_forall (by decide)
  · rcases hφ with hφ | hφ | hφ | hφ <;> rcases hψ with hψ | hψ | hψ | hψ <;>
      · rw [hφ, hψ]; exact mem_intFamilyOr_of_forall (by decide)
  · rcases hφ with hφ | hφ | hφ | hφ <;> · rw [hφ]; exact mem_intFamilyOr_of_forall (by decide)

/-- Every formula in `PropFormula₁ TwoVar` using no implication `→` has its truth set under
`piOr` in `intFamilyOr`. -/
theorem mem_intFamilyOr_of_usesNoImp {φ : PropFormula₁ TwoVar} (hφ : φ.UsesNoImp) :
    intTruthSet piOr φ ∈ intFamilyOr := by
  induction φ with
  | var x => cases x <;> exact mem_intFamilyOr_of_forall (by decide)
  | neg _ ih => exact (mem_intFamilyOr_or_and_neg (ih hφ) (ih hφ)).2.2
  | and _ _ ih₁ ih₂ => exact (mem_intFamilyOr_or_and_neg (ih₁ hφ.1) (ih₂ hφ.2)).2.1
  | or _ _ ih₁ ih₂ => exact (mem_intFamilyOr_or_and_neg (ih₁ hφ.1) (ih₂ hφ.2)).1
  | imp _ _ => exact False.elim hφ

/-- Under `piOr`, the truth set of `p → q` has carrier `{u, v, t}`. -/
theorem coe_intTruthSet_piOr_imp :
    (intTruthSet piOr (.imp (.var .p) (.var .q)) : Set FiveWorld) = {.u, .v, .t} := by
  ext x; simp only [coe_intTruthSet, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x; decide

/-- Under `piOr`, the truth set `⟦p → q⟧` does not belong to `intFamilyOr`. -/
theorem imp_not_mem_intFamilyOr :
    intTruthSet piOr (.imp (.var .p) (.var .q)) ∉ intFamilyOr := by
  intro h; rw [mem_intFamilyOr_iff] at h
  simp only [intTruthSet_var, intTruthSet_topOf, intTruthSet_botOf] at h
  rcases h with h | h | h | h <;> rw [SetLike.ext_iff] at h
  all_goals first | exact absurd (h .u) (by decide) | exact absurd (h .w) (by decide)

/-- Over `TwoVar`, `p → q` is not intuitionistically semantically equivalent to any formula
using no implication `→`. -/
theorem not_intSemEquiv_imp_of_usesNoImp_twoVar (φ : PropFormula₁ TwoVar) (hφ : φ.UsesNoImp) :
    ¬ IntSemEquiv.{u, 0} φ (.imp (.var .p) (.var .q)) := by
  intro heq; apply imp_not_mem_intFamilyOr
  rw [← intSemEquiv_iff_intTruthSet.mp heq.toType FiveWorld piOr]
  exact mem_intFamilyOr_of_usesNoImp hφ

/-- Over any alphabet `V` with two distinct variables `p ≠ q`, `p → q` is not intuitionistically
semantically equivalent to any formula using no implication `→`. -/
theorem not_intSemEquiv_imp_of_usesNoImp {V : Type v} (p q : V) (hpq : p ≠ q)
    (φ : PropFormula₁ V) (hφ : φ.UsesNoImp) : ¬ IntSemEquiv.{u, v} φ (.imp (.var p) (.var q)) := by
  classical
  intro heq
  have hbind : IntSemEquiv.{u, 0} (φ.bind (twoVarSubst p q)) (.imp (.var .p) (.var .q)) := by
    simpa [twoVarSubst, hpq.symm] using heq.bind (twoVarSubst p q)
  exact not_intSemEquiv_imp_of_usesNoImp_twoVar (φ.bind (twoVarSubst p q))
    (hφ.bind fun x ↦ by dsimp only [twoVarSubst]; split_ifs <;> simp) hbind

end UndefinabilityImp

section UndefinabilityNeg

/-- Persistent valuation on `ThreeWorld` for negation undefinability: `π(()) = {left}`. -/
def piNot : Unit → UpperSet ThreeWorld
  | () => ⟨{x | x = .left}, fun _ b hab ha ↦ by
      rcases ha with rfl; cases b <;> first | exact False.elim hab | rfl⟩

/-- Membership characterization for `piNot ()`. -/
@[simp, grind =] lemma mem_piNot_iff (x : ThreeWorld) : x ∈ piNot () ↔ x = .left := Iff.rfl
/-- Carrier set `(piNot () : Set ThreeWorld) = {.left}`. -/
theorem coe_piNot : (piNot () : Set ThreeWorld) = {.left} := by ext x; simp

private instance decMemPiNot (u : Unit) (x : ThreeWorld) : Decidable (x ∈ piNot u) := by
  cases u; exact inferInstanceAs (Decidable (x = .left))

/-- Two-element truth-set family `{⟦p⟧, ⟦⊤⟧}` on `(ThreeWorld, piNot)`. -/
def intFamilyNot : Set (UpperSet ThreeWorld) :=
  { intTruthSet piNot (.var ()), intTruthSet piNot (topOf ()) }

/-- Definitional unfolding of `intFamilyNot`. -/
lemma intFamilyNot_def :
    intFamilyNot = { intTruthSet piNot (.var ()), intTruthSet piNot (topOf ()) } := rfl

/-- Membership characterization for `intFamilyNot`. -/
lemma mem_intFamilyNot_iff {S : UpperSet ThreeWorld} :
    S ∈ intFamilyNot ↔ S = intTruthSet piNot (.var ()) ∨ S = intTruthSet piNot (topOf ()) := by
  simp only [intFamilyNot, Set.mem_insert_iff, Set.mem_singleton_iff]

private lemma mem_intFamilyNot_of_forall {U : UpperSet ThreeWorld}
    (h : (∀ x, x ∈ U ↔ x ∈ piNot ()) ∨
         (∀ x, x ∈ U ↔ x ∈ (⊥ : UpperSet ThreeWorld))) : U ∈ intFamilyNot := by
  rw [mem_intFamilyNot_iff]; simp only [intTruthSet_var, intTruthSet_topOf]
  rcases h with h | h <;> simp [SetLike.ext h]

/-- Closure of `intFamilyNot` under disjunction `∨`, conjunction `∧`, and implication `→`. -/
theorem mem_intFamilyNot_or_and_imp {φ ψ : PropFormula₁ Unit}
    (hφ : intTruthSet piNot φ ∈ intFamilyNot) (hψ : intTruthSet piNot ψ ∈ intFamilyNot) :
    intTruthSet piNot (.or φ ψ) ∈ intFamilyNot ∧
      intTruthSet piNot (.and φ ψ) ∈ intFamilyNot ∧
      intTruthSet piNot (.imp φ ψ) ∈ intFamilyNot := by
  rw [intTruthSet_or, intTruthSet_and, intTruthSet_imp]
  rw [mem_intFamilyNot_iff] at hφ hψ; simp only [intTruthSet_var, intTruthSet_topOf] at hφ hψ
  refine ⟨?_, ?_, ?_⟩
  · rcases hφ with hφ | hφ <;> rcases hψ with hψ | hψ <;>
      · rw [hφ, hψ]; exact mem_intFamilyNot_of_forall (by decide)
  · rcases hφ with hφ | hφ <;> rcases hψ with hψ | hψ <;>
      · rw [hφ, hψ]; exact mem_intFamilyNot_of_forall (by decide)
  · rcases hφ with hφ | hφ <;> rcases hψ with hψ | hψ <;>
      · rw [hφ, hψ]; exact mem_intFamilyNot_of_forall (by decide)

/-- Every formula in `PropFormula₁ Unit` using no negation `¬` has its truth set under `piNot`
in `intFamilyNot`. -/
theorem mem_intFamilyNot_of_usesNoNeg {φ : PropFormula₁ Unit} (hφ : φ.UsesNoNeg) :
    intTruthSet piNot φ ∈ intFamilyNot := by
  induction φ with
  | var x => cases x; exact mem_intFamilyNot_of_forall (by decide)
  | neg _ => exact False.elim hφ
  | and _ _ ih₁ ih₂ => exact (mem_intFamilyNot_or_and_imp (ih₁ hφ.1) (ih₂ hφ.2)).2.1
  | or _ _ ih₁ ih₂ => exact (mem_intFamilyNot_or_and_imp (ih₁ hφ.1) (ih₂ hφ.2)).1
  | imp _ _ ih₁ ih₂ => exact (mem_intFamilyNot_or_and_imp (ih₁ hφ.1) (ih₂ hφ.2)).2.2

/-- Under `piNot`, the truth set of `¬ p` has carrier `{right}`. -/
theorem coe_intTruthSet_piNot_neg :
    (intTruthSet piNot (.neg (.var ())) : Set ThreeWorld) = {.right} := by
  ext x; simp only [coe_intTruthSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]; revert x; decide

/-- Under `piNot`, the truth set `⟦¬ p⟧` does not belong to `intFamilyNot`. -/
theorem neg_not_mem_intFamilyNot :
    intTruthSet piNot (.neg (.var ())) ∉ intFamilyNot := by
  intro h; rw [mem_intFamilyNot_iff] at h
  simp only [intTruthSet_var, intTruthSet_topOf] at h
  rcases h with h | h <;> rw [SetLike.ext_iff] at h
  all_goals first | exact absurd (h .right) (by decide) | exact absurd (h .left) (by decide)

/-- Over `Unit`, `¬ p` is not intuitionistically semantically equivalent to any formula using no
negation `¬`. -/
theorem not_intSemEquiv_neg_of_usesNoNeg_unit (φ : PropFormula₁ Unit) (hφ : φ.UsesNoNeg) :
    ¬ IntSemEquiv.{u, 0} φ (.neg (.var ())) := by
  intro heq; apply neg_not_mem_intFamilyNot
  rw [← intSemEquiv_iff_intTruthSet.mp heq.toType ThreeWorld piNot]
  exact mem_intFamilyNot_of_usesNoNeg hφ

/-- Over any alphabet `V` and variable `p : V`, `¬ p` is not intuitionistically semantically
equivalent to any formula using no negation `¬`. -/
theorem not_intSemEquiv_neg_of_usesNoNeg {V : Type v} (p : V)
    (φ : PropFormula₁ V) (hφ : φ.UsesNoNeg) : ¬ IntSemEquiv.{u, v} φ (.neg (.var p)) := by
  intro heq
  let σ : V → PropFormula₁ Unit := fun _ ↦ .var ()
  have hbind : IntSemEquiv.{u, 0} (φ.bind σ) (.neg (.var ())) := by simpa [σ] using heq.bind σ
  exact not_intSemEquiv_neg_of_usesNoNeg_unit (φ.bind σ)
    (hφ.bind fun _ ↦ PropFormula₁.usesNoNeg_var ()) hbind

end UndefinabilityNeg

section UndefinabilityOr

/-- Persistent valuation on `ThreeWorld` for disjunction undefinability: `π(p) = {left}` and
`π(q) = {right}`. -/
def piImp : TwoVar → UpperSet ThreeWorld
  | .p => ⟨{x | x = .left}, fun _ b hab ha ↦ by
      rcases ha with rfl; cases b <;> first | exact False.elim hab | rfl⟩
  | .q => ⟨{x | x = .right}, fun _ b hab ha ↦ by
      rcases ha with rfl; cases b <;> first | exact False.elim hab | rfl⟩

/-- Membership characterization for `piImp .p`. -/
@[simp, grind =] lemma mem_piImp_p_iff (x : ThreeWorld) : x ∈ piImp .p ↔ x = .left := Iff.rfl
/-- Membership characterization for `piImp .q`. -/
@[simp, grind =] lemma mem_piImp_q_iff (x : ThreeWorld) : x ∈ piImp .q ↔ x = .right := Iff.rfl
/-- Carrier set `(piImp .p : Set ThreeWorld) = {.left}`. -/
theorem coe_piImp_p : (piImp .p : Set ThreeWorld) = {.left} := by ext x; simp
/-- Carrier set `(piImp .q : Set ThreeWorld) = {.right}`. -/
theorem coe_piImp_q : (piImp .q : Set ThreeWorld) = {.right} := by ext x; simp

private instance decMemPiImp (v : TwoVar) (x : ThreeWorld) : Decidable (x ∈ piImp v) := by
  cases v
  · exact inferInstanceAs (Decidable (x = .left))
  · exact inferInstanceAs (Decidable (x = .right))

/-- Four-element truth-set family `{⟦p⟧, ⟦q⟧, ⟦⊤⟧, ⟦⊥⟧}` on `(ThreeWorld, piImp)`. -/
def intFamilyImp : Set (UpperSet ThreeWorld) :=
  { intTruthSet piImp (.var .p), intTruthSet piImp (.var .q),
    intTruthSet piImp (topOf .p), intTruthSet piImp (botOf .p) }

/-- Definitional unfolding of `intFamilyImp`. -/
lemma intFamilyImp_def : intFamilyImp = { intTruthSet piImp (.var .p),
    intTruthSet piImp (.var .q), intTruthSet piImp (topOf .p), intTruthSet piImp (botOf .p) } := rfl

/-- Membership characterization for `intFamilyImp`. -/
lemma mem_intFamilyImp_iff {S : UpperSet ThreeWorld} :
    S ∈ intFamilyImp ↔
      S = intTruthSet piImp (.var .p) ∨ S = intTruthSet piImp (.var .q) ∨
      S = intTruthSet piImp (topOf .p) ∨ S = intTruthSet piImp (botOf .p) := by
  simp only [intFamilyImp, Set.mem_insert_iff, Set.mem_singleton_iff]

private lemma mem_intFamilyImp_of_forall {U : UpperSet ThreeWorld}
    (h : (∀ x, x ∈ U ↔ x ∈ piImp .p) ∨ (∀ x, x ∈ U ↔ x ∈ piImp .q) ∨
         (∀ x, x ∈ U ↔ x ∈ (⊥ : UpperSet ThreeWorld)) ∨
         (∀ x, x ∈ U ↔ x ∈ (⊤ : UpperSet ThreeWorld))) : U ∈ intFamilyImp := by
  rw [mem_intFamilyImp_iff]; simp only [intTruthSet_var, intTruthSet_topOf, intTruthSet_botOf]
  rcases h with h | h | h | h <;> simp [SetLike.ext h]

/-- Closure of `intFamilyImp` under negation `¬`, conjunction `∧`, and implication `→`. -/
theorem mem_intFamilyImp_neg_and_imp {φ ψ : PropFormula₁ TwoVar}
    (hφ : intTruthSet piImp φ ∈ intFamilyImp) (hψ : intTruthSet piImp ψ ∈ intFamilyImp) :
    intTruthSet piImp (.neg φ) ∈ intFamilyImp ∧
      intTruthSet piImp (.and φ ψ) ∈ intFamilyImp ∧
      intTruthSet piImp (.imp φ ψ) ∈ intFamilyImp := by
  rw [intTruthSet_neg, intTruthSet_and, intTruthSet_imp]; rw [mem_intFamilyImp_iff] at hφ hψ
  simp only [intTruthSet_var, intTruthSet_topOf, intTruthSet_botOf] at hφ hψ
  refine ⟨?_, ?_, ?_⟩
  · rcases hφ with hφ | hφ | hφ | hφ <;> · rw [hφ]; exact mem_intFamilyImp_of_forall (by decide)
  · rcases hφ with hφ | hφ | hφ | hφ <;> rcases hψ with hψ | hψ | hψ | hψ <;>
      · rw [hφ, hψ]; exact mem_intFamilyImp_of_forall (by decide)
  · rcases hφ with hφ | hφ | hφ | hφ <;> rcases hψ with hψ | hψ | hψ | hψ <;>
      · rw [hφ, hψ]; exact mem_intFamilyImp_of_forall (by decide)

/-- Every formula in `PropFormula₁ TwoVar` using no disjunction `∨` has its truth set under
`piImp` in `intFamilyImp`. -/
theorem mem_intFamilyImp_of_usesNoOr {φ : PropFormula₁ TwoVar} (hφ : φ.UsesNoOr) :
    intTruthSet piImp φ ∈ intFamilyImp := by
  induction φ with
  | var x => cases x <;> exact mem_intFamilyImp_of_forall (by decide)
  | neg _ ih => exact (mem_intFamilyImp_neg_and_imp (ih hφ) (ih hφ)).1
  | and _ _ ih₁ ih₂ => exact (mem_intFamilyImp_neg_and_imp (ih₁ hφ.1) (ih₂ hφ.2)).2.1
  | or _ _ => exact False.elim hφ
  | imp _ _ ih₁ ih₂ => exact (mem_intFamilyImp_neg_and_imp (ih₁ hφ.1) (ih₂ hφ.2)).2.2

/-- Under `piImp`, the truth set of `p ∨ q` has carrier `{left, right}`. -/
theorem coe_intTruthSet_piImp_or :
    (intTruthSet piImp (.or (.var .p) (.var .q)) : Set ThreeWorld) = {.left, .right} := by
  ext x; simp only [coe_intTruthSet, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x; decide

/-- Under `piImp`, the truth set `⟦p ∨ q⟧` does not belong to `intFamilyImp`. -/
theorem or_not_mem_intFamilyImp :
    intTruthSet piImp (.or (.var .p) (.var .q)) ∉ intFamilyImp := by
  intro h; rw [mem_intFamilyImp_iff] at h
  simp only [intTruthSet_var, intTruthSet_topOf, intTruthSet_botOf] at h
  rcases h with h | h | h | h <;> rw [SetLike.ext_iff] at h
  all_goals first
    | exact absurd (h .right) (by decide)
    | exact absurd (h .left) (by decide)
    | exact absurd (h .root) (by decide)

/-- Over `TwoVar`, `p ∨ q` is not intuitionistically semantically equivalent to any formula using
no disjunction `∨`. -/
theorem not_intSemEquiv_or_of_usesNoOr_twoVar (φ : PropFormula₁ TwoVar) (hφ : φ.UsesNoOr) :
    ¬ IntSemEquiv.{u, 0} φ (.or (.var .p) (.var .q)) := by
  intro heq; apply or_not_mem_intFamilyImp
  rw [← intSemEquiv_iff_intTruthSet.mp heq.toType ThreeWorld piImp]
  exact mem_intFamilyImp_of_usesNoOr hφ

/-- Over any alphabet `V` with two distinct variables `p ≠ q`, `p ∨ q` is not intuitionistically
semantically equivalent to any formula using no disjunction `∨`. -/
theorem not_intSemEquiv_or_of_usesNoOr {V : Type v} (p q : V) (hpq : p ≠ q)
    (φ : PropFormula₁ V) (hφ : φ.UsesNoOr) : ¬ IntSemEquiv.{u, v} φ (.or (.var p) (.var q)) := by
  classical
  intro heq
  have hbind : IntSemEquiv.{u, 0} (φ.bind (twoVarSubst p q)) (.or (.var .p) (.var .q)) := by
    simpa [twoVarSubst, hpq.symm] using heq.bind (twoVarSubst p q)
  exact not_intSemEquiv_or_of_usesNoOr_twoVar (φ.bind (twoVarSubst p q))
    (hφ.bind fun x ↦ by dsimp only [twoVarSubst]; split_ifs <;> simp) hbind

end UndefinabilityOr

section UndefinabilityAnd

/-- Persistent valuation on `FiveWorld` for conjunction undefinability: `π(p) = {v, s, t}` and
`π(q) = {u, v, t}`. -/
def piImpTwo : TwoVar → UpperSet FiveWorld
  | .p => ⟨{x | x = .v ∨ x = .s ∨ x = .t}, fun _ b hab ha ↦ by
      rcases ha with rfl | rfl | rfl <;> cases b <;> first | exact False.elim hab | simp⟩
  | .q => ⟨{x | x = .u ∨ x = .v ∨ x = .t}, fun _ b hab ha ↦ by
      rcases ha with rfl | rfl | rfl <;> cases b <;> first | exact False.elim hab | simp⟩

/-- Membership characterization for `piImpTwo .p`. -/
@[simp, grind =] lemma mem_piImpTwo_p_iff (x : FiveWorld) :
    x ∈ piImpTwo .p ↔ x = .v ∨ x = .s ∨ x = .t := Iff.rfl
/-- Membership characterization for `piImpTwo .q`. -/
@[simp, grind =] lemma mem_piImpTwo_q_iff (x : FiveWorld) :
    x ∈ piImpTwo .q ↔ x = .u ∨ x = .v ∨ x = .t := Iff.rfl
/-- Carrier set `(piImpTwo .p : Set FiveWorld) = {.v, .s, .t}`. -/
theorem coe_piImpTwo_p : (piImpTwo .p : Set FiveWorld) = {.v, .s, .t} := by ext x; simp
/-- Carrier set `(piImpTwo .q : Set FiveWorld) = {.u, .v, .t}`. -/
theorem coe_piImpTwo_q : (piImpTwo .q : Set FiveWorld) = {.u, .v, .t} := by ext x; simp

private instance decMemPiImpTwo (v : TwoVar) (x : FiveWorld) : Decidable (x ∈ piImpTwo v) := by
  cases v
  · exact inferInstanceAs (Decidable (x = .v ∨ x = .s ∨ x = .t))
  · exact inferInstanceAs (Decidable (x = .u ∨ x = .v ∨ x = .t))

/-- Five-element truth-set family `{⟦p⟧, ⟦q⟧, ⟦p ∨ q⟧, ⟦⊤⟧, ⟦⊥⟧}` on `(FiveWorld, piImpTwo)`. -/
def intFamilyImpTwo : Set (UpperSet FiveWorld) :=
  { intTruthSet piImpTwo (.var .p), intTruthSet piImpTwo (.var .q),
    intTruthSet piImpTwo (.or (.var .p) (.var .q)),
    intTruthSet piImpTwo (topOf .p), intTruthSet piImpTwo (botOf .p) }

/-- Definitional unfolding of `intFamilyImpTwo`. -/
lemma intFamilyImpTwo_def : intFamilyImpTwo = { intTruthSet piImpTwo (.var .p),
    intTruthSet piImpTwo (.var .q), intTruthSet piImpTwo (.or (.var .p) (.var .q)),
    intTruthSet piImpTwo (topOf .p), intTruthSet piImpTwo (botOf .p) } := rfl

/-- Membership characterization for `intFamilyImpTwo`. -/
lemma mem_intFamilyImpTwo_iff {S : UpperSet FiveWorld} :
    S ∈ intFamilyImpTwo ↔
      S = intTruthSet piImpTwo (.var .p) ∨ S = intTruthSet piImpTwo (.var .q) ∨
      S = intTruthSet piImpTwo (.or (.var .p) (.var .q)) ∨
      S = intTruthSet piImpTwo (topOf .p) ∨ S = intTruthSet piImpTwo (botOf .p) := by
  simp only [intFamilyImpTwo, Set.mem_insert_iff, Set.mem_singleton_iff]

private lemma mem_intFamilyImpTwo_of_forall {U : UpperSet FiveWorld}
    (h : (∀ x, x ∈ U ↔ x ∈ piImpTwo .p) ∨ (∀ x, x ∈ U ↔ x ∈ piImpTwo .q) ∨
         (∀ x, x ∈ U ↔ x ∈ piImpTwo .p ⊓ piImpTwo .q) ∨
         (∀ x, x ∈ U ↔ x ∈ (⊥ : UpperSet FiveWorld)) ∨
         (∀ x, x ∈ U ↔ x ∈ (⊤ : UpperSet FiveWorld))) : U ∈ intFamilyImpTwo := by
  rw [mem_intFamilyImpTwo_iff]
  simp only [intTruthSet_var, intTruthSet_or, intTruthSet_topOf, intTruthSet_botOf]
  rcases h with h | h | h | h | h <;> simp [SetLike.ext h]

/-- Closure of `intFamilyImpTwo` under negation `¬`, disjunction `∨`, and implication `→`. -/
theorem mem_intFamilyImpTwo_neg_or_imp {φ ψ : PropFormula₁ TwoVar}
    (hφ : intTruthSet piImpTwo φ ∈ intFamilyImpTwo)
    (hψ : intTruthSet piImpTwo ψ ∈ intFamilyImpTwo) :
    intTruthSet piImpTwo (.neg φ) ∈ intFamilyImpTwo ∧
      intTruthSet piImpTwo (.or φ ψ) ∈ intFamilyImpTwo ∧
      intTruthSet piImpTwo (.imp φ ψ) ∈ intFamilyImpTwo := by
  rw [intTruthSet_neg, intTruthSet_or, intTruthSet_imp]; rw [mem_intFamilyImpTwo_iff] at hφ hψ
  simp only [intTruthSet_var, intTruthSet_or, intTruthSet_topOf, intTruthSet_botOf] at hφ hψ
  refine ⟨?_, ?_, ?_⟩
  · rcases hφ with hφ | hφ | hφ | hφ | hφ <;>
      · rw [hφ]; exact mem_intFamilyImpTwo_of_forall (by decide)
  · rcases hφ with hφ | hφ | hφ | hφ | hφ <;> rcases hψ with hψ | hψ | hψ | hψ | hψ <;>
      · rw [hφ, hψ]; exact mem_intFamilyImpTwo_of_forall (by decide)
  · rcases hφ with hφ | hφ | hφ | hφ | hφ <;> rcases hψ with hψ | hψ | hψ | hψ | hψ <;>
      · rw [hφ, hψ]; exact mem_intFamilyImpTwo_of_forall (by decide)

/-- Every formula in `PropFormula₁ TwoVar` using no conjunction `∧` has its truth set under
`piImpTwo` in `intFamilyImpTwo`. -/
theorem mem_intFamilyImpTwo_of_usesNoAnd {φ : PropFormula₁ TwoVar} (hφ : φ.UsesNoAnd) :
    intTruthSet piImpTwo φ ∈ intFamilyImpTwo := by
  induction φ with
  | var x => cases x <;> exact mem_intFamilyImpTwo_of_forall (by decide)
  | neg _ ih => exact (mem_intFamilyImpTwo_neg_or_imp (ih hφ) (ih hφ)).1
  | and _ _ => exact False.elim hφ
  | or _ _ ih₁ ih₂ => exact (mem_intFamilyImpTwo_neg_or_imp (ih₁ hφ.1) (ih₂ hφ.2)).2.1
  | imp _ _ ih₁ ih₂ => exact (mem_intFamilyImpTwo_neg_or_imp (ih₁ hφ.1) (ih₂ hφ.2)).2.2

/-- Under `piImpTwo`, the truth set of `p ∧ q` has carrier `{v, t}`. -/
theorem coe_intTruthSet_piImpTwo_and :
    (intTruthSet piImpTwo (.and (.var .p) (.var .q)) : Set FiveWorld) = {.v, .t} := by
  ext x; simp only [coe_intTruthSet, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x; decide

/-- Under `piImpTwo`, the truth set `⟦p ∧ q⟧` does not belong to `intFamilyImpTwo`. -/
theorem and_not_mem_intFamilyImpTwo :
    intTruthSet piImpTwo (.and (.var .p) (.var .q)) ∉ intFamilyImpTwo := by
  intro h; rw [mem_intFamilyImpTwo_iff] at h
  simp only [intTruthSet_var, intTruthSet_or, intTruthSet_topOf, intTruthSet_botOf] at h
  rcases h with h | h | h | h | h <;> rw [SetLike.ext_iff] at h
  all_goals first
    | exact absurd (h .s) (by decide)
    | exact absurd (h .u) (by decide)
    | exact absurd (h .v) (by decide)

/-- Over `TwoVar`, `p ∧ q` is not intuitionistically semantically equivalent to any formula using
no conjunction `∧`. -/
theorem not_intSemEquiv_and_of_usesNoAnd_twoVar (φ : PropFormula₁ TwoVar) (hφ : φ.UsesNoAnd) :
    ¬ IntSemEquiv.{u, 0} φ (.and (.var .p) (.var .q)) := by
  intro heq; apply and_not_mem_intFamilyImpTwo
  rw [← intSemEquiv_iff_intTruthSet.mp heq.toType FiveWorld piImpTwo]
  exact mem_intFamilyImpTwo_of_usesNoAnd hφ

/-- Over any alphabet `V` with two distinct variables `p ≠ q`, `p ∧ q` is not intuitionistically
semantically equivalent to any formula using no conjunction `∧`. -/
theorem not_intSemEquiv_and_of_usesNoAnd {V : Type v} (p q : V) (hpq : p ≠ q)
    (φ : PropFormula₁ V) (hφ : φ.UsesNoAnd) : ¬ IntSemEquiv.{u, v} φ (.and (.var p) (.var q)) := by
  classical
  intro heq
  have hbind : IntSemEquiv.{u, 0} (φ.bind (twoVarSubst p q)) (.and (.var .p) (.var .q)) := by
    simpa [twoVarSubst, hpq.symm] using heq.bind (twoVarSubst p q)
  exact not_intSemEquiv_and_of_usesNoAnd_twoVar (φ.bind (twoVarSubst p q))
    (hφ.bind fun x ↦ by dsimp only [twoVarSubst]; split_ifs <;> simp) hbind

end UndefinabilityAnd

end Papers.arxiv_2208_04422
