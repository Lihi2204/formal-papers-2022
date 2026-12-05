module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiguang Zhao,
   "Correspondence and Canonicity Theory of Quasi-Inequalities and \Pi_2-Statements
   in Modal Subordination Algebras", arXiv:2206.05509 (v1),
   https://arxiv.org/abs/2206.05509. Original paper copyright (c) 2022 Zhiguang Zhao,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Logic.Modal.StandardTranslation
public import Mathlib.Topology.Sets.Closeds

/-!
# Syntax, Semantics, Polarity, and Standard Translation for Modal Subordination Algebras

This module formalizes the syntactic, semantic, polarity, and first-order correspondence
foundations for modal subordination algebras and their dual spaces with two binary relations:
- Base modal subordination formulas (`ModalSubord.SubordFormula`) and the expanded hybrid modal
  language (`ModalSubord.HybridFormula`) with nominals and backward/forward modalities for both $R'$
  and $R$, syntactic predicates (`IsPure`, `HasNoNominals`, `HasNoBlack`, `HasNoDotted`), variable
  sets (`propVars`, `nomVars`), uniform substitution (`subst`), finite connectives (`disjList`,
  `conjList`), inequalities (`ModalSubord.Inequality`), meta-conjunctions
  (`ModalSubord.MetaConjIneq`), and quasi-inequalities (`ModalSubord.QuasiInequality`).
- Signed polarity (`ModalSubord.Polarity`), signed occurrence (`OccursWithPolarity`), and
  single-variable monotonicity/antitonicity predicates (`IsPositiveIn`, `IsNegativeIn`).
- Kripke/Stone-space semantics over $R, R' : \mathrm{SetRel}\,X\,X$ under arbitrary valuations
  (`ArbitraryValuation`), clopen valuations (`AdmissibleValuation`), and nominal valuations
  (`NominalValuation`), including truth sets (`truthSet`), substitution semantics
  (`truthSet_subst`), coincidence, polarity monotonicity (`truthSet_mono_of_isPositiveIn`,
  `truthSet_anti_of_isNegativeIn`), global truth, admissible validity, and arbitrary validity.
- The birelational first-order correspondence language (`ModalSubord.birelLanguage`,
  `ModalSubord.birelFrameLanguage`), structure correspondence (`ModalSubord.toBirelStructure`), the
  standard translation (`standardTranslationFormula`, `standardTranslationIneq`,
  `standardTranslationMetaConj`, `standardTranslationQuasi`), adequacy theorems, and
  valuation-independence of pure quasi-inequalities.

## Main declarations

- `ModalSubord.SubordFormula`, `ModalSubord.HybridFormula`, `ModalSubord.SubordFormula.toHybrid`.
- `ModalSubord.HybridFormula.IsPure`, `ModalSubord.HybridFormula.HasNoNominals`,
  `ModalSubord.HybridFormula.HasNoBlack`, `ModalSubord.HybridFormula.HasNoDotted`,
  `ModalSubord.HybridFormula.propVars`, `ModalSubord.HybridFormula.nomVars`,
  `ModalSubord.HybridFormula.subst`, `ModalSubord.HybridFormula.disjList`,
  `ModalSubord.HybridFormula.conjList`.
- `ModalSubord.IneqRel`, `ModalSubord.Inequality`, `ModalSubord.MetaConjIneq`,
  `ModalSubord.QuasiInequality`, `ModalSubord.Polarity`,
  `ModalSubord.HybridFormula.OccursWithPolarity`, `ModalSubord.HybridFormula.IsPositiveIn`,
  `ModalSubord.HybridFormula.IsNegativeIn`.
- `ModalSubord.PointedSpace`, `ModalSubord.ArbitraryValuation`, `ModalSubord.AdmissibleValuation`,
  `ModalSubord.NominalValuation`, `ModalSubord.HybridFormula.Satisfies`,
  `ModalSubord.HybridFormula.truthSet`, `ModalSubord.SatisfiesIneq`,
  `ModalSubord.SatisfiesMetaConj`, `ModalSubord.SatisfiesQuasi`,
  `ModalSubord.AdmissiblyValidQuasi`, `ModalSubord.ArbitrarilyValidQuasi`.
- `ModalSubord.birelLanguage`, `ModalSubord.birelFrameLanguage`, `ModalSubord.toBirelStructure`,
  `ModalSubord.standardTranslationFormula`, `ModalSubord.standardTranslationIneq`,
  `ModalSubord.standardTranslationMetaConj`, `ModalSubord.standardTranslationQuasi`,
  `ModalSubord.satisfies_iff_realize_standardTranslationFormula`,
  `ModalSubord.satisfiesIneq_iff_realize_standardTranslationIneq`,
  `ModalSubord.satisfiesMetaConj_iff_realize_standardTranslationMetaConj`,
  `ModalSubord.satisfiesQuasi_iff_realize_standardTranslationQuasi`.

## Source correspondence

- `Modal_Subord_Algebra.tex` (Section 3.1, Definition 18 &
  Definition 19; Section 4.1): `ModalSubord.SubordFormula`, `ModalSubord.HybridFormula`,
  `ModalSubord.SubordFormula.toHybrid`, `ModalSubord.IneqRel`, `ModalSubord.Inequality`,
  `ModalSubord.MetaConjIneq`, `ModalSubord.QuasiInequality`.
- `Modal_Subord_Algebra.tex` (Section 3.2, Definition 20 &
  Definition 21; Section 4.1): `ModalSubord.PointedSpace`, `ModalSubord.ArbitraryValuation`,
  `ModalSubord.AdmissibleValuation`, `ModalSubord.NominalValuation`,
  `ModalSubord.HybridFormula.Satisfies`, `ModalSubord.HybridFormula.truthSet`,
  `ModalSubord.SatisfiesIneq`, `ModalSubord.SatisfiesMetaConj`, `ModalSubord.SatisfiesQuasi`,
  `ModalSubord.AdmissiblyValidQuasi`, `ModalSubord.ArbitrarilyValidQuasi`.
- `Modal_Subord_Algebra.tex` (Section 4.2, Definition 22,
  Proposition 23, Proposition 24 ): `ModalSubord.birelLanguage`,
  `ModalSubord.toBirelStructure`, `ModalSubord.standardTranslationFormula`,
  `ModalSubord.standardTranslationIneq`, `ModalSubord.standardTranslationMetaConj`,
  `ModalSubord.standardTranslationQuasi`,
  `ModalSubord.satisfies_iff_realize_standardTranslationFormula`,
  `ModalSubord.satisfiesIneq_iff_realize_standardTranslationIneq`,
  `ModalSubord.satisfiesMetaConj_iff_realize_standardTranslationMetaConj`,
  `ModalSubord.satisfiesQuasi_iff_realize_standardTranslationQuasi`.
- `Modal_Subord_Algebra.tex` (Section 5, Definition 26
  ): `ModalSubord.Polarity`,
  `ModalSubord.HybridFormula.OccursWithPolarity`, `ModalSubord.HybridFormula.IsPositiveIn`,
  `ModalSubord.HybridFormula.IsNegativeIn`,
  `ModalSubord.HybridFormula.truthSet_mono_of_isPositiveIn`,
  `ModalSubord.HybridFormula.truthSet_anti_of_isNegativeIn`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_05509.ModalSubord

open FirstOrder FirstOrder.Language PaperLib.FirstOrder.Language

universe u v w

/-! ## Section 1: Syntax of Modal Subordination and Expanded Hybrid Languages -/

section Syntax

/-- Formulas of the modal subordination language $\mathcal{L}$ over propositional variable type
$P$, with Boolean connectives, $\Box, \Diamond$, and dotted subordination modalities
$\diamdot, \boxdot$. -/
inductive SubordFormula (P : Type u) : Type u
  /-- Propositional variable $p \in P$. -/
  | var (p : P) : SubordFormula P
  /-- Falsum $\bot$. -/
  | bot : SubordFormula P
  /-- Verum $\top$. -/
  | top : SubordFormula P
  /-- Classical negation $\neg \varphi$. -/
  | neg (φ : SubordFormula P) : SubordFormula P
  /-- Conjunction $\varphi \land \psi$. -/
  | and (φ ψ : SubordFormula P) : SubordFormula P
  /-- Disjunction $\varphi \lor \psi$. -/
  | or (φ ψ : SubordFormula P) : SubordFormula P
  /-- Material implication $\varphi \to \psi$. -/
  | imp (φ ψ : SubordFormula P) : SubordFormula P
  /-- Necessity $\Box \varphi$ for $R'$. -/
  | box (φ : SubordFormula P) : SubordFormula P
  /-- Possibility $\Diamond \varphi$ for $R'$. -/
  | dia (φ : SubordFormula P) : SubordFormula P
  /-- Reverse subordination diamond $\diamdot \varphi$ (image $R[\cdot]$). -/
  | dotDia (φ : SubordFormula P) : SubordFormula P
  /-- Reverse subordination box $\boxdot \varphi$ (core along $R^{-1}$). -/
  | dotBox (φ : SubordFormula P) : SubordFormula P

/-- Default formula $\top$ in `SubordFormula P`. -/
instance SubordFormula.instInhabited (P : Type u) : Inhabited (SubordFormula P) := ⟨.top⟩

/-- `SubordFormula P` is nontrivial ($\top \ne \bot$). -/
instance SubordFormula.instNontrivial (P : Type u) : Nontrivial (SubordFormula P) :=
  ⟨⟨.top, .bot, by rintro ⟨⟩⟩⟩

/-- Formulas of the expanded hybrid modal subordination language over propositional variable type
$P$ and nominal type $N$, adding nominals $\nomi$ and black modalities
$\blacksquare, \Diamondblack, \boxdotb, \diamdotb$. -/
inductive HybridFormula (P : Type u) (N : Type v) : Type (max u v)
  /-- Propositional variable $p \in P$. -/
  | var (p : P) : HybridFormula P N
  /-- Nominal $\nomi \in N$. -/
  | nom (i : N) : HybridFormula P N
  /-- Falsum $\bot$. -/
  | bot : HybridFormula P N
  /-- Verum $\top$. -/
  | top : HybridFormula P N
  /-- Classical negation $\neg \varphi$. -/
  | neg (φ : HybridFormula P N) : HybridFormula P N
  /-- Conjunction $\varphi \land \psi$. -/
  | and (φ ψ : HybridFormula P N) : HybridFormula P N
  /-- Disjunction $\varphi \lor \psi$. -/
  | or (φ ψ : HybridFormula P N) : HybridFormula P N
  /-- Material implication $\varphi \to \psi$. -/
  | imp (φ ψ : HybridFormula P N) : HybridFormula P N
  /-- Necessity $\Box \varphi$ for $R'$. -/
  | box (φ : HybridFormula P N) : HybridFormula P N
  /-- Possibility $\Diamond \varphi$ for $R'$. -/
  | dia (φ : HybridFormula P N) : HybridFormula P N
  /-- Reverse subordination diamond $\diamdot \varphi$ (image $R[\cdot]$). -/
  | dotDia (φ : HybridFormula P N) : HybridFormula P N
  /-- Reverse subordination box $\boxdot \varphi$ (core along $R^{-1}$). -/
  | dotBox (φ : HybridFormula P N) : HybridFormula P N
  /-- Inverse necessity $\blacksquare \varphi$ for $R'^{-1}$. -/
  | blackBox (φ : HybridFormula P N) : HybridFormula P N
  /-- Inverse possibility $\Diamondblack \varphi$ for $R'^{-1}$. -/
  | blackDia (φ : HybridFormula P N) : HybridFormula P N
  /-- Forward subordination box $\boxdotb \varphi$ (core along $R$). -/
  | blackDotBox (φ : HybridFormula P N) : HybridFormula P N
  /-- Forward subordination diamond $\diamdotb \varphi$ (preimage along $R$). -/
  | blackDotDia (φ : HybridFormula P N) : HybridFormula P N

/-- Default formula $\top$ in `HybridFormula P N`. -/
instance HybridFormula.instInhabited (P : Type u) (N : Type v) : Inhabited (HybridFormula P N) :=
  ⟨.top⟩

/-- `HybridFormula P N` is nontrivial ($\top \ne \bot$). -/
instance HybridFormula.instNontrivial (P : Type u) (N : Type v) : Nontrivial (HybridFormula P N) :=
  ⟨⟨.top, .bot, by rintro ⟨⟩⟩⟩

/-- Canonical embedding of `SubordFormula P` into `HybridFormula P N`. -/
@[simp, grind =]
def SubordFormula.toHybrid {P : Type u} {N : Type v} : SubordFormula P → HybridFormula P N
  | .var p => .var p | .bot => .bot | .top => .top
  | .neg φ => .neg φ.toHybrid | .and φ ψ => .and φ.toHybrid ψ.toHybrid
  | .or φ ψ => .or φ.toHybrid ψ.toHybrid | .imp φ ψ => .imp φ.toHybrid ψ.toHybrid
  | .box φ => .box φ.toHybrid | .dia φ => .dia φ.toHybrid
  | .dotDia φ => .dotDia φ.toHybrid | .dotBox φ => .dotBox φ.toHybrid

namespace HybridFormula

variable {P : Type u} {N : Type v}

/-- `IsPure φ` holds when $\varphi$ contains no propositional variable occurrences. -/
@[simp, grind =]
def IsPure : HybridFormula P N → Prop
  | .var _ => False | .nom _ | .bot | .top => True
  | .neg φ | .box φ | .dia φ | .dotDia φ | .dotBox φ | .blackBox φ | .blackDia φ
  | .blackDotBox φ | .blackDotDia φ => φ.IsPure
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.IsPure ∧ ψ.IsPure

/-- `HasNoNominals φ` holds when $\varphi$ contains no nominal occurrences. -/
@[simp, grind =]
def HasNoNominals : HybridFormula P N → Prop
  | .nom _ => False | .var _ | .bot | .top => True
  | .neg φ | .box φ | .dia φ | .dotDia φ | .dotBox φ | .blackBox φ | .blackDia φ
  | .blackDotBox φ | .blackDotDia φ => φ.HasNoNominals
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.HasNoNominals ∧ ψ.HasNoNominals

/-- `HasNoBlack φ` holds when $\varphi$ contains no black connectives
$\blacksquare, \Diamondblack, \boxdotb, \diamdotb$. -/
@[simp, grind =]
def HasNoBlack : HybridFormula P N → Prop
  | .var _ | .nom _ | .bot | .top => True
  | .neg φ | .box φ | .dia φ | .dotDia φ | .dotBox φ => φ.HasNoBlack
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.HasNoBlack ∧ ψ.HasNoBlack
  | .blackBox _ | .blackDia _ | .blackDotBox _ | .blackDotDia _ => False

/-- `HasNoDotted φ` holds when $\varphi$ contains no non-black dotted connectives
$\diamdot, \boxdot$. -/
@[simp, grind =]
def HasNoDotted : HybridFormula P N → Prop
  | .var _ | .nom _ | .bot | .top => True
  | .neg φ | .box φ | .dia φ | .blackBox φ | .blackDia φ | .blackDotBox φ | .blackDotDia φ =>
    φ.HasNoDotted
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.HasNoDotted ∧ ψ.HasNoDotted
  | .dotDia _ | .dotBox _ => False

@[simp] theorem hasNoNominals_toHybrid (φ : SubordFormula P) :
    (φ.toHybrid : HybridFormula P N).HasNoNominals := by induction φ <;> simp_all
@[simp] theorem hasNoBlack_toHybrid (φ : SubordFormula P) :
    (φ.toHybrid : HybridFormula P N).HasNoBlack := by induction φ <;> simp_all

/-- Finite set $\mathsf{Prop}(\varphi)$ of propositional variables occurring in $\varphi$. -/
@[simp]
noncomputable def propVars : HybridFormula P N → Finset P
  | .var p => {p} | .nom _ | .bot | .top => ∅
  | .and φ ψ | .or φ ψ | .imp φ ψ => by classical exact φ.propVars ∪ ψ.propVars
  | .neg φ | .box φ | .dia φ | .dotDia φ | .dotBox φ | .blackBox φ | .blackDia φ
  | .blackDotBox φ | .blackDotDia φ => φ.propVars

/-- Membership characterization for `HybridFormula.propVars`: $p \in \mathsf{Prop}(\varphi)$. -/
theorem mem_propVars_iff {p : P} {φ : HybridFormula P N} :
    p ∈ φ.propVars ↔ match φ with
      | .var q => p = q | .nom _ | .bot | .top => False
      | .and ψ χ | .or ψ χ | .imp ψ χ => p ∈ ψ.propVars ∨ p ∈ χ.propVars
      | .neg ψ | .box ψ | .dia ψ | .dotDia ψ | .dotBox ψ | .blackBox ψ | .blackDia ψ
      | .blackDotBox ψ | .blackDotDia ψ => p ∈ ψ.propVars := by
  classical cases φ <;> simp

/-- A formula is pure if and only if its propositional variable set is empty. -/
@[simp, grind =]
theorem isPure_iff_propVars_eq_empty {φ : HybridFormula P N} : φ.IsPure ↔ φ.propVars = ∅ := by
  classical
  induction φ with
  | var _ | nom _ | bot | top => simp
  | neg _ ih | box _ ih | dia _ ih | dotDia _ ih | dotBox _ ih | blackBox _ ih | blackDia _ ih
  | blackDotBox _ ih | blackDotDia _ ih => simpa using ih
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp [Finset.union_eq_empty, ih₁, ih₂]

/-- Finite set $\mathsf{Nom}(\varphi)$ of nominals occurring in $\varphi$. -/
@[simp]
noncomputable def nomVars : HybridFormula P N → Finset N
  | .nom i => {i} | .var _ | .bot | .top => ∅
  | .and φ ψ | .or φ ψ | .imp φ ψ => by classical exact φ.nomVars ∪ ψ.nomVars
  | .neg φ | .box φ | .dia φ | .dotDia φ | .dotBox φ | .blackBox φ | .blackDia φ
  | .blackDotBox φ | .blackDotDia φ => φ.nomVars

/-- Membership characterization for `HybridFormula.nomVars`: $i \in \mathsf{Nom}(\varphi)$. -/
theorem mem_nomVars_iff {i : N} {φ : HybridFormula P N} :
    i ∈ φ.nomVars ↔ match φ with
      | .nom j => i = j | .var _ | .bot | .top => False
      | .and ψ χ | .or ψ χ | .imp ψ χ => i ∈ ψ.nomVars ∨ i ∈ χ.nomVars
      | .neg ψ | .box ψ | .dia ψ | .dotDia ψ | .dotBox ψ | .blackBox ψ | .blackDia ψ
      | .blackDotBox ψ | .blackDotDia ψ => i ∈ ψ.nomVars := by
  classical cases φ <;> simp

/-- Characterization of `HybridFormula.HasNoNominals` via vanishing of `HybridFormula.nomVars`. -/
@[grind =]
theorem hasNoNominals_iff_nomVars_eq_empty {φ : HybridFormula P N} :
    φ.HasNoNominals ↔ φ.nomVars = ∅ := by
  classical
  induction φ with
  | nom _ | var _ | bot | top => simp
  | neg _ ih | box _ ih | dia _ ih | dotDia _ ih | dotBox _ ih | blackBox _ ih | blackDia _ ih
  | blackDotBox _ ih | blackDotDia _ ih => simpa using ih
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp [Finset.union_eq_empty, ih₁, ih₂]

/-- Uniform substitution $\varphi(\eta / p)$ replacing every occurrence of propositional variable
$p$ in $\varphi$ with $\eta$. -/
noncomputable def subst (φ : HybridFormula P N) (p : P) (η : HybridFormula P N) :
    HybridFormula P N :=
  match φ with
  | .var q => by classical exact if q = p then η else .var q
  | .nom i => .nom i | .bot => .bot | .top => .top | .neg ψ => .neg (ψ.subst p η)
  | .and ψ χ => .and (ψ.subst p η) (χ.subst p η) | .or ψ χ => .or (ψ.subst p η) (χ.subst p η)
  | .imp ψ χ => .imp (ψ.subst p η) (χ.subst p η)
  | .box ψ => .box (ψ.subst p η) | .dia ψ => .dia (ψ.subst p η)
  | .dotDia ψ => .dotDia (ψ.subst p η) | .dotBox ψ => .dotBox (ψ.subst p η)
  | .blackBox ψ => .blackBox (ψ.subst p η) | .blackDia ψ => .blackDia (ψ.subst p η)
  | .blackDotBox ψ => .blackDotBox (ψ.subst p η) | .blackDotDia ψ => .blackDotDia (ψ.subst p η)

@[simp] theorem subst_var_self (p : P) (η : HybridFormula P N) :
    (HybridFormula.var p).subst p η = η := by classical simp [subst]
@[simp] theorem subst_var_ne {p q : P} (h : q ≠ p) (η : HybridFormula P N) :
    (HybridFormula.var q).subst p η = .var q := by classical simp [subst, h]
@[simp] theorem subst_nom (i : N) (p : P) (η : HybridFormula P N) :
    (HybridFormula.nom i).subst p η = .nom i := rfl
@[simp] theorem subst_bot (p : P) (η : HybridFormula P N) :
    (HybridFormula.bot : HybridFormula P N).subst p η = .bot := rfl
@[simp] theorem subst_top (p : P) (η : HybridFormula P N) :
    (HybridFormula.top : HybridFormula P N).subst p η = .top := rfl
@[simp] theorem subst_neg (φ : HybridFormula P N) (p : P) (η : HybridFormula P N) :
    φ.neg.subst p η = (φ.subst p η).neg := rfl
@[simp] theorem subst_and (φ ψ : HybridFormula P N) (p : P) (η : HybridFormula P N) :
    (φ.and ψ).subst p η = (φ.subst p η).and (ψ.subst p η) := rfl
@[simp] theorem subst_or (φ ψ : HybridFormula P N) (p : P) (η : HybridFormula P N) :
    (φ.or ψ).subst p η = (φ.subst p η).or (ψ.subst p η) := rfl
@[simp] theorem subst_imp (φ ψ : HybridFormula P N) (p : P) (η : HybridFormula P N) :
    (φ.imp ψ).subst p η = (φ.subst p η).imp (ψ.subst p η) := rfl
@[simp] theorem subst_box (φ : HybridFormula P N) (p : P) (η : HybridFormula P N) :
    φ.box.subst p η = (φ.subst p η).box := rfl
@[simp] theorem subst_dia (φ : HybridFormula P N) (p : P) (η : HybridFormula P N) :
    φ.dia.subst p η = (φ.subst p η).dia := rfl
@[simp] theorem subst_dotDia (φ : HybridFormula P N) (p : P) (η : HybridFormula P N) :
    φ.dotDia.subst p η = (φ.subst p η).dotDia := rfl
@[simp] theorem subst_dotBox (φ : HybridFormula P N) (p : P) (η : HybridFormula P N) :
    φ.dotBox.subst p η = (φ.subst p η).dotBox := rfl
@[simp] theorem subst_blackBox (φ : HybridFormula P N) (p : P) (η : HybridFormula P N) :
    φ.blackBox.subst p η = (φ.subst p η).blackBox := rfl
@[simp] theorem subst_blackDia (φ : HybridFormula P N) (p : P) (η : HybridFormula P N) :
    φ.blackDia.subst p η = (φ.subst p η).blackDia := rfl
@[simp] theorem subst_blackDotBox (φ : HybridFormula P N) (p : P) (η : HybridFormula P N) :
    φ.blackDotBox.subst p η = (φ.subst p η).blackDotBox := rfl
@[simp] theorem subst_blackDotDia (φ : HybridFormula P N) (p : P) (η : HybridFormula P N) :
    φ.blackDotDia.subst p η = (φ.subst p η).blackDotDia := rfl

/-- Substituting for a propositional variable $p \notin \mathsf{Prop}(\varphi)$ leaves $\varphi$
unchanged. -/
theorem subst_of_notMem_propVars {φ : HybridFormula P N} {p : P} (hp : p ∉ φ.propVars)
    (η : HybridFormula P N) : φ.subst p η = φ := by
  classical
  induction φ with
  | var q => simp [show q ≠ p from fun h ↦ hp (by simp [h])]
  | nom _ | bot | top => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp only [propVars, Finset.mem_union, not_or] at hp; simp [ih₁ hp.1, ih₂ hp.2]
  | neg _ ih | box _ ih | dia _ ih | dotDia _ ih | dotBox _ ih | blackBox _ ih | blackDia _ ih
  | blackDotBox _ ih | blackDotDia _ ih => exact congrArg _ (ih hp)

/-- Substituting for any variable in a pure formula leaves it unchanged. -/
theorem subst_of_isPure {φ : HybridFormula P N} (hφ : φ.IsPure) (p : P)
    (η : HybridFormula P N) : φ.subst p η = φ :=
  subst_of_notMem_propVars (by simp [isPure_iff_propVars_eq_empty.mp hφ]) η

/-- Finite disjunction $\bigvee_{\theta \in l} \theta$ of a list of formulas, mapping `[]` to
$\bot$ and `[θ]` to `θ`. -/
def disjList : List (HybridFormula P N) → HybridFormula P N
  | [] => .bot | [θ] => θ | θ :: tl => .or θ (disjList tl)

lemma disjList_def (l : List (HybridFormula P N)) :
    disjList l = match l with | [] => .bot | [θ] => θ | θ :: tl => .or θ (disjList tl) := by
  cases l with | nil => rfl | cons _ tl => cases tl <;> rfl

@[simp, grind =] theorem disjList_nil : disjList ([] : List (HybridFormula P N)) = .bot := rfl
@[simp, grind =] theorem disjList_singleton (θ : HybridFormula P N) : disjList [θ] = θ := rfl
@[simp, grind =] theorem disjList_cons_cons (θ₁ θ₂ : HybridFormula P N)
    (tl : List (HybridFormula P N)) : disjList (θ₁ :: θ₂ :: tl) = .or θ₁ (disjList (θ₂ :: tl)) :=
  rfl

/-- Finite conjunction $\bigwedge_{\theta \in l} \theta$ of a list of formulas, defaulting to
$\top$ on `[]`. -/
def conjList : List (HybridFormula P N) → HybridFormula P N
  | [] => .top | θ :: tl => .and θ (conjList tl)

lemma conjList_def (l : List (HybridFormula P N)) :
    conjList l = match l with | [] => .top | θ :: tl => .and θ (conjList tl) := by cases l <;> rfl

@[simp, grind =] theorem conjList_nil : conjList ([] : List (HybridFormula P N)) = .top := rfl
@[simp, grind =] theorem conjList_cons (θ : HybridFormula P N) (tl : List (HybridFormula P N)) :
    conjList (θ :: tl) = .and θ (conjList tl) := rfl

end HybridFormula

/-- Syntactic inequality relation symbol $\triangleleft \in \{\le, \prec\}$. -/
inductive IneqRel : Type
  /-- Ordering inequality $\varphi \le \psi$. -/
  | le : IneqRel
  /-- Subordination inequality $\varphi \prec \psi$. -/
  | subord : IneqRel

/-- An inequality $\varphi \triangleleft \psi$ in the expanded hybrid modal subordination language,
with $\triangleleft \in \{\le, \prec\}$. -/
@[ext]
structure Inequality (P : Type u) (N : Type v) : Type (max u v) where
  /-- Left-hand side formula $\varphi$. -/
  lhs : HybridFormula P N
  /-- Inequality relation $\triangleleft \in \{\le, \prec\}$. -/
  rel : IneqRel
  /-- Right-hand side formula $\psi$. -/
  rhs : HybridFormula P N

namespace Inequality

variable {P : Type u} {N : Type v}

/-- Construct an ordering inequality $\varphi \le \psi$. -/
abbrev leIneq (φ ψ : HybridFormula P N) : Inequality P N := ⟨φ, .le, ψ⟩
/-- Construct a subordination inequality $\varphi \prec \psi$. -/
abbrev subordIneq (φ ψ : HybridFormula P N) : Inequality P N := ⟨φ, .subord, ψ⟩

/-- Default inequality $\top \le \top$. -/
instance instInhabited (P : Type u) (N : Type v) : Inhabited (Inequality P N) := ⟨leIneq .top .top⟩
/-- `Inequality P N` is nontrivial ($\top \le \top \ne \bot \le \top$). -/
instance instNontrivial (P : Type u) (N : Type v) : Nontrivial (Inequality P N) :=
  ⟨⟨leIneq .top .top, leIneq .bot .top, by intro h; cases congrArg lhs h⟩⟩

/-- Purity of an inequality: both sides contain no propositional variables. -/
@[simp, grind =] def IsPure (ineq : Inequality P N) : Prop := ineq.lhs.IsPure ∧ ineq.rhs.IsPure
lemma isPure_def (ineq : Inequality P N) : ineq.IsPure = (ineq.lhs.IsPure ∧ ineq.rhs.IsPure) := rfl

/-- Absence of nominals in an inequality. -/
@[simp, grind =] def HasNoNominals (ineq : Inequality P N) : Prop :=
  ineq.lhs.HasNoNominals ∧ ineq.rhs.HasNoNominals
lemma hasNoNominals_def (ineq : Inequality P N) :
    ineq.HasNoNominals = (ineq.lhs.HasNoNominals ∧ ineq.rhs.HasNoNominals) := rfl

/-- Absence of black connectives in an inequality. -/
@[simp, grind =] def HasNoBlack (ineq : Inequality P N) : Prop :=
  ineq.lhs.HasNoBlack ∧ ineq.rhs.HasNoBlack
lemma hasNoBlack_def (ineq : Inequality P N) :
    ineq.HasNoBlack = (ineq.lhs.HasNoBlack ∧ ineq.rhs.HasNoBlack) := rfl

/-- Absence of non-black dotted connectives in an inequality. -/
@[simp, grind =] def HasNoDotted (ineq : Inequality P N) : Prop :=
  ineq.lhs.HasNoDotted ∧ ineq.rhs.HasNoDotted
lemma hasNoDotted_def (ineq : Inequality P N) :
    ineq.HasNoDotted = (ineq.lhs.HasNoDotted ∧ ineq.rhs.HasNoDotted) := rfl

/-- Uniform substitution on an inequality, substituting $\eta$ for $p$ on both sides. -/
noncomputable def subst (ineq : Inequality P N) (p : P) (η : HybridFormula P N) :
    Inequality P N := ⟨ineq.lhs.subst p η, ineq.rel, ineq.rhs.subst p η⟩
lemma subst_def (ineq : Inequality P N) (p : P) (η : HybridFormula P N) :
    ineq.subst p η = ⟨ineq.lhs.subst p η, ineq.rel, ineq.rhs.subst p η⟩ := rfl

/-- Substitution into a pure inequality leaves it unchanged. -/
theorem subst_of_isPure {ineq : Inequality P N} (h : ineq.IsPure) (p : P)
    (η : HybridFormula P N) : ineq.subst p η = ineq := by
  ext <;> simp [subst, HybridFormula.subst_of_isPure h.1, HybridFormula.subst_of_isPure h.2]

end Inequality

/-- A meta-conjunction of inequalities $\varphi_1 \triangleleft_1 \psi_1 \mathbin{\&} \dots
\mathbin{\&} \varphi_n \triangleleft_n \psi_n$. -/
abbrev MetaConjIneq (P : Type u) (N : Type v) : Type (max u v) := List (Inequality P N)

/-- A quasi-inequality $\overline{\varphi}\triangleleft\overline{\psi} \Rightarrow
\overline{\gamma}\triangleleft\overline{\delta}$. -/
@[ext]
structure QuasiInequality (P : Type u) (N : Type v) : Type (max u v) where
  /-- Antecedent meta-conjunction of inequalities. -/
  antecedents : MetaConjIneq P N
  /-- Consequent meta-conjunction of inequalities. -/
  consequents : MetaConjIneq P N

namespace QuasiInequality

variable {P : Type u} {N : Type v}

/-- Construct a single-consequent quasi-inequality
$\overline{\varphi}\triangleleft\overline{\psi} \Rightarrow \alpha \triangleleft \beta$. -/
abbrev single (ants : MetaConjIneq P N) (cons : Inequality P N) : QuasiInequality P N :=
  ⟨ants, [cons]⟩

/-- Default trivial quasi-inequality with empty antecedent and consequent lists. -/
instance instInhabited (P : Type u) (N : Type v) : Inhabited (QuasiInequality P N) := ⟨⟨[], []⟩⟩
/-- `QuasiInequality P N` is nontrivial (`⟨[], []⟩ ≠ ⟨[], [default]⟩`). -/
instance instNontrivial (P : Type u) (N : Type v) : Nontrivial (QuasiInequality P N) :=
  ⟨⟨⟨[], []⟩, ⟨[], [default]⟩, by intro h; cases congrArg consequents h⟩⟩

/-- Purity of a quasi-inequality: every antecedent and consequent inequality is pure. -/
@[simp, grind =] def IsPure (q : QuasiInequality P N) : Prop :=
  (∀ ineq ∈ q.antecedents, ineq.IsPure) ∧ (∀ ineq ∈ q.consequents, ineq.IsPure)
lemma isPure_def (q : QuasiInequality P N) :
    q.IsPure =
      ((∀ ineq ∈ q.antecedents, ineq.IsPure) ∧ (∀ ineq ∈ q.consequents, ineq.IsPure)) := rfl

/-- Absence of nominals in a quasi-inequality. -/
@[simp, grind =] def HasNoNominals (q : QuasiInequality P N) : Prop :=
  (∀ ineq ∈ q.antecedents, ineq.HasNoNominals) ∧ (∀ ineq ∈ q.consequents, ineq.HasNoNominals)
lemma hasNoNominals_def (q : QuasiInequality P N) :
    q.HasNoNominals = ((∀ ineq ∈ q.antecedents, ineq.HasNoNominals) ∧
      (∀ ineq ∈ q.consequents, ineq.HasNoNominals)) := rfl

/-- Absence of black connectives in a quasi-inequality. -/
@[simp, grind =] def HasNoBlack (q : QuasiInequality P N) : Prop :=
  (∀ ineq ∈ q.antecedents, ineq.HasNoBlack) ∧ (∀ ineq ∈ q.consequents, ineq.HasNoBlack)
lemma hasNoBlack_def (q : QuasiInequality P N) :
    q.HasNoBlack =
      ((∀ ineq ∈ q.antecedents, ineq.HasNoBlack) ∧ (∀ ineq ∈ q.consequents, ineq.HasNoBlack)) :=
  rfl

/-- Absence of non-black dotted connectives in a quasi-inequality. -/
@[simp, grind =] def HasNoDotted (q : QuasiInequality P N) : Prop :=
  (∀ ineq ∈ q.antecedents, ineq.HasNoDotted) ∧ (∀ ineq ∈ q.consequents, ineq.HasNoDotted)
lemma hasNoDotted_def (q : QuasiInequality P N) :
    q.HasNoDotted = ((∀ ineq ∈ q.antecedents, ineq.HasNoDotted) ∧
      (∀ ineq ∈ q.consequents, ineq.HasNoDotted)) := rfl

/-- Uniform substitution on a quasi-inequality. -/
noncomputable def subst (q : QuasiInequality P N) (p : P) (η : HybridFormula P N) :
    QuasiInequality P N := ⟨q.antecedents.map (·.subst p η), q.consequents.map (·.subst p η)⟩
lemma subst_def (q : QuasiInequality P N) (p : P) (η : HybridFormula P N) :
    q.subst p η = ⟨q.antecedents.map (·.subst p η), q.consequents.map (·.subst p η)⟩ := rfl

end QuasiInequality

end Syntax

/-! ## Section 2: Signed Polarity and Monotonicity Syntax -/

section Polarity

/-- Sign polarity $+$ (`pos`, order-type $1$) or $-$ (`neg`, order-type $\partial$) in signed
generation trees. -/
inductive Polarity : Type
  /-- Positive sign $+$ / order-type $1$. -/
  | pos : Polarity
  /-- Negative sign $-$ / order-type $\partial$. -/
  | neg : Polarity

namespace Polarity

/-- Dual sign involution flipping $+$ and $-$. -/
@[grind =] def flip : Polarity → Polarity | .pos => .neg | .neg => .pos
lemma flip_def (s : Polarity) : s.flip = match s with | .pos => .neg | .neg => .pos := by
  cases s <;> rfl
@[simp, grind =] theorem flip_pos : Polarity.pos.flip = .neg := rfl
@[simp, grind =] theorem flip_neg : Polarity.neg.flip = .pos := rfl
@[simp, grind =] theorem flip_flip (s : Polarity) : s.flip.flip = s := by cases s <;> rfl

/-- Decidable equality on `Polarity`. -/
instance instDecidableEq : DecidableEq Polarity
  | .pos, .pos | .neg, .neg => isTrue rfl
  | .pos, .neg | .neg, .pos => isFalse (by rintro ⟨⟩)

end Polarity

namespace HybridFormula

variable {P : Type u} {N : Type v}

/-- `OccursWithPolarity s p φ` holds when propositional variable $p$ occurs with signed
polarity `s` in $+\varphi$ (equivalently `s.flip` in $-\varphi$): $\neg$ flips the sign, $\to$
flips on its antecedent and preserves on its consequent, and all other connectives preserve the
sign. -/
@[simp, grind =]
def OccursWithPolarity (s : Polarity) (p : P) : HybridFormula P N → Prop
  | .var q => s = .pos ∧ q = p | .nom _ | .bot | .top => False
  | .neg φ => φ.OccursWithPolarity s.flip p
  | .and φ ψ | .or φ ψ => φ.OccursWithPolarity s p ∨ ψ.OccursWithPolarity s p
  | .imp φ ψ => φ.OccursWithPolarity s.flip p ∨ ψ.OccursWithPolarity s p
  | .box φ | .dia φ | .dotDia φ | .dotBox φ | .blackBox φ | .blackDia φ
  | .blackDotBox φ | .blackDotDia φ => φ.OccursWithPolarity s p

/-- If $p$ occurs with some polarity in $\varphi$, then $p \in \mathsf{Prop}(\varphi)$. -/
theorem mem_propVars_of_occursWithPolarity {s : Polarity} {p : P} {φ : HybridFormula P N}
    (h : φ.OccursWithPolarity s p) : p ∈ φ.propVars := by
  classical
  induction φ generalizing s with
  | var _ | nom _ | bot | top => simp_all
  | neg _ ih | box _ ih | dia _ ih | dotDia _ ih | dotBox _ ih | blackBox _ ih | blackDia _ ih
  | blackDotBox _ ih | blackDotDia _ ih => exact ih h
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    exact Finset.mem_union.mpr (h.imp ih₁ ih₂)

/-- Every occurrence of $p$ in $+\varphi$ is positive (monotone in $p$). -/
def IsPositiveIn (p : P) (φ : HybridFormula P N) : Prop := ¬ φ.OccursWithPolarity .neg p
lemma isPositiveIn_def (p : P) (φ : HybridFormula P N) :
    φ.IsPositiveIn p = ¬ φ.OccursWithPolarity .neg p := rfl
@[simp, grind =] theorem isPositiveIn_iff {p : P} {φ : HybridFormula P N} :
    φ.IsPositiveIn p ↔ ¬ φ.OccursWithPolarity .neg p := Iff.rfl

/-- Every occurrence of $p$ in $+\varphi$ is negative (antitone in $p$). -/
def IsNegativeIn (p : P) (φ : HybridFormula P N) : Prop := ¬ φ.OccursWithPolarity .pos p
lemma isNegativeIn_def (p : P) (φ : HybridFormula P N) :
    φ.IsNegativeIn p = ¬ φ.OccursWithPolarity .pos p := rfl
@[simp, grind =] theorem isNegativeIn_iff {p : P} {φ : HybridFormula P N} :
    φ.IsNegativeIn p ↔ ¬ φ.OccursWithPolarity .pos p := Iff.rfl

/-- If $p \notin \mathsf{Prop}(\varphi)$, then $p$ is vacuously positive in $\varphi$. -/
theorem isPositiveIn_of_notMem_propVars {p : P} {φ : HybridFormula P N} (hp : p ∉ φ.propVars) :
    φ.IsPositiveIn p := fun h ↦ hp (mem_propVars_of_occursWithPolarity h)

/-- If $p \notin \mathsf{Prop}(\varphi)$, then $p$ is vacuously negative in $\varphi$. -/
theorem isNegativeIn_of_notMem_propVars {p : P} {φ : HybridFormula P N} (hp : p ∉ φ.propVars) :
    φ.IsNegativeIn p := fun h ↦ hp (mem_propVars_of_occursWithPolarity h)

end HybridFormula

end Polarity

/-! ## Section 3: Semantics on Birelational Frames and Stone Spaces -/

section Semantics

variable {X : Type w} {P : Type u} {N : Type v}

/-- A pointed carrier $(X, w)$ consisting of a world carrier $X$ and a designated point $w \in X$.
-/
@[ext]
structure PointedSpace (X : Type w) : Type w where
  /-- Designated world $w \in X$. -/
  point : X

/-- Arbitrary valuation $V : P \to \mathcal{P}(X)$ assigning an arbitrary subset of $X$ to each
propositional variable. -/
abbrev ArbitraryValuation (X : Type w) (P : Type u) : Type (max u w) := P → Set X

/-- Admissible valuation $V : P \to \mathrm{Clop}(X)$ assigning a clopen subset of a topological
space $X$ to each propositional variable. -/
abbrev AdmissibleValuation (X : Type w) [TopologicalSpace X] (P : Type u) : Type (max u w) :=
  P → TopologicalSpace.Clopens X

/-- Nominal valuation $J : N \to X$ assigning to each nominal $\nomi \in N$ the world whose
singleton $\{J(\nomi)\}$ interprets $\nomi$. -/
abbrev NominalValuation (X : Type w) (N : Type v) : Type (max v w) := N → X

/-- Singleton subsets of $X$ are in canonical bijection with $X$. -/
noncomputable def singletonEquiv (X : Type w) : {S : Set X // ∃ x : X, S = {x}} ≃ X where
  toFun S := S.property.choose
  invFun x := ⟨{x}, x, rfl⟩
  left_inv S := by ext y; exact S.property.choose_spec ▸ Iff.rfl
  right_inv x := by
    have hx : ({x} : Set X) = {Classical.choose (⟨x, rfl⟩ : ∃ y : X, ({x} : Set X) = {y})} :=
      Classical.choose_spec (⟨x, rfl⟩ : ∃ y : X, ({x} : Set X) = {y})
    exact (Set.singleton_injective hx).symm

/-- Coerce an admissible (clopen) valuation to an arbitrary set-valued valuation. -/
def AdmissibleValuation.toArbitrary [TopologicalSpace X] (V : AdmissibleValuation X P) :
    ArbitraryValuation X P := fun p ↦ (V p : Set X)
lemma AdmissibleValuation.toArbitrary_def [TopologicalSpace X] (V : AdmissibleValuation X P) :
    V.toArbitrary = fun p ↦ (V p : Set X) := rfl
@[simp, grind =] theorem AdmissibleValuation.toArbitrary_apply [TopologicalSpace X]
    (V : AdmissibleValuation X P) (p : P) : V.toArbitrary p = (V p : Set X) := rfl

/-- The $p$-variant $V_A^p$ of an arbitrary valuation $V$, replacing $V(p)$ by $A \subseteq X$. -/
noncomputable def updateProp (V : ArbitraryValuation X P) (p : P) (A : Set X) :
    ArbitraryValuation X P := by classical exact Function.update V p A
lemma updateProp_def (V : ArbitraryValuation X P) (p : P) (A : Set X) :
    updateProp V p A = by classical exact Function.update V p A := rfl
@[simp] theorem updateProp_self (V : ArbitraryValuation X P) (p : P) (A : Set X) :
    updateProp V p A p = A := by classical simp [updateProp]
@[simp] theorem updateProp_ne (V : ArbitraryValuation X P) {p q : P} (h : q ≠ p) (A : Set X) :
    updateProp V p A q = V q := by classical simp [updateProp, h]

/-- The $p$-variant of an admissible valuation replacing $V(p)$ by a clopen $A$. -/
noncomputable def updateAdmissible [TopologicalSpace X] (V : AdmissibleValuation X P) (p : P)
    (A : TopologicalSpace.Clopens X) : AdmissibleValuation X P := by
  classical exact Function.update V p A
lemma updateAdmissible_def [TopologicalSpace X] (V : AdmissibleValuation X P) (p : P)
    (A : TopologicalSpace.Clopens X) :
    updateAdmissible V p A = by classical exact Function.update V p A := rfl
@[simp] theorem updateAdmissible_self [TopologicalSpace X] (V : AdmissibleValuation X P) (p : P)
    (A : TopologicalSpace.Clopens X) : updateAdmissible V p A p = A := by
  classical simp [updateAdmissible]
@[simp] theorem updateAdmissible_ne [TopologicalSpace X] (V : AdmissibleValuation X P) {p q : P}
    (h : q ≠ p) (A : TopologicalSpace.Clopens X) : updateAdmissible V p A q = V q := by
  classical simp [updateAdmissible, h]
@[simp] theorem AdmissibleValuation.toArbitrary_updateAdmissible [TopologicalSpace X]
    (V : AdmissibleValuation X P) (p : P) (A : TopologicalSpace.Clopens X) :
    (updateAdmissible V p A).toArbitrary = updateProp V.toArbitrary p (A : Set X) := by
  classical ext q w; by_cases h : q = p <;> simp [h]

/-- The $\nomi$-variant $J_w^{\nomi}$ of a nominal valuation $J$, updating $\nomi$ to $w \in X$. -/
noncomputable def updateNom (J : NominalValuation X N) (i : N) (w : X) : NominalValuation X N := by
  classical exact Function.update J i w
lemma updateNom_def (J : NominalValuation X N) (i : N) (w : X) :
    updateNom J i w = by classical exact Function.update J i w := rfl
@[simp] theorem updateNom_self (J : NominalValuation X N) (i : N) (w : X) :
    updateNom J i w i = w := by classical simp [updateNom]
@[simp] theorem updateNom_ne (J : NominalValuation X N) {i j : N} (h : j ≠ i) (w : X) :
    updateNom J i w j = J j := by classical simp [updateNom, h]

namespace HybridFormula

/-- Satisfaction relation $(X, R, R'), V, J, w \Vdash \varphi$ for the expanded hybrid modal
subordination language: $\Box/\Diamond$ use $(w, v) \in R'$, $\blacksquare/\Diamondblack$ use
$(v, w) \in R'$, $\boxdot/\diamdot$ use $(v, w) \in R$, and $\boxdotb/\diamdotb$ use
$(w, v) \in R$. -/
@[simp, grind =]
def Satisfies (R R' : SetRel X X) (V : ArbitraryValuation X P) (J : NominalValuation X N) (w : X) :
    HybridFormula P N → Prop
  | .var p => w ∈ V p | .nom i => w = J i | .bot => False | .top => True
  | .neg φ => ¬ Satisfies R R' V J w φ
  | .and φ ψ => Satisfies R R' V J w φ ∧ Satisfies R R' V J w ψ
  | .or φ ψ => Satisfies R R' V J w φ ∨ Satisfies R R' V J w ψ
  | .imp φ ψ => Satisfies R R' V J w φ → Satisfies R R' V J w ψ
  | .box φ => ∀ v : X, (w, v) ∈ R' → Satisfies R R' V J v φ
  | .dia φ => ∃ v : X, (w, v) ∈ R' ∧ Satisfies R R' V J v φ
  | .dotDia φ => ∃ v : X, (v, w) ∈ R ∧ Satisfies R R' V J v φ
  | .dotBox φ => ∀ v : X, (v, w) ∈ R → Satisfies R R' V J v φ
  | .blackBox φ => ∀ v : X, (v, w) ∈ R' → Satisfies R R' V J v φ
  | .blackDia φ => ∃ v : X, (v, w) ∈ R' ∧ Satisfies R R' V J v φ
  | .blackDotBox φ => ∀ v : X, (w, v) ∈ R → Satisfies R R' V J v φ
  | .blackDotDia φ => ∃ v : X, (w, v) ∈ R ∧ Satisfies R R' V J v φ

/-- The truth set $\llbracket \varphi \rrbracket^{X, V, J} = \{w \in X \mid X, V, J, w \Vdash
\varphi\}$. -/
def truthSet (R R' : SetRel X X) (V : ArbitraryValuation X P) (J : NominalValuation X N)
    (φ : HybridFormula P N) : Set X := {w : X | φ.Satisfies R R' V J w}
lemma truthSet_def (R R' : SetRel X X) (V : ArbitraryValuation X P) (J : NominalValuation X N)
    (φ : HybridFormula P N) : φ.truthSet R R' V J = {w : X | φ.Satisfies R R' V J w} := rfl

@[simp, grind =] theorem mem_truthSet_iff {R R' : SetRel X X} {V : ArbitraryValuation X P}
    {J : NominalValuation X N} {w : X} {φ : HybridFormula P N} :
    w ∈ φ.truthSet R R' V J ↔ φ.Satisfies R R' V J w := Iff.rfl
@[simp, grind =] theorem truthSet_var (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (p : P) : (HybridFormula.var p).truthSet R R' V J = V p := rfl
@[simp, grind =] theorem truthSet_nom (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (i : N) : (HybridFormula.nom i).truthSet R R' V J = {J i} := rfl
@[simp, grind =] theorem truthSet_bot (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) : (HybridFormula.bot : HybridFormula P N).truthSet R R' V J = ∅ :=
  rfl
@[simp, grind =] theorem truthSet_top (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) :
    (HybridFormula.top : HybridFormula P N).truthSet R R' V J = Set.univ := rfl
@[simp, grind =] theorem truthSet_neg (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (φ : HybridFormula P N) :
    φ.neg.truthSet R R' V J = (φ.truthSet R R' V J)ᶜ := rfl
@[simp, grind =] theorem truthSet_and (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (φ ψ : HybridFormula P N) :
    (φ.and ψ).truthSet R R' V J = φ.truthSet R R' V J ∩ ψ.truthSet R R' V J := rfl
@[simp, grind =] theorem truthSet_or (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (φ ψ : HybridFormula P N) :
    (φ.or ψ).truthSet R R' V J = φ.truthSet R R' V J ∪ ψ.truthSet R R' V J := rfl
@[simp, grind =] theorem truthSet_imp (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (φ ψ : HybridFormula P N) :
    (φ.imp ψ).truthSet R R' V J = (φ.truthSet R R' V J)ᶜ ∪ ψ.truthSet R R' V J := by
  ext w; simp [imp_iff_not_or]
@[simp, grind =] theorem truthSet_box (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (φ : HybridFormula P N) :
    φ.box.truthSet R R' V J = R'.core (φ.truthSet R R' V J) := rfl
@[simp, grind =] theorem truthSet_dia (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (φ : HybridFormula P N) :
    φ.dia.truthSet R R' V J = R'.preimage (φ.truthSet R R' V J) := by
  ext w; simp [SetRel.mem_preimage, and_comm]
@[simp, grind =] theorem truthSet_dotDia (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (φ : HybridFormula P N) :
    φ.dotDia.truthSet R R' V J = R.image (φ.truthSet R R' V J) := by
  ext w; simp [SetRel.mem_image, and_comm]
@[simp, grind =] theorem truthSet_dotBox (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (φ : HybridFormula P N) :
    φ.dotBox.truthSet R R' V J = R.inv.core (φ.truthSet R R' V J) := rfl
@[simp, grind =] theorem truthSet_blackBox (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (φ : HybridFormula P N) :
    φ.blackBox.truthSet R R' V J = R'.inv.core (φ.truthSet R R' V J) := rfl
@[simp, grind =] theorem truthSet_blackDia (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (φ : HybridFormula P N) :
    φ.blackDia.truthSet R R' V J = R'.image (φ.truthSet R R' V J) := by
  ext w; simp [SetRel.mem_image, and_comm]
@[simp, grind =] theorem truthSet_blackDotBox (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (φ : HybridFormula P N) :
    φ.blackDotBox.truthSet R R' V J = R.core (φ.truthSet R R' V J) := rfl
@[simp, grind =] theorem truthSet_blackDotDia (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (φ : HybridFormula P N) :
    φ.blackDotDia.truthSet R R' V J = R.preimage (φ.truthSet R R' V J) := by
  ext w; simp [SetRel.mem_preimage, and_comm]

@[simp, grind =]
theorem satisfies_disjList {R R' : SetRel X X} {V : ArbitraryValuation X P}
    {J : NominalValuation X N} {w : X} {l : List (HybridFormula P N)} :
    (disjList l).Satisfies R R' V J w ↔ ∃ θ ∈ l, θ.Satisfies R R' V J w := by
  match l with
  | [] | [_] => simp
  | θ₁ :: θ₂ :: tl =>
    have ih := satisfies_disjList (R := R) (R' := R') (V := V) (J := J) (w := w) (l := θ₂ :: tl)
    simp only [disjList_cons_cons, Satisfies, ih, List.mem_cons, exists_eq_or_imp]

/-- Truth set of a finite disjunction list `disjList l`. -/
theorem truthSet_disjList (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (l : List (HybridFormula P N)) :
    (disjList l).truthSet R R' V J = ⋃ θ ∈ l, θ.truthSet R R' V J := by ext w; simp

@[simp, grind =]
theorem satisfies_conjList {R R' : SetRel X X} {V : ArbitraryValuation X P}
    {J : NominalValuation X N} {w : X} {l : List (HybridFormula P N)} :
    (conjList l).Satisfies R R' V J w ↔ ∀ θ ∈ l, θ.Satisfies R R' V J w := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

/-- Truth set of a finite conjunction list `conjList l`. -/
theorem truthSet_conjList (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (l : List (HybridFormula P N)) :
    (conjList l).truthSet R R' V J = ⋂ θ ∈ l, θ.truthSet R R' V J := by ext w; simp

/-- Uniform substitution lemma for `Satisfies`: substituting $\eta$ for $p$ evaluates identically
to evaluating $\varphi$ under the $p$-variant valuation updating $p$ to
$\llbracket \eta \rrbracket$. -/
theorem satisfies_subst (R R' : SetRel X X) (V : ArbitraryValuation X P) (J : NominalValuation X N)
    (w : X) (φ : HybridFormula P N) (p : P) (η : HybridFormula P N) :
    (φ.subst p η).Satisfies R R' V J w ↔
      φ.Satisfies R R' (updateProp V p (η.truthSet R R' V J)) J w := by
  induction φ generalizing w with
  | var q => classical by_cases h : q = p <;> simp [h]
  | nom _ | bot | top => simp
  | neg _ ih => simp [ih w]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁ w, ih₂ w]
  | box _ ih | dotBox _ ih | blackBox _ ih | blackDotBox _ ih =>
    exact forall_congr' fun v ↦ imp_congr_right fun _ ↦ ih v
  | dia _ ih | dotDia _ ih | blackDia _ ih | blackDotDia _ ih =>
    exact exists_congr fun v ↦ and_congr_right fun _ ↦ ih v

/-- Uniform substitution lemma for truth sets. -/
theorem truthSet_subst (R R' : SetRel X X) (V : ArbitraryValuation X P) (J : NominalValuation X N)
    (φ : HybridFormula P N) (p : P) (η : HybridFormula P N) :
    (φ.subst p η).truthSet R R' V J =
      φ.truthSet R R' (updateProp V p (η.truthSet R R' V J)) J := by
  ext w; exact satisfies_subst R R' V J w φ p η

/-- Coincidence lemma for propositional valuations agreeing on $\mathsf{Prop}(\varphi)$. -/
theorem satisfies_congr_prop (R R' : SetRel X X) {V₁ V₂ : ArbitraryValuation X P}
    (J : NominalValuation X N) {φ : HybridFormula P N}
    (hV : ∀ p ∈ φ.propVars, V₁ p = V₂ p) (w : X) :
    φ.Satisfies R R' V₁ J w ↔ φ.Satisfies R R' V₂ J w := by
  classical
  induction φ generalizing w with
  | var q => simp [hV q (by simp)]
  | nom _ | bot | top => simp
  | neg _ ih => exact not_congr (ih hV w)
  | and _ _ ih₁ ih₂ =>
    exact and_congr (ih₁ (fun p hp ↦ hV p (Finset.mem_union_left _ hp)) w)
      (ih₂ (fun p hp ↦ hV p (Finset.mem_union_right _ hp)) w)
  | or _ _ ih₁ ih₂ =>
    exact or_congr (ih₁ (fun p hp ↦ hV p (Finset.mem_union_left _ hp)) w)
      (ih₂ (fun p hp ↦ hV p (Finset.mem_union_right _ hp)) w)
  | imp _ _ ih₁ ih₂ =>
    exact imp_congr (ih₁ (fun p hp ↦ hV p (Finset.mem_union_left _ hp)) w)
      (ih₂ (fun p hp ↦ hV p (Finset.mem_union_right _ hp)) w)
  | box _ ih | dotBox _ ih | blackBox _ ih | blackDotBox _ ih =>
    exact forall_congr' fun v ↦ imp_congr_right fun _ ↦ ih hV v
  | dia _ ih | dotDia _ ih | blackDia _ ih | blackDotDia _ ih =>
    exact exists_congr fun v ↦ and_congr_right fun _ ↦ ih hV v

/-- Coincidence lemma for nominal valuations agreeing on $\mathsf{Nom}(\varphi)$. -/
theorem satisfies_congr_nom (R R' : SetRel X X) (V : ArbitraryValuation X P)
    {J₁ J₂ : NominalValuation X N} {φ : HybridFormula P N}
    (hJ : ∀ i ∈ φ.nomVars, J₁ i = J₂ i) (w : X) :
    φ.Satisfies R R' V J₁ w ↔ φ.Satisfies R R' V J₂ w := by
  classical
  induction φ generalizing w with
  | var _ | bot | top => simp
  | nom i => simp [hJ i (by simp)]
  | neg _ ih => exact not_congr (ih hJ w)
  | and _ _ ih₁ ih₂ =>
    exact and_congr (ih₁ (fun i hi ↦ hJ i (Finset.mem_union_left _ hi)) w)
      (ih₂ (fun i hi ↦ hJ i (Finset.mem_union_right _ hi)) w)
  | or _ _ ih₁ ih₂ =>
    exact or_congr (ih₁ (fun i hi ↦ hJ i (Finset.mem_union_left _ hi)) w)
      (ih₂ (fun i hi ↦ hJ i (Finset.mem_union_right _ hi)) w)
  | imp _ _ ih₁ ih₂ =>
    exact imp_congr (ih₁ (fun i hi ↦ hJ i (Finset.mem_union_left _ hi)) w)
      (ih₂ (fun i hi ↦ hJ i (Finset.mem_union_right _ hi)) w)
  | box _ ih | dotBox _ ih | blackBox _ ih | blackDotBox _ ih =>
    exact forall_congr' fun v ↦ imp_congr_right fun _ ↦ ih hJ v
  | dia _ ih | dotDia _ ih | blackDia _ ih | blackDotDia _ ih =>
    exact exists_congr fun v ↦ and_congr_right fun _ ↦ ih hJ v

/-- Updating $V$ at $p \notin \mathsf{Prop}(\varphi)$ does not change the truth set of $\varphi$. -/
theorem truthSet_updateProp_of_notMem_propVars (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) {φ : HybridFormula P N} {p : P} (hp : p ∉ φ.propVars) (A : Set X) :
    φ.truthSet R R' (updateProp V p A) J = φ.truthSet R R' V J := by
  ext w; refine satisfies_congr_prop R R' J (fun q hq ↦ ?_) w
  have hqp : q ≠ p := fun h ↦ hp (h ▸ hq)
  exact updateProp_ne V hqp A

/-- Updating $J$ at $\nomi \notin \mathsf{Nom}(\varphi)$ does not change the truth set of $\varphi$.
-/
theorem truthSet_updateNom_of_notMem_nomVars (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) {φ : HybridFormula P N} {i : N} (hi : i ∉ φ.nomVars) (u : X) :
    φ.truthSet R R' V (updateNom J i u) = φ.truthSet R R' V J := by
  ext w; refine satisfies_congr_nom R R' V (fun j hj ↦ ?_) w
  have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
  exact updateNom_ne J hji u

/-- A pure formula has the same truth set under any two propositional valuations $V_1, V_2$. -/
theorem truthSet_congr_of_isPure (R R' : SetRel X X) (V₁ V₂ : ArbitraryValuation X P)
    (J : NominalValuation X N) {φ : HybridFormula P N} (hφ : φ.IsPure) :
    φ.truthSet R R' V₁ J = φ.truthSet R R' V₂ J := by
  ext w; exact satisfies_congr_prop R R' J (fun p hp ↦ by
    simp [isPure_iff_propVars_eq_empty.mp hφ] at hp) w

/-- A nominal-free formula has the same truth set under any two nominal valuations $J_1, J_2$. -/
theorem truthSet_congr_of_hasNoNominals (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J₁ J₂ : NominalValuation X N) {φ : HybridFormula P N} (hφ : φ.HasNoNominals) :
    φ.truthSet R R' V J₁ = φ.truthSet R R' V J₂ := by
  ext w; exact satisfies_congr_nom R R' V (fun i hi ↦ by
    simp [hasNoNominals_iff_nomVars_eq_empty.mp hφ] at hi) w

private theorem satisfies_mono_anti_aux (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (p : P) {A B : Set X} (hAB : A ⊆ B) (φ : HybridFormula P N) :
    (¬ φ.OccursWithPolarity .neg p → ∀ w,
        φ.Satisfies R R' (updateProp V p A) J w → φ.Satisfies R R' (updateProp V p B) J w) ∧
      (¬ φ.OccursWithPolarity .pos p → ∀ w,
        φ.Satisfies R R' (updateProp V p B) J w → φ.Satisfies R R' (updateProp V p A) J w) := by
  induction φ with
  | var q =>
    classical
    refine ⟨fun _ w hw ↦ ?_, fun hneg w hw ↦ ?_⟩
    · by_cases hqp : q = p
      · subst hqp; simp only [Satisfies, updateProp_self] at hw ⊢; exact hAB hw
      · simp only [Satisfies, updateProp_ne _ hqp] at hw ⊢; exact hw
    · by_cases hqp : q = p
      · exact False.elim (hneg ⟨rfl, hqp⟩)
      · simp only [Satisfies, updateProp_ne _ hqp] at hw ⊢; exact hw
  | nom _ | bot | top => simp
  | neg _ ih =>
    exact ⟨fun hpos w hw hψ ↦ hw (ih.2 hpos w hψ), fun hneg w hw hψ ↦ hw (ih.1 hneg w hψ)⟩
  | and _ _ ih₁ ih₂ =>
    refine ⟨fun hpos w hw ↦ ?_, fun hneg w hw ↦ ?_⟩
    · simp only [OccursWithPolarity, not_or] at hpos
      exact ⟨ih₁.1 hpos.1 w hw.1, ih₂.1 hpos.2 w hw.2⟩
    · simp only [OccursWithPolarity, not_or] at hneg
      exact ⟨ih₁.2 hneg.1 w hw.1, ih₂.2 hneg.2 w hw.2⟩
  | or _ _ ih₁ ih₂ =>
    refine ⟨fun hpos w hw ↦ ?_, fun hneg w hw ↦ ?_⟩
    · simp only [OccursWithPolarity, not_or] at hpos
      exact hw.imp (ih₁.1 hpos.1 w) (ih₂.1 hpos.2 w)
    · simp only [OccursWithPolarity, not_or] at hneg
      exact hw.imp (ih₁.2 hneg.1 w) (ih₂.2 hneg.2 w)
  | imp _ _ ih₁ ih₂ =>
    refine ⟨fun hpos w hw hψ ↦ ?_, fun hneg w hw hψ ↦ ?_⟩
    · simp only [OccursWithPolarity, Polarity.flip, not_or] at hpos
      exact ih₂.1 hpos.2 w (hw (ih₁.2 hpos.1 w hψ))
    · simp only [OccursWithPolarity, Polarity.flip, not_or] at hneg
      exact ih₂.2 hneg.2 w (hw (ih₁.1 hneg.1 w hψ))
  | box _ ih | dotBox _ ih | blackBox _ ih | blackDotBox _ ih =>
    exact ⟨fun hpos w hw v hv ↦ ih.1 hpos v (hw v hv), fun hneg w hw v hv ↦ ih.2 hneg v (hw v hv)⟩
  | dia _ ih | dotDia _ ih | blackDia _ ih | blackDotDia _ ih =>
    exact ⟨fun hpos w ⟨v, hv, hψ⟩ ↦ ⟨v, hv, ih.1 hpos v hψ⟩,
      fun hneg w ⟨v, hv, hψ⟩ ↦ ⟨v, hv, ih.2 hneg v hψ⟩⟩

/-- Monotonicity of truth sets with respect to a positive variable occurrence: if $p$ is positive
in $\varphi$ and $A \subseteq B$, then
$\llbracket \varphi \rrbracket^{V_A^p} \subseteq \llbracket \varphi \rrbracket^{V_B^p}$. -/
theorem truthSet_mono_of_isPositiveIn (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) {p : P} {φ : HybridFormula P N} (hpos : φ.IsPositiveIn p)
    {A B : Set X} (hAB : A ⊆ B) :
    φ.truthSet R R' (updateProp V p A) J ⊆ φ.truthSet R R' (updateProp V p B) J :=
  fun w hw ↦ (satisfies_mono_anti_aux R R' V J p hAB φ).1 hpos w hw

/-- Antitonicity of truth sets with respect to a negative variable occurrence: if $p$ is negative
in $\varphi$ and $A \subseteq B$, then
$\llbracket \varphi \rrbracket^{V_B^p} \subseteq \llbracket \varphi \rrbracket^{V_A^p}$. -/
theorem truthSet_anti_of_isNegativeIn (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) {p : P} {φ : HybridFormula P N} (hneg : φ.IsNegativeIn p)
    {A B : Set X} (hAB : A ⊆ B) :
    φ.truthSet R R' (updateProp V p B) J ⊆ φ.truthSet R R' (updateProp V p A) J :=
  fun w hw ↦ (satisfies_mono_anti_aux R R' V J p hAB φ).2 hneg w hw

/-- Global truth of a formula on $(X, R, R', V, J)$: $\varphi$ holds at every $w \in X$. -/
def GloballyTrue (R R' : SetRel X X) (V : ArbitraryValuation X P) (J : NominalValuation X N)
    (φ : HybridFormula P N) : Prop := ∀ w : X, φ.Satisfies R R' V J w
lemma globallyTrue_def (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (φ : HybridFormula P N) :
    φ.GloballyTrue R R' V J = ∀ w : X, φ.Satisfies R R' V J w := rfl

/-- Global truth of $\varphi$ is equivalent to $\llbracket \varphi \rrbracket = \mathrm{Set.univ}$.
-/
theorem globallyTrue_iff_truthSet_eq_univ {R R' : SetRel X X} {V : ArbitraryValuation X P}
    {J : NominalValuation X N} {φ : HybridFormula P N} :
    φ.GloballyTrue R R' V J ↔ φ.truthSet R R' V J = Set.univ := by
  simp [GloballyTrue, Set.eq_univ_iff_forall]

/-- Admissible validity $\Vdash_{\mathrm{Clop}} \varphi$ of a formula on a topological space with
two relations. -/
def AdmissiblyValidFormula [TopologicalSpace X] (R R' : SetRel X X) (φ : HybridFormula P N) :
    Prop :=
  ∀ (V : AdmissibleValuation X P) (J : NominalValuation X N),
    φ.GloballyTrue R R' V.toArbitrary J
lemma admissiblyValidFormula_def [TopologicalSpace X] (R R' : SetRel X X)
    (φ : HybridFormula P N) :
    φ.AdmissiblyValidFormula R R' =
      ∀ (V : AdmissibleValuation X P) (J : NominalValuation X N),
        φ.GloballyTrue R R' V.toArbitrary J := rfl

/-- Arbitrary validity $\Vdash_P \varphi$ of a formula on a frame with two relations. -/
def ArbitrarilyValidFormula (R R' : SetRel X X) (φ : HybridFormula P N) : Prop :=
  ∀ (V : ArbitraryValuation X P) (J : NominalValuation X N), φ.GloballyTrue R R' V J
lemma arbitrarilyValidFormula_def (R R' : SetRel X X) (φ : HybridFormula P N) :
    φ.ArbitrarilyValidFormula R R' =
      ∀ (V : ArbitraryValuation X P) (J : NominalValuation X N), φ.GloballyTrue R R' V J := rfl

end HybridFormula

/-- Global satisfaction of an inequality $\varphi \triangleleft \psi$ under $(R, R', V, J)$:
$\llbracket \varphi \rrbracket \subseteq \llbracket \psi \rrbracket$ for $\le$, and
$R[\llbracket \varphi \rrbracket] \subseteq \llbracket \psi \rrbracket$ for $\prec$. -/
@[simp, grind =]
def SatisfiesIneq (R R' : SetRel X X) (V : ArbitraryValuation X P) (J : NominalValuation X N)
    (ineq : Inequality P N) : Prop :=
  match ineq.rel with
  | .le => ineq.lhs.truthSet R R' V J ⊆ ineq.rhs.truthSet R R' V J
  | .subord => R.image (ineq.lhs.truthSet R R' V J) ⊆ ineq.rhs.truthSet R R' V J
lemma satisfiesIneq_def (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (ineq : Inequality P N) :
    SatisfiesIneq R R' V J ineq = match ineq.rel with
      | .le => ineq.lhs.truthSet R R' V J ⊆ ineq.rhs.truthSet R R' V J
      | .subord => R.image (ineq.lhs.truthSet R R' V J) ⊆ ineq.rhs.truthSet R R' V J := rfl

@[simp, grind =]
theorem satisfiesIneq_subord_iff_dotDia (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (φ ψ : HybridFormula P N) :
    SatisfiesIneq R R' V J (.subordIneq φ ψ) ↔
      SatisfiesIneq R R' V J (.leIneq (.dotDia φ) ψ) := by
  simp [SatisfiesIneq, HybridFormula.truthSet_dotDia]

/-- Purity invariance for `SatisfiesIneq`. -/
theorem satisfiesIneq_congr_of_isPure (R R' : SetRel X X) (V₁ V₂ : ArbitraryValuation X P)
    (J : NominalValuation X N) {ineq : Inequality P N} (hineq : ineq.IsPure) :
    SatisfiesIneq R R' V₁ J ineq ↔ SatisfiesIneq R R' V₂ J ineq := by
  rcases hineq with ⟨h₁, h₂⟩
  cases hrel : ineq.rel <;>
    simp [SatisfiesIneq, hrel,
      HybridFormula.truthSet_congr_of_isPure R R' V₁ V₂ J h₁,
      HybridFormula.truthSet_congr_of_isPure R R' V₁ V₂ J h₂]

/-- Global satisfaction of a meta-conjunction of inequalities. -/
@[simp, grind =]
def SatisfiesMetaConj (R R' : SetRel X X) (V : ArbitraryValuation X P) (J : NominalValuation X N)
    (L : MetaConjIneq P N) : Prop := ∀ ineq ∈ L, SatisfiesIneq R R' V J ineq
lemma satisfiesMetaConj_def (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (L : MetaConjIneq P N) :
    SatisfiesMetaConj R R' V J L = ∀ ineq ∈ L, SatisfiesIneq R R' V J ineq := rfl

/-- Global satisfaction of a quasi-inequality. -/
@[simp, grind =]
def SatisfiesQuasi (R R' : SetRel X X) (V : ArbitraryValuation X P) (J : NominalValuation X N)
    (q : QuasiInequality P N) : Prop :=
  SatisfiesMetaConj R R' V J q.antecedents → SatisfiesMetaConj R R' V J q.consequents
lemma satisfiesQuasi_def (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (q : QuasiInequality P N) :
    SatisfiesQuasi R R' V J q =
      (SatisfiesMetaConj R R' V J q.antecedents → SatisfiesMetaConj R R' V J q.consequents) := rfl

/-- Admissible validity $\Vdash_{\mathrm{Clop}}$ of a quasi-inequality on a topological space with
two relations. -/
def AdmissiblyValidQuasi [TopologicalSpace X] (R R' : SetRel X X) (q : QuasiInequality P N) :
    Prop :=
  ∀ (V : AdmissibleValuation X P) (J : NominalValuation X N),
    SatisfiesQuasi R R' V.toArbitrary J q
lemma admissiblyValidQuasi_def [TopologicalSpace X] (R R' : SetRel X X)
    (q : QuasiInequality P N) :
    AdmissiblyValidQuasi R R' q =
      ∀ (V : AdmissibleValuation X P) (J : NominalValuation X N),
        SatisfiesQuasi R R' V.toArbitrary J q := rfl

/-- Arbitrary validity $\Vdash_P$ of a quasi-inequality on a frame with two relations. -/
def ArbitrarilyValidQuasi (R R' : SetRel X X) (q : QuasiInequality P N) : Prop :=
  ∀ (V : ArbitraryValuation X P) (J : NominalValuation X N), SatisfiesQuasi R R' V J q
lemma arbitrarilyValidQuasi_def (R R' : SetRel X X) (q : QuasiInequality P N) :
    ArbitrarilyValidQuasi R R' q =
      ∀ (V : ArbitraryValuation X P) (J : NominalValuation X N), SatisfiesQuasi R R' V J q := rfl

/-- Purity invariance for `SatisfiesQuasi`. -/
theorem satisfiesQuasi_congr_of_isPure (R R' : SetRel X X) (V₁ V₂ : ArbitraryValuation X P)
    (J : NominalValuation X N) {q : QuasiInequality P N} (hq : q.IsPure) :
    SatisfiesQuasi R R' V₁ J q ↔ SatisfiesQuasi R R' V₂ J q := by
  rcases hq with ⟨hants, hcons⟩
  exact imp_congr
    (forall₂_congr fun _ h ↦ satisfiesIneq_congr_of_isPure R R' V₁ V₂ J (hants _ h))
    (forall₂_congr fun _ h ↦ satisfiesIneq_congr_of_isPure R R' V₁ V₂ J (hcons _ h))

end Semantics

/-! ## Section 4: First-Order Correspondence Language and Standard Translation -/

section FirstOrderTranslation

/-- Birelational first-order correspondence language $\mathcal{L}_{\mathrm{FO}}(P, N)$ with
constant symbols indexed by $N$ (for nominals), unary relation symbols indexed by $P$ (for
propositional variables), and two binary relation symbols (`Bool.false` for $R$, `Bool.true` for
$R'$). -/
def birelLanguage (P : Type u) (N : Type v) : FirstOrder.Language.{v, max u 0} where
  Functions | 0 => N | _ + 1 => PEmpty.{v + 1}
  Relations | 1 => P | 2 => ULift.{u} Bool | _ => PEmpty.{u + 1}

lemma birelLanguage_def (P : Type u) (N : Type v) :
    birelLanguage P N =
      { Functions := fun | 0 => N | _ + 1 => PEmpty.{v + 1}
        Relations := fun | 1 => P | 2 => ULift.{u} Bool | _ => PEmpty.{u + 1} } := rfl

@[simp, grind =] theorem birelLanguage_constants (P : Type u) (N : Type v) :
    (birelLanguage P N).Constants = N := rfl
@[simp, grind =] theorem birelLanguage_relations_one (P : Type u) (N : Type v) :
    (birelLanguage P N).Relations 1 = P := rfl
@[simp, grind =] theorem birelLanguage_relations_two (P : Type u) (N : Type v) :
    (birelLanguage P N).Relations 2 = ULift.{u} Bool := rfl

/-- Pure nominal-only frame correspondence language `birelLanguage PEmpty N`. -/
abbrev birelFrameLanguage (N : Type v) : FirstOrder.Language.{v, 0} := birelLanguage PEmpty N
/-- Constant symbol for nominal $\nomi \in N$ in `birelLanguage P N`. -/
abbrev birelNomConst {P : Type u} {N : Type v} (i : N) : (birelLanguage P N).Constants := i
/-- Unary relation symbol $P_p$ in `birelLanguage P N` for propositional variable $p \in P$. -/
abbrev birelPropRel {P : Type u} {N : Type v} (p : P) : (birelLanguage P N).Relations 1 := p
/-- Binary relation symbol $R$ (`Bool.false`) in `birelLanguage P N`. -/
abbrev birelSubordRel (P : Type u) (N : Type v) : (birelLanguage P N).Relations 2 := ⟨Bool.false⟩
/-- Binary relation symbol $R'$ (`Bool.true`) in `birelLanguage P N`. -/
abbrev birelModalRel (P : Type u) (N : Type v) : (birelLanguage P N).Relations 2 := ⟨Bool.true⟩

section StructureCorrespondence

variable {X : Type w} {P : Type u} {N : Type v}

/-- Canonical first-order `(birelLanguage P N)`-structure on $X$ associated to relations
$R, R' : \mathrm{SetRel}\,X\,X$, propositional valuation $V : P \to \mathrm{Set}\,X$, and nominal
valuation $J : N \to X$. -/
@[instance_reducible]
def toBirelStructure (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) : (birelLanguage P N).Structure X where
  funMap := fun {n} f _ ↦ match n, f with | 0, i => J i | _ + 1, f => f.elim
  RelMap := fun {n} r xs ↦ match n, r with
    | 1, p => xs 0 ∈ V p | 2, ⟨false⟩ => (xs 0, xs 1) ∈ R
    | 2, ⟨true⟩ => (xs 0, xs 1) ∈ R' | 0, r => r.elim | _ + 3, r => r.elim

lemma toBirelStructure_def (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) :
    toBirelStructure R R' V J =
      { funMap := fun {n} f _ ↦ match n, f with | 0, i => J i | _ + 1, f => f.elim
        RelMap := fun {n} r xs ↦ match n, r with
          | 1, p => xs 0 ∈ V p | 2, ⟨false⟩ => (xs 0, xs 1) ∈ R
          | 2, ⟨true⟩ => (xs 0, xs 1) ∈ R' | 0, r => r.elim | _ + 3, r => r.elim } := rfl

@[simp] theorem toBirelStructure_funMap_zero (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (i : (birelLanguage P N).Constants) (xs : Fin 0 → X) :
    @Structure.funMap (birelLanguage P N) X (toBirelStructure R R' V J) 0 i xs = J i := rfl
@[simp] theorem toBirelStructure_relMap_one (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (p : P) (xs : Fin 1 → X) :
    @Structure.RelMap (birelLanguage P N) X (toBirelStructure R R' V J) 1
        (birelPropRel p) xs ↔ xs 0 ∈ V p := Iff.rfl
@[simp] theorem toBirelStructure_relMap_subord (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (xs : Fin 2 → X) :
    @Structure.RelMap (birelLanguage P N) X (toBirelStructure R R' V J) 2
        (birelSubordRel P N) xs ↔ (xs 0, xs 1) ∈ R := Iff.rfl
@[simp] theorem toBirelStructure_relMap_modal (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (xs : Fin 2 → X) :
    @Structure.RelMap (birelLanguage P N) X (toBirelStructure R R' V J) 2
        (birelModalRel P N) xs ↔ (xs 0, xs 1) ∈ R' := Iff.rfl

end StructureCorrespondence

/-- Standard translation $\mathrm{ST}_x(\varphi)$ of a hybrid modal subordination formula into a
first-order formula of `birelLanguage P N` with free variable `x : α`. -/
def standardTranslationFormula {P : Type u} {N : Type v} :
    ∀ {α : Type*}, α → HybridFormula P N → (birelLanguage P N).Formula α
  | _, x, .var p => (birelPropRel p).formula₁ (.var x)
  | _, x, .nom i => (Term.var x).equal (Constants.term (birelNomConst i))
  | _, _, .bot => ⊥ | _, _, .top => ⊤
  | _, x, .neg φ => ∼(standardTranslationFormula x φ)
  | _, x, .and φ ψ => standardTranslationFormula x φ ⊓ standardTranslationFormula x ψ
  | _, x, .or φ ψ => standardTranslationFormula x φ ⊔ standardTranslationFormula x ψ
  | _, x, .imp φ ψ => (standardTranslationFormula x φ).imp (standardTranslationFormula x ψ)
  | _, x, .box φ =>
    (toBoundedFormula1 (((birelModalRel P N).formula₂ (.var (.inl x)) (.var (.inr ()))).imp
      (standardTranslationFormula (.inr ()) φ))).all
  | _, x, .dia φ =>
    (toBoundedFormula1 ((birelModalRel P N).formula₂ (.var (.inl x)) (.var (.inr ())) ⊓
      standardTranslationFormula (.inr ()) φ)).ex
  | _, x, .dotDia φ =>
    (toBoundedFormula1 ((birelSubordRel P N).formula₂ (.var (.inr ())) (.var (.inl x)) ⊓
      standardTranslationFormula (.inr ()) φ)).ex
  | _, x, .dotBox φ =>
    (toBoundedFormula1 (((birelSubordRel P N).formula₂ (.var (.inr ())) (.var (.inl x))).imp
      (standardTranslationFormula (.inr ()) φ))).all
  | _, x, .blackBox φ =>
    (toBoundedFormula1 (((birelModalRel P N).formula₂ (.var (.inr ())) (.var (.inl x))).imp
      (standardTranslationFormula (.inr ()) φ))).all
  | _, x, .blackDia φ =>
    (toBoundedFormula1 ((birelModalRel P N).formula₂ (.var (.inr ())) (.var (.inl x)) ⊓
      standardTranslationFormula (.inr ()) φ)).ex
  | _, x, .blackDotBox φ =>
    (toBoundedFormula1 (((birelSubordRel P N).formula₂ (.var (.inl x)) (.var (.inr ()))).imp
      (standardTranslationFormula (.inr ()) φ))).all
  | _, x, .blackDotDia φ =>
    (toBoundedFormula1 ((birelSubordRel P N).formula₂ (.var (.inl x)) (.var (.inr ())) ⊓
      standardTranslationFormula (.inr ()) φ)).ex

@[simp, grind =] theorem standardTranslationFormula_var {P : Type u} {N : Type v} {α : Type*}
    (x : α) (p : P) : standardTranslationFormula x (HybridFormula.var p : HybridFormula P N) =
      (birelPropRel p).formula₁ (.var x) := rfl
@[simp, grind =] theorem standardTranslationFormula_nom {P : Type u} {N : Type v} {α : Type*}
    (x : α) (i : N) : standardTranslationFormula x (HybridFormula.nom i : HybridFormula P N) =
      (Term.var x).equal (Constants.term (birelNomConst i)) := rfl
@[simp, grind =] theorem standardTranslationFormula_bot {P : Type u} {N : Type v} {α : Type*}
    (x : α) : standardTranslationFormula x (HybridFormula.bot : HybridFormula P N) = ⊥ := rfl
@[simp, grind =] theorem standardTranslationFormula_top {P : Type u} {N : Type v} {α : Type*}
    (x : α) : standardTranslationFormula x (HybridFormula.top : HybridFormula P N) = ⊤ := rfl
@[simp, grind =] theorem standardTranslationFormula_neg {P : Type u} {N : Type v} {α : Type*}
    (x : α) (φ : HybridFormula P N) :
    standardTranslationFormula x φ.neg = ∼(standardTranslationFormula x φ) := rfl
@[simp, grind =] theorem standardTranslationFormula_and {P : Type u} {N : Type v} {α : Type*}
    (x : α) (φ ψ : HybridFormula P N) : standardTranslationFormula x (φ.and ψ) =
      standardTranslationFormula x φ ⊓ standardTranslationFormula x ψ := rfl
@[simp, grind =] theorem standardTranslationFormula_or {P : Type u} {N : Type v} {α : Type*}
    (x : α) (φ ψ : HybridFormula P N) : standardTranslationFormula x (φ.or ψ) =
      standardTranslationFormula x φ ⊔ standardTranslationFormula x ψ := rfl
@[simp, grind =] theorem standardTranslationFormula_imp {P : Type u} {N : Type v} {α : Type*}
    (x : α) (φ ψ : HybridFormula P N) : standardTranslationFormula x (φ.imp ψ) =
      (standardTranslationFormula x φ).imp (standardTranslationFormula x ψ) := rfl

/-- Standard translation of an inequality $\varphi \triangleleft \psi$ as a first-order sentence:
$\mathrm{ST}(\varphi \le \psi) = \forall x\, (\mathrm{ST}_x(\varphi) \to \mathrm{ST}_x(\psi))$ and
$\mathrm{ST}(\varphi \prec \psi) = \forall x\, (\mathrm{ST}_x(\diamdot \varphi) \to
\mathrm{ST}_x(\psi))$. -/
def standardTranslationIneq {P : Type u} {N : Type v} (ineq : Inequality P N) :
    (birelLanguage P N).Sentence :=
  match ineq.rel with
  | .le =>
    (toBoundedFormula1 ((standardTranslationFormula (.inr ()) ineq.lhs).imp
      (standardTranslationFormula (.inr ()) ineq.rhs))).all
  | .subord =>
    (toBoundedFormula1 ((standardTranslationFormula (.inr ()) ineq.lhs.dotDia).imp
      (standardTranslationFormula (.inr ()) ineq.rhs))).all

lemma standardTranslationIneq_def {P : Type u} {N : Type v} (ineq : Inequality P N) :
    standardTranslationIneq ineq = match ineq.rel with
      | .le =>
        (toBoundedFormula1 ((standardTranslationFormula (.inr ()) ineq.lhs).imp
          (standardTranslationFormula (.inr ()) ineq.rhs))).all
      | .subord =>
        (toBoundedFormula1 ((standardTranslationFormula (.inr ()) ineq.lhs.dotDia).imp
          (standardTranslationFormula (.inr ()) ineq.rhs))).all := rfl

@[simp] theorem standardTranslationIneq_subord_eq_dotDia {P : Type u} {N : Type v}
    (φ ψ : HybridFormula P N) :
    standardTranslationIneq (.subordIneq φ ψ) =
      standardTranslationIneq (.leIneq (.dotDia φ) ψ) := rfl

/-- Standard translation of a meta-conjunction of inequalities into a first-order sentence. -/
def standardTranslationMetaConj {P : Type u} {N : Type v} :
    MetaConjIneq P N → (birelLanguage P N).Sentence
  | [] => ⊤ | ineq :: tl => standardTranslationIneq ineq ⊓ standardTranslationMetaConj tl

lemma standardTranslationMetaConj_def {P : Type u} {N : Type v} (L : MetaConjIneq P N) :
    standardTranslationMetaConj L = match L with
      | [] => ⊤ | ineq :: tl => standardTranslationIneq ineq ⊓ standardTranslationMetaConj tl := by
  cases L <;> rfl

@[simp, grind =] theorem standardTranslationMetaConj_nil (P : Type u) (N : Type v) :
    standardTranslationMetaConj ([] : MetaConjIneq P N) = ⊤ := rfl
@[simp, grind =] theorem standardTranslationMetaConj_cons {P : Type u} {N : Type v}
    (ineq : Inequality P N) (tl : MetaConjIneq P N) :
    standardTranslationMetaConj (ineq :: tl) =
      standardTranslationIneq ineq ⊓ standardTranslationMetaConj tl := rfl

/-- Standard translation of a quasi-inequality as a first-order sentence. -/
def standardTranslationQuasi {P : Type u} {N : Type v} (q : QuasiInequality P N) :
    (birelLanguage P N).Sentence :=
  (standardTranslationMetaConj q.antecedents).imp (standardTranslationMetaConj q.consequents)

lemma standardTranslationQuasi_def {P : Type u} {N : Type v} (q : QuasiInequality P N) :
    standardTranslationQuasi q =
      (standardTranslationMetaConj q.antecedents).imp
        (standardTranslationMetaConj q.consequents) := rfl

section Adequacy

variable {X : Type w} {P : Type u} {N : Type v}

private lemma realize_all_birel (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) {α : Type*} (v : α → X) (b : Bool) (a c : α ⊕ Unit)
    (ψ : HybridFormula P N)
    (ih : ∀ y : X,
      @Formula.Realize (birelLanguage P N) X (toBirelStructure R R' V J) (α ⊕ Unit)
        (standardTranslationFormula (.inr ()) ψ) (Sum.elim v fun _ : Unit ↦ y) ↔
        ψ.Satisfies R R' V J y) :
    @Formula.Realize (birelLanguage P N) X (toBirelStructure R R' V J) α
      (toBoundedFormula1
        ((Relations.formula₂ (L := birelLanguage P N) ⟨b⟩ (.var a) (.var c)).imp
          (standardTranslationFormula (.inr ()) ψ))).all v ↔
      ∀ y : X,
        (Sum.elim v (fun _ : Unit ↦ y) a, Sum.elim v (fun _ : Unit ↦ y) c) ∈
          (if b then R' else R) → ψ.Satisfies R R' V J y := by
  let _ : (birelLanguage P N).Structure X := toBirelStructure R R' V J
  cases b
  · simp only [realize_all_toBoundedFormula1, Formula.realize_imp, Bool.false_eq_true, ↓reduceIte]
    exact forall_congr' fun y ↦ imp_congr_right fun _ ↦ ih y
  · simp only [realize_all_toBoundedFormula1, Formula.realize_imp, ↓reduceIte]
    exact forall_congr' fun y ↦ imp_congr_right fun _ ↦ ih y

private lemma realize_ex_birel (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) {α : Type*} (v : α → X) (b : Bool) (a c : α ⊕ Unit)
    (ψ : HybridFormula P N)
    (ih : ∀ y : X,
      @Formula.Realize (birelLanguage P N) X (toBirelStructure R R' V J) (α ⊕ Unit)
        (standardTranslationFormula (.inr ()) ψ) (Sum.elim v fun _ : Unit ↦ y) ↔
        ψ.Satisfies R R' V J y) :
    @Formula.Realize (birelLanguage P N) X (toBirelStructure R R' V J) α
      (toBoundedFormula1
        (Relations.formula₂ (L := birelLanguage P N) ⟨b⟩ (.var a) (.var c) ⊓
          standardTranslationFormula (.inr ()) ψ)).ex v ↔
      ∃ y : X,
        (Sum.elim v (fun _ : Unit ↦ y) a, Sum.elim v (fun _ : Unit ↦ y) c) ∈
          (if b then R' else R) ∧ ψ.Satisfies R R' V J y := by
  let _ : (birelLanguage P N).Structure X := toBirelStructure R R' V J
  cases b
  · simp only [realize_ex_toBoundedFormula1, Formula.realize_inf, Bool.false_eq_true, ↓reduceIte]
    exact exists_congr fun y ↦ and_congr_right fun _ ↦ ih y
  · simp only [realize_ex_toBoundedFormula1, Formula.realize_inf, ↓reduceIte]
    exact exists_congr fun y ↦ and_congr_right fun _ ↦ ih y

/-- Adequacy of `standardTranslationFormula` at any free-variable assignment $v : \alpha \to X$:
$\mathbf{S}_{R,R',V,J} \models \mathrm{ST}_x(\varphi)[v] \iff (X, R, R'), V, J, v(x) \Vdash
\varphi$. -/
@[simp]
theorem realize_standardTranslationFormula_iff (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) {α : Type*} (φ : HybridFormula P N) (x : α) (v : α → X) :
    @Formula.Realize (birelLanguage P N) X (toBirelStructure R R' V J) α
        (standardTranslationFormula x φ) v ↔
      φ.Satisfies R R' V J (v x) := by
  let _ : (birelLanguage P N).Structure X := toBirelStructure R R' V J
  induction φ generalizing α with
  | var _ | bot | top => simp
  | nom _ =>
    simp only [standardTranslationFormula_nom, HybridFormula.Satisfies, Formula.realize_equal,
      Term.realize_var, Term.realize_constants]
    rfl
  | neg _ ih => simp [ih x v]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁ x v, ih₂ x v]
  | box ψ ih =>
    exact realize_all_birel R R' V J v true (.inl x) (.inr ()) ψ fun y ↦
      ih (.inr ()) (Sum.elim v fun _ ↦ y)
  | dia ψ ih =>
    exact realize_ex_birel R R' V J v true (.inl x) (.inr ()) ψ fun y ↦
      ih (.inr ()) (Sum.elim v fun _ ↦ y)
  | dotDia ψ ih =>
    exact realize_ex_birel R R' V J v false (.inr ()) (.inl x) ψ fun y ↦
      ih (.inr ()) (Sum.elim v fun _ ↦ y)
  | dotBox ψ ih =>
    exact realize_all_birel R R' V J v false (.inr ()) (.inl x) ψ fun y ↦
      ih (.inr ()) (Sum.elim v fun _ ↦ y)
  | blackBox ψ ih =>
    exact realize_all_birel R R' V J v true (.inr ()) (.inl x) ψ fun y ↦
      ih (.inr ()) (Sum.elim v fun _ ↦ y)
  | blackDia ψ ih =>
    exact realize_ex_birel R R' V J v true (.inr ()) (.inl x) ψ fun y ↦
      ih (.inr ()) (Sum.elim v fun _ ↦ y)
  | blackDotBox ψ ih =>
    exact realize_all_birel R R' V J v false (.inl x) (.inr ()) ψ fun y ↦
      ih (.inr ()) (Sum.elim v fun _ ↦ y)
  | blackDotDia ψ ih =>
    exact realize_ex_birel R R' V J v false (.inl x) (.inr ()) ψ fun y ↦
      ih (.inr ()) (Sum.elim v fun _ ↦ y)

/-- Adequacy of `standardTranslationFormula` at any world $w$ and assignment $v$ with $v(x) = w$.
-/
theorem satisfies_iff_realize_standardTranslationFormula (R R' : SetRel X X)
    (V : ArbitraryValuation X P) (J : NominalValuation X N) {α : Type*} (φ : HybridFormula P N)
    (x : α) (v : α → X) {w : X} (hx : v x = w) :
    φ.Satisfies R R' V J w ↔
      @Formula.Realize (birelLanguage P N) X (toBirelStructure R R' V J) α
        (standardTranslationFormula x φ) v := by
  rw [← hx, realize_standardTranslationFormula_iff]

/-- Single-variable adequacy of `standardTranslationFormula` over `Unit`. -/
theorem satisfies_iff_realize_standardTranslationFormula_unit (R R' : SetRel X X)
    (V : ArbitraryValuation X P) (J : NominalValuation X N) (w : X) (φ : HybridFormula P N) :
    φ.Satisfies R R' V J w ↔
      @Formula.Realize (birelLanguage P N) X (toBirelStructure R R' V J) Unit
        (standardTranslationFormula () φ) (fun _ ↦ w) :=
  (realize_standardTranslationFormula_iff R R' V J φ () (fun _ ↦ w)).symm

/-- Adequacy of `standardTranslationIneq`: an inequality holds under $(R, R', V, J)$ if and only if
its first-order standard translation holds in `toBirelStructure R R' V J`. -/
theorem satisfiesIneq_iff_realize_standardTranslationIneq (R R' : SetRel X X)
    (V : ArbitraryValuation X P) (J : NominalValuation X N) (ineq : Inequality P N) :
    SatisfiesIneq R R' V J ineq ↔
      @Sentence.Realize (birelLanguage P N) X (toBirelStructure R R' V J)
        (standardTranslationIneq ineq) := by
  let _ : (birelLanguage P N).Structure X := toBirelStructure R R' V J
  have aux (φ ψ : HybridFormula P N) :
      SatisfiesIneq R R' V J (.leIneq φ ψ) ↔
        @Sentence.Realize (birelLanguage P N) X (toBirelStructure R R' V J)
          (standardTranslationIneq (.leIneq φ ψ)) := by
    rw [Sentence.Realize, standardTranslationIneq, realize_all_toBoundedFormula1]
    dsimp only
    refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
    · rw [Formula.realize_imp,
        realize_standardTranslationFormula_iff R R' V J φ (Sum.inr ()) _,
        realize_standardTranslationFormula_iff R R' V J ψ (Sum.inr ()) _, Sum.elim_inr]
      exact fun hx ↦ h hx
    · have hx := h x
      rw [Formula.realize_imp,
        realize_standardTranslationFormula_iff R R' V J φ (Sum.inr ()) _,
        realize_standardTranslationFormula_iff R R' V J ψ (Sum.inr ()) _, Sum.elim_inr] at hx
      exact hx
  rcases ineq with ⟨lhs, _ | _, rhs⟩
  · exact aux lhs rhs
  · rw [satisfiesIneq_subord_iff_dotDia, standardTranslationIneq_subord_eq_dotDia]
    exact aux lhs.dotDia rhs

/-- Adequacy of `standardTranslationMetaConj` for meta-conjunctions of inequalities. -/
theorem satisfiesMetaConj_iff_realize_standardTranslationMetaConj (R R' : SetRel X X)
    (V : ArbitraryValuation X P) (J : NominalValuation X N) (L : MetaConjIneq P N) :
    SatisfiesMetaConj R R' V J L ↔
      @Sentence.Realize (birelLanguage P N) X (toBirelStructure R R' V J)
        (standardTranslationMetaConj L) := by
  let _ : (birelLanguage P N).Structure X := toBirelStructure R R' V J
  induction L with
  | nil => simp
  | cons ineq tl ih =>
    simp only [SatisfiesMetaConj, List.mem_cons, forall_eq_or_imp, standardTranslationMetaConj_cons,
      Sentence.realize_inf]
    exact and_congr (satisfiesIneq_iff_realize_standardTranslationIneq R R' V J ineq) ih

/-- Adequacy of `standardTranslationQuasi` for quasi-inequalities. -/
theorem satisfiesQuasi_iff_realize_standardTranslationQuasi (R R' : SetRel X X)
    (V : ArbitraryValuation X P) (J : NominalValuation X N) (q : QuasiInequality P N) :
    SatisfiesQuasi R R' V J q ↔
      @Sentence.Realize (birelLanguage P N) X (toBirelStructure R R' V J)
        (standardTranslationQuasi q) := by
  let _ : (birelLanguage P N).Structure X := toBirelStructure R R' V J
  simp only [SatisfiesQuasi, standardTranslationQuasi, Sentence.realize_imp]
  exact imp_congr
    (satisfiesMetaConj_iff_realize_standardTranslationMetaConj R R' V J q.antecedents)
    (satisfiesMetaConj_iff_realize_standardTranslationMetaConj R R' V J q.consequents)

/-- Arbitrary validity of a pure quasi-inequality coincides with frame satisfaction of its
first-order standard translation across all nominal valuations. -/
theorem arbitrarilyValidQuasi_iff_pure_realize (R R' : SetRel X X) {q : QuasiInequality P N}
    (hq : q.IsPure) :
    ArbitrarilyValidQuasi R R' q ↔
      ∀ J : NominalValuation X N,
        @Sentence.Realize (birelLanguage P N) X (toBirelStructure R R' (fun _ ↦ ∅) J)
          (standardTranslationQuasi q) :=
  ⟨fun h J ↦ (satisfiesQuasi_iff_realize_standardTranslationQuasi R R' (fun _ ↦ ∅) J q).mp
      (h (fun _ ↦ ∅) J),
    fun h V J ↦ (satisfiesQuasi_congr_of_isPure R R' V (fun _ ↦ ∅) J hq).mpr
      ((satisfiesQuasi_iff_realize_standardTranslationQuasi R R' (fun _ ↦ ∅) J q).mpr (h J))⟩

/-- Admissible validity of a pure quasi-inequality coincides with frame satisfaction of its
first-order standard translation across all nominal valuations. -/
theorem admissiblyValidQuasi_iff_pure_realize [TopologicalSpace X] (R R' : SetRel X X)
    {q : QuasiInequality P N} (hq : q.IsPure) :
    AdmissiblyValidQuasi R R' q ↔
      ∀ J : NominalValuation X N,
        @Sentence.Realize (birelLanguage P N) X (toBirelStructure R R' (fun _ ↦ ∅) J)
          (standardTranslationQuasi q) := by
  refine ⟨fun h J ↦ ?_, fun h V J ↦ ?_⟩
  · let V0 : AdmissibleValuation X P := fun _ ↦ ⊥
    have hV0 : V0.toArbitrary = (fun _ ↦ (∅ : Set X)) := rfl
    exact (satisfiesQuasi_iff_realize_standardTranslationQuasi R R' (fun _ ↦ ∅) J q).mp
      (by simpa only [hV0] using h V0 J)
  · exact (satisfiesQuasi_congr_of_isPure R R' V.toArbitrary (fun _ ↦ ∅) J hq).mpr
      ((satisfiesQuasi_iff_realize_standardTranslationQuasi R R' (fun _ ↦ ∅) J q).mpr (h J))

/-- Admissible validity and arbitrary validity coincide for every pure quasi-inequality. -/
theorem admissiblyValidQuasi_iff_arbitrarilyValidQuasi_of_isPure [TopologicalSpace X]
    (R R' : SetRel X X) {q : QuasiInequality P N} (hq : q.IsPure) :
    AdmissiblyValidQuasi R R' q ↔ ArbitrarilyValidQuasi R R' q :=
  (admissiblyValidQuasi_iff_pure_realize R R' hq).trans
    (arbitrarilyValidQuasi_iff_pure_realize R R' hq).symm

end Adequacy

end FirstOrderTranslation

end Papers.arxiv_2206_05509.ModalSubord
