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

public import Papers.arxiv_2206_05509.AlbaSoundness
public import Papers.arxiv_2206_05509.InductiveQuasi

/-!
# $\Pi_2$-Statements, Inductive Classes, $\mathsf{ALBA}^{\Pi_2}$, and Soundness

Formalizes Part II Sections 11–14 of Zhiguang Zhao, *Correspondence and Canonicity Theory of
Quasi-Inequalities and $\Pi_2$-Statements in Modal Subordination Algebras* (`arXiv:2206.05509v1`,
`Modal_Subord_Algebra.tex`, lines 1964–2204) under standard Lean
axioms:

- **Section 11**: $\exists$-statements (`ExistsStatement`),
  $\Pi_2$-statements (`Pi2Statement`), recursive arbitrary and admissible semantics
  (`SatisfiesExistsArb`, `SatisfiesExistsAdm`, `SatisfiesPi2Arb`, `SatisfiesPi2Adm`,
  `ArbitrarilyValidPi2`, `AdmissiblyValidPi2`), and permutation invariance.
- **Section 13**: First Half Stage 1 (`ExistsStage1Step`,
  `ExistsStage1Reduces`), First Half Stage 2 (`ExistsNonAckStep`, `ExistsStage2Trace`), First Half
  and full executions (`Pi2FirstHalfExecution`, `Pi2AlbaExecution`), and topological correctness.
- **Section 12**: First-round good $\exists$-statements
  (`ExistsStatement.IsFirstRoundGood`), inductive $\Pi_2$-statements (`Pi2Statement.IsInductive`,
  `Pi2Statement.IsInductiveAny`), restricted receiving and solvable inequalities
  (`Inequality.IsRestrictedReceivingOn`, `NonCriticalIsSkeleton`,
  `Inequality.IsRestrictedSolvableLeftOn`, `Inequality.IsRestrictedSolvableRightOn`,
  `Inequality.IsRestrictedSolvableOn`), restricted first-round good $\exists$-statements
  (`ExistsStatement.IsRestrictedFirstRoundGood`), restricted inductive $\Pi_2$-statements
  (`Pi2Statement.IsRestrictedInductive`, `Pi2Statement.IsRestrictedInductiveAny`), and non-vacuity
  witnesses on $a \prec b \Rightarrow \exists c\,(a \prec c \mathbin{\&} c \prec b)$.
- **Section 14**: Arbitrary-valuation soundness of
  $\mathsf{ALBA}^{\Pi_2}$ (`pi2Alba_soundness`, `pi2Alba_soundness_albaOutputFO`) and
  admissible-valuation soundness of all non-Ackermann First Half rules.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_05509.ModalSubord

open FirstOrder FirstOrder.Language

universe u v w

/-! ## Section 11: Syntax and Semantics of $\exists$-Statements and $\Pi_2$-Statements -/

section SyntaxAndSemantics

variable {X : Type w} {P : Type u} {N : Type v}

/-- An existentially quantified meta-conjunction
$\exists \vec{q}(\overline{\gamma} \triangleleft \overline{\delta})$. -/
@[ext]
structure ExistsStatement (P : Type u) (N : Type v) : Type (max u v) where
  /-- List of existentially quantified propositional variables $\vec{q}$. -/
  qVars : List P
  /-- Body meta-conjunction $\overline{\gamma} \triangleleft \overline{\delta}$. -/
  body : MetaConjIneq P N

namespace ExistsStatement

/-- Default trivial $\exists$-statement with empty quantifier prefix and empty body. -/
instance instInhabited (P : Type u) (N : Type v) : Inhabited (ExistsStatement P N) := ⟨⟨[], []⟩⟩
/-- `ExistsStatement P N` is nontrivial (`⟨[], []⟩ ≠ ⟨[], [default]⟩`). -/
instance instNontrivial (P : Type u) (N : Type v) : Nontrivial (ExistsStatement P N) :=
  ⟨⟨⟨[], []⟩, ⟨[], [default]⟩, by intro h; cases congrArg body h⟩⟩

/-- Every inequality in the body of `es` uses $\le$. -/
def AllLe (es : ExistsStatement P N) : Prop := System.AllLe es.body
@[simp, grind =] theorem allLe_iff {es : ExistsStatement P N} :
    es.AllLe ↔ ∀ ineq ∈ es.body, ineq.rel = .le := Iff.rfl

/-- Absence of black connectives $\blacksquare, \Diamondblack, \boxdotb, \diamdotb$ in `es`. -/
def HasNoBlack (es : ExistsStatement P N) : Prop := ∀ ineq ∈ es.body, ineq.HasNoBlack
@[simp, grind =] theorem hasNoBlack_iff {es : ExistsStatement P N} :
    es.HasNoBlack ↔ ∀ ineq ∈ es.body, ineq.HasNoBlack := Iff.rfl

/-- Absence of nominals in the body of `es`. -/
def HasNoNominals (es : ExistsStatement P N) : Prop := ∀ ineq ∈ es.body, ineq.HasNoNominals
@[simp, grind =] theorem hasNoNominals_iff {es : ExistsStatement P N} :
    es.HasNoNominals ↔ ∀ ineq ∈ es.body, ineq.HasNoNominals := Iff.rfl

/-- Absence of non-black dotted connectives $\diamdot, \boxdot$ in the body of `es`. -/
def HasNoDotted (es : ExistsStatement P N) : Prop := ∀ ineq ∈ es.body, ineq.HasNoDotted
@[simp, grind =] theorem hasNoDotted_iff {es : ExistsStatement P N} :
    es.HasNoDotted ↔ ∀ ineq ∈ es.body, ineq.HasNoDotted := Iff.rfl

/-- Syntactic topological correctness of the body system of `es`. -/
def IsTopologicallyCorrect (es : ExistsStatement P N) : Prop :=
  System.IsTopologicallyCorrect es.body
@[simp, grind =] theorem isTopologicallyCorrect_iff {es : ExistsStatement P N} :
    es.IsTopologicallyCorrect ↔ System.IsTopologicallyCorrect es.body := Iff.rfl

/-- Finite set of propositional variables occurring in the body of `es`. -/
noncomputable def propVars (es : ExistsStatement P N) : Finset P := systemPropVars es.body
@[simp, grind =] theorem mem_propVars_iff {p : P} {es : ExistsStatement P N} :
    p ∈ es.propVars ↔ ∃ ineq ∈ es.body, p ∈ ineq.propVars := by simp [propVars]

/-- Finite set of free propositional variables of `es` (`systemPropVars es.body \ qVars`). -/
noncomputable def freePropVars (es : ExistsStatement P N) : Finset P := by
  classical exact systemPropVars es.body \ es.qVars.toFinset
@[simp, grind =] theorem mem_freePropVars_iff {p : P} {es : ExistsStatement P N} :
    p ∈ es.freePropVars ↔ (∃ ineq ∈ es.body, p ∈ ineq.propVars) ∧ p ∉ es.qVars := by
  classical simp [freePropVars]

end ExistsStatement

/-- A $\Pi_2$-statement $\overline{\varphi} \triangleleft \overline{\psi} \Rightarrow
\exists \vec{q}(\overline{\gamma} \triangleleft \overline{\delta})$. -/
@[ext]
structure Pi2Statement (P : Type u) (N : Type v) : Type (max u v) where
  /-- Antecedent meta-conjunction $\overline{\varphi} \triangleleft \overline{\psi}$. -/
  antecedents : MetaConjIneq P N
  /-- Existential consequent $\exists \vec{q}(\overline{\gamma} \triangleleft \overline{\delta})$.
  -/
  existsPart : ExistsStatement P N

namespace Pi2Statement

/-- Default trivial $\Pi_2$-statement with empty antecedents and trivial existential part. -/
instance instInhabited (P : Type u) (N : Type v) : Inhabited (Pi2Statement P N) := ⟨⟨[], default⟩⟩
/-- `Pi2Statement P N` is nontrivial (`⟨[], default⟩ ≠ ⟨[default], default⟩`). -/
instance instNontrivial (P : Type u) (N : Type v) : Nontrivial (Pi2Statement P N) :=
  ⟨⟨⟨[], default⟩, ⟨[default], default⟩, by intro h; cases congrArg antecedents h⟩⟩

/-- Absence of black connectives across both antecedents and existential consequent. -/
def HasNoBlack (stmt : Pi2Statement P N) : Prop :=
  (∀ ineq ∈ stmt.antecedents, ineq.HasNoBlack) ∧ stmt.existsPart.HasNoBlack
@[simp, grind =] theorem hasNoBlack_iff {stmt : Pi2Statement P N} :
    stmt.HasNoBlack ↔
      (∀ ineq ∈ stmt.antecedents, ineq.HasNoBlack) ∧
        (∀ ineq ∈ stmt.existsPart.body, ineq.HasNoBlack) := Iff.rfl

/-- Absence of nominals across both antecedents and existential consequent. -/
def HasNoNominals (stmt : Pi2Statement P N) : Prop :=
  (∀ ineq ∈ stmt.antecedents, ineq.HasNoNominals) ∧ stmt.existsPart.HasNoNominals
@[simp, grind =] theorem hasNoNominals_iff {stmt : Pi2Statement P N} :
    stmt.HasNoNominals ↔
      (∀ ineq ∈ stmt.antecedents, ineq.HasNoNominals) ∧
        (∀ ineq ∈ stmt.existsPart.body, ineq.HasNoNominals) := Iff.rfl

/-- Absence of non-black dotted connectives across both antecedents and existential consequent. -/
def HasNoDotted (stmt : Pi2Statement P N) : Prop :=
  (∀ ineq ∈ stmt.antecedents, ineq.HasNoDotted) ∧ stmt.existsPart.HasNoDotted
@[simp, grind =] theorem hasNoDotted_iff {stmt : Pi2Statement P N} :
    stmt.HasNoDotted ↔
      (∀ ineq ∈ stmt.antecedents, ineq.HasNoDotted) ∧
        (∀ ineq ∈ stmt.existsPart.body, ineq.HasNoDotted) := Iff.rfl

/-- Free propositional variables of `stmt`: antecedent variables union free variables of
`stmt.existsPart`. -/
noncomputable def freePropVars (stmt : Pi2Statement P N) : Finset P := by
  classical exact systemPropVars stmt.antecedents ∪ stmt.existsPart.freePropVars
lemma freePropVars_def (stmt : Pi2Statement P N) :
    stmt.freePropVars =
      by classical exact systemPropVars stmt.antecedents ∪ stmt.existsPart.freePropVars := by rfl
@[simp, grind =] theorem mem_freePropVars_iff {p : P} {stmt : Pi2Statement P N} :
    p ∈ stmt.freePropVars ↔
      (∃ ineq ∈ stmt.antecedents, p ∈ ineq.propVars) ∨
        ((∃ ineq ∈ stmt.existsPart.body, p ∈ ineq.propVars) ∧ p ∉ stmt.existsPart.qVars) := by
  classical simp [freePropVars]

end Pi2Statement

/-- Arbitrary-valuation semantics of $\exists \vec{q}(\overline{\gamma} \triangleleft
\overline{\delta})$: each $\exists q$ ranges over $\mathcal{P}(X)$. -/
def SatisfiesExistsArb (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) : List P → MetaConjIneq P N → Prop
  | [], body => SatisfiesMetaConj R R' V J body
  | q :: qs, body => ∃ A : Set X, SatisfiesExistsArb R R' (updateProp V q A) J qs body

@[simp, grind =] theorem satisfiesExistsArb_nil (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (body : MetaConjIneq P N) :
    SatisfiesExistsArb R R' V J [] body ↔ SatisfiesMetaConj R R' V J body := Iff.rfl
@[simp, grind =] theorem satisfiesExistsArb_cons (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (q : P) (qs : List P) (body : MetaConjIneq P N) :
    SatisfiesExistsArb R R' V J (q :: qs) body ↔
      ∃ A : Set X, SatisfiesExistsArb R R' (updateProp V q A) J qs body := Iff.rfl

/-- Admissible-valuation semantics of $\exists \vec{q}(\overline{\gamma} \triangleleft
\overline{\delta})$ on a topological space $X$: each $\exists q$ ranges over $\mathrm{Clop}(X)$.
-/
def SatisfiesExistsAdm [TopologicalSpace X] (R R' : SetRel X X) (V : AdmissibleValuation X P)
    (J : NominalValuation X N) : List P → MetaConjIneq P N → Prop
  | [], body => SatisfiesMetaConj R R' V.toArbitrary J body
  | q :: qs, body =>
      ∃ A : TopologicalSpace.Clopens X,
        SatisfiesExistsAdm R R' (updateAdmissible V q A) J qs body

@[simp, grind =] theorem satisfiesExistsAdm_nil [TopologicalSpace X] (R R' : SetRel X X)
    (V : AdmissibleValuation X P) (J : NominalValuation X N) (body : MetaConjIneq P N) :
    SatisfiesExistsAdm R R' V J [] body ↔ SatisfiesMetaConj R R' V.toArbitrary J body := Iff.rfl
@[simp, grind =] theorem satisfiesExistsAdm_cons [TopologicalSpace X] (R R' : SetRel X X)
    (V : AdmissibleValuation X P) (J : NominalValuation X N) (q : P) (qs : List P)
    (body : MetaConjIneq P N) :
    SatisfiesExistsAdm R R' V J (q :: qs) body ↔
      ∃ A : TopologicalSpace.Clopens X,
        SatisfiesExistsAdm R R' (updateAdmissible V q A) J qs body := Iff.rfl

/-- Arbitrary-valuation satisfaction of a $\Pi_2$-statement under $(R, R', V, J)$. -/
def SatisfiesPi2Arb (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (stmt : Pi2Statement P N) : Prop :=
  SatisfiesMetaConj R R' V J stmt.antecedents →
    SatisfiesExistsArb R R' V J stmt.existsPart.qVars stmt.existsPart.body
@[simp, grind =] theorem satisfiesPi2Arb_iff (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (stmt : Pi2Statement P N) :
    SatisfiesPi2Arb R R' V J stmt ↔
      (SatisfiesMetaConj R R' V J stmt.antecedents →
        SatisfiesExistsArb R R' V J stmt.existsPart.qVars stmt.existsPart.body) := Iff.rfl

/-- Admissible-valuation satisfaction of a $\Pi_2$-statement under $(R, R', V, J)$. -/
def SatisfiesPi2Adm [TopologicalSpace X] (R R' : SetRel X X) (V : AdmissibleValuation X P)
    (J : NominalValuation X N) (stmt : Pi2Statement P N) : Prop :=
  SatisfiesMetaConj R R' V.toArbitrary J stmt.antecedents →
    SatisfiesExistsAdm R R' V J stmt.existsPart.qVars stmt.existsPart.body
@[simp, grind =] theorem satisfiesPi2Adm_iff [TopologicalSpace X] (R R' : SetRel X X)
    (V : AdmissibleValuation X P) (J : NominalValuation X N) (stmt : Pi2Statement P N) :
    SatisfiesPi2Adm R R' V J stmt ↔
      (SatisfiesMetaConj R R' V.toArbitrary J stmt.antecedents →
        SatisfiesExistsAdm R R' V J stmt.existsPart.qVars stmt.existsPart.body) := Iff.rfl

/-- Arbitrary validity $\Vdash_P$ of a $\Pi_2$-statement on a birelational frame $(X, R, R')$. -/
def ArbitrarilyValidPi2 (R R' : SetRel X X) (stmt : Pi2Statement P N) : Prop :=
  ∀ (V : ArbitraryValuation X P) (J : NominalValuation X N), SatisfiesPi2Arb R R' V J stmt
theorem arbitrarilyValidPi2_iff (R R' : SetRel X X) (stmt : Pi2Statement P N) :
    ArbitrarilyValidPi2 R R' stmt ↔
      ∀ (V : ArbitraryValuation X P) (J : NominalValuation X N),
        SatisfiesPi2Arb R R' V J stmt := Iff.rfl

/-- Admissible validity $\Vdash_{\mathrm{Clop}}$ of a $\Pi_2$-statement on a topological space
with two relations $(X, R, R')$. -/
def AdmissiblyValidPi2 [TopologicalSpace X] (R R' : SetRel X X) (stmt : Pi2Statement P N) :
    Prop :=
  ∀ (V : AdmissibleValuation X P) (J : NominalValuation X N), SatisfiesPi2Adm R R' V J stmt
theorem admissiblyValidPi2_iff [TopologicalSpace X] (R R' : SetRel X X)
    (stmt : Pi2Statement P N) :
    AdmissiblyValidPi2 R R' stmt ↔
      ∀ (V : AdmissibleValuation X P) (J : NominalValuation X N),
        SatisfiesPi2Adm R R' V J stmt := Iff.rfl

private lemma updateProp_comm (V : ArbitraryValuation X P) {p q : P} (h : p ≠ q) (A B : Set X) :
    updateProp (updateProp V p A) q B = updateProp (updateProp V q B) p A := by
  classical funext r; by_cases hrp : r = p
  · subst hrp; simp [h]
  · by_cases hrq : r = q
    · subst hrq; simp [Ne.symm h]
    · simp [hrp, hrq]

private lemma updateAdmissible_comm [TopologicalSpace X] (V : AdmissibleValuation X P)
    {p q : P} (h : p ≠ q) (A B : TopologicalSpace.Clopens X) :
    updateAdmissible (updateAdmissible V p A) q B =
      updateAdmissible (updateAdmissible V q B) p A := by
  classical funext r; by_cases hrp : r = p
  · subst hrp; simp [h]
  · by_cases hrq : r = q
    · subst hrq; simp [Ne.symm h]
    · simp [hrp, hrq]

/-- Permutation invariance of `SatisfiesExistsArb` on `qVars` (without requiring `Nodup`). -/
theorem satisfiesExistsArb_of_perm_qVars (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) {qs₁ qs₂ : List P} (hperm : List.Perm qs₁ qs₂)
    (body : MetaConjIneq P N) :
    SatisfiesExistsArb R R' V J qs₁ body ↔ SatisfiesExistsArb R R' V J qs₂ body := by
  induction hperm generalizing V with
  | nil => exact Iff.rfl
  | cons q _ ih => exact exists_congr fun A ↦ ih (updateProp V q A)
  | swap q₁ q₂ _ =>
    classical by_cases hq : q₁ = q₂
    · subst hq; exact Iff.rfl
    · exact ⟨fun ⟨A, B, h⟩ ↦ ⟨B, A, by rwa [updateProp_comm V hq]⟩,
        fun ⟨B, A, h⟩ ↦ ⟨A, B, by rwa [updateProp_comm V (Ne.symm hq)]⟩⟩
  | trans _ _ ih₁ ih₂ => exact (ih₁ V).trans (ih₂ V)

/-- Permutation invariance of `SatisfiesExistsAdm` on `qVars` (without requiring `Nodup`). -/
theorem satisfiesExistsAdm_of_perm_qVars [TopologicalSpace X] (R R' : SetRel X X)
    (V : AdmissibleValuation X P) (J : NominalValuation X N) {qs₁ qs₂ : List P}
    (hperm : List.Perm qs₁ qs₂) (body : MetaConjIneq P N) :
    SatisfiesExistsAdm R R' V J qs₁ body ↔ SatisfiesExistsAdm R R' V J qs₂ body := by
  induction hperm generalizing V with
  | nil => exact Iff.rfl
  | cons q _ ih => exact exists_congr fun A ↦ ih (updateAdmissible V q A)
  | swap q₁ q₂ _ =>
    classical by_cases hq : q₁ = q₂
    · subst hq; exact Iff.rfl
    · exact ⟨fun ⟨A, B, h⟩ ↦ ⟨B, A, by rwa [updateAdmissible_comm V hq]⟩,
        fun ⟨B, A, h⟩ ↦ ⟨A, B, by rwa [updateAdmissible_comm V (Ne.symm hq)]⟩⟩
  | trans _ _ ih₁ ih₂ => exact (ih₁ V).trans (ih₂ V)

/-- Congruence of `SatisfiesExistsArb` under arbitrary-valuation-equivalent bodies. -/
theorem satisfiesExistsArb_congr_body (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (qs : List P) {body₁ body₂ : MetaConjIneq P N}
    (h : ∀ V' : ArbitraryValuation X P,
      SatisfiesMetaConj R R' V' J body₁ ↔ SatisfiesMetaConj R R' V' J body₂) :
    SatisfiesExistsArb R R' V J qs body₁ ↔ SatisfiesExistsArb R R' V J qs body₂ := by
  induction qs generalizing V with
  | nil => exact h V
  | cons q _ ih => exact exists_congr fun A ↦ ih (updateProp V q A)

/-- Congruence of `SatisfiesExistsAdm` under admissible-valuation-equivalent bodies. -/
theorem satisfiesExistsAdm_congr_body [TopologicalSpace X] (R R' : SetRel X X)
    (V : AdmissibleValuation X P) (J : NominalValuation X N) (qs : List P)
    {body₁ body₂ : MetaConjIneq P N}
    (h : ∀ V' : AdmissibleValuation X P,
      SatisfiesMetaConj R R' V'.toArbitrary J body₁ ↔
        SatisfiesMetaConj R R' V'.toArbitrary J body₂) :
    SatisfiesExistsAdm R R' V J qs body₁ ↔ SatisfiesExistsAdm R R' V J qs body₂ := by
  induction qs generalizing V with
  | nil => exact h V
  | cons q _ ih => exact exists_congr fun A ↦ ih (updateAdmissible V q A)

/-- Permutation invariance of `SatisfiesExistsArb` on `body`. -/
theorem satisfiesExistsArb_of_perm_body (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (qs : List P) {body₁ body₂ : MetaConjIneq P N}
    (hperm : List.Perm body₁ body₂) :
    SatisfiesExistsArb R R' V J qs body₁ ↔ SatisfiesExistsArb R R' V J qs body₂ :=
  satisfiesExistsArb_congr_body R R' V J qs fun _ ↦
    forall_congr' fun _ ↦ imp_congr_left hperm.mem_iff

/-- Permutation invariance of `SatisfiesExistsAdm` on `body`. -/
theorem satisfiesExistsAdm_of_perm_body [TopologicalSpace X] (R R' : SetRel X X)
    (V : AdmissibleValuation X P) (J : NominalValuation X N) (qs : List P)
    {body₁ body₂ : MetaConjIneq P N} (hperm : List.Perm body₁ body₂) :
    SatisfiesExistsAdm R R' V J qs body₁ ↔ SatisfiesExistsAdm R R' V J qs body₂ :=
  satisfiesExistsAdm_congr_body R R' V J qs fun _ ↦
    forall_congr' fun _ ↦ imp_congr_left hperm.mem_iff

/-- Combined permutation invariance of `SatisfiesExistsArb` on both `qVars` and `body`. -/
theorem satisfiesExistsArb_of_perm (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) {qs₁ qs₂ : List P} {body₁ body₂ : MetaConjIneq P N}
    (hqs : List.Perm qs₁ qs₂) (hbody : List.Perm body₁ body₂) :
    SatisfiesExistsArb R R' V J qs₁ body₁ ↔ SatisfiesExistsArb R R' V J qs₂ body₂ :=
  (satisfiesExistsArb_of_perm_qVars R R' V J hqs body₁).trans
    (satisfiesExistsArb_of_perm_body R R' V J qs₂ hbody)

/-- Combined permutation invariance of `SatisfiesExistsAdm` on both `qVars` and `body`. -/
theorem satisfiesExistsAdm_of_perm [TopologicalSpace X] (R R' : SetRel X X)
    (V : AdmissibleValuation X P) (J : NominalValuation X N) {qs₁ qs₂ : List P}
    {body₁ body₂ : MetaConjIneq P N} (hqs : List.Perm qs₁ qs₂) (hbody : List.Perm body₁ body₂) :
    SatisfiesExistsAdm R R' V J qs₁ body₁ ↔ SatisfiesExistsAdm R R' V J qs₂ body₂ :=
  (satisfiesExistsAdm_of_perm_qVars R R' V J hqs body₁).trans
    (satisfiesExistsAdm_of_perm_body R R' V J qs₂ hbody)

/-- Eliminating a trailing existential quantifier under `SatisfiesExistsArb` from a pointwise
arbitrary-valuation equivalence. -/
theorem satisfiesExistsArb_append_singleton_iff (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (qs : List P) (q : P) {body body' : MetaConjIneq P N}
    (h : ∀ V' : ArbitraryValuation X P,
      (∃ A : Set X, SatisfiesMetaConj R R' (updateProp V' q A) J body) ↔
        SatisfiesMetaConj R R' V' J body') :
    SatisfiesExistsArb R R' V J (qs ++ [q]) body ↔ SatisfiesExistsArb R R' V J qs body' := by
  induction qs generalizing V with
  | nil => exact h V
  | cons r _ ih => exact exists_congr fun B ↦ ih (updateProp V r B)

/-- Eliminating a trailing existential quantifier under `SatisfiesExistsAdm` from a pointwise
admissible-valuation equivalence. -/
theorem satisfiesExistsAdm_append_singleton_iff [TopologicalSpace X] (R R' : SetRel X X)
    (V : AdmissibleValuation X P) (J : NominalValuation X N) (qs : List P) (q : P)
    {body body' : MetaConjIneq P N}
    (h : ∀ V' : AdmissibleValuation X P,
      (∃ A : TopologicalSpace.Clopens X,
          SatisfiesMetaConj R R' (updateAdmissible V' q A).toArbitrary J body) ↔
        SatisfiesMetaConj R R' V'.toArbitrary J body') :
    SatisfiesExistsAdm R R' V J (qs ++ [q]) body ↔ SatisfiesExistsAdm R R' V J qs body' := by
  induction qs generalizing V with
  | nil => exact h V
  | cons r _ ih => exact exists_congr fun B ↦ ih (updateAdmissible V r B)

end SyntaxAndSemantics

/-! ## Section 13: The Algorithm $\mathsf{ALBA}^{\Pi_2}$ -/

section AlgorithmPi2

variable {P : Type u} {N : Type v}

/-- Single First Half Stage 1 preprocessing step on an $\exists$-statement: non-black distribution,
splitting, monotone/antitone variable elimination on quantified variables, or subordination
rewriting. -/
inductive ExistsStage1Step : ExistsStatement P N → ExistsStatement P N → Prop
  /-- Apply a non-black distribution step (`IneqDistribStep false`) to one inequality in `body`. -/
  | distrib (qVars : List P) (L₁ L₂ : MetaConjIneq P N) {ineq ineq' : Inequality P N} :
      IneqDistribStep false ineq ineq' →
      ExistsStage1Step ⟨qVars, L₁ ++ ineq :: L₂⟩ ⟨qVars, L₁ ++ ineq' :: L₂⟩
  /-- Split an inequality in `body` via `SplitIneq`. -/
  | split (qVars : List P) (L₁ L₂ : MetaConjIneq P N) {ineq ineq₁ ineq₂ : Inequality P N} :
      SplitIneq ineq ineq₁ ineq₂ →
      ExistsStage1Step ⟨qVars, L₁ ++ ineq :: L₂⟩ ⟨qVars, L₁ ++ ineq₁ :: ineq₂ :: L₂⟩
  /-- Eliminate a quantified variable $q$ occurring positively on every LHS and negatively on every
  RHS by substituting $\bot$. -/
  | monoElim (qVars qs : List P) (q : P) (body : MetaConjIneq P N) :
      List.Perm qVars (q :: qs) → q ∉ qs →
      (∀ ineq ∈ body, ineq.lhs.IsPositiveIn q ∧ ineq.rhs.IsNegativeIn q) →
      ExistsStage1Step ⟨qVars, body⟩ ⟨qs, body.map (·.subst q .bot)⟩
  /-- Eliminate a quantified variable $q$ occurring negatively on every LHS and positively on every
  RHS by substituting $\top$. -/
  | antiElim (qVars qs : List P) (q : P) (body : MetaConjIneq P N) :
      List.Perm qVars (q :: qs) → q ∉ qs →
      (∀ ineq ∈ body, ineq.lhs.IsNegativeIn q ∧ ineq.rhs.IsPositiveIn q) →
      ExistsStage1Step ⟨qVars, body⟩ ⟨qs, body.map (·.subst q .top)⟩
  /-- Rewrite $\theta \prec \eta$ to ${\diamdot}\theta \le \eta$ inside `body`. -/
  | rewriteSubord (qVars : List P) (L₁ L₂ : MetaConjIneq P N) (θ η : HybridFormula P N) :
      ExistsStage1Step ⟨qVars, L₁ ++ Inequality.subordIneq θ η :: L₂⟩
        ⟨qVars, L₁ ++ Inequality.leIneq (.dotDia θ) η :: L₂⟩

/-- Reflexive-transitive First Half Stage 1 reduction relation `es ⟶* es'`. -/
def ExistsStage1Reduces : ExistsStatement P N → ExistsStatement P N → Prop :=
  Relation.ReflTransGen ExistsStage1Step
lemma existsStage1Reduces_def (P : Type u) (N : Type v) :
    (ExistsStage1Reduces : ExistsStatement P N → ExistsStatement P N → Prop) =
      Relation.ReflTransGen ExistsStage1Step := by rfl

namespace ExistsStage1Reduces
/-- Reflexivity of `ExistsStage1Reduces`. -/
theorem refl (es : ExistsStatement P N) : ExistsStage1Reduces es es := Relation.ReflTransGen.refl
/-- Single-step inclusion into `ExistsStage1Reduces`. -/
theorem single {es₁ es₂ : ExistsStatement P N} (h : ExistsStage1Step es₁ es₂) :
    ExistsStage1Reduces es₁ es₂ := Relation.ReflTransGen.single h
/-- Prepend an `ExistsStage1Step` onto `ExistsStage1Reduces`. -/
theorem head {es₁ es₂ es₃ : ExistsStatement P N} (h₁ : ExistsStage1Step es₁ es₂)
    (h₂ : ExistsStage1Reduces es₂ es₃) : ExistsStage1Reduces es₁ es₃ :=
  Relation.ReflTransGen.head h₁ h₂
/-- Append an `ExistsStage1Step` onto `ExistsStage1Reduces`. -/
theorem tail {es₁ es₂ es₃ : ExistsStatement P N} (h₁ : ExistsStage1Reduces es₁ es₂)
    (h₂ : ExistsStage1Step es₂ es₃) : ExistsStage1Reduces es₁ es₃ :=
  Relation.ReflTransGen.tail h₁ h₂
/-- Transitivity of `ExistsStage1Reduces`. -/
theorem trans {es₁ es₂ es₃ : ExistsStatement P N} (h₁ : ExistsStage1Reduces es₁ es₂)
    (h₂ : ExistsStage1Reduces es₂ es₃) : ExistsStage1Reduces es₁ es₃ :=
  Relation.ReflTransGen.trans h₁ h₂
end ExistsStage1Reduces

private lemma existsStage1Reduces_rewriteSubord_aux (qVars : List P) (L₁ L₂ : MetaConjIneq P N) :
    ExistsStage1Reduces ⟨qVars, L₁ ++ L₂⟩ ⟨qVars, L₁ ++ L₂.map Inequality.rewriteSubord⟩ := by
  induction L₂ generalizing L₁ with
  | nil => simpa using ExistsStage1Reduces.refl _
  | cons ineq tl ih =>
    rcases ineq with ⟨θ, _ | _, η⟩
    · have h := ih (L₁ ++ [.leIneq θ η])
      simpa only [List.map_cons, Inequality.rewriteSubord_leIneq, List.append_assoc,
        List.singleton_append] using h
    · refine ExistsStage1Reduces.head (ExistsStage1Step.rewriteSubord qVars L₁ tl θ η) ?_
      have h := ih (L₁ ++ [.leIneq (.dotDia θ) η])
      simpa only [List.map_cons, Inequality.rewriteSubord_subordIneq, List.append_assoc,
        List.singleton_append] using h

/-- Rewriting every subordination inequality in `es.body` via `Inequality.rewriteSubord` is a
valid First Half Stage 1 reduction. -/
theorem existsStage1Reduces_rewriteSubord_all (es : ExistsStatement P N) :
    ExistsStage1Reduces es ⟨es.qVars, es.body.map Inequality.rewriteSubord⟩ := by
  simpa using existsStage1Reduces_rewriteSubord_aux es.qVars [] es.body

/-- Non-Ackermann First Half Stage 2 step on an $\exists$-statement: $\le$-splitting or one of the
12 standard residuation rules (no approximation rules, since no nominals occur). -/
inductive ExistsNonAckStep : ExistsStatement P N → ExistsStatement P N → Prop
  /-- Split an ordering inequality $\theta \le \eta \land \iota$ or $\theta \lor \eta \le \iota$
  inside `body`. -/
  | split (qVars : List P) (L₁ L₂ : MetaConjIneq P N) {ineq ineq₁ ineq₂ : Inequality P N} :
      ineq.rel = .le → SplitIneq ineq ineq₁ ineq₂ →
      ExistsNonAckStep ⟨qVars, L₁ ++ ineq :: L₂⟩ ⟨qVars, L₁ ++ ineq₁ :: ineq₂ :: L₂⟩
  /-- Apply one of the 12 standard residuation rules to an inequality in `body`. -/
  | residuation (qVars : List P) (L₁ L₂ : MetaConjIneq P N) {ineq ineq' : Inequality P N} :
      ResiduationRule ineq ineq' →
      ExistsNonAckStep ⟨qVars, L₁ ++ ineq :: L₂⟩ ⟨qVars, L₁ ++ ineq' :: L₂⟩

/-- Constructive First Half Stage 2 reduction–elimination trace from `es₁` to `es₂`, recording
each non-Ackermann step and each right-handed or left-handed Ackermann step eliminating an
existentially quantified variable. -/
inductive ExistsStage2Trace : ExistsStatement P N → ExistsStatement P N → Type (max u v)
  /-- Zero-step trace. -/
  | refl (es : ExistsStatement P N) : ExistsStage2Trace es es
  /-- Prepend a non-Ackermann First Half Stage 2 step. -/
  | nonAck {es₁ es₂ es₃ : ExistsStatement P N} :
      ExistsNonAckStep es₁ es₂ → ExistsStage2Trace es₂ es₃ → ExistsStage2Trace es₁ es₃
  /-- Prepend a right-handed Ackermann step eliminating $q$ from `qVars`. -/
  | rightAck {qVars qs : List P} {body body' : MetaConjIneq P N} {es₃ : ExistsStatement P N}
      (q : P) (θs : List (HybridFormula P N)) (rest : System P N) :
      List.Perm qVars (q :: qs) → q ∉ qs → RightAckermannStep q θs rest body body' →
      ExistsStage2Trace ⟨qs, body'⟩ es₃ → ExistsStage2Trace ⟨qVars, body⟩ es₃
  /-- Prepend a left-handed Ackermann step eliminating $q$ from `qVars`. -/
  | leftAck {qVars qs : List P} {body body' : MetaConjIneq P N} {es₃ : ExistsStatement P N}
      (q : P) (θs : List (HybridFormula P N)) (rest : System P N) :
      List.Perm qVars (q :: qs) → q ∉ qs → LeftAckermannStep q θs rest body body' →
      ExistsStage2Trace ⟨qs, body'⟩ es₃ → ExistsStage2Trace ⟨qVars, body⟩ es₃

namespace ExistsStage2Trace

/-- Concatenate two First Half Stage 2 execution traces. -/
def trans {es₁ es₂ es₃ : ExistsStatement P N} :
    ExistsStage2Trace es₁ es₂ → ExistsStage2Trace es₂ es₃ → ExistsStage2Trace es₁ es₃
  | .refl _, t₂ => t₂
  | .nonAck h t₁, t₂ => .nonAck h (t₁.trans t₂)
  | .rightAck q θs rest hperm hq hr t₁, t₂ => .rightAck q θs rest hperm hq hr (t₁.trans t₂)
  | .leftAck q θs rest hperm hq hl t₁, t₂ => .leftAck q θs rest hperm hq hl (t₁.trans t₂)

@[simp] theorem trans_refl {es₁ es₂ : ExistsStatement P N} (t : ExistsStage2Trace es₁ es₂) :
    (ExistsStage2Trace.refl es₁).trans t = t := by rfl
@[simp] theorem trans_nonAck {es₁ es₂ es₃ es₄ : ExistsStatement P N}
    (h : ExistsNonAckStep es₁ es₂) (t₁ : ExistsStage2Trace es₂ es₃)
    (t₂ : ExistsStage2Trace es₃ es₄) :
    (ExistsStage2Trace.nonAck h t₁).trans t₂ = .nonAck h (t₁.trans t₂) := by rfl
@[simp] theorem trans_rightAck {qVars qs : List P} {body body' : MetaConjIneq P N}
    {es₃ es₄ : ExistsStatement P N} (q : P) (θs : List (HybridFormula P N)) (rest : System P N)
    (hperm : List.Perm qVars (q :: qs)) (hq : q ∉ qs)
    (hr : RightAckermannStep q θs rest body body') (t₁ : ExistsStage2Trace ⟨qs, body'⟩ es₃)
    (t₂ : ExistsStage2Trace es₃ es₄) :
    (ExistsStage2Trace.rightAck q θs rest hperm hq hr t₁).trans t₂ =
      .rightAck q θs rest hperm hq hr (t₁.trans t₂) := by rfl
@[simp] theorem trans_leftAck {qVars qs : List P} {body body' : MetaConjIneq P N}
    {es₃ es₄ : ExistsStatement P N} (q : P) (θs : List (HybridFormula P N)) (rest : System P N)
    (hperm : List.Perm qVars (q :: qs)) (hq : q ∉ qs)
    (hl : LeftAckermannStep q θs rest body body') (t₁ : ExistsStage2Trace ⟨qs, body'⟩ es₃)
    (t₂ : ExistsStage2Trace es₃ es₄) :
    (ExistsStage2Trace.leftAck q θs rest hperm hq hl t₁).trans t₂ =
      .leftAck q θs rest hperm hq hl (t₁.trans t₂) := by rfl

/-- Single non-Ackermann step packaged as an `ExistsStage2Trace`. -/
def singleNonAck {es₁ es₂ : ExistsStatement P N} (h : ExistsNonAckStep es₁ es₂) :
    ExistsStage2Trace es₁ es₂ := .nonAck h (.refl es₂)
/-- Single right-handed Ackermann step packaged as an `ExistsStage2Trace`. -/
def singleRightAck {qVars qs : List P} {body body' : MetaConjIneq P N} (q : P)
    (θs : List (HybridFormula P N)) (rest : System P N) (hperm : List.Perm qVars (q :: qs))
    (hq : q ∉ qs) (hr : RightAckermannStep q θs rest body body') :
    ExistsStage2Trace ⟨qVars, body⟩ ⟨qs, body'⟩ :=
  .rightAck q θs rest hperm hq hr (.refl ⟨qs, body'⟩)
/-- Single left-handed Ackermann step packaged as an `ExistsStage2Trace`. -/
def singleLeftAck {qVars qs : List P} {body body' : MetaConjIneq P N} (q : P)
    (θs : List (HybridFormula P N)) (rest : System P N) (hperm : List.Perm qVars (q :: qs))
    (hq : q ∉ qs) (hl : LeftAckermannStep q θs rest body body') :
    ExistsStage2Trace ⟨qVars, body⟩ ⟨qs, body'⟩ :=
  .leftAck q θs rest hperm hq hl (.refl ⟨qs, body'⟩)

/-- List of body systems immediately preceding each Ackermann step along a trace. -/
def ackermannSystems {es₁ es₂ : ExistsStatement P N} :
    ExistsStage2Trace es₁ es₂ → List (System P N)
  | .refl _ => []
  | .nonAck _ t => t.ackermannSystems
  | .rightAck (body := body) _ _ _ _ _ _ t => body :: t.ackermannSystems
  | .leftAck (body := body) _ _ _ _ _ _ t => body :: t.ackermannSystems

@[simp, grind =] theorem ackermannSystems_refl (es : ExistsStatement P N) :
    (ExistsStage2Trace.refl es).ackermannSystems = [] := by rfl
@[simp, grind =] theorem ackermannSystems_nonAck {es₁ es₂ es₃ : ExistsStatement P N}
    (h : ExistsNonAckStep es₁ es₂) (t : ExistsStage2Trace es₂ es₃) :
    (ExistsStage2Trace.nonAck h t).ackermannSystems = t.ackermannSystems := by rfl
@[simp, grind =] theorem ackermannSystems_rightAck {qVars qs : List P}
    {body body' : MetaConjIneq P N} {es₃ : ExistsStatement P N} (q : P)
    (θs : List (HybridFormula P N)) (rest : System P N) (hperm : List.Perm qVars (q :: qs))
    (hq : q ∉ qs) (hr : RightAckermannStep q θs rest body body')
    (t : ExistsStage2Trace ⟨qs, body'⟩ es₃) :
    (ExistsStage2Trace.rightAck q θs rest hperm hq hr t).ackermannSystems =
      body :: t.ackermannSystems := by rfl
@[simp, grind =] theorem ackermannSystems_leftAck {qVars qs : List P}
    {body body' : MetaConjIneq P N} {es₃ : ExistsStatement P N} (q : P)
    (θs : List (HybridFormula P N)) (rest : System P N) (hperm : List.Perm qVars (q :: qs))
    (hq : q ∉ qs) (hl : LeftAckermannStep q θs rest body body')
    (t : ExistsStage2Trace ⟨qs, body'⟩ es₃) :
    (ExistsStage2Trace.leftAck q θs rest hperm hq hl t).ackermannSystems =
      body :: t.ackermannSystems := by rfl
@[simp, grind =] theorem ackermannSystems_trans {es₁ es₂ es₃ : ExistsStatement P N}
    (t₁ : ExistsStage2Trace es₁ es₂) (t₂ : ExistsStage2Trace es₂ es₃) :
    (t₁.trans t₂).ackermannSystems = t₁.ackermannSystems ++ t₂.ackermannSystems := by
  induction t₁ with
  | refl _ => simp
  | nonAck _ _ ih => simp [ih t₂]
  | rightAck _ _ _ _ _ _ _ ih | leftAck _ _ _ _ _ _ _ ih => simp [ih t₂]

/-- A First Half Stage 2 trace is topologically correct if every pre-Ackermann body system along
it is syntactically topologically correct. -/
def IsTopologicallyCorrect {es₁ es₂ : ExistsStatement P N} (t : ExistsStage2Trace es₁ es₂) :
    Prop := ∀ S ∈ t.ackermannSystems, System.IsTopologicallyCorrect S
@[simp, grind =] theorem isTopologicallyCorrect_iff {es₁ es₂ : ExistsStatement P N}
    {t : ExistsStage2Trace es₁ es₂} :
    t.IsTopologicallyCorrect ↔ ∀ S ∈ t.ackermannSystems, System.IsTopologicallyCorrect S := Iff.rfl

/-- Concatenating two topologically correct First Half Stage 2 traces preserves topological
correctness. -/
theorem isTopologicallyCorrect_trans {es₁ es₂ es₃ : ExistsStatement P N}
    {t₁ : ExistsStage2Trace es₁ es₂} {t₂ : ExistsStage2Trace es₂ es₃}
    (h₁ : t₁.IsTopologicallyCorrect) (h₂ : t₂.IsTopologicallyCorrect) :
    (t₁.trans t₂).IsTopologicallyCorrect := fun S hS ↦ by
  simp only [ackermannSystems_trans, List.mem_append] at hS
  exact hS.elim (h₁ S) (h₂ S)

/-- Every First Half Stage 2 trace preserves `ExistsStatement.AllLe`. -/
theorem allLe {es₁ es₂ : ExistsStatement P N} (t : ExistsStage2Trace es₁ es₂) (h₁ : es₁.AllLe) :
    es₂.AllLe := by
  induction t with
  | refl _ => exact h₁
  | nonAck hn _ ih =>
    apply ih; intro ineq hineq
    cases hn with
    | split _ L₁ L₂ hrel hs =>
      simp only [List.mem_append, List.mem_cons] at hineq
      rcases hineq with hm | rfl | rfl | hm <;>
        [exact h₁ _ (by simp [hm]); (cases hs <;> exact hrel);
          (cases hs <;> exact hrel); exact h₁ _ (by simp [hm])]
    | residuation _ L₁ L₂ hr =>
      simp only [List.mem_append, List.mem_cons] at hineq
      rcases hineq with hm | rfl | hm <;>
        [exact h₁ _ (by simp [hm]); (cases hr <;> rfl); exact h₁ _ (by simp [hm])]
  | rightAck _ _ _ _ _ hr _ ih | leftAck _ _ _ _ _ hr _ ih =>
    apply ih; rcases hr with ⟨_, _, hrest, rfl⟩
    intro ineq hineq; rcases List.mem_map.mp hineq with ⟨o, ho, rfl⟩; exact (hrest o ho).1

end ExistsStage2Trace

/-- Complete First Half execution of $\mathsf{ALBA}^{\Pi_2}$ transforming `es` into an
existential-quantifier-free meta-conjunction `outBody`. -/
structure Pi2FirstHalfExecution (es : ExistsStatement P N) (outBody : MetaConjIneq P N) :
    Type (max u v) where
  /-- Stage 1 preprocessed $\exists$-statement. -/
  preprocessed : ExistsStatement P N
  /-- Stage 1 reduction `es ⟶* preprocessed`. -/
  stage1 : ExistsStage1Reduces es preprocessed
  /-- Every body inequality in `preprocessed` uses $\le$. -/
  preprocessed_allLe : preprocessed.AllLe
  /-- Stage 2 reduction–elimination trace eliminating all quantified variables. -/
  trace : ExistsStage2Trace preprocessed ⟨[], outBody⟩

/-- Complete two-half execution of $\mathsf{ALBA}^{\Pi_2}$ on `stmt` producing pure output
quasi-inequalities `outQuasis`. The Second Half uses `AlbaExecution true` since First Half
residuation may introduce black connectives into `midBody`. -/
structure Pi2AlbaExecution (stmt : Pi2Statement P N) (outQuasis : List (QuasiInequality P N)) :
    Type (max u v) where
  /-- Intermediate quantifier-free meta-conjunction output by the First Half. -/
  midBody : MetaConjIneq P N
  /-- Complete First Half execution on `stmt.existsPart` producing `midBody`. -/
  firstHalf : Pi2FirstHalfExecution stmt.existsPart midBody
  /-- Complete Second Half $\mathsf{ALBA}$ execution (with black rules enabled) on
  `stmt.antecedents ⇒ midBody`. -/
  secondHalf : AlbaExecution true ⟨stmt.antecedents, midBody⟩ outQuasis

namespace Pi2AlbaExecution

/-- Topological correctness of a complete $\mathsf{ALBA}^{\Pi_2}$ execution: both the First Half
Stage 2 trace and the Second Half $\mathsf{ALBA}$ execution are topologically correct. -/
def IsTopologicallyCorrect {stmt : Pi2Statement P N}
    {outQuasis : List (QuasiInequality P N)} (exec : Pi2AlbaExecution stmt outQuasis) : Prop :=
  exec.firstHalf.trace.IsTopologicallyCorrect ∧ exec.secondHalf.IsTopologicallyCorrect
@[simp, grind =] theorem isTopologicallyCorrect_iff {stmt : Pi2Statement P N}
    {outQuasis : List (QuasiInequality P N)} {exec : Pi2AlbaExecution stmt outQuasis} :
    exec.IsTopologicallyCorrect ↔
      exec.firstHalf.trace.IsTopologicallyCorrect ∧ exec.secondHalf.IsTopologicallyCorrect :=
  Iff.rfl

/-- Every output quasi-inequality produced by a `Pi2AlbaExecution` is pure. -/
theorem isPure_of_mem_outQuasis {stmt : Pi2Statement P N}
    {outQuasis : List (QuasiInequality P N)} (exec : Pi2AlbaExecution stmt outQuasis) :
    ∀ q_out ∈ outQuasis, q_out.IsPure :=
  exec.secondHalf.isPure_of_mem_outQuasis

end Pi2AlbaExecution

end AlgorithmPi2

/-! ## Section 12: Inductive and Restricted Inductive $\Pi_2$-Statements -/

section InductivePi2

variable {P : Type u} {N : Type v}

namespace ExistsStatement
/-- $(\Omega, \epsilon_{\vec p})$-first-round good $\exists$-statement. -/
def IsFirstRoundGood (Ω : P → P → Prop) (ε_p : OrderType P) (es : ExistsStatement P N) : Prop :=
  ∃ midBody, Nonempty (Pi2FirstHalfExecution es midBody) ∧
    ∀ c ∈ midBody, IsInductiveTree Ω ε_p .pos c.lhs ∧ IsInductiveTree Ω ε_p .neg c.rhs
theorem isFirstRoundGood_iff {Ω : P → P → Prop} {ε_p : OrderType P} {es : ExistsStatement P N} :
    es.IsFirstRoundGood Ω ε_p ↔
      ∃ midBody, Nonempty (Pi2FirstHalfExecution es midBody) ∧
        ∀ c ∈ midBody, IsInductiveTree Ω ε_p .pos c.lhs ∧ IsInductiveTree Ω ε_p .neg c.rhs :=
  Iff.rfl
end ExistsStatement

namespace Pi2Statement
/-- $(\Omega, \epsilon_{\vec p})$-inductive $\Pi_2$-statement. -/
def IsInductive (Ω : P → P → Prop) (ε_p : OrderType P) (stmt : Pi2Statement P N) : Prop :=
  stmt.HasNoNominals ∧ stmt.HasNoBlack ∧
    ∃ midBody, Nonempty (Pi2FirstHalfExecution stmt.existsPart midBody) ∧
      (⟨stmt.antecedents, midBody⟩ : QuasiInequality P N).IsInductive Ω ε_p
theorem isInductive_iff {Ω : P → P → Prop} {ε_p : OrderType P} {stmt : Pi2Statement P N} :
    stmt.IsInductive Ω ε_p ↔
      stmt.HasNoNominals ∧ stmt.HasNoBlack ∧
        ∃ midBody, Nonempty (Pi2FirstHalfExecution stmt.existsPart midBody) ∧
          (⟨stmt.antecedents, midBody⟩ : QuasiInequality P N).IsInductive Ω ε_p := Iff.rfl

/-- An $(\Omega, \epsilon_{\vec p})$-inductive $\Pi_2$-statement has an
$(\Omega, \epsilon_{\vec p})$-first-round good existential consequent. -/
theorem IsInductive.existsPart_isFirstRoundGood {Ω : P → P → Prop} {ε_p : OrderType P}
    {stmt : Pi2Statement P N} (h : stmt.IsInductive Ω ε_p) :
    stmt.existsPart.IsFirstRoundGood Ω ε_p := by
  rcases h with ⟨_, _, midBody, hexec, _, _, hcons⟩
  exact ⟨midBody, hexec, hcons⟩

/-- Existential inductiveness of a $\Pi_2$-statement. -/
def IsInductiveAny (stmt : Pi2Statement P N) : Prop := ∃ Ω ε_p, stmt.IsInductive Ω ε_p
theorem isInductiveAny_iff {stmt : Pi2Statement P N} :
    stmt.IsInductiveAny ↔ ∃ Ω ε_p, stmt.IsInductive Ω ε_p := Iff.rfl
end Pi2Statement

/-- `NonCriticalIsSkeleton qSet ε_q s φ` holds when every branch of `s φ` that is not
$\epsilon_{\vec q}$-critical on `qSet` is a Skeleton branch in `s.flip φ`. -/
def NonCriticalIsSkeleton (qSet : Set P) (ε_q : OrderType P) (s : Polarity)
    (φ : HybridFormula P N) : Prop :=
  ∀ b, IsBranchOf b s φ → (∀ p, ¬ IsCriticalBranchOf qSet ε_q b s p φ) → b.IsSkeleton s.flip φ
theorem nonCriticalIsSkeleton_iff {qSet : Set P} {ε_q : OrderType P} {s : Polarity}
    {φ : HybridFormula P N} :
    NonCriticalIsSkeleton qSet ε_q s φ ↔
      ∀ b, IsBranchOf b s φ →
        (∀ p, ¬ IsCriticalBranchOf qSet ε_q b s p φ) → b.IsSkeleton s.flip φ := Iff.rfl

private lemma isBranchOf_flip_iff {b : Branch} {s : Polarity} {φ : HybridFormula P N} :
    IsBranchOf b s.flip φ ↔ IsBranchOf b s φ := by
  induction φ generalizing s b with
  | var _ | nom _ | bot | top =>
    cases b with | nil => exact Iff.rfl | cons st _ => cases st <;> exact Iff.rfl
  | neg _ ih =>
    cases b with | nil => exact Iff.rfl | cons st _ =>
      cases st with | unary => exact ih (s := s.flip) | left | right => exact Iff.rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    cases b with | nil => exact Iff.rfl | cons st _ =>
      cases st with | unary => exact Iff.rfl | left => exact ih₁ | right => exact ih₂
  | imp _ _ ih₁ ih₂ =>
    cases b with | nil => exact Iff.rfl | cons st _ =>
      cases st with
      | unary => exact Iff.rfl | left => exact ih₁ (s := s.flip) | right => exact ih₂
  | box _ ih | dia _ ih | dotDia _ ih | dotBox _ ih | blackBox _ ih | blackDia _ ih
  | blackDotBox _ ih | blackDotDia _ ih =>
    cases b with | nil => exact Iff.rfl | cons st _ =>
      cases st with | unary => exact ih | left | right => exact Iff.rfl

/-- Every Skeleton tree in `s.flip φ` vacuously satisfies `NonCriticalIsSkeleton qSet ε_q s φ`. -/
theorem NonCriticalIsSkeleton.of_isSkeletonTree {qSet : Set P} {ε_q : OrderType P}
    {s : Polarity} {φ : HybridFormula P N} (h : IsSkeletonTree s.flip φ) :
    NonCriticalIsSkeleton qSet ε_q s φ :=
  fun b hb _ ↦ (isSkeletonTree_iff_branches.mp h) b (isBranchOf_flip_iff.mpr hb)

/-- When `s φ` has no $\epsilon_{\vec q}$-critical branch on `qSet`, `NonCriticalIsSkeleton`
coincides with `IsSkeletonTree s.flip φ`. -/
theorem nonCriticalIsSkeleton_of_not_hasCriticalBranchOn {qSet : Set P} {ε_q : OrderType P}
    {s : Polarity} {φ : HybridFormula P N} (hno : ¬ HasCriticalBranchOn qSet ε_q s φ) :
    NonCriticalIsSkeleton qSet ε_q s φ ↔ IsSkeletonTree s.flip φ := by
  rw [nonCriticalIsSkeleton_iff, isSkeletonTree_iff_branches]
  exact ⟨fun h b hb ↦ h b (isBranchOf_flip_iff.mp hb) fun p hcrit ↦
      hno ⟨p, exists_isCriticalBranchOf_iff.mp ⟨b, hcrit⟩⟩,
    fun h b hb _ ↦ h b (isBranchOf_flip_iff.mpr hb)⟩

private lemma nonCriticalIsSkeleton_leaf {qSet : Set P} {ε_q : OrderType P} {s : Polarity}
    {φ : HybridFormula P N} (hcons : ∀ st tl, ¬ IsBranchOf (st :: tl) s φ)
    (hnodes : Branch.nodes [] s.flip φ = []) : NonCriticalIsSkeleton qSet ε_q s φ :=
  fun b hb _ n hn ↦ by
    cases b with
    | nil => rw [hnodes] at hn; cases hn
    | cons st tl => exact False.elim (hcons st tl hb)

private lemma nonCriticalIsSkeleton_unary_step {qSet : Set P} {ε_q : OrderType P}
    {s s' : Polarity} {hd : FormulaHead} {φ ψ : HybridFormula P N}
    (hb : (¬ IsBranchOf [] s φ) ∧ (∀ tl, IsBranchOf (.unary :: tl) s φ ↔ IsBranchOf tl s' ψ) ∧
      (∀ tl, ¬ IsBranchOf (.left :: tl) s φ) ∧ (∀ tl, ¬ IsBranchOf (.right :: tl) s φ))
    (hc : ∀ tl p, IsCriticalBranchOf qSet ε_q (.unary :: tl) s p φ ↔
      IsCriticalBranchOf qSet ε_q tl s' p ψ)
    (hn : ∀ tl, Branch.nodes (.unary :: tl) s.flip φ =
      (s.flip, hd) :: Branch.nodes tl s'.flip ψ)
    (hsk : IsSkeletonNode s.flip hd) :
    NonCriticalIsSkeleton qSet ε_q s φ ↔ NonCriticalIsSkeleton qSet ε_q s' ψ := by
  refine ⟨fun h tl htl hnc n hmem ↦
      h (.unary :: tl) ((hb.2.1 tl).mpr htl) (fun p hcp ↦ hnc p ((hc tl p).mp hcp)) n
        (by rw [hn tl]; exact List.mem_cons_of_mem _ hmem),
    fun h b hbr hnc n hmem ↦ ?_⟩
  cases b with
  | nil => exact False.elim (hb.1 hbr)
  | cons st tl =>
    cases st with
    | left => exact False.elim (hb.2.2.1 tl hbr)
    | right => exact False.elim (hb.2.2.2 tl hbr)
    | unary =>
      rw [hn tl, List.mem_cons] at hmem
      exact hmem.elim (by rintro rfl; exact hsk)
        (h tl ((hb.2.1 tl).mp hbr) (fun p hcp ↦ hnc p ((hc tl p).mpr hcp)) n)

private lemma nonCriticalIsSkeleton_binary_step {qSet : Set P} {ε_q : OrderType P}
    {s s₁ s₂ : Polarity} {hd : FormulaHead} {φ ψ χ : HybridFormula P N}
    (hb : (¬ IsBranchOf [] s φ) ∧ (∀ tl, ¬ IsBranchOf (.unary :: tl) s φ) ∧
      (∀ tl, IsBranchOf (.left :: tl) s φ ↔ IsBranchOf tl s₁ ψ) ∧
      (∀ tl, IsBranchOf (.right :: tl) s φ ↔ IsBranchOf tl s₂ χ))
    (hcL : ∀ tl p, IsCriticalBranchOf qSet ε_q (.left :: tl) s p φ ↔
      IsCriticalBranchOf qSet ε_q tl s₁ p ψ)
    (hcR : ∀ tl p, IsCriticalBranchOf qSet ε_q (.right :: tl) s p φ ↔
      IsCriticalBranchOf qSet ε_q tl s₂ p χ)
    (hnL : ∀ tl, Branch.nodes (.left :: tl) s.flip φ =
      (s.flip, hd) :: Branch.nodes tl s₁.flip ψ)
    (hnR : ∀ tl, Branch.nodes (.right :: tl) s.flip φ =
      (s.flip, hd) :: Branch.nodes tl s₂.flip χ)
    (hsk : IsSkeletonNode s.flip hd) :
    NonCriticalIsSkeleton qSet ε_q s φ ↔
      NonCriticalIsSkeleton qSet ε_q s₁ ψ ∧ NonCriticalIsSkeleton qSet ε_q s₂ χ := by
  refine ⟨fun h ↦ ⟨fun tl htl hnc n hmem ↦
        h (.left :: tl) ((hb.2.2.1 tl).mpr htl) (fun p hcp ↦ hnc p ((hcL tl p).mp hcp)) n
          (by rw [hnL tl]; exact List.mem_cons_of_mem _ hmem),
      fun tl htl hnc n hmem ↦
        h (.right :: tl) ((hb.2.2.2 tl).mpr htl) (fun p hcp ↦ hnc p ((hcR tl p).mp hcp)) n
          (by rw [hnR tl]; exact List.mem_cons_of_mem _ hmem)⟩,
    fun ⟨h₁, h₂⟩ b hbr hnc n hmem ↦ ?_⟩
  cases b with
  | nil => exact False.elim (hb.1 hbr)
  | cons st tl =>
    cases st with
    | unary => exact False.elim (hb.2.1 tl hbr)
    | left =>
      rw [hnL tl, List.mem_cons] at hmem
      exact hmem.elim (by rintro rfl; exact hsk)
        (h₁ tl ((hb.2.2.1 tl).mp hbr) (fun p hcp ↦ hnc p ((hcL tl p).mpr hcp)) n)
    | right =>
      rw [hnR tl, List.mem_cons] at hmem
      exact hmem.elim (by rintro rfl; exact hsk)
        (h₂ tl ((hb.2.2.2 tl).mp hbr) (fun p hcp ↦ hnc p ((hcR tl p).mpr hcp)) n)

private lemma ncs_unary_pos_neg {qSet : Set P} {ε_q : OrderType P} {s : Polarity}
    {hd : FormulaHead} {φ ψ : HybridFormula P N}
    (hb₁ : ¬ IsBranchOf [] s φ) (hb₂ : ∀ tl, IsBranchOf (.unary :: tl) s φ ↔ IsBranchOf tl s ψ)
    (hb₃ : ∀ tl, ¬ IsBranchOf (.left :: tl) s φ) (hb₄ : ∀ tl, ¬ IsBranchOf (.right :: tl) s φ)
    (hc : ∀ tl p, IsCriticalBranchOf qSet ε_q (.unary :: tl) s p φ ↔
      IsCriticalBranchOf qSet ε_q tl s p ψ)
    (hn : ∀ tl, Branch.nodes (.unary :: tl) s.flip φ =
      (s.flip, hd) :: Branch.nodes tl s.flip ψ)
    (hsk : IsSkeletonNode s.flip hd) :
    NonCriticalIsSkeleton qSet ε_q s φ ↔ NonCriticalIsSkeleton qSet ε_q s ψ :=
  nonCriticalIsSkeleton_unary_step ⟨hb₁, hb₂, hb₃, hb₄⟩ hc hn hsk

section NonCriticalIsSkeletonSimp
variable (qSet : Set P) (ε_q : OrderType P)

@[simp] theorem nonCriticalIsSkeleton_var (s : Polarity) (p : P) :
    NonCriticalIsSkeleton qSet ε_q s (.var p : HybridFormula P N) :=
  nonCriticalIsSkeleton_leaf (fun st _ h ↦ by cases st <;> cases h) rfl
@[simp] theorem nonCriticalIsSkeleton_nom (s : Polarity) (i : N) :
    NonCriticalIsSkeleton qSet ε_q s (.nom i : HybridFormula P N) :=
  nonCriticalIsSkeleton_leaf (fun st _ h ↦ by cases st <;> cases h) rfl
@[simp] theorem nonCriticalIsSkeleton_bot (s : Polarity) :
    NonCriticalIsSkeleton qSet ε_q s (.bot : HybridFormula P N) :=
  nonCriticalIsSkeleton_leaf (fun st _ h ↦ by cases st <;> cases h) rfl
@[simp] theorem nonCriticalIsSkeleton_top (s : Polarity) :
    NonCriticalIsSkeleton qSet ε_q s (.top : HybridFormula P N) :=
  nonCriticalIsSkeleton_leaf (fun st _ h ↦ by cases st <;> cases h) rfl
@[simp] theorem nonCriticalIsSkeleton_neg (s : Polarity) (φ : HybridFormula P N) :
    NonCriticalIsSkeleton qSet ε_q s φ.neg ↔ NonCriticalIsSkeleton qSet ε_q s.flip φ :=
  nonCriticalIsSkeleton_unary_step (hd := .neg) ⟨id, fun _ ↦ Iff.rfl, fun _ ↦ id, fun _ ↦ id⟩
    (fun _ _ ↦ Iff.rfl) (fun _ ↦ rfl) (by cases s <;> exact Or.inr trivial)
@[simp] theorem nonCriticalIsSkeleton_and (s : Polarity) (φ ψ : HybridFormula P N) :
    NonCriticalIsSkeleton qSet ε_q s (φ.and ψ) ↔
      NonCriticalIsSkeleton qSet ε_q s φ ∧ NonCriticalIsSkeleton qSet ε_q s ψ :=
  nonCriticalIsSkeleton_binary_step (hd := .and)
    ⟨id, fun _ ↦ id, fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩ (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (by cases s <;> [exact Or.inl trivial; exact Or.inr trivial])
@[simp] theorem nonCriticalIsSkeleton_or (s : Polarity) (φ ψ : HybridFormula P N) :
    NonCriticalIsSkeleton qSet ε_q s (φ.or ψ) ↔
      NonCriticalIsSkeleton qSet ε_q s φ ∧ NonCriticalIsSkeleton qSet ε_q s ψ :=
  nonCriticalIsSkeleton_binary_step (hd := .or)
    ⟨id, fun _ ↦ id, fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩ (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (by cases s <;> [exact Or.inr trivial; exact Or.inl trivial])
@[simp] theorem nonCriticalIsSkeleton_imp_pos (φ ψ : HybridFormula P N) :
    NonCriticalIsSkeleton qSet ε_q .pos (φ.imp ψ) ↔
      NonCriticalIsSkeleton qSet ε_q .neg φ ∧ NonCriticalIsSkeleton qSet ε_q .pos ψ :=
  nonCriticalIsSkeleton_binary_step (hd := .imp)
    ⟨id, fun _ ↦ id, fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩ (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (Or.inr trivial)

/-- Characterization of `NonCriticalIsSkeleton` at $-(\varphi \to \psi)$: since $+\to$ is not a
Skeleton node, every branch must be $\epsilon_{\vec q}$-critical. -/
theorem nonCriticalIsSkeleton_imp_neg (φ ψ : HybridFormula P N) :
    NonCriticalIsSkeleton qSet ε_q .neg (φ.imp ψ) ↔
      (∀ b, IsBranchOf b .pos φ → ∃ p, IsCriticalBranchOf qSet ε_q b .pos p φ) ∧
        (∀ b, IsBranchOf b .neg ψ → ∃ p, IsCriticalBranchOf qSet ε_q b .neg p ψ) := by
  classical
  refine ⟨fun h ↦ ⟨fun b hb ↦ by
      by_contra hnc; push Not at hnc
      exact (h (.left :: b) hb hnc (.pos, .imp) (List.mem_cons_self ..)).elim id id,
    fun b hb ↦ by
      by_contra hnc; push Not at hnc
      exact (h (.right :: b) hb hnc (.pos, .imp) (List.mem_cons_self ..)).elim id id⟩,
    fun ⟨h₁, h₂⟩ b hb hnc ↦ ?_⟩
  cases b with
  | nil => cases hb
  | cons st tl =>
    cases st with
    | unary => cases hb
    | left => rcases h₁ tl hb with ⟨p, hp⟩; exact False.elim (hnc p hp)
    | right => rcases h₂ tl hb with ⟨p, hp⟩; exact False.elim (hnc p hp)

@[simp] theorem nonCriticalIsSkeleton_box_pos (φ : HybridFormula P N) :
    NonCriticalIsSkeleton qSet ε_q .pos φ.box ↔ NonCriticalIsSkeleton qSet ε_q .pos φ :=
  ncs_unary_pos_neg (hd := .box) id (fun _ ↦ Iff.rfl) (fun _ ↦ id) (fun _ ↦ id)
    (fun _ _ ↦ Iff.rfl) (fun _ ↦ rfl) (Or.inr trivial)
@[simp] theorem nonCriticalIsSkeleton_dotBox_pos (φ : HybridFormula P N) :
    NonCriticalIsSkeleton qSet ε_q .pos φ.dotBox ↔ NonCriticalIsSkeleton qSet ε_q .pos φ :=
  ncs_unary_pos_neg (hd := .dotBox) id (fun _ ↦ Iff.rfl) (fun _ ↦ id) (fun _ ↦ id)
    (fun _ _ ↦ Iff.rfl) (fun _ ↦ rfl) (Or.inr trivial)
@[simp] theorem nonCriticalIsSkeleton_blackBox_pos (φ : HybridFormula P N) :
    NonCriticalIsSkeleton qSet ε_q .pos φ.blackBox ↔ NonCriticalIsSkeleton qSet ε_q .pos φ :=
  ncs_unary_pos_neg (hd := .blackBox) id (fun _ ↦ Iff.rfl) (fun _ ↦ id) (fun _ ↦ id)
    (fun _ _ ↦ Iff.rfl) (fun _ ↦ rfl) (Or.inr trivial)
@[simp] theorem nonCriticalIsSkeleton_blackDotBox_pos (φ : HybridFormula P N) :
    NonCriticalIsSkeleton qSet ε_q .pos φ.blackDotBox ↔ NonCriticalIsSkeleton qSet ε_q .pos φ :=
  ncs_unary_pos_neg (hd := .blackDotBox) id (fun _ ↦ Iff.rfl) (fun _ ↦ id) (fun _ ↦ id)
    (fun _ _ ↦ Iff.rfl) (fun _ ↦ rfl) (Or.inr trivial)
@[simp] theorem nonCriticalIsSkeleton_dia_neg (φ : HybridFormula P N) :
    NonCriticalIsSkeleton qSet ε_q .neg φ.dia ↔ NonCriticalIsSkeleton qSet ε_q .neg φ :=
  ncs_unary_pos_neg (hd := .dia) id (fun _ ↦ Iff.rfl) (fun _ ↦ id) (fun _ ↦ id)
    (fun _ _ ↦ Iff.rfl) (fun _ ↦ rfl) (Or.inr trivial)
@[simp] theorem nonCriticalIsSkeleton_dotDia_neg (φ : HybridFormula P N) :
    NonCriticalIsSkeleton qSet ε_q .neg φ.dotDia ↔ NonCriticalIsSkeleton qSet ε_q .neg φ :=
  ncs_unary_pos_neg (hd := .dotDia) id (fun _ ↦ Iff.rfl) (fun _ ↦ id) (fun _ ↦ id)
    (fun _ _ ↦ Iff.rfl) (fun _ ↦ rfl) (Or.inr trivial)
@[simp] theorem nonCriticalIsSkeleton_blackDia_neg (φ : HybridFormula P N) :
    NonCriticalIsSkeleton qSet ε_q .neg φ.blackDia ↔ NonCriticalIsSkeleton qSet ε_q .neg φ :=
  ncs_unary_pos_neg (hd := .blackDia) id (fun _ ↦ Iff.rfl) (fun _ ↦ id) (fun _ ↦ id)
    (fun _ _ ↦ Iff.rfl) (fun _ ↦ rfl) (Or.inr trivial)
@[simp] theorem nonCriticalIsSkeleton_blackDotDia_neg (φ : HybridFormula P N) :
    NonCriticalIsSkeleton qSet ε_q .neg φ.blackDotDia ↔ NonCriticalIsSkeleton qSet ε_q .neg φ :=
  ncs_unary_pos_neg (hd := .blackDotDia) id (fun _ ↦ Iff.rfl) (fun _ ↦ id) (fun _ ↦ id)
    (fun _ _ ↦ Iff.rfl) (fun _ ↦ rfl) (Or.inr trivial)
end NonCriticalIsSkeletonSimp

namespace Inequality
/-- $(\Omega, \epsilon_{\vec q})$-restricted receiving inequality on `qSet`: receiving on `qSet`
and every branch of $+\theta$ and $-\eta$ is a Skeleton branch. -/
def IsRestrictedReceivingOn (qSet : Set P) (ε_q : OrderType P) (ineq : Inequality P N) : Prop :=
  ineq.IsReceivingOn qSet ε_q ∧ IsSkeletonTree .pos ineq.lhs ∧ IsSkeletonTree .neg ineq.rhs
theorem isRestrictedReceivingOn_iff {qSet : Set P} {ε_q : OrderType P} {ineq : Inequality P N} :
    ineq.IsRestrictedReceivingOn qSet ε_q ↔
      ineq.IsReceivingOn qSet ε_q ∧ IsSkeletonTree .pos ineq.lhs ∧
        IsSkeletonTree .neg ineq.rhs := Iff.rfl

/-- Equivalent characterization of `IsRestrictedReceivingOn` via `NonCriticalIsSkeleton`. -/
theorem isRestrictedReceivingOn_iff_nonCriticalIsSkeleton {qSet : Set P} {ε_q : OrderType P}
    {ineq : Inequality P N} :
    ineq.IsRestrictedReceivingOn qSet ε_q ↔
      ineq.IsReceivingOn qSet ε_q ∧ NonCriticalIsSkeleton qSet ε_q .neg ineq.lhs ∧
        NonCriticalIsSkeleton qSet ε_q .pos ineq.rhs :=
  ⟨fun ⟨hrec, hL, hR⟩ ↦ ⟨hrec, .of_isSkeletonTree hL, .of_isSkeletonTree hR⟩,
    fun ⟨hrec, hL, hR⟩ ↦ ⟨hrec,
      (nonCriticalIsSkeleton_of_not_hasCriticalBranchOn
        (isEpsUniformOn_dual_iff_not_hasCriticalBranchOn.mp hrec.1)).mp hL,
      (nonCriticalIsSkeleton_of_not_hasCriticalBranchOn
        (isEpsUniformOn_dual_iff_not_hasCriticalBranchOn.mp hrec.2)).mp hR⟩⟩

/-- Left-solvable $(\Omega, \epsilon_{\vec q})$-restricted inequality on `qSet`. -/
def IsRestrictedSolvableLeftOn (qSet : Set P) (Ω : P → P → Prop) (ε_q : OrderType P)
    (ineq : Inequality P N) : Prop :=
  ineq.IsSolvableLeftOn qSet Ω ε_q ∧ NonCriticalIsSkeleton qSet ε_q .neg ineq.lhs ∧
    NonCriticalIsSkeleton qSet ε_q .pos ineq.rhs
theorem isRestrictedSolvableLeftOn_iff {qSet : Set P} {Ω : P → P → Prop} {ε_q : OrderType P}
    {ineq : Inequality P N} :
    ineq.IsRestrictedSolvableLeftOn qSet Ω ε_q ↔
      ineq.IsSolvableLeftOn qSet Ω ε_q ∧ NonCriticalIsSkeleton qSet ε_q .neg ineq.lhs ∧
        NonCriticalIsSkeleton qSet ε_q .pos ineq.rhs := Iff.rfl

/-- Right-solvable $(\Omega, \epsilon_{\vec q})$-restricted inequality on `qSet`. -/
def IsRestrictedSolvableRightOn (qSet : Set P) (Ω : P → P → Prop) (ε_q : OrderType P)
    (ineq : Inequality P N) : Prop :=
  ineq.IsSolvableRightOn qSet Ω ε_q ∧ NonCriticalIsSkeleton qSet ε_q .neg ineq.lhs ∧
    NonCriticalIsSkeleton qSet ε_q .pos ineq.rhs
theorem isRestrictedSolvableRightOn_iff {qSet : Set P} {Ω : P → P → Prop} {ε_q : OrderType P}
    {ineq : Inequality P N} :
    ineq.IsRestrictedSolvableRightOn qSet Ω ε_q ↔
      ineq.IsSolvableRightOn qSet Ω ε_q ∧ NonCriticalIsSkeleton qSet ε_q .neg ineq.lhs ∧
        NonCriticalIsSkeleton qSet ε_q .pos ineq.rhs := Iff.rfl

/-- $(\Omega, \epsilon_{\vec q})$-restricted solvable inequality on `qSet` (left- or
right-solvable). -/
def IsRestrictedSolvableOn (qSet : Set P) (Ω : P → P → Prop) (ε_q : OrderType P)
    (ineq : Inequality P N) : Prop :=
  ineq.IsRestrictedSolvableLeftOn qSet Ω ε_q ∨ ineq.IsRestrictedSolvableRightOn qSet Ω ε_q
theorem isRestrictedSolvableOn_iff {qSet : Set P} {Ω : P → P → Prop} {ε_q : OrderType P}
    {ineq : Inequality P N} :
    ineq.IsRestrictedSolvableOn qSet Ω ε_q ↔
      ineq.IsRestrictedSolvableLeftOn qSet Ω ε_q ∨
        ineq.IsRestrictedSolvableRightOn qSet Ω ε_q := Iff.rfl

theorem isRestrictedReceivingOn_rewriteSubord_iff {qSet : Set P} {ε_q : OrderType P}
    {ineq : Inequality P N} :
    ineq.rewriteSubord.IsRestrictedReceivingOn qSet ε_q ↔
      ineq.IsRestrictedReceivingOn qSet ε_q := by
  rw [isRestrictedReceivingOn_iff_nonCriticalIsSkeleton,
    isRestrictedReceivingOn_iff_nonCriticalIsSkeleton, isReceivingOn_rewriteSubord_iff]
  rcases ineq with ⟨θ, _ | _, η⟩ <;> [rfl; simp [Inequality.rewriteSubord_subordIneq] ]

theorem isRestrictedSolvableLeftOn_rewriteSubord_iff {qSet : Set P} {Ω : P → P → Prop}
    {ε_q : OrderType P} {ineq : Inequality P N} :
    ineq.rewriteSubord.IsRestrictedSolvableLeftOn qSet Ω ε_q ↔
      ineq.IsRestrictedSolvableLeftOn qSet Ω ε_q := by
  rw [isRestrictedSolvableLeftOn_iff, isRestrictedSolvableLeftOn_iff,
    isSolvableLeftOn_rewriteSubord_iff]
  rcases ineq with ⟨θ, _ | _, η⟩ <;> [rfl; simp [Inequality.rewriteSubord_subordIneq] ]

theorem isRestrictedSolvableRightOn_rewriteSubord_iff {qSet : Set P} {Ω : P → P → Prop}
    {ε_q : OrderType P} {ineq : Inequality P N} :
    ineq.rewriteSubord.IsRestrictedSolvableRightOn qSet Ω ε_q ↔
      ineq.IsRestrictedSolvableRightOn qSet Ω ε_q := by
  rw [isRestrictedSolvableRightOn_iff, isRestrictedSolvableRightOn_iff,
    isSolvableRightOn_rewriteSubord_iff]
  rcases ineq with ⟨θ, _ | _, η⟩ <;> [rfl; simp [Inequality.rewriteSubord_subordIneq] ]

theorem isRestrictedSolvableOn_rewriteSubord_iff {qSet : Set P} {Ω : P → P → Prop}
    {ε_q : OrderType P} {ineq : Inequality P N} :
    ineq.rewriteSubord.IsRestrictedSolvableOn qSet Ω ε_q ↔
      ineq.IsRestrictedSolvableOn qSet Ω ε_q := by
  rw [isRestrictedSolvableOn_iff, isRestrictedSolvableOn_iff,
    isRestrictedSolvableLeftOn_rewriteSubord_iff, isRestrictedSolvableRightOn_rewriteSubord_iff]
end Inequality

namespace ExistsStatement
/-- $(\Omega, \epsilon_{\vec q})$-restricted first-round good $\exists$-statement. -/
def IsRestrictedFirstRoundGood (Ω : P → P → Prop) (ε_q : OrderType P)
    (es : ExistsStatement P N) : Prop :=
  IsDependenceOrder Ω ∧ es.qVars.Nodup ∧
    ∀ ineq ∈ es.body,
      ineq.IsRestrictedReceivingOn {q | q ∈ es.qVars} ε_q ∨
        ineq.IsRestrictedSolvableOn {q | q ∈ es.qVars} Ω ε_q
theorem isRestrictedFirstRoundGood_iff {Ω : P → P → Prop} {ε_q : OrderType P}
    {es : ExistsStatement P N} :
    es.IsRestrictedFirstRoundGood Ω ε_q ↔
      IsDependenceOrder Ω ∧ es.qVars.Nodup ∧
        ∀ ineq ∈ es.body,
          ineq.IsRestrictedReceivingOn {q | q ∈ es.qVars} ε_q ∨
            ineq.IsRestrictedSolvableOn {q | q ∈ es.qVars} Ω ε_q := Iff.rfl

/-- Rewriting every subordination inequality in `es.body` preserves `IsRestrictedFirstRoundGood`.
-/
theorem isRestrictedFirstRoundGood_rewriteSubord_map {Ω : P → P → Prop} {ε_q : OrderType P}
    {es : ExistsStatement P N} (h : es.IsRestrictedFirstRoundGood Ω ε_q) :
    ExistsStatement.IsRestrictedFirstRoundGood Ω ε_q
      ⟨es.qVars, es.body.map Inequality.rewriteSubord⟩ := by
  rcases h with ⟨hΩ, hnodup, hbody⟩
  refine ⟨hΩ, hnodup, fun ineq hi ↦ ?_⟩
  rcases List.mem_map.mp hi with ⟨orig, horig, rfl⟩
  exact (hbody orig horig).imp Inequality.isRestrictedReceivingOn_rewriteSubord_iff.mpr
    Inequality.isRestrictedSolvableOn_rewriteSubord_iff.mpr
end ExistsStatement

namespace Pi2Statement
/-- $(\Omega, \epsilon_{\vec p}, \epsilon_{\vec q})$-restricted inductive $\Pi_2$-statement. -/
def IsRestrictedInductive (Ω : P → P → Prop) (ε_p ε_q : OrderType P)
    (stmt : Pi2Statement P N) : Prop :=
  IsDependenceOrder Ω ∧
    (∀ p ∈ stmt.freePropVars, ∀ q ∈ stmt.existsPart.qVars, Ω p q) ∧
    (∀ q ∈ stmt.existsPart.qVars, q ∉ systemPropVars stmt.antecedents) ∧
    stmt.HasNoNominals ∧ stmt.HasNoBlack ∧ stmt.HasNoDotted ∧
    stmt.existsPart.IsRestrictedFirstRoundGood Ω ε_q ∧
    ∀ ineq ∈ stmt.antecedents, ineq.IsReceiving ε_p ∨ ineq.IsSolvable Ω ε_p
theorem isRestrictedInductive_iff {Ω : P → P → Prop} {ε_p ε_q : OrderType P}
    {stmt : Pi2Statement P N} :
    stmt.IsRestrictedInductive Ω ε_p ε_q ↔
      IsDependenceOrder Ω ∧
        (∀ p ∈ stmt.freePropVars, ∀ q ∈ stmt.existsPart.qVars, Ω p q) ∧
        (∀ q ∈ stmt.existsPart.qVars, q ∉ systemPropVars stmt.antecedents) ∧
        stmt.HasNoNominals ∧ stmt.HasNoBlack ∧ stmt.HasNoDotted ∧
        stmt.existsPart.IsRestrictedFirstRoundGood Ω ε_q ∧
        ∀ ineq ∈ stmt.antecedents, ineq.IsReceiving ε_p ∨ ineq.IsSolvable Ω ε_p := Iff.rfl

/-- Existential restricted inductiveness of a $\Pi_2$-statement. -/
def IsRestrictedInductiveAny (stmt : Pi2Statement P N) : Prop :=
  ∃ Ω ε_p ε_q, stmt.IsRestrictedInductive Ω ε_p ε_q
theorem isRestrictedInductiveAny_iff {stmt : Pi2Statement P N} :
    stmt.IsRestrictedInductiveAny ↔ ∃ Ω ε_p ε_q, stmt.IsRestrictedInductive Ω ε_p ε_q := Iff.rfl
end Pi2Statement

/-! ### Non-Vacuity Witness: Transitivity $\Pi_2$-Statement -/

/-- The transitivity $\Pi_2$-statement
$a \prec b \Rightarrow \exists c\,(a \prec c \mathbin{\&} c \prec b)$. -/
def transitivityPi2 (a b c : P) : Pi2Statement P N :=
  ⟨[.subordIneq (.var a) (.var b)],
    ⟨[c], [.subordIneq (.var a) (.var c), .subordIneq (.var c) (.var b)]⟩⟩

private lemma mem_propVars_var_iff {P : Type u} {N : Type v} {p q : P} :
    p ∈ (HybridFormula.var q : HybridFormula P N).propVars ↔ p = q :=
  HybridFormula.mem_propVars_iff

/-- Non-vacuity witness: for pairwise distinct $a, b, c$, `transitivityPi2 a b c` is restricted
inductive with dependence order $a <_\Omega b <_\Omega c$ and all-positive order-types. -/
theorem isRestrictedInductive_transitivityPi2 {a b c : P} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    (transitivityPi2 (N := N) a b c).IsRestrictedInductive
      (fun x y ↦ (x = a ∧ (y = b ∨ y = c)) ∨ (x = b ∧ y = c))
      (fun _ ↦ .pos) (fun _ ↦ .pos) := by
  have hΩ : IsDependenceOrder (fun x y : P ↦ (x = a ∧ (y = b ∨ y = c)) ∨ (x = b ∧ y = c)) := by
    refine ⟨fun x hx ↦ ?_, fun x y z hxy hyz ↦ ?_⟩
    · rcases hx with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hab rfl; exact hac rfl; exact hbc rfl]
    · rcases hxy with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hyz with ⟨h₁, _⟩ | ⟨h₁, rfl⟩ <;>
        first | exact absurd h₁.symm hab | exact absurd h₁.symm hac |
          exact absurd h₁.symm hbc | exact Or.inl ⟨rfl, Or.inr rfl⟩
  refine ⟨hΩ, ?_, ?_, by simp [transitivityPi2], by simp [transitivityPi2],
    by simp [transitivityPi2], ?_, ?_⟩
  · intro p hp q hq
    simp only [transitivityPi2, Pi2Statement.mem_freePropVars_iff, List.mem_cons,
      List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, Inequality.mem_propVars_iff,
      mem_propVars_var_iff] at hp hq
    subst hq
    rcases hp with (rfl | rfl) | ⟨(rfl | rfl) | (rfl | rfl), hnc⟩ <;>
      first | exact Or.inl ⟨rfl, Or.inr rfl⟩ | exact Or.inr ⟨rfl, rfl⟩ | exact absurd rfl hnc
  · intro q hq hmem
    simp only [transitivityPi2, List.mem_singleton, mem_systemPropVars_iff, exists_eq_left,
      Inequality.mem_propVars_iff, mem_propVars_var_iff] at hq hmem
    subst hq; exact hmem.elim hac.symm hbc.symm
  · refine ⟨hΩ, List.nodup_singleton c, fun ineq hineq ↦ ?_⟩
    simp only [transitivityPi2, List.mem_cons, List.not_mem_nil, or_false] at hineq
    rcases hineq with rfl | rfl
    · refine Or.inr (Or.inr ⟨⟨fun p hp t hocc ↦ ?_, ⟨c, List.mem_singleton.mpr rfl, by simp⟩,
        trivial, fun p ⟨_, hp⟩ r hr ↦ ?_⟩, by simp, by simp⟩)
      · simp only [HybridFormula.occursInSigned_var] at hocc
        exact absurd (hocc.2.trans (List.mem_singleton.mp hp)) hac
      · simp only [HybridFormula.occursInSigned_var] at hp
        rw [mem_propVars_var_iff] at hr; exact Or.inl ⟨hr, Or.inr hp.2.symm⟩
    · refine Or.inl ⟨⟨fun p hp t hocc ↦ ?_, fun p hp t hocc ↦ ?_⟩, trivial, trivial⟩
      · simp only [HybridFormula.occursInSigned_var] at hocc; simp [hocc.1]
      · simp only [HybridFormula.occursInSigned_var] at hocc
        exact absurd (hocc.2.trans (List.mem_singleton.mp hp)) hbc
  · intro ineq hineq
    simp only [transitivityPi2, List.mem_singleton] at hineq; subst hineq
    refine Or.inr (Or.inr ⟨fun p _ t hocc ↦ ?_, ⟨b, trivial, by simp⟩, trivial,
      fun p ⟨_, hp⟩ r hr ↦ ?_⟩)
    · simp only [HybridFormula.occursInSigned_var] at hocc; simp [hocc.1]
    · simp only [HybridFormula.occursInSigned_var] at hp
      rw [HybridFormula.mem_propVars_iff] at hr; exact Or.inl ⟨hr, Or.inl hp.2.symm⟩

/-- Existential restricted-inductive non-vacuity witness on `transitivityPi2`. -/
theorem isRestrictedInductiveAny_transitivityPi2 {a b c : P} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : (transitivityPi2 (N := N) a b c).IsRestrictedInductiveAny :=
  ⟨_, _, _, isRestrictedInductive_transitivityPi2 hab hac hbc⟩

/-- Concrete topologically correct First Half execution on the existential consequent of
`transitivityPi2 a b c`, eliminating $c$ via right-handed Ackermann to produce
${\diamdot}{\diamdot}a \le b$. -/
noncomputable def transitivityPi2FirstHalf {a b c : P} (hac : a ≠ c) (hbc : b ≠ c) :
    Pi2FirstHalfExecution (transitivityPi2 (N := N) a b c).existsPart
      [.leIneq (.dotDia (.dotDia (.var a))) (.var b)] where
  preprocessed :=
    ⟨[c], [.leIneq (.dotDia (.var a)) (.var c), .leIneq (.dotDia (.var c)) (.var b)]⟩
  stage1 := existsStage1Reduces_rewriteSubord_all (transitivityPi2 (N := N) a b c).existsPart
  preprocessed_allLe := by simp
  trace :=
    .rightAck c [.dotDia (.var a)] [.leIneq (.dotDia (.var c)) (.var b)]
      (List.Perm.refl _) (by simp)
      ⟨List.Perm.refl _, by simp [Ne.symm hac], by simp [hbc], by simp [Inequality.subst_def, hbc]⟩
      (.refl _)

/-- The First Half execution `transitivityPi2FirstHalf` is topologically correct. -/
theorem transitivityPi2FirstHalf_isTopologicallyCorrect {a b c : P} (hac : a ≠ c) (hbc : b ≠ c) :
    (transitivityPi2FirstHalf (N := N) hac hbc).trace.IsTopologicallyCorrect := by
  intro S hS ineq hineq _
  change S ∈ [ [.leIneq (.dotDia (.var a)) (.var c), .leIneq (.dotDia (.var c)) (.var b)] ] at hS
  simp only [List.mem_singleton] at hS; subst hS
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hineq
  rcases hineq with rfl | rfl <;> exact ⟨⟨rfl, trivial⟩, trivial⟩

/-- Non-vacuity witness showing `transitivityPi2 a b c` is also inductive (`IsInductive`). -/
theorem isInductive_transitivityPi2 {a b c : P} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (transitivityPi2 (N := N) a b c).IsInductive (fun x y ↦ x = a ∧ y = b) (fun _ ↦ .pos) := by
  refine ⟨by simp [transitivityPi2], by simp [transitivityPi2],
    [.leIneq (.dotDia (.dotDia (.var a))) (.var b)], ⟨transitivityPi2FirstHalf hac hbc⟩,
    ⟨fun _ ⟨h₁, h₂⟩ ↦ hab (h₁.symm.trans h₂),
      fun _ _ _ ⟨_, h₂⟩ ⟨h₃, _⟩ ↦ False.elim (hab (h₃.symm.trans h₂))⟩, ?_, ?_⟩
  · intro ineq hineq
    simp only [transitivityPi2, List.mem_singleton] at hineq; subst hineq
    refine Or.inr (Or.inr ⟨fun p _ t hocc ↦ ?_, ⟨b, trivial, by simp⟩, trivial,
      fun p ⟨_, hp⟩ r hr ↦ ?_⟩)
    · simp only [HybridFormula.occursInSigned_var] at hocc; simp [hocc.1]
    · simp only [HybridFormula.occursInSigned_var] at hp
      rw [HybridFormula.mem_propVars_iff] at hr; exact ⟨hr, hp.2.symm⟩
  · intro cons hcons
    simp only [List.mem_singleton] at hcons; subst hcons; exact ⟨trivial, trivial⟩

/-- Existential inductive non-vacuity witness on `transitivityPi2`. -/
theorem isInductiveAny_transitivityPi2 {a b c : P} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (transitivityPi2 (N := N) a b c).IsInductiveAny :=
  ⟨_, _, isInductive_transitivityPi2 hab hac hbc⟩

end InductivePi2

/-! ## Section 14: Soundness of $\mathsf{ALBA}^{\Pi_2}$ -/

section SoundnessPi2

variable {X : Type w} {P : Type u} {N : Type v}

private lemma satisfiesMetaConj_replace_one_pi2 (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (L₁ L₂ : MetaConjIneq P N) {ineq ineq' : Inequality P N}
    (h : SatisfiesIneq R R' V J ineq ↔ SatisfiesIneq R R' V J ineq') :
    SatisfiesMetaConj R R' V J (L₁ ++ ineq :: L₂) ↔
      SatisfiesMetaConj R R' V J (L₁ ++ ineq' :: L₂) := by
  simp only [satisfiesMetaConj_def, List.mem_append, List.mem_cons]
  exact ⟨fun H x hx ↦ by
      rcases hx with h₁ | rfl | h₂ <;>
        [exact H x (Or.inl h₁); exact h.mp (H ineq (Or.inr (Or.inl rfl)));
          exact H x (Or.inr (Or.inr h₂))],
    fun H x hx ↦ by
      rcases hx with h₁ | rfl | h₂ <;>
        [exact H x (Or.inl h₁); exact h.mpr (H ineq' (Or.inr (Or.inl rfl)));
          exact H x (Or.inr (Or.inr h₂))]⟩

private lemma satisfiesMetaConj_replace_two_pi2 (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (L₁ L₂ : MetaConjIneq P N) {ineq ineq₁ ineq₂ : Inequality P N}
    (h : SatisfiesIneq R R' V J ineq ↔
      SatisfiesIneq R R' V J ineq₁ ∧ SatisfiesIneq R R' V J ineq₂) :
    SatisfiesMetaConj R R' V J (L₁ ++ ineq :: L₂) ↔
      SatisfiesMetaConj R R' V J (L₁ ++ ineq₁ :: ineq₂ :: L₂) := by
  simp only [satisfiesMetaConj_def, List.mem_append, List.mem_cons]
  exact ⟨fun H x hx ↦ by
      rcases hx with h₁ | rfl | rfl | h₂
      · exact H x (Or.inl h₁)
      · exact (h.mp (H ineq (Or.inr (Or.inl rfl)))).1
      · exact (h.mp (H ineq (Or.inr (Or.inl rfl)))).2
      · exact H x (Or.inr (Or.inr h₂)),
    fun H x hx ↦ by
      rcases hx with h₁ | rfl | h₂
      · exact H x (Or.inl h₁)
      · exact h.mpr ⟨H ineq₁ (Or.inr (Or.inl rfl)), H ineq₂ (Or.inr (Or.inr (Or.inl rfl)))⟩
      · exact H x (Or.inr (Or.inr (Or.inr h₂)))⟩

private lemma setRel_image_mono_pi2 (R : SetRel X X) {A B : Set X} (h : A ⊆ B) :
    R.image A ⊆ R.image B := fun _ hy ↦
  let ⟨x, hx, hxy⟩ := SetRel.mem_image.mp hy; SetRel.mem_image.mpr ⟨x, h hx, hxy⟩

private lemma satisfiesMetaConj_subst_iff_pi2 (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (body : MetaConjIneq P N) (q : P) (η : HybridFormula P N) :
    SatisfiesMetaConj R R' V J (body.map (·.subst q η)) ↔
      SatisfiesMetaConj R R' (updateProp V q (η.truthSet R R' V J)) J body := by
  simp only [satisfiesMetaConj_def, List.mem_map]
  refine ⟨fun H i hi ↦ ?_, fun H _ ⟨i, hi, hEq⟩ ↦ ?_⟩
  · have hs := H (i.subst q η) ⟨i, hi, rfl⟩
    cases hr : i.rel <;> simpa [Inequality.subst_def, hr, HybridFormula.truthSet_subst] using hs
  · subst hEq; cases hr : i.rel <;>
      simpa [Inequality.subst_def, hr, HybridFormula.truthSet_subst] using H i hi

private lemma satisfiesIneq_mono_subset (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) {q : P} {ineq : Inequality P N}
    (hpos : ineq.lhs.IsPositiveIn q) (hneg : ineq.rhs.IsNegativeIn q)
    {A B : Set X} (hAB : A ⊆ B) (hB : SatisfiesIneq R R' (updateProp V q B) J ineq) :
    SatisfiesIneq R R' (updateProp V q A) J ineq := by
  have hl := HybridFormula.truthSet_mono_of_isPositiveIn R R' V J hpos hAB
  have hr := HybridFormula.truthSet_anti_of_isNegativeIn R R' V J hneg hAB
  cases hrel : ineq.rel <;> simp only [satisfiesIneq_def, hrel] at hB ⊢
  · exact hl.trans (hB.trans hr)
  · exact (setRel_image_mono_pi2 R hl).trans (hB.trans hr)

private lemma satisfiesIneq_anti_subset (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) {q : P} {ineq : Inequality P N}
    (hneg : ineq.lhs.IsNegativeIn q) (hpos : ineq.rhs.IsPositiveIn q)
    {A B : Set X} (hAB : A ⊆ B) (hA : SatisfiesIneq R R' (updateProp V q A) J ineq) :
    SatisfiesIneq R R' (updateProp V q B) J ineq := by
  have hl := HybridFormula.truthSet_anti_of_isNegativeIn R R' V J hneg hAB
  have hr := HybridFormula.truthSet_mono_of_isPositiveIn R R' V J hpos hAB
  cases hrel : ineq.rel <;> simp only [satisfiesIneq_def, hrel] at hA ⊢
  · exact hl.trans (hA.trans hr)
  · exact (setRel_image_mono_pi2 R hl).trans (hA.trans hr)

private lemma exists_set_monoElim_iff (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) {q : P} {body : MetaConjIneq P N}
    (hm : ∀ ineq ∈ body, ineq.lhs.IsPositiveIn q ∧ ineq.rhs.IsNegativeIn q) :
    (∃ A : Set X, SatisfiesMetaConj R R' (updateProp V q A) J body) ↔
      SatisfiesMetaConj R R' V J (body.map (·.subst q .bot)) := by
  rw [satisfiesMetaConj_subst_iff_pi2, HybridFormula.truthSet_bot]
  exact ⟨fun ⟨A, hA⟩ i hi ↦ satisfiesIneq_mono_subset R R' V J (hm i hi).1 (hm i hi).2
      (Set.empty_subset A) (hA i hi), fun h ↦ ⟨∅, h⟩⟩

private lemma exists_set_antiElim_iff (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) {q : P} {body : MetaConjIneq P N}
    (ha : ∀ ineq ∈ body, ineq.lhs.IsNegativeIn q ∧ ineq.rhs.IsPositiveIn q) :
    (∃ A : Set X, SatisfiesMetaConj R R' (updateProp V q A) J body) ↔
      SatisfiesMetaConj R R' V J (body.map (·.subst q .top)) := by
  rw [satisfiesMetaConj_subst_iff_pi2, HybridFormula.truthSet_top]
  exact ⟨fun ⟨A, hA⟩ i hi ↦ satisfiesIneq_anti_subset R R' V J (ha i hi).1 (ha i hi).2
      (Set.subset_univ A) (hA i hi), fun h ↦ ⟨Set.univ, h⟩⟩

private lemma exists_clopen_monoElim_iff [TopologicalSpace X] (R R' : SetRel X X)
    (V : AdmissibleValuation X P) (J : NominalValuation X N) {q : P} {body : MetaConjIneq P N}
    (hm : ∀ ineq ∈ body, ineq.lhs.IsPositiveIn q ∧ ineq.rhs.IsNegativeIn q) :
    (∃ A : TopologicalSpace.Clopens X,
        SatisfiesMetaConj R R' (updateAdmissible V q A).toArbitrary J body) ↔
      SatisfiesMetaConj R R' V.toArbitrary J (body.map (·.subst q .bot)) := by
  rw [satisfiesMetaConj_subst_iff_pi2, HybridFormula.truthSet_bot]
  exact ⟨fun ⟨A, hA⟩ i hi ↦ satisfiesIneq_mono_subset R R' V.toArbitrary J (hm i hi).1
      (hm i hi).2 (Set.empty_subset _) (AdmissibleValuation.toArbitrary_updateAdmissible V q A ▸
        hA i hi), fun h ↦ ⟨⊥, by rwa [AdmissibleValuation.toArbitrary_updateAdmissible]⟩⟩

private lemma exists_clopen_antiElim_iff [TopologicalSpace X] (R R' : SetRel X X)
    (V : AdmissibleValuation X P) (J : NominalValuation X N) {q : P} {body : MetaConjIneq P N}
    (ha : ∀ ineq ∈ body, ineq.lhs.IsNegativeIn q ∧ ineq.rhs.IsPositiveIn q) :
    (∃ A : TopologicalSpace.Clopens X,
        SatisfiesMetaConj R R' (updateAdmissible V q A).toArbitrary J body) ↔
      SatisfiesMetaConj R R' V.toArbitrary J (body.map (·.subst q .top)) := by
  rw [satisfiesMetaConj_subst_iff_pi2, HybridFormula.truthSet_top]
  exact ⟨fun ⟨A, hA⟩ i hi ↦ satisfiesIneq_anti_subset R R' V.toArbitrary J (ha i hi).1
      (ha i hi).2 (Set.subset_univ _) (AdmissibleValuation.toArbitrary_updateAdmissible V q A ▸
        hA i hi), fun h ↦ ⟨⊤, by rwa [AdmissibleValuation.toArbitrary_updateAdmissible]⟩⟩

/-- Arbitrary-valuation soundness of a single First Half Stage 1 step. -/
theorem satisfiesExistsArb_iff_of_stage1Step (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) {es es' : ExistsStatement P N} (h : ExistsStage1Step es es') :
    SatisfiesExistsArb R R' V J es.qVars es.body ↔
      SatisfiesExistsArb R R' V J es'.qVars es'.body := by
  cases h with
  | distrib qVars L₁ L₂ hd =>
    exact satisfiesExistsArb_congr_body R R' V J qVars fun V' ↦
      satisfiesMetaConj_replace_one_pi2 R R' V' J L₁ L₂
        (satisfiesIneq_iff_of_ineqDistribStep hd R R' V' J)
  | split qVars L₁ L₂ hs =>
    exact satisfiesExistsArb_congr_body R R' V J qVars fun V' ↦
      satisfiesMetaConj_replace_two_pi2 R R' V' J L₁ L₂
        (satisfiesIneq_iff_of_splitIneq hs R R' V' J)
  | monoElim qVars qs q body hperm _ hmono =>
    exact (satisfiesExistsArb_of_perm_qVars R R' V J
        (hperm.trans (List.perm_append_singleton q qs).symm) body).trans
      (satisfiesExistsArb_append_singleton_iff R R' V J qs q fun V' ↦
        exists_set_monoElim_iff R R' V' J hmono)
  | antiElim qVars qs q body hperm _ hanti =>
    exact (satisfiesExistsArb_of_perm_qVars R R' V J
        (hperm.trans (List.perm_append_singleton q qs).symm) body).trans
      (satisfiesExistsArb_append_singleton_iff R R' V J qs q fun V' ↦
        exists_set_antiElim_iff R R' V' J hanti)
  | rewriteSubord qVars L₁ L₂ θ η =>
    exact satisfiesExistsArb_congr_body R R' V J qVars fun V' ↦
      satisfiesMetaConj_replace_one_pi2 R R' V' J L₁ L₂
        (satisfiesIneq_subord_iff_dotDia R R' V' J θ η)

/-- Arbitrary-valuation soundness of reflexive-transitive First Half Stage 1 reductions. -/
theorem satisfiesExistsArb_iff_of_stage1Reduces (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) {es es' : ExistsStatement P N} (h : ExistsStage1Reduces es es') :
    SatisfiesExistsArb R R' V J es.qVars es.body ↔
      SatisfiesExistsArb R R' V J es'.qVars es'.body := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hstep ih => exact ih.trans (satisfiesExistsArb_iff_of_stage1Step R R' V J hstep)

/-- Arbitrary-valuation soundness of a single non-Ackermann First Half Stage 2 step. -/
theorem satisfiesExistsArb_iff_of_nonAckStep (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) {es es' : ExistsStatement P N} (h : ExistsNonAckStep es es') :
    SatisfiesExistsArb R R' V J es.qVars es.body ↔
      SatisfiesExistsArb R R' V J es'.qVars es'.body := by
  cases h with
  | split qVars L₁ L₂ _ hs =>
    exact satisfiesExistsArb_congr_body R R' V J qVars fun V' ↦
      satisfiesMetaConj_replace_two_pi2 R R' V' J L₁ L₂
        (satisfiesIneq_iff_of_splitIneq hs R R' V' J)
  | residuation qVars L₁ L₂ hr =>
    exact satisfiesExistsArb_congr_body R R' V J qVars fun V' ↦
      satisfiesMetaConj_replace_one_pi2 R R' V' J L₁ L₂
        (satisfiesIneq_iff_of_residuationRule hr R R' V' J)

/-- Arbitrary-valuation soundness of any First Half Stage 2 trace. -/
theorem satisfiesExistsArb_iff_of_stage2Trace (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) {es es' : ExistsStatement P N} (t : ExistsStage2Trace es es') :
    SatisfiesExistsArb R R' V J es.qVars es.body ↔
      SatisfiesExistsArb R R' V J es'.qVars es'.body := by
  induction t with
  | refl _ => exact Iff.rfl
  | nonAck h _ ih => exact (satisfiesExistsArb_iff_of_nonAckStep R R' V J h).trans ih
  | @rightAck qVars qs body body' _ q θs rest hperm _ hr _ ih =>
    exact ((satisfiesExistsArb_of_perm_qVars R R' V J
        (hperm.trans (List.perm_append_singleton q qs).symm) body).trans
      (satisfiesExistsArb_append_singleton_iff R R' V J qs q fun V' ↦
        (exists_valuation_iff_of_rightAckermannStep R R' V' J hr).symm)).trans ih
  | @leftAck qVars qs body body' _ q θs rest hperm _ hl _ ih =>
    exact ((satisfiesExistsArb_of_perm_qVars R R' V J
        (hperm.trans (List.perm_append_singleton q qs).symm) body).trans
      (satisfiesExistsArb_append_singleton_iff R R' V J qs q fun V' ↦
        (exists_valuation_iff_of_leftAckermannStep R R' V' J hl).symm)).trans ih

/-- Arbitrary-valuation soundness of a complete First Half execution: satisfaction of `es` is
equivalent to satisfaction of its quantifier-free output `outBody`. -/
theorem satisfiesExistsArb_iff_of_firstHalfExecution (R R' : SetRel X X)
    (V : ArbitraryValuation X P) (J : NominalValuation X N) {es : ExistsStatement P N}
    {outBody : MetaConjIneq P N} (exec : Pi2FirstHalfExecution es outBody) :
    SatisfiesExistsArb R R' V J es.qVars es.body ↔ SatisfiesMetaConj R R' V J outBody :=
  (satisfiesExistsArb_iff_of_stage1Reduces R R' V J exec.stage1).trans
    (satisfiesExistsArb_iff_of_stage2Trace R R' V J exec.trace)

/-- First Half soundness at the validity level: arbitrary validity of `stmt` is equivalent to
arbitrary validity of the intermediate quasi-inequality `stmt.antecedents ⇒ midBody`. -/
theorem arbitrarilyValidPi2_iff_midQuasi (R R' : SetRel X X) {stmt : Pi2Statement P N}
    {midBody : MetaConjIneq P N} (exec : Pi2FirstHalfExecution stmt.existsPart midBody) :
    ArbitrarilyValidPi2 R R' stmt ↔ ArbitrarilyValidQuasi R R' ⟨stmt.antecedents, midBody⟩ :=
  forall_congr' fun V ↦ forall_congr' fun J ↦ imp_congr_right fun _ ↦
    satisfiesExistsArb_iff_of_firstHalfExecution R R' V J exec

/-- Soundness of $\mathsf{ALBA}^{\Pi_2}$ with respect to arbitrary valuations: arbitrary
validity of `stmt` on $(X, R, R')$ is equivalent to
first-order realization of `standardTranslationQuasi q_out` for every `q_out ∈ outQuasis` and
every nominal valuation $J : N \to X$. -/
theorem pi2Alba_soundness (R R' : SetRel X X) {stmt : Pi2Statement P N}
    {outQuasis : List (QuasiInequality P N)} (exec : Pi2AlbaExecution stmt outQuasis) :
    ArbitrarilyValidPi2 R R' stmt ↔
      ∀ q_out ∈ outQuasis, ∀ J : NominalValuation X N,
        @Sentence.Realize (birelLanguage P N) X (toBirelStructure R R' (fun _ ↦ ∅) J)
          (standardTranslationQuasi q_out) :=
  (arbitrarilyValidPi2_iff_midQuasi R R' exec.firstHalf).trans
    (alba_soundness R R' exec.secondHalf)

/-- Soundness of $\mathsf{ALBA}^{\Pi_2}$ with respect to arbitrary valuations, expressed via
`albaOutputFO outQuasis`. -/
theorem pi2Alba_soundness_albaOutputFO (R R' : SetRel X X) {stmt : Pi2Statement P N}
    {outQuasis : List (QuasiInequality P N)} (exec : Pi2AlbaExecution stmt outQuasis) :
    ArbitrarilyValidPi2 R R' stmt ↔
      ∀ J : NominalValuation X N,
        @Sentence.Realize (birelLanguage P N) X (toBirelStructure R R' (fun _ ↦ ∅) J)
          (albaOutputFO outQuasis) :=
  (arbitrarilyValidPi2_iff_midQuasi R R' exec.firstHalf).trans
    (alba_soundness_albaOutputFO R R' exec.secondHalf)

/-- Admissible-valuation soundness of a single First Half Stage 1 step on any topological space. -/
theorem satisfiesExistsAdm_iff_of_stage1Step [TopologicalSpace X] (R R' : SetRel X X)
    (V : AdmissibleValuation X P) (J : NominalValuation X N) {es es' : ExistsStatement P N}
    (h : ExistsStage1Step es es') :
    SatisfiesExistsAdm R R' V J es.qVars es.body ↔
      SatisfiesExistsAdm R R' V J es'.qVars es'.body := by
  cases h with
  | distrib qVars L₁ L₂ hd =>
    exact satisfiesExistsAdm_congr_body R R' V J qVars fun V' ↦
      satisfiesMetaConj_replace_one_pi2 R R' V'.toArbitrary J L₁ L₂
        (satisfiesIneq_iff_of_ineqDistribStep hd R R' V'.toArbitrary J)
  | split qVars L₁ L₂ hs =>
    exact satisfiesExistsAdm_congr_body R R' V J qVars fun V' ↦
      satisfiesMetaConj_replace_two_pi2 R R' V'.toArbitrary J L₁ L₂
        (satisfiesIneq_iff_of_splitIneq hs R R' V'.toArbitrary J)
  | monoElim qVars qs q body hperm _ hmono =>
    exact (satisfiesExistsAdm_of_perm_qVars R R' V J
        (hperm.trans (List.perm_append_singleton q qs).symm) body).trans
      (satisfiesExistsAdm_append_singleton_iff R R' V J qs q fun V' ↦
        exists_clopen_monoElim_iff R R' V' J hmono)
  | antiElim qVars qs q body hperm _ hanti =>
    exact (satisfiesExistsAdm_of_perm_qVars R R' V J
        (hperm.trans (List.perm_append_singleton q qs).symm) body).trans
      (satisfiesExistsAdm_append_singleton_iff R R' V J qs q fun V' ↦
        exists_clopen_antiElim_iff R R' V' J hanti)
  | rewriteSubord qVars L₁ L₂ θ η =>
    exact satisfiesExistsAdm_congr_body R R' V J qVars fun V' ↦
      satisfiesMetaConj_replace_one_pi2 R R' V'.toArbitrary J L₁ L₂
        (satisfiesIneq_subord_iff_dotDia R R' V'.toArbitrary J θ η)

/-- Admissible-valuation soundness of reflexive-transitive First Half Stage 1 reductions. -/
theorem satisfiesExistsAdm_iff_of_stage1Reduces [TopologicalSpace X] (R R' : SetRel X X)
    (V : AdmissibleValuation X P) (J : NominalValuation X N) {es es' : ExistsStatement P N}
    (h : ExistsStage1Reduces es es') :
    SatisfiesExistsAdm R R' V J es.qVars es.body ↔
      SatisfiesExistsAdm R R' V J es'.qVars es'.body := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hstep ih => exact ih.trans (satisfiesExistsAdm_iff_of_stage1Step R R' V J hstep)

/-- Admissible-valuation soundness of a single non-Ackermann First Half Stage 2 step. -/
theorem satisfiesExistsAdm_iff_of_nonAckStep [TopologicalSpace X] (R R' : SetRel X X)
    (V : AdmissibleValuation X P) (J : NominalValuation X N) {es es' : ExistsStatement P N}
    (h : ExistsNonAckStep es es') :
    SatisfiesExistsAdm R R' V J es.qVars es.body ↔
      SatisfiesExistsAdm R R' V J es'.qVars es'.body := by
  cases h with
  | split qVars L₁ L₂ _ hs =>
    exact satisfiesExistsAdm_congr_body R R' V J qVars fun V' ↦
      satisfiesMetaConj_replace_two_pi2 R R' V'.toArbitrary J L₁ L₂
        (satisfiesIneq_iff_of_splitIneq hs R R' V'.toArbitrary J)
  | residuation qVars L₁ L₂ hr =>
    exact satisfiesExistsAdm_congr_body R R' V J qVars fun V' ↦
      satisfiesMetaConj_replace_one_pi2 R R' V'.toArbitrary J L₁ L₂
        (satisfiesIneq_iff_of_residuationRule hr R R' V'.toArbitrary J)

end SoundnessPi2

end Papers.arxiv_2206_05509.ModalSubord
