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

public import Papers.arxiv_2206_05509.SyntaxSemantics

/-!
# The Algorithm $\mathsf{ALBA}$ for Quasi-Inequalities

This module formalizes the correspondence algorithm $\mathsf{ALBA}$ for quasi-inequalities in
modal subordination algebras (Section 6 of `arXiv:2206.05509v1`):

- **Stage 1 — Preprocessing and first approximation**:
  - Polarity-aware contextual distribution rewriting (`ModalSubord.DistribStep`,
    `ModalSubord.IneqDistribStep`), gated by `allowBlack : Bool` so `allowBlack = false` captures
    the exact Part I rule set of Figures 1 and 2 while `allowBlack = true` additionally supports
    black modalities for Part II.
  - Splitting rules (`ModalSubord.SplitIneq`) for $\le$ and $\prec$, monotone and antitone
    variable-elimination rules (`ModalSubord.QuasiInequality.IsMonotoneEliminable`,
    `ModalSubord.QuasiInequality.IsAntitoneEliminable`), subordination rewriting
    (`ModalSubord.Inequality.rewriteSubord`), Stage 1 reduction (`ModalSubord.Stage1Step`,
    `ModalSubord.Stage1Reduces`), consequent splitting (`ModalSubord.preprocessSplit`), and first
    approximation (`ModalSubord.initSystem`, `ModalSubord.goalIneq`).
- **Stage 2 & Stage 3 — Reduction–elimination cycle and first-order output**:
  - Stage 2 systems (`ModalSubord.System`), the standard residuation rules (including
    contraposition, `ModalSubord.ResiduationRule`) and 4 inverse black residuation rules
    (`ModalSubord.BlackResiduationRule`), the 5 standard approximation rules
    (`ModalSubord.ApproxStep`) and 4 black approximation rules (`ModalSubord.BlackApproxStep`),
    and the right-handed and left-handed Ackermann rules (`ModalSubord.RightAckermannStep`,
    `ModalSubord.LeftAckermannStep`, `ModalSubord.AckermannStep`,
    `ModalSubord.IsLiteralNonemptyAckermann`).
  - Non-Ackermann steps (`ModalSubord.NonAckermannStep`), general Stage 2 steps and reductions
    (`ModalSubord.Stage2Step`, `ModalSubord.Stage2Reduces`), constructive execution traces
    (`ModalSubord.Stage2Trace`), complete $\mathsf{ALBA}$ executions (`ModalSubord.AlbaBranch`,
    `ModalSubord.AlbaBranchList`, `ModalSubord.AlbaExecution`, `ModalSubord.PureAlbaExecution`),
    and first-order sentence output (`ModalSubord.albaOutputFO`).

## Main declarations

- `ModalSubord.DistribStep`, `ModalSubord.IneqDistribStep`, `ModalSubord.SplitIneq`,
  `ModalSubord.Inequality.rewriteSubord`, `ModalSubord.Stage1Step`, `ModalSubord.Stage1Reduces`,
  `ModalSubord.preprocessSplit`, `ModalSubord.initSystem`, `ModalSubord.goalIneq`.
- `ModalSubord.System`, `ModalSubord.IsFreshNom`, `ModalSubord.ResiduationRule`,
  `ModalSubord.BlackResiduationRule`, `ModalSubord.ApproxStep`, `ModalSubord.BlackApproxStep`,
  `ModalSubord.RightAckermannStep`, `ModalSubord.LeftAckermannStep`, `ModalSubord.AckermannStep`,
  `ModalSubord.IsLiteralNonemptyAckermann`, `ModalSubord.NonAckermannStep`,
  `ModalSubord.Stage2Step`, `ModalSubord.Stage2Reduces`, `ModalSubord.Stage2Trace`.
- `ModalSubord.AlbaBranch`, `ModalSubord.AlbaBranchList`, `ModalSubord.AlbaExecution`,
  `ModalSubord.PureAlbaExecution`, `ModalSubord.albaOutputFO`,
  `ModalSubord.truthSet_eq_of_distribStep`, `ModalSubord.realize_albaOutputFO_iff`.

## Source correspondence

- `Modal_Subord_Algebra.tex` (Section 6 ,
  Stage 1, Figures 1–2 ,
  , lines 675–1148): `ModalSubord.DistribStep`,
  `ModalSubord.IneqDistribStep`, `ModalSubord.SplitIneq`,
  `ModalSubord.QuasiInequality.IsMonotoneEliminable`,
  `ModalSubord.QuasiInequality.IsAntitoneEliminable`, `ModalSubord.Inequality.rewriteSubord`,
  `ModalSubord.Stage1Step`, `ModalSubord.Stage1Reduces`, `ModalSubord.preprocessSplit`,
  `ModalSubord.initSystem`, `ModalSubord.goalIneq`.
- `Modal_Subord_Algebra.tex` (Section 6 ,
  Stage 2  and Stage 3, lines 1149–1285):
  `ModalSubord.ResiduationRule`, `ModalSubord.BlackResiduationRule`, `ModalSubord.ApproxStep`,
  `ModalSubord.BlackApproxStep`, `ModalSubord.RightAckermannStep`,
  `ModalSubord.LeftAckermannStep`, `ModalSubord.AckermannStep`,
  `ModalSubord.IsLiteralNonemptyAckermann`, `ModalSubord.NonAckermannStep`,
  `ModalSubord.Stage2Step`, `ModalSubord.Stage2Reduces`, `ModalSubord.Stage2Trace`,
  `ModalSubord.AlbaBranch`, `ModalSubord.AlbaBranchList`, `ModalSubord.AlbaExecution`,
  `ModalSubord.PureAlbaExecution`, `ModalSubord.albaOutputFO`.

## Formalization Notes

None in Section 6 (`RightAckermannStep` and `LeftAckermannStep` naturally allow `θs = []`,
substituting $\bot$ or $\top$ when $n = 0$; `IsLiteralNonemptyAckermann` captures `θs ≠ []`).
-/

@[expose] public section

namespace Papers.arxiv_2206_05509.ModalSubord

open FirstOrder FirstOrder.Language

universe u v w

/-! ## Section 1: Variable Sets, Systems, and Syntactic Predicates -/

section VariableAndSystemHelpers

variable {X : Type w} {P : Type u} {N : Type v}

/-- Finite set of propositional variables occurring in an inequality. -/
noncomputable def Inequality.propVars (ineq : Inequality P N) : Finset P := by
  classical exact ineq.lhs.propVars ∪ ineq.rhs.propVars

lemma Inequality.propVars_def (ineq : Inequality P N) :
    ineq.propVars = by classical exact ineq.lhs.propVars ∪ ineq.rhs.propVars := rfl

@[simp, grind =]
theorem Inequality.mem_propVars_iff {p : P} {ineq : Inequality P N} :
    p ∈ ineq.propVars ↔ p ∈ ineq.lhs.propVars ∨ p ∈ ineq.rhs.propVars := by
  classical simp [Inequality.propVars]

@[grind =]
theorem Inequality.isPure_iff_propVars_eq_empty {ineq : Inequality P N} :
    ineq.IsPure ↔ ineq.propVars = ∅ := by
  classical
  simp [Inequality.propVars, Finset.union_eq_empty]

/-- Finite set of nominals occurring in an inequality. -/
noncomputable def Inequality.nomVars (ineq : Inequality P N) : Finset N := by
  classical exact ineq.lhs.nomVars ∪ ineq.rhs.nomVars

lemma Inequality.nomVars_def (ineq : Inequality P N) :
    ineq.nomVars = by classical exact ineq.lhs.nomVars ∪ ineq.rhs.nomVars := rfl

@[simp, grind =]
theorem Inequality.mem_nomVars_iff {i : N} {ineq : Inequality P N} :
    i ∈ ineq.nomVars ↔ i ∈ ineq.lhs.nomVars ∨ i ∈ ineq.rhs.nomVars := by
  classical simp [Inequality.nomVars]

/-- Absence of nominals in an inequality is equivalent to `ineq.nomVars = ∅`. -/
theorem Inequality.hasNoNominals_iff_nomVars_eq_empty {ineq : Inequality P N} :
    ineq.HasNoNominals ↔ ineq.nomVars = ∅ := by
  classical
  simp [Inequality.nomVars, Finset.union_eq_empty,
    HybridFormula.hasNoNominals_iff_nomVars_eq_empty]

/-- Updating $V$ at $p \notin \mathsf{Prop}(\mathrm{ineq})$ preserves satisfaction of `ineq`. -/
theorem satisfiesIneq_updateProp_of_notMem_propVars (R R' : SetRel X X)
    (V : ArbitraryValuation X P) (J : NominalValuation X N) {ineq : Inequality P N} {p : P}
    (hp : p ∉ ineq.propVars) (A : Set X) :
    SatisfiesIneq R R' (updateProp V p A) J ineq ↔ SatisfiesIneq R R' V J ineq := by
  simp only [Inequality.mem_propVars_iff, not_or] at hp
  cases hrel : ineq.rel <;>
    simp [hrel, HybridFormula.truthSet_updateProp_of_notMem_propVars R R' V J hp.1 A,
      HybridFormula.truthSet_updateProp_of_notMem_propVars R R' V J hp.2 A]

/-- Updating $J$ at $\nomi \notin \mathsf{Nom}(\mathrm{ineq})$ preserves satisfaction of `ineq`.
-/
theorem satisfiesIneq_updateNom_of_notMem_nomVars (R R' : SetRel X X)
    (V : ArbitraryValuation X P) (J : NominalValuation X N) {ineq : Inequality P N} {i : N}
    (hi : i ∉ ineq.nomVars) (u : X) :
    SatisfiesIneq R R' V (updateNom J i u) ineq ↔ SatisfiesIneq R R' V J ineq := by
  simp only [Inequality.mem_nomVars_iff, not_or] at hi
  cases hrel : ineq.rel <;>
    simp [hrel, HybridFormula.truthSet_updateNom_of_notMem_nomVars R R' V J hi.1 u,
      HybridFormula.truthSet_updateNom_of_notMem_nomVars R R' V J hi.2 u]

/-- A Stage 2 system of inequalities in $\mathsf{ALBA}$, modeled as `List (Inequality P N)`. -/
abbrev System (P : Type u) (N : Type v) : Type (max u v) := List (Inequality P N)

/-- Finite set of propositional variables occurring in a list/system of inequalities. -/
noncomputable def systemPropVars : System P N → Finset P
  | [] => ∅
  | ineq :: tl => by classical exact ineq.propVars ∪ systemPropVars tl

lemma systemPropVars_def (S : System P N) :
    systemPropVars S = match S with
      | [] => ∅
      | ineq :: tl => by classical exact ineq.propVars ∪ systemPropVars tl := by
  cases S <;> rfl

@[simp, grind =]
theorem mem_systemPropVars_iff {p : P} {S : System P N} :
    p ∈ systemPropVars S ↔ ∃ ineq ∈ S, p ∈ ineq.propVars := by
  classical
  induction S with
  | nil => simp [systemPropVars]
  | cons ineq tl ih => simp [systemPropVars, ih]

/-- Finite set of nominals occurring in a list/system of inequalities. -/
noncomputable def systemNomVars : System P N → Finset N
  | [] => ∅
  | ineq :: tl => by classical exact ineq.nomVars ∪ systemNomVars tl

lemma systemNomVars_def (S : System P N) :
    systemNomVars S = match S with
      | [] => ∅
      | ineq :: tl => by classical exact ineq.nomVars ∪ systemNomVars tl := by
  cases S <;> rfl

@[simp, grind =]
theorem mem_systemNomVars_iff {i : N} {S : System P N} :
    i ∈ systemNomVars S ↔ ∃ ineq ∈ S, i ∈ ineq.nomVars := by
  classical
  induction S with
  | nil => simp [systemNomVars]
  | cons ineq tl ih => simp [systemNomVars, ih]

/-- Finite set of propositional variables occurring in a quasi-inequality. -/
noncomputable def QuasiInequality.propVars (q : QuasiInequality P N) : Finset P := by
  classical exact systemPropVars q.antecedents ∪ systemPropVars q.consequents

lemma QuasiInequality.propVars_def (q : QuasiInequality P N) :
    q.propVars = by classical exact systemPropVars q.antecedents ∪ systemPropVars q.consequents :=
  rfl

@[simp, grind =]
theorem QuasiInequality.mem_propVars_iff {p : P} {q : QuasiInequality P N} :
    p ∈ q.propVars ↔
      (∃ ineq ∈ q.antecedents, p ∈ ineq.propVars) ∨
        (∃ ineq ∈ q.consequents, p ∈ ineq.propVars) := by
  classical simp [QuasiInequality.propVars]

/-- Finite set of nominals occurring in a quasi-inequality. -/
noncomputable def QuasiInequality.nomVars (q : QuasiInequality P N) : Finset N := by
  classical exact systemNomVars q.antecedents ∪ systemNomVars q.consequents

lemma QuasiInequality.nomVars_def (q : QuasiInequality P N) :
    q.nomVars =
      by classical exact systemNomVars q.antecedents ∪ systemNomVars q.consequents := rfl

@[simp, grind =]
theorem QuasiInequality.mem_nomVars_iff {i : N} {q : QuasiInequality P N} :
    i ∈ q.nomVars ↔
      (∃ ineq ∈ q.antecedents, i ∈ ineq.nomVars) ∨
        (∃ ineq ∈ q.consequents, i ∈ ineq.nomVars) := by
  classical simp [QuasiInequality.nomVars]

/-- Every inequality in a system uses the ordering symbol $\le$. -/
def System.AllLe (S : System P N) : Prop :=
  ∀ ineq ∈ S, ineq.rel = .le

lemma System.allLe_def (S : System P N) :
    System.AllLe S = ∀ ineq ∈ S, ineq.rel = .le := rfl

@[simp, grind =]
theorem System.allLe_iff {S : System P N} :
    System.AllLe S ↔ ∀ ineq ∈ S, ineq.rel = .le := Iff.rfl

/-- Every inequality in a system is pure (free of propositional variables). -/
def System.IsPure (S : System P N) : Prop :=
  ∀ ineq ∈ S, ineq.IsPure

lemma System.isPure_def (S : System P N) :
    System.IsPure S = ∀ ineq ∈ S, ineq.IsPure := rfl

@[simp, grind =]
theorem System.isPure_iff {S : System P N} :
    System.IsPure S ↔ ∀ ineq ∈ S, ineq.IsPure := Iff.rfl

/-- Every antecedent and consequent inequality of a quasi-inequality uses $\le$. -/
def QuasiInequality.AllLe (q : QuasiInequality P N) : Prop :=
  System.AllLe q.antecedents ∧ System.AllLe q.consequents

lemma QuasiInequality.allLe_def (q : QuasiInequality P N) :
    q.AllLe = (System.AllLe q.antecedents ∧ System.AllLe q.consequents) := rfl

@[simp, grind =]
theorem QuasiInequality.allLe_iff {q : QuasiInequality P N} :
    q.AllLe ↔ (∀ ineq ∈ q.antecedents, ineq.rel = .le) ∧
      (∀ ineq ∈ q.consequents, ineq.rel = .le) := Iff.rfl

/-- Freshness of a nominal $\nomj$ with respect to a Stage 2 system $S$ and goal nominals
$(\nomi_0, \nomi_1)$: $\nomj$ occurs in no inequality of $S$ and $\nomj \ne \nomi_0, \nomi_1$. -/
def IsFreshNom (j : N) (S : System P N) (i₀ i₁ : N) : Prop :=
  (∀ ineq ∈ S, j ∉ ineq.nomVars) ∧ j ≠ i₀ ∧ j ≠ i₁

lemma isFreshNom_def (j : N) (S : System P N) (i₀ i₁ : N) :
    IsFreshNom j S i₀ i₁ = ((∀ ineq ∈ S, j ∉ ineq.nomVars) ∧ j ≠ i₀ ∧ j ≠ i₁) := rfl

@[simp, grind =]
theorem isFreshNom_iff {j : N} {S : System P N} {i₀ i₁ : N} :
    IsFreshNom j S i₀ i₁ ↔ (∀ ineq ∈ S, j ∉ ineq.nomVars) ∧ j ≠ i₀ ∧ j ≠ i₁ := Iff.rfl

/-- Finset characterization of `IsFreshNom` via `systemNomVars`. -/
theorem isFreshNom_iff_notMem_systemNomVars {j : N} {S : System P N} {i₀ i₁ : N} :
    IsFreshNom j S i₀ i₁ ↔ j ∉ systemNomVars S ∧ j ≠ i₀ ∧ j ≠ i₁ := by
  simp [IsFreshNom]

/-- Propositional variables of `HybridFormula.disjList` lie in the union of member variable sets.
-/
theorem HybridFormula.notMem_propVars_disjList {p : P} {θs : List (HybridFormula P N)}
    (h : ∀ θ ∈ θs, p ∉ θ.propVars) : p ∉ (HybridFormula.disjList θs).propVars := by
  match θs with
  | [] => simp
  | [θ] => simpa using h θ (by simp)
  | θ₁ :: θ₂ :: tl =>
    have ih := HybridFormula.notMem_propVars_disjList (p := p) (θs := θ₂ :: tl)
      (fun θ hθ ↦ h θ (List.mem_cons_of_mem _ hθ))
    simp [HybridFormula.disjList_cons_cons, h θ₁ (by simp), ih]

/-- Propositional variables of `HybridFormula.conjList` lie in the union of member variable sets.
-/
theorem HybridFormula.notMem_propVars_conjList {p : P} {θs : List (HybridFormula P N)}
    (h : ∀ θ ∈ θs, p ∉ θ.propVars) : p ∉ (HybridFormula.conjList θs).propVars := by
  induction θs with
  | nil => simp
  | cons θ tl ih =>
    simp [HybridFormula.conjList_cons, h θ (by simp),
      ih (fun ψ hψ ↦ h ψ (List.mem_cons_of_mem _ hψ))]

end VariableAndSystemHelpers

/-! ## Section 2: Stage 1 — Preprocessing and First Approximation -/

section Stage1

variable {X : Type w} {P : Type u} {N : Type v}

/-- Polarity-aware contextual distribution step in signed generation trees (Figures 1 and 2).
When `allowBlack = false`, only the 12 non-black distribution rules of Section 6 are enabled; when
`allowBlack = true`, the 4 black-connective distribution laws are also enabled for Part II. -/
inductive DistribStep (allowBlack : Bool) :
    Polarity → HybridFormula P N → HybridFormula P N → Prop
  /-- $+\Diamond(\alpha \lor \beta) \mapsto \Diamond\alpha \lor \Diamond\beta$. -/
  | posDiaOr (α β : HybridFormula P N) :
      DistribStep allowBlack .pos (.dia (.or α β)) (.or (.dia α) (.dia β))
  /-- $+{\diamdot}(\alpha \lor \beta) \mapsto {\diamdot}\alpha \lor {\diamdot}\beta$. -/
  | posDotDiaOr (α β : HybridFormula P N) :
      DistribStep allowBlack .pos (.dotDia (.or α β)) (.or (.dotDia α) (.dotDia β))
  /-- $+\Diamondblack(\alpha \lor \beta) \mapsto \Diamondblack\alpha \lor \Diamondblack\beta$
  (enabled when `allowBlack = true`). -/
  | posBlackDiaOr (h : allowBlack = true) (α β : HybridFormula P N) :
      DistribStep allowBlack .pos (.blackDia (.or α β)) (.or (.blackDia α) (.blackDia β))
  /-- $+{\diamdotb}(\alpha \lor \beta) \mapsto {\diamdotb}\alpha \lor {\diamdotb}\beta$
  (enabled when `allowBlack = true`). -/
  | posBlackDotDiaOr (h : allowBlack = true) (α β : HybridFormula P N) :
      DistribStep allowBlack .pos (.blackDotDia (.or α β)) (.or (.blackDotDia α) (.blackDotDia β))
  /-- $+ ((\alpha \lor \beta) \land \gamma) \mapsto (\alpha \land \gamma) \lor
  (\beta \land \gamma)$. -/
  | posAndOrLeft (α β γ : HybridFormula P N) :
      DistribStep allowBlack .pos (.and (.or α β) γ) (.or (.and α γ) (.and β γ))
  /-- $+ (\alpha \land (\beta \lor \gamma)) \mapsto (\alpha \land \beta) \lor
  (\alpha \land \gamma)$. -/
  | posAndOrRight (α β γ : HybridFormula P N) :
      DistribStep allowBlack .pos (.and α (.or β γ)) (.or (.and α β) (.and α γ))
  /-- $+\neg(\alpha \land \beta) \mapsto \neg\alpha \lor \neg\beta$. -/
  | posNegAnd (α β : HybridFormula P N) :
      DistribStep allowBlack .pos (.neg (.and α β)) (.or (.neg α) (.neg β))
  /-- $-\neg(\alpha \lor \beta) \mapsto \neg\alpha \land \neg\beta$. -/
  | negNegOr (α β : HybridFormula P N) :
      DistribStep allowBlack .neg (.neg (.or α β)) (.and (.neg α) (.neg β))
  /-- $- ((\alpha \lor \beta) \to \gamma) \mapsto (\alpha \to \gamma) \land
  (\beta \to \gamma)$. -/
  | negImpOrLeft (α β γ : HybridFormula P N) :
      DistribStep allowBlack .neg (.imp (.or α β) γ) (.and (.imp α γ) (.imp β γ))
  /-- $-\Box(\alpha \land \beta) \mapsto \Box\alpha \land \Box\beta$. -/
  | negBoxAnd (α β : HybridFormula P N) :
      DistribStep allowBlack .neg (.box (.and α β)) (.and (.box α) (.box β))
  /-- $-{\boxdot}(\alpha \land \beta) \mapsto {\boxdot}\alpha \land {\boxdot}\beta$. -/
  | negDotBoxAnd (α β : HybridFormula P N) :
      DistribStep allowBlack .neg (.dotBox (.and α β)) (.and (.dotBox α) (.dotBox β))
  /-- $-\blacksquare(\alpha \land \beta) \mapsto \blacksquare\alpha \land \blacksquare\beta$
  (enabled when `allowBlack = true`). -/
  | negBlackBoxAnd (h : allowBlack = true) (α β : HybridFormula P N) :
      DistribStep allowBlack .neg (.blackBox (.and α β)) (.and (.blackBox α) (.blackBox β))
  /-- $-{\boxdotb}(\alpha \land \beta) \mapsto {\boxdotb}\alpha \land {\boxdotb}\beta$
  (enabled when `allowBlack = true`). -/
  | negBlackDotBoxAnd (h : allowBlack = true) (α β : HybridFormula P N) :
      DistribStep allowBlack .neg (.blackDotBox (.and α β))
        (.and (.blackDotBox α) (.blackDotBox β))
  /-- $- ((\alpha \land \beta) \lor \gamma) \mapsto (\alpha \lor \gamma) \land
  (\beta \lor \gamma)$. -/
  | negOrAndLeft (α β γ : HybridFormula P N) :
      DistribStep allowBlack .neg (.or (.and α β) γ) (.and (.or α γ) (.or β γ))
  /-- $- (\alpha \lor (\beta \land \gamma)) \mapsto (\alpha \lor \beta) \land
  (\alpha \lor \gamma)$. -/
  | negOrAndRight (α β γ : HybridFormula P N) :
      DistribStep allowBlack .neg (.or α (.and β γ)) (.and (.or α β) (.or α γ))
  /-- $- (\alpha \to (\beta \land \gamma)) \mapsto (\alpha \to \beta) \land (\alpha \to \gamma)$.
  -/
  | negImpAndRight (α β γ : HybridFormula P N) :
      DistribStep allowBlack .neg (.imp α (.and β γ)) (.and (.imp α β) (.imp α γ))
  /-- Congruence under $\neg$ (flipping sign). -/
  | congNeg {s : Polarity} {φ φ' : HybridFormula P N} :
      DistribStep allowBlack s.flip φ φ' → DistribStep allowBlack s (.neg φ) (.neg φ')
  /-- Congruence in the left conjunct of $\land$. -/
  | congAndLeft {s : Polarity} {φ φ' : HybridFormula P N} (ψ : HybridFormula P N) :
      DistribStep allowBlack s φ φ' → DistribStep allowBlack s (.and φ ψ) (.and φ' ψ)
  /-- Congruence in the right conjunct of $\land$. -/
  | congAndRight {s : Polarity} (φ : HybridFormula P N) {ψ ψ' : HybridFormula P N} :
      DistribStep allowBlack s ψ ψ' → DistribStep allowBlack s (.and φ ψ) (.and φ ψ')
  /-- Congruence in the left disjunct of $\lor$. -/
  | congOrLeft {s : Polarity} {φ φ' : HybridFormula P N} (ψ : HybridFormula P N) :
      DistribStep allowBlack s φ φ' → DistribStep allowBlack s (.or φ ψ) (.or φ' ψ)
  /-- Congruence in the right disjunct of $\lor$. -/
  | congOrRight {s : Polarity} (φ : HybridFormula P N) {ψ ψ' : HybridFormula P N} :
      DistribStep allowBlack s ψ ψ' → DistribStep allowBlack s (.or φ ψ) (.or φ ψ')
  /-- Congruence in the antecedent of $\to$ (flipping sign). -/
  | congImpLeft {s : Polarity} {φ φ' : HybridFormula P N} (ψ : HybridFormula P N) :
      DistribStep allowBlack s.flip φ φ' → DistribStep allowBlack s (.imp φ ψ) (.imp φ' ψ)
  /-- Congruence in the consequent of $\to$. -/
  | congImpRight {s : Polarity} (φ : HybridFormula P N) {ψ ψ' : HybridFormula P N} :
      DistribStep allowBlack s ψ ψ' → DistribStep allowBlack s (.imp φ ψ) (.imp φ ψ')
  /-- Congruence under $\Box$. -/
  | congBox {s : Polarity} {φ φ' : HybridFormula P N} :
      DistribStep allowBlack s φ φ' → DistribStep allowBlack s (.box φ) (.box φ')
  /-- Congruence under $\Diamond$. -/
  | congDia {s : Polarity} {φ φ' : HybridFormula P N} :
      DistribStep allowBlack s φ φ' → DistribStep allowBlack s (.dia φ) (.dia φ')
  /-- Congruence under ${\diamdot}$. -/
  | congDotDia {s : Polarity} {φ φ' : HybridFormula P N} :
      DistribStep allowBlack s φ φ' → DistribStep allowBlack s (.dotDia φ) (.dotDia φ')
  /-- Congruence under ${\boxdot}$. -/
  | congDotBox {s : Polarity} {φ φ' : HybridFormula P N} :
      DistribStep allowBlack s φ φ' → DistribStep allowBlack s (.dotBox φ) (.dotBox φ')
  /-- Congruence under $\blacksquare$. -/
  | congBlackBox {s : Polarity} {φ φ' : HybridFormula P N} :
      DistribStep allowBlack s φ φ' → DistribStep allowBlack s (.blackBox φ) (.blackBox φ')
  /-- Congruence under $\Diamondblack$. -/
  | congBlackDia {s : Polarity} {φ φ' : HybridFormula P N} :
      DistribStep allowBlack s φ φ' → DistribStep allowBlack s (.blackDia φ) (.blackDia φ')
  /-- Congruence under ${\boxdotb}$. -/
  | congBlackDotBox {s : Polarity} {φ φ' : HybridFormula P N} :
      DistribStep allowBlack s φ φ' → DistribStep allowBlack s (.blackDotBox φ) (.blackDotBox φ')
  /-- Congruence under ${\diamdotb}$. -/
  | congBlackDotDia {s : Polarity} {φ φ' : HybridFormula P N} :
      DistribStep allowBlack s φ φ' → DistribStep allowBlack s (.blackDotDia φ) (.blackDotDia φ')

/-- Every distribution rewrite step preserves truth sets on any birelational frame. -/
theorem truthSet_eq_of_distribStep {allowBlack : Bool} {s : Polarity}
    {φ φ' : HybridFormula P N} (h : DistribStep allowBlack s φ φ')
    (R R' : SetRel X X) (V : ArbitraryValuation X P) (J : NominalValuation X N) :
    φ.truthSet R R' V J = φ'.truthSet R R' V J := by
  induction h with
  | posDiaOr α β | posDotDiaOr α β | posBlackDiaOr _ α β | posBlackDotDiaOr _ α β =>
    ext w; simp [or_and_right, exists_or]
  | negBoxAnd α β | negDotBoxAnd α β | negBlackBoxAnd _ α β | negBlackDotBoxAnd _ α β =>
    ext w; simp [forall_and]
  | posAndOrLeft α β γ | posAndOrRight α β γ | posNegAnd α β
  | negNegOr α β | negImpOrLeft α β γ | negOrAndLeft α β γ
  | negOrAndRight α β γ | negImpAndRight α β γ =>
    ext w; simp only [HybridFormula.truthSet_and, HybridFormula.truthSet_or,
      HybridFormula.truthSet_neg, HybridFormula.truthSet_imp, Set.mem_inter_iff,
      Set.mem_union, Set.mem_compl_iff]; tauto
  | congNeg _ ih => simp [ih]
  | congAndLeft _ _ ih | congAndRight _ _ ih => simp [ih]
  | congOrLeft _ _ ih | congOrRight _ _ ih => simp [ih]
  | congImpLeft _ _ ih | congImpRight _ _ ih => simp [ih]
  | congBox _ ih | congDia _ ih | congDotDia _ ih | congDotBox _ ih
  | congBlackBox _ ih | congBlackDia _ ih | congBlackDotBox _ ih | congBlackDotDia _ ih =>
    simp [ih]

/-- Distribution steps never introduce black connectives into a black-free formula. -/
theorem hasNoBlack_of_distribStep {allowBlack : Bool} {s : Polarity}
    {φ φ' : HybridFormula P N} (h : DistribStep allowBlack s φ φ') (hnb : φ.HasNoBlack) :
    φ'.HasNoBlack := by
  induction h <;> simp_all

/-- Distribution steps preserve absence of nominals. -/
theorem hasNoNominals_of_distribStep {allowBlack : Bool} {s : Polarity}
    {φ φ' : HybridFormula P N} (h : DistribStep allowBlack s φ φ') (hnn : φ.HasNoNominals) :
    φ'.HasNoNominals := by
  induction h <;> simp_all

/-- Distribution steps preserve absence of non-black dotted connectives. -/
theorem hasNoDotted_of_distribStep {allowBlack : Bool} {s : Polarity}
    {φ φ' : HybridFormula P N} (h : DistribStep allowBlack s φ φ') (hnd : φ.HasNoDotted) :
    φ'.HasNoDotted := by
  induction h <;> simp_all

/-- Distribution steps do not introduce new signed variable occurrences. -/
theorem occursWithPolarity_of_distribStep {allowBlack : Bool} {s t : Polarity} {p : P}
    {φ φ' : HybridFormula P N} (h : DistribStep allowBlack s φ φ') :
    φ'.OccursWithPolarity t p → φ.OccursWithPolarity t p := by
  induction h generalizing t with
  | posDiaOr _ _ | posDotDiaOr _ _ | posBlackDiaOr _ _ _ | posBlackDotDiaOr _ _ _
  | posAndOrLeft _ _ _ | posAndOrRight _ _ _ | posNegAnd _ _
  | negNegOr _ _ | negImpOrLeft _ _ _ | negBoxAnd _ _ | negDotBoxAnd _ _
  | negBlackBoxAnd _ _ _ | negBlackDotBoxAnd _ _ _ | negOrAndLeft _ _ _
  | negOrAndRight _ _ _ | negImpAndRight _ _ _ =>
    aesop
  | congNeg _ ih => exact ih
  | congAndLeft _ _ ih | congOrLeft _ _ ih | congImpLeft _ _ ih =>
    exact Or.imp_left ih
  | congAndRight _ _ ih | congOrRight _ _ ih | congImpRight _ _ ih =>
    exact Or.imp_right ih
  | congBox _ ih | congDia _ ih | congDotDia _ ih | congDotBox _ ih
  | congBlackBox _ ih | congBlackDia _ ih | congBlackDotBox _ ih | congBlackDotDia _ ih =>
    exact ih

/-- Single-inequality distribution step applying `DistribStep` to $+\theta$ on the left-hand side
or $-\eta$ on the right-hand side of $\theta \triangleleft \eta$. -/
inductive IneqDistribStep (allowBlack : Bool) : Inequality P N → Inequality P N → Prop
  /-- Distribute inside $+\theta$ on the left-hand side of $\theta \triangleleft \eta$. -/
  | lhs {θ θ' : HybridFormula P N} (rel : IneqRel) (η : HybridFormula P N) :
      DistribStep allowBlack .pos θ θ' → IneqDistribStep allowBlack ⟨θ, rel, η⟩ ⟨θ', rel, η⟩
  /-- Distribute inside $-\eta$ on the right-hand side of $\theta \triangleleft \eta$. -/
  | rhs (θ : HybridFormula P N) (rel : IneqRel) {η η' : HybridFormula P N} :
      DistribStep allowBlack .neg η η' → IneqDistribStep allowBlack ⟨θ, rel, η⟩ ⟨θ, rel, η'⟩

/-- Every inequality distribution step preserves global inequality satisfaction. -/
theorem satisfiesIneq_iff_of_ineqDistribStep {allowBlack : Bool} {ineq ineq' : Inequality P N}
    (h : IneqDistribStep allowBlack ineq ineq') (R R' : SetRel X X)
    (V : ArbitraryValuation X P) (J : NominalValuation X N) :
    SatisfiesIneq R R' V J ineq ↔ SatisfiesIneq R R' V J ineq' := by
  cases h with
  | lhs rel η hstep =>
    cases rel <;> simp [truthSet_eq_of_distribStep hstep R R' V J]
  | rhs θ rel hstep =>
    cases rel <;> simp [truthSet_eq_of_distribStep hstep R R' V J]

/-- Splitting rule splitting $\theta \triangleleft \eta \land \iota$ into
$(\theta \triangleleft \eta, \theta \triangleleft \iota)$ or
$\theta \lor \eta \triangleleft \iota$ into
$(\theta \triangleleft \iota, \eta \triangleleft \iota)$ for $\triangleleft \in \{\le, \prec\}$.
-/
inductive SplitIneq : Inequality P N → Inequality P N → Inequality P N → Prop
  /-- Right-conjunction split $\theta \triangleleft \eta \land \iota \mapsto
  (\theta \triangleleft \eta, \theta \triangleleft \iota)$. -/
  | rightAnd (θ η ι : HybridFormula P N) (rel : IneqRel) :
      SplitIneq ⟨θ, rel, .and η ι⟩ ⟨θ, rel, η⟩ ⟨θ, rel, ι⟩
  /-- Left-disjunction split $\theta \lor \eta \triangleleft \iota \mapsto
  (\theta \triangleleft \iota, \eta \triangleleft \iota)$. -/
  | leftOr (θ η ι : HybridFormula P N) (rel : IneqRel) :
      SplitIneq ⟨.or θ η, rel, ι⟩ ⟨θ, rel, ι⟩ ⟨η, rel, ι⟩

/-- Semantic equivalence of the 4 splitting rules on any birelational frame. -/
theorem satisfiesIneq_iff_of_splitIneq {ineq ineq₁ ineq₂ : Inequality P N}
    (h : SplitIneq ineq ineq₁ ineq₂) (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) :
    SatisfiesIneq R R' V J ineq ↔
      SatisfiesIneq R R' V J ineq₁ ∧ SatisfiesIneq R R' V J ineq₂ := by
  cases h with
  | rightAnd θ η ι rel =>
    cases rel <;> simp [Set.subset_inter_iff]
  | leftOr θ η ι rel =>
    cases rel with
    | le => simp [Set.union_subset_iff]
    | subord =>
      simp only [satisfiesIneq_def, HybridFormula.truthSet_or]
      have himg : R.image (θ.truthSet R R' V J ∪ η.truthSet R R' V J) =
          R.image (θ.truthSet R R' V J) ∪ R.image (η.truthSet R R' V J) := by
        ext w; simp [SetRel.mem_image, or_and_right, exists_or]
      rw [himg, Set.union_subset_iff]

/-- Eligibility of propositional variable $p$ for the monotone variable-elimination rule
(substituting $\bot$ for $p$) in a quasi-inequality `q`. -/
def QuasiInequality.IsMonotoneEliminable (p : P) (q : QuasiInequality P N) : Prop :=
  (∀ ineq ∈ q.antecedents, ineq.lhs.IsPositiveIn p ∧ ineq.rhs.IsNegativeIn p) ∧
    (∀ cons ∈ q.consequents, cons.lhs.IsNegativeIn p ∧ cons.rhs.IsPositiveIn p)

lemma QuasiInequality.isMonotoneEliminable_def (p : P) (q : QuasiInequality P N) :
    q.IsMonotoneEliminable p =
      ((∀ ineq ∈ q.antecedents, ineq.lhs.IsPositiveIn p ∧ ineq.rhs.IsNegativeIn p) ∧
        (∀ cons ∈ q.consequents, cons.lhs.IsNegativeIn p ∧ cons.rhs.IsPositiveIn p)) := rfl

@[simp, grind =]
theorem QuasiInequality.isMonotoneEliminable_iff {p : P} {q : QuasiInequality P N} :
    q.IsMonotoneEliminable p ↔
      (∀ ineq ∈ q.antecedents, ineq.lhs.IsPositiveIn p ∧ ineq.rhs.IsNegativeIn p) ∧
        (∀ cons ∈ q.consequents, cons.lhs.IsNegativeIn p ∧ cons.rhs.IsPositiveIn p) := Iff.rfl

/-- Eligibility of propositional variable $p$ for the antitone variable-elimination rule
(substituting $\top$ for $p$) in a quasi-inequality `q`. -/
def QuasiInequality.IsAntitoneEliminable (p : P) (q : QuasiInequality P N) : Prop :=
  (∀ ineq ∈ q.antecedents, ineq.lhs.IsNegativeIn p ∧ ineq.rhs.IsPositiveIn p) ∧
    (∀ cons ∈ q.consequents, cons.lhs.IsPositiveIn p ∧ cons.rhs.IsNegativeIn p)

lemma QuasiInequality.isAntitoneEliminable_def (p : P) (q : QuasiInequality P N) :
    q.IsAntitoneEliminable p =
      ((∀ ineq ∈ q.antecedents, ineq.lhs.IsNegativeIn p ∧ ineq.rhs.IsPositiveIn p) ∧
        (∀ cons ∈ q.consequents, cons.lhs.IsPositiveIn p ∧ cons.rhs.IsNegativeIn p)) := rfl

@[simp, grind =]
theorem QuasiInequality.isAntitoneEliminable_iff {p : P} {q : QuasiInequality P N} :
    q.IsAntitoneEliminable p ↔
      (∀ ineq ∈ q.antecedents, ineq.lhs.IsNegativeIn p ∧ ineq.rhs.IsPositiveIn p) ∧
        (∀ cons ∈ q.consequents, cons.lhs.IsPositiveIn p ∧ cons.rhs.IsNegativeIn p) := Iff.rfl

/-- Subordination rewriting function replacing $\theta \prec \eta$ with
${\diamdot}\theta \le \eta$ and leaving $\theta \le \eta$ unchanged. -/
def Inequality.rewriteSubord (ineq : Inequality P N) : Inequality P N :=
  match ineq.rel with
  | .le => ineq
  | .subord => .leIneq (.dotDia ineq.lhs) ineq.rhs

lemma Inequality.rewriteSubord_def (ineq : Inequality P N) :
    ineq.rewriteSubord = match ineq.rel with
      | .le => ineq
      | .subord => .leIneq (.dotDia ineq.lhs) ineq.rhs := rfl

@[simp, grind =]
theorem Inequality.rewriteSubord_leIneq (θ η : HybridFormula P N) :
    (Inequality.leIneq θ η).rewriteSubord = .leIneq θ η := rfl

@[simp, grind =]
theorem Inequality.rewriteSubord_subordIneq (θ η : HybridFormula P N) :
    (Inequality.subordIneq θ η).rewriteSubord = .leIneq (.dotDia θ) η := rfl

@[simp, grind =]
theorem Inequality.rel_rewriteSubord (ineq : Inequality P N) :
    ineq.rewriteSubord.rel = .le := by
  cases h : ineq.rel <;> simp [Inequality.rewriteSubord_def, h]

@[grind =]
theorem satisfiesIneq_rewriteSubord_iff (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (ineq : Inequality P N) :
    SatisfiesIneq R R' V J ineq.rewriteSubord ↔ SatisfiesIneq R R' V J ineq := by
  rcases ineq with ⟨θ, _ | _, η⟩
  · rfl
  · exact (satisfiesIneq_subord_iff_dotDia R R' V J θ η).symm

/-- Single Stage 1 preprocessing rewrite step on a quasi-inequality (distribution, splitting,
monotone/antitone variable elimination, or subordination rewriting). -/
inductive Stage1Step (allowBlack : Bool) : QuasiInequality P N → QuasiInequality P N → Prop
  /-- Apply a distribution step to an antecedent inequality. -/
  | distribAnt (L₁ L₂ : MetaConjIneq P N) {ineq ineq' : Inequality P N}
      (cons : MetaConjIneq P N) :
      IneqDistribStep allowBlack ineq ineq' →
      Stage1Step allowBlack ⟨L₁ ++ ineq :: L₂, cons⟩ ⟨L₁ ++ ineq' :: L₂, cons⟩
  /-- Apply a distribution step to a consequent inequality. -/
  | distribCons (ants L₁ L₂ : MetaConjIneq P N) {ineq ineq' : Inequality P N} :
      IneqDistribStep allowBlack ineq ineq' →
      Stage1Step allowBlack ⟨ants, L₁ ++ ineq :: L₂⟩ ⟨ants, L₁ ++ ineq' :: L₂⟩
  /-- Split an antecedent inequality. -/
  | splitAnt (L₁ L₂ : MetaConjIneq P N) {ineq ineq₁ ineq₂ : Inequality P N}
      (cons : MetaConjIneq P N) :
      SplitIneq ineq ineq₁ ineq₂ →
      Stage1Step allowBlack ⟨L₁ ++ ineq :: L₂, cons⟩ ⟨L₁ ++ ineq₁ :: ineq₂ :: L₂, cons⟩
  /-- Split a consequent inequality. -/
  | splitCons (ants L₁ L₂ : MetaConjIneq P N) {ineq ineq₁ ineq₂ : Inequality P N} :
      SplitIneq ineq ineq₁ ineq₂ →
      Stage1Step allowBlack ⟨ants, L₁ ++ ineq :: L₂⟩ ⟨ants, L₁ ++ ineq₁ :: ineq₂ :: L₂⟩
  /-- Eliminate a monotone variable $p$ by substituting $\bot$. -/
  | monoElim (p : P) (q : QuasiInequality P N) :
      q.IsMonotoneEliminable p → Stage1Step allowBlack q (q.subst p .bot)
  /-- Eliminate an antitone variable $p$ by substituting $\top$. -/
  | antiElim (p : P) (q : QuasiInequality P N) :
      q.IsAntitoneEliminable p → Stage1Step allowBlack q (q.subst p .top)
  /-- Rewrite $\theta \prec \eta$ to ${\diamdot}\theta \le \eta$ in the antecedents. -/
  | rewriteSubordAnt (L₁ L₂ : MetaConjIneq P N) (θ η : HybridFormula P N)
      (cons : MetaConjIneq P N) :
      Stage1Step allowBlack ⟨L₁ ++ Inequality.subordIneq θ η :: L₂, cons⟩
        ⟨L₁ ++ Inequality.leIneq (.dotDia θ) η :: L₂, cons⟩
  /-- Rewrite $\theta \prec \eta$ to ${\diamdot}\theta \le \eta$ in the consequents. -/
  | rewriteSubordCons (ants L₁ L₂ : MetaConjIneq P N) (θ η : HybridFormula P N) :
      Stage1Step allowBlack ⟨ants, L₁ ++ Inequality.subordIneq θ η :: L₂⟩
        ⟨ants, L₁ ++ Inequality.leIneq (.dotDia θ) η :: L₂⟩

/-- Reflexive-transitive Stage 1 preprocessing reduction `q ⟶* q'`. -/
def Stage1Reduces (allowBlack : Bool) : QuasiInequality P N → QuasiInequality P N → Prop :=
  Relation.ReflTransGen (Stage1Step allowBlack)

lemma stage1Reduces_def (P : Type u) (N : Type v) (allowBlack : Bool) :
    (Stage1Reduces allowBlack : QuasiInequality P N → QuasiInequality P N → Prop) =
      Relation.ReflTransGen (Stage1Step allowBlack) := rfl

/-- Reflexivity of `Stage1Reduces`. -/
theorem Stage1Reduces.refl {allowBlack : Bool} (q : QuasiInequality P N) :
    Stage1Reduces allowBlack q q := Relation.ReflTransGen.refl

/-- Single-step inclusion into `Stage1Reduces`. -/
theorem Stage1Reduces.single {allowBlack : Bool} {q₁ q₂ : QuasiInequality P N}
    (h : Stage1Step allowBlack q₁ q₂) : Stage1Reduces allowBlack q₁ q₂ :=
  Relation.ReflTransGen.single h

/-- Prepend a `Stage1Step` onto `Stage1Reduces`. -/
theorem Stage1Reduces.head {allowBlack : Bool} {q₁ q₂ q₃ : QuasiInequality P N}
    (h₁ : Stage1Step allowBlack q₁ q₂) (h₂ : Stage1Reduces allowBlack q₂ q₃) :
    Stage1Reduces allowBlack q₁ q₃ :=
  Relation.ReflTransGen.head h₁ h₂

/-- Append a `Stage1Step` onto `Stage1Reduces`. -/
theorem Stage1Reduces.tail {allowBlack : Bool} {q₁ q₂ q₃ : QuasiInequality P N}
    (h₁ : Stage1Reduces allowBlack q₁ q₂) (h₂ : Stage1Step allowBlack q₂ q₃) :
    Stage1Reduces allowBlack q₁ q₃ :=
  Relation.ReflTransGen.tail h₁ h₂

/-- Transitivity of `Stage1Reduces`. -/
theorem Stage1Reduces.trans {allowBlack : Bool} {q₁ q₂ q₃ : QuasiInequality P N}
    (h₁ : Stage1Reduces allowBlack q₁ q₂) (h₂ : Stage1Reduces allowBlack q₂ q₃) :
    Stage1Reduces allowBlack q₁ q₃ :=
  Relation.ReflTransGen.trans h₁ h₂

private lemma stage1Reduces_rewriteSubord_ant_aux (allowBlack : Bool)
    (L₁ L₂ cons : MetaConjIneq P N) :
    Stage1Reduces allowBlack ⟨L₁ ++ L₂, cons⟩
      ⟨L₁ ++ L₂.map Inequality.rewriteSubord, cons⟩ := by
  induction L₂ generalizing L₁ with
  | nil => simpa using Stage1Reduces.refl _
  | cons ineq tl ih =>
    rcases ineq with ⟨θ, _ | _, η⟩
    · have h := ih (L₁ ++ [.leIneq θ η])
      simpa only [List.map_cons, Inequality.rewriteSubord_leIneq, List.append_assoc,
        List.singleton_append] using h
    · refine Stage1Reduces.head (Stage1Step.rewriteSubordAnt L₁ tl θ η cons) ?_
      have h := ih (L₁ ++ [.leIneq (.dotDia θ) η])
      simpa only [List.map_cons, Inequality.rewriteSubord_subordIneq, List.append_assoc,
        List.singleton_append] using h

private lemma stage1Reduces_rewriteSubord_cons_aux (allowBlack : Bool)
    (ants L₁ L₂ : MetaConjIneq P N) :
    Stage1Reduces allowBlack ⟨ants, L₁ ++ L₂⟩
      ⟨ants, L₁ ++ L₂.map Inequality.rewriteSubord⟩ := by
  induction L₂ generalizing L₁ with
  | nil => simpa using Stage1Reduces.refl _
  | cons ineq tl ih =>
    rcases ineq with ⟨θ, _ | _, η⟩
    · have h := ih (L₁ ++ [.leIneq θ η])
      simpa only [List.map_cons, Inequality.rewriteSubord_leIneq, List.append_assoc,
        List.singleton_append] using h
    · refine Stage1Reduces.head (Stage1Step.rewriteSubordCons ants L₁ tl θ η) ?_
      have h := ih (L₁ ++ [.leIneq (.dotDia θ) η])
      simpa only [List.map_cons, Inequality.rewriteSubord_subordIneq, List.append_assoc,
        List.singleton_append] using h

/-- Rewriting every $\prec$-inequality in a quasi-inequality via `Inequality.rewriteSubord` is a
valid `Stage1Reduces` reduction producing a `QuasiInequality.AllLe` output. -/
theorem stage1Reduces_rewriteSubord_all (allowBlack : Bool) (q : QuasiInequality P N) :
    Stage1Reduces allowBlack q
      ⟨q.antecedents.map Inequality.rewriteSubord,
        q.consequents.map Inequality.rewriteSubord⟩ :=
  Stage1Reduces.trans
    (by simpa using stage1Reduces_rewriteSubord_ant_aux allowBlack [] q.antecedents q.consequents)
    (by
      simpa using stage1Reduces_rewriteSubord_cons_aux allowBlack
        (q.antecedents.map Inequality.rewriteSubord) [] q.consequents)

/-- Consequent splitting `Preprocess(q)`: extracts each consequent pair $(\alpha, \beta)$ from a
$\le$-quasi-inequality `q`, corresponding to the single-consequent quasi-inequality
`(q.antecedents, α ≤ β)`. -/
def preprocessSplit (q : QuasiInequality P N) :
    List (HybridFormula P N × HybridFormula P N) :=
  q.consequents.map fun ineq ↦ (ineq.lhs, ineq.rhs)

lemma preprocessSplit_def (q : QuasiInequality P N) :
    preprocessSplit q = q.consequents.map fun ineq ↦ (ineq.lhs, ineq.rhs) := rfl

@[simp, grind =]
theorem mem_preprocessSplit_iff {p : HybridFormula P N × HybridFormula P N}
    {q : QuasiInequality P N} :
    p ∈ preprocessSplit q ↔ ∃ ineq ∈ q.consequents, (ineq.lhs, ineq.rhs) = p := by
  simp [preprocessSplit]

/-- Initial Stage 2 system $\{\overline{\varphi} \le \overline{\psi}, \nomi_0 \le \alpha,
\beta \le \neg\nomi_1\}$ produced by the first-approximation rule. -/
def initSystem (ants : MetaConjIneq P N) (i₀ : N) (α : HybridFormula P N) (i₁ : N)
    (β : HybridFormula P N) : System P N :=
  ants ++ [.leIneq (.nom i₀) α, .leIneq β (.neg (.nom i₁))]

lemma initSystem_def (ants : MetaConjIneq P N) (i₀ : N) (α : HybridFormula P N) (i₁ : N)
    (β : HybridFormula P N) :
    initSystem ants i₀ α i₁ β =
      ants ++ [.leIneq (.nom i₀) α, .leIneq β (.neg (.nom i₁))] := rfl

@[simp, grind =]
theorem mem_initSystem_iff {ineq : Inequality P N} {ants : MetaConjIneq P N} {i₀ : N}
    {α : HybridFormula P N} {i₁ : N} {β : HybridFormula P N} :
    ineq ∈ initSystem ants i₀ α i₁ β ↔
      ineq ∈ ants ∨ ineq = .leIneq (.nom i₀) α ∨ ineq = .leIneq β (.neg (.nom i₁)) := by
  simp [initSystem]

/-- Fixed pure goal inequality $\nomi_0 \le \neg\nomi_1$ of Stage 2 and Stage 3. -/
def goalIneq (i₀ i₁ : N) : Inequality P N :=
  .leIneq (.nom i₀) (.neg (.nom i₁))

lemma goalIneq_def (i₀ i₁ : N) :
    (goalIneq i₀ i₁ : Inequality P N) = .leIneq (.nom i₀) (.neg (.nom i₁)) := rfl

@[grind =]
theorem satisfiesIneq_goalIneq_iff (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (i₀ i₁ : N) :
    SatisfiesIneq R R' V J (goalIneq i₀ i₁) ↔ J i₀ ≠ J i₁ := by
  simp [goalIneq, eq_comm]

theorem isPure_goalIneq (i₀ i₁ : N) : (goalIneq i₀ i₁ : Inequality P N).IsPure := by
  simp [goalIneq]

end Stage1

/-! ## Section 3: Stage 2 & Stage 3 — Reduction–Elimination Cycle and Output -/

section Stage2And3

variable {X : Type w} {P : Type u} {N : Type v}

/-- The 12 standard residuation rules of Section 6.2 together
with Boolean contraposition $\neg\theta \le \neg\iota \mapsto \iota \le \theta$ (used implicitly
with double-negation cancellation in Section 8 and Section 10). -/
inductive ResiduationRule : Inequality P N → Inequality P N → Prop
  /-- ($\Diamond$-Res): $\Diamond\theta \le \iota \mapsto \theta \le \blacksquare\iota$. -/
  | diaRes (θ ι : HybridFormula P N) :
      ResiduationRule (.leIneq (.dia θ) ι) (.leIneq θ (.blackBox ι))
  /-- ($\neg$-Res-Left): $\neg\theta \le \iota \mapsto \neg\iota \le \theta$. -/
  | negResLeft (θ ι : HybridFormula P N) :
      ResiduationRule (.leIneq (.neg θ) ι) (.leIneq (.neg ι) θ)
  /-- ($\Box$-Res): $\theta \le \Box\iota \mapsto \Diamondblack\theta \le \iota$. -/
  | boxRes (θ ι : HybridFormula P N) :
      ResiduationRule (.leIneq θ (.box ι)) (.leIneq (.blackDia θ) ι)
  /-- ($\neg$-Res-Right): $\theta \le \neg\iota \mapsto \iota \le \neg\theta$. -/
  | negResRight (θ ι : HybridFormula P N) :
      ResiduationRule (.leIneq θ (.neg ι)) (.leIneq ι (.neg θ))
  /-- ($\neg$-Res-Contrapos): $\neg\theta \le \neg\iota \mapsto \iota \le \theta$. -/
  | negResContrapos (θ ι : HybridFormula P N) :
      ResiduationRule (.leIneq (.neg θ) (.neg ι)) (.leIneq ι θ)
  /-- ($\land$-Res-1): $\theta \land \iota \le \eta \mapsto \theta \le \iota \to \eta$. -/
  | andRes1 (θ ι η : HybridFormula P N) :
      ResiduationRule (.leIneq (.and θ ι) η) (.leIneq θ (.imp ι η))
  /-- ($\lor$-Res-1): $\theta \le \iota \lor \eta \mapsto \theta \land \neg\iota \le \eta$. -/
  | orRes1 (θ ι η : HybridFormula P N) :
      ResiduationRule (.leIneq θ (.or ι η)) (.leIneq (.and θ (.neg ι)) η)
  /-- ($\land$-Res-2): $\theta \land \iota \le \eta \mapsto \iota \le \theta \to \eta$. -/
  | andRes2 (θ ι η : HybridFormula P N) :
      ResiduationRule (.leIneq (.and θ ι) η) (.leIneq ι (.imp θ η))
  /-- ($\lor$-Res-2): $\theta \le \iota \lor \eta \mapsto \theta \land \neg\eta \le \iota$. -/
  | orRes2 (θ ι η : HybridFormula P N) :
      ResiduationRule (.leIneq θ (.or ι η)) (.leIneq (.and θ (.neg η)) ι)
  /-- ($\to$-Res-1): $\theta \le \iota \to \eta \mapsto \theta \land \iota \le \eta$. -/
  | impRes1 (θ ι η : HybridFormula P N) :
      ResiduationRule (.leIneq θ (.imp ι η)) (.leIneq (.and θ ι) η)
  /-- ($\to$-Res-2): $\theta \le \iota \to \eta \mapsto \iota \le \theta \to \eta$. -/
  | impRes2 (θ ι η : HybridFormula P N) :
      ResiduationRule (.leIneq θ (.imp ι η)) (.leIneq ι (.imp θ η))
  /-- (${\diamdot}$-Res): ${\diamdot}\theta \le \iota \mapsto \theta \le {\boxdotb}\iota$. -/
  | dotDiaRes (θ ι : HybridFormula P N) :
      ResiduationRule (.leIneq (.dotDia θ) ι) (.leIneq θ (.blackDotBox ι))
  /-- (${\boxdot}$-Res): $\theta \le {\boxdot}\iota \mapsto {\diamdotb}\theta \le \iota$. -/
  | dotBoxRes (θ ι : HybridFormula P N) :
      ResiduationRule (.leIneq θ (.dotBox ι)) (.leIneq (.blackDotDia θ) ι)

/-- Inverse residuation rules for black modalities (enabled when `allowBlack = true`). -/
inductive BlackResiduationRule : Inequality P N → Inequality P N → Prop
  /-- ($\Diamondblack$-Res): $\Diamondblack\theta \le \iota \mapsto \theta \le \Box\iota$. -/
  | blackDiaRes (θ ι : HybridFormula P N) :
      BlackResiduationRule (.leIneq (.blackDia θ) ι) (.leIneq θ (.box ι))
  /-- ($\blacksquare$-Res): $\theta \le \blacksquare\iota \mapsto \Diamond\theta \le \iota$. -/
  | blackBoxRes (θ ι : HybridFormula P N) :
      BlackResiduationRule (.leIneq θ (.blackBox ι)) (.leIneq (.dia θ) ι)
  /-- (${\diamdotb}$-Res): ${\diamdotb}\theta \le \iota \mapsto \theta \le {\boxdot}\iota$. -/
  | blackDotDiaRes (θ ι : HybridFormula P N) :
      BlackResiduationRule (.leIneq (.blackDotDia θ) ι) (.leIneq θ (.dotBox ι))
  /-- (${\boxdotb}$-Res): $\theta \le {\boxdotb}\iota \mapsto {\diamdot}\theta \le \iota$. -/
  | blackDotBoxRes (θ ι : HybridFormula P N) :
      BlackResiduationRule (.leIneq θ (.blackDotBox ι)) (.leIneq (.dotDia θ) ι)

/-- Pointwise semantic equivalence of each standard residuation rule. -/
theorem satisfiesIneq_iff_of_residuationRule {ineq ineq' : Inequality P N}
    (h : ResiduationRule ineq ineq') (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) :
    SatisfiesIneq R R' V J ineq ↔ SatisfiesIneq R R' V J ineq' := by
  cases h with
  | diaRes θ ι =>
    simp only [satisfiesIneq_def, HybridFormula.truthSet_dia, HybridFormula.truthSet_blackBox,
      Set.subset_def, SetRel.mem_preimage, SetRel.mem_core, SetRel.mem_inv]
    exact ⟨fun h v hv _ hwv ↦ h _ ⟨v, hv, hwv⟩, fun h _ ⟨v, hv, hwv⟩ ↦ h v hv hwv⟩
  | boxRes θ ι =>
    simp only [satisfiesIneq_def, HybridFormula.truthSet_box, HybridFormula.truthSet_blackDia,
      Set.subset_def, SetRel.mem_core, SetRel.mem_image]
    exact ⟨fun h _ ⟨w, hw, hwv⟩ ↦ h w hw hwv, fun h w hw _ hwv ↦ h _ ⟨w, hw, hwv⟩⟩
  | dotDiaRes θ ι =>
    simp only [satisfiesIneq_def, HybridFormula.truthSet_dotDia,
      HybridFormula.truthSet_blackDotBox, Set.subset_def, SetRel.mem_image, SetRel.mem_core]
    exact ⟨fun h v hv _ hvw ↦ h _ ⟨v, hv, hvw⟩, fun h _ ⟨v, hv, hvw⟩ ↦ h v hv hvw⟩
  | dotBoxRes θ ι =>
    simp only [satisfiesIneq_def, HybridFormula.truthSet_dotBox,
      HybridFormula.truthSet_blackDotDia, Set.subset_def, SetRel.mem_core, SetRel.mem_inv,
      SetRel.mem_preimage]
    exact ⟨fun h _ ⟨w, hw, hvw⟩ ↦ h w hw hvw, fun h v hv _ hvw ↦ h _ ⟨v, hv, hvw⟩⟩
  | negResLeft θ ι | negResRight θ ι | negResContrapos θ ι =>
    simp only [satisfiesIneq_def, HybridFormula.truthSet_neg, Set.subset_def, Set.mem_compl_iff]
    exact forall_congr' fun x ↦ by tauto
  | andRes1 θ ι η | orRes1 θ ι η | andRes2 θ ι η | orRes2 θ ι η | impRes1 θ ι η | impRes2 θ ι η =>
    simp only [satisfiesIneq_def, HybridFormula.truthSet_and, HybridFormula.truthSet_or,
      HybridFormula.truthSet_imp, HybridFormula.truthSet_neg, Set.subset_def, Set.mem_inter_iff,
      Set.mem_union, Set.mem_compl_iff]
    exact forall_congr' fun x ↦ by tauto

/-- Pointwise semantic equivalence of each of the 4 black residuation rules. -/
theorem satisfiesIneq_iff_of_blackResiduationRule {ineq ineq' : Inequality P N}
    (h : BlackResiduationRule ineq ineq') (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) :
    SatisfiesIneq R R' V J ineq ↔ SatisfiesIneq R R' V J ineq' := by
  cases h with
  | blackDiaRes θ ι =>
    exact (satisfiesIneq_iff_of_residuationRule (.boxRes θ ι) R R' V J).symm
  | blackBoxRes θ ι =>
    exact (satisfiesIneq_iff_of_residuationRule (.diaRes θ ι) R R' V J).symm
  | blackDotDiaRes θ ι =>
    exact (satisfiesIneq_iff_of_residuationRule (.dotBoxRes θ ι) R R' V J).symm
  | blackDotBoxRes θ ι =>
    exact (satisfiesIneq_iff_of_residuationRule (.dotDiaRes θ ι) R R' V J).symm

/-- The 5 standard approximation rules of Section 6.2 (lines 1217–1233) on a Stage 2 system with
goal nominals `(i₀, i₁)`. -/
inductive ApproxStep : System P N → N → N → System P N → Prop
  /-- ($\Diamond$-Approx): replace $\nomi \le \Diamond\theta$ with
  $[\nomj \le \theta, \nomi \le \Diamond\nomj]$ for fresh $\nomj$. -/
  | diaApprox (L₁ L₂ : System P N) (i j i₀ i₁ : N) (θ : HybridFormula P N) :
      IsFreshNom j (L₁ ++ Inequality.leIneq (.nom i) (.dia θ) :: L₂) i₀ i₁ →
      ApproxStep (L₁ ++ Inequality.leIneq (.nom i) (.dia θ) :: L₂) i₀ i₁
        (L₁ ++ Inequality.leIneq (.nom j) θ :: Inequality.leIneq (.nom i) (.dia (.nom j)) :: L₂)
  /-- ($\Box$-Approx): replace $\Box\theta \le \neg\nomi$ with
  $[\theta \le \neg\nomj, \Box\neg\nomj \le \neg\nomi]$ for fresh $\nomj$. -/
  | boxApprox (L₁ L₂ : System P N) (i j i₀ i₁ : N) (θ : HybridFormula P N) :
      IsFreshNom j (L₁ ++ Inequality.leIneq (.box θ) (.neg (.nom i)) :: L₂) i₀ i₁ →
      ApproxStep (L₁ ++ Inequality.leIneq (.box θ) (.neg (.nom i)) :: L₂) i₀ i₁
        (L₁ ++ Inequality.leIneq θ (.neg (.nom j)) ::
          Inequality.leIneq (.box (.neg (.nom j))) (.neg (.nom i)) :: L₂)
  /-- (${\diamdot}$-Approx): replace $\nomi \le {\diamdot}\theta$ with
  $[\nomj \le \theta, \nomi \le {\diamdot}\nomj]$ for fresh $\nomj$. -/
  | dotDiaApprox (L₁ L₂ : System P N) (i j i₀ i₁ : N) (θ : HybridFormula P N) :
      IsFreshNom j (L₁ ++ Inequality.leIneq (.nom i) (.dotDia θ) :: L₂) i₀ i₁ →
      ApproxStep (L₁ ++ Inequality.leIneq (.nom i) (.dotDia θ) :: L₂) i₀ i₁
        (L₁ ++ Inequality.leIneq (.nom j) θ ::
          Inequality.leIneq (.nom i) (.dotDia (.nom j)) :: L₂)
  /-- (${\boxdot}$-Approx): replace ${\boxdot}\theta \le \neg\nomi$ with
  $[\theta \le \neg\nomj, {\boxdot}\neg\nomj \le \neg\nomi]$ for fresh $\nomj$. -/
  | dotBoxApprox (L₁ L₂ : System P N) (i j i₀ i₁ : N) (θ : HybridFormula P N) :
      IsFreshNom j (L₁ ++ Inequality.leIneq (.dotBox θ) (.neg (.nom i)) :: L₂) i₀ i₁ →
      ApproxStep (L₁ ++ Inequality.leIneq (.dotBox θ) (.neg (.nom i)) :: L₂) i₀ i₁
        (L₁ ++ Inequality.leIneq θ (.neg (.nom j)) ::
          Inequality.leIneq (.dotBox (.neg (.nom j))) (.neg (.nom i)) :: L₂)
  /-- ($\to$-Approx): replace $\alpha \to \beta \le \neg\nomi$ with
  $[\nomj \le \alpha, \beta \le \neg\nomk, (\nomj \to \neg\nomk) \le \neg\nomi]$ for distinct
  fresh $\nomj \ne \nomk$. -/
  | impApprox (L₁ L₂ : System P N) (i j k i₀ i₁ : N) (α β : HybridFormula P N) :
      IsFreshNom j (L₁ ++ Inequality.leIneq (.imp α β) (.neg (.nom i)) :: L₂) i₀ i₁ →
      IsFreshNom k (L₁ ++ Inequality.leIneq (.imp α β) (.neg (.nom i)) :: L₂) i₀ i₁ →
      j ≠ k →
      ApproxStep (L₁ ++ Inequality.leIneq (.imp α β) (.neg (.nom i)) :: L₂) i₀ i₁
        (L₁ ++ Inequality.leIneq (.nom j) α :: Inequality.leIneq β (.neg (.nom k)) ::
          Inequality.leIneq (.imp (.nom j) (.neg (.nom k))) (.neg (.nom i)) :: L₂)

/-- The 4 black-connective approximation rules (enabled when `allowBlack = true`). -/
inductive BlackApproxStep : System P N → N → N → System P N → Prop
  /-- ($\Diamondblack$-Approx): replace $\nomi \le \Diamondblack\theta$ with
  $[\nomj \le \theta, \nomi \le \Diamondblack\nomj]$ for fresh $\nomj$. -/
  | blackDiaApprox (L₁ L₂ : System P N) (i j i₀ i₁ : N) (θ : HybridFormula P N) :
      IsFreshNom j (L₁ ++ Inequality.leIneq (.nom i) (.blackDia θ) :: L₂) i₀ i₁ →
      BlackApproxStep (L₁ ++ Inequality.leIneq (.nom i) (.blackDia θ) :: L₂) i₀ i₁
        (L₁ ++ Inequality.leIneq (.nom j) θ ::
          Inequality.leIneq (.nom i) (.blackDia (.nom j)) :: L₂)
  /-- ($\blacksquare$-Approx): replace $\blacksquare\theta \le \neg\nomi$ with
  $[\theta \le \neg\nomj, \blacksquare\neg\nomj \le \neg\nomi]$ for fresh $\nomj$. -/
  | blackBoxApprox (L₁ L₂ : System P N) (i j i₀ i₁ : N) (θ : HybridFormula P N) :
      IsFreshNom j (L₁ ++ Inequality.leIneq (.blackBox θ) (.neg (.nom i)) :: L₂) i₀ i₁ →
      BlackApproxStep (L₁ ++ Inequality.leIneq (.blackBox θ) (.neg (.nom i)) :: L₂) i₀ i₁
        (L₁ ++ Inequality.leIneq θ (.neg (.nom j)) ::
          Inequality.leIneq (.blackBox (.neg (.nom j))) (.neg (.nom i)) :: L₂)
  /-- (${\diamdotb}$-Approx): replace $\nomi \le {\diamdotb}\theta$ with
  $[\nomj \le \theta, \nomi \le {\diamdotb}\nomj]$ for fresh $\nomj$. -/
  | blackDotDiaApprox (L₁ L₂ : System P N) (i j i₀ i₁ : N) (θ : HybridFormula P N) :
      IsFreshNom j (L₁ ++ Inequality.leIneq (.nom i) (.blackDotDia θ) :: L₂) i₀ i₁ →
      BlackApproxStep (L₁ ++ Inequality.leIneq (.nom i) (.blackDotDia θ) :: L₂) i₀ i₁
        (L₁ ++ Inequality.leIneq (.nom j) θ ::
          Inequality.leIneq (.nom i) (.blackDotDia (.nom j)) :: L₂)
  /-- (${\boxdotb}$-Approx): replace ${\boxdotb}\theta \le \neg\nomi$ with
  $[\theta \le \neg\nomj, {\boxdotb}\neg\nomj \le \neg\nomi]$ for fresh $\nomj$. -/
  | blackDotBoxApprox (L₁ L₂ : System P N) (i j i₀ i₁ : N) (θ : HybridFormula P N) :
      IsFreshNom j (L₁ ++ Inequality.leIneq (.blackDotBox θ) (.neg (.nom i)) :: L₂) i₀ i₁ →
      BlackApproxStep (L₁ ++ Inequality.leIneq (.blackDotBox θ) (.neg (.nom i)) :: L₂) i₀ i₁
        (L₁ ++ Inequality.leIneq θ (.neg (.nom j)) ::
          Inequality.leIneq (.blackDotBox (.neg (.nom j))) (.neg (.nom i)) :: L₂)

/-- Right-handed Ackermann step (lines 1237–1258): partitions `S` up to permutation into lower
bounds $\theta_k \le p$ ($p \notin \mathsf{Prop}(\theta_k)$) and remainder inequalities
$\eta_i \le \iota_i$ ($\eta_i$ positive in $p$, $\iota_i$ negative in $p$), producing `S'` by
substituting `disjList θs` for $p$ across `rest`. -/
def RightAckermannStep (p : P) (θs : List (HybridFormula P N)) (rest S S' : System P N) :
    Prop :=
  List.Perm S ((θs.map fun θ ↦ Inequality.leIneq θ (.var p)) ++ rest) ∧
    (∀ θ ∈ θs, p ∉ θ.propVars) ∧
    (∀ ineq ∈ rest, ineq.rel = .le ∧ ineq.lhs.IsPositiveIn p ∧ ineq.rhs.IsNegativeIn p) ∧
    S' = rest.map fun ineq ↦ ineq.subst p (HybridFormula.disjList θs)

lemma rightAckermannStep_def (p : P) (θs : List (HybridFormula P N)) (rest S S' : System P N) :
    RightAckermannStep p θs rest S S' =
      (List.Perm S ((θs.map fun θ ↦ Inequality.leIneq θ (.var p)) ++ rest) ∧
        (∀ θ ∈ θs, p ∉ θ.propVars) ∧
        (∀ ineq ∈ rest, ineq.rel = .le ∧ ineq.lhs.IsPositiveIn p ∧ ineq.rhs.IsNegativeIn p) ∧
        S' = rest.map fun ineq ↦ ineq.subst p (HybridFormula.disjList θs)) := rfl

@[simp, grind =]
theorem rightAckermannStep_iff {p : P} {θs : List (HybridFormula P N)}
    {rest S S' : System P N} :
    RightAckermannStep p θs rest S S' ↔
      List.Perm S ((θs.map fun θ ↦ Inequality.leIneq θ (.var p)) ++ rest) ∧
        (∀ θ ∈ θs, p ∉ θ.propVars) ∧
        (∀ ineq ∈ rest, ineq.rel = .le ∧ ineq.lhs.IsPositiveIn p ∧ ineq.rhs.IsNegativeIn p) ∧
        S' = rest.map fun ineq ↦ ineq.subst p (HybridFormula.disjList θs) := Iff.rfl

/-- Left-handed Ackermann step (lines 1260–1281): partitions `S` up to permutation into upper
bounds $p \le \theta_k$ ($p \notin \mathsf{Prop}(\theta_k)$) and remainder inequalities
$\eta_i \le \iota_i$ ($\eta_i$ negative in $p$, $\iota_i$ positive in $p$), producing `S'` by
substituting `conjList θs` for $p$ across `rest`. -/
def LeftAckermannStep (p : P) (θs : List (HybridFormula P N)) (rest S S' : System P N) :
    Prop :=
  List.Perm S ((θs.map fun θ ↦ Inequality.leIneq (.var p) θ) ++ rest) ∧
    (∀ θ ∈ θs, p ∉ θ.propVars) ∧
    (∀ ineq ∈ rest, ineq.rel = .le ∧ ineq.lhs.IsNegativeIn p ∧ ineq.rhs.IsPositiveIn p) ∧
    S' = rest.map fun ineq ↦ ineq.subst p (HybridFormula.conjList θs)

lemma leftAckermannStep_def (p : P) (θs : List (HybridFormula P N)) (rest S S' : System P N) :
    LeftAckermannStep p θs rest S S' =
      (List.Perm S ((θs.map fun θ ↦ Inequality.leIneq (.var p) θ) ++ rest) ∧
        (∀ θ ∈ θs, p ∉ θ.propVars) ∧
        (∀ ineq ∈ rest, ineq.rel = .le ∧ ineq.lhs.IsNegativeIn p ∧ ineq.rhs.IsPositiveIn p) ∧
        S' = rest.map fun ineq ↦ ineq.subst p (HybridFormula.conjList θs)) := rfl

@[simp, grind =]
theorem leftAckermannStep_iff {p : P} {θs : List (HybridFormula P N)}
    {rest S S' : System P N} :
    LeftAckermannStep p θs rest S S' ↔
      List.Perm S ((θs.map fun θ ↦ Inequality.leIneq (.var p) θ) ++ rest) ∧
        (∀ θ ∈ θs, p ∉ θ.propVars) ∧
        (∀ ineq ∈ rest, ineq.rel = .le ∧ ineq.lhs.IsNegativeIn p ∧ ineq.rhs.IsPositiveIn p) ∧
        S' = rest.map fun ineq ↦ ineq.subst p (HybridFormula.conjList θs) := Iff.rfl

/-- Right-handed or left-handed Ackermann step between Stage 2 systems. -/
inductive AckermannStep : System P N → System P N → Prop
  /-- Right-handed Ackermann step. -/
  | right (p : P) (θs : List (HybridFormula P N)) (rest S S' : System P N) :
      RightAckermannStep p θs rest S S' → AckermannStep S S'
  /-- Left-handed Ackermann step. -/
  | left (p : P) (θs : List (HybridFormula P N)) (rest S S' : System P N) :
      LeftAckermannStep p θs rest S S' → AckermannStep S S'

/-- Nonempty-bound variant of `AckermannStep` requiring `θs ≠ []` ($n \ge 1$). -/
inductive IsLiteralNonemptyAckermann : System P N → System P N → Prop
  /-- Right-handed Ackermann step with at least one lower bound $\theta_k \le p$. -/
  | right (p : P) (θs : List (HybridFormula P N)) (rest S S' : System P N) :
      θs ≠ [] → RightAckermannStep p θs rest S S' → IsLiteralNonemptyAckermann S S'
  /-- Left-handed Ackermann step with at least one upper bound $p \le \theta_k$. -/
  | left (p : P) (θs : List (HybridFormula P N)) (rest S S' : System P N) :
      θs ≠ [] → LeftAckermannStep p θs rest S S' → IsLiteralNonemptyAckermann S S'

/-- Every nonempty-bound Ackermann step is an `AckermannStep`. -/
theorem IsLiteralNonemptyAckermann.toAckermannStep {S S' : System P N}
    (h : IsLiteralNonemptyAckermann S S') : AckermannStep S S' := by
  cases h with
  | right p θs rest S S' _ hr => exact .right p θs rest S S' hr
  | left p θs rest S S' _ hl => exact .left p θs rest S S' hl

/-- Non-Ackermann Stage 2 step (`≤`-splitting, residuation, or approximation, with black rules
gated by `allowBlack`). -/
inductive NonAckermannStep (allowBlack : Bool) (i₀ i₁ : N) : System P N → System P N → Prop
  /-- Split an ordering inequality $\theta \le \eta \land \iota$ or
  $\theta \lor \eta \le \iota$ inside the system. -/
  | split (L₁ L₂ : System P N) {ineq ineq₁ ineq₂ : Inequality P N} :
      ineq.rel = .le → SplitIneq ineq ineq₁ ineq₂ →
      NonAckermannStep allowBlack i₀ i₁ (L₁ ++ ineq :: L₂) (L₁ ++ ineq₁ :: ineq₂ :: L₂)
  /-- Apply a standard residuation rule to an inequality in the system. -/
  | residuation (L₁ L₂ : System P N) {ineq ineq' : Inequality P N} :
      ResiduationRule ineq ineq' →
      NonAckermannStep allowBlack i₀ i₁ (L₁ ++ ineq :: L₂) (L₁ ++ ineq' :: L₂)
  /-- Apply one of the 4 black residuation rules when `allowBlack = true`. -/
  | blackResiduation (h : allowBlack = true) (L₁ L₂ : System P N)
      {ineq ineq' : Inequality P N} :
      BlackResiduationRule ineq ineq' →
      NonAckermannStep allowBlack i₀ i₁ (L₁ ++ ineq :: L₂) (L₁ ++ ineq' :: L₂)
  /-- Apply one of the 5 standard approximation rules. -/
  | approx {S S' : System P N} :
      ApproxStep S i₀ i₁ S' → NonAckermannStep allowBlack i₀ i₁ S S'
  /-- Apply one of the 4 black approximation rules when `allowBlack = true`. -/
  | blackApprox (h : allowBlack = true) {S S' : System P N} :
      BlackApproxStep S i₀ i₁ S' → NonAckermannStep allowBlack i₀ i₁ S S'

/-- Single Stage 2 step (either non-Ackermann or Ackermann) with fixed goal nominals `(i₀, i₁)`.
-/
inductive Stage2Step (allowBlack : Bool) (i₀ i₁ : N) : System P N → System P N → Prop
  /-- Non-Ackermann Stage 2 step (splitting, residuation, or approximation). -/
  | nonAck {S S' : System P N} :
      NonAckermannStep allowBlack i₀ i₁ S S' → Stage2Step allowBlack i₀ i₁ S S'
  /-- Right-handed or left-handed Ackermann step. -/
  | ack {S S' : System P N} :
      AckermannStep S S' → Stage2Step allowBlack i₀ i₁ S S'

/-- Reflexive-transitive Stage 2 reduction relation `S ⟶* S'`. -/
def Stage2Reduces (allowBlack : Bool) (i₀ i₁ : N) : System P N → System P N → Prop :=
  Relation.ReflTransGen (Stage2Step allowBlack i₀ i₁)

lemma stage2Reduces_def (P : Type u) (N : Type v) (allowBlack : Bool) (i₀ i₁ : N) :
    (Stage2Reduces allowBlack i₀ i₁ : System P N → System P N → Prop) =
      Relation.ReflTransGen (Stage2Step allowBlack i₀ i₁) := rfl

/-- Constructive Stage 2 execution trace from `S₁` to `S₂`, explicitly recording each
non-Ackermann, right-handed Ackermann, and left-handed Ackermann step. -/
inductive Stage2Trace (allowBlack : Bool) (i₀ i₁ : N) :
    System P N → System P N → Type (max u v)
  /-- Zero-step trace. -/
  | refl (S : System P N) : Stage2Trace allowBlack i₀ i₁ S S
  /-- Prepend a non-Ackermann Stage 2 step. -/
  | nonAck {S₁ S₂ S₃ : System P N} :
      NonAckermannStep allowBlack i₀ i₁ S₁ S₂ →
      Stage2Trace allowBlack i₀ i₁ S₂ S₃ →
      Stage2Trace allowBlack i₀ i₁ S₁ S₃
  /-- Prepend a right-handed Ackermann step eliminating `p` with lower bounds `θs` and `rest`. -/
  | rightAck {S₁ S₂ S₃ : System P N} (p : P) (θs : List (HybridFormula P N))
      (rest : System P N) :
      RightAckermannStep p θs rest S₁ S₂ →
      Stage2Trace allowBlack i₀ i₁ S₂ S₃ →
      Stage2Trace allowBlack i₀ i₁ S₁ S₃
  /-- Prepend a left-handed Ackermann step eliminating `p` with upper bounds `θs` and `rest`. -/
  | leftAck {S₁ S₂ S₃ : System P N} (p : P) (θs : List (HybridFormula P N))
      (rest : System P N) :
      LeftAckermannStep p θs rest S₁ S₂ →
      Stage2Trace allowBlack i₀ i₁ S₂ S₃ →
      Stage2Trace allowBlack i₀ i₁ S₁ S₃

namespace Stage2Trace

/-- Concatenate two Stage 2 execution traces. -/
def trans {allowBlack : Bool} {i₀ i₁ : N} {S₁ S₂ S₃ : System P N} :
    Stage2Trace allowBlack i₀ i₁ S₁ S₂ →
      Stage2Trace allowBlack i₀ i₁ S₂ S₃ →
      Stage2Trace allowBlack i₀ i₁ S₁ S₃
  | .refl _, t₂ => t₂
  | .nonAck h t₁, t₂ => .nonAck h (t₁.trans t₂)
  | .rightAck p θs rest h t₁, t₂ => .rightAck p θs rest h (t₁.trans t₂)
  | .leftAck p θs rest h t₁, t₂ => .leftAck p θs rest h (t₁.trans t₂)

/-- Single non-Ackermann step packaged as a `Stage2Trace`. -/
def singleNonAck {allowBlack : Bool} {i₀ i₁ : N} {S₁ S₂ : System P N}
    (h : NonAckermannStep allowBlack i₀ i₁ S₁ S₂) : Stage2Trace allowBlack i₀ i₁ S₁ S₂ :=
  .nonAck h (.refl S₂)

/-- Single right-handed Ackermann step packaged as a `Stage2Trace`. -/
def singleRightAck {allowBlack : Bool} {i₀ i₁ : N} {S₁ S₂ : System P N} (p : P)
    (θs : List (HybridFormula P N)) (rest : System P N)
    (h : RightAckermannStep p θs rest S₁ S₂) : Stage2Trace allowBlack i₀ i₁ S₁ S₂ :=
  .rightAck p θs rest h (.refl S₂)

/-- Single left-handed Ackermann step packaged as a `Stage2Trace`. -/
def singleLeftAck {allowBlack : Bool} {i₀ i₁ : N} {S₁ S₂ : System P N} (p : P)
    (θs : List (HybridFormula P N)) (rest : System P N)
    (h : LeftAckermannStep p θs rest S₁ S₂) : Stage2Trace allowBlack i₀ i₁ S₁ S₂ :=
  .leftAck p θs rest h (.refl S₂)

/-- List of systems immediately preceding each Ackermann rule execution along a `Stage2Trace`
(for inspecting topological correctness in Section 9 Definition 47). -/
def ackermannSystems {allowBlack : Bool} {i₀ i₁ : N} {S₁ S₂ : System P N} :
    Stage2Trace allowBlack i₀ i₁ S₁ S₂ → List (System P N)
  | .refl _ => []
  | .nonAck _ t => t.ackermannSystems
  | .rightAck _ _ _ _ t => S₁ :: t.ackermannSystems
  | .leftAck _ _ _ _ t => S₁ :: t.ackermannSystems

@[simp, grind =]
theorem ackermannSystems_refl {allowBlack : Bool} {i₀ i₁ : N} (S : System P N) :
    (Stage2Trace.refl (allowBlack := allowBlack) (i₀ := i₀) (i₁ := i₁) S).ackermannSystems =
      [] := rfl

@[simp, grind =]
theorem ackermannSystems_nonAck {allowBlack : Bool} {i₀ i₁ : N} {S₁ S₂ S₃ : System P N}
    (h : NonAckermannStep allowBlack i₀ i₁ S₁ S₂) (t : Stage2Trace allowBlack i₀ i₁ S₂ S₃) :
    (Stage2Trace.nonAck h t).ackermannSystems = t.ackermannSystems := rfl

@[simp, grind =]
theorem ackermannSystems_rightAck {allowBlack : Bool} {i₀ i₁ : N} {S₁ S₂ S₃ : System P N}
    (p : P) (θs : List (HybridFormula P N)) (rest : System P N)
    (h : RightAckermannStep p θs rest S₁ S₂) (t : Stage2Trace allowBlack i₀ i₁ S₂ S₃) :
    (Stage2Trace.rightAck p θs rest h t).ackermannSystems = S₁ :: t.ackermannSystems := rfl

@[simp, grind =]
theorem ackermannSystems_leftAck {allowBlack : Bool} {i₀ i₁ : N} {S₁ S₂ S₃ : System P N}
    (p : P) (θs : List (HybridFormula P N)) (rest : System P N)
    (h : LeftAckermannStep p θs rest S₁ S₂) (t : Stage2Trace allowBlack i₀ i₁ S₂ S₃) :
    (Stage2Trace.leftAck p θs rest h t).ackermannSystems = S₁ :: t.ackermannSystems := rfl

@[simp]
theorem ackermannSystems_trans {allowBlack : Bool} {i₀ i₁ : N} {S₁ S₂ S₃ : System P N}
    (t₁ : Stage2Trace allowBlack i₀ i₁ S₁ S₂) (t₂ : Stage2Trace allowBlack i₀ i₁ S₂ S₃) :
    (t₁.trans t₂).ackermannSystems = t₁.ackermannSystems ++ t₂.ackermannSystems := by
  induction t₁ with
  | refl _ => rfl
  | nonAck _ _ ih => exact ih t₂
  | rightAck _ _ _ _ _ ih | leftAck _ _ _ _ _ ih => simp [trans, ih t₂]

/-- Predicate asserting that every Ackermann step in a `Stage2Trace` uses a nonempty bound list
`θs ≠ []`. -/
def HasNonemptyAckermann {allowBlack : Bool} {i₀ i₁ : N} {S₁ S₂ : System P N} :
    Stage2Trace allowBlack i₀ i₁ S₁ S₂ → Prop
  | .refl _ => True
  | .nonAck _ t => t.HasNonemptyAckermann
  | .rightAck _ θs _ _ t => θs ≠ [] ∧ t.HasNonemptyAckermann
  | .leftAck _ θs _ _ t => θs ≠ [] ∧ t.HasNonemptyAckermann

@[simp]
theorem hasNonemptyAckermann_refl {allowBlack : Bool} {i₀ i₁ : N} (S : System P N) :
    (Stage2Trace.refl (allowBlack := allowBlack) (i₀ := i₀) (i₁ := i₁)
      S).HasNonemptyAckermann := trivial

@[simp, grind =]
theorem hasNonemptyAckermann_nonAck {allowBlack : Bool} {i₀ i₁ : N} {S₁ S₂ S₃ : System P N}
    (h : NonAckermannStep allowBlack i₀ i₁ S₁ S₂) (t : Stage2Trace allowBlack i₀ i₁ S₂ S₃) :
    (Stage2Trace.nonAck h t).HasNonemptyAckermann ↔ t.HasNonemptyAckermann := Iff.rfl

@[simp, grind =]
theorem hasNonemptyAckermann_rightAck {allowBlack : Bool} {i₀ i₁ : N} {S₁ S₂ S₃ : System P N}
    (p : P) (θs : List (HybridFormula P N)) (rest : System P N)
    (h : RightAckermannStep p θs rest S₁ S₂) (t : Stage2Trace allowBlack i₀ i₁ S₂ S₃) :
    (Stage2Trace.rightAck p θs rest h t).HasNonemptyAckermann ↔
      θs ≠ [] ∧ t.HasNonemptyAckermann := Iff.rfl

@[simp, grind =]
theorem hasNonemptyAckermann_leftAck {allowBlack : Bool} {i₀ i₁ : N} {S₁ S₂ S₃ : System P N}
    (p : P) (θs : List (HybridFormula P N)) (rest : System P N)
    (h : LeftAckermannStep p θs rest S₁ S₂) (t : Stage2Trace allowBlack i₀ i₁ S₂ S₃) :
    (Stage2Trace.leftAck p θs rest h t).HasNonemptyAckermann ↔
      θs ≠ [] ∧ t.HasNonemptyAckermann := Iff.rfl

/-- Forget step witnesses from a `Stage2Trace` to obtain `Stage2Reduces`. -/
theorem toReduces {allowBlack : Bool} {i₀ i₁ : N} {S₁ S₂ : System P N}
    (t : Stage2Trace allowBlack i₀ i₁ S₁ S₂) : Stage2Reduces allowBlack i₀ i₁ S₁ S₂ := by
  induction t with
  | refl _ => exact Relation.ReflTransGen.refl
  | nonAck h _ ih => exact Relation.ReflTransGen.head (.nonAck h) ih
  | rightAck p θs rest h _ ih =>
    exact Relation.ReflTransGen.head (.ack (.right p θs rest _ _ h)) ih
  | leftAck p θs rest h _ ih =>
    exact Relation.ReflTransGen.head (.ack (.left p θs rest _ _ h)) ih

end Stage2Trace

/-- `Stage2Trace` inhabitation is equivalent to the propositional reduction `Stage2Reduces`. -/
theorem nonempty_stage2Trace_iff_stage2Reduces {allowBlack : Bool} {i₀ i₁ : N}
    {S₁ S₂ : System P N} :
    Nonempty (Stage2Trace allowBlack i₀ i₁ S₁ S₂) ↔ Stage2Reduces allowBlack i₀ i₁ S₁ S₂ := by
  refine ⟨fun ⟨t⟩ ↦ t.toReduces, fun h ↦ ?_⟩
  induction h with
  | refl => exact ⟨.refl S₁⟩
  | tail _ hstep ih =>
    rcases ih with ⟨t⟩
    cases hstep with
    | nonAck hn => exact ⟨t.trans (.singleNonAck hn)⟩
    | ack ha =>
      cases ha with
      | right p θs rest _ _ hr => exact ⟨t.trans (.singleRightAck p θs rest hr)⟩
      | left p θs rest _ _ hl => exact ⟨t.trans (.singleLeftAck p θs rest hl)⟩

/-- Every Stage 2 trace preserves `System.AllLe`. -/
theorem Stage2Trace.allLe {allowBlack : Bool} {i₀ i₁ : N} {S₁ S₂ : System P N}
    (t : Stage2Trace allowBlack i₀ i₁ S₁ S₂) (h₁ : System.AllLe S₁) : System.AllLe S₂ := by
  induction t with
  | refl _ => exact h₁
  | nonAck hn _ ih =>
    apply ih
    intro ineq hineq
    cases hn with
    | split L₁ L₂ hrel hs =>
      simp only [List.mem_append, List.mem_cons] at hineq
      rcases hineq with hm | rfl | rfl | hm
      · exact h₁ _ (by simp [hm])
      · cases hs <;> exact hrel
      · cases hs <;> exact hrel
      · exact h₁ _ (by simp [hm])
    | residuation L₁ L₂ hr =>
      simp only [List.mem_append, List.mem_cons] at hineq
      rcases hineq with hm | rfl | hm
      · exact h₁ _ (by simp [hm])
      · cases hr <;> rfl
      · exact h₁ _ (by simp [hm])
    | blackResiduation _ L₁ L₂ hr =>
      simp only [List.mem_append, List.mem_cons] at hineq
      rcases hineq with hm | rfl | hm
      · exact h₁ _ (by simp [hm])
      · cases hr <;> rfl
      · exact h₁ _ (by simp [hm])
    | approx ha =>
      cases ha with
      | diaApprox L₁ L₂ i j _ _ θ _ | boxApprox L₁ L₂ i j _ _ θ _
      | dotDiaApprox L₁ L₂ i j _ _ θ _ | dotBoxApprox L₁ L₂ i j _ _ θ _ =>
        simp only [List.mem_append, List.mem_cons] at hineq
        rcases hineq with hm | rfl | rfl | hm
        · exact h₁ _ (by simp [hm])
        · rfl
        · rfl
        · exact h₁ _ (by simp [hm])
      | impApprox L₁ L₂ i j k _ _ α β _ _ _ =>
        simp only [List.mem_append, List.mem_cons] at hineq
        rcases hineq with hm | rfl | rfl | rfl | hm
        · exact h₁ _ (by simp [hm])
        · rfl
        · rfl
        · rfl
        · exact h₁ _ (by simp [hm])
    | blackApprox _ ha =>
      cases ha <;>
        (simp only [List.mem_append, List.mem_cons] at hineq;
         rcases hineq with hm | rfl | rfl | hm
         · exact h₁ _ (by simp [hm])
         · rfl
         · rfl
         · exact h₁ _ (by simp [hm]))
  | rightAck p θs rest hr _ ih =>
    apply ih
    rcases hr with ⟨_, _, hrest, rfl⟩
    intro ineq hineq
    rcases List.mem_map.mp hineq with ⟨orig, horig, rfl⟩
    exact (hrest orig horig).1
  | leftAck p θs rest hl _ ih =>
    apply ih
    rcases hl with ⟨_, _, hrest, rfl⟩
    intro ineq hineq
    rcases List.mem_map.mp hineq with ⟨orig, horig, rfl⟩
    exact (hrest orig horig).1

/-- Stage 2–3 execution branch for a single preprocessed consequent $\alpha \le \beta$ with
shared antecedent list `ants`. -/
structure AlbaBranch (allowBlack : Bool) (ants : MetaConjIneq P N)
    (α β : HybridFormula P N) : Type (max u v) where
  /-- First fresh nominal $\nomi_0$ introduced by first approximation. -/
  i₀ : N
  /-- Second fresh nominal $\nomi_1$ introduced by first approximation. -/
  i₁ : N
  /-- Distinctness $\nomi_0 \ne \nomi_1$. -/
  i₀_ne_i₁ : i₀ ≠ i₁
  /-- Freshness of $\nomi_0$ with respect to `ants`, $\alpha$, and $\beta$. -/
  i₀_fresh : i₀ ∉ QuasiInequality.nomVars ⟨ants, [.leIneq α β]⟩
  /-- Freshness of $\nomi_1$ with respect to `ants`, $\alpha$, and $\beta$. -/
  i₁_fresh : i₁ ∉ QuasiInequality.nomVars ⟨ants, [.leIneq α β]⟩
  /-- Reduced pure Stage 2 system `Reduce(ants, i₀ ≤ α, β ≤ ¬i₁)`. -/
  reducedSystem : System P N
  /-- Constructive Stage 2 reduction trace from `initSystem` to `reducedSystem`. -/
  trace : Stage2Trace allowBlack i₀ i₁ (initSystem ants i₀ α i₁ β) reducedSystem
  /-- Every inequality in `reducedSystem` is pure. -/
  reduced_isPure : System.IsPure reducedSystem

/-- Pure output quasi-inequality `⟨b.reducedSystem, [goalIneq b.i₀ b.i₁]⟩` of an `AlbaBranch`. -/
def AlbaBranch.outputQuasi {allowBlack : Bool} {ants : MetaConjIneq P N}
    {α β : HybridFormula P N} (b : AlbaBranch allowBlack ants α β) : QuasiInequality P N :=
  ⟨b.reducedSystem, [goalIneq b.i₀ b.i₁]⟩

lemma AlbaBranch.outputQuasi_def {allowBlack : Bool} {ants : MetaConjIneq P N}
    {α β : HybridFormula P N} (b : AlbaBranch allowBlack ants α β) :
    b.outputQuasi = ⟨b.reducedSystem, [goalIneq b.i₀ b.i₁]⟩ := rfl

/-- The output quasi-inequality of any `AlbaBranch` is pure. -/
theorem AlbaBranch.isPure_outputQuasi {allowBlack : Bool} {ants : MetaConjIneq P N}
    {α β : HybridFormula P N} (b : AlbaBranch allowBlack ants α β) :
    b.outputQuasi.IsPure := by
  refine ⟨b.reduced_isPure, ?_⟩
  intro ineq hineq
  simp only [AlbaBranch.outputQuasi_def, List.mem_singleton] at hineq
  subst hineq
  exact isPure_goalIneq b.i₀ b.i₁

/-- One-to-one list of `AlbaBranch` witnesses aligned with a list of consequent formula pairs. -/
inductive AlbaBranchList (allowBlack : Bool) (ants : MetaConjIneq P N) :
    List (HybridFormula P N × HybridFormula P N) → Type (max u v)
  /-- Empty branch list for zero consequents. -/
  | nil : AlbaBranchList allowBlack ants []
  /-- Head branch for $(\alpha, \beta)$ followed by branches for `tl`. -/
  | cons {α β : HybridFormula P N} {tl : List (HybridFormula P N × HybridFormula P N)}
      (head : AlbaBranch allowBlack ants α β)
      (tail : AlbaBranchList allowBlack ants tl) :
      AlbaBranchList allowBlack ants ((α, β) :: tl)

/-- Build an `AlbaBranchList` uniformly from a branch constructor over list members. -/
def AlbaBranchList.ofMem {allowBlack : Bool} {ants : MetaConjIneq P N} :
    (pairs : List (HybridFormula P N × HybridFormula P N)) →
      (∀ p ∈ pairs, AlbaBranch allowBlack ants p.1 p.2) →
      AlbaBranchList allowBlack ants pairs
  | [], _ => .nil
  | (α, β) :: tl, f =>
      .cons (f (α, β) (by simp))
        (ofMem tl fun p hp ↦ f p (List.mem_cons_of_mem _ hp))

/-- Extract the pure output quasi-inequalities across an `AlbaBranchList`. -/
def AlbaBranchList.outputQuasis {allowBlack : Bool} {ants : MetaConjIneq P N} :
    ∀ {pairs : List (HybridFormula P N × HybridFormula P N)},
      AlbaBranchList allowBlack ants pairs → List (QuasiInequality P N)
  | _, .nil => []
  | _, .cons hd tl => hd.outputQuasi :: tl.outputQuasis

@[simp, grind =]
theorem AlbaBranchList.outputQuasis_nil {allowBlack : Bool} {ants : MetaConjIneq P N} :
    (AlbaBranchList.nil : AlbaBranchList allowBlack ants []).outputQuasis = [] := rfl

@[simp, grind =]
theorem AlbaBranchList.outputQuasis_cons {allowBlack : Bool} {ants : MetaConjIneq P N}
    {α β : HybridFormula P N} {tl : List (HybridFormula P N × HybridFormula P N)}
    (hd : AlbaBranch allowBlack ants α β) (rest : AlbaBranchList allowBlack ants tl) :
    (AlbaBranchList.cons hd rest).outputQuasis = hd.outputQuasi :: rest.outputQuasis := rfl

/-- Collect all pre-Ackermann Stage 2 systems across an `AlbaBranchList`. -/
def AlbaBranchList.ackermannSystems {allowBlack : Bool} {ants : MetaConjIneq P N} :
    ∀ {pairs : List (HybridFormula P N × HybridFormula P N)},
      AlbaBranchList allowBlack ants pairs → List (System P N)
  | _, .nil => []
  | _, .cons hd tl => hd.trace.ackermannSystems ++ tl.ackermannSystems

@[simp, grind =]
theorem AlbaBranchList.ackermannSystems_nil {allowBlack : Bool} {ants : MetaConjIneq P N} :
    (AlbaBranchList.nil : AlbaBranchList allowBlack ants []).ackermannSystems = [] := rfl

@[simp, grind =]
theorem AlbaBranchList.ackermannSystems_cons {allowBlack : Bool} {ants : MetaConjIneq P N}
    {α β : HybridFormula P N} {tl : List (HybridFormula P N × HybridFormula P N)}
    (hd : AlbaBranch allowBlack ants α β) (rest : AlbaBranchList allowBlack ants tl) :
    (AlbaBranchList.cons hd rest).ackermannSystems =
      hd.trace.ackermannSystems ++ rest.ackermannSystems := rfl

/-- Complete execution of $\mathsf{ALBA}$ on an input quasi-inequality `q`, producing pure output
quasi-inequalities `outQuasis`. -/
structure AlbaExecution (allowBlack : Bool) (q : QuasiInequality P N)
    (outQuasis : List (QuasiInequality P N)) : Type (max u v) where
  /-- Stage 1 preprocessed quasi-inequality `q₁`. -/
  preprocessed : QuasiInequality P N
  /-- Stage 1 reduction `q ⟶* preprocessed`. -/
  stage1 : Stage1Reduces allowBlack q preprocessed
  /-- Every antecedent and consequent inequality in `preprocessed` uses $\le$. -/
  preprocessed_allLe : preprocessed.AllLe
  /-- Stage 2–3 execution branches for all consequents in `preprocessSplit preprocessed`. -/
  branches : AlbaBranchList allowBlack preprocessed.antecedents (preprocessSplit preprocessed)
  /-- Alignment of `outQuasis` with `branches.outputQuasis`. -/
  outQuasis_eq : outQuasis = branches.outputQuasis

/-- Execution of the exact Part I Section 6 algorithm $\mathsf{ALBA}$ without black-connective
distribution, residuation, or approximation rules (`allowBlack = false`). -/
abbrev PureAlbaExecution (q : QuasiInequality P N)
    (outQuasis : List (QuasiInequality P N)) : Type (max u v) :=
  AlbaExecution false q outQuasis

/-- All pre-Ackermann Stage 2 systems encountered across all branches of an `AlbaExecution`. -/
def AlbaExecution.ackermannSystems {allowBlack : Bool} {q : QuasiInequality P N}
    {outQuasis : List (QuasiInequality P N)}
    (exec : AlbaExecution allowBlack q outQuasis) : List (System P N) :=
  exec.branches.ackermannSystems

lemma AlbaExecution.ackermannSystems_def {allowBlack : Bool} {q : QuasiInequality P N}
    {outQuasis : List (QuasiInequality P N)}
    (exec : AlbaExecution allowBlack q outQuasis) :
    exec.ackermannSystems = exec.branches.ackermannSystems := rfl

/-- Every output quasi-inequality produced by an `AlbaExecution` is pure. -/
theorem AlbaExecution.isPure_of_mem_outQuasis {allowBlack : Bool} {q : QuasiInequality P N}
    {outQuasis : List (QuasiInequality P N)} (exec : AlbaExecution allowBlack q outQuasis) :
    ∀ q_out ∈ outQuasis, q_out.IsPure := by
  rw [exec.outQuasis_eq]
  generalize preprocessSplit exec.preprocessed = pairs, exec.branches = bs
  induction bs with
  | nil => intro _ h; cases h
  | cons hd tl ih =>
    intro q_out hmem
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact hd.isPure_outputQuasi
    · exact ih q_out htl

/-- First-order sentence $\mathsf{FO}(\mathsf{Quasi})$ formed as the conjunction of
`standardTranslationQuasi` over the pure output quasi-inequalities of $\mathsf{ALBA}$. -/
def albaOutputFO : List (QuasiInequality P N) → (birelLanguage P N).Sentence
  | [] => ⊤
  | q :: tl => standardTranslationQuasi q ⊓ albaOutputFO tl

lemma albaOutputFO_def (outQuasis : List (QuasiInequality P N)) :
    albaOutputFO outQuasis = match outQuasis with
      | [] => ⊤
      | q :: tl => standardTranslationQuasi q ⊓ albaOutputFO tl := by
  cases outQuasis <;> rfl

@[simp, grind =]
theorem albaOutputFO_nil :
    albaOutputFO ([] : List (QuasiInequality P N)) = ⊤ := rfl

@[simp, grind =]
theorem albaOutputFO_cons (q : QuasiInequality P N) (tl : List (QuasiInequality P N)) :
    albaOutputFO (q :: tl) = standardTranslationQuasi q ⊓ albaOutputFO tl := rfl

/-- Realization of `albaOutputFO outQuasis` in `toBirelStructure R R' V J` is equivalent to
realization of `standardTranslationQuasi q_out` for every `q_out ∈ outQuasis`. -/
theorem realize_albaOutputFO_iff (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (outQuasis : List (QuasiInequality P N)) :
    @Sentence.Realize (birelLanguage P N) X (toBirelStructure R R' V J)
        (albaOutputFO outQuasis) ↔
      ∀ q_out ∈ outQuasis,
        @Sentence.Realize (birelLanguage P N) X (toBirelStructure R R' V J)
          (standardTranslationQuasi q_out) := by
  let _ : (birelLanguage P N).Structure X := toBirelStructure R R' V J
  induction outQuasis with
  | nil => simp
  | cons q tl ih =>
    simp only [albaOutputFO_cons, Sentence.realize_inf, List.mem_cons, forall_eq_or_imp, ih]

end Stage2And3

end Papers.arxiv_2206_05509.ModalSubord
