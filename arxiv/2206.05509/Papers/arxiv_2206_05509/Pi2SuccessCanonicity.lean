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

public import Papers.arxiv_2206_05509.AlbaSuccess
public import Papers.arxiv_2206_05509.Canonicity
public import Papers.arxiv_2206_05509.Pi2Alba

/-!
# Canonicity of Restricted Inductive Quasi-Inequalities and $\mathsf{ALBA}^{\Pi_2}$

Formalizes the Part I Canonicity Corollary (Section 9) and Part II Sections 15–16 (Success of
$\mathsf{ALBA}^{\Pi_2}$ on inductive and restricted inductive $\Pi_2$-statements, Topological
Correctness of $\mathsf{ALBA}^{\Pi_2}$, Admissible Soundness, and Canonicity of restricted
inductive $\Pi_2$-statements) of Zhiguang Zhao, *Correspondence and Canonicity Theory of
Quasi-Inequalities and $\Pi_2$-Statements in Modal Subordination Algebras* (`arXiv:2206.05509v1`,
`Modal_Subord_Algebra.tex`, lines 1639–1667 and 2205–2406) under
standard Lean axioms:

- **Part I Canonicity Corollary (Section 9, lines 1641–1667)**:
  `restricted_inductive_quasi_isCanonical`,
  `restricted_inductive_quasi_preservedUnderCanonicalExtensions`,
  `restricted_inductive_any_quasi_isCanonical`,
  `admissiblyValidQuasi_iff_arbitrarilyValidQuasi_of_isRestrictedInductive`, and
  `restricted_inductive_quasi_admissible_fo_correspondent`.
- **Section 15.1 — Success of $\mathsf{ALBA}^{\Pi_2}$ on Inductive $\Pi_2$-Statements
  (lines 2207–2210)**:
  `pi2Alba_success_of_isInductive` and `pi2Alba_success_fo_correspondent_of_isInductive`.
- **Section 15.2 — Success of $\mathsf{ALBA}^{\Pi_2}$ on Restricted Inductive $\Pi_2$-Statements
  (lines 2211–2353)**:
  `pi2_firstHalf_stage1_restricted`, `Inequality.IsRestrictedSolvedOn`,
  `pi2_firstHalf_solvable_residuation`, `isSkeletonTree_subst_of_pos`,
  `isSkeletonTree_subst_of_neg`, `pi2_firstHalf_ackermann_step`, `pi2_firstHalf_ackermann_loop`,
  `pi2_firstHalf_success_restricted`, `pi2Alba_topologicallyCorrect_execution`,
  `pi2Alba_success_of_isRestrictedInductive`, and
  `pi2Alba_success_fo_correspondent_of_isRestrictedInductive`.
- **Section 16 — Admissible Soundness and Canonicity of Restricted Inductive $\Pi_2$-Statements
  (lines 2354–2406)**:
  `Pi2Statement.IsCanonical`, `satisfiesExistsAdm_iff_of_topologicallyCorrect_stage2Trace`,
  `satisfiesExistsAdm_iff_of_topologicallyCorrect_firstHalfExecution`,
  `admissiblyValidPi2_iff_of_topologicallyCorrect_pi2AlbaExecution`,
  `admissiblyValidPi2_iff_albaOutputFO_of_topologicallyCorrect`,
  `admissiblyValidPi2_iff_arbitrarilyValidPi2_of_topologicallyCorrect`,
  `isCanonical_of_topologicallyCorrect_pi2AlbaExecution`,
  `restricted_inductive_pi2_isCanonical`, `restricted_inductive_any_pi2_isCanonical`,
  and non-vacuity witness `isCanonical_transitivityPi2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_05509.ModalSubord

open FirstOrder FirstOrder.Language

universe u v w

/-! ## Part I Canonicity Corollary (Section 9) -/

section PartICanonicity

variable {P : Type u} {N : Type v}

/-- Part I Canonicity Theorem (Section 9, lines 1641–1667): every $(\Omega, \epsilon)$-restricted
inductive quasi-inequality over an infinite nominal supply is canonical at every universe `w`. -/
theorem restricted_inductive_quasi_isCanonical [Infinite N] {Ω : P → P → Prop} {ε : OrderType P}
    {q : QuasiInequality P N} (hq : q.IsRestrictedInductive Ω ε) : q.IsCanonical.{w} :=
  isCanonical_of_topologicallyCorrect_albaExecution (alba_topologicallyCorrect_execution hq)

/-- Algebraic preservation under canonical extensions for restricted inductive quasi-inequalities
(Section 9, lines 1651–1667). -/
theorem restricted_inductive_quasi_preservedUnderCanonicalExtensions [Infinite N]
    {Ω : P → P → Prop} {ε : OrderType P} {q : QuasiInequality P N}
    (hq : q.IsRestrictedInductive Ω ε) : q.PreservedUnderCanonicalExtensions.{w} :=
  (isCanonical_iff_preservedUnderCanonicalExtensions hq.2.1 hq.2.2.1 hq.2.2.2).mp
    (restricted_inductive_quasi_isCanonical hq)

/-- Existential Part I Canonicity Theorem: every restricted inductive quasi-inequality (for some
dependence order and order-type) is canonical at every universe `w`. -/
theorem restricted_inductive_any_quasi_isCanonical [Infinite N] {q : QuasiInequality P N}
    (hq : q.IsRestrictedInductiveAny) : q.IsCanonical.{w} :=
  let ⟨_, _, h⟩ := hq
  restricted_inductive_quasi_isCanonical h

/-- U-shaped frame-validity equivalence for restricted inductive quasi-inequalities: on any
birelational Stone space $(X, R, R')$, admissible validity and arbitrary validity coincide. -/
theorem admissiblyValidQuasi_iff_arbitrarilyValidQuasi_of_isRestrictedInductive [Infinite N]
    {X : Type w} [TopologicalSpace X] (R R' : SetRel X X) [IsBirelationalStoneSpace X R R']
    {Ω : P → P → Prop} {ε : OrderType P} {q : QuasiInequality P N}
    (hq : q.IsRestrictedInductive Ω ε) :
    AdmissiblyValidQuasi R R' q ↔ ArbitrarilyValidQuasi R R' q :=
  admissiblyValidQuasi_iff_arbitrarilyValidQuasi_of_topologicallyCorrect R R'
    (alba_topologicallyCorrect_execution hq)

/-- Admissible first-order correspondence for restricted inductive quasi-inequalities: there exists
a pure output list whose `albaOutputFO` sentence characterizes both admissible and arbitrary
validity on every birelational Stone space. -/
theorem restricted_inductive_quasi_admissible_fo_correspondent [Infinite N]
    {Ω : P → P → Prop} {ε : OrderType P} {q : QuasiInequality P N}
    (hq : q.IsRestrictedInductive Ω ε) :
    ∃ outQuasis : List (QuasiInequality P N),
      (∀ q_out ∈ outQuasis, q_out.IsPure) ∧
      ∀ {X : Type w} [TopologicalSpace X] (R R' : SetRel X X) [IsBirelationalStoneSpace X R R'],
        AdmissiblyValidQuasi R R' q ↔
          ∀ J : NominalValuation X N,
            @Sentence.Realize (birelLanguage P N) X
              (toBirelStructure R R' (fun _ ↦ ∅) J) (albaOutputFO outQuasis) :=
  let ⟨outQuasis, exec, htc⟩ := alba_topologicallyCorrect_execution hq
  ⟨outQuasis, exec.isPure_of_mem_outQuasis, fun R R' ↦
    admissiblyValidQuasi_iff_albaOutputFO_of_topologicallyCorrect R R' exec htc⟩

end PartICanonicity

/-! ## Section 15.1: Success of $\mathsf{ALBA}^{\Pi_2}$ on Inductive $\Pi_2$-Statements -/

section Pi2SuccessInductive

variable {P : Type u} {N : Type v}

/-- Success of $\mathsf{ALBA}^{\Pi_2}$ on $(\Omega, \epsilon_{\vec p})$-inductive
$\Pi_2$-statements (Section 15.1, lines 2207–2210): every inductive $\Pi_2$-statement admits a
complete `Pi2AlbaExecution` producing pure quasi-inequalities. -/
theorem pi2Alba_success_of_isInductive [Infinite N] {Ω : P → P → Prop} {ε_p : OrderType P}
    {stmt : Pi2Statement P N} (h : stmt.IsInductive Ω ε_p) :
    ∃ outQuasis : List (QuasiInequality P N), Nonempty (Pi2AlbaExecution stmt outQuasis) := by
  rcases Pi2Statement.isInductive_iff.mp h with ⟨_, _, midBody, ⟨fh⟩, hmid⟩
  rcases alba_success_of_isInductive (allowBlack := true) hmid (fun hc ↦ by cases hc) with
    ⟨outQuasis, ⟨sh⟩⟩
  exact ⟨outQuasis, ⟨⟨midBody, fh, sh⟩⟩⟩

/-- Existential form of Section 15.1 success for inductive $\Pi_2$-statements. -/
theorem pi2Alba_success_of_isInductiveAny [Infinite N] {stmt : Pi2Statement P N}
    (h : stmt.IsInductiveAny) :
    ∃ outQuasis : List (QuasiInequality P N), Nonempty (Pi2AlbaExecution stmt outQuasis) :=
  let ⟨_, _, hi⟩ := Pi2Statement.isInductiveAny_iff.mp h
  pi2Alba_success_of_isInductive hi

/-- First-order correspondence corollary for inductive $\Pi_2$-statements (Section 15.1 +
Section 14): every inductive $\Pi_2$-statement has an equivalent pure first-order correspondent
`albaOutputFO outQuasis` over arbitrary birelational frames. -/
theorem pi2Alba_success_fo_correspondent_of_isInductive [Infinite N] {Ω : P → P → Prop}
    {ε_p : OrderType P} {stmt : Pi2Statement P N} (h : stmt.IsInductive Ω ε_p) :
    ∃ outQuasis : List (QuasiInequality P N),
      (∀ q_out ∈ outQuasis, q_out.IsPure) ∧
      ∀ {X : Type w} (R R' : SetRel X X),
        ArbitrarilyValidPi2 R R' stmt ↔
          ∀ J : NominalValuation X N,
            @Sentence.Realize (birelLanguage P N) X
              (toBirelStructure R R' (fun _ ↦ ∅) J) (albaOutputFO outQuasis) :=
  let ⟨outQuasis, ⟨exec⟩⟩ := pi2Alba_success_of_isInductive h
  ⟨outQuasis, exec.isPure_of_mem_outQuasis, fun R R' ↦ pi2Alba_soundness_albaOutputFO R R' exec⟩

end Pi2SuccessInductive

/-! ## Section 15.2: Success of $\mathsf{ALBA}^{\Pi_2}$ on Restricted Inductive Statements -/

section Pi2SuccessRestricted

variable {P : Type u} {N : Type v}

/-! ### Lemma 1: First Half Stage 1 Preprocessing -/

/-- Lemma 1 (, Section 15.2, lines 2215–2221):
rewriting all subordination inequalities transforms any nominal-, black-, and dotted-free
$(\Omega, \epsilon_{\vec q})$-restricted first-round good $\exists$-statement into a black-free,
nominal-free, `AllLe`, topologically correct $(\Omega, \epsilon_{\vec q})$-restricted first-round
good $\exists$-statement. -/
theorem pi2_firstHalf_stage1_restricted {Ω : P → P → Prop} {ε_q : OrderType P}
    {es : ExistsStatement P N} (hgood : es.IsRestrictedFirstRoundGood Ω ε_q)
    (hnn : es.HasNoNominals) (hnb : es.HasNoBlack) (hnd : es.HasNoDotted) :
    ∃ es' : ExistsStatement P N,
      ExistsStage1Reduces es es' ∧ es'.qVars = es.qVars ∧ es'.AllLe ∧
      es'.HasNoBlack ∧ es'.HasNoNominals ∧
      es'.IsRestrictedFirstRoundGood Ω ε_q ∧
      (∀ ineq ∈ es'.body, ineq.IsTopologicallyCorrect) ∧
      es'.IsTopologicallyCorrect := by
  have hnn' := ExistsStatement.hasNoNominals_iff.mp hnn
  have hnb' := ExistsStatement.hasNoBlack_iff.mp hnb
  have hnd' := ExistsStatement.hasNoDotted_iff.mp hnd
  have htc : ∀ ineq ∈ es.body.map Inequality.rewriteSubord, ineq.IsTopologicallyCorrect := by
    intro ineq hi; rcases List.mem_map.mp hi with ⟨orig, ho, rfl⟩
    exact Inequality.isTopologicallyCorrect_rewriteSubord_iff.mpr
      ⟨isSyntacticallySigned_of_noNom_noBlack_noDotted (hnn' orig ho).1 (hnb' orig ho).1
          (hnd' orig ho).1 .pos,
        isSyntacticallySigned_of_noNom_noBlack_noDotted (hnn' orig ho).2 (hnb' orig ho).2
          (hnd' orig ho).2 .neg⟩
  refine ⟨⟨es.qVars, es.body.map Inequality.rewriteSubord⟩,
    existsStage1Reduces_rewriteSubord_all es, rfl, ?_, ?_, ?_,
    es.isRestrictedFirstRoundGood_rewriteSubord_map hgood, htc,
    ExistsStatement.isTopologicallyCorrect_iff.mpr fun ineq hi _ ↦ htc ineq hi⟩
  · rw [ExistsStatement.allLe_iff]; intro ineq hi
    rcases List.mem_map.mp hi with ⟨orig, _, rfl⟩
    cases orig with | mk _ rel _ => cases rel <;> rfl
  · rw [ExistsStatement.hasNoBlack_iff]; intro ineq hi
    rcases List.mem_map.mp hi with ⟨orig, ho, rfl⟩
    have h := hnb' orig ho; cases orig with | mk _ rel _ => cases rel <;> exact h
  · rw [ExistsStatement.hasNoNominals_iff]; intro ineq hi
    rcases List.mem_map.mp hi with ⟨orig, ho, rfl⟩
    have h := hnn' orig ho; cases orig with | mk _ rel _ => cases rel <;> exact h

/-! ### Lemma 2: Residuation on Restricted Solvable Inequalities -/

/-- A First Half ordering inequality is $(\Omega, \epsilon_{\vec q})$-restricted solved on `qSet`
if it has the form $\kappa \le q$ with $q \in \mathrm{qSet}$, $\epsilon_{\vec q}(q) = +$,
$-\kappa$ $\epsilon_{\vec q}^\partial$-uniform on `qSet`, $+\kappa$ a Skeleton tree, and all
variables of $\kappa$ $<_\Omega$-below $q$; or symmetrically $q \le \kappa$ with
$\epsilon_{\vec q}(q) = -$. -/
@[expose] def Inequality.IsRestrictedSolvedOn (qSet : Set P) (Ω : P → P → Prop)
    (ε_q : OrderType P) (ineq : Inequality P N) : Prop :=
  ineq.rel = .le ∧
    ((∃ κ q, ineq = .leIneq κ (.var q) ∧ q ∈ qSet ∧ ε_q q = .pos ∧
        IsEpsUniformOn qSet ε_q.dual .neg κ ∧ IsSkeletonTree .pos κ ∧
        ∀ r ∈ κ.propVars, Ω r q) ∨
      (∃ q κ, ineq = .leIneq (.var q) κ ∧ q ∈ qSet ∧ ε_q q = .neg ∧
        IsEpsUniformOn qSet ε_q.dual .pos κ ∧ IsSkeletonTree .neg κ ∧
        ∀ r ∈ κ.propVars, Ω r q))

lemma Inequality.isRestrictedSolvedOn_def (qSet : Set P) (Ω : P → P → Prop) (ε_q : OrderType P)
    (ineq : Inequality P N) :
    ineq.IsRestrictedSolvedOn qSet Ω ε_q =
      (ineq.rel = .le ∧
        ((∃ κ q, ineq = .leIneq κ (.var q) ∧ q ∈ qSet ∧ ε_q q = .pos ∧
            IsEpsUniformOn qSet ε_q.dual .neg κ ∧ IsSkeletonTree .pos κ ∧
            ∀ r ∈ κ.propVars, Ω r q) ∨
          (∃ q κ, ineq = .leIneq (.var q) κ ∧ q ∈ qSet ∧ ε_q q = .neg ∧
            IsEpsUniformOn qSet ε_q.dual .pos κ ∧ IsSkeletonTree .neg κ ∧
            ∀ r ∈ κ.propVars, Ω r q))) := rfl

theorem Inequality.isRestrictedSolvedOn_iff {qSet : Set P} {Ω : P → P → Prop} {ε_q : OrderType P}
    {ineq : Inequality P N} :
    ineq.IsRestrictedSolvedOn qSet Ω ε_q ↔
      ineq.rel = .le ∧
        ((∃ κ q, ineq = .leIneq κ (.var q) ∧ q ∈ qSet ∧ ε_q q = .pos ∧
            IsEpsUniformOn qSet ε_q.dual .neg κ ∧ IsSkeletonTree .pos κ ∧
            ∀ r ∈ κ.propVars, Ω r q) ∨
          (∃ q κ, ineq = .leIneq (.var q) κ ∧ q ∈ qSet ∧ ε_q q = .neg ∧
            IsEpsUniformOn qSet ε_q.dual .pos κ ∧ IsSkeletonTree .neg κ ∧
            ∀ r ∈ κ.propVars, Ω r q)) := Iff.rfl

private abbrev pi2SolvIneq (s : Polarity) (φ ψ : HybridFormula P N) : Inequality P N :=
  match s with | .pos => .leIneq φ ψ | .neg => .leIneq ψ φ

private def pi2TraceCast {es₁ es₂ es₁' es₂' : ExistsStatement P N}
    (h₁ : es₁ = es₁') (h₂ : es₂ = es₂') (t : ExistsStage2Trace es₁ es₂) :
    ExistsStage2Trace es₁' es₂' := h₁ ▸ h₂ ▸ t

private lemma ackermannSystems_pi2TraceCast {es₁ es₂ es₁' es₂' : ExistsStatement P N}
    (h₁ : es₁ = es₁') (h₂ : es₂ = es₂') (t : ExistsStage2Trace es₁ es₂) :
    (pi2TraceCast h₁ h₂ t).ackermannSystems = t.ackermannSystems := by
  subst h₁; subst h₂; rfl

private lemma pi2TraceReflOne (qVars : List P) (L₁ L₂ : System P N) (e : Inequality P N) :
    ∃ t : ExistsStage2Trace ⟨qVars, L₁ ++ e :: L₂⟩ ⟨qVars, L₁ ++ [e] ++ L₂⟩,
      t.ackermannSystems = [] :=
  ⟨pi2TraceCast rfl (by simp) (.refl _), by simp [ackermannSystems_pi2TraceCast]⟩

private lemma pi2TracePair {qVars : List P} {L₁ L₂ out₁ out₂ : System P N}
    {e₁ e₂ : Inequality P N}
    (t₁ : ExistsStage2Trace ⟨qVars, L₁ ++ e₁ :: e₂ :: L₂⟩ ⟨qVars, L₁ ++ out₁ ++ e₂ :: L₂⟩)
    (t₂ : ExistsStage2Trace ⟨qVars, (L₁ ++ out₁) ++ e₂ :: L₂⟩ ⟨qVars, (L₁ ++ out₁) ++ out₂ ++ L₂⟩)
    (ha₁ : t₁.ackermannSystems = []) (ha₂ : t₂.ackermannSystems = []) :
    ∃ t : ExistsStage2Trace ⟨qVars, L₁ ++ e₁ :: e₂ :: L₂⟩ ⟨qVars, L₁ ++ (out₁ ++ out₂) ++ L₂⟩,
      t.ackermannSystems = [] :=
  ⟨t₁.trans (pi2TraceCast rfl (by simp [List.append_assoc]) t₂), by
    simp [ackermannSystems_pi2TraceCast, ha₁, ha₂]⟩

private abbrev Pi2SolvableGoal (qVars : List P) (qSet : Set P) (Ω : P → P → Prop)
    (ε_q : OrderType P) (s : Polarity) (φ ψ : HybridFormula P N) (L₁ L₂ : System P N) : Prop :=
  ∃ out : System P N,
    ∃ t : ExistsStage2Trace ⟨qVars, L₁ ++ pi2SolvIneq s φ ψ :: L₂⟩ ⟨qVars, L₁ ++ out ++ L₂⟩,
      t.ackermannSystems = [] ∧
      (∀ e ∈ out, e.rel = .le ∧
        (e.IsRestrictedReceivingOn qSet ε_q ∨ e.IsRestrictedSolvedOn qSet Ω ε_q)) ∧
      ((pi2SolvIneq s φ ψ).HasNoNominals → ∀ e ∈ out, e.HasNoNominals) ∧
      ((pi2SolvIneq s φ ψ).IsTopologicallyCorrect → ∀ e ∈ out, e.IsTopologicallyCorrect)

private lemma pi2_unif_nc {qSet : Set P} {ε_q : OrderType P} {s : Polarity}
    {χ : HybridFormula P N} (h : ¬ HasCriticalBranchOn qSet ε_q s χ) :
    IsEpsUniformOn qSet ε_q.dual s χ := isEpsUniformOn_dual_iff_not_hasCriticalBranchOn.mpr h

private lemma hasNoNominals_of_residuationRule {ineq ineq' : Inequality P N}
    (hr : ResiduationRule ineq ineq') (hnn : ineq.HasNoNominals) : ineq'.HasNoNominals := by
  cases hr with
  | diaRes _ _ | boxRes _ _ | dotDiaRes _ _ | dotBoxRes _ _ => exact ⟨hnn.1, hnn.2⟩
  | negResLeft _ _ | negResRight _ _ | negResContrapos _ _ => exact ⟨hnn.2, hnn.1⟩
  | andRes1 _ _ _ => exact ⟨hnn.1.1, hnn.1.2, hnn.2⟩
  | andRes2 _ _ _ => exact ⟨hnn.1.2, hnn.1.1, hnn.2⟩
  | orRes1 _ _ _ | impRes1 _ _ _ => exact ⟨⟨hnn.1, hnn.2.1⟩, hnn.2.2⟩
  | orRes2 _ _ _ => exact ⟨⟨hnn.1, hnn.2.2⟩, hnn.2.1⟩
  | impRes2 _ _ _ => exact ⟨hnn.2.1, hnn.1, hnn.2.2⟩

private lemma hasNoNominals_of_splitIneq {ineq ineq₁ ineq₂ : Inequality P N}
    (hs : SplitIneq ineq ineq₁ ineq₂) (hnn : ineq.HasNoNominals) :
    ineq₁.HasNoNominals ∧ ineq₂.HasNoNominals := by
  cases hs with
  | rightAnd _ _ _ _ => exact ⟨⟨hnn.1, hnn.2.1⟩, ⟨hnn.1, hnn.2.2⟩⟩
  | leftOr _ _ _ _ => exact ⟨⟨hnn.1.1, hnn.2⟩, ⟨hnn.1.2, hnn.2⟩⟩

private lemma pi2_solv_step_res {qVars : List P} {qSet : Set P} {Ω : P → P → Prop}
    {ε_q : OrderType P} (L₁ L₂ : System P N) {s s' : Polarity} {φ ψ φ' ψ' : HybridFormula P N}
    (hrec : Pi2SolvableGoal qVars qSet Ω ε_q s' φ' ψ' L₁ L₂)
    (hr : ResiduationRule (pi2SolvIneq s φ ψ) (pi2SolvIneq s' φ' ψ')) :
    Pi2SolvableGoal qVars qSet Ω ε_q s φ ψ L₁ L₂ :=
  let ⟨out, t, ha, hout, hnn, htc⟩ := hrec
  ⟨out, .nonAck (.residuation qVars L₁ L₂ hr) t, by simp [ha], hout,
    fun h ↦ hnn (hasNoNominals_of_residuationRule hr h),
    fun h ↦ htc (isTopologicallyCorrect_of_residuationRule hr h)⟩

private lemma pi2_solv_split_combine {qVars : List P} {qSet : Set P} {Ω : P → P → Prop}
    {ε_q : OrderType P} (L₁ L₂ : System P N) {s : Polarity} {φ ψ θ η : HybridFormula P N}
    (hs : SplitIneq (pi2SolvIneq s φ ψ) (pi2SolvIneq s φ θ) (pi2SolvIneq s φ η))
    (h₁ : Pi2SolvableGoal qVars qSet Ω ε_q s φ θ L₁ (pi2SolvIneq s φ η :: L₂))
    (h₂ : ∀ M₁, Pi2SolvableGoal qVars qSet Ω ε_q s φ η M₁ L₂) :
    Pi2SolvableGoal qVars qSet Ω ε_q s φ ψ L₁ L₂ :=
  have hrel : (pi2SolvIneq s φ ψ).rel = .le := by cases s <;> rfl
  let ⟨out₁, t₁, ha₁, ho₁, hnn₁, htc₁⟩ := h₁
  let ⟨out₂, t₂, ha₂, ho₂, hnn₂, htc₂⟩ := h₂ (L₁ ++ out₁)
  let ⟨t12, ha12⟩ := pi2TracePair t₁ t₂ ha₁ ha₂
  ⟨out₁ ++ out₂, .nonAck (.split qVars L₁ L₂ hrel hs) t12, by simp [ha12],
    fun e he ↦ (List.mem_append.mp he).elim (ho₁ e) (ho₂ e),
    fun h e he ↦
      have hsp := hasNoNominals_of_splitIneq hs h
      (List.mem_append.mp he).elim (hnn₁ hsp.1 e) (hnn₂ hsp.2 e),
    fun h e he ↦
      have hsp := isTopologicallyCorrect_of_splitIneq hs h
      (List.mem_append.mp he).elim (htc₁ hsp.1 e) (htc₂ hsp.2 e)⟩

private lemma pi2_solv_branch_or_rec {qVars : List P} {qSet : Set P} {Ω : P → P → Prop}
    {ε_q : OrderType P} (M₁ M₂ : System P N) {s : Polarity} {φ χ : HybridFormula P N}
    (hunif : IsEpsUniformOn qSet ε_q.dual s.flip φ)
    (hskφ : IsSkeletonTree s φ) (hncχ : NonCriticalIsSkeleton qSet ε_q s χ)
    (hcrit_case : HasCriticalBranchOn qSet ε_q s χ →
      Pi2SolvableGoal qVars qSet Ω ε_q s φ χ M₁ M₂) :
    Pi2SolvableGoal qVars qSet Ω ε_q s φ χ M₁ M₂ := by
  by_cases hc : HasCriticalBranchOn qSet ε_q s χ
  · exact hcrit_case hc
  · let e := pi2SolvIneq s φ χ
    let ⟨t, ht⟩ := pi2TraceReflOne qVars M₁ M₂ e
    have hskχ : IsSkeletonTree s.flip χ :=
      (nonCriticalIsSkeleton_of_not_hasCriticalBranchOn hc).mp hncχ
    refine ⟨[e], t, ht, fun _ he ↦ List.mem_singleton.mp he ▸ ?_,
      fun h _ he ↦ List.mem_singleton.mp he ▸ h, fun h _ he ↦ List.mem_singleton.mp he ▸ h⟩
    cases s with
    | pos =>
      exact ⟨rfl, .inl (Inequality.isRestrictedReceivingOn_iff.mpr
        ⟨⟨hunif, pi2_unif_nc hc⟩, hskφ, hskχ⟩)⟩
    | neg =>
      exact ⟨rfl, .inl (Inequality.isRestrictedReceivingOn_iff.mpr
        ⟨⟨pi2_unif_nc hc, hunif⟩, hskχ, hskφ⟩)⟩

private lemma pi2_solvable_aux {qVars : List P} {qSet : Set P} {Ω : P → P → Prop}
    {ε_q : OrderType P} :
    ∀ (ψ : HybridFormula P N) (s : Polarity) (φ : HybridFormula P N) (L₁ L₂ : System P N),
      ψ.HasNoBlack → IsEpsUniformOn qSet ε_q.dual s.flip φ →
      HasCriticalBranchOn qSet ε_q s ψ → IsPIATreeOn qSet Ω ε_q s ψ →
      (∀ q, IsEpsCriticalOcc qSet ε_q s q ψ → ∀ r ∈ φ.propVars, Ω r q) →
      IsSkeletonTree s φ → NonCriticalIsSkeleton qSet ε_q s ψ →
      Pi2SolvableGoal qVars qSet Ω ε_q s φ ψ L₁ L₂
  | .var q, s, φ, L₁, L₂, _, hunif, hcrit, _, hord, hskφ, _ => by
    let e := pi2SolvIneq s φ (.var q)
    let ⟨t, ht⟩ := pi2TraceReflOne qVars L₁ L₂ e
    simp only [hasCriticalBranchOn_var] at hcrit
    have ho : ∀ r ∈ φ.propVars, Ω r q := hord q ⟨hcrit.1, by simp [hcrit.2]⟩
    refine ⟨[e], t, ht, fun _ he ↦ List.mem_singleton.mp he ▸ ?_,
      fun h _ he ↦ List.mem_singleton.mp he ▸ h, fun h _ he ↦ List.mem_singleton.mp he ▸ h⟩
    cases s with
    | pos => exact ⟨rfl, .inr ⟨rfl, .inl ⟨φ, q, rfl, hcrit.1, hcrit.2.symm, hunif, hskφ, ho⟩⟩⟩
    | neg => exact ⟨rfl, .inr ⟨rfl, .inr ⟨q, φ, rfl, hcrit.1, hcrit.2.symm, hunif, hskφ, ho⟩⟩⟩
  | .nom _, _, _, _, _, _, _, hc, _, _, _, _ | .bot, _, _, _, _, _, _, hc, _, _, _, _
  | .top, _, _, _, _, _, _, hc, _, _, _, _ => by simp at hc
  | .blackBox _, _, _, _, _, hnb, _, _, _, _, _, _
  | .blackDia _, _, _, _, _, hnb, _, _, _, _, _, _
  | .blackDotBox _, _, _, _, _, hnb, _, _, _, _, _, _
  | .blackDotDia _, _, _, _, _, hnb, _, _, _, _, _, _ => False.elim hnb
  | .imp _ _, .neg, _, _, _, _, _, hc, hp, _, _, _ => by
    simp only [hasCriticalBranchOn_imp] at hc; exact False.elim (hc.elim hp.1 hp.2)
  | .box _, .neg, _, _, _, _, _, hc, hp, _, _, _
  | .dotBox _, .neg, _, _, _, _, _, hc, hp, _, _, _
  | .dia _, .pos, _, _, _, _, _, hc, hp, _, _, _
  | .dotDia _, .pos, _, _, _, _, _, hc, hp, _, _, _ => False.elim (hp hc)
  | .neg θ, s, φ, L₁, L₂, hnb, hu, hc, hp, ho, hskφ, hncψ =>
    pi2_solv_step_res L₁ L₂ (pi2_solvable_aux θ s.flip (.neg φ) L₁ L₂ hnb
      (by cases s with
        | pos => exact fun q hq t h ↦ hu q hq t ((HybridFormula.occursInSigned_neg ..).mp h)
        | neg => exact fun q hq t h ↦ hu q hq t ((HybridFormula.occursInSigned_neg ..).mp h))
      (by simpa using hc) hp
      (fun q ⟨hq, h⟩ ↦ ho q ⟨hq, (HybridFormula.occursInSigned_neg ..).mpr h⟩)
      ⟨by cases s with | pos => exact .inr trivial | neg => exact .inr trivial,
        by rw [Polarity.flip_flip]; exact hskφ⟩
      ((nonCriticalIsSkeleton_neg qSet ε_q s θ).mp hncψ))
      (by cases s with | pos => exact .negResRight φ θ | neg => exact .negResLeft θ φ)
  | .and θ η, .pos, φ, L₁, L₂, hnb, hu, _, hp, ho, hskφ, hncψ => by
    have ⟨hnc₁, hnc₂⟩ := (nonCriticalIsSkeleton_and qSet ε_q .pos θ η).mp hncψ
    exact pi2_solv_split_combine L₁ L₂ (.rightAnd φ θ η .le)
      (pi2_solv_branch_or_rec L₁ _ hu hskφ hnc₁ fun hc ↦ pi2_solvable_aux θ .pos φ L₁ _ hnb.1 hu hc
        hp.1 (fun q ⟨hq, h⟩ ↦ ho q ⟨hq, .inl h⟩) hskφ hnc₁)
      (fun M₁ ↦ pi2_solv_branch_or_rec M₁ L₂ hu hskφ hnc₂ fun hc ↦ pi2_solvable_aux η .pos φ M₁ L₂
        hnb.2 hu hc hp.2 (fun q ⟨hq, h⟩ ↦ ho q ⟨hq, .inr h⟩) hskφ hnc₂)
  | .and θ η, .neg, φ, L₁, L₂, hnb, hu, hc, hp, ho, hskφ, hncψ => by
    have ⟨hnc₁, hnc₂⟩ := (nonCriticalIsSkeleton_and qSet ε_q .neg θ η).mp hncψ
    simp only [hasCriticalBranchOn_and] at hc
    rcases hp with ⟨hnc, hp₁, hΩ⟩ | ⟨hnc, hp₂, hΩ⟩
    · have hskη : IsSkeletonTree .pos η :=
        (nonCriticalIsSkeleton_of_not_hasCriticalBranchOn hnc).mp hnc₂
      exact pi2_solv_step_res L₁ L₂ (pi2_solvable_aux θ .neg (.imp η φ) L₁ L₂ hnb.1
        (fun q hq t h ↦ h.elim (pi2_unif_nc hnc q hq t) (hu q hq t)) (hc.resolve_right hnc) hp₁
        (fun q c r h ↦ (HybridFormula.mem_propVars_iff.mp h).elim (hΩ q c r)
          (ho q ⟨c.1, .inl c.2⟩ r))
        ⟨.inr trivial, hskη, hskφ⟩ hnc₁) (.andRes1 θ η φ)
    · have hskθ : IsSkeletonTree .pos θ :=
        (nonCriticalIsSkeleton_of_not_hasCriticalBranchOn hnc).mp hnc₁
      exact pi2_solv_step_res L₁ L₂ (pi2_solvable_aux η .neg (.imp θ φ) L₁ L₂ hnb.2
        (fun q hq t h ↦ h.elim (pi2_unif_nc hnc q hq t) (hu q hq t)) (hc.resolve_left hnc) hp₂
        (fun q c r h ↦ (HybridFormula.mem_propVars_iff.mp h).elim (hΩ q c r)
          (ho q ⟨c.1, .inr c.2⟩ r))
        ⟨.inr trivial, hskθ, hskφ⟩ hnc₂) (.andRes2 θ η φ)
  | .or θ η, .neg, φ, L₁, L₂, hnb, hu, _, hp, ho, hskφ, hncψ => by
    have ⟨hnc₁, hnc₂⟩ := (nonCriticalIsSkeleton_or qSet ε_q .neg θ η).mp hncψ
    exact pi2_solv_split_combine L₁ L₂ (.leftOr θ η φ .le)
      (pi2_solv_branch_or_rec L₁ _ hu hskφ hnc₁ fun hc ↦ pi2_solvable_aux θ .neg φ L₁ _ hnb.1 hu hc
        hp.1 (fun q ⟨hq, h⟩ ↦ ho q ⟨hq, .inl h⟩) hskφ hnc₁)
      (fun M₁ ↦ pi2_solv_branch_or_rec M₁ L₂ hu hskφ hnc₂ fun hc ↦ pi2_solvable_aux η .neg φ M₁ L₂
        hnb.2 hu hc hp.2 (fun q ⟨hq, h⟩ ↦ ho q ⟨hq, .inr h⟩) hskφ hnc₂)
  | .or θ η, .pos, φ, L₁, L₂, hnb, hu, hc, hp, ho, hskφ, hncψ => by
    have ⟨hnc₁, hnc₂⟩ := (nonCriticalIsSkeleton_or qSet ε_q .pos θ η).mp hncψ
    simp only [hasCriticalBranchOn_or] at hc
    rcases hp with ⟨hnc, hp₁, hΩ⟩ | ⟨hnc, hp₂, hΩ⟩
    · have hskη : IsSkeletonTree .neg η :=
        (nonCriticalIsSkeleton_of_not_hasCriticalBranchOn hnc).mp hnc₂
      exact pi2_solv_step_res L₁ L₂ (pi2_solvable_aux θ .pos (.and φ (.neg η)) L₁ L₂ hnb.1
        (fun q hq t h ↦ h.elim (hu q hq t) fun h ↦
          pi2_unif_nc hnc q hq t ((HybridFormula.occursInSigned_neg ..).mp h))
        (hc.resolve_right hnc) hp₁ (fun q c r h ↦ (HybridFormula.mem_propVars_iff.mp h).elim
          (ho q ⟨c.1, .inl c.2⟩ r) (hΩ q c r))
        ⟨.inr trivial, hskφ, .inr trivial, hskη⟩ hnc₁) (.orRes2 φ θ η)
    · have hskθ : IsSkeletonTree .neg θ :=
        (nonCriticalIsSkeleton_of_not_hasCriticalBranchOn hnc).mp hnc₁
      exact pi2_solv_step_res L₁ L₂ (pi2_solvable_aux η .pos (.and φ (.neg θ)) L₁ L₂ hnb.2
        (fun q hq t h ↦ h.elim (hu q hq t) fun h ↦
          pi2_unif_nc hnc q hq t ((HybridFormula.occursInSigned_neg ..).mp h))
        (hc.resolve_left hnc) hp₂ (fun q c r h ↦ (HybridFormula.mem_propVars_iff.mp h).elim
          (ho q ⟨c.1, .inr c.2⟩ r) (hΩ q c r))
        ⟨.inr trivial, hskφ, .inr trivial, hskθ⟩ hnc₂) (.orRes1 φ θ η)
  | .imp θ η, .pos, φ, L₁, L₂, hnb, hu, hc, hp, ho, hskφ, hncψ => by
    have ⟨hnc₁, hnc₂⟩ := (nonCriticalIsSkeleton_imp_pos qSet ε_q θ η).mp hncψ
    simp only [hasCriticalBranchOn_imp] at hc
    rcases hp with ⟨hnc, hp₁, hΩ⟩ | ⟨hnc, hp₂, hΩ⟩
    · have hskη : IsSkeletonTree .neg η :=
        (nonCriticalIsSkeleton_of_not_hasCriticalBranchOn hnc).mp hnc₂
      exact pi2_solv_step_res L₁ L₂ (pi2_solvable_aux θ .neg (.imp φ η) L₁ L₂ hnb.1
        (fun q hq t h ↦ h.elim (hu q hq t) (pi2_unif_nc hnc q hq t)) (hc.resolve_right hnc) hp₁
        (fun q c r h ↦ (HybridFormula.mem_propVars_iff.mp h).elim (ho q ⟨c.1, .inl c.2⟩ r)
          (hΩ q c r))
        ⟨.inr trivial, hskφ, hskη⟩ hnc₁) (.impRes2 φ θ η)
    · have hskθ : IsSkeletonTree .pos θ :=
        (nonCriticalIsSkeleton_of_not_hasCriticalBranchOn hnc).mp hnc₁
      exact pi2_solv_step_res L₁ L₂ (pi2_solvable_aux η .pos (.and φ θ) L₁ L₂ hnb.2
        (fun q hq t h ↦ h.elim (hu q hq t) (pi2_unif_nc hnc q hq t)) (hc.resolve_left hnc) hp₂
        (fun q c r h ↦ (HybridFormula.mem_propVars_iff.mp h).elim (ho q ⟨c.1, .inr c.2⟩ r)
          (hΩ q c r))
        ⟨.inr trivial, hskφ, hskθ⟩ hnc₂) (.impRes1 φ θ η)
  | .box θ, .pos, φ, L₁, L₂, hnb, hu, hc, hp, ho, hskφ, hncψ =>
    pi2_solv_step_res L₁ L₂ (pi2_solvable_aux θ .pos (.blackDia φ) L₁ L₂ hnb hu hc hp ho
      ⟨.inr trivial, hskφ⟩ ((nonCriticalIsSkeleton_box_pos qSet ε_q θ).mp hncψ)) (.boxRes φ θ)
  | .dotBox θ, .pos, φ, L₁, L₂, hnb, hu, hc, hp, ho, hskφ, hncψ =>
    pi2_solv_step_res L₁ L₂ (pi2_solvable_aux θ .pos (.blackDotDia φ) L₁ L₂ hnb hu hc hp ho
      ⟨.inr trivial, hskφ⟩ ((nonCriticalIsSkeleton_dotBox_pos qSet ε_q θ).mp hncψ)) (.dotBoxRes φ θ)
  | .dia θ, .neg, φ, L₁, L₂, hnb, hu, hc, hp, ho, hskφ, hncψ =>
    pi2_solv_step_res L₁ L₂ (pi2_solvable_aux θ .neg (.blackBox φ) L₁ L₂ hnb hu hc hp ho
      ⟨.inr trivial, hskφ⟩ ((nonCriticalIsSkeleton_dia_neg qSet ε_q θ).mp hncψ)) (.diaRes θ φ)
  | .dotDia θ, .neg, φ, L₁, L₂, hnb, hu, hc, hp, ho, hskφ, hncψ =>
    pi2_solv_step_res L₁ L₂ (pi2_solvable_aux θ .neg (.blackDotBox φ) L₁ L₂ hnb hu hc hp ho
      ⟨.inr trivial, hskφ⟩ ((nonCriticalIsSkeleton_dotDia_neg qSet ε_q θ).mp hncψ))
      (.dotDiaRes θ φ)

/-- Lemma 2 (Section 15.2, lines 2225–2298): every black-free
$(\Omega, \epsilon_{\vec q})$-restricted solvable ordering inequality reduces via non-Ackermann
First Half Stage 2 steps (splitting and standard residuation) to a meta-conjunction of restricted
receiving and restricted solved inequalities, preserving nominal-freeness and syntactic
topological correctness. -/
theorem pi2_firstHalf_solvable_residuation {qVars : List P} {qSet : Set P} {Ω : P → P → Prop}
    {ε_q : OrderType P} (L₁ L₂ : System P N) {ineq : Inequality P N} (hrel : ineq.rel = .le)
    (hnb : ineq.HasNoBlack) (hsolv : ineq.IsRestrictedSolvableOn qSet Ω ε_q) :
    ∃ out : System P N,
      ∃ t : ExistsStage2Trace ⟨qVars, L₁ ++ ineq :: L₂⟩ ⟨qVars, L₁ ++ out ++ L₂⟩,
        t.ackermannSystems = [] ∧
        (∀ e ∈ out, e.rel = .le ∧
          (e.IsRestrictedReceivingOn qSet ε_q ∨ e.IsRestrictedSolvedOn qSet Ω ε_q)) ∧
        (ineq.HasNoNominals → ∀ e ∈ out, e.HasNoNominals) ∧
        (ineq.IsTopologicallyCorrect → ∀ e ∈ out, e.IsTopologicallyCorrect) := by
  rcases ineq with ⟨lhs, rel, rhs⟩; dsimp only at hrel; subst hrel
  rw [Inequality.isRestrictedSolvableOn_iff, Inequality.isRestrictedSolvableLeftOn_iff,
    Inequality.isRestrictedSolvableRightOn_iff] at hsolv
  rcases hsolv with ⟨⟨hu, hc, hp, ho⟩, hncL, hncR⟩ | ⟨⟨hu, hc, hp, ho⟩, hncL, hncR⟩
  · have hskR : IsSkeletonTree .neg rhs :=
      (nonCriticalIsSkeleton_of_not_hasCriticalBranchOn
        (isEpsUniformOn_dual_iff_not_hasCriticalBranchOn.mp hu)).mp hncR
    exact pi2_solvable_aux lhs .neg rhs L₁ L₂ hnb.1 hu hc hp ho hskR hncL
  · have hskL : IsSkeletonTree .pos lhs :=
      (nonCriticalIsSkeleton_of_not_hasCriticalBranchOn
        (isEpsUniformOn_dual_iff_not_hasCriticalBranchOn.mp hu)).mp hncL
    exact pi2_solvable_aux rhs .pos lhs L₁ L₂ hnb.2 hu hc hp ho hskL hncR

/-! ### Lemma 3: Skeleton Preservation under Substitution and First-Half Ackermann Loop -/

private lemma isSkeletonTree_subst_aux {s : Polarity} {q : P} {φ η : HybridFormula P N}
    (hφ : IsSkeletonTree s φ) :
    (φ.IsPositiveIn q → IsSkeletonTree s η → IsSkeletonTree s (φ.subst q η)) ∧
      (φ.IsNegativeIn q → IsSkeletonTree s.flip η → IsSkeletonTree s (φ.subst q η)) := by
  classical
  induction φ generalizing s with
  | var r =>
    refine ⟨fun _ hη ↦ ?_, fun hneg _ ↦ ?_⟩
    · by_cases hr : r = q
      · subst hr; simpa using hη
      · rw [HybridFormula.subst_var_ne hr]; trivial
    · have hne : r ≠ q := fun hr ↦ hneg (by simp [hr])
      rw [HybridFormula.subst_var_ne hne]; trivial
  | nom _ | bot | top => exact ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩
  | neg ψ ih =>
    have ⟨h₁, h₂⟩ := ih hφ.2
    exact ⟨fun hp hη ↦ ⟨hφ.1, h₂ hp (by simpa using hη)⟩, fun hn hη ↦ ⟨hφ.1, h₁ hn hη⟩⟩
  | and ψ χ ih₁ ih₂ | or ψ χ ih₁ ih₂ =>
    have ⟨h₁p, h₁n⟩ := ih₁ hφ.2.1; have ⟨h₂p, h₂n⟩ := ih₂ hφ.2.2
    exact ⟨fun hp hη ↦ ⟨hφ.1, h₁p (fun h ↦ hp (.inl h)) hη, h₂p (fun h ↦ hp (.inr h)) hη⟩,
      fun hn hη ↦ ⟨hφ.1, h₁n (fun h ↦ hn (.inl h)) hη, h₂n (fun h ↦ hn (.inr h)) hη⟩⟩
  | imp ψ χ ih₁ ih₂ =>
    have ⟨h₁p, h₁n⟩ := ih₁ hφ.2.1; have ⟨h₂p, h₂n⟩ := ih₂ hφ.2.2
    exact ⟨fun hp hη ↦ ⟨hφ.1, h₁n (fun h ↦ hp (.inl h)) (by simpa using hη),
        h₂p (fun h ↦ hp (.inr h)) hη⟩,
      fun hn hη ↦ ⟨hφ.1, h₁p (fun h ↦ hn (.inl h)) hη, h₂n (fun h ↦ hn (.inr h)) hη⟩⟩
  | box ψ ih | dia ψ ih | dotDia ψ ih | dotBox ψ ih | blackBox ψ ih | blackDia ψ ih
  | blackDotBox ψ ih | blackDotDia ψ ih =>
    have ⟨h₁, h₂⟩ := ih hφ.2
    exact ⟨fun hp hη ↦ ⟨hφ.1, h₁ hp hη⟩, fun hn hη ↦ ⟨hφ.1, h₂ hn hη⟩⟩

/-- Substituting a Skeleton tree `η` of sign `s` for positive occurrences of `q` in a Skeleton tree
`s φ` yields a Skeleton tree `s (φ.subst q η)`. -/
theorem isSkeletonTree_subst_of_pos {s : Polarity} {q : P} {φ η : HybridFormula P N}
    (hφ : IsSkeletonTree s φ) (hp : φ.IsPositiveIn q) (hη : IsSkeletonTree s η) :
    IsSkeletonTree s (φ.subst q η) := (isSkeletonTree_subst_aux hφ).1 hp hη

/-- Substituting a Skeleton tree `η` of sign `s.flip` for negative occurrences of `q` in a Skeleton
tree `s φ` yields a Skeleton tree `s (φ.subst q η)`. -/
theorem isSkeletonTree_subst_of_neg {s : Polarity} {q : P} {φ η : HybridFormula P N}
    (hφ : IsSkeletonTree s φ) (hn : φ.IsNegativeIn q) (hη : IsSkeletonTree s.flip η) :
    IsSkeletonTree s (φ.subst q η) := (isSkeletonTree_subst_aux hφ).2 hn hη

private lemma isSkeletonTree_pos_disjList {κs : List (HybridFormula P N)}
    (h : ∀ κ ∈ κs, IsSkeletonTree .pos κ) : IsSkeletonTree .pos (HybridFormula.disjList κs) :=
  match κs with
  | [] => trivial
  | [κ] => h κ (by simp)
  | κ₁ :: κ₂ :: tl =>
    ⟨.inl trivial, h κ₁ (by simp), isSkeletonTree_pos_disjList fun κ hκ ↦ h κ (by simp [hκ])⟩

private lemma isSkeletonTree_neg_conjList {κs : List (HybridFormula P N)}
    (h : ∀ κ ∈ κs, IsSkeletonTree .neg κ) : IsSkeletonTree .neg (HybridFormula.conjList κs) :=
  match κs with
  | [] => trivial
  | κ :: tl => ⟨.inl trivial, h κ (by simp),
      isSkeletonTree_neg_conjList fun ψ hψ ↦ h ψ (List.mem_cons_of_mem _ hψ)⟩

private lemma hasNoNominals_disjList {κs : List (HybridFormula P N)}
    (h : ∀ κ ∈ κs, κ.HasNoNominals) : (HybridFormula.disjList κs).HasNoNominals :=
  match κs with
  | [] => trivial
  | [κ] => h κ (by simp)
  | κ₁ :: κ₂ :: tl =>
    ⟨h κ₁ (by simp), hasNoNominals_disjList fun κ hκ ↦ h κ (by simp [hκ])⟩

private lemma hasNoNominals_conjList {κs : List (HybridFormula P N)}
    (h : ∀ κ ∈ κs, κ.HasNoNominals) : (HybridFormula.conjList κs).HasNoNominals :=
  match κs with
  | [] => trivial
  | κ :: tl => ⟨h κ (by simp), hasNoNominals_conjList fun ψ hψ ↦ h ψ (List.mem_cons_of_mem _ hψ)⟩

private lemma hasNoNominals_subst {q : P} {φ η : HybridFormula P N}
    (hφ : φ.HasNoNominals) (hη : η.HasNoNominals) : (φ.subst q η).HasNoNominals := by
  classical
  induction φ with
  | var r => by_cases hr : r = q <;> simp [hr, hη]
  | nom _ => exact False.elim hφ
  | bot | top => trivial
  | neg _ ih | box _ ih | dia _ ih | dotDia _ ih | dotBox _ ih | blackBox _ ih | blackDia _ ih
  | blackDotBox _ ih | blackDotDia _ ih => exact ih hφ
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩

private lemma mem_propVars_subst_elim {q r : P} {φ η : HybridFormula P N}
    (h : r ∈ (φ.subst q η).propVars) : (r ≠ q ∧ r ∈ φ.propVars) ∨ r ∈ η.propVars := by
  classical
  induction φ with
  | var v =>
    by_cases hv : v = q
    · subst hv; exact .inr (by simpa using h)
    · simp only [HybridFormula.subst_var_ne hv, HybridFormula.mem_propVars_iff] at h
      exact .inl ⟨h ▸ hv, by simp [h]⟩
  | nom _ | bot | top => simp at h
  | neg _ ih | box _ ih | dia _ ih | dotDia _ ih | dotBox _ ih | blackBox _ ih | blackDia _ ih
  | blackDotBox _ ih | blackDotDia _ ih => exact ih h
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    rcases HybridFormula.mem_propVars_iff.mp h with h₁ | h₂
    · exact (ih₁ h₁).imp (fun ⟨hne, hm⟩ ↦ ⟨hne, HybridFormula.mem_propVars_iff.mpr (.inl hm)⟩) id
    · exact (ih₂ h₂).imp (fun ⟨hne, hm⟩ ↦ ⟨hne, HybridFormula.mem_propVars_iff.mpr (.inr hm)⟩) id

private lemma occursInSigned_subst_of_notMem {s t : Polarity} {q r : P} {φ η : HybridFormula P N}
    (hr : r ∉ η.propVars) (h : (φ.subst q η).OccursInSigned s t r) :
    r ≠ q ∧ φ.OccursInSigned s t r := by
  classical
  induction φ generalizing s with
  | var v =>
    by_cases hv : v = q
    · subst hv
      exact False.elim (hr (HybridFormula.mem_propVars_of_occursInSigned (by simpa using h)))
    · simp only [HybridFormula.subst_var_ne hv, HybridFormula.occursInSigned_var] at h
      exact ⟨h.2 ▸ hv, by simp [h.1, h.2]⟩
  | nom _ | bot | top => simp at h
  | neg _ ih =>
    exact (ih (s := s.flip) ((HybridFormula.occursInSigned_neg ..).mp h)).imp_right
      (HybridFormula.occursInSigned_neg ..).mpr
  | box _ ih | dia _ ih | dotDia _ ih | dotBox _ ih | blackBox _ ih | blackDia _ ih
  | blackDotBox _ ih | blackDotDia _ ih => exact ih h
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    exact h.elim (fun h₁ ↦ (ih₁ h₁).imp_right .inl) (fun h₂ ↦ (ih₂ h₂).imp_right .inr)
  | imp _ _ ih₁ ih₂ =>
    exact ((HybridFormula.occursInSigned_imp ..).mp h).elim
      (fun h₁ ↦ (ih₁ (s := s.flip) h₁).imp_right ((HybridFormula.occursInSigned_imp ..).mpr ∘ .inl))
      (fun h₂ ↦ (ih₂ (s := s) h₂).imp_right ((HybridFormula.occursInSigned_imp ..).mpr ∘ .inr))

private lemma pol_of_isEpsUniformOn_dual {qSet : Set P} {ε_q : OrderType P} {s : Polarity} {q : P}
    {φ : HybridFormula P N} (hq : q ∈ qSet) (h : IsEpsUniformOn qSet ε_q.dual s φ) :
    ¬ φ.OccursWithPolarity (s.mul (ε_q q)) q := by
  intro ho; have h1 := h q hq (ε_q q) ho; cases hε : ε_q q <;> simp [hε] at h1

private lemma pi2_split_bounds (mk : HybridFormula P N → Inequality P N) (S : System P N) :
    ∃ (κs : List (HybridFormula P N)) (rest : System P N),
      List.Perm S (κs.map mk ++ rest) ∧ (∀ κ ∈ κs, mk κ ∈ S) ∧
      (∀ e ∈ rest, e ∈ S ∧ ∀ κ, e ≠ mk κ) := by
  classical
  induction S with
  | nil => exact ⟨[], [], .refl _, by simp, by simp⟩
  | cons hd tl ih =>
    rcases ih with ⟨κs, rest, hperm, hκ, hr⟩; by_cases h : ∃ κ, hd = mk κ
    · rcases h with ⟨κ, rfl⟩
      exact ⟨κ :: κs, rest, hperm.cons _,
        fun _ hx ↦ (List.mem_cons.mp hx).elim (by rintro rfl; simp) (fun hx ↦ by simp [hκ _ hx]),
        fun e he ↦ ⟨List.mem_cons_of_mem _ (hr e he).1, (hr e he).2⟩⟩
    · push Not at h
      exact ⟨κs, hd :: rest, (hperm.cons hd).trans List.perm_middle.symm,
        fun x hx ↦ List.mem_cons_of_mem _ (hκ x hx),
        fun e he ↦ (List.mem_cons.mp he).elim (by rintro rfl; exact ⟨by simp, h⟩)
          (fun he ↦ ⟨List.mem_cons_of_mem _ (hr e he).1, (hr e he).2⟩)⟩

private lemma pi2_ack_rest_pol {qSet : Set P} {Ω : P → P → Prop} {ε_q : OrderType P}
    {s : Polarity} {q : P} {e : Inequality P N} (hq : q ∈ qSet) (hε : ε_q q = s)
    (hshape : e.IsRestrictedReceivingOn qSet ε_q ∨ e.IsRestrictedSolvedOn qSet Ω ε_q)
    (hno_r : s = .pos → ∀ κ, e ≠ .leIneq κ (.var q))
    (hno_l : s = .neg → ∀ κ, e ≠ .leIneq (.var q) κ) :
    ¬ e.lhs.OccursWithPolarity s.flip q ∧ ¬ e.rhs.OccursWithPolarity s q := by
  rw [Inequality.isRestrictedReceivingOn_iff] at hshape
  rcases hshape with ⟨hr, _, _⟩ | ⟨_, ⟨κ, r, rfl, _, hεr, hu, _, _⟩ | ⟨r, κ, rfl, _, hεr, hu, _, _⟩⟩
  · exact ⟨by simpa [hε] using pol_of_isEpsUniformOn_dual hq hr.1,
      by simpa [hε] using pol_of_isEpsUniformOn_dual hq hr.2⟩
  · have hne : r ≠ q := fun h ↦ by subst h; rw [hε] at hεr; exact hno_r hεr κ rfl
    exact ⟨by simpa [hε] using pol_of_isEpsUniformOn_dual hq hu, by cases s <;> simp [hne]⟩
  · have hne : r ≠ q := fun h ↦ by subst h; rw [hε] at hεr; exact hno_l hεr κ rfl
    exact ⟨by cases s <;> simp [hne], by simpa [hε] using pol_of_isEpsUniformOn_dual hq hu⟩

private lemma pi2_ack_bound_info {qSet : Set P} {Ω : P → P → Prop} {ε_q : OrderType P}
    {s : Polarity} {q : P} {κ : HybridFormula P N} (hq : q ∈ qSet) (hε : ε_q q = s)
    (hmin : ∀ r ∈ qSet, ¬ Ω r q)
    (hs : (pi2SolvIneq s κ (.var q)).IsRestrictedReceivingOn qSet ε_q ∨
      (pi2SolvIneq s κ (.var q)).IsRestrictedSolvedOn qSet Ω ε_q) :
    IsSkeletonTree s κ ∧ (∀ r ∈ κ.propVars, Ω r q) ∧ (∀ r ∈ qSet, r ∉ κ.propVars) := by
  rw [Inequality.isRestrictedReceivingOn_iff] at hs
  cases s with
  | pos =>
    rcases hs with ⟨hr, _, _⟩ | ⟨_, ⟨_, _, ⟨⟩, _, _, _, hsk, ho⟩ | ⟨_, _, ⟨⟩, _, _, hu, _, _⟩⟩
    · exact False.elim (by simpa [hε] using pol_of_isEpsUniformOn_dual hq hr.2)
    · exact ⟨hsk, ho, fun r hr hmem ↦ hmin r hr (ho r hmem)⟩
    · exact False.elim (by simpa [hε] using pol_of_isEpsUniformOn_dual hq hu)
  | neg =>
    rcases hs with ⟨hr, _, _⟩ | ⟨_, ⟨_, _, ⟨⟩, _, _, hu, _, _⟩ | ⟨_, _, ⟨⟩, _, _, _, hsk, ho⟩⟩
    · exact False.elim (by simpa [hε] using pol_of_isEpsUniformOn_dual hq hr.1)
    · exact False.elim (by simpa [hε] using pol_of_isEpsUniformOn_dual hq hu)
    · exact ⟨hsk, ho, fun r hr hmem ↦ hmin r hr (ho r hmem)⟩

private lemma pi2_subst_preserves_shape {qSet qSet' : Set P} {Ω : P → P → Prop} {ε_q : OrderType P}
    {s : Polarity} {q : P} {η : HybridFormula P N} (hΩ : IsDependenceOrder Ω)
    (hsub : qSet' ⊆ qSet) (hq : q ∈ qSet) (hε : ε_q q = s)
    (hη_sk : IsSkeletonTree s η) (hη_ord : ∀ r ∈ η.propVars, Ω r q)
    (hη_noq : ∀ r ∈ qSet, r ∉ η.propVars)
    {e : Inequality P N}
    (hshape : e.IsRestrictedReceivingOn qSet ε_q ∨ e.IsRestrictedSolvedOn qSet Ω ε_q)
    (hno_r : s = .pos → ∀ κ, e ≠ .leIneq κ (.var q))
    (hno_l : s = .neg → ∀ κ, e ≠ .leIneq (.var q) κ) :
    (e.subst q η).IsRestrictedReceivingOn qSet' ε_q ∨
      (e.subst q η).IsRestrictedSolvedOn qSet' Ω ε_q := by
  have hpol := pi2_ack_rest_pol hq hε hshape hno_r hno_l
  have hunif : ∀ {t : Polarity} {φ : HybridFormula P N},
      IsEpsUniformOn qSet ε_q.dual t φ → IsEpsUniformOn qSet' ε_q.dual t (φ.subst q η) :=
    fun hu r hr p ho ↦ hu r (hsub hr) p (occursInSigned_subst_of_notMem (hη_noq r (hsub hr)) ho).2
  have hsk_sub : ∀ {t : Polarity} {φ : HybridFormula P N},
      IsSkeletonTree t φ → ¬ φ.OccursWithPolarity (t.mul s.flip) q →
      IsSkeletonTree t (φ.subst q η) := by
    intro t φ hsk ho
    cases s with
    | pos =>
      cases t with
      | pos => exact isSkeletonTree_subst_of_pos hsk ho hη_sk
      | neg => exact isSkeletonTree_subst_of_neg hsk ho hη_sk
    | neg =>
      cases t with
      | pos => exact isSkeletonTree_subst_of_neg hsk ho hη_sk
      | neg => exact isSkeletonTree_subst_of_pos hsk ho hη_sk
  have hord_sub : ∀ {r : P} {κ : HybridFormula P N},
      (∀ v ∈ κ.propVars, Ω v r) → ∀ v ∈ (κ.subst q η).propVars, Ω v r := by
    intro r κ ho v hv
    rcases mem_propVars_subst_elim hv with ⟨_, hvk⟩ | hvη
    · exact ho v hvk
    · by_cases hqκ : q ∈ κ.propVars
      · exact hΩ.trans (hη_ord v hvη) (ho q hqκ)
      · rw [HybridFormula.subst_of_notMem_propVars hqκ] at hv; exact ho v hv
  rw [Inequality.isRestrictedReceivingOn_iff] at hshape
  rcases hshape with ⟨hr, hskL, hskR⟩ |
      ⟨_, ⟨κ, r, rfl, hrq, hεr, hu, hskκ, ho⟩ | ⟨r, κ, rfl, hrq, hεr, hu, hskκ, ho⟩⟩
  · refine .inl (Inequality.isRestrictedReceivingOn_iff.mpr ⟨⟨hunif hr.1, hunif hr.2⟩,
      hsk_sub hskL (by simpa [Polarity.pos_mul] using hpol.1),
      hsk_sub hskR (by simpa [Polarity.neg_mul] using hpol.2)⟩)
  · have hne : r ≠ q := fun h ↦ by subst h; rw [hε] at hεr; exact hno_r hεr κ rfl
    have hκsk : IsSkeletonTree .pos (κ.subst q η) :=
      hsk_sub hskκ (by simpa [Polarity.pos_mul] using hpol.1)
    by_cases hrm : r ∈ qSet'
    · exact .inr ⟨rfl, .inl ⟨κ.subst q η, r, by simp [Inequality.subst_def, hne], hrm, hεr,
        hunif hu, hκsk, hord_sub ho⟩⟩
    · refine .inl (Inequality.isRestrictedReceivingOn_iff.mpr ⟨⟨hunif hu, fun v hv t hocc ↦ ?_⟩,
        hκsk, by simp only [Inequality.subst_def, HybridFormula.subst_var_ne hne]; trivial⟩)
      simp only [Inequality.subst_def, HybridFormula.subst_var_ne hne,
        HybridFormula.occursInSigned_var] at hocc
      exact False.elim (hrm (hocc.2 ▸ hv))
  · have hne : r ≠ q := fun h ↦ by subst h; rw [hε] at hεr; exact hno_l hεr κ rfl
    have hκsk : IsSkeletonTree .neg (κ.subst q η) :=
      hsk_sub hskκ (by simpa [Polarity.neg_mul] using hpol.2)
    by_cases hrm : r ∈ qSet'
    · exact .inr ⟨rfl, .inr ⟨r, κ.subst q η, by simp [Inequality.subst_def, hne], hrm, hεr,
        hunif hu, hκsk, hord_sub ho⟩⟩
    · refine .inl (Inequality.isRestrictedReceivingOn_iff.mpr ⟨⟨fun v hv t hocc ↦ ?_, hunif hu⟩,
        by simp only [Inequality.subst_def, HybridFormula.subst_var_ne hne]; trivial, hκsk⟩)
      simp only [Inequality.subst_def, HybridFormula.subst_var_ne hne,
        HybridFormula.occursInSigned_var] at hocc
      exact False.elim (hrm (hocc.2 ▸ hv))

/-- Lemma 3 (, Section 15.2, lines 2300–2338): given a
nonempty `Nodup` list of existentially quantified variables and an `AllLe` body of restricted
receiving and restricted solved inequalities, picking an `<_Ω`-minimal variable `q ∈ qVars`
yields a single right- or left-handed Ackermann step eliminating `q` while preserving all
restricted receiving/solved invariants, nominal-freeness, and syntactic topological correctness. -/
theorem pi2_firstHalf_ackermann_step {Ω : P → P → Prop} {ε_q : OrderType P}
    (hΩ : IsDependenceOrder Ω) {qVars : List P} (hne : qVars ≠ []) (hnodup : qVars.Nodup)
    {S : System P N} (hall : System.AllLe S)
    (hshape : ∀ e ∈ S, e.IsRestrictedReceivingOn {r | r ∈ qVars} ε_q ∨
      e.IsRestrictedSolvedOn {r | r ∈ qVars} Ω ε_q) :
    ∃ (q : P) (qs : List P) (S' : System P N),
      List.Perm qVars (q :: qs) ∧ q ∉ qs ∧ qs.Nodup ∧
      ∃ t : ExistsStage2Trace ⟨qVars, S⟩ ⟨qs, S'⟩,
        t.ackermannSystems = [S] ∧ System.AllLe S' ∧
        (∀ e ∈ S', e.IsRestrictedReceivingOn {r | r ∈ qs} ε_q ∨
          e.IsRestrictedSolvedOn {r | r ∈ qs} Ω ε_q) ∧
        ((∀ e ∈ S, e.HasNoNominals) → ∀ e ∈ S', e.HasNoNominals) ∧
        (System.IsTopologicallyCorrect S → System.IsTopologicallyCorrect S') := by
  classical
  have hfin : qVars.toFinset.Nonempty := by
    cases qVars with | nil => exact absurd rfl hne | cons x _ => exact ⟨x, by simp⟩
  rcases hΩ.exists_minimal hfin with ⟨q, hqfin, hminfin⟩
  have hq : q ∈ qVars := List.mem_toFinset.mp hqfin
  have hmin : ∀ r ∈ ({r | r ∈ qVars} : Set P), ¬ Ω r q :=
    fun r hr ↦ hminfin r (List.mem_toFinset.mpr hr)
  rcases List.append_of_mem hq with ⟨l₁, l₂, rfl⟩
  let qs := l₁ ++ l₂
  have hperm : List.Perm (l₁ ++ q :: l₂) (q :: qs) := List.perm_middle
  have hnd_cons : (q :: qs).Nodup := hperm.nodup_iff.mp hnodup
  have hq_notMem : q ∉ qs := (List.nodup_cons.mp hnd_cons).1
  have hqs_nodup : qs.Nodup := (List.nodup_cons.mp hnd_cons).2
  have hsub : ({r | r ∈ qs} : Set P) ⊆ {r | r ∈ l₁ ++ q :: l₂} :=
    fun r hr ↦ hperm.mem_iff.mpr (List.mem_cons_of_mem q hr)
  cases hε : ε_q q with
  | pos =>
    rcases pi2_split_bounds (fun κ ↦ .leIneq κ (.var q)) S with ⟨κs, rest, hpermS, hκm, hrm⟩
    have hinfo := fun κ hκ ↦
      pi2_ack_bound_info (s := .pos) hq hε hmin (hshape _ (hκm κ hκ))
    have hη_noq : ∀ r ∈ ({r | r ∈ l₁ ++ q :: l₂} : Set P),
        r ∉ (HybridFormula.disjList κs).propVars := fun r hr ↦
      HybridFormula.notMem_propVars_disjList (fun κ hκ ↦ (hinfo κ hκ).2.2 r hr)
    have hη_ord : ∀ r ∈ (HybridFormula.disjList κs).propVars, Ω r q := by
      intro r hr
      have : ∃ κ ∈ κs, r ∈ κ.propVars := by
        by_contra hnone; push Not at hnone
        exact HybridFormula.notMem_propVars_disjList hnone hr
      rcases this with ⟨κ, hκ, hrκ⟩; exact (hinfo κ hκ).2.1 r hrκ
    have hack : RightAckermannStep q κs rest S
        (rest.map fun e ↦ e.subst q (HybridFormula.disjList κs)) :=
      ⟨hpermS, fun κ hκ ↦ (hinfo κ hκ).2.2 q hq, fun e he ↦
        ⟨hall e (hrm e he).1, pi2_ack_rest_pol hq hε (hshape e (hrm e he).1)
          (fun _ ↦ (hrm e he).2) (fun h ↦ by cases h)⟩, rfl⟩
    refine ⟨q, qs, _, hperm, hq_notMem, hqs_nodup,
      .rightAck q κs rest hperm hq_notMem hack (.refl _), by simp,
      fun e he ↦ by rcases List.mem_map.mp he with ⟨o, ho, rfl⟩; exact hall o (hrm o ho).1,
      fun e he ↦ by
        rcases List.mem_map.mp he with ⟨o, ho, rfl⟩
        exact pi2_subst_preserves_shape hΩ hsub hq hε
          (isSkeletonTree_pos_disjList fun κ hκ ↦ (hinfo κ hκ).1) hη_ord hη_noq
          (hshape o (hrm o ho).1) (fun _ ↦ (hrm o ho).2) (fun h ↦ by cases h),
      fun hnn e he ↦ by
        rcases List.mem_map.mp he with ⟨o, ho, rfl⟩
        have hdisj_nn := hasNoNominals_disjList fun κ hκ ↦ (hnn _ (hκm κ hκ)).1
        exact ⟨hasNoNominals_subst (hnn o (hrm o ho).1).1 hdisj_nn,
          hasNoNominals_subst (hnn o (hrm o ho).1).2 hdisj_nn⟩,
      isTopologicallyCorrect_of_rightAckermannStep hack⟩
  | neg =>
    rcases pi2_split_bounds (fun κ ↦ .leIneq (.var q) κ) S with ⟨κs, rest, hpermS, hκm, hrm⟩
    have hinfo := fun κ hκ ↦
      pi2_ack_bound_info (s := .neg) hq hε hmin (hshape _ (hκm κ hκ))
    have hη_noq : ∀ r ∈ ({r | r ∈ l₁ ++ q :: l₂} : Set P),
        r ∉ (HybridFormula.conjList κs).propVars := fun r hr ↦
      HybridFormula.notMem_propVars_conjList (fun κ hκ ↦ (hinfo κ hκ).2.2 r hr)
    have hη_ord : ∀ r ∈ (HybridFormula.conjList κs).propVars, Ω r q := by
      intro r hr
      have : ∃ κ ∈ κs, r ∈ κ.propVars := by
        by_contra hnone; push Not at hnone
        exact HybridFormula.notMem_propVars_conjList hnone hr
      rcases this with ⟨κ, hκ, hrκ⟩; exact (hinfo κ hκ).2.1 r hrκ
    have hack : LeftAckermannStep q κs rest S
        (rest.map fun e ↦ e.subst q (HybridFormula.conjList κs)) :=
      ⟨hpermS, fun κ hκ ↦ (hinfo κ hκ).2.2 q hq, fun e he ↦
        ⟨hall e (hrm e he).1, pi2_ack_rest_pol hq hε (hshape e (hrm e he).1)
          (fun h ↦ by cases h) (fun _ ↦ (hrm e he).2)⟩, rfl⟩
    refine ⟨q, qs, _, hperm, hq_notMem, hqs_nodup,
      .leftAck q κs rest hperm hq_notMem hack (.refl _), by simp,
      fun e he ↦ by rcases List.mem_map.mp he with ⟨o, ho, rfl⟩; exact hall o (hrm o ho).1,
      fun e he ↦ by
        rcases List.mem_map.mp he with ⟨o, ho, rfl⟩
        exact pi2_subst_preserves_shape hΩ hsub hq hε
          (isSkeletonTree_neg_conjList fun κ hκ ↦ (hinfo κ hκ).1) hη_ord hη_noq
          (hshape o (hrm o ho).1) (fun h ↦ by cases h) (fun _ ↦ (hrm o ho).2),
      fun hnn e he ↦ by
        rcases List.mem_map.mp he with ⟨o, ho, rfl⟩
        have hconj_nn := hasNoNominals_conjList fun κ hκ ↦ (hnn _ (hκm κ hκ)).2
        exact ⟨hasNoNominals_subst (hnn o (hrm o ho).1).1 hconj_nn,
          hasNoNominals_subst (hnn o (hrm o ho).1).2 hconj_nn⟩,
      isTopologicallyCorrect_of_leftAckermannStep hack⟩

/-- First-Half Ackermann elimination loop (Section 15.2, lines 2340–2346): repeatedly applying
`pi2_firstHalf_ackermann_step` eliminates all quantified variables in `qVars`, outputting a
quantifier-free meta-conjunction of Skeleton ordering inequalities with a topologically correct
trace whenever the starting system is topologically correct. -/
theorem pi2_firstHalf_ackermann_loop {Ω : P → P → Prop} {ε_q : OrderType P}
    (hΩ : IsDependenceOrder Ω) :
    ∀ (qVars : List P) (S : System P N),
      qVars.Nodup → System.AllLe S →
      (∀ e ∈ S, e.IsRestrictedReceivingOn {r | r ∈ qVars} ε_q ∨
        e.IsRestrictedSolvedOn {r | r ∈ qVars} Ω ε_q) →
      ∃ outBody : MetaConjIneq P N, ∃ t : ExistsStage2Trace ⟨qVars, S⟩ ⟨[], outBody⟩,
        System.AllLe outBody ∧
        (∀ c ∈ outBody, IsSkeletonTree .pos c.lhs ∧ IsSkeletonTree .neg c.rhs) ∧
        ((∀ e ∈ S, e.HasNoNominals) → ∀ c ∈ outBody, c.HasNoNominals) ∧
        (System.IsTopologicallyCorrect S → t.IsTopologicallyCorrect) := by
  intro qVars
  induction hn : qVars.length using Nat.strong_induction_on generalizing qVars with
  | _ n ih =>
    intro S hnodup hall hshape
    cases qVars with
    | nil =>
      refine ⟨S, .refl _, hall, fun c hc ↦ ?_, fun h c hc ↦ h c hc,
        fun _ ↦ ExistsStage2Trace.isTopologicallyCorrect_iff.mpr (by simp)⟩
      have hsc := hshape c hc
      rw [Inequality.isRestrictedReceivingOn_iff] at hsc
      rcases hsc with ⟨_, hL, hR⟩ | ⟨_, ⟨_, q, _, hq, _⟩ | ⟨q, _, _, hq, _⟩⟩
      · exact ⟨hL, hR⟩
      · cases hq
      · cases hq
    | cons hd tl =>
      rcases pi2_firstHalf_ackermann_step hΩ (List.cons_ne_nil hd tl) hnodup hall hshape with
        ⟨q, qs, S', hperm, _, hqs_nd, t₁, ha₁, hall', hshape', hnn', htc'⟩
      have hlen : qs.length < n := by
        have h := hperm.length_eq; rw [← hn, h]; simp
      rcases ih qs.length hlen qs rfl S' hqs_nd hall' hshape' with
        ⟨outBody, t₂, hall_out, hsk_out, hnn_out, htc_out⟩
      refine ⟨outBody, t₁.trans t₂, hall_out, hsk_out, fun hnn ↦ hnn_out (hnn' hnn),
        fun htc ↦ ExistsStage2Trace.isTopologicallyCorrect_iff.mpr fun X hX ↦ ?_⟩
      simp only [ExistsStage2Trace.ackermannSystems_trans, ha₁, List.singleton_append,
        List.mem_cons] at hX
      exact hX.elim (· ▸ htc)
        (ExistsStage2Trace.isTopologicallyCorrect_iff.mp (htc_out (htc' htc)) X)

private lemma pi2_stage2_system_map {qVars : List P} {P₀ P₁ : Inequality P N → Prop}
    (hstep : ∀ (L₁ L₂ : System P N) (e : Inequality P N), P₀ e →
      ∃ out : System P N,
        ∃ t : ExistsStage2Trace ⟨qVars, L₁ ++ e :: L₂⟩ ⟨qVars, L₁ ++ out ++ L₂⟩,
          t.ackermannSystems = [] ∧ ∀ e' ∈ out, P₁ e')
    (L₁ L L₂ : System P N) (hL : ∀ e ∈ L, P₀ e) :
    ∃ out : System P N,
      ∃ t : ExistsStage2Trace ⟨qVars, L₁ ++ L ++ L₂⟩ ⟨qVars, L₁ ++ out ++ L₂⟩,
        t.ackermannSystems = [] ∧ ∀ e' ∈ out, P₁ e' :=
  match L with
  | [] => ⟨[], pi2TraceCast rfl (by simp) (.refl _),
      by simp [ackermannSystems_pi2TraceCast], by simp⟩
  | e :: tl =>
    let ⟨o₁, t₁, ha₁, ho₁⟩ := hstep L₁ (tl ++ L₂) e (hL e (by simp))
    let ⟨o₂, t₂, ha₂, ho₂⟩ := pi2_stage2_system_map hstep (L₁ ++ o₁) tl L₂
      (fun x hx ↦ hL x (List.mem_cons_of_mem _ hx))
    ⟨o₁ ++ o₂, (pi2TraceCast (by simp) (by simp [List.append_assoc]) t₁).trans
        (pi2TraceCast rfl (by simp [List.append_assoc]) t₂),
      by simp [ackermannSystems_pi2TraceCast, ha₁, ha₂],
      fun x hx ↦ (List.mem_append.mp hx).elim (ho₁ x) (ho₂ x)⟩

/-! ### First-Half and Full $\mathsf{ALBA}^{\Pi_2}$ Success & Topological Correctness -/

/-- First-Half Success Theorem (Section 15.2, lines 2344–2346; Section 16, lines 2365–2372):
every nominal-, black-, and dotted-free $(\Omega, \epsilon_{\vec q})$-restricted first-round good
$\exists$-statement admits a topologically correct `Pi2FirstHalfExecution` outputting a
nominal-free `AllLe` meta-conjunction of Skeleton inequalities. -/
theorem pi2_firstHalf_success_restricted {Ω : P → P → Prop} {ε_q : OrderType P}
    {es : ExistsStatement P N} (hgood : es.IsRestrictedFirstRoundGood Ω ε_q)
    (hnn : es.HasNoNominals) (hnb : es.HasNoBlack) (hnd : es.HasNoDotted) :
    ∃ outBody : MetaConjIneq P N, ∃ fh : Pi2FirstHalfExecution es outBody,
      fh.trace.IsTopologicallyCorrect ∧ System.AllLe outBody ∧
      ∀ c ∈ outBody, IsSkeletonTree .pos c.lhs ∧ IsSkeletonTree .neg c.rhs ∧ c.HasNoNominals := by
  rcases pi2_firstHalf_stage1_restricted hgood hnn hnb hnd with
    ⟨es', hred, _, hall', hnb', hnn', hgood', htc_each, _⟩
  rcases ExistsStatement.isRestrictedFirstRoundGood_iff.mp hgood' with ⟨hΩ, hnodup', hbody'⟩
  have hall_body := ExistsStatement.allLe_iff.mp hall'
  have hnb_body := ExistsStatement.hasNoBlack_iff.mp hnb'
  have hnn_body := ExistsStatement.hasNoNominals_iff.mp hnn'
  let qSet : Set P := {r | r ∈ es'.qVars}
  have hmap := pi2_stage2_system_map (qVars := es'.qVars)
    (P₀ := fun e ↦ e.rel = .le ∧ e.HasNoBlack ∧ e.HasNoNominals ∧ e.IsTopologicallyCorrect ∧
      (e.IsRestrictedReceivingOn qSet ε_q ∨ e.IsRestrictedSolvableOn qSet Ω ε_q))
    (P₁ := fun e ↦ e.rel = .le ∧ e.HasNoNominals ∧ e.IsTopologicallyCorrect ∧
      (e.IsRestrictedReceivingOn qSet ε_q ∨ e.IsRestrictedSolvedOn qSet Ω ε_q))
    (fun M₁ M₂ e ⟨hrel, henb, henn, hetc, hcl⟩ ↦ hcl.elim
      (fun hrec ↦
        let ⟨t, ht⟩ := pi2TraceReflOne es'.qVars M₁ M₂ e
        ⟨[e], t, ht, fun _ hx ↦ List.mem_singleton.mp hx ▸ ⟨hrel, henn, hetc, .inl hrec⟩⟩)
      (fun hsolv ↦
        let ⟨out, t, ha, hout, hnn_r, htc_r⟩ :=
          pi2_firstHalf_solvable_residuation M₁ M₂ hrel henb hsolv
        ⟨out, t, ha, fun x hx ↦
          ⟨(hout x hx).1, hnn_r henn x hx, htc_r hetc x hx, (hout x hx).2⟩⟩))
    [] es'.body [] (fun e he ↦
      ⟨hall_body e he, hnb_body e he, hnn_body e he, htc_each e he, hbody' e he⟩)
  rcases hmap with ⟨S₂, t_res, ha_res, hS₂⟩
  rcases pi2_firstHalf_ackermann_loop hΩ es'.qVars S₂ hnodup' (fun e he ↦ (hS₂ e he).1)
      (fun e he ↦ (hS₂ e he).2.2.2) with ⟨outBody, t_ack, hall_out, hsk_out, hnn_out, htc_ack⟩
  let t_res' : ExistsStage2Trace es' ⟨es'.qVars, S₂⟩ :=
    pi2TraceCast (by simp) (by simp) t_res
  refine ⟨outBody, ⟨es', hred, hall', t_res'.trans t_ack⟩, ?_, hall_out,
    fun c hc ↦ ⟨(hsk_out c hc).1, (hsk_out c hc).2, hnn_out (fun e he ↦ (hS₂ e he).2.1) c hc⟩⟩
  rw [ExistsStage2Trace.isTopologicallyCorrect_iff]
  intro S hS
  simp only [t_res', ExistsStage2Trace.ackermannSystems_trans, ackermannSystems_pi2TraceCast,
    ha_res, List.nil_append] at hS
  exact ExistsStage2Trace.isTopologicallyCorrect_iff.mp
    (htc_ack (fun e he _ ↦ (hS₂ e he).2.2.1)) S hS

/-- Full $\mathsf{ALBA}^{\Pi_2}$ Topological Correctness Theorem (Section 16, lines 2358–2401;
incorporating Section 15.2, lines 2350–2352): every restricted inductive $\Pi_2$-statement over an
infinite nominal supply admits a topologically correct `Pi2AlbaExecution`. -/
theorem pi2Alba_topologicallyCorrect_execution [Infinite N] {Ω : P → P → Prop}
    {ε_p ε_q : OrderType P} {stmt : Pi2Statement P N}
    (h : stmt.IsRestrictedInductive Ω ε_p ε_q) :
    ∃ outQuasis : List (QuasiInequality P N),
      ∃ exec : Pi2AlbaExecution stmt outQuasis, exec.IsTopologicallyCorrect := by
  rcases Pi2Statement.isRestrictedInductive_iff.mp h with
    ⟨hΩ, _, _, hnn, hnb, hnd, hgood, hants⟩
  have hnn_all := Pi2Statement.hasNoNominals_iff.mp hnn
  have hnb_all := Pi2Statement.hasNoBlack_iff.mp hnb
  have hnd_all := Pi2Statement.hasNoDotted_iff.mp hnd
  rcases pi2_firstHalf_success_restricted hgood
      (ExistsStatement.hasNoNominals_iff.mpr hnn_all.2)
      (ExistsStatement.hasNoBlack_iff.mpr hnb_all.2)
      (ExistsStatement.hasNoDotted_iff.mpr hnd_all.2) with
    ⟨midBody, fh, htc_fh, _, hmid⟩
  rcases alba_topologicallyCorrect_execution_skeleton_consequents (q := ⟨stmt.antecedents, midBody⟩)
      (ε := ε_p) hΩ ⟨hnn_all.1, fun c hc ↦ (hmid c hc).2.2⟩
      (fun i hi ↦ ⟨hants i hi, hnb_all.1 i hi, hnd_all.1 i hi⟩)
      (fun c hc ↦ ⟨(hmid c hc).1, (hmid c hc).2.1⟩) with ⟨outQuasis, sh, htc_sh⟩
  exact ⟨outQuasis, ⟨midBody, fh, sh⟩,
    Pi2AlbaExecution.isTopologicallyCorrect_iff.mpr ⟨htc_fh, htc_sh⟩⟩

/-- Success Theorem for $\mathsf{ALBA}^{\Pi_2}$ on restricted inductive $\Pi_2$-statements
(Section 15.2, lines 2350–2352). -/
theorem pi2Alba_success_of_isRestrictedInductive [Infinite N] {Ω : P → P → Prop}
    {ε_p ε_q : OrderType P} {stmt : Pi2Statement P N}
    (h : stmt.IsRestrictedInductive Ω ε_p ε_q) :
    ∃ outQuasis : List (QuasiInequality P N), Nonempty (Pi2AlbaExecution stmt outQuasis) :=
  let ⟨outQuasis, exec, _⟩ := pi2Alba_topologicallyCorrect_execution h
  ⟨outQuasis, ⟨exec⟩⟩

/-- Existential form of Section 15.2 success for restricted inductive $\Pi_2$-statements. -/
theorem pi2Alba_success_of_isRestrictedInductiveAny [Infinite N] {stmt : Pi2Statement P N}
    (h : stmt.IsRestrictedInductiveAny) :
    ∃ outQuasis : List (QuasiInequality P N), Nonempty (Pi2AlbaExecution stmt outQuasis) :=
  let ⟨_, _, _, hr⟩ := Pi2Statement.isRestrictedInductiveAny_iff.mp h
  pi2Alba_success_of_isRestrictedInductive hr

/-- First-order correspondence corollary for restricted inductive $\Pi_2$-statements
(Section 15.2 + Section 14). -/
theorem pi2Alba_success_fo_correspondent_of_isRestrictedInductive [Infinite N] {Ω : P → P → Prop}
    {ε_p ε_q : OrderType P} {stmt : Pi2Statement P N}
    (h : stmt.IsRestrictedInductive Ω ε_p ε_q) :
    ∃ outQuasis : List (QuasiInequality P N),
      (∀ q_out ∈ outQuasis, q_out.IsPure) ∧
      ∀ {X : Type w} (R R' : SetRel X X),
        ArbitrarilyValidPi2 R R' stmt ↔
          ∀ J : NominalValuation X N,
            @Sentence.Realize (birelLanguage P N) X
              (toBirelStructure R R' (fun _ ↦ ∅) J) (albaOutputFO outQuasis) :=
  let ⟨outQuasis, ⟨exec⟩⟩ := pi2Alba_success_of_isRestrictedInductive h
  ⟨outQuasis, exec.isPure_of_mem_outQuasis, fun R R' ↦ pi2Alba_soundness_albaOutputFO R R' exec⟩

end Pi2SuccessRestricted

/-! ## Section 16: Admissible Soundness and Canonicity of Restricted Inductive $\Pi_2$-Statements -/

section Pi2Canonicity

variable {P : Type u} {N : Type v}

/-- Spatial canonicity of a $\Pi_2$-statement at universe `w`: whenever `stmt` is admissibly valid
on a birelational Stone space $(X, R, R')$ with `X : Type w`, it is also arbitrarily valid on
$(X, R, R')$ (Section 16, lines 2354–2405). -/
@[expose] def Pi2Statement.IsCanonical.{w₁, u₁, v₁} {P : Type u₁} {N : Type v₁}
    (stmt : Pi2Statement P N) : Prop :=
  ∀ (X : Type w₁) [TopologicalSpace X] (R R' : SetRel X X) [IsBirelationalStoneSpace X R R'],
    AdmissiblyValidPi2 R R' stmt → ArbitrarilyValidPi2 R R' stmt

lemma Pi2Statement.isCanonical_def.{w₁, u₁, v₁} {P : Type u₁} {N : Type v₁}
    (stmt : Pi2Statement P N) :
    stmt.IsCanonical.{w₁} =
      ∀ (X : Type w₁) [TopologicalSpace X] (R R' : SetRel X X) [IsBirelationalStoneSpace X R R'],
        AdmissiblyValidPi2 R R' stmt → ArbitrarilyValidPi2 R R' stmt := rfl

theorem Pi2Statement.isCanonical_iff.{w₁, u₁, v₁} {P : Type u₁} {N : Type v₁}
    {stmt : Pi2Statement P N} :
    stmt.IsCanonical.{w₁} ↔
      ∀ (X : Type w₁) [TopologicalSpace X] (R R' : SetRel X X) [IsBirelationalStoneSpace X R R'],
        AdmissiblyValidPi2 R R' stmt → ArbitrarilyValidPi2 R R' stmt := Iff.rfl

/-- Admissible-valuation soundness of any topologically correct First Half Stage 2 trace on a
birelational Stone space (Section 16, using the topological Ackermann lemmas of Section 9.3). -/
theorem satisfiesExistsAdm_iff_of_topologicallyCorrect_stage2Trace {X : Type w}
    [TopologicalSpace X] (R R' : SetRel X X) [IsBirelationalStoneSpace X R R']
    (V : AdmissibleValuation X P) (J : NominalValuation X N) {es es' : ExistsStatement P N}
    (t : ExistsStage2Trace es es') (htc : t.IsTopologicallyCorrect) :
    SatisfiesExistsAdm R R' V J es.qVars es.body ↔
      SatisfiesExistsAdm R R' V J es'.qVars es'.body := by
  induction t with
  | refl _ => exact Iff.rfl
  | nonAck h _ ih =>
    exact (satisfiesExistsAdm_iff_of_nonAckStep R R' V J h).trans
      (ih (ExistsStage2Trace.isTopologicallyCorrect_iff.mpr fun S hS ↦
        ExistsStage2Trace.isTopologicallyCorrect_iff.mp htc S (by simpa using hS)))
  | @rightAck qVars qs body body' _ q θs rest hperm _ hr tl ih =>
    have hbody_tc : System.IsTopologicallyCorrect body :=
      ExistsStage2Trace.isTopologicallyCorrect_iff.mp htc body (by simp)
    have htail_tc : tl.IsTopologicallyCorrect :=
      ExistsStage2Trace.isTopologicallyCorrect_iff.mpr fun S hS ↦
        ExistsStage2Trace.isTopologicallyCorrect_iff.mp htc S (by simp [hS])
    exact ((satisfiesExistsAdm_of_perm_qVars R R' V J
        (hperm.trans (List.perm_append_singleton q qs).symm) body).trans
      (satisfiesExistsAdm_append_singleton_iff R R' V J qs q fun V' ↦
        (exists_admissible_iff_of_rightAckermannStep R R' V' J hr hbody_tc).symm)).trans
      (ih htail_tc)
  | @leftAck qVars qs body body' _ q θs rest hperm _ hl tl ih =>
    have hbody_tc : System.IsTopologicallyCorrect body :=
      ExistsStage2Trace.isTopologicallyCorrect_iff.mp htc body (by simp)
    have htail_tc : tl.IsTopologicallyCorrect :=
      ExistsStage2Trace.isTopologicallyCorrect_iff.mpr fun S hS ↦
        ExistsStage2Trace.isTopologicallyCorrect_iff.mp htc S (by simp [hS])
    exact ((satisfiesExistsAdm_of_perm_qVars R R' V J
        (hperm.trans (List.perm_append_singleton q qs).symm) body).trans
      (satisfiesExistsAdm_append_singleton_iff R R' V J qs q fun V' ↦
        (exists_admissible_iff_of_leftAckermannStep R R' V' J hl hbody_tc).symm)).trans
      (ih htail_tc)

/-- Admissible-valuation soundness of a topologically correct First Half execution on a
birelational Stone space: admissible satisfaction of `es` is equivalent to satisfaction of the
quantifier-free meta-conjunction `outBody`. -/
theorem satisfiesExistsAdm_iff_of_topologicallyCorrect_firstHalfExecution {X : Type w}
    [TopologicalSpace X] (R R' : SetRel X X) [IsBirelationalStoneSpace X R R']
    (V : AdmissibleValuation X P) (J : NominalValuation X N) {es : ExistsStatement P N}
    {outBody : MetaConjIneq P N} (fh : Pi2FirstHalfExecution es outBody)
    (htc : fh.trace.IsTopologicallyCorrect) :
    SatisfiesExistsAdm R R' V J es.qVars es.body ↔
      SatisfiesMetaConj R R' V.toArbitrary J outBody :=
  ((satisfiesExistsAdm_iff_of_stage1Reduces R R' V J fh.stage1).trans
    (satisfiesExistsAdm_iff_of_topologicallyCorrect_stage2Trace R R' V J fh.trace htc)).trans
    (satisfiesExistsAdm_nil R R' V J outBody)

/-- Admissible-valuation soundness of a topologically correct First Half execution at the
$\Pi_2$-statement validity level. -/
theorem admissiblyValidPi2_iff_midQuasi_of_topologicallyCorrect {X : Type w} [TopologicalSpace X]
    (R R' : SetRel X X) [IsBirelationalStoneSpace X R R'] {stmt : Pi2Statement P N}
    {midBody : MetaConjIneq P N} (fh : Pi2FirstHalfExecution stmt.existsPart midBody)
    (htc : fh.trace.IsTopologicallyCorrect) :
    AdmissiblyValidPi2 R R' stmt ↔ AdmissiblyValidQuasi R R' ⟨stmt.antecedents, midBody⟩ := by
  rw [admissiblyValidPi2_iff]
  refine forall_congr' fun V ↦ forall_congr' fun J ↦ ?_
  rw [satisfiesPi2Adm_iff]
  exact imp_congr_right fun _ ↦
    satisfiesExistsAdm_iff_of_topologicallyCorrect_firstHalfExecution R R' V J fh htc

/-- Admissible-valuation soundness of any topologically correct $\mathsf{ALBA}^{\Pi_2}$ execution
on a birelational Stone space (Section 16, left arm of the $\Pi_2$ U-shaped argument). -/
theorem admissiblyValidPi2_iff_of_topologicallyCorrect_pi2AlbaExecution {X : Type w}
    [TopologicalSpace X] (R R' : SetRel X X) [IsBirelationalStoneSpace X R R']
    {stmt : Pi2Statement P N} {outQuasis : List (QuasiInequality P N)}
    (exec : Pi2AlbaExecution stmt outQuasis) (htc : exec.IsTopologicallyCorrect) :
    AdmissiblyValidPi2 R R' stmt ↔
      ∀ q_out ∈ outQuasis, ∀ J : NominalValuation X N,
        @Sentence.Realize (birelLanguage P N) X (toBirelStructure R R' (fun _ ↦ ∅) J)
          (standardTranslationQuasi q_out) := by
  rcases Pi2AlbaExecution.isTopologicallyCorrect_iff.mp htc with ⟨htc₁, htc₂⟩
  exact (admissiblyValidPi2_iff_midQuasi_of_topologicallyCorrect R R' exec.firstHalf htc₁).trans
    (admissiblyValidQuasi_iff_of_topologicallyCorrect_albaExecution R R' exec.secondHalf htc₂)

/-- Admissible-valuation soundness of a topologically correct $\mathsf{ALBA}^{\Pi_2}$ execution
formulated via the conjunctive first-order sentence `albaOutputFO outQuasis`. -/
theorem admissiblyValidPi2_iff_albaOutputFO_of_topologicallyCorrect {X : Type w}
    [TopologicalSpace X] (R R' : SetRel X X) [IsBirelationalStoneSpace X R R']
    {stmt : Pi2Statement P N} {outQuasis : List (QuasiInequality P N)}
    (exec : Pi2AlbaExecution stmt outQuasis) (htc : exec.IsTopologicallyCorrect) :
    AdmissiblyValidPi2 R R' stmt ↔
      ∀ J : NominalValuation X N,
        @Sentence.Realize (birelLanguage P N) X (toBirelStructure R R' (fun _ ↦ ∅) J)
          (albaOutputFO outQuasis) := by
  rcases Pi2AlbaExecution.isTopologicallyCorrect_iff.mp htc with ⟨htc₁, htc₂⟩
  exact (admissiblyValidPi2_iff_midQuasi_of_topologicallyCorrect R R' exec.firstHalf htc₁).trans
    (admissiblyValidQuasi_iff_albaOutputFO_of_topologicallyCorrect R R' exec.secondHalf htc₂)

/-- U-shaped equivalence for $\Pi_2$-statements: if `stmt` admits a topologically correct
$\mathsf{ALBA}^{\Pi_2}$ execution, then admissible validity and arbitrary validity of `stmt`
coincide on every birelational Stone space $(X, R, R')$. -/
theorem admissiblyValidPi2_iff_arbitrarilyValidPi2_of_topologicallyCorrect {X : Type w}
    [TopologicalSpace X] (R R' : SetRel X X) [IsBirelationalStoneSpace X R R']
    {stmt : Pi2Statement P N}
    (h : ∃ outQuasis, ∃ exec : Pi2AlbaExecution stmt outQuasis, exec.IsTopologicallyCorrect) :
    AdmissiblyValidPi2 R R' stmt ↔ ArbitrarilyValidPi2 R R' stmt := by
  rcases h with ⟨_, exec, htc⟩
  exact (admissiblyValidPi2_iff_of_topologicallyCorrect_pi2AlbaExecution R R' exec htc).trans
    (pi2Alba_soundness R R' exec).symm

/-- Every $\Pi_2$-statement admitting a topologically correct $\mathsf{ALBA}^{\Pi_2}$ execution
is canonical at every universe `w`. -/
theorem isCanonical_of_topologicallyCorrect_pi2AlbaExecution {stmt : Pi2Statement P N}
    (h : ∃ outQuasis, ∃ exec : Pi2AlbaExecution stmt outQuasis, exec.IsTopologicallyCorrect) :
    stmt.IsCanonical.{w} :=
  fun _ _ R R' _ hadm ↦
    (admissiblyValidPi2_iff_arbitrarilyValidPi2_of_topologicallyCorrect R R' h).mp hadm

/-- Final Canonicity Corollary (Section 16, lines 2403–2405): every
$(\Omega, \epsilon_{\vec p}, \epsilon_{\vec q})$-restricted inductive $\Pi_2$-statement over an
infinite nominal supply is canonical at every universe `w`. -/
theorem restricted_inductive_pi2_isCanonical [Infinite N] {Ω : P → P → Prop}
    {ε_p ε_q : OrderType P} {stmt : Pi2Statement P N}
    (h : stmt.IsRestrictedInductive Ω ε_p ε_q) : stmt.IsCanonical.{w} :=
  isCanonical_of_topologicallyCorrect_pi2AlbaExecution (pi2Alba_topologicallyCorrect_execution h)

/-- Existential Final Canonicity Corollary (Section 16, lines 2403–2405): every restricted
inductive $\Pi_2$-statement over an infinite nominal supply is canonical at every universe `w`. -/
theorem restricted_inductive_any_pi2_isCanonical [Infinite N] {stmt : Pi2Statement P N}
    (h : stmt.IsRestrictedInductiveAny) : stmt.IsCanonical.{w} :=
  let ⟨_, _, _, hr⟩ := Pi2Statement.isRestrictedInductiveAny_iff.mp h
  restricted_inductive_pi2_isCanonical hr

/-- Frame-validity equivalence for restricted inductive $\Pi_2$-statements: admissible validity and
arbitrary validity coincide on every birelational Stone space $(X, R, R')$. -/
theorem admissiblyValidPi2_iff_arbitrarilyValidPi2_of_isRestrictedInductive [Infinite N]
    {X : Type w} [TopologicalSpace X] (R R' : SetRel X X) [IsBirelationalStoneSpace X R R']
    {Ω : P → P → Prop} {ε_p ε_q : OrderType P} {stmt : Pi2Statement P N}
    (h : stmt.IsRestrictedInductive Ω ε_p ε_q) :
    AdmissiblyValidPi2 R R' stmt ↔ ArbitrarilyValidPi2 R R' stmt :=
  admissiblyValidPi2_iff_arbitrarilyValidPi2_of_topologicallyCorrect R R'
    (pi2Alba_topologicallyCorrect_execution h)

/-! ### Non-Vacuity Witnesses -/

/-- Non-vacuity witness for Part I canonicity: the proximity-preserving quasi-inequality
$a \prec b \Rightarrow \Diamond a \prec \Diamond b$ is canonical over `N = ℕ`. -/
theorem isCanonical_proximityPreservingQuasi {a b : P} (hab : a ≠ b) :
    (proximityPreservingQuasi (N := ℕ) a b).IsCanonical.{w} :=
  restricted_inductive_quasi_isCanonical (isRestrictedInductive_proximityPreservingQuasi hab)

/-- Non-vacuity witness for Part II canonicity: for pairwise distinct $a, b, c$, the transitivity
$\Pi_2$-statement $a \prec b \Rightarrow \exists c\,(a \prec c \mathbin{\&} c \prec b)$ is
canonical over `N = ℕ`. -/
theorem isCanonical_transitivityPi2 {a b c : P} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (transitivityPi2 (N := ℕ) a b c).IsCanonical.{w} :=
  restricted_inductive_pi2_isCanonical (isRestrictedInductive_transitivityPi2 hab hac hbc)

end Pi2Canonicity

end Papers.arxiv_2206_05509.ModalSubord
