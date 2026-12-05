module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Simona Kašterović and Silvia Ghilezan, "Logic of Combinatory Logic", arXiv:2212.06675,
https://arxiv.org/abs/2212.06675. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2212_06675.Completeness

import PaperLib.Logic.ProofTheory.Rewriting
import Papers.arxiv_2212_06675.Equational

/-!
# Counterexample Witnesses and Non-Vacuity Checks for `arXiv:2212.06675`

Machine-checked counterexamples documenting the statement discrepancies recorded in
`README.md#formalization-notes` for *Logic of Combinatory Logic* (`arXiv:2212.06675`,
`main_arxiv.tex`), together with intended-domain non-vacuity
witnesses.

## Main declarations

- `Papers.arxiv_2212_06675.counterexample_conservative_extension_cl`: disproof of the verbatim
  wording of Theorem 5.19 (`\label{thm:conservative extension}`, line 1088): there exist a basis
  $\Gamma$, a typable statement $M : \sigma \in CL_\rightarrow$, and an $LCL$ derivation
  $\Gamma \vdash M : \sigma$ such that $\Gamma \nvdash_{CL} M : \sigma$.
  Witness: $\Gamma = \{x_0 : a_0\}$, $M = \mathsf{K} x_0 x_1$, $\sigma = a_0$.
- `Papers.arxiv_2212_06675.not_isTypable_sii`,
  `Papers.arxiv_2212_06675.not_isTypable_combK_var_sii`,
  `Papers.arxiv_2212_06675.not_isTypable_self_app`,
  `Papers.arxiv_2212_06675.counterexample_typable_language_canonical_model`: disproofs showing
  that restricting atomic statements of $LCL$ to typable statements $M : \sigma \in
  CL_\rightarrow$ (Section 3.1, line 423; Figure 3 `(Ax 4)`–`(Ax 5)`, lines 453–454) conflicts
  with both `(Ax 4)` on self-applications ($x : \sigma \to \tau \in CL_\rightarrow$ and
  $x : \sigma \in CL_\rightarrow$, yet $xx : \tau \notin CL_\rightarrow$) and equational
  closure under $\mathcal{EQ}^\eta$ in Lemma 5.7 (line 933) and Theorem 5.18 (line 1078):
  $\mathsf{K} x_0 (\mathsf{S}\mathsf{I}\mathsf{I})$ is untypable in $CL_\rightarrow$ even though
  $\mathsf{K} x_0 (\mathsf{S}\mathsf{I}\mathsf{I}) = x_0$ in $\mathcal{EQ}^\eta$,
  $\{x_0 : a_0\} \models \mathsf{K} x_0 (\mathsf{S}\mathsf{I}\mathsf{I}) : a_0$, and
  $\{x_0 : a_0\} \vdash_{CL^=} \mathsf{K} x_0 (\mathsf{S}\mathsf{I}\mathsf{I}) : a_0$.
- `Papers.arxiv_2212_06675.counterexample_single_stage_simReplace_not_transitive`: witness
  showing that the single-stage simultaneous replacement relation `Term.SimReplace` (literal
  wording of Definition 2.2, line 248) is not transitive, hence strictly weaker than
  `Term.EqEtaProves` (which coincides with its reflexive-transitive closure `Term.ExtWeakEq`).
- `Papers.arxiv_2212_06675.nonvacuity_lcl_models_and_theories`: joint intended-domain
  non-vacuity witness showing consistency of `∅` and `{x₀ : a₀}`, genuine separation of
  provable vs. unprovable formulas in `eqTermModel` and `clCanonicalModel`, and non-entailment
  `∅ ⊭ K : a₀`.

## Source correspondence

Corresponds to `README.md#formalization-notes` and
`main_arxiv.tex`:
- Erratum 1 (Theorem 5.19, lines 1087–1092):
  `Papers.arxiv_2212_06675.counterexample_conservative_extension_cl`.
- Erratum 2 (Section 3.1 line 423, Figure 3 lines 453–454, Lemma 5.7 lines 933 and 937,
  Theorem 5.18 line 1078): `Papers.arxiv_2212_06675.not_isTypable_sii`,
  `Papers.arxiv_2212_06675.not_isTypable_combK_var_sii`,
  `Papers.arxiv_2212_06675.not_isTypable_self_app`,
  `Papers.arxiv_2212_06675.counterexample_typable_language_canonical_model`.
- Erratum 3 (Definition 2.2, line 248, and Proposition 2.4, line 320):
  `Papers.arxiv_2212_06675.counterexample_single_stage_simReplace_not_transitive`.

## Formalization Notes

Documents and machine-checks all items in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2212_06675

/-! ### Non-Conservativity Over Unextended $CL_\rightarrow$ -/

/-- Counterexample showing $LCL$ is not conservative over the unextended type assignment system
$CL_\rightarrow$: there exist a basis $\Gamma$, a term $M$, and a simple type $\sigma$ such
that $M : \sigma \in CL_\rightarrow$, $\Gamma \vdash M : \sigma$ in $LCL$, yet
$\Gamma \nvdash_{CL} M : \sigma$.
Witness: $\Gamma = \{x_0 : a_0\}$, $M = \mathsf{K} x_0 x_1$, $\sigma = a_0$. -/
theorem counterexample_conservative_extension_cl :
    ∃ (Γ : Basis) (M : Term) (σ : SimpleType),
      IsTypable ⟨M, σ⟩ ∧
      Proves Γ.toFormulas (.atom M σ) ∧
      ¬ CLProves Γ M σ := by
  let σ : SimpleType := .var 0
  let Γ : Basis := Basis.singleton 0 σ
  let M : Term := (Term.combK.app (.var 0)).app (.var 1)
  refine ⟨Γ, M, σ, ?_, ?_, ?_⟩
  · let Γ' : Basis := fun x ↦ if x = 0 ∨ x = 1 then some σ else none
    refine (isTypable_iff _).mpr ⟨Γ', (clProves_def _ _ _).mpr ?_⟩
    have hk : CLDeriv Γ' .combK (σ.arrow (σ.arrow σ)) := by
      rw [← SimpleType.typeK_def]
      exact CLDeriv.combK σ σ
    exact CLDeriv.app (CLDeriv.app hk (CLDeriv.var (by simp [Γ'])))
      (CLDeriv.var (by simp [Γ']))
  · have heq : Term.ExtWeakEq (.var 0) M :=
      (Term.eqEtaProves_iff_extWeakEq _ _).mp
        ((Term.eqEtaProves_def _ _).mpr
          (Term.EqEtaDeriv.sym (Term.EqEtaDeriv.combK (.var 0) (.var 1))))
    exact (proves_iff _ _).mpr ⟨Deriv.mp (Deriv.ax (.ax5 σ heq))
      (Deriv.hyp (Basis.atom_mem_toFormulas (Basis.singleton_apply_self 0 σ)))⟩
  · exact not_clProves_combK_var_var_of_singleton (by decide : (1 : ℕ) ≠ 0) σ

/-! ### Typability Restriction $M : \sigma \in CL_\rightarrow$ vs. Equational Closure -/

private def simpleTypeSize : SimpleType → ℕ
  | .var _ => 1
  | .arrow σ τ => simpleTypeSize σ + simpleTypeSize τ + 1

private lemma simpleType_ne_arrow_self (σ τ : SimpleType) : σ ≠ σ.arrow τ := by
  intro h
  have hs := congrArg simpleTypeSize h
  simp only [simpleTypeSize] at hs
  omega

private lemma clDeriv_var_inv {Γ : Basis} {x : ℕ} {σ : SimpleType}
    (h : CLDeriv Γ (.var x) σ) : Γ x = some σ := by
  cases h with
  | var hx => exact hx

private lemma clDeriv_combS_inv {Γ : Basis} {σ : SimpleType} (h : CLDeriv Γ .combS σ) :
    ∃ α β γ, σ = SimpleType.typeS α β γ := by
  cases h with
  | combS α β γ => exact ⟨α, β, γ, rfl⟩

private lemma clDeriv_combI_inv {Γ : Basis} {σ : SimpleType} (h : CLDeriv Γ .combI σ) :
    ∃ α, σ = SimpleType.typeI α := by
  cases h with
  | combI α => exact ⟨α, rfl⟩

private lemma clDeriv_app_inv {Γ : Basis} {M N : Term} {τ : SimpleType}
    (h : CLDeriv Γ (M.app N) τ) :
    ∃ σ, CLDeriv Γ M (σ.arrow τ) ∧ CLDeriv Γ N σ := by
  cases h with
  | app hM hN => exact ⟨_, hM, hN⟩

/-- The self-application combinator $\mathsf{S}\mathsf{I}\mathsf{I}$ is untypable in
$CL_\rightarrow$: no basis $\Gamma$ and simple type $\tau$ satisfy
$\Gamma \vdash_{CL} \mathsf{S}\mathsf{I}\mathsf{I} : \tau$. -/
theorem not_isTypable_sii (τ : SimpleType) :
    ¬ IsTypable ⟨(Term.combS.app .combI).app .combI, τ⟩ := by
  intro h
  rw [isTypable_iff] at h
  rcases h with ⟨Γ, h⟩
  rw [clProves_def] at h
  obtain ⟨σ₂, hSI, hI₂⟩ := clDeriv_app_inv h
  obtain ⟨σ₁, hS, hI₁⟩ := clDeriv_app_inv hSI
  obtain ⟨α, β, γ, hSeq⟩ := clDeriv_combS_inv hS
  obtain ⟨δ₁, hI₁eq⟩ := clDeriv_combI_inv hI₁
  obtain ⟨δ₂, hI₂eq⟩ := clDeriv_combI_inv hI₂
  simp only [SimpleType.typeS_def, SimpleType.arrow.injEq] at hSeq
  rcases hSeq with ⟨hσ₁, hσ₂, _⟩
  rw [hσ₁, SimpleType.typeI_def, SimpleType.arrow.injEq] at hI₁eq
  rw [hσ₂, SimpleType.typeI_def, SimpleType.arrow.injEq] at hI₂eq
  rcases hI₁eq with ⟨hαδ₁, hβγδ₁⟩
  rcases hI₂eq with ⟨hαδ₂, hβδ₂⟩
  have hαβ : α = β := hαδ₂.trans hβδ₂.symm
  have hβ : β = β.arrow γ := hαβ.symm.trans (hαδ₁.trans hβγδ₁.symm)
  exact simpleType_ne_arrow_self β γ hβ

/-- The term $\mathsf{K} x (\mathsf{S}\mathsf{I}\mathsf{I})$ is untypable in $CL_\rightarrow$
for every variable $x$ and simple type $\sigma$. -/
theorem not_isTypable_combK_var_sii (x : ℕ) (σ : SimpleType) :
    ¬ IsTypable ⟨(Term.combK.app (.var x)).app ((Term.combS.app .combI).app .combI), σ⟩ := by
  intro h
  rw [isTypable_iff] at h
  rcases h with ⟨Γ, h⟩
  rw [clProves_def] at h
  obtain ⟨τ, _, hSII⟩ := clDeriv_app_inv h
  exact not_isTypable_sii τ ((isTypable_iff _).mpr ⟨Γ, (clProves_def _ _ _).mpr hSII⟩)

/-- Self-application $xx$ is untypable in $CL_\rightarrow$ for every variable $x$ and simple
types $\sigma, \tau$, even though $x : \sigma \to \tau$ and $x : \sigma$ are each individually
typable (from separate bases), showing `(Ax 4)`'s typability side-condition fails even when both
premises are typable. -/
theorem not_isTypable_self_app (x : ℕ) (σ τ : SimpleType) :
    IsTypable ⟨.var x, σ.arrow τ⟩ ∧ IsTypable ⟨.var x, σ⟩ ∧
      ¬ IsTypable ⟨(Term.var x).app (.var x), τ⟩ := by
  refine ⟨isTypable_var x (σ.arrow τ), isTypable_var x σ, fun h ↦ ?_⟩
  rw [isTypable_iff] at h
  rcases h with ⟨Γ, h⟩
  rw [clProves_def] at h
  obtain ⟨ρ, h₁, h₂⟩ := clDeriv_app_inv h
  have hx₁ : Γ x = some (ρ.arrow τ) := clDeriv_var_inv h₁
  have hx₂ : Γ x = some ρ := clDeriv_var_inv h₂
  exact simpleType_ne_arrow_self ρ τ (Option.some.inj (hx₂.symm.trans hx₁))

/-- Non-invariance of $CL_\rightarrow$-typability under $\mathcal{EQ}^\eta$:
for $\Gamma = \{x_0 : a_0\}$, $M = x_0$,
$N = \mathsf{K} x_0 (\mathsf{S}\mathsf{I}\mathsf{I})$, and $\sigma = a_0$, $M : \sigma$ is
typable, $M = N$ is provable in $\mathcal{EQ}^\eta$, $\Gamma \models N : \sigma$, and
$\Gamma \vdash_{CL^=} N : \sigma$, yet $N : \sigma \notin CL_\rightarrow$. -/
theorem counterexample_typable_language_canonical_model.{u} :
    ∃ (Γ : Basis) (M N : Term) (σ : SimpleType),
      IsTypable ⟨M, σ⟩ ∧
      Term.EqEtaProves M N ∧
      SemEntails.{u} Γ.toFormulas (.atom N σ) ∧
      CLEqProves Γ N σ ∧
      ¬ IsTypable ⟨N, σ⟩ := by
  let σ : SimpleType := .var 0
  let Γ : Basis := Basis.singleton 0 σ
  let M : Term := .var 0
  let N : Term := (Term.combK.app (.var 0)).app ((Term.combS.app .combI).app .combI)
  have heq : Term.EqEtaProves M N :=
    (Term.eqEtaProves_def _ _).mpr
      (Term.EqEtaDeriv.sym (Term.EqEtaDeriv.combK (.var 0) ((Term.combS.app .combI).app .combI)))
  have hclEq : CLEqProves Γ N σ :=
    (clEqProves_def _ _ _).mpr
      (CLEqDeriv.eq (CLEqDeriv.var (Basis.singleton_apply_self 0 σ)) heq)
  exact ⟨Γ, M, N, σ, isTypable_var 0 σ, heq, clEq_soundness.{u} hclEq, hclEq,
    not_isTypable_combK_var_sii 0 σ⟩

/-! ### Single-Stage Simultaneous Replacement (`SimReplace`) vs. `ExtWeakEq` -/

private def headAtom : Term → Term
  | .app M _ => headAtom M
  | M => M

@[simp]
private lemma headAtom_appList (M : Term) (l : List Term) :
    headAtom (M.appList l) = headAtom M := by
  induction l generalizing M with
  | nil => simp
  | cons a l ih => simp [ih, headAtom]

private def spineLen : Term → ℕ
  | .app M _ => spineLen M + 1
  | _ => 0

@[simp]
private lemma spineLen_appList (M : Term) (l : List Term) :
    spineLen (M.appList l) = spineLen M + l.length := by
  induction l generalizing M with
  | nil => simp
  | cons a l ih =>
    simp only [Term.appList_cons, ih, spineLen, List.length_cons]
    omega

private lemma not_redexStep_of_headAtom_var {t R : Term} {x : ℕ}
    (hhead : headAtom t = .var x) : ¬ Term.RedexStep t R := by
  intro hr
  cases hr with
  | redS _ _ _ => simp [headAtom] at hhead
  | redK _ _ => simp [headAtom] at hhead
  | redI _ => simp [headAtom] at hhead

private lemma not_step1_var_appList (x : ℕ) (ys : List ℕ) (Q : Term) :
    ¬ Term.Step1 ((Term.var x).appList (ys.map Term.var)) Q := by
  induction ys using List.reverseRecOn generalizing Q with
  | nil =>
    simp only [List.map_nil, Term.appList_nil]
    intro h
    cases h with | root hr => exact not_redexStep_of_headAtom_var (x := x) rfl hr
  | append_singleton ys y ih =>
    simp only [List.map_append, List.map_singleton, Term.appList_append, Term.appList_singleton]
    intro h
    cases h with
    | root hr =>
      exact not_redexStep_of_headAtom_var (x := x) (by simp [headAtom]) hr
    | appL _ h1 => exact ih _ h1
    | appR _ h2 =>
      cases h2 with | root hr => exact not_redexStep_of_headAtom_var (x := y) rfl hr

private lemma not_step1_s_k_k (Q : Term) :
    ¬ Term.Step1 ((Term.combS.app .combK).app .combK) Q := by
  intro h
  cases h with
  | root hr => cases hr
  | appL _ h1 =>
    cases h1 with
    | root hr => cases hr
    | appL _ h2 => cases h2 with | root hr => cases hr
    | appR _ h2 => cases h2 with | root hr => cases hr
  | appR _ h1 => cases h1 with | root hr => cases hr

private lemma not_step1_var_app_appList (x : ℕ) {a : Term} (ha : ∀ R, ¬ Term.Step1 a R)
    (ys : List ℕ) (Q : Term) :
    ¬ Term.Step1 (((Term.var x).app a).appList (ys.map Term.var)) Q := by
  induction ys using List.reverseRecOn generalizing Q with
  | nil =>
    simp only [List.map_nil, Term.appList_nil]
    intro h
    cases h with
    | root hr => exact not_redexStep_of_headAtom_var (x := x) rfl hr
    | appL _ h1 => cases h1 with | root hr => cases hr
    | appR _ h2 => exact ha _ h2
  | append_singleton ys y ih =>
    simp only [List.map_append, List.map_singleton, Term.appList_append, Term.appList_singleton]
    intro h
    cases h with
    | root hr =>
      exact not_redexStep_of_headAtom_var (x := x) (by simp [headAtom]) hr
    | appL _ h1 => exact ih _ h1
    | appR _ h2 =>
      cases h2 with | root hr => exact not_redexStep_of_headAtom_var (x := y) rfl hr

private lemma not_redexStep_of_headAtom_combK_spine_ge_three {t R : Term}
    (hhead : headAtom t = .combK) (hlen : 3 ≤ spineLen t) : ¬ Term.RedexStep t R := by
  intro hr
  cases hr with
  | redS _ _ _ => simp [headAtom] at hhead
  | redI _ => simp [headAtom] at hhead
  | redK _ _ => simp [spineLen] at hlen

private lemma not_redexStep_combK_app_appList (x₀ x₁ : ℕ) (a : Term) (ys : List ℕ)
    (hne : ys ≠ []) (R : Term) :
    ¬ Term.RedexStep
      (((Term.combK.app ((Term.var x₀).app a)).app (.var x₁)).appList (ys.map Term.var)) R := by
  refine not_redexStep_of_headAtom_combK_spine_ge_three (by simp [headAtom]) ?_
  have hpos : 0 < ys.length := List.length_pos_of_ne_nil hne
  simp [spineLen]
  omega

private lemma weakRed_combK_nf_appList (x₀ x₁ : ℕ) {a : Term} (ha : ∀ R, ¬ Term.Step1 a R)
    (ys : List ℕ) {P : Term}
    (h : Term.WeakRed
      (((Term.combK.app ((Term.var x₀).app a)).app (.var x₁)).appList (ys.map Term.var)) P) :
    P = ((Term.combK.app ((Term.var x₀).app a)).app (.var x₁)).appList (ys.map Term.var) ∨
      P = ((Term.var x₀).app a).appList (ys.map Term.var) := by
  have hstep_inv : ∀ (l : List ℕ) (R : Term),
      Term.Step1 (((Term.combK.app ((Term.var x₀).app a)).app (.var x₁)).appList (l.map Term.var))
        R → R = ((Term.var x₀).app a).appList (l.map Term.var) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      simp only [List.map_nil, Term.appList_nil]
      intro R h1
      cases h1 with
      | root hr =>
        cases hr with
        | redK => rfl
      | appL _ hL =>
        cases hL with
        | root hr => cases hr
        | appL _ hLL => cases hLL with | root hr => cases hr
        | appR _ hLR =>
          have hLR' := @not_step1_var_app_appList x₀ a ha []
          simp only [List.map_nil, Term.appList_nil] at hLR'
          exact False.elim (hLR' _ hLR)
      | appR _ hR => cases hR with | root hr => cases hr
    | append_singleton l y ih =>
      simp only [List.map_append, List.map_singleton, Term.appList_append, Term.appList_singleton]
      intro R h1
      cases h1 with
      | root hr =>
        have hr' : Term.RedexStep
            (((Term.combK.app ((Term.var x₀).app a)).app (.var x₁)).appList
              ((l ++ [y]).map Term.var)) R := by
          simpa [List.map_append, List.map_singleton, Term.appList_append, Term.appList_singleton]
            using hr
        exact False.elim (not_redexStep_combK_app_appList x₀ x₁ a (l ++ [y]) (by simp) R hr')
      | appL _ hL => rw [ih _ hL]
      | appR _ hR => cases hR with | root hr => cases hr
  rw [Term.weakRed_def] at h
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl rfl
  | head h1 hrest =>
    rw [hstep_inv ys _ h1] at hrest
    exact Or.inr (Relation.eq_of_isNormalForm_of_reflTransGen
      ((Relation.isNormalForm_iff).mpr (not_step1_var_app_appList x₀ ha ys)) hrest).symm

private lemma appList_right_cancel {A B : Term} (l : List ℕ)
    (h : A.appList (l.map Term.var) = B.appList (l.map Term.var)) : A = B := by
  induction l using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton l' _ ih =>
    simp only [List.map_append, List.map_singleton, Term.appList_append, Term.appList_singleton,
      Term.app.injEq] at h
    exact ih h.1

/-- Non-transitivity of single-stage simultaneous replacement `Term.SimReplace`: there exist
terms $M_1, M_2, M_3$ such that `Term.SimReplace M₁ M₂`, `Term.SimReplace M₂ M₃`, and
`Term.EqEtaProves M₁ M₃`, while `¬ Term.SimReplace M₁ M₃`
(witnessed by $M_1 = \mathsf{K}(x_0 (\mathsf{S}\mathsf{K}\mathsf{K})) x_1$,
$M_2 = x_0 (\mathsf{S}\mathsf{K}\mathsf{K})$, and $M_3 = x_0 \mathsf{I}$). -/
theorem counterexample_single_stage_simReplace_not_transitive :
    ∃ (M₁ M₂ M₃ : Term),
      Term.SimReplace M₁ M₂ ∧
      Term.SimReplace M₂ M₃ ∧
      Term.EqEtaProves M₁ M₃ ∧
      ¬ Term.SimReplace M₁ M₃ := by
  let u : Term := (Term.combS.app .combK).app .combK
  let M₁ : Term := (Term.combK.app ((Term.var 0).app u)).app (.var 1)
  let M₂ : Term := (Term.var 0).app u
  let M₃ : Term := (Term.var 0).app .combI
  have hJ_uI : Term.ExtJoinable u .combI := by
    rw [Term.extJoinable_def]
    refine ⟨[0], List.nodup_singleton 0, by simp [u], .var 0, ?_, ?_⟩
    · simp only [List.map_singleton, Term.appList_singleton]
      rw [Term.weakRed_def]
      exact Relation.ReflTransGen.head
        (Term.Step1.root (Term.RedexStep.redS .combK .combK (.var 0)))
        (Relation.ReflTransGen.single (Term.Step1.root (Term.RedexStep.redK (.var 0) _)))
    · simp only [List.map_singleton, Term.appList_singleton]
      rw [Term.weakRed_def]
      exact Relation.ReflTransGen.single (Term.Step1.root (Term.RedexStep.redI (.var 0)))
  have h12 : Term.SimReplace M₁ M₂ :=
    Term.SimReplace.replace
      (show Term.WeakEq M₁ M₂ from by
        rw [Term.weakEq_def]
        exact Relation.EqvGen.rel _ _
          (Term.Step1.root (Term.RedexStep.redK M₂ (.var 1)))).extJoinable
  have h23 : Term.SimReplace M₂ M₃ :=
    Term.SimReplace.app (Term.SimReplace.refl (.var 0)) (Term.SimReplace.replace hJ_uI)
  refine ⟨M₁, M₂, M₃, h12, h23,
    Term.equivalence_eqEtaProves.trans h12.eqEtaProves h23.eqEtaProves, ?_⟩
  intro h13
  change Term.SimReplace ((Term.combK.app ((Term.var 0).app u)).app (.var 1))
    ((Term.var 0).app .combI) at h13
  cases h13 with
  | app _ hright =>
    cases hright with
    | replace hJ =>
      rw [Term.extJoinable_def] at hJ
      obtain ⟨ys, _, _, P, h1, hI⟩ := hJ
      rw [Term.weakRed_def] at h1
      have hP1 := (Relation.eq_of_isNormalForm_of_reflTransGen
        ((Relation.isNormalForm_iff).mpr (not_step1_var_appList 1 ys)) h1).symm
      subst hP1
      cases ys with
      | nil =>
        simp only [List.map_nil, Term.appList_nil] at hI
        rw [Term.weakRed_def] at hI
        have hPI := Relation.eq_of_isNormalForm_of_reflTransGen
          ((Relation.isNormalForm_iff).mpr fun _ h ↦ by cases h with | root hr => cases hr) hI
        cases hPI
      | cons y ys' =>
        have hred : Term.WeakRed (Term.combI.appList ((y :: ys').map Term.var))
            ((Term.var y).appList (ys'.map Term.var)) := by
          simp only [List.map_cons, Term.appList_cons]
          exact Term.WeakRed.appList (ys'.map Term.var)
            (Term.WeakRed.single (Term.Step1.root (Term.RedexStep.redI (.var y))))
        obtain ⟨Q, hQ1, hQ2⟩ := Term.weakRed_confluent hI hred
        rw [Term.weakRed_def] at hQ1 hQ2
        have hQ1eq := (Relation.eq_of_isNormalForm_of_reflTransGen
          ((Relation.isNormalForm_iff).mpr (not_step1_var_appList 1 (y :: ys'))) hQ1).symm
        have hQ2eq := (Relation.eq_of_isNormalForm_of_reflTransGen
          ((Relation.isNormalForm_iff).mpr (not_step1_var_appList y ys')) hQ2).symm
        have hsp := congrArg spineLen (hQ1eq.symm.trans hQ2eq)
        simp [spineLen] at hsp
  | replace hJ =>
    rw [Term.extJoinable_def] at hJ
    obtain ⟨ys, _, _, P, hM₁, hM₃⟩ := hJ
    have hnfI : ∀ R, ¬ Term.Step1 Term.combI R := fun _ h ↦ by cases h with | root hr => cases hr
    rw [Term.weakRed_def] at hM₃
    have hP3 := (Relation.eq_of_isNormalForm_of_reflTransGen
      ((Relation.isNormalForm_iff).mpr (not_step1_var_app_appList 0 hnfI ys)) hM₃).symm
    subst hP3
    rcases weakRed_combK_nf_appList 0 1 not_step1_s_k_k ys hM₁ with hEq | hEq
    · have hroot := appList_right_cancel ys hEq
      cases hroot
    · have hroot := appList_right_cancel ys hEq
      cases hroot

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

private def propInterp (v : ℕ → Prop) : SimpleType → Prop
  | .var a => v a
  | .arrow σ τ => propInterp v σ → propInterp v τ

private def propApplicativeStructure (v : ℕ → Prop) : ApplicativeStructure.{0} where
  D := PUnit
  nonempty := ⟨PUnit.unit⟩
  A σ := { _u : PUnit | propInterp v σ }
  app _ _ := PUnit.unit
  ext _ := rfl
  app_mem h₁ h₂ := h₁ h₂
  cs := PUnit.unit
  cs_mem _ _ _ := by
    simp only [Set.mem_ofPred_eq, SimpleType.typeS_def, propInterp]
    exact fun h₁ h₂ hx ↦ h₁ hx (h₂ hx)
  cs_app _ _ _ := rfl
  ck := PUnit.unit
  ck_mem _ _ := by
    simp only [Set.mem_ofPred_eq, SimpleType.typeK_def, propInterp]
    exact fun h _ ↦ h
  ck_app _ _ := rfl
  ci := PUnit.unit
  ci_mem _ := by
    simp only [Set.mem_ofPred_eq, SimpleType.typeI_def, propInterp]
    exact fun h ↦ h
  ci_app _ := rfl

private def propModel (v : ℕ → Prop) : Model.{0} where
  struct := propApplicativeStructure v
  env := fun _ ↦ PUnit.unit

private lemma propModel_satisfies_atom (v : ℕ → Prop) (M : Term) (σ : SimpleType) :
    (propModel v).Satisfies (.atom M σ) ↔ propInterp v σ := by
  rw [Model.satisfies_atom]
  rfl

private lemma eqTermModel_satisfies_atom (M : Term) (σ : SimpleType) :
    eqTermModel.Satisfies (.atom M σ) ↔
      (eqClass M : eqTermStructure.D) ∈ eqTermStructure.A σ := by
  rw [Model.satisfies_atom, interp_eqTermModel]
  rfl

/-- Joint intended-domain non-vacuity check:
1. `∅` is consistent in $LCL$ (`IsConsistent ∅`);
2. `{x₀ : a₀}` is consistent in $LCL$ and satisfies $x_0 : a_0$ while refuting $x_1 : a_1$ in
   `clCanonicalModel (Basis.singleton 0 (.var 0))`;
3. `eqTermModel` satisfies $\mathsf{I} : a_0 \to a_0$ and refutes $\mathsf{K} : a_0$;
4. $\emptyset \not\models \mathsf{K} : a_0$ and $\emptyset \nvdash \mathsf{K} : a_0$ at any model
   universe level `u`. -/
theorem nonvacuity_lcl_models_and_theories.{u} :
    IsConsistent (∅ : Set Formula) ∧
    IsConsistent (Basis.singleton 0 (.var 0)).toFormulas ∧
    eqTermModel.Satisfies (.atom .combI (SimpleType.typeI (.var 0))) ∧
    ¬ eqTermModel.Satisfies (.atom .combK (.var 0)) ∧
    (clCanonicalModel (Basis.singleton 0 (.var 0))).Satisfies (.atom (.var 0) (.var 0)) ∧
    ¬ (clCanonicalModel (Basis.singleton 0 (.var 0))).Satisfies (.atom (.var 1) (.var 1)) ∧
    ¬ SemEntails.{u} (∅ : Set Formula) (.atom .combK (.var 0)) := by
  have hnotK : ¬ SemEntails.{u} (∅ : Set Formula) (.atom .combK (.var 0)) := by
    intro h
    rw [semEntails_iff] at h
    have hsat := h ((propModel (fun _ ↦ False)).ulift.{u}) (by
      rw [Model.satisfiesSet_iff]
      intro _ hmem
      exact False.elim hmem)
    rw [Model.satisfies_ulift_iff] at hsat
    exact (propModel_satisfies_atom _ _ _).mp hsat
  have hnotProvesK : ¬ Proves (∅ : Set Formula) (.atom .combK (.var 0)) :=
    fun hp ↦ hnotK (lcl_soundness.{u} hp)
  have hconsEmpty : IsConsistent (∅ : Set Formula) :=
    (isConsistent_iff _).mpr ⟨.atom .combK (.var 0), hnotProvesK⟩
  have hnot1 :
      ¬ SemEntails.{0} (Basis.singleton 0 (.var 0)).toFormulas (.atom (.var 1) (.var 1)) := by
    intro h
    rw [semEntails_iff] at h
    have hsat : (propModel (fun n ↦ n = 0)).SatisfiesSet
        (Basis.singleton 0 (.var 0)).toFormulas := by
      rw [Model.satisfiesSet_iff]
      intro α hα
      rcases (Basis.mem_toFormulas_iff _ _).mp hα with ⟨x, τ, hx, rfl⟩
      by_cases hx0 : x = 0
      · subst hx0
        rw [Basis.singleton_apply_self] at hx
        cases hx
        exact (propModel_satisfies_atom _ _ _).mpr rfl
      · rw [Basis.singleton_apply_of_ne _ hx0] at hx
        cases hx
    have h1 := (propModel_satisfies_atom _ _ _).mp (h (propModel (fun n ↦ n = 0)) hsat)
    exact Nat.one_ne_zero h1
  have hconsSingle : IsConsistent (Basis.singleton 0 (.var 0)).toFormulas :=
    (isConsistent_iff _).mpr ⟨.atom (.var 1) (.var 1), fun hp ↦ hnot1 (lcl_soundness.{0} hp)⟩
  refine ⟨hconsEmpty, hconsSingle, ?_, ?_, ?_, ?_, hnotK⟩
  · rw [eqTermModel_satisfies_atom]
    exact (mem_eqTermStructure_A _ _).mpr ((proves_iff _ _).mpr ⟨Deriv.ax (.ax3 (.var 0))⟩)
  · rw [eqTermModel_satisfies_atom]
    exact fun h ↦ hnotProvesK ((mem_eqTermStructure_A _ _).mp h)
  · exact (clCanonicalModel_satisfies_atom_iff _ _ _).mpr
      ((clEqProves_def _ _ _).mpr (CLEqDeriv.var (Basis.singleton_apply_self 0 (.var 0))))
  · rw [clCanonicalModel_satisfies_atom_iff]
    exact fun h ↦ hnot1 (clEq_soundness.{0} h)

end Papers.arxiv_2212_06675
