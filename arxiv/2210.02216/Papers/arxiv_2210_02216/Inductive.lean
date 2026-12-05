module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhiguang Zhao, "Correspondence Theory for Modal Fairtlough-Mendler Semantics of Intuitionistic
Modal Logic", arXiv:2210.02216, https://arxiv.org/abs/2210.02216. Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Order.Defs.Unbundled
public import Papers.arxiv_2210_02216.Semantics

/-!
# Inductive Formulas, the $\mathsf{ALBA}$ Rules, and Soundness on Modal FM Frames

This module formalizes Section 6 (Inductive formulas), the rules of Section 7 (The Algorithm
$\mathsf{ALBA}$), and the rule-level soundness theorems of Section 9 (Propositions
`prop:Soundness:stage:1`, `bProp:Stage:2`, and `bProp:Ackermann`) of `arXiv:2210.02216`,
bridging dependence orders $<_\Omega$ to Mathlib's `IsStrictOrder`.

## Main declarations

- `Papers.arxiv_2210_02216.IsDependenceOrder`: dependence orders $<_\Omega$ on propositional
  variables via `IsStrictOrder P ltOmega`, with `IsDependenceOrder.irrefl`,
  `IsDependenceOrder.trans`, and `isDependenceOrder_iff_irrefl_trans`.
- `Papers.arxiv_2210_02216.BasicFormula.IsPosFormula`,
  `Papers.arxiv_2210_02216.BasicFormula.IsPIA`,
  `Papers.arxiv_2210_02216.BasicFormula.IsInductiveAnt`,
  `Papers.arxiv_2210_02216.BasicFormula.IsInductiveSuc`,
  `Papers.arxiv_2210_02216.BasicFormula.IsOmegaInductive`,
  `Papers.arxiv_2210_02216.BasicFormula.IsInductive`: exact syntactic predicates for
  $\mathsf{POS}_A$, $\mathsf{PIA}_p$, $\mathsf{Ant}$, $\mathsf{Suc}$, $\Omega$-inductive
  formulas, and inductive formulas in the basic language $\mathcal{L}$.
- Stage 1 distribution equivalences and splitting / first-approximation soundness
  (`validOn_and_or_left`, `validOn_and_or_right`, `validOn_box_and`, `validOn_or_and_left`,
  `validOn_or_and_right`, `validOn_imp_and`, `validOn_le_and_iff`, `validOn_or_le_iff`,
  `validOn_firstApprox_iff`).
- Stage 2 rule soundness (`validOn_quasi_concl_and_iff`, `validOn_quasi_prem_and_iff`,
  `validOn_quasi_concl_or_iff`, `validOn_quasi_prem_or_iff`, `validOn_quasi_concl_box_iff`,
  `validOn_quasi_prem_box_iff`, `validOn_quasi_concl_imp_iff`, `validOn_quasi_prem_imp_iff`,
  `validOn_quasi_approx_iff`, `validOn_quasi_delete_prem_top_iff`,
  `validOn_quasi_delete_concl_top_iff`).
- Right-handed Ackermann rule soundness `Papers.arxiv_2210_02216.validOn_rightAckermann_iff`
  in full $(n, m)$-ary generality (including $n = 0$, where $\theta = \bot$).

## Source correspondence

All references are to `Bi_Relational.tex`:
- Section 6 (, lines 469–498): `IsDependenceOrder`,
  `BasicFormula.IsPosFormula`, `BasicFormula.IsPIA`, `BasicFormula.IsInductiveAnt`,
  `BasicFormula.IsInductiveSuc`, `BasicFormula.IsOmegaInductive`, `BasicFormula.IsInductive`.
- Section 7 (, lines 500–583) & Section 9 (,
  lines 671–777):
  - : Stage 1 distribution, splitting, and first-approximation
    bidirectional frame-validity equivalences.
  - : Stage 2 splitting, residuation, approximation, and deleting
    bidirectional frame-validity equivalences.
  - : `validOn_rightAckermann_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_02216

universe u v w

/-! ### Syntactic hierarchy of inductive formulas -/

/-- A *dependence order* $<_\Omega$ on propositional variables `P` is a strict order
(`IsStrictOrder`, i.e., an irreflexive and transitive binary relation). -/
def IsDependenceOrder {P : Type u} (ltOmega : P → P → Prop) : Prop :=
  IsStrictOrder P ltOmega

/-- Definitional expansion of `IsDependenceOrder`. -/
lemma isDependenceOrder_def {P : Type u} (ltOmega : P → P → Prop) :
    IsDependenceOrder ltOmega = IsStrictOrder P ltOmega := by rfl

@[simp, grind =]
lemma isDependenceOrder_iff {P : Type u} (ltOmega : P → P → Prop) :
    IsDependenceOrder ltOmega ↔ IsStrictOrder P ltOmega := Iff.rfl

/-- Irreflexivity of a dependence order `<_Ω`. -/
lemma IsDependenceOrder.irrefl {P : Type u} {ltOmega : P → P → Prop}
    (h : IsDependenceOrder ltOmega) (p : P) : ¬ ltOmega p p :=
  h.toIrrefl.irrefl p

/-- Transitivity of a dependence order `<_Ω`. -/
lemma IsDependenceOrder.trans {P : Type u} {ltOmega : P → P → Prop}
    (h : IsDependenceOrder ltOmega) {p q r : P} (hpq : ltOmega p q) (hqr : ltOmega q r) :
    ltOmega p r :=
  h.toIsTrans.trans p q r hpq hqr

/-- Equivalence between `IsDependenceOrder` and explicit irreflexivity + transitivity. -/
theorem isDependenceOrder_iff_irrefl_trans {P : Type u} (ltOmega : P → P → Prop) :
    IsDependenceOrder ltOmega ↔
      (∀ p : P, ¬ ltOmega p p) ∧ (∀ p q r : P, ltOmega p q → ltOmega q r → ltOmega p r) := by
  constructor
  · intro h
    exact ⟨fun p ↦ h.irrefl p, fun _ _ _ h1 h2 ↦ h.trans h1 h2⟩
  · rintro ⟨hirr, htr⟩
    exact { irrefl := hirr, trans := fun _ _ _ ↦ htr _ _ _ }

namespace BasicFormula

variable {P : Type u}

/-- Positive formulas $\mathsf{POS}_A$ with variables in $A \subseteq P$:
$\mathsf{POS}_A ::= p \mid \bot \mid \top \mid \Box \mathsf{POS}_A \mid
\mathsf{POS}_A \land \mathsf{POS}_A \mid \mathsf{POS}_A \lor \mathsf{POS}_A$ for $p \in A$. -/
inductive IsPosFormula (A : Set P) : BasicFormula P → Prop
  | prop {p : P} (hp : p ∈ A) : IsPosFormula A (.prop p)
  | bot : IsPosFormula A .bot
  | top : IsPosFormula A .top
  | box {φ : BasicFormula P} (hφ : IsPosFormula A φ) : IsPosFormula A (.box φ)
  | and {φ ψ : BasicFormula P} (hφ : IsPosFormula A φ) (hψ : IsPosFormula A ψ) :
      IsPosFormula A (.and φ ψ)
  | or {φ ψ : BasicFormula P} (hφ : IsPosFormula A φ) (hψ : IsPosFormula A ψ) :
      IsPosFormula A (.or φ ψ)

/-- Monotonicity of `IsPosFormula` in the allowed variable set `A`. -/
lemma IsPosFormula.mono {A B : Set P} (hAB : A ⊆ B) {φ : BasicFormula P}
    (hφ : φ.IsPosFormula A) : φ.IsPosFormula B := by
  induction hφ with
  | prop hp => exact .prop (hAB hp)
  | bot => exact .bot
  | top => exact .top
  | box _ ih => exact .box ih
  | and _ _ ih1 ih2 => exact .and ih1 ih2
  | or _ _ ih1 ih2 => exact .or ih1 ih2

/-- Only variables from `A` occur in `(φ.toFormula)` when `φ.IsPosFormula A`. -/
lemma IsPosFormula.hasProp_mem {N : Type v} {A : Set P} {φ : BasicFormula P}
    (hφ : φ.IsPosFormula A) {q : P} (hq : (φ.toFormula (N := N)).HasProp q) : q ∈ A := by
  induction hφ with
  | prop hp =>
    simp only [toFormula_prop, Formula.hasProp_prop] at hq
    rwa [← hq]
  | bot => simp at hq
  | top => simp at hq
  | box _ ih =>
    simp only [toFormula_box, Formula.hasProp_box] at hq
    exact ih hq
  | and _ _ ih1 ih2 =>
    simp only [toFormula_and, Formula.hasProp_and] at hq
    rcases hq with hq | hq
    · exact ih1 hq
    · exact ih2 hq
  | or _ _ ih1 ih2 =>
    simp only [toFormula_or, Formula.hasProp_or] at hq
    rcases hq with hq | hq
    · exact ih1 hq
    · exact ih2 hq

/-- Every positive formula $\mathsf{POS}_A$ is positive in every propositional variable $q$. -/
lemma IsPosFormula.isPosIn {N : Type v} {A : Set P} {φ : BasicFormula P}
    (hφ : φ.IsPosFormula A) (q : P) : (φ.toFormula (N := N)).IsPosIn q := by
  induction hφ with
  | prop _ => simp
  | bot => simp
  | top => simp
  | box _ ih => simp [ih]
  | and _ _ ih1 ih2 => simp [ih1, ih2]
  | or _ _ ih1 ih2 => simp [ih1, ih2]

/-- $\mathsf{PIA}_p$ formulas with main variable $p$ with respect to $<_\Omega$:
$\mathsf{PIA}_p ::= p \mid \bot \mid \top \mid \Box \mathsf{PIA}_p \mid
\mathsf{POS}_{A_p} \to \mathsf{PIA}_p$ where $A_p = \{q \in P \mid q <_\Omega p\}$. -/
inductive IsPIA (ltOmega : P → P → Prop) (p : P) : BasicFormula P → Prop
  | prop : IsPIA ltOmega p (.prop p)
  | bot : IsPIA ltOmega p .bot
  | top : IsPIA ltOmega p .top
  | box {φ : BasicFormula P} (hφ : IsPIA ltOmega p φ) : IsPIA ltOmega p (.box φ)
  | imp {α φ : BasicFormula P} (hα : IsPosFormula {q | ltOmega q p} α)
      (hφ : IsPIA ltOmega p φ) : IsPIA ltOmega p (.imp α φ)

/-- Inductive antecedents $\mathsf{Ant}$ with respect to $<_\Omega$:
$\mathsf{Ant} ::= \mathsf{PIA}_p \mid \mathsf{Ant} \land \mathsf{Ant} \mid
\mathsf{Ant} \lor \mathsf{Ant}$. -/
inductive IsInductiveAnt (ltOmega : P → P → Prop) : BasicFormula P → Prop
  | pia (p : P) {φ : BasicFormula P} (hφ : IsPIA ltOmega p φ) : IsInductiveAnt ltOmega φ
  | and {φ ψ : BasicFormula P} (hφ : IsInductiveAnt ltOmega φ) (hψ : IsInductiveAnt ltOmega ψ) :
      IsInductiveAnt ltOmega (.and φ ψ)
  | or {φ ψ : BasicFormula P} (hφ : IsInductiveAnt ltOmega φ) (hψ : IsInductiveAnt ltOmega ψ) :
      IsInductiveAnt ltOmega (.or φ ψ)

/-- Inductive succedents $\mathsf{Suc}$ with respect to $<_\Omega$:
$\mathsf{Suc} ::= \mathsf{POS}_P \mid \mathsf{PIA}_q \to \mathsf{Suc} \mid
\Box \mathsf{Suc} \mid \mathsf{Suc} \land \mathsf{Suc}$. -/
inductive IsInductiveSuc (ltOmega : P → P → Prop) : BasicFormula P → Prop
  | pos {φ : BasicFormula P} (hφ : IsPosFormula Set.univ φ) : IsInductiveSuc ltOmega φ
  | imp (q : P) {α ψ : BasicFormula P} (hα : IsPIA ltOmega q α) (hψ : IsInductiveSuc ltOmega ψ) :
      IsInductiveSuc ltOmega (.imp α ψ)
  | box {ψ : BasicFormula P} (hψ : IsInductiveSuc ltOmega ψ) : IsInductiveSuc ltOmega (.box ψ)
  | and {ψ₁ ψ₂ : BasicFormula P} (h₁ : IsInductiveSuc ltOmega ψ₁)
      (h₂ : IsInductiveSuc ltOmega ψ₂) : IsInductiveSuc ltOmega (.and ψ₁ ψ₂)

/-- An *$\Omega$-inductive formula* is a formula of the form $\mathsf{Ant} \to \mathsf{Suc}$
with respect to a dependence order $<_\Omega$. -/
def IsOmegaInductive (ltOmega : P → P → Prop) (θ : BasicFormula P) : Prop :=
  IsDependenceOrder ltOmega ∧
    ∃ φ ψ : BasicFormula P, θ = .imp φ ψ ∧ φ.IsInductiveAnt ltOmega ∧ ψ.IsInductiveSuc ltOmega

/-- Definitional expansion of `BasicFormula.IsOmegaInductive`. -/
lemma isOmegaInductive_def (ltOmega : P → P → Prop) (θ : BasicFormula P) :
    θ.IsOmegaInductive ltOmega = (IsDependenceOrder ltOmega ∧
      ∃ φ ψ : BasicFormula P, θ = .imp φ ψ ∧
        φ.IsInductiveAnt ltOmega ∧ ψ.IsInductiveSuc ltOmega) := by rfl

@[simp, grind =]
lemma isOmegaInductive_iff (ltOmega : P → P → Prop) (θ : BasicFormula P) :
    θ.IsOmegaInductive ltOmega ↔ IsDependenceOrder ltOmega ∧
      ∃ φ ψ : BasicFormula P, θ = .imp φ ψ ∧
        φ.IsInductiveAnt ltOmega ∧ ψ.IsInductiveSuc ltOmega := Iff.rfl

/-- An *inductive formula* is an $\Omega$-inductive formula for some dependence order $<_\Omega$.
-/
def IsInductive (θ : BasicFormula P) : Prop :=
  ∃ ltOmega : P → P → Prop, θ.IsOmegaInductive ltOmega

/-- Definitional expansion of `BasicFormula.IsInductive`. -/
lemma isInductive_def (θ : BasicFormula P) :
    θ.IsInductive = (∃ ltOmega : P → P → Prop, θ.IsOmegaInductive ltOmega) := by rfl

@[simp, grind =]
lemma isInductive_iff (θ : BasicFormula P) :
    θ.IsInductive ↔ ∃ ltOmega : P → P → Prop, θ.IsOmegaInductive ltOmega := Iff.rfl

/-- Example check: the modal axiom $\mathsf{T}$ ($\Box p \to p$) is an inductive formula. -/
theorem isInductive_axiomT (p : P) :
    (BasicFormula.imp (.box (.prop p)) (.prop p)).IsInductive := by
  refine ⟨fun _ _ ↦ False, { irrefl := fun _ h ↦ h, trans := fun _ _ _ h _ ↦ h },
    .box (.prop p), .prop p, rfl, ?_, ?_⟩
  · exact .pia p (.box .prop)
  · exact .pos (.prop trivial)

end BasicFormula

/-! ### Soundness of Stage 1 rules -/

section Stage1Soundness

variable {X : Type w} {P : Type u} {N : Type v}

/-- Bidirectional equivalence formula $(\varphi \to \psi) \land (\psi \to \varphi)$ in
$\mathcal{L}^{+}$. -/
def Formula.iffForm (φ ψ : Formula P N) : Formula P N :=
  .and (.imp φ ψ) (.imp ψ φ)

/-- Global truth of `φ.iffForm ψ` in a modal FM model is equivalent to equality of evaluations
in $\mathbb{H}_{\mathsf{RO}_{12}}$. -/
theorem Formula.globallyTrue_iffForm_iff (M : FMModel X P N) (φ ψ : Formula P N) :
    (φ.iffForm ψ).GloballyTrue M ↔ φ.evalRO12 M = ψ.evalRO12 M := by
  rw [globallyTrue_iff_evalRO12_eq_top]
  simp only [iffForm, Formula.evalRO12_and, Formula.evalRO12_imp, inf_eq_top_iff, himp_eq_top_iff]
  exact le_antisymm_iff.symm

/-- Distribution of conjunction over disjunction on the left in $\mathbb{H}_{\mathsf{RO}_{12}}$:
$\llbracket (\alpha \lor \beta) \land \gamma \rrbracket =
\llbracket (\alpha \land \gamma) \lor (\beta \land \gamma) \rrbracket$. -/
theorem evalRO12_or_and_right (M : FMModel X P N) (α β γ : Formula P N) :
    ((α.or β).and γ).evalRO12 M = ((α.and γ).or (β.and γ)).evalRO12 M := by
  simp only [Formula.evalRO12_and, Formula.evalRO12_or]
  exact inf_sup_right (α.evalRO12 M) (β.evalRO12 M) (γ.evalRO12 M)

/-- Frame validity of $(\alpha \lor \beta) \land \gamma \leftrightarrow
(\alpha \land \gamma) \lor (\beta \land \gamma)$. -/
theorem validOn_and_or_left (F : FMModalFrame X) (α β γ : Formula P N) :
    (((α.or β).and γ).iffForm ((α.and γ).or (β.and γ))).ValidOn F := by
  rw [Formula.validOn_iff]
  intro V
  exact (Formula.globallyTrue_iffForm_iff ⟨F, V⟩ _ _).mpr (evalRO12_or_and_right ⟨F, V⟩ α β γ)

/-- Distribution of conjunction over disjunction on the right in $\mathbb{H}_{\mathsf{RO}_{12}}$:
$\llbracket \alpha \land (\beta \lor \gamma) \rrbracket =
\llbracket (\alpha \land \beta) \lor (\alpha \land \gamma) \rrbracket$. -/
theorem evalRO12_and_or_left (M : FMModel X P N) (α β γ : Formula P N) :
    (α.and (β.or γ)).evalRO12 M = ((α.and β).or (α.and γ)).evalRO12 M := by
  simp only [Formula.evalRO12_and, Formula.evalRO12_or]
  exact inf_sup_left (α.evalRO12 M) (β.evalRO12 M) (γ.evalRO12 M)

/-- Frame validity of $\alpha \land (\beta \lor \gamma) \leftrightarrow
(\alpha \land \beta) \lor (\alpha \land \gamma)$. -/
theorem validOn_and_or_right (F : FMModalFrame X) (α β γ : Formula P N) :
    ((α.and (β.or γ)).iffForm ((α.and β).or (α.and γ))).ValidOn F := by
  rw [Formula.validOn_iff]
  intro V
  exact (Formula.globallyTrue_iffForm_iff ⟨F, V⟩ _ _).mpr (evalRO12_and_or_left ⟨F, V⟩ α β γ)

/-- Distribution of $\Box$ over conjunction in $\mathbb{H}_{\mathsf{RO}_{12}}$:
$\llbracket \Box(\alpha \land \beta) \rrbracket =
\llbracket \Box \alpha \land \Box \beta \rrbracket$. -/
theorem evalRO12_box_and (M : FMModel X P N) (α β : Formula P N) :
    (Formula.box (α.and β)).evalRO12 M = ((Formula.box α).and (Formula.box β)).evalRO12 M := by
  simp only [Formula.evalRO12_box, Formula.evalRO12_and, ← FMModalFrame.toHeytingAlgebraWithOp_box]
  exact M.frame.toHeytingAlgebraWithOp.map_inf (α.evalRO12 M) (β.evalRO12 M)

/-- Frame validity of $\Box(\alpha \land \beta) \leftrightarrow \Box \alpha \land \Box \beta$. -/
theorem validOn_box_and (F : FMModalFrame X) (α β : Formula P N) :
    ((Formula.box (α.and β)).iffForm ((Formula.box α).and (Formula.box β))).ValidOn F := by
  rw [Formula.validOn_iff]
  intro V
  exact (Formula.globallyTrue_iffForm_iff ⟨F, V⟩ _ _).mpr (evalRO12_box_and ⟨F, V⟩ α β)

/-- Distribution of disjunction over conjunction on the left in $\mathbb{H}_{\mathsf{RO}_{12}}$:
$\llbracket (\alpha \land \beta) \lor \gamma \rrbracket =
\llbracket (\alpha \lor \gamma) \land (\beta \lor \gamma) \rrbracket$. -/
theorem evalRO12_and_or_distrib_right (M : FMModel X P N) (α β γ : Formula P N) :
    ((α.and β).or γ).evalRO12 M = ((α.or γ).and (β.or γ)).evalRO12 M := by
  simp only [Formula.evalRO12_or, Formula.evalRO12_and]
  exact sup_inf_right (α.evalRO12 M) (β.evalRO12 M) (γ.evalRO12 M)

/-- Frame validity of $(\alpha \land \beta) \lor \gamma \leftrightarrow
(\alpha \lor \gamma) \land (\beta \lor \gamma)$. -/
theorem validOn_or_and_left (F : FMModalFrame X) (α β γ : Formula P N) :
    (((α.and β).or γ).iffForm ((α.or γ).and (β.or γ))).ValidOn F := by
  rw [Formula.validOn_iff]
  intro V
  exact (Formula.globallyTrue_iffForm_iff ⟨F, V⟩ _ _).mpr
    (evalRO12_and_or_distrib_right ⟨F, V⟩ α β γ)

/-- Distribution of disjunction over conjunction on the right in $\mathbb{H}_{\mathsf{RO}_{12}}$:
$\llbracket \alpha \lor (\beta \land \gamma) \rrbracket =
\llbracket (\alpha \lor \beta) \land (\alpha \lor \gamma) \rrbracket$. -/
theorem evalRO12_or_and_distrib_left (M : FMModel X P N) (α β γ : Formula P N) :
    (α.or (β.and γ)).evalRO12 M = ((α.or β).and (α.or γ)).evalRO12 M := by
  simp only [Formula.evalRO12_or, Formula.evalRO12_and]
  exact sup_inf_left (α.evalRO12 M) (β.evalRO12 M) (γ.evalRO12 M)

/-- Frame validity of $\alpha \lor (\beta \land \gamma) \leftrightarrow
(\alpha \lor \beta) \land (\alpha \lor \gamma)$. -/
theorem validOn_or_and_right (F : FMModalFrame X) (α β γ : Formula P N) :
    ((α.or (β.and γ)).iffForm ((α.or β).and (α.or γ))).ValidOn F := by
  rw [Formula.validOn_iff]
  intro V
  exact (Formula.globallyTrue_iffForm_iff ⟨F, V⟩ _ _).mpr
    (evalRO12_or_and_distrib_left ⟨F, V⟩ α β γ)

/-- Distribution of implication over conjunction in $\mathbb{H}_{\mathsf{RO}_{12}}$:
$\llbracket \alpha \to (\beta \land \gamma) \rrbracket =
\llbracket (\alpha \to \beta) \land (\alpha \to \gamma) \rrbracket$. -/
theorem evalRO12_imp_and (M : FMModel X P N) (α β γ : Formula P N) :
    (α.imp (β.and γ)).evalRO12 M = ((α.imp β).and (α.imp γ)).evalRO12 M := by
  simp only [Formula.evalRO12_imp, Formula.evalRO12_and]
  exact himp_inf_distrib (α.evalRO12 M) (β.evalRO12 M) (γ.evalRO12 M)

/-- Frame validity of $(\alpha \to \beta \land \gamma) \leftrightarrow
(\alpha \to \beta) \land (\alpha \to \gamma)$. -/
theorem validOn_imp_and (F : FMModalFrame X) (α β γ : Formula P N) :
    ((α.imp (β.and γ)).iffForm ((α.imp β).and (α.imp γ))).ValidOn F := by
  rw [Formula.validOn_iff]
  intro V
  exact (Formula.globallyTrue_iffForm_iff ⟨F, V⟩ _ _).mpr (evalRO12_imp_and ⟨F, V⟩ α β γ)

/-- Model-level splitting for right-hand conjunction:
$\mathbb{M} \Vdash \alpha \le \beta \land \gamma \iff
\mathbb{M} \Vdash \alpha \le \beta \land \mathbb{M} \Vdash \alpha \le \gamma$. -/
theorem globallyTrue_le_and_iff (M : FMModel X P N) (α β γ : Formula P N) :
    (Inequality.mk α (β.and γ)).GloballyTrue M ↔
      (Inequality.mk α β).GloballyTrue M ∧ (Inequality.mk α γ).GloballyTrue M := by
  simp only [Inequality.globallyTrue_iff_evalRO12_le, Formula.evalRO12_and, le_inf_iff]

/-- Model-level splitting for left-hand disjunction:
$\mathbb{M} \Vdash \alpha \lor \beta \le \gamma \iff
\mathbb{M} \Vdash \alpha \le \gamma \land \mathbb{M} \Vdash \beta \le \gamma$. -/
theorem globallyTrue_or_le_iff (M : FMModel X P N) (α β γ : Formula P N) :
    (Inequality.mk (α.or β) γ).GloballyTrue M ↔
      (Inequality.mk α γ).GloballyTrue M ∧ (Inequality.mk β γ).GloballyTrue M := by
  simp only [Inequality.globallyTrue_iff_evalRO12_le, Formula.evalRO12_or, sup_le_iff]

/-- Frame-level splitting rule for right-hand conjunction:
$\mathbb{F} \Vdash \alpha \le \beta \land \gamma \iff
\mathbb{F} \Vdash \alpha \le \beta \land \mathbb{F} \Vdash \alpha \le \gamma$. -/
theorem validOn_le_and_iff (F : FMModalFrame X) (α β γ : Formula P N) :
    (Inequality.mk α (β.and γ)).ValidOn F ↔
      (Inequality.mk α β).ValidOn F ∧ (Inequality.mk α γ).ValidOn F := by
  simp only [Inequality.validOn_iff, globallyTrue_le_and_iff, forall_and]

/-- Frame-level splitting rule for left-hand disjunction:
$\mathbb{F} \Vdash \alpha \lor \beta \le \gamma \iff
\mathbb{F} \Vdash \alpha \le \gamma \land \mathbb{F} \Vdash \beta \le \gamma$. -/
theorem validOn_or_le_iff (F : FMModalFrame X) (α β γ : Formula P N) :
    (Inequality.mk (α.or β) γ).ValidOn F ↔
      (Inequality.mk α γ).ValidOn F ∧ (Inequality.mk β γ).ValidOn F := by
  simp only [Inequality.validOn_iff, globallyTrue_or_le_iff, forall_and]

/-- First-approximation soundness: if nominal `i₀` does not occur in `φ` or `ψ`, then
$\mathbb{F} \Vdash \varphi \le \psi \iff
\mathbb{F} \Vdash (\nomi_0 \le \varphi \Rightarrow \nomi_0 \le \psi)$. -/
theorem validOn_firstApprox_iff (F : FMModalFrame X)
    {i₀ : N} {φ ψ : Formula P N} (hφ : ¬ φ.HasNom i₀) (hψ : ¬ ψ.HasNom i₀) :
    (Inequality.mk φ ψ).ValidOn F ↔
      (QuasiInequality.mk [Inequality.mk (.nom i₀) φ] (Inequality.mk (.nom i₀) ψ)).ValidOn F := by
  classical
  simp only [Inequality.validOn_iff, QuasiInequality.validOn_iff, QuasiInequality.globallyTrue_iff]
  constructor
  · intro h V hprem
    have h1 := (Inequality.globallyTrue_iff_evalRO12_le ⟨F, V⟩ _).mp
      (hprem (Inequality.mk (.nom i₀) φ) (by simp))
    have h2 := (Inequality.globallyTrue_iff_evalRO12_le ⟨F, V⟩ _).mp (h V)
    exact (Inequality.globallyTrue_iff_evalRO12_le ⟨F, V⟩ _).mpr (h1.trans h2)
  · intro h V
    rw [Inequality.globallyTrue_iff_evalRO12_le, F.ro12_eq_sSup_nomBelow (φ.evalRO12 ⟨F, V⟩)]
    refine sSup_le ?_
    rintro Z ⟨hZ, hxle⟩
    rw [FMModalFrame.mem_nomSet] at hZ
    obtain ⟨x, rfl⟩ := hZ
    let V' := V.updateNom i₀ x
    have hφeq : φ.evalRO12 ⟨F, V'⟩ = φ.evalRO12 ⟨F, V⟩ :=
      Formula.evalRO12_updateNom_of_not_hasNom V hφ
    have hψeq : ψ.evalRO12 ⟨F, V'⟩ = ψ.evalRO12 ⟨F, V⟩ :=
      Formula.evalRO12_updateNom_of_not_hasNom V hψ
    have hnom : (Formula.nom i₀).evalRO12 ⟨F, V'⟩ = F.ro12Closure {x} := by
      simp only [Formula.evalRO12_nom, Valuation.nomVal_apply, Valuation.updateNom_self, V']
    have hprem : ∀ ineq ∈ [Inequality.mk (.nom i₀) φ], ineq.GloballyTrue ⟨F, V'⟩ := by
      rintro ineq hi
      simp only [List.mem_singleton] at hi
      subst hi
      rw [Inequality.globallyTrue_iff_evalRO12_le, hnom, hφeq]
      exact hxle
    have hconcl := (Inequality.globallyTrue_iff_evalRO12_le ⟨F, V'⟩ _).mp (h V' hprem)
    rwa [hnom, hψeq] at hconcl

end Stage1Soundness

/-! ### Soundness of Stage 2 rules and the right-handed Ackermann rule -/

section Stage2Soundness

variable {X : Type w} {P : Type u} {N : Type v}

/-- Model-level residuation for $\Box$ and $\Diamondblack$:
$\mathbb{M} \Vdash \alpha \le \Box \beta \iff \mathbb{M} \Vdash \Diamondblack \alpha \le \beta$. -/
theorem globallyTrue_le_box_iff (M : FMModel X P N) (α β : Formula P N) :
    (Inequality.mk α (.box β)).GloballyTrue M ↔
      (Inequality.mk (.blackDia α) β).GloballyTrue M := by
  simp only [Inequality.globallyTrue_iff_evalRO12_le, Formula.evalRO12_box,
    Formula.evalRO12_blackDia]
  exact (M.frame.galoisConnection_blackDiamondRO12_boxRO12 (α.evalRO12 M) (β.evalRO12 M)).symm

/-- Model-level residuation for $\to$ and $\land$:
$\mathbb{M} \Vdash \alpha \le \beta \to \gamma \iff
\mathbb{M} \Vdash \alpha \land \beta \le \gamma$. -/
theorem globallyTrue_le_imp_iff (M : FMModel X P N) (α β γ : Formula P N) :
    (Inequality.mk α (β.imp γ)).GloballyTrue M ↔
      (Inequality.mk (α.and β) γ).GloballyTrue M := by
  simp only [Inequality.globallyTrue_iff_evalRO12_le, Formula.evalRO12_imp, Formula.evalRO12_and,
    le_himp_iff]

/-- Stage 2 conclusion conjunction splitting:
$\mathbb{F} \Vdash (\mathsf{S} \Rightarrow \alpha \le \beta \land \gamma) \iff
\mathbb{F} \Vdash (\mathsf{S} \Rightarrow \alpha \le \beta) \land
\mathbb{F} \Vdash (\mathsf{S} \Rightarrow \alpha \le \gamma)$. -/
theorem validOn_quasi_concl_and_iff (F : FMModalFrame X) (S : List (Inequality P N))
    (α β γ : Formula P N) :
    (QuasiInequality.mk S ⟨α, β.and γ⟩).ValidOn F ↔
      (QuasiInequality.mk S ⟨α, β⟩).ValidOn F ∧ (QuasiInequality.mk S ⟨α, γ⟩).ValidOn F := by
  simp only [QuasiInequality.validOn_iff, QuasiInequality.globallyTrue_iff,
    globallyTrue_le_and_iff]
  exact ⟨fun h ↦ ⟨fun V hS ↦ (h V hS).1, fun V hS ↦ (h V hS).2⟩,
    fun ⟨h1, h2⟩ V hS ↦ ⟨h1 V hS, h2 V hS⟩⟩

/-- Stage 2 premise conjunction splitting:
$\mathbb{F} \Vdash (\mathsf{S} \ \&\ \alpha \le \beta \land \gamma \Rightarrow c) \iff
\mathbb{F} \Vdash (\mathsf{S} \ \&\ \alpha \le \beta \ \&\ \alpha \le \gamma \Rightarrow c)$. -/
theorem validOn_quasi_prem_and_iff (F : FMModalFrame X) (S : List (Inequality P N))
    (α β γ : Formula P N) (c : Inequality P N) :
    (QuasiInequality.mk (⟨α, β.and γ⟩ :: S) c).ValidOn F ↔
      (QuasiInequality.mk (⟨α, β⟩ :: ⟨α, γ⟩ :: S) c).ValidOn F := by
  simp only [QuasiInequality.validOn_iff, QuasiInequality.globallyTrue_iff, List.mem_cons,
    forall_eq_or_imp, globallyTrue_le_and_iff, and_assoc]

/-- Stage 2 conclusion disjunction splitting:
$\mathbb{F} \Vdash (\mathsf{S} \Rightarrow \alpha \lor \beta \le \gamma) \iff
\mathbb{F} \Vdash (\mathsf{S} \Rightarrow \alpha \le \gamma) \land
\mathbb{F} \Vdash (\mathsf{S} \Rightarrow \beta \le \gamma)$. -/
theorem validOn_quasi_concl_or_iff (F : FMModalFrame X) (S : List (Inequality P N))
    (α β γ : Formula P N) :
    (QuasiInequality.mk S ⟨α.or β, γ⟩).ValidOn F ↔
      (QuasiInequality.mk S ⟨α, γ⟩).ValidOn F ∧ (QuasiInequality.mk S ⟨β, γ⟩).ValidOn F := by
  simp only [QuasiInequality.validOn_iff, QuasiInequality.globallyTrue_iff,
    globallyTrue_or_le_iff]
  exact ⟨fun h ↦ ⟨fun V hS ↦ (h V hS).1, fun V hS ↦ (h V hS).2⟩,
    fun ⟨h1, h2⟩ V hS ↦ ⟨h1 V hS, h2 V hS⟩⟩

/-- Stage 2 premise disjunction splitting:
$\mathbb{F} \Vdash (\mathsf{S} \ \&\ \alpha \lor \beta \le \gamma \Rightarrow c) \iff
\mathbb{F} \Vdash (\mathsf{S} \ \&\ \alpha \le \gamma \ \&\ \beta \le \gamma \Rightarrow c)$. -/
theorem validOn_quasi_prem_or_iff (F : FMModalFrame X) (S : List (Inequality P N))
    (α β γ : Formula P N) (c : Inequality P N) :
    (QuasiInequality.mk (⟨α.or β, γ⟩ :: S) c).ValidOn F ↔
      (QuasiInequality.mk (⟨α, γ⟩ :: ⟨β, γ⟩ :: S) c).ValidOn F := by
  simp only [QuasiInequality.validOn_iff, QuasiInequality.globallyTrue_iff, List.mem_cons,
    forall_eq_or_imp, globallyTrue_or_le_iff, and_assoc]

/-- Stage 2 conclusion $\Box$-residuation:
$\mathbb{F} \Vdash (\mathsf{S} \Rightarrow \alpha \le \Box \beta) \iff
\mathbb{F} \Vdash (\mathsf{S} \Rightarrow \Diamondblack \alpha \le \beta)$. -/
theorem validOn_quasi_concl_box_iff (F : FMModalFrame X) (S : List (Inequality P N))
    (α β : Formula P N) :
    (QuasiInequality.mk S ⟨α, .box β⟩).ValidOn F ↔
      (QuasiInequality.mk S ⟨.blackDia α, β⟩).ValidOn F := by
  simp only [QuasiInequality.validOn_iff, QuasiInequality.globallyTrue_iff,
    globallyTrue_le_box_iff]

/-- Stage 2 premise $\Box$-residuation:
$\mathbb{F} \Vdash (\mathsf{S} \ \&\ \alpha \le \Box \beta \Rightarrow c) \iff
\mathbb{F} \Vdash (\mathsf{S} \ \&\ \Diamondblack \alpha \le \beta \Rightarrow c)$. -/
theorem validOn_quasi_prem_box_iff (F : FMModalFrame X) (S : List (Inequality P N))
    (α β : Formula P N) (c : Inequality P N) :
    (QuasiInequality.mk (⟨α, .box β⟩ :: S) c).ValidOn F ↔
      (QuasiInequality.mk (⟨.blackDia α, β⟩ :: S) c).ValidOn F := by
  simp only [QuasiInequality.validOn_iff, QuasiInequality.globallyTrue_iff, List.mem_cons,
    forall_eq_or_imp, globallyTrue_le_box_iff]

/-- Stage 2 conclusion $\to$-residuation:
$\mathbb{F} \Vdash (\mathsf{S} \Rightarrow \alpha \le \beta \to \gamma) \iff
\mathbb{F} \Vdash (\mathsf{S} \Rightarrow \alpha \land \beta \le \gamma)$. -/
theorem validOn_quasi_concl_imp_iff (F : FMModalFrame X) (S : List (Inequality P N))
    (α β γ : Formula P N) :
    (QuasiInequality.mk S ⟨α, β.imp γ⟩).ValidOn F ↔
      (QuasiInequality.mk S ⟨α.and β, γ⟩).ValidOn F := by
  simp only [QuasiInequality.validOn_iff, QuasiInequality.globallyTrue_iff,
    globallyTrue_le_imp_iff]

/-- Stage 2 premise $\to$-residuation:
$\mathbb{F} \Vdash (\mathsf{S} \ \&\ \alpha \le \beta \to \gamma \Rightarrow c) \iff
\mathbb{F} \Vdash (\mathsf{S} \ \&\ \alpha \land \beta \le \gamma \Rightarrow c)$. -/
theorem validOn_quasi_prem_imp_iff (F : FMModalFrame X) (S : List (Inequality P N))
    (α β γ : Formula P N) (c : Inequality P N) :
    (QuasiInequality.mk (⟨α, β.imp γ⟩ :: S) c).ValidOn F ↔
      (QuasiInequality.mk (⟨α.and β, γ⟩ :: S) c).ValidOn F := by
  simp only [QuasiInequality.validOn_iff, QuasiInequality.globallyTrue_iff, List.mem_cons,
    forall_eq_or_imp, globallyTrue_le_imp_iff]

/-- Stage 2 approximation rule soundness: when the nominal `i` does not occur in the system
`S ⇒ φ ≤ ψ` before applying the rule,
$\mathbb{F} \Vdash (\mathsf{S} \Rightarrow \varphi \le \psi) \iff
\mathbb{F} \Vdash (\mathsf{S} \ \&\ \nomi \le \varphi \Rightarrow \nomi \le \psi)$. -/
theorem validOn_quasi_approx_iff (F : FMModalFrame X)
    {i : N} {S : List (Inequality P N)} {φ ψ : Formula P N}
    (hf : ¬ (QuasiInequality.mk S ⟨φ, ψ⟩).HasNom i) :
    (QuasiInequality.mk S ⟨φ, ψ⟩).ValidOn F ↔
      (QuasiInequality.mk (⟨.nom i, φ⟩ :: S) ⟨.nom i, ψ⟩).ValidOn F := by
  classical
  simp only [QuasiInequality.hasNom_iff, Inequality.hasNom_iff, not_or, not_exists, not_and] at hf
  have hφ : ¬ φ.HasNom i := hf.2.1
  have hψ : ¬ ψ.HasNom i := hf.2.2
  simp only [QuasiInequality.validOn_iff, QuasiInequality.globallyTrue_iff]
  constructor
  · intro h V hprems
    have hpremS : ∀ ineq ∈ S, ineq.GloballyTrue ⟨F, V⟩ :=
      fun ineq hi ↦ hprems ineq (List.mem_cons_of_mem _ hi)
    have hφψ := (Inequality.globallyTrue_iff_evalRO12_le ⟨F, V⟩ _).mp (h V hpremS)
    have hiφ := (Inequality.globallyTrue_iff_evalRO12_le ⟨F, V⟩ _).mp
      (hprems ⟨.nom i, φ⟩ List.mem_cons_self)
    exact (Inequality.globallyTrue_iff_evalRO12_le ⟨F, V⟩ _).mpr (hiφ.trans hφψ)
  · intro h V hpremS
    rw [Inequality.globallyTrue_iff_evalRO12_le, F.ro12_eq_sSup_nomBelow (φ.evalRO12 ⟨F, V⟩)]
    refine sSup_le ?_
    rintro Z ⟨hZ, hxle⟩
    rw [FMModalFrame.mem_nomSet] at hZ
    obtain ⟨x, rfl⟩ := hZ
    let V' := V.updateNom i x
    have hpremS' : ∀ ineq ∈ S, ineq.GloballyTrue ⟨F, V'⟩ := by
      intro ineq hi
      have hni := hf.1 ineq hi
      rw [Inequality.globallyTrue_iff_evalRO12_le,
        Formula.evalRO12_updateNom_of_not_hasNom V hni.1,
        Formula.evalRO12_updateNom_of_not_hasNom V hni.2]
      exact (Inequality.globallyTrue_iff_evalRO12_le ⟨F, V⟩ _).mp (hpremS ineq hi)
    have hnom : (Formula.nom i).evalRO12 ⟨F, V'⟩ = F.ro12Closure {x} := by
      simp only [Formula.evalRO12_nom, Valuation.nomVal_apply, Valuation.updateNom_self, V']
    have hφeq : φ.evalRO12 ⟨F, V'⟩ = φ.evalRO12 ⟨F, V⟩ :=
      Formula.evalRO12_updateNom_of_not_hasNom V hφ
    have hψeq : ψ.evalRO12 ⟨F, V'⟩ = ψ.evalRO12 ⟨F, V⟩ :=
      Formula.evalRO12_updateNom_of_not_hasNom V hψ
    have hprems' : ∀ ineq ∈ (⟨Formula.nom i, φ⟩ :: S), ineq.GloballyTrue ⟨F, V'⟩ := by
      intro ineq hineq
      simp only [List.mem_cons] at hineq
      rcases hineq with rfl | hi
      · rw [Inequality.globallyTrue_iff_evalRO12_le, hnom, hφeq]; exact hxle
      · exact hpremS' ineq hi
    have hconcl := (Inequality.globallyTrue_iff_evalRO12_le ⟨F, V'⟩ _).mp (h V' hprems')
    rwa [hnom, hψeq] at hconcl

/-- Stage 2 premise deleting rule:
$\mathbb{F} \Vdash (\mathsf{S} \ \&\ \alpha \le \top \Rightarrow \varphi \le \psi) \iff
\mathbb{F} \Vdash (\mathsf{S} \Rightarrow \varphi \le \psi)$. -/
theorem validOn_quasi_delete_prem_top_iff (F : FMModalFrame X) (S : List (Inequality P N))
    (α : Formula P N) (c : Inequality P N) :
    (QuasiInequality.mk (⟨α, .top⟩ :: S) c).ValidOn F ↔
      (QuasiInequality.mk S c).ValidOn F := by
  have htop : ∀ V : Valuation F P N, (Inequality.mk α .top).GloballyTrue ⟨F, V⟩ := fun V ↦
    (Inequality.globallyTrue_iff _ _).mpr fun _ _ ↦ (Formula.satisfies_top _ _).mpr trivial
  simp only [QuasiInequality.validOn_iff, QuasiInequality.globallyTrue_iff, List.mem_cons,
    forall_eq_or_imp, htop, true_and]

/-- Stage 2 conclusion deleting rule:
$\mathbb{F} \Vdash (\mathsf{S} \Rightarrow \alpha \le \top) \iff
\mathbb{F} \Vdash (\emptyset \Rightarrow \alpha \le \top)$ (both hold unconditionally). -/
theorem validOn_quasi_delete_concl_top_iff (F : FMModalFrame X) (S : List (Inequality P N))
    (α : Formula P N) :
    (QuasiInequality.mk S ⟨α, .top⟩).ValidOn F ↔
      (QuasiInequality.mk [] ⟨α, .top⟩).ValidOn F := by
  simp only [QuasiInequality.validOn_iff, QuasiInequality.globallyTrue_iff,
    Inequality.globallyTrue_iff, Formula.satisfies_top]
  exact ⟨fun _ _ _ _ _ ↦ trivial, fun _ _ _ _ _ ↦ trivial⟩

/-- Right-handed Ackermann rule soundness: let $p \in P$ be a propositional variable,
$\theta_1, \ldots, \theta_n$ be formulas in which $p$ does not occur, $\eta_j \le \iota_j$
($1 \le j \le m$) be inequalities with each $\eta_j$ positive in $p$ and each $\iota_j$ negative
in $p$, and $\varphi \le \psi$ be an inequality with $\varphi$ negative in $p$ and $\psi$ positive
in $p$. Letting $\theta = \bigvee_{k=1}^n \theta_k$ (`Formula.bigOr thetas`, defaulting to $\bot$
when $n = 0$), we have on any modal FM frame $\mathbb{F}$:
$$\mathbb{F} \Vdash \left(\bigamp_{k=1}^n (\theta_k \le p) \ \&\
  \bigamp_{j=1}^m (\eta_j \le \iota_j) \Rightarrow \varphi \le \psi\right)
  \iff \mathbb{F} \Vdash \left(\bigamp_{j=1}^m (\eta_j(\theta/p) \le \iota_j(\theta/p))
  \Rightarrow \varphi(\theta/p) \le \psi(\theta/p)\right).$$ -/
theorem validOn_rightAckermann_iff [DecidableEq P] (F : FMModalFrame X)
    (p : P) (thetas : List (Formula P N)) (otherPrems : List (Inequality P N))
    (φ ψ : Formula P N)
    (hthetas : ∀ θᵢ ∈ thetas, ¬ θᵢ.HasProp p)
    (hother : ∀ ineq ∈ otherPrems, ineq.lhs.IsPosIn p ∧ ineq.rhs.IsNegIn p)
    (hφ : φ.IsNegIn p) (hψ : ψ.IsPosIn p) :
    let θ := Formula.bigOr thetas
    (QuasiInequality.mk (thetas.map (fun θᵢ ↦ ⟨θᵢ, .prop p⟩) ++ otherPrems) ⟨φ, ψ⟩).ValidOn F ↔
      (QuasiInequality.mk (otherPrems.map (Inequality.subst p θ))
        ⟨φ.subst p θ, ψ.subst p θ⟩).ValidOn F := by
  intro θ
  have hθp : ¬ θ.HasProp p := Formula.not_hasProp_bigOr hthetas
  simp only [QuasiInequality.validOn_iff, QuasiInequality.globallyTrue_iff]
  constructor
  · -- Direction ⇓: instantiate V' := V.updateProp p (θ.evalRO12 ⟨F, V⟩)
    intro h V hsubPrems
    let Yθ := θ.evalRO12 ⟨F, V⟩
    let V' := V.updateProp p Yθ
    have hθeq : ∀ θᵢ : Formula P N, ¬ θᵢ.HasProp p →
        θᵢ.evalRO12 ⟨F, V'⟩ = θᵢ.evalRO12 ⟨F, V⟩ :=
      fun θᵢ hnp ↦ Formula.evalRO12_congr (fun q hq ↦ by
        have hqp : q ≠ p := fun heq ↦ hnp (heq ▸ hq)
        exact V.updateProp_ne hqp Yθ) (fun _ _ ↦ by simp [V'])
    have hpremsV' : ∀ ineq ∈ thetas.map (fun θᵢ ↦ Inequality.mk θᵢ (.prop p)) ++ otherPrems,
        ineq.GloballyTrue ⟨F, V'⟩ := by
      intro ineq hineq
      rw [List.mem_append] at hineq
      rcases hineq with hth | hoth
      · rw [List.mem_map] at hth
        obtain ⟨θᵢ, hθᵢ, rfl⟩ := hth
        rw [Inequality.globallyTrue_iff_evalRO12_le, hθeq θᵢ (hthetas θᵢ hθᵢ)]
        simp only [Formula.evalRO12_prop, V', Valuation.updateProp_self]
        exact (Formula.evalRO12_bigOr_le_iff ⟨F, V⟩ thetas Yθ).mp le_rfl θᵢ hθᵢ
      · have hsub := hsubPrems (ineq.subst p θ) (List.mem_map_of_mem hoth)
        rw [Inequality.globallyTrue_iff_evalRO12_le] at hsub ⊢
        simpa only [Inequality.subst_lhs, Inequality.subst_rhs, Formula.evalRO12_subst, V',
          Yθ] using hsub
    have hconclV' := (Inequality.globallyTrue_iff_evalRO12_le ⟨F, V'⟩ _).mp (h V' hpremsV')
    rw [Inequality.globallyTrue_iff_evalRO12_le, Formula.evalRO12_subst, Formula.evalRO12_subst]
    exact hconclV'
  · -- Direction ⇑: use polarity with θ.evalRO12 ⟨F, V⟩ ≤ V.propVal p
    intro h V hprems
    have hθle : θ.evalRO12 ⟨F, V⟩ ≤ V.propVal p := by
      rw [Formula.evalRO12_bigOr_le_iff]
      intro θᵢ hθᵢ
      have hmem : Inequality.mk θᵢ (.prop p) ∈
          thetas.map (fun θᵢ ↦ Inequality.mk θᵢ (.prop p)) ++ otherPrems :=
        List.mem_append_left _ (List.mem_map_of_mem hθᵢ)
      simpa only [Formula.evalRO12_prop] using
        (Inequality.globallyTrue_iff_evalRO12_le ⟨F, V⟩ _).mp (hprems _ hmem)
    have hsubPrems : ∀ ineq' ∈ otherPrems.map (Inequality.subst p θ),
        ineq'.GloballyTrue ⟨F, V⟩ := by
      intro ineq' hineq'
      rw [List.mem_map] at hineq'
      obtain ⟨ineq, hineq, rfl⟩ := hineq'
      obtain ⟨hpos, hneg⟩ := hother ineq hineq
      have horig := (Inequality.globallyTrue_iff_evalRO12_le ⟨F, V⟩ _).mp
        (hprems ineq (List.mem_append_right _ hineq))
      rw [Inequality.globallyTrue_iff_evalRO12_le]
      calc (ineq.lhs.subst p θ).evalRO12 ⟨F, V⟩
        _ ≤ ineq.lhs.evalRO12 ⟨F, V⟩ := Formula.evalRO12_subst_le_of_isPosIn V hpos hθle
        _ ≤ ineq.rhs.evalRO12 ⟨F, V⟩ := horig
        _ ≤ (ineq.rhs.subst p θ).evalRO12 ⟨F, V⟩ :=
            Formula.le_evalRO12_subst_of_isNegIn V hneg hθle
    have hsubConcl := (Inequality.globallyTrue_iff_evalRO12_le ⟨F, V⟩ _).mp (h V hsubPrems)
    rw [Inequality.globallyTrue_iff_evalRO12_le]
    calc φ.evalRO12 ⟨F, V⟩
      _ ≤ (φ.subst p θ).evalRO12 ⟨F, V⟩ := Formula.le_evalRO12_subst_of_isNegIn V hφ hθle
      _ ≤ (ψ.subst p θ).evalRO12 ⟨F, V⟩ := hsubConcl
      _ ≤ ψ.evalRO12 ⟨F, V⟩ := Formula.evalRO12_subst_le_of_isPosIn V hψ hθle

end Stage2Soundness

end Papers.arxiv_2210_02216
