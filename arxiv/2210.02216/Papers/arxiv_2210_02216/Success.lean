module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhiguang Zhao, "Correspondence Theory for Modal Fairtlough-Mendler Semantics of Intuitionistic
Modal Logic", arXiv:2210.02216, https://arxiv.org/abs/2210.02216. Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2210_02216.ALBA

/-!
# Success of $\mathsf{ALBA}$ on Inductive Formulas and Inductive Soundness

This module formalizes Section 8 (`aSec:success`) and combines it with Section 9
(`bThm:Soundness`) of `arXiv:2210.02216`: every inductive formula $\theta \in \mathcal{L}$
succeeds under $\mathsf{ALBA}$, yielding a list of pure quasi-inequalities and a pure first-order
frame sentence $\mathsf{FO}(\theta)$ equivalent to validity of $\theta$ on every modal FM frame.

## Main declarations

- `Papers.arxiv_2210_02216.BasicFormula.IsConjPIA`,
  `Papers.arxiv_2210_02216.BasicFormula.IsInductiveSucPrime`: intermediate syntactic classes
  produced after Stage 1 distribution and splitting ($\bigwedge \mathsf{PIA}_p$ and
  $\mathsf{Suc}'$).
- `Papers.arxiv_2210_02216.PremiseReady`,
  `Papers.arxiv_2210_02216.IsAckermannReady`: invariant preserved across Stage 2 reduction and
  right-handed Ackermann elimination steps; under `IsAckermannReady`, every variable is eligible
  (`canAckermann p q = true`), so `eliminateProps` can eliminate any remaining variable in any
  order.
- `Papers.arxiv_2210_02216.alba_succeeds_of_isInductive`: Section 8 Theorem proving that
  $\mathsf{ALBA}$ succeeds on every inductive formula `θ.IsInductive` and produces pure
  quasi-inequalities together with a pure first-order frame sentence.
- `Papers.arxiv_2210_02216.alba_inductive_soundness`: Section 9 Theorem (`bThm:Soundness`)
  combining success and bidirectional soundness on every modal FM frame $\mathbb{F}$.

## Source correspondence

All references are to `Bi_Relational.tex`:
- Section 8 (, lines 597–642): `BasicFormula.IsConjPIA`,
  `BasicFormula.IsInductiveSucPrime`, `PremiseReady`, `IsAckermannReady`, and Theorem
  (`alba_succeeds_of_isInductive`).
- Section 9 (, lines 644–670): Theorem
  (`alba_inductive_soundness`).

## Formalization Notes

None (see `README.md#formalization-notes` for Section 2.2 nucleus note).
-/

public section

namespace Papers.arxiv_2210_02216

universe u v w

variable {P : Type u}

/-- Every positive formula $\mathsf{POS}_A$ is `.imp`-free (`Formula.IsPositiveForm`). -/
lemma BasicFormula.IsPosFormula.isPositiveForm {N : Type v} {A : Set P} {φ : BasicFormula P}
    (hφ : φ.IsPosFormula A) : (φ.toFormula (N := N)).IsPositiveForm := by
  induction hφ <;> simp [*]

/-- Conjunctions of $\mathsf{PIA}$ formulas produced in Stage 1 antecedents
($\bigwedge \mathsf{PIA}_p$). -/
inductive BasicFormula.IsConjPIA (ltOmega : P → P → Prop) : BasicFormula P → Prop
  | pia (p : P) {φ : BasicFormula P} (hφ : φ.IsPIA ltOmega p) : BasicFormula.IsConjPIA ltOmega φ
  | and {φ ψ : BasicFormula P} (hφ : BasicFormula.IsConjPIA ltOmega φ)
      (hψ : BasicFormula.IsConjPIA ltOmega ψ) : BasicFormula.IsConjPIA ltOmega (.and φ ψ)

/-- Conjunct-free inductive succedents $\mathsf{Suc}'$:
$\mathsf{Suc}' ::= \mathsf{POS}_P \mid \mathsf{PIA}_q \to \mathsf{Suc}' \mid \Box \mathsf{Suc}'$. -/
inductive BasicFormula.IsInductiveSucPrime (ltOmega : P → P → Prop) : BasicFormula P → Prop
  | pos {φ : BasicFormula P} (hφ : φ.IsPosFormula Set.univ) :
      BasicFormula.IsInductiveSucPrime ltOmega φ
  | imp (q : P) {α ψ : BasicFormula P} (hα : α.IsPIA ltOmega q)
      (hψ : BasicFormula.IsInductiveSucPrime ltOmega ψ) :
      BasicFormula.IsInductiveSucPrime ltOmega (.imp α ψ)
  | box {ψ : BasicFormula P} (hψ : BasicFormula.IsInductiveSucPrime ltOmega ψ) :
      BasicFormula.IsInductiveSucPrime ltOmega (.box ψ)

private lemma isPosFormula_distribAndRight {A : Set P} {a b : BasicFormula P}
    (ha : a.IsPosFormula A) (hb : b.IsPosFormula A) :
    (BasicFormula.distribAndRight a b).IsPosFormula A := by
  induction b with
  | or _ _ ih₁ ih₂ =>
    cases hb with
    | or hb₁ hb₂ => exact .or (ih₁ hb₁) (ih₂ hb₂)
  | prop _ | bot | top | and _ _ | imp _ _ | box _ => exact .and ha hb

private lemma isPosFormula_distribAnd {A : Set P} {a b : BasicFormula P}
    (ha : a.IsPosFormula A) (hb : b.IsPosFormula A) :
    (BasicFormula.distribAnd a b).IsPosFormula A := by
  induction a with
  | or _ _ ih₁ ih₂ =>
    cases ha with
    | or ha₁ ha₂ => exact .or (ih₁ ha₁) (ih₂ ha₂)
  | prop _ | bot | top | and _ _ | imp _ _ | box _ =>
    exact isPosFormula_distribAndRight ha hb

private lemma isPosFormula_distribAnt {A : Set P} {φ : BasicFormula P}
    (hφ : φ.IsPosFormula A) : φ.distribAnt.IsPosFormula A := by
  induction hφ with
  | prop hp => exact .prop hp
  | bot => exact .bot
  | top => exact .top
  | box _ ih => exact .box ih
  | and _ _ ih₁ ih₂ => exact isPosFormula_distribAnd ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact .or ih₁ ih₂

private lemma isPIA_distribAnt {ltOmega : P → P → Prop} {p : P} {φ : BasicFormula P}
    (hφ : φ.IsPIA ltOmega p) :
    φ.distribAnt.IsPIA ltOmega p ∧ φ.distribAnt.splitOrList = [φ.distribAnt] := by
  induction hφ with
  | prop => exact ⟨.prop, rfl⟩
  | bot => exact ⟨.bot, rfl⟩
  | top => exact ⟨.top, rfl⟩
  | box _ ih => exact ⟨.box ih.1, rfl⟩
  | imp hα _ ih => exact ⟨.imp (isPosFormula_distribAnt hα) ih.1, rfl⟩

private lemma isConjPIA_distribAnd {ltOmega : P → P → Prop} {a b : BasicFormula P}
    (ha : ∀ x ∈ a.splitOrList, x.IsConjPIA ltOmega)
    (hb : ∀ y ∈ b.splitOrList, y.IsConjPIA ltOmega) :
    ∀ c ∈ (BasicFormula.distribAnd a b).splitOrList, c.IsConjPIA ltOmega := by
  intro c hc
  rw [BasicFormula.mem_splitOrList_distribAnd_iff] at hc
  obtain ⟨x, hx, y, hy, rfl⟩ := hc
  exact .and (ha x hx) (hb y hy)

private lemma isConjPIA_distribAnt {ltOmega : P → P → Prop} {φ : BasicFormula P}
    (hφ : φ.IsInductiveAnt ltOmega) :
    ∀ a ∈ φ.distribAnt.splitOrList, a.IsConjPIA ltOmega := by
  induction hφ with
  | pia p h =>
    obtain ⟨hpia, hsplit⟩ := isPIA_distribAnt h
    rw [hsplit]
    rintro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    exact .pia p hpia
  | and _ _ ih₁ ih₂ =>
    simp only [BasicFormula.distribAnt_and]
    exact isConjPIA_distribAnd ih₁ ih₂
  | or _ _ ih₁ ih₂ =>
    simp only [BasicFormula.distribAnt_or, BasicFormula.splitOrList_or, List.mem_append]
    intro a ha
    exact ha.elim (ih₁ a) (ih₂ a)

private lemma isPosFormula_distribOr {A : Set P} {a b : BasicFormula P}
    (ha : ∀ x ∈ a.splitAndList, x.IsPosFormula A)
    (hb : ∀ y ∈ b.splitAndList, y.IsPosFormula A) :
    ∀ c ∈ (BasicFormula.distribOr a b).splitAndList, c.IsPosFormula A := by
  intro c hc
  rw [BasicFormula.mem_splitAndList_distribOr_iff] at hc
  obtain ⟨x, hx, y, hy, rfl⟩ := hc
  exact .or (ha x hx) (hb y hy)

private lemma isPosFormula_distribBox {A : Set P} {a : BasicFormula P}
    (ha : ∀ x ∈ a.splitAndList, x.IsPosFormula A) :
    ∀ c ∈ (BasicFormula.distribBox a).splitAndList, c.IsPosFormula A := by
  intro c hc
  rw [BasicFormula.splitAndList_distribBox, List.mem_map] at hc
  obtain ⟨x, hx, rfl⟩ := hc
  exact .box (ha x hx)

private lemma isPosFormula_distribSuc {A : Set P} {φ : BasicFormula P} (hφ : φ.IsPosFormula A) :
    ∀ a ∈ φ.distribSuc.splitAndList, a.IsPosFormula A := by
  induction hφ with
  | prop hp =>
    simp only [BasicFormula.distribSuc_prop, BasicFormula.splitAndList_prop, List.mem_singleton]
    rintro a rfl
    exact .prop hp
  | bot =>
    simp only [BasicFormula.distribSuc_bot, BasicFormula.splitAndList_bot, List.mem_singleton]
    rintro a rfl
    exact .bot
  | top =>
    simp only [BasicFormula.distribSuc_top, BasicFormula.splitAndList_top, List.mem_singleton]
    rintro a rfl
    exact .top
  | box _ ih =>
    simp only [BasicFormula.distribSuc_box]
    exact isPosFormula_distribBox ih
  | and _ _ ih₁ ih₂ =>
    simp only [BasicFormula.distribSuc_and, BasicFormula.splitAndList_and, List.mem_append]
    intro a ha
    exact ha.elim (ih₁ a) (ih₂ a)
  | or _ _ ih₁ ih₂ =>
    simp only [BasicFormula.distribSuc_or]
    exact isPosFormula_distribOr ih₁ ih₂

private lemma isPosFormula_of_splitAndList {A : Set P} {φ : BasicFormula P}
    (h : ∀ x ∈ φ.splitAndList, x.IsPosFormula A) : φ.IsPosFormula A := by
  induction φ with
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [BasicFormula.splitAndList_and, List.mem_append] at h
    exact .and (ih₁ fun x hx ↦ h x (Or.inl hx)) (ih₂ fun x hx ↦ h x (Or.inr hx))
  | prop _ | bot | top | or _ _ | imp _ _ | box _ =>
    exact h _ (by simp)

private lemma isPIA_not_and {ltOmega : P → P → Prop} {q : P} {φ : BasicFormula P}
    (hφ : φ.IsPIA ltOmega q) : ∀ x y, φ ≠ .and x y := by
  cases hφ <;> intro _ _ h <;> cases h

private lemma isPIA_distribSuc {ltOmega : P → P → Prop} {q : P} {α : BasicFormula P}
    (hα : α.IsPIA ltOmega q) : α.distribSuc.IsPIA ltOmega q := by
  induction hα with
  | prop => exact .prop
  | bot => exact .bot
  | top => exact .top
  | @box φ _ ih =>
    rw [BasicFormula.distribSuc_box, BasicFormula.distribBox_of_ne_and (isPIA_not_and ih)]
    exact .box ih
  | @imp β φ hβ _ ih =>
    rw [BasicFormula.distribSuc_imp, BasicFormula.distribImp_of_ne_and _ (isPIA_not_and ih)]
    exact .imp (isPosFormula_of_splitAndList (isPosFormula_distribSuc hβ)) ih

private lemma isInductiveSucPrime_distribBox {ltOmega : P → P → Prop} {a : BasicFormula P}
    (ha : ∀ x ∈ a.splitAndList, x.IsInductiveSucPrime ltOmega) :
    ∀ c ∈ (BasicFormula.distribBox a).splitAndList, c.IsInductiveSucPrime ltOmega := by
  intro c hc
  rw [BasicFormula.splitAndList_distribBox, List.mem_map] at hc
  obtain ⟨x, hx, rfl⟩ := hc
  exact .box (ha x hx)

private lemma isInductiveSucPrime_distribImp {ltOmega : P → P → Prop} {q : P}
    {α : BasicFormula P} (hα : α.IsPIA ltOmega q) {b : BasicFormula P}
    (hb : ∀ x ∈ b.splitAndList, x.IsInductiveSucPrime ltOmega) :
    ∀ c ∈ (BasicFormula.distribImp α b).splitAndList, c.IsInductiveSucPrime ltOmega := by
  intro c hc
  rw [BasicFormula.splitAndList_distribImp, List.mem_map] at hc
  obtain ⟨x, hx, rfl⟩ := hc
  exact .imp q hα (hb x hx)

private lemma isInductiveSucPrime_distribSuc {ltOmega : P → P → Prop} {ψ : BasicFormula P}
    (hψ : ψ.IsInductiveSuc ltOmega) :
    ∀ b ∈ ψ.distribSuc.splitAndList, b.IsInductiveSucPrime ltOmega := by
  induction hψ with
  | pos hφ => exact fun b hb ↦ .pos (isPosFormula_distribSuc hφ b hb)
  | imp q hα _ ih =>
    simp only [BasicFormula.distribSuc_imp]
    exact isInductiveSucPrime_distribImp (isPIA_distribSuc hα) ih
  | box _ ih =>
    simp only [BasicFormula.distribSuc_box]
    exact isInductiveSucPrime_distribBox ih
  | and _ _ ih₁ ih₂ =>
    simp only [BasicFormula.distribSuc_and, BasicFormula.splitAndList_and, List.mem_append]
    intro b hb
    exact hb.elim (ih₁ b) (ih₂ b)

/-- Ackermann-ready invariant on an individual premise inequality with respect to `<_Ω`: either it
has the form `MinVal_p ≤ p` (with positive LHS whose variables are all `<_Ω p`), or it has a
positive LHS and a pure RHS (covering both pure nominal premises and `MinVal_p ≤ ⊥`). -/
def PremiseReady {N : Type v} (ltOmega : P → P → Prop) (ineq : Inequality P N) : Prop :=
  (∃ p : P, ineq.rhs = .prop p ∧ ineq.lhs.IsPositiveForm ∧
    ∀ r, ineq.lhs.HasProp r → ltOmega r p) ∨
  (ineq.lhs.IsPositiveForm ∧ ineq.rhs.IsPure)

/-- Ackermann-ready invariant on a reduced quasi-inequality with respect to `<_Ω`. -/
def IsAckermannReady {N : Type v} (ltOmega : P → P → Prop) (q : QuasiInequality P N) : Prop :=
  (∀ ineq ∈ q.premises, PremiseReady ltOmega ineq) ∧
    q.concl.lhs.IsPure ∧ q.concl.rhs.IsPositiveForm

private lemma premiseReady_reducePremise_pia {N : Type v} {ltOmega : P → P → Prop} {p : P}
    {α : BasicFormula P} (hα : α.IsPIA ltOmega p)
    {lhs : Formula P N} (hlhsPos : lhs.IsPositiveForm)
    (hlhsVar : ∀ r, lhs.HasProp r → ltOmega r p) :
    ∀ ineq ∈ deleteTopPremises (reducePremise ⟨lhs, α.toFormula⟩),
      PremiseReady ltOmega ineq := by
  induction hα generalizing lhs with
  | prop =>
    intro ineq hineq
    simp only [BasicFormula.toFormula_prop, reducePremise_def, reducePremiseCore_prop,
      mem_deleteTopPremises_iff, List.mem_singleton] at hineq
    rcases hineq with ⟨rfl, _⟩
    exact Or.inl ⟨p, rfl, hlhsPos, hlhsVar⟩
  | bot =>
    intro ineq hineq
    simp only [BasicFormula.toFormula_bot, reducePremise_def, reducePremiseCore_bot,
      mem_deleteTopPremises_iff, List.mem_singleton] at hineq
    rcases hineq with ⟨rfl, _⟩
    exact Or.inr ⟨hlhsPos, Formula.isPure_bot⟩
  | top =>
    intro ineq hineq
    simp only [BasicFormula.toFormula_top, reducePremise_def, reducePremiseCore_top,
      mem_deleteTopPremises_iff, List.mem_singleton] at hineq
    rcases hineq with ⟨rfl, hne⟩
    exact False.elim (hne rfl)
  | @box φ _ ih =>
    simp only [BasicFormula.toFormula_box, reducePremise_def, reducePremiseCore_box]
    exact ih (Formula.isPositiveForm_blackDia.mpr hlhsPos) fun r hr ↦
      hlhsVar r ((Formula.hasProp_blackDia r lhs).mp hr)
  | @imp β _ hβ _ ih =>
    simp only [BasicFormula.toFormula_imp, reducePremise_def, reducePremiseCore_imp]
    apply ih (Formula.isPositiveForm_and.mpr ⟨hlhsPos, hβ.isPositiveForm⟩)
    intro r hr
    simp only [Formula.hasProp_and] at hr
    rcases hr with hr | hr
    · exact hlhsVar r hr
    · exact hβ.hasProp_mem hr

private lemma premiseReady_reducePremise_conjPIA {N : Type v} {ltOmega : P → P → Prop}
    {a : BasicFormula P} (ha : a.IsConjPIA ltOmega) {lhs : Formula P N}
    (hlhsPos : lhs.IsPositiveForm) (hlhsPure : lhs.IsPure) :
    ∀ ineq ∈ deleteTopPremises (reducePremise ⟨lhs, a.toFormula⟩),
      PremiseReady ltOmega ineq := by
  induction ha with
  | pia p hφ =>
    exact premiseReady_reducePremise_pia hφ hlhsPos
      (fun r hr ↦ False.elim (Formula.isPure_iff.mp hlhsPure r hr))
  | and _ _ ih₁ ih₂ =>
    intro ineq hineq
    simp only [BasicFormula.toFormula_and, reducePremise_def, reducePremiseCore_and,
      mem_deleteTopPremises_iff, List.mem_append] at hineq
    rcases hineq with ⟨h1 | h2, htop⟩
    · exact ih₁ ineq (mem_deleteTopPremises_iff.mpr ⟨h1, htop⟩)
    · exact ih₂ ineq (mem_deleteTopPremises_iff.mpr ⟨h2, htop⟩)

private lemma isAckermannReady_reduceConcl {ltOmega : P → P → Prop} :
    ∀ (b : BasicFormula P) (_hb : b.IsInductiveSucPrime ltOmega) (nextNom : ℕ)
      (S : List (Inequality P ℕ)) (lhs : Formula P ℕ),
      (∀ ineq ∈ S, PremiseReady ltOmega ineq) →
      lhs.IsPure → lhs.IsPositiveForm →
      IsAckermannReady ltOmega (reduceConcl nextNom S lhs b.toFormula)
  | b, hb, nextNom, S, lhs, hS, hlhsPure, _ => by
    cases b with
    | imp α ψ =>
      cases hb with
      | pos hpos => cases hpos
      | imp q hα hψ =>
        simp only [BasicFormula.toFormula_imp, reduceConcl_imp]
        apply isAckermannReady_reduceConcl ψ hψ (nextNom + 1) _ (.nom nextNom)
        · intro ineq hineq
          simp only [List.cons_append, List.mem_cons, List.mem_append] at hineq
          rcases hineq with rfl | hprem2 | hS'
          · exact Or.inr ⟨Formula.isPositiveForm_nom nextNom, hlhsPure⟩
          · exact premiseReady_reducePremise_pia hα (Formula.isPositiveForm_nom nextNom)
              (fun r hr ↦ False.elim (Formula.isPure_iff.mp (Formula.isPure_nom nextNom) r hr))
              ineq hprem2
          · exact hS ineq hS'
        · exact Formula.isPure_nom nextNom
        · exact Formula.isPositiveForm_nom nextNom
    | box ψ =>
      have hψ : ψ.IsInductiveSucPrime ltOmega := by
        cases hb with
        | pos hpos =>
          cases hpos with
          | box hψpos => exact .pos hψpos
        | box hψ' => exact hψ'
      simp only [BasicFormula.toFormula_box, reduceConcl_box]
      apply isAckermannReady_reduceConcl ψ hψ (nextNom + 1) _ (.nom nextNom)
      · intro ineq hineq
        simp only [List.mem_cons] at hineq
        rcases hineq with rfl | hS'
        · exact Or.inr ⟨Formula.isPositiveForm_nom nextNom, Formula.isPure_blackDia.mpr hlhsPure⟩
        · exact hS ineq hS'
      · exact Formula.isPure_nom nextNom
      · exact Formula.isPositiveForm_nom nextNom
    | prop p =>
      cases hb with
      | pos hp =>
        simp only [BasicFormula.toFormula_prop, reduceConcl_prop]
        exact ⟨hS, hlhsPure, hp.isPositiveForm⟩
    | bot =>
      cases hb with
      | pos hp =>
        simp only [BasicFormula.toFormula_bot, reduceConcl_bot]
        exact ⟨hS, hlhsPure, hp.isPositiveForm⟩
    | top =>
      cases hb with
      | pos hp =>
        simp only [BasicFormula.toFormula_top, reduceConcl_top]
        exact ⟨fun _ h ↦ False.elim (List.not_mem_nil h), hlhsPure, hp.isPositiveForm⟩
    | and _ _ =>
      cases hb with
      | pos hp =>
        simp only [BasicFormula.toFormula_and, reduceConcl_and]
        exact ⟨hS, hlhsPure, hp.isPositiveForm⟩
    | or _ _ =>
      cases hb with
      | pos hp =>
        simp only [BasicFormula.toFormula_or, reduceConcl_or]
        exact ⟨hS, hlhsPure, hp.isPositiveForm⟩

private lemma canAckermann_of_isAckermannReady [DecidableEq P] {N : Type v} {ltOmega : P → P → Prop}
    (hord : IsDependenceOrder ltOmega) {q : QuasiInequality P N}
    (hready : IsAckermannReady ltOmega q) (p : P) :
    canAckermann p q = true := by
  rw [canAckermann_eq_true_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro θᵢ hθᵢ
    rw [mem_ackermannThetas_iff] at hθᵢ
    obtain ⟨ineq, hineq, hpr, rfl⟩ := hθᵢ
    rcases hready.1 ineq hineq with ⟨p', hp', _, hvars⟩ | ⟨_, hpure⟩
    · rw [hpr, Formula.prop.injEq] at hp'
      subst hp'
      exact fun hpp ↦ hord.irrefl p (hvars p hpp)
    · rw [hpr] at hpure
      exact False.elim (Formula.isPure_prop p hpure)
  · intro ineq hineq
    rw [mem_ackermannOtherPrems_iff] at hineq
    rcases hready.1 ineq hineq.1 with ⟨p', hp', hlhsPos, _⟩ | ⟨hlhsPos, hrhsPure⟩
    · have hpne' : p' ≠ p := fun h ↦ hineq.2 (h ▸ hp')
      refine ⟨hlhsPos.isPosIn p, ?_⟩
      rw [hp', Formula.isNegIn_prop]
      exact hpne'
    · exact ⟨hlhsPos.isPosIn p, (Formula.isPosIn_and_isNegIn_of_isPure hrhsPure p).2⟩
  · exact ⟨(Formula.isPosIn_and_isNegIn_of_isPure hready.2.1 p).2, hready.2.2.isPosIn p⟩

private lemma isAckermannReady_stepAckermann [DecidableEq P] {N : Type v} {ltOmega : P → P → Prop}
    (hord : IsDependenceOrder ltOmega) {q : QuasiInequality P N}
    (hready : IsAckermannReady ltOmega q) {p : P} :
    IsAckermannReady ltOmega (stepAckermann p q) := by
  let thetas := ackermannThetas p q.premises
  let θ := Formula.bigOr thetas
  have hthetasPos : ∀ θᵢ ∈ thetas, θᵢ.IsPositiveForm := by
    intro θᵢ hθᵢ
    rw [mem_ackermannThetas_iff] at hθᵢ
    obtain ⟨ineq, hineq, _, rfl⟩ := hθᵢ
    rcases hready.1 ineq hineq with ⟨_, _, hlhsPos, _⟩ | ⟨hlhsPos, _⟩ <;> exact hlhsPos
  have hthetasVar : ∀ θᵢ ∈ thetas, ∀ r, θᵢ.HasProp r → ltOmega r p := by
    intro θᵢ hθᵢ r hr
    rw [mem_ackermannThetas_iff] at hθᵢ
    obtain ⟨ineq, hineq, hpr, rfl⟩ := hθᵢ
    rcases hready.1 ineq hineq with ⟨p', hp', _, hvars⟩ | ⟨_, hpure⟩
    · rw [hpr, Formula.prop.injEq] at hp'
      subst hp'
      exact hvars r hr
    · rw [hpr] at hpure
      exact False.elim (Formula.isPure_prop p hpure)
  have hθPos : θ.IsPositiveForm := Formula.isPositiveForm_bigOr hthetasPos
  have hθVar : ∀ r, θ.HasProp r → ltOmega r p := by
    intro r hr
    by_contra hnr
    exact Formula.not_hasProp_bigOr (fun θᵢ hθᵢ htr ↦ hnr (hthetasVar θᵢ hθᵢ r htr)) hr
  refine ⟨?_, ?_, ?_⟩
  · intro ineq' hineq'
    simp only [stepAckermann_premises, List.mem_map, mem_ackermannOtherPrems_iff] at hineq'
    obtain ⟨ineq, ⟨hineq, hpne⟩, rfl⟩ := hineq'
    rcases hready.1 ineq hineq with ⟨p', hp', hlhsPos, hvars⟩ | ⟨hlhsPos, hrhsPure⟩
    · have hpne' : p' ≠ p := fun h ↦ hpne (h ▸ hp')
      refine Or.inl ⟨p', ?_, Formula.isPositiveForm_subst p hlhsPos hθPos, fun r hr ↦ ?_⟩
      · simp only [Inequality.subst_rhs, hp', Formula.subst_prop, hpne', ↓reduceIte]
      · rcases Formula.hasProp_subst hr with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact hvars r h1
        · exact hord.trans (hθVar r h2) (hvars p h1)
    · refine Or.inr ⟨Formula.isPositiveForm_subst p hlhsPos hθPos, ?_⟩
      simpa only [Inequality.subst_rhs,
        Formula.subst_eq_self_of_not_hasProp (Formula.isPure_iff.mp hrhsPure p)] using hrhsPure
  · simpa only [stepAckermann_concl_lhs,
      Formula.subst_eq_self_of_not_hasProp (Formula.isPure_iff.mp hready.2.1 p)] using hready.2.1
  · simp only [stepAckermann_concl_rhs]
    exact Formula.isPositiveForm_subst p hready.2.2 hθPos

private lemma hasProp_stepAckermann [DecidableEq P] {N : Type v} {p r : P}
    {q : QuasiInequality P N} (h : (stepAckermann p q).HasProp r) : q.HasProp r := by
  let θ := Formula.bigOr (ackermannThetas p q.premises)
  have hθ : θ.HasProp r → q.HasProp r := by
    intro hr
    by_contra hnq
    have hnone : ∀ θᵢ ∈ ackermannThetas p q.premises, ¬ θᵢ.HasProp r := by
      intro θᵢ hθᵢ htr
      rw [mem_ackermannThetas_iff] at hθᵢ
      obtain ⟨ineq, hineq, _, rfl⟩ := hθᵢ
      exact hnq (QuasiInequality.hasProp_iff.mpr
        (Or.inl ⟨ineq, hineq, Inequality.hasProp_iff.mpr (Or.inl htr)⟩))
    exact Formula.not_hasProp_bigOr hnone hr
  rw [QuasiInequality.hasProp_iff] at h ⊢
  rcases h with ⟨ineq', hineq', hr⟩ | hr
  · simp only [stepAckermann_premises, List.mem_map, mem_ackermannOtherPrems_iff] at hineq'
    obtain ⟨ineq, ⟨hineqS, _⟩, rfl⟩ := hineq'
    simp only [Inequality.hasProp_iff, Inequality.subst_lhs, Inequality.subst_rhs] at hr
    rcases hr with hr | hr
    · rcases Formula.hasProp_subst hr with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl ⟨ineq, hineqS, Inequality.hasProp_iff.mpr (Or.inl h1)⟩
      · exact QuasiInequality.hasProp_iff.mp (hθ h2)
    · rcases Formula.hasProp_subst hr with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl ⟨ineq, hineqS, Inequality.hasProp_iff.mpr (Or.inr h1)⟩
      · exact QuasiInequality.hasProp_iff.mp (hθ h2)
  · simp only [Inequality.hasProp_iff, stepAckermann_concl_lhs,
      stepAckermann_concl_rhs] at hr
    rcases hr with hr | hr
    · rcases Formula.hasProp_subst hr with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inr (Inequality.hasProp_iff.mpr (Or.inl h1))
      · exact QuasiInequality.hasProp_iff.mp (hθ h2)
    · rcases Formula.hasProp_subst hr with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inr (Inequality.hasProp_iff.mpr (Or.inr h1))
      · exact QuasiInequality.hasProp_iff.mp (hθ h2)

private lemma not_hasProp_stepAckermann_self [DecidableEq P] {N : Type v} {p : P}
    {q : QuasiInequality P N} (h : canAckermann p q = true) :
    ¬ (stepAckermann p q).HasProp p := by
  have hthetas := (canAckermann_eq_true_iff.mp h).1
  have hθp : ¬ (Formula.bigOr (ackermannThetas p q.premises)).HasProp p :=
    Formula.not_hasProp_bigOr hthetas
  rw [QuasiInequality.hasProp_iff]
  rintro (⟨ineq', hineq', hr⟩ | hr)
  · simp only [stepAckermann_premises, List.mem_map] at hineq'
    obtain ⟨ineq, _, rfl⟩ := hineq'
    exact Inequality.not_hasProp_subst_self hθp ineq hr
  · simp only [Inequality.hasProp_iff, stepAckermann_concl_lhs,
      stepAckermann_concl_rhs] at hr
    rcases hr with hr | hr
    · exact Formula.not_hasProp_subst_self hθp hr
    · exact Formula.not_hasProp_subst_self hθp hr

private lemma propVars_dedup_length_lt [DecidableEq P] {N : Type v} {p : P}
    {q : QuasiInequality P N} (hmem : p ∈ q.propVars) (hcan : canAckermann p q = true) :
    (stepAckermann p q).propVars.dedup.length < q.propVars.dedup.length := by
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup _),
    ← List.toFinset_card_of_nodup (List.nodup_dedup _),
    List.toFinset_dedup, List.toFinset_dedup]
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨p, List.mem_toFinset.mpr hmem, fun hp ↦ ?_⟩
    rw [List.mem_toFinset, QuasiInequality.mem_propVars] at hp
    exact not_hasProp_stepAckermann_self hcan hp
  · intro r hr
    rw [List.mem_toFinset, QuasiInequality.mem_propVars] at hr ⊢
    exact hasProp_stepAckermann hr

private lemma eliminatePropsFuel_isSome_of_isAckermannReady [DecidableEq P] {N : Type v}
    {ltOmega : P → P → Prop} (hord : IsDependenceOrder ltOmega) :
    ∀ (fuel : ℕ) (q : QuasiInequality P N),
      q.propVars.dedup.length ≤ fuel → IsAckermannReady ltOmega q →
      (eliminatePropsFuel fuel q).isSome
  | 0, q, hlen, _ => by
    have hnil : q.propVars.dedup = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
    have hqnil : q.propVars = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro x hx
      have := List.mem_dedup.mpr hx
      simp [hnil] at this
    simp [hqnil]
  | fuel + 1, q, hlen, hready => by
    rw [eliminatePropsFuel_succ]
    cases hfind : q.propVars.find? (fun p ↦ canAckermann p q) with
    | some p =>
      have hmem : p ∈ q.propVars := List.mem_of_find?_eq_some hfind
      have hcan : canAckermann p q = true := List.find?_some (p := fun p ↦ canAckermann p q) hfind
      have hlt := propVars_dedup_length_lt hmem hcan
      exact eliminatePropsFuel_isSome_of_isAckermannReady hord fuel (stepAckermann p q)
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hlen))
        (isAckermannReady_stepAckermann hord hready)
    | none =>
      by_cases hemp : q.propVars.isEmpty = true
      · simp [hemp]
      · exfalso
        cases hvars : q.propVars with
        | nil => simp [hvars] at hemp
        | cons p _ =>
          have hp : p ∈ q.propVars := hvars ▸ List.mem_cons_self
          exact List.find?_eq_none.mp hfind p hp (canAckermann_of_isAckermannReady hord hready p)

private lemma mapM_option_isSome_of_forall {α β : Type*} (f : α → Option β) :
    ∀ (xs : List α), (∀ x ∈ xs, (f x).isSome) → (xs.mapM f).isSome
  | [], _ => rfl
  | x :: xs, h => by
    have hx : (f x).isSome := h x List.mem_cons_self
    cases hfx : f x with
    | none => simp [hfx] at hx
    | some y =>
      have ih := mapM_option_isSome_of_forall f xs fun z hz ↦ h z (List.mem_cons_of_mem _ hz)
      cases hxs : xs.mapM f with
      | none => simp [hxs] at ih
      | some zs => simp [List.mapM_cons, hfx, hxs]

/-- Every inductive basic modal formula $\theta \in \mathcal{L}$ (`θ.IsInductive`) succeeds
under $\mathsf{ALBA}$, outputting a list of pure quasi-inequalities together with a pure
first-order frame sentence `fmFrameLang.Sentence`. -/
theorem alba_succeeds_of_isInductive [DecidableEq P] {θ : BasicFormula P}
    (hθ : θ.IsInductive) :
    ∃ (qs : List (QuasiInequality P ℕ)) (fo : fmFrameLang.Sentence),
      alba θ = some (qs, fo) ∧ (∀ q ∈ qs, q.IsPure) ∧ fo = pureQuasiListToFrameSentence qs := by
  rw [BasicFormula.isInductive_iff] at hθ
  obtain ⟨ltOmega, hlt⟩ := hθ
  rw [BasicFormula.isOmegaInductive_iff] at hlt
  obtain ⟨hord, φ, ψ, rfl, hφ, hψ⟩ := hlt
  have hqsSome : (albaQuasis (BasicFormula.imp φ ψ)).isSome := by
    rw [albaQuasis_imp]
    refine mapM_option_isSome_of_forall _ _ ?_
    intro p hp
    simp only [List.mem_flatMap, List.mem_map] at hp
    obtain ⟨a, ha, b, hb, rfl⟩ := hp
    have haPIA : a.IsConjPIA ltOmega := isConjPIA_distribAnt hφ a ha
    have hbSuc : b.IsInductiveSucPrime ltOmega := isInductiveSucPrime_distribSuc hψ b hb
    have hready : IsAckermannReady ltOmega (reduceSystem a b) := by
      rw [reduceSystem_def]
      apply isAckermannReady_reduceConcl b hbSuc 1 _ (.nom 0)
      · exact premiseReady_reducePremise_conjPIA haPIA (Formula.isPositiveForm_nom 0)
          (Formula.isPure_nom 0)
      · exact Formula.isPure_nom 0
      · exact Formula.isPositiveForm_nom 0
    rw [eliminateProps_def]
    exact eliminatePropsFuel_isSome_of_isAckermannReady hord _ (reduceSystem a b) le_rfl hready
  cases hq : albaQuasis (BasicFormula.imp φ ψ) with
  | none => simp [hq] at hqsSome
  | some qs =>
    refine ⟨qs, pureQuasiListToFrameSentence qs, ?_, ?_, rfl⟩
    · rw [alba_def, hq]; rfl
    · exact (albaQuasis_sound unitEmptyFrame hq).1

/-- Inductive soundness theorem: for every inductive basic modal formula $\theta$, $\mathsf{ALBA}$
succeeds and outputs pure quasi-inequalities `qs` and a first-order frame sentence `fo` such that
for every modal FM frame $\mathbb{F}$, $\mathbb{F} \Vdash \theta \iff \mathbb{F} \models
\mathsf{FO}(\theta)$. -/
theorem alba_inductive_soundness [DecidableEq P] {θ : BasicFormula P} (hθ : θ.IsInductive) :
    ∃ (qs : List (QuasiInequality P ℕ)) (fo : fmFrameLang.Sentence),
      alba θ = some (qs, fo) ∧
      (∀ q ∈ qs, q.IsPure) ∧
      fo = pureQuasiListToFrameSentence qs ∧
      ∀ {X : Type w} (F : FMModalFrame X), θ.ValidOn F ↔
        @FirstOrder.Language.Sentence.Realize fmFrameLang X F.toFirstOrderStructure fo := by
  obtain ⟨qs, fo, halba, hpure, hfo⟩ := alba_succeeds_of_isInductive hθ
  have hsnd := alba_soundness halba
  exact ⟨qs, fo, halba, hpure, hfo, hsnd.2.2⟩

end Papers.arxiv_2210_02216
