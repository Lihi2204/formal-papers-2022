module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhiguang Zhao, "Correspondence Theory for Modal Fairtlough-Mendler Semantics of Intuitionistic
Modal Logic", arXiv:2210.02216, https://arxiv.org/abs/2210.02216. Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2210_02216.Inductive

/-!
# $\mathsf{ALBA}$ Stage 1 Preprocessing and Stage 2 Premise Reduction

This module formalizes Stage 1 preprocessing (distributing $\land$ over $\lor$ in antecedents,
distributing $\lor$/$\to$/$\Box$ over $\land$ in succedents, splitting $\lor$ and $\land$, and
first approximation) and the premise-reduction component of Stage 2 (premise $\land$-splitting,
$\Box$- and $\to$-residuation, and deleting trivial $\alpha \le \top$ premises) of $\mathsf{ALBA}$
from Sections 7–9 of `arXiv:2210.02216`.

## Main declarations

- `Papers.arxiv_2210_02216.BasicFormula.distribAnt`,
  `Papers.arxiv_2210_02216.BasicFormula.distribSuc`,
  `Papers.arxiv_2210_02216.BasicFormula.splitOrList`,
  `Papers.arxiv_2210_02216.BasicFormula.splitAndList`: Stage 1 distribution and splitting
  operations on basic modal formulas, with semantic preservation (`evalRO12_distribAnt`,
  `evalRO12_distribSuc`, `evalRO12_splitOrList_le_iff`, `le_evalRO12_splitAndList_iff`).
- `Papers.arxiv_2210_02216.albaStage1`,
  `Papers.arxiv_2210_02216.validOn_iff_albaStage1`: combined Stage 1 transformation and
  bidirectional frame-validity soundness.
- `Papers.arxiv_2210_02216.reducePremiseCore`,
  `Papers.arxiv_2210_02216.reducePremise`,
  `Papers.arxiv_2210_02216.deleteTopPremises`: Stage 2 premise reduction and trivial-top
  deletion, with model-level adequacy (`globallyTrue_reducePremise_iff`,
  `globallyTrue_deleteTopPremises_iff`) and nominal preservation (`hasNom_reducePremise`).

## Source correspondence

All references are to `Bi_Relational.tex`:
- Section 7 (, lines 506–569): `BasicFormula.distribAnt`,
  `BasicFormula.distribSuc`, `BasicFormula.splitOrList`, `BasicFormula.splitAndList`,
  `albaStage1`, `reducePremise`, and `deleteTopPremises`.
- Section 9 (, lines 671–760): `validOn_iff_albaStage1`,
  `globallyTrue_reducePremise_iff`, and `globallyTrue_deleteTopPremises_iff`.

## Formalization Notes

None (see `README.md#formalization-notes` for Section 2.2 nucleus note).
-/

public section

namespace Papers.arxiv_2210_02216

universe u v w

/-! ### Stage 1: Distribution rules, splitting, and first approximation on `BasicFormula` -/

namespace BasicFormula

variable {P : Type u}

/-- Helper distributing conjunction over right-hand disjunctions when the left conjunct is
already outer-disjunction-free. -/
@[expose] def distribAndRight (a : BasicFormula P) : BasicFormula P → BasicFormula P
  | .or b₁ b₂ => .or (distribAndRight a b₁) (distribAndRight a b₂)
  | b => .and a b

/-- Distribute conjunction over disjunction on the left and right inside an antecedent formula. -/
@[expose] def distribAnd : BasicFormula P → BasicFormula P → BasicFormula P
  | .or a₁ a₂, b => .or (distribAnd a₁ b) (distribAnd a₂ b)
  | a, b => distribAndRight a b

/-- Exhaustive Stage 1 antecedent preprocessing: distributes $\land$ over $\lor$ across every
subformula of $\mathsf{Ant}$ (lines 514–519). -/
@[expose] def distribAnt : BasicFormula P → BasicFormula P
  | .and φ ψ => distribAnd (distribAnt φ) (distribAnt ψ)
  | .or φ ψ => .or (distribAnt φ) (distribAnt ψ)
  | .imp φ ψ => .imp (distribAnt φ) (distribAnt ψ)
  | .box φ => .box (distribAnt φ)
  | φ => φ

/-- Helper distributing disjunction over right-hand conjunctions when the left disjunct is
already outer-conjunction-free. -/
@[expose] def distribOrRight (a : BasicFormula P) : BasicFormula P → BasicFormula P
  | .and b₁ b₂ => .and (distribOrRight a b₁) (distribOrRight a b₂)
  | b => .or a b

/-- Distribute disjunction over conjunction on the left and right inside a succedent formula. -/
@[expose] def distribOr : BasicFormula P → BasicFormula P → BasicFormula P
  | .and a₁ a₂, b => .and (distribOr a₁ b) (distribOr a₂ b)
  | a, b => distribOrRight a b

/-- Distribute implication over right-hand conjunctions:
$\alpha \to (\beta \land \gamma) \mapsto (\alpha \to \beta) \land (\alpha \to \gamma)$. -/
@[expose] def distribImp (α : BasicFormula P) : BasicFormula P → BasicFormula P
  | .and β₁ β₂ => .and (distribImp α β₁) (distribImp α β₂)
  | β => .imp α β

/-- Distribute $\Box$ over conjunction:
$\Box(\alpha \land \beta) \mapsto \Box \alpha \land \Box \beta$. -/
@[expose] def distribBox : BasicFormula P → BasicFormula P
  | .and α₁ α₂ => .and (distribBox α₁) (distribBox α₂)
  | α => .box α

/-- Exhaustive Stage 1 succedent preprocessing across every subformula of $\mathsf{Suc}$
(lines 520–526). -/
@[expose] def distribSuc : BasicFormula P → BasicFormula P
  | .and φ ψ => .and (distribSuc φ) (distribSuc ψ)
  | .or φ ψ => distribOr (distribSuc φ) (distribSuc ψ)
  | .imp φ ψ => distribImp (distribSuc φ) (distribSuc ψ)
  | .box φ => distribBox (distribSuc φ)
  | φ => φ

/-- Flatten outer disjunctions into a list of disjuncts (for left-hand splitting). -/
@[expose] def splitOrList : BasicFormula P → List (BasicFormula P)
  | .or φ ψ => splitOrList φ ++ splitOrList ψ
  | φ => [φ]

/-- Flatten outer conjunctions into a list of conjuncts (for right-hand splitting). -/
@[expose] def splitAndList : BasicFormula P → List (BasicFormula P)
  | .and φ ψ => splitAndList φ ++ splitAndList ψ
  | φ => [φ]

@[simp] lemma splitOrList_prop (p : P) : (BasicFormula.prop p).splitOrList = [.prop p] := rfl
@[simp] lemma splitOrList_bot : (BasicFormula.bot : BasicFormula P).splitOrList = [.bot] := rfl
@[simp] lemma splitOrList_top : (BasicFormula.top : BasicFormula P).splitOrList = [.top] := rfl
@[simp] lemma splitOrList_and (φ ψ : BasicFormula P) :
    (φ.and ψ).splitOrList = [φ.and ψ] := rfl
@[simp] lemma splitOrList_or (φ ψ : BasicFormula P) :
    (φ.or ψ).splitOrList = φ.splitOrList ++ ψ.splitOrList := rfl
@[simp] lemma splitOrList_imp (φ ψ : BasicFormula P) :
    (φ.imp ψ).splitOrList = [φ.imp ψ] := rfl
@[simp] lemma splitOrList_box (φ : BasicFormula P) : φ.box.splitOrList = [φ.box] := rfl

@[simp] lemma splitAndList_prop (p : P) : (BasicFormula.prop p).splitAndList = [.prop p] := rfl
@[simp] lemma splitAndList_bot : (BasicFormula.bot : BasicFormula P).splitAndList = [.bot] := rfl
@[simp] lemma splitAndList_top : (BasicFormula.top : BasicFormula P).splitAndList = [.top] := rfl
@[simp] lemma splitAndList_and (φ ψ : BasicFormula P) :
    (φ.and ψ).splitAndList = φ.splitAndList ++ ψ.splitAndList := rfl
@[simp] lemma splitAndList_or (φ ψ : BasicFormula P) :
    (φ.or ψ).splitAndList = [φ.or ψ] := rfl
@[simp] lemma splitAndList_imp (φ ψ : BasicFormula P) :
    (φ.imp ψ).splitAndList = [φ.imp ψ] := rfl
@[simp] lemma splitAndList_box (φ : BasicFormula P) : φ.box.splitAndList = [φ.box] := rfl

@[simp] lemma distribAnt_prop (p : P) : (BasicFormula.prop p).distribAnt = .prop p := rfl
@[simp] lemma distribAnt_bot : (BasicFormula.bot : BasicFormula P).distribAnt = .bot := rfl
@[simp] lemma distribAnt_top : (BasicFormula.top : BasicFormula P).distribAnt = .top := rfl
@[simp] lemma distribAnt_and (φ ψ : BasicFormula P) :
    (φ.and ψ).distribAnt = distribAnd φ.distribAnt ψ.distribAnt := rfl
@[simp] lemma distribAnt_or (φ ψ : BasicFormula P) :
    (φ.or ψ).distribAnt = .or φ.distribAnt ψ.distribAnt := rfl
@[simp] lemma distribAnt_imp (φ ψ : BasicFormula P) :
    (φ.imp ψ).distribAnt = .imp φ.distribAnt ψ.distribAnt := rfl
@[simp] lemma distribAnt_box (φ : BasicFormula P) : φ.box.distribAnt = φ.distribAnt.box := rfl

@[simp] lemma distribSuc_prop (p : P) : (BasicFormula.prop p).distribSuc = .prop p := rfl
@[simp] lemma distribSuc_bot : (BasicFormula.bot : BasicFormula P).distribSuc = .bot := rfl
@[simp] lemma distribSuc_top : (BasicFormula.top : BasicFormula P).distribSuc = .top := rfl
@[simp] lemma distribSuc_and (φ ψ : BasicFormula P) :
    (φ.and ψ).distribSuc = .and φ.distribSuc ψ.distribSuc := rfl
@[simp] lemma distribSuc_or (φ ψ : BasicFormula P) :
    (φ.or ψ).distribSuc = distribOr φ.distribSuc ψ.distribSuc := rfl
@[simp] lemma distribSuc_imp (φ ψ : BasicFormula P) :
    (φ.imp ψ).distribSuc = distribImp φ.distribSuc ψ.distribSuc := rfl
@[simp] lemma distribSuc_box (φ : BasicFormula P) :
    φ.box.distribSuc = distribBox φ.distribSuc := rfl

private lemma mem_splitOrList_distribAndRight_iff (a b c : BasicFormula P) :
    c ∈ (distribAndRight a b).splitOrList ↔ ∃ y ∈ b.splitOrList, c = .and a y := by
  induction b with
  | or b₁ b₂ ih₁ ih₂ =>
    simp only [distribAndRight, splitOrList_or, List.mem_append, ih₁, ih₂]
    exact ⟨by rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) <;> exact ⟨y, by simp [hy], rfl⟩,
      fun ⟨y, hy, hc⟩ ↦ hy.elim (fun hy ↦ Or.inl ⟨y, hy, hc⟩) (fun hy ↦ Or.inr ⟨y, hy, hc⟩)⟩
  | prop _ | bot | top | and _ _ | imp _ _ | box _ =>
    simp [distribAndRight]

/-- Elements of `(distribAnd a b).splitOrList` are conjunctions of elements from `a.splitOrList`
and `b.splitOrList`. -/
lemma mem_splitOrList_distribAnd_iff (a b c : BasicFormula P) :
    c ∈ (distribAnd a b).splitOrList ↔
      ∃ x ∈ a.splitOrList, ∃ y ∈ b.splitOrList, c = .and x y := by
  induction a with
  | or a₁ a₂ ih₁ ih₂ =>
    simp only [distribAnd, splitOrList_or, List.mem_append, ih₁, ih₂]
    exact ⟨by rintro (⟨x, hx, y, hy, rfl⟩ | ⟨x, hx, y, hy, rfl⟩) <;>
        exact ⟨x, by simp [hx], y, hy, rfl⟩,
      fun ⟨x, hx, y, hy, hc⟩ ↦
        hx.elim (fun hx ↦ Or.inl ⟨x, hx, y, hy, hc⟩) (fun hx ↦ Or.inr ⟨x, hx, y, hy, hc⟩)⟩
  | prop _ | bot | top | and _ _ | imp _ _ | box _ =>
    simp [distribAnd, mem_splitOrList_distribAndRight_iff]

private lemma mem_splitAndList_distribOrRight_iff (a b c : BasicFormula P) :
    c ∈ (distribOrRight a b).splitAndList ↔ ∃ y ∈ b.splitAndList, c = .or a y := by
  induction b with
  | and b₁ b₂ ih₁ ih₂ =>
    simp only [distribOrRight, splitAndList_and, List.mem_append, ih₁, ih₂]
    exact ⟨by rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) <;> exact ⟨y, by simp [hy], rfl⟩,
      fun ⟨y, hy, hc⟩ ↦ hy.elim (fun hy ↦ Or.inl ⟨y, hy, hc⟩) (fun hy ↦ Or.inr ⟨y, hy, hc⟩)⟩
  | prop _ | bot | top | or _ _ | imp _ _ | box _ =>
    simp [distribOrRight]

/-- Elements of `(distribOr a b).splitAndList` are disjunctions of elements from `a.splitAndList`
and `b.splitAndList`. -/
lemma mem_splitAndList_distribOr_iff (a b c : BasicFormula P) :
    c ∈ (distribOr a b).splitAndList ↔
      ∃ x ∈ a.splitAndList, ∃ y ∈ b.splitAndList, c = .or x y := by
  induction a with
  | and a₁ a₂ ih₁ ih₂ =>
    simp only [distribOr, splitAndList_and, List.mem_append, ih₁, ih₂]
    exact ⟨by rintro (⟨x, hx, y, hy, rfl⟩ | ⟨x, hx, y, hy, rfl⟩) <;>
        exact ⟨x, by simp [hx], y, hy, rfl⟩,
      fun ⟨x, hx, y, hy, hc⟩ ↦
        hx.elim (fun hx ↦ Or.inl ⟨x, hx, y, hy, hc⟩) (fun hx ↦ Or.inr ⟨x, hx, y, hy, hc⟩)⟩
  | prop _ | bot | top | or _ _ | imp _ _ | box _ =>
    simp [distribOr, mem_splitAndList_distribOrRight_iff]

/-- Distributing $\Box$ over conjunction maps `Box` over `splitAndList`. -/
lemma splitAndList_distribBox (a : BasicFormula P) :
    (distribBox a).splitAndList = a.splitAndList.map .box := by
  induction a with
  | and a₁ a₂ ih₁ ih₂ => simp [distribBox, ih₁, ih₂]
  | prop _ | bot | top | or _ _ | imp _ _ | box _ => simp [distribBox]

/-- Distributing implication over right-hand conjunctions maps `.imp α` over `splitAndList`. -/
lemma splitAndList_distribImp (α b : BasicFormula P) :
    (distribImp α b).splitAndList = b.splitAndList.map (.imp α) := by
  induction b with
  | and b₁ b₂ ih₁ ih₂ => simp [distribImp, ih₁, ih₂]
  | prop _ | bot | top | or _ _ | imp _ _ | box _ => simp [distribImp]

private lemma evalRO12_distribAndRight {X : Type w} {N : Type v} (M : FMModel X P N)
    (a b : BasicFormula P) :
    ((distribAndRight a b).toFormula (N := N)).evalRO12 M =
      (a.toFormula (N := N)).evalRO12 M ⊓ (b.toFormula (N := N)).evalRO12 M := by
  induction b with
  | or b₁ b₂ ih₁ ih₂ =>
    simp only [distribAndRight, toFormula_or, Formula.evalRO12_or, ih₁, ih₂, inf_sup_left]
  | prop _ | bot | top | and _ _ | imp _ _ | box _ =>
    simp only [distribAndRight, toFormula_and, Formula.evalRO12_and]

/-- Semantic preservation of `distribAnd` in every modal FM model. -/
lemma evalRO12_distribAnd {X : Type w} {N : Type v} (M : FMModel X P N) (a b : BasicFormula P) :
    ((distribAnd a b).toFormula (N := N)).evalRO12 M =
      (a.toFormula (N := N)).evalRO12 M ⊓ (b.toFormula (N := N)).evalRO12 M := by
  induction a with
  | or a₁ a₂ ih₁ ih₂ =>
    simp only [distribAnd, toFormula_or, Formula.evalRO12_or, ih₁, ih₂, inf_sup_right]
  | prop _ | bot | top | and _ _ | imp _ _ | box _ =>
    exact evalRO12_distribAndRight M _ b

/-- Semantic preservation of `distribAnt` in every modal FM model. -/
theorem evalRO12_distribAnt {X : Type w} {N : Type v} (M : FMModel X P N) (φ : BasicFormula P) :
    ((distribAnt φ).toFormula (N := N)).evalRO12 M = (φ.toFormula (N := N)).evalRO12 M := by
  induction φ with
  | and φ ψ ih₁ ih₂ =>
    simp only [distribAnt, evalRO12_distribAnd, toFormula_and, Formula.evalRO12_and, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ =>
    simp only [distribAnt, toFormula_or, Formula.evalRO12_or, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ =>
    simp only [distribAnt, toFormula_imp, Formula.evalRO12_imp, ih₁, ih₂]
  | box φ ih =>
    simp only [distribAnt, toFormula_box, Formula.evalRO12_box, ih]
  | prop _ | bot | top => rfl

private lemma evalRO12_distribOrRight {X : Type w} {N : Type v} (M : FMModel X P N)
    (a b : BasicFormula P) :
    ((distribOrRight a b).toFormula (N := N)).evalRO12 M =
      (a.toFormula (N := N)).evalRO12 M ⊔ (b.toFormula (N := N)).evalRO12 M := by
  induction b with
  | and b₁ b₂ ih₁ ih₂ =>
    simp only [distribOrRight, toFormula_and, Formula.evalRO12_and, ih₁, ih₂, sup_inf_left]
  | prop _ | bot | top | or _ _ | imp _ _ | box _ =>
    simp only [distribOrRight, toFormula_or, Formula.evalRO12_or]

/-- Semantic preservation of `distribOr` in every modal FM model. -/
lemma evalRO12_distribOr {X : Type w} {N : Type v} (M : FMModel X P N) (a b : BasicFormula P) :
    ((distribOr a b).toFormula (N := N)).evalRO12 M =
      (a.toFormula (N := N)).evalRO12 M ⊔ (b.toFormula (N := N)).evalRO12 M := by
  induction a with
  | and a₁ a₂ ih₁ ih₂ =>
    simp only [distribOr, toFormula_and, Formula.evalRO12_and, ih₁, ih₂, sup_inf_right]
  | prop _ | bot | top | or _ _ | imp _ _ | box _ =>
    exact evalRO12_distribOrRight M _ b

/-- Semantic preservation of `distribImp` in every modal FM model. -/
lemma evalRO12_distribImp {X : Type w} {N : Type v} (M : FMModel X P N)
    (α β : BasicFormula P) :
    ((distribImp α β).toFormula (N := N)).evalRO12 M =
      (α.toFormula (N := N)).evalRO12 M ⇨ (β.toFormula (N := N)).evalRO12 M := by
  induction β with
  | and β₁ β₂ ih₁ ih₂ =>
    simp only [distribImp, toFormula_and, Formula.evalRO12_and, ih₁, ih₂, himp_inf_distrib]
  | prop _ | bot | top | or _ _ | imp _ _ | box _ =>
    simp only [distribImp, toFormula_imp, Formula.evalRO12_imp]

/-- Semantic preservation of `distribBox` in every modal FM model. -/
lemma evalRO12_distribBox {X : Type w} {N : Type v} (M : FMModel X P N) (α : BasicFormula P) :
    ((distribBox α).toFormula (N := N)).evalRO12 M =
      M.frame.boxRO12 ((α.toFormula (N := N)).evalRO12 M) := by
  induction α with
  | and α₁ α₂ ih₁ ih₂ =>
    simp only [distribBox, toFormula_and, Formula.evalRO12_and, ih₁, ih₂,
      ← FMModalFrame.toHeytingAlgebraWithOp_box]
    exact (M.frame.toHeytingAlgebraWithOp.map_inf _ _).symm
  | prop _ | bot | top | or _ _ | imp _ _ | box _ =>
    simp only [distribBox, toFormula_box, Formula.evalRO12_box]

/-- Semantic preservation of `distribSuc` in every modal FM model. -/
theorem evalRO12_distribSuc {X : Type w} {N : Type v} (M : FMModel X P N) (φ : BasicFormula P) :
    ((distribSuc φ).toFormula (N := N)).evalRO12 M = (φ.toFormula (N := N)).evalRO12 M := by
  induction φ with
  | and φ ψ ih₁ ih₂ =>
    simp only [distribSuc, toFormula_and, Formula.evalRO12_and, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ =>
    simp only [distribSuc, evalRO12_distribOr, toFormula_or, Formula.evalRO12_or, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ =>
    simp only [distribSuc, evalRO12_distribImp, toFormula_imp, Formula.evalRO12_imp, ih₁, ih₂]
  | box φ ih =>
    simp only [distribSuc, evalRO12_distribBox, toFormula_box, Formula.evalRO12_box, ih]
  | prop _ | bot | top => rfl

/-- Syntactic normal-form predicate asserting that no subformula has the antecedent distribution
redex form $(\beta \lor \gamma) \land \alpha$ or $\alpha \land (\beta \lor \gamma)$. -/
def NoAntRedex : BasicFormula P → Prop
  | .prop _ | .bot | .top => True
  | .and φ ψ =>
      (∀ β γ, φ ≠ .or β γ) ∧ (∀ β γ, ψ ≠ .or β γ) ∧ NoAntRedex φ ∧ NoAntRedex ψ
  | .or φ ψ | .imp φ ψ => NoAntRedex φ ∧ NoAntRedex ψ
  | .box φ => NoAntRedex φ

/-- When `α` is not an outer conjunction, `distribBox α = .box α`. -/
lemma distribBox_of_ne_and {α : BasicFormula P} (h : ∀ x y, α ≠ .and x y) :
    distribBox α = .box α := by
  cases α with
  | and x y => exact False.elim (h x y rfl)
  | prop _ | bot | top | or _ _ | imp _ _ | box _ => rfl

/-- When `β` is not an outer conjunction, `distribImp α β = .imp α β`. -/
lemma distribImp_of_ne_and (α : BasicFormula P) {β : BasicFormula P}
    (h : ∀ x y, β ≠ .and x y) : distribImp α β = .imp α β := by
  cases β with
  | and x y => exact False.elim (h x y rfl)
  | prop _ | bot | top | or _ _ | imp _ _ | box _ => rfl

private lemma noAntRedex_distribAndRight {a b : BasicFormula P}
    (haNotOr : ∀ β γ, a ≠ .or β γ) (ha : a.NoAntRedex) (hb : b.NoAntRedex) :
    (distribAndRight a b).NoAntRedex := by
  induction b with
  | or b₁ b₂ ih₁ ih₂ => exact ⟨ih₁ hb.1, ih₂ hb.2⟩
  | prop _ | bot | top | and _ _ | imp _ _ | box _ =>
    exact ⟨haNotOr, (fun _ _ h ↦ nomatch h), ha, hb⟩

private lemma noAntRedex_distribAnd {a b : BasicFormula P}
    (ha : a.NoAntRedex) (hb : b.NoAntRedex) : (distribAnd a b).NoAntRedex := by
  induction a with
  | or a₁ a₂ ih₁ ih₂ => exact ⟨ih₁ ha.1, ih₂ ha.2⟩
  | prop _ | bot | top | and _ _ | imp _ _ | box _ =>
    exact noAntRedex_distribAndRight (fun _ _ h ↦ nomatch h) ha hb

/-- Exhaustiveness of `distribAnt`: `φ.distribAnt` contains zero antecedent distribution redexes
anywhere in its syntax tree. -/
theorem noAntRedex_distribAnt (φ : BasicFormula P) : φ.distribAnt.NoAntRedex := by
  induction φ with
  | prop _ | bot | top => trivial
  | and _ _ ih₁ ih₂ => exact noAntRedex_distribAnd ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | imp _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | box _ ih => exact ih

/-- Syntactic normal-form predicate asserting that no subformula has any of the four succedent
distribution redex forms $(\beta \land \gamma) \lor \alpha$, $\alpha \lor (\beta \land \gamma)$,
$\alpha \to (\beta \land \gamma)$, or $\Box(\alpha \land \beta)$. -/
def NoSucRedex : BasicFormula P → Prop
  | .prop _ | .bot | .top => True
  | .and φ ψ => NoSucRedex φ ∧ NoSucRedex ψ
  | .or φ ψ =>
      (∀ β γ, φ ≠ .and β γ) ∧ (∀ β γ, ψ ≠ .and β γ) ∧ NoSucRedex φ ∧ NoSucRedex ψ
  | .imp φ ψ => (∀ β γ, ψ ≠ .and β γ) ∧ NoSucRedex φ ∧ NoSucRedex ψ
  | .box φ => (∀ β γ, φ ≠ .and β γ) ∧ NoSucRedex φ

private lemma noSucRedex_distribOrRight {a b : BasicFormula P}
    (haNotAnd : ∀ β γ, a ≠ .and β γ) (ha : a.NoSucRedex) (hb : b.NoSucRedex) :
    (distribOrRight a b).NoSucRedex := by
  induction b with
  | and b₁ b₂ ih₁ ih₂ => exact ⟨ih₁ hb.1, ih₂ hb.2⟩
  | prop _ | bot | top | or _ _ | imp _ _ | box _ =>
    exact ⟨haNotAnd, (fun _ _ h ↦ nomatch h), ha, hb⟩

private lemma noSucRedex_distribOr {a b : BasicFormula P}
    (ha : a.NoSucRedex) (hb : b.NoSucRedex) : (distribOr a b).NoSucRedex := by
  induction a with
  | and a₁ a₂ ih₁ ih₂ => exact ⟨ih₁ ha.1, ih₂ ha.2⟩
  | prop _ | bot | top | or _ _ | imp _ _ | box _ =>
    exact noSucRedex_distribOrRight (fun _ _ h ↦ nomatch h) ha hb

private lemma noSucRedex_distribImp {α β : BasicFormula P}
    (hα : α.NoSucRedex) (hβ : β.NoSucRedex) : (distribImp α β).NoSucRedex := by
  induction β with
  | and β₁ β₂ ih₁ ih₂ => exact ⟨ih₁ hβ.1, ih₂ hβ.2⟩
  | prop _ | bot | top | or _ _ | imp _ _ | box _ =>
    exact ⟨(fun _ _ h ↦ nomatch h), hα, hβ⟩

private lemma noSucRedex_distribBox {α : BasicFormula P} (hα : α.NoSucRedex) :
    (distribBox α).NoSucRedex := by
  induction α with
  | and α₁ α₂ ih₁ ih₂ => exact ⟨ih₁ hα.1, ih₂ hα.2⟩
  | prop _ | bot | top | or _ _ | imp _ _ | box _ =>
    exact ⟨(fun _ _ h ↦ nomatch h), hα⟩

/-- Exhaustiveness of `distribSuc`: `φ.distribSuc` contains zero succedent distribution redexes
anywhere in its syntax tree. -/
theorem noSucRedex_distribSuc (φ : BasicFormula P) : φ.distribSuc.NoSucRedex := by
  induction φ with
  | prop _ | bot | top => trivial
  | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | or _ _ ih₁ ih₂ => exact noSucRedex_distribOr ih₁ ih₂
  | imp _ _ ih₁ ih₂ => exact noSucRedex_distribImp ih₁ ih₂
  | box _ ih => exact noSucRedex_distribBox ih

/-- Soundness of left-hand disjunction splitting via `splitOrList`. -/
theorem evalRO12_splitOrList_le_iff {X : Type w} {N : Type v} (M : FMModel X P N)
    (φ : BasicFormula P) (Y : M.frame.toFMFrame.RO12) :
    (φ.toFormula (N := N)).evalRO12 M ≤ Y ↔
      ∀ a ∈ splitOrList φ, (a.toFormula (N := N)).evalRO12 M ≤ Y := by
  induction φ with
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [splitOrList, List.mem_append, toFormula_or, Formula.evalRO12_or, sup_le_iff,
      ih₁, ih₂]
    exact ⟨fun ⟨h1, h2⟩ a ha ↦ ha.elim (h1 a) (h2 a),
      fun h ↦ ⟨fun a ha ↦ h a (Or.inl ha), fun a ha ↦ h a (Or.inr ha)⟩⟩
  | prop _ | bot | top | and _ _ | imp _ _ | box _ =>
    simp only [splitOrList, List.mem_singleton, forall_eq]

/-- Soundness of right-hand conjunction splitting via `splitAndList`. -/
theorem le_evalRO12_splitAndList_iff {X : Type w} {N : Type v} (M : FMModel X P N)
    (Y : M.frame.toFMFrame.RO12) (ψ : BasicFormula P) :
    Y ≤ (ψ.toFormula (N := N)).evalRO12 M ↔
      ∀ b ∈ splitAndList ψ, Y ≤ (b.toFormula (N := N)).evalRO12 M := by
  induction ψ with
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [splitAndList, List.mem_append, toFormula_and, Formula.evalRO12_and, le_inf_iff,
      ih₁, ih₂]
    exact ⟨fun ⟨h1, h2⟩ b hb ↦ hb.elim (h1 b) (h2 b),
      fun h ↦ ⟨fun b hb ↦ h b (Or.inl hb), fun b hb ↦ h b (Or.inr hb)⟩⟩
  | prop _ | bot | top | or _ _ | imp _ _ | box _ =>
    simp only [splitAndList, List.mem_singleton, forall_eq]

end BasicFormula

/-! ### Stage 1 combined transformation and soundness -/

section Stage1Algorithm

variable {P : Type u}

/-- Stage 1 of $\mathsf{ALBA}$ on a basic modal formula $\theta$: if $\theta = \varphi \to \psi$,
applies `BasicFormula.distribAnt` / `BasicFormula.distribSuc`, splits $\lor$ on the left and $\land$
on the right, and applies the first-approximation rule using nominal `0 : ℕ`. Returns `none` if
$\theta$ is not an implication. -/
@[expose] def albaStage1 : BasicFormula P → Option (List (QuasiInequality P ℕ))
  | .imp φ ψ =>
      let lhsList := (φ.distribAnt).splitOrList
      let rhsList := (ψ.distribSuc).splitAndList
      some <| lhsList.flatMap fun a ↦
        rhsList.map fun b ↦
          QuasiInequality.mk [⟨.nom 0, a.toFormula⟩] ⟨.nom 0, b.toFormula⟩
  | _ => none

@[simp] lemma albaStage1_imp (φ ψ : BasicFormula P) :
    albaStage1 (.imp φ ψ) =
      some ((φ.distribAnt).splitOrList.flatMap fun a ↦
        (ψ.distribSuc).splitAndList.map fun b ↦
          QuasiInequality.mk [⟨.nom 0, a.toFormula⟩] ⟨.nom 0, b.toFormula⟩) := rfl

/-- Soundness of Stage 1: whenever `albaStage1 θ = some qs`, frame validity of `θ` is equivalent
to validity of every initial system `q ∈ qs`. -/
theorem validOn_iff_albaStage1 {X : Type w} (F : FMModalFrame X)
    {θ : BasicFormula P} {qs : List (QuasiInequality P ℕ)} (h : albaStage1 θ = some qs) :
    θ.ValidOn F ↔ ∀ q ∈ qs, q.ValidOn F := by
  cases θ with
  | imp φ ψ =>
    simp only [albaStage1, Option.some.injEq] at h
    subst h
    have himp : (BasicFormula.imp φ ψ).ValidOn F ↔
        (Inequality.mk (φ.distribAnt.toFormula (N := ℕ))
          (ψ.distribSuc.toFormula (N := ℕ))).ValidOn F := by
      rw [BasicFormula.validOn_iff_toFormula_validOn F _ ℕ, BasicFormula.toFormula_imp,
        F.validOn_imp_iff_ineq]
      constructor <;> intro hv
      · rw [Inequality.validOn_iff] at hv ⊢
        intro V
        have hV := (Inequality.globallyTrue_iff_evalRO12_le ⟨F, V⟩ _).mp (hv V)
        rw [Inequality.globallyTrue_iff_evalRO12_le]
        dsimp only
        rw [BasicFormula.evalRO12_distribAnt, BasicFormula.evalRO12_distribSuc]
        exact hV
      · rw [Inequality.validOn_iff] at hv ⊢
        intro V
        have hV := (Inequality.globallyTrue_iff_evalRO12_le ⟨F, V⟩ _).mp (hv V)
        dsimp only at hV
        rw [BasicFormula.evalRO12_distribAnt, BasicFormula.evalRO12_distribSuc] at hV
        exact (Inequality.globallyTrue_iff_evalRO12_le ⟨F, V⟩ _).mpr hV
    rw [himp]
    have hsplit : (Inequality.mk (φ.distribAnt.toFormula (N := ℕ))
          (ψ.distribSuc.toFormula (N := ℕ))).ValidOn F ↔
        ∀ a ∈ φ.distribAnt.splitOrList, ∀ b ∈ ψ.distribSuc.splitAndList,
          (Inequality.mk (a.toFormula (N := ℕ)) (b.toFormula (N := ℕ))).ValidOn F := by
      constructor
      · intro hv a ha b hb
        rw [Inequality.validOn_iff] at hv ⊢
        intro V
        have hV := (Inequality.globallyTrue_iff_evalRO12_le ⟨F, V⟩ _).mp (hv V)
        have haLe : (a.toFormula (N := ℕ)).evalRO12 ⟨F, V⟩ ≤
            (φ.distribAnt.toFormula (N := ℕ)).evalRO12 ⟨F, V⟩ :=
          ((BasicFormula.evalRO12_splitOrList_le_iff ⟨F, V⟩ φ.distribAnt _).mp le_rfl) a ha
        have hbLe : (ψ.distribSuc.toFormula (N := ℕ)).evalRO12 ⟨F, V⟩ ≤
            (b.toFormula (N := ℕ)).evalRO12 ⟨F, V⟩ :=
          ((BasicFormula.le_evalRO12_splitAndList_iff ⟨F, V⟩ _ ψ.distribSuc).mp le_rfl) b hb
        exact (Inequality.globallyTrue_iff_evalRO12_le ⟨F, V⟩ _).mpr (haLe.trans (hV.trans hbLe))
      · intro hv
        rw [Inequality.validOn_iff]
        intro V
        rw [Inequality.globallyTrue_iff_evalRO12_le, BasicFormula.evalRO12_splitOrList_le_iff]
        intro a ha
        rw [BasicFormula.le_evalRO12_splitAndList_iff]
        intro b hb
        exact (Inequality.globallyTrue_iff_evalRO12_le ⟨F, V⟩ _).mp
          ((Inequality.validOn_iff _ _).mp (hv a ha b hb) V)
    rw [hsplit]
    simp only [List.mem_flatMap, List.mem_map, forall_exists_index, and_imp]
    constructor
    · rintro hv q a ha b hb rfl
      exact (validOn_firstApprox_iff F (Formula.not_hasNom_toFormula 0 a)
        (Formula.not_hasNom_toFormula 0 b)).mp (hv a ha b hb)
    · intro hv a ha b hb
      exact (validOn_firstApprox_iff F (Formula.not_hasNom_toFormula 0 a)
        (Formula.not_hasNom_toFormula 0 b)).mpr (hv _ a ha b hb rfl)
  | prop _ | bot | top | and _ _ | or _ _ | box _ => simp [albaStage1] at h

end Stage1Algorithm

/-! ### Stage 2: Premise reduction and deleting trivial top premises -/

section Stage2PremiseReduction

variable {P : Type u} {N : Type v}

/-- Premise congruence helper for quasi-inequality frame validity. -/
lemma validOn_quasi_premises_congr {X : Type w} (F : FMModalFrame X)
    {S₁ S₂ : List (Inequality P N)} {c : Inequality P N}
    (h : ∀ V : Valuation F P N,
      (∀ ineq ∈ S₁, ineq.GloballyTrue ⟨F, V⟩) ↔ (∀ ineq ∈ S₂, ineq.GloballyTrue ⟨F, V⟩)) :
    (QuasiInequality.mk S₁ c).ValidOn F ↔ (QuasiInequality.mk S₂ c).ValidOn F := by
  simp only [QuasiInequality.validOn_iff, QuasiInequality.globallyTrue_iff]
  exact ⟨fun hv V hS ↦ hv V ((h V).mpr hS), fun hv V hS ↦ hv V ((h V).mp hS)⟩

/-- Core structural recursion for Stage 2 premise reduction (`lhs ≤ rhs`). -/
@[expose] def reducePremiseCore (lhs : Formula P N) : Formula P N → List (Inequality P N)
  | .and rhs₁ rhs₂ => reducePremiseCore lhs rhs₁ ++ reducePremiseCore lhs rhs₂
  | .box rhs => reducePremiseCore (.blackDia lhs) rhs
  | .imp α rhs => reducePremiseCore (.and lhs α) rhs
  | rhs => [⟨lhs, rhs⟩]

/-- Exhaustive Stage 2 reduction of a single premise inequality via premise $\land$-splitting,
$\Box$-residuation, and $\to$-residuation. -/
@[expose] def reducePremise (ineq : Inequality P N) : List (Inequality P N) :=
  reducePremiseCore ineq.lhs ineq.rhs

@[simp] lemma reducePremise_def (ineq : Inequality P N) :
    reducePremise ineq = reducePremiseCore ineq.lhs ineq.rhs := rfl

@[simp] lemma reducePremiseCore_prop (lhs : Formula P N) (p : P) :
    reducePremiseCore lhs (.prop p) = [⟨lhs, .prop p⟩] := rfl
@[simp] lemma reducePremiseCore_bot (lhs : Formula P N) :
    reducePremiseCore lhs .bot = [⟨lhs, .bot⟩] := rfl
@[simp] lemma reducePremiseCore_top (lhs : Formula P N) :
    reducePremiseCore lhs .top = [⟨lhs, .top⟩] := rfl
@[simp] lemma reducePremiseCore_nom (lhs : Formula P N) (i : N) :
    reducePremiseCore lhs (.nom i) = [⟨lhs, .nom i⟩] := rfl
@[simp] lemma reducePremiseCore_and (lhs rhs₁ rhs₂ : Formula P N) :
    reducePremiseCore lhs (.and rhs₁ rhs₂) =
      reducePremiseCore lhs rhs₁ ++ reducePremiseCore lhs rhs₂ := rfl
@[simp] lemma reducePremiseCore_or (lhs rhs₁ rhs₂ : Formula P N) :
    reducePremiseCore lhs (.or rhs₁ rhs₂) = [⟨lhs, .or rhs₁ rhs₂⟩] := rfl
@[simp] lemma reducePremiseCore_imp (lhs α rhs : Formula P N) :
    reducePremiseCore lhs (.imp α rhs) = reducePremiseCore (.and lhs α) rhs := rfl
@[simp] lemma reducePremiseCore_box (lhs rhs : Formula P N) :
    reducePremiseCore lhs (.box rhs) = reducePremiseCore (.blackDia lhs) rhs := rfl
@[simp] lemma reducePremiseCore_blackDia (lhs rhs : Formula P N) :
    reducePremiseCore lhs (.blackDia rhs) = [⟨lhs, .blackDia rhs⟩] := rfl

/-- Delete trivial premise inequalities of the form $\alpha \le \top$. -/
@[expose] def deleteTopPremises (S : List (Inequality P N)) : List (Inequality P N) :=
  S.filter fun ineq ↦ match ineq.rhs with | .top => false | _ => true

@[simp, grind =]
lemma mem_deleteTopPremises_iff {S : List (Inequality P N)} {ineq : Inequality P N} :
    ineq ∈ deleteTopPremises S ↔ ineq ∈ S ∧ ineq.rhs ≠ .top := by
  simp only [deleteTopPremises, List.mem_filter]
  cases hr : ineq.rhs <;> simp

/-- Membership helper for `deleteTopPremises`. -/
lemma mem_deleteTopPremises_imp {S : List (Inequality P N)} {ineq : Inequality P N}
    (h : ineq ∈ deleteTopPremises S) : ineq ∈ S :=
  (mem_deleteTopPremises_iff.mp h).1

/-- Model-level adequacy of `reducePremiseCore`. -/
lemma globallyTrue_reducePremiseCore_iff {X : Type w} (M : FMModel X P N) :
    ∀ (rhs lhs : Formula P N),
      (Inequality.mk lhs rhs).GloballyTrue M ↔
        ∀ r ∈ reducePremiseCore lhs rhs, r.GloballyTrue M := by
  intro rhs
  induction rhs with
  | and rhs₁ rhs₂ ih₁ ih₂ =>
    intro lhs
    simp only [reducePremiseCore, List.mem_append, globallyTrue_le_and_iff, ih₁, ih₂]
    exact ⟨fun ⟨h1, h2⟩ r hr ↦ hr.elim (h1 r) (h2 r),
      fun h ↦ ⟨fun r hr ↦ h r (Or.inl hr), fun r hr ↦ h r (Or.inr hr)⟩⟩
  | box rhs ih =>
    intro lhs
    rw [reducePremiseCore, globallyTrue_le_box_iff]
    exact ih (.blackDia lhs)
  | imp α rhs _ ih =>
    intro lhs
    rw [reducePremiseCore, globallyTrue_le_imp_iff]
    exact ih (.and lhs α)
  | prop _ | bot | top | nom _ | or _ _ | blackDia _ =>
    intro lhs
    simp [reducePremiseCore]

/-- Model-level adequacy of `reducePremise`. -/
theorem globallyTrue_reducePremise_iff {X : Type w} (M : FMModel X P N) (ineq : Inequality P N) :
    ineq.GloballyTrue M ↔ ∀ r ∈ reducePremise ineq, r.GloballyTrue M :=
  globallyTrue_reducePremiseCore_iff M ineq.rhs ineq.lhs

/-- Model-level adequacy of `deleteTopPremises`. -/
theorem globallyTrue_deleteTopPremises_iff {X : Type w} (M : FMModel X P N)
    (S : List (Inequality P N)) :
    (∀ ineq ∈ deleteTopPremises S, ineq.GloballyTrue M) ↔
      ∀ ineq ∈ S, ineq.GloballyTrue M := by
  simp only [mem_deleteTopPremises_iff]
  constructor
  · intro h ineq hineq
    by_cases hr : ineq.rhs = .top
    · rw [Inequality.globallyTrue_iff]
      intro w _
      simp [hr]
    · exact h ineq ⟨hineq, hr⟩
  · intro h ineq ⟨hineq, _⟩
    exact h ineq hineq

private lemma hasNom_reducePremiseCore {i : N} :
    ∀ (rhs lhs : Formula P N) {r : Inequality P N},
      r ∈ reducePremiseCore lhs rhs → r.HasNom i → (lhs.HasNom i ∨ rhs.HasNom i) := by
  intro rhs
  induction rhs with
  | and rhs₁ rhs₂ ih₁ ih₂ =>
    intro lhs r hr hi
    simp only [reducePremiseCore, List.mem_append] at hr
    rcases hr with hr | hr
    · rcases ih₁ lhs hr hi with h | h
      · exact Or.inl h
      · exact Or.inr ((Formula.hasNom_and i rhs₁ rhs₂).mpr (Or.inl h))
    · rcases ih₂ lhs hr hi with h | h
      · exact Or.inl h
      · exact Or.inr ((Formula.hasNom_and i rhs₁ rhs₂).mpr (Or.inr h))
  | box rhs ih =>
    intro lhs r hr hi
    have h := ih (.blackDia lhs) hr hi
    simpa only [Formula.hasNom_blackDia, Formula.hasNom_box] using h
  | imp α rhs _ ih =>
    intro lhs r hr hi
    rcases ih (.and lhs α) hr hi with h | h
    · simp only [Formula.hasNom_and] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr ((Formula.hasNom_imp i α rhs).mpr (Or.inl h))
    · exact Or.inr ((Formula.hasNom_imp i α rhs).mpr (Or.inr h))
  | prop _ | bot | top | nom _ | or _ _ | blackDia _ =>
    intro lhs r hr hi
    simp only [reducePremiseCore, List.mem_singleton] at hr
    subst hr
    exact (Inequality.hasNom_iff).mp hi

/-- All nominals occurring in `reducePremise ineq` come from `ineq`. -/
lemma hasNom_reducePremise {i : N} {ineq r : Inequality P N}
    (hr : r ∈ reducePremise ineq) (hi : r.HasNom i) : ineq.HasNom i :=
  (Inequality.hasNom_iff).mpr (hasNom_reducePremiseCore ineq.rhs ineq.lhs hr hi)

end Stage2PremiseReduction

end Papers.arxiv_2210_02216
