module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyu Wang, Yanjing Wang, and Yunsong Wang, "An Epistemic Interpretation of Tensor Disjunction",
arXiv:2203.13970 (v1), https://arxiv.org/abs/2203.13970. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2203_13970.Expressivity

/-!
# Tautologies, Substitution Admissibility, and $\mathtt{SUB_\forall}$ Counterexamples

Propositional tautology semantics (`evalProp`, `IsPropTaut`), syntactic extraction of
$\mathbf{PL}^\otimes$-formulas (`toPL?`, `IsClassicalProp`), capture-avoiding substitution
(`substVar`, `IsFreeFor`), admissibility predicates (`OccursFreeInKh`,
`OccursFreeInAnnounceBody`, `AdmissibleSubst`), the semantic Substitution Lemma
(`satisfies_substVar_iff`), and compiling counterexamples to the unguarded $\mathtt{SUB_\forall}$
schema in `arXiv:2203.13970v1`, proved under standard Lean axioms.

## Main declarations

- Propositional tautologies & classical fragment: `PALKhPiFormula.IsClassicalProp`,
  `PALKhPiFormula.toPL?`, `PALKhPiFormula.satisfies_restrict_of_isClassicalProp`,
  `PALKhPiFormula.evalProp`, `PALKhPiFormula.IsPropTaut`, `PALKhPiFormula.IsPropTaut.valid`.
- Substitution & admissibility: `PALKhPiFormula.substVar`, `PALKhPiFormula.IsFreeFor`,
  `PALKhPiFormula.OccursFreeInKh`, `PALKhPiFormula.OccursFreeInAnnounceBody`,
  `PALKhPiFormula.AdmissibleSubst`, `PALKhPiFormula.satisfies_substVar_iff`.
- Source erratum witnesses: `PALKhPiFormula.not_valid_subforall_kh_ofPL`,
  `PALKhPiFormula.not_valid_subforall_announce_k`.

## Source correspondence

Corresponds to the substitution and tautology definitions of Section 4 (`\label{sec.axiom}`) of
`arXiv:2203.13970v1` (`arxivtensor.tex`):
- `\TAUT`: `PALKhPiFormula.evalProp`, `PALKhPiFormula.IsPropTaut`,
  `PALKhPiFormula.IsPropTaut.valid`.
- `\subforall`: `PALKhPiFormula.substVar`, `PALKhPiFormula.IsFreeFor`,
  `PALKhPiFormula.AdmissibleSubst`, `PALKhPiFormula.satisfies_substVar_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2203_13970

universe u w

namespace PALKhPiFormula
section SubstitutionAndTautology
variable {P : Type u}

/-- Fragment predicate characterizing purely classical propositional $\mathbf{PALKh\Pi}$-formulas
(those free of $\mathsf{K}$, $\mathsf{Kh}$, $\forall$, and $[\cdot]$). -/
def IsClassicalProp : PALKhPiFormula P → Prop
  | var _ | bot => True
  | and φ ψ | or φ ψ | tensor φ ψ | imp φ ψ => φ.IsClassicalProp ∧ ψ.IsClassicalProp
  | k _ | kh _ | all _ _ | announce _ _ => False

@[simp, grind =] lemma isClassicalProp_var (p : P) : (var p).IsClassicalProp ↔ True := Iff.rfl
@[simp, grind =] lemma isClassicalProp_bot : (bot : PALKhPiFormula P).IsClassicalProp ↔ True :=
  Iff.rfl
@[simp, grind =] lemma isClassicalProp_and (φ ψ : PALKhPiFormula P) :
    (φ.and ψ).IsClassicalProp ↔ φ.IsClassicalProp ∧ ψ.IsClassicalProp := Iff.rfl
@[simp, grind =] lemma isClassicalProp_or (φ ψ : PALKhPiFormula P) :
    (φ.or ψ).IsClassicalProp ↔ φ.IsClassicalProp ∧ ψ.IsClassicalProp := Iff.rfl
@[simp, grind =] lemma isClassicalProp_tensor (φ ψ : PALKhPiFormula P) :
    (φ.tensor ψ).IsClassicalProp ↔ φ.IsClassicalProp ∧ ψ.IsClassicalProp := Iff.rfl
@[simp, grind =] lemma isClassicalProp_imp (φ ψ : PALKhPiFormula P) :
    (φ.imp ψ).IsClassicalProp ↔ φ.IsClassicalProp ∧ ψ.IsClassicalProp := Iff.rfl
@[simp, grind =] lemma isClassicalProp_k (φ : PALKhPiFormula P) :
    (k φ).IsClassicalProp ↔ False := Iff.rfl
@[simp, grind =] lemma isClassicalProp_kh (α : PLTensorFormula P) :
    (kh α).IsClassicalProp ↔ False := Iff.rfl
@[simp, grind =] lemma isClassicalProp_all (p : P) (φ : PALKhPiFormula P) :
    (all p φ).IsClassicalProp ↔ False := Iff.rfl
@[simp, grind =] lemma isClassicalProp_announce (ψ φ : PALKhPiFormula P) :
    (announce ψ φ).IsClassicalProp ↔ False := Iff.rfl

/-- Partial extraction of a `PLTensorFormula` from a classical propositional formula. -/
def toPL? : PALKhPiFormula P → Option (PLTensorFormula P)
  | var p => some (.var p)
  | bot => some .bot
  | and φ ψ => Option.bind φ.toPL? fun α ↦ Option.map (PLTensorFormula.and α) ψ.toPL?
  | or φ ψ => Option.bind φ.toPL? fun α ↦ Option.map (PLTensorFormula.or α) ψ.toPL?
  | tensor φ ψ => Option.bind φ.toPL? fun α ↦ Option.map (PLTensorFormula.tensor α) ψ.toPL?
  | imp φ ψ => Option.bind φ.toPL? fun α ↦ Option.map (PLTensorFormula.imp α) ψ.toPL?
  | k _ | kh _ | all _ _ | announce _ _ => none

@[simp] lemma toPL?_var (p : P) : (var p).toPL? = some (.var p) := rfl
@[simp] lemma toPL?_bot : (bot : PALKhPiFormula P).toPL? = some .bot := rfl
@[simp] lemma toPL?_ofPL (α : PLTensorFormula P) : (ofPL α).toPL? = some α := by
  induction α with
  | var _ | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp [toPL?, ih₁, ih₂]

/-- Classical propositional formulas are invariant under model restriction. -/
theorem satisfies_restrict_of_isClassicalProp {M : EpistemicModel.{u, w} P} {X : Set M.World}
    (hX : X.Nonempty) (x : (M.restrict X hX).World) {ψ : PALKhPiFormula P}
    (hψ : ψ.IsClassicalProp) :
    ψ.Satisfies (M.restrict X hX) x ↔ ψ.Satisfies M x.1 := by
  induction ψ with
  | var _ | bot => rfl
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ hψ.1) (ih₂ hψ.2)
  | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ => exact or_congr (ih₁ hψ.1) (ih₂ hψ.2)
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ hψ.1) (ih₂ hψ.2)
  | k _ | kh _ | all _ _ | announce _ _ => exact hψ.elim

/-- Boolean evaluation of a $\mathbf{PALKh\Pi}$-formula under an assignment `b` treating
non-propositional subformulas (`var`, `k`, `kh`, `all`, `announce`) as propositional atoms. -/
def evalProp (b : PALKhPiFormula P → Bool) : PALKhPiFormula P → Bool
  | bot => false
  | and φ ψ => evalProp b φ && evalProp b ψ
  | or φ ψ => evalProp b φ || evalProp b ψ
  | tensor φ ψ => evalProp b φ || evalProp b ψ
  | imp φ ψ => !(evalProp b φ) || evalProp b ψ
  | φ => b φ

@[simp, grind =] lemma evalProp_bot (b : PALKhPiFormula P → Bool) :
    (bot : PALKhPiFormula P).evalProp b = false := rfl
@[simp, grind =] lemma evalProp_and (b : PALKhPiFormula P → Bool) (φ ψ : PALKhPiFormula P) :
    (φ.and ψ).evalProp b = (φ.evalProp b && ψ.evalProp b) := rfl
@[simp, grind =] lemma evalProp_or (b : PALKhPiFormula P → Bool) (φ ψ : PALKhPiFormula P) :
    (φ.or ψ).evalProp b = (φ.evalProp b || ψ.evalProp b) := rfl
@[simp, grind =] lemma evalProp_tensor (b : PALKhPiFormula P → Bool) (φ ψ : PALKhPiFormula P) :
    (φ.tensor ψ).evalProp b = (φ.evalProp b || ψ.evalProp b) := rfl
@[simp, grind =] lemma evalProp_imp (b : PALKhPiFormula P → Bool) (φ ψ : PALKhPiFormula P) :
    (φ.imp ψ).evalProp b = (!(φ.evalProp b) || ψ.evalProp b) := rfl
@[simp, grind =] lemma evalProp_neg (b : PALKhPiFormula P → Bool) (φ : PALKhPiFormula P) :
    φ.neg.evalProp b = !(φ.evalProp b) := by simp [neg_def]
@[simp, grind =] lemma evalProp_top (b : PALKhPiFormula P → Bool) :
    (top : PALKhPiFormula P).evalProp b = true := by simp [top_def]

lemma evalProp_mapVar {Q : Type*} (f : P → Q) (b : PALKhPiFormula Q → Bool) (φ : PALKhPiFormula P) :
    (φ.mapVar f).evalProp b = φ.evalProp (fun θ ↦ b (θ.mapVar f)) := by
  induction φ with
  | var _ | k _ | kh _ | all _ _ | announce _ _ => rfl
  | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp [evalProp, ih₁, ih₂]

/-- Propositional tautology predicate: `φ.IsPropTaut` holds when `φ` evaluates to `true` under
every Boolean valuation of its modal/quantifier/atomic components. -/
def IsPropTaut (φ : PALKhPiFormula P) : Prop :=
  ∀ b : PALKhPiFormula P → Bool, φ.evalProp b = true

lemma isPropTaut_def (φ : PALKhPiFormula P) :
    φ.IsPropTaut = ∀ b : PALKhPiFormula P → Bool, φ.evalProp b = true := rfl

lemma IsPropTaut.mapVar {Q : Type*} (f : P → Q) {φ : PALKhPiFormula P} (h : φ.IsPropTaut) :
    (φ.mapVar f).IsPropTaut := fun b ↦ by
  rw [evalProp_mapVar]
  exact h (fun θ ↦ b (θ.mapVar f))

/-- Every propositional tautology is valid across all epistemic models. -/
theorem IsPropTaut.valid {φ : PALKhPiFormula P} (h : φ.IsPropTaut) : φ.Valid.{u, w} := by
  classical
  intro M x
  have hdec : ∀ θ : PALKhPiFormula P,
      θ.evalProp (fun χ ↦ decide (χ.Satisfies M x)) = decide (θ.Satisfies M x) := by
    intro θ
    induction θ with
    | bot => simp [evalProp]
    | and _ _ ih₁ ih₂ => simp [evalProp, ih₁, ih₂]
    | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ => simp [evalProp, ih₁, ih₂]
    | imp _ _ ih₁ ih₂ => simp [evalProp, ih₁, ih₂, imp_iff_not_or]
    | var _ | k _ | kh _ | all _ _ | announce _ _ => rfl
  exact of_decide_eq_true ((hdec φ).symm.trans (h _))

/-- Substitution `φ.substVar p ψ` ($\varphi[\psi / p]$) replacing free occurrences of `p` in `φ`
by `ψ`. Inside `kh α`, when `ψ` is classical propositional (`ψ.toPL? = some β`), `p` is
substituted syntactically in `α`; otherwise `kh α` is left unchanged. -/
noncomputable def substVar : PALKhPiFormula P → P → PALKhPiFormula P → PALKhPiFormula P
  | var q, p, ψ => @ite _ (q = p) (Classical.propDecidable _) ψ (var q)
  | bot, _, _ => bot
  | and φ₁ φ₂, p, ψ => (φ₁.substVar p ψ).and (φ₂.substVar p ψ)
  | or φ₁ φ₂, p, ψ => (φ₁.substVar p ψ).or (φ₂.substVar p ψ)
  | tensor φ₁ φ₂, p, ψ => (φ₁.substVar p ψ).tensor (φ₂.substVar p ψ)
  | imp φ₁ φ₂, p, ψ => (φ₁.substVar p ψ).imp (φ₂.substVar p ψ)
  | k φ, p, ψ => k (φ.substVar p ψ)
  | kh α, p, ψ =>
      match ψ.toPL? with
      | some β => kh (PLTensorFormula.substSingle p β α)
      | none => kh α
  | all q φ, p, ψ => @ite _ (q = p) (Classical.propDecidable _) (all q φ) (all q (φ.substVar p ψ))
  | announce φ₁ φ₂, p, ψ => announce (φ₁.substVar p ψ) (φ₂.substVar p ψ)

@[simp, grind =] lemma substVar_var_self (p : P) (ψ : PALKhPiFormula P) :
    (var p).substVar p ψ = ψ := by simp [substVar]
@[simp, grind =] lemma substVar_var_of_ne {p q : P} (h : q ≠ p) (ψ : PALKhPiFormula P) :
    (var q).substVar p ψ = var q := by simp [substVar, h]
@[simp, grind =] lemma substVar_bot (p : P) (ψ : PALKhPiFormula P) :
    (bot : PALKhPiFormula P).substVar p ψ = bot := rfl
@[simp, grind =] lemma substVar_and (p : P) (ψ φ₁ φ₂ : PALKhPiFormula P) :
    (φ₁.and φ₂).substVar p ψ = (φ₁.substVar p ψ).and (φ₂.substVar p ψ) := rfl
@[simp, grind =] lemma substVar_or (p : P) (ψ φ₁ φ₂ : PALKhPiFormula P) :
    (φ₁.or φ₂).substVar p ψ = (φ₁.substVar p ψ).or (φ₂.substVar p ψ) := rfl
@[simp, grind =] lemma substVar_tensor (p : P) (ψ φ₁ φ₂ : PALKhPiFormula P) :
    (φ₁.tensor φ₂).substVar p ψ = (φ₁.substVar p ψ).tensor (φ₂.substVar p ψ) := rfl
@[simp, grind =] lemma substVar_imp (p : P) (ψ φ₁ φ₂ : PALKhPiFormula P) :
    (φ₁.imp φ₂).substVar p ψ = (φ₁.substVar p ψ).imp (φ₂.substVar p ψ) := rfl
@[simp, grind =] lemma substVar_k (p : P) (ψ φ : PALKhPiFormula P) :
    (k φ).substVar p ψ = k (φ.substVar p ψ) := rfl
@[simp, grind =] lemma substVar_all_self (p : P) (ψ φ : PALKhPiFormula P) :
    (all p φ).substVar p ψ = all p φ := by simp [substVar]
@[simp, grind =] lemma substVar_all_of_ne {p q : P} (h : q ≠ p) (ψ φ : PALKhPiFormula P) :
    (all q φ).substVar p ψ = all q (φ.substVar p ψ) := by simp [substVar, h]
@[simp, grind =] lemma substVar_announce (p : P) (ψ φ₁ φ₂ : PALKhPiFormula P) :
    (announce φ₁ φ₂).substVar p ψ = announce (φ₁.substVar p ψ) (φ₂.substVar p ψ) := rfl
@[simp, grind =] lemma substVar_neg (p : P) (ψ φ : PALKhPiFormula P) :
    φ.neg.substVar p ψ = (φ.substVar p ψ).neg := rfl
@[simp, grind =] lemma substVar_biimp (p : P) (ψ φ₁ φ₂ : PALKhPiFormula P) :
    (φ₁.biimp φ₂).substVar p ψ = (φ₁.substVar p ψ).biimp (φ₂.substVar p ψ) := rfl

lemma substVar_of_not_isFreeIn {p : P} {ψ φ : PALKhPiFormula P} (hp : ¬ φ.IsFreeIn p) :
    φ.substVar p ψ = φ := by
  induction φ with
  | var q => exact substVar_var_of_ne (fun h ↦ hp h.symm) ψ
  | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂
  | announce _ _ ih₁ ih₂ =>
    simp only [isFreeIn_and, isFreeIn_or, isFreeIn_tensor, isFreeIn_imp, isFreeIn_announce,
      not_or] at hp
    simp [ih₁ hp.1, ih₂ hp.2]
  | k _ ih => exact congrArg k (ih hp)
  | kh α =>
    dsimp only [substVar]
    cases hpl : ψ.toPL? with
    | none => rfl
    | some β => exact congrArg kh (PLTensorFormula.substSingle_of_notMem_varSet hp)
  | all q φ ih =>
    by_cases hqp : q = p
    · subst hqp; exact substVar_all_self q ψ φ
    · have hp' : ¬ φ.IsFreeIn p := fun h ↦ hp ⟨Ne.symm hqp, h⟩
      rw [substVar_all_of_ne hqp, ih hp']

@[simp] lemma substVar_var_self_eq (p : P) (φ : PALKhPiFormula P) :
    φ.substVar p (.var p) = φ := by
  induction φ with
  | var q => by_cases h : q = p <;> simp [substVar, h]
  | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂
  | announce _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | k _ ih => simp [ih]
  | kh α =>
    have hsub : PLTensorFormula.substSingle p (.var p) α = α := by
      induction α with
      | var q => by_cases h : q = p <;> simp [h]
      | bot => rfl
      | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ =>
        simp [ih₁, ih₂]
    simp [substVar, hsub]
  | all q _ ih => by_cases h : q = p <;> simp [substVar, h, ih]

lemma IsKhFree.substVar {p : P} {ψ φ : PALKhPiFormula P} (hψ : ψ.IsKhFree) (hφ : φ.IsKhFree) :
    (φ.substVar p ψ).IsKhFree := by
  induction φ with
  | var q => by_cases h : q = p <;> simp [h, hψ]
  | bot => trivial
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂
  | announce _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | k _ ih => exact ih hφ
  | kh _ => exact hφ.elim
  | all q φ ih =>
    by_cases h : q = p
    · subst h; simp only [substVar_all_self, isKhFree_all]; exact hφ
    · simp only [substVar_all_of_ne h, isKhFree_all]; exact ih hφ

lemma IsAnnounceFree.substVar {p : P} {ψ φ : PALKhPiFormula P}
    (hψ : ψ.IsAnnounceFree) (hφ : φ.IsAnnounceFree) : (φ.substVar p ψ).IsAnnounceFree := by
  induction φ with
  | var q => by_cases h : q = p <;> simp [h, hψ]
  | bot => trivial
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | k _ ih => exact ih hφ
  | kh α => dsimp only [PALKhPiFormula.substVar]; cases ψ.toPL? <;> trivial
  | all q φ ih =>
    by_cases h : q = p
    · subst h; simp only [substVar_all_self, isAnnounceFree_all]; exact hφ
    · simp only [substVar_all_of_ne h, isAnnounceFree_all]; exact ih hφ
  | announce _ _ => exact hφ.elim

lemma IsELPi.substVar {p : P} {ψ φ : PALKhPiFormula P} (hψ : ψ.IsELPi) (hφ : φ.IsELPi) :
    (φ.substVar p ψ).IsELPi :=
  ⟨IsKhFree.substVar hψ.1 hφ.1, IsAnnounceFree.substVar hψ.2 hφ.2⟩

/-- Capture-avoidance predicate: `ψ.IsFreeFor p φ` holds when no free atom of `ψ` falls under a
quantifier binding that atom around a free occurrence of `p` in `φ`. -/
def IsFreeFor (ψ : PALKhPiFormula P) (p : P) : PALKhPiFormula P → Prop
  | var _ | bot | kh _ => True
  | and φ₁ φ₂ | or φ₁ φ₂ | tensor φ₁ φ₂ | imp φ₁ φ₂ | announce φ₁ φ₂ =>
      ψ.IsFreeFor p φ₁ ∧ ψ.IsFreeFor p φ₂
  | k φ => ψ.IsFreeFor p φ
  | all q φ => q = p ∨ ((φ.IsFreeIn p → ¬ ψ.IsFreeIn q) ∧ ψ.IsFreeFor p φ)

lemma isFreeFor_of_not_isFreeIn_var {p q : P} {φ : PALKhPiFormula P}
    (hq : q ∉ φ.allVarList) : (var q).IsFreeFor p φ := by
  induction φ with
  | var _ | bot | kh _ => trivial
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂
  | announce _ _ ih₁ ih₂ =>
    simp only [allVarList_and, allVarList_or, allVarList_tensor, allVarList_imp,
      allVarList_announce, List.mem_append, not_or] at hq
    exact ⟨ih₁ hq.1, ih₂ hq.2⟩
  | k _ ih => exact ih hq
  | all r φ ih =>
    simp only [allVarList_all, List.mem_cons, not_or] at hq
    exact Or.inr ⟨fun _ heq ↦ hq.1 heq.symm, ih hq.2⟩

lemma isFreeFor_of_not_isFreeIn (ψ : PALKhPiFormula P) {p : P} {φ : PALKhPiFormula P}
    (hp : ¬ φ.IsFreeIn p) : ψ.IsFreeFor p φ := by
  induction φ with
  | var _ | bot | kh _ => trivial
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂
  | announce _ _ ih₁ ih₂ =>
    simp only [isFreeIn_and, isFreeIn_or, isFreeIn_tensor, isFreeIn_imp,
      isFreeIn_announce, not_or] at hp
    exact ⟨ih₁ hp.1, ih₂ hp.2⟩
  | k _ ih => exact ih hp
  | all q φ ih =>
    by_cases hqp : q = p
    · exact Or.inl hqp
    · have hp' : ¬ φ.IsFreeIn p := fun h ↦ hp ⟨Ne.symm hqp, h⟩
      exact Or.inr ⟨fun h ↦ absurd h hp', ih hp'⟩

lemma isFreeFor_of_isQuantFree {ψ : PALKhPiFormula P} (p : P) {φ : PALKhPiFormula P}
    (h : φ.IsQuantFree) : ψ.IsFreeFor p φ := by
  induction φ with
  | var _ | bot | kh _ => trivial
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂
  | announce _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | k _ ih => exact ih h
  | all _ _ => exact h.elim

/-- Predicate holding when `p` occurs free inside the scope of some $\mathsf{Kh}$ modality in
`φ`. -/
def OccursFreeInKh (p : P) : PALKhPiFormula P → Prop
  | var _ | bot => False
  | and φ₁ φ₂ | or φ₁ φ₂ | tensor φ₁ φ₂ | imp φ₁ φ₂ | announce φ₁ φ₂ =>
      OccursFreeInKh p φ₁ ∨ OccursFreeInKh p φ₂
  | k φ => OccursFreeInKh p φ
  | kh α => p ∈ α.varSet
  | all q φ => p ≠ q ∧ OccursFreeInKh p φ

lemma not_occursFreeInKh_of_isKhFree {p : P} {φ : PALKhPiFormula P} (h : φ.IsKhFree) :
    ¬ φ.OccursFreeInKh p := by
  induction φ with
  | var _ | bot => exact id
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂
  | announce _ _ ih₁ ih₂ =>
    rintro (h₁ | h₂)
    · exact ih₁ h.1 h₁
    · exact ih₂ h.2 h₂
  | k _ ih => exact ih h
  | kh _ => exact h.elim
  | all _ _ ih => rintro ⟨_, h'⟩; exact ih h h'

/-- Predicate holding when `p` occurs free inside the post-announcement scope of some $[\cdot]$
modality in `φ`. -/
def OccursFreeInAnnounceBody (p : P) : PALKhPiFormula P → Prop
  | var _ | bot | kh _ => False
  | and φ₁ φ₂ | or φ₁ φ₂ | tensor φ₁ φ₂ | imp φ₁ φ₂ =>
      OccursFreeInAnnounceBody p φ₁ ∨ OccursFreeInAnnounceBody p φ₂
  | k φ => OccursFreeInAnnounceBody p φ
  | all q φ => p ≠ q ∧ OccursFreeInAnnounceBody p φ
  | announce χ φ => OccursFreeInAnnounceBody p χ ∨ φ.IsFreeIn p

lemma not_occursFreeInAnnounceBody_of_isAnnounceFree {p : P} {φ : PALKhPiFormula P}
    (h : φ.IsAnnounceFree) : ¬ φ.OccursFreeInAnnounceBody p := by
  induction φ with
  | var _ | bot | kh _ => exact id
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    rintro (h₁ | h₂)
    · exact ih₁ h.1 h₁
    · exact ih₂ h.2 h₂
  | k _ ih => exact ih h
  | all _ _ ih => rintro ⟨_, h'⟩; exact ih h h'
  | announce _ _ => exact h.elim

/-- Sharp soundness admissibility condition for substituting `ψ` for `p` in `φ` in
$\mathtt{SUB_\forall}$: `ψ` must be free for `p` in `φ`, and either `ψ` is a propositional atom
(valid even inside $\mathsf{Kh}$ and $[\cdot]$) or `p` does not occur free inside $\mathsf{Kh}$
and either does not occur free inside any announcement body or `ψ` is classical propositional. -/
def AdmissibleSubst (p : P) (ψ φ : PALKhPiFormula P) : Prop :=
  ψ.IsFreeFor p φ ∧
    ((∃ q, ψ = var q) ∨
      (¬ φ.OccursFreeInKh p ∧ (¬ φ.OccursFreeInAnnounceBody p ∨ ψ.IsClassicalProp)))

lemma admissibleSubst_var {p q : P} {φ : PALKhPiFormula P} (h : (var q).IsFreeFor p φ) :
    AdmissibleSubst p (var q) φ :=
  ⟨h, Or.inl ⟨q, rfl⟩⟩

lemma admissibleSubst_of_isELPi {p : P} {ψ φ : PALKhPiFormula P} (hf : ψ.IsFreeFor p φ)
    (hφ : φ.IsELPi) : AdmissibleSubst p ψ φ :=
  ⟨hf, Or.inr ⟨not_occursFreeInKh_of_isKhFree hφ.1,
    Or.inl (not_occursFreeInAnnounceBody_of_isAnnounceFree hφ.2)⟩⟩

private noncomputable def substAtomEquiv (p q : P) :
    (α : PLTensorFormula P) →
      (PLTensorFormula.substSingle p (.var q) α).ResolutionSpace ≃ α.ResolutionSpace
  | .var r => by
    dsimp only [PLTensorFormula.substSingle, PLTensorFormula.ResolutionSpace]
    split_ifs <;> exact Equiv.refl _
  | .bot => Equiv.refl _
  | .and α β => Equiv.prodCongr (substAtomEquiv p q α) (substAtomEquiv p q β)
  | .or α β => Equiv.sumCongr (substAtomEquiv p q α) (substAtomEquiv p q β)
  | .tensor α β => Equiv.prodCongr (substAtomEquiv p q α) (substAtomEquiv p q β)
  | .imp α β => Equiv.arrowCongr (substAtomEquiv p q α) (substAtomEquiv p q β)

private lemma mem_resolution_var_cast (M : EpistemicModel.{u, w} P) (x : M.World)
    {α : PLTensorFormula P} {p : P} (h : α = .var p) (r : α.ResolutionSpace) :
    r ∈ α.resolution M x ↔ x ∈ M.val p := by
  subst h; rfl

private lemma mem_resolution_substSingle_var_iff (M : EpistemicModel.{u, w} P) (p q : P)
    (x : M.World) (α : PLTensorFormula P) :
    ∀ r : (PLTensorFormula.substSingle p (.var q) α).ResolutionSpace,
      r ∈ (PLTensorFormula.substSingle p (.var q) α).resolution M x ↔
        substAtomEquiv p q α r ∈ α.resolution (M.update p (M.val q)) x := by
  induction α with
  | var s =>
    intro r
    by_cases h : s = p
    · subst h
      have hL := mem_resolution_var_cast M x (PLTensorFormula.substSingle_var_self s (.var q)) r
      have hR : (substAtomEquiv s q (.var s) r ∈
          (PLTensorFormula.var s).resolution (M.update s (M.val q)) x) ↔ x ∈ M.val q := by
        have hm : (substAtomEquiv s q (.var s) r ∈
            (PLTensorFormula.var s).resolution (M.update s (M.val q)) x) ↔
            x ∈ (M.update s (M.val q)).val s := Iff.rfl
        rw [hm, EpistemicModel.update_val_self]
        rfl
      exact hL.trans hR.symm
    · have hL := mem_resolution_var_cast M x (PLTensorFormula.substSingle_var_of_ne h (.var q)) r
      have hR : (substAtomEquiv p q (.var s) r ∈
          (PLTensorFormula.var s).resolution (M.update p (M.val q)) x) ↔ x ∈ M.val s := by
        have hm : (substAtomEquiv p q (.var s) r ∈
            (PLTensorFormula.var s).resolution (M.update p (M.val q)) x) ↔
            x ∈ (M.update p (M.val q)).val s := Iff.rfl
        rw [hm, EpistemicModel.update_val_of_ne _ _ h]
        rfl
      exact hL.trans hR.symm
  | bot =>
    intro r
    exact ⟨False.elim, False.elim⟩
  | and _ _ ih₁ ih₂ =>
    intro r
    exact and_congr (ih₁ r.1) (ih₂ r.2)
  | or α β ih₁ ih₂ =>
    intro r
    let A := (PLTensorFormula.substSingle p (.var q) α).ResolutionSpace
    let B := (PLTensorFormula.substSingle p (.var q) β).ResolutionSpace
    let r' : A ⊕ B := r
    have hL : (r ∈ (PLTensorFormula.substSingle p (.var q) (α.or β)).resolution M x) ↔
        (∃ a, a ∈ (PLTensorFormula.substSingle p (.var q) α).resolution M x ∧ Sum.inl a = r') ∨
          (∃ b, b ∈ (PLTensorFormula.substSingle p (.var q) β).resolution M x ∧ Sum.inr b = r') :=
      Iff.rfl
    have hR : (substAtomEquiv p q (α.or β) r ∈
        (α.or β).resolution (M.update p (M.val q)) x) ↔
        (∃ a, a ∈ α.resolution (M.update p (M.val q)) x ∧
          Sum.inl a = Equiv.sumCongr (substAtomEquiv p q α) (substAtomEquiv p q β) r') ∨
          (∃ b, b ∈ β.resolution (M.update p (M.val q)) x ∧
          Sum.inr b = Equiv.sumCongr (substAtomEquiv p q α) (substAtomEquiv p q β) r') :=
      Iff.rfl
    rw [hL, hR]
    cases r' with
    | inl a => simp [ih₁ a]
    | inr b => simp [ih₂ b]
  | tensor α β ih₁ ih₂ =>
    intro r
    let A := (PLTensorFormula.substSingle p (.var q) α).ResolutionSpace
    let B := (PLTensorFormula.substSingle p (.var q) β).ResolutionSpace
    let r' : A × B := r
    have hL : (r ∈ (PLTensorFormula.substSingle p (.var q) (α.tensor β)).resolution M x) ↔
        r'.1 ∈ (PLTensorFormula.substSingle p (.var q) α).resolution M x ∨
          r'.2 ∈ (PLTensorFormula.substSingle p (.var q) β).resolution M x := by
      change (r'.1 ∈ _ ∧ True) ∨ (True ∧ r'.2 ∈ _) ↔ _
      simp
    have hR : (substAtomEquiv p q (α.tensor β) r ∈
        (α.tensor β).resolution (M.update p (M.val q)) x) ↔
        substAtomEquiv p q α r'.1 ∈ α.resolution (M.update p (M.val q)) x ∨
          substAtomEquiv p q β r'.2 ∈ β.resolution (M.update p (M.val q)) x := by
      change (substAtomEquiv p q α r'.1 ∈ _ ∧ True) ∨
        (True ∧ substAtomEquiv p q β r'.2 ∈ _) ↔ _
      simp
    rw [hL, hR]
    exact or_congr (ih₁ r'.1) (ih₂ r'.2)
  | imp α β ih₁ ih₂ =>
    intro f
    let A := (PLTensorFormula.substSingle p (.var q) α).ResolutionSpace
    let B := (PLTensorFormula.substSingle p (.var q) β).ResolutionSpace
    let f' : A → B := f
    have hL : (f ∈ (PLTensorFormula.substSingle p (.var q) (α.imp β)).resolution M x) ↔
        ∀ a, a ∈ (PLTensorFormula.substSingle p (.var q) α).resolution M x →
          f' a ∈ (PLTensorFormula.substSingle p (.var q) β).resolution M x :=
      Iff.rfl
    have hR : (substAtomEquiv p q (α.imp β) f ∈
        (α.imp β).resolution (M.update p (M.val q)) x) ↔
        ∀ y, y ∈ α.resolution (M.update p (M.val q)) x →
          substAtomEquiv p q β (f' ((substAtomEquiv p q α).symm y)) ∈
            β.resolution (M.update p (M.val q)) x :=
      Iff.rfl
    rw [hL, hR]
    constructor
    · intro h y hy
      have hy' := (ih₁ ((substAtomEquiv p q α).symm y)).mpr
        (by simpa only [Equiv.apply_symm_apply] using hy)
      simpa only [Equiv.apply_symm_apply] using (ih₂ _).mp (h _ hy')
    · intro h a ha
      have ha' := (ih₁ a).mp ha
      simpa only [Equiv.symm_apply_apply] using (ih₂ _).mpr (h _ ha')

private lemma mem_update_val_iff_world {M : EpistemicModel.{u, w} P} {p q : P}
    {U : Set M.World} (v : (M.update p U).World) :
    v ∈ (M.update p U).val q ↔
      (q = p ∧ (v : M.World) ∈ U) ∨ (q ≠ p ∧ (v : M.World) ∈ M.val q) :=
  Iff.rfl

/-- Substitution Lemma under `AdmissibleSubst`: substituting `ψ` for `p` in `φ` is semantically
equivalent to updating `p` to the truth set `ψ.truthSet M` in `M`. -/
theorem satisfies_substVar_iff {p : P} {ψ φ : PALKhPiFormula P} (hadm : AdmissibleSubst p ψ φ)
    (M : EpistemicModel.{u, w} P) (x : M.World) :
    (φ.substVar p ψ).Satisfies M x ↔ φ.Satisfies (M.update p (ψ.truthSet M)) x := by
  rcases hadm with ⟨hff, hcond⟩
  revert M x hff hcond
  induction φ with
  | var q =>
    intro M x _ _
    by_cases h : q = p
    · subst h
      rw [substVar_var_self]
      change ψ.Satisfies M x ↔ x ∈ (M.update q (ψ.truthSet M)).val q
      rw [EpistemicModel.update_val_self]
      rfl
    · rw [substVar_var_of_ne h]
      have hm : (var q).Satisfies (M.update p (ψ.truthSet M)) x ↔
          x ∈ (M.update p (ψ.truthSet M)).val q := Iff.rfl
      rw [hm, EpistemicModel.update_val_of_ne _ _ h]
      rfl
  | bot => intro _ _ _ _; rfl
  | and _ _ ih₁ ih₂ =>
    intro M x hff hcond
    have h₁ : (∃ q, ψ = var q) ∨ (¬ _ ∧ (¬ _ ∨ ψ.IsClassicalProp)) :=
      hcond.imp id fun ⟨hk, ha⟩ ↦
        ⟨fun h ↦ hk (Or.inl h), ha.imp (fun h' h ↦ h' (Or.inl h)) id⟩
    have h₂ : (∃ q, ψ = var q) ∨ (¬ _ ∧ (¬ _ ∨ ψ.IsClassicalProp)) :=
      hcond.imp id fun ⟨hk, ha⟩ ↦
        ⟨fun h ↦ hk (Or.inr h), ha.imp (fun h' h ↦ h' (Or.inr h)) id⟩
    exact and_congr (ih₁ M x hff.1 h₁) (ih₂ M x hff.2 h₂)
  | or _ _ ih₁ ih₂ =>
    intro M x hff hcond
    have h₁ : (∃ q, ψ = var q) ∨ (¬ _ ∧ (¬ _ ∨ ψ.IsClassicalProp)) :=
      hcond.imp id fun ⟨hk, ha⟩ ↦
        ⟨fun h ↦ hk (Or.inl h), ha.imp (fun h' h ↦ h' (Or.inl h)) id⟩
    have h₂ : (∃ q, ψ = var q) ∨ (¬ _ ∧ (¬ _ ∨ ψ.IsClassicalProp)) :=
      hcond.imp id fun ⟨hk, ha⟩ ↦
        ⟨fun h ↦ hk (Or.inr h), ha.imp (fun h' h ↦ h' (Or.inr h)) id⟩
    exact or_congr (ih₁ M x hff.1 h₁) (ih₂ M x hff.2 h₂)
  | tensor _ _ ih₁ ih₂ =>
    intro M x hff hcond
    have h₁ : (∃ q, ψ = var q) ∨ (¬ _ ∧ (¬ _ ∨ ψ.IsClassicalProp)) :=
      hcond.imp id fun ⟨hk, ha⟩ ↦
        ⟨fun h ↦ hk (Or.inl h), ha.imp (fun h' h ↦ h' (Or.inl h)) id⟩
    have h₂ : (∃ q, ψ = var q) ∨ (¬ _ ∧ (¬ _ ∨ ψ.IsClassicalProp)) :=
      hcond.imp id fun ⟨hk, ha⟩ ↦
        ⟨fun h ↦ hk (Or.inr h), ha.imp (fun h' h ↦ h' (Or.inr h)) id⟩
    exact or_congr (ih₁ M x hff.1 h₁) (ih₂ M x hff.2 h₂)
  | imp _ _ ih₁ ih₂ =>
    intro M x hff hcond
    have h₁ : (∃ q, ψ = var q) ∨ (¬ _ ∧ (¬ _ ∨ ψ.IsClassicalProp)) :=
      hcond.imp id fun ⟨hk, ha⟩ ↦
        ⟨fun h ↦ hk (Or.inl h), ha.imp (fun h' h ↦ h' (Or.inl h)) id⟩
    have h₂ : (∃ q, ψ = var q) ∨ (¬ _ ∧ (¬ _ ∨ ψ.IsClassicalProp)) :=
      hcond.imp id fun ⟨hk, ha⟩ ↦
        ⟨fun h ↦ hk (Or.inr h), ha.imp (fun h' h ↦ h' (Or.inr h)) id⟩
    exact imp_congr (ih₁ M x hff.1 h₁) (ih₂ M x hff.2 h₂)
  | k _ ih =>
    intro M x hff hcond
    exact forall_congr' fun v ↦ ih M v hff hcond
  | kh α =>
    intro M x _ hcond
    rcases hcond with ⟨q, rfl⟩ | ⟨hk, _⟩
    · simp only [substVar, toPL?_var, satisfies_kh]
      constructor
      · rintro ⟨r, hr⟩
        exact ⟨substAtomEquiv p q α r, fun v ↦
          (mem_resolution_substSingle_var_iff M p q v α r).mp (hr v)⟩
      · rintro ⟨s, hs⟩
        refine ⟨(substAtomEquiv p q α).symm s, fun v ↦
          (mem_resolution_substSingle_var_iff M p q v α _).mpr ?_⟩
        rw [Equiv.apply_symm_apply]; exact hs v
    · rw [substVar_of_not_isFreeIn (φ := kh α) hk]
      exact (satisfies_update_of_not_isFreeIn (φ := kh α) hk).symm
  | all q φ ih =>
    intro M x hff hcond
    by_cases hqp : q = p
    · subst hqp
      rw [substVar_all_self]
      simp only [satisfies_all]
      refine forall_congr' fun U ↦ satisfies_iff_of_equiv
        (M₁ := M.update q U) (M₂ := (M.update q (ψ.truthSet M)).update q U)
        (Equiv.refl M.World) (fun r _ v ↦ ?_) x
      let w : M.World := v
      have hL : v ∈ (M.update q U).val r ↔
          (r = q ∧ w ∈ U) ∨ (r ≠ q ∧ w ∈ M.val r) := Iff.rfl
      have hR : ((Equiv.refl M.World) v) ∈ ((M.update q (ψ.truthSet M)).update q U).val r ↔
          (r = q ∧ w ∈ U) ∨
            (r ≠ q ∧ ((r = q ∧ w ∈ ψ.truthSet M) ∨ (r ≠ q ∧ w ∈ M.val r))) := Iff.rfl
      refine (hL.trans ?_).trans hR.symm
      by_cases hrq : r = q <;> simp [hrq]
    · have hff' : (q = p ∨ ((φ.IsFreeIn p → ¬ ψ.IsFreeIn q) ∧ ψ.IsFreeFor p φ)) := hff
      rcases hff' with hcontra | ⟨hqfree, hffφ⟩
      · exact absurd hcontra hqp
      · by_cases hpφ : φ.IsFreeIn p
        · have hψq : ¬ ψ.IsFreeIn q := hqfree hpφ
          have hcond' : (∃ r, ψ = var r) ∨
              (¬ φ.OccursFreeInKh p ∧ (¬ φ.OccursFreeInAnnounceBody p ∨ ψ.IsClassicalProp)) :=
            hcond.imp id fun ⟨hk, ha⟩ ↦
              ⟨fun h ↦ hk ⟨Ne.symm hqp, h⟩, ha.imp (fun h' h ↦ h' ⟨Ne.symm hqp, h⟩) id⟩
          rw [substVar_all_of_ne hqp]
          refine forall_congr' fun U ↦ ?_
          rw [ih (M.update q U) x hffφ hcond']
          have htruth : ∀ v : M.World,
              ψ.Satisfies (M.update q U) v ↔ ψ.Satisfies M v :=
            fun _ ↦ satisfies_update_of_not_isFreeIn hψq
          refine satisfies_iff_of_equiv
            (M₁ := (M.update q U).update p (ψ.truthSet (M.update q U)))
            (M₂ := (M.update p (ψ.truthSet M)).update q U)
            (Equiv.refl M.World) (fun r _ v ↦ ?_) x
          let w : M.World := v
          have hL : v ∈ ((M.update q U).update p (ψ.truthSet (M.update q U))).val r ↔
              (r = p ∧ ψ.Satisfies (M.update q U) w) ∨
                (r ≠ p ∧ ((r = q ∧ w ∈ U) ∨ (r ≠ q ∧ w ∈ M.val r))) := Iff.rfl
          have hR : ((Equiv.refl M.World) v) ∈ ((M.update p (ψ.truthSet M)).update q U).val r ↔
              (r = q ∧ w ∈ U) ∨
                (r ≠ q ∧ ((r = p ∧ ψ.Satisfies M w) ∨ (r ≠ p ∧ w ∈ M.val r))) := Iff.rfl
          refine (hL.trans ?_).trans hR.symm
          by_cases hrq : r = q
          · simp [hrq, hqp]
          · by_cases hrp : r = p
            · simp [hrp, Ne.symm hqp, htruth w]
            · simp [hrq, hrp]
        · have hpall : ¬ (all q φ).IsFreeIn p := fun h ↦ hpφ h.2
          rw [substVar_of_not_isFreeIn hpall]
          exact (satisfies_update_of_not_isFreeIn hpall).symm
  | announce χ φ ih₁ ih₂ =>
    intro M x hff hcond
    have hcond₁ : (∃ q, ψ = var q) ∨
        (¬ χ.OccursFreeInKh p ∧ (¬ χ.OccursFreeInAnnounceBody p ∨ ψ.IsClassicalProp)) :=
      hcond.imp id fun ⟨hk, ha⟩ ↦
        ⟨fun h ↦ hk (Or.inl h), ha.imp (fun h' h ↦ h' (Or.inl h)) id⟩
    have hχ : ∀ v : M.World,
        (χ.substVar p ψ).Satisfies M v ↔ χ.Satisfies (M.update p (ψ.truthSet M)) v :=
      fun v ↦ ih₁ M v hff.1 hcond₁
    simp only [substVar_announce, satisfies_announce]
    constructor
    · intro h hx'
      have hx : (χ.substVar p ψ).Satisfies M x := (hχ x).mpr hx'
      let M₁ := M.restrict {v | (χ.substVar p ψ).Satisfies M v} ⟨x, hx⟩
      let M₂ := (M.update p (ψ.truthSet M)).restrict
        {v | χ.Satisfies (M.update p (ψ.truthSet M)) v} ⟨x, hx'⟩
      let e : M₁.World ≃ M₂.World := Equiv.subtypeEquivRight hχ
      have hbody := h hx
      rcases hcond with ⟨q, hψq⟩ | ⟨hk, ha⟩
      · subst hψq
        have hcond₂ : (∃ r, var q = var r) ∨
            (¬ φ.OccursFreeInKh p ∧
              (¬ φ.OccursFreeInAnnounceBody p ∨ (var q).IsClassicalProp)) :=
          Or.inl ⟨q, rfl⟩
        have hstep := (ih₂ M₁ ⟨x, hx⟩ hff.2 hcond₂).mp hbody
        have hagree : ∀ r, φ.IsFreeIn r → ∀ v : (M₁.update p ((var q).truthSet M₁)).World,
            v ∈ (M₁.update p ((var q).truthSet M₁)).val r ↔ e v ∈ M₂.val r := by
          intro r _ v
          by_cases hrp : r = p
          · rw [hrp, EpistemicModel.update_val_self]
            change v.1 ∈ M.val q ↔ v.1 ∈ (M.update p (truthSet M (var q))).val p
            rw [EpistemicModel.update_val_self]; rfl
          · change v ∈ (M₁.update p _).val r ↔ v.1 ∈ (M.update p _).val r
            rw [EpistemicModel.update_val_of_ne _ _ hrp, EpistemicModel.update_val_of_ne _ _ hrp]
            rfl
        exact (satisfies_iff_of_equiv (M₁ := M₁.update p ((var q).truthSet M₁)) (M₂ := M₂)
          e hagree ⟨x, hx⟩).mp hstep
      · have hk₂ : ¬ φ.OccursFreeInKh p := fun h' ↦ hk (Or.inr h')
        rcases ha with ha_not | hψcl
        · have hpφ : ¬ φ.IsFreeIn p := fun h' ↦ ha_not (Or.inr h')
          rw [substVar_of_not_isFreeIn hpφ] at hbody
          have hagree : ∀ r, φ.IsFreeIn r → ∀ v : M₁.World, v ∈ M₁.val r ↔ e v ∈ M₂.val r := by
            intro r hr v
            have hrp : r ≠ p := fun heq ↦ hpφ (heq ▸ hr)
            change v.1 ∈ M.val r ↔ v.1 ∈ (M.update p _).val r
            rw [EpistemicModel.update_val_of_ne _ _ hrp]; rfl
          exact (satisfies_iff_of_equiv e hagree ⟨x, hx⟩).mp hbody
        · have hcond₂ : (∃ r, ψ = var r) ∨
              (¬ φ.OccursFreeInKh p ∧ (¬ φ.OccursFreeInAnnounceBody p ∨ ψ.IsClassicalProp)) :=
            Or.inr ⟨hk₂, Or.inr hψcl⟩
          have hstep := (ih₂ M₁ ⟨x, hx⟩ hff.2 hcond₂).mp hbody
          have hagree : ∀ r, φ.IsFreeIn r → ∀ v : (M₁.update p (ψ.truthSet M₁)).World,
              v ∈ (M₁.update p (ψ.truthSet M₁)).val r ↔ e v ∈ M₂.val r := by
            intro r _ v
            by_cases hrp : r = p
            · let v' : M₁.World := v
              rw [hrp, EpistemicModel.update_val_self]
              change ψ.Satisfies M₁ v' ↔ v'.1 ∈ (M.update p (ψ.truthSet M)).val p
              rw [EpistemicModel.update_val_self]
              exact satisfies_restrict_of_isClassicalProp ⟨x, hx⟩ v' hψcl
            · change v ∈ (M₁.update p _).val r ↔ v.1 ∈ (M.update p _).val r
              rw [EpistemicModel.update_val_of_ne _ _ hrp, EpistemicModel.update_val_of_ne _ _ hrp]
              rfl
          exact (satisfies_iff_of_equiv (M₁ := M₁.update p (ψ.truthSet M₁)) (M₂ := M₂)
            e hagree ⟨x, hx⟩).mp hstep
    · intro h hx
      have hx' : χ.Satisfies (M.update p (ψ.truthSet M)) x := (hχ x).mp hx
      let M₁ := M.restrict {v | (χ.substVar p ψ).Satisfies M v} ⟨x, hx⟩
      let M₂ := (M.update p (ψ.truthSet M)).restrict
        {v | χ.Satisfies (M.update p (ψ.truthSet M)) v} ⟨x, hx'⟩
      let e : M₁.World ≃ M₂.World := Equiv.subtypeEquivRight hχ
      have hbody := h hx'
      rcases hcond with ⟨q, hψq⟩ | ⟨hk, ha⟩
      · subst hψq
        have hcond₂ : (∃ r, var q = var r) ∨
            (¬ φ.OccursFreeInKh p ∧
              (¬ φ.OccursFreeInAnnounceBody p ∨ (var q).IsClassicalProp)) :=
          Or.inl ⟨q, rfl⟩
        have hagree : ∀ r, φ.IsFreeIn r → ∀ v : (M₁.update p ((var q).truthSet M₁)).World,
            v ∈ (M₁.update p ((var q).truthSet M₁)).val r ↔ e v ∈ M₂.val r := by
          intro r _ v
          by_cases hrp : r = p
          · rw [hrp, EpistemicModel.update_val_self]
            change v.1 ∈ M.val q ↔ v.1 ∈ (M.update p (truthSet M (var q))).val p
            rw [EpistemicModel.update_val_self]; rfl
          · change v ∈ (M₁.update p _).val r ↔ v.1 ∈ (M.update p _).val r
            rw [EpistemicModel.update_val_of_ne _ _ hrp, EpistemicModel.update_val_of_ne _ _ hrp]
            rfl
        exact (ih₂ M₁ ⟨x, hx⟩ hff.2 hcond₂).mpr
          ((satisfies_iff_of_equiv (M₁ := M₁.update p ((var q).truthSet M₁)) (M₂ := M₂)
            e hagree ⟨x, hx⟩).mpr hbody)
      · have hk₂ : ¬ φ.OccursFreeInKh p := fun h' ↦ hk (Or.inr h')
        rcases ha with ha_not | hψcl
        · have hpφ : ¬ φ.IsFreeIn p := fun h' ↦ ha_not (Or.inr h')
          rw [substVar_of_not_isFreeIn hpφ]
          have hagree : ∀ r, φ.IsFreeIn r → ∀ v : M₁.World, v ∈ M₁.val r ↔ e v ∈ M₂.val r := by
            intro r hr v
            have hrp : r ≠ p := fun heq ↦ hpφ (heq ▸ hr)
            change v.1 ∈ M.val r ↔ v.1 ∈ (M.update p _).val r
            rw [EpistemicModel.update_val_of_ne _ _ hrp]; rfl
          exact (satisfies_iff_of_equiv e hagree ⟨x, hx⟩).mpr hbody
        · have hcond₂ : (∃ r, ψ = var r) ∨
              (¬ φ.OccursFreeInKh p ∧ (¬ φ.OccursFreeInAnnounceBody p ∨ ψ.IsClassicalProp)) :=
            Or.inr ⟨hk₂, Or.inr hψcl⟩
          have hagree : ∀ r, φ.IsFreeIn r → ∀ v : (M₁.update p (ψ.truthSet M₁)).World,
              v ∈ (M₁.update p (ψ.truthSet M₁)).val r ↔ e v ∈ M₂.val r := by
            intro r _ v
            by_cases hrp : r = p
            · let v' : M₁.World := v
              rw [hrp, EpistemicModel.update_val_self]
              change ψ.Satisfies M₁ v' ↔ v'.1 ∈ (M.update p (ψ.truthSet M)).val p
              rw [EpistemicModel.update_val_self]
              exact satisfies_restrict_of_isClassicalProp ⟨x, hx⟩ v' hψcl
            · change v ∈ (M₁.update p _).val r ↔ v.1 ∈ (M.update p _).val r
              rw [EpistemicModel.update_val_of_ne _ _ hrp, EpistemicModel.update_val_of_ne _ _ hrp]
              rfl
          exact (ih₂ M₁ ⟨x, hx⟩ hff.2 hcond₂).mpr
            ((satisfies_iff_of_equiv (M₁ := M₁.update p (ψ.truthSet M₁)) (M₂ := M₂)
              e hagree ⟨x, hx⟩).mpr hbody)

end SubstitutionAndTautology

/-! ### Counterexamples to Unrestricted $\mathtt{SUB_\forall}$ (Section 4 Erratum) -/

section SubforallCounterexamples
variable {P : Type u}

/-- First counterexample to unguarded $\mathtt{SUB_\forall}$ (through $\mathsf{Kh}$): for
$\varphi = (\mathsf{Kh}\, p \leftrightarrow \mathsf{K}\, p)$ and $\psi = q \lor \neg q$,
$\forall p\,\varphi$ is globally valid and $\psi$ is free for $p$ in $\varphi$, yet
$\varphi[\psi / p] = (\mathsf{Kh}(q \lor \neg q) \leftrightarrow \mathsf{K}(q \lor \neg q))$ is
not valid on a two-world model. -/
theorem not_valid_subforall_kh_ofPL (p q : P) :
    let φ : PALKhPiFormula P := (kh (.var p)).biimp (k (.var p))
    let ψ : PALKhPiFormula P := ofPL (.decided q)
    (all p φ).Valid.{u, w} ∧ ψ.IsFreeFor p φ ∧ ¬ (φ.substVar p ψ).Valid.{u, w} := by
  intro φ ψ
  refine ⟨fun M x _ ↦ valid_kh_var_biimp_k p (M.update p _) x,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, fun hval ↦ ?_⟩
  let M : EpistemicModel.{u, w} P :=
    { World := ULift.{w} Bool
      nonempty := ⟨ULift.up true⟩
      val := fun _ ↦ {b : ULift.{w} Bool | b.down = true} }
  have hsubst : φ.substVar p ψ = (kh (.decided q)).biimp (k (ofPL (.decided q))) := by
    dsimp only [φ, ψ]
    rw [substVar_biimp, substVar_k, substVar_var_self]
    simp only [substVar, toPL?_ofPL, PLTensorFormula.substSingle_var_self]
  have hbi := hval M (ULift.up true)
  rw [hsubst, satisfies_biimp] at hbi
  have hk : (k (ofPL (.decided q))).Satisfies M (ULift.up true) := fun v ↦ by
    simp only [PLTensorFormula.decided_def, ofPL_or, ofPL_var, ofPL_neg, satisfies_or,
      satisfies_var, satisfies_neg]
    exact Classical.em (v ∈ M.val q)
  rcases hbi.mpr hk with ⟨r, hr⟩
  cases r with
  | inl u =>
    rcases hr (ULift.up false) with ⟨_, hf, _⟩ | ⟨_, _, heq⟩
    · exact Bool.false_ne_true hf
    · cases heq
  | inr f =>
    rcases hr (ULift.up true) with ⟨_, _, heq⟩ | ⟨g, hg, _⟩
    · cases heq
    · have hemp := (PLTensorFormula.mem_resolution_neg_iff M (ULift.up true) (.var q) g).mp hg
      have hmem : PUnit.unit ∈ (PLTensorFormula.var q).resolution M (ULift.up true) := rfl
      rw [hemp] at hmem
      exact hmem

/-- Second counterexample to unguarded $\mathtt{SUB_\forall}$ (through public announcements
$[\cdot]$, even inside the $\mathsf{Kh}$-free fragment $\mathbf{PAL\Pi}$): for
$\varphi = ([r] p \leftrightarrow (r \to p))$ and $\psi = \mathsf{K}\, q$, with $r \neq p$,
both $\varphi$ and $\psi$ are quantifier-free and $\mathsf{Kh}$-free, $\forall p\,\varphi$ is
valid, and $\psi$ is free for $p$ in $\varphi$, yet $\varphi[\psi/p] = ([r]\mathsf{K}\,q
\leftrightarrow (r \to \mathsf{K}\,q))$ fails on a two-world model. -/
theorem not_valid_subforall_announce_k {p r : P} (hpr : r ≠ p) (q : P) :
    let φ : PALKhPiFormula P := (announce (var r) (var p)).biimp ((var r).imp (var p))
    let ψ : PALKhPiFormula P := k (var q)
    (all p φ).Valid.{u, w} ∧ ψ.IsFreeFor p φ ∧ φ.IsKhFree ∧ ψ.IsKhFree ∧
      ¬ (φ.substVar p ψ).Valid.{u, w} := by
  intro φ ψ
  refine ⟨fun M x _ ↦ valid_anVar (var r) p (M.update p _) x,
    ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩,
    by simp [φ, biimp_def], trivial, fun hval ↦ ?_⟩
  let M : EpistemicModel.{u, w} P :=
    { World := ULift.{w} Bool
      nonempty := ⟨ULift.up true⟩
      val := fun _ ↦ {b : ULift.{w} Bool | b.down = true} }
  have hsubst : φ.substVar p ψ = (announce (var r) (k (var q))).biimp ((var r).imp (k (var q))) :=
    by simp [φ, ψ, hpr]
  have hbi := hval M (ULift.up true)
  rw [hsubst, satisfies_biimp] at hbi
  have han : (announce (var r) (k (var q))).Satisfies M (ULift.up true) := fun _ ⟨v, hv⟩ ↦ hv
  have hk := (hbi.mp han rfl) (ULift.up false)
  exact Bool.false_ne_true hk

end SubforallCounterexamples

end PALKhPiFormula

end Papers.arxiv_2203_13970
