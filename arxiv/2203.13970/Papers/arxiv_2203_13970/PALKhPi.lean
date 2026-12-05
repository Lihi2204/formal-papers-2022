module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyu Wang, Yanjing Wang, and Yunsong Wang, "An Epistemic Interpretation of Tensor Disjunction",
arXiv:2203.13970 (v1), https://arxiv.org/abs/2203.13970. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2203_13970.Defs

/-!
# Dynamic Epistemic Language $\mathbf{PALKh\Pi}$ and Pointed Semantics

Syntax, fragments, free-variable predicate, pointed epistemic satisfaction, validity, entailment,
know-how logic $\mathbf{KhL}$, isomorphism/update/restriction invariance, non-emptiness of actual
resolutions, $\mathsf{Kh}$-to-$\mathsf{K}$ principles, and restricted replacement of equivalents
outside the scope of $\mathsf{Kh}$, proved under standard Lean axioms.

## Main declarations

- Dynamic epistemic language $\mathbf{PALKh\Pi}$: `PALKhPiFormula`, `PALKhPiFormula.ofPL`,
  `PALKhPiFormula.IsKhFree`, `PALKhPiFormula.IsAnnounceFree`, `PALKhPiFormula.IsELPi`,
  `PALKhPiFormula.IsQuantFree`, `PALKhPiFormula.IsEL`, `PALKhPiFormula.IsFreeIn`,
  `PALKhPiFormula.allVarList`, `PALKhPiFormula.Satisfies`, `PALKhPiFormula.truthSet`,
  `PALKhPiFormula.ModelSatisfies`, `PALKhPiFormula.Valid`, `PALKhPiFormula.Entails`,
  `PALKhPiFormula.khLogic`, `PALKhPiFormula.satisfies_iff_of_equiv`,
  `PALKhPiFormula.satisfies_ofPL_iff_resolution_nonempty`, `PALKhPiFormula.valid_kh_imp_k`,
  `PALKhPiFormula.valid_kh_var_biimp_k`, `PALKhPiFormula.ReplacesOutsideKh`,
  `PALKhPiFormula.valid_biimp_of_replacesOutsideKh`,
  `PALKhPiFormula.valid_ofPL_decided_biimp_imp_self`,
  `PALKhPiFormula.not_valid_kh_decided_biimp_imp_self`.

## Source correspondence

Corresponds to Section 3 (`\label{sec.deldef}`) of `arXiv:2203.13970v1` (`arxivtensor.tex`):
- Definition 6 (`\LKhP`): `PALKhPiFormula`, `PALKhPiFormula.hatK`, `PALKhPiFormula.ex`,
  `PALKhPiFormula.diaAnnounce`.
- `\label{def.semantics}`: `PALKhPiFormula.Satisfies`, `PALKhPiFormula.truthSet`,
  `PALKhPiFormula.ModelSatisfies`, `PALKhPiFormula.Valid`, `PALKhPiFormula.Entails`,
  `PALKhPiFormula.khLogic`.
- Section 3 (`\Box \phi` prose): `PALKhPiFormula.satisfies_all_announce_of_not_isFreeIn`.
- `\label{prop.nept}`: `PALKhPiFormula.satisfies_ofPL_iff_resolution_nonempty`.
- `\label{prop.Kh2K}`: `PALKhPiFormula.valid_kh_imp_k`.
- `\label{prop.K2Kh}`: `PALKhPiFormula.valid_kh_var_biimp_k`.
- `\label{prop.rRE}`: `PALKhPiFormula.ReplacesOutsideKh`,
  `PALKhPiFormula.valid_biimp_of_replacesOutsideKh`,
  `PALKhPiFormula.valid_ofPL_decided_biimp_imp_self`,
  `PALKhPiFormula.not_valid_kh_decided_biimp_imp_self`.
-/

@[expose] public section

namespace Papers.arxiv_2203_13970

universe u w w'

/-! ### Dynamic Epistemic Language $\mathbf{PALKh\Pi}$ and Pointed Semantics -/

/-- Formulas of Public Announcement Logic with Know-How Operator and Propositional Quantifiers
$\mathbf{PALKh\Pi}$ over propositional atoms `P`. -/
inductive PALKhPiFormula (P : Type u) : Type u where
  /-- Propositional atom `p : P`. -/
  | var (p : P) : PALKhPiFormula P
  /-- Falsum constant $\bot$. -/
  | bot : PALKhPiFormula P
  /-- Classical conjunction $\varphi \land \psi$. -/
  | and (φ ψ : PALKhPiFormula P) : PALKhPiFormula P
  /-- Disjunction $\varphi \lor \psi$ (classical outside $\mathsf{Kh}$). -/
  | or (φ ψ : PALKhPiFormula P) : PALKhPiFormula P
  /-- Tensor symbol $\varphi \otimes \psi$ (classical disjunction outside $\mathsf{Kh}$). -/
  | tensor (φ ψ : PALKhPiFormula P) : PALKhPiFormula P
  /-- Material implication $\varphi \to \psi$. -/
  | imp (φ ψ : PALKhPiFormula P) : PALKhPiFormula P
  /-- Know-that epistemic modality $\mathsf{K} \varphi$. -/
  | k (φ : PALKhPiFormula P) : PALKhPiFormula P
  /-- Know-how modality $\mathsf{Kh}\, \alpha$ applied to a $\mathbf{PL}^\otimes$-formula. -/
  | kh (α : PLTensorFormula P) : PALKhPiFormula P
  /-- Universal propositional quantifier $\forall p\, \varphi$. -/
  | all (p : P) (φ : PALKhPiFormula P) : PALKhPiFormula P
  /-- Public announcement modality $[\psi]\varphi$. -/
  | announce (ψ φ : PALKhPiFormula P) : PALKhPiFormula P
  deriving DecidableEq

namespace PALKhPiFormula
section Syntax
variable {P : Type u}

/-- Classical negation $\neg \varphi := \varphi \to \bot$. -/
def neg (φ : PALKhPiFormula P) : PALKhPiFormula P := φ.imp .bot
lemma neg_def (φ : PALKhPiFormula P) : φ.neg = φ.imp .bot := rfl
/-- Classical verum $\top := \bot \to \bot$. -/
def top : PALKhPiFormula P := (.bot : PALKhPiFormula P).imp .bot
lemma top_def : (top : PALKhPiFormula P) = (.bot : PALKhPiFormula P).imp .bot := rfl
/-- Bi-implication $\varphi \leftrightarrow \psi := (\varphi \to \psi) \land (\psi \to \varphi)$. -/
def biimp (φ ψ : PALKhPiFormula P) : PALKhPiFormula P := (φ.imp ψ).and (ψ.imp φ)
lemma biimp_def (φ ψ : PALKhPiFormula P) : φ.biimp ψ = (φ.imp ψ).and (ψ.imp φ) := rfl
/-- Dual epistemic modality $\widehat{\mathsf{K}}\varphi := \neg \mathsf{K} \neg \varphi$. -/
def hatK (φ : PALKhPiFormula P) : PALKhPiFormula P := (k φ.neg).neg
lemma hatK_def (φ : PALKhPiFormula P) : φ.hatK = (k φ.neg).neg := rfl
/-- Existential propositional quantifier $\exists p\, \varphi := \neg \forall p\, \neg \varphi$. -/
def ex (p : P) (φ : PALKhPiFormula P) : PALKhPiFormula P := (all p φ.neg).neg
lemma ex_def (p : P) (φ : PALKhPiFormula P) : ex p φ = (all p φ.neg).neg := rfl
/-- Dual public announcement modality $\langle \psi \rangle \varphi := \neg [\psi]\neg \varphi$. -/
def diaAnnounce (ψ φ : PALKhPiFormula P) : PALKhPiFormula P := (announce ψ φ.neg).neg
lemma diaAnnounce_def (ψ φ : PALKhPiFormula P) :
    diaAnnounce ψ φ = (announce ψ φ.neg).neg := rfl

/-- Syntactic embedding of $\mathbf{PL}^\otimes$-formulas into $\mathbf{PALKh\Pi}$. -/
def ofPL : PLTensorFormula P → PALKhPiFormula P
  | .var p => .var p | .bot => .bot
  | .and α β => (ofPL α).and (ofPL β) | .or α β => (ofPL α).or (ofPL β)
  | .imp α β => (ofPL α).imp (ofPL β) | .tensor α β => (ofPL α).tensor (ofPL β)
@[simp, grind =] lemma ofPL_var (p : P) : ofPL (.var p) = .var p := rfl
@[simp, grind =] lemma ofPL_bot : ofPL (.bot : PLTensorFormula P) = .bot := rfl
@[simp, grind =] lemma ofPL_and (α β : PLTensorFormula P) :
    ofPL (α.and β) = (ofPL α).and (ofPL β) := rfl
@[simp, grind =] lemma ofPL_or (α β : PLTensorFormula P) :
    ofPL (α.or β) = (ofPL α).or (ofPL β) := rfl
@[simp, grind =] lemma ofPL_imp (α β : PLTensorFormula P) :
    ofPL (α.imp β) = (ofPL α).imp (ofPL β) := rfl
@[simp, grind =] lemma ofPL_tensor (α β : PLTensorFormula P) :
    ofPL (α.tensor β) = (ofPL α).tensor (ofPL β) := rfl
@[simp, grind =] lemma ofPL_neg (α : PLTensorFormula P) : ofPL α.neg = (ofPL α).neg := rfl
@[simp, grind =] lemma ofPL_top : ofPL (PLTensorFormula.top : PLTensorFormula P) = top := rfl
@[simp, grind =] lemma ofPL_biimp (α β : PLTensorFormula P) :
    ofPL (α.biimp β) = (ofPL α).biimp (ofPL β) := rfl

/-- Fragment predicate for $\mathbf{PAL\Pi}$: formulas containing no $\mathsf{Kh}$ operator. -/
def IsKhFree : PALKhPiFormula P → Prop
  | var _ | bot => True | kh _ => False | k φ | all _ φ => φ.IsKhFree
  | and φ ψ | or φ ψ | tensor φ ψ | imp φ ψ | announce φ ψ => φ.IsKhFree ∧ ψ.IsKhFree
@[simp, grind =] lemma isKhFree_var (p : P) : (var p).IsKhFree ↔ True := Iff.rfl
@[simp, grind =] lemma isKhFree_bot : (bot : PALKhPiFormula P).IsKhFree ↔ True := Iff.rfl
@[simp, grind =] lemma isKhFree_and (φ ψ : PALKhPiFormula P) :
    (φ.and ψ).IsKhFree ↔ φ.IsKhFree ∧ ψ.IsKhFree := Iff.rfl
@[simp, grind =] lemma isKhFree_or (φ ψ : PALKhPiFormula P) :
    (φ.or ψ).IsKhFree ↔ φ.IsKhFree ∧ ψ.IsKhFree := Iff.rfl
@[simp, grind =] lemma isKhFree_tensor (φ ψ : PALKhPiFormula P) :
    (φ.tensor ψ).IsKhFree ↔ φ.IsKhFree ∧ ψ.IsKhFree := Iff.rfl
@[simp, grind =] lemma isKhFree_imp (φ ψ : PALKhPiFormula P) :
    (φ.imp ψ).IsKhFree ↔ φ.IsKhFree ∧ ψ.IsKhFree := Iff.rfl
@[simp, grind =] lemma isKhFree_k (φ : PALKhPiFormula P) : (k φ).IsKhFree ↔ φ.IsKhFree := Iff.rfl
@[simp, grind =] lemma isKhFree_kh (α : PLTensorFormula P) : (kh α).IsKhFree ↔ False := Iff.rfl
@[simp, grind =] lemma isKhFree_all (p : P) (φ : PALKhPiFormula P) :
    (all p φ).IsKhFree ↔ φ.IsKhFree := Iff.rfl
@[simp, grind =] lemma isKhFree_announce (ψ φ : PALKhPiFormula P) :
    (announce ψ φ).IsKhFree ↔ ψ.IsKhFree ∧ φ.IsKhFree := Iff.rfl

/-- Fragment predicate for formulas containing no public announcement operator $[\cdot]$. -/
def IsAnnounceFree : PALKhPiFormula P → Prop
  | var _ | bot | kh _ => True | announce _ _ => False | k φ | all _ φ => φ.IsAnnounceFree
  | and φ ψ | or φ ψ | tensor φ ψ | imp φ ψ => φ.IsAnnounceFree ∧ ψ.IsAnnounceFree
@[simp, grind =] lemma isAnnounceFree_var (p : P) : (var p).IsAnnounceFree ↔ True := Iff.rfl
@[simp, grind =] lemma isAnnounceFree_bot : (bot : PALKhPiFormula P).IsAnnounceFree ↔ True :=
  Iff.rfl
@[simp, grind =] lemma isAnnounceFree_and (φ ψ : PALKhPiFormula P) :
    (φ.and ψ).IsAnnounceFree ↔ φ.IsAnnounceFree ∧ ψ.IsAnnounceFree := Iff.rfl
@[simp, grind =] lemma isAnnounceFree_or (φ ψ : PALKhPiFormula P) :
    (φ.or ψ).IsAnnounceFree ↔ φ.IsAnnounceFree ∧ ψ.IsAnnounceFree := Iff.rfl
@[simp, grind =] lemma isAnnounceFree_tensor (φ ψ : PALKhPiFormula P) :
    (φ.tensor ψ).IsAnnounceFree ↔ φ.IsAnnounceFree ∧ ψ.IsAnnounceFree := Iff.rfl
@[simp, grind =] lemma isAnnounceFree_imp (φ ψ : PALKhPiFormula P) :
    (φ.imp ψ).IsAnnounceFree ↔ φ.IsAnnounceFree ∧ ψ.IsAnnounceFree := Iff.rfl
@[simp, grind =] lemma isAnnounceFree_k (φ : PALKhPiFormula P) :
    (k φ).IsAnnounceFree ↔ φ.IsAnnounceFree := Iff.rfl
@[simp, grind =] lemma isAnnounceFree_kh (α : PLTensorFormula P) :
    (kh α).IsAnnounceFree ↔ True := Iff.rfl
@[simp, grind =] lemma isAnnounceFree_all (p : P) (φ : PALKhPiFormula P) :
    (all p φ).IsAnnounceFree ↔ φ.IsAnnounceFree := Iff.rfl
@[simp, grind =] lemma isAnnounceFree_announce (ψ φ : PALKhPiFormula P) :
    (announce ψ φ).IsAnnounceFree ↔ False := Iff.rfl

/-- Fragment predicate for formulas containing no propositional quantifier $\forall p$. -/
def IsQuantFree : PALKhPiFormula P → Prop
  | var _ | bot | kh _ => True | all _ _ => False | k φ => φ.IsQuantFree
  | and φ ψ | or φ ψ | tensor φ ψ | imp φ ψ | announce φ ψ => φ.IsQuantFree ∧ ψ.IsQuantFree
@[simp, grind =] lemma isQuantFree_var (p : P) : (var p).IsQuantFree ↔ True := Iff.rfl
@[simp, grind =] lemma isQuantFree_bot : (bot : PALKhPiFormula P).IsQuantFree ↔ True := Iff.rfl
@[simp, grind =] lemma isQuantFree_and (φ ψ : PALKhPiFormula P) :
    (φ.and ψ).IsQuantFree ↔ φ.IsQuantFree ∧ ψ.IsQuantFree := Iff.rfl
@[simp, grind =] lemma isQuantFree_or (φ ψ : PALKhPiFormula P) :
    (φ.or ψ).IsQuantFree ↔ φ.IsQuantFree ∧ ψ.IsQuantFree := Iff.rfl
@[simp, grind =] lemma isQuantFree_tensor (φ ψ : PALKhPiFormula P) :
    (φ.tensor ψ).IsQuantFree ↔ φ.IsQuantFree ∧ ψ.IsQuantFree := Iff.rfl
@[simp, grind =] lemma isQuantFree_imp (φ ψ : PALKhPiFormula P) :
    (φ.imp ψ).IsQuantFree ↔ φ.IsQuantFree ∧ ψ.IsQuantFree := Iff.rfl
@[simp, grind =] lemma isQuantFree_k (φ : PALKhPiFormula P) :
    (k φ).IsQuantFree ↔ φ.IsQuantFree := Iff.rfl
@[simp, grind =] lemma isQuantFree_kh (α : PLTensorFormula P) : (kh α).IsQuantFree ↔ True := Iff.rfl
@[simp, grind =] lemma isQuantFree_all (p : P) (φ : PALKhPiFormula P) :
    (all p φ).IsQuantFree ↔ False := Iff.rfl
@[simp, grind =] lemma isQuantFree_announce (ψ φ : PALKhPiFormula P) :
    (announce ψ φ).IsQuantFree ↔ ψ.IsQuantFree ∧ φ.IsQuantFree := Iff.rfl

/-- Fragment predicate for $\mathbf{EL\Pi}$: formulas free of both $\mathsf{Kh}$ and $[\cdot]$. -/
def IsELPi (φ : PALKhPiFormula P) : Prop := φ.IsKhFree ∧ φ.IsAnnounceFree
lemma isELPi_def (φ : PALKhPiFormula P) : φ.IsELPi = (φ.IsKhFree ∧ φ.IsAnnounceFree) := rfl

/-- Fragment predicate for basic epistemic logic $\mathbf{EL}$: $\mathbf{EL\Pi}$ formulas free
of propositional quantifiers. -/
def IsEL (φ : PALKhPiFormula P) : Prop := φ.IsELPi ∧ φ.IsQuantFree
lemma isEL_def (φ : PALKhPiFormula P) : φ.IsEL = (φ.IsELPi ∧ φ.IsQuantFree) := rfl

/-- Free occurrence predicate: `φ.IsFreeIn p` holds when atom `p` occurs free in `φ`. -/
def IsFreeIn : PALKhPiFormula P → P → Prop
  | var q, p => p = q | bot, _ => False | k φ, p => φ.IsFreeIn p | kh α, p => p ∈ α.varSet
  | all q φ, p => p ≠ q ∧ φ.IsFreeIn p
  | and φ ψ, p | or φ ψ, p | tensor φ ψ, p | imp φ ψ, p | announce φ ψ, p =>
      φ.IsFreeIn p ∨ ψ.IsFreeIn p
@[simp, grind =] lemma isFreeIn_var (q p : P) : (var q).IsFreeIn p ↔ p = q := Iff.rfl
@[simp, grind =] lemma isFreeIn_bot (p : P) : (bot : PALKhPiFormula P).IsFreeIn p ↔ False := Iff.rfl
@[simp, grind =] lemma isFreeIn_and (φ ψ : PALKhPiFormula P) (p : P) :
    (φ.and ψ).IsFreeIn p ↔ φ.IsFreeIn p ∨ ψ.IsFreeIn p := Iff.rfl
@[simp, grind =] lemma isFreeIn_or (φ ψ : PALKhPiFormula P) (p : P) :
    (φ.or ψ).IsFreeIn p ↔ φ.IsFreeIn p ∨ ψ.IsFreeIn p := Iff.rfl
@[simp, grind =] lemma isFreeIn_tensor (φ ψ : PALKhPiFormula P) (p : P) :
    (φ.tensor ψ).IsFreeIn p ↔ φ.IsFreeIn p ∨ ψ.IsFreeIn p := Iff.rfl
@[simp, grind =] lemma isFreeIn_imp (φ ψ : PALKhPiFormula P) (p : P) :
    (φ.imp ψ).IsFreeIn p ↔ φ.IsFreeIn p ∨ ψ.IsFreeIn p := Iff.rfl
@[simp, grind =] lemma isFreeIn_k (φ : PALKhPiFormula P) (p : P) :
    (k φ).IsFreeIn p ↔ φ.IsFreeIn p := Iff.rfl
@[simp, grind =] lemma isFreeIn_kh (α : PLTensorFormula P) (p : P) :
    (kh α).IsFreeIn p ↔ p ∈ α.varSet := Iff.rfl
@[simp, grind =] lemma isFreeIn_all (q : P) (φ : PALKhPiFormula P) (p : P) :
    (all q φ).IsFreeIn p ↔ p ≠ q ∧ φ.IsFreeIn p := Iff.rfl
@[simp, grind =] lemma isFreeIn_announce (ψ φ : PALKhPiFormula P) (p : P) :
    (announce ψ φ).IsFreeIn p ↔ ψ.IsFreeIn p ∨ φ.IsFreeIn p := Iff.rfl
@[simp, grind =] lemma isFreeIn_neg (φ : PALKhPiFormula P) (p : P) :
    φ.neg.IsFreeIn p ↔ φ.IsFreeIn p := by simp [neg_def]
@[simp, grind =] lemma isFreeIn_top (p : P) :
    (top : PALKhPiFormula P).IsFreeIn p ↔ False := by simp [top_def]
@[simp, grind =] lemma isFreeIn_biimp (φ ψ : PALKhPiFormula P) (p : P) :
    (φ.biimp ψ).IsFreeIn p ↔ φ.IsFreeIn p ∨ ψ.IsFreeIn p := by
  simp only [biimp_def, isFreeIn_and, isFreeIn_imp]; tauto
@[simp, grind =] lemma isFreeIn_ofPL (α : PLTensorFormula P) (p : P) :
    (ofPL α).IsFreeIn p ↔ p ∈ α.varSet := by induction α <;> simp [*]

/-- List of all propositional atoms occurring (free or bound) in a $\mathbf{PALKh\Pi}$-formula. -/
def allVarList : PALKhPiFormula P → List P
  | var p => [p] | bot => [] | k φ => φ.allVarList | kh α => α.varList
  | all p φ => p :: φ.allVarList
  | and φ ψ | or φ ψ | tensor φ ψ | imp φ ψ | announce φ ψ => φ.allVarList ++ ψ.allVarList
@[simp, grind =] lemma allVarList_var (p : P) : (var p).allVarList = [p] := rfl
@[simp, grind =] lemma allVarList_bot : (bot : PALKhPiFormula P).allVarList = [] := rfl
@[simp, grind =] lemma allVarList_and (φ ψ : PALKhPiFormula P) :
    (φ.and ψ).allVarList = φ.allVarList ++ ψ.allVarList := rfl
@[simp, grind =] lemma allVarList_or (φ ψ : PALKhPiFormula P) :
    (φ.or ψ).allVarList = φ.allVarList ++ ψ.allVarList := rfl
@[simp, grind =] lemma allVarList_tensor (φ ψ : PALKhPiFormula P) :
    (φ.tensor ψ).allVarList = φ.allVarList ++ ψ.allVarList := rfl
@[simp, grind =] lemma allVarList_imp (φ ψ : PALKhPiFormula P) :
    (φ.imp ψ).allVarList = φ.allVarList ++ ψ.allVarList := rfl
@[simp, grind =] lemma allVarList_k (φ : PALKhPiFormula P) :
    (k φ).allVarList = φ.allVarList := rfl
@[simp, grind =] lemma allVarList_kh (α : PLTensorFormula P) : (kh α).allVarList = α.varList := rfl
@[simp, grind =] lemma allVarList_all (p : P) (φ : PALKhPiFormula P) :
    (all p φ).allVarList = p :: φ.allVarList := rfl
@[simp, grind =] lemma allVarList_announce (ψ φ : PALKhPiFormula P) :
    (announce ψ φ).allVarList = ψ.allVarList ++ φ.allVarList := rfl
@[simp, grind =] lemma allVarList_neg (φ : PALKhPiFormula P) :
    φ.neg.allVarList = φ.allVarList := by simp [neg_def]
@[simp, grind =] lemma allVarList_top : (top : PALKhPiFormula P).allVarList = [] := by
  simp [top_def]

/-- Every free atom of `φ` appears in `φ.allVarList`. -/
theorem mem_allVarList_of_isFreeIn {φ : PALKhPiFormula P} {p : P} (h : φ.IsFreeIn p) :
    p ∈ φ.allVarList := by
  induction φ with
  | var q => simp_all
  | bot => exact h.elim
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂
  | announce _ _ ih₁ ih₂ =>
    exact h.elim (fun h₁ ↦ List.mem_append_left _ (ih₁ h₁))
      (fun h₂ ↦ List.mem_append_right _ (ih₂ h₂))
  | k _ ih => exact ih h
  | kh α => exact PLTensorFormula.mem_varList_iff.mpr h
  | all q _ ih => exact List.mem_cons_of_mem q (ih h.2)

/-- Functorial atom renaming on $\mathbf{PALKh\Pi}$-formulas. -/
def mapVar {Q : Type*} (f : P → Q) : PALKhPiFormula P → PALKhPiFormula Q
  | var p => var (f p)
  | bot => bot
  | and φ ψ => (φ.mapVar f).and (ψ.mapVar f)
  | or φ ψ => (φ.mapVar f).or (ψ.mapVar f)
  | tensor φ ψ => (φ.mapVar f).tensor (ψ.mapVar f)
  | imp φ ψ => (φ.mapVar f).imp (ψ.mapVar f)
  | k φ => k (φ.mapVar f)
  | kh α => kh (α.mapVar f)
  | all p φ => all (f p) (φ.mapVar f)
  | announce ψ φ => announce (ψ.mapVar f) (φ.mapVar f)
@[simp, grind =] lemma mapVar_var {Q : Type*} (f : P → Q) (p : P) :
    (var p).mapVar f = var (f p) := rfl
@[simp, grind =] lemma mapVar_bot {Q : Type*} (f : P → Q) :
    (bot : PALKhPiFormula P).mapVar f = bot := rfl
@[simp, grind =] lemma mapVar_and {Q : Type*} (f : P → Q) (φ ψ : PALKhPiFormula P) :
    (φ.and ψ).mapVar f = (φ.mapVar f).and (ψ.mapVar f) := rfl
@[simp, grind =] lemma mapVar_or {Q : Type*} (f : P → Q) (φ ψ : PALKhPiFormula P) :
    (φ.or ψ).mapVar f = (φ.mapVar f).or (ψ.mapVar f) := rfl
@[simp, grind =] lemma mapVar_tensor {Q : Type*} (f : P → Q) (φ ψ : PALKhPiFormula P) :
    (φ.tensor ψ).mapVar f = (φ.mapVar f).tensor (ψ.mapVar f) := rfl
@[simp, grind =] lemma mapVar_imp {Q : Type*} (f : P → Q) (φ ψ : PALKhPiFormula P) :
    (φ.imp ψ).mapVar f = (φ.mapVar f).imp (ψ.mapVar f) := rfl
@[simp, grind =] lemma mapVar_k {Q : Type*} (f : P → Q) (φ : PALKhPiFormula P) :
    (k φ).mapVar f = k (φ.mapVar f) := rfl
@[simp, grind =] lemma mapVar_kh {Q : Type*} (f : P → Q) (α : PLTensorFormula P) :
    (kh α).mapVar f = kh (α.mapVar f) := rfl
@[simp, grind =] lemma mapVar_all {Q : Type*} (f : P → Q) (p : P) (φ : PALKhPiFormula P) :
    (all p φ).mapVar f = all (f p) (φ.mapVar f) := rfl
@[simp, grind =] lemma mapVar_announce {Q : Type*} (f : P → Q) (ψ φ : PALKhPiFormula P) :
    (announce ψ φ).mapVar f = announce (ψ.mapVar f) (φ.mapVar f) := rfl
@[simp, grind =] lemma mapVar_neg {Q : Type*} (f : P → Q) (φ : PALKhPiFormula P) :
    φ.neg.mapVar f = (φ.mapVar f).neg := rfl
@[simp, grind =] lemma mapVar_top {Q : Type*} (f : P → Q) :
    (top : PALKhPiFormula P).mapVar f = top := rfl
@[simp, grind =] lemma mapVar_biimp {Q : Type*} (f : P → Q) (φ ψ : PALKhPiFormula P) :
    (φ.biimp ψ).mapVar f = (φ.mapVar f).biimp (ψ.mapVar f) := rfl
@[simp, grind =] lemma mapVar_hatK {Q : Type*} (f : P → Q) (φ : PALKhPiFormula P) :
    φ.hatK.mapVar f = (φ.mapVar f).hatK := rfl
@[simp, grind =] lemma mapVar_ex {Q : Type*} (f : P → Q) (p : P) (φ : PALKhPiFormula P) :
    (ex p φ).mapVar f = ex (f p) (φ.mapVar f) := rfl
@[simp] theorem mapVar_id (φ : PALKhPiFormula P) : φ.mapVar id = φ := by
  induction φ <;> simp [*]
theorem mapVar_comp {Q R : Type*} (g : Q → R) (f : P → Q) (φ : PALKhPiFormula P) :
    (φ.mapVar f).mapVar g = φ.mapVar (g ∘ f) := by
  induction φ <;> simp [PLTensorFormula.mapVar_comp, *]

end Syntax

section Semantics
variable {P : Type u}

/-- Pointed satisfaction relation $\mathcal{M}, x \vDash \varphi$ for $\mathbf{PALKh\Pi}$. -/
def Satisfies : ∀ (M : EpistemicModel.{u, w} P), M.World → PALKhPiFormula P → Prop
  | M, x, .var p => x ∈ M.val p
  | _, _, .bot => False
  | M, x, .and φ ψ => Satisfies M x φ ∧ Satisfies M x ψ
  | M, x, .or φ ψ => Satisfies M x φ ∨ Satisfies M x ψ
  | M, x, .tensor φ ψ => Satisfies M x φ ∨ Satisfies M x ψ
  | M, x, .imp φ ψ => Satisfies M x φ → Satisfies M x ψ
  | M, _, .k φ => ∀ v : M.World, Satisfies M v φ
  | M, _, .kh α => ∃ r : α.ResolutionSpace, ∀ v : M.World, r ∈ α.resolution M v
  | M, x, .all p φ => ∀ U : Set M.World, Satisfies (M.update p U) x φ
  | M, x, .announce ψ φ =>
      ∀ h : Satisfies M x ψ, Satisfies (M.restrict {v | Satisfies M v ψ} ⟨x, h⟩) ⟨x, h⟩ φ

section SatisfiesSimp
variable (M : EpistemicModel.{u, w} P) (x : M.World)
@[simp, grind =] lemma satisfies_var (p : P) : (var p).Satisfies M x ↔ x ∈ M.val p := Iff.rfl
@[simp, grind =] lemma satisfies_bot : (bot : PALKhPiFormula P).Satisfies M x ↔ False := Iff.rfl
@[simp, grind =] lemma satisfies_and (φ ψ : PALKhPiFormula P) :
    (φ.and ψ).Satisfies M x ↔ φ.Satisfies M x ∧ ψ.Satisfies M x := Iff.rfl
@[simp, grind =] lemma satisfies_or (φ ψ : PALKhPiFormula P) :
    (φ.or ψ).Satisfies M x ↔ φ.Satisfies M x ∨ ψ.Satisfies M x := Iff.rfl
@[simp, grind =] lemma satisfies_tensor (φ ψ : PALKhPiFormula P) :
    (φ.tensor ψ).Satisfies M x ↔ φ.Satisfies M x ∨ ψ.Satisfies M x := Iff.rfl
@[simp, grind =] lemma satisfies_imp (φ ψ : PALKhPiFormula P) :
    (φ.imp ψ).Satisfies M x ↔ (φ.Satisfies M x → ψ.Satisfies M x) := Iff.rfl
@[simp, grind =] lemma satisfies_k (φ : PALKhPiFormula P) :
    (k φ).Satisfies M x ↔ ∀ v : M.World, φ.Satisfies M v := Iff.rfl
@[simp, grind =] lemma satisfies_kh (α : PLTensorFormula P) :
    (kh α).Satisfies M x ↔ ∃ r : α.ResolutionSpace, ∀ v : M.World, r ∈ α.resolution M v := Iff.rfl
@[simp, grind =] lemma satisfies_all (p : P) (φ : PALKhPiFormula P) :
    (all p φ).Satisfies M x ↔ ∀ U : Set M.World, φ.Satisfies (M.update p U) x := Iff.rfl
@[simp, grind =] lemma satisfies_announce (ψ φ : PALKhPiFormula P) :
    (announce ψ φ).Satisfies M x ↔
      ∀ h : ψ.Satisfies M x,
        φ.Satisfies (M.restrict {v | ψ.Satisfies M v} ⟨x, h⟩) ⟨x, h⟩ := Iff.rfl
@[simp, grind =] lemma satisfies_neg (φ : PALKhPiFormula P) :
    φ.neg.Satisfies M x ↔ ¬ φ.Satisfies M x := Iff.rfl
@[simp, grind =] lemma satisfies_top : (top : PALKhPiFormula P).Satisfies M x ↔ True := by
  simp [top_def]
@[simp, grind =] lemma satisfies_biimp (φ ψ : PALKhPiFormula P) :
    (φ.biimp ψ).Satisfies M x ↔ (φ.Satisfies M x ↔ ψ.Satisfies M x) := by
  simp [biimp_def, iff_iff_implies_and_implies]
@[simp, grind =] lemma satisfies_hatK (φ : PALKhPiFormula P) :
    φ.hatK.Satisfies M x ↔ ∃ v : M.World, φ.Satisfies M v := by simp [hatK_def]
@[simp, grind =] lemma satisfies_ex (p : P) (φ : PALKhPiFormula P) :
    (ex p φ).Satisfies M x ↔ ∃ U : Set M.World, φ.Satisfies (M.update p U) x := by
  rw [ex_def, satisfies_neg, satisfies_all]
  exact ⟨fun h ↦ by by_contra hex; exact h fun U hφ ↦ hex ⟨U, hφ⟩,
    fun ⟨U, hU⟩ hall ↦ hall U hU⟩
@[simp, grind =] lemma satisfies_diaAnnounce (ψ φ : PALKhPiFormula P) :
    (diaAnnounce ψ φ).Satisfies M x ↔
      ∃ h : ψ.Satisfies M x,
        φ.Satisfies (M.restrict {v | ψ.Satisfies M v} ⟨x, h⟩) ⟨x, h⟩ := by
  rw [diaAnnounce_def, satisfies_neg, satisfies_announce]
  exact ⟨fun h ↦ by by_contra hex; exact h fun hx hφ ↦ hex ⟨hx, hφ⟩,
    fun ⟨hx, hφ⟩ hall ↦ hall hx hφ⟩
end SatisfiesSimp

/-- Truth set $\llbracket \varphi \rrbracket_{\mathcal{M}} = \{x \in W_{\mathcal{M}} \mid
\mathcal{M}, x \vDash \varphi\}$. -/
def truthSet (M : EpistemicModel.{u, w} P) (φ : PALKhPiFormula P) : Set M.World :=
  {x : M.World | φ.Satisfies M x}
lemma truthSet_def (M : EpistemicModel.{u, w} P) (φ : PALKhPiFormula P) :
    truthSet M φ = {x : M.World | φ.Satisfies M x} := rfl
@[simp, grind =] lemma mem_truthSet_iff (M : EpistemicModel.{u, w} P) (φ : PALKhPiFormula P)
    (x : M.World) : x ∈ truthSet M φ ↔ φ.Satisfies M x := Iff.rfl

/-- Model-level satisfaction $\mathcal{M} \vDash \varphi$: `φ` holds at every world of `M`. -/
def ModelSatisfies (M : EpistemicModel.{u, w} P) (φ : PALKhPiFormula P) : Prop :=
  ∀ x : M.World, φ.Satisfies M x
lemma modelSatisfies_def (M : EpistemicModel.{u, w} P) (φ : PALKhPiFormula P) :
    φ.ModelSatisfies M = ∀ x : M.World, φ.Satisfies M x := rfl

/-- Global validity $\vDash \varphi$ across all pointed epistemic models of world universe `w`. -/
def Valid {P : Type u} (φ : PALKhPiFormula P) : Prop :=
  ∀ (M : EpistemicModel.{u, w} P) (x : M.World), φ.Satisfies M x
lemma valid_def {P : Type u} (φ : PALKhPiFormula P) :
    φ.Valid.{u, w} = ∀ (M : EpistemicModel.{u, w} P) (x : M.World), φ.Satisfies M x := rfl

/-- Semantic entailment $\Gamma \vDash \varphi$ across all pointed epistemic models of world
universe `w`. -/
def Entails {P : Type u} (Γ : Set (PALKhPiFormula P)) (φ : PALKhPiFormula P) : Prop :=
  ∀ (M : EpistemicModel.{u, w} P) (x : M.World), (∀ γ ∈ Γ, γ.Satisfies M x) → φ.Satisfies M x
lemma entails_def {P : Type u} (Γ : Set (PALKhPiFormula P)) (φ : PALKhPiFormula P) :
    Entails.{u, w} Γ φ =
      ∀ (M : EpistemicModel.{u, w} P) (x : M.World),
        (∀ γ ∈ Γ, γ.Satisfies M x) → φ.Satisfies M x := rfl

/-- The know-how logic $\mathbf{KhL} = \{\alpha \in \mathbf{PL}^\otimes \mid
\vDash \mathsf{Kh}\, \alpha\}$. -/
def khLogic (P : Type u) : Set (PLTensorFormula P) := {α | (PALKhPiFormula.kh α).Valid.{u, w}}
lemma khLogic_def (P : Type u) :
    khLogic.{u, w} P = {α | (PALKhPiFormula.kh α).Valid.{u, w}} := rfl
@[simp, grind =] lemma mem_khLogic_iff {P : Type u} {α : PLTensorFormula P} :
    α ∈ khLogic.{u, w} P ↔ (PALKhPiFormula.kh α).Valid.{u, w} := Iff.rfl

/-- `K φ` holds at a pointed model iff `φ` holds globally on the model. -/
theorem satisfies_k_iff_modelSatisfies (M : EpistemicModel.{u, w} P) (x : M.World)
    (φ : PALKhPiFormula P) : (k φ).Satisfies M x ↔ φ.ModelSatisfies M := Iff.rfl

/-- `Kh α` is world-independent: it holds globally on `M` iff it holds at a given world `x`. -/
theorem modelSatisfies_kh_iff_satisfies (M : EpistemicModel.{u, w} P) (x : M.World)
    (α : PLTensorFormula P) : (kh α).ModelSatisfies M ↔ (kh α).Satisfies M x :=
  ⟨fun h ↦ h x, fun h _ ↦ h⟩

/-- `Kh α` holds at a pointed model iff `α` has a uniform resolution across all worlds of `M`. -/
theorem satisfies_kh_iff_stateResolution_univ_nonempty (M : EpistemicModel.{u, w} P)
    (x : M.World) (α : PLTensorFormula P) :
    (kh α).Satisfies M x ↔ (α.stateResolution M Set.univ).Nonempty := by simp [Set.Nonempty]

/-- `Kh α` holds on `M` iff `α` has a uniform resolution across all worlds of `M`. -/
theorem modelSatisfies_kh_iff_stateResolution_univ_nonempty (M : EpistemicModel.{u, w} P)
    (α : PLTensorFormula P) :
    (kh α).ModelSatisfies M ↔ (α.stateResolution M Set.univ).Nonempty := by
  obtain ⟨x⟩ := M.nonempty
  rw [modelSatisfies_kh_iff_satisfies M x α, satisfies_kh_iff_stateResolution_univ_nonempty]

/-- Isomorphism and valuation-agreement invariance of `Satisfies`: if a bijection
`e : M₁.World ≃ M₂.World` preserves the valuations of all free atoms of `φ`, then `φ` has the
same truth value at `x` in `M₁` and at `e x` in `M₂`. -/
theorem satisfies_iff_of_equiv {M₁ : EpistemicModel.{u, w} P} {M₂ : EpistemicModel.{u, w'} P}
    (e : M₁.World ≃ M₂.World) {φ : PALKhPiFormula P}
    (h : ∀ p, φ.IsFreeIn p → ∀ v : M₁.World, v ∈ M₁.val p ↔ e v ∈ M₂.val p)
    (x : M₁.World) : φ.Satisfies M₁ x ↔ φ.Satisfies M₂ (e x) := by
  induction φ generalizing M₁ M₂ with
  | var p => exact h p rfl x
  | bot => rfl
  | and _ _ ih₁ ih₂ =>
    exact and_congr (ih₁ e (fun p hp ↦ h p (Or.inl hp)) x) (ih₂ e (fun p hp ↦ h p (Or.inr hp)) x)
  | or _ _ ih₁ ih₂ =>
    exact or_congr (ih₁ e (fun p hp ↦ h p (Or.inl hp)) x) (ih₂ e (fun p hp ↦ h p (Or.inr hp)) x)
  | tensor _ _ ih₁ ih₂ =>
    exact or_congr (ih₁ e (fun p hp ↦ h p (Or.inl hp)) x) (ih₂ e (fun p hp ↦ h p (Or.inr hp)) x)
  | imp _ _ ih₁ ih₂ =>
    exact imp_congr (ih₁ e (fun p hp ↦ h p (Or.inl hp)) x) (ih₂ e (fun p hp ↦ h p (Or.inr hp)) x)
  | k _ ih => exact e.forall_congr fun v ↦ ih e h v
  | kh α =>
    refine exists_congr fun r ↦ e.forall_congr fun v ↦ ?_
    rw [PLTensorFormula.resolution_eq_of_forall_mem_varSet (N := M₂) (y := e v)
      (fun p hp ↦ h p hp v)]
  | all q φ ih =>
    simp only [satisfies_all]
    constructor
    · intro h₁ U₂
      have hagree : ∀ p, φ.IsFreeIn p → ∀ v : (M₁.update q (e ⁻¹' U₂)).World,
          v ∈ (M₁.update q (e ⁻¹' U₂)).val p ↔ e v ∈ (M₂.update q U₂).val p := by
        intro p hp v
        by_cases hpq : p = q
        · subst hpq
          rw [EpistemicModel.update_val_self, EpistemicModel.update_val_self]; rfl
        · rw [EpistemicModel.update_val_of_ne _ _ hpq, EpistemicModel.update_val_of_ne _ _ hpq]
          exact h p ⟨hpq, hp⟩ v
      exact (ih (M₁ := M₁.update q (e ⁻¹' U₂)) (M₂ := M₂.update q U₂) e hagree x).mp (h₁ (e ⁻¹' U₂))
    · intro h₂ U₁
      have hagree : ∀ p, φ.IsFreeIn p → ∀ v : (M₁.update q U₁).World,
          v ∈ (M₁.update q U₁).val p ↔ e v ∈ (M₂.update q (e.symm ⁻¹' U₁)).val p := by
        intro p hp v
        by_cases hpq : p = q
        · subst hpq
          rw [EpistemicModel.update_val_self, EpistemicModel.update_val_self]
          exact ⟨fun hv ↦ show e.symm (e v) ∈ U₁ from (Equiv.symm_apply_apply e v).symm ▸ hv,
            fun hv ↦ show v ∈ U₁ from (Equiv.symm_apply_apply e v) ▸ hv⟩
        · rw [EpistemicModel.update_val_of_ne _ _ hpq, EpistemicModel.update_val_of_ne _ _ hpq]
          exact h p ⟨hpq, hp⟩ v
      exact (ih (M₁ := M₁.update q U₁) (M₂ := M₂.update q (e.symm ⁻¹' U₁)) e hagree x).mpr
        (h₂ (e.symm ⁻¹' U₁))
  | announce ψ φ ih₁ ih₂ =>
    have hψ : ∀ v : M₁.World, ψ.Satisfies M₁ v ↔ ψ.Satisfies M₂ (e v) :=
      fun v ↦ ih₁ e (fun p hp ↦ h p (Or.inl hp)) v
    simp only [satisfies_announce]
    constructor
    · intro h₁ hx₂
      have hx₁ : ψ.Satisfies M₁ x := (hψ x).mpr hx₂
      let e' : (M₁.restrict {v | ψ.Satisfies M₁ v} ⟨x, hx₁⟩).World ≃
          (M₂.restrict {v | ψ.Satisfies M₂ v} ⟨e x, hx₂⟩).World := Equiv.subtypeEquiv e hψ
      exact (ih₂ e' (fun p hp v ↦ h p (Or.inr hp) v.1) ⟨x, hx₁⟩).mp (h₁ hx₁)
    · intro h₂ hx₁
      have hx₂ : ψ.Satisfies M₂ (e x) := (hψ x).mp hx₁
      let e' : (M₁.restrict {v | ψ.Satisfies M₁ v} ⟨x, hx₁⟩).World ≃
          (M₂.restrict {v | ψ.Satisfies M₂ v} ⟨e x, hx₂⟩).World := Equiv.subtypeEquiv e hψ
      exact (ih₂ e' (fun p hp v ↦ h p (Or.inr hp) v.1) ⟨x, hx₁⟩).mpr (h₂ hx₂)

/-- Updating an atom not occurring free in `φ` preserves satisfaction of `φ`. -/
theorem satisfies_update_of_not_isFreeIn {M : EpistemicModel.{u, w} P} {p : P}
    {U : Set M.World} {x : M.World} {φ : PALKhPiFormula P} (hp : ¬ φ.IsFreeIn p) :
    φ.Satisfies (M.update p U) x ↔ φ.Satisfies M x :=
  satisfies_iff_of_equiv (M₁ := M.update p U) (M₂ := M) (Equiv.refl M.World)
    (fun q hq _ ↦ by
      have hqp : q ≠ p := fun h ↦ hp (h ▸ hq)
      rw [EpistemicModel.update_val_of_ne M U hqp]; rfl) x

/-- Restricting a model to equal subsets yields the same satisfaction values. -/
theorem satisfies_restrict_congr {M : EpistemicModel.{u, w} P} {X Y : Set M.World}
    (hXY : ∀ v, v ∈ X ↔ v ∈ Y) (hX : X.Nonempty) (hY : Y.Nonempty)
    {x : M.World} (hxX : x ∈ X) (hxY : x ∈ Y) (φ : PALKhPiFormula P) :
    φ.Satisfies (M.restrict X hX) ⟨x, hxX⟩ ↔ φ.Satisfies (M.restrict Y hY) ⟨x, hxY⟩ :=
  satisfies_iff_of_equiv (M₁ := M.restrict X hX) (M₂ := M.restrict Y hY)
    (Equiv.subtypeEquivRight hXY) (fun _ _ _ ↦ Iff.rfl) ⟨x, hxX⟩

/-- Expressing the arbitrary announcement modality $\Box \varphi$ via $\forall p\,[p]\varphi$
when `p` does not occur free in `φ`. -/
theorem satisfies_all_announce_of_not_isFreeIn (M : EpistemicModel.{u, w} P) (x : M.World)
    {φ : PALKhPiFormula P} {p : P} (hp : ¬ φ.IsFreeIn p) :
    (all p (announce (var p) φ)).Satisfies M x ↔
      ∀ (X : Set M.World) (hx : x ∈ X), φ.Satisfies (M.restrict X ⟨x, hx⟩) ⟨x, hx⟩ := by
  have hpv : ∀ (U : Set M.World) (v : M.World),
      (var p).Satisfies (M.update p U) v ↔ v ∈ U := fun U v ↦ by
    change v ∈ (M.update p U).val p ↔ v ∈ U
    rw [EpistemicModel.update_val_self]; rfl
  simp only [satisfies_all]
  constructor
  · intro h X hx
    have hx' : (var p).Satisfies (M.update p X) x := (hpv X x).mpr hx
    have h1 := (satisfies_restrict_congr (M := M.update p X) (hpv X)
      ⟨x, hx'⟩ ⟨x, hx⟩ hx' hx φ).mp (h X hx')
    exact (satisfies_iff_of_equiv (M₁ := (M.update p X).restrict X ⟨x, hx⟩)
      (M₂ := M.restrict X ⟨x, hx⟩) (Equiv.refl _) (fun q hq v ↦ by
        have hqp : q ≠ p := fun heq ↦ hp (heq ▸ hq)
        change v.1 ∈ (M.update p X).val q ↔ v.1 ∈ M.val q
        rw [EpistemicModel.update_val_of_ne M X hqp]; rfl) ⟨x, hx⟩).mp h1
  · intro h U hx'
    have hx : x ∈ U := (hpv U x).mp hx'
    have h1 := (satisfies_iff_of_equiv (M₁ := (M.update p U).restrict U ⟨x, hx⟩)
      (M₂ := M.restrict U ⟨x, hx⟩) (Equiv.refl _) (fun q hq v ↦ by
        have hqp : q ≠ p := fun heq ↦ hp (heq ▸ hq)
        change v.1 ∈ (M.update p U).val q ↔ v.1 ∈ M.val q
        rw [EpistemicModel.update_val_of_ne M U hqp]; rfl) ⟨x, hx⟩).mpr (h U hx)
    exact (satisfies_restrict_congr (M := M.update p U) (hpv U)
      ⟨x, hx'⟩ ⟨x, hx⟩ hx' hx φ).mpr h1

/-- Pointed satisfaction of a $\mathbf{PL}^\otimes$-formula coincides with non-emptiness of its
actual resolution set at the current world. -/
theorem satisfies_ofPL_iff_resolution_nonempty (M : EpistemicModel.{u, w} P) (x : M.World)
    (α : PLTensorFormula P) :
    (ofPL α).Satisfies M x ↔ (α.resolution M x).Nonempty := by
  induction α with
  | var p => simp [Set.Nonempty]
  | bot => simp
  | and α β ih₁ ih₂ =>
    rw [ofPL_and, satisfies_and, ih₁, ih₂, PLTensorFormula.resolution_and]
    exact ⟨fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨(a, b), ⟨ha, hb⟩⟩,
      fun ⟨⟨a, b⟩, ⟨ha, hb⟩⟩ ↦ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩⟩
  | or α β ih₁ ih₂ =>
    rw [ofPL_or, satisfies_or, ih₁, ih₂, PLTensorFormula.resolution_or]
    exact ⟨fun h ↦ h.elim (fun ⟨a, ha⟩ ↦ ⟨Sum.inl a, Or.inl ⟨a, ha, rfl⟩⟩)
        (fun ⟨b, hb⟩ ↦ ⟨Sum.inr b, Or.inr ⟨b, hb, rfl⟩⟩),
      fun ⟨_, hr⟩ ↦ hr.elim (fun ⟨a, ha, _⟩ ↦ Or.inl ⟨a, ha⟩) (fun ⟨b, hb, _⟩ ↦ Or.inr ⟨b, hb⟩)⟩
  | imp α β ih₁ ih₂ =>
    rw [ofPL_imp, satisfies_imp, ih₁, ih₂, PLTensorFormula.resolution_imp]
    constructor
    · intro h
      by_cases hα : (α.resolution M x).Nonempty
      · obtain ⟨b, hb⟩ := h hα; exact ⟨fun _ ↦ b, fun _ _ ↦ hb⟩
      · exact ⟨fun _ ↦ β.defaultResolution, fun a ha ↦ absurd ⟨a, ha⟩ hα⟩
    · rintro ⟨f, hf⟩ ⟨a, ha⟩; exact ⟨f a, hf ha⟩
  | tensor α β ih₁ ih₂ =>
    rw [ofPL_tensor, satisfies_tensor, ih₁, ih₂, PLTensorFormula.resolution_tensor]
    exact ⟨fun h ↦ h.elim (fun ⟨a, ha⟩ ↦ ⟨(a, β.defaultResolution), Or.inl ⟨ha, trivial⟩⟩)
        (fun ⟨b, hb⟩ ↦ ⟨(α.defaultResolution, b), Or.inr ⟨trivial, hb⟩⟩),
      fun ⟨⟨a, b⟩, hr⟩ ↦ hr.elim (fun ⟨ha, _⟩ ↦ Or.inl ⟨a, ha⟩) (fun ⟨_, hb⟩ ↦ Or.inr ⟨b, hb⟩)⟩

/-- Knowing how implies knowing that: $\vDash \mathsf{Kh}\,\alpha \to \mathsf{K}\alpha$. -/
theorem valid_kh_imp_k (α : PLTensorFormula P) : ((kh α).imp (k (ofPL α))).Valid.{u, w} :=
  fun M _ ⟨r, hr⟩ v ↦ (satisfies_ofPL_iff_resolution_nonempty M v α).mpr ⟨r, hr v⟩

/-- For atomic propositions, knowing how and knowing that coincide:
$\vDash \mathsf{Kh}\, p \leftrightarrow \mathsf{K} p$. -/
theorem valid_kh_var_biimp_k (p : P) : ((kh (.var p)).biimp (k (.var p))).Valid.{u, w} := by
  intro M x
  simp only [satisfies_biimp, satisfies_kh, PLTensorFormula.resolution_var, Set.mem_ofPred_eq,
    satisfies_k, satisfies_var]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨PUnit.unit, h⟩⟩

/-- Context-replacement relation allowing zero or more occurrences of `φ` outside the scope of
any $\mathsf{Kh}$ modality in `χ` to be replaced by `ψ`, producing `χ'`. -/
inductive ReplacesOutsideKh (φ ψ : PALKhPiFormula P) :
    PALKhPiFormula P → PALKhPiFormula P → Prop where
  | refl (χ : PALKhPiFormula P) : ReplacesOutsideKh φ ψ χ χ
  | hit : ReplacesOutsideKh φ ψ φ ψ
  | and {χ₁ χ₁' χ₂ χ₂' : PALKhPiFormula P} :
      ReplacesOutsideKh φ ψ χ₁ χ₁' → ReplacesOutsideKh φ ψ χ₂ χ₂' →
      ReplacesOutsideKh φ ψ (χ₁.and χ₂) (χ₁'.and χ₂')
  | or {χ₁ χ₁' χ₂ χ₂' : PALKhPiFormula P} :
      ReplacesOutsideKh φ ψ χ₁ χ₁' → ReplacesOutsideKh φ ψ χ₂ χ₂' →
      ReplacesOutsideKh φ ψ (χ₁.or χ₂) (χ₁'.or χ₂')
  | tensor {χ₁ χ₁' χ₂ χ₂' : PALKhPiFormula P} :
      ReplacesOutsideKh φ ψ χ₁ χ₁' → ReplacesOutsideKh φ ψ χ₂ χ₂' →
      ReplacesOutsideKh φ ψ (χ₁.tensor χ₂) (χ₁'.tensor χ₂')
  | imp {χ₁ χ₁' χ₂ χ₂' : PALKhPiFormula P} :
      ReplacesOutsideKh φ ψ χ₁ χ₁' → ReplacesOutsideKh φ ψ χ₂ χ₂' →
      ReplacesOutsideKh φ ψ (χ₁.imp χ₂) (χ₁'.imp χ₂')
  | k {χ₁ χ₁' : PALKhPiFormula P} :
      ReplacesOutsideKh φ ψ χ₁ χ₁' → ReplacesOutsideKh φ ψ (k χ₁) (k χ₁')
  | all (p : P) {χ₁ χ₁' : PALKhPiFormula P} :
      ReplacesOutsideKh φ ψ χ₁ χ₁' → ReplacesOutsideKh φ ψ (all p χ₁) (all p χ₁')
  | announce {χ₁ χ₁' χ₂ χ₂' : PALKhPiFormula P} :
      ReplacesOutsideKh φ ψ χ₁ χ₁' → ReplacesOutsideKh φ ψ χ₂ χ₂' →
      ReplacesOutsideKh φ ψ (announce χ₁ χ₂) (announce χ₁' χ₂')

/-- Restricted replacement of equivalents: if $\vDash \varphi \leftrightarrow \psi$, then
replacing occurrences of $\varphi$ by $\psi$ outside the scope of $\mathsf{Kh}$ preserves global
equivalence. -/
theorem valid_biimp_of_replacesOutsideKh {φ ψ χ χ' : PALKhPiFormula P}
    (h : (φ.biimp ψ).Valid.{u, w}) (hr : ReplacesOutsideKh φ ψ χ χ') :
    (χ'.biimp χ).Valid.{u, w} := by
  induction hr with
  | refl _ => intro M x; simp
  | hit =>
    intro M x
    exact (satisfies_biimp M x ψ φ).mpr ((satisfies_biimp M x φ ψ).mp (h M x)).symm
  | and _ _ ih₁ ih₂ =>
    intro M x
    exact (satisfies_biimp M x _ _).mpr
      (and_congr ((satisfies_biimp M x _ _).mp (ih₁ M x)) ((satisfies_biimp M x _ _).mp (ih₂ M x)))
  | or _ _ ih₁ ih₂ =>
    intro M x
    exact (satisfies_biimp M x _ _).mpr
      (or_congr ((satisfies_biimp M x _ _).mp (ih₁ M x)) ((satisfies_biimp M x _ _).mp (ih₂ M x)))
  | tensor _ _ ih₁ ih₂ =>
    intro M x
    exact (satisfies_biimp M x _ _).mpr
      (or_congr ((satisfies_biimp M x _ _).mp (ih₁ M x)) ((satisfies_biimp M x _ _).mp (ih₂ M x)))
  | imp _ _ ih₁ ih₂ =>
    intro M x
    exact (satisfies_biimp M x _ _).mpr
      (imp_congr ((satisfies_biimp M x _ _).mp (ih₁ M x)) ((satisfies_biimp M x _ _).mp (ih₂ M x)))
  | k _ ih =>
    intro M x
    exact (satisfies_biimp M x _ _).mpr
      (forall_congr' fun v ↦ (satisfies_biimp M v _ _).mp (ih M v))
  | all p _ ih =>
    intro M x
    exact (satisfies_biimp M x _ _).mpr
      (forall_congr' fun U ↦ (satisfies_biimp (M.update p U) x _ _).mp (ih (M.update p U) x))
  | announce _ _ ih₁ ih₂ =>
    intro M x
    rename_i χ₁ χ₁' χ₂ χ₂' _ _
    have h₁ : ∀ v : M.World, χ₁'.Satisfies M v ↔ χ₁.Satisfies M v :=
      fun v ↦ (satisfies_biimp M v χ₁' χ₁).mp (ih₁ M v)
    rw [satisfies_biimp, satisfies_announce, satisfies_announce]
    constructor
    · intro h' hx
      have hx' : χ₁'.Satisfies M x := (h₁ x).mpr hx
      let M' := M.restrict {v | χ₁'.Satisfies M v} ⟨x, hx'⟩
      have hres := (satisfies_biimp M' ⟨x, hx'⟩ χ₂' χ₂).mp (ih₂ M' ⟨x, hx'⟩)
      exact (satisfies_restrict_congr h₁ ⟨x, hx'⟩ ⟨x, hx⟩ hx' hx χ₂).mp (hres.mp (h' hx'))
    · intro h' hx'
      have hx : χ₁.Satisfies M x := (h₁ x).mp hx'
      let M' := M.restrict {v | χ₁'.Satisfies M v} ⟨x, hx'⟩
      have hres := (satisfies_biimp M' ⟨x, hx'⟩ χ₂' χ₂).mp (ih₂ M' ⟨x, hx'⟩)
      exact hres.mpr ((satisfies_restrict_congr h₁ ⟨x, hx'⟩ ⟨x, hx⟩ hx' hx χ₂).mpr (h' hx))

/-- Classical equivalence $(p \lor \neg p) \leftrightarrow (p \to p)$ is valid in
$\mathbf{PALKh\Pi}$. -/
theorem valid_ofPL_decided_biimp_imp_self (p : P) :
    ((ofPL ((PLTensorFormula.var p).or (PLTensorFormula.var p).neg)).biimp
      (ofPL ((PLTensorFormula.var p).imp (PLTensorFormula.var p)))).Valid.{u, w} := by
  intro M x
  simp only [ofPL_or, ofPL_var, ofPL_neg, ofPL_imp, satisfies_biimp, satisfies_or, satisfies_var,
    satisfies_neg, satisfies_imp]
  exact ⟨fun _ h ↦ h, fun _ ↦ Classical.em (x ∈ M.val p)⟩

/-- Failure of unrestricted replacement of equivalents inside $\mathsf{Kh}$:
$\mathsf{Kh}(p \lor \neg p) \leftrightarrow \mathsf{Kh}(p \to p)$ is not valid. -/
theorem not_valid_kh_decided_biimp_imp_self (p : P) :
    ¬ ((kh ((PLTensorFormula.var p).or (PLTensorFormula.var p).neg)).biimp
      (kh ((PLTensorFormula.var p).imp (PLTensorFormula.var p)))).Valid.{u, w} := by
  intro hval
  let M : EpistemicModel.{u, w} P :=
    { World := ULift.{w} Bool
      nonempty := ⟨ULift.up true⟩
      val := fun _ ↦ {b : ULift.{w} Bool | b.down = true} }
  have hbi := (satisfies_biimp M (ULift.up true) _ _).mp (hval M (ULift.up true))
  have himp :
      (kh ((PLTensorFormula.var p).imp (PLTensorFormula.var p))).Satisfies M (ULift.up true) :=
    ⟨id, fun _ _ h ↦ h⟩
  rcases hbi.mpr himp with ⟨r, hr⟩
  cases r with
  | inl u =>
    rcases hr (ULift.up false) with ⟨_, hf, _⟩ | ⟨_, _, heq⟩
    · exact Bool.false_ne_true hf
    · cases heq
  | inr f =>
    rcases hr (ULift.up true) with ⟨_, _, heq⟩ | ⟨g, hg, _⟩
    · cases heq
    · have hemp := (PLTensorFormula.mem_resolution_neg_iff M (ULift.up true) (.var p) g).mp hg
      have hmem : PUnit.unit ∈ (PLTensorFormula.var p).resolution M (ULift.up true) := rfl
      rw [hemp] at hmem
      exact hmem

end Semantics
end PALKhPiFormula
end Papers.arxiv_2203_13970
