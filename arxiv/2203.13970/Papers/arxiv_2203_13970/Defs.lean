module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyu Wang, Yanjing Wang, and Yunsong Wang, "An Epistemic Interpretation of Tensor Disjunction",
arXiv:2203.13970 (v1), https://arxiv.org/abs/2203.13970. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Logic.TeamSemantics.DependenceSyntax
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum

/-!
# Inquisitive Logic with Tensor Disjunction and BHK Resolution Semantics

Syntax and semantics of inquisitive logic with tensor disjunction $\mathbf{InqL}^\otimes$
(`PLTensorFormula`, `EpistemicModel`, `PLTensorFormula.Supports`, `PLTensorFormula.inqLTensor`),
bridge to propositional dependence team semantics (`DepFormula.TeamModels`, `inqBTensor`), and
BHK-style resolution spaces and resolutions in epistemic models (`PLTensorFormula.ResolutionSpace`,
`PLTensorFormula.resolution`, `PLTensorFormula.stateResolution`), proved in Lean with standard
axioms.

## Main declarations

- Epistemic models and states: `EpistemicModel`, `EpistemicModel.State`, `EpistemicModel.update`,
  `EpistemicModel.restrict`, `EpistemicModel.restrict_update`.
- Language $\mathbf{PL}^\otimes$ and support semantics: `PLTensorFormula`, `PLTensorFormula.neg`,
  `PLTensorFormula.top`, `PLTensorFormula.biimp`, `PLTensorFormula.decided`,
  `PLTensorFormula.propDepAtom`, `PLTensorFormula.varSet`, `PLTensorFormula.varList`,
  `PLTensorFormula.mapVar`, `PLTensorFormula.substSingle`, `PLTensorFormula.Supports`,
  `PLTensorFormula.Supports.anti`, `PLTensorFormula.Supports.empty`,
  `PLTensorFormula.supports_restrict_iff`, `PLTensorFormula.supports_update_of_notMem_varSet`,
  `PLTensorFormula.SupportValid`, `PLTensorFormula.SupportsEntails`, `PLTensorFormula.inqLTensor`.
- Bridge to propositional dependence logic and benchmark: `PLTensorFormula.teamEpistemicModel`,
  `PLTensorFormula.toDepFormula`, `PLTensorFormula.supports_teamEpistemicModel_iff`,
  `PLTensorFormula.supportValid_iff_forall_teamModels`,
  `PLTensorFormula.mem_inqLTensor_iff_toDepFormula_mem_inqBTensor`,
  `PLTensorFormula.exists_supports_propDepAtom_tensor_self_not_propDepAtom`.
- Resolution spaces and resolutions: `PLTensorFormula.ResolutionSpace`,
  `PLTensorFormula.instNonemptyResolutionSpace`, `PLTensorFormula.instFintypeResolutionSpace`,
  `PLTensorFormula.instDecidableEqResolutionSpace`, `PLTensorFormula.resolution`,
  `PLTensorFormula.stateResolution`, `PLTensorFormula.negResolution`,
  `PLTensorFormula.resolution_neg_eq_empty_or_singleton`,
  `PLTensorFormula.resolution_neg_eq_empty_iff`, `PLTensorFormula.valOnVars`,
  `PLTensorFormula.resolution_eq_of_valOnVars_eq`.

## Source correspondence

Corresponds to Section 2 and the resolution definitions of Section 3 of `arXiv:2203.13970v1`
(`arxivtensor.tex`, `\label{sec.def}` and `\label{sec.deldef}`):
- `\label{def.LPP}`: `PLTensorFormula`, `PLTensorFormula.neg`, `PLTensorFormula.top`,
  `PLTensorFormula.biimp`.
- `\label{def.model}`: `EpistemicModel`, `EpistemicModel.State`.
- `\label{support}`: `PLTensorFormula.Supports`, `PLTensorFormula.SupportValid`,
  `PLTensorFormula.SupportsEntails`.
- `\label{prop.downward}`: `PLTensorFormula.Supports.anti`, `PLTensorFormula.Supports.empty`.
- Definition 5 (`\InqL^{\tensor}`): `PLTensorFormula.inqLTensor`.
- `\label{def.rs}`: `PLTensorFormula.ResolutionSpace`,
  `PLTensorFormula.instNonemptyResolutionSpace`, `PLTensorFormula.instFintypeResolutionSpace`,
  `PLTensorFormula.instDecidableEqResolutionSpace`.
- `\label{def.resolution}`: `PLTensorFormula.resolution`, `PLTensorFormula.stateResolution`.
- `\label{prop.negation}`: `PLTensorFormula.negResolution`,
  `PLTensorFormula.resolution_neg_eq_empty_or_singleton`,
  `PLTensorFormula.resolution_neg_eq_empty_iff`.
- `\label{prop.rind}`: `PLTensorFormula.valOnVars`,
  `PLTensorFormula.resolution_eq_of_valOnVars_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2203_13970

universe u v w w'

/-! ### Epistemic Models and States -/

/-- An epistemic (inquisitive) model $\mathcal{M} = \langle W, V \rangle$ over propositional
atoms `P`, consisting of a non-empty type of possible worlds `World` and a valuation
`val : P → Set World`. -/
structure EpistemicModel (P : Type u) : Type (max u (w + 1)) where
  /-- Non-empty set of possible worlds $W_{\mathcal{M}}$. -/
  World : Type w
  /-- Standing non-emptiness of $W_{\mathcal{M}}$. -/
  [nonempty : Nonempty World]
  /-- Valuation $V_{\mathcal{M}} : \mathbf{P} \to \wp(W_{\mathcal{M}})$. -/
  val : P → Set World

instance EpistemicModel.instNonemptyWorld {P : Type u} (M : EpistemicModel.{u, w} P) :
    Nonempty M.World :=
  M.nonempty

namespace EpistemicModel
section Operations
variable {P : Type u}

/-- A state in an epistemic model `M` is a subset of its possible worlds. -/
abbrev State (M : EpistemicModel.{u, w} P) : Type w := Set M.World

/-- Reassign the valuation of atom `p` in `M` to `U : Set M.World`, leaving all other atoms
unchanged ($\mathcal{M}[p \mapsto U]$). -/
def update (M : EpistemicModel.{u, w} P) (p : P) (U : Set M.World) :
    EpistemicModel.{u, w} P where
  World := M.World
  nonempty := M.nonempty
  val q := {v : M.World | (q = p ∧ v ∈ U) ∨ (q ≠ p ∧ v ∈ M.val q)}

@[simp, grind =] lemma update_world (M : EpistemicModel.{u, w} P) (p : P) (U : Set M.World) :
    (M.update p U).World = M.World := rfl
lemma mem_update_val_iff (M : EpistemicModel.{u, w} P) (p q : P) (U : Set M.World)
    (v : M.World) : v ∈ (M.update p U).val q ↔ (q = p ∧ v ∈ U) ∨ (q ≠ p ∧ v ∈ M.val q) := Iff.rfl
@[simp, grind =] lemma update_val_self (M : EpistemicModel.{u, w} P) (p : P) (U : Set M.World) :
    (M.update p U).val p = U := by ext v; simp [update]
@[simp, grind =] lemma update_val_of_ne (M : EpistemicModel.{u, w} P) {p q : P}
    (U : Set M.World) (h : q ≠ p) : (M.update p U).val q = M.val q := by ext v; simp [update, h]

@[simp, grind =] theorem update_idem (M : EpistemicModel.{u, w} P) (p : P)
    (U₁ U₂ : Set M.World) : (M.update p U₁).update p U₂ = M.update p U₂ := by
  cases M; dsimp only [update]; congr 1; funext q; ext v; by_cases h : q = p <;> simp [h]

/-- Updates at distinct propositional atoms commute. -/
theorem update_comm (M : EpistemicModel.{u, w} P) {p q : P} (h : p ≠ q)
    (U₁ U₂ : Set M.World) : (M.update p U₁).update q U₂ = (M.update q U₂).update p U₁ := by
  cases M; dsimp only [update]; congr 1; funext r; ext v
  by_cases hrp : r = p
  · subst hrp; simp [h]
  · by_cases hrq : r = q
    · subst hrq; simp [Ne.symm h]
    · simp [hrp, hrq]

@[simp, grind =] theorem update_eq_self (M : EpistemicModel.{u, w} P) (p : P) :
    M.update p (M.val p) = M := by
  cases M; dsimp only [update]; congr 1; funext q; ext v; by_cases h : q = p <;> simp [h]

/-- Restriction $\mathcal{M}|_X$ of an epistemic model `M` to a non-empty set of worlds
`X : Set M.World`. -/
def restrict (M : EpistemicModel.{u, w} P) (X : Set M.World) (hX : X.Nonempty) :
    EpistemicModel.{u, w} P where
  World := {v : M.World // v ∈ X}
  nonempty := hX.to_subtype
  val p := {v | v.1 ∈ M.val p}

@[simp, grind =] lemma restrict_world (M : EpistemicModel.{u, w} P) (X : Set M.World)
    (hX : X.Nonempty) : (M.restrict X hX).World = {v : M.World // v ∈ X} := rfl
@[simp, grind =] lemma mem_restrict_val_iff (M : EpistemicModel.{u, w} P) (X : Set M.World)
    (hX : X.Nonempty) (p : P) (v : (M.restrict X hX).World) :
    v ∈ (M.restrict X hX).val p ↔ v.1 ∈ M.val p := Iff.rfl

/-- Restricting an updated model equals updating the restricted model by the restricted set. -/
theorem restrict_update (M : EpistemicModel.{u, w} P) (p : P) (U X : Set M.World)
    (hX : X.Nonempty) :
    (M.update p U).restrict X hX = (M.restrict X hX).update p {v | v.1 ∈ U} := rfl

end Operations
end EpistemicModel

/-! ### Language $\mathbf{PL}^\otimes$ and Support Semantics -/

/-- Formulas of propositional logic with tensor disjunction $\mathbf{PL}^\otimes$ over a type of
propositional atoms `P`. -/
inductive PLTensorFormula (P : Type u) : Type u where
  /-- Propositional atom `p : P`. -/
  | var (p : P) : PLTensorFormula P
  /-- Falsum constant $\bot$. -/
  | bot : PLTensorFormula P
  /-- Conjunction $\alpha \land \beta$. -/
  | and (α β : PLTensorFormula P) : PLTensorFormula P
  /-- Inquisitive disjunction $\alpha \lor \beta$. -/
  | or (α β : PLTensorFormula P) : PLTensorFormula P
  /-- Implication $\alpha \to \beta$. -/
  | imp (α β : PLTensorFormula P) : PLTensorFormula P
  /-- Tensor (split) disjunction $\alpha \otimes \beta$. -/
  | tensor (α β : PLTensorFormula P) : PLTensorFormula P
  deriving DecidableEq

namespace PLTensorFormula
section Syntax
variable {P : Type u} {Q : Type v}

/-- Syntactic negation $\neg \alpha := \alpha \to \bot$. -/
def neg (α : PLTensorFormula P) : PLTensorFormula P := α.imp .bot
lemma neg_def (α : PLTensorFormula P) : α.neg = α.imp .bot := rfl
/-- Syntactic verum $\top := \bot \to \bot$. -/
def top : PLTensorFormula P := (.bot : PLTensorFormula P).imp .bot
lemma top_def : (top : PLTensorFormula P) = (.bot : PLTensorFormula P).imp .bot := rfl
/-- Syntactic bi-implication $\alpha \leftrightarrow \beta := (\alpha \to \beta) \land
(\beta \to \alpha)$. -/
def biimp (α β : PLTensorFormula P) : PLTensorFormula P := (α.imp β).and (β.imp α)
lemma biimp_def (α β : PLTensorFormula P) : α.biimp β = (α.imp β).and (β.imp α) := rfl
/-- Polarized / decided atom $p \lor \neg p$. -/
def decided (p : P) : PLTensorFormula P := (var p).or (var p).neg
lemma decided_def (p : P) : decided p = (var p).or (var p).neg := rfl
/-- Binary propositional dependence atom $\mathrm{dep}(p, q) := (p \lor \neg p) \to
(q \lor \neg q)$. -/
def propDepAtom (p q : P) : PLTensorFormula P := (decided p).imp (decided q)
lemma propDepAtom_def (p q : P) : propDepAtom p q = (decided p).imp (decided q) := rfl

/-- Set of propositional atoms occurring in a $\mathbf{PL}^\otimes$-formula. -/
def varSet : PLTensorFormula P → Set P
  | var p => {p} | bot => ∅
  | and α β | or α β | imp α β | tensor α β => α.varSet ∪ β.varSet
@[simp, grind =] lemma varSet_var (p : P) : (var p).varSet = {p} := rfl
@[simp, grind =] lemma varSet_bot : (bot : PLTensorFormula P).varSet = ∅ := rfl
@[simp, grind =] lemma varSet_and (α β : PLTensorFormula P) :
    (α.and β).varSet = α.varSet ∪ β.varSet := rfl
@[simp, grind =] lemma varSet_or (α β : PLTensorFormula P) :
    (α.or β).varSet = α.varSet ∪ β.varSet := rfl
@[simp, grind =] lemma varSet_imp (α β : PLTensorFormula P) :
    (α.imp β).varSet = α.varSet ∪ β.varSet := rfl
@[simp, grind =] lemma varSet_tensor (α β : PLTensorFormula P) :
    (α.tensor β).varSet = α.varSet ∪ β.varSet := rfl
@[simp, grind =] lemma varSet_neg (α : PLTensorFormula P) : α.neg.varSet = α.varSet := by
  simp [neg_def]
@[simp, grind =] lemma varSet_top : (top : PLTensorFormula P).varSet = ∅ := by simp [top_def]
@[simp, grind =] lemma varSet_biimp (α β : PLTensorFormula P) :
    (α.biimp β).varSet = α.varSet ∪ β.varSet := by simp [biimp_def, Set.union_comm]
@[simp, grind =] lemma varSet_decided (p : P) : (decided p).varSet = {p} := by simp [decided_def]
@[simp, grind =] lemma varSet_propDepAtom (p q : P) : (propDepAtom p q).varSet = {p, q} := by
  ext r; simp [propDepAtom_def]; tauto

/-- Ordered list of propositional atom occurrences in a $\mathbf{PL}^\otimes$-formula. -/
def varList : PLTensorFormula P → List P
  | var p => [p] | bot => []
  | and α β | or α β | imp α β | tensor α β => α.varList ++ β.varList
@[simp, grind =] lemma varList_var (p : P) : (var p).varList = [p] := rfl
@[simp, grind =] lemma varList_bot : (bot : PLTensorFormula P).varList = [] := rfl
@[simp, grind =] lemma varList_and (α β : PLTensorFormula P) :
    (α.and β).varList = α.varList ++ β.varList := rfl
@[simp, grind =] lemma varList_or (α β : PLTensorFormula P) :
    (α.or β).varList = α.varList ++ β.varList := rfl
@[simp, grind =] lemma varList_imp (α β : PLTensorFormula P) :
    (α.imp β).varList = α.varList ++ β.varList := rfl
@[simp, grind =] lemma varList_tensor (α β : PLTensorFormula P) :
    (α.tensor β).varList = α.varList ++ β.varList := rfl
@[simp, grind =] lemma varList_neg (α : PLTensorFormula P) : α.neg.varList = α.varList := by
  simp [neg_def]
@[simp, grind =] lemma varList_top : (top : PLTensorFormula P).varList = [] := by simp [top_def]

/-- Membership in `varList` coincides with membership in `varSet`. -/
theorem mem_varList_iff {α : PLTensorFormula P} {p : P} : p ∈ α.varList ↔ p ∈ α.varSet := by
  induction α <;> simp [*]

/-- Functorial atom renaming on $\mathbf{PL}^\otimes$-formulas. -/
def mapVar (f : P → Q) : PLTensorFormula P → PLTensorFormula Q
  | var p => var (f p) | bot => bot
  | and α β => (α.mapVar f).and (β.mapVar f) | or α β => (α.mapVar f).or (β.mapVar f)
  | imp α β => (α.mapVar f).imp (β.mapVar f) | tensor α β => (α.mapVar f).tensor (β.mapVar f)
@[simp, grind =] lemma mapVar_var (f : P → Q) (p : P) : (var p).mapVar f = var (f p) := rfl
@[simp, grind =] lemma mapVar_bot (f : P → Q) : (bot : PLTensorFormula P).mapVar f = bot := rfl
@[simp, grind =] lemma mapVar_and (f : P → Q) (α β : PLTensorFormula P) :
    (α.and β).mapVar f = (α.mapVar f).and (β.mapVar f) := rfl
@[simp, grind =] lemma mapVar_or (f : P → Q) (α β : PLTensorFormula P) :
    (α.or β).mapVar f = (α.mapVar f).or (β.mapVar f) := rfl
@[simp, grind =] lemma mapVar_imp (f : P → Q) (α β : PLTensorFormula P) :
    (α.imp β).mapVar f = (α.mapVar f).imp (β.mapVar f) := rfl
@[simp, grind =] lemma mapVar_tensor (f : P → Q) (α β : PLTensorFormula P) :
    (α.tensor β).mapVar f = (α.mapVar f).tensor (β.mapVar f) := rfl
@[simp, grind =] lemma mapVar_neg (f : P → Q) (α : PLTensorFormula P) :
    α.neg.mapVar f = (α.mapVar f).neg := rfl
@[simp, grind =] lemma mapVar_top (f : P → Q) : (top : PLTensorFormula P).mapVar f = top := rfl
@[simp, grind =] lemma mapVar_biimp (f : P → Q) (α β : PLTensorFormula P) :
    (α.biimp β).mapVar f = (α.mapVar f).biimp (β.mapVar f) := rfl
@[simp] theorem mapVar_id (α : PLTensorFormula P) : α.mapVar id = α := by induction α <;> simp [*]
theorem mapVar_comp {R : Type*} (g : Q → R) (f : P → Q) (α : PLTensorFormula P) :
    (α.mapVar f).mapVar g = α.mapVar (g ∘ f) := by induction α <;> simp [*]
@[simp] theorem varSet_mapVar (f : P → Q) (α : PLTensorFormula P) :
    (α.mapVar f).varSet = f '' α.varSet := by induction α <;> simp [Set.image_union, *]

/-- Single-atom substitution replacing every occurrence of `p` by `ψ` in a
$\mathbf{PL}^\otimes$-formula. -/
noncomputable def substSingle (p : P) (ψ : PLTensorFormula P) :
    PLTensorFormula P → PLTensorFormula P
  | var q => @ite _ (q = p) (Classical.propDecidable _) ψ (var q)
  | bot => bot
  | and α β => (substSingle p ψ α).and (substSingle p ψ β)
  | or α β => (substSingle p ψ α).or (substSingle p ψ β)
  | imp α β => (substSingle p ψ α).imp (substSingle p ψ β)
  | tensor α β => (substSingle p ψ α).tensor (substSingle p ψ β)
@[simp, grind =] lemma substSingle_var_self (p : P) (ψ : PLTensorFormula P) :
    substSingle p ψ (var p) = ψ := by simp [substSingle]
@[simp, grind =] lemma substSingle_var_of_ne {p q : P} (h : q ≠ p) (ψ : PLTensorFormula P) :
    substSingle p ψ (var q) = var q := by simp [substSingle, h]
@[simp, grind =] lemma substSingle_bot (p : P) (ψ : PLTensorFormula P) :
    substSingle p ψ bot = bot := rfl
@[simp, grind =] lemma substSingle_and (p : P) (ψ α β : PLTensorFormula P) :
    substSingle p ψ (α.and β) = (substSingle p ψ α).and (substSingle p ψ β) := rfl
@[simp, grind =] lemma substSingle_or (p : P) (ψ α β : PLTensorFormula P) :
    substSingle p ψ (α.or β) = (substSingle p ψ α).or (substSingle p ψ β) := rfl
@[simp, grind =] lemma substSingle_imp (p : P) (ψ α β : PLTensorFormula P) :
    substSingle p ψ (α.imp β) = (substSingle p ψ α).imp (substSingle p ψ β) := rfl
@[simp, grind =] lemma substSingle_tensor (p : P) (ψ α β : PLTensorFormula P) :
    substSingle p ψ (α.tensor β) = (substSingle p ψ α).tensor (substSingle p ψ β) := rfl
@[simp, grind =] lemma substSingle_neg (p : P) (ψ α : PLTensorFormula P) :
    substSingle p ψ α.neg = (substSingle p ψ α).neg := rfl
@[simp, grind =] lemma substSingle_top (p : P) (ψ : PLTensorFormula P) :
    substSingle p ψ top = top := rfl
@[simp, grind =] lemma substSingle_biimp (p : P) (ψ α β : PLTensorFormula P) :
    substSingle p ψ (α.biimp β) = (substSingle p ψ α).biimp (substSingle p ψ β) := rfl

/-- Substituting for an atom not occurring in `α` leaves `α` unchanged. -/
theorem substSingle_of_notMem_varSet {p : P} {ψ α : PLTensorFormula P} (hp : p ∉ α.varSet) :
    substSingle p ψ α = α := by
  induction α with
  | var q => exact substSingle_var_of_ne (fun h ↦ hp (by simp [h])) ψ
  | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ =>
    simp only [varSet, Set.mem_union, not_or] at hp
    simp [ih₁ hp.1, ih₂ hp.2]

end Syntax

section SupportSemantics
variable {P : Type u}

/-- Support semantics $\mathcal{M}, s \Vdash \alpha$ of $\mathbf{PL}^\otimes$ over a state
`s : Set M.World` in an epistemic model `M`. -/
def Supports (M : EpistemicModel.{u, w} P) (s : Set M.World) : PLTensorFormula P → Prop
  | var p => ∀ x ∈ s, x ∈ M.val p
  | bot => s = ∅
  | and α β => α.Supports M s ∧ β.Supports M s
  | or α β => α.Supports M s ∨ β.Supports M s
  | imp α β => ∀ t ⊆ s, α.Supports M t → β.Supports M t
  | tensor α β => ∃ t ⊆ s, ∃ t' ⊆ s, α.Supports M t ∧ β.Supports M t' ∧ t ∪ t' = s

@[simp, grind =] lemma supports_var (M : EpistemicModel.{u, w} P) (s : Set M.World) (p : P) :
    (var p).Supports M s ↔ ∀ x ∈ s, x ∈ M.val p := Iff.rfl
@[simp, grind =] lemma supports_bot (M : EpistemicModel.{u, w} P) (s : Set M.World) :
    (bot : PLTensorFormula P).Supports M s ↔ s = ∅ := Iff.rfl
@[simp, grind =] lemma supports_and (M : EpistemicModel.{u, w} P) (s : Set M.World)
    (α β : PLTensorFormula P) : (α.and β).Supports M s ↔ α.Supports M s ∧ β.Supports M s := Iff.rfl
@[simp, grind =] lemma supports_or (M : EpistemicModel.{u, w} P) (s : Set M.World)
    (α β : PLTensorFormula P) : (α.or β).Supports M s ↔ α.Supports M s ∨ β.Supports M s := Iff.rfl
@[simp, grind =] lemma supports_imp (M : EpistemicModel.{u, w} P) (s : Set M.World)
    (α β : PLTensorFormula P) :
    (α.imp β).Supports M s ↔ ∀ t ⊆ s, α.Supports M t → β.Supports M t := Iff.rfl
@[simp, grind =] lemma supports_tensor (M : EpistemicModel.{u, w} P) (s : Set M.World)
    (α β : PLTensorFormula P) :
    (α.tensor β).Supports M s ↔
      ∃ t ⊆ s, ∃ t' ⊆ s, α.Supports M t ∧ β.Supports M t' ∧ t ∪ t' = s := Iff.rfl
@[simp, grind =] lemma supports_top (M : EpistemicModel.{u, w} P) (s : Set M.World) :
    (top : PLTensorFormula P).Supports M s ↔ True := by simp [top_def]
@[simp, grind =] lemma supports_neg (M : EpistemicModel.{u, w} P) (s : Set M.World)
    (α : PLTensorFormula P) : α.neg.Supports M s ↔ ∀ t ⊆ s, α.Supports M t → t = ∅ := Iff.rfl
@[simp, grind =] lemma supports_biimp (M : EpistemicModel.{u, w} P) (s : Set M.World)
    (α β : PLTensorFormula P) :
    (α.biimp β).Supports M s ↔ ∀ t ⊆ s, (α.Supports M t ↔ β.Supports M t) := by
  rw [biimp_def, supports_and, supports_imp, supports_imp]
  exact ⟨fun ⟨h₁, h₂⟩ t ht ↦ ⟨h₁ t ht, h₂ t ht⟩,
    fun h ↦ ⟨fun t ht ↦ (h t ht).mp, fun t ht ↦ (h t ht).mpr⟩⟩

/-- Equivalent union formulation of tensor support without redundant subset witnesses. -/
theorem supports_tensor_iff_union (M : EpistemicModel.{u, w} P) (s : Set M.World)
    (α β : PLTensorFormula P) :
    (α.tensor β).Supports M s ↔ ∃ t t', t ∪ t' = s ∧ α.Supports M t ∧ β.Supports M t' := by
  rw [supports_tensor]
  exact ⟨fun ⟨t, _, t', _, ht, ht', hu⟩ ↦ ⟨t, t', hu, ht, ht'⟩,
    fun ⟨t, t', hu, ht, ht'⟩ ↦
      ⟨t, hu ▸ Set.subset_union_left, t', hu ▸ Set.subset_union_right, ht, ht', hu⟩⟩

/-- Downward closure of support semantics: if `M, s ⊩ α` and `t ⊆ s`, then `M, t ⊩ α`. -/
theorem Supports.anti {M : EpistemicModel.{u, w} P} {s t : Set M.World}
    {α : PLTensorFormula P} (h : α.Supports M s) (hts : t ⊆ s) : α.Supports M t := by
  induction α generalizing s t with
  | var _ => exact fun x hx ↦ h x (hts hx)
  | bot => exact Set.subset_empty_iff.mp (h ▸ hts)
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1 hts, ih₂ h.2 hts⟩
  | or _ _ ih₁ ih₂ => exact h.elim (fun h₁ ↦ Or.inl (ih₁ h₁ hts)) (fun h₂ ↦ Or.inr (ih₂ h₂ hts))
  | imp _ _ _ _ => exact fun u hut hu ↦ h u (hut.trans hts) hu
  | tensor _ _ ih₁ ih₂ =>
    rcases h with ⟨u, _, v, _, hu, hv, rfl⟩
    refine ⟨t ∩ u, Set.inter_subset_left, t ∩ v, Set.inter_subset_left,
      ih₁ hu Set.inter_subset_right, ih₂ hv Set.inter_subset_right, ?_⟩
    rw [← Set.inter_union_distrib_left, Set.inter_eq_left.mpr hts]

/-- Empty-state property: the empty state supports every $\mathbf{PL}^\otimes$-formula. -/
@[simp] theorem Supports.empty (M : EpistemicModel.{u, w} P) (α : PLTensorFormula P) :
    α.Supports M ∅ := by
  induction α with
  | var _ => simp
  | bot => rfl
  | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | or _ _ ih₁ _ => exact Or.inl ih₁
  | imp _ _ _ ih₂ => exact fun _ ht _ ↦ (Set.subset_empty_iff.mp ht).symm ▸ ih₂
  | tensor _ _ ih₁ ih₂ =>
    exact ⟨∅, Set.Subset.rfl, ∅, Set.Subset.rfl, ih₁, ih₂, Set.empty_union ∅⟩

/-- Locality of support semantics under model restriction to a non-empty superset `X ⊇ s`. -/
theorem supports_restrict_iff (M : EpistemicModel.{u, w} P) {X s : Set M.World}
    (hX : X.Nonempty) (hsX : s ⊆ X) (α : PLTensorFormula P) :
    α.Supports (M.restrict X hX) {x | x.1 ∈ s} ↔ α.Supports M s := by
  have hpre : ∀ u : Set (M.restrict X hX).World,
      ({x : (M.restrict X hX).World | x.1 ∈ Subtype.val '' u} :
        Set (M.restrict X hX).World) = u := fun u ↦ by
    ext x
    exact Subtype.val_injective.mem_set_image
  induction α generalizing s with
  | var p => exact ⟨fun h y hy ↦ h ⟨y, hsX hy⟩ hy, fun h x hx ↦ h x.1 hx⟩
  | bot =>
    simp only [supports_bot, Set.eq_empty_iff_forall_notMem, Set.mem_ofPred_eq]
    exact ⟨fun h y hy ↦ h ⟨y, hsX hy⟩ hy, fun h x hx ↦ h x.1 hx⟩
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ hsX) (ih₂ hsX)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ hsX) (ih₂ hsX)
  | imp α β ih₁ ih₂ =>
    rw [supports_imp, supports_imp]
    refine ⟨fun h t hts ht ↦ ?_, fun h u hus hu ↦ ?_⟩
    · have htX : t ⊆ X := hts.trans hsX
      exact (ih₂ htX).mp (h {x | x.1 ∈ t} (fun x hx ↦ hts hx) ((ih₁ htX).mpr ht))
    · have huX : Subtype.val '' u ⊆ X := fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2
      rw [← hpre u] at hu ⊢
      exact (ih₂ huX).mpr (h (Subtype.val '' u) (fun _ ⟨x, hxu, hx⟩ ↦ hx ▸ hus hxu)
        ((ih₁ huX).mp hu))
  | tensor α β ih₁ ih₂ =>
    rw [supports_tensor_iff_union, supports_tensor_iff_union]
    refine ⟨fun ⟨u, v, huv, hu, hv⟩ ↦ ?_, fun ⟨t, t', htt', ht, ht'⟩ ↦ ?_⟩
    · have huX : Subtype.val '' u ⊆ X := fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2
      have hvX : Subtype.val '' v ⊆ X := fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2
      refine ⟨Subtype.val '' u, Subtype.val '' v, ?_,
        (ih₁ huX).mp ((hpre u).symm ▸ hu), (ih₂ hvX).mp ((hpre v).symm ▸ hv)⟩
      ext y
      constructor
      · rintro (⟨x, hxu, rfl⟩ | ⟨x, hxv, rfl⟩)
        · exact (Set.ext_iff.mp huv x).mp (Or.inl hxu)
        · exact (Set.ext_iff.mp huv x).mp (Or.inr hxv)
      · intro hy
        have hmem : (⟨y, hsX hy⟩ : (M.restrict X hX).World) ∈ u ∪ v :=
          (Set.ext_iff.mp huv ⟨y, hsX hy⟩).mpr hy
        exact hmem.elim (fun hxu ↦ Or.inl ⟨⟨y, hsX hy⟩, hxu, rfl⟩)
          (fun hxv ↦ Or.inr ⟨⟨y, hsX hy⟩, hxv, rfl⟩)
    · have htX : t ⊆ X := (htt' ▸ Set.subset_union_left).trans hsX
      have ht'X : t' ⊆ X := (htt' ▸ Set.subset_union_right).trans hsX
      refine ⟨{x | x.1 ∈ t}, {x | x.1 ∈ t'}, ?_, (ih₁ htX).mpr ht, (ih₂ ht'X).mpr ht'⟩
      ext x
      change x.1 ∈ t ∨ x.1 ∈ t' ↔ x.1 ∈ s
      rw [← htt']
      rfl

/-- Support of `α` on `M.restrict X hX` at `Set.univ` coincides with support of `α` on `M`
at `X`. -/
theorem supports_restrict_univ_iff (M : EpistemicModel.{u, w} P) {X : Set M.World}
    (hX : X.Nonempty) (α : PLTensorFormula P) :
    α.Supports (M.restrict X hX) Set.univ ↔ α.Supports M X := by
  have huniv : ({x : (M.restrict X hX).World | x.1 ∈ X} :
      Set (M.restrict X hX).World) = Set.univ := by ext x; simp
  rw [← huniv, supports_restrict_iff M hX Set.Subset.rfl]

/-- Updating an atom not occurring in `α` preserves support semantics. -/
theorem supports_update_of_notMem_varSet {M : EpistemicModel.{u, w} P} {p : P}
    {U s : Set M.World} {α : PLTensorFormula P} (hp : p ∉ α.varSet) :
    α.Supports (M.update p U) s ↔ α.Supports M s := by
  induction α generalizing s with
  | var q =>
    have hqp : q ≠ p := fun h ↦ hp (by simp [h])
    change (∀ x ∈ s, x ∈ (M.update p U).val q) ↔ (∀ x ∈ s, x ∈ M.val q)
    rw [EpistemicModel.update_val_of_ne M U hqp]; rfl
  | bot => rfl
  | and _ _ ih₁ ih₂ =>
    simp only [varSet_and, Set.mem_union, not_or] at hp
    exact and_congr (ih₁ hp.1) (ih₂ hp.2)
  | or _ _ ih₁ ih₂ =>
    simp only [varSet_or, Set.mem_union, not_or] at hp
    exact or_congr (ih₁ hp.1) (ih₂ hp.2)
  | imp _ _ ih₁ ih₂ =>
    simp only [varSet_imp, Set.mem_union, not_or] at hp
    change (∀ t ⊆ s, _) ↔ (∀ t ⊆ s, _)
    exact forall_congr' fun t ↦ forall_congr' fun _ ↦ imp_congr (ih₁ hp.1) (ih₂ hp.2)
  | tensor _ _ ih₁ ih₂ =>
    simp only [varSet_tensor, Set.mem_union, not_or] at hp
    change (∃ t ⊆ s, ∃ t' ⊆ s, _) ↔ (∃ t ⊆ s, ∃ t' ⊆ s, _)
    exact exists_congr fun t ↦ and_congr_right fun _ ↦ exists_congr fun t' ↦
      and_congr_right fun _ ↦ and_congr (ih₁ hp.1) (and_congr_left fun _ ↦ ih₂ hp.2)

/-- Support validity of a $\mathbf{PL}^\otimes$-formula across all epistemic models of world
universe `w` and all states. -/
def SupportValid {P : Type u} (α : PLTensorFormula P) : Prop :=
  ∀ (M : EpistemicModel.{u, w} P) (s : Set M.World), α.Supports M s
lemma supportValid_def {P : Type u} (α : PLTensorFormula P) :
    α.SupportValid.{u, w} = ∀ (M : EpistemicModel.{u, w} P) (s : Set M.World), α.Supports M s :=
  rfl

/-- Support entailment $\Gamma \Vdash \alpha$ across all epistemic models of world universe `w`
and all states. -/
def SupportsEntails {P : Type u} (Γ : Set (PLTensorFormula P))
    (α : PLTensorFormula P) : Prop :=
  ∀ (M : EpistemicModel.{u, w} P) (s : Set M.World),
    (∀ γ ∈ Γ, γ.Supports M s) → α.Supports M s
lemma supportsEntails_def {P : Type u} (Γ : Set (PLTensorFormula P)) (α : PLTensorFormula P) :
    SupportsEntails.{u, w} Γ α =
      ∀ (M : EpistemicModel.{u, w} P) (s : Set M.World),
        (∀ γ ∈ Γ, γ.Supports M s) → α.Supports M s := rfl

/-- Inquisitive logic with tensor disjunction $\mathbf{InqL}^\otimes$: the set of support-valid
$\mathbf{PL}^\otimes$-formulas. -/
def inqLTensor (P : Type u) : Set (PLTensorFormula P) := {α | α.SupportValid.{u, w}}
lemma inqLTensor_def (P : Type u) : inqLTensor.{u, w} P = {α | α.SupportValid.{u, w}} := rfl
@[simp, grind =] lemma mem_inqLTensor_iff {P : Type u} {α : PLTensorFormula P} :
    α ∈ inqLTensor.{u, w} P ↔ α.SupportValid.{u, w} := Iff.rfl

end SupportSemantics

/-! ### Bridge to Propositional Dependence Team Semantics and Benchmark -/

section TeamBridge
variable {P : Type u}

/-- Canonical epistemic model whose worlds are all classical propositional assignments
`P → Bool`. -/
def teamEpistemicModel (P : Type u) : EpistemicModel.{u, u} P where
  World := PropAssignment P
  nonempty := ⟨fun _ ↦ false⟩
  val p := {w : PropAssignment P | w p = true}

@[simp, grind =] lemma teamEpistemicModel_world (P : Type u) :
    (teamEpistemicModel P).World = PropAssignment P := rfl
@[simp, grind =] lemma mem_teamEpistemicModel_val_iff (p : P) (w : PropAssignment P) :
    w ∈ (teamEpistemicModel P).val p ↔ w p = true := Iff.rfl

/-- Syntactic translation from `PLTensorFormula P` to `DepFormula P`. -/
def toDepFormula : PLTensorFormula P → DepFormula P
  | var p => .var p | bot => .bot
  | and α β => α.toDepFormula.and β.toDepFormula | or α β => α.toDepFormula.or β.toDepFormula
  | imp α β => α.toDepFormula.imp β.toDepFormula
  | tensor α β => α.toDepFormula.tensor β.toDepFormula
@[simp, grind =] lemma toDepFormula_var (p : P) : (var p).toDepFormula = .var p := rfl
@[simp, grind =] lemma toDepFormula_bot : (bot : PLTensorFormula P).toDepFormula = .bot := rfl
@[simp, grind =] lemma toDepFormula_and (α β : PLTensorFormula P) :
    (α.and β).toDepFormula = α.toDepFormula.and β.toDepFormula := rfl
@[simp, grind =] lemma toDepFormula_or (α β : PLTensorFormula P) :
    (α.or β).toDepFormula = α.toDepFormula.or β.toDepFormula := rfl
@[simp, grind =] lemma toDepFormula_imp (α β : PLTensorFormula P) :
    (α.imp β).toDepFormula = α.toDepFormula.imp β.toDepFormula := rfl
@[simp, grind =] lemma toDepFormula_tensor (α β : PLTensorFormula P) :
    (α.tensor β).toDepFormula = α.toDepFormula.tensor β.toDepFormula := rfl
@[simp, grind =] lemma toDepFormula_neg (α : PLTensorFormula P) :
    α.neg.toDepFormula = α.toDepFormula.neg := rfl

/-- Support semantics in `teamEpistemicModel P` coincides with propositional dependence team
semantics `DepFormula.TeamModels`. -/
theorem supports_teamEpistemicModel_iff (t : PropTeam P) (α : PLTensorFormula P) :
    α.Supports (teamEpistemicModel P) t ↔ α.toDepFormula.TeamModels t := by
  induction α generalizing t with
  | var _ | bot => rfl
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ t) (ih₂ t)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ t) (ih₂ t)
  | imp _ _ ih₁ ih₂ =>
    change (∀ u ⊆ t, _) ↔ (∀ u ⊆ t, _)
    exact forall_congr' fun u ↦ forall_congr' fun _ ↦ imp_congr (ih₁ u) (ih₂ u)
  | tensor α β ih₁ ih₂ =>
    rw [toDepFormula_tensor, DepFormula.teamModels_tensor_iff_exists_subset]
    change (∃ u ⊆ t, ∃ v ⊆ t, _) ↔ (∃ u ⊆ t, ∃ v ⊆ t, _)
    exact exists_congr fun u ↦ and_congr_right fun _ ↦ exists_congr fun v ↦
      and_congr_right fun _ ↦
        ⟨fun ⟨hu, hv, huv⟩ ↦ ⟨huv, (ih₁ u).mp hu, (ih₂ v).mp hv⟩,
          fun ⟨huv, hu, hv⟩ ↦ ⟨(ih₁ u).mpr hu, (ih₂ v).mpr hv, huv⟩⟩

/-- Support semantics in an arbitrary epistemic model `M` at state `s` reduces to
`DepFormula.TeamModels` on the image of `s` under the valuation map `x ↦ (p ↦ x ∈ M.val p)`. -/
theorem supports_iff_teamModels_image_val (M : EpistemicModel.{u, w} P) (s : Set M.World)
    (α : PLTensorFormula P) :
    α.Supports M s ↔
      α.toDepFormula.TeamModels
        ((fun (x : M.World) (p : P) ↦ @decide (x ∈ M.val p) (Classical.propDecidable _)) '' s) := by
  let π : M.World → PropAssignment P :=
    fun x p ↦ @decide (x ∈ M.val p) (Classical.propDecidable _)
  induction α generalizing s with
  | var p =>
    simp only [supports_var, toDepFormula_var, DepFormula.teamModels_var, Set.mem_image,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact forall_congr' fun x ↦ imp_congr_right fun _ ↦
      (@decide_eq_true_iff (x ∈ M.val p) (Classical.propDecidable _)).symm
  | bot => simp [Set.image_eq_empty]
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ s) (ih₂ s)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ s) (ih₂ s)
  | imp α β ih₁ ih₂ =>
    simp only [supports_imp, toDepFormula_imp, DepFormula.teamModels_imp, ih₁, ih₂]
    refine ⟨fun h u hu hα ↦ ?_, fun h t ht hα ↦ h (π '' t) (Set.image_mono ht) hα⟩
    have himg : π '' (s ∩ π ⁻¹' u) = u := by
      rw [Set.image_inter_preimage, Set.inter_eq_right.mpr hu]
    rw [← himg] at hα ⊢; exact h (s ∩ π ⁻¹' u) Set.inter_subset_left hα
  | tensor α β ih₁ ih₂ =>
    simp only [supports_tensor_iff_union, toDepFormula_tensor, DepFormula.teamModels_tensor,
      ih₁, ih₂]
    refine ⟨fun ⟨t, t', htt', ht, ht'⟩ ↦
        ⟨π '' t, π '' t', by rw [← Set.image_union, htt'], ht, ht'⟩,
      fun ⟨u, v, huv, hu, hv⟩ ↦ ?_⟩
    have huimg : π '' (s ∩ π ⁻¹' u) = u := by
      rw [Set.image_inter_preimage, Set.inter_eq_right.mpr (huv ▸ Set.subset_union_left)]
    have hvimg : π '' (s ∩ π ⁻¹' v) = v := by
      rw [Set.image_inter_preimage, Set.inter_eq_right.mpr (huv ▸ Set.subset_union_right)]
    refine ⟨s ∩ π ⁻¹' u, s ∩ π ⁻¹' v, Set.Subset.antisymm
      (Set.union_subset Set.inter_subset_left Set.inter_subset_left) fun x hxs ↦
        (huv.symm ▸ Set.mem_image_of_mem π hxs : π x ∈ u ∪ v).elim
          (fun h1 ↦ Or.inl ⟨hxs, h1⟩) (fun h2 ↦ Or.inr ⟨hxs, h2⟩),
      huimg.symm ▸ hu, hvimg.symm ▸ hv⟩

/-- Team validity of `α.toDepFormula` implies support validity of `α` in every world universe. -/
theorem supportValid_of_forall_teamModels {α : PLTensorFormula P}
    (h : ∀ t : PropTeam P, α.toDepFormula.TeamModels t) : α.SupportValid.{u, w} :=
  fun M s ↦ (supports_iff_teamModels_image_val M s α).mpr (h _)

/-- Support validity at world universe `u` is equivalent to propositional dependence team
validity across all teams `t : PropTeam P`. -/
theorem supportValid_iff_forall_teamModels (α : PLTensorFormula P) :
    α.SupportValid.{u, u} ↔ ∀ t : PropTeam P, α.toDepFormula.TeamModels t :=
  ⟨fun h t ↦ (supports_teamEpistemicModel_iff t α).mp (h (teamEpistemicModel P) t),
    supportValid_of_forall_teamModels⟩

/-- Over `ℕ`, membership in `inqLTensor.{0, 0} ℕ` coincides with membership of `toDepFormula` in
`inqBTensor`. -/
theorem mem_inqLTensor_iff_toDepFormula_mem_inqBTensor (α : PLTensorFormula ℕ) :
    α ∈ inqLTensor.{0, 0} ℕ ↔ α.toDepFormula ∈ inqBTensor :=
  supportValid_iff_forall_teamModels α

/-- Non-idempotence of tensor on propositional dependence atoms: for distinct atoms `p ≠ q`,
there exist a model `M` and state `s` supporting `dep(p, q) ⊗ dep(p, q)` but not `dep(p, q)`. -/
theorem exists_supports_propDepAtom_tensor_self_not_propDepAtom {p q : P} (hpq : p ≠ q) :
    ∃ (M : EpistemicModel.{u, w} P) (s : Set M.World),
      ((propDepAtom p q).tensor (propDepAtom p q)).Supports M s ∧
      ¬ (propDepAtom p q).Supports M s := by
  let M : EpistemicModel.{u, w} P :=
    { World := ULift.{w} Bool
      nonempty := ⟨ULift.up true⟩
      val := fun r ↦ {b : ULift.{w} Bool | r = p ∨ (r = q ∧ b.down = true)} }
  refine ⟨M, Set.univ, ?_, ?_⟩
  · have hsing : ∀ b : ULift.{w} Bool, (propDepAtom p q).Supports M {b} := by
      intro b t ht _
      rcases Set.subset_singleton_iff_eq.mp ht with rfl | rfl
      · exact Supports.empty M (decided q)
      · rw [decided_def, supports_or]
        cases hb : b.down
        · right
          intro u hu huq
          rcases Set.subset_singleton_iff_eq.mp hu with rfl | rfl
          · rfl
          · rcases huq b rfl with hqp | ⟨_, hbt⟩
            · exact absurd hqp.symm hpq
            · exact absurd (hb.symm.trans hbt) Bool.false_ne_true
        · left
          intro x hx; rcases Set.mem_singleton_iff.mp hx with rfl; exact Or.inr ⟨rfl, hb⟩
    refine ⟨{ULift.up true}, Set.subset_univ _, {ULift.up false}, Set.subset_univ _,
      hsing (ULift.up true), hsing (ULift.up false), ?_⟩
    ext ⟨b⟩; cases b <;> simp
  · intro h
    have hdp : (decided p).Supports M Set.univ := Or.inl fun _ _ ↦ Or.inl rfl
    rcases h Set.univ Set.Subset.rfl hdp with hq | hnq
    · rcases hq (ULift.up false) trivial with hqp | ⟨_, hft⟩
      · exact hpq hqp.symm
      · exact Bool.false_ne_true hft
    · exact Set.singleton_ne_empty (ULift.up true)
        (hnq {ULift.up true} (Set.subset_univ _) fun x hx ↦ by
          rcases Set.mem_singleton_iff.mp hx with rfl; exact Or.inr ⟨rfl, rfl⟩)

end TeamBridge

/-! ### Resolution Spaces and Resolutions in Epistemic Models -/

section Resolutions
variable {P : Type u}

/-- BHK-style resolution space $\mathcal{S}(\alpha)$ assigning each $\mathbf{PL}^\otimes$-formula
its finite non-empty type of potential resolutions. -/
def ResolutionSpace : PLTensorFormula P → Type u
  | var _ => PUnit.{u + 1}
  | bot => PUnit.{u + 1}
  | or α β => α.ResolutionSpace ⊕ β.ResolutionSpace
  | and α β => α.ResolutionSpace × β.ResolutionSpace
  | imp α β => α.ResolutionSpace → β.ResolutionSpace
  | tensor α β => α.ResolutionSpace × β.ResolutionSpace

/-- Canonical witness element in `α.ResolutionSpace`. -/
def defaultResolution : (α : PLTensorFormula P) → α.ResolutionSpace
  | var _ | bot => PUnit.unit
  | or α _ => Sum.inl α.defaultResolution
  | and α β | tensor α β => (α.defaultResolution, β.defaultResolution)
  | imp _ β => fun _ ↦ β.defaultResolution

/-- Every resolution space `α.ResolutionSpace` is non-empty. -/
instance instNonemptyResolutionSpace (α : PLTensorFormula P) : Nonempty α.ResolutionSpace :=
  ⟨α.defaultResolution⟩

/-- Joint construction of `Fintype` and `DecidableEq` instances on `α.ResolutionSpace`. -/
def resolutionSpaceFintypeDecEq :
    (α : PLTensorFormula P) → Fintype α.ResolutionSpace × DecidableEq α.ResolutionSpace
  | var _ | bot => (PUnit.fintype, inferInstanceAs (DecidableEq PUnit.{u + 1}))
  | or α β =>
    have : Fintype α.ResolutionSpace := (resolutionSpaceFintypeDecEq α).1
    have : Fintype β.ResolutionSpace := (resolutionSpaceFintypeDecEq β).1
    have : DecidableEq α.ResolutionSpace := (resolutionSpaceFintypeDecEq α).2
    have : DecidableEq β.ResolutionSpace := (resolutionSpaceFintypeDecEq β).2
    (inferInstanceAs (Fintype (α.ResolutionSpace ⊕ β.ResolutionSpace)),
      inferInstanceAs (DecidableEq (α.ResolutionSpace ⊕ β.ResolutionSpace)))
  | and α β | tensor α β =>
    have : Fintype α.ResolutionSpace := (resolutionSpaceFintypeDecEq α).1
    have : Fintype β.ResolutionSpace := (resolutionSpaceFintypeDecEq β).1
    have : DecidableEq α.ResolutionSpace := (resolutionSpaceFintypeDecEq α).2
    have : DecidableEq β.ResolutionSpace := (resolutionSpaceFintypeDecEq β).2
    (inferInstanceAs (Fintype (α.ResolutionSpace × β.ResolutionSpace)),
      inferInstanceAs (DecidableEq (α.ResolutionSpace × β.ResolutionSpace)))
  | imp α β =>
    have : Fintype α.ResolutionSpace := (resolutionSpaceFintypeDecEq α).1
    have : DecidableEq α.ResolutionSpace := (resolutionSpaceFintypeDecEq α).2
    have : Fintype β.ResolutionSpace := (resolutionSpaceFintypeDecEq β).1
    have : DecidableEq β.ResolutionSpace := (resolutionSpaceFintypeDecEq β).2
    (Pi.instFintype, fun f g ↦
      @decidable_of_iff' (f = g) (∀ x, f x = g x) funext_iff
        (@Fintype.decidableForallFintype _ _ (fun _ ↦ inferInstance) _))

/-- Every resolution space `α.ResolutionSpace` is finite. -/
instance instFintypeResolutionSpace (α : PLTensorFormula P) : Fintype α.ResolutionSpace :=
  (resolutionSpaceFintypeDecEq α).1

/-- Every resolution space `α.ResolutionSpace` has decidable equality. -/
instance instDecidableEqResolutionSpace (α : PLTensorFormula P) :
    DecidableEq α.ResolutionSpace :=
  (resolutionSpaceFintypeDecEq α).2

/-- Actual resolutions $\mathcal{R}_{\mathcal{M}}(x, \alpha) \subseteq \mathcal{S}(\alpha)$ of a
$\mathbf{PL}^\otimes$-formula `α` at a world `x` in an epistemic model `M`. -/
def resolution (M : EpistemicModel.{u, w} P) (x : M.World) :
    (α : PLTensorFormula P) → Set α.ResolutionSpace
  | var p => {_r | x ∈ M.val p}
  | bot => ∅
  | or α β => (Sum.inl '' α.resolution M x) ∪ (Sum.inr '' β.resolution M x)
  | and α β => α.resolution M x ×ˢ β.resolution M x
  | imp α β => {f | Set.MapsTo f (α.resolution M x) (β.resolution M x)}
  | tensor α β => (α.resolution M x ×ˢ Set.univ) ∪ (Set.univ ×ˢ β.resolution M x)

@[simp, grind =] lemma resolution_var (M : EpistemicModel.{u, w} P) (x : M.World) (p : P) :
    (var p).resolution M x = {_r | x ∈ M.val p} := rfl
@[simp, grind =] lemma resolution_bot (M : EpistemicModel.{u, w} P) (x : M.World) :
    (bot : PLTensorFormula P).resolution M x = ∅ := rfl
@[simp, grind =] lemma resolution_or (M : EpistemicModel.{u, w} P) (x : M.World)
    (α β : PLTensorFormula P) :
    (α.or β).resolution M x = (Sum.inl '' α.resolution M x) ∪ (Sum.inr '' β.resolution M x) := rfl
@[simp, grind =] lemma resolution_and (M : EpistemicModel.{u, w} P) (x : M.World)
    (α β : PLTensorFormula P) :
    (α.and β).resolution M x = α.resolution M x ×ˢ β.resolution M x := rfl
@[simp, grind =] lemma resolution_imp (M : EpistemicModel.{u, w} P) (x : M.World)
    (α β : PLTensorFormula P) :
    (α.imp β).resolution M x = {f | Set.MapsTo f (α.resolution M x) (β.resolution M x)} := rfl
@[simp, grind =] lemma resolution_tensor (M : EpistemicModel.{u, w} P) (x : M.World)
    (α β : PLTensorFormula P) :
    (α.tensor β).resolution M x =
      (α.resolution M x ×ˢ Set.univ) ∪ (Set.univ ×ˢ β.resolution M x) := rfl

/-- Uniform resolutions $\mathcal{R}_{\mathcal{M}}(U, \alpha) = \bigcap_{x \in U}
\mathcal{R}_{\mathcal{M}}(x, \alpha)$ across a set of worlds `U`. -/
def stateResolution (M : EpistemicModel.{u, w} P) (U : Set M.World)
    (α : PLTensorFormula P) : Set α.ResolutionSpace :=
  ⋂ x ∈ U, α.resolution M x
lemma stateResolution_def (M : EpistemicModel.{u, w} P) (U : Set M.World)
    (α : PLTensorFormula P) : α.stateResolution M U = ⋂ x ∈ U, α.resolution M x := rfl
@[simp, grind =] lemma mem_stateResolution_iff (M : EpistemicModel.{u, w} P) (U : Set M.World)
    (α : PLTensorFormula P) (r : α.ResolutionSpace) :
    r ∈ α.stateResolution M U ↔ ∀ x ∈ U, r ∈ α.resolution M x := by simp [stateResolution_def]

/-- Uniform resolutions are antitone in the world set `U`. -/
theorem stateResolution_anti {M : EpistemicModel.{u, w} P} {U V : Set M.World}
    (hUV : U ⊆ V) (α : PLTensorFormula P) :
    α.stateResolution M V ⊆ α.stateResolution M U :=
  fun r hr ↦ (mem_stateResolution_iff M U α r).mpr fun x hx ↦
    (mem_stateResolution_iff M V α r).mp hr x (hUV hx)

/-- The unique potential resolution of a negated formula `α.neg = α → ⊥`. -/
def negResolution (α : PLTensorFormula P) : α.neg.ResolutionSpace := fun _ ↦ PUnit.unit
lemma negResolution_def (α : PLTensorFormula P) : negResolution α = (fun _ ↦ PUnit.unit) := rfl

/-- Every element of `α.neg.ResolutionSpace` equals `negResolution α`. -/
theorem eq_negResolution {α : PLTensorFormula P} (f : α.neg.ResolutionSpace) :
    f = negResolution α := by funext _; rfl

/-- Membership characterization of `α.neg.resolution M x`. -/
theorem mem_resolution_neg_iff (M : EpistemicModel.{u, w} P) (x : M.World)
    (α : PLTensorFormula P) (f : α.neg.ResolutionSpace) :
    f ∈ α.neg.resolution M x ↔ α.resolution M x = ∅ := by
  change Set.MapsTo f (α.resolution M x) ∅ ↔ α.resolution M x = ∅
  exact ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦ h ha,
    fun h _ ha ↦ (h ▸ ha).elim⟩

/-- The resolution set of `¬ α` at any world is either empty or the fixed singleton
`{negResolution α}`. -/
theorem resolution_neg_eq_empty_or_singleton (M : EpistemicModel.{u, w} P) (x : M.World)
    (α : PLTensorFormula P) :
    α.neg.resolution M x = ∅ ∨ α.neg.resolution M x = {negResolution α} := by
  by_cases h : α.resolution M x = ∅
  · right; ext f; rw [mem_resolution_neg_iff, Set.mem_singleton_iff]
    exact ⟨fun _ ↦ eq_negResolution f, fun _ ↦ h⟩
  · left; ext f; simp [mem_resolution_neg_iff, h]

/-- The resolution set of `¬ α` at `x` is empty iff `α` has at least one resolution at `x`. -/
theorem resolution_neg_eq_empty_iff (M : EpistemicModel.{u, w} P) (x : M.World)
    (α : PLTensorFormula P) :
    α.neg.resolution M x = ∅ ↔ (α.resolution M x).Nonempty := by
  rw [Set.eq_empty_iff_forall_notMem, Set.nonempty_iff_ne_empty]
  exact ⟨fun h hemp ↦ h (negResolution α) ((mem_resolution_neg_iff M x α _).mpr hemp),
    fun hne f hf ↦ hne ((mem_resolution_neg_iff M x α f).mp hf)⟩

/-- The resolution set of `¬ α` at `x` is `{negResolution α}` iff `α` has no resolution at `x`. -/
theorem resolution_neg_eq_singleton_iff (M : EpistemicModel.{u, w} P) (x : M.World)
    (α : PLTensorFormula P) :
    α.neg.resolution M x = {negResolution α} ↔ α.resolution M x = ∅ := by
  refine ⟨fun h ↦ (mem_resolution_neg_iff M x α _).mp (h ▸ Set.mem_singleton _), fun h ↦ ?_⟩
  ext f; rw [mem_resolution_neg_iff, Set.mem_singleton_iff]
  exact ⟨fun _ ↦ eq_negResolution f, fun _ ↦ h⟩

/-- The set $V_{\mathcal{M}}^\alpha(x)$ of atoms occurring in `α` that are true at world `x`
in `M`. -/
def valOnVars (M : EpistemicModel.{u, w} P) (α : PLTensorFormula P) (x : M.World) : Set P :=
  {p ∈ α.varSet | x ∈ M.val p}
lemma valOnVars_def (M : EpistemicModel.{u, w} P) (α : PLTensorFormula P) (x : M.World) :
    valOnVars M α x = {p ∈ α.varSet | x ∈ M.val p} := rfl
@[simp, grind =] lemma mem_valOnVars_iff (M : EpistemicModel.{u, w} P)
    (α : PLTensorFormula P) (x : M.World) (p : P) :
    p ∈ valOnVars M α x ↔ p ∈ α.varSet ∧ x ∈ M.val p := Iff.rfl

/-- Resolution invariance: if worlds `x` in `M` and `y` in `N` agree on all atoms occurring in
`α`, then `α` has the exact same actual resolutions at `x` and `y`. -/
theorem resolution_eq_of_forall_mem_varSet {M : EpistemicModel.{u, w} P}
    {N : EpistemicModel.{u, w'} P} {x : M.World} {y : N.World} {α : PLTensorFormula P}
    (h : ∀ p ∈ α.varSet, x ∈ M.val p ↔ y ∈ N.val p) :
    α.resolution M x = α.resolution N y := by
  induction α with
  | var p => ext r; simp [h p (Set.mem_singleton p)]
  | bot => rfl
  | and α β ih₁ ih₂ =>
    rw [resolution_and, resolution_and, ih₁ (fun p hp ↦ h p (Or.inl hp)),
      ih₂ (fun p hp ↦ h p (Or.inr hp))]
  | or α β ih₁ ih₂ =>
    rw [resolution_or, resolution_or, ih₁ (fun p hp ↦ h p (Or.inl hp)),
      ih₂ (fun p hp ↦ h p (Or.inr hp))]
  | imp α β ih₁ ih₂ =>
    rw [resolution_imp, resolution_imp, ih₁ (fun p hp ↦ h p (Or.inl hp)),
      ih₂ (fun p hp ↦ h p (Or.inr hp))]
  | tensor α β ih₁ ih₂ =>
    rw [resolution_tensor, resolution_tensor, ih₁ (fun p hp ↦ h p (Or.inl hp)),
      ih₂ (fun p hp ↦ h p (Or.inr hp))]

/-- Valuation-dependence of resolutions: if $V_{\mathcal{M}}^\alpha(x) =
V_{\mathcal{N}}^\alpha(y)$, then $\mathcal{R}_{\mathcal{M}}(x, \alpha) =
\mathcal{R}_{\mathcal{N}}(y, \alpha)$. -/
theorem resolution_eq_of_valOnVars_eq {M : EpistemicModel.{u, w} P}
    {N : EpistemicModel.{u, w'} P} {x : M.World} {y : N.World} {α : PLTensorFormula P}
    (h : valOnVars M α x = valOnVars N α y) :
    α.resolution M x = α.resolution N y :=
  resolution_eq_of_forall_mem_varSet fun p hp ↦ by
    have hmem : p ∈ valOnVars M α x ↔ p ∈ valOnVars N α y := by rw [h]
    simpa [mem_valOnVars_iff, hp] using hmem

/-- Updating an atom not occurring in `α` preserves `α.resolution`. -/
theorem resolution_update_of_notMem_varSet {M : EpistemicModel.{u, w} P} {p : P}
    {U : Set M.World} {x : M.World} {α : PLTensorFormula P} (hp : p ∉ α.varSet) :
    α.resolution (M.update p U) x = α.resolution M x :=
  resolution_eq_of_forall_mem_varSet fun q hq ↦ by
    have hqp : q ≠ p := fun h ↦ hp (h ▸ hq)
    rw [EpistemicModel.update_val_of_ne M U hqp]; rfl

/-- Updating an atom not occurring in `α` preserves `α.stateResolution`. -/
theorem stateResolution_update_of_notMem_varSet {M : EpistemicModel.{u, w} P} {p : P}
    {U V : Set M.World} {α : PLTensorFormula P} (hp : p ∉ α.varSet) :
    α.stateResolution (M.update p U) V = α.stateResolution M V := by
  ext r
  have h1 : r ∈ α.stateResolution (M.update p U) V ↔
      ∀ x ∈ V, r ∈ α.resolution (M.update p U) x :=
    mem_stateResolution_iff (M.update p U) V α r
  rw [h1, mem_stateResolution_iff]
  exact forall_congr' fun x ↦ imp_congr_right fun _ ↦ by
    rw [resolution_update_of_notMem_varSet hp]

/-- Restricting a model preserves `α.resolution` at every world of the submodel. -/
@[simp] theorem resolution_restrict (M : EpistemicModel.{u, w} P) {X : Set M.World}
    (hX : X.Nonempty) (x : (M.restrict X hX).World) (α : PLTensorFormula P) :
    α.resolution (M.restrict X hX) x = α.resolution M x.1 :=
  resolution_eq_of_forall_mem_varSet fun _ _ ↦ Iff.rfl

/-- Uniform resolutions on `M.restrict X hX` coincide with `α.stateResolution M X`. -/
@[simp] theorem stateResolution_restrict_univ (M : EpistemicModel.{u, w} P) {X : Set M.World}
    (hX : X.Nonempty) (α : PLTensorFormula P) :
    α.stateResolution (M.restrict X hX) Set.univ = α.stateResolution M X := by
  ext r
  simp only [mem_stateResolution_iff, Set.mem_univ, forall_true_left, resolution_restrict]
  exact ⟨fun h x hx ↦ h ⟨x, hx⟩, fun h x ↦ h x.1 x.2⟩

end Resolutions
end PLTensorFormula

end Papers.arxiv_2203_13970
