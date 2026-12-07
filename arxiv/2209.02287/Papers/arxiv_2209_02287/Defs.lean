module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kees van Berkel, Tim S. Lyon, Matteo
   Pascucci, "A logical analysis of instrumentality judgments: means-end relations in the
   context of experience and expectations", arXiv:2209.02287 (v2),
   https://arxiv.org/abs/2209.02287.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Relation

/-!
# Syntax, Semantics, Axiomatization, Soundness, and Consistency of $\mathcal{L}_{\mathsf{TLAE}}$

Formalizes the action algebra $\mathcal{L}_{\mathsf{Act}}$, logical language
$\mathcal{L}_{\mathsf{TLAE}}$, recursive action translation, agentive modal abbreviations,
relational frames and models, irreflexivity and acyclicity of frame relations, the Hilbert-style
axiomatization, soundness, and consistency from `arXiv:2209.02287v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_02287.ActionType`, `Papers.arxiv_2209_02287.AgentActionType`,
  `Papers.arxiv_2209_02287.Formula`, `Papers.arxiv_2209_02287.translateAct`: syntax and
  translation of action types and $\mathcal{L}_{\mathsf{TLAE}}$ formulae, together with agentive
  modals (`Formula.would`, `Formula.could`, `Formula.will`, `Formula.produce`, `Formula.destroy`,
  `Formula.suppress`, `Formula.preserve`, `Formula.couldDestroy`, `Formula.forbear`,
  `Formula.forbearProduce`).
- `Papers.arxiv_2209_02287.QuasiFrame`, `Papers.arxiv_2209_02287.QuasiModel`,
  `Papers.arxiv_2209_02287.QuasiModel.Satisfies`,
  `Papers.arxiv_2209_02287.QuasiFrame.IsTLAEFrame`,
  `Papers.arxiv_2209_02287.QuasiModel.IsTLAEModel`: relational semantics and frame conditions.
- `Papers.arxiv_2209_02287.QuasiFrame.IsTLAEFrame.irreflexive`,
  `Papers.arxiv_2209_02287.QuasiFrame.IsTLAEFrame.acyclic`: irreflexivity and acyclicity of all
  four accessibility relations.
- `Papers.arxiv_2209_02287.IsAxiom`, `Papers.arxiv_2209_02287.Provable`,
  `Papers.arxiv_2209_02287.Derivable`, `Papers.arxiv_2209_02287.soundness`,
  `Papers.arxiv_2209_02287.natChainModel_isTLAEModel`,
  `Papers.arxiv_2209_02287.consistent_logic`: Hilbert system, soundness, and consistency.

## Source correspondence

- `Resubmission2022.tex` (`arXiv:2209.02287v2`), Section 3.2 (,
  lines 673–725, , , ), Section 3.3,
  Section 3.4 (–), and Section 4 Soundness
  and Consistency theorems (lines 1013–1027).

## Formalization Notes

- In  (`p(A3)`, line 827), the typographical consequence `w = v` is
  formulated as functional determinism `u = v` matching `A3` (`\ndia \phi \to \nbox \phi`);
  the refutation of `w = v` on frames with nonempty $R_{[\mathsf{A}]}$ is proved in
  `Defeasibility.lean` and documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2209_02287

universe u v w

/-! ## Action Syntax and Logical Language $\mathcal{L}_{\mathsf{TLAE}}$ -/

/-- Agent-independent action types generated from atomic actions via union and complement. -/
inductive ActionType (Act : Type u) : Type u
  | atom (δ : Act)
  | union (Δ Γ : ActionType Act)
  | compl (Δ : ActionType Act)
  deriving DecidableEq, Repr

/-- Multi-agent action expressions built from agent-bound action types $\Delta^{\alpha}$. -/
inductive AgentActionType (Act : Type u) (Agent : Type v) : Type (max u v)
  | bound (α : Agent) (Δ : ActionType Act)
  | union (A B : AgentActionType Act Agent)
  | compl (A : AgentActionType Act Agent)
  deriving DecidableEq, Repr

/-- Formulae of the temporal logic of action and expectations $\mathcal{L}_{\mathsf{TLAE}}$. -/
inductive Formula (Act : Type u) (Agent : Type v) : Type (max u v)
  | var (k : ℕ)
  | expWitness (α : Agent)
  | actWitness (α : Agent) (δ : Act)
  | neg (φ : Formula Act Agent)
  | imp (φ ψ : Formula Act Agent)
  | box (φ : Formula Act Agent)
  | actBox (φ : Formula Act Agent)
  | pastBox (φ : Formula Act Agent)
  | histBox (φ : Formula Act Agent)
  deriving DecidableEq, Repr

section Syntax

variable {Act : Type u} {Agent : Type v}

/-- Intersection of action types:
$\Delta \cap \Gamma := \overline{\overline{\Delta} \cup \overline{\Gamma}}$. -/
def ActionType.inter (Δ Γ : ActionType Act) : ActionType Act :=
  .compl (.union (.compl Δ) (.compl Γ))

theorem ActionType.inter_def (Δ Γ : ActionType Act) :
    Δ.inter Γ = .compl (.union (.compl Δ) (.compl Γ)) := ActionType.inter.eq_1 Δ Γ

/-- Intersection of multi-agent action expressions defined via De Morgan duality. -/
def AgentActionType.inter (A B : AgentActionType Act Agent) : AgentActionType Act Agent :=
  .compl (.union (.compl A) (.compl B))

theorem AgentActionType.inter_def (A B : AgentActionType Act Agent) :
    A.inter B = .compl (.union (.compl A) (.compl B)) := AgentActionType.inter.eq_1 A B

/-- Propositional falsum $\bot := \neg (p_0 \to p_0)$. -/
def Formula.bot : Formula Act Agent := .neg (.imp (.var 0) (.var 0))

theorem Formula.bot_def :
    (Formula.bot : Formula Act Agent) = .neg (.imp (.var 0) (.var 0)) := Formula.bot.eq_1

/-- Propositional verum $\top := p_0 \to p_0$. -/
def Formula.top : Formula Act Agent := .imp (.var 0) (.var 0)

theorem Formula.top_def :
    (Formula.top : Formula Act Agent) = .imp (.var 0) (.var 0) := Formula.top.eq_1

/-- Classical disjunction $\phi \lor \psi := \neg \phi \to \psi$. -/
def Formula.or (φ ψ : Formula Act Agent) : Formula Act Agent := .imp (.neg φ) ψ

theorem Formula.or_def (φ ψ : Formula Act Agent) :
    φ.or ψ = .imp (.neg φ) ψ := Formula.or.eq_1 φ ψ

/-- Classical conjunction $\phi \land \psi := \neg (\phi \to \neg \psi)$. -/
def Formula.and (φ ψ : Formula Act Agent) : Formula Act Agent := .neg (.imp φ (.neg ψ))

theorem Formula.and_def (φ ψ : Formula Act Agent) :
    φ.and ψ = .neg (.imp φ (.neg ψ)) := Formula.and.eq_1 φ ψ

/-- Classical material equivalence $\phi \leftrightarrow \psi$. -/
def Formula.iff (φ ψ : Formula Act Agent) : Formula Act Agent := .and (.imp φ ψ) (.imp ψ φ)

theorem Formula.iff_def (φ ψ : Formula Act Agent) :
    φ.iff ψ = .and (.imp φ ψ) (.imp ψ φ) := Formula.iff.eq_1 φ ψ

/-- Dual possibility modality $\Diamond \phi := \neg \Box \neg \phi$. -/
def Formula.dia (φ : Formula Act Agent) : Formula Act Agent := .neg (.box (.neg φ))

theorem Formula.dia_def (φ : Formula Act Agent) :
    φ.dia = .neg (.box (.neg φ)) := Formula.dia.eq_1 φ

/-- Dual actual-next possibility
$\langle \mathsf{A} \rangle \phi := \neg [\mathsf{A}] \neg \phi$. -/
def Formula.actDia (φ : Formula Act Agent) : Formula Act Agent := .neg (.actBox (.neg φ))

theorem Formula.actDia_def (φ : Formula Act Agent) :
    φ.actDia = .neg (.actBox (.neg φ)) := Formula.actDia.eq_1 φ

/-- Dual immediate-past modality $\blacklozenge \phi := \neg \blacksquare \neg \phi$. -/
def Formula.pastDia (φ : Formula Act Agent) : Formula Act Agent := .neg (.pastBox (.neg φ))

theorem Formula.pastDia_def (φ : Formula Act Agent) :
    φ.pastDia = .neg (.pastBox (.neg φ)) := Formula.pastDia.eq_1 φ

/-- Dual historical-past modality $\mathsf{P} \phi := \neg \mathsf{H} \neg \phi$. -/
def Formula.histDia (φ : Formula Act Agent) : Formula Act Agent := .neg (.histBox (.neg φ))

theorem Formula.histDia_def (φ : Formula Act Agent) :
    φ.histDia = .neg (.histBox (.neg φ)) := Formula.histDia.eq_1 φ

/-- Iterated immediate-past box $\blacksquare^k \phi$. -/
def Formula.pastBoxIter : ℕ → Formula Act Agent → Formula Act Agent
  | 0, φ => φ
  | k + 1, φ => .pastBox (pastBoxIter k φ)

@[simp] theorem Formula.pastBoxIter_zero (φ : Formula Act Agent) :
    Formula.pastBoxIter 0 φ = φ := by simp [Formula.pastBoxIter]

@[simp] theorem Formula.pastBoxIter_succ (k : ℕ) (φ : Formula Act Agent) :
    Formula.pastBoxIter (k + 1) φ = .pastBox (Formula.pastBoxIter k φ) := by
  simp [Formula.pastBoxIter]

/-- Iterated immediate-past diamond $\blacklozenge^i \phi$. -/
def Formula.pastDiaIter : ℕ → Formula Act Agent → Formula Act Agent
  | 0, φ => φ
  | i + 1, φ => .pastDia (pastDiaIter i φ)

@[simp] theorem Formula.pastDiaIter_zero (φ : Formula Act Agent) :
    Formula.pastDiaIter 0 φ = φ := by simp [Formula.pastDiaIter]

@[simp] theorem Formula.pastDiaIter_succ (i : ℕ) (φ : Formula Act Agent) :
    Formula.pastDiaIter (i + 1) φ = .pastDia (Formula.pastDiaIter i φ) := by
  simp [Formula.pastDiaIter]

/-- Finite conjunction over a list of formulae, defaulting to $\top$ on `[]`. -/
def Formula.conjList : List (Formula Act Agent) → Formula Act Agent
  | [] => .top
  | φ :: l => .and φ (conjList l)

@[simp] theorem Formula.conjList_nil :
    (Formula.conjList ([] : List (Formula Act Agent))) = .top := by simp [Formula.conjList]

@[simp] theorem Formula.conjList_cons (φ : Formula Act Agent) (l : List (Formula Act Agent)) :
    Formula.conjList (φ :: l) = .and φ (Formula.conjList l) := by simp [Formula.conjList]

/-- Finite disjunction over a list of formulae, defaulting to $\bot$ on `[]`. -/
def Formula.disjList : List (Formula Act Agent) → Formula Act Agent
  | [] => .bot
  | φ :: l => .or φ (disjList l)

@[simp] theorem Formula.disjList_nil :
    (Formula.disjList ([] : List (Formula Act Agent))) = .bot := by simp [Formula.disjList]

@[simp] theorem Formula.disjList_cons (φ : Formula Act Agent) (l : List (Formula Act Agent)) :
    Formula.disjList (φ :: l) = .or φ (Formula.disjList l) := by simp [Formula.disjList]

/-- Recursive translation $t(\Delta^{\alpha})$ of an agent-indexed action type into
$\mathcal{L}_{\mathsf{TLAE}}$. -/
def translateAct (α : Agent) : ActionType Act → Formula Act Agent
  | .atom δ => .actWitness α δ
  | .compl Δ => .neg (translateAct α Δ)
  | .union Δ Γ => .or (translateAct α Δ) (translateAct α Γ)

@[simp] theorem translateAct_atom (α : Agent) (δ : Act) :
    translateAct α (.atom δ) = .actWitness α δ := by simp [translateAct]

@[simp] theorem translateAct_compl (α : Agent) (Δ : ActionType Act) :
    translateAct α (.compl Δ) = .neg (translateAct α Δ) := by simp [translateAct]

@[simp] theorem translateAct_union (α : Agent) (Δ Γ : ActionType Act) :
    translateAct α (.union Δ Γ) = .or (translateAct α Δ) (translateAct α Γ) := by
  simp [translateAct]

/-- Recursive translation of multi-agent action expressions into $\mathcal{L}_{\mathsf{TLAE}}$. -/
def AgentActionType.translate : AgentActionType Act Agent → Formula Act Agent
  | .bound α Δ => translateAct α Δ
  | .union A B => .or A.translate B.translate
  | .compl A => .neg A.translate

@[simp] theorem AgentActionType.translate_bound (α : Agent) (Δ : ActionType Act) :
    (AgentActionType.bound α Δ).translate = translateAct α Δ := by
  simp [AgentActionType.translate]

@[simp] theorem AgentActionType.translate_union (A B : AgentActionType Act Agent) :
    (AgentActionType.union A B).translate = .or A.translate B.translate := by
  simp [AgentActionType.translate]

@[simp] theorem AgentActionType.translate_compl (A : AgentActionType Act Agent) :
    (AgentActionType.compl A).translate = .neg A.translate := by
  simp [AgentActionType.translate]

/-! ## Agentive Modal Abbreviations (`d1`–`d10`) -/

/-- `Would` operator:
$[\Delta^{\alpha}]^{\mathrm{would}} \phi := \Box(t(\Delta^{\alpha}) \to \phi)$. -/
def Formula.would (α : Agent) (Δ : ActionType Act) (φ : Formula Act Agent) : Formula Act Agent :=
  .box (.imp (translateAct α Δ) φ)

theorem Formula.would_def (α : Agent) (Δ : ActionType Act) (φ : Formula Act Agent) :
    Formula.would α Δ φ = .box (.imp (translateAct α Δ) φ) := Formula.would.eq_1 α Δ φ

/-- `Could` operator:
$[\Delta^{\alpha}]^{\mathrm{could}} \phi :=
[\Delta^{\alpha}]^{\mathrm{would}} \phi \land \Diamond t(\Delta^{\alpha})$. -/
def Formula.could (α : Agent) (Δ : ActionType Act) (φ : Formula Act Agent) : Formula Act Agent :=
  .and (.would α Δ φ) (.dia (translateAct α Δ))

theorem Formula.could_def (α : Agent) (Δ : ActionType Act) (φ : Formula Act Agent) :
    Formula.could α Δ φ = .and (.would α Δ φ) (.dia (translateAct α Δ)) := Formula.could.eq_1 α Δ φ

/-- `Will` operator:
$[\Delta^{\alpha}]^{\mathrm{will}} \phi :=
[\Delta^{\alpha}]^{\mathrm{would}} \phi \land \langle \mathsf{A} \rangle t(\Delta^{\alpha})$. -/
def Formula.will (α : Agent) (Δ : ActionType Act) (φ : Formula Act Agent) : Formula Act Agent :=
  .and (.would α Δ φ) (.actDia (translateAct α Δ))

theorem Formula.will_def (α : Agent) (Δ : ActionType Act) (φ : Formula Act Agent) :
    Formula.will α Δ φ = .and (.would α Δ φ) (.actDia (translateAct α Δ)) :=
  Formula.will.eq_1 α Δ φ

/-- Multi-agent `would` modality $[A]^{\mathrm{would}} \phi := \Box(t(A) \to \phi)$. -/
def AgentActionType.would (A : AgentActionType Act Agent) (φ : Formula Act Agent) :
    Formula Act Agent :=
  .box (.imp A.translate φ)

theorem AgentActionType.would_def (A : AgentActionType Act Agent) (φ : Formula Act Agent) :
    A.would φ = .box (.imp A.translate φ) := AgentActionType.would.eq_1 A φ

/-- Multi-agent `could` modality:
$[A]^{\mathrm{could}} \phi := [A]^{\mathrm{would}} \phi \land \Diamond t(A)$. -/
def AgentActionType.could (A : AgentActionType Act Agent) (φ : Formula Act Agent) :
    Formula Act Agent :=
  .and (A.would φ) (.dia A.translate)

theorem AgentActionType.could_def (A : AgentActionType Act Agent) (φ : Formula Act Agent) :
    A.could φ = .and (A.would φ) (.dia A.translate) := AgentActionType.could.eq_1 A φ

/-- Multi-agent `will` modality:
$[A]^{\mathrm{will}} \phi := [A]^{\mathrm{would}} \phi \land \langle \mathsf{A} \rangle t(A)$. -/
def AgentActionType.will (A : AgentActionType Act Agent) (φ : Formula Act Agent) :
    Formula Act Agent :=
  .and (A.would φ) (.actDia A.translate)

theorem AgentActionType.will_def (A : AgentActionType Act Agent) (φ : Formula Act Agent) :
    A.will φ = .and (A.would φ) (.actDia A.translate) := AgentActionType.will.eq_1 A φ

/-- Elementary action type `Produce`:
$[\Delta^{\alpha}]^{\mathrm{prod}} \phi :=
\neg \phi \land [\Delta^{\alpha}]^{\mathrm{will}} \phi \land \Diamond \neg \phi$. -/
def Formula.produce (α : Agent) (Δ : ActionType Act) (φ : Formula Act Agent) :
    Formula Act Agent :=
  .and (.neg φ) (.and (.will α Δ φ) (.dia (.neg φ)))

theorem Formula.produce_def (α : Agent) (Δ : ActionType Act) (φ : Formula Act Agent) :
    Formula.produce α Δ φ = .and (.neg φ) (.and (.will α Δ φ) (.dia (.neg φ))) :=
  Formula.produce.eq_1 α Δ φ

/-- Elementary action type `Destroy`:
$[\Delta^{\alpha}]^{\mathrm{destr}} \phi :=
\phi \land [\Delta^{\alpha}]^{\mathrm{will}} \neg \phi \land \Diamond \phi$. -/
def Formula.destroy (α : Agent) (Δ : ActionType Act) (φ : Formula Act Agent) :
    Formula Act Agent :=
  .and φ (.and (.will α Δ (.neg φ)) (.dia φ))

theorem Formula.destroy_def (α : Agent) (Δ : ActionType Act) (φ : Formula Act Agent) :
    Formula.destroy α Δ φ = .and φ (.and (.will α Δ (.neg φ)) (.dia φ)) :=
  Formula.destroy.eq_1 α Δ φ

/-- Elementary action type `Suppress`:
$[\Delta^{\alpha}]^{\mathrm{supp}} \phi :=
\neg \phi \land [\Delta^{\alpha}]^{\mathrm{will}} \neg \phi \land \Diamond \phi$. -/
def Formula.suppress (α : Agent) (Δ : ActionType Act) (φ : Formula Act Agent) :
    Formula Act Agent :=
  .and (.neg φ) (.and (.will α Δ (.neg φ)) (.dia φ))

theorem Formula.suppress_def (α : Agent) (Δ : ActionType Act) (φ : Formula Act Agent) :
    Formula.suppress α Δ φ = .and (.neg φ) (.and (.will α Δ (.neg φ)) (.dia φ)) :=
  Formula.suppress.eq_1 α Δ φ

/-- Elementary action type `Preserve`:
$[\Delta^{\alpha}]^{\mathrm{pres}} \phi :=
\phi \land [\Delta^{\alpha}]^{\mathrm{will}} \phi \land \Diamond \neg \phi$. -/
def Formula.preserve (α : Agent) (Δ : ActionType Act) (φ : Formula Act Agent) :
    Formula Act Agent :=
  .and φ (.and (.will α Δ φ) (.dia (.neg φ)))

theorem Formula.preserve_def (α : Agent) (Δ : ActionType Act) (φ : Formula Act Agent) :
    Formula.preserve α Δ φ = .and φ (.and (.will α Δ φ) (.dia (.neg φ))) :=
  Formula.preserve.eq_1 α Δ φ

/-- Volitional `Could Destroy`:
$[\Delta^{\alpha}]^{\mathrm{could}}_{\mathrm{destr}} \phi :=
\phi \land [\Delta^{\alpha}]^{\mathrm{could}} \neg \phi \land \Diamond \phi$. -/
def Formula.couldDestroy (α : Agent) (Δ : ActionType Act) (φ : Formula Act Agent) :
    Formula Act Agent :=
  .and φ (.and (.could α Δ (.neg φ)) (.dia φ))

theorem Formula.couldDestroy_def (α : Agent) (Δ : ActionType Act) (φ : Formula Act Agent) :
    Formula.couldDestroy α Δ φ = .and φ (.and (.could α Δ (.neg φ)) (.dia φ)) :=
  Formula.couldDestroy.eq_1 α Δ φ

/-- `Forbear` operator:
$[\Delta^{\alpha}]^{\mathrm{forb}} \top :=
[\Delta^{\alpha}]^{\mathrm{could}} \top \land [\overline{\Delta}^{\alpha}]^{\mathrm{will}} \top$. -/
def Formula.forbear (α : Agent) (Δ : ActionType Act) : Formula Act Agent :=
  .and (.could α Δ .top) (.will α Δ.compl .top)

theorem Formula.forbear_def (α : Agent) (Δ : ActionType Act) :
    Formula.forbear α Δ = .and (.could α Δ .top) (.will α Δ.compl .top) :=
  Formula.forbear.eq_1 α Δ

/-- `Forbear to Produce` operator:
$[\Delta^{\alpha}]^{\mathrm{forb}}_{\mathrm{prod}} \phi := \phi \land
[\Delta^{\alpha}]^{\mathrm{could}} \phi \land
[\overline{\Delta}^{\alpha}]^{\mathrm{will}} \top \land \Diamond \neg \phi$. -/
def Formula.forbearProduce (α : Agent) (Δ : ActionType Act) (φ : Formula Act Agent) :
    Formula Act Agent :=
  .and φ (.and (.could α Δ φ) (.and (.will α Δ.compl .top) (.dia (.neg φ))))

theorem Formula.forbearProduce_def (α : Agent) (Δ : ActionType Act) (φ : Formula Act Agent) :
    Formula.forbearProduce α Δ φ =
      .and φ (.and (.could α Δ φ) (.and (.will α Δ.compl .top) (.dia (.neg φ)))) :=
  Formula.forbearProduce.eq_1 α Δ φ

end Syntax

/-! ## Semantics, $\mathcal{L}_{\mathsf{TLAE}}$-Frames, Irreflexivity, and Acyclicity -/

/-- A relational quasi-frame with fixed denotations for action and expectation constants and
four accessibility relations. -/
structure QuasiFrame (Act : Type u) (Agent : Type v) (W : Type w) where
  /-- Set of states $W_{\mathfrak{d}^{\alpha}_{\delta}}$ witnessing performance of $\delta$ by
  $\alpha$. -/
  actSet : Agent → Act → Set W
  /-- Set of states $W_{\mathfrak{e}^{\alpha}}$ compatible with $\alpha$'s expectations. -/
  expSet : Agent → Set W
  /-- Immediate-future accessibility relation $R_{\Box}$. -/
  relBox : W → W → Prop
  /-- Actual-next accessibility relation $R_{[\mathsf{A}]}$. -/
  relActBox : W → W → Prop
  /-- Immediate-past accessibility relation $R_{\blacksquare}$. -/
  relPastBox : W → W → Prop
  /-- Historical-past accessibility relation $R_{\mathsf{H}}$. -/
  relHist : W → W → Prop

/-- A quasi-model extending a `QuasiFrame` with a valuation for propositional variables. -/
structure QuasiModel (Act : Type u) (Agent : Type v) (W : Type w) extends
    QuasiFrame Act Agent W where
  /-- Valuation $V(p_k) \subseteq W$ for propositional variables. -/
  val : ℕ → Set W

section Semantics

variable {Act : Type u} {Agent : Type v} {W : Type w}

/-- Semantic denotation $W_{t(\Delta^{\alpha})}$ of an action type $\Delta$ for agent $\alpha$. -/
def QuasiFrame.actTypeSet (F : QuasiFrame Act Agent W) (α : Agent) : ActionType Act → Set W
  | .atom δ => F.actSet α δ
  | .compl Δ => Set.univ \ F.actTypeSet α Δ
  | .union Δ Γ => F.actTypeSet α Δ ∪ F.actTypeSet α Γ

@[simp] theorem QuasiFrame.actTypeSet_atom (F : QuasiFrame Act Agent W) (α : Agent) (δ : Act) :
    F.actTypeSet α (.atom δ) = F.actSet α δ := by simp [QuasiFrame.actTypeSet]

@[simp] theorem QuasiFrame.actTypeSet_compl (F : QuasiFrame Act Agent W) (α : Agent)
    (Δ : ActionType Act) :
    F.actTypeSet α (.compl Δ) = Set.univ \ F.actTypeSet α Δ := by simp [QuasiFrame.actTypeSet]

@[simp] theorem QuasiFrame.actTypeSet_union (F : QuasiFrame Act Agent W) (α : Agent)
    (Δ Γ : ActionType Act) :
    F.actTypeSet α (.union Δ Γ) = F.actTypeSet α Δ ∪ F.actTypeSet α Γ := by
  simp [QuasiFrame.actTypeSet]

theorem QuasiFrame.mem_actTypeSet_inter (F : QuasiFrame Act Agent W) (α : Agent)
    (Δ Γ : ActionType Act) (w : W) :
    w ∈ F.actTypeSet α (Δ.inter Γ) ↔ w ∈ F.actTypeSet α Δ ∧ w ∈ F.actTypeSet α Γ := by
  simp only [ActionType.inter_def, actTypeSet_compl, actTypeSet_union, Set.mem_sdiff,
    Set.mem_univ, true_and, Set.mem_union]
  tauto

/-- Semantic denotation of a multi-agent action expression in a quasi-frame. -/
def QuasiFrame.agentActTypeSet (F : QuasiFrame Act Agent W) : AgentActionType Act Agent → Set W
  | .bound α Δ => F.actTypeSet α Δ
  | .union A B => F.agentActTypeSet A ∪ F.agentActTypeSet B
  | .compl A => Set.univ \ F.agentActTypeSet A

@[simp] theorem QuasiFrame.agentActTypeSet_bound (F : QuasiFrame Act Agent W) (α : Agent)
    (Δ : ActionType Act) :
    F.agentActTypeSet (.bound α Δ) = F.actTypeSet α Δ := by simp [QuasiFrame.agentActTypeSet]

@[simp] theorem QuasiFrame.agentActTypeSet_union (F : QuasiFrame Act Agent W)
    (A B : AgentActionType Act Agent) :
    F.agentActTypeSet (.union A B) = F.agentActTypeSet A ∪ F.agentActTypeSet B := by
  simp [QuasiFrame.agentActTypeSet]

@[simp] theorem QuasiFrame.agentActTypeSet_compl (F : QuasiFrame Act Agent W)
    (A : AgentActionType Act Agent) :
    F.agentActTypeSet (.compl A) = Set.univ \ F.agentActTypeSet A := by
  simp [QuasiFrame.agentActTypeSet]

theorem QuasiFrame.mem_agentActTypeSet_inter (F : QuasiFrame Act Agent W)
    (A B : AgentActionType Act Agent) (w : W) :
    w ∈ F.agentActTypeSet (A.inter B) ↔ w ∈ F.agentActTypeSet A ∧ w ∈ F.agentActTypeSet B := by
  simp only [AgentActionType.inter_def, agentActTypeSet_compl, agentActTypeSet_union,
    Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_union]
  tauto

/-- Valuation $V$ on atomic symbols mapping `var`, `actWitness`, and `expWitness` to sets of
states. -/
def QuasiModel.atomVal (M : QuasiModel Act Agent W) : Formula Act Agent → Set W
  | .var k => M.val k
  | .actWitness α δ => M.actSet α δ
  | .expWitness α => M.expSet α
  | _ => ∅

@[simp] theorem QuasiModel.atomVal_var (M : QuasiModel Act Agent W) (k : ℕ) :
    M.atomVal (.var k) = M.val k := by simp [QuasiModel.atomVal]

@[simp] theorem QuasiModel.atomVal_actWitness (M : QuasiModel Act Agent W) (α : Agent) (δ : Act) :
    M.atomVal (.actWitness α δ) = M.actSet α δ := by simp [QuasiModel.atomVal]

@[simp] theorem QuasiModel.atomVal_expWitness (M : QuasiModel Act Agent W) (α : Agent) :
    M.atomVal (.expWitness α) = M.expSet α := by simp [QuasiModel.atomVal]

/-- Satisfaction relation $\mathfrak{M}, w \models \phi$ for $\mathcal{L}_{\mathsf{TLAE}}$. -/
def QuasiModel.Satisfies (M : QuasiModel Act Agent W) (w : W) : Formula Act Agent → Prop
  | .var k => w ∈ M.val k
  | .expWitness α => w ∈ M.expSet α
  | .actWitness α δ => w ∈ M.actSet α δ
  | .neg φ => ¬ M.Satisfies w φ
  | .imp φ ψ => M.Satisfies w φ → M.Satisfies w ψ
  | .box φ => ∀ v, M.relBox w v → M.Satisfies v φ
  | .actBox φ => ∀ v, M.relActBox w v → M.Satisfies v φ
  | .pastBox φ => ∀ v, M.relPastBox w v → M.Satisfies v φ
  | .histBox φ => ∀ v, M.relHist w v → M.Satisfies v φ

@[simp] theorem QuasiModel.satisfies_var (M : QuasiModel Act Agent W) (w : W) (k : ℕ) :
    M.Satisfies w (.var k) ↔ w ∈ M.val k := by simp [QuasiModel.Satisfies]

@[simp] theorem QuasiModel.satisfies_expWitness (M : QuasiModel Act Agent W) (w : W) (α : Agent) :
    M.Satisfies w (.expWitness α) ↔ w ∈ M.expSet α := by simp [QuasiModel.Satisfies]

@[simp] theorem QuasiModel.satisfies_actWitness (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (δ : Act) :
    M.Satisfies w (.actWitness α δ) ↔ w ∈ M.actSet α δ := by simp [QuasiModel.Satisfies]

@[simp] theorem QuasiModel.satisfies_neg (M : QuasiModel Act Agent W) (w : W)
    (φ : Formula Act Agent) :
    M.Satisfies w (.neg φ) ↔ ¬ M.Satisfies w φ := by simp [QuasiModel.Satisfies]

@[simp] theorem QuasiModel.satisfies_imp (M : QuasiModel Act Agent W) (w : W)
    (φ ψ : Formula Act Agent) :
    M.Satisfies w (.imp φ ψ) ↔ (M.Satisfies w φ → M.Satisfies w ψ) := by
  simp [QuasiModel.Satisfies]

@[simp] theorem QuasiModel.satisfies_box (M : QuasiModel Act Agent W) (w : W)
    (φ : Formula Act Agent) :
    M.Satisfies w (.box φ) ↔ ∀ v, M.relBox w v → M.Satisfies v φ := by
  simp [QuasiModel.Satisfies]

@[simp] theorem QuasiModel.satisfies_actBox (M : QuasiModel Act Agent W) (w : W)
    (φ : Formula Act Agent) :
    M.Satisfies w (.actBox φ) ↔ ∀ v, M.relActBox w v → M.Satisfies v φ := by
  simp [QuasiModel.Satisfies]

@[simp] theorem QuasiModel.satisfies_pastBox (M : QuasiModel Act Agent W) (w : W)
    (φ : Formula Act Agent) :
    M.Satisfies w (.pastBox φ) ↔ ∀ v, M.relPastBox w v → M.Satisfies v φ := by
  simp [QuasiModel.Satisfies]

@[simp] theorem QuasiModel.satisfies_histBox (M : QuasiModel Act Agent W) (w : W)
    (φ : Formula Act Agent) :
    M.Satisfies w (.histBox φ) ↔ ∀ v, M.relHist w v → M.Satisfies v φ := by
  simp [QuasiModel.Satisfies]

@[simp] theorem QuasiModel.satisfies_bot (M : QuasiModel Act Agent W) (w : W) :
    M.Satisfies w .bot ↔ False := by simp [Formula.bot_def]

@[simp] theorem QuasiModel.satisfies_top (M : QuasiModel Act Agent W) (w : W) :
    M.Satisfies w .top ↔ True := by simp [Formula.top_def]

@[simp] theorem QuasiModel.satisfies_or (M : QuasiModel Act Agent W) (w : W)
    (φ ψ : Formula Act Agent) :
    M.Satisfies w (φ.or ψ) ↔ M.Satisfies w φ ∨ M.Satisfies w ψ := by
  simp only [Formula.or_def, satisfies_imp, satisfies_neg]; tauto

@[simp] theorem QuasiModel.satisfies_and (M : QuasiModel Act Agent W) (w : W)
    (φ ψ : Formula Act Agent) :
    M.Satisfies w (φ.and ψ) ↔ M.Satisfies w φ ∧ M.Satisfies w ψ := by
  simp only [Formula.and_def, satisfies_neg, satisfies_imp]; tauto

@[simp] theorem QuasiModel.satisfies_iff (M : QuasiModel Act Agent W) (w : W)
    (φ ψ : Formula Act Agent) :
    M.Satisfies w (φ.iff ψ) ↔ (M.Satisfies w φ ↔ M.Satisfies w ψ) := by
  simp only [Formula.iff_def, satisfies_and, satisfies_imp]; tauto

@[simp] theorem QuasiModel.satisfies_dia (M : QuasiModel Act Agent W) (w : W)
    (φ : Formula Act Agent) :
    M.Satisfies w φ.dia ↔ ∃ v, M.relBox w v ∧ M.Satisfies v φ := by simp [Formula.dia_def]

@[simp] theorem QuasiModel.satisfies_actDia (M : QuasiModel Act Agent W) (w : W)
    (φ : Formula Act Agent) :
    M.Satisfies w φ.actDia ↔ ∃ v, M.relActBox w v ∧ M.Satisfies v φ := by
  simp [Formula.actDia_def]

@[simp] theorem QuasiModel.satisfies_pastDia (M : QuasiModel Act Agent W) (w : W)
    (φ : Formula Act Agent) :
    M.Satisfies w φ.pastDia ↔ ∃ v, M.relPastBox w v ∧ M.Satisfies v φ := by
  simp [Formula.pastDia_def]

@[simp] theorem QuasiModel.satisfies_histDia (M : QuasiModel Act Agent W) (w : W)
    (φ : Formula Act Agent) :
    M.Satisfies w φ.histDia ↔ ∃ v, M.relHist w v ∧ M.Satisfies v φ := by
  simp [Formula.histDia_def]

@[simp] theorem QuasiModel.satisfies_conjList (M : QuasiModel Act Agent W) (w : W)
    (l : List (Formula Act Agent)) :
    M.Satisfies w (Formula.conjList l) ↔ ∀ φ ∈ l, M.Satisfies w φ := by
  induction l with | nil => simp | cons φ l ih => simp [ih]

@[simp] theorem QuasiModel.satisfies_disjList (M : QuasiModel Act Agent W) (w : W)
    (l : List (Formula Act Agent)) :
    M.Satisfies w (Formula.disjList l) ↔ ∃ φ ∈ l, M.Satisfies w φ := by
  induction l with | nil => simp | cons φ l ih => simp [ih]

/-- Semantic correspondence for translated action types:
$\mathfrak{M}, w \models t(\Delta^{\alpha}) \iff w \in W_{t(\Delta^{\alpha})}$. -/
@[simp] theorem QuasiModel.satisfies_translateAct_iff (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (Δ : ActionType Act) :
    M.Satisfies w (translateAct α Δ) ↔ w ∈ M.actTypeSet α Δ := by
  induction Δ with
  | atom δ => simp
  | compl Δ ih => simp [ih]
  | union Δ Γ ih1 ih2 => simp [ih1, ih2, Set.mem_union]

/-- Semantic correspondence for translated multi-agent action expressions. -/
@[simp] theorem QuasiModel.satisfies_agentActionType_translate_iff (M : QuasiModel Act Agent W)
    (w : W) (A : AgentActionType Act Agent) :
    M.Satisfies w A.translate ↔ w ∈ M.agentActTypeSet A := by
  induction A with
  | bound α Δ => simp
  | union A B ih1 ih2 => simp [ih1, ih2, Set.mem_union]
  | compl A ih => simp [ih]

/-- Semantic characterization of `Formula.would`. -/
theorem QuasiModel.satisfies_would_iff (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (Δ : ActionType Act) (φ : Formula Act Agent) :
    M.Satisfies w (.would α Δ φ) ↔
      ∀ v, M.relBox w v → v ∈ M.actTypeSet α Δ → M.Satisfies v φ := by
  simp [Formula.would_def]

/-- Structural conditions characterizing an $\mathcal{L}_{\mathsf{TLAE}}$-frame. -/
structure QuasiFrame.IsTLAEFrame (F : QuasiFrame Act Agent W) : Prop where
  /-- Partial functionality of $R_{[\mathsf{A}]}$: at most one actual next state exists. -/
  pA3 : ∀ w u v, F.relActBox w u → F.relActBox w v → u = v
  /-- Inclusion $R_{[\mathsf{A}]} \subseteq R_{\Box}$: actual next states are possible next
  states. -/
  pA4 : ∀ w u, F.relActBox w u → F.relBox w u
  /-- Independence of agents: jointly individually executable actions by distinct agents admit a
  shared $R_{\Box}$-successor. -/
  pA5 : ∀ (w : W) (l : List (Agent × ActionType Act)),
    l ≠ [] →
    (l.map Prod.fst).Nodup →
    (∀ p ∈ l, ∃ u, F.relBox w u ∧ u ∈ F.actTypeSet p.1 p.2) →
    ∃ v, F.relBox w v ∧ ∀ p ∈ l, v ∈ F.actTypeSet p.1 p.2
  /-- Contingency of expectations: if an expected $R_{\Box}$-successor exists for $\alpha$, an
  unexpected $R_{\Box}$-successor also exists. -/
  pA6 : ∀ (w : W) (α : Agent),
    (∃ v, F.relBox w v ∧ v ∈ F.expSet α) →
    ∃ u, F.relBox w u ∧ u ∉ F.expSet α
  /-- Converse duality between immediate-future $R_{\Box}$ and immediate-past $R_{\blacksquare}$. -/
  pA10_11 : ∀ w v, F.relBox w v ↔ F.relPastBox v w
  /-- Backward linearity (partial functionality) of immediate-past $R_{\blacksquare}$. -/
  pA12 : ∀ w u v, F.relPastBox w u → F.relPastBox w v → u = v
  /-- Historical-past $R_{\mathsf{H}}$ equals the transitive closure $R_{\blacksquare}^+$. -/
  pA9_14 : ∀ w v, F.relHist w v ↔ Relation.TransGen F.relPastBox w v
  /-- Existence of an initial historical ancestor whenever the past of $w$ is nonempty. -/
  pA13 : ∀ w, (∀ v, ¬ F.relHist w v) ∨ (∃ u, F.relHist w u ∧ ∀ z, ¬ F.relHist u z)

/-- A quasi-model is an $\mathcal{L}_{\mathsf{TLAE}}$-model iff its frame is an
$\mathcal{L}_{\mathsf{TLAE}}$-frame. -/
def QuasiModel.IsTLAEModel (M : QuasiModel Act Agent W) : Prop :=
  M.toQuasiFrame.IsTLAEFrame

theorem QuasiModel.isTLAEModel_def (M : QuasiModel Act Agent W) :
    M.IsTLAEModel = M.toQuasiFrame.IsTLAEFrame := QuasiModel.IsTLAEModel.eq_1 M

@[simp] theorem QuasiModel.isTLAEModel_iff (M : QuasiModel Act Agent W) :
    M.IsTLAEModel ↔ M.toQuasiFrame.IsTLAEFrame := by simp [QuasiModel.IsTLAEModel]

private theorem transGen_first_step {α : Type w} {R : α → α → Prop} {a c : α}
    (hac : Relation.TransGen R a c) :
    R a c ∨ ∃ d, R a d ∧ Relation.TransGen R d c :=
  Relation.TransGen.head_induction_on hac (fun h ↦ Or.inl h) (fun h1 h2 _ ↦ Or.inr ⟨_, h1, h2⟩)

private theorem transGen_no_cycle_of_terminal {α : Type w} {R : α → α → Prop}
    (hfun : ∀ x y z, R x y → R x z → y = z) {a u : α}
    (hau : Relation.TransGen R a u) (hu : ∀ z, ¬ R u z) :
    ∀ c, Relation.TransGen R c a → ¬ Relation.TransGen R a c := by
  refine Relation.TransGen.head_induction_on hau (fun hau1 c hca hac ↦ ?_)
    (fun hab _ ih c hca hac ↦ ?_)
  · rcases transGen_first_step hac with hac1 | ⟨d, had, hdc⟩
    · have hcu : c = u := hfun _ _ _ hac1 hau1
      subst c
      rcases transGen_first_step hca with huu | ⟨d, hud, _⟩
      · exact hu _ huu
      · exact hu d hud
    · have hdu : d = u := hfun _ _ _ had hau1
      subst d
      rcases transGen_first_step hdc with huc | ⟨e, hue, _⟩
      · exact hu c huc
      · exact hu e hue
  · rcases transGen_first_step hac with hac1 | ⟨d, had, hdc⟩
    · have hcb : c = _ := hfun _ _ _ hac1 hab
      subst c
      exact ih _ (Relation.TransGen.single hab) hca
    · have hdb : d = _ := hfun _ _ _ had hab
      subst d
      exact ih c (Relation.TransGen.trans hca (Relation.TransGen.single hab)) hdc

/-- Irreflexivity of $R_{\mathsf{H}}$ in any $\mathcal{L}_{\mathsf{TLAE}}$-frame. -/
theorem QuasiFrame.IsTLAEFrame.irrefl_relHist {F : QuasiFrame Act Agent W} (hF : F.IsTLAEFrame)
    (w : W) : ¬ F.relHist w w := by
  intro hww
  rcases hF.pA13 w with hno | ⟨u, hwu, hu⟩
  · exact hno w hww
  · have hu' : ∀ z, ¬ F.relPastBox u z := fun z huz ↦
      hu z ((hF.pA9_14 u z).2 (Relation.TransGen.single huz))
    exact transGen_no_cycle_of_terminal hF.pA12 ((hF.pA9_14 w u).1 hwu) hu' w
      ((hF.pA9_14 w w).1 hww) ((hF.pA9_14 w w).1 hww)

/-- Irreflexivity of $R_{\blacksquare}$ in any $\mathcal{L}_{\mathsf{TLAE}}$-frame. -/
theorem QuasiFrame.IsTLAEFrame.irrefl_relPastBox {F : QuasiFrame Act Agent W}
    (hF : F.IsTLAEFrame) (w : W) : ¬ F.relPastBox w w :=
  fun hww ↦ hF.irrefl_relHist w ((hF.pA9_14 w w).2 (Relation.TransGen.single hww))

/-- Irreflexivity of $R_{\Box}$ in any $\mathcal{L}_{\mathsf{TLAE}}$-frame. -/
theorem QuasiFrame.IsTLAEFrame.irrefl_relBox {F : QuasiFrame Act Agent W} (hF : F.IsTLAEFrame)
    (w : W) : ¬ F.relBox w w :=
  fun hww ↦ hF.irrefl_relPastBox w ((hF.pA10_11 w w).1 hww)

/-- Irreflexivity of $R_{[\mathsf{A}]}$ in any $\mathcal{L}_{\mathsf{TLAE}}$-frame. -/
theorem QuasiFrame.IsTLAEFrame.irrefl_relActBox {F : QuasiFrame Act Agent W}
    (hF : F.IsTLAEFrame) (w : W) : ¬ F.relActBox w w :=
  fun hww ↦ hF.irrefl_relBox w (hF.pA4 w w hww)

/-- Every $\mathcal{L}_{\mathsf{TLAE}}$-frame is irreflexive with respect to all four
accessibility relations. -/
theorem QuasiFrame.IsTLAEFrame.irreflexive {F : QuasiFrame Act Agent W} (hF : F.IsTLAEFrame)
    (w : W) :
    ¬ F.relPastBox w w ∧ ¬ F.relBox w w ∧ ¬ F.relHist w w ∧ ¬ F.relActBox w w :=
  ⟨hF.irrefl_relPastBox w, hF.irrefl_relBox w, hF.irrefl_relHist w, hF.irrefl_relActBox w⟩

private theorem transGen_transGen_imp {α : Type w} {R : α → α → Prop} {x y : α}
    (h : Relation.TransGen (Relation.TransGen R) x y) : Relation.TransGen R x y := by
  induction h with | single hxy => exact hxy | tail _ hbc ih => exact ih.trans hbc

private theorem transGen_rev {α : Type w} {R S : α → α → Prop}
    (hrev : ∀ a b, R a b → S b a) {x y : α} (h : Relation.TransGen R x y) :
    Relation.TransGen S y x := by
  induction h with
  | single hxy => exact Relation.TransGen.single (hrev _ _ hxy)
  | tail _ hbc ih => exact (Relation.TransGen.single (hrev _ _ hbc)).trans ih

private theorem transGen_mono {α : Type w} {R S : α → α → Prop}
    (hmono : ∀ a b, R a b → S a b) {x y : α} (h : Relation.TransGen R x y) :
    Relation.TransGen S x y := by
  induction h with
  | single hxy => exact Relation.TransGen.single (hmono _ _ hxy)
  | tail _ hbc ih => exact ih.tail (hmono _ _ hbc)

/-- Acyclicity of $R_{\blacksquare}$ in any $\mathcal{L}_{\mathsf{TLAE}}$-frame. -/
theorem QuasiFrame.IsTLAEFrame.acyclic_relPastBox {F : QuasiFrame Act Agent W}
    (hF : F.IsTLAEFrame) : Std.Irrefl (Relation.TransGen F.relPastBox) :=
  ⟨fun w hww ↦ hF.irrefl_relHist w ((hF.pA9_14 w w).2 hww)⟩

/-- Acyclicity of $R_{\mathsf{H}}$ in any $\mathcal{L}_{\mathsf{TLAE}}$-frame. -/
theorem QuasiFrame.IsTLAEFrame.acyclic_relHist {F : QuasiFrame Act Agent W} (hF : F.IsTLAEFrame) :
    Std.Irrefl (Relation.TransGen F.relHist) :=
  ⟨fun w hww ↦ hF.acyclic_relPastBox.irrefl w
    (transGen_transGen_imp (transGen_mono (fun a b hab ↦ (hF.pA9_14 a b).1 hab) hww))⟩

/-- Acyclicity of $R_{\Box}$ in any $\mathcal{L}_{\mathsf{TLAE}}$-frame. -/
theorem QuasiFrame.IsTLAEFrame.acyclic_relBox {F : QuasiFrame Act Agent W} (hF : F.IsTLAEFrame) :
    Std.Irrefl (Relation.TransGen F.relBox) :=
  ⟨fun w hww ↦ hF.acyclic_relPastBox.irrefl w
    (transGen_rev (fun a b hab ↦ (hF.pA10_11 a b).1 hab) hww)⟩

/-- Acyclicity of $R_{[\mathsf{A}]}$ in any $\mathcal{L}_{\mathsf{TLAE}}$-frame. -/
theorem QuasiFrame.IsTLAEFrame.acyclic_relActBox {F : QuasiFrame Act Agent W}
    (hF : F.IsTLAEFrame) : Std.Irrefl (Relation.TransGen F.relActBox) :=
  ⟨fun w hww ↦ hF.acyclic_relBox.irrefl w
    (transGen_mono (fun a b hab ↦ hF.pA4 a b hab) hww)⟩

/-- All four accessibility relations of an $\mathcal{L}_{\mathsf{TLAE}}$-frame are acyclic. -/
theorem QuasiFrame.IsTLAEFrame.acyclic {F : QuasiFrame Act Agent W} (hF : F.IsTLAEFrame) :
    Std.Irrefl (Relation.TransGen F.relPastBox) ∧
      Std.Irrefl (Relation.TransGen F.relBox) ∧
      Std.Irrefl (Relation.TransGen F.relHist) ∧
      Std.Irrefl (Relation.TransGen F.relActBox) :=
  ⟨hF.acyclic_relPastBox, hF.acyclic_relBox, hF.acyclic_relHist, hF.acyclic_relActBox⟩

end Semantics

/-! ## Hilbert Axiomatization, Soundness, and Consistency -/

section ProofTheory

variable {Act : Type u} {Agent : Type v}

/-- A formula is a classical propositional tautology iff it evaluates to `true` under every
Boolean assignment respecting negation and material implication. -/
def Formula.IsPropTautology (φ : Formula Act Agent) : Prop :=
  ∀ b : Formula Act Agent → Bool,
    (∀ ψ, b (.neg ψ) = !b ψ) →
    (∀ ψ χ, b (.imp ψ χ) = (!b ψ || b χ)) →
    b φ = true

theorem Formula.isPropTautology_def (φ : Formula Act Agent) :
    φ.IsPropTautology =
      ∀ b : Formula Act Agent → Bool,
        (∀ ψ, b (.neg ψ) = !b ψ) →
        (∀ ψ χ, b (.imp ψ χ) = (!b ψ || b χ)) →
        b φ = true := Formula.IsPropTautology.eq_1 φ

@[simp] theorem Formula.isPropTautology_iff (φ : Formula Act Agent) :
    φ.IsPropTautology ↔
      ∀ b : Formula Act Agent → Bool,
        (∀ ψ, b (.neg ψ) = !b ψ) →
        (∀ ψ χ, b (.imp ψ χ) = (!b ψ || b χ)) →
        b φ = true := by simp [Formula.IsPropTautology]

/-- Axiom schemes `A0`–`A14` of the logic $\mathcal{L}_{\mathsf{TLAE}}$. -/
inductive IsAxiom : Formula Act Agent → Prop
  | a0 {φ : Formula Act Agent} (h : φ.IsPropTautology) : IsAxiom φ
  | a1 (φ ψ : Formula Act Agent) :
      IsAxiom (.imp (.box (.imp φ ψ)) (.imp (.box φ) (.box ψ)))
  | a2 (φ ψ : Formula Act Agent) :
      IsAxiom (.imp (.actBox (.imp φ ψ)) (.imp (.actBox φ) (.actBox ψ)))
  | a3 (φ : Formula Act Agent) : IsAxiom (.imp (.actDia φ) (.actBox φ))
  | a4 (φ : Formula Act Agent) : IsAxiom (.imp (.box φ) (.actBox φ))
  | a5 (l : List (Agent × ActionType Act)) (hne : l ≠ [])
      (hnodup : (l.map Prod.fst).Nodup) :
      IsAxiom (.imp (.conjList (l.map fun p ↦ .dia (translateAct p.1 p.2)))
        (.dia (.conjList (l.map fun p ↦ translateAct p.1 p.2))))
  | a6 (α : Agent) : IsAxiom (.imp (.dia (.expWitness α)) (.dia (.neg (.expWitness α))))
  | a7 (φ ψ : Formula Act Agent) :
      IsAxiom (.imp (.histBox (.imp φ ψ)) (.imp (.histBox φ) (.histBox ψ)))
  | a8 (φ ψ : Formula Act Agent) :
      IsAxiom (.imp (.pastBox (.imp φ ψ)) (.imp (.pastBox φ) (.pastBox ψ)))
  | a9 (φ : Formula Act Agent) :
      IsAxiom (.iff (.histBox φ) (.and (.pastBox φ) (.pastBox (.histBox φ))))
  | a10 (φ : Formula Act Agent) : IsAxiom (.imp φ (.box (.pastDia φ)))
  | a11 (φ : Formula Act Agent) : IsAxiom (.imp φ (.pastBox (.dia φ)))
  | a12 (φ : Formula Act Agent) : IsAxiom (.imp (.pastDia φ) (.pastBox φ))
  | a13 : IsAxiom (.or (.histBox .bot) (.histDia (.histBox .bot)))
  | a14 (φ : Formula Act Agent) :
      IsAxiom (.imp (.histBox (.imp φ (.pastBox φ))) (.imp (.pastBox φ) (.histBox φ)))

/-- Theoremhood $\vdash \phi$ in $\mathcal{L}_{\mathsf{TLAE}}$ generated by axioms `A0`–`A14` and
inference rules `R0` (`mp`), `R1` (`necBox`), and `R2` (`necHist`). -/
inductive Provable : Formula Act Agent → Prop
  | ax {φ : Formula Act Agent} (h : IsAxiom φ) : Provable φ
  | mp {φ ψ : Formula Act Agent} (hφ : Provable φ) (himp : Provable (.imp φ ψ)) : Provable ψ
  | necBox {φ : Formula Act Agent} (hφ : Provable φ) : Provable (.box φ)
  | necHist {φ : Formula Act Agent} (hφ : Provable φ) : Provable (.histBox φ)

/-- Derivable necessitation rule $\phi / [\mathsf{A}] \phi$ via `R1`, `A4`, and `R0`. -/
theorem Provable.necActBox {φ : Formula Act Agent} (hφ : Provable φ) : Provable (.actBox φ) :=
  .mp (.necBox hφ) (.ax (.a4 φ))

/-- Derivable necessitation rule $\phi / \blacksquare \phi$ via `R2`, `A9`, `A0`, and `R0`. -/
theorem Provable.necPastBox {φ : Formula Act Agent} (hφ : Provable φ) : Provable (.pastBox φ) := by
  have htaut :
      (Formula.imp (.iff (.histBox φ) (.and (.pastBox φ) (.pastBox (.histBox φ))))
        (.imp (.histBox φ) (.pastBox φ))).IsPropTautology := by
    intro b hb_neg hb_imp
    simp only [Formula.iff_def, Formula.and_def, hb_imp, hb_neg]
    cases b (.histBox φ) <;> cases b (.pastBox φ) <;> cases b (.pastBox (.histBox φ)) <;> rfl
  exact .mp (.necHist hφ) (.mp (.ax (.a9 φ)) (.ax (.a0 htaut)))

/-- Syntactic derivability $\Gamma \vdash \psi$ from a set of premises $\Gamma$. -/
def Derivable (Γ : Set (Formula Act Agent)) (ψ : Formula Act Agent) : Prop :=
  ∃ l : List (Formula Act Agent), (∀ φ ∈ l, φ ∈ Γ) ∧ Provable (.imp (.conjList l) ψ)

theorem derivable_def (Γ : Set (Formula Act Agent)) (ψ : Formula Act Agent) :
    Derivable Γ ψ =
      ∃ l : List (Formula Act Agent), (∀ φ ∈ l, φ ∈ Γ) ∧ Provable (.imp (.conjList l) ψ) :=
  Derivable.eq_1 Γ ψ

@[simp] theorem derivable_iff (Γ : Set (Formula Act Agent)) (ψ : Formula Act Agent) :
    Derivable Γ ψ ↔
      ∃ l : List (Formula Act Agent), (∀ φ ∈ l, φ ∈ Γ) ∧ Provable (.imp (.conjList l) ψ) := by
  simp [Derivable]

/-- Derivability from the empty premise set coincides with theoremhood. -/
theorem derivable_empty_iff (ψ : Formula Act Agent) :
    Derivable (∅ : Set (Formula Act Agent)) ψ ↔ Provable ψ := by
  constructor
  · rintro ⟨l, hl, hp⟩
    cases l with
    | nil =>
      have htop : (Formula.top : Formula Act Agent).IsPropTautology := by
        intro b _ hb_imp
        simp only [Formula.top_def, hb_imp]
        cases b (.var 0) <;> rfl
      exact .mp (.ax (.a0 htop)) hp
    | cons φ _ => exact False.elim (hl φ List.mem_cons_self)
  · intro hp
    refine ⟨[], by simp, ?_⟩
    have htaut : (Formula.imp ψ (.imp .top ψ)).IsPropTautology := by
      intro b _ hb_imp
      simp only [Formula.top_def, hb_imp]
      cases b ψ <;> cases b (.var 0) <;> rfl
    exact .mp hp (.ax (.a0 htaut))

/-- Validity $\models \phi$ across all $\mathcal{L}_{\mathsf{TLAE}}$-models of universe
`max u v`. -/
def Formula.Valid (φ : Formula Act Agent) : Prop :=
  ∀ (W : Type (max u v)) (M : QuasiModel Act Agent W), M.IsTLAEModel → ∀ w : W, M.Satisfies w φ

theorem Formula.valid_def (φ : Formula Act Agent) :
    φ.Valid =
      ∀ (W : Type (max u v)) (M : QuasiModel Act Agent W),
        M.IsTLAEModel → ∀ w : W, M.Satisfies w φ := Formula.Valid.eq_1 φ

@[simp] theorem Formula.valid_iff (φ : Formula Act Agent) :
    φ.Valid ↔
      ∀ (W : Type (max u v)) (M : QuasiModel Act Agent W),
        M.IsTLAEModel → ∀ w : W, M.Satisfies w φ := by simp [Formula.Valid]

private theorem isAxiom_satisfies {W : Type w} {M : QuasiModel Act Agent W} (hM : M.IsTLAEModel)
    {φ : Formula Act Agent} (hax : IsAxiom φ) (x : W) :
    M.Satisfies x φ := by
  classical
  cases hax with
  | a0 h =>
    have hb := h (fun ψ ↦ decide (M.Satisfies x ψ))
      (fun ψ ↦ by by_cases hψ : M.Satisfies x ψ <;> simp [hψ])
      (fun ψ χ ↦ by by_cases hψ : M.Satisfies x ψ <;> simp [hψ])
    exact of_decide_eq_true hb
  | a1 φ ψ => intro h1 h2 v hxv; exact h1 v hxv (h2 v hxv)
  | a2 φ ψ => intro h1 h2 v hxv; exact h1 v hxv (h2 v hxv)
  | a3 φ =>
    simp only [QuasiModel.satisfies_imp, QuasiModel.satisfies_actDia, QuasiModel.satisfies_actBox]
    rintro ⟨u, hxu, hu⟩ v hxv; rw [← hM.pA3 x u v hxu hxv]; exact hu
  | a4 φ => intro h v hxv; exact h v (hM.pA4 x v hxv)
  | a5 l hne hnodup =>
    intro h
    simp only [QuasiModel.satisfies_conjList, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, QuasiModel.satisfies_dia, QuasiModel.satisfies_translateAct_iff]
      at h ⊢
    obtain ⟨v, hxv, hv⟩ := hM.pA5 x l hne hnodup h
    exact ⟨v, hxv, hv⟩
  | a6 α =>
    simp only [QuasiModel.satisfies_imp, QuasiModel.satisfies_dia, QuasiModel.satisfies_neg]
    rintro ⟨v, hxv, hv⟩; obtain ⟨u, hxu, hu⟩ := hM.pA6 x α ⟨v, hxv, hv⟩; exact ⟨u, hxu, hu⟩
  | a7 φ ψ => intro h1 h2 v hxv; exact h1 v hxv (h2 v hxv)
  | a8 φ ψ => intro h1 h2 v hxv; exact h1 v hxv (h2 v hxv)
  | a9 φ =>
    simp only [QuasiModel.satisfies_iff, QuasiModel.satisfies_histBox, QuasiModel.satisfies_and,
      QuasiModel.satisfies_pastBox]
    constructor
    · intro hx
      refine ⟨fun v hxv ↦ hx v ((hM.pA9_14 x v).2 (Relation.TransGen.single hxv)), ?_⟩
      intro v hxv z hvz
      exact hx z ((hM.pA9_14 x z).2 (Relation.TransGen.head hxv ((hM.pA9_14 v z).1 hvz)))
    · rintro ⟨h1, h2⟩ v hxv
      rcases transGen_first_step ((hM.pA9_14 x v).1 hxv) with hxv1 | ⟨u, hxu, huv⟩
      · exact h1 v hxv1
      · exact h2 u hxu v ((hM.pA9_14 u v).2 huv)
  | a10 φ =>
    simp only [QuasiModel.satisfies_imp, QuasiModel.satisfies_box, QuasiModel.satisfies_pastDia]
    intro hx v hxv; exact ⟨x, (hM.pA10_11 x v).1 hxv, hx⟩
  | a11 φ =>
    simp only [QuasiModel.satisfies_imp, QuasiModel.satisfies_pastBox, QuasiModel.satisfies_dia]
    intro hx v hxv; exact ⟨x, (hM.pA10_11 v x).2 hxv, hx⟩
  | a12 φ =>
    simp only [QuasiModel.satisfies_imp, QuasiModel.satisfies_pastDia, QuasiModel.satisfies_pastBox]
    rintro ⟨u, hxu, hu⟩ v hxv; rw [← hM.pA12 x u v hxu hxv]; exact hu
  | a13 =>
    simp only [QuasiModel.satisfies_or, QuasiModel.satisfies_histBox, QuasiModel.satisfies_bot,
      QuasiModel.satisfies_histDia]
    rcases hM.pA13 x with hno | ⟨u, hxu, hu⟩
    · exact Or.inl (fun v hxv ↦ hno v hxv)
    · exact Or.inr ⟨u, hxu, fun z huz ↦ hu z huz⟩
  | a14 φ =>
    simp only [QuasiModel.satisfies_imp, QuasiModel.satisfies_histBox, QuasiModel.satisfies_pastBox]
    intro hind hbox z hxz
    have hxz' : Relation.TransGen M.relPastBox x z := (hM.pA9_14 x z).1 hxz
    refine Relation.TransGen.head_induction_on hxz'
      (fun haz _ hbox_a ↦ hbox_a z haz)
      (fun {a b} hab _ ih hind_a hbox_a ↦ ?_) hind hbox
    have hb_phi : M.Satisfies b φ := hbox_a b hab
    have ha_hist_b : M.relHist a b := (hM.pA9_14 a b).2 (Relation.TransGen.single hab)
    have hb_box : ∀ y, M.relPastBox b y → M.Satisfies y φ := hind_a b ha_hist_b hb_phi
    have hind_b : ∀ y, M.relHist b y → M.Satisfies y φ → ∀ w, M.relPastBox y w → M.Satisfies w φ :=
      fun y hby ↦ hind_a y ((hM.pA9_14 a y).2 (Relation.TransGen.head hab ((hM.pA9_14 b y).1 hby)))
    exact ih hind_b hb_box

/-- Soundness of $\mathcal{L}_{\mathsf{TLAE}}$ at every state of any universe-polymorphic
$\mathcal{L}_{\mathsf{TLAE}}$-model. -/
theorem Provable.satisfies {W : Type w} {M : QuasiModel Act Agent W} (hM : M.IsTLAEModel)
    {φ : Formula Act Agent} (hφ : Provable φ) (x : W) : M.Satisfies x φ := by
  induction hφ generalizing x with
  | ax hax => exact isAxiom_satisfies hM hax x
  | mp _ _ ih1 ih2 => exact ih2 x (ih1 x)
  | necBox _ ih => exact fun v _ ↦ ih v
  | necHist _ ih => exact fun v _ ↦ ih v

/-- Soundness theorem: every theorem of $\mathcal{L}_{\mathsf{TLAE}}$ is valid across all
$\mathcal{L}_{\mathsf{TLAE}}$-models. -/
theorem soundness {φ : Formula Act Agent} (hφ : Provable φ) : φ.Valid :=
  fun _ _ hM w ↦ hφ.satisfies hM w

end ProofTheory

/-- The canonical $\mathbb{N}$-chain $\mathcal{L}_{\mathsf{TLAE}}$-frame used to witness
consistency. -/
def natChainFrame (Act : Type u) (Agent : Type v) : QuasiFrame Act Agent ℕ where
  actSet := fun _ _ ↦ ∅
  expSet := fun _ ↦ ∅
  relBox := fun i j ↦ j = i + 1
  relActBox := fun i j ↦ j = i + 1
  relPastBox := fun i j ↦ i = j + 1
  relHist := Relation.TransGen (fun i j ↦ i = j + 1)

@[simp] theorem natChainFrame_actSet (Act : Type u) (Agent : Type v) (α : Agent) (δ : Act) :
    (natChainFrame Act Agent).actSet α δ = ∅ := by simp [natChainFrame]

@[simp] theorem natChainFrame_expSet (Act : Type u) (Agent : Type v) (α : Agent) :
    (natChainFrame Act Agent).expSet α = ∅ := by simp [natChainFrame]

@[simp] theorem natChainFrame_relBox (Act : Type u) (Agent : Type v) (i j : ℕ) :
    (natChainFrame Act Agent).relBox i j ↔ j = i + 1 := by simp [natChainFrame]

@[simp] theorem natChainFrame_relActBox (Act : Type u) (Agent : Type v) (i j : ℕ) :
    (natChainFrame Act Agent).relActBox i j ↔ j = i + 1 := by simp [natChainFrame]

@[simp] theorem natChainFrame_relPastBox (Act : Type u) (Agent : Type v) (i j : ℕ) :
    (natChainFrame Act Agent).relPastBox i j ↔ i = j + 1 := by simp [natChainFrame]

@[simp] theorem natChainFrame_relHist (Act : Type u) (Agent : Type v) (i j : ℕ) :
    (natChainFrame Act Agent).relHist i j ↔
      Relation.TransGen (fun a b : ℕ ↦ a = b + 1) i j := by simp [natChainFrame]

/-- The canonical $\mathbb{N}$-chain $\mathcal{L}_{\mathsf{TLAE}}$-model with empty propositional
valuation. -/
def natChainModel (Act : Type u) (Agent : Type v) : QuasiModel Act Agent ℕ where
  toQuasiFrame := natChainFrame Act Agent
  val := fun _ ↦ ∅

@[simp] theorem natChainModel_toQuasiFrame (Act : Type u) (Agent : Type v) :
    (natChainModel Act Agent).toQuasiFrame = natChainFrame Act Agent := by simp [natChainModel]

@[simp] theorem natChainModel_val (Act : Type u) (Agent : Type v) (k : ℕ) :
    (natChainModel Act Agent).val k = ∅ := by simp [natChainModel]

private theorem natChain_relHist_lt {i j : ℕ}
    (h : Relation.TransGen (fun a b : ℕ ↦ a = b + 1) i j) : j < i := by
  induction h with | single hij => omega | tail _ hbc ih => omega

private theorem natChain_relHist_succ_zero (k : ℕ) :
    Relation.TransGen (fun a b : ℕ ↦ a = b + 1) (k + 1) 0 := by
  induction k with | zero => exact Relation.TransGen.single rfl | succ k ih => exact .head rfl ih

/-- The $\mathbb{N}$-chain frame satisfies all $\mathcal{L}_{\mathsf{TLAE}}$-frame conditions. -/
theorem natChainFrame_isTLAEFrame (Act : Type u) (Agent : Type v) :
    (natChainFrame Act Agent).IsTLAEFrame where
  pA3 _ _ _ hu hv := by simp only [natChainFrame_relActBox] at hu hv; exact hu.trans hv.symm
  pA4 _ _ hu := by simp only [natChainFrame_relActBox, natChainFrame_relBox] at hu ⊢; exact hu
  pA5 w l hne _ hall := by
    obtain ⟨u, hwu, _⟩ := hall (l.head hne) (List.head_mem hne)
    refine ⟨u, hwu, fun p hp ↦ ?_⟩
    obtain ⟨u', hwu', hu'⟩ := hall p hp
    simp only [natChainFrame_relBox] at hwu hwu'
    have huu' : u = u' := hwu.trans hwu'.symm
    rwa [huu']
  pA6 := by rintro w α ⟨v, _, hv⟩; simp at hv
  pA10_11 _ _ := by simp only [natChainFrame_relBox, natChainFrame_relPastBox]
  pA12 _ _ _ hu hv := by simp only [natChainFrame_relPastBox] at hu hv; omega
  pA9_14 _ _ := by
    simp only [natChainFrame_relHist]
    exact ⟨transGen_mono fun a b h ↦ (natChainFrame_relPastBox Act Agent a b).2 h,
      transGen_mono fun a b h ↦ (natChainFrame_relPastBox Act Agent a b).1 h⟩
  pA13 w := by
    cases w with
    | zero =>
      left; intro v hv; simp only [natChainFrame_relHist] at hv
      have hlt := natChain_relHist_lt hv; omega
    | succ k =>
      right; refine ⟨0, ?_, fun z hz ↦ ?_⟩
      · simp only [natChainFrame_relHist]; exact natChain_relHist_succ_zero k
      · simp only [natChainFrame_relHist] at hz; have hlt := natChain_relHist_lt hz; omega

/-- The $\mathbb{N}$-chain model is an $\mathcal{L}_{\mathsf{TLAE}}$-model. -/
theorem natChainModel_isTLAEModel (Act : Type u) (Agent : Type v) :
    (natChainModel Act Agent).IsTLAEModel :=
  natChainFrame_isTLAEFrame Act Agent

/-- Consistency theorem: $\bot$ is not provable in $\mathcal{L}_{\mathsf{TLAE}}$. -/
theorem consistent_logic {Act : Type u} {Agent : Type v} :
    ¬ Provable (Formula.bot : Formula Act Agent) := by
  intro hbot
  have hsat := hbot.satisfies (natChainModel_isTLAEModel Act Agent) 0
  simp at hsat

end Papers.arxiv_2209_02287
