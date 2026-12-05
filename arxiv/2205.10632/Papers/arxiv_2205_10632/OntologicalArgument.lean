module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip D. Jevtić, Slobodan Vujošević, "Logic
   of the Ontological Argument", arXiv:2205.10632, https://arxiv.org/abs/2205.10632v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.Correspondence
public import Mathlib.Data.Fin.Basic
public import Mathlib.Logic.Function.Basic

/-!
# Necessitation in Gödel's Ontological Argument

This module formalizes the modal-logical analysis of Anselm's principle and Gödel's second-order
$\mathrm{S5}$ ontological argument from Filip D. Jevtić and Slobodan Vujošević, *Logic of the
Ontological Argument* (`arXiv:2205.10632v1`), under standard Lean axioms:

1. **Propositional general ontological argument and Anselm's principle**: Anselm's principle
   $Q \to \Box Q$ (`anselmPrinciple`), its necessitated form $\Box(Q \to \Box Q)$
   (`necessitatedAnselmPrinciple`), global $\mathrm{S5}$ validity of the inference from
   $\Diamond Q$ and $Q \to \Box Q$ to $\Box Q$, a two-world $\mathrm{S5}$ local countermodel,
   local sufficiency of $\Box(Q \to \Box Q)$, and the exact $\mathrm{S5}$ equivalence
   $\Box(Q \to \Box Q) \leftrightarrow (\Diamond Q \to \Box Q)$ establishing minimality.
2. **Predicate-level analysis of Gödel's three steps**: global validity and local countermodel for
   the transition from $\forall x\, (G(x) \to \Box \exists y\, G(y))$ through
   $\exists x\, G(x) \to \Box \exists y\, G(y)$,
   $\Diamond \exists x\, G(x) \to \Diamond \Box \exists y\, G(y)$, and
   $\Diamond \exists x\, G(x) \to \Box \exists y\, G(y)$ to $\Box \exists y\, G(y)$.
3. **Second-order $\mathrm{S5}$ modal logic and Gödel's full ontological proof**: syntax
   (`SOPredTerm`, `SOModalFormula`), constant-domain Kripke semantics (`SOKripkeModel`), sound
   global and two-part Fitting–Mendelsohn Hilbert calculi (`SOGlobalDerivable`,
   `SOTwoPartDerivable`, `SOLocalDerivable`), the general $\mathrm{S5}$ necessitation-transfer
   theorem from closed global premises $\Gamma$ to $\Box \Gamma$, syntactic derivations of Gödel's
   lemmas, steps, and $\Box \exists y\, G(y)$ globally from `godelAxiomSet` and locally from
   `necessitatedGodelAxiomSet`, multi-world/multi-individual consistency, and local unprovability
   from unnecessitated `godelAxiomSet`.

## Main declarations

- Propositional analysis: `anselmPrinciple`, `necessitatedAnselmPrinciple`,
  `generalOntologicalPremises`, `repairedOntologicalPremises`, `s5_general_ontological_global`,
  `s5_general_ontological_local_counterexample`, `s5_repaired_ontological_local`,
  `s5_necessitatedAnselmPrinciple_iff_dia_imp_box`, `s5_repaired_anselm_minimal`.
- Predicate-level steps: `godel_step1_exists_imp_box`, `godel_step2_dia_imp_dia_box_of_box`,
  `godel_step3_dia_imp_box_s5`, `godel_three_steps_global`, `godel_step2_local_counterexample`.
- Second-order $\mathrm{S5}$ and Gödel's argument: `SOPredTerm`, `SOModalFormula`,
  `SOKripkeModel`, `SOGlobalDerivable`, `SOTwoPartDerivable`, `SOLocalDerivable`,
  `soLocalDerivable_soBoxSet_of_soGlobalDerivable`, `godelEssFormula`, `godelAxiomSet`,
  `necessitatedGodelAxiomSet`, `godel_global_derivable_conclusion`,
  `godel_local_derivable_conclusion_of_necessitated`,
  `not_soLocalDerivable_godelAxiomSet_conclusion`,
  `exists_nontrivial_s5_soKripkeModel_godelAxiomSet`.

## Source correspondence

- `main.tex` (`arXiv:2205.10632v1`, Sections 1 and 3, lines 16–28
  and 48–65).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_10632

/-! ### Part 1: Propositional General Ontological Argument and Anselm's Principle -/

section PropositionalOntologicalArgument
universe u w
variable {K : Type u} {W : Type w}

/-- Anselm's principle $Q \to \Box Q$ for a modal formula $Q$. -/
def anselmPrinciple (Q : ModalFormula K) : ModalFormula K := Q.imp Q.box
lemma anselmPrinciple_def (Q : ModalFormula K) : anselmPrinciple Q = Q.imp Q.box := rfl
@[simp, grind =] theorem satisfies_anselmPrinciple_iff {R : SetRel W W} {V : K → Set W} {w : W}
    {Q : ModalFormula K} :
    (anselmPrinciple Q).Satisfies R V w ↔ (Q.Satisfies R V w → Q.box.Satisfies R V w) :=
  ModalFormula.satisfies_imp

/-- Necessitated Anselm principle $\Box(Q \to \Box Q)$. -/
def necessitatedAnselmPrinciple (Q : ModalFormula K) : ModalFormula K := (anselmPrinciple Q).box
lemma necessitatedAnselmPrinciple_def (Q : ModalFormula K) :
    necessitatedAnselmPrinciple Q = (anselmPrinciple Q).box := rfl
@[simp, grind =] theorem satisfies_necessitatedAnselmPrinciple_iff {R : SetRel W W}
    {V : K → Set W} {w : W} {Q : ModalFormula K} :
    (necessitatedAnselmPrinciple Q).Satisfies R V w ↔
      ∀ v : W, (w, v) ∈ R → (Q.Satisfies R V v → Q.box.Satisfies R V v) := by
  simp [necessitatedAnselmPrinciple_def]

/-- Unnecessitated premise set $\{\Diamond Q, Q \to \Box Q\}$ of the general ontological argument.
-/
def generalOntologicalPremises (Q : ModalFormula K) : Set (ModalFormula K) :=
  {Q.dia, anselmPrinciple Q}
lemma generalOntologicalPremises_def (Q : ModalFormula K) :
    generalOntologicalPremises Q = {Q.dia, anselmPrinciple Q} := rfl
@[simp, grind =] theorem mem_generalOntologicalPremises_iff {Q φ : ModalFormula K} :
    φ ∈ generalOntologicalPremises Q ↔ φ = Q.dia ∨ φ = anselmPrinciple Q := by
  simp [generalOntologicalPremises_def]

/-- Repaired premise set $\{\Diamond Q, \Box(Q \to \Box Q)\}$ of the general ontological argument.
-/
def repairedOntologicalPremises (Q : ModalFormula K) : Set (ModalFormula K) :=
  {Q.dia, necessitatedAnselmPrinciple Q}
lemma repairedOntologicalPremises_def (Q : ModalFormula K) :
    repairedOntologicalPremises Q = {Q.dia, necessitatedAnselmPrinciple Q} := rfl
@[simp, grind =] theorem mem_repairedOntologicalPremises_iff {Q φ : ModalFormula K} :
    φ ∈ repairedOntologicalPremises Q ↔ φ = Q.dia ∨ φ = necessitatedAnselmPrinciple Q := by
  simp [repairedOntologicalPremises_def]

/-- Frame validity of $\Box(\varphi \to \psi) \to (\Diamond \varphi \to \Diamond \psi)$. -/
theorem validOnFrame_box_imp_dia_imp_dia (R : SetRel W W) (φ ψ : ModalFormula K) :
    ((φ.imp ψ).box.imp (φ.dia.imp ψ.dia)).ValidOnFrame R := fun V w ↦ by
  simp only [ModalFormula.satisfies_imp, ModalFormula.satisfies_box, ModalFormula.satisfies_dia]
  exact fun hbox ⟨v, hwv, hφ⟩ ↦ ⟨v, hwv, hbox v hwv hφ⟩

/-- Frame validity of the $\mathrm{S5}$ axiom $\Diamond \Box \varphi \to \Box \varphi$ on any
symmetric and transitive Kripke frame $(W, R)$. -/
theorem validOnFrame_dia_box_imp_box_of_isTrans_of_isSymm (R : SetRel W W)
    [R.IsTrans] [R.IsSymm] (φ : ModalFormula K) :
    (φ.box.dia.imp φ.box).ValidOnFrame R := fun V w ↦ by
  simp only [ModalFormula.satisfies_imp, ModalFormula.satisfies_dia, ModalFormula.satisfies_box]
  exact fun ⟨_, hwu, hu⟩ v hwv ↦ hu v (R.trans (R.symm hwu) hwv)

/-- Pointwise idempotence $\Box \varphi \leftrightarrow \Box\Box \varphi$ on any reflexive and
transitive Kripke frame $(W, R)$. -/
theorem satisfies_box_iff_box_box_of_isRefl_of_isTrans (R : SetRel W W)
    [R.IsRefl] [R.IsTrans] (V : K → Set W) (w : W) (φ : ModalFormula K) :
    φ.box.Satisfies R V w ↔ φ.box.box.Satisfies R V w :=
  ⟨fun h ↦ ModalFormula.satisfies_imp.mp
      (ModalFormula.validOnFrame_axiomFour_of_isTrans R φ V w) h,
    fun h ↦ ModalFormula.satisfies_imp.mp
      (ModalFormula.validOnFrame_axiomT_of_isRefl R φ.box V w) h⟩

/-- Global model validity of $Q \to \Box Q$ entails model validity of $\Box(Q \to \Box Q)$. -/
theorem validInModel_necessitatedAnselmPrinciple_of_global {R : SetRel W W} {V : K → Set W}
    {Q : ModalFormula K} (hAnselm : (anselmPrinciple Q).ValidInModel R V) :
    (necessitatedAnselmPrinciple Q).ValidInModel R V := hAnselm.box

/-- Global model validity of $Q \to \Box Q$ entails model validity of
$\Diamond Q \to \Diamond \Box Q$. -/
theorem validInModel_dia_imp_dia_box_of_global {R : SetRel W W} {V : K → Set W}
    {Q : ModalFormula K} (hAnselm : (anselmPrinciple Q).ValidInModel R V) :
    (Q.dia.imp Q.box.dia).ValidInModel R V :=
  ModalFormula.ValidInModel.mp (validOnFrame_box_imp_dia_imp_dia R Q Q.box V)
    (validInModel_necessitatedAnselmPrinciple_of_global hAnselm)

/-- On any symmetric and transitive frame, global model validity of $Q \to \Box Q$ entails model
validity of $\Diamond Q \to \Box Q$. -/
theorem validInModel_dia_imp_box_of_global {R : SetRel W W} [R.IsTrans] [R.IsSymm]
    {V : K → Set W} {Q : ModalFormula K} (hAnselm : (anselmPrinciple Q).ValidInModel R V) :
    (Q.dia.imp Q.box).ValidInModel R V := fun w ↦
  ModalFormula.satisfies_imp.mpr fun hdia ↦
    ModalFormula.satisfies_imp.mp (validOnFrame_dia_box_imp_box_of_isTrans_of_isSymm R Q V w)
      (ModalFormula.satisfies_imp.mp (validInModel_dia_imp_dia_box_of_global hAnselm w) hdia)

/-- On any $\mathrm{S5}$ frame $(W, R)$, global $Q \to \Box Q$ and $\Diamond Q$ at world $w$ entail
both $\Box Q$ and $Q$ at $w$. -/
theorem s5_general_ontological_global_at_world {R : SetRel W W}
    [R.IsRefl] [R.IsTrans] [R.IsSymm] {V : K → Set W} {w : W} {Q : ModalFormula K}
    (hAnselm : (anselmPrinciple Q).ValidInModel R V) (hdia : Q.dia.Satisfies R V w) :
    Q.box.Satisfies R V w ∧ Q.Satisfies R V w := by
  have hbox := ModalFormula.satisfies_imp.mp (validInModel_dia_imp_box_of_global hAnselm w) hdia
  exact ⟨hbox, ModalFormula.satisfies_imp.mp
    (ModalFormula.validOnFrame_axiomT_of_isRefl R Q V w) hbox⟩

/-- Global validity of the general ontological argument in $\mathrm{S5}$. -/
theorem s5_general_ontological_global {R : SetRel W W} [R.IsTrans] [R.IsSymm]
    {V : K → Set W} {Q : ModalFormula K}
    (hPrem : ∀ φ ∈ generalOntologicalPremises Q, φ.ValidInModel R V) :
    Q.box.ValidInModel R V :=
  ModalFormula.ValidInModel.mp
    (validInModel_dia_imp_box_of_global (hPrem (anselmPrinciple Q) (by simp)))
    (hPrem Q.dia (by simp))

/-- Atomic valuation on `Fin 2` making every propositional variable true solely at world `1`. -/
def anselmCountermodelVal (K : Type u) : K → Set (Fin 2) := fun _ ↦ {(1 : Fin 2)}
lemma anselmCountermodelVal_def (K : Type u) :
    anselmCountermodelVal K = fun _ ↦ {(1 : Fin 2)} := rfl
@[simp, grind =] theorem mem_anselmCountermodelVal_iff {k : K} {w : Fin 2} :
    w ∈ anselmCountermodelVal K k ↔ w = 1 := Set.mem_singleton_iff

/-- Two-world $\mathrm{S5}$ Kripke countermodel refuting the unnecessitated local general
ontological argument at world $0$. -/
theorem s5_general_ontological_local_counterexample (k : K) :
    let R : SetRel (Fin 2) (Fin 2) := Set.univ
    let V : K → Set (Fin 2) := anselmCountermodelVal K
    let Q : ModalFormula K := ModalFormula.var k
    R.IsRefl ∧ R.IsTrans ∧ R.IsSymm ∧
      (∀ φ ∈ generalOntologicalPremises Q, φ.Satisfies R V 0) ∧
      ¬ (necessitatedAnselmPrinciple Q).Satisfies R V 0 ∧
      ¬ (Q.dia.imp Q.box.dia).Satisfies R V 0 ∧
      ¬ Q.Satisfies R V 0 ∧ ¬ Q.box.Satisfies R V 0 := by
  refine ⟨⟨fun _ ↦ trivial⟩, ⟨fun _ _ _ _ _ ↦ trivial⟩, ⟨fun _ _ _ ↦ trivial⟩,
    ?_, ?_, ?_, by simp, ?_⟩
  · intro φ hφ; rcases mem_generalOntologicalPremises_iff.mp hφ with rfl | rfl
    · exact ModalFormula.satisfies_dia.mpr ⟨1, trivial, by simp⟩
    · rw [satisfies_anselmPrinciple_iff]; intro h0; simp at h0
  · rw [satisfies_necessitatedAnselmPrinciple_iff]; intro hnec
    have h0 := ModalFormula.satisfies_box.mp (hnec 1 trivial (by simp)) 0 trivial; simp at h0
  · rw [ModalFormula.satisfies_imp]; intro hstep
    obtain ⟨_, -, hu⟩ := ModalFormula.satisfies_dia.mp
      (hstep (ModalFormula.satisfies_dia.mpr ⟨1, trivial, by simp⟩))
    have h0 := ModalFormula.satisfies_box.mp hu 0 trivial; simp at h0
  · rw [ModalFormula.satisfies_box]; intro hbox; have h0 := hbox 0 trivial; simp at h0

/-- Local sufficiency of `repairedOntologicalPremises Q` on any symmetric and transitive frame. -/
theorem s5_repaired_ontological_local {R : SetRel W W} [R.IsTrans] [R.IsSymm]
    {V : K → Set W} {w : W} {Q : ModalFormula K}
    (hPrem : ∀ φ ∈ repairedOntologicalPremises Q, φ.Satisfies R V w) :
    Q.box.Satisfies R V w := by
  have hdiabox := ModalFormula.satisfies_imp.mp
    (ModalFormula.satisfies_imp.mp (validOnFrame_box_imp_dia_imp_dia R Q Q.box V w)
      (hPrem (necessitatedAnselmPrinciple Q) (by simp))) (hPrem Q.dia (by simp))
  exact ModalFormula.satisfies_imp.mp
    (validOnFrame_dia_box_imp_box_of_isTrans_of_isSymm R Q V w) hdiabox

/-- Exact pointwise equivalence $\Box(Q \to \Box Q) \leftrightarrow (\Diamond Q \to \Box Q)$ on
every symmetric and transitive Kripke frame. -/
theorem s5_necessitatedAnselmPrinciple_iff_dia_imp_box {R : SetRel W W} [R.IsTrans] [R.IsSymm]
    (V : K → Set W) (w : W) (Q : ModalFormula K) :
    (necessitatedAnselmPrinciple Q).Satisfies R V w ↔ (Q.dia.imp Q.box).Satisfies R V w := by
  refine ⟨fun hnec ↦ ModalFormula.satisfies_imp.mpr fun hdia ↦ ?_, fun hbridge ↦ ?_⟩
  · refine s5_repaired_ontological_local fun φ hφ ↦ ?_
    rcases mem_repairedOntologicalPremises_iff.mp hφ with rfl | rfl <;> assumption
  · rw [satisfies_necessitatedAnselmPrinciple_iff]
    intro v hwv hvQ; rw [ModalFormula.satisfies_box]; intro u hvu
    have hbox := ModalFormula.satisfies_imp.mp hbridge
      (ModalFormula.satisfies_dia.mpr ⟨v, hwv, hvQ⟩)
    exact ModalFormula.satisfies_box.mp hbox u (R.trans hwv hvu)

/-- Minimality of $\Box(Q \to \Box Q)$ among local bridges from $\Diamond Q$ to $\Box Q$ in
$\mathrm{S5}$. -/
theorem s5_repaired_anselm_minimal {R : SetRel W W} [R.IsTrans] [R.IsSymm]
    {V : K → Set W} {Q Ψ : ModalFormula K}
    (hBridge : ∀ w : W, Q.dia.Satisfies R V w → Ψ.Satisfies R V w → Q.box.Satisfies R V w)
    (w : W) (hΨ : Ψ.Satisfies R V w) :
    (necessitatedAnselmPrinciple Q).Satisfies R V w :=
  (s5_necessitatedAnselmPrinciple_iff_dia_imp_box V w Q).mpr
    (ModalFormula.satisfies_imp.mpr fun hdia ↦ hBridge w hdia hΨ)

end PropositionalOntologicalArgument

/-! ### Part 2: Predicate-Level Semantic Analysis of Gödel's Three Steps -/

section PredicateThreeSteps
universe w d
variable {W : Type w} {D : Type d}

/-- First step of Gödel's transition: $\forall x,\, G(x) \to \Box \exists y\, G(y)$ is equivalent at
$w$ to $(\exists x\, G(x)) \to \Box \exists y\, G(y)$. -/
theorem godel_step1_exists_imp_box (R : SetRel W W) (G : W → Set D) (w : W) :
    (∀ x : D, x ∈ G w → ∀ v : W, (w, v) ∈ R → ∃ y : D, y ∈ G v) ↔
      ((∃ x : D, x ∈ G w) → ∀ v : W, (w, v) ∈ R → ∃ y : D, y ∈ G v) :=
  ⟨fun h ⟨x, hx⟩ ↦ h x hx, fun h x hx ↦ h ⟨x, hx⟩⟩

/-- Second step of Gödel's transition under necessitated (or global) validity:
$\Box((\exists x\, G(x)) \to \Box \exists y\, G(y))$ at $w$ entails
$\Diamond \exists x\, G(x) \to \Diamond \Box \exists y\, G(y)$ at $w$. -/
theorem godel_step2_dia_imp_dia_box_of_box {R : SetRel W W} {G : W → Set D} {w : W}
    (hbox : ∀ u : W, (w, u) ∈ R →
      ((∃ x : D, x ∈ G u) → ∀ v : W, (u, v) ∈ R → ∃ y : D, y ∈ G v))
    (hdia : ∃ u : W, (w, u) ∈ R ∧ ∃ x : D, x ∈ G u) :
    ∃ u : W, (w, u) ∈ R ∧ ∀ v : W, (u, v) ∈ R → ∃ y : D, y ∈ G v :=
  let ⟨u, hwu, hex⟩ := hdia; ⟨u, hwu, hbox u hwu hex⟩

/-- Third step of Gödel's transition in $\mathrm{S5}$: $\Diamond \Box \exists y\, G(y)$ at $w$
entails $\Box \exists y\, G(y)$ at $w$. -/
theorem godel_step3_dia_imp_box_s5 {R : SetRel W W} [R.IsTrans] [R.IsSymm]
    {G : W → Set D} {w : W}
    (hdiabox : ∃ u : W, (w, u) ∈ R ∧ ∀ v : W, (u, v) ∈ R → ∃ y : D, y ∈ G v) :
    ∀ v : W, (w, v) ∈ R → ∃ y : D, y ∈ G v :=
  let ⟨_, hwu, hu⟩ := hdiabox; fun v hwv ↦ hu v (R.trans (R.symm hwu) hwv)

/-- Global predicate-level validity of Gödel's three-step transition in $\mathrm{S5}$. -/
theorem godel_three_steps_global {R : SetRel W W} [R.IsTrans] [R.IsSymm]
    {G : W → Set D} {w : W}
    (hGlobal : ∀ (u : W) (x : D), x ∈ G u → ∀ v : W, (u, v) ∈ R → ∃ y : D, y ∈ G v)
    (hdia : ∃ u : W, (w, u) ∈ R ∧ ∃ x : D, x ∈ G u) :
    ∀ v : W, (w, v) ∈ R → ∃ y : D, y ∈ G v :=
  godel_step3_dia_imp_box_s5 <|
    godel_step2_dia_imp_dia_box_of_box
      (fun u _ ↦ (godel_step1_exists_imp_box R G u).mp (hGlobal u)) hdia

/-- Two-world $\mathrm{S5}$ countermodel refuting the local second step of Gödel's transition at
world $0$. -/
theorem godel_step2_local_counterexample :
    let R : SetRel (Fin 2) (Fin 2) := Set.univ
    let G : Fin 2 → Set Unit := fun w ↦ if w = 1 then Set.univ else ∅
    R.IsRefl ∧ R.IsTrans ∧ R.IsSymm ∧
      (∀ x : Unit, x ∈ G 0 → ∀ v : Fin 2, (0, v) ∈ R → ∃ y : Unit, y ∈ G v) ∧
      ((∃ x : Unit, x ∈ G 0) → ∀ v : Fin 2, (0, v) ∈ R → ∃ y : Unit, y ∈ G v) ∧
      (∃ u : Fin 2, (0, u) ∈ R ∧ ∃ x : Unit, x ∈ G u) ∧
      ¬ (∃ u : Fin 2, (0, u) ∈ R ∧ ∀ v : Fin 2, (u, v) ∈ R → ∃ y : Unit, y ∈ G v) ∧
      ¬ (∀ v : Fin 2, (0, v) ∈ R → ∃ y : Unit, y ∈ G v) := by
  refine ⟨⟨fun _ ↦ trivial⟩, ⟨fun _ _ _ _ _ ↦ trivial⟩, ⟨fun _ _ _ ↦ trivial⟩,
    fun _ hx ↦ by simp at hx, fun ⟨_, hx⟩ ↦ by simp at hx,
    ⟨1, trivial, (), by simp⟩, ?_, ?_⟩
  · rintro ⟨_, -, hu⟩; obtain ⟨_, hy⟩ := hu 0 trivial; simp at hy
  · intro hbox; obtain ⟨_, hy⟩ := hbox 0 trivial; simp at hy

end PredicateThreeSteps

/-! ### Part 3: Second-Order S5 Modal Logic (Syntax, Semantics, and Two-Part Calculus) -/

/-- Unary predicate terms of the second-order modal language of Gödel's ontological argument. -/
inductive SOPredTerm : Type
  /-- Unary property variable $\varphi_p$ indexed by $p \in \mathbb{N}$. -/
  | var (p : ℕ) : SOPredTerm
  /-- Negated unary property $\neg P$ ($\lambda x.\, \neg P(x)$). -/
  | neg (P : SOPredTerm) : SOPredTerm
  /-- Distinguished unary predicate constant $G$ ("is a godlike being"). -/
  | godlike : SOPredTerm
  /-- Distinguished unary predicate constant $NE$ ("necessarily exists"). -/
  | necExist : SOPredTerm
  deriving DecidableEq

namespace SOPredTerm
/-- Default unary predicate term `godlike`. -/
instance instInhabited : Inhabited SOPredTerm := ⟨.godlike⟩

/-- Strict upper bound on all property-variable indices occurring in unary predicate term `P`. -/
@[simp, grind =] def predVarBound : SOPredTerm → ℕ
  | .var p => p + 1 | .neg P => predVarBound P | .godlike => 0 | .necExist => 0

/-- Boolean test checking whether property variable $p$ occurs in unary predicate term `P`. -/
@[simp, grind =] def hasPredVar (p : ℕ) : SOPredTerm → Bool
  | .var q => q == p | .neg P => hasPredVar p P | .godlike => false | .necExist => false

/-- Every property variable $q \ge P.\mathrm{predVarBound}$ is absent from `P`. -/
theorem hasPredVar_eq_false_of_le {P : SOPredTerm} {q : ℕ} (hq : P.predVarBound ≤ q) :
    P.hasPredVar q = false := by
  induction P with
  | var p => simp only [predVarBound] at hq; simp only [hasPredVar, beq_eq_false_iff_ne]; omega
  | neg _ ih => exact ih hq
  | godlike | necExist => rfl

/-- Substitution `substPred p Q P` replacing property variable $p$ in `P` by predicate term `Q`. -/
@[simp, grind =] def substPred (p : ℕ) (Q : SOPredTerm) : SOPredTerm → SOPredTerm
  | .var q => if q = p then Q else .var q | .neg P => .neg (substPred p Q P)
  | .godlike => .godlike | .necExist => .necExist
end SOPredTerm

/-- Formulas of second-order modal logic over unary predicate terms `SOPredTerm`, countable
individual and property variables, and the second-order positivity predicate $\mathcal{P}$. -/
inductive SOModalFormula : Type
  /-- Falsum $\bot$. -/
  | bot : SOModalFormula
  /-- Material implication $A \to B$. -/
  | imp (A B : SOModalFormula) : SOModalFormula
  /-- Necessity $\Box A$. -/
  | box (A : SOModalFormula) : SOModalFormula
  /-- Unary predication $P(x)$ of predicate term `P` at individual variable $x$. -/
  | app (P : SOPredTerm) (x : ℕ) : SOModalFormula
  /-- Second-order positivity atom $\mathcal{P}(P)$ ("property $P$ is positive"). -/
  | pos (P : SOPredTerm) : SOModalFormula
  /-- Universal quantification $\forall x\, A$ over individuals. -/
  | forallInd (x : ℕ) (A : SOModalFormula) : SOModalFormula
  /-- Universal quantification $\forall \varphi_p\, A$ over intensional unary properties. -/
  | forallPred (p : ℕ) (A : SOModalFormula) : SOModalFormula
  deriving DecidableEq

namespace SOModalFormula
/-- Default second-order modal formula $\bot$. -/
instance instInhabited : Inhabited SOModalFormula := ⟨.bot⟩
/-- Classical negation $\neg A := A \to \bot$. -/
def neg (A : SOModalFormula) : SOModalFormula := A.imp .bot
lemma neg_def (A : SOModalFormula) : A.neg = A.imp .bot := rfl
/-- Verum $\top := \neg \bot$. -/
def top : SOModalFormula := SOModalFormula.bot.neg
lemma top_def : SOModalFormula.top = SOModalFormula.bot.neg := rfl
/-- Conjunction $A \land B := \neg(A \to \neg B)$. -/
def and (A B : SOModalFormula) : SOModalFormula := (A.imp B.neg).neg
lemma and_def (A B : SOModalFormula) : A.and B = (A.imp B.neg).neg := rfl
/-- Disjunction $A \lor B := \neg A \to B$. -/
def or (A B : SOModalFormula) : SOModalFormula := A.neg.imp B
lemma or_def (A B : SOModalFormula) : A.or B = A.neg.imp B := rfl
/-- Biconditional $A \leftrightarrow B := (A \to B) \land (B \to A)$. -/
def iff (A B : SOModalFormula) : SOModalFormula := (A.imp B).and (B.imp A)
lemma iff_def (A B : SOModalFormula) : A.iff B = (A.imp B).and (B.imp A) := rfl
/-- Possibility $\Diamond A := \neg \Box \neg A$, matching the paper's definition. -/
def dia (A : SOModalFormula) : SOModalFormula := A.neg.box.neg
lemma dia_def (A : SOModalFormula) : A.dia = A.neg.box.neg := rfl
/-- Existential quantification $\exists x\, A := \neg \forall x\, \neg A$ over individuals. -/
def existsInd (x : ℕ) (A : SOModalFormula) : SOModalFormula := (A.neg.forallInd x).neg
lemma existsInd_def (x : ℕ) (A : SOModalFormula) : A.existsInd x = (A.neg.forallInd x).neg := rfl
/-- Existential quantification $\exists \varphi_p\, A := \neg \forall \varphi_p\, \neg A$ over
intensional unary properties. -/
def existsPred (p : ℕ) (A : SOModalFormula) : SOModalFormula := (A.neg.forallPred p).neg
lemma existsPred_def (p : ℕ) (A : SOModalFormula) :
    A.existsPred p = (A.neg.forallPred p).neg := rfl

/-- Boolean test checking whether individual variable $x$ occurs free in `A`. -/
@[simp, grind =] def hasFreeInd (x : ℕ) : SOModalFormula → Bool
  | .bot => false | .imp A B => hasFreeInd x A || hasFreeInd x B | .box A => hasFreeInd x A
  | .app _ z => z == x | .pos _ => false
  | .forallInd z A => (z != x) && hasFreeInd x A | .forallPred _ A => hasFreeInd x A

/-- Boolean test checking whether property variable $p$ occurs free in `A`. -/
@[simp, grind =] def hasFreePred (p : ℕ) : SOModalFormula → Bool
  | .bot => false | .imp A B => hasFreePred p A || hasFreePred p B | .box A => hasFreePred p A
  | .app P _ => P.hasPredVar p | .pos P => P.hasPredVar p
  | .forallInd _ A => hasFreePred p A | .forallPred q A => (q != p) && hasFreePred p A

/-- A second-order modal formula `A` is closed if it has no free individual or property variables.
-/
def IsClosed (A : SOModalFormula) : Prop :=
  (∀ x : ℕ, A.hasFreeInd x = false) ∧ (∀ p : ℕ, A.hasFreePred p = false)
lemma isClosed_def (A : SOModalFormula) :
    A.IsClosed = ((∀ x : ℕ, A.hasFreeInd x = false) ∧ (∀ p : ℕ, A.hasFreePred p = false)) := rfl
@[simp, grind =] theorem isClosed_iff {A : SOModalFormula} :
    A.IsClosed ↔ (∀ x : ℕ, A.hasFreeInd x = false) ∧ (∀ p : ℕ, A.hasFreePred p = false) := Iff.rfl

/-- Substitution `A[x := y]` replacing free occurrences of individual variable $x$ by $y$. -/
@[simp, grind =] def substInd (x y : ℕ) : SOModalFormula → SOModalFormula
  | .bot => .bot | .imp A B => .imp (substInd x y A) (substInd x y B)
  | .box A => .box (substInd x y A) | .app P z => .app P (if z = x then y else z) | .pos P => .pos P
  | .forallInd z A => if z = x then .forallInd z A else .forallInd z (substInd x y A)
  | .forallPred p A => .forallPred p (substInd x y A)

/-- Capture-freeness test checking that individual variable $y$ is free for $x$ in `A`. -/
@[simp, grind =] def indFreeFor (x y : ℕ) : SOModalFormula → Bool
  | .bot => true | .imp A B => indFreeFor x y A && indFreeFor x y B | .box A => indFreeFor x y A
  | .app _ _ => true | .pos _ => true
  | .forallInd z A => (z == x) || !(hasFreeInd x A) || ((z != y) && indFreeFor x y A)
  | .forallPred _ A => indFreeFor x y A

/-- Substitution `A[p := Q]` replacing free occurrences of property variable $p$ by `Q`. -/
@[simp, grind =] def substPred (p : ℕ) (Q : SOPredTerm) : SOModalFormula → SOModalFormula
  | .bot => .bot | .imp A B => .imp (substPred p Q A) (substPred p Q B)
  | .box A => .box (substPred p Q A) | .app P x => .app (SOPredTerm.substPred p Q P) x
  | .pos P => .pos (SOPredTerm.substPred p Q P) | .forallInd x A => .forallInd x (substPred p Q A)
  | .forallPred q A => if q = p then .forallPred q A else .forallPred q (substPred p Q A)

/-- Capture-freeness test checking that unary predicate term `Q` is free for property variable $p$
in `A`. -/
@[simp, grind =] def predFreeFor (p : ℕ) (Q : SOPredTerm) : SOModalFormula → Bool
  | .bot => true | .imp A B => predFreeFor p Q A && predFreeFor p Q B | .box A => predFreeFor p Q A
  | .app _ _ => true | .pos _ => true | .forallInd _ A => predFreeFor p Q A
  | .forallPred q A =>
      (q == p) || !(hasFreePred p A) || (!(Q.hasPredVar q) && predFreeFor p Q A)

/-- Substituting an individual variable for itself is the identity on formulas. -/
@[simp] theorem substInd_self (x : ℕ) (A : SOModalFormula) : A.substInd x x = A := by
  induction A with
  | bot | pos _ => rfl
  | app _ _ => simp only [substInd]; split_ifs with h <;> simp [h]
  | imp _ _ ihA ihB => simp [ihA, ihB]
  | box _ ih | forallPred _ _ ih => simp [ih]
  | forallInd _ _ ih => simp only [substInd]; split_ifs <;> simp [ih]

/-- Every individual variable is free for itself in any formula `A`. -/
@[simp] theorem indFreeFor_self (x : ℕ) (A : SOModalFormula) : A.indFreeFor x x = true := by
  induction A with
  | bot | app _ _ | pos _ => rfl
  | imp _ _ ihA ihB => simp [ihA, ihB]
  | box _ ih | forallPred _ _ ih => exact ih
  | forallInd z _ ih => simp only [indFreeFor]; by_cases h : z = x <;> simp [h, ih]

private lemma substInd_eq_self_of_hasFreeInd_eq_false {x y : ℕ} {A : SOModalFormula}
    (h : A.hasFreeInd x = false) : A.substInd x y = A := by
  induction A with
  | bot | pos _ => rfl
  | app _ _ => simp only [hasFreeInd, beq_eq_false_iff_ne] at h; simp [h]
  | imp _ _ ihA ihB => simp only [hasFreeInd, Bool.or_eq_false_iff] at h; simp [ihA h.1, ihB h.2]
  | box _ ih | forallPred _ _ ih => exact congrArg _ (ih h)
  | forallInd z A ih =>
    by_cases hzx : z = x
    · simp [hzx]
    · simp [hzx, ih (by simpa [hasFreeInd, hzx] using h)]

private lemma substPred_eq_self_of_hasPredVar_eq_false {p : ℕ} {Q P : SOPredTerm}
    (h : P.hasPredVar p = false) : SOPredTerm.substPred p Q P = P := by
  induction P with
  | var _ => simp only [SOPredTerm.hasPredVar, beq_eq_false_iff_ne] at h; simp [h]
  | neg _ ih => exact congrArg SOPredTerm.neg (ih h)
  | godlike | necExist => rfl

private lemma substPred_eq_self_of_hasFreePred_eq_false {p : ℕ} {Q : SOPredTerm}
    {A : SOModalFormula} (h : A.hasFreePred p = false) : A.substPred p Q = A := by
  induction A with
  | bot => rfl
  | app _ x => exact congrArg (SOModalFormula.app · x) (substPred_eq_self_of_hasPredVar_eq_false h)
  | pos _ => exact congrArg SOModalFormula.pos (substPred_eq_self_of_hasPredVar_eq_false h)
  | imp _ _ ihA ihB => simp only [hasFreePred, Bool.or_eq_false_iff] at h; simp [ihA h.1, ihB h.2]
  | box _ ih => exact congrArg SOModalFormula.box (ih h)
  | forallInd x _ ih => exact congrArg (SOModalFormula.forallInd x) (ih h)
  | forallPred q A ih =>
    by_cases hqp : q = p
    · simp [hqp]
    · simp [hqp, ih (by simpa [hasFreePred, hqp] using h)]
end SOModalFormula

section SecondOrderSemanticsAndCalculus
universe w d

/-- Constant-domain second-order Kripke model over world carrier `W` and individual carrier `D`. -/
structure SOKripkeModel (W : Type w) (D : Type d) where
  /-- Accessibility relation on possible worlds. -/
  R : SetRel W W
  /-- World-indexed extension of the second-order positivity predicate $\mathcal{P}$. -/
  posExt : W → Set (W → Set D)
  /-- Intensional extension of the godlike predicate $G$. -/
  godlikeExt : W → Set D
  /-- Intensional extension of the necessary-existence predicate $NE$. -/
  necExistExt : W → Set D

namespace SOPredTerm
/-- Intensional evaluation $\llbracket P \rrbracket_{M, \rho_P} : W \to \mathcal{P}(D)$ of unary
predicate term `P` in `M` under property assignment `ρP`. -/
@[simp, grind =] def eval {W : Type w} {D : Type d} (M : SOKripkeModel W D)
    (ρP : ℕ → (W → Set D)) : SOPredTerm → (W → Set D)
  | .var p => ρP p | .neg P => fun w ↦ (eval M ρP P w)ᶜ
  | .godlike => M.godlikeExt | .necExist => M.necExistExt

/-- Evaluation of a substituted predicate term coincides with updating `ρP` at $p$. -/
theorem eval_substPred {W : Type w} {D : Type d} (M : SOKripkeModel W D)
    (ρP : ℕ → (W → Set D)) (p : ℕ) (Q P : SOPredTerm) :
    (substPred p Q P).eval M ρP = P.eval M (Function.update ρP p (Q.eval M ρP)) := by
  induction P with
  | var q => by_cases h : q = p <;> simp [h]
  | neg _ ih => simp [ih]
  | godlike | necExist => rfl

private lemma eval_congr {W : Type w} {D : Type d} {M : SOKripkeModel W D}
    {ρP₁ ρP₂ : ℕ → (W → Set D)} {P : SOPredTerm}
    (h : ∀ p : ℕ, P.hasPredVar p = true → ρP₁ p = ρP₂ p) :
    P.eval M ρP₁ = P.eval M ρP₂ := by
  induction P with
  | var p => exact h p (by simp)
  | neg _ ih => simp [ih h]
  | godlike | necExist => rfl
end SOPredTerm

namespace SOModalFormula
variable {W : Type w} {D : Type d}

/-- Tarskian satisfaction relation $(M, \rho_I, \rho_P, w) \models A$ for second-order modal
formulas in `M : SOKripkeModel W D`. -/
@[simp, grind =] def Satisfies (M : SOKripkeModel W D) (ρI : ℕ → D) (ρP : ℕ → (W → Set D))
    (w : W) : SOModalFormula → Prop
  | .bot => False
  | .imp A B => Satisfies M ρI ρP w A → Satisfies M ρI ρP w B
  | .box A => ∀ v : W, (w, v) ∈ M.R → Satisfies M ρI ρP v A
  | .app P x => ρI x ∈ P.eval M ρP w
  | .pos P => P.eval M ρP ∈ M.posExt w
  | .forallInd x A => ∀ d : D, Satisfies M (Function.update ρI x d) ρP w A
  | .forallPred p A => ∀ X : W → Set D, Satisfies M ρI (Function.update ρP p X) w A

@[simp, grind =] theorem satisfies_neg {M : SOKripkeModel W D} {ρI : ℕ → D}
    {ρP : ℕ → (W → Set D)} {w : W} {A : SOModalFormula} :
    A.neg.Satisfies M ρI ρP w ↔ ¬ A.Satisfies M ρI ρP w := Iff.rfl
@[simp] theorem satisfies_top (M : SOKripkeModel W D) (ρI : ℕ → D) (ρP : ℕ → (W → Set D))
    (w : W) : SOModalFormula.top.Satisfies M ρI ρP w := id
@[simp, grind =] theorem satisfies_and {M : SOKripkeModel W D} {ρI : ℕ → D}
    {ρP : ℕ → (W → Set D)} {w : W} {A B : SOModalFormula} :
    (A.and B).Satisfies M ρI ρP w ↔ A.Satisfies M ρI ρP w ∧ B.Satisfies M ρI ρP w := by
  classical simp [and_def, not_imp]
@[simp, grind =] theorem satisfies_or {M : SOKripkeModel W D} {ρI : ℕ → D}
    {ρP : ℕ → (W → Set D)} {w : W} {A B : SOModalFormula} :
    (A.or B).Satisfies M ρI ρP w ↔ A.Satisfies M ρI ρP w ∨ B.Satisfies M ρI ρP w := by
  classical simp [or_def, imp_iff_not_or]
@[simp, grind =] theorem satisfies_iff {M : SOKripkeModel W D} {ρI : ℕ → D}
    {ρP : ℕ → (W → Set D)} {w : W} {A B : SOModalFormula} :
    (A.iff B).Satisfies M ρI ρP w ↔ (A.Satisfies M ρI ρP w ↔ B.Satisfies M ρI ρP w) := by
  simp [iff_def, iff_iff_implies_and_implies]
@[simp, grind =] theorem satisfies_dia {M : SOKripkeModel W D} {ρI : ℕ → D}
    {ρP : ℕ → (W → Set D)} {w : W} {A : SOModalFormula} :
    A.dia.Satisfies M ρI ρP w ↔ ∃ v : W, (w, v) ∈ M.R ∧ A.Satisfies M ρI ρP v := by
  simp only [dia_def, satisfies_neg, Satisfies]; push Not; rfl
@[simp, grind =] theorem satisfies_existsInd {M : SOKripkeModel W D} {ρI : ℕ → D}
    {ρP : ℕ → (W → Set D)} {w : W} {x : ℕ} {A : SOModalFormula} :
    (A.existsInd x).Satisfies M ρI ρP w ↔
      ∃ d : D, A.Satisfies M (Function.update ρI x d) ρP w := by
  simp only [existsInd_def, satisfies_neg, Satisfies]; push Not; rfl
@[simp, grind =] theorem satisfies_existsPred {M : SOKripkeModel W D} {ρI : ℕ → D}
    {ρP : ℕ → (W → Set D)} {w : W} {p : ℕ} {A : SOModalFormula} :
    (A.existsPred p).Satisfies M ρI ρP w ↔
      ∃ X : W → Set D, A.Satisfies M ρI (Function.update ρP p X) w := by
  simp only [existsPred_def, satisfies_neg, Satisfies]; push Not; rfl

/-- Global validity $M \models A$ of a second-order modal formula across `M : SOKripkeModel W D`. -/
def ValidInModel (M : SOKripkeModel W D) (A : SOModalFormula) : Prop :=
  ∀ (ρI : ℕ → D) (ρP : ℕ → (W → Set D)) (w : W), A.Satisfies M ρI ρP w
lemma validInModel_def (M : SOKripkeModel W D) (A : SOModalFormula) :
    A.ValidInModel M =
      ∀ (ρI : ℕ → D) (ρP : ℕ → (W → Set D)) (w : W), A.Satisfies M ρI ρP w := rfl
@[simp, grind =] theorem validInModel_iff {M : SOKripkeModel W D} {A : SOModalFormula} :
    A.ValidInModel M ↔ ∀ (ρI : ℕ → D) (ρP : ℕ → (W → Set D)) (w : W), A.Satisfies M ρI ρP w :=
  Iff.rfl

private lemma satisfies_congr {M : SOKripkeModel W D} {ρI₁ ρI₂ : ℕ → D}
    {ρP₁ ρP₂ : ℕ → (W → Set D)} {w : W} {A : SOModalFormula}
    (hI : ∀ x : ℕ, A.hasFreeInd x = true → ρI₁ x = ρI₂ x)
    (hP : ∀ p : ℕ, A.hasFreePred p = true → ρP₁ p = ρP₂ p) :
    A.Satisfies M ρI₁ ρP₁ w ↔ A.Satisfies M ρI₂ ρP₂ w := by
  induction A generalizing ρI₁ ρI₂ ρP₁ ρP₂ w with
  | bot => rfl
  | app _ x => simp only [Satisfies]; rw [hI x (by simp), SOPredTerm.eval_congr hP]
  | pos _ => simp only [Satisfies]; rw [SOPredTerm.eval_congr hP]
  | imp _ _ ihA ihB =>
    simp only [hasFreeInd, Bool.or_eq_true] at hI; simp only [hasFreePred, Bool.or_eq_true] at hP
    exact imp_congr (ihA (fun x hx ↦ hI x (.inl hx)) (fun p hp ↦ hP p (.inl hp)))
      (ihB (fun x hx ↦ hI x (.inr hx)) (fun p hp ↦ hP p (.inr hp)))
  | box _ ih => exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦ ih hI hP
  | forallInd z _ ih =>
    refine forall_congr' fun _ ↦ ih (fun x hx ↦ ?_) hP
    by_cases hxz : x = z
    · simp [hxz]
    · simp only [Function.update_of_ne hxz]; exact hI x (by simp [Ne.symm hxz, hx])
  | forallPred q _ ih =>
    refine forall_congr' fun _ ↦ ih hI fun p hp ↦ ?_
    by_cases hpq : p = q
    · simp [hpq]
    · simp only [Function.update_of_ne hpq]; exact hP p (by simp [Ne.symm hpq, hp])

/-- Semantic substitution lemma for capture-free individual variable substitution `A[x := y]`. -/
theorem satisfies_substInd_iff {M : SOKripkeModel W D} {ρI : ℕ → D} {ρP : ℕ → (W → Set D)}
    {w : W} {x y : ℕ} {A : SOModalFormula} (hfree : A.indFreeFor x y = true) :
    (A.substInd x y).Satisfies M ρI ρP w ↔
      A.Satisfies M (Function.update ρI x (ρI y)) ρP w := by
  induction A generalizing ρI ρP w with
  | bot | pos _ => rfl
  | app _ z => by_cases hzx : z = x <;> simp [hzx]
  | imp _ _ ihA ihB =>
    simp only [indFreeFor, Bool.and_eq_true] at hfree; exact imp_congr (ihA hfree.1) (ihB hfree.2)
  | box _ ih => exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦ ih hfree
  | forallPred _ _ ih => exact forall_congr' fun _ ↦ ih hfree
  | forallInd z A ih =>
    by_cases hzx : z = x
    · subst hzx; simp
    · cases hfx : A.hasFreeInd x
      · simp only [substInd, hzx, ↓reduceIte, Satisfies]
        rw [substInd_eq_self_of_hasFreeInd_eq_false hfx]
        refine forall_congr' fun _ ↦ satisfies_congr (fun u hu ↦ ?_) fun _ _ ↦ rfl
        by_cases huz : u = z
        · simp [huz]
        · have hux : u ≠ x := by rintro rfl; rw [hfx] at hu; cases hu
          simp [huz, hux]
      · have hrest : z ≠ y ∧ A.indFreeFor x y = true := by simpa [indFreeFor, hzx, hfx] using hfree
        simp only [substInd, hzx, ↓reduceIte, Satisfies]; refine forall_congr' fun _ ↦ ?_
        rw [ih hrest.2, Function.update_of_ne (Ne.symm hrest.1), Function.update_comm hzx]

/-- Semantic substitution lemma for capture-free unary property substitution `A[p := Q]`. -/
theorem satisfies_substPred_iff {M : SOKripkeModel W D} {ρI : ℕ → D} {ρP : ℕ → (W → Set D)}
    {w : W} {p : ℕ} {Q : SOPredTerm} {A : SOModalFormula} (hfree : A.predFreeFor p Q = true) :
    (A.substPred p Q).Satisfies M ρI ρP w ↔
      A.Satisfies M ρI (Function.update ρP p (Q.eval M ρP)) w := by
  induction A generalizing ρI ρP w with
  | bot => rfl
  | app _ _ | pos _ => simp [SOPredTerm.eval_substPred]
  | imp _ _ ihA ihB =>
    simp only [predFreeFor, Bool.and_eq_true] at hfree; exact imp_congr (ihA hfree.1) (ihB hfree.2)
  | box _ ih => exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦ ih hfree
  | forallInd _ _ ih => exact forall_congr' fun _ ↦ ih hfree
  | forallPred q A ih =>
    by_cases hqp : q = p
    · subst hqp; simp
    · cases hfp : A.hasFreePred p
      · simp only [substPred, hqp, ↓reduceIte, Satisfies]
        rw [substPred_eq_self_of_hasFreePred_eq_false hfp]
        refine forall_congr' fun _ ↦ satisfies_congr (fun _ _ ↦ rfl) fun r hr ↦ ?_
        by_cases hrq : r = q
        · simp [hrq]
        · have hrp : r ≠ p := by rintro rfl; rw [hfp] at hr; cases hr
          simp [hrq, hrp]
      · have hrest : Q.hasPredVar q = false ∧ A.predFreeFor p Q = true := by
          simpa [predFreeFor, hqp, hfp] using hfree
        simp only [substPred, hqp, ↓reduceIte, Satisfies]; refine forall_congr' fun X ↦ ?_
        have hQ : Q.eval M (Function.update ρP q X) = Q.eval M ρP :=
          SOPredTerm.eval_congr fun r hr ↦ by
            have hrq : r ≠ q := by rintro rfl; rw [hrest.1] at hr; cases hr
            simp [hrq]
        rw [ih hrest.2, hQ, Function.update_comm hqp]
end SOModalFormula

/-- Set $\Box \Gamma := \{\Box B \mid B \in \Gamma\}$ of necessitated second-order modal formulas.
-/
def soBoxSet (Γ : Set SOModalFormula) : Set SOModalFormula := SOModalFormula.box '' Γ
lemma soBoxSet_def (Γ : Set SOModalFormula) : soBoxSet Γ = SOModalFormula.box '' Γ := rfl
@[simp, grind =] theorem mem_soBoxSet_iff {Γ : Set SOModalFormula} {C : SOModalFormula} :
    C ∈ soBoxSet Γ ↔ ∃ B ∈ Γ, B.box = C := Iff.rfl

/-- Global Hilbert derivability `SOGlobalDerivable Γ A` in constant-domain second-order
$\mathrm{S5}$ modal logic from global assumptions `Γ`. -/
inductive SOGlobalDerivable (Γ : Set SOModalFormula) : SOModalFormula → Prop
  | premise {B : SOModalFormula} (hB : B ∈ Γ) : SOGlobalDerivable Γ B
  | axKProp (A B : SOModalFormula) : SOGlobalDerivable Γ (A.imp (B.imp A))
  | axSProp (A B C : SOModalFormula) :
      SOGlobalDerivable Γ ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)))
  | axDNE (A : SOModalFormula) : SOGlobalDerivable Γ (A.neg.neg.imp A)
  | axKModal (A B : SOModalFormula) : SOGlobalDerivable Γ ((A.imp B).box.imp (A.box.imp B.box))
  | axTModal (A : SOModalFormula) : SOGlobalDerivable Γ (A.box.imp A)
  | axFourModal (A : SOModalFormula) : SOGlobalDerivable Γ (A.box.imp A.box.box)
  | axS5Modal (A : SOModalFormula) : SOGlobalDerivable Γ (A.box.dia.imp A.box)
  | axPredNeg (P : SOPredTerm) (x : ℕ) :
      SOGlobalDerivable Γ ((SOModalFormula.app P.neg x).iff ((SOModalFormula.app P x).neg))
  | axAllIndElim (x y : ℕ) (A : SOModalFormula) (hfree : A.indFreeFor x y = true) :
      SOGlobalDerivable Γ ((A.forallInd x).imp (A.substInd x y))
  | axAllIndImp (x : ℕ) (A B : SOModalFormula) (hnf : A.hasFreeInd x = false) :
      SOGlobalDerivable Γ (((A.imp B).forallInd x).imp (A.imp (B.forallInd x)))
  | axAllPredElim (p : ℕ) (Q : SOPredTerm) (A : SOModalFormula)
      (hfree : A.predFreeFor p Q = true) :
      SOGlobalDerivable Γ ((A.forallPred p).imp (A.substPred p Q))
  | axAllPredImp (p : ℕ) (A B : SOModalFormula) (hnf : A.hasFreePred p = false) :
      SOGlobalDerivable Γ (((A.imp B).forallPred p).imp (A.imp (B.forallPred p)))
  | axBarcanInd (x : ℕ) (A : SOModalFormula) :
      SOGlobalDerivable Γ (((A.box).forallInd x).imp ((A.forallInd x).box))
  | axBarcanPred (p : ℕ) (A : SOModalFormula) :
      SOGlobalDerivable Γ (((A.box).forallPred p).imp ((A.forallPred p).box))
  | mp {A B : SOModalFormula} (hAB : SOGlobalDerivable Γ (A.imp B))
      (hA : SOGlobalDerivable Γ A) : SOGlobalDerivable Γ B
  | nec {A : SOModalFormula} (hA : SOGlobalDerivable Γ A) : SOGlobalDerivable Γ A.box
  | genInd (x : ℕ) {A : SOModalFormula} (hA : SOGlobalDerivable Γ A) :
      SOGlobalDerivable Γ (A.forallInd x)
  | genPred (p : ℕ) {A : SOModalFormula} (hA : SOGlobalDerivable Γ A) :
      SOGlobalDerivable Γ (A.forallPred p)

/-- Fitting–Mendelsohn two-part Hilbert derivability `SOTwoPartDerivable Γ Δ A` in second-order
$\mathrm{S5}$ modal logic with global premises `Γ` and local premises `Δ` (without necessitation on
local premises). -/
inductive SOTwoPartDerivable (Γ Δ : Set SOModalFormula) : SOModalFormula → Prop
  | ofGlobal {A : SOModalFormula} (hA : SOGlobalDerivable Γ A) : SOTwoPartDerivable Γ Δ A
  | localPremise {C : SOModalFormula} (hC : C ∈ Δ) : SOTwoPartDerivable Γ Δ C
  | mp {A B : SOModalFormula} (hAB : SOTwoPartDerivable Γ Δ (A.imp B))
      (hA : SOTwoPartDerivable Γ Δ A) : SOTwoPartDerivable Γ Δ B
  | genInd (x : ℕ) {A : SOModalFormula} (hnf : ∀ C ∈ Δ, C.hasFreeInd x = false)
      (hA : SOTwoPartDerivable Γ Δ A) : SOTwoPartDerivable Γ Δ (A.forallInd x)
  | genPred (p : ℕ) {A : SOModalFormula} (hnf : ∀ C ∈ Δ, C.hasFreePred p = false)
      (hA : SOTwoPartDerivable Γ Δ A) : SOTwoPartDerivable Γ Δ (A.forallPred p)

/-- Purely local second-order $\mathrm{S5}$ derivability `SOLocalDerivable Δ A` from local
assumptions `Δ` with empty global premise set `∅`. -/
def SOLocalDerivable (Δ : Set SOModalFormula) (A : SOModalFormula) : Prop :=
  SOTwoPartDerivable ∅ Δ A
lemma soLocalDerivable_def (Δ : Set SOModalFormula) (A : SOModalFormula) :
    SOLocalDerivable Δ A = SOTwoPartDerivable ∅ Δ A := rfl
@[simp, grind =] theorem soLocalDerivable_iff {Δ : Set SOModalFormula} {A : SOModalFormula} :
    SOLocalDerivable Δ A ↔ SOTwoPartDerivable ∅ Δ A := Iff.rfl

/-- Soundness of `SOGlobalDerivable` on all second-order $\mathrm{S5}$ Kripke models. -/
theorem SOGlobalDerivable.sound {W : Type w} {D : Type d} {M : SOKripkeModel W D}
    [M.R.IsRefl] [M.R.IsTrans] [M.R.IsSymm] {Γ : Set SOModalFormula} {A : SOModalFormula}
    (hderiv : SOGlobalDerivable Γ A) (hΓ : ∀ B ∈ Γ, B.ValidInModel M) :
    A.ValidInModel M := by
  induction hderiv with
  | premise hB => exact hΓ _ hB
  | axKProp _ _ => intro _ _ _ hA _; exact hA
  | axSProp _ _ _ => intro _ _ _ h1 h2 hA; exact h1 hA (h2 hA)
  | axDNE _ => intro _ _ _ hnn; classical exact not_not.mp hnn
  | axKModal _ _ => intro _ _ _ hfg hf v hwv; exact hfg v hwv (hf v hwv)
  | axTModal _ => intro _ _ w hbox; exact hbox w (M.R.refl w)
  | axFourModal _ => intro _ _ _ hbox _ hwv u hvu; exact hbox u (M.R.trans hwv hvu)
  | axS5Modal _ =>
    intro _ _ _ hdiabox v hwv
    obtain ⟨u, hwu, hu⟩ := SOModalFormula.satisfies_dia.mp hdiabox
    exact hu v (M.R.trans (M.R.symm hwu) hwv)
  | axPredNeg _ _ => intro _ _ _; simp
  | axAllIndElim x y _ hfree =>
    intro ρI _ _ hall; exact (SOModalFormula.satisfies_substInd_iff hfree).mpr (hall (ρI y))
  | axAllIndImp x _ _ hnf =>
    intro _ _ _ hall hB d
    refine hall d ((SOModalFormula.satisfies_congr (fun u hu ↦ ?_) fun _ _ ↦ rfl).mpr hB)
    have hux : u ≠ x := by rintro rfl; rw [hnf] at hu; cases hu
    simp [hux]
  | axAllPredElim _ Q _ hfree =>
    intro _ ρP _ hall; exact (SOModalFormula.satisfies_substPred_iff hfree).mpr (hall (Q.eval M ρP))
  | axAllPredImp p _ _ hnf =>
    intro _ _ _ hall hB X
    refine hall X ((SOModalFormula.satisfies_congr (fun _ _ ↦ rfl) fun q hq ↦ ?_).mpr hB)
    have hqp : q ≠ p := by rintro rfl; rw [hnf] at hq; cases hq
    simp [hqp]
  | axBarcanInd _ _ => intro _ _ _ h v hwv d; exact h d v hwv
  | axBarcanPred _ _ => intro _ _ _ h v hwv X; exact h X v hwv
  | mp _ _ ihAB ihA => intro ρI ρP w; exact ihAB ρI ρP w (ihA ρI ρP w)
  | nec _ ihA => intro ρI ρP _ v _; exact ihA ρI ρP v
  | genInd x _ ihA => intro ρI ρP w d; exact ihA (Function.update ρI x d) ρP w
  | genPred p _ ihA => intro ρI ρP w X; exact ihA ρI (Function.update ρP p X) w

/-- Soundness of `SOTwoPartDerivable` at a pointed world $w$ of any second-order $\mathrm{S5}$
Kripke model `M`. -/
theorem SOTwoPartDerivable.sound {W : Type w} {D : Type d} {M : SOKripkeModel W D}
    [M.R.IsRefl] [M.R.IsTrans] [M.R.IsSymm] {Γ Δ : Set SOModalFormula} {A : SOModalFormula}
    (hderiv : SOTwoPartDerivable Γ Δ A) (hΓ : ∀ B ∈ Γ, B.ValidInModel M)
    {ρI : ℕ → D} {ρP : ℕ → (W → Set D)} {w : W}
    (hΔ : ∀ C ∈ Δ, C.Satisfies M ρI ρP w) : A.Satisfies M ρI ρP w := by
  induction hderiv generalizing ρI ρP with
  | ofGlobal hglob => exact hglob.sound hΓ ρI ρP w
  | localPremise hC => exact hΔ _ hC
  | mp _ _ ihAB ihA => exact ihAB hΔ (ihA hΔ)
  | genInd x hnf _ ihA =>
    refine fun _ ↦ ihA fun C hC ↦
      (SOModalFormula.satisfies_congr (fun u hu ↦ ?_) fun _ _ ↦ rfl).mpr (hΔ C hC)
    have hux : u ≠ x := by rintro rfl; rw [hnf C hC] at hu; cases hu
    simp [hux]
  | genPred p hnf _ ihA =>
    refine fun _ ↦ ihA fun C hC ↦
      (SOModalFormula.satisfies_congr (fun _ _ ↦ rfl) fun q hq ↦ ?_).mpr (hΔ C hC)
    have hqp : q ≠ p := by rintro rfl; rw [hnf C hC] at hq; cases hq
    simp [hqp]

/-- Soundness of `SOLocalDerivable` at a pointed world $w$ of any second-order $\mathrm{S5}$ Kripke
model `M`. -/
theorem SOLocalDerivable.sound {W : Type w} {D : Type d} {M : SOKripkeModel W D}
    [M.R.IsRefl] [M.R.IsTrans] [M.R.IsSymm] {Δ : Set SOModalFormula} {A : SOModalFormula}
    (hderiv : SOLocalDerivable Δ A) {ρI : ℕ → D} {ρP : ℕ → (W → Set D)} {w : W}
    (hΔ : ∀ C ∈ Δ, C.Satisfies M ρI ρP w) : A.Satisfies M ρI ρP w :=
  SOTwoPartDerivable.sound hderiv (fun _ h ↦ False.elim h) hΔ

/-- Monotonicity of `SOGlobalDerivable` in the global premise set. -/
theorem SOGlobalDerivable.mono {Γ₁ Γ₂ : Set SOModalFormula} (hsub : Γ₁ ⊆ Γ₂)
    {A : SOModalFormula} (h : SOGlobalDerivable Γ₁ A) : SOGlobalDerivable Γ₂ A := by
  induction h with
  | premise hB => exact .premise (hsub hB)
  | axKProp A B => exact .axKProp A B | axSProp A B C => exact .axSProp A B C
  | axDNE A => exact .axDNE A | axKModal A B => exact .axKModal A B
  | axTModal A => exact .axTModal A | axFourModal A => exact .axFourModal A
  | axS5Modal A => exact .axS5Modal A | axPredNeg P x => exact .axPredNeg P x
  | axAllIndElim x y A hfree => exact .axAllIndElim x y A hfree
  | axAllIndImp x A B hnf => exact .axAllIndImp x A B hnf
  | axAllPredElim p Q A hfree => exact .axAllPredElim p Q A hfree
  | axAllPredImp p A B hnf => exact .axAllPredImp p A B hnf
  | axBarcanInd x A => exact .axBarcanInd x A | axBarcanPred p A => exact .axBarcanPred p A
  | mp _ _ ihAB ihA => exact .mp ihAB ihA | nec _ ihA => exact .nec ihA
  | genInd x _ ihA => exact .genInd x ihA | genPred p _ ihA => exact .genPred p ihA

/-- General $\mathrm{S5}$ necessitation-transfer theorem (boxed form): if every formula in `Γ` is
closed, then `SOGlobalDerivable Γ A` implies `SOLocalDerivable (soBoxSet Γ) A.box`. -/
theorem soLocalDerivable_box_soBoxSet_of_soGlobalDerivable {Γ : Set SOModalFormula}
    (hClosed : ∀ B ∈ Γ, B.IsClosed) {A : SOModalFormula} (h : SOGlobalDerivable Γ A) :
    SOLocalDerivable (soBoxSet Γ) A.box := by
  have hBoxInd : ∀ (x : ℕ) (C : SOModalFormula), C ∈ soBoxSet Γ → C.hasFreeInd x = false := by
    rintro x _ ⟨B, hB, rfl⟩; exact (hClosed B hB).1 x
  have hBoxPred : ∀ (p : ℕ) (C : SOModalFormula), C ∈ soBoxSet Γ → C.hasFreePred p = false := by
    rintro p _ ⟨B, hB, rfl⟩; exact (hClosed B hB).2 p
  induction h with
  | premise hB => exact .localPremise ⟨_, hB, rfl⟩
  | axKProp A B => exact .ofGlobal (.nec (.axKProp A B))
  | axSProp A B C => exact .ofGlobal (.nec (.axSProp A B C))
  | axDNE A => exact .ofGlobal (.nec (.axDNE A))
  | axKModal A B => exact .ofGlobal (.nec (.axKModal A B))
  | axTModal A => exact .ofGlobal (.nec (.axTModal A))
  | axFourModal A => exact .ofGlobal (.nec (.axFourModal A))
  | axS5Modal A => exact .ofGlobal (.nec (.axS5Modal A))
  | axPredNeg P x => exact .ofGlobal (.nec (.axPredNeg P x))
  | axAllIndElim x y A hfree => exact .ofGlobal (.nec (.axAllIndElim x y A hfree))
  | axAllIndImp x A B hnf => exact .ofGlobal (.nec (.axAllIndImp x A B hnf))
  | axAllPredElim p Q A hfree => exact .ofGlobal (.nec (.axAllPredElim p Q A hfree))
  | axAllPredImp p A B hnf => exact .ofGlobal (.nec (.axAllPredImp p A B hnf))
  | axBarcanInd x A => exact .ofGlobal (.nec (.axBarcanInd x A))
  | axBarcanPred p A => exact .ofGlobal (.nec (.axBarcanPred p A))
  | mp _ _ ihAB ihA => exact .mp (.mp (.ofGlobal (.axKModal _ _)) ihAB) ihA
  | nec _ ihA => exact .mp (.ofGlobal (.axFourModal _)) ihA
  | genInd x _ ihA => exact .mp (.ofGlobal (.axBarcanInd x _)) (.genInd x (hBoxInd x) ihA)
  | genPred p _ ihA => exact .mp (.ofGlobal (.axBarcanPred p _)) (.genPred p (hBoxPred p) ihA)

/-- General $\mathrm{S5}$ necessitation-transfer theorem: if every formula in `Γ` is closed, then
any formula $A$ globally derivable from `Γ` is locally derivable from `soBoxSet Γ`. -/
theorem soLocalDerivable_soBoxSet_of_soGlobalDerivable {Γ : Set SOModalFormula}
    (hClosed : ∀ B ∈ Γ, B.IsClosed) {A : SOModalFormula} (h : SOGlobalDerivable Γ A) :
    SOLocalDerivable (soBoxSet Γ) A :=
  .mp (.ofGlobal (.axTModal A)) (soLocalDerivable_box_soBoxSet_of_soGlobalDerivable hClosed h)

private lemma so_id {Γ : Set SOModalFormula} (A : SOModalFormula) :
    SOGlobalDerivable Γ (A.imp A) :=
  .mp (.mp (.axSProp A (A.imp A) A) (.axKProp A (A.imp A))) (.axKProp A A)
private lemma so_imp_trans {Γ : Set SOModalFormula} {A B C : SOModalFormula}
    (h1 : SOGlobalDerivable Γ (A.imp B)) (h2 : SOGlobalDerivable Γ (B.imp C)) :
    SOGlobalDerivable Γ (A.imp C) :=
  .mp (.mp (.axSProp A B C) (.mp (.axKProp (B.imp C) A) h2)) h1
private lemma so_imp_mp2 {Γ : Set SOModalFormula} {A B C : SOModalFormula}
    (hAB : SOGlobalDerivable Γ (A.imp B)) (hABC : SOGlobalDerivable Γ (A.imp (B.imp C))) :
    SOGlobalDerivable Γ (A.imp C) := .mp (.mp (.axSProp A B C) hABC) hAB
private lemma so_imp_swap {Γ : Set SOModalFormula} {A B C : SOModalFormula}
    (h : SOGlobalDerivable Γ (A.imp (B.imp C))) : SOGlobalDerivable Γ (B.imp (A.imp C)) :=
  so_imp_trans (.axKProp B A) (.mp (.axSProp A B C) h)
private lemma so_dni {Γ : Set SOModalFormula} (A : SOModalFormula) :
    SOGlobalDerivable Γ (A.imp A.neg.neg) := so_imp_swap (so_id A.neg)
private lemma so_ex_falso {Γ : Set SOModalFormula} (A : SOModalFormula) :
    SOGlobalDerivable Γ (SOModalFormula.bot.imp A) :=
  so_imp_trans (.axKProp SOModalFormula.bot A.neg) (.axDNE A)
private lemma so_contrapos {Γ : Set SOModalFormula} {A B : SOModalFormula}
    (h : SOGlobalDerivable Γ (A.imp B)) : SOGlobalDerivable Γ (B.neg.imp A.neg) :=
  so_imp_swap (so_imp_trans h (so_dni B))
private lemma so_imp_of_neg_imp_bot {Γ : Set SOModalFormula} {A B : SOModalFormula}
    (h : SOGlobalDerivable Γ (A.imp B.neg.neg)) : SOGlobalDerivable Γ (A.imp B) :=
  so_imp_trans h (.axDNE B)
private lemma so_comp_imp {Γ : Set SOModalFormula} (A B C : SOModalFormula) :
    SOGlobalDerivable Γ ((B.imp C).imp ((A.imp B).imp (A.imp C))) :=
  so_imp_trans (.axKProp (B.imp C) A) (.axSProp A B C)
private lemma so_contrapos_ax {Γ : Set SOModalFormula} (A B : SOModalFormula) :
    SOGlobalDerivable Γ ((A.imp B).imp (B.neg.imp A.neg)) :=
  so_imp_swap (so_comp_imp A B SOModalFormula.bot)
private lemma so_pair {Γ : Set SOModalFormula} (A B : SOModalFormula) :
    SOGlobalDerivable Γ (A.imp (B.imp (A.and B))) := by
  have h1 : SOGlobalDerivable Γ (A.imp ((A.imp B.neg).imp B.neg)) :=
    so_imp_swap (so_id (A.imp B.neg))
  have h2 : SOGlobalDerivable Γ (B.imp (((A.imp B.neg).imp B.neg).imp (A.and B))) :=
    so_imp_trans (so_dni B) (so_comp_imp (A.imp B.neg) B.neg SOModalFormula.bot)
  have h4 : SOGlobalDerivable Γ (B.imp ((A.imp ((A.imp B.neg).imp B.neg)).imp (A.imp (A.and B)))) :=
    so_imp_trans (so_imp_trans h2 (.axKProp _ A)) (.axSProp A ((A.imp B.neg).imp B.neg) (A.and B))
  exact so_imp_swap (.mp (so_imp_swap h4) h1)
private lemma so_and_intro_imp {Γ : Set SOModalFormula} {C A B : SOModalFormula}
    (hA : SOGlobalDerivable Γ (C.imp A)) (hB : SOGlobalDerivable Γ (C.imp B)) :
    SOGlobalDerivable Γ (C.imp (A.and B)) := so_imp_mp2 hB (so_imp_trans hA (so_pair A B))
private lemma so_and_left {Γ : Set SOModalFormula} (A B : SOModalFormula) :
    SOGlobalDerivable Γ ((A.and B).imp A) :=
  so_imp_of_neg_imp_bot (so_contrapos
    (.mp (so_comp_imp A SOModalFormula.bot B.neg) (so_ex_falso B.neg)))
private lemma so_and_right {Γ : Set SOModalFormula} (A B : SOModalFormula) :
    SOGlobalDerivable Γ ((A.and B).imp B) :=
  so_imp_of_neg_imp_bot (so_contrapos (.axKProp B.neg A))
private lemma so_iff_left {Γ : Set SOModalFormula} {A B : SOModalFormula}
    (h : SOGlobalDerivable Γ (A.iff B)) : SOGlobalDerivable Γ (A.imp B) :=
  .mp (so_and_left (A.imp B) (B.imp A)) h
private lemma so_iff_right {Γ : Set SOModalFormula} {A B : SOModalFormula}
    (h : SOGlobalDerivable Γ (A.iff B)) : SOGlobalDerivable Γ (B.imp A) :=
  .mp (so_and_right (A.imp B) (B.imp A)) h
private lemma so_box_imp {Γ : Set SOModalFormula} {A B : SOModalFormula}
    (h : SOGlobalDerivable Γ (A.imp B)) : SOGlobalDerivable Γ (A.box.imp B.box) :=
  .mp (.axKModal A B) (.nec h)
private lemma so_dia_imp {Γ : Set SOModalFormula} {A B : SOModalFormula}
    (h : SOGlobalDerivable Γ (A.imp B)) : SOGlobalDerivable Γ (A.dia.imp B.dia) :=
  so_contrapos (so_box_imp (so_contrapos h))
private lemma so_forallInd_imp {Γ : Set SOModalFormula} {x : ℕ} {A B : SOModalFormula}
    (hnf : A.hasFreeInd x = false) (h : SOGlobalDerivable Γ (A.imp B)) :
    SOGlobalDerivable Γ (A.imp (B.forallInd x)) := .mp (.axAllIndImp x A B hnf) (.genInd x h)
private lemma so_forallPred_imp {Γ : Set SOModalFormula} {p : ℕ} {A B : SOModalFormula}
    (hnf : A.hasFreePred p = false) (h : SOGlobalDerivable Γ (A.imp B)) :
    SOGlobalDerivable Γ (A.imp (B.forallPred p)) := .mp (.axAllPredImp p A B hnf) (.genPred p h)
private lemma so_existsInd_imp {Γ : Set SOModalFormula} {x : ℕ} {A B : SOModalFormula}
    (hnf : B.hasFreeInd x = false) (h : SOGlobalDerivable Γ (A.imp B)) :
    SOGlobalDerivable Γ ((A.existsInd x).imp B) := by
  have hnfNeg : B.neg.hasFreeInd x = false := by simp [SOModalFormula.neg_def, hnf]
  exact so_imp_of_neg_imp_bot (so_contrapos (so_forallInd_imp hnfNeg (so_contrapos h)))

end SecondOrderSemanticsAndCalculus

/-! ### Part 4: Gödel's Second-Order S5 Ontological Argument, Non-Vacuity, and Local Countermodel -/

section GodelOntologicalArgument

/-- Gödel–Scott essence formula $P \;\mathrm{Ess}\; x$: $P(x) \land \forall \varphi_q\,
(\varphi_q(x) \to \Box \forall y\, (P(y) \to \varphi_q(y)))$ with fresh bound indices
$q = \max(2, P.\mathrm{predVarBound})$ and $y = x + 1$. -/
def godelEssFormula (P : SOPredTerm) (x : ℕ) : SOModalFormula :=
  let q := max 2 P.predVarBound
  let y := x + 1
  (SOModalFormula.app P x).and
    (SOModalFormula.forallPred q
      ((SOModalFormula.app (.var q) x).imp
        (SOModalFormula.box
          (SOModalFormula.forallInd y
            ((SOModalFormula.app P y).imp (SOModalFormula.app (.var q) y))))))
lemma godelEssFormula_def (P : SOPredTerm) (x : ℕ) : godelEssFormula P x =
    (SOModalFormula.app P x).and
      (SOModalFormula.forallPred (max 2 P.predVarBound)
        ((SOModalFormula.app (.var (max 2 P.predVarBound)) x).imp
          (SOModalFormula.box
            (SOModalFormula.forallInd (x + 1)
              ((SOModalFormula.app P (x + 1)).imp
                (SOModalFormula.app (.var (max 2 P.predVarBound)) (x + 1))))))) := rfl

/-- Gödel's definition of a godlike being:
$\forall x_0\, (G(x_0) \leftrightarrow \forall \varphi_0\, (\mathcal{P}(\varphi_0) \to
\varphi_0(x_0)))$. -/
def godelDefG : SOModalFormula :=
  SOModalFormula.forallInd 0 ((SOModalFormula.app .godlike 0).iff
    (SOModalFormula.forallPred 0
      ((SOModalFormula.pos (.var 0)).imp (SOModalFormula.app (.var 0) 0))))
lemma godelDefG_def : godelDefG = SOModalFormula.forallInd 0 ((SOModalFormula.app .godlike 0).iff
    (SOModalFormula.forallPred 0
      ((SOModalFormula.pos (.var 0)).imp (SOModalFormula.app (.var 0) 0)))) := rfl

/-- Gödel's definition of necessary existence:
$\forall x_0\, (NE(x_0) \leftrightarrow \forall \varphi_0\, ((\varphi_0 \;\mathrm{Ess}\; x_0) \to
\Box \exists x_1\, \varphi_0(x_1)))$. -/
def godelDefNE : SOModalFormula :=
  SOModalFormula.forallInd 0 ((SOModalFormula.app .necExist 0).iff
    (SOModalFormula.forallPred 0 ((godelEssFormula (.var 0) 0).imp
      ((SOModalFormula.existsInd 1 (SOModalFormula.app (.var 0) 1)).box))))
lemma godelDefNE_def : godelDefNE = SOModalFormula.forallInd 0
    ((SOModalFormula.app .necExist 0).iff (SOModalFormula.forallPred 0
      ((godelEssFormula (.var 0) 0).imp
        ((SOModalFormula.existsInd 1 (SOModalFormula.app (.var 0) 1)).box)))) := rfl

/-- First half of Gödel's negation dichotomy:
$\forall \varphi_0\, (\mathcal{P}(\neg \varphi_0) \to \neg \mathcal{P}(\varphi_0))$. -/
def godelAx1a : SOModalFormula :=
  SOModalFormula.forallPred 0
    ((SOModalFormula.pos ((SOPredTerm.var 0).neg)).imp (SOModalFormula.pos (.var 0)).neg)
lemma godelAx1a_def : godelAx1a = SOModalFormula.forallPred 0
    ((SOModalFormula.pos ((SOPredTerm.var 0).neg)).imp (SOModalFormula.pos (.var 0)).neg) := rfl

/-- Second half of Gödel's negation dichotomy:
$\forall \varphi_0\, (\neg \mathcal{P}(\varphi_0) \to \mathcal{P}(\neg \varphi_0))$. -/
def godelAx1b : SOModalFormula :=
  SOModalFormula.forallPred 0
    ((SOModalFormula.pos (.var 0)).neg.imp (SOModalFormula.pos ((SOPredTerm.var 0).neg)))
lemma godelAx1b_def : godelAx1b = SOModalFormula.forallPred 0
    ((SOModalFormula.pos (.var 0)).neg.imp (SOModalFormula.pos ((SOPredTerm.var 0).neg))) := rfl

/-- Gödel's closure axiom for positive properties under necessary entailment. -/
def godelAx2 : SOModalFormula :=
  SOModalFormula.forallPred 0 (SOModalFormula.forallPred 1
    (((SOModalFormula.pos (.var 0)).and ((SOModalFormula.forallInd 0
      ((SOModalFormula.app (.var 0) 0).imp (SOModalFormula.app (.var 1) 0))).box)).imp
      (SOModalFormula.pos (.var 1))))
lemma godelAx2_def : godelAx2 = SOModalFormula.forallPred 0 (SOModalFormula.forallPred 1
    (((SOModalFormula.pos (.var 0)).and ((SOModalFormula.forallInd 0
      ((SOModalFormula.app (.var 0) 0).imp (SOModalFormula.app (.var 1) 0))).box)).imp
      (SOModalFormula.pos (.var 1)))) := rfl

/-- Gödel's positivity axiom for godlikeness: $\mathcal{P}(G)$. -/
def godelAx3 : SOModalFormula := SOModalFormula.pos .godlike
lemma godelAx3_def : godelAx3 = SOModalFormula.pos .godlike := rfl

/-- Gödel's modal persistence axiom for positivity:
$\forall \varphi_0\, (\mathcal{P}(\varphi_0) \to \Box \mathcal{P}(\varphi_0))$. -/
def godelAx4 : SOModalFormula :=
  SOModalFormula.forallPred 0
    ((SOModalFormula.pos (.var 0)).imp ((SOModalFormula.pos (.var 0)).box))
lemma godelAx4_def : godelAx4 = SOModalFormula.forallPred 0
    ((SOModalFormula.pos (.var 0)).imp ((SOModalFormula.pos (.var 0)).box)) := rfl

/-- Gödel's positivity axiom for necessary existence: $\mathcal{P}(NE)$. -/
def godelAx5 : SOModalFormula := SOModalFormula.pos .necExist
lemma godelAx5_def : godelAx5 = SOModalFormula.pos .necExist := rfl

/-- Complete unnecessitated axiom and definition set of Gödel's ontological argument. -/
def godelAxiomSet : Set SOModalFormula :=
  {godelDefG, godelDefNE, godelAx1a, godelAx1b, godelAx2, godelAx3, godelAx4, godelAx5}
lemma godelAxiomSet_def : godelAxiomSet =
    {godelDefG, godelDefNE, godelAx1a, godelAx1b, godelAx2, godelAx3, godelAx4, godelAx5} := rfl
@[simp, grind =] theorem mem_godelAxiomSet_iff {A : SOModalFormula} :
    A ∈ godelAxiomSet ↔
      A = godelDefG ∨ A = godelDefNE ∨ A = godelAx1a ∨ A = godelAx1b ∨
        A = godelAx2 ∨ A = godelAx3 ∨ A = godelAx4 ∨ A = godelAx5 := by
  simp [godelAxiomSet_def]

/-- Necessitated ($\Box$-prefixed) axiom and definition set $\Box \mathrm{godelAxiomSet}$. -/
def necessitatedGodelAxiomSet : Set SOModalFormula := soBoxSet godelAxiomSet
lemma necessitatedGodelAxiomSet_def : necessitatedGodelAxiomSet = soBoxSet godelAxiomSet := rfl
@[simp, grind =] theorem mem_necessitatedGodelAxiomSet_iff {C : SOModalFormula} :
    C ∈ necessitatedGodelAxiomSet ↔ ∃ B ∈ godelAxiomSet, B.box = C := Iff.rfl

/-- Target formula $\exists x_1\, G(x_1)$ ("there exists a godlike being"). -/
def godelExistsFormula : SOModalFormula :=
  SOModalFormula.existsInd 1 (SOModalFormula.app .godlike 1)
lemma godelExistsFormula_def :
    godelExistsFormula = SOModalFormula.existsInd 1 (SOModalFormula.app .godlike 1) := rfl

/-- Target conclusion $\Box \exists x_1\, G(x_1)$ ("necessarily there exists a godlike being"). -/
def godelConclusionFormula : SOModalFormula := godelExistsFormula.box
lemma godelConclusionFormula_def : godelConclusionFormula = godelExistsFormula.box := rfl

/-- Possibility formula $\Diamond \exists x_0\, G(x_0)$ ("possibly there exists a godlike being").
-/
def godelDiaExistsFormula : SOModalFormula :=
  (SOModalFormula.existsInd 0 (SOModalFormula.app .godlike 0)).dia
lemma godelDiaExistsFormula_def :
    godelDiaExistsFormula = (SOModalFormula.existsInd 0 (SOModalFormula.app .godlike 0)).dia := rfl

/-- Gödel's conditional necessity theorem $G(x_0) \to \Box \exists x_1\, G(x_1)$. -/
def godelConditionalFormula : SOModalFormula :=
  (SOModalFormula.app .godlike 0).imp godelConclusionFormula
lemma godelConditionalFormula_def :
    godelConditionalFormula = (SOModalFormula.app .godlike 0).imp godelConclusionFormula := rfl

/-- First displayed step $\exists x_0\, G(x_0) \to \Box \exists x_1\, G(x_1)$ of Gödel's argument.
-/
def godelStep1Formula : SOModalFormula :=
  (SOModalFormula.existsInd 0 (SOModalFormula.app .godlike 0)).imp godelConclusionFormula
lemma godelStep1Formula_def : godelStep1Formula =
    (SOModalFormula.existsInd 0 (SOModalFormula.app .godlike 0)).imp godelConclusionFormula := rfl

/-- Second displayed step $\Diamond \exists x_0\, G(x_0) \to \Diamond \Box \exists x_1\, G(x_1)$ of
Gödel's argument. -/
def godelStep2Formula : SOModalFormula := godelDiaExistsFormula.imp godelConclusionFormula.dia
lemma godelStep2Formula_def :
    godelStep2Formula = godelDiaExistsFormula.imp godelConclusionFormula.dia := rfl

/-- Third displayed step $\Diamond \exists x_0\, G(x_0) \to \Box \exists x_1\, G(x_1)$ of Gödel's
argument. -/
def godelStep3Formula : SOModalFormula := godelDiaExistsFormula.imp godelConclusionFormula
lemma godelStep3Formula_def :
    godelStep3Formula = godelDiaExistsFormula.imp godelConclusionFormula := rfl

/-- Every formula in `godelAxiomSet` is a closed sentence. -/
theorem isClosed_of_mem_godelAxiomSet {B : SOModalFormula} (hB : B ∈ godelAxiomSet) :
    B.IsClosed := by
  have hCheck : ∀ C : SOModalFormula,
      (∀ x : ℕ, C.hasFreeInd x = false) → (∀ p : ℕ, C.hasFreePred p = false) → C.IsClosed :=
    fun _ h1 h2 ↦ ⟨h1, h2⟩
  rcases mem_godelAxiomSet_iff.mp hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine hCheck _ (fun x ↦ ?_) (fun p ↦ ?_)
    · by_cases hx : x = 0 <;> simp [hx, godelDefG_def, SOModalFormula.iff_def,
        SOModalFormula.and_def, SOModalFormula.neg_def]
    · by_cases hp : p = 0 <;> simp [hp, godelDefG_def, SOModalFormula.iff_def,
        SOModalFormula.and_def, SOModalFormula.neg_def]
  · refine hCheck _ (fun x ↦ ?_) (fun p ↦ ?_)
    · simp only [godelDefNE_def, godelEssFormula_def, SOModalFormula.existsInd_def,
        SOModalFormula.iff_def, SOModalFormula.and_def, SOModalFormula.neg_def,
        SOModalFormula.hasFreeInd, SOPredTerm.predVarBound]
      by_cases hx0 : x = 0 <;> simp [hx0]
    · simp only [godelDefNE_def, godelEssFormula_def, SOModalFormula.existsInd_def,
        SOModalFormula.iff_def, SOModalFormula.and_def, SOModalFormula.neg_def,
        SOModalFormula.hasFreePred, SOPredTerm.hasPredVar, SOPredTerm.predVarBound]
      by_cases hp0 : p = 0
      · simp [hp0]
      · by_cases hp2 : p = 2 <;> simp [hp2, Ne.symm hp0]
  · refine hCheck _ (fun _ ↦ by simp [godelAx1a_def, SOModalFormula.neg_def]) fun p ↦ ?_
    by_cases hp : p = 0 <;> simp [hp, godelAx1a_def, SOModalFormula.neg_def]
  · refine hCheck _ (fun _ ↦ by simp [godelAx1b_def, SOModalFormula.neg_def]) fun p ↦ ?_
    by_cases hp : p = 0 <;> simp [hp, godelAx1b_def, SOModalFormula.neg_def]
  · refine hCheck _ (fun x ↦ ?_) (fun p ↦ ?_)
    · by_cases hx : x = 0 <;> simp [hx, godelAx2_def, SOModalFormula.and_def,
        SOModalFormula.neg_def]
    · simp only [godelAx2_def, SOModalFormula.and_def, SOModalFormula.neg_def,
        SOModalFormula.hasFreePred, SOPredTerm.hasPredVar]
      by_cases hp0 : p = 0
      · simp [hp0]
      · by_cases hp1 : p = 1 <;> simp [hp1, Ne.symm hp0]
  · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  · refine hCheck _ (fun _ ↦ rfl) fun p ↦ ?_
    by_cases hp : p = 0 <;> simp [hp, godelAx4_def]
  · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Syntactic derivation in `SOGlobalDerivable godelAxiomSet` of Gödel's possibility lemma
$\forall \varphi_0\, (\mathcal{P}(\varphi_0) \to \Diamond \exists x_0\, \varphi_0(x_0))$. -/
theorem godel_global_derivable_pos_imp_dia_exists :
    SOGlobalDerivable godelAxiomSet
      (SOModalFormula.forallPred 0 ((SOModalFormula.pos (.var 0)).imp
        ((SOModalFormula.existsInd 0 (SOModalFormula.app (.var 0) 0)).dia))) := by
  let P₀ : SOPredTerm := .var 0; let φ0 : SOModalFormula := .app P₀ 0
  let Ex : SOModalFormula := φ0.existsInd 0
  have hElim : SOGlobalDerivable godelAxiomSet ((φ0.neg.forallInd 0).imp φ0.neg) := by
    simpa only [SOModalFormula.substInd_self] using
      (SOGlobalDerivable.axAllIndElim (Γ := godelAxiomSet) 0 0 φ0.neg rfl)
  have hToImp : SOGlobalDerivable godelAxiomSet (Ex.neg.imp (φ0.imp (.app P₀.neg 0))) :=
    so_imp_trans (so_imp_trans (so_imp_trans (.axDNE (φ0.neg.forallInd 0)) hElim)
      (so_iff_right (.axPredNeg P₀ 0))) (.axKProp (.app P₀.neg 0) φ0)
  have hAx2_01 : SOGlobalDerivable godelAxiomSet
      (((SOModalFormula.pos P₀).and (((φ0.imp (.app P₀.neg 0)).forallInd 0).box)).imp
        (SOModalFormula.pos P₀.neg)) :=
    .mp (.axAllPredElim 1 P₀.neg _ rfl)
      (.mp (.axAllPredElim 0 P₀ _ rfl) (.premise (B := godelAx2) (by simp)))
  have hAx1a_0 : SOGlobalDerivable godelAxiomSet
      ((SOModalFormula.pos P₀.neg).imp (SOModalFormula.pos P₀).neg) :=
    .mp (.axAllPredElim 0 P₀ _ rfl) (.premise (B := godelAx1a) (by simp))
  have hConj : SOGlobalDerivable godelAxiomSet (((SOModalFormula.pos P₀).and Ex.neg.box).imp
      ((SOModalFormula.pos P₀).and (((φ0.imp (.app P₀.neg 0)).forallInd 0).box))) :=
    so_and_intro_imp (so_and_left _ _)
      (so_imp_trans (so_and_right _ _) (so_box_imp (so_forallInd_imp rfl hToImp)))
  have hBot : SOGlobalDerivable godelAxiomSet
      (((SOModalFormula.pos P₀).and Ex.neg.box).imp SOModalFormula.bot) :=
    so_imp_mp2 (so_and_left _ _) (so_imp_trans hConj (so_imp_trans hAx2_01 hAx1a_0))
  exact .genPred 0 <| so_imp_trans (so_pair (SOModalFormula.pos P₀) Ex.neg.box)
    (.mp (so_comp_imp Ex.neg.box ((SOModalFormula.pos P₀).and Ex.neg.box) SOModalFormula.bot) hBot)

/-- Syntactic derivation in `SOGlobalDerivable godelAxiomSet` of $\Diamond \exists x_0\, G(x_0)$.
-/
theorem godel_global_derivable_dia_exists_godlike :
    SOGlobalDerivable godelAxiomSet godelDiaExistsFormula :=
  .mp (.mp (.axAllPredElim 0 .godlike _ rfl) godel_global_derivable_pos_imp_dia_exists)
    (.premise (B := godelAx3) (by simp))

/-- Syntactic derivation in `SOGlobalDerivable godelAxiomSet` of Gödel's essence lemma
$G(x_0) \to (G \;\mathrm{Ess}\; x_0)$. -/
theorem godel_global_derivable_godlike_imp_ess :
    SOGlobalDerivable godelAxiomSet
      ((SOModalFormula.app .godlike 0).imp (godelEssFormula .godlike 0)) := by
  let G0 : SOModalFormula := .app .godlike 0; let G1 : SOModalFormula := .app .godlike 1
  let P₂ : SOPredTerm := .var 2
  let defGBody : SOModalFormula := G0.iff (SOModalFormula.forallPred 0
    ((SOModalFormula.pos (.var 0)).imp (SOModalFormula.app (.var 0) 0)))
  have hDefG0 : SOGlobalDerivable godelAxiomSet (G0.imp (SOModalFormula.forallPred 0
      ((SOModalFormula.pos (.var 0)).imp (SOModalFormula.app (.var 0) 0)))) :=
    so_iff_left (by
      simpa only [SOModalFormula.substInd_self] using
        SOGlobalDerivable.mp (.axAllIndElim (Γ := godelAxiomSet) 0 0 defGBody rfl)
          (.premise (B := godelDefG) (by simp)))
  have hG0NegP2 : SOGlobalDerivable godelAxiomSet
      (G0.imp ((SOModalFormula.pos P₂.neg).imp (SOModalFormula.app P₂.neg 0))) :=
    so_imp_trans hDefG0 (.axAllPredElim 0 P₂.neg _ rfl)
  have hAx1b_2 : SOGlobalDerivable godelAxiomSet
      ((SOModalFormula.pos P₂).neg.imp (SOModalFormula.pos P₂.neg)) :=
    .mp (.axAllPredElim 0 P₂ _ rfl) (.premise (B := godelAx1b) (by simp))
  have hG0ToPos2 : SOGlobalDerivable godelAxiomSet
      (G0.imp ((SOModalFormula.app P₂ 0).imp (SOModalFormula.pos P₂))) := by
    have hSwap2 : SOGlobalDerivable godelAxiomSet
        (G0.imp ((SOModalFormula.pos P₂).neg.imp (SOModalFormula.app P₂ 0).neg)) :=
      so_imp_swap (so_imp_trans hAx1b_2 (so_imp_trans (so_imp_swap hG0NegP2)
        (.mp (so_comp_imp G0 (SOModalFormula.app P₂.neg 0) (SOModalFormula.app P₂ 0).neg)
          (so_iff_left (.axPredNeg P₂ 0)))))
    have hc1 : SOGlobalDerivable godelAxiomSet
        (((SOModalFormula.pos P₂).neg.imp (SOModalFormula.app P₂ 0).neg).imp
          ((SOModalFormula.app P₂ 0).imp (SOModalFormula.pos P₂).neg.neg)) :=
      so_imp_swap (so_imp_trans (so_dni (SOModalFormula.app P₂ 0))
        (so_imp_swap (so_contrapos_ax (SOModalFormula.pos P₂).neg (SOModalFormula.app P₂ 0).neg)))
    exact so_imp_trans hSwap2 (so_imp_trans hc1
      (.mp (so_comp_imp (SOModalFormula.app P₂ 0) (SOModalFormula.pos P₂).neg.neg
        (SOModalFormula.pos P₂)) (.axDNE (SOModalFormula.pos P₂))))
  have hAx4_2 : SOGlobalDerivable godelAxiomSet
      ((SOModalFormula.pos P₂).imp (SOModalFormula.pos P₂).box) :=
    .mp (.axAllPredElim 0 P₂ _ rfl) (.premise (B := godelAx4) (by simp))
  have hDefG1 : SOGlobalDerivable godelAxiomSet
      (G1.imp ((SOModalFormula.pos P₂).imp (SOModalFormula.app P₂ 1))) :=
    so_imp_trans
      (so_iff_left (.mp (.axAllIndElim 0 1 defGBody rfl) (.premise (B := godelDefG) (by simp))))
      (.axAllPredElim 0 P₂ _ rfl)
  have hBoxEntail : SOGlobalDerivable godelAxiomSet ((SOModalFormula.pos P₂).box.imp
      ((SOModalFormula.forallInd 1 (G1.imp (SOModalFormula.app P₂ 1))).box)) :=
    so_box_imp (so_forallInd_imp rfl (so_imp_swap hDefG1))
  have hBody : SOGlobalDerivable godelAxiomSet (G0.imp ((SOModalFormula.app P₂ 0).imp
      ((SOModalFormula.forallInd 1 (G1.imp (SOModalFormula.app P₂ 1))).box))) :=
    so_imp_swap (so_imp_trans (so_imp_swap hG0ToPos2)
      (.mp (so_comp_imp G0 (SOModalFormula.pos P₂) _) (so_imp_trans hAx4_2 hBoxEntail)))
  exact so_and_intro_imp (so_id G0) (so_forallPred_imp rfl hBody)

/-- Syntactic derivation in `SOGlobalDerivable godelAxiomSet` of Gödel's conditional necessity
theorem $G(x_0) \to \Box \exists x_1\, G(x_1)$. -/
theorem godel_global_derivable_godlike_imp_box_exists :
    SOGlobalDerivable godelAxiomSet godelConditionalFormula := by
  let G0 : SOModalFormula := .app .godlike 0
  let defGBody : SOModalFormula := G0.iff (SOModalFormula.forallPred 0
    ((SOModalFormula.pos (.var 0)).imp (SOModalFormula.app (.var 0) 0)))
  let defNEBody : SOModalFormula := (SOModalFormula.app .necExist 0).iff
    (SOModalFormula.forallPred 0 ((godelEssFormula (.var 0) 0).imp
      ((SOModalFormula.existsInd 1 (SOModalFormula.app (.var 0) 1)).box)))
  have hDefG_NE : SOGlobalDerivable godelAxiomSet
      (G0.imp ((SOModalFormula.pos .necExist).imp (SOModalFormula.app .necExist 0))) :=
    so_imp_trans
      (so_iff_left (by
        simpa only [SOModalFormula.substInd_self] using
          SOGlobalDerivable.mp (.axAllIndElim (Γ := godelAxiomSet) 0 0 defGBody rfl)
            (.premise (B := godelDefG) (by simp))))
      (.axAllPredElim 0 .necExist _ rfl)
  have hG0ToNE : SOGlobalDerivable godelAxiomSet (G0.imp (SOModalFormula.app .necExist 0)) :=
    .mp (so_imp_swap hDefG_NE) (.premise (B := godelAx5) (by simp))
  have hDefNE0 : SOGlobalDerivable godelAxiomSet
      ((SOModalFormula.app .necExist 0).imp
        ((godelEssFormula .godlike 0).imp godelConclusionFormula)) :=
    so_imp_trans
      (so_iff_left (by
        simpa only [SOModalFormula.substInd_self] using
          SOGlobalDerivable.mp (.axAllIndElim (Γ := godelAxiomSet) 0 0 defNEBody rfl)
            (.premise (B := godelDefNE) (by simp))))
      (.axAllPredElim 0 .godlike _ rfl)
  exact so_imp_mp2 godel_global_derivable_godlike_imp_ess (so_imp_trans hG0ToNE hDefNE0)

/-- Syntactic derivation in `SOGlobalDerivable godelAxiomSet` of Gödel's first displayed step
$\exists x_0\, G(x_0) \to \Box \exists x_1\, G(x_1)$. -/
theorem godel_global_derivable_step1 : SOGlobalDerivable godelAxiomSet godelStep1Formula :=
  so_existsInd_imp rfl godel_global_derivable_godlike_imp_box_exists

/-- Syntactic derivation in `SOGlobalDerivable godelAxiomSet` of Gödel's second displayed step
$\Diamond \exists x_0\, G(x_0) \to \Diamond \Box \exists x_1\, G(x_1)$ via the necessitation rule.
-/
theorem godel_global_derivable_step2 : SOGlobalDerivable godelAxiomSet godelStep2Formula :=
  so_dia_imp godel_global_derivable_step1

/-- Syntactic derivation in `SOGlobalDerivable godelAxiomSet` of Gödel's third displayed step
$\Diamond \exists x_0\, G(x_0) \to \Box \exists x_1\, G(x_1)$ via the $\mathrm{S5}$ axiom. -/
theorem godel_global_derivable_step3 : SOGlobalDerivable godelAxiomSet godelStep3Formula :=
  so_imp_trans godel_global_derivable_step2 (.axS5Modal godelExistsFormula)

/-- Syntactic derivation in `SOGlobalDerivable godelAxiomSet` of Gödel's final ontological
conclusion $\Box \exists x_1\, G(x_1)$. -/
theorem godel_global_derivable_conclusion :
    SOGlobalDerivable godelAxiomSet godelConclusionFormula :=
  .mp godel_global_derivable_step3 godel_global_derivable_dia_exists_godlike

/-- Syntactic derivation in `SOGlobalDerivable godelAxiomSet` of $\exists x_1\, G(x_1)$. -/
theorem godel_global_derivable_exists_godlike :
    SOGlobalDerivable godelAxiomSet godelExistsFormula :=
  .mp (.axTModal godelExistsFormula) godel_global_derivable_conclusion

/-- Local derivability of Gödel's first step from `necessitatedGodelAxiomSet`. -/
theorem godel_local_derivable_step1_of_necessitated :
    SOLocalDerivable necessitatedGodelAxiomSet godelStep1Formula :=
  soLocalDerivable_soBoxSet_of_soGlobalDerivable (fun _ h ↦ isClosed_of_mem_godelAxiomSet h)
    godel_global_derivable_step1

/-- Local derivability of Gödel's second step from `necessitatedGodelAxiomSet`. -/
theorem godel_local_derivable_step2_of_necessitated :
    SOLocalDerivable necessitatedGodelAxiomSet godelStep2Formula :=
  soLocalDerivable_soBoxSet_of_soGlobalDerivable (fun _ h ↦ isClosed_of_mem_godelAxiomSet h)
    godel_global_derivable_step2

/-- Local derivability of Gödel's third step from `necessitatedGodelAxiomSet`. -/
theorem godel_local_derivable_step3_of_necessitated :
    SOLocalDerivable necessitatedGodelAxiomSet godelStep3Formula :=
  soLocalDerivable_soBoxSet_of_soGlobalDerivable (fun _ h ↦ isClosed_of_mem_godelAxiomSet h)
    godel_global_derivable_step3

/-- Local derivability of Gödel's conclusion $\Box \exists x_1\, G(x_1)$ from
`necessitatedGodelAxiomSet`. -/
theorem godel_local_derivable_conclusion_of_necessitated :
    SOLocalDerivable necessitatedGodelAxiomSet godelConclusionFormula :=
  soLocalDerivable_soBoxSet_of_soGlobalDerivable (fun _ h ↦ isClosed_of_mem_godelAxiomSet h)
    godel_global_derivable_conclusion

/-- Multi-world, multi-individual second-order $\mathrm{S5}$ Kripke model on `W = Fin 2` and
`D = Fin 2` witnessing joint consistency and non-vacuity of `godelAxiomSet`. -/
def godelConsistentModel : SOKripkeModel (Fin 2) (Fin 2) where
  R := {p : Fin 2 × Fin 2 | p.1 = p.2}
  posExt w := {X : Fin 2 → Set (Fin 2) | (0 : Fin 2) ∈ X w}
  godlikeExt _ := {(0 : Fin 2)}
  necExistExt _ := Set.univ
lemma godelConsistentModel_def : godelConsistentModel =
    { R := {p : Fin 2 × Fin 2 | p.1 = p.2}
      posExt := fun w ↦ {X : Fin 2 → Set (Fin 2) | (0 : Fin 2) ∈ X w}
      godlikeExt := fun _ ↦ {(0 : Fin 2)}, necExistExt := fun _ ↦ Set.univ } := rfl

private instance : godelConsistentModel.R.IsRefl := ⟨fun _ ↦ rfl⟩
private instance : godelConsistentModel.R.IsTrans := ⟨fun _ _ _ h1 h2 ↦ h1.trans h2⟩
private instance : godelConsistentModel.R.IsSymm := ⟨fun _ _ h ↦ h.symm⟩

/-- Every formula in `godelAxiomSet` is globally valid in `godelConsistentModel`. -/
theorem validInModel_godelConsistentModel_of_mem_godelAxiomSet {B : SOModalFormula}
    (hB : B ∈ godelAxiomSet) : B.ValidInModel godelConsistentModel := by
  intro ρI ρP w
  rcases mem_godelAxiomSet_iff.mp hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [godelDefG_def, SOModalFormula.Satisfies, SOModalFormula.satisfies_iff,
      SOPredTerm.eval, Function.update_self, godelConsistentModel, Set.mem_singleton_iff,
      Set.mem_ofPred_eq]
    exact fun d ↦ ⟨fun hd _ hX ↦ hd ▸ hX, fun h ↦ h (fun _ ↦ {(0 : Fin 2)}) rfl⟩
  · simp only [godelDefNE_def, godelEssFormula_def, SOModalFormula.Satisfies,
      SOModalFormula.satisfies_iff, SOModalFormula.satisfies_and,
      SOModalFormula.satisfies_existsInd, SOPredTerm.eval, SOPredTerm.predVarBound,
      godelConsistentModel, Set.mem_univ, Set.mem_ofPred_eq, true_iff]
    intro d _ hEss v hwv; have hvw : v = w := hwv.symm; subst hvw; exact ⟨d, by simpa using hEss.1⟩
  · exact fun _ hneg hpos ↦ hneg hpos
  · exact fun _ hnot ↦ hnot
  · intro X _ hconj; rw [SOModalFormula.satisfies_and] at hconj
    have h0X : (0 : Fin 2) ∈ X w := by simpa [godelConsistentModel] using hconj.1
    simpa [godelConsistentModel] using hconj.2 w rfl 0 (by simpa using h0X)
  · simp [godelAx3_def, godelConsistentModel]
  · intro _ hX v hwv; have hvw : v = w := hwv.symm; subst hvw; exact hX
  · simp [godelAx5_def, godelConsistentModel]

/-- Joint non-vacuity and intended-domain consistency of `godelAxiomSet` on a nontrivial multi-world
and multi-individual second-order $\mathrm{S5}$ Kripke model. -/
theorem exists_nontrivial_s5_soKripkeModel_godelAxiomSet :
    ∃ (W D : Type) (_ : Nontrivial W) (_ : Nontrivial D) (M : SOKripkeModel W D),
      M.R.IsRefl ∧ M.R.IsTrans ∧ M.R.IsSymm ∧
        (∀ B ∈ godelAxiomSet, B.ValidInModel M) ∧
        (∀ C ∈ necessitatedGodelAxiomSet, C.ValidInModel M) ∧
        (∀ w : W, (∃ d : D, d ∈ M.godlikeExt w) ∧ (∃ d : D, d ∉ M.godlikeExt w)) := by
  refine ⟨Fin 2, Fin 2, inferInstance, inferInstance, godelConsistentModel,
    inferInstance, inferInstance, inferInstance,
    fun _ hB ↦ validInModel_godelConsistentModel_of_mem_godelAxiomSet hB,
    ?_, fun _ ↦ ⟨⟨0, rfl⟩, ⟨1, by simp [godelConsistentModel]⟩⟩⟩
  rintro _ ⟨B, hB, rfl⟩ ρI ρP _ v _
  exact validInModel_godelConsistentModel_of_mem_godelAxiomSet hB ρI ρP v

/-- Deductive consistency of `godelAxiomSet` under global second-order $\mathrm{S5}$ derivability.
-/
theorem not_soGlobalDerivable_godelAxiomSet_bot :
    ¬ SOGlobalDerivable godelAxiomSet SOModalFormula.bot := fun hbot ↦
  hbot.sound (fun _ hB ↦ validInModel_godelConsistentModel_of_mem_godelAxiomSet hB)
    (fun _ ↦ 0) (fun _ _ ↦ ∅) 0

/-- Deductive consistency of `necessitatedGodelAxiomSet` under local second-order $\mathrm{S5}$
derivability. -/
theorem not_soLocalDerivable_necessitatedGodelAxiomSet_bot :
    ¬ SOLocalDerivable necessitatedGodelAxiomSet SOModalFormula.bot := by
  intro hbot
  refine SOLocalDerivable.sound (M := godelConsistentModel)
    (ρI := fun _ ↦ 0) (ρP := fun _ _ ↦ ∅) (w := 0) hbot ?_
  rintro _ ⟨B, hB, rfl⟩ v _
  exact validInModel_godelConsistentModel_of_mem_godelAxiomSet hB (fun _ ↦ 0) (fun _ _ ↦ ∅) v

/-- Two-world second-order $\mathrm{S5}$ Kripke countermodel on `W = Fin 2` (`R = Set.univ`) and
`D = Unit` in which every unnecessitated axiom in `godelAxiomSet` holds locally at world `0`, yet
$\Box \exists x_1\, G(x_1)$ fails at world `0`. -/
def godelLocalCountermodel : SOKripkeModel (Fin 2) Unit where
  R := Set.univ
  posExt _ := {X : Fin 2 → Set Unit | () ∈ X 1}
  godlikeExt w := if w = 1 then Set.univ else ∅
  necExistExt w := if w = 1 then Set.univ else ∅
lemma godelLocalCountermodel_def : godelLocalCountermodel =
    { R := Set.univ, posExt := fun _ ↦ {X : Fin 2 → Set Unit | () ∈ X 1}
      godlikeExt := fun w ↦ if w = 1 then Set.univ else ∅
      necExistExt := fun w ↦ if w = 1 then Set.univ else ∅ } := rfl

private instance : godelLocalCountermodel.R.IsRefl := ⟨fun _ ↦ trivial⟩
private instance : godelLocalCountermodel.R.IsTrans := ⟨fun _ _ _ _ _ ↦ trivial⟩
private instance : godelLocalCountermodel.R.IsSymm := ⟨fun _ _ _ ↦ trivial⟩

/-- At world `0` of `godelLocalCountermodel`, every unnecessitated axiom and definition in
`godelAxiomSet` holds locally under any variable assignments. -/
theorem satisfies_godelLocalCountermodel_zero_of_mem_godelAxiomSet {B : SOModalFormula}
    (hB : B ∈ godelAxiomSet) (ρI : ℕ → Unit) (ρP : ℕ → (Fin 2 → Set Unit)) :
    B.Satisfies godelLocalCountermodel ρI ρP 0 := by
  rcases mem_godelAxiomSet_iff.mp hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro d; rw [SOModalFormula.satisfies_iff]
    refine ⟨fun hd ↦ by simp [godelLocalCountermodel] at hd, fun h ↦ ?_⟩
    have h1 := h (fun w ↦ if w = 1 then Set.univ else ∅) (by simp [godelLocalCountermodel])
    simp at h1
  · intro d; rw [SOModalFormula.satisfies_iff]
    refine ⟨fun hd ↦ by simp [godelLocalCountermodel] at hd, fun h ↦ ?_⟩
    let p10 : Fin 2 → Set Unit := fun w ↦ if w = 0 then Set.univ else ∅
    have hEss : (godelEssFormula (.var 0) 0).Satisfies godelLocalCountermodel
        (Function.update ρI 0 d) (Function.update ρP 0 p10) 0 := by
      rw [godelEssFormula_def, SOModalFormula.satisfies_and]
      refine ⟨by simp [p10], fun _ hY v _ _ hy ↦ ?_⟩
      match v with | ⟨0, _⟩ => simpa using hY | ⟨1, _⟩ => simp [p10] at hy
    obtain ⟨_, hy⟩ := SOModalFormula.satisfies_existsInd.mp (h p10 hEss 1 trivial); simp [p10] at hy
  · exact fun _ hneg hpos ↦ hneg hpos
  · exact fun _ hnot ↦ hnot
  · intro X _ hconj; rw [SOModalFormula.satisfies_and] at hconj
    have h1X : () ∈ X 1 := by simpa [godelLocalCountermodel] using hconj.1
    simpa [godelLocalCountermodel] using hconj.2 1 trivial () (by simpa using h1X)
  · simp [godelAx3_def, godelLocalCountermodel]
  · exact fun _ hX _ _ ↦ hX
  · simp [godelAx5_def, godelLocalCountermodel]

/-- Complete semantic refutation of unnecessitated local consequence for Gödel's argument at world
`0` of `godelLocalCountermodel`. -/
theorem exists_s5_soKripkeModel_local_godelAxiomSet_not_conclusion :
    let M := godelLocalCountermodel
    let ρI : ℕ → Unit := fun _ ↦ ()
    let ρP : ℕ → (Fin 2 → Set Unit) := fun _ _ ↦ ∅
    M.R.IsRefl ∧ M.R.IsTrans ∧ M.R.IsSymm ∧
      (∀ B ∈ godelAxiomSet, B.Satisfies M ρI ρP 0) ∧
      godelConditionalFormula.Satisfies M ρI ρP 0 ∧
      godelStep1Formula.Satisfies M ρI ρP 0 ∧
      godelDiaExistsFormula.Satisfies M ρI ρP 0 ∧
      ¬ godelStep2Formula.Satisfies M ρI ρP 0 ∧
      ¬ godelStep3Formula.Satisfies M ρI ρP 0 ∧
      ¬ godelExistsFormula.Satisfies M ρI ρP 0 ∧
      ¬ godelConclusionFormula.Satisfies M ρI ρP 0 := by
  have hdia : godelDiaExistsFormula.Satisfies godelLocalCountermodel (fun _ ↦ ()) (fun _ _ ↦ ∅) 0 :=
    SOModalFormula.satisfies_dia.mpr ⟨1, trivial,
      SOModalFormula.satisfies_existsInd.mpr ⟨(), by simp [godelLocalCountermodel]⟩⟩
  refine ⟨inferInstance, inferInstance, inferInstance,
    fun _ hB ↦ satisfies_godelLocalCountermodel_zero_of_mem_godelAxiomSet hB _ _,
    fun h0 ↦ by simp [godelLocalCountermodel] at h0, ?_, hdia, ?_, ?_, ?_, ?_⟩
  · intro hex; obtain ⟨_, hd⟩ := SOModalFormula.satisfies_existsInd.mp hex
    simp [godelLocalCountermodel] at hd
  · intro hstep2; obtain ⟨_, -, hu⟩ := SOModalFormula.satisfies_dia.mp (hstep2 hdia)
    obtain ⟨_, hd⟩ := SOModalFormula.satisfies_existsInd.mp (hu 0 trivial)
    simp [godelLocalCountermodel] at hd
  · intro hstep3; obtain ⟨_, hd⟩ := SOModalFormula.satisfies_existsInd.mp (hstep3 hdia 0 trivial)
    simp [godelLocalCountermodel] at hd
  · rw [godelExistsFormula_def, SOModalFormula.satisfies_existsInd]
    rintro ⟨_, hd⟩; simp [godelLocalCountermodel] at hd
  · intro hbox; obtain ⟨_, hd⟩ := SOModalFormula.satisfies_existsInd.mp (hbox 0 trivial)
    simp [godelLocalCountermodel] at hd

/-- Gödel's second displayed step is not locally derivable from unnecessitated `godelAxiomSet`. -/
theorem not_soLocalDerivable_godelAxiomSet_step2 :
    ¬ SOLocalDerivable godelAxiomSet godelStep2Formula := fun hderiv ↦
  let hcm := exists_s5_soKripkeModel_local_godelAxiomSet_not_conclusion
  hcm.2.2.2.2.2.2.2.1 (hderiv.sound hcm.2.2.2.1)

/-- Gödel's third displayed step is not locally derivable from unnecessitated `godelAxiomSet`. -/
theorem not_soLocalDerivable_godelAxiomSet_step3 :
    ¬ SOLocalDerivable godelAxiomSet godelStep3Formula := fun hderiv ↦
  let hcm := exists_s5_soKripkeModel_local_godelAxiomSet_not_conclusion
  hcm.2.2.2.2.2.2.2.2.1 (hderiv.sound hcm.2.2.2.1)

/-- Gödel's conclusion $\Box \exists x_1\, G(x_1)$ is not locally derivable from unnecessitated
`godelAxiomSet`. -/
theorem not_soLocalDerivable_godelAxiomSet_conclusion :
    ¬ SOLocalDerivable godelAxiomSet godelConclusionFormula := fun hderiv ↦
  let hcm := exists_s5_soKripkeModel_local_godelAxiomSet_not_conclusion
  hcm.2.2.2.2.2.2.2.2.2.2 (hderiv.sound hcm.2.2.2.1)

end GodelOntologicalArgument

end Papers.arxiv_2205_10632
