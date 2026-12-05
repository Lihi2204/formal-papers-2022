module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marco Maggesi and Cosimo Perini Brogi, "Mechanising Gödel-Löb provability logic in HOL Light",
arXiv:2205.03659v2, https://arxiv.org/abs/2205.03659, DOI: 10.1007/s10817-023-09677-z
(Journal of Automated Reasoning 67.3 (2023): 29). Original paper copyright (c) 2022–2023 Marco
Maggesi and Cosimo Perini Brogi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Logic.Modal.Correspondence
public import PaperLib.Logic.NonClassical.KripkeSemantics
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Relation

import Mathlib.Order.WellFoundedSet

/-!
# Modal Language, Kripke Semantics, and Frames for Gödel–Löb Logic

Deep embedding of the propositional modal language $\mathcal{L}$ of Maggesi and Perini Brogi
(*Mechanising Gödel-Löb provability logic in HOL Light*, `arXiv:2205.03659v2`) under standard
Lean axioms, its relational Kripke semantics (`GLForm.Holds`, `GLForm.HoldsIn`, `GLForm.Valid`),
derived modalities (`GLForm.diam`, `GLForm.dotbox`), semantic bridges to
`PaperLib.Logic.Modal.Defs.ModalFormula` and
`PaperLib.Logic.Modal.Correspondence.ModalFormula.ValidOnFrame`, and the frame classes
`GLForm.IsTransNT` (non-empty transitive Noetherian frames) and `GLForm.IsITF` (non-empty
irreflexive transitive finite frames), together with the Löb frame correspondence theorem
(`GLForm.transNT_iff_lob`), the inclusion `GLForm.isTransNT_of_isITF`, and its strictness on
infinite frames (`GLForm.exists_infinite_isTransNT_not_isITF`).

## Main declarations

- `Papers.arxiv_2205_03659.GLForm`: inductive type of propositional modal formulas with
  `false`, `true`, `atom`, `not`, `and`, `or`, `imp`, `iff`, and `box`.
- `GLForm.diam`, `GLForm.dotbox`: derived possibility and reflexive-necessity operators.
- `GLForm.Holds`, `GLForm.holds_nnfc_unfold`, `GLForm.HoldsIn`, `GLForm.Valid`: Kripke forcing,
  negation-normal-form propositional unfolding, frame validity, and class-of-frames validity.
- `GLForm.toModalFormula`, `GLForm.holds_iff_satisfies_toModalFormula`,
  `GLForm.holdsIn_iff_validOnFrame_toModalFormula`: faithful semantic bridges to
  `PaperLib.Logic.Modal` on subtype Kripke frames.
- `GLForm.IsTransNT`, `GLForm.IsTransNT.irrefl`, `GLForm.IsITF`: transitive Noetherian frames,
  irreflexivity of Noetherian frames, and irreflexive transitive finite frames.
- `GLForm.transNT_iff_lob`: Löb frame correspondence.
- `GLForm.isTransNT_of_isITF`, `GLForm.exists_infinite_isTransNT_not_isITF`: inclusion of `IsITF`
  in `IsTransNT` and infinite separation witness.
- `GLForm.ImmediateSubformula`, `GLForm.IsSubformula`, `GLForm.IsSubsentence`,
  `GLForm.subformulaList`, `GLForm.subsentenceList`: subformula and subsentence relations and
  finite enumerations.

## Source correspondence

- `GL2.tex`, Section 2.1 (Language and semantics defined):
  `GLForm` (`form`), `GLForm.Holds` (`holds`), `GLForm.HoldsIn` (`holds_in`),
  `GLForm.Valid` (`valid`).
- `GL2.tex`, Section 2.2 (Frames for GL):
  `GLForm.IsTransNT` (`TRANSNT`), `GLForm.transNT_iff_lob` (`TRANSNT_EQ_LOB`),
  `GLForm.IsTransNT.irrefl`, `GLForm.IsITF` (`ITF`), `GLForm.isTransNT_of_isITF` (`ITF_NT`).
- `GL2.tex`, Section 4.1 (Maximal consistent lists):
  `GLForm.ImmediateSubformula`, `GLForm.IsSubformula` (`SUBFORMULA`),
  `GLForm.IsSubsentence` (`SUBSENTENCE`).
- `GL2.tex`, Sections 6.1–6.2 (Labelled sequent calculus $\mathsf{G3KGL}$ and proof search):
  `GLForm.holds_nnfc_unfold` (`HOLDS_NNFC_UNFOLD`), `GLForm.diam` (`Diam`),
  `GLForm.dotbox` (`dotbox`).
-/

public section

universe w

namespace Papers.arxiv_2205_03659

/-! ### Propositional Modal Syntax -/

/-- Propositional modal formulas of $\mathcal{L}$ with all classical Boolean connectives and
necessity $\Box$, over propositional atoms represented by `String`. -/
inductive GLForm : Type
  /-- Falsity $\bot$. -/
  | false : GLForm
  /-- Truth $\top$. -/
  | true : GLForm
  /-- Propositional atom `a : String`. -/
  | atom (a : String) : GLForm
  /-- Classical negation $\neg p$. -/
  | not (p : GLForm) : GLForm
  /-- Conjunction $p \land q$. -/
  | and (p q : GLForm) : GLForm
  /-- Disjunction $p \lor q$. -/
  | or (p q : GLForm) : GLForm
  /-- Material implication $p \to q$. -/
  | imp (p q : GLForm) : GLForm
  /-- Biconditional $p \leftrightarrow q$. -/
  | iff (p q : GLForm) : GLForm
  /-- Modal necessity $\Box p$. -/
  | box (p : GLForm) : GLForm
  deriving DecidableEq, Repr

namespace GLForm

/-- Default formula $\bot$. -/
instance instInhabited : Inhabited GLForm := ⟨.false⟩

/-- `GLForm` is nontrivial ($\bot \neq \top$). -/
instance instNontrivial : Nontrivial GLForm := ⟨⟨.false, .true, by rintro ⟨⟩⟩⟩

/-- Dual possibility modality $\Diamond p := \neg \Box \neg p$. -/
def diam (p : GLForm) : GLForm := .not (.box (.not p))

lemma diam_def (p : GLForm) : p.diam = .not (.box (.not p)) := by rfl

/-- Reflexive necessity modality $\dot{\Box} p := p \land \Box p$. -/
def dotbox (p : GLForm) : GLForm := .and p (.box p)

lemma dotbox_def (p : GLForm) : p.dotbox = .and p (.box p) := by rfl

/-- Structural size of a modal formula, used for well-founded inductions. -/
def size : GLForm → ℕ
  | .false => 1
  | .true => 1
  | .atom _ => 1
  | .not p => p.size + 1
  | .and p q => p.size + q.size + 1
  | .or p q => p.size + q.size + 1
  | .imp p q => p.size + q.size + 1
  | .iff p q => p.size + q.size + 1
  | .box p => p.size + 1

lemma size_def (p : GLForm) :
    p.size = match p with
      | .false => 1
      | .true => 1
      | .atom _ => 1
      | .not q => q.size + 1
      | .and q r => q.size + r.size + 1
      | .or q r => q.size + r.size + 1
      | .imp q r => q.size + r.size + 1
      | .iff q r => q.size + r.size + 1
      | .box q => q.size + 1 := by
  cases p <;> rfl

@[simp, grind =] lemma size_false : GLForm.false.size = 1 := by rfl
@[simp, grind =] lemma size_true : GLForm.true.size = 1 := by rfl
@[simp, grind =] lemma size_atom (s : String) : (GLForm.atom s).size = 1 := by rfl
@[simp, grind =] lemma size_not (p : GLForm) : p.not.size = p.size + 1 := by rfl
@[simp, grind =] lemma size_and (p q : GLForm) : (p.and q).size = p.size + q.size + 1 := by rfl
@[simp, grind =] lemma size_or (p q : GLForm) : (p.or q).size = p.size + q.size + 1 := by rfl
@[simp, grind =] lemma size_imp (p q : GLForm) : (p.imp q).size = p.size + q.size + 1 := by rfl
@[simp, grind =] lemma size_iff (p q : GLForm) : (p.iff q).size = p.size + q.size + 1 := by rfl
@[simp, grind =] lemma size_box (p : GLForm) : p.box.size = p.size + 1 := by rfl

/-- Every formula has strictly positive structural size. -/
theorem size_pos (p : GLForm) : 0 < p.size := by
  cases p <;> simp

/-- Translation from `GLForm` into `ModalFormula String`. -/
def toModalFormula : GLForm → ModalFormula String
  | .false => .bot
  | .true => .top
  | .atom s => .var s
  | .not p => p.toModalFormula.neg
  | .and p q => p.toModalFormula.and q.toModalFormula
  | .or p q => p.toModalFormula.or q.toModalFormula
  | .imp p q => p.toModalFormula.neg.or q.toModalFormula
  | .iff p q =>
      (p.toModalFormula.neg.or q.toModalFormula).and (q.toModalFormula.neg.or p.toModalFormula)
  | .box p => p.toModalFormula.box

lemma toModalFormula_def (p : GLForm) :
    p.toModalFormula = match p with
      | .false => .bot
      | .true => .top
      | .atom s => .var s
      | .not q => q.toModalFormula.neg
      | .and q r => q.toModalFormula.and r.toModalFormula
      | .or q r => q.toModalFormula.or r.toModalFormula
      | .imp q r => q.toModalFormula.neg.or r.toModalFormula
      | .iff q r =>
          (q.toModalFormula.neg.or r.toModalFormula).and
            (r.toModalFormula.neg.or q.toModalFormula)
      | .box q => q.toModalFormula.box := by
  cases p <;> rfl

@[simp, grind =] lemma toModalFormula_false : GLForm.false.toModalFormula = .bot := by rfl
@[simp, grind =] lemma toModalFormula_true : GLForm.true.toModalFormula = .top := by rfl
@[simp, grind =] lemma toModalFormula_atom (s : String) :
    (GLForm.atom s).toModalFormula = .var s := by rfl
@[simp, grind =] lemma toModalFormula_not (p : GLForm) :
    p.not.toModalFormula = p.toModalFormula.neg := by rfl
@[simp, grind =] lemma toModalFormula_and (p q : GLForm) :
    (p.and q).toModalFormula = p.toModalFormula.and q.toModalFormula := by rfl
@[simp, grind =] lemma toModalFormula_or (p q : GLForm) :
    (p.or q).toModalFormula = p.toModalFormula.or q.toModalFormula := by rfl
@[simp, grind =] lemma toModalFormula_imp (p q : GLForm) :
    (p.imp q).toModalFormula = p.toModalFormula.neg.or q.toModalFormula := by rfl
@[simp, grind =] lemma toModalFormula_iff (p q : GLForm) :
    (p.iff q).toModalFormula =
      (p.toModalFormula.neg.or q.toModalFormula).and
        (q.toModalFormula.neg.or p.toModalFormula) := by rfl
@[simp, grind =] lemma toModalFormula_box (p : GLForm) :
    p.box.toModalFormula = p.toModalFormula.box := by rfl

/-! ### Kripke Forcing and Frame Validity -/

section Semantics

variable {W : Type w}

/-- Kripke forcing relation `Holds (W, R) V p w`: formula `p` holds at world `w` in frame
`(W, R)` under atomic valuation `V : String → W → Prop`, with modal quantification restricted
to accessible worlds `u ∈ W` satisfying `R w u`. -/
def Holds (f : Set W × (W → W → Prop)) (V : String → W → Prop) : GLForm → W → Prop
  | .false, _ => False
  | .true, _ => True
  | .atom s, w => V s w
  | .not p, w => ¬ Holds f V p w
  | .and p q, w => Holds f V p w ∧ Holds f V q w
  | .or p q, w => Holds f V p w ∨ Holds f V q w
  | .imp p q, w => Holds f V p w → Holds f V q w
  | .iff p q, w => Holds f V p w ↔ Holds f V q w
  | .box p, w => ∀ u, u ∈ f.1 ∧ f.2 w u → Holds f V p u

lemma holds_def (f : Set W × (W → W → Prop)) (V : String → W → Prop) (p : GLForm) (w : W) :
    Holds f V p w = match p with
      | .false => False
      | .true => True
      | .atom s => V s w
      | .not q => ¬ Holds f V q w
      | .and q r => Holds f V q w ∧ Holds f V r w
      | .or q r => Holds f V q w ∨ Holds f V r w
      | .imp q r => Holds f V q w → Holds f V r w
      | .iff q r => Holds f V q w ↔ Holds f V r w
      | .box q => ∀ u, u ∈ f.1 ∧ f.2 w u → Holds f V q u := by
  cases p <;> rfl

@[simp] lemma holds_false (f : Set W × (W → W → Prop)) (V : String → W → Prop) (w : W) :
    ¬ Holds f V .false w := by simp [holds_def]
@[simp] lemma holds_true (f : Set W × (W → W → Prop)) (V : String → W → Prop) (w : W) :
    Holds f V .true w := by simp [holds_def]
@[simp, grind =] lemma holds_atom (f : Set W × (W → W → Prop)) (V : String → W → Prop)
    (s : String) (w : W) : Holds f V (.atom s) w ↔ V s w := by rfl
@[simp, grind =] lemma holds_not (f : Set W × (W → W → Prop)) (V : String → W → Prop)
    (p : GLForm) (w : W) : Holds f V (.not p) w ↔ ¬ Holds f V p w := by rfl
@[simp, grind =] lemma holds_and (f : Set W × (W → W → Prop)) (V : String → W → Prop)
    (p q : GLForm) (w : W) :
    Holds f V (.and p q) w ↔ Holds f V p w ∧ Holds f V q w := by rfl
@[simp, grind =] lemma holds_or (f : Set W × (W → W → Prop)) (V : String → W → Prop)
    (p q : GLForm) (w : W) :
    Holds f V (.or p q) w ↔ Holds f V p w ∨ Holds f V q w := by rfl
@[simp, grind =] lemma holds_imp (f : Set W × (W → W → Prop)) (V : String → W → Prop)
    (p q : GLForm) (w : W) :
    Holds f V (.imp p q) w ↔ (Holds f V p w → Holds f V q w) := by rfl
@[simp, grind =] lemma holds_iff (f : Set W × (W → W → Prop)) (V : String → W → Prop)
    (p q : GLForm) (w : W) :
    Holds f V (.iff p q) w ↔ (Holds f V p w ↔ Holds f V q w) := by rfl
@[simp, grind =] lemma holds_box (f : Set W × (W → W → Prop)) (V : String → W → Prop)
    (p : GLForm) (w : W) :
    Holds f V (.box p) w ↔ ∀ u, u ∈ f.1 ∧ f.2 w u → Holds f V p u := by rfl

/-- Forcing characterization for the derived possibility modality $\Diamond p$. -/
@[simp, grind =]
theorem holds_diam (f : Set W × (W → W → Prop)) (V : String → W → Prop) (p : GLForm) (w : W) :
    Holds f V p.diam w ↔ ∃ u, u ∈ f.1 ∧ f.2 w u ∧ Holds f V p u := by
  simp [diam_def]

/-- Forcing characterization for the derived reflexive necessity modality $\dot{\Box} p$. -/
@[simp, grind =]
theorem holds_dotbox (f : Set W × (W → W → Prop)) (V : String → W → Prop) (p : GLForm) (w : W) :
    Holds f V p.dotbox w ↔ Holds f V p w ∧ ∀ u, u ∈ f.1 ∧ f.2 w u → Holds f V p u := by
  simp [dotbox_def]

/-- Negation-normal-form propositional unfolding equivalences for `GLForm.Holds`, expressing
material implication and biconditional purely in terms of meta-level negation, conjunction, and
disjunction. -/
theorem holds_nnfc_unfold (f : Set W × (W → W → Prop)) (V : String → W → Prop)
    (p q : GLForm) (w : W) :
    (Holds f V (.imp p q) w ↔ ¬ Holds f V p w ∨ Holds f V q w) ∧
      (Holds f V (.iff p q) w ↔
        (¬ Holds f V p w ∨ Holds f V q w) ∧ (¬ Holds f V q w ∨ Holds f V p w)) := by
  simp only [holds_imp, holds_iff, imp_iff_not_or]
  tauto

/-- Bridge between `GLForm.Holds` on a subset frame `(S, R)` and `ModalFormula.Satisfies` on the
induced subtype Kripke frame. -/
theorem holds_iff_satisfies_toModalFormula (S : Set W) (R : W → W → Prop) (V : String → W → Prop)
    (p : GLForm) (w : S) :
    Holds (S, R) V p w.1 ↔
      p.toModalFormula.Satisfies ({q : S × S | R q.1.1 q.2.1} : SetRel S S)
        (fun s ↦ {u : S | V s u.1}) w := by
  induction p generalizing w with
  | false => simp
  | true => simp
  | atom s => simp
  | not p ih => simp [ih w]
  | and p q ihp ihq => simp [ihp w, ihq w]
  | or p q ihp ihq => simp [ihp w, ihq w]
  | imp p q ihp ihq =>
    simp only [holds_imp, toModalFormula_imp, ModalFormula.satisfies_or,
      ModalFormula.satisfies_neg, ← ihp w, ← ihq w, imp_iff_not_or]
  | iff p q ihp ihq =>
    simp only [holds_iff, toModalFormula_iff, ModalFormula.satisfies_and,
      ModalFormula.satisfies_or, ModalFormula.satisfies_neg, ← ihp w, ← ihq w]
    tauto
  | box p ih =>
    simp only [holds_box, toModalFormula_box, ModalFormula.satisfies_box, Set.mem_ofPred_eq]
    refine ⟨fun h u hu ↦ (ih u).mp (h u.1 ⟨u.2, hu⟩), fun h u ⟨huS, hwu⟩ ↦ ?_⟩
    exact (ih ⟨u, huS⟩).mpr (h ⟨u, huS⟩ hwu)

/-- Frame validity `HoldsIn f p`: formula `p` holds at every world `w ∈ f.1` under every
atomic valuation `V : String → W → Prop`. -/
def HoldsIn (f : Set W × (W → W → Prop)) (p : GLForm) : Prop :=
  ∀ (V : String → W → Prop) (w : W), w ∈ f.1 → Holds f V p w

lemma holdsIn_def (f : Set W × (W → W → Prop)) (p : GLForm) :
    HoldsIn f p = ∀ (V : String → W → Prop) (w : W), w ∈ f.1 → Holds f V p w := by rfl

@[simp, grind =]
theorem holdsIn_iff {f : Set W × (W → W → Prop)} {p : GLForm} :
    HoldsIn f p ↔ ∀ (V : String → W → Prop) (w : W), w ∈ f.1 → Holds f V p w := by rfl

/-- Equivalence between `GLForm.HoldsIn (S, R) p` and `ModalFormula.ValidOnFrame` on the induced
subtype relation `{q : S × S | R q.1.1 q.2.1}`. -/
theorem holdsIn_iff_validOnFrame_toModalFormula (S : Set W) (R : W → W → Prop) (p : GLForm) :
    HoldsIn (S, R) p ↔
      p.toModalFormula.ValidOnFrame ({q : S × S | R q.1.1 q.2.1} : SetRel S S) := by
  rw [holdsIn_iff, ModalFormula.validOnFrame_iff]
  constructor
  · intro h V w
    let V' : String → W → Prop := fun s x ↦ ∃ hx : x ∈ S, ⟨x, hx⟩ ∈ V s
    have hsat := (holds_iff_satisfies_toModalFormula S R V' p w).mp (h V' w.1 w.2)
    have hVeq : (fun s ↦ {u : S | V' s u.1}) = V := by
      ext s u
      exact ⟨fun ⟨_, hu⟩ ↦ hu, fun hu ↦ ⟨u.2, hu⟩⟩
    rwa [hVeq] at hsat
  · intro h V w hw
    exact (holds_iff_satisfies_toModalFormula S R V p ⟨w, hw⟩).mpr
      (h (fun s ↦ {u : S | V s u.1}) ⟨w, hw⟩)

/-- Validity of a formula `p` over a class of frames `L : Set (Set W × (W → W → Prop))`. -/
def Valid (L : Set (Set W × (W → W → Prop))) (p : GLForm) : Prop :=
  ∀ f ∈ L, HoldsIn f p

lemma valid_def (L : Set (Set W × (W → W → Prop))) (p : GLForm) :
    Valid L p = ∀ f ∈ L, HoldsIn f p := by rfl

@[simp, grind =]
theorem valid_iff {L : Set (Set W × (W → W → Prop))} {p : GLForm} :
    Valid L p ↔ ∀ f ∈ L, HoldsIn f p := by rfl

/-- Class-of-frames validity is antitone in the class of frames. -/
theorem Valid.mono {L₁ L₂ : Set (Set W × (W → W → Prop))} (hsub : L₁ ⊆ L₂) {p : GLForm}
    (h : Valid L₂ p) : Valid L₁ p := by
  rw [valid_iff] at h ⊢
  exact fun f hf ↦ h f (hsub hf)

/-- Modus ponens for frame validity. -/
theorem HoldsIn.mp {f : Set W × (W → W → Prop)} {p q : GLForm}
    (hpq : HoldsIn f (.imp p q)) (hp : HoldsIn f p) : HoldsIn f q := by
  rw [holdsIn_iff] at hpq hp ⊢
  exact fun V w hw ↦ (holds_imp f V p q w).mp (hpq V w hw) (hp V w hw)

/-- Necessitation rule for frame validity. -/
theorem HoldsIn.box {f : Set W × (W → W → Prop)} {p : GLForm}
    (hp : HoldsIn f p) : HoldsIn f (.box p) := by
  rw [holdsIn_iff] at hp ⊢
  exact fun V w _ ↦ (holds_box f V p w).mpr fun u ⟨hu, _⟩ ↦ hp V u hu

/-- Modus ponens for class-of-frames validity. -/
theorem Valid.mp {L : Set (Set W × (W → W → Prop))} {p q : GLForm}
    (hpq : Valid L (.imp p q)) (hp : Valid L p) : Valid L q := by
  rw [valid_iff] at hpq hp ⊢
  exact fun f hf ↦ (hpq f hf).mp (hp f hf)

/-- Necessitation rule for class-of-frames validity. -/
theorem Valid.box {L : Set (Set W × (W → W → Prop))} {p : GLForm}
    (hp : Valid L p) : Valid L (.box p) := by
  rw [valid_iff] at hp ⊢
  exact fun f hf ↦ (hp f hf).box

/-! ### Frame Classes `IsTransNT` and `IsITF` and Löb Frame Correspondence -/

/-- Non-empty transitive Noetherian (conversely well-founded) Kripke frames `(S, R)` on a world
type `W`, with `R` supported on `S × S`. -/
def IsTransNT (f : Set W × (W → W → Prop)) : Prop :=
  f.1.Nonempty ∧
    (∀ x y, f.2 x y → x ∈ f.1 ∧ y ∈ f.1) ∧
    (∀ x y z, x ∈ f.1 → y ∈ f.1 → z ∈ f.1 → f.2 x y → f.2 y z → f.2 x z) ∧
    WellFounded (fun x y ↦ f.2 y x)

lemma isTransNT_def (f : Set W × (W → W → Prop)) :
    IsTransNT f =
      (f.1.Nonempty ∧
        (∀ x y, f.2 x y → x ∈ f.1 ∧ y ∈ f.1) ∧
        (∀ x y z, x ∈ f.1 → y ∈ f.1 → z ∈ f.1 → f.2 x y → f.2 y z → f.2 x z) ∧
        WellFounded (fun x y ↦ f.2 y x)) := by rfl

@[simp, grind =]
theorem isTransNT_iff {f : Set W × (W → W → Prop)} :
    IsTransNT f ↔
      f.1.Nonempty ∧
        (∀ x y, f.2 x y → x ∈ f.1 ∧ y ∈ f.1) ∧
        (∀ x y z, x ∈ f.1 → y ∈ f.1 → z ∈ f.1 → f.2 x y → f.2 y z → f.2 x z) ∧
        WellFounded (fun x y ↦ f.2 y x) := by rfl

/-- Every Noetherian frame is irreflexive on its world set, since `R x x` would generate an
infinite ascending `R`-chain. -/
theorem IsTransNT.irrefl {f : Set W × (W → W → Prop)} (h : IsTransNT f) {x : W} :
    ¬ f.2 x x := by
  have hacc : Acc (fun u v ↦ f.2 v u) x := h.2.2.2.apply x
  induction hacc with
  | intro z _ ih => exact fun hzz ↦ ih z hzz hzz

/-- The set of all `IsTransNT` frames on world type `W`. -/
def transNTClass (W : Type w) : Set (Set W × (W → W → Prop)) := {f | IsTransNT f}

lemma transNTClass_def (W : Type w) : transNTClass W = {f | IsTransNT f} := by rfl

@[simp, grind =]
theorem mem_transNTClass_iff {f : Set W × (W → W → Prop)} :
    f ∈ transNTClass W ↔ IsTransNT f := by rfl

/-- The Gödel–Löb axiom schema $\Box(\Box p \to p) \to \Box p$. -/
def lobSchema (p : GLForm) : GLForm := .imp (.box (.imp (.box p) p)) (.box p)

lemma lobSchema_def (p : GLForm) : lobSchema p = .imp (.box (.imp (.box p) p)) (.box p) := by rfl

/-- Löb frame correspondence: for any frame `(S, R)` with `R` supported on `S × S`, transitivity
on `S` together with converse well-foundedness of `R` is equivalent to frame validity of the
Gödel–Löb schema $\Box(\Box p \to p) \to \Box p$ for all modal formulas `p`. -/
theorem transNT_iff_lob (S : Set W) (R : W → W → Prop)
    (hdom : ∀ x y, R x y → x ∈ S ∧ y ∈ S) :
    ((∀ x y z, x ∈ S → y ∈ S → z ∈ S → R x y → R y z → R x z) ∧
        WellFounded (fun x y ↦ R y x)) ↔
      ∀ p : GLForm, HoldsIn (S, R) (lobSchema p) := by
  let Rs : S → S → Prop := fun x y ↦ R x.1 y.1
  have hsub_iff :
      ((∀ x y z, x ∈ S → y ∈ S → z ∈ S → R x y → R y z → R x z) ∧
          WellFounded (fun x y ↦ R y x)) ↔
        ((∀ w u v : S, Rs w u → Rs u v → Rs w v) ∧ WellFounded (fun u v : S ↦ Rs v u)) := by
    refine ⟨fun ⟨htr, hwf⟩ ↦ ⟨fun w u v hwu huv ↦ htr w.1 u.1 v.1 w.2 u.2 v.2 hwu huv, ?_⟩,
      fun ⟨htr, hwf⟩ ↦ ⟨fun x y z hx hy hz hxy hyz ↦ htr ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ hxy hyz, ?_⟩⟩
    · exact InvImage.wf Subtype.val hwf
    · rw [WellFounded.wellFounded_iff_has_min] at hwf ⊢
      intro T ⟨t₀, ht₀⟩
      by_cases hTS : (T ∩ S).Nonempty
      · let T' : Set S := {s : S | s.1 ∈ T}
        obtain ⟨t₁, ht₁T, ht₁S⟩ := hTS
        obtain ⟨m, hmT, hmMax⟩ := hwf T' ⟨⟨t₁, ht₁S⟩, ht₁T⟩
        refine ⟨m.1, hmT, fun z hzT hmz ↦ hmMax ⟨z, (hdom m.1 z hmz).2⟩ hzT hmz⟩
      · refine ⟨t₀, ht₀, fun z hzT ht₀z ↦ hTS ⟨z, hzT, (hdom t₀ z ht₀z).2⟩⟩
  rw [hsub_iff, ← UnimodalFormula.frameValid_loebFormula_iff Rs "p"]
  refine ⟨fun hValid p V w hw ↦ ?_, fun hLob V w hBoxImp ↦ ?_⟩
  · rw [lobSchema_def, holds_imp, holds_box, holds_box]
    intro hBoxImp
    let V' : String → Set S := fun _ ↦ {u : S | Holds (S, R) V p u.1}
    have hprem : UnimodalFormula.satisfies Rs V' ⟨w, hw⟩
        (UnimodalFormula.box
          ((UnimodalFormula.box (UnimodalFormula.var "p")).imp (UnimodalFormula.var "p"))) := by
      intro x hwx hxBox
      exact (holds_imp (S, R) V (.box p) p x.1).mp (hBoxImp x.1 ⟨x.2, hwx⟩)
        ((holds_box (S, R) V p x.1).mpr fun y ⟨hyS, hxy⟩ ↦ hxBox ⟨y, hyS⟩ hxy)
    intro u ⟨huS, hwu⟩
    exact hValid V' ⟨w, hw⟩ hprem ⟨u, huS⟩ hwu
  · let V' : String → W → Prop := fun s x ↦ ∃ hx : x ∈ S, ⟨x, hx⟩ ∈ V s
    have hprem : Holds (S, R) V' (.box (.imp (.box (.atom "p")) (.atom "p"))) w.1 := by
      rw [holds_box]
      intro u ⟨huS, hwu⟩
      rw [holds_imp, holds_box, holds_atom]
      intro huBox
      refine ⟨huS, hBoxImp ⟨u, huS⟩ hwu fun z huz ↦ ?_⟩
      obtain ⟨_, hzV⟩ := (holds_atom (S, R) V' "p" z.1).mp (huBox z.1 ⟨z.2, huz⟩)
      exact hzV
    intro u hwu
    have hlob := (holds_imp (S, R) V' _ _ w.1).mp
      (lobSchema_def (.atom "p") ▸ hLob (.atom "p") V' w.1 w.2) hprem
    obtain ⟨_, huV⟩ := (holds_atom (S, R) V' "p" u.1).mp
      ((holds_box (S, R) V' (.atom "p") w.1).mp hlob u.1 ⟨u.2, hwu⟩)
    exact huV

/-- Non-empty irreflexive transitive finite Kripke frames `(S, R)` on a world type `W`, with `R`
supported on `S × S`. -/
def IsITF (f : Set W × (W → W → Prop)) : Prop :=
  f.1.Nonempty ∧
    (∀ x y, f.2 x y → x ∈ f.1 ∧ y ∈ f.1) ∧
    f.1.Finite ∧
    (∀ x ∈ f.1, ¬ f.2 x x) ∧
    (∀ x y z, x ∈ f.1 → y ∈ f.1 → z ∈ f.1 → f.2 x y → f.2 y z → f.2 x z)

lemma isITF_def (f : Set W × (W → W → Prop)) :
    IsITF f =
      (f.1.Nonempty ∧
        (∀ x y, f.2 x y → x ∈ f.1 ∧ y ∈ f.1) ∧
        f.1.Finite ∧
        (∀ x ∈ f.1, ¬ f.2 x x) ∧
        (∀ x y z, x ∈ f.1 → y ∈ f.1 → z ∈ f.1 → f.2 x y → f.2 y z → f.2 x z)) := by rfl

@[simp, grind =]
theorem isITF_iff {f : Set W × (W → W → Prop)} :
    IsITF f ↔
      f.1.Nonempty ∧
        (∀ x y, f.2 x y → x ∈ f.1 ∧ y ∈ f.1) ∧
        f.1.Finite ∧
        (∀ x ∈ f.1, ¬ f.2 x x) ∧
        (∀ x y z, x ∈ f.1 → y ∈ f.1 → z ∈ f.1 → f.2 x y → f.2 y z → f.2 x z) := by rfl

/-- The set of all `IsITF` frames on world type `W`. -/
def itfClass (W : Type w) : Set (Set W × (W → W → Prop)) := {f | IsITF f}

lemma itfClass_def (W : Type w) : itfClass W = {f | IsITF f} := by rfl

@[simp, grind =]
theorem mem_itfClass_iff {f : Set W × (W → W → Prop)} : f ∈ itfClass W ↔ IsITF f := by rfl

/-- Every non-empty irreflexive transitive finite frame is transitive and Noetherian. -/
theorem isTransNT_of_isITF {f : Set W × (W → W → Prop)} (h : IsITF f) : IsTransNT f := by
  obtain ⟨hne, hdom, hfin, hirr, htr⟩ := h
  refine ⟨hne, hdom, htr, ?_⟩
  have hfinSub : Finite f.1 := hfin.to_subtype
  let Rs : f.1 → f.1 → Prop := fun x y ↦ f.2 x.1 y.1
  have hvalid : UnimodalFormula.FrameValid Rs (UnimodalFormula.loebFormula "p") :=
    UnimodalFormula.frameValid_loebFormula_of_finite_trans_irrefl Rs "p"
      (fun a b c hab hbc ↦ htr a.1 b.1 c.1 a.2 b.2 c.2 hab hbc)
      (fun a ↦ hirr a.1 a.2)
  have hwf_sub : WellFounded (fun u v : f.1 ↦ Rs v u) :=
    ((UnimodalFormula.frameValid_loebFormula_iff Rs "p").mp hvalid).2
  rw [WellFounded.wellFounded_iff_has_min] at hwf_sub ⊢
  intro T ⟨t₀, ht₀⟩
  by_cases hTS : (T ∩ f.1).Nonempty
  · obtain ⟨t₁, ht₁T, ht₁S⟩ := hTS
    obtain ⟨m, hmT, hmMax⟩ := hwf_sub {s : f.1 | s.1 ∈ T} ⟨⟨t₁, ht₁S⟩, ht₁T⟩
    exact ⟨m.1, hmT, fun z hzT hmz ↦ hmMax ⟨z, (hdom m.1 z hmz).2⟩ hzT hmz⟩
  · exact ⟨t₀, ht₀, fun z hzT ht₀z ↦ hTS ⟨z, hzT, (hdom t₀ z ht₀z).2⟩⟩

/-- Set inclusion `itfClass W ⊆ transNTClass W`. -/
theorem itfClass_subset_transNTClass (W : Type w) : itfClass W ⊆ transNTClass W := by
  intro _ hf
  rw [mem_itfClass_iff] at hf
  exact mem_transNTClass_iff.mpr (isTransNT_of_isITF hf)

/-- Validity in `transNTClass W` implies validity in `itfClass W`. -/
theorem valid_itfClass_of_valid_transNTClass {p : GLForm} (h : Valid (transNTClass W) p) :
    Valid (itfClass W) p :=
  h.mono (itfClass_subset_transNTClass W)

/-- `(Fin 3, (<))` is a nontrivial 3-element `IsITF` frame with a nonempty accessibility
relation. -/
theorem exists_nontrivial_isITF :
    ∃ (W : Type) (_ : Nontrivial W) (f : Set W × (W → W → Prop)),
      IsITF f ∧ ∃ x y, f.2 x y :=
  ⟨Fin 3, inferInstance, (Set.univ, (· < ·)),
    ⟨⟨0, trivial⟩, fun _ _ _ ↦ ⟨trivial, trivial⟩, Set.finite_univ,
      fun _ _ ↦ Nat.lt_irrefl _, fun _ _ _ _ _ _ h₁ h₂ ↦ Nat.lt_trans h₁ h₂⟩,
    ⟨0, 1, by decide⟩⟩

/-- `(Set.univ : Set ℕ, (· > ·))` is transitive and Noetherian (`IsTransNT`) yet infinite
(`¬ IsITF`), witnessing that `itfClass ℕ` is a strict subset of `transNTClass ℕ`. -/
theorem exists_infinite_isTransNT_not_isITF :
    ∃ f : Set ℕ × (ℕ → ℕ → Prop), IsTransNT f ∧ ¬ IsITF f := by
  refine ⟨(Set.univ, fun m n ↦ n < m), ?_, ?_⟩
  · exact ⟨⟨0, trivial⟩, fun _ _ _ ↦ ⟨trivial, trivial⟩,
      fun _ _ _ _ _ _ h₁ h₂ ↦ Nat.lt_trans h₂ h₁, Nat.lt_wfRel.wf⟩
  · intro hITF
    exact Set.infinite_univ hITF.2.2.1

end Semantics

/-! ### Subformulas and Subsentences -/

/-- Immediate subformula relation: `q` is an immediate constituent of `p`. -/
inductive ImmediateSubformula : GLForm → GLForm → Prop
  | not (p : GLForm) : ImmediateSubformula p (.not p)
  | and_left (p q : GLForm) : ImmediateSubformula p (.and p q)
  | and_right (p q : GLForm) : ImmediateSubformula q (.and p q)
  | or_left (p q : GLForm) : ImmediateSubformula p (.or p q)
  | or_right (p q : GLForm) : ImmediateSubformula q (.or p q)
  | imp_left (p q : GLForm) : ImmediateSubformula p (.imp p q)
  | imp_right (p q : GLForm) : ImmediateSubformula q (.imp p q)
  | iff_left (p q : GLForm) : ImmediateSubformula p (.iff p q)
  | iff_right (p q : GLForm) : ImmediateSubformula q (.iff p q)
  | box (p : GLForm) : ImmediateSubformula p (.box p)

/-- Subformula relation `IsSubformula q p`, defined as the reflexive transitive closure of
`GLForm.ImmediateSubformula`. -/
def IsSubformula (q p : GLForm) : Prop :=
  Relation.ReflTransGen ImmediateSubformula q p

lemma isSubformula_def (q p : GLForm) :
    IsSubformula q p = Relation.ReflTransGen ImmediateSubformula q p := by rfl

@[simp]
theorem isSubformula_refl (p : GLForm) : IsSubformula p p := by
  exact Relation.ReflTransGen.refl

/-- Transitivity of `GLForm.IsSubformula`. -/
theorem IsSubformula.trans {r q p : GLForm} (hrq : IsSubformula r q) (hqp : IsSubformula q p) :
    IsSubformula r p := by
  exact Relation.ReflTransGen.trans hrq hqp

/-- Every immediate subformula of `p` is a subformula of `p`. -/
theorem IsSubformula.of_immediate {q p : GLForm} (h : ImmediateSubformula q p) :
    IsSubformula q p := by
  exact Relation.ReflTransGen.single h

/-- Immediate subformulas have strictly smaller structural size. -/
theorem size_lt_of_immediateSubformula {q p : GLForm} (h : ImmediateSubformula q p) :
    q.size < p.size := by
  cases h <;> simp

/-- Subformulas have structural size bounded by that of the ambient formula. -/
theorem size_le_of_isSubformula {q p : GLForm} (h : IsSubformula q p) : q.size ≤ p.size := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans (le_of_lt (size_lt_of_immediateSubformula hstep))

/-- Explicit list of all subformulas of a formula `p`. -/
def subformulaList : GLForm → List GLForm
  | .false => [.false]
  | .true => [.true]
  | .atom s => [.atom s]
  | .not p => .not p :: p.subformulaList
  | .and p q => .and p q :: (p.subformulaList ++ q.subformulaList)
  | .or p q => .or p q :: (p.subformulaList ++ q.subformulaList)
  | .imp p q => .imp p q :: (p.subformulaList ++ q.subformulaList)
  | .iff p q => .iff p q :: (p.subformulaList ++ q.subformulaList)
  | .box p => .box p :: p.subformulaList

lemma subformulaList_def (p : GLForm) :
    p.subformulaList = match p with
      | .false => [.false]
      | .true => [.true]
      | .atom s => [.atom s]
      | .not q => .not q :: q.subformulaList
      | .and q r => .and q r :: (q.subformulaList ++ r.subformulaList)
      | .or q r => .or q r :: (q.subformulaList ++ r.subformulaList)
      | .imp q r => .imp q r :: (q.subformulaList ++ r.subformulaList)
      | .iff q r => .iff q r :: (q.subformulaList ++ r.subformulaList)
      | .box q => .box q :: q.subformulaList := by
  cases p <;> rfl

@[simp, grind =] lemma subformulaList_false : GLForm.false.subformulaList = [.false] := by rfl
@[simp, grind =] lemma subformulaList_true : GLForm.true.subformulaList = [.true] := by rfl
@[simp, grind =] lemma subformulaList_atom (s : String) :
    (GLForm.atom s).subformulaList = [.atom s] := by rfl
@[simp, grind =] lemma subformulaList_not (p : GLForm) :
    p.not.subformulaList = .not p :: p.subformulaList := by rfl
@[simp, grind =] lemma subformulaList_and (p q : GLForm) :
    (p.and q).subformulaList = .and p q :: (p.subformulaList ++ q.subformulaList) := by rfl
@[simp, grind =] lemma subformulaList_or (p q : GLForm) :
    (p.or q).subformulaList = .or p q :: (p.subformulaList ++ q.subformulaList) := by rfl
@[simp, grind =] lemma subformulaList_imp (p q : GLForm) :
    (p.imp q).subformulaList = .imp p q :: (p.subformulaList ++ q.subformulaList) := by rfl
@[simp, grind =] lemma subformulaList_iff (p q : GLForm) :
    (p.iff q).subformulaList = .iff p q :: (p.subformulaList ++ q.subformulaList) := by rfl
@[simp, grind =] lemma subformulaList_box (p : GLForm) :
    p.box.subformulaList = .box p :: p.subformulaList := by rfl

@[simp]
theorem self_mem_subformulaList (p : GLForm) : p ∈ p.subformulaList := by
  cases p <;> simp

private lemma subformulaList_subset_of_immediate {q p : GLForm} (h : ImmediateSubformula q p) :
    ∀ r ∈ q.subformulaList, r ∈ p.subformulaList := by
  cases h <;> intro r hr <;> simp [hr]

/-- Membership in `p.subformulaList` coincides with `IsSubformula q p`. -/
theorem mem_subformulaList_iff {q p : GLForm} : q ∈ p.subformulaList ↔ IsSubformula q p := by
  constructor
  · induction p with
    | false | true | atom _ =>
      intro h; simp only [subformulaList_false, subformulaList_true, subformulaList_atom,
        List.mem_singleton] at h; exact h ▸ isSubformula_refl _
    | not p ih =>
      intro h; rcases List.mem_cons.mp h with rfl | hm
      · exact isSubformula_refl _
      · exact (ih hm).trans (IsSubformula.of_immediate (.not p))
    | and p₁ p₂ ih₁ ih₂ =>
      intro h; rcases List.mem_cons.mp h with rfl | hm
      · exact isSubformula_refl _
      · exact (List.mem_append.mp hm).elim
          (fun h₁ ↦ (ih₁ h₁).trans (IsSubformula.of_immediate (.and_left p₁ p₂)))
          (fun h₂ ↦ (ih₂ h₂).trans (IsSubformula.of_immediate (.and_right p₁ p₂)))
    | or p₁ p₂ ih₁ ih₂ =>
      intro h; rcases List.mem_cons.mp h with rfl | hm
      · exact isSubformula_refl _
      · exact (List.mem_append.mp hm).elim
          (fun h₁ ↦ (ih₁ h₁).trans (IsSubformula.of_immediate (.or_left p₁ p₂)))
          (fun h₂ ↦ (ih₂ h₂).trans (IsSubformula.of_immediate (.or_right p₁ p₂)))
    | imp p₁ p₂ ih₁ ih₂ =>
      intro h; rcases List.mem_cons.mp h with rfl | hm
      · exact isSubformula_refl _
      · exact (List.mem_append.mp hm).elim
          (fun h₁ ↦ (ih₁ h₁).trans (IsSubformula.of_immediate (.imp_left p₁ p₂)))
          (fun h₂ ↦ (ih₂ h₂).trans (IsSubformula.of_immediate (.imp_right p₁ p₂)))
    | iff p₁ p₂ ih₁ ih₂ =>
      intro h; rcases List.mem_cons.mp h with rfl | hm
      · exact isSubformula_refl _
      · exact (List.mem_append.mp hm).elim
          (fun h₁ ↦ (ih₁ h₁).trans (IsSubformula.of_immediate (.iff_left p₁ p₂)))
          (fun h₂ ↦ (ih₂ h₂).trans (IsSubformula.of_immediate (.iff_right p₁ p₂)))
    | box p ih =>
      intro h; rcases List.mem_cons.mp h with rfl | hm
      · exact isSubformula_refl _
      · exact (ih hm).trans (IsSubformula.of_immediate (.box p))
  · intro h; induction h with
    | refl => exact self_mem_subformulaList q
    | tail _ hstep ih => exact subformulaList_subset_of_immediate hstep q ih

/-- Subformula closure under negation. -/
theorem IsSubformula.of_not {q p : GLForm} (h : IsSubformula (.not q) p) : IsSubformula q p :=
  (IsSubformula.of_immediate (.not q)).trans h
/-- Subformula closure under left conjunct. -/
theorem IsSubformula.of_and_left {q r p : GLForm} (h : IsSubformula (.and q r) p) :
    IsSubformula q p := (IsSubformula.of_immediate (.and_left q r)).trans h
/-- Subformula closure under right conjunct. -/
theorem IsSubformula.of_and_right {q r p : GLForm} (h : IsSubformula (.and q r) p) :
    IsSubformula r p := (IsSubformula.of_immediate (.and_right q r)).trans h
/-- Subformula closure under left disjunct. -/
theorem IsSubformula.of_or_left {q r p : GLForm} (h : IsSubformula (.or q r) p) :
    IsSubformula q p := (IsSubformula.of_immediate (.or_left q r)).trans h
/-- Subformula closure under right disjunct. -/
theorem IsSubformula.of_or_right {q r p : GLForm} (h : IsSubformula (.or q r) p) :
    IsSubformula r p := (IsSubformula.of_immediate (.or_right q r)).trans h
/-- Subformula closure under implication antecedent. -/
theorem IsSubformula.of_imp_left {q r p : GLForm} (h : IsSubformula (.imp q r) p) :
    IsSubformula q p := (IsSubformula.of_immediate (.imp_left q r)).trans h
/-- Subformula closure under implication consequent. -/
theorem IsSubformula.of_imp_right {q r p : GLForm} (h : IsSubformula (.imp q r) p) :
    IsSubformula r p := (IsSubformula.of_immediate (.imp_right q r)).trans h
/-- Subformula closure under biconditional left side. -/
theorem IsSubformula.of_iff_left {q r p : GLForm} (h : IsSubformula (.iff q r) p) :
    IsSubformula q p := (IsSubformula.of_immediate (.iff_left q r)).trans h
/-- Subformula closure under biconditional right side. -/
theorem IsSubformula.of_iff_right {q r p : GLForm} (h : IsSubformula (.iff q r) p) :
    IsSubformula r p := (IsSubformula.of_immediate (.iff_right q r)).trans h
/-- Subformula closure under necessity $\Box$. -/
theorem IsSubformula.of_box {q p : GLForm} (h : IsSubformula (.box q) p) : IsSubformula q p :=
  (IsSubformula.of_immediate (.box q)).trans h

/-- The set of subformulas of any formula `p` is finite. -/
theorem finite_setOf_isSubformula (p : GLForm) : {q : GLForm | IsSubformula q p}.Finite := by
  have heq : {q : GLForm | IsSubformula q p} = {q : GLForm | q ∈ p.subformulaList} := by
    ext q; exact mem_subformulaList_iff.symm
  exact heq ▸ p.subformulaList.finite_toSet

/-- Subsentence relation `IsSubsentence q p`: `q` is either a subformula of `p` or the negation
of a subformula of `p`. -/
def IsSubsentence (q p : GLForm) : Prop :=
  IsSubformula q p ∨ ∃ q', q = .not q' ∧ IsSubformula q' p

lemma isSubsentence_def (q p : GLForm) :
    IsSubsentence q p = (IsSubformula q p ∨ ∃ q', q = .not q' ∧ IsSubformula q' p) := by rfl

@[simp, grind =]
theorem isSubsentence_iff {q p : GLForm} :
    IsSubsentence q p ↔ IsSubformula q p ∨ ∃ q', q = .not q' ∧ IsSubformula q' p := by rfl

/-- Every subformula of `p` is a subsentence of `p`. -/
theorem IsSubsentence.of_isSubformula {q p : GLForm} (h : IsSubformula q p) :
    IsSubsentence q p := by exact Or.inl h

/-- The negation of any subformula of `p` is a subsentence of `p`. -/
theorem IsSubsentence.not_of_isSubformula {q p : GLForm} (h : IsSubformula q p) :
    IsSubsentence (.not q) p := by exact Or.inr ⟨q, rfl, h⟩

/-- Explicit finite list of all subsentences of `p`. -/
def subsentenceList (p : GLForm) : List GLForm :=
  p.subformulaList ++ p.subformulaList.map GLForm.not

lemma subsentenceList_def (p : GLForm) :
    p.subsentenceList = p.subformulaList ++ p.subformulaList.map GLForm.not := by rfl

/-- Membership in `p.subsentenceList` coincides with `IsSubsentence q p`. -/
theorem mem_subsentenceList_iff {q p : GLForm} :
    q ∈ p.subsentenceList ↔ IsSubsentence q p := by
  simp only [subsentenceList_def, List.mem_append, List.mem_map, mem_subformulaList_iff,
    isSubsentence_iff]
  constructor
  · rintro (h | ⟨q', hq', rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q', rfl, hq'⟩
  · rintro (h | ⟨q', rfl, hq'⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q', hq', rfl⟩

/-- The set of subsentences of any formula `p` is finite. -/
theorem finite_setOf_isSubsentence (p : GLForm) : {q : GLForm | IsSubsentence q p}.Finite := by
  have heq : {q : GLForm | IsSubsentence q p} = {q : GLForm | q ∈ p.subsentenceList} := by
    ext q; exact mem_subsentenceList_iff.symm
  rw [heq]
  exact p.subsentenceList.finite_toSet

end GLForm

end Papers.arxiv_2205_03659
