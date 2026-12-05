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

public import PaperLib.Logic.ProofTheory.SequentCalculus.Defs
public import Papers.arxiv_2205_03659.Bisimulation

/-!
# Structural-Free and Labelled Sequent Calculi: $\mathsf{G3pc}$, $\mathsf{G3K}$, $\mathsf{G3K4}$,
  and $\mathsf{G3KGL}$

Formalization of the structural-free and labelled Gentzen calculi from Sections 5.1 and 6.1 of
Maggesi and Perini Brogi (*Mechanising Gödel-Löb provability logic in HOL Light*,
`arXiv:2205.03659v2`), under standard Lean axioms:
- Classical propositional calculus $\mathsf{G3pc}$ (`G3pcDeriv`), bridged to the canonical
  Kleene–Schütte calculus `G3Deriv` (`g3pcDeriv_of_g3Deriv`), with admissibility of general
  propositional identity (`G3pcDeriv.init`) and Kripke soundness (`G3pcDeriv.sound`).
- Labelled sequent syntax $\mathcal{L}_{LS}$ (`LabelledForm`, `LabelledItem`, `labelOccurs`,
  `LabelFresh`, `freshLabel`, `labelFresh_freshLabel`, `SequentHolds`).
- Labelled modal sequent calculi $\mathsf{G3K}$ (`G3KDeriv`) and $\mathsf{G3K4}$ (`G3K4Deriv`),
  their general identity admissibility (`G3KDeriv.init`, `G3K4Deriv.init`), embeddings
  (`G3pcDeriv.toG3KDeriv`, `G3KDeriv.toG3K4Deriv`), and semantic soundness on arbitrary
  frames (`G3KDeriv.sound`) and transitive frames (`G3K4Deriv.sound`).
- Modified Löb forcing equivalence on transitive Noetherian and `IsITF` frames
  (`holds_box_lob_iff`, `holds_box_lob_iff_of_isITF`, `holds_box_left_elim`), Negri's labelled
  calculus $\mathsf{G3KGL}$ (`G3KGLDeriv`), general identity admissibility (`G3KGLDeriv.init`),
  semantic soundness (`G3KGLDeriv.sound_transNT`, `G3KGLDeriv.sound`), and reflection to
  $\mathbb{GL}$-provability (`glProves_of_g3kglDeriv`).

## Main declarations

- `Papers.arxiv_2205_03659.GLForm.G3pcDeriv`, `g3pcDeriv_of_g3Deriv`, `G3pcDeriv.init`,
  `G3pcDeriv.sound`: classical propositional calculus $\mathsf{G3cp}$ ($\mathsf{G3pc}$).
- `Papers.arxiv_2205_03659.GLForm.LabelledForm`, `LabelledItem`, `labelOccurs`, `LabelFresh`,
  `freshLabel`, `labelFresh_freshLabel`, `SequentHolds`: syntax and semantics of $\mathcal{L}_{LS}$.
- `Papers.arxiv_2205_03659.GLForm.G3KDeriv`, `G3KDeriv.init`, `G3KDeriv.sound`: labelled
  calculus $\mathsf{G3K}$ for minimal normal modal logic $\mathbb{K}$.
- `Papers.arxiv_2205_03659.GLForm.G3K4Deriv`, `G3K4Deriv.init`, `G3K4Deriv.sound`: labelled
  calculus $\mathsf{G3K4}$ for $\mathbb{K}4$.
- `Papers.arxiv_2205_03659.GLForm.holds_box_lob_iff`, `holds_box_lob_iff_of_isITF`,
  `holds_box_left_elim`: modified Löb forcing equivalence.
- `Papers.arxiv_2205_03659.GLForm.G3KGLDeriv`, `G3KGLDeriv.init`, `G3KGLDeriv.sound_transNT`,
  `G3KGLDeriv.sound`, `glProves_of_g3kglDeriv`: Negri's calculus $\mathsf{G3KGL}$ and reflection.

## Source correspondence

- `GL2.tex`, Section 5.1 (Bits of structural proof theory), Figure 1 ($\mathsf{G3cp}$):
  `G3pcDeriv`, `g3pcDeriv_of_g3Deriv`, `G3pcDeriv.init`, `G3pcDeriv.sound`.
- `GL2.tex`, Section 5.1, Figure 2 ($\mathsf{G3K}$):
  `G3KDeriv`, `G3KDeriv.init`, `G3pcDeriv.toG3KDeriv`, `G3KDeriv.sound`.
- `GL2.tex`, Section 5.1 ($\mathsf{G3K4}$):
  `G3K4Deriv`, `G3K4Deriv.init`, `G3KDeriv.toG3K4Deriv`, `G3K4Deriv.sound`.
- `GL2.tex`, Section 6.1 (Labelled sequent calculus $\mathsf{G3KGL}$):
  `LabelledForm`, `LabelledItem`, `LabelFresh`, `holds_box_lob_iff`, `G3KGLDeriv`,
  `G3KGLDeriv.init`, `G3KGLDeriv.sound`, `glProves_of_g3kglDeriv`.
-/

public section

universe w

namespace Papers.arxiv_2205_03659

namespace GLForm

/-! ### Classical Propositional Calculus $\mathsf{G3pc}$ -/

/-- Embedding of propositional formulas `PropForm String` into `GLForm`. -/
def ofPropForm : PropForm String → GLForm
  | .var s => .atom s
  | .bot => .false
  | .imp φ ψ => .imp (ofPropForm φ) (ofPropForm ψ)

lemma ofPropForm_def (φ : PropForm String) :
    ofPropForm φ = match φ with
      | .var s => .atom s
      | .bot => .false
      | .imp ψ χ => .imp (ofPropForm ψ) (ofPropForm χ) := by
  cases φ <;> rfl

@[simp, grind =] lemma ofPropForm_var (s : String) : ofPropForm (.var s) = .atom s := by rfl
@[simp, grind =] lemma ofPropForm_bot : ofPropForm (.bot : PropForm String) = .false := by rfl
@[simp, grind =] lemma ofPropForm_imp (φ ψ : PropForm String) :
    ofPropForm (.imp φ ψ) = .imp (ofPropForm φ) (ofPropForm ψ) := by rfl

/-- Predicate selecting purely propositional (`Box`-free) formulas in `GLForm`. -/
def IsPropositional : GLForm → Prop
  | .false | .true | .atom _ => True
  | .not A => A.IsPropositional
  | .and A B | .or A B | .imp A B | .iff A B => A.IsPropositional ∧ B.IsPropositional
  | .box _ => False

lemma isPropositional_def (p : GLForm) :
    p.IsPropositional = match p with
      | .false | .true | .atom _ => True
      | .not A => A.IsPropositional
      | .and A B | .or A B | .imp A B | .iff A B => A.IsPropositional ∧ B.IsPropositional
      | .box _ => False := by
  cases p <;> rfl

@[simp] lemma isPropositional_ofPropForm (φ : PropForm String) :
    (ofPropForm φ).IsPropositional := by
  induction φ with
  | var _ | bot => trivial
  | imp _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩

/-- Structural-free classical propositional sequent calculus $\mathsf{G3pc}$ with atomic initial
sequents $p, \Gamma \Rightarrow \Delta, p$ and invertible propositional rules. -/
inductive G3pcDeriv : List GLForm → List GLForm → Prop
  /-- Atomic initial sequent $p, \Gamma \Rightarrow \Delta, p$. -/
  | initAtom {Γ Δ} {s : String} (hl : .atom s ∈ Γ) (hr : .atom s ∈ Δ) : G3pcDeriv Γ Δ
  /-- Left falsum $\mathcal{L}\bot$: $\bot, \Gamma \Rightarrow \Delta$. -/
  | falseL {Γ Δ} (hl : .false ∈ Γ) : G3pcDeriv Γ Δ
  /-- Right verum $\mathcal{R}\top$: $\Gamma \Rightarrow \Delta, \top$. -/
  | trueR {Γ Δ} (hr : .true ∈ Δ) : G3pcDeriv Γ Δ
  /-- Left conjunction $\mathcal{L}\land$. -/
  | andL {Γ Δ} {A B : GLForm} (hl : .and A B ∈ Γ)
      (h : G3pcDeriv (A :: B :: Γ) Δ) : G3pcDeriv Γ Δ
  /-- Right conjunction $\mathcal{R}\land$. -/
  | andR {Γ Δ} {A B : GLForm} (hr : .and A B ∈ Δ)
      (h1 : G3pcDeriv Γ (A :: Δ)) (h2 : G3pcDeriv Γ (B :: Δ)) : G3pcDeriv Γ Δ
  /-- Left disjunction $\mathcal{L}\lor$. -/
  | orL {Γ Δ} {A B : GLForm} (hl : .or A B ∈ Γ)
      (h1 : G3pcDeriv (A :: Γ) Δ) (h2 : G3pcDeriv (B :: Γ) Δ) : G3pcDeriv Γ Δ
  /-- Right disjunction $\mathcal{R}\lor$. -/
  | orR {Γ Δ} {A B : GLForm} (hr : .or A B ∈ Δ)
      (h : G3pcDeriv Γ (A :: B :: Δ)) : G3pcDeriv Γ Δ
  /-- Left negation $\mathcal{L}\neg$. -/
  | notL {Γ Δ} {A : GLForm} (hl : .not A ∈ Γ) (h : G3pcDeriv Γ (A :: Δ)) : G3pcDeriv Γ Δ
  /-- Right negation $\mathcal{R}\neg$. -/
  | notR {Γ Δ} {A : GLForm} (hr : .not A ∈ Δ) (h : G3pcDeriv (A :: Γ) Δ) : G3pcDeriv Γ Δ
  /-- Left implication $\mathcal{L}\to$. -/
  | impL {Γ Δ} {A B : GLForm} (hl : .imp A B ∈ Γ)
      (h1 : G3pcDeriv Γ (A :: Δ)) (h2 : G3pcDeriv (B :: Γ) Δ) : G3pcDeriv Γ Δ
  /-- Right implication $\mathcal{R}\to$. -/
  | impR {Γ Δ} {A B : GLForm} (hr : .imp A B ∈ Δ)
      (h : G3pcDeriv (A :: Γ) (B :: Δ)) : G3pcDeriv Γ Δ
  /-- Left biconditional $\mathcal{L}\leftrightarrow$. -/
  | iffL {Γ Δ} {A B : GLForm} (hl : .iff A B ∈ Γ)
      (h1 : G3pcDeriv (A :: B :: Γ) Δ) (h2 : G3pcDeriv Γ (A :: B :: Δ)) : G3pcDeriv Γ Δ
  /-- Right biconditional $\mathcal{R}\leftrightarrow$. -/
  | iffR {Γ Δ} {A B : GLForm} (hr : .iff A B ∈ Δ)
      (h1 : G3pcDeriv (A :: Γ) (B :: Δ)) (h2 : G3pcDeriv (B :: Γ) (A :: Δ)) : G3pcDeriv Γ Δ

/-- Admissibility of arbitrary propositional initial sequents $A, \Gamma \Rightarrow \Delta, A$ in
$\mathsf{G3pc}$ from atomic initial sequents. -/
theorem G3pcDeriv.init {A : GLForm} (hA : A.IsPropositional) :
    ∀ {Γ Δ : List GLForm}, A ∈ Γ → A ∈ Δ → G3pcDeriv Γ Δ := by
  induction A with
  | false => intro Γ Δ hl _; exact .falseL hl
  | true => intro Γ Δ _ hr; exact .trueR hr
  | atom s => intro Γ Δ hl hr; exact .initAtom hl hr
  | not B ih =>
    intro Γ Δ hl hr
    exact .notL hl (.notR (List.mem_cons_of_mem _ hr) (ih hA List.mem_cons_self List.mem_cons_self))
  | and B C ihB ihC =>
    intro Γ Δ hl hr
    refine .andL hl (.andR hr ?_ ?_)
    · exact ihB hA.1 List.mem_cons_self List.mem_cons_self
    · exact ihC hA.2 (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
  | or B C ihB ihC =>
    intro Γ Δ hl hr
    refine .orR hr (.orL hl ?_ ?_)
    · exact ihB hA.1 List.mem_cons_self List.mem_cons_self
    · exact ihC hA.2 List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  | imp B C ihB ihC =>
    intro Γ Δ hl hr
    refine .impR hr (.impL (List.mem_cons_of_mem _ hl) ?_ ?_)
    · exact ihB hA.1 List.mem_cons_self List.mem_cons_self
    · exact ihC hA.2 List.mem_cons_self List.mem_cons_self
  | iff B C ihB ihC =>
    intro Γ Δ hl hr
    refine .iffR hr (.iffL (List.mem_cons_of_mem _ hl) ?_ ?_)
      (.iffL (List.mem_cons_of_mem _ hl) ?_ ?_)
    · exact ihC hA.2 (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    · exact ihB hA.1 List.mem_cons_self List.mem_cons_self
    · exact ihB hA.1 List.mem_cons_self List.mem_cons_self
    · exact ihC hA.2 List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  | box _ => cases hA

/-- Canonical embedding of Kleene–Schütte `G3Deriv` derivations into `G3pcDeriv`. -/
theorem g3pcDeriv_of_g3Deriv {Γ Δ : List (PropForm String)} (d : G3Deriv Γ Δ) :
    G3pcDeriv (Γ.map ofPropForm) (Δ.map ofPropForm) := by
  induction d with
  | ax a hL hR =>
    exact .initAtom (s := a) (List.mem_map_of_mem (f := ofPropForm) hL)
      (List.mem_map_of_mem (f := ofPropForm) hR)
  | botL h =>
    exact .falseL (List.mem_map_of_mem (f := ofPropForm) h)
  | impL φ ψ h _ _ ih₁ ih₂ =>
    exact .impL (List.mem_map_of_mem (f := ofPropForm) h) ih₁ ih₂
  | impR φ ψ h _ ih =>
    exact .impR (List.mem_map_of_mem (f := ofPropForm) h) ih

/-- Sequent provability `PropForm.G3Proves Γ Δ` transfers into `G3pcDeriv`. -/
theorem g3pcDeriv_of_g3Proves {Γ Δ : List (PropForm String)} (h : PropForm.G3Proves Γ Δ) :
    G3pcDeriv (Γ.map ofPropForm) (Δ.map ofPropForm) :=
  let ⟨d⟩ := h; g3pcDeriv_of_g3Deriv d

/-- Soundness of $\mathsf{G3pc}$ at any world `w` of any Kripke model `(S, R, V)`. -/
theorem G3pcDeriv.sound {W : Type w} (f : Set W × (W → W → Prop)) (V : String → W → Prop) (w : W)
    {Γ Δ : List GLForm} (hd : G3pcDeriv Γ Δ) (hΓ : ∀ A ∈ Γ, Holds f V A w) :
    ∃ B ∈ Δ, Holds f V B w := by
  induction hd with
  | initAtom hl hr => exact ⟨_, hr, hΓ _ hl⟩
  | falseL hl => exact False.elim (holds_false f V w (hΓ _ hl))
  | trueR hr => exact ⟨.true, hr, holds_true f V w⟩
  | @andL _ _ A B hl _ ih =>
    obtain ⟨hA, hB⟩ := (holds_and f V A B w).mp (hΓ _ hl)
    exact ih fun C hC ↦ (List.mem_cons.mp hC).elim (· ▸ hA) fun h1 ↦
      (List.mem_cons.mp h1).elim (· ▸ hB) (hΓ C)
  | @andR _ _ A B hr _ _ ih1 ih2 =>
    obtain ⟨C1, hC1, h1⟩ := ih1 hΓ
    rcases List.mem_cons.mp hC1 with hC1eq | hm1
    · subst hC1eq
      obtain ⟨C2, hC2, h2⟩ := ih2 hΓ
      rcases List.mem_cons.mp hC2 with hC2eq | hm2
      · subst hC2eq
        exact ⟨_, hr, (holds_and f V _ _ w).mpr ⟨h1, h2⟩⟩
      · exact ⟨C2, hm2, h2⟩
    · exact ⟨C1, hm1, h1⟩
  | @orL _ _ A B hl _ _ ih1 ih2 =>
    rcases (holds_or f V A B w).mp (hΓ _ hl) with hA | hB
    · exact ih1 fun C hC ↦ (List.mem_cons.mp hC).elim (· ▸ hA) (hΓ C)
    · exact ih2 fun C hC ↦ (List.mem_cons.mp hC).elim (· ▸ hB) (hΓ C)
  | @orR _ _ A B hr _ ih =>
    obtain ⟨C, hC, h⟩ := ih hΓ
    rcases List.mem_cons.mp hC with hCeq | h1
    · subst hCeq
      exact ⟨_, hr, (holds_or f V _ _ w).mpr (Or.inl h)⟩
    · rcases List.mem_cons.mp h1 with hCeq2 | h2
      · subst hCeq2
        exact ⟨_, hr, (holds_or f V _ _ w).mpr (Or.inr h)⟩
      · exact ⟨C, h2, h⟩
  | @notL _ _ A hl _ ih =>
    obtain ⟨C, hC, h⟩ := ih hΓ
    rcases List.mem_cons.mp hC with hCeq | hm
    · subst hCeq
      exact False.elim (((holds_not f V _ w).mp (hΓ _ hl)) h)
    · exact ⟨C, hm, h⟩
  | @notR _ _ A hr _ ih =>
    by_cases hA : Holds f V A w
    · exact ih fun C hC ↦ (List.mem_cons.mp hC).elim (· ▸ hA) (hΓ C)
    · exact ⟨.not A, hr, (holds_not f V A w).mpr hA⟩
  | @impL _ _ A B hl _ _ ih1 ih2 =>
    obtain ⟨C, hC, h⟩ := ih1 hΓ
    rcases List.mem_cons.mp hC with hCeq | hm
    · subst hCeq
      have hB := ((holds_imp f V _ _ w).mp (hΓ _ hl)) h
      exact ih2 fun D hD ↦ (List.mem_cons.mp hD).elim (· ▸ hB) (hΓ D)
    · exact ⟨C, hm, h⟩
  | @impR _ _ A B hr _ ih =>
    by_cases hA : Holds f V A w
    · obtain ⟨C, hC, h⟩ := ih fun D hD ↦ (List.mem_cons.mp hD).elim (· ▸ hA) (hΓ D)
      rcases List.mem_cons.mp hC with hCeq | hm
      · subst hCeq
        exact ⟨_, hr, (holds_imp f V _ _ w).mpr fun _ ↦ h⟩
      · exact ⟨C, hm, h⟩
    · exact ⟨.imp A B, hr, (holds_imp f V A B w).mpr fun h ↦ False.elim (hA h)⟩
  | @iffL _ _ A B hl _ _ ih1 ih2 =>
    have hiff := (holds_iff f V A B w).mp (hΓ _ hl)
    by_cases hA : Holds f V A w
    · have hB := hiff.mp hA
      exact ih1 fun C hC ↦ (List.mem_cons.mp hC).elim (· ▸ hA) fun h1 ↦
        (List.mem_cons.mp h1).elim (· ▸ hB) (hΓ C)
    · have hB : ¬ Holds f V B w := fun h ↦ hA (hiff.mpr h)
      obtain ⟨C, hC, h⟩ := ih2 hΓ
      rcases List.mem_cons.mp hC with rfl | h1
      · exact False.elim (hA h)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact False.elim (hB h)
        · exact ⟨C, h2, h⟩
  | @iffR _ _ A B hr _ _ ih1 ih2 =>
    by_cases hA : Holds f V A w
    · by_cases hB : Holds f V B w
      · exact ⟨.iff A B, hr, (holds_iff f V A B w).mpr ⟨fun _ ↦ hB, fun _ ↦ hA⟩⟩
      · obtain ⟨C, hC, h⟩ := ih1 fun D hD ↦ (List.mem_cons.mp hD).elim (· ▸ hA) (hΓ D)
        rcases List.mem_cons.mp hC with rfl | hm
        · exact False.elim (hB h)
        · exact ⟨C, hm, h⟩
    · by_cases hB : Holds f V B w
      · obtain ⟨C, hC, h⟩ := ih2 fun D hD ↦ (List.mem_cons.mp hD).elim (· ▸ hB) (hΓ D)
        rcases List.mem_cons.mp hC with rfl | hm
        · exact False.elim (hA h)
        · exact ⟨C, hm, h⟩
      · exact ⟨.iff A B, hr,
          (holds_iff f V A B w).mpr ⟨fun h ↦ False.elim (hA h), fun h ↦ False.elim (hB h)⟩⟩

/-! ### Labelled Sequent Syntax $\mathcal{L}_{LS}$, Freshness, and Semantics -/

/-- A labelled formula `x : A` with world label `x : ℕ` and modal formula `A : GLForm`. -/
structure LabelledForm : Type where
  /-- World label $x \in \mathbb{N}$. -/
  label : ℕ
  /-- Modal formula $A \in \mathcal{L}$. -/
  form : GLForm
  deriving DecidableEq, Repr

/-- Antecedent item in $\mathcal{L}_{LS}$: either a labelled formula `x : A` or a relational atom
`x R y`. -/
inductive LabelledItem : Type
  /-- Labelled formula $x : A$. -/
  | lform (lf : LabelledForm) : LabelledItem
  /-- Relational atom $x R y$. -/
  | rel (x y : ℕ) : LabelledItem
  deriving DecidableEq, Repr

/-- Occurrence of a world label `y` in antecedent items `Γ` or consequent labelled formulas `Δ`. -/
def labelOccurs (y : ℕ) (Γ : List LabelledItem) (Δ : List LabelledForm) : Prop :=
  (∃ A, LabelledItem.lform ⟨y, A⟩ ∈ Γ) ∨
    (∃ z, LabelledItem.rel y z ∈ Γ ∨ LabelledItem.rel z y ∈ Γ) ∨
    (∃ A, ⟨y, A⟩ ∈ Δ)

lemma labelOccurs_def (y : ℕ) (Γ : List LabelledItem) (Δ : List LabelledForm) :
    labelOccurs y Γ Δ =
      ((∃ A, LabelledItem.lform ⟨y, A⟩ ∈ Γ) ∨
        (∃ z, LabelledItem.rel y z ∈ Γ ∨ LabelledItem.rel z y ∈ Γ) ∨
        (∃ A, ⟨y, A⟩ ∈ Δ)) := by rfl

@[simp, grind =]
theorem labelOccurs_iff {y : ℕ} {Γ : List LabelledItem} {Δ : List LabelledForm} :
    labelOccurs y Γ Δ ↔
      (∃ A, LabelledItem.lform ⟨y, A⟩ ∈ Γ) ∨
        (∃ z, LabelledItem.rel y z ∈ Γ ∨ LabelledItem.rel z y ∈ Γ) ∨
        (∃ A, ⟨y, A⟩ ∈ Δ) := by rfl

/-- Side condition `(y!)`: label `y` does not occur in `(Γ, Δ)`. -/
def LabelFresh (y : ℕ) (Γ : List LabelledItem) (Δ : List LabelledForm) : Prop :=
  ¬ labelOccurs y Γ Δ

lemma labelFresh_def (y : ℕ) (Γ : List LabelledItem) (Δ : List LabelledForm) :
    LabelFresh y Γ Δ = ¬ labelOccurs y Γ Δ := by rfl

@[simp, grind =]
theorem labelFresh_iff {y : ℕ} {Γ : List LabelledItem} {Δ : List LabelledForm} :
    LabelFresh y Γ Δ ↔ ¬ labelOccurs y Γ Δ := by rfl

/-- Maximum world label appearing in antecedent items `Γ` (defaulting to `0` if empty). -/
def maxLabelItems : List LabelledItem → ℕ
  | [] => 0
  | .lform lf :: tl => max lf.label (maxLabelItems tl)
  | .rel x y :: tl => max (max x y) (maxLabelItems tl)

lemma maxLabelItems_def (Γ : List LabelledItem) :
    maxLabelItems Γ = match Γ with
      | [] => 0
      | .lform lf :: tl => max lf.label (maxLabelItems tl)
      | .rel x y :: tl => max (max x y) (maxLabelItems tl) := by
  cases Γ with
  | nil => rfl
  | cons hd tl => cases hd <;> rfl

/-- Maximum world label appearing in consequent labelled formulas `Δ` (defaulting to `0`). -/
def maxLabelForms : List LabelledForm → ℕ
  | [] => 0
  | lf :: tl => max lf.label (maxLabelForms tl)

lemma maxLabelForms_def (Δ : List LabelledForm) :
    maxLabelForms Δ = match Δ with
      | [] => 0
      | lf :: tl => max lf.label (maxLabelForms tl) := by
  cases Δ <;> rfl

/-- Compute a fresh natural-number world label strictly greater than all labels in `Γ` and `Δ`. -/
def freshLabel (Γ : List LabelledItem) (Δ : List LabelledForm) : ℕ :=
  max (maxLabelItems Γ) (maxLabelForms Δ) + 1

lemma freshLabel_def (Γ : List LabelledItem) (Δ : List LabelledForm) :
    freshLabel Γ Δ = max (maxLabelItems Γ) (maxLabelForms Δ) + 1 := by rfl

private lemma label_le_maxLabelItems_lform {Γ : List LabelledItem} {lf : LabelledForm}
    (h : LabelledItem.lform lf ∈ Γ) : lf.label ≤ maxLabelItems Γ := by
  induction Γ with
  | nil => cases h
  | cons hd tl ih =>
    rcases List.mem_cons.mp h with rfl | htl
    · exact le_max_left _ _
    · cases hd <;> exact (ih htl).trans (le_max_right _ _)

private lemma label_le_maxLabelItems_rel {Γ : List LabelledItem} {x y : ℕ}
    (h : LabelledItem.rel x y ∈ Γ) : x ≤ maxLabelItems Γ ∧ y ≤ maxLabelItems Γ := by
  induction Γ with
  | nil => cases h
  | cons hd tl ih =>
    rcases List.mem_cons.mp h with rfl | htl
    · exact ⟨(le_max_left x y).trans (le_max_left _ _),
        (le_max_right x y).trans (le_max_left _ _)⟩
    · cases hd <;>
        exact ⟨(ih htl).1.trans (le_max_right _ _), (ih htl).2.trans (le_max_right _ _)⟩

private lemma label_le_maxLabelForms {Δ : List LabelledForm} {lf : LabelledForm}
    (h : lf ∈ Δ) : lf.label ≤ maxLabelForms Δ := by
  induction Δ with
  | nil => cases h
  | cons hd tl ih =>
    rcases List.mem_cons.mp h with rfl | htl
    · exact le_max_left _ _
    · exact (ih htl).trans (le_max_right _ _)

/-- The world label `freshLabel Γ Δ` satisfies `LabelFresh` for `(Γ, Δ)`. -/
theorem labelFresh_freshLabel (Γ : List LabelledItem) (Δ : List LabelledForm) :
    LabelFresh (freshLabel Γ Δ) Γ Δ := by
  rw [labelFresh_iff, labelOccurs_iff]
  rintro (⟨A, hA⟩ | ⟨z, h | h⟩ | ⟨A, hA⟩)
  · have hle := label_le_maxLabelItems_lform hA; simp only [freshLabel] at hle; omega
  · have hle := (label_le_maxLabelItems_rel h).1; simp only [freshLabel] at hle; omega
  · have hle := (label_le_maxLabelItems_rel h).2; simp only [freshLabel] at hle; omega
  · have hle := label_le_maxLabelForms hA; simp only [freshLabel] at hle; omega

/-- Semantic validity of a labelled sequent `Γ ⇒ Δ` on a Kripke model `(S, R, V)` under a label
assignment `ρ : ℕ → W`. -/
def SequentHolds {W : Type w} (S : Set W) (R : W → W → Prop) (V : String → W → Prop)
    (ρ : ℕ → W) (Γ : List LabelledItem) (Δ : List LabelledForm) : Prop :=
  (∀ x, labelOccurs x Γ Δ → ρ x ∈ S) →
    (∀ lf, LabelledItem.lform lf ∈ Γ → Holds (S, R) V lf.form (ρ lf.label)) →
    (∀ x y, LabelledItem.rel x y ∈ Γ → R (ρ x) (ρ y)) →
    ∃ lf ∈ Δ, Holds (S, R) V lf.form (ρ lf.label)

lemma sequentHolds_def {W : Type w} (S : Set W) (R : W → W → Prop) (V : String → W → Prop)
    (ρ : ℕ → W) (Γ : List LabelledItem) (Δ : List LabelledForm) :
    SequentHolds S R V ρ Γ Δ =
      ((∀ x, labelOccurs x Γ Δ → ρ x ∈ S) →
        (∀ lf, LabelledItem.lform lf ∈ Γ → Holds (S, R) V lf.form (ρ lf.label)) →
        (∀ x y, LabelledItem.rel x y ∈ Γ → R (ρ x) (ρ y)) →
        ∃ lf ∈ Δ, Holds (S, R) V lf.form (ρ lf.label)) := by rfl

/-! ### Shared Semantic Rule Lemmas for Labelled Sequents -/

private lemma occ_lform {Γ Δ} {x : ℕ} {A : GLForm}
    (h : LabelledItem.lform ⟨x, A⟩ ∈ Γ) : labelOccurs x Γ Δ := Or.inl ⟨A, h⟩

private lemma occ_rel_l {Γ Δ} {x y : ℕ}
    (h : LabelledItem.rel x y ∈ Γ) : labelOccurs x Γ Δ := Or.inr (Or.inl ⟨y, Or.inl h⟩)

private lemma occ_rel_r {Γ Δ} {x y : ℕ}
    (h : LabelledItem.rel x y ∈ Γ) : labelOccurs y Γ Δ := Or.inr (Or.inl ⟨x, Or.inr h⟩)

private lemma occ_cons_l {Γ Δ} {x z : ℕ} {A : GLForm}
    (hz : labelOccurs z (.lform ⟨x, A⟩ :: Γ) Δ) : z = x ∨ labelOccurs z Γ Δ := by
  rcases hz with ⟨B, hB⟩ | ⟨u, h | h⟩ | ⟨B, hB⟩
  · exact (List.mem_cons.mp hB).elim (fun h ↦ by cases h; exact Or.inl rfl)
      (fun h ↦ Or.inr (Or.inl ⟨B, h⟩))
  · exact (List.mem_cons.mp h).elim (by rintro ⟨⟩)
      (fun h' ↦ Or.inr (Or.inr (Or.inl ⟨u, Or.inl h'⟩)))
  · exact (List.mem_cons.mp h).elim (by rintro ⟨⟩)
      (fun h' ↦ Or.inr (Or.inr (Or.inl ⟨u, Or.inr h'⟩)))
  · exact Or.inr (Or.inr (Or.inr ⟨B, hB⟩))

private lemma occ_cons_rel {Γ Δ} {x y z : ℕ}
    (hz : labelOccurs z (.rel x y :: Γ) Δ) : z = x ∨ z = y ∨ labelOccurs z Γ Δ := by
  rcases hz with ⟨B, hB⟩ | ⟨u, h | h⟩ | ⟨B, hB⟩
  · exact (List.mem_cons.mp hB).elim (by rintro ⟨⟩) (fun h ↦ Or.inr (Or.inr (Or.inl ⟨B, h⟩)))
  · exact (List.mem_cons.mp h).elim (fun h' ↦ by cases h'; exact Or.inl rfl)
      (fun h' ↦ Or.inr (Or.inr (Or.inr (Or.inl ⟨u, Or.inl h'⟩))))
  · exact (List.mem_cons.mp h).elim (fun h' ↦ by cases h'; exact Or.inr (Or.inl rfl))
      (fun h' ↦ Or.inr (Or.inr (Or.inr (Or.inl ⟨u, Or.inr h'⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨B, hB⟩)))

private lemma occ_cons_r {Γ Δ} {x z : ℕ} {A : GLForm}
    (hz : labelOccurs z Γ (⟨x, A⟩ :: Δ)) : z = x ∨ labelOccurs z Γ Δ := by
  rcases hz with ⟨B, hB⟩ | ⟨u, hu⟩ | ⟨B, hB⟩
  · exact Or.inr (Or.inl ⟨B, hB⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨u, hu⟩))
  · exact (List.mem_cons.mp hB).elim (fun h ↦ by cases h; exact Or.inl rfl)
      (fun h ↦ Or.inr (Or.inr (Or.inr ⟨B, h⟩)))

private lemma hR_cons_l {W : Type w} {R : W → W → Prop} {ρ : ℕ → W}
    {Γ : List LabelledItem} {x : ℕ} {A : GLForm}
    (hR : ∀ u v, LabelledItem.rel u v ∈ Γ → R (ρ u) (ρ v)) :
    ∀ u v, LabelledItem.rel u v ∈ (.lform ⟨x, A⟩ :: Γ) → R (ρ u) (ρ v) :=
  fun u v huv ↦ (List.mem_cons.mp huv).elim (by rintro ⟨⟩) (hR u v)

private lemma sh_andL {W : Type w} {S : Set W} {R : W → W → Prop} {V : String → W → Prop}
    {Γ Δ} {x : ℕ} {A B : GLForm} (hl : LabelledItem.lform ⟨x, .and A B⟩ ∈ Γ)
    (ih : ∀ ρ, SequentHolds S R V ρ (.lform ⟨x, A⟩ :: .lform ⟨x, B⟩ :: Γ) Δ) (ρ : ℕ → W) :
    SequentHolds S R V ρ Γ Δ := by
  intro hρ hΓ hR
  have hx := hρ x (occ_lform hl)
  obtain ⟨hA, hB⟩ := (holds_and (S, R) V A B (ρ x)).mp (hΓ _ hl)
  refine ih ρ (fun z hz ↦ (occ_cons_l hz).elim (· ▸ hx) fun hz1 ↦
    (occ_cons_l hz1).elim (· ▸ hx) (hρ z)) ?_ (hR_cons_l (hR_cons_l hR))
  intro lf hlf
  rcases List.mem_cons.mp hlf with h | h1
  · cases h; exact hA
  · rcases List.mem_cons.mp h1 with h | h2
    · cases h; exact hB
    · exact hΓ lf h2

private lemma sh_andR {W : Type w} {S : Set W} {R : W → W → Prop} {V : String → W → Prop}
    {Γ Δ} {x : ℕ} {A B : GLForm} (hr : ⟨x, .and A B⟩ ∈ Δ)
    (ih1 : ∀ ρ, SequentHolds S R V ρ Γ (⟨x, A⟩ :: Δ))
    (ih2 : ∀ ρ, SequentHolds S R V ρ Γ (⟨x, B⟩ :: Δ)) (ρ : ℕ → W) :
    SequentHolds S R V ρ Γ Δ := by
  intro hρ hΓ hR
  have hx := hρ x (Or.inr (Or.inr ⟨.and A B, hr⟩))
  obtain ⟨lf1, hlf1, h1⟩ :=
    ih1 ρ (fun z hz ↦ (occ_cons_r hz).elim (· ▸ hx) (hρ z)) hΓ hR
  rcases List.mem_cons.mp hlf1 with rfl | hm1
  · obtain ⟨lf2, hlf2, h2⟩ :=
      ih2 ρ (fun z hz ↦ (occ_cons_r hz).elim (· ▸ hx) (hρ z)) hΓ hR
    rcases List.mem_cons.mp hlf2 with rfl | hm2
    · exact ⟨⟨x, .and A B⟩, hr, (holds_and (S, R) V A B (ρ x)).mpr ⟨h1, h2⟩⟩
    · exact ⟨lf2, hm2, h2⟩
  · exact ⟨lf1, hm1, h1⟩

private lemma sh_orL {W : Type w} {S : Set W} {R : W → W → Prop} {V : String → W → Prop}
    {Γ Δ} {x : ℕ} {A B : GLForm} (hl : LabelledItem.lform ⟨x, .or A B⟩ ∈ Γ)
    (ih1 : ∀ ρ, SequentHolds S R V ρ (.lform ⟨x, A⟩ :: Γ) Δ)
    (ih2 : ∀ ρ, SequentHolds S R V ρ (.lform ⟨x, B⟩ :: Γ) Δ) (ρ : ℕ → W) :
    SequentHolds S R V ρ Γ Δ := by
  intro hρ hΓ hR
  have hx := hρ x (occ_lform hl)
  rcases (holds_or (S, R) V A B (ρ x)).mp (hΓ _ hl) with hA | hB
  · refine ih1 ρ (fun z hz ↦ (occ_cons_l hz).elim (· ▸ hx) (hρ z)) ?_ (hR_cons_l hR)
    intro lf hlf; rcases List.mem_cons.mp hlf with h | h1; · cases h; exact hA
    · exact hΓ lf h1
  · refine ih2 ρ (fun z hz ↦ (occ_cons_l hz).elim (· ▸ hx) (hρ z)) ?_ (hR_cons_l hR)
    intro lf hlf; rcases List.mem_cons.mp hlf with h | h1; · cases h; exact hB
    · exact hΓ lf h1

private lemma sh_orR {W : Type w} {S : Set W} {R : W → W → Prop} {V : String → W → Prop}
    {Γ Δ} {x : ℕ} {A B : GLForm} (hr : ⟨x, .or A B⟩ ∈ Δ)
    (ih : ∀ ρ, SequentHolds S R V ρ Γ (⟨x, A⟩ :: ⟨x, B⟩ :: Δ)) (ρ : ℕ → W) :
    SequentHolds S R V ρ Γ Δ := by
  intro hρ hΓ hR
  have hx := hρ x (Or.inr (Or.inr ⟨.or A B, hr⟩))
  obtain ⟨lf, hlf, h⟩ := ih ρ (fun z hz ↦ (occ_cons_r hz).elim (· ▸ hx) fun hz1 ↦
    (occ_cons_r hz1).elim (· ▸ hx) (hρ z)) hΓ hR
  rcases List.mem_cons.mp hlf with rfl | h1
  · exact ⟨⟨x, .or A B⟩, hr, (holds_or (S, R) V A B (ρ x)).mpr (Or.inl h)⟩
  · rcases List.mem_cons.mp h1 with rfl | h2
    · exact ⟨⟨x, .or A B⟩, hr, (holds_or (S, R) V A B (ρ x)).mpr (Or.inr h)⟩
    · exact ⟨lf, h2, h⟩

private lemma sh_notL {W : Type w} {S : Set W} {R : W → W → Prop} {V : String → W → Prop}
    {Γ Δ} {x : ℕ} {A : GLForm} (hl : LabelledItem.lform ⟨x, .not A⟩ ∈ Γ)
    (ih : ∀ ρ, SequentHolds S R V ρ Γ (⟨x, A⟩ :: Δ)) (ρ : ℕ → W) :
    SequentHolds S R V ρ Γ Δ := by
  intro hρ hΓ hR
  have hx := hρ x (occ_lform hl)
  obtain ⟨lf, hlf, h⟩ := ih ρ (fun z hz ↦ (occ_cons_r hz).elim (· ▸ hx) (hρ z)) hΓ hR
  rcases List.mem_cons.mp hlf with rfl | h1
  · exact False.elim (((holds_not (S, R) V A (ρ x)).mp (hΓ _ hl)) h)
  · exact ⟨lf, h1, h⟩

private lemma sh_notR {W : Type w} {S : Set W} {R : W → W → Prop} {V : String → W → Prop}
    {Γ Δ} {x : ℕ} {A : GLForm} (hr : ⟨x, .not A⟩ ∈ Δ)
    (ih : ∀ ρ, SequentHolds S R V ρ (.lform ⟨x, A⟩ :: Γ) Δ) (ρ : ℕ → W) :
    SequentHolds S R V ρ Γ Δ := by
  intro hρ hΓ hR
  have hx := hρ x (Or.inr (Or.inr ⟨.not A, hr⟩))
  by_cases hA : Holds (S, R) V A (ρ x)
  · refine ih ρ (fun z hz ↦ (occ_cons_l hz).elim (· ▸ hx) (hρ z)) ?_ (hR_cons_l hR)
    intro lf hlf; rcases List.mem_cons.mp hlf with h | h1; · cases h; exact hA
    · exact hΓ lf h1
  · exact ⟨⟨x, .not A⟩, hr, (holds_not (S, R) V A (ρ x)).mpr hA⟩

private lemma sh_impL {W : Type w} {S : Set W} {R : W → W → Prop} {V : String → W → Prop}
    {Γ Δ} {x : ℕ} {A B : GLForm} (hl : LabelledItem.lform ⟨x, .imp A B⟩ ∈ Γ)
    (ih1 : ∀ ρ, SequentHolds S R V ρ Γ (⟨x, A⟩ :: Δ))
    (ih2 : ∀ ρ, SequentHolds S R V ρ (.lform ⟨x, B⟩ :: Γ) Δ) (ρ : ℕ → W) :
    SequentHolds S R V ρ Γ Δ := by
  intro hρ hΓ hR
  have hx := hρ x (occ_lform hl)
  obtain ⟨lf, hlf, h⟩ := ih1 ρ (fun z hz ↦ (occ_cons_r hz).elim (· ▸ hx) (hρ z)) hΓ hR
  rcases List.mem_cons.mp hlf with rfl | h1
  · have hB := ((holds_imp (S, R) V A B (ρ x)).mp (hΓ _ hl)) h
    refine ih2 ρ (fun z hz ↦ (occ_cons_l hz).elim (· ▸ hx) (hρ z)) ?_ (hR_cons_l hR)
    intro lf' hlf'; rcases List.mem_cons.mp hlf' with h' | h2; · cases h'; exact hB
    · exact hΓ lf' h2
  · exact ⟨lf, h1, h⟩

private lemma sh_impR {W : Type w} {S : Set W} {R : W → W → Prop} {V : String → W → Prop}
    {Γ Δ} {x : ℕ} {A B : GLForm} (hr : ⟨x, .imp A B⟩ ∈ Δ)
    (ih : ∀ ρ, SequentHolds S R V ρ (.lform ⟨x, A⟩ :: Γ) (⟨x, B⟩ :: Δ)) (ρ : ℕ → W) :
    SequentHolds S R V ρ Γ Δ := by
  intro hρ hΓ hR
  have hx := hρ x (Or.inr (Or.inr ⟨.imp A B, hr⟩))
  by_cases hA : Holds (S, R) V A (ρ x)
  · obtain ⟨lf, hlf, h⟩ := ih ρ
      (fun z hz ↦ (occ_cons_l hz).elim (· ▸ hx) fun hz1 ↦ (occ_cons_r hz1).elim (· ▸ hx) (hρ z))
      (fun lf' hlf' ↦ by
        rcases List.mem_cons.mp hlf' with h' | h2; · cases h'; exact hA
        · exact hΓ lf' h2) (hR_cons_l hR)
    rcases List.mem_cons.mp hlf with rfl | h1
    · exact ⟨⟨x, .imp A B⟩, hr, (holds_imp (S, R) V A B (ρ x)).mpr fun _ ↦ h⟩
    · exact ⟨lf, h1, h⟩
  · exact ⟨⟨x, .imp A B⟩, hr, (holds_imp (S, R) V A B (ρ x)).mpr fun h ↦ False.elim (hA h)⟩

private lemma sh_iffL {W : Type w} {S : Set W} {R : W → W → Prop} {V : String → W → Prop}
    {Γ Δ} {x : ℕ} {A B : GLForm} (hl : LabelledItem.lform ⟨x, .iff A B⟩ ∈ Γ)
    (ih1 : ∀ ρ, SequentHolds S R V ρ (.lform ⟨x, A⟩ :: .lform ⟨x, B⟩ :: Γ) Δ)
    (ih2 : ∀ ρ, SequentHolds S R V ρ Γ (⟨x, A⟩ :: ⟨x, B⟩ :: Δ)) (ρ : ℕ → W) :
    SequentHolds S R V ρ Γ Δ := by
  intro hρ hΓ hR
  have hx := hρ x (occ_lform hl)
  have hiff := (holds_iff (S, R) V A B (ρ x)).mp (hΓ _ hl)
  by_cases hA : Holds (S, R) V A (ρ x)
  · have hB := hiff.mp hA
    refine ih1 ρ (fun z hz ↦ (occ_cons_l hz).elim (· ▸ hx) fun hz1 ↦
      (occ_cons_l hz1).elim (· ▸ hx) (hρ z)) ?_ (hR_cons_l (hR_cons_l hR))
    intro lf hlf
    rcases List.mem_cons.mp hlf with h | h1
    · cases h; exact hA
    · rcases List.mem_cons.mp h1 with h | h2
      · cases h; exact hB
      · exact hΓ lf h2
  · have hB : ¬ Holds (S, R) V B (ρ x) := fun h ↦ hA (hiff.mpr h)
    obtain ⟨lf, hlf, h⟩ := ih2 ρ (fun z hz ↦ (occ_cons_r hz).elim (· ▸ hx) fun hz1 ↦
      (occ_cons_r hz1).elim (· ▸ hx) (hρ z)) hΓ hR
    rcases List.mem_cons.mp hlf with rfl | h1
    · exact False.elim (hA h)
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact False.elim (hB h)
      · exact ⟨lf, h2, h⟩

private lemma sh_iffR {W : Type w} {S : Set W} {R : W → W → Prop} {V : String → W → Prop}
    {Γ Δ} {x : ℕ} {A B : GLForm} (hr : ⟨x, .iff A B⟩ ∈ Δ)
    (ih1 : ∀ ρ, SequentHolds S R V ρ (.lform ⟨x, A⟩ :: Γ) (⟨x, B⟩ :: Δ))
    (ih2 : ∀ ρ, SequentHolds S R V ρ (.lform ⟨x, B⟩ :: Γ) (⟨x, A⟩ :: Δ)) (ρ : ℕ → W) :
    SequentHolds S R V ρ Γ Δ := by
  intro hρ hΓ hR
  have hx := hρ x (Or.inr (Or.inr ⟨.iff A B, hr⟩))
  by_cases hA : Holds (S, R) V A (ρ x)
  · by_cases hB : Holds (S, R) V B (ρ x)
    · exact ⟨⟨x, .iff A B⟩, hr, (holds_iff (S, R) V A B (ρ x)).mpr ⟨fun _ ↦ hB, fun _ ↦ hA⟩⟩
    · obtain ⟨lf, hlf, h⟩ := ih1 ρ
        (fun z hz ↦ (occ_cons_l hz).elim (· ▸ hx) fun hz1 ↦ (occ_cons_r hz1).elim (· ▸ hx) (hρ z))
        (fun lf' hlf' ↦ by
          rcases List.mem_cons.mp hlf' with h' | h2; · cases h'; exact hA
          · exact hΓ lf' h2) (hR_cons_l hR)
      rcases List.mem_cons.mp hlf with rfl | h1
      · exact False.elim (hB h)
      · exact ⟨lf, h1, h⟩
  · by_cases hB : Holds (S, R) V B (ρ x)
    · obtain ⟨lf, hlf, h⟩ := ih2 ρ
        (fun z hz ↦ (occ_cons_l hz).elim (· ▸ hx) fun hz1 ↦ (occ_cons_r hz1).elim (· ▸ hx) (hρ z))
        (fun lf' hlf' ↦ by
          rcases List.mem_cons.mp hlf' with h' | h2; · cases h'; exact hB
          · exact hΓ lf' h2) (hR_cons_l hR)
      rcases List.mem_cons.mp hlf with rfl | h1
      · exact False.elim (hA h)
      · exact ⟨lf, h1, h⟩
    · exact ⟨⟨x, .iff A B⟩, hr, (holds_iff (S, R) V A B (ρ x)).mpr
        ⟨fun h ↦ False.elim (hA h), fun h ↦ False.elim (hB h)⟩⟩

private lemma sh_boxL {W : Type w} {S : Set W} {R : W → W → Prop} {V : String → W → Prop}
    {Γ Δ} {x y : ℕ} {A : GLForm} (hrel : LabelledItem.rel x y ∈ Γ)
    (hbox : LabelledItem.lform ⟨x, .box A⟩ ∈ Γ)
    (ih : ∀ ρ, SequentHolds S R V ρ (.lform ⟨y, A⟩ :: Γ) Δ) (ρ : ℕ → W) :
    SequentHolds S R V ρ Γ Δ := by
  intro hρ hΓ hR
  have hy := hρ y (occ_rel_r hrel)
  have hA := ((holds_box (S, R) V A (ρ x)).mp (hΓ _ hbox)) (ρ y) ⟨hy, hR x y hrel⟩
  refine ih ρ (fun z hz ↦ (occ_cons_l hz).elim (· ▸ hy) (hρ z)) ?_ (hR_cons_l hR)
  intro lf hlf; rcases List.mem_cons.mp hlf with h | h1; · cases h; exact hA
  · exact hΓ lf h1

private lemma sh_boxR_std {W : Type w} {S : Set W} {R : W → W → Prop} {V : String → W → Prop}
    {Γ Δ} {x y : ℕ} {A : GLForm} (hr : ⟨x, .box A⟩ ∈ Δ) (hfresh : LabelFresh y Γ Δ)
    (ih : ∀ ρ, SequentHolds S R V ρ (.rel x y :: Γ) (⟨y, A⟩ :: Δ)) (ρ : ℕ → W) :
    SequentHolds S R V ρ Γ Δ := by
  intro hρ hΓ hR
  have hx := hρ x (Or.inr (Or.inr ⟨.box A, hr⟩))
  by_cases hbox : Holds (S, R) V (.box A) (ρ x)
  · exact ⟨⟨x, .box A⟩, hr, hbox⟩
  · rw [holds_box] at hbox; push Not at hbox
    obtain ⟨w, ⟨hwS, hxw⟩, hnotAw⟩ := hbox
    let ρ' : ℕ → W := Function.update ρ y w
    have hρ'_eq : ∀ z, labelOccurs z Γ Δ → ρ' z = ρ z := fun z hz ↦
      Function.update_of_ne (fun (heq : z = y) ↦ hfresh (heq ▸ hz)) w ρ
    have hρ'_y : ρ' y = w := Function.update_self y w ρ
    have hρ'_x : ρ' x = ρ x := hρ'_eq x (Or.inr (Or.inr ⟨.box A, hr⟩))
    obtain ⟨lf, hlf, h⟩ := ih ρ'
      (fun z hz ↦ by
        rcases occ_cons_rel hz with rfl | rfl | hz1
        · rw [hρ'_x]; exact hx
        · rw [hρ'_y]; exact hwS
        · rcases occ_cons_r hz1 with rfl | hz2
          · rw [hρ'_y]; exact hwS
          · rw [hρ'_eq z hz2]; exact hρ z hz2)
      (fun lf hlf ↦ by
        rcases List.mem_cons.mp hlf with h | h1; · cases h
        · rw [hρ'_eq lf.label (Or.inl ⟨lf.form, h1⟩)]; exact hΓ lf h1)
      (fun u v huv ↦ by
        rcases List.mem_cons.mp huv with h | h1
        · cases h; rw [hρ'_x, hρ'_y]; exact hxw
        · rw [hρ'_eq u (occ_rel_l h1), hρ'_eq v (occ_rel_r h1)]; exact hR u v h1)
    rcases List.mem_cons.mp hlf with rfl | h1
    · rw [hρ'_y] at h; exact False.elim (hnotAw h)
    · rw [hρ'_eq lf.label (Or.inr (Or.inr ⟨lf.form, h1⟩))] at h; exact ⟨lf, h1, h⟩

private lemma sh_trans {W : Type w} {S : Set W} {R : W → W → Prop} {V : String → W → Prop}
    (htr : ∀ a b c, a ∈ S → b ∈ S → c ∈ S → R a b → R b c → R a c)
    {Γ Δ} {x y z : ℕ} (h1 : LabelledItem.rel x y ∈ Γ) (h2 : LabelledItem.rel y z ∈ Γ)
    (ih : ∀ ρ, SequentHolds S R V ρ (.rel x z :: Γ) Δ) (ρ : ℕ → W) :
    SequentHolds S R V ρ Γ Δ := by
  intro hρ hΓ hR
  have hx := hρ x (occ_rel_l h1); have hy := hρ y (occ_rel_r h1); have hz := hρ z (occ_rel_r h2)
  have hxz := htr (ρ x) (ρ y) (ρ z) hx hy hz (hR x y h1) (hR y z h2)
  refine ih ρ (fun u hu ↦ by
      rcases occ_cons_rel hu with rfl | rfl | hu'; · exact hx
      · exact hz
      · exact hρ u hu')
    (fun lf hlf ↦ (List.mem_cons.mp hlf).elim (by rintro ⟨⟩) (hΓ lf))
    (fun u v huv ↦ (List.mem_cons.mp huv).elim (fun h ↦ by cases h; exact hxz) (hR u v))

/-! ### Labelled Sequent Calculus $\mathsf{G3K}$ and $\mathsf{G3K4}$ -/

/-- Labelled sequent calculus $\mathsf{G3K}$ for the minimal normal modal logic $\mathbb{K}$, with
atomic initial sequents $x : p, \Gamma \Rightarrow \Delta, x : p$, propositional rules within
labels, and modal rules $\mathcal{L}\Box$ and $\mathcal{R}\Box_{(y!)}$. -/
inductive G3KDeriv : List LabelledItem → List LabelledForm → Prop
  | initAtom {Γ Δ} {x : ℕ} {s : String}
      (hl : LabelledItem.lform ⟨x, .atom s⟩ ∈ Γ) (hr : ⟨x, .atom s⟩ ∈ Δ) : G3KDeriv Γ Δ
  | falseL {Γ Δ} {x : ℕ} (hl : LabelledItem.lform ⟨x, .false⟩ ∈ Γ) : G3KDeriv Γ Δ
  | trueR {Γ Δ} {x : ℕ} (hr : ⟨x, .true⟩ ∈ Δ) : G3KDeriv Γ Δ
  | andL {Γ Δ} {x : ℕ} {A B : GLForm} (hl : LabelledItem.lform ⟨x, .and A B⟩ ∈ Γ)
      (h : G3KDeriv (.lform ⟨x, A⟩ :: .lform ⟨x, B⟩ :: Γ) Δ) : G3KDeriv Γ Δ
  | andR {Γ Δ} {x : ℕ} {A B : GLForm} (hr : ⟨x, .and A B⟩ ∈ Δ)
      (h1 : G3KDeriv Γ (⟨x, A⟩ :: Δ)) (h2 : G3KDeriv Γ (⟨x, B⟩ :: Δ)) : G3KDeriv Γ Δ
  | orL {Γ Δ} {x : ℕ} {A B : GLForm} (hl : LabelledItem.lform ⟨x, .or A B⟩ ∈ Γ)
      (h1 : G3KDeriv (.lform ⟨x, A⟩ :: Γ) Δ) (h2 : G3KDeriv (.lform ⟨x, B⟩ :: Γ) Δ) : G3KDeriv Γ Δ
  | orR {Γ Δ} {x : ℕ} {A B : GLForm} (hr : ⟨x, .or A B⟩ ∈ Δ)
      (h : G3KDeriv Γ (⟨x, A⟩ :: ⟨x, B⟩ :: Δ)) : G3KDeriv Γ Δ
  | notL {Γ Δ} {x : ℕ} {A : GLForm} (hl : LabelledItem.lform ⟨x, .not A⟩ ∈ Γ)
      (h : G3KDeriv Γ (⟨x, A⟩ :: Δ)) : G3KDeriv Γ Δ
  | notR {Γ Δ} {x : ℕ} {A : GLForm} (hr : ⟨x, .not A⟩ ∈ Δ)
      (h : G3KDeriv (.lform ⟨x, A⟩ :: Γ) Δ) : G3KDeriv Γ Δ
  | impL {Γ Δ} {x : ℕ} {A B : GLForm} (hl : LabelledItem.lform ⟨x, .imp A B⟩ ∈ Γ)
      (h1 : G3KDeriv Γ (⟨x, A⟩ :: Δ)) (h2 : G3KDeriv (.lform ⟨x, B⟩ :: Γ) Δ) : G3KDeriv Γ Δ
  | impR {Γ Δ} {x : ℕ} {A B : GLForm} (hr : ⟨x, .imp A B⟩ ∈ Δ)
      (h : G3KDeriv (.lform ⟨x, A⟩ :: Γ) (⟨x, B⟩ :: Δ)) : G3KDeriv Γ Δ
  | iffL {Γ Δ} {x : ℕ} {A B : GLForm} (hl : LabelledItem.lform ⟨x, .iff A B⟩ ∈ Γ)
      (h1 : G3KDeriv (.lform ⟨x, A⟩ :: .lform ⟨x, B⟩ :: Γ) Δ)
      (h2 : G3KDeriv Γ (⟨x, A⟩ :: ⟨x, B⟩ :: Δ)) : G3KDeriv Γ Δ
  | iffR {Γ Δ} {x : ℕ} {A B : GLForm} (hr : ⟨x, .iff A B⟩ ∈ Δ)
      (h1 : G3KDeriv (.lform ⟨x, A⟩ :: Γ) (⟨x, B⟩ :: Δ))
      (h2 : G3KDeriv (.lform ⟨x, B⟩ :: Γ) (⟨x, A⟩ :: Δ)) : G3KDeriv Γ Δ
  | boxL {Γ Δ} {x y : ℕ} {A : GLForm} (hrel : LabelledItem.rel x y ∈ Γ)
      (hbox : LabelledItem.lform ⟨x, .box A⟩ ∈ Γ)
      (h : G3KDeriv (.lform ⟨y, A⟩ :: Γ) Δ) : G3KDeriv Γ Δ
  | boxR {Γ Δ} {x y : ℕ} {A : GLForm} (hr : ⟨x, .box A⟩ ∈ Δ) (hfresh : LabelFresh y Γ Δ)
      (h : G3KDeriv (.rel x y :: Γ) (⟨y, A⟩ :: Δ)) : G3KDeriv Γ Δ

/-- Admissibility of general initial sequents $x : A, \Gamma \Rightarrow \Delta, x : A$ in
$\mathsf{G3K}$ for arbitrary modal formulas `A : GLForm`. -/
theorem G3KDeriv.init {A : GLForm} :
    ∀ {Γ : List LabelledItem} {Δ : List LabelledForm} {x : ℕ},
      LabelledItem.lform ⟨x, A⟩ ∈ Γ → ⟨x, A⟩ ∈ Δ → G3KDeriv Γ Δ := by
  induction A with
  | false => intro _ _ _ hl _; exact .falseL hl
  | true => intro _ _ _ _ hr; exact .trueR hr
  | atom _ => intro _ _ _ hl hr; exact .initAtom hl hr
  | not _ ih =>
    intro _ _ _ hl hr
    exact .notL hl (.notR (List.mem_cons_of_mem _ hr) (ih List.mem_cons_self List.mem_cons_self))
  | and _ _ ihB ihC =>
    intro _ _ _ hl hr
    exact .andL hl (.andR hr (ihB List.mem_cons_self List.mem_cons_self)
      (ihC (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))
  | or _ _ ihB ihC =>
    intro _ _ _ hl hr
    exact .orR hr (.orL hl (ihB List.mem_cons_self List.mem_cons_self)
      (ihC List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)))
  | imp _ _ ihB ihC =>
    intro _ _ _ hl hr
    exact .impR hr (.impL (List.mem_cons_of_mem _ hl) (ihB List.mem_cons_self List.mem_cons_self)
      (ihC List.mem_cons_self List.mem_cons_self))
  | iff _ _ ihB ihC =>
    intro _ _ _ hl hr
    exact .iffR hr
      (.iffL (List.mem_cons_of_mem _ hl)
        (ihC (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
        (ihB List.mem_cons_self List.mem_cons_self))
      (.iffL (List.mem_cons_of_mem _ hl)
        (ihB List.mem_cons_self List.mem_cons_self)
        (ihC List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)))
  | box _ ih =>
    intro Γ Δ x hl hr
    refine .boxR hr (labelFresh_freshLabel Γ Δ) ?_
    exact .boxL List.mem_cons_self (List.mem_cons_of_mem _ hl)
      (ih List.mem_cons_self List.mem_cons_self)

/-- Every $\mathsf{G3pc}$ derivation lifts to $\mathsf{G3K}$ at any fixed world label `x`. -/
theorem G3pcDeriv.toG3KDeriv (x : ℕ) {Γ Δ : List GLForm} (hd : G3pcDeriv Γ Δ) :
    G3KDeriv (Γ.map fun A ↦ .lform ⟨x, A⟩) (Δ.map fun B ↦ ⟨x, B⟩) := by
  induction hd with
  | initAtom hl hr =>
    exact .initAtom (List.mem_map_of_mem hl) (List.mem_map_of_mem hr)
  | falseL hl => exact .falseL (List.mem_map_of_mem hl)
  | trueR hr => exact .trueR (List.mem_map_of_mem hr)
  | andL hl _ ih => exact .andL (List.mem_map_of_mem hl) ih
  | andR hr _ _ ih1 ih2 => exact .andR (List.mem_map_of_mem hr) ih1 ih2
  | orL hl _ _ ih1 ih2 => exact .orL (List.mem_map_of_mem hl) ih1 ih2
  | orR hr _ ih => exact .orR (List.mem_map_of_mem hr) ih
  | notL hl _ ih => exact .notL (List.mem_map_of_mem hl) ih
  | notR hr _ ih => exact .notR (List.mem_map_of_mem hr) ih
  | impL hl _ _ ih1 ih2 => exact .impL (List.mem_map_of_mem hl) ih1 ih2
  | impR hr _ ih => exact .impR (List.mem_map_of_mem hr) ih
  | iffL hl _ _ ih1 ih2 => exact .iffL (List.mem_map_of_mem hl) ih1 ih2
  | iffR hr _ _ ih1 ih2 => exact .iffR (List.mem_map_of_mem hr) ih1 ih2

/-- Soundness of $\mathsf{G3K}$ on arbitrary Kripke frames `(S, R)`. -/
theorem G3KDeriv.sound {W : Type w} (S : Set W) (R : W → W → Prop) (V : String → W → Prop)
    {Γ : List LabelledItem} {Δ : List LabelledForm} (hd : G3KDeriv Γ Δ) :
    ∀ ρ : ℕ → W, SequentHolds S R V ρ Γ Δ := by
  induction hd with
  | initAtom hl hr => intro ρ _ hΓ _; exact ⟨_, hr, hΓ _ hl⟩
  | falseL hl => intro ρ _ hΓ _; exact False.elim (holds_false (S, R) V _ (hΓ _ hl))
  | trueR hr => intro ρ _ _ _; exact ⟨_, hr, holds_true (S, R) V _⟩
  | andL hl _ ih => exact sh_andL hl ih
  | andR hr _ _ ih1 ih2 => exact sh_andR hr ih1 ih2
  | orL hl _ _ ih1 ih2 => exact sh_orL hl ih1 ih2
  | orR hr _ ih => exact sh_orR hr ih
  | notL hl _ ih => exact sh_notL hl ih
  | notR hr _ ih => exact sh_notR hr ih
  | impL hl _ _ ih1 ih2 => exact sh_impL hl ih1 ih2
  | impR hr _ ih => exact sh_impR hr ih
  | iffL hl _ _ ih1 ih2 => exact sh_iffL hl ih1 ih2
  | iffR hr _ _ ih1 ih2 => exact sh_iffR hr ih1 ih2
  | boxL hrel hbox _ ih => exact sh_boxL hrel hbox ih
  | boxR hr hf _ ih => exact sh_boxR_std hr hf ih

/-- Labelled sequent calculus $\mathsf{G3K4}$ for modal logic $\mathbb{K}4$, obtained by extending
$\mathsf{G3K}$ with the relational transitivity rule $\mathrm{Trans}$. -/
inductive G3K4Deriv : List LabelledItem → List LabelledForm → Prop
  | initAtom {Γ Δ} {x : ℕ} {s : String}
      (hl : LabelledItem.lform ⟨x, .atom s⟩ ∈ Γ) (hr : ⟨x, .atom s⟩ ∈ Δ) : G3K4Deriv Γ Δ
  | falseL {Γ Δ} {x : ℕ} (hl : LabelledItem.lform ⟨x, .false⟩ ∈ Γ) : G3K4Deriv Γ Δ
  | trueR {Γ Δ} {x : ℕ} (hr : ⟨x, .true⟩ ∈ Δ) : G3K4Deriv Γ Δ
  | andL {Γ Δ} {x : ℕ} {A B : GLForm} (hl : LabelledItem.lform ⟨x, .and A B⟩ ∈ Γ)
      (h : G3K4Deriv (.lform ⟨x, A⟩ :: .lform ⟨x, B⟩ :: Γ) Δ) : G3K4Deriv Γ Δ
  | andR {Γ Δ} {x : ℕ} {A B : GLForm} (hr : ⟨x, .and A B⟩ ∈ Δ)
      (h1 : G3K4Deriv Γ (⟨x, A⟩ :: Δ)) (h2 : G3K4Deriv Γ (⟨x, B⟩ :: Δ)) : G3K4Deriv Γ Δ
  | orL {Γ Δ} {x : ℕ} {A B : GLForm} (hl : LabelledItem.lform ⟨x, .or A B⟩ ∈ Γ)
      (h1 : G3K4Deriv (.lform ⟨x, A⟩ :: Γ) Δ)
      (h2 : G3K4Deriv (.lform ⟨x, B⟩ :: Γ) Δ) : G3K4Deriv Γ Δ
  | orR {Γ Δ} {x : ℕ} {A B : GLForm} (hr : ⟨x, .or A B⟩ ∈ Δ)
      (h : G3K4Deriv Γ (⟨x, A⟩ :: ⟨x, B⟩ :: Δ)) : G3K4Deriv Γ Δ
  | notL {Γ Δ} {x : ℕ} {A : GLForm} (hl : LabelledItem.lform ⟨x, .not A⟩ ∈ Γ)
      (h : G3K4Deriv Γ (⟨x, A⟩ :: Δ)) : G3K4Deriv Γ Δ
  | notR {Γ Δ} {x : ℕ} {A : GLForm} (hr : ⟨x, .not A⟩ ∈ Δ)
      (h : G3K4Deriv (.lform ⟨x, A⟩ :: Γ) Δ) : G3K4Deriv Γ Δ
  | impL {Γ Δ} {x : ℕ} {A B : GLForm} (hl : LabelledItem.lform ⟨x, .imp A B⟩ ∈ Γ)
      (h1 : G3K4Deriv Γ (⟨x, A⟩ :: Δ)) (h2 : G3K4Deriv (.lform ⟨x, B⟩ :: Γ) Δ) : G3K4Deriv Γ Δ
  | impR {Γ Δ} {x : ℕ} {A B : GLForm} (hr : ⟨x, .imp A B⟩ ∈ Δ)
      (h : G3K4Deriv (.lform ⟨x, A⟩ :: Γ) (⟨x, B⟩ :: Δ)) : G3K4Deriv Γ Δ
  | iffL {Γ Δ} {x : ℕ} {A B : GLForm} (hl : LabelledItem.lform ⟨x, .iff A B⟩ ∈ Γ)
      (h1 : G3K4Deriv (.lform ⟨x, A⟩ :: .lform ⟨x, B⟩ :: Γ) Δ)
      (h2 : G3K4Deriv Γ (⟨x, A⟩ :: ⟨x, B⟩ :: Δ)) : G3K4Deriv Γ Δ
  | iffR {Γ Δ} {x : ℕ} {A B : GLForm} (hr : ⟨x, .iff A B⟩ ∈ Δ)
      (h1 : G3K4Deriv (.lform ⟨x, A⟩ :: Γ) (⟨x, B⟩ :: Δ))
      (h2 : G3K4Deriv (.lform ⟨x, B⟩ :: Γ) (⟨x, A⟩ :: Δ)) : G3K4Deriv Γ Δ
  | boxL {Γ Δ} {x y : ℕ} {A : GLForm} (hrel : LabelledItem.rel x y ∈ Γ)
      (hbox : LabelledItem.lform ⟨x, .box A⟩ ∈ Γ)
      (h : G3K4Deriv (.lform ⟨y, A⟩ :: Γ) Δ) : G3K4Deriv Γ Δ
  | boxR {Γ Δ} {x y : ℕ} {A : GLForm} (hr : ⟨x, .box A⟩ ∈ Δ) (hfresh : LabelFresh y Γ Δ)
      (h : G3K4Deriv (.rel x y :: Γ) (⟨y, A⟩ :: Δ)) : G3K4Deriv Γ Δ
  | trans {Γ Δ} {x y z : ℕ} (h1 : LabelledItem.rel x y ∈ Γ) (h2 : LabelledItem.rel y z ∈ Γ)
      (h : G3K4Deriv (.rel x z :: Γ) Δ) : G3K4Deriv Γ Δ

/-- Every $\mathsf{G3K}$ derivation embeds into $\mathsf{G3K4}$. -/
theorem G3KDeriv.toG3K4Deriv {Γ : List LabelledItem} {Δ : List LabelledForm}
    (hd : G3KDeriv Γ Δ) : G3K4Deriv Γ Δ := by
  induction hd with
  | initAtom hl hr => exact .initAtom hl hr
  | falseL hl => exact .falseL hl
  | trueR hr => exact .trueR hr
  | andL hl _ ih => exact .andL hl ih
  | andR hr _ _ ih1 ih2 => exact .andR hr ih1 ih2
  | orL hl _ _ ih1 ih2 => exact .orL hl ih1 ih2
  | orR hr _ ih => exact .orR hr ih
  | notL hl _ ih => exact .notL hl ih
  | notR hr _ ih => exact .notR hr ih
  | impL hl _ _ ih1 ih2 => exact .impL hl ih1 ih2
  | impR hr _ ih => exact .impR hr ih
  | iffL hl _ _ ih1 ih2 => exact .iffL hl ih1 ih2
  | iffR hr _ _ ih1 ih2 => exact .iffR hr ih1 ih2
  | boxL hrel hbox _ ih => exact .boxL hrel hbox ih
  | boxR hr hf _ ih => exact .boxR hr hf ih

/-- Admissibility of general initial sequents $x : A, \Gamma \Rightarrow \Delta, x : A$ in
$\mathsf{G3K4}$. -/
theorem G3K4Deriv.init {Γ : List LabelledItem} {Δ : List LabelledForm} {x : ℕ} {A : GLForm}
    (hl : LabelledItem.lform ⟨x, A⟩ ∈ Γ) (hr : ⟨x, A⟩ ∈ Δ) : G3K4Deriv Γ Δ :=
  (G3KDeriv.init hl hr).toG3K4Deriv

/-- Soundness of $\mathsf{G3K4}$ on transitive Kripke frames `(S, R)`. -/
theorem G3K4Deriv.sound {W : Type w} {S : Set W} {R : W → W → Prop}
    (htr : ∀ a b c, a ∈ S → b ∈ S → c ∈ S → R a b → R b c → R a c)
    (V : String → W → Prop) {Γ : List LabelledItem} {Δ : List LabelledForm}
    (hd : G3K4Deriv Γ Δ) : ∀ ρ : ℕ → W, SequentHolds S R V ρ Γ Δ := by
  induction hd with
  | initAtom hl hr => intro ρ _ hΓ _; exact ⟨_, hr, hΓ _ hl⟩
  | falseL hl => intro ρ _ hΓ _; exact False.elim (holds_false (S, R) V _ (hΓ _ hl))
  | trueR hr => intro ρ _ _ _; exact ⟨_, hr, holds_true (S, R) V _⟩
  | andL hl _ ih => exact sh_andL hl ih
  | andR hr _ _ ih1 ih2 => exact sh_andR hr ih1 ih2
  | orL hl _ _ ih1 ih2 => exact sh_orL hl ih1 ih2
  | orR hr _ ih => exact sh_orR hr ih
  | notL hl _ ih => exact sh_notL hl ih
  | notR hr _ ih => exact sh_notR hr ih
  | impL hl _ _ ih1 ih2 => exact sh_impL hl ih1 ih2
  | impR hr _ ih => exact sh_impR hr ih
  | iffL hl _ _ ih1 ih2 => exact sh_iffL hl ih1 ih2
  | iffR hr _ _ ih1 ih2 => exact sh_iffR hr ih1 ih2
  | boxL hrel hbox _ ih => exact sh_boxL hrel hbox ih
  | boxR hr hf _ ih => exact sh_boxR_std hr hf ih
  | trans h1 h2 _ ih => exact sh_trans htr h1 h2 ih

/-! ### Modified Löb Forcing Condition and Negri's Calculus $\mathsf{G3KGL}$ -/

/-- Modified Löb forcing equivalence on `IsTransNT` frames: for any world `x ∈ S`, `x` forces
$\Box A$ iff every `R`-successor `y ∈ S` of `x` that forces $\Box A$ also forces `A`. -/
theorem holds_box_lob_iff {W : Type w} {S : Set W} {R : W → W → Prop} (hNT : IsTransNT (S, R))
    (V : String → W → Prop) (A : GLForm) {x : W} (hx : x ∈ S) :
    Holds (S, R) V (.box A) x ↔
      ∀ y, y ∈ S ∧ R x y → Holds (S, R) V (.box A) y → Holds (S, R) V A y := by
  refine ⟨fun hbox y ⟨hyS, hxy⟩ _ ↦ (holds_box (S, R) V A x).mp hbox y ⟨hyS, hxy⟩, fun h ↦ ?_⟩
  obtain ⟨_, hdom, htr, hwf⟩ := isTransNT_iff.mp hNT
  have hlob := (transNT_iff_lob S R hdom).mp ⟨htr, hwf⟩ A
  have hv := holdsIn_iff.mp hlob V x hx
  simp only [lobSchema_def, holds_imp, holds_box] at hv
  exact (holds_box (S, R) V A x).mpr
    (hv fun y ⟨hyS, hxy⟩ hboxy ↦ h y ⟨hyS, hxy⟩ ((holds_box (S, R) V A y).mpr hboxy))

/-- Specialization of `holds_box_lob_iff` to `IsITF` frames. -/
theorem holds_box_lob_iff_of_isITF {W : Type w} {S : Set W} {R : W → W → Prop}
    (hITF : IsITF (S, R)) (V : String → W → Prop) (A : GLForm) {x : W} (hx : x ∈ S) :
    Holds (S, R) V (.box A) x ↔
      ∀ y, y ∈ S ∧ R x y → Holds (S, R) V (.box A) y → Holds (S, R) V A y :=
  holds_box_lob_iff (isTransNT_of_isITF hITF) V A hx

/-- Left-to-right standard $\Box$-forcing elimination (`boxl1`/`boxl2`). -/
theorem holds_box_left_elim {W : Type w} {S : Set W} {R : W → W → Prop}
    (V : String → W → Prop) (A : GLForm) {x y : W} (hbox : Holds (S, R) V (.box A) x)
    (hy : y ∈ S) (hxy : R x y) : Holds (S, R) V A y :=
  (holds_box (S, R) V A x).mp hbox y ⟨hy, hxy⟩

/-- Negri's labelled sequent calculus $\mathsf{G3KGL}$ for Gödel–Löb provability logic, with atomic
initial sequents $x : p, \Gamma \Rightarrow \Delta, x : p$, propositional rules, modal rules
$\mathcal{L}\Box$ and $\mathcal{R}\Box^{\text{Löb}}_{(y!)}$, and semantic rules $\mathrm{Irref}$
and $\mathrm{Trans}$. -/
inductive G3KGLDeriv : List LabelledItem → List LabelledForm → Prop
  | initAtom {Γ Δ} {x : ℕ} {s : String}
      (hl : LabelledItem.lform ⟨x, .atom s⟩ ∈ Γ) (hr : ⟨x, .atom s⟩ ∈ Δ) : G3KGLDeriv Γ Δ
  | falseL {Γ Δ} {x : ℕ} (hl : LabelledItem.lform ⟨x, .false⟩ ∈ Γ) : G3KGLDeriv Γ Δ
  | trueR {Γ Δ} {x : ℕ} (hr : ⟨x, .true⟩ ∈ Δ) : G3KGLDeriv Γ Δ
  | andL {Γ Δ} {x : ℕ} {A B : GLForm} (hl : LabelledItem.lform ⟨x, .and A B⟩ ∈ Γ)
      (h : G3KGLDeriv (.lform ⟨x, A⟩ :: .lform ⟨x, B⟩ :: Γ) Δ) : G3KGLDeriv Γ Δ
  | andR {Γ Δ} {x : ℕ} {A B : GLForm} (hr : ⟨x, .and A B⟩ ∈ Δ)
      (h1 : G3KGLDeriv Γ (⟨x, A⟩ :: Δ)) (h2 : G3KGLDeriv Γ (⟨x, B⟩ :: Δ)) : G3KGLDeriv Γ Δ
  | orL {Γ Δ} {x : ℕ} {A B : GLForm} (hl : LabelledItem.lform ⟨x, .or A B⟩ ∈ Γ)
      (h1 : G3KGLDeriv (.lform ⟨x, A⟩ :: Γ) Δ)
      (h2 : G3KGLDeriv (.lform ⟨x, B⟩ :: Γ) Δ) : G3KGLDeriv Γ Δ
  | orR {Γ Δ} {x : ℕ} {A B : GLForm} (hr : ⟨x, .or A B⟩ ∈ Δ)
      (h : G3KGLDeriv Γ (⟨x, A⟩ :: ⟨x, B⟩ :: Δ)) : G3KGLDeriv Γ Δ
  | notL {Γ Δ} {x : ℕ} {A : GLForm} (hl : LabelledItem.lform ⟨x, .not A⟩ ∈ Γ)
      (h : G3KGLDeriv Γ (⟨x, A⟩ :: Δ)) : G3KGLDeriv Γ Δ
  | notR {Γ Δ} {x : ℕ} {A : GLForm} (hr : ⟨x, .not A⟩ ∈ Δ)
      (h : G3KGLDeriv (.lform ⟨x, A⟩ :: Γ) Δ) : G3KGLDeriv Γ Δ
  | impL {Γ Δ} {x : ℕ} {A B : GLForm} (hl : LabelledItem.lform ⟨x, .imp A B⟩ ∈ Γ)
      (h1 : G3KGLDeriv Γ (⟨x, A⟩ :: Δ)) (h2 : G3KGLDeriv (.lform ⟨x, B⟩ :: Γ) Δ) : G3KGLDeriv Γ Δ
  | impR {Γ Δ} {x : ℕ} {A B : GLForm} (hr : ⟨x, .imp A B⟩ ∈ Δ)
      (h : G3KGLDeriv (.lform ⟨x, A⟩ :: Γ) (⟨x, B⟩ :: Δ)) : G3KGLDeriv Γ Δ
  | iffL {Γ Δ} {x : ℕ} {A B : GLForm} (hl : LabelledItem.lform ⟨x, .iff A B⟩ ∈ Γ)
      (h1 : G3KGLDeriv (.lform ⟨x, A⟩ :: .lform ⟨x, B⟩ :: Γ) Δ)
      (h2 : G3KGLDeriv Γ (⟨x, A⟩ :: ⟨x, B⟩ :: Δ)) : G3KGLDeriv Γ Δ
  | iffR {Γ Δ} {x : ℕ} {A B : GLForm} (hr : ⟨x, .iff A B⟩ ∈ Δ)
      (h1 : G3KGLDeriv (.lform ⟨x, A⟩ :: Γ) (⟨x, B⟩ :: Δ))
      (h2 : G3KGLDeriv (.lform ⟨x, B⟩ :: Γ) (⟨x, A⟩ :: Δ)) : G3KGLDeriv Γ Δ
  | boxL {Γ Δ} {x y : ℕ} {A : GLForm} (hrel : LabelledItem.rel x y ∈ Γ)
      (hbox : LabelledItem.lform ⟨x, .box A⟩ ∈ Γ)
      (h : G3KGLDeriv (.lform ⟨y, A⟩ :: Γ) Δ) : G3KGLDeriv Γ Δ
  | boxR {Γ Δ} {x y : ℕ} {A : GLForm} (hr : ⟨x, .box A⟩ ∈ Δ) (hfresh : LabelFresh y Γ Δ)
      (h : G3KGLDeriv (.rel x y :: .lform ⟨y, .box A⟩ :: Γ) (⟨y, A⟩ :: Δ)) : G3KGLDeriv Γ Δ
  | irref {Γ Δ} {x : ℕ} (hrel : LabelledItem.rel x x ∈ Γ) : G3KGLDeriv Γ Δ
  | trans {Γ Δ} {x y z : ℕ} (h1 : LabelledItem.rel x y ∈ Γ) (h2 : LabelledItem.rel y z ∈ Γ)
      (h : G3KGLDeriv (.rel x z :: Γ) Δ) : G3KGLDeriv Γ Δ

/-- Admissibility of general initial sequents $x : A, \Gamma \Rightarrow \Delta, x : A$ in
$\mathsf{G3KGL}$ for arbitrary modal formulas `A : GLForm`. -/
theorem G3KGLDeriv.init {A : GLForm} :
    ∀ {Γ : List LabelledItem} {Δ : List LabelledForm} {x : ℕ},
      LabelledItem.lform ⟨x, A⟩ ∈ Γ → ⟨x, A⟩ ∈ Δ → G3KGLDeriv Γ Δ := by
  induction A with
  | false => intro _ _ _ hl _; exact .falseL hl
  | true => intro _ _ _ _ hr; exact .trueR hr
  | atom _ => intro _ _ _ hl hr; exact .initAtom hl hr
  | not _ ih =>
    intro _ _ _ hl hr
    exact .notL hl (.notR (List.mem_cons_of_mem _ hr) (ih List.mem_cons_self List.mem_cons_self))
  | and _ _ ihB ihC =>
    intro _ _ _ hl hr
    exact .andL hl (.andR hr (ihB List.mem_cons_self List.mem_cons_self)
      (ihC (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))
  | or _ _ ihB ihC =>
    intro _ _ _ hl hr
    exact .orR hr (.orL hl (ihB List.mem_cons_self List.mem_cons_self)
      (ihC List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)))
  | imp _ _ ihB ihC =>
    intro _ _ _ hl hr
    exact .impR hr (.impL (List.mem_cons_of_mem _ hl) (ihB List.mem_cons_self List.mem_cons_self)
      (ihC List.mem_cons_self List.mem_cons_self))
  | iff _ _ ihB ihC =>
    intro _ _ _ hl hr
    exact .iffR hr
      (.iffL (List.mem_cons_of_mem _ hl)
        (ihC (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
        (ihB List.mem_cons_self List.mem_cons_self))
      (.iffL (List.mem_cons_of_mem _ hl)
        (ihB List.mem_cons_self List.mem_cons_self)
        (ihC List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)))
  | box _ ih =>
    intro Γ Δ x hl hr
    refine .boxR hr (labelFresh_freshLabel Γ Δ) ?_
    exact .boxL List.mem_cons_self (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl))
      (ih List.mem_cons_self List.mem_cons_self)

/-- Soundness of $\mathsf{G3KGL}$ on all transitive Noetherian (`IsTransNT`) frames. -/
theorem G3KGLDeriv.sound_transNT {W : Type w} {S : Set W} {R : W → W → Prop}
    (hNT : IsTransNT (S, R)) (V : String → W → Prop) {Γ : List LabelledItem}
    {Δ : List LabelledForm} (hd : G3KGLDeriv Γ Δ) : ∀ ρ : ℕ → W, SequentHolds S R V ρ Γ Δ := by
  have hirr : ∀ x : W, ¬ R x x := fun _ ↦ hNT.irrefl
  obtain ⟨_, _, htr, _⟩ := isTransNT_iff.mp hNT
  induction hd with
  | initAtom hl hr => intro ρ _ hΓ _; exact ⟨_, hr, hΓ _ hl⟩
  | falseL hl => intro ρ _ hΓ _; exact False.elim (holds_false (S, R) V _ (hΓ _ hl))
  | trueR hr => intro ρ _ _ _; exact ⟨_, hr, holds_true (S, R) V _⟩
  | andL hl _ ih => exact sh_andL hl ih
  | andR hr _ _ ih1 ih2 => exact sh_andR hr ih1 ih2
  | orL hl _ _ ih1 ih2 => exact sh_orL hl ih1 ih2
  | orR hr _ ih => exact sh_orR hr ih
  | notL hl _ ih => exact sh_notL hl ih
  | notR hr _ ih => exact sh_notR hr ih
  | impL hl _ _ ih1 ih2 => exact sh_impL hl ih1 ih2
  | impR hr _ ih => exact sh_impR hr ih
  | iffL hl _ _ ih1 ih2 => exact sh_iffL hl ih1 ih2
  | iffR hr _ _ ih1 ih2 => exact sh_iffR hr ih1 ih2
  | boxL hrel hbox _ ih => exact sh_boxL hrel hbox ih
  | @boxR Γ Δ x y A hr hfresh _ ih =>
    intro ρ hρ hΓ hR
    have hx := hρ x (Or.inr (Or.inr ⟨.box A, hr⟩))
    by_cases hbox : Holds (S, R) V (.box A) (ρ x)
    · exact ⟨⟨x, .box A⟩, hr, hbox⟩
    · rw [holds_box_lob_iff hNT V A hx] at hbox; push Not at hbox
      obtain ⟨w, ⟨hwS, hxw⟩, hboxw, hnotAw⟩ := hbox
      let ρ' : ℕ → W := Function.update ρ y w
      have hρ'_eq : ∀ z, labelOccurs z Γ Δ → ρ' z = ρ z := fun z hz ↦
        Function.update_of_ne (fun (heq : z = y) ↦ hfresh (heq ▸ hz)) w ρ
      have hρ'_y : ρ' y = w := Function.update_self y w ρ
      have hρ'_x : ρ' x = ρ x := hρ'_eq x (Or.inr (Or.inr ⟨.box A, hr⟩))
      obtain ⟨lf, hlf, h⟩ := ih ρ'
        (fun z hz ↦ by
          rcases occ_cons_rel hz with rfl | rfl | hz1
          · rw [hρ'_x]; exact hx
          · rw [hρ'_y]; exact hwS
          · rcases occ_cons_l hz1 with rfl | hz2
            · rw [hρ'_y]; exact hwS
            · rcases occ_cons_r hz2 with rfl | hz3
              · rw [hρ'_y]; exact hwS
              · rw [hρ'_eq z hz3]; exact hρ z hz3)
        (fun lf hlf ↦ by
          rcases List.mem_cons.mp hlf with h | h1; · cases h
          · rcases List.mem_cons.mp h1 with h | h2
            · cases h; rw [hρ'_y]; exact hboxw
            · rw [hρ'_eq lf.label (Or.inl ⟨lf.form, h2⟩)]; exact hΓ lf h2)
        (fun u v huv ↦ by
          rcases List.mem_cons.mp huv with h | h1
          · cases h; rw [hρ'_x, hρ'_y]; exact hxw
          · rcases List.mem_cons.mp h1 with h | h2; · cases h
            · rw [hρ'_eq u (occ_rel_l h2), hρ'_eq v (occ_rel_r h2)]; exact hR u v h2)
      rcases List.mem_cons.mp hlf with rfl | h1
      · rw [hρ'_y] at h; exact False.elim (hnotAw h)
      · rw [hρ'_eq lf.label (Or.inr (Or.inr ⟨lf.form, h1⟩))] at h; exact ⟨lf, h1, h⟩
  | irref hrel =>
    intro ρ _ _ hR
    exact False.elim (hirr (ρ _) (hR _ _ hrel))
  | trans h1 h2 _ ih => exact sh_trans htr h1 h2 ih

/-- Soundness of $\mathsf{G3KGL}$ on all `IsITF` frames. -/
theorem G3KGLDeriv.sound {W : Type w} {S : Set W} {R : W → W → Prop} (hITF : IsITF (S, R))
    (V : String → W → Prop) {Γ : List LabelledItem} {Δ : List LabelledForm}
    (hd : G3KGLDeriv Γ Δ) : ∀ ρ : ℕ → W, SequentHolds S R V ρ Γ Δ :=
  hd.sound_transNT (isTransNT_of_isITF hITF) V

/-- Reflection from $\mathsf{G3KGL}$ to $\mathbb{GL}$: any root derivation
`G3KGLDeriv [] [⟨0, p⟩]` yields `GLProves p` via `completeness_num`. -/
theorem glProves_of_g3kglDeriv {p : GLForm} (h : G3KGLDeriv [] [⟨0, p⟩]) : GLProves p := by
  refine completeness_num ?_
  rw [valid_iff]
  intro f hf
  rw [holdsIn_iff]
  intro V w hw
  have hsound := h.sound (mem_itfClass_iff.mp hf) V (fun _ ↦ w)
  obtain ⟨lf, hlf, hholds⟩ := hsound (fun _ _ ↦ hw)
    (fun _ hm ↦ False.elim (List.not_mem_nil hm))
    (fun _ _ hm ↦ False.elim (List.not_mem_nil hm))
  rcases List.mem_singleton.mp hlf with rfl
  exact hholds

end GLForm

end Papers.arxiv_2205_03659
