module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Akbar Tabatabai, Rosalie
   Iemhoff, Raheleh Jalali, "Uniform Lyndon Interpolation for Basic Non-normal Modal and
   Conditional Logics", arXiv:2208.05202, https://arxiv.org/abs/2208.05202. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2208_05202.Defs

/-!
# Hilbert Calculi for Non-normal Modal and Conditional Logics and Translations

Hilbert-style axiomatizations of the basic non-normal modal logics (`figModalHilbert`) and
conditional logics (`figConditionalLogics`) from Section 2.1 of Akbar Tabatabai, Iemhoff, and
Jalali (arXiv:2208.05202), derived rules for sequent completeness, and the translations $t$ and
$s$ from Section 5.

## Main declarations

- Modal: `ModalLogic`, `ModalLogic.hasM`, `ModalLogic.hasC`, `ModalLogic.hasN`,
  `ModalHilbertDeriv`, `ModalHilbertProves`, `ModalHilbertSet`, `ModalHilbertDeriv.subst`,
  `ModalHilbertProves.subst`, `isLogic_modalHilbertSet`, `ModalHilbertProves.mono`,
  `ModalHilbertProves.ruleE_imp`, `ModalHilbertProves.ruleM_imp`,
  `ModalHilbertProves.axN_of_proves`, `ModalHilbertProves.conjList_box_imp`,
  `ModalHilbertProves.ruleMC_conjList`.
- Conditional: `CondLogic`, `CondLogic.hasCM`, `CondLogic.hasCC`, `CondLogic.hasCN`,
  `CondLogic.hasID`, `CondLogic.hasCEM`, `CondHilbertDeriv`, `CondHilbertProves`, `CondHilbertSet`,
  `CondHilbertDeriv.subst`, `CondHilbertProves.subst`, `isLogic_condHilbertSet`,
  `CondHilbertProves.mono`, `CondHilbertProves.ruleCM_imp`, `CondHilbertProves.ruleCMC_conjList`,
  `CondHilbertProves.cond_and_conjList_of_ne_nil`, `CondHilbertProves.cond_and_conjList`,
  `CondHilbertProves.ruleCKID_conjList`, `CondHilbertProves.ruleCKCEM_list`,
  `CondHilbertProves.ruleCKCEMID_list`, `CondHilbertProves.ckcem_subset_ckcemid`.
- Translations: `Form.transT`, `Form.transS`, `Form.transS_transT`, `Form.vars_transT`,
  `Form.vars_transS_subset`, `Form.IsTautology.transT`, `Form.IsTautology.transS`,
  `modalHilbertProves_EC_imp_transT`, `condHilbertProves_CEC_imp_transS`,
  `modalHilbertProves_ECN_imp_transT`, `condHilbertProves_CECN_imp_transS`.

## Source correspondence

From `arXiv:2208.05202`
`Uniform_Lyndon_Interpolation_for_Basic_Non-normal_Modal_and_Conditional_Logics.tex`:
- Section 2.1 (lines 271–399, `figModalHilbert`, `figConditionalLogics`): `ModalLogic`,
  `ModalHilbertDeriv`, `ModalHilbertProves`, `ModalHilbertSet`, `isLogic_modalHilbertSet`,
  `CondLogic`, `CondHilbertDeriv`, `CondHilbertProves`, `CondHilbertSet`, `isLogic_condHilbertSet`.
- Section 5 (lines 1471–1484, ): `Form.transT`, `Form.transS`,
  `Form.transS_transT`, `Form.vars_transT`, `Form.vars_transS_subset`,
  `modalHilbertProves_EC_imp_transT`, `condHilbertProves_CEC_imp_transS`,
  `modalHilbertProves_ECN_imp_transT`, `condHilbertProves_CECN_imp_transS`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2208_05202

section Helpers
variable {α : Type u} {k : LogicKind}

private lemma isLogic_iff_refl {L : Set (Form α k)} (hL : IsLogic L) (φ : Form α k) :
    φ.iff φ ∈ L := hL.iff_intro (hL.imp_refl φ) (hL.imp_refl φ)
private lemma isLogic_iff_symm {L : Set (Form α k)} (hL : IsLogic L) {φ ψ : Form α k}
    (h : φ.iff ψ ∈ L) : ψ.iff φ ∈ L := hL.iff_intro (hL.iff_right h) (hL.iff_left h)
private lemma isLogic_iff_self_and_top {L : Set (Form α k)} (hL : IsLogic L) (φ : Form α k) :
    φ.iff (φ.and Form.top) ∈ L :=
  hL.taut fun vA vN ↦ by
    simp only [Form.evalProp_iff, Form.evalProp_and, Form.evalProp_top, Bool.and_true,
      beq_self_eq_true]
private lemma isLogic_imp_of_mem {L : Set (Form α k)} (hL : IsLogic L) (χ : Form α k)
    {φ : Form α k} (h : φ ∈ L) : χ.imp φ ∈ L := hL.mp h (hL.taut fun vA vN ↦ by
  simp only [Form.evalProp_imp]; cases φ.evalProp vA vN <;> cases χ.evalProp vA vN <;> rfl)
private lemma isLogic_and_imp_and {L : Set (Form α k)} (hL : IsLogic L) {φ₁ φ₂ ψ₁ ψ₂ : Form α k}
    (h₁ : φ₁.imp φ₂ ∈ L) (h₂ : ψ₁.imp ψ₂ ∈ L) : (φ₁.and ψ₁).imp (φ₂.and ψ₂) ∈ L :=
  hL.imp_and_intro (hL.imp_trans (hL.taut (Form.IsTautology.and_left φ₁ ψ₁)) h₁)
    (hL.imp_trans (hL.taut (Form.IsTautology.and_right φ₁ ψ₁)) h₂)
private lemma isLogic_conjList_map_imp {β : Type v} {L : Set (Form α k)} (hL : IsLogic L)
    {f g : β → Form α k} {l : List β} (h : ∀ x ∈ l, (f x).imp (g x) ∈ L) :
    (Form.conjList (l.map f)).imp (Form.conjList (l.map g)) ∈ L := by
  induction l with
  | nil => exact hL.imp_refl Form.top
  | cons x tl ih =>
    simp only [List.map_cons, Form.conjList_cons]
    exact isLogic_and_imp_and hL (h x List.mem_cons_self)
      (ih fun y hy ↦ h y (List.mem_cons_of_mem x hy))
private lemma isTautology_conjList_neg_imp_neg_disjList (l : List (Form α k)) :
    ((Form.conjList (l.map Form.neg)).imp (Form.disjList l).neg).IsTautology := by
  intro vA vN; induction l with
  | nil => simp
  | cons φ tl ih =>
    simp only [List.map_cons, Form.conjList_cons, Form.disjList_cons, Form.evalProp_imp,
      Form.evalProp_and, Form.evalProp_neg, Form.evalProp_or] at ih ⊢
    cases h₁ : (Form.conjList (tl.map Form.neg)).evalProp vA vN <;> cases h₂ : φ.evalProp vA vN <;>
      cases h₃ : (Form.disjList tl).evalProp vA vN <;>
      simp_all only [Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.or_true,
        Bool.or_false]
end Helpers

/-! ### Modal Hilbert Logics (`figModalHilbert`) -/

/-- Non-normal modal logics from Figure `figModalHilbert`:
`E`, `EN`, `M`, `MN`, `MC`, `K`, `EC`, `ECN`. -/
inductive ModalLogic : Type
  | E | EN | M | MN | MC | K | EC | ECN
  deriving DecidableEq, Repr

namespace ModalLogic
/-- Whether `L` includes axiom $(\mathrm{M})$. -/
def hasM : ModalLogic → Bool | .M | .MN | .MC | .K => true | _ => false
/-- Whether `L` includes axiom $(\mathrm{C})$. -/
def hasC : ModalLogic → Bool | .MC | .K | .EC | .ECN => true | _ => false
/-- Whether `L` includes axiom $(\mathrm{N})$. -/
def hasN : ModalLogic → Bool | .EN | .MN | .K | .ECN => true | _ => false

lemma hasM_def (L : ModalLogic) :
    L.hasM = match L with | .M | .MN | .MC | .K => true | _ => false := by cases L <;> rfl
lemma hasC_def (L : ModalLogic) :
    L.hasC = match L with | .MC | .K | .EC | .ECN => true | _ => false := by cases L <;> rfl
lemma hasN_def (L : ModalLogic) :
    L.hasN = match L with | .EN | .MN | .K | .ECN => true | _ => false := by cases L <;> rfl

@[simp, grind =] theorem hasM_eq_true (L : ModalLogic) :
    L.hasM = true ↔ L = .M ∨ L = .MN ∨ L = .MC ∨ L = .K := by cases L <;> decide
@[simp, grind =] theorem hasC_eq_true (L : ModalLogic) :
    L.hasC = true ↔ L = .MC ∨ L = .K ∨ L = .EC ∨ L = .ECN := by cases L <;> decide
@[simp, grind =] theorem hasN_eq_true (L : ModalLogic) :
    L.hasN = true ↔ L = .EN ∨ L = .MN ∨ L = .K ∨ L = .ECN := by cases L <;> decide
@[simp, grind =] theorem hasM_eq_false (L : ModalLogic) :
    L.hasM = false ↔ L = .E ∨ L = .EN ∨ L = .EC ∨ L = .ECN := by cases L <;> decide
@[simp, grind =] theorem hasC_eq_false (L : ModalLogic) :
    L.hasC = false ↔ L = .E ∨ L = .EN ∨ L = .M ∨ L = .MN := by cases L <;> decide
@[simp, grind =] theorem hasN_eq_false (L : ModalLogic) :
    L.hasN = false ↔ L = .E ∨ L = .M ∨ L = .MC ∨ L = .EC := by cases L <;> decide
end ModalLogic

/-- Hilbert-style derivations for a non-normal modal logic `L : ModalLogic`. -/
inductive ModalHilbertDeriv {α : Type u} (L : ModalLogic) : Form α .modal → Type u
  /-- Classical propositional tautology. -/
  | taut {φ : Form α .modal} (h : φ.IsTautology) : ModalHilbertDeriv L φ
  /-- Modus ponens: from `φ → ψ` and `φ`, infer `ψ`. -/
  | mp {φ ψ : Form α .modal} :
      ModalHilbertDeriv L (φ.imp ψ) → ModalHilbertDeriv L φ → ModalHilbertDeriv L ψ
  /-- Congruence rule $(E)$: from `φ ↔ ψ`, infer `□φ ↔ □ψ`. -/
  | ruleE {φ ψ : Form α .modal} :
      ModalHilbertDeriv L (φ.iff ψ) → ModalHilbertDeriv L (φ.box.iff ψ.box)
  /-- Axiom $(M)$: `□(φ ∧ ψ) → □φ ∧ □ψ`, when `L.hasM = true`. -/
  | axM (hL : L.hasM = true) (φ ψ : Form α .modal) :
      ModalHilbertDeriv L (((φ.and ψ).box).imp (φ.box.and ψ.box))
  /-- Axiom $(C)$: `□φ ∧ □ψ → □(φ ∧ ψ)`, when `L.hasC = true`. -/
  | axC (hL : L.hasC = true) (φ ψ : Form α .modal) :
      ModalHilbertDeriv L ((φ.box.and ψ.box).imp ((φ.and ψ).box))
  /-- Axiom $(N)$: `□⊤`, when `L.hasN = true`. -/
  | axN (hL : L.hasN = true) : ModalHilbertDeriv L (Form.box (Form.top : Form α .modal))

namespace ModalHilbertDeriv
/-- Simultaneous substitution preserves modal Hilbert derivations. -/
def subst {α : Type u} {β : Type v} {L : ModalLogic} {φ : Form α .modal}
    (d : ModalHilbertDeriv L φ) (σ : α → Form β .modal) : ModalHilbertDeriv L (φ.subst σ) :=
  match d with
  | .taut h => .taut (h.subst σ) | .mp d₁ d₂ => .mp (d₁.subst σ) (d₂.subst σ)
  | .ruleE d₁ => .ruleE (d₁.subst σ) | .axM hL ψ χ => .axM hL (ψ.subst σ) (χ.subst σ)
  | .axC hL ψ χ => .axC hL (ψ.subst σ) (χ.subst σ) | .axN hL => .axN hL
/-- Monotonicity of modal Hilbert derivations along axiom-flag implications. -/
def mono {α : Type u} {L₁ L₂ : ModalLogic} (hM : L₁.hasM = true → L₂.hasM = true)
    (hC : L₁.hasC = true → L₂.hasC = true) (hN : L₁.hasN = true → L₂.hasN = true)
    {φ : Form α .modal} (d : ModalHilbertDeriv L₁ φ) : ModalHilbertDeriv L₂ φ :=
  match d with
  | .taut h => .taut h | .mp d₁ d₂ => .mp (d₁.mono hM hC hN) (d₂.mono hM hC hN)
  | .ruleE d₁ => .ruleE (d₁.mono hM hC hN) | .axM hL ψ χ => .axM (hM hL) ψ χ
  | .axC hL ψ χ => .axC (hC hL) ψ χ | .axN hL => .axN (hN hL)
end ModalHilbertDeriv

/-- Provability `L ⊢ φ` in the modal Hilbert system `L`. -/
def ModalHilbertProves {α : Type u} (L : ModalLogic) (φ : Form α .modal) : Prop :=
  Nonempty (ModalHilbertDeriv L φ)
/-- Set of formulas provable in the modal Hilbert system `L`. -/
def ModalHilbertSet {α : Type u} (L : ModalLogic) : Set (Form α .modal) :=
  {φ | ModalHilbertProves L φ}
lemma modalHilbertProves_def {α : Type u} (L : ModalLogic) (φ : Form α .modal) :
    ModalHilbertProves L φ = Nonempty (ModalHilbertDeriv L φ) := rfl
theorem modalHilbertProves_iff {α : Type u} (L : ModalLogic) (φ : Form α .modal) :
    ModalHilbertProves L φ ↔ Nonempty (ModalHilbertDeriv L φ) := Iff.rfl
lemma modalHilbertSet_def {α : Type u} (L : ModalLogic) :
    (ModalHilbertSet L : Set (Form α .modal)) = {φ | ModalHilbertProves L φ} := rfl
@[simp, grind =] theorem mem_modalHilbertSet_iff {α : Type u} (L : ModalLogic)
    (φ : Form α .modal) :
    φ ∈ (ModalHilbertSet L : Set (Form α .modal)) ↔ ModalHilbertProves L φ := Iff.rfl

namespace ModalHilbertProves
variable {α : Type u}
theorem taut (L : ModalLogic) {φ : Form α .modal} (h : φ.IsTautology) :
    ModalHilbertProves L φ := ⟨.taut h⟩
theorem mp {L : ModalLogic} {φ ψ : Form α .modal}
    (h₁ : ModalHilbertProves L (φ.imp ψ)) (h₂ : ModalHilbertProves L φ) :
    ModalHilbertProves L ψ := h₁.elim fun d₁ ↦ h₂.elim fun d₂ ↦ ⟨.mp d₁ d₂⟩
theorem ruleE {L : ModalLogic} {φ ψ : Form α .modal}
    (h : ModalHilbertProves L (φ.iff ψ)) : ModalHilbertProves L (φ.box.iff ψ.box) :=
  h.elim fun d ↦ ⟨.ruleE d⟩
theorem axM {L : ModalLogic} (hL : L.hasM = true) (φ ψ : Form α .modal) :
    ModalHilbertProves L (((φ.and ψ).box).imp (φ.box.and ψ.box)) := ⟨.axM hL φ ψ⟩
theorem axC {L : ModalLogic} (hL : L.hasC = true) (φ ψ : Form α .modal) :
    ModalHilbertProves L ((φ.box.and ψ.box).imp ((φ.and ψ).box)) := ⟨.axC hL φ ψ⟩
theorem axN {L : ModalLogic} (hL : L.hasN = true) :
    ModalHilbertProves L (Form.box (Form.top : Form α .modal)) := ⟨.axN hL⟩
/-- Modal Hilbert provability is closed under simultaneous substitution. -/
theorem subst {β : Type v} {L : ModalLogic} {φ : Form α .modal}
    (h : ModalHilbertProves L φ) (σ : α → Form β .modal) : ModalHilbertProves L (φ.subst σ) :=
  h.elim fun d ↦ ⟨d.subst σ⟩
/-- Monotonicity of modal Hilbert provability along axiom-flag implications. -/
theorem mono {L₁ L₂ : ModalLogic} (hM : L₁.hasM = true → L₂.hasM = true)
    (hC : L₁.hasC = true → L₂.hasC = true) (hN : L₁.hasN = true → L₂.hasN = true)
    {φ : Form α .modal} (h : ModalHilbertProves L₁ φ) : ModalHilbertProves L₂ φ :=
  h.elim fun d ↦ ⟨d.mono hM hC hN⟩
end ModalHilbertProves

/-- Every modal Hilbert system `ModalHilbertSet L` is a logic. -/
theorem isLogic_modalHilbertSet {α : Type u} (L : ModalLogic) :
    IsLogic (ModalHilbertSet L : Set (Form α .modal)) := by
  rw [isLogic_iff]
  exact ⟨fun _ h ↦ ModalHilbertProves.taut L h, fun _ σ h ↦ h.subst σ, fun _ _ h₁ h₂ ↦ h₂.mp h₁⟩

namespace ModalHilbertProves
variable {α : Type u}
private lemma trans_ {L : ModalLogic} {φ ψ χ : Form α .modal}
    (h₁ : ModalHilbertProves L (φ.imp ψ)) (h₂ : ModalHilbertProves L (ψ.imp χ)) :
    ModalHilbertProves L (φ.imp χ) := (isLogic_modalHilbertSet L).imp_trans h₁ h₂

theorem e_subset_en : (ModalHilbertSet .E : Set (Form α .modal)) ⊆ ModalHilbertSet .EN :=
  fun _ h ↦ h.mono (by simp) (by simp) (by simp)
theorem e_subset_m : (ModalHilbertSet .E : Set (Form α .modal)) ⊆ ModalHilbertSet .M :=
  fun _ h ↦ h.mono (by simp) (by simp) (by simp)
theorem m_subset_mn : (ModalHilbertSet .M : Set (Form α .modal)) ⊆ ModalHilbertSet .MN :=
  fun _ h ↦ h.mono (by simp) (by simp) (by simp)
theorem m_subset_mc : (ModalHilbertSet .M : Set (Form α .modal)) ⊆ ModalHilbertSet .MC :=
  fun _ h ↦ h.mono (by simp) (by simp) (by simp)
theorem mc_subset_k : (ModalHilbertSet .MC : Set (Form α .modal)) ⊆ ModalHilbertSet .K :=
  fun _ h ↦ h.mono (by simp) (by simp) (by simp)
theorem e_subset_ec : (ModalHilbertSet .E : Set (Form α .modal)) ⊆ ModalHilbertSet .EC :=
  fun _ h ↦ h.mono (by simp) (by simp) (by simp)
theorem ec_subset_ecn : (ModalHilbertSet .EC : Set (Form α .modal)) ⊆ ModalHilbertSet .ECN :=
  fun _ h ↦ h.mono (by simp) (by simp) (by simp)
/-- One-sided congruence: `L ⊢ φ ↔ ψ` implies `L ⊢ □φ → □ψ`. -/
theorem ruleE_imp {L : ModalLogic} {φ ψ : Form α .modal}
    (h : ModalHilbertProves L (φ.iff ψ)) : ModalHilbertProves L (φ.box.imp ψ.box) :=
  (isLogic_modalHilbertSet L).iff_left (φ := φ.box) (ψ := ψ.box) (ruleE h)
/-- Monotonicity rule: when `L.hasM = true`, `L ⊢ φ → ψ` implies `L ⊢ □φ → □ψ`. -/
theorem ruleM_imp {L : ModalLogic} (hL : L.hasM = true) {φ ψ : Form α .modal}
    (h : ModalHilbertProves L (φ.imp ψ)) : ModalHilbertProves L (φ.box.imp ψ.box) := by
  have hLog := isLogic_modalHilbertSet (α := α) L
  exact trans_ (ruleE_imp (hLog.iff_intro (hLog.imp_and_intro (hLog.imp_refl φ) h)
    (taut L (Form.IsTautology.and_left φ ψ))))
    (trans_ (axM hL φ ψ) (taut L (Form.IsTautology.and_right φ.box ψ.box)))
/-- Necessitation rule: when `L.hasN = true`, `L ⊢ φ` implies `L ⊢ □φ`. -/
theorem axN_of_proves {L : ModalLogic} (hL : L.hasN = true) {φ : Form α .modal}
    (h : ModalHilbertProves L φ) : ModalHilbertProves L φ.box := by
  have hLog := isLogic_modalHilbertSet (α := α) L
  exact (ruleE_imp (hLog.iff_intro (isLogic_imp_of_mem hLog Form.top h) (hLog.imp_top φ))).mp
    (axN hL)
/-- Agglomeration for non-empty conjunctions: when `L.hasC = true` and `l ≠ []`,
`L ⊢ (⋀ (l.map □)) → □(⋀ l)`. -/
theorem conjList_box_imp {L : ModalLogic} (hL : L.hasC = true) {l : List (Form α .modal)}
    (hl : l ≠ []) :
    ModalHilbertProves L ((Form.conjList (l.map Form.box)).imp (Form.conjList l).box) := by
  have hLog := isLogic_modalHilbertSet (α := α) L
  induction l with
  | nil => exact False.elim (hl rfl)
  | cons φ tl ih =>
    cases tl with
    | nil =>
      exact trans_ (taut L (Form.IsTautology.and_left φ.box Form.top))
        (ruleE_imp (isLogic_iff_self_and_top hLog φ))
    | cons ψ tl' =>
      exact trans_ (isLogic_and_imp_and hLog (hLog.imp_refl φ.box) (ih (List.cons_ne_nil ψ tl')))
        (axC hL φ (Form.conjList (ψ :: tl')))
/-- Derived `(MC)` rule for non-empty antecedents: when `L.hasM = true`, `L.hasC = true`, and
`l ≠ []`, `L ⊢ (⋀ l) → ψ` implies `L ⊢ (⋀ (l.map □)) → □ψ`. -/
theorem ruleMC_conjList {L : ModalLogic} (hM : L.hasM = true) (hC : L.hasC = true)
    {l : List (Form α .modal)} (hl : l ≠ []) {ψ : Form α .modal}
    (h : ModalHilbertProves L ((Form.conjList l).imp ψ)) :
    ModalHilbertProves L ((Form.conjList (l.map Form.box)).imp ψ.box) :=
  trans_ (conjList_box_imp hC hl) (ruleM_imp hM h)
end ModalHilbertProves

/-! ### Conditional Hilbert Logics (`figConditionalLogics`) -/

/-- Non-normal conditional logics from Figure `figConditionalLogics`: `CE`, `CEN`, `CM`, `CMN`,
`CMC`, `CK`, `CEC`, `CECN`, `CKID`, `CKCEM`, `CKCEMID`. -/
inductive CondLogic : Type
  | CE | CEN | CM | CMN | CMC | CK | CEC | CECN | CKID | CKCEM | CKCEMID
  deriving DecidableEq, Repr

namespace CondLogic
/-- Whether `L` includes axiom $(\mathrm{CM})$. -/
def hasCM : CondLogic → Bool
  | .CM | .CMN | .CMC | .CK | .CKID | .CKCEM | .CKCEMID => true | _ => false
/-- Whether `L` includes axiom $(\mathrm{CC})$. -/
def hasCC : CondLogic → Bool
  | .CMC | .CK | .CEC | .CECN | .CKID | .CKCEM | .CKCEMID => true | _ => false
/-- Whether `L` includes axiom $(\mathrm{CN})$. -/
def hasCN : CondLogic → Bool
  | .CEN | .CMN | .CK | .CECN | .CKID | .CKCEM | .CKCEMID => true | _ => false
/-- Whether `L` includes axiom $(\mathrm{ID})$. -/
def hasID : CondLogic → Bool | .CKID | .CKCEMID => true | _ => false
/-- Whether `L` includes conditional excluded middle $(\mathrm{CEM})$. -/
def hasCEM : CondLogic → Bool | .CKCEM | .CKCEMID => true | _ => false

lemma hasCM_def (L : CondLogic) : L.hasCM = match L with
  | .CM | .CMN | .CMC | .CK | .CKID | .CKCEM | .CKCEMID => true | _ => false := by cases L <;> rfl
lemma hasCC_def (L : CondLogic) : L.hasCC = match L with
  | .CMC | .CK | .CEC | .CECN | .CKID | .CKCEM | .CKCEMID => true | _ => false := by cases L <;> rfl
lemma hasCN_def (L : CondLogic) : L.hasCN = match L with
  | .CEN | .CMN | .CK | .CECN | .CKID | .CKCEM | .CKCEMID => true | _ => false := by cases L <;> rfl
lemma hasID_def (L : CondLogic) :
    L.hasID = match L with | .CKID | .CKCEMID => true | _ => false := by cases L <;> rfl
lemma hasCEM_def (L : CondLogic) :
    L.hasCEM = match L with | .CKCEM | .CKCEMID => true | _ => false := by cases L <;> rfl

@[simp, grind =] theorem hasCM_eq_true (L : CondLogic) : L.hasCM = true ↔
    L = .CM ∨ L = .CMN ∨ L = .CMC ∨ L = .CK ∨ L = .CKID ∨ L = .CKCEM ∨ L = .CKCEMID := by
  cases L <;> decide
@[simp, grind =] theorem hasCC_eq_true (L : CondLogic) : L.hasCC = true ↔
    L = .CMC ∨ L = .CK ∨ L = .CEC ∨ L = .CECN ∨ L = .CKID ∨ L = .CKCEM ∨ L = .CKCEMID := by
  cases L <;> decide
@[simp, grind =] theorem hasCN_eq_true (L : CondLogic) : L.hasCN = true ↔
    L = .CEN ∨ L = .CMN ∨ L = .CK ∨ L = .CECN ∨ L = .CKID ∨ L = .CKCEM ∨ L = .CKCEMID := by
  cases L <;> decide
@[simp, grind =] theorem hasID_eq_true (L : CondLogic) :
    L.hasID = true ↔ L = .CKID ∨ L = .CKCEMID := by cases L <;> decide
@[simp, grind =] theorem hasCEM_eq_true (L : CondLogic) :
    L.hasCEM = true ↔ L = .CKCEM ∨ L = .CKCEMID := by cases L <;> decide
@[simp, grind =] theorem hasCM_eq_false (L : CondLogic) :
    L.hasCM = false ↔ L = .CE ∨ L = .CEN ∨ L = .CEC ∨ L = .CECN := by cases L <;> decide
@[simp, grind =] theorem hasCC_eq_false (L : CondLogic) :
    L.hasCC = false ↔ L = .CE ∨ L = .CEN ∨ L = .CM ∨ L = .CMN := by cases L <;> decide
@[simp, grind =] theorem hasCN_eq_false (L : CondLogic) :
    L.hasCN = false ↔ L = .CE ∨ L = .CM ∨ L = .CMC ∨ L = .CEC := by cases L <;> decide
@[simp, grind =] theorem hasID_eq_false (L : CondLogic) : L.hasID = false ↔ L = .CE ∨ L = .CEN ∨
    L = .CM ∨ L = .CMN ∨ L = .CMC ∨ L = .CK ∨ L = .CEC ∨ L = .CECN ∨ L = .CKCEM := by
  cases L <;> decide
@[simp, grind =] theorem hasCEM_eq_false (L : CondLogic) : L.hasCEM = false ↔ L = .CE ∨ L = .CEN ∨
    L = .CM ∨ L = .CMN ∨ L = .CMC ∨ L = .CK ∨ L = .CEC ∨ L = .CECN ∨ L = .CKID := by
  cases L <;> decide
end CondLogic

/-- Hilbert-style derivations for a non-normal conditional logic `L : CondLogic`. -/
inductive CondHilbertDeriv {α : Type u} (L : CondLogic) : Form α .conditional → Type u
  /-- Classical propositional tautology. -/
  | taut {φ : Form α .conditional} (h : φ.IsTautology) : CondHilbertDeriv L φ
  /-- Modus ponens: from `φ → ψ` and `φ`, infer `ψ`. -/
  | mp {φ ψ : Form α .conditional} :
      CondHilbertDeriv L (φ.imp ψ) → CondHilbertDeriv L φ → CondHilbertDeriv L ψ
  /-- Congruence rule $(CE)$: from `φ₀ ↔ φ₁` and `ψ₀ ↔ ψ₁`, infer `(φ₀ ▷ ψ₀) → (φ₁ ▷ ψ₁)`. -/
  | ruleCE {φ₀ φ₁ ψ₀ ψ₁ : Form α .conditional} :
      CondHilbertDeriv L (φ₀.iff φ₁) → CondHilbertDeriv L (ψ₀.iff ψ₁) →
        CondHilbertDeriv L ((φ₀.cond ψ₀).imp (φ₁.cond ψ₁))
  /-- Axiom $(CM)$: `(φ ▷ (ψ ∧ θ)) → ((φ ▷ ψ) ∧ (φ ▷ θ))`, when `L.hasCM = true`. -/
  | axCM (hL : L.hasCM = true) (φ ψ θ : Form α .conditional) :
      CondHilbertDeriv L ((φ.cond (ψ.and θ)).imp ((φ.cond ψ).and (φ.cond θ)))
  /-- Axiom $(CC)$: `((φ ▷ ψ) ∧ (φ ▷ θ)) → (φ ▷ (ψ ∧ θ))`, when `L.hasCC = true`. -/
  | axCC (hL : L.hasCC = true) (φ ψ θ : Form α .conditional) :
      CondHilbertDeriv L (((φ.cond ψ).and (φ.cond θ)).imp (φ.cond (ψ.and θ)))
  /-- Axiom $(CN)$: `φ ▷ ⊤`, when `L.hasCN = true`. -/
  | axCN (hL : L.hasCN = true) (φ : Form α .conditional) : CondHilbertDeriv L (φ.cond Form.top)
  /-- Axiom $(CEM)$: `(φ ▷ ψ) ∨ (φ ▷ ¬ψ)`, when `L.hasCEM = true`. -/
  | axCEM (hL : L.hasCEM = true) (φ ψ : Form α .conditional) :
      CondHilbertDeriv L ((φ.cond ψ).or (φ.cond ψ.neg))
  /-- Axiom $(ID)$: `φ ▷ φ`, when `L.hasID = true`. -/
  | axID (hL : L.hasID = true) (φ : Form α .conditional) : CondHilbertDeriv L (φ.cond φ)

namespace CondHilbertDeriv
/-- Simultaneous substitution preserves conditional Hilbert derivations. -/
def subst {α : Type u} {β : Type v} {L : CondLogic} {φ : Form α .conditional}
    (d : CondHilbertDeriv L φ) (σ : α → Form β .conditional) :
    CondHilbertDeriv L (φ.subst σ) :=
  match d with
  | .taut h => .taut (h.subst σ) | .mp d₁ d₂ => .mp (d₁.subst σ) (d₂.subst σ)
  | .ruleCE d₁ d₂ => .ruleCE (d₁.subst σ) (d₂.subst σ)
  | .axCM hL ψ χ θ => .axCM hL (ψ.subst σ) (χ.subst σ) (θ.subst σ)
  | .axCC hL ψ χ θ => .axCC hL (ψ.subst σ) (χ.subst σ) (θ.subst σ)
  | .axCN hL ψ => .axCN hL (ψ.subst σ)
  | .axCEM hL ψ χ => .axCEM hL (ψ.subst σ) (χ.subst σ) | .axID hL ψ => .axID hL (ψ.subst σ)

/-- Monotonicity of conditional Hilbert derivations along axiom-flag implications. -/
def mono {α : Type u} {L₁ L₂ : CondLogic} (hCM : L₁.hasCM = true → L₂.hasCM = true)
    (hCC : L₁.hasCC = true → L₂.hasCC = true) (hCN : L₁.hasCN = true → L₂.hasCN = true)
    (hID : L₁.hasID = true → L₂.hasID = true) (hCEM : L₁.hasCEM = true → L₂.hasCEM = true)
    {φ : Form α .conditional} (d : CondHilbertDeriv L₁ φ) : CondHilbertDeriv L₂ φ :=
  match d with
  | .taut h => .taut h
  | .mp d₁ d₂ => .mp (d₁.mono hCM hCC hCN hID hCEM) (d₂.mono hCM hCC hCN hID hCEM)
  | .ruleCE d₁ d₂ => .ruleCE (d₁.mono hCM hCC hCN hID hCEM) (d₂.mono hCM hCC hCN hID hCEM)
  | .axCM hL ψ χ θ => .axCM (hCM hL) ψ χ θ | .axCC hL ψ χ θ => .axCC (hCC hL) ψ χ θ
  | .axCN hL ψ => .axCN (hCN hL) ψ | .axCEM hL ψ χ => .axCEM (hCEM hL) ψ χ
  | .axID hL ψ => .axID (hID hL) ψ
end CondHilbertDeriv

/-- Provability `L ⊢ φ` in the conditional Hilbert system `L`. -/
def CondHilbertProves {α : Type u} (L : CondLogic) (φ : Form α .conditional) : Prop :=
  Nonempty (CondHilbertDeriv L φ)
/-- Set of formulas provable in the conditional Hilbert system `L`. -/
def CondHilbertSet {α : Type u} (L : CondLogic) : Set (Form α .conditional) :=
  {φ | CondHilbertProves L φ}
lemma condHilbertProves_def {α : Type u} (L : CondLogic) (φ : Form α .conditional) :
    CondHilbertProves L φ = Nonempty (CondHilbertDeriv L φ) := rfl
theorem condHilbertProves_iff {α : Type u} (L : CondLogic) (φ : Form α .conditional) :
    CondHilbertProves L φ ↔ Nonempty (CondHilbertDeriv L φ) := Iff.rfl
lemma condHilbertSet_def {α : Type u} (L : CondLogic) :
    (CondHilbertSet L : Set (Form α .conditional)) = {φ | CondHilbertProves L φ} := rfl
@[simp, grind =] theorem mem_condHilbertSet_iff {α : Type u} (L : CondLogic)
    (φ : Form α .conditional) :
    φ ∈ (CondHilbertSet L : Set (Form α .conditional)) ↔ CondHilbertProves L φ := Iff.rfl

namespace CondHilbertProves
variable {α : Type u}
theorem taut (L : CondLogic) {φ : Form α .conditional} (h : φ.IsTautology) :
    CondHilbertProves L φ := ⟨.taut h⟩
theorem mp {L : CondLogic} {φ ψ : Form α .conditional}
    (h₁ : CondHilbertProves L (φ.imp ψ)) (h₂ : CondHilbertProves L φ) :
    CondHilbertProves L ψ := h₁.elim fun d₁ ↦ h₂.elim fun d₂ ↦ ⟨.mp d₁ d₂⟩
theorem ruleCE {L : CondLogic} {φ₀ φ₁ ψ₀ ψ₁ : Form α .conditional}
    (hφ : CondHilbertProves L (φ₀.iff φ₁)) (hψ : CondHilbertProves L (ψ₀.iff ψ₁)) :
    CondHilbertProves L ((φ₀.cond ψ₀).imp (φ₁.cond ψ₁)) :=
  hφ.elim fun d₁ ↦ hψ.elim fun d₂ ↦ ⟨.ruleCE d₁ d₂⟩
theorem axCM {L : CondLogic} (hL : L.hasCM = true) (φ ψ θ : Form α .conditional) :
    CondHilbertProves L ((φ.cond (ψ.and θ)).imp ((φ.cond ψ).and (φ.cond θ))) := ⟨.axCM hL φ ψ θ⟩
theorem axCC {L : CondLogic} (hL : L.hasCC = true) (φ ψ θ : Form α .conditional) :
    CondHilbertProves L (((φ.cond ψ).and (φ.cond θ)).imp (φ.cond (ψ.and θ))) := ⟨.axCC hL φ ψ θ⟩
theorem axCN {L : CondLogic} (hL : L.hasCN = true) (φ : Form α .conditional) :
    CondHilbertProves L (φ.cond Form.top) := ⟨.axCN hL φ⟩
theorem axCEM {L : CondLogic} (hL : L.hasCEM = true) (φ ψ : Form α .conditional) :
    CondHilbertProves L ((φ.cond ψ).or (φ.cond ψ.neg)) := ⟨.axCEM hL φ ψ⟩
theorem axID {L : CondLogic} (hL : L.hasID = true) (φ : Form α .conditional) :
    CondHilbertProves L (φ.cond φ) := ⟨.axID hL φ⟩
/-- Conditional Hilbert provability is closed under simultaneous substitution. -/
theorem subst {β : Type v} {L : CondLogic} {φ : Form α .conditional}
    (h : CondHilbertProves L φ) (σ : α → Form β .conditional) :
    CondHilbertProves L (φ.subst σ) := h.elim fun d ↦ ⟨d.subst σ⟩
/-- Monotonicity of conditional Hilbert provability along axiom-flag implications. -/
theorem mono {L₁ L₂ : CondLogic} (hCM : L₁.hasCM = true → L₂.hasCM = true)
    (hCC : L₁.hasCC = true → L₂.hasCC = true) (hCN : L₁.hasCN = true → L₂.hasCN = true)
    (hID : L₁.hasID = true → L₂.hasID = true) (hCEM : L₁.hasCEM = true → L₂.hasCEM = true)
    {φ : Form α .conditional} (h : CondHilbertProves L₁ φ) : CondHilbertProves L₂ φ :=
  h.elim fun d ↦ ⟨d.mono hCM hCC hCN hID hCEM⟩
end CondHilbertProves

/-- Every conditional Hilbert system `CondHilbertSet L` is a logic. -/
theorem isLogic_condHilbertSet {α : Type u} (L : CondLogic) :
    IsLogic (CondHilbertSet L : Set (Form α .conditional)) := by
  rw [isLogic_iff]
  exact ⟨fun _ h ↦ CondHilbertProves.taut L h, fun _ σ h ↦ h.subst σ, fun _ _ h₁ h₂ ↦ h₂.mp h₁⟩

namespace CondHilbertProves
variable {α : Type u}
private lemma trans_ {L : CondLogic} {φ ψ χ : Form α .conditional}
    (h₁ : CondHilbertProves L (φ.imp ψ)) (h₂ : CondHilbertProves L (ψ.imp χ)) :
    CondHilbertProves L (φ.imp χ) := (isLogic_condHilbertSet L).imp_trans h₁ h₂
private lemma imp_and_ {L : CondLogic} {χ φ ψ : Form α .conditional}
    (h₁ : CondHilbertProves L (χ.imp φ)) (h₂ : CondHilbertProves L (χ.imp ψ)) :
    CondHilbertProves L (χ.imp (φ.and ψ)) := (isLogic_condHilbertSet L).imp_and_intro h₁ h₂
private lemma imp_of_ {L : CondLogic} (χ : Form α .conditional) {φ : Form α .conditional}
    (h : CondHilbertProves L φ) : CondHilbertProves L (χ.imp φ) :=
  isLogic_imp_of_mem (isLogic_condHilbertSet L) χ h

/-- `CKCEM` is contained in `CKCEMID` (for Theorem `\ref{NegConditional}`). -/
theorem ckcem_subset_ckcemid :
    (CondHilbertSet .CKCEM : Set (Form α .conditional)) ⊆ CondHilbertSet .CKCEMID :=
  fun _ h ↦ h.mono (by simp) (by simp) (by simp) (by simp) (by simp)

/-- Derived `(CM)` rule: when `L.hasCM = true`, `L ⊢ φ₀ ↔ φ₁` and `L ⊢ ψ₁ → ψ₀` imply
`L ⊢ (φ₁ ▷ ψ₁) → (φ₀ ▷ ψ₀)`. -/
theorem ruleCM_imp {L : CondLogic} (hL : L.hasCM = true) {φ₀ φ₁ ψ₀ ψ₁ : Form α .conditional}
    (hφ : CondHilbertProves L (φ₀.iff φ₁)) (hψ : CondHilbertProves L (ψ₁.imp ψ₀)) :
    CondHilbertProves L ((φ₁.cond ψ₁).imp (φ₀.cond ψ₀)) := by
  have hLog := isLogic_condHilbertSet (α := α) L
  exact trans_ (ruleCE (isLogic_iff_symm hLog hφ)
    (hLog.iff_intro (imp_and_ hψ (hLog.imp_refl ψ₁)) (taut L (Form.IsTautology.and_right ψ₀ ψ₁))))
    (trans_ (axCM hL φ₀ ψ₀ ψ₁) (taut L (Form.IsTautology.and_left (φ₀.cond ψ₀) (φ₀.cond ψ₁))))

/-- Conditional agglomeration for non-empty conjunctions: when `L.hasCC = true` and `l ≠ []`,
`L ⊢ (⋀ (l.map (φ₀ ▷ ·))) → (φ₀ ▷ ⋀ l)`. -/
theorem cond_and_conjList_of_ne_nil {L : CondLogic} (hCC : L.hasCC = true)
    (φ₀ : Form α .conditional) {l : List (Form α .conditional)} (hl : l ≠ []) :
    CondHilbertProves L
      ((Form.conjList (l.map fun ψ ↦ φ₀.cond ψ)).imp (φ₀.cond (Form.conjList l))) := by
  have hLog := isLogic_condHilbertSet (α := α) L
  induction l with
  | nil => exact False.elim (hl rfl)
  | cons ψ tl ih =>
    cases tl with
    | nil =>
      exact trans_ (taut L (Form.IsTautology.and_left (φ₀.cond ψ) Form.top))
        (ruleCE (isLogic_iff_refl hLog φ₀) (isLogic_iff_self_and_top hLog ψ))
    | cons χ tl' =>
      exact trans_
        (isLogic_and_imp_and hLog (hLog.imp_refl (φ₀.cond ψ)) (ih (List.cons_ne_nil χ tl')))
        (axCC hCC φ₀ ψ (Form.conjList (χ :: tl')))

/-- Conditional agglomeration for arbitrary lists: when `L.hasCC = true` and `L.hasCN = true`,
`L ⊢ (⋀ (l.map (φ₀ ▷ ·))) → (φ₀ ▷ ⋀ l)`. -/
theorem cond_and_conjList {L : CondLogic} (hCC : L.hasCC = true) (hCN : L.hasCN = true)
    (φ₀ : Form α .conditional) (l : List (Form α .conditional)) :
    CondHilbertProves L
      ((Form.conjList (l.map fun ψ ↦ φ₀.cond ψ)).imp (φ₀.cond (Form.conjList l))) :=
  match l with
  | [] => imp_of_ Form.top (axCN hCN φ₀)
  | ψ :: tl => cond_and_conjList_of_ne_nil hCC φ₀ (List.cons_ne_nil ψ tl)

private lemma conjList_cond_align {L : CondLogic}
    {l : List (Form α .conditional × Form α .conditional)} {φ₀ : Form α .conditional}
    (hφ : ∀ p ∈ l, CondHilbertProves L (φ₀.iff p.1)) :
    CondHilbertProves L ((Form.conjList (l.map fun p ↦ p.1.cond p.2)).imp
      (Form.conjList ((l.map Prod.snd).map fun ψ ↦ φ₀.cond ψ))) := by
  have hLog := isLogic_condHilbertSet (α := α) L
  rw [List.map_map]
  exact isLogic_conjList_map_imp hLog fun p hp ↦
    ruleCE (isLogic_iff_symm hLog (hφ p hp)) (isLogic_iff_refl hLog p.2)

/-- Derived `(CMC)` rule for non-empty antecedents. -/
theorem ruleCMC_conjList {L : CondLogic} (hCM : L.hasCM = true) (hCC : L.hasCC = true)
    {l : List (Form α .conditional × Form α .conditional)} (hl : l ≠ [])
    {φ₀ ψ₀ : Form α .conditional} (hφ : ∀ p ∈ l, CondHilbertProves L (φ₀.iff p.1))
    (hψ : CondHilbertProves L ((Form.conjList (l.map Prod.snd)).imp ψ₀)) :
    CondHilbertProves L ((Form.conjList (l.map fun p ↦ p.1.cond p.2)).imp (φ₀.cond ψ₀)) :=
  trans_ (conjList_cond_align hφ)
    (trans_ (cond_and_conjList_of_ne_nil hCC φ₀ fun hm ↦ hl (List.map_eq_nil_iff.mp hm))
      (ruleCM_imp hCM (isLogic_iff_refl (isLogic_condHilbertSet L) φ₀) hψ))

/-- Derived `(CKID)` rule for arbitrary (possibly empty) antecedents. -/
theorem ruleCKID_conjList {L : CondLogic} (hCM : L.hasCM = true) (hCC : L.hasCC = true)
    (hCN : L.hasCN = true) (hID : L.hasID = true)
    {l : List (Form α .conditional × Form α .conditional)} {φ₀ ψ₀ : Form α .conditional}
    (hφ : ∀ p ∈ l, CondHilbertProves L (φ₀.iff p.1))
    (hψ : CondHilbertProves L ((φ₀.and (Form.conjList (l.map Prod.snd))).imp ψ₀)) :
    CondHilbertProves L ((Form.conjList (l.map fun p ↦ p.1.cond p.2)).imp (φ₀.cond ψ₀)) :=
  trans_ (imp_and_ (imp_of_ _ (axID hID φ₀))
      (trans_ (conjList_cond_align hφ) (cond_and_conjList hCC hCN φ₀ (l.map Prod.snd))))
    (trans_ (axCC hCC φ₀ φ₀ (Form.conjList (l.map Prod.snd)))
      (ruleCM_imp hCM (isLogic_iff_refl (isLogic_condHilbertSet L) φ₀) hψ))

private lemma ckc_right_neg_cond {L : CondLogic} (hCC : L.hasCC = true) (hCN : L.hasCN = true)
    (hCEM : L.hasCEM = true) {lJ : List (Form α .conditional × Form α .conditional)}
    {φ₀ : Form α .conditional} (hφ : ∀ p ∈ lJ, CondHilbertProves L (φ₀.iff p.1)) :
    CondHilbertProves L ((Form.disjList (lJ.map fun p ↦ p.1.cond p.2)).neg.imp
      (φ₀.cond (Form.conjList ((lJ.map Prod.snd).map Form.neg)))) := by
  have hLog := isLogic_condHilbertSet (α := α) L
  let D := Form.disjList (lJ.map fun p ↦ p.1.cond p.2)
  refine trans_ (hLog.imp_conjList fun χ hχ ↦ ?_)
    (cond_and_conjList hCC hCN φ₀ ((lJ.map Prod.snd).map Form.neg))
  rw [List.mem_map] at hχ; obtain ⟨ξ, hξ, rfl⟩ := hχ
  rw [List.mem_map] at hξ; obtain ⟨ψ, hψ, rfl⟩ := hξ
  rw [List.mem_map] at hψ; obtain ⟨p, hp, rfl⟩ := hψ
  have hneg : CondHilbertProves L (((φ₀.cond p.2).or (φ₀.cond p.2.neg)).imp
      (((φ₀.cond p.2).imp D).imp (D.neg.imp (φ₀.cond p.2.neg)))) := taut L fun vA vN ↦ by
    simp only [Form.evalProp_imp, Form.evalProp_or, Form.evalProp_neg]
    cases (φ₀.cond p.2).evalProp vA vN <;> cases (φ₀.cond p.2.neg).evalProp vA vN <;>
      cases D.evalProp vA vN <;> rfl
  exact (hneg.mp (axCEM hCEM φ₀ p.2)).mp (trans_ (ruleCE (hφ p hp) (isLogic_iff_refl hLog p.2))
    (hLog.disjList_of_mem (List.mem_map_of_mem (f := fun q ↦ q.1.cond q.2) hp)))

/-- Derived `(CKCEM)` rule for arbitrary (possibly empty) lists `lI`, `lJ`. -/
theorem ruleCKCEM_list {L : CondLogic} (hCM : L.hasCM = true) (hCC : L.hasCC = true)
    (hCN : L.hasCN = true) (hCEM : L.hasCEM = true)
    {lI lJ : List (Form α .conditional × Form α .conditional)} {φ₀ ψ₀ : Form α .conditional}
    (hφ : ∀ p ∈ lI ++ lJ, CondHilbertProves L (φ₀.iff p.1))
    (hψ : CondHilbertProves L
      ((Form.conjList (lI.map Prod.snd)).imp (ψ₀.or (Form.disjList (lJ.map Prod.snd))))) :
    CondHilbertProves L ((Form.conjList (lI.map fun p ↦ p.1.cond p.2)).imp
      ((φ₀.cond ψ₀).or (Form.disjList (lJ.map fun p ↦ p.1.cond p.2)))) := by
  have hLog := isLogic_condHilbertSet (α := α) L
  let C := Form.conjList (lI.map fun p ↦ p.1.cond p.2)
  let D := Form.disjList (lJ.map fun p ↦ p.1.cond p.2)
  let A := Form.conjList (lI.map Prod.snd); let B := Form.disjList (lJ.map Prod.snd)
  let N := Form.conjList ((lJ.map Prod.snd).map Form.neg)
  have hcomb : CondHilbertProves L ((C.and D.neg).imp (φ₀.cond (A.and N))) :=
    trans_ (isLogic_and_imp_and hLog
      (trans_ (conjList_cond_align fun p hp ↦ hφ p (List.mem_append_left lJ hp))
        (cond_and_conjList hCC hCN φ₀ (lI.map Prod.snd)))
      (ckc_right_neg_cond hCC hCN hCEM fun p hp ↦ hφ p (List.mem_append_right lI hp)))
      (axCC hCC φ₀ A N)
  have ht : CondHilbertProves L
      ((A.imp (ψ₀.or B)).imp ((N.imp B.neg).imp ((A.and N).imp ψ₀))) := taut L fun vA vN ↦ by
    simp only [Form.evalProp_imp, Form.evalProp_and, Form.evalProp_or, Form.evalProp_neg]
    cases A.evalProp vA vN <;> cases ψ₀.evalProp vA vN <;> cases B.evalProp vA vN <;>
      cases N.evalProp vA vN <;> rfl
  have hfin : CondHilbertProves L
      (((C.and D.neg).imp (φ₀.cond ψ₀)).imp (C.imp ((φ₀.cond ψ₀).or D))) := taut L fun vA vN ↦ by
    simp only [Form.evalProp_imp, Form.evalProp_and, Form.evalProp_neg, Form.evalProp_or]
    cases C.evalProp vA vN <;> cases D.evalProp vA vN <;>
      cases (φ₀.cond ψ₀).evalProp vA vN <;> rfl
  exact hfin.mp (trans_ hcomb (ruleCM_imp hCM (isLogic_iff_refl hLog φ₀)
    ((ht.mp hψ).mp (taut L (isTautology_conjList_neg_imp_neg_disjList (lJ.map Prod.snd))))))

/-- Derived `(CKCEMID)` rule for arbitrary (possibly empty) lists `lI`, `lJ`. -/
theorem ruleCKCEMID_list {L : CondLogic} (hCM : L.hasCM = true) (hCC : L.hasCC = true)
    (hCN : L.hasCN = true) (hCEM : L.hasCEM = true) (hID : L.hasID = true)
    {lI lJ : List (Form α .conditional × Form α .conditional)} {φ₀ ψ₀ : Form α .conditional}
    (hφ : ∀ p ∈ lI ++ lJ, CondHilbertProves L (φ₀.iff p.1))
    (hψ : CondHilbertProves L ((φ₀.and (Form.conjList (lI.map Prod.snd))).imp
      (ψ₀.or (Form.disjList (lJ.map Prod.snd))))) :
    CondHilbertProves L ((Form.conjList (lI.map fun p ↦ p.1.cond p.2)).imp
      ((φ₀.cond ψ₀).or (Form.disjList (lJ.map fun p ↦ p.1.cond p.2)))) := by
  have hLog := isLogic_condHilbertSet (α := α) L
  have hφ' : ∀ p ∈ ((φ₀, φ₀) :: lI) ++ lJ, CondHilbertProves L (φ₀.iff p.1) := fun p hp ↦
    (List.mem_cons.mp (List.cons_append ▸ hp)).elim
      (fun h ↦ by subst h; exact isLogic_iff_refl hLog φ₀) (fun h ↦ hφ p h)
  have hck := ruleCKCEM_list hCM hCC hCN hCEM hφ' hψ
  simp only [List.map_cons, Form.conjList_cons] at hck
  exact trans_ (imp_and_ (imp_of_ _ (axID hID φ₀)) (hLog.imp_refl _)) hck
end CondHilbertProves

/-! ### Translations Between Modal and Conditional Logics (Section 5) -/

namespace Form
section Translations
variable {α : Type u}

/-- Translation $t : \mathcal{L}_\Box \to \mathcal{L}_\triangleright$ sending $\Box\varphi$ to
$\top \triangleright \varphi^t$ (Section 5). -/
def transT : Form α .modal → Form α .conditional
  | .atom a => .atom a | .bot => .bot
  | .and φ ψ => .and φ.transT ψ.transT | .or φ ψ => .or φ.transT ψ.transT
  | .imp φ ψ => .imp φ.transT ψ.transT | .box φ => .cond .top φ.transT
lemma transT_def (φ : Form α .modal) : φ.transT = match φ with
    | .atom a => .atom a | .bot => .bot
    | .and ψ χ => .and ψ.transT χ.transT | .or ψ χ => .or ψ.transT χ.transT
    | .imp ψ χ => .imp ψ.transT χ.transT | .box ψ => .cond .top ψ.transT := by
  induction φ using Form.modalRec <;> simp only [transT]
theorem transT_atom (a : α) : (.atom a : Form α .modal).transT = .atom a := transT.eq_1 a
theorem transT_bot : (.bot : Form α .modal).transT = .bot := transT.eq_2
theorem transT_and (φ ψ : Form α .modal) :
    (φ.and ψ).transT = φ.transT.and ψ.transT := transT.eq_3 φ ψ
theorem transT_or (φ ψ : Form α .modal) :
    (φ.or ψ).transT = φ.transT.or ψ.transT := transT.eq_4 φ ψ
theorem transT_imp (φ ψ : Form α .modal) :
    (φ.imp ψ).transT = φ.transT.imp ψ.transT := transT.eq_5 φ ψ
theorem transT_box (φ : Form α .modal) : φ.box.transT = .cond .top φ.transT := transT.eq_6 φ
attribute [simp, grind =] transT_atom transT_bot transT_and transT_or transT_imp transT_box
theorem transT_top : (top : Form α .modal).transT = top := by simp [top_def]
theorem transT_neg (φ : Form α .modal) : φ.neg.transT = φ.transT.neg := by simp [neg_def]
theorem transT_iff (φ ψ : Form α .modal) :
    (φ.iff ψ).transT = φ.transT.iff ψ.transT := by simp [iff_def]
theorem transT_conjList (l : List (Form α .modal)) :
    (conjList l).transT = conjList (l.map transT) := by
  induction l with | nil => simp [transT_top] | cons φ tl ih => simp [ih]
theorem transT_disjList (l : List (Form α .modal)) :
    (disjList l).transT = disjList (l.map transT) := by
  induction l with | nil => simp | cons φ tl ih => simp [ih]
attribute [simp, grind =] transT_top transT_neg transT_iff transT_conjList transT_disjList
/-- Translation $s : \mathcal{L}_\triangleright \to \mathcal{L}_\Box$ sending
$\theta \triangleright \psi$ to $\Box\psi^s$ (Section 5). -/
def transS : Form α .conditional → Form α .modal
  | .atom a => .atom a | .bot => .bot
  | .and φ ψ => .and φ.transS ψ.transS | .or φ ψ => .or φ.transS ψ.transS
  | .imp φ ψ => .imp φ.transS ψ.transS | .cond _ ψ => .box ψ.transS
lemma transS_def (ψ : Form α .conditional) : ψ.transS = match ψ with
    | .atom a => .atom a | .bot => .bot
    | .and φ χ => .and φ.transS χ.transS | .or φ χ => .or φ.transS χ.transS
    | .imp φ χ => .imp φ.transS χ.transS | .cond _ χ => .box χ.transS := by
  induction ψ using Form.condRec <;> simp only [transS]
theorem transS_atom (a : α) : (.atom a : Form α .conditional).transS = .atom a := transS.eq_1 a
theorem transS_bot : (.bot : Form α .conditional).transS = .bot := transS.eq_2
theorem transS_and (φ ψ : Form α .conditional) :
    (φ.and ψ).transS = φ.transS.and ψ.transS := transS.eq_3 φ ψ
theorem transS_or (φ ψ : Form α .conditional) :
    (φ.or ψ).transS = φ.transS.or ψ.transS := transS.eq_4 φ ψ
theorem transS_imp (φ ψ : Form α .conditional) :
    (φ.imp ψ).transS = φ.transS.imp ψ.transS := transS.eq_5 φ ψ
theorem transS_cond (φ ψ : Form α .conditional) :
    (φ.cond ψ).transS = ψ.transS.box := transS.eq_6 φ ψ
attribute [simp, grind =] transS_atom transS_bot transS_and transS_or transS_imp transS_cond
theorem transS_top : (top : Form α .conditional).transS = top := by simp [top_def]
theorem transS_neg (φ : Form α .conditional) : φ.neg.transS = φ.transS.neg := by simp [neg_def]
theorem transS_iff (φ ψ : Form α .conditional) :
    (φ.iff ψ).transS = φ.transS.iff ψ.transS := by simp [iff_def]
theorem transS_conjList (l : List (Form α .conditional)) :
    (conjList l).transS = conjList (l.map transS) := by
  induction l with | nil => simp [transS_top] | cons φ tl ih => simp [ih]
theorem transS_disjList (l : List (Form α .conditional)) :
    (disjList l).transS = disjList (l.map transS) := by
  induction l with | nil => simp | cons φ tl ih => simp [ih]
attribute [simp, grind =] transS_top transS_neg transS_iff transS_conjList transS_disjList
/-- Applying `transS` after `transT` recovers the original modal formula:
$(\varphi^t)^s = \varphi$. -/
@[simp, grind =] theorem transS_transT (φ : Form α .modal) : φ.transT.transS = φ := by
  induction φ using Form.modalRec with
  | atom _ | bot => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box _ ih => simp [ih]
/-- The translation `transT` preserves polarity-indexed variable sets:
$V^\circ(\varphi^t) = V^\circ(\varphi)$. -/
@[simp, grind =] theorem polVars_transT (pol : Polarity) (φ : Form α .modal) :
    φ.transT.polVars pol = φ.polVars pol := by
  induction φ using Form.modalRec generalizing pol with
  | atom _ | bot => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box _ ih =>
    ext a; simp only [transT_box, polVars_cond, polVars_top, polVars_box, ih]
    exact ⟨fun h ↦ h.elim False.elim id, Or.inr⟩
/-- The translation `transT` preserves variable sets: $V(\varphi^t) = V(\varphi)$. -/
@[simp, grind =] theorem vars_transT (φ : Form α .modal) : φ.transT.vars = φ.vars := by
  simp only [vars_def, posVars_def, negVars_def, polVars_transT]

/-- Variables of `ψ.transS` are contained in those of `ψ`: $V(\psi^s) \subseteq V(\psi)$. -/
theorem vars_transS_subset (ψ : Form α .conditional) : ψ.transS.vars ⊆ ψ.vars := by
  induction ψ using Form.condRec with
  | atom _ | bot => intro a ha; simpa using ha
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    intro a ha; simp only [transS_and, transS_or, transS_imp, vars_and, vars_or, vars_imp] at ha ⊢
    exact ha.elim (fun h ↦ Or.inl (ih₁ h)) (fun h ↦ Or.inr (ih₂ h))
  | cond _ _ _ ih₂ =>
    intro a ha; simp only [transS_cond, vars_box, vars_cond] at ha ⊢; exact Or.inr (ih₂ ha)
private theorem evalProp_transT (wAtom : α → Bool) (wNonProp : Form α .conditional → Bool)
    (φ : Form α .modal) :
    φ.transT.evalProp wAtom wNonProp = φ.evalProp wAtom (fun χ ↦ wNonProp χ.transT) := by
  induction φ using Form.modalRec with
  | atom _ | bot | box _ => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
private theorem evalProp_transS (vAtom : α → Bool) (vNonProp : Form α .modal → Bool)
    (ψ : Form α .conditional) :
    ψ.transS.evalProp vAtom vNonProp = ψ.evalProp vAtom (fun χ ↦ vNonProp χ.transS) := by
  induction ψ using Form.condRec with
  | atom _ | bot | cond _ _ => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
/-- The translation `transT` preserves classical tautologies. -/
theorem IsTautology.transT {φ : Form α .modal} (h : φ.IsTautology) :
    φ.transT.IsTautology := fun wAtom wNonProp ↦ by rw [evalProp_transT]; exact h _ _
/-- The translation `transS` preserves classical tautologies. -/
theorem IsTautology.transS {ψ : Form α .conditional} (h : ψ.IsTautology) :
    ψ.transS.IsTautology := fun vAtom vNonProp ↦ by rw [evalProp_transS]; exact h _ _
end Translations
end Form

section
variable {α : Type u}
private lemma modalHilbertDeriv_transT {L : ModalLogic} {C : CondLogic}
    (hM : L.hasM = true → C.hasCM = true) (hC : L.hasC = true → C.hasCC = true)
    (hN : L.hasN = true → C.hasCN = true)
    {φ : Form α .modal} (d : ModalHilbertDeriv L φ) : CondHilbertProves C φ.transT := by
  induction d with
  | taut h => exact CondHilbertProves.taut C h.transT
  | mp _ _ ih₁ ih₂ => rw [Form.transT_imp] at ih₁; exact ih₁.mp ih₂
  | @ruleE ψ χ _ ih =>
    rw [Form.transT_iff, Form.transT_box, Form.transT_box]; rw [Form.transT_iff] at ih
    have hLog := isLogic_condHilbertSet (α := α) C; have htop := isLogic_iff_refl hLog Form.top
    exact hLog.iff_intro (CondHilbertProves.ruleCE htop ih)
      (CondHilbertProves.ruleCE htop (isLogic_iff_symm hLog ih))
  | axM hL ψ χ => simpa only [Form.transT_imp, Form.transT_box, Form.transT_and] using
      CondHilbertProves.axCM (hM hL) Form.top ψ.transT χ.transT
  | axC hL ψ χ => simpa only [Form.transT_imp, Form.transT_and, Form.transT_box] using
      CondHilbertProves.axCC (hC hL) Form.top ψ.transT χ.transT
  | axN hL => simpa only [Form.transT_box, Form.transT_top] using
      CondHilbertProves.axCN (hN hL) Form.top
private lemma condHilbertDeriv_transS {C : CondLogic} {L : ModalLogic}
    (hCM : C.hasCM = true → L.hasM = true) (hCC : C.hasCC = true → L.hasC = true)
    (hCN : C.hasCN = true → L.hasN = true) (hID : C.hasID = false) (hCEM : C.hasCEM = false)
    {ψ : Form α .conditional} (d : CondHilbertDeriv C ψ) : ModalHilbertProves L ψ.transS := by
  induction d with
  | taut h => exact ModalHilbertProves.taut L h.transS
  | mp _ _ ih₁ ih₂ => rw [Form.transS_imp] at ih₁; exact ih₁.mp ih₂
  | ruleCE _ _ _ ihψ =>
    rw [Form.transS_iff] at ihψ
    simpa only [Form.transS_imp, Form.transS_cond] using ModalHilbertProves.ruleE_imp ihψ
  | axCM hC _ ψ θ => simpa only [Form.transS_imp, Form.transS_cond, Form.transS_and] using
      ModalHilbertProves.axM (hCM hC) ψ.transS θ.transS
  | axCC hC _ ψ θ => simpa only [Form.transS_imp, Form.transS_and, Form.transS_cond] using
      ModalHilbertProves.axC (hCC hC) ψ.transS θ.transS
  | axCN hC _ => simpa only [Form.transS_cond, Form.transS_top] using
      ModalHilbertProves.axN (hCN hC)
  | axCEM hC => simp [hCEM] at hC | axID hC => simp [hID] at hC
/-- Part (i) of Theorem `\ref{Translations}` for `EC` and `CEC`. -/
theorem modalHilbertProves_EC_imp_transT {φ : Form α .modal}
    (h : ModalHilbertProves .EC φ) : CondHilbertProves .CEC φ.transT :=
  h.elim fun d ↦ modalHilbertDeriv_transT (by simp) (by simp) (by simp) d
/-- Part (ii) of Theorem `\ref{Translations}` for `CEC` and `EC`. -/
theorem condHilbertProves_CEC_imp_transS {ψ : Form α .conditional}
    (h : CondHilbertProves .CEC ψ) : ModalHilbertProves .EC ψ.transS :=
  h.elim fun d ↦ condHilbertDeriv_transS (by simp) (by simp) (by simp) rfl rfl d
/-- Part (i) of Theorem `\ref{Translations}` for `ECN` and `CECN`. -/
theorem modalHilbertProves_ECN_imp_transT {φ : Form α .modal}
    (h : ModalHilbertProves .ECN φ) : CondHilbertProves .CECN φ.transT :=
  h.elim fun d ↦ modalHilbertDeriv_transT (by simp) (by simp) (by simp) d
/-- Part (ii) of Theorem `\ref{Translations}` for `CECN` and `ECN`. -/
theorem condHilbertProves_CECN_imp_transS {ψ : Form α .conditional}
    (h : CondHilbertProves .CECN ψ) : ModalHilbertProves .ECN ψ.transS :=
  h.elim fun d ↦ condHilbertDeriv_transS (by simp) (by simp) (by simp) rfl rfl d
end
end Papers.arxiv_2208_05202
