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

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Papers.arxiv_2208_05202.Hilbert

/-!
# Sequent Calculi for Non-normal Modal and Conditional Logics

Two-sided multiset sequents, sequent calculi from Sections 2.2 and 3 of Akbar Tabatabai, Iemhoff,
and Jalali (arXiv:2208.05202) ($\mathbf{GE}$, $\mathbf{GEN}$, $\mathbf{GM}$, $\mathbf{GMN}$,
$\mathbf{GMC}$, $\mathbf{GK}$, $\mathbf{GEC}$, $\mathbf{GECN}$, $\mathbf{GCE}$, $\mathbf{GCEN}$,
$\mathbf{GCM}$, $\mathbf{GCMN}$, $\mathbf{GCMC}$, $\mathbf{GCK}$, $\mathbf{GCKID}$,
$\mathbf{GCKCEM}$, $\mathbf{GCKCEMID}$), height-indexed derivations, weakening, general identity,
and Section 2.2 weight-decrease remarks.

## Main declarations

- `Papers.arxiv_2208_05202.Sequent`, `Papers.arxiv_2208_05202.Sequent.comp`,
  `Papers.arxiv_2208_05202.Sequent.paperWeight`, `Papers.arxiv_2208_05202.Sequent.weight`,
  `Papers.arxiv_2208_05202.Sequent.polVars`, `Papers.arxiv_2208_05202.Sequent.posVars`,
  `Papers.arxiv_2208_05202.Sequent.negVars`, `Papers.arxiv_2208_05202.Sequent.vars`,
  `Papers.arxiv_2208_05202.Sequent.PolFree`, `Papers.arxiv_2208_05202.Sequent.VarFree`,
  `Papers.arxiv_2208_05202.Sequent.toForm`
- `Papers.arxiv_2208_05202.SequentSystem`,
  `Papers.arxiv_2208_05202.SequentSystem.toModalLogic`,
  `Papers.arxiv_2208_05202.SequentSystem.toCondLogic`
- `Papers.arxiv_2208_05202.SequentDeriv`, `Papers.arxiv_2208_05202.SequentDeriv.height`,
  `Papers.arxiv_2208_05202.SequentProves`, `Papers.arxiv_2208_05202.SequentProvesLE`
- `Papers.arxiv_2208_05202.SequentProves.weaken`,
  `Papers.arxiv_2208_05202.SequentProves.id_form`,
  `Papers.arxiv_2208_05202.SequentProves.conjList_left`,
  `Papers.arxiv_2208_05202.SequentProves.disjList_left`,
  `Papers.arxiv_2208_05202.SequentProves.disjList_right_of_mem`,
  `Papers.arxiv_2208_05202.Sequent.paperWeight_weakening_not_lt`,
  `Papers.arxiv_2208_05202.Sequent.weight_subsequent_lt_cond`,
  `Papers.arxiv_2208_05202.Sequent.weight_modal_box_lt`

## Source correspondence

From `arXiv:2208.05202`
`Uniform_Lyndon_Interpolation_for_Basic_Non-normal_Modal_and_Conditional_Logics.tex`:
- Section 2.2 (lines 400–602, `figgthc`, `figmodal`, `figconditional`): `Sequent`, `SequentSystem`,
  `SequentDeriv`, `SequentProves`, `Sequent.weight`, `Sequent.polVars`,
  `Sequent.weight_subsequent_lt_cond`, `Sequent.weight_modal_box_lt`.
- Section 3 (lines 603–654, `figconditionalII`): conditional calculi `GCE`, `GCEN`, `GCM`, `GCMN`,
  `GCMC`, `GCK`, and derivation height `SequentDeriv.height`.

## Formalization Notes

- Section 2 (line 181) defines $w(\bot) = w(p) = 0$ (`Form.paperWeight`), whereas Section 2.2
  (line 570) claims every rule premise—including weakening—has strictly smaller weight than its
  conclusion. `Sequent.paperWeight_weakening_not_lt` witnesses equal weight for backward atomic
  weakening under `paperWeight`, while `Sequent.weight` (using `Form.weight` with atom and
  $\bot$ weight `1`) satisfies strict weight decrease across all rules.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2208_05202

/-! ### Sequents, Composition, Weights, Polarity Variables, and Formula Interpretation -/

/-- Two-sided multiset sequent $\Gamma \Rightarrow \Delta$ in language `Form α k`. -/
@[ext]
structure Sequent (α : Type u) (k : LogicKind) : Type u where
  /-- Antecedent multiset $\Gamma = S^a$. -/
  antecedent : Multiset (Form α k)
  /-- Succedent multiset $\Delta = S^s$. -/
  succedent : Multiset (Form α k)

namespace Sequent

section Core

variable {α : Type u} {k : LogicKind}

/-- Empty sequent $(\, \Rightarrow \,)$. -/
def empty : Sequent α k := ⟨0, 0⟩
lemma empty_def : (empty : Sequent α k) = ⟨0, 0⟩ := rfl
@[simp, grind =] theorem empty_antecedent : (empty : Sequent α k).antecedent = 0 := rfl
@[simp, grind =] theorem empty_succedent : (empty : Sequent α k).succedent = 0 := rfl

instance instInhabited : Inhabited (Sequent α k) := ⟨empty⟩

/-- Sequent composition $S \cdot T = (\Gamma, \Pi \Rightarrow \Delta, \Lambda)$. -/
def comp (S T : Sequent α k) : Sequent α k :=
  ⟨S.antecedent + T.antecedent, S.succedent + T.succedent⟩

lemma comp_def (S T : Sequent α k) :
    S.comp T = ⟨S.antecedent + T.antecedent, S.succedent + T.succedent⟩ := rfl
@[simp, grind =] theorem comp_antecedent (S T : Sequent α k) :
    (S.comp T).antecedent = S.antecedent + T.antecedent := rfl
@[simp, grind =] theorem comp_succedent (S T : Sequent α k) :
    (S.comp T).succedent = S.succedent + T.succedent := rfl
@[simp, grind =] theorem comp_empty_left (S : Sequent α k) : empty.comp S = S := by
  ext <;> simp
@[simp, grind =] theorem comp_empty_right (S : Sequent α k) : S.comp empty = S := by
  ext <;> simp
theorem comp_assoc (S T U : Sequent α k) : (S.comp T).comp U = S.comp (T.comp U) := by
  ext <;> simp [add_assoc]
theorem comp_comm (S T : Sequent α k) : S.comp T = T.comp S := by
  ext <;> simp [add_comm]

/-- Verbatim Section 2 sequent weight using `Form.paperWeight` ($w(p) = w(\bot) = 0$). -/
def paperWeight (S : Sequent α k) : ℕ :=
  (S.antecedent.map Form.paperWeight).sum + (S.succedent.map Form.paperWeight).sum

lemma paperWeight_def (S : Sequent α k) :
    S.paperWeight =
      (S.antecedent.map Form.paperWeight).sum + (S.succedent.map Form.paperWeight).sum := rfl

@[simp, grind =] theorem paperWeight_empty : (empty : Sequent α k).paperWeight = 0 := by
  simp [paperWeight_def]
@[simp, grind =] theorem paperWeight_comp (S T : Sequent α k) :
    (S.comp T).paperWeight = S.paperWeight + T.paperWeight := by
  simp only [paperWeight_def, comp_antecedent, comp_succedent, Multiset.map_add, Multiset.sum_add]
  omega

/-- Positive sequent weight using `Form.weight` ($w(p) = w(\bot) = 1$). -/
def weight (S : Sequent α k) : ℕ :=
  (S.antecedent.map Form.weight).sum + (S.succedent.map Form.weight).sum

lemma weight_def (S : Sequent α k) :
    S.weight = (S.antecedent.map Form.weight).sum + (S.succedent.map Form.weight).sum := rfl

@[simp, grind =] theorem weight_empty : (empty : Sequent α k).weight = 0 := by simp [weight_def]
@[simp, grind =] theorem weight_mk (Γ Δ : Multiset (Form α k)) :
    (Sequent.mk Γ Δ).weight = (Γ.map Form.weight).sum + (Δ.map Form.weight).sum := rfl
@[simp, grind =] theorem weight_comp (S T : Sequent α k) :
    (S.comp T).weight = S.weight + T.weight := by
  simp only [weight_def, comp_antecedent, comp_succedent, Multiset.map_add, Multiset.sum_add]; omega
theorem weight_cons_antecedent (φ : Form α k) (Γ Δ : Multiset (Form α k)) :
    (Sequent.mk (φ ::ₘ Γ) Δ).weight = φ.weight + (Sequent.mk Γ Δ).weight := by
  simp [weight_def]; omega
theorem weight_cons_succedent (φ : Form α k) (Γ Δ : Multiset (Form α k)) :
    (Sequent.mk Γ (φ ::ₘ Δ)).weight = φ.weight + (Sequent.mk Γ Δ).weight := by
  simp [weight_def]; omega

/-- Counterexample witnessing that backward atomic weakening does not strictly decrease
`Sequent.paperWeight` (Section 2 `paperWeight` vs Section 2.2 strict weight-decrease claim). -/
theorem paperWeight_weakening_not_lt (a : α) :
    (Sequent.mk (0 : Multiset (Form α k)) 0).paperWeight =
      (Sequent.mk ({Form.atom a} : Multiset (Form α k)) 0).paperWeight := by
  simp [paperWeight_def]

/-- Polarity-indexed variable set $V^\circ(S) = V^{\diamond}(S^a) \cup V^\circ(S^s)$. -/
def polVars (pol : Polarity) (S : Sequent α k) : Set α :=
  {a | ∃ φ ∈ S.antecedent, a ∈ φ.polVars pol.dual} ∪
    {a | ∃ ψ ∈ S.succedent, a ∈ ψ.polVars pol}

/-- Positive variable set $V^+(S) = V^-(S^a) \cup V^+(S^s)$. -/
def posVars (S : Sequent α k) : Set α := S.polVars .pos
/-- Negative variable set $V^-(S) = V^+(S^a) \cup V^-(S^s)$. -/
def negVars (S : Sequent α k) : Set α := S.polVars .neg
/-- Total variable set $V(S) = V^+(S) \cup V^-(S)$. -/
def vars (S : Sequent α k) : Set α := S.posVars ∪ S.negVars
/-- Predicate stating $p \notin V^\circ(S)$ ($S$ is $p^\circ$-free). -/
def PolFree (pol : Polarity) (p : α) (S : Sequent α k) : Prop := p ∉ S.polVars pol
/-- Predicate stating $p \notin V(S)$ ($S$ is $p$-free). -/
def VarFree (p : α) (S : Sequent α k) : Prop := p ∉ S.vars

lemma polVars_def (pol : Polarity) (S : Sequent α k) :
    S.polVars pol =
      {a | ∃ φ ∈ S.antecedent, a ∈ φ.polVars pol.dual} ∪
        {a | ∃ ψ ∈ S.succedent, a ∈ ψ.polVars pol} := rfl
lemma posVars_def (S : Sequent α k) : S.posVars = S.polVars .pos := rfl
lemma negVars_def (S : Sequent α k) : S.negVars = S.polVars .neg := rfl
lemma vars_def (S : Sequent α k) : S.vars = S.posVars ∪ S.negVars := rfl
lemma polFree_def (pol : Polarity) (p : α) (S : Sequent α k) :
    S.PolFree pol p = (p ∉ S.polVars pol) := rfl
lemma varFree_def (p : α) (S : Sequent α k) : S.VarFree p = (p ∉ S.vars) := rfl

@[simp, grind =] theorem polVars_empty (pol : Polarity) :
    (empty : Sequent α k).polVars pol = ∅ := by
  ext a; simp [polVars_def]
@[simp, grind =] theorem vars_empty : (empty : Sequent α k).vars = ∅ := by
  simp [vars_def, posVars_def, negVars_def]
@[simp, grind =] theorem polVars_comp (pol : Polarity) (S T : Sequent α k) :
    (S.comp T).polVars pol = S.polVars pol ∪ T.polVars pol := by
  ext a
  simp only [polVars_def, comp_antecedent, comp_succedent, Multiset.mem_add, Set.mem_union,
    Set.mem_ofPred_eq]
  constructor
  · rintro (⟨φ, h | h, ha⟩ | ⟨ψ, h | h, ha⟩)
    exacts [Or.inl (Or.inl ⟨φ, h, ha⟩), Or.inr (Or.inl ⟨φ, h, ha⟩),
      Or.inl (Or.inr ⟨ψ, h, ha⟩), Or.inr (Or.inr ⟨ψ, h, ha⟩)]
  · rintro ((⟨φ, h, ha⟩ | ⟨ψ, h, ha⟩) | (⟨φ, h, ha⟩ | ⟨ψ, h, ha⟩))
    exacts [Or.inl ⟨φ, Or.inl h, ha⟩, Or.inr ⟨ψ, Or.inl h, ha⟩,
      Or.inl ⟨φ, Or.inr h, ha⟩, Or.inr ⟨ψ, Or.inr h, ha⟩]

@[simp, grind =] theorem vars_comp (S T : Sequent α k) :
    (S.comp T).vars = S.vars ∪ T.vars := by
  ext a; simp only [vars_def, posVars_def, negVars_def, polVars_comp, Set.mem_union]; tauto

theorem polVars_subset_vars {pol : Polarity} {S : Sequent α k} : S.polVars pol ⊆ S.vars := by
  cases pol with | pos => exact fun _ h ↦ Or.inl h | neg => exact fun _ h ↦ Or.inr h

theorem varFree_iff_polFree {p : α} {S : Sequent α k} :
    S.VarFree p ↔ S.PolFree .pos p ∧ S.PolFree .neg p := by
  simp [VarFree, PolFree, vars_def, posVars_def, negVars_def]

@[simp] theorem polFree_empty (pol : Polarity) (p : α) :
    (empty : Sequent α k).PolFree pol p := by simp [PolFree]
@[simp] theorem varFree_empty (p : α) : (empty : Sequent α k).VarFree p := by
  simp [VarFree]
@[simp, grind =] theorem polFree_comp_iff {pol : Polarity} {p : α} {S T : Sequent α k} :
    (S.comp T).PolFree pol p ↔ S.PolFree pol p ∧ T.PolFree pol p := by
  simp [PolFree, polVars_comp]
@[simp, grind =] theorem varFree_comp_iff {p : α} {S T : Sequent α k} :
    (S.comp T).VarFree p ↔ S.VarFree p ∧ T.VarFree p := by simp [VarFree]

theorem mem_polVars_iff {pol : Polarity} {a : α} {S : Sequent α k} :
    a ∈ S.polVars pol ↔
      (∃ φ ∈ S.antecedent, a ∈ φ.polVars pol.dual) ∨
        (∃ ψ ∈ S.succedent, a ∈ ψ.polVars pol) := Iff.rfl

theorem polFree_iff {pol : Polarity} {p : α} {S : Sequent α k} :
    S.PolFree pol p ↔
      (∀ φ ∈ S.antecedent, φ.PolFree pol.dual p) ∧ (∀ ψ ∈ S.succedent, ψ.PolFree pol p) := by
  simp [PolFree, polVars_def, Form.polFree_iff_not_mem]

theorem varFree_iff {p : α} {S : Sequent α k} :
    S.VarFree p ↔
      (∀ φ ∈ S.antecedent, φ.VarFree p) ∧ (∀ ψ ∈ S.succedent, ψ.VarFree p) := by
  simp only [varFree_iff_polFree, polFree_iff, Form.varFree_iff_polFree]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
    exact ⟨fun φ h ↦ ⟨h₃ φ h, h₁ φ h⟩, fun ψ h ↦ ⟨h₂ ψ h, h₄ ψ h⟩⟩
  · intro ⟨h₁, h₂⟩
    exact ⟨⟨fun φ h ↦ (h₁ φ h).2, fun ψ h ↦ (h₂ ψ h).1⟩,
      ⟨fun φ h ↦ (h₁ φ h).1, fun ψ h ↦ (h₂ ψ h).2⟩⟩

@[simp, grind =] theorem polFree_singleton_left {pol : Polarity} {p : α} {φ : Form α k} :
    (Sequent.mk {φ} 0).PolFree pol p ↔ φ.PolFree pol.dual p := by simp [polFree_iff]
@[simp, grind =] theorem polFree_singleton_right {pol : Polarity} {p : α} {ψ : Form α k} :
    (Sequent.mk 0 {ψ}).PolFree pol p ↔ ψ.PolFree pol p := by simp [polFree_iff]

/-- Formula interpretation $\bigwedge S^a \to \bigvee S^s$ of a sequent `S`. -/
noncomputable def toForm (S : Sequent α k) : Form α k :=
  (Form.conjList S.antecedent.toList).imp (Form.disjList S.succedent.toList)

lemma toForm_def (S : Sequent α k) :
    S.toForm = (Form.conjList S.antecedent.toList).imp (Form.disjList S.succedent.toList) := rfl

@[simp, grind =] theorem polVars_toForm (pol : Polarity) (S : Sequent α k) :
    S.toForm.polVars pol = S.polVars pol := by
  ext a
  simp only [toForm_def, Form.polVars_imp, Form.polVars_conjList, Form.polVars_disjList,
    Set.mem_union, Set.mem_ofPred_eq, Multiset.mem_toList, mem_polVars_iff]

@[simp, grind =] theorem vars_toForm (S : Sequent α k) : S.toForm.vars = S.vars := by
  simp only [Form.vars_def, Form.posVars_def, Form.negVars_def, polVars_toForm,
    vars_def, posVars_def, negVars_def]

@[simp, grind =] theorem polFree_toForm_iff {pol : Polarity} {p : α} {S : Sequent α k} :
    S.toForm.PolFree pol p ↔ S.PolFree pol p := by
  simp [Form.polFree_iff_not_mem, PolFree]

@[simp, grind =] theorem varFree_toForm_iff {p : α} {S : Sequent α k} :
    S.toForm.VarFree p ↔ S.VarFree p := by
  simp [Form.varFree_iff_not_mem, VarFree]

private theorem evalProp_conjList_eq_true_iff (vA : α → Bool) (vN : Form α k → Bool)
    (l : List (Form α k)) :
    (Form.conjList l).evalProp vA vN = true ↔ ∀ φ ∈ l, φ.evalProp vA vN = true := by
  simp

private theorem evalProp_disjList_eq_true_iff (vA : α → Bool) (vN : Form α k → Bool)
    (l : List (Form α k)) :
    (Form.disjList l).evalProp vA vN = true ↔ ∃ φ ∈ l, φ.evalProp vA vN = true := by
  simp

/-- Any list representations `l₁, l₂` of `S.antecedent` and `S.succedent` produce a formula
tautologically equivalent to `S.toForm`. -/
theorem isTautology_toForm_iff_lists {S : Sequent α k} {l₁ l₂ : List (Form α k)}
    (h₁ : (l₁ : Multiset (Form α k)) = S.antecedent)
    (h₂ : (l₂ : Multiset (Form α k)) = S.succedent) :
    (((Form.conjList l₁).imp (Form.disjList l₂)).iff S.toForm).IsTautology := by
  intro vA vN
  simp only [toForm_def, Form.evalProp_iff, Form.evalProp_imp, beq_iff_eq]
  have ha :
      (Form.conjList l₁).evalProp vA vN = (Form.conjList S.antecedent.toList).evalProp vA vN := by
    apply Bool.eq_iff_iff.mpr
    simp only [evalProp_conjList_eq_true_iff, Multiset.mem_toList]
    have hmem : ∀ φ, φ ∈ l₁ ↔ φ ∈ S.antecedent := fun φ ↦ by rw [← h₁, Multiset.mem_coe]
    exact ⟨fun h φ hφ ↦ h φ ((hmem φ).mpr hφ), fun h φ hφ ↦ h φ ((hmem φ).mp hφ)⟩
  have hs :
      (Form.disjList l₂).evalProp vA vN = (Form.disjList S.succedent.toList).evalProp vA vN := by
    apply Bool.eq_iff_iff.mpr
    simp only [evalProp_disjList_eq_true_iff, Multiset.mem_toList]
    have hmem : ∀ φ, φ ∈ l₂ ↔ φ ∈ S.succedent := fun φ ↦ by rw [← h₂, Multiset.mem_coe]
    exact ⟨fun ⟨φ, hφ, ht⟩ ↦ ⟨φ, (hmem φ).mp hφ, ht⟩,
      fun ⟨φ, hφ, ht⟩ ↦ ⟨φ, (hmem φ).mpr hφ, ht⟩⟩
  rw [ha, hs]

/-- Formula interpretation of $(\, \Rightarrow \varphi)$ is tautologically equivalent to
$\varphi$. -/
theorem isTautology_toForm_singleton_right (φ : Form α k) :
    ((Sequent.mk 0 {φ}).toForm.iff φ).IsTautology := by
  have h := isTautology_toForm_iff_lists (S := Sequent.mk (0 : Multiset (Form α k)) {φ})
    (l₁ := []) (l₂ := [φ]) rfl (by simp)
  intro vA vN
  have h1 := h vA vN
  simp only [Form.conjList_nil, Form.disjList_cons, Form.disjList_nil, Form.evalProp_iff,
    Form.evalProp_imp, Form.evalProp_top, Form.evalProp_or, Form.evalProp_bot, Bool.not_true,
    Bool.false_or, Bool.or_false, beq_iff_eq] at h1 ⊢
  exact h1.symm

/-- Formula interpretation of $(\varphi \Rightarrow \psi)$ is tautologically equivalent to
$\varphi \to \psi$. -/
theorem isTautology_toForm_singleton_left_imp (φ ψ : Form α k) :
    ((Sequent.mk {φ} {ψ}).toForm.iff (φ.imp ψ)).IsTautology := by
  have h := isTautology_toForm_iff_lists (S := Sequent.mk ({φ} : Multiset (Form α k)) {ψ})
    (l₁ := [φ]) (l₂ := [ψ]) (by simp) (by simp)
  intro vA vN
  have h1 := h vA vN
  simp only [Form.conjList_cons, Form.conjList_nil, Form.disjList_cons, Form.disjList_nil,
    Form.evalProp_iff, Form.evalProp_imp, Form.evalProp_and, Form.evalProp_top, Form.evalProp_or,
    Form.evalProp_bot, Bool.and_true, Bool.or_false, beq_iff_eq] at h1 ⊢
  exact h1.symm

/-- Formula interpretation of $(\varphi \Rightarrow \,)$ is tautologically equivalent to
$\neg \varphi$. -/
theorem isTautology_toForm_singleton_left_neg (φ : Form α k) :
    ((Sequent.mk {φ} 0).toForm.iff φ.neg).IsTautology := by
  have h := isTautology_toForm_iff_lists (S := Sequent.mk ({φ} : Multiset (Form α k)) 0)
    (l₁ := [φ]) (l₂ := []) (by simp) rfl
  intro vA vN
  have h1 := h vA vN
  simp only [Form.conjList_cons, Form.conjList_nil, Form.disjList_nil, Form.evalProp_iff,
    Form.evalProp_imp, Form.evalProp_and, Form.evalProp_top, Form.evalProp_bot, Form.evalProp_neg,
    Bool.and_true, Bool.or_false, beq_iff_eq] at h1 ⊢
  exact h1.symm

end Core

end Sequent

/-! ### Sequent Systems and Derivations -/

/-- The 17 sequent calculi from Sections 2.2 and 3, indexed by `LogicKind`. -/
inductive SequentSystem : LogicKind → Type
  /-- $\mathbf{GE} = \mathbf{G3W} + (E)$. -/
  | GE : SequentSystem .modal
  /-- $\mathbf{GEN} = \mathbf{G3W} + (E) + (N)$. -/
  | GEN : SequentSystem .modal
  /-- $\mathbf{GM} = \mathbf{G3W} + (M)$. -/
  | GM : SequentSystem .modal
  /-- $\mathbf{GMN} = \mathbf{G3W} + (M) + (N)$. -/
  | GMN : SequentSystem .modal
  /-- $\mathbf{GMC} = \mathbf{G3W} + (MC)$. -/
  | GMC : SequentSystem .modal
  /-- $\mathbf{GK} = \mathbf{GMCN} = \mathbf{G3W} + (MC) + (N)$. -/
  | GK : SequentSystem .modal
  /-- $\mathbf{GEC} = \mathbf{G3cp} + (EC)$ (no explicit weakening). -/
  | GEC : SequentSystem .modal
  /-- $\mathbf{GECN} = \mathbf{G3cp} + (EC) + (NW)$ (no explicit weakening). -/
  | GECN : SequentSystem .modal
  /-- $\mathbf{GCE} = \mathbf{G3W} + (CE)$. -/
  | GCE : SequentSystem .conditional
  /-- $\mathbf{GCEN} = \mathbf{G3W} + (CE) + (CN)$. -/
  | GCEN : SequentSystem .conditional
  /-- $\mathbf{GCM} = \mathbf{G3W} + (CM)$. -/
  | GCM : SequentSystem .conditional
  /-- $\mathbf{GCMN} = \mathbf{G3W} + (CM) + (CN)$. -/
  | GCMN : SequentSystem .conditional
  /-- $\mathbf{GCMC} = \mathbf{G3W} + (CMC)$. -/
  | GCMC : SequentSystem .conditional
  /-- $\mathbf{GCK} = \mathbf{GCMCN} = \mathbf{G3W} + (CMC) + (CN)$. -/
  | GCK : SequentSystem .conditional
  /-- $\mathbf{GCKID} = \mathbf{G3W} + (CKID)$. -/
  | GCKID : SequentSystem .conditional
  /-- $\mathbf{GCKCEM} = \mathbf{G3W} + (CKCEM)$. -/
  | GCKCEM : SequentSystem .conditional
  /-- $\mathbf{GCKCEMID} = \mathbf{G3W} + (CKCEMID)$. -/
  | GCKCEMID : SequentSystem .conditional
  deriving DecidableEq, Repr

namespace SequentSystem

/-- Whether `G` includes explicit weakening rules `(Lw)` and `(Rw)`. -/
def hasWeakening : {k : LogicKind} → SequentSystem k → Bool
  | .modal, .GEC | .modal, .GECN => false | _, _ => true
/-- Whether `G` includes the modal congruence rule `(E)`. -/
def hasRuleE : SequentSystem .modal → Bool | .GE | .GEN => true | _ => false
/-- Whether `G` includes the modal monotonicity rule `(M)`. -/
def hasRuleM : SequentSystem .modal → Bool | .GM | .GMN => true | _ => false
/-- Whether `G` includes the modal necessitation rule `(N)`. -/
def hasRuleN : SequentSystem .modal → Bool | .GEN | .GMN | .GK => true | _ => false
/-- Whether `G` includes the modal rule `(MC)`. -/
def hasRuleMC : SequentSystem .modal → Bool | .GMC | .GK => true | _ => false
/-- Whether `G` includes the modal rule `(EC)`. -/
def hasRuleEC : SequentSystem .modal → Bool | .GEC | .GECN => true | _ => false
/-- Whether `G` includes the weakened necessitation rule `(NW)`. -/
def hasRuleNW : SequentSystem .modal → Bool | .GECN => true | _ => false
/-- Whether `G` includes the conditional rule `(CE)`. -/
def hasRuleCE : SequentSystem .conditional → Bool | .GCE | .GCEN => true | _ => false
/-- Whether `G` includes the conditional rule `(CM)`. -/
def hasRuleCM : SequentSystem .conditional → Bool | .GCM | .GCMN => true | _ => false
/-- Whether `G` includes the conditional rule `(CMC)`. -/
def hasRuleCMC : SequentSystem .conditional → Bool | .GCMC | .GCK => true | _ => false
/-- Whether `G` includes the conditional rule `(CN)`. -/
def hasRuleCN : SequentSystem .conditional → Bool
  | .GCEN | .GCMN | .GCK => true | _ => false
/-- Whether `G` includes the conditional rule `(CKID)`. -/
def hasRuleCKID : SequentSystem .conditional → Bool | .GCKID => true | _ => false
/-- Whether `G` includes the conditional rule `(CKCEM)`. -/
def hasRuleCKCEM : SequentSystem .conditional → Bool | .GCKCEM => true | _ => false
/-- Whether `G` includes the conditional rule `(CKCEMID)`. -/
def hasRuleCKCEMID : SequentSystem .conditional → Bool | .GCKCEMID => true | _ => false

/-- Equivalence between modal sequent systems `SequentSystem .modal` and `ModalLogic`. -/
def toModalLogic : SequentSystem .modal ≃ ModalLogic where
  toFun
    | .GE => .E | .GEN => .EN | .GM => .M | .GMN => .MN
    | .GMC => .MC | .GK => .K | .GEC => .EC | .GECN => .ECN
  invFun
    | .E => .GE | .EN => .GEN | .M => .GM | .MN => .GMN
    | .MC => .GMC | .K => .GK | .EC => .GEC | .ECN => .GECN
  left_inv G := by cases G <;> rfl
  right_inv L := by cases L <;> rfl

/-- Injection from conditional sequent systems `SequentSystem .conditional` to `CondLogic`. -/
def toCondLogic : SequentSystem .conditional → CondLogic
  | .GCE => .CE | .GCEN => .CEN | .GCM => .CM | .GCMN => .CMN
  | .GCMC => .CMC | .GCK => .CK | .GCKID => .CKID | .GCKCEM => .CKCEM | .GCKCEMID => .CKCEMID

theorem toCondLogic_injective : Function.Injective toCondLogic := by
  intro G₁ G₂ h; cases G₁ <;> cases G₂ <;> simp [toCondLogic] at h <;> rfl

@[simp] theorem hasWeakening_GEC : (SequentSystem.GEC).hasWeakening = false := rfl
@[simp] theorem hasWeakening_GECN : (SequentSystem.GECN).hasWeakening = false := rfl
@[simp] theorem hasRuleNW_GEC : (SequentSystem.GEC).hasRuleNW = false := rfl
@[simp] theorem toModalLogic_GE : toModalLogic .GE = .E := rfl
@[simp] theorem toModalLogic_GEN : toModalLogic .GEN = .EN := rfl
@[simp] theorem toModalLogic_GM : toModalLogic .GM = .M := rfl
@[simp] theorem toModalLogic_GMN : toModalLogic .GMN = .MN := rfl
@[simp] theorem toModalLogic_GMC : toModalLogic .GMC = .MC := rfl
@[simp] theorem toModalLogic_GK : toModalLogic .GK = .K := rfl
@[simp] theorem toModalLogic_GEC : toModalLogic .GEC = .EC := rfl
@[simp] theorem toModalLogic_GECN : toModalLogic .GECN = .ECN := rfl
@[simp] theorem toCondLogic_GCE : toCondLogic .GCE = .CE := rfl
@[simp] theorem toCondLogic_GCEN : toCondLogic .GCEN = .CEN := rfl
@[simp] theorem toCondLogic_GCM : toCondLogic .GCM = .CM := rfl
@[simp] theorem toCondLogic_GCMN : toCondLogic .GCMN = .CMN := rfl
@[simp] theorem toCondLogic_GCMC : toCondLogic .GCMC = .CMC := rfl
@[simp] theorem toCondLogic_GCK : toCondLogic .GCK = .CK := rfl
@[simp] theorem toCondLogic_GCKID : toCondLogic .GCKID = .CKID := rfl
@[simp] theorem toCondLogic_GCKCEM : toCondLogic .GCKCEM = .CKCEM := rfl
@[simp] theorem toCondLogic_GCKCEMID : toCondLogic .GCKCEMID = .CKCEMID := rfl

end SequentSystem

/-- Cut-free derivations in a sequent calculus `G : SequentSystem k`. -/
inductive SequentDeriv {α : Type u} : {k : LogicKind} → SequentSystem k → Sequent α k → Type u
  /-- Atomic identity axiom $\Gamma, p \Rightarrow p, \Delta$. -/
  | ax {k : LogicKind} {G : SequentSystem k} (a : α) (Γ Δ : Multiset (Form α k)) :
      SequentDeriv G ⟨.atom a ::ₘ Γ, .atom a ::ₘ Δ⟩
  /-- Left falsum axiom $\Gamma, \bot \Rightarrow \Delta$. -/
  | botL {k : LogicKind} {G : SequentSystem k} (Γ Δ : Multiset (Form α k)) :
      SequentDeriv G ⟨.bot ::ₘ Γ, Δ⟩
  /-- Left conjunction rule $(L\land)$. -/
  | andL {k : LogicKind} {G : SequentSystem k} (φ ψ : Form α k) (Γ Δ : Multiset (Form α k)) :
      SequentDeriv G ⟨φ ::ₘ ψ ::ₘ Γ, Δ⟩ → SequentDeriv G ⟨φ.and ψ ::ₘ Γ, Δ⟩
  /-- Right conjunction rule $(R\land)$. -/
  | andR {k : LogicKind} {G : SequentSystem k} (φ ψ : Form α k) (Γ Δ : Multiset (Form α k)) :
      SequentDeriv G ⟨Γ, φ ::ₘ Δ⟩ → SequentDeriv G ⟨Γ, ψ ::ₘ Δ⟩ →
      SequentDeriv G ⟨Γ, φ.and ψ ::ₘ Δ⟩
  /-- Left disjunction rule $(L\lor)$. -/
  | orL {k : LogicKind} {G : SequentSystem k} (φ ψ : Form α k) (Γ Δ : Multiset (Form α k)) :
      SequentDeriv G ⟨φ ::ₘ Γ, Δ⟩ → SequentDeriv G ⟨ψ ::ₘ Γ, Δ⟩ →
      SequentDeriv G ⟨φ.or ψ ::ₘ Γ, Δ⟩
  /-- Right disjunction rule $(R\lor)$. -/
  | orR {k : LogicKind} {G : SequentSystem k} (φ ψ : Form α k) (Γ Δ : Multiset (Form α k)) :
      SequentDeriv G ⟨Γ, φ ::ₘ ψ ::ₘ Δ⟩ → SequentDeriv G ⟨Γ, φ.or ψ ::ₘ Δ⟩
  /-- Left implication rule $(L\to)$. -/
  | impL {k : LogicKind} {G : SequentSystem k} (φ ψ : Form α k) (Γ Δ : Multiset (Form α k)) :
      SequentDeriv G ⟨Γ, φ ::ₘ Δ⟩ → SequentDeriv G ⟨ψ ::ₘ Γ, Δ⟩ →
      SequentDeriv G ⟨φ.imp ψ ::ₘ Γ, Δ⟩
  /-- Right implication rule $(R\to)$. -/
  | impR {k : LogicKind} {G : SequentSystem k} (φ ψ : Form α k) (Γ Δ : Multiset (Form α k)) :
      SequentDeriv G ⟨φ ::ₘ Γ, ψ ::ₘ Δ⟩ → SequentDeriv G ⟨Γ, φ.imp ψ ::ₘ Δ⟩
  /-- Left weakening rule $(Lw)$ when `G.hasWeakening = true`. -/
  | weakL {k : LogicKind} {G : SequentSystem k} (hG : G.hasWeakening = true)
      (φ : Form α k) (Γ Δ : Multiset (Form α k)) :
      SequentDeriv G ⟨Γ, Δ⟩ → SequentDeriv G ⟨φ ::ₘ Γ, Δ⟩
  /-- Right weakening rule $(Rw)$ when `G.hasWeakening = true`. -/
  | weakR {k : LogicKind} {G : SequentSystem k} (hG : G.hasWeakening = true)
      (φ : Form α k) (Γ Δ : Multiset (Form α k)) :
      SequentDeriv G ⟨Γ, Δ⟩ → SequentDeriv G ⟨Γ, φ ::ₘ Δ⟩
  /-- Modal congruence rule $(E)$. -/
  | ruleE {G : SequentSystem .modal} (hG : G.hasRuleE = true) (φ ψ : Form α .modal) :
      SequentDeriv G ⟨{φ}, {ψ}⟩ → SequentDeriv G ⟨{ψ}, {φ}⟩ →
      SequentDeriv G ⟨{φ.box}, {ψ.box}⟩
  /-- Modal monotonicity rule $(M)$. -/
  | ruleM {G : SequentSystem .modal} (hG : G.hasRuleM = true) (φ ψ : Form α .modal) :
      SequentDeriv G ⟨{φ}, {ψ}⟩ → SequentDeriv G ⟨{φ.box}, {ψ.box}⟩
  /-- Modal necessitation rule $(N)$. -/
  | ruleN {G : SequentSystem .modal} (hG : G.hasRuleN = true) (ψ : Form α .modal) :
      SequentDeriv G ⟨0, {ψ}⟩ → SequentDeriv G ⟨0, {ψ.box}⟩
  /-- Modal agglomeration-monotonicity rule $(MC)$ ($n \ge 1$). -/
  | ruleMC {G : SequentSystem .modal} (hG : G.hasRuleMC = true) (l : List (Form α .modal))
      (hl : l ≠ []) (ψ : Form α .modal) :
      SequentDeriv G ⟨Multiset.ofList l, {ψ}⟩ →
      SequentDeriv G ⟨Multiset.ofList (l.map Form.box), {ψ.box}⟩
  /-- Modal agglomeration-congruence rule $(EC)$ ($n \ge 1$, built-in contexts). -/
  | ruleEC {G : SequentSystem .modal} (hG : G.hasRuleEC = true) (l : List (Form α .modal))
      (hl : l ≠ []) (ψ : Form α .modal) (Γ₀ Δ₀ : Multiset (Form α .modal)) :
      SequentDeriv G ⟨Multiset.ofList l, {ψ}⟩ →
      (∀ φ ∈ l, SequentDeriv G ⟨{ψ}, {φ}⟩) →
      SequentDeriv G ⟨Γ₀ + Multiset.ofList (l.map Form.box), ψ.box ::ₘ Δ₀⟩
  /-- Weakened modal necessitation rule $(NW)$ (built-in contexts). -/
  | ruleNW {G : SequentSystem .modal} (hG : G.hasRuleNW = true) (ψ : Form α .modal)
      (Γ₀ Δ₀ : Multiset (Form α .modal)) :
      SequentDeriv G ⟨0, {ψ}⟩ → SequentDeriv G ⟨Γ₀, ψ.box ::ₘ Δ₀⟩
  /-- Conditional congruence rule $(CE)$. -/
  | ruleCE {G : SequentSystem .conditional} (hG : G.hasRuleCE = true)
      (φ₀ φ₁ ψ₀ ψ₁ : Form α .conditional) :
      SequentDeriv G ⟨{φ₀}, {φ₁}⟩ → SequentDeriv G ⟨{φ₁}, {φ₀}⟩ →
      SequentDeriv G ⟨{ψ₀}, {ψ₁}⟩ → SequentDeriv G ⟨{ψ₁}, {ψ₀}⟩ →
      SequentDeriv G ⟨{φ₁.cond ψ₁}, {φ₀.cond ψ₀}⟩
  /-- Conditional monotonicity rule $(CM)$. -/
  | ruleCM {G : SequentSystem .conditional} (hG : G.hasRuleCM = true)
      (φ₀ φ₁ ψ₀ ψ₁ : Form α .conditional) :
      SequentDeriv G ⟨{φ₀}, {φ₁}⟩ → SequentDeriv G ⟨{φ₁}, {φ₀}⟩ →
      SequentDeriv G ⟨{ψ₁}, {ψ₀}⟩ →
      SequentDeriv G ⟨{φ₁.cond ψ₁}, {φ₀.cond ψ₀}⟩
  /-- Conditional agglomeration-monotonicity rule $(CMC)$ ($n \ge 1$). -/
  | ruleCMC {G : SequentSystem .conditional} (hG : G.hasRuleCMC = true)
      (l : List (Form α .conditional × Form α .conditional)) (hl : l ≠ [])
      (φ₀ ψ₀ : Form α .conditional) :
      (∀ p ∈ l, SequentDeriv G ⟨{φ₀}, {p.1}⟩) →
      (∀ p ∈ l, SequentDeriv G ⟨{p.1}, {φ₀}⟩) →
      SequentDeriv G ⟨Multiset.ofList (l.map Prod.snd), {ψ₀}⟩ →
      SequentDeriv G ⟨Multiset.ofList (l.map fun p ↦ p.1.cond p.2), {φ₀.cond ψ₀}⟩
  /-- Conditional necessitation rule $(CN)$. -/
  | ruleCN {G : SequentSystem .conditional} (hG : G.hasRuleCN = true)
      (φ₀ ψ₀ : Form α .conditional) :
      SequentDeriv G ⟨0, {ψ₀}⟩ → SequentDeriv G ⟨0, {φ₀.cond ψ₀}⟩
  /-- Conditional rule $(CKID)$. -/
  | ruleCKID {G : SequentSystem .conditional} (hG : G.hasRuleCKID = true)
      (l : List (Form α .conditional × Form α .conditional)) (φ₀ ψ₀ : Form α .conditional) :
      (∀ p ∈ l, SequentDeriv G ⟨{φ₀}, {p.1}⟩) →
      (∀ p ∈ l, SequentDeriv G ⟨{p.1}, {φ₀}⟩) →
      SequentDeriv G ⟨φ₀ ::ₘ Multiset.ofList (l.map Prod.snd), {ψ₀}⟩ →
      SequentDeriv G ⟨Multiset.ofList (l.map fun p ↦ p.1.cond p.2), {φ₀.cond ψ₀}⟩
  /-- Conditional rule $(CKCEM)$. -/
  | ruleCKCEM {G : SequentSystem .conditional} (hG : G.hasRuleCKCEM = true)
      (lI lJ : List (Form α .conditional × Form α .conditional)) (φ₀ ψ₀ : Form α .conditional) :
      (∀ p ∈ lI, SequentDeriv G ⟨{φ₀}, {p.1}⟩) →
      (∀ p ∈ lI, SequentDeriv G ⟨{p.1}, {φ₀}⟩) →
      (∀ p ∈ lJ, SequentDeriv G ⟨{φ₀}, {p.1}⟩) →
      (∀ p ∈ lJ, SequentDeriv G ⟨{p.1}, {φ₀}⟩) →
      SequentDeriv G ⟨Multiset.ofList (lI.map Prod.snd),
        ψ₀ ::ₘ Multiset.ofList (lJ.map Prod.snd)⟩ →
      SequentDeriv G ⟨Multiset.ofList (lI.map fun p ↦ p.1.cond p.2),
        φ₀.cond ψ₀ ::ₘ Multiset.ofList (lJ.map fun p ↦ p.1.cond p.2)⟩
  /-- Conditional rule $(CKCEMID)$. -/
  | ruleCKCEMID {G : SequentSystem .conditional} (hG : G.hasRuleCKCEMID = true)
      (lI lJ : List (Form α .conditional × Form α .conditional)) (φ₀ ψ₀ : Form α .conditional) :
      (∀ p ∈ lI, SequentDeriv G ⟨{φ₀}, {p.1}⟩) →
      (∀ p ∈ lI, SequentDeriv G ⟨{p.1}, {φ₀}⟩) →
      (∀ p ∈ lJ, SequentDeriv G ⟨{φ₀}, {p.1}⟩) →
      (∀ p ∈ lJ, SequentDeriv G ⟨{p.1}, {φ₀}⟩) →
      SequentDeriv G ⟨φ₀ ::ₘ Multiset.ofList (lI.map Prod.snd),
        ψ₀ ::ₘ Multiset.ofList (lJ.map Prod.snd)⟩ →
      SequentDeriv G ⟨Multiset.ofList (lI.map fun p ↦ p.1.cond p.2),
        φ₀.cond ψ₀ ::ₘ Multiset.ofList (lJ.map fun p ↦ p.1.cond p.2)⟩

namespace SequentDeriv

/-- Maximum of a family of natural numbers over a list `l` (used for derivation height). -/
def listMax {β : Type v} : (l : List β) → (∀ x ∈ l, ℕ) → ℕ
  | [], _ => 0
  | x :: xs, f =>
    max (f x List.mem_cons_self) (listMax xs fun y hy ↦ f y (List.mem_cons_of_mem x hy))

theorem le_listMax {β : Type v} : ∀ {l : List β} {f : ∀ x ∈ l, ℕ} {x : β} (hx : x ∈ l),
    f x hx ≤ listMax l f
  | [], _, _, hx => False.elim (List.not_mem_nil hx)
  | y :: ys, f, x, hx => by
    rw [listMax]
    rcases List.mem_cons.mp hx with rfl | hxy
    · exact le_max_left _ _
    · exact le_trans (@le_listMax β ys (fun z hz ↦ f z (List.mem_cons_of_mem y hz)) x hxy)
        (le_max_right _ _)

/-- Height of a sequent derivation (axioms have height `1`, Section 3). -/
def height {α : Type u} {k : LogicKind} {G : SequentSystem k} {S : Sequent α k} :
    SequentDeriv G S → ℕ
  | .ax _ _ _ | .botL _ _ => 1
  | .andL _ _ _ _ d | .orR _ _ _ _ d | .impR _ _ _ _ d | .weakL _ _ _ _ d | .weakR _ _ _ _ d
  | .ruleM _ _ _ d | .ruleN _ _ d | .ruleMC _ _ _ _ d | .ruleNW _ _ _ _ d
  | .ruleCN _ _ _ d => 1 + d.height
  | .andR _ _ _ _ d₁ d₂ | .orL _ _ _ _ d₁ d₂ | .impL _ _ _ _ d₁ d₂ | .ruleE _ _ _ d₁ d₂ =>
    1 + max d₁.height d₂.height
  | .ruleEC _ l _ _ _ _ d₁ ds => 1 + max d₁.height (listMax l fun φ hφ ↦ (ds φ hφ).height)
  | .ruleCE _ _ _ _ _ d₁ d₂ d₃ d₄ =>
    1 + max (max d₁.height d₂.height) (max d₃.height d₄.height)
  | .ruleCM _ _ _ _ _ d₁ d₂ d₃ => 1 + max (max d₁.height d₂.height) d₃.height
  | .ruleCMC _ l _ _ _ ds₁ ds₂ d₃ =>
    1 + max (max (listMax l fun p hp ↦ (ds₁ p hp).height)
      (listMax l fun p hp ↦ (ds₂ p hp).height)) d₃.height
  | .ruleCKID _ l _ _ ds₁ ds₂ d₃ =>
    1 + max (max (listMax l fun p hp ↦ (ds₁ p hp).height)
      (listMax l fun p hp ↦ (ds₂ p hp).height)) d₃.height
  | .ruleCKCEM _ lI lJ _ _ ds₁ ds₂ ds₃ ds₄ d₅
  | .ruleCKCEMID _ lI lJ _ _ ds₁ ds₂ ds₃ ds₄ d₅ =>
    1 + max
      (max (max (listMax lI fun p hp ↦ (ds₁ p hp).height)
        (listMax lI fun p hp ↦ (ds₂ p hp).height))
        (max (listMax lJ fun p hp ↦ (ds₃ p hp).height)
          (listMax lJ fun p hp ↦ (ds₄ p hp).height)))
      d₅.height

theorem one_le_height {α : Type u} {k : LogicKind} {G : SequentSystem k} {S : Sequent α k}
    (d : SequentDeriv G S) : 1 ≤ d.height := by
  cases d <;> simp only [height] <;> omega

/-- Transport a `SequentDeriv` along an equality of sequents. -/
def cast {α : Type u} {k : LogicKind} {G : SequentSystem k} {S₁ S₂ : Sequent α k}
    (h : S₁ = S₂) (d : SequentDeriv G S₁) : SequentDeriv G S₂ := h ▸ d

@[simp] theorem height_cast {α : Type u} {k : LogicKind} {G : SequentSystem k}
    {S₁ S₂ : Sequent α k} (h : S₁ = S₂) (d : SequentDeriv G S₁) :
    (d.cast h).height = d.height := by subst h; rfl

/-- Height-preserving weakening for systems without explicit weakening (`GEC`, `GECN`). -/
def weakenBuiltIn {α : Type u} : ∀ {k : LogicKind} {G : SequentSystem k},
    G.hasWeakening = false → {S : Sequent α k} → SequentDeriv G S →
    ∀ (Γ' Δ' : Multiset (Form α k)), SequentDeriv G (S.comp ⟨Γ', Δ'⟩)
  | _, _, _, _, .ax a Γ Δ, Γ', Δ' =>
    (SequentDeriv.ax a (Γ + Γ') (Δ + Δ')).cast (by ext <;> simp)
  | _, _, _, _, .botL Γ Δ, Γ', Δ' =>
    (SequentDeriv.botL (Γ + Γ') (Δ + Δ')).cast (by ext <;> simp)
  | _, _, hG, _, .andL φ ψ Γ Δ d₁, Γ', Δ' =>
    (SequentDeriv.andL φ ψ (Γ + Γ') (Δ + Δ')
      ((d₁.weakenBuiltIn hG Γ' Δ').cast (by ext <;> simp))).cast (by ext <;> simp)
  | _, _, hG, _, .andR φ ψ Γ Δ d₁ d₂, Γ', Δ' =>
    (SequentDeriv.andR φ ψ (Γ + Γ') (Δ + Δ')
      ((d₁.weakenBuiltIn hG Γ' Δ').cast (by ext <;> simp))
      ((d₂.weakenBuiltIn hG Γ' Δ').cast (by ext <;> simp))).cast (by ext <;> simp)
  | _, _, hG, _, .orL φ ψ Γ Δ d₁ d₂, Γ', Δ' =>
    (SequentDeriv.orL φ ψ (Γ + Γ') (Δ + Δ')
      ((d₁.weakenBuiltIn hG Γ' Δ').cast (by ext <;> simp))
      ((d₂.weakenBuiltIn hG Γ' Δ').cast (by ext <;> simp))).cast (by ext <;> simp)
  | _, _, hG, _, .orR φ ψ Γ Δ d₁, Γ', Δ' =>
    (SequentDeriv.orR φ ψ (Γ + Γ') (Δ + Δ')
      ((d₁.weakenBuiltIn hG Γ' Δ').cast (by ext <;> simp))).cast (by ext <;> simp)
  | _, _, hG, _, .impL φ ψ Γ Δ d₁ d₂, Γ', Δ' =>
    (SequentDeriv.impL φ ψ (Γ + Γ') (Δ + Δ')
      ((d₁.weakenBuiltIn hG Γ' Δ').cast (by ext <;> simp))
      ((d₂.weakenBuiltIn hG Γ' Δ').cast (by ext <;> simp))).cast (by ext <;> simp)
  | _, _, hG, _, .impR φ ψ Γ Δ d₁, Γ', Δ' =>
    (SequentDeriv.impR φ ψ (Γ + Γ') (Δ + Δ')
      ((d₁.weakenBuiltIn hG Γ' Δ').cast (by ext <;> simp))).cast (by ext <;> simp)
  | _, _, hG, _, .weakL hw _ _ _ _, _, _ => absurd hw (by simp [hG])
  | _, _, hG, _, .weakR hw _ _ _ _, _, _ => absurd hw (by simp [hG])
  | _, _, _, _, .ruleEC hEC l hl ψ Γ₀ Δ₀ d₁ ds, Γ', Δ' =>
    (SequentDeriv.ruleEC hEC l hl ψ (Γ₀ + Γ') (Δ₀ + Δ') d₁ ds).cast
      (by ext <;> simp [add_right_comm, add_assoc])
  | _, _, _, _, .ruleNW hNW ψ Γ₀ Δ₀ d₁, Γ', Δ' =>
    (SequentDeriv.ruleNW hNW ψ (Γ₀ + Γ') (Δ₀ + Δ') d₁).cast (by ext <;> simp)
  | .modal, G₁, hG, _, .ruleE hE _ _ _ _, _, _ =>
    False.elim (by cases G₁ <;> revert hG hE <;> decide)
  | .modal, G₁, hG, _, .ruleM hM _ _ _, _, _ =>
    False.elim (by cases G₁ <;> revert hG hM <;> decide)
  | .modal, G₁, hG, _, .ruleN hN _ _, _, _ =>
    False.elim (by cases G₁ <;> revert hG hN <;> decide)
  | .modal, G₁, hG, _, .ruleMC hMC _ _ _ _, _, _ =>
    False.elim (by cases G₁ <;> revert hG hMC <;> decide)
  | .conditional, G₁, hG, _, .ruleCE hCE _ _ _ _ _ _ _ _, _, _ =>
    False.elim (by cases G₁ <;> revert hG hCE <;> decide)
  | .conditional, G₁, hG, _, .ruleCM hCM _ _ _ _ _ _ _, _, _ =>
    False.elim (by cases G₁ <;> revert hG hCM <;> decide)
  | .conditional, G₁, hG, _, .ruleCMC hCMC _ _ _ _ _ _ _, _, _ =>
    False.elim (by cases G₁ <;> revert hG hCMC <;> decide)
  | .conditional, G₁, hG, _, .ruleCN hCN _ _ _, _, _ =>
    False.elim (by cases G₁ <;> revert hG hCN <;> decide)
  | .conditional, G₁, hG, _, .ruleCKID hK _ _ _ _ _ _, _, _ =>
    False.elim (by cases G₁ <;> revert hG hK <;> decide)
  | .conditional, G₁, hG, _, .ruleCKCEM hK _ _ _ _ _ _ _ _ _, _, _ =>
    False.elim (by cases G₁ <;> revert hG hK <;> decide)
  | .conditional, G₁, hG, _, .ruleCKCEMID hK _ _ _ _ _ _ _ _ _, _, _ =>
    False.elim (by cases G₁ <;> revert hG hK <;> decide)

theorem height_weakenBuiltIn {α : Type u} : ∀ {k : LogicKind} {G : SequentSystem k}
    (hG : G.hasWeakening = false) {S : Sequent α k} (d : SequentDeriv G S)
    (Γ' Δ' : Multiset (Form α k)), (d.weakenBuiltIn hG Γ' Δ').height = d.height
  | _, _, _, _, .ax _ _ _, _, _ | _, _, _, _, .botL _ _, _, _
  | _, _, _, _, .ruleEC _ _ _ _ _ _ _ _, _, _ => by simp [weakenBuiltIn, height]
  | _, _, _, _, .ruleNW _ _ _ _ _, _, _ => by simp [weakenBuiltIn, height]
  | _, _, hG, _, .andL _ _ _ _ d₁, Γ', Δ' | _, _, hG, _, .orR _ _ _ _ d₁, Γ', Δ'
  | _, _, hG, _, .impR _ _ _ _ d₁, Γ', Δ' => by
    simp [weakenBuiltIn, height, height_weakenBuiltIn hG d₁ Γ' Δ']
  | _, _, hG, _, .andR _ _ _ _ d₁ d₂, Γ', Δ' | _, _, hG, _, .orL _ _ _ _ d₁ d₂, Γ', Δ'
  | _, _, hG, _, .impL _ _ _ _ d₁ d₂, Γ', Δ' => by
    simp [weakenBuiltIn, height, height_weakenBuiltIn hG d₁ Γ' Δ',
      height_weakenBuiltIn hG d₂ Γ' Δ']
  | _, _, hG, _, .weakL hw _ _ _ _, _, _ | _, _, hG, _, .weakR hw _ _ _ _, _, _ =>
    absurd hw (by simp [hG])
  | .modal, G₁, hG, _, .ruleE h _ _ _ _, _, _ | .modal, G₁, hG, _, .ruleM h _ _ _, _, _
  | .modal, G₁, hG, _, .ruleN h _ _, _, _ | .modal, G₁, hG, _, .ruleMC h _ _ _ _, _, _ =>
    False.elim (by cases G₁ <;> revert hG h <;> decide)
  | .conditional, G₁, hG, _, .ruleCE h _ _ _ _ _ _ _ _, _, _
  | .conditional, G₁, hG, _, .ruleCM h _ _ _ _ _ _ _, _, _
  | .conditional, G₁, hG, _, .ruleCMC h _ _ _ _ _ _ _, _, _
  | .conditional, G₁, hG, _, .ruleCN h _ _ _, _, _
  | .conditional, G₁, hG, _, .ruleCKID h _ _ _ _ _ _, _, _
  | .conditional, G₁, hG, _, .ruleCKCEM h _ _ _ _ _ _ _ _ _, _, _
  | .conditional, G₁, hG, _, .ruleCKCEMID h _ _ _ _ _ _ _ _ _, _, _ =>
    False.elim (by cases G₁ <;> revert hG h <;> decide)

end SequentDeriv

/-- Sequent provability $G \vdash S$. -/
def SequentProves {α : Type u} {k : LogicKind} (G : SequentSystem k) (S : Sequent α k) : Prop :=
  Nonempty (SequentDeriv G S)

/-- Bounded-height sequent provability $G \vdash^{\le n} S$. -/
def SequentProvesLE {α : Type u} {k : LogicKind} (G : SequentSystem k) (n : ℕ)
    (S : Sequent α k) : Prop :=
  ∃ d : SequentDeriv G S, d.height ≤ n

lemma sequentProves_def {α : Type u} {k : LogicKind} (G : SequentSystem k) (S : Sequent α k) :
    SequentProves G S = Nonempty (SequentDeriv G S) := rfl
theorem sequentProves_iff {α : Type u} {k : LogicKind} (G : SequentSystem k) (S : Sequent α k) :
    SequentProves G S ↔ Nonempty (SequentDeriv G S) := Iff.rfl
lemma sequentProvesLE_def {α : Type u} {k : LogicKind} (G : SequentSystem k) (n : ℕ)
    (S : Sequent α k) : SequentProvesLE G n S = (∃ d : SequentDeriv G S, d.height ≤ n) := rfl

theorem SequentProvesLE.proves {α : Type u} {k : LogicKind} {G : SequentSystem k} {n : ℕ}
    {S : Sequent α k} (h : SequentProvesLE G n S) : SequentProves G S :=
  ⟨h.choose⟩

theorem SequentProvesLE.mono {α : Type u} {k : LogicKind} {G : SequentSystem k} {m n : ℕ}
    (hmn : m ≤ n) {S : Sequent α k} (h : SequentProvesLE G m S) : SequentProvesLE G n S :=
  ⟨h.choose, le_trans h.choose_spec hmn⟩

namespace SequentProves

section Rules

variable {α : Type u} {k : LogicKind} {G : SequentSystem k}

theorem ax (a : α) (Γ Δ : Multiset (Form α k)) :
    SequentProves G ⟨.atom a ::ₘ Γ, .atom a ::ₘ Δ⟩ := ⟨.ax a Γ Δ⟩
theorem botL (Γ Δ : Multiset (Form α k)) : SequentProves G ⟨.bot ::ₘ Γ, Δ⟩ := ⟨.botL Γ Δ⟩
theorem andL {φ ψ : Form α k} {Γ Δ : Multiset (Form α k)}
    (h : SequentProves G ⟨φ ::ₘ ψ ::ₘ Γ, Δ⟩) : SequentProves G ⟨φ.and ψ ::ₘ Γ, Δ⟩ :=
  h.elim fun d ↦ ⟨.andL φ ψ Γ Δ d⟩
theorem andR {φ ψ : Form α k} {Γ Δ : Multiset (Form α k)}
    (h₁ : SequentProves G ⟨Γ, φ ::ₘ Δ⟩) (h₂ : SequentProves G ⟨Γ, ψ ::ₘ Δ⟩) :
    SequentProves G ⟨Γ, φ.and ψ ::ₘ Δ⟩ :=
  h₁.elim fun d₁ ↦ h₂.elim fun d₂ ↦ ⟨.andR φ ψ Γ Δ d₁ d₂⟩
theorem orL {φ ψ : Form α k} {Γ Δ : Multiset (Form α k)}
    (h₁ : SequentProves G ⟨φ ::ₘ Γ, Δ⟩) (h₂ : SequentProves G ⟨ψ ::ₘ Γ, Δ⟩) :
    SequentProves G ⟨φ.or ψ ::ₘ Γ, Δ⟩ :=
  h₁.elim fun d₁ ↦ h₂.elim fun d₂ ↦ ⟨.orL φ ψ Γ Δ d₁ d₂⟩
theorem orR {φ ψ : Form α k} {Γ Δ : Multiset (Form α k)}
    (h : SequentProves G ⟨Γ, φ ::ₘ ψ ::ₘ Δ⟩) : SequentProves G ⟨Γ, φ.or ψ ::ₘ Δ⟩ :=
  h.elim fun d ↦ ⟨.orR φ ψ Γ Δ d⟩
theorem impL {φ ψ : Form α k} {Γ Δ : Multiset (Form α k)}
    (h₁ : SequentProves G ⟨Γ, φ ::ₘ Δ⟩) (h₂ : SequentProves G ⟨ψ ::ₘ Γ, Δ⟩) :
    SequentProves G ⟨φ.imp ψ ::ₘ Γ, Δ⟩ :=
  h₁.elim fun d₁ ↦ h₂.elim fun d₂ ↦ ⟨.impL φ ψ Γ Δ d₁ d₂⟩
theorem impR {φ ψ : Form α k} {Γ Δ : Multiset (Form α k)}
    (h : SequentProves G ⟨φ ::ₘ Γ, ψ ::ₘ Δ⟩) : SequentProves G ⟨Γ, φ.imp ψ ::ₘ Δ⟩ :=
  h.elim fun d ↦ ⟨.impR φ ψ Γ Δ d⟩
theorem weakL (hG : G.hasWeakening = true) (φ : Form α k) {Γ Δ : Multiset (Form α k)}
    (h : SequentProves G ⟨Γ, Δ⟩) : SequentProves G ⟨φ ::ₘ Γ, Δ⟩ :=
  h.elim fun d ↦ ⟨.weakL hG φ Γ Δ d⟩
theorem weakR (hG : G.hasWeakening = true) (φ : Form α k) {Γ Δ : Multiset (Form α k)}
    (h : SequentProves G ⟨Γ, Δ⟩) : SequentProves G ⟨Γ, φ ::ₘ Δ⟩ :=
  h.elim fun d ↦ ⟨.weakR hG φ Γ Δ d⟩

theorem weakL_add (hG : G.hasWeakening = true) (Γ' : Multiset (Form α k))
    {Γ Δ : Multiset (Form α k)} (h : SequentProves G ⟨Γ, Δ⟩) : SequentProves G ⟨Γ' + Γ, Δ⟩ := by
  induction Γ' using Multiset.induction with
  | empty => simpa using h
  | cons φ s ih => rw [Multiset.cons_add]; exact weakL hG φ ih

theorem weakR_add (hG : G.hasWeakening = true) (Δ' : Multiset (Form α k))
    {Γ Δ : Multiset (Form α k)} (h : SequentProves G ⟨Γ, Δ⟩) : SequentProves G ⟨Γ, Δ' + Δ⟩ := by
  induction Δ' using Multiset.induction with
  | empty => simpa using h
  | cons φ s ih => rw [Multiset.cons_add]; exact weakR hG φ ih

/-- Admissibility of weakening in every sequent calculus `G` (`hasWeakening = true` or `false`). -/
theorem weaken {S : Sequent α k} (h : SequentProves G S) (T : Sequent α k) :
    SequentProves G (S.comp T) := by
  cases hw : G.hasWeakening with
  | false => exact h.elim fun d ↦ ⟨d.weakenBuiltIn hw T.antecedent T.succedent⟩
  | true =>
    rcases S with ⟨Γ, Δ⟩; rcases T with ⟨Γ', Δ'⟩
    simpa [Sequent.comp_def, add_comm] using weakR_add hw Δ' (weakL_add hw Γ' h)

theorem weaken_left {Γ Δ : Multiset (Form α k)} (Γ' : Multiset (Form α k))
    (h : SequentProves G ⟨Γ, Δ⟩) : SequentProves G ⟨Γ' + Γ, Δ⟩ := by
  simpa [Sequent.comp_def, add_comm] using weaken h ⟨Γ', 0⟩

theorem weaken_right {Γ Δ : Multiset (Form α k)} (Δ' : Multiset (Form α k))
    (h : SequentProves G ⟨Γ, Δ⟩) : SequentProves G ⟨Γ, Δ' + Δ⟩ := by
  simpa [Sequent.comp_def, add_comm] using weaken h ⟨0, Δ'⟩

theorem weaken_cons_left (φ : Form α k) {Γ Δ : Multiset (Form α k)}
    (h : SequentProves G ⟨Γ, Δ⟩) : SequentProves G ⟨φ ::ₘ Γ, Δ⟩ := by
  simpa [Multiset.singleton_add] using weaken_left {φ} h

theorem weaken_cons_right (φ : Form α k) {Γ Δ : Multiset (Form α k)}
    (h : SequentProves G ⟨Γ, Δ⟩) : SequentProves G ⟨Γ, φ ::ₘ Δ⟩ := by
  simpa [Multiset.singleton_add] using weaken_right {φ} h

theorem ruleE {G : SequentSystem .modal} (hG : G.hasRuleE = true) {φ ψ : Form α .modal}
    (h₁ : SequentProves G ⟨{φ}, {ψ}⟩) (h₂ : SequentProves G ⟨{ψ}, {φ}⟩) :
    SequentProves G ⟨{φ.box}, {ψ.box}⟩ :=
  h₁.elim fun d₁ ↦ h₂.elim fun d₂ ↦ ⟨.ruleE hG φ ψ d₁ d₂⟩
theorem ruleM {G : SequentSystem .modal} (hG : G.hasRuleM = true) {φ ψ : Form α .modal}
    (h : SequentProves G ⟨{φ}, {ψ}⟩) : SequentProves G ⟨{φ.box}, {ψ.box}⟩ :=
  h.elim fun d ↦ ⟨.ruleM hG φ ψ d⟩
theorem ruleN {G : SequentSystem .modal} (hG : G.hasRuleN = true) {ψ : Form α .modal}
    (h : SequentProves G ⟨0, {ψ}⟩) : SequentProves G ⟨0, {ψ.box}⟩ :=
  h.elim fun d ↦ ⟨.ruleN hG ψ d⟩
theorem ruleMC {G : SequentSystem .modal} (hG : G.hasRuleMC = true) (l : List (Form α .modal))
    (hl : l ≠ []) {ψ : Form α .modal} (h : SequentProves G ⟨Multiset.ofList l, {ψ}⟩) :
    SequentProves G ⟨Multiset.ofList (l.map Form.box), {ψ.box}⟩ :=
  h.elim fun d ↦ ⟨.ruleMC hG l hl ψ d⟩
theorem ruleEC {G : SequentSystem .modal} (hG : G.hasRuleEC = true) (l : List (Form α .modal))
    (hl : l ≠ []) {ψ : Form α .modal} (Γ₀ Δ₀ : Multiset (Form α .modal))
    (h₁ : SequentProves G ⟨Multiset.ofList l, {ψ}⟩)
    (h₂ : ∀ φ ∈ l, SequentProves G ⟨{ψ}, {φ}⟩) :
    SequentProves G ⟨Γ₀ + Multiset.ofList (l.map Form.box), ψ.box ::ₘ Δ₀⟩ := by
  classical
  exact h₁.elim fun d₁ ↦ ⟨.ruleEC hG l hl ψ Γ₀ Δ₀ d₁ fun φ hφ ↦ (h₂ φ hφ).some⟩
theorem ruleNW {G : SequentSystem .modal} (hG : G.hasRuleNW = true) {ψ : Form α .modal}
    (Γ₀ Δ₀ : Multiset (Form α .modal)) (h : SequentProves G ⟨0, {ψ}⟩) :
    SequentProves G ⟨Γ₀, ψ.box ::ₘ Δ₀⟩ := h.elim fun d ↦ ⟨.ruleNW hG ψ Γ₀ Δ₀ d⟩

theorem ruleCE {G : SequentSystem .conditional} (hG : G.hasRuleCE = true)
    {φ₀ φ₁ ψ₀ ψ₁ : Form α .conditional}
    (h₁ : SequentProves G ⟨{φ₀}, {φ₁}⟩) (h₂ : SequentProves G ⟨{φ₁}, {φ₀}⟩)
    (h₃ : SequentProves G ⟨{ψ₀}, {ψ₁}⟩) (h₄ : SequentProves G ⟨{ψ₁}, {ψ₀}⟩) :
    SequentProves G ⟨{φ₁.cond ψ₁}, {φ₀.cond ψ₀}⟩ :=
  h₁.elim fun d₁ ↦ h₂.elim fun d₂ ↦ h₃.elim fun d₃ ↦ h₄.elim fun d₄ ↦
    ⟨.ruleCE hG φ₀ φ₁ ψ₀ ψ₁ d₁ d₂ d₃ d₄⟩
theorem ruleCM {G : SequentSystem .conditional} (hG : G.hasRuleCM = true)
    {φ₀ φ₁ ψ₀ ψ₁ : Form α .conditional}
    (h₁ : SequentProves G ⟨{φ₀}, {φ₁}⟩) (h₂ : SequentProves G ⟨{φ₁}, {φ₀}⟩)
    (h₃ : SequentProves G ⟨{ψ₁}, {ψ₀}⟩) :
    SequentProves G ⟨{φ₁.cond ψ₁}, {φ₀.cond ψ₀}⟩ :=
  h₁.elim fun d₁ ↦ h₂.elim fun d₂ ↦ h₃.elim fun d₃ ↦ ⟨.ruleCM hG φ₀ φ₁ ψ₀ ψ₁ d₁ d₂ d₃⟩
theorem ruleCMC {G : SequentSystem .conditional} (hG : G.hasRuleCMC = true)
    (l : List (Form α .conditional × Form α .conditional)) (hl : l ≠ [])
    {φ₀ ψ₀ : Form α .conditional}
    (h₁ : ∀ p ∈ l, SequentProves G ⟨{φ₀}, {p.1}⟩)
    (h₂ : ∀ p ∈ l, SequentProves G ⟨{p.1}, {φ₀}⟩)
    (h₃ : SequentProves G ⟨Multiset.ofList (l.map Prod.snd), {ψ₀}⟩) :
    SequentProves G ⟨Multiset.ofList (l.map fun p ↦ p.1.cond p.2), {φ₀.cond ψ₀}⟩ := by
  classical
  exact h₃.elim fun d₃ ↦
    ⟨.ruleCMC hG l hl φ₀ ψ₀ (fun p hp ↦ (h₁ p hp).some) (fun p hp ↦ (h₂ p hp).some) d₃⟩
theorem ruleCN {G : SequentSystem .conditional} (hG : G.hasRuleCN = true)
    (φ₀ : Form α .conditional) {ψ₀ : Form α .conditional} (h : SequentProves G ⟨0, {ψ₀}⟩) :
    SequentProves G ⟨0, {φ₀.cond ψ₀}⟩ := h.elim fun d ↦ ⟨.ruleCN hG φ₀ ψ₀ d⟩
theorem ruleCKID {G : SequentSystem .conditional} (hG : G.hasRuleCKID = true)
    (l : List (Form α .conditional × Form α .conditional)) {φ₀ ψ₀ : Form α .conditional}
    (h₁ : ∀ p ∈ l, SequentProves G ⟨{φ₀}, {p.1}⟩)
    (h₂ : ∀ p ∈ l, SequentProves G ⟨{p.1}, {φ₀}⟩)
    (h₃ : SequentProves G ⟨φ₀ ::ₘ Multiset.ofList (l.map Prod.snd), {ψ₀}⟩) :
    SequentProves G ⟨Multiset.ofList (l.map fun p ↦ p.1.cond p.2), {φ₀.cond ψ₀}⟩ := by
  classical
  exact h₃.elim fun d₃ ↦
    ⟨.ruleCKID hG l φ₀ ψ₀ (fun p hp ↦ (h₁ p hp).some) (fun p hp ↦ (h₂ p hp).some) d₃⟩
theorem ruleCKCEM {G : SequentSystem .conditional} (hG : G.hasRuleCKCEM = true)
    (lI lJ : List (Form α .conditional × Form α .conditional)) {φ₀ ψ₀ : Form α .conditional}
    (h₁ : ∀ p ∈ lI, SequentProves G ⟨{φ₀}, {p.1}⟩)
    (h₂ : ∀ p ∈ lI, SequentProves G ⟨{p.1}, {φ₀}⟩)
    (h₃ : ∀ p ∈ lJ, SequentProves G ⟨{φ₀}, {p.1}⟩)
    (h₄ : ∀ p ∈ lJ, SequentProves G ⟨{p.1}, {φ₀}⟩)
    (h₅ : SequentProves G ⟨Multiset.ofList (lI.map Prod.snd),
      ψ₀ ::ₘ Multiset.ofList (lJ.map Prod.snd)⟩) :
    SequentProves G ⟨Multiset.ofList (lI.map fun p ↦ p.1.cond p.2),
      φ₀.cond ψ₀ ::ₘ Multiset.ofList (lJ.map fun p ↦ p.1.cond p.2)⟩ := by
  classical
  exact h₅.elim fun d₅ ↦ ⟨.ruleCKCEM hG lI lJ φ₀ ψ₀
    (fun p hp ↦ (h₁ p hp).some) (fun p hp ↦ (h₂ p hp).some)
    (fun p hp ↦ (h₃ p hp).some) (fun p hp ↦ (h₄ p hp).some) d₅⟩
theorem ruleCKCEMID {G : SequentSystem .conditional} (hG : G.hasRuleCKCEMID = true)
    (lI lJ : List (Form α .conditional × Form α .conditional)) {φ₀ ψ₀ : Form α .conditional}
    (h₁ : ∀ p ∈ lI, SequentProves G ⟨{φ₀}, {p.1}⟩)
    (h₂ : ∀ p ∈ lI, SequentProves G ⟨{p.1}, {φ₀}⟩)
    (h₃ : ∀ p ∈ lJ, SequentProves G ⟨{φ₀}, {p.1}⟩)
    (h₄ : ∀ p ∈ lJ, SequentProves G ⟨{p.1}, {φ₀}⟩)
    (h₅ : SequentProves G ⟨φ₀ ::ₘ Multiset.ofList (lI.map Prod.snd),
      ψ₀ ::ₘ Multiset.ofList (lJ.map Prod.snd)⟩) :
    SequentProves G ⟨Multiset.ofList (lI.map fun p ↦ p.1.cond p.2),
      φ₀.cond ψ₀ ::ₘ Multiset.ofList (lJ.map fun p ↦ p.1.cond p.2)⟩ := by
  classical
  exact h₅.elim fun d₅ ↦ ⟨.ruleCKCEMID hG lI lJ φ₀ ψ₀
    (fun p hp ↦ (h₁ p hp).some) (fun p hp ↦ (h₂ p hp).some)
    (fun p hp ↦ (h₃ p hp).some) (fun p hp ↦ (h₄ p hp).some) d₅⟩

theorem top_right (Γ Δ : Multiset (Form α k)) : SequentProves G ⟨Γ, Form.top ::ₘ Δ⟩ :=
  impR (botL Γ (.bot ::ₘ Δ))

theorem neg_left {φ : Form α k} {Γ Δ : Multiset (Form α k)}
    (h : SequentProves G ⟨Γ, φ ::ₘ Δ⟩) : SequentProves G ⟨φ.neg ::ₘ Γ, Δ⟩ :=
  impL h (botL Γ Δ)

theorem neg_right {φ : Form α k} {Γ Δ : Multiset (Form α k)}
    (h : SequentProves G ⟨φ ::ₘ Γ, Δ⟩) : SequentProves G ⟨Γ, φ.neg ::ₘ Δ⟩ :=
  impR (weaken_cons_right Form.bot h)

theorem conjList_left {l : List (Form α k)} {Γ Δ : Multiset (Form α k)}
    (h : SequentProves G ⟨Multiset.ofList l + Γ, Δ⟩) :
    SequentProves G ⟨Form.conjList l ::ₘ Γ, Δ⟩ := by
  induction l generalizing Γ with
  | nil =>
    rw [Form.conjList_nil]
    exact weaken_cons_left Form.top (by simpa using h)
  | cons φ tl ih =>
    rw [Form.conjList_cons]
    refine andL ?_
    have h' : SequentProves G ⟨Multiset.ofList tl + (φ ::ₘ Γ), Δ⟩ := by
      have h0 : Multiset.ofList (φ :: tl) + Γ = Multiset.ofList tl + (φ ::ₘ Γ) := by
        change (φ ::ₘ (↑tl : Multiset (Form α k))) + Γ = ↑tl + (φ ::ₘ Γ)
        rw [Multiset.cons_add, Multiset.add_cons]
      exact h0 ▸ h
    simpa [Multiset.cons_swap] using ih h'

theorem conjList_right {l : List (Form α k)} {Γ Δ : Multiset (Form α k)}
    (h : ∀ φ ∈ l, SequentProves G ⟨Γ, φ ::ₘ Δ⟩) :
    SequentProves G ⟨Γ, Form.conjList l ::ₘ Δ⟩ := by
  induction l with
  | nil => rw [Form.conjList_nil]; exact top_right Γ Δ
  | cons φ tl ih =>
    rw [Form.conjList_cons]
    exact andR (h φ List.mem_cons_self) (ih fun ψ hψ ↦ h ψ (List.mem_cons_of_mem φ hψ))

theorem disjList_left {l : List (Form α k)} {Γ Δ : Multiset (Form α k)}
    (h : ∀ φ ∈ l, SequentProves G ⟨φ ::ₘ Γ, Δ⟩) :
    SequentProves G ⟨Form.disjList l ::ₘ Γ, Δ⟩ := by
  induction l with
  | nil => rw [Form.disjList_nil]; exact botL Γ Δ
  | cons φ tl ih =>
    rw [Form.disjList_cons]
    exact orL (h φ List.mem_cons_self) (ih fun ψ hψ ↦ h ψ (List.mem_cons_of_mem φ hψ))

theorem disjList_right_of_mem {φ : Form α k} {l : List (Form α k)} (hmem : φ ∈ l)
    {Γ Δ : Multiset (Form α k)} (h : SequentProves G ⟨Γ, φ ::ₘ Δ⟩) :
    SequentProves G ⟨Γ, Form.disjList l ::ₘ Δ⟩ := by
  induction l generalizing Δ with
  | nil => exact False.elim (List.not_mem_nil hmem)
  | cons ψ tl ih =>
    rw [Form.disjList_cons]
    refine orR ?_
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact by simpa [Multiset.cons_swap] using weaken_cons_right (Form.disjList tl) h
    · exact by simpa [Multiset.cons_swap] using weaken_cons_right ψ (ih hmem' h)

theorem disjList_right {l : List (Form α k)} {Γ Δ : Multiset (Form α k)}
    (h : SequentProves G ⟨Γ, Multiset.ofList l + Δ⟩) :
    SequentProves G ⟨Γ, Form.disjList l ::ₘ Δ⟩ := by
  induction l generalizing Δ with
  | nil =>
    rw [Form.disjList_nil]
    exact weaken_cons_right Form.bot (by simpa using h)
  | cons φ tl ih =>
    rw [Form.disjList_cons]
    refine orR ?_
    have h' : SequentProves G ⟨Γ, Multiset.ofList tl + (φ ::ₘ Δ)⟩ := by
      have h0 : Multiset.ofList (φ :: tl) + Δ = Multiset.ofList tl + (φ ::ₘ Δ) := by
        change (φ ::ₘ (↑tl : Multiset (Form α k))) + Δ = ↑tl + (φ ::ₘ Δ)
        rw [Multiset.cons_add, Multiset.add_cons]
      exact h0 ▸ h
    simpa [Multiset.cons_swap] using ih h'

end Rules

/-- General identity axiom $\Gamma, \varphi \Rightarrow \varphi, \Delta$ for arbitrary formulas. -/
theorem id_form {α : Type u} {k : LogicKind} {G : SequentSystem k} (φ : Form α k)
    (Γ Δ : Multiset (Form α k)) : SequentProves G ⟨φ ::ₘ Γ, φ ::ₘ Δ⟩ := by
  induction φ with
  | atom a => exact ax a Γ Δ
  | bot => exact botL Γ (.bot ::ₘ Δ)
  | and φ ψ ih₁ ih₂ =>
    refine andL (andR (ih₁ (ψ ::ₘ Γ) Δ) ?_)
    rw [Multiset.cons_swap]
    exact ih₂ (φ ::ₘ Γ) Δ
  | or φ ψ ih₁ ih₂ =>
    refine orR (orL (ih₁ Γ (ψ ::ₘ Δ)) ?_)
    rw [Multiset.cons_swap]
    exact ih₂ Γ (φ ::ₘ Δ)
  | imp φ ψ ih₁ ih₂ =>
    refine impR ?_
    rw [Multiset.cons_swap]
    exact impL (ih₁ Γ (ψ ::ₘ Δ)) (ih₂ (φ ::ₘ Γ) Δ)
  | box φ ih =>
    cases G with
    | GE | GEN => exact weaken (ruleE rfl (ih 0 0) (ih 0 0)) ⟨Γ, Δ⟩
    | GM | GMN => exact weaken (ruleM rfl (ih 0 0)) ⟨Γ, Δ⟩
    | GMC | GK => exact weaken (ruleMC rfl [φ] (List.cons_ne_nil _ _) (ih 0 0)) ⟨Γ, Δ⟩
    | GEC =>
      have h := ruleEC (G := .GEC) rfl [φ] (List.cons_ne_nil _ _) Γ Δ (ih 0 0)
        fun χ hmem ↦ by rcases List.mem_singleton.mp hmem with rfl; exact ih 0 0
      rwa [List.map_cons, List.map_nil, Multiset.coe_singleton, add_comm,
        Multiset.singleton_add] at h
    | GECN =>
      have h := ruleEC (G := .GECN) rfl [φ] (List.cons_ne_nil _ _) Γ Δ (ih 0 0)
        fun χ hmem ↦ by rcases List.mem_singleton.mp hmem with rfl; exact ih 0 0
      rwa [List.map_cons, List.map_nil, Multiset.coe_singleton, add_comm,
        Multiset.singleton_add] at h
  | cond φ ψ ih₁ ih₂ =>
    cases G with
    | GCE | GCEN => exact weaken (ruleCE rfl (ih₁ 0 0) (ih₁ 0 0) (ih₂ 0 0) (ih₂ 0 0)) ⟨Γ, Δ⟩
    | GCM | GCMN => exact weaken (ruleCM rfl (ih₁ 0 0) (ih₁ 0 0) (ih₂ 0 0)) ⟨Γ, Δ⟩
    | GCMC | GCK =>
      refine weaken (ruleCMC rfl [(φ, ψ)] (List.cons_ne_nil _ _) ?_ ?_ (ih₂ 0 0)) ⟨Γ, Δ⟩ <;>
        exact fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; exact ih₁ 0 0
    | GCKID =>
      refine weaken (ruleCKID (G := .GCKID) rfl [(φ, ψ)] ?_ ?_
        (weaken_cons_left φ (ih₂ 0 0))) ⟨Γ, Δ⟩ <;>
        exact fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; exact ih₁ 0 0
    | GCKCEM =>
      have h := ruleCKCEM (G := .GCKCEM) rfl [(φ, ψ)] []
        (fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; exact ih₁ 0 0)
        (fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; exact ih₁ 0 0)
        (fun _ hmem ↦ False.elim (List.not_mem_nil hmem))
        (fun _ hmem ↦ False.elim (List.not_mem_nil hmem)) (ih₂ 0 0)
      simpa [Sequent.comp_def] using weaken h ⟨Γ, Δ⟩
    | GCKCEMID =>
      have h := ruleCKCEMID (G := .GCKCEMID) rfl [(φ, ψ)] []
        (fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; exact ih₁ 0 0)
        (fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; exact ih₁ 0 0)
        (fun _ hmem ↦ False.elim (List.not_mem_nil hmem))
        (fun _ hmem ↦ False.elim (List.not_mem_nil hmem)) (weaken_cons_left φ (ih₂ 0 0))
      simpa [Sequent.comp_def] using weaken h ⟨Γ, Δ⟩

theorem id_singleton {α : Type u} {k : LogicKind} {G : SequentSystem k} (φ : Form α k) :
    SequentProves G ⟨{φ}, {φ}⟩ := by
  simpa using id_form φ 0 0

end SequentProves

namespace SequentDeriv

/-- Monotonicity of derivations for modal calculi (`GE ⊆ GEN`, `GM ⊆ GMN`, `GMC ⊆ GK`,
`GEC ⊆ GECN`). -/
def monoModal {α : Type u} {G₁ G₂ : SequentSystem .modal}
    (hw : G₁.hasWeakening = true → G₂.hasWeakening = true)
    (hE : G₁.hasRuleE = true → G₂.hasRuleE = true)
    (hM : G₁.hasRuleM = true → G₂.hasRuleM = true)
    (hN : G₁.hasRuleN = true → G₂.hasRuleN = true)
    (hMC : G₁.hasRuleMC = true → G₂.hasRuleMC = true)
    (hEC : G₁.hasRuleEC = true → G₂.hasRuleEC = true)
    (hNW : G₁.hasRuleNW = true → G₂.hasRuleNW = true)
    {S : Sequent α .modal} (d : SequentDeriv G₁ S) : SequentDeriv G₂ S :=
  match d with
  | .ax a Γ Δ => .ax a Γ Δ
  | .botL Γ Δ => .botL Γ Δ
  | .andL φ ψ Γ Δ d₁ => .andL φ ψ Γ Δ (d₁.monoModal hw hE hM hN hMC hEC hNW)
  | .andR φ ψ Γ Δ d₁ d₂ =>
    .andR φ ψ Γ Δ (d₁.monoModal hw hE hM hN hMC hEC hNW) (d₂.monoModal hw hE hM hN hMC hEC hNW)
  | .orL φ ψ Γ Δ d₁ d₂ =>
    .orL φ ψ Γ Δ (d₁.monoModal hw hE hM hN hMC hEC hNW) (d₂.monoModal hw hE hM hN hMC hEC hNW)
  | .orR φ ψ Γ Δ d₁ => .orR φ ψ Γ Δ (d₁.monoModal hw hE hM hN hMC hEC hNW)
  | .impL φ ψ Γ Δ d₁ d₂ =>
    .impL φ ψ Γ Δ (d₁.monoModal hw hE hM hN hMC hEC hNW) (d₂.monoModal hw hE hM hN hMC hEC hNW)
  | .impR φ ψ Γ Δ d₁ => .impR φ ψ Γ Δ (d₁.monoModal hw hE hM hN hMC hEC hNW)
  | .weakL hG φ Γ Δ d₁ => .weakL (hw hG) φ Γ Δ (d₁.monoModal hw hE hM hN hMC hEC hNW)
  | .weakR hG φ Γ Δ d₁ => .weakR (hw hG) φ Γ Δ (d₁.monoModal hw hE hM hN hMC hEC hNW)
  | .ruleE hG φ ψ d₁ d₂ =>
    .ruleE (hE hG) φ ψ (d₁.monoModal hw hE hM hN hMC hEC hNW) (d₂.monoModal hw hE hM hN hMC hEC hNW)
  | .ruleM hG φ ψ d₁ => .ruleM (hM hG) φ ψ (d₁.monoModal hw hE hM hN hMC hEC hNW)
  | .ruleN hG ψ d₁ => .ruleN (hN hG) ψ (d₁.monoModal hw hE hM hN hMC hEC hNW)
  | .ruleMC hG l hl ψ d₁ => .ruleMC (hMC hG) l hl ψ (d₁.monoModal hw hE hM hN hMC hEC hNW)
  | .ruleEC hG l hl ψ Γ₀ Δ₀ d₁ ds =>
    .ruleEC (hEC hG) l hl ψ Γ₀ Δ₀ (d₁.monoModal hw hE hM hN hMC hEC hNW)
      fun φ hφ ↦ (ds φ hφ).monoModal hw hE hM hN hMC hEC hNW
  | .ruleNW hG ψ Γ₀ Δ₀ d₁ => .ruleNW (hNW hG) ψ Γ₀ Δ₀ (d₁.monoModal hw hE hM hN hMC hEC hNW)
termination_by d.height
decreasing_by
  all_goals simp only [height]
  all_goals first
    | omega
    | (rw [Nat.add_comm 1]; apply Nat.lt_succ_of_le; apply le_max_of_le_right
       exact le_listMax (f := fun x hx ↦ (ds x hx).height) ‹_›)

/-- Monotonicity of derivations for conditional calculi (`GCE ⊆ GCEN`, `GCM ⊆ GCMN`,
`GCMC ⊆ GCK`). -/
def monoCond {α : Type u} {G₁ G₂ : SequentSystem .conditional}
    (hw : G₁.hasWeakening = true → G₂.hasWeakening = true)
    (hCE : G₁.hasRuleCE = true → G₂.hasRuleCE = true)
    (hCM : G₁.hasRuleCM = true → G₂.hasRuleCM = true)
    (hCMC : G₁.hasRuleCMC = true → G₂.hasRuleCMC = true)
    (hCN : G₁.hasRuleCN = true → G₂.hasRuleCN = true)
    (hCKID : G₁.hasRuleCKID = true → G₂.hasRuleCKID = true)
    (hCKCEM : G₁.hasRuleCKCEM = true → G₂.hasRuleCKCEM = true)
    (hCKCEMID : G₁.hasRuleCKCEMID = true → G₂.hasRuleCKCEMID = true)
    {S : Sequent α .conditional} (d : SequentDeriv G₁ S) : SequentDeriv G₂ S :=
  match d with
  | .ax a Γ Δ => .ax a Γ Δ
  | .botL Γ Δ => .botL Γ Δ
  | .andL φ ψ Γ Δ d₁ => .andL φ ψ Γ Δ (d₁.monoCond hw hCE hCM hCMC hCN hCKID hCKCEM hCKCEMID)
  | .andR φ ψ Γ Δ d₁ d₂ =>
    .andR φ ψ Γ Δ (d₁.monoCond hw hCE hCM hCMC hCN hCKID hCKCEM hCKCEMID)
      (d₂.monoCond hw hCE hCM hCMC hCN hCKID hCKCEM hCKCEMID)
  | .orL φ ψ Γ Δ d₁ d₂ =>
    .orL φ ψ Γ Δ (d₁.monoCond hw hCE hCM hCMC hCN hCKID hCKCEM hCKCEMID)
      (d₂.monoCond hw hCE hCM hCMC hCN hCKID hCKCEM hCKCEMID)
  | .orR φ ψ Γ Δ d₁ => .orR φ ψ Γ Δ (d₁.monoCond hw hCE hCM hCMC hCN hCKID hCKCEM hCKCEMID)
  | .impL φ ψ Γ Δ d₁ d₂ =>
    .impL φ ψ Γ Δ (d₁.monoCond hw hCE hCM hCMC hCN hCKID hCKCEM hCKCEMID)
      (d₂.monoCond hw hCE hCM hCMC hCN hCKID hCKCEM hCKCEMID)
  | .impR φ ψ Γ Δ d₁ => .impR φ ψ Γ Δ (d₁.monoCond hw hCE hCM hCMC hCN hCKID hCKCEM hCKCEMID)
  | .weakL hG φ Γ Δ d₁ =>
    .weakL (hw hG) φ Γ Δ (d₁.monoCond hw hCE hCM hCMC hCN hCKID hCKCEM hCKCEMID)
  | .weakR hG φ Γ Δ d₁ =>
    .weakR (hw hG) φ Γ Δ (d₁.monoCond hw hCE hCM hCMC hCN hCKID hCKCEM hCKCEMID)
  | .ruleCE hG φ₀ φ₁ ψ₀ ψ₁ d₁ d₂ d₃ d₄ =>
    .ruleCE (hCE hG) φ₀ φ₁ ψ₀ ψ₁ (d₁.monoCond hw hCE hCM hCMC hCN hCKID hCKCEM hCKCEMID)
      (d₂.monoCond hw hCE hCM hCMC hCN hCKID hCKCEM hCKCEMID)
      (d₃.monoCond hw hCE hCM hCMC hCN hCKID hCKCEM hCKCEMID)
      (d₄.monoCond hw hCE hCM hCMC hCN hCKID hCKCEM hCKCEMID)
  | .ruleCM hG φ₀ φ₁ ψ₀ ψ₁ d₁ d₂ d₃ =>
    .ruleCM (hCM hG) φ₀ φ₁ ψ₀ ψ₁ (d₁.monoCond hw hCE hCM hCMC hCN hCKID hCKCEM hCKCEMID)
      (d₂.monoCond hw hCE hCM hCMC hCN hCKID hCKCEM hCKCEMID)
      (d₃.monoCond hw hCE hCM hCMC hCN hCKID hCKCEM hCKCEMID)
  | .ruleCMC hG l hl φ₀ ψ₀ ds₁ ds₂ d₃ =>
    .ruleCMC (hCMC hG) l hl φ₀ ψ₀
      (fun p hp ↦ (ds₁ p hp).monoCond hw hCE hCM hCMC hCN hCKID hCKCEM hCKCEMID)
      (fun p hp ↦ (ds₂ p hp).monoCond hw hCE hCM hCMC hCN hCKID hCKCEM hCKCEMID)
      (d₃.monoCond hw hCE hCM hCMC hCN hCKID hCKCEM hCKCEMID)
  | .ruleCN hG φ₀ ψ₀ d₁ =>
    .ruleCN (hCN hG) φ₀ ψ₀ (d₁.monoCond hw hCE hCM hCMC hCN hCKID hCKCEM hCKCEMID)
  | .ruleCKID hG l φ₀ ψ₀ ds₁ ds₂ d₃ =>
    .ruleCKID (hCKID hG) l φ₀ ψ₀
      (fun p hp ↦ (ds₁ p hp).monoCond hw hCE hCM hCMC hCN hCKID hCKCEM hCKCEMID)
      (fun p hp ↦ (ds₂ p hp).monoCond hw hCE hCM hCMC hCN hCKID hCKCEM hCKCEMID)
      (d₃.monoCond hw hCE hCM hCMC hCN hCKID hCKCEM hCKCEMID)
  | .ruleCKCEM hG lI lJ φ₀ ψ₀ ds₁ ds₂ ds₃ ds₄ d₅ =>
    .ruleCKCEM (hCKCEM hG) lI lJ φ₀ ψ₀
      (fun p hp ↦ (ds₁ p hp).monoCond hw hCE hCM hCMC hCN hCKID hCKCEM hCKCEMID)
      (fun p hp ↦ (ds₂ p hp).monoCond hw hCE hCM hCMC hCN hCKID hCKCEM hCKCEMID)
      (fun p hp ↦ (ds₃ p hp).monoCond hw hCE hCM hCMC hCN hCKID hCKCEM hCKCEMID)
      (fun p hp ↦ (ds₄ p hp).monoCond hw hCE hCM hCMC hCN hCKID hCKCEM hCKCEMID)
      (d₅.monoCond hw hCE hCM hCMC hCN hCKID hCKCEM hCKCEMID)
  | .ruleCKCEMID hG lI lJ φ₀ ψ₀ ds₁ ds₂ ds₃ ds₄ d₅ =>
    .ruleCKCEMID (hCKCEMID hG) lI lJ φ₀ ψ₀
      (fun p hp ↦ (ds₁ p hp).monoCond hw hCE hCM hCMC hCN hCKID hCKCEM hCKCEMID)
      (fun p hp ↦ (ds₂ p hp).monoCond hw hCE hCM hCMC hCN hCKID hCKCEM hCKCEMID)
      (fun p hp ↦ (ds₃ p hp).monoCond hw hCE hCM hCMC hCN hCKID hCKCEM hCKCEMID)
      (fun p hp ↦ (ds₄ p hp).monoCond hw hCE hCM hCMC hCN hCKID hCKCEM hCKCEMID)
      (d₅.monoCond hw hCE hCM hCMC hCN hCKID hCKCEM hCKCEMID)
termination_by d.height
decreasing_by
  all_goals simp only [height]
  all_goals first
    | omega
    | (rw [Nat.add_comm 1]; apply Nat.lt_succ_of_le; apply le_max_of_le_left
       apply le_max_of_le_left
       first
         | exact le_listMax (f := fun x hx ↦ (ds₁ x hx).height) ‹_›
         | (apply le_max_of_le_left; exact le_listMax (f := fun x hx ↦ (ds₁ x hx).height) ‹_›))
    | (rw [Nat.add_comm 1]; apply Nat.lt_succ_of_le; apply le_max_of_le_left
       apply le_max_of_le_right; exact le_listMax (f := fun x hx ↦ (ds₂ x hx).height) ‹_›)
    | (rw [Nat.add_comm 1]; apply Nat.lt_succ_of_le; apply le_max_of_le_left
       apply le_max_of_le_left; apply le_max_of_le_right
       exact le_listMax (f := fun x hx ↦ (ds₂ x hx).height) ‹_›)
    | (rw [Nat.add_comm 1]; apply Nat.lt_succ_of_le; apply le_max_of_le_left
       apply le_max_of_le_right; apply le_max_of_le_left
       exact le_listMax (f := fun x hx ↦ (ds₃ x hx).height) ‹_›)
    | (rw [Nat.add_comm 1]; apply Nat.lt_succ_of_le; apply le_max_of_le_left
       apply le_max_of_le_right; apply le_max_of_le_right
       exact le_listMax (f := fun x hx ↦ (ds₄ x hx).height) ‹_›)

end SequentDeriv

namespace SequentProves

variable {α : Type u}

theorem gec_subset_gecn {S : Sequent α .modal} (h : SequentProves .GEC S) :
    SequentProves .GECN S :=
  h.elim fun d ↦
    ⟨d.monoModal (G₁ := .GEC) (G₂ := .GECN)
      (fun x ↦ x) (fun x ↦ x) (fun x ↦ x) (fun x ↦ x) (fun x ↦ x) (fun x ↦ x) (fun _ ↦ rfl)⟩

end SequentProves

/-! ### Section 2.2 Remarks: Weight Decrease -/

namespace Sequent

section WeightDecrease

variable {α : Type u}

/-- Weight decrease for Section 2.2 subsequent remark (lines 570–575): for any partition of
conditional multisets $I = M + M'$ and $J = N + N'$ with $I \cup J \neq \emptyset$, decomposing the
conditionals into active antecedents/succedents strictly decreases `Sequent.weight`. -/
theorem weight_subsequent_lt_cond
    {M M' N N' : Multiset (Form α .conditional × Form α .conditional)}
    (hne : M + M' ≠ 0 ∨ N + N' ≠ 0) (Γ₀ Λ : Multiset (Form α .conditional)) :
    (Sequent.mk
      (M.map Prod.fst + M.map Prod.snd + N.map Prod.fst + N.map Prod.snd + Γ₀)
      (M'.map Prod.fst + M'.map Prod.snd + N'.map Prod.fst + N'.map Prod.snd + Λ)).weight <
    (Sequent.mk ((M + M').map (fun p ↦ p.1.cond p.2) + Γ₀)
      ((N + N').map (fun p ↦ p.1.cond p.2) + Λ)).weight := by
  have hsum : ∀ (S : Multiset (Form α .conditional × Form α .conditional)),
      (S.map fun p ↦ p.1.weight).sum + (S.map fun p ↦ p.2.weight).sum ≤
        (S.map fun p ↦ (p.1.cond p.2).weight).sum := by
    intro S
    induction S using Multiset.induction with
    | empty => simp
    | cons p s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Form.weight_cond] at ih ⊢; omega
  have hsum_lt : ∀ {S : Multiset (Form α .conditional × Form α .conditional)}, S ≠ 0 →
      (S.map fun p ↦ p.1.weight).sum + (S.map fun p ↦ p.2.weight).sum <
        (S.map fun p ↦ (p.1.cond p.2).weight).sum := by
    intro S hS
    induction S using Multiset.induction with
    | empty => exact False.elim (hS rfl)
    | cons p s _ =>
      have hs := hsum s
      simp only [Multiset.map_cons, Multiset.sum_cons, Form.weight_cond] at hs ⊢; omega
  simp only [weight_mk, Multiset.map_add, Multiset.sum_add, Multiset.map_map, Function.comp_def]
  have hM := hsum M; have hM' := hsum M'; have hN := hsum N; have hN' := hsum N'
  rcases hne with hI | hJ
  · have hlt := hsum_lt hI
    simp only [Multiset.map_add, Multiset.sum_add] at hlt
    omega
  · have hlt := hsum_lt hJ
    simp only [Multiset.map_add, Multiset.sum_add] at hlt
    omega

/-- Weight decrease for modal `(EC)`-like sequents: $\Gamma, \Sigma \Rightarrow \Delta, \Lambda$
is strictly lower than $\Box \Gamma, \Sigma \Rightarrow \Box \Delta, \Lambda$ when
$\Gamma \cup \Delta \neq \emptyset$ (Section 2.2 line 570). -/
theorem weight_modal_box_lt {Γ Δ Γ₀ Λ : Multiset (Form α .modal)} (hne : Γ ≠ 0 ∨ Δ ≠ 0) :
    (Sequent.mk (Γ + Γ₀) (Δ + Λ)).weight <
      (Sequent.mk (Γ.map Form.box + Γ₀) (Δ.map Form.box + Λ)).weight := by
  have hle : ∀ (S : Multiset (Form α .modal)),
      (S.map Form.weight).sum ≤ (S.map fun φ ↦ φ.box.weight).sum := by
    intro S; induction S using Multiset.induction with
    | empty => simp
    | cons φ s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Form.weight_box] at ih ⊢; omega
  have hlt : ∀ {S : Multiset (Form α .modal)}, S ≠ 0 →
      (S.map Form.weight).sum < (S.map fun φ ↦ φ.box.weight).sum := by
    intro S hS; induction S using Multiset.induction with
    | empty => exact False.elim (hS rfl)
    | cons φ s _ =>
      have hs := hle s
      simp only [Multiset.map_cons, Multiset.sum_cons, Form.weight_box] at hs ⊢; omega
  simp only [weight_mk, Multiset.map_add, Multiset.sum_add, Multiset.map_map, Function.comp_def]
  rcases hne with hΓ | hΔ
  · have := hlt hΓ; have := hle Δ; omega
  · have := hle Γ; have := hlt hΔ; omega

end WeightDecrease

end Sequent

end Papers.arxiv_2208_05202
