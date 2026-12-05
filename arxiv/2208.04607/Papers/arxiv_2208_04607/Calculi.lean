module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Akbar Tabatabai, Rosalie
   Iemhoff, and Raheleh Jalali, "Uniform Lyndon interpolation for intuitionistic monotone modal
   logic", arXiv:2208.04607, https://arxiv.org/abs/2208.04607. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04607.Interpolation

/-!
# Five Sequent Calculi and Hilbert System for Intuitionistic Monotone Modal Logic

Definitions and basic structural/termination properties of the five single-conclusion sequent
calculi ($\mathbf{G3iM^w}$, $\mathbf{G4ip}$, $\mathbf{G4w}$, $\mathbf{G4iM^w}$, and
$\mathbf{G4iM}$) and the Hilbert axiomatization of $\mathsf{iM}$ over `P : Type u`.

## Main declarations

- `Papers.arxiv_2208_04607.G3iMwDeriv`, `G3iMwProves`, `imLogic`, `IMHilbertProvable`:
  calculus $\mathbf{G3iM^w}$, the logic $\mathsf{iM}$, and its Hilbert axiomatization.
- `Papers.arxiv_2208_04607.G4ipDeriv`, `G4ipProves`, `G4wDeriv`, `G4wProves`,
  `g4wProves_iff_g4ipProves`: Dyckhoff's $\mathbf{G4ip}$, $\mathbf{G4w}$, and weakening.
- `Papers.arxiv_2208_04607.G4iMwDeriv`, `G4iMwProves`, `G4iMDeriv`, `G4iMProves`:
  terminating modal calculi $\mathbf{G4iM^w}$ and $\mathbf{G4iM}$, single-conclusion invariants,
  signed-variable preservation, and strict `ModalSequent.WeightLT` premise descent.

## Source correspondence

- `aiml22.tex` (Section 1, lines 113–122):
  `IMHilbertProvable`.
- `aiml22.tex` (`\label{sectionsequent}`, lines 236–425):
  `G3iMwDeriv`, `imLogic`, `G4ipDeriv`, `G4wDeriv`, `g4wProves_iff_g4ipProves`,
  `G4iMwDeriv`, `G4iMDeriv`, `signedVars_premises`, and `weightLT_premises`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2208_04607

public section

universe u

section Calculi
variable {P : Type u}

section PremiseHelpers

private lemma weightLT_mk {Γ₁ Δ₁ Γ₂ Δ₂ : Multiset (IntModalFormula P)}
    (h : Multiset.IsDershowitzMannaLT (Γ₁ + Δ₁) (Γ₂ + Δ₂)) :
    ModalSequent.WeightLT ⟨Γ₁, Δ₁⟩ ⟨Γ₂, Δ₂⟩ := by
  rw [ModalSequent.weightLT_iff, ModalSequent.formMultiset_mk, ModalSequent.formMultiset_mk]
  exact h

private lemma weightLT_cons₁ {ψ φ : IntModalFormula P} {X : Multiset (IntModalFormula P)}
    (h : ψ.weight < φ.weight) : Multiset.IsDershowitzMannaLT (ψ ::ₘ X) (φ ::ₘ X) :=
  IntModalFormula.isDershowitzMannaLT_cons_of_lt X h

private lemma weightLT_cons₂ {ψ₁ ψ₂ φ : IntModalFormula P} {X : Multiset (IntModalFormula P)}
    (h₁ : ψ₁.weight < φ.weight) (h₂ : ψ₂.weight < φ.weight) :
    Multiset.IsDershowitzMannaLT (ψ₁ ::ₘ ψ₂ ::ₘ X) (φ ::ₘ X) :=
  IntModalFormula.isDershowitzMannaLT_cons₂_of_lt X h₁ h₂

private lemma weightLT_singleton_succ {ψ φ : IntModalFormula P} (Γ : Multiset (IntModalFormula P))
    (h : ψ.weight < φ.weight) : ModalSequent.WeightLT ⟨Γ, {ψ}⟩ ⟨Γ, {φ}⟩ := by
  refine weightLT_mk ?_
  rw [add_comm Γ {ψ}, add_comm Γ {φ}, Multiset.singleton_add, Multiset.singleton_add]
  exact weightLT_cons₁ h

private lemma weightLT_modalSeq (Γ : Multiset (IntModalFormula P)) (φ ψ : IntModalFormula P) :
    ModalSequent.WeightLT ⟨{φ}, {ψ}⟩ ⟨.box φ ::ₘ Γ, {.box ψ}⟩ := by
  refine weightLT_mk ?_
  have hrep := IntModalFormula.isDershowitzMannaLT_of_replace (X := 0)
    (Y := φ ::ₘ {ψ}) (Z := IntModalFormula.box φ ::ₘ IntModalFormula.box ψ ::ₘ Γ) (by simp)
    (fun y hy ↦ by
      rcases Multiset.mem_cons.mp hy with hy1 | hy'
      · subst hy1; exact ⟨IntModalFormula.box y, by simp, by simp⟩
      · rw [Multiset.mem_singleton.mp hy']; exact ⟨IntModalFormula.box ψ, by simp, by simp⟩)
  have hL : ({φ} : Multiset (IntModalFormula P)) + {ψ} = 0 + (φ ::ₘ {ψ}) := by
    simp [Multiset.singleton_add]
  have hR : (IntModalFormula.box φ ::ₘ Γ) + {IntModalFormula.box ψ} =
      0 + (IntModalFormula.box φ ::ₘ IntModalFormula.box ψ ::ₘ Γ) := by
    simp only [Multiset.zero_add, Multiset.cons_add]
    rw [add_comm Γ {IntModalFormula.box ψ}, Multiset.singleton_add]
  rwa [hL, hR]

end PremiseHelpers

/-! ### 1. Calculus $\mathbf{G3iM^w}$ (Figure 1) and Hilbert System for $\mathsf{iM}$ -/

/-- Derivations in the single-conclusion sequent calculus $\mathbf{G3iM^w}$ (Figure 1). -/
inductive G3iMwDeriv {P : Type u} : ModalSequent P → Type u where
  /-- Axiom rule `Ax`: $\Gamma, p \Rightarrow p$. -/
  | ax (p : P) (Γ : Multiset (IntModalFormula P)) : G3iMwDeriv ⟨.var p ::ₘ Γ, {.var p}⟩
  /-- Left falsum rule `L⊥`: $\Gamma, \bot \Rightarrow \Delta$ with $|\Delta| \le 1$. -/
  | botL (Γ Δ : Multiset (IntModalFormula P)) (hΔ : Δ.card ≤ 1) : G3iMwDeriv ⟨.bot ::ₘ Γ, Δ⟩
  /-- Left conjunction rule `L∧`. -/
  | andL {Γ Δ} {φ ψ : IntModalFormula P} :
      G3iMwDeriv ⟨φ ::ₘ ψ ::ₘ Γ, Δ⟩ → G3iMwDeriv ⟨φ.and ψ ::ₘ Γ, Δ⟩
  /-- Right conjunction rule `R∧`. -/
  | andR {Γ} {φ ψ : IntModalFormula P} :
      G3iMwDeriv ⟨Γ, {φ}⟩ → G3iMwDeriv ⟨Γ, {ψ}⟩ → G3iMwDeriv ⟨Γ, {φ.and ψ}⟩
  /-- Left disjunction rule `L∨`. -/
  | orL {Γ Δ} {φ ψ : IntModalFormula P} :
      G3iMwDeriv ⟨φ ::ₘ Γ, Δ⟩ → G3iMwDeriv ⟨ψ ::ₘ Γ, Δ⟩ → G3iMwDeriv ⟨φ.or ψ ::ₘ Γ, Δ⟩
  /-- First right disjunction rule `R∨₀`. -/
  | orR₀ {Γ} (φ ψ : IntModalFormula P) : G3iMwDeriv ⟨Γ, {φ}⟩ → G3iMwDeriv ⟨Γ, {φ.or ψ}⟩
  /-- Second right disjunction rule `R∨₁`. -/
  | orR₁ {Γ} (φ ψ : IntModalFormula P) : G3iMwDeriv ⟨Γ, {ψ}⟩ → G3iMwDeriv ⟨Γ, {φ.or ψ}⟩
  /-- Left implication rule `L→`. -/
  | impL {Γ Δ} {φ ψ : IntModalFormula P} :
      G3iMwDeriv ⟨φ.imp ψ ::ₘ Γ, {φ}⟩ → G3iMwDeriv ⟨ψ ::ₘ Γ, Δ⟩ → G3iMwDeriv ⟨φ.imp ψ ::ₘ Γ, Δ⟩
  /-- Right implication rule `R→`. -/
  | impR {Γ} {φ ψ : IntModalFormula P} : G3iMwDeriv ⟨φ ::ₘ Γ, {ψ}⟩ → G3iMwDeriv ⟨Γ, {φ.imp ψ}⟩
  /-- Monotone modal rule `M^{seq}_□`. -/
  | modalSeq (Γ : Multiset (IntModalFormula P)) {φ ψ : IntModalFormula P} :
      G3iMwDeriv ⟨{φ}, {ψ}⟩ → G3iMwDeriv ⟨.box φ ::ₘ Γ, {.box ψ}⟩

/-- Sequent provability predicate for $\mathbf{G3iM^w}$. -/
def G3iMwProves (S : ModalSequent P) : Prop := Nonempty (G3iMwDeriv S)
lemma g3iMwProves_def (S : ModalSequent P) : G3iMwProves S = Nonempty (G3iMwDeriv S) := by rfl
@[simp, grind =] lemma g3iMwProves_iff {S : ModalSequent P} :
    G3iMwProves S ↔ Nonempty (G3iMwDeriv S) := by rfl

/-- Proof height of a $\mathbf{G3iM^w}$ derivation. -/
def G3iMwDeriv.height : {S : ModalSequent P} → G3iMwDeriv S → ℕ
  | _, .ax _ _ | _, .botL _ _ _ => 0
  | _, .andL d | _, .orR₀ _ _ d | _, .orR₁ _ _ d | _, .impR d | _, .modalSeq _ d => d.height + 1
  | _, .andR d₁ d₂ | _, .orL d₁ d₂ | _, .impL d₁ d₂ => max d₁.height d₂.height + 1

@[simp] lemma G3iMwDeriv.height_ax (p : P) (Γ : Multiset (IntModalFormula P)) :
    (G3iMwDeriv.ax p Γ).height = 0 := by rfl
@[simp] lemma G3iMwDeriv.height_botL (Γ Δ : Multiset (IntModalFormula P)) (hΔ : Δ.card ≤ 1) :
    (G3iMwDeriv.botL Γ Δ hΔ).height = 0 := by rfl

/-- Node count of a $\mathbf{G3iM^w}$ derivation. -/
def G3iMwDeriv.size : {S : ModalSequent P} → G3iMwDeriv S → ℕ
  | _, .ax _ _ | _, .botL _ _ _ => 1
  | _, .andL d | _, .orR₀ _ _ d | _, .orR₁ _ _ d | _, .impR d | _, .modalSeq _ d => d.size + 1
  | _, .andR d₁ d₂ | _, .orL d₁ d₂ | _, .impL d₁ d₂ => d₁.size + d₂.size + 1

lemma G3iMwDeriv.size_pos {S : ModalSequent P} (d : G3iMwDeriv S) : 1 ≤ d.size := by
  cases d <;> simp [size]

theorem G3iMwDeriv.isSingleConclusion {S : ModalSequent P} (d : G3iMwDeriv S) :
    S.IsSingleConclusion := by
  induction d with
  | ax _ _ | andR _ _ | orR₀ _ _ _ | orR₁ _ _ _ | impR _ | modalSeq _ _ => simp
  | botL _ _ hΔ => exact ModalSequent.isSingleConclusion_iff.mpr hΔ
  | andL _ ih | orL _ _ ih _ | impL _ _ _ ih =>
    simpa only [ModalSequent.isSingleConclusion_iff] using ih

/-- The intuitionistic monotone modal logic $\mathsf{iM}$ (Section 2.1). -/
def imLogic (P : Type u) : Set (IntModalFormula P) := {φ | G3iMwProves ⟨0, {φ}⟩}
lemma imLogic_def (P : Type u) : imLogic P = {φ | G3iMwProves ⟨0, {φ}⟩} := by rfl
@[simp, grind =] lemma mem_imLogic_iff {φ : IntModalFormula P} :
    φ ∈ imLogic P ↔ G3iMwProves ⟨0, {φ}⟩ := by rfl

/-- Hilbert-style axiomatization of intuitionistic monotone modal logic $\mathsf{iM}$ (Section 1).
-/
inductive IMHilbertProvable {P : Type u} : IntModalFormula P → Prop where
  /-- Substitution instance of an intuitionistic propositional theorem. -/
  | intTaut {φ : IntModalFormula P} : IntModalFormula.IsIntTautology φ → IMHilbertProvable φ
  /-- Monotonicity/conjunction distribution axiom $\Box(\varphi \land \psi) \to \Box\varphi \land
  \Box\psi$. -/
  | boxAnd (φ ψ : IntModalFormula P) :
      IMHilbertProvable ((IntModalFormula.box (φ.and ψ)).imp ((IntModalFormula.box φ).and (.box ψ)))
  /-- Modus ponens. -/
  | mp {φ ψ : IntModalFormula P} :
      IMHilbertProvable (φ.imp ψ) → IMHilbertProvable φ → IMHilbertProvable ψ
  /-- Congruence rule `E`: from $\varphi \to \psi$ and $\psi \to \varphi$ infer $\Box\varphi \to
  \Box\psi$. -/
  | equivBox {φ ψ : IntModalFormula P} :
      IMHilbertProvable (φ.imp ψ) → IMHilbertProvable (ψ.imp φ) →
        IMHilbertProvable ((IntModalFormula.box φ).imp (.box ψ))

/-! ### 2. Calculi $\mathbf{G4ip}$, $\mathbf{G4w}$, $\mathbf{G4iM^w}$, and $\mathbf{G4iM}$ -/

/-- Derivations in Dyckhoff's contraction-free intuitionistic sequent calculus $\mathbf{G4ip}$
(Figure 2). -/
inductive G4ipDeriv {P : Type u} : ModalSequent P → Type u where
  /-- Axiom rule `Ax`. -/
  | ax (p : P) (Γ : Multiset (IntModalFormula P)) : G4ipDeriv ⟨.var p ::ₘ Γ, {.var p}⟩
  /-- Left falsum rule `L⊥`. -/
  | botL (Γ Δ : Multiset (IntModalFormula P)) (hΔ : Δ.card ≤ 1) : G4ipDeriv ⟨.bot ::ₘ Γ, Δ⟩
  /-- Left conjunction rule `L∧`. -/
  | andL {Γ Δ} {φ ψ : IntModalFormula P} :
      G4ipDeriv ⟨φ ::ₘ ψ ::ₘ Γ, Δ⟩ → G4ipDeriv ⟨φ.and ψ ::ₘ Γ, Δ⟩
  /-- Right conjunction rule `R∧`. -/
  | andR {Γ} {φ ψ : IntModalFormula P} :
      G4ipDeriv ⟨Γ, {φ}⟩ → G4ipDeriv ⟨Γ, {ψ}⟩ → G4ipDeriv ⟨Γ, {φ.and ψ}⟩
  /-- Left disjunction rule `L∨`. -/
  | orL {Γ Δ} {φ ψ : IntModalFormula P} :
      G4ipDeriv ⟨φ ::ₘ Γ, Δ⟩ → G4ipDeriv ⟨ψ ::ₘ Γ, Δ⟩ → G4ipDeriv ⟨φ.or ψ ::ₘ Γ, Δ⟩
  /-- First right disjunction rule `R∨₀`. -/
  | orR₀ {Γ} (φ ψ : IntModalFormula P) : G4ipDeriv ⟨Γ, {φ}⟩ → G4ipDeriv ⟨Γ, {φ.or ψ}⟩
  /-- Second right disjunction rule `R∨₁`. -/
  | orR₁ {Γ} (φ ψ : IntModalFormula P) : G4ipDeriv ⟨Γ, {ψ}⟩ → G4ipDeriv ⟨Γ, {φ.or ψ}⟩
  /-- Left implication with atomic antecedent `Lp→`. -/
  | impAtomL (p : P) {Γ Δ} {ψ : IntModalFormula P} :
      G4ipDeriv ⟨.var p ::ₘ ψ ::ₘ Γ, Δ⟩ →
        G4ipDeriv ⟨.var p ::ₘ (IntModalFormula.var p).imp ψ ::ₘ Γ, Δ⟩
  /-- Left implication with conjunctive antecedent `L∧→`. -/
  | impAndL {Γ Δ} {φ₁ φ₂ ψ : IntModalFormula P} :
      G4ipDeriv ⟨φ₁.imp (φ₂.imp ψ) ::ₘ Γ, Δ⟩ → G4ipDeriv ⟨(φ₁.and φ₂).imp ψ ::ₘ Γ, Δ⟩
  /-- Left implication with disjunctive antecedent `L∨→`. -/
  | impOrL {Γ Δ} {φ₁ φ₂ ψ : IntModalFormula P} :
      G4ipDeriv ⟨φ₁.imp ψ ::ₘ φ₂.imp ψ ::ₘ Γ, Δ⟩ → G4ipDeriv ⟨(φ₁.or φ₂).imp ψ ::ₘ Γ, Δ⟩
  /-- Right implication rule `R→`. -/
  | impR {Γ} {φ ψ : IntModalFormula P} : G4ipDeriv ⟨φ ::ₘ Γ, {ψ}⟩ → G4ipDeriv ⟨Γ, {φ.imp ψ}⟩
  /-- Left implication with implicational antecedent `L→→`. -/
  | impImpL {Γ Δ} {φ₁ φ₂ ψ : IntModalFormula P} :
      G4ipDeriv ⟨φ₂.imp ψ ::ₘ Γ, {φ₁.imp φ₂}⟩ → G4ipDeriv ⟨ψ ::ₘ Γ, Δ⟩ →
        G4ipDeriv ⟨(φ₁.imp φ₂).imp ψ ::ₘ Γ, Δ⟩

/-- Sequent provability predicate for $\mathbf{G4ip}$. -/
def G4ipProves (S : ModalSequent P) : Prop := Nonempty (G4ipDeriv S)
lemma g4ipProves_def (S : ModalSequent P) : G4ipProves S = Nonempty (G4ipDeriv S) := by rfl
@[simp, grind =] lemma g4ipProves_iff {S : ModalSequent P} :
    G4ipProves S ↔ Nonempty (G4ipDeriv S) := by rfl

/-- Derivations in $\mathbf{G4w} = \mathbf{G4ip} + (Lw) + (Rw)$. -/
inductive G4wDeriv {P : Type u} : ModalSequent P → Type u where
  /-- Axiom rule `Ax`. -/
  | ax (p : P) (Γ : Multiset (IntModalFormula P)) : G4wDeriv ⟨.var p ::ₘ Γ, {.var p}⟩
  /-- Left falsum rule `L⊥`. -/
  | botL (Γ Δ : Multiset (IntModalFormula P)) (hΔ : Δ.card ≤ 1) : G4wDeriv ⟨.bot ::ₘ Γ, Δ⟩
  /-- Left conjunction rule `L∧`. -/
  | andL {Γ Δ} {φ ψ : IntModalFormula P} :
      G4wDeriv ⟨φ ::ₘ ψ ::ₘ Γ, Δ⟩ → G4wDeriv ⟨φ.and ψ ::ₘ Γ, Δ⟩
  /-- Right conjunction rule `R∧`. -/
  | andR {Γ} {φ ψ : IntModalFormula P} :
      G4wDeriv ⟨Γ, {φ}⟩ → G4wDeriv ⟨Γ, {ψ}⟩ → G4wDeriv ⟨Γ, {φ.and ψ}⟩
  /-- Left disjunction rule `L∨`. -/
  | orL {Γ Δ} {φ ψ : IntModalFormula P} :
      G4wDeriv ⟨φ ::ₘ Γ, Δ⟩ → G4wDeriv ⟨ψ ::ₘ Γ, Δ⟩ → G4wDeriv ⟨φ.or ψ ::ₘ Γ, Δ⟩
  /-- First right disjunction rule `R∨₀`. -/
  | orR₀ {Γ} (φ ψ : IntModalFormula P) : G4wDeriv ⟨Γ, {φ}⟩ → G4wDeriv ⟨Γ, {φ.or ψ}⟩
  /-- Second right disjunction rule `R∨₁`. -/
  | orR₁ {Γ} (φ ψ : IntModalFormula P) : G4wDeriv ⟨Γ, {ψ}⟩ → G4wDeriv ⟨Γ, {φ.or ψ}⟩
  /-- Left implication with atomic antecedent `Lp→`. -/
  | impAtomL (p : P) {Γ Δ} {ψ : IntModalFormula P} :
      G4wDeriv ⟨.var p ::ₘ ψ ::ₘ Γ, Δ⟩ →
        G4wDeriv ⟨.var p ::ₘ (IntModalFormula.var p).imp ψ ::ₘ Γ, Δ⟩
  /-- Left implication with conjunctive antecedent `L∧→`. -/
  | impAndL {Γ Δ} {φ₁ φ₂ ψ : IntModalFormula P} :
      G4wDeriv ⟨φ₁.imp (φ₂.imp ψ) ::ₘ Γ, Δ⟩ → G4wDeriv ⟨(φ₁.and φ₂).imp ψ ::ₘ Γ, Δ⟩
  /-- Left implication with disjunctive antecedent `L∨→`. -/
  | impOrL {Γ Δ} {φ₁ φ₂ ψ : IntModalFormula P} :
      G4wDeriv ⟨φ₁.imp ψ ::ₘ φ₂.imp ψ ::ₘ Γ, Δ⟩ → G4wDeriv ⟨(φ₁.or φ₂).imp ψ ::ₘ Γ, Δ⟩
  /-- Right implication rule `R→`. -/
  | impR {Γ} {φ ψ : IntModalFormula P} : G4wDeriv ⟨φ ::ₘ Γ, {ψ}⟩ → G4wDeriv ⟨Γ, {φ.imp ψ}⟩
  /-- Left implication with implicational antecedent `L→→`. -/
  | impImpL {Γ Δ} {φ₁ φ₂ ψ : IntModalFormula P} :
      G4wDeriv ⟨φ₂.imp ψ ::ₘ Γ, {φ₁.imp φ₂}⟩ → G4wDeriv ⟨ψ ::ₘ Γ, Δ⟩ →
        G4wDeriv ⟨(φ₁.imp φ₂).imp ψ ::ₘ Γ, Δ⟩
  /-- Explicit left weakening rule `Lw`. -/
  | weakL {Γ Δ} (φ : IntModalFormula P) : G4wDeriv ⟨Γ, Δ⟩ → G4wDeriv ⟨φ ::ₘ Γ, Δ⟩
  /-- Explicit right weakening rule `Rw`. -/
  | weakR {Γ} (φ : IntModalFormula P) : G4wDeriv ⟨Γ, 0⟩ → G4wDeriv ⟨Γ, {φ}⟩

/-- Sequent provability predicate for $\mathbf{G4w}$. -/
def G4wProves (S : ModalSequent P) : Prop := Nonempty (G4wDeriv S)
lemma g4wProves_def (S : ModalSequent P) : G4wProves S = Nonempty (G4wDeriv S) := by rfl
@[simp, grind =] lemma g4wProves_iff {S : ModalSequent P} :
    G4wProves S ↔ Nonempty (G4wDeriv S) := by rfl

/-- Admissibility of left weakening $(Lw)$ in $\mathbf{G4ip}$ (Section 2.1, line 380). -/
def G4ipDeriv.weakL {Γ Δ : Multiset (IntModalFormula P)} (χ : IntModalFormula P) :
    G4ipDeriv ⟨Γ, Δ⟩ → G4ipDeriv ⟨χ ::ₘ Γ, Δ⟩
  | .ax p Γ' => by rw [Multiset.cons_swap]; exact .ax p (χ ::ₘ Γ')
  | .botL Γ' Δ' hΔ => by rw [Multiset.cons_swap]; exact .botL (χ ::ₘ Γ') Δ' hΔ
  | @G4ipDeriv.andL _ Γ' Δ' φ ψ d => by
    rw [Multiset.cons_swap]
    have hsw : χ ::ₘ φ ::ₘ ψ ::ₘ Γ' = φ ::ₘ ψ ::ₘ χ ::ₘ Γ' := by
      rw [Multiset.cons_swap χ φ]; congr 1; exact Multiset.cons_swap χ ψ Γ'
    exact .andL (hsw ▸ d.weakL χ)
  | .andR d₁ d₂ => .andR (d₁.weakL χ) (d₂.weakL χ)
  | @G4ipDeriv.orL _ Γ' Δ' φ ψ d₁ d₂ => by
    rw [Multiset.cons_swap]
    exact .orL (Multiset.cons_swap φ χ Γ' ▸ d₁.weakL χ) (Multiset.cons_swap ψ χ Γ' ▸ d₂.weakL χ)
  | .orR₀ φ ψ d => .orR₀ φ ψ (d.weakL χ)
  | .orR₁ φ ψ d => .orR₁ φ ψ (d.weakL χ)
  | @G4ipDeriv.impAtomL _ p Γ' Δ' ψ d => by
    rw [Multiset.cons_swap χ (.var p), Multiset.cons_swap χ ((IntModalFormula.var p).imp ψ)]
    have hsw : χ ::ₘ .var p ::ₘ ψ ::ₘ Γ' = .var p ::ₘ ψ ::ₘ χ ::ₘ Γ' := by
      rw [Multiset.cons_swap χ (.var p)]; congr 1; exact Multiset.cons_swap χ ψ Γ'
    exact .impAtomL p (hsw ▸ d.weakL χ)
  | @G4ipDeriv.impAndL _ Γ' Δ' φ₁ φ₂ ψ d => by
    rw [Multiset.cons_swap]
    exact .impAndL (Multiset.cons_swap (φ₁.imp (φ₂.imp ψ)) χ Γ' ▸ d.weakL χ)
  | @G4ipDeriv.impOrL _ Γ' Δ' φ₁ φ₂ ψ d => by
    rw [Multiset.cons_swap]
    have hsw : χ ::ₘ φ₁.imp ψ ::ₘ φ₂.imp ψ ::ₘ Γ' = φ₁.imp ψ ::ₘ φ₂.imp ψ ::ₘ χ ::ₘ Γ' := by
      rw [Multiset.cons_swap χ (φ₁.imp ψ)]; congr 1; exact Multiset.cons_swap χ (φ₂.imp ψ) Γ'
    exact .impOrL (hsw ▸ d.weakL χ)
  | @G4ipDeriv.impR _ Γ' φ ψ d => .impR (Multiset.cons_swap φ χ Γ' ▸ d.weakL χ)
  | @G4ipDeriv.impImpL _ Γ' Δ' φ₁ φ₂ ψ d₁ d₂ => by
    rw [Multiset.cons_swap]
    exact .impImpL (Multiset.cons_swap (φ₂.imp ψ) χ Γ' ▸ d₁.weakL χ)
      (Multiset.cons_swap ψ χ Γ' ▸ d₂.weakL χ)

/-- Computable helper for right weakening from any `G4ipDeriv S` with `S.succ = 0`. -/
def G4ipDeriv.weakRAux (χ : IntModalFormula P) :
    {S : ModalSequent P} → G4ipDeriv S → S.succ = 0 → G4ipDeriv ⟨S.ant, {χ}⟩
  | _, .ax _ _, h0 | _, .andR _ _, h0 | _, .orR₀ _ _ _, h0 | _, .orR₁ _ _ _, h0
  | _, .impR _, h0 => False.elim (by simp at h0)
  | _, .botL Γ' _ _, _ => .botL Γ' {χ} (by simp)
  | _, .andL d, h0 => .andL (G4ipDeriv.weakRAux χ d h0)
  | _, .orL d₁ d₂, h0 => .orL (G4ipDeriv.weakRAux χ d₁ h0) (G4ipDeriv.weakRAux χ d₂ h0)
  | _, .impAtomL p d, h0 => .impAtomL p (G4ipDeriv.weakRAux χ d h0)
  | _, .impAndL d, h0 => .impAndL (G4ipDeriv.weakRAux χ d h0)
  | _, .impOrL d, h0 => .impOrL (G4ipDeriv.weakRAux χ d h0)
  | _, .impImpL d₁ d₂, h0 => .impImpL d₁ (G4ipDeriv.weakRAux χ d₂ h0)

/-- Admissibility of right weakening $(Rw)$ from `⟨Γ, 0⟩` to `⟨Γ, {χ}⟩` in $\mathbf{G4ip}$. -/
def G4ipDeriv.weakR {Γ : Multiset (IntModalFormula P)} (χ : IntModalFormula P)
    (d : G4ipDeriv ⟨Γ, 0⟩) : G4ipDeriv ⟨Γ, {χ}⟩ := G4ipDeriv.weakRAux χ d rfl

theorem G4ipProves.weakL {Γ Δ : Multiset (IntModalFormula P)} (χ : IntModalFormula P) :
    G4ipProves ⟨Γ, Δ⟩ → G4ipProves ⟨χ ::ₘ Γ, Δ⟩ := fun h ↦ by
  rcases h with ⟨d⟩; exact ⟨d.weakL χ⟩

theorem G4ipProves.weakR {Γ : Multiset (IntModalFormula P)} (χ : IntModalFormula P) :
    G4ipProves ⟨Γ, 0⟩ → G4ipProves ⟨Γ, {χ}⟩ := fun h ↦ by
  rcases h with ⟨d⟩; exact ⟨d.weakR χ⟩

/-- Inclusion of $\mathbf{G4ip}$ derivations into $\mathbf{G4w}$. -/
def G4ipDeriv.toG4w : {S : ModalSequent P} → G4ipDeriv S → G4wDeriv S
  | _, .ax p Γ => .ax p Γ
  | _, .botL Γ Δ hΔ => .botL Γ Δ hΔ
  | _, .andL d => .andL d.toG4w
  | _, .andR d₁ d₂ => .andR d₁.toG4w d₂.toG4w
  | _, .orL d₁ d₂ => .orL d₁.toG4w d₂.toG4w
  | _, .orR₀ φ ψ d => .orR₀ φ ψ d.toG4w
  | _, .orR₁ φ ψ d => .orR₁ φ ψ d.toG4w
  | _, .impAtomL p d => .impAtomL p d.toG4w
  | _, .impAndL d => .impAndL d.toG4w
  | _, .impOrL d => .impOrL d.toG4w
  | _, .impR d => .impR d.toG4w
  | _, .impImpL d₁ d₂ => .impImpL d₁.toG4w d₂.toG4w

/-- Elimination of explicit weakening rules from $\mathbf{G4w}$ to $\mathbf{G4ip}$. -/
def G4wDeriv.toG4ip : {S : ModalSequent P} → G4wDeriv S → G4ipDeriv S
  | _, .ax p Γ => .ax p Γ
  | _, .botL Γ Δ hΔ => .botL Γ Δ hΔ
  | _, .andL d => .andL d.toG4ip
  | _, .andR d₁ d₂ => .andR d₁.toG4ip d₂.toG4ip
  | _, .orL d₁ d₂ => .orL d₁.toG4ip d₂.toG4ip
  | _, .orR₀ φ ψ d => .orR₀ φ ψ d.toG4ip
  | _, .orR₁ φ ψ d => .orR₁ φ ψ d.toG4ip
  | _, .impAtomL p d => .impAtomL p d.toG4ip
  | _, .impAndL d => .impAndL d.toG4ip
  | _, .impOrL d => .impOrL d.toG4ip
  | _, .impR d => .impR d.toG4ip
  | _, .impImpL d₁ d₂ => .impImpL d₁.toG4ip d₂.toG4ip
  | _, .weakL φ d => d.toG4ip.weakL φ
  | _, .weakR φ d => d.toG4ip.weakR φ

theorem g4wProves_iff_g4ipProves (S : ModalSequent P) : G4wProves S ↔ G4ipProves S := by
  simp only [g4wProves_iff, g4ipProves_iff]
  exact ⟨fun ⟨d⟩ ↦ ⟨d.toG4ip⟩, fun ⟨d⟩ ↦ ⟨d.toG4w⟩⟩

/-- Derivations in the auxiliary weakening-free modal calculus
$\mathbf{G4iM^w} = \mathbf{G4ip} + M^{\mathrm{seq}}_\Box + (LM\!\to)$ (Section 3.1). -/
inductive G4iMwDeriv {P : Type u} : ModalSequent P → Type u where
  /-- Axiom rule `Ax`. -/
  | ax (p : P) (Γ : Multiset (IntModalFormula P)) : G4iMwDeriv ⟨.var p ::ₘ Γ, {.var p}⟩
  /-- Left falsum rule `L⊥`. -/
  | botL (Γ Δ : Multiset (IntModalFormula P)) (hΔ : Δ.card ≤ 1) : G4iMwDeriv ⟨.bot ::ₘ Γ, Δ⟩
  /-- Left conjunction rule `L∧`. -/
  | andL {Γ Δ} {φ ψ : IntModalFormula P} :
      G4iMwDeriv ⟨φ ::ₘ ψ ::ₘ Γ, Δ⟩ → G4iMwDeriv ⟨φ.and ψ ::ₘ Γ, Δ⟩
  /-- Right conjunction rule `R∧`. -/
  | andR {Γ} {φ ψ : IntModalFormula P} :
      G4iMwDeriv ⟨Γ, {φ}⟩ → G4iMwDeriv ⟨Γ, {ψ}⟩ → G4iMwDeriv ⟨Γ, {φ.and ψ}⟩
  /-- Left disjunction rule `L∨`. -/
  | orL {Γ Δ} {φ ψ : IntModalFormula P} :
      G4iMwDeriv ⟨φ ::ₘ Γ, Δ⟩ → G4iMwDeriv ⟨ψ ::ₘ Γ, Δ⟩ → G4iMwDeriv ⟨φ.or ψ ::ₘ Γ, Δ⟩
  /-- First right disjunction rule `R∨₀`. -/
  | orR₀ {Γ} (φ ψ : IntModalFormula P) : G4iMwDeriv ⟨Γ, {φ}⟩ → G4iMwDeriv ⟨Γ, {φ.or ψ}⟩
  /-- Second right disjunction rule `R∨₁`. -/
  | orR₁ {Γ} (φ ψ : IntModalFormula P) : G4iMwDeriv ⟨Γ, {ψ}⟩ → G4iMwDeriv ⟨Γ, {φ.or ψ}⟩
  /-- Left implication with atomic antecedent `Lp→`. -/
  | impAtomL (p : P) {Γ Δ} {ψ : IntModalFormula P} :
      G4iMwDeriv ⟨.var p ::ₘ ψ ::ₘ Γ, Δ⟩ →
        G4iMwDeriv ⟨.var p ::ₘ (IntModalFormula.var p).imp ψ ::ₘ Γ, Δ⟩
  /-- Left implication with conjunctive antecedent `L∧→`. -/
  | impAndL {Γ Δ} {φ₁ φ₂ ψ : IntModalFormula P} :
      G4iMwDeriv ⟨φ₁.imp (φ₂.imp ψ) ::ₘ Γ, Δ⟩ → G4iMwDeriv ⟨(φ₁.and φ₂).imp ψ ::ₘ Γ, Δ⟩
  /-- Left implication with disjunctive antecedent `L∨→`. -/
  | impOrL {Γ Δ} {φ₁ φ₂ ψ : IntModalFormula P} :
      G4iMwDeriv ⟨φ₁.imp ψ ::ₘ φ₂.imp ψ ::ₘ Γ, Δ⟩ → G4iMwDeriv ⟨(φ₁.or φ₂).imp ψ ::ₘ Γ, Δ⟩
  /-- Right implication rule `R→`. -/
  | impR {Γ} {φ ψ : IntModalFormula P} : G4iMwDeriv ⟨φ ::ₘ Γ, {ψ}⟩ → G4iMwDeriv ⟨Γ, {φ.imp ψ}⟩
  /-- Left implication with implicational antecedent `L→→`. -/
  | impImpL {Γ Δ} {φ₁ φ₂ ψ : IntModalFormula P} :
      G4iMwDeriv ⟨φ₂.imp ψ ::ₘ Γ, {φ₁.imp φ₂}⟩ → G4iMwDeriv ⟨ψ ::ₘ Γ, Δ⟩ →
        G4iMwDeriv ⟨(φ₁.imp φ₂).imp ψ ::ₘ Γ, Δ⟩
  /-- Monotone modal rule `M^{seq}_□` with built-in left weakening. -/
  | modalSeq (Γ : Multiset (IntModalFormula P)) {φ ψ : IntModalFormula P} :
      G4iMwDeriv ⟨{φ}, {ψ}⟩ → G4iMwDeriv ⟨.box φ ::ₘ Γ, {.box ψ}⟩
  /-- Modal implication left rule `LM→`. -/
  | impModalL {Γ Δ} {φ ψ θ : IntModalFormula P} :
      G4iMwDeriv ⟨{φ}, {ψ}⟩ → G4iMwDeriv ⟨.box φ ::ₘ θ ::ₘ Γ, Δ⟩ →
        G4iMwDeriv ⟨.box φ ::ₘ (IntModalFormula.box ψ).imp θ ::ₘ Γ, Δ⟩

/-- Sequent provability predicate for $\mathbf{G4iM^w}$. -/
def G4iMwProves (S : ModalSequent P) : Prop := Nonempty (G4iMwDeriv S)
lemma g4iMwProves_def (S : ModalSequent P) : G4iMwProves S = Nonempty (G4iMwDeriv S) := by rfl
@[simp, grind =] lemma g4iMwProves_iff {S : ModalSequent P} :
    G4iMwProves S ↔ Nonempty (G4iMwDeriv S) := by rfl

/-- Derivations in the terminating single-conclusion sequent calculus
$\mathbf{G4iM} = \mathbf{G4w} + (M) + (LM\!\to)$ (Section 3). -/
inductive G4iMDeriv {P : Type u} : ModalSequent P → Type u where
  /-- Axiom rule `Ax`. -/
  | ax (p : P) (Γ : Multiset (IntModalFormula P)) : G4iMDeriv ⟨.var p ::ₘ Γ, {.var p}⟩
  /-- Left falsum rule `L⊥`. -/
  | botL (Γ Δ : Multiset (IntModalFormula P)) (hΔ : Δ.card ≤ 1) : G4iMDeriv ⟨.bot ::ₘ Γ, Δ⟩
  /-- Left conjunction rule `L∧`. -/
  | andL {Γ Δ} {φ ψ : IntModalFormula P} :
      G4iMDeriv ⟨φ ::ₘ ψ ::ₘ Γ, Δ⟩ → G4iMDeriv ⟨φ.and ψ ::ₘ Γ, Δ⟩
  /-- Right conjunction rule `R∧`. -/
  | andR {Γ} {φ ψ : IntModalFormula P} :
      G4iMDeriv ⟨Γ, {φ}⟩ → G4iMDeriv ⟨Γ, {ψ}⟩ → G4iMDeriv ⟨Γ, {φ.and ψ}⟩
  /-- Left disjunction rule `L∨`. -/
  | orL {Γ Δ} {φ ψ : IntModalFormula P} :
      G4iMDeriv ⟨φ ::ₘ Γ, Δ⟩ → G4iMDeriv ⟨ψ ::ₘ Γ, Δ⟩ → G4iMDeriv ⟨φ.or ψ ::ₘ Γ, Δ⟩
  /-- First right disjunction rule `R∨₀`. -/
  | orR₀ {Γ} (φ ψ : IntModalFormula P) : G4iMDeriv ⟨Γ, {φ}⟩ → G4iMDeriv ⟨Γ, {φ.or ψ}⟩
  /-- Second right disjunction rule `R∨₁`. -/
  | orR₁ {Γ} (φ ψ : IntModalFormula P) : G4iMDeriv ⟨Γ, {ψ}⟩ → G4iMDeriv ⟨Γ, {φ.or ψ}⟩
  /-- Left implication with atomic antecedent `Lp→`. -/
  | impAtomL (p : P) {Γ Δ} {ψ : IntModalFormula P} :
      G4iMDeriv ⟨.var p ::ₘ ψ ::ₘ Γ, Δ⟩ →
        G4iMDeriv ⟨.var p ::ₘ (IntModalFormula.var p).imp ψ ::ₘ Γ, Δ⟩
  /-- Left implication with conjunctive antecedent `L∧→`. -/
  | impAndL {Γ Δ} {φ₁ φ₂ ψ : IntModalFormula P} :
      G4iMDeriv ⟨φ₁.imp (φ₂.imp ψ) ::ₘ Γ, Δ⟩ → G4iMDeriv ⟨(φ₁.and φ₂).imp ψ ::ₘ Γ, Δ⟩
  /-- Left implication with disjunctive antecedent `L∨→`. -/
  | impOrL {Γ Δ} {φ₁ φ₂ ψ : IntModalFormula P} :
      G4iMDeriv ⟨φ₁.imp ψ ::ₘ φ₂.imp ψ ::ₘ Γ, Δ⟩ → G4iMDeriv ⟨(φ₁.or φ₂).imp ψ ::ₘ Γ, Δ⟩
  /-- Right implication rule `R→`. -/
  | impR {Γ} {φ ψ : IntModalFormula P} : G4iMDeriv ⟨φ ::ₘ Γ, {ψ}⟩ → G4iMDeriv ⟨Γ, {φ.imp ψ}⟩
  /-- Left implication with implicational antecedent `L→→`. -/
  | impImpL {Γ Δ} {φ₁ φ₂ ψ : IntModalFormula P} :
      G4iMDeriv ⟨φ₂.imp ψ ::ₘ Γ, {φ₁.imp φ₂}⟩ → G4iMDeriv ⟨ψ ::ₘ Γ, Δ⟩ →
        G4iMDeriv ⟨(φ₁.imp φ₂).imp ψ ::ₘ Γ, Δ⟩
  /-- Explicit left weakening rule `Lw`. -/
  | weakL {Γ Δ} (φ : IntModalFormula P) : G4iMDeriv ⟨Γ, Δ⟩ → G4iMDeriv ⟨φ ::ₘ Γ, Δ⟩
  /-- Explicit right weakening rule `Rw`. -/
  | weakR {Γ} (φ : IntModalFormula P) : G4iMDeriv ⟨Γ, 0⟩ → G4iMDeriv ⟨Γ, {φ}⟩
  /-- Monotone modal rule `M`. -/
  | modal {φ ψ : IntModalFormula P} : G4iMDeriv ⟨{φ}, {ψ}⟩ → G4iMDeriv ⟨{.box φ}, {.box ψ}⟩
  /-- Modal implication left rule `LM→`. -/
  | impModalL {Γ Δ} {φ ψ θ : IntModalFormula P} :
      G4iMDeriv ⟨{φ}, {ψ}⟩ → G4iMDeriv ⟨.box φ ::ₘ θ ::ₘ Γ, Δ⟩ →
        G4iMDeriv ⟨.box φ ::ₘ (IntModalFormula.box ψ).imp θ ::ₘ Γ, Δ⟩

/-- Sequent provability predicate for $\mathbf{G4iM}$. -/
def G4iMProves (S : ModalSequent P) : Prop := Nonempty (G4iMDeriv S)
lemma g4iMProves_def (S : ModalSequent P) : G4iMProves S = Nonempty (G4iMDeriv S) := by rfl
@[simp, grind =] lemma g4iMProves_iff {S : ModalSequent P} :
    G4iMProves S ↔ Nonempty (G4iMDeriv S) := by rfl

/-- Proof height of a $\mathbf{G4iM}$ derivation. -/
def G4iMDeriv.height : {S : ModalSequent P} → G4iMDeriv S → ℕ
  | _, .ax _ _ | _, .botL _ _ _ => 0
  | _, .andL d | _, .orR₀ _ _ d | _, .orR₁ _ _ d | _, .impAtomL _ d | _, .impAndL d
  | _, .impOrL d | _, .impR d | _, .weakL _ d | _, .weakR _ d | _, .modal d => d.height + 1
  | _, .andR d₁ d₂ | _, .orL d₁ d₂ | _, .impImpL d₁ d₂ | _, .impModalL d₁ d₂ =>
      max d₁.height d₂.height + 1

/-- Node count of a $\mathbf{G4iM}$ derivation. -/
def G4iMDeriv.size : {S : ModalSequent P} → G4iMDeriv S → ℕ
  | _, .ax _ _ | _, .botL _ _ _ => 1
  | _, .andL d | _, .orR₀ _ _ d | _, .orR₁ _ _ d | _, .impAtomL _ d | _, .impAndL d
  | _, .impOrL d | _, .impR d | _, .weakL _ d | _, .weakR _ d | _, .modal d => d.size + 1
  | _, .andR d₁ d₂ | _, .orL d₁ d₂ | _, .impImpL d₁ d₂ | _, .impModalL d₁ d₂ =>
      d₁.size + d₂.size + 1

lemma G4iMDeriv.size_pos {S : ModalSequent P} (d : G4iMDeriv S) : 1 ≤ d.size := by
  cases d <;> simp [size]

/-- Inclusion of $\mathbf{G4w}$ derivations into $\mathbf{G4iM}$. -/
def G4wDeriv.toG4iM : {S : ModalSequent P} → G4wDeriv S → G4iMDeriv S
  | _, .ax p Γ => .ax p Γ
  | _, .botL Γ Δ hΔ => .botL Γ Δ hΔ
  | _, .andL d => .andL d.toG4iM
  | _, .andR d₁ d₂ => .andR d₁.toG4iM d₂.toG4iM
  | _, .orL d₁ d₂ => .orL d₁.toG4iM d₂.toG4iM
  | _, .orR₀ φ ψ d => .orR₀ φ ψ d.toG4iM
  | _, .orR₁ φ ψ d => .orR₁ φ ψ d.toG4iM
  | _, .impAtomL p d => .impAtomL p d.toG4iM
  | _, .impAndL d => .impAndL d.toG4iM
  | _, .impOrL d => .impOrL d.toG4iM
  | _, .impR d => .impR d.toG4iM
  | _, .impImpL d₁ d₂ => .impImpL d₁.toG4iM d₂.toG4iM
  | _, .weakL φ d => .weakL φ d.toG4iM
  | _, .weakR φ d => .weakR φ d.toG4iM

/-- Iterated left weakening along a formula list in $\mathbf{G4iM}$. -/
def G4iMDeriv.weakLList {Γ Δ : Multiset (IntModalFormula P)} :
    (l : List (IntModalFormula P)) → G4iMDeriv ⟨Γ, Δ⟩ → G4iMDeriv ⟨Multiset.ofList l + Γ, Δ⟩
  | [], d => by simpa using d
  | χ :: l, d => by
    rw [← Multiset.cons_coe, Multiset.cons_add]
    exact G4iMDeriv.weakL χ (G4iMDeriv.weakLList l d)

/-- Inclusion of $\mathbf{G4iM^w}$ derivations into $\mathbf{G4iM}$ (expanding
$M^{\mathrm{seq}}_\Box$ via $(M)$ and iterated $(Lw)$). -/
noncomputable def G4iMwDeriv.toG4iM : {S : ModalSequent P} → G4iMwDeriv S → G4iMDeriv S
  | _, .ax p Γ => .ax p Γ
  | _, .botL Γ Δ hΔ => .botL Γ Δ hΔ
  | _, .andL d => .andL d.toG4iM
  | _, .andR d₁ d₂ => .andR d₁.toG4iM d₂.toG4iM
  | _, .orL d₁ d₂ => .orL d₁.toG4iM d₂.toG4iM
  | _, .orR₀ φ ψ d => .orR₀ φ ψ d.toG4iM
  | _, .orR₁ φ ψ d => .orR₁ φ ψ d.toG4iM
  | _, .impAtomL p d => .impAtomL p d.toG4iM
  | _, .impAndL d => .impAndL d.toG4iM
  | _, .impOrL d => .impOrL d.toG4iM
  | _, .impR d => .impR d.toG4iM
  | _, .impImpL d₁ d₂ => .impImpL d₁.toG4iM d₂.toG4iM
  | _, .modalSeq Γ (φ := φ) d => by
    have hm := G4iMDeriv.weakLList Γ.toList (.modal d.toG4iM)
    rwa [Multiset.coe_toList, add_comm Γ {.box φ}, Multiset.singleton_add] at hm
  | _, .impModalL d₁ d₂ => .impModalL d₁.toG4iM d₂.toG4iM

theorem G4iMDeriv.isSingleConclusion {S : ModalSequent P} (d : G4iMDeriv S) :
    S.IsSingleConclusion := by
  induction d with
  | ax _ _ | andR _ _ | orR₀ _ _ _ | orR₁ _ _ _ | impR _ | weakR _ _ | modal _ => simp
  | botL _ _ hΔ => exact ModalSequent.isSingleConclusion_iff.mpr hΔ
  | andL _ ih | orL _ _ ih _ | impAtomL _ _ ih | impAndL _ ih | impOrL _ ih
  | impImpL _ _ _ ih | weakL _ _ ih | impModalL _ _ _ ih =>
    simpa only [ModalSequent.isSingleConclusion_iff] using ih

theorem G4wDeriv.isSingleConclusion {S : ModalSequent P} (d : G4wDeriv S) :
    S.IsSingleConclusion := d.toG4iM.isSingleConclusion

theorem G4ipDeriv.isSingleConclusion {S : ModalSequent P} (d : G4ipDeriv S) :
    S.IsSingleConclusion := d.toG4w.isSingleConclusion

theorem G4iMwDeriv.isSingleConclusion {S : ModalSequent P} (d : G4iMwDeriv S) :
    S.IsSingleConclusion := d.toG4iM.isSingleConclusion

/-- Premise sequents of the last rule of a $\mathbf{G4iM}$ derivation. -/
def G4iMDeriv.premises {S : ModalSequent P} : G4iMDeriv S → List (ModalSequent P)
  | .ax _ _ | .botL _ _ _ => []
  | @G4iMDeriv.andL _ Γ Δ φ ψ _ => [⟨φ ::ₘ ψ ::ₘ Γ, Δ⟩]
  | @G4iMDeriv.andR _ Γ φ ψ _ _ => [⟨Γ, {φ}⟩, ⟨Γ, {ψ}⟩]
  | @G4iMDeriv.orL _ Γ Δ φ ψ _ _ => [⟨φ ::ₘ Γ, Δ⟩, ⟨ψ ::ₘ Γ, Δ⟩]
  | @G4iMDeriv.orR₀ _ Γ φ _ _ => [⟨Γ, {φ}⟩]
  | @G4iMDeriv.orR₁ _ Γ _ ψ _ => [⟨Γ, {ψ}⟩]
  | @G4iMDeriv.impAtomL _ p Γ Δ ψ _ => [⟨.var p ::ₘ ψ ::ₘ Γ, Δ⟩]
  | @G4iMDeriv.impAndL _ Γ Δ φ₁ φ₂ ψ _ => [⟨φ₁.imp (φ₂.imp ψ) ::ₘ Γ, Δ⟩]
  | @G4iMDeriv.impOrL _ Γ Δ φ₁ φ₂ ψ _ => [⟨φ₁.imp ψ ::ₘ φ₂.imp ψ ::ₘ Γ, Δ⟩]
  | @G4iMDeriv.impR _ Γ φ ψ _ => [⟨φ ::ₘ Γ, {ψ}⟩]
  | @G4iMDeriv.impImpL _ Γ Δ φ₁ φ₂ ψ _ _ => [⟨φ₂.imp ψ ::ₘ Γ, {φ₁.imp φ₂}⟩, ⟨ψ ::ₘ Γ, Δ⟩]
  | @G4iMDeriv.weakL _ Γ Δ _ _ => [⟨Γ, Δ⟩]
  | @G4iMDeriv.weakR _ Γ _ _ => [⟨Γ, 0⟩]
  | @G4iMDeriv.modal _ φ ψ _ => [⟨{φ}, {ψ}⟩]
  | @G4iMDeriv.impModalL _ Γ Δ φ ψ θ _ _ => [⟨{φ}, {ψ}⟩, ⟨.box φ ::ₘ θ ::ₘ Γ, Δ⟩]

/-- Premise sequents of the last rule of a $\mathbf{G4w}$ derivation. -/
def G4wDeriv.premises {S : ModalSequent P} (d : G4wDeriv S) : List (ModalSequent P) :=
  d.toG4iM.premises

/-- Premise sequents of the last rule of a $\mathbf{G4ip}$ derivation. -/
def G4ipDeriv.premises {S : ModalSequent P} (d : G4ipDeriv S) : List (ModalSequent P) :=
  d.toG4w.premises

/-- Premise sequents of the last rule of a $\mathbf{G4iM^w}$ derivation. -/
def G4iMwDeriv.premises {S : ModalSequent P} : G4iMwDeriv S → List (ModalSequent P)
  | .ax _ _ | .botL _ _ _ => []
  | @G4iMwDeriv.andL _ Γ Δ φ ψ _ => [⟨φ ::ₘ ψ ::ₘ Γ, Δ⟩]
  | @G4iMwDeriv.andR _ Γ φ ψ _ _ => [⟨Γ, {φ}⟩, ⟨Γ, {ψ}⟩]
  | @G4iMwDeriv.orL _ Γ Δ φ ψ _ _ => [⟨φ ::ₘ Γ, Δ⟩, ⟨ψ ::ₘ Γ, Δ⟩]
  | @G4iMwDeriv.orR₀ _ Γ φ _ _ => [⟨Γ, {φ}⟩]
  | @G4iMwDeriv.orR₁ _ Γ _ ψ _ => [⟨Γ, {ψ}⟩]
  | @G4iMwDeriv.impAtomL _ p Γ Δ ψ _ => [⟨.var p ::ₘ ψ ::ₘ Γ, Δ⟩]
  | @G4iMwDeriv.impAndL _ Γ Δ φ₁ φ₂ ψ _ => [⟨φ₁.imp (φ₂.imp ψ) ::ₘ Γ, Δ⟩]
  | @G4iMwDeriv.impOrL _ Γ Δ φ₁ φ₂ ψ _ => [⟨φ₁.imp ψ ::ₘ φ₂.imp ψ ::ₘ Γ, Δ⟩]
  | @G4iMwDeriv.impR _ Γ φ ψ _ => [⟨φ ::ₘ Γ, {ψ}⟩]
  | @G4iMwDeriv.impImpL _ Γ Δ φ₁ φ₂ ψ _ _ => [⟨φ₂.imp ψ ::ₘ Γ, {φ₁.imp φ₂}⟩, ⟨ψ ::ₘ Γ, Δ⟩]
  | @G4iMwDeriv.modalSeq _ _ φ ψ _ => [⟨{φ}, {ψ}⟩]
  | @G4iMwDeriv.impModalL _ Γ Δ φ ψ θ _ _ => [⟨{φ}, {ψ}⟩, ⟨.box φ ::ₘ θ ::ₘ Γ, Δ⟩]

theorem G4iMDeriv.signedVars_premises {S : ModalSequent P} (c : Polarity) (d : G4iMDeriv S) :
    ∀ T ∈ d.premises, T.signedVars c ⊆ S.signedVars c := by
  cases d <;> intro T hT <;>
    simp only [premises, List.mem_cons, List.not_mem_nil, or_false] at hT <;>
    rcases hT with rfl | rfl <;> intro p hp <;>
    simp only [ModalSequent.signedVars_def, IntModalFormula.multisetSignedVars_zero,
      IntModalFormula.multisetSignedVars_cons, IntModalFormula.multisetSignedVars_singleton,
      IntModalFormula.signedVars_and, IntModalFormula.signedVars_or, IntModalFormula.signedVars_imp,
      IntModalFormula.signedVars_box, Polarity.dual_dual, Set.mem_union,
      Set.mem_empty_iff_false, or_false] at hp ⊢ <;>
    tauto

theorem G4wDeriv.signedVars_premises {S : ModalSequent P} (c : Polarity) (d : G4wDeriv S) :
    ∀ T ∈ d.premises, T.signedVars c ⊆ S.signedVars c := d.toG4iM.signedVars_premises c

theorem G4iMDeriv.weightLT_premises {S : ModalSequent P} (d : G4iMDeriv S) :
    ∀ T ∈ d.premises, ModalSequent.WeightLT T S := by
  cases d with
  | ax _ _ | botL _ _ _ => simp [premises]
  | @andL Γ Δ φ ψ _ =>
    have := IntModalFormula.weight_pos φ; have := IntModalFormula.weight_pos ψ
    simpa [premises] using weightLT_mk (by
      simpa [Multiset.cons_add] using
        weightLT_cons₂ (X := Γ + Δ) (by simp; omega) (by simp; omega))
  | @andR Γ φ ψ _ _ =>
    have := IntModalFormula.weight_pos φ; have := IntModalFormula.weight_pos ψ
    intro T hT
    rcases List.mem_cons.mp hT with rfl | hT'
    · exact weightLT_singleton_succ Γ (by simp; omega)
    · rw [List.mem_singleton.mp hT']; exact weightLT_singleton_succ Γ (by simp; omega)
  | @orL Γ Δ φ ψ _ _ =>
    have := IntModalFormula.weight_pos φ; have := IntModalFormula.weight_pos ψ
    intro T hT
    rcases List.mem_cons.mp hT with rfl | hT'
    · exact weightLT_mk (by
        simpa [Multiset.cons_add] using weightLT_cons₁ (X := Γ + Δ) (by simp; omega))
    · rw [List.mem_singleton.mp hT']; exact weightLT_mk (by
        simpa [Multiset.cons_add] using weightLT_cons₁ (X := Γ + Δ) (by simp; omega))
  | @orR₀ Γ φ ψ _ =>
    have := IntModalFormula.weight_pos ψ
    simpa [premises] using weightLT_singleton_succ Γ (by simp; omega)
  | @orR₁ Γ φ ψ _ =>
    have := IntModalFormula.weight_pos φ
    simpa [premises] using weightLT_singleton_succ Γ (by simp; omega)
  | @impAtomL p Γ Δ ψ _ =>
    have := IntModalFormula.weight_pos ψ
    simpa [premises] using weightLT_mk (by
      simpa [Multiset.cons_add, Multiset.cons_swap] using
        weightLT_cons₁ (ψ := ψ) (φ := (IntModalFormula.var p).imp ψ)
          (X := .var p ::ₘ Γ + Δ) (by simp; omega))
  | @impAndL Γ Δ φ₁ φ₂ ψ _ =>
    simpa [premises] using weightLT_mk (by
      simpa [Multiset.cons_add] using weightLT_cons₁ (X := Γ + Δ) (by simp; omega))
  | @impOrL Γ Δ φ₁ φ₂ ψ _ =>
    have := IntModalFormula.weight_pos φ₁; have := IntModalFormula.weight_pos φ₂
    simpa [premises] using weightLT_mk (by
      simpa [Multiset.cons_add] using
        weightLT_cons₂ (X := Γ + Δ) (by simp; omega) (by simp; omega))
  | @impR Γ φ ψ _ =>
    have := IntModalFormula.weight_pos φ; have := IntModalFormula.weight_pos ψ
    simpa [premises] using weightLT_mk (by
      have hlt := weightLT_cons₂ (ψ₁ := φ) (ψ₂ := ψ) (φ := φ.imp ψ) (X := Γ)
        (by simp; omega) (by simp; omega)
      rwa [add_comm (φ ::ₘ Γ) {ψ}, Multiset.singleton_add, Multiset.cons_swap,
        add_comm Γ {φ.imp ψ}, Multiset.singleton_add])
  | @impImpL Γ Δ φ₁ φ₂ ψ _ _ =>
    have := IntModalFormula.weight_pos φ₁; have := IntModalFormula.weight_pos φ₂
    have := IntModalFormula.weight_pos ψ
    intro T hT
    rcases List.mem_cons.mp hT with rfl | hT'
    · refine weightLT_mk ?_
      have hrep := IntModalFormula.isDershowitzMannaLT_of_replace (X := Γ)
        (Y := φ₂.imp ψ ::ₘ {φ₁.imp φ₂}) (Z := {(φ₁.imp φ₂).imp ψ} + Δ) (by simp)
        (fun y hy ↦ ⟨(φ₁.imp φ₂).imp ψ, by simp, by
          rcases Multiset.mem_cons.mp hy with rfl | hy'
          · simp; omega
          · rw [Multiset.mem_singleton.mp hy']; simp; omega⟩)
      have hL : (φ₂.imp ψ ::ₘ Γ) + {φ₁.imp φ₂} = Γ + (φ₂.imp ψ ::ₘ {φ₁.imp φ₂}) := by
        rw [Multiset.cons_add, add_comm Γ (φ₂.imp ψ ::ₘ {φ₁.imp φ₂}), Multiset.cons_add,
          add_comm Γ {φ₁.imp φ₂}]
      have hR : ((φ₁.imp φ₂).imp ψ ::ₘ Γ) + Δ = Γ + ({(φ₁.imp φ₂).imp ψ} + Δ) := by
        rw [Multiset.singleton_add, Multiset.cons_add, Multiset.add_cons, add_comm Γ Δ]
      rwa [hL, hR]
    · rw [List.mem_singleton.mp hT']
      exact weightLT_mk (by
        simpa [Multiset.cons_add] using weightLT_cons₁ (X := Γ + Δ) (by simp; omega))
  | @weakL Γ Δ φ _ =>
    simpa [premises] using weightLT_mk (by
      simpa [Multiset.cons_add] using IntModalFormula.isDershowitzMannaLT_self_cons φ (Γ + Δ))
  | @weakR Γ φ _ =>
    simpa [premises] using weightLT_mk (by
      have hlt := IntModalFormula.isDershowitzMannaLT_self_cons φ Γ
      rwa [add_zero, add_comm Γ {φ}, Multiset.singleton_add])
  | @modal φ ψ _ =>
    simpa [premises] using weightLT_modalSeq (0 : Multiset (IntModalFormula P)) φ ψ
  | @impModalL Γ Δ φ ψ θ _ _ =>
    have := IntModalFormula.weight_pos ψ; have := IntModalFormula.weight_pos θ
    intro T hT
    rcases List.mem_cons.mp hT with rfl | hT'
    · refine weightLT_mk ?_
      have hrep := IntModalFormula.isDershowitzMannaLT_of_replace (X := 0) (Y := φ ::ₘ {ψ})
        (Z := IntModalFormula.box φ ::ₘ (IntModalFormula.box ψ).imp θ ::ₘ (Γ + Δ)) (by simp)
        (fun y hy ↦ by
          rcases Multiset.mem_cons.mp hy with hy1 | hy'
          · subst hy1; exact ⟨IntModalFormula.box y, by simp, by simp⟩
          · rw [Multiset.mem_singleton.mp hy']
            exact ⟨(IntModalFormula.box ψ).imp θ, by simp, by simp; omega⟩)
      have hL : ({φ} : Multiset (IntModalFormula P)) + {ψ} = 0 + (φ ::ₘ {ψ}) := by
        simp [Multiset.singleton_add]
      have hR : (IntModalFormula.box φ ::ₘ (IntModalFormula.box ψ).imp θ ::ₘ Γ) + Δ =
          0 + (IntModalFormula.box φ ::ₘ (IntModalFormula.box ψ).imp θ ::ₘ (Γ + Δ)) := by
        simp [Multiset.cons_add]
      rwa [hL, hR]
    · rw [List.mem_singleton.mp hT']
      exact weightLT_mk (by
        simpa [Multiset.cons_add, Multiset.cons_swap] using
          weightLT_cons₁ (ψ := θ) (φ := (IntModalFormula.box ψ).imp θ)
            (X := .box φ ::ₘ Γ + Δ) (by simp; omega))

theorem G4wDeriv.weightLT_premises {S : ModalSequent P} (d : G4wDeriv S) :
    ∀ T ∈ d.premises, ModalSequent.WeightLT T S := d.toG4iM.weightLT_premises

theorem G4ipDeriv.weightLT_premises {S : ModalSequent P} (d : G4ipDeriv S) :
    ∀ T ∈ d.premises, ModalSequent.WeightLT T S := d.toG4w.weightLT_premises

theorem G4iMwDeriv.weightLT_premises {S : ModalSequent P} (d : G4iMwDeriv S) :
    ∀ T ∈ d.premises, ModalSequent.WeightLT T S := by
  cases d with
  | ax p Γ => exact (G4iMDeriv.ax p Γ).weightLT_premises
  | botL Γ Δ hΔ => exact (G4iMDeriv.botL Γ Δ hΔ).weightLT_premises
  | andL d => exact (G4iMDeriv.andL d.toG4iM).weightLT_premises
  | andR d₁ d₂ => exact (G4iMDeriv.andR d₁.toG4iM d₂.toG4iM).weightLT_premises
  | orL d₁ d₂ => exact (G4iMDeriv.orL d₁.toG4iM d₂.toG4iM).weightLT_premises
  | orR₀ φ ψ d => exact (G4iMDeriv.orR₀ φ ψ d.toG4iM).weightLT_premises
  | orR₁ φ ψ d => exact (G4iMDeriv.orR₁ φ ψ d.toG4iM).weightLT_premises
  | impAtomL p d => exact (G4iMDeriv.impAtomL p d.toG4iM).weightLT_premises
  | impAndL d => exact (G4iMDeriv.impAndL d.toG4iM).weightLT_premises
  | impOrL d => exact (G4iMDeriv.impOrL d.toG4iM).weightLT_premises
  | impR d => exact (G4iMDeriv.impR d.toG4iM).weightLT_premises
  | impImpL d₁ d₂ => exact (G4iMDeriv.impImpL d₁.toG4iM d₂.toG4iM).weightLT_premises
  | @modalSeq Γ φ ψ _ => simpa [premises] using weightLT_modalSeq Γ φ ψ
  | impModalL d₁ d₂ => exact (G4iMDeriv.impModalL d₁.toG4iM d₂.toG4iM).weightLT_premises

end Calculi

end

end Papers.arxiv_2208_04607
