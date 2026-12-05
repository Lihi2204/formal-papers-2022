module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aldo Figallo-Orellano, Juan Sebastian
   Slagter, "Paraconsistent models of Zermelo-Fraenkel set theory", arXiv:2210.08070,
   https://arxiv.org/abs/2210.08070, DOI: https://doi.org/10.1215/00294527-2025-0022. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_08070.ZFCAxioms
public import PaperLib.Logic.NonClassical.Paraconsistent.Calculus

/-!
# Paraconsistent Models of $ZFC_\omega$, $ZFC_{\omega, n}$, and $ZFC_{\omega, \infty}$

This module formalizes the first-order paraconsistent Zermelo-Fraenkel set theories $ZFC_\omega$,
$ZFC_{\omega, n}$, and $ZFC_{\omega, \infty}$, first-order soundness over Leibniz models, main
validity theorems (`leibniz_models_zfcOmega`, `leibniz_models_zfcOmegaN`,
`leibniz_models_zfcOmegaInfty`, and their conditional literal counterparts), failure of Unrestricted
Comprehension, Boolean saturation overrides (`saturatedBooleanOverride`), and concrete non-explosive
dialetheic models validating both positive and literal formulations of $ZFC_\omega$ under standard
Lean axioms.

## Main declarations

- `shiftFormula`, `foFoldOrFin`, `foGodelSchema`, `FOComegaProvable`, `FOComegaNProvable`,
  `FOComegaInftyProvable`, `FOComegaProvable.models_close`, `FOComegaProvable.models_of_leibniz`,
  `FOComegaNProvable.models_of_leibniz`, `FOComegaInftyProvable.models_of_leibniz`.
- `leibniz_models_zfcOmega_axioms`, `leibniz_models_zfcOmega`,
  `leibniz_models_zfcOmegaLiteral_of_neg_eq_self_bot`, `leibniz_models_zfcOmegaN`,
  `leibniz_models_zfcOmegaInfty`.
- `comprehensionSchema`, `eval_comprehension_instance_eq_bot`,
  `not_models_comprehension_instance`, `not_provable_comprehensionParadoxSentence_zfcOmega`.
- `saturatedBooleanOverride`, `saturatedBooleanOverride_isLeibniz`,
  `m3StandardValuation_zfcOmega_paraconsistent_witness`, `paraconsistentLiteralZFCValuation`,
  `paraconsistentLiteralZFCValuation_models_literal_zfcOmega`,
  `exists_paraconsistent_literal_zfcOmega_model`.

## Source correspondence

All references point to `main.tex` (lines 482–516 and 575–727):
- Definition 5.1 (lines 485–516): `FOComegaProvable`, `FOComegaNProvable`,
  `FOComegaInftyProvable`.
- Lines 707–719 (Theorem 5.7 and Corollary 5.8): `leibniz_models_zfcOmega`,
  `leibniz_models_zfcOmegaLiteral_of_neg_eq_self_bot`, `leibniz_models_zfcOmegaN`,
  `leibniz_models_zfcOmegaInfty`, and concrete dialetheic witnesses
  `m3StandardValuation_zfcOmega_paraconsistent_witness`,
  `exists_paraconsistent_literal_zfcOmega_model`.
- Line 725 (Unrestricted Comprehension): `comprehensionSchema`,
  `eval_comprehension_instance_eq_bot`, `not_provable_comprehensionParadoxSentence_zfcOmega`.
-/

universe u v

public section

namespace Papers.arxiv_2210_08070

open Paraconsistent Forcing Forcing.BVSet SetFormula

/-! ### 1. First-Order Calculi for $C_\omega$, $C_{\omega, n}$, and $C_{\omega, \infty}$ -/

/-- Shift all free De Bruijn variables of `ψ : SetFormula P k` up by one outer binder. -/
def shiftFormula {P : Type u} {k : ℕ} (ψ : SetFormula P k) : SetFormula P (k + 1) :=
  ψ.subst fun i ↦ (SetTerm.bvar i).shift

/-- Definitional characterization of `shiftFormula`. -/
theorem shiftFormula_def {P : Type u} {k : ℕ} (ψ : SetFormula P k) :
    shiftFormula ψ = ψ.subst fun i ↦ (SetTerm.bvar i).shift := by rfl

/-- Closing `shiftFormula ψ` under `Fin.cases x ρ` discards the innermost witness `x`. -/
@[simp] theorem close_shiftFormula {P : Type u} {k : ℕ} (x : P) (ρ : Fin k → P)
    (ψ : SetFormula P k) : (shiftFormula ψ).close (Fin.cases x ρ) = ψ.close ρ := by
  rw [shiftFormula_def, close_subst]; rfl

/-- Closing `φ.inst t` under `ρ` extends `ρ` at `0` by `t.eval ρ id`. -/
@[simp] theorem close_inst {P : Type u} {k : ℕ} (ρ : Fin k → P) (t : SetTerm P k)
    (φ : SetFormula P (k + 1)) :
    (φ.inst t).close ρ = φ.close (Fin.cases (t.eval ρ id) ρ) := by
  rw [inst_def, close_subst]; congr 1; funext j; exact Fin.cases rfl (fun _ ↦ rfl) j

/-- Right-nested disjunction over a nonempty finite family of first-order set formulas. -/
def foFoldOrFin {P : Type u} {k : ℕ} :
    ∀ {d : ℕ}, (Fin (d + 1) → SetFormula P k) → SetFormula P k
  | 0, f => f 0
  | _ + 1, f => .or (f 0) (foFoldOrFin fun i ↦ f i.succ)

/-- Singleton finite disjunction `foFoldOrFin` reduces to `f 0`. -/
@[simp] theorem foFoldOrFin_zero {P : Type u} {k : ℕ} (f : Fin 1 → SetFormula P k) :
    foFoldOrFin f = f 0 := by rfl

/-- Recursive step of `foFoldOrFin` on `Fin (d + 2)`. -/
@[simp] theorem foFoldOrFin_succ {P : Type u} {k d : ℕ} (f : Fin (d + 2) → SetFormula P k) :
    foFoldOrFin f = .or (f 0) (foFoldOrFin fun i ↦ f i.succ) := by rfl

/-- First-order `(m + 1)`-chain Gödel disjunction schema in context `k`. -/
def foGodelSchema {P : Type u} {k m : ℕ} (g : Fin (m + 2) → SetFormula P k) : SetFormula P k :=
  foFoldOrFin fun i : Fin (m + 1) ↦ .imp (g i.castSucc) (g i.succ)

/-- Definitional characterization of `foGodelSchema`. -/
theorem foGodelSchema_def {P : Type u} {k m : ℕ} (g : Fin (m + 2) → SetFormula P k) :
    foGodelSchema g = foFoldOrFin fun i : Fin (m + 1) ↦ .imp (g i.castSucc) (g i.succ) := by rfl

/-- First-order Hilbert provability over da Costa's logic $C_\omega$ in signature `{≈, ∈}` from
closed sentence hypotheses `Γ : Set (SetFormula P 0)`. -/
inductive FOComegaProvable {P : Type u} (Γ : Set (SetFormula P 0)) :
    ∀ {k : ℕ}, SetFormula P k → Prop where
  /-- Closed hypothesis rule in context `0`. -/
  | hyp {θ : SetFormula P 0} (h : θ ∈ Γ) : FOComegaProvable Γ θ
  /-- Lifted closed hypothesis rule in context `k`. -/
  | hypLift {k : ℕ} {θ : SetFormula P 0} (h : θ ∈ Γ) : FOComegaProvable Γ (θ.subst Fin.elim0)
  /-- Modus Ponens. -/
  | mp {k : ℕ} {φ ψ : SetFormula P k} :
      FOComegaProvable Γ (.imp φ ψ) → FOComegaProvable Γ φ → FOComegaProvable Γ ψ
  /-- Universal Generalization over closed `Γ`. -/
  | gen {k : ℕ} {φ : SetFormula P (k + 1)} : FOComegaProvable Γ φ → FOComegaProvable Γ (.all φ)
  /-- Axiom `(A1)`: `φ → (ψ → φ)`. -/
  | axA1 {k : ℕ} (φ ψ : SetFormula P k) : FOComegaProvable Γ (.imp φ (.imp ψ φ))
  /-- Axiom `(A2)`: `(φ → (ψ → χ)) → ((φ → ψ) → (φ → χ))`. -/
  | axA2 {k : ℕ} (φ ψ χ : SetFormula P k) :
      FOComegaProvable Γ (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  /-- Axiom `(A3)`: `(φ ∧ ψ) → φ`. -/
  | axA3 {k : ℕ} (φ ψ : SetFormula P k) : FOComegaProvable Γ (.imp (.and φ ψ) φ)
  /-- Axiom `(A4)`: `(φ ∧ ψ) → ψ`. -/
  | axA4 {k : ℕ} (φ ψ : SetFormula P k) : FOComegaProvable Γ (.imp (.and φ ψ) ψ)
  /-- Axiom `(A5)`: `φ → (ψ → (φ ∧ ψ))`. -/
  | axA5 {k : ℕ} (φ ψ : SetFormula P k) : FOComegaProvable Γ (.imp φ (.imp ψ (.and φ ψ)))
  /-- Axiom `(A6)`: `φ → (φ ∨ ψ)`. -/
  | axA6 {k : ℕ} (φ ψ : SetFormula P k) : FOComegaProvable Γ (.imp φ (.or φ ψ))
  /-- Axiom `(A7)`: `ψ → (φ ∨ ψ)`. -/
  | axA7 {k : ℕ} (φ ψ : SetFormula P k) : FOComegaProvable Γ (.imp ψ (.or φ ψ))
  /-- Axiom `(A8)`: `(φ → χ) → ((ψ → χ) → ((φ ∨ ψ) → χ))`. -/
  | axA8 {k : ℕ} (φ ψ χ : SetFormula P k) :
      FOComegaProvable Γ (.imp (.imp φ χ) (.imp (.imp ψ χ) (.imp (.or φ ψ) χ)))
  /-- Axiom `(A9)`: `φ ∨ ¬φ`. -/
  | axA9 {k : ℕ} (φ : SetFormula P k) : FOComegaProvable Γ (.or φ (.neg φ))
  /-- Axiom `(A10)`: `¬¬φ → φ`. -/
  | axA10 {k : ℕ} (φ : SetFormula P k) : FOComegaProvable Γ (.imp (.neg (.neg φ)) φ)
  /-- Equality reflexivity: `t ≈ t`. -/
  | axEqRefl {k : ℕ} (t : SetTerm P k) : FOComegaProvable Γ (.eq t t)
  /-- Leibniz indiscernibility: `(t₁ ≈ t₂ ∧ φ[t₁]) → φ[t₂]`. -/
  | axLeibniz {k : ℕ} (t₁ t₂ : SetTerm P k) (φ : SetFormula P (k + 1)) :
      FOComegaProvable Γ (.imp (.and (.eq t₁ t₂) (φ.inst t₁)) (φ.inst t₂))
  /-- Universal instantiation: `(∀ x, φ(x)) → φ(t)`. -/
  | axAllElim {k : ℕ} (φ : SetFormula P (k + 1)) (t : SetTerm P k) :
      FOComegaProvable Γ (.imp (.all φ) (φ.inst t))
  /-- Existential introduction: `φ(t) → (∃ x, φ(x))`. -/
  | axExIntro {k : ℕ} (φ : SetFormula P (k + 1)) (t : SetTerm P k) :
      FOComegaProvable Γ (.imp (φ.inst t) (.ex φ))
  /-- Universal implication shift: `(∀ x, ψ → φ(x)) → (ψ → ∀ x, φ(x))`. -/
  | axAllImp {k : ℕ} (ψ : SetFormula P k) (φ : SetFormula P (k + 1)) :
      FOComegaProvable Γ (.imp (.all (.imp (shiftFormula ψ) φ)) (.imp ψ (.all φ)))
  /-- Existential elimination: `(∀ x, φ(x) → ψ) → ((∃ x, φ(x)) → ψ)`. -/
  | axExElim {k : ℕ} (φ : SetFormula P (k + 1)) (ψ : SetFormula P k) :
      FOComegaProvable Γ (.imp (.all (.imp φ (shiftFormula ψ))) (.imp (.ex φ) ψ))

/-- First-order Hilbert provability in $C_{\omega, n}$ adjoining `(G_n)`. -/
inductive FOComegaNProvable (n : ℕ) {P : Type u} (Γ : Set (SetFormula P 0)) :
    ∀ {k : ℕ}, SetFormula P k → Prop where
  /-- Inclusion of `FOComegaProvable`. -/
  | base {k : ℕ} {φ : SetFormula P k} : FOComegaProvable Γ φ → FOComegaNProvable n Γ φ
  /-- Modus Ponens in $C_{\omega, n}$. -/
  | mp {k : ℕ} {φ ψ : SetFormula P k} :
      FOComegaNProvable n Γ (.imp φ ψ) → FOComegaNProvable n Γ φ → FOComegaNProvable n Γ ψ
  /-- Universal Generalization in $C_{\omega, n}$. -/
  | gen {k : ℕ} {φ : SetFormula P (k + 1)} :
      FOComegaNProvable n Γ φ → FOComegaNProvable n Γ (.all φ)
  /-- First-order Gödel $n$-chain schema `(G_n)` for `m + 1 = n`. -/
  | axGodel {k m : ℕ} (hm : m + 1 = n) (g : Fin (m + 2) → SetFormula P k) :
      FOComegaNProvable n Γ (foGodelSchema g)

/-- First-order Hilbert provability in $C_{\omega, \infty}$ adjoining prelinearity `(L)`. -/
inductive FOComegaInftyProvable {P : Type u} (Γ : Set (SetFormula P 0)) :
    ∀ {k : ℕ}, SetFormula P k → Prop where
  /-- Inclusion of `FOComegaProvable`. -/
  | base {k : ℕ} {φ : SetFormula P k} : FOComegaProvable Γ φ → FOComegaInftyProvable Γ φ
  /-- Modus Ponens in $C_{\omega, \infty}$. -/
  | mp {k : ℕ} {φ ψ : SetFormula P k} :
      FOComegaInftyProvable Γ (.imp φ ψ) → FOComegaInftyProvable Γ φ →
        FOComegaInftyProvable Γ ψ
  /-- Universal Generalization in $C_{\omega, \infty}$. -/
  | gen {k : ℕ} {φ : SetFormula P (k + 1)} :
      FOComegaInftyProvable Γ φ → FOComegaInftyProvable Γ (.all φ)
  /-- First-order Dummett prelinearity schema `(L)`: `(β → α) ∨ (α → β)`. -/
  | axPrelinear {k : ℕ} (α β : SetFormula P k) :
      FOComegaInftyProvable Γ (.or (.imp β α) (.imp α β))

private lemma eval_close_foFoldOrFin {A : Type v} [Order.Frame A] {S : FidelStructure A}
    (v : FidelSetValuation.{u, v} S) {k : ℕ} (ρ : Fin k → BVSet.{u, v} A) :
    ∀ {d : ℕ} (f : Fin (d + 1) → SetFormula (BVSet.{u, v} A) k),
      v ((foFoldOrFin f).close ρ) = GeneralizedHeytingAlgebra.supFin fun i ↦ v ((f i).close ρ)
  | 0, _ => rfl
  | _ + 1, f => by
    rw [foFoldOrFin_succ, close_or, v.map_or, GeneralizedHeytingAlgebra.supFin_succ,
      eval_close_foFoldOrFin v ρ]

/-- **First-Order Soundness of $C_\omega$ on Leibniz Models**: every formula derivable from `Γ`
holds under every environment `ρ` in any Leibniz Fidel set valuation modeling `Γ`. -/
theorem FOComegaProvable.models_close {A : Type v} [Order.Frame A] {S : FidelStructure A}
    {v : FidelSetValuation.{u, v} S} (hv : v.IsLeibniz)
    {Γ : Set (SetFormula (BVSet.{u, v} A) 0)} (hΓ : ∀ θ ∈ Γ, v.Models θ)
    {k : ℕ} {φ : SetFormula (BVSet.{u, v} A) k} (hφ : FOComegaProvable Γ φ)
    (ρ : Fin k → BVSet.{u, v} A) : v.Models (φ.close ρ) := by
  rw [FidelSetValuation.models_iff]
  induction hφ with
  | hyp hmem => rw [close_zero]; exact FidelSetValuation.models_iff.mp (hΓ _ hmem)
  | hypLift hmem =>
    rw [close_subst, close_zero]; exact FidelSetValuation.models_iff.mp (hΓ _ hmem)
  | mp _ _ ih₁ ih₂ =>
    have h₁ := ih₁ ρ; rw [close_imp, v.map_imp, himp_eq_top_iff, ih₂ ρ] at h₁
    exact top_unique h₁
  | gen _ ih => rw [v.eval_close_all, iInf_eq_top]; exact fun x ↦ ih (Fin.cases x ρ)
  | axA1 _ _ => simp [close_imp, v.map_imp, le_himp_iff]
  | axA2 _ _ _ =>
    simp only [close_imp, v.map_imp, himp_eq_top_iff, le_himp_iff]
    exact (le_inf ((inf_le_inf_right _ inf_le_left).trans himp_inf_le)
      ((inf_le_inf_right _ inf_le_right).trans himp_inf_le)).trans himp_inf_le
  | axA3 _ _ => simp [close_imp, close_and, v.map_imp, v.map_and]
  | axA4 _ _ => simp [close_imp, close_and, v.map_imp, v.map_and]
  | axA5 _ _ => simp [close_imp, close_and, v.map_imp, v.map_and, le_himp_iff]
  | axA6 _ _ => simp [close_imp, close_or, v.map_imp, v.map_or]
  | axA7 _ _ => simp [close_imp, close_or, v.map_imp, v.map_or]
  | axA8 _ _ _ =>
    simp only [close_imp, close_or, v.map_imp, v.map_or, himp_eq_top_iff, le_himp_iff,
      inf_sup_left]
    exact sup_le ((inf_le_inf_right _ inf_le_left).trans himp_inf_le)
      ((inf_le_inf_right _ inf_le_right).trans himp_inf_le)
  | axA9 φ => rw [close_or, close_neg]; exact v.map_or_neg (φ.close ρ)
  | axA10 φ => rw [close_imp, close_neg, close_neg]; exact v.map_neg_neg_imp (φ.close ρ)
  | axEqRefl t => rw [close_eq, v.map_eq, SetTerm.paramOfZero_param, hvEq_refl]
  | axLeibniz t₁ t₂ φ =>
    simp only [close_imp, close_and, close_eq, close_inst, v.map_imp, v.map_and, v.map_eq,
      SetTerm.paramOfZero_param, himp_eq_top_iff]
    exact hv.close_cases ρ φ (t₁.eval ρ id) (t₂.eval ρ id)
  | axAllElim φ t =>
    rw [close_imp, v.map_imp, v.eval_close_all, close_inst, himp_eq_top_iff]
    exact iInf_le (fun x ↦ v (φ.close (Fin.cases x ρ))) (t.eval ρ id)
  | axExIntro φ t =>
    rw [close_imp, v.map_imp, v.eval_close_ex, close_inst, himp_eq_top_iff]
    exact le_iSup (fun x ↦ v (φ.close (Fin.cases x ρ))) (t.eval ρ id)
  | axAllImp ψ φ =>
    simp only [close_imp, v.map_imp, v.eval_close_all, close_shiftFormula, himp_eq_top_iff,
      le_himp_iff]
    exact le_iInf fun x ↦ (inf_le_inf_right _ (iInf_le _ x)).trans himp_inf_le
  | axExElim φ ψ =>
    simp only [close_imp, v.map_imp, v.eval_close_all, v.eval_close_ex, close_shiftFormula,
      himp_eq_top_iff, le_himp_iff, inf_iSup_eq]
    exact iSup_le fun x ↦ (inf_le_inf_right _ (iInf_le _ x)).trans himp_inf_le

/-- Closed-sentence soundness of `FOComegaProvable` on Leibniz models. -/
theorem FOComegaProvable.models_of_leibniz {A : Type v} [Order.Frame A] {S : FidelStructure A}
    {v : FidelSetValuation.{u, v} S} (hv : v.IsLeibniz)
    {Γ : Set (SetFormula (BVSet.{u, v} A) 0)} (hΓ : ∀ θ ∈ Γ, v.Models θ)
    {φ : SetFormula (BVSet.{u, v} A) 0} (hφ : FOComegaProvable Γ φ) : v.Models φ := by
  simpa [close_zero] using hφ.models_close hv hΓ Fin.elim0

/-- First-order soundness of `FOComegaNProvable n` on $n$-chain-bounded Leibniz models. -/
theorem FOComegaNProvable.models_close {A : Type v} [Order.Frame A] {n : ℕ}
    (hcb : GeneralizedHeytingAlgebra.IsChainBounded A n) {S : FidelStructure A}
    {v : FidelSetValuation.{u, v} S} (hv : v.IsLeibniz)
    {Γ : Set (SetFormula (BVSet.{u, v} A) 0)} (hΓ : ∀ θ ∈ Γ, v.Models θ)
    {k : ℕ} {φ : SetFormula (BVSet.{u, v} A) k} (hφ : FOComegaNProvable n Γ φ)
    (ρ : Fin k → BVSet.{u, v} A) : v.Models (φ.close ρ) := by
  rw [FidelSetValuation.models_iff]
  induction hφ with
  | base hb => exact FidelSetValuation.models_iff.mp (hb.models_close hv hΓ ρ)
  | mp _ _ ih₁ ih₂ =>
    have h₁ := ih₁ ρ; rw [close_imp, v.map_imp, himp_eq_top_iff, ih₂ ρ] at h₁
    exact top_unique h₁
  | gen _ ih => rw [v.eval_close_all, iInf_eq_top]; exact fun x ↦ ih (Fin.cases x ρ)
  | axGodel hm g =>
    rw [foGodelSchema_def, eval_close_foFoldOrFin]
    simp only [close_imp, v.map_imp]; exact hcb hm fun j ↦ v ((g j).close ρ)

/-- Closed-sentence soundness of `FOComegaNProvable n` on $n$-chain-bounded Leibniz models. -/
theorem FOComegaNProvable.models_of_leibniz {A : Type v} [Order.Frame A] {n : ℕ}
    (hcb : GeneralizedHeytingAlgebra.IsChainBounded A n) {S : FidelStructure A}
    {v : FidelSetValuation.{u, v} S} (hv : v.IsLeibniz)
    {Γ : Set (SetFormula (BVSet.{u, v} A) 0)} (hΓ : ∀ θ ∈ Γ, v.Models θ)
    {φ : SetFormula (BVSet.{u, v} A) 0} (hφ : FOComegaNProvable n Γ φ) : v.Models φ := by
  simpa [close_zero] using hφ.models_close hcb hv hΓ Fin.elim0

/-- First-order soundness of `FOComegaInftyProvable` on prelinear Leibniz models. -/
theorem FOComegaInftyProvable.models_close {A : Type v} [Order.Frame A]
    (hpre : GeneralizedHeytingAlgebra.IsPrelinear A) {S : FidelStructure A}
    {v : FidelSetValuation.{u, v} S} (hv : v.IsLeibniz)
    {Γ : Set (SetFormula (BVSet.{u, v} A) 0)} (hΓ : ∀ θ ∈ Γ, v.Models θ)
    {k : ℕ} {φ : SetFormula (BVSet.{u, v} A) k} (hφ : FOComegaInftyProvable Γ φ)
    (ρ : Fin k → BVSet.{u, v} A) : v.Models (φ.close ρ) := by
  rw [FidelSetValuation.models_iff]
  induction hφ with
  | base hb => exact FidelSetValuation.models_iff.mp (hb.models_close hv hΓ ρ)
  | mp _ _ ih₁ ih₂ =>
    have h₁ := ih₁ ρ; rw [close_imp, v.map_imp, himp_eq_top_iff, ih₂ ρ] at h₁
    exact top_unique h₁
  | gen _ ih => rw [v.eval_close_all, iInf_eq_top]; exact fun x ↦ ih (Fin.cases x ρ)
  | axPrelinear α β =>
    rw [close_or, close_imp, close_imp, v.map_or, v.map_imp, v.map_imp]
    exact (GeneralizedHeytingAlgebra.isPrelinear_iff A).mp hpre (v (α.close ρ)) (v (β.close ρ))

/-- Closed-sentence soundness of `FOComegaInftyProvable` on prelinear Leibniz models. -/
theorem FOComegaInftyProvable.models_of_leibniz {A : Type v} [Order.Frame A]
    (hpre : GeneralizedHeytingAlgebra.IsPrelinear A) {S : FidelStructure A}
    {v : FidelSetValuation.{u, v} S} (hv : v.IsLeibniz)
    {Γ : Set (SetFormula (BVSet.{u, v} A) 0)} (hΓ : ∀ θ ∈ Γ, v.Models θ)
    {φ : SetFormula (BVSet.{u, v} A) 0} (hφ : FOComegaInftyProvable Γ φ) : v.Models φ := by
  simpa [close_zero] using hφ.models_close hpre hv hΓ Fin.elim0

/-! ### 2. Main Validity Theorems for $ZFC_\omega$, $ZFC_{\omega, n}$, and $ZFC_{\omega, \infty}$ -/

/-- Every Leibniz valuation over `A : Type u` validates all axioms in `ZFCOmegaSetAxioms`. -/
theorem leibniz_models_zfcOmega_axioms {A : Type u} [Order.Frame A] {S : FidelStructure A}
    {v : FidelSetValuation.{u, u} S} (hv : v.IsLeibniz) :
    ∀ θ ∈ ZFCOmegaSetAxioms (BVSet.{u, u} A), v.Models θ := by
  intro θ hθ; rw [mem_zfcOmegaSetAxioms_iff] at hθ
  rcases hθ with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨φ, rfl⟩ | ⟨φ, rfl⟩ | ⟨φ, rfl⟩
  exacts [models_extensionalitySentence v, models_pairingSentence v, models_powersetSentence v,
    models_emptySetSentence v, models_unionSentence v, models_infinitySentence v,
    models_collectionAxiom hv φ, models_separationAxiom hv φ, models_inductionAxiom hv φ]

/-- **Main Validity Theorem for $ZFC_\omega$**: every Leibniz model over `A : Type u` validates
`ZFCOmegaSetAxioms` and all closed theorems derivable via `FOComegaProvable`. -/
theorem leibniz_models_zfcOmega {A : Type u} [Order.Frame A] {S : FidelStructure A}
    {v : FidelSetValuation.{u, u} S} (hv : v.IsLeibniz) :
    (∀ θ ∈ ZFCOmegaSetAxioms (BVSet.{u, u} A), v.Models θ) ∧
      ∀ {φ : SetFormula (BVSet.{u, u} A) 0},
        FOComegaProvable (ZFCOmegaSetAxioms (BVSet.{u, u} A)) φ → v.Models φ :=
  ⟨leibniz_models_zfcOmega_axioms hv,
    fun hφ ↦ hφ.models_of_leibniz hv (leibniz_models_zfcOmega_axioms hv)⟩

/-- Every Leibniz model with `∀ z, v (¬(z ≈ z)) = ⊥` validates `ZFCOmegaLiteralSetAxioms`. -/
theorem leibniz_models_zfcOmegaLiteral_axioms_of_neg_eq_self_bot {A : Type u} [Order.Frame A]
    {S : FidelStructure A} {v : FidelSetValuation.{u, u} S} (hv : v.IsLeibniz)
    (hbot : ∀ z : BVSet.{u, u} A, v (.neg (.eq (.param z) (.param z))) = ⊥) :
    ∀ θ ∈ ZFCOmegaLiteralSetAxioms (BVSet.{u, u} A), v.Models θ := by
  intro θ hθ; rw [mem_zfcOmegaLiteralSetAxioms_iff] at hθ
  rcases hθ with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨φ, rfl⟩ | ⟨φ, rfl⟩ | ⟨φ, rfl⟩
  exacts [models_extensionalitySentence v, models_pairingSentence v, models_powersetSentence v,
    models_emptySetNegEqSentence_of_neg_eq_self_bot v hbot, models_unionSentence v,
    models_infinitySentence v, models_collectionAxiom hv φ,
    models_separationAxiom hv φ, models_inductionAxiom hv φ]

/-- **Conditional Literal Validity Theorem for $ZFC_\omega$** under `∀ z, v (¬(z ≈ z)) = ⊥`. -/
theorem leibniz_models_zfcOmegaLiteral_of_neg_eq_self_bot {A : Type u} [Order.Frame A]
    {S : FidelStructure A} {v : FidelSetValuation.{u, u} S} (hv : v.IsLeibniz)
    (hbot : ∀ z : BVSet.{u, u} A, v (.neg (.eq (.param z) (.param z))) = ⊥) :
    (∀ θ ∈ ZFCOmegaLiteralSetAxioms (BVSet.{u, u} A), v.Models θ) ∧
      ∀ {φ : SetFormula (BVSet.{u, u} A) 0},
        FOComegaProvable (ZFCOmegaLiteralSetAxioms (BVSet.{u, u} A)) φ → v.Models φ :=
  ⟨leibniz_models_zfcOmegaLiteral_axioms_of_neg_eq_self_bot hv hbot,
    fun hφ ↦ hφ.models_of_leibniz hv
      (leibniz_models_zfcOmegaLiteral_axioms_of_neg_eq_self_bot hv hbot)⟩

/-- **Validity of $ZFC_{\omega, n}$** on $n$-chain-bounded Leibniz models. -/
theorem leibniz_models_zfcOmegaN {A : Type u} [Order.Frame A] {n : ℕ}
    (hcb : GeneralizedHeytingAlgebra.IsChainBounded A n) {S : FidelStructure A}
    {v : FidelSetValuation.{u, u} S} (hv : v.IsLeibniz) :
    (∀ θ ∈ ZFCOmegaSetAxioms (BVSet.{u, u} A), v.Models θ) ∧
      ∀ {φ : SetFormula (BVSet.{u, u} A) 0},
        FOComegaNProvable n (ZFCOmegaSetAxioms (BVSet.{u, u} A)) φ → v.Models φ :=
  ⟨leibniz_models_zfcOmega_axioms hv,
    fun hφ ↦ hφ.models_of_leibniz hcb hv (leibniz_models_zfcOmega_axioms hv)⟩

/-- Conditional literal counterpart for $ZFC_{\omega, n}$ under `∀ z, v (¬(z ≈ z)) = ⊥`. -/
theorem leibniz_models_zfcOmegaN_literal_of_neg_eq_self_bot {A : Type u} [Order.Frame A] {n : ℕ}
    (hcb : GeneralizedHeytingAlgebra.IsChainBounded A n) {S : FidelStructure A}
    {v : FidelSetValuation.{u, u} S} (hv : v.IsLeibniz)
    (hbot : ∀ z : BVSet.{u, u} A, v (.neg (.eq (.param z) (.param z))) = ⊥) :
    (∀ θ ∈ ZFCOmegaLiteralSetAxioms (BVSet.{u, u} A), v.Models θ) ∧
      ∀ {φ : SetFormula (BVSet.{u, u} A) 0},
        FOComegaNProvable n (ZFCOmegaLiteralSetAxioms (BVSet.{u, u} A)) φ → v.Models φ :=
  ⟨leibniz_models_zfcOmegaLiteral_axioms_of_neg_eq_self_bot hv hbot,
    fun hφ ↦ hφ.models_of_leibniz hcb hv
      (leibniz_models_zfcOmegaLiteral_axioms_of_neg_eq_self_bot hv hbot)⟩

/-- **Validity of $ZFC_{\omega, \infty}$** on prelinear Leibniz models. -/
theorem leibniz_models_zfcOmegaInfty {A : Type u} [Order.Frame A]
    (hpre : GeneralizedHeytingAlgebra.IsPrelinear A) {S : FidelStructure A}
    {v : FidelSetValuation.{u, u} S} (hv : v.IsLeibniz) :
    (∀ θ ∈ ZFCOmegaSetAxioms (BVSet.{u, u} A), v.Models θ) ∧
      ∀ {φ : SetFormula (BVSet.{u, u} A) 0},
        FOComegaInftyProvable (ZFCOmegaSetAxioms (BVSet.{u, u} A)) φ → v.Models φ :=
  ⟨leibniz_models_zfcOmega_axioms hv,
    fun hφ ↦ hφ.models_of_leibniz hpre hv (leibniz_models_zfcOmega_axioms hv)⟩

/-- Conditional literal counterpart for $ZFC_{\omega, \infty}$ under `∀ z, v (¬(z ≈ z)) = ⊥`. -/
theorem leibniz_models_zfcOmegaInfty_literal_of_neg_eq_self_bot {A : Type u} [Order.Frame A]
    (hpre : GeneralizedHeytingAlgebra.IsPrelinear A) {S : FidelStructure A}
    {v : FidelSetValuation.{u, u} S} (hv : v.IsLeibniz)
    (hbot : ∀ z : BVSet.{u, u} A, v (.neg (.eq (.param z) (.param z))) = ⊥) :
    (∀ θ ∈ ZFCOmegaLiteralSetAxioms (BVSet.{u, u} A), v.Models θ) ∧
      ∀ {φ : SetFormula (BVSet.{u, u} A) 0},
        FOComegaInftyProvable (ZFCOmegaLiteralSetAxioms (BVSet.{u, u} A)) φ → v.Models φ :=
  ⟨leibniz_models_zfcOmegaLiteral_axioms_of_neg_eq_self_bot hv hbot,
    fun hφ ↦ hφ.models_of_leibniz hpre hv
      (leibniz_models_zfcOmegaLiteral_axioms_of_neg_eq_self_bot hv hbot)⟩

/-! ### 3. Failure of Unrestricted Comprehension -/

/-- Unrestricted Comprehension schema instance `∃ x ∀ y, y ∈ x ↔ φ(y)`. -/
def comprehensionSchema {P : Type u} (φ : SetFormula P 1) : SetFormula P 0 :=
  .ex (.all (.biimp (.mem (.bvar 0) (.bvar 1)) (φ.subst fun _ ↦ .bvar 0)))

/-- Definitional characterization of `comprehensionSchema`. -/
theorem comprehensionSchema_def {P : Type u} (φ : SetFormula P 1) :
    comprehensionSchema φ =
      .ex (.all (.biimp (.mem (.bvar 0) (.bvar 1)) (φ.subst fun _ ↦ .bvar 0))) := by rfl

/-- In every complete Fidel set model `v`, both `comprehensionParadoxSentence` (`∃ x ∀ y, y ∈ x`)
and `comprehensionSchema (y ≈ y)` evaluate to `⊥` (`0`). -/
theorem eval_comprehension_instance_eq_bot {A : Type v} [Order.Frame A] {S : FidelStructure A}
    (v : FidelSetValuation.{u, v} S) :
    v comprehensionParadoxSentence = ⊥ ∧
      v (comprehensionSchema (.eq (.bvar 0) (.bvar 0))) = ⊥ := by
  refine ⟨eval_comprehensionParadoxSentence_eq_bot v, ?_⟩
  let φ₁ : SetFormula (BVSet.{u, v} A) 1 := .eq (.bvar 0) (.bvar 0)
  rw [← close_zero Fin.elim0 (comprehensionSchema φ₁), comprehensionSchema_def,
    v.eval_close_ex, ← le_bot_iff]
  refine iSup_le fun x ↦ ?_; rw [v.eval_close_all]
  have hbody (y : BVSet.{u, v} A) :
      v ((SetFormula.biimp (.mem (.bvar 0) (.bvar 1))
        (φ₁.subst fun _ : Fin 1 ↦ (.bvar 0 : SetTerm (BVSet.{u, v} A) 2))).close
          (Fin.cases y (Fin.cases x Fin.elim0))) = hvMem y x := by
    have hc1 : Fin.cases y (Fin.cases x Fin.elim0) 1 = x := rfl
    simp only [φ₁, subst_eq, SetTerm.subst_bvar, close_biimp, close_mem, close_eq, v.map_biimp,
      v.map_mem, v.map_eq, SetTerm.paramOfZero_param, SetTerm.eval_bvar, Fin.cases_zero, hc1,
      hvEq_refl, himp_top, top_himp, top_inf_eq]
  simp_rw [hbody]; exact (iInf_hvMem_eq_bot x).le

/-- Over any nontrivial frame `A`, no Fidel set valuation validates `comprehensionParadoxSentence`
or `comprehensionSchema (y ≈ y)`. -/
theorem not_models_comprehension_instance {A : Type v} [Order.Frame A] [Nontrivial A]
    {S : FidelStructure A} (v : FidelSetValuation.{u, v} S) :
    ¬ v.Models comprehensionParadoxSentence ∧
      ¬ v.Models (comprehensionSchema (.eq (.bvar 0) (.bvar 0))) := by
  have ⟨h₁, h₂⟩ := eval_comprehension_instance_eq_bot v
  exact ⟨by rw [FidelSetValuation.models_iff, h₁]; exact bot_ne_top,
    by rw [FidelSetValuation.models_iff, h₂]; exact bot_ne_top⟩

/-- Unrestricted Comprehension (`comprehensionParadoxSentence`) is unprovable in $ZFC_\omega$,
$ZFC_{\omega, 3}$, and $ZFC_{\omega, \infty}$ over $\mathbf{V}^{\mathcal{M}_3}$. -/
theorem not_provable_comprehensionParadoxSentence_zfcOmega :
    let Γ := ZFCOmegaSetAxioms (BVSet.{0, 0} (Fin 3))
    ¬ FOComegaProvable Γ comprehensionParadoxSentence ∧
      ¬ FOComegaNProvable 3 Γ comprehensionParadoxSentence ∧
      ¬ FOComegaInftyProvable Γ comprehensionParadoxSentence := by
  have hnot := not_models_comprehensionParadoxSentence m3StandardValuation.{0}
  exact ⟨fun h ↦ hnot ((leibniz_models_zfcOmega m3StandardValuation_isLeibniz.{0}).2 h),
    fun h ↦ hnot ((leibniz_models_zfcOmegaN
      (GeneralizedHeytingAlgebra.isChainBounded_fin_of_lt (by omega))
      m3StandardValuation_isLeibniz.{0}).2 h),
    fun h ↦ hnot ((leibniz_models_zfcOmegaInfty
      (GeneralizedHeytingAlgebra.isPrelinear_of_linearOrder (Fin 3))
      m3StandardValuation_isLeibniz.{0}).2 h)⟩

/-! ### 4. Boolean Saturation Override and Concrete Non-Explosive Model Witnesses -/

private noncomputable def overrideEvalFun {B : Type v} [CompleteBooleanAlgebra B]
    (useTop : Set (SetFormula (BVSet.{u, v} B) 0)) :
    SetFormula (BVSet.{u, v} B) 0 → B
  | .eq t₁ t₂ => hvEq t₁.paramOfZero t₂.paramOfZero
  | .mem t₁ t₂ => hvMem t₁.paramOfZero t₂.paramOfZero
  | .and φ ψ => overrideEvalFun useTop φ ⊓ overrideEvalFun useTop ψ
  | .or φ ψ => overrideEvalFun useTop φ ⊔ overrideEvalFun useTop ψ
  | .imp φ ψ => overrideEvalFun useTop φ ⇨ overrideEvalFun useTop ψ
  | .ex φ => ⨆ x : BVSet.{u, v} B, overrideEvalFun useTop (φ.inst1 x)
  | .all φ => ⨅ x : BVSet.{u, v} B, overrideEvalFun useTop (φ.inst1 x)
  | .neg (.neg φ) => overrideEvalFun useTop φ
  | .neg φ => by
      classical
      exact if φ ∈ useTop then ⊤ else (overrideEvalFun useTop φ)ᶜ
termination_by φ => φ.size

private lemma overrideEvalFun_neg_of_mem {B : Type v} [CompleteBooleanAlgebra B]
    {useTop : Set (SetFormula (BVSet.{u, v} B) 0)}
    {φ : SetFormula (BVSet.{u, v} B) 0} (hmem : φ ∈ useTop) (hne : ∀ ψ, φ ≠ .neg ψ) :
    overrideEvalFun useTop (.neg φ) = ⊤ := by
  classical
  cases φ with
  | neg ψ => exact absurd rfl (hne ψ)
  | eq _ _ | mem _ _ | and _ _ | or _ _ | imp _ _ | ex _ | all _ =>
      conv_lhs => rw [overrideEvalFun.eq_def]
      simp [hmem]

private lemma overrideEvalFun_neg_of_notMem {B : Type v} [CompleteBooleanAlgebra B]
    {useTop : Set (SetFormula (BVSet.{u, v} B) 0)}
    {φ : SetFormula (BVSet.{u, v} B) 0} (hmem : φ ∉ useTop) (hne : ∀ ψ, φ ≠ .neg ψ) :
    overrideEvalFun useTop (.neg φ) = (overrideEvalFun useTop φ)ᶜ := by
  classical
  cases φ with
  | neg ψ => exact absurd rfl (hne ψ)
  | eq _ _ | mem _ _ | and _ _ | or _ _ | imp _ _ | ex _ | all _ =>
      conv_lhs => rw [overrideEvalFun.eq_def]
      simp [hmem]

private lemma overrideEvalFun_negPow_mem {B : Type v} [CompleteBooleanAlgebra B]
    {useTop : Set (SetFormula (BVSet.{u, v} B) 0)}
    {χ : SetFormula (BVSet.{u, v} B) 0} (hmem : χ ∈ useTop) (hne : ∀ ψ, χ ≠ .neg ψ) :
    ∀ k : ℕ, overrideEvalFun useTop (negPow k χ) =
      if k % 2 = 0 then overrideEvalFun useTop χ else ⊤
  | 0 => by simp
  | 1 => by simp [overrideEvalFun_neg_of_mem hmem hne]
  | k + 2 => by
      have ih := overrideEvalFun_negPow_mem hmem hne k
      change overrideEvalFun useTop (.neg (.neg (negPow k χ))) = _
      rw [overrideEvalFun.eq_def]; simpa using ih

private lemma overrideEvalFun_negPow_notMem {B : Type v} [CompleteBooleanAlgebra B]
    {useTop : Set (SetFormula (BVSet.{u, v} B) 0)}
    {χ : SetFormula (BVSet.{u, v} B) 0} (hmem : χ ∉ useTop) (hne : ∀ ψ, χ ≠ .neg ψ) :
    ∀ k : ℕ, overrideEvalFun useTop (negPow k χ) =
      if k % 2 = 0 then overrideEvalFun useTop χ else (overrideEvalFun useTop χ)ᶜ
  | 0 => by simp
  | 1 => by simp [overrideEvalFun_neg_of_notMem hmem hne]
  | k + 2 => by
      have ih := overrideEvalFun_negPow_notMem hmem hne k
      change overrideEvalFun useTop (.neg (.neg (negPow k χ))) = _
      rw [overrideEvalFun.eq_def]; simpa using ih

/-- Over a complete Boolean algebra `B`, overriding negation values to `⊤` on a chosen set
`useTop` of non-negated sentences while taking Boolean complements elsewhere defines a genuine
`FidelSetValuation` into `FidelStructure.saturated B`. -/
noncomputable def saturatedBooleanOverride (B : Type v) [CompleteBooleanAlgebra B]
    (useTop : Set (SetFormula (BVSet.{u, v} B) 0)) :
    FidelSetValuation.{u, v} (FidelStructure.saturated B) where
  toFun := overrideEvalFun useTop
  map_eq' _ _ := by rw [overrideEvalFun]
  map_mem' _ _ := by rw [overrideEvalFun]
  map_and' _ _ := by rw [overrideEvalFun]
  map_or' _ _ := by rw [overrideEvalFun]
  map_imp' _ _ := by rw [overrideEvalFun]
  map_ex' _ := by rw [overrideEvalFun]
  map_all' _ := by rw [overrideEvalFun]
  map_neg_mem' φ := by
    classical
    let k := φ.negCount
    let χ := φ.unneg
    have hne : ∀ ψ, χ ≠ .neg ψ := unneg_ne_neg φ
    have hde : φ = negPow k χ := (negPow_unneg φ).symm
    by_cases hmem : χ ∈ useTop
    · have h1 := overrideEvalFun_negPow_mem hmem hne k
      have h2 := overrideEvalFun_negPow_mem hmem hne (k + 1)
      rw [← hde] at h1
      change overrideEvalFun useTop (.neg (negPow k χ)) = _ at h2
      rw [← hde] at h2
      rw [h1, h2, FidelStructure.mem_saturated_negSet_iff]
      by_cases hk : k % 2 = 0
      · have hk1 : (k + 1) % 2 ≠ 0 := by omega
        simp [hk, hk1]
      · have hk1 : (k + 1) % 2 = 0 := by omega
        simp [hk, hk1]
    · have h1 := overrideEvalFun_negPow_notMem hmem hne k
      have h2 := overrideEvalFun_negPow_notMem hmem hne (k + 1)
      rw [← hde] at h1
      change overrideEvalFun useTop (.neg (negPow k χ)) = _ at h2
      rw [← hde] at h2
      rw [h1, h2, FidelStructure.mem_saturated_negSet_iff]
      by_cases hk : k % 2 = 0
      · have hk1 : (k + 1) % 2 ≠ 0 := by omega
        simp [hk, hk1]
      · have hk1 : (k + 1) % 2 = 0 := by omega
        simp [hk, hk1]
  map_neg_neg_le' φ := by
    change overrideEvalFun useTop (.neg (.neg φ)) ≤ overrideEvalFun useTop φ
    rw [overrideEvalFun]

/-- Negation value of `saturatedBooleanOverride B useTop` on a non-negated sentence in `useTop`.
-/
theorem saturatedBooleanOverride_neg_of_mem {B : Type v} [CompleteBooleanAlgebra B]
    (useTop : Set (SetFormula (BVSet.{u, v} B) 0))
    {φ : SetFormula (BVSet.{u, v} B) 0} (hmem : φ ∈ useTop) (hne : ∀ ψ, φ ≠ .neg ψ) :
    saturatedBooleanOverride.{u, v} B useTop (.neg φ) = ⊤ :=
  overrideEvalFun_neg_of_mem hmem hne

/-- Negation value of `saturatedBooleanOverride B useTop` on a non-negated sentence outside
`useTop`. -/
theorem saturatedBooleanOverride_neg_of_notMem {B : Type v} [CompleteBooleanAlgebra B]
    (useTop : Set (SetFormula (BVSet.{u, v} B) 0))
    {φ : SetFormula (BVSet.{u, v} B) 0} (hmem : φ ∉ useTop) (hne : ∀ ψ, φ ≠ .neg ψ) :
    saturatedBooleanOverride.{u, v} B useTop (.neg φ) =
      (saturatedBooleanOverride.{u, v} B useTop φ)ᶜ :=
  overrideEvalFun_neg_of_notMem hmem hne

/-- Double negation acts identically under `saturatedBooleanOverride B useTop`. -/
@[simp] theorem saturatedBooleanOverride_neg_neg {B : Type v} [CompleteBooleanAlgebra B]
    (useTop : Set (SetFormula (BVSet.{u, v} B) 0))
    (φ : SetFormula (BVSet.{u, v} B) 0) :
    saturatedBooleanOverride.{u, v} B useTop (.neg (.neg φ)) =
      saturatedBooleanOverride.{u, v} B useTop φ := by
  change overrideEvalFun useTop (.neg (.neg φ)) = overrideEvalFun useTop φ
  rw [overrideEvalFun]

/-- If membership in `useTop` is invariant under parameter replacement across `SetFormula.close`,
then `saturatedBooleanOverride B useTop` satisfies Leibniz's law. -/
theorem saturatedBooleanOverride_isLeibniz {B : Type v} [CompleteBooleanAlgebra B]
    (useTop : Set (SetFormula (BVSet.{u, v} B) 0))
    (hinv : ∀ {n : ℕ} (ψ : SetFormula (BVSet.{u, v} B) n) (ρ₁ ρ₂ : Fin n → BVSet.{u, v} B),
      ψ.close ρ₁ ∈ useTop ↔ ψ.close ρ₂ ∈ useTop) :
    (saturatedBooleanOverride.{u, v} B useTop).IsLeibniz := by
  refine FidelSetValuation.isLeibniz_of_neg_step
    (saturatedBooleanOverride.{u, v} B useTop) fun m _ ψ hψ ih ρ₁ ρ₂ ↦ ?_
  by_cases hnn : ∃ θ, ψ = .neg θ
  · rcases hnn with ⟨χ, rfl⟩
    change χ.size + 1 ≤ m at hψ
    simp only [close_neg, saturatedBooleanOverride_neg_neg]
    exact ih χ ρ₁ ρ₂ (by omega)
  · push Not at hnn
    by_cases hmem : ψ.close ρ₁ ∈ useTop
    · have hmem₂ : ψ.close ρ₂ ∈ useTop := (hinv ψ ρ₁ ρ₂).mp hmem
      rw [close_neg ρ₂, saturatedBooleanOverride_neg_of_mem useTop hmem₂
        (FidelSetValuation.close_ne_neg ρ₂ hnn)]
      exact le_top
    · have hmem₂ : ψ.close ρ₂ ∉ useTop := mt (hinv ψ ρ₁ ρ₂).mpr hmem
      have hsym : (⨅ i, hvEq (ρ₁ i) (ρ₂ i)) = ⨅ i, hvEq (ρ₂ i) (ρ₁ i) :=
        iInf_congr fun i ↦ hvEq_symm _ _
      have ihψ := ih ψ ρ₂ ρ₁ hψ
      rw [← hsym] at ihψ
      rw [close_neg ρ₁, close_neg ρ₂,
        saturatedBooleanOverride_neg_of_notMem useTop hmem (FidelSetValuation.close_ne_neg ρ₁ hnn),
        saturatedBooleanOverride_neg_of_notMem useTop hmem₂
          (FidelSetValuation.close_ne_neg ρ₂ hnn),
        le_compl_iff_disjoint_right, disjoint_iff, ← le_bot_iff]
      calc
        ((⨅ i, hvEq (ρ₁ i) (ρ₂ i)) ⊓
            (saturatedBooleanOverride.{u, v} B useTop (ψ.close ρ₁))ᶜ) ⊓
              saturatedBooleanOverride.{u, v} B useTop (ψ.close ρ₂)
            = (saturatedBooleanOverride.{u, v} B useTop (ψ.close ρ₁))ᶜ ⊓
                ((⨅ i, hvEq (ρ₁ i) (ρ₂ i)) ⊓
                  saturatedBooleanOverride.{u, v} B useTop (ψ.close ρ₂)) := by ac_rfl
        _ ≤ (saturatedBooleanOverride.{u, v} B useTop (ψ.close ρ₁))ᶜ ⊓
              saturatedBooleanOverride.{u, v} B useTop (ψ.close ρ₁) :=
              inf_le_inf_left _ ihψ
        _ = ⊥ := compl_inf_eq_bot

/-- **Three-Valued Gödel Paraconsistent Witness ($\mathbf{V}^{\mathcal{M}_3}$)**: non-Boolean,
refinable, dialetheic Leibniz model validating $ZFC_\omega$, $ZFC_{\omega, 3}$, and
$ZFC_{\omega, \infty}$ while refuting Unrestricted Comprehension. -/
theorem m3StandardValuation_zfcOmega_paraconsistent_witness :
    let v := m3StandardValuation.{0}
    let Γ := ZFCOmegaSetAxioms (BVSet.{0, 0} (Fin 3))
    (∃ x : Fin 3, x ⊔ (x ⇨ ⊥) ≠ ⊤) ∧ Order.Frame.IsRefinable (Fin 3) ∧ v.IsLeibniz ∧
      (∀ {φ : SetFormula (BVSet.{0, 0} (Fin 3)) 0}, FOComegaNProvable 3 Γ φ → v.Models φ) ∧
      (∀ {φ : SetFormula (BVSet.{0, 0} (Fin 3)) 0}, FOComegaInftyProvable Γ φ → v.Models φ) ∧
      ¬ v.Models comprehensionParadoxSentence ∧
      ∃ θ : SetFormula (BVSet.{0, 0} (Fin 3)) 0, v.Models θ ∧ v.Models (.neg θ) := by
  have ⟨hφ, hnφ, _, _⟩ := m3StandardValuation_dialetheia_paraconsistent.{0}
  exact ⟨⟨1, by decide⟩, Order.Frame.isRefinable_fin_three, m3StandardValuation_isLeibniz.{0},
    (leibniz_models_zfcOmegaN (GeneralizedHeytingAlgebra.isChainBounded_fin_of_lt (by omega))
      m3StandardValuation_isLeibniz.{0}).2,
    (leibniz_models_zfcOmegaInfty (GeneralizedHeytingAlgebra.isPrelinear_of_linearOrder (Fin 3))
      m3StandardValuation_isLeibniz.{0}).2,
    not_models_comprehensionParadoxSentence m3StandardValuation.{0},
    ⟨.eq (.param BVSet.empty) (.param BVSet.empty), hφ, hnφ⟩⟩

/-- Parameter-free closed sentence `∃ x, x ≈ x`. -/
def exEqSelfSentence (P : Type*) : SetFormula P 0 := .ex (.eq (.bvar 0) (.bvar 0))

/-- Definitional characterization of `exEqSelfSentence`. -/
theorem exEqSelfSentence_def (P : Type*) :
    exEqSelfSentence P = .ex (.eq (.bvar 0) (.bvar 0)) := by rfl

/-- Singleton override set `{∃ x, x ≈ x}` on `BVSet B`. -/
def exEqSelfSingleton (B : Type v) : Set (SetFormula (BVSet.{u, v} B) 0) :=
  {exEqSelfSentence (BVSet.{u, v} B)}

/-- Definitional characterization of `exEqSelfSingleton`. -/
theorem exEqSelfSingleton_def (B : Type v) :
    exEqSelfSingleton.{u, v} B = {exEqSelfSentence (BVSet.{u, v} B)} := by rfl

/-- Membership characterization for `exEqSelfSingleton`. -/
@[simp] theorem mem_exEqSelfSingleton_iff {B : Type v} {φ : SetFormula (BVSet.{u, v} B) 0} :
    φ ∈ exEqSelfSingleton.{u, v} B ↔ φ = exEqSelfSentence (BVSet.{u, v} B) := by rfl

private lemma subst_liftSubst_param_eq_bvar_zero {P : Type*} {n : ℕ} (ρ : Fin n → P)
    {t : SetTerm P (n + 1)}
    (ht : t.subst (SetTerm.liftSubst fun i ↦ (.param (ρ i) : SetTerm P 0)) = .bvar 0) :
    t = .bvar 0 := by
  cases t with
  | param p => simp at ht
  | bvar j => exact Fin.cases (fun _ ↦ rfl) (fun i hi ↦ by simp at hi) j ht

private lemma close_eq_exEqSelfSentence_iff {P : Type*} {n : ℕ} (ρ : Fin n → P)
    (ψ : SetFormula P n) :
    ψ.close ρ = exEqSelfSentence P ↔ ψ = .ex (.eq (.bvar 0) (.bvar 0)) := by
  constructor
  · intro h; rw [close_def, exEqSelfSentence_def] at h
    cases ψ with
    | eq _ _ | mem _ _ | and _ _ | or _ _ | imp _ _ | neg _ | all _ => simp at h
    | ex χ =>
      have hχ : χ.subst (SetTerm.liftSubst fun i ↦ (.param (ρ i) : SetTerm P 0)) =
          .eq (.bvar 0) (.bvar 0) := ex.inj h
      cases χ with
      | mem _ _ | and _ _ | or _ _ | imp _ _ | neg _ | ex _ | all _ => simp at hχ
      | eq t₁ t₂ =>
        obtain ⟨ht₁, ht₂⟩ := eq.inj hχ
        rw [subst_liftSubst_param_eq_bvar_zero ρ ht₁, subst_liftSubst_param_eq_bvar_zero ρ ht₂]
  · rintro rfl; rw [close_def, exEqSelfSentence_def]; rfl

/-- Paraconsistent Fidel valuation over `FidelStructure.saturated B` overriding negation to `⊤`
solely at `exEqSelfSentence` (`∃ x, x ≈ x`) while taking Boolean complements elsewhere. -/
noncomputable def paraconsistentLiteralZFCValuation (B : Type v) [CompleteBooleanAlgebra B] :
    FidelSetValuation.{u, v} (FidelStructure.saturated B) :=
  saturatedBooleanOverride.{u, v} B (exEqSelfSingleton.{u, v} B)

/-- Definitional characterization of `paraconsistentLiteralZFCValuation`. -/
theorem paraconsistentLiteralZFCValuation_def (B : Type v) [CompleteBooleanAlgebra B] :
    paraconsistentLiteralZFCValuation.{u, v} B =
      saturatedBooleanOverride.{u, v} B (exEqSelfSingleton.{u, v} B) := by rfl

/-- `paraconsistentLiteralZFCValuation B` satisfies Leibniz's law for all set formulas. -/
theorem paraconsistentLiteralZFCValuation_isLeibniz (B : Type v) [CompleteBooleanAlgebra B] :
    (paraconsistentLiteralZFCValuation.{u, v} B).IsLeibniz := by
  rw [paraconsistentLiteralZFCValuation_def]
  refine saturatedBooleanOverride_isLeibniz _ fun ψ ρ₁ ρ₂ ↦ ?_
  rw [mem_exEqSelfSingleton_iff, mem_exEqSelfSingleton_iff,
    close_eq_exEqSelfSentence_iff, close_eq_exEqSelfSentence_iff]

/-- Every self-inequality `¬(z ≈ z)` evaluates to `⊥` in `paraconsistentLiteralZFCValuation B`. -/
theorem paraconsistentLiteralZFCValuation_neg_eq_self_eq_bot (B : Type v)
    [CompleteBooleanAlgebra B] (z : BVSet.{u, v} B) :
    paraconsistentLiteralZFCValuation.{u, v} B (.neg (.eq (.param z) (.param z))) = ⊥ := by
  rw [paraconsistentLiteralZFCValuation_def,
    saturatedBooleanOverride_neg_of_notMem _ ?_ (fun _ h ↦ by cases h),
    FidelSetValuation.map_eq, SetTerm.paramOfZero_param, hvEq_refl, compl_top]
  rw [mem_exEqSelfSingleton_iff, exEqSelfSentence_def]; intro h; cases h

/-- `paraconsistentLiteralZFCValuation B` validates both `∃ x, x ≈ x` and `¬(∃ x, x ≈ x)`. -/
theorem paraconsistentLiteralZFCValuation_dialetheia (B : Type v) [CompleteBooleanAlgebra B] :
    let v := paraconsistentLiteralZFCValuation.{u, v} B
    let θ₀ := exEqSelfSentence (BVSet.{u, v} B)
    v.Models θ₀ ∧ v.Models (.neg θ₀) := by
  refine ⟨?_, ?_⟩
  · rw [FidelSetValuation.models_iff, exEqSelfSentence_def, FidelSetValuation.map_ex]
    refine top_unique (le_iSup_of_le BVSet.empty ?_)
    rw [inst1_def, inst_def]
    simp only [subst_eq, SetTerm.subst_bvar, Fin.cases_zero, FidelSetValuation.map_eq,
      SetTerm.paramOfZero_param, hvEq_refl, le_rfl]
  · rw [FidelSetValuation.models_iff, paraconsistentLiteralZFCValuation_def]
    exact saturatedBooleanOverride_neg_of_mem _ rfl
      (by rw [exEqSelfSentence_def]; intro _ h; cases h)

/-- Over any nontrivial complete Boolean algebra `B : Type u`, `paraconsistentLiteralZFCValuation`
is a non-explosive dialetheic Leibniz model validating all nine literal axioms of
`ZFCOmegaLiteralSetAxioms`, all positive axioms of `ZFCOmegaSetAxioms`, and their $C_\omega$
theorems. -/
theorem paraconsistentLiteralZFCValuation_models_literal_zfcOmega (B : Type u)
    [CompleteBooleanAlgebra B] [Nontrivial B] :
    let v := paraconsistentLiteralZFCValuation.{u, u} B
    v.IsLeibniz ∧ (∀ θ ∈ ZFCOmegaLiteralSetAxioms (BVSet.{u, u} B), v.Models θ) ∧
      (∀ θ ∈ ZFCOmegaSetAxioms (BVSet.{u, u} B), v.Models θ) ∧
      (∀ {φ : SetFormula (BVSet.{u, u} B) 0},
        FOComegaProvable (ZFCOmegaLiteralSetAxioms (BVSet.{u, u} B)) φ → v.Models φ) ∧
      v.Models (exEqSelfSentence (BVSet.{u, u} B)) ∧
      v.Models (.neg (exEqSelfSentence (BVSet.{u, u} B))) ∧
      ¬ v.Models comprehensionParadoxSentence := by
  let v := paraconsistentLiteralZFCValuation.{u, u} B
  have hv := paraconsistentLiteralZFCValuation_isLeibniz.{u, u} B
  have hbot := paraconsistentLiteralZFCValuation_neg_eq_self_eq_bot.{u, u} B
  have ⟨hd₁, hd₂⟩ := paraconsistentLiteralZFCValuation_dialetheia.{u, u} B
  exact ⟨hv, leibniz_models_zfcOmegaLiteral_axioms_of_neg_eq_self_bot hv hbot,
    leibniz_models_zfcOmega_axioms hv,
    (leibniz_models_zfcOmegaLiteral_of_neg_eq_self_bot hv hbot).2,
    hd₁, hd₂, not_models_comprehensionParadoxSentence v⟩

private def boolOrderIsoFinTwo : Bool ≃o Fin 2 where
  toFun b := cond b 1 0
  invFun i := decide (i = 1)
  left_inv b := by cases b <;> rfl
  right_inv i := by rcases i with ⟨_ | _ | k, hk⟩ <;> [rfl; rfl; omega]
  map_rel_iff' {a b} := by cases a <;> cases b <;> decide

/-- **Concrete Unconditional Non-Vacuity Theorem for Literal $ZFC_\omega$, $ZFC_{\omega, 2}$, and
$ZFC_{\omega, \infty}$**: `paraconsistentLiteralZFCValuation Bool` is an inhabited, dialetheic,
non-explosive Leibniz model validating all nine literal axioms of `ZFCOmegaLiteralSetAxioms` and
theorems of literal $ZFC_\omega$, $ZFC_{\omega, 2}$, and $ZFC_{\omega, \infty}$, while refuting
Unrestricted Comprehension and explosion `(θ₀ ∧ ¬θ₀) → χ`. -/
theorem exists_paraconsistent_literal_zfcOmega_model :
    ∃ (S : FidelStructure Bool) (v : FidelSetValuation.{0, 0} S),
      v.IsLeibniz ∧ (∀ θ ∈ ZFCOmegaLiteralSetAxioms (BVSet.{0, 0} Bool), v.Models θ) ∧
        (∀ {φ : SetFormula (BVSet.{0, 0} Bool) 0},
          FOComegaNProvable 2 (ZFCOmegaLiteralSetAxioms (BVSet.{0, 0} Bool)) φ → v.Models φ) ∧
        (∀ {φ : SetFormula (BVSet.{0, 0} Bool) 0},
          FOComegaInftyProvable (ZFCOmegaLiteralSetAxioms (BVSet.{0, 0} Bool)) φ → v.Models φ) ∧
        ¬ v.Models comprehensionParadoxSentence ∧
        ∃ θ₀ : SetFormula (BVSet.{0, 0} Bool) 0,
          v.Models θ₀ ∧ v.Models (.neg θ₀) ∧
            ¬ v.Models (.imp (.and θ₀ (.neg θ₀)) comprehensionParadoxSentence) := by
  let v := paraconsistentLiteralZFCValuation.{0, 0} Bool
  have hv := paraconsistentLiteralZFCValuation_isLeibniz.{0, 0} Bool
  have hbot := paraconsistentLiteralZFCValuation_neg_eq_self_eq_bot.{0, 0} Bool
  have hcb : GeneralizedHeytingAlgebra.IsChainBounded Bool 2 :=
    GeneralizedHeytingAlgebra.isChainBounded_of_orderIso boolOrderIsoFinTwo
      (GeneralizedHeytingAlgebra.isChainBounded_fin_of_lt (k := 1) (n := 2) (by omega))
  have hpre : GeneralizedHeytingAlgebra.IsPrelinear Bool :=
    (GeneralizedHeytingAlgebra.isPrelinear_iff Bool).mpr (by decide)
  have ⟨hd₁, hd₂⟩ := paraconsistentLiteralZFCValuation_dialetheia.{0, 0} Bool
  refine ⟨FidelStructure.saturated Bool, v, hv,
    leibniz_models_zfcOmegaLiteral_axioms_of_neg_eq_self_bot hv hbot,
    (leibniz_models_zfcOmegaN_literal_of_neg_eq_self_bot hcb hv hbot).2,
    (leibniz_models_zfcOmegaInfty_literal_of_neg_eq_self_bot hpre hv hbot).2,
    not_models_comprehensionParadoxSentence v,
    ⟨exEqSelfSentence (BVSet.{0, 0} Bool), hd₁, hd₂, ?_⟩⟩
  rw [FidelSetValuation.models_iff, v.map_imp, v.map_and,
    FidelSetValuation.models_iff.mp hd₁, FidelSetValuation.models_iff.mp hd₂,
    eval_comprehensionParadoxSentence_eq_bot v]; decide

end Papers.arxiv_2210_08070
