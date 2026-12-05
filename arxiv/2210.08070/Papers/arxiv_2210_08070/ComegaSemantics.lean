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

public import PaperLib.Logic.NonClassical.Paraconsistent.Adequacy

import Mathlib.Data.Set.Basic

/-!
# Fidel's Semantics for da Costa's $C_\omega$ Logic and Extensions

This module formalizes Section 2 of Figallo-Orellano and Slagter (`arXiv:2210.08070`) under
standard Lean axioms on the canonical shared paraconsistent logic carriers (`ComegaFormula`,
`ComegaProvable`, `ComegaNProvable`, `ComegaInftyProvable`, `FidelStructure`, `FidelValuation`,
and `FidelLindenbaum`).

## Main declarations

- `Papers.arxiv_2210_08070.ComegaLiteralProvable`, `literalCounterEval`,
  `not_comegaLiteralProvable_axA8`, `literal_axA8_refutes_adequacy`.
- `Papers.arxiv_2210_08070.fidelStructure_conditions`, `fidelStructure_iff`,
  `substructure_saturated_and_mem`, `lindenbaum_equiv_iff`, `lindenbaum_congruence`,
  `lindenbaum_structure_characterization`, `fidelValuation_iff`, `IsLiteralFidelNegation`,
  `isLiteralFidelNegation_def`, `isLiteralFidelNegation_iff`, `literalDefestrucEval`,
  `literal_defestruc_bool_counterexample`.
- `Papers.arxiv_2210_08070.comega_adequacy`, `comega_adequacy_ulift`,
  `comega_theorem_iff_valid`.
- `Papers.arxiv_2210_08070.h3_himp_table`, `m3_negSets`, `m3_top_mem_negSet`,
  `m3_negSet_top_eq_univ`, `m3ParaconsistentVal`, `m3ParaconsistentVal_eval`,
  `not_comegaProvable_explosion_imp`, `not_comegaProvable_explosion_set`.
- `Papers.arxiv_2210_08070.godel_three_and_prelinear_schemas`, `comegaN_adequacy`,
  `comegaInfty_adequacy`, `isChainBounded_fin_three_iff`,
  `m3_validates_comegaThree_and_comegaInfty`, `literal_godel_three_m3_counterexample`.

## Source correspondence

All references point to `main.tex` (lines 179–285, Section 2):

- Lines 181–205 (`C_\omega` Hilbert system `(A1)`–`(A10)` and Modus Ponens): `ComegaProvable` and
  literal-typo system `ComegaLiteralProvable`.
- Lines 211–240 (Definition 2.1, saturated structure, Lindenbaum structure,
  substructures, and valuations `(v1)`–`(v3)`): `fidelStructure_conditions`, `fidelStructure_iff`
  (noting `FidelStructure` imposes universal `∀ x' ∈ N_x, x ⊔ x' = ⊤` so every $C_\omega$-
  structure embeds into the saturated one at lines 231–232 and validates `(A9)`),
  `substructure_saturated_and_mem`, `lindenbaum_equiv_iff`, `lindenbaum_congruence`,
  `lindenbaum_structure_characterization`, `fidelValuation_iff`, `IsLiteralFidelNegation`,
  `literalDefestrucEval`, and `literal_defestruc_bool_counterexample`.
- Lines 244–247 (Theorem 2.2, strong adequacy of $C_\omega$): `comega_adequacy`,
  `comega_adequacy_ulift`, `comega_theorem_iff_valid`.
- Lines 252–272 (`\mathcal{M}_3`, Table 1, and paraconsistency):
  `h3_himp_table`, `m3_negSets`, `m3_top_mem_negSet`, `m3_negSet_top_eq_univ`,
  `m3ParaconsistentVal`, `not_comegaProvable_explosion_imp`,
  `not_comegaProvable_explosion_set`.
- Lines 274–284 and 438 (`(G_n)`, `(L)`, extensions $C_{\omega, n}$ and $C_{\omega, \infty}$, and
  strong adequacy Theorem 2.3; standard `n`-chain boundedness uses `n` implications on `n + 1`
  formulas `α_0, ..., α_n` so `Fin n` — and $\mathcal{M}_3$ on `Fin 3` for $C_{\omega, 3}$ at
  line 438 — validates `(G_n)`): `godel_three_and_prelinear_schemas`,
  `isChainBounded_fin_three_iff`, `comegaN_adequacy`, `comegaInfty_adequacy`,
  `m3_validates_comegaThree_and_comegaInfty`, and `literal_godel_three_m3_counterexample`.
-/

universe u v w

public section

namespace Papers.arxiv_2210_08070

open Paraconsistent
open Paraconsistent.ComegaFormula (var)

/-! ### 1. Literal Axiom `(A8)` Erratum and `Bool` Matrix Countermodel -/

/-- Literal Hilbert provability in $C_\omega$ using the printed conjunction formula
`(φ → χ) → ((ψ → χ) → ((φ ∧ ψ) → χ))` in place of disjunction elimination for `(A8)`. -/
inductive ComegaLiteralProvable {P : Type u} (Γ : Set (ComegaFormula P)) :
    ComegaFormula P → Prop where
  /-- Hypothesis rule: every `φ ∈ Γ` is derivable. -/
  | hyp {φ : ComegaFormula P} (h : φ ∈ Γ) : ComegaLiteralProvable Γ φ
  /-- Modus Ponens: from `φ → ψ` and `φ`, infer `ψ`. -/
  | mp {φ ψ : ComegaFormula P} :
      ComegaLiteralProvable Γ (φ.imp ψ) → ComegaLiteralProvable Γ φ → ComegaLiteralProvable Γ ψ
  /-- Positive implication axiom `(A1)`: `φ → (ψ → φ)`. -/
  | axA1 (φ ψ : ComegaFormula P) : ComegaLiteralProvable Γ (φ.imp (ψ.imp φ))
  /-- Implication distribution axiom `(A2)`: `(φ → (ψ → χ)) → ((φ → ψ) → (φ → χ))`. -/
  | axA2 (φ ψ χ : ComegaFormula P) :
      ComegaLiteralProvable Γ ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  /-- Conjunction left elimination `(A3)`: `(φ ∧ ψ) → φ`. -/
  | axA3 (φ ψ : ComegaFormula P) : ComegaLiteralProvable Γ ((φ.and ψ).imp φ)
  /-- Conjunction right elimination `(A4)`: `(φ ∧ ψ) → ψ`. -/
  | axA4 (φ ψ : ComegaFormula P) : ComegaLiteralProvable Γ ((φ.and ψ).imp ψ)
  /-- Conjunction introduction `(A5)`: `φ → (ψ → (φ ∧ ψ))`. -/
  | axA5 (φ ψ : ComegaFormula P) : ComegaLiteralProvable Γ (φ.imp (ψ.imp (φ.and ψ)))
  /-- Disjunction left introduction `(A6)`: `φ → (φ ∨ ψ)`. -/
  | axA6 (φ ψ : ComegaFormula P) : ComegaLiteralProvable Γ (φ.imp (φ.or ψ))
  /-- Disjunction right introduction `(A7)`: `ψ → (φ ∨ ψ)`. -/
  | axA7 (φ ψ : ComegaFormula P) : ComegaLiteralProvable Γ (ψ.imp (φ.or ψ))
  /-- Literal printed `(A8)` schema with conjunction: `(φ → χ) → ((ψ → χ) → ((φ ∧ ψ) → χ))`. -/
  | axA8Literal (φ ψ χ : ComegaFormula P) :
      ComegaLiteralProvable Γ ((φ.imp χ).imp ((ψ.imp χ).imp ((φ.and ψ).imp χ)))
  /-- Excluded middle `(A9)`: `φ ∨ ¬φ`. -/
  | axA9 (φ : ComegaFormula P) : ComegaLiteralProvable Γ (φ.or φ.neg)
  /-- Double-negation elimination `(A10)`: `¬¬φ → φ`. -/
  | axA10 (φ : ComegaFormula P) : ComegaLiteralProvable Γ (φ.neg.neg.imp φ)

/-- Every derivation in `ComegaLiteralProvable` is valid in `ComegaProvable`, as the conjunction
variant `(φ → χ) → ((ψ → χ) → ((φ ∧ ψ) → χ))` follows from `(A1)`–`(A3)` and Modus Ponens. -/
theorem ComegaLiteralProvable.to_comegaProvable {P : Type u} {Γ : Set (ComegaFormula P)}
    {φ : ComegaFormula P} (h : ComegaLiteralProvable Γ φ) : ComegaProvable Γ φ := by
  induction h with
  | hyp hmem => exact .hyp hmem
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | axA1 φ ψ => exact .axA1 φ ψ
  | axA2 φ ψ χ => exact .axA2 φ ψ χ
  | axA3 φ ψ => exact .axA3 φ ψ
  | axA4 φ ψ => exact .axA4 φ ψ
  | axA5 φ ψ => exact .axA5 φ ψ
  | axA6 φ ψ => exact .axA6 φ ψ
  | axA7 φ ψ => exact .axA7 φ ψ
  | axA8Literal φ ψ χ =>
    rw [← ComegaProvable.insert_iff, ← ComegaProvable.insert_iff, ← ComegaProvable.insert_iff]
    let Δ := insert (φ.and ψ) (insert (ψ.imp χ) (insert (φ.imp χ) Γ))
    have hφψ : ComegaProvable Δ (φ.and ψ) := .hyp (Set.mem_insert _ _)
    have hφχ : ComegaProvable Δ (φ.imp χ) :=
      .hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    exact .mp hφχ hφψ.and_elim_left
  | axA9 φ => exact .axA9 φ
  | axA10 φ => exact .axA10 φ

/-- Two-valued `Bool` countermodel evaluation interpreting conjunction, implication, and negation
classically while interpreting disjunction constantly as `true`. -/
def literalCounterEval {P : Type u} (v₀ : P → Bool) : ComegaFormula P → Bool
  | .var p => v₀ p
  | .and φ ψ => literalCounterEval v₀ φ && literalCounterEval v₀ ψ
  | .or _ _ => true
  | .imp φ ψ => (!literalCounterEval v₀ φ) || literalCounterEval v₀ ψ
  | .neg φ => !literalCounterEval v₀ φ

@[simp] theorem literalCounterEval_var {P : Type u} (v₀ : P → Bool) (p : P) :
    literalCounterEval v₀ (var p) = v₀ p := by rfl

@[simp] theorem literalCounterEval_and {P : Type u} (v₀ : P → Bool) (φ ψ : ComegaFormula P) :
    literalCounterEval v₀ (φ.and ψ) = (literalCounterEval v₀ φ && literalCounterEval v₀ ψ) := by
  rfl

@[simp] theorem literalCounterEval_or {P : Type u} (v₀ : P → Bool) (φ ψ : ComegaFormula P) :
    literalCounterEval v₀ (φ.or ψ) = true := by rfl

@[simp] theorem literalCounterEval_imp {P : Type u} (v₀ : P → Bool) (φ ψ : ComegaFormula P) :
    literalCounterEval v₀ (φ.imp ψ) =
      ((!literalCounterEval v₀ φ) || literalCounterEval v₀ ψ) := by rfl

@[simp] theorem literalCounterEval_neg {P : Type u} (v₀ : P → Bool) (φ : ComegaFormula P) :
    literalCounterEval v₀ φ.neg = !literalCounterEval v₀ φ := by rfl

/-- Soundness of `ComegaLiteralProvable` under `literalCounterEval`: every literal axiom
`(A1)`–`(A10)` (with conjunction in `(A8)`) evaluates to `true`, and Modus Ponens preserves
`true`. -/
theorem ComegaLiteralProvable.eval_eq_true {P : Type u} {Γ : Set (ComegaFormula P)}
    {φ : ComegaFormula P} (v₀ : P → Bool) (h : ComegaLiteralProvable Γ φ)
    (hv : ∀ θ ∈ Γ, literalCounterEval v₀ θ = true) :
    literalCounterEval v₀ φ = true := by
  induction h with
  | hyp hmem => exact hv _ hmem
  | mp _ _ ih₁ ih₂ => rw [literalCounterEval_imp, ih₂] at ih₁; simpa using ih₁
  | axA1 φ ψ =>
    simp only [literalCounterEval_imp]
    cases literalCounterEval v₀ φ <;> cases literalCounterEval v₀ ψ <;> decide
  | axA2 φ ψ χ | axA8Literal φ ψ χ =>
    simp only [literalCounterEval_imp, literalCounterEval_and]
    cases literalCounterEval v₀ φ <;> cases literalCounterEval v₀ ψ <;>
      cases literalCounterEval v₀ χ <;> decide
  | axA3 φ ψ | axA4 φ ψ | axA5 φ ψ =>
    simp only [literalCounterEval_imp, literalCounterEval_and]
    cases literalCounterEval v₀ φ <;> cases literalCounterEval v₀ ψ <;> decide
  | axA6 φ ψ =>
    simp only [literalCounterEval_imp, literalCounterEval_or]
    cases literalCounterEval v₀ φ <;> decide
  | axA7 φ ψ =>
    simp only [literalCounterEval_imp, literalCounterEval_or]
    cases literalCounterEval v₀ ψ <;> decide
  | axA9 φ => exact literalCounterEval_or v₀ φ φ.neg
  | axA10 φ =>
    simp only [literalCounterEval_imp, literalCounterEval_neg]
    cases literalCounterEval v₀ φ <;> decide

/-- Disjunction elimination `(p → r) → ((q → r) → ((p ∨ q) → r))` is provable in `ComegaProvable`
and semantically valid across all Fidel structures, yet unprovable in `ComegaLiteralProvable`. -/
theorem not_comegaLiteralProvable_axA8 {P : Type u} (p q r : P) :
    ComegaProvable (∅ : Set (ComegaFormula P))
        (((var p).imp (var r)).imp
          (((var q).imp (var r)).imp (((var p).or (var q)).imp (var r)))) ∧
      ComegaFormula.SemEntails.{u, v} (∅ : Set (ComegaFormula P))
        (((var p).imp (var r)).imp
          (((var q).imp (var r)).imp (((var p).or (var q)).imp (var r)))) ∧
      ¬ ComegaLiteralProvable (∅ : Set (ComegaFormula P))
        (((var p).imp (var r)).imp
          (((var q).imp (var r)).imp (((var p).or (var q)).imp (var r)))) := by
  have hprov : ComegaProvable (∅ : Set (ComegaFormula P)) _ :=
    ComegaProvable.axA8 (var p) (var q) (var r)
  refine ⟨hprov, hprov.to_semEntails, fun hlit ↦ ?_⟩
  have heval := hlit.eval_eq_true (fun _ ↦ false) (by simp)
  simp at heval

/-- Over any nonempty variable type `P`, the literal conjunction schema `(A8)` refutes strong
adequacy (`ComegaLiteralProvable Γ φ ↔ Γ ⊨ φ`). -/
theorem literal_axA8_refutes_adequacy {P : Type u} [Nonempty P] :
    ¬ (∀ (Γ : Set (ComegaFormula P)) (φ : ComegaFormula P),
        ComegaLiteralProvable Γ φ ↔ ComegaFormula.SemEntails.{u, v} Γ φ) := by
  intro hadeq
  let p : P := Classical.arbitrary P
  obtain ⟨_, hsem, hnlit⟩ := not_comegaLiteralProvable_axA8.{u, v} p p p
  exact hnlit ((hadeq ∅ _).mpr hsem)

/-! ### 2. Fidel $C_\omega$-Structures, Saturated Structures, Lindenbaum Algebra, Valuations -/

/-- Every `S : FidelStructure A` satisfies existential condition `(i)`, double-negation condition
`(ii)`, and universal excluded middle `∀ x, ∀ x' ∈ S.negSet x, x ⊔ x' = ⊤`. -/
theorem fidelStructure_conditions {A : Type u} [GeneralizedHeytingAlgebra A]
    (S : FidelStructure A) :
    (∀ x : A, ∃ x' ∈ S.negSet x, x ⊔ x' = ⊤) ∧
      (∀ x : A, ∀ x' ∈ S.negSet x, ∃ x'' ∈ S.negSet x', x'' ≤ x) ∧
      (∀ x : A, ∀ x' ∈ S.negSet x, x ⊔ x' = ⊤) :=
  ⟨fun x ↦ let ⟨x', hx'⟩ := S.nonempty_negSet x; ⟨x', hx', S.sup_eq_top_of_mem hx'⟩,
   fun _ _ hx' ↦ S.exists_le_of_mem hx', fun _ _ hx' ↦ S.sup_eq_top_of_mem hx'⟩

/-- Characterization of families `N : A → Set A` forming a `FidelStructure A` via existential
condition `(i)`, double-negation condition `(ii)`, and universal excluded middle. -/
theorem fidelStructure_iff {A : Type u} [GeneralizedHeytingAlgebra A] (N : A → Set A) :
    (∃ S : FidelStructure A, S.negSet = N) ↔
      (∀ x : A, ∃ x' ∈ N x, x ⊔ x' = ⊤) ∧
        (∀ x : A, ∀ x' ∈ N x, ∃ x'' ∈ N x', x'' ≤ x) ∧
        (∀ x : A, ∀ x' ∈ N x, x ⊔ x' = ⊤) :=
  ⟨fun ⟨S, hN⟩ ↦ hN ▸ fidelStructure_conditions S,
   fun ⟨hi, hii, huniv⟩ ↦
     ⟨⟨N, fun x ↦ let ⟨x', hx', _⟩ := hi x; ⟨x', hx'⟩,
       fun {x y} ↦ huniv x y, fun {x y} ↦ hii x y⟩, rfl⟩⟩

/-- Saturated $C_\omega$-structure membership and universal substructure embedding of every
`S : FidelStructure A` into `FidelStructure.saturated A`. -/
theorem substructure_saturated_and_mem {A : Type u} [GeneralizedHeytingAlgebra A]
    (S : FidelStructure A) :
    (∀ x y : A, y ∈ (FidelStructure.saturated A).negSet x ↔ x ⊔ y = ⊤) ∧
      S.IsSubstructure (FidelStructure.saturated A) (GeneralizedHeytingHom.id A) ∧
      (∀ x : A, S.negSet x ⊆ (FidelStructure.saturated A).negSet x) :=
  ⟨fun _ _ ↦ FidelStructure.mem_saturated_negSet_iff, S.substructure_saturated,
   fun _ _ hy ↦ FidelStructure.mem_saturated_negSet_iff.mpr (S.sup_eq_top_of_mem hy)⟩

/-- Syntactic characterization of Lindenbaum equivalence:
`α ≡_Γ β` holds if and only if `Γ ⊢ (α → β) ∧ (β → α)`. -/
theorem lindenbaum_equiv_iff {P : Type u} {Γ : Set (ComegaFormula P)} {α β : ComegaFormula P} :
    (comegaLindenbaumSetoid Γ).r α β ↔ ComegaProvable Γ ((α.imp β).and (β.imp α)) := by
  rw [comegaLindenbaumSetoid_r, ComegaFormula.biimp_def]

/-- Congruence of `comegaLindenbaumSetoid Γ` with respect to `∧`, `∨`, and `→`. -/
theorem lindenbaum_congruence {P : Type u} {Γ : Set (ComegaFormula P)}
    {α₁ α₂ β₁ β₂ : ComegaFormula P}
    (hα : (comegaLindenbaumSetoid Γ).r α₁ α₂) (hβ : (comegaLindenbaumSetoid Γ).r β₁ β₂) :
    (comegaLindenbaumSetoid Γ).r (α₁.and β₁) (α₂.and β₂) ∧
      (comegaLindenbaumSetoid Γ).r (α₁.or β₁) (α₂.or β₂) ∧
      (comegaLindenbaumSetoid Γ).r (α₁.imp β₁) (α₂.imp β₂) := by
  let _ : Nonempty P := ⟨α₁.defaultVar⟩
  simp only [comegaLindenbaumSetoid_r, ← FidelLindenbaum.mk_eq_mk_iff] at hα hβ ⊢
  simp [hα, hβ]

/-- Quotient operations, top element `|α → α|_Γ = ⊤`, and negation sets
`N_{|α|_Γ} = {|¬γ|_Γ : γ ≡_Γ α}` on Fidel's Lindenbaum structure `lindenbaumStructure Γ`. -/
theorem lindenbaum_structure_characterization {P : Type u} [Nonempty P]
    (Γ : Set (ComegaFormula P)) (α β : ComegaFormula P) :
    FidelLindenbaum.mk Γ (α.and β) = FidelLindenbaum.mk Γ α ⊓ FidelLindenbaum.mk Γ β ∧
      FidelLindenbaum.mk Γ (α.or β) = FidelLindenbaum.mk Γ α ⊔ FidelLindenbaum.mk Γ β ∧
      FidelLindenbaum.mk Γ (α.imp β) = FidelLindenbaum.mk Γ α ⇨ FidelLindenbaum.mk Γ β ∧
      FidelLindenbaum.mk Γ (α.imp α) = ⊤ ∧
      ∀ y : FidelLindenbaum Γ,
        y ∈ (FidelLindenbaum.lindenbaumStructure Γ).negSet (FidelLindenbaum.mk Γ α) ↔
          ∃ γ : ComegaFormula P,
            (comegaLindenbaumSetoid Γ).r γ α ∧ y = FidelLindenbaum.mk Γ γ.neg := by
  refine ⟨FidelLindenbaum.mk_inf α β, FidelLindenbaum.mk_sup α β,
    FidelLindenbaum.mk_himp α β, FidelLindenbaum.mk_imp_self α, fun y ↦ ?_⟩
  simp [FidelLindenbaum.mem_lindenbaumStructure_negSet_iff, FidelLindenbaum.mk_eq_mk_iff]

/-- Characterization of $C_\omega$-valuations `f : ComegaFormula P → A` into
`S : FidelStructure A` via homomorphism conditions on `∧`, `∨`, `→` together with
`f(¬α) ∈ N_{f(α)}` and `f(¬¬α) ≤ f(α)`. -/
theorem fidelValuation_iff {P : Type u} {A : Type v} [GeneralizedHeytingAlgebra A]
    (S : FidelStructure A) (f : ComegaFormula P → A) :
    (∃ v : FidelValuation P S, ⇑v = f) ↔
      (∀ α β, f (α.and β) = f α ⊓ f β) ∧ (∀ α β, f (α.or β) = f α ⊔ f β) ∧
        (∀ α β, f (α.imp β) = f α ⇨ f β) ∧ (∀ α, f α.neg ∈ S.negSet (f α)) ∧
        (∀ α, f α.neg.neg ≤ f α) :=
  ⟨fun ⟨v, hv⟩ ↦ hv ▸ ⟨v.map_and, v.map_or, v.map_imp, v.map_neg_mem, v.map_neg_neg_le⟩,
   fun ⟨ha, ho, hi, hn, hnn⟩ ↦ ⟨⟨f, ha, ho, hi, hn, hnn⟩, rfl⟩⟩

/-- Literal condition from printed Definition 2.1 (`main.tex:211–217`): existential
condition `(i)` (`∃ x' ∈ N x, x ⊔ x' = ⊤`) together with double-negation condition `(ii)`
(`∀ x' ∈ N x, ∃ x'' ∈ N x', x'' ≤ x`), without universal `∀ x' ∈ N x, x ⊔ x' = ⊤`. -/
def IsLiteralFidelNegation {A : Type u} [GeneralizedHeytingAlgebra A] (N : A → Set A) : Prop :=
  (∀ x : A, ∃ x' ∈ N x, x ⊔ x' = ⊤) ∧
    (∀ x : A, ∀ x' ∈ N x, ∃ x'' ∈ N x', x'' ≤ x)

/-- Definitional characterization of `IsLiteralFidelNegation`. -/
theorem isLiteralFidelNegation_def {A : Type u} [GeneralizedHeytingAlgebra A] (N : A → Set A) :
    IsLiteralFidelNegation N =
      ((∀ x : A, ∃ x' ∈ N x, x ⊔ x' = ⊤) ∧
        (∀ x : A, ∀ x' ∈ N x, ∃ x'' ∈ N x', x'' ≤ x)) := by rfl

@[simp, grind =] theorem isLiteralFidelNegation_iff {A : Type u} [GeneralizedHeytingAlgebra A]
    {N : A → Set A} :
    IsLiteralFidelNegation N ↔
      (∀ x : A, ∃ x' ∈ N x, x ⊔ x' = ⊤) ∧
        (∀ x : A, ∀ x' ∈ N x, ∃ x'' ∈ N x', x'' ≤ x) := by exact Iff.rfl

/-- Two-valued `Bool` evaluation interpreting positive connectives classically while setting every
negated formula `¬φ` to `false`. -/
def literalDefestrucEval {P : Type u} (v₀ : P → Bool) : ComegaFormula P → Bool
  | .var p => v₀ p
  | .and φ ψ => literalDefestrucEval v₀ φ ⊓ literalDefestrucEval v₀ ψ
  | .or φ ψ => literalDefestrucEval v₀ φ ⊔ literalDefestrucEval v₀ ψ
  | .imp φ ψ => literalDefestrucEval v₀ φ ⇨ literalDefestrucEval v₀ ψ
  | .neg _ => false

@[simp] theorem literalDefestrucEval_var {P : Type u} (v₀ : P → Bool) (p : P) :
    literalDefestrucEval v₀ (var p) = v₀ p := by rfl

@[simp] theorem literalDefestrucEval_and {P : Type u} (v₀ : P → Bool)
    (φ ψ : ComegaFormula P) :
    literalDefestrucEval v₀ (φ.and ψ) =
      literalDefestrucEval v₀ φ ⊓ literalDefestrucEval v₀ ψ := by rfl

@[simp] theorem literalDefestrucEval_or {P : Type u} (v₀ : P → Bool)
    (φ ψ : ComegaFormula P) :
    literalDefestrucEval v₀ (φ.or ψ) =
      literalDefestrucEval v₀ φ ⊔ literalDefestrucEval v₀ ψ := by rfl

@[simp] theorem literalDefestrucEval_imp {P : Type u} (v₀ : P → Bool)
    (φ ψ : ComegaFormula P) :
    literalDefestrucEval v₀ (φ.imp ψ) =
      literalDefestrucEval v₀ φ ⇨ literalDefestrucEval v₀ ψ := by rfl

@[simp] theorem literalDefestrucEval_neg {P : Type u} (v₀ : P → Bool) (φ : ComegaFormula P) :
    literalDefestrucEval v₀ φ.neg = false := by rfl

/-- Counterexample to the literal existential Definition 2.1 (`main.tex:211–217`):
taking `N _ := Set.univ` over `Bool` satisfies `IsLiteralFidelNegation N`, yet fails substructure
embedding into `FidelStructure.saturated Bool`, and `literalDefestrucEval` satisfies `(v1)`–`(v3)`
relative to `N` while falsifying `(A9)` `p ∨ ¬p`. -/
theorem literal_defestruc_bool_counterexample {P : Type u} (p : P) :
    let N : Bool → Set Bool := fun _ ↦ Set.univ
    let v := literalDefestrucEval (fun _ : P ↦ false)
    IsLiteralFidelNegation N ∧
      ¬ (∀ x : Bool, N x ⊆ (FidelStructure.saturated Bool).negSet x) ∧
      (∀ α β, v (α.and β) = v α ⊓ v β) ∧
      (∀ α β, v (α.or β) = v α ⊔ v β) ∧
      (∀ α β, v (α.imp β) = v α ⇨ v β) ∧
      (∀ α, v α.neg ∈ N (v α)) ∧
      (∀ α, v α.neg.neg ≤ v α) ∧
      (ComegaProvable (∅ : Set (ComegaFormula P)) ((var p).or (var p).neg) ∧
        v ((var p).or (var p).neg) ≠ ⊤) := by
  refine ⟨⟨fun x ↦ ⟨true, Set.mem_univ _, by simp⟩,
      fun _ _ _ ↦ ⟨false, Set.mem_univ _, bot_le⟩⟩,
    fun hsub ↦ ?_,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun _ ↦ Set.mem_univ _, fun _ ↦ bot_le,
    ComegaProvable.axA9 (var p), ?_⟩
  · have hmem : (false : Bool) ∈ (FidelStructure.saturated Bool).negSet false :=
      hsub false (Set.mem_univ false)
    rw [FidelStructure.mem_saturated_negSet_iff] at hmem
    exact Bool.false_ne_true hmem
  · simp [literalDefestrucEval]

/-! ### 3. Strong Adequacy for $C_\omega$ -/

/-- Strong soundness and completeness of $C_\omega$ (`Γ ⊢ α ↔ Γ ⊨ α`) in the formula universe,
proved via evaluation soundness and Fidel's canonical valuation on `lindenbaumStructure Γ`. -/
theorem comega_adequacy {P : Type u} {Γ : Set (ComegaFormula P)} {α : ComegaFormula P} :
    ComegaProvable Γ α ↔ ComegaFormula.SemEntails.{u, u} Γ α := by
  rw [ComegaFormula.semEntails_iff]
  refine ⟨fun h _ _ _ v hv ↦ h.eval_eq_top hv, fun h ↦ ?_⟩
  let _ : Nonempty P := ⟨α.defaultVar⟩
  have htop := h (FidelLindenbaum Γ) (FidelLindenbaum.lindenbaumStructure Γ)
    (FidelLindenbaum.canonVal Γ) (FidelLindenbaum.modelsTheory_canonVal Γ)
  rwa [FidelLindenbaum.canonVal_apply, FidelLindenbaum.mk_eq_top_iff] at htop

/-- Universe-lifted strong soundness and completeness of $C_\omega$:
`ComegaProvable Γ α ↔ ComegaFormula.SemEntails.{u, max u w} Γ α`. -/
theorem comega_adequacy_ulift {P : Type u} {Γ : Set (ComegaFormula P)} {α : ComegaFormula P} :
    ComegaProvable Γ α ↔ ComegaFormula.SemEntails.{u, max u w} Γ α :=
  ComegaProvable.iff_semEntails_ulift.{u, w}

/-- Theoremhood in $C_\omega$ (`∅ ⊢ α`) coincides with semantic validity (`v α = ⊤` for all
$C_\omega$-structures and valuations). -/
theorem comega_theorem_iff_valid {P : Type u} {α : ComegaFormula P} :
    ComegaProvable (∅ : Set (ComegaFormula P)) α ↔
      ∀ (A : Type (max u w)) [GeneralizedHeytingAlgebra A] (S : FidelStructure A)
        (v : FidelValuation P S), v α = ⊤ := by
  rw [comega_adequacy_ulift.{u, w}, ComegaFormula.semEntails_iff]
  exact ⟨fun h A _ S v ↦ h A S v (FidelValuation.modelsTheory_empty v),
    fun h A _ S v _ ↦ h A S v⟩

/-! ### 4. Three-Valued Gödel Structure $\mathcal{M}_3$, Implication Table, Paraconsistency -/

private lemma fin3_exhaust (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  rcases x with ⟨_ | _ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private lemma fin3_himp_eq {a b c : Fin 3} (hiff : ∀ z : Fin 3, z ⊓ a ≤ b ↔ z ≤ c) :
    a ⇨ b = c :=
  eq_of_forall_le_iff fun z ↦ le_himp_iff.trans (hiff z)

/-- Verification of all nine entries of the three-valued Gödel implication table on `Fin 3`
(`0 ↦ 0`, `1/2 ↦ 1`, `1 ↦ 2`). -/
theorem h3_himp_table :
    ((0 : Fin 3) ⇨ 0 = 2 ∧ (0 : Fin 3) ⇨ 1 = 2 ∧ (0 : Fin 3) ⇨ 2 = 2) ∧
      ((1 : Fin 3) ⇨ 0 = 0 ∧ (1 : Fin 3) ⇨ 1 = 2 ∧ (1 : Fin 3) ⇨ 2 = 2) ∧
      ((2 : Fin 3) ⇨ 0 = 0 ∧ (2 : Fin 3) ⇨ 1 = 1 ∧ (2 : Fin 3) ⇨ 2 = 2) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    exact fin3_himp_eq fun z ↦ by rcases fin3_exhaust z with rfl | rfl | rfl <;> decide

/-- Explicit negation sets of $\mathcal{M}_3 = \mathrm{FidelStructure.m3}$ on `Fin 3`:
`N_0 = {2}`, `N_1 = {2}`, and `N_2 = {0, 1, 2}`. -/
theorem m3_negSets :
    FidelStructure.m3.negSet 0 = {2} ∧ FidelStructure.m3.negSet 1 = {2} ∧
      FidelStructure.m3.negSet 2 = {0, 1, 2} := by
  refine ⟨FidelStructure.m3_negSet_zero, FidelStructure.m3_negSet_one, ?_⟩
  rw [FidelStructure.m3_negSet_two]
  ext x; simp [fin3_exhaust x]

/-- Every negation set of `FidelStructure.m3` contains `⊤` (`2 : Fin 3`). -/
theorem m3_top_mem_negSet (x : Fin 3) : (⊤ : Fin 3) ∈ FidelStructure.m3.negSet x := by
  change (2 : Fin 3) ∈ FidelStructure.m3.negSet x
  rcases fin3_exhaust x with rfl | rfl | rfl <;> simp

/-- The negation set of `⊤` (`2 : Fin 3`) in `FidelStructure.m3` is `Set.univ`. -/
theorem m3_negSet_top_eq_univ : FidelStructure.m3.negSet (⊤ : Fin 3) = Set.univ :=
  FidelStructure.m3_negSet_two

/-- Canonical paraconsistent valuation on $\mathcal{M}_3$ assigning `v(p) = 1` (representing
`1/2`), `v(¬p) = 2` (representing `1`), and `v(q) = 0` for every variable `q ≠ p`. -/
noncomputable def m3ParaconsistentVal {P : Type u} (p : P) :
    FidelValuation P FidelStructure.m3 := by
  classical
  exact FidelValuation.standard FidelStructure.m3 m3_top_mem_negSet m3_negSet_top_eq_univ
    (fun r ↦ if r = p then 1 else 0)

/-- Evaluation of `m3ParaconsistentVal p` at `var p` is `1` (`1/2`), at `(var p).neg` is `2`
(`1`), and at `var q` for `p ≠ q` is `0`, yielding `v((¬p ∧ p) → q) = 0 ≠ ⊤`. -/
theorem m3ParaconsistentVal_eval {P : Type u} {p q : P} (hpq : p ≠ q) :
    m3ParaconsistentVal p (var p) = 1 ∧ m3ParaconsistentVal p (var p).neg = 2 ∧
      m3ParaconsistentVal p (var q) = 0 ∧
      m3ParaconsistentVal p (((var p).neg.and (var p)).imp (var q)) = 0 := by
  classical
  let v₀ : P → Fin 3 := fun r ↦ if r = p then 1 else 0
  have hv : m3ParaconsistentVal p =
      FidelValuation.standard FidelStructure.m3 m3_top_mem_negSet m3_negSet_top_eq_univ v₀ := by
    dsimp only [m3ParaconsistentVal, v₀]
  have hp : m3ParaconsistentVal p (var p) = 1 := by
    rw [hv, FidelValuation.standard_var]; simp [v₀]
  have hnp : m3ParaconsistentVal p (var p).neg = 2 := by
    rw [hv]; exact FidelValuation.standard_neg_of_ne_neg _ _ _ _ fun _ h ↦ by cases h
  have hq : m3ParaconsistentVal p (var q) = 0 := by
    rw [hv, FidelValuation.standard_var]; simp [v₀, hpq.symm]
  refine ⟨hp, hnp, hq, ?_⟩
  rw [FidelValuation.map_imp, FidelValuation.map_and, hnp, hp, hq]
  have h21 : (2 : Fin 3) ⊓ 1 = 1 := by decide
  rw [h21, h3_himp_table.2.1.1]

private lemma pair_neg_to_imp {P : Type u} {Γ : Set (ComegaFormula P)} {p q : P}
    (h : ComegaProvable (Γ ∪ {(var p).neg, var p}) (var q)) :
    ComegaProvable Γ (((var p).neg.and (var p)).imp (var q)) := by
  have heq : Γ ∪ {(var p).neg, var p} = insert (var p).neg (insert (var p) Γ) := by
    ext θ; simp [or_left_comm]
  rw [heq] at h
  have h2 := ComegaProvable.insert_iff.mp (ComegaProvable.insert_iff.mp h)
  rw [← ComegaProvable.insert_iff]
  let Δ : Set (ComegaFormula P) := insert ((var p).neg.and (var p)) Γ
  have hboth : ComegaProvable Δ ((var p).neg.and (var p)) := .hyp (Set.mem_insert _ _)
  exact .mp (.mp (h2.mono (Set.subset_insert _ _)) hboth.and_elim_right) hboth.and_elim_left

/-- Paraconsistency of $C_\omega$ in implicational form (`∅ ⊬ (¬p ∧ p) → q` for `p ≠ q`),
deduced directly from `comega_theorem_iff_valid` and `m3ParaconsistentVal`. -/
theorem not_comegaProvable_explosion_imp {P : Type u} {p q : P} (hpq : p ≠ q) :
    ¬ ComegaProvable (∅ : Set (ComegaFormula P)) (((var p).neg.and (var p)).imp (var q)) := by
  rw [comega_theorem_iff_valid.{u, 0}]
  intro hvalid
  let instU : GeneralizedHeytingAlgebra (ULift.{u} (Fin 3)) :=
    Equiv.ulift.generalizedHeytingAlgebra
  let eo : @OrderIso (ULift.{u} (Fin 3)) (Fin 3) instU.toLE _ :=
    { toEquiv := Equiv.ulift, map_rel_iff' := Iff.rfl }
  have htop : m3ParaconsistentVal p (((var p).neg.and (var p)).imp (var q)) = ⊤ :=
    (@FidelValuation.postcompOrderIso_eq_top_iff P (Fin 3) (ULift.{u} (Fin 3)) _
      instU FidelStructure.m3 eo (m3ParaconsistentVal p) _).mp
      (@hvalid (ULift.{u} (Fin 3)) instU
        (@FidelStructure.comapOrderIso (Fin 3) (ULift.{u} (Fin 3)) _ instU eo FidelStructure.m3)
        (@FidelValuation.postcompOrderIso P (Fin 3) (ULift.{u} (Fin 3)) _
          instU FidelStructure.m3 eo (m3ParaconsistentVal p)))
  rw [(m3ParaconsistentVal_eval hpq).2.2.2] at htop
  exact absurd htop (by decide)

/-- Paraconsistency of $C_\omega$ in consequence form (`{¬p, p} ⊬ q` for `p ≠ q`), deduced from
`not_comegaProvable_explosion_imp` via the Deduction Theorem (`ComegaProvable.insert_iff`). -/
theorem not_comegaProvable_explosion_set {P : Type u} {p q : P} (hpq : p ≠ q) :
    ¬ ComegaProvable {(var p).neg, var p} (var q) := fun hset ↦
  not_comegaProvable_explosion_imp hpq (pair_neg_to_imp (by simpa using hset))

/-! ### 5. Extensions $C_{\omega, n}$ and $C_{\omega, \infty}$, Adequacy, and $\mathcal{M}_3$ -/

/-- Explicit unfolding of the `3`-chain Gödel schema `(G_3)` (`4` formulas, `3` implications) and
its provability in `ComegaNProvable 3`, alongside Dummett's prelinearity schema `(L)`
`(β → α) ∨ (α → β)` in `ComegaInftyProvable`. -/
theorem godel_three_and_prelinear_schemas {P : Type u} (Γ : Set (ComegaFormula P))
    (g : Fin 4 → ComegaFormula P) (α β : ComegaFormula P) :
    ComegaFormula.godelSchema (m := 2) g =
        ((g 0).imp (g 1)).or (((g 1).imp (g 2)).or ((g 2).imp (g 3))) ∧
      ComegaNProvable 3 Γ (ComegaFormula.godelSchema (m := 2) g) ∧
      ComegaInftyProvable Γ ((β.imp α).or (α.imp β)) := by
  refine ⟨?_, ComegaNProvable.axGodel rfl g, ComegaInftyProvable.axPrelinear α β⟩
  rw [ComegaFormula.godelSchema_def, ComegaFormula.foldOrFin_succ,
    ComegaFormula.foldOrFin_succ, ComegaFormula.foldOrFin_zero]
  rfl

/-- Strong soundness and completeness of $C_{\omega, n}$ in the formula universe and across
universe-lifted `n`-chain bounded Fidel structures. -/
theorem comegaN_adequacy {P : Type u} (n : ℕ) {Γ : Set (ComegaFormula P)}
    {α : ComegaFormula P} :
    (ComegaNProvable n Γ α ↔ ComegaFormula.SemNEntails.{u, u} n Γ α) ∧
      (ComegaNProvable n Γ α ↔ ComegaFormula.SemNEntails.{u, max u w} n Γ α) :=
  ⟨ComegaNProvable.iff_semNEntails, ComegaNProvable.iff_semNEntails_ulift.{u, w}⟩

/-- Strong soundness and completeness of $C_{\omega, \infty}$ in the formula universe and across
universe-lifted prelinear Fidel structures. -/
theorem comegaInfty_adequacy {P : Type u} {Γ : Set (ComegaFormula P)} {α : ComegaFormula P} :
    (ComegaInftyProvable Γ α ↔ ComegaFormula.SemInftyEntails.{u, u} Γ α) ∧
      (ComegaInftyProvable Γ α ↔ ComegaFormula.SemInftyEntails.{u, max u w} Γ α) :=
  ⟨ComegaInftyProvable.iff_semInftyEntails, ComegaInftyProvable.iff_semInftyEntails_ulift.{u, w}⟩

/-- Exact chain-boundedness threshold of the three-element Gödel chain `Fin 3`: for `1 ≤ n`,
`Fin 3` is `n`-chain bounded if and only if `3 ≤ n`. -/
theorem isChainBounded_fin_three_iff {n : ℕ} (hn : 1 ≤ n) :
    GeneralizedHeytingAlgebra.IsChainBounded (Fin 3) n ↔ 3 ≤ n := by
  refine ⟨fun hcb ↦ ?_,
    fun _ ↦ GeneralizedHeytingAlgebra.isChainBounded_fin_of_lt (k := 2) (by omega)⟩
  by_contra hlt
  have hcases : n = 1 ∨ n = 2 := by omega
  rcases hcases with rfl | rfl
  · rw [GeneralizedHeytingAlgebra.isChainBounded_iff] at hcb
    have h1 := hcb (m := 0) rfl (fun i : Fin 2 ↦ if i = 0 then 2 else 0)
    rw [GeneralizedHeytingAlgebra.supFin_zero] at h1
    change (2 : Fin 3) ⇨ 0 = 2 at h1
    rw [h3_himp_table.2.2.1] at h1
    exact absurd h1 (by decide)
  · exact GeneralizedHeytingAlgebra.not_isChainBounded_fin_three_two hcb

/-- The three-element Gödel Fidel structure $\mathcal{M}_3$ validates both $C_{\omega, 3}$ and
$C_{\omega, \infty}$, and `m3ParaconsistentVal` witnesses non-explosion for both $C_{\omega, n}$
(`3 ≤ n`) and $C_{\omega, \infty}$. -/
theorem m3_validates_comegaThree_and_comegaInfty {P : Type u} {n : ℕ} (hn : 3 ≤ n)
    {p q : P} (hpq : p ≠ q) :
    GeneralizedHeytingAlgebra.IsChainBounded (Fin 3) 3 ∧
      GeneralizedHeytingAlgebra.IsPrelinear (Fin 3) ∧
      ¬ ComegaNProvable n {(var p).neg, var p} (var q) ∧
      ¬ ComegaInftyProvable {(var p).neg, var p} (var q) := by
  have hcb3 : GeneralizedHeytingAlgebra.IsChainBounded (Fin 3) 3 :=
    (isChainBounded_fin_three_iff (by omega)).mpr (le_refl 3)
  have hcbn : GeneralizedHeytingAlgebra.IsChainBounded (Fin 3) n :=
    (isChainBounded_fin_three_iff (by omega)).mpr hn
  have hpre : GeneralizedHeytingAlgebra.IsPrelinear (Fin 3) :=
    GeneralizedHeytingAlgebra.isPrelinear_of_linearOrder (Fin 3)
  refine ⟨hcb3, hpre, fun hN ↦ ?_, fun hInf ↦ ?_⟩
  · have himp : ComegaNProvable n ∅ (((var p).neg.and (var p)).imp (var q)) := by
      rw [comegaNProvable_iff] at hN ⊢
      exact pair_neg_to_imp (by simpa [Set.union_comm] using hN)
    have htop := himp.eval_eq_top hcbn (FidelValuation.modelsTheory_empty (m3ParaconsistentVal p))
    rw [(m3ParaconsistentVal_eval hpq).2.2.2] at htop
    exact absurd htop (by decide)
  · have himp : ComegaInftyProvable ∅ (((var p).neg.and (var p)).imp (var q)) := by
      rw [comegaInftyProvable_iff] at hInf ⊢
      exact pair_neg_to_imp (by simpa [Set.union_comm] using hInf)
    have htop := himp.eval_eq_top hpre (FidelValuation.modelsTheory_empty (m3ParaconsistentVal p))
    rw [(m3ParaconsistentVal_eval hpq).2.2.2] at htop
    exact absurd htop (by decide)

/-- Counterexample for the literal index bound printed in `(G_n)` (`main.tex:277`): on
`FidelStructure.m3` (`Fin 3`), `FidelValuation.standard` falsifies both the `n - 2 = 1`-implication
schema (`godelSchema (m := 0) var` on `Fin 2`) and the `n - 1 = 2`-implication schema
(`godelSchema (m := 1) var` on `Fin 3`), whereas `FidelStructure.m3` validates
`godelSchema (m := 2) g` for every `g : Fin 4 → ComegaFormula P` (`ComegaNProvable 3`). -/
theorem literal_godel_three_m3_counterexample :
    let v₂ : FidelValuation (Fin 2) FidelStructure.m3 :=
      FidelValuation.standard FidelStructure.m3 m3_top_mem_negSet m3_negSet_top_eq_univ
        (fun i ↦ if i = 0 then 2 else 0)
    let v₃ : FidelValuation (Fin 3) FidelStructure.m3 :=
      FidelValuation.standard FidelStructure.m3 m3_top_mem_negSet m3_negSet_top_eq_univ
        (fun i ↦ match i with | 0 => 2 | 1 => 1 | 2 => 0)
    v₂ (ComegaFormula.godelSchema (m := 0) var) = 0 ∧
      v₂ (ComegaFormula.godelSchema (m := 0) var) ≠ ⊤ ∧
      v₃ (ComegaFormula.godelSchema (m := 1) var) = 1 ∧
      v₃ (ComegaFormula.godelSchema (m := 1) var) ≠ ⊤ ∧
      ∀ {P : Type u} (v : FidelValuation P FidelStructure.m3)
        (g : Fin 4 → ComegaFormula P),
        v (ComegaFormula.godelSchema (m := 2) g) = ⊤ := by
  refine ⟨?_, ?_, ?_, ?_, fun {P} v g ↦ ?_⟩
  · simp [FidelValuation.map_godelSchema, GeneralizedHeytingAlgebra.supFin_zero,
      FidelValuation.standard_var, h3_himp_table.2.2.1]
  · simp [FidelValuation.map_godelSchema, GeneralizedHeytingAlgebra.supFin_zero,
      FidelValuation.standard_var, h3_himp_table.2.2.1]
  · simp [FidelValuation.map_godelSchema, GeneralizedHeytingAlgebra.supFin_succ,
      GeneralizedHeytingAlgebra.supFin_zero, FidelValuation.standard_var,
      h3_himp_table.2.2.2.1, h3_himp_table.2.1.1]
  · simp only [FidelValuation.map_godelSchema, GeneralizedHeytingAlgebra.supFin_succ,
      GeneralizedHeytingAlgebra.supFin_zero, FidelValuation.standard_var]
    decide
  · exact (ComegaNProvable.axGodel (P := P) (n := 3) (m := 2) (Γ := ∅) rfl g).eval_eq_top
      ((isChainBounded_fin_three_iff (by omega)).mpr (le_refl 3))
      (FidelValuation.modelsTheory_empty v)

end Papers.arxiv_2210_08070

end
