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

public import Papers.arxiv_2210_08070.RefinabilityAndAbsoluteness

/-!
# $ZFC_\omega$ Axiom Sets, Direct Axiom Validation, and Empty Set Erratum

This module formalizes the axiom systems of $ZFC_\omega$ (`ZFCOmegaSetAxioms`,
`ZFCOmegaLiteralSetAxioms`), extensional uniqueness of the empty set and von Neumann successor,
Boolean Leibniz validity (`boolean_isLeibniz`), direct validations of all nine axiom schemas in
Fidel-structure-valued Leibniz models (`models_*`, `zfcOmega_validates_*`), the literal Empty Set
erratum disproof on $\mathbf{V}^{\mathcal{M}_3}$ (`eval_emptySetNegEqSentence_of_const`,
`m3StandardValuation_emptySetNegEqSentence_eq_zero`), and the failure of Unrestricted
Comprehension (`eval_comprehensionParadoxSentence_eq_bot`) under standard Lean axioms.

## Main declarations

- `emptySetNegEqSentence`, `ZFCOmegaSetAxioms`, `ZFCOmegaLiteralSetAxioms`,
  `hvEq_eq_top_of_forall_hvMem_eq`, `hvEq_empty_eq_iInf`, `empty_unique_hvEq`, `bvSucc`,
  `hvMem_bvSucc`, `bvSucc_unique_hvEq`.
- `boolean_isLeibniz`, `models_extensionalitySentence`, `models_extensionalityBidirSentence`,
  `models_pairingSentence`, `models_unionSentence`, `models_powersetSentence`,
  `models_separationAxiom`, `models_collectionAxiom`, `models_emptySetSentence`,
  `models_emptySetNegEqSentence_of_neg_eq_self_bot`, `boolean_models_emptySetNegEqSentence`,
  `eval_emptySetNegEqSentence_standard_eq_bot`, `not_standard_models_emptySetNegEqSentence`,
  `models_infinitySentence`, `models_inductionAxiom`, `eval_comprehensionParadoxSentence_eq_bot`,
  `not_models_comprehensionParadoxSentence`.
- `zfcOmega_validates_extensionality`, `zfcOmega_validates_pairing`,
  `zfcOmega_validates_powerset`, `zfcOmega_validates_union`, `zfcOmega_validates_separation`,
  `zfcOmega_validates_emptySet`, `zfcOmega_validates_emptySetLiteral_of_neg_eq_self_bot`,
  `zfcOmega_validates_infinity`, `zfcOmega_validates_collection`, `zfcOmega_validates_induction`.
- `eval_emptySetNegEqSentence_of_const`, `not_exists_bvSet_forall_hvMem_eq_of_ne_bot`,
  `m3StandardValuation_isLeibniz`, `m3StandardValuation_neg_eq_self`,
  `m3StandardValuation_not_exists_emptySetNegEq_witness`,
  `m3StandardValuation_emptySetNegEqSentence_eq_zero`,
  `not_m3StandardValuation_models_emptySetNegEqSentence`,
  `not_m3StandardValuation_models_zfcOmegaLiteralSetAxioms`, `m3HalfTopValuation_neg_eq_self`,
  `m3HalfTopValuation_emptySetNegEqSentence_eq_zero`,
  `not_m3HalfTopValuation_models_emptySetNegEqSentence`.

## Source correspondence

All references point to `main.tex` (lines 482–516 and 575–727):
- Definition 5.1 (lines 485–516): `emptySetNegEqSentence`, `ZFCOmegaSetAxioms`,
  `ZFCOmegaLiteralSetAxioms`, `empty_unique_hvEq`, `bvSucc`, `hvMem_bvSucc`, `bvSucc_unique_hvEq`.
- Lines 575–705 (Subsection 5.1): `zfcOmega_validates_extensionality` (lines 582–596),
  `zfcOmega_validates_pairing` (lines 600–603), `zfcOmega_validates_powerset` (lines 607–624),
  `zfcOmega_validates_union` (lines 629–640), `zfcOmega_validates_separation` (lines 644–663),
  `zfcOmega_validates_emptySet` and `zfcOmega_validates_emptySetLiteral_of_neg_eq_self_bot`
  (lines 668–671), `zfcOmega_validates_infinity` (lines 675–678),
  `zfcOmega_validates_collection` (lines 681–694), `zfcOmega_validates_induction` (lines 697–702).
- Line 725 (Unrestricted Comprehension): `eval_comprehensionParadoxSentence_eq_bot`,
  `not_models_comprehensionParadoxSentence`.
-/

universe u v

public section

namespace Papers.arxiv_2210_08070

open Order Paraconsistent Forcing Forcing.BVSet SetFormula

/-! ### 1. Axiom Sets of $ZFC_\omega$ and Uniqueness of $\emptyset$ and $y^+$ -/

/-- Literal self-non-equality Empty Set sentence from Definition 5.1 (`main.tex:500`):
`∃ x ∀ z, z ∈ x ↔ ¬(z ≈ z)`. -/
def emptySetNegEqSentence {P : Type u} : SetFormula P 0 :=
  .ex (.all (.biimp (.mem (.bvar 0) (.bvar 1)) (.neg (.eq (.bvar 0) (.bvar 0)))))

/-- Definitional characterization of `emptySetNegEqSentence`. -/
theorem emptySetNegEqSentence_def (P : Type u) :
    (emptySetNegEqSentence : SetFormula P 0) =
      .ex (.all (.biimp (.mem (.bvar 0) (.bvar 1)) (.neg (.eq (.bvar 0) (.bvar 0))))) := by rfl

/-- Set-theoretic axioms of $ZFC_\omega$ over `P` using positive `emptySetSentence`. -/
def ZFCOmegaSetAxioms (P : Type u) : Set (SetFormula P 0) :=
  {extensionalitySentence, pairingSentence, powersetSentence, emptySetSentence,
    unionSentence, infinitySentence} ∪ Set.range (collectionAxiom (P := P)) ∪
    Set.range (separationAxiom (P := P)) ∪ Set.range (inductionAxiom (P := P))

/-- Definitional characterization of `ZFCOmegaSetAxioms`. -/
theorem zfcOmegaSetAxioms_def (P : Type u) :
    ZFCOmegaSetAxioms P = ({extensionalitySentence, pairingSentence, powersetSentence,
      emptySetSentence, unionSentence, infinitySentence} ∪ Set.range (collectionAxiom (P := P)) ∪
      Set.range (separationAxiom (P := P)) ∪ Set.range (inductionAxiom (P := P))) := by rfl

/-- Membership characterization for `ZFCOmegaSetAxioms`. -/
@[simp] theorem mem_zfcOmegaSetAxioms_iff {P : Type u} {θ : SetFormula P 0} :
    θ ∈ ZFCOmegaSetAxioms P ↔
      ((θ = extensionalitySentence ∨ θ = pairingSentence ∨ θ = powersetSentence ∨
          θ = emptySetSentence ∨ θ = unionSentence ∨ θ = infinitySentence) ∨
        (∃ φ : SetFormula P 2, collectionAxiom φ = θ) ∨
        (∃ φ : SetFormula P 1, separationAxiom φ = θ) ∨
        (∃ φ : SetFormula P 1, inductionAxiom φ = θ)) := by
  simp only [ZFCOmegaSetAxioms, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_range]; tauto

/-- Literal set-theoretic axioms over `P` using `emptySetNegEqSentence` (`∃ x ∀ z, z ∈ x ↔ ¬z≈z`).
-/
def ZFCOmegaLiteralSetAxioms (P : Type u) : Set (SetFormula P 0) :=
  {extensionalitySentence, pairingSentence, powersetSentence, emptySetNegEqSentence,
    unionSentence, infinitySentence} ∪ Set.range (collectionAxiom (P := P)) ∪
    Set.range (separationAxiom (P := P)) ∪ Set.range (inductionAxiom (P := P))

/-- Definitional characterization of `ZFCOmegaLiteralSetAxioms`. -/
theorem zfcOmegaLiteralSetAxioms_def (P : Type u) :
    ZFCOmegaLiteralSetAxioms P = ({extensionalitySentence, pairingSentence, powersetSentence,
      emptySetNegEqSentence, unionSentence, infinitySentence} ∪
      Set.range (collectionAxiom (P := P)) ∪ Set.range (separationAxiom (P := P)) ∪
      Set.range (inductionAxiom (P := P))) := by rfl

/-- Membership characterization for `ZFCOmegaLiteralSetAxioms`. -/
@[simp] theorem mem_zfcOmegaLiteralSetAxioms_iff {P : Type u} {θ : SetFormula P 0} :
    θ ∈ ZFCOmegaLiteralSetAxioms P ↔
      ((θ = extensionalitySentence ∨ θ = pairingSentence ∨ θ = powersetSentence ∨
          θ = emptySetNegEqSentence ∨ θ = unionSentence ∨ θ = infinitySentence) ∨
        (∃ φ : SetFormula P 2, collectionAxiom φ = θ) ∨
        (∃ φ : SetFormula P 1, separationAxiom φ = θ) ∨
        (∃ φ : SetFormula P 1, inductionAxiom φ = θ)) := by
  simp only [ZFCOmegaLiteralSetAxioms, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_range]; tauto

/-- Names in `BVSet` with identical membership values everywhere have Heyting equality `⊤`. -/
theorem hvEq_eq_top_of_forall_hvMem_eq {A : Type v} [Order.Frame A]
    {x y : BVSet.{u, v} A} (h : ∀ z : BVSet.{u, v} A, hvMem z x = hvMem z y) :
    hvEq x y = ⊤ := by
  rw [BVSet.hvEq_eq_iInf_himp, iInf_eq_top]; intro z; rw [h z, himp_self, inf_idem]

/-- Heyting equality with `BVSet.empty` reduces to `⨅ z, hvMem z x ⇨ ⊥`. -/
theorem hvEq_empty_eq_iInf {A : Type v} [Order.Frame A] (x : BVSet.{u, v} A) :
    hvEq x BVSet.empty = ⨅ z : BVSet.{u, v} A, hvMem z x ⇨ ⊥ := by
  rw [BVSet.hvEq_eq_iInf_himp]
  exact iInf_congr fun z ↦ by rw [BVSet.hvMem_empty, bot_himp, inf_top_eq]

/-- Extensional uniqueness of the empty set up to Heyting equality `hvEq x y = ⊤`. -/
theorem empty_unique_hvEq {A : Type v} [Order.Frame A] {x y : BVSet.{u, v} A}
    (hx : ∀ z : BVSet.{u, v} A, hvMem z x = ⊥) (hy : ∀ z : BVSet.{u, v} A, hvMem z y = ⊥) :
    hvEq x y = ⊤ :=
  hvEq_eq_top_of_forall_hvMem_eq fun z ↦ by rw [hx z, hy z]

/-- Von Neumann successor name $y^+ = y \cup \{y\}$ constructed from union and pairing. -/
def bvSucc {A : Type v} [Order.Frame A] (y : BVSet.{u, v} A) : BVSet.{u, v} A :=
  bvUnion (pair y (singleton y))

/-- Definitional characterization of `bvSucc`. -/
theorem bvSucc_def {A : Type v} [Order.Frame A] (y : BVSet.{u, v} A) :
    bvSucc y = bvUnion (pair y (singleton y)) := by rfl

/-- Membership in `bvSucc y` evaluates to `hvMem z y ⊔ hvEq z y`. -/
@[simp] theorem hvMem_bvSucc {A : Type v} [Order.Frame A] (y z : BVSet.{u, v} A) :
    hvMem z (bvSucc y) = hvMem z y ⊔ hvEq z y := by
  rw [bvSucc_def, BVSet.hvMem_bvUnion_eq_iSup]
  refine le_antisymm (iSup_le fun t ↦ ?_) (sup_le ?_ ?_)
  · rw [BVSet.hvMem_pair, inf_sup_right]
    refine sup_le ((BVSet.hvMem_congr_right z t y).trans le_sup_left) ?_
    exact (BVSet.hvMem_congr_right z t (singleton y)).trans
      (by rw [BVSet.hvMem_singleton]; exact le_sup_right)
  · exact le_iSup_of_le y (by rw [BVSet.hvMem_pair, BVSet.hvEq_refl, top_sup_eq, top_inf_eq])
  · refine le_iSup_of_le (singleton y) ?_
    rw [BVSet.hvMem_pair, BVSet.hvEq_refl, sup_top_eq, top_inf_eq, BVSet.hvMem_singleton]

/-- Extensional uniqueness of the successor $y^+ = y \cup \{y\}$ up to Heyting equality. -/
theorem bvSucc_unique_hvEq {A : Type v} [Order.Frame A] {w y : BVSet.{u, v} A}
    (hw : ∀ z : BVSet.{u, v} A, hvMem z w = hvMem z y ⊔ hvEq z y) :
    hvEq w (bvSucc y) = ⊤ :=
  hvEq_eq_top_of_forall_hvMem_eq fun z ↦ by rw [hw z, hvMem_bvSucc]

/-! ### 2. Direct Axiom Validations and Comprehension Paradox -/

/-- Every canonical Boolean valuation `FidelSetValuation.boolean B` satisfies Leibniz's law. -/
theorem boolean_isLeibniz {B : Type v} [CompleteBooleanAlgebra B] :
    (FidelSetValuation.boolean.{u, v} B).IsLeibniz := by
  refine FidelSetValuation.isLeibniz_of_neg_step (FidelSetValuation.boolean.{u, v} B)
    fun m _ ψ hψ ih ρ₁ ρ₂ ↦ ?_
  have hsym : (⨅ i, hvEq (ρ₁ i) (ρ₂ i)) = ⨅ i, hvEq (ρ₂ i) (ρ₁ i) :=
    iInf_congr fun i ↦ hvEq_symm _ _
  have ihψ := ih ψ ρ₂ ρ₁ hψ
  rw [← hsym] at ihψ
  simp only [close_neg, FidelSetValuation.boolean_neg]
  rw [le_compl_iff_disjoint_right, disjoint_iff, ← le_bot_iff]
  calc
    ((⨅ i, hvEq (ρ₁ i) (ρ₂ i)) ⊓ (FidelSetValuation.boolean.{u, v} B (ψ.close ρ₁))ᶜ) ⊓
          FidelSetValuation.boolean.{u, v} B (ψ.close ρ₂)
        = (FidelSetValuation.boolean.{u, v} B (ψ.close ρ₁))ᶜ ⊓
            ((⨅ i, hvEq (ρ₁ i) (ρ₂ i)) ⊓ FidelSetValuation.boolean.{u, v} B (ψ.close ρ₂)) := by
          ac_rfl
    _ ≤ (FidelSetValuation.boolean.{u, v} B (ψ.close ρ₁))ᶜ ⊓
          FidelSetValuation.boolean.{u, v} B (ψ.close ρ₁) :=
          inf_le_inf_left _ ihψ
    _ = ⊥ := compl_inf_eq_bot

private lemma fin_cases_one {α : Type*} {n : ℕ} (a : α) (f : Fin (n + 1) → α) :
    Fin.cases a f 1 = f 0 := rfl

private lemma fin_cases_two {α : Type*} {n : ℕ} (a : α) (f : Fin (n + 2) → α) :
    Fin.cases a f 2 = f 1 := rfl

private lemma fin_cases_three {α : Type*} {n : ℕ} (a : α) (f : Fin (n + 3) → α) :
    Fin.cases a f 3 = f 2 := rfl

private lemma close_subst_bvar0_eq_inst1 {P : Type*} {n : ℕ} (z : P) (ρ : Fin n → P)
    (φ : SetFormula P 1) :
    (φ.subst (fun _ ↦ .bvar 0)).close (Fin.cases z ρ) = φ.inst1 z := by
  rw [close_subst, close_def, inst1_def, inst_def]
  congr 1; funext i; rw [Fin.eq_zero i]; rfl

private lemma close_subst_two_eq {P : Type*} {n : ℕ} (z y : P) (ρ : Fin n → P)
    (φ : SetFormula P 2) :
    (φ.subst (fun i ↦ if i = 0 then .bvar 1 else .bvar 0)).close
      (Fin.cases z (Fin.cases y ρ)) = φ.close ![y, z] := by
  rw [close_subst]; congr 1; funext ⟨i, hi⟩
  rcases i with _ | _ | _ <;> [rfl; rfl; omega]

/-- **Extensionality** (`∀ x ∀ y, (∀ z, z ∈ x ↔ z ∈ y) → x ≈ y`) holds in every Fidel set
valuation. -/
theorem models_extensionalitySentence {A : Type v} [Order.Frame A] {S : FidelStructure A}
    (v : FidelSetValuation.{u, v} S) : v.Models extensionalitySentence := by
  rw [FidelSetValuation.models_iff, ← close_zero Fin.elim0 extensionalitySentence,
    extensionalitySentence_def]
  simp only [FidelSetValuation.eval_close_all, close_imp, FidelSetValuation.map_imp, close_biimp,
    FidelSetValuation.map_biimp, close_mem, close_eq, FidelSetValuation.map_mem,
    FidelSetValuation.map_eq, SetTerm.paramOfZero_param, SetTerm.eval_bvar, Fin.cases_zero,
    fin_cases_one, fin_cases_two, iInf_eq_top, himp_eq_top_iff]
  intro x y; rw [hvEq_eq_iInf_himp x y]

/-- **Bidirectional Extensionality** (`∀ x ∀ y, (∀ z, z ∈ x ↔ z ∈ y) ↔ x ≈ y`) holds in every Fidel
set valuation. -/
theorem models_extensionalityBidirSentence {A : Type v} [Order.Frame A] {S : FidelStructure A}
    (v : FidelSetValuation.{u, v} S) : v.Models extensionalityBidirSentence := by
  rw [FidelSetValuation.models_iff, ← close_zero Fin.elim0 extensionalityBidirSentence,
    extensionalityBidirSentence_def]
  simp only [FidelSetValuation.eval_close_all, close_biimp, FidelSetValuation.map_biimp,
    close_mem, close_eq, FidelSetValuation.map_mem, FidelSetValuation.map_eq,
    SetTerm.paramOfZero_param, SetTerm.eval_bvar, Fin.cases_zero, fin_cases_one, fin_cases_two,
    iInf_eq_top, inf_eq_top_iff, himp_eq_top_iff]
  intro x y; rw [hvEq_eq_iInf_himp x y]; exact ⟨le_rfl, le_rfl⟩

/-- **Pairing** (`∀ x ∀ y ∃ w ∀ z, z ∈ w ↔ z ≈ x ∨ z ≈ y`) holds in every Fidel set valuation. -/
theorem models_pairingSentence {A : Type v} [Order.Frame A] {S : FidelStructure A}
    (v : FidelSetValuation.{u, v} S) : v.Models pairingSentence := by
  rw [FidelSetValuation.models_iff, ← close_zero Fin.elim0 pairingSentence, pairingSentence_def]
  simp only [FidelSetValuation.eval_close_all, FidelSetValuation.eval_close_ex, iInf_eq_top]
  intro x y; refine top_unique <| le_iSup_of_le (pair x y) ?_
  simp only [close_biimp, FidelSetValuation.map_biimp, close_mem, close_or, close_eq,
    FidelSetValuation.map_mem, FidelSetValuation.map_or, FidelSetValuation.map_eq,
    SetTerm.paramOfZero_param, SetTerm.eval_bvar, Fin.cases_zero, fin_cases_one, fin_cases_two,
    fin_cases_three, hvMem_pair, le_iInf_iff, le_inf_iff, le_himp_iff, top_inf_eq]
  exact fun _ ↦ ⟨le_rfl, le_rfl⟩

/-- **Union** (`∀ x ∃ w ∀ z, z ∈ w ↔ ∃ y ∈ x, z ∈ y`) holds in every Fidel set valuation. -/
theorem models_unionSentence {A : Type v} [Order.Frame A] {S : FidelStructure A}
    (v : FidelSetValuation.{u, v} S) : v.Models unionSentence := by
  rw [FidelSetValuation.models_iff, ← close_zero Fin.elim0 unionSentence, unionSentence_def]
  simp only [SetFormula.bex_def, FidelSetValuation.eval_close_all,
    FidelSetValuation.eval_close_ex, iInf_eq_top]
  intro x; refine top_unique <| le_iSup_of_le (bvUnion x) ?_
  simp only [SetTerm.shift_bvar, FidelSetValuation.eval_close_ex, close_biimp,
    FidelSetValuation.map_biimp, close_and, FidelSetValuation.map_and, close_mem,
    FidelSetValuation.map_mem, SetTerm.paramOfZero_param, SetTerm.eval_bvar, Fin.cases_zero,
    Fin.cases_succ, fin_cases_one, fin_cases_two, hvMem_bvUnion_eq_iSup, le_iInf_iff, le_inf_iff,
    le_himp_iff, top_inf_eq]
  exact fun _ ↦ ⟨le_rfl, le_rfl⟩

/-- **Powerset** (`∀ x ∃ w ∀ z, z ∈ w ↔ ∀ y ∈ z, y ∈ x`) holds in every Fidel set valuation over
`A : Type u`. -/
theorem models_powersetSentence {A : Type u} [Order.Frame A] {S : FidelStructure A}
    (v : FidelSetValuation.{u, u} S) : v.Models powersetSentence := by
  rw [FidelSetValuation.models_iff, ← close_zero Fin.elim0 powersetSentence, powersetSentence_def]
  simp only [SetFormula.ball_def, FidelSetValuation.eval_close_all,
    FidelSetValuation.eval_close_ex, iInf_eq_top]
  intro x; refine top_unique <| le_iSup_of_le (hvPower x) <| le_iInf fun z ↦ ?_
  simp only [SetTerm.shift_bvar, FidelSetValuation.eval_close_all, close_biimp,
    FidelSetValuation.map_biimp, close_imp, FidelSetValuation.map_imp, close_mem,
    FidelSetValuation.map_mem, SetTerm.paramOfZero_param, SetTerm.eval_bvar, Fin.cases_zero,
    Fin.cases_succ, fin_cases_one, fin_cases_two, fin_cases_three, hvMem_hvPower_eq_iInf,
    himp_self, inf_idem, le_rfl]

/-- **Separation** holds for every formula `φ(z)` in any Leibniz Fidel set valuation. -/
theorem models_separationAxiom {A : Type v} [Order.Frame A] {S : FidelStructure A}
    {v : FidelSetValuation.{u, v} S} (hv : v.IsLeibniz)
    (φ : SetFormula (BVSet.{u, v} A) 1) : v.Models (separationAxiom φ) := by
  rw [FidelSetValuation.models_iff, ← close_zero Fin.elim0 (separationAxiom φ),
    separationAxiom_def]
  simp only [FidelSetValuation.eval_close_all, FidelSetValuation.eval_close_ex, iInf_eq_top]
  intro x
  refine top_unique <| le_iSup_of_le (bvSep (fun z ↦ v (φ.inst1 z)) x) <| le_iInf fun z ↦ ?_
  simp only [close_biimp, FidelSetValuation.map_biimp, close_and, FidelSetValuation.map_and,
    close_mem, FidelSetValuation.map_mem, SetTerm.paramOfZero_param, SetTerm.eval_bvar,
    Fin.cases_zero, fin_cases_one, fin_cases_two, close_subst_bvar0_eq_inst1,
    hvMem_bvSep_of_isHVExtensional (hv.isHVExtensional φ), himp_self, inf_idem, le_rfl]

/-- **Collection** holds for every formula `φ(y, z)` in any Leibniz Fidel set valuation over
`A : Type u`. -/
theorem models_collectionAxiom {A : Type u} [Order.Frame A] {S : FidelStructure A}
    {v : FidelSetValuation.{u, u} S} (hv : v.IsLeibniz)
    (φ : SetFormula (BVSet.{u, u} A) 2) : v.Models (collectionAxiom φ) := by
  rw [FidelSetValuation.models_iff, ← close_zero Fin.elim0 (collectionAxiom φ),
    collectionAxiom_def, FidelSetValuation.eval_close_all, iInf_eq_top]
  intro x
  let ρ₁ : Fin 1 → BVSet.{u, u} A := Fin.cases x Fin.elim0
  rw [close_imp, FidelSetValuation.map_imp, himp_eq_top_iff, eval_close_ball hv ρ₁ (.bvar 0)]
  have h_lhs :
      (⨅ i : ((SetTerm.bvar 0 : SetTerm (BVSet.{u, u} A) 1).eval ρ₁ id).dom,
        ((SetTerm.bvar 0 : SetTerm (BVSet.{u, u} A) 1).eval ρ₁ id).val i ⇨
          v ((SetFormula.ex (φ.subst fun i ↦ if i = 0 then .bvar 1 else .bvar 0)).close
            (Fin.cases (((SetTerm.bvar 0 : SetTerm (BVSet.{u, u} A) 1).eval ρ₁ id).elem i) ρ₁))) =
      ⨅ i : x.dom, x.val i ⇨ ⨆ z : BVSet.{u, u} A, v (φ.close ![x.elem i, z]) := by
    change (⨅ i : x.dom, x.val i ⇨
        v ((SetFormula.ex (φ.subst fun i ↦ if i = 0 then .bvar 1 else .bvar 0)).close
          (Fin.cases (x.elem i) ρ₁))) = _
    refine iInf_congr fun i ↦ congrArg (x.val i ⇨ ·) ?_
    rw [FidelSetValuation.eval_close_ex]
    exact iSup_congr fun z ↦ congrArg v (close_subst_two_eq z (x.elem i) ρ₁ φ)
  rw [h_lhs, FidelSetValuation.eval_close_ex]
  let Φ : BVSet.{u, u} A → BVSet.{u, u} A → A := fun y z ↦ v (φ.close ![y, z])
  let w : BVSet.{u, u} A := hvCollectionWitness x Φ
  refine (iInf_himp_iSup_le_hvCollectionWitness x Φ).trans (le_iSup_of_le w ?_)
  let ρ₂ : Fin 2 → BVSet.{u, u} A := Fin.cases w ρ₁
  rw [eval_close_ball hv ρ₂ (.bvar 1)]
  change (⨅ i : x.dom, x.val i ⇨ _) ≤
    ⨅ i : x.dom, x.val i ⇨
      v ((bex (.bvar 1) (φ.subst fun i ↦ if i = 0 then .bvar 1 else .bvar 0)).close
        (Fin.cases (x.elem i) ρ₂))
  refine iInf_mono fun i ↦ himp_le_himp_left ?_
  let ρ₃ : Fin 3 → BVSet.{u, u} A := Fin.cases (x.elem i) ρ₂
  rw [eval_close_bex hv ρ₃ (.bvar 1)]
  change (⨆ j : w.dom, w.val j ⊓ Φ (x.elem i) (w.elem j)) ≤
    ⨆ j : w.dom, w.val j ⊓
      v ((φ.subst fun i ↦ if i = 0 then .bvar 1 else .bvar 0).close (Fin.cases (w.elem j) ρ₃))
  refine iSup_mono fun j ↦ inf_le_inf_left _ ?_
  exact (congrArg v (close_subst_two_eq (w.elem j) (x.elem i) ρ₂ φ)).ge

/-- **Positive Empty Set** (`∃ x ∀ z, z ∈ x ↔ z ∈ z`) holds in every Fidel set valuation. -/
theorem models_emptySetSentence {A : Type v} [Order.Frame A] {S : FidelStructure A}
    (v : FidelSetValuation.{u, v} S) : v.Models emptySetSentence := by
  rw [FidelSetValuation.models_iff, ← close_zero Fin.elim0 emptySetSentence, emptySetSentence_def,
    FidelSetValuation.eval_close_ex]
  refine top_unique <| le_iSup_of_le empty ?_
  rw [FidelSetValuation.eval_close_all]
  refine le_iInf fun z ↦ ?_
  simp [fin_cases_one, hvMem_empty, hvMem_self_eq_bot]

/-- **Self-Non-Equality Empty Set** (`∃ x ∀ z, z ∈ x ↔ ¬(z ≈ z)`) holds in any Fidel set valuation
satisfying `∀ z, v (¬(z ≈ z)) = ⊥`. -/
theorem models_emptySetNegEqSentence_of_neg_eq_self_bot {A : Type v} [Order.Frame A]
    {S : FidelStructure A} (v : FidelSetValuation.{u, v} S)
    (hbot : ∀ z : BVSet.{u, v} A, v (.neg (.eq (.param z) (.param z))) = ⊥) :
    v.Models emptySetNegEqSentence := by
  rw [FidelSetValuation.models_iff, ← close_zero Fin.elim0 emptySetNegEqSentence,
    emptySetNegEqSentence_def, FidelSetValuation.eval_close_ex]
  refine top_unique <| le_iSup_of_le empty ?_
  rw [FidelSetValuation.eval_close_all]
  refine le_iInf fun z ↦ ?_
  simp [fin_cases_one, hvMem_empty, hbot z]

/-- Every canonical Boolean valuation validates `emptySetNegEqSentence`. -/
theorem boolean_models_emptySetNegEqSentence {B : Type v} [CompleteBooleanAlgebra B] :
    (FidelSetValuation.boolean.{u, v} B).Models emptySetNegEqSentence :=
  models_emptySetNegEqSentence_of_neg_eq_self_bot (FidelSetValuation.boolean.{u, v} B) fun z ↦ by
    simp [hvEq_refl]

private lemma close_biimp_emptySetNegEq_eval {A : Type v} [Order.Frame A] {S : FidelStructure A}
    (v : FidelSetValuation.{u, v} S) (x z : BVSet.{u, v} A) :
    v ((SetFormula.biimp (.mem (.bvar 0) (.bvar 1)) (.neg (.eq (.bvar 0) (.bvar 0)))).close
      (Fin.cases z (Fin.cases x Fin.elim0))) =
      (hvMem z x ⇨ v (.neg (.eq (.param z) (.param z)))) ⊓
        (v (.neg (.eq (.param z) (.param z))) ⇨ hvMem z x) := by
  have hc1 : Fin.cases z (Fin.cases x Fin.elim0) 1 = x := rfl
  simp only [close_biimp, close_mem, close_neg, close_eq, FidelSetValuation.map_biimp,
    FidelSetValuation.map_mem, SetTerm.paramOfZero_param, SetTerm.eval_bvar, Fin.cases_zero, hc1]

/-- Whenever `v (¬(z ≈ z)) = c` is constant across `z`, `v emptySetNegEqSentence = c ⇨ ⊥`. -/
theorem eval_emptySetNegEqSentence_of_const {A : Type v} [Order.Frame A] {S : FidelStructure A}
    (v : FidelSetValuation.{u, v} S) {c : A}
    (hc : ∀ z : BVSet.{u, v} A, v (.neg (.eq (.param z) (.param z))) = c) :
    v emptySetNegEqSentence = c ⇨ ⊥ := by
  rw [← close_zero Fin.elim0 emptySetNegEqSentence, emptySetNegEqSentence_def,
    FidelSetValuation.eval_close_ex]
  refine le_antisymm (iSup_le fun x ↦ ?_) (le_iSup_of_le BVSet.empty ?_)
  · rw [FidelSetValuation.eval_close_all, le_himp_iff, ← iInf_hvMem_eq_bot x]
    refine le_iInf fun z ↦ ?_
    have hle := inf_le_inf_right c (iInf_le (fun y : BVSet.{u, v} A ↦
      v ((SetFormula.biimp (.mem (.bvar 0) (.bvar 1)) (.neg (.eq (.bvar 0) (.bvar 0)))).close
        (Fin.cases y (Fin.cases x Fin.elim0)))) z)
    rw [close_biimp_emptySetNegEq_eval, hc z] at hle
    exact hle.trans ((inf_le_inf_right c inf_le_right).trans himp_inf_le)
  · rw [FidelSetValuation.eval_close_all]
    exact le_iInf fun z ↦ by
      rw [close_biimp_emptySetNegEq_eval, hc z, hvMem_empty, bot_himp, top_inf_eq]

/-- In every standard parity valuation `FidelSetValuation.standard S htop huniv`,
`emptySetNegEqSentence` evaluates to `⊥`. -/
theorem eval_emptySetNegEqSentence_standard_eq_bot {A : Type v} [Order.Frame A]
    (S : FidelStructure A) (htop : ∀ x : A, ⊤ ∈ S.negSet x) (huniv : S.negSet ⊤ = Set.univ) :
    FidelSetValuation.standard.{u, v} S htop huniv emptySetNegEqSentence = ⊥ := by
  rw [eval_emptySetNegEqSentence_of_const (c := (⊤ : A)) _ fun z ↦
    FidelSetValuation.standard_neg_of_ne_neg S htop huniv fun _ h ↦ by cases h]
  exact top_himp

/-- Over any nontrivial frame `A`, no standard parity valuation satisfies `emptySetNegEqSentence`.
-/
theorem not_standard_models_emptySetNegEqSentence {A : Type v} [Order.Frame A] [Nontrivial A]
    (S : FidelStructure A) (htop : ∀ x : A, ⊤ ∈ S.negSet x) (huniv : S.negSet ⊤ = Set.univ) :
    ¬ (FidelSetValuation.standard.{u, v} S htop huniv).Models emptySetNegEqSentence := by
  rw [FidelSetValuation.models_iff, eval_emptySetNegEqSentence_standard_eq_bot]
  exact bot_ne_top

/-- **Infinity** (`∃ x, infinityBody(x)`) holds in every Fidel set valuation, witnessed by
`checkZF ZFSet.omega`. -/
theorem models_infinitySentence {A : Type v} [Order.Frame A] {S : FidelStructure A}
    (v : FidelSetValuation.{u, v} S) : v.Models infinitySentence := by
  by_cases hnt : Nontrivial A
  · rw [FidelSetValuation.models_iff, infinitySentence_def, FidelSetValuation.map_ex]
    refine top_unique <| le_iSup_of_le (checkZF (B := A) ZFSet.omega.{u}) ?_
    have hcheck :
        ((infinityBody : SetFormula PEmpty.{u + 1} 1).map
          (checkZF (B := A) ∘ PEmpty.elim)).close
            (checkZF (B := A) ∘ ![ZFSet.omega.{u}]) =
          (infinityBody : SetFormula (BVSet.{u, v} A) 1).inst1
            (checkZF (B := A) ZFSet.omega.{u}) := by
      rw [map_infinityBody, close_def, inst1_def, inst_def]
      congr 1; funext i; rw [Fin.eq_zero i]; rfl
    have hmod : v.Models ((infinityBody : SetFormula (BVSet.{u, v} A) 1).inst1
        (checkZF (B := A) ZFSet.omega.{u})) := by
      rw [← hcheck]
      exact (models_checkZF_iff_holdsZF_of_isRestricted (A := A) v PEmpty.elim
        isRestricted_infinityBody isNegFree_infinityBody ![ZFSet.omega.{u}]).2
          (holdsZF_infinityBody_omega PEmpty.elim)
    exact hmod.symm.le
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact Subsingleton.elim _ _

/-- **Set Induction** (`(∀ x, (∀ y ∈ x, φ(y)) → φ(x)) → ∀ x, φ(x)`) holds for every formula `φ(x)`
in any Leibniz Fidel set valuation. -/
theorem models_inductionAxiom {A : Type v} [Order.Frame A] {S : FidelStructure A}
    {v : FidelSetValuation.{u, v} S} (hv : v.IsLeibniz)
    (φ : SetFormula (BVSet.{u, v} A) 1) : v.Models (inductionAxiom φ) := by
  have hsub1 : φ.subst (fun _ : Fin 1 ↦ (.bvar 0 : SetTerm (BVSet.{u, v} A) 1)) = φ := by
    have hb : (fun _ : Fin 1 ↦ (.bvar 0 : SetTerm (BVSet.{u, v} A) 1)) = SetTerm.bvar := by
      funext i; rw [Fin.eq_zero i]
    rw [hb, subst_bvar_eq]
  rw [FidelSetValuation.models_iff, inductionAxiom_def, FidelSetValuation.map_imp, himp_eq_top_iff,
    FidelSetValuation.map_all, FidelSetValuation.map_all]
  let c : A := ⨅ x : BVSet.{u, v} A,
    v ((SetFormula.imp (ball (.bvar 0) (φ.subst fun _ ↦ .bvar 0))
      (φ.subst fun _ ↦ .bvar 0)).inst1 x)
  change c ≤ ⨅ x : BVSet.{u, v} A, v ((φ.subst fun _ ↦ .bvar 0).inst1 x)
  rw [hsub1]
  have hstep (x : BVSet.{u, v} A) :
      c ≤ (⨅ i : x.dom, x.val i ⇨ v (φ.inst1 (x.elem i))) ⇨ v (φ.inst1 x) := by
    have heq :
        ((SetFormula.imp (ball (.bvar 0) (φ.subst fun _ ↦ .bvar 0))
          (φ.subst fun _ ↦ .bvar 0)).inst1 x) =
        .imp ((ball (.bvar 0) (φ.subst fun _ ↦ .bvar 0)).close (Fin.cases x Fin.elim0))
          (φ.inst1 x) := by
      rw [hsub1, inst1_def, inst_def, close_def, subst_imp]
      congr 2; funext i; exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i
    have hcongr :
        (⨅ i : ((SetTerm.bvar 0 : SetTerm (BVSet.{u, v} A) 1).eval
            (Fin.cases x Fin.elim0) id).dom,
          ((SetTerm.bvar 0 : SetTerm (BVSet.{u, v} A) 1).eval
            (Fin.cases x Fin.elim0) id).val i ⇨
            v ((φ.subst fun _ ↦ .bvar 0).close
              (Fin.cases (((SetTerm.bvar 0 : SetTerm (BVSet.{u, v} A) 1).eval
                (Fin.cases x Fin.elim0) id).elem i) (Fin.cases x Fin.elim0)))) =
        ⨅ i : x.dom, x.val i ⇨ v (φ.inst1 (x.elem i)) := by
      change (⨅ i : x.dom, x.val i ⇨
        v ((φ.subst fun _ ↦ .bvar 0).close (Fin.cases (x.elem i) (Fin.cases x Fin.elim0)))) = _
      exact iInf_congr fun i ↦ congrArg (x.val i ⇨ ·) <|
        congrArg v (close_subst_bvar0_eq_inst1 (x.elem i) (Fin.cases x Fin.elim0) φ)
    calc
      c ≤ v ((SetFormula.imp (ball (.bvar 0) (φ.subst fun _ ↦ .bvar 0))
            (φ.subst fun _ ↦ .bvar 0)).inst1 x) := iInf_le _ x
      _ = _ := by rw [heq, FidelSetValuation.map_imp, eval_close_ball hv, hcongr]
  refine le_iInf fun x ↦ ?_
  induction x using BVSet.rec with
  | mk α f w ih =>
    have hprem : c ≤ ⨅ i : α, w i ⇨ v (φ.inst1 (f i)) :=
      le_iInf fun i ↦ le_himp_iff.2 (inf_le_left.trans (ih i))
    calc
      c = c ⊓ c := (inf_idem c).symm
      _ ≤ ((⨅ i : α, w i ⇨ v (φ.inst1 (f i))) ⇨ v (φ.inst1 (BVSet.mk α f w))) ⊓
            (⨅ i : α, w i ⇨ v (φ.inst1 (f i))) := inf_le_inf (hstep (BVSet.mk α f w)) hprem
      _ ≤ v (φ.inst1 (BVSet.mk α f w)) := himp_inf_le

/-- **Failure of Unrestricted Comprehension**: `∃ x ∀ y, y ∈ x` evaluates to `⊥` in every Fidel set
valuation. -/
theorem eval_comprehensionParadoxSentence_eq_bot {A : Type v} [Order.Frame A]
    {S : FidelStructure A} (v : FidelSetValuation.{u, v} S) :
    v comprehensionParadoxSentence = ⊥ := by
  rw [← close_zero Fin.elim0 comprehensionParadoxSentence, comprehensionParadoxSentence_def,
    FidelSetValuation.eval_close_ex, ← le_bot_iff]
  refine iSup_le fun x ↦ ?_
  rw [FidelSetValuation.eval_close_all]
  simp only [close_mem, FidelSetValuation.map_mem, SetTerm.paramOfZero_param, SetTerm.eval_bvar,
    Fin.cases_zero, fin_cases_one]
  exact (iInf_hvMem_eq_bot x).le

/-- Over any nontrivial frame `A`, no Fidel set valuation validates `comprehensionParadoxSentence`.
-/
theorem not_models_comprehensionParadoxSentence {A : Type v} [Order.Frame A] [Nontrivial A]
    {S : FidelStructure A} (v : FidelSetValuation.{u, v} S) :
    ¬ v.Models comprehensionParadoxSentence := by
  rw [FidelSetValuation.models_iff, eval_comprehensionParadoxSentence_eq_bot]
  exact bot_ne_top

/-! ### 3. Paper-Aligned Axiom Validation Summaries -/

/-- **Extensionality** (directional and bidirectional) holds in every Fidel set valuation. -/
theorem zfcOmega_validates_extensionality {A : Type v} [Order.Frame A] {S : FidelStructure A}
    (v : FidelSetValuation.{u, v} S) :
    v.Models extensionalitySentence ∧ v.Models extensionalityBidirSentence :=
  ⟨models_extensionalitySentence v, models_extensionalityBidirSentence v⟩

/-- **Pairing** holds in every Fidel set valuation, witnessed explicitly by `BVSet.pair u w`. -/
theorem zfcOmega_validates_pairing {A : Type v} [Order.Frame A] {S : FidelStructure A}
    (v : FidelSetValuation.{u, v} S) :
    v.Models pairingSentence ∧ ∀ u w z : BVSet.{u, v} A,
      v (.mem (.param z) (.param (pair u w))) =
        v (.or (.eq (.param z) (.param u)) (.eq (.param z) (.param w))) := by
  refine ⟨models_pairingSentence v, fun u w z ↦ ?_⟩
  simp only [v.map_mem, v.map_or, v.map_eq, SetTerm.paramOfZero_param, hvMem_pair]

/-- **Powerset** holds in every Fidel valuation over `A : Type u`, witnessed by `hvPower u`. -/
theorem zfcOmega_validates_powerset {A : Type u} [Order.Frame A] {S : FidelStructure A}
    (v : FidelSetValuation.{u, u} S) :
    v.Models powersetSentence ∧ ∀ u z : BVSet.{u, u} A,
      hvMem z (hvPower u) = ⨅ y : BVSet.{u, u} A, hvMem y z ⇨ hvMem y u :=
  ⟨models_powersetSentence v, hvMem_hvPower_eq_iInf⟩

/-- **Union** holds in every Fidel set valuation, witnessed explicitly by `bvUnion u`. -/
theorem zfcOmega_validates_union {A : Type v} [Order.Frame A] {S : FidelStructure A}
    (v : FidelSetValuation.{u, v} S) :
    v.Models unionSentence ∧ ∀ u y : BVSet.{u, v} A,
      hvMem y (bvUnion u) = ⨆ x : BVSet.{u, v} A, hvMem x u ⊓ hvMem y x :=
  ⟨models_unionSentence v, hvMem_bvUnion_eq_iSup⟩

/-- **Separation** holds for every `φ` in any Leibniz valuation, witnessed by `bvSep`. -/
theorem zfcOmega_validates_separation {A : Type v} [Order.Frame A] {S : FidelStructure A}
    {v : FidelSetValuation.{u, v} S} (hv : v.IsLeibniz) (φ : SetFormula (BVSet.{u, v} A) 1) :
    v.Models (separationAxiom φ) ∧ ∀ u z : BVSet.{u, v} A,
      hvMem z (bvSep (fun y ↦ v (φ.inst1 y)) u) = hvMem z u ⊓ v (φ.inst1 z) :=
  ⟨models_separationAxiom hv φ, hvMem_bvSep_of_isHVExtensional (hv.isHVExtensional φ)⟩

/-- **Positive Empty Set** (`emptySetSentence`) holds in every Fidel set valuation. -/
theorem zfcOmega_validates_emptySet {A : Type v} [Order.Frame A] {S : FidelStructure A}
    (v : FidelSetValuation.{u, v} S) :
    v.Models emptySetSentence ∧ ∀ z : BVSet.{u, v} A, hvMem z BVSet.empty = ⊥ :=
  ⟨models_emptySetSentence v, hvMem_empty⟩

/-- **Conditional Literal Empty Set** (`emptySetNegEqSentence`) holds when `∀ z, v (¬z≈z) = ⊥`. -/
theorem zfcOmega_validates_emptySetLiteral_of_neg_eq_self_bot {A : Type v} [Order.Frame A]
    {S : FidelStructure A} (v : FidelSetValuation.{u, v} S)
    (hbot : ∀ z : BVSet.{u, v} A, v (.neg (.eq (.param z) (.param z))) = ⊥) :
    v.Models emptySetNegEqSentence :=
  models_emptySetNegEqSentence_of_neg_eq_self_bot v hbot

/-- **Infinity** holds in every Fidel valuation via restricted absoluteness on `ZFSet.omega`. -/
theorem zfcOmega_validates_infinity {A : Type v} [Order.Frame A] {S : FidelStructure A}
    (v : FidelSetValuation.{u, v} S) :
    (infinityBody : SetFormula (BVSet.{u, v} A) 1).IsRestricted ∧
      (infinityBody : SetFormula (BVSet.{u, v} A) 1).IsNegFree ∧ v.Models infinitySentence :=
  ⟨isRestricted_infinityBody, isNegFree_infinityBody, models_infinitySentence v⟩

/-- **Collection** holds for every binary `φ` in any Leibniz valuation over `A : Type u`. -/
theorem zfcOmega_validates_collection {A : Type u} [Order.Frame A] {S : FidelStructure A}
    {v : FidelSetValuation.{u, u} S} (hv : v.IsLeibniz) (φ : SetFormula (BVSet.{u, u} A) 2) :
    v.Models (collectionAxiom φ) :=
  models_collectionAxiom hv φ

/-- **Induction** holds for every unary `φ` in any Leibniz Fidel set valuation. -/
theorem zfcOmega_validates_induction {A : Type v} [Order.Frame A] {S : FidelStructure A}
    {v : FidelSetValuation.{u, v} S} (hv : v.IsLeibniz) (φ : SetFormula (BVSet.{u, v} A) 1) :
    v.Models (inductionAxiom φ) :=
  models_inductionAxiom hv φ

/-! ### 4. Literal Empty Set Erratum Disproof in $\mathbf{V}^{\mathcal{M}_3}$ -/

/-- Smallness obstruction: no small name `w` can satisfy `∀ u, hvMem u w = c` when `c ≠ ⊥`. -/
theorem not_exists_bvSet_forall_hvMem_eq_of_ne_bot {A : Type v} [Order.Frame A] {c : A}
    (hc : c ≠ ⊥) : ¬ ∃ w : BVSet.{u, v} A, ∀ u : BVSet.{u, v} A, hvMem u w = c := by
  rintro ⟨w, hw⟩
  have h0 : c ≤ ⨅ u : BVSet.{u, v} A, hvMem u w := le_iInf fun u ↦ (hw u).ge
  rw [iInf_hvMem_eq_bot] at h0; exact hc (le_bot_iff.mp h0)

/-- `m3StandardValuation` satisfies Leibniz's law for all set formulas. -/
theorem m3StandardValuation_isLeibniz : (m3StandardValuation.{u}).IsLeibniz := by
  rw [m3StandardValuation_def]; exact theorem_LL _ _ _

/-- In `m3StandardValuation` ($\mathbf{V}^{\mathcal{M}_3}$), `¬(u ≈ u)` evaluates to `2` (`⊤`). -/
theorem m3StandardValuation_neg_eq_self (u : BVSet.{u, 0} (Fin 3)) :
    m3StandardValuation.{u} (.neg (.eq (.param u) (.param u))) = 2 := by
  rw [m3StandardValuation_def]
  exact standardLeibnizValuation_neg_of_ne_neg _ _ _ fun _ h ↦ by cases h

/-- No small set `w` satisfies `∀ u, hvMem u w = m3StandardValuation (¬(u ≈ u))`. -/
theorem m3StandardValuation_not_exists_emptySetNegEq_witness :
    ¬ ∃ w : BVSet.{u, 0} (Fin 3),
        ∀ u : BVSet.{u, 0} (Fin 3),
          hvMem u w = m3StandardValuation.{u} (.neg (.eq (.param u) (.param u))) := by
  simp_rw [m3StandardValuation_neg_eq_self]
  exact not_exists_bvSet_forall_hvMem_eq_of_ne_bot (by decide : (2 : Fin 3) ≠ ⊥)

/-- In `m3StandardValuation`, `emptySetNegEqSentence` evaluates to `0` (`⊥`). -/
theorem m3StandardValuation_emptySetNegEqSentence_eq_zero :
    m3StandardValuation.{u} emptySetNegEqSentence = 0 := by
  rw [eval_emptySetNegEqSentence_of_const m3StandardValuation.{u} m3StandardValuation_neg_eq_self]
  decide

/-- `m3StandardValuation` does not model `emptySetNegEqSentence`. -/
theorem not_m3StandardValuation_models_emptySetNegEqSentence :
    ¬ m3StandardValuation.{u}.Models emptySetNegEqSentence := by
  rw [FidelSetValuation.models_iff, m3StandardValuation_emptySetNegEqSentence_eq_zero]; decide

/-- `m3StandardValuation` fails to validate `ZFCOmegaLiteralSetAxioms` despite being a complete
$C_{\omega, 3}$ and $C_{\omega, \infty}$ Leibniz model. -/
theorem not_m3StandardValuation_models_zfcOmegaLiteralSetAxioms :
    (m3StandardValuation.{u}).IsLeibniz ∧ GeneralizedHeytingAlgebra.IsChainBounded (Fin 3) 3 ∧
      GeneralizedHeytingAlgebra.IsPrelinear (Fin 3) ∧
      ¬ ∀ θ ∈ ZFCOmegaLiteralSetAxioms (BVSet.{u, 0} (Fin 3)),
          m3StandardValuation.{u}.Models θ :=
  ⟨m3StandardValuation_isLeibniz,
    GeneralizedHeytingAlgebra.isChainBounded_fin_of_lt (by omega),
    (GeneralizedHeytingAlgebra.isPrelinear_iff (Fin 3)).mpr (by decide),
    fun hall ↦ not_m3StandardValuation_models_emptySetNegEqSentence
      (hall emptySetNegEqSentence (by simp))⟩

/-- In `m3HalfTopValuation` on $\mathcal{M}_3$, `¬(u ≈ u)` evaluates to `1` ($\tfrac12$). -/
theorem m3HalfTopValuation_neg_eq_self (u : BVSet.{u, 0} (Fin 3)) :
    m3HalfTopValuation.{u} (.neg (.eq (.param u) (.param u))) = 1 := by
  rw [m3HalfTopValuation_neg_of_ne_neg (fun _ h ↦ by cases h), FidelSetValuation.map_eq,
    SetTerm.paramOfZero_param, hvEq_refl]; rfl

/-- `emptySetNegEqSentence` also evaluates to `0` (`⊥`) in `m3HalfTopValuation`. -/
theorem m3HalfTopValuation_emptySetNegEqSentence_eq_zero :
    m3HalfTopValuation.{u} emptySetNegEqSentence = 0 := by
  rw [eval_emptySetNegEqSentence_of_const m3HalfTopValuation.{u} m3HalfTopValuation_neg_eq_self]
  decide

/-- `m3HalfTopValuation` also refutes `emptySetNegEqSentence`. -/
theorem not_m3HalfTopValuation_models_emptySetNegEqSentence :
    ¬ m3HalfTopValuation.{u}.Models emptySetNegEqSentence := by
  rw [FidelSetValuation.models_iff, m3HalfTopValuation_emptySetNegEqSentence_eq_zero]; decide

end Papers.arxiv_2210_08070

end
