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
# Boolean Consistency and Failure of Leibniz's Law and Separation over $\mathbf{H}_3^*$

This module formalizes the opening discussion of Leibniz models, the consistency of Boolean-valued
Fidel set models, and the algebraic counterexample over the three-element Heyting algebra
$\mathbf{H}_3^*$ equipped with dual-pseudocomplement negation, under standard Lean axioms.

## Main declarations
- `leibnizAxiomInstance`, `models_leibniz_imp_iff`: syntactic characterization of Leibniz models.
- `boolean_validates_comega`, `boolean_models_zf_sentences`, `boolean_models_zf_schemas`,
  `boolean_models_explosion`, `boolean_consistent`: Boolean $C_\omega$ and $ZFC_\omega$ models.
- `h3StarNeg`, `h3StarNeg_eq_sInf`, `h3Star_himp_table`, `h3StarFidelStructure`,
  `h3StarSetValuation`, `h3StarSetValuation_unique`: algebraic $\mathbf{H}_3^*$ set valuation.
- `uName`, `vName`, `memFromParam`, `negMemFromParam`, `not_h3StarSetValuation_isLeibniz`,
  `not_exists_isLeibniz_h3Star`: failure of Leibniz's law in $\mathbf{V}^{\mathbf{H}_3^*}$.
- `h3StarSetValuation_separationAxiom_eq_zero`, `not_h3StarSetValuation_models_separationAxiom`:
  failure of Separation in $\mathbf{V}^{\mathbf{H}_3^*}$.
- `h3StarPropEval`, `h3StarPropEval_eq_two_of_comegaProvable`, `h3StarSetValuation_non_explosive`:
  matrix validity of $C_\omega$, $C_{\omega, 3}$, and $C_{\omega, \infty}$ with non-explosion.

## Source correspondence
All references point to `main.tex` (lines 374–424):
- Lines 374–385: `leibnizAxiomInstance`, `models_leibniz_imp_iff`, `boolean_validates_comega`,
  `boolean_models_zf_sentences`, `boolean_models_zf_schemas`, `boolean_consistent`.
- Subsection 4.1, Table 2 (lines 386–413): `h3StarNeg`, `h3Star_himp_table`,
  `h3StarFidelStructure`, `h3StarSetValuation`, `uName`, `vName`, `hvEq_uName_vName`,
  `h3StarSetValuation_leibniz_counterexample`, `not_h3StarSetValuation_isLeibniz`.
- Line 420: `h3StarSetValuation_separationAxiom_eq_zero`,
  `not_h3StarSetValuation_models_separationAxiom`.
- Line 422: `h3StarPropEval`, `h3StarPropEval_eq_two_of_comegaProvable`,
  `h3StarPropEval_explosion_counterexample`, `h3StarSetValuation_non_explosive`.
-/

universe u v

public section

namespace Papers.arxiv_2210_08070

open Paraconsistent Forcing Forcing.BVSet SetFormula

/-! ### Leibniz Schema and Consistent Boolean Fidel Models -/

/-- Closed set-theoretic instance `(u ≈ w ∧ φ(u)) → φ(w)` of indiscernibility of identicals. -/
def leibnizAxiomInstance {A : Type v} (φ : SetFormula (BVSet.{u, v} A) 1)
    (u w : BVSet.{u, v} A) : SetFormula (BVSet.{u, v} A) 0 :=
  .imp (.and (.eq (.param u) (.param w)) (φ.inst1 u)) (φ.inst1 w)
/-- Definitional unfolding of `leibnizAxiomInstance`. -/
theorem leibnizAxiomInstance_def {A : Type v} (φ : SetFormula (BVSet.{u, v} A) 1)
    (u w : BVSet.{u, v} A) : leibnizAxiomInstance φ u w =
      .imp (.and (.eq (.param u) (.param w)) (φ.inst1 u)) (φ.inst1 w) := by rfl
/-- Validity of `leibnizAxiomInstance φ u w` iff `hvEq u w ⊓ v (φ.inst1 u) ≤ v (φ.inst1 w)`. -/
theorem models_leibnizAxiomInstance_iff {A : Type v} [Order.Frame A] {S : FidelStructure A}
    (v : FidelSetValuation.{u, v} S) (φ : SetFormula (BVSet.{u, v} A) 1)
    (u w : BVSet.{u, v} A) :
    v.Models (leibnizAxiomInstance φ u w) ↔ hvEq u w ⊓ v (φ.inst1 u) ≤ v (φ.inst1 w) := by
  rw [FidelSetValuation.models_iff, leibnizAxiomInstance_def, FidelSetValuation.map_imp,
    FidelSetValuation.map_and, FidelSetValuation.map_eq, SetTerm.paramOfZero_param,
    SetTerm.paramOfZero_param, himp_eq_top_iff]
/-- Validating every instance `(u ≈ w ∧ φ(u)) → φ(w)` is equivalent to `v.IsLeibniz`. -/
theorem models_leibniz_imp_iff {A : Type v} [Order.Frame A] {S : FidelStructure A}
    (v : FidelSetValuation.{u, v} S) :
    (∀ (φ : SetFormula (BVSet.{u, v} A) 1) (u w : BVSet.{u, v} A),
      v.Models (.imp (.and (.eq (.param u) (.param w)) (φ.inst1 u)) (φ.inst1 w))) ↔
      v.IsLeibniz := by
  rw [FidelSetValuation.isLeibniz_iff]
  exact ⟨fun h φ u w ↦ (models_leibnizAxiomInstance_iff v φ u w).mp (h φ u w),
    fun h φ u w ↦ (models_leibnizAxiomInstance_iff v φ u w).mpr (h φ u w)⟩
/-- Valuations into `FidelStructure.boolean B` use complement negation and validate $C_\omega$. -/
theorem boolean_validates_comega {P : Type u} {B : Type v} [BooleanAlgebra B]
    (v : FidelValuation P (FidelStructure.boolean B)) {φ : ComegaFormula P} :
    v φ.neg = (v φ)ᶜ ∧ (ComegaProvable ∅ φ → v φ = ⊤) :=
  ⟨FidelStructure.mem_boolean_negSet_iff.mp (v.map_neg_mem φ),
    fun h ↦ h.eval_eq_top v.modelsTheory_empty⟩

/-- Over any complete Boolean algebra `B`, `FidelSetValuation.boolean B` validates all closed
parameter-free axioms of $ZFC_\omega$ (including both empty-set formulations). -/
theorem boolean_models_zf_sentences (B : Type u) [CompleteBooleanAlgebra B] :
    (FidelSetValuation.boolean.{u, u} B).Models extensionalitySentence ∧
    (FidelSetValuation.boolean.{u, u} B).Models pairingSentence ∧
    (FidelSetValuation.boolean.{u, u} B).Models unionSentence ∧
    (FidelSetValuation.boolean.{u, u} B).Models powersetSentence ∧
    (FidelSetValuation.boolean.{u, u} B).Models emptySetSentence ∧
    (FidelSetValuation.boolean.{u, u} B).Models emptySetNegEqSentence ∧
    (FidelSetValuation.boolean.{u, u} B).Models infinitySentence :=
  ⟨models_extensionalitySentence _, models_pairingSentence _,
    models_unionSentence _, models_powersetSentence _,
    models_emptySetSentence _, boolean_models_emptySetNegEqSentence,
    models_infinitySentence _⟩
/-- Over any complete Boolean algebra `B`, `FidelSetValuation.boolean B` satisfies Leibniz's law
together with Separation, Collection, and Set Induction. -/
theorem boolean_models_zf_schemas (B : Type u) [CompleteBooleanAlgebra B]
    (φ₁ : SetFormula (BVSet.{u, u} B) 1) (φ₂ : SetFormula (BVSet.{u, u} B) 2) :
    (FidelSetValuation.boolean.{u, u} B).IsLeibniz ∧
    (FidelSetValuation.boolean.{u, u} B).Models (separationAxiom φ₁) ∧
    (FidelSetValuation.boolean.{u, u} B).Models (collectionAxiom φ₂) ∧
    (FidelSetValuation.boolean.{u, u} B).Models (inductionAxiom φ₁) :=
  let hL := boolean_isLeibniz.{u, u} (B := B)
  ⟨hL, models_separationAxiom hL φ₁, models_collectionAxiom hL φ₂,
    models_inductionAxiom hL φ₁⟩
/-- In the Boolean Fidel set model, every contradiction `φ ∧ ¬φ` evaluates to `⊥`. -/
theorem boolean_contradiction_eq_bot (B : Type v) [CompleteBooleanAlgebra B]
    (φ : SetFormula (BVSet.{u, v} B) 0) :
    FidelSetValuation.boolean.{u, v} B (.and φ (.neg φ)) = ⊥ := by
  rw [FidelSetValuation.map_and, FidelSetValuation.boolean_neg, inf_compl_eq_bot]
/-- The Boolean Fidel set model validates explosion `(φ ∧ ¬φ) → ψ` for all closed sentences. -/
theorem boolean_models_explosion (B : Type v) [CompleteBooleanAlgebra B]
    (φ ψ : SetFormula (BVSet.{u, v} B) 0) :
    (FidelSetValuation.boolean.{u, v} B).Models (.imp (.and φ (.neg φ)) ψ) := by
  rw [FidelSetValuation.models_iff, FidelSetValuation.map_imp, boolean_contradiction_eq_bot,
    bot_himp]
/-- Over any nontrivial complete Boolean algebra `B`, no closed sentence `φ` is simultaneously
valid with `¬φ` in `FidelSetValuation.boolean B`. -/
theorem boolean_consistent (B : Type v) [CompleteBooleanAlgebra B] [Nontrivial B] :
    ¬ ∃ φ : SetFormula (BVSet.{u, v} B) 0,
      (FidelSetValuation.boolean.{u, v} B).Models φ ∧
        (FidelSetValuation.boolean.{u, v} B).Models (.neg φ) := by
  rintro ⟨φ, hφ, hnφ⟩; rw [FidelSetValuation.models_iff] at hφ hnφ
  have htop : FidelSetValuation.boolean.{u, v} B (.and φ (.neg φ)) = ⊤ := by
    rw [FidelSetValuation.map_and, hφ, hnφ, top_inf_eq]
  rw [boolean_contradiction_eq_bot] at htop; exact absurd htop.symm top_ne_bot

/-! ### Three-Element Dual-Pseudocomplement Algebra $\mathbf{H}_3^*$ -/

/-- Dual-pseudocomplement negation on `Fin 3` (`0 ↦ 2`, `1 ↦ 2`, `2 ↦ 0`). -/
def h3StarNeg : Fin 3 → Fin 3 | 0 => 2 | 1 => 2 | 2 => 0
/-- Evaluation of `h3StarNeg` at `0`. -/
@[simp] theorem h3StarNeg_zero : h3StarNeg 0 = 2 := by rfl
/-- Evaluation of `h3StarNeg` at `1`. -/
@[simp] theorem h3StarNeg_one : h3StarNeg 1 = 2 := by rfl
/-- Evaluation of `h3StarNeg` at `2`. -/
@[simp] theorem h3StarNeg_two : h3StarNeg 2 = 0 := by rfl
/-- Universal dual-pseudocomplement property on `Fin 3`: `h3StarNeg x ≤ y ↔ x ⊔ y = ⊤`. -/
theorem h3StarNeg_le_iff (x y : Fin 3) : h3StarNeg x ≤ y ↔ x ⊔ y = ⊤ := by revert x y; decide
/-- `h3StarNeg x` equals the infimum `sInf {y : Fin 3 | x ⊔ y = ⊤}` in `Fin 3`. -/
theorem h3StarNeg_eq_sInf (x : Fin 3) : h3StarNeg x = sInf {y : Fin 3 | x ⊔ y = ⊤} :=
  le_antisymm (le_sInf fun y hy ↦ (h3StarNeg_le_iff x y).mpr hy)
    (sInf_le ((h3StarNeg_le_iff x (h3StarNeg x)).mp le_rfl))
/-- Complete truth table for Heyting implication `⇨` on `Fin 3`. -/
theorem h3Star_himp_table :
    ((0 : Fin 3) ⇨ 0 = 2 ∧ (0 : Fin 3) ⇨ 1 = 2 ∧ (0 : Fin 3) ⇨ 2 = 2) ∧
    ((1 : Fin 3) ⇨ 0 = 0 ∧ (1 : Fin 3) ⇨ 1 = 2 ∧ (1 : Fin 3) ⇨ 2 = 2) ∧
    ((2 : Fin 3) ⇨ 0 = 0 ∧ (2 : Fin 3) ⇨ 1 = 1 ∧ (2 : Fin 3) ⇨ 2 = 2) := by decide
/-- Excluded-middle join law `x ⊔ h3StarNeg x = ⊤` on `Fin 3`. -/
theorem sup_h3StarNeg_eq_top (x : Fin 3) : x ⊔ h3StarNeg x = ⊤ :=
  (h3StarNeg_le_iff x (h3StarNeg x)).mp le_rfl
/-- Double-negation contraction `h3StarNeg (h3StarNeg x) ≤ x` on `Fin 3`. -/
theorem h3StarNeg_h3StarNeg_le (x : Fin 3) : h3StarNeg (h3StarNeg x) ≤ x := by revert x; decide

/-- Functional Fidel structure on `Fin 3` with singleton sets `negSet x = {h3StarNeg x}`. -/
def h3StarFidelStructure : FidelStructure (Fin 3) :=
  { negSet x := {h3StarNeg x}
    nonempty_negSet x := ⟨h3StarNeg x, rfl⟩
    sup_eq_top_of_mem {_ _} hy := by subst hy; exact sup_h3StarNeg_eq_top _
    exists_le_of_mem {x _} hy := by
      subst hy; exact ⟨h3StarNeg (h3StarNeg x), rfl, h3StarNeg_h3StarNeg_le x⟩ }
/-- Negation set of `h3StarFidelStructure` at `x`. -/
@[simp] theorem h3StarFidelStructure_negSet (x : Fin 3) :
    h3StarFidelStructure.negSet x = {h3StarNeg x} := by rfl
/-- Membership characterization for `h3StarFidelStructure.negSet`. -/
theorem mem_h3StarFidelStructure_negSet_iff {x y : Fin 3} :
    y ∈ h3StarFidelStructure.negSet x ↔ y = h3StarNeg x := Iff.rfl
/-- `h3StarFidelStructure` is a strict same-carrier substructure of `FidelStructure.m3`. -/
theorem h3StarFidelStructure_substructure_m3 :
    h3StarFidelStructure.IsSubstructure FidelStructure.m3 (GeneralizedHeytingHom.id (Fin 3)) ∧
      h3StarFidelStructure ≠ FidelStructure.m3 := by
  refine ⟨FidelStructure.isSubstructure_iff.mpr ⟨fun _ _ h ↦ h, fun x y hy ↦ ?_⟩, fun hEq ↦ ?_⟩
  · rw [mem_h3StarFidelStructure_negSet_iff] at hy
    rw [GeneralizedHeytingHom.id_apply, GeneralizedHeytingHom.id_apply, hy]
    rcases x with ⟨_ | _ | _ | k, hk⟩ <;> first | simp | omega
  · have hmem : (1 : Fin 3) ∈ h3StarFidelStructure.negSet 2 := by
      rw [hEq, FidelStructure.m3_negSet_two]; trivial
    rw [mem_h3StarFidelStructure_negSet_iff] at hmem; exact absurd hmem (by decide)

/-! ### Unique Algebraic Set Valuation on $\mathbf{V}^{\mathbf{H}_3^*}$ -/

private noncomputable def h3StarSetEvalFun : SetFormula (BVSet.{u, 0} (Fin 3)) 0 → Fin 3
  | .eq t₁ t₂ => hvEq t₁.paramOfZero t₂.paramOfZero
  | .mem t₁ t₂ => hvMem t₁.paramOfZero t₂.paramOfZero
  | .and φ ψ => h3StarSetEvalFun φ ⊓ h3StarSetEvalFun ψ
  | .or φ ψ => h3StarSetEvalFun φ ⊔ h3StarSetEvalFun ψ
  | .imp φ ψ => h3StarSetEvalFun φ ⇨ h3StarSetEvalFun ψ
  | .neg φ => h3StarNeg (h3StarSetEvalFun φ)
  | .ex φ => ⨆ x : BVSet.{u, 0} (Fin 3), h3StarSetEvalFun (φ.inst1 x)
  | .all φ => ⨅ x : BVSet.{u, 0} (Fin 3), h3StarSetEvalFun (φ.inst1 x)
termination_by φ => φ.size

/-- Canonical algebraic Fidel set valuation over `h3StarFidelStructure`. -/
noncomputable def h3StarSetValuation : FidelSetValuation.{u, 0} h3StarFidelStructure :=
  { toFun := h3StarSetEvalFun, map_eq' _ _ := by rw [h3StarSetEvalFun]
    map_mem' _ _ := by rw [h3StarSetEvalFun], map_and' _ _ := by rw [h3StarSetEvalFun]
    map_or' _ _ := by rw [h3StarSetEvalFun], map_imp' _ _ := by rw [h3StarSetEvalFun]
    map_ex' _ := by rw [h3StarSetEvalFun], map_all' _ := by rw [h3StarSetEvalFun]
    map_neg_mem' φ := by
      change h3StarSetEvalFun (.neg φ) ∈ h3StarFidelStructure.negSet (h3StarSetEvalFun φ)
      rw [h3StarSetEvalFun, mem_h3StarFidelStructure_negSet_iff]
    map_neg_neg_le' φ := by
      change h3StarSetEvalFun (.neg (.neg φ)) ≤ h3StarSetEvalFun φ
      rw [h3StarSetEvalFun, h3StarSetEvalFun]; exact h3StarNeg_h3StarNeg_le _ }
/-- `h3StarSetValuation` evaluates negation truth-functionally via `h3StarNeg`. -/
@[simp] theorem h3StarSetValuation_neg (φ : SetFormula (BVSet.{u, 0} (Fin 3)) 0) :
    h3StarSetValuation.{u} (.neg φ) = h3StarNeg (h3StarSetValuation.{u} φ) := by
  change h3StarSetEvalFun (.neg φ) = h3StarNeg (h3StarSetEvalFun φ); rw [h3StarSetEvalFun]

private theorem eval_eq_h3StarSetValuation (v : FidelSetValuation.{u, 0} h3StarFidelStructure) :
    ∀ φ : SetFormula (BVSet.{u, 0} (Fin 3)) 0, v φ = h3StarSetValuation.{u} φ
  | .eq _ _ | .mem _ _ => by simp
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
    simp [eval_eq_h3StarSetValuation v φ, eval_eq_h3StarSetValuation v ψ]
  | .neg φ => by
    rw [mem_h3StarFidelStructure_negSet_iff.mp (v.map_neg_mem φ), h3StarSetValuation_neg,
      eval_eq_h3StarSetValuation v φ]
  | .ex φ => by
    rw [v.map_ex, h3StarSetValuation.map_ex]
    exact iSup_congr fun x ↦ eval_eq_h3StarSetValuation v (φ.inst1 x)
  | .all φ => by
    rw [v.map_all, h3StarSetValuation.map_all]
    exact iInf_congr fun x ↦ eval_eq_h3StarSetValuation v (φ.inst1 x)
termination_by φ => φ.size
/-- `h3StarSetValuation` is the unique `FidelSetValuation` over `h3StarFidelStructure`. -/
theorem h3StarSetValuation_unique (v : FidelSetValuation.{u, 0} h3StarFidelStructure) :
    v = h3StarSetValuation.{u} := FidelSetValuation.ext (eval_eq_h3StarSetValuation v)

/-! ### Failure of Leibniz's Law in $\mathbf{V}^{\mathbf{H}_3^*}$ -/

/-- Single-element name $u_w = \{\langle w, \tfrac12 \rangle\}$ assigning weight `1` to `w`. -/
def uName (w : BVSet.{u, 0} (Fin 3)) : BVSet.{u, 0} (Fin 3) :=
  BVSet.mk PUnit.{u + 1} (fun _ ↦ w) (fun _ ↦ (1 : Fin 3))
/-- Definitional unfolding of `uName`. -/
theorem uName_def (w : BVSet.{u, 0} (Fin 3)) :
    uName w = BVSet.mk PUnit.{u + 1} (fun _ ↦ w) (fun _ ↦ (1 : Fin 3)) := by rfl
/-- Single-element name $v_w = \{\langle w, 1 \rangle\}$ assigning weight `2` to `w`. -/
def vName (w : BVSet.{u, 0} (Fin 3)) : BVSet.{u, 0} (Fin 3) :=
  BVSet.mk PUnit.{u + 1} (fun _ ↦ w) (fun _ ↦ (2 : Fin 3))
/-- Definitional unfolding of `vName`. -/
theorem vName_def (w : BVSet.{u, 0} (Fin 3)) :
    vName w = BVSet.mk PUnit.{u + 1} (fun _ ↦ w) (fun _ ↦ (2 : Fin 3)) := by rfl
/-- Unary membership formula $\psi_w(x) := (w \in x)$ with parameter `w`. -/
def memFromParam (w : BVSet.{u, 0} (Fin 3)) : SetFormula (BVSet.{u, 0} (Fin 3)) 1 :=
  .mem (.param w) (.bvar 0)
/-- Definitional unfolding of `memFromParam`. -/
theorem memFromParam_def (w : BVSet.{u, 0} (Fin 3)) :
    memFromParam w = .mem (.param w) (.bvar 0) := by rfl
/-- Negated unary membership formula $\phi_w(x) := \neg(w \in x)$ with parameter `w`. -/
def negMemFromParam (w : BVSet.{u, 0} (Fin 3)) : SetFormula (BVSet.{u, 0} (Fin 3)) 1 :=
  .neg (memFromParam w)
/-- Definitional unfolding of `negMemFromParam`. -/
theorem negMemFromParam_def (w : BVSet.{u, 0} (Fin 3)) :
    negMemFromParam w = .neg (memFromParam w) := by rfl
/-- Instantiating `memFromParam w` at `z` yields `.mem (.param w) (.param z)`. -/
@[simp] theorem memFromParam_inst1 (w z : BVSet.{u, 0} (Fin 3)) :
    (memFromParam w).inst1 z = .mem (.param w) (.param z) := by rfl
/-- Instantiating `negMemFromParam w` at `z` yields `.neg (.mem (.param w) (.param z))`. -/
@[simp] theorem negMemFromParam_inst1 (w z : BVSet.{u, 0} (Fin 3)) :
    (negMemFromParam w).inst1 z = .neg (.mem (.param w) (.param z)) := by rfl
/-- Heyting equality between `uName w` and `vName w` evaluates to `1` ($\tfrac12$). -/
@[simp] theorem hvEq_uName_vName (w : BVSet.{u, 0} (Fin 3)) : hvEq (uName w) (vName w) = 1 := by
  rw [uName_def, vName_def, BVSet.hvEq_mk, BVSet.hvEq_refl, iSup_const, iSup_const, iInf_const,
    iInf_const]; decide
/-- Membership value `⟦w ∈ vName w⟧` equals `2` ($1$). -/
@[simp] theorem hvMem_w_vName (w : BVSet.{u, 0} (Fin 3)) : hvMem w (vName w) = 2 := by
  rw [vName_def, BVSet.hvMem_mk, BVSet.hvEq_refl, iSup_const]; decide
/-- Membership value `⟦w ∈ uName w⟧` equals `1` ($\tfrac12$). -/
@[simp] theorem hvMem_w_uName (w : BVSet.{u, 0} (Fin 3)) : hvMem w (uName w) = 1 := by
  rw [uName_def, BVSet.hvMem_mk, BVSet.hvEq_refl, iSup_const]; decide
/-- `h3StarSetValuation` assigns `2` ($1$) to $\psi_w(v_w)$. -/
theorem h3StarSetValuation_memFromParam_vName (w : BVSet.{u, 0} (Fin 3)) :
    h3StarSetValuation.{u} ((memFromParam w).inst1 (vName w)) = 2 := by simp
/-- `h3StarSetValuation` assigns `1` ($\tfrac12$) to $\psi_w(u_w)$. -/
theorem h3StarSetValuation_memFromParam_uName (w : BVSet.{u, 0} (Fin 3)) :
    h3StarSetValuation.{u} ((memFromParam w).inst1 (uName w)) = 1 := by simp
/-- Positive Leibniz inequality holds for $\psi_w$ at `uName w` and `vName w`. -/
theorem h3StarSetValuation_imp_memFromParam_uName_vName (w : BVSet.{u, 0} (Fin 3)) :
    h3StarSetValuation.{u}
        (.imp ((memFromParam w).inst1 (uName w)) ((memFromParam w).inst1 (vName w))) = 2 ∧
      hvEq (uName w) (vName w) ≤ h3StarSetValuation.{u}
        (.imp ((memFromParam w).inst1 (uName w)) ((memFromParam w).inst1 (vName w))) := by
  simp only [FidelSetValuation.map_imp, h3StarSetValuation_memFromParam_uName,
    h3StarSetValuation_memFromParam_vName, hvEq_uName_vName]; decide
/-- `h3StarSetValuation` assigns `2` ($1$) to $\neg \psi_w(u_w)$. -/
theorem h3StarSetValuation_negMemFromParam_uName (w : BVSet.{u, 0} (Fin 3)) :
    h3StarSetValuation.{u} ((negMemFromParam w).inst1 (uName w)) = 2 := by simp
/-- `h3StarSetValuation` assigns `0` ($0$) to $\neg \psi_w(v_w)$. -/
theorem h3StarSetValuation_negMemFromParam_vName (w : BVSet.{u, 0} (Fin 3)) :
    h3StarSetValuation.{u} ((negMemFromParam w).inst1 (vName w)) = 0 := by simp
/-- For $\phi_w(x) := \neg(w \in x)$, `(u_w ≈ v_w ∧ φ_w(u_w)) → φ_w(v_w)` evaluates to `0`,
violating the Leibniz inequality `1 ≤ 0`. -/
theorem h3StarSetValuation_leibniz_counterexample (w : BVSet.{u, 0} (Fin 3)) :
    hvEq (uName w) (vName w) ⊓ h3StarSetValuation.{u} ((negMemFromParam w).inst1 (uName w)) = 1 ∧
      h3StarSetValuation.{u} (leibnizAxiomInstance (negMemFromParam w) (uName w) (vName w)) = 0 ∧
      ¬ (hvEq (uName w) (vName w) ⊓
          h3StarSetValuation.{u} ((negMemFromParam w).inst1 (uName w)) ≤
          h3StarSetValuation.{u} ((negMemFromParam w).inst1 (vName w))) := by
  rw [leibnizAxiomInstance_def]
  simp only [FidelSetValuation.map_imp, FidelSetValuation.map_and, FidelSetValuation.map_eq,
    SetTerm.paramOfZero_param, hvEq_uName_vName, h3StarSetValuation_negMemFromParam_uName,
    h3StarSetValuation_negMemFromParam_vName]; decide
/-- `h3StarSetValuation` fails `FidelSetValuation.IsLeibniz`. -/
theorem not_h3StarSetValuation_isLeibniz : ¬ (h3StarSetValuation.{u}).IsLeibniz := fun hL ↦
  (h3StarSetValuation_leibniz_counterexample BVSet.empty).2.2
    (FidelSetValuation.isLeibniz_iff.mp hL (negMemFromParam BVSet.empty)
      (uName BVSet.empty) (vName BVSet.empty))
/-- No Fidel set valuation over `h3StarFidelStructure` satisfies Leibniz's law. -/
theorem not_exists_isLeibniz_h3Star :
    ¬ ∃ v : FidelSetValuation.{u, 0} h3StarFidelStructure, v.IsLeibniz := by
  rintro ⟨v, hv⟩
  rw [h3StarSetValuation_unique v] at hv; exact not_h3StarSetValuation_isLeibniz hv

/-! ### Failure of Separation in $\mathbf{V}^{\mathbf{H}_3^*}$ -/

private lemma fin_cases_one {α : Type*} {n : ℕ} (a : α) (f : Fin (n + 1) → α) :
    Fin.cases a f 1 = f 0 := rfl
private lemma fin_cases_two {α : Type*} {n : ℕ} (a : α) (f : Fin (n + 2) → α) :
    Fin.cases a f 2 = f 1 := rfl
private lemma close_subst_bvar0_eq_inst1 {P : Type*} {n : ℕ} (z : P) (ρ : Fin n → P)
    (φ : SetFormula P 1) : (φ.subst (fun _ ↦ .bvar 0)).close (Fin.cases z ρ) = φ.inst1 z := by
  rw [SetFormula.close_subst, SetFormula.close_def, SetFormula.inst1_def, SetFormula.inst_def]
  congr 1; funext i; rw [Fin.eq_zero i]; rfl
private lemma fin3_sep_obstruction (a b : Fin 3) (hab : (1 : Fin 3) ⊓ a ≤ b) :
    ((a ⇨ ((2 : Fin 3) ⊓ 2)) ⊓ (((2 : Fin 3) ⊓ 2) ⇨ a)) ⊓
      ((b ⇨ ((2 : Fin 3) ⊓ 0)) ⊓ (((2 : Fin 3) ⊓ 0) ⇨ b)) ≤ ⊥ := by revert a b hab; decide

/-- Separation for $\neg(w \in z)$ evaluates to `0` (`⊥`) in `h3StarSetValuation`. -/
theorem h3StarSetValuation_separationAxiom_eq_zero (w : BVSet.{u, 0} (Fin 3)) :
    h3StarSetValuation.{u} (separationAxiom (negMemFromParam w)) = 0 := by
  change h3StarSetValuation.{u} (separationAxiom (negMemFromParam w)) = ⊥
  rw [eq_bot_iff, ← SetFormula.close_zero Fin.elim0 (separationAxiom (negMemFromParam w)),
    SetFormula.separationAxiom_def]
  simp only [FidelSetValuation.eval_close_all, FidelSetValuation.eval_close_ex]
  refine (iInf_le _ (BVSet.pair (uName w) (vName w))).trans <| iSup_le fun y ↦ ?_
  refine (le_inf (iInf_le _ (uName w)) (iInf_le _ (vName w))).trans ?_
  simp only [SetFormula.close_biimp, FidelSetValuation.map_biimp, SetFormula.close_and,
    FidelSetValuation.map_and, SetFormula.close_mem, FidelSetValuation.map_mem,
    SetTerm.paramOfZero_param, SetTerm.eval_bvar, Fin.cases_zero, fin_cases_one, fin_cases_two,
    close_subst_bvar0_eq_inst1, BVSet.hvMem_pair, BVSet.hvEq_refl, hvEq_uName_vName,
    BVSet.hvEq_symm (vName w) (uName w), h3StarSetValuation_negMemFromParam_uName,
    h3StarSetValuation_negMemFromParam_vName]
  have hmem_u : ((⊤ : Fin 3) ⊔ 1) = 2 := by decide
  have hmem_v : ((1 : Fin 3) ⊔ ⊤) = 2 := by decide
  rw [hmem_u, hmem_v]
  have hcongr : (1 : Fin 3) ⊓ hvMem (uName w) y ≤ hvMem (vName w) y := by
    simpa [hvEq_uName_vName] using BVSet.hvMem_congr_left (uName w) (vName w) y
  exact fin3_sep_obstruction (hvMem (uName w) y) (hvMem (vName w) y) hcongr
/-- The Separation axiom for $\neg(w \in z)$ is invalid in `h3StarSetValuation`. -/
theorem not_h3StarSetValuation_models_separationAxiom (w : BVSet.{u, 0} (Fin 3)) :
    ¬ h3StarSetValuation.{u}.Models (separationAxiom (negMemFromParam w)) := by
  rw [FidelSetValuation.models_iff, h3StarSetValuation_separationAxiom_eq_zero]; decide
/-- Despite refuting Separation on negated formulas, `h3StarSetValuation` validates all
Leibniz-independent closed axioms of $ZFC_\omega$ (including both empty-set sentences). -/
theorem h3StarSetValuation_models_non_leibniz_zf_sentences :
    h3StarSetValuation.{0}.Models extensionalitySentence ∧
    h3StarSetValuation.{0}.Models pairingSentence ∧ h3StarSetValuation.{0}.Models unionSentence ∧
    h3StarSetValuation.{0}.Models powersetSentence ∧
    h3StarSetValuation.{0}.Models emptySetSentence ∧
    h3StarSetValuation.{0}.Models emptySetNegEqSentence ∧
    h3StarSetValuation.{0}.Models infinitySentence := by
  refine ⟨models_extensionalitySentence _, models_pairingSentence _,
    models_unionSentence _, models_powersetSentence _, models_emptySetSentence _,
    models_emptySetNegEqSentence_of_neg_eq_self_bot _ fun z ↦ ?_,
    models_infinitySentence _⟩
  rw [h3StarSetValuation_neg, FidelSetValuation.map_eq, SetTerm.paramOfZero_param,
    BVSet.hvEq_refl]; decide

/-! ### Propositional Matrix $\langle \mathbf{H}_3^*, \{2\} \rangle$ Extending $C_\omega$ -/

private def h3StarPropEvalFun {P : Type u} (v₀ : P → Fin 3) : ComegaFormula P → Fin 3
  | .var p => v₀ p | .neg φ => h3StarNeg (h3StarPropEvalFun v₀ φ)
  | .and φ ψ => h3StarPropEvalFun v₀ φ ⊓ h3StarPropEvalFun v₀ ψ
  | .or φ ψ => h3StarPropEvalFun v₀ φ ⊔ h3StarPropEvalFun v₀ ψ
  | .imp φ ψ => h3StarPropEvalFun v₀ φ ⇨ h3StarPropEvalFun v₀ ψ
/-- Algebraic propositional valuation into `h3StarFidelStructure` extending `v₀ : P → Fin 3`. -/
def h3StarPropEval {P : Type u} (v₀ : P → Fin 3) : FidelValuation P h3StarFidelStructure :=
  { toFun := h3StarPropEvalFun v₀, map_and' _ _ := rfl, map_or' _ _ := rfl, map_imp' _ _ := rfl
    map_neg_mem' _ := rfl, map_neg_neg_le' φ := h3StarNeg_h3StarNeg_le (h3StarPropEvalFun v₀ φ) }
/-- `h3StarPropEval v₀` agrees with `v₀` on propositional variables. -/
@[simp] theorem h3StarPropEval_var {P : Type u} (v₀ : P → Fin 3) (p : P) :
    h3StarPropEval v₀ (.var p) = v₀ p := by rfl
/-- `h3StarPropEval v₀` evaluates negation via `h3StarNeg`. -/
@[simp] theorem h3StarPropEval_neg {P : Type u} (v₀ : P → Fin 3) (φ : ComegaFormula P) :
    h3StarPropEval v₀ φ.neg = h3StarNeg (h3StarPropEval v₀ φ) := by rfl
/-- Every `FidelValuation` into `h3StarFidelStructure` equals `h3StarPropEval` on its atoms. -/
theorem h3StarPropEval_unique {P : Type u} (v : FidelValuation P h3StarFidelStructure) :
    v = h3StarPropEval (fun p ↦ v (.var p)) := by
  refine FidelValuation.ext fun φ ↦ ?_; induction φ with
  | var _ => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | neg ψ ih =>
    rw [mem_h3StarFidelStructure_negSet_iff.mp (v.map_neg_mem ψ), h3StarPropEval_neg, ih]
/-- The matrix $\langle \mathbf{H}_3^*, \{2\} \rangle$ preserves consequence in $C_\omega$. -/
theorem h3StarPropEval_eq_two_of_comegaProvable {P : Type u} {Γ : Set (ComegaFormula P)}
    {φ : ComegaFormula P} (h : ComegaProvable Γ φ) (v₀ : P → Fin 3)
    (hΓ : ∀ ψ ∈ Γ, h3StarPropEval v₀ ψ = 2) : h3StarPropEval v₀ φ = 2 :=
  h.eval_eq_top (FidelValuation.modelsTheory_iff.mpr hΓ)
/-- Every theorem of $C_{\omega, 3}$ evaluates to `2` in `h3StarPropEval`. -/
theorem h3StarPropEval_eq_two_of_comegaThreeProvable {P : Type u} {φ : ComegaFormula P}
    (h : ComegaNProvable 3 ∅ φ) (v₀ : P → Fin 3) : h3StarPropEval v₀ φ = 2 :=
  h.eval_eq_top (GeneralizedHeytingAlgebra.isChainBounded_fin_of_lt (by omega))
    (h3StarPropEval v₀).modelsTheory_empty
/-- Every theorem of $C_{\omega, \infty}$ evaluates to `2` in `h3StarPropEval`. -/
theorem h3StarPropEval_eq_two_of_comegaInftyProvable {P : Type u} {φ : ComegaFormula P}
    (h : ComegaInftyProvable ∅ φ) (v₀ : P → Fin 3) : h3StarPropEval v₀ φ = 2 :=
  h.eval_eq_top ((GeneralizedHeytingAlgebra.isPrelinear_iff (Fin 3)).mpr (by decide))
    (h3StarPropEval v₀).modelsTheory_empty
/-- Paraconsistency of $\langle \mathbf{H}_3^*, \{2\} \rangle$: at `v₀ p = 1, v₀ q = 0`,
`(p ∧ ¬p) = 1` and `((p ∧ ¬p) → q) = 0 ≠ 2`. -/
theorem h3StarPropEval_explosion_counterexample {P : Type u} {p q : P} (v₀ : P → Fin 3)
    (hp : v₀ p = 1) (hq : v₀ q = 0) :
    h3StarPropEval v₀ ((ComegaFormula.var p).and (ComegaFormula.var p).neg) = 1 ∧
      h3StarPropEval v₀
        (((ComegaFormula.var p).and (ComegaFormula.var p).neg).imp (.var q)) = 0 := by
  simp only [FidelValuation.map_imp, FidelValuation.map_and, h3StarPropEval_var,
    h3StarPropEval_neg, hp, hq]; decide
/-- Set-theoretic non-explosion in `h3StarSetValuation` on `(w ∈ u_w) ∧ ¬(w ∈ u_w)`. -/
theorem h3StarSetValuation_non_explosive (w : BVSet.{u, 0} (Fin 3)) :
    h3StarSetValuation.{u}
        (.and ((memFromParam w).inst1 (uName w)) ((negMemFromParam w).inst1 (uName w))) = 1 ∧
      h3StarSetValuation.{u} (.imp (.and ((memFromParam w).inst1 (uName w))
        ((negMemFromParam w).inst1 (uName w))) comprehensionParadoxSentence) = 0 ∧
      ¬ h3StarSetValuation.{u}.Models (.imp (.and ((memFromParam w).inst1 (uName w))
        ((negMemFromParam w).inst1 (uName w))) comprehensionParadoxSentence) := by
  rw [FidelSetValuation.models_iff]; simp only [FidelSetValuation.map_imp,
    FidelSetValuation.map_and, h3StarSetValuation_memFromParam_uName,
    h3StarSetValuation_negMemFromParam_uName,
    eval_comprehensionParadoxSentence_eq_bot]; decide

end Papers.arxiv_2210_08070
