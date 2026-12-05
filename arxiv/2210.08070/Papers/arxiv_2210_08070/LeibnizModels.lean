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

public import Papers.arxiv_2210_08070.FidelSetModels
public import PaperLib.Logic.NonClassical.Paraconsistent.Calculus

/-!
# Paraconsistent Leibniz Models, $\mathbf{V}^{\mathcal{M}_3}$, and Bounded Quantifiers

This module formalizes standard parity Leibniz models over complete $C_\omega$-structures, the
three-element-chain set model $\mathbf{V}^{\mathcal{M}_3}$ together with its alternative
$(1, \tfrac12)$ non-standard Leibniz valuation, paraconsistency and $C_{\omega, 3}$ validity,
Theorem 4.1 (Leibniz's law for standard models), Remark 4.2 dialetheia phenomena, bounded
quantifier evaluation formulas (`eval_close_bex`, `eval_close_ball`, `lemma_BQ`), and
negation-free Leibniz/bounded-quantifier theorems (`leibniz_of_isNegFree`,
`eval_close_bex_of_isNegFree`, `eval_close_ball_of_isNegFree`) under standard Lean axioms.

## Main declarations

- `standardLeibnizValuation`, `saturatedStandardValuation`,
  `standardLeibnizValuation_neg_of_ne_neg`, `standardLeibnizValuation_neg_neg`,
  `standardLeibnizValuation_neg_three_of_ne_neg`, `standardLeibnizValuation_neg_four`,
  `standard_negPow_even`, `standard_negPow_odd`, `standard_isLeibniz`.
- `top_mem_m3_negSet`, `m3_negSet_top`, `m3StandardValuation`, `m3VName`, `m3UName`,
  `m3MemFormula`, `m3StandardValuation_example`, `m3_half_top_pair_leibniz`, `m3HalfTopValuation`,
  `m3HalfTopValuation_isLeibniz`, `m3HalfTopValuation_neg_mem_m3VName`,
  `m3HalfTopValuation_neg_mem_m3UName`.
- `m3StandardValuation_dialetheia_paraconsistent`, `m3StandardValuation_half_explosion_failure`,
  `liftSetFormula`, `propLiftValuation`, `m3StandardValuation_models_comegaThree`,
  `m3StandardValuation_models_comegaInfty`, `m3StandardValuation_not_models_godel_two`.
- `theorem_LL`, `theorem_LL_himp`, `theorem_LL_saturated`.
- `standardLeibnizValuation_models_neg_ex_mem_self`,
  `standardLeibnizValuation_models_neg_ex_ex_neg_eq`,
  `standardLeibnizValuation_models_ex_ex_neg_eq`, `m3StandardValuation_remark_sentences`,
  `m3HalfTopValuation_remark_important`.
- `bex_param_eq`, `ball_param_eq`, `eval_close_bex`, `eval_close_ball`, `eval_bex_eq_iSup`,
  `eval_ball_eq_iInf`, `lemma_BQ_bex`, `lemma_BQ_ball`, `lemma_BQ`,
  `standardLeibnizValuation_lemma_BQ`, `leibniz_of_isNegFree`, `leibniz_himp_of_isNegFree`,
  `eval_close_bex_of_isNegFree`, `eval_close_ball_of_isNegFree`.

## Source correspondence

All references point to `main.tex` (lines 426–478):
- Subsection 4.2, line 428: `standardLeibnizValuation`, `saturatedStandardValuation`,
  `standardLeibnizValuation_neg_of_ne_neg`, `standardLeibnizValuation_neg_neg`,
  `standardLeibnizValuation_neg_three_of_ne_neg`, `standardLeibnizValuation_neg_four`,
  `standard_negPow_even`, `standard_negPow_odd`, `standardLeibnizValuation_negPow_even`,
  `standardLeibnizValuation_negPow_odd`.
- Lines 431–439: `top_mem_m3_negSet`, `m3_negSet_top`, `m3StandardValuation`, `m3VName`, `m3UName`,
  `m3MemFormula`, `m3StandardValuation_example`, `m3_half_top_pair_leibniz`, `m3HalfTopValuation`,
  `m3HalfTopValuation_isLeibniz`, `m3StandardValuation_dialetheia_paraconsistent`,
  `m3StandardValuation_half_explosion_failure`, `m3StandardValuation_models_comegaThree`,
  `m3StandardValuation_not_models_godel_two`.
- Theorem 4.1, lines 441–445: `standard_isLeibniz`, `theorem_LL`, `theorem_LL_himp`,
  `theorem_LL_saturated`.
- Remark 4.2, lines 452–456: `standardLeibnizValuation_models_neg_ex_mem_self`,
  `standardLeibnizValuation_models_neg_ex_ex_neg_eq`, `m3StandardValuation_remark_sentences`,
  `m3HalfTopValuation_remark_important`.
- Lemma 4.3, lines 460–477: `bex_param_eq`, `ball_param_eq`, `eval_close_bex`,
  `eval_close_ball`, `eval_bex_eq_iSup`, `eval_ball_eq_iInf`, `lemma_BQ_bex`, `lemma_BQ_ball`,
  `lemma_BQ`, `standardLeibnizValuation_lemma_BQ`, `leibniz_of_isNegFree`,
  `leibniz_himp_of_isNegFree`, `eval_close_bex_of_isNegFree`, `eval_close_ball_of_isNegFree`.
-/

universe u v

public section

namespace Papers.arxiv_2210_08070

open Paraconsistent Forcing Forcing.BVSet SetFormula

/-! ### Standard Parity Leibniz Models -/

/-- Standard parity Fidel set valuation over a complete $C_\omega$-structure with `⊤ ∈ S.negSet x`
and `S.negSet ⊤ = Set.univ`. -/
def standardLeibnizValuation {A : Type v} [Order.Frame A] (S : FidelStructure A)
    (htop : ∀ x : A, ⊤ ∈ S.negSet x) (huniv : S.negSet ⊤ = Set.univ) :
    FidelSetValuation.{u, v} S :=
  FidelSetValuation.standard.{u, v} S htop huniv
/-- Definitional characterization of `standardLeibnizValuation`. -/
theorem standardLeibnizValuation_def {A : Type v} [Order.Frame A] (S : FidelStructure A)
    (htop : ∀ x : A, ⊤ ∈ S.negSet x) (huniv : S.negSet ⊤ = Set.univ) :
    standardLeibnizValuation.{u, v} S htop huniv =
      FidelSetValuation.standard.{u, v} S htop huniv := by rfl
/-- Standard parity Fidel set valuation over the saturated $C_\omega$-structure on a frame `A`. -/
def saturatedStandardValuation (A : Type v) [Order.Frame A] :
    FidelSetValuation.{u, v} (FidelStructure.saturated A) :=
  standardLeibnizValuation.{u, v} (FidelStructure.saturated A)
    FidelStructure.top_mem_saturated_negSet FidelStructure.saturated_negSet_top
/-- Definitional characterization of `saturatedStandardValuation`. -/
theorem saturatedStandardValuation_def (A : Type v) [Order.Frame A] :
    saturatedStandardValuation.{u, v} A =
      standardLeibnizValuation.{u, v} (FidelStructure.saturated A)
        FidelStructure.top_mem_saturated_negSet FidelStructure.saturated_negSet_top := by rfl
/-- Single negation of any closed formula `ψ` not of the form `.neg φ` evaluates to `⊤`. -/
theorem standardLeibnizValuation_neg_of_ne_neg {A : Type v} [Order.Frame A]
    (S : FidelStructure A) (htop : ∀ x : A, ⊤ ∈ S.negSet x) (huniv : S.negSet ⊤ = Set.univ)
    {ψ : SetFormula (BVSet.{u, v} A) 0} (hne : ∀ φ, ψ ≠ .neg φ) :
    standardLeibnizValuation.{u, v} S htop huniv (.neg ψ) = ⊤ :=
  FidelSetValuation.standard_neg_of_ne_neg S htop huniv hne
/-- Double negation contracts identically in `standardLeibnizValuation`. -/
@[simp] theorem standardLeibnizValuation_neg_neg {A : Type v} [Order.Frame A]
    (S : FidelStructure A) (htop : ∀ x : A, ⊤ ∈ S.negSet x) (huniv : S.negSet ⊤ = Set.univ)
    (ψ : SetFormula (BVSet.{u, v} A) 0) :
    standardLeibnizValuation.{u, v} S htop huniv (.neg (.neg ψ)) =
      standardLeibnizValuation.{u, v} S htop huniv ψ :=
  FidelSetValuation.standard_neg_neg S htop huniv ψ
/-- Triple negation of any non-negated closed formula `ψ` equals `v (¬ψ) = ⊤`. -/
theorem standardLeibnizValuation_neg_three_of_ne_neg {A : Type v} [Order.Frame A]
    (S : FidelStructure A) (htop : ∀ x : A, ⊤ ∈ S.negSet x) (huniv : S.negSet ⊤ = Set.univ)
    {ψ : SetFormula (BVSet.{u, v} A) 0} (hne : ∀ φ, ψ ≠ .neg φ) :
    standardLeibnizValuation.{u, v} S htop huniv (.neg (.neg (.neg ψ))) =
        standardLeibnizValuation.{u, v} S htop huniv (.neg ψ) ∧
      standardLeibnizValuation.{u, v} S htop huniv (.neg (.neg (.neg ψ))) = ⊤ := by
  rw [standardLeibnizValuation_neg_neg]
  exact ⟨rfl, standardLeibnizValuation_neg_of_ne_neg S htop huniv hne⟩
/-- Quadruple negation contracts to double negation and to `v ψ`. -/
theorem standardLeibnizValuation_neg_four {A : Type v} [Order.Frame A] (S : FidelStructure A)
    (htop : ∀ x : A, ⊤ ∈ S.negSet x) (huniv : S.negSet ⊤ = Set.univ)
    (ψ : SetFormula (BVSet.{u, v} A) 0) :
    standardLeibnizValuation.{u, v} S htop huniv (.neg (.neg (.neg (.neg ψ)))) =
        standardLeibnizValuation.{u, v} S htop huniv (.neg (.neg ψ)) ∧
      standardLeibnizValuation.{u, v} S htop huniv (.neg (.neg (.neg (.neg ψ)))) =
        standardLeibnizValuation.{u, v} S htop huniv ψ := by simp
/-- Even iterated negation `¬^(2k) ψ` preserves truth value under `FidelSetValuation.standard`. -/
theorem standard_negPow_even {A : Type v} [Order.Frame A] (S : FidelStructure A)
    (htop : ∀ x : A, ⊤ ∈ S.negSet x) (huniv : S.negSet ⊤ = Set.univ)
    (ψ : SetFormula (BVSet.{u, v} A) 0) :
    ∀ k : ℕ, FidelSetValuation.standard.{u, v} S htop huniv (SetFormula.negPow (2 * k) ψ) =
      FidelSetValuation.standard.{u, v} S htop huniv ψ
  | 0 => rfl
  | k + 1 => by
    change FidelSetValuation.standard.{u, v} S htop huniv
        (.neg (.neg (SetFormula.negPow (2 * k) ψ))) = _
    rw [FidelSetValuation.standard_neg_neg, standard_negPow_even S htop huniv ψ k]
/-- Odd iterated negation `¬^(2k+1) ψ` of a non-negated formula `ψ` evaluates to `⊤`. -/
theorem standard_negPow_odd {A : Type v} [Order.Frame A] (S : FidelStructure A)
    (htop : ∀ x : A, ⊤ ∈ S.negSet x) (huniv : S.negSet ⊤ = Set.univ)
    {ψ : SetFormula (BVSet.{u, v} A) 0} (hne : ∀ φ, ψ ≠ .neg φ) :
    ∀ k : ℕ, FidelSetValuation.standard.{u, v} S htop huniv (SetFormula.negPow (2 * k + 1) ψ) = ⊤
  | 0 => FidelSetValuation.standard_neg_of_ne_neg S htop huniv hne
  | k + 1 => by
    change FidelSetValuation.standard.{u, v} S htop huniv
        (.neg (.neg (SetFormula.negPow (2 * k + 1) ψ))) = ⊤
    rw [FidelSetValuation.standard_neg_neg, standard_negPow_odd S htop huniv hne k]
/-- Even parity `¬_e ψ` under `standardLeibnizValuation` evaluates to `v ψ`. -/
theorem standardLeibnizValuation_negPow_even {A : Type v} [Order.Frame A] (S : FidelStructure A)
    (htop : ∀ x : A, ⊤ ∈ S.negSet x) (huniv : S.negSet ⊤ = Set.univ)
    (ψ : SetFormula (BVSet.{u, v} A) 0) (k : ℕ) :
    standardLeibnizValuation.{u, v} S htop huniv (SetFormula.negPow (2 * k) ψ) =
      standardLeibnizValuation.{u, v} S htop huniv ψ := by
  rw [standardLeibnizValuation_def]; exact standard_negPow_even S htop huniv ψ k
/-- Odd parity `¬_o ψ` under `standardLeibnizValuation` evaluates to `⊤` for non-negated `ψ`. -/
theorem standardLeibnizValuation_negPow_odd {A : Type v} [Order.Frame A] (S : FidelStructure A)
    (htop : ∀ x : A, ⊤ ∈ S.negSet x) (huniv : S.negSet ⊤ = Set.univ)
    {ψ : SetFormula (BVSet.{u, v} A) 0} (hne : ∀ φ, ψ ≠ .neg φ) (k : ℕ) :
    standardLeibnizValuation.{u, v} S htop huniv (SetFormula.negPow (2 * k + 1) ψ) = ⊤ := by
  rw [standardLeibnizValuation_def]; exact standard_negPow_odd S htop huniv hne k

/-- Every standard parity Fidel set valuation satisfies Leibniz's law. -/
theorem standard_isLeibniz {A : Type v} [Order.Frame A] (S : FidelStructure A)
    (htop : ∀ x : A, ⊤ ∈ S.negSet x) (huniv : S.negSet ⊤ = Set.univ) :
    (FidelSetValuation.standard.{u, v} S htop huniv).IsLeibniz := by
  refine FidelSetValuation.isLeibniz_of_neg_step
    (FidelSetValuation.standard.{u, v} S htop huniv) fun m {n} ψ hψ ih ρ₁ ρ₂ ↦ ?_
  by_cases hnn : ∃ θ, ψ = .neg θ
  · rcases hnn with ⟨χ, rfl⟩
    change χ.size + 1 ≤ m at hψ
    simp only [SetFormula.close_neg, FidelSetValuation.standard_neg_neg]
    exact ih χ ρ₁ ρ₂ (by omega)
  · push Not at hnn
    rw [SetFormula.close_neg ρ₂,
      FidelSetValuation.standard_neg_of_ne_neg S htop huniv
        (FidelSetValuation.close_ne_neg ρ₂ hnn)]
    exact le_top

/-! ### Three-Element Model $\mathbf{V}^{\mathcal{M}_3}$ and the $(1, \tfrac12)$ Valuation -/

/-- Every negation set in `FidelStructure.m3` contains `⊤` (`2 : Fin 3`). -/
theorem top_mem_m3_negSet (x : Fin 3) : (⊤ : Fin 3) ∈ FidelStructure.m3.negSet x := by
  rcases x with ⟨_ | _ | _ | k, hk⟩
  · simp [FidelStructure.m3_negSet_zero]; rfl
  · simp [FidelStructure.m3_negSet_one]; rfl
  · simp [FidelStructure.m3_negSet_two]
  · omega
/-- The negation set of `⊤` (`2 : Fin 3`) in `FidelStructure.m3` is all of `Fin 3`. -/
theorem m3_negSet_top : FidelStructure.m3.negSet ⊤ = Set.univ := FidelStructure.m3_negSet_two
/-- Standard Leibniz valuation over $\mathcal{M}_3$ (`0` = $0$, `1` = $\tfrac12$, `2` = $1$). -/
noncomputable def m3StandardValuation : FidelSetValuation.{u, 0} FidelStructure.m3 :=
  standardLeibnizValuation.{u, 0} FidelStructure.m3 top_mem_m3_negSet m3_negSet_top
/-- Definitional characterization of `m3StandardValuation`. -/
theorem m3StandardValuation_def : m3StandardValuation.{u} =
    standardLeibnizValuation.{u, 0} FidelStructure.m3 top_mem_m3_negSet m3_negSet_top := by rfl
/-- Single-constituent name $v = \{\langle w, 1 \rangle\}$ assigning weight `2` to `w`. -/
def m3VName (w : BVSet.{u, 0} (Fin 3)) : BVSet.{u, 0} (Fin 3) :=
  BVSet.mk PUnit.{u + 1} (fun _ ↦ w) (fun _ ↦ (2 : Fin 3))
/-- Definitional characterization of `m3VName`. -/
theorem m3VName_def (w : BVSet.{u, 0} (Fin 3)) :
    m3VName w = BVSet.mk PUnit.{u + 1} (fun _ ↦ w) (fun _ ↦ (2 : Fin 3)) := by rfl
/-- Single-constituent name $u = \{\langle w, \tfrac12 \rangle\}$ assigning weight `1` to `w`. -/
def m3UName (w : BVSet.{u, 0} (Fin 3)) : BVSet.{u, 0} (Fin 3) :=
  BVSet.mk PUnit.{u + 1} (fun _ ↦ w) (fun _ ↦ (1 : Fin 3))
/-- Definitional characterization of `m3UName`. -/
theorem m3UName_def (w : BVSet.{u, 0} (Fin 3)) :
    m3UName w = BVSet.mk PUnit.{u + 1} (fun _ ↦ w) (fun _ ↦ (1 : Fin 3)) := by rfl
/-- Unary membership formula $\psi(x) \equiv (w \in x)$ with parameter `w`. -/
def m3MemFormula (w : BVSet.{u, 0} (Fin 3)) : SetFormula (BVSet.{u, 0} (Fin 3)) 1 :=
  .mem (.param w) (.bvar 0)
/-- Definitional characterization of `m3MemFormula`. -/
theorem m3MemFormula_def (w : BVSet.{u, 0} (Fin 3)) :
    m3MemFormula w = .mem (.param w) (.bvar 0) := by rfl
/-- Instantiating `m3MemFormula w` at `z` yields `.mem (.param w) (.param z)`. -/
@[simp] theorem m3MemFormula_inst1 (w z : BVSet.{u, 0} (Fin 3)) :
    (m3MemFormula w).inst1 z = .mem (.param w) (.param z) := by rfl
/-- Heyting equality between `m3UName w` and `m3VName w` evaluates to `1` ($\tfrac12$). -/
@[simp] theorem hvEq_m3UName_m3VName (w : BVSet.{u, 0} (Fin 3)) :
    hvEq (m3UName w) (m3VName w) = 1 := by
  rw [m3UName_def, m3VName_def, BVSet.hvEq_mk, BVSet.hvEq_refl, iSup_const, iSup_const,
    iInf_const, iInf_const]; decide
/-- Symmetric Heyting equality between `m3VName w` and `m3UName w` evaluates to `1`. -/
@[simp] theorem hvEq_m3VName_m3UName (w : BVSet.{u, 0} (Fin 3)) :
    hvEq (m3VName w) (m3UName w) = 1 := by rw [BVSet.hvEq_symm, hvEq_m3UName_m3VName]
/-- Membership truth value `⟦w ∈ m3VName w⟧` equals `2` ($1$). -/
@[simp] theorem hvMem_w_m3VName (w : BVSet.{u, 0} (Fin 3)) : hvMem w (m3VName w) = 2 := by
  rw [m3VName_def, BVSet.hvMem_mk, BVSet.hvEq_refl, iSup_const]; decide
/-- Membership truth value `⟦w ∈ m3UName w⟧` equals `1` ($\tfrac12$). -/
@[simp] theorem hvMem_w_m3UName (w : BVSet.{u, 0} (Fin 3)) : hvMem w (m3UName w) = 1 := by
  rw [m3UName_def, BVSet.hvMem_mk, BVSet.hvEq_refl, iSup_const]; decide
/-- Evaluation of `ψ(v)` in `m3StandardValuation` equals `2` ($1$). -/
theorem m3StandardValuation_mem_m3VName (w : BVSet.{u, 0} (Fin 3)) :
    m3StandardValuation.{u} ((m3MemFormula w).inst1 (m3VName w)) = 2 := by simp
/-- Evaluation of `ψ(u)` in `m3StandardValuation` equals `1` ($\tfrac12$). -/
theorem m3StandardValuation_mem_m3UName (w : BVSet.{u, 0} (Fin 3)) :
    m3StandardValuation.{u} ((m3MemFormula w).inst1 (m3UName w)) = 1 := by simp
/-- Evaluation of `¬ψ(v)` in `m3StandardValuation` equals `2` ($1$). -/
theorem m3StandardValuation_neg_mem_m3VName (w : BVSet.{u, 0} (Fin 3)) :
    m3StandardValuation.{u} (.neg ((m3MemFormula w).inst1 (m3VName w))) = 2 := by
  rw [m3StandardValuation_def, m3MemFormula_inst1]
  exact standardLeibnizValuation_neg_of_ne_neg _ _ _ fun _ h ↦ by cases h
/-- Evaluation of `¬ψ(u)` in `m3StandardValuation` equals `2` ($1$). -/
theorem m3StandardValuation_neg_mem_m3UName (w : BVSet.{u, 0} (Fin 3)) :
    m3StandardValuation.{u} (.neg ((m3MemFormula w).inst1 (m3UName w))) = 2 := by
  rw [m3StandardValuation_def, m3MemFormula_inst1]
  exact standardLeibnizValuation_neg_of_ne_neg _ _ _ fun _ h ↦ by cases h
/-- Single and double negation values of `ψ` on `m3UName w` and `m3VName w` together with Leibniz
validity of `m3StandardValuation`. -/
theorem m3StandardValuation_example (w : BVSet.{u, 0} (Fin 3)) :
    m3StandardValuation.{u} (.neg ((m3MemFormula w).inst1 (m3VName w))) = 2 ∧
      m3StandardValuation.{u} (.neg ((m3MemFormula w).inst1 (m3UName w))) = 2 ∧
      m3StandardValuation.{u} (.neg (.neg ((m3MemFormula w).inst1 (m3UName w)))) =
        m3StandardValuation.{u} ((m3MemFormula w).inst1 (m3UName w)) ∧
      m3StandardValuation.{u} (.neg (.neg ((m3MemFormula w).inst1 (m3VName w)))) =
        m3StandardValuation.{u} ((m3MemFormula w).inst1 (m3VName w)) ∧
      (m3StandardValuation.{u}).IsLeibniz := by
  refine ⟨m3StandardValuation_neg_mem_m3VName w, m3StandardValuation_neg_mem_m3UName w,
    ?_, ?_, ?_⟩
  · rw [m3StandardValuation_def, standardLeibnizValuation_neg_neg]
  · rw [m3StandardValuation_def, standardLeibnizValuation_neg_neg]
  · rw [m3StandardValuation_def, standardLeibnizValuation_def]
    exact standard_isLeibniz _ _ _
/-- Algebraic verification that the pair `(2, 1)` (`(1, 1/2)`) respects `FidelStructure.m3.negSet`
and satisfies Leibniz congruence in both directions against `hvEq (m3UName w) (m3VName w) = 1`. -/
theorem m3_half_top_pair_leibniz (w : BVSet.{u, 0} (Fin 3)) :
    (1 : Fin 3) ∈ FidelStructure.m3.negSet 2 ∧ (2 : Fin 3) ∈ FidelStructure.m3.negSet 1 ∧
      hvEq (m3UName w) (m3VName w) ⊓ 2 ≤ 1 ∧ hvEq (m3VName w) (m3UName w) ⊓ 1 ≤ 2 ∧
      hvEq (m3UName w) (m3VName w) ≤ (2 : Fin 3) ⇨ 1 ∧
      hvEq (m3VName w) (m3UName w) ≤ (1 : Fin 3) ⇨ 2 := by
  simp only [FidelStructure.m3_negSet_two, FidelStructure.m3_negSet_one, Set.mem_univ,
    Set.mem_singleton_iff, hvEq_m3UName_m3VName, hvEq_m3VName_m3UName, true_and]; decide

private def m3HalfTopNeg : Fin 3 → Fin 3 | 0 => 2 | 1 => 2 | 2 => 1
private lemma m3HalfTopNeg_mem_negSet (a : Fin 3) :
    m3HalfTopNeg a ∈ FidelStructure.m3.negSet a := by
  rcases a with ⟨_ | _ | _ | k, hk⟩
  · simp [m3HalfTopNeg, FidelStructure.m3_negSet_zero]
  · simp [m3HalfTopNeg, FidelStructure.m3_negSet_one]
  · simp [m3HalfTopNeg, FidelStructure.m3_negSet_two]
  · omega
private lemma self_mem_negSet_m3HalfTopNeg (a : Fin 3) :
    a ∈ FidelStructure.m3.negSet (m3HalfTopNeg a) := by
  rcases a with ⟨_ | _ | _ | k, hk⟩
  · simp [m3HalfTopNeg, FidelStructure.m3_negSet_two]
  · simp [m3HalfTopNeg, FidelStructure.m3_negSet_two]
  · simp [m3HalfTopNeg, FidelStructure.m3_negSet_one]
  · omega
private lemma m3HalfTopNeg_congr (e a b : Fin 3) (hab : e ⊓ a ≤ b) (hba : e ⊓ b ≤ a) :
    e ⊓ m3HalfTopNeg a ≤ m3HalfTopNeg b := by revert e a b hab hba; decide

private noncomputable def m3HalfTopEvalFun : SetFormula (BVSet.{u, 0} (Fin 3)) 0 → Fin 3
  | .eq t₁ t₂ => hvEq t₁.paramOfZero t₂.paramOfZero
  | .mem t₁ t₂ => hvMem t₁.paramOfZero t₂.paramOfZero
  | .and φ ψ => m3HalfTopEvalFun φ ⊓ m3HalfTopEvalFun ψ
  | .or φ ψ => m3HalfTopEvalFun φ ⊔ m3HalfTopEvalFun ψ
  | .imp φ ψ => m3HalfTopEvalFun φ ⇨ m3HalfTopEvalFun ψ
  | .ex φ => ⨆ x : BVSet.{u, 0} (Fin 3), m3HalfTopEvalFun (φ.inst1 x)
  | .all φ => ⨅ x : BVSet.{u, 0} (Fin 3), m3HalfTopEvalFun (φ.inst1 x)
  | .neg (.neg φ) => m3HalfTopEvalFun φ
  | .neg φ => m3HalfTopNeg (m3HalfTopEvalFun φ)
termination_by φ => φ.size

private lemma m3HalfTopEvalFun_neg_of_ne_neg {φ : SetFormula (BVSet.{u, 0} (Fin 3)) 0}
    (hne : ∀ ψ, φ ≠ .neg ψ) :
    m3HalfTopEvalFun (.neg φ) = m3HalfTopNeg (m3HalfTopEvalFun φ) := by
  cases φ with
  | neg ψ => exact absurd rfl (hne ψ)
  | eq _ _ | mem _ _ | and _ _ | or _ _ | imp _ _ | ex _ | all _ =>
    conv_lhs => rw [m3HalfTopEvalFun.eq_def]

private lemma m3HalfTopEvalFun_negPow {χ : SetFormula (BVSet.{u, 0} (Fin 3)) 0}
    (hne : ∀ ψ, χ ≠ .neg ψ) :
    ∀ k : ℕ, m3HalfTopEvalFun (SetFormula.negPow k χ) =
      if k % 2 = 0 then m3HalfTopEvalFun χ else m3HalfTopNeg (m3HalfTopEvalFun χ)
  | 0 => by simp
  | 1 => by simp [m3HalfTopEvalFun_neg_of_ne_neg hne]
  | k + 2 => by
    have ih := m3HalfTopEvalFun_negPow hne k
    change m3HalfTopEvalFun (.neg (.neg (SetFormula.negPow k χ))) = _
    rw [m3HalfTopEvalFun]; simpa using ih

/-- Non-standard Leibniz Fidel set valuation into `FidelStructure.m3` sending single negations of
true (`2`) unnegated sentences to `1` ($\tfrac12$) and of `{0, 1}` unnegated sentences to `2`. -/
noncomputable def m3HalfTopValuation : FidelSetValuation.{u, 0} FidelStructure.m3 where
  toFun := m3HalfTopEvalFun
  map_eq' _ _ := by rw [m3HalfTopEvalFun]
  map_mem' _ _ := by rw [m3HalfTopEvalFun]
  map_and' _ _ := by rw [m3HalfTopEvalFun]
  map_or' _ _ := by rw [m3HalfTopEvalFun]
  map_imp' _ _ := by rw [m3HalfTopEvalFun]
  map_ex' _ := by rw [m3HalfTopEvalFun]
  map_all' _ := by rw [m3HalfTopEvalFun]
  map_neg_mem' φ := by
    have hne : ∀ ψ, φ.unneg ≠ .neg ψ := SetFormula.unneg_ne_neg φ
    have hde : φ = SetFormula.negPow φ.negCount φ.unneg := (SetFormula.negPow_unneg φ).symm
    have h1 := m3HalfTopEvalFun_negPow hne φ.negCount
    have h2 := m3HalfTopEvalFun_negPow hne (φ.negCount + 1)
    rw [← hde] at h1
    change m3HalfTopEvalFun (.neg (SetFormula.negPow φ.negCount φ.unneg)) = _ at h2
    rw [← hde] at h2; rw [h1, h2]
    by_cases hk : φ.negCount % 2 = 0
    · have hk1 : (φ.negCount + 1) % 2 ≠ 0 := by omega
      simp only [hk, hk1, ↓reduceIte]; exact m3HalfTopNeg_mem_negSet _
    · have hk1 : (φ.negCount + 1) % 2 = 0 := by omega
      simp only [hk, hk1, ↓reduceIte]; exact self_mem_negSet_m3HalfTopNeg _
  map_neg_neg_le' φ := by
    change m3HalfTopEvalFun (.neg (.neg φ)) ≤ m3HalfTopEvalFun φ; rw [m3HalfTopEvalFun]
/-- Double negation contracts identically under `m3HalfTopValuation`. -/
@[simp] theorem m3HalfTopValuation_neg_neg (φ : SetFormula (BVSet.{u, 0} (Fin 3)) 0) :
    m3HalfTopValuation.{u} (.neg (.neg φ)) = m3HalfTopValuation.{u} φ := by
  change m3HalfTopEvalFun (.neg (.neg φ)) = m3HalfTopEvalFun φ; rw [m3HalfTopEvalFun]
/-- Single negation of a non-negated sentence under `m3HalfTopValuation` maps `2 ↦ 1` else `2`. -/
theorem m3HalfTopValuation_neg_of_ne_neg {φ : SetFormula (BVSet.{u, 0} (Fin 3)) 0}
    (hne : ∀ ψ, φ ≠ .neg ψ) :
    m3HalfTopValuation.{u} (.neg φ) = if m3HalfTopValuation.{u} φ = 2 then 1 else 2 := by
  change m3HalfTopEvalFun (.neg φ) = if m3HalfTopEvalFun φ = 2 then 1 else 2
  rw [m3HalfTopEvalFun_neg_of_ne_neg hne]; generalize m3HalfTopEvalFun φ = a; revert a; decide

private lemma iInf_hvEq_cases_local {A : Type v} [Order.Frame A] {n : ℕ} (x : BVSet.{u, v} A)
    (ρ₁ ρ₂ : Fin n → BVSet.{u, v} A) :
    (⨅ j : Fin (n + 1), hvEq (Fin.cases x ρ₁ j) (Fin.cases x ρ₂ j)) =
      ⨅ i : Fin n, hvEq (ρ₁ i) (ρ₂ i) :=
  le_antisymm (le_iInf fun i ↦ iInf_le _ i.succ)
    (le_iInf fun j ↦ Fin.cases (by simp) (fun i ↦ iInf_le _ i) j)
private lemma close_ne_neg_local {P : Type*} {n : ℕ} (ρ : Fin n → P) {ψ : SetFormula P n}
    (hψ : ∀ θ, ψ ≠ .neg θ) (θ : SetFormula P 0) : ψ.close ρ ≠ .neg θ := by
  intro h; cases ψ with
  | neg χ => exact absurd rfl (hψ χ)
  | _ => rw [SetFormula.close_def] at h; cases h

/-- `m3HalfTopValuation` satisfies Leibniz's law for all set formulas. -/
theorem m3HalfTopValuation_isLeibniz : (m3HalfTopValuation.{u}).IsLeibniz := by
  have hmain : ∀ (m : ℕ) {n : ℕ} (φ : SetFormula (BVSet.{u, 0} (Fin 3)) n), φ.size ≤ m →
      ∀ (ρ₁ ρ₂ : Fin n → BVSet.{u, 0} (Fin 3)),
        (⨅ i : Fin n, hvEq (ρ₁ i) (ρ₂ i)) ⊓ m3HalfTopValuation.{u} (φ.close ρ₁) ≤
          m3HalfTopValuation.{u} (φ.close ρ₂) := by
    intro m; induction m with
    | zero => intro n φ hm _ _; exact absurd (hm.trans_lt (SetFormula.size_pos φ)).ne (by omega)
    | succ m ih =>
      intro n φ hm ρ₁ ρ₂
      have term_eq (t : SetTerm (BVSet.{u, 0} (Fin 3)) n) :
          (⨅ i, hvEq (ρ₁ i) (ρ₂ i)) ≤ hvEq (t.eval ρ₁ id) (t.eval ρ₂ id) := by
        cases t with | bvar i => exact iInf_le _ i | param _ => simp
      have hsym : (⨅ i, hvEq (ρ₁ i) (ρ₂ i)) = ⨅ i, hvEq (ρ₂ i) (ρ₁ i) :=
        iInf_congr fun i ↦ BVSet.hvEq_symm _ _
      cases φ with
      | eq t₁ t₂ =>
        simp only [SetFormula.close_eq, FidelSetValuation.map_eq, SetTerm.paramOfZero_param]
        have h1 : (⨅ i, hvEq (ρ₁ i) (ρ₂ i)) ⊓ hvEq (t₁.eval ρ₁ id) (t₂.eval ρ₁ id) ≤
            hvEq (t₁.eval ρ₂ id) (t₂.eval ρ₁ id) :=
          (inf_le_inf_right _ (by rw [BVSet.hvEq_symm]; exact term_eq t₁)).trans
            (BVSet.hvEq_trans _ _ _)
        exact (le_inf h1 (inf_le_left.trans (term_eq t₂))).trans (BVSet.hvEq_trans _ _ _)
      | mem t₁ t₂ =>
        simp only [SetFormula.close_mem, FidelSetValuation.map_mem, SetTerm.paramOfZero_param]
        exact (le_inf (inf_le_left.trans (term_eq t₂))
          ((inf_le_inf_right _ (term_eq t₁)).trans (BVSet.hvMem_congr_left _ _ _))).trans
          (BVSet.hvMem_congr_right _ _ _)
      | and ψ₁ ψ₂ =>
        change ψ₁.size + ψ₂.size + 1 ≤ m + 1 at hm
        simp only [SetFormula.close_and, FidelSetValuation.map_and]
        exact le_inf ((inf_le_inf_left _ inf_le_left).trans (ih ψ₁ (by omega) ρ₁ ρ₂))
          ((inf_le_inf_left _ inf_le_right).trans (ih ψ₂ (by omega) ρ₁ ρ₂))
      | or ψ₁ ψ₂ =>
        change ψ₁.size + ψ₂.size + 1 ≤ m + 1 at hm
        simp only [SetFormula.close_or, FidelSetValuation.map_or, inf_sup_left]
        exact sup_le ((ih ψ₁ (by omega) ρ₁ ρ₂).trans le_sup_left)
          ((ih ψ₂ (by omega) ρ₁ ρ₂).trans le_sup_right)
      | imp ψ₁ ψ₂ =>
        change ψ₁.size + ψ₂.size + 1 ≤ m + 1 at hm
        have ih₁ := ih ψ₁ (by omega) ρ₂ ρ₁; rw [← hsym] at ih₁
        simp only [SetFormula.close_imp, FidelSetValuation.map_imp]
        refine le_himp_iff.2 ((le_inf (inf_le_left.trans inf_le_left) ?_).trans
          (ih ψ₂ (by omega) ρ₁ ρ₂))
        exact (le_inf (inf_le_left.trans inf_le_right)
          ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans ih₁)).trans himp_inf_le
      | neg ψ =>
        change ψ.size + 1 ≤ m + 1 at hm
        by_cases hnn : ∃ θ, ψ = .neg θ
        · rcases hnn with ⟨χ, rfl⟩; change χ.size + 1 + 1 ≤ m + 1 at hm
          simp only [SetFormula.close_neg, m3HalfTopValuation_neg_neg]
          exact ih χ (by omega) ρ₁ ρ₂
        · push Not at hnn
          have ih₁ := ih ψ (by omega) ρ₁ ρ₂
          have ih₂ := ih ψ (by omega) ρ₂ ρ₁; rw [← hsym] at ih₂
          rw [SetFormula.close_neg, SetFormula.close_neg]
          change _ ⊓ m3HalfTopEvalFun (.neg (ψ.close ρ₁)) ≤ m3HalfTopEvalFun (.neg (ψ.close ρ₂))
          rw [m3HalfTopEvalFun_neg_of_ne_neg (close_ne_neg_local ρ₁ hnn),
            m3HalfTopEvalFun_neg_of_ne_neg (close_ne_neg_local ρ₂ hnn)]
          exact m3HalfTopNeg_congr _ _ _ ih₁ ih₂
      | ex ψ =>
        change ψ.size + 1 ≤ m + 1 at hm
        rw [FidelSetValuation.eval_close_ex, FidelSetValuation.eval_close_ex, inf_iSup_eq]
        refine iSup_le fun x ↦ ?_
        have ihψ := ih ψ (by omega) (Fin.cases x ρ₁) (Fin.cases x ρ₂)
        rw [iInf_hvEq_cases_local] at ihψ
        exact ihψ.trans (le_iSup (fun y ↦ m3HalfTopValuation.{u} (ψ.close (Fin.cases y ρ₂))) x)
      | all ψ =>
        change ψ.size + 1 ≤ m + 1 at hm
        rw [FidelSetValuation.eval_close_all, FidelSetValuation.eval_close_all]
        refine le_iInf fun x ↦ ?_
        have ihψ := ih ψ (by omega) (Fin.cases x ρ₁) (Fin.cases x ρ₂)
        rw [iInf_hvEq_cases_local] at ihψ
        exact (inf_le_inf_left _ (iInf_le _ x)).trans ihψ
  rw [FidelSetValuation.isLeibniz_iff]; intro φ x y
  have h := hmain φ.size φ le_rfl ![x] ![y]
  have h0 : (⨅ i : Fin 1, hvEq (![x] i) (![y] i)) = hvEq x y :=
    le_antisymm (iInf_le _ 0) (le_iInf fun i ↦ by rw [Fin.eq_zero i]; exact le_rfl)
  have hc (z : BVSet.{u, 0} (Fin 3)) : φ.close ![z] = φ.inst1 z := by
    rw [SetFormula.close_def, SetFormula.inst1_def, SetFormula.inst_def]
    congr 1; funext i; rw [Fin.eq_zero i]; rfl
  rwa [h0, hc x, hc y] at h
/-- `m3HalfTopValuation` assigns the alternative truth value `1` ($\tfrac12$) to `¬ψ(v)`. -/
theorem m3HalfTopValuation_neg_mem_m3VName (w : BVSet.{u, 0} (Fin 3)) :
    m3HalfTopValuation.{u} (.neg ((m3MemFormula w).inst1 (m3VName w))) = 1 := by
  rw [m3MemFormula_inst1, m3HalfTopValuation_neg_of_ne_neg (fun _ h ↦ by cases h)]; simp
/-- `m3HalfTopValuation` assigns `2` ($1$) to `¬ψ(u)`. -/
theorem m3HalfTopValuation_neg_mem_m3UName (w : BVSet.{u, 0} (Fin 3)) :
    m3HalfTopValuation.{u} (.neg ((m3MemFormula w).inst1 (m3UName w))) = 2 := by
  rw [m3MemFormula_inst1, m3HalfTopValuation_neg_of_ne_neg (fun _ h ↦ by cases h)]; simp
/-- `m3HalfTopValuation` is strictly distinct from `m3StandardValuation`. -/
theorem m3HalfTopValuation_ne_m3StandardValuation :
    m3HalfTopValuation.{u} ≠ m3StandardValuation.{u} := by
  intro hEq
  have h1 := m3HalfTopValuation_neg_mem_m3VName (BVSet.empty : BVSet.{u, 0} (Fin 3))
  rw [hEq, m3StandardValuation_neg_mem_m3VName] at h1; exact absurd h1 (by decide)

/-! ### Paraconsistency and $C_{\omega, 3}$ Validity of $\mathbf{V}^{\mathcal{M}_3}$ -/

/-- The closed sentence `∃ x (x ∈ x)` evaluates to `⊥` in every Fidel set valuation. -/
@[simp] theorem eval_ex_mem_self_eq_bot {A : Type v} [Order.Frame A] {S : FidelStructure A}
    (v : FidelSetValuation.{u, v} S) :
    v (.ex (.mem (.bvar 0) (.bvar 0))) = ⊥ := by
  rw [FidelSetValuation.map_ex]; refine le_bot_iff.mp (iSup_le fun x ↦ ?_)
  change v (.mem (.param x) (.param x)) ≤ ⊥
  rw [FidelSetValuation.map_mem, SetTerm.paramOfZero_param, BVSet.hvMem_self_eq_bot]
/-- Dialetheic paraconsistency of `m3StandardValuation`: explicit sentences `φ` (`∅ ≈ ∅`) and `χ`
(`∃ x, x ∈ x`) satisfy `v ⊨ φ`, `v ⊨ ¬φ`, `v ⊭ χ`, and `v ⊭ (φ ∧ ¬φ) → χ`. -/
theorem m3StandardValuation_dialetheia_paraconsistent :
    let φ : SetFormula (BVSet.{u, 0} (Fin 3)) 0 := .eq (.param BVSet.empty) (.param BVSet.empty)
    let χ : SetFormula (BVSet.{u, 0} (Fin 3)) 0 := .ex (.mem (.bvar 0) (.bvar 0))
    m3StandardValuation.{u}.Models φ ∧ m3StandardValuation.{u}.Models (.neg φ) ∧
      ¬ m3StandardValuation.{u}.Models χ ∧
      ¬ m3StandardValuation.{u}.Models (.imp (.and φ (.neg φ)) χ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [FidelSetValuation.models_iff, FidelSetValuation.map_eq, SetTerm.paramOfZero_param,
      BVSet.hvEq_refl]
  · rw [FidelSetValuation.models_iff, m3StandardValuation_def]
    exact standardLeibnizValuation_neg_of_ne_neg _ _ _ fun _ h ↦ by cases h
  · rw [FidelSetValuation.models_iff, eval_ex_mem_self_eq_bot]; decide
  · rw [FidelSetValuation.models_iff, FidelSetValuation.map_imp, FidelSetValuation.map_and,
      FidelSetValuation.map_eq, SetTerm.paramOfZero_param, BVSet.hvEq_refl,
      eval_ex_mem_self_eq_bot, m3StandardValuation_def,
      standardLeibnizValuation_neg_of_ne_neg _ _ _ (fun _ h ↦ by cases h)]; decide
/-- Intermediate-value non-explosion in `m3StandardValuation`: at `φ₁ = (w ∈ u_w)` (`= 1`) and
`χ = ∃ x (x ∈ x)` (`= 0`), `¬φ₁ ∧ φ₁` evaluates to `1` and `(¬φ₁ ∧ φ₁) → χ` evaluates to `0`. -/
theorem m3StandardValuation_half_explosion_failure (w : BVSet.{u, 0} (Fin 3)) :
    let φ₁ := (m3MemFormula w).inst1 (m3UName w)
    let χ : SetFormula (BVSet.{u, 0} (Fin 3)) 0 := .ex (.mem (.bvar 0) (.bvar 0))
    m3StandardValuation.{u} (.and (.neg φ₁) φ₁) = 1 ∧
      m3StandardValuation.{u} (.imp (.and (.neg φ₁) φ₁) χ) = 0 ∧
      ¬ m3StandardValuation.{u}.Models (.imp (.and (.neg φ₁) φ₁) χ) := by
  simp only [FidelSetValuation.models_iff, FidelSetValuation.map_imp, FidelSetValuation.map_and,
    m3StandardValuation_neg_mem_m3UName, m3StandardValuation_mem_m3UName,
    eval_ex_mem_self_eq_bot]; decide
/-- Lift a propositional $C_\omega$-formula along a set-sentence assignment `σ`. -/
def liftSetFormula {P Q : Type*} (σ : P → SetFormula Q 0) : ComegaFormula P → SetFormula Q 0
  | .var p => σ p
  | .and φ ψ => .and (liftSetFormula σ φ) (liftSetFormula σ ψ)
  | .or φ ψ => .or (liftSetFormula σ φ) (liftSetFormula σ ψ)
  | .imp φ ψ => .imp (liftSetFormula σ φ) (liftSetFormula σ ψ)
  | .neg φ => .neg (liftSetFormula σ φ)
/-- `liftSetFormula` agrees with `σ` on propositional variables. -/
@[simp] theorem liftSetFormula_var {P Q : Type*} (σ : P → SetFormula Q 0) (p : P) :
    liftSetFormula σ (.var p) = σ p := by rfl
/-- Propositional `FidelValuation` induced by pulling a `FidelSetValuation` back along `σ`. -/
def propLiftValuation {P : Type*} {A : Type v} [Order.Frame A] {S : FidelStructure A}
    (v : FidelSetValuation.{u, v} S) (σ : P → SetFormula (BVSet.{u, v} A) 0) :
    FidelValuation P S where
  toFun φ := v (liftSetFormula σ φ)
  map_and' φ ψ := v.map_and (liftSetFormula σ φ) (liftSetFormula σ ψ)
  map_or' φ ψ := v.map_or (liftSetFormula σ φ) (liftSetFormula σ ψ)
  map_imp' φ ψ := v.map_imp (liftSetFormula σ φ) (liftSetFormula σ ψ)
  map_neg_mem' φ := v.map_neg_mem (liftSetFormula σ φ)
  map_neg_neg_le' φ := v.map_neg_neg_le (liftSetFormula σ φ)
/-- Evaluation of `propLiftValuation v σ` reduces to `v (liftSetFormula σ φ)`. -/
@[simp] theorem propLiftValuation_apply {P : Type*} {A : Type v} [Order.Frame A]
    {S : FidelStructure A} (v : FidelSetValuation.{u, v} S)
    (σ : P → SetFormula (BVSet.{u, v} A) 0) (φ : ComegaFormula P) :
    propLiftValuation v σ φ = v (liftSetFormula σ φ) := by rfl
/-- Every theorem of $C_{\omega, 3}$ holds in `m3StandardValuation` under any assignment `σ`. -/
theorem m3StandardValuation_models_comegaThree {P : Type*}
    (σ : P → SetFormula (BVSet.{u, 0} (Fin 3)) 0) {φ : ComegaFormula P}
    (hφ : ComegaNProvable 3 ∅ φ) :
    m3StandardValuation.{u}.Models (liftSetFormula σ φ) := by
  rw [FidelSetValuation.models_iff, ← propLiftValuation_apply]
  exact hφ.eval_eq_top (GeneralizedHeytingAlgebra.isChainBounded_fin_of_lt (by omega))
    (propLiftValuation m3StandardValuation.{u} σ).modelsTheory_empty
/-- Every theorem of $C_{\omega, \infty}$ holds in `m3StandardValuation` under any `σ`. -/
theorem m3StandardValuation_models_comegaInfty {P : Type*}
    (σ : P → SetFormula (BVSet.{u, 0} (Fin 3)) 0) {φ : ComegaFormula P}
    (hφ : ComegaInftyProvable ∅ φ) :
    m3StandardValuation.{u}.Models (liftSetFormula σ φ) := by
  rw [FidelSetValuation.models_iff, ← propLiftValuation_apply]
  exact hφ.eval_eq_top ((GeneralizedHeytingAlgebra.isPrelinear_iff (Fin 3)).mpr (by decide))
    (propLiftValuation m3StandardValuation.{u} σ).modelsTheory_empty
/-- `Fin 3` fails `2`-chain boundedness and `m3StandardValuation` refutes the `(G_2)` Gödel schema
instance at values `2 > 1 > 0`. -/
theorem m3StandardValuation_not_models_godel_two :
    ¬ GeneralizedHeytingAlgebra.IsChainBounded (Fin 3) 2 ∧
      ∃ (σ : Fin 3 → SetFormula (BVSet.{u, 0} (Fin 3)) 0),
        m3StandardValuation.{u}
          (liftSetFormula σ (ComegaFormula.godelSchema (m := 1) ComegaFormula.var)) = 1 ∧
        ¬ m3StandardValuation.{u}.Models
          (liftSetFormula σ (ComegaFormula.godelSchema (m := 1) ComegaFormula.var)) := by
  refine ⟨GeneralizedHeytingAlgebra.not_isChainBounded_fin_three_two, ?_⟩
  let w : BVSet.{u, 0} (Fin 3) := BVSet.empty
  let σ : Fin 3 → SetFormula (BVSet.{u, 0} (Fin 3)) 0 := fun i ↦
    if i = 0 then .eq (.param w) (.param w)
    else if i = 1 then (m3MemFormula w).inst1 (m3UName w)
    else .ex (.mem (.bvar 0) (.bvar 0))
  have hval : m3StandardValuation.{u}
      (liftSetFormula σ (ComegaFormula.godelSchema (m := 1) ComegaFormula.var)) = 1 := by
    have hc1 : (1 : Fin 2).castSucc = 1 := rfl
    have hs1 : (1 : Fin 2).succ = 2 := rfl
    rw [← propLiftValuation_apply, FidelValuation.map_godelSchema]
    simp only [GeneralizedHeytingAlgebra.supFin_succ, GeneralizedHeytingAlgebra.supFin_zero,
      propLiftValuation_apply, liftSetFormula_var, Fin.castSucc_zero, Fin.succ_zero_eq_one,
      hc1, hs1, σ, Fin.isValue, ↓reduceIte, (by decide : (1 : Fin 3) ≠ 0),
      (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1),
      FidelSetValuation.map_eq, SetTerm.paramOfZero_param, BVSet.hvEq_refl,
      m3StandardValuation_mem_m3UName, eval_ex_mem_self_eq_bot]
    decide
  exact ⟨σ, hval, by rw [FidelSetValuation.models_iff, hval]; decide⟩

/-! ### Leibniz's Law for Standard Leibniz Models -/

private lemma saturatedStandardValuation_isLeibniz (A : Type v) [Order.Frame A] :
    (saturatedStandardValuation.{u, v} A).IsLeibniz := by
  rw [saturatedStandardValuation_def, standardLeibnizValuation_def]
  exact standard_isLeibniz _ _ _

/-- Every Fidel set valuation satisfies Leibniz's law on negation-free formulas without assuming
`v.IsLeibniz`. -/
theorem leibniz_of_isNegFree {A : Type v} [Order.Frame A] {S : FidelStructure A}
    (v : FidelSetValuation.{u, v} S) {φ : SetFormula (BVSet.{u, v} A) 1} (hφ : φ.IsNegFree)
    (x y : BVSet.{u, v} A) :
    hvEq x y ⊓ v (φ.inst1 x) ≤ v (φ.inst1 y) := by
  let v₀ := saturatedStandardValuation.{u, v} A
  rw [FidelSetValuation.eval_eq_of_isNegFree v v₀ ((SetFormula.isNegFree_inst1 x).2 hφ),
    FidelSetValuation.eval_eq_of_isNegFree v v₀ ((SetFormula.isNegFree_inst1 y).2 hφ)]
  exact saturatedStandardValuation_isLeibniz A φ x y

/-- Negation-free base case of Leibniz's law in implicational form over any Fidel valuation. -/
theorem leibniz_himp_of_isNegFree {A : Type v} [Order.Frame A] {S : FidelStructure A}
    (v : FidelSetValuation.{u, v} S) {φ : SetFormula (BVSet.{u, v} A) 1} (hφ : φ.IsNegFree)
    (u w : BVSet.{u, v} A) :
    hvEq u w ≤ v (.imp (φ.inst1 u) (φ.inst1 w)) := by
  rw [FidelSetValuation.map_imp, le_himp_iff]; exact leibniz_of_isNegFree v hφ u w
/-- Every standard Leibniz model over a complete Fidel structure with `∀ x, ⊤ ∈ S.negSet x` and
`S.negSet ⊤ = Set.univ` verifies Leibniz's law. -/
theorem theorem_LL {A : Type v} [Order.Frame A] (S : FidelStructure A)
    (htop : ∀ x : A, ⊤ ∈ S.negSet x) (huniv : S.negSet ⊤ = Set.univ) :
    (standardLeibnizValuation.{u, v} S htop huniv).IsLeibniz := by
  rw [standardLeibnizValuation_def]; exact standard_isLeibniz S htop huniv
/-- Implicational form `⟦u ≈ w⟧ ≤ ⟦φ(u) → φ(w)⟧` of Leibniz's law in standard Leibniz models. -/
theorem theorem_LL_himp {A : Type v} [Order.Frame A] (S : FidelStructure A)
    (htop : ∀ x : A, ⊤ ∈ S.negSet x) (huniv : S.negSet ⊤ = Set.univ)
    (φ : SetFormula (BVSet.{u, v} A) 1) (u w : BVSet.{u, v} A) :
    hvEq u w ≤ standardLeibnizValuation.{u, v} S htop huniv (.imp (φ.inst1 u) (φ.inst1 w)) := by
  rw [FidelSetValuation.map_imp]; exact (theorem_LL S htop huniv).le_himp φ u w
/-- Every standard Leibniz model over a complete saturated $C_\omega$-structure verifies Leibniz's
law in both predicate and implicational forms. -/
theorem theorem_LL_saturated (A : Type v) [Order.Frame A] :
    (saturatedStandardValuation.{u, v} A).IsLeibniz ∧
      ∀ (φ : SetFormula (BVSet.{u, v} A) 1) (u w : BVSet.{u, v} A),
        hvEq u w ≤ saturatedStandardValuation.{u, v} A (.imp (φ.inst1 u) (φ.inst1 w)) := by
  rw [saturatedStandardValuation_def]; exact ⟨theorem_LL _ _ _, theorem_LL_himp _ _ _⟩

/-! ### Paraconsistent Consequences in Standard and Non-Standard Models -/

/-- In every standard Leibniz model, `¬∃ x (x ∈ x)` holds (`= ⊤`). -/
theorem standardLeibnizValuation_models_neg_ex_mem_self {A : Type v} [Order.Frame A]
    (S : FidelStructure A) (htop : ∀ x : A, ⊤ ∈ S.negSet x) (huniv : S.negSet ⊤ = Set.univ) :
    (standardLeibnizValuation.{u, v} S htop huniv).Models
      (.neg (.ex (.mem (.bvar 0) (.bvar 0)))) :=
  standardLeibnizValuation_neg_of_ne_neg S htop huniv fun _ h ↦ by cases h
/-- In every standard Leibniz model, `¬∃ x ∃ y ¬(x ≈ y)` holds (`= ⊤`). -/
theorem standardLeibnizValuation_models_neg_ex_ex_neg_eq {A : Type v} [Order.Frame A]
    (S : FidelStructure A) (htop : ∀ x : A, ⊤ ∈ S.negSet x) (huniv : S.negSet ⊤ = Set.univ) :
    (standardLeibnizValuation.{u, v} S htop huniv).Models
      (.neg (.ex (.ex (.neg (.eq (.bvar 1) (.bvar 0)))))) :=
  standardLeibnizValuation_neg_of_ne_neg S htop huniv fun _ h ↦ by cases h
/-- In every standard Leibniz model, `∃ x ∃ y ¬(x ≈ y)` also holds simultaneously (`= ⊤`). -/
theorem standardLeibnizValuation_models_ex_ex_neg_eq {A : Type v} [Order.Frame A]
    (S : FidelStructure A) (htop : ∀ x : A, ⊤ ∈ S.negSet x) (huniv : S.negSet ⊤ = Set.univ) :
    (standardLeibnizValuation.{u, v} S htop huniv).Models
      (.ex (.ex (.neg (.eq (.bvar 1) (.bvar 0))))) := by
  rw [FidelSetValuation.models_iff, FidelSetValuation.map_ex, eq_top_iff]
  refine le_iSup_of_le BVSet.empty ?_
  change ⊤ ≤ standardLeibnizValuation.{u, v} S htop huniv
    (.ex (.neg (.eq (.param BVSet.empty) (.bvar 0))))
  rw [FidelSetValuation.map_ex]; refine le_iSup_of_le BVSet.empty ?_
  change ⊤ ≤ standardLeibnizValuation.{u, v} S htop huniv
    (.neg (.eq (.param BVSet.empty) (.param BVSet.empty)))
  rw [standardLeibnizValuation_neg_of_ne_neg S htop huniv fun _ h ↦ by cases h]
/-- In `m3StandardValuation`, `¬∃ x (x ∈ x)` and `¬∃ x ∃ y ¬(x ≈ y)` both hold, `∃ x ∃ y ¬(x ≈ y)`
holds simultaneously, and `∃ x (x ∈ x)` does not hold. -/
theorem m3StandardValuation_remark_sentences :
    m3StandardValuation.{u}.Models (.neg (.ex (.mem (.bvar 0) (.bvar 0)))) ∧
      ¬ m3StandardValuation.{u}.Models (.ex (.mem (.bvar 0) (.bvar 0))) ∧
      m3StandardValuation.{u}.Models (.neg (.ex (.ex (.neg (.eq (.bvar 1) (.bvar 0)))))) ∧
      m3StandardValuation.{u}.Models (.ex (.ex (.neg (.eq (.bvar 1) (.bvar 0))))) := by
  rw [m3StandardValuation_def]
  refine ⟨standardLeibnizValuation_models_neg_ex_mem_self _ _ _, ?_,
    standardLeibnizValuation_models_neg_ex_ex_neg_eq _ _ _,
    standardLeibnizValuation_models_ex_ex_neg_eq _ _ _⟩
  rw [FidelSetValuation.models_iff, eval_ex_mem_self_eq_bot]; decide

private lemma hvEq_empty_singleton_empty {A : Type v} [Order.Frame A] :
    hvEq (BVSet.empty : BVSet.{u, v} A) (BVSet.singleton BVSet.empty) = ⊥ := by
  refine le_bot_iff.mp ((le_of_eq (BVSet.hvEq_eq_iInf_himp _ _)).trans ?_)
  exact (iInf_le _ BVSet.empty).trans (by simp [BVSet.hvMem_singleton])

/-- The non-standard Leibniz valuation `m3HalfTopValuation` on `FidelStructure.m3` validates
`¬∃ x (x ∈ x)` and `∃ x ∃ y ¬(x ≈ y)` (`= 2`), while assigning `1 ≠ 2` to `¬∃ x ∃ y ¬(x ≈ y)`. -/
theorem m3HalfTopValuation_remark_important :
    m3HalfTopValuation.{u} ≠ m3StandardValuation.{u} ∧
      (m3HalfTopValuation.{u}).IsLeibniz ∧
      m3HalfTopValuation.{u}.Models (.neg (.ex (.mem (.bvar 0) (.bvar 0)))) ∧
      m3HalfTopValuation.{u}.Models (.ex (.ex (.neg (.eq (.bvar 1) (.bvar 0))))) ∧
      m3HalfTopValuation.{u} (.neg (.ex (.ex (.neg (.eq (.bvar 1) (.bvar 0)))))) = 1 ∧
      ¬ m3HalfTopValuation.{u}.Models (.neg (.ex (.ex (.neg (.eq (.bvar 1) (.bvar 0)))))) := by
  have hex : m3HalfTopValuation.{u} (.ex (.ex (.neg (.eq (.bvar 1) (.bvar 0))))) = 2 := by
    rw [FidelSetValuation.map_ex]; refine top_unique (le_iSup_of_le BVSet.empty ?_)
    change (2 : Fin 3) ≤ m3HalfTopValuation.{u} (.ex (.neg (.eq (.param BVSet.empty) (.bvar 0))))
    rw [FidelSetValuation.map_ex]; refine le_iSup_of_le (BVSet.singleton BVSet.empty) ?_
    change (2 : Fin 3) ≤ m3HalfTopValuation.{u}
      (.neg (.eq (.param BVSet.empty) (.param (BVSet.singleton BVSet.empty))))
    rw [m3HalfTopValuation_neg_of_ne_neg (fun _ h ↦ by cases h), FidelSetValuation.map_eq]
    simp only [SetTerm.paramOfZero_param, hvEq_empty_singleton_empty]; decide
  have hneg : m3HalfTopValuation.{u} (.neg (.ex (.ex (.neg (.eq (.bvar 1) (.bvar 0)))))) = 1 := by
    rw [m3HalfTopValuation_neg_of_ne_neg (fun _ h ↦ by cases h), hex]; decide
  refine ⟨m3HalfTopValuation_ne_m3StandardValuation, m3HalfTopValuation_isLeibniz, ?_,
    FidelSetValuation.models_iff.mpr hex, hneg, ?_⟩
  · rw [FidelSetValuation.models_iff, m3HalfTopValuation_neg_of_ne_neg (fun _ h ↦ by cases h),
      eval_ex_mem_self_eq_bot]; decide
  · rw [FidelSetValuation.models_iff, hneg]; decide

/-! ### Bounded Quantifiers and Evaluation Formulas in Leibniz Models -/

/-- Bounded existential abbreviation `∃ x ∈ u, φ(x) = ∃ x (x ∈ u ∧ φ(x))`. -/
theorem bex_param_eq {P : Type*} (u : P) (φ : SetFormula P 1) :
    SetFormula.bex (.param u) φ = .ex (.and (.mem (.bvar 0) (.param u)) φ) := by
  rw [SetFormula.bex_def, SetTerm.shift_param]
/-- Bounded universal abbreviation `∀ x ∈ u, φ(x) = ∀ x (x ∈ u → φ(x))`. -/
theorem ball_param_eq {P : Type*} (u : P) (φ : SetFormula P 1) :
    SetFormula.ball (.param u) φ = .all (.imp (.mem (.bvar 0) (.param u)) φ) := by
  rw [SetFormula.ball_def, SetTerm.shift_param]
/-- Bounded existential evaluation for closed contexts under Leibniz's law. -/
theorem eval_close_bex {A : Type v} [Order.Frame A] {S : FidelStructure A}
    {v : FidelSetValuation.{u, v} S} (hv : v.IsLeibniz) {n : ℕ}
    (ρ : Fin n → BVSet.{u, v} A) (t : SetTerm (BVSet.{u, v} A) n)
    (φ : SetFormula (BVSet.{u, v} A) (n + 1)) :
    v ((SetFormula.bex t φ).close ρ) =
      ⨆ i : (t.eval ρ id).dom,
        (t.eval ρ id).val i ⊓ v (φ.close (Fin.cases ((t.eval ρ id).elem i) ρ)) := by
  rw [SetFormula.bex_def, FidelSetValuation.eval_close_ex]
  have hterm (x : BVSet.{u, v} A) :
      v ((SetFormula.and (.mem (.bvar 0) t.shift) φ).close (Fin.cases x ρ)) =
        hvMem x (t.eval ρ id) ⊓ v (φ.close (Fin.cases x ρ)) := by
    simp [SetTerm.eval_shift]
  simp_rw [hterm]
  let a : BVSet.{u, v} A := t.eval ρ id
  refine le_antisymm (iSup_le fun x ↦ ?_) (iSup_le fun i ↦ ?_)
  · rw [BVSet.hvMem_eq_iSup x a, iSup_inf_eq]
    refine iSup_mono fun i ↦ ?_
    calc
      (a.val i ⊓ hvEq x (a.elem i)) ⊓ v (φ.close (Fin.cases x ρ))
          = a.val i ⊓ (hvEq x (a.elem i) ⊓ v (φ.close (Fin.cases x ρ))) := by ac_rfl
      _ ≤ a.val i ⊓ v (φ.close (Fin.cases (a.elem i) ρ)) :=
            inf_le_inf_left _ (hv.close_cases ρ φ x (a.elem i))
  · refine le_iSup_of_le (a.elem i) ?_
    exact inf_le_inf_right _ (BVSet.val_le_hvMem_elem a i)
/-- Bounded universal evaluation for closed contexts under Leibniz's law. -/
theorem eval_close_ball {A : Type v} [Order.Frame A] {S : FidelStructure A}
    {v : FidelSetValuation.{u, v} S} (hv : v.IsLeibniz) {n : ℕ}
    (ρ : Fin n → BVSet.{u, v} A) (t : SetTerm (BVSet.{u, v} A) n)
    (φ : SetFormula (BVSet.{u, v} A) (n + 1)) :
    v ((SetFormula.ball t φ).close ρ) =
      ⨅ i : (t.eval ρ id).dom,
        (t.eval ρ id).val i ⇨ v (φ.close (Fin.cases ((t.eval ρ id).elem i) ρ)) := by
  rw [SetFormula.ball_def, FidelSetValuation.eval_close_all]
  have hterm (x : BVSet.{u, v} A) :
      v ((SetFormula.imp (.mem (.bvar 0) t.shift) φ).close (Fin.cases x ρ)) =
        hvMem x (t.eval ρ id) ⇨ v (φ.close (Fin.cases x ρ)) := by
    simp [SetTerm.eval_shift]
  simp_rw [hterm]
  let a : BVSet.{u, v} A := t.eval ρ id
  refine le_antisymm (le_iInf fun i ↦ ?_) (le_iInf fun x ↦ le_himp_iff.2 ?_)
  · exact (iInf_le _ (a.elem i)).trans (himp_le_himp_right (BVSet.val_le_hvMem_elem a i))
  · rw [BVSet.hvMem_eq_iSup x a, inf_iSup_eq]
    refine iSup_le fun i ↦ ?_
    calc
      (⨅ i', a.val i' ⇨ v (φ.close (Fin.cases (a.elem i') ρ))) ⊓
            (a.val i ⊓ hvEq x (a.elem i))
          = hvEq (a.elem i) x ⊓
              ((⨅ i', a.val i' ⇨ v (φ.close (Fin.cases (a.elem i') ρ))) ⊓ a.val i) := by
              rw [BVSet.hvEq_symm x (a.elem i)]; ac_rfl
      _ ≤ hvEq (a.elem i) x ⊓ v (φ.close (Fin.cases (a.elem i) ρ)) :=
            inf_le_inf_left _ (le_himp_iff.1 (iInf_le _ i))
      _ ≤ v (φ.close (Fin.cases x ρ)) := hv.close_cases ρ φ (a.elem i) x
private lemma close_cases_elim0 {P : Type*} (x : P) (φ : SetFormula P 1) :
    φ.close (Fin.cases x Fin.elim0) = φ.inst1 x := by
  rw [SetFormula.close_def, SetFormula.inst1_def, SetFormula.inst_def]
  congr 1; funext i; exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i
/-- Parameterized bounded existential evaluation under Leibniz's law. -/
theorem eval_bex_eq_iSup {A : Type v} [Order.Frame A] {S : FidelStructure A}
    {v : FidelSetValuation.{u, v} S} (hv : v.IsLeibniz) (u : BVSet.{u, v} A)
    (φ : SetFormula (BVSet.{u, v} A) 1) :
    v (SetFormula.bex (.param u) φ) = ⨆ i : u.dom, u.val i ⊓ v (φ.inst1 (u.elem i)) := by
  rw [← SetFormula.close_zero Fin.elim0 (SetFormula.bex (.param u) φ), eval_close_bex hv]
  exact iSup_congr fun i ↦ by simp only [SetTerm.eval_param, id_eq, close_cases_elim0]
/-- Parameterized bounded universal evaluation under Leibniz's law. -/
theorem eval_ball_eq_iInf {A : Type v} [Order.Frame A] {S : FidelStructure A}
    {v : FidelSetValuation.{u, v} S} (hv : v.IsLeibniz) (u : BVSet.{u, v} A)
    (φ : SetFormula (BVSet.{u, v} A) 1) :
    v (SetFormula.ball (.param u) φ) = ⨅ i : u.dom, u.val i ⇨ v (φ.inst1 (u.elem i)) := by
  rw [← SetFormula.close_zero Fin.elim0 (SetFormula.ball (.param u) φ), eval_close_ball hv]
  exact iInf_congr fun i ↦ by simp only [SetTerm.eval_param, id_eq, close_cases_elim0]
/-- Bounded existential evaluation in any Leibniz Fidel set model. -/
theorem lemma_BQ_bex {A : Type v} [Order.Frame A] {S : FidelStructure A}
    {v : FidelSetValuation.{u, v} S} (hv : v.IsLeibniz) (u : BVSet.{u, v} A)
    (φ : SetFormula (BVSet.{u, v} A) 1) :
    v (SetFormula.bex (.param u) φ) = ⨆ i : u.dom, u.val i ⊓ v (φ.inst1 (u.elem i)) :=
  eval_bex_eq_iSup hv u φ
/-- Bounded universal evaluation in any Leibniz Fidel set model. -/
theorem lemma_BQ_ball {A : Type v} [Order.Frame A] {S : FidelStructure A}
    {v : FidelSetValuation.{u, v} S} (hv : v.IsLeibniz) (u : BVSet.{u, v} A)
    (φ : SetFormula (BVSet.{u, v} A) 1) :
    v (SetFormula.ball (.param u) φ) = ⨅ i : u.dom, u.val i ⇨ v (φ.inst1 (u.elem i)) :=
  eval_ball_eq_iInf hv u φ
/-- Combined bounded existential and universal evaluation formulas in any Leibniz model. -/
theorem lemma_BQ {A : Type v} [Order.Frame A] {S : FidelStructure A}
    {v : FidelSetValuation.{u, v} S} (hv : v.IsLeibniz) (u : BVSet.{u, v} A)
    (φ : SetFormula (BVSet.{u, v} A) 1) :
    v (SetFormula.bex (.param u) φ) = (⨆ i : u.dom, u.val i ⊓ v (φ.inst1 (u.elem i))) ∧
      v (SetFormula.ball (.param u) φ) = ⨅ i : u.dom, u.val i ⇨ v (φ.inst1 (u.elem i)) :=
  ⟨lemma_BQ_bex hv u φ, lemma_BQ_ball hv u φ⟩
/-- Bounded quantifier evaluation specialized to standard Leibniz models. -/
theorem standardLeibnizValuation_lemma_BQ {A : Type v} [Order.Frame A] (S : FidelStructure A)
    (htop : ∀ x : A, ⊤ ∈ S.negSet x) (huniv : S.negSet ⊤ = Set.univ) (u : BVSet.{u, v} A)
    (φ : SetFormula (BVSet.{u, v} A) 1) :
    let v := standardLeibnizValuation.{u, v} S htop huniv
    v (SetFormula.bex (.param u) φ) = (⨆ i : u.dom, u.val i ⊓ v (φ.inst1 (u.elem i))) ∧
      v (SetFormula.ball (.param u) φ) = ⨅ i : u.dom, u.val i ⇨ v (φ.inst1 (u.elem i)) :=
  lemma_BQ (theorem_LL S htop huniv) u φ
/-- Bounded existential expansion holds in every Fidel set valuation whenever `φ` is negation-free.
-/
theorem eval_close_bex_of_isNegFree {A : Type v} [Order.Frame A] {S : FidelStructure A}
    (v : FidelSetValuation.{u, v} S) {n : ℕ} (ρ : Fin n → BVSet.{u, v} A)
    (t : SetTerm (BVSet.{u, v} A) n) {φ : SetFormula (BVSet.{u, v} A) (n + 1)}
    (hφ : φ.IsNegFree) :
    v ((SetFormula.bex t φ).close ρ) =
      ⨆ i : (t.eval ρ id).dom,
        (t.eval ρ id).val i ⊓ v (φ.close (Fin.cases ((t.eval ρ id).elem i) ρ)) := by
  let v₀ := saturatedStandardValuation.{u, v} A
  have hbex : ((SetFormula.bex t φ).close ρ).IsNegFree :=
    (SetFormula.isNegFree_close ρ).2 ((SetFormula.isNegFree_bex t).2 hφ)
  rw [FidelSetValuation.eval_eq_of_isNegFree v v₀ hbex,
    eval_close_bex (saturatedStandardValuation_isLeibniz A)]
  refine iSup_congr fun i ↦ congrArg ((t.eval ρ id).val i ⊓ ·) ?_
  exact (FidelSetValuation.eval_eq_of_isNegFree v v₀
    ((SetFormula.isNegFree_close _).2 hφ)).symm
/-- Bounded universal expansion holds in every Fidel set valuation whenever `φ` is negation-free.
-/
theorem eval_close_ball_of_isNegFree {A : Type v} [Order.Frame A] {S : FidelStructure A}
    (v : FidelSetValuation.{u, v} S) {n : ℕ} (ρ : Fin n → BVSet.{u, v} A)
    (t : SetTerm (BVSet.{u, v} A) n) {φ : SetFormula (BVSet.{u, v} A) (n + 1)}
    (hφ : φ.IsNegFree) :
    v ((SetFormula.ball t φ).close ρ) =
      ⨅ i : (t.eval ρ id).dom,
        (t.eval ρ id).val i ⇨ v (φ.close (Fin.cases ((t.eval ρ id).elem i) ρ)) := by
  let v₀ := saturatedStandardValuation.{u, v} A
  have hball : ((SetFormula.ball t φ).close ρ).IsNegFree :=
    (SetFormula.isNegFree_close ρ).2 ((SetFormula.isNegFree_ball t).2 hφ)
  rw [FidelSetValuation.eval_eq_of_isNegFree v v₀ hball,
    eval_close_ball (saturatedStandardValuation_isLeibniz A)]
  refine iInf_congr fun i ↦ congrArg ((t.eval ρ id).val i ⇨ ·) ?_
  exact (FidelSetValuation.eval_eq_of_isNegFree v v₀
    ((SetFormula.isNegFree_close _).2 hφ)).symm

end Papers.arxiv_2210_08070
