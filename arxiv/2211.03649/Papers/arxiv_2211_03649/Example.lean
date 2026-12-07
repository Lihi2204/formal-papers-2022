module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Charpenay, Maël le Treust, Aline
   Roumy, "Optimal Zero-Error Coding for Computing under Pairwise Shared Side Information",
   arXiv:2211.03649 (v2), https://arxiv.org/abs/2211.03649. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2211_03649.PairwiseShared

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Worked Example: Outperforming Conditional Huffman and No-SI Schemes

Section 5 of Charpenay–le Treust–Roumy (`arXiv:2211.03649v2`): explicit joint source
distribution `exPXY` on $\mathrm{Fin}\,4 \times \mathrm{Fin}\,8$, deterministic function
`exF : Fin 4 × Fin 8 → Fin 3`, and encoder side information map `exG : Fin 8 → Bool`, verifying
full-support marginals, `PairwiseSharedSI`, the auxiliary graphs $G^f_0 \simeq C_4$ and
$G^f_1 = K_4$, exact formulas for $H_\kappa(G^f_0)$, $H_\kappa(G^f_1)$, $R^*$,
$R_{\mathrm{Huff}} = H(X \mid g(Y))$, $R_{\mathrm{No}\,g} = H(X)$, and $H(f(X, Y) \mid Y)$, the
strict rate inequality chain $H(X) = R_{\mathrm{No}\,g} > R_{\mathrm{Huff}} > R^* >
H(f(X, Y) \mid Y)$, and three-decimal numerical bounds.

## Main declarations

- `Papers.arxiv_2211_03649.exPXY`, `Papers.arxiv_2211_03649.exF`,
  `Papers.arxiv_2211_03649.exG`: the worked $4 \times 8$ source model.
- `Papers.arxiv_2211_03649.exPXY_fst_fullSupport`,
  `Papers.arxiv_2211_03649.exPXY_snd_fullSupport`,
  `Papers.arxiv_2211_03649.ex_pairwiseSharedSI`.
- `Papers.arxiv_2211_03649.auxGraph_ex_false_iso_cycleGraph4`,
  `Papers.arxiv_2211_03649.auxGraph_ex_true_eq_top`,
  `Papers.arxiv_2211_03649.kornerEntropy_auxGraph_ex_false`,
  `Papers.arxiv_2211_03649.kornerEntropy_auxGraph_ex_true`.
- `Papers.arxiv_2211_03649.optimalRate_ex`,
  `Papers.arxiv_2211_03649.condEntropy_ex_X_given_gY`,
  `Papers.arxiv_2211_03649.optimalRate_ex_huff`,
  `Papers.arxiv_2211_03649.optimalRate_ex_no_g`,
  `Papers.arxiv_2211_03649.condEntropy_ex_f_given_Y`,
  `Papers.arxiv_2211_03649.ex_strict_rate_chain`,
  `Papers.arxiv_2211_03649.ex_numerical_approx`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.03649v2`), Section 5:
- `\label{section:exampleA}`, `\label{fig:PartSettingA2}`: `exPXY`, `exF`, `exG`,
  `exPXY_fst_fullSupport`, `exPXY_snd_fullSupport`, `ex_pairwiseSharedSI`.
- `\label{eq:exampleA10}`–`\label{eq:exA2}`: `auxGraph_ex_false_iso_cycleGraph4`,
  `auxGraph_ex_true_eq_top`, `kornerEntropy_auxGraph_ex_false`, `kornerEntropy_auxGraph_ex_true`,
  `optimalRate_ex`.
- Conditional Huffman, unassisted encoder rate, conditional output entropy, strict ordering, and
  decimal approximations: `condEntropy_ex_X_given_gY`, `optimalRate_ex_huff`,
  `optimalRate_ex_no_g`, `condEntropy_ex_f_given_Y`, `ex_strict_rate_chain`,
  `ex_numerical_approx`.

## Formalization Notes

None in Section 5.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory MeasureTheory SimpleGraph

namespace Papers.arxiv_2211_03649

/-! ### 1. Worked $4 \times 8$ Joint Source Model -/

section ExampleModel

/-- Integer probability weights (in units of $1/20$) for the $4 \times 8$ joint distribution
`exPXY`. -/
def exWeight (xy : Fin 4 × Fin 8) : ℕ :=
  match xy.1.val, xy.2.val with
  | 0, 0 => 2
  | 0, 1 => 1
  | 0, 4 => 1
  | 0, 5 => 1
  | 1, 0 => 2
  | 1, 2 => 1
  | 1, 4 => 1
  | 1, 5 => 1
  | 1, 6 => 1
  | 2, 0 => 2
  | 2, 3 => 1
  | 2, 5 => 1
  | 3, 1 => 1
  | 3, 2 => 1
  | 3, 3 => 1
  | 3, 5 => 1
  | 3, 7 => 1
  | _, _ => 0

/-- Definitional unfolding of `exWeight`. -/
lemma exWeight_def (xy : Fin 4 × Fin 8) :
    exWeight xy = (match xy.1.val, xy.2.val with
      | 0, 0 => 2
      | 0, 1 => 1
      | 0, 4 => 1
      | 0, 5 => 1
      | 1, 0 => 2
      | 1, 2 => 1
      | 1, 4 => 1
      | 1, 5 => 1
      | 1, 6 => 1
      | 2, 0 => 2
      | 2, 3 => 1
      | 2, 5 => 1
      | 3, 1 => 1
      | 3, 2 => 1
      | 3, 3 => 1
      | 3, 5 => 1
      | 3, 7 => 1
      | _, _ => 0) := rfl

private lemma sum_exWeight : ∑ xy : Fin 4 × Fin 8, exWeight xy = 20 := by
  decide

/-- Joint source distribution $P_{X, Y}$ on $\mathrm{Fin}\,4 \times \mathrm{Fin}\,8$ defined from
`exWeight` (weights in multiples of $1/20$). -/
def exPXY : PMF (Fin 4 × Fin 8) :=
  PMF.ofFintype (fun xy ↦ (exWeight xy : ℝ≥0∞) / 20) (by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    have hsum : ∑ xy : Fin 4 × Fin 8, exWeight xy = 20 := by decide
    norm_cast
    rw [hsum]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

/-- Definitional unfolding of `exPXY`. -/
lemma exPXY_def :
    (exPXY : Fin 4 × Fin 8 → ℝ≥0∞) = fun xy ↦ (exWeight xy : ℝ≥0∞) / 20 := rfl

/-- Pointwise evaluation of `exPXY`. -/
@[simp, grind =] lemma exPXY_apply (xy : Fin 4 × Fin 8) :
    exPXY xy = (exWeight xy : ℝ≥0∞) / 20 := rfl

private lemma exPXY_toReal (xy : Fin 4 × Fin 8) :
    (exPXY xy).toReal = (exWeight xy : ℝ) / 20 := by
  rw [exPXY_apply, ENNReal.toReal_div]
  norm_num

private lemma exPXY_ne_zero_iff (xy : Fin 4 × Fin 8) : exPXY xy ≠ 0 ↔ exWeight xy ≠ 0 := by
  rw [exPXY_apply, ne_eq, ENNReal.div_eq_zero_iff]
  simp

/-- Deterministic target function $f : \mathrm{Fin}\,4 \times \mathrm{Fin}\,8 \to \mathrm{Fin}\,3$
for the worked $4 \times 8$ model, encoding $a \mapsto 0, b \mapsto 1, c \mapsto 2$ (totalized by
$0$ off $\mathrm{supp}\,P_{X, Y}$). -/
def exF (xy : Fin 4 × Fin 8) : Fin 3 :=
  match xy.1.val, xy.2.val with
  | 0, 0 => 0
  | 0, 1 => 1
  | 0, 4 => 1
  | 0, 5 => 0
  | 1, 0 => 0
  | 1, 2 => 1
  | 1, 4 => 0
  | 1, 5 => 0
  | 1, 6 => 1
  | 2, 0 => 1
  | 2, 3 => 2
  | 2, 5 => 1
  | 3, 1 => 2
  | 3, 2 => 2
  | 3, 3 => 2
  | 3, 5 => 2
  | 3, 7 => 2
  | _, _ => 0

/-- Definitional unfolding of `exF`. -/
lemma exF_def (xy : Fin 4 × Fin 8) :
    exF xy = (match xy.1.val, xy.2.val with
      | 0, 0 => 0
      | 0, 1 => 1
      | 0, 4 => 1
      | 0, 5 => 0
      | 1, 0 => 0
      | 1, 2 => 1
      | 1, 4 => 0
      | 1, 5 => 0
      | 1, 6 => 1
      | 2, 0 => 1
      | 2, 3 => 2
      | 2, 5 => 1
      | 3, 1 => 2
      | 3, 2 => 2
      | 3, 3 => 2
      | 3, 5 => 2
      | 3, 7 => 2
      | _, _ => 0) := rfl

/-- Encoder side information map $g : \mathrm{Fin}\,8 \to \mathrm{Bool}$ sending
$\{0, 1, 2, 3\} \mapsto \mathrm{false}$ ($0$) and $\{4, 5, 6, 7\} \mapsto \mathrm{true}$ ($1$).
-/
def exG (y : Fin 8) : Bool := decide (4 ≤ y.val)

/-- Definitional unfolding of `exG`. -/
lemma exG_def (y : Fin 8) : exG y = decide (4 ≤ y.val) := rfl

private lemma exPXY_map_apply_eq {α : Type*} [DecidableEq α] (φ : Fin 4 × Fin 8 → α) (a : α) :
    exPXY.map φ a =
      ((∑ xy : Fin 4 × Fin 8, if a = φ xy then exWeight xy else 0 : ℕ) : ℝ≥0∞) / 20 := by
  rw [PMF.map_apply, tsum_fintype, div_eq_mul_inv]
  have hsum : (∑ xy : Fin 4 × Fin 8, if a = φ xy then exPXY xy else 0) =
      ((∑ xy : Fin 4 × Fin 8, if a = φ xy then exWeight xy else 0 : ℕ) : ℝ≥0∞) * 20⁻¹ := by
    rw [Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun xy _ ↦ ?_
    by_cases h : a = φ xy <;> simp [h, exPXY_apply, div_eq_mul_inv]
  refine Eq.trans ?_ hsum
  refine Finset.sum_congr rfl fun xy _ ↦ ?_
  by_cases h : a = φ xy <;> simp [h]

private lemma exPXY_map_fst_weights (x : Fin 4) :
    (∑ xy : Fin 4 × Fin 8, if x = xy.1 then exWeight xy else 0) =
      match x with | 0 => 5 | 1 => 6 | 2 => 4 | 3 => 5 := by
  revert x; decide

private lemma exPXY_map_snd_weights (y : Fin 8) :
    (∑ xy : Fin 4 × Fin 8, if y = xy.2 then exWeight xy else 0) =
      match y with | 0 => 6 | 1 => 2 | 2 => 2 | 3 => 2 | 4 => 2 | 5 => 4 | 6 => 1 | 7 => 1 := by
  revert y; decide

private lemma exPXY_map_g_snd_weights (z : Bool) :
    (∑ xy : Fin 4 × Fin 8, if z = exG xy.2 then exWeight xy else 0) =
      if z then 8 else 12 := by
  revert z; decide

/-- Exact marginal $P_X = (1/4, 3/10, 1/5, 1/4)$ of `exPXY`. -/
theorem exPXY_map_fst_toReal (x : Fin 4) :
    (exPXY.map Prod.fst x).toReal =
      match x with | 0 => 1 / 4 | 1 => 3 / 10 | 2 => 1 / 5 | 3 => 1 / 4 := by
  rw [exPXY_map_apply_eq, exPXY_map_fst_weights, ENNReal.toReal_div]
  fin_cases x <;> norm_num

/-- `exPXY.map Prod.fst` has full support on $\mathrm{Fin}\,4$. -/
theorem exPXY_fst_fullSupport (x : Fin 4) : exPXY.map Prod.fst x ≠ 0 := by
  rw [exPXY_map_apply_eq, exPXY_map_fst_weights, ne_eq, ENNReal.div_eq_zero_iff]
  fin_cases x <;> norm_num

/-- `exPXY.map Prod.snd` has full support on $\mathrm{Fin}\,8$. -/
theorem exPXY_snd_fullSupport (y : Fin 8) : exPXY.map Prod.snd y ≠ 0 := by
  rw [exPXY_map_apply_eq, exPXY_map_snd_weights, ne_eq, ENNReal.div_eq_zero_iff]
  fin_cases y <;> norm_num

/-- Exact marginal $P_{g(Y)} = (3/5, 2/5)$ of `exPXY` under `exG`. -/
theorem exPXY_map_g_snd (z : Bool) :
    exPXY.map (exG ∘ Prod.snd) z = if z then (2 : ℝ≥0∞) / 5 else 3 / 5 := by
  rw [exPXY_map_apply_eq (exG ∘ Prod.snd) z]
  have hwt : (∑ xy : Fin 4 × Fin 8, if z = (exG ∘ Prod.snd) xy then exWeight xy else 0) =
      if z then 8 else 12 := exPXY_map_g_snd_weights z
  rw [hwt]
  cases z
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    norm_cast
    rw [ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    norm_cast
    rw [ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num

/-- `(exPXY, exG)` satisfies `PairwiseSharedSI`. -/
theorem ex_pairwiseSharedSI : PairwiseSharedSI exPXY exG := by
  have hdec : ∀ (z : Bool) (x x' : Fin 4),
      ∃ y : Fin 8, exG y = z ∧ exWeight (x, y) ≠ 0 ∧ exWeight (x', y) ≠ 0 := by
    decide
  intro z x x'
  obtain ⟨y, hy, hx, hx'⟩ := hdec z x x'
  exact ⟨y, hy, (exPXY_ne_zero_iff (x, y)).mpr hx, (exPXY_ne_zero_iff (x', y)).mpr hx'⟩

end ExampleModel

/-! ### 2. Auxiliary Graphs, Körner Entropies, and Optimal Rate -/

section AuxiliaryEvaluation

private lemma inputMarginal_ex_apply (x : Fin 4) (z : Bool) :
    inputMarginal exPXY exG (x, z) =
      ((∑ xy : Fin 4 × Fin 8, if (x, z) = (xy.1, exG xy.2) then exWeight xy else 0 : ℕ) :
        ℝ≥0∞) / 20 :=
  exPXY_map_apply_eq (fun xy ↦ (xy.1, exG xy.2)) (x, z)

private lemma inputMarginal_ex_weights (x : Fin 4) (z : Bool) :
    (∑ xy : Fin 4 × Fin 8, if (x, z) = (xy.1, exG xy.2) then exWeight xy else 0) =
      if z then (match x with | 0 => 2 | 1 => 3 | 2 => 1 | 3 => 2) else 3 := by
  revert x z; decide

/-- The conditional distribution $P_{X \mid g(Y) = \mathrm{false}}$ is uniform on
$\mathrm{Fin}\,4$. -/
theorem auxGraphPMF_ex_false : auxGraphPMF exPXY exG false = PMF.uniformFintype (Fin 4) := by
  have hz : exPXY.map (exG ∘ Prod.snd) false ≠ 0 := by
    rw [exPXY_map_g_snd]
    simp
  ext x
  rw [auxGraphPMF_apply_of_ne_zero exPXY exG hz x, inputMarginal_ex_apply,
    inputMarginal_ex_weights, exPXY_map_g_snd, PMF.uniformFintype_apply, Fintype.card_fin,
    ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, Nat.cast_ofNat]
  norm_cast
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by norm_num))
    (Or.inl (by norm_num)), inv_inv]
  rw [← ENNReal.coe_ofNat (n := 3), ← ENNReal.coe_ofNat (n := 20),
    ← ENNReal.coe_ofNat (n := 5), ← ENNReal.coe_ofNat (n := 4)]
  have h3 : (((3 : ℝ≥0) : ℝ≥0∞))⁻¹ = ((3⁻¹ : ℝ≥0) : ℝ≥0∞) :=
    (ENNReal.coe_inv (by norm_num)).symm
  have h20 : (((20 : ℝ≥0) : ℝ≥0∞))⁻¹ = ((20⁻¹ : ℝ≥0) : ℝ≥0∞) :=
    (ENNReal.coe_inv (by norm_num)).symm
  have h4 : (((4 : ℝ≥0) : ℝ≥0∞))⁻¹ = ((4⁻¹ : ℝ≥0) : ℝ≥0∞) :=
    (ENNReal.coe_inv (by norm_num)).symm
  rw [h3, h20, h4, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_mul]
  norm_cast
  norm_num

/-- Evaluation of $P_{X \mid g(Y) = \mathrm{true}} = (1/4, 3/8, 1/8, 1/4)$. -/
theorem auxGraphPMF_ex_true_toReal (x : Fin 4) :
    (auxGraphPMF exPXY exG true x).toReal =
      match x with | 0 => 1 / 4 | 1 => 3 / 8 | 2 => 1 / 8 | 3 => 1 / 4 := by
  have hz : exPXY.map (exG ∘ Prod.snd) true ≠ 0 := by
    rw [exPXY_map_g_snd]
    simp
  rw [auxGraphPMF_apply_of_ne_zero exPXY exG hz x, inputMarginal_ex_apply,
    inputMarginal_ex_weights, exPXY_map_g_snd, ite_eq_left rfl, ite_eq_left rfl,
    ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_div]
  fin_cases x <;> norm_num

/-- Auxiliary graph $G^f_0$ is the complete bipartite pullback with parts $\{0, 1\}$ and
$\{2, 3\}$. -/
theorem auxGraph_ex_false_eq_comap :
    auxGraph exPXY exF exG false =
      SimpleGraph.comap (fun x : Fin 4 ↦ decide (x = 2 ∨ x = 3)) ⊤ := by
  ext x x'
  simp only [auxGraph_adj, exPXY_ne_zero_iff, SimpleGraph.comap_adj, SimpleGraph.top_adj, ne_eq]
  revert x x'
  decide

/-- Auxiliary graph $G^f_0$ is isomorphic to the $4$-cycle `cycleGraph 4`. -/
def auxGraph_ex_false_iso_cycleGraph4 : auxGraph exPXY exF exG false ≃g cycleGraph 4 where
  toFun x := match x with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3
  invFun x := match x with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl
  map_rel_iff' {x x'} := by
    simp only [auxGraph_ex_false_eq_comap, SimpleGraph.comap_adj, SimpleGraph.top_adj, ne_eq]
    revert x x'
    decide

/-- Exact Körner entropy $H_\kappa(G^f_0) = 1$. -/
theorem kornerEntropy_auxGraph_ex_false :
    kornerEntropy (auxGraph exPXY exF exG false) (auxGraphPMF exPXY exG false) = 1 := by
  have hmap : (PMF.uniformFintype (Fin 4)).map (fun x : Fin 4 ↦ decide (x = 2 ∨ x = 3)) =
      PMF.uniformFintype Bool := by
    ext b
    rw [PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply, Fintype.card_bool]
    have h4 : ((4 : ℕ) : ℝ≥0∞)⁻¹ = (((4 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat, Nat.cast_ofNat]
    have h2 : ((2 : ℕ) : ℝ≥0∞)⁻¹ = (((2 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat, Nat.cast_ofNat]
    cases b
    · simp only [PMF.uniformFintype_apply, Fintype.card_fin, Fin.sum_univ_four, Fin.isValue]
      rw [ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), add_zero, add_zero, h4, h2, ← ENNReal.coe_add]
      norm_cast; norm_num
    · simp only [PMF.uniformFintype_apply, Fintype.card_fin, Fin.sum_univ_four, Fin.isValue]
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide),
        ite_eq_left (by decide), zero_add, zero_add, h4, h2, ← ENNReal.coe_add]
      norm_cast; norm_num
  rw [auxGraph_ex_false_eq_comap, auxGraphPMF_ex_false, kornerEntropy_comap_top, hmap,
    pmfEntropyBase_two_eq, (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, Fintype.card_bool,
    Nat.cast_ofNat, div_self (Real.log_pos (by norm_num)).ne']

/-- Auxiliary graph $G^f_1$ is the complete graph $K_4$ on $\mathrm{Fin}\,4$. -/
theorem auxGraph_ex_true_eq_top : auxGraph exPXY exF exG true = ⊤ := by
  ext x x'
  simp only [auxGraph_adj, exPXY_ne_zero_iff, SimpleGraph.top_adj, ne_eq]
  revert x x'
  decide

private lemma negMulLog_eq_neg_mul_logb (x : ℝ) :
    Real.negMulLog x / Real.log 2 = -x * Real.logb 2 x := by
  rw [Real.negMulLog_def, Real.logb]
  ring

/-- Exact Körner entropy $H_\kappa(G^f_1) = \frac{5}{2} - \frac{3}{8} \log_2 3$. -/
theorem kornerEntropy_auxGraph_ex_true :
    kornerEntropy (auxGraph exPXY exF exG true) (auxGraphPMF exPXY exG true) =
      5 / 2 - 3 / 8 * Real.logb 2 3 := by
  rw [auxGraph_ex_true_eq_top, kornerEntropy_top, pmfEntropyBase_def, Nat.cast_ofNat,
    Finset.sum_div]
  simp_rw [negMulLog_eq_neg_mul_logb, auxGraphPMF_ex_true_toReal, Fin.sum_univ_four]
  have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have hinv4 : Real.logb 2 (1 / 4 : ℝ) = -2 := by
    rw [one_div, Real.logb_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, hlog2]; ring
  have hinv8 : Real.logb 2 (1 / 8 : ℝ) = -3 := by
    rw [one_div, Real.logb_inv, show (8 : ℝ) = 2 ^ 3 by norm_num, Real.logb_pow, hlog2]; ring
  have h38 : Real.logb 2 (3 / 8 : ℝ) = Real.logb 2 3 - 3 := by
    rw [Real.logb_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num,
      Real.logb_pow, hlog2]
    ring
  rw [hinv4, hinv8, h38]
  ring

/-- Exact optimal rate $R^* = \frac{8}{5} - \frac{3}{20} \log_2 3$ for the worked $4 \times 8$
source model `(exPXY, exF, exG)`. -/
theorem optimalRate_ex :
    optimalRate exPXY exF exG = 8 / 5 - 3 / 20 * Real.logb 2 3 := by
  rw [optimalRate_of_pairwiseSharedSI ex_pairwiseSharedSI exF, Fintype.sum_bool,
    exPXY_map_g_snd false, exPXY_map_g_snd true, ite_eq_right Bool.false_ne_true, ite_eq_left rfl,
    kornerEntropy_auxGraph_ex_false, kornerEntropy_auxGraph_ex_true, ENNReal.toReal_div,
    ENNReal.toReal_div]
  norm_num
  ring

end AuxiliaryEvaluation

/-! ### 3. Comparison Strategies, Strict Inequality Chain, and Numerical Bounds -/

section ComparisonRates

private lemma ex_condEntropy_formula {α β : Type*} [Fintype α] [Fintype β]
    (u : Fin 4 × Fin 8 → α) (v : Fin 4 × Fin 8 → β) :
    let q : PMF (α × β) := exPXY.map (fun xy ↦ (u xy, v xy))
    @condEntropyRVReal (Fin 4 × Fin 8) α β ⊤ _ _ ⊤ ⊤ u v
        (@PMF.toMeasure (Fin 4 × Fin 8) ⊤ exPXY) / Real.log 2 =
      ∑ b : β, ∑ a : α, (q (a, b)).toReal *
        Real.logb 2 ((q.map Prod.snd b).toReal / (q (a, b)).toReal) := by
  intro q
  let _ : MeasurableSpace (Fin 4 × Fin 8) := ⊤
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  let _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  rw [condEntropyRVReal_def, PMF.toMeasure_map _ _ Measurable.of_discrete, condEntropyReal_def,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h1 : q.toMeasure.real {(a, b)} = (q (a, b)).toReal := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hm : q.toMeasure.snd = (q.map Prod.snd).toMeasure := by
    rw [Measure.snd, PMF.toMeasure_map Prod.snd q measurable_snd]
  have h2 : q.toMeasure.snd.real {b} = (q.map Prod.snd b).toReal := by
    rw [Measure.real, hm, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]
  rw [h1, h2, mul_div_assoc, Real.logb]

/-- Conditional Huffman rate $R_{\mathrm{Huff}} = H_2(X \mid g(Y)) = \frac{11}{5} - \frac{3}{20}
\log_2 3$. -/
theorem condEntropy_ex_X_given_gY :
    @condEntropyRVReal (Fin 4 × Fin 8) (Fin 4) Bool ⊤ _ _ ⊤ ⊤ Prod.fst (exG ∘ Prod.snd)
        (@PMF.toMeasure (Fin 4 × Fin 8) ⊤ exPXY) / Real.log 2 =
      11 / 5 - 3 / 20 * Real.logb 2 3 := by
  rw [ex_condEntropy_formula Prod.fst (exG ∘ Prod.snd)]
  set q : PMF (Fin 4 × Bool) := exPXY.map (fun xy ↦ (Prod.fst xy, (exG ∘ Prod.snd) xy))
  have hqsnd : ∀ b : Bool, q.map Prod.snd b = exPXY.map (exG ∘ Prod.snd) b := fun b ↦ by
    change (exPXY.map (fun xy ↦ (xy.1, exG xy.2))).map Prod.snd b = _
    rw [PMF.map_comp]
    rfl
  have hq : ∀ (x : Fin 4) (b : Bool), (q (x, b)).toReal =
      if b then (match x with | 0 => 1 / 10 | 1 => 3 / 20 | 2 => 1 / 20 | 3 => 1 / 10)
      else 3 / 20 := fun x b ↦ by
    have hmar := inputMarginal_ex_apply x b
    change (inputMarginal exPXY exG (x, b)).toReal = _
    rw [hmar, inputMarginal_ex_weights, ENNReal.toReal_div]
    cases b <;> fin_cases x <;> norm_num
  have hsb : ∀ b : Bool, (q.map Prod.snd b).toReal = if b then 2 / 5 else 3 / 5 := fun b ↦ by
    rw [hqsnd b, exPXY_map_g_snd]
    cases b <;> norm_num
  rw [Fintype.sum_bool, Fin.sum_univ_four, Fin.sum_univ_four]
  simp_rw [hq, hsb]
  norm_num
  have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have h4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, hlog2]; norm_num
  have h8 : Real.logb 2 (8 : ℝ) = 3 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.logb_pow, hlog2]; norm_num
  have h83 : Real.logb 2 (8 / 3 : ℝ) = 3 - Real.logb 2 3 := by
    rw [Real.logb_div (by norm_num) (by norm_num), h8]
  rw [h4, h8, h83]
  ring

/-- Conditional Huffman coding equals the optimal rate for computing $f(X, Y) = X$ with encoder
side information $g(Y)$. -/
theorem optimalRate_ex_huff :
    optimalRate exPXY Prod.fst exG = 11 / 5 - 3 / 20 * Real.logb 2 3 := by
  rw [optimalRate_of_pairwiseSharedSI ex_pairwiseSharedSI Prod.fst, Fintype.sum_bool,
    exPXY_map_g_snd false, exPXY_map_g_snd true, ite_eq_right Bool.false_ne_true, ite_eq_left rfl]
  have htop : ∀ z : Bool, auxGraph exPXY Prod.fst exG z = ⊤ := fun z ↦ by
    ext x x'
    simp only [auxGraph_adj, SimpleGraph.top_adj, ne_eq]
    constructor
    · rintro ⟨_, _, _, _, hne⟩ rfl; exact hne rfl
    · intro hne
      obtain ⟨y, hy, h1, h2⟩ := ex_pairwiseSharedSI z x x'
      exact ⟨y, hy, h1, h2, hne⟩
  rw [htop false, htop true, kornerEntropy_top, kornerEntropy_top, auxGraphPMF_ex_false,
    pmfEntropyBase_two_eq (PMF.uniformFintype (Fin 4)),
    (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, Fintype.card_fin,
    show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat,
    mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']
  have htrue : pmfEntropyBase 2 (auxGraphPMF exPXY exG true) = 5 / 2 - 3 / 8 * Real.logb 2 3 := by
    simpa [auxGraph_ex_true_eq_top, kornerEntropy_top] using kornerEntropy_auxGraph_ex_true
  rw [htrue, ENNReal.toReal_div, ENNReal.toReal_div]
  norm_num
  ring

/-- Unassisted optimal rate without encoder side information $g(Y)$ equals $H_2(X) =
\frac{13}{10} + \frac{1}{2} \log_2 5 - \frac{3}{10} \log_2 3$. -/
theorem optimalRate_ex_no_g :
    optimalRate exPXY exF (fun _ : Fin 8 ↦ ()) = pmfEntropyBase 2 (exPXY.map Prod.fst) ∧
      optimalRate exPXY exF (fun _ : Fin 8 ↦ ()) =
        13 / 10 + 1 / 2 * Real.logb 2 5 - 3 / 10 * Real.logb 2 3 := by
  let g0 : Fin 8 → Unit := fun _ ↦ ()
  have hpsi : PairwiseSharedSI exPXY g0 := by
    intro _ x x'
    refine ⟨5, rfl, (exPXY_ne_zero_iff (x, 5)).mpr ?_, (exPXY_ne_zero_iff (x', 5)).mpr ?_⟩
    · fin_cases x <;> decide
    · fin_cases x' <;> decide
  have htop : auxGraph exPXY exF g0 () = ⊤ := by
    ext x x'
    simp only [auxGraph_adj, exPXY_ne_zero_iff, SimpleGraph.top_adj, ne_eq]
    revert x x'
    decide
  have hpmf : auxGraphPMF exPXY g0 () = exPXY.map Prod.fst := by
    have hz : exPXY.map (g0 ∘ Prod.snd) () ≠ 0 := hpsi.map_g_snd_ne_zero ()
    rw [auxGraphPMF_of_ne_zero exPXY g0 hz]
    have hmap : exPXY.map (g0 ∘ Prod.snd) = PMF.pure () := by
      change exPXY.map (fun _ ↦ ()) = PMF.pure ()
      exact PMF.map_const exPXY ()
    ext x
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ⟨x', y'⟩ ↦ ?_
    by_cases hx : x = x'
    · subst hx
      simp [PMF.fiberCond_apply, hmap, Set.mem_preimage, Set.mem_singleton_iff, g0]
    · simp [hx]
  have hopt : optimalRate exPXY exF g0 = pmfEntropyBase 2 (exPXY.map Prod.fst) := by
    rw [optimalRate_of_pairwiseSharedSI hpsi exF, Fintype.sum_unique,
      show (exPXY.map (g0 ∘ Prod.snd) ()).toReal = 1 by
        have hmap : exPXY.map (g0 ∘ Prod.snd) = PMF.pure () := by
          change exPXY.map (fun _ ↦ ()) = PMF.pure ()
          exact PMF.map_const exPXY ()
        rw [hmap, PMF.pure_apply, ite_eq_left rfl, ENNReal.toReal_one],
      one_mul, htop, kornerEntropy_top, hpmf]
  refine ⟨hopt, ?_⟩
  rw [hopt, pmfEntropyBase_def, Nat.cast_ofNat, Finset.sum_div]
  simp_rw [negMulLog_eq_neg_mul_logb, exPXY_map_fst_toReal, Fin.sum_univ_four]
  have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have h14 : Real.logb 2 (1 / 4 : ℝ) = -2 := by
    rw [one_div, Real.logb_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, hlog2]; ring
  have h310 : Real.logb 2 (3 / 10 : ℝ) = Real.logb 2 3 - (1 + Real.logb 2 5) := by
    rw [Real.logb_div (by norm_num) (by norm_num),
      show (10 : ℝ) = 2 * 5 by norm_num,
      Real.logb_mul (by norm_num) (by norm_num), hlog2]
  have h15 : Real.logb 2 (1 / 5 : ℝ) = -Real.logb 2 5 := by rw [one_div, Real.logb_inv]
  rw [h14, h310, h15]
  ring

/-- Conditional entropy of the target $f(X, Y)$ given decoder side information $Y$:
$H_2(f(X, Y) \mid Y) = \frac{2}{5} + \frac{3}{10} \log_2 3$. -/
theorem condEntropy_ex_f_given_Y :
    @condEntropyRVReal (Fin 4 × Fin 8) (Fin 3) (Fin 8) ⊤ _ _ ⊤ ⊤ exF Prod.snd
        (@PMF.toMeasure (Fin 4 × Fin 8) ⊤ exPXY) / Real.log 2 =
      2 / 5 + 3 / 10 * Real.logb 2 3 := by
  rw [ex_condEntropy_formula exF Prod.snd]
  set q : PMF (Fin 3 × Fin 8) := exPXY.map (fun xy ↦ (exF xy, xy.2))
  have hq : ∀ (u : Fin 3) (y : Fin 8), (q (u, y)).toReal =
      match u.val, y.val with
      | 0, 0 => 1 / 5
      | 1, 0 => 1 / 10
      | 1, 1 => 1 / 20
      | 2, 1 => 1 / 20
      | 1, 2 => 1 / 20
      | 2, 2 => 1 / 20
      | 2, 3 => 1 / 10
      | 0, 4 => 1 / 20
      | 1, 4 => 1 / 20
      | 0, 5 => 1 / 10
      | 1, 5 => 1 / 20
      | 2, 5 => 1 / 20
      | 1, 6 => 1 / 20
      | _, 7 => if u.val = 2 then 1 / 20 else 0
      | _, _ => 0 := by
    intro u y
    rw [show q = exPXY.map (fun xy ↦ (exF xy, xy.2)) from rfl, exPXY_map_apply_eq,
      ENNReal.toReal_div]
    have hwt : ∀ (u : Fin 3) (y : Fin 8),
        (∑ xy : Fin 4 × Fin 8, if (u, y) = (exF xy, xy.2) then exWeight xy else 0) =
          match u.val, y.val with
          | 0, 0 => 4
          | 1, 0 => 2
          | 1, 1 => 1
          | 2, 1 => 1
          | 1, 2 => 1
          | 2, 2 => 1
          | 2, 3 => 2
          | 0, 4 => 1
          | 1, 4 => 1
          | 0, 5 => 2
          | 1, 5 => 1
          | 2, 5 => 1
          | 1, 6 => 1
          | _, 7 => if u.val = 2 then 1 else 0
          | _, _ => 0 := by
      intro u' y'; revert u' y'; decide
    rw [hwt]
    fin_cases u <;> fin_cases y <;> norm_num
  have hqsnd : ∀ y : Fin 8, (q.map Prod.snd y).toReal =
      match y with
      | 0 => 3 / 10
      | 1 => 1 / 10
      | 2 => 1 / 10
      | 3 => 1 / 10
      | 4 => 1 / 10
      | 5 => 1 / 5
      | 6 => 1 / 20
      | 7 => 1 / 20 := by
    intro y
    have hm : q.map Prod.snd = exPXY.map Prod.snd := by
      change (exPXY.map (fun xy ↦ (exF xy, xy.2))).map Prod.snd = _
      rw [PMF.map_comp]; rfl
    rw [hm, exPXY_map_apply_eq, exPXY_map_snd_weights, ENNReal.toReal_div]
    fin_cases y <;> norm_num
  rw [Fin.sum_univ_eight]
  simp_rw [Fin.sum_univ_three, hq, hqsnd]
  norm_num
  have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have h32 : Real.logb 2 (3 / 2 : ℝ) = Real.logb 2 3 - 1 := by
    rw [Real.logb_div (by norm_num) (by norm_num), hlog2]
  have h4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, hlog2]; norm_num
  rw [h32, h4]
  ring

private lemma logb_two_three_gt : (19 / 12 : ℝ) < Real.logb 2 3 := by
  have hpow : (2 : ℝ) ^ (19 : ℝ) < (3 : ℝ) ^ (12 : ℝ) := by norm_num
  have hlog := (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) (by positivity)
    (by positivity)).mpr hpow
  rw [Real.logb_rpow (by norm_num) (by norm_num),
    Real.logb_rpow_eq_mul_logb_of_pos (by norm_num)] at hlog
  linarith

private lemma logb_two_three_gt_tight : (84 / 53 : ℝ) < Real.logb 2 3 := by
  have hpow : (2 : ℝ) ^ (84 : ℝ) < (3 : ℝ) ^ (53 : ℝ) := by norm_num
  have hlog := (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) (by positivity)
    (by positivity)).mpr hpow
  rw [Real.logb_rpow (by norm_num) (by norm_num),
    Real.logb_rpow_eq_mul_logb_of_pos (by norm_num)] at hlog
  linarith

private lemma logb_two_three_lt : Real.logb 2 3 < (65 / 41 : ℝ) := by
  have hpow : (3 : ℝ) ^ (41 : ℝ) < (2 : ℝ) ^ (65 : ℝ) := by norm_num
  have hlog := (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) (by positivity)
    (by positivity)).mpr hpow
  rw [Real.logb_rpow (by norm_num) (by norm_num),
    Real.logb_rpow_eq_mul_logb_of_pos (by norm_num)] at hlog
  linarith

private lemma logb_two_five_gt : (65 / 28 : ℝ) < Real.logb 2 5 := by
  have hpow : (2 : ℝ) ^ (65 : ℝ) < (5 : ℝ) ^ (28 : ℝ) := by norm_num
  have hlog := (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) (by positivity)
    (by positivity)).mpr hpow
  rw [Real.logb_rpow (by norm_num) (by norm_num),
    Real.logb_rpow_eq_mul_logb_of_pos (by norm_num)] at hlog
  linarith

private lemma logb_two_five_lt : Real.logb 2 5 < (137 / 59 : ℝ) := by
  have hpow : (5 : ℝ) ^ (59 : ℝ) < (2 : ℝ) ^ (137 : ℝ) := by norm_num
  have hlog := (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) (by positivity)
    (by positivity)).mpr hpow
  rw [Real.logb_rpow (by norm_num) (by norm_num),
    Real.logb_rpow_eq_mul_logb_of_pos (by norm_num)] at hlog
  linarith

/-- Strict rate hierarchy for `(exPXY, exF, exG)`:
$H(X) = R_{\mathrm{No}\,g} > R_{\mathrm{Huff}} > R^* > H(f(X, Y) \mid Y)$. -/
theorem ex_strict_rate_chain :
    let R_no_g := optimalRate exPXY exF (fun _ : Fin 8 ↦ ())
    let R_huff := optimalRate exPXY Prod.fst exG
    let R_star := optimalRate exPXY exF exG
    let H_cond := @condEntropyRVReal (Fin 4 × Fin 8) (Fin 3) (Fin 8) ⊤ _ _ ⊤ ⊤ exF Prod.snd
      (@PMF.toMeasure (Fin 4 × Fin 8) ⊤ exPXY) / Real.log 2
    pmfEntropyBase 2 (exPXY.map Prod.fst) = R_no_g ∧
      H_cond < R_star ∧ R_star < R_huff ∧ R_huff < R_no_g := by
  intro R_no_g R_huff R_star H_cond
  have hnog := optimalRate_ex_no_g
  have hhuff := optimalRate_ex_huff
  have hstar := optimalRate_ex
  have hcond := condEntropy_ex_f_given_Y
  have h3_lt : Real.logb 2 3 < 8 / 3 := by
    have hpow : (3 : ℝ) ^ (3 : ℝ) < (2 : ℝ) ^ (8 : ℝ) := by norm_num
    have hlog := (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) (by positivity)
      (by positivity)).mpr hpow
    rw [Real.logb_rpow (by norm_num) (by norm_num),
      Real.logb_rpow_eq_mul_logb_of_pos (by norm_num)] at hlog
    linarith
  have h53_gt : (18 : ℝ) < 10 * Real.logb 2 5 - 3 * Real.logb 2 3 := by
    have hpow : (3 : ℝ) ^ (3 : ℝ) * (2 : ℝ) ^ (18 : ℝ) < (5 : ℝ) ^ (10 : ℝ) := by norm_num
    have hlog := (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) (by positivity)
      (by positivity)).mpr hpow
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_rpow (by norm_num) (by norm_num),
      Real.logb_rpow_eq_mul_logb_of_pos (by norm_num),
      Real.logb_rpow_eq_mul_logb_of_pos (by norm_num)] at hlog
    linarith
  refine ⟨hnog.1.symm, ?_, ?_, ?_⟩
  · dsimp only [H_cond, R_star]; rw [hcond, hstar]; linarith
  · dsimp only [R_star, R_huff]; rw [hstar, hhuff]; linarith
  · dsimp only [R_huff, R_no_g]; rw [hhuff, hnog.2]; linarith

/-- Three-decimal numerical bounds for `(exPXY, exF, exG)` (`1.906`, `1.362`, `1.962`, `1.985`,
`0.875`). -/
theorem ex_numerical_approx :
    |kornerEntropy (auxGraph exPXY exF exG true) (auxGraphPMF exPXY exG true) - 1906 / 1000| <
        1 / 1000 ∧
      |optimalRate exPXY exF exG - 1362 / 1000| < 1 / 1000 ∧
      |@condEntropyRVReal (Fin 4 × Fin 8) (Fin 4) Bool ⊤ _ _ ⊤ ⊤ Prod.fst (exG ∘ Prod.snd)
        (@PMF.toMeasure (Fin 4 × Fin 8) ⊤ exPXY) / Real.log 2 - 1962 / 1000| < 1 / 1000 ∧
      |optimalRate exPXY exF (fun _ : Fin 8 ↦ ()) - 1985 / 1000| < 1 / 1000 ∧
      |@condEntropyRVReal (Fin 4 × Fin 8) (Fin 3) (Fin 8) ⊤ _ _ ⊤ ⊤ exF Prod.snd
        (@PMF.toMeasure (Fin 4 × Fin 8) ⊤ exPXY) / Real.log 2 - 875 / 1000| < 1 / 1000 := by
  have h3gt := logb_two_three_gt
  have h3gt' := logb_two_three_gt_tight
  have h3lt := logb_two_three_lt
  have h5gt := logb_two_five_gt
  have h5lt := logb_two_five_lt
  rw [kornerEntropy_auxGraph_ex_true, optimalRate_ex, condEntropy_ex_X_given_gY,
    optimalRate_ex_no_g.2, condEntropy_ex_f_given_Y]
  refine ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩,
    abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩,
    abs_lt.mpr ⟨by linarith, by linarith⟩⟩

end ComparisonRates

end Papers.arxiv_2211_03649

end
